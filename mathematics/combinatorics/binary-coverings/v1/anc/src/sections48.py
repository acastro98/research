"""Short sections of the B layer. Exact search on 240 pairs (d,z).

Each column consists of all (d,z) with nonzero d in the direction of an
affine plane and z in that plane. Bits of row and column sets are zero-based.
"""
from binary import dot
from optimal48 import LINES, N, POPCOUNT, require


def spreads():
    # Select a line through the first unused point. The recursion fixes the
    # order, so every partition of the 15 normals occurs exactly once.
    def extend(free):
        if not free:
            yield ()
        else:
            a = min(free)
            for i, line in enumerate(LINES):
                if a in line and free.issuperset(line):
                    for rest in extend(free.difference(line)):
                        yield (i,) + rest

    values = list(extend(set(N)))
    require(len(values) == 56, 'Spread count')
    return values


def ones(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length() - 1
        bits ^= bit


def join(sequence):
    bits = 0
    for term in sequence:
        bits |= term
    return bits


def section_test():
    parts = spreads()
    slot = [[4*j + 2*dot(a, z) + dot(b, z) for z in range(16)]
            for j, (a, b, _) in enumerate(LINES)]
    rows = [0]*140
    for j in range(35):
        for d in N:
            if slot[j][d] == 4*j:
                for z in range(16):
                    rows[slot[j][z]] |= 1 << (16*(d-1) + z)
    cols = [sum(1 << j for j in range(140) if (rows[j] >> r) & 1)
            for r in range(240)]
    require(all(POPCOUNT(r) == 12 for r in rows) and
            all(POPCOUNT(c) == 7 for c in cols), 'Incorrect incidence matrix')
    all_rows, all_cols = (1 << 240)-1, (1 << 140)-1

    def anchors(points):
        # Exactly five selected columns meet each anchor.
        through = [sum(1 << slot[j][z] for j in range(35)) for z in points]
        choices = [[sum(1 << slot[j][z] for j in s) for s in parts] for z in points]

        def extend(i, selected, excluded):
            if i == 4:
                yield selected, excluded
                return
            for pick in choices[i]:
                if pick & excluded or (selected & through[i]) & ~pick:
                    continue
                yield from extend(i+1, selected | pick, excluded | (through[i] ^ pick))
        yield from extend(0, 0, 0)

    def complete(missing, available, budget):
        if not missing:
            return True
        n = POPCOUNT(missing)
        if n > 12*budget:
            return False
        # Even with overlaps ignored, the largest gains must sum to n or more.
        gains = sorted((POPCOUNT(rows[j] & missing) for j in ones(available)), reverse=True)
        if sum(gains[:budget]) < n:
            return False
        options = min((cols[r] & available for r in ones(missing)), key=POPCOUNT)
        for j in ones(options):
            # Partition completions according to the FIRST option they contain.
            available ^= 1 << j
            if complete(missing & ~rows[j], available, budget-1):
                return True
        return False

    for last, target in [(3, (4480, 56, 4736)), (4, (304, 56, 552))]:
        n = common = tests = 0
        for selected, excluded in anchors((0, 1, 2, last)):
            n += 1
            dirs = {j//4 for j in ones(selected)}
            missing = all_rows ^ join(rows[j] for j in ones(selected))
            available = all_cols ^ (selected | excluded)
            budget = 23 - POPCOUNT(selected)
            if len(dirs) == 5:
                # A non-complete spread must be missing at least one coset.
                common += 1
                ban = [1 << j for j in ones(available) if j//4 in dirs]
            else:
                ban = [0]
            for forbid in ban:
                tests += 1
                require(not complete(missing, available ^ forbid, budget),
                        'A short section lacks a complete spread')
        require((n, common, tests) == target, 'Anchor counts')
        print('Anchors 0,1,2,%d: %d compatible, %d common, %d searches, 0 completions'
              % (last, n, common, tests), flush=True)


if __name__ == '__main__':
    section_test()
