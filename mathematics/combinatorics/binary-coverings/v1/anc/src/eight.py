"""Generate the eight-subset covering on three groups of sixteen points."""
from itertools import permutations, product
from binary import dot

# A line in the space of normals has nonzero elements a,b,a XOR b.
# The lists below write the labels in hexadecimal.
OMIT = '189 1AB 1EF 246 257 2CE 347 39A 4BF 58D 59C 6AC 6BD 78F'
SPREAD = '123 48C 5AF 6BD 79E'
FORWARD = '123456789ABCDF'
BACKWARD = '123CDEF'


def decode(s):
    return tuple(int(c, 16) for c in s)


def eight(forward=FORWARD, backward=BACKWARD):
    points = tuple(range(16))
    directions = range(1, 16)
    omitted = {decode(word) for word in OMIT.split()}
    planes = {a: [tuple(x for x in points if dot(a, x) == bit)
                  for bit in (0, 1)] for a in directions}

    def join(parts):
        return tuple(16 * group + x + 1 for group, part in enumerate(parts) for x in part)

    for a, b in product(directions, repeat=2):
        c = a ^ b if a != b else a
        if tuple(sorted((a, b, c))) in omitted:
            continue
        for parts in product(planes[a], planes[b], planes[c]):
            yield join(parts)

    for word in SPREAD.split():
        a, b, c = decode(word)
        if a ^ b != c:
            raise ValueError('Bad line')
        quarters = [[] for _ in range(4)]
        for x in points:
            quarters[2 * dot(a, x) + dot(b, x)].append(x)
        for i in range(3):
            for p, r in product(quarters, repeat=2):
                parts = [p, r]
                parts.insert(i, points)
                yield join(parts)

    for i, j in permutations(range(3), 2):
        for a in decode(forward if i < j else backward):
            for part in planes[a]:
                parts = [(), (), ()]
                parts[i] = points
                parts[j] = part
                yield join(parts)
