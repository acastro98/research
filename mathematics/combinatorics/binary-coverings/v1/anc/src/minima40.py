"""Equality in the complete-word model on five groups of eight.

Run from the root with python3 -B src/minima40.py. This program generates
the face search instance from scratch and uses only temporary files.
See Appendix D for the deductions.
"""
from collections import Counter
from functools import reduce
from itertools import combinations, permutations, product
from math import prod
from operator import or_
from pathlib import Path
import os
import subprocess
import tempfile

from optimal40 import GL, Masks, check, generate_faces, permute, transform, write_problem

HERE = Path(__file__).resolve().parent
CXX = os.environ.get('CXX', 'c++')
POSITIONS = range(5)
EDGES = tuple(combinations(POSITIONS, 2))
HEADER = tuple(str(i)*5 for i in range(1, 8))
M = Masks(3)
TAILS = ['0'*i + str(x) + '0'*(2-i) for i in range(3) for x in range(1, 8)]
SINGLE = [M.cover((w,)) for w in TAILS]


def compile_source(name, work):
    out = work / name
    subprocess.run([CXX, '-std=c++17', '-O3', str(HERE/(name+'.cpp')), '-o', str(out)],
                   check=True)
    return out


def core(indices, faces):
    return tuple(sorted(w[:i]+'X'+w[i:] for i, index in enumerate(indices)
                        for w in faces[index]))


def read_assignments(output, faces):
    seen, visits = {}, Counter()
    lines = output.splitlines()
    for line in lines:
        fields = tuple(map(int, line.split()))
        check(len(fields)==15 and sum(fields[5:])==37, 'Equality record')
        indices, prices = fields[:5], fields[5:]
        check(all(0<=i<len(faces) for i in indices), 'Face index')
        words = core(indices, faces)
        visits[words] += 1
        check(seen.setdefault(words, prices)==prices, 'Inconsistent prices')
    check((len(lines),len(seen))==(72,60), 'Equality counts')
    check(Counter(visits.values())=={1:48,2:12}, 'Duplicate visits')
    print('Of 60 arrays, 48 occur once and 12 twice.',flush=True)
    return seen


def representatives(assignments, example):
    """Use all 120 position orders and all 168 common changes of basis."""
    unseen = set(assignments)
    for words in assignments:
        if words not in unseen:
            continue
        stabilizer = 0
        hits = set()
        contains = False
        for p in permutations(POSITIONS):
            arranged = permute(words,p)
            for g in GL:
                image = transform(arranged,g)
                stabilizer += int(image==words)
                if image==example:
                    contains = True
                if image in assignments:
                    hits.add(image)
        check(hits<=unseen and len(hits)==20 and stabilizer==1, 'Face orbit')
        unseen.difference_update(hits)
        yield words, assignments[words], contains
    check(not unseen, 'Missing face orbit')


def lengthen(tail, edge):
    labels = iter(tail)
    return ''.join('X' if i in edge else next(labels) for i in POSITIONS)


def tail_sets(words, prices):
    """All least tail sets on each support and a test for redundant rows."""
    projections = [M.cover((''.join(w),)) for w in product('01234567', repeat=3)
                   if w.count('0')<=1]
    result = {}
    protected = set()
    for edge, price in zip(EDGES,prices):
        at = tuple(i for i in POSITIONS if i not in edge)
        known = [''.join(w[i] for i in at) for w in words if w.index('X') in edge]
        need = M.full ^ M.cover(known)
        check(len(known)==16 and 3<=price<=6, 'Projection dimensions')

        # On an edge of price at most four, try one fewer tail and an
        # arbitrary projected four-group word, full at most once.
        if price<=4:
            misses = [need & ~reduce(or_, (SINGLE[t] for t in s))
                      for s in combinations(range(21), price-1)]
            if not any((a & ~mask)==0 for a in misses for mask in projections):
                protected.update(edge)

        choices = []
        for s in combinations(range(21), price):
            if not (need & ~reduce(or_, (SINGLE[t] for t in s))):
                choices.append(tuple(lengthen(TAILS[t],edge) for t in s))
        check(bool(choices), 'Unattained price')
        result[edge] = choices
    check(protected==set(POSITIONS), 'Possible redundant four-group word')
    return result


def two_groups(words, options):
    """A full group i and any triple of normal x in j suffice."""
    targets = {(i,j,str(x)) for i in POSITIONS for j in POSITIONS if j!=i
               for x in range(1,8)}

    def hits(w, t):
        i,j,x = t
        return w[i]=='0' and w[j] in ('0',x)

    rest = {t for t in targets if not any(hits(w,t) for w in words)}
    for choices in options.values():
        rest = {t for t in rest if not all(any(hits(w,t) for w in c) for c in choices)}
    check(not rest, 'Two-group coverage')


def pair_counts(words):
    # The first ten entries count pairs from distinct groups. The other
    # 35 count pairs within a group for the seven possible differences.
    both = [0]*10
    same = [0]*35
    for w in words:
        weight = 1 << sum(c not in '0X' for c in w)
        for k,(i,j) in enumerate(EDGES):
            if 'X' not in (w[i], w[j]):
                both[k] += weight >> (int(w[i]!='0')+int(w[j]!='0'))
        for i,c in enumerate(w):
            if c=='X':
                continue
            for d in range(1,8):
                if bin(d & int(c)).count('1')%2==0:
                    same[7*i+d-1] += weight if c=='0' else weight//2
    return both + same


def separation(words, options):
    base = pair_counts(HEADER+words)
    terms = [[pair_counts(choice) for choice in choices] for choices in options.values()]
    lo = min(base[i]+sum(min(t[i] for t in a) for a in terms) for i in range(10,45))
    hi = max(base[i]+sum(max(t[i] for t in a) for a in terms) for i in range(10))
    check(lo>=165 and hi<=152, 'Pair separation')
    return lo,hi


def example_blocks(words):
    """Expand one representative of an equality class into 618 blocks."""
    blocks = set()
    for w in words:
        families = []
        for i,c in enumerate(w):
            if c=='X':
                families.append([()])
                continue
            families.append([tuple(8*i+1+x for x in range(8)
                                   if bin(x&int(c)).count('1')%2==b)
                             for b in range(1 if c=='0' else 2)])
        for pieces in product(*families):
            block = sum(pieces,())
            check(len(block)==20, 'Sample block size')
            blocks.add(block)
    check(len(blocks)==618, 'Sample size')
    return ''.join(' '.join(map(str,row))+'\n' for row in sorted(blocks))


def classify(assignments):
    example = tuple(sorted(w for w in (HERE.parent/'inputs/40.words').read_text().split()
                           if w.count('X')==1))
    found = {}
    for words,prices,contains in representatives(assignments,example):
        options = tail_sets(words,prices)
        two_groups(words,options)
        lo,hi = separation(words,options)
        sizes = sorted(len(p) for p in options.values())
        check(sizes[:8]==[1]*5+[3]*3 and sizes[-1]==55, 'Tail counts')
        key = sizes[8]
        check(key not in found, 'Repeated completion type')
        sample = HEADER+words+sum((v[0] for v in options.values()),())
        found[key] = (prod(sizes),lo,hi,contains,sample)
    check(sorted(found)==[10,11,13], 'Face types')
    check(sum(v[3] for v in found.values())==1, 'Membership of the explicit example')
    check(sum(v[0] for v in found.values())==50490, 'Total number of classes')
    for key in sorted(found):
        number,lo,hi,contains,sample = found[key]
        print('Type',key,'completions',number,'within at least',lo,'across at most',hi,
              'contains Appendix B example',contains)
        for i in POSITIONS:
            print(' '.join(w for w in sample[7:47] if w[i]=='X'))
    print('Three orbits of four-group lists, 20 search results in each, '
          'trivial stabilizers. Total 50490 isomorphism classes.',flush=True)
    return [found[key][-1] for key in sorted(found)]


def main():
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        faces = generate_faces()
        instance = tmp/'problem.txt'
        with instance.open('w') as stream:
            write_problem(stream,faces)
        with instance.open() as stream:
            output = subprocess.check_output([compile_source('costs',tmp),'--equality'],
                                             stdin=stream,text=True)
        samples = classify(read_assignments(output,faces))
        # Pass only the four-group words. The C++ test generates the
        # five-group blocks, tails and seven-point targets independently.
        literal = ''.join(' '.join(t[7:47])+'\n' for t in samples)
        program = compile_source('raw40',tmp)
        subprocess.run([program],input=literal,text=True,check=True)
        words = list(samples[0][7:47])
        words[words.index('X0124')] = 'X0125'
        check(len(set(words))==40,'Corrupted control duplicates a word')
        result = subprocess.run([program],input=' '.join(words)+'\n',text=True,
                                capture_output=True)
        check(result.returncode==1 and 'Unattainable target' in result.stderr,
              'A damaged core must fail on a target')
        print('Damaged type 10 rejected with all available tails.',flush=True)
        verifiers = [compile_source(name,tmp) for name in ('check','intersection')]
        for key,words in zip((10,11,13),samples):
            print('Exhaustive sample check for type',key,flush=True)
            test = tmp/'40.20.7.txt'
            test.write_text(example_blocks(words))
            for program in verifiers:
                subprocess.run([program,test],check=True)
    print('Classification of the 618-block minima passed.',flush=True)


if __name__=='__main__':
    main()

