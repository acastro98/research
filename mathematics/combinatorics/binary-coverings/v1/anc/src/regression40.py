"""Small independent controls for Appendix D, run in both modes.

The aligned projections and the damaged core are local tests. Neither
is a new covering. Costs count tails, with each tail worth two blocks.
"""
from functools import reduce
from itertools import combinations, permutations
from operator import or_
from optimal40 import Masks, check
from weighted40 import numerical_closure


def prices():
    # Keep one side fixed. A tied relabelling of its weak partner can change
    # the price even though the same multiset of weak rows is preserved.
    m = Masks(3)
    p = tuple('012 047 056 065 103 230 321 674'.split())
    q = tuple(w[1]+w[0]+w[2] for w in p)
    q = tuple(w.translate(str.maketrans('2367','3276')) for w in q)
    check(q==tuple('103 406 507 705 012 230 321 674'.split()), 'Aligned second copy')
    tails = ['0'*i + str(a) + '0'*(2-i) for i in range(3) for a in range(1,8)]
    cover = {w:m.cover((w,)) for w in tails}
    for other, cost, number in [(p,7,1928),(q,5,1)]:
        rest = m.full ^ m.cover(p+other)
        # Any cheaper solution can be extended to cost-1 distinct tails.
        def solves(plan):
            return not rest & ~reduce(or_,(cover[t] for t in plan))
        check(not any(map(solves, combinations(tails,cost-1))), 'Cheaper alignment')
        plans = [row for row in combinations(tails,cost) if solves(row)]
        check(len(plans)==number, 'Tail price')
        if cost==5:
            check(sorted(plans[0])==['004','020','030','200','300'], 'Unique plan')
        print('Projection alignment, price',cost,'optimal choices',len(plans))


def templates(n, budget):
    # A template prescribes present tree edges and components. At budget 37
    # a path on three vertices plus an edge is possible. At 36 the path
    # must be completed to a triangle. Two isolates force the triangle.
    edges = list(combinations(range(n),2))
    def family(blocks):
        groups, forced = [], set()
        for block in blocks:
            cells = set()
            for e in block:
                cells.update(e)
                forced.add(e)
            groups.append(cells)
        possible = {e for e in edges if any(set(e)<=s for s in groups)}
        for p in permutations(range(n)):
            def image(es):
                return sum(1<<edges.index(tuple(sorted((p[i],p[j])))) for i,j in es)
            yield image(forced),image(possible)
    tree = [(0,i) for i in range(1,n)]
    path = [(i,i+1) for i in range(n-1)]
    triangle = [(0,1),(0,2),(1,2)]
    cases = [[tree],[path]]
    if n==4:
        cases.append([triangle])
    else:
        cases.extend([[[*tree[:3],(3,4)]],[tree[:3]],[path[:3]],[triangle[:(2 if budget==37 else 3)],[(3,4)]]])
        if budget==37:
            cases.append([triangle])
    required = 4*len(edges)-budget
    def accept(rule):
        return {g for g in range(1<<len(edges)) if bin(g).count('1')>=required and
                any(g&a==a and not g&~b for a,b in rule)}
    rules = [set(family(t)) for t in cases]
    possible = set.union(*(accept(rule) for rule in rules))
    all_graphs = {g for g in range(1<<len(edges)) if bin(g).count('1')>=required}
    check(possible==all_graphs, 'Unmatched graph')
    if budget==37:
        check(len(all_graphs-set.union(*(accept(row) for row in rules[:-1])))==10,
              'Triangle and two isolates')
    print(n,'faces, budget',budget,'templates',len(cases),'graphs',len(all_graphs))
    return len(cases),len(all_graphs)


if __name__=='__main__':
    prices()
    check([templates(n,b) for n,b in [(4,21),(5,36),(5,37)]]==[(3,42),(6,848),(7,968)],
          'Graph template inventory')
    numerical_closure()
