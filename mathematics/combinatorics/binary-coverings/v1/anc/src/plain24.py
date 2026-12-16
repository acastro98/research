"""Independent check of the principal 24-point certificate using literal tuples."""
from collections import Counter
from itertools import combinations
from pathlib import Path


def main():
    data = Path(__file__).resolve().parents[1] / 'blocks/24.12.7.txt'
    blocks = [tuple(map(int, row.split())) for row in data.read_text(encoding='ascii').splitlines()]
    if len(set(blocks)) != 812 or len(blocks) != 812:
        raise ValueError('Number of blocks')
    profiles = Counter()
    pairs = Counter()
    points = Counter()
    targets = Counter()
    for block in blocks:
        if len(block) != 12 or tuple(sorted(set(block))) != block or not 1 <= block[0] <= block[-1] <= 24:
            raise ValueError('Block format')
        profiles[tuple(sorted(sum((x-1)//8 == i for x in block) for i in range(3)))] += 1
        pairs.update(combinations(block, 2))
        points.update(block)
        targets.update(combinations(block, 7))
    if profiles != {(4,4,4): 392, (2,2,8): 336, (0,4,8): 84}:
        raise ValueError('Profiles')
    if set(points.values()) != {406} or len(points) != 24:
        raise ValueError('Point replication')
    for a, b in combinations(range(1,25), 2):
        if pairs[a,b] != (238 if (a-1)//8 == (b-1)//8 else 175):
            raise ValueError('Pair replication')
    # No rank functions or incidence-vector operations.
    if any(t not in targets for t in combinations(range(1,25), 7)):
        raise ValueError('Missing target')
    private = [sum(targets[t] == 1 for t in combinations(b, 7)) for b in blocks]
    facts = (len(targets), sum(targets.values()), sum(private), min(private), max(private), private[0])
    if facts != (346104, 643104, 260736, 224, 480, 224):
        raise ValueError('Private target statistics')
    print('Literal count by layer (A, B, C): 392, 336, 84')
    print('Targets %d, incidences %d, unique %d, private range %d to %d, first deletion loses %d.'
          % facts)


if __name__ == '__main__':
    main()
