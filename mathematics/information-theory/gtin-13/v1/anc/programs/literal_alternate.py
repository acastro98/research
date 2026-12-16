"""Apply the same fixed decimal pairs to the reverse-order representatives.
No use of the older representatives or the paths that generated the witnesses.
Run after audit_nocap.py has checked every shard.  Use --ids for a subset.
"""
from pathlib import Path
import tempfile,argparse
from collections import Counter
import literal
if not __debug__:raise RuntimeError('omit -O')
V=Path(__file__).resolve().parents[1]
GROUPS={10:(17,'5 17',2),11:(18,'5 18',6),13:(19,'5 19',6),14:(20,'100',24)}
def main():
    arg=argparse.ArgumentParser()
    arg.add_argument('--ids',type=int,nargs='+',default=list(GROUPS))
    arg.add_argument('--directory',type=Path,default=V/'registros/nocap')
    arg.add_argument('--pairs',type=Path,default=V/'registros/fixed_pairs.csv')
    opt=arg.parse_args()
    pairs=literal.read_pairs(opt.pairs)
    (V/'ensayos').mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=V/'ensayos') as tmp:
        f=Path(tmp)/'new.txt'
        with f.open('w') as stream:
            for i in opt.ids:
                m,dimensions,stride=GROUPS[i]
                print('kernel',m,'factors',dimensions,'symmetries verified-by-audit',file=stream)
                for k in range(stride):
                    p=opt.directory/f'g{i:02}_{k:03}.txt'
                    lines=p.read_text().splitlines()
                    assert lines[0].startswith(f'type {i} factors {dimensions} first-orbits ')
                    assert lines[0].endswith(f' stride {stride} start {k}')
                    for row in lines:
                        if row.startswith('prefix '): print(row,file=stream)
        rows=list(literal.read_rows(f))
        print('Reversed first-row representatives. Literal word pairs',len(pairs[12]),len(pairs[13]))
        if opt.ids==list(GROUPS):
            literal.verify(rows,pairs)
        else:
            ct=Counter()
            for m,w,x in rows:
                ct[m,11]+=1
                for y in literal.extend(m,x,pairs[12]):
                    ct[m,12]+=1
                    for z in literal.extend(m,y,pairs[13]):ct[m,13]+=1
            for i in opt.ids:
                m=GROUPS[i][0]
                print('Subset only',m,*(ct[m,k] for k in (11,12,13)))
if __name__=='__main__':main()
