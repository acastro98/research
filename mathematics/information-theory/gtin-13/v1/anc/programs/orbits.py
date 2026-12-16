"""Independent first-row audit by complete group actions and fixed-point counts.

Construct all projection-compatible automorphisms by choosing the images of
the cyclic generators. Use them, not the C++ symmetry generators, to verify
the actual representatives and weights of the uncapped search. A tiny probe
replaces only main() in a temporary copy of the exact source. No recursion
into row two. Check incoming prefix rows and batch ownership where supplied.
"""
from pathlib import Path
from math import prod
from collections import Counter
import os,subprocess,tempfile,shlex,argparse
from hashlib import sha256
V=Path(__file__).resolve().parents[1]
if not __debug__:raise RuntimeError('omit -O')
PROBE="""
int main(){
    for (size_t j=0;j<TYPES.size();j++) {
        Algebra algebra(TYPES[j]);
        for(auto rep:algebra.orbit_reps())
            cout<<j+1<<" "<<rep.first<<" "<<rep.second<<"\\n";
    }
    return 0;
}
"""
def probe(root):
    source=(V/'scripts/nocap.cpp').read_bytes()
    assert sha256(source).hexdigest()==(root/'source.sha256').read_text().strip()
    head,marker,_=source.decode().partition('int main(int argc,char**argv){')
    assert marker and 'struct Search:Algebra' in head
    (V/'ensayos').mkdir(exist_ok=True)
    out={}
    with tempfile.TemporaryDirectory(dir=V/'ensayos') as t:
        p=Path(t)
        (p/'probe.cpp').write_text(head+PROBE)
        compiler=shlex.split(os.environ.get('CXX','c++'))
        args=compiler+['-std=c++17','-O3','-Wall','-Wextra','-pedantic','probe.cpp','-o','probe']
        subprocess.run(args,cwd=p,check=True)
        for line in subprocess.check_output([p/'probe'],cwd=p).splitlines():
            i,rank,w=map(int,line.split())
            out.setdefault(i,[]).append((rank,w))
    assert sorted(out)==list(range(1,18))
    return out

def historical():
    table=[]
    for line in (V/'base/clean10/results/difference_tables.txt').read_text().splitlines():
        p=line.split()
        if p[0]=='kernel':
            factors=list(map(int,p[3:p.index('symmetries')]))
            m=prod(factors)//5
            assert m==int(p[1]) and factors[0]%5==0
            obj=dict(factors=factors,actions=int(p[-1]),rows={})
            table.append(obj)
        if p[0]=='1':
            obj['classes']=int(p[1])
            assert int(p[2])==m**4
        if p[0]=='prefix':
            r=tuple(map(int,p[2:6]))
            w=int(p[1])
            assert obj['rows'].setdefault(r,w)==w
    assert len(table)==17
    return table

def actions(dims):
    # A homomorphism out of a product of cyclic factors is specified by the
    # images of their generators. Each image must be killed by the order of
    # its domain factor. Its multiples must give disjoint cosets of the previous image.
    size=prod(dims)
    place=[prod(dims[:i]) for i in range(len(dims))]
    def plus(u,v):
        return sum(((u//p+v//p)%a)*p for p,a in zip(place,dims))
    add=[bytes(plus(u,v) for v in range(size)) for u in range(size)]
    cols=[]
    for j,d in enumerate(dims):
        gen=[]
        for x in range(1,size):
            if (x%5!=0)!=(j==0):continue
            cycle=[0]
            for _ in range(d):cycle.append(add[x][cycle[-1]])
            if cycle[-1]==0 and len(set(cycle))==d:gen.append(cycle[:-1])
        cols.append(gen)
    def visit(j,current):
        if j==len(dims):
            assert len(current)==size
            yield current
            return
        for powers in cols[j]:
            if any(z in current for z in powers[1:]):continue
            image=bytes(add[t][x] for t in powers for x in current)
            assert len(set(image))==len(image)
            yield from visit(j+1,image)
    yield from visit(0,b'\x00')

def fixed(A):
    # An orbit of d -> u*d needs a choice in the fibre of 2d that is
    # fixed by A raised to the cycle length. Other entries are then forced.
    u=A[1]%5
    todo={1,2,3,4}
    count=1
    while todo:
        d=todo.pop()
        r=d*u%5
        length=1
        while r!=d:
            todo.remove(r)
            length+=1
            r=r*u%5
        n=0
        for x in range(2*d%5,len(A),5):
            y=x
            for _ in range(length):y=A[y]
            n+=int(x==y)
        count*=n
    return count

def table(m,rank):
    return tuple((rank//(m**(4-i)))%m*5+2*i%5 for i in range(1,5))

def classes_for(m,reps,acts,old):
    # Reorder inputs so the same four output accesses work for every u.
    permutations={u:tuple((d*pow(u,-1,5)%5)-1 for d in range(1,5)) for u in (1,2,3,4)}
    transforms=[(A,*permutations[A[1]%5]) for A in acts]
    covered=set()
    sizes=Counter()
    for rank,w in reps:
        row=table(m,rank)
        orbit={(A[row[i]],A[row[j]],A[row[k]],A[row[l]]) for A,i,j,k,l in transforms}
        assert len(orbit)==w and min(orbit)==row
        assert covered.isdisjoint(orbit)
        covered.update(orbit)
        sizes[w]+=1
        canonical=min(orbit,key=lambda v:v[::-1])
        assert all(r==canonical and old[r]==w for r in orbit if r in old)
    assert len(covered)==m**4 and set(old)<=covered
    assert all(all(0<=x<5*m and x%5==2*d%5 for d,x in enumerate(r,1)) for r in covered)
    return sizes

def shards(root,index,factors,reps,allow_missing):
    paths=sorted(root.glob(f'g{index:02}_*.txt'))
    if not paths:
        assert allow_missing
        return 0,0
    stride=int(paths[0].read_text().splitlines()[0].split()[-3])
    assert len(paths)<=stride and (allow_missing or len(paths)==stride)
    m=prod(factors)//5
    records=0
    for i,path in enumerate(paths):
        assert path.name==f'g{index:02}_{i:03}.txt'
        lines=path.read_text().splitlines()
        hdr=lines[0].split()
        assert hdr==['type',str(index),'factors',*map(str,factors),'first-orbits',str(len(reps)),
                     'stride',str(stride),'start',str(i)]
        weights={table(m,rank):w for rank,w in reps[i::stride]}
        assert [x for x in lines if x.startswith('1 ')]==[f'1 {len(weights)} {sum(weights.values())}']
        for line in lines[1:]:
            p=line.split()
            if p[0] in ('prefix','penultimate','accepted'):
                assert weights[tuple(map(int,p[2:6]))]==int(p[1])
                records+=1
    return len(paths),records

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--partial',action='store_true',help='allow missing output shards for a pilot')
    parser.add_argument('--directory',type=Path,default=V/'registros/nocap')
    opt=parser.parse_args()
    sets=probe(opt.directory)
    count=batches=records=first=0
    print('Type m automorphisms fixed-point sum classes first-row families by orbit size')
    for index,data in enumerate(historical(),1):
        m=prod(data['factors'])//5
        acts=list(actions(data['factors']))
        assert len(acts)==len(set(acts))==data['actions']
        reps=sets[index]
        assert reps==sorted(reps)
        total=sum(map(fixed,acts))
        assert total==len(acts)*len(reps)==len(acts)*data['classes']
        spectrum=classes_for(m,reps,acts,data['rows'])
        b,n=shards(opt.directory,index,data['factors'],reps,opt.partial)
        print(index,m,len(acts),total,len(reps),sorted(spectrum.items()),flush=True)
        batches+=b;records+=n;count+=len(reps);first+=m**4
    print('First tables',first,'orbits',count,'shards checked',batches,'terminal rows placed',records)
    if opt.partial:print('PILOT only. Missing shards allowed.')
    else:
        assert batches==72 and records==484+72+6
        print('PASS all actions, fixed-point formula, exact disjoint orbit cover, batch multiplicities and terminal ownership.')
if __name__=='__main__':main()
