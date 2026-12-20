"""ER01, squared threshold 1949/800. No dependency on witness generation.
Run python3.11 -IBS verify.py for the integer proof. See guide.json for the second check.
"""
import argparse,sys,json,time,hashlib
from pathlib import Path
HERE=Path(__file__).resolve().parent
S=10**9
T=243625000
A=-2000000
B=1002000000

def need(ok,*reason):
    if not ok: raise ArithmeticError(*reason)
def reject(k):
    raise ValueError('only exact integers are allowed',k)
def distinct(pairs):
    out=dict(pairs)
    need(len(out)==len(pairs),'duplicate key')
    return out
def decode(blob):
    return json.loads(blob.decode('ascii'),parse_float=reject,parse_constant=reject,object_pairs_hook=distinct)
def digest(b):
    return hashlib.sha256(b).hexdigest()
def encode(row):
    return (json.dumps(row,separators=(',',':'),ensure_ascii=True,allow_nan=False)+'\n').encode('ascii')
def integer(x):return type(x) is int
def vector(x,n):return type(x) is list and len(x)==n and all(integer(a) for a in x)
def shape(row):
    need(type(row) is list and len(row)==6,'case format')
    t,l,u,params,k,tree=row
    need(integer(t) and t==T and t*800==1949*10**8,'mass')
    need(vector(l,2) and vector(u,2) and all(A<=x<y<=B for x,y in zip(l,u)),'rectangle')
    need(integer(k) and 0<=k<100,'slack')
    need(type(params) is list and 1<=len(params)<=64,'window count')
    n=len(params)
    for p in params:
        need(vector(p,9) and all(abs(x)<10**13 for x in p),'window format')
        wr,wi,br,bi,a,g,d,rho,r=p
        need(wr>0 and wi>r>0 and 0<a<rho<S and 0<d<S and 0<g<S and (br or bi),'window limits')
    need(type(tree) is dict and tree,'tree')
    intervals=[]
    for word,z in tree.items():
        m=len(word)
        need(0<m<=n and word.startswith('1') and set(word)<={'1','0'},'bit string')
        need(type(z) is list and len(z)==4,'leaf length')
        cs,tangent,adjust,margin=z
        need(type(cs) is list and len(cs)==m+1 and all(vector(c,2) for c in cs),'base coefficients')
        need(integer(tangent) and tangent>0 and integer(margin) and margin>0,'tangent or margin')
        need(type(adjust) is list,'adjustments')
        for pair in adjust:
            need(type(pair) is list and len(pair)==2,'correction format')
            i,co=pair
            need(integer(i) and 0<=i<=m and type(co) is list and 1<=len(co)<=m and all(vector(c,2) for c in co),'correction')
        num=int(word,2)
        intervals.append((num<<(n-m),(num+1)<<(n-m)))
    end=1<<(n-1)
    for l,r in sorted(intervals):
        need(l==end,'sign gap or overlap',l,end)
        end=r
    need(end==1<<n,'trailing sign gap')

def tile(rows):
    # A finite union of closed subsets of the square with disjoint interiors
    # and full area contains the whole square, including the boundary.
    rects=[(l,u) for _,l,u,*_ in rows]
    area=0
    for i,(l,u) in enumerate(rects):
        need(all(A<=x<y<=B for x,y in zip(l,u,strict=True)),'outside square')
        area+=(u[0]-l[0])*(u[1]-l[1])
        for a,b in rects[:i]:
            need(any(b[j]<=l[j] or u[j]<=a[j] for j in (0,1)),'overlap',i,l,u,a,b)
    need(area==(B-A)**2,'hole in square',area)
    return area

def evaluate(mode,rows,global_check):
    need(type(rows) is list and rows,'dataset')
    for row in rows:shape(row)
    if mode=='integer':
        sys.path.insert(0,str(HERE/'integer'))
        import rules as v,short
        d,h,theta=v.c.common()
        need(v.S==S and v.E==20 and len(theta)==2520 and len(d)==2446 and len(h)==2,'controls')
        intervals=[(min(q)-v.E,max(q)+v.E) for q in h]
        need(all(A<=x<y<=B for x,y in intervals),'coordinate range')
        print('integer, lag columns including slack, mark controls, ranges / 10^9',len(d)+1,len(theta),intervals)
        if global_check:
            short.check_spans()
            v.c.cover([r[1:4]+[r[5]] for r in rows],[[A+v.E,B-v.E]]*2)
            print('PASS closed vertical slabs and complete square')
        return v.verify,(d,h,theta)
    need(mode=='other','mode')
    sys.path.insert(0,str(HERE/'other'))
    import independent as alt
    d,h,theta=alt.a.common()
    need(alt.N==S and len(d)==3454 and len(theta)==3360 and h.shape==(2,3455),'controls')
    intervals=[(int(min(q))-1,int(max(q))+1) for q in h]
    need(all(A*alt.Q<=x*S<y*S<=B*alt.Q for x,y in intervals),'coordinate range')
    print('Hermite, lag columns including slack, mark controls, ranges / 2^27',len(d)+1,len(theta),intervals)
    if global_check:
        print('PASS area / 10^18 and no overlapping interiors',tile(rows))
    return alt.audit,(d,h,theta)
def run(args):
    start=time.monotonic()
    worker,stride=args.part
    need(0<=worker<stride,'worker')
    global_check=not bool(args.local)
    if args.library:sys.path[0:0]=[str(p.resolve()) for p in args.library]
    if global_check:
        blob=args.file.read_bytes()
        rows=decode(blob)
        print('file SHA256',digest(blob),'worker and modulus',worker,stride,flush=True)
    else:
        rows=[decode(p.read_bytes()) for p in args.local]
        print('LOCAL ONLY. No coverage assertion.')
    verify,controls=evaluate(args.mode,rows,global_check)
    selected=range(worker,len(rows),stride)
    need(len(selected)>0,'empty batch')
    totals=[0]*5
    words=0
    margin=None
    for i in selected:
        row=rows[i]
        counts=verify(row,controls)
        need(counts[:2]==(len(row[3]),len(row[5])),'case statistics')
        totals=[x+y for x,y in zip(totals,counts,strict=True)]
        words+=1<<(len(row[3])-1)
        low=min(r[3] for r in row[5].values())
        margin=low if margin is None else min(low,margin)
        print('CASE',i,digest(encode(row)),*counts,low,round(time.monotonic()-start,3),flush=True)
    print('SUM',args.mode,len(selected),*totals,words,margin)
    if not global_check:print('PASS local only')
    elif stride==1:print('PASS complete',args.mode,'R = 1949/800',len(rows))
    else:print('PASS shard',args.mode,worker,stride,len(rows))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--mode',choices=['integer','other'],default='integer')
    p.add_argument('--part',nargs=2,type=int,default=[0,1],metavar=('INDEX','STRIDE'))
    p.add_argument('--library',nargs='+',type=Path,help='private dependencies of the comparison implementation')
    f=p.add_mutually_exclusive_group()
    f.add_argument('--file',type=Path,default=HERE/'data.json')
    f.add_argument('--local',nargs='+',type=Path)
    run(p.parse_args())
