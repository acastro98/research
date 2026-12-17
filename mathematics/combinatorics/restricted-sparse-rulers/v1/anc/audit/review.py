from support import *
import json,sys,time

def review(common_data,packet):
    den,h,theta=common_data
    lo,hi,params,leaves=packet
    need(all(type(k)==int for k in lo+hi+[v for p in params for v in p]))
    box=Strip(h,lo,hi)
    X=[];beta=[]
    for i,rec in enumerate(params):
        B,G,F=mode(rec,den)
        normtest(box,B,rec[4],('a',i))
        normtest(box,G,rec[5],('g',i))
        X.append(F);beta.append(B)
    total=0;mixed=0
    for word,(cs,tangent) in leaves.items():
        n=len(word)
        need(n<=len(params) and len(cs)==n+1 and word.startswith('1') and set(word)<={'1','0'})
        need(all(word[:j] not in leaves for j in range(1,n)))
        need(type(tangent)==int and tangent>0 and all(type(v)==int for pair in cs for v in pair))
        fx=[X[j] if s=='1' else X[j][::-1] for j,s in enumerate(word)]
        total+=2**(len(params)-n)
        if tangent==N and simple(theta,fx,cs):continue
        full(box,theta,fx,params[:n],beta[:n],cs,tangent,word)
        mixed+=1
    need(total==2**(len(params)-1),'incomplete')
    return len(params),len(leaves),mixed,box.n,box.need

def square(h,data):
    # Every vertical slice between consecutive first-coordinate endpoints,
    # including its two ends, must cover the second-coordinate range.
    for a in range(2):
        need(big(h[a])*N+N<=1002000000*Q)
        need((-int(h[a].min())+1)*N<=2000000*Q)
    edges=sorted({-2000000,1002000000}|{p[0] for d in data for p in d[:2] if -2000000<p[0]<1002000000})
    for a,b in zip(edges,edges[1:]):
        sub=[(lo[1],hi[1]) for lo,hi,_,_ in data if lo[0]<=a and hi[0]>=b]
        current=-2000000
        while current<1002000000:
            current=max(v for u,v in sub if u<=current<v)

def main(path,first=0,step=1):
    ct=common()
    data=json.load(open(path,encoding='utf-8'))
    square(ct[1],data)
    a=time.time()
    for i in range(first,len(data),step):
        print(i,review(ct,data[i]),round(time.time()-a,2),flush=True)
    print('PASS index progression',first,step,len(data))
if __name__=='__main__':main(sys.argv[1],*map(int,sys.argv[2:]))

