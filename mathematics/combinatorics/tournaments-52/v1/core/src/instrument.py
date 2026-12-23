"""Emit candidate proof requests from a fresh copy. The result is not trusted."""
from pathlib import Path
from hashlib import sha256
import sys
source=Path(sys.argv[1]).read_bytes()
if sha256(source).hexdigest()!='fe0629187fecfd4e3e8313ff482007ad3fe00268e6cd52f7a8b180ca6858f0b6':
    raise ValueError('wrong source for this transformation')
s=source.decode()
def change(old,new,n=1):
    global s
    if s.count(old)!=n:raise ValueError((old,s.count(old)))
    s=s.replace(old,new)
change('// BEGIN integer prices',r'''#include <cstdio>
static_assert(sizeof(int)==4);
namespace wire {
replay::Mass left{},right{};
unsigned long long sent=0;
void words(const int *v,size_t n){
    if(std::fwrite(v,4,n,stdout)!=n)throw std::runtime_error("pipe");
    sent+=n;
}
void put(int v){words(&v,1);}
void cut(const replay::Right& y){
    put(1);words(y.data(),231);words(left.data(),7);words(right.data(),7);
}
}
''')
change('wide u=limits(q,m,a,b);','wide u=limits(q,m,a,b);wire::left=a;wire::right=b;')
change('int ans=phi.intersect(a.q,r.n);','int ans=phi.intersect(a.q,r.n);if(ans)wire::cut(y);')
change('++s.trivial;return true;', '++s.trivial;wire::put(0);return true;',2)
change('++s.proof;return true;', '++s.proof;wire::put(0);return true;')
change('++s.splits;++s.kind[tab.deg[p]];',r'''++s.splits;++s.kind[tab.deg[p]];
        wire::put(2);wire::put(tab.bit[p]+(tab.deg[p]>=3?2048:0));wire::put(b);''')
change('s.exact++;return true;','s.exact++;wire::put(3);return true;')
change('++s.starts;','++s.starts;wire::put(i);wire::put(h);')
change('int main(int argc,char**argv){return replay::run(argc,argv);}',r'''int main(int argc,char**argv){
    static char buffer[65536];
    std::setvbuf(stdout,buffer,_IOFBF,sizeof buffer);
    std::cout.rdbuf(std::cerr.rdbuf());
    int r=replay::run(argc,argv);
    wire::put(-902);
    if(std::fflush(stdout)!=0)return 5;
    std::cerr<<"SENT "<<wire::sent<<" words"<<std::endl;
    return r;
}''')
with Path(sys.argv[2]).open('x') as out:out.write(s)
