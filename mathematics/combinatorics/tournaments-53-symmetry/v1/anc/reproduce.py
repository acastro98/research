"""Replay the finite checks for prime-order automorphisms on 53 vertices.

Python 3.9+, standard library. Run from the source root. No network access.
    python3 -B anc/reproduce.py
    python3 -B anc/reproduce.py prepare proof
    python3 -B anc/reproduce.py verify proof
    python3 -B anc/reproduce.py replay

The first command checks the source templates, scripts and reference data
without writing any files. Compare the digest to section 10.1 of the paper.
"prepare" writes the exact twenty files to a NEW directory for inspection.
"verify" tests a prepared copy, including all paths and reference outputs.
"replay" builds a fresh copy and runs the three checks, using CXX or c++.
For manual runs, cd proof after preparation. Keep assertions enabled.
    python3 -B check/run.py
    python3 -B relabel.py
    python3 -B audit/run.py
Optional, subject to compiler support: python3 -B check/run.py --sanitize

The C++17 sources are readable raw strings at the end of this module.
They generate every case. The three logs are comparison targets.
The Python scripts and data are read unchanged from the adjacent files.
The inner check/SHA256SUMS covers the primary programs and reference logs.
The paper binds all twenty prepared files, including that inner file.
"""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
PAPER = "812013d00cdad6c55c4b2b21c54da856793699f83486ed74be4bb728b92bf77a"
INPUTS = ("audit/example.py", "audit/fixed17.py", "audit/offset.py",
          "audit/run.py", "check/run.py", "relabel.py", "check/cyclic.log",
          "check/seventeen.log", "check/small.log")
PRIMARY = ("cyclic.cpp", "seventeen.cpp", "small.cpp", "blocks.hpp",
           "columns.hpp", "fixed.hpp", "offsets.hpp", "quotient.hpp",
           "run.py", "cyclic.log", "seventeen.log", "small.log")


def lines(entries):
    return b"".join((sha256(data).hexdigest() + "  " + name + "\n").encode("ascii")
                    for name, data in entries)


def digest(files):
    return sha256(lines(sorted(files.items()))).hexdigest()


def read_tree(folder):
    if folder.is_symlink() or not folder.is_dir():
        raise ValueError(f"Expected a directory: {folder}")
    files = {}
    for item in folder.rglob("*"):
        if item.is_symlink():
            raise ValueError(f"Unexpected link: {item}")
        if item.is_dir():
            continue
        if not item.is_file():
            raise ValueError(f"Unexpected entry: {item}")
        files[item.relative_to(folder).as_posix()] = item.read_bytes()
    return files


def inputs():
    files = {path: (ROOT / path).read_bytes() for path in INPUTS}
    files.update({path: src.encode("ascii") for path, src in CPP.items()})
    files["check/SHA256SUMS"] = lines((name, files["check/" + name]) for name in PRIMARY)
    if len(files) != 20 or digest(files) != PAPER:
        raise ValueError("Source or reference data differs from the paper")
    return files


def verify(folder, original):
    actual = read_tree(folder)
    different = [name for name in sorted(actual.keys() | original.keys())
                 if original.get(name) != actual.get(name)]
    if different or digest(actual) != PAPER:
        raise ValueError("Proof file mismatch: " + ", ".join(different))
    print("Verified", len(actual), "files in", folder, flush=True)


def prepare(folder, files):
    folder.mkdir()
    for path, data in sorted(files.items()):
        target = folder / path
        target.parent.mkdir(exist_ok=True)
        with target.open("xb") as f:
            f.write(data)
    verify(folder, files)


def replay(files):
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise ValueError("Run with Python assertions enabled")
    with tempfile.TemporaryDirectory(prefix="tournaments-", dir=Path.cwd()) as job:
        folder = Path(job) / "proof"
        prepare(folder, files)
        for script in ("check/run.py", "relabel.py", "audit/run.py"):
            subprocess.run([sys.executable, "-B", script], cwd=folder, check=True)
        verify(folder, files)


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="action")
    for action in ("prepare", "verify"):
        sub.add_parser(action).add_argument("folder", type=Path)
    sub.add_parser("replay")
    args = parser.parse_args()
    files = inputs()
    print("Proof manifest SHA-256", digest(files), flush=True)
    if args.action == "prepare":
        prepare(args.folder, files)
    elif args.action == "verify":
        verify(args.folder, files)
    elif args.action == "replay":
        replay(files)


# Literal C++17 templates, with all line endings and final newlines preserved.
CPP = {
    "audit/phase.cpp": r'''// An independent placement check for rows 1.22 and 1.26.
// Choose the A->B block first. Use largest translated masks for incoming
// blocks from C,D to B. Move the C,D contributions on the A side.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
#include <cstdint>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
using Bits = uint64_t;
using List = array<Bits,13>;
int masks[8192][13];
vector<int> greatest[14], diagonal;
int card(Bits x){ return __builtin_popcountll(x); }
void prepare(){
    for(int x=0;x<8192;x++){
        bool skew=!(x&1);
        for(int i=1;i<13;i++)if(((x>>i)&1)==((x>>(13-i))&1))skew=false;
        if(skew)diagonal.push_back(x);
        for(int t=0;t<13;t++)for(int s=0;s<13;s++)
            if((x>>((s+13-t)%13))&1)masks[x][t]+=1<<s;
        if(x==*max_element(masks[x],masks[x]+13))greatest[card(x)].push_back(x);
    }
    assert(diagonal.size()==64 && greatest[6].size()==132);
}
List column(int a,int b,int c,int d){
    List v;
    for(int t=0;t<13;t++)v[t]=masks[a][t]|(Bits(masks[b][t])<<13)|
        (Bits(masks[c][t])<<26)|(Bits(masks[d][t])<<39);
    return v;
}
// Test the six unoriented distances, then all triple representatives.
bool accept(const List& p,int fixed){
    for(int i=1;i<=6;i++){
        Bits r=p[0]&p[i];
        if(card(r)+fixed<11)return false;
        if(fixed && card(r)==10 && card(r&8191)!=5)return false;
    }
    for(int i=1;i<12;i++)for(int j=i+1;j<13;j++)
        if(card(p[0]&p[i]&p[j])+fixed<5)return false;
    return true;
}
void run(int id,int sizeC,int sizeD){
    long long ac=0,bc=0,placed=0,pairs=0,four=0,five=0;
    for(int ab:greatest[6]){
        int ba=0;
        for(int j=0;j<13;j++)if(!(masks[ab][j]&1))ba+=1<<j;
        assert(card(ba)==7);
        for(int i=0;i<13;i++)for(int j=0;j<13;j++)
            assert(((masks[ab][j]>>i)&1)+((masks[ba][i]>>j)&1)==1);
        vector<Bits> targetsB;
        for(int b:diagonal)for(int c:greatest[9])for(int d:greatest[4]){
            List v=column(ab,b,c,d);
            if(accept(v,0))targetsB.push_back(v[0]);
        }
        bc+=targetsB.size();
        for(int a:diagonal)for(int c:greatest[sizeC])for(int d:greatest[sizeD]){
            if(!accept(column(a,ba,c,d),1))continue;
            ++ac;
            // Each shift affects a whole source-to-A block, leaving B fixed.
            for(int i=0;i<13;i++)for(int j=0;j<13;j++){
                List p=column(a,ba,masks[c][i],masks[d][j]);
                placed+=targetsB.size();
                for(Bits z:targetsB){
                    bool good=true;
                    for(Bits target:p)if(card(z&target)<11){good=false;break;}
                    if(!good)continue;
                    pairs++;
                    int minimum=53;
                    for(int t=1;t<13 && minimum>=4;t++)
                        for(int s=0;s<t;s++)minimum=min(minimum,card(z&p[t]&p[s]));
                    four+=minimum>=4;
                    five+=minimum>=5;
                }
            }
        }
    }
    printf("1.%d %lld %lld %lld %lld %lld %lld\n",id,ac,bc,placed,pairs,four,five);
}
int main(){
    prepare();
    run(22,7,5);
    run(26,6,6);
}
''',

    "audit/scan13.cpp": r'''#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>
using namespace std;
using Row=array<int,5>;
using Matrix=array<Row,5>;
using Word=array<int,6>;
constexpr Row n{13,13,13,13,1};
constexpr int F=4;
const vector<pair<int,int>> pairs{{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};

int falling(int x,int a){
    int v=1;
    while(a--) v*=x--;
    return v;
}
struct Type{Row m; int size, mass;};
vector<Type> types;
vector<Row> shapes;
void compositions(int i, int left, Row a){
    if(i==5){
        if(left) return;
        int s=accumulate(a.begin(),a.end(),0);
        if(s==11) shapes.push_back(a);
        else {
            int w=1;
            for(int j=0;j<5;++j) w*=falling(n[j],a[j]);
            types.push_back({a,s,w});
        }
        return;
    }
    for(int q=0;q<=min(left,n[i]);++q){
        a[i]=q;
        compositions(i+1,left-q,a);
    }
}
template<size_t N> void show(array<int,N> a){
    cout<<"(";
    for(size_t j=0;j<N;++j) cout<<(j?", ":"")<<a[j];
    cout<<")";
}
struct Test{
    Matrix w{};
    Row degree{};
    int incoming(int from,int to)const{
        return n[from]-w[to][from]-(from==to);
    }
    bool fits(const Row &m, bool equality)const{
        // Determine both / only-first / only-second / neither from each block.
        int a=find(m.begin(),m.end(),2)-m.begin();
        int b=a;
        if(a==5){
            a=find(m.begin(),m.end(),1)-m.begin();
            b=find(m.begin()+a+1,m.end(),1)-m.begin();
        }
        for(const auto &r:shapes){
            bool ok=true;
            for(int i=0;i<5 && ok;++i){
                int first=incoming(i,a)-r[i], second=incoming(i,b)-r[i];
                int neither=n[i]-r[i]-first-second;
                if(min({first,second,neither})<0 || (r[i] && degree[i]<25)) ok=false;
            }
            if(!ok) continue;
            bool saturated=r[F]>0;
            for(int i=0;i<5;++i){
                // F is uniform on every moving orbit.
                if(r[i] && degree[i]==25 && w[F][i]) saturated=true;
            }
            for(int i=0;i<5 && ok;++i){
                int load=0;
                for(int j=0;j<5;++j) load+=incoming(i,j)*r[j];
                int slack=6*(n[i]-m[i])-r[i]-load;
                if(slack<0 || (i==F && equality && saturated && slack)) ok=false;
            }
            if(ok) return true;
        }
        return false;
    }
    void run(int k){
        vector<Row> perms;
        Row p{0,1,2,3,4};
        do {
            if(all_of(p.begin(),p.begin()+k,[k](int i){return i<k;})) perms.push_back(p);
        }while(next_permutation(p.begin(),p.begin()+4));
        for(int i=0;i<4;++i){
            w[i][i]=6;
            w[i][F]=(i>=k);
            w[F][i]=13*(i<k);
        }
        int deg=0,cls=0,means=0,pass=0,relaxed=0;
        for(int code=0;code<7529536;++code){ // 14^6
            Word t;
            int x=code;
            for(int l=5;l>=0;--l){
                auto [i,j]=pairs[l];
                w[i][j]=t[l]=x%14;
                w[j][i]=13-w[i][j];
                x/=14;
            }
            bool valid=true;
            for(int i=0;i<5;++i){
                degree[i]=52-accumulate(w[i].begin(),w[i].end(),0);
                if(degree[i]<24) {valid=false;break;}
            }
            if(!valid) continue;
            ++deg;
            for(auto perm:perms){
                Word other;
                for(int l=0;l<6;++l){
                    auto [i,j]=pairs[l];
                    other[l]=w[perm[i]][perm[j]];
                }
                if(other<t){valid=false;break;}
            }
            if(!valid) continue;
            ++cls;
            for(int j=0;j<5;++j){
                int in=0;
                for(int i=0;i<5;++i) {
                    assert(n[j]*incoming(i,j)==n[i]*w[i][j]);
                    in+=incoming(i,j);
                }
                assert(in==degree[j]);
            }
            vector<Row> need;
            for(auto &type:types){
                int mass=0;
                for(int i=0;i<5;++i){
                    int count=n[i];
                    for(int j=0;j<5;++j){
                        int val=w[i][j];
                        count*=falling(val,type.m[j]);
                    }
                    mass+=count;
                }
                int bound=type.size==2?11:(type.size==3?5:1);
                if(mass<bound*type.mass){valid=false;break;}
                if(type.size==2 && mass<12*type.mass) need.push_back(type.m);
            }
            if(!valid) continue;
            ++means;
            bool weak=true;
            for(auto &m:need) if(!fits(m,true)){
                valid=false;
                if(!fits(m,false)){weak=false;break;}
            }
            relaxed+=weak;
            if(!valid) continue;
            ++pass;
            cout<<"pass "<<k<<" "; show(t); cout<<" "; show(degree); cout<<" "<<need.size()<<"\n";
        }
        cout<<"summary "<<k<<" Counter({'degree': "<<deg<<", 'classes': "<<cls
            <<", 'means': "<<means<<", 'profiles': "<<pass<<"})\n";
        cerr<<"k "<<k<<" full "<<7529536<<" permutations "<<perms.size()
            <<" without singleton equality "<<relaxed<<"\n";
    }
};
int main(){
    for(int s:{2,3,4,11}) compositions(0,s,{});
    cerr<<"types "<<types.size()<<" shapes "<<shapes.size()<<"\n";
    for(int k=0;k<=2;++k) Test().run(k);
}
''',

    "check/blocks.hpp": r'''#pragma once
#include "quotient.hpp"
namespace blocks {
using namespace quotient;
using Mask=uint64_t;
using Column=array<Mask,13>;
constexpr Mask all=8191;
int wt(Mask a){return __builtin_popcountll(a);}
Mask bit(int i){return Mask(1)<<i;}
Mask rot(Mask a,int i){return ((a<<i)|(a>>(13-i)))&all;}
Mask neg(Mask a){
    Mask b=0;
    for(int i=0;i<13;i++)if(a&bit(i))b|=bit((13-i)%13);
    return b;
}
Mask reverse_block(Mask a){return all^neg(a&all);}
Column column(Mask a,Mask b,Mask c=0,Mask d=0){
    Column r{};
    for(int i=0;i<13;i++)
        r[i]=rot(a,i)|(rot(b,i)<<13)|(rot(c,i)<<26)|(rot(d,i)<<39);
    return r;
}
vector<Mask> sets[14],norm[14],skew;
void prepare(){
    for(Mask a=0;a<=all;a++){
        int n=wt(a),sum=0;
        for(int i=0;i<13;i++)if(a&bit(i))sum+=i;
        sets[n].push_back(a);
        if(sum%13==0)norm[n].push_back(a);
        if(n==6&&(neg(a)|a)==all-1)skew.push_back(a);
        require(reverse_block(reverse_block(a))==a,"reversal");
    }
    require(skew.size()==64,"skew count");
    for(int n=1;n<13;n++)
        require(norm[n].size()*13==sets[n].size()&&int(sets[n].size())==choose(13,n),"translation classes");
}
}
''',

    "check/columns.hpp": r'''#pragma once
#include "blocks.hpp"
namespace blocks {
// Precompute intersections for pairs with 0 and triples containing 0.
// A fixed source contributes separately and only when it beats every target.
struct Strip{
    Mask m;
    int hits[78]={};
    explicit Strip(Mask x):m(x){
        int l=0;
        for(int i=1;i<13;i++)hits[l++]=wt(x&rot(x,i));
        for(int i=1;i<13;i++)for(int j=1;j<i;j++)hits[l++]=wt(x&rot(x,i)&rot(x,j));
        require(l==78,"column index");
    }
};
using Form=array<Mask,4>;
vector<Strip> intern,external[14];
void strips(){
    for(Mask x:skew)intern.emplace_back(x);
    for(int k=0;k<=13;k++)for(Mask x:norm[k])external[k].emplace_back(x);
}
// Slots 0,1,2,3 are A,B,C,D or a permutation in the pure column checks.
template<class Consumer> void visit(const Row& sizes,int t,bool fixed,Consumer consume){
    auto list=[&](int i)->const vector<Strip>&{return i==t?intern:external[sizes[i]];};
    require(sizes[t]==6&&(!fixed||t==0),"internal column");
    int total=0,pairs=0,triples=0;
    for(auto &a:list(0))for(auto &b:list(1))for(auto &c:list(2))for(auto &d:list(3)){
        total++;
        auto count=[&](int i){return a.hits[i]+b.hits[i]+c.hits[i]+d.hits[i]+fixed;};
        bool valid=true;
        for(int i=0;i<12;i++){
            int n=count(i);
            // In these fixed cases F beats A alone.
            if(n<11||(fixed&&n==11&&a.hits[i]!=5)){valid=false;break;}
        }
        if(!valid)continue;
        pairs++;
        for(int i=12;i<78;i++)if(count(i)<5){valid=false;break;}
        if(!valid)continue;
        triples++;
        consume(Form{a.m,b.m,c.m,d.m});
    }
    cout<<" "<<total<<"/"<<pairs<<"/"<<triples;
    require(total>0,"empty column domain");
}
Column expand(const Form& x){return column(x[0],x[1],x[2],x[3]);}
bool four(const Column& p){
    for(int i=1;i<13;i++)for(int j=1;j<i;j++)for(int k=1;k<j;k++)
        if(!(p[0]&p[i]&p[j]&p[k]))return false;
    return true;
}
void single(const Model& m,int t){
    require(!m.w[4][t],"F absent");
    // Permute only the slots representing the sources. The internal slot is 0.
    Row v{6}; int h=1;
    for(int i=0;i<4;i++)if(i!=t)v[h++]=m.w[i][t];
    sort(v.begin()+1,v.begin()+4);
    static set<Row> done;
    cout<<" single "<<char('A'+t)<<" "<<v[1]<<v[2]<<v[3];
    if(done.count(v)){cout<<" reused\n";return;}
    int survivors=0;
    visit(v,0,false,[&](const Form& x){survivors+=four(expand(x));});
    cout<<" quartets "<<survivors<<"\n";
    require(!survivors,"single survivors");
    done.insert(v);
}
Row sizes(const Model& m,int t){
    Row v{};for(int i=0;i<4;i++)v[i]=m.in[i][t];
    return v;
}
void row18(const Model& m){
    require(m.degree[1]==25&&!m.w[4][1],"B degree");
    int sums=0,equalities=0,both=0;
    cout<<" tight BB";
    visit(sizes(m,1),1,false,[&](const Form& x){
        Column p=expand(x);
        bool test1=true,test2=true;
        for(int i=1;i<13;i++){
            Mask r=p[0]&p[i];
            if(wt(r)!=11)continue;
            for(int j=0;j<4;j++){
                int total=0;
                for(int s=0;s<4;s++)total+=wt((r>>(13*s))&all)*m.w[s][j];
                if(total<(j==1?77:65))test1=false;
            }
            Mask b=(r>>13)&all;
            for(int a=0;a<13;a++)if(b&bit(a))for(int c=0;c<a;c++)
                if((b&bit(c))&&wt(p[a]&p[c])!=12)test2=false;
        }
        sums+=test1;equalities+=test2;both+=test1&&test2;
    });
    cout<<" sums "<<sums<<" equality "<<equalities<<" both "<<both<<"\n";
    require(sums&&equalities&&!both,"BB survivors or missing positive");
}
void paired(const Model& m){
    require(m.w[4]==Row{13,0,0,0,0},"F beats A alone");
    vector<Form> left;
    map<Mask,vector<Form>> right;
    cout<<" paired A";
    visit(sizes(m,0),0,true,[&](Form x){left.push_back(x);});
    cout<<" B";
    visit(sizes(m,1),1,false,[&](Form x){right[x[0]].push_back(x);});
    long long joined=0,shifted=0,pairs=0,weak=0,strong=0;
    for(auto a:left){
        Column p=expand(a);
        for(auto b:right[reverse_block(a[1])]){
            joined++;
            for(int i=0;i<13;i++)for(int j=0;j<13;j++){
                shifted++;
                Mask q=b[0]|(b[1]<<13)|(rot(b[2],i)<<26)|(rot(b[3],j)<<39);
                bool ok=true;
                for(Mask r:p)if(wt(q&r)<11){ok=false;break;}
                if(!ok)continue;
                pairs++;
                int low=13;
                for(int s=1;s<13&&low>=4;s++)for(int t=0;t<s;t++)
                    low=min(low,wt(q&p[s]&p[t]));
                weak+=low>=4; strong+=low>=5;
            }
        }
    }
    cout<<" join "<<joined<<" shifted "<<shifted<<" AB "<<pairs<<" AAB4 "<<weak<<" AAB5 "<<strong<<"\n";
    require(shifted==169*joined&&weak>0&&strong==0,"paired survivors or missing positive");
}
}
''',

    "check/cyclic.cpp": r'''// Reproduction of the known full-cycle case. No pair or triple filter.
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#ifdef NDEBUG
#error Assertions are required.
#endif
using namespace std;
template<size_t P>
bool all_covered(bitset<P> d){
    // d contains the sources beating 0. Translation sends a chosen target to 0.
    auto moved=[&](size_t k){return (d<<k)|(d>>(P-k));};
    for(size_t i=1;i<P-2;i++){
        auto a=d&moved(i);
        for(size_t j=i+1;j<P-1;j++){
            auto b=a&moved(j);
            for(size_t k=j+1;k<P;k++)if((b&moved(k)).none())return false;
        }
    }
    return true;
}
uint64_t total=0,passed=0;
void enumerate(int i,bitset<53> d){
    if(i==27){
        total++;
        if(all_covered(d))passed++;
        return;
    }
    auto flip=d;
    enumerate(i+1,d.set(i));
    enumerate(i+1,flip.set(53-i));
}
int main(){
    bitset<67> qr;
    for(int i=1;i<67;i++)qr.set(i*i%67);
    assert(qr.count()==33);
    for(int i=1;i<67;i++)assert(qr[i]!=qr[67-i]);
    assert(all_covered(qr));
    bitset<53> bad;
    for(int i=1;i<=26;i++)bad.set(i);
    assert(!all_covered(bad));
    cout<<"Controls QR67 pass, interval53 fail\n";
    enumerate(1,{});
    cout<<"53-cycle "<<total<<" tested "<<passed<<" pass\n";
    assert(total==(uint64_t(1)<<26)&&!passed);
}
''',

    "check/fixed.hpp": r'''#pragma once
#include "blocks.hpp"
namespace blocks {
// For k=2, all witnesses for sets containing F come from W=U union V.
// Each array entry here is a predecessor set, restricted to W until full().
using Inner=array<Mask,26>;
Inner concatenate(const Column& a,const Column& b){
    Inner w;
    copy(a.begin(),a.end(),w.begin());
    copy(b.begin(),b.end(),w.begin()+13);
    return w;
}
bool self(const Column& p){
    for(int i=1;i<13;i++){
        Mask r=p[0]&p[i];
        if(wt(r)<5)return false;
        for(int j=1;j<i;j++)if(!(r&p[j]))return false;
    }
    return true;
}
bool inside(const Inner& w){
    for(int i=0;i<26;i++){
        require(wt(w[i])>=11&&!(w[i]&bit(i)),"internal column");
        for(int j=0;j<i;j++){
            require(bool(w[i]&bit(j))!=bool(w[j]&bit(i)),"internal arc");
            Mask r=w[i]&w[j];
            if(wt(r)<5)return false;
            for(int t=0;t<j;t++)if(!(r&w[t]))return false;
        }
    }
    return true;
}
vector<Inner> inner_choices(){
    vector<Inner> out;
    int count=0;
    for(Mask x:norm[6])for(Mask y:skew){
        auto a=column(y,x);
        if(!self(a))continue;
        count++;
        for(Mask z:skew){
            Inner w=concatenate(a,column(reverse_block(x),z));
            if(inside(w))out.push_back(w);
        }
    }
    cout<<"W first "<<count<<" both "<<out.size()<<"\n";
    require(count==12&&out.size()==52,"W coverage");
    return out;
}
bool one_more(const Column& a,const Inner& w){
    for(Mask u:w)if(wt(u&a[0])<5)return false;
    for(int i=0;i<26;i++){
        Mask r=a[0]&w[i];
        for(int j=1;j<13;j++)if(!(r&a[j]))return false;
        for(int j=0;j<i;j++)if(!(r&w[j]))return false;
    }
    return true;
}
int joint(const Column& a,const Column& b,const Inner& w){
    for(Mask v:b)if(wt(v&a[0])<5)return 0;
    for(int i=0;i<13;i++){
        Mask r=a[0]&b[i];
        for(Mask x:w)if(!(r&x))return 1;
        for(int j=1;j<13;j++)if(!(r&a[j]))return 1;
        for(int j=0;j<i;j++)if(!(r&b[j]))return 1;
    }
    return 2;
}
Inner full(const Column& a,const Column& b,const Inner& w){
    Inner p=w;
    for(int source=0;source<2;source++){
        auto add=column(reverse_block(a[0]>>(13*source)),reverse_block(b[0]>>(13*source)));
        for(int i=0;i<13;i++)p[13*source+i]|=add[i]<<26;
    }
    // Check the reverse arcs independently at every ordered pair of labels.
    for(int i=0;i<26;i++)for(int j=0;j<13;j++){
        require(bool(a[j]&bit(i))!=bool(p[i]&bit(26+j)),"A reversal");
        require(bool(b[j]&bit(i))!=bool(p[i]&bit(39+j)),"B reversal");
    }
    return p;
}
int minimum_triple(const Inner& p){
    int least=53;
    for(int i=0;i<26;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++)
        least=min(least,wt(p[i]&p[j]&p[k]));
    return least;
}
using Shape=pair<int,int>;
Shape sizes_in_W(const Model& m,int t){
    require(m.w[4]==Row{13,13,0,0,0},"k=2 fixed arcs");
    int u=m.w[2][3]==6?3:2,v=5-u;
    require(m.w[v][u]==6&&m.w[u][v]==7,"U and V orientation");
    return {m.in[u][t],m.in[v][t]};
}
void two(const vector<Model>& models){
    auto ws=inner_choices();
    using Lists=vector<vector<Column>>;
    map<Shape,Lists> candidates;
    for(const Model &m:models)for(int t:{0,1})candidates[sizes_in_W(m,t)].resize(ws.size());
    require(models.size()==16&&candidates.size()==14,"two sizes");
    for(auto& entry:candidates){
        int l=entry.first.first,r=entry.first.second;
        require(l>0&&l<13&&r>0&&r<13&&l+r>=11,"outside sizes");
        int tried=0,s=0,accepted=0;
        // A single common shift of this outside orbit. The second component has sum zero.
        for(Mask y:norm[r])for(Mask x:sets[l]){
            tried++;
            auto c=column(x,y);
            if(!self(c))continue;
            s++;
            for(size_t i=0;i<ws.size();i++)if(one_more(c,ws[i])){
                entry.second[i].push_back(c);
                accepted++;
            }
        }
        cout<<"shape "<<l<<" "<<r<<" tried "<<tried<<" self "<<s<<" accepted "<<accepted<<"\n";
    }
    int row=0;
    array<int,54> minima{};
    for(const Model &m:models){
        cout<<"2."<<++row;
        for(int x:word(m.w,{0,1,2,3}))cout<<" "<<x;
        const auto& left=candidates.at(sizes_in_W(m,0));
        const auto& right=candidates.at(sizes_in_W(m,1));
        int count=0,both=0,pairs=0,pass=0;
        for(size_t i=0;i<ws.size();i++){
            both+=!left[i].empty()&&!right[i].empty();
            for(auto& a:left[i])for(auto& b:right[i]){
                count++;
                int ok=joint(a,b,ws[i]);
                pairs+=ok>0;
                if(ok<2)continue;
                pass++;
                int low=minimum_triple(full(a,b,ws[i]));
                minima.at(low)++;
                require(low<5,"surviving W lift");
            }
        }
        cout<<" W "<<both<<" Cartesian "<<count<<" pairs "<<pairs<<" all-F "<<pass<<" pass 0\n";
    }
    cout<<"W triple minima";
    for(int i=0;i<5;i++)cout<<" "<<minima[i];
    cout<<"\n";
    require(minima[1]==1952&&minima[2]==3604&&minima[3]==352,"joint positive controls");
}
}
''',

    "check/offsets.hpp": r'''#pragma once
#include "blocks.hpp"
namespace blocks {
// T0,Uj tight implies no pair of its common predecessors can be a
// translate of a tight pair. Test every subset of enough candidate offsets.
bool compatible(Mask eligible,int need,const Mask forbid[13]){
    if(wt(eligible)<need)return false;
    for(Mask q=eligible;q;q=(q-1)&eligible){
        if(wt(q)!=need)continue;
        bool good=true;
        for(int j=0;j<13;j++)if((q&bit(j))&&(q&forbid[j])){good=false;break;}
        if(good)return true;
    }
    return false;
}
void offsets(const Model& m,int t,int u){
    require(t!=u && (!m.w[4][t]||!m.w[4][u]),"mixed endpoints");
    int need=156;
    for(int i=0;i<4;i++)need-=m.w[i][t]*m.w[i][u];
    require(need>0,"forced mixed pair");
    // Only the four moving caps are necessary here.
    bool possible[14][14]={};
    for(auto r:m.space.profiles)if(!r[4]){
        bool ok=true;
        for(int i=0;i<4;i++){
            int hits=inner_product(m.in[i].begin(),m.in[i].end(),r.begin(),0);
            if(hits>6*(13-(i==t)-(i==u))-r[i])ok=false;
        }
        if(ok)possible[r[t]][r[u]]=true;
    }
    int total=0,before=0,after=0,passed=0;
    for(Mask x:norm[m.w[t][u]])for(Mask y:skew)for(Mask z:skew){
        total++;
        Mask candidates=0,loops=0,forbid[13]={};
        for(int j=0;j<13;j++){
            Mask s=y&rot(x,j),v=reverse_block(x)&rot(z,j);
            if(!possible[wt(s)][wt(v)])continue;
            candidates|=bit(j);
            for(int i=0;i<13;i++)if(s&bit(i))forbid[j]|=rot(v,(13-i)%13);
            loops|=forbid[j]&bit(j);
        }
        before+=wt(candidates)>=need;
        after+=wt(candidates&~loops)>=need;
        passed+=compatible(candidates,need,forbid);
    }
    cout<<" offsets "<<char('A'+t)<<char('A'+u)<<" need "<<need<<" tested "<<total
        <<" eligible "<<before<<" after-self "<<after<<" pass "<<passed<<"\n";
    require(total>0&&passed==0,"offset survivors");
}
}
''',

    "check/quotient.hpp": r'''// Five orbit classes in both residual problems. Entries of w are wins per source.
#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
namespace quotient {
using namespace std;
using Row=array<int,5>;
using Matrix=array<Row,5>;
using Code=array<int,6>;
inline void require(bool test,const string& where){
    if(!test)throw runtime_error("failed check at "+where);
}
int choose(int n,int k){
    int v=1;
    for(int i=1;i<=k;i++)v=v*(n-i+1)/i;
    return v;
}
int combinations(const Row& r,const Row& m){
    int v=1;
    for(int i=0;i<5;i++)v*=choose(r[i],m[i]);
    return v;
}
struct Type{Row m;int count,minimum;};
struct Space{
    Row s;
    vector<Type> targets;
    vector<Row> profiles;
    void record(int pos,int left,Row m){
        if(pos<5){
            for(int i=0;i<=min(s[pos],left);i++){
                m[pos]=i;
                record(pos+1,left-i,m);
            }
        }else if(!left){
            int k=accumulate(m.begin(),m.end(),0);
            if(k==11)profiles.push_back(m);
            else targets.push_back({m,combinations(s,m),k==2?11:(k==3?5:1)});
        }
    }
    explicit Space(Row sizes):s(sizes){
        for(int k:{2,3,4,11})record(0,k,{});
    }
};
struct Model{
    const Space& space;
    Matrix w{},in{};
    Row degree{};
    explicit Model(const Space& s):space(s){}
    void finish(){
        for(int j=0;j<5;j++){
            degree[j]=0;
            for(int i=0;i<5;i++){
                in[i][j]=space.s[i]-w[j][i]-(i==j);
                require(in[i][j]*space.s[j]==w[i][j]*space.s[i],"incoming orientation");
                degree[j]+=in[i][j];
            }
        }
    }
    bool fits(int t,int u,const Row& r) const{
        for(int i=0;i<5;i++){
            int n=space.s[i],a=in[i][t],b=in[i][u];
            if(r[i]<max(0,a+b-n)||r[i]>min(a,b)||(r[i]&&degree[i]<25))return false;
            int hits=inner_product(in[i].begin(),in[i].end(),r.begin(),0);
            int cap=6*(n-(t==i)-(u==i))-r[i];
            if(hits>cap)return false;
            if(n==1 && hits<cap){
                if(r[i])return false;
                for(int j=0;j<5;j++)if(w[i][j]&&r[j]&&degree[j]==25)return false;
            }
        }
        return true;
    }
    // Return 0 if a mean fails, 1 if a forced pair fails, 2 if all tests pass.
    int level() const{
        vector<pair<int,int>> forced;
        for(const auto& type:space.targets){
            int sum=0;
            for(int i=0;i<5;i++)sum+=space.s[i]*combinations(w[i],type.m);
            if(sum<type.minimum*type.count)return 0;
            if(type.minimum==11&&sum<12*type.count){
                int t=0,u=4;
                while(!type.m[t])t++;
                while(!type.m[u])u--;
                forced.emplace_back(t,u);
            }
        }
        for(auto pair:forced){
            bool ok=false;
            for(const Row& r:space.profiles)if(fits(pair.first,pair.second,r)){ok=true;break;}
            if(!ok)return 1;
        }
        return 2;
    }
};
void check17(){
    Space space({17,17,17,1,1});
    set<array<int,3>> expected={{6,11,6},{7,10,7},{10,7,10},{11,6,11}};
    for(auto fg:vector<pair<int,int>>{{-1,-1},{-1,0},{0,-1},{0,1},{0,0}}){
        int degree=0,means=0;
        set<array<int,3>> actual;
        for(int a=0;a<=17;a++)for(int b=0;b<=17;b++)for(int c=0;c<=17;c++){
            Model m(space);
            m.w={Row{8,a,b},Row{17-a,8,c},Row{17-b,17-c,8},Row{},Row{}};
            m.w[3][4]=1;
            for(int i=0;i<3;i++)for(int j=3;j<=4;j++){
                bool win=i==(j==3?fg.first:fg.second);
                m.w[j][i]=17*win;
                m.w[i][j]=!win;
            }
            m.finish();
            if(*min_element(m.degree.begin(),m.degree.end())<23)continue;
            degree++;
            int level=m.level();
            means+=(level>0);
            if(level==2)actual.insert({a,b,c});
        }
        bool repeat=fg==make_pair(0,0);
        if(repeat)require(actual.size()==12,"repeat control");
        else require(actual==expected,"17 valencies");
        cout<<"17 fixed "<<fg.first<<" "<<fg.second<<" degree "<<degree<<" means "<<means
            <<" profiles "<<actual.size()<<(repeat?" (sink reduction control)":"")<<"\n";
    }
}
Code word(const Matrix& w,const array<int,4>& p){
    Code q{};int n=0;
    for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)q[n++]=w[p[i]][p[j]];
    return q;
}
vector<Model> list13(const Space& space,int k){
    vector<array<int,4>> group;
    array<int,4> id={0,1,2,3},p=id;
    do{
        bool ok=true;
        for(int i=0;i<4;i++)if((i<k)!=(p[i]<k))ok=false;
        if(ok)group.push_back(p);
    }while(next_permutation(p.begin(),p.end()));
    vector<Model> out;
    int degree=0,classes=0,means=0;
    // Generate all 14^6. Loop in a,b,d,c,h,j order for the historical row IDs.
    // The word being minimized is still (a,b,c,d,h,j).
    for(int a=0;a<=13;a++)for(int b=0;b<=13;b++)for(int d=0;d<=13;d++)
    for(int c=0;c<=13;c++)for(int h=0;h<=13;h++)for(int j=0;j<=13;j++){
        Model m(space);
        m.w={Row{6,a,b,c},Row{13-a,6,d,h},Row{13-b,13-d,6,j},Row{13-c,13-h,13-j,6},Row{}};
        for(int i=0;i<4;i++){
            m.w[i][4]=i>=k;
            m.w[4][i]=13*(i<k);
        }
        bool ok=true;
        for(int i=0;i<4;i++)if(accumulate(m.w[i].begin(),m.w[i].end(),0)>28)ok=false;
        if(!ok)continue;
        degree++;
        Code q=word(m.w,id);
        for(const auto &perm:group)if(word(m.w,perm)<q){ok=false;break;}
        if(!ok)continue;
        classes++;
        m.finish();
        require(*min_element(m.degree.begin(),m.degree.end())>=24,"13 degrees");
        int level=m.level();
        means+=level>0;
        if(level==2)out.push_back(m);
    }
    cout<<"13 k "<<k<<" degree "<<degree<<" canonical "<<classes
        <<" means "<<means<<" profiles "<<out.size()<<"\n";
    return out;
}
}
''',

    "check/seventeen.cpp": r'''// C++17. Inputs are generated. No unit quotient on C.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Assertions are required.
#endif
using namespace std;

using Bits = bitset<256>;
using Count = int64_t;
constexpr int N=17, full=(1<<N)-1;
int card(int m){return __builtin_popcount(m);}
int bit(int i){return 1<<(i%N);}
int rotate17(unsigned m,int t){return ((m<<t)&full)|(m>>(N-t));}

struct Shape{
    int mask; // targets hit by source 0
    int pred[N]={};
    int tri[120]={};
    Shape(int m):mask(m){
        for(int s=0;s<N;s++)
            for(int t=0;t<N;t++)
                if(m & bit(t+N-s)) pred[t] |= bit(s);
        int q=0;
        for(int i=1;i<N;i++)
            for(int j=1;j<i;j++)
                tri[q++]=card(pred[0]&pred[i]&pred[j]);
        assert(q==120);
    }
};
vector<Shape> skew, shapes[N];
vector<int> six;
Bits candidates[120][6]; // allowed Z by triple number and required contribution
void setup(){
    for(int m=0;m<=full;m++){
        int n=card(m);
        if(n==6) six.push_back(m);
        if(n==8 && !(m&1)){
            bool ok=true;
            for(int i=1;i<=8;i++)
                if(bool(m&bit(i))==bool(m&bit(N-i)))ok=false;
            if(ok)skew.emplace_back(m);
        }
        if(n<6 || n>11 || n==8 || n==9)continue;
        bool first=true;
        for(int i=1;i<N;i++) if(rotate17(m,i)<m)first=false;
        if(first)shapes[n].emplace_back(m);
    }
    assert(skew.size()==256 && six.size()==12376);
    assert(shapes[6].size()==728 && shapes[11].size()==728);
    assert(shapes[7].size()==1144 && shapes[10].size()==1144);
    for(int q=0;q<120;q++)
        for(int t=0;t<=5;t++)
            for(int z=0;z<256;z++)
                if(skew[z].tri[q]>=t)candidates[q][t].set(z);
}

bool cap(int u,int v,int w,int nb){
    // For (AB,AC,BC) = (6,11,6). Moving rows only.
    return 8*u+6*v+11*w <= 5*u+6*(17-u) &&
          11*u+8*v+6*w <= 5*v+6*(17-v-nb) &&
           6*u+11*v+8*w<= 5*w+6*(17-w-(2-nb));
}
struct Output{
    Count c4=0,c5=0,cc=0,caps=0,bc=0,minimum[18]={};
};

// Construct incidence by scanning all 51 moving sources. Each array entry
// lists all targets hit in C plus one marker for B0. No unknown A-A arcs used.
int explicit_min(const Shape &X,const Shape &Y,const Shape &Z,int U,int H){
    uint64_t hit[N+1]={};
    for(int i=0;i<N;i++){
        int m[3]={X.mask,Y.mask,Z.mask};
        for(int o=0;o<3;o++){
            uint64_t id=uint64_t(1)<<(o*N+i);
            for(int j=0;j<N;j++)
                if(m[o]&bit(j))hit[(i+j)%N] |= id;
            bool beats = o==0 ? (U&bit(i))!=0 :
                         o==1 ? (H&bit(i))!=0 :
                             (Y.mask&bit(i))==0;
            if(beats)hit[N]|=id;
        }
    }
    int low=51;
    for(int i=0;i<N;i++){
        assert(__builtin_popcountll(hit[i]&hit[N])>=11);
        for(int j=0;j<i;j++)
            low=min(low,__builtin_popcountll(hit[i]&hit[j]&hit[N]));
    }
    return low;
}
void extend(const Shape &X,const Shape &Y,const Shape &Z,Output &out){
    // B0 predecessors are U,H and the complement of the C targets hit by B0.
    int V=full^Y.mask;
    Bits allow[N][7];
    for(int i=0;i<N;i++){
        int w=card(Z.pred[i]&V);
        for(int j=0;j<256;j++){
            int v=card(Y.pred[i]&skew[j].mask);
            for(int u=0;u<=6;u++)
                if(u+v+w>11 || (u+v+w==11 && cap(u,v,w,1)))
                    allow[i][u].set(j);
        }
    }
    for(int U : six){
        Bits valid;valid.set();
        for(int i=0;i<N && valid.any();i++)
            valid &= allow[i][card(X.pred[i]&U)];
        if(valid.none())continue;
        for(int j=0;j<256;j++) if(valid[j]){
            int H=skew[j].mask;
            out.bc++;
            int low=51;
            for(int b=0;b<N;b++)
                for(int c=0;c<b;c++)
                    low=min(low,card(U&X.pred[b]&X.pred[c])+
                                card(H&Y.pred[b]&Y.pred[c])+
                                card(V&Z.pred[b]&Z.pred[c]));
            assert(low==explicit_min(X,Y,Z,U,H) && low<=17);
            if(low>=4 && !out.minimum[low])
                cout<<"witness min="<<low<<" X Y Z U H "
                    <<X.mask<<" "<<Y.mask<<" "<<Z.mask<<" "<<U<<" "<<H<<"\n";
            out.minimum[low]++;
        }
    }
}
void run(int k){
    Output out;
    for(const Shape &X : shapes[k]) for(const Shape &Y : shapes[N-k]){
        Bits four,five;four.set();five.set();
        for(int q=0;q<120 && four.any();q++){
            int val=X.tri[q]+Y.tri[q];
            four &= candidates[q][max(0,4-val)];
            five &= candidates[q][max(0,5-val)];
        }
        out.c4 += four.count();
        out.c5 += five.count();
        if(five.none())continue;
        for(int j=0;j<256;j++)if(five[j]){
            assert(k==11); // a CCC hit at k=10 defeats the expected early stop
            const Shape &Z=skew[j];
            bool cc=true,ok=true;
            for(int i=1;i<N;i++){
                int u=card(X.pred[i]&X.pred[0]);
                int v=card(Y.pred[i]&Y.pred[0]);
                int w=card(Z.pred[i]&Z.pred[0]);
                if(u+v+w<11) cc=false;
                if(u+v+w==11 && !cap(u,v,w,0))ok=false;
            }
            if(!cc)continue;
            out.cc++;
            if(!ok)continue;
            out.caps++;
            extend(X,Y,Z,out);
        }
    }
    if(k==10)assert(out.c4>0 && out.c5==0);
    if(k==11){
        assert(out.c5>0 && out.caps>0 && out.bc>0 && out.minimum[4]>0);
        for(int i=5;i<=17;i++)assert(out.minimum[i]==0);
    }
    cout<<"k="<<k<<" raw XYZ "<<shapes[k].size()*shapes[N-k].size()*256
        <<" CCC4 "<<out.c4<<" CCC5 "<<out.c5<<" CC "<<out.cc<<" cap "<<out.caps
        <<" BC "<<out.bc<<" BCC minimum frequencies (0..17)";
    for(auto count:out.minimum)cout<<" "<<count;
    cout<<endl;
}
int main(){
    setup();
    run(10); run(11);
}
''',

    "check/small.cpp": r'''#include "offsets.hpp"
#include "columns.hpp"
#include "fixed.hpp"
using namespace blocks;
void cover(int k,const vector<Model>& v){
    // One decisive test per row. Two letters = mixed tight offsets.
    // The routing table selects a test, never a set of cases to generate.
    const map<Code,string> route0={
        {{3,8,9,5,4,6},"AD"},
        {{3,8,9,6,4,7},"AB"},
        {{4,6,9,7,4,6},"BD"},
        {{4,8,8,5,6,6},"B"}
    };
    const map<Code,string> route1={
        {{3,8,9,5,4,6},"AD"},
        {{3,8,9,6,4,7},"AB"},
        {{4,5,10,7,4,5},"BD"},
        {{4,6,10,6,4,5},"AD"},
        {{4,6,9,7,4,6},"BD"},
        {{4,6,9,8,3,7},"BD"},
        {{4,7,9,6,4,6},"AD"},
        {{4,7,9,7,4,7},"AB"},
        {{4,7,9,8,3,8},"AB"},
        {{4,8,8,5,6,6},"B"},
        {{5,6,9,6,5,5},"C"},
        {{5,6,9,7,4,6},"C"},
        {{5,6,8,8,4,7},"D"},
        {{5,6,8,9,3,9},"BC"},
        {{5,7,7,3,9,4},"BC"},
        {{5,7,7,4,8,5},"C"},
        {{5,7,8,7,4,7},"AD"},
        {{5,7,8,8,4,8},"tight"},
        {{5,7,8,8,4,9},"BC"},
        {{5,7,8,9,3,9},"AB"},
        {{6,6,7,4,9,4},"BC"},
        {{6,6,8,4,9,3},"join"},
        {{6,6,8,5,7,4},"D"},
        {{6,7,7,3,9,3},"BD"},
        {{6,7,7,4,8,4},"D"},
        {{6,7,7,4,9,4},"join"}
    };
    const auto& route=k?route1:route0;
    require(v.size()==route.size(),"coverage");
    set<Code> seen;
    int row=0;
    for(const Model &m:v){
        Code q=word(m.w,{0,1,2,3});
        require(seen.insert(q).second,"duplicate word");
        string test=route.at(q);
        ++row;
        cout<<k<<"."<<row;
        for(auto val:word(m.w,{0,1,2,3}))cout<<" "<<val;
        if(test=="join")paired(m);
        else if(test=="tight")row18(m);
        else if(test.size()==1)single(m,test[0]-'A');
        else offsets(m,test[0]-'A',test[1]-'A');
    }
}
int main(){
    check17();
    prepare();strips();
    Space space({13,13,13,13,1});
    for(int k=0;k<2;k++)cover(k,list13(space,k));
    two(list13(space,2));
    cout<<"All 46 order-13 quotient words excluded.\n";
}
''',
}

if __name__ == "__main__":
    main()
