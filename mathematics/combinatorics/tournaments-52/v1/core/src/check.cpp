// EP0902. Private integer verifier for the local target. C++17.
// Compile as ordinary, add -DDELETE_THREE for the two deletion families.
// Add -DCONTROLS to run the included negative and arithmetic controls.
// See TEST.md and CHECK.md. The predictor is never used for a sign test.
#ifdef NDEBUG
#error Enable assertions for this independent replay
#endif

// BEGIN census routines
// Standalone check of a regular eleven catalogue by individual orbit sizes.
// C++17. No external executable input, no dependence on the discovery code.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
#include <chrono>
#include <stdexcept>
using namespace std;
namespace independent{
using ll=long long;
using u64=uint64_t;
using Team=array<int,11>;
int weight(int i){return __builtin_popcount(i);}
void require(bool ok){if(!ok)throw runtime_error("invalid input or unproved step");}
double seconds(){
    static auto t=chrono::steady_clock::now();
    return chrono::duration<double>(chrono::steady_clock::now()-t).count();
}
// Number of labelled tournaments attaining the indicated vector of win
// counts. Relabelling the vector is a bijection. Sum over the first vertex's
// win subset and deduct the wins over it among the remaining vertices.
ll labelled(vector<int> a){
    static map<vector<int>,ll> memo;
    sort(a.begin(),a.end());
    if(a.empty())return 1;
    int n=int(a.size())-1;
    if(a.front()<0||a.back()>n)return 0;
    if(memo.count(a))return memo.at(a);
    ll out=0;
    for(int q=0;q<1<<n;q++)if(weight(q)==a[0]){
        vector<int> b;
        for(int i=1;i<=n;i++)b.push_back(a[i]-!(q&(1<<(i-1))));
        out+=labelled(b);
    }
    return memo[a]=out;
}
u64 encode(const Team&R,const Team&p){
    u64 c=0;
    for(int i=0;i<11;i++)for(int j=0;j<i;j++)
        c=c*2+((R[p[i]]>>p[j])&1);
    return c;
}
// Every copy admits this labelling: first an arbitrary player, then its
// victims, then its beaters. The number of ways to attain the minimum is
// exactly the automorphism order by composing with a fixed minimizer.
pair<u64,int> canonical(const Team&R){
    u64 best=~u64(0);int ways=0;
    Team order;
    for(int v=0;v<11;v++){
        order[0]=v;int l=1,r=6;
        for(int i=0;i<11;i++)if(i!=v){
            if(R[v]>>i&1)order[l++]=i;
            else order[r++]=i;
        }
        require(l==6&&r==11);
        do{
            // The first fifteen bits are determined before ordering the beaters.
            u64 a=0;
            for(int i=1;i<=5;i++)for(int j=0;j<i;j++)
                a=a*2+((R[order[i]]>>order[j])&1);
            if(a>(best>>40))continue;
            do{
                u64 q=encode(R,order);
                if(q<best){ways=0;best=q;}
                if(q==best)ways++;
            }while(next_permutation(order.begin()+6,order.end()));
        }while(next_permutation(order.begin()+1,order.begin()+6));
    }
    return {best,ways};
}
}
// END census routines

// BEGIN integer problem
// Integer problem, independent of the suggestion engine.
#include <array>
#include <vector>
#include <cstdint>
#include <stdexcept>
#include <fstream>
#include <iostream>
#include <numeric>
#include <algorithm>
#include <chrono>
#include <limits>
#include <functional>
#include <string>
namespace replay {
using std::array;
using std::min;
using std::max;
using std::vector;
using std::cout;
using std::endl;
using wide=std::int64_t;
inline void check(bool b){if(!b)throw std::runtime_error("invalid input or unproved step");}
inline double seconds(){
    static auto ref=std::chrono::steady_clock::now();
    return std::chrono::duration<double>(std::chrono::steady_clock::now()-ref).count();
}
#ifdef DELETE_THREE
constexpr bool deleted=true;
#else
constexpr bool deleted=false;
#endif
// All coordinates are indexed directly. Coordinates 0 to 230 have
// right sides, one of each for every 1-, 2- and 3-set, in that order.
constexpr int B[8]={0,11,66,231,396,726,1188,1650}, C=B[7], full=2047;
using Board=array<int,C>;
using Right=array<int,B[3]>;
using Mass=array<int,7>;
using Tourn=array<int,11>;
inline int size11(int x){return __builtin_popcount(x);}
inline bool has(int x,int y){return (x&y)==y;}
int choose(int n,int k){
    int v=1;
    for(int i=1;i<=k;i++)v=v*(n-i+1)/i;
    return v;
}
struct Sets {
    int bit[C]{},loc[7][2048]{},deg[C]{};
    // Each column may contain references to up to 6+15+20 rows.
    int below[C][41]{},len[C]{};
    int edge[11][10]{},fan[66][9]{},ends[66][2]{};
    int nbad[C]{},bad[C][7]{};
    Sets(){
        for(int h=0;h<7;h++){
            int top=B[h];
            for(int t=1;t<=full;t++)if(size11(t)==(h<3?h+1:h)){
                check(top<B[h+1]);
                bit[top]=t;deg[top]=h;loc[h][t]=top++;
            }
            check(top==B[h+1]);
        }
        for(int j=0;j<C;j++){
            for(int u=0;u<B[3];u++)if(has(bit[j],bit[u])){
                check(len[j]<41);
                below[j][len[j]++]=u;
            }
        }
        for(int i=0;i<11;i++){
            int k=0;
            for(int p=B[1];p<B[2];p++)if(has(bit[p],bit[i]))edge[i][k++]=p;
            check(k==10&&bit[i]==1<<i);
        }
        for(int p=B[1];p<B[2];p++){
            check(len[p]==3);
            ends[p][0]=below[p][0];ends[p][1]=below[p][1];
            int k=0;
            for(int t=B[2];t<B[3];t++)if(has(bit[t],bit[p]))fan[p][k++]=t;
            check(k==9);
        }
        for(int j=B[5];j<C;j++)for(int k=B[5];k<C;k++)if((bit[j]|bit[k])==full){
            check(nbad[j]<7);bad[j][nbad[j]++]=k;
        }
    }
} tab;
vector<Tourn> read(){
    std::ifstream in("rr.txt");check(bool(in));
    std::set<independent::u64> words;wide mass=0;
    vector<Tourn> ok;
    for(int n=0;n<1223;n++){
        wide info=0;
        for(int j=0;j<5;j++)check(bool(in>>info));
        Tourn out{},d{};
        for(int &v:out)check(bool(in>>v)&&v>=0&&v<full&&size11(v)==5);
        for(int i=0;i<11;i++){
            check(!(out[i]>>i&1));
            for(int j=0;j<11;j++)if(out[i]>>j&1){
                check(!(out[j]>>i&1));
                d[j]|=1<<i;
            }
        }
        auto [code,ways]=independent::canonical(out);
        check(ways>0&&39916800%ways==0&&words.insert(code).second);
        mass+=39916800/ways;
        bool good=true;
        for(int i=0;i<11;i++)for(int j=0;j<i;j++)if(!(d[i]&d[j]))good=false;
        if(good)ok.push_back(out);
    }
    std::string extra;check(!(in>>extra)&&in.eof()&&ok.size()==551);check(words.size()==1223&&mass==independent::labelled(vector<int>(11,5)));
    check(mass==48251508480LL);return ok;
}
struct Root {
    Right rhs;
    int legal[C]{};
    int k0[C]{};
    Root(const Tourn&out){
        for(int j=0;j<B[3];j++){
            int v=0;
            for(int r:out)v+=has(r,tab.bit[j]);
            rhs[j]=(j<B[1]?25:j<B[2]?12:5)-v;
            if(j<B[1])check(rhs[j]==20);
            else if(j<B[2])check(8<=rhs[j]&&rhs[j]<=11);
        }
        for(int j=B[3];j<C;j++){
            int y=full^tab.bit[j];
            legal[j]=1;
            for(int i=0;i<11;i++)if(!(y&(~out[i])&(~(1<<i))))legal[j]=0;
            if(j>=B[6]){
                int l=tab.loc[5][y];check(tab.len[l]==25);
                // Sum P(k) on exterior ordinary hits. First sum the constants.
                int w=0;
                for(int u=0;u<25;u++){
                    int p=tab.below[l][u];
                    w+=rhs[p]*(p<B[1]?-3:p<B[2]?2:-1);
                }
                k0[j]=w;
            }
        }
    }
};
struct Profile {
    Mass n{};
    int J,g,ordinary;
    Profile(int empty,int three,int four,int five,int positive):g(positive){
        check(empty>=0&&three>=0&&four>=0&&five>=0);
        if(deleted)check(three==1&&empty==0&&((four==0&&(five==1||five==2))||(four==1&&five==0)));
        n[3]=three;n[4]=four;n[5]=five;n[6]=39-empty-three-four-five;
        ordinary=39-empty-(deleted?three:0);
        check(n[6]>=0&&n[6]<=39);
        // Sum the right sides. The internal team has 11 rows of size five.
        for(int r=1;r<=3;r++){
            n[r-1]=11*choose(5,r)-choose(11,r)*(r==1?25:r==2?12:5);
            for(int h=3;h<=6;h++)if(!(deleted&&h==3&&r<3))
                n[r-1]+=n[h]*choose(h,r);
        }
        J=n[0];check(J==14-6*empty-(deleted?6:3)*three-2*four-five);
        check(1<=g&&g<=min(11,J));
    }
};
struct Bounds {
    Board lo{},hi{};
    Bounds(const Profile&r,const Root&w,int mask){
        check(size11(mask)==r.g);
        for(int j=0;j<11;j++)if(has(mask,tab.bit[j])){
            lo[j]=1;hi[j]=r.J-r.g+1;
        }
        for(int j=B[1];j<B[2];j++)hi[j]=has(mask,tab.bit[j])?39:0;
        for(int j=B[2];j<B[3];j++)hi[j]=39;
        for(int h=3;h<=6;h++)if(r.n[h]){
            for(int j=B[h];j<B[h+1];j++)if(w.legal[j]){
                if(h==6||has(mask,tab.bit[j])||(deleted&&h==3&&size11(mask|tab.bit[j])<=(r.J==7?7:9)))
                    hi[j]=r.n[h];
            }
        }
    }
    Bounds()=default;
    bool totals(const Mass& m){
        for(int h=0;h<7;h++){
            int a=-m[h],b=-m[h];
            for(int j=B[h];j<B[h+1];j++){
                if(lo[j]>hi[j])return false;
                a+=lo[j];b+=hi[j];
            }
            if(a>0||b<0)return false;
            if(a==b)continue;
            for(int j=B[h];j<B[h+1];j++){
                int l=max(lo[j],hi[j]-b);
                hi[j]=min(hi[j],lo[j]-a);
                lo[j]=l;
            }
        }
        return true;
    }
};
}
// END integer problem

// BEGIN implied bounds
namespace replay {
inline int up(int a,int b){return a>0?(a+b-1)/b:0;}
struct Implied {
    Bounds& q;
    const Profile& r;
    const Root& w;
    int a[11]{},t[11]{},load[66]{},freeLoad=0;
    bool changed=false;
    bool keep(int j,int low,int high){
        if(high<q.hi[j]){q.hi[j]=high;changed=true;}
        if(low>q.lo[j]){q.lo[j]=low;changed=true;}
        return q.hi[j]>=q.lo[j];
    }
    template<int n>bool constrain(const int (&vars)[n],int l,int u,int low,int high){
        l=max(l,low);u=min(u,high);
        if(u<l)return false;
        int surplus=high-l,slack=u-low;
        for(int p:vars)if(!keep(p,q.hi[p]-surplus,q.lo[p]+slack))return false;
        return true;
    }
    // X through i plus the defect load is exactly 5 e_i.
    bool point(int i){
        int l=0,u=0;
        for(int p:tab.edge[i]){l+=q.lo[p];u+=q.hi[p];}
        if(!keep(i,up(l+a[i],5),(u+a[i]+freeLoad)/5))return false;
        return constrain(tab.edge[i],5*q.lo[i]-a[i]-freeLoad,5*q.hi[i]-a[i],l,u);
    }
    // T_i - S_p >= 0 expressed directly on x, e and the small columns.
    // Extra non-deleted hits can only decrease this difference.
    int allowance(int i,int p)const{
        return 2+(12-w.rhs[p])+10*q.hi[i]-t[i]+load[p]+int(deleted);
    }
    bool pair(int p){
        int l=0,u=0;
        for(int j:tab.fan[p]){l+=q.lo[j];u+=q.hi[j];}
        int k=3-(12-w.rhs[p])-load[p];
        int floor=up(l-k-int(deleted),4),cap=u-k+freeLoad;
        for(int i:tab.ends[p])cap=min(cap,allowance(i,p));
        if(cap<0||!keep(p,floor,cap/4))return false;
        return constrain(tab.fan[p],k+4*q.lo[p]-freeLoad,k+4*q.hi[p]+int(deleted),l,u);
    }
    // Necessary per-point lower bound on 5 e_i if j were used once more.
    bool fits(int j,int d)const{
        for(int z=0;z<tab.deg[j];z++){
            int i=tab.below[j][z],cost=a[i]+d;
            if(cost>5*q.hi[i])return false;
            for(int p:tab.edge[i]){
                int b=has(tab.bit[j],tab.bit[p])?d:0;
                int v=max(q.lo[p],up(load[p]+b+9-w.rhs[p]-int(deleted),4));
                if(v>q.hi[p]||4*v>allowance(i,p)+b-d*(9-d)/2)return false;
                cost+=v;
            }
            if(cost>5*q.hi[i])return false;
        }
        return true;
    }
    // Number of ordinary hits disjoint from a given triple.
    int misses(int j)const{
        int k=r.ordinary-w.rhs[j];
        if(deleted)k+=q.hi[B[3]+j-B[2]];
        for(int z=0;z<6;z++){
            int v=tab.below[j][z];
            k+=v<B[1]?-(w.rhs[v]+q.lo[v]):w.rhs[v]+q.hi[v];
        }
        return k;
    }
    bool run(){
        if(!q.totals(r.n))return false;
        for(int j=B[5];j<C;j++)if(q.lo[j]){
            for(int k=0;k<tab.nbad[j];k++)if(!keep(tab.bad[j][k],0,0))return false;
        }
        constexpr int h0=deleted?4:3;
        for(int h=h0;h<6;h++)if(r.n[h]){
            int d=6-h;freeLoad+=d*r.n[h];
            for(int j=B[h];j<B[h+1];j++)if(q.lo[j]){
                int value=d*q.lo[j];freeLoad-=value;
                for(int z=0;z<h;z++){
                    int i=tab.below[j][z];a[i]+=value;t[i]+=value*(9-d)/2;
                }
                for(int z=h;z<h*(h+1)/2;z++)load[tab.below[j][z]]+=value;
            }
        }
        check(freeLoad>=0);
        do{
            changed=false;
            for(int i=0;i<11;i++)if(!point(i))return false;
            for(int p=B[1];p<B[2];p++)if(!pair(p))return false;
        }while(changed);
        if(freeLoad)for(int h=h0;h<6;h++)if(r.n[h]){
            for(int j=B[h];j<B[h+1];j++)
                if(q.hi[j]>q.lo[j]&&!fits(j,6-h))q.hi[j]=q.lo[j];
        }
        Right room;
        for(int j=B[2];j<B[3];j++){
            int u=misses(j);
            if(!keep(j,0,u))return false;
            room[j]=u-q.lo[j];
        }
        // If hit H occurs, use k=|H' intersect complement(H)| for every
        // ordinary H'. P(k)=4,1,0,0,0 at k=0..4, and k=5 is forbidden.
        for(int j=B[6];j<C;j++)if(q.hi[j]){
            int cap=q.hi[j],v=tab.loc[5][full^tab.bit[j]];
            int p=w.k0[j]+4*r.ordinary+int(deleted);
            for(int z=0;z<5;z++)p-=3*q.lo[tab.below[v][z]];
            for(int z=5;z<15;z++)p+=2*q.hi[tab.below[v][z]];
            for(int z=15;z<25;z++){
                int k=tab.below[v][z];p-=q.lo[k];
                cap=min(cap,room[k]);
            }
            if(!keep(j,0,min(cap,max(0,p/4))))return false;
        }
        return q.totals(r.n);
    }
};
}
// END implied bounds

// BEGIN integer prices
namespace replay {
struct Linear {
    Board weight;
    wide target=0;
    Linear()=default;
    Linear(const Right& alpha,const Root& w,const Bounds&q,const Mass&m){
        for(int i=0;i<B[3];i++){
            check(alpha[i]>=-(1<<23)&&alpha[i]<=(1<<23));
            target+=wide(alpha[i])*w.rhs[i];
            weight[i]=-alpha[i];
        }
        // Every implicit coefficient below is multiplied only by zero.
        for(int h=3;h<=6;h++)if(m[h])for(int j=B[h];j<B[h+1];j++)if(q.hi[j]){
            if(deleted&&h==3){weight[j]=alpha[tab.loc[2][tab.bit[j]]];continue;}
            int v=0;
            for(int i=0;i<tab.len[j];i++)v+=alpha[tab.below[j][i]];
            weight[j]=v;
        }
    }
    // Propose two scalar prices by weighted selection. Only the subsequent
    // inequalities on all columns matter. No optimality assumption is used.
    std::pair<int,int> suggest(int h,int demand,const Bounds&q)const{
        int pos[462],n=0;
        for(int j=B[h];j<B[h+1];j++){
            demand-=q.lo[j];if(q.hi[j]>q.lo[j])pos[n++]=j;
        }
        if(!n){check(demand==0);return {0,0};}
        int left=0,right=n,big=1<<29,small=-(1<<29);
        while(left<right){
            int p=weight[pos[(left+right)/2]],l=left,r=right,k=l;
            int better=0,equal=0;
            while(k<r){
                int j=pos[k],v=weight[j],c=q.hi[j]-q.lo[j];
                if(v>p){std::swap(pos[l++],pos[k++]);better+=c;}
                else if(v<p)std::swap(pos[k],pos[--r]);
                else{equal+=c;k++;}
            }
            if(demand<better){right=l;small=p;}
            else if(demand>better+equal){left=r;demand-=better+equal;big=p;}
            else{
                if(demand==better){
                    for(int i=left;i<l;i++)big=min(big,weight[pos[i]]);
                    return {p,big};
                }else if(demand==better+equal){
                    for(int i=r;i<right;i++)small=max(small,weight[pos[i]]);
                    return {small,p};
                }
                return {p,p};
            }
        }
        throw std::runtime_error("inconsistent mass");
    }
    static wide box(int w,int a,int b){return wide(w)*(w>0?b:a);}
    // The total-mass equation makes either price admissible. Use independent
    // upper bounds at both prices and check equality before sharing slack.
    wide limits(const Bounds&q,const Mass&m,Mass&a,Mass&b)const{
        wide v=0;
        for(int h=0;h<7;h++)if(m[h]){
            auto [l,r]=suggest(h,m[h],q);
            check(l<=r&&l>=-(1<<29)&&r<=1<<29);
            a[h]=l;b[h]=r;
            wide u=wide(l)*m[h],z=wide(r)*m[h];
            for(int j=B[h];j<B[h+1];j++)if(q.hi[j]){
                u+=box(weight[j]-l,q.lo[j],q.hi[j]);
                if(l!=r)z+=box(weight[j]-r,q.lo[j],q.hi[j]);
            }
            check(l==r||u==z);
            v+=u;
        }
        return v;
    }
    int intersect(Bounds&q,const Mass&m,wide* bound=nullptr)const{
        Mass a{},b{};
        wide u=limits(q,m,a,b);
        if(bound)*bound=u;
        if(u<target)return -1;
        wide slack=u-target;
        int n=0;
        for(int h=0;h<7;h++)if(m[h]){
            for(int j=B[h];j<B[h+1];j++)if(q.hi[j]>q.lo[j]){
                int v=weight[j],x=v-a[h],y=b[h]-v;
                wide width=q.hi[j]-q.lo[j];
                if(width*x>slack){
                    q.lo[j]=q.hi[j]-int(slack/x);n=1;
                }
                if(width*y>slack){
                    q.hi[j]=q.lo[j]+int(slack/y);n=1;
                }
                check((x<=0||y<=0)&&q.hi[j]>=q.lo[j]);
            }
        }
        return n;
    }
};
}
// END integer prices

// BEGIN proposal tables
#include <iostream>
#include <fstream>
#include <cassert>
#include <array>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <numeric>
#include <map>
#include <set>
#include <tuple>
#include <cstring>
#include <chrono>
#include <sstream>
using namespace std;
namespace incidence {
inline double elapsed(){
    static auto t=chrono::steady_clock::now();
    return chrono::duration<double>(chrono::steady_clock::now()-t).count();
}
constexpr int U=2047,N=11,NP=55,NT=165,NS=462;
int pop(int x){return __builtin_popcount(x);}
int pbit(int x){return __builtin_ctz(x);}
template<typename F> inline void bits(int mask,F f){for(int i=mask;i;i&=i-1)f(pbit(i));}
template<int k> using Vec=array<int,k>;
using Row=Vec<N>;using Pair=Vec<NP>;using Tri=Vec<NT>;
Vec<NP> pairs;Vec<NT> triples;Vec<NS> small;
int ids[2048];
Vec<2> vp[NP];Vec<3> vt[NT],pt[NT];Vec<9> tp[NP];
Vec<10> pl[NS],tl[NS];Vec<15> pb[NS];Vec<20> tb[NS];Vec<5> vl[NS];Vec<6> vb[NS];
int pairid(int i,int j){return ids[(1<<i)|(1<<j)];}
void setup(){
    int n[12]{};
    for(int q=0;q<2048;q++){
        int i=ids[q]=n[pop(q)]++;int k=0;
        if(pop(q)==2){pairs[i]=q;bits(q,[&](int v){vp[i][k++]=v;});}
        if(pop(q)==3){triples[i]=q;bits(q,[&](int v){vt[i][k]=v;pt[i][k++]=ids[q^(1<<v)];});}
        if(pop(q)==5){small[i]=q;bits(q,[&](int v){vl[i][k++]=v;});k=0;bits(U^q,[&](int v){vb[i][k++]=v;});}
    }
    for(int i=0;i<NP;i++){
        int k=0;
        for(int j=0;j<NT;j++)if(!(pairs[i]&~triples[j]))tp[i][k++]=j;
        assert(k==9);
    }
    for(int i=0;i<NS;i++){
        int l=0,b=0;
        for(int j=0;j<NP;j++){
            if(!(pairs[j]&~small[i]))pl[i][l++]=j;
            if(!(pairs[j]&small[i]))pb[i][b++]=j;
        }
        assert(l==10&&b==15);l=b=0;
        for(int j=0;j<NT;j++){
            if(!(triples[j]&~small[i]))tl[i][l++]=j;
            if(!(triples[j]&small[i]))tb[i][b++]=j;
        }
        assert(l==10&&b==20);
    }
}
}
// END proposal tables

// BEGIN numerical proposal
#include <cmath>
#include <random>
using namespace incidence;
template<class A>auto total(const A &a){return accumulate(a.begin(),a.end(),typename A::value_type(0));}
template<class A,class B>auto dotlist(const A&a,const B&b){
    typename A::value_type x=0;
    for(int i:b)x+=a[i];
    return x;
}
int binom(int n,int r){
    if(n<r||r<0)return 0;
    int a=1;for(int i=1;i<=r;i++)a=a*(n+1-i)/i;return a;
}
template<int k>struct Tables{
    static constexpr int n=k==3?165:k==4?330:462;
    Vec<n> mask;
    array<Vec<k>,n> pt1;
    array<Vec<k*(k-1)/2>,n> pt2;
    array<Vec<k*(k-1)*(k-2)/6>,n> pt3;
    void init(){
        int t=0;
        for(int m=0;m<2048;m++)if(pop(m)==k){
            mask[t]=m;
            int c=0;
            bits(m,[&](int i){pt1[t][c++]=i;});
            c=0;
            for(int i=0;i<NP;i++)if(!(pairs[i]&~m))pt2[t][c++]=i;
            assert(c==int(pt2[t].size()));
            c=0;
            for(int i=0;i<NT;i++)if(!(triples[i]&~m))pt3[t][c++]=i;
            assert(c==int(pt3[t].size()));
            t++;
        }
        assert(t==n);
    }
};
Tables<3> t3;Tables<4> t4;Tables<5> t5;Tables<6> t6;
Vec<10> pv[N];
void init(){
    setup();t3.init();t4.init();t5.init();t6.init();
    for(int i=0;i<N;i++){
        int t=0;
        for(int k=0;k<NP;k++)if(pairs[k]>>i&1)pv[i][t++]=k;
        assert(t==10);
    }
    for(int j=0;j<NS;j++)assert((t6.mask[j]^t5.mask[NS-1-j])==U);
}
template<int k>using Vecd=array<double,k>;
using R1=Vecd<11>;using R2=Vecd<55>;using R3=Vecd<165>;
using ll=long long;
struct Params{
    int n[7]{};
    double mu[7]{};
    double inv[4][4][4]{};
    double theta,rho,tau,eta=.2;
    Params(int a,int b,double t=.5,double r=4,double f4=.35,double f5=.25,double omega=1.65,double re=.2,int c3=0,double f3=.45):
        theta(t),rho(r),tau(omega),eta(re){
        n[3]=c3;n[4]=a;n[5]=b;n[6]=39-a-b-c3;mu[3]=c3?f3:0;
        mu[4]=a?f4:0;mu[5]=b?f5:0;mu[6]=1;
        for(int j=1;j<=3;j++){
            double K[4][4]{};
            for(int d=j;d<=3;d++){
                inv[j][d][d]=1;
#ifdef DELETE_THREE
                K[d][d]=d==1?eta:d==2?theta:rho+mu[3];
                for(int k=j;k<=3;k++)for(int h=4;h<=6;h++)
#else
                K[d][d]=d==1?eta:d==2?theta:rho;
                for(int k=j;k<=3;k++)for(int h=3;h<=6;h++)
#endif
                    K[d][k]+=mu[h]*binom(h-j,k-j)*binom(11-d-j,h-d);
            }
            for(int d=j;d<=3;d++){
                double v=K[d][d];assert(v>0);
                for(int k=j;k<=3;k++){K[d][k]/=v;inv[j][d][k]/=v;}
                for(int l=j;l<=3;l++)if(l!=d){
                    double x=K[l][d];
                    for(int k=j;k<=3;k++){K[l][k]-=x*K[d][k];inv[j][l][k]-=x*inv[j][d][k];}
                }
            }
        }
    }
};
template<int h>struct Group{
    static constexpr int n=Tables<h>::n;
    Vecd<n> m{},dm;
    double shift;
    void residual(const Params&P,const Tables<h>&t,R1&a,R2&b,R3&c){
        int count=P.n[h];
        if(!count){shift=0;return;}
        shift=(count-total(m))/n;
#ifdef DELETE_THREE
        if constexpr(h==3){for(int j=0;j<n;j++)c[j]-=m[j];return;}
#endif
        R3 g{};R2 p;R1 w;
        if constexpr(h==6){
            for(int j=0;j<n;j++)for(int i:tl[n-1-j])g[i]+=m[j];
            for(int i=0;i<NP;i++)p[i]=dotlist(g,tp[i])/3;
            for(int i=0;i<N;i++)w[i]=dotlist(p,pv[i])/4;
            double sum=total(m);
            for(int i=0;i<NT;i++)c[i]+=g[i]+dotlist(w,vt[i])-dotlist(p,pt[i])-sum;
            for(int i=0;i<NP;i++)b[i]+=dotlist(w,vp[i])-p[i]-sum;
            for(int i=0;i<N;i++)a[i]+=w[i]-sum;
        }else{
            for(int j=0;j<n;j++)for(int i:t.pt3[j])g[i]+=m[j];
            for(int i=0;i<NP;i++)p[i]=dotlist(g,tp[i])/(h-2);
            for(int i=0;i<N;i++)w[i]=dotlist(p,pv[i])/(h-1);
            for(int i=0;i<NT;i++)c[i]-=g[i];
            for(int i=0;i<NP;i++)b[i]-=p[i];
            for(int i=0;i<N;i++)a[i]-=w[i];
        }
    }
    void adjust(const Params&P,const Tables<h>&t,const R1&A,const R1&B1,const R2&B2,const R1&C1,const R2&C2,const R3&C3){
        if(!P.n[h])return;
#ifdef DELETE_THREE
        if constexpr(h==3){
            for(int j=0;j<n;j++)dm[j]=shift+P.mu[3]*(dotlist(C1,vt[j])+dotlist(C2,pt[j])+C3[j]);
            return;
        }
#endif
        R1 x;R2 y;R3 z;
        constexpr int g=h==6?5:h;
        double base=total(A)/N;
        for(int i=0;i<N;i++)x[i]=(A[i]-base+(h-1)*B1[i]+(h-1)*(h-2)/2*C1[i])*(h==6?-1.:1.)/(g*(g-3)/2+1);
        for(int i=0;i<NP;i++)y[i]=(B2[i]+(h-2)*C2[i])/(g-2);
        for(int i=0;i<NT;i++)z[i]=dotlist(x,vt[i])+dotlist(y,pt[i])+(h==6?-1.:1.)*C3[i];
        if constexpr(h==6){
            for(int j=0;j<n;j++)dm[j]=shift+P.mu[h]*dotlist(z,tl[n-1-j]);
        }else{
            for(int j=0;j<n;j++)dm[j]=shift+P.mu[h]*dotlist(z,t.pt3[j]);
        }
    }
};
struct Float{
    Group<3> q3;Group<4> q4;Group<5> q5;Group<6> q6;
    R1 e{},de;R2 x{},dx;R3 s{},ds;
    R1 u;R2 v;R3 w;
    template<class D>void affine(const Params&P,const D&d){
        R1 a;R2 b;R3 c;
        for(int i=0;i<N;i++)a[i]=d.E[i]+e[i];
        for(int i=0;i<NP;i++)b[i]=d.F[i]+x[i];
        for(int i=0;i<NT;i++)c[i]=d.G[i]+s[i];
        q3.residual(P,t3,a,b,c);q4.residual(P,t4,a,b,c);q5.residual(P,t5,a,b,c);q6.residual(P,t6,a,b,c);
        double a0=total(a)/N,b0=total(b)/NP,c0=total(c)/NT;
        double v0;
        // Actual mean change equals binom(h,2)*n_h*shift/55 at level two.
#ifdef DELETE_THREE
        v0=(b0-36*q4.shift-84*q5.shift-126*q6.shift)/P.theta;
#else
        v0=(b0-9*q3.shift-36*q4.shift-84*q5.shift-126*q6.shift)/P.theta;
#endif
        double w0=(c0-q3.shift-8*q4.shift-28*q5.shift-56*q6.shift)/P.rho;
        R1 bc,cc,B1,C1;R2 cp,B2,C2;R3 C3;
        for(int j=0;j<NP;j++)cp[j]=dotlist(c,tp[j]);
        for(int i=0;i<N;i++){
            double z1=a[i]-a0;
            double z2=bc[i]=(dotlist(b,pv[i])-10*b0)/9;
            double z3=cc[i]=(.5*dotlist(cp,pv[i])-45*c0)/36;
            auto mul=[&](int k){const auto&f=P.inv[1][k];return f[1]*z1+f[2]*z2+f[3]*z3;};
#ifdef DELETE_THREE
            u[i]=mul(1)+(a0-120*q4.shift-210*q5.shift-252*q6.shift)/P.eta;de[i]=-P.eta*u[i];B1[i]=mul(2);C1[i]=mul(3);
#else
            u[i]=mul(1)+(a0-45*q3.shift-120*q4.shift-210*q5.shift-252*q6.shift)/P.eta;de[i]=-P.eta*u[i];B1[i]=mul(2);C1[i]=mul(3);
#endif
        }
        for(int j=0;j<NP;j++){
            double z2=b[j]-b0-dotlist(bc,vp[j]);
            double z3=cp[j]=(cp[j]-9*c0-8*dotlist(cc,vp[j]))/7;
            B2[j]=P.inv[2][2][2]*z2+P.inv[2][2][3]*z3;
            C2[j]=P.inv[2][3][2]*z2+P.inv[2][3][3]*z3;
            v[j]=v0+dotlist(B1,vp[j])+B2[j];dx[j]=-P.theta*v[j];
        }
        for(int j=0;j<NT;j++){
            C3[j]=P.inv[3][3][3]*(c[j]-c0-dotlist(cc,vt[j])-dotlist(cp,pt[j]));
            w[j]=w0+dotlist(C1,vt[j])+dotlist(C2,pt[j])+C3[j];
            ds[j]=-P.rho*w[j];
        }
        q3.adjust(P,t3,u,B1,B2,C1,C2,C3);q4.adjust(P,t4,u,B1,B2,C1,C2,C3);q5.adjust(P,t5,u,B1,B2,C1,C2,C3);
        q6.adjust(P,t6,u,B1,B2,C1,C2,C3);
    }
    template<class D>void check(const Params&P,const D&d){
        R1 a{};R2 b{};R3 c{};double err=0;
        auto add=[&](auto &g,auto&t,int h){
            if(!P.n[h])return;
            double y=0;
            for(int k=0;k<int(g.m.size());k++){
                double val=g.m[k]+g.dm[k];
#ifdef DELETE_THREE
                if(h!=3)for(int i:t.pt1[k])a[i]+=val;
                if(h!=3)for(int j:t.pt2[k])b[j]+=val;
#else
                for(int i:t.pt1[k])a[i]+=val;
                for(int j:t.pt2[k])b[j]+=val;
#endif
                for(int j:t.pt3[k])c[j]+=val;
#ifdef DELETE_THREE
                double z=g.dm[k]/P.mu[h]-(h!=3?dotlist(u,t.pt1[k])+dotlist(v,t.pt2[k]):0)-dotlist(w,t.pt3[k]);
#else
                double z=g.dm[k]/P.mu[h]-dotlist(u,t.pt1[k])-dotlist(v,t.pt2[k])-dotlist(w,t.pt3[k]);
#endif
                if(k==0)y=z;
                err=max(err,abs(y-z));
            }
            err=max(err,abs(total(g.m)+total(g.dm)-P.n[h]));
        };
        add(q3,t3,3);add(q4,t4,4);add(q5,t5,5);add(q6,t6,6);
        for(int i=0;i<N;i++)err=max(err,abs(a[i]-d.E[i]-e[i]-de[i]));
        for(int i=0;i<NP;i++)err=max(err,abs(b[i]-d.F[i]-x[i]-dx[i]));
        for(int i=0;i<NT;i++)err=max(err,abs(c[i]-d.G[i]-s[i]-ds[i]));
        if(err>1.e-7)cout<<"inverse error "<<err<<endl;
        assert(err<=1.e-7);
    }
};
// END numerical proposal

// BEGIN interface
// Numerical suggestions only. All branches and rejections must be
// re-established on the integer problem, independent of this file.

namespace replay {
struct Model {
    array<int,11>E;array<int,55>F;array<int,165>G;
    Model(const Root&w){
        std::copy_n(w.rhs.begin(),11,E.begin());
        std::copy_n(w.rhs.begin()+11,55,F.begin());
        std::copy_n(w.rhs.begin()+66,165,G.begin());
    }
};
struct Tuning {
    int iters=88,period=23;
    double eta=.21,theta=.5,rho=4.0,mu3=.45,mu4=.35,mu5=.25,omega=1.65;
    double pref[7]={160,1,.0000001,deleted?.001:125,125,125,.000001};
    Params make(const Profile&r)const{
        Params p(r.n[4],r.n[5],theta,rho,mu4,mu5,omega,eta,r.n[3],mu3);
        p.n[6]=r.n[6];
        return p;
    }
};
struct Advice {
    Float f{};
    void propose(const Model&m,const Params&p,bool checkNow){
        f.affine(p,m);
        if(checkNow)f.check(p,m);
    }
    bool extract(Right&y)const{
        array<double,B[3]> price;
        std::copy(f.u.begin(),f.u.end(),price.begin());
        std::copy(f.v.begin(),f.v.end(),price.begin()+B[1]);
        std::copy(f.w.begin(),f.w.end(),price.begin()+B[2]);
        double z=0;
        for(double x:price){if(!std::isfinite(x))return false;z=max(z,std::abs(x));}
        if(z<1.e-15)return false;
        for(int i=0;i<B[3];i++)y[i]=int(std::round((price[i]/z)*8291455));
        return true;
    }
    template<class Operation>void groups(const Mass&m,Operation doIt){
        doIt(0,f.e,f.de);doIt(1,f.x,f.dx);doIt(2,f.s,f.ds);
        if(m[3])doIt(3,f.q3.m,f.q3.dm);
        if(m[4])doIt(4,f.q4.m,f.q4.dm);
        if(m[5])doIt(5,f.q5.m,f.q5.dm);
        doIt(6,f.q6.m,f.q6.dm);
    }
    void apply(const Bounds&q,const Mass&m,double rate){
        groups(m,[&](int h,auto& a,const auto&d){
            double step=0;
            if(h>=3&&h<6){
                // Redistribute the free mass on the active small columns.
                int live[462],n=0;
                double amount=m[h],z=0;
                for(int i=0;i<int(a.size());i++){
                    int j=B[h]+i;
                    amount-=q.lo[j];
                    if(q.hi[j]>q.lo[j]){
                        live[n++]=i;
                        z+=a[i]+2*d[i]-q.lo[j];
                    }
                }
                while(n){
                    step=(z-amount)/n;
                    int keep=0;
                    for(int t=0;t<n;t++){
                        int i=live[t];double val=a[i]+2*d[i]-q.lo[B[h]+i];
                        if(val<=step)z-=val;
                        else live[keep++]=i;
                    }
                    if(n==keep)break;
                    n=keep;
                }
            }
            for(int i=0;i<int(a.size());i++){
                int j=B[h]+i;
                double val=max(double(q.lo[j]),min(double(q.hi[j]),a[i]+2*d[i]-step));
                a[i]+=rate*(val-a[i]-d[i]);
            }
        });
    }
    std::pair<int,int> suggest(const Bounds&q,const Mass&m,const Tuning&t){
        int pos=-1,split=-1;double high=-1;
        groups(m,[&](int h,const auto&a,const auto&d){
            for(int i=0;i<int(a.size());i++){
                int j=B[h]+i;
                if(q.lo[j]==q.hi[j])continue;
                double v=a[i]+d[i];
                if(!std::isfinite(v))v=(q.lo[j]+q.hi[j])*.5;
                v=min(double(q.hi[j]),max(double(q.lo[j]),v));
                double score=(.009+std::abs(v-std::round(v)))*t.pref[h];
                if(score>high){
                    pos=j;split=min(q.hi[j]-1,int(v));high=score;
                }
            }
        });
        return {pos,split};
    }
};
}
// END interface

// BEGIN tree
#ifndef CONTROLS
#include <memory>
#include <iomanip>
#include <random>
namespace replay {
struct Attempt{
    Bounds q;Advice z;
    Attempt(const Root&w,const Profile&r,int mask):q(r,w,mask){}
};
struct Stats {
    wide starts=0,nodes=0,steps=0,tight=0,trivial=0,proof=0,splits=0,miss=0,exact=0;
    int depth=0;
    array<wide,7> kind{};
    void report(int i){
        cout<<i<<" starts "<<starts<<" visits "<<nodes<<" bounds "<<trivial
            <<" prices "<<proof<<" tight "<<tight<<" steps "<<steps
            <<" exact "<<exact<<" splits "<<splits<<" depth "<<depth
            <<" unresolved "<<miss<<" elapsed "<<std::fixed<<std::setprecision(3)<<seconds()<<endl;
    }
};
struct Solve{
    Stats& s;
    const Root& w;
    const Profile& r;
    const Tuning& tuning;
    Params param;
    Model model;
    Solve(Stats& ss,const Root& ww,const Profile& rr,const Tuning& tune):
        s(ss),w(ww),r(rr),tuning(tune),param(tuning.make(r)),model(w){}
    bool checkFixed(const Bounds&q){
        check(q.lo==q.hi);
        Right v=w.rhs;
        for(int i=0;i<B[3];i++)v[i]+=q.lo[i];
        for(int i=B[3];i<C;i++)if(q.lo[i])for(int j=0;j<B[3];j++)
            if(!(deleted&&i<B[4]&&j<B[2])&&has(tab.bit[i],tab.bit[j]))v[j]-=q.lo[i];
        for(int t:v)if(t){s.exact++;return true;}
        s.miss++;
        cout<<"surviving record";
        for(int i=0;i<C;i++)if(q.lo[i])cout<<" "<<i<<"="<<q.lo[i];
        cout<<endl;return false;
    }
    bool tree(Attempt& a,int level){
        ++s.nodes;s.depth=max(s.depth,level);
        auto bounds=[&](){return Implied{a.q,r,w}.run();};
        if(!bounds()){++s.trivial;return true;}
        for(int it=1;it<=tuning.iters;it++){
            ++s.steps;
            a.z.propose(model,param,(s.steps%399089==1));
            if(it==6||it==16||it%tuning.period==0||it==tuning.iters){
                Right y;
                if(a.z.extract(y)){
                    Linear phi(y,w,a.q,r.n);
                    int ans=phi.intersect(a.q,r.n);
                    if(ans<0){++s.proof;return true;}
                    if(ans){
                        ++s.tight;
                        if(!bounds()){++s.trivial;return true;}
                    }
                }
            }
            if(it<tuning.iters)a.z.apply(a.q,r.n,tuning.omega);
        }
        auto [p,b]=a.z.suggest(a.q,r.n,tuning);
        if(p<0)return checkFixed(a.q);
        check(p<C&&a.q.lo[p]<=b&&b<a.q.hi[p]);
        ++s.splits;++s.kind[tab.deg[p]];
        auto other=std::make_unique<Attempt>(a);
        a.q.hi[p]=b;other->q.lo[p]=b+1;
        if(!tree(a,level+1))return false;
        return tree(*other,level+1);
    }
};
int run(int argc,char**argv){
    seconds();
    check(argc>=6);
    auto opt=[&](int i,int fallback){return i<argc?std::stoi(argv[i]):fallback;};
    Profile r(opt(1,0),opt(2,0),opt(3,0),opt(4,0),opt(5,0));
    int start=opt(6,0),stride=opt(7,1),n=opt(8,0);
    check(start>=0&&start<551&&stride>0&&n>=0);
    Tuning t;t.iters=opt(9,88);t.period=opt(10,23);check(t.iters>0&&t.period>0);
    cout<<"ordinary "<<r.ordinary<<" deleted "<<deleted<<" masses";
    for(int v:r.n)cout<<" "<<v;
    cout<<" support "<<r.g<<" start "<<start<<" stride "<<stride<<" sample "<<n<<endl;
    init();auto data=read();
    vector<int> placements;
    for(int a=1;a<=full;a++)if(size11(a)==r.g)placements.push_back(a);
    check(int(placements.size())==choose(11,r.g));
    if(n){std::shuffle(placements.begin(),placements.end(),std::mt19937(940));check(n<=int(placements.size()));placements.resize(n);}
    Stats s;
    for(int i=start;i<551;i+=stride){
        Root w(data[i]);
        Solve engine(s,w,r,t);
        for(int h:placements){
            ++s.starts;
            Attempt a(w,r,h);
            if(!engine.tree(a,0)){
                cout<<"UNRESOLVED "<<i<<" "<<h<<endl;s.report(i);return 1;
            }
        }
        s.report(i);
    }
    cout<<"split counts";
    for(auto count:s.kind)cout<<" "<<count;
    cout<<endl;
    check(s.miss==0&&s.trivial+s.proof+s.exact==s.splits+s.starts&&s.nodes==2*s.splits+s.starts);
    if(start==0&&stride==1&&n==0){
        check(s.starts==551*choose(11,r.g));
        cout<<"PROVED "<<r.J<<" "<<r.g<<" "<<r.n[3]<<" "<<r.n[4]<<" "<<r.n[5]<<" "<<r.n[6]<<endl;
    }else cout<<"PARTIAL"<<endl;
    return 0;
}
}
int main(int argc,char**argv){return replay::run(argc,argv);}
#else
// END tree

// BEGIN controls
#include <random>
namespace replay{
std::mt19937 rng(6303197);
int draw(int n){check(n>0);return int(rng()%n);}
void boxes(){
    for(int k=0;k<20000;k++){
        Mass m{};Bounds q;Linear y{};int h=draw(7),j=B[h];
        const int n=6;
        for(int i=j;i<j+n;i++){
            y.weight[i]=k%5?draw(17)-8:(draw(2)?(41<<23):-(41<<23));
            q.lo[i]=draw(3);q.hi[i]=q.lo[i]+draw(4);
            m[h]+=q.lo[i]+draw(q.hi[i]-q.lo[i]+1);
        }
        // Zeroth mass groups have no interval freedom at a live node.
        if(!m[h]){check(q.totals(m));continue;}
        Mass a{},b{};
        wide best=y.limits(q,m,a,b),actual=-(wide(1)<<60);
        y.target=best-(k%2?wide(draw(10))<<23:draw(30));
        Bounds cut=q;
        check(y.intersect(cut,m)>=0);
        auto go=[&](auto&&self,int i,int count,wide sum,bool kept)->void{
            if(i==j+n){
                if(count==m[h]){actual=max(actual,sum);if(sum>=y.target)check(kept);}
                return;
            }
            for(int z=q.lo[i];z<=q.hi[i];z++)
                self(self,i+1,count+z,sum+wide(z)*y.weight[i],kept&&z>=cut.lo[i]&&z<=cut.hi[i]);
        };
        go(go,j,0,0,true);check(actual==best);
        y.target=actual+1;check(y.intersect(q,m)<0);
    }
    cout<<"20000 mass-box trials passed"<<endl;
}
void incidence(){
    auto lib=read();
    for(int k=0;k<551;k++){
        Root w(lib[k]);
        Profile p=deleted?Profile(0,1,0,1,7):k%4==0?Profile(0,1,1,1,7):
            k%4==1?Profile(0,0,2,1,7):k%4==2?Profile(1,0,0,0,7):Profile(0,2,0,0,6);
        for(int j=B[3];j<C;j++){
            int h=tab.deg[j];
            check(tab.bit[j]==(h==3?t3.mask[j-B[h]]:h==4?t4.mask[j-B[h]]:h==5?t5.mask[j-B[h]]:t6.mask[j-B[h]]));
            bool ok=true;
            for(int i=0;i<11;i++){
                bool witness=false;
                for(int v=0;v<11;v++)if(!(tab.bit[j]>>v&1)&&(lib[k][v]>>i&1))witness=true;
                ok&=witness;
            }
            check(w.legal[j]==int(ok));
        }
        Board record{};
        for(int h=0;h<7;h++)for(int l=0;l<p.n[h];l++)++record[B[h]+draw(B[h+1]-B[h])];
        Right sums{};
        for(int j=B[3];j<C;j++)if(record[j]){
            for(int i=0;i<B[3];i++)if(!(deleted&&j<B[4]&&i<B[2])&&has(tab.bit[j],tab.bit[i]))
                sums[i]+=record[j];
        }
        Right excess;
        for(int i=0;i<B[3];i++)excess[i]=sums[i]-w.rhs[i];
        // Scalar identities hold for arbitrary signed incidence excess.
        for(int i=0;i<11;i++){
            int x=0,t=0;
            for(int j=B[1];j<B[3];j++)if(has(tab.bit[j],tab.bit[i])){
                if(j<B[2])x+=excess[j];else t+=excess[j];
            }
            int u=0;
            for(int j=B[3];j<B[6];j++)if(record[j]&&has(tab.bit[j],tab.bit[i])){
                if(deleted&&j<B[4]){u++;continue;}
                int d=6-tab.deg[j];
                x+=d*record[j];t+=d*(9-d)/2*record[j];
            }
            check(x==5*excess[i]&&t==5+10*excess[i]+u);
        }
        for(int i=B[1];i<B[2];i++){
            int s=0;for(int j:tab.fan[i])s+=excess[j];
            for(int j=B[3];j<B[6];j++)if(record[j]&&has(tab.bit[j],tab.bit[i])){
                s+=record[j]*(deleted&&j<B[4]?-1:6-tab.deg[j]);
            }
            check(s==w.rhs[i]-9+4*excess[i]);
        }
        for(int j=B[6];j<C;j++){
            int y=full^tab.bit[j],direct=0,expanded=w.k0[j]+4*p.ordinary;
            for(int i=B[3];i<C;i++)if(record[i]){
                if(deleted&&i<B[4]){if(has(y,tab.bit[i]))expanded+=record[i];continue;}
                int n=size11(y&tab.bit[i]);
                direct+=record[i]*(2-n)*(3-n)*(4-n)/6;
            }
            for(int i=0;i<B[3];i++)if(has(y,tab.bit[i]))expanded+=(i<B[1]?-3:i<B[2]?2:-1)*excess[i];
            check(expanded==direct);
        }
        Bounds q;
        for(int j=0;j<C;j++){
            q.lo[j]=draw(record[j]+1);
            q.hi[j]=record[j]+draw(4);
        }
        check(q.totals(p.n));
        for(int j=0;j<B[3];j++)w.rhs[j]=sums[j]-record[j];
        Right alpha{};
        for(int &v:alpha)v=draw((1<<24)+1)-(1<<23);
        Linear phi(alpha,w,q,p.n);
        wide dot=0;
        for(int j=0;j<C;j++)if(record[j])dot+=wide(phi.weight[j])*record[j];
        check(dot==phi.target&&phi.intersect(q,p.n)>=0);
        for(int i=0;i<C;i++)check(q.lo[i]<=record[i]&&q.hi[i]>=record[i]);
        alpha={};for(int i=0;i<11;i++)alpha[i]=1;
        check(Linear(alpha,w,q,p.n).intersect(q,p.n)>=0);
        w.rhs[0]++;
        check(Linear(alpha,w,q,p.n).intersect(q,p.n)<0);
    }
    cout<<"551 signed incidence, polynomial, owner, feasible and perturbed tests passed"<<endl;
}
}
int main(){init();replay::boxes();replay::incidence();}
#endif
// END controls
