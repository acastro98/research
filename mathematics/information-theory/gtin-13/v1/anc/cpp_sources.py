"""All eight C++17 source templates used by the G01-R2 verification scripts.

Inspect the sources here or run python3 -E -B anc/verify.py --unpack calculations
from the source root to inspect them as individual files without compilation.
The verifier parses this literal mapping, checks the original SHA-256 digests
and compiles only on the reader's machine. No binary or network dependency.
"""

SOURCES = {

    'base/clean10/src/all_pairs.cpp': r'''// Independent finite-state count, C++17. No calls to the Python encoders.
// Alphabet and check relation are hard-coded to the GS1 digit model.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <stdexcept>
using namespace std;
using Count = uint64_t;
struct Audit {
  int n, rule, m, base;
  int ends=0;
  vector<int> p;
  int wt(int i) const {return (n-i)%2 == 0 ? 1:3;} // i starts at 1
  Audit(int length,int r): n(length),rule(r),p(n+1,0) {
    for(int i=1;i<=n;++i) p[i]=p[i-1]+((r==0 && wt(i)==1)?2:1);
    base=(r==2)?2:5;
    m=(r<=1)?5*p.back():n*base;
  }
  static int mod(int a,int b){int k=a%b; return k<0?k+b:k;}
  static int gap(int a,int b){
    int d=mod(b-a,5);
    return (d==0 && a%2>b%2)?5:d;
  }
  // Score increment from the old digit a to the new digit b at position i.
  int inc(int a,int b,int i) const {
      int g=gap(a,b);
      int adjust=(g>=3)?(int((ends&2)&&i==n)-int((ends&1)&&i==2)):0;
      return p[i-1]*g - ((i==n)?p[n]*(b%5):0) + 5*adjust;
  }
  int step(int d,int old,int now,int i)const{
    int u=inc(old/10,now/10,i),v=inc(old%10,now%10,i);
    if(rule<=1) return mod(d+u-v,m);
    return mod(d/base+u/base-v/base,n)*base+mod(d%base+u%base-v%base,base);
  }
  size_t ix(int phase,int last,int sums,int d)const{
    return ((phase*100+last)*100+sums)*m+d;
  }
  vector<Count> run()const{
    // Path through pairs x,z. Equal prefix; x_i != z_i opens a shift.
    // In the shifted part x_j=z_(j-1). Close only at a differing pair.
    // This trims off equal runs, avoiding duplicate gap descriptions.
    vector<Count> curr(3*100*100*m),next(curr.size());
    curr[ix(0,0,0,0)]=1;
    for(int i=1;i<=n;++i){
      fill(next.begin(),next.end(),0);
      for(int phase=0;phase<3;++phase) for(int last=0;last<100;++last){
        if(!phase && last/10!=last%10)continue;
        for(int sums=0;sums<100;++sums) for(int d=0;d<m;++d){
          Count ways=curr[ix(phase,last,sums,d)];
          if(!ways)continue;
          auto push=[&](int a,int b,int ph){
            int t=10*a+b;
            int s=10*((sums/10+wt(i)*a)%10)+(sums%10+wt(i)*b)%10;
            int q=step(d,last,t,i);
            next[ix(ph,t,s,q)]+=ways;
            if(phase==1 && a!=b)next[ix(2,t,s,q)]+=ways;
          };
          if(phase==0){
            for(int a=0;a<10;++a)for(int b=0;b<10;++b)
              push(a,b,int(a!=b));
          }else if(phase==1){
            for(int b=0;b<10;++b)push(last%10,b,1);
          }else{
            for(int a=0;a<10;++a)push(a,a,2);
          }
        }
      }
      curr.swap(next);
    }
    vector<Count> freq(m);
    for(int last=0;last<100;++last)
      for(int d=0;d<m;++d)freq[d]+=curr[ix(2,last,0,d)];
    return freq;
  }
};
''',

    'base/clean10/src/difference_tables.cpp': r'''// Necessary test for separate tables on adjacent differences with an
// arbitrary endpoint table. g%5 is the projection and g/5 the lift index.
// Run with --all for all groups, --equality for 20 only, or an integer
// for a specified kernel size. The default tests sizes 13 through 19.
#ifdef NDEBUG
#error "Run with assertions enabled"
#endif
#include <cstdint>
#include <cassert>
#include <array>
#include <string>
#include <iostream>
#include <algorithm>
#include <numeric>
#include <vector>
#include <map>
#include <set>
using namespace std;
using Mask=uint32_t;
using Val=uint8_t;
using List=array<Val,5>;
using State=array<Mask,5>;
using Map=array<Val,100>;
using Chain=array<List,14>;
int cost(int i){return i%2?2:1;}
int pref(int i){return i+(i+1)/2;}
struct Grp{
  vector<int> dims;
  int L,M,N;
  bool split;
  Mask ALL;
  int plus[100][100],minus_[100][100],neg[100]{};
  vector<pair<int,Map>> maps;
  Mask rot[2][20][1024]{};
  inline int len(Mask s)const{return __builtin_popcount(s);}
  void setup(vector<int> g){
    dims=g;L=1;for(int a:g)L*=a;
    assert(L%5==0&&L<=100&&dims[0]%5==0);
    split=dims[0]==5;
    M=L/5;ALL=(1u<<M)-1;
    N=M*M*M*M;
    // The first factor carries the map to F_5.
    for(int x=0;x<L;x++)for(int y=0;y<L;y++){
      int z=0,u=1;
      for(int a:g){z+=((x/u)%a+(y/u)%a)%a*u;u*=a;}
      plus[x][y]=z;
      if(!z)neg[x]=y;
    }
    for(int x=0;x<L;x++)for(int y=0;y<L;y++)minus_[x][y]=plus[x][neg[y]];
    // Translate any mask with two lookups, each using ten bits.
    for(int d=0;d<M;d++)for(int half:{0,1})for(int y=0;y<1024;y++){
      Mask z=0;
      for(int b=y;b;b&=b-1){
         int x=half*10+__builtin_ctz(b);
         if(x<M)z|=1u<<(plus[5*d][5*x]/5);
      }
      rot[half][d][y]=z;
    }
    Map id{};
    aut(0,1,id);
    assert(!maps.empty());
  }
  // Choose independent images of successive cyclic generators. For the
  // first image the projection must be nonzero. All others project to zero.
  // An injective homomorphism of the finite group to itself is bijective.
  void aut(int j,int w,Map& f){
    if(j==int(dims.size())){
       int b=f[1]%5;
       int a=(b==2?3:b==3?2:b);
       maps.emplace_back(a,f);return;
    }
    for(int y=1;y<L;y++){
       if((y%5==0)!=(j>0))continue;
       int u=0;
       bool ok=true;
       for(int r=1;r<dims[j];r++){
          u=plus[u][y];
          if(find(f.begin(),f.begin()+w,u)!=f.begin()+w){ok=false;break;}
          for(int h=0;h<w;h++)f[w*r+h]=plus[u][f[h]];
       }
       if(ok&&plus[u][y]==0)aut(j+1,w*dims[j],f);
    }
  }
  inline Mask shift(Mask a,int t,int delta)const{
    int v=plus[t][delta]/5;
    return rot[0][v][a&1023]|rot[1][v][a>>10];
  }
  List table(int k,int a)const{
    List r={};for(int d=1;d<=4;d++){r[d]=k*d%5+5*(a%M);a/=M;}
    return r;
  }
  int number(const List& f)const{
    int s=0;for(int d=4;d>=1;d--)s=M*s+f[d]/5;
    return s;
  }
  int orbit(const List& f,vector<bool>&seen)const{
    int n=0;
    for(auto& action:maps){
      int a=action.first;const Map& m=action.second;
      List g={};for(int d=1;d<=4;d++){
         g[d]=m[f[a*d%5]];
         assert(g[d]%5==d*2%5);
      }
      int j=number(g);
      if(!seen[j]){seen[j]=true;n++;}
    }
    return n;
  }
};
struct Run:Grp{
   long long ct[14]{},unreduced[14]{};
   using Chain=array<List,14>;
   Chain current{};
   vector<pair<Chain,int>> survivors;
   int scale=1;

   // At the next slot, for each d separately save the possible lifts of
   // the table entry at d, the states they would add, and the forbidden
   // derivatives. Each such derivative is tested in both directions.
   struct Step{
     Mask opt[5]{};
     State add[5][20];  // written in full for each admitted option
     int cap;
     List g{};
     Mask forbidden[5]{};
   };
   template<int d>void expand(int k,const State&t,Step&s){
     // Assign the four entries in input order. For a partially assigned
     // table the state-size bound is monotone under further assignments.
     if constexpr(d==5){
        current[k]=s.g;
        visit(t,k+1);
     }else{
       for(Mask z=s.opt[d];z;z&=z-1){
         int bit=__builtin_ctz(z);
         int u=5*bit+pref(k)*d%5;
         bool legal=true;
         for(int e=1;e<d;e++)if((s.forbidden[d-e]>>(minus_[u][s.g[e]]/5))&1){legal=false;break;}
         if(!legal)continue;
         State h;
         for(int r=0;r<5;r++){
            h[r]=t[r]|s.add[d][bit][r];
            if(len(h[r])>s.cap+(r==0)){legal=false;break;}
         }
         if(!legal)continue;
         s.g[d]=u;
         expand<d+1>(k,h,s);
       }
     }
   }
   void trans(const State&A,int k){
      auto&f=current[k-1];
      Step s;
      int w=cost(k),c=pref(k);
      // In non-split order 100 the last free derivative adds at least
      // one further value for k<=9. For k=12,13 the cap is vacuous.
      s.cap=M-11+k-(M==20&&!split&&k<=9);
      for(int d=1;d<5;d++){
         int z=w*d%5;
         for(Mask m=A[5-z];m;m&=m-1){
            int b=__builtin_ctz(m)*5+5-z;
            s.forbidden[d]|=1<<(minus_[f[d]][b]/5);
            s.forbidden[5-d]|=1<<(minus_[b][f[d]]/5);
         }
      }
      for(int d=1;d<5;d++){
         int z=w*d%5;
         for(Mask m=(~s.forbidden[d])&ALL;m;m&=m-1){
           int bit=__builtin_ctz(m);
           int val=5*bit+c*d%5;
           int diff=minus_[val][f[d]];
           State& t=s.add[d][bit];
           bool legal=true;
           for(int r=0;r<5;r++){
              int p=(r+z)%5;t[p]=shift(A[r],r,diff);
              if(len(t[p]|A[p])>s.cap+(p==0)){legal=false;break;}
           }
           if(!legal)continue;
           for(int u=0;u<5;u++){
              int val2=minus_[val][minus_[f[(u+d)%5]][f[u]]];
              t[z]|=1<<(val2/5);
           }
           if(len(t[z]|A[z])<=s.cap)s.opt[d]|=1<<bit;
         }
         if(!s.opt[d])return;
      }
      expand<1>(k,A,s);
   }
   bool finalizing=false;
   vector<Chain> endings;
   long long lasts=0,rawlast=0,rawend=0;
   void visit(const State&A,int k){
      if(finalizing){
        if(k==13){lasts++;rawlast+=scale;trans(A,k);return;}
        assert(k==14);
        endings.push_back(current);rawend+=scale;return;
      }
      ct[k-1]++;
      unreduced[k-1]+=scale;
      if(k==12){survivors.emplace_back(current,scale);return;}
      trans(A,k);
   }
   void test(const vector<int>& dims_){
      setup(dims_);
      vector<bool> seen(N,false);
      for(int a=0;a<N;a++){
          if(seen[a])continue;
          List f=table(2,a);
          scale=orbit(f,seen);
          assert(seen[a]&&scale>0);
          current[1]=f;
          State s{};
          for(int u:f)s[u%5]|=1u<<(u/5);
          visit(s,2);
      }
      cout<<"kernel "<<M<<" factors";
      for(int a:dims)cout<<" "<<a;
      cout<<" symmetries "<<maps.size()<<endl;
      cout<<"length normalized raw"<<endl;
      for(int k=1;k<=11;k++)cout<<k<<" "<<ct[k]<<" "<<unreduced[k]<<endl;
      assert(unreduced[1]==N);
      if(!survivors.empty())finish();
      else cout<<"12 0 0\n13 0 0"<<endl;
      if(L==100&&dims.size()==1)assert(endings.size()==6&&rawend==160);
      else assert(endings.empty());
   }
   void finish(){
     // For the right part use all paths starting at position three
     // or later. This leaves position one for correcting the check.
     finalizing=true;
     for(const auto& record:survivors){
        const Chain&g=record.first;
        scale=record.second;
        cout<<"prefix "<<scale;
        for(int i=1;i<=11;i++)for(int d=1;d<=4;d++)cout<<" "<<int(g[i][d]);
        cout<<'\n';
        current=g;
        State s={1,0,0,0,0};
        for(int k=3;k<=11;k++){
            State t=s;
            for(int d=1;d<=4;d++){
               int z=cost(k)*d%5;
               int delta=minus_[g[k][d]][g[k-1][d]];
               for(int r=0;r<5;r++)t[(r+z)%5]|=shift(s[r],r,delta);
               for(int u=0;u<5;u++){
                  int v=minus_[g[k][d]][minus_[g[k-1][(u+d)%5]][g[k-1][u]]];
                  t[z]|=1u<<(v/5);
               }
            }
            s=t;
        }
        trans(s,12);
     }
     cout<<"12 "<<lasts<<" "<<rawlast<<'\n';
     cout<<"13 "<<endings.size()<<" "<<rawend<<endl;
     // For order 100 the entire classification can be checked in
     // table coordinates. F_13 is the negative of the endpoint table.
     set<Chain> known,found;
     if(L==100&&dims.size()==1)for(auto&action:maps){
        int a=action.first;const Map&m=action.second;
        for(int opt=0;opt<=3;opt++){
           Chain g{};
           for(int i=1;i<=13;i++)for(int d=1;d<=4;d++){
              int z=a*d%5,adj=(z>=3)*((i==12&&(opt&2))-(i==1&&(opt&1)));
              g[i][d]=m[(pref(i)*z+5*adj+100)%100];
           }
           known.insert(g);
        }
     }
     for(const Chain&g:endings){
        cout<<"accepted";
        for(int i=1;i<=13;i++)for(int d=1;d<=4;d++)cout<<" "<<int(g[i][d]);
        cout<<'\n';
        for(const auto&action:maps){
           int a=action.first;const Map&m=action.second;
           Chain v{};
           for(int i=1;i<=13;i++)for(int d=1;d<=4;d++)v[i][d]=m[g[i][a*d%5]];
           found.insert(v);
        }
     }
     assert(found==known&&found.size()==size_t(rawend));
     cout<<"verified "<<found.size()<<" complete tables"<<endl;
   }
};
int main(int argc,char**argv){
  string arg=argc>1?argv[1]:"all";
  // With projection to order five, the possibilities for
  // the 5-part below are Z/5, Z/25 and Z/5 x Z/5, respectively.
  for(vector<int> g:vector<vector<int>>{
     {5,13},{5,14},{75},{5,15},{5,16},{5,8,2},{5,4,4},
     {5,4,2,2},{5,2,2,2,2},{5,17},{5,18},{5,6,3},{5,19},
     {100},{50,2},{5,20},{5,10,2}
  }){
     int m=1;for(int a:g)m*=a;m/=5;
     if(arg=="--all"||(arg=="all"?m<20:(arg=="--equality"?m==20:stoi(arg)==m)))
          Run().test(g);
  }
}
''',

    'base/clean10/tests/check_difference_counts.cpp': r'''// An independent count through step 11. The state stores reversed
// differences. Arithmetic uses a primary decomposition (the factors are
// prime powers). Symmetries are generated by elementary operations and
// applied by a union-find on the first table alone.
#ifdef NDEBUG
#error "Run with assertions enabled"
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using Bits=uint32_t;
using Table=array<int,5>;
using Fibres=array<Bits,5>;
int nz(Bits m){return __builtin_ctz(m);}
int size_of(Bits m){return __builtin_popcount(m);}
int P(int i){return (3*i+1)/2;}
struct Independent{
  // Group is cyclic of order 5 or 25 in the distinguished factor.
  // The other factors have sizes specified in the input list.
  int m=1,order,distinguished;
  vector<int> factors,radix,divs;
  int add[100][100],negative[100]{};
  Bits shift_lo[20][1024],shift_hi[20][1024],neglo[5][1024],neghi[5][1024];
  int factor=0;
  long long total[12]{};
  Bits all;
  Independent(vector<int> g):factors(g){
    distinguished=g[0];
    m=distinguished/5;
    for(int i=1;i<int(g.size());i++)m*=g[i];
    order=5*m;all=(1u<<m)-1;
    radix=g;radix[0]/=5;
    int a=1;for(int u:radix){divs.push_back(a);a*=u;}
    assert(a==m && 13<=m&&m<=20);
    for(int x=0;x<order;x++)for(int y=0;y<order;y++){
       int p=x/m+y/m;
       int z=(p%5)*m;
       for(int i=0;i<int(g.size());i++){
          int t=(x%m)/divs[i]+(y%m)/divs[i]+(i==0?p/5:0);
          z+=t%radix[i]*divs[i];
       }
       add[x][y]=z;
       if(!z)negative[x]=y;
    }
    for(int s=0;s<1024;s++){
       for(int t=0;t<m;t++){
          Bits l=0,h=0;
          for(int b=s;b;b&=b-1){
             int i=nz(b);l|=1u<<add[i][t];
             if(i+10<m)h|=1u<<add[i+10][t];
          }
          shift_lo[t][s]=l;shift_hi[t][s]=h;
       }
       for(int t=0;t<5;t++){
          Bits l=0,h=0;
          for(int b=s;b;b&=b-1){
             int i=nz(b);l|=1u<<(negative[t*m+i]%m);
             if(i+10<m)h|=1u<<(negative[t*m+i+10]%m);
          }
          neglo[t][s]=l;neghi[t][s]=h;
       }
    }
  }
  Bits shift(Bits x,int r,int a)const{
      int t=add[r*m][a]%m;
      return shift_lo[t][x&1023]|shift_hi[t][x>>10];
  }
  Bits opposite(Bits x,int r)const{return neglo[r][x&1023]|neghi[r][x>>10];}
  vector<int> parent;
  int root(int i){
    while(parent[i]!=i){parent[i]=parent[parent[i]];i=parent[i];}
    return i;
  }
  Table unpack(int j){
    Table f{};
    for(int d=4;d>=1;d--){f[d]=m*(2*d%5)+j%m;j/=m;}
    return f;
  }
  // Factor operations use the full distinguished coordinate, including
  // its low residue in Z/5. For a shear into another coordinate, ensure
  // that the map from the source to the target is well defined.
  int coordinate(int x,int i){
    int q=x%m/divs[i]%radix[i];
    return i==0?5*q+x/m:q;
  }
  void generate(){
    int n=m*m*m*m;
    parent.resize(n);iota(parent.begin(),parent.end(),0);
    for(int i=0;i<int(factors.size());i++)for(int j=0;j<int(factors.size());j++){
      if(j==0&&i!=0)continue;
      int dest=factors[j],src=factors[i];
      for(int w=1;w<dest;w++){
        if(i==j){if(w==1||gcd(w,dest)!=1)continue;}
        else if((src*w)%dest)continue;
        int a=1;if(j==0)while(a*w%5!=1)a++;
        int map[100]={};
        for(int x=0;x<order;x++){
           int old=coordinate(x,j);
           int val=(w*coordinate(x,i)+(i==j?0:old))%dest;
           if(j==0)map[x]=m*(val%5)+x%m+(val/5-old/5);
           else map[x]=x+(val-old)*divs[j];
        }
        for(int x=0;x<order;x++)for(int y=0;y<order;y++){
           assert((x==y)==(map[x]==map[y]));
           assert(map[add[x][y]]==add[map[x]][map[y]]);
        }
        for(int v=0;v<n;v++){
          Table f=unpack(v);int t=0;
          for(int d=1;d<5;d++)t=t*m+map[f[d*a%5]]%m;
          int l=root(v),r=root(t);
          parent[max(l,r)]=min(l,r);
        }
      }
    }
  }
  struct Move{
     Bits allowed[5]{};
     Bits inputs[5]{};
     Fibres delta[5][20];
     int step,p,bound;
     Table table{};
  };
  // Fill the table around its five inputs in a cyclic step chosen
  // according to the number of admissible derivatives.
  template<int depth>
  void assign(int k,const Fibres&old,Move& data){
     if constexpr(depth>4){
        go(k+1,old,data.table);
     }else{
        int d=data.step*depth%5;
        Bits options=data.inputs[d];
        for(int j=1;j<depth;j++){
           int u=j*data.step%5,e=(d+5-u)%5;
           options&=shift(data.allowed[e],e*data.p%5,data.table[u]);
        }
        while(options){
           int t=nz(options);options&=options-1;
           auto& delta=data.delta[d][t];
           Fibres next;
           bool large=false;
           for(int r=4;r>=0;r--){
              next[r]=old[r]|delta[r];
              if(size_of(next[r])>data.bound+int(!r)){large=true;break;}
           }
           if(large)continue;
           data.table[d]=d*data.p%5*m+t;
           assign<depth+1>(k,next,data);
        }
     }
  }
  void go(int k,const Fibres&state,const Table&prev){
    total[k-1]+=factor;
    if(k==12)return;
    Move data;
    int p=P(k)%5, weight=P(k)-P(k-1);
    data.p=p;data.bound=m-11+k-(distinguished==25&&m==20&&k<=9);
    // F_k(v+d)-F_k(v) may not be a member of state + F_(k-1)(d).
    for(int d=1;d<=2;d++){
       int e=weight*d%5;
       Bits a=shift(state[e],e,prev[d]), b=shift(state[5-e],5-e,prev[5-d]);
       Bits u=all&~(a|opposite(b,(5-d)*p%5));
       if(!u)return;
       data.allowed[d]=u;
       data.allowed[5-d]=opposite(u,d*p%5);
    }
    data.step=size_of(data.allowed[2])<size_of(data.allowed[1])?2:1;
    for(int pos=1;pos<=4;pos++){
       int d=pos*data.step%5;
       // Add the start terms to the previous table's translates once.
       Fibres pred{};
       for(int r=0;r<5;r++)pred[(r+prev[d]/m)%5]=shift(state[r],r,prev[d]);
       for(int v=0;v<5;v++){
          int x=add[prev[(d+v)%5]][negative[prev[v]]];
          pred[x/m]|=1u<<(x%m);
       }
       for(Bits opts=data.allowed[d];opts;opts&=opts-1){
          int t=nz(opts),rneg=negative[p*d%5*m+t];
          auto& sum=data.delta[d][t];
          bool big=false;
          for(int r=4;r>=0;r--){
            int z=(r+5-p*d%5)%5;
            sum[z]=shift(pred[r],r,rneg);
            if(size_of(sum[z]|state[z])>data.bound+int(!z)){big=true;break;}
          }
          if(!big)data.inputs[d]|=1u<<t;
       }
       if(!data.inputs[d])return;
    }
    assign<1>(k,state,data);
  }
  void solve(){
    generate();
    vector<int> sizes(parent.size(),0);
    for(int j=0;j<int(parent.size());j++)sizes[root(j)]++;
    for(int j=0;j<int(parent.size());j++)if(sizes[j]){
       factor=sizes[j];Table t=unpack(j);Fibres s{};
       for(int v:t){int q=negative[v];s[q/m]|=1u<<(q%m);}
       go(2,s,t);
    }
    cout<<"kernel "<<m<<" primary";
    for(int d:factors)cout<<" "<<d;
    cout<<" counts";
    for(int i=1;i<=11;i++)cout<<" "<<total[i];
    cout<<endl;
  }
};
int main(int argc,char**argv){
   int want=argc>1?stoi(argv[1]):0;
   for(vector<int> g:vector<vector<int>>{
      {5,13},{5,2,7},{25,3},{5,5,3},
      {5,16},{5,8,2},{5,4,4},{5,2,2,4},{5,2,2,2,2},
      {5,17},{5,2,9},{5,2,3,3},{5,19},
      {25,4},{25,2,2},{5,5,4},{5,5,2,2}}){
      int m=1;for(int u:g)m*=u;
      if(!want||m==5*want)Independent(g).solve();
   }
}
''',

    'base/clean10/tests/check_difference_ends.cpp': r'''// Check terminal tables without using the open-path recurrence of the
// generating code. Read surviving first eleven tables. Track the last
// two literal symbols of a pair of words, and the difference of the
// entries already added. The first two symbols are equal between words.
#include <cstdint>
#include <cassert>
#include <algorithm>
#include <array>
#include <vector>
#include <string>
#include <set>
#include <iostream>
#include <sstream>
#include <fstream>
#include <numeric>
using namespace std;
using Row=array<int,5>;
using Chain=array<Row,14>;
using Vec=array<array<set<int>,5>,5>;

struct Check{
  int m,l;
  bool split;
  int plus[100][100],minus_[100][100];
  set<Chain> expected,obtained;
  long long normalized[2]{},raw[2]{};
  vector<Chain> accepted;
  void group(int k){
    m=k;l=5*m;
    assert(m>=17&&m<=20);
    split=(m!=20);
    for(int a=0;a<l;a++)for(int b=0;b<l;b++){
       int z=split?(a%5+b%5)%5+5*((a/5+b/5)%m):(a+b)%l;
       plus[a][b]=z;minus_[z][b]=a;
    }
  }
  // Common prefix through coordinate two. Subsequently either open
  // a shift with arbitrary new symbols, or extend an open shift by
  // matching the first word's new symbol to the other's previous one.
  Vec advance(const Vec&v,const Row&r){
    Vec u;
    for(int x=0;x<5;x++)for(int y=0;y<5;y++)for(int b=0;b<5;b++){
       int d=minus_[r[(x+5-b)%5]][r[(y+5-b)%5]];
       u[x][y].insert(d);
       for(int a=0;a<5;a++){
          int z=minus_[r[(x+5-a)%5]][r[(y+5-x)%5]];
          for(int e:v[a][x])u[x][y].insert(plus[e][z]);
       }
    }
    return u;
  }
  // The right neighbour is shared at the penultimate slot, or the
  // final negative entry is a unary table. Test all five symbols.
  template<class Use>
  void completions(const Vec&v,bool final,Use use){
    bool forbid[5][5][100]{};
    for(int a=0;a<5;a++)for(int b=0;b<5;b++)if(a!=b){
       for(int y=0;y<5;y++){
         int w=final?a:(y+5-a)%5;
         int z=final?b:(y+5-b)%5;
         // Need preceding total != new(b) - new(a) for a shared
         // neighbour. For the negative terminal table reverse it.
         for(int e:v[a][b])forbid[w][z][final?minus_[0][e]:e]=true;
       }
    }
    Row f{};
    auto build=[&](auto&&self,int d)->void{
       if(d==5){use(f);return;}
       for(int x=(final?0:d*18%5);x<l;x+=5){
          bool ok=true;
          for(int h=0;h<d;h++)if(forbid[h][d][minus_[x][f[h]]] || forbid[d][h][minus_[f[h]][x]]){ok=false;break;}
          if(ok){f[d]=x;self(self,d+1);}
       }
    };
    build(build,1);
  }
  void one(Chain f,int factor){
    Vec s;
    for(int i=2;i<=11;i++)s=advance(s,f[i]);
    completions(s,false,[&](Row u){
       normalized[0]++;raw[0]+=factor;f[12]=u;
       Vec t=advance(s,u);
       completions(t,true,[&](Row v){
          normalized[1]++;raw[1]+=factor;f[13]=v;
          accepted.push_back(f);
       });
    });
  }
  void check(int normalized12,int raw12,int normalized13,int raw13){
    assert(normalized12==normalized[0]&&raw12==raw[0]);
    assert(normalized13==normalized[1]&&raw13==raw[1]);
    cout<<"kernel "<<m<<" table12 "<<normalized[0]<<" "<<raw[0]<<" end "<<normalized[1]<<" "<<raw[1]<<endl;
    if(m!=20){assert(raw[1]==0);return;}
    // Scalings are applied directly as integers in Z/100.
    for(int a=1;a<100;a++)if(gcd(a,100)==1){
       int b=1;while((a*b)%5!=1)b++;
       for(const Chain&g:accepted){
          Chain h{};
          for(int i=1;i<=13;i++)for(int d=1;d<=4;d++)h[i][d]=a*g[i][b*d%5]%100;
          obtained.insert(h);
       }
       for(int x:{0,1})for(int y:{0,1}){
          int p=0;Chain h{};
          for(int i=1;i<=13;i++){
             p+=i%2?2:1;
             for(int d=1;d<=4;d++){
               int z=b*d%5,v=p*z;
               if(i==1&&z>=3)v-=5*x;
               if(i==12&&z>=3)v+=5*y;
               h[i][d]=a*v%100;
             }
          }
          expected.insert(h);
       }
    }
    assert(obtained==expected&&expected.size()==160);
    cout<<"All 160 complete tables agree."<<endl;
  }
};
int main(int argc,char**argv){
   ifstream in(argc>1?argv[1]:"results/difference_tables.txt");assert(in);
   string line;
   int m=0,ct=0,checked=0,na=0,ra=0,nb=0,rb=0;
   Check c;
   while(getline(in,line)){
     istringstream f(line);string k;
     if(!(f>>k))continue;
     if(k=="kernel"){f>>m;ct=0;}
     if(k=="prefix"){
        if(!ct){c=Check{};c.group(m);}
        int factor;Chain d{};f>>factor;
        for(int i=1;i<=11;i++)for(int j=1;j<=4;j++){
          f>>d[i][j];assert(f&&d[i][j]%5==(i+(i+1)/2)*j%5&&d[i][j]<5*m);
        }
        c.one(d,factor);ct++;
     }
     if(k=="12")f>>na>>ra;
     if(k=="13"&&ct){f>>nb>>rb;c.check(na,ra,nb,rb);checked++;}
   }
   assert(checked==4);
}

''',

    'base/clean10/tests/check_differences.cpp': r'''// Separate verification for the size-15 exclusion. No code or search
// output is shared with the general table search. The endpoint symbol is
// unchanged in all tested comparisons. We index an element by 15*r+t,
// where r is its projection and t distinguishes the fifteen lifts.
#include <cstdint>
#include <cstdio>
#include <cassert>
#include <algorithm>
#include <array>
#include <vector>
#include <numeric>
using namespace std;
using bits=uint16_t;
using Vec=array<int,5>;
using State=array<bits,5>;
constexpr int M=15;
struct Sieve{
    bool cyclic;
    int group[75][75],sub[75][75],count[32768];
    long long pass[12]{},scaled[12]{};
    int factor=1;
    Sieve(bool c):cyclic(c){
       for(int x=0;x<75;x++)for(int y=0;y<75;y++){
         int p=x/M+y/M;
         int z=M*(p%5)+(x%M+y%M+(cyclic?p/5:0))%M;
         group[x][y]=z;
         sub[z][y]=x;
       }
       for(int m=0;m<32768;m++)count[m]=__builtin_popcount(m);
    }
    // A wholly different initial reduction. Multiply the first
    // table by a projection-preserving automorphism to normalize
    // its entry at 1. Do not rescale the alphabet.
    void go(){
       for(int a:{0,cyclic?2:1})for(int b=0;b<M;b++)
       for(int c=0;c<M;c++)for(int d=0;d<M;d++){
         Vec f={0,30+a,60+b,15+c,45+d};
         State s={};
         for(int x:f)s[x/M]=bits(1)<<(x%M);
         // Projection-preserving multiplications and shears can
         // move each entry in the unit orbit to ten values, the
         // other orbit to five. All other entries vary freely.
         factor=(cyclic?(a==0):(a==1))?10:5;
         extend(1,f,s);
       }
       printf("%s\n",cyclic?"cyclic order 75":"orders 5 and 15");
       for(int i=1;i<=11;i++)printf("%d %lld %lld\n",i,pass[i],scaled[i]);
       assert(pass[11]==0);
    }
    void extend(int k,const Vec&f,const State&s){
      pass[k]++;scaled[k]+=factor;
      if(k==11)return;
      const int h=k%2==1?1:2;
      int P=(k+1)+(k+2)/2;
      // Build the two sets of allowed cyclic first and second
      // derivatives. An increment also determines the derivative
      // in the opposite direction. Both tests are needed.
      int ok[5]={};
      for(int d:{1,2})for(int c=0;c<15;c++){
         int e=(P*d%5)*15+c;
         int a=sub[f[d]][e],b=group[f[5-d]][e];
         if(((s[a/15]>>(a%15))&1) || ((s[b/15]>>(b%15))&1))continue;
         ok[d]|=1<<c;
         ok[5-d]|=1<<(sub[0][e]%15);
      }
      if(!(ok[1]&&ok[2]))return;
      int step=count[ok[1]]<=count[ok[2]]?1:2;
      int t=2*step;
      // Each choice walks around a pentagon in input order
      // 0,step,2*step,... . Consecutive increments have to add up
      // to an allowed second derivative. The last increment closes it.
      int list[15],size=0;
      for(int m=ok[step];m;m&=m-1)list[size++]=15*(P*step%5)+__builtin_ctz(m);
      auto two=[&](int a,int b){return ok[t]>>(group[a][b]%M)&1;};
      PairTable tab{};
      for(int i=0;i<size;i++)for(int j=0;j<size;j++)
         if(two(list[i],list[j]))tab[i]|=1<<j;
      for(int j=0;j<size;j++){
         int e1=list[j];
         for(int a=tab[j];a;a&=a-1){
            int z=__builtin_ctz(a),e2=group[e1][list[z]];
            for(int b=tab[z];b;b&=b-1){
               int v=__builtin_ctz(b),e3=group[e2][list[v]];
               if(!(ok[5-t]>>(e3%15)&1))continue;
               // With the third cumulative value fixed the fourth
               // gives the final difference, and thus the last
               // two-step derivative across the origin.
               for(int c=tab[v];c;c&=c-1){
                  int l=__builtin_ctz(c),e4=group[e3][list[l]];
                  int e5=sub[0][e4];
                  if(!(ok[step]>>(e5%15)&1)||!two(e5,e1))continue;
                  Vec next={0};
                  next[step]=e1;next[t]=e2;
                  next[3*step%5]=e3;next[4*step%5]=e4;
                  State u=s;
                  bool good=true;
                  for(int x=1;x<5&&good;x++){
                     int z=sub[next[x]][f[x]];
                     for(int r=0;r<5;r++){
                        int p=group[15*r][z],k2=p/15;
                        bits m=s[r];
                        int w=p%15;
                        u[k2]|=((m<<w)|(m>>(15-w)))&32767;
                        if(count[u[k2]]>5+k+int(k2==0)){good=false;break;}
                     }
                     if(!good)break;
                     int r=h*x%5;
                     for(int v=0;v<5;v++){
                         int p=group[next[x]][sub[f[v]][f[(v+x)%5]]];
                         assert(p/15==r);
                         u[r]|=1<<(p%15);
                     }
                     good=count[u[r]]<=5+k;
                  }
                  if(good)extend(k+1,next,u);
               }
            }
         }
      }
    }
    using PairTable=array<int,15>;
};
int main(){
    Sieve(true).go();
    Sieve(false).go();
}

''',

    'compare_pairs.cpp': r'''#include "base/clean10/src/all_pairs.cpp"
int main() {
    for(int left=0; left<2; ++left) for(int right=0; right<2; ++right){
        Audit c(13,0);
        c.ends=left+2*right;
        auto y=c.run();
        for(int i=0;i<100;++i){
            if(i%5 && y[i]) return 1;
            if(i%5==0) cout<<(i?" ":"")<<y[i];
        }
        cout<<endl;
    }
}
''',

    'scripts/nocap.cpp': r'''// G01 v01, independent exhaustive audit of the finite difference-table bound.
// The only local rejections come from completing a real shift. No bound on
// the number of reachable states, no early deletion of large fibres, and
// no use of the special order-100 cutoff. See AUDIT.md for the invariant.
// Build with C++17 and assertions enabled. Inputs: an optional 1-based
// group index and a pilot stride (always 1 for the proof).
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Set=uint32_t;
using Row=array<int,5>;
using Column=array<Set,5>;
using Record=array<Row,14>;
using Wide=uint64_t;
const vector<vector<int>> TYPES{
 {5,13},{5,14},{75},{5,15},{5,16},{5,8,2},{5,4,4},{5,4,2,2},{5,2,2,2,2},
 {5,17},{5,18},{5,6,3},{5,19},{100},{50,2},{5,20},{5,10,2}
};
int wt(int i){return (i&1)?2:1;}
int pr(int i){return (i+(i+1)/2)%5;}
int bit(Set m){return __builtin_ctz(m);}
Set one(int k){return Set(1)<<k;}
struct Algebra {
    // Identify each element with a mixed-radix digit string. Coordinate 0
    // reduces to the projection (mod 5). A mask contains one projection fibre.
    vector<int> r,scale;
    int g=1,m;
    Set all;
    int sum[100][100],dif[100][100];
    struct Perm{
        Set low[1024]{},high[1024]{};
        Set operator()(Set x)const{return low[x&1023]|high[x>>10];}
        template<class Op> void init(int size,Op op){
            for(int i=1;i<1024;++i){
                int j=bit(i);
                low[i]=low[i&(i-1)]|(j<size?one(op(j)):0);
                high[i]=high[i&(i-1)]|(j+10<size?one(op(j+10)):0);
            }
        }
    };
    Perm add[20],inv[5];
    int digit(int x, int j)const{return x/scale[j]%r[j];}
    explicit Algebra(vector<int> f):r(f){
        for(int k:r){scale.push_back(g);g*=k;}
        m=g/5;all=one(m)-1;
        assert(13<=m&&m<=20&&r.front()%5==0);
        for(int x=0;x<g;x++)for(int y=0;y<g;y++){
            int z=0;
            for(int j=0;j<int(r.size());j++)
                z+=scale[j]*((digit(x,j)+digit(y,j))%r[j]);
            sum[x][y]=z;dif[z][x]=y;
        }
        for(int j=0;j<m;j++)add[j].init(m,[&](int a){return sum[5*j][5*a]/5;});
        for(int d=0;d<5;d++)inv[d].init(m,[&](int a){return dif[0][5*a+d]/5;});
        for(int a=0;a<g;a++){
            assert(inv[a%5](one(a/5))==one(dif[0][a]/5));
            for(int b=0;b<g;b++){
                assert(sum[a][b]%5==(a+b)%5 && dif[sum[a][b]][b]==a);
                assert(move_by(one(a/5),a%5,b)==one(sum[a][b]/5));
            }
        }
    }
    Set move_by(Set x,int p,int delta)const{
        return add[sum[p][delta]/5](x);
    }
    // A subgroup of certified symmetries suffices. We never assume the
    // group generated is the whole automorphism group. Check each generator
    // on all elements, all sums and all projections. Include the input map
    // inverse to its action on the projection.
    using Gen=array<int,100>;
    vector<Gen> generators()const{
        vector<Gen> out;
        auto insert=[&](auto map){
            Gen a{};
            for(int x=0;x<g;++x)a[x]=map(x);
            int b=a[1]%5;
            assert(b);
            set<int> seen;
            for(int x=0;x<g;++x){
                assert(0<=a[x]&&a[x]<g&&a[x]%5==x*b%5);
                seen.insert(a[x]);
                for(int y=0;y<g;++y)assert(a[sum[x][y]]==sum[a[x]][a[y]]);
            }
            assert(int(seen.size())==g);
            out.push_back(a);
        };
        for(int i=0;i<int(r.size());i++){
            // Multiplication by generators of the units on one coordinate.
            set<int> units{1};
            for(int u=2;u<r[i];u++)if(gcd(u,r[i])==1&&!units.count(u)){
                insert([&](int x){
                    int a=digit(x,i);return x+(u*a%r[i]-a)*scale[i];});
                set<int> old=units;
                for(int a:old)for(int b=a*u%r[i];!old.count(b);b=b*u%r[i])units.insert(b);
            }
            // Add a homomorphic multiple of one coordinate into another.
            for(int j=0;j<int(r.size());j++)if(i!=j){
                int t=r[i]/gcd(r[i],r[j]);
                if(i==0)t=lcm(t,5);
                if(t==r[i])continue;
                insert([&](int x){
                    int a=digit(x,i),b=digit(x,j);
                    return x+((a+t*b)%r[i]-a)*scale[i];});
            }
        }
        return out;
    }
    Row read(int rank)const{
        Row f{};
        for(int d=4;d>=1;d--){f[d]=5*(rank%m)+2*d%5;rank/=m;}
        return f;
    }
    int apply(int rank,const Gen& gen)const{
        Row f=read(rank),target{};
        for(int d=0;d<5;d++){
            int x=gen[f[d]],i=d*(gen[1]%5)%5;
            assert(x%5==2*i%5);target[i]=x;
        }
        int val=0;
        for(int d=1;d<5;++d)val=m*val+target[d]/5;
        return val;
    }
    vector<pair<int,int>> orbit_reps()const{
        const int n=m*m*m*m;
        vector<unsigned char> mark(n,0);
        auto gen=generators();
        vector<pair<int,int>> out;
        int total=0;
        for(int i=0;i<n;++i)if(!mark[i]){
            vector<int> q{i};mark[i]=1;
            for(size_t j=0;j<q.size();++j)for(const auto& a:gen){
                int k=apply(q[j],a);
                assert(0<=k&&k<n);
                if(!mark[k]){mark[k]=1;q.push_back(k);}
            }
            total+=int(q.size());
            out.emplace_back(i,int(q.size()));
        }
        assert(total==n);
        return out;
    }
};

struct Search:Algebra {
    using Algebra::Algebra;
    Record chain{};
    array<Wide,14> count{},raw{};
    set<Record> forms;
    int multiplicity=0;
    // Q is the NEGATIVE of the open word-pair contribution. If the
    // pending letter changes by e, append prev[e] to Q or restart with
    // a derivative prev[v+e]-prev[v]. Now subtract the new table at e.
    // These are literal differences of contributions of the two words.
    Column advance(const Column& Q,const Row& prev,const Row& f)const{
        Column z=Q;    // e=0
        for(int e=1;e<5;e++){
            int shift=dif[prev[e]][f[e]];
            for(int t=0;t<5;t++){
                int a=sum[t][shift];
                z[a%5]|=add[a/5](Q[t]);
            }
            Set extra=0;
            for(int v=0;v<5;v++){
                int t=dif[prev[(e+v)%5]][prev[v]];
                extra|=one(dif[t][f[e]]/5);
            }
            z[shift%5]|=extra;
        }
        return z;
    }
    void emit(const char* label,int k)const{
        cout<<label<<' '<<multiplicity;
        for(int i=1;i<=k;i++)for(int d=1;d<5;d++)cout<<" "<<chain[i][d];
        cout<<'\n';
    }
    void complete(){
        emit("accepted",13);cout.flush();
        assert(g==100 && r.size()==1);
        for(int unit=1;unit<100;unit++)if(gcd(unit,100)==1){
            Record h{};
            for(int i=1;i<=13;i++)for(int d=1;d<5;d++)
                h[i][unit*d%5]=chain[i][d]*unit%100;
            forms.insert(h);
        }
    }
    void found(int k,const Column& q){
        ++count[k];raw[k]+=multiplicity;
        if(k==13){complete();return;}
        if(k==12)emit("penultimate",12);
        if(k==11){
            emit("prefix",11);
            // Recompute shifts that start at 3 or later. Slot 1 can
            // enforce the checksum even when slot 13 is part of the shift.
            Column v{};
            for(int j=3;j<=11;j++)v=advance(v,chain[j-1],chain[j]);
            visit(k+1,v);
        }else visit(k+1,advance(q,chain[k-1],chain[k]));
    }
    // A row consists of labels F_k(0)=0,...,F_k(4). The permitted changes
    // along the ten edges of this K5 are computed before assigning any
    // label. Orientations are intersected, not counted independently.
    // Cache one summand per row entry at the widest levels. Combine
    // them by OR only. Compile with -DDIRECT to disable the cache.
    struct Bundle {
        Set done[5]{};
        Column term[5][20];
    };
    void batch(int k,const Column& q,Bundle& b){
        const Row& f=chain[k];const Row& prev=chain[k-1];
        Column z=q;
        for(int e=1;e<5;e++){
            int index=f[e]/5;
            Column& x=b.term[e][index];
            if(!(b.done[e]&one(index))){
                b.done[e]|=one(index);
                int shift=dif[prev[e]][f[e]];
                for(int p=0;p<5;p++){
                    int a=sum[p][shift];
                    x[a%5]=add[a/5](q[p]);
                }
                for(int v=0;v<5;v++){
                    int t=dif[prev[(e+v)%5]][prev[v]];
                    x[shift%5]|=one(dif[t][f[e]]/5);
                }
            }
            for(int p=0;p<5;p++)z[p]|=x[p];
        }
#ifdef CHECK_CACHE
        assert(advance(q,prev,f)==z);
#endif
        ++count[k];raw[k]+=multiplicity;
        visit(k+1,z);
    }
    void visit(int k,const Column& q){
        const Row& prev=chain[k-1];
        Row& f=chain[k];
        const int c=pr(k);
        Set ok[5];
        for(int d:{1,2}){
            int pos=wt(k)*d%5,nd=5-d;
            Set a=move_by(q[pos],pos,prev[d]);
            Set b=move_by(q[5-pos],5-pos,prev[nd]);
            Set m1=all & ~(a|inv[c*nd%5](b));
            if(!m1)return;
            ok[d]=m1;
            ok[nd]=inv[c*d%5](m1);
        }
        // Choose a pentagon order x=0,s,-s,2s,-2s. Each new position
        // is intersected with the allowable translates of ALL assigned
        // vertices. Both diagonals and sides are necessary.
#ifndef DIRECT
        Bundle cache;
#endif
        int s=__builtin_popcount(ok[1])<=__builtin_popcount(ok[2])?1:2;
        int b=5-s,u=2*s,v=5-u;
        auto put=[&](int i,Set curr){f[i]=c*i%5+5*bit(curr);};
        auto neigh=[&](int i,int j){
            int d=(j-i+5)%5;
            return move_by(ok[d],c*d%5,f[i]);
        };
        for(Set x=ok[s];x;x&=x-1){
            put(s,x);
            Set y0=ok[b]&neigh(s,b);
            if(!y0)continue;
            Set z0=ok[u]&neigh(s,u),w0=ok[v]&neigh(s,v);
            if(!z0||!w0)continue;
            for(Set y=y0;y;y&=y-1){
                put(b,y);
                Set z1=z0&neigh(b,u),w1=w0&neigh(b,v);
                if(!z1||!w1)continue;
                for(Set z=z1;z;z&=z-1){
                    put(u,z);
                    for(Set w=w1&neigh(u,v);w;w&=w-1){
                        put(v,w);
#ifndef DIRECT
                        if(k==3||k==2)batch(k,q,cache);
                        else
#endif
                        found(k,q);
                    }
                }
            }
        }
    }
    void verify_forms()const{
        set<Record> standard;
        if(r==vector<int>{100}){
            for(int a=1;a<100;a++)if(gcd(a,100)==1)for(int e=0;e<4;e++){
                Record h{};
                for(int i=1;i<=13;i++)for(int d=1;d<5;d++){
                    int t=(i+(i+1)/2)*d;
                    if(i==1 && d>2 && (e&1))t-=5;
                    if(i==12&& d>2 && (e&2))t+=5;
                    h[i][d*a%5]=(a*t+10000)%100;
                }
                standard.insert(h);
            }
            assert(standard.size()==160);
        }
        if(standard!=forms||raw[13]!=forms.size())throw runtime_error("candidate set changed; inspect it");
    }
    void run(int idx,int stride,int offset){
        auto reps=orbit_reps();
        cout<<"type "<<idx<<" factors";
        for(int f:r)cout<<' '<<f;
        cout<<" first-orbits "<<reps.size()<<" stride "<<stride<<" start "<<offset<<endl;
        Column initial{};initial[0]=1;
        for(int i=offset;i<int(reps.size());i+=stride){
            chain[1]=read(reps[i].first);
            multiplicity=reps[i].second;
            found(1,initial);
            if(stride==1 && i%128==127)cerr<<"type "<<idx<<" processed "<<i+1<<" of "<<reps.size()<<endl;
        }
        for(int k=1;k<=13;k++)cout<<k<<" "<<count[k]<<" "<<raw[k]<<"\n";
        cout<<"distinct normalized-at-zero solutions "<<forms.size()<<endl;
        if(stride==1){
            assert(raw[1]==Wide(m*m*m*m));
            verify_forms();
        }
    }
};
int main(int argc,char**argv){
    int id=argc>1?stoi(argv[1]):0, stride=argc>2?stoi(argv[2]):1;
    int offset=argc>3?stoi(argv[3]):0;
    if(id<0||id>int(TYPES.size())||stride<1||offset<0||offset>=stride)return 2;
    for(int i=1;i<=int(TYPES.size());++i)if(!id||i==id){
        auto start=chrono::steady_clock::now();
        Search a(TYPES[i-1]);a.run(i,stride,offset);
        cerr<<"type "<<i<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
    }
}
''',

    'scripts/run_pairs.cpp': r'''// Independent G01 upper-bound audit. Partition confusable pairs by the
// *first* i and *last* j disagreement, process the common shifted run,
// and count the free shared exterior analytically. No legacy headers.
// All 16 variants, including both endpoint switches, are checked.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <cassert>
#include <array>
#include <vector>
#include <algorithm>
#include <string>
#include <iostream>
#include <cstdint>
#include <map>
#include <set>
#include <numeric>
using namespace std;
using Count=uint64_t;
using Hist=array<Count,100>;
int mod(int x,int a){return (x%a+a)%a;}
int w(int k){return k%2?1:3;}
int h(int k){return k%2?2:1;}
int P(int k){return k+k/2+k%2;}
int residue(int alpha,int d){return d*alpha%5;}
int cmp(int alpha,int a,int b){
    int u=residue(alpha,a),v=residue(alpha,b);
    return u>v||(u==v && a%2>b%2);
}
// The score counts descents and single-position terms, not an accumulation
// of modular distances. The flags alter only the two outer comparisons.
struct Audit{
    int n,alpha,left,right,modulus;
    int comp[14][10][10]{},term[14][10]{};
    Audit(int length,int scale,int l,int r):n(length),alpha(scale),left(l),right(r),modulus(5*P(n)){
        assert(n>=3 && n<=13);
        for(int k=1;k<=n;k++)for(int x=0;x<10;x++){
            term[k][x]=-h(k)*residue(alpha,x);
            if(k==n)continue;
            for(int y=0;y<10;y++){
                const int b=cmp(alpha,x,y);
                int arc=residue(alpha,y)-residue(alpha,x)+5*b;
                comp[k][x][y]=5*P(k)*b+
                    5*(arc>=3)*(right*(k==n-1)-left*(k==1));
            }
        }
    }
    Hist counts()const{
        Hist out{};
        // A state holds current path symbol, first-word partial checksum
        // (only when no free exterior symbol exists), check difference,
        // and score difference. A nonzero edge difference is required at
        // both ends. No assumption of equal deleted symbols is made.
        for(int i=1;i<n;i++)for(int j=i+1;j<=n;j++){
            const int free=max(0,i-2)+max(0,n-j-1);
            const int rows=free?1:10;
            Count multiplicity=1;
            for(int d=1;d<free;d++)multiplicity*=10;
            const auto idx=[&](int a,int c,int d,int score){
                return (((a*rows+c)*10+d)*modulus+score);
            };
            vector<Count> now(10*rows*10*modulus),after(now.size());
            for(int a=0;a<10;a++)now[idx(a,0,0,0)]=1;
            for(int k=i;k<=j;k++){
                fill(after.begin(),after.end(),0);
                for(int a=0;a<10;a++)for(int c=0;c<rows;c++)
                for(int d=0;d<10;d++)for(int v=0;v<modulus;v++){
                    Count z=now[idx(a,c,d,v)];
                    if(!z)continue;
                    for(int b=0;b<10;b++){
                        if((k==i||k==j)&&a==b)continue;
                        int delta=mod(d+w(k)*(a-b),10);
                        if(k==j&&delta)continue;
                        int u=v+term[k][a]-term[k][b];
                        if(k<j)u+=comp[k][a][b];
                        if(k>i)u-=comp[k-1][a][b];
                        int lc=(k==i && i>1)?10:1,rc=(k==j && j<n)?10:1;
                        for(int x=0;x<lc;x++)for(int y=0;y<rc;y++){
                            int q=u;
                            if(lc>1)q+=comp[i-1][x][a]-comp[i-1][x][b];
                            if(rc>1)q+=comp[j][a][y]-comp[j][b][y];
                            q=mod(q,modulus);
                            int t=(c+w(k)*a+w(i-1)*x+w(j+1)*y)%rows;
                            if(k==j){
                                if(!t)out[q]+=z*multiplicity;
                            }else after[idx(b,t,delta,q)]+=z;
                        }
                    }
                }
                now.swap(after);
            }
        }
        return out;
    }
    Hist literal()const{
        // Enumerate all insertions into each trace. Keep the first gap
        // for every distinct original. Used at lengths 3 and 5.
        Hist out{};
        int top=1;for(int u=1;u<n;u++)top*=10;
        for(int t=0;t<top;t++){
            vector<int> trace(n-1);
            int k=t;for(int& x:trace){x=k%10;k/=10;}
            set<vector<int>> seen;
            vector<int> earlier;
            for(int gap=0;gap<n;gap++){
                vector<int> a=trace;a.insert(a.begin()+gap,0);
                int ck=0;for(int u=0;u<n;u++)ck+=w(u+1)*a[u];
                while((ck+w(gap+1)*a[gap])%10)++a[gap];
                if(!seen.insert(a).second)continue;
                int v=0;
                for(int u=0;u<n;u++){
                    v+=term[u+1][a[u]];
                    if(u)v+=comp[u][a[u-1]][a[u]];
                }
                for(int q:earlier)out[mod(q-v,modulus)]++;
                earlier.push_back(v);
            }
        }
        return out;
    }
};
int main(){
    cout<<"n,scale,left,right,pairs,bad,off_grid,histogram_in_fifths\n";
    for(int n:{3,5,13}){
        Hist reference[2][2]{};
        for(int a=1;a<5;a++)for(int l=0;l<=1;l++)for(int r=0;r<=1;r++){
            Audit trial(n,a,l,r);
            Hist d=trial.counts();
            if(n<13)assert(trial.literal()==d);
            if(a==1)reference[l][r]=d;
            else assert(reference[l][r]==d); // relabel each residue, preserve parity
            Count total=accumulate(d.begin(),d.end(),Count(0)),off=0;
            for(int j=0;j<trial.modulus;j++)if(j%5)off+=d[j];
            if(n==13){assert(total==64260000000000ULL);assert(!d[0]&&!off);}
            cout<<n<<","<<a<<","<<l<<","<<r<<","<<total<<","<<d[0]<<","<<off;
            for(int j=0;j<trial.modulus;j+=5)cout<<(j?" ":",")<<d[j];
            cout<<"\n";
        }
    }
}
''',
}
