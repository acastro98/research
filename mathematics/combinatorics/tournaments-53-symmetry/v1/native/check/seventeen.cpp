// C++17. Inputs are generated. No unit quotient on C.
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
