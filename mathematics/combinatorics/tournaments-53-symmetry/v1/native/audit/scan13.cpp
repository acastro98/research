#include <algorithm>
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
