// Five orbit classes in both residual problems. Entries of w are wins per source.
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
