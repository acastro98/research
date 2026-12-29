#pragma once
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
