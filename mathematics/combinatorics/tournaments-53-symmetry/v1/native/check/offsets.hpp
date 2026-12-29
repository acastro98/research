#pragma once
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
