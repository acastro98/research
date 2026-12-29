#pragma once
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
