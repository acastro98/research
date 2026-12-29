#pragma once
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
