// An independent placement check for rows 1.22 and 1.26.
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
