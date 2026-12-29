// Reproduction of the known full-cycle case. No pair or triple filter.
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#ifdef NDEBUG
#error Assertions are required.
#endif
using namespace std;
template<size_t P>
bool all_covered(bitset<P> d){
    // d contains the sources beating 0. Translation sends a chosen target to 0.
    auto moved=[&](size_t k){return (d<<k)|(d>>(P-k));};
    for(size_t i=1;i<P-2;i++){
        auto a=d&moved(i);
        for(size_t j=i+1;j<P-1;j++){
            auto b=a&moved(j);
            for(size_t k=j+1;k<P;k++)if((b&moved(k)).none())return false;
        }
    }
    return true;
}
uint64_t total=0,passed=0;
void enumerate(int i,bitset<53> d){
    if(i==27){
        total++;
        if(all_covered(d))passed++;
        return;
    }
    auto flip=d;
    enumerate(i+1,d.set(i));
    enumerate(i+1,flip.set(53-i));
}
int main(){
    bitset<67> qr;
    for(int i=1;i<67;i++)qr.set(i*i%67);
    assert(qr.count()==33);
    for(int i=1;i<67;i++)assert(qr[i]!=qr[67-i]);
    assert(all_covered(qr));
    bitset<53> bad;
    for(int i=1;i<=26;i++)bad.set(i);
    assert(!all_covered(bad));
    cout<<"Controls QR67 pass, interval53 fail\n";
    enumerate(1,{});
    cout<<"53-cycle "<<total<<" tested "<<passed<<" pass\n";
    assert(total==(uint64_t(1)<<26)&&!passed);
}
