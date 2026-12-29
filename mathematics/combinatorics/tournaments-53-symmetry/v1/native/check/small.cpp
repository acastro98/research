#include "offsets.hpp"
#include "columns.hpp"
#include "fixed.hpp"
using namespace blocks;
void cover(int k,const vector<Model>& v){
    // One decisive test per row. Two letters = mixed tight offsets.
    // The routing table selects a test, never a set of cases to generate.
    const map<Code,string> route0={
        {{3,8,9,5,4,6},"AD"},
        {{3,8,9,6,4,7},"AB"},
        {{4,6,9,7,4,6},"BD"},
        {{4,8,8,5,6,6},"B"}
    };
    const map<Code,string> route1={
        {{3,8,9,5,4,6},"AD"},
        {{3,8,9,6,4,7},"AB"},
        {{4,5,10,7,4,5},"BD"},
        {{4,6,10,6,4,5},"AD"},
        {{4,6,9,7,4,6},"BD"},
        {{4,6,9,8,3,7},"BD"},
        {{4,7,9,6,4,6},"AD"},
        {{4,7,9,7,4,7},"AB"},
        {{4,7,9,8,3,8},"AB"},
        {{4,8,8,5,6,6},"B"},
        {{5,6,9,6,5,5},"C"},
        {{5,6,9,7,4,6},"C"},
        {{5,6,8,8,4,7},"D"},
        {{5,6,8,9,3,9},"BC"},
        {{5,7,7,3,9,4},"BC"},
        {{5,7,7,4,8,5},"C"},
        {{5,7,8,7,4,7},"AD"},
        {{5,7,8,8,4,8},"tight"},
        {{5,7,8,8,4,9},"BC"},
        {{5,7,8,9,3,9},"AB"},
        {{6,6,7,4,9,4},"BC"},
        {{6,6,8,4,9,3},"join"},
        {{6,6,8,5,7,4},"D"},
        {{6,7,7,3,9,3},"BD"},
        {{6,7,7,4,8,4},"D"},
        {{6,7,7,4,9,4},"join"}
    };
    const auto& route=k?route1:route0;
    require(v.size()==route.size(),"coverage");
    set<Code> seen;
    int row=0;
    for(const Model &m:v){
        Code q=word(m.w,{0,1,2,3});
        require(seen.insert(q).second,"duplicate word");
        string test=route.at(q);
        ++row;
        cout<<k<<"."<<row;
        for(auto val:word(m.w,{0,1,2,3}))cout<<" "<<val;
        if(test=="join")paired(m);
        else if(test=="tight")row18(m);
        else if(test.size()==1)single(m,test[0]-'A');
        else offsets(m,test[0]-'A',test[1]-'A');
    }
}
int main(){
    check17();
    prepare();strips();
    Space space({13,13,13,13,1});
    for(int k=0;k<2;k++)cover(k,list13(space,k));
    two(list13(space,2));
    cout<<"All 46 order-13 quotient words excluded.\n";
}
