#define main archived_main
#include "integer.cpp"
#undef main
int main() {
    using namespace proof;
    auto data=catalogue();
    for(const auto& team:data) {
        cout << "TYPE";
        for(int v:team) cout << " " << v;
        cout << "\n";
    }
    for(int g=1;g<=11;g++) {
        cout << "MASKS " << g;
        for(int m=1;m<H;m++) if(card(m)==g) cout << " " << m;
        cout << "\n";
    }
    return 0;
}
