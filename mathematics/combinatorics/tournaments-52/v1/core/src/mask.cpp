#define main archived_main
#include "integer.cpp"
#undef main
int main(){
    auto data=proof::catalogue();
    for(const auto& team:data) {
        for(int i=0;i<11;i++) std::cout << (i?" ":"") << team[i];
        std::cout << "\n";
    }
    return 0;
}
