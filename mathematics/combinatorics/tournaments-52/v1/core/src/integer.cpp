// EP0902. Integer verifier only. No generator code or numerical library.
// Pipe language and mathematical meaning are in STREAM.md. C++17.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <vector>
#include <string>

namespace proof {
using std::array;
using std::vector;
using std::cout;
using std::endl;
using std::max;
using std::min;
using i64 = std::int64_t;
void need(bool ok,const char* why) { if (!ok) throw std::runtime_error(why); }
struct Reader {
    i64 used=0;
    int word() {
        std::int32_t w=0;
        need(std::fread(&w,4,1,stdin)==1,"premature end");
        ++used;
        return w;
    }
    int limited(int low,int high) {
        int v=word(); need(low<=v && v<=high,"integer outside range"); return v;
    }
    void end() {
        need(word()==-902 && std::getc(stdin)==EOF && std::feof(stdin)
             && !std::ferror(stdin),"trailing or broken stream");
    }
} input;

constexpr int H=2048, all=H-1;
int card(int m) { return __builtin_popcount(unsigned(m)); }
bool inside(int u,int m) { return (u&m)==u; }
// Use a nonzero 11-bit set as the coordinate for a point, pair or triple.
// A row multiplicity on set m has coordinate H+m, even in deletion mode.
struct Index {
    array<vector<int>,7> family;
    vector<int> smaller[H][4], extend[H], disallow[H];
    Index() {
        for(int m=1;m<H;m++) {
            int k=card(m);
            if(k<=3) family[k-1].push_back(m);
            if(k>=3 && k<=6) family[k].push_back(H+m);
            for(int s=m;s;s=(s-1)&m) if(card(s)<=3)
                smaller[m][card(s)].push_back(s);
            for(int s=m;s;s&=s-1) extend[m^(s&-s)].push_back(m);
            if(k==5 || k==6) for(int t=1;t<H;t++)
                if((m|t)==all && card(t)<=6) disallow[m].push_back(H+t);
        }
    }
} idx;

using Team=array<int,11>;
// All 1223 classes, with the separate orbit check in orbits.py.
vector<Team> catalogue() {
    std::ifstream f("rr.txt"); vector<Team> keep;
    for(int k=0;k<1223;k++) {
        i64 meta;
        for(int i=0;i<5;i++) need(bool(f>>meta),"missing record");
        Team out{};
        for(int &v:out) need(bool(f>>v)&&v>=0&&v<H&&card(v)==5,"bad mask");
        bool valid=true;
        for(int i=0;i<11;i++) {
            need(!inside(1<<i,out[i]),"loop");
            for(int j=0;j<i;j++) {
                need(inside(1<<i,out[j])!=inside(1<<j,out[i]),"orientation");
                bool hit=false;
                for(int u:out) if(inside((1<<i)|(1<<j),u)) hit=true;
                if(!hit) valid=false;
            }
        }
        if(valid) keep.push_back(out);
    }
    std::string extra;
    need(!(f>>extra)&&f.eof()&&keep.size()==551,"catalogue size");
    return keep;
}

struct Interval { int l=0,h=0; };
using Box=array<Interval,2*H>;
using Vector=array<int,H>;
struct Totals {
    i64 roots=0,nodes=0,splits=0,impossible=0,separated=0,fixed=0,prices=0;
    int depth=0;
} stats;

struct Checker {
    int remove,ordinary,g;
    array<int,7> mass;
    Vector rhs{},legal{};
    bool changed=false;
    Checker(int d,int r,int c,int a,int b,int support):remove(d-3),ordinary(39-r-remove),g(support) {
        need((d==3 || (d==4&&c==1&&r==0)) && r>=0&&r<=2 && c>=0&&c<=4 &&
             a>=0&&a<=7 && b>=0&&b<=14 && g>=1&&g<=11,"parameters");
        int f=39-r-c-a-b;
        mass={6*f+5*b+4*a+3*(c-remove)-220,15*f+10*b+6*a+3*(c-remove)-550,
              20*f+10*b+4*a+c-715,c,a,b,f};
        for(int v:mass) need(v>=0&&v<=65,"invalid total");
        need(g<=mass[0],"support size");
    }
    void type(const Team& out) {
        int base[3]={25,12,5};
        for(int j=0;j<=2;j++) for(int m:idx.family[j]) {
            rhs[m]=base[j];
            for(int wins:out) rhs[m]-=inside(m,wins);
        }
        for(int j=3;j<=6;j++) for(int id:idx.family[j]) {
            int m=id-H;
            legal[m]=1;
            for(int i=0;i<11;i++) if((out[i]|(1<<i)|m)==all) legal[m]=0;
        }
    }
    void initial(Box&q,int support) const {
        for(int i:idx.family[0]) if(inside(i,support)) q[i]={1,mass[0]-g+1};
        for(int p:idx.family[1]) if(inside(p,support)) q[p].h=39;
        for(int t:idx.family[2]) q[t].h=39;
        for(int k=3;k<=6;k++) if(mass[k]) for(int id:idx.family[k]) {
            int m=id-H;
            bool ok=(k==6 || inside(m,support));
            if(k==3&&remove) ok=card(m|support)<=(mass[0]+3==10 ? 7 : 9);
            if(ok&&legal[m]) q[id].h=mass[k];
        }
    }
    bool meet(Interval&v,int l,int h) {
        if(l>v.l) { v.l=l; changed=true; }
        if(h<v.h) { v.h=h; changed=true; }
        return v.l<=v.h;
    }
    // Require low <= sum(q[t], t in list) - k*q[p] <= high.
    bool line(Box&q,const vector<int>& list,int p,int k,int low,int high) {
        int l=0,h=0;
        for(int t:list) { l+=q[t].l; h+=q[t].h; }
        if(k) {
            if(h<low || !meet(q[p],(max(0,l-high)+k-1)/k,(h-low)/k)) return false;
            low+=k*q[p].l; high+=k*q[p].h;
        }
        if(l>high || h<low) return false;
        for(int t:list) if(!meet(q[t],low-(h-q[t].h),high-(l-q[t].l))) return false;
        return true;
    }
    bool sums(Box&q) {
        for(int j=0;j<=6;j++) if(!line(q,idx.family[j],0,0,mass[j],mass[j])) return false;
        return true;
    }
    bool propagate(Box&q) {
        if(!sums(q)) return false;
        for(int k=5;k<=6;k++) for(int v:idx.family[k]) if(q[v].l)
            for(int u:idx.disallow[v-H]) if(!meet(q[u],0,0)) return false;
        Vector load{},fee{};
        int free=0;
        for(int k=3+remove;k<=5;k++) if(mass[k]) {
            int d=6-k;
            free+=d*mass[k];
            for(int v:idx.family[k]) if(q[v].l) {
                int m=v-H, delta=q[v].l*d;
                free-=delta;
                for(int i:idx.smaller[m][1]) { load[i]+=delta; fee[i]+=delta*(9-d)/2; }
                for(int p:idx.smaller[m][2]) load[p]+=delta;
            }
        }
        need(free>=0,"load");
        // Apply (B) with the obligatory rows and an interval for the others.
        do {
            changed=false;
            for(int i:idx.family[0])
                if(!line(q,idx.extend[i],i,5,-load[i]-free,-load[i])) return false;
            for(int p:idx.family[1]) {
                int cp=12-rhs[p], v=3-cp-load[p];
                for(int i:idx.smaller[p][1]) {
                    int cap=2+cp+10*q[i].h-fee[i]+load[p]+remove;
                    if(cap<0 || !meet(q[p],0,cap/4)) return false;
                }
                if(!line(q,idx.extend[p],p,4,v-free,v+remove)) return false;
            }
        } while(changed);
        // Try one additional small row. Check both the necessary lower
        // cost at each point and the upper cost for each incident pair.
        if(free) for(int k=3+remove;k<=5;k++) if(mass[k])
            for(int v:idx.family[k]) if(q[v].l<q[v].h) {
                int d=6-k;
                for(int i:idx.smaller[v-H][1]) {
                    int needAt=load[i]+d;
                    for(int p:idx.extend[i]) {
                        int cp=12-rhs[p], extra=load[p]+d*inside(p,v-H);
                        int x=max(q[p].l,(max(0,cp-3+extra-remove)+3)/4);
                        if(x>q[p].h || 4*x+fee[i]+d*(9-d)/2>2+cp+10*q[i].h+extra+remove)
                            needAt=1000;
                        needAt+=x;
                    }
                    if(needAt>5*q[i].h) {q[v].h=q[v].l; break;}
                }
            }
        Vector room{};
        for(int t:idx.family[2]) {
            int z=ordinary-rhs[t]+remove*q[H+t].h;
            for(int i:idx.smaller[t][1]) z-=rhs[i]+q[i].l;
            for(int p:idx.smaller[t][2]) z+=rhs[p]+q[p].h;
            if(!meet(q[t],0,z)) return false;
            room[t]=z-q[t].l;
        }
        for(int id:idx.family[6]) if(q[id].h) {
            int y=all^(id-H), value=4*ordinary+remove;
            for(int i:idx.smaller[y][1]) value-=3*(rhs[i]+q[i].l);
            for(int p:idx.smaller[y][2]) value+=2*(rhs[p]+q[p].h);
            for(int t:idx.smaller[y][3]) {
                value-=rhs[t]+q[t].l;
                if(!meet(q[id],0,room[t])) return false;
            }
            if(!meet(q[id],0,max(0,value)/4)) return false;
        }
        return sums(q);
    }

    // One unrestricted integer linear combination and two sets of
    // family prices. Neither optimal prices nor equality are required.
    bool inequality(Box&q) {
        Vector y{};
        array<int,2*H> coeff;
        array<int,7> a,b;
        i64 target=0;
        for(int k=0;k<3;k++) for(int s:idx.family[k]) {
            y[s]=input.limited(-(1<<23),1<<23);
            target+=i64(y[s])*rhs[s]; coeff[s]=-y[s];
        }
        for(auto&v:a) v=input.limited(-(1<<29),1<<29);
        for(auto&v:b) v=input.limited(-(1<<29),1<<29);
        i64 left=-target,right=-target;
        for(int k=0;k<7;k++) if(mass[k]) {
            left+=i64(mass[k])*a[k]; right+=i64(mass[k])*b[k];
            for(int v:idx.family[k]) if(q[v].h) {
                if(k>=3) {
                    int w=0;
                    for(int h=(k==3&&remove ? 3 : 1);h<=3;h++)
                        for(int s:idx.smaller[v-H][h]) w+=y[s];
                    coeff[v]=w;
                }
                i64 x=coeff[v]-a[k],z=coeff[v]-b[k];
                left+=x*(x<0 ? q[v].l : q[v].h);
                right+=z*(z<0 ? q[v].l : q[v].h);
            }
        }
        if(min(left,right)<0) return false;
        for(int k=0;k<7;k++) if(mass[k]) for(int v:idx.family[k]) if(q[v].l<q[v].h) {
            int l=q[v].l,h=q[v].h;
            i64 x=coeff[v]-a[k],z=b[k]-coeff[v];
            if(x*(h-l)>left) q[v].l=h-int(left/x);
            if(z*(h-l)>right) q[v].h=l+int(right/z);
            if(q[v].l>q[v].h) return false;
        }
        return true;
    }
    bool contradiction(const Box&q) const {
        for(const auto&v:q) need(v.h==v.l,"unfixed terminal");
        for(int k=0;k<3;k++) for(int t:idx.family[k]) {
            int n=0;
            for(int h=3+(k<2 ? remove : 0);h<=6;h++) for(int v:idx.family[h])
                if(inside(t,v-H)) n+=q[v].l;
            if(n!=rhs[t]+q[t].l) return true;
        }
        return false;
    }
    void tree(Box&q,int level) {
        need(level<=1024,"depth guard");
        stats.nodes++; stats.depth=max(stats.depth,level);
        while(true) {
            if(!propagate(q)) { need(input.word()==0,"expected interval close"); stats.impossible++; return; }
            int op=input.word();
            if(op==1) {
                stats.prices++;
                if(!inequality(q)) { need(input.word()==0,"expected price close"); stats.separated++; return; }
            } else if(op==2) {
                int id=input.limited(1,2*H-1),k=input.limited(0,65);
                need(q[id].l<=k&&k<q[id].h,"illegal split");
                stats.splits++;
                auto child=std::make_unique<Box>(q);
                (*child)[id].h=k;
                tree(*child,level+1);
                q[id].l=k+1;
                tree(q,level+1);
                return;
            } else if(op==3) {
                need(contradiction(q),"terminal does not contradict equations");
                stats.fixed++; return;
            } else throw std::runtime_error("no proof for this leaf");
        }
    }
};
void run(int argc,char**argv) {
    auto t=std::chrono::steady_clock::now();
    need(argc==7 || argc==9,"d r c a b g [pilot-start pilot-stride]");
    auto arg=[&](int i){return std::stoi(argv[i]);};
    Checker check(arg(1),arg(2),arg(3),arg(4),arg(5),arg(6));
    int start=argc==7?0:arg(7),stride=argc==7?1:arg(8);
    need(0<=start && start<551 && 1<=stride&&stride<=551,"selection");
    auto data=catalogue();
    cout<<"CALL";
    for(int i=1;i<=6;i++) cout<<" "<<arg(i);
    cout<<" start "<<start<<" stride "<<stride<<endl;
    for(int i=start;i<551;i+=stride) {
        check.type(data[i]);
        for(int m=1;m<H;m++) if(card(m)==check.g) {
            need(input.word()==i && input.word()==m,"root or support mismatch");
            auto q=std::make_unique<Box>();
            check.initial(*q,m);
            check.tree(*q,0);
            ++stats.roots;
        }
        need(stats.nodes==stats.roots+2*stats.splits &&
             stats.impossible+stats.separated+stats.fixed==stats.roots+stats.splits,"tree totals");
        cout<<i<<" "<<stats.roots<<" "<<stats.nodes<<" "<<stats.splits<<" "<<stats.impossible<<" "
            <<stats.separated<<" "<<stats.fixed<<" "<<stats.prices<<" "<<stats.depth<<" "<<input.used<<endl;
    }
    input.end();
    cout<<(argc==7?"CHECKED":"PILOT")<<" words "<<input.used<<" seconds "
        <<std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count()<<endl;
}
}
int main(int argc,char**argv) {
    try {proof::run(argc,argv);return 0;}
    catch(const std::exception&e) {
        std::cerr<<"Rejected at word "<<proof::input.used<<" root count "
                 <<proof::stats.roots<<" node "<<proof::stats.nodes<<". "<<e.what()<<std::endl;
        return 2;
    }
}
