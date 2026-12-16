"""C++17 source templates for the finite enumerations and coverage checks.

These are the complete, human-readable sources referenced by the manuscript.
The driver verify.py writes them to the named paths and checks each SHA-256
before compiling. To inspect them as separate .cpp files without compilation,
run python3 -E -B anc/verify.py --unpack calculations from the archive root.
"""

SOURCES = {

    'src/check.cpp': r'''// Colexicographic exhaustive check. Enumerate t-subsets *inside blocks*.
// Rank x_1 < ... < x_t (zero-based) by sum_j choose(x_j, j), j = 1..t.
// This program takes only the plain text schedules as input.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using U = uint64_t;
U binom[65][11];
vector<U> covered;

void mark(const int *block, int n, int t, U rank) {
    if (t == 1) {
        for (int j = 0; j < n; ++j) {
            U r = rank + block[j];
            covered[r >> 6] |= U(1) << (r & 63);
        }
    } else {
        for (int j = t - 1; j < n; ++j)
            mark(block, j, t - 1, rank + binom[block[j]][t]);
    }
}

U check(string path) {
    string name = path.substr(path.find_last_of("/\\") + 1);
    int v, k, t;
    char a, b;
    istringstream title(name);
    if (!(title >> v >> a >> k >> b >> t) || a != '.' || b != '.' ||
        name != to_string(v) + "." + to_string(k) + "." + to_string(t) + ".txt" ||
        v > 64 || v < k || k < t || t < 1 || t > 10 || binom[v][t] > 2000000000ULL)
        throw runtime_error("Use v.k.t.txt, v <= 64, t <= 10, at most two billion targets");
    const U total = binom[v][t];
    covered.assign((total + 63) / 64, 0);
    ifstream in(path);
    if (!in) throw runtime_error("File missing");
    set<vector<int>> seen;
    string s;
    while (getline(in, s)) {
        istringstream row(s);
        vector<int> block;
        string token;
        while (row >> token) {
            int x = 0;
            const char *end = token.data() + token.size();
            auto result = from_chars(token.data(), end, x);
            if (result.ec != errc{} || result.ptr != end || x < 1 || x > v)
                throw runtime_error("Bad label");
            block.push_back(x-1);
        }
        sort(block.begin(), block.end());
        if (!row.eof() || int(block.size()) != k ||
            adjacent_find(block.begin(), block.end()) != block.end() ||
            !seen.insert(block).second) throw runtime_error("Malformed or repeated block");
        mark(block.data(), k, t, 0);
    }
    if (in.bad()) throw runtime_error("Input error");
    U hits = 0;
    for (U word : covered) hits += __builtin_popcountll(word);
    cout << name << "   " << seen.size() << " blocks   " << total << " targets   "
         << seen.size() * binom[k][t] << " incidences   " << total - hits << " missed" << endl;
    if (hits != total) throw runtime_error("Incomplete covering");
    return hits;
}

int main(int argc, char **argv) {
    try {
        if (argc < 2) throw runtime_error("Usage: check blocks/*.txt");
        for (int i = 0; i <= 64; ++i) {
            binom[i][0] = 1;
            for (int j = 1; j <= min(i,10); ++j)
                binom[i][j] = binom[i-1][j] + binom[i-1][j-1];
        }
        U total = 0;
        for (int i = 1; i < argc; ++i) total += check(argv[i]);
        cout << total << " targets checked" << endl;
        return 0;
    } catch (const exception& e) {
        cerr << e.what() << endl;
        return 1;
    }
}
''',

    'src/complete40.cpp': r'''// Remaining cases for the minimum of 618 in the complete-word model.
// Only the controls read the word list. See the accompanying
// Appendix D for the mathematical reductions and notation.
// Compile with a C++17 compiler and -O3. All counts fit in signed 64 bits.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using Count = long long;
using Trio = array<int,3>;
using Four = array<int,4>;
using Map = array<int,8>;
using Column = array<int,17>;

void check(bool value, const char* message) {
    if (!value) throw runtime_error(message);
}

int weight(int x) { return __builtin_popcount(unsigned(x)); }
int index_of_bit(int x) { return __builtin_ctz(unsigned(x)); }
template<class T> int total(const T& v) { return accumulate(v.begin(),v.end(),0); }

// r is the number of five-group words. q=r+f includes one face F.
// A column holds first the r header entries and then the f entries of F.
// Within F, order rows by their full position. begin_at records the offsets.
int r, q;
Four size_at, begin_at;
int threshold(int h) {
    return h==9 ? 17 : h==10 ? 15 : h==11 ? 14 : 12;
}

namespace Arithmetic {
// F and G have their common positions first, discarded positions last.
// t counts the tails by half position.
int outside(int a, int u, int v, int w, int z, int t) {
    // At least a excluded labels in the first position. u,v count
    // full first positions and w,z count full second positions.
    int n = a;
    if (u==1) n=max(n,2*a-w);
    if (v==1) n=max(n,2*a-z);
    if (u==1 && v==1) n=max(n,2*a-(w+z+t-a));
    return n;
}

bool allowed(Four f, Four g, Trio t) {
    for (int k=0;k<3;++k) if (t[k]==0) {
        int i=(k+1)%3, j=(k+2)%3;
        int az=f[j]+g[j], bz=f[i]+g[i];
        int available=r+total(f)+total(g)-az-bz;
        bool possible=false;
        for (int a=3;a<=min(7,az+t[i]);++a)
            for (int b=3;b<=min(7,bz+t[j]);++b) {
                int x=outside(a,f[i],g[i],f[j],g[j],t[i]);
                int y=outside(b,f[j],g[j],f[i],g[i],t[j]);
                if ((7-a)*(7-b)+max(x,y)<=available) possible=true;
            }
        if (!possible) return false;
    }
    return true;
}

vector<Four> compositions(int n) {
    vector<Four> out;
    for (int x=1;x<=n-3;++x) for (int y=1;x+y<=n-2;++y)
        for (int z=1;x+y+z<=n-1;++z) out.push_back({x,y,z,n-x-y-z});
    return out;
}

// Enumerate all pairs below the local threshold with both lengths >=17
// after adding the header. Return the cases needing the boundary search.
using Cases = map<Four,set<Trio>>;
Cases cases() {
    Cases boundary;
    int count=0, m=threshold(r);
    for (int f=max(4,17-r);2*f<m;++f) for (int g=f;g+f<m;++g)
    for (auto u:compositions(f)) for (auto v:compositions(g))
    for (int a=0;a<m-f-g;++a) for (int b=0;b+a<m-f-g;++b)
    for (int c=0;c+b+a<m-f-g;++c) {
        if (!allowed(u,v,{a,b,c})) continue;
        ++count;
        if (r==11) {
            check(f==6 && g==6 && a+b+c==1 && u[3]==1 && v[3]==1,
                  "Unexpected pair at r=11");
            check(std::count(u.begin(),u.end(),1)<=2 ||
                  std::count(v.begin(),v.end(),1)<=2,
                  "Both faces have three unit counts");
            continue;
        }
        check(r<=10 && f==17-r && f==g && !(a+b+c),
              "Unexpected boundary parameters");
        // Use the face with lexicographically smaller sorted common counts.
        // Ties are retained in both orders. Permute the other face with it.
        Four w=v;
        sort(w.begin(),w.begin()+3);
        if (!is_sorted(u.begin(),u.begin()+3) || w<u) continue;
        boundary[u].insert({v[0],v[1],v[2]});
    }
    check(count==(r==9?382:r==10?19:r==11?12:0),"Arithmetic survivors");
    int patterns=0;
    for (const auto& entry:boundary) patterns+=int(entry.second.size());
    cout<<"r="<<r<<" arithmetic survivors before symmetry "<<count
        <<", oriented boundary patterns "<<patterns<<endl;
    check(patterns==(r==9?54:r==10?4:0),"Boundary pattern count");
    return boundary;
}
}

vector<Map> group;
vector<Trio> lines;
bool hits[256]; // A label set can supply a half for any pair difference.

void geometry() {
    for (int a=1;a<8;++a) for (int b=1;b<8;++b) {
        if (a<b && b<(a^b)) lines.push_back({a,b,a^b});
        for (int c=1;c<8;++c)
            if (a!=b && a!=c && b!=c && (a^b)!=c)
                group.push_back({0,a,b,a^b,c,a^c,b^c,a^b^c});
    }
    check(lines.size()==7 && group.size()==168,"Geometry");
    for (int mask=0;mask<256;++mask) {
        hits[mask]=true;
        for (int d=1;d<8;++d) {
            bool yes=false;
            for (int a=0;a<8;++a)
                if ((mask>>a&1) && !__builtin_parity(a&d)) yes=true;
            if (!yes) hits[mask]=false;
        }
    }
}

// Five-group targets with two pairs. All entry sets are nonzero.
bool compatible(const Column& a,const Column& b) {
    Map y{};
    for (int i=0;i<r;++i) y[a[i]] |= 1<<b[i];
    for (auto l:lines) if (!hits[y[l[0]]|y[l[1]]|y[l[2]]]) return false;
    return true;
}

struct Prepared {
    Column v;
    Map pair={}, triple={}; // bit sets of usable rows
    explicit Prepared(const Column& a):v(a) {
        for (int j=0;j<q;++j) for (int x=1;x<8;++x) {
            if (!__builtin_parity(a[j]&x)) pair[x] |= 1<<j;
            if (!a[j] || a[j]==x) triple[x] |= 1<<j;
        }
    }
};

// Tests (3,2,1,1) both ways and (2,2,1,1,1).
bool two(const Column& a,const Column& b) {
    Map x{}, y{};
    for (int j=0;j<q;++j) {
        x[b[j]] |= 1<<a[j];
        y[a[j]] |= 1<<b[j];
    }
    for (int c=1;c<=7;++c)
        if (!hits[x[0]|x[c]] || !hits[y[0]|y[c]]) return false;
    return compatible(a,b);
}

// Tests (2,2,2,1).
bool three(const Prepared& a,const Prepared& b,const Prepared& c) {
    for (int x=1;x<=7;++x) for (int y=1;y<=7;++y) {
        int t=a.pair[x]&b.pair[y];
        for (int z=1;z<=7;++z) if (!(t&c.pair[z])) return false;
    }
    return true;
}


namespace Enumerate {
using Table=vector<Prepared>;

// All multiplicity patterns of an onto column up to a change of basis.
vector<Map> patterns() {
    set<Map> used;
    vector<Map> out;
    Map h{};
    auto build=[&](auto&& self,int a,int left)->void {
        if (a==8) {
            if (left || used.count(h)) return;
            out.push_back(h);
            for (const auto& g:group) {
                Map image{};
                for (int j=1;j<=7;++j) image[g[j]]=h[j];
                used.insert(image);
            }
            return;
        }
        for (int x=1;x<=left-(7-a);++x) {
            h[a]=x;
            self(self,a+1,left-x);
        }
    };
    build(build,1,r);
    return out;
}

Column sorted_header(const Map& h) {
    Column a{};
    int t=0;
    for (int x=1;x<=7;++x) for (int j=0;j<h[x];++j) a[t++]=x;
    check(t==r,"Header length");
    return a;
}

// The free linear change on a new column sends its first three
// independent header labels to 1,2,4. Test each line at its last row.
vector<Column> headers(const Column& a) {
    vector<Column> out;
    Column b{};
    Map image{};
    array<vector<Trio>,12> ending;
    for (auto line:lines) {
        int last=0;
        for (int j=0;j<r;++j)
            if (find(line.begin(),line.end(),a[j])!=line.end()) last=j;
        ending[last].push_back(line);
    }
    auto build=[&](auto&& self,int i,int used)->void {
        if (r-i<7-weight(used)) return;
        if (i==r) { out.push_back(b); return; }
        int x=a[i], old=image[x];
        int high=used==0 ? 1 : used<4 ? 2 : used<16 ? 4 : 7;
        for (int y=1;y<=high;++y) {
            image[x]=old|(1<<y);
            bool ok=true;
            for (auto l:ending[i]) if (!hits[image[l[0]]|image[l[1]]|image[l[2]]]) ok=false;
            if (ok) { b[i]=y; self(self,i+1,used|(1<<y)); }
        }
        image[x]=old;
    };
    build(build,0,0);
    return out;
}

void layout(Four sizes) {
    check(total(sizes)+r==q,"Face size");
    size_at=sizes;
    begin_at[0]=r;
    for (int i=1;i<4;++i) begin_at[i]=begin_at[i-1]+size_at[i-1];
}

// All first columns. For a three-position test the remaining discarded
// position is distinguished, so only positions 1 and 2 can be exchanged.
vector<Column> anchors(const Map& h,bool projected) {
    vector<Map> stabilizer;
    for (const auto& g:group) {
        bool ok=true;
        for (int i=1;i<8;++i) if (h[i]!=h[g[i]]) ok=false;
        if (ok) stabilizer.push_back(g);
    }
    auto canon=[&](Column b) {
        for (int j=1;j<4;++j)
            sort(b.begin()+begin_at[j],b.begin()+begin_at[j]+size_at[j]);
        for (int j=2;j<(projected?3:4);++j)
            for (int k=j;k>1 && size_at[k]==size_at[k-1];--k) {
                auto p=b.begin()+begin_at[k-1],s=b.begin()+begin_at[k];
                if (lexicographical_compare(s,s+size_at[k],p,s)) swap_ranges(p,s,s);
            }
        return b;
    };
    vector<Column> out;
    Column a=sorted_header(h);
    Map freq=h;
    int single=0;
    for (int x=1;x<8;++x) single+=(h[x]==1);
    auto visit=[&](auto&& self,int i,int need)->void {
        if (size_at[0]==1 && q-i<need) return;
        if (i==q) {
            for (const auto& g:stabilizer) {
                Column b=a;
                for (int j=begin_at[1];j<q;++j) b[j]=g[b[j]];
                if (canon(b)<a) return;
            }
            out.push_back(a);
            return;
        }
        int start=(i==begin_at[1] || i==begin_at[2] || i==begin_at[3])?1:a[i-1];
        for (int x=start;x<=7;++x) {
            a[i]=x;
            ++freq[x];
            self(self,i+1,need-(freq[x]==2));
            --freq[x];
        }
    };
    visit(visit,begin_at[1],single);
    return out;
}

// After a swap of equal labels within the first column, renormalize
// a second column by sending the first independent entries to 1,2,4.
Column normalize(Column v) {
    Map g{};
    int basis=1;
    for (int j=0;j<q;++j) {
        int x=v[j];
        if (x && !g[x]) {
            for (int y=1;y<8;++y) if (g[y] && g[y]<basis) g[x^y]=g[y]^basis;
            g[x]=basis;
            basis<<=1;
        }
        v[j]=g[x];
    }
    return v;
}

// Choose the second column up to permutations of the header rows
// tied in the anchor and of tied rows within each full group of F.
vector<Column> row_permutations(const Column& a) {
    vector<Column> out;
    Column p{};
    iota(p.begin(),p.end(),0);
    auto visit=[&](auto&& self,int i)->void {
        if (i==r) { out.push_back(p); return; }
        int j=i+1;
        while (j<r && a[i]==a[j]) ++j;
        do self(self,j); while (next_permutation(p.begin()+i,p.begin()+j));
    };
    visit(visit,0);
    return out;
}

bool canonical_second(const Column& a,const Column& b,const vector<Column>& perms) {
    for (auto p:perms) {
        Column v=b;
        for (int j=0;j<r;++j) v[j]=b[p[j]];
        v=normalize(v);
        for (int k=0;k<4;++k) {
            int end=begin_at[k]+size_at[k];
            for (int i=begin_at[k];i<end;) {
                int j=i+1;
                while (j<end && a[i]==a[j]) ++j;
                sort(v.begin()+i,v.begin()+j);
                i=j;
            }
        }
        if (v<b) return false;
    }
    return true;
}

// Enumerate one more column by filling every nonfull position. An
// entry can be tested as soon as the last row of its anchor label
// has been set. Conversely a label failing the reverse pair test
// must occupy at least one of the free slots.
Table options(const Column& a,int slot,const vector<Column>& start,bool reduce) {
    Table out;
    int first=begin_at[slot],end=first+size_at[slot];
    Map last{};
    int reverse=0, automatic=0;
    for (int j=begin_at[1];j<q;++j) {
        if (first<=j && j<end) {
            reverse|=1<<a[j];
            automatic|=1<<a[j];
        } else last[a[j]]=j;
    }
    auto perms=reduce?row_permutations(a):vector<Column>{};
    for (auto b:start) {
        Map from{},to{};
        for (int j=0;j<r;++j) {
            from[a[j]]|=1<<b[j];
            to[b[j]]|=1<<a[j];
        }
        int forced=0;
        for (int y=1;y<=7;++y) if (!hits[to[y]|reverse]) forced|=1<<y;
        auto fill=[&](auto&& self,int i,int missing,int common)->void {
            if (i==begin_at[1]) {
                for (int x=1;x<=7;++x)
                    if (!last[x] && !(automatic>>x&1) && !hits[from[x]|common]) return;
            }
            if (i==q) {
                if (!missing && two(a,b) && (!reduce || canonical_second(a,b,perms))) {
                    out.emplace_back(b);
                }
                return;
            }
            if (i==first) { self(self,end,missing,common); return; }
            if (weight(missing)>q-i-(i<first?size_at[slot]:0)) return;
            int x=a[i], old=from[x];
            for (int y=1;y<8;++y) {
                b[i]=y;
                from[x]=old|(1<<y);
                if (last[x]==i && !(automatic>>x&1) && !hits[from[x]|common]) continue;
                self(self,i+1,missing&~(1<<y),common|(x?0:1<<y));
            }
            b[i]=0;
            from[x]=old;
        };
        fill(fill,r,forced,0);
    }
    return out;
}
}


namespace Support {
// Lower bounds on the full counts of the unknown face G. We use 63
// seven-point tests and 14 six-point tests with one more singleton.
// The latter can use the header and G but cannot use F or any tails.
using U=uint64_t;
struct Mask {
    U seven;
    int six;
};
Mask operator|(Mask a,Mask b) { return {a.seven|b.seven,a.six|b.six}; }
Mask operator-(Mask a,Mask b) { return {a.seven&~b.seven,a.six&~b.six}; }
bool empty_mask(Mask a) { return !a.seven && !a.six; }

constexpr Mask all={(U(1)<<63)-1,16383};
Mask table[8][8];
vector<Mask> one, two_rows;
vector<Mask> choices[4];
vector<unsigned short> eligible[4][1<<14];
bool indexed[4][1<<14];

void initialize() {
    Map normals{},pairs{};
    for (int a=0;a<8;++a) for (int x=1;x<8;++x) {
        if (!a || a==x) normals[a]|=1<<(x-1);
        if (!__builtin_parity(a&x)) pairs[a]|=1<<(x-1);
    }
    for (int a=0;a<8;++a) for (int b=0;b<8;++b) {
        U v=(normals[a]<<7)|normals[b];
        for (int d=1;d<8;++d) if (!__builtin_parity(a&d))
            v|=U(pairs[b])<<(14+7*(d-1));
        table[a][b]={v,(pairs[a]<<7)|pairs[b]};
    }
    for (int a=1;a<8;++a) {
        one.push_back(table[0][a]);
        one.push_back(table[a][0]);
    }
    for (int i=0;i<14;++i) for (int j=0;j<i;++j) two_rows.push_back(one[i]|one[j]);
    // Choose c distinct projections for the rows of G full in i.
    auto make=[&](auto&& self,int start,int depth,Mask v)->void {
        choices[depth].push_back(v);
        if (depth==3) return;
        for (int p=start;p<49;++p)
            self(self,p+1,depth+1,v|table[1+p/7][1+p%7]);
    };
    make(make,0,0,{});
    check(choices[1].size()==49 && choices[2].size()==1176 &&
          choices[3].size()==18424,"Selection counts");
}

int lower(Mask t) {
    if (empty_mask(t)) return 0;
    for (auto v:one) if (empty_mask(t-v)) return 1;
    for (auto v:two_rows) if (empty_mask(t-v)) return 2;
    return 3;
}

const vector<unsigned short>& admissible(int c,int six) {
    auto& list=eligible[c][six];
    if (!indexed[c][six]) {
        indexed[c][six]=true;
        for (size_t j=0;j<choices[c].size();++j)
            if (!(six&~choices[c][j].six)) list.push_back(static_cast<unsigned short>(j));
    }
    return list;
}

struct Requirements {
    Mask need[3][8];
    int full[3]={}; // (4,2,1) pair tests still missing at i

    // Store all rows in the three common positions. First r header
    // projections, then the projections of F, followed by any tails.
    Requirements(const Trio* rows,int length) {
        for (int i=0;i<3;++i) {
            int j=(i+1)%3,k=(i+2)%3;
            full[i]=all.six;
            for (int x=1;x<8;++x) need[i][x]=all;
            for (int u=0;u<length;++u) {
                auto w=rows[u];
                Mask z=table[w[j]][w[k]];
                if (!w[i]) full[i] &= ~z.six;
                if (u>=r) z.six=0;
                if (w[i]) need[i][w[i]]=need[i][w[i]]-z;
                else for (int x=1;x<8;++x) need[i][x]=need[i][x]-z;
            }
        }
    }

    bool possible(int i,int c,int g) const {
        int left=g-c;
        const auto& t=need[i];
        auto affordable=[&](Mask v) {
            int room=left;
            for (int x=1;x<8;++x) {
                Mask rest=t[x]-v;
                if (!empty_mask(rest) && (!room || (room-=lower(rest))<0)) return false;
            }
            return true;
        };
        if (left>=7) {
            for (int j:admissible(c,full[i])) if (affordable(choices[c][j])) return true;
            return false;
        }
        // At least 7-left labels must require no remaining row.
        // For each such label the c full rows must cover every
        // missing test, including at most c triples in either column.
        int possible_zero=0;
        for (int x=1;x<8;++x) {
            int a=int(t[x].seven&16383);
            if (weight(a&127)<=c && weight(a>>7)<=c) possible_zero|=1<<x;
        }
        int limit=weight(possible_zero)-(7-left)+1;
        if (limit<=0) return false;
        // A set of 7-left eligible labels must meet this prefix.
        for (int x=possible_zero;x && limit;x&=x-1,--limit) {
            auto a=t[index_of_bit(x)];
            for (int j:admissible(c,full[i]|a.six)) {
                auto v=choices[c][j];
                if (!(a.seven&~v.seven) && affordable(v)) return true;
            }
        }
        return false;
    }

    // One full row must be reserved for the discarded position.
    bool any_counts(int g) const {
        Trio minimum={1,1,1};
        int sum=3;
        for (int c=1;c<=3;++c) for (int i=0;i<3;++i) {
            if (minimum[i]==c && !possible(i,c,g)) {
                ++minimum[i];
                if (++sum>=g) return false;
            }
        }
        return true;
    }
};
}


namespace Boundary {
// Here the two faces each have 17-r strong words and no tail is
// available. Patterns specify the full counts of G on the three common
// positions, in the order used to enumerate F. One bit per pattern.
vector<Trio> patterns;
vector<int> subsets[8];
Count anchors_tried, joined, filtered, last_tests, pattern_count;

struct Pair {
    Map row{},col{},header_row{},header_col{},missing{};
    Pair(const Column& x,const Column& y) {
        for (int j=0;j<q;++j) {
            row[x[j]] |= 1<<y[j];
            col[y[j]] |= 1<<x[j];
            if (j<r) {
                header_row[x[j]] |= 1<<y[j];
                header_col[y[j]] |= 1<<x[j];
            }
        }
        // A missing bit is an uncovered triple-triple choice.
        for (int a=1;a<8;++a)
            if (!(col[0]>>a&1)) missing[a]=254&~(row[0]|row[a]);
    }
    bool possible(int a,int b) const {
        int free_rows=q-r-a-b;
        // The labels of the a rows full at X and b rows full at Y
        // can each be taken distinct for these two-position tests.
        for (int p:subsets[a]) if (hits[row[0]|p]) {
            Map required{};
            int sum=0;
            for (int x=1;x<8;++x) {
                int cells=missing[x]&~p;
                required[x]=weight(cells)+!hits[header_row[x]|p|cells];
                sum+=required[x];
            }
            for (int s:subsets[b]) if (hits[col[0]|s]) {
                int left=sum;
                for (int t=s;t;t&=t-1) left-=required[index_of_bit(t)];
                if (left>free_rows) continue;
                int right=0;
                for (int y=1;y<8;++y) if (!(p>>y&1)) {
                    int cells=(row[0]>>y&1)?0:254&~(col[0]|col[y]|s);
                    right+=weight(cells)+!hits[header_col[y]|s|cells];
                }
                if (right<=free_rows) return true;
            }
        }
        return false;
    }
    int filter(int i,int j,int active) const {
        int tested[6][6]={}, result=0;
        for (int t=active;t;t&=t-1) {
            int k=index_of_bit(t),a=patterns[k][i],b=patterns[k][j];
            if (!tested[a][b]) tested[a][b]=possible(a,b)?1:-1;
            if (tested[a][b]>0) result|=1<<k;
        }
        return result;
    }
};

int all_patterns() { return (1<<patterns.size())-1; }

void finish(const Prepared& a,const Prepared& b,const Prepared& c,int active) {
    ++last_tests;
    pattern_count += weight(active);
    Trio rows[17];
    for (int k=0;k<q;++k) rows[k]={a.v[k],b.v[k],c.v[k]};
    Support::Requirements need(rows,q);
    for (int u=1;active && u<=3;++u) for (int i=0;i<3 && active;++i) {
        int test=0;
        for (int t=active;t;t&=t-1)
            if (patterns[index_of_bit(t)][i]==u) test|=1<<index_of_bit(t);
        if (test && !need.possible(i,u,q-r)) active&=~test;
    }
    check(!active,"Candidate pair survived");
}

// At r=9 use a common anchor with one or two full occurrences.
// We may ignore the symbols in the discarded position entirely.
void projected(const Column& x,const vector<Column>& heads) {
    Prepared a(x);
    auto y=Enumerate::options(x,1,heads,true);
    auto z=Enumerate::options(x,2,heads,false);
    using Partner=pair<size_t,int>;
    auto filter=[&](const Enumerate::Table& list,int slot) {
        vector<Partner> out;
        for (size_t j=0;j<list.size();++j) {
            int b=Pair(x,list[j].v).filter(0,slot,all_patterns());
            if (b) out.emplace_back(j,b);
        }
        return out;
    };
    auto u=filter(y,1);
    if (u.empty()) return;
    auto v=filter(z,2);
    for (auto [i,p]:u) for (auto [j,s]:v) if (p&s) {
        ++joined;
        if (!two(y[i].v,z[j].v) || !three(a,y[i],z[j])) continue;
        ++filtered;
        int active=Pair(y[i].v,z[j].v).filter(1,2,p&s);
        if (active) finish(a,y[i],z[j],active);
    }
}

// At r=10 the discarded position is full just once. Use that
// position as anchor and check all four columns of F.
void four_positions(const Column& x,const vector<Column>& heads) {
    Prepared d(x);
    auto a=Enumerate::options(x,1,heads,true);
    auto b=Enumerate::options(x,2,heads,false);
    auto c=Enumerate::options(x,3,heads,false);
    if (a.empty() || b.empty() || c.empty()) return;
    // The pair of non-anchor columns must pass the ordinary two-column
    // tests and form a valid triple with d before the boundary filter.
    auto edge=[&](const Prepared& u,const Prepared& v,int i,int j) {
        if (!two(u.v,v.v) || !three(d,u,v)) return 0;
        return Pair(u.v,v.v).filter(i,j,all_patterns());
    };
    vector<signed char> cache(b.size()*c.size(),-1);
    vector<pair<size_t,int>> bs,cs;
    for (auto& h:a) {
        bs.clear();
        cs.clear();
        for (size_t j=0;j<b.size();++j) {
            int mask=edge(h,b[j],0,1);
            if (mask) bs.emplace_back(j,mask);
        }
        if (bs.empty()) continue;
        for (size_t k=0;k<c.size();++k) {
            int mask=edge(h,c[k],0,2);
            if (mask) cs.emplace_back(k,mask);
        }
        for (auto [j,p]:bs) for (auto [k,s]:cs) if (p&s) {
            ++joined;
            auto& m=cache[j*c.size()+k];
            if (m<0) m=static_cast<signed char>(edge(b[j],c[k],1,2));
            if ((p&s&m) && three(h,b[j],c[k])) {
                ++filtered;
                finish(h,b[j],c[k],p&s&m);
            }
        }
    }
}

void run(const Arithmetic::Cases& cases) {
    q=17;
    anchors_tried=joined=filtered=last_tests=pattern_count=0;
    for (auto h:Enumerate::patterns()) {
        auto heads=Enumerate::headers(Enumerate::sorted_header(h));
        for (const auto& [f,g]:cases) {
            patterns.assign(g.begin(),g.end());
            check(patterns.size()<=16 && (r!=10 || patterns.size()<=6),"Mask size");
            for (auto& p:patterns) for (int a:p) check(1<=a && a<6,"G count");
            bool common=(r==9);
            check(common ? f[0]<=2 : f[3]==1,"Anchor type");
            Enumerate::layout(common?f:Four{f[3],f[0],f[1],f[2]});
            auto x=Enumerate::anchors(h,common);
            for (const auto& a:x) {
                ++anchors_tried;
                if (common) projected(a,heads);
                else four_positions(a,heads);
            }
        }
    }
    check(anchors_tried==(r==9?7570:433) && last_tests==(r==9?6455197:24),
          "Unexpected boundary totals");

    check(joined==(r==9?2631056658LL:3904) && filtered==(r==9?12792862:24) &&
          pattern_count==(r==9?9007907:24), "Boundary patterns at final test");
    cout<<"r="<<r<<" no tails. Anchors "<<anchors_tried
        <<", joined "<<joined<<", filtered "<<filtered
        <<", final arrays "<<last_tests<<", partner patterns "<<pattern_count
        <<", survivors 0"<<endl;
}
}


namespace Short {
// With nine header rows we test if a fifth column is possible without
// a diagonal subsystem. For a fixed anchor, store a bit for each
// seven-row subset that gives a normalized linear bijection.
struct Extension {
    map<Column,int> identifier;
    vector<vector<bool>> agree;
    vector<int> flags;

    static Column header(Column a) {
        fill(a.begin()+r,a.end(),0);
        return a;
    }
    void initialize(const Column& a,const vector<Column>& heads) {
        if (r!=9) return;
        vector<int> subsets;
        for (int p=0;p<(1<<r);++p) if (weight(p)==7) {
            int s=0;
            for (int i=0;i<r;++i) if (p>>i&1) s|=1<<a[i];
            if (s==254) subsets.push_back(p);
        }
        check(!subsets.empty() && subsets.size()<=4,"Seven-row subsets");
        for (const auto& y:heads) {
            int mask=0;
            for (const auto& g:group) {
                int matched=0;
                for (int i=0;i<r;++i) if (g[a[i]]==y[i]) matched|=1<<i;
                for (size_t j=0;j<subsets.size();++j)
                    if (!(subsets[j]&~matched)) mask|=1<<j;
            }
            identifier[y]=int(flags.size());
            flags.push_back(mask);
            vector<bool> allowed;
            for (const auto& z:heads) allowed.push_back(compatible(y,z));
            agree.push_back(allowed);
        }
    }
    bool possible(const Column& b,const Column& c,const Column& d) const {
        if (r!=9) return true;
        int i=identifier.at(header(b)),j=identifier.at(header(c)),k=identifier.at(header(d));
        int mask=flags[i]&flags[j]&flags[k];
        for (size_t u=0;u<flags.size();++u) {
            if (!(flags[u]&mask) && agree[i][u] && agree[j][u] && agree[k][u]) return true;
        }
        return false;
    }
};

bool essential(const array<const Prepared*,4>& v) {
    // All four-position tests have already passed. Mark words that
    // are the sole witness to at least one such test.
    int private_rows=0;
    auto mark=[&](int t) {
        check(t,"Missing four-position target");
        if (!(t&(t-1))) private_rows|=t;
    };
    for (int i=0;i<4;++i) {
        int f=0;
        for (int t=r;t<q;++t) if (!v[i]->v[t]) f|=1<<t;
        mark(f);
        for (int j=0;j<4;++j) if (i!=j) {
            for (int x=1;x<8;++x) for (int y=1;y<8;++y) {
                mark(v[i]->triple[x]&v[j]->pair[y]);
                if (i<j) for (int k=j+1;k<4;++k) for (int z=1;z<8;++z)
                    mark(v[i]->pair[x]&v[j]->pair[y]&v[k]->pair[z]);
            }
        }
    }
    return (private_rows>>r)==(1<<(q-r))-1;
}

// A projection may be relabelled by independent GL changes in the three
// positions, by permuting positions, and by separately permuting header
// rows and strong rows. The tail and partner tests use only this projection.
using Record=array<Trio,17>;
struct Order { Column p; Map g; };
struct Anchor {
    Column sorted{};
    vector<Order> orders;
};
map<Column,Anchor> cache;
set<Record> projections;

const Anchor& orderings(const Column& a) {
    auto h=Extension::header(a);
    auto [it,new_entry]=cache.try_emplace(h);
    Anchor& result=it->second;
    if (!new_entry) return result;
    for (const auto& g:group) {
        Column b{},p{};
        iota(p.begin(),p.end(),0);
        for (int j=0;j<r;++j) b[j]=g[h[j]];
        stable_sort(p.begin(),p.begin()+r,[&](int i,int j){return b[i]<b[j];});
        sort(b.begin(),b.begin()+r);
        if (!result.orders.empty() && result.sorted<b) continue;
        if (result.sorted!=b) {
            result.sorted=b;
            result.orders.clear();
        }
        for (Column t:Enumerate::row_permutations(b)) {
            for (int j=0;j<r;++j) t[j]=p[t[j]];
            result.orders.push_back({t,g});
        }
    }
    check(!result.orders.empty(),"Projection ordering");
    return result;
}

void save(const Column& a,const Column& b,const Column& c) {
    array<const Column*,3> cols={&a,&b,&c};
    Record best{};
    bool done=false;
    Column smallest{};
    for (auto v:cols) {
        auto& s=orderings(*v).sorted;
        if (!smallest[0] || s<smallest) smallest=s;
    }
    for (int i=0;i<3;++i) {
        const auto& first=orderings(*cols[i]);
        if (first.sorted!=smallest) continue;
        for (auto& [p,g]:first.orders) {
            Column x=smallest,y{},z{};
            for (int j=0;j<q;++j) {
                if (j>=r) x[j]=g[(*cols[i])[j]];
                y[j]=(*cols[(i+1)%3])[p[j]];
                z[j]=(*cols[(i+2)%3])[p[j]];
            }
            y=Enumerate::normalize(y);
            z=Enumerate::normalize(z);
            for (int f=0;f<2;++f) {
                Record proposal{};
                for (int j=0;j<q;++j) proposal[j]={x[j],y[j],z[j]};
                sort(proposal.begin()+r,proposal.begin()+q);
                if (!done || proposal<best) best=proposal;
                done=true;
                swap(y,z);
            }
        }
    }
    check(done,"Projection");
    projections.insert(best);
}

Count found, kept, extended, tried;
void enumerate(const Column& a,const vector<Column>& heads,const Extension& ext) {
    Prepared x(a);
    auto p=Enumerate::options(a,1,heads,true);
    if (p.empty()) return;
    auto s=Enumerate::options(a,2,heads,false);
    if (s.empty()) return;
    auto t=Enumerate::options(a,3,heads,false);
    for (const auto& b:p) {
        vector<const Prepared*> y,z;
        for (auto& c:s) if (two(b.v,c.v) && three(x,b,c)) y.push_back(&c);
        if (y.empty()) continue;
        for (auto& d:t) if (two(b.v,d.v) && three(x,b,d)) z.push_back(&d);
        for (auto c:y) for (auto d:z) {
            if (!two(c->v,d->v) || !three(x,*c,*d) || !three(b,*c,*d)) continue;
            ++found;
            if (!essential({&x,&b,c,d})) continue;
            ++kept;
            if (!ext.possible(b.v,c->v,d->v)) continue;
            ++extended;
            save(a,b.v,c->v);
            save(a,b.v,d->v);
            save(a,c->v,d->v);
            save(b.v,c->v,d->v);
        }
    }
}

void tails(array<Trio,24>& rows,int g,int left,int pos,int first) {
    if (!left) {
        ++tried;
        Support::Requirements req(rows.data(),pos);
        check(!req.any_counts(g),"Short case survived");
        return;
    }
    for (int j=first;j<=21-left;++j) {
        rows[pos]={};
        rows[pos][j/7]=1+j%7;
        tails(rows,g,left-1,pos+1,j+1);
    }
}

void run(int f) {
    q=r+f;
    found=kept=extended=tried=0;
    cache.clear();
    projections.clear();
    for (auto h:Enumerate::patterns()) {
        vector<Column> heads;
        Extension ext;
        for (int i=1;1+3*i<=f;++i) for (int j=i;1+i+2*j<=f;++j) {
            Enumerate::layout({1,i,j,f-1-i-j});
            auto x=Enumerate::anchors(h,false);
            if (x.empty()) continue;
            if (heads.empty()) {
                auto a=Enumerate::sorted_header(h);
                heads=Enumerate::headers(a);
                ext.initialize(a,heads);
            }
            for (const auto& a:x) enumerate(a,heads,ext);
        }
    }
    for (const auto& rec:projections) {
        array<Trio,24> rows{};
        copy(rec.begin(),rec.end(),rows.begin());
        for (int g=f;g+f<threshold(r);++g)
            tails(rows,g,threshold(r)-1-f-g,q,0);
    }
    const map<pair<int,int>,pair<size_t,Count>> expected={
        {{9,6},{0,0}}, {{9,7},{749,173768}}, {{10,5},{8,60376}},
        {{10,6},{5914,1372048}}, {{11,4},{2,55792}}, {{11,5},{1318,2058716}},
        {{12,4},{94,146828}}
    };
    const map<pair<int,int>,array<Count,3>> stages={
        {{9,6},{25,25,0}}, {{9,7},{111747,94877,960}}, {{10,5},{8,8,8}},
        {{10,6},{53587,48670,48670}}, {{11,4},{2,2,2}}, {{11,5},{15247,14885,14885}},
        {{12,4},{1859,1859,1859}}
    };
    check(stages.at({r,f})==array<Count,3>{Count(found),Count(kept),Count(extended)},
          "Unexpected short intermediate stages");
    check(found>0 && kept>0 && expected.at({r,f})==make_pair(projections.size(),tried),
          "Unexpected short totals");
    cout<<"r="<<r<<", f="<<f<<". Faces "<<found<<", essential "<<kept
        <<", after header test "<<extended<<", projections "<<projections.size()
        <<", partner tests "<<tried<<", survivors 0"<<endl;
}
}


// Positive controls. Use the actual 618-block word list and test its
// ten face pairs in both directions. The combinatorial upper bound is
// separately checked by expansion and exhaustive target enumeration.
void controls(const char* path) {
    r=7;
    q=15;
    ifstream in(path);
    vector<string> words;
    for (string w;in>>w;) {
        check(w.size()==5 && w.find_first_not_of("X01234567")==string::npos,"Control word");
        words.push_back(w);
    }
    check(in.eof() && words.size()==84 && set<string>(words.begin(),words.end()).size()==84,
          "Expected 84 distinct words");
    set<string> required;
    for (char i='1';i<='7';++i) required.insert(string(5,i));
    for (const string& w:words) {
        auto n=count(w.begin(),w.end(),'X');
        check(n<=2 && count(w.begin(),w.end(),'0')==n, "Word profile");
        if (!n) check(required.erase(w)==1,"Unexpected diagonal");
    }
    check(required.empty(),"Missing diagonals");
    stable_sort(words.begin(),words.end(),[](const string& a,const string& b) {
        return count(a.begin(),a.end(),'X')<count(b.begin(),b.end(),'X');
    });
    int tests=0;
    for (int i=0;i<5;++i) for (int j=0;j<5;++j) if (i!=j) {
        vector<Trio> fixed;
        Four u{},v{};
        Trio tails{};
        for (auto& w:words) {
            Trio x{};
            bool common=true;
            int k=0;
            for (int l=0;l<5;++l) if (l!=i && l!=j) {
                if (w[l]=='X') common=false;
                x[k++]=w[l]-'0';
            }
            if (!common) continue;
            bool absent_i=w[i]=='X', absent_j=w[j]=='X';
            if (!absent_j || absent_i) fixed.push_back(x);
            if (absent_i && absent_j) {
                for (int l=0;l<3;++l) if (x[l]) ++tails[l];
            } else if (absent_i || absent_j) {
                auto& counts=absent_i?u:v;
                for (int l=0;l<3;++l) if (!x[l]) ++counts[l];
                if (w[absent_i?j:i]=='0') ++counts[3];
            }
        }
        check(total(u)==8 && total(v)==8 && Arithmetic::allowed(u,v,tails),"Control profiles");
        Support::Requirements req(fixed.data(),int(fixed.size()));
        check(req.any_counts(8),"Failed positive control");
        for (int l=0;l<3;++l) if (v[l]<=3)
            check(v[l]>0 && req.possible(l,v[l],8),"Actual count was rejected");
        ++tests;
    }
    check(tests==20,"Control count");
    // A second test uses only two positions and no tails. In the first
    // list every label in Y occurs with a full X. Reverse for its partner.
    r=9;
    q=17;
    Column x{},y{};
    for (int i=0;i<9;++i) x[i]=y[i]=1+i%7;
    for (int i=0;i<7;++i) y[9+i]=i+1;
    x[16]=1;
    check(Boundary::Pair(x,y).possible(1,7),"Two-position control");
    cout<<"Positive controls passed for 20 ordered face pairs and a two-position example."<<endl;
}

// Small regression examples for the two different symmetry restrictions in D.
void symmetry_controls() {
    r=9;
    q=16;
    auto anchors=Enumerate::patterns();
    check(anchors.size()==2,"Nine-row patterns");
    Column anchor=Enumerate::sorted_header(anchors[0]);
    Column other=Enumerate::sorted_header(anchors[1]);
    if (anchor[6]==7) swap(anchor,other);
    check(anchor==Column{1,2,3,4,5,6,6,7,7} && other==Column{1,2,3,4,5,6,7,7,7},
          "Canonical multiplicity vectors");
    auto options=Enumerate::headers(anchor);
    check(options.size()==169 && Enumerate::headers(other).size()==127,"Header counts");
    Short::Extension extension;
    extension.initialize(anchor,options);
    const Column u={1,2,3,4,5,1,6,6,7}, v={1,2,3,4,5,6,1,6,7};
    auto flags=[&](Column c){return extension.flags.at(extension.identifier.at(c));};
    check(flags(u) && flags(v) && !(flags(u)&flags(v)) &&
          extension.possible(u,v,anchor),"Conflicting row subsets");

    // The full-count vector 1331 has two tied columns. Transform the
    // partner in the same order as the face. The two masks must swap.
    q=17;
    array<Column,3> cols{};
    const string rows[17]={"111","222","333","444","555","666","777","241","422",
                           "012","103","230","320","450","507","604","765"};
    for (int i=0;i<17;++i) for (int j=0;j<3;++j) cols[j][i]=rows[i][j]-'0';
    Boundary::patterns={Trio{2,2,3},Trio{2,3,2}};
    for (int expected:{1,2}) {
        int active=3;
        for (int i=0;i<3;++i) for (int j=i+1;j<3;++j)
            active=Boundary::Pair(cols[i],cols[j]).filter(i,j,active);
        check(active==expected,"Partner order at a tie");
        Boundary::finish(Prepared(cols[0]),Prepared(cols[1]),Prepared(cols[2]),3);
        swap(cols[1],cols[2]);
    }
    Boundary::patterns.clear();
    cout<<"Shared-subset and paired-column symmetry controls passed."<<endl;
}

int main(int argc,char** argv) try {
    check(argc<=2,"Usage: complete40 [control-file]");
    geometry();
    Support::initialize();
    for (int m=0;m<256;m+=2) Boundary::subsets[weight(m)].push_back(m);
    controls(argc>1 ? argv[1] : "inputs/40.words");
    symmetry_controls();
    for (r=9;r<=12;++r) {
        for (int f=max(4,15-r);f<=16-r;++f) Short::run(f);
        auto cases=Arithmetic::cases();
        if (r<11) Boundary::run(cases);
    }
    cout<<"All remaining five-group checks passed."<<endl;
    return 0;
} catch (const exception &e) {
    cerr << e.what() << '\n';
    return 1;
}

''',

    'src/costs.cpp': r'''// Pair costs for optimal40.py and minima40.py. See Appendices B and D.
// No random choices and no external solver. Compile via optimal40.py.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using U = uint64_t;
using List = vector<int>;
constexpr int M = 32802, R = 47, G = 1008, H = 53760, S = 332, T = 1008;
constexpr int W = (T + 63) / 64;
using Bits = array<U, W>;
using Five = array<int, 5>;

Bits tail[21], residual[M];
int rep[R], seed[S], location[M][2], image[R][G], relative[G][G], mask[H][4];
uint8_t price[R][M];

void need(bool test, const string& why) {
    if (!test) throw runtime_error(why);
}

void read_input() {
    int m, r, g, h, s, t;
    cin >> m >> r >> g >> h >> s >> t;
    need(cin && m == M && r == R && g == G && h == H && s == S && t == T, "Dimensions");
    auto read = [](int limit) {
        int value;
        if (!(cin >> value) || value < 0 || value >= limit) throw runtime_error("Index");
        return value;
    };
    for (auto& i : rep) i = read(M);
    auto bits = [] (Bits& a) {
        string word;
        cin >> word;
        need(word.size() == T && word.find_first_not_of("01") == string::npos, "Mask");
        for (int j = 0; j < T; ++j) if (word[j] == '1') a[j/64] |= U(1) << (j%64);
    };
    for (auto& a : tail) bits(a);
    for (auto& a : residual) bits(a);
    for (auto& a : location) { a[0] = read(R); a[1] = read(G); }
    for (auto& a : image) for (auto& j : a) j = read(M);
    for (auto& a : relative) for (auto& j : a) j = read(G);
    for (auto& a : mask) for (auto& j : a) j = read(M);
    for (auto& i : seed) i = read(H);
    for (int x = 0; x < M; ++x)
        need(image[location[x][0]][location[x][1]] == x, "Orbit data");
    for (int i = 0; i < G; ++i)
        need(relative[0][i] == i && relative[i][i] == 0, "Group identity");
}

// For each target store the bitset of all size-k tail choices covering it.
// A pair admits k tails iff the intersection for its residual targets is nonempty.
long long price_layer(int k) {
    int count = 1;
    for (int j = 0; j < k; ++j) count = count * (21 - j) / (j + 1);
    int width = (count + 63) / 64, next = 0;
    vector<vector<U>> cover(T, vector<U>(width));
    for (unsigned subset = 1; subset < (1u << 21); ++subset) {
        if (__builtin_popcount(subset) != k) continue;
        for (int j = 0; j < W; ++j) {
            U missed = ~U(0);
            for (unsigned x = subset; x; x &= x-1) missed &= tail[__builtin_ctz(x)][j];
            U covered = ~missed;
            if (j == W-1 && T%64) covered &= (U(1) << (T%64))-1;
            for (U a = covered; a; a &= a-1)
                cover[64*j + __builtin_ctzll(a)][next/64] |= U(1) << (next%64);
        }
        ++next;
    }
    need(next == count, "Tail enumeration");
    long long new_pairs = 0;
    for (int r = 0; r < R; ++r) for (int y = 0; y < M; ++y) {
        if (price[r][y]) continue;
        int target[T], size = 0;
        for (int j = 0; j < W; ++j) {
            U both = residual[rep[r]][j] & residual[y][j];
            for (U a = both; a; a &= a-1) target[size++] = 64*j + __builtin_ctzll(a);
        }
        if (!size) throw runtime_error("A pair with zero cost");
        for (int w = 0; w < width; ++w) {
            // Start with several spread-out targets to eliminate most batches early.
            U choices = cover[target[0]][w] & cover[target[size/2]][w] &
                        cover[target[size/3]][w] & cover[target[size-1]][w];
            for (int i = 1; choices && i < size; ++i) choices &= cover[target[i]][w];
            if (choices) {
                price[r][y] = uint8_t(k);
                ++new_pairs;
                break;
            }
        }
    }
    return new_pairs;
}

int cost(int x, int y) {
    // If x = a(r) and y = b(s), transform by a^{-1}.
    int a = location[x][1], b = location[y][1];
    return price[location[x][0]][image[location[y][0]][relative[a][b]]];
}

List neighbors[4][M], all_faces;
void make_neighbors() {
    List cheap[R];
    for (int r = 0; r < R; ++r) for (int y = 0; y < M; ++y) {
        if (price[r][y] == 3) cheap[r].push_back(y);
        if (cost(rep[r], y) != price[r][y] || cost(y, rep[r]) != price[r][y])
            throw runtime_error("Cost symmetry");
    }
    // A face can project to a given mask by deleting any one of four slots.
    vector<array<List, 4>> preimage(M);
    for (int f = 0; f < H; ++f) {
        all_faces.push_back(f);
        for (int d = 0; d < 4; ++d) preimage[mask[f][d]][d].push_back(f);
    }
    for (int x = 0; x < M; ++x) {
        int inverse = relative[location[x][1]][0];
        for (int z : cheap[location[x][0]]) {
            int y = image[location[z][0]][relative[inverse][location[z][1]]];
            need(cost(x, y) == 3 && cost(y, x) == 3, "Neighbor construction");
            for (int d = 0; d < 4; ++d) {
                auto& dest = neighbors[d][x];
                const auto& from = preimage[y][d];
                dest.insert(dest.end(), from.begin(), from.end());
            }
        }
    }
}

// Vertices are omitted groups. At vertex i, drop the position of j to
// project onto the triple common to faces i and j.
Five chosen;
int projection(int i, int j) { return mask[chosen[i]][j - (j > i)]; }
int edge(int i, int j) { return cost(projection(i, j), projection(j, i)); }

// Every edge has cost >= 3, and edges crossing components have cost >= 4.
// A nonnegative parent fixes an edge of cost 3. The last pattern also
// fixes edge (1,2) of a triangle. Extra internal edges are always allowed.
long long visited[6];
int searches = 0;
void search(const Five& parent, int split, int p, int spent) {
    ++visited[p];
    if (p == 5) throw runtime_error("Found a sum of at most 36");
    int q = parent[p];
    const List& options = q < 0 ? all_faces : neighbors[q - (q > p)][projection(q, p)];
    int future = 0;
    for (int j = p+1; j < 5; ++j)
        for (int i = 0; i < j; ++i) future += 3 + (i < split && j >= split);
    for (int f : options) {
        chosen[p] = f;
        int score = spent;
        bool valid = true;
        for (int i = 0; i < p; ++i) {
            int c = edge(i, p);
            if ((i < split && p >= split && c == 3) || (split == 3 && p == 2 && c > 3)) {
                valid = false;
                break;
            }
            score += c;
            if (score + 3*(p-i-1) + future > 36) { valid = false; break; }
        }
        if (valid) search(parent, split, p+1, score);
    }
}

void pattern(const string& name, Five parent, int split) {
    fill(visited, visited+6, 0);
    for (int f : seed) {
        chosen[0] = f;
        search(parent, split, 1, 0);
    }
    const int reference[6][5]={
        {332,450,1862,6208,0}, {332,450,1950,8822,0}, {332,450,1950,8822,0},
        {332,450,1648,332,0}, {332,450,1710,348,0}, {332,450,96,31398,0}
    };
    need(searches<6 && equal(visited+1,visited+6,reference[searches]),"Search census");
    ++searches;
    cout << name << "   ";
    for (int p = 1; p <= 5; ++p) cout << visited[p] << " ";
    cout << endl;
}

// Four ordinary faces. A total at most 21 requires three edges of
// price three. They contain a spanning tree or a triangle with isolate.
namespace FourFaces {
long long visits[3]={};
int few46[3]={4,4,4},few39or46[3]={4,4,4};
void search4(int pattern, int p, int spent) {
    if (p==4) {
        need(spent>=19, "Too cheap on four ordinary faces");
        int a=0,b=0;
        for (int i=0; i<4; ++i) {
            int k=location[projection(i,4)][0];
            a += k==46;
            b += k==39 || k==46;
        }
        int j=spent-19;
        ++visits[j];
        few46[j]=min(few46[j],a);
        few39or46[j]=min(few39or46[j],b);
        return;
    }
    int parent=pattern==0?p-1:0;
    bool separate=pattern==2 && p==3;
    const auto& options=separate?all_faces:neighbors[parent][projection(parent,p)];
    for (int f:options) {
        chosen[p]=f;
        int cost_so_far=spent;
        bool valid=true;
        for (int i=0; i<p; ++i) {
            int v=edge(i,p);
            if ((separate && v==3) || (pattern==2 && p==2 && i==1 && v>3)) {
                valid=false;
                break;
            }
            cost_so_far+=v;
        }
        int left=6-p*(p+1)/2;
        if (valid && cost_so_far+3*left<=21) search4(pattern,p+1,cost_so_far);
    }
}
void run() {
    for (int f:seed) {
        chosen[0]=f;
        for (int i=0;i<3;++i) search4(i,1,0);
    }
    for (int i=0;i<3;++i) {
        cout<<"Four faces, sum "<<i+19<<", visits "<<visits[i]
            <<", minimum class 46 count "<<few46[i]
            <<", minimum class 39 or 46 count "<<few39or46[i]<<endl;
    }
    need(visits[0]==72 && visits[1]==608 && visits[2]==33558, "Four-face counts");
    need(few46[0]==4 && few46[1]>=2, "Class 46 counts");
    need(few39or46[0]==4 && few39or46[1]>=3 && few39or46[2]>=1,
         "Class 39 or 46 counts");
}
}

// For equality on five faces we use every partition into connected
// components of price-three pairs that can have at least three edges.
// The seven searches include repeats, removed in minima40.py.
namespace Equality {
int lower(int i,int j,int split,bool triangle) {
    if (i<split && j>=split) return 4;
    if (triangle && i==3 && j==4) return 4;
    return 3;
}

long long found;
void visit(const Five& parent,int split,bool triangle,int p,int spent) {
    if (p==5) {
        need(spent==37,"Unexpected total below 37");
        ++found;
        for (int f:chosen) cout<<f<<' ';
        for (int i=0;i<5;++i) for (int j=i+1;j<5;++j) cout<<edge(i,j)<<' ';
        cout<<'\n';
        return;
    }
    int prev=parent[p];
    // All parents in these seven orders have smaller index than p.
    const auto& options=prev<0?all_faces:neighbors[prev][projection(prev,p)];
    int optimistic=spent;
    for (int j=p;j<5;++j)
        for (int i=0;i<j;++i) optimistic+=lower(i,j,split,triangle);
    if (optimistic>37) return;
    for (int f:options) {
        chosen[p]=f;
        int cost_so_far=spent,estimate=optimistic;
        bool valid=true;
        for (int i=0;i<p;++i) {
            int c=edge(i,p),minimum=lower(i,p,split,triangle);
            estimate+=c-minimum;
            if (estimate>37 || c<minimum || (triangle && p==2 && i==1 && c!=3)) {
                valid=false;
                break;
            }
            cost_so_far+=c;
        }
        if (valid) visit(parent,split,triangle,p+1,cost_so_far);
    }
}

void run() {
    const Five parent[7]={{-1,0,1,2,3},{-1,0,0,0,3},{-1,0,0,0,0},
                          {-1,0,1,2,-1},{-1,0,0,0,-1},{-1,0,0,-1,3},{-1,0,0,-1,-1}};
    const int split[7]={5,5,5,4,4,3,3};
    cerr<<"Five faces, sum 37, visits by pattern";
    for (int i=0;i<7;++i) {
        found=0;
        for (int f:seed) {
            chosen[0]=f;
            visit(parent[i],split[i],i==6,1,0);
        }
        cerr<<" "<<found;
        need(found==((i==3||i==4)?36:0),"Unexpected equality count");
    }
    cerr<<endl;
}
}

int main(int argc, char** argv) {
    bool equality=argc==2 && string(argv[1])=="--equality";
    need(argc==1 || equality,"Invalid option");
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    read_input();
    long long sum = 0;
    // A solution with one tail could also use two. Start at two.
    for (int k = 2; k <= 7; ++k) {
        long long found = price_layer(k);
        if (!equality) cout << "Cost " << k << "   " << found << " pairs" << endl;
        need(k != 2 || !found, "Two tails suffice for some pair");
        const int expected[6]={0,94,143788,1262263,129926,5623};
        need(found==expected[k-2],"Price distribution");
        sum += found;
    }
    need(sum == 1LL * M * R, "Incomplete cost table");
    make_neighbors();
    if (equality) { Equality::run(); return 0; }
    FourFaces::run();
    cout << "Partial assignments remaining after 1, 2, 3, 4, 5 vertices" << endl;
    pattern("Path 5", { -1, 0, 1, 2, 3 }, 5);
    pattern("Fork 5", { -1, 0, 0, 0, 3 }, 5);
    pattern("Star 5", { -1, 0, 0, 0, 0 }, 5);
    pattern("Path 4 + isolated", { -1, 0, 1, 2, -1 }, 4);
    pattern("Star 4 + isolated", { -1, 0, 0, 0, -1 }, 4);
    pattern("Triangle + edge", { -1, 0, 0, -1, 3 }, 3);
    need(searches==6,"Missing search");
    cout << "No sum <= 36. At 7 diagonal and 40 four-group words,"
            " at least 37 three-group words are necessary." << endl;
}
''',

    'src/faces.cpp': r'''// Enumerate inclusion-minimal non-diagonal faces of sizes 9 and 10.
// Compile this translation unit alone with -O3 -std=c++17.
// A zero denotes a full coordinate. The fixed seven diagonals are implicit.
#include <algorithm>
#include <array>
#include <cstdint>
#include <functional>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using Row = array<int, 4>;
using System = vector<Row>;
using Change = array<int, 8>;
using Column = array<int, 10>;

void require(bool ok, const char* message) {
    if (!ok) throw runtime_error(message);
}

vector<Change> linear;
vector<Row> orders;
bool hits[256];
int n;  // face size
set<System> classes;
long long irreducible[2];

void initialize() {
    for (int a=1; a<8; ++a) for (int b=1; b<8; ++b) for (int c=1; c<8; ++c)
        if (a!=b && a!=c && b!=c && (a^b)!=c)
            linear.push_back({0,a,b,a^b,c,a^c,b^c,a^b^c});
    Row order = {0,1,2,3};
    do orders.push_back(order); while (next_permutation(order.begin(), order.end()));
    // A set of symbols serves every pair difference iff it includes 0
    // or contains all three nonzero vectors on some Fano line.
    for (int mask=0; mask<256; ++mask) {
        hits[mask] = (mask & 1);
        for (int x=1; x<8; ++x) for (int y=1; y<x; ++y)
            if ((mask>>x & 1) && (mask>>y & 1) && (mask>>(x^y) & 1))
                hits[mask] = true;
        bool direct = true;
        for (int d=1; d<8; ++d) {
            bool found = false;
            for (int a=0; a<8; ++a)
                if ((mask>>a & 1) && !__builtin_parity(a&d)) found = true;
            direct &= found;
        }
        require(direct==hits[mask], "Line criterion");
    }
    require(linear.size()==168 && orders.size()==24, "Action sizes");
}

void record(const System& f, int branch) {
    ++irreducible[branch];
    Row count{};
    for (auto w : f) for (int j=0; j<4; ++j) count[j] += (w[j]==0);
    // Compare the multiplicities of full columns first, then rows in order.
    System best, a(n);
    for (auto p : orders) {
        if (count[p[0]]>count[p[1]] || count[p[1]]>count[p[2]] ||
            count[p[2]]>count[p[3]]) continue;
        for (const auto& g : linear) {
            for (int i=0; i<n; ++i)
                for (int j=0; j<4; ++j) a[i][j] = g[f[i][p[j]]];
            sort(a.begin(), a.end());
            if (best.empty() || a<best) best=a;
        }
    }
    classes.insert(best);
}

namespace One {
using U = uint64_t;
using Bits = array<U,16>;  // 1012 positions
using Options = array<U,3>;  // 147 positions
int id(Row w) {
    return ((w[0]*8+w[1])*8+w[2])*8+w[3];
}
Bits cover[4096], all;
vector<Row> pool[8];
Options which[8][1012];

void include(Bits& a, const Bits& b) {
    for (int i=0; i<16; ++i) a[i] |= b[i];
}

bool minimal(const System& f) {
    // At least one privately covered target per word.
    Bits prefix[11]{};
    for (int i=0; i<n; ++i) {
        prefix[i+1]=prefix[i];
        include(prefix[i+1],cover[id(f[i])]);
    }
    require(prefix[n]==all, "Candidate was not a cover");
    Bits suffix{};
    for (int i=n-1; i>=0; --i) {
        bool full = true;
        for (int k=0; k<16; ++k)
            if ((suffix[k]|prefix[i][k])!=all[k]) { full=false; break; }
        if (full) return false;
        include(suffix,cover[id(f[i])]);
    }
    return true;
}

void prepare() {
    for (int key=0; key<4096; ++key) {
        Row w={key/512,key/64%8,key/8%8,key%8};
        if (count(w.begin(),w.end(),0)!=1) continue;
        int pos=0;
        auto mark=[&](bool ok) {
            if (ok) cover[key][pos/64] |= U(1)<<(pos%64);
            all[pos/64] |= U(1)<<(pos%64);
            ++pos;
        };
        for (int i=0; i<4; ++i) mark(!w[i]);
        for (int i=0; i<4; ++i) for (int j=0; j<4; ++j) if (i!=j) {
            for (int c=1; c<=7; ++c) for (int d=1; d<=7; ++d)
                if (__builtin_parity(c&d))
                    mark((!w[i] || w[i]==c) && !__builtin_parity(d&w[j]));
        }
        for (int k=0; k<4; ++k) for (const auto& g : linear)
            mark(!__builtin_parity(w[(k+1)%4]&g[1]) &&
                 !__builtin_parity(w[(k+2)%4]&g[2]) &&
                 !__builtin_parity(w[(k+3)%4]&g[4]));
        require(pos==1012, "Target count");
        if (!w[0]) continue;
        int at=pool[w[0]].size();
        for (int i=0; i<1012; ++i) if (cover[key][i/64]>>(i%64)&1)
            which[w[0]][i][at/64] |= U(1)<<(at%64);
        pool[w[0]].push_back(w);
    }
    for (int x=1; x<8; ++x) require(pool[x].size()==147, "Row pool");
}

template<class Work>
void foreach_bit(Options bits, Work work) {
    for (int k=0; k<3; ++k) for (U v=bits[k]; v; v&=v-1)
        work(64*k+__builtin_ctzll(v));
}

// Two final rows with the same first symbol. Choose one on the first
// uncovered target and intersect the options for every target left.
void finish(System& f, Bits known, int t, int past) {
    int pivot=-1;
    for (int i=0; i<16; ++i) if (known[i]!=all[i]) {
        pivot=64*i+__builtin_ctzll(all[i]^known[i]);
        break;
    }
    if (pivot<0) return;  // both remaining rows would be redundant
    Options first=which[t][pivot];
    foreach_bit(first,[&](int a) {
        if (a<=past) return;
        auto w=pool[t][a];
        const Bits& mask=cover[id(w)];
        Options last={~U(0),~U(0),~U(0)};
        bool more=false;
        for (int i=0; i<16; ++i) {
            for (U v=all[i]&~(known[i]|mask[i]); v; v&=v-1) {
                more=true;
                const auto& row=which[t][64*i+__builtin_ctzll(v)];
                for (int k=0; k<3; ++k) last[k] &= row[k];
                if (!(last[0]|last[1]|last[2])) return;
            }
        }
        if (!more) return;
        foreach_bit(last,[&](int b) {
            if (b<=past || (b<a && (first[b/64]>>(b%64)&1))) return;
            f.push_back(w);
            f.push_back(pool[t][b]);
            if (minimal(f)) record(f,0);
            f.pop_back();
            f.pop_back();
        });
    });
}

void enumerate(int length) {
    int last=length==9?0:7;
    // The pair of excess symbols (0 means no second excess) and the
    // three normals of the single full-first word up to GL and S3.
    using Header=array<int,5>;
    set<Header> heads;
    for (int x=1; x<=7; ++x) for (int y=(last?x:0); y<=last; ++y)
        for (int i=1; i<=7; ++i) for (int j=i; j<=7; ++j) for (int k=j; k<=7; ++k) {
            Header h={x,y,i,j,k};
            for (const auto& g : linear) {
                Header v={g[x],g[y],g[i],g[j],g[k]};
                if (y && v[0]>v[1]) swap(v[0],v[1]);
                sort(v.begin()+2,v.end());
                h=min(h,v);
            }
            heads.insert(h);
        }
    for (auto h:heads) {
        int x=h[0],y=h[1];
        Row p={0,h[2],h[3],h[4]};
        System f={p};
        vector<int> singles;
        for (int c=1; c<=7; ++c) if (c!=x && c!=y) singles.push_back(c);
        vector<array<int,2>> pairs;
        if (y && y!=x) {
            for (int a=0; a<147; ++a) for (int b=0; b<a; ++b) {
                bool ok=true;
                for (int j=1; j<=3; ++j)
                    if (!hits[(1<<p[j])|(1<<y)|(1<<pool[y][a][j])|(1<<pool[y][b][j])])
                        ok=false;
                if (ok) pairs.push_back({a,b});
            }
        }
        function<void(size_t, Bits)> visit=[&](size_t level, Bits known) {
            if (level<singles.size()) {
                int c=singles[level];
                for (int j=1; j<=3; ++j) {
                    Row w={c,c^p[1],c^p[2],c^p[3]};
                    w[j]=0;
                    if (count(w.begin(),w.end(),0)!=1) continue;
                    f.push_back(w);
                    Bits add=known;
                    include(add,cover[id(w)]);
                    visit(level+1,add);
                    f.pop_back();
                }
            } else if (!y) {
                finish(f,known,x,-1);
            } else if (x==y) {
                for (int a=0; a<145; ++a) {
                    auto w=pool[x][a];
                    f.push_back(w);
                    Bits add=known;
                    include(add,cover[id(w)]);
                    finish(f,add,x,a);
                    f.pop_back();
                }
            } else {
                for (auto ab:pairs) {
                    Bits add=known;
                    for (int a:ab) {
                        auto w=pool[y][a];
                        include(add,cover[id(w)]);
                        f.push_back(w);
                    }
                    finish(f,add,x,-1);
                    f.pop_back();
                    f.pop_back();
                }
            }
        };
        visit(0,cover[id(p)]);
    }
}
}


// With no single full position the multiplicities are (3,2,2,2)
// for nine rows, or (4,2,2,2) and (3,3,2,2) for ten rows.
// Store columns in the common order of their full rows.
namespace Many {
Row size0, start;
using List=vector<Column>;
List pools[4][8];

bool pair_ok(const Column& a, const Column& b) {
    int u[8]={},v[8]={};
    for (int j=0; j<n; ++j) {
        u[a[j]] |= 1<<b[j];
        v[b[j]] |= 1<<a[j];
    }
    for (int c=1; c<=7; ++c)
        if (!hits[u[0]|u[c]|(1<<c)] || !hits[v[0]|v[c]|(1<<c)]) return false;
    return true;
}

bool triple_ok(const Column& a, const Column& b, const Column& c) {
    int positions[3][8]={};
    int j=0;
    for (auto v:{&a,&b,&c}) {
        for (int d=1; d<=7; ++d)
            for (int i=0; i<n; ++i)
                if (!__builtin_parity(d&(*v)[i])) positions[j][d] |= 1<<i;
        ++j;
    }
    for (const auto& g:linear)
        if (!(positions[0][g[1]] & positions[1][g[2]] & positions[2][g[4]]))
            return false;
    return true;
}

set<Column> first_columns() {
    // Relabel for the first column and order rows inside each full group.
    // Groups of equal size among the last three may also be exchanged.
    set<Column> out;
    Column a{};
    function<void(int)> generate=[&](int i) {
        if (i<n) {
            int low=(i==start[1] || i==start[2] || i==start[3])?1:a[i-1];
            for (int j=low; j<=7; ++j) {
                a[i]=j;
                generate(i+1);
            }
            return;
        }
        Column best=a;
        for (const auto& g:linear) {
            Column t=a;
            for (int j=0; j<n; ++j) t[j]=g[t[j]];
            for (int k=1; k<4; ++k)
                sort(t.begin()+start[k],t.begin()+start[k]+size0[k]);
            for (int j=2; j<4; ++j) for (int k=j; k>1 && size0[k]==size0[k-1]; --k) {
                auto p=t.begin()+start[k-1],q=t.begin()+start[k];
                if (lexicographical_compare(q,q+size0[k],p,q)) swap_ranges(p,q,q);
            }
            best=min(best,t);
        }
        out.insert(best);
    };
    generate(size0[0]);
    return out;
}

void other_columns(int j) {
    // A twice-full column can miss at most one label. If c is missing,
    // the two rows full here must have distinct entries summing to c in
    // every other column.
    for (auto& list:pools[j]) list.clear();
    Column b{};
    function<void(int,int)> visit=[&](int i, int used) {
        if (i==n) {
            int missing=254^used;
            if (size0[j]==2 && __builtin_popcount(missing)>1) return;
            int key=(size0[j]==2 && missing)?__builtin_ctz(missing):0;
            pools[j][key].push_back(b);
            return;
        }
        if (i==start[j]) {
            visit(i+size0[j],used);
            return;
        }
        // While the first column is full, order rows by column two.
        int low=(j==1 && i && i<size0[0])?b[i-1]:1;
        for (int x=low; x<=7; ++x) {
            b[i]=x;
            visit(i+1,used|(1<<x));
        }
    };
    visit(0,0);
}

List candidates(int j,const Column& a) {
    List rows;
    int pos=start[j];
    int missing=size0[j]==2?a[pos]^a[pos+1]:0;
    for (int key=0; key<=7; ++key) if (!key || key==missing)
        for (const auto& b:pools[j][key]) if (pair_ok(a,b)) rows.push_back(b);
    return rows;
}

void complete(const Column& a) {
    List one=candidates(1,a);
    if (one.empty()) return;
    List two=candidates(2,a);
    if (two.empty()) return;
    List three=candidates(3,a);
    if (three.empty()) return;
    // The positions of the full rows are part of the columns, so we
    // may process the smallest domain first.
    if (two.size()<one.size()) one.swap(two);
    if (three.size()<one.size()) one.swap(three);
    if (three.size()<two.size()) two.swap(three);
    for (const Column& b:one) {
        List cs,ds;
        for (const auto& c:two)
            if (pair_ok(b,c) && triple_ok(a,b,c)) cs.push_back(c);
        if (cs.empty()) continue;
        for (const auto& d:three)
            if (pair_ok(b,d) && triple_ok(a,b,d)) ds.push_back(d);
        for (const auto& c:cs) for (const auto& d:ds) {
            if (!pair_ok(c,d) || !triple_ok(a,c,d) || !triple_ok(b,c,d)) continue;
            System s(n);
            for (int t=0; t<n; ++t) s[t]={a[t],b[t],c[t],d[t]};
            if (One::minimal(s)) record(s,1);
        }
    }
}

void enumerate(Row sizes) {
    size0=sizes;
    for (int j=1; j<=3; ++j) start[j]=start[j-1]+size0[j-1];
    require(start[3]+size0[3]==n,"Full row counts");
    for (int j=1; j<=3; ++j) other_columns(j);
    for (const auto& a:first_columns()) complete(a);
}
}

int main() {
    initialize();
    One::prepare();
    for (n=9; n<=10; ++n) {
        classes.clear();
        irreducible[0]=irreducible[1]=0;
        One::enumerate(n);
        cerr << "Size " << n << ", representatives with a once-full column: "
             << classes.size() << endl;
        if (n==9) {
            Many::enumerate({3,2,2,2});
        } else {
            Many::enumerate({4,2,2,2});
            Many::enumerate({3,3,2,2});
        }
        cerr << "Irreducible normalized lists: " << irreducible[0] << " and "
             << irreducible[1] << ". Orbits: " << classes.size() << endl;
        require(classes.size()==(n==9?1:9389),"Unexpected family size");
        for (const auto& f:classes) {
            for (auto w:f) cout<<w[0]<<w[1]<<w[2]<<w[3]<<' ';
            cout<<'\n';
        }
    }
}

''',

    'src/graphs24.cpp': r'''// Finite graph facts for the three-profile lower bound. No solver required.
// Graphs are masks on the 28 unordered pairs of an eight-set.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <set>
#include <stdexcept>
#include <vector>

using namespace std;
using Mask = uint32_t;
constexpr Mask ALL = (1u << 28) - 1;
Mask edge[8][8]{};
vector<Mask> sets;
int size_of(Mask x) { return __builtin_popcount(x); }
void check(bool ok, const char* message) {
    if (!ok) throw runtime_error(message);
}

array<int, 8> degrees(Mask g) {
    array<int, 8> d{};
    for (int i = 0; i < 8; ++i)
        for (int j = 0; j < 8; ++j)
            if (edge[i][j] & g) ++d[i];
    return d;
}

// Order vertices by degree, then try all orders within each equal-degree class.
// Choosing the least resulting mask identifies graphs up to relabelling.
Mask canonical(Mask g) {
    auto d = degrees(g);
    array<int, 8> order{0,1,2,3,4,5,6,7};
    sort(order.begin(), order.end(), [&](int a, int b) {
        return d[a] == d[b] ? a < b : d[a] < d[b];
    });
    vector<int> ends{0};
    for (int i = 1; i < 8; ++i)
        if (d[order[i]] != d[order[i-1]]) ends.push_back(i);
    ends.push_back(8);
    Mask best = ALL;
    for (;;) {
        Mask trial = 0;
        for (int i = 1; i < 8; ++i)
            for (int j = 0; j < i; ++j)
                if (g & edge[order[i]][order[j]]) trial |= edge[i][j];
        best = min(best, trial);
        size_t j = 1;
        while (j < ends.size() &&
               !next_permutation(order.begin()+ends[j-1], order.begin()+ends[j])) ++j;
        if (j == ends.size()) return best;
    }
}

struct Cover {
    Mask united, repeated;
    array<int,4> indices;
};
vector<Cover> four;
void prepare() {
    int b = 0;
    for (int i = 0; i < 8; ++i)
        for (int j = i+1; j < 8; ++j)
            edge[i][j] = edge[j][i] = 1u << b++;
    for (Mask s = 0; s < 256; ++s) {
        if (size_of(s) != 4) continue;
        Mask inside = 0;
        for (int i = 0; i < 8; ++i)
            for (int j = i+1; j < 8; ++j)
                if ((s >> i & 1) && (s >> j & 1)) inside |= edge[i][j];
        sets.push_back(inside);
    }
    check(sets.size() == 70, "Wrong number of four-sets");
    int maximum3 = 0, maximum4 = 0;
    for (int i = 0; i < 70; ++i) for (int j = 0; j < i; ++j)
        for (int k = 0; k < j; ++k) {
            Mask g = sets[i] | sets[j] | sets[k];
            maximum3 = max(maximum3, size_of(g));
            for (int l = 0; l < k; ++l) {
                Mask u = g | sets[l];
                maximum4 = max(maximum4, size_of(u));
                if (size_of(u) < 18) continue;
                Mask r = (sets[i]&sets[j]) | (sets[i]&sets[k]) |
                         (sets[j]&sets[k]) | (g&sets[l]);
                four.push_back({u, r, {i,j,k,l}});
            }
        }
    check(maximum3 == 17 && maximum4 == 22, "Unexpected pair maxima");
}

// Bound L(H), the number of four-sets used by some cover of H of length four.
// Return false when no such cover exists.
bool ledger = false;
bool test(Mask g) {
    int h = size_of(g);
    bool used[70]{};
    Mask common = g;
    int covers = 0;
    array<int,4> sample{-1,-1,-1,-1};
    for (const auto& cover : four) {
        if (g & ~cover.united) continue;
        if (++covers == 1) sample = cover.indices;
        common &= cover.repeated;
        for (int i : cover.indices) used[i] = true;
    }
    int L = count(used, used+70, true);
    if (!covers) common = 0;
    bool empty_slice = false, cut = false;
    for (Mask q : sets) {
        if (!(q & g)) empty_slice = true;
        for (Mask p : sets) {
            // Disjoint vertex sets have a union of 12 internal edges and
            // degree 3 at each vertex. Their remaining 16 edges make a cut.
            if (q&p) continue;
            auto d = degrees(q|p);
            if (*max_element(d.begin(), d.end()) == 3 && !(ALL & ~(p|q|g))) cut = true;
        }
    }
    int inc = 0;
    for (int d : degrees(g)) inc += (2*d+2)/3;
    int mu = max(14+(h+2)/3, 14+(inc+3)/4);
    if (cut) mu = max(mu,22);
    if (ledger) {
        cout << h << ',' << g << ',' << mu << ',' << cut << ',' << empty_slice
             << ',' << covers << ',' << L << ',' << common;
        for (auto v : sample) cout << ',' << v;
        cout << '\n';
    }
    if (!L) return false;
    if (h == 18) check(L <= 16 || (L <= 40 && mu >= 21), "Case 18");
    if (h == 19) check(L <= 20 || (L <= 24 && empty_slice), "Case 19");
    if (h == 20) check(L <= 8 || (mu >= 22 && (L <= 20 || (L <= 24 && empty_slice))),
                       "Case 20");
    if (h == 21 || h == 22) check(L <= 8 && common && mu >= 22, "Case 21 or 22");
    return true;
}

void matching() {
    Mask missing = edge[0][1] | edge[2][3] | edge[4][5] | edge[6][7];
    int hits = 0;
    for (const auto& f : four) {
        for (int j = 0; j < f.indices[3]; ++j) {
            if ((f.united | sets[j] | missing) != ALL) continue;
            int one = 0, two = 0;
            for (int k : {f.indices[0], f.indices[1], f.indices[2], f.indices[3], j}) {
                int w = size_of(sets[k] & missing);
                one += (w == 1);
                two += (w == 2);
            }
            check(one <= 4*two, "Five-set cover of the matching complement");
            ++hits;
        }
    }
    // Any four members of such a five-set cover contain at least 24-6 edges.
    check(hits == 52, "Number of five-set covers");
    if (!ledger) cout << "Five-set covers of the matching complement: " << hits << '\n';
}

int main(int argc, char **argv) try {
    ledger = argc == 2 && string(argv[1]) == "--ledger";
    check(argc == 1 || ledger, "Usage: graphs24 [--ledger]");
    // Counts for the complements with r=6,...,10 edges in that order.
    const int reference[5][2] = {{15,1}, {50,4}, {124,27}, {271,140}, {515,442}};
    int rows = 0;
    prepare();
    matching();
    set<Mask> level{0};
    if (ledger) cout << "h,edges,mu_bound,cut,independent,covers,L,repeated,Q1,Q2,Q3,Q4\n";
    else cout << "Edges   graph classes with max degree <= 6   covered by four\n";
    for (int r = 1; r <= 10; ++r) {
        // Form complements by adjoining an arbitrary missing pair.
        set<Mask> next;
        for (Mask m : level) for (int i = 0; i < 28; ++i)
            if (!(m >> i & 1)) next.insert(canonical(m | (1u << i)));
        level.swap(next);
        if (r < 6) continue;
        int all = 0, good = 0;
        for (Mask m : level) {
            auto d = degrees(m);
            if (*min_element(d.begin(), d.end()) == 0) continue;
            ++all;
            if (test(ALL ^ m)) ++good;
        }
        check(rows == r-6 && rows < 5, "Out-of-order graph census");
        check(all == reference[rows][0] && good == reference[rows][1], "Wrong graph census");
        ++rows;
        if (!ledger) cout << 28-r << "   " << all << "   " << good << '\n';
    }
    check(rows == 5, "Incomplete graph census");
    if (!ledger) cout << "Graph checks passed." << endl;
    return 0;
} catch (const exception &e) {
    cerr << e.what() << '\n';
    return 1;
}
''',

    'src/intersection.cpp': r'''// Second direction: for every (t-1)-subset P, intersect incidence lists.
// The union of the surviving blocks must contain every label after max(P).
// This tests every t-subset, with essentially constant extra storage.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U = uint64_t;
struct Test {
    int v, k, t;
    U total = 0, full = 0;
    vector<U> blocks;
    vector<vector<U>> containing;
    vector<vector<U>> work;

    explicit Test(const string& path) {
        string name = path.substr(path.find_last_of("/\\") + 1);
        istringstream title(name);
        char a, b;
        if (!(title >> v >> a >> k >> b >> t) || a != '.' || b != '.' ||
            name != to_string(v) + "." + to_string(k) + "." + to_string(t) + ".txt" ||
            v > 63 || k > v || t > k || t < 2)
            throw runtime_error("Use v.k.t.txt, t >= 2 and v <= 63");
        full = (U(1) << v) - 1;
        ifstream file(path);
        if (!file) throw runtime_error("Missing file");
        set<U> seen;
        string line;
        while (getline(file, line)) {
            istringstream input(line);
            int count = 0;
            U row = 0;
            string token;
            while (input >> token) {
                // Check the digits before multiplication, so even long
                // sequences cannot overflow. Here v is at most 63.
                int x = 0;
                for (char c : token) {
                    if (c < '0' || c > '9') throw runtime_error("Bad label");
                    x = 10*x + (c - '0');
                    if (x > v) throw runtime_error("Bad label");
                }
                if (!x) throw runtime_error("Bad label");
                ++count;
                row |= U(1) << (x-1);
            }
            if (!input.eof() || count != k || __builtin_popcountll(row) != k ||
                !seen.insert(row).second) throw runtime_error("Invalid row");
            blocks.push_back(row);
        }
        if (file.bad()) throw runtime_error("Input error");
        size_t width = (blocks.size() + 63) / 64;
        containing.assign(v, vector<U>(width));
        work.assign(t, vector<U>(width));
        for (size_t j = 0; j < blocks.size(); ++j)
            for (int i = 0; i < v; ++i) if ((blocks[j] >> i) & 1)
                containing[i][j/64] |= U(1) << (j%64);
        fill(work[0].begin(), work[0].end(), ~U(0));
        extend(0, 0);
        U expected = 1;
        for (int i = 1; i <= t; ++i)
            expected = U(static_cast<__uint128_t>(expected) * (v+1-i) / i);
        if (total != expected) throw runtime_error("Unexpected number of targets");
        cout << name << "   " << blocks.size() << " blocks   " << total
             << " targets   0 missed" << endl;
    }

    void extend(int depth, int first) {
        const auto& current = work[depth];
        if (depth == t-2) {
            for (int x = first; x < v-1; ++x) {
                U need = full & (~U(0) << (x+1));
                const auto& row = containing[x];
                for (size_t j = 0; j < current.size() && need; ++j) {
                    U present = row[j] & current[j];
                    while (present && need) {
                        need &= ~blocks[j*64 + __builtin_ctzll(present)];
                        present &= present-1;
                    }
                }
                if (need) throw runtime_error("A target is uncovered");
                total += v-1-x;
            }
        } else {
            auto& next = work[depth+1];
            for (int x = first; x <= v-t+depth; ++x) {
                const auto& row = containing[x];
                for (size_t j = 0; j < current.size(); ++j) next[j] = row[j] & current[j];
                extend(depth+1, x+1);
            }
        }
    }
};

int main(int argc, char **argv) {
    try {
        if (argc < 2) throw runtime_error("Usage: intersection blocks/*.txt");
        U total = 0;
        for (int j = 1; j < argc; ++j) total += Test(argv[j]).total;
        cout << total << " targets checked" << endl;
        return 0;
    } catch (const exception& e) {
        cerr << e.what() << endl;
        return 1;
    }
}
''',

    'src/latin48.cpp': r'''// Appendix C. Permutations on fifteen nonzero normals.
// Compile with c++ -O3 -std=c++17 latin48.cpp. No external files.
#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using Map = array<int,16>;                   // always fix zero
using Line = array<int,3>;
using Partial = array<int,35>;              // -1 means undefined
vector<Line> lines;
int index_of[16][16];

void require(bool b) {
    if (!b) throw runtime_error("Unexpected finite result in Appendix C");
}
void init() {
    for (int a=1; a<16; ++a) for (int b=a+1; b<16; ++b) if ((a^b)>b) {
        Line L = {a,b,a^b};
        for (int x : L) for (int y : L) if (x != y) index_of[x][y] = lines.size();
        lines.push_back(L);
    }
    require(lines.size()==35 && lines.front()==Line{1,2,3});
}
Map linear(int a, int b, int c, int d) {
    Map r = {0,a,b,a^b,c,c^a,c^b,c^a^b};
    for (int i=0; i<8; ++i) r[i+8] = r[i]^d;
    return r;
}
Map inverse(const Map& p) {
    Map r{};
    for (int i=1; i<=15; ++i) r[p[i]]=i;
    return r;
}
string name(const Map& p) {
    string s;
    for (int i=1; i<=15; ++i) s += "0123456789ABCDEF"[p[i]];
    return s;
}

// Accumulate all forced line pairs in both directions. Each input and
// output may appear on at most one pair.
struct Row {
    Map p;
    Partial forward, backward;
    explicit Row(Map t) : p(t) { forward.fill(-1); backward.fill(-1); }
    bool insert(const Map& t, bool reverse) {
        for (int r=0; r<35; ++r) {
            auto [x,y,z] = lines[r];
            int a=t[x], b=t[y], c=t[z];
            if ((a^b^c)==0) continue;
            int L=r, M=index_of[a^b][b^c];
            if (reverse) swap(L,M);
            if ((forward[L]>=0 && forward[L]!=M) ||
                (backward[M]>=0 && backward[M]!=L)) return false;
            forward[L]=M;
            backward[M]=L;
        }
        return true;
    }
    bool compatible(const Row& other) const {
        for (int i=1; i<16; ++i) if (p[i]==other.p[i]) return false;
        for (int i=0; i<35; ++i) if (forward[i]>=0) {
            int m=forward[i];
            if (other.forward[i]>=0 && other.forward[i]!=m) return false;
            if (other.backward[m]>=0 && other.backward[m]!=i) return false;
        }
        return true;
    }
    int sum() const { return p[1]^p[2]^p[3]; }
    int defects() const { return 35-count(forward.begin(),forward.end(),-1); }
};

set<Map> normalized() {
    // sigma(1,2,3,4)=(1,2,4,8). The other values start sorted.
    Map p={0,1,2,4,8,3,5,6,7,9,10,11,12,13,14,15};
    set<Map> result;
    int seen=0, forward=0;
    do {
        ++seen;
        Row s(p);
        if (!s.insert(p,false)) continue;
        ++forward;
        int n=s.defects();
        if (!s.insert(inverse(p),true)) continue;
        require(s.defects()==n); // here the inverse added no extra pairs
        result.insert(p);
    } while (next_permutation(p.begin()+5,p.end()));
    cout << "m=4: normalized " << seen << ", forward " << forward
         << ", both " << result.size() << "\n";
    require(seen==39916800 && forward==71744 && result.size()==1936);
    return result;
}

// Enumerate normalized members of p's GL x GL orbit by taking all
// ordered input bases with the required independence on the output side.
set<Map> orbit(const Map& p) {
    set<Map> result;
    for (int a=1; a<16; ++a) for (int b=1; b<16; ++b) {
        if (a==b || (p[a]^p[b])==p[a^b]) continue;
        Map W=linear(p[a],p[b],p[a^b],0);
        for (int c=1; c<16; ++c) {
            if (find(W.begin(),W.end(),p[c])!=W.end()) continue;
            Map Q=inverse(linear(p[a],p[b],p[a^b],p[c]));
            Map U=linear(a,b,c,0);
            for (int d=1; d<16; ++d) {
                if (find(U.begin(),U.end(),d)!=U.end()) continue;
                Map P=linear(a,b,c,d), s{};
                for (int x=1; x<16; ++x) s[x]=Q[p[P[x]]];
                result.insert(s);
            }
        }
    }
    return result;
}

// Return true if a disjoint, compatible subfamily extending the given
// one has XOR sum zero on the fixed line. Lists never contain duplicates.
bool zero_sum(const vector<Row>& rows, vector<int> left, int sum, int& count_sets) {
    ++count_sets;
    if (sum==0) return true;
    while (!left.empty()) {
        int i=left.back();
        left.pop_back();
        vector<int> next;
        for (int j : left) if (rows[i].compatible(rows[j])) next.push_back(j);
        if (zero_sum(rows,next,sum^rows[i].sum(),count_sets)) return true;
    }
    return false;
}


// Generate each admissible permutation defective on 123 with direction
// 356 exactly once. Choose x as the least further input whose image lies
// outside span(a,b,c). There are at most four unused nonzero vectors
// inside this span. The deterministic y completes the input basis.
void partners(const set<Map>& norm, const vector<Row>& reps) {
    vector<vector<Row>> matches(7);
    int last_pivot = 0;
    bool example = false;
    int total=0;
    for (int a=1; a<16; ++a) for (int b=1; b<16; ++b) for (int c=1; c<16; ++c) {
        if (a==b || b==c || a==c || (a^b)==c) continue;
        if (index_of[a^b][b^c]!=index_of[3][5]) continue;
        Map W=linear(a,b,c,0);
        auto inside = [&](int v){ return find(W.begin(),W.end(),v)!=W.end(); };
        for (int d=1; d<16; ++d) {
            if (inside(d)) continue;
            Map Q=linear(a,b,c,d);
            for (int x=4; x<=8; ++x) {
                Map P=linear(1,2,x,x==8?4:8);
                for (const Map& t : norm) {
                    Map u{};
                    for (int i=1; i<=15; ++i) u[P[i]]=Q[t[i]];
                    bool first=true;
                    for (int i=4; i<x; ++i) if (!inside(u[i])) first=false;
                    if (!first) continue;
                    ++total;
                    Row s(u);
                    require(s.insert(u,false) && s.insert(inverse(u),true));
                    for (int j=0; j<7; ++j)
                        if (s.compatible(reps[j])) {
                            matches[j].push_back(s);
                            if (j==5 && x==8) {
                                ++last_pivot;
                                if (name(u)=="CF96A3548BD2E71") example = true;
                            }
                        }
                }
            }
        }
    }
    require(total==1672704);
    require(name(reps[5].p)=="12489AB3567CDEF" && last_pivot==8 && example);
    cout<<"Eight partners of row six first leave the image span at input 8."<<endl;
    cout << "All extensions with defect 123 -> 356: " << total << "\n";
    const int expected[7]={0,0,7,2,8,33,0}, families[7]={1,1,8,3,9,50,1};
    for (int i=0; i<7; ++i) {
        vector<int> left;
        set<Map> distinct;
        for (int j=0; j<(int)matches[i].size(); ++j) {
            left.push_back(j);
            require(distinct.insert(matches[i][j].p).second);
        }
        int n=0;
        require(!zero_sum(matches[i],left,reps[i].sum(),n));
        cout << name(reps[i].p) << "   " << left.size() << " partners, " << n
             << " families, none with sum zero\n";
        require((int)left.size()==expected[i] && n==families[i]);
    }
}

int main() {
    init();
    auto norm=normalized(), todo=norm;
    vector<Row> reps;
    const int sizes[9]={496,528,112,576,136,24,24,32,8};
    while (!todo.empty()) {
        auto p=*todo.begin();
        auto group=orbit(p);
        require(group.count(p)==1 && reps.size()<9 &&
                (int)group.size()==sizes[reps.size()]);
        for (const Map& q : group) require(todo.erase(q)==1);
        Row s(p);
        require(s.insert(p,false) && s.insert(inverse(p),true));
        reps.push_back(s);
        cout << name(p) << "   orbit members in normalization " << group.size()
             << "   defects " << s.defects() << "\n";
    }
    require(reps.size()==9);
    partners(norm,reps);
    // Last representatives are linear images of a translation by B
    // except on W = {0,4,B,F} and W = {0,B}, respectively.
    for (int i=7; i<=8; ++i) {
        Map M=linear(6,5,i==7?8:15,4);
        require(set<int>(M.begin(),M.end()).size()==16);
        for (int x=0; x<16; ++x) {
            bool fixed=(x==0 || x==11 || (i==7 && (x==4 || x==15)));
            require(reps[i].p[x]==M[fixed?x:x^11]);
        }
    }
    cout << "Both exceptional forms verified.\n";
}

''',

    'src/pairs48.cpp': r'''// Independent check of the short-section lemma (Appendix A).
// Use actual four-point subsets and unordered pairs, with only one
// anchor. A column covers (d,z) exactly when it contains {z,z XOR d}.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;

using Bits = __uint128_t;
inline int first(Bits x) {
    return uint64_t(x) ? __builtin_ctzll(x) : 64+__builtin_ctzll(x>>64);
}
inline int size_of(Bits x) {
    return __builtin_popcountll(x)+__builtin_popcountll(x>>64);
}
constexpr Bits bit(int i) { return Bits(1)<<i; }
void need(bool t) {
    if (!t) throw runtime_error("Short-section cross-check failed");
}

vector<int> planes;
long long visits=0;
int cases=0;
struct Instance {
    Bits cover[105]={}, options[90]={};
    // At 0, five planes partition the other 15 vertices into triples.
    // The remaining 90 edges are exactly the pairs between triples.
    // Index columns of gain 6 before those of gain 5.
    explicit Instance(const vector<int>& star) {
        int group[16]={}, edge[16][16]={};
        for (int i=0; i<5; ++i) for (int j=1; j<16; ++j)
            if ((star[i]>>j)&1) group[j]=i+1;
        int n=0;
        for (int i=1; i<16; ++i) for (int j=i+1; j<16; ++j)
            if (group[i]!=group[j]) edge[i][j]=n++;
        need(n==90);
        int next=0;
        Bits used=0;
        for (int gain : {6,5}) {
            for (int p : planes) if (!(p&1)) {
                Bits s=0;
                for (int i=1; i<16; ++i) if ((p>>i)&1)
                    for (int j=i+1; j<16; ++j) if (((p>>j)&1) && group[i]!=group[j])
                        s |= bit(edge[i][j]);
                if (size_of(s)!=gain) continue;
                int id=next++;
                need(id<105);
                cover[id]=s;
                if (gain==6) {
                    int origin=__builtin_ctz(p), dir=0;
                    for (int j=1; j<16; ++j) if ((p>>j)&1) dir |= 1<<(j^origin);
                    need(find(star.begin(),star.end(),dir)!=star.end() && !(s&used));
                    used |= s;
                }
                while (s) {
                    options[first(s)] |= bit(id);
                    s &= s-1;
                }
            }
            if (gain==6) need(next==15 && used==bit(90)-1);
        }
        need(next==105);
        for (int i=0; i<15; ++i) for (int j=0; j<105; ++j)
            if (j!=i) need(size_of(cover[i]&cover[j])<=1);
    }

    bool solve(Bits missing, Bits available, int k) const {
        ++visits;
        if (!missing) return true;
        int n=size_of(missing);
        if (n>k*6) return false;
        int slack=6*k-n, full=0, required=0;
        for (int i=0; i<15; ++i) {
            int load=size_of(missing&cover[i]);
            if (available&bit(i)) {
                if (load==6) ++full;
            } else {
                // For this absent or already selected parallel plane,
                // all remaining edges on it need separate gain-5 planes.
                required=max(required,load);
            }
        }
        // At most full choices can gain six. Every choice that cannot
        // gain six spends at least one unit of slack.
        if (full<k-slack || required>k || required>slack) return false;
        int minimum=106;
        Bits choices=0;
        for (Bits e=missing; e; e&=e-1) {
            Bits opts=options[first(e)] & available;
            int count=size_of(opts);
            if (count<minimum) {
                minimum=count;
                choices=opts;
                if (count<=1) break;
            }
        }
        while (choices) {
            int j=first(choices);
            choices &= choices-1;
            available &= ~bit(j);
            if (solve(missing&~cover[j],available,k-1)) return true;
        }
        return false;
    }
};

void anchors(int unused, vector<int>& star) {
    if (!unused) {
        need(star.size()==5);
        Instance problem(star);
        for (int j=0; j<15; ++j) {
            need(!problem.solve(bit(90)-1,(bit(105)-1)^bit(j),18));
            ++cases;
        }
        return;
    }
    int x=__builtin_ctz(unused);
    for (int p : planes) if ((p&1) && ((p>>x)&1) && (p&unused)==p-1) {
        star.push_back(p);
        anchors(unused&~p,star);
        star.pop_back();
    }
}

int main() {
    // All four-sets summing to zero, i.e. all affine planes in F_2^4.
    for (int a=0; a<16; ++a) for (int b=a+1; b<16; ++b)
        for (int c=b+1; c<16; ++c) if ((a^b^c)>c)
            planes.push_back((1<<a)|(1<<b)|(1<<c)|(1<<(a^b^c)));
    need(planes.size()==140);
    vector<int> star;
    anchors(65534,star);
    need(cases==56*15);
    cout << "Independent pair check: " << cases << " one-anchor exclusions, "
         << visits << " nodes, zero completions." << endl;
}

''',

    'src/raw40.cpp': r'''// Independent check on the three fixed four-group lists. Enumerate
// actual seven-subsets, with no geometric target types or price table.
// Expand the 544 fixed blocks and all 420 candidate tail blocks.
// A remaining target is specified by the tails that cover it.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using Block=uint64_t;
using Support=array<int,10>;
using Degrees=array<int,780>;
using Incidence=bitset<964>;

void require(bool ok,const char* message) {
    if (!ok) throw runtime_error(message);
}

vector<Block> expand(const string& w) {
    require(w.size()==5 && w.find_first_not_of("X01234567")==string::npos,"Invalid word");
    vector<Block> out(1);
    for (int i=0;i<5;++i) {
        if (w[i]=='X') continue;
        int a=w[i]-'0';
        Block half[2]={};
        for (int x=0;x<8;++x) half[__builtin_parity(a&x)] |= Block(1)<<(8*i+x);
        auto old=out;
        out.clear();
        for (auto v:old) {
            out.push_back(v|half[0]);
            if (a) out.push_back(v|half[1]);
        }
    }
    for (auto v:out) require(__builtin_popcountll(v)==20,"Bad block size");
    return out;
}

void add(Degrees& a,const Degrees& b) {
    for (int i=0;i<780;++i) a[i]+=b[i];
}

struct Audit {
    Incidence base, point[40];
    Degrees fixed{};
    Degrees increment[10][21]={};
    set<int> single[10];
    set<Support> shared;
    int total=0, residual=0, complete=0, within=619, across=0;
    vector<pair<int,Degrees>> options[10];

    void build() {
        vector<Block> blocks;
        auto append=[&](const string& w) {
            for (auto b:expand(w)) blocks.push_back(b);
        };
        for (int a=1;a<8;++a) append(string(5,char('0'+a)));
        for (int t=0;t<40;++t) {
            string word;
            cin>>word;
            require(cin && count(word.begin(),word.end(),'X')==1 &&
                    count(word.begin(),word.end(),'0')==1,"Expected a four-group word");
            append(word);
        }
        require(blocks.size()==544,"Fixed list");
        for (int i=0;i<5;++i) for (int j=i+1;j<5;++j)
            for (int k=0;k<5;++k) if (k!=i && k!=j)
                for (int x=1;x<8;++x) {
                    string tail(5,'0');
                    tail[i]=tail[j]='X';
                    tail[k]=char('0'+x);
                    append(tail);
                }
        require(blocks.size()==964 && set<Block>(blocks.begin(),blocks.end()).size()==964,
                "Distinct block count");
        for (int b=0;b<964;++b) {
            if (b<544) base.set(b);
            Degrees& d=b<544 ? fixed : increment[(b-544)/42][(b-544)/2%21];
            for (int i=0;i<40;++i) if ((blocks[b]>>i)&1) point[i].set(b);
            int k=0;
            for (int i=0;i<40;++i) for (int j=i+1;j<40;++j)
                d[k++]+=int(point[i][b] && point[j][b]);
        }
    }

    void enumerate(int n,int start,Incidence available) {
        if (n) {
            for (int i=start;i<=40-n;++i) enumerate(n-1,i+1,available&point[i]);
            return;
        }
        ++total;
        if ((available&base).any()) return;
        ++residual;
        Support request{};
        int count=0,last=-1;
        for (int e=0;e<10;++e) {
            for (int j=0;j<21;++j) {
                int p=544+42*e+2*j;
                if (available[p] || available[p+1]) request[e]|=1<<j;
            }
            if (request[e]) { last=e; ++count; }
        }
        require(count>0,"Unattainable target");
        if (count==1) single[last].insert(request[last]);
        else shared.insert(request);
    }

    int prepare(int e) {
        int best=22;
        for (int p=0;p<(1<<21);++p) {
            int k=__builtin_popcount(p);
            if (k>best) continue;
            bool ok=true;
            for (int c:single[e]) if (!(c&p)) { ok=false; break; }
            if (!ok) continue;
            if (k<best) {
                best=k;
                options[e].clear();
            }
            Degrees inc{};
            for (int j=0;j<21;++j) if (p>>j&1) add(inc,increment[e][j]);
            options[e].push_back({p,inc});
        }
        require(best<22,"No tail solution");
        return best;
    }

    void assign(int e,Support& chosen,const Degrees& degrees) {
        if (e<10) {
            for (const auto& opt:options[e]) {
                chosen[e]=opt.first;
                Degrees d=degrees;
                add(d,opt.second);
                assign(e+1,chosen,d);
            }
            return;
        }
        for (const auto& constraint:shared) {
            bool yes=false;
            for (int k=0;k<10;++k) if (constraint[k]&chosen[k]) { yes=true; break; }
            require(yes,"Incomplete product of tail choices");
        }
        int k=0;
        for (int i=0;i<40;++i) for (int j=i+1;j<40;++j) {
            if (i/8==j/8) within=min(within,degrees[k]);
            else across=max(across,degrees[k]);
            ++k;
        }
        ++complete;
    }

    void run(int type) {
        build();
        Incidence all;
        all.set();
        enumerate(7,0,all);
        require(total==18643560,"Target count");
        require(residual==(type==10?523008:type==11?509312:527904) &&
                shared.size()==(type==10?127u:type==11?113u:128u), "Residual inventory");
        int price=0;
        vector<int> counts;
        for (int e=0;e<10;++e) {
            price+=prepare(e);
            counts.push_back(int(options[e].size()));
        }
        sort(counts.begin(),counts.end());
        require(price==37 && counts==vector<int>({1,1,1,1,1,3,3,3,type,55}),
                "Terminal choices");
        Support assigned{};
        assign(0,assigned,fixed);
        require(complete==27*55*type && within==165 && across==(type==13?152:150),
                "Completion or pair count");
        cout<<"Direct type "<<type<<", tested "<<total<<" targets, residual "<<residual
            <<", shared conditions "<<shared.size()<<", completions "<<complete
            <<", within at least "<<within<<", across at most "<<across<<endl;
    }
};

int main() try {
    for (int t:{10,11,13}) {
        Audit data;
        data.run(t);
    }
    string extra;
    require(!(cin>>extra) && cin.eof(),"Unexpected input");
    return 0;
} catch (const exception &e) {
    cerr << e.what() << '\n';
    return 1;
}

''',

    'src/sections40.cpp': r'''// Necessary conditions on the second face meeting a three-group support.
// Input is 47 representative projections in the order of optimal40.py.
// The seven diagonal words are always present and are implicit here.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using U = uint64_t;
using Word = array<int,3>;
using Code = vector<Word>;
using Counts = array<int,3>;

void require(bool ok, const char* text) {
    if (!ok) throw runtime_error(text);
}

// With a triple of normal x fixed at i, use (j,k) for the other groups.
// 'seven' consists of 7 triple choices in k, 7 in j and 49 pair pairs.
// 'six' consists of 7 pair differences in k and 7 in j. These test
// the second face with a singleton in its remaining group.
struct Types {
    U seven;
    int six;
};
Types operator|(Types a, Types b) {
    return {a.seven|b.seven, a.six|b.six};
}
Types operator-(Types a, Types b) {
    return {a.seven&~b.seven, a.six&~b.six};
}
bool empty_set(Types t) { return !t.seven && !t.six; }

constexpr Types all={(U(1)<<63)-1,16383};
int allowed_pair[8];
Types lookup[8][8];
vector<Types> singles, doubles;

void prepare() {
    int normals[8]={};
    for (int a=0; a<8; ++a) for (int x=1; x<=7; ++x) {
        if (!a || a==x) normals[a] |= 1<<(x-1);
        if (!__builtin_parity(a&x)) allowed_pair[a] |= 1<<(x-1);
    }
    for (int a=0; a<8; ++a) for (int b=0; b<8; ++b) {
        U seven=(normals[a]<<7)|normals[b];
        for (int d=1; d<=7; ++d)
            if (!__builtin_parity(a&d))
                seven |= U(allowed_pair[b])<<(14+7*(d-1));
        lookup[a][b]={seven,(allowed_pair[a]<<7)|allowed_pair[b]};
    }
    for (int a=1; a<8; ++a) {
        singles.push_back(lookup[a][0]);
        singles.push_back(lookup[0][a]);
    }
    for (size_t i=0; i<singles.size(); ++i)
        for (size_t j=0; j<i; ++j) doubles.push_back(singles[i]|singles[j]);
}

int lower(Types need) {
    if (empty_set(need)) return 0;
    for (auto v:singles) if (empty_set(need-v)) return 1;
    for (auto v:doubles) if (empty_set(need-v)) return 2;
    return 3;
}

using Needs = array<Types,8>;
Needs unmet(const Code& given, int i) {
    int j=(i+1)%3,k=(i+2)%3;
    Needs need{};
    for (int x=1; x<=7; ++x) {
        need[x]=all-lookup[x][x];
        for (auto w:given) if (!w[i] || w[i]==x)
            need[x].seven &= ~lookup[w[j]][w[k]].seven;
    }
    return need;
}

// Select c projected words full at i. Distinct pairs suffice: a repeated
// projection can be changed to any unused pair in this relaxation.
// The full fourth-coordinate tests are only used through the singleton.
using Lists = vector<Code>;
Lists choices(const Code& given, int i, int c, int budget) {
    int j=(i+1)%3,k=(i+2)%3;
    auto need=unmet(given,i);
    int through=0;
    for (auto w:given) if (!w[i]) through |= lookup[w[j]][w[k]].six;
    Lists out;
    Code picked;
    auto visit=[&](auto&& self,int start,Types used) -> void {
        if (int(picked.size())==c) {
            // Targets with a nonplanar four-set in i require a full i.
            if ((through|used.six)!=all.six) return;
            int left=budget-c;
            for (int x=1; x<=7; ++x)
                if ((left-=lower(need[x]-used))<0) return;
            out.push_back(picked);
            return;
        }
        for (int pos=start; pos<49; ++pos) {
            Word w{};
            w[j]=1+pos/7;
            w[k]=1+pos%7;
            picked.push_back(w);
            self(self,pos+1,used|lookup[w[j]][w[k]]);
            picked.pop_back();
        }
    };
    visit(visit,0,{0,0});
    return out;
}

// With two full-coordinate lists prescribed, relax every remaining
// projection to be full at the third coordinate (k). The other label
// has seven choices. Test covers of length 0 through 3, then charge 4.
bool affordable(const Code& given, const Code& chosen, int i, int k, int budget) {
    int j=(i+1)%3, l=(i+2)%3;
    auto need=unmet(given,i);
    for (int x=1; x<=7; ++x) {
        for (auto w:chosen) if (!w[i] || w[i]==x)
            need[x]=need[x]-lookup[w[j]][w[l]];
        if (empty_set(need[x])) continue;
        int cost=4;
        for (int mask=1; mask<128; ++mask) {
            int length=__builtin_popcount(mask);
            if (length>=cost) continue;
            Types t{};
            for (int a=1; a<=7; ++a) if (mask>>(a-1)&1)
                t=t|(k==j ? lookup[0][a] : lookup[a][0]);
            if (empty_set(need[x]-t)) cost=length;
        }
        budget-=cost;
        if (budget<0) return false;
    }
    return true;
}

struct Filter {
    Code given;
    int budget;
    Lists data[3][6];
    bool filled[3][6]={};
    Counts minima{};
    Lists& get(int i,int c) {
        require(c>=1 && c<=5,"Column count out of range");
        if (!filled[i][c]) {
            data[i][c]=choices(given,i,c,budget);
            filled[i][c]=true;
        }
        return data[i][c];
    }
    int first(int cap) {
        int total=0;
        for (int i=0; i<3; ++i) {
            int c=1;
            while (c<=cap && get(i,c).empty()) ++c;
            minima[i]=c;
            total+=c;
        }
        return total;
    }
    // With no three-group words and eleven words in the other face.
    // The full count on the discarded coordinate must be positive.
    void exclude11(int& passed, long long& trials) {
        int sum=first(4);
        if (sum>10) return;
        ++passed;
        for (int a=minima[0]; a<=10-minima[1]-minima[2]; ++a)
        for (int b=minima[1]; b<=10-a-minima[2]; ++b)
        for (int c=minima[2]; c<=10-a-b; ++c) {
            Counts qty={a,b,c}, order={0,1,2};
            for (int i:order) get(i,qty[i]);
            auto list=[&](int i) -> const Lists& {return data[i][qty[i]];};
            stable_sort(order.begin(),order.end(),[&](int x,int y) {
                return list(x).size()<list(y).size();
            });
            int i=order[0],j=order[1],k=order[2];
            if (list(i).empty()) continue;
            for (const auto& u:list(i)) for (const auto& v:list(j)) {
                ++trials;
                Code both=u;
                both.insert(both.end(),v.begin(),v.end());
                int left=budget-qty[i]-qty[j];
                require(!affordable(given,both,i,k,left) ||
                        !affordable(given,both,j,k,left),"Unresolved face of size eleven");
            }
        }
    }
    Filter(const Code& p,int b):given(p),budget(b) {}
};

// With class 46 fixed and any one tail, even a price of one is
// impossible for a partner of size eleven. Test the three lists of
// projections full at the three common positions. A remaining row
// with all three labels partial represents a full discarded position.
struct LastRow {
    int relevant=0;
    long long pairs=0, passed=0, triples=0;
    void exclude(Filter& t,int sum) {
        if (sum>10) return;
        require(sum==10,"Sum allows more than one unused row");
        ++relevant;
        auto& m=t.minima;
        Counts order={0,1,2};
        stable_sort(order.begin(),order.end(),[&](int i,int j){return m[i]<m[j];});
        int i=order[0],j=order[1],k=order[2];
        auto& first=t.get(i,m[i]);
        auto& second=t.get(j,m[j]);
        auto& third=t.get(k,m[k]);
        for (const auto& a:first) for (const auto& b:second) {
            ++pairs;
            Code both=a;
            both.insert(both.end(),b.begin(),b.end());
            int budget=m[k]+1;
            if (!affordable(t.given,both,i,k,budget) ||
                !affordable(t.given,both,j,k,budget)) continue;
            ++passed;
            for (const auto& c:third) {
                ++triples;
                Code all=both;
                all.insert(all.end(),c.begin(),c.end());
                // Even if the last row is enlarged separately in each
                // of the three tests it cannot supply all the misses.
                require(!affordable(t.given,all,i,k,1) || !affordable(t.given,all,j,k,1)
                        || !affordable(t.given,all,k,j,1),"Possible final row");
            }
        }
    }
    void report() const {
        cout<<"Class 46 with one tail. Initial cases "<<relevant<<", pairs "<<pairs
            <<", passed "<<passed<<", triples "<<triples
            <<", survivors 0"<<endl;
        require(relevant==13 && pairs==12472 && passed==100 && triples==22460,
                "Unexpected final-row counts");
    }
};


int main() {
    LastRow final_row;
    prepare();
    int passed=0;
    long long trials=0;
    for (int r=0; r<47; ++r) {
        Code fixed;
        for (int i=0; i<8; ++i) {
            string word;
            cin>>word;
            require(cin && word.size()==3 && word.find_first_not_of("01234567")==string::npos,
                    "Invalid projection");
            fixed.push_back({word[0]-'0',word[1]-'0',word[2]-'0'});
        }
        Filter(fixed,11).exclude11(passed,trials);
        if (r==33 || r==39 || r==46) {
            int bound12=Filter(fixed,12).first(3);
            int bound11=100;
            for (int j=0; j<3; ++j) for (int a=1; a<=7; ++a) {
                Word w{};
                w[j]=a;
                fixed.push_back(w);
                Filter shifted(fixed,11);
                int sum=shifted.first(4);
                bound11=min(bound11,sum);
                if (r==46) final_row.exclude(shifted,sum);
                if (r==46)
                    require(*min_element(shifted.minima.begin(),shifted.minima.end())>=2,
                            "One full occurrence in the common support");
                fixed.pop_back();
            }
            cout<<"Projection "<<r<<", sum of three lower bounds (12+0, 11+1): "
                <<bound12<<" "<<bound11<<endl;
            require(bound12>11 && bound11>=9 && (r!=46 || bound11>=10) && (r!=39 || bound11>=11),
                    "Unexpected special sum");
        }
    }
    cout<<"With 11+0, "<<passed<<" of 47 passed the first filter. "
        <<trials<<" pairs tested, none feasible."<<endl;
    require(passed==12,"Incorrect first pass");
    final_row.report();
}

''',

    'src/unpruned24.cpp': r'''// Second calculation for the integer part of the 24-point proof.
// Generate all local rows afresh and use an array indexed by exact cost.
// No Pareto pruning and no first screen on the total deficit.
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;

using Row = array<int,3>;
constexpr int LIMIT = 4*420, INF = 100000;

vector<Row> graph(int h) {
    switch (h) {
        case 18: return {{20,16,0},{21,40,0}};
        case 19: return {{21,20,0},{21,24,1}};
        case 20: return {{21,8,0},{22,20,0},{22,24,1}};
        case 21: case 22: return {{22,8,0}};
        default: return {{14+(h+2)/3,70,0}};
    }
}

vector<Row> local_rows() {
    vector<Row> rows;
    for (int h = 0; h <= 24; ++h) for (int k = h; k <= 24; ++k) {
        auto append = [&](int n, int x, int y) {
            // Search directly for the first integer satisfying both pair bounds.
            while (6*n < 70*h + 3*(28-h)*y || 6*n < 70*k + 3*(28-k)*x) ++n;
            int w = min(3*x-42-h, 3*y-42-k);
            if (n < 196+3*(h+k) || w < 0) throw runtime_error("local inequality failed");
            rows.push_back({h+k,n-196,w});
        };
        if (k >= 18) append((h >= 23 && k == 24) ? 362 : 350, 14+(h+2)/3, 14+(k+2)/3);
        if (k > 22) continue;
        for (auto [x,m,a] : graph(h)) for (auto [y,j,b] : graph(k)) {
            int n = 196;
            if (h >= 18) {
                if (h >= 21) n = 345;
                while (4*(350-n) > min(4*m+j-12*a, 4*j+m-12*b)) ++n;
            } else if (h >= 13 && k >= 18) {
                // A fixed triple in Y requires x = lower bound on mu(H).
                while (20*n < 5600+12*(70-j)+max(0,56-4*j)*(x-15)) ++n;
            }
            append(n,x,y);
        }
    }
    return rows;
}

int main() {
    vector<Row> rows = local_rows();
    vector<vector<int>> cur(385, vector<int>(LIMIT+1,INF));
    cur[0][0] = 0;
    for (int k = 0; k < 8; ++k) {
        vector<vector<int>> next(385, vector<int>(LIMIT+1,INF));
        for (int i = 0; i <= 48*k; ++i) for (int a = 0; a <= LIMIT; ++a) {
            if (cur[i][a] == INF) continue;
            for (auto [r,b,w] : rows) if (a+b <= LIMIT)
                next[i+r][a+b] = min(next[i+r][a+b], cur[i][a]+w);
        }
        cur.swap(next);
    }
    int tests = 0, passed = 0;
    for (int s = 0; s <= 420; ++s) {
        int a = 392+s, best = INF, U = 0, guard[385], C[20][20];
        for (int r = 384; r >= 0; --r) {
            for (int v = 0; v <= s*4; ++v) best = min(best, cur[r][v]);
            if (best < INF) U = max(U,r/2);
            guard[r] = best;
        }
        for (int i = 0; i < 20; ++i) for (int j = 0; j < 20; ++j) {
            C[i][j] = 28;
            for (int c = 0; c <= 27; ++c) for (int d = 0; c+d < 28; ++d) {
                if (a < min(c,14)*(28+i)+max(0,14-c)*(70-d)) continue;
                if (a < min(d,14)*(28+j)+max(0,14-d)*(70-c)) continue;
                C[i][j] = min(C[i][j],c+d);
            }
        }
        // Every deficit is at least s-84-U, which is >= -84 because
        // h+k <= (n-196)/3 gives U <= 2s/3.
        for (int z = 96; z >= -84; --z) for (int y = min(z,U-z); y >= -84; --y) {
            for (int x = y; x >= s-84-z-y; --x) {
                ++tests;
                auto extra = [&](int d, int partner) {
                    int w = guard[max(0,2*(d+partner))];
                    int k = max(0,(2*d+w+11)/12);
                    if (w == INF || k >= 20) throw runtime_error("guard range");
                    return k;
                };
                int i = extra(x,z), j = extra(y,z), k = extra(z,y);
                int bound = a+336-x-y-z+C[i][j]+C[i][k]+C[j][k];
                if (bound <= 812) {
                    ++passed;
                    if (s || x || y || z || bound != 812) throw runtime_error("unexpected survivor");
                }
            }
        }
    }
    if (tests != 12935670 || passed != 1) throw runtime_error("counts");
    cout << "Independent unscreened arithmetic: " << tests
         << " tuples, one survivor (0,0,0,0), size 812." << endl;
}
''',

}
