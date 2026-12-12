"""Exact Gordon strategy replays. Needs g++ (C++17 with OpenMP).

Default: both primes; choose --only 23 for the small case. For 29,
both --only 29a and --only 29b are needed. Set OMP_NUM_THREADS to
control parallelism. No GPU or network is needed for verification.
"""
import argparse
import lzma
import os
import pathlib
import subprocess
import tempfile

SOURCE23 = r"""
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

using U = std::uint32_t;
using Tape = std::vector<unsigned char>;
constexpr int p = 23;
constexpr U nonzero = (1u << p)-2;

void require(bool ok) {
    if (!ok) std::abort();
}

// Search with bit masks of unused steps a and unvisited displacements b.
// Black is the existential player. The tape is a preorder traversal with
// one symbol per Black node, White children in increasing step order.
bool find(U a, U b, bool black, Tape& t) {
    auto mark = t.size();
    for (U m=a&b; m; m &= m-1) {
        int d = __builtin_ctz(m);
        U next = ((b>>d) | (b<<(p-d))) & nonzero;
        if (black) t.push_back(d);
        if (find(a^(1u<<d), next, !black, t) == black) {
            if (!black) t.resize(mark);
            return black;
        }
        if (black) t.resize(mark);
    }
    return !black;
}

// Absolute board and explicit modular addition. Does not call the search.
struct Reader {
    const Tape& tape;
    std::size_t cursor=0;
    unsigned long long terminals=0;

    bool replay(U positions, U steps, int x, bool black) {
        int lo=1, hi=p;
        if (black) {
            if (cursor==tape.size()) return false;
            lo=tape[cursor++];
            if (lo<1 || lo>=p) return false;
            hi=lo+1;
        }
        bool moved=false;
        for (int d=lo;d<hi;++d) {
            int y=(x+d)%p;
            if ((positions>>y&1u) || (steps>>d&1u)) continue;
            moved=true;
            if (!replay(positions|(1u<<y), steps|(1u<<d), y, !black))
                return false;
        }
        if (!moved && !black) ++terminals;
        return !black || moved;
    }
    bool check(int d) {
        // The first step has been fixed to 1.
        if (d<2 || d>=p-1) return false;
        return replay(3u|(1u<<(d+1)), 3u|(1u<<d), d+1, false)
            && cursor==tape.size();
    }
};

int main() {
    unsigned long long moves=0, leaves=0;
    Tape t;
    for (int d=2;d<=21;++d) {
        t.clear();
        U a=nonzero ^ 2u ^ (1u<<d);
        U b=nonzero ^ (1u<<(p-d-1)) ^ (1u<<(p-d));
        require(find(a,b,false,t));
        Reader r{t};
        require(r.check(d));
        moves+=r.cursor;
        leaves+=r.terminals;
        std::printf("1,%d: %zu replies, %llu terminals\n",d,r.cursor,r.terminals);

        // Corrupt the first stored Black move to repeat the opening step.
        require(!t.empty());
        t.front()=1;
        require(!Reader{t}.check(d));
    }
    require(moves==89254211 && leaves==41835606);
    std::printf("PASS: 20/20; total replies %llu, terminals %llu; "
                "all corruptions rejected\n", moves, leaves);
}
"""

SOURCE29 = r"""
// Additive Gordon game mod 29: independent absolute-coordinate strategy replay.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <omp.h>
using U = uint32_t;
using Count = unsigned long long;
constexpr int p=29;
constexpr U all=(1u<<p)-1, nonzero=all-1;
inline U bit(int d) { return 1u<<d; }
inline int least(U m) { return __builtin_ctz(m); }
inline void check(bool b) {
    if(!b){ std::fputs("verification failed\n",stderr); std::abort(); }
}
struct Board {
    int x=0;
    U S=1, D=1;
    bool legal(int d) const {
        return d>0 && d<p && !(D & bit(d)) && !(S & bit((x+d)%p));
    }
    Board play(int d) const {
        check(legal(d));
        int y=(x+d)%p;
        return {y,S|bit(y),D|bit(d)};
    }
};
struct Tally {
    Count visits[29]{};
    Count ends[29]{};
    void add(const Tally& t) {
        for(int r=0;r<=28;++r) {
            visits[r]+=t.visits[r];
            ends[r]+=t.ends[r];
        }
    }
};

// Bound on Black nodes from r=15 with all White replies,
// and at most one Black choice at each Black node.
using Byte = unsigned char;
constexpr int capacity=2000000;
static_assert(1+14*(1+12*(1+10*(1+8*(1+6*(1+4*(1+2))))))<capacity);

// Generate a proposed lower Black subtree by minimax on masks of unused steps
// and unvisited displacements. Only the replay is needed for soundness.
template<int r> inline bool fill(U a,U b,Byte*& pos) {
    if constexpr(r==0) return true;
    else {
        Byte* start=pos;
        for(U m=a&b; m; m&=m-1) {
            int d=least(m);
            if constexpr(r%2==1) *pos++=d;
            U w=((b>>d)|(b<<(p-d))) & nonzero;
            bool ok=fill<r-1>(a ^ (m & -m), w, pos);
            if constexpr(r%2==1) {
                if(ok)return true;
                pos=start;
            }else if(!ok){
                pos=start;
                return false;
            }
        }
        return r%2==0;
    }
}

template<int r> inline bool replay(Board g,Byte*& pos,Byte* end,Tally& c){
    ++c.visits[r];
    if constexpr(r%2==1) {
        if(pos==end) return false;
        int d=*pos++;
        if(!g.legal(d))return false;
        return replay<r-1>(g.play(d),pos,end,c);
    }else{
        bool any=false;
        for(U m=all^g.D; m; m&=m-1) {
            int d=least(m);
            if(!g.legal(d)) continue;
            any=true;
            if constexpr(r==0) return false;
            else if(!replay<r-1>(g.play(d),pos,end,c))return false;
        }
        if(!any)++c.ends[r];
        return true;
    }
}

// Given a position after Black step 12, check every White response,
// regenerating a fresh tape of Black moves for each subtree.
void bottom(Board g,Tally& c,Byte* buf) {
    ++c.visits[16];
    bool any=false;
    for(U m=all^g.D; m; m&=m-1) {
        int d=least(m);
        if(!g.legal(d)) continue;
        any=true;
        Board k=g.play(d);
        U b=0;
        for(int i=1;i<p;++i)if(!(k.S&bit((k.x+i)%p))) b|=bit(i);
        Byte *end=buf, *pos=buf;
        check(fill<15>(all^k.D,b,end));
        check(end<=buf+capacity);
        check(replay<15>(k,pos,end,c) && pos==end);
    }
    if(!any)++c.ends[16];
}

struct Job {
    Board g; // after Black's move 12
    int b; // White step 3
};

// Read the upper tree in preorder. Every Black move takes one byte.
bool expand(Board g,int r,int b,const std::vector<Byte>& tape,size_t& pos,Tally& c,
            std::vector<Job>& jobs) {
    if(r==16){jobs.push_back({g,b});return true;}
    ++c.visits[r];
    if(r%2==1){
        if(pos==tape.size())return false;
        int d=tape[pos++];
        return g.legal(d) && expand(g.play(d),r-1,b,tape,pos,c,jobs);
    }
    bool any=false;
    for(int i=1;i<p;++i)if(g.legal(i)){
        any=true;
        if(!expand(g.play(i),r-1,b,tape,pos,c,jobs))return false;
    }
    if(!any)++c.ends[r];
    return true;
}

int main(int argc,char**argv){
    check(argc==5);
    int d2=std::atoi(argv[1]), lo=std::atoi(argv[2]), hi=std::atoi(argv[3]);
    check(d2==27 && ((lo==1 && hi==14) || (lo==15 && hi==28)));
    std::FILE* fp=std::fopen(argv[4],"rb");check(fp!=nullptr);
    std::vector<Byte> tape;
    for(int ch;(ch=std::fgetc(fp))!=EOF;)tape.push_back(ch);
    check(!std::ferror(fp)&&std::fclose(fp)==0);
    Board after=Board{}.play(1).play(d2);
    for(int b=1;b<p;++b)
        check(after.legal(b)==((3<=b && b<=26) || b==28));
    std::vector<Job> jobs;
    Tally c[29];
    size_t pos=0;
    for(int b=1;b<p;++b)if(after.legal(b)) {
        Board g=after.play(b);
        size_t mark=pos;
        check(expand(g,25,b,tape,pos,c[b],jobs));
        check(pos>mark);
        // Corruption test: replace Black's ply-four step with White's opening.
        Byte saved=tape[mark];
        tape[mark]=1;
        Tally dummy;
        size_t off=mark;
        check(!expand(g,25,b,tape,off,dummy,jobs));
        tape[mark]=saved;
    }
    check(pos==tape.size() && pos==1802389 && jobs.size()==1644503);
    std::printf("top %d checked %zu symbols, %zu jobs; mutations rejected\n",d2,pos,jobs.size());
    std::fflush(stdout);
    #pragma omp parallel
    {
        Tally counts[29];
        std::vector<Byte> buf(capacity);
        #pragma omp for schedule(dynamic,32)
        for(size_t j=0;j<jobs.size();++j)
            if(lo<=jobs[j].b && jobs[j].b<=hi)
                bottom(jobs[j].g,counts[jobs[j].b],buf.data());
        #pragma omp critical
        for(int b=lo;b<=hi;++b)c[b].add(counts[b]);
    }
    Count moves=0, leaves=0;
    for(int b=lo;b<=hi;++b)if(after.legal(b)) {
        std::printf("d3=%d visits",b);
        for(int r=25;r>=0;--r){
            std::printf(" %llu",c[b].visits[r]);
            if(r%2==1)moves+=c[b].visits[r];
        }
        std::printf(" ends");
        for(int r=16;r>=0;r-=2){
            std::printf(" %llu",c[b].ends[r]);
            leaves+=c[b].ends[r];
        }
        std::puts("");
    }
    if(lo==1) check(moves==2389053982ULL && leaves==1083055736ULL);
    else check(moves==2591974098ULL && leaves==1175091153ULL);
    std::printf("PASS d2=%d [%d,%d] moves=%llu leaves=%llu\n",d2,lo,hi,moves,leaves);
}

"""


def compile_cpp(exe, source, flags=()):
    subprocess.run(
        ["g++", "-std=c++17", "-O3", *flags, "-x", "c++", "-", "-o", str(exe)],
        input=source, text=True, check=True,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", choices=["23", "29", "29a", "29b"])
    choice = parser.parse_args().only
    with tempfile.TemporaryDirectory() as tmp:
        exe = pathlib.Path(tmp) / "check"
        if choice in (None, "23"):
            compile_cpp(exe, SOURCE23)
            subprocess.run([exe], check=True)
        if choice != "23":
            os.environ.setdefault("OMP_NUM_THREADS", "2")
            upper = pathlib.Path(__file__).parent / "data" / "strategy29.xz"
            raw = pathlib.Path(tmp) / "moves"
            raw.write_bytes(lzma.decompress(upper.read_bytes()))
            compile_cpp(exe, SOURCE29, ["-fopenmp", "-march=native"])
            if choice != "29b":
                subprocess.run([exe, "27", "1", "14", raw], check=True)
            if choice != "29a":
                subprocess.run([exe, "27", "15", "28", raw], check=True)
            if choice in (None, "29"):
                print("PASS: 29, all 25 White continuations after 1,27")
