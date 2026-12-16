// First occurrences of equality in the two addition-chain bounds.
// C++20. Input: Clift's add39z.4ln, add39z.ln, or one-based add39.4ln.
// See README.md for file formats, coverage and reproduction commands.
#include <algorithm>
#include <atomic>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <string_view>
#include <thread>
#include <vector>

#if defined(_WIN32)
#define FSEEK64 _fseeki64
#else
#define FSEEK64 fseeko
#endif

using U = uint64_t;
constexpr unsigned Max = 39;
constexpr unsigned Chunk = 1u << 23;  // groups of four consecutive integers
constexpr unsigned extra[4] = {0,1,1,2};
unsigned char tokens[256][4];
unsigned numCodes;
unsigned short hits[Max-1][256];

static void fail(const char *what) {
    std::fprintf(stderr, "Error: %s\n", what);
    std::exit(1);
}

static unsigned low(unsigned w) { return std::bit_width(w-1u); }

// A bit in the low nibble marks a lower-bound hit, a bit in the
// high nibble marks an upper-bound hit. 256 denotes invalid input.
static unsigned mask(unsigned w, int d, unsigned j) {
    if (d < 0 || d + int(low(w)) >= int(w)) return 256;
    return ((d==0 ? 1u:0u) | (low(w)+d==w-1 ? 16u:0u)) << j;
}

static U table(const char *path) {
    FILE *f = std::fopen(path, "rb");
    if (!f) fail("cannot open compressed input");
    unsigned char bytes[4];
    if (std::fread(bytes,1,4,f)!=4) fail("incomplete header");
    U codes = bytes[0] + (U(bytes[1])<<8) + (U(bytes[2])<<16) + (U(bytes[3])<<24);
    if (!codes || codes>256 || std::fread(tokens,4,size_t(codes),f)!=codes)
        fail("invalid token dictionary");
    std::fclose(f);
    numCodes=unsigned(codes);
    for (unsigned p=0;p<=Max-2;++p)
        for (unsigned c=0;c<256;++c) {
            unsigned m = c<codes ? 0 : 256;
            for (unsigned j=(p==0);j<4;++j)
                m |= mask(p+extra[j],tokens[c][j],j);
            hits[p][c]=static_cast<unsigned short>(m);
        }
    return 4*(codes+1);
}

struct Result {
    U n=std::numeric_limits<U>::max(), count=0;
    void add(U first, U num=1) { n=std::min(n,first); count+=num; }
    void show() const {
        if (count) std::printf(",%llu,%llu",(unsigned long long)n,(unsigned long long)count);
        else std::printf(",,0");
    }
};

struct alignas(64) Counts {
    Result lower[Max+1], upper[Max+1];
    U observed=0;
    void one(U n, int d) {
        unsigned w=std::popcount(n);
        unsigned m=mask(w,d,0);
        if (m>=256) fail("length outside the two bounds");
        if (m & 1) lower[w].add(n);
        if (m & 16) upper[w].add(n);
    }
    void record(U k, unsigned p, unsigned m) {
        if (m>=256) fail("unknown token or length outside the two bounds");
        for (unsigned j=0;j<4;++j) {
            unsigned w=p+extra[j];
            if (m&(1u<<j)) lower[w].add(4*k+j);
            if (m&(16u<<j)) upper[w].add(4*k+j);
        }
    }
    void merge(const Counts &b) {
        observed+=b.observed;
        for (unsigned w=1;w<=Max;++w) {
            lower[w].add(b.lower[w].n,b.lower[w].count);
            upper[w].add(b.upper[w].n,b.upper[w].count);
        }
    }
};

int main(int argc, char **argv) {
    if (argc!=5) fail("usage: firsts {4ln|4ln1|ln} input-file bits threads");
    unsigned bits=std::atoi(argv[3]), jobs=std::atoi(argv[4]);
    bool oneBased=std::string_view(argv[1])=="4ln1";
    bool packed=oneBased || std::string_view(argv[1])=="4ln";
    if ((!packed && std::string_view(argv[1])!="ln") || bits<2 || bits>Max || !jobs || jobs>64)
        fail("format 4ln, 4ln1 or ln, bits 2..39, threads 1..64");
    U offset=packed ? table(argv[2]) : 0;
    U groups=U(1)<<(bits-2);
    unsigned stride=packed ? 1 : 4;
    jobs=unsigned(std::min<U>(jobs,(groups+Chunk-1)/Chunk));
    std::atomic<U> next{0}, done{0};
    std::vector<Counts> partial(jobs);
    std::vector<std::thread> pool;
    const auto start=std::chrono::steady_clock::now();
    for (auto &a:partial) pool.emplace_back([&, ptr=&a]{
        FILE *f=std::fopen(argv[2],"rb");
        if (!f) fail("cannot open input");
        std::vector<unsigned char> buf(size_t(std::min<U>(groups,Chunk))*stride);
        for (;;) {
            U begin=next.fetch_add(Chunk);
            if (begin>=groups) break;
            unsigned size=unsigned(std::min<U>(Chunk,groups-begin));
            if (FSEEK64(f,offset+stride*begin,SEEK_SET)!=0 || std::fread(buf.data(),stride,size,f)!=size)
                fail("input truncated or read failed");
            if (oneBased) {
                for (unsigned i=0;i<size;++i) {
                    unsigned c=buf[i];
                    if (c>=numCodes) fail("unknown token");
                    for (unsigned j=0;j<4;++j) {
                        U n=4*(begin+i)+1+j;
                        if (n<4*groups) ptr->one(n,tokens[c][j]);
                    }
                }
            } else if (packed) {
                for (unsigned i=0;i<size;++i) {
                    U k=begin+i;
                    unsigned p=std::popcount(k), m=hits[p][buf[i]];
                    if (m) ptr->record(k,p,m);
                }
            } else {
                for (unsigned i=0;i<size;++i) {
                    U k=begin+i;
                    unsigned p=std::popcount(k),m=0;
                    for (unsigned j=(k==0);j<4;++j) {
                        int d=buf[4*i+j]-int(std::bit_width(4*k+j)-1)-int(low(p+extra[j]));
                        m|=mask(p+extra[j],d,j);
                    }
                    if (m) ptr->record(k,p,m);
                }
            }
            ptr->observed+=4*U(size);
            U read=done.fetch_add(size)+size;
            if (read==groups || !(read%(U(1)<<33))) {
                double dt=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
                std::fprintf(stderr,"Processed %llu/%llu slots, %.1f s\n",
                             (unsigned long long)(4*read),(unsigned long long)(4*groups),dt);
            }
        }
        std::fclose(f);
    });
    for (auto &t:pool) t.join();
    Counts total;
    for (const auto &a:partial) total.merge(a);
    if (total.observed!=4*groups) fail("coverage mismatch");
    std::puts("weight,first_lower,lower_count,first_upper,upper_count");
    for (unsigned w=1;w<=bits;++w) {
        std::printf("%u",w);
        total.lower[w].show();
        total.upper[w].show();
        std::puts("");
    }
}
