// SAT-free count of normalized icosahedron decompositions of K_16.
// Blocks at 0 have links P0, P1, P2. For each i, the block B_i is built from its
// pentagon P_i: choose the second apex q_j of every pentagon edge p_j p_{j+1},
// then the far pole z. B0, B1, B2 are chosen edge-disjoint; what is left must be
// an icosahedron (B3). No symmetry is used.
#include <cstdio>
#include <vector>
#include <array>
#include <thread>
#include <atomic>
#include <mutex>
using namespace std;
typedef array<unsigned short,16> G;            // adjacency bitmasks
static inline bool has(const G&g,int a,int b){return g[a]>>b&1;}
static inline void del(G&g,int a,int b){g[a]&=~(1<<b);g[b]&=~(1<<a);}
static bool ico(const G&g){
    int nv=0; for(int v=0;v<16;v++){int d=__builtin_popcount(g[v]); if(!d)continue; if(d!=5)return false; nv++;
        for(int u=0;u<16;u++) if(has(g,v,u)&&__builtin_popcount(g[u]&g[v])!=2)return false;}
    return nv==12;
}
// call f(rest, z) for every block with pole 0 and ring P_i inside g, avoiding mask "forb"
template<class F> void blocks(const G&g,const G&forb,int i,F f){
    int p[5],q[5]; for(int j=0;j<5;j++)p[j]=5*i+1+j;
    G a; for(int v=0;v<16;v++)a[v]=g[v]&~forb[v];
    auto rec=[&](auto&&self,int j)->void{
        if(j==5){
            if(!has(a,q[4],q[0]))return;
            int c=a[q[0]]&a[q[1]]&a[q[2]]&a[q[3]]&a[q[4]]&~1; for(int k=0;k<5;k++)c&=~(1<<p[k])&~(1<<q[k]);
            for(;c;c&=c-1){int z=__builtin_ctz(c); G h=g;
                for(int k=0;k<5;k++){int k1=(k+1)%5; del(h,0,p[k]);del(h,p[k],p[k1]);del(h,q[k],q[k1]);del(h,z,q[k]);del(h,p[k],q[k]);del(h,p[k1],q[k]);}
                f(h,z);}
            return;}
        int c=a[p[j]]&a[p[(j+1)%5]]&~1; if(j)c&=a[q[j-1]];
        for(int k=0;k<5;k++)c&=~(1<<p[k]); for(int k=0;k<j;k++)c&=~(1<<q[k]);
        for(;c;c&=c-1){q[j]=__builtin_ctz(c);self(self,j+1);}
    }; rec(rec,0);
}
int main(){
    G K; for(int v=0;v<16;v++)K[v]=0xFFFF&~(1<<v);
    G pen[3]; for(auto&x:pen)x.fill(0);
    for(int i=0;i<3;i++)for(int j=0;j<5;j++){int a=5*i+1+j,b=5*i+1+(j+1)%5;pen[i][a]|=1<<b;pen[i][b]|=1<<a;}
    auto uni=[&](int a,int b){G r;for(int v=0;v<16;v++)r[v]=pen[a][v]|pen[b][v];return r;};
    G none; none.fill(0);
    vector<pair<G,int>> first; blocks(K,uni(1,2),0,[&](const G&h,int z){first.push_back({h,z});});
    printf("B0 candidates: %zu\n",first.size());
    atomic<size_t> nx{0}; atomic<long long> byz[16]; for(auto&b:byz)b=0; atomic<long long> pairs{0};
    vector<thread> th; for(int t=0;t<12;t++)th.emplace_back([&]{ for(size_t i;(i=nx++)<first.size();){ long long np=0;
        blocks(first[i].first,pen[2],1,[&](const G&h,int){ np++; blocks(h,none,2,[&](const G&r,int){ if(ico(r))byz[first[i].second]++; }); });
        pairs+=np; } });
    for(auto&t:th)t.join();
    long long tot=0; printf("edge-disjoint (B0,B1) pairs: %lld\nsolutions by antipode z of 0 in B0:",(long long)pairs);
    for(int z=6;z<16;z++){printf(" %d:%lld",z,(long long)byz[z]);tot+=byz[z];}
    printf("\ntotal (antipode free): %lld\nwith antipode = 6: %lld\n",tot,(long long)byz[6]);
}
