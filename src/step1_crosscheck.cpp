// Step 1 (implementation B): cross-check of step1_orbits.py by other methods.
//  * B0 blocks: start from an icosahedron given by 3D coordinates, and list all
//    injections that send a pole to 0, its antipode to 6, and the upper ring onto P0.
//  * H: backtracking search for all permutations of 21 points fixing 0 and 6 and
//    preserving the graphs "pentagon edges of P0" and "pentagon edges of P1..P3".
//  * number of orbits: Burnside's lemma on edge sets (no orbits are built).
#include <cstdio>
#include <cmath>
#include <vector>
#include <array>
#include <bitset>
#include <unordered_set>
#include <algorithm>
#include <functional>
using namespace std;
typedef bitset<210> ES;
static int id[21][21];
int main() {
    int c = 0;
    for (int a = 0; a < 21; a++) for (int b = a + 1; b < 21; b++) id[a][b] = id[b][a] = c++;

    // icosahedron from coordinates: cyclic permutations of (0, +-1, +-phi)
    const double phi = (1 + sqrt(5.0)) / 2;
    vector<array<double,3>> pt;
    for (int k = 0; k < 3; k++) for (int s = -1; s <= 1; s += 2) for (int t = -1; t <= 1; t += 2) {
        array<double,3> p{}; p[(k + 1) % 3] = s; p[(k + 2) % 3] = t * phi; pt.push_back(p);
    }
    auto d2 = [&](int a, int b) { double r = 0; for (int i = 0; i < 3; i++) r += pow(pt[a][i] - pt[b][i], 2); return r; };
    bool A[12][12]; int ne = 0;
    for (int a = 0; a < 12; a++) for (int b = 0; b < 12; b++) { A[a][b] = a != b && fabs(d2(a, b) - 4) < 1e-9; ne += A[a][b]; }
    int pole = 0, anti = -1; vector<int> up, low;
    for (int b = 0; b < 12; b++) { if (d2(pole, b) > 14) anti = b; else if (A[pole][b]) up.push_back(b); else if (b != pole) low.push_back(b); }
    printf("coordinates: %d vertices, %d edges, rings %zu/%zu\n", 12, ne / 2, up.size(), low.size());

    int colour[21][21] = {};  // 1 = pentagon edge of P0, 2 = pentagon edge of P1..P3
    for (int i = 0; i < 4; i++) for (int j = 0; j < 5; j++) {
        int a = 5 * i + 1 + j, b = 5 * i + 1 + (j + 1) % 5; colour[a][b] = colour[b][a] = i ? 2 : 1;
    }
    unordered_set<ES> blocks;
    // all maps with pole->0, anti->6, upper ring -> P0 as a set (must map ring to pentagon P0)
    vector<int> pu = {1, 2, 3, 4, 5};
    do {
        int f[12]; f[pole] = 0; f[anti] = 6;
        for (int i = 0; i < 5; i++) f[up[i]] = pu[i];
        bool ok = true;
        for (int i = 0; i < 5; i++) for (int j = 0; j < i; j++) if (A[up[i]][up[j]] && colour[f[up[i]]][f[up[j]]] != 1) ok = false;
        if (!ok) continue;
        bool used[21] = {};
        function<void(int)> rec = [&](int k) {
            if (k == 5) {
                ES e;
                for (int a = 0; a < 12; a++) for (int b = a + 1; b < 12; b++) if (A[a][b]) {
                    if (colour[f[a]][f[b]] == 2) return;
                    e[id[f[a]][f[b]]] = 1;
                }
                blocks.insert(e); return;
            }
            for (int v = 7; v < 21; v++) if (!used[v]) { used[v] = true; f[low[k]] = v; rec(k + 1); used[v] = false; }
        };
        rec(0);
    } while (next_permutation(pu.begin(), pu.end()));
    printf("admissible B0 edge sets: %zu\n", blocks.size());

    vector<array<int,21>> H; array<int,21> h{}; bool used[21] = {};
    function<void(int)> rec = [&](int v) {
        if (v == 21) { H.push_back(h); return; }
        for (int w = 0; w < 21; w++) {
            if (used[w] || ((v == 0 || v == 6) && w != v)) continue;
            bool ok = true;
            for (int u = 0; u < v && ok; u++) ok = colour[u][v] == colour[h[u]][w];
            if (ok) { used[w] = true; h[v] = w; rec(v + 1); used[w] = false; }
        }
    };
    rec(0);
    printf("|H| = %zu\n", H.size());

    vector<vector<array<int,2>>> bl;
    for (auto &e : blocks) { vector<array<int,2>> l; for (int a = 0; a < 21; a++) for (int b = a + 1; b < 21; b++) if (e[id[a][b]]) l.push_back({a, b}); bl.push_back(l); }
    vector<ES> key(blocks.begin(), blocks.end());
    long long fixed = 0; bool closed = true;
    for (size_t g = 0; g < H.size(); g++) {
        bool full = g % 400 == 0;   // full image membership test on a sample of H
        for (size_t i = 0; i < bl.size(); i++) {
            if (full) { ES im; for (auto &p : bl[i]) im[id[H[g][p[0]]][H[g][p[1]]]] = 1; closed &= blocks.count(im) > 0; fixed += im == key[i]; }
            else { bool fx = true; for (auto &p : bl[i]) if (!key[i][id[H[g][p[0]]][H[g][p[1]]]]) { fx = false; break; } fixed += fx; }
        }
    }
    printf("Burnside: %lld fixed pairs / %zu = %lld orbits (remainder %lld), closed on sample: %s\n",
           fixed, H.size(), fixed / (long long)H.size(), fixed % (long long)H.size(), closed ? "yes" : "NO");
}
