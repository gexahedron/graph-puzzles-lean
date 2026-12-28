// Independent check of the finite interval lemma, written from its statement.
// Positions are 1..n, n=2m+1.  mu[i] = partner of i, mu[i]=i for the hole.
//   c++ -O3 -std=c++17 interval_lemma.cpp -o interval_lemma
//   ./interval_lemma BRUTE MAX     (defaults 8 11)
// For m<=BRUTE the passing matchings are also found by testing every matching
// with one hole; for 3<=m<=MAX they are generated from the m! block orders.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <utility>
#include <vector>
using std::vector;
typedef vector<int> Mu;

// Definition of the path test: for every odd mark x, walk from x using
// alternately an edge of mu and an edge of T_x, record all distances.
bool passes(const Mu& mu, int n) {
    int dist[40];
    for (int x = 1; x <= n; x += 2) {
        std::fill(dist, dist + n + 2, -1);
        int v = x, d = 0, visited = 1;
        dist[x] = 0;
        while (mu[v] != v) {
            v = mu[v]; dist[v] = ++d; ++visited;
            // T_x: left of x the pairs are (1,2),(3,4),..;
            // right of x they are (x+1,x+2),(x+3,x+4),..
            if (v < x) v = (v % 2 == 1) ? v + 1 : v - 1;
            else       v = (v % 2 == 0) ? v + 1 : v - 1;
            if (dist[v] >= 0) return false;
            dist[v] = ++d; ++visited;
        }
        if (visited != n) return false;
        if (x > 1 && dist[x - 1] % 2) return false;
        if (x < n && dist[x + 1] % 2) return false;
    }
    return true;
}

// Matching from the order in which the path for mark 1 meets the blocks
// {2j,2j+1}: carry out the moves of the mark 1->3->...; a slot remembers the
// block and the parity of reversals it has undergone since the start.
void from_order(const vector<int>& ord, int m, Mu& mu) {
    std::pair<int, bool> slot[16];
    bool up[16];                        // initially traversed 2j -> 2j+1 ?
    for (int k = 0; k < m; ++k) slot[k] = {ord[k], false};
    for (int j = 1; j <= m; ++j) {
        int k = 0;
        while (slot[k].first != j) ++k;
        up[j] = slot[k].second;         // now it has to run 2j+1 -> 2j
        std::reverse(slot, slot + k);
        for (int i = 0; i < k; ++i) slot[i].second = !slot[i].second;
    }
    int last = 1;
    for (int k = 0; k < m; ++k) {
        int j = ord[k], in = up[j] ? 2 * j : 2 * j + 1;
        mu[last] = in; mu[in] = last;
        last = 4 * j + 1 - in;
    }
    mu[last] = last;
}

// Shore graph: rim path 1..n and the matching edges other than the link.
struct Shore {
    int n;
    vector<std::pair<int, int>> edges;  // includes 5 half-edges (v,0)
    vector<int> at[40];
    int port[5];
    Shore(const Mu& mu, int n_, int l, int s, int hole) : n(n_) {
        for (int i = 1; i < n; ++i) add(i, i + 1);
        for (int i = 1; i <= n; ++i)
            if (mu[i] > i && i != l) add(i, mu[i]);
        int p[5] = {1, l, s, hole, n};
        std::sort(p, p + 5);
        for (int k = 0; k < 5; ++k) { port[k] = (int)edges.size(); add(p[k], 0); }
        for (int v = 1; v <= n; ++v) if (at[v].size() != 3) { puts("not cubic"); exit(3); }
    }
    void add(int a, int b) {
        at[a].push_back((int)edges.size());
        if (b) at[b].push_back((int)edges.size());
        edges.push_back({a, b});
    }
    int other(int e, int v) const { return edges[e].first == v ? edges[e].second : edges[e].first; }
    // girth by breadth-first search from every vertex
    int girth() const {
        int best = 1000;
        for (int r = 1; r <= n; ++r) {
            int d[40], par[40], q[40], a = 0, b = 0;
            std::fill(d, d + n + 1, -1);
            d[r] = 0; par[r] = -1; q[b++] = r;
            while (a < b) {
                int v = q[a++];
                for (int e : at[v]) {
                    int w = other(e, v);
                    if (!w || e == par[v]) continue;
                    if (d[w] < 0) { d[w] = d[v] + 1; par[w] = e; q[b++] = w; }
                    else best = std::min(best, d[v] + d[w] + 1);
                }
            }
        }
        return best;
    }
    // all 3-edge-colourings by backtracking over the edge list
    std::set<std::pair<int, int>> states;
    vector<int> col;
    void colour(size_t e) {
        if (e == edges.size()) {
            int cnt[4] = {0, 0, 0, 0};
            for (int k = 0; k < 5; ++k) ++cnt[col[port[k]]];
            int maj = 0;
            for (int c = 1; c <= 3; ++c) if (cnt[c] == 3) maj = c;
            if (!maj || cnt[1] * cnt[2] * cnt[3] != 3) { puts("parity"); exit(3); }
            vector<int> mi;
            for (int k = 0; k < 5; ++k) if (col[port[k]] != maj) mi.push_back(k);
            states.insert({mi[0], mi[1]});
            return;
        }
        for (int c = 1; c <= (e == 0 ? 1 : 3); ++c) {
            bool ok = true;
            for (int v : {edges[e].first, edges[e].second}) if (v)
                for (int f : at[v]) if (col[f] == c) ok = false;
            if (ok) { col[e] = c; colour(e + 1); col[e] = 0; }
        }
    }
    // Is there a circuit among the pairs that are not states?
    bool missing_circuit() {
        col.assign(edges.size(), 0);
        colour(0);
        bool adj[5][5];
        for (int i = 0; i < 5; ++i) for (int j = 0; j < 5; ++j)
            adj[i][j] = i != j && !states.count({std::min(i, j), std::max(i, j)});
        for (int round = 0; round < 5; ++round)      // strip vertices of degree <=1
            for (int i = 0; i < 5; ++i) {
                int d = 0;
                for (int j = 0; j < 5; ++j) d += adj[i][j];
                if (d <= 1) for (int j = 0; j < 5; ++j) adj[i][j] = adj[j][i] = false;
            }
        for (int i = 0; i < 5; ++i) for (int j = 0; j < 5; ++j) if (adj[i][j]) return true;
        return false;
    }
};

// Enlarged test: positions 1..n+2, old position i becomes i+1.
bool enlarged(const Mu& mu, int n, int l, int s, int hole) {
    Mu nu(n + 3, 0);
    for (int i = 1; i <= n; ++i) nu[i + 1] = mu[i] + 1;
    vector<int> z = {1, l + 1, s + 1, hole + 1, n + 2};
    std::sort(z.begin(), z.end());
    // every permutation z0|z1z2|z3z4 (each completion occurs 8 times)
    do {
        if (z[1] > z[2] || z[3] > z[4] || z[1] > z[3]) continue;
        nu[z[0]] = z[0];
        nu[z[1]] = z[2]; nu[z[2]] = z[1];
        nu[z[3]] = z[4]; nu[z[4]] = z[3];
        if (passes(nu, n + 2)) return true;
    } while (std::next_permutation(z.begin(), z.end()));
    return false;
}

struct Count { long long passing = 0, girth = 0, enl = 0, surv = 0; };

bool quick_reject(const Mu& mu, int n, int l) {  // only a cheap necessary test
    int s = mu[l];
    for (int i = 1; i <= n; ++i)
        if (i != l && i != s && mu[i] > i && mu[i] - i < 5) return true;
    return false;
}

void examine(const Mu& mu, int n, Count& c) {
    ++c.passing;
    int hole = 1;
    while (mu[hole] != hole) ++hole;
    if (hole % 2) { puts("odd hole"); exit(3); }
    for (int l = 2; l < n; ++l) {
        int s = mu[l];
        if (s <= l || s == n) continue;
        if (quick_reject(mu, n, l)) continue;
        Shore H(mu, n, l, s, hole);
        if (H.girth() < 6) continue;
        ++c.girth;
        if (!enlarged(mu, n, l, s, hole)) continue;
        ++c.enl;
        if (H.missing_circuit()) ++c.surv;
    }
}

void brute(Mu& mu, int n, int i, bool holed, Count& c) {
    while (i <= n && mu[i]) ++i;
    if (i > n) { if (passes(mu, n)) examine(mu, n, c); return; }
    if (!holed) { mu[i] = i; brute(mu, n, i + 1, true, c); mu[i] = 0; }
    for (int j = i + 1; j <= n; ++j) if (!mu[j]) {
        mu[i] = j; mu[j] = i;
        brute(mu, n, i + 1, holed, c);
        mu[i] = mu[j] = 0;
    }
}

int main(int argc, char** argv) {
    int bmax = argc > 1 ? atoi(argv[1]) : 8, mmax = argc > 2 ? atoi(argv[2]) : 11;
    puts("method order passing girth6 enlarged survivors");
    for (int m = 1; m <= bmax; ++m) {
        int n = 2 * m + 1; Mu mu(n + 1, 0); Count c;
        brute(mu, n, 1, false, c);
        printf("all-matchings %d %lld %lld %lld %lld\n", n, c.passing, c.girth, c.enl, c.surv);
        fflush(stdout);
    }
    for (int m = 3; m <= mmax; ++m) {
        int n = 2 * m + 1; Mu mu(n + 1, 0); Count c;
        vector<int> ord(m);
        for (int k = 0; k < m; ++k) ord[k] = k + 1;
        long long idx = 0;
        do {
            from_order(ord, m, mu);
            if ((m <= 9 || idx++ % 64 == 0) && !passes(mu, n)) { puts("order fails"); return 3; }
            examine(mu, n, c);
        } while (std::next_permutation(ord.begin(), ord.end()));
        printf("block-orders %d %lld %lld %lld %lld\n", n, c.passing, c.girth, c.enl, c.surv);
        fflush(stdout);
    }
}
