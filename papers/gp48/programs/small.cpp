// Exhaustive checks on rims of small odd length n.  An arrangement is given by
// the first row 0,1,...,n-1 and the positions p[label] on the second row, p[0]=0.
//
// small pf n     : all arrangements satisfying the sign rule on every support;
//                  Tait colourings, Lemma 2.3, Lemma 3.1, the minimal supports
//                  of statements (a) and (b) of Section 4.
// small all n    : every arrangement; Lemma 3.1 as a statement on two cyclic
//                  orders.  With a third argument: Lemma 2.1 against a test of
//                  Pfaffian orientations by linear algebra over GF(2).
// small rand n trials seed : Lemma 3.1 on random arrangements.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
typedef unsigned int u32;
typedef unsigned long long u64;
static int n;
static int p[32], q[32]; // p: label -> B position, q: B position -> label
static u32 adj[32];      // agreement graph on assigned labels

static inline int par(u32 x) { return __builtin_parity(x); }
static inline int pc(u32 x) { return __builtin_popcount(x); }

static bool agree(int x, int y) { // both labels assigned, x != y
  int a = ((y - x) % n + n) % n, b = ((p[y] - p[x]) % n + n) % n;
  return (a & 1) == (b & 1);
}
static bool arrow(int x, int y) { // both forward distances from x to y odd
  int a = ((y - x) % n + n) % n, b = ((p[y] - p[x]) % n + n) % n;
  return (a & 1) && (b & 1);
}
// positions mask alternates in parity along increasing position
static bool alt_mask(u32 m) {
  int last = -1;
  while (m) {
    int i = __builtin_ctz(m);
    m &= m - 1;
    if (last >= 0 && ((i - last) & 1) == 0) return false;
    last = i;
  }
  return true;
}
static bool is_support(u32 S) { // label mask
  if (!(pc(S) & 1)) return false;
  if (!alt_mask(S)) return false;
  u32 P = 0;
  for (u32 m = S; m; m &= m - 1) P |= 1u << p[__builtin_ctz(m)];
  return alt_mask(P);
}
static int inversions(u32 S) { // between label order and B order on S
  int inv = 0;
  u32 seen = 0;
  for (u32 m = S; m; m &= m - 1) {
    int x = __builtin_ctz(m);
    inv += pc(seen >> p[x]);
    seen |= 1u << p[x];
  }
  return inv;
}
static bool sign_ok(u32 S) { // eq (1)
  int k = pc(S);
  return (inversions(S) & 1) == ((k - 1) / 2 & 1);
}
static int edges(u32 S) {
  int e = 0;
  for (u32 m = S; m; m &= m - 1) e += pc(adj[__builtin_ctz(m)] & S);
  return e / 2;
}

// ---- canonical types -------------------------------------------------
typedef vector<int> Word;
static vector<Word> images(const Word &a) {
  int m = a.size();
  vector<Word> out;
  for (int first = 0; first < m; first++)
    for (int step = 1; step >= -1; step -= 2) {
      Word b(m), inv(m);
      for (int i = 0; i < m; i++) {
        b[i] = ((step * (a[((first + step * i) % m + m) % m] - a[first])) % m + m) % m;
        inv[b[i]] = i;
      }
      out.push_back(b);
      out.push_back(inv);
    }
  return out;
}
static map<Word, int> typeOf; // 0 five, 1 9a, 2 9b, 3 13
static void init_types() {
  Word five = {0, 2, 1, 4, 3}, a = {0, 2, 4, 6, 1, 8, 5, 3, 7}, b = {0, 2, 7, 4, 8, 6, 1, 5, 3},
       c = {0, 2, 11, 4, 9, 6, 10, 8, 12, 7, 1, 5, 3};
  int k = 0;
  for (const Word *w : {&five, &a, &b, &c}) {
    for (auto &v : images(*w)) {
      auto it = typeOf.find(v);
      if (it != typeOf.end() && it->second != k) {
        printf("type clash\n");
        exit(1);
      }
      typeOf[v] = k;
    }
    k++;
  }
}
static int restriction_type(u32 S) {
  Word w;
  int base = -1;
  vector<int> pos;
  for (u32 m = S; m; m &= m - 1) pos.push_back(p[__builtin_ctz(m)]);
  vector<int> sorted = pos;
  sort(sorted.begin(), sorted.end());
  for (int x : pos) {
    int r = lower_bound(sorted.begin(), sorted.end(), x) - sorted.begin();
    if (base < 0) base = r;
    w.push_back(((r - base) % (int)pos.size() + pos.size()) % pos.size());
  }
  auto it = typeOf.find(w);
  return it == typeOf.end() ? -1 : it->second;
}

// ---- Tait colouring ---------------------------------------------------
static int rimA[32];
static bool closeB() {
  // spoke colour at label i is the colour missing from rimA[i-1], rimA[i]
  int sp[32];
  for (int i = 0; i < n; i++) sp[i] = 3 - rimA[(i + n - 1) % n] - rimA[i];
  for (int init = 0; init < 3; init++) {
    int c = init;
    bool ok = true;
    for (int j = 0; j < n && ok; j++) {
      int s = sp[q[j]];
      if (s == c) ok = false;
      else c = 3 - s - c;
    }
    if (ok && c == init) return true;
  }
  return false;
}
static bool taitA(int i) {
  if (i == n) return rimA[n - 1] != rimA[0] && closeB();
  for (int c = 0; c < 3; c++)
    if (i == 0 ? c == 0 : c != rimA[i - 1]) {
      rimA[i] = c;
      if (taitA(i + 1)) return true;
    }
  return false;
}
static bool tait() { return taitA(0); }

// ---- statistics ----------------------------------------------------------
static u64 nPf = 0, nTait = 0, nTri = 0, nNoLinkNoSquare = 0, nSquares = 0, nCommon = 0;
static u64 minTriType[5], minArrowType[5];
static u64 violations = 0;
static void violation(const char *what) {
  violations++;
  printf("VIOLATION %s: B positions", what);
  for (int i = 0; i < n; i++) printf(" %d", p[i]);
  printf("\n");
}

static bool common_link() {
  for (int i = 0; i < n; i++) {
    int j = (i + 1) % n, d = ((p[i] - p[j]) % n + n) % n;
    if (d == 1 || d == n - 1) return true;
  }
  return false;
}
static bool blink(int x, int y) {
  int d = ((p[x] - p[y]) % n + n) % n;
  return d == 1 || d == n - 1;
}
// alternating squares w,x,y,z: A-links wx, yz ; B-links xy, zw.
// Returns number found; with checkPairing verifies Lemma 2.3.
static int squares(bool checkPairing) {
  int cnt = 0;
  for (int w = 0; w < n; w++)
    for (int dx = -1; dx <= 1; dx += 2) {
      int x = ((w + dx) % n + n) % n;
      for (int y = 0; y < n; y++) {
        if (y == w || y == x || !blink(x, y)) continue;
        for (int dz = -1; dz <= 1; dz += 2) {
          int z = ((y + dz) % n + n) % n;
          if (z == w || z == x || z == y || !blink(z, w)) continue;
          cnt++;
          if (checkPairing) {
            // delete A-links wx, yz: remaining A paths pair {x,?}: walking from x away from w
            // A pairing is {x~y, z~w} or {x~z, y~w}; B: delete xy, zw: {y~z,w~x} or {y~w, z~x}
            // A: going from x in direction dx (away from w) we reach y or z first.
            int t = x;
            do t = ((t + dx) % n + n) % n; while (t != y && t != z);
            bool A_xz = (t == z); // pairing {xz, yw}
            // B: from y, away from x
            int py = p[y], dir = (((p[y] - p[x]) % n + n) % n == 1) ? 1 : -1;
            int s = py;
            int lab;
            do {
              s = ((s + dir) % n + n) % n;
              lab = q[s];
            } while (lab != z && lab != w);
            bool B_yw = (lab == w); // pairing {yw, zx}
            // Hamilton circuit unless both pairings are {xz, yw}
            if (A_xz && B_yw) violation("alternating square with equal pairings in a sign-rule display");
          }
        }
      }
    }
  return cnt;
}
static bool has_triangle(u32 S, bool *directed = nullptr) {
  bool found = false;
  for (u32 m = S; m; m &= m - 1) {
    int a = __builtin_ctz(m);
    u32 T = adj[a] & m & S;
    for (u32 v = T; v; v &= v - 1) {
      int b = __builtin_ctz(v);
      u32 W = adj[b] & v & T;
      for (u32 u = W; u; u &= u - 1) {
        int c = __builtin_ctz(u);
        found = true;
        if (directed) {
          // orientations
          bool ab = arrow(a, b), bc = arrow(b, c), ca = arrow(c, a);
          if ((ab && bc && ca) || (!ab && !bc && !ca)) *directed = true;
        } else
          return true;
      }
    }
  }
  return found;
}

static vector<u32> altA;
static void init_alt() {
  u32 all = (1u << n) - 1;
  for (u32 S = 1; S <= all; S++)
    if ((pc(S) & 1) && alt_mask(S)) altA.push_back(S);
}
static bool b_alt(u32 S) {
  u32 P = 0;
  for (u32 m = S; m; m &= m - 1) P |= 1u << p[__builtin_ctz(m)];
  return alt_mask(P);
}
static void analyse() {
  nPf++;
  for (int i = 0; i < n; i++) q[p[i]] = i;
  u32 all = (1u << n) - 1;
  bool t = tait();
  if (t) nTait++;
  else violation("no Tait colouring");
  bool cl = common_link();
  int sq = squares(true);
  if (cl) nCommon++;
  if (sq) nSquares++;
  bool directed = false;
  bool tri = has_triangle(all, &directed);
  if (directed) violation("directed triangle");
  if (tri) nTri++;
  if (!cl && !sq) {
    nNoLinkNoSquare++;
    if (!tri) violation("no common link, no square, no triangle");
  }
  // supports
  vector<u32> sup;
  for (u32 S : altA)
    if (b_alt(S)) {
      if (!sign_ok(S)) violation("sign rule (enumeration bug)");
      if ((edges(S) & 1)) violation("edge parity differs from sign rule");
      sup.push_back(S);
    }
  // minimal supports containing a triangle
  vector<u32> tsup;
  for (u32 S : sup)
    if (pc(S) >= 3 && has_triangle(S)) tsup.push_back(S);
  for (u32 S : tsup) {
    bool minimal = true;
    for (u32 T : tsup)
      if (T != S && (T & ~S) == 0) {
        minimal = false;
        break;
      }
    if (!minimal) continue;
    int ty = restriction_type(S);
    if (ty < 1) {
      violation("minimal triangle support of unlisted type");
      minTriType[4]++;
    } else
      minTriType[ty]++;
    // (b): an arrow inside S not contained in any five-label support inside S
    bool uncovered = false;
    for (u32 m = S; m && !uncovered; m &= m - 1) {
      int x = __builtin_ctz(m);
      for (u32 v = S & ~(1u << x); v && !uncovered; v &= v - 1) {
        int y = __builtin_ctz(v);
        if (!arrow(x, y)) continue;
        bool cov = false;
        for (u32 T : sup)
          if (pc(T) == 5 && (T & ~S) == 0 && (T >> x & 1) && (T >> y & 1)) {
            cov = true;
            break;
          }
        if (!cov) uncovered = true;
      }
    }
    if (!uncovered) violation("minimal triangle support with every arrow covered");
  }
  // minimal supports for each arrow
  for (int x = 0; x < n; x++)
    for (int y = 0; y < n; y++)
      if (x != y && arrow(x, y)) {
        u32 need = (1u << x) | (1u << y);
        vector<u32> c;
        for (u32 S : sup)
          if ((S & need) == need) c.push_back(S);
        for (u32 S : c) {
          bool minimal = true;
          for (u32 T : c)
            if (T != S && (T & ~S) == 0) {
              minimal = false;
              break;
            }
          if (!minimal) continue;
          int ty = restriction_type(S);
          if (ty < 0) {
            violation("minimal arrow support of unlisted type");
            minArrowType[4]++;
          } else
            minArrowType[ty]++;
        }
      }
}

// ---- enumeration of sign-rule displays ---------------------------------
static bool used[32];
// all supports inside labels 0..k that contain k satisfy the sign rule?
static bool rec_sup(int k, int last, u32 S, int wantpar) {
  // S contains k and descending labels; next label must have parity wantpar and be < last
  for (int s = last - 1; s >= 0; s--) {
    if ((s & 1) != wantpar) continue;
    u32 T = S | (1u << s);
    if (pc(T) & 1) {
      u32 P = 0;
      for (u32 m = T; m; m &= m - 1) P |= 1u << p[__builtin_ctz(m)];
      if (alt_mask(P) && (edges(T) & 1)) return false;
    }
    if (!rec_sup(k, s, T, wantpar ^ 1)) return false;
  }
  return true;
}
static void place(int k) {
  if (k == n) {
    analyse();
    return;
  }
  for (int pos = 1; pos < n; pos++)
    if (!used[pos]) {
      p[k] = pos;
      adj[k] = 0;
      for (int j = 0; j < k; j++)
        if (agree(j, k)) adj[k] |= 1u << j;
      for (int j = 0; j < k; j++) {
        adj[j] &= ~(1u << k);
        if (adj[k] >> j & 1) adj[j] |= 1u << k;
      }
      if (rec_sup(k, k, 1u << k, (k & 1) ^ 1)) {
        used[pos] = true;
        place(k + 1);
        used[pos] = false;
      }
      for (int j = 0; j < k; j++) adj[j] &= ~(1u << k);
    }
}

// ---- mode "all": every permutation ------------------------------------
// direct Pfaffian test: signs of perfect matchings under the reference
// orientation (rims forwards, spokes from A to B) in the vertex order
// A_0..A_{n-1}, B_0..B_{n-1} (B by position); solvable linear system over GF(2)
static int match_sign_bit(u32 S, u64 *edgemask) {
  // vertices: A label i -> i ; B position j -> n + j
  // edges: A rim edge i (from i to i+1) -> bit i ; B rim edge j -> bit n+j ; spoke label i -> bit 2n+i
  vector<int> seq;
  u64 em = 0;
  for (u32 m = S; m; m &= m - 1) {
    int x = __builtin_ctz(m);
    seq.push_back(x);
    seq.push_back(n + p[x]);
    em |= 1ull << (2 * n + x);
  }
  // rim A: pair consecutively after each selected label
  for (int rim = 0; rim < 2; rim++) {
    u32 M = 0;
    if (rim == 0) M = S;
    else
      for (u32 m = S; m; m &= m - 1) M |= 1u << p[__builtin_ctz(m)];
    for (int i = 0; i < n; i++)
      if (M >> i & 1) {
        int j = (i + 1) % n;
        while (!(M >> j & 1)) {
          int k2 = (j + 1) % n;
          seq.push_back(rim * n + j);
          seq.push_back(rim * n + k2);
          em |= 1ull << (rim * n + j);
          j = (k2 + 1) % n;
        }
      }
  }
  int inv = 0;
  for (size_t i = 0; i < seq.size(); i++)
    for (size_t j = 0; j < i; j++) inv += seq[j] > seq[i];
  *edgemask = em;
  return inv & 1;
}
static bool pfaffian_linear() {
  // unknowns: 3n edge bits and one constant; rows [edges | 1 | sign]
  vector<u64> rows;
  u32 all = (1u << n) - 1;
  for (u32 S = 1; S <= all; S++)
    if (is_support(S)) {
      u64 em;
      int s = match_sign_bit(S, &em);
      rows.push_back(em | (1ull << (3 * n)) | ((u64)s << (3 * n + 1)));
    }
  int r = 0;
  for (int c = 0; c <= 3 * n; c++) {
    int piv = -1;
    for (size_t i = r; i < rows.size(); i++)
      if (rows[i] >> c & 1) {
        piv = i;
        break;
      }
    if (piv < 0) continue;
    swap(rows[r], rows[piv]);
    for (size_t i = 0; i < rows.size(); i++)
      if ((int)i != r && (rows[i] >> c & 1)) rows[i] ^= rows[r];
    r++;
  }
  for (auto x : rows)
    if (x == (1ull << (3 * n + 1))) return false;
  return true;
}
static bool sign_rule_all() {
  u32 all = (1u << n) - 1;
  for (u32 S = 1; S <= all; S++)
    if (is_support(S) && !sign_ok(S)) return false;
  return true;
}
static void mode_all(bool linear) {
  vector<int> perm(n - 1);
  for (int i = 0; i < n - 1; i++) perm[i] = i + 1;
  u64 total = 0, noLS = 0, pfLin = 0, pfRule = 0;
  do {
    p[0] = 0;
    for (int i = 1; i < n; i++) p[i] = perm[i - 1];
    for (int i = 0; i < n; i++) q[p[i]] = i;
    for (int i = 0; i < n; i++) {
      adj[i] = 0;
      for (int j = 0; j < n; j++)
        if (i != j && agree(i, j)) adj[i] |= 1u << j;
    }
    total++;
    if (!common_link() && !squares(false)) {
      noLS++;
      if (!has_triangle((1u << n) - 1)) violation("pure lemma: no link, no square, no triangle");
    }
    if (linear) {
      bool lin = pfaffian_linear();
      bool r1 = sign_rule_all();
      // reverse the second rim: p -> -p mod n
      int save[32];
      memcpy(save, p, sizeof(save));
      for (int i = 0; i < n; i++) p[i] = (n - save[i]) % n;
      bool r2 = sign_rule_all();
      memcpy(p, save, sizeof(save));
      if (lin) pfLin++;
      if (r1) pfRule++;
      if (lin != (r1 || r2)) violation("sign lemma disagrees with the direct Pfaffian test");
    }
  } while (next_permutation(perm.begin(), perm.end()));
  printf("n=%d permutations %llu, without common link and square %llu", n, total, noLS);
  if (linear) printf(", Pfaffian (direct) %llu, sign rule in the given directions %llu", pfLin, pfRule);
  printf(", violations %llu\n", violations);
}

int main(int argc, char **argv) {
  if (argc < 3) return 1;
  string mode = argv[1];
  n = atoi(argv[2]);
  init_types();
  if (mode == "rand") {
    // pure triangle lemma on random pairs of cyclic orders
    int trials = atoi(argv[3]);
    srand(atoi(argv[4]));
    vector<int> perm(n - 1);
    for (int i = 0; i < n - 1; i++) perm[i] = i + 1;
    u64 hit = 0;
    for (int t = 0; t < trials; t++) {
      for (int i = n - 2; i > 0; i--) swap(perm[i], perm[rand() % (i + 1)]);
      p[0] = 0;
      for (int i = 1; i < n; i++) p[i] = perm[i - 1];
      for (int i = 0; i < n; i++) q[p[i]] = i;
      if (common_link() || squares(false)) continue;
      for (int i = 0; i < n; i++) {
        adj[i] = 0;
        for (int j = 0; j < n; j++)
          if (i != j && agree(i, j)) adj[i] |= 1u << j;
      }
      hit++;
      if (!has_triangle((1u << n) - 1)) violation("pure lemma: no link, no square, no triangle");
    }
    printf("n=%d random orders %d, without common link and square %llu, violations %llu\n", n, trials, hit, violations);
    return violations ? 2 : 0;
  }
  if (mode == "pf") {
    init_alt();
    p[0] = 0;
    used[0] = true;
    adj[0] = 0;
    place(1);
    printf("n=%d sign-rule displays %llu, Tait colourable %llu, with triangle %llu, "
           "without common link and square %llu, with common link %llu, with square %llu\n",
           n, nPf, nTait, nTri, nNoLinkNoSquare, nCommon, nSquares);
    printf("  minimal triangle supports by type (9a,9b,13,other): %llu %llu %llu %llu\n", minTriType[1],
           minTriType[2], minTriType[3], minTriType[4]);
    printf("  minimal arrow supports by type (5,9a,9b,13,other): %llu %llu %llu %llu %llu\n", minArrowType[0],
           minArrowType[1], minArrowType[2], minArrowType[3], minArrowType[4]);
    printf("  violations %llu\n", violations);
  } else if (mode == "all") {
    mode_all(argc > 3);
  }
  return violations ? 2 : 0;
}
