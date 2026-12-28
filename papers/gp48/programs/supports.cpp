// Symbolic enumeration of minimal supports containing an arrow or a triangle.
// The same recursion handles both cases. In the triangle run we assume
// every arrow lies in a five-point support and require no proper support
// to contain any triangle. Both searches must exhaust the frontier.
#include "core.hpp"

namespace {
bool triangle_run;
constexpr int N = 28, M = 128;
using mask = uint32_t;
using byte = uint8_t;
using count = unsigned long long;
mask bit(int i) {
  return mask(1) << i;
}
int low(mask b) {
  return __builtin_ctz(b);
}
int parity(mask b) {
  return __builtin_parity(b);
}
int pop(mask b) {
  return __builtin_popcount(b);
}

// Each row is a cyclic successor function, with a symbolic interval on each arc.
// Widths 0 and 1 are exact, 2 and 3 mean >= that many, with the indicated parity.
struct Gap {
  byte width, group;
};
struct Row {
  Gap gap[N];
  byte next[N];
  void insert(int x, int pre, int u, int v, int group) {
    next[x] = next[pre];
    next[pre] = byte(x);
    gap[pre] = {byte(u), byte(group)};
    gap[x] = {byte(v), byte(group)};
  }
};
struct State {
  int n;
  Row w[2];
};

struct Shape { // A rooted common five-set, slot 0 the tail and slot 1 the head
  int pos[2][5];
  int dir[5][5];
  int rankClass[5]; // two parity bits from slot 0
};
Shape pattern[4];
void make_patterns() {
  int n = 0;
  // Enumerate the B order of the five A positions, starting with position zero.
  std::array<int, 5> b = {0, 1, 2, 3, 4};
  do {
    int pos[5], inv = 0;
    for (int i = 0; i < 5; i++) {
      pos[b[i]] = i;
      for (int j = 0; j < i; j++)
        inv += (b[j] > b[i]);
    }
    if (inv % 2)
      continue;
    int d[5][5] = {};
    for (int i = 0; i < 5; i++)
      for (int j = 0; j < 5; j++)
        d[i][j] = ((j + 5 - i) % 5 % 2) && ((pos[j] + 5 - pos[i]) % 5 % 2);
    bool cyclic = false, transitive = false;
    for (int i = 0; i < 5; i++)
      for (int j = 0; j < 5; j++)
        if (d[i][j])
          for (int k = 0; k < 5; k++)
            if (d[j][k]) {
              cyclic |= d[k][i];
              transitive |= d[i][k];
            }
    if (cyclic)
      continue;
    insist(!transitive, "transitive Pfaffian five-set");
    for (int h = 1; h < 5; h++)
      if (d[0][h]) {
        insist(n < 4, "unexpected fifth pattern");
        const int expected[][6] = {
            {0, 2, 4, 3, 1, 3}, {0, 3, 2, 4, 1, 3}, {0, 4, 1, 3, 2, 3}, {0, 4, 2, 1, 3, 1}};
        insist(std::equal(b.begin(), b.end(), expected[n]) && h == expected[n][5],
               "five-point pattern");
        Shape &p = pattern[n++];
        int z[5] = {0, h}, c = 2;
        for (int i = 1; i < 5; i++)
          if (i != h)
            z[c++] = i;
        for (int i = 0; i < 5; i++) {
          p.pos[0][i] = z[i];
          p.pos[1][i] = pos[z[i]];
          p.rankClass[i] = (z[i] & 1) + 2 * (pos[z[i]] & 1);
          for (int j = 0; j < 5; j++)
            p.dir[i][j] = d[z[i]][z[j]] - d[z[j]][z[i]];
        }
        std::printf("P5 A=01234 B=%d%d%d%d%d h=%d\n", b[0], b[1], b[2], b[3], b[4], h);
      }
  } while (std::next_permutation(b.begin() + 1, b.end()));
  insist(n == 4, "missing pattern");
}

// A slot is a placed point or a parity class in an open gap. Its comparison
// key is even for a placed point and odd for an open gap.
struct Slot {
  mask out;       // placed labels at odd forward distance
  int q, c;       // comparison key, position parity in the full rim from label 0
  int pre, delta; // placed predecessor and parity of own distance from it
  bool fixed;     // no distinct point can have this key
};
struct Point {
  int slot[2];  // two slot numbers
  mask out, in; // directed agreement with placed labels
  bool active;
};
struct Group {
  mask pre[2];
};
struct Totals {
  count visited, shape, missing, arrows, open, closed, unfinished, forced, bridge;
};
Totals stat[N + 1];
int (*tick)();
count nodes = 0;

// Rows in the support test are cut just before a hypothetical point y.
// Apos and Bpos give the placed labels in cyclic order from y. Only labels
// at odd forward distance from y may occur first in a common support.
struct SupportTest {
  int n;
  bool proper;
  int Apos[N], Bpos[N];
  mask Aodd, Bodd, all;
  mask neigh[N + 1];
  bool is_B_alternating(mask S) const {
    bool odd = true;
    for (int j = 0; j < n; j++)
      if (S & bit(Bpos[j])) {
        if (bool(Bodd & bit(Bpos[j])) != odd)
          return false;
        odd = !odd;
      }
    return true;
  }
  bool has_triangle(mask S) const {
    // All agreement triangles are forbidden in proper restrictions.
    S |= bit(n);
    for (mask w = S; w; w &= w - 1) {
      int a = low(w);
      mask T = neigh[a] & w;
      for (mask v = T; v; v &= v - 1)
        if (neigh[low(v)] & T)
          return true;
    }
    return false;
  }
  bool scan(int start, mask S, bool odd, bool edges) const {
    for (int j = start; j < n; j++) {
      int i = Apos[j];
      if (bool(Aodd & bit(i)) != odd)
        continue;
      mask T = S | bit(i);
      bool e = edges ^ parity(neigh[i] & (S | bit(n)));
      if (!odd && is_B_alternating(T)) {
        if (e || (triangle_run && (proper || T != all) && has_triangle(T)))
          return false;
      }
      if (!scan(j + 1, T, !odd, e))
        return false;
    }
    return true;
  }
};

struct Arena {
  const State &s;
  int n;
  mask all;
  Group g[N];
  int ngap[2]; // slot counts, including n placed points
  Slot slot[2][3 * N];
  int rowlabel[2][N]; // by cyclic rank from zero
  int k;
  Point X[M];
  int minleft;
  bool shape() {
    int sums[2][N] = {}, flex[2][N] = {};
    for (int t = 0; t < 2; t++) {
      int a = 0, c = 0;
      for (int j = 0; j < n; j++) {
        rowlabel[t][j] = a;
        slot[t][a] = {0, 2 * j, c, a, 0, true};
        Gap h = s.w[t].gap[a];
        if (h.width) {
          g[h.group].pre[t] |= bit(a);
          sums[t][h.group] += h.width;
          flex[t][h.group] |= h.width >= 2;
        }
        c ^= 1 ^ (h.width & 1);
        a = s.w[t].next[a];
      }
      insist(a == 0 && c == 1, "rim consistency");
      ngap[t] = n;
      for (int i = 0; i < n; i++) {
        int w = s.w[t].gap[i].width;
        for (int d = 1; d >= 0 && w > 0; d--) {
          if (w == 1 && d == 0)
            continue;
          slot[t][ngap[t]++] = {0, slot[t][i].q + 1, slot[t][i].c ^ d, i, d, w == 1};
        }
      }
      for (int u = 0; u < ngap[t]; u++)
        for (int i = 0; i < n; i++) {
          auto &a1 = slot[t][u];
          auto &a2 = slot[t][i];
          if ((a1.c ^ a2.c) ^ (a2.q < a1.q))
            a1.out |= bit(i);
        }
    }
    minleft = 0;
    for (int j = 0; j < n; j++) {
      int a = sums[0][j], b = sums[1][j];
      if ((!a) != (!b) || ((a ^ b) & 1) || (a < b && !flex[0][j]) || (b < a && !flex[1][j]))
        return false;
      if (a > 0) {
        minleft += std::max(a, b);
        int paths = pop(g[j].pre[0]) + pop(g[j].pre[1]);
        insist(paths <= 6, "six-path invariant");
      }
    }
    return true;
  }
  bool label_ok(const Point &z) const {
    for (mask T = z.out; T; T &= T - 1)
      if (z.in & X[low(T)].out)
        return false; // directed triangle
    SupportTest t;
    t.n = n;
    t.all = all;
    t.proper = minleft > 1;
    t.Aodd = slot[0][z.slot[0]].out;
    t.Bodd = slot[1][z.slot[1]].out;
    for (int u = 0; u < 2; u++) {
      int pos = slot[u][z.slot[u]].q / 2 + 1;
      int *ord = u == 0 ? t.Apos : t.Bpos;
      for (int j = 0; j < n; j++) {
        if (pos == n)
          pos = 0;
        ord[j] = rowlabel[u][pos++];
      }
    }
    t.neigh[n] = z.out | z.in;
    for (int j = 0; j < n; j++)
      t.neigh[j] = (X[j].out | X[j].in) | ((t.neigh[n] & bit(j)) ? bit(n) : 0);
    return t.scan(0, 0, true, false);
  }
  void pool() {
    k = n;
    for (int i = 0; i < n; i++) {
      mask a = slot[0][i].out, b = slot[1][i].out;
      X[i] = {{i, i}, a & b, all & ~(a | b | bit(i)), true};
    }
    for (int u = n; u < ngap[0]; u++)
      for (int v = n; v < ngap[1]; v++) {
        const Slot &a = slot[0][u];
        const Slot &b = slot[1][v];
        if (s.w[0].gap[a.pre].group != s.w[1].gap[b.pre].group)
          continue;
        Point z = {{u, v}, a.out & b.out, all & ~(a.out | b.out), true};
        if (label_ok(z)) {
          insist(k < M, "candidate capacity");
          X[k++] = z;
        }
      }
  }
  bool covers() const {
    bool seen[2][3 * N] = {};
    for (int i = n; i < k; i++)
      if (X[i].active) {
        seen[0][X[i].slot[0]] = seen[1][X[i].slot[1]] = true;
      }
    for (int t = 0; t < 2; t++)
      for (int j = n; j < ngap[t]; j++)
        if (!seen[t][j])
          return false;
    return true;
  }
  // The anchor is placed. Compare cyclic keys from that anchor in the
  // indicated direction. Reversing both rows also reverses every arrow.
  struct Rooted {
    const Arena &a;
    int root, rev;
    int q[M][2], rankClass[M];
    Rooted(const Arena &a_, int root_, int rev_) : a(a_), root(root_), rev(rev_) {
      for (int i = 0; i < a.k; i++)
        if (i != root && a.X[i].active) {
          int c = 0;
          for (int t = 0; t < 2; t++) {
            const Slot &x = a.slot[t][a.X[i].slot[t]];
            const Slot &r = a.slot[t][root];
            int z = x.q - r.q;
            if (z < 0)
              z += 2 * a.n;
            q[i][t] = rev ? 2 * a.n - z : z;
            c |= (1 ^ bool(x.out & bit(root)) ^ rev) << t;
          }
          rankClass[i] = c;
        }
    }
    bool fits(const Shape &p, int u, int v, int i, int j) const {
      for (int t = 0; t < 2; t++) {
        int diff = q[i][t] - q[j][t];
        if ((diff < 0 && p.pos[t][u] > p.pos[t][v]) ||
            (diff > 0 && p.pos[t][u] < p.pos[t][v]))
          return false;
        if (!diff && a.slot[t][a.X[i].slot[t]].fixed)
          return false;
      }
      int d = rev ? -p.dir[u][v] : p.dir[u][v];
      if (d == 1 && (a.X[j].out & a.X[i].in))
        return false;
      if (d == -1 && (a.X[i].out & a.X[j].in))
        return false;
      return true;
    }
    bool realizes(int b) const {
      insist(rankClass[b] == 3, "misoriented anchor");
      for (const Shape &p : pattern) {
        int m[5] = {}, list[5][M];
        for (int i = 0; i < a.k; i++)
          if (i != root && a.X[i].active) {
            for (int u = 2; u < 5; u++)
              if (rankClass[i] == p.rankClass[u] && fits(p, 1, u, b, i))
                list[u][m[u]++] = i;
          }
        if (!m[2] || !m[3] || !m[4])
          continue;
        for (int r = 0; r < m[2]; r++)
          for (int s = 0; s < m[3]; s++) {
            int x = list[2][r], y = list[3][s];
            if (!fits(p, 2, 3, x, y))
              continue;
            for (int t = 0; t < m[4]; t++) {
              int z = list[4][t];
              if (fits(p, 2, 4, x, z) && fits(p, 3, 4, y, z))
                return true;
            }
          }
      }
      return false;
    }
  };
  bool arrows() {
    bool change;
    do {
      change = false;
      for (int j = 0; j < n; j++) {
        Rooted f(*this, j, 0);
        for (mask w = X[j].out; w; w &= w - 1)
          if (!f.realizes(low(w)))
            return false;
        {
          Rooted r(*this, j, 1);
          for (int i = n; i < k; i++)
            if (X[i].active) {
              if (((X[i].in & bit(j)) && !f.realizes(i)) ||
                  ((X[i].out & bit(j)) && !r.realizes(i))) {
                X[i].active = false;
                change = true;
              }
            }
        }
      }
      if (change && !covers())
        return false;
    } while (change);
    return true;
  }
  explicit Arena(const State &st) : s(st), n(st.n), all(bit(n) - 1), g{} {}
};

void visit(const State &s);

template <class Fn> void splits(int width, int delta, Fn cb) {
  for (int x = 0; x <= 3; x++)
    for (int y = 0; y <= 3; y++) {
      int h = x + 1 + y;
      if ((x + 1) % 2 != delta || (h - width) % 2 || h < width || (width == 1 && h != 1))
        continue;
      cb(x, y);
    }
}
template <class Fn> void advance(const Arena &a, int i, Fn cb) {
  int u[2], d[2], w[2];
  for (int t = 0; t < 2; t++) {
    const Slot &h = a.slot[t][a.X[i].slot[t]];
    u[t] = h.pre;
    d[t] = h.delta;
    w[t] = a.s.w[t].gap[u[t]].width;
  }
  int group = a.s.w[0].gap[u[0]].group;
  splits(w[0], d[0], [&](int l, int r) {
    splits(w[1], d[1], [&](int p, int q) {
      State child = a.s;
      child.n++;
      child.w[0].insert(a.n, u[0], l, r, group);
      child.w[1].insert(a.n, u[1], p, q, group);
      cb(child, u, group);
    });
  });
}
void branch(const Arena &a) {
  // Choose the singleton with fewest surviving opposite slots.
  int best = M + 1, row = -1, which = -1;
  for (int t = 0; t < 2; t++)
    for (int j = a.n; j < a.ngap[t]; j++)
      if (a.slot[t][j].fixed) {
        int cnt = 0;
        for (int i = a.n; i < a.k; i++)
          cnt += a.X[i].active && a.X[i].slot[t] == j;
        if (cnt < best) {
          best = cnt;
          row = t;
          which = j;
        }
      }
  if (row != -1) {
    stat[a.n].forced++;
    for (int i = a.n; i < a.k; i++)
      if (a.X[i].active && a.X[i].slot[row] == which)
        advance(a, i, [](const State &child, const int *, int) { visit(child); });
    return;
  }
  // Without a singleton each component needs at least four paths.
  // Hence a chosen nonempty group, which has at most six paths, is connected.
  // Try every allowed bridge slot pair and split the other old paths into
  // two nonempty sides, each with a path opposite its bridge endpoint.
  stat[a.n].bridge++;
  int group = 0;
  while (group < a.n && !a.g[group].pre[0])
    group++;
  insist(group < a.n, "branching without a group");
  for (int i = a.n; i < a.k; i++)
    if (a.X[i].active) {
      if (a.s.w[0].gap[a.slot[0][a.X[i].slot[0]].pre].group != group)
        continue;
      advance(a, i, [&](const State &st, const int *u, int h) {
        mask A = a.g[h].pre[0] & ~bit(u[0]), B = a.g[h].pre[1] & ~bit(u[1]);
        // x,y are the old A,B paths on the side of the A endpoint,
        // excluding its parent path, which already stays on this side.
        for (mask x = A;; x = (x - 1) & A) {
          if (A != x)
            for (mask y = B; y; y = (y - 1) & B) {
              State next = st;
              int id = a.n;
              for (mask z = A ^ x; z; z &= z - 1)
                next.w[0].gap[low(z)].group = byte(id);
              for (mask z = B ^ y; z; z &= z - 1)
                next.w[1].gap[low(z)].group = byte(id);
              next.w[1].gap[u[1]].group = next.w[1].gap[a.n].group = byte(id);
              visit(next);
            }
          if (!x)
            break;
        }
      });
    }
}

// Recheck the terminal lists without the symbolic representation.
std::set<Word> leaves[4];
void record_leaf(const Arena &a) {
  insist(!triangle_run, "unexpected complete triangle");
  int n = a.n;
  Word pos(n);
  for (int i = 0; i < n; i++)
    pos[i] = a.slot[1][a.rowlabel[0][i]].q / 2;
  int head = a.slot[0][1].q / 2;
  insist((head & 1) && (pos[head] & 1), "lost the initial arrow");
  int kind = -1;
  auto eq = images(pos);
  for (const Word *p : {&five, &H9a, &H9b, &H13}) {
    ++kind;
    if (std::find(eq.begin(), eq.end(), *p) != eq.end())
      break;
    insist(kind != 3, "unlisted minimal arrow support");
  }
  int triangles = 0;
  for (int i = 0; i < n; i++)
    for (int j = 0; j < i; j++)
      for (int k = 0; k < j; k++) {
        auto joined = [&](int u, int v) {
          return ((u - v) & 1) == ((pos[u] + n - pos[v]) % n & 1);
        };
        triangles += joined(i, j) && joined(i, k) && joined(j, k);
      }
  const int expected[] = {0, 5, 2, 12};
  insist(triangles == expected[kind], "triangle count");
  // All nonempty proper subsets retaining the arrow must fail the gap test.
  for (mask w = 1; w < bit(n) - 1; w += 2)
    if (w & bit(head)) {
      mask z = 0;
      for (int i = 0; i < n; i++)
        if (w & bit(i))
          z |= bit(pos[i]);
      auto odd = [&](mask u) {
        int last = 0;
        for (int i = 1; i < n; i++)
          if (u & bit(i)) {
            if ((i - last) % 2 == 0)
              return false;
            last = i;
          }
        return (n - last) % 2 != 0;
      };
      insist(!odd(w) || !odd(z), "proper arrow support on a leaf");
    }
  pos.push_back(head);
  leaves[kind].insert(pos);
}

void visit(const State &s) {
  if ((++nodes & 1023) == 0)
    insist(tick(), "budget");
  Totals &r = stat[s.n];
  r.visited++;
  Arena a(s);
  if (!a.shape()) {
    r.shape++;
    return;
  }
  a.pool();
  if (!a.covers()) {
    r.missing++;
    return;
  }
  if (triangle_run && !a.arrows()) {
    r.arrows++;
    return;
  }
  if (!a.minleft) {
    r.closed++;
    record_leaf(a);
    return;
  }
  if (s.n == N) {
    r.unfinished++;
    return;
  }
  r.open++;
  branch(a);
}

// The first row fixes the names of the initial labels. In the arrow
// run we prescribe 0->1, in the triangle run 2->1->0 and 2->0.
void enumerate(bool triangle) {
  triangle_run = triangle;
  int m = triangle ? 3 : 2;
  std::fill(stat, stat + N + 1, Totals{});
  nodes = 0;
  for (int z = 0; z < (1 << (2 * m)); z++) {
    State s = {};
    s.n = m;
    for (int t = 0; t < 2; t++)
      for (int i = 0; i < m; i++) {
        s.w[t].next[i] = byte((i + 1) % m);
        int odd = triangle ? (i < 2) : (i == 1);
        s.w[t].gap[i] = {byte(odd + 2 * ((z >> (t * m + i)) & 1)), 0};
      }
    visit(s);
  }
  std::printf("%s run\nplaced  visited  expanded  terminal  unresolved\n",
              triangle ? "triangle" : "arrow");
  count closed = 0, unfinished = 0;
  for (int n = m; n <= N; n++) {
    const auto &a = stat[n];
    if (triangle) {
      const count expanded[] = {40,    791,  8044, 37198, 100365, 91084, 44265,
                                12642, 2633, 733,  158,   34,     0};
      insist(a.open == (n <= 15 ? expanded[n - 3] : 0), "expansion count");
    }
    insist(n <= 15 || !a.visited, "unexpected later state");
    if (!a.visited)
      continue;
    insist(a.visited == a.shape + a.missing + a.arrows + a.open + a.closed + a.unfinished,
           "totals");
    insist(a.open == a.forced + a.bridge, "branch totals");
    closed += a.closed;
    unfinished += a.unfinished;
    std::printf("%2d %8llu %9llu %9llu %11llu\n", n, a.visited, a.open, a.closed,
                a.unfinished);
  }
  std::printf("total %llu terminal %llu frontier %llu\n", nodes, closed, unfinished);
  if (!triangle) {
    std::printf("distinct rooted representatives by class (5,9a,9b,13) %zu %zu %zu %zu\n",
                leaves[0].size(), leaves[1].size(), leaves[2].size(), leaves[3].size());
    insist(leaves[0].size() == 4 && leaves[1].size() == 6 && leaves[2].size() == 12 &&
               leaves[3].size() == 12,
           "unexpected arrow counts");
  }
  insist(unfinished == 0 && (!triangle || !closed), "unresolved");
  insist(nodes == (triangle ? 11908977u : 86971u) && closed == (triangle ? 0u : 34u),
         "support counts");
  std::fflush(stdout);
}
} // namespace

extern "C" int check(Monitor callback) {
  try {
    tick = callback;
    make_patterns();
    enumerate(false);
    enumerate(true);
    return 0;
  } catch (const std::exception &e) {
    std::fprintf(stderr, "support check failed: %s\n", e.what());
    return 1;
  }
}
