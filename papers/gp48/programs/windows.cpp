// Outside circuits over H9a, H13, H9b. The only input is the three
// canonical permutations in core.hpp. Gaps follow positions numbered from 0.
#include "core.hpp"
#include <bitset>
#include <map>
#include <tuple>
#include <utility>

namespace {
using namespace std;
using Mask = uint32_t;
Mask bit(int j) {
  return Mask(1) << j;
}
int low(Mask m) {
  return __builtin_ctz(m);
}
int pop(Mask m) {
  return __builtin_popcount(m);
}

struct Window {
  // For a circuit segment of k labels, 0..k-1 are in traversal order.
  // The slot code is 2*gap + (0 for a first slot, 1 for a second).
  // order[t] lists the labels in physical order on row t, cut at H label 0.
  int k = 0, first = 0;
  array<array<int, 6>, 2> slot{}, order{};
  bool operator<(const Window &v) const {
    return tie(k, first, slot, order) < tie(v.k, v.first, v.slot, v.order);
  }
  int row(int j) const { return first ^ (j % 2); } // domino (j,j+1)
  int type(int j) const { return 32 * slot[0][j] + slot[1][j]; }
  Mask gaps(int m) const {
    Mask g = 0;
    for (int t : {0, 1})
      for (int j = 0; j < k; ++j)
        g |= bit(t * m + slot[t][j] / 2);
    return g;
  }
  Window part(int begin, int len, bool reverse = false) const {
    Window v;
    v.k = len;
    v.first = reverse ? row(begin + len - 2) : row(begin);
    for (int t : {0, 1}) {
      int p = 0;
      for (int j = 0; j < k; ++j) {
        int a = order[t][j], u = a - begin;
        if (u < 0 || u >= len)
          continue;
        int x = reverse ? len - 1 - u : u;
        v.slot[t][x] = slot[t][a];
        v.order[t][p++] = x;
      }
    }
    return v;
  }
};

struct Marks {
  // H and a window have at most 17 labels in the three runs.
  int seq[2][17], pos[2][17];
  Mask odd[2]{};
  Marks(const Word h[2], const Window &v) {
    int m = int(h[0].size());
    for (int t : {0, 1}) {
      int p = 0, q = 0;
      auto put = [&](int x, int parity) {
        seq[t][p] = x;
        pos[t][x] = p;
        if (parity % 2)
          odd[t] |= bit(p);
        ++p;
      };
      for (int g = 0; g < m; ++g) {
        put(h[t][g], g);
        while (q < v.k && v.slot[t][v.order[t][q]] / 2 == g) {
          int x = v.order[t][q++];
          put(m + x, g + 1 + v.slot[t][x] % 2);
        }
      }
      insist(q == v.k, "bad gap order");
    }
  }
  // Bits for the consecutive intervals along a 15-mark row.
  Mask span(int t, int x, int y) const {
    Mask s = 0;
    for (int i = pos[t][x]; i != pos[t][y]; i = (i + 1) % 15)
      s |= bit(15 * t + i);
    return s;
  }
};

// The comparison word is in the H9b labelling, not the current labelling.
constexpr int priority[8] = {1, 5, 3, 8, 10, 15, 12, 17};
struct Form {
  int exchange, direction;
  Word index; // canonical label -> rank in the chosen first row
};
struct Lex {
  map<Word, vector<Form>> forms;
  Lex(const Word h[2]) {
    // An empty list means H9a or H13. Otherwise store every matching
    // of the canonical H9b to a pair of rows with this relative word.
    for (const Word *pattern : {&H9a, &H13})
      for (const auto &w : images(*pattern))
        forms[w];
    for (int t : {0, 1})
      for (int d : {1, -1})
        for (int root = 0; root < 9; ++root) {
          Word word, index(9);
          for (int j = 0; j < 9; ++j) {
            int x = h[t][(root + d * j + 9) % 9];
            index[x] = j;
            word.push_back(t == 0 ? H9b[x] : x);
          }
          int start = word[0];
          for (int &r : word)
            r = (9 + d * (r - start)) % 9;
          forms[word].push_back({t, d, index});
        }
  }
  bool allowed(const Word h[2], const Marks &p, Mask U, Mask V, Mask unit) const {
    Word chosen, word;
    for (; U; U &= U - 1) {
      int x = p.seq[0][low(U)];
      chosen.push_back(x);
      word.push_back(pop(V & (bit(p.pos[1][x]) - 1)));
    }
    int start = word[0];
    for (int &r : word)
      r = (int(word.size()) + r - start) % int(word.size());
    auto found = forms.find(word);
    if (found == forms.end())
      return true;
    if (found->second.empty())
      return false;
    for (const Form &f : found->second)
      for (int i : priority) {
        int t = i / 9, g = i % 9;
        int a = h[t][g], b = h[t][(g + 1) % 9];
        int x = chosen[f.index[a]], y = chosen[f.index[b]];
        if (f.direction < 0)
          swap(x, y);
        Mask old = p.span(t, a, b), now = p.span(t ^ f.exchange, x, y);
        if (old == now)
          continue;
        if ((now & ~old) == 0)
          return false;
        if (pop(now) == 1 && (now & unit)) {
          if (pop(old) > 1)
            return false;
          if (old & unit)
            continue;
        }
        break; // an inconclusive coordinate, or an increase
      }
    return true;
  }
};

bool alternates(Mask selected, Mask odd) {
  Mask last = selected & -selected;
  for (selected &= selected - 1; selected; selected &= selected - 1) {
    Mask next = selected & -selected;
    if (bool(last & odd) == bool(next & odd))
      return false;
    last = next;
  }
  return true;
}

using Paint = array<Mask, 3>; // masks of links of the three colours
struct Display {
  Word h[2];
  int m;
  Monitor monitor;
  int trials = 0;
  vector<Paint> colours;
  map<Mask, vector<Mask>> cache;
  Display(const Word &b, Monitor f) : m(int(b.size())), monitor(f) {
    for (auto &row : h)
      row.resize(m);
    for (int j = 0; j < m; ++j)
      h[0][j] = h[1][b[j]] = j;
    Word link(m), spoke(m);
    link[0] = 2;
    spoke[0] = 3;
    paint(1, link, spoke); // incoming colour at A0 fixed to 1
  }
  void paint(int i, Word &link, Word &spoke) {
    if (i < m) {
      for (int c = 1; c <= 3; ++c)
        if (c != link[i - 1] && (i < m - 1 || c == 1)) {
          link[i] = c;
          spoke[i] = link[i - 1] ^ c;
          paint(i + 1, link, spoke);
        }
      return;
    }
    for (int init = 1; init <= 3; ++init) {
      Paint p{};
      int c = init, j = 0;
      for (; j < m; ++j) {
        c ^= spoke[h[1][j]];
        if (!c)
          break;
        p[link[j] - 1] |= bit(j);
        p[c - 1] |= bit(m + j);
      }
      if (j == m && c == init)
        colours.push_back(p);
    }
  }

  // Check all supports among the marked labels. For a merged pair of
  // triples, only (0,1),(1,2),(3,4),(4,5) are specified dominoes.
  bool legal(const Window &w, const Lex *lex = nullptr, bool pair = false, Mask empty = 0) {
    if (++trials % 512 == 0)
      pulse(monitor);
    Marks p(h, w);
    int n = m + w.k;
    Mask unit = 0;
    if (lex) {
      insist(m == 9 && w.k == 6, "lex on wrong marks");
      for (int j = 0; j < 5; ++j) {
        if (pair && j == 2)
          continue;
        int t = pair ? j % 3 : w.row(j);
        int x = p.pos[t][m + j], y = p.pos[t][m + j + 1];
        insist(abs(x - y) == 1, "split domino");
        unit |= bit(15 * t + min(x, y));
      }
      for (; empty; empty &= empty - 1) {
        int i = low(empty), t = i / m, g = i % m;
        Mask interval = p.span(t, h[t][g], h[t][(g + 1) % m]);
        insist(pop(interval) == 1, "occupied gap marked empty");
        unit |= interval;
      }
    }
    // A selected odd set has odd cyclic distances iff its parities
    // alternate in linear order. Cache the possible first-row choices.
    auto [it, fresh] = cache.try_emplace(bit(n) | p.odd[0]);
    if (fresh)
      for (Mask u = 1; u < bit(n); ++u)
        if ((pop(u) & 1) && alternates(u, p.odd[0]))
          it->second.push_back(u);
    for (Mask u : it->second) {
      Mask v = 0;
      int inversions = 0;
      for (Mask z = u; z; z &= z - 1) {
        int r = p.pos[1][p.seq[0][low(z)]];
        inversions += pop(v >> r);
        v |= bit(r);
      }
      if (!alternates(v, p.odd[1]))
        continue;
      int k = pop(u);
      if ((inversions % 2) != ((k / 2) % 2))
        return false;
      if (lex && (k == 9 || k == 13) && !lex->allowed(h, p, u, v, unit))
        return false;
    }
    return true;
  }

  // Enumerate all legal one-point extensions. A closed walk will
  // automatically have all of its shorter prefix and suffix windows.
  vector<Window> extend(const vector<Window> &v, const Lex *lex) {
    vector<Window> out;
    for (const Window &w : v) {
      int k = w.k, t = w.row(k - 1), s = 1 - t;
      Window z = w;
      z.k = k + 1;
      int p = 0;
      while (w.order[t][p] != k - 1)
        ++p;
      if (w.slot[t][k - 1] % 2 == 0)
        ++p;
      z.slot[t][k] = w.slot[t][k - 1] ^ 1;
      for (int j = k; j > p; --j)
        z.order[t][j] = w.order[t][j - 1];
      z.order[t][p] = k;
      for (int j = 0; j <= k; ++j) {
        if (j && j < k) {
          int a = w.order[s][j - 1], b = w.order[s][j];
          if (abs(a - b) == 1 && w.row(min(a, b)) == s)
            continue;
        }
        int lo = j ? w.slot[s][w.order[s][j - 1]] / 2 : 0;
        int hi = j < k ? w.slot[s][w.order[s][j]] / 2 : m - 1;
        for (int q = 0; q <= k; ++q)
          z.order[s][q] = q == j ? k : w.order[s][q - (q > j)];
        for (int a = 2 * lo; a <= 2 * hi + 1; ++a) {
          z.slot[s][k] = a;
          if (legal(z, lex))
            out.push_back(z);
        }
      }
    }
    return out;
  }
  vector<Window> windows(int len, const Lex *lex = nullptr) {
    vector<Window> v;
    for (int a = 0; a < 2 * m; ++a)
      for (int b = 0; b < 2 * m; ++b) {
        Window w;
        w.k = 1;
        w.slot[0][0] = a;
        w.slot[1][0] = b;
        if (legal(w)) {
          v.push_back(w);
          w.first = 1;
          v.push_back(w);
        }
      }
    const Word expected = len == 6 ? Word{296, 1504, 4970, 14656, 35116, 46994}
                          : m == 9 ? Word{232, 668, 820, 816}
                                   : Word{320, 984, 1676, 2456};
    insist(v.size() == size_t(expected[0]), "one-label window count");
    printf("Window counts %zu", v.size());
    for (int i = 2; i <= len; ++i) {
      v = extend(v, i == len ? lex : nullptr);
      insist(v.size() == size_t(expected.at(i - 1)), "extended window count");
      printf(" %zu", v.size());
      fflush(stdout);
    }
    puts("");
    return v;
  }
};

// Vertices are words one label shorter than the windows. The arcs are
// the windows themselves, from their prefix to their suffix.
struct Graph {
  vector<Window> state;
  vector<Word> next, prev;
  Word all;
  explicit Graph(const vector<Window> &windows) {
    map<Window, int> id;
    auto vertex = [&](const Window &s) {
      auto [it, fresh] = id.try_emplace(s, int(state.size()));
      if (fresh) {
        all.push_back(it->second);
        state.push_back(s);
        next.emplace_back();
        prev.emplace_back();
      }
      return it->second;
    };
    for (const auto &w : windows) {
      int a = vertex(w.part(0, w.k - 1)), b = vertex(w.part(1, w.k - 1));
      next[a].push_back(b);
      prev[b].push_back(a);
    }
  }

  // Kosaraju on the induced graph. No loops since the first row flips.
  vector<Word> components(const Word &active) const {
    vector<int> seen(state.size(), -1);
    for (int i : active)
      seen[i] = 0;
    Word finish, stack;
    for (int s : active)
      if (!seen[s]) {
        stack.push_back(s);
        seen[s] = 1;
        while (!stack.empty()) {
          int i = stack.back(), j = seen[i] - 1;
          if (j == int(next[i].size())) {
            finish.push_back(i);
            stack.pop_back();
          } else {
            ++seen[i];
            int a = next[i][j];
            if (!seen[a]) {
              stack.push_back(a);
              seen[a] = 1;
            }
          }
        }
      }
    vector<Word> out;
    while (!finish.empty()) {
      int s = finish.back();
      finish.pop_back();
      if (seen[s] < 0)
        continue;
      Word c{s};
      seen[s] = -1;
      for (size_t j = 0; j < c.size(); ++j)
        for (int a : prev[c[j]])
          if (seen[a] > 0) {
            c.push_back(a);
            seen[a] = -1;
          }
      if (c.size() > 1)
        out.push_back(std::move(c));
    }
    return out;
  }
};

bool all_three(const Paint &p, Mask g) {
  return (g & p[0]) && (g & p[1]) && (g & p[2]);
}

void four(const Word &pattern, Monitor f) {
  Display d(pattern, f);
  Graph g(d.windows(4));
  auto parts = g.components(g.all);
  insist(parts.size() == (d.m == 9 ? 16u : 9u), "four-window components");
  const Mask special = bit(1) | bit(3) | bit(13 + 10) | bit(13 + 12);
  bool found = false;
  for (const Word &c : parts) {
    Mask gaps = 0;
    for (int i : c)
      gaps |= g.state[i].gaps(d.m);
    if (pop(gaps) == 2)
      continue; // Each nonempty state uses both rows.
    insist(d.m == 13 && gaps == special, "unexpected four-window union");
    found = true;
  }
  insist(found == (d.m == 13), "exceptional union");
  const char *spokes = d.m == 9 ? "332233213" : "3321123113312";
  const char *links[2] = {d.m == 9 ? "213121321" : "2132312321231",
                          d.m == 9 ? "212313121" : "1213231232132"};
  for (const Paint &p : d.colours) {
    bool works = true;
    for (const Word &c : parts) {
      Mask gaps = 0;
      for (int i : c)
        gaps |= g.state[i].gaps(d.m);
      if (all_three(p, gaps))
        works = false;
    }
    if (!works)
      continue;
    for (int t : {0, 1})
      for (int j = 0; j < d.m; ++j) {
        int a = links[t][j] - '0';
        int b = links[t][(j + d.m - 1) % d.m] - '0';
        insist(bit(t * d.m + j) & p[a - 1], "four-window link colour");
        insist((a ^ b) == spokes[d.h[t][j]] - '0', "four-window spoke");
      }
    printf("%d anchors, %zu cyclic components, link colours", d.m, parts.size());
    for (int t : {0, 1}) {
      printf(" ");
      for (int j = 0; j < d.m; ++j)
        for (int a = 0; a < 3; ++a)
          if (bit(t * d.m + j) & p[a])
            printf("%d", a + 1);
    }
    puts("");
    return;
  }
  insist(false, "no four-window certificate");
}

// Triple records. Index 1 is the central label. Its A and B mates
// have indices 0 and 2, respectively, in either traversal direction.
Window triple(const Window &w, int start) {
  return w.part(start, 3, w.row(start) == 1);
}

// Test disjoint simultaneous occurrence by shuffling the two triples,
// retaining their internal orders and their four specified dominoes.
bool mergeable(const Window &a, const Window &b, Display &d, const Lex &lex) {
  Window w;
  w.k = 6;
  vector<array<int, 6>> choices[2];
  for (int t : {0, 1}) {
    for (int i = 0; i < 3; ++i) {
      w.slot[t][i] = a.slot[t][i];
      w.slot[t][i + 3] = b.slot[t][i];
    }
    for (Mask m = 0; m < 64; ++m)
      if (pop(m) == 3) {
        array<int, 6> order{}, rank{};
        int x = 0, y = 0;
        bool ok = true;
        for (int j = 0; j < 6; ++j) {
          int i = m & bit(j) ? a.order[t][x++] : 3 + b.order[t][y++];
          rank[i] = j;
          order[j] = i;
          if (j && w.slot[t][i] / 2 < w.slot[t][order[j - 1]] / 2)
            ok = false;
        }
        for (int i : {t, t + 3})
          if (abs(rank[i] - rank[i + 1]) != 1)
            ok = false;
        if (ok)
          choices[t].push_back(order);
      }
  }
  for (auto &x : choices[0])
    for (auto &y : choices[1]) {
      w.order[0] = x;
      w.order[1] = y;
      if (d.legal(w, &lex, true))
        return true;
    }
  return false;
}

// Within one component, mark the possible centre types in physical
// order along each row, and also in reverse. Each type may recur.
void physical(const Graph &g, const Word &component, Word &keep) {
  bitset<1024> good;
  good.set();
  for (int t : {0, 1})
    for (int dir : {1, -1}) {
      bitset<1024> marked;
      bool changed;
      do {
        changed = false;
        for (int i : component) {
          const Window &w = g.state[i];
          if (marked[w.type(2)])
            continue;
          bool ready = true;
          for (int j = dir > 0 ? 0 : 4;; j += dir) {
            int u = w.order[t][j];
            if (u == 2)
              break;
            if (w.slot[t][u] / 2 == w.slot[t][2] / 2 && !marked[w.type(u)])
              ready = false;
          }
          if (ready) {
            marked.set(w.type(2));
            changed = true;
          }
        }
      } while (changed);
      good &= marked;
    }
  for (int i : component) {
    bool ok = true;
    for (int j = 0; j < 5; ++j)
      if (!good[g.state[i].type(j)])
        ok = false;
    if (ok)
      keep.push_back(i);
  }
}

using Set = bitset<1024>;
struct Pairs {
  Display &d;
  map<Window, int> id;
  vector<Window> records;
  vector<Set> possible;
  int round = 0;
  // Check each line of the table after constructing the corresponding relation.
  Mask report(const vector<Set> &q) {
    const int table[][3] = {{861, 342857, 262143}, {660, 109872, 262143},
                            {366, 46948, 262143},  {218, 20898, 261597},
                            {174, 17054, 261581},  {168, 16442, 130509},
                            {168, 16442, 130509},  {41, 1417, 58824},
                            {35, 1225, 58824},     {35, 1225, 58824}};
    int count = 0, size = 0;
    Mask gaps = 0;
    for (size_t a = 0; a < q.size(); ++a) {
      size += int(q[a].count());
      if (q[a][a]) {
        ++count;
        gaps |= records[a].gaps(9);
      }
    }
    printf("Round %d: remaining triples %d, ordered pairs %d, gap mask %u\n", round, count,
           size, gaps);
    fflush(stdout);
    insist(round < 10 && count == table[round][0] && size == table[round][1] &&
               gaps == Mask(table[round][2]),
           "relation table");
    ++round;
    return gaps;
  }
  Pairs(const Graph &g, Display &display, const Lex &lex) : d(display) {
    Word live;
    for (const Word &c : g.components(g.all))
      for (int s : c) {
        live.push_back(s);
        for (int j = 0; j < 3; ++j)
          id.emplace(triple(g.state[s], j), 0);
      }
    insist(id.size() <= Set().size(), "triple set too large");
    for (auto &[w, i] : id) {
      i = int(records.size());
      records.push_back(w);
    }
    possible.resize(id.size());
    // Overlapping triples occur together in some five consecutive labels.
    for (int s : live) {
      Word a;
      for (int j = 0; j < 3; ++j)
        a.push_back(id.at(triple(g.state[s], j)));
      for (int x : a)
        for (int y : a)
          possible[x].set(y);
    }
    printf("%zu cyclic vertices, %zu triples\n", live.size(), records.size());
    fflush(stdout);
    int shared = 0, merged = 0;
    for (int i = 0; i < int(records.size()); ++i) {
      pulse(d.monitor);
      for (int j = 0; j < i; ++j) {
        if (possible[i][j])
          ++shared;
        else if (mergeable(records[i], records[j], d, lex)) {
          possible[i].set(j);
          possible[j].set(i);
          ++merged;
        }
      }
    }
    printf("Distinct pairs in a five-window %d, additional disjoint pairs %d\n", shared,
           merged);
    fflush(stdout);
    insist(live.size() == 9494 && records.size() == 861 && shared == 5838 && merged == 165160,
           "initial relation");
    report(possible);
  }

  // With the triple a present, every actual centre must be compatible
  // with a. Each actual circuit stays in one surviving component.
  Set probe(int a, const Graph &g, const Word &live, const Word &centre) const {
    Word active;
    for (int s : live)
      if (possible[a][centre[s]])
        active.push_back(s);
    while (!active.empty()) {
      auto parts = g.components(active);
      Word keep;
      for (const Word &c : parts)
        physical(g, c, keep);
      if (keep.size() != active.size()) {
        active.swap(keep);
        continue;
      }
      Set out;
      Mask whole = 0;
      vector<bool> blocked(d.colours.size());
      for (const Word &c : parts) {
        Mask gaps = 0;
        for (int s : c) {
          out.set(centre[s]);
          gaps |= g.state[s].gaps(9);
        }
        whole |= gaps;
        for (size_t j = 0; j < blocked.size(); ++j)
          if (all_three(d.colours[j], gaps))
            blocked[j] = true;
      }
      if (!out[a])
        return {};
      for (bool b : blocked)
        if (!b)
          return {};
      // Three ordinary Kempe terminal arguments from the text.
      for (Mask allowed : {204163u, 26048u, 245821u})
        if (!(whole & ~allowed))
          return {};
      return out;
    }
    return {};
  }

  Mask close(const Graph &g) {
    Word centre(g.state.size(), -1), live;
    for (const Word &c : g.components(g.all))
      for (int s : c) {
        centre[s] = id.at(triple(g.state[s], 1));
        live.push_back(s);
      }
    for (;;) {
      vector<Set> q(records.size());
      for (int a = 0; a < int(records.size()); ++a)
        if (possible[a][a]) {
          pulse(d.monitor);
          q[a] = probe(a, g, live, centre);
          insist((q[a] & ~possible[a]).none(), "growing relation");
        }
      for (int a = 0; a < int(records.size()); ++a) {
        for (int b = 0; b < a; ++b)
          if (!(q[a][b] && q[b][a])) {
            q[a].reset(b);
            q[b].reset(a);
          }
      }
      Mask gaps = report(q);
      if (q == possible)
        return gaps;
      possible.swap(q);
    }
  }
};

void six(Monitor f) {
  Display d(H9b, f);
  Lex lex(d.h);
  printf("9B core colourings %zu\n", d.colours.size());
  insist(d.colours.size() == 8, "colourings of H9b");
  auto windows = d.windows(6, &lex);
  Graph g(windows);
  Pairs pairs(g, d, lex);
  Mask occupied = pairs.close(g);
  Mask empty = (bit(18) - 1) & ~occupied;
  // Additional unit intervals at all forced empty gaps. Only the graph
  // edges need rechecking. The pair table is already an upper bound.
  vector<Window> refined;
  for (const Window &w : windows)
    if (!(w.gaps(9) & empty) && d.legal(w, &lex, false, empty))
      refined.push_back(w);
  printf("Windows after fixed empty gaps %zu\n", refined.size());
  insist(pairs.round == 7 && refined.size() == 22178, "refined window counts");
  pairs.close(Graph(refined));
  insist(pairs.round == 10, "final round");

  set<int> types;
  for (size_t i = 0; i < pairs.records.size(); ++i)
    if (pairs.possible[i][i])
      types.insert(pairs.records[i].type(1));
  printf("Final centre types");
  for (int x : types)
    printf(" %d", x);
  puts("");
  set<int> terminal = {204, 237, 392, 394, 395, 427, 429, 456,
                       488, 489, 491, 514, 524, 547, 553};
  insist(types == terminal, "final types");
}
} // namespace

extern "C" int check(Monitor f) {
  try {
    four(H9a, f);
    four(H13, f);
    six(f);
    std::fflush(stdout);
    return 0;
  } catch (const std::exception &e) {
    std::fprintf(stderr, "%s\n", e.what());
    return 1;
  }
}
