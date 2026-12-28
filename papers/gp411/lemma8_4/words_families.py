"""Lemma 8.4: admissible words and admissible families for two nonadjacent hubs.

Input: weights.txt, the 26 words of Table 2 with their weights, one word per line in the
order a1 b1 x1 a2 b2 x2. The program prints the number of admissible words among all 6^6
words, the number of those with all six k_c non-zero, the number of violations of (i), the
number of families up to the exchange group, and among these the numbers of admissible
families, of families with positive total, of those with the first alternative of (iii)
and of those with the second alternative only. The last number counts the violations of
(ii) and (iii) among all labelled families."""
import itertools
from collections import Counter
tab = [line.split() for line in open('weights.txt')]
PAIRS = [(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)]
def P(s): return tuple(sorted((int(s[0]), int(s[1]))))
table = {tuple(P(x) for x in row[:6]): int(row[6]) for row in tab}
print('table entries', len(table))
# positions: 0 a1, 1 b1, 2 x1, 3 a2, 4 b2, 5 x2
gens = [(1,0,2,3,4,5), (0,1,2,4,3,5), (3,4,5,0,1,2)]
def close(gens):
    G = {tuple(range(6))}
    while True:
        new = {tuple(g[h[i]] for i in range(6)) for g in G for h in gens} | G
        if new == G: return sorted(G)
        G = new
EX = close(gens)
assert len(EX) == 8
def actpos(perm, w): return tuple(w[perm[i]] for i in range(6))
def actcol(pi, w): return tuple(tuple(sorted((pi[a], pi[b]))) for a, b in w)
SW = {1:2, 2:1, 3:3}
def orbit(w):
    out = set()
    for p in EX:
        v = actpos(p, w); out.add(v); out.add(actcol(SW, v))
    return out
score = {}
orbs = []
for w, val in table.items():
    o = orbit(w)
    for v in o:
        assert v not in score, 'two listed words in one orbit'
        score[v] = val
    orbs.append(o)
print('orbits distinct: yes; words with non-zero score', len(score))
def sc(w): return score.get(w, 0)
def k(p): return 0 if p[0] == p[1] else 6 - p[0] - p[1]
def adm_half(kk):   # kk = (ka1,kb1,kx1,ka2,kb2,kx2), conditions (W2), (W3)
    a1,b1,x1,a2,b2,x2 = kk
    if sorted((a1,b1,x1)) == [1,2,3] and sum(1 for z in (a2,b2,x2) if z) > 1: return False
    if a1 and b1 and a1 != b1 and a2 and b2 and not (x2 == 0 and a2 == b2): return False
    return True
def admissible(w):
    c = Counter(x for p in w for x in p)
    if any(c[i] % 2 for i in (1,2,3)): return False
    kk = tuple(k(p) for p in w)
    return adm_half(kk) and adm_half(kk[3:] + kk[:3])
PI = {1: {1:3, 2:2, 3:1}, 2: {1:1, 2:3, 3:2}, 3: {1:1, 2:2, 3:3}}
def t(w): return sum(sc(actcol(PI[r], w)) for r in (1,2,3))
nadm = nfull = 0; bad = []
for w in itertools.product(PAIRS, repeat=6):
    if not admissible(w): continue
    nadm += 1
    tv = t(w)
    full = all(k(p) for p in w)
    nfull += full
    if tv < 0 or (full and tv <= 0): bad.append(w)
    # independence of the choice of pi_r
    for r in (1,2,3):
        assert sc(actcol(PI[r], w)) == sc(actcol(SW, actcol(PI[r], w)))
print('admissible words', nadm, 'with all k nonzero', nfull, 'violations of (i)', len(bad))
# families: multisets of triples (c,c',rho), each contact at most twice (loop counts twice),
# even number of rho=0
edges = [(c, d) for c in range(6) for d in range(c, 6)]
TRI = [(c, d, r) for (c, d) in edges for r in (0, 1)]
fams = []
def gen(i, cur, deg):
    if i == len(TRI):
        if sum(1 for tr in cur if tr[2] == 0) % 2 == 0: fams.append(tuple(cur))
        return
    c, d, r = TRI[i]
    mult = 0
    while True:
        gen(i + 1, cur + [TRI[i]] * mult, deg)
        mult += 1
        deg[c] += 1; deg[d] += 1
        if deg[c] > 2 or deg[d] > 2:
            for _ in range(mult): deg[c] -= 1; deg[d] -= 1
            break
    
gen(0, [], [0]*6)
print('families (labelled)', len(fams))
def canon(f):
    best = None
    for p in EX:
        inv = [0]*6
        for i in range(6): inv[p[i]] = i
        g = tuple(sorted((min(inv[c], inv[d]), max(inv[c], inv[d]), r) for c, d, r in f))
        if best is None or g < best: best = g
    return best
classes = {}
for f in fams: classes.setdefault(canon(f), f)
print('families up to the exchange group', len(classes))
def words(f):
    m = len(f)
    for ch in itertools.product((1, 2), repeat=m):
        ent = [[] for _ in range(6)]
        for (c, d, r), i in zip(f, ch):
            ent[c].append(i); ent[d].append(i if r == 1 else 3 - i)
        yield tuple(tuple(sorted(e + [3] * (2 - len(e)))) for e in ent)
nA = nPos = n1 = n2 = 0; viol = []
allf_stats = Counter()
for f in fams:
    ws = list(words(f))
    isadm = all(admissible(w) for w in ws)
    rep = classes[canon(f)] == f
    if not isadm: continue
    if rep: nA += 1
    tot = sum(sc(w) for w in ws)
    if tot <= 0: continue
    if rep: nPos += 1
    ok2 = len(f) == 6 and any(all(p == (1, 2) for p in w) for w in ws)
    phases = [g for g in itertools.product((1, -1), repeat=6)
              if all((g[c] != g[d]) == (r == 1) for c, d, r in f)]
    alt1 = any((g[0]+g[1]+g[2]) * (g[3]+g[4]+g[5]) < 0 for g in phases)
    alt2 = all(g[0] == -g[1] and g[3] == -g[4] and g[2] == g[5] for g in phases)
    if not ok2 or not phases or not (alt1 or alt2): viol.append(f)
    if rep:
        if alt1: n1 += 1
        else: n2 += 1
print('admissible', nA, 'positive total', nPos, 'first alternative', n1, 'second only', n2,
      'violations', len(viol))
