"""Lemma 6.8(ii): every positive pattern is protected or direct.

Input: weights.txt, the integers omega(z) of Table 1, one word and its value per line.
For n = 5, 6, 8, 9 the program lists the positive patterns up to rotation and reflection,
tests for each of them whether it is protected and whether it is direct, and prints the
numbers of patterns that are positive, protected, direct but not protected, both, and
neither. The lemma says that the last number is zero."""
import itertools
W = {tuple(int(c) for c in word): int(value) for word, value in map(str.split, open('weights.txt'))}
def canon(w):
    n = len(w); best = None; sw = {1: 2, 2: 1, 3: 3}
    for ww in (w, tuple(sw[x] for x in w)):
        for r in range(n):
            a = ww[r:] + ww[:r]
            for b in (a, a[::-1]):
                if best is None or b < best: best = b
    return best
CW = {canon(k): v for k, v in W.items()}
def omega(z): return CW.get(canon(z), 0)
def extendible(w):
    n = len(w)
    for g0 in (1, 2, 3):
        g = g0; ok = True
        for i in range(n):
            if g == w[i]: ok = False; break
            g = 6 - g - w[i]
        if ok and g == g0: return True
    return False
def admissible(w):
    n = len(w)
    return all(w.count(k) % 2 == n % 2 for k in (1, 2, 3)) and not extendible(w)
def matchings(L):
    if not L: yield []; return
    a = L[0]
    for j in range(1, len(L)):
        for rest in matchings(L[1:j] + L[j+1:]):
            yield [(a, L[j])] + rest

def protected(n, Q, P, lab):
    act = [i for i in range(n) if i not in Q]
    # N: perfect matchings of active positions by edges (i,i+1) of C0; edge index i means v_i v_{i+1}
    def Ns(rem, chosen):
        if not rem:
            yield list(chosen); return
        a = min(rem)
        for e in ((a - 1) % n, a):           # edge e joins e, e+1
            x, y = e, (e + 1) % n
            if x in rem and y in rem and x != y:
                yield from Ns(rem - {x, y}, chosen + [e])
    seenN = set()
    for N in Ns(frozenset(act), []):
        N = frozenset(N)
        if N in seenN: continue
        seenN.add(N)
        # build R(N)
        adj = {i: [] for i in range(n)}
        def add(a, b, tag):
            adj[a].append((b, tag)); adj[b].append((a, tag))
        for e in range(n):
            if e not in N: add(e, (e + 1) % n, ('c', e))
        for k, ((a, b), l) in enumerate(zip(P, lab)):
            if l: add(a, b, ('o', k))
            else:
                x = n + k; adj[x] = []
                add(a, x, ('e', k, 0)); add(x, b, ('e', k, 1))
        if any(len(v) != 2 for v in adj.values()): return None  # cannot happen
        # circuits as cyclic lists of (vertex, edge tag to next)
        seen = set(); circs = []
        for v0 in adj:
            if v0 in seen: continue
            cyc = []; v = v0; prevtag = None
            while True:
                seen.add(v)
                (b1, t1), (b2, t2) = adj[v]
                nb, tg = (b1, t1) if t1 != prevtag else (b2, t2)
                cyc.append((v, tg)); prevtag = tg; v = nb
                if v == v0: break
            circs.append(cyc)
        odd = [c for c in circs if len(c) % 2]; even = [c for c in circs if len(c) % 2 == 0]
        if len(odd) != 2: continue
        def odd_signings(c):
            L = len(c)
            for a in range(L):                 # agreement on edge c[a] -> c[a+1]
                for s0 in (1, -1):
                    sg = {}
                    # start right after the agreement: vertices c[a+1], ..., c[a] alternate
                    for t in range(L):
                        sg[c[(a + 1 + t) % L][0]] = s0 * (1 if t % 2 == 0 else -1)
                    yield sg, c[a][1], (c[a][0], c[(a + 1) % L][0])
        for ev in itertools.product((1, -1), repeat=len(even)):
            base = {}
            for c, s0 in zip(even, ev):
                for t, (v, _) in enumerate(c): base[v] = s0 * (1 if t % 2 == 0 else -1)
            okS = {1: False, -1: False}
            for sg1, tag1, ends1 in odd_signings(odd[0]):
                for sg2, tag2, ends2 in odd_signings(odd[1]):
                    sg = dict(base); sg.update(sg1); sg.update(sg2)
                    for tag in (tag1, tag2):
                        if tag[0] != 'c': continue
                        i = tag[1]; j = (i + 1) % n
                        if i in Q or j in Q: continue
                        s = sg[i]
                        if sg[j] == s and sg[(i - 1) % n] == -s and sg[(j + 1) % n] == -s:
                            okS[s] = True
            if okS[1] and okS[-1]: return True
    return False

def direct(n, Q, P, lab):
    Ql = sorted(Q)
    dist = lambda i, j: min((i - j) % n, (j - i) % n)
    cand = [(i, j) for i in Ql for j in Ql if i < j and dist(i, j) >= 4]
    def chordsets(idx, cur):
        if idx == len(cand): yield list(cur); return
        yield from chordsets(idx + 1, cur)
        i, j = cand[idx]
        for (k, l) in cur:
            if len({i, j, k, l}) < 4: return
            if dist(i, k) + dist(j, l) < 3 or dist(i, l) + dist(j, k) < 3: return
        yield from chordsets(idx + 1, cur + [(i, j)])
    m = len(P)
    for J in chordsets(0, []):
        mate = {}
        for i, j in J: mate[i] = j; mate[j] = i
        free = [i for i in Ql if i not in mate]
        # for every xi: the set of sign vectors on `free` for which some eta works
        good = {}
        for xi in itertools.product((1, -1), repeat=m):
            eta0 = [None] * n
            for (a, b), l, x in zip(P, lab, xi):
                eta0[a] = x; eta0[b] = -x if l else x
            G = set()
            for tv in itertools.product((1, -1), repeat=len(free)):
                tmap = dict(zip(free, tv)); found = False
                for mv in itertools.product((1, -1), repeat=len(Ql)):
                    eta = list(eta0)
                    for q, x in zip(Ql, mv): eta[q] = x
                    if sum(eta[i] for i in range(n) if i not in Q) != 2 * sum(eta): continue
                    ok = True
                    for i in range(n):
                        cnt = (eta[(i - 1) % n] == eta[i]) + (eta[(i + 1) % n] == eta[i])
                        if i in Q:
                            ep = eta[mate[i]] if i in mate else tmap[i]
                            cnt += (ep == eta[i])
                        if cnt > 1: ok = False; break
                    if ok: found = True; break
                if found: G.add(tv)
            good[xi] = G
        funcs = [('c', 1), ('c', -1)] + [(k, s) for k in range(m) for s in (1, -1)]
        for t in itertools.product(funcs, repeat=len(free)):
            if not any(tuple((f[1] if f[0] == 'c' else f[1] * xi[f[0]]) for f in t) in good[xi]
                       for xi in good):
                return False
    return True

for n in (5, 6, 8, 9):
    adm = set(w for w in itertools.product((1, 2, 3), repeat=n) if admissible(w))
    classes = set(); res = []
    for Qm in range(1 << n):
        act = [i for i in range(n) if not Qm >> i & 1]
        if len(act) % 2: continue
        Q = frozenset(i for i in range(n) if Qm >> i & 1)
        for P in matchings(act):
            for lab in itertools.product((0, 1), repeat=len(P)):
                best = None
                for r in range(n):
                    for refl in (1, -1):
                        f = lambda i: (refl * i + r) % n
                        key = (tuple(sorted(f(i) for i in Q)),
                               tuple(sorted((min(f(a), f(b)), max(f(a), f(b)), l) for (a, b), l in zip(P, lab))))
                        if best is None or key < best: best = key
                if best in classes: continue
                classes.add(best)
                tot = 0; goodp = True
                for bits in itertools.product((1, 2), repeat=len(P)):
                    w = [3] * n
                    for (a, b), l, x in zip(P, lab, bits):
                        w[a] = x; w[b] = x if l else 3 - x
                    w = tuple(w)
                    if w not in adm: goodp = False; break
                    tot += omega(w)
                if goodp and tot > 0:
                    pr = protected(n, Q, P, lab)
                    dr = direct(n, Q, P, lab)
                    res.append((pr, dr))
    print(n, 'positive', len(res), 'protected', sum(1 for p, d in res if p),
          'direct not protected', sum(1 for p, d in res if d and not p),
          'both', sum(1 for p, d in res if d and p),
          'neither', sum(1 for p, d in res if not d and not p), flush=True)
