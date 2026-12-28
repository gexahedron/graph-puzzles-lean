"""Lemma 6.8(i), and the number of positive patterns used in Lemma 6.8(ii).

Input: weights.txt, the integers omega(z) of Table 1, one word and its value per line.
For n = 5, 6, 8, 9 the program prints the number of admissible words, the least value of
the sum in (i), the number of patterns up to rotation and reflection, and the number of
positive ones among them."""
import itertools
W = {}
for line in open('weights.txt'):
    word, value = line.split()
    W[tuple(int(c) for c in word)] = int(value)
print('table entries', len(W), {n: sum(1 for k in W if len(k) == n) for n in (5, 6, 8, 9)})
def canon(w):
    n = len(w); best = None
    sw = {1: 2, 2: 1, 3: 3}
    for ww in (w, tuple(sw[x] for x in w)):
        for r in range(n):
            a = ww[r:] + ww[:r]
            for b in (a, a[::-1]):
                if best is None or b < best: best = b
    return best
CW = {}
for k, v in W.items():
    c = canon(k)
    assert c not in CW, ('equivalent listed words', k)
    CW[c] = v
def omega(z): return CW.get(canon(z), 0)
def extendible(w):
    n = len(w)
    for g0 in (1, 2, 3):          # colour of edge v_{n-1}v_0
        g = g0; ok = True
        for i in range(n):        # edge v_i v_{i+1} determined by previous edge and w_i
            if g == w[i]: ok = False; break
            g = 6 - g - w[i]
        if ok and g == g0: return True
    return False
def admissible(w):
    n = len(w)
    return all(w.count(k) % 2 == n % 2 for k in (1, 2, 3)) and not extendible(w)
def relabel(w, k):
    others = [x for x in (1, 2, 3) if x != k]
    mp = {k: 3, others[0]: 1, others[1]: 2}
    return tuple(mp[x] for x in w)
def matchings(L):
    if not L: yield []; return
    a = L[0]
    for j in range(1, len(L)):
        for rest in matchings(L[1:j] + L[j+1:]):
            yield [(a, L[j])] + rest
for n in (5, 6, 8, 9):
    adm = set(w for w in itertools.product((1, 2, 3), repeat=n) if admissible(w))
    sums = [sum(omega(relabel(w, k)) for k in (1, 2, 3)) for w in adm]
    # patterns
    classes = set(); npos = 0
    for Qm in range(1 << n):
        act = [i for i in range(n) if not Qm >> i & 1]
        if len(act) % 2: continue
        for P in matchings(act):
            for lab in itertools.product((0, 1), repeat=len(P)):   # 1 = odd
                # canonical form of pattern under dihedral group
                best = None
                for r in range(n):
                    for refl in (1, -1):
                        f = lambda i: (refl * i + r) % n
                        q = tuple(sorted(f(i) for i in range(n) if Qm >> i & 1))
                        pp = tuple(sorted((min(f(a), f(b)), max(f(a), f(b)), l) for (a, b), l in zip(P, lab)))
                        key = (q, pp)
                        if best is None or key < best: best = key
                if best in classes: continue
                classes.add(best)
                tot = 0; good = True
                for bits in itertools.product((1, 2), repeat=len(P)):
                    w = [3] * n
                    for (a, b), l, x in zip(P, lab, bits):
                        w[a] = x; w[b] = x if l else 3 - x
                    w = tuple(w)
                    if w not in adm: good = False; break
                    tot += omega(w)
                if good and tot > 0: npos += 1
    print(n, 'admissible', len(adm), 'least sum', min(sums), 'pattern classes', len(classes), 'positive', npos)
