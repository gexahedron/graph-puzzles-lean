"""The enumerations in the proof of Lemma 3.1, written from the text of the proof:
the pairs of orders on a cycle of length 5 or 7, the places of a further label,
the words, and the arrangements given by five words."""
from itertools import permutations, combinations, product


def cyc_agree(A, B, x, y, z):
    """Do the cyclic orders A, B induce the same cyclic order on x, y, z?"""
    def cw(L):
        i, j, k = L.index(x), L.index(y), L.index(z)
        return ((j - i) % len(L)) < ((k - i) % len(L))
    return cw(A) == cw(B)


def small_cycles(m):
    """All pairs of orders of Z_m (both cut at 0) for which the triple rule holds
    with the agreement graph equal to the cycle i ~ i+1."""
    V = list(range(m))
    adj = lambda i, j: (i - j) % m in (1, m - 1)
    out = []
    for ta in permutations(V[1:]):
        A = (0,) + ta
        for tb in permutations(V[1:]):
            B = (0,) + tb
            if all(cyc_agree(A, B, x, y, z) == ((adj(x, y) + adj(x, z) + adj(y, z)) % 2 == 1)
                   for x, y, z in combinations(V, 3)):
                out.append((A, B))
    return out


def step(m, s):
    return tuple(s * i % m for i in range(m))


def attachments(m, sa, sb):
    """A further label t just after 0 on the first order; every second-order gap;
    every subset of C without two consecutive members as neighbourhood."""
    A0, B0 = step(m, sa), step(m, sb)
    adj = lambda i, j: (i - j) % m in (1, m - 1)
    res = []
    A = A0[:1] + ('t',) + A0[1:]
    for g in range(m):
        B = B0[:g + 1] + ('t',) + B0[g + 1:]
        for mask in range(1 << m):
            S = [i for i in range(m) if mask >> i & 1]
            if any(adj(i, j) for i, j in combinations(S, 2)):
                continue
            ok = True
            for i, j in combinations(range(m), 2):
                e = adj(i, j) + (i in S) + (j in S)
                if cyc_agree(A, B, 't', i, j) != (e % 2 == 1):
                    ok = False
                    break
            if ok:
                res.append((B0[g], tuple(S)))
    return sorted(res)


def words():
    """Words over a,b,c starting with a: no equal neighbours; and never two last
    letters whose previous last occurrences are neighbours."""
    cur = ['a']
    counts = []
    endb = []
    while cur:
        nxt = []
        for w in cur:
            if w.endswith('b'):
                endb.append(w)
            for x in 'abc':
                if x == w[-1]:
                    continue
                v = w + x
                # last two letters of v are w[-1], x at positions len(w)-1, len(w)
                i = v.rfind(v[-2], 0, len(v) - 2)
                j = v.rfind(v[-1], 0, len(v) - 1)
                if i >= 0 and j >= 0 and abs(i - j) == 1:
                    continue
                nxt.append(v)
        counts.append(len(nxt))
        cur = nxt
    return counts, sorted(endb)


def build(U):
    """Rows for five words U[0..4]; word i is the closed first-row gap from i to i+1."""
    A = []
    inner = {}  # (gap, index) for all positions except the shared last letter
    for i, u in enumerate(U):
        for h in range(len(u) - 1):
            A.append((i, h))
    X = {}
    Y = {}
    for i in range(5):
        prev = (i - 1) % 5
        xs = [(prev, h) for h in range(1, len(U[prev]) - 1) if U[prev][h] == 'b']
        xs += [(i, 0)]
        xs += [(i, h) for h in range(1, len(U[i]) - 1) if U[i][h] == 'a']
        X[i] = xs
    for i in range(5):
        # Y_{i+1} lies in the first-row gap i+3
        g = (i + 3) % 5
        Y[(i + 1) % 5] = [(g, h) for h in range(1, len(U[g]) - 1) if U[g][h] == 'c']
    B = []
    for i in (0, 2, 4, 1, 3):
        B += list(reversed(X[i]))
        B += list(reversed(Y[(i + 1) % 5]))
    assert sorted(A) == sorted(B) and len(set(A)) == len(A)
    return A, B


def has_square(A, B):
    n = len(A)
    pa = {x: i for i, x in enumerate(A)}
    pb = {x: i for i, x in enumerate(B)}
    alink = lambda x, y: (pa[x] - pa[y]) % n in (1, n - 1)
    blink = lambda x, y: (pb[x] - pb[y]) % n in (1, n - 1)
    for w in A:
        for x in (A[(pa[w] + 1) % n], A[(pa[w] - 1) % n]):
            for y in (B[(pb[x] + 1) % n], B[(pb[x] - 1) % n]):
                if y in (w, x):
                    continue
                for z in (A[(pa[y] + 1) % n], A[(pa[y] - 1) % n]):
                    if z in (w, x, y):
                        continue
                    if blink(z, w):
                        return True
    return False


def common_link(A, B):
    n = len(A)
    pb = {x: i for i, x in enumerate(B)}
    return any((pb[A[i]] - pb[A[(i + 1) % n]]) % n in (1, n - 1) for i in range(n))


def agreement(A, B):
    n = len(A)
    pa = {x: i for i, x in enumerate(A)}
    pb = {x: i for i, x in enumerate(B)}
    return {(x, y) for x in A for y in A if x != y and ((pa[y] - pa[x]) % n) % 2 == ((pb[y] - pb[x]) % n) % 2}


if __name__ == '__main__':
    for m, (sa, sb) in ((5, (1, 2)), (7, (2, 4))):
        pairs = small_cycles(m)
        expect = {(step(m, d * x), step(m, d * y)) for d in (1, -1) for x, y in ((sa, sb), (sb, sa))}
        print('m', m, 'pairs of orders', len(pairs), 'equal to the four images:', set(pairs) == expect)
        print('  attachments after 0:', attachments(m, sa, sb))
    counts, endb = words()
    print('word counts for lengths 2..:', counts)
    print('words ending in b:', endb)
    W = endb
    odd = even = bad = 0
    tri_free_odd = 0
    for U in product(W, repeat=5):
        if any(U[i:] + U[:i] < U for i in range(1, 5)):
            continue
        A, B = build(U)
        if len(A) % 2 == 0:
            even += 1
            continue
        odd += 1
        if not has_square(A, B) and not common_link(A, B):
            bad += 1
    print('necklaces: even', even, 'odd', odd, 'odd without square and common link', bad)
