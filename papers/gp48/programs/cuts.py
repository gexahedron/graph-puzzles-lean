"""The three edge cuts of Section 7.
Brute force: all proper 3-edge-colourings of the part K with its pendant edges
give the set of boundary words; the exterior words are derived from the
alternating colouring and the stated two-colour exchanges."""
from itertools import product, combinations

A = [0, 1, 2, 3, 4, 5, 6, 7, 8]
B = [0, 6, 1, 8, 3, 7, 5, 2, 4]
ROW = {'A': A, 'B': B}

# edges of the bare graph: links (row, j) for j = 1..9 joining the j-th and (j+1)-th anchor; spokes
def link_ends(r, j):
    L = ROW[r]
    return ((r, L[j - 1]), (r, L[j % 9]))


EDGES = {}
for r in 'AB':
    for j in range(1, 10):
        EDGES[r + str(j)] = link_ends(r, j)
for i in range(9):
    EDGES['S' + str(i)] = (('A', i), ('B', i))


def normal(w):
    seen = []
    for c in w:
        if c not in seen:
            seen.append(c)
    return ''.join(str(seen.index(c)) for c in w)


def k_words(K, ports):
    """Normalised boundary words of proper colourings of G[K] with pendant edges."""
    inner = [e for e, (u, v) in EDGES.items() if u in K and v in K]
    cut = [e for e, (u, v) in EDGES.items() if (u in K) != (v in K)]
    assert sorted(cut) == sorted(ports), (sorted(cut), sorted(ports))
    es = inner + ports
    inc = {v: [e for e in es if v in EDGES[e]] for v in K}
    assert all(len(x) == 3 for x in inc.values())
    words = set()
    col = {}

    def rec(i):
        if i == len(es):
            words.add(normal([col[e] for e in ports]))
            return
        e = es[i]
        for c in (0, 1, 2):
            ok = True
            for v in EDGES[e]:
                if v in K and any(col.get(f) == c for f in inc[v] if f != e):
                    ok = False
            if ok:
                col[e] = c
                rec(i + 1)
                del col[e]

    rec(0)
    return words


def exterior_trial(K, ports, occA, occB):
    """Terminal colours of the alternating exterior colouring: spokes 2, and on
    each rim segment through X the two terminal colours agree iff the number of
    inner slots is even.  Returns the pairs of terminals that must agree/differ."""
    rel = []
    for r in 'AB':
        L = ROW[r]
        n = 9
        ks = [i for i in range(n) if (r, L[i]) in K]
        assert ks
        for idx, i in enumerate(ks):
            j = ks[(idx + 1) % len(ks)]
            d = (j - i) % n or n
            if d == 1:
                # the link between them must not be a permitted (possibly occupied) gap
                assert (i + 1) not in (occA if r == 'A' else occB), (r, i + 1)
                continue
            # segment through X from position i to position j; inner anchors d-1
            first = r + str(i + 1)
            last = r + str((j - 1) % n + 1)
            rel.append((first, last, (d - 1) % 2 == 0))
    return rel


def switches(w, pair, chosen):
    poss = [i for i, c in enumerate(w) if c in pair]
    assert set(chosen) <= set(poss) and 2 * len(chosen) > len(poss) and len(poss) % 2 == 0
    out = []
    for i, j in combinations(sorted(chosen), 2):
        v = list(w)
        for t in (i, j):
            v[t] = pair[1] if v[t] == pair[0] else pair[0]
        out.append(normal(v))
    return out


def case(name, occA, occB, KA, KB, ports, trial):
    K = {('A', int(c)) for c in KA} | {('B', int(c)) for c in KB}
    rel = exterior_trial(K, ports, [int(c) for c in occA], [int(c) for c in occB])
    t = dict(zip(ports, trial))
    for p in ports:
        if p[0] == 'S':
            assert t[p] == '2'
    for a, b, same in rel:
        assert t[a] in '01' and t[b] in '01' and (t[a] == t[b]) == same, (a, b, same)
    assert len(rel) * 2 + sum(p[0] == 'S' for p in ports) == len(ports)
    W = k_words(K, ports)
    w0 = normal(trial)
    if len(ports) == 6:
        assert w0 == '001221'
        s1 = switches(w0, '02', [0, 1, 3])
        assert s1[0] == '001001'  # pair 01
        leaves = s1[1:] + switches('001001', '01', [0, 1, 2, 4])
    else:
        assert w0 == '0122112'
        leaves = switches(w0, '01', [0, 1, 4])
    print(name, 'K-words', len(W), 'trial', w0, 'leaves', leaves, 'all extend:', all(x in W for x in leaves),
          'trial itself extends:', w0 in W)
    return all(x in W for x in leaves)



# The spoke colourings printed in the two tables of Section 7.
def check(KA,KB,ports,word,spokes):
    K={('A',int(c)) for c in KA}|{('B',int(c)) for c in KB}
    inner=[e for e,(u,v) in EDGES.items() if u in K and v in K]
    es=inner+ports
    inc={v:[e for e in es if v in EDGES[e]] for v in K}
    # all proper colourings of K whose port word normalises to `word` and whose spokes match `spokes` up to the same renaming
    found=False
    col={}
    def rec(i):
        nonlocal found
        if found: return
        if i==len(es):
            w=[col[e] for e in ports]
            seen=[]
            for c in w:
                if c not in seen: seen.append(c)
            # extend renaming to colours not on ports in the unique way if two seen
            if len(seen)==2: seen.append(({0,1,2}-set(seen)).pop())
            if len(seen)==1: return
            ren={c:i for i,c in enumerate(seen)}
            if ''.join(str(ren[c]) for c in w)!=word: return
            s=''
            for lab in range(9):
                e='S%d'%lab
                s+= str(ren[col[e]]) if e in col else '.'
            if s==spokes: found=True
            return
        e=es[i]
        for c in (0,1,2):
            if all(col.get(f)!=c for v in EDGES[e] if v in K for f in inc[v] if f!=e):
                col[e]=c; rec(i+1); del col[e]
    rec(0)
    return found


if __name__ == '__main__':
    ok = True
    ok &= case('1289/23489', '1289', '23489', '234567', '2357', 'S4 S6 B8 B4 A8 A2'.split(), '220110')
    ok &= case('13456/6789', '13456', '6789', '0678', '013678', 'S1 S3 A1 A6 B6 B9'.split(), '220110')
    ok &= case('789/256', '789', '256', '012345', '0123458', 'S8 A6 A9 B1 B2 B5 B6'.split(), '2011001')
    print('cuts:', 'ALL OK' if ok else 'FAILURE')
    T1='S4 S6 B8 B4 A8 A2'.split(); T2='S1 S3 A1 A6 B6 B9'.split(); T3='S8 A6 A9 B1 B2 B5 B6'.split()
    rows=[('012102','..000211.','10.1..211'),('012012','..110210.','10.1..201'),('000110','..100000.','10.0..000'),
    ('011110','..200210.','20.1..002'),('010100','..100111.','10.1..011'),('010001','..210211.','20.1..112'),
    ('011011','..220110.','20.1..102'),('000011','..220000.','20.0..200')]
    ok=True
    for w,s1,s2 in rows:
        a=check('234567','2357',T1,w,s1); b=check('0678','013678',T2,w,s2); ok&=a and b
        print(w,s1,a,s2,b)
    for w,s in (('0122002','110210..0'),('0011201','002102..0'),('0011021','012002..0')):
        a=check('012345','0123458',T3,w,s); ok&=a; print(w,s,a)
    print('ALL OK' if ok else 'FAILURE')
