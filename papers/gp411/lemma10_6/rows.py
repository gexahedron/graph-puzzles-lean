"""Lemma 10.6: the rows of terms for a first star of type I, J or K.

No input. The program runs through all rows of the ten local tables and tests the
assertions (i)-(vii). It prints the number of tables, the number of rows, the number of rows
with equality in (i), the numbers of rows that satisfy the hypotheses of (iii), (iv), (vi)
and (vii), and the number of violations, which is zero."""
import itertools
from fractions import Fraction as Fr
def tau_pin(j): return -1 if j % 2 == 0 else 1
tables = []
for hp in (False, True):          # positive hub is the pin 1
    for hn in (False, True):      # negative hub is the pin 2
        for partner in (4, 5):    # pin on the base path of 0
            tables.append(('I', hp, hn, partner))
tables += [('J', False, False, None), ('K', False, False, None)]
nrows = 0; eq1 = 0; cnt = {'iii': 0, 'iv': 0, 'vi': 0, 'vii': 0}; bad = []
for typ, hp, hn, partner in tables:
    # objects with membership bits beyond pins 0..5 and arms A0,A1,A2
    extra = []            # names of further vertices
    hubs = []             # (name or pin index, sign, is_pin)
    if typ == 'I':
        hubs.append((1 if hp else 'H+', 1, hp)); hubs.append((2 if hn else 'H-', -1, hn))
        outside = [0, 3, 4, 5]; walls = []
        paths = [(0, partner), (3, 9 - partner)]
    elif typ == 'J':
        hubs.append(('H', 1, False)); outside = [0, 2]; walls = []; paths = [(0, 2)]
    else:
        hubs.append(('H', -1, False)); outside = [0, 3]; walls = ['w1', 'w2']
        paths = [(0, 'w1'), (3, 'w2')]
    extra = [h[0] for h in hubs if not h[2]] + walls
    names = list(range(6)) + ['A0', 'A1', 'A2'] + extra
    def sign(v):
        if isinstance(v, int): return tau_pin(v)
        if v in ('w1', 'w2'): return 1
        for h in hubs:
            if h[0] == v: return h[1]
    for bits in itertools.product((0, 1), repeat=len(names)):
        X = {n for n, b in zip(names, bits) if b}
        for p in range(6):
            for t in (1, -1):
                for eps in (1, -1):
                    nrows += 1
                    corb = Fr(0)
                    for (hname, hs, ispin) in hubs:
                        if hname in X: corb += eps * hs
                    for v in outside + walls:
                        if v in X: corb += Fr(eps * sign(v), 2)
                    omega = 1 if walls and (('w1' in X) != ('w2' in X)) else 0
                    nu = sum(1 for a, b in paths if (a in X) != (b in X))
                    rows = 0
                    for r in range(3):
                        i_a = (2 * r in X) + (2 * r + 1 in X)
                        sg = tau_pin(p) if p // 2 == r else t
                        rows += i_a if ('A%d' % r) not in X else 3 - i_a - eps * sg
                    Delta = (1 if eps * t == -1 else 0) - eps * tau_pin(p) * (1 if p in X else 0)
                    R = corb - omega - rows + Delta
                    hubrow = (not any(v in X for v in outside + walls)) and \
                        any((h[0] in X) and (not h[2]) and eps * h[1] == 1 for h in hubs)
                    # (i)
                    if R > 2 + Fr(nu, 2): bad.append(('i', typ))
                    if R == 2 + Fr(nu, 2):
                        eq1 += 1
                        if not hubrow: bad.append(('i-eq', typ))
                    # (ii)
                    if typ == 'K':
                        for w in walls:
                            if ('H' in X) != (w in X):
                                inX = 'H' if 'H' in X else w
                                if eps * sign(inX) == -1 and R > Fr(nu, 2): bad.append(('ii',))
                    lam = 2 * (R - 1)
                    if not (lam >= nu and (lam >= 2 or not hubrow)): continue
                    cnt['iii'] += 1
                    special = [h[0] for h in hubs] + walls
                    ok = lam <= 2 and omega == 0
                    ok = ok and not any(v in X and eps * sign(v) == -1 for v in special)
                    if eps * t == 1:
                        ok = ok and all(v in X for v in special if eps * sign(v) == 1)
                    if not ok: bad.append(('iii', typ, bits, p, t, eps))
                    ms = [k for k in range(1, int(lam) + 1) if k % 2 == nu % 2] if lam >= 1 else []
                    if not ms: continue
                    m = max(ms)
                    cnt['iv'] += 1
                    armsin = [('A%d' % r) in X for r in range(3)]
                    cutedges = []   # (arm index or 'c', other)
                    for r in range(3):
                        if armsin[r]: cutedges.append(('b', 'A%d' % r))
                        for q in (2 * r, 2 * r + 1):
                            if (q in X) != armsin[r]: cutedges.append(('A%d' % r, q))
                    c = len(cutedges)
                    ends = [x for e in cutedges for x in e]
                    matching = len(ends) == len(set(ends))
                    i = sum(1 for q in range(6) if tau_pin(q) == tau_pin(p) and q in X)
                    if i > 2: bad.append(('iv-a',))
                    if i >= 1 and not (lam == 1 or (i == 1 and p in X and eps * tau_pin(p) == -1)):
                        bad.append(('iv-b',))
                    if not matching: continue
                    cnt['vi'] += 1
                    if i == 0 and c + m > 2: bad.append(('v',))
                    if c + m > 3: bad.append(('vi',))
                    if c + m == 3:
                        cnt['vii'] += 1
                        sib = p ^ 1
                        ishub = any(h[0] == p for h in hubs)
                        if not (p in X and sib not in X and eps * tau_pin(p) == -1
                                and p not in outside and not ishub): bad.append(('vii-a',))
                        if m == 2:
                            if not (eps * t == -1 and all(h[0] in X for h in hubs if eps * h[1] == 1)):
                                bad.append(('vii-b',))
print('tables', len(tables), 'rows', nrows, 'equality in (i)', eq1, cnt, 'violations', len(bad), bad[:5])
