"""Replay the two five-cut tables in the proof. Only the standard library is needed.

An odd row is row 0. Terminal i<4 is at an end of row i//2.
Signs are bits. Differences of bits are taken modulo two.
The tests deliberately ignore correlations between the orders used for
different omitted terminals, so the resulting table gives necessary conditions.
"""
if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all checks are enabled.")

from itertools import combinations, product

V = frozenset(range(5))
edges = tuple(combinations(range(5), 2))
columns = ("001", "010", "011", "100", "110")  # J,p,r
rows = {
    # Two lines per column, one for each parity of the mate of i.
    "001": ("2 23 0 1",      "23 3 03/13 02/12"),
    "010": ("1 34 4 4",      "24 0 - -"),
    "011": ("13 4 04/14 04/14", "4 02 1 0"),
    "100": ("- 4 4 1",       "3 03/34 34 04"),
    "110": ("2 02/24 03 24", "- 0 1 2"),
}
# P and Q have fixed pairs 24,34 and 04,14 respectively. Only the other
# pairs are displayed here. The triangle's Q column is not used.
wanted = {
    "23":              ("any",              "- **** - - -"),
    "02.03":           ("01/01.12.13.23",   "- - - **01 -"),
    "12.13":           ("01/01.02.03.23",   "- - - - -"),
    "01.02.13":        ("03.12.23",         "0100 01** - 0100 -"),
    "01.03.12":        ("02.13.23",         "- 01** 01** - -"),
    "02.03.23":        ("01",               "- - - - -"),
    "12.13.23":        ("01",               "- - - - -"),
    "01.02.12.23":     ("03.13",            "- 01** - - **1*"),
    "01.03.13.23":     ("02.12",            "- 01** - *1*0 -"),
    "02.03.12.13":     ("01",               "**00 - - - -"),
    "02.03.12.13.23":  ("01",               "**00 - - - -"),
}

def word(values):
    return "".join(map(str, values))

def neighbours(P, i):
    return {a + b - i for a, b in P if i in (a, b)}

def names(P):
    return ".".join(word(e) for e in sorted(P) if 4 not in e)

def possibilities():
    pals = []
    for mask in range(1024):
        P = frozenset(e for k, e in enumerate(edges) if mask & (1 << k))
        if all(len(neighbours(P, i)) != 1 for i in V):
            pals.append(P)
    for P in pals:
        if {(2, 4), (3, 4)} <= P:
            for Q in pals:
                if not P & Q and {(0, 4), (1, 4)} <= Q:
                    yield P, Q

def minority(t, i):
    kept = V - {i}
    return frozenset(x for x in kept if all(t[x] != t[y] for y in kept - {x}))

def local(J, p, r, i, h, first, moves):
    """Four active stubs, omitting i. Return possible minority positions.

    Represent the two interior starts (mate of i, and 4) at separated positions
    of the prescribed parities. Only parity and their relative order matter.
    If they touch and the chosen step joins them, the extra spoke constraint
    in the calculation may be discarded, as explained in the text.
    """
    g, side = divmod(i, 2)
    mate = (1 - g, (6 if first else 14) + h)
    t = (J, (14 if first else 6) + p)
    ends = [(0, 0), (0, 26), (1, 0), (1, 27), t]
    breaks = set()
    for start, direction in moves:
        row, x = mate if start == i else t
        breaks.add((row, min(x, x + direction)))
    out = set()
    for phase in (0, 1):
        def sign(u):
            row, pos = u
            return (pos + row * phase + sum(z == row and x < pos for z, x in breaks)) % 2

        if sign(mate) == sign(ends[i]):
            continue
        for start, direction in moves:
            row, pos = mate if start == i else t
            # The old opposite copy is either at the left / right end or
            # beyond the entire row. Directed steps on row z have parity 1-z.
            after = start == 4 or side == 1
            old = r if start == 4 else (g * side)
            wrap = int(after == (direction == 1))
            new = (old + (1 - row) + wrap) % 2
            # All the breaks of a trial are on a single row.
            if sign((row, pos + direction)) == ((1 - row) * phase + new) % 2:
                break
        else:
            out.update(minority([sign(u) for u in ends], i))
    return frozenset(out)

def alternatives(key, h, i):
    J, p, r = map(int, key)
    sets = set()
    trials = [()] + [((x, d),) for x in (i, 4) for d in (-1, 1)]
    for first in (False, True):
        D = frozenset.union(*(local(J, p, r, i, h, first, m) for m in trials))
        sets.add(D)
    return {D for D in sets if not any(E < D for E in sets)}

def describe(sets):
    return "/".join(sorted(word(sorted(z)) or "-" for z in sets))

def survive(N, D):
    # For every singleton pair i,j, at least one potential partner k
    # must keep every minority we can build inside the pair j,k.
    return all(any(D <= {j, k} for k in N - {j}) for j in N)

def partial(P, key):
    pattern = ""
    for i in range(4):
        N = neighbours(P, i)
        allowed = [h for h in range(2) if any(survive(N, D)
                   for D in alternatives(key, h, i))]
        if not allowed:
            return "-"
        pattern += "*" if len(allowed) == 2 else str(allowed[0])
    return pattern

def no_step(P, J, H, four):
    """Check all zero-move tests at this orientation.

    A pair in P can supply just its two active stubs. In four-stub mode
    we also test all possible partners of the path of odd order.
    """
    a, b, c, d, p, r = H
    for phase in range(2):
        ends = (0, 0, phase, 1 - phase, p ^ (J * phase))
        mates = (a ^ phase, b ^ phase, c, d)
        ok = {i for i in range(4) if ends[i] != mates[i]}
        for i, j in P:
            if j < 4 and V - {4, i, j} <= ok and ends[i] == ends[j]:
                return False
        if four and any(not survive(neighbours(P, i), minority(ends, i)) for i in ok):
            return False
    return True

def run():
    print("Minority table, rows h = 0 and h = 1")
    for key in columns:
        line = tuple(" ".join(describe(alternatives(key, h, i)) for i in range(4))
                     for h in range(2))
        assert rows[key] == line, (key, line)
        print(key, *line, sep="   ")
    allpairs = list(possibilities())
    assert len(allpairs) == 19
    ps = sorted({P for P, Q in allpairs}, key=lambda p: (len(p), names(p)))
    assert set(map(names, ps)) == set(wanted)
    print("Disjoint palettes:", len(allpairs), "pairs,", len(ps), "possible P")
    for P in ps:
        qs = "/".join(sorted(names(Q) for R, Q in allpairs if P == R))
        row = " ".join(partial(P, key) for key in columns)
        qwant, rowwant = wanted[names(P)]
        assert qwant == qs or qwant == "any" and len(qs.split("/")) == 7
        assert row == rowwant
        print(names(P), qs, row, sep="   ")
    swap = (3, 2, 0, 1, 4)
    left = set()
    for P, Q in allpairs:
        T = frozenset(
            tuple(sorted((swap.index(i), swap.index(j)))) for i, j in Q)
        for key in columns:
            J, p, r = map(int, key)
            w = partial(P, key)
            if w == "-":
                continue
            for bits in product(range(2), repeat=4):
                if any(s != "*" and int(s) != h for s, h in zip(w, bits)):
                    continue
                a, b, c, d = bits
                H = (a, b, c, d, p, r)
                reverse = (d, 1 - c, a, 1 - b, r, p ^ J)
                if no_step(P, J, H, False) and no_step(T, J, reverse, True):
                    left.add((names(P), key, word(bits)))
    assert {l for l in left if l[0] != "23"} == {
        ("01.03.12", "011", "0100"), ("02.03", "100", "0101"),
        ("02.03", "100", "1101")}
    assert {key for name, key, bits in left if name == "23"} == {"010"}
    # Five-cycle exception. If the mate of 2 precedes 4, move both
    # outwards. Otherwise the predecessor step at 2 alone works.
    assert 3 in local(0, 1, 1, 2, 0, True, ((2, -1), (4, 1)))
    assert 0 in local(0, 1, 1, 2, 0, False, ((2, -1),))
    print("After the last two-move check, only the stated triangle and square remain.")

if __name__ == "__main__":
    run()
