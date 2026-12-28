"""Direct checks of the short cut certificates and of the 15-type table."""
from itertools import combinations

ROWS = {"A": "012345678", "B": "061837524"}
PALETTE = set("012")
SPOKES = ["S" + str(i) for i in range(9)]
GAPS = [r + str(j) for r in ROWS for j in range(1, 10)]
EDGES = SPOKES + GAPS
VERTICES = {r + i for r in ROWS for i in ROWS[r]}


def ends(e):
    r, i = e
    if r == "S":
        return {"A" + i, "B" + i}
    return {r + ROWS[r][int(i) - 1], r + ROWS[r][int(i) % 9]}


def normal(w):
    # Globally rename by order of first appearance.
    q = list(dict.fromkeys(w))
    return "".join(str(q.index(c)) for c in w)


def switches(w, pair, majority):
    chosen = set(majority)
    possible = {i for i, c in enumerate(w) if c in pair}
    assert (
        chosen <= possible
        and len(chosen) * 2 > len(possible)
        and len(possible) % 2 == 0
    )
    assert len(set(pair)) == len(pair) == 2
    translate = dict(zip(pair, reversed(pair)))
    for i, j in combinations(sorted(chosen), 2):
        v = list(w)
        v[i] = translate[v[i]]
        v[j] = translate[v[j]]
        yield normal(v)


def leaves(w):
    if w == "001221":
        z, u, v = switches(w, "02", [0, 1, 3])
        assert z == "001001"
        return [u, v, *switches(z, "01", [0, 1, 2, 4])]
    assert w == "0122112"
    return list(switches(w, "01", [0, 1, 4]))


def verify_side(side, ports, terminal, spokes):
    """Propagate the remaining colour at each vertex, checking every incidence."""
    assignment = dict(zip(ports, terminal, strict=True))
    for e, c in zip(SPOKES, spokes, strict=True):
        if ends(e) & side:
            assert c in PALETTE and assignment.setdefault(e, c) == c
        else:
            assert c == "."
    pending = set(side)
    while pending:
        size = len(pending)
        for v in list(pending):
            local = [e for e in EDGES if v in ends(e)]
            assert len(local) == 3
            unknown = [e for e in local if e not in assignment]
            if len(unknown) > 1:
                continue
            if unknown:
                [new] = PALETTE - {assignment[e] for e in local if e in assignment}
                assignment[unknown[0]] = new
            assert {assignment[e] for e in local} == PALETTE
            pending.remove(v)
        assert len(pending) < size, "path not determined"
    return assignment


def groups(a, b):
    return {"A" + x for x in a} | {"B" + x for x in b}


def check(a, b, h, k, l, ports, trial, certificates):
    bound = groups(a, b)
    core = groups(k, l)
    ext = VERTICES - core
    assert sum(1 << GAPS.index(e) for e in bound) == h
    assert all(not ends(e) <= core for e in bound)
    assert sorted(ports) == sorted(e for e in EDGES if len(ends(e) & core) == 1)
    extspokes = "".join("2" if ends(e) & ext else "." for e in SPOKES)
    even_trial = verify_side(ext, ports, trial, extspokes)
    assert all(even_trial[e] in "01" for e in GAPS if ends(e) & ext)
    outcomes = leaves(normal(trial))
    for w, s in zip(outcomes, certificates, strict=True):
        verify_side(core, ports, w, s)
    print("Gaps", a, b, "mask", h, "trial", trial, "extensions", *outcomes)


def run(tick):
    check(
        "1289",
        "23489",
        204163,
        "234567",
        "2357",
        "S4 S6 B8 B4 A8 A2".split(),
        "220110",
        """..000211. ..110210. ..100000. ..200210.
           ..100111. ..210211. ..220110. ..220000.""".split(),
    )
    check(
        "13456",
        "6789",
        245821,
        "0678",
        "013678",
        "S1 S3 A1 A6 B6 B9".split(),
        "220110",
        """10.1..211 10.1..201 10.0..000 20.1..002
           10.1..011 20.1..112 20.1..102 20.0..200""".split(),
    )
    check(
        "789",
        "256",
        26048,
        "012345",
        "0123458",
        "S8 A6 A9 B1 B2 B5 B6".split(),
        "2011001",
        ["110210..0", "002102..0", "012002..0"],
    )
    tick()
    verify_types()


def verify_types():
    table = {
        "A4": ("p", "P"),
        "A7": ("qde", "Qf"),
        "A8": ("r", "Rjk"),
        "A9": ("sz", "Sy"),
        "B2": ("s", "S"),
        "B5": ("rdj", "Ry"),
        "B6": ("q", "Qek"),
        "B7": ("pz", "Pf"),
    }

    # For symbols return (gap, index within domino). For anchors return the
    # position of the anchor itself in the restricted row.
    def loc(t, x):
        [(j, h)] = [
            (int(r[1]), d)
            for r, row in table.items()
            if r[0] == t
            for d, s in enumerate(row)
            if x in s
        ]
        return j, h

    def parity(t, x):
        if x.isdigit():
            return ROWS[t].index(x) % 2
        i, h = loc(t, x)
        return (i + h) % 2

    def key(t, x):
        if x.isdigit():
            return 2 * ROWS[t].index(x)
        return 2 * loc(t, x)[0] - 1

    def inversions(a, b):
        assert len(a) == len(b) == len(set(a)) and sorted(a) == sorted(b)
        for t, order in zip(ROWS, [a, b]):
            where = [key(t, x) for x in order]
            assert where == sorted(where)
            assert all(i % 2 == parity(t, x) for i, x in enumerate(order))
        v = sum(b.index(x) > b.index(y) for x, y in combinations(a, 2))
        assert v % 2 != (len(a) // 2) % 2
        return v

    def slot(t, x):
        i, h = loc(t, x)
        return 2 * i - 2 + h

    symbols = set("".join(u + v for u, v in table.values()))
    codes = sorted(32 * slot("A", x) + slot("B", x) for x in symbols)
    print("Fifteen types", *codes)
    assert codes == [
        204,
        237,
        392,
        394,
        395,
        427,
        429,
        456,
        488,
        489,
        491,
        514,
        524,
        547,
        553,
    ]
    for small in "pqrs":
        for t in ROWS:
            assert (
                slot(t, small) % 2 == 0 and slot(t, small.upper()) == slot(t, small) + 1
            )
    assert inversions("05f78zy", "08y75zf") == 10
    print("The forbidden seven-label support has 10 inversions.")
