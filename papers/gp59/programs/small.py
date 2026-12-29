"""Small label shores, independent of graph order. Standard Python 3."""
from collections import Counter
from itertools import combinations, product


def parity(d):
    # Forward distance, on a rim of odd length. Arguments here are nonzero.
    return (d + (d < 0)) % 2


def signs(row, x):
    return [1 if i == x or parity(z - row[x]) else -1 for i, z in enumerate(row)]


def intervals(row):
    paths = []
    for i in sorted(range(len(row)), key=row.__getitem__):
        if not paths or row[paths[-1][-1]] + 1 != row[i]:
            paths.append([])
        paths[-1].append(i)
    return paths


def edges(row):
    return [(x, y) for path in intervals(row) for x, y in zip(path, path[1:])]


def coordinates(n, a):
    for cuts in combinations(range(1, n), a - 1):
        stops = (0,) + cuts + (n,)
        sizes = [j - i for i, j in zip(stops, stops[1:])]
        if sizes[0] != max(sizes):
            continue
        for gaps in product((0, 1), repeat=a - 1):
            row = []
            offset = 0
            for length, odd in zip(sizes, gaps + (0,)):
                row.extend(range(offset, offset + length))
                offset += length + 40 + odd
            yield row


def placements(n, a, b, outsider=False):
    for A in coordinates(n, a):
        for row in coordinates(n, b):
            for t in range(n) if outsider else [-1]:
                order = sorted(range(n), key=lambda i: i != t)
                B = [None] * n

                def compatible(i, j):
                    dx, dy = A[i] - A[j], B[i] - B[j]
                    if abs(dx) == 1 and parity(dx * dy) != 1:
                        return False
                    if abs(dy) == 1 and parity(dx * dy) != 0:
                        return False
                    if abs(dx) == abs(dy) == 2:
                        return False
                    if abs(dx) + abs(dy) >= 5:
                        return True
                    # A shortcut is permitted only through the outsider or
                    # with the outsider as one of its ends.
                    return t >= 0 and any(
                        min(C[i], C[j]) <= C[t] <= max(C[i], C[j]) for C in (A, B)
                    )

                def dfs(p, free):
                    if p == n:
                        if (
                            t >= 0
                            and sum(
                                abs(C[j] - C[t]) == 1 for C in (A, B) for j in range(n)
                            )
                            > 2
                        ):
                            return
                        # A single outsider with an internal neighbour on
                        # each rim also satisfies the pentagon exclusion.
                        if (
                            t >= 0
                            and all(any(abs(c[t] - z) == 1 for z in c) for c in (A, B))
                            and any(
                                abs(A[i] - A[j]) + abs(B[i] - B[j]) == 3
                                for i, j in combinations(range(n), 2)
                            )
                        ):
                            return
                        yield tuple(A), tuple(B), t
                        return
                    i = order[p]
                    for y in free:
                        B[i] = y
                        if all(compatible(i, j) for j in order[:p]):
                            yield from dfs(p + 1, free - {y})

                yield from dfs(0, set(row))


def forces(C, D, x, y, u, v, t):
    """Mark xy outside, uv inside. For t < 0 the base is xy."""
    X = [-t * z for z in signs(C, x)]
    Y = signs(D, u)
    if t < 0:
        lo, hi = sorted((D[x], D[y]))
        for i, z in enumerate(D):
            if i not in (x, y) and (lo < z < hi) != (lo < D[u] < hi):
                Y[i] *= -1
    inside = {u, v}
    rules = []
    for row, values, omit in ((C, X, t < 0), (D, Y, False)):
        for i, j in edges(row):
            if omit and {i, j} & {x, y}:
                continue
            for k, l in ((i, j), (j, i)):
                if values[k] < 0 or values[l] > 0:
                    rules.append((k, l))
    while True:
        add = {l for k, l in rules if k in inside} - inside
        if not add:
            return bool(inside & {x, y})
        inside |= add


def closure(A, B):
    for x, y in edges(A):
        X = signs(A, x)
        for u, v in edges(B):
            Y = signs(B, u)
            if X[u] == X[v] == Y[x] == Y[y]:
                t = X[u]
                if forces(A, B, x, y, u, v, t) or forces(B, A, u, v, x, y, t):
                    return True
    return False


def pairings(items):
    if not items:
        yield []
    for k in range(1, len(items)):
        for tail in pairings(items[1:k] + items[k + 1 :]):
            yield [(items[0], items[k])] + tail


def bipartite(n, E):
    adj = [[] for _ in range(n)]
    for i, j in E:
        adj[i].append(j)
        adj[j].append(i)
    color = [0] * n
    for i in range(n):
        if color[i]:
            continue
        color[i] = 1
        queue = [i]
        for u in queue:
            for v in adj[u]:
                if color[v] == color[u]:
                    return False
                if not color[v]:
                    color[v] = -color[u]
                    queue.append(v)
    return True


def matching_check(A, B, t=-1):
    """Return a sufficient exterior prescription, or None."""
    n = len(A)
    E = {(i, i + n) for i in range(n)}
    ports, options = [], []
    for shift, C in ((0, A), (n, B)):
        E.update((x + shift, y + shift) for x, y in edges(C))
        H = intervals(C)
        for l, r in zip(H, H[1:] + H[:1]):
            x, y = l[-1], r[0]
            i = len(ports)
            ports.extend([x + shift, y + shift])
            # Odd number of missing vertices gives one active port.
            if parity(C[y] - C[x]) == 0:
                options.append([(i,), (i + 1,)])
            else:
                options.append([(), (i, i + 1)])
    forbidden = set() if t == -1 else {t, t + n}

    def extend(free, holes, D, links):
        if not free:
            return holes == 2 and bipartite(2 * n, list(E - D) + links)
        x = min(free)
        if holes < 2 and x not in forbidden:
            if extend(free - {x}, holes + 1, D, links):
                return True
        for e in E:
            if x in e and set(e) <= free:
                if extend(free - set(e), holes, D | {e}, links):
                    return True
        return False

    for choices in product(*options):
        active = sum(choices, ())
        if len(active) > 4:
            continue
        used = [v for i, v in enumerate(ports) if i not in active]
        if len(used) != len(set(used)):
            continue
        free = set(range(2 * n)) - set(used)
        assert len(active) % 2 == 0
        if all(
            extend(free, 0, set(), [(ports[i], ports[j]) for i, j in P])
            for P in pairings(active)
        ):
            return active
    return None


def positive_side(C, D, t):
    """C contains the positive mark. The D endpoints can record a base move."""
    H, J = intervals(C), intervals(D)
    b = 2 * (len(H) + len(J))
    ends = [i for p in J for i in (p[0], p[-1])]
    for x, y in edges(C):
        if t in (x, y):
            continue
        # Both selected marks are required to be nonexceptional.
        if t >= 0 and abs(D[x] - D[t]) == abs(D[y] - D[t]) == 1:
            continue
        X = signs(C, x)
        # An interval disjoint from xy may be flipped in a negative trial.
        if any((X[p[0]] < 0 or X[p[-1]] < 0) if x in p else len(p) % 2 == 0 for p in H):
            continue
        for first in product([1, -1], repeat=len(J)):
            Y = [0] * len(C)
            for s, p in zip(first, J):
                for i, j in enumerate(p):
                    Y[j] = s * (-1) ** i
            if Y[x] != -1 or Y[y] != -1:
                continue
            negative = {i for i, j in enumerate(ends) if Y[j] < 0}
            h = len(negative)
            if not h and b in (6, 10):
                return True
            if b + 4 - 2 * h not in (6, 10) or h > 2:
                continue
            if h == 2:
                if {ends[i] for i in negative} == {x, y}:
                    continue
                # Both contacts are with the removed pair in a single gap.
                if not any(
                    {i, (i + 1) % len(ends)} == negative
                    and parity(D[ends[(i + 1) % len(ends)]] - D[ends[i]]) == 1
                    for i in range(1, len(ends), 2)
                ):
                    continue
            return True
    return False


def negative_side(C, D, t):
    """Signs reversed. C contains the base, D has two double positives."""
    H, J = intervals(C), intervals(D)
    b = 2 * (len(H) + len(J))
    for x, y in edges(C):
        if t in (x, y):
            continue
        k = 1 if not parity(D[y] - D[x]) else -1
        if D[x] + k not in D or D[y] - k not in D:
            continue
        p, q = D.index(D[x] + k), D.index(D[y] - k)
        X = [-s for s in signs(C, x)]
        if p == q or X[p] != -1 or X[q] != -1:
            continue
        negative = [z for r in H for z in (r[0], r[-1]) if X[z] < 0]
        if not set(negative) <= {x, y}:
            continue
        if not (
            (not negative and b in (6, 10)) or b + 4 - 2 * len(negative) in (6, 10)
        ):
            continue
        for r in J:
            s = 1
            for i, j in zip(r, r[1:]):
                if {i, j} in ({x, p}, {y, q}):
                    if s == -1:
                        break
                else:
                    s = -s
            if s == -1:
                break
        else:
            return True
    return False


def interior():
    for n in range(7, 12):
        counts = Counter()
        for a in (1, 2):
            for A, B, t in placements(n, a, 5 - a):
                if closure(A, B):
                    counts["forced"] += 1
                    continue
                active = matching_check(A, B)
                if active is None:
                    raise AssertionError((A, B))
                counts[len(active)] += 1
        print(
            "internal",
            n,
            sum(counts.values()),
            {k: counts[k] for k in sorted(counts, key=str)},
        )


def sides():
    for outside in (False, True):
        for b in (6, 8, 10):
            counts = Counter()
            for n in range(3, 8):
                for a in range(1, b // 4 + 1):
                    for A, B, t in placements(n, a, b // 2 - a, outside):
                        counts["all"] += 1
                        if any(
                            test(C, D, t)
                            for test in (positive_side, negative_side)
                            for C, D in ((A, B), (B, A))
                        ):
                            active = matching_check(A, B, t)
                            if active is None:
                                raise AssertionError((A, B, t))
                            counts[len(active)] += 1
            print(
                "side", int(outside), b, {k: counts[k] for k in sorted(counts, key=str)}
            )


if __name__ == "__main__":
    interior()
    sides()
