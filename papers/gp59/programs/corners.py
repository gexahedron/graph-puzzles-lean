"""Finite local checks for regions of increment two. Standard Python 3."""
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from functools import cache


def subsets(U, lo=1):
    for k in range(lo, len(U) + 1):
        for s in combinations(sorted(U), k):
            yield frozenset(s)


def lengths(n, maximum=6):
    if not n:
        yield ()
    for k in range(min(n, maximum), 0, -1):
        for rest in lengths(n - k, k):
            yield (k,) + rest


def covers(n, fixed):
    """Directed path covers. Fix the labelling using the first order."""
    for perm in [tuple(range(n))] if fixed else permutations(range(n)):
        for spec in lengths(n):
            pos = 0
            rows = []
            for length in spec:
                p = perm[pos : pos + length]
                if rows and length == len(rows[-1]) and p[0] < rows[-1][0]:
                    break
                rows.append(p)
                pos += length
            else:
                yield tuple(rows)


def shapes(n):
    # Directions in a row are A-, A+, B-, B+.
    V = frozenset(range(n))
    other = list(covers(n, False))
    for A in covers(n, True):
        for B in other:
            t = len(A) + len(B) - 2
            if not 1 <= t <= n - 1:
                continue
            nbr = [[-1] * 4 for _ in range(n)]
            for order, d in ((A, 1), (B, 3)):
                for path in order:
                    for x, y in zip(path, path[1:]):
                        nbr[x][d] = y
                        nbr[y][d - 1] = x
            adj = [set(row) - {-1} for row in nbr]
            if sum(map(len, adj)) != 4 * n - 4 - 2 * t:
                continue
            seen = {0}
            queue = [0]
            for x in queue:
                queue.extend(adj[x] - seen)
                seen.update(adj[x])
            if seen != V:
                continue
            # No triangles. Every square is an oriented rectangle.
            ok = True
            for x, y in combinations(V, 2):
                common = adj[x] & adj[y]
                if (y in adj[x] and common) or len(common) > 2:
                    ok = False
                    break
                if len(common) == 2:
                    u, v = common
                    d = nbr[x].index(u)
                    e = nbr[x].index(v)
                    if d // 2 == e // 2 or nbr[u][e] != y or nbr[v][d] != y:
                        ok = False
                        break
            if ok:
                yield tuple(map(tuple, nbr)), t


def connected(H, U):
    first = min(U)
    seen = {first}
    queue = [first]
    for x in queue:
        for y in H[x]:
            if y in U and y not in seen:
                queue.append(y)
                seen.add(y)
    return seen == U


def marked(H, T, U, x, y, colour):
    # Make the mark 0 -> 1 with odd step in the other rim.
    # For B marks, exchange the orders and reverse B.
    if colour == 0:
        q = [x, y]
        order = (0, 1, 2, 3)
    else:
        q = [y, x]
        order = (3, 2, 0, 1)
    rename = {v: i for i, v in enumerate(q)}
    out = []
    for i in q:
        row = []
        for d in order:
            j = H[i][d]
            if j in U:
                if j not in rename:
                    rename[j] = len(q)
                    q.append(j)
                row.append(rename[j])
            else:
                # -2 leads to W.  -1 leads to the other part of the ambient set.
                row.append(-2 if T.get(i) == d else -1)
        out.append(tuple(row))
    assert len(q) == len(U)
    return tuple(out)


def admissible(G, typ):
    """Check a superset of full small-side signings on this marked set."""
    # p two positive entries, h positive in a negative trial,
    # d and m negative base, stationary or moved. Use positive sum on this side.
    negative = typ in "dm"
    moved = typ == "m"
    s = -1 if negative else 1
    n = len(G)
    # Variables (v,r) in row v of rim r. Fix the two centres.
    prescribed = [(0, 0, s), (1, 0, s), (0, 1, -s), (1, 1, -s)]
    if moved and (G[0][0] != -1 or G[1][1] != -1):
        return False
    for i in (0, 1):
        for d in (2, 3):
            w = G[i][d]
            partner = d == 2 + i
            if negative and partner and w == -1:
                return False
            if typ != "h" and w >= 0:
                prescribed.append((w, 0, s if partner else -s))
    # For a full mark every crossing rim edge must have a positive end here.
    # Allow for the two removed or added vertices.
    for v in range(n):
        for d, w in enumerate(G[v]):
            if w != -1:
                continue
            if moved and v < 2 and d == v:
                continue
            if typ == "h" and v >= 2 and d >= 2:
                continue
            prescribed.append((v, d // 2, 1))
    # Propagate along the marked and alternating paths.
    # On a free alternating component choose its larger sign sum.
    values = {}

    def fill(x, r, z):
        queue = [(x, z)]
        for v, sgn in queue:
            if (v, r) in values:
                if values[v, r] != sgn:
                    return False
                continue
            values[v, r] = sgn
            for d in (2 * r, 2 * r + 1):
                w = G[v][d]
                if w < 0:
                    continue
                double = (r == 0 and {v, w} == {0, 1}) or (
                    negative
                    and r == 1
                    and ((v < 2 and d == 2 + v) or (w < 2 and d == 3 - w))
                )
                queue.append((w, sgn if double else -sgn))
        return True

    if not all(fill(*t) for t in prescribed):
        return False
    high = sum(values.values())
    for r in range(2):
        for x in range(n):
            if (x, r) not in values:
                before = sum(values.values())
                if not fill(x, r, 1):
                    return False
                high += abs(sum(values.values()) - before)
    return high >= (4 if typ in "pd" else 2)


@cache
def categories(G):
    assert G[0][1] == 1 and G[1][0] == 0
    return frozenset(t for t in "phdm" if admissible(G, t))


def check_five(G, types):
    # Verify the forced shape with a connected triple off the mark.
    assert types == {"m"} and len(G) == 5
    w, z = G[0][2], G[1][3]
    assert len({0, 1, w, z}) == 4 and min(w, z) >= 2
    v = next(i for i in range(2, 5) if i not in (w, z))
    for a, b in [(w, z), (z, w)]:
        if G[a][:2] == (-2, v) and G[b][:2] == (v, -2):
            assert G[v][:2] == (a, b) and -2 in G[v][2:]
            return
    raise AssertionError(G)


def possibilities(H, T, U):
    for x in sorted(U):
        for r in (0, 1):
            y = H[x][2 * r + 1]
            if y not in U:
                continue
            if all(v in T and T[v] // 2 != r for v in (x, y)):
                continue  # ordinary
            G = marked(H, T, U, x, y, r)
            types = categories(G)
            if types:
                yield (x, y, r), G, types


def checks():
    counts = Counter()
    for n in range(2, 7):
        V = frozenset(range(n))
        for H, t in shapes(n):
            # For each possible subset compute its increment before terminals.
            base = {
                U: 2 * len(U) - sum(H[x][d] in U for x in U for d in (1, 3))
                for U in subsets(V)
            }
            for verts in combinations(V, t):
                Z = frozenset(verts)
                f = {U: j - len(Z & U) for U, j in base.items()}
                if any(j < 1 or (j == 1 and len(U) > 4) for U, j in f.items()):
                    continue
                tight = [U for U, j in f.items() if j == 1]
                blocks = [U for U in tight if not any(U < W for W in tight)]
                dense = frozenset().union(*(U for U in blocks if len(U) > 1))
                if t > 3 and len(V - dense) < 2:
                    continue
                relevant = [
                    U
                    for U, j in f.items()
                    if j == 2
                    and len(U & Z) >= 3
                    and len(U) >= 4
                    and connected(H, U)
                    and (t == 3 or len(U - dense) >= 2)
                ]
                if t > 3 and not relevant:
                    continue
                choices = [[d for d, w in enumerate(H[v]) if w < 0] for v in verts]
                for dirs in product(*choices):
                    T = dict(zip(verts, dirs))
                    if t <= 3:
                        counts["local regions"] += 1
                        for edge, G, types in possibilities(H, T, V):
                            counts["local marks"] += 1
                            x, y, r = edge
                            assert t >= 3 and n >= 4
                            if x not in Z and y not in Z:
                                if f[Z] == 1:
                                    check_five(G, types)
                                    counts["five cycles"] += 1
                                for pair in subsets(Z, 2):
                                    if len(pair) == 2 and f[pair] == 1:
                                        assert (
                                            sum(
                                                w >= 0 and w not in pair
                                                for v in pair
                                                for w in H[v]
                                            )
                                            >= 2
                                        )
                                        counts["pair test"] += 1
                    if t < 3:
                        continue
                    edges = defaultdict(set)
                    for U in relevant:
                        for e, G, types in possibilities(H, T, U):
                            edges[e].update(types)
                    if t == 3:
                        p = sum(bool(types & {"p", "h"}) for types in edges.values())
                        assert p <= 1 and len(edges) - p <= 1
                        counts["three terminal regions"] += 1
                    survive = {
                        e: types
                        for e, types in edges.items()
                        if e[0] not in dense and e[1] not in dense
                    }
                    if survive:
                        counts["regions for packing"] += 1
                        yield H, T, blocks, dense, survive
    print("Local checks", sorted(counts.items()))
    print("Distinct marked graphs", categories.cache_info().currsize)


def profiles():
    out = defaultdict(set)
    for H, T, blocks, dense, marks in checks():
        sizes = [(len(B), len(B & T.keys())) for B in blocks]
        used = [sum(y >= 0 and y not in B for x in B for y in H[x]) for B in blocks]
        assert min(used) > 0
        positives = contacts = 0
        losses = []
        for (x, y, r), types in marks.items():
            leads = [(v, d) for v in (x, y) for d in (2 - 2 * r, 3 - 2 * r)]
            if types & {"p", "h"}:
                positives += 1
                contacts += sum(T.get(v) == d or H[v][d] in dense for v, d in leads)
            else:
                misses = sum(H[v][d] < 0 and T.get(v) != d for v, d in leads)
                losses.append(max(0, 2 - misses))
        for perm in permutations(range(len(blocks))):
            key = tuple(sizes[i] for i in perm)
            if list(key) == sorted(key):
                out[key].add(
                    (
                        tuple(used[i] for i in perm),
                        positives,
                        tuple(sorted(losses)),
                        len(H),
                        contacts,
                    )
                )
    print("Different block profiles", sum(map(len, out.values())))
    return out


def partitions(t, options):
    if t == 0:
        yield ()
    for i, block in enumerate(options):
        if block[1] <= t:
            for tail in partitions(t - block[1], options[i:]):
                yield (block,) + tail


def allowance(r, s, losses):
    # Allow moving additional marks to the discards, largest loss bounds first.
    high = []
    losses = sorted(losses)
    for j in range(len(losses) + 1):
        p = 3 + r + s + len(losses) - j
        high.append(p + p * p // 4 + sum(losses[:j]) + j * j // 4)
    return min(high)


def pack(data):
    for blocks in partitions(6, [(1, 1), (2, 2), (3, 3), (4, 3), (4, 4)]):
        total = largest = 0
        r = sum(l > 1 for l, t in blocks)
        L = sum(l for l, t in blocks if l > 1)
        options = []
        for J in subsets(range(len(blocks))):
            labels = sorted(J)
            key = tuple(blocks[i] for i in labels)
            for used, s, losses, n, c in sorted(data.get(key, ())):
                costs = dict(zip(labels, used))
                options.append((J, costs, s, losses, n, c))

        def extend(lo, chosen, cap, s, losses, big, contacts):
            nonlocal total, largest
            total += 1
            gap = L + allowance(r, s, losses) - (contacts + 1) // 2 - (22 + big)
            if total == 1 or gap > largest:
                largest = gap
            assert gap < 0, (blocks, chosen, gap)
            for i in range(lo, len(options)):
                J, costs, p, loss, n, c = options[i]
                if any(len(J & K) > 1 for K in chosen):
                    continue
                new = [v - costs.get(j, 0) for j, v in enumerate(cap)]
                if min(new) >= 0:
                    extend(
                        i,
                        chosen + [J],
                        new,
                        s + p,
                        losses + loss,
                        max(big, n),
                        contacts + c,
                    )

        extend(
            0, [], [t + 2 for l, t in blocks], 0, (), sum(l for l, t in blocks[-2:]), 0
        )
        print("Blocks", blocks, "combinations", total, "largest difference", largest)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    pack(profiles())
