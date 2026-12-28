"""Independent finite checks for the agreement graph lemma."""
from itertools import permutations, combinations, product


def layouts(n, step):
    V = tuple(range(n))
    edge = lambda i, j: (i - j) % n in (1, n - 1)

    def cyclic(A, i, j, k):
        return (A.index(j) - A.index(i)) % len(A) < (A.index(k) - A.index(i)) % len(A)

    pairs = []
    for tail in permutations(V[1:]):
        A = (0,) + tail

        def before(i, j):
            same = edge(0, i) ^ edge(0, j) ^ edge(i, j)
            return (A.index(i) < A.index(j)) == same

        B = (0,) + tuple(
            sorted(tail, key=lambda j: sum(before(i, j) for i in tail if i != j))
        )
        if all(
            (cyclic(A, i, j, k) == cyclic(B, i, j, k))
            == (edge(i, j) ^ edge(i, k) ^ edge(j, k))
            for i, j, k in combinations(V, 3)
        ):
            pairs.append((A, B))
    stepword = lambda s: tuple(s * i % n for i in range(n))
    assert set(pairs) == {
        (stepword(d * x), stepword(d * y))
        for d in (-1, 1)
        for x, y in (step, step[::-1])
    }
    print("hole", n, "layouts", len(pairs))
    A, B = map(stepword, step)
    answers = []
    for b in B:
        c = B.index(b) + 1
        P = A[1:] + A[:1]
        Q = B[c:] + B[:c]
        for m in range(1 << n):
            if m & ((m << 1) | (m >> (n - 1))):
                continue
            if all(
                ((P.index(i) < P.index(j)) == (Q.index(i) < Q.index(j)))
                == (edge(i, j) ^ bool(m >> i & 1) ^ bool(m >> j & 1))
                for i, j in combinations(V, 2)
            ):
                answers.append((b, tuple(i for i in V if m >> i & 1)))
    print("attachments", sorted(answers))
    return sorted(answers)


def words():
    S = {"a"}
    last = []
    counts = []
    while S:
        out = set()
        for w in S:
            if w[-1] == "b":
                last.append(w)
            for x in set("abc") - {w[-1]}:
                i = w[:-1].rfind(w[-1])
                j = w[:-1].rfind(x)
                if i >= 0 and j >= 0 and abs(i - j) == 1:
                    continue
                out.add(w + x)
        print("word length", len(next(iter(S))) + 1, "count", len(out))
        counts.append(len(out))
        S = out
    assert counts == [2, 4, 6, 6, 2, 0]
    print("end in b", sorted(last))
    return sorted(last)


def rows(U):
    A = []
    X = [[] for i in range(5)]
    Y = [[] for i in range(5)]
    # An A block contains the starting anchor. X order is cyclic from
    # the previous gap's internal b letters to this gap's a letters.
    blocks = [[(i, j) for j in range(len(u) - 1)] for i, u in enumerate(U)]
    for i, u in enumerate(U):
        A.extend(blocks[i])
        for h, x in enumerate(u[:-1]):
            if x == "c":
                Y[(i + 3) % 5].append((i, h))
        for t, x in ((i - 1, "b"), (i, "a")):
            X[i].extend(v for v in blocks[t] if U[t][v[1]] == x)
    B = []
    for i in (0, 2, 4, 1, 3):
        B.extend(reversed(X[i]))
        B.extend(reversed(Y[(i + 1) % 5]))
    assert len(set(A)) == len(A) == len(B) and set(A) == set(B)
    return A, B


def square(A, B):
    a = {x: i for i, x in enumerate(A)}
    b = {x: i for i, x in enumerate(B)}
    n = len(A)
    for i, v in enumerate(A):
        u = A[i - 1]
        for w in (B[b[v] - 1], B[(b[v] + 1) % n]):
            if w == u:
                continue
            for z in (B[b[u] - 1], B[(b[u] + 1) % n]):
                if z != v and (a[w] - a[z]) % n in (1, n - 1):
                    return (u, v, w, z)


def run(tick):
    assert layouts(5, (1, 2)) == [(1, (0, 2)), (2, (3,)), (3, (1, 4))]
    assert layouts(7, (2, 4)) == [(2, (1, 3)), (3, (1, 6)), (6, (1, 3, 6))]
    tick()
    W = words()
    assert W == sorted(["ab", "acb", "abcb", "acab", "abacb", "acbab", "acabcb"])
    even = odd = 0
    for U in product(W, repeat=5):
        if any(U[i:] + U[:i] < U for i in range(1, 5)):
            continue
        A, B = rows(U)
        if len(A) % 2:
            assert square(A, B)
            odd += 1
        else:
            even += 1
        if not (odd + even) % 200:
            tick()
    print("necklaces even", even, "odd with square", odd)
    assert (even, odd) == (1683, 1684)
    tick()
