"""Reproduce the two- and four-terminal sums by a physical-edge search.
This enumerator starts with the ports, using the literal Petersen graph.
It doesn't assume there are only two types of cut.
"""
from itertools import product, permutations

import fourcut

S = set(range(3, 12))


def profile(n, pi):
    N = 2 * n
    edges = [(i, i + 1) for i in range(N - 1) if i != n - 1] + [
        (i, n + pi[i]) for i in range(n)
    ]
    adj = [[] for _ in range(N)]
    for i, (x, y) in enumerate(edges):
        adj[x].append(i)
        adj[y].append(i)
    order = []
    left = set(range(len(edges)))
    while left:
        k, v = min(
            (len(left.intersection(row)), v)
            for v, row in enumerate(adj)
            if left.intersection(row)
        )
        es = sorted(left.intersection(adj[v]))
        ends = [sum(edges[e]) - v for e in es]
        order.append((v, ends))
        left = left.difference(es)

    def feasible(div, i):
        if i == len(order):
            return not any(div)
        v, ends = order[i]
        w = -div[v] % 14
        for current in [()] if len(ends) == 1 else product(S, repeat=len(ends) - 1):
            last = (w - sum(current)) % 14
            if last not in S:
                continue
            new = div.copy()
            new[v] = 0
            for u, a in zip(ends, current + (last,)):
                new[u] = (new[u] - a) % 14
            if feasible(new, i + 1):
                return True
        return False

    ans = set()
    for ports in product(S, repeat=4):
        if sum(ports) % 14:
            continue
        d = [0] * N
        d[0], d[n - 1], d[n], d[-1] = ports
        if feasible(d, 0):
            ans.add(ports)
    return ans


def petersen(n, pi):
    v = list(pi) + ([4] if n == 4 else [])
    return all((v[i] - v[i - 1]) % 5 in (2, 3) for i in range(5))


if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
both = {}
for n in [4, 5]:
    valid = [pi for pi in permutations(range(n)) if petersen(n, pi)]
    print(n, len(valid), "ordered Petersen matchings", flush=True)
    for pi in valid:
        A = profile(n, pi)
        assert A == fourcut.profile(pi)
        if n == 5:
            assert fourcut.capped(fourcut.allwords) <= A
            assert all(len(A & z) == 64 for z in fourcut.reversed_words(both[4]))
        else:
            assert not fourcut.capped(A)
        both[n] = A
        print(pi, len(A), flush=True)
print("Independent check passed")
