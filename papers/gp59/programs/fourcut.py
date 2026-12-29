"""14/3 composition across cyclic four-cuts in permutation snarks.

A and B point along their respective paths. Each spoke goes from A to B.
Port words list the first and last outward values on A, then on B.
"""
from itertools import product
from collections import Counter

S = tuple(range(3, 12))


def pairs(seq, delta):
    for first in S:
        flow = (-first) % 14
        for spoke in seq:
            flow = (flow + delta * spoke) % 14
            if flow not in S:
                break
        else:
            yield first, flow


def profile(pi):
    n = len(pi)
    inv = [pi.index(i) for i in range(n)]
    seen = set()
    for x in product(S, repeat=n):
        a = list(pairs(x, -1))
        if a:
            b = list(pairs([x[i] for i in inv], 1))
            for u, v in product(a, b):
                seen.add(u + v)
    return seen


def show(D):
    c = Counter((a + b) % 14 for a, b, _, _ in D)
    print(len(D), [c[s] for s in range(14)])


allwords = {t for t in product(S, repeat=4) if sum(t) % 14 == 0}


def capped(D):
    return {t for t in D if (t[0] + t[1]) % 14 in S}


def reversed_words(D):
    for a, b, c in product(range(2), repeat=3):

        def flip(t):
            p = t[0:2][:: 1 - 2 * a]
            q = t[2:4][:: 1 - 2 * b]
            return tuple((-x) % 14 for x in (q + p if c else p + q))

        yield {flip(t) for t in D}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    from itertools import permutations

    assert len(allwords) == 509 and len(capped(allwords)) == 202
    print("All words and counts by pair sum")
    show(allwords)

    def is_petersen(pi):
        complete = pi + ((4,) if len(pi) == 4 else ())
        return all((complete[i] - complete[i - 1]) % 5 in (2, 3) for i in range(5))

    even = [pi for pi in permutations(range(4)) if is_petersen(pi)]
    odd = [pi for pi in permutations(range(5)) if is_petersen(pi)]
    assert len(even) == 2 and len(odd) == 10
    bs = []
    for pi in even:
        B = profile(pi)
        assert B <= allwords and len(B) == 267 and not capped(B)
        print("Even", pi, end=" ")
        show(B)
        bs.extend(reversed_words(B))
    count = 0
    for pi in odd:
        A = profile(pi)
        print("Odd", pi, end=" ")
        show(A)
        assert A <= allwords and len(A) == 306 and capped(allwords) <= A
        for other in bs:
            assert len(A & other) == 64
            count += 1
    print("Every odd pole accepts all 202 required words.")
    print("Petersen pairs and port identifications:", count, "with 64 matches each.")
