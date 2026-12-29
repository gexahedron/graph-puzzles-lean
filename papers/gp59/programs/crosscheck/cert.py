import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import small as t
from itertools import product, combinations


def emit(C, D, outsider, kind):
    active = t.matching_check(C, D, outsider)
    assert active is not None
    print(kind, len(C), outsider, *C, *D, len(active), *active)


def edge_sign(C, D, u, v):
    # Reversed base signs on C in the negative trial.
    # Start negative at tail and use increasing forward distances, adding an
    # artificial odd length greater than every coordinate on each wrap.
    return [-1 if k == u or (C[k] - C[u]) % 1001 % 2 else 1 for k in range(len(C))]


def test(C, D, t0):
    # Directly enumerate D signs using one bit at each label. No phase recursion.
    n = len(C)

    def paths(X):
        return [(i, j) for i in range(n) for j in range(n) if X[j] == X[i] + 1]

    ec = paths(C)
    ed = paths(D)

    def exits(E, X):
        return sorted([(i, d) for d in (-1, 1) for i in range(n) if X[i] + d not in X])

    ce = exits(ec, C)
    de = exits(ed, D)
    b = len(ce) + len(de)
    for u, v in ec:
        if t0 in (u, v):
            continue
        X = edge_sign(C, D, u, v)
        # sign type negative
        par = (D[v] - D[u]) % 1001 % 2
        k = 1 - 2 * par
        if D[u] + k in D and D[v] - k in D:
            w = D.index(D[u] + k)
            z = D.index(D[v] - k)
            if w != z and X[w] == X[z] == -1:
                neg = [i for i, d in ce if X[i] == -1]
                if not set(neg) - {u, v} and (
                    (not neg and b in (6, 10)) or b - 2 * len(neg) + 4 in (6, 10)
                ):
                    for Y in product((1, -1), repeat=n):
                        if any(Y[i] < 0 for i, d in de):
                            continue
                        if any(Y[i] < 0 for i in (u, v, w, z)):
                            continue
                        if all(
                            (Y[i] == Y[j]) == ({i, j} in ({u, w}, {v, z}))
                            for i, j in ed
                        ):
                            return True
        if t0 >= 0 and abs(D[u] - D[t0]) == abs(D[v] - D[t0]) == 1:
            continue
        # sign type positive
        if not any(
            Z[u] == Z[v] == 1
            and all(Z[i] > 0 for i, d in ce)
            and all((Z[i] == Z[j]) == ((i, j) == (u, v)) for i, j in ec)
            for Z in product((1, -1), repeat=n)
        ):
            continue
        for Y in product((-1, 1), repeat=n):
            if Y[u] != -1 or Y[v] != -1:
                continue
            if any(Y[i] == Y[j] for i, j in ed):
                continue
            neg = [(i, d) for i, d in de if Y[i] < 0]
            if not neg and b in (6, 10):
                return True
            if b - 2 * len(neg) + 4 not in (6, 10) or len(neg) > 2:
                continue
            if len(neg) < 2:
                return True
            if {i for i, d in neg} == {u, v}:
                continue
            (i, d), (j, d2) = sorted(neg, key=lambda p: -p[1])
            if d != 1 or d2 != -1:
                continue
            width = (D[j] - D[i]) % 1001
            if width % 2 and not any(0 < (w - D[i]) % 1001 < width for w in D):
                return True
    return False


def main():
    for n in range(7, 12):
        for a in (1, 2):
            for A, B, z in t.placements(n, a, 5 - a):
                if not t.closure(A, B):
                    emit(A, B, z, 0)
    for outside, b, n in product((False, True), (6, 8, 10), range(3, 8)):
        for a in range(1, b // 4 + 1):
            for A, B, z in t.placements(n, a, b // 2 - a, outside):
                v = any(test(C, D, z) for C, D in ((A, B), (B, A)))
                assert v == any(
                    f(C, D, z)
                    for f in (t.positive_side, t.negative_side)
                    for C, D in ((A, B), (B, A))
                ), (A, B, z)
                if v:
                    emit(A, B, z, 1)


if __name__ == "__main__":
    main()
