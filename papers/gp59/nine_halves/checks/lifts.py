"""Independent checks for the path replacement and the pairing lemma.

The path check is exact, with no bound on either shore.  The sliding check
is a finite sanity test of the general proof for every partial pairing on
odd lists of at most 11 entries.  No finite list bound is assumed by the proof.
"""
if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all checks are enabled.")

from itertools import product, combinations

def check_cap():
    # Real vertices u,v,w have indices 0,1,2. Edges 0,...,4 are stubs.
    at = (0, 1, 2, 2, 0)
    inc = ((0, 4, 5), (1, 5, 6), (2, 3, 6))
    palette = set()
    for c in product(range(3), repeat=7):
        if all(len({c[e] for e in row}) == 3 for row in inc):
            palette.add(tuple(i for i in range(5) if c[:5].count(c[i]) == 1))
    assert palette == {(0, 2), (0, 3), (2, 4), (3, 4)}
    actual = set()
    zero = 0
    for used in product((False, True), repeat=7):
        degree = [sum(used[e] for e in row) for row in inc]
        if max(degree) > 1:
            continue
        holes = [i for i in range(3) if not degree[i]]
        if len(holes) > 2:
            continue
        A = {i for i in range(5) if not used[i]}
        for signs in product("+-", repeat=3):
            if any(not used[5+i] and signs[i] == signs[i+1] for i in (0,1)):
                continue
            if len(holes) == 2:
                # The holes have opposite signs in the full graph.
                # If both are on the cap they must therefore be adjacent.
                if signs[holes[0]] != signs[holes[1]]:
                    assert holes[1] == holes[0] + 1
                continue
            sign = [signs[i] for i in at]
            if not holes:
                zero += 1
                if len(A) == 2:
                    i, j = sorted(A)
                    assert (i, j) in palette and sign[i] == sign[j]
                else:
                    assert len(A) == 4
                    omit, = set(range(5)) - A
                    nbr = {x+y-omit for x,y in palette if omit in (x,y)}
                    j, k = sorted(nbr)
                    a, b = sorted(A - nbr)
                    assert sign[j] == sign[k] and sign[a] != sign[b]
                continue
            h, = holes
            if signs[h] != "+":
                continue
            word = "".join(s if i in A else "." for i,s in enumerate(sign))
            actual.add(("uvw"[h], word))
    expected = {
        ("u", "+.+.+"), ("u", "+..++"),
        ("v", "-+-.."), ("v", "-+.-."), ("v", ".+-.-"), ("v", ".+.--"),
        ("w", "+.++."), ("w", "..+++"),
        ("u", "+-+++"), ("u", "+---+"), ("w", "+-+++"), ("w", "--++-"),
    }
    assert actual == expected, (actual - expected, expected - actual)
    print("Path cap: palette", sorted(palette))
    print("All", zero, "signed cases with no hole lift.")
    print("With one positive hole:", *("".join(item) for item in sorted(actual)))
    return actual

def matchings(V):
    if not V:
        yield ()
        return
    a = V[0]
    for j in range(1, len(V)):
        for f in matchings(V[1:j] + V[j+1:]):
            yield ((a, V[j]),) + f

def check_slide(n):
    V = tuple(range(n))
    roots = V[::2]
    L = {}
    for i in roots:
        seq = V[:i]+V[i+1:]
        L[i] = frozenset(zip(seq[::2],seq[1::2]))
    total, changes = 0, 0
    for D in combinations(V,3):
        for F in matchings(tuple(i for i in V if i not in D)):
            total += 1
            fixed = dict(F)
            fixed.update((y,x) for x,y in F)
            reached = {}
            for i in roots:
                row = dict(L[i])
                row.update((y,x) for x,y in L[i])
                p = i
                while p not in D:
                    p = row[fixed[p]]
                reached[i] = p
            assert len(set(reached.values())) >= 2
            for i in roots[:-1]:
                a, b = reached[i], reached[i+2]
                if i+1 in D and i+1 not in (a,b):
                    assert a != b
                if a == b:
                    continue
                changes += 1
                neighbours = [[] for _ in V]
                for x,y in F+tuple(L[i] | L[i+2]):
                    neighbours[x].append(y)
                    neighbours[y].append(x)
                for x in V:
                    assert len(neighbours[x]) == 2 + (x == i+1) - (x in D)
                colour = {}
                for start in (i+1,)+V:
                    if start in colour:
                        continue
                    todo = [start]
                    colour[start] = 1
                    for x in todo:
                        for y in neighbours[x]:
                            if y not in colour:
                                colour[y] = -colour[x]
                                todo.append(y)
                            assert colour[y] != colour[x]
                    if start == i+1:
                        assert set(D) <= set(todo)
                        assert sum(len(neighbours[x]) for x in todo) == 2*len(todo) - 2
                        assert {x for x in D if colour[x] == -1} == {a,b}
    print("List length", n, "partial pairings", total, "changes", changes)

if __name__ == "__main__":
    check_cap()
    for n in (3,5,7,9,11):
        check_slide(n)
