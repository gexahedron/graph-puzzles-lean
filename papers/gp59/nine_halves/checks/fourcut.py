"""Positive Petersen certificates and direct enumeration of the four-cut words."""
if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all checks are enabled.")

from itertools import product

S = range(2, 8)
rectangles = {
    # Each triple lists a spoke
    # assignment followed by the two sets of initial outward values.
    ("03142", 2): "72277 45 2345   77272 67 45   77227 67 23",
    ("03142", 3): "62277 56 234   67272 7 34    72762 7 23",
    ("03142", 4): "52277 67 23    53726 67 7    54455 27 237",
    ("14203", 2): "72277 45 23    27277 45 45   77227 67 45   77272 67 23",
    ("14203", 3): "77577 6 3      45762 7 34    52746 67 2    26754 5 23    64725 56 4",
    ("14203", 4): "55445 26 27    54455 27 37   77477 67 23",
}
both = {"03142": "74645", "14203": "72377", "1302": "3446", "2031": "2627"}

def digits(seq):
    return tuple(map(int, seq))

def string(seq):
    return "".join(map(str, seq))

def permutations(n):
    for step in (2, 3):
        for shift in range(5):
            p = [(shift + step * i) % 5 for i in range(5)]
            if n == 5 or p[4] == 4:
                yield string(p[:n])

def orbit(code):
    p = digits(code)
    return {string((tuple(4-x for x in q) if flip else q)[::direction])
            for q in (p, tuple(p.index(i) for i in range(5)))
            for flip in range(2) for direction in (1, -1)}

def physical(code, spokes, x, z, s):
    """Check all internal edge values and conservation at every vertex."""
    n = len(code)
    p = digits(code)
    m = digits(spokes)
    assert len(m) == n and all(t in S for t in m)
    u, v = [-x % 9], [-z % 9]
    for i in range(n):
        u.append((u[-1] - m[i]) % 9)
        v.append((v[-1] + m[p.index(i)]) % 9)
    assert all(t in S for t in u + v)
    assert (u[-1], v[-1]) == ((s-x) % 9, (-s-z) % 9)
    for i, j in enumerate(p):
        assert (-u[i] + u[i+1] + m[i]) % 9 == 0
        assert (-v[j] + v[j+1] - m[i]) % 9 == 0

def possible(s):
    return {(x,z) for x,z in product(S, repeat=2)
            if (s-x) % 9 in S and (-s-z) % 9 in S}

def initial_values(steps):
    offsets = {sum(steps[:i]) % 9 for i in range(1, len(steps) + 1)}
    return {x for x in S if all((x + offset) % 9 in S for offset in offsets)}

def all_words(code):
    p = digits(code)
    inverse = [p.index(i) for i in range(len(p))]
    words = set()
    for m in product(S, repeat=len(code)):
        s = -sum(m) % 9
        for x,z in product(initial_values(m), initial_values(tuple(-m[j] for j in inverse))):
            words.add((x,(s-x)%9,z,(-s-z)%9))
    return words

def run():
    odd = set(permutations(5))
    even = set(permutations(4))
    A, B = orbit("03142"), orbit("14203")
    assert len(A) == 8 and len(B) == 2 and A | B == odd
    assert even == {"1302","2031"}
    for (code, s), batch in rectangles.items():
        seen = set()
        triples = batch.split()
        assert len(triples) % 3 == 0
        for i in range(0, len(triples), 3):
            m, X, Z = triples[i:i+3]
            for x,z in product(digits(X), digits(Z)):
                physical(code, m, x, z, s)
                seen.add((x,z))
        assert possible(s) == seen
        print(code, "transfer", s, "covered pairs", len(seen))
    for code, m in both.items():
        physical(code,m,4,2,1)
    print("Both Petersen closures: (4,6,2,6) extends on both sides before negation.")
    assert sum(len(possible(s)) for s in S) == 68
    for code in sorted(odd | even):
        W = all_words(code)
        counts = tuple(sum((x+y) % 9 == s for x,y,z,w in W) for s in range(9))
        expected = (0,12,16,9,9,9,9,16,12) if len(code)==5 else (36,21,0,0,0,0,0,0,21)
        assert counts == expected
        print(code, len(W), "words, by transfer", counts)
    print("All positive certificates and the independent profile counts agree.")

if __name__ == "__main__":
    run()
