#!/usr/bin/env python3
"""The finite calculation of Section 5 of "Berge-Fulkerson covers of cycle permutation graphs".

The program follows the text of the paper: patterns, the properties (A1) and (A2), the rules
(R1)-(R4), outer marks, excluded patterns and the three steps that give the sets S_3, ..., S_11.
It prints the table of Section 5, checks the properties (C1) and (C2), and compares the numbers
with the table in the LaTeX source when the source is given as an argument:

    python3 -B blocks.py [path/to/berge_fulkerson_cycle_permutation.tex]

A pattern of width k is a dictionary {(a, b): number in 0..3} for 0 <= a < b <= k-1.
Running time: about half a minute.
"""
import itertools
import re
import sys
from collections import Counter, defaultdict

BAR = (1, 0, 3, 2)
DIFFERENCES = (1, 3, 5, 7)


if not __debug__:
    raise RuntimeError("Run these checks without -O or -OO so that all assertions are enabled.")


class RulesFail(Exception):
    """The rules do not produce a word for a trial of a pattern."""


def rho(p, a, b):
    return p[(a, b)] if a < b else BAR[p[(b, a)]]


def even3(p, a, b, c):
    """rho(a,b) + rho(b,c) + rho(a,c) is even"""
    return (rho(p, a, b) + rho(p, b, c) + rho(p, a, c)) % 2 == 0


def admissible(p, k):
    for a in range(k):                                      # (A1)
        for b in range(k):
            if a != b and rho(p, a, b) == 3:
                if any(c != a and c != b and even3(p, a, c, b) for c in range(k)):
                    return False
    for x, y, z in itertools.permutations(range(1, k), 3):  # (A2)
        if even3(p, 0, x, y) and even3(p, 0, y, z) and even3(p, 0, z, x):
            return False
    return True


def position_with(p, k, a, value):
    hits = [b for b in range(k) if b != a and rho(p, a, b) == value]
    assert len(hits) <= 1            # holds in an admissible pattern
    return hits[0] if hits else None


def paths(p, k, i, j):
    """(R1)-(R3).  The ends of the four paths that start at u_i, v_i, v_j, u_j:
    None for a path of odd length, ('V', b), ('U', b) or the outer mark ('X', a, sign)."""
    def selected(b):                                        # (R1)
        return (rho(p, i, b) + rho(p, b, j)) % 2 == 1

    def mate_on_v(a):                                       # (R2)
        plus = rho(p, i, j) % 2 == 1 if a == i else rho(p, i, a) % 2 == 0
        b = position_with(p, k, a, 3 if plus else 2)
        return b if b is not None else ('X', a, '+' if plus else '-')

    def mate_on_u(a):                                       # (R3)
        return a + 1 if (a - i) % 2 == 0 else a - 1

    ends = []
    for side, a in (('u', i), ('v', i), ('v', j), ('u', j)):
        seen = set()
        while True:
            if (side, a) in seen:
                raise RulesFail('a path does not end')
            seen.add((side, a))
            if side == 'u':
                b = mate_on_u(a)
                if b in (i, j):
                    end = None
                    break
                if not selected(b):
                    end = ('V', b)
                    break
                side, a = 'v', b
            else:
                b = mate_on_v(a)
                if isinstance(b, tuple):
                    end = b
                    break
                if b in (i, j):
                    end = None
                    break
                if not i < b < j:
                    end = ('U', b)
                    break
                side, a = 'u', b
        ends.append(end)
    lettered = [e for e in ends if e is not None]
    if len(set(lettered)) < len(lettered):
        raise RulesFail('two paths end at the same vertex or outer mark')
    if len(lettered) not in (0, 2, 4):
        raise RulesFail('the number of paths of even length is odd')
    return ends


def outer_marks(ends):
    return [e for e in ends if e is not None and e[0] == 'X']


def word(p, k, i, j, ends, order):
    """(R4).  The cyclic word of the trial when the outer marks follow the block in the given order."""
    letter = {x: 'ABCE'[x] for x in range(4) if ends[x] is not None}
    w = [letter[x] for x in (0, 1) if x in letter]
    on_v = [(ends[x][1], letter[x]) for x in letter if ends[x][0] == 'V']
    forward = rho(p, i, j) % 2 == 0      # the unselected arc leads from v_i in the direction of V

    def first(b, c):
        return even3(p, i, b, c) == forward

    for (b, _), (c, _) in itertools.permutations(on_v, 2):
        if first(b, c) == first(c, b):
            raise RulesFail('the marks on V are not ordered')
    for (b, _), (c, _), (d, _) in itertools.permutations(on_v, 3):
        if first(b, c) and first(c, d) and not first(b, d):
            raise RulesFail('the marks on V are not ordered')
    marks_v = sorted(on_v, key=lambda t: sum(first(c, t[0]) for c, _ in on_v if c != t[0]))
    w += [x for _, x in marks_v]
    w += [letter[x] for x in (2, 3) if x in letter]
    on_u = sorted((ends[x][1], letter[x]) for x in letter if ends[x][0] == 'U')
    w += [x for b, x in on_u if b > j]
    w += [letter[ends.index(m)] for m in order]
    w += [x for b, x in on_u if b < i]
    return w


def good(w):
    """the three conditions for a good trial"""
    letters = set(w)
    assert len(w) == 2 * len(letters) and all(w.count(x) == 2 for x in letters)
    if not letters:
        return True
    pairs = Counter()
    for t in range(len(w)):
        x, y = w[t], w[(t + 1) % len(w)]
        if x == y:
            return False
        pairs[frozenset((x, y))] += 1
    return len(letters) == 2 or any(v % 2 for v in pairs.values())


def trials(k):
    return [(i, j) for i in range(k) for j in range(i + 1, k) if j - i in DIFFERENCES]


def failing_orders(p, k):
    """For each trial t: the set M_t and the list Lambda_t of the orders whose word is not good."""
    out = []
    for i, j in trials(k):
        ends = paths(p, k, i, j)
        marks = outer_marks(ends)
        lam = [order for order in itertools.permutations(marks)
               if not good(word(p, k, i, j, ends, order))]
        out.append((marks, lam))
    return out


def excluded(p, k):
    data = failing_orders(p, k)

    def agrees(order, q):
        place = {x: t for t, x in enumerate(order)}
        return all(place[x] < place[y] for (x, y) in q if x in place and y in place)

    q = set()
    while True:
        if any((y, x) in q for (x, y) in q):                # two pairs (x,y), (y,x) or a pair (x,x)
            return True
        new = set(q)
        new |= {(x, z) for (x, y) in q for (y2, z) in q if y == y2}
        for marks, lam in data:
            agreeing = [order for order in lam if agrees(order, q)]
            if not agreeing:
                return True
            for x, y in itertools.permutations(marks, 2):
                if all(order.index(x) < order.index(y) for order in agreeing):
                    new.add((x, y))
        if new == q:
            return False
        q = new


def key(p, k):
    return tuple(p[(a, b)] for b in range(k) for a in range(b))


def left(p, k):
    return key({(a, b): p[(a, b)] for b in range(k - 1) for a in range(b)}, k - 1)


def right(p, k):
    return key({(a - 1, b - 1): p[(a, b)] for b in range(1, k) for a in range(1, b)}, k - 1)


def unkey(t, k):
    it = iter(t)
    return {(a, b): next(it) for b in range(k) for a in range(b)}


def compute(max_width=11, report=print):
    S = {2: [(0,), (1,)]}
    table = {}
    failures = 0
    for k in range(3, max_width + 1):
        previous = [unkey(t, k - 1) for t in S[k - 1]]
        by_left = defaultdict(list)
        for r in previous:
            by_left[left(r, k - 1)].append(r)
        taken = 0
        adm = []
        for lft in previous:                                # step (i)
            for rgt in by_left[right(lft, k - 1)]:
                for value in range(4):
                    taken += 1
                    p = dict(lft)
                    for b in range(1, k):
                        for a in range(1, b):
                            p[(a, b)] = rgt[(a - 1, b - 1)]
                    p[(0, k - 1)] = value
                    if admissible(p, k):
                        adm.append(p)
        assert len({key(p, k) for p in adm}) == len(adm)
        remaining = []
        for p in adm:                                       # step (ii)
            try:
                if not excluded(p, k):
                    remaining.append(p)
            except RulesFail:
                failures += 1
        n_excluded = len(adm) - len(remaining)
        while True:                                         # step (iii)
            rights = {right(p, k) for p in remaining}
            lefts = {left(p, k) for p in remaining}
            kept = [p for p in remaining if left(p, k) in rights and right(p, k) in lefts]
            if len(kept) == len(remaining):
                break
            remaining = kept
        S[k] = sorted(key(p, k) for p in remaining)
        table[k] = (taken, len(adm), n_excluded, len(S[k]))
        report(k, *table[k])
    return S, table, failures


PI = {(0, 1): 1, (1, 2): 1, (2, 3): 1, (0, 3): 1, (0, 2): 0, (1, 3): 0}


def main():
    print('k patterns admissible excluded |S_k|')
    S, table, failures = compute()
    ok = True
    print('trials of admissible patterns for which the rules fail:', failures)
    ok &= failures == 0
    for k in (3, 5, 7, 9):                                  # (C1)
        bad = sum(1 for t in S[k]
                  if all(position_with(unkey(t, k), k, a, 3) is not None for a in range(k)))
        print('(C1) width', k, ': patterns in which every position has rho(a,b) = 3 for some b:', bad)
        ok &= bad == 0
    pi = key(PI, 4)
    pibar = key({ab: BAR[v] for ab, v in PI.items()}, 4)
    count = Counter()
    for t in S[11]:                                         # (C2)
        p = unkey(t, 11)
        subs = {key({(a, b): p[(q + a, q + b)] for b in range(4) for a in range(b)}, 4)
                for q in range(8)}
        count[tuple(sorted(subs))] += 1
    print('(C2) patterns of S_11 by their sub-patterns of width 4:',
          {('pi' if c == (pi,) else 'pibar' if c == (pibar,) else c): v for c, v in count.items()})
    ok &= dict(count) == {(pi,): 121, (pibar,): 121}
    if len(sys.argv) > 1:
        src = open(sys.argv[1], encoding='utf-8').read()
        rows = re.findall(r'^\$(\d+)\$ & \$(\d+)\$ & \$(\d+)\$ & \$(\d+)\$ & \$(\d+)\$\\\\$', src, re.M)
        printed = {int(r[0]): tuple(int(x) for x in r[1:]) for r in rows}
        same = printed == table
        print('table in the source equals the computed table:', same)
        ok &= same
        ok &= r'\pi(0,1)=\pi(1,2)=\pi(2,3)=\pi(0,3)=1,\qquad \pi(0,2)=\pi(1,3)=0' in src
        ok &= '$121$ patterns of $S_{11}$' in src
    print('ALL CHECKS PASS' if ok else 'A CHECK FAILED')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
