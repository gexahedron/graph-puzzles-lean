#!/usr/bin/env python3
"""Checks on cycle permutation graphs for "Berge-Fulkerson covers of cycle permutation graphs".

    python3 -B graphs.py examples path/to/berge_fulkerson_cycle_permutation.tex
        reads the example with n = 9 and the two orders with n = 13 from the LaTeX source and
        checks the words, the printed colourings and the statements made about them
    python3 -B graphs.py small N
        all cyclic orders of V up to reversal for odd N from 3 to 9: a good trial exists; for N <= 7
        every good trial has a proper 4-edge-colouring of R (search over all colourings of E(H))
    python3 -B graphs.py rules COUNT SEED
        random graphs with rim lengths 5..41: the rules (R1)-(R4) of Section 5, applied to the
        records of all blocks of width at most 11, give the words read in the graph; every
        record is admissible; some trial is good

A graph is given by n and the list `order` of the labels along V in the direction of V.
"""
import itertools
import random
import re
import sys
from collections import Counter

import blocks

DIFFERENCES = (1, 3, 5, 7)


def all_trials(n):
    out = set()
    for i in range(n):
        for d in DIFFERENCES:
            if d < n:
                out.add(frozenset((i, (i + d) % n)))
    return sorted(tuple(sorted(t)) for t in out)


def arcs(seq, x, y):
    """the odd and the even arc between x and y on the circuit with cyclic vertex sequence seq,
    both as lists from x to y"""
    n = len(seq)
    px, py = seq.index(x), seq.index(y)
    fwd = [seq[(px + t) % n] for t in range((py - px) % n + 1)]
    bwd = [seq[(px - t) % n] for t in range((px - py) % n + 1)]
    return (fwd, bwd) if len(fwd) % 2 == 0 else (bwd, fwd)


def trial(n, order, i, j):
    """H (vertices in reading order from u_i along the spoke u_i v_i), the path components of D
    with an end on H, and the word of the trial with the letters A, B, C, E for the even paths
    that start at u_i, v_i, u_j, v_j."""
    sel_u, uns_u = arcs(list(range(n)), i, j)
    sel_v, uns_v = arcs(list(order), i, j)
    mate = {}
    for side, sel in (('u', sel_u), ('v', sel_v)):
        for t in range(0, len(sel), 2):
            mate[(side, sel[t])] = (side, sel[t + 1])
            mate[(side, sel[t + 1])] = (side, sel[t])
    cycle = [('u', i)] + [('v', a) for a in uns_v] + [('u', a) for a in reversed(uns_u)][:-1]
    on_h = set(cycle)
    assert len(cycle) == len(on_h) == len(uns_u) + len(uns_v)
    active = {('u', i), ('v', i), ('u', j), ('v', j)}

    def other(x):
        return ('v' if x[0] == 'u' else 'u', x[1])

    paths = {}
    for x in cycle:
        p = [x]
        step = 'mate' if x in active else 'spoke'
        while True:
            y = mate[p[-1]] if step == 'mate' else other(p[-1])
            p.append(y)
            if y in on_h:
                break
            step = 'spoke' if step == 'mate' else 'mate'
        paths[x] = p
    for x, p in paths.items():
        assert paths[p[-1]] == p[::-1]
    letter = {}
    for name, x in zip('ABCE', (('u', i), ('v', i), ('u', j), ('v', j))):
        if len(paths[x]) % 2 == 1:                  # even number of edges
            letter[x] = letter[paths[x][-1]] = name
    word = [letter[x] for x in cycle if x in letter]
    return cycle, paths, word


def colour_search(cycle, paths, limit=None):
    """number of colourings of E(H) with the odd and the even condition (edge t joins cycle[t]
    and cycle[t+1]; the first edge has colour 0, so the total number is four times the result)"""
    m = len(cycle)
    idx = {x: t for t, x in enumerate(cycle)}
    far = [idx[paths[x][-1]] for x in cycle]
    even = [len(paths[x]) % 2 == 1 for x in cycle]
    col = [None] * m

    def ok(t):                                      # vertex t lies on the edges t-1 and t
        a, b = col[t - 1], col[t]
        if a == b:
            return False
        c, d = col[far[t] - 1], col[far[t]]
        if c is None or d is None:
            return True
        return len({a, b, c, d}) == 4 if even[t] else {a, b} == {c, d}

    def rec(t):
        if t == m:
            return 1 if ok(0) else 0
        total = 0
        for c in range(4):
            col[t] = c
            if ok(t):
                total += rec(t + 1)
                if limit and total >= limit:
                    break
        col[t] = None
        return total

    col[0] = 0
    return rec(1)


def extends(n, order, i, j, colours):
    """the colours on the edges of H in reading order extend to a proper 4-edge-colouring of R"""
    cycle, paths, _ = trial(n, order, i, j)
    m = len(cycle)
    if len(colours) != m:
        return False
    seen = {x: [] for side in 'uv' for a in range(n) for x in [(side, a)]}
    for t in range(m):
        seen[cycle[t]].append(colours[t])
        seen[cycle[(t + 1) % m]].append(colours[t])
    done = set()
    for x in cycle:
        p = paths[x]
        if (p[-1], x) in done:
            continue
        done.add((x, p[-1]))
        pair = set(range(4)) - set(seen[x])         # the two copies of the first edge of the path
        if len(pair) != 2:
            return False
        for a, b in zip(p, p[1:]):
            seen[a] += sorted(pair)
            seen[b] += sorted(pair)
            pair = set(range(4)) - pair
    # the circuit components of D are even and take {0,1} and {2,3} alternately
    return all(sorted(seen[x]) == [0, 1, 2, 3] for x in seen if seen[x]) and \
        all(len(seen[x]) in (0, 4) for x in seen)


def three_edge_colourable(n, order):
    edges = [(('u', a), ('u', (a + 1) % n)) for a in range(n)]
    edges += [(('v', order[t]), ('v', order[(t + 1) % n])) for t in range(n)]
    edges += [(('u', a), ('v', a)) for a in range(n)]
    at = {}
    for e, (x, y) in enumerate(edges):
        at.setdefault(x, []).append(e)
        at.setdefault(y, []).append(e)
    sequence, seen, queue = [], set(), [('u', 0)]       # edges in breadth-first order
    while queue:
        x = queue.pop(0)
        for e in at[x]:
            if e not in seen:
                seen.add(e)
                sequence.append(e)
                queue.append(edges[e][1] if edges[e][0] == x else edges[e][0])
    col = [None] * len(edges)

    def rec(t):
        if t == len(sequence):
            return True
        e = sequence[t]
        used = {col[f] for x in edges[e] for f in at[x] if col[f] is not None}
        for c in range(3):
            if c not in used:
                col[e] = c
                if rec(t + 1):
                    return True
        col[e] = None
        return False

    return rec(0)


def matchings(n, order):
    """Count perfect matchings, and those whose complement has only even circuits."""
    v = [i + n for i in order]
    neighbours = [{(a + n) % (2 * n)} for a in range(2 * n)]
    for rim in (list(range(n)), v):
        for a, b in zip(rim, rim[1:] + rim[:1]):
            neighbours[a].add(b)
            neighbours[b].add(a)
    free = set(range(2 * n))

    def visit():
        if not free:
            unseen = set(range(2 * n))
            while unseen:
                stack = [unseen.pop()]
                size = 0
                while stack:
                    size += 1
                    new = neighbours[stack.pop()] & unseen
                    unseen.difference_update(new)
                    stack.extend(new)
                if size % 2:
                    return 1, 0
            return 1, 1
        a = min(free)
        free.remove(a)
        total = even = 0
        for b in neighbours[a] & free:
            free.remove(b)
            neighbours[a].remove(b)
            neighbours[b].remove(a)
            m, e = visit()
            total += m
            even += e
            neighbours[b].add(a)
            neighbours[a].add(b)
            free.add(b)
        free.add(a)
        return total, even

    return visit()


def record(n, order, q, k):
    """the record of the block q, ..., q+k-1"""
    pos = {a: t for t, a in enumerate(order)}
    rec = {}
    for b in range(k):
        for a in range(b):
            d = (pos[(q + b) % n] - pos[(q + a) % n]) % n
            rec[(a, b)] = d % 2 + 2 * (d in (1, n - 1))
    return rec


def rule_word(n, order, q, k, i, j):
    """the word of the trial at the positions i < j of the block, found by the rules (R1)-(R4)"""
    rec = record(n, order, q, k)
    pos = {a: t for t, a in enumerate(order)}
    ends = blocks.paths(rec, k, i, j)

    def place(mark):                                # place of the label denoted by an outer mark
        _, a, sign = mark
        lab = order[(pos[(q + a) % n] + (1 if sign == '+' else -1)) % n]
        return (lab - q) % n

    marks = sorted(blocks.outer_marks(ends), key=place)
    return blocks.word(rec, k, i, j, ends, marks)


def graph_word(n, order, x, y):
    """the word of the trial read from u_x along the spoke u_x v_x, letters as in blocks.word"""
    _, _, w = trial(n, order, x, y)
    return [{'A': 'A', 'B': 'B', 'C': 'E', 'E': 'C'}[c] for c in w]


def numbers(text):
    return [int(x) for x in re.findall(r'\d+', text)]


def examples(path):
    src = open(path, encoding='utf-8').read()
    ok = True

    def check(name, value):
        nonlocal ok
        print(('ok    ' if value else 'FAILED') + ' ' + name)
        ok &= bool(value)

    ex = src[src.index(r'\begin{example}\label{ex:trial}'):src.index(r'\end{example}', src.index(r'\label{ex:trial}'))]
    order = numbers(re.search(r'cyclic order\s*\$([\d,]+)\$', ex).group(1))
    word = re.search(r'word is \$([A-Z]+)\$', ex).group(1)
    colours = numbers(re.search(r'colours\s*\\\[\s*([\d,]+)\s*\\\]', ex).group(1))
    cycle, paths, w = trial(9, order, 0, 3)
    check('n = 9: the order is a cyclic order of the nine labels', sorted(order) == list(range(9)))
    check('n = 9: H has length 14', len(cycle) == 14 and '$14$' in ex)
    check('n = 9: the word is ' + word, ''.join(w) == word)
    check('n = 9: the trial is good', blocks.good(w))
    even = sorted(''.join(s + str(a) for s, a in p) for x, p in paths.items()
                  if len(p) % 2 == 1 and x in (('u', 0), ('v', 0), ('u', 3), ('v', 3)))
    check('n = 9: the even paths are u0u1v1, v0v4u4, u3u2v2, v3v5u5',
          even == sorted(['u0u1v1', 'v0v4u4', 'u3u2v2', 'v3v5u5']))
    odd = sorted(p[0][1] for x, p in paths.items() if len(p) == 2 and x[0] == 'u')
    check('n = 9: the odd paths are the spokes 6, 7, 8', odd == [6, 7, 8]
          and all(len(p) % 2 == 1 or len(p) == 2 for p in paths.values()))
    check('n = 9: the printed colours extend to a proper 4-edge-colouring of R',
          extends(9, order, 0, 3, colours))
    sets = []
    for a in (6, 7, 8):
        t = cycle.index(('u', a))
        sets.append({colours[t - 1], colours[t]})
        t2 = cycle.index(('v', a))
        check('n = 9: equal sets at both ends of the spoke %d' % a, sets[-1] == {colours[t2 - 1], colours[t2]})
    check('n = 9: the sets at the spokes 6, 7, 8 are {2,3}, {2,3}, {0,3}', sets == [{2, 3}, {2, 3}, {0, 3}])
    pairs = Counter(frozenset((w[t], w[(t + 1) % 8])) for t in range(8))
    check('n = 9: A and C occupy consecutive places once', pairs[frozenset('AC')] == 1)

    par = src[src.index(r'Let $n=13$ and let $V$ carry'):src.index(r'\section{Alternating paths on the labels}')]
    m = re.search(r'\\\[\s*([\d,]+)\s*\\qquad\\text\{or\}\\qquad\s*([\d,]+)\s*\.\s*\\\]', par)
    first, second = numbers(m.group(1)), numbers(m.group(2))
    word = re.search(r'is \$([A-Z]+)\$ in both', par).group(1)
    colours = numbers(re.search(r'colours\s*\\\[\s*([\d,]+)\s*\\\]', par).group(1))
    totals = numbers(re.search(r'have \$(\d+)\$ and \$(\d+)\$ perfect matchings', par).group())
    counts = numbers(re.search(r'leaves \$(\d+)\$ and \$(\d+)\$\s*colourings', par).group())
    for idx, (name, order) in enumerate((('first', first), ('second', second))):
        cycle, paths, w = trial(13, order, 0, 3)
        check('n = 13, %s order: a cyclic order of the thirteen labels' % name, sorted(order) == list(range(13)))
        check('n = 13, %s order: %d perfect matchings, each with an odd circuit in the complement'
              % (name, totals[idx]), matchings(13, order) == (totals[idx], 0))
        check('n = 13, %s order: not 3-edge-colourable' % name, not three_edge_colourable(13, order))
        check('n = 13, %s order: four even paths, word %s' % (name, word), ''.join(w) == word)
        pairs = Counter(frozenset((w[t], w[(t + 1) % 8])) for t in range(8))
        check('n = 13, %s order: every two letters are consecutive an even number of times' % name,
              all(v % 2 == 0 for v in pairs.values()) and not blocks.good(w))
        count = colour_search(cycle, paths)
        check('n = 13, %s order: %d extendible colourings with first colour fixed'
              % (name, counts[idx]), count == counts[idx])
        print('       n = 13, %s order: colourings of E(H) with both conditions: %d' % (name, 4 * count))
        if name == 'first':
            check('n = 13, first order: R has no proper 4-edge-colouring', count == 0)
        else:
            check('n = 13, second order: the printed colours extend to a proper 4-edge-colouring of R',
                  extends(13, order, 0, 3, colours) and count > 0)
    print('ALL CHECKS PASS' if ok else 'A CHECK FAILED')
    return ok


def small(n):
    total = good_total = 0
    for rest in itertools.permutations(range(1, n)):
        if rest[0] > rest[-1]:
            continue                                # the reversed order gives the same graph
        order = (0,) + rest
        total += 1
        found = False
        for i, j in all_trials(n):
            cycle, paths, w = trial(n, order, i, j)
            if blocks.good(w):
                found = True
                good_total += 1
                if n <= 7:
                    assert colour_search(cycle, paths, limit=1) > 0, (order, i, j)
        assert found, order
    print('n = %d: %d cyclic orders of V, a good trial in each; %d good trials%s'
          % (n, total, good_total, ', each with a proper 4-edge-colouring of R' if n <= 7 else ''))
    return True


def rules(count, seed):
    rng = random.Random(seed)
    compared = 0
    for _ in range(count):
        n = rng.choice(range(5, 43, 2))
        order = list(range(n))
        rng.shuffle(order)
        found = False
        for i, j in all_trials(n):
            if blocks.good(trial(n, order, i, j)[2]):
                found = True
                break
        assert found, (n, order)
        for k in range(2, min(n, 11) + 1):
            for q in range(n):
                rec = record(n, order, q, k)
                assert blocks.admissible(rec, k), (n, order, q, k)
                for i, j in blocks.trials(k):
                    assert rule_word(n, order, q, k, i, j) == \
                        graph_word(n, order, (q + i) % n, (q + j) % n), (n, order, q, k, i, j)
                    compared += 1
    print('%d random graphs: a good trial in each, all records admissible, %d words compared' % (count, compared))
    return True


if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'examples':
        result = examples(sys.argv[2])
    elif mode == 'small':
        n = int(sys.argv[2])
        if n not in (3, 5, 7, 9):
            raise SystemExit("Use small 3, 5, 7 or 9.")
        result = small(n)
    elif mode == 'rules':
        result = rules(int(sys.argv[2]), int(sys.argv[3]))
    else:
        raise SystemExit(__doc__)
    sys.exit(0 if result else 1)
