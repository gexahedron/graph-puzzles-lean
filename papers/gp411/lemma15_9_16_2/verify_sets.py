"""Lemma 16.2, step 3: a second test of the 537 sets S.

Input: the geometries, through common.py, and sets.txt, the output of hom_sets.cpp. The
program tests for each set that it contains no rigid vertex and has sum one, the conditions
(M1)-(M4), and the bound or the second criterion. It stops at the first set that fails. It
prints how many sets have a bound of at most five and how many need the second criterion, in
total and for each of (E1)-(E4)."""
import re
from collections import Counter,deque
from common import load
from hom_cases import cases
S={int(l.split()[0]):set(map(int,l.split('S:')[1].split())) for l in open('sets.txt')}
C=Counter();k=-1;by=Counter()
for g in load():
    for c,q,d in cases(g):
        k+=1
        if d.excl: continue
        s=S[k];N=len(d.n);assert not s&d.rig and sum(d.sg[v] for v in s)==1
        new=[-x if v in s else x for v,x in enumerate(d.sg)];nb={v:set() for v in range(N)}
        for a,b,_ in d.E: nb[a].add(b);nb[b].add(a)
        assert all(len(nb[v])==(2 if v in d.unk else 3) for v in range(N) if v not in d.rig)   # all neighbours drawn but unknown mates
        assert all(sum(d.sg[v]==d.sg[w] for w in nb[v])<=1 for v in range(N))                 # Sigma legal
        def dist(a):
            D={a:0};Q=deque([a])
            while Q:
                x=Q.popleft()
                for y in nb[x]:
                    if y not in D:D[y]=D[x]+1;Q.append(y)
            return D
        D=[dist(v) for v in range(N)]
        assert not any(len(nb[a]&nb[b])>1 for a in range(N) for b in range(a)) or C.update(['4-circuit in Delta']) is None
        assert not any(nb[a]&nb[b] for a,b,_ in d.E) or C.update(['triangle in Delta']) is None
        ag=[sum(new[w]==new[v] for w in nb[v]) for v in range(N)]
        assert max(ag)<=1 and not any(ag[v] for v in d.unk if v not in s)
        for a in d.unk:
            for b in d.unk:
                if a<b and {a,b}<=s and d.sg[a]==d.sg[b] and D[a][b]>3 and not {a,b}&d.wend: assert not ag[a] and not ag[b]
        ro=[v for v in d.rig if v in d.ordn]
        for a in ro:
            for b in ro:
                if a<b and d.sg[a]==d.sg[b] and min(D[x][y] for x in nb[a] for y in nb[b])>2: assert not(ag[a] and ag[b])
        cut=[e for e in d.E if (e[0] in s)!=(e[1] in s)]
        w=2+sum(d.sg[a]!=d.sg[b] and m!=0 for a,b,m in cut)-sum(d.sg[a]==d.sg[b] and m==1 for a,b,m in cut)-(len(d.wend)==1 and d.wend<=s)
        if w<=5: C['bound<=5']+=1;by[c,'bound']+=1;continue
        assert w<=7
        inn={v for v in d.hub if new[v]>0};o={v for v in d.hub if new[v]<0}
        for a,b,m in d.E:
            if m==1 and new[a]==new[b]: (inn if new[a]>0 else o).update((a,b))
        while True:
            z=(len(inn),len(o))
            for a,b,m in d.E:
                for x,y in((a,b),(b,a)):
                    if x in inn and (m==0 or m==1 and new[x]<0): inn.add(y)
                    if x in o and (m==0 or m==1 and new[x]>0): o.add(y)
            if (len(inn),len(o))==z: break
        assert inn&o; C['second']+=1;by[c,'second']+=1
print(dict(C),dict(by))
