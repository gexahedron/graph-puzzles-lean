"""Lemma 14.7, step 4: the geometries of the layouts without a direct change, and Table 4.

Input: geometries.json, written by stages.py, and residual.txt, the output of direct.cpp.
The program prints the numbers of remaining layouts and geometries, the rows of Table 4
(row, type I, type J, type K, sum), the sums of the columns, every geometry whose contact
pattern is not in the table, and the number of geometries in the table when two links X at
one pin with different kinds are not distinguished."""
import sys
from collections import Counter,defaultdict
from stages import canon,load_geometries
res=load_geometries()
fn=sys.argv[1] if len(sys.argv)>1 else 'residual.txt'
gs=Counter(int(l.split()[1]) for l in open(fn))
def pat(s):
    L=[]
    for w in s.split():
        L.append((w[0],int(w[1]),int(w[2]) if len(w)>2 else -1))
    return canon(tuple(L))
T=['A03 A12 A14 O3 O5 O5 X0 X2 X4','A05 A12 A34 O1 O3 O5 X0 X2 X4','A03 A12 O1 O3 O5 O5 X0 X2 X4 X4','A05 A12 O1 O3 O3 O5 X0 X2 X4 X4',
'A03 A12 B04 O1 O3 O5 O5 X2 X4','A03 A14 B02 O1 O3 O5 O5 X2 X4','A03 A14 B24 O1 O3 O5 O5 X0 X2']
idx={pat(s):i+1 for i,s in enumerate(T)}; exc=pat('B04 B15 B24 B35 E03 E12')
print('layouts',sum(gs.values()),'geometries',len(gs))
C=defaultdict(Counter); other=[]
for g in gs:
    ty,P,H,K=res[g]; i=idx.get(canon(P))
    if i is None: other.append(g)
    else: C[i][ty]+=1
for i in range(1,8): print(i,*(C[i][t] for t in 'IJK'),sum(C[i].values()))
print('sum',*(sum(C[i][t] for i in C) for t in 'IJK'),sum(sum(c.values()) for c in C.values()))
for g in other: print('OUTSIDE TABLE',('exception pattern' if canon(res[g][1])==exc else 'NEW PATTERN'),res[g],'layouts',gs[g])
def merged(kinds):
    s=set()
    for g in gs:
        ty,P,H,K=res[g]
        if canon(P)==exc: continue
        s.add((ty,H,tuple(sorted(zip(P,map(str,K))) if kinds is None else sorted((l,str(k)) for l,k in zip(P,K)))))
    return len(s)
print('unordered double links:',merged(None))
