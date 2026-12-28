"""Lemmas 15.9 and 16.2: the 214 geometries of Lemma 14.7, normalised as at the start of Section 15.

Input: geometries.json and residual.txt in ../lemma14_7, written by the programs there.
Links O are at positive pins and links B, X at negative pins; all signs are negated if
necessary, and then the pin p becomes p^1. The other programs import this file. Run by
itself it prints the number of geometries and the number of choices of a geometry and a
pin q."""
import sys,os
D=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','lemma14_7'); sys.path.insert(0,D)
from stages import canon,OUT,HS,load_geometries
sg=lambda p:1 if p%2 else -1
class Geo: pass
def load():
    res=load_geometries(D+'/geometries.json')
    ids=sorted({int(l.split()[1]) for l in open(D+'/residual.txt')})
    T=['A03 A12 A14 O3 O5 O5 X0 X2 X4','A05 A12 A34 O1 O3 O5 X0 X2 X4','A03 A12 O1 O3 O5 O5 X0 X2 X4 X4','A05 A12 O1 O3 O3 O5 X0 X2 X4 X4',
    'A03 A12 B04 O1 O3 O5 O5 X2 X4','A03 A14 B02 O1 O3 O5 O5 X2 X4','A03 A14 B24 O1 O3 O5 O5 X0 X2']
    pat=lambda s:canon(tuple((w[0],int(w[1]),int(w[2]) if len(w)>2 else -1) for w in s.split()))
    idx={pat(s):i+1 for i,s in enumerate(T)}
    out=[]
    for g in ids:
        ty,P,H,K=res[g]
        if canon(P) not in idx: continue
        s=1 if all(l[1]%2==1 for l in P if l[0]=='O') else -1
        assert all(sg(l[1])==s for l in P if l[0]=='O') and all(sg(l[1])==-s for l in P if l[0] in 'BX')
        f=(lambda p:p) if s==1 else (lambda p:p^1)
        o=Geo(); o.id=g;o.ty=ty;o.row=idx[canon(P)];o.neg=(s==-1)
        o.out={f(p) for p in OUT[ty]}; o.hubpins={f(p) for p in H}
        o.exthubs=[s*e for e in HS[ty]]            # signs of the exterior hubs
        o.wall=s if ty=='K' else 0                  # sign of the exterior wall
        o.links=[]
        for l,k in zip(P,K):
            L=Geo(); L.t=l[0]; L.p=f(l[1]); L.q=f(l[2]) if l[2]>=0 else None; L.k=k[0]; L.r1=k[1]
            L.r2=k[2] if l[2]>=0 else None
            if L.t=='X': L.ro=(k[0]=='r') or (k[0]=='w' and not k[1])
            if L.t=='O': L.ro=k[1]
            o.links.append(L)
        o.at={p:[i for i,L in enumerate(o.links) if p in (L.p,L.q)] for p in range(6)}
        o.name='%s row%d id%d%s '%(ty,o.row,g,' negated' if o.neg else '')+' '.join('%s%d%s:%s%s'%(L.t,L.p,'' if L.q is None else L.q,L.k,''.join('RN'[not x] for x in (L.r1,L.r2) if x is not None)) for L in o.links)
        out.append(o)
    return out
if __name__=='__main__':
    G=load();print('geometries:',len(G))
    n=0
    for g in G:
        for q in (0,2,4):
            t=''.join(sorted(g.links[i].t for i in g.at[q]))
            n+= t in('AX','AB','BX')
    print('choices (geometry,q):',n)
