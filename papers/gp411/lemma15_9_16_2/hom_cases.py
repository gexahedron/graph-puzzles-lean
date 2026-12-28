"""Lemma 16.2, step 1: the cases (E1)-(E4) and their graphs Delta (Section 16).

Input: the geometries, through common.py. The program prints the numbers of cases, of cases
excluded because more than two vertices would be ends of the exterior wall, and of remaining
cases, and the numbers of movable vertices. It writes the graphs to cases.txt, the input of
hom_sets.cpp, and the names of their vertices to cases_names.txt."""
from common import *
from collections import Counter
class Dl:
    def __init__(s): s.n=[];s.sg=[];s.hub=set();s.E=[];s.rig=set();s.ordn=set();s.wend=set();s.mate={};s.matched=set()
    def v(s,name,sign,rig=False,ordn=False,matched=False):
        i=len(s.n);s.n.append(name);s.sg.append(sign)
        if rig:s.rig.add(i)
        if ordn:s.ordn.add(i)
        if matched:s.matched.add(i)
        return i
    def e(s,a,b,m): s.E.append((a,b,m))      # m: 1 rim, 0 nonrim, 2 unmarked
def base(g,tl):
    """tl: index of the link whose ordinary vertex is t"""
    d=Dl()
    for p in range(6): d.v('p%d'%p,sg(p))
    for a in range(3): d.v('a%d'%a,1)
    d.v('b',-1)
    for p in range(6): d.e(p,6+p//2,int(p in g.out))
    for a in range(3): d.e(6+a,9,int(a<2))
    if g.ty!='I': d.hub.add(8)
    d.hub|=g.hubpins
    d.m={};d.o={}
    for i,L in enumerate(g.links):
        if L.t=='A': d.e(L.p,L.q,int(L.r1))
        else:
            if L.t in 'BX':
                m=d.m[i]=d.v('m%d'%i,1,matched=True)
                if L.k=='h': d.hub.add(m)
                if L.k=='w': d.wend.add(m)
                d.e(L.p,m,int(L.r1))
                if L.t=='B': d.e(L.q,m,int(L.r2))
            if L.t in 'OX':
                o=d.o[i]=d.v('t' if i==tl else 'o%d'%i,-1,rig=i!=tl,ordn=True)
                d.e(L.p if L.t=='O' else m,o,int(L.ro))
    return d
def rel(d,i,rig=False):
    m=d.m[i];r=d.v('rel%d'%i,1,rig=rig,matched=True)
    w=m in d.wend; d.e(m,r,int(w))
    if w: d.wend.add(r)
    d.mate[m]=r;d.mate[r]=m
    return r
def finish(d):
    old=[m for m in d.m.values() if m in d.wend]
    d.excl=len(d.wend)>2
    if not d.excl and len(old)==2:      # both ends of the wall are old singletons
        a,b=old; d.e(a,b,1); d.mate[a]=b;d.mate[b]=a
    d.unk=[v for v in d.matched if v not in d.mate]
    d.onewall=[w for w in d.wend] if len(d.wend)==1 else []
    return d
def cases(g):
    typ=lambda p:''.join(sorted(g.links[i].t for i in g.at[p]))
    for p in (1,3,5):
        if typ(p)!='AO': continue
        iA=[i for i in g.at[p] if g.links[i].t=='A'][0]; iO=[i for i in g.at[p] if g.links[i].t=='O'][0]
        L=g.links[iA]; q=L.p+L.q-p
        im=[i for i in g.at[q] if i!=iA][0]; assert g.links[im].t in 'BX'
        d=base(g,iO); t=d.o[iO]; r=rel(d,im); n=d.v('n',-1,matched=True)
        y=d.v('nbt',1,True,True); z=d.v('tip',1,True,True)
        d.e(t,r,2);d.e(t,y,2);d.e(r,n,2);d.e(n,z,2)
        yield 'E1',q,finish(d)
    for q in (0,2,4):
        if typ(q)!='BX': continue
        iB=[i for i in g.at[q] if g.links[i].t=='B'][0]; iX=[i for i in g.at[q] if g.links[i].t=='X'][0]
        for c in ('E2','E3'):
            d=base(g,iX); t=d.o[iX]; r=rel(d,iB); n=d.v('n',-1,matched=True); y=d.v('nbt',1,True,True)
            z=d.v('tip',1,True,True) if c=='E2' else rel(d,iX,True)
            d.e(t,r,2);d.e(t,y,2);d.e(r,n,2);d.e(n,z,2)
            yield c,q,finish(d)
        d=base(g,iX); t=d.o[iX]; R=[rel(d,iB,True),rel(d,iX,True)]
        for i in (0,1):
            f=d.v('f%d'%i,1,ordn=True);d.e(t,f,2)
            n=d.v('n%d'%i,-1,matched=True);n1=d.v("n%d'"%i,-1,matched=True)
            d.e(f,n,2);d.e(f,n1,2);d.e(n,R[i],2); z=d.v('tip%d'%i,1,True,True); d.e(n1,z,2)
        yield 'E4',q,finish(d)
if __name__=='__main__':
    C=Counter();X=Counter();mv=Counter();f=open('cases.txt','w');nm=open('cases_names.txt','w');k=0
    for g in load():
        for c,q,d in cases(g):
            C[c]+=1;X[c]+=d.excl
            if not d.excl: mv[len(d.n)-len(d.rig)]+=1
            N=len(d.n);assert len({frozenset(e[:2]) for e in d.E})==len(d.E)
            print(k,int(d.excl),N,len(d.E),file=f)
            for v in range(N): print(d.sg[v],int(v in d.rig),int(v in d.ordn),int(v in d.unk),int(v in d.hub),int(v in d.wend),int(v in d.onewall),file=f)
            for e in d.E: print(*e,file=f)
            print(k,c,'q=%d'%q,'EXCL' if d.excl else '',g.name,'|',' '.join('%d=%s'%x for x in enumerate(d.n)),file=nm);k+=1
    print('cases',dict(C),'total',k,'excluded',sum(X.values()),dict(X),'left',k-sum(X.values()),'movable (non-excluded)',dict(mv))
