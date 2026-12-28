"""Section 5, "The patterns": the 21900 patterns of links between six pins.

No input. The program lists all patterns, selects those with the six properties of
Lemma 5.15 and applies the test (T1)-(T5) to every non-empty set C of pins. It prints the
numbers of patterns, the patterns for which the test fails for every C, with their class
(R1), (R2) or (R3), and for every other pattern one successful set C with a filling and its
number of walls. The lines "omitting" and "without" give the counts when one property or one
condition is dropped. They are additional information and are not used in the paper."""
from itertools import product, combinations
from collections import Counter
T=[-1,1,-1,1,-1,1]                      # sign of pins 0..5; row of p = p//2
row=lambda p:p//2
NONRIM=[(),((0,3),),((0,5),),((4,3),),((0,5),(4,3))]
def arrangements():
    for order in ((1,2),(2,1)):
        for k in range(3):
            B1=[0,*order[:k],3]; B2=[4,*order[k:],5]
            yield (tuple(B1),tuple(B2))
def types(p,q):
    t=['OO','OX','XO','XX']
    if T[p]==T[q]: t.append('B')
    elif row(p)!=row(q): t+=['A','E']
    return t
class Pat:
    """links: list of (p,q,type,isgap); q=None for a nonrim edge to an ordinary vertex"""
    def __init__(s,arr,nr,gaps,ty):
        s.arr,s.nr,s.gaps,s.ty=arr,nr,gaps,ty
        s.links=[(p,q,t,True) for (p,q),t in zip(gaps,ty)]+[(p,q,'A',False) for p,q in nr]
        used={x for e in nr for x in e}
        s.links+=[(p,None,'O',False) for p in (0,3,4,5) if p not in used]
        s.at=[[] for _ in range(6)]      # (letter, link index)
        for i,(p,q,t,g) in enumerate(s.links):
            if t in('OO','OX','XO','XX'): s.at[p].append((t[0],i)); s.at[q].append((t[1],i))
            elif q is None: s.at[p].append(('O',i))
            else: s.at[p].append((t,i)); s.at[q].append((t,i))
        assert all(len(a)==2 for a in s.at)
    def other(s,p,i): return next(a for a in s.at[p] if a[1]!=i)
    def end(s,i,p): a=s.links[i]; return a[1] if a[0]==p else a[0]
    def __str__(s):
        return ' '.join(f"{p}{q}:{t}" for (p,q),t in zip(s.gaps,s.ty))+'  | nonrim A: '+(','.join(f"{p}{q}" for p,q in s.nr) or '-')
def allpatterns():
    for arr in arrangements():
        gaps=[(P[i],P[i+1]) for P in arr for i in range(len(P)-1)]
        for nr in NONRIM:
            for ty in product(*[types(*g) for g in gaps]): yield Pat(arr,nr,gaps,ty)
# ---- the six properties; each returns True if satisfied
def P1(s):
    A=[frozenset(l[:2]) for l in s.links if l[2]=='A']
    if len(set(A))<len(A): return False
    N=[{q for e in A if p in e for q in e if q!=p} for p in range(6)]
    return not any(T[p]==T[q] and len(N[p]&N[q])>=2 for p,q in combinations(range(6),2))
def P2(s):
    for a in s.at:
        for x,y in ((a[0][0],a[1][0]),(a[1][0],a[0][0])):
            if x=='O' and y not in 'OA': return False
            if x=='E' and y not in 'BX': return False
    return True
def closing(s,linktypes,letters,want):
    for i,(p,q,t,g) in enumerate(s.links):
        if q is None or t not in linktypes: continue
        a,b=s.other(p,i),s.other(q,i)
        if a[0] in letters and b[0] in letters:
            if a[0]!=want or b[0]!=want: return False
            third={0,1,2}-{row(p),row(q)}
            r1,r2=s.end(a[1],p),s.end(b[1],q)
            if {row(r1),row(r2)}!=third or r1==r2: return False
    return True
def P3(s): return closing(s,('A',),'AO','A')
def P4(s): return closing(s,('A','E'),'BX','B')
def P5(s):
    for p,q in combinations(range(6),2):
        if T[p]!=T[q] and row(p)!=row(q) and all(a[0] in 'BX' for a in s.at[p]+s.at[q]):
            t=3-row(p)-row(q)
            for v in(p,q):
                if not any(L=='B' and row(s.end(i,v))==t for L,i in s.at[v]): return False
    return True
def P6(s):
    for sg in(1,-1):
        c=[p for p in range(6) if T[p]==sg and all(a[0]=='O' for a in s.at[p])]
        if len(c)>1: return False
        if c:
            for e in(0,3,4,5):
                if T[e]==sg and not any(L=='O' and not s.links[i][3] for L,i in s.at[e]): return False
    return True
PROPS=[P1,P2,P3,P4,P5,P6]
# ---- the test
def test(s,C,skip=()):
    """returns the list of (arm signs, centre, wall count) that satisfy (T1)-(T5), or []"""
    if any(L=='E' for p in C for L,i in s.at[p]): return []
    agr=[0]*6; base=0; ords=[]; sing={}   # sing: key -> [sign, adjacent pins, receives an agreement]
    for i,(p,q,t,g) in enumerate(s.links):
        ends=[v for v in(p,q) if v in C]
        if t=='A':
            if len(ends)==1: agr[p]+=1; agr[q]+=1; base+=g
        elif t=='B':
            if ends: sing[i]=[-T[p],{p,q},len(ends)==1]
            if len(ends)==1: agr[p if q in C else q]+=1; base+=1
        else:
            for v in ends:
                L=next(L for L,j in s.at[v] if j==i)
                if L=='O': agr[v]+=1; ords.append((-T[v],v,i,g)); base+=g
                elif L=='X': sing[i,v]=[-T[v],{v},True]; ords.append((T[v],v,i,g)); base+=1
    tS=sum(T[p] for p in C)+sum(x[0] for x in sing.values())
    if 'T1' not in skip and (max(agr)>1 or abs(tS)>1): return []
    if 'T2' not in skip:
        for a,b in combinations(ords,2):
            if a[0]==b[0] and a[1]!=b[1] and (a[2]==b[2] or not a[3] or not b[3]): return []
    if 'T3' not in skip:
        for a,b in combinations(sing.values(),2):
            if a[0]==b[0] and not a[1]&b[1] and (a[2] or b[2]): return []
    new=[-T[p] if p in C else T[p] for p in range(6)]
    out=[]
    for arms in product((1,-1),repeat=3):
        c=2*tS-sum(arms)
        if abs(c)!=1: continue
        ap=[new[p]==arms[row(p)] for p in range(6)]; ca=[c==x for x in arms]
        if any(agr[p]+ap[p]>1 for p in range(6)) or sum(ca)>1: continue
        if any(ap[2*r]+ap[2*r+1]+ca[r]>1 for r in range(3)): continue
        w=base+ap[0]+ap[3]+ap[4]+ap[5]+ca[0]+ca[1]
        if w<=6 or 'T5' in skip: out.append((arms,c,w))
    return out
SETS=[frozenset(c) for n in range(1,7) for c in combinations(range(6),n)]
def good(s,**k): return [C for C in SETS if test(s,C,**k)]
def kind(s):
    A=[l for l in s.links if l[2]=='A']
    if len(A)==len(s.links): return 'R1'
    if s.gaps==[(0,3),(4,1),(1,2),(2,5)] and s.ty==('OO','A','XX','A') and not s.nr: return 'R2'
    pins=[p for l in A for p in l[:2]]
    if len(A)==3 and sorted(pins)==list(range(6)):
        O=[]
        for i,l in enumerate(s.links):
            if l[2]!='A': continue
            d={s.other(p,i)[0]:p for p in l[:2]}
            if set(d)!={'O','X'}: return '?'
            O.append(T[d['O']])
        return 'R3 one sign' if len(set(O))==1 else 'R3 both signs'
    return '?'
def symm(s):
    m=[3,2,1,0,5,4]
    links=[]
    for p,q,t,g in s.links:
        links.append((m[p],None if q is None else m[q],t,g))
    can=set()
    for p,q,t,g in links:
        if q is not None and q<p: p,q=q,p; t=t[::-1]
        can.add((p,q,t,g))
    return frozenset(can)
def key(s):
    can=set()
    for p,q,t,g in s.links:
        if q is not None and q<p: p,q=q,p; t=t[::-1]
        can.add((p,q,t,g))
    return frozenset(can)
if __name__=='__main__':
    AP=list(allpatterns()); print('patterns',len(AP),' distinct',len({key(s) for s in AP}))
    print('arrangements',Counter(s.arr for s in AP))
    ok=[s for s in AP if all(P(s) for P in PROPS)]
    print('six properties:',len(ok))
    for i,P in enumerate(PROPS): print('  omitting',i+1,':',sum(all(R(s) for R in PROPS if R is not P) for s in AP),'  alone:',sum(P(s) for s in AP))
    assert {key(s) for s in ok}=={symm(s) for s in ok}; print('  set invariant under the symmetry')
    G={id(s):good(s) for s in ok}
    print('test succeeds:',sum(bool(G[id(s)]) for s in ok),' fails:',sum(not G[id(s)] for s in ok))
    res=[s for s in ok if not G[id(s)]]
    assert {key(s) for s in res}=={symm(s) for s in res}; print('  residual set invariant under the symmetry')
    print(Counter(kind(s) for s in res))
    for s in res: print('  ',kind(s),' ',s)
    print('one-sign residuals with nonrim {05,43}:',sum(kind(s)=='R3 one sign' and len(s.nr)==2 for s in res))
    print('-- succeeding patterns with a smallest C, a filling (signs of the arms of the rows 0,1,2; centre; walls)')
    for s in ok:
        if G[id(s)]: C=G[id(s)][0]; print('  ',s,'  C=',sorted(C),test(s,C)[0],' #C:',len(G[id(s)]))
    print('-- number of succeeding patterns when one condition is dropped')
    for k in('T1','T2','T3','T5'): print('  without',k,sum(bool(good(s,skip=(k,))) for s in ok))
