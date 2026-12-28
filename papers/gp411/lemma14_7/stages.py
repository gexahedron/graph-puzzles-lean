"""Lemma 14.7, step 1: contact patterns and geometries of the six pins (Section 14).

No input. The program prints the numbers of contact patterns and of geometries after each
elimination, up to the wall counts (W1)-(W4), and writes the remaining 1700 geometries to
geometries.json. A geometry is stored as [type, links, pins that are hubs, kinds].
A link is a tuple (type, p, q) with q = -1 for the links O and X."""
import itertools, json
from collections import Counter, defaultdict
sg=lambda p: 1 if p%2 else -1
row=lambda p:p//2
PAIRS=[(p,q) for p in range(6) for q in range(p+1,6) if row(p)!=row(q)]
OPP=[e for e in PAIRS if sg(e[0])!=sg(e[1])]; EQ=[e for e in PAIRS if sg(e[0])==sg(e[1])]

def ends(l): return [l[1]] if l[2]<0 else [l[1],l[2]]
def patterns():
    res=set()
    cand=[('A',)+e for e in OPP]+[('B',)+e for e in EQ]+[('E',)+e for e in OPP]
    def rec(i,deg,cur):
        if i==len(cand):
            opts=[]
            for p in range(6):
                k=2-deg[p]
                opts.append([[ (t,p,-1) for t in c] for c in itertools.combinations_with_replacement('OX',k)])
            for ch in itertools.product(*opts):
                L=cur+[x for c in ch for x in c]
                ok=True
                for p in range(6):
                    T={l[0] for l in L if p in ends(l)}
                    if 'O' in T and T&set('BXE'): ok=False
                    if 'E' in T and T&set('AO'): ok=False
                if ok: res.add(tuple(sorted(L)))
            return
        l=cand[i]
        for m in range(0,(2 if l[0]=='E' else 1)+1):
            if m and (deg[l[1]]+m>2 or deg[l[2]]+m>2): break
            d=list(deg); d[l[1]]+=m; d[l[2]]+=m
            rec(i+1,d,cur+[l]*m)
    rec(0,[0]*6,[])
    return res
SYMS=[]
for perm in itertools.permutations(range(3)):
    for rev in (0,1):
        SYMS.append(tuple(2*perm[p//2]+((p%2)^rev) for p in range(6)))
def act(g,P):
    out=[]
    for t,p,q in P:
        if q<0: out.append((t,g[p],-1))
        else: a,b=g[p],g[q]; out.append((t,min(a,b),max(a,b)))
    return tuple(sorted(out))
canon=lambda P:min(act(g,P) for g in SYMS)

def good(P):
    adj=defaultdict(set); B=set()
    for t,p,q in P:
        if t=='A': adj[p].add(q); adj[q].add(p)
        if t=='B': B.add((p,q))
    for p in range(6):
        for q in range(p+1,6):
            c=len(adj[p]&adj[q])
            if c>=2 or (c and (p,q) in B): return False
    def other(p,i):
        r=[j for j in range(len(P)) if j!=i and p in ends(P[j])]; assert len(r)==1; return P[r[0]]
    far=lambda l,p:(l[2] if l[1]==p else l[1]) if l[2]>=0 else None
    for i,l in enumerate(P):
        if l[0] not in 'AE': continue
        p,q=l[1],l[2]; third={x for x in range(6) if row(x) not in (row(p),row(q))}
        a,b=other(p,i),other(q,i)
        if l[0]=='E':
            if not(a[0]=='B'==b[0] and {far(a,p),far(b,q)}==third): return False
        else:
            if a[0] in 'AO' and b[0] in 'AO' and not(a[0]=='A'==b[0] and {far(a,p),far(b,q)}==third): return False
            if a[0] in 'BX' and b[0] in 'BX' and not(a[0]=='B'==b[0] and {far(a,p),far(b,q)}==third): return False
    return True

def admissible(P):
    """yield (Q,tauS,leaving) ; leaving = list of (link index, pin in Q)"""
    for mask in range(1,64):
        Q=[p for p in range(6) if mask>>p&1]
        lv=[];s=sum(map(sg,Q));sing=[];Es=[];cnt=[0]*6;opens=[]
        for i,l in enumerate(P):
            e=ends(l);inn=[p for p in e if mask>>p&1]
            if not inn: continue
            if l[0] in 'BX': s-=sg(inn[0]); sing.append(i)
            if l[0]=='E': Es.append(i)
            if l[2]<0 or len(inn)==1:
                p=inn[0]; lv.append((i,p))
                if l[0] in 'AO': cnt[p]+=1
                if l[2]<0: opens.append(((-sg(p) if l[0]=='O' else sg(p)),p))
                else: cnt[l[1]+l[2]-p]+=1
        if abs(s)>1 or max(cnt)>1: continue
        if any(a[0]==b[0] and a[1]!=b[1] for a,b in itertools.combinations(opens,2)): continue
        lvs={i for i,_ in lv}
        ok=True
        for a,b in itertools.combinations(sing,2):
            if sg(P[a][1])!=sg(P[b][1]): continue
            if any(mask>>p&1 for p in set(ends(P[a]))&set(ends(P[b]))): continue
            if a in lvs or b in lvs: ok=False
        for c in Es:
            if c in lvs and (len(Es)>1 or sing): ok=False
            for m in sing:
                if m in lvs and not any(mask>>p&1 and p in ends(P[c]) for p in ends(P[m])): ok=False
        if ok: yield mask,s,lv,cnt
def fillings(mask,s,cnt):
    new=[-sg(p) if mask>>p&1 else sg(p) for p in range(6)]
    for t in itertools.product((1,-1),repeat=3):
        c=2*s-sum(t)
        if abs(c)!=1: continue
        ag=[p for p in range(6) if new[p]==t[p//2]]
        if any(cnt[p] for p in ag): continue
        if sum(x==c for x in t)>1: continue
        if any(sum(p//2==a for p in ag)+(t[a]==c)>1 for a in range(3)): continue
        yield t,c,ag

OUT={'I':(0,3,4,5),'J':(0,2),'K':(0,3)}
HS={'I':(1,-1),'J':(1,),'K':(-1,)}
def geometries(ty,P):
    """yield (hubpins, kinds) ; kinds[i]=(kind, rimflag at first pin, rimflag at second pin)"""
    out=OUT[ty]; inc=[[i for i,l in enumerate(P) if p in ends(l)] for p in range(6)]
    hubsets=[()] if ty!='I' else [(),(1,),(2,),(1,2)]
    seen=set()
    for H in hubsets:
        if any(P[i][0] not in 'AO' for p in H for i in inc[p]): continue
        ch=[]
        for p in out:
            a,b=inc[p][0],inc[p][-1]
            if a==b: raise Exception
            ch.append([a] if P[a]==P[b] and P[a][2]<0 else [a,b])
        for non in itertools.product(*ch):
            nr=dict(zip(out,non))
            rim=lambda i,p: False if p in H else (nr[p]!=i if p in nr else True)
            opts=[]
            for i,l in enumerate(P):
                r=[rim(i,p) for p in ends(l)]; o=[]
                r2=tuple(r)+(None,)*(2-len(r))
                if l[0] in 'AO':
                    if len(set(r))==1 and not(l[0]=='A' and l[1] in H and l[2] in H): o.append(('r' if r[0] else 'n',)+r2)
                elif l[0] in 'BX':
                    ms=-sg(l[1])
                    if all(r): o.append(('r',)+r2)
                    if not any(r) and ms in HS[ty]: o.append(('h',)+r2)
                    if ty=='K' and ms==1 and (l[0]=='X' or r[0]!=r[1]): o.append(('w',)+r2)
                else:
                    if all(r): o.append(('r',)+r2)
                    elif any(r) and ty=='K':
                        p=l[1] if not r[0] else l[2]
                        o.append(('w' if sg(p)==-1 else 'hw',)+r2)
                opts.append(o)
            for K in itertools.product(*opts):
                hs=[sg(p) for p in H]+[-sg(P[i][1]) for i,k in enumerate(K) if k[0]=='h']+[-1 for k in K if k[0]=='hw']
                if len(set(hs))<len(hs): continue
                if sum(k[0] in('w','hw') for k in K)>2: continue
                if not g5(ty,P,H,K,out): continue
                yield H,K
def g5(ty,P,H,K,out):
    par=list(range(6))
    def f(x):
        while par[x]!=x:x=par[x]
        return x
    es=[(l[1],l[2],l[0]) for l,k in zip(P,K) if l[2]>=0 and k[0]=='r']
    for a,b,_ in es: par[f(a)]=f(b)
    for r in set(f(p) for p in range(6) if p not in H):
        V=[p for p in range(6) if f(p)==r]; E=[e for e in es if f(e[0])==r]
        o=[p for p in V if p in out]
        if len(E)>=len(V):
            if o: return False
            if all(e[2]=='A' for e in E) and len(V)<6: return False
        if ty=='K' and len(o)>1: return False
        if ty=='I' and (len(o)>2 or {0,3}<=set(o) or {4,5}<=set(o)): return False
    return True
def leavrim(P,K,i,p):
    k=K[i];t=P[i][0]
    if k[0]=='r': return 1
    if k[0] in 'nh' and k[0]!='hw': return 0
    if t=='E': return 1
    return 0 if k[1 if P[i][1]==p else 2] else 1
def walltest(ty,P,K,A):
    ws=[i for i,k in enumerate(K) if k[0] in('w','hw')]
    for mask,s,lv,cnt,fil in A:
        base=1 if ty=='K' else 0
        if len(ws)==1 and any(mask>>p&1 for p in ends(P[ws[0]])): base=0
        base+=sum(leavrim(P,K,i,p) for i,p in lv)
        for t,c,ag in fil:
            w=base+sum(p in OUT[ty] for p in ag)+(t[0]==c)+(t[1]==c)
            if w<=5: return True
            if w<=7 and c in t[:2] and (ty!='I' or any(p>=4 for p in ag)): return True
    return False

def load_geometries(fn='geometries.json'):
    tup=lambda x: tuple(map(tup,x)) if isinstance(x,list) else x
    return [tup(g) for g in json.load(open(fn))]

if __name__=='__main__':
    allp=patterns(); cl={canon(P) for P in allp}
    print('labelled patterns',len(allp),'classes',len(cl))
    g=sorted(P for P in cl if good(P)); print('good',len(g))
    rem=[]
    for P in g:
        bad=any(len(lv)<=2 and next(fillings(m,s,cnt),None) for m,s,lv,cnt in admissible(P))
        if not bad: rem.append(P)
    print('remaining patterns',len(rem))
    NS={'I':(3,2,1,0,5,4),'J':(2,3,0,1,4,5),'K':(0,1,2,3,4,5)}
    G=[];res=[];nplaced=Counter()
    for pi,P0 in enumerate(rem):
        for ty in 'IJK':
            im=set(act(h,P0) for h in SYMS)
            im=sorted({min(x,act(NS[ty],x)) for x in im})
            for P in im:
                nplaced[ty]+=1
                A=[(m,s,lv,cnt,list(fillings(m,s,cnt))) for m,s,lv,cnt in admissible(P)]
                for H,K in geometries(ty,P):
                    G.append((ty,P,H,K))
                    if not walltest(ty,P,K,A): res.append((ty,P,H,K))
    print('placed',nplaced,'geometries',len(G),Counter(x[0] for x in G))
    print('after wall test',len(res),Counter(x[0] for x in res))
    with open('geometries.json','w') as f: f.write('[\n'+',\n'.join(json.dumps(g) for g in res)+'\n]\n')
