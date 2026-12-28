"""Lemma 14.7, step 2: assignments (I1)-(I4), layouts (L1)-(L3), possible layouts (D1)-(D4).

Input: geometries.json, written by stages.py. The program prints the numbers of assignments,
of layouts and of possible layouts, and how many layouts fail first at each of (D1)-(D4).
It writes the graphs drawn for the possible layouts to layouts.txt (35 MB), the input of
direct.cpp."""
import itertools
from collections import Counter, defaultdict
from stages import sg,row,ends,OUT,HS,load_geometries
res=load_geometries()
def assignments(ty,P,H,K):
    clear=[p for p in range(6) if sum(1 for l in P if l[0]=='O' and l[1]==p)==2]
    must=[i for i,l in enumerate(P) if l[0]=='O' and l[1] in clear]
    allL=[i for i,l in enumerate(P) if l[0] in 'OX']
    A={(l[1],l[2]) for l in P if l[0]=='A'}
    es=lambda i:-sg(P[i][1]) if P[i][0]=='O' else sg(P[i][1])
    def okset(F):
        if len({es(i) for i in F})>1 or len({P[i][1] for i in F})<len(F): return False
        for i in F:
            for j in F:
                if P[i][0]=='X' and P[j][0]=='O':
                    p,q=P[i][1],P[j][1]
                    if (min(p,q),max(p,q)) in A: return False
        return True
    def rec(todo,used,cur):
        if not todo: yield list(cur); return
        i=todo[0]
        rest=[j for j in allL if j not in used and j!=i]
        for n in range(3):
            for c in itertools.combinations(rest,n):
                F=tuple(sorted((i,)+c))
                if not okset(F): continue
                pins={P[j][1] for j in F if P[j][0]=='O'}
                if any(len(pins&{P[j][1] for j in F2 if P[j][0]=='O'})>1 for F2 in cur): continue
                yield from rec([j for j in todo if j not in F],used|set(F),cur+[F])
    base=set([sg(p) for p in H]+[-sg(P[i][1]) for i,k in enumerate(K) if k[0]=='h']+[-1 for k in K if k[0]=='hw'])
    nw=sum(k[0] in('w','hw') for k in K)
    def nonrim(i):
        k=K[i]
        return k[0] in('n','h') or (P[i][0]=='X' and k[0]=='w' and k[1])
    for Fs in rec(must,set(),[]):
        op=[]
        for F in Fs:
            nu=sum(map(nonrim,F));e=es(F[0]);o=[]
            if nu==1:o.append('r')
            if nu==0 and len(F)<=2:
                if -e in HS[ty] and -e not in base:o.append('h')
                if e==-1 and ty=='K':o.append('w')
            if nu==len(F)>=2 and not any(K[i][0]=='h' or P[i][1] in H for i in F) and e in HS[ty] and e not in base:
                if len(F)==3 or (e==-1 and ty=='K'):o.append('u')
            op.append(o)
        E=[es(F[0]) for F in Fs]
        for ks in itertools.product(*op):
            hc=Counter(-e for e,k in zip(E,ks) if k=='h'); uc=Counter(e for e,k in zip(E,ks) if k=='u')
            if any(v>2 for v in hc.values()) or any(v>1 for v in uc.values()) or set(hc)&set(uc): continue
            ww=nw+sum(k=='w' or (k=='u' and len(F)==2) for k,F in zip(ks,Fs))
            if ww>2: continue
            yield Fs,E,ks,nw
def layouts(ty,Fs,E,ks,nw):
    """slots: (isolate, kind, nonrim)"""
    per=[]
    for a,(F,e,k) in enumerate(zip(Fs,E,ks)):
        n=3-len(F); fix=[]
        if k in 'hw': fix=[(a,k,True)]
        if k=='u' and n: fix=[(a,'w',True)]
        m=n-len(fix)
        ch='rw' if ty=='K' and e==-1 and k!='w' else 'r'
        per.append([fix+[(a,c,False) for c in cc] for cc in itertools.combinations_with_replacement(ch,m)])
    for c in itertools.product(*per):
        S=[s for x in c for s in x]
        cand=[]
        for i,j in itertools.combinations(range(len(S)),2):
            a,b=S[i],S[j]
            if a[1]==b[1] and a[0]!=b[0] and E[a[0]]==E[b[0]] and (a[1]!='w' or a[2]!=b[2]): cand.append((i,j))
        seen=set()
        def rec(k,used,isop,cur):
            if k==len(cand): yield tuple(cur); return
            yield from rec(k+1,used,isop,cur)
            i,j=cand[k]; pr=(S[i][0],S[j][0])
            if i not in used and j not in used and pr not in isop:
                yield from rec(k+1,used|{i,j},isop|{pr},cur+[(i,j)])
        for M in rec(0,frozenset(),frozenset(),[]):
            key=tuple(sorted((S[i],S[j]) for i,j in M))
            if key in seen: continue
            seen.add(key)
            hs=[i for i in range(len(S)) if S[i][1]=='h']
            if any(E[S[i][0]]==E[S[j][0]] and (i,j) not in M for i,j in itertools.combinations(hs,2)): continue
            nws=sum(s[1]=='w' for s in S)-sum(S[i][1]=='w' for i,j in M)
            if nw+nws>2: continue
            yield S,M
def draw(ty,P,H,K,Fs,E,ks,S,M):
    # vertices 0-5 pins, 6,7,8 arms, 9 centre
    name=['p%d'%i for i in range(6)]+['a0','a1','a2','c']; sign=[sg(p) for p in range(6)]+[0]*4
    cls=['P']*6+['T']*4; ed=[]; hubs=set(H); wall=[]
    if ty!='I': hubs.add(8)
    for p in range(6): ed.append((p,6+p//2,p in OUT[ty]))
    ed+= [(6,9,True),(7,9,True),(8,9,False)]
    def new(n,s,c): name.append(n);sign.append(s);cls.append(c);return len(name)-1
    iso=[new('f%d'%a,E[a],'F') for a in range(len(Fs))]
    for a,k in enumerate(ks):
        if k=='u': hubs.add(iso[a])
    where={i:iso[a] for a,F in enumerate(Fs) for i in F}
    for i,(l,k) in enumerate(zip(P,K)):
        if l[0]=='A': ed.append((l[1],l[2],k[0]=='r'))
        elif l[0]=='O':
            o=where.get(i); o=new('o%d'%i,-sg(l[1]),'O') if o is None else o
            ed.append((l[1],o,k[0]=='r'))
        elif l[0] in 'BX':
            m=new('m%d'%i,-sg(l[1]),'M')
            if k[0]=='h': hubs.add(m)
            if k[0]=='w': wall.append(m)
            ed.append((l[1],m,k[1]))
            if l[0]=='B': ed.append((l[2],m,k[2]))
            else:
                o=where.get(i); o=new('o%d'%i,sg(l[1]),'O') if o is None else o
                ed.append((m,o,k[0]=='r' or (k[0]=='w' and not k[1])))
    pair={j for _,j in M}; mate={i:j for i,j in M}
    for i,s in enumerate(S):
        if i in pair: continue
        m=new('s%d'%i,-E[s[0]],'M')
        if s[1]=='h':hubs.add(m)
        if s[1]=='w':wall.append(m)
        ed.append((iso[s[0]],m,not s[2]))
        if i in mate: t=S[mate[i]]; ed.append((iso[t[0]],m,not t[2]))
        else:
            o=new('q%d'%i,E[s[0]],'O')
            ed.append((m,o,s[1]=='r' or (s[1]=='w' and s[2])))
    if len(wall)==2: ed.append((wall[0],wall[1],True))
    return name,sign,cls,ed,hubs,wall
stat=Counter()
def possible(ty,P,K,D):
    name,sign,cls,ed,hubs,wall=D; n=len(name)
    nb=[0]*n
    for a,b,_ in ed:
        if nb[a]>>b&1: stat['D1']+=1; return False
        nb[a]|=1<<b; nb[b]|=1<<a
    for a in range(n):
        for b in range(a):
            c=nb[a]&nb[b]
            if c and (c&(c-1) or nb[a]>>b&1): stat['D1']+=1; return False
    if len(hubs)>2: stat['D2']+=1; return False
    if len(hubs)==2:
        u,v=hubs; paths=[]
        def rec(path):
            x=path[-1]
            if x==v: paths.append(tuple(path)); return
            if len(path)==5: return
            for y in range(n):
                if nb[x]>>y&1 and y not in path: rec(path+[y])
        rec([u])
        if any(len(p)<5 for p in paths) or len({(p[1],p[3]) for p in paths})>1: stat['D2']+=1; return False
    R=[[] for _ in range(n)]; 
    es=[(a,b,0) for a,b,r in ed if r]+[(l[1],l[2],1) for l,k in zip(P,K) if l[0]=='E' and k[0]=='r']
    for a,b,x in es: R[a].append((b,x)); R[b].append((a,x))
    if max(map(len,R))>2: stat['D3']+=1; return False
    comp=[-1]*n; col=[0]*n; special=set(OUT[ty])|set(wall)
    for r in range(n):
        if comp[r]>=0: continue
        comp[r]=r; st=[r]; V=[r]
        while st:
            x=st.pop()
            for y,_ in R[x]:
                if comp[y]<0: comp[y]=r; col[y]=1-col[x]; st.append(y); V.append(y)
                elif col[y]==col[x]: stat['D3']+=1; return False
        ne=sum(len(R[x]) for x in V)//2
        if ne==len(V):
            if len(V)<6 and not any(x for v in V for _,x in R[v]): stat['D3']+=1; return False
            if special&set(V) and not special<=set(V): stat['D3']+=1; return False
    for h in hubs:
        N=[y for y in range(n) if nb[h]>>y&1]
        if len(N)==3 and len({comp[y] for y in N})==1 and len({col[y] for y in N})==1: stat['D4']+=1; return False
    return True
if __name__=='__main__':
    na=nl=np_=0; f=open('layouts.txt','w'); mx=0
    for gi,(ty,P,H,K) in enumerate(res):
        eP=sum(1<<p for l in P if l[0]=='E' for p in ends(l))
        for Fs,E,ks,nw in assignments(ty,P,H,K):
            na+=1
            for S,M in layouts(ty,Fs,E,ks,nw):
                nl+=1
                D=draw(ty,P,H,K,Fs,E,ks,S,M)
                if possible(ty,P,K,D):
                    np_+=1
                    name,sign,cls,ed,hubs,wall=D; mx=max(mx,len(name))
                    # geometry, type, n, m, E-pin mask, outside mask ; vertices: class sign hub wall ; edges
                    print(gi,ty,len(name),len(ed),eP,sum(1<<p for p in OUT[ty]),file=f)
                    print(*('%s %d %d %d'%(cls[v],sign[v],v in hubs,v in wall) for v in range(len(name))),file=f)
                    print(*('%d %d %d'%(a,b,r) for a,b,r in ed),file=f)
    print('assignments',na,'layouts',nl,'possible',np_,'first failures',dict(stat),'max vertices',mx)
