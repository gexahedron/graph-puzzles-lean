"""Lemma 15.9, step 1: the second stars of type L and M (Section 15).

Input: the geometries, through common.py. The program prints the numbers of standard second
stars and of second stars of type L and M, the numbers of stars by the size of R, the number
of starts and the number of pairs for (iii). It writes the 328 stars to stars.txt, the input
of second_rows.cpp, and a description of them to stars_names.txt."""
from common import *
from collections import Counter
import re
def star(g,q):
    """returns None or dict"""
    S={};mk={};hub=set();walls=[]      # signs, marks of edges, hubs, walls of Sigma
    def e(a,b,m): mk[frozenset((a,b))]=m
    b='b';S[b]=-1
    for a in range(3): S['a%d'%a]=1; e('a%d'%a,b,int(a<2))
    for p in range(6):
        S['p%d'%p]=sg(p); e('p%d'%p,'a%d'%(p//2),int(p in g.out))
    if g.ty!='I':hub.add('a2')
    hub|={'p%d'%p for p in g.hubpins}
    hs=list(g.exthubs)
    for p in g.hubpins: hs.remove(sg(p))
    mm={};oo={};wends=[]
    for i,L in enumerate(g.links):
        if L.t=='A': e('p%d'%L.p,'p%d'%L.q,int(L.r1))
        if L.t in 'BX':
            m=mm[i]='m%d'%i;S[m]=1;e('p%d'%L.p,m,int(L.r1))
            if L.t=='B':e('p%d'%L.q,m,int(L.r2))
            if L.k=='h':hub.add(m);hs.remove(1)
            if L.k=='w':wends.append(m)
        if L.t in 'OX': o=oo[i]='o%d'%i;S[o]=-1;e('p%d'%L.p if L.t=='O' else mm[i],o,int(L.ro))
    assert len(wends)<=2
    if g.ty=='K':
        for x in ('w1','w2'):
            if len(wends)<2: S[x]=g.wall;wends.append(x)
        e(*wends,1)
    for j,s in enumerate(hs): S['H%d'%j]=s;hub.add('H%d'%j)
    Q='p%d'%q;al='a%d'%(q//2);arms=[al];rows=[(b,'p%d'%(q+1))];usable=[('p%d'%(q+1),'sib')]
    for i in g.at[q]:
        L=g.links[i]
        if L.t=='A':
            p=L.p+L.q-q;j=[x for x in g.at[p] if x!=i][0];M=g.links[j]
            if M.t=='A': other='p%d'%(M.p+M.q-p)
            else: other=oo[j];usable.append((other,'target'))
            arms.append('p%d'%p);rows.append(('a%d'%(p//2),other))
        else:
            m=mm[i]
            if m in wends: r=[x for x in wends if x!=m][0]
            else: r='r%d'%i;S[r]=1;e(m,r,0)
            usable.append((r,'rel'))
            if L.t=='B': tip='p%d'%(L.p+L.q-q)
            else: tip=oo[i];usable.append((tip,'target'))
            arms.append(m);rows.append((r,tip))
    T={Q,*arms};assert len(T)==4
    pins=[x for r in rows for x in r];assert len(set(pins))==6 and not T&set(pins),(pins,T)
    for r in rows: assert S[r[0]]==-S[r[1]]
    old=[b]+['a%d'%a for a in range(3)]+['p%d'%p for p in range(6)]+list(mm.values())
    fixed=[x for x in old if x not in T]
    W=[tuple(E) for E,m in mk.items() if m and len({S[x] for x in E})==1]   # walls of Sigma
    W0=[w for w in W if not T&set(w)]
    wall_ends={x for w in W0 for x in w}
    exthub=hub-T
    out={r for a,rw in zip(arms,rows) for r in rw if mk[frozenset((a,r))]}
    hubarms=[a for a in arms if a in hub]
    c=[a for a in arms if not mk[frozenset((a,Q))]]
    val=len(W0)+(3-len(hubarms))+2
    if not hubarms and len(W0)==1: ty='L'
    elif hubarms and len(W0)==2: ty='M'
    else: ty='std'
    assert (ty=='std')==(val<=5),(ty,val)
    R=list(dict.fromkeys(pins+fixed+sorted(exthub)+sorted(wall_ends)))
    miss={v:0 for v in R}
    for v in out: miss[v]+=1
    for w in W0:
        for x in w: miss[x]+=1
    for v in hub: 
        if v in miss: assert miss[v]==0
    fs=set(fixed);rec=[]
    for E,m in mk.items():
        x,y=tuple(E)
        if (x in fs and y in fs) or E in map(frozenset,W0):
            rec.append((x,y,0 if S[x]==S[y] else (1 if m else 2), int(E in map(frozenset,W0))))
    inner=[x for x in (b,'p0','p2','p4') if x!=Q]
    # (iii)
    mat={x for w in ([(a,'p%d'%p) for p in (1,3,5) for a in ['a%d'%(p//2)]]) for x in w}|set(mm.values())
    ordin=[g_ for g_ in inner if g_ not in pins]
    paths=[]
    us=[u for u,_ in usable]
    pairs=[(u,g_) for u in us for g_ in ordin if frozenset((u,g_)) in mk]
    # Cover any unrecorded nonrim agreement between old singletons.
    # A placeholder r may denote an old singleton y next to an inner g.
    cases=[(p,p,g_) for p,g_ in pairs]
    for p in us:
        if p.startswith('r'):
            for y in mm.values():
                if y in fs and y not in pins and y not in wends:
                    for g_ in ordin:
                        if frozenset((y,g_)) in mk: cases.append((p,y,g_))
    for p,y,g_ in cases:
        nb=[y_ for E in mk if g_ in E for y_ in E if y_!=g_]; assert len(nb)==3
        be='a%d'%(int(g_[1])//2); x=[v for v in nb if v not in (y,be)]; assert len(x)==1 and be in nb;x=x[0]
        assert x in fs and y in fs and be in fs
        paths+= [(p,g_,[(x,g_)],0,p,y),(p,be,[(x,g_),(g_,be)],0,p,y)]
        for p2 in us: paths.append((p2,be,[(y,g_),(g_,be)],1 if p2!=p else 2,p,y))
    return dict(g=g,q=q,ty=ty,S=S,R=R,pins=pins,arms=arms,rows=rows,out=out,miss=miss,hub=exthub,wends=wall_ends,fixed=fs,rec=rec,usable=usable,
      inner=inner,alphahub=int(al in hub),paths=paths,npairs=len(cases),c=c)
if __name__=='__main__':
    C=Counter();sz=Counter();st=0;np=0;f=open('stars.txt','w');nm=open('stars_names.txt','w');k=0
    for g in load():
        for q in (0,2,4):
            t=''.join(sorted(g.links[i].t for i in g.at[q]))
            if t not in('AX','AB','BX'): continue
            s=star(g,q);C[s['ty']]+=1
            if s['ty']=='std': continue
            R=s['R'];ix={v:i for i,v in enumerate(R)};sz[len(R)]+=1;st+=len(s['usable']);np+=s['npairs']
            print(k,s['ty'],len(R),len(s['rec']),len(s['usable']),len(s['paths']),ix['b'],s['alphahub'],file=f)
            for v in R: print(s['S'][v],s['miss'][v],int(v in s['hub']),int(v in s['wends']),int(v in s['fixed']),int(v in s['pins']),int(v in s['out']),file=f)
            for a,b,kd,w in s['rec']: print(ix[a],ix[b],kd,w,file=f)     # kind 0 agreement 1 base 2 other alternating
            for r in s['rows']: print(ix[r[0]],ix[r[1]],file=f)
            for u,ki in s['usable']: print(ix[u],[i for i,r in enumerate(s['rows']) if u in r][0],{'target':1,'rel':2,'sib':3}[ki],file=f)
            for p,l,es,cs,p0,y0 in s['paths']:
                print(ix[p],[i for i,r in enumerate(s['rows']) if p in r][0],ix[l],cs,ix[p0],ix[y0],len(es),*[ix[x] for e in es for x in e],file=f)
            print(k,s['ty'],'q=%d'%q,g.name,'| arms',s['arms'],'rows',s['rows'],'R',' '.join('%d=%s%s'%(i,v,'+-'[s['S'][v]<0]) for i,v in enumerate(R)),'walls',[r[:2] for r in s['rec'] if r[3]],'hubs',sorted(s['hub']),file=nm)
            k+=1
    print(dict(C),'total',sum(C.values()),'sizes R',sorted(sz.items()),'starts',st,'pairs (iii)',np)
    print('type J with Sigma without walls:',sum(1 for g in load() if g.ty=='J' and not g.neg),'of',sum(g.ty=='J' for g in load()))
