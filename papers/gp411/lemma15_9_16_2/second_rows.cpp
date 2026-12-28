// Lemma 15.9, step 2: the assertions (i)-(vi) for all rows of the 328 second stars of type L and M.
// Input: stars.txt, written by second_stars.py. A row is a choice of a star, a start p, signs t and eps, X cap R and X cap arms.
// All quantities are doubled. Prints the numbers of rows named in the proof of the lemma, the largest values in (i), (ii), (iii)
// and the violated assertions, of which there are none.
#include <iostream>
#include <fstream>
#include <vector>
#include <array>
#include <map>
#include <string>
#include <cstdio>
using namespace std; typedef long long ll;
int main(){ ifstream f("stars.txt"); int id,n,ne,nu,np,ib,ah; string ty;
 ll rows=0,eq=0,eqwall=0,eqrow=0,exc=0,sp=0,mex=0,mat=0,c3=0,c3t=0,c3tp=0; map<string,ll> F; map<int,ll> maxr,exmax,p3; ll nex=0; map<string,int> first;
 auto fail=[&](const string&s,int X,int A){ if(!F[s]++) printf("first failure of %s: star %d X=%d A=%d\n",s.c_str(),id,X,A); };
 while(f>>id>>ty>>n>>ne>>nu>>np>>ib>>ah){
  vector<int> s(n),ms(n),hub(n),we(n),fx(n),pin(n),out(n); for(int i=0;i<n;i++)f>>s[i]>>ms[i]>>hub[i]>>we[i]>>fx[i]>>pin[i]>>out[i];
  vector<array<int,4>> E(ne); for(auto&e:E)for(int&x:e)f>>x; array<array<int,2>,3> rw; for(auto&r:rw)f>>r[0]>>r[1];
  vector<array<int,3>> U(nu); for(auto&u:U)f>>u[0]>>u[1]>>u[2];
  struct P{int p,r,l,cs,h,j;vector<pair<int,int>> e;}; vector<P> Ps(np); for(auto&p:Ps){int k;f>>p.p>>p.r>>p.l>>p.cs>>p.h>>p.j>>k;for(int i=0;i<k;i++){int a,b;f>>a>>b;p.e.push_back({a,b});}}
  for(int X=0;X<(1<<n);X++){ auto in=[&](int v){return X>>v&1;};
   int nuv=0,par=0; bool wcut=false,reccut=false; int nrec=0; bool outin=false,bothends=false,anyend=false,b=in(ib);
   for(auto&e:E)if(in(e[0])!=in(e[1])){nrec++;reccut=true;if(e[2]==1)nuv++;if(e[3])wcut=true;}
   for(auto&e:E)if(e[3]&&in(e[0])&&in(e[1]))bothends=true;
   for(int v=0;v<n;v++)if(in(v)){if(!hub[v])par+=ms[v];if(out[v])outin=true;if(we[v])anyend=true;}
   int pi=(par+nuv)&1; int ia[3]; for(int a=0;a<3;a++)ia[a]=in(rw[a][0])+in(rw[a][1]);
   vector<int> deg0(n,0); bool match0=true; for(auto&e:E)if(in(e[0])!=in(e[1]))if(++deg0[e[0]]>1||++deg0[e[1]]>1)match0=false;
   // per arm-set: count of T-edges in cut and matching
   int cT[8];bool mT[8]; for(int A=0;A<8;A++){cT[A]=0;mT[A]=match0;int qd=0; for(int a=0;a<3;a++){int ina=A>>a&1,d=0; if(ina){d++;qd++;cT[A]++;}
       for(int j=0;j<2;j++)if(in(rw[a][j])!=ina){d++;cT[A]++;if(deg0[rw[a][j]])mT[A]=false;} if(d>1)mT[A]=false;} if(qd>1)mT[A]=false;}
   for(int ep=-1;ep<=1;ep+=2){ int core=0; bool pospin=false,poshub=false,poshubnf=false,negspecial=false,allpos=true,allposhub=true;
    for(int v=0;v<n;v++){ bool sc=hub[v]||we[v]; if(in(v)){core+=ep*s[v]*(hub[v]?2:ms[v]); if(pin[v]&&ep*s[v]>0)pospin=true; if(hub[v]&&ep*s[v]>0){poshub=true;if(!fx[v])poshubnf=true;} if(sc&&ep*s[v]<0)negspecial=true;}
      else if(sc&&ep*s[v]>0){allpos=false;if(hub[v])allposhub=false;}}
    int sv=0; for(auto&e:E)if(in(e[0])!=in(e[1])){int v=in(e[0])?e[0]:e[1]; sv+= e[2]==1?(ep*s[v]>0?1:3):2;}
    core-=sv;
    bool gen=!outin&&!wcut, h1=gen&&bothends&&(!b||!ah), h2=gen&&poshub&&!pospin&&!b&&!reccut;
    int mu=0; if(h1)mu=max(mu,2-nuv); if(h2)mu=max(mu,2); if((mu-pi)&1)mu++;
    bool ex=false; for(int H=0;H<n&&!ex;H++)if(hub[H]&&!fx[H]&&!pin[H])for(int w=0;w<n;w++)if(we[w]&&!fx[w]&&!pin[w]&&s[H]==-s[w]&&in(H)!=in(w)&&ep*s[in(H)?H:w]<0)ex=true;
    auto rowc=[&](int a,int A,int sgn){return (A>>a&1)?2*(3-ia[a]-ep*sgn):2*ia[a];};
    for(auto&u:U)for(int t=-1;t<=1;t+=2){ int p=u[0]; int cbd=2*(ep*t==-1)-2*ep*s[p]*in(p); bool anyeq=false;
     for(int A=0;A<8;A++){ rows++; int r=core+cbd; for(int a=0;a<3;a++)r-=rowc(a,A,a==u[1]?s[p]:t);
      maxr[r-pi]++; if(r>4+pi)fail("(i) bound",X,A);
      if(r==4+pi){anyeq=true;eqrow++; if(pi||outin||wcut||nuv||b)fail("(i) equality",X,A); if(!bothends&&!(!anyend&&poshubnf&&!pospin&&!reccut))fail("(i) alternative",X,A);}
      if(ex){nex++;exmax[r-pi]++; if(r>pi)fail("(ii)",X,A);}
      int l=r-2; if(l<mu)continue; sp++;
      if(l>2)fail("(iv) spare<=2",X,A); if(negspecial)fail("(iv) negative special",X,A); if(ep*t==1&&!allpos)fail("(iv) positive special",X,A);
      int m=l; if((m-pi)&1)m--; if(m<1)continue; mex++; if(wcut)fail("(v) wall",X,A);
      if(!mT[A])continue; mat++; int c=nrec+cT[A]; if(c+m>3)fail("(v) c+m",X,A);
      if(c+m!=3)continue; c3++; if(u[2]!=1)continue; c3t++;
      if(ep*t!=-1||ep*s[p]!=-1||!allposhub)fail("(vi)",X,A); if(in(p)){c3tp++;if(m!=1)fail("(vi) m=1",X,A);} }
     if(anyeq){eq++;if(bothends)eqwall++;} }
    for(auto&P_:Ps){ if(in(P_.h)!=in(P_.j))continue; int t=s[P_.l]; int r=core-2*ep*s[P_.p]*in(P_.p)-2*ep*t*in(P_.l);
     for(auto&e:P_.e)if(in(e.first)!=in(e.second)){int v=in(e.first)?e.first:e.second; r-= ep*s[v]>0?2:-2;}   // selected: saving +1 / -1
     for(int A=0;A<8;A++){int q=r;for(int a=0;a<3;a++)q-=rowc(a,A,a==P_.r?s[P_.p]:t); p3[q-pi]++; if(q>2+pi)fail("(iii) case "+to_string(P_.cs),X,A);}}
   } } }
 printf("rows %lld\n(i) equality: choices (star,p,t,eps,X cap R) %lld, with both ends of a wall %lld; rows with arms %lld\n(ii) exceptional rows %lld\n",rows,eq,eqwall,eqrow,nex);
 printf("(iv) rows spare>=mu %lld\n(v) m exists %lld, matching %lld\n(vi) c+m=3 %lld, target start %lld, of these p in X %lld\n",sp,mex,mat,c3,c3t,c3tp);
 auto top=[&](const char*n,map<int,ll>&m){printf("max of 2*value-pi for %s: %d (%lld rows)\n",n,m.rbegin()->first,m.rbegin()->second);}; top("rec",maxr);top("rec, exceptional",exmax);top("rec'",p3);
 printf("failures:"); for(auto&x:F)printf(" [%s: %lld]",x.first.c_str(),x.second); puts(F.empty()?" none":""); }
