// Shared definitions of second_easy.cpp and second_windows.cpp: the three
// arrangements, windows, supports and the sign rule, strongly connected components.
#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
typedef uint32_t u32;
// Points: anchors 0..m-1 (their labels), outside labels m,m+1,...
struct Lists{int n; int id[2][24]; int par[2][24]; int pos[2][24];};
struct Shape{int m; vector<int> p; vector<int> row2;
  Shape(vector<int> v):m(v.size()),p(v),row2(v.size()){for(int i=0;i<m;i++)row2[p[i]]=i;}};
static const Shape X9({0,2,4,6,1,8,5,3,7}),Y9({0,2,7,4,8,6,1,5,3}),Z13({0,2,11,4,9,6,10,8,12,7,1,5,3});
struct Win{int k=0,row=0; int8_t code[6][2]{}; int8_t ord[2][6]{};
  string key()const{string s;s+=char('0'+k);s+=char('0'+row);for(int i=0;i<k;i++)for(int r=0;r<2;r++)s+=char(40+code[i][r]);
    for(int r=0;r<2;r++)for(int i=0;i<k;i++)s+=char('0'+ord[r][i]);return s;}};
inline Lists build(const Shape&H,int k,const int8_t code[][2],const int8_t ord[2][6]){
  Lists L;L.n=H.m+k;
  for(int r=0;r<2;r++){int c=0,t=0;
    for(int j=1;j<=H.m;j++){int a=r?H.row2[j-1]:j-1;L.id[r][c]=a;L.par[r][c]=(j-1)&1;L.pos[r][a]=c++;
      while(t<k&&code[ord[r][t]][r]/2==j-1){int l=ord[r][t++],s=code[l][r]&1;L.id[r][c]=H.m+l;L.par[r][c]=(j+s)&1;L.pos[r][H.m+l]=c++;}}
    assert(t==k&&c==L.n);}
  return L;}
// visit all supports; f(maskA,maskB,size,inv) returns false to abort. req = required point or -1
template<class F> bool supports(const Lists&L,int req,F f){
  int n=L.n;int bp[24];u32 ev=0;for(int i=0;i<n;i++){bp[i]=L.pos[1][L.id[0][i]];if(!L.par[1][i])ev|=1u<<i;}
  int rq=req<0?-1:L.pos[0][req];
  struct R{const Lists&L;int n;int*bp;u32 ev;int rq;F&f;
    bool go(int i,u32 a,u32 b,int sz,int inv,int last){ // next candidate from i
      if((sz&1)&&(rq<0||(a>>rq&1))){int e=__builtin_popcount(b&ev),o=sz-e;
        if(e-o==1||o-e==1){bool ok=true;int w=e>o?0:1;for(u32 t=b;t;t&=t-1){int q=__builtin_ctz(t);if((((ev>>q)&1)?0:1)!=w){ok=false;break;}w^=1;}
          if(ok&&!f(a,b,sz,inv))return false;}}
      for(int j=i;j<n;j++){
        if(last<0||L.par[0][j]!=last){
          if(!go(j+1,a|1u<<j,b|1u<<bp[j],sz+1,inv+__builtin_popcount(b>>bp[j]),L.par[0][j]))return false;}
        if(j==rq)break;}
      return true;}} R{L,n,bp,ev,rq,f};
  return R.go(0,0,0,0,0,-1);}
inline bool signok(const Lists&L,int req){
  return supports(L,req,[](u32,u32,int sz,int inv){return ((inv^((sz-1)/2))&1)==0;});}
inline bool extendWins(const Shape&H,const Win&w,vector<Win>&out){
  int k=w.k,r=w.row^((k-1)&1),q=1-r,last=k-1;
  Win v=w;v.k=k+1;v.code[k][r]=w.code[last][r]^1;
  {vector<int8_t> o(w.ord[r],w.ord[r]+k);int i=find(o.begin(),o.end(),last)-o.begin();
   if((w.code[last][r]&1)==0)i++;   // last is first slot -> new just after
   o.insert(o.begin()+i,k);copy(o.begin(),o.end(),v.ord[r]);}
  for(int c=0;c<2*H.m;c++)for(int i=0;i<=k;i++){
    if(i>0&&w.code[w.ord[q][i-1]][q]/2>c/2)continue;
    if(i<k&&w.code[w.ord[q][i]][q]/2<c/2)continue;
    if(i>0&&i<k){int a=w.ord[q][i-1],b=w.ord[q][i];if(abs(a-b)==1&&(w.row^(min(a,b)&1))==q)continue;}
    v.code[k][q]=c;vector<int8_t> o(w.ord[q],w.ord[q]+k);o.insert(o.begin()+i,k);copy(o.begin(),o.end(),v.ord[q]);
    if(signok(build(H,k+1,v.code,v.ord),H.m+k))out.push_back(v);}
  return true;}
inline vector<Win> level1(const Shape&H){vector<Win> o;for(int r=0;r<2;r++)for(int a=0;a<2*H.m;a++)for(int b=0;b<2*H.m;b++){
  Win w;w.k=1;w.row=r;w.code[0][0]=a;w.code[0][1]=b;if(signok(build(H,1,w.code,w.ord),-1))o.push_back(w);}return o;}
inline Win sub(const Win&w,int from){Win v;v.k=w.k-1;v.row=w.row^(from&1);for(int i=0;i<v.k;i++)for(int r=0;r<2;r++)v.code[i][r]=w.code[i+from][r];
  for(int r=0;r<2;r++){int c=0;for(int i=0;i<w.k;i++){int l=w.ord[r][i]-from;if(l>=0&&l<v.k)v.ord[r][c++]=l;}}return v;}
// SCC on induced subgraph (alive); returns comp id, -1 for dead/trivial; ncomp
inline int scc(const vector<vector<int>>&g,const vector<char>&alive,vector<int>&comp){
  int n=g.size(),T=0,nc=0;comp.assign(n,-1);static vector<int> num,low,it;num.assign(n,-1);low.assign(n,0);it.assign(n,0);
  vector<char> on(n,0);vector<int> st,cs;
  for(int s=0;s<n;s++)if(alive[s]&&num[s]<0){cs.push_back(s);num[s]=low[s]=T++;st.push_back(s);on[s]=1;
    while(!cs.empty()){int v=cs.back();if(it[v]<(int)g[v].size()){int u=g[v][it[v]++];if(!alive[u])continue;
        if(num[u]<0){num[u]=low[u]=T++;st.push_back(u);on[u]=1;cs.push_back(u);}else if(on[u])low[v]=min(low[v],num[u]);}
      else{cs.pop_back();if(!cs.empty())low[cs.back()]=min(low[cs.back()],low[v]);
        if(low[v]==num[v]){int c=0,u;size_t z=st.size();do{u=st[--z];c++;}while(u!=v);
          int idc=c>1?nc++:-1;while(st.size()>z){u=st.back();st.pop_back();on[u]=0;comp[u]=idc;}}}}}
  return nc;}
inline u32 gapmask(const Win&w,int m){u32 g=0;for(int i=0;i<w.k;i++)g|=1u<<(w.code[i][0]/2)|1u<<(m+w.code[i][1]/2);return g;}
