// Second implementation of the two searches of Section 4 (statements (a) and (b)),
// written from the description in the paper.
// Usage: second_search a | second_search b
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <map>
#include <string>
#include <set>
#include <array>
#include <algorithm>
using namespace std;
typedef unsigned long long u64; typedef uint32_t u32;
const int GUARD=28, MAXK=32, W=6, MAXP=64*W;
struct M{ u64 a[W];
  void clr(){memset(a,0,sizeof a);} void set(int i){a[i>>6]|=1ull<<(i&63);} void rst(int i){a[i>>6]&=~(1ull<<(i&63));}
  bool get(int i)const{return a[i>>6]>>(i&63)&1;} bool any()const{u64 x=0;for(int i=0;i<W;i++)x|=a[i];return x;}
  M operator&(const M&o)const{M r;for(int i=0;i<W;i++)r.a[i]=a[i]&o.a[i];return r;}
  M operator|(const M&o)const{M r;for(int i=0;i<W;i++)r.a[i]=a[i]|o.a[i];return r;}
  M andn(const M&o)const{M r;for(int i=0;i<W;i++)r.a[i]=a[i]&~o.a[i];return r;} };
#define EACH(m,x) for(int _w=0;_w<W;_w++)for(u64 _b=(m).a[_w];_b;_b&=_b-1)for(int x=_w*64+__builtin_ctzll(_b),_o=1;_o;_o=0)

struct St{ int k; int8_t row[2][MAXK], w[2][MAXK], g[2][MAXK]; }; // gap i follows rank i
bool modeB;
struct Pat{int pos[5],h; bool arr[5][5];}; vector<Pat> pats;
u64 visited,complete_,guardHit; u64 expanded[MAXK],visK[MAXK];
u64 rejGroup,rejParity,rejCover,maxCand;
set<vector<int>> rooted;            // head, then second-row positions
vector<vector<int>> completesB;

struct Pt{int key[2],c[2],gap[2],par[2]; u32 out,in;}; // out/in: arrows to/from placed labels
static inline int fp(int ci,int cj,int qi,int qj){return (ci+cj+(qj<qi))&1;}

void derive(){
  int p[5]={0,1,2,3,4};
  do{ int pos[5];for(int i=0;i<5;i++)pos[p[i]]=i;
    int inv=0;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)inv+=p[i]>p[j]; if(inv&1)continue;
    Pat q;for(int i=0;i<5;i++){q.pos[i]=pos[i];for(int j=0;j<5;j++)q.arr[i][j]=i!=j&&((j-i+5)%5&1)&&((pos[j]-pos[i]+5)%5&1);}
    bool bad=false;for(int i=0;i<5;i++)for(int j=0;j<5;j++)for(int l=0;l<5;l++)if(q.arr[i][j]&&q.arr[j][l]&&q.arr[l][i])bad=true;
    if(bad)continue;
    for(int h=1;h<5;h++)if(q.arr[0][h]){q.h=h;pats.push_back(q);printf("pattern %d%d%d%d%d h=%d\n",p[0],p[1],p[2],p[3],p[4],h);}
  }while(next_permutation(p+1,p+5));
}

struct Work{
  int k,n; Pt pt[MAXP]; int gw[2][MAXK]; u32 adj[MAXK]; M alive,R[MAXP],F[MAXP];
  // root data
  M cls[2][2], pre[2][2*MAXK+1], bucket[2][2*MAXK]; int rk[2][MAXP];
  bool okd; int dir;
  // ---- individual test
  int sq[MAXK],odA[MAXK],nsq; int bpos[MAXK]; u32 bOdd; bool failSup; u32 adjy; int bval;
  bool rec(int i,int need,u32 S,int e,bool tri,u32 Bm){ // need: 1 odd next, 0 even next. true=reject
    if(need==1&&S){ // even size
      u32 m=Bm;int nd=1;bool ok=true;while(m){int b=__builtin_ctz(m);if((int)(bOdd>>b&1)!=nd){ok=false;break;}nd^=1;m&=m-1;}
      if(ok){ if(e&1)return true;
        if(modeB&&tri&&(__builtin_popcount(S)<k||bval>1))return true; }
    }
    for(;i<nsq;i++)if(odA[i]==need){int x=sq[i];u32 nb=adj[x]&S;bool ny=adjy>>x&1;
      bool t=tri|| (ny&&(nb&adjy)); if(!t){u32 m=nb;while(m){int z=__builtin_ctz(m);m&=m-1;if(adj[z]&nb){t=true;break;}}}
      if(rec(i+1,need^1,S|1u<<x,e+__builtin_popcount(nb)+ny,t,Bm|1u<<bpos[x]))return true;}
    return false;
  }
  bool candOK(Pt&y,const St&s){
    y.out=y.in=0;bOdd=0;
    for(int x=0;x<k;x++){int a=fp(y.c[0],pt[x].c[0],y.key[0],pt[x].key[0]),b=fp(y.c[1],pt[x].c[1],y.key[1],pt[x].key[1]);
      if(a&&b)y.out|=1u<<x; if(!a&&!b)y.in|=1u<<x;}
    adjy=y.out|y.in;
    for(u32 m=y.out;m;m&=m-1){int x=__builtin_ctz(m);if(pt[x].out&y.in)return false;}
    nsq=k;for(int i=0;i<k;i++){int x=s.row[0][(y.gap[0]+1+i)%k];sq[i]=x;odA[i]=fp(y.c[0],pt[x].c[0],y.key[0],pt[x].key[0]);
      int z=s.row[1][(y.gap[1]+1+i)%k];bpos[z]=i;if(fp(y.c[1],pt[z].c[1],y.key[1],pt[z].key[1]))bOdd|=1u<<i;}
    return !rec(0,1,0,0,false,0);
  }
  // ---- coverage
  void root(int t,int d){ dir=d; int K=2*k;
    for(int r=0;r<2;r++)for(int i=0;i<K;i++)bucket[r][i].clr();
    for(int i=0;i<4;i++)cls[i>>1][i&1].clr();
    EACH(alive,x){ if(x==t)continue; int p[2];
      for(int r=0;r<2;r++){int q=pt[x].key[r]-pt[t].key[r];if(d)q=-q;if(q<0)q+=K;rk[r][x]=q;bucket[r][q].set(x);
        p[r]=d?fp(pt[x].c[r],pt[t].c[r],pt[x].key[r],pt[t].key[r]):fp(pt[t].c[r],pt[x].c[r],pt[t].key[r],pt[x].key[r]);}
      cls[p[0]][p[1]].set(x);}
    for(int r=0;r<2;r++){pre[r][0].clr();for(int i=0;i<K;i++)pre[r][i+1]=pre[r][i]|bucket[r][i];}
  }
  M rel(int r,int x,bool after){ // points allowed after/before x in row r
    int q=rk[r][x]; bool tie=x>=k&&gw[r][pt[x].gap[r]]>=2;
    if(after){M m=pre[r][2*k];return m.andn(pre[r][tie?q:q+1]);}
    return pre[r][tie?q+1:q];
  }
  bool solve(const Pat&P,M*dom,int*val,int done){ // done: bitmask of assigned roles
    if(done==30)return true;
    int i=1;while(done>>i&1)i++;
    M d=dom[i];
    EACH(d,x){ M nd[5];bool ok=true;
      M AA=rel(0,x,true),AB=rel(0,x,false),BA=rel(1,x,true),BB=rel(1,x,false);
      for(int j=1;j<5&&ok;j++)if(j!=i&&!(done>>j&1)){nd[j]=restrict_(P,dom[j],i,x,j,AA,AB,BA,BB);ok=nd[j].any();}
      if(ok&&solve(P,nd,val,done|1<<i))return true;}
    return false;
  }
  M restrict_(const Pat&P,const M&m,int i,int x,int j,const M&AA,const M&AB,const M&BA,const M&BB){
    M r=m&(j>i?AA:AB)&(P.pos[j]>P.pos[i]?BA:BB);
    if(P.arr[i][j])r=r.andn(dir?F[x]:R[x]); else if(P.arr[j][i])r=r.andn(dir?R[x]:F[x]);
    return r;}
  bool covered(int h){
    M AA=rel(0,h,true),AB=rel(0,h,false),BA=rel(1,h,true),BB=rel(1,h,false);
    for(auto&P:pats){M dom[5];int val[5];bool ok=true;
      for(int j=1;j<5&&ok;j++)if(j!=P.h){dom[j]=restrict_(P,cls[j&1][P.pos[j]&1],P.h,h,j,AA,AB,BA,BB);ok=dom[j].any();}
      if(ok&&solve(P,dom,val,1<<P.h))return true;}
    return false;}
};
static Work wk[MAXK];

bool parityOK(Work&q,const St&s){
  static u32 have[2][MAXK];memset(have,0,sizeof have);
  EACH(q.alive,x)if(x>=q.k)for(int r=0;r<2;r++)have[r][q.pt[x].gap[r]]|=1u<<q.pt[x].par[r];
  for(int r=0;r<2;r++)for(int i=0;i<s.k;i++)if(s.w[r][i]){u32 need=s.w[r][i]==1?2:3;if((have[r][i]&need)!=need)return false;}
  return true;}

void explore(const St&s);
int opts(int w,int p,int o[][2]){int n=0;for(int u=0;u<4;u++)for(int v=0;v<4;v++){int t=u+1+v;if(((u+1)&1)!=p||((t^w)&1)||t<w||(w==1&&t!=1))continue;o[n][0]=u;o[n][1]=v;n++;}return n;}
void place(const St&s,const Pt&y,int uA,int vA,int uB,int vB,int gA,int gB,const int8_t (*ng)[MAXK],St&t){
  t.k=s.k+1;int u[2]={uA,uB},v[2]={vA,vB},gg[2]={gA,gB};
  for(int r=0;r<2;r++){int j=0;for(int i=0;i<s.k;i++){t.row[r][j]=s.row[r][i];
      if(i==y.gap[r]){t.w[r][j]=u[r];t.g[r][j]=gg[r];j++;t.row[r][j]=s.k;t.w[r][j]=v[r];t.g[r][j]=gg[r];}
      else{t.w[r][j]=s.w[r][i];t.g[r][j]=ng[r][i];} j++;}}
}
void explore(const St&s){
  visited++;visK[s.k]++; int k=s.k; Work&q=wk[k];
  // groups
  int sum[MAXK][2]={},mx[MAXK][2]={},bb=0;
  for(int r=0;r<2;r++)for(int i=0;i<k;i++)if(s.w[r][i]){int g=s.g[r][i];sum[g][r]+=s.w[r][i];mx[g][r]=max(mx[g][r],(int)s.w[r][i]);}
  for(int g=0;g<=k;g++){int a=sum[g][0],b=sum[g][1];bb+=max(a,b);
    if((a^b)&1){rejGroup++;return;} if(a!=b&&mx[g][a<b?0:1]<=1){rejGroup++;return;}}
  // placed
  q.k=k;q.bval=bb;
  for(int r=0;r<2;r++){int c=0;for(int i=0;i<k;i++){Pt&p=q.pt[s.row[r][i]];p.key[r]=2*i;p.c[r]=c&1;p.gap[r]=-1;c+=1+s.w[r][i];q.gw[r][i]=s.w[r][i];}
    if(!(c&1)){puts("even rim?!");exit(1);}}
  for(int x=0;x<k;x++){q.pt[x].out=q.pt[x].in=0;}
  for(int x=0;x<k;x++)for(int z=0;z<k;z++)if(x!=z&&fp(q.pt[x].c[0],q.pt[z].c[0],q.pt[x].key[0],q.pt[z].key[0])&&fp(q.pt[x].c[1],q.pt[z].c[1],q.pt[x].key[1],q.pt[z].key[1])){q.pt[x].out|=1u<<z;q.pt[z].in|=1u<<x;}
  for(int x=0;x<k;x++)q.adj[x]=q.pt[x].out|q.pt[x].in;
  q.alive.clr();for(int x=0;x<k;x++)q.alive.set(x);
  int n=k;
  for(int i=0;i<k;i++)if(s.w[0][i])for(int j=0;j<k;j++)if(s.w[1][j]&&s.g[0][i]==s.g[1][j])
    for(int pa=1;pa>=(s.w[0][i]==1);pa--)for(int pb=1;pb>=(s.w[1][j]==1);pb--){
      if(n>=MAXP){puts("too many points");exit(1);}
      Pt&y=q.pt[n];y.gap[0]=i;y.gap[1]=j;y.par[0]=pa;y.par[1]=pb;y.key[0]=2*i+1;y.key[1]=2*j+1;
      y.c[0]=(q.pt[s.row[0][i]].c[0]+pa)&1;y.c[1]=(q.pt[s.row[1][j]].c[1]+pb)&1;
      if(q.candOK(y,s)){q.alive.set(n);n++;}}
  q.n=n;maxCand=max<u64>(maxCand,n-k);
  if(!parityOK(q,s)){rejParity++;return;}
  if(modeB){
    static M inT[MAXK],outT[MAXK];for(int t=0;t<k;t++){inT[t].clr();outT[t].clr();}
    for(int x=0;x<n;x++){for(u32 m=q.pt[x].out;m;m&=m-1)inT[__builtin_ctz(m)].set(x);for(u32 m=q.pt[x].in;m;m&=m-1)outT[__builtin_ctz(m)].set(x);}
    for(int x=0;x<n;x++){q.R[x].clr();q.F[x].clr();for(u32 m=q.pt[x].in;m;m&=m-1)q.R[x]=q.R[x]|inT[__builtin_ctz(m)];for(u32 m=q.pt[x].out;m;m&=m-1)q.F[x]=q.F[x]|outT[__builtin_ctz(m)];}
    bool ch=true;while(ch){ch=false;
      for(int t=0;t<k;t++)for(int d=0;d<2;d++){
        q.root(t,d);M heads=q.cls[1][1];M dead;dead.clr();bool any=false;
        EACH(heads,h){ if(h<k&&d)continue;
          if(!q.covered(h)){if(h<k){rejCover++;return;}dead.set(h);any=true;}}
        if(any){q.alive=q.alive.andn(dead);ch=true;if(!parityOK(q,s)){rejCover++;return;}}
      }}
  }
  if(bb==0){complete_++;
    int inv[MAXK];for(int i=0;i<k;i++)inv[s.row[1][i]]=i;
    vector<int> v;int hd=-1;for(int i=0;i<k;i++)if(s.row[0][i]==1)hd=i;v.push_back(hd);for(int i=0;i<k;i++)v.push_back(inv[s.row[0][i]]);
    if(!modeB)rooted.insert(v);else completesB.push_back(v);
    return;}
  if(k>=GUARD){guardHit++;return;}
  expanded[k]++;
  // singleton
  int best=1<<30,br=-1,bi=-1,bl=0;
  for(int r=0;r<2;r++)for(int i=0;i<k;i++)if(s.w[r][i]==1){int c=0;for(int x=k;x<n;x++)if(q.alive.get(x)&&q.pt[x].gap[r]==i)c++;
    int l=s.row[r][i];if(c<best||(c==best&&r==br&&l<bl)){best=c;br=r;bi=i;bl=l;}}
  int oa[16][2],ob[16][2];St t;
  if(br>=0){
    for(int x=k;x<n;x++)if(q.alive.get(x)&&q.pt[x].gap[br]==bi){const Pt&y=q.pt[x];
      int na=opts(s.w[0][y.gap[0]],y.par[0],oa),nb=opts(s.w[1][y.gap[1]],y.par[1],ob);int g=s.g[0][y.gap[0]];
      for(int a=0;a<na;a++)for(int b=0;b<nb;b++){place(s,y,oa[a][0],oa[a][1],ob[b][0],ob[b][1],g,g,s.g,t);explore(t);}}
    return;}
  int g=99;for(int r=0;r<2;r++)for(int i=0;i<k;i++)if(s.w[r][i])g=min(g,(int)s.g[r][i]);
  for(int x=k;x<n;x++)if(q.alive.get(x)&&s.g[0][q.pt[x].gap[0]]==g){const Pt&y=q.pt[x];
    vector<pair<int,int>> old;for(int r=0;r<2;r++)for(int i=0;i<k;i++)if(s.w[r][i]&&s.g[r][i]==g&&i!=y.gap[r])old.push_back({r,i});
    int na=opts(s.w[0][y.gap[0]],y.par[0],oa),nb=opts(s.w[1][y.gap[1]],y.par[1],ob);
    for(int m=0;m<1<<old.size();m++){ // bit set: on second-row endpoint's side
      bool A=false,B=false;int8_t ng[2][MAXK];memcpy(ng,s.g,sizeof ng);
      for(size_t e=0;e<old.size();e++){if(m>>e&1){ng[old[e].first][old[e].second]=k;if(old[e].first==0)B=true;}else if(old[e].first==1)A=true;}
      if(!A||!B)continue;
      for(int a=0;a<na;a++)for(int b=0;b<nb;b++){place(s,y,oa[a][0],oa[a][1],ob[b][0],ob[b][1],g,k,ng,t);explore(t);}}
  }
}
// ---- post-processing of (a)
int triangles(const vector<int>&p){int m=p.size(),c=0;auto N=[&](int i,int j){return (((j-i+m)%m)&1)==(((p[j]-p[i]+m)%m)&1);};
  for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)for(int l=j+1;l<m;l++)c+=N(i,j)&&N(j,l)&&N(i,l);return c;}
vector<int> canon(const vector<int>&p){int m=p.size();vector<int> best;
  for(int i=0;i<m;i++)for(int e=-1;e<2;e+=2){vector<int> v(m),w(m);for(int j=0;j<m;j++)v[j]=((e*(p[((i+e*j)%m+m)%m]-p[i]))%m+m)%m;for(int j=0;j<m;j++)w[v[j]]=j;
    if(best.empty()||v<best)best=v;if(w<best)best=w;}return best;}
int properRetaining(const vector<int>&p,int h){int m=p.size(),c=0;
  for(u32 S=1;S<(1u<<m)-1;S++)if((S&1)&&(S>>h&1)&&(__builtin_popcount(S)&1)){bool ok=true;int nd=0;u32 T=0;
    for(int i=0;i<m;i++)if(S>>i&1){if((i&1)!=nd)ok=false;nd^=1;T|=1u<<p[i];} nd=0;for(int i=0;i<m&&ok;i++)if(T>>i&1){if((i&1)!=nd)ok=false;nd^=1;}
    if(ok)c++;}return c;}
int main(int c,char**v){
  modeB=c>1&&v[1][0]=='b';setvbuf(stdout,0,_IOLBF,0);derive();
  int e[2]={0,2},o[2]={1,3};St s;memset(&s,0,sizeof s);
  if(!modeB){s.k=2;for(int r=0;r<2;r++){s.row[r][0]=0;s.row[r][1]=1;}
    for(int m=0;m<16;m++){for(int r=0;r<2;r++){s.w[r][0]=e[m>>(2*r)&1];s.w[r][1]=o[m>>(2*r+1)&1];}explore(s);}}
  else{s.k=3;for(int r=0;r<2;r++)for(int i=0;i<3;i++)s.row[r][i]=i;
    for(int m=0;m<64;m++){for(int r=0;r<2;r++){int z=m>>(3*r);s.w[r][0]=o[z&1];s.w[r][1]=o[z>>1&1];s.w[r][2]=e[z>>2&1];}explore(s);printf("start %d done, visited %llu\n",m,visited);}}
  printf("visited %llu complete %llu guard %llu; rejected: group %llu parity %llu coverage %llu; max cands %llu\n",visited,complete_,guardHit,rejGroup,rejParity,rejCover,maxCand);
  for(int k=0;k<MAXK;k++)if(visK[k])printf("placed %d visited %llu expanded %llu\n",k,visK[k],expanded[k]);
  if(!modeB){vector<pair<const char*,vector<int>>> T={{"5",{0,2,1,4,3}},{"X",{0,2,4,6,1,8,5,3,7}},{"Y",{0,2,7,4,8,6,1,5,3}},{"Z",{0,2,11,4,9,6,10,8,12,7,1,5,3}}};
    for(auto&t:T)printf("row %s triangles %d\n",t.first,triangles(t.second));
    map<string,int> cnt;for(auto&r:rooted){vector<int>p(r.begin()+1,r.end());string n="OTHER";for(auto&t:T)if(canon(t.second)==canon(p))n=t.first;cnt[n]++;
      printf("%s head %d :",n.c_str(),r[0]);for(int x:p)printf(" %d",x);printf("  tri %d properRetaining %d\n",triangles(p),properRetaining(p,r[0]));}
    printf("distinct %zu\n",rooted.size());for(auto&x:cnt)printf("type %s: %d\n",x.first.c_str(),x.second);}
  else for(auto&r:completesB){for(int x:r)printf("%d ",x);puts("COMPLETE");}
}
