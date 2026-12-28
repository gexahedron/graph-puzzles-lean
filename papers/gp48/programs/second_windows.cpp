// Second implementation of the computation of Section 9 for H9b: windows of
// lengths 1 to 6 with the comparison of lengths, cyclic states, records, the
// relation P, the rounds, the refinement after round 6 and the final types.
#include "second_core.hpp"
#include <ctime>
#include <cstring>
static const Shape&H=Y9; const int m=9;
static u32 arc(int r,int n,int p,int q,int d){ if(d<0)swap(p,q);u32 x=0;for(int i=p;i!=q;i=(i+1)%n)x|=1u<<(r*n+i);return x;}
// identifications: the sequence of positions of a restriction read with (exchange e,direction d,start s)
static const int LX[8][2]={{0,2},{0,6},{0,4},{0,9},{1,2},{1,7},{1,4},{1,9}};
static long rejX=0,rejZ=0,rejLex=0;
// true = placement survives. unit: known unit elementary intervals (bit r*n+i)
bool compareOK(const Lists&L,u32 unit){
  int n=L.n;u32 oldv[8];
  for(int c=0;c<8;c++){int r=LX[c][0],j=LX[c][1];int a=r?H.row2[j-1]:j-1,b=r?H.row2[j%9]:j%9;oldv[c]=arc(r,n,L.pos[r][a],L.pos[r][b],1);}
  return supports(L,-1,[&](u32 a,u32 b,int sz,int){
    if(sz!=9&&sz!=13)return true;
    int P[2][13],Q[2][13];int c=0;for(int i=0;i<n;i++)if(a>>i&1)P[0][c++]=i;c=0;for(int i=0;i<n;i++)if(b>>i&1)P[1][c++]=i;
    // Q[r][t]: rank in the other row of the t-th member of row r
    for(int r=0;r<2;r++)for(int t=0;t<sz;t++){int o=L.pos[1-r][L.id[r][P[r][t]]];Q[r][t]=lower_bound(P[1-r],P[1-r]+sz,o)-P[1-r];}
    for(int e=0;e<2;e++)for(int d=1;d>=-1;d-=2)for(int s=0;s<sz;s++){
      auto is=[&](const Shape&T){if(T.m!=sz)return false;for(int t=0;t<sz;t++){int x=((s+d*t)%sz+sz)%sz;
          if((((Q[e][x]-Q[e][s])*d)%sz+sz)%sz!=T.p[t])return false;}return true;};
      if(is(X9)){rejX++;return false;} if(is(Z13)){rejZ++;return false;}
      if(!is(Y9))continue;
      for(int k=0;k<8;k++){int r=LX[k][0],j=LX[k][1];int row=r?1-e:e;int st=r?Q[e][s]:s;
        int p=P[row][((st+d*(j-1))%9+9)%9],q=P[row][((st+d*j)%9+9)%9];
        u32 nw=arc(row,n,p,q,d),od=oldv[k];
        if(nw==od)continue;
        bool nu=__builtin_popcount(nw)==1&&(nw&unit),ou=__builtin_popcount(od)==1&&(od&unit);
        if(nu&&ou)continue;
        if((nw&od)==nw||(nu&&__builtin_popcount(od)>=2)){rejLex++;return false;}
        break;}
    }
    return true;});}
u32 domUnit(const Lists&L,int r,int x,int y){int p=L.pos[r][9+x],q=L.pos[r][9+y];assert(abs(p-q)==1);return 1u<<(r*L.n+min(p,q));}
u32 winUnit(const Lists&L,const Win&w){u32 u=0;for(int i=0;i+1<w.k;i++)u|=domUnit(L,w.row^(i&1),i,i+1);return u;}
struct Rec{int8_t code[3][2],ord[2][6];string key()const{string s;for(auto&c:code)for(int r=0;r<2;r++)s+=char(40+c[r]);for(int r=0;r<2;r++)for(int i=0;i<3;i++)s+=char('0'+ord[r][i]);return s;}};
Rec record(const Win&w,int c){int r=w.row^((c-1)&1); // row of domino (c-1,c)
  int idx[3]={c-1,c,c+1};if(r==1)swap(idx[0],idx[2]);Rec R;memset(&R,0,sizeof R);
  for(int i=0;i<3;i++)for(int q=0;q<2;q++)R.code[i][q]=w.code[idx[i]][q];
  for(int q=0;q<2;q++){int z=0;for(int i=0;i<w.k;i++)for(int t=0;t<3;t++)if(w.ord[q][i]==idx[t])R.ord[q][z++]=t;}return R;}
vector<Rec> recs;unordered_map<string,int> rix;
struct Graph{vector<Win> S;vector<vector<int>> g;vector<int> c;vector<u32> gm;};
vector<array<int,18>> cols; // link colours
void colourings(){for(int mask=0;mask<256;mask++){int A[9],sp[9];A[8]=1;A[0]=2;bool ok=true;int bit=0;
    for(int i=1;i<9;i++){int o1=A[i-1]==1?2:1,o2=6-A[i-1]-o1;A[i]=0;int v=(mask>>bit++&1)?o2:o1;if(i==8){if(v!=1){ok=false;break;}}A[i]=v;}
    if(!ok)continue;for(int i=0;i<9;i++)sp[i]=6-A[i]-A[(i+8)%9];
    for(int c0=1;c0<=3;c0++){array<int,18> C;int in=c0;bool k=true;for(int j=0;j<9&&k;j++){int s=sp[H.row2[j]];if(s==in)k=false;else{in=6-s-in;C[9+j]=in;}}
      if(!k||in!=c0)continue;for(int i=0;i<9;i++)C[i]=A[i];cols.push_back(C);}}}
u32 setmask(const char*I,const char*J){u32 x=0;for(;*I;I++)x|=1u<<(*I-'1');for(;*J;J++)x|=1u<<(9+*J-'1');return x;}
// conditioning
int condition(const Graph&G,vector<char>&alive,vector<int>&comp){
  int n=G.S.size(),nc;vector<array<array<char,324>,4>> mk;
  while(true){nc=scc(G.g,alive,comp);bool ch=false;
    vector<vector<int>> mem(nc);for(int i=0;i<n;i++)if(alive[i]){if(comp[i]<0){alive[i]=0;}else mem[comp[i]].push_back(i);}
    for(int k=0;k<nc;k++){vector<char> okS(mem[k].size(),1);
      for(int r=0;r<2;r++)for(int d=0;d<2;d++){char M[324]={0};bool c2=true;
        while(c2){c2=false;for(int i:mem[k]){const Win&w=G.S[i];int ty=w.code[2][0]*18+w.code[2][1];if(M[ty])continue;bool ok=true;
            for(int t=0;t<5&&ok;t++){int l=w.ord[r][d?4-t:t];if(l==2)break;if(w.code[l][r]/2==w.code[2][r]/2&&!M[w.code[l][0]*18+w.code[l][1]])ok=false;}
            if(ok){M[ty]=1;c2=true;}}}
        for(size_t z=0;z<mem[k].size();z++){const Win&w=G.S[mem[k][z]];for(int t=0;t<5;t++)if(!M[w.code[t][0]*18+w.code[t][1]])okS[z]=0;}}
      for(size_t z=0;z<mem[k].size();z++)if(!okS[z]){alive[mem[k][z]]=0;ch=true;}}
    if(!ch)return nc;}}
vector<vector<char>> P;u32 gaps3[3];
void stats(int rd){long d=0,o=0;u32 M=0;int R=recs.size();for(int i=0;i<R;i++){if(P[i][i]){d++;for(auto&c:recs[i].code)M|=1u<<(c[0]/2)|1u<<(9+c[1]/2);}for(int j=0;j<R;j++)o+=P[i][j];}
  printf("round %d: diag %ld ordered %ld mask %u   [cpu %.0fs]\n",rd,d,o,M,clock()/1e6);fflush(stdout);}
bool update(const Graph&G){int R=recs.size(),n=G.S.size();vector<vector<char>> Q(R,vector<char>(R,0));int f[4]={0};
  for(int a=0;a<R;a++)if(P[a][a]){vector<char> al(n);for(int i=0;i<n;i++)al[i]=G.c[i]>=0&&P[a][G.c[i]];
    vector<int> comp;int nc=condition(G,al,comp);vector<u32> U(nc,0);u32 all=0;
    for(int i=0;i<n;i++)if(al[i]){Q[a][G.c[i]]=1;U[comp[i]]|=G.gm[i];all|=G.gm[i];}
    bool bad=false;if(!Q[a][a])bad=true,f[0]++;
    if(!bad)for(auto&C:cols){bool any=false;for(u32 u:U){int s=0;for(int j=0;j<18;j++)if(u>>j&1)s|=1<<C[j];if(s==14)any=true;}if(!any){bad=true;f[1]++;break;}}
    if(!bad)for(u32 x:gaps3)if((all&~x)==0){bad=true;f[2]++;break;}
    if(bad)fill(Q[a].begin(),Q[a].end(),0);}
  bool ch=false;for(int a=0;a<R;a++)for(int b=0;b<R;b++){char v=Q[a][b]&&Q[b][a];if(v&&!P[a][b])puts("GREW?!");if(v!=P[a][b])ch=true,P[a][b]=v;}
  printf("  (emptied by i/ii/iii: %d %d %d)\n",f[0],f[1],f[2]);return ch;}
// graph on length-5 states from length-6 windows; keeps cyclic states only
Graph mk(const vector<Win>&W6,bool first){Graph G;unordered_map<string,int> ix;vector<Win> S;vector<vector<int>> g;
  auto id=[&](const Win&w){auto it=ix.emplace(w.key(),S.size());if(it.second){S.push_back(w);g.emplace_back();}return it.first->second;};
  for(auto&w:W6){int a=id(sub(w,0)),b=id(sub(w,1));g[a].push_back(b);}
  vector<int> c;int nc=scc(g,vector<char>(S.size(),1),c);vector<int> nw(S.size(),-1);
  for(size_t i=0;i<S.size();i++)if(c[i]>=0){nw[i]=G.S.size();G.S.push_back(S[i]);}
  G.g.resize(G.S.size());for(size_t i=0;i<S.size();i++)if(nw[i]>=0)for(int j:g[i])if(nw[j]>=0)G.g[nw[i]].push_back(nw[j]);
  printf("graph: states %zu cyclic %zu components %d\n",S.size(),G.S.size(),nc);
  for(auto&w:G.S){for(int c=1;c<4;c++){Rec R=record(w,c);if(first){if(rix.emplace(R.key(),recs.size()).second)recs.push_back(R);}
      if(c==2){G.c.push_back(-1);}}G.gm.push_back(gapmask(w,9));}
  for(size_t i=0;i<G.S.size();i++)G.c[i]=rix.at(record(G.S[i],2).key());
  return G;}
int main(){
  auto W=level1(H);printf("windows: %zu",W.size());
  for(int l=2;l<=6;l++){vector<Win> o;for(auto&w:W)extendWins(H,w,o);W=o;if(l==6){printf(" (len6 before comparison %zu)",W.size());vector<Win> k;
      for(auto&w:W){Lists L=build(H,6,w.code,w.ord);if(compareOK(L,winUnit(L,w)))k.push_back(w);}W=k;}printf(" %zu",W.size());fflush(stdout);}
  printf("\n rejections X %ld Z %ld lex %ld\n",rejX,rejZ,rejLex);
  Graph G=mk(W,true);int R=recs.size();printf("records %d  [cpu %.0fs]\n",R,clock()/1e6);
  colourings();printf("colourings %zu\n",cols.size());gaps3[0]=setmask("1289","23489");gaps3[1]=setmask("13456","6789");gaps3[2]=setmask("789","256");
  P.assign(R,vector<char>(R,0));for(int i=0;i<R;i++)P[i][i]=1;
  for(auto&w:G.S){int t[3];for(int c=0;c<3;c++)t[c]=rix.at(record(w,c+1).key());for(int a:t)for(int b:t)P[a][b]=1;}
  long s1=0,s2=0;for(int i=0;i<R;i++)for(int j=0;j<i;j++)s1+=P[i][j];printf("step1 pairs %ld\n",s1);fflush(stdout);
  for(int a=0;a<R;a++)for(int b=0;b<a;b++)if(!P[a][b]){
    int8_t code[6][2];for(int i=0;i<3;i++)for(int r=0;r<2;r++)code[i][r]=recs[a].code[i][r],code[3+i][r]=recs[b].code[i][r];
    vector<array<int8_t,6>> sh[2];
    for(int r=0;r<2;r++)for(int M=0;M<64;M++)if(__builtin_popcount(M)==3){array<int8_t,6> o;int x=0,y=0;for(int i=0;i<6;i++)o[i]=(M>>i&1)?recs[a].ord[r][x++]:3+recs[b].ord[r][y++];
      bool ok=true;for(int i=0;i<5;i++)if(code[o[i]][r]/2>code[o[i+1]][r]/2)ok=false;
      int ps[6];for(int i=0;i<6;i++)ps[o[i]]=i;for(int t=0;t<6;t+=3)if(abs(ps[t+1]-ps[t+(r?2:0)])!=1)ok=false;
      if(ok)sh[r].push_back(o);}
    bool hit=false;for(auto&u:sh[0]){for(auto&v:sh[1]){int8_t od[2][6];copy(u.begin(),u.end(),od[0]);copy(v.begin(),v.end(),od[1]);
        Lists L=build(H,6,code,od);if(!signok(L,-1))continue;
        u32 un=domUnit(L,0,0,1)|domUnit(L,1,1,2)|domUnit(L,0,3,4)|domUnit(L,1,4,5);
        if(compareOK(L,un)){hit=true;break;}}if(hit)break;}
    if(hit){P[a][b]=P[b][a]=1;s2++;}}
  printf("shuffle pairs %ld\n",s2);stats(0);
  int rd=0;bool ch=true;while(ch){ch=update(G);stats(++rd);}
  u32 M=0;for(int i=0;i<R;i++)if(P[i][i])for(auto&c:recs[i].code)M|=1u<<(c[0]/2)|1u<<(9+c[1]/2);
  printf("empty gaps:");for(int j=0;j<18;j++)if(!(M>>j&1))printf(" %c%d",j<9?'A':'B',j%9+1);puts("");
  vector<Win> W2;for(auto&w:W){if(gapmask(w,9)&~M)continue;Lists L=build(H,6,w.code,w.ord);u32 un=winUnit(L,w);
    for(int j=0;j<18;j++)if(!(M>>j&1)){int r=j/9,g=j%9;int a=r?H.row2[g]:g;un|=1u<<(r*15+L.pos[r][a]);}
    if(compareOK(L,un))W2.push_back(w);}
  printf("refined windows %zu\n",W2.size());Graph G2=mk(W2,false);
  ch=true;while(ch){ch=update(G2);stats(++rd);}
  set<int> T;for(int i=0;i<R;i++)if(P[i][i])T.insert(32*recs[i].code[1][0]+recs[i].code[1][1]);
  printf("final centre codes (%zu):",T.size());for(int t:T)printf(" %d",t);puts("");}
