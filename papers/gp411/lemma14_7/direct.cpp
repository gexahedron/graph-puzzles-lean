// Lemma 14.7, step 3: direct changes of the possible layouts, by (S1)-(S3), the bound omega and the properties (V1)-(V4).
// Input: layouts.txt, written by layouts.py. Prints to the standard output, for every layout without a direct change, its
// number and the number of its geometry in geometries.json (both from 0); table.py reads this list from residual.txt.
// Prints the totals to the standard error: possible layouts, layouts with a direct change, remaining layouts.
// Optional arguments: the maximal size of Q (default 8, as in the paper); 1 to use only omega<=5 (default 0).
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cstdint>
#include <cstring>
typedef uint64_t U; 
#define PC __builtin_popcountll
int main(int c_,char**v_){
 int maxq=c_>1?atoi(v_[1]):8; bool noprop=c_>2&&atoi(v_[2]);
 int gi,n,m,eP,out;char ty; long tot=0,dir=0,w5=0; int maxiso=0;
 FILE*f=fopen("layouts.txt","r");
 while(fscanf(f,"%d %c %d %d %d %d",&gi,&ty,&n,&m,&eP,&out)==6){
  std::vector<char>cl(n);std::vector<int>sg(n),hub(n),wl(n),A(m),B(m),R(m);
  for(int i=0;i<n;i++)if(fscanf(f," %c %d %d %d",&cl[i],&sg[i],&hub[i],&wl[i])!=4)abort();
  for(int i=0;i<m;i++)if(fscanf(f,"%d %d %d",&A[i],&B[i],&R[i])!=3)abort();
  std::vector<std::vector<int>>d(n,std::vector<int>(n,99));
  for(int i=0;i<n;i++)d[i][i]=0; for(int i=0;i<m;i++)d[A[i]][B[i]]=d[B[i]][A[i]]=1;
  for(int k=0;k<n;k++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(d[i][k]+d[k][j]<d[i][j])d[i][j]=d[i][k]+d[k][j];
  U wall=0; for(int i=0;i<n;i++)if(wl[i])wall|=1ull<<i;
  std::vector<int> ch; int ni=0; for(int i=0;i<n;i++){ if(cl[i]=='P'&&!(eP>>i&1))ch.push_back(i); if(cl[i]=='F'){ch.push_back(i);ni++;}}
  if(ni>maxiso)maxiso=ni;
  std::vector<U> ms(n,0); // singletons adjacent
  std::vector<int> alt; // alternating exterior edges
  for(int i=0;i<m;i++){int a=A[i],b=B[i]; if(cl[a]=='T'||cl[b]=='T')continue; if(sg[a]==sg[b]){ if(!(wl[a]&&wl[b]))abort(); continue;} alt.push_back(i);
    if(cl[a]=='M')ms[b]|=1ull<<a; if(cl[b]=='M')ms[a]|=1ull<<b;}
  bool found=false,f5=false; int k=ch.size();
  for(unsigned q=1;q<(1u<<k)&&!found;q++){ if(__builtin_popcount(q)>maxq)continue;
   U S=0; for(int i=0;i<k;i++)if(q>>i&1)S|=1ull<<ch[i]|ms[ch[i]];
   int s=0; for(int i=0;i<n;i++)if(S>>i&1)s+=sg[i]; if(abs(s)>1)continue;
   U e=0;bool ok=true;int rl=0; std::vector<std::pair<int,int>> op;
   for(int i:alt){bool a=S>>A[i]&1,b=S>>B[i]&1; if(a==b)continue; U x=1ull<<A[i]|1ull<<B[i]; if(e&x){ok=false;break;} e|=x; rl+=R[i]; int o=a?B[i]:A[i],in=a?A[i]:B[i]; if(cl[o]=='O')op.push_back({o,in});}
   if(!ok)continue;
   for(size_t i=0;i<op.size()&&ok;i++)for(size_t j=0;j<i;j++)if(sg[op[i].first]==sg[op[j].first]&&d[op[i].second][op[j].second]>2)ok=false;
   for(int x=0;x<n&&ok;x++)if(cl[x]=='M'&&(S>>x&1))for(int y=0;y<x;y++)if(cl[y]=='M'&&(S>>y&1)&&sg[x]==sg[y]&&((e>>x&1)||(e>>y&1))){
     if(wl[x]!=wl[y])continue; if(!wl[x]&&d[x][y]<=3)continue; ok=false;break;}
   if(!ok)continue;
   int base=rl+((ty=='K'&&PC(wall&S)!=1)?1:0);
   std::vector<int> nw(n); for(int i=0;i<n;i++)nw[i]=(S>>i&1)?-sg[i]:sg[i];
   for(int t=0;t<8&&!found;t++){ int T[3];int st=0; for(int i=0;i<3;i++){T[i]=(t>>i&1)?1:-1;st+=T[i];} int c=2*s-st; if(abs(c)!=1)continue;
    int cc=0,w=base;bool g=true; for(int a=0;a<3;a++){int z=0; if(T[a]==c){z++;cc++;if(a<2)w++;} for(int p=2*a;p<2*a+2;p++)if(nw[p]==T[a]){z++; if(e>>p&1)g=false; if(out>>p&1)w++;} if(z>1)g=false;}
    if(cc>1||!g)continue;
    if(w<=5){found=f5=true;break;}
    if(w>7||noprop)continue;
    for(int a=0;a<3;a++)nw[6+a]=T[a]; nw[9]=c;
    std::vector<int> sd(n,0);bool con=false; auto set=[&](int v,int x){ if(sd[v]==0){sd[v]=x;return true;} if(sd[v]!=x)con=true; return false;};
    for(int i=0;i<n;i++)if(hub[i])set(i,nw[i]);
    for(int i=0;i<m;i++)if(R[i]&&nw[A[i]]==nw[B[i]]){set(A[i],nw[A[i]]);set(B[i],nw[A[i]]);}
    bool chg=true; while(chg&&!con){chg=false; for(int i=0;i<m;i++){int a=A[i],b=B[i]; if(!R[i]){ if(sd[a])chg|=set(b,sd[a]); if(sd[b])chg|=set(a,sd[b]); }
       else if(nw[a]!=nw[b]){int x=nw[a]>0?a:b,y=a+b-x; if(sd[y]==1)chg|=set(x,1); if(sd[x]==-1)chg|=set(y,-1);} }}
    if(!con){int cnt=0;U u=0; for(int i=0;i<m;i++)if(sd[A[i]]&&sd[B[i]]&&sd[A[i]]!=sd[B[i]]){cnt++;U x=1ull<<A[i]|1ull<<B[i]; if(u&x)con=true; u|=x;} if(cnt>4)con=true;}
    if(con)found=true;
   }
  }
  if(found)dir++; if(f5)w5++; if(!found)printf("%ld %d\n",tot,gi);
  tot++;
 }
 fprintf(stderr,"possible %ld direct %ld (first success with omega<=5: %ld) remaining %ld; max isolates %d\n",tot,dir,w5,tot-dir,maxiso);
}
