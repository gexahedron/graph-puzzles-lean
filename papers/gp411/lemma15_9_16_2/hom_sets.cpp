// Lemma 16.2, step 2: a set S with (M1)-(M4) for each of the 537 cases.
// Input: cases.txt, written by hom_cases.py. Prints to the standard output one line per case: its number, the number of movable
// vertices, the least bound 2+e1-e2, whether the second criterion was successful for some set, and one set S. The word FAIL
// marks a case without a set S. verify_sets.py reads these lines from sets.txt. Prints the totals to the standard error.
// Optional argument a: (M3) is applied to every pair that does not consist of the two ends of the wall (not used in the paper).
#include <iostream>
#include <fstream>
#include <vector>
#include <map>
#include <array>
#include <string>
#include <algorithm>
#include <cstdio>
using namespace std; typedef unsigned u;
int main(int c,char**v){ string opt=c>1?v[1]:""; auto O=[&](char x){return opt.find(x)!=string::npos;};
 ifstream f("cases.txt"); int id,ex,N,M; int n5=0,n2=0,bad=0,tot=0; map<int,int> best;
 while(f>>id>>ex>>N>>M){ vector<int> s(N),rig(N),ord(N),unk(N),hub(N),we(N),ow(N); for(int i=0;i<N;i++)f>>s[i]>>rig[i]>>ord[i]>>unk[i]>>hub[i]>>we[i]>>ow[i];
  vector<array<int,3>>E(M); for(auto&e:E)f>>e[0]>>e[1]>>e[2]; if(ex)continue; tot++;
  vector<vector<int>> d(N,vector<int>(N,99)); for(int i=0;i<N;i++)d[i][i]=0; for(auto&e:E)d[e[0]][e[1]]=d[e[1]][e[0]]=1;
  for(int k=0;k<N;k++)for(int i=0;i<N;i++)for(int j=0;j<N;j++)d[i][j]=min(d[i][j],d[i][k]+d[k][j]);
  vector<vector<int>> nb(N); for(auto&e:E){nb[e[0]].push_back(e[1]);nb[e[1]].push_back(e[0]);}
  vector<int> mv; for(int i=0;i<N;i++)if(!rig[i])mv.push_back(i); int k=mv.size();
  vector<pair<int,int>> p3,p4; 
  for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)if(s[i]==s[j]){
   if(unk[i]&&unk[j]&&d[i][j]>3){ bool ends=O('a')?(we[i]&&we[j]):(we[i]||we[j]); if(!ends)p3.push_back({i,j});}
   if(rig[i]&&ord[i]&&rig[j]&&ord[j]){int m=99;for(int a:nb[i])for(int b:nb[j])m=min(m,d[a][b]); if(m>2)p4.push_back({i,j});}}
  int bb=99; bool sec=false; u secS=0;u bS=0; vector<int> al(E.size());
  vector<int> ns(N),in(N),cnt(N);
  for(u m=1;m<(1u<<k);m++){ int sum=0; for(int i=0;i<k;i++)if(m>>i&1)sum+=s[mv[i]]; if(sum!=1)continue;
   for(int i=0;i<N;i++){in[i]=0;cnt[i]=0;} for(int i=0;i<k;i++)if(m>>i&1)in[mv[i]]=1; for(int i=0;i<N;i++)ns[i]=in[i]?-s[i]:s[i];
   bool ok=true; for(auto&e:E)if(ns[e[0]]==ns[e[1]]){ if(++cnt[e[0]]>1||++cnt[e[1]]>1){ok=false;break;} } if(!ok)continue;
   for(int i=0;i<N&&ok;i++)if(unk[i]&&!in[i]&&cnt[i])ok=false;
   for(auto&p:p3)if(in[p.first]&&in[p.second]&&(cnt[p.first]||cnt[p.second])){ok=false;break;}
   for(auto&p:p4)if(cnt[p.first]&&cnt[p.second]){ok=false;break;}
   if(!ok)continue;
   int w=2; for(auto&e:E)if(in[e[0]]!=in[e[1]]){ if(s[e[0]]!=s[e[1]]){if(e[2])w++;} else if(e[2]==1)w--; }
   for(int i=0;i<N;i++)if(ow[i]&&in[i])w--;
   if(w<bb){bb=w;bS=m;}
   if((w==6||w==7)&&!sec){ vector<int> side(N,0); bool con=false,ch=true; 
     auto st=[&](int x,int y){ if(side[x]==-y)con=true; else if(!side[x]){side[x]=y;ch=true;} };
     for(int i=0;i<N;i++)if(hub[i])st(i,ns[i]); for(auto&e:E)if(e[2]==1&&ns[e[0]]==ns[e[1]]){st(e[0],ns[e[0]]);st(e[1],ns[e[0]]);}
     while(ch&&!con){ch=false; for(auto&e:E)for(int z=0;z<2;z++){int x=e[z],y=e[1-z]; if(!side[x])continue; if(e[2]==0||(e[2]==1&&side[x]!=ns[x]))st(y,side[x]);}}
     if(con){sec=true;secS=m;} } }
  best[bb]++; printf("%d movable %d minbound %d second %d S:",id,k,bb,(int)sec); u S=bb<=5?bS:secS; for(int i=0;i<k;i++)if(S>>i&1)printf(" %d",mv[i]); puts(bb>5&&!sec?" FAIL":"");
  if(bb<=5)n5++; else if(sec)n2++; else bad++; }
 fprintf(stderr,"cases %d: bound<=5 %d, second criterion %d, none %d;  min bound:",tot,n5,n2,bad); for(auto&b:best)fprintf(stderr," %d:%d",b.first,b.second); fprintf(stderr,"\n"); }
