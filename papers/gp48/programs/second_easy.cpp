// Second implementation of the window computation in the proof of Lemma 5.2:
// windows of lengths 1 to 4 for H9a and H13, components, and the two colourings.
#include "second_core.hpp"
void run(const char*nm,const Shape&H,string sp,string A,string B){
  int m=H.m;printf("%s:",nm);auto W=level1(H);printf(" %zu",W.size());vector<Win> prev;
  for(int l=2;l<=4;l++){prev=W;vector<Win> o;for(auto&w:W)extendWins(H,w,o);W=o;printf(" %zu",W.size());}
  unordered_map<string,int> ix;for(auto&w:prev)ix[w.key()]=ix.size();
  vector<vector<int>> g(prev.size());for(auto&w:W)g[ix.at(sub(w,0).key())].push_back(ix.at(sub(w,1).key()));
  vector<int> c;int nc=scc(g,vector<char>(prev.size(),1),c);printf("  components %d\n",nc);
  bool ok=true;for(int i=0;i<m;i++){string t{sp[i],A[i],A[(i+m-1)%m]};sort(t.begin(),t.end());ok&=t=="123";
    int p=H.p[i];t=string{sp[i],B[p],B[(p+m-1)%m]};sort(t.begin(),t.end());ok&=t=="123";}
  printf(" colouring proper: %d\n",ok);
  for(int k=0;k<nc;k++){u32 M=0;int sz=0;for(size_t i=0;i<prev.size();i++)if(c[i]==k)M|=gapmask(prev[i],m),sz++;
    set<char> col;printf("  comp size %d gaps",sz);for(int j=0;j<2*m;j++)if(M>>j&1){char x=j<m?A[j]:B[j-m];col.insert(x);printf(" %c%d(%c)",j<m?'A':'B',j%m+1,x);}
    printf(" colours %zu%s\n",col.size(),col.size()>2?" FAIL":"");}}
int main(){run("H9a",X9,"332233213","213121321","212313121");run("H13",Z13,"3321123113312","2132312321231","1213231232132");}
