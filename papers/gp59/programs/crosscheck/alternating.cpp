// Second check of the matching extension certificates, starting from signs.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
struct Edge { int x,y; };
int main(){
    int k,n,t;
    int seen[2]={},count=0;
    while(cin>>k>>n>>t){
        ++seen[k];
        int forbidden=t<0?0:((1<<t)|(1<<(t+n)));
        vector<Edge> edges;
        for(int i=0;i<n;++i)edges.push_back({i,n+i});
        vector<int> ports,parities;
        for(int r:{0,1}){
            vector<int> pos(n),Q(n); iota(Q.begin(),Q.end(),0);
            for(auto& x:pos)cin>>x;
            sort(Q.begin(),Q.end(),[&](int i,int j){return pos[i]<pos[j];});
            for(int i=0;i<n;++i){
                int x=Q[i],y=Q[(i+1)%n];
                int d=(pos[y]-pos[x]+1001)%1001;
                if(d==1)edges.push_back({x+r*n,y+r*n});
                else{
                    ports.push_back(x+r*n);ports.push_back(y+r*n);
                    parities.push_back((d-1)%2);
                }
            }
        }
        int a;cin>>a;
        int prescribed=0,used=0;
        vector<int> active;
        for(int i=0;i<a;++i){int u;cin>>u;prescribed|=1<<u;active.push_back(ports.at(u));}
        assert(cin && (int)active.size()==__builtin_popcount(prescribed));
        for(int i=0;i<(int)ports.size();++i){
            if(i%2==0)assert(__builtin_popcount((prescribed>>i)&3)%2==parities[i/2]);
            if(!(prescribed>>i&1)){
                assert(!(used>>ports[i]&1));
                used|=1<<ports[i];
            }
        }
        vector<int> adj(2*n);
        for(auto e:edges){adj[e.x]|=1<<e.y;adj[e.y]|=1<<e.x;}
        auto complete=[&](auto& self,int V,int h)->bool{
            if(!V)return !h;
            int x=__builtin_ctz(V);
            V^=1<<x;
            if(h && !(forbidden>>x&1) && self(self,V,h-1))return true;
            for(int z=adj[x]&V;z;z&=z-1)
                if(self(self,V^(z&-z),h))return true;
            return false;
        };
        auto pair=[&](auto& self,vector<int> P,vector<Edge> pairs)->void{
            if(!P.empty()){
                int v=P.back();P.pop_back();
                for(int l=0;l<(int)P.size();++l){
                    pairs.push_back({v,P[l]});
                    auto rest=P;rest.erase(rest.begin()+l);
                    self(self,rest,pairs);
                    pairs.pop_back();
                }
                return;
            }
            ++count;
            for(int mask=0;mask<(1<<(2*n-1));++mask){
                auto same=[&](Edge e){return ((mask>>e.x)&1)==((mask>>e.y)&1);};
                if(any_of(pairs.begin(),pairs.end(),same))continue;
                int touched=used;
                bool ok=true;
                for(auto e:edges)if(same(e)){
                    int both=(1<<e.x)|(1<<e.y);
                    if(both&touched){ok=false;break;}
                    touched|=both;
                }
                if(ok && complete(complete,((1<<(2*n))-1)^touched,2))return;
            }
            cerr<<"No signing at "<<seen[0]+seen[1]<<endl;exit(1);
        };
        pair(pair,active,{});
    }
    cout<<"Shore certificates "<<seen[0]<<" trial-side certificates "<<seen[1]<<
          " successful pairing checks "<<count<<'\n';
    assert(seen[0]==62 && seen[1]==20);
}
