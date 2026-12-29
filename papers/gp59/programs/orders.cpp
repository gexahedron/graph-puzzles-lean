// Local order tests. All sets of labels are bit masks.
// A and B have coordinates indexed by position. pos and inv form the
// bijection. In the completed configuration A and D are indexed by label.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;

using List = array<int,26>;
int n, boundary;
bool distinct;
long long visits, finals, failures;

inline int bit(int x) { return 1 << x; }
inline int count(int x) { return __builtin_popcount(x); }
inline int step(int d) { return (d+(d<0)) & 1; }
inline int sign(int d) { return (d==0 || step(d)) ? 1 : -1; }

struct Order {
    List xy{};
    int ends=0;
};

vector<Order> generate(int k) {
    vector<Order> all;
    int least = distinct ? 2 : 1;
    auto gen = [&](auto &self, int lo, int rem, int first, Order X) -> void {
        if (!rem) {
            if (lo==n) all.push_back(X);
            return;
        }
        for (int l=least; l<=min(first,n-lo-least*(rem-1)); ++l) {
            if (rem==1 && l+lo!=n) continue;
            // Last gap parity is fixed by the odd total length.
            for (int odd=0; odd<=(lo!=0); ++odd) {
                for (int i=lo; i<lo+l; ++i)
                    X.xy[i] = i ? X.xy[i-1]+1+(i==lo ? 40+odd : 0) : 0;
                Order Y=X;
                Y.ends |= bit(lo) | bit(lo+l-1);
                self(self,lo+l,rem-1,lo==0 ? l : first,Y);
            }
        }
    };
    gen(gen,0,k,n,{});
    return all;
}

// C contains the outside edge xy, D contains the inside edge uv.
// A forced path from either inside label to an outside label suffices.
bool blocked(const List &C, const List &D, int x, int y, int u, int v, int t) {
    int base=bit(x)|bit(y), inside=bit(u)|bit(v);
    int E=0,F=0;
    auto arc=[&](int i) {
        return min(D[x],D[y])<D[i] && D[i]<max(D[x],D[y]);
    };
    for (int i=0; i<n; ++i) {
        if (-t*sign(C[i]-C[x])>0) E |= bit(i);
        bool flip = t<0 && i!=x && i!=y && arc(i)!=arc(u);
        if (sign(D[i]-D[u])*(flip ? -1 : 1)>0) F |= bit(i);
    }
    List force{};
    for (int i=0; i<n; ++i) for (int j=0; j<n; ++j) {
        // With negative entries allow either position for the two C
        // endpoints by ignoring all C edges incident with them.
        if (abs(C[i]-C[j])==1 && !(t<0 && ((bit(i)|bit(j))&base)))
            if (!(E&bit(i)) || (E&bit(j))) force[i] |= bit(j);
        if (abs(D[i]-D[j])==1 && (!(F&bit(i)) || (F&bit(j))))
            force[i] |= bit(j);
    }
    for (int left=inside; left;) {
        int i=__builtin_ctz(left);
        left=(left&(left-1)) | (force[i]&~inside);
        inside |= force[i];
    }
    return inside & base;
}

struct Test {
    List A,B,pos,inv;
    int row[26][26][26]; // [i][j][p] images at j if i maps to p

    void validate() {
        ++finals;
        List D{};
        for (int i=0; i<n; ++i) D[i]=B[pos[i]];
        for (int i=0; i<n-1; ++i) if (A[i+1]==A[i]+1)
            for (int j=0; j<n-1; ++j) if (B[j+1]==B[j]+1) {
                int x=inv[j],y=inv[j+1];
                int t=sign(A[x]-A[i]);
                if (t!=sign(A[y]-A[i]) || t!=sign(D[i]-B[j])
                    || t!=sign(D[i+1]-B[j])) continue;
                // At boundary twelve we need only a positive pair.
                if (boundary==12 || blocked(A,D,i,i+1,x,y,t)
                                 || blocked(D,A,x,y,i,i+1,t)) return;
            }
        ++failures;
        if (failures==1) {
            for (int i=0;i<n;++i) cerr<<A[i]<<" ";
            cerr<<endl;
            for (int i=0;i<n;++i) cerr<<D[i]<<" ";
            cerr<<endl;
        }
    }


    void dfs(const List& possible,int left,int right) {
        ++visits;
        if (!left) { validate(); return; }
        int k=-1,small=100,once=0,twice=0,thrice=0;
        for (int z=left; z; z&=z-1) {
            int i=__builtin_ctz(z),d=count(possible[i]);
            if (d<small) { small=d; k=i; }
            thrice |= twice&possible[i];
            twice |= once&possible[i];
            once |= possible[i];
        }
        if (once!=right) return;
        // Branch on a row with few choices, or on a scarce image.
        // Each branch assigns i to b and filters the other rows.
        auto work=[&](int i,int b) {
            int rest=left^bit(i),z=rest;
            List next;
            for (; z; z&=z-1) {
                int j=__builtin_ctz(z);
                if (!(next[j]=possible[j]&row[i][j][b]))return;
            }
            pos[i]=b; inv[b]=i;
            dfs(next,rest,right^bit(b));
        };
        if ((small>1 && twice!=right) || (small>2 && thrice!=right)){
            int b=__builtin_ctz(right^(twice==right?thrice:twice));
            for(int z=left;z;z&=z-1){
                int i=__builtin_ctz(z);
                if(possible[i]&bit(b))work(i,b);
            }
        } else for (int p=possible[k]; p; p&=p-1) work(k,__builtin_ctz(p));
    }

    void run(const Order &X,const Order &Y) {
        A=X.xy; B=Y.xy;
        List P{};
        int masks[11][26]={};
        for (int d=-5; d<=5; ++d)
            for (int x=0; x<n; ++x) for (int y=0; y<n; ++y) {
                int f=B[y]-B[x];
                if (!f || abs(d)+abs(f)<5) continue;
                if (abs(d)==1 && !step(f*d)) continue;
                if (abs(f)==1 && step(f*d)) continue;
                masks[5+d][x] |= bit(y);
            }
        for (int i=0; i<n; ++i) {
            P[i]=(bit(n)-1) & ((distinct && (bit(i)&X.ends)) ? ~Y.ends : -1);
            for (int j=0; j<n; ++j) if (i!=j) {
                int d=A[j]-A[i];
                // For large differences only the directed parity remains.
                if (abs(d)>5) d=step(d) ? 5 : -5;
                copy_n(masks[d+5],n,row[i][j]);
            }
        }
        dfs(P,bit(n)-1,bit(n)-1);
    }
};

int main() {
    cout<<"cut order intervalsA distinct lists visits bijections failures"<<endl;
    struct Range { int cut, lo, hi; };
    for (Range range : {Range{6,3,11}, Range{8,5,11},
                        Range{12,12,15}, Range{10,12,21}})
    for (n=range.lo; n<=range.hi; ++n) {
        int b=boundary=range.cut;
        distinct=(b==8 && n>=6) || b==10;
        for (int a=1; a<=b/4; ++a) {
            auto X=generate(a),Y=generate(b/2-a);
            visits=finals=failures=0;
            Test test;
            for (const auto &A:X) for (const auto &B:Y) test.run(A,B);
            cout<<b<<" "<<n<<" "<<a<<" "<<distinct<<" "<<X.size()*Y.size()
                <<" "<<visits<<" "<<finals<<" "<<failures<<endl;
            if (failures != 0) return 1;
        }
    }
}
