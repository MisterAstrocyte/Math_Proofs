// High-temperature coefficients chi_1 ... chi_N of the Ising susceptibility on an infinite lattice.
// Belongs to the paper "Congruences for the high-temperature susceptibility of the Ising model".
// Viet Dang, Dresden, Germany, 27 December 2026.
//
// Method: chi = sum over r of <s_0 s_r>. A set of bonds whose only odd sites are 0 and r consists of one connected piece that
// contains 0 and r, and of closed sets that do not touch it. All connected pieces with up to N bonds are found as trails from 0
// (each set is kept once, by a 64-bit hash). Each piece is multiplied by the ratio (closed sets that avoid it) / (all closed sets).
// Up to the order used here this ratio is 1 minus the closed polygons that touch the piece. This needs N - 1 < 2 p,
// where p is the length of the shortest polygon.
//
// Compile:  g++ -O3 -o series series.cpp
// Use:      ./series zd 3 8     simple cubic lattice Z^3 up to chi_8
//           ./series bcc 4 6    bcc_4      ./series d 4 5    D_4      ./series a 4 6    A_4      ./series h 5 9    H_5
// A second line of output gives the largest distance from a whole number that rounding had to remove (it should be 0).
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U; typedef vector<signed char> P;
int D,sub,q,N,pmin; vector<vector<int>> dir;
static inline U mixh(U x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;x^=x>>31;return x;}
struct S{int c[8];}; 
U vh(const S&a){U h=0;for(int i=0;i<D;i++)h=mixh(h*1000003ULL+(U)(a.c[i]+20)+0x9e3779b97f4a7c15ULL);return h;}
U eh(U a,U b){return mixh((a<b?a:b)*3+mixh(a<b?b:a));}
vector<vector<U>> H; vector<map<U,vector<S>>> small; int smallmax;
vector<vector<vector<S>>> poly; // poly[j]: closed sets of j bonds through 0 of sublattice 0 (vertex lists)
S path[32]; U ph[32]; U edge[32];
void trail(int k,U acc,int L){ if(k>0 && ph[k]!=ph[0]){ H[k].push_back(acc); if(k<=smallmax && !small[k].count(acc)){ vector<S> v; vector<U> s; for(int i=0;i<=k;i++) if(find(s.begin(),s.end(),ph[i])==s.end()){s.push_back(ph[i]);v.push_back(path[i]);} small[k][acc]=v; } }
  if(k==L) return; int sg=(sub==2&&(path[k].c[D]&1))?-1:1;
  for(int d=0;d<q;d++){ S n=path[k]; for(int i=0;i<D;i++)n.c[i]+=sg*dir[d][i]; n.c[D]=path[k].c[D]^(sub==2); U h=vh(n),e=eh(ph[k],h); bool u=0; for(int i=0;i<k;i++) if(edge[i]==e){u=1;break;} if(u)continue; path[k+1]=n; ph[k+1]=h; edge[k]=e; trail(k+1,acc+e,L);} }
void walk(int k,int L,set<U>&seen){ // self-avoiding polygons through 0
  int sg=(sub==2&&(path[k].c[D]&1))?-1:1; for(int d=0;d<q;d++){ S n=path[k]; for(int i=0;i<D;i++)n.c[i]+=sg*dir[d][i]; n.c[D]=path[k].c[D]^(sub==2); U h=vh(n);
    if(k+1==L){ if(h!=ph[0]||n.c[D]!=0) continue; U acc=0; for(int i=0;i<L;i++) acc+=eh(ph[i],i+1<L?ph[i+1]:ph[0]); if(seen.insert(acc).second) poly[L].push_back(vector<S>(path,path+L)); continue; }
    bool u=0; for(int i=0;i<=k;i++) if(ph[i]==h){u=1;break;} if(u)continue; 
    int m=0; for(int i=0;i<D;i++) m=max(m,abs(n.c[i])); path[k+1]=n; ph[k+1]=h; walk(k+1,L,seen);} }
int main(int c,char**a){
  if(c<4){puts("series zd|bcc|d|a|h  dimension  N");return 1;} string t=a[1]; int d=atoi(a[2]); N=atoi(a[3]); sub=1; vector<int> z;
  auto unit=[&](int n,int i,int s,int j,int u){vector<int> v(n,0); v[i]+=s; if(j>=0)v[j]+=u; dir.push_back(v);};
  if(t=="zd"){D=d;pmin=4;for(int i=0;i<d;i++)for(int s:{1,-1})unit(d,i,s,-1,0);}
  else if(t=="d"){D=d;pmin=d>2?3:4;for(int i=0;i<d;i++)for(int j=i+1;j<d;j++)for(int s:{1,-1})for(int u:{1,-1})unit(d,i,s,j,u);}
  else if(t=="a"){D=d+1;pmin=3;for(int i=0;i<=d;i++)for(int j=0;j<=d;j++)if(i!=j)unit(d+1,i,1,j,-1);}
  else if(t=="bcc"){D=d;pmin=4;for(int m=0;m<(1<<d);m++){vector<int> v(d);for(int i=0;i<d;i++)v[i]=(m>>i&1)?1:-1;dir.push_back(v);}}
  else if(t=="h"){D=d;sub=2;pmin=6;for(int i=0;i<d;i++)unit(d,i,1,-1,0);}
  else {puts("unknown lattice");return 1;}
  q=dir.size(); if(D>7){puts("at most 7 coordinates");return 1;} if(N-1>=2*pmin){printf("N must be at most %d here\n",2*pmin);return 1;} double worst=0;
  H.resize(N+1); smallmax=N-pmin; small.resize(max(smallmax,0)+1); memset(path,0,sizeof path); ph[0]=vh(path[0]); trail(0,0,N);
  poly.resize(N+1); for(int L=pmin;L<=N-1;L++){ set<U> seen; memset(path,0,sizeof path); ph[0]=vh(path[0]); walk(0,L,seen); }
  vector<long long> cnt(N+1,0); for(int k=1;k<=N;k++){ sort(H[k].begin(),H[k].end()); cnt[k]=unique(H[k].begin(),H[k].end())-H[k].begin(); }
  for(int n=1;n<=N;n++){ long double t=cnt[n]; // minus closed sets that touch
    for(int k=1;k<=n-pmin&&k<=smallmax;k++){ int j=n-k; if(j>N-1||poly[j].empty())continue; long double T=0; for(auto&r:small[k]){ set<U> V; for(auto&s:r.second)V.insert(vh(s)); for(auto&s:r.second){ int sg=(sub==2&&(s.c[D]&1))?-1:1; for(auto&p:poly[j]){ int m=0; for(auto&x:p){ S y=s; for(int i=0;i<D;i++) y.c[i]+=sg*x.c[i]; if(V.count(vh(y)))m++; } T+=1.0L/m; } } } t-=T; }
    printf("%.0Lf%c",roundl(t),n<N?' ':'\n'); worst=max(worst,(double)fabsl(t-roundl(t))); }
  printf("%g\n",worst);
}
