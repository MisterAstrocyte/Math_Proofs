/* Finite pieces of the cubic lattice and the symmetries of the cube, for the walk bound on the critical coupling.
   Piece: sums over all spins of a piece but the six neighbours of the origin (the origin itself is left out), site by site.
   Names of pieces: 135c = cube of 27 sites with a cap of two layers of 3x3 sites on each face, the caps without their bonds to the corners of the cube;
   129 = all sites with |x|+|y|+|z| <= 4;  57 = all sites with x^2+y^2+z^2 <= 5. */
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <random>
#include <chrono>
#include <set>
#include <map>
#include <string>
typedef uint32_t u32; typedef uint64_t u64; typedef std::vector<u32> Vec;
static const int DX[6]={1,-1,0,0,0,0},DY[6]={0,0,1,-1,0,0},DZ[6]={0,0,0,0,1,-1};
static const int RR=15, SP=31;                                                         /* coordinates -15..15 */
static inline int sid(int x,int y,int z){ return ((x+RR)*SP+(y+RR))*SP+(z+RR); }
static inline bool inside(int x,int y,int z){ return abs(x)<=RR&&abs(y)<=RR&&abs(z)<=RR; }
static inline u32 bid(int x,int y,int z,int d){ if(d&1){ x+=DX[d];y+=DY[d];z+=DZ[d]; } return 3u*sid(x,y,z)+(d>>1); }   /* bond from (x,y,z) in direction d */
struct B3{ int x,y,z,ax; }; static inline B3 bdec(u32 b){ B3 r; r.ax=b%3; int s=b/3; r.z=s%SP-RR; s/=SP; r.y=s%SP-RR; r.x=s/SP-RR; return r; }
static std::vector<u32> GM[48]; static int GP[48][3],GS[48][3];
static u64 mix(u64 x){ x+=0x9e3779b97f4a7c15ULL; x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL; x=(x^(x>>27))*0x94d049bb133111ebULL; return x^(x>>31); }
static std::vector<u64> HM;                                                             /* hash of every bond */
static void gapply(int g,const int*v,int*w){ for(int i=0;i<3;i++) w[i]=GS[g][i]*v[GP[g][i]]; }
static void initsym(){ int p[3]={0,1,2},n=0; do{ for(int s=0;s<8;s++){ for(int i=0;i<3;i++){ GP[n][i]=p[i]; GS[n][i]=(s>>i&1)?-1:1; } n++; } }while(std::next_permutation(p,p+3));
  int NB=3*SP*SP*SP; HM.resize(NB); for(int b=0;b<NB;b++) HM[b]=mix(b+12345);
  for(int g=0;g<48;g++){ GM[g].assign(NB,~0u); for(int b=0;b<NB;b++){ B3 q=bdec(b); int u[3]={q.x,q.y,q.z},v[3]={q.x,q.y,q.z}; v[q.ax]++; if(v[q.ax]>RR) continue; int U[3],V[3]; gapply(g,u,U); gapply(g,v,V); int d=-1; for(int k=0;k<6;k++) if(U[0]+DX[k]==V[0]&&U[1]+DY[k]==V[1]&&U[2]+DZ[k]==V[2]) d=k; GM[g][b]=bid(U[0],U[1],U[2],d); } } }
/* ---------- finite piece of the lattice: elimination of all sites but the six neighbours of the origin (origin itself left out) */
struct Piece{ std::string name; std::vector<std::array<int,3>> site; struct Bond{ int p,q; u32 id; }; std::vector<Bond> bond; std::map<int,int> at;
  struct Step{ int p; std::vector<int> n; std::vector<int> tab; std::vector<std::vector<int32_t>> idx; std::vector<std::pair<int,int>> bd; }; std::vector<Step> st; std::vector<std::pair<std::vector<int>,int>> left; std::vector<std::pair<std::array<int,2>,int>> leftb; int nb6[6]; double cost; int width; std::vector<int> size;
  void build(const char*nm,int tries,unsigned seed){ name=nm; auto ok=[&](int x,int y,int z){ int r=x*x+y*y+z*z,l=abs(x)+abs(y)+abs(z),m=std::max(abs(x),std::max(abs(y),abs(z))); if(name=="27") return m<2; if(name=="57") return r<=5; if(name=="81") return r<=6; if(name=="93") return r<=8; if(name=="129") return l<=4; if(name=="153") return l<=4||(r==11&&m==3); if(name=="135c"||name=="135"){ if(m<2) return true; if(m>3) return false; int c=(abs(x)==m)+(abs(y)==m)+(abs(z)==m); return c==1&&l-m<=2&&abs(x*y*z)<=m&&(r-m*m)<=2; } return false; };
    auto okb=[&](int x,int y,int z,int X,int Y,int Z){ if(name!="135c") return true; int a=x*x+y*y+z*z,b=X*X+Y*Y+Z*Z; return !((a==3&&b==6)||(a==6&&b==3)); };
    for(int x=-4;x<=4;x++) for(int y=-4;y<=4;y++) for(int z=-4;z<=4;z++) if(ok(x,y,z)&&(x||y||z)){ at[sid(x,y,z)]=site.size(); site.push_back({x,y,z}); }
    int n=site.size(); for(int i=0;i<n;i++) for(int d=0;d<6;d+=2){ int x=site[i][0]+DX[d],y=site[i][1]+DY[d],z=site[i][2]+DZ[d]; auto it=at.find(sid(x,y,z)); if(it!=at.end()&&okb(site[i][0],site[i][1],site[i][2],x,y,z)) bond.push_back({i,it->second,bid(site[i][0],site[i][1],site[i][2],d)}); }
    for(int d=0;d<6;d++) nb6[d]=at[sid(DX[d],DY[d],DZ[d])]; std::vector<char> keep(n,0); for(int d=0;d<6;d++) keep[nb6[d]]=1;
    std::vector<std::vector<char>> G0(n,std::vector<char>(n,0)); for(auto&b:bond) G0[b.p][b.q]=G0[b.q][b.p]=1; std::mt19937 rnd(seed); std::vector<int> best; double bc=1e99;
    for(int tr=0;tr<tries;tr++){ auto G=G0; std::vector<char> al(n,1); std::vector<int> o; double c=0; int todo=n-6; while(todo){ double bk=1e99; int bp=-1; for(int p=0;p<n;p++) if(al[p]&&!keep[p]){ int k=0,f=0; std::vector<int> N; for(int q=0;q<n;q++) if(al[q]&&G[p][q]) N.push_back(q); k=N.size(); for(int i=0;i<k;i++) for(int j=i+1;j<k;j++) if(!G[N[i]][N[j]]) f++; double key=(tr%3==0? f*100.+k : tr%3==1? k*100.+f : f*3.+k*4.)+(rnd()%1000)*1e-3*(1+tr%4); if(key<bk){ bk=key; bp=p; } }
        std::vector<int> N; for(int q=0;q<n;q++) if(al[q]&&G[bp][q]) N.push_back(q); c+=pow(2.,N.size()+1); if(c>=bc) break; for(int a:N) for(int b:N) if(a!=b) G[a][b]=1; al[bp]=0; o.push_back(bp); todo--; } if(!todo&&c<bc){ bc=c; best=o; } }
    cost=bc; width=0; std::vector<std::pair<std::vector<int>,int>> tabs; std::vector<char> usedb(bond.size(),0); int nt=0;
    for(int p:best){ Step s; s.p=p; std::vector<int> N; auto add=[&](int q){ if(q!=p&&std::find(N.begin(),N.end(),q)==N.end()) N.push_back(q); }; std::vector<std::pair<std::vector<int>,int>> rest,mine; for(auto&t:tabs){ if(std::find(t.first.begin(),t.first.end(),p)!=t.first.end()) mine.push_back(t); else rest.push_back(t); }
      std::sort(mine.begin(),mine.end(),[](const std::pair<std::vector<int>,int>&a,const std::pair<std::vector<int>,int>&b){ return a.first.size()>b.first.size(); }); for(auto&t:mine) for(int q:t.first) add(q); for(size_t i=0;i<bond.size();i++) if(!usedb[i]&&(bond[i].p==p||bond[i].q==p)){ usedb[i]=1; int q=bond[i].p==p?bond[i].q:bond[i].p; add(q); s.bd.push_back({(int)i,q}); }
      s.n=N; int k=N.size(); width=std::max(width,k+1); for(auto&b:s.bd) b.second=std::find(N.begin(),N.end(),b.second)-N.begin();
      for(auto&t:mine){ s.tab.push_back(t.second); std::vector<int32_t> id(2<<k); for(int c=0;c<(2<<k);c++){ int r=0; for(size_t j=0;j<t.first.size();j++){ int q=t.first[j]; int bit=q==p?(c>>k&1):(c>>(std::find(N.begin(),N.end(),q)-N.begin())&1); r|=bit<<j; } id[c]=r; } s.idx.push_back(id); }
      st.push_back(s); rest.push_back({N,nt}); size.push_back(1<<k); nt++; tabs=rest; }
    left=tabs; for(size_t i=0;i<bond.size();i++) if(!usedb[i]){ int a=-1,b=-1; for(int d=0;d<6;d++){ if(nb6[d]==bond[i].p) a=d; if(nb6[d]==bond[i].q) b=d; } leftb.push_back({{a,b},(int)i}); } 
    for(auto&t:left) for(int&q:t.first){ int d0=-1; for(int d=0;d<6;d++) if(nb6[d]==q) d0=d; q=d0; } }
  struct Work{ std::vector<std::vector<double>> T; std::vector<double> a,b; };
  void prepare(Work&w)const{ w.T.resize(st.size()); int mx=0; for(size_t i=0;i<st.size();i++){ w.T[i].resize(size[i]); mx=std::max(mx,size[i]); } w.a.resize(mx); w.b.resize(mx); }
  /* W[64]: weight of the six neighbours' spins (bit d = spin of neighbour d down); gone[i]=1: bond i removed */
  void run(const std::vector<char>&gone,double ep,double em,Work&w,double*W)const{
    for(size_t i=0;i<st.size();i++){ const Step&s=st[i]; int k=s.n.size(),N=1<<k; double*__restrict a=w.a.data(),*__restrict b=w.b.data(),*__restrict T=w.T[i].data();
      if(s.tab.empty()) for(int c=0;c<N;c++) a[c]=b[c]=1; else for(size_t j=0;j<s.tab.size();j++){ const double*q=w.T[s.tab[j]].data(); const int32_t*x=s.idx[j].data(),*y=x+N; if(j==0) for(int c=0;c<N;c++){ a[c]=q[x[c]]; b[c]=q[y[c]]; } else for(int c=0;c<N;c++){ a[c]*=q[x[c]]; b[c]*=q[y[c]]; } }
      for(auto&bd:s.bd) if(!gone[bd.first]){ int h=1<<bd.second; if(h>=4) for(int c=0;c<N;c+=2*h){ for(int r=c;r<c+h;r++){ a[r]*=ep; b[r]*=em; } for(int r=c+h;r<c+2*h;r++){ a[r]*=em; b[r]*=ep; } } else for(int c=0;c<N;c++){ bool u=c&h; a[c]*=u?em:ep; b[c]*=u?ep:em; } }
      for(int c=0;c<N;c++) T[c]=a[c]+b[c]; }
    for(int s=0;s<64;s++){ double v=1; for(auto&t:left){ int r=0; for(size_t j=0;j<t.first.size();j++) r|=(s>>t.first[j]&1)<<j; v*=w.T[t.second][r]; } for(auto&b:leftb) if(!gone[b.second]) v*=((s>>b.first[0]&1)==(s>>b.first[1]&1))?ep:em; W[s]=v; } }
};
/* even sums: Z[B] = sum over even subsets E of B of t^|E| <s_E>  (six neighbours, origin left out) */
static void evensums(const double*W,double t,double*Z){ double f[64]; memcpy(f,W,sizeof f); for(int h=1;h<64;h*=2) for(int i=0;i<64;i+=2*h) for(int j=i;j<i+h;j++){ double x=f[j],y=f[j+h]; f[j]=x+y; f[j+h]=x-y; } double g[64]; for(int E=0;E<64;E++){ int n=__builtin_popcount(E); g[E]=(n&1)?0:std::max(0.,f[E]/f[0])*pow(t,n); } for(int h=1;h<64;h*=2) for(int i=0;i<64;i++) if(i&h) g[i]+=g[i^h]; memcpy(Z,g,sizeof g); }
static double now(){ return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
