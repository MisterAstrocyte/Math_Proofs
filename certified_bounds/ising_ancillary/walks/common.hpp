/* K <= K_c for the Ising magnet on Z^3 from weighted walks with a finite memory.
   H = Z^3 minus a finite set D of sites, a = current site, R = neighbours of a that are left, H' = H - a.
     <s_a s_x>_H = sum_{S odd in R} t^|S| <s_S s_x>_H' / Z(R),   Z(R) = sum_{E even in R} t^|E| <s_E>_H'
   |S|=3, S={b,c,d}:  GHS with s_b=+ :  <s_S s_x> <= <bx><cd>+<cx><bd>+<dx><bc> - 2<bx><bc><bd>   (b may be chosen)
   |S|=1,5:           Newman:           <s_S s_x> <= sum_b <bx><S-b>
   ->  chi_a(H) <= 1 + sum_b t/(1+t c_b) chi_b(H-a) - (2t^3/Z(R)) sum_S max_b <bc><bd> chi_b(H-a)
   Griffiths: c_b, <bc> >= their values in a finite piece; Z(R) <= its value in the piece with + boundary; chi_b(H-a) <= chi_b(Z^3-D'), D' any part of D+a. */
#include <array>
#include "piece.hpp"
#include <unordered_map>
#include <numeric>
#include <omp.h>
static std::vector<int> SM[48]; static std::vector<u64> HS; static int O,dl[6]; static std::vector<float> R2; static double PW=5.14;
struct St{ int n; int s[40]; uint8_t a[40]; };
static void initfast();
static void initsites(){ initsym(); int NS=SP*SP*SP; HS.resize(NS); R2.resize(NS); for(int i=0;i<NS;i++){ HS[i]=mix(i+777); int x=i/(SP*SP)-RR,y=(i/SP)%SP-RR,z=i%SP-RR; R2[i]=(x||y||z)?pow(x*x+y*y+z*z,-0.5*PW):9; }
  for(int g=0;g<48;g++){ SM[g].resize(NS); for(int i=0;i<NS;i++){ int v[3]={i/(SP*SP)-RR,(i/SP)%SP-RR,i%SP-RR},w[3]; gapply(g,v,w); SM[g][i]=sid(w[0],w[1],w[2]); } } O=sid(0,0,0); for(int d=0;d<6;d++) dl[d]=sid(DX[d],DY[d],DZ[d])-O; initfast(); }
static double PF[7]={0.02,1,4.83,12.1,23.3,38.6,58.4};  /* f^2.27 */
static void importance(const St&r,double*I){ for(int k=0;k<r.n;k++){ int f=6; for(int j=0;j<r.n;j++) for(int c=0;c<6;c++) if(r.s[j]==r.s[k]+dl[c]) f--; I[k]=R2[r.s[k]]*PF[f]*(1-1e-7*r.a[k]); } }
static void droplast(St&r){ double I[40]; importance(r,I); int b=-1; for(int k=0;k<r.n;k++) if(r.a[k]>0&&(b<0||I[k]<I[b])) b=k; for(int k=b;k+1<r.n;k++){ r.s[k]=r.s[k+1]; r.a[k]=r.a[k+1]; } r.n--; }
static void forget(St&r,int kk){ double I[40]; importance(r,I); while(r.n>kk){ int b=-1; for(int k=0;k<r.n;k++) if(r.a[k]>0&&(b<0||I[k]<I[b])) b=k; for(int k=b;k+1<r.n;k++){ r.s[k]=r.s[k+1]; r.a[k]=r.a[k+1]; I[k]=I[k+1]; } r.n--; } }
static std::vector<u64> HSG; static void initfast(){ int NS=SP*SP*SP; HSG.resize((size_t)NS*48); for(int i=0;i<NS;i++) for(int g=0;g<48;g++) HSG[(size_t)i*48+g]=HS[SM[g][i]]; }
static inline u64 canon(const St&s,int&gb){ alignas(64) u64 h[48]={0}; for(int i=0;i<s.n;i++){ const u64*__restrict q=&HSG[(size_t)s.s[i]*48]; for(int g=0;g<48;g++) h[g]+=q[g]; } u64 best=h[0]; gb=0; for(int g=1;g<48;g++) if(h[g]<best){ best=h[g]; gb=g; } return best; }
struct Map{ std::vector<u64> k; std::vector<int32_t> v; u64 mask=0; size_t cnt=0; Map(){ rehash(1024); } static u64 b(u64 x){ return x*0x9e3779b97f4a7c15ULL>>20; }
  void rehash(size_t c){ size_t m=1024; while(m<c) m<<=1; std::vector<u64> ok; std::vector<int32_t> ov; ok.swap(k); ov.swap(v); k.assign(m,0); v.assign(m,-1); mask=m-1; for(size_t i=0;i<ov.size();i++) if(ov[i]>=0){ u64 p=b(ok[i])&mask; while(v[p]>=0) p=(p+1)&mask; k[p]=ok[i]; v[p]=ov[i]; } }
  int find(u64 h)const{ u64 p=b(h)&mask; while(v[p]>=0){ if(k[p]==h) return v[p]; p=(p+1)&mask; } return -1; }
  void put(u64 h,int x){ if(++cnt*2>k.size()) rehash(k.size()*2); u64 p=b(h)&mask; while(v[p]>=0) p=(p+1)&mask; k[p]=h; v[p]=x; } };
struct Env{ float c[6],g[15],zup; };                                                   /* c_b, <bc>, upper bound of Z(R) */
static int PI[6][6];
struct Net{ std::vector<uint16_t> s; std::vector<uint8_t> a; std::vector<u64> off{0}; Map key; std::vector<std::array<int,6>> to; std::vector<Env> e; std::vector<double> V; int n=0;
  St get(int i)const{ St r; r.n=off[i+1]-off[i]; for(int k=0;k<r.n;k++){ r.s[k]=s[off[i]+k]; r.a[k]=a[off[i]+k]; } return r; }
  int add(const St&r){ int g; u64 h=canon(r,g); int it=key.find(h); if(it>=0) return it; for(int k=0;k<r.n;k++){ s.push_back(SM[g][r.s[k]]); a.push_back(r.a[k]); } off.push_back(s.size()); key.put(h,n); return n++; }
  int find(const St&r)const{ int g; return key.find(canon(r,g)); } };
static bool move(const St&s,int d,St&r){ int q=O+dl[d]; for(int k=0;k<s.n;k++) if(s.s[k]==q) return false; r.n=0; for(int k=0;k<s.n;k++){ r.s[r.n]=s.s[k]-dl[d]; r.a[r.n++]=std::min(250,s.a[k]+1); } r.s[r.n]=O-dl[d]; r.a[r.n++]=0; return true; }
/* ---- pieces ---- */
struct Loc{ Piece P; std::vector<std::vector<int>> sb; std::vector<int> outn; double K,t,ep,em; std::vector<double> fu,fd; double zt[64];
  void init(const char*nm,int tries){ P.build(nm,tries,1); int NS=SP*SP*SP; sb.assign(NS,{}); for(size_t i=0;i<P.bond.size();i++){ sb[sid(P.site[P.bond[i].p][0],P.site[P.bond[i].p][1],P.site[P.bond[i].p][2])].push_back(i); sb[sid(P.site[P.bond[i].q][0],P.site[P.bond[i].q][1],P.site[P.bond[i].q][2])].push_back(i); }
    outn.assign(P.site.size(),0); for(size_t i=0;i<P.site.size();i++){ int n=0; for(int d=0;d<6;d++){ int x=P.site[i][0]+DX[d],y=P.site[i][1]+DY[d],z=P.site[i][2]+DZ[d]; if(x||y||z) if(!P.at.count(sid(x,y,z))) n++; } outn[i]=n; } }
  void setK(double k){ K=k; t=tanh(k); ep=exp(k); em=exp(-k); }
};
static void envof(const Loc&L,const St&s,Piece::Work&w,Env&e,bool plus,double*raw=0,double*zall=0){ static thread_local std::vector<char> gone; gone.assign(L.P.bond.size(),0); for(int k=0;k<s.n;k++) for(int b:L.sb[s.s[k]]) gone[b]=1; int R=63; for(int d=0;d<6;d++) for(int k=0;k<s.n;k++) if(s.s[k]==O+dl[d]) R&=~(1<<d);
  double W[64],Z[64],f[64]; L.P.run(gone,L.ep,L.em,w,W); memcpy(f,W,sizeof f); for(int h=1;h<64;h*=2) for(int i=0;i<64;i+=2*h) for(int j=i;j<i+h;j++){ double x=f[j],y=f[j+h]; f[j]=x+y; f[j+h]=x-y; } evensums(W,L.t,Z);
  for(int d=0;d<6;d++) e.c[d]=(R>>d&1)?std::max(0.,(Z[R]/Z[R&~(1<<d)]-1)/L.t):0; for(int b=0;b<6;b++) for(int c=b+1;c<6;c++) e.g[PI[b][c]]=((R>>b&1)&&(R>>c&1))?std::max(0.,f[1<<b|1<<c]/f[0]):0;
  double up=L.zt[R]; 
  if(plus){ /* + boundary: every bond that leaves the piece ends on a spin up */ static thread_local std::vector<char> rem; rem.assign(L.P.site.size(),0); for(int k=0;k<s.n;k++){ auto it=L.P.at.find(s.s[k]); if(it!=L.P.at.end()) rem[it->second]=1; }
    const Piece&P=L.P; for(size_t i=0;i<P.st.size();i++){ const Piece::Step&q=P.st[i]; int k=q.n.size(),N=1<<k; double*__restrict a=w.a.data(),*__restrict b=w.b.data(),*__restrict T=w.T[i].data(); if(q.tab.empty()) for(int c=0;c<N;c++) a[c]=b[c]=1; else for(size_t j=0;j<q.tab.size();j++){ const double*Q=w.T[q.tab[j]].data(); const int32_t*x=q.idx[j].data(),*y=x+N; if(j==0) for(int c=0;c<N;c++){ a[c]=Q[x[c]]; b[c]=Q[y[c]]; } else for(int c=0;c<N;c++){ a[c]*=Q[x[c]]; b[c]*=Q[y[c]]; } }
      for(auto&bd:q.bd) if(!gone[bd.first]){ int h=1<<bd.second; for(int c=0;c<N;c++){ bool u=c&h; a[c]*=u?L.em:L.ep; b[c]*=u?L.ep:L.em; } }
      double fu=rem[q.p]?1:L.fu[P.st[i].p],fd=rem[q.p]?1:L.fd[P.st[i].p]; for(int c=0;c<N;c++) T[c]=a[c]*fu+b[c]*fd; }
    for(int s0=0;s0<64;s0++){ double v=1; for(auto&T:P.left){ int rr=0; for(size_t j=0;j<T.first.size();j++) rr|=(s0>>T.first[j]&1)<<j; v*=w.T[T.second][rr]; } for(auto&b:P.leftb) if(!gone[b.second]) v*=((s0>>b.first[0]&1)==(s0>>b.first[1]&1))?L.ep:L.em; for(int d=0;d<6;d++) if(!rem[P.nb6[d]]) v*=(s0>>d&1)?L.fd[P.nb6[d]]:L.fu[P.nb6[d]]; W[s0]=v; }
    double Zp[64]; evensums(W,L.t,Zp); up=std::min(up,Zp[R]); if(zall) memcpy(zall,Zp,sizeof Zp); }
  e.zup=up; if(raw){ for(int d=0;d<6;d++) raw[d]=(R>>d&1)?std::max(0.,(Z[R]/Z[R&~(1<<d)]-1)/L.t):0; for(int b=0;b<6;b++) for(int c=b+1;c<6;c++) raw[6+PI[b][c]]=((R>>b&1)&&(R>>c&1))?std::max(0.,f[1<<b|1<<c]/f[0]):0; raw[21]=up; } }
static void setfields(Loc&L);
static void ztable(Loc&L);
static void setfields(Loc&L){ L.fu.resize(L.P.site.size()); L.fd.resize(L.P.site.size()); for(size_t i=0;i<L.P.site.size();i++){ L.fu[i]=exp(L.K*L.outn[i]); L.fd[i]=exp(-L.K*L.outn[i]); } ztable(L); }
static void ztable(Loc&L){ for(int R=0;R<64;R++){ int r=__builtin_popcount(R); L.zt[R]=0.5*(pow(1+L.t,r)+pow(1-L.t,r)); } /* upper bound of Z(R): needs a piece with ALL its bonds; 135c lacks some, so 153 is used in its place */
  static Loc F; Loc*Q=&L; if(L.P.name=="135c"){ if(F.P.site.empty()) F.init("153",60); F.setK(L.K); for(int i=0;i<64;i++) F.zt[i]=1e9; F.fu.resize(F.P.site.size()); F.fd.resize(F.P.site.size()); for(size_t i=0;i<F.P.site.size();i++){ F.fu[i]=exp(F.K*F.outn[i]); F.fd[i]=exp(-F.K*F.outn[i]); } Q=&F; }
  Piece::Work w; Q->P.prepare(w); St s; s.n=0; Env e; double zz[64]; envof(*Q,s,w,e,true,0,zz); for(int R=0;R<64;R++) L.zt[R]=std::min(L.zt[R],zz[R]*(1+1e-12)); }
static int GH=1;
template<class E> static inline double stepsum(const E*c,const E*g,double zup,double t,const int*to,const double*V){ double a=0,v[6]; for(int b=0;b<6;b++){ v[b]=to[b]>=0?V[to[b]]:0; a+=t/(1+t*c[b])*v[b]; } if(GH){ double q=0; for(int b=0;b<4;b++) if(v[b]>0) for(int d=b+1;d<5;d++) if(v[d]>0) for(int e=d+1;e<6;e++) if(v[e]>0){ double x=g[PI[b][d]],y=g[PI[b][e]],z=g[PI[d][e]]; q+=std::max(x*y*v[b],std::max(x*z*v[d],y*z*v[e])); } a-=2*t*t*t/zup*q; } return a; }
/* weights of the six steps with the best choice of b(S) for the present V */
static void effw(const Net&N,int i,double t,double*w){ const Env&e=N.e[i]; double v[6]; for(int b=0;b<6;b++){ v[b]=N.to[i][b]>=0?N.V[N.to[i][b]]:0; w[b]=v[b]>0?t/(1+t*e.c[b]):0; } double q=2*t*t*t/e.zup; for(int b=0;b<4;b++) if(v[b]>0) for(int d=b+1;d<5;d++) if(v[d]>0) for(int f=d+1;f<6;f++) if(v[f]>0){ double x=e.g[PI[b][d]],y=e.g[PI[b][f]],z=e.g[PI[d][f]]; double A=x*y*v[b],B=x*z*v[d],C=y*z*v[f]; if(A>=B&&A>=C) w[b]-=q*x*y; else if(B>=C) w[d]-=q*x*z; else w[f]-=q*y*z; } }
/* power iteration; the floor 1e-6 keeps V positive for sets from which no step is possible */
static double solve(Net&N,double t,int it,double tol,double&lo){ int n=N.n; if((int)N.V.size()!=n) N.V.assign(n,1.); std::vector<double> U(n); std::vector<std::array<float,6>> W(n); double hi=0; int k=0; bool done=false; while(k<it&&!done){
#pragma omp parallel for schedule(static)
    for(int i=0;i<n;i++){ double w[6]; effw(N,i,t,w); for(int b=0;b<6;b++) W[i][b]=w[b]; }
    int in=std::min(40,it-k); for(int r=0;r<in;r++,k++){ hi=0; lo=1e9; double mx=0;
#pragma omp parallel for reduction(max:hi,mx) reduction(min:lo) schedule(static)
      for(int i=0;i<n;i++){ double a=0; const int*T=N.to[i].data(); const float*w=W[i].data(); for(int b=0;b<6;b++) if(T[b]>=0) a+=(double)w[b]*N.V[T[b]]; U[i]=a; hi=std::max(hi,a/N.V[i]); if(N.V[i]>1e-3) lo=std::min(lo,a/N.V[i]); mx=std::max(mx,a); }
#pragma omp parallel for schedule(static)
      for(int i=0;i<n;i++) N.V[i]=std::max(1e-6,0.15*N.V[i]+0.85*U[i]/mx); if(hi-lo<tol){ done=true; break; } } }
  hi=0; lo=1e9;
#pragma omp parallel for reduction(max:hi) reduction(min:lo) schedule(static)
  for(int i=0;i<n;i++){ double a=stepsum(N.e[i].c,N.e[i].g,N.e[i].zup,t,N.to[i].data(),N.V.data()); hi=std::max(hi,a/N.V[i]); if(N.V[i]>1e-3) lo=std::min(lo,a/N.V[i]); } return hi; }
static void closure(Net&N,int kk){ St e; e.n=0; N.add(e); for(int i=0;i<N.n;i++){ St s=N.get(i),r; std::array<int,6> T; for(int d=0;d<6;d++){ T[d]=-1; if(!move(s,d,r)) continue; if(r.n>kk) forget(r,kk); T[d]=N.add(r); } N.to.push_back(T); } }
static void allenv(Net&N,const Loc&L,int from,bool plus){ N.e.resize(N.n); int nt=omp_get_max_threads(); std::vector<Piece::Work> w(nt); for(auto&x:w) L.P.prepare(x);
#pragma omp parallel for schedule(dynamic,256)
  for(int i=from;i<N.n;i++) envof(L,N.get(i),w[omp_get_thread_num()],N.e[i],plus); }
