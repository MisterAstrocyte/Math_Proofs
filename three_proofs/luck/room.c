/* room.c: derivatives of conformal blocks at the middle point in every (integer) dimension, two different outer sizes, 31 digits (pairs of doubles), eight fields at once.
   Recursion (4) of the paper "islands of several scalars":  G = sum_n sum_j c_nj r^(D+n) C_j(cos th).
   gcc -O3 -march=native -shared -fPIC -o roomlib.so room.c -lquadmath -lm      (needs AVX-512) */
#include <immintrin.h>
#include "flat_copy.c"          /* rows(), precond(), mult(), taylor(), count() of the plane's program, unchanged */
#include <math.h>
typedef __m512d V; typedef struct{V h,l;} W;
#define K(x) _mm512_set1_pd(x)
static inline W qts(V a,V b){ V s=_mm512_add_pd(a,b); W r={s,_mm512_sub_pd(b,_mm512_sub_pd(s,a))}; return r; }
static inline W ts(V a,V b){ V s=_mm512_add_pd(a,b),t=_mm512_sub_pd(s,a); W r={s,_mm512_add_pd(_mm512_sub_pd(a,_mm512_sub_pd(s,t)),_mm512_sub_pd(b,t))}; return r; }
static inline W tp(V a,V b){ V p=_mm512_mul_pd(a,b); W r={p,_mm512_fmsub_pd(a,b,p)}; return r; }
static inline W add(W a,W b){ W s=ts(a.h,b.h),t=ts(a.l,b.l); s=qts(s.h,_mm512_add_pd(s.l,t.h)); return qts(s.h,_mm512_add_pd(s.l,t.l)); }
static inline W addd(W a,V b){ W s=ts(a.h,b); return qts(s.h,_mm512_add_pd(s.l,a.l)); }
static inline W mul(W a,W b){ W p=tp(a.h,b.h); return qts(p.h,_mm512_add_pd(p.l,_mm512_fmadd_pd(a.h,b.l,_mm512_mul_pd(a.l,b.h)))); }
static inline W muld(W a,V b){ W p=tp(a.h,b); return qts(p.h,_mm512_fmadd_pd(a.l,b,p.l)); }
static inline W neg(W a){ V z=_mm512_setzero_pd(); W r={_mm512_sub_pd(z,a.h),_mm512_sub_pd(z,a.l)}; return r; }
static inline W quo(W a,W b){ V i=_mm512_div_pd(K(1.),b.h),q1=_mm512_mul_pd(a.h,i); W r=add(a,neg(muld(b,q1))); V q2=_mm512_mul_pd(r.h,i); r=add(r,neg(muld(b,q2))); V q3=_mm512_mul_pd(r.h,i); return addd(qts(q1,q2),q3); }
static inline W set(double h,double l){ W r={K(h),K(l)}; return r; }
/* sums over the layers: S[p,q] = sum_nj c_nj 2^-n E^p/p! g_q(j), E = D+n, p+2q <= L (order: p, then q); the factor 2^-D is left out.  g: table g_q(j), j < J, of the coefficients of C_j(cosh t) = sum g_q t^(2q) */
int npq(int L){ int c=0; for(int p=0;p<=L;p++) for(int q=0;p+2*q<=L;q++) c++; return c; }
static int batch(int l,V D,W A,W B,int nu2,int L,int J,const double*gh,const double*gl,const double*wh,const double*wl,W*S,W*c){
  int q1=L/2+1,n,j,p,q,M=npq(L); W Z={_mm512_setzero_pd(),_mm512_setzero_pd()}; for(j=0;j<J+2;j++) c[j]=Z; for(j=0;j<M;j++) S[j]=Z; c[l]=set(1.,0.); int d=nu2+2;
  for(n=0;l+n<J;n++){
    int j0=l-n; if(j0<0) j0=(l+n)&1;
    if(n){ W E=ts(D,K(n-1.)),EA=add(E,neg(A)),EB=add(E,neg(B)); W two=tp(D,K(2.*n));
      for(j=j0;j<=l+n;j+=2){ W s=Z;
        if(j>0) s=mul(mul(mul(addd(EA,K(j-1.)),addd(EB,K(j-1.))),set(wh[2*(j-1)],wl[2*(j-1)])),c[j-1]);
        W t=mul(mul(mul(addd(EA,K(-(j+1.+nu2))),addd(EB,K(-(j+1.+nu2)))),set(wh[2*(j+1)+1],wl[2*(j+1)+1])),c[j+1]); s=add(s,t);
        W Dn=addd(two,K((double)(n*(n-d))+(double)j*(j+nu2)-(double)l*(l+nu2)));
        __mmask8 z=_mm512_cmp_pd_mask(Dn.h,_mm512_setzero_pd(),_CMP_EQ_OQ); if(z) Dn.h=_mm512_mask_mov_pd(Dn.h,z,K(1.));
        s=quo(s,Dn); if(z){ s.h=_mm512_mask_mov_pd(s.h,z,_mm512_setzero_pd()); s.l=_mm512_mask_mov_pd(s.l,z,_mm512_setzero_pd()); }
        s.h=_mm512_mul_pd(s.h,K(.5)); s.l=_mm512_mul_pd(s.l,K(.5)); c[j]=s; } }
    W Q[32]; for(q=0;q<q1;q++) Q[q]=Z;
    for(j=j0;j<=l+n;j+=2){ Q[0]=add(Q[0],c[j]); for(q=1;q<q1;q++) Q[q]=add(Q[q],mul(c[j],set(gh[j*q1+q],gl[j*q1+q]))); }
    W E=ts(D,K((double)n)),w=set(1.,0.); int i=0,last=0; __mmask8 big=0;
    for(p=0;p<=L;p++){ for(q=0;p+2*q<=L;q++,i++){ W t=mul(w,Q[q]); S[i]=add(S[i],t); if((p==L&&q==0)||(p+2*q>=L-1)||i==0) big|=_mm512_cmp_pd_mask(_mm512_abs_pd(t.h),_mm512_mul_pd(K(1e-33),_mm512_abs_pd(S[i].h)),_CMP_GT_OQ); }
      w=mul(w,E); if(p) w=mul(w,set(wh[2*J+2*p],wl[2*J+2*p])); }          /* next power E^(p+1)/(p+1)!: 1/(p+1) comes from the table behind wh */
    (void)last; if(n>=3&&!big) return n; }
  return -1; }
int moments(int nf,const double*D,const int*ell,const double*Ah,const double*Al,const double*Bh,const double*Bl,int nu2,int L,int J,const double*gh,const double*gl,const double*wh,const double*wl,double*Sh,double*Sl){
  int M=npq(L),mx=0; W*S=aligned_alloc(64,sizeof(W)*(M+1)),*c=aligned_alloc(64,sizeof(W)*(J+4)); double t[8];
  for(int a=0;a<nf;){ int k=1; while(k<8&&a+k<nf&&ell[a+k]==ell[a]) k++;
    #define LOAD(X) ({ for(int i=0;i<8;i++) t[i]=X[a+(i<k?i:k-1)]; _mm512_loadu_pd(t); })
    V d=LOAD(D); W A,B; A.h=LOAD(Ah); A.l=LOAD(Al); B.h=LOAD(Bh); B.l=LOAD(Bl); int n=batch(ell[a],d,A,B,nu2,L,J,gh,gl,wh,wl,S,c); if(n<0) mx=-1; else if(mx>=0&&n>mx) mx=n;
    for(int m=0;m<M;m++){ _mm512_storeu_pd(t,S[m].h); for(int i=0;i<k;i++) Sh[(size_t)(a+i)*M+m]=t[i]; _mm512_storeu_pd(t,S[m].l); for(int i=0;i<k;i++) Sl[(size_t)(a+i)*M+m]=t[i]; }
    a+=k; }
  free(S); free(c); return mx; }
/* matrix from the sums S to the Taylor coefficients (in 2x, 2y; m <= n, m+n = 0,1,... or odd only) of ((1-X)(1-Y))^p G, times U.   K0: npq x (L+1)^2 table for p = 0 */
void link_(int L,int par,int sgn,const Q*K0,double ph,double pl,int N,const Q*U,Q*out){ int M=npq(L),S1_=L+1,n0=count(L,par); Q u[64],p=(Q)ph+(Q)pl; u[0]=1; for(int n=1;n<=L;n++) u[n]=-u[n-1]*(p-n+1)/n;
  Q*T=malloc(sizeof(Q)*n0);
  for(int i=0;i<M;i++){ const Q*k0=K0+(size_t)i*S1_*S1_; int c=0;
    for(int k=0;k<=L;k++) if(!par||k%2) for(int m=0;2*m<=k;m++){ int n=k-m; Q s=0; for(int a=0;a<=m;a++) for(int b=0;b<=n;b++){ Q x=k0[a*S1_+b]; if(x!=0) s+=x*u[m-a]*u[n-b]; } T[c++]=(sgn&&k%2)?-s:s; }
    if(U) for(int j=0;j<N;j++){ Q s=0; for(int k=0;k<n0;k++) s+=T[k]*U[(size_t)k*N+j]; out[(size_t)i*N+j]=s; } else for(int k=0;k<n0;k++) out[(size_t)i*n0+k]=T[k]; }
  free(T); }
/* out = S . M  (S pairs of doubles, M quads, result doubles or quads) */
void apply_(int nf,int M,int N,const double*Sh,const double*Sl,const Q*A,double*out,Q*outq){
  int N8=(N+7)/8*8; double*mh=aligned_alloc(64,8*(size_t)M*N8),*ml=aligned_alloc(64,8*(size_t)M*N8); for(int i=0;i<M;i++) for(int j=0;j<N8;j++){ Q x=j<N?A[(size_t)i*N+j]:0; mh[(size_t)i*N8+j]=(double)x; ml[(size_t)i*N8+j]=(double)(x-(Q)mh[(size_t)i*N8+j]); }
  double t[8],r[8]; for(int f=0;f<nf;f++) for(int j=0;j<N8;j+=8){ W s={_mm512_setzero_pd(),_mm512_setzero_pd()}; for(int i=0;i<M;i++){ W a={_mm512_load_pd(mh+(size_t)i*N8+j),_mm512_load_pd(ml+(size_t)i*N8+j)}; s=add(s,mul(a,set(Sh[(size_t)f*M+i],Sl[(size_t)f*M+i]))); }
    _mm512_storeu_pd(t,s.h); _mm512_storeu_pd(r,s.l); for(int k=0;k<8&&j+k<N;k++){ if(out) out[(size_t)f*N+j+k]=t[k]; if(outq) outq[(size_t)f*N+j+k]=(Q)t[k]+(Q)r[k]; } }
  free(mh); free(ml); }
void dd2q(int n,const double*h,const double*l,Q*o){ for(int i=0;i<n;i++) o[i]=(Q)h[i]+(Q)l[i]; }
/* interpolation in b: out = sum_k w_k X_k, X_k arrays of n pairs of doubles, one after the other; w_k = Lagrange polynomials at b for the nodes x_k */
void mix_(size_t n,int nb,const double*xh,const double*xl,double bh,double bl,const double*Xh,const double*Xl,double*oh,double*ol){
  W w[64]; for(int k=0;k<nb;k++){ Q a=1,b=(Q)bh+(Q)bl,xk=(Q)xh[k]+(Q)xl[k]; for(int i=0;i<nb;i++) if(i!=k){ Q xi=(Q)xh[i]+(Q)xl[i]; a*=(b-xi)/(xk-xi); } double h=(double)a; w[k]=set(h,(double)(a-(Q)h)); }
  for(size_t i=0;i<n;i+=8){ __mmask8 m=n-i>=8?255:(1<<(n-i))-1; W s={_mm512_setzero_pd(),_mm512_setzero_pd()}; for(int k=0;k<nb;k++){ W x={_mm512_maskz_loadu_pd(m,Xh+k*n+i),_mm512_maskz_loadu_pd(m,Xl+k*n+i)}; s=add(s,mul(x,w[k])); }
    _mm512_mask_storeu_pd(oh+i,m,s.h); _mm512_mask_storeu_pd(ol+i,m,s.l); } }
