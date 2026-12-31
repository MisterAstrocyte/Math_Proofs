/* flat.c: tables for the system of sigma and epsilon in the plane, with 34 digits.  gcc -O2 -shared -fPIC -o flatlib.so flat.c -lquadmath -lm */
#include <quadmath.h>
#include <stdlib.h>
#include <string.h>
typedef __float128 Q;
/* Taylor coefficients at z=1/2 (in x=z-1/2, times 2^-m) of z^h (1-z)^p 2F1(h-a,h+b;2h;z), divided by the value at 1/2 without the factor (1-z)^p; val = log2 of z^h 2F1 at 1/2 */
static void one(Q h,Q a,Q b,Q p,int L,Q*o,Q*val,const double*sc){
  Q A=h-a,B=h+b,C=2*h,f[64],g[64],u[64]; Q t=1,s=1,t1,s1=0; int n;
  if(h==0){ for(n=0;n<=L;n++) f[n]=0; f[0]=1; }
  else{
    for(n=0;n<200000;n++){ t=t*(A+n)*(B+n)/((C+n)*(n+1))*0.5Q; s+=t; if(fabsq(t)<1e-36Q*fabsq(s)&&n>8) break; }
    t=1; for(n=0;n<200000;n++){ if(n) t=t*(A+n)*(B+n)/((C+n)*n)*0.5Q; else t=A*B/C; s1+=t; if(fabsq(t)<1e-36Q*fabsq(s1)&&n>8) break; }  /* derivative: sum (n+1) c_(n+1) z^n */
    if(sc){ Q w=exp2q(-h-(Q)*sc); f[0]=s*w; f[1]=s1*0.5Q*w; } else { f[0]=1; f[1]=s1/s*0.5Q; }        /* sc: divide by 2^sc instead of the own value (which can vanish) */
    for(n=0;n+2<=L;n++){ Q F=f[n],G=f[n+1]*2; /* G: coefficient in x^(n+1) scaled by 2^-n */
      f[n+2]=((n*(n-1)+(A+B+1)*n+A*B)*F-(C-(A+B+1)*0.5Q)*(n+1)*G)/((Q)(n+1)*(n+2)); }
  }
  /* z^h = 2^-h (1+y)^h, (1-z)^p = 2^-p (1-y)^p with z = (1+y)/2 */
  g[0]=1; for(n=1;n<=L;n++) g[n]=g[n-1]*(h-n+1)/n;
  u[0]=1; for(n=1;n<=L;n++) u[n]=-u[n-1]*(p-n+1)/n;
  Q v[64]; int m; for(n=0;n<=L;n++){ v[n]=0; for(m=0;m<=n;m++) v[n]+=g[m]*u[n-m]; }
  for(n=0;n<=L;n++){ o[n]=0; for(m=0;m<=n;m++) o[n]+=v[m]*f[n-m]; }
  *val=(h==0||s<=0?0:log2q(s))-h;
}
void taylor(int n,const double*h,double a,double b,double p,const double*sc,int L,Q*o,double*val){ /* h values; a,b,p given exactly as doubles */
  for(int i=0;i<n;i++){ Q v; one((Q)h[i],(Q)a,(Q)b,(Q)p,L,o+(size_t)i*(L+1),&v,sc?sc+i:0); val[i]=(double)v; }
}
/* rows of one equation: par=1 only odd m+n, par=0 all m+n<=L, m<=n; sgn: factor (-1)^(m+n) */
int count(int L,int par){ int c=0; for(int k=0;k<=L;k++) if(!par||k%2) c+=k/2+1; return c; }
void rows(int R,const int*i1,const int*i2,const Q*T,int L,int par,int sgn,Q*o){
  int N=count(L,par);
  for(int r=0;r<R;r++){ const Q*x=T+(size_t)i1[r]*(L+1),*y=T+(size_t)i2[r]*(L+1); int c=0; Q*w=o+(size_t)r*N;
    for(int k=0;k<=L;k++) if(!par||k%2) for(int m=0;2*m<=k;m++){ Q t=(x[m]*y[k-m]+x[k-m]*y[m])*0.5Q; w[c++]=(sgn&&k%2)?-t:t; } }
}
/* inverse of R from a QR decomposition (modified Gram-Schmidt, twice) of the unit-length rows; U: N x N, new rows = rows * U */
int precond(int R,int N,const Q*A0,Q*U){
  Q*A=malloc(sizeof(Q)*(size_t)R*N); for(int r=0;r<R;r++){ Q s=0; for(int j=0;j<N;j++) s+=A0[(size_t)r*N+j]*A0[(size_t)r*N+j]; s=sqrtq(s); for(int j=0;j<N;j++) A[(size_t)j*R+r]=A0[(size_t)r*N+j]/s; }
  Q*W=calloc((size_t)N*N,sizeof(Q)); for(int j=0;j<N;j++) W[(size_t)j*N+j]=1;     /* columns combined: A*W */
  int bad=0;
  for(int j=0;j<N;j++){ Q*c=A+(size_t)j*R; Q n0=0; for(int r=0;r<R;r++) n0+=c[r]*c[r];
    for(int pass=0;pass<2;pass++) for(int i=0;i<j;i++){ Q*d=A+(size_t)i*R; Q s=0; for(int r=0;r<R;r++) s+=c[r]*d[r]; for(int r=0;r<R;r++) c[r]-=s*d[r]; for(int k=0;k<N;k++) W[(size_t)k*N+j]-=s*W[(size_t)k*N+i]; }
    Q n=0; for(int r=0;r<R;r++) n+=c[r]*c[r]; if(n<1e-60Q*n0) bad++; n=sqrtq(n); for(int r=0;r<R;r++) c[r]/=n; for(int k=0;k<N;k++) W[(size_t)k*N+j]/=n; }
  memcpy(U,W,sizeof(Q)*(size_t)N*N); free(A); free(W); return bad; }
void mult(int R,int N,const Q*A,const Q*U,double*o){
  for(int r=0;r<R;r++) for(int j=0;j<N;j++){ Q s=0; for(int k=0;k<=N-1;k++) s+=A[(size_t)r*N+k]*U[(size_t)k*N+j]; o[(size_t)r*N+j]=(double)s; } }
