#ifndef REAL
#define REAL double
#endif
/* Growth rate of an Ising network that is built atom by atom.  The state is N spins; one cycle is a list of updates.
   Update: the spin at place j is replaced by a new one, which has the coupling Ko to the old one, a field h,
   and couplings J to the spins that stand at the places b at that moment.  All weights are > 0.
   Collatz-Wielandt: ln of the growth per cycle lies between the smallest and the largest ln (Bw)/w.
   input: N U ; U lines "j Ko h n  b1 J1 ... bn Jn".   usage: site maxcycles tol < file
   The relative rounding error of one cycle is below 12 U 2^-53, and the stored old vector is rounded to 2^-24; both are added. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
int main(int c,char**v){
  int maxc=atoi(v[1]); double tol=atof(v[2]); int N,U; if(scanf("%d %d",&N,&U)!=2) return 1;
  int j[512],n[512],b[512][8]; double Ko[512],h[512],J[512][8];
  for(int u=0;u<U;u++){ if(scanf("%d %lf %lf %d",j+u,Ko+u,h+u,n+u)!=4) return 1; for(int k=0;k<n[u];k++) if(scanf("%d %lf",&b[u][k],&J[u][k])!=2) return 1; }
  int64_t M=(int64_t)1<<N; double*w=malloc(M*8); REAL*old=malloc(M*sizeof(REAL)); if(!w||!old){puts("memory");return 2;}
  #pragma omp parallel for
  for(int64_t s=0;s<M;s++) w[s]=1;
  double lo=0,hi=0; int it;
  for(it=1;it<=maxc;it++){
    #pragma omp parallel for
    for(int64_t s=0;s<M;s++) old[s]=(REAL)w[s];
    for(int u=0;u<U;u++){
      int m=j[u]; for(int k=0;k<n[u];k++) if(b[u][k]<m) m=b[u][k];
      int64_t run=(int64_t)1<<m, B=M>>m, Jb=(int64_t)1<<j[u]; double F[256],G[256];
      for(int a=0;a<(1<<n[u]);a++){ double e=h[u]; for(int k=0;k<n[u];k++) e+=J[u][k]*((a>>k)&1?-1:1); F[a]=exp(e); G[a]=exp(-e); }
      double p=exp(Ko[u]),q=exp(-Ko[u]); int nn=n[u],*bb=b[u];
      #pragma omp parallel for schedule(static)
      for(int64_t t=0;t<B;t++){ int64_t base=t<<m; if(base&Jb) continue; int a=0; for(int k=0;k<nn;k++) a|=(int)((base>>bb[k])&1)<<k;
        double fp=F[a]*p,fq=F[a]*q,gp=G[a]*p,gq=G[a]*q,*x=w+base,*y=w+base+Jb;
        for(int64_t i=0;i<run;i++){ double A=x[i],C=y[i]; x[i]=fp*A+fq*C; y[i]=gq*A+gp*C; } }
    }
    double mx=0,mn=1e300,nm=0;
    #pragma omp parallel for reduction(max:mx,nm) reduction(min:mn)
    for(int64_t s=0;s<M;s++){ double t=w[s]/old[s]; if(t>mx)mx=t; if(t<mn)mn=t; if(w[s]>nm)nm=w[s]; }
    lo=log(mn); hi=log(mx); double f=1/nm;
    #pragma omp parallel for
    for(int64_t s=0;s<M;s++) w[s]*=f;
    if(hi-lo<tol) break;
  }
  double err=12.0*U*ldexp(1,-53)+(sizeof(REAL)==4?1.01*ldexp(1,-24):0)+1e-14;
  printf("%.12f %.12f %d\n",lo-err,hi+err,it); return 0; }
