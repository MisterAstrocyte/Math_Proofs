/* The function  < exp(t S / s) >  of the total magnetization S of a periodic box L x L x M of Ising spins, Swendsen-Wang algorithm.
   Given the clusters of a state, their signs are independent coins. So the mean over the signs is a product over the clusters of sizes n:
      < exp(h S) > = < prod cosh(h n) >,   < cos(h S) > = < prod cos(h n) >.
   use: cube L M K s therm sweeps blocks seed      s: any scale for the magnetization (about its standard deviation)
   prints for every block the means of S^2/s^2, S^4/s^4, S^6/s^6, S^8/s^8, |S|/s, then of prod cosh(t n/s) for t = 0.25, 0.5, ..., 6 and of prod cos(t n/s) for the same t.
   gcc -O3 -march=native -o cube cube.c -lm */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
#include <string.h>
static uint64_t s0,s1; static inline uint64_t nxt(void){ uint64_t a=s0,b=s1; s0=b; a^=a<<23; s1=a^b^(a>>17)^(b>>26); return s1+b; }
static int *P; static inline int root(int x){ while(P[x]!=x){ P[x]=P[P[x]]; x=P[x]; } return x; }
#define NT 24
int main(int c,char**v){ int L=atoi(v[1]),M=atoi(v[2]); double K=atof(v[3]),s=atof(v[4]); long th=atol(v[5]),sw=atol(v[6]); int nb=atoi(v[7]); s0=0x9E3779B97F4A7C15ULL*(strtoull(v[8],0,10)+1); s1=0xD1B54A32D192ED03ULL^s0; for(int i=0;i<50;i++) nxt();
  int N=L*L*M; signed char *S=malloc(N); int *cnt=malloc(4*N); P=malloc(4*N); for(int i=0;i<N;i++) S[i]=1; uint32_t p=(uint32_t)((1-exp(-2*K))*4294967296.0); int *nx=malloc(12*N); for(int z=0;z<M;z++)for(int y=0;y<L;y++)for(int x=0;x<L;x++){ int i=(z*L+y)*L+x; nx[3*i]=(z*L+y)*L+(x+1)%L; nx[3*i+1]=(z*L+(y+1)%L)*L+x; nx[3*i+2]=(((z+1)%M)*L+y)*L+x; }
  for(int b=-1;b<nb;b++){ double a[5+2*NT]; memset(a,0,sizeof a); long n=b<0?th:sw; for(long it=0;it<n;it++){ for(int i=0;i<N;i++) P[i]=i;
      for(int i=0;i<N;i++){ uint64_t r=nxt(); uint32_t r1=(uint32_t)r,r2=(uint32_t)(r>>32),r3=(uint32_t)(nxt()>>32); if(S[i]==S[nx[3*i]]&&r1<p){ int A=root(i),B=root(nx[3*i]); if(A!=B){ if(A<B) P[B]=A; else P[A]=B; } } if(S[i]==S[nx[3*i+1]]&&r2<p){ int A=root(i),B=root(nx[3*i+1]); if(A!=B){ if(A<B) P[B]=A; else P[A]=B; } } if(S[i]==S[nx[3*i+2]]&&r3<p){ int A=root(i),B=root(nx[3*i+2]); if(A!=B){ if(A<B) P[B]=A; else P[A]=B; } } }
      memset(cnt,0,4*N); for(int i=0;i<N;i++){ int q=P[i]; q=P[q]; while(P[q]!=q) q=P[q]; P[i]=q; cnt[q]++; }
      if(b>=0){ double m2=0,m4=0,m6=0,m8=0; int big[4096],nbig=0; double rest2=0,rest4=0; for(int i=0;i<N;i++) if(cnt[i]){ double q=cnt[i]/s,q2=q*q; m2+=q2; m4+=q2*q2; m6+=q2*q2*q2; m8+=q2*q2*q2*q2; if(q>0.02&&nbig<4096) big[nbig++]=cnt[i]; else { rest2+=q2; rest4+=q2*q2; } }
        a[0]+=m2; a[1]+=3*m2*m2-2*m4; a[2]+=15*m2*m2*m2-30*m2*m4+16*m6; a[3]+=105*m2*m2*m2*m2-420*m2*m2*m4+448*m2*m6+140*m4*m4-272*m8;
        for(int k=0;k<NT;k++){ double t=.25*(k+1),l=.5*t*t*rest2-t*t*t*t*rest4/12,ch=0,sg=1,lc=-.5*t*t*rest2-t*t*t*t*rest4/12; for(int j=0;j<nbig;j++){ double y=t*big[j]/s; ch+= y<18? log(cosh(y)) : y-0.693147180559945; double co=cos(y); if(co<0){ sg=-sg; co=-co; } lc+=log(co+1e-300); } a[5+k]+=exp(l+ch); a[5+NT+k]+=sg*exp(lc); } }
      /* new signs */ uint64_t bits=0; int left=0; double mag=0; for(int i=0;i<N;i++) if(P[i]==i){ if(!left){ bits=nxt(); left=64; } cnt[i]=(bits&1)?1:-1; bits>>=1; left--; } for(int i=0;i<N;i++){ S[i]=(signed char)cnt[P[i]]; mag+=S[i]; } if(b>=0) a[4]+=fabs(mag)/s; }
    if(b>=0){ printf("%d %d %.9f %.8g %ld",L,M,K,s,sw); for(int k=0;k<5+2*NT;k++) printf(" %.10g",a[k]/sw); printf("\n"); fflush(stdout); } }
  return 0; }
