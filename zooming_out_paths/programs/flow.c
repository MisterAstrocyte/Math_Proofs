/* Periodic cube of L x L x L Ising spins at coupling K, Swendsen-Wang algorithm.
   Given the clusters of a state, their signs are independent coins, so the moments of the total magnetization S
   follow exactly from the cluster sizes n (p_k = sum of (n/N)^k):
      S^2 -> p2,   S^4 -> 3 p2^2 - 2 p4,   S^6 -> 15 p2^3 - 30 p2 p4 + 16 p6      (all in units of N^2, N^4, N^6).
   The derivative with respect to K of a mean of such a quantity A is (2/p) Cov(A, o), with o the number of open bonds and p = 1 - exp(-2K).
   use: flow L K therm sweeps blocks seed
   prints for every block: L K sweeps, then the means of  A2 A4 A6  o/N  A2*o/N  A4*o/N  A6*o/N  |S|/N
   gcc -O3 -march=native -o flow flow.c -lm */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
#include <string.h>
static uint64_t s0,s1; static inline uint64_t nxt(void){ uint64_t a=s0,b=s1; s0=b; a^=a<<23; s1=a^b^(a>>17)^(b>>26); return s1+b; }
static int *P; static inline int root(int x){ while(P[x]!=x){ P[x]=P[P[x]]; x=P[x]; } return x; }
int main(int c,char**v){ int L=atoi(v[1]); double K=atof(v[2]); long th=atol(v[3]),sw=atol(v[4]); int nb=atoi(v[5]); s0=0x9E3779B97F4A7C15ULL*(strtoull(v[6],0,10)+1); s1=0xD1B54A32D192ED03ULL^s0; for(int i=0;i<50;i++) nxt();
  int N=L*L*L; signed char *S=malloc(N); int *cnt=malloc(4*N); P=malloc(4*N); for(int i=0;i<N;i++) S[i]=1; uint32_t p=(uint32_t)((1-exp(-2*K))*4294967296.0); int *nx=malloc(12*N);
  for(int z=0;z<L;z++)for(int y=0;y<L;y++)for(int x=0;x<L;x++){ int i=(z*L+y)*L+x; nx[3*i]=(z*L+y)*L+(x+1)%L; nx[3*i+1]=(z*L+(y+1)%L)*L+x; nx[3*i+2]=(((z+1)%L)*L+y)*L+x; }
  double iN=1.0/N;
  for(int b=-1;b<nb;b++){ double a[8]; memset(a,0,sizeof a); long n=b<0?th:sw; for(long it=0;it<n;it++){ for(int i=0;i<N;i++) P[i]=i; long open=0;
      for(int i=0;i<N;i++){ uint64_t r=nxt(); uint32_t r1=(uint32_t)r,r2=(uint32_t)(r>>32),r3=(uint32_t)(nxt()>>32);
        if(S[i]==S[nx[3*i]]&&r1<p){ open++; int A=root(i),B=root(nx[3*i]); if(A!=B){ if(A<B) P[B]=A; else P[A]=B; } }
        if(S[i]==S[nx[3*i+1]]&&r2<p){ open++; int A=root(i),B=root(nx[3*i+1]); if(A!=B){ if(A<B) P[B]=A; else P[A]=B; } }
        if(S[i]==S[nx[3*i+2]]&&r3<p){ open++; int A=root(i),B=root(nx[3*i+2]); if(A!=B){ if(A<B) P[B]=A; else P[A]=B; } } }
      memset(cnt,0,4*N); for(int i=0;i<N;i++){ int q=P[i]; q=P[q]; while(P[q]!=q) q=P[q]; P[i]=q; cnt[q]++; }
      if(b>=0){ double p2=0,p4=0,p6=0; for(int i=0;i<N;i++) if(cnt[i]){ double q=cnt[i]*iN,q2=q*q; p2+=q2; p4+=q2*q2; p6+=q2*q2*q2; }
        double A2=p2,A4=3*p2*p2-2*p4,A6=15*p2*p2*p2-30*p2*p4+16*p6,o=open*iN; a[0]+=A2; a[1]+=A4; a[2]+=A6; a[3]+=o; a[4]+=A2*o; a[5]+=A4*o; a[6]+=A6*o; }
      uint64_t bits=0; int left=0; double mag=0; for(int i=0;i<N;i++) if(P[i]==i){ if(!left){ bits=nxt(); left=64; } cnt[i]=(bits&1)?1:-1; bits>>=1; left--; } for(int i=0;i<N;i++){ S[i]=(signed char)cnt[P[i]]; mag+=S[i]; } if(b>=0) a[7]+=fabs(mag)*iN; }
    if(b>=0){ printf("%d %.9f %ld",L,K,sw); for(int k=0;k<8;k++) printf(" %.12g",a[k]/sw); printf("\n"); fflush(stdout); } }
  return 0; }
