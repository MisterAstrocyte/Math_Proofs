/* periodic bar L x L x infinity: m = ln(lambda_0/lambda_1), and the numbers S_n = sum over y in Z_L^2 of <s_0 s_(n,y)> for n=0..8.   usage: per K L iterations */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <stdint.h>
static int L,A; static size_t N; static double v,wt[128];
static void T(double*f,double sg){ for(int i=0;i<A-1;i++){ size_t h=(size_t)1<<i; for(size_t s=0;s<N;s+=2*h) for(size_t q=0;q<h;q++){ double x=f[s+q],y=f[s+q+h]; f[s+q]=x+v*y; f[s+q+h]=v*x+y; } }
  for(size_t s=0;s<N/2;s++){ size_t r=N-1-s; double x=f[s],y=f[r]; f[s]=x+sg*v*y; f[r]=y+sg*v*x; } }
static uint32_t row(uint32_t s){ uint32_t o=0; for(int y=0;y<L;y++){ uint32_t r=(s>>(L*y))&((1u<<L)-1); o|=((r>>1)|((r&1)<<(L-1)))<<(L*y);} return o; }
static int un(uint32_t s){ uint32_t full=(A==32)?~0u:((1u<<A)-1); uint32_t c=((s>>L)|(s<<(A-L)))&full; return __builtin_popcount(s^row(s))+__builtin_popcount(s^c); }
int main(int c,char**a){ double K=atof(a[1]); L=atoi(a[2]); int it=atoi(a[3]); A=L*L; N=(size_t)1<<(A-1); v=exp(-2*K); for(int i=0;i<128;i++) wt[i]=pow(v,i/2.0);
  float*H=malloc(N*sizeof(float)); unsigned char*u=malloc(N); for(size_t s=0;s<N;s++) u[s]=un(s); free(H);
  double*e=malloc(N*sizeof(double)),*o=malloc(N*sizeof(double)),*q=malloc(N*sizeof(double)); for(size_t s=0;s<N;s++){ e[s]=1; }
  double l0=0,l1=0,p0=0,p1=0; 
  for(int k=0;k<it;k++){ double n=0; for(size_t s=0;s<N;s++) e[s]*=wt[u[s]]; T(e,1); for(size_t s=0;s<N;s++){ e[s]*=wt[u[s]]; n+=e[s]*e[s]; } l0=sqrt(n); for(size_t s=0;s<N;s++) e[s]/=l0; if(fabs(l0-p0)<1e-13*l0) break; p0=l0; }
  double Sn[400]; double nn=0; for(size_t s=0;s<N;s++){ int m=A-2*__builtin_popcountll(s); q[s]=o[s]=e[s]*m; nn+=o[s]*o[s]; }
  Sn[0]=2*nn/A; /* half of the states are stored: norms in e are those of half the space */
  double half=0; for(size_t s=0;s<N;s++) half+=e[s]*e[s]; double scale=1; int k;
  Sn[0]=nn/half/A;
  for(k=1;k<it&&k<400;k++){ double n=0,d=0,old=0; for(size_t s=0;s<N;s++) old+=o[s]*o[s]; for(size_t s=0;s<N;s++) o[s]*=wt[u[s]]; T(o,-1); for(size_t s=0;s<N;s++){ o[s]*=wt[u[s]]/l0; n+=o[s]*o[s]; d+=o[s]*q[s]; } l1=sqrt(n/old); Sn[k]=d/half/A; if(fabs(l1-p1)<1e-12*l1) break; p1=l1; }
  printf("K %.3f L %d  m_L %.8f   S_n:",K,L,-log(l1)); for(int j=0;j<=8&&j<k;j++) printf(" %.8f",Sn[j]); printf("  steps %d\n",k); (void)scale; }
