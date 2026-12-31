/* all correlations <s_a s_b> in the free cube of side L (3..5), a in the part (L-1)/2>=x>=y>=z>=0 of the cube, b everywhere.   usage: cube K L */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <stdint.h>
static int L,A; static size_t N; static double v,wt[64]; static uint32_t mx,my;
static void T(double*f,double sg){ for(int i=0;i<A-1;i++){ size_t h=(size_t)1<<i; for(size_t s=0;s<N;s+=2*h) for(size_t q=0;q<h;q++){ double x=f[s+q],y=f[s+q+h]; f[s+q]=x+v*y; f[s+q+h]=v*x+y; } }
  for(size_t s=0;s<N/2;s++){ size_t r=N-1-s; double x=f[s],y=f[r]; f[s]=x+sg*v*y; f[r]=y+sg*v*x; } }
static inline double D(uint32_t s){ return wt[__builtin_popcount((s^(s>>1))&mx)+__builtin_popcount((s^(s>>L))&my)]; }
int main(int c,char**a){ double K=atof(a[1]); L=atoi(a[2]); A=L*L; N=(size_t)1<<(A-1); v=exp(-2*K); for(int i=0;i<64;i++) wt[i]=pow(v,i);
  mx=my=0; for(int y=0;y<L;y++)for(int x=0;x<L;x++){ if(x+1<L) mx|=1u<<(x+L*y); if(y+1<L) my|=1u<<(x+L*y); }
  double*F[5]; for(int j=0;j<L;j++) F[j]=malloc(N*sizeof(double)); for(size_t s=0;s<N;s++) F[0][s]=1;
  for(int j=1;j<L;j++){ for(size_t s=0;s<N;s++) F[j][s]=F[j-1][s]*D(s)*0.0625; T(F[j],1); }
  double*g=malloc(N*sizeof(double)); int C=(L-1)/2;
  for(int z0=0;z0<=C;z0++)for(int y0=z0;y0<=C;y0++)for(int x0=y0;x0<=C;x0++){ int i0=x0+L*y0; double Z=0;
    for(size_t s=0;s<N;s++){ double w=F[z0][s]*D(s); Z+=w*F[L-1-z0][s]; g[s]=((s>>i0)&1)?-w:w; }
    for(int z=z0;z<L;z++){ if(z>z0){ for(size_t s=0;s<N;s++) g[s]*=0.0625; T(g,-1); for(size_t s=0;s<N;s++) g[s]*=D(s); }
      double tot=0,dn[25]={0}; for(size_t s=0;s<N;s++){ double w=g[s]*F[L-1-z][s]; tot+=w; for(int i=0;i<A-1;i++) if((s>>i)&1) dn[i]+=w; }
      for(int i=0;i<A;i++) printf("%d %d %d %d %d %d %.12f\n",x0,y0,z0,i%L,i/L,z,(i==A-1?tot:tot-2*dn[i])/Z); }
    } return 0; }
