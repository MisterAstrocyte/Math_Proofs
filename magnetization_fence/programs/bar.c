/* Exact correlations of the Ising magnet in a free box a x b x c (a*b <= 25), by a transfer matrix, one site at a time.
   Only the half of the layer states with the last spin up is stored. "even" vectors f(~s)=f(s), "odd" vectors f(~s)=-f(s).
   usage: bar K a b c maxdz
   prints  dx dy dz  value = the largest correlation over pairs (x in the middle layer, y in it or up to maxdz layers further) with this difference */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <stdint.h>
static int a,b,c,A; static size_t N; static double K,v; static double wt[64]; static uint32_t mx,my;
static void T(double*f,double sg){ /* product over sites of the matrix ((1,v),(v,1)) */
  for(int i=0;i<A-1;i++){ size_t h=(size_t)1<<i;
    for(size_t s=0;s<N;s+=2*h) for(size_t q=0;q<h;q++){ double x=f[s+q],y=f[s+q+h]; f[s+q]=x+v*y; f[s+q+h]=v*x+y; } }
  for(size_t s=0;s<N/2;s++){ size_t r=N-1-s; double x=f[s],y=f[r]; f[s]=x+sg*v*y; f[r]=y+sg*v*x; } }
static inline double D(uint32_t s){ return wt[__builtin_popcount((s^(s>>1))&mx)+__builtin_popcount((s^(s>>a))&my)]; }
static double scl[64]; static double ratio(int lo,int hi){ double r=1; for(int j=lo;j<hi;j++) r/=scl[j]; return r; }
static double nrm(double*f){ double m=0; for(size_t s=0;s<N;s++) if(fabs(f[s])>m)m=fabs(f[s]); return ldexp(1.0,-ilogb(m)); }
static void mul(double*f,double m){ for(size_t s=0;s<N;s++) f[s]*=m; }
int main(int argc,char**argv){ K=atof(argv[1]); a=atoi(argv[2]); b=atoi(argv[3]); c=atoi(argv[4]); int maxdz=atoi(argv[5]);
  A=a*b; N=(size_t)1<<(A-1); v=exp(-2*K); for(int i=0;i<64;i++) wt[i]=pow(v,i);
  mx=my=0; for(int y=0;y<b;y++)for(int x=0;x<a;x++){ if(x+1<a) mx|=1u<<(x+a*y); if(y+1<b) my|=1u<<(x+a*y); }
  int m=(c-1)/2; double**F=calloc(c+1,sizeof(double*));
  double*f=malloc(N*sizeof(double)); for(size_t s=0;s<N;s++) f[s]=1;
  char*need=calloc(c+1,1); need[m]=1; for(int dz=0;dz<=maxdz&&c-1-m-dz>=0;dz++) need[c-1-m-dz]=1;
  int top=m>c-1-m?m:c-1-m;
  for(int j=0;j<=top;j++){ if(need[j]){ F[j]=malloc(N*sizeof(double)); memcpy(F[j],f,N*sizeof(double)); }
    if(j<top){ for(size_t s=0;s<N;s++) f[s]*=D(s); T(f,1); { double r=nrm(f); scl[j]=r; mul(f,r);} } }
  static double best[32][32][32]; double*g=f;
  for(int y0=0;y0<(b+1)/2;y0++)for(int x0=0;x0<(a+1)/2;x0++){ if(a==b&&x0<y0) continue; int i0=x0+a*y0; double Z=0;
    for(size_t s=0;s<N;s++){ double w=F[m][s]*D(s); Z+=w*F[c-1-m][s]; g[s]=((s>>i0)&1)?-w:w; }
    for(int dz=0;dz<=maxdz&&c-1-m-dz>=0;dz++){ double*R=F[c-1-m-dz]; double Cc[32]={0};
      if(dz){ T(g,-1); for(size_t s=0;s<N;s++) g[s]*=D(s); }
      for(size_t s=0;s<N;s++){ double w=g[s]*R[s]; Cc[31]+=w; for(int i=0;i<A-1;i++) if((s>>i)&1) Cc[i]+=w; }
      /* F[j+1]=r_j T D F[j]; g is not rescaled, so the same sum without the two spins is Z / (product of the r_j between) */
      double ZZ=Z*ratio(c-1-m-dz,c-1-m);
      for(int y=0;y<b;y++)for(int x=0;x<a;x++){ int i=x+a*y; double q=(i==A-1?Cc[31]:Cc[31]-2*Cc[i])/ZZ; int d[3]={abs(x-x0),abs(y-y0),dz};
        for(int p=0;p<2;p++)for(int r=0;r<2-p;r++) if(d[r]<d[r+1]){int t=d[r];d[r]=d[r+1];d[r+1]=t;}
        if(q>best[d[0]][d[1]][d[2]]) best[d[0]][d[1]][d[2]]=q; } } }
  for(int i=0;i<32;i++)for(int j=0;j<=i;j++)for(int k=0;k<=j;k++) if(best[i][j][k]>0) printf("%d %d %d %.12f\n",i,j,k,best[i][j][k]);
}
