/* Upper fence for the spontaneous magnetization. Cube of side L (3, 4 or 5) as a tile; the bonds between tiles are replaced by fields K*m(neighbour).
   Start with m=1 and repeat m <- <sigma>_{tile, fields K*m}. Every step gives an upper bound at every site.
   usage: tile K L steps      prints for each step the values at centre, and at the end all values up to symmetry */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <stdint.h>
static int L,A; static size_t N; static double K,v,wt[128]; static uint32_t mx,my;
static double m[5][5][5], M[5][5][5];
static void T(double*f){ for(int i=0;i<A;i++){ size_t h=(size_t)1<<i; for(size_t s=0;s<N;s+=2*h) for(size_t q=0;q<h;q++){ double x=f[s+q],y=f[s+q+h]; f[s+q]=x+v*y; f[s+q+h]=v*x+y; } } }
static double lo[1<<13],hi[1<<13]; static int A1;
/* weight of a layer: bonds and fields; a down spin at site i costs exp(-2 h_i) */
static void fields(int z){ double w[25]; for(int y=0;y<L;y++)for(int x=0;x<L;x++){ double h=0; if(x==0)h+=m[L-1][y][z]; if(x==L-1)h+=m[0][y][z]; if(y==0)h+=m[x][L-1][z]; if(y==L-1)h+=m[x][0][z]; if(z==0)h+=m[x][y][L-1]; if(z==L-1)h+=m[x][y][0]; w[x+L*y]=exp(-2*K*h); }
  for(int s=0;s<(1<<A1);s++){ double p=1; for(int i=0;i<A1;i++) if((s>>i)&1) p*=w[i]; lo[s]=p; }
  for(int s=0;s<(1<<(A-A1));s++){ double p=1; for(int i=0;i<A-A1;i++) if((s>>i)&1) p*=w[A1+i]; hi[s]=p; } }
static inline double D(uint32_t s){ return wt[__builtin_popcount((s^(s>>1))&mx)+__builtin_popcount((s^(s>>L))&my)]*lo[s&((1u<<A1)-1)]*hi[s>>A1]; }
static void mul(double*f){ double a=0; for(size_t s=0;s<N;s++) if(f[s]>a)a=f[s]; a=ldexp(1.0,-ilogb(a)); for(size_t s=0;s<N;s++) f[s]*=a; }
/* marginals of the layer with weight F(s)D(s)G(s) */
static void marg(double*F,double*G,int z){ double tot=0,dn[25]={0}; double*lw=calloc(1<<A1,sizeof(double)); 
  for(size_t t=0;t<((size_t)1<<(A-A1));t++){ double q=0; for(size_t r=0;r<((size_t)1<<A1);r++){ size_t s=(t<<A1)|r; double w=F[s]*G[s]*D(s); q+=w; lw[r]+=w; } tot+=q; for(int i=0;i<A-A1;i++) if((t>>i)&1) dn[A1+i]+=q; }
  for(int r=0;r<(1<<A1);r++) for(int i=0;i<A1;i++) if((r>>i)&1) dn[i]+=lw[r];
  for(int i=0;i<A;i++) M[i%L][i/L][z]=1-2*dn[i]/tot; free(lw); }
int main(int c,char**a){ K=atof(a[1]); L=atoi(a[2]); int st=atoi(a[3]); A=L*L; A1=A/2; N=(size_t)1<<A; v=exp(-2*K); for(int i=0;i<128;i++) wt[i]=pow(v,i);
  mx=my=0; for(int y=0;y<L;y++)for(int x=0;x<L;x++){ if(x+1<L) mx|=1u<<(x+L*y); if(y+1<L) my|=1u<<(x+L*y); }
  for(int x=0;x<L;x++)for(int y=0;y<L;y++)for(int z=0;z<L;z++) m[x][y][z]=1;
  double*G=malloc(N*sizeof(double)),*G1=malloc(N*sizeof(double)); int C=(L-1)/2;
  for(int k=1;k<=st;k++){ /* G_0=1, G_{j+1}=T D_j G_j ; layer z has weight G_z D_z G_{L-1-z} ; L<=5: store G_1 */
    for(size_t s=0;s<N;s++) G[s]=1;
    for(int j=0;j<L-1;j++){ fields(j); for(size_t s=0;s<N;s++) G[s]*=D(s); T(G); mul(G); int g=j+1; /* now G=G_g */
      if(g==1) memcpy(G1,G,N*sizeof(double));
      int z=L-1-g; if(z<=g){ if(z==g){ fields(z); marg(G,G,z);} else if(z==1){ fields(1); marg(G1,G,1);} else if(z==0){ fields(0); double*one=G1; for(size_t s=0;s<N;s++) one[s]=1; marg(one,G,0);} } }
    for(int x=0;x<L;x++)for(int y=0;y<L;y++)for(int z=0;z<L;z++){ int q[3]={x,y,z}; for(int i=0;i<3;i++) if(q[i]>L-1-q[i]) q[i]=L-1-q[i]; for(int i=0;i<2;i++)for(int j=0;j<2-i;j++) if(q[j]>q[j+1]){int t=q[j];q[j]=q[j+1];q[j+1]=t;}
       m[x][y][z]=M[q[2]][q[1]][q[0]]; }
    printf("%.4f L%d step %d centre %.9f\n",K,L,k,m[C][C][C]); fflush(stdout); }
  for(int x=0;x<=C;x++)for(int y=0;y<=x;y++)for(int z=0;z<=y;z++) printf("site %d %d %d %.9f\n",x,y,z,m[x][y][z]); }
