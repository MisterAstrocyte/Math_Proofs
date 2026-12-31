/* 4x4x4 cube with periodic ends: g(M) = sum over spins of exp(K sum ss') with M spins down, in doubles; first layer fixed (one state per symmetry class), three layers added spin by spin, closed with the first layer
   usage: per4 K  -> M, g(M) normalised */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#define S 65536
static int lay[S]; static double *a,*b;
static int rot(int s,int k){ int r=0; for(int y=0;y<4;y++)for(int x=0;x<4;x++) if(s>>(4*y+x)&1){ int X=x,Y=y,t; if(k&1) X=3-X; if(k&2) Y=3-Y; if(k&4){ t=X; X=Y; Y=t; } X=(X+(k>>3&3))&3; Y=(Y+(k>>5&3))&3; r|=1<<(4*Y+X); } return r; }
int main(int c,char**v){ double K=atof(v[1]); double w[2]={exp(K),exp(-K)}; for(int s=0;s<S;s++){ int e=0; for(int y=0;y<4;y++)for(int x=0;x<4;x++){ int i=s>>(4*y+x)&1; e+=1-2*(i^(s>>(4*y+(x+1)%4)&1)); e+=1-2*(i^(s>>(4*((y+1)%4)+x)&1)); } lay[s]=e; }
  double*ek=malloc(65*8*2); double E[65]; for(int e=-32;e<=32;e++) E[e+32]=exp(K*e); char*done=calloc(S,1); static double G[65]; a=malloc((size_t)S*49*8); b=malloc((size_t)S*49*8); int cls=0;
  for(int s0=0;s0<S;s0++){ if(done[s0]) continue; int m=0; for(int k=0;k<128;k++){ int r=rot(s0,k); if(!done[r]){ done[r]=1; m++; } } cls++; int d0=__builtin_popcount(s0); if(d0>8) { /* spin flip gives g(64-M)=g(M): classes with more than eight spins down are images */ }
    memset(a,0,(size_t)S*49*8); a[(size_t)s0*49]=m*E[lay[s0]+32];
    for(int l=1;l<4;l++){ int D=16*(l-1); for(int q=0;q<16;q++){ size_t h=1u<<q; for(size_t s=0;s<S;s++) if(!(s&h)){ double*__restrict A=a+s*49,*__restrict B=a+(s|h)*49; int top=D+q; for(int d=top+1;d>=0;d--){ double x=d<=top?A[d]:0,y=d<=top?B[d]:0; double x1=d>0?A[d-1]:0,y1=d>0?B[d-1]:0; double n0=w[0]*x+w[1]*y; double n1=w[1]*x1+w[0]*y1; b[s*49+d]=n0; b[(s|h)*49+d]=n1; } for(int d=0;d<=top+1;d++){ A[d]=b[s*49+d]; B[d]=b[(s|h)*49+d]; } } }
      for(size_t s=0;s<S;s++){ double x=E[lay[s]+32]; double*A=a+s*49; for(int d=0;d<=16*l;d++) A[d]*=x; } }
    for(size_t s=0;s<S;s++){ int u=__builtin_popcount(s^s0); double x=exp(K*(16-2*u)); double*A=a+s*49; for(int d=0;d<=48;d++) G[d+d0]+=x*A[d]; } }
  double Z=0; for(int i=0;i<=64;i++) Z+=G[i]; for(int i=0;i<=64;i++) printf("%d %.17g\n",i,G[i]/Z); fprintf(stderr,"classes %d Z %.10g\n",cls,Z); return 0; }
