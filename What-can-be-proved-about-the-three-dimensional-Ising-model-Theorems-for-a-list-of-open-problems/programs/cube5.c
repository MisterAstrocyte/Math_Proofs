/* 5x5x5 cube with free ends: value of the partition polynomial at z, modulo a small prime p < 2048, x = exp(-2K) mod p; states of the last 25 spins, newest spin = top bit.
   usage: tm5 p x k0 k1 : for y = k0..k1-1 prints y and Z(z)/(z+1) as a value of Q(y), computed with z in F_p or F_p^2 (z^2 = y z - 1): Z(z) z^-62/(z+1) = Q(y) */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint16_t u16; typedef uint32_t u32; typedef int32_t i32;
#define A 5
#define W 25
static u32 p; static float ip;
static inline u32 red(u32 x){ x-=p*(u32)((float)x*ip); x+=p&-(x>>31); u32 y=x-p; return (y>>31)?x:y; }
/* numbers u+v z with z^2 = y z - 1 are stored in two arrays; the sum is linear, so a new spin down multiplies by z:  (u+vz) z = -v + (u+yv) z */
int main(int c,char**a){ p=atoi(a[1]); u32 X=atoi(a[2])%p; int k0=atoi(a[3]),k1=atoi(a[4]); ip=(1.0f-3e-7f)/p; u32 w[4]={1,X,X*X%p,X*X%p*X%p}; size_t S=1u<<W,H=S>>1; u16*u=aligned_alloc(64,2*S),*v=aligned_alloc(64,2*S),*U=aligned_alloc(64,2*S),*V=aligned_alloc(64,2*S);
  for(int y=k0;y<k1;y++){ memset(u,0,2*S); memset(v,0,2*S); u[0]=1; size_t top=1; /* spins not yet set are 0 and carry no bond */
    for(int i=0;i<125;i++){ int q=i%W,ax=q%A>0,ay=q/A>0,az=i>=W; 
      for(size_t hi=0;hi<32;hi++){ int l=hi>>4&1,m=hi&1; /* bit 23 of the new index without the top bit = previous site, bit 19 = the site five before */
        for(int t=0;t<2;t++){ int e=(ax&&l!=t)+(ay&&m!=t); u32 w0=w[e+(az&&t!=0)],w1=az?w[e+(t!=1)]:0; const u16*__restrict x=u+(hi<<20),*__restrict z=v+(hi<<20); u16*__restrict R=U+(hi<<19)+t*H,*__restrict T=V+(hi<<19)+t*H; 
          if(!t) for(size_t s=0;s<(1u<<19);s++){ R[s]=red(x[2*s]*w0+x[2*s+1]*w1); T[s]=red(z[2*s]*w0+z[2*s+1]*w1); }
          else for(size_t s=0;s<(1u<<19);s++){ u32 f=red(x[2*s]*w0+x[2*s+1]*w1),g=red(z[2*s]*w0+z[2*s+1]*w1); R[s]=g?p-g:0; T[s]=red(f+y*g); } } }
      u16*h=u; u=U; U=h; h=v; v=V; V=h; }
    uint64_t f=0,g=0; for(size_t s=0;s<S;s++){ f+=u[s]; g+=v[s]; } printf("%d %u %u\n",y,(u32)(f%p),(u32)(g%p)); fflush(stdout); }
  return 0; }
