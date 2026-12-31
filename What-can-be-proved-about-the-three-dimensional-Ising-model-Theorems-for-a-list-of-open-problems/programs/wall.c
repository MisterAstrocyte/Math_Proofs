/* Theorem 11: couplings that a block of m x m x h free pairs of spins adds to layer 1 below it.
   Neighbours beside and above the block are +1, below it are the m x m spins a of the layer. F(a) = sum over the block, W(a) = ln F(a) + ln F(-a) = sum_A J_A a_A.
   compile: gcc -O3 -march=native -DQUAD wall.c -lquadmath -lm -o wall      (33 digits; without -DQUAD 16 digits)
   usage:   ./wall 5 2 0.43932 > wall_bonds.txt      prints the couplings J of the 40 bonds of the 5 x 5 square, and the smallest J_A among all sets A with an even number of spins, |A| >= 2
   needs 0.5 GB of memory and about two minutes */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#ifdef QUAD
#include <quadmath.h>
typedef __float128 R;
#define EXP expq
#define LOG logq
#define RD(s) strtoflt128(s,0)
#else
typedef double R;
#define EXP exp
#define LOG log
#define RD(s) atof(s)
#endif
int main(int c,char**v){ int m=atoi(v[1]),h=atoi(v[2]),n=m*m; R K=RD(v[3]); size_t S=(size_t)1<<n; R*F=malloc(S*sizeof(R)); if(!F) return 1;
  int E=2*m*(m-1)+4*m; R*w=malloc((2*E+2*n+3)*sizeof(R)); /* e^(K j) for whole numbers j */ int off=E+n+1; for(int j=-off;j<=off;j++) w[j+off]=EXP(K*j); R ep=EXP(K),em=EXP(-K);
  #define SP(s,i) (1-2*(int)((s)>>(i)&1))
  #define LAY(s,e) { e=0; for(int y=0;y<m;y++) for(int x=0;x<m;x++){ int i=y*m+x,p=SP(s,i); if(x+1<m) e+=p*SP(s,i+1); if(y+1<m) e+=p*SP(s,i+m); e+=p*((x==0)+(x==m-1)+(y==0)+(y==m-1)); } }
  for(size_t s=0;s<S;s++){ int e; LAY(s,e); int u=n-2*__builtin_popcountll(s); F[s]=w[off+u]; F[s]*=w[off+e]; }
  for(int l=0;l<h;l++){ if(l) for(size_t s=0;s<S;s++){ int e; LAY(s,e); F[s]*=w[off+e]; }
    for(int i=0;i<n;i++) for(size_t b=0;b<S;b+=(size_t)2<<i) for(size_t s=b;s<b+((size_t)1<<i);s++){ R p=F[s],q=F[s+((size_t)1<<i)]; F[s]=ep*p+em*q; F[s+((size_t)1<<i)]=em*p+ep*q; }
    R x=F[0]; for(size_t s=0;s<S;s++) F[s]/=x; }
  for(size_t s=0;s<S/2;s++){ R x=LOG(F[s])+LOG(F[S-1-s]); F[s]=F[S-1-s]=x; }
  for(int i=0;i<n;i++) for(size_t b=0;b<S;b+=(size_t)2<<i) for(size_t s=b;s<b+((size_t)1<<i);s++){ R p=F[s],q=F[s+((size_t)1<<i)]; F[s]=p+q; F[s+((size_t)1<<i)]=p-q; }
  for(size_t s=0;s<S;s++) F[s]/=S;
  R lo=1; size_t at=0; for(size_t A=1;A<S;A++){ int k=__builtin_popcountll(A); if(k%2) continue; if(F[A]<lo){ lo=F[A]; at=A; } }
  for(int y=0;y<m;y++) for(int x=0;x<m;x++){ int i=y*m+x; if(x+1<m) printf("x %d %d %.17g\n",y,x,(double)F[(size_t)1<<i|(size_t)1<<(i+1)]); if(y+1<m) printf("y %d %d %.17g\n",y,x,(double)F[(size_t)1<<i|(size_t)1<<(i+m)]); }
  R big=0; for(size_t A=1;A<S;A++) if(__builtin_popcountll(A)%2){ R x=F[A]<0?-F[A]:F[A]; if(x>big) big=x; }
  printf("smallest %.6g at a set of %d spins ; largest odd %.3g\n",(double)lo,__builtin_popcountll(at),(double)big); return 0; }
