/* Theorem 11: the 5 x 5 x h block with 33 digits. Writes J_A for one representative A of each class of even sets under the 8 symmetries of the square
   (records of 4 bytes A and 16 bytes J_A).
   compile: gcc -O3 -march=native wall_nodes.c -lquadmath -o wall_nodes
   usage:   i=0; while read K; do i=$((i+1)); ./wall_nodes 2 $K J_$i.bin; done < wall_nodes.txt      (17 points of the interval 0.43932 <= K <= 0.44070, 40 MB each, about 20 minutes)
   then:    ./wall_interval . */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <quadmath.h>
typedef __float128 R;
#define m 5
#define n 25
int main(int c,char**v){ int h=atoi(v[1]); R K=strtoflt128(v[2],0); size_t S=(size_t)1<<n; R*F=malloc(S*sizeof(R)); if(!F) return 1;
  int off=100; R w[201]; for(int j=-off;j<=off;j++) w[j+off]=expq(K*j); R ep=expq(K),em=expq(-K);
  #define SP(s,i) (1-2*(int)((s)>>(i)&1))
  static int8_t rowe[32],rowb[32]; static int8_t rr[32][32];
  int8_t*L=malloc(S); for(size_t s=0;s<S;s++){ int e=0; for(int y=0;y<m;y++) for(int x=0;x<m;x++){ int i=y*m+x,p=SP(s,i); if(x+1<m) e+=p*SP(s,i+1); if(y+1<m) e+=p*SP(s,i+m); e+=p*((x==0)+(x==m-1)+(y==0)+(y==m-1)); } L[s]=e; }
  for(size_t s=0;s<S;s++) F[s]=w[off+n-2*__builtin_popcountll(s)]*w[off+L[s]];
  for(int l=0;l<h;l++){ if(l) for(size_t s=0;s<S;s++) F[s]*=w[off+L[s]];
    for(int i=0;i<n;i++) for(size_t b=0;b<S;b+=(size_t)2<<i) for(size_t s=b;s<b+((size_t)1<<i);s++){ R p=F[s],q=F[s+((size_t)1<<i)]; F[s]=ep*p+em*q; F[s+((size_t)1<<i)]=em*p+ep*q; }
    R x=1/F[0]; for(size_t s=0;s<S;s++) F[s]*=x; }
  for(size_t s=0;s<S/2;s++){ R x=logq(F[s])+logq(F[S-1-s]); F[s]=F[S-1-s]=x; }
  for(int i=0;i<n;i++) for(size_t b=0;b<S;b+=(size_t)2<<i) for(size_t s=b;s<b+((size_t)1<<i);s++){ R p=F[s],q=F[s+((size_t)1<<i)]; F[s]=p+q; F[s+((size_t)1<<i)]=p-q; }
  for(size_t s=0;s<S;s++) F[s]/=S;
  int g[8][n]; for(int y=0;y<m;y++) for(int x=0;x<m;x++) for(int k=0;k<8;k++){ int a=x,b=y; if(k&1) a=m-1-a; if(k&2) b=m-1-b; if(k&4){ int t=a; a=b; b=t; } g[k][y*m+x]=b*m+a; }
  static uint32_t T[8][5][32]; for(int k=0;k<8;k++) for(int r=0;r<5;r++) for(int q=0;q<32;q++){ uint32_t z=0; for(int x=0;x<5;x++) if(q>>x&1) z|=1u<<g[k][r*5+x]; T[k][r][q]=z; }
  FILE*f=fopen(v[3],"wb"); size_t cnt=0; for(uint32_t A=3;A<S;A++){ if(__builtin_popcount(A)&1) continue; int ok=1; for(int k=1;k<8&&ok;k++){ uint32_t z=0; for(int r=0;r<5;r++) z|=T[k][r][A>>(5*r)&31]; if(z<A) ok=0; } if(!ok) continue; fwrite(&A,4,1,f); fwrite(&F[A],16,1,f); cnt++; }
  fclose(f); printf("%s classes %zu\n",v[2],cnt); return 0; }
