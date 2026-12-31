/* All couplings J_A of the 5 x 5 x 2 block on the whole interval 0.43932 <= K <= 0.44070.
   Input: J_1.bin ... J_17.bin, written by wall_nodes at the 17 Chebyshev points K_j = 0.44001 + 0.00069 cos((2j-1) pi/34).
   For every class of sets A the polynomial through the 17 values is sum_k c_k T_k(x), -1 <= x <= 1, and it is not smaller than c_0 - sum_{k>=1} |c_k|.
   compile: gcc -O3 -march=native wall_interval.c -lquadmath -lm -o wall_interval ;  usage: wall_interval folder */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <quadmath.h>
typedef __float128 R;
#define P 17
#define BUF 65536
int main(int c,char**v){ FILE*f[P]; char name[4096]; for(int j=0;j<P;j++){ snprintf(name,sizeof name,"%s/J_%d.bin",v[1],j+1); f[j]=fopen(name,"rb"); if(!f[j]){ fprintf(stderr,"missing %s\n",name); return 1; } }
  R C[P][P]; for(int k=0;k<P;k++) for(int j=0;j<P;j++) C[k][j]=cosq(M_PIq*k*(2*j+1)/(2*P))*(k?2:1)/P;
  static unsigned char b[P][BUF*20]; long cnt=0,neg=0; R low=1,least=1,tail=0,dmax=0; uint32_t at=0; R jlo=1,jhi=0; double big_ratio=0;
  for(;;){ size_t got=0; for(int j=0;j<P;j++){ size_t g=fread(b[j],20,BUF,f[j]); if(j==0) got=g; else if(g!=got){ fprintf(stderr,"files differ in length\n"); return 1; } } if(!got) break;
    for(size_t i=0;i<got;i++){ uint32_t A; __builtin_memcpy(&A,b[0]+20*i,4); R y[P]; for(int j=0;j<P;j++){ uint32_t B; __builtin_memcpy(&B,b[j]+20*i,4); if(B!=A){ fprintf(stderr,"files differ\n"); return 1; } __builtin_memcpy(&y[j],b[j]+20*i+4,16); if(y[j]<least) least=y[j]; }
      R co[P],s=0,d=0; for(int k=0;k<P;k++){ R x=0; for(int j=0;j<P;j++) x+=C[k][j]*y[j]; co[k]=x; if(k){ s+=fabsq(x); d+=fabsq(x)*k*k; } }
      R lo=co[0]-s; if(lo<=0) neg++; if(lo<low){ low=lo; at=A; } R t=fabsq(co[P-1]); if(t>tail) tail=t; double q=(double)(s/co[0]); if(q>big_ratio) big_ratio=q; cnt++;
      if(__builtin_popcount(A)==2){ int p=__builtin_ctz(A),r=31-__builtin_clz(A); if((r==p+1&&p%5!=4)||r==p+5){ if(lo<jlo) jlo=lo; if(co[0]+s>jhi) jhi=co[0]+s; if(d>dmax) dmax=d; printf("bond %2d %2d  J between %.10g and %.10g, |dJ/dK| <= %.4g\n",p,r,(double)lo,(double)(co[0]+s),(double)(d/0.00069Q)); } } } }
  printf("classes %ld, lower bound <= 0 for %ld\nsmallest value at a node %.6g, smallest lower bound %.6g (a set of %d spins, %#x)\nlargest c_16 %.3g, largest variation relative to the mean %.4g\nbonds: between %.8g and %.8g, |dJ/dK| <= %.4g\n",cnt,neg,(double)least,(double)low,__builtin_popcount(at),at,(double)tail,big_ratio,(double)jlo,(double)jhi,(double)(dmax/0.00069Q)); return 0; }
