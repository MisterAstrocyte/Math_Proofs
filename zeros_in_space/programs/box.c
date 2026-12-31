/* Exact counts N[k][e]: number of sets of k atoms with e inner bonds inside a free box a x b x c (k <= NMAX).
   Transfer matrix, one atom at a time, 64-bit integers. usage: box a b c nmax ; cross-section a*b */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
#define Q 23
static int A,B,C,N;
int main(int argc,char**argv){
  A=atoi(argv[1]);B=atoi(argv[2]);C=atoi(argv[3]);N=atoi(argv[4]);
  int W=A*B; size_t S=(size_t)1<<W;
  size_t *off=malloc((S+1)*sizeof(size_t)); size_t t=0;
  for(size_t s=0;s<S;s++){int p=__builtin_popcountll(s);off[s]=t; if(p<=N) t+=(size_t)(N-p+1);} off[S]=t;
  u64 *v=calloc(t*Q,8); if(!v){fprintf(stderr,"memory\n");return 1;}
  v[0]=1; /* state 0,k=0,e=0 */
  u64 b0[32][Q],b1[32][Q];
  for(int c=0;c<C;c++)for(int i=0;i<W;i++){
    int x=i%A,y=i/A; size_t bit=(size_t)1<<i;
    for(size_t s0=0;s0<S;s0++){ if(s0&bit)continue; int p=__builtin_popcountll(s0); if(p>N)continue;
      size_t s1=s0|bit; int nb=0; if(x>0&&(s0>>(i-1)&1))nb++; if(y>0&&(s0>>(i-A)&1))nb++;
      u64 *v0=v+off[s0]*Q; int n0=N-p+1, n1=N-p; u64 *v1=(p+1<=N)?v+off[s1]*Q:NULL;
      memcpy(b0,v0,sizeof(u64)*Q*n0); if(n1>0)memcpy(b1,v1,sizeof(u64)*Q*n1);
      /* index: v0[j] has k=p+j ; v1[j] has k=p+1+j */
      for(int j=1;j<n0;j++) for(int e=0;e<Q;e++) v0[j*Q+e]+=b1[j-1][e];
      for(int j=0;j<n1;j++){ u64*w=v1+j*Q; memset(w,0,8*Q);
        for(int e=0;e+nb<Q;e++) w[e+nb]+=b0[j][e];
        if(j>0) for(int e=0;e+nb+1<Q;e++) w[e+nb+1]+=b1[j-1][e]; }
    }}
  static u64 r[32][Q];
  for(size_t s=0;s<S;s++){int p=__builtin_popcountll(s); if(p>N)continue; for(int k=p;k<=N;k++)for(int e=0;e<Q;e++) r[k][e]+=v[(off[s]+k-p)*Q+e];}
  printf("%d %d %d %d\n",A,B,C,N);
  for(int k=0;k<=N;k++){for(int e=0;e<Q;e++)printf("%llu ",r[k][e]);printf("\n");}
  return 0;}
