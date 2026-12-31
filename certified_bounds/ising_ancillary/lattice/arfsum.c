/* Arf sum of Pfaffians modulo p=2^31-1.  Input: m (edges with variable sign), r (number of cocycles), B0 (2m x 2m, skew, edges as pairs 2i,2i+1), signs s0[m], cocycles c_k (bits over m edges),
   q[r] (values on the symplectic basis a1,b1,a2,b2,..), parity of the constant part. Output: sum over all 2^r of (-1)^Arf * prod(s) * Pf(B0+J_s), split into ranges for parallel runs. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#define P 2147483647ULL
typedef uint64_t u64;
static inline u64 red(u64 x){ x=(x&P)+(x>>31); return x>=P?x-P:x; }
static u64 pw(u64 a,u64 e){ u64 r=1; while(e){ if(e&1) r=red(r*a); a=red(a*a); e>>=1;} return r; }
static u64 X[400][400];
static u64 pf(int n){ u64 r=1; int neg=0;
  for(int k=0;k<n;k+=2){ int j=k+1; while(j<n&&X[k][j]==0) j++; if(j==n) return 0;
    if(j!=k+1){ for(int l=0;l<n;l++){u64 t=X[k+1][l];X[k+1][l]=X[j][l];X[j][l]=t;} for(int l=0;l<n;l++){u64 t=X[l][k+1];X[l][k+1]=X[l][j];X[l][j]=t;} neg^=1; }
    u64 d=X[k][k+1]; r=red(r*d); u64 iv=pw(d,P-2); u64 *a=X[k],*b=X[k+1];
    for(int i=k+2;i<n;i++){ u64 f=red(X[i][k]*iv), g=red((P-X[i][k+1])%P*iv); if(!f&&!g) continue; u64 *x=X[i];
      for(int l=i+1;l<n;l++){ u64 v=x[l]+red(f*b[l]+0)+red(g*a[l]); while(v>=P) v-=P; x[l]=v; } }
    for(int i=k+2;i<n;i++) for(int l=i+1;l<n;l++) X[l][i]=X[i][l]?P-X[i][l]:0; }
  return neg&&r?P-r:r; }
int main(int argc,char**v){ int m,r; if(scanf("%d %d",&m,&r)!=2) return 1; int n=2*m; static u64 B[400][400]; for(int i=0;i<n;i++) for(int j=0;j<n;j++) if(scanf("%lu",&B[i][j])!=1) return 1;
  static int s0[400],c[64][400],q[64]; for(int i=0;i<m;i++) if(scanf("%d",&s0[i])!=1) return 1; for(int k=0;k<r;k++) for(int i=0;i<m;i++) if(scanf("%d",&c[k][i])!=1) return 1; for(int k=0;k<r;k++) if(scanf("%d",&q[k])!=1) return 1;
  u64 lo=strtoull(v[1],0,10),hi=strtoull(v[2],0,10); u64 tot=0; long odd=0; int s[400];
  for(u64 g=lo;g<hi;g++){ for(int i=0;i<m;i++) s[i]=s0[i]; for(int k=0;k<r;k++) if(g>>k&1) for(int i=0;i<m;i++) s[i]^=c[k][i];
    int arf=0; for(int k=0;k<r;k+=2) arf^=(q[k]^(int)(g>>k&1))&(q[k+1]^(int)(g>>(k+1)&1)); odd+=arf; int sg=arf; for(int i=0;i<n;i++) memcpy(X[i],B[i],n*sizeof(u64));
    for(int i=0;i<m;i++){ int a=2*i,b=2*i+1; u64 w=s[i]?P-1:1; sg^=s[i]; X[a][b]=red(X[a][b]+w); X[b][a]=X[a][b]?P-X[a][b]:0; }
    u64 f=pf(n); tot=red(tot+(sg&&f?P-f:f)); }
  printf("%lu %ld\n",tot,odd); return 0; }
