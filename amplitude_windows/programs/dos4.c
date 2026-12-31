/* Exact number of states of the periodic 4 x 4 x 4 magnet for every number of unsatisfied bonds.
   Z(x) = sum over states of x^(unsatisfied bonds) is computed modulo the prime 2^61-1 for x = 2 ... 51; check.py interpolates.  Prints x and Z(x) mod p. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u;typedef unsigned __int128 U;
static const u P=(1ULL<<61)-1;
static inline u red(U a){u r=(u)(a&P)+(u)(a>>61);r=(r&P)+(r>>61);return r>=P?r-P:r;}
static inline u mul(u a,u b){return red((U)a*b);}
static inline u add(u a,u b){u r=a+b;return r>=P?r-P:r;}
static int h[65536];static int bit(int s,int r,int c){return s>>(4*(r&3)+(c&3))&1;}
static int map(int s,int g,int dr,int dc){int t=0;for(int r=0;r<4;r++)for(int c=0;c<4;c++){int a=r,b=c;if(g&1)a=3-a;if(g&2)b=3-b;if(g&4){int z=a;a=b;b=z;}t|=bit(s,a+dr,b+dc)<<(4*r+c);}return t;}
int main(void){ for(int s=0;s<65536;s++){int k=0;for(int r=0;r<4;r++)for(int c=0;c<4;c++)k+=(bit(s,r,c)^bit(s,r+1,c))+(bit(s,r,c)^bit(s,r,c+1));h[s]=k;}
 static int rep[65536],cnt[65536];int n=0;int*seen=calloc(65536,4);for(int s=0;s<65536;s++)if(!seen[s]){int m=0;for(int g=0;g<8;g++)for(int a=0;a<4;a++)for(int b=0;b<4;b++){int t=map(s,g,a,b);if(!seen[t]){seen[t]=1;m++;}t^=65535;if(!seen[t]){seen[t]=1;m++;}}rep[n]=s;cnt[n++]=m;}
 fprintf(stderr,"%d classes of layers\n",n);
 static u pw[256],w[65536];
 for(int x=2;x<=51;x++){pw[0]=1;for(int i=1;i<256;i++)pw[i]=mul(pw[i-1],x);u Z=0;
  for(int o=0;o<n;o++){int s=rep[o];for(int t=0;t<65536;t++)w[t]=pw[h[t]+__builtin_popcount(s^t)];
   for(int b=0;b<16;b++){int m=1<<b;for(int t=0;t<65536;t+=2*m)for(int j=t;j<t+m;j++){u a=w[j],c=w[j+m];w[j]=add(a,mul(c,x));w[j+m]=add(c,mul(a,x));}}
   u S=0;for(int t=0;t<65536;t++)S=add(S,mul(mul(w[t],w[t]),pw[h[t]]));Z=add(Z,mul(mul(S,pw[h[s]]),cnt[o]));}
  printf("%d %llu\n",x,(unsigned long long)Z);fflush(stdout);} }
