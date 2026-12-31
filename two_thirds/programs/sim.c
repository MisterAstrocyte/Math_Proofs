// clusters at the critical point on the periodic cube L^3: q=2 (Swendsen-Wang) or q=1 (independent bonds)
// usage: sim L q p sweeps seed     q=2: p = 1-exp(-2K).  prints block means of sums over clusters
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
static uint64_t s[4];
static inline uint64_t rotl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static inline uint64_t nx(void){uint64_t r=rotl(s[1]*5,7)*9,t=s[1]<<17;s[2]^=s[0];s[3]^=s[1];s[1]^=s[2];s[0]^=s[3];s[2]^=t;s[3]=rotl(s[3],45);return r;}
static inline double u(void){return (nx()>>11)*0x1.0p-53;}
static int *f; static int find(int x){while(f[x]!=x){f[x]=f[f[x]];x=f[x];}return x;}
int main(int c,char**v){int L=atoi(v[1]),q=atoi(v[2]);double p=atof(v[3]);long n=atol(v[4]);uint64_t z=atol(v[5])*0x9E3779B97F4A7C15ULL+1;
 for(int i=0;i<4;i++){z^=z>>30;z*=0xBF58476D1CE4E5B9ULL;z^=z>>27;z*=0x94D049BB133111EBULL;z^=z>>31;z+=0x9E3779B97F4A7C15ULL;s[i]=z;}
 int N=L*L*L;f=malloc(N*4);int*sz=malloc(N*4);signed char*sp=malloc(N);for(int i=0;i<N;i++)sp[i]=1;
 int B=40;long warm=q==2?n/10:0;double N2=(double)N*N;
 uint64_t thr=(uint64_t)(p*0x1.0p64);
 for(int b=0;b<B;b++){double a[8]={0};long m=n/B;for(long t=-(b==0?warm:0);t<m;t++){
  for(int i=0;i<N;i++)f[i]=i,sz[i]=0;
  for(int z=0,i=0;z<L;z++)for(int y=0;y<L;y++)for(int x=0;x<L;x++,i++){
   int j[3]={x+1<L?i+1:i+1-L, y+1<L?i+L:i+L-L*L, z+1<L?i+L*L:i+L*L-N};
   for(int d=0;d<3;d++) if(q==1||sp[i]==sp[j[d]]) if(nx()<thr){int A=find(i),C=find(j[d]);if(A!=C)f[A]=C;}}
  for(int i=0;i<N;i++)sz[find(i)]++;
  double p2=0,p4=0,mx=0;for(int i=0;i<N;i++)if(sz[i]){double w=sz[i];p2+=w*w;p4+=w*w*w*w;if(w>mx)mx=w;}
  if(q==2){for(int i=0;i<N;i++)if(f[i]==i)sz[i]=-1-(int)(nx()&1);/* marks: sign */ for(int i=0;i<N;i++){int r=find(i);sp[i]=sz[r]==-1?1:-1;}}
  if(t>=0){p2/=N2;p4/=N2*N2;mx/=N;a[0]+=p2;a[1]+=p2*p2;a[2]+=p4;a[3]+=mx;a[4]+=mx*mx;}
 }
 printf("%d %d %.17g %.17g %.17g %.17g %.17g\n",L,q,a[0]/m,a[1]/m,a[2]/m,a[3]/m,a[4]/m);}
}
