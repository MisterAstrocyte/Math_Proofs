
/* states of the cubic Ising magnet on a periodic cube, Swendsen-Wang; writes the states as bytes 0/1 and the energy
   use: ./sw L K sweeps_warm sweeps_between states seed outfile */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
static uint64_t s[4]; static inline uint64_t rl(uint64_t x,int k){return x<<k|x>>(64-k);}
static inline uint64_t rn(void){uint64_t r=rl(s[1]*5,7)*9,t=s[1]<<17;s[2]^=s[0];s[3]^=s[1];s[1]^=s[2];s[0]^=s[3];s[2]^=t;s[3]=rl(s[3],45);return r;}
static int *p; static int find(int a){while(p[a]!=a){p[a]=p[p[a]];a=p[a];}return a;}
int main(int c,char**v){int L=atoi(v[1]);double K=atof(v[2]);int w=atoi(v[3]),b=atoi(v[4]),n=atoi(v[5]);uint64_t z=strtoull(v[6],0,10);
 for(int i=0;i<4;i++){z+=0x9e3779b97f4a7c15ULL;uint64_t q=z;q=(q^q>>30)*0xbf58476d1ce4e5b9ULL;q=(q^q>>27)*0x94d049bb133111ebULL;s[i]=q^q>>31;}
 int V=L*L*L;uint8_t*x=malloc(V),*f=malloc(V);p=malloc(4*V);for(int i=0;i<V;i++)x[i]=rn()>>63;
 uint64_t thr=(uint64_t)((1-exp(-2*K))*18446744073709551615.0);FILE*o=fopen(v[7],"wb");double E=0;long m=0;
 for(int t=0;t<w+b*n;t++){for(int i=0;i<V;i++)p[i]=i;long e=0;
  for(int i=0,a=0;a<L;a++)for(int j=0;j<L;j++)for(int k=0;k<L;k++,i++){int nb[3]={a<L-1?i+L*L:i-L*L*(L-1),j<L-1?i+L:i-L*(L-1),k<L-1?i+1:i-L+1};
   for(int d=0;d<3;d++){int y=nb[d];if(x[i]==x[y]){e++;if(rn()<thr){int A=find(i),B=find(y);if(A<B)p[B]=A;else p[A]=B;}}}}
  if(t>=w){E+=(2.0*e-3.0*V)/(3.0*V);m++;}
  for(int i=0;i<V;i++)f[i]=rn()>>63;for(int i=0;i<V;i++)x[i]=f[find(i)];
  if(t>=w&&(t-w+1)%b==0)fwrite(x,1,V,o);}
 printf("%.7f\n",E/m);fclose(o);}
