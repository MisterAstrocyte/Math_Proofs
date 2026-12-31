/* Wolff clusters for planes (coupling K) joined by K' : L x L x Lz, periodic.  usage: wolff K Kp L Lz sweeps seed
   prints K Kp L Lz  <m2> <m4>/<m2>^2 with errors from 20 blocks */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
static uint64_t s[4];
static inline uint64_t rotl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static inline uint64_t nx(void){uint64_t r=rotl(s[1]*5,7)*9,t=s[1]<<17;s[2]^=s[0];s[3]^=s[1];s[1]^=s[2];s[0]^=s[3];s[2]^=t;s[3]=rotl(s[3],45);return r;}
static inline double u(void){return (nx()>>11)*0x1.0p-53;}
int main(int c,char**v){double K=atof(v[1]),Kp=atof(v[2]);int L=atoi(v[3]),Lz=atoi(v[4]);double sw=atof(v[5]);uint64_t z=atoll(v[6]);
 for(int i=0;i<4;i++){z+=0x9e3779b97f4a7c15ULL;uint64_t y=z;y=(y^(y>>30))*0xbf58476d1ce4e5b9ULL;y=(y^(y>>27))*0x94d049bb133111ebULL;s[i]=y^(y>>31);}
 int N=L*L*Lz;signed char*sp=malloc(N);int*st=malloc(N*sizeof(int));for(int i=0;i<N;i++)sp[i]=1;long M=N;
 uint64_t P=(uint64_t)((1-exp(-2*K))*18446744073709551615.0),Q=(uint64_t)((1-exp(-2*Kp))*18446744073709551615.0);
 double tot=sw*N,done=0;double b2[21]={0},b4[21]={0},bn[21]={0};double therm=0.1*tot;long cl=0;
 while(done<tot+therm){int i0=nx()%N;int S=sp[i0];int n=1,size=1;st[0]=i0;sp[i0]=-S;
  while(n){int i=st[--n];int x=i%L,y=(i/L)%L,zz=i/(L*L);int nb[6]={x+1<L?i+1:i+1-L,x?i-1:i-1+L,y+1<L?i+L:i+L-L*L,y?i-L:i-L+L*L,zz+1<Lz?i+L*L:i+L*L-N,zz?i-L*L:i-L*L+N};
   for(int k=0;k<6;k++)if(sp[nb[k]]==S&&nx()<(k<4?P:Q)){sp[nb[k]]=-S;st[n++]=nb[k];size++;}}
  M-=2L*S*size;done+=size;cl++;
  if(done>therm){int b=(int)((done-therm)/tot*20);if(b>19)b=19;double m=(double)M/N,m2=m*m;b2[b]+=m2;b4[b]+=m2*m2;bn[b]+=1;}
 }
 double A=0,B=0,n=0;for(int b=0;b<20;b++){A+=b2[b];B+=b4[b];n+=bn[b];}A/=n;B/=n;double U=B/A/A,e=0,e2=0;
 for(int b=0;b<20;b++){double n1=n-bn[b],a=(A*n-b2[b])/n1,d=(B*n-b4[b])/n1;double q=d/a/a-U;e+=q*q;e2+=(a-A)*(a-A);}
 printf("%.8f %.8f %d %d %.8f %.8f %.6f %.6f %ld\n",K,Kp,L,Lz,A,sqrt(e2*19/20),U,sqrt(e*19/20),cl);return 0;}
