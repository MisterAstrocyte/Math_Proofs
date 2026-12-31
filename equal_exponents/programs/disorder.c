/* Swendsen-Wang for the cubic magnet with a different strength on every bond.  disorder L tau sweeps seed a1 a2 mode
   mode 0: half of the bonds (at random, fixed) have K_c + a1 tau, the others K_c + a2 tau.  mode 1: all bonds K_c + (a1+a2)/2 tau.  mode 2: all K_c + a1 tau.  mode 3: all K_c + a2 tau.
   prints L tau mode seed  <|m|> error  <m^2> error */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
static uint64_t s[4];
static inline uint64_t rotl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static inline uint64_t nx(void){uint64_t r=rotl(s[1]*5,7)*9,t=s[1]<<17;s[2]^=s[0];s[3]^=s[1];s[1]^=s[2];s[0]^=s[3];s[2]^=t;s[3]=rotl(s[3],45);return r;}
static uint64_t sm;static uint64_t smix(void){uint64_t z=(sm+=0x9e3779b97f4a7c15ULL);z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;return z^(z>>31);}
static int *p;static int find(int i){while(p[i]!=i){p[i]=p[p[i]];i=p[i];}return i;}
int main(int c,char**v){
  int L=atoi(v[1]);double tau=atof(v[2]);int n=atoi(v[3]);int seed=atoi(v[4]);double a1=atof(v[5]),a2=atof(v[6]);int mode=atoi(v[7]);
  int V=L*L*L;double KC=0.221654626;sm=seed;for(int i=0;i<4;i++)s[i]=smix();
  signed char*x=malloc(V);p=malloc(V*sizeof(int));uint32_t*q=malloc(3*V*sizeof(uint32_t));int*nb=malloc(3*V*sizeof(int));char*f=malloc(V);
  for(int e=0;e<3*V;e++){int one=nx()>>63;double a=mode==0?(one?a1:a2):mode==1?(a1+a2)/2:mode==2?a1:a2;q[e]=(uint32_t)((1-exp(-2*(KC+a*tau)))*4294967296.0);}
  for(int i=0;i<V;i++){int a=i%L,b=i/L%L,d=i/L/L;nb[3*i]=(a+1)%L+L*(b+L*d);nb[3*i+1]=a+L*((b+1)%L+L*d);nb[3*i+2]=a+L*(b+L*((d+1)%L));x[i]=1;}
  int B=50,per=n/B;double sm1=0,ss1=0,sm2=0,ss2=0;
  for(int t=-n/10;t<n;){
    static double b1,b2;static int cnt;
    for(int i=0;i<V;i++)p[i]=i;
    for(int i=0;i<V;i++)for(int k=0;k<3;k++){int j=nb[3*i+k];uint32_t r=nx()>>32;if(x[i]==x[j]&&r<q[3*i+k]){int A=find(i),D=find(j);if(A!=D){if(A<D)p[D]=A;else p[A]=D;}}}
    uint64_t bits=0;int left=0;for(int i=0;i<V;i++)if(p[i]==i){if(!left){bits=nx();left=64;}f[i]=bits&1;bits>>=1;left--;}
    long S=0;for(int i=0;i<V;i++){x[i]=f[find(i)]?1:-1;S+=x[i];}
    if(t>=0){double m=fabs((double)S)/V;b1+=m;b2+=m*m;if(++cnt==per){b1/=per;b2/=per;sm1+=b1;ss1+=b1*b1;sm2+=b2;ss2+=b2*b2;b1=b2=0;cnt=0;}}
    t++;}
  sm1/=B;sm2/=B;printf("%d %g %d %d  %.6f %.6f  %.6f %.6f\n",L,tau,mode,seed,sm1,sqrt((ss1/B-sm1*sm1)/(B-1)),sm2,sqrt((ss2/B-sm2*sm2)/(B-1)));
  return 0;}
