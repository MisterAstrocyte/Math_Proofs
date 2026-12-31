/* Energy of the critical magnet in a film M x L x L (closed in all three directions), with the normal closing and with the closing bonds of direction 1 reversed.
   512 independent copies, one bit each; Metropolis with one 24-bit random number per spin, compared with p, p^2, p^3, p = exp(-4K).
   use: ./film M L seed thermal sweeps every passes outfile K1 K2 ...
   After each pass one line for each K and each closing: M L anti K mean(E)/L^2 error(from 512 copies) var(E)/L^2 number_of_measurements */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef uint64_t V __attribute__((vector_size(64)));
static V a0,a1,a2,a3,b0,b1,b2,b3;
static uint64_t sm(uint64_t*x){uint64_t z=(*x+=0x9e3779b97f4a7c15ULL);z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;return z^(z>>31);}
#define STEP(s0,s1,s2,s3,r) { V rr=s0+s3; V t=s1<<17; s2^=s0; s3^=s1; s1^=s2; s0^=s3; s2^=t; s3=(s3<<45)|(s3>>19); r=rr^(rr>>31)*0x9e3779b97f4a7c15ULL; }
#define PB 24
static inline void planes(uint32_t k1,uint32_t k2,uint32_t k3,V*r1,V*r2,V*r3){ V x={0},y={0},z={0};
 for(int i=0;i<PB;i+=2){ V u,w; STEP(a0,a1,a2,a3,u) STEP(b0,b1,b2,b3,w)
  x=(k1>>i&1)?(x|u):(x&u); y=(k2>>i&1)?(y|u):(y&u); z=(k3>>i&1)?(z|u):(z&u);
  x=(k1>>(i+1)&1)?(x|w):(x&w); y=(k2>>(i+1)&1)?(y|w):(y&w); z=(k3>>(i+1)&1)?(z|w):(z&w); }
 *r1=x;*r2=y;*r3=z; }
static int M,L,N;static int*nb;static V*fp,*fm;
static void sweep(V*q,uint32_t k1,uint32_t k2,uint32_t k3,int an){
 for(int i=0;i<N;i++){const int*b=nb+6*i;V s=q[i],d0=s^q[b[0]],d3=s^q[b[3]];if(an){if(i%M==M-1)d0=~d0;if(i%M==0)d3=~d3;}
  V d1=s^q[b[1]],d2=s^q[b[2]],d4=s^q[b[4]],d5=s^q[b[5]];
  V x=d0^d1^d2,y=(d0&d1)|(d2&(d0^d1)),X=d3^d4^d5,Y=(d3&d4)|(d5&(d3^d4)),e0=x^X,ca=x&X,f0=y^Y^ca,c0=(y&Y)|(ca&(y^Y));
  V r1,r2,r3;planes(k1,k2,k3,&r1,&r2,&r3);
  V ge3=c0|(f0&e0),two=f0&~e0&~c0,one=e0&~f0&~c0,zero=~(e0|f0|c0);
  q[i]=s^(ge3|(two&r1)|(one&r2)|(zero&r3)); } }
static void energy(V*q,int an,double*E){ V pl[24];memset(pl,0,sizeof pl);
 for(int i=0;i<N;i++){const int*b=nb+6*i;V d0=q[i]^q[b[0]],d1=q[i]^q[b[1]],d2=q[i]^q[b[2]];if(an&&i%M==M-1)d0=~d0;V lo=d0^d1^d2,hi=(d0&d1)|(d2&(d0^d1));V cr=pl[0]&lo;pl[0]^=lo;V x=pl[1]^hi^cr;V c2=(pl[1]&hi)|(cr&(pl[1]^hi));pl[1]=x;
  for(int m=2;m<24;m++){V z=pl[m]&c2;pl[m]^=c2;c2=z;if(m%3==0){uint64_t any=0;for(int l=0;l<8;l++)any|=c2[l];if(!any)break;}}}
 for(int l=0;l<8;l++)for(int t=0;t<64;t++){long e=0;for(int m=0;m<24;m++)e|=(long)(pl[m][l]>>t&1)<<m;E[64*l+t]=3.0*N-2.0*e;} }
int main(int c,char**v){ if(c<10)return 1;M=atoi(v[1]);L=atoi(v[2]);uint64_t sd=strtoull(v[3],0,10);long th=atol(v[4]),n=atol(v[5]);int ev=atoi(v[6]),ps=atoi(v[7]);const char*of=v[8];int nk=c-9;N=M*L*L;
 nb=malloc(24L*N);for(int z=0;z<L;z++)for(int y=0;y<L;y++)for(int x=0;x<M;x++){int i=x+M*(y+L*z),*b=nb+6*i;b[0]=(x+1)%M+M*(y+L*z);b[1]=x+M*((y+1)%L+L*z);b[2]=x+M*(y+L*((z+1)%L));b[3]=(x+M-1)%M+M*(y+L*z);b[4]=x+M*((y+L-1)%L+L*z);b[5]=x+M*(y+L*((z+L-1)%L));}
 for(int i=0;i<8;i++){a0[i]=sm(&sd);a1[i]=sm(&sd);a2[i]=sm(&sd);a3[i]=sm(&sd);b0[i]=sm(&sd);b1[i]=sm(&sd);b2[i]=sm(&sd);b3[i]=sm(&sd);}
 V**q=malloc(sizeof(V*)*2*nk);double*S=calloc(2L*nk*512,8),*Q=calloc(2*nk,8);long*cnt=calloc(2*nk,sizeof(long));uint32_t*k=malloc(12*nk);
 for(int a=0;a<nk;a++){double p=exp(-4*atof(v[9+a]));k[3*a]=(uint32_t)floor(p*(1u<<PB)+.5);k[3*a+1]=(uint32_t)floor(p*p*(1u<<PB)+.5);k[3*a+2]=(uint32_t)floor(p*p*p*(1u<<PB)+.5);}
 for(int an=0;an<2;an++)for(int a=0;a<nk;a++){V*w=q[an*nk+a]=aligned_alloc(64,64L*N);if(a==0)for(int i=0;i<N;i++){STEP(a0,a1,a2,a3,w[i])}else memcpy(w,q[an*nk+a-1],64L*N);for(long t=0;t<th;t++)sweep(w,k[3*a],k[3*a+1],k[3*a+2],an);}
 static double E[512];
 for(int g=0;g<ps;g++){ for(int an=0;an<2;an++)for(int a=0;a<nk;a++){int j=an*nk+a;for(long t=1;t<=n;t++){sweep(q[j],k[3*a],k[3*a+1],k[3*a+2],an);if(t%ev==0){energy(q[j],an,E);for(int i=0;i<512;i++){S[512L*j+i]+=E[i];Q[j]+=E[i]*E[i];}cnt[j]++;}}}
  FILE*f=fopen(of,"w");for(int an=0;an<2;an++)for(int a=0;a<nk;a++){int j=an*nk+a;double m=0,s=0;for(int i=0;i<512;i++)m+=S[512L*j+i]/cnt[j];m/=512;for(int i=0;i<512;i++){double z=S[512L*j+i]/cnt[j]-m;s+=z*z;}double A=(double)L*L;fprintf(f,"%d %d %d %.10f %.9f %.9f %.5f %ld\n",M,L,an,-log(k[3*a]/(double)(1u<<PB))/4,m/A,sqrt(s/511/512)/A,(Q[j]/512/cnt[j]-m*m)/A,cnt[j]);}fclose(f);} }
