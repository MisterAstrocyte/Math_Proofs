/* Histogram of the energy of a periodic cube L x L x L at one coupling, 512 independent copies (same update as film.c).
   use: ./hist L seed thermal sweeps every K outfile      prints number_of_unsatisfied_bonds count */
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
int main(int c,char**v){ int L=atoi(v[1]);uint64_t sd=strtoull(v[2],0,10);long th=atol(v[3]),n=atol(v[4]);int ev=atoi(v[5]);double K=atof(v[6]);int N=L*L*L;int*nb=malloc(24L*N);
 for(int z=0;z<L;z++)for(int y=0;y<L;y++)for(int x=0;x<L;x++){int i=x+L*(y+L*z),*b=nb+6*i;b[0]=(x+1)%L+L*(y+L*z);b[1]=x+L*((y+1)%L+L*z);b[2]=x+L*(y+L*((z+1)%L));b[3]=(x+L-1)%L+L*(y+L*z);b[4]=x+L*((y+L-1)%L+L*z);b[5]=x+L*(y+L*((z+L-1)%L));}
 for(int i=0;i<8;i++){a0[i]=sm(&sd);a1[i]=sm(&sd);a2[i]=sm(&sd);a3[i]=sm(&sd);b0[i]=sm(&sd);b1[i]=sm(&sd);b2[i]=sm(&sd);b3[i]=sm(&sd);}
 double p=exp(-4*K);uint32_t k1=(uint32_t)floor(p*(1u<<PB)+.5),k2=(uint32_t)floor(p*p*(1u<<PB)+.5),k3=(uint32_t)floor(p*p*p*(1u<<PB)+.5);
 V*q=aligned_alloc(64,64L*N);for(int i=0;i<N;i++){STEP(a0,a1,a2,a3,q[i])} long*H=calloc(3*N+1,sizeof(long));
 for(long t=-th;t<n;t++){ for(int i=0;i<N;i++){const int*b=nb+6*i;V s=q[i],d0=s^q[b[0]],d1=s^q[b[1]],d2=s^q[b[2]],d3=s^q[b[3]],d4=s^q[b[4]],d5=s^q[b[5]];
   V x=d0^d1^d2,y=(d0&d1)|(d2&(d0^d1)),X=d3^d4^d5,Y=(d3&d4)|(d5&(d3^d4)),e0=x^X,ca=x&X,f0=y^Y^ca,c0=(y&Y)|(ca&(y^Y));V r1,r2,r3;planes(k1,k2,k3,&r1,&r2,&r3);
   V ge3=c0|(f0&e0),two=f0&~e0&~c0,one=e0&~f0&~c0,zero=~(e0|f0|c0);q[i]=s^(ge3|(two&r1)|(one&r2)|(zero&r3));}
  if(t>=0&&t%ev==0){V pl[24];memset(pl,0,sizeof pl);for(int i=0;i<N;i++){const int*b=nb+6*i;V d0=q[i]^q[b[0]],d1=q[i]^q[b[1]],d2=q[i]^q[b[2]];V lo=d0^d1^d2,hi=(d0&d1)|(d2&(d0^d1));V cr=pl[0]&lo;pl[0]^=lo;V x=pl[1]^hi^cr;V c2=(pl[1]&hi)|(cr&(pl[1]^hi));pl[1]=x;for(int m=2;m<24;m++){V z=pl[m]&c2;pl[m]^=c2;c2=z;if(m%3==0){uint64_t any=0;for(int l=0;l<8;l++)any|=c2[l];if(!any)break;}}}
   for(int l=0;l<8;l++)for(int g=0;g<64;g++){int e=0;for(int m=0;m<24;m++)e|=(int)(pl[m][l]>>g&1)<<m;H[e]++;}}}
 FILE*f=fopen(v[7],"w");fprintf(f,"# L %d K %.10f sweeps %ld every %d copies 512\n",L,-log(k1/(double)(1u<<PB))/4,n,ev);for(int e=0;e<=3*N;e++)if(H[e])fprintf(f,"%d %ld\n",e,H[e]);fclose(f);return 0;}
