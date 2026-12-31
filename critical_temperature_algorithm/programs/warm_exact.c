// test from the warm side.  usage: warm_exact probs p64 R2 A2 T0 key(32 hex) stream out wc ws   (ball |x|^2<=R2, free walls; starts |z|^2<=A2)
// p64 = floor(2^64 (1-exp(-2K))).  Weight of a site: ws + wc * (number of its bonds that leave the ball).  For each of 512 exact samples the bonds between equal spins are opened with
// probability 1-exp(-2K); output: Y = mean over the starts of the weight of the cluster of the start, Q = sum of the squares of the weights of all clusters, and the largest weight
#include "exact.h"
static int*p;static inline int fnd(int x){while(p[x]!=x){p[x]=p[p[x]];x=p[x];}return x;}
int main(int c,char**v){read_probs(v[1]);uint64_t P=strtoull(v[2],0,10);int R2=atoi(v[3]),A2=atoi(v[4]);long T0=atol(v[5]);uint8_t key[16];hexkey(v[6],key);rng_key(key);g_stream=atol(v[7]);double wc=atof(v[9]),ws=atof(v[10]);
 int n,side,*X=make_ball(R2,&n,&side);build(n,X,side);int m=side/2;double t0=now();long T=cftp(T0);double t1=now();q_hi=~0ULL-g_stream;q_lo=0;
 float*w=malloc(4L*n);char*in=malloc(n);int na=0;for(int i=0;i<n;i++){w[i]=ws+wc*(6-zz[i]);int a=X[3*i]-m,b=X[3*i+1]-m,e=X[3*i+2]-m;in[i]=a*a+b*b+e*e<=A2;na+=in[i];}
 p=malloc(4L*n);double*W=malloc(8L*n);int*A=malloc(4L*n);uint8_t*sp=malloc(n);double out[1536];
 for(int l=0;l<512;l++){int q=l>>6,s=l&63;for(int i=0;i<n;i++){sp[i]=((uint64_t*)(U+i))[q]>>s&1;p[i]=i;W[i]=0;A[i]=0;}
  for(int i=0;i<n;i++)for(int d=0;d<6;d+=2){int j=nbr[6*i+d];if(j<n&&sp[i]==sp[j]&&r64()<P){int a=fnd(i),b=fnd(j);if(a!=b)p[a]=b;}}
  for(int i=0;i<n;i++){int r=fnd(i);W[r]+=w[i];A[r]+=in[i];}double Y=0,Q=0,mx=0;for(int i=0;i<n;i++)if(W[i]>0){Y+=W[i]*A[i];Q+=W[i]*W[i];if(W[i]>mx)mx=W[i];}out[3*l]=Y/na;out[3*l+1]=Q;out[3*l+2]=mx;}
 FILE*f=fopen(v[8],"wb");fwrite(out,8,1536,f);fclose(f);printf("sites %d starts %d sweeps %ld, %.1f s, clusters %.1f s\n",n,na,T,t1-t0,now()-t1);return 0;}
