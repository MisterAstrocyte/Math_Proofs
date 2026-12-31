// test from the cold side.  usage: cold_exact probs M T0 Tm gap key(32 hex) stream out L1 < L2 < ...   (cube of side M, free walls, nested inner cubes)
// 512 exact samples, then Tm further sweeps; for every magnet the time average of S_i S_j (S_i = sum of the spins in the inner cube i) and of the bonds inside the smallest cube
#include "exact.h"
int main(int c,char**v){read_probs(v[1]);int M=atoi(v[2]);long T0=atol(v[3]),Tm=atol(v[4]);int gap=atoi(v[5]);uint8_t key[16];hexkey(v[6],key);rng_key(key);g_stream=atol(v[7]);int nl=c-9,LL[16];for(int i=0;i<nl;i++)LL[i]=atoi(v[9+i]);
 int n,*X=make_cube(M,&n);build(n,X,M);uint8_t*sh=malloc(n);for(int i=0;i<n;i++){sh[i]=nl;for(int j=nl-1;j>=0;j--){int a=(M-LL[j])/2,ok=1;for(int d=0;d<3;d++)ok&=X[3*i+d]>=a&&X[3*i+d]<a+LL[j];if(ok)sh[i]=j;}}
 double t0=now();long T=cftp(T0);double t1=now();fprintf(stderr,"exact samples after %ld sweeps, %.1f s\n",T,t1-t0);
 double*Q=calloc(512*(nl*nl+1),8);long m=0;int*cn=malloc(2048);double*S=malloc(8*512*nl);long sz[16]={0};for(int i=0;i<n;i++)if(sh[i]<nl)sz[sh[i]]++;
 long bonds=0;for(int i=0;i<n;i++)if(sh[i]==0)for(int d=0;d<6;d+=2){int j=nbr[6*i+d];if(j<N&&sh[j]==0)bonds++;}
 for(long t=0;t<=Tm;t++){if(t%gap==0){VC a[16],b;for(int j=0;j<nl;j++)vc0(a+j);vc0(&b);for(int i=0;i<n;i++)if(sh[i]<nl){vc_add(a+sh[i],U[i]);if(!sh[i])for(int d=0;d<6;d+=2){int j=nbr[6*i+d];if(j<N&&sh[j]==0)vc_add(&b,XOR(U[i],U[j]));}}
   for(int j=0;j<nl;j++){vc_get(a+j,cn);for(int l=0;l<512;l++)S[l*nl+j]=2.*cn[l]-sz[j]+(j?S[l*nl+j-1]:0);}vc_get(&b,cn);
   for(int l=0;l<512;l++){double*q=Q+l*(nl*nl+1);for(int i=0;i<nl;i++)for(int j=0;j<nl;j++)q[i*nl+j]+=S[l*nl+i]*S[l*nl+j];q[nl*nl]+=1-2.*cn[l]/bonds;}m++;}
  set_time(t);sweep(0);}
 for(long i=0;i<512L*(nl*nl+1);i++)Q[i]/=m;FILE*f=fopen(v[8],"wb");fwrite(Q,8,512L*(nl*nl+1),f);fclose(f);printf("done %ld measurements, %.1f s in all\n",m,now()-t0);return 0;}
