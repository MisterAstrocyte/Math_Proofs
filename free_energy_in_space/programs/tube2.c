/* as tube.c, but with real couplings: certified ln of the largest eigenvalue of the layer matrix of a tube.
   usage: tube2 eps maxit < file ;  file: N nb ; nb lines "i j J" ; N lines "K3_i h_i"
   weight inside a layer: exp(sum_b J s_i s_j + sum_i h_i s_i); between layers: prod_i exp(K3_i s_i s_i').
   relative rounding error per layer < (2N+8)u + (N+nb+N)*6u */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
int main(int c,char**a){
  double eps=atof(a[1]);int maxit=atoi(a[2]);int N,nb;if(scanf("%d %d",&N,&nb)!=2)return 1;
  int bi[400],bj[400];double J[400],k3[64],h[64];
  for(int k=0;k<nb;k++)if(scanf("%d %d %lf",bi+k,bj+k,J+k)!=3)return 1;
  for(int i=0;i<N;i++)if(scanf("%lf %lf",k3+i,h+i)!=2)return 1;
  size_t M=(size_t)1<<N;double*D=malloc(M*8),*v=malloc(M*8),*w=malloc(M*8);if(!D||!v||!w)return 2;
  /* build D column by column: D(s with columns < i) */
  D[0]=1;
  for(int i=0;i<N;i++){size_t b=(size_t)1<<i;
    double up=exp(h[i]),dn=exp(-h[i]);int o[64];double pp[64],qq[64];int no=0;
    for(int k=0;k<nb;k++){int j=-1;if(bi[k]==i)j=bj[k];else if(bj[k]==i)j=bi[k];if(j<0||j>=i)continue;o[no]=j;pp[no]=exp(J[k]);qq[no]=exp(-J[k]);no++;}
    for(size_t s=0;s<b;s++){double A=D[s]*up,B=D[s]*dn;   /* bit=1: spin + , bit=0: spin - */
      for(int k=0;k<no;k++){if((s>>o[k])&1){A*=pp[k];B*=qq[k];}else{A*=qq[k];B*=pp[k];}}
      D[s]=B;D[s|b]=A;}}
  double lo=0,hi=0;int it;for(size_t s=0;s<M;s++)v[s]=1;
  int Bk=N<12?N:12;size_t bs=(size_t)1<<Bk;double p[64],q[64];for(int i=0;i<N;i++){p[i]=exp(k3[i]);q[i]=exp(-k3[i]);}
  for(it=1;it<=maxit;it++){int check=(it%5==0)||it==maxit;
    for(size_t s=0;s<M;s++)w[s]=v[s]*D[s];
    for(size_t o=0;o<M;o+=bs){double*x=w+o;for(int i=0;i<Bk;i++){size_t b=(size_t)1<<i;double P=p[i],Q=q[i];
        for(size_t y=0;y<bs;y+=2*b)for(size_t z=y;z<y+b;z++){double A=x[z],C=x[z+b];x[z]=P*A+Q*C;x[z+b]=Q*A+P*C;}}}
    for(int i=Bk;i<N;i++){size_t b=(size_t)1<<i;double P=p[i],Q=q[i];
      for(size_t y=0;y<M;y+=2*b){double*x=w+y,*x2=w+y+b;for(size_t z=0;z<b;z++){double A=x[z],C=x2[z];x[z]=P*A+Q*C;x2[z]=Q*A+P*C;}}}
    double mx=0;
    if(check){lo=1e300;hi=0;for(size_t s=0;s<M;s++){double r=w[s]/v[s];if(r<lo)lo=r;if(r>hi)hi=r;if(w[s]>mx)mx=w[s];}}
    else for(size_t s=0;s<M;s++)if(w[s]>mx)mx=w[s];
    if(check&&log(hi)-log(lo)<eps)break;
    double f=1/mx;for(size_t s=0;s<M;s++)v[s]=w[s]*f;}
  double u=ldexp(1,-53),err=((2*N+8)+6.0*(2*N+nb)+16)*u*1.01+1e-15*fabs(log(hi));
  printf("%d %.15f %.15f %d\n",N,log(lo)-err,log(hi)+err,it);return 0;}
