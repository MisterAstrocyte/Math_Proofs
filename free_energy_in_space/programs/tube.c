/* Certified logarithm of the largest eigenvalue of the layer matrix of a tube of the cubic Ising magnet.
   usage: tube K eps maxit < tube.txt
   tube.txt:  N  nb ; nb lines "i j m" (bond between the columns i and j, m times) ; N numbers n_i = plus neighbours of column i.
   Weight of a layer s: D(s) = exp(K sum_b m s_i s_j + K sum_i n_i s_i); between layers: prod_i exp(K s_i s_i').
   All numbers are positive, every step is a sum of two products: the relative rounding error per layer is below (2N+4)*u + (N+1)*4u.
   For a positive matrix M and any positive v:  min (Mv)/v <= lambda <= max (Mv)/v  (Collatz, Wielandt).
   output: N lower upper iterations   (bounds for ln lambda, rounding included) */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <stdint.h>
typedef double real;
int main(int c,char**a){
  double K=atof(a[1]),eps=atof(a[2]);int maxit=atoi(a[3]);int N,nb;
  if(scanf("%d %d",&N,&nb)!=2)return 1;
  int bi[400],bj[400],bm[400],n[64];
  for(int k=0;k<nb;k++)if(scanf("%d %d %d",bi+k,bj+k,bm+k)!=3)return 1;
  for(int i=0;i<N;i++)if(scanf("%d",n+i)!=1)return 1;
  size_t M=(size_t)1<<N;
  int mb=0;for(int k=0;k<nb;k++)mb+=bm[k];for(int i=0;i<N;i++)mb+=n[i];
  /* energies as small integers */
  int8_t*e=malloc(M);real*v=malloc(M*sizeof(real)),*w=malloc(M*sizeof(real));
  if(!e||!v||!w)return 2;
  {int s=0;for(int k=0;k<nb;k++)s+=bm[k];for(int i=0;i<N;i++)s-=n[i];e[0]=s; /* bit 0 = spin -1 */
   /* add columns one after the other: e(s with bit i set) = e(s) - 2*(bonds of i to lower columns) ... done directly */
   for(int i=0;i<N;i++){size_t b=(size_t)1<<i;
     for(size_t s2=0;s2<b;s2++){int d=2*n[i];           /* flip column i from - to +, all columns above i are - */
       for(int k=0;k<nb;k++){int o=-1;if(bi[k]==i)o=bj[k];else if(bj[k]==i)o=bi[k];
         if(o<0)continue;if(o==i)continue;int so=(o<i&&((s2>>o)&1))?1:-1;d+=2*bm[k]*so;}
       e[s2|b]=e[s2]+d;}}}
  double tab[513];for(int m=-256;m<=256;m++)tab[m+256]=exp(K*m);
  double p=exp(K),q=exp(-K),lo=0,hi=0;int it;
  for(size_t s=0;s<M;s++)v[s]=1;
  int B=N<12?N:12;size_t bs=(size_t)1<<B;
  for(it=1;it<=maxit;it++){
    int check=(it%5==0)||it==maxit;
    #define SRC v
    for(size_t s=0;s<M;s++)w[s]=v[s]*tab[e[s]+256];
    for(size_t o=0;o<M;o+=bs){real*x=w+o;
      for(int i=0;i<B;i++){size_t b=(size_t)1<<i;
        for(size_t y=0;y<bs;y+=2*b)for(size_t z=y;z<y+b;z++){real A=x[z],C=x[z+b];x[z]=p*A+q*C;x[z+b]=q*A+p*C;}}}
    for(int i=B;i<N;i++){size_t b=(size_t)1<<i;
      for(size_t y=0;y<M;y+=2*b){real*x=w+y,*x2=w+y+b;for(size_t z=0;z<b;z++){real A=x[z],C=x2[z];x[z]=p*A+q*C;x2[z]=q*A+p*C;}}}
    double mx=0;
    if(check){lo=1e300;hi=0;for(size_t s=0;s<M;s++){double r=w[s]/v[s];if(r<lo)lo=r;if(r>hi)hi=r;if(w[s]>mx)mx=w[s];}}
    else for(size_t s=0;s<M;s++)if(w[s]>mx)mx=w[s];
    if(check&&log(hi)-log(lo)<eps)break;
    double f=1/mx;for(size_t s=0;s<M;s++)v[s]=w[s]*f;
  }
  double u=ldexp(1,-53),err=(2*N+8)*u+(N+2)*4*u+16*u;err=err*1.01+1e-15*fabs(log(hi));
  printf("%d %.15f %.15f %d\n",N,log(lo)-err,log(hi)+err,it);
  return 0;}
