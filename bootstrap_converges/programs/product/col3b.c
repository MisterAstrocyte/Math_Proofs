/* columns of the product functionals in space: block in space = sum over n, j of A_nj(D,l) x block in the plane (D+2n, j)  (Hogervorst 2016)
   gcc -O3 -march=native -ffast-math -fno-finite-math-only -shared -fPIC -fopenmp -o col3b.so col3b.c -lm */
#include <math.h>
#include <stdlib.h>
#include <string.h>
#ifndef NF
#define NF 16
#endif
typedef struct { int nf, J, nseg, M; const double *cut; double *c; double q[32], pw; int lev[NF], kind[NF], zero; } Tab;   /* c[seg][m][NF]; lev: level of each functional; kind: order of its pole; zero: also a simple pole at level 0 */
static void mk(Tab *T,int nf,int J,int nseg,int M,const double *cut,const double *c,double s,int off,const int *lev){       /* lev: level for alpha, level + 1000 for beta */
  for(int i=0;i<NF;i++){int v=i<nf?lev[i]:0;T->lev[i]=v%1000;T->kind[i]=v>=1000?1:2;} T->zero=(off==0);
  T->nf=nf;T->J=J;T->nseg=nseg;T->M=M;T->cut=cut;T->pw=2*s+2+2*off; for(int k=0;k<M;k++)T->q[k]=s+off+2*k;
  T->c=aligned_alloc(64,sizeof(double)*NF*J*nseg); memset(T->c,0,sizeof(double)*NF*J*nseg);
  for(int g=0;g<nseg;g++)for(int i=0;i<nf;i++)for(int m=0;m<J;m++)T->c[(g*J+m)*NF+i]=c[(g*nf+i)*J+m]; }
/* Gamma(h+1/2)/(sqrt(pi) Gamma(h+1)) without logarithms of large numbers */
static inline double gr(double h){ double f=1; while(h<24){f*=(h+1)/(h+.5);h+=1;} double x=h+.25,y=1/(x*x);     /* series in 1/(h+1/4)^2 */
  return f*0.56418958354775628695/sqrt(x)*(1+y*(-1./64+y*(21./8192+y*(-671./524288+y*(180323./134217728+y*(-20898423./8589934592.+y*(7426362705./1099511627776.))))))); }
static const double HLP=0.5723649429247001;                  /* log(pi)/2 */
static inline void U(const Tab *T,double h,double *o){
  double x=1/(h+1); int g=0; while(g<T->nseg-1 && x>=T->cut[g+1])g++; double a=T->cut[g],b=T->cut[g+1],t=(2*x-a-b)/(b-a),t2=2*t; const double *c=T->c+(size_t)g*T->J*NF;
  double b1[NF]={0},b2[NF]={0},b0[NF];
  for(int m=T->J-1;m>0;m--){ const double *cm=c+m*NF; for(int i=0;i<NF;i++){b0[i]=t2*b1[i]-b2[i]+cm[i];} memcpy(b2,b1,sizeof b1); memcpy(b1,b0,sizeof b0); }
  double f=gr(h)*exp((1-T->pw)*log(h+1)),R[32]; for(int k=0;k<T->M;k++){double r=(h+T->q[k]+1)/(h-T->q[k]);R[k]=r;}
  for(int i=0;i<NF;i++){double g=R[T->lev[i]]; if(T->kind[i]==2)g*=g; o[i]=(t*b1[i]-b2[i]+c[i])*f*g*((T->zero&&T->lev[i])?R[0]:1.);} }
static inline double lp(double a,double n){return lgamma(a+n)-lgamma(a);}
/* log of 16^n A_nj and its sign */
static double lA(double n,int j,double D,int l,int *sg){
  double p=(l-j)/2.,z=lgamma(p+.5)+lgamma((l+j+1)/2.)-2*HLP-lgamma(p+1)-lgamma((l+j+2)/2.)+(j?0.6931471805599453:0.),t=(D-l-1)/2,u=(D-1-j)/2,r=0; *sg=1;
  if(j!=l){ if(t>1e-13) r=lp(t,n)-lp(u,n); else if(n!=0){*sg=0;return 0;} }
  /* scalars with 1/2 < D < 1: (D-1)_n and ((D-1)/2)_n are both negative for n >= 1, the quotient is positive; lgamma gives the logarithms of the absolute values */
  double e=(n==0)?0:lgamma(D-1+n)-lgamma(D-1);
  return z+lp(.5,n)-lgamma(n+1)+lp((D+j)/2,n)-lp((D+j-1)/2,n)+lp((D-j)/2,n)+e-lp(D-.5,n)+lp((D+l)/2,n)-lp((D+l+1)/2,n)-lp((D-l)/2,n)+r; }
/* 16^n A_nj for n = 0..N-1 by its recursion */
static void wts(int N,int j,double D,int l,double *w){ int sg; double t=(D-l-1)/2,u=(D-1-j)/2; w[0]=exp(lA(0,j,D,l,&sg));
  for(int n=0;n<N-1;n++){ double a=w[n]*(.5+n)/(n+1)*((D-j)/2+n)*((D+l)/2+n)/(((D+l+1)/2+n)*((D-l)/2+n)*(D-.5+n))*((D+j)/2+n)*((D-1+n)/((D+j-1)/2+n)); if(j!=l)a*=(t<=1e-13&&n==0)?0.:(t+n)/(u+n); w[n+1]=a; } }
static void add(const Tab *A,const Tab *B,double w,const double *mh,const double *mb,const double *ph,const double *pb,double *G){
  for(int i=0;i<A->nf;i++){ double x=w*mh[i],y=w*mb[i]; for(int k=0;k<NF;k++)G[i*NF+k]+=x*pb[k]+y*ph[k]; } }
/* one node n (any real number), all j */
static void node(const Tab *A,const Tab *B,double n,double w,double D,int l,double *G){
  double mh[NF],mb[NF],ph[NF],pb[NF]; for(int j=l%2;j<=l;j+=2){ int sg; double e=lA(n,j,D,l,&sg); if(!sg)continue; double h=(D-j)/2+n,b=(D+j)/2+n; U(A,h,mh);U(B,h,ph); if(j){U(A,b,mb);U(B,b,pb);} else {memcpy(mb,mh,sizeof mb);memcpy(pb,ph,sizeof pb);} add(A,B,sg*w*exp(e),mh,mb,ph,pb,G); } }
/* K columns; out: K x nf1 x NF.  gx, gw: Gauss nodes on (-1,1) for the tail of the sum over n */
void col3b(int K,const double *D,const int *L,int nf1,int nf2,int J,int nseg,int M,const double *cut,const double *c1,const double *c2,const int *lev1,const int *lev2,double s,int ng,const double *gx,const double *gw,double *out){
  Tab A,B; mk(&A,nf1,J,nseg,M,cut,c1,s,0,lev1); mk(&B,nf2,J,nseg,M,cut,c2,s,1,lev2);
  #pragma omp parallel for schedule(dynamic,8)
  for(int q=0;q<K;q++){ double d=D[q]; int l=L[q]; double *G=out+(size_t)q*nf1*NF; memset(G,0,sizeof(double)*nf1*NF); int N0=(int)(24+d);
    
    /* integer n: u needed at d/2 + k, k = -l/2 .. N0+l/2 (l even), shared between the j */
    int hl=l/2, nk=N0+2*hl+1; double *um=aligned_alloc(64,sizeof(double)*NF*nk),*up=aligned_alloc(64,sizeof(double)*NF*nk); double o=(l%2)?.5:0.;
    for(int k=0;k<nk;k++){ double h=d/2+o-hl-((l%2)?1:0)+k; if(h>0){U(&A,h,um+k*NF);U(&B,h,up+k*NF);} }
    double *wt=malloc(sizeof(double)*N0);
    for(int j=l%2;j<=l;j+=2){ wts(N0,j,d,l,wt); for(int n=0;n<N0;n++){ double e=wt[n]; if(e==0)continue; int kh=n+hl-j/2,kb=n+hl+j/2+((l%2)?1:0); if(kb>=nk){ double mh[NF],mb[NF],ph[NF],pb[NF],h=(d-j)/2+n,b=(d+j)/2+n;U(&A,h,mh);U(&B,h,ph);U(&A,b,mb);U(&B,b,pb);add(&A,&B,e,mh,mb,ph,pb,G);} else add(&A,&B,e,um+kh*NF,um+kb*NF,up+kh*NF,up+kb*NF,G); } }
    free(um);free(up);free(wt);
    /* the rest n >= N0: integral from N0-1/2 with the midpoint corrections s'/24 - 7 s'''/5760 */
    double y=N0-.5; for(int i=0;i<ng;i++){ double u=(gx[i]+1)/2; node(&A,&B,y/u,gw[i]/2*y/(u*u),d,l,G); }
    double e=.25, a1=1/(12*e*24), a3=-7/(2*e*e*e*5760);  node(&A,&B,y-2*e, a1-a3,d,l,G); node(&A,&B,y-e,-8*a1+2*a3,d,l,G); node(&A,&B,y+e,8*a1-2*a3,d,l,G); node(&A,&B,y+2*e,-a1+a3,d,l,G); }
  free(A.c);free(B.c); }
