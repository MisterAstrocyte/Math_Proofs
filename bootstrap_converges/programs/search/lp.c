
#include <quadmath.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdio.h>
typedef __float128 Q;
static int count(int L){int M=0;for(int k=0;2*k<=L;k++)M+=L-2*k+1;return M;}
/* crossing vectors F (odd m) from Taylor coefficients of the blocks; column 0 of out is not special */
void cross(int nc,int L,Q ds,const Q*g,Q*out,int*Nout){
  int M=count(L),K=L/2+1,N=0; for(int k=0;2*k<=L;k++)for(int m=1;m+2*k<=L;m+=2)N++; *Nout=N; if(!out)return;
  Q*V=calloc((L+1)*K,sizeof(Q)); Q c=1; for(int k=0;2*k<=L;k++){ Q e=2*ds-2*k,w=c; for(int m=0;m+2*k<=L;m++){V[k*(L+1)+m]=w; w*=-(e-m)/(m+1);} c*=-(ds-k)/(k+1);} 
  int off[64];{int o=0;for(int k=0;2*k<=L;k++){off[k]=o;o+=L-2*k+1;}}
  #pragma omp parallel for
  for(int i=0;i<nc;i++){ const Q*G=g+(size_t)i*M; Q*o=out+(size_t)i*N; int r=0;
    for(int k=0;2*k<=L;k++)for(int m=1;m+2*k<=L;m+=2){ Q s=0; for(int q=0;q<=k;q++)for(int p=0;p<=m;p++)s+=V[q*(L+1)+p]*G[off[k-q]+m-p]; o[r++]=s; } }
  free(V);
}
static int invert(int N,Q*A,Q*I){ /* A rows; Gauss-Jordan with row pivoting */
  memset(I,0,sizeof(Q)*N*N); for(int i=0;i<N;i++)I[i*N+i]=1;
  for(int c=0;c<N;c++){ int p=c; for(int r=c+1;r<N;r++)if(fabsq(A[r*N+c])>fabsq(A[p*N+c]))p=r; if(A[p*N+c]==0)return 1;
    if(p!=c)for(int j=0;j<N;j++){Q t=A[c*N+j];A[c*N+j]=A[p*N+j];A[p*N+j]=t;t=I[c*N+j];I[c*N+j]=I[p*N+j];I[p*N+j]=t;}
    Q d=1/A[c*N+c]; for(int j=0;j<N;j++){A[c*N+j]*=d;I[c*N+j]*=d;}
    #pragma omp parallel for
    for(int r=0;r<N;r++)if(r!=c){Q f=A[r*N+c]; if(f!=0)for(int j=0;j<N;j++){A[r*N+j]-=f*A[c*N+j];I[r*N+j]-=f*I[c*N+j];}} }
  return 0; }
/* maximise c.x  with  sum_j x_j col_j = b, x>=0. basis: N indices; index >= nc means artificial number index-nc (sign +/-).  returns iterations or -1 */
int simplex(int N,int nc,const Q*col,const Q*cost,const Q*b,int*basis,Q*xB,Q*alpha,int maxit,double tol,int verbose){
  Q*A=malloc(sizeof(Q)*N*N),*Bi=malloc(sizeof(Q)*N*N),*nrm=malloc(sizeof(Q)*nc),*u=malloc(sizeof(Q)*N); int it=0,phase=0;
  double *sgn=malloc(sizeof(double)*N); for(int i=0;i<N;i++)sgn[i]=b[i]>=0?1:-1;
  #pragma omp parallel for
  for(int j=0;j<nc;j++){Q s=0;for(int i=0;i<N;i++)s+=col[(size_t)j*N+i]*col[(size_t)j*N+i];nrm[j]=1/sqrtq(s);} 
  #define REF for(int i=0;i<N;i++)for(int k=0;k<N;k++){int j=basis[k];A[i*N+k]=j<nc?col[(size_t)j*N+i]*nrm[j]:(j-nc==i?sgn[i]:0);} if(invert(N,A,Bi)){it=-2;goto end;} for(int k=0;k<N;k++){Q s=0;for(int i=0;i<N;i++)s+=Bi[k*N+i]*b[i];xB[k]=s;}
  REF;
  for(;;){ int art=0; Q sum=0; for(int k=0;k<N;k++)if(basis[k]>=nc){art++;sum+=fabsq(xB[k]);} int ph1=art&&sum>1e-25Q; 
    /* alpha = cB Binv */
    for(int i=0;i<N;i++){Q s=0;for(int k=0;k<N;k++){Q c=ph1?(basis[k]>=nc?-1:0):(basis[k]>=nc?0:cost[basis[k]]*nrm[basis[k]]); if(c!=0)s+=c*Bi[k*N+i];}alpha[i]=s;}
    Q best=tol; int bj=-1;
    #pragma omp parallel
    { Q lb=tol; int lj=-1;
      #pragma omp for nowait
      for(int j=0;j<nc;j++){Q s=0;const Q*c=col+(size_t)j*N;for(int i=0;i<N;i++)s+=alpha[i]*c[i]; s=((ph1?0:cost[j])-s)*nrm[j]; if(s>lb){lb=s;lj=j;}}
      #pragma omp critical
      if(lj>=0&&lb>best){best=lb;bj=lj;} }
    if(bj<0){ if(ph1)it=-1; break; }
    const Q*c=col+(size_t)bj*N; for(int k=0;k<N;k++){Q s=0;for(int i=0;i<N;i++)s+=Bi[k*N+i]*c[i];u[k]=s*nrm[bj];}
    int r=-1; Q th=0; for(int k=0;k<N;k++){ int isart=basis[k]>=nc; if(!ph1&&isart){ if(fabsq(u[k])>1e-20Q){r=k;th=0;break;} continue; } if(u[k]>1e-24Q){Q t=xB[k]/u[k]; if(r<0||t<th){th=t;r=k;}} }
    if(r<0){it=-3;break;}
    Q d=1/u[r]; for(int k=0;k<N;k++)if(k!=r)xB[k]-=th*u[k]; xB[r]=th; basis[r]=bj;
    for(int i=0;i<N;i++)Bi[r*N+i]*=d;
    #pragma omp parallel for
    for(int k=0;k<N;k++)if(k!=r){Q f=u[k];for(int i=0;i<N;i++)Bi[k*N+i]-=f*Bi[r*N+i];}
    it++; if(it%100==0){ if(verbose){Q o=0;for(int k=0;k<N;k++)if(basis[k]<nc)o+=cost[basis[k]]*nrm[basis[k]]*xB[k];printf("%d %s %.3Le %.12Lf\n",it,ph1?"I":"II",(long double)(ph1?sum:best),(long double)o);fflush(stdout);} REF; for(int k=0;k<N;k++)if(xB[k]<0&&xB[k]>-1e-18Q)xB[k]=0; }
    if(it>=maxit)break; }
  if(it>=0){ REF; for(int i=0;i<N;i++){Q s=0;for(int k=0;k<N;k++)if(basis[k]<nc)s+=cost[basis[k]]*nrm[basis[k]]*Bi[k*N+i];alpha[i]=s;} for(int k=0;k<N;k++)if(basis[k]<nc)xB[k]*=nrm[basis[k]]; }
  end: free(A);free(Bi);free(nrm);free(u);free(sgn);return it; }
/* reduced values alpha.col for every column */
void price(int N,int nc,const Q*col,const Q*alpha,double*o){
  #pragma omp parallel for
  for(int j=0;j<nc;j++){Q s=0;for(int i=0;i<N;i++)s+=alpha[i]*col[(size_t)j*N+i];o[j]=(double)s;} }

void cross2(int nc,int L,double ds,const Q*g,Q*out,int*N){cross(nc,L,(Q)ds,g,out,N);}
int simplex2(int N,int nc,const Q*col,const Q*cost,const Q*b,int*basis,Q*xB,Q*alpha,int maxit,double*tol,int verbose){return simplex(N,nc,col,cost,b,basis,xB,alpha,maxit,*tol,verbose);}
