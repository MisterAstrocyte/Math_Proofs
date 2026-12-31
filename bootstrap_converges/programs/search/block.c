
#include <quadmath.h>
#include <stdlib.h>
#include <math.h>
typedef __float128 Q;
static const int TB[][7]={{2,0,3,0,0,-1,4},
{2,0,2,0,0,-1,4},
{2,0,1,1,0,-3,4},
{2,0,1,0,0,1,4},
{2,0,0,1,0,-1,4},
{2,0,0,0,0,1,4},
{0,2,3,1,0,-1,1},
{0,2,2,1,0,-1,1},
{0,2,1,2,0,-3,1},
{0,2,1,1,0,1,1},
{0,2,0,2,0,-1,1},
{0,2,0,1,0,1,1},
{0,1,3,0,1,-1,1},
{0,1,3,0,0,-1,2},
{0,1,2,0,1,-1,1},
{0,1,2,0,0,-1,2},
{0,1,1,1,1,1,1},
{0,1,1,1,0,-7,2},
{0,1,1,0,1,1,1},
{0,1,1,0,0,1,2},
{0,1,0,1,1,-1,1},
{0,1,0,1,0,-5,2},
{0,1,0,0,1,1,1},
{0,1,0,0,0,1,2},
{1,1,2,1,0,-3,1},
{1,1,1,1,0,-2,1},
{1,1,0,2,0,-1,1},
{1,1,0,1,0,1,1},
{1,0,2,0,1,-1,2},
{1,0,2,0,0,-1,2},
{1,0,1,0,1,-1,1},
{1,0,1,0,0,-1,1},
{1,0,0,1,1,1,2},
{1,0,0,1,0,-1,2},
{1,0,0,0,1,-1,2},
{1,0,0,0,0,-1,2}};
static const int NT=sizeof(TB)/sizeof(TB[0]);
/* Taylor coefficients g[m][k] of the block G(a,b) around a=1,b=0, m+2k<=L ; normal: G = (z zb)^{D/2} P_l(cos) (P_l(1)=1) at small z.  out is divided by sc = (4 r*)^D * extra */
void block(double nu_,Q D,int l,int L,int nmax,Q*out){
  Q nu=nu_; int J=l+nmax+2; Q*A=calloc(J+1,sizeof(Q)),*B=calloc(J+1,sizeof(Q));
  Q*g=calloc((L+3)*(L/2+2),sizeof(Q));
  #define G(m,k) g[(k)*(L+3)+(m)]
  Q C0=D*(D-2*nu-2)+l*(l+2*nu); A[l]=1; Q pw=1; /* 2^{-n}; overall 2^{-D} put at the end */
  Q thr=0;
  for(int n=0;n<=nmax;n++){
    if(n){ for(int j=0;j<=l+n;j++)B[j]=0;
      Q E=D+n-1; int lo=l-n<0?((l-n)&1):l-n; if(lo<0)lo=-lo;
      for(int j=lo;j<=l+n;j+=2){ Q s=0;
        if(j>=1&&A[j-1]!=0){int i=j-1; Q f=(i==0&&nu==0)?1:(i+2*nu)/(2*(i+nu)); s+=0.5Q*(E+i)*(E+i)*f*A[i];}
        if(j+1<=l+n-1&&A[j+1]!=0){int i=j+1; Q f=i/(2*(i+nu)); Q e=E-i-2*nu; s+=0.5Q*e*e*f*A[i];}
        Q En=D+n; Q den=0.5Q*(En*(En-2*nu-2)+j*(j+2*nu)-C0); B[j]= den!=0? s/den:0; }
      Q*t=A;A=B;B=t; pw*=0.5Q; }
    Q S=0; int lo=(l-n)&1; if(lo<0)lo=-lo; if(l-n>0)lo=l-n; for(int j=lo;j<=l+n;j+=2)S+=A[j];
    S*=pw; Q E=D+n,c=1; for(int m=0;m<=L;m++){ G(m,0)+=S*c; c*=(E-m)/(m+1);} 
  }
  /* transverse coefficients from the Casimir equation  D G = C0/2 G */
  for(int k=0;2*(k+1)<=L;k++)for(int m=0;m+2*(k+1)<=L;m++){
    Q s=-0.5Q*C0*G(m,k),lead=0;
    for(int t=0;t<NT;t++){const int*r=TB[t]; int mm=m-r[2]+r[0],kk=k-r[3]+r[1]; if(m-r[2]<0||k-r[3]<0||kk<0)continue;
      Q c=(Q)r[5]/r[6]; for(int e=0;e<r[4];e++)c*=nu; for(int e=0;e<r[0];e++)c*=mm-e; for(int e=0;e<r[1];e++)c*=kk-e;
      if(kk==k+1&&mm==m)lead+=c; else if(c!=0) s+=c*G(mm,kk); }
    G(m,k+1)=-s/lead; }
  /* scale */
  Q sc=powq(2.0Q*4*(3-2*sqrtq(2.0Q)),-D); int i=0;
  for(int k=0;2*k<=L;k++)for(int m=0;m+2*k<=L;m++)out[i++]=G(m,k)*sc;
  free(A);free(B);free(g);
}
/* many blocks in parallel */
void blocks(double nu,int N,const Q*D,const int*l,int L,int nmax,Q*out){ int M=0; for(int k=0;2*k<=L;k++)M+=L-2*k+1;
  #pragma omp parallel for schedule(dynamic,1)
  for(int i=0;i<N;i++)block(nu,D[i],l[i],L,nmax,out+(size_t)i*M); }
