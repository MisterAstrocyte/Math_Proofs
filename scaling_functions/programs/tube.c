/* Exact numbers for the endless tube with the cross-section L x L (periodic), Ising model in space, in a field h on every atom.
   Lanczos for the highest levels of the transfer matrix  T(s,s') = exp( K/2 H(s) + h/2 S(s) + K sum s s' + h/2 S(s') + K/2 H(s') ).
   use: tube L K nlan h1 h2 ...   prints for every h: ln of the highest levels (from a start vector with a random part), and for h = 0 also b = (psi0, m psi1).
   gcc -O3 -march=native -o tube tube.c -lm */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
static int L,A; static size_t N; static double K; static double *D; static signed char *S;
static void setD(double h){ int nb[64][2]; for(int x=0;x<L;x++)for(int y=0;y<L;y++){ int i=x*L+y; nb[i][0]=((x+1)%L)*L+y; nb[i][1]=x*L+(y+1)%L; }
  for(size_t s=0;s<N;s++){ int e=0; for(int i=0;i<A;i++) for(int k=0;k<2;k++) e+= ((s>>i)^(s>>nb[i][k]))&1 ? -1:1; D[s]=exp(.5*K*e+.5*h*S[s]); } }
static void apply(const double*v,double*w){ double ch=exp(K),sh=exp(-K); for(size_t s=0;s<N;s++) w[s]=v[s]*D[s];
  for(int i=0;i<A;i++){ size_t b=(size_t)1<<i; for(size_t p=0;p<N;p+=2*b) for(size_t q=p;q<p+b;q++){ double x=w[q],y=w[q+b]; w[q]=ch*x+sh*y; w[q+b]=sh*x+ch*y; } }
  for(size_t s=0;s<N;s++) w[s]*=D[s]; }
static double dot(const double*a,const double*b){ double r=0; for(size_t s=0;s<N;s++) r+=a[s]*b[s]; return r; }
/* symmetric tridiagonal QL with vectors (n small) */
static void tql(int n,double*d,double*e,double*z){ for(int i=1;i<n;i++) e[i-1]=e[i]; e[n-1]=0; for(int l=0;l<n;l++){ int it=0,m; do{ for(m=l;m<n-1;m++){ double dd=fabs(d[m])+fabs(d[m+1]); if(fabs(e[m])<=1e-300||fabs(e[m])<1e-17*dd) break; } if(m!=l){ if(it++>200) break; double g=(d[l+1]-d[l])/(2*e[l]),r=hypot(g,1); g=d[m]-d[l]+e[l]/(g+(g>=0?fabs(r):-fabs(r))); double s=1,c=1,p=0; int i; for(i=m-1;i>=0&&i>=l;i--){ double f=s*e[i],b=c*e[i]; e[i+1]=(r=hypot(f,g)); if(r==0){ d[i+1]-=p; e[m]=0; break; } s=f/r; c=g/r; g=d[i+1]-p; r=(d[i]-g)*s+2*c*b; d[i+1]=g+(p=s*r); g=c*r-b; for(int k=0;k<n;k++){ f=z[k*n+i+1]; z[k*n+i+1]=s*z[k*n+i]+c*f; z[k*n+i]=c*z[k*n+i]-s*f; } } if(r==0&&i>=l) continue; d[l]-=p; e[l]=g; e[m]=0; } }while(m!=l); } }
int main(int c,char**v){ L=atoi(v[1]); K=atof(v[2]); int n=atoi(v[3]); A=L*L; N=(size_t)1<<A; D=malloc(N*8); S=malloc(N); for(size_t s=0;s<N;s++) S[s]=(signed char)(A-2*__builtin_popcountll(s));
  double **V=malloc(sizeof(double*)*(n+1)); for(int i=0;i<=n;i++) V[i]=malloc(N*8); double *al=calloc(n+1,8),*be=calloc(n+2,8);
  for(int a=4;a<c;a++){ double h=atof(v[a]); setD(h); unsigned long long r=88172645463325252ULL; for(size_t s=0;s<N;s++){ r^=r<<13; r^=r>>7; r^=r<<17; V[0][s]=D[s]*(1+.7*S[s]/(double)A)*(1+.3*((r>>11)*0x1p-53)); } double nn=1/sqrt(dot(V[0],V[0])); for(size_t s=0;s<N;s++) V[0][s]*=nn;
    int m=n; for(int j=0;j<n;j++){ apply(V[j],V[j+1]); al[j]=dot(V[j],V[j+1]); for(int rep=0;rep<2;rep++) for(int i=0;i<=j;i++){ double q=dot(V[i],V[j+1]); double *x=V[j+1],*y=V[i]; for(size_t s=0;s<N;s++) x[s]-=q*y[s]; } double b=sqrt(dot(V[j+1],V[j+1])); be[j+1]=b; if(b<1e-13*al[0]){ m=j+1; break; } double q=1/b; for(size_t s=0;s<N;s++) V[j+1][s]*=q; }
    double *d=malloc(m*8),*e=malloc(m*8),*z=calloc(m*m,8); for(int i=0;i<m;i++){ d[i]=al[i]; e[i]=i?be[i]:0; z[i*m+i]=1; } tql(m,d,e,z);
    int o[4]; for(int k=0;k<4&&k<m;k++){ int best=-1; for(int i=0;i<m;i++){ int used=0; for(int q=0;q<k;q++) used|=o[q]==i; if(!used&&(best<0||d[i]>d[best])) best=i; } o[k]=best; }
    printf("%d %.8f %.12e %.15f %.15f %.15f %.15f",L,K,h,log(d[o[0]]),log(d[o[1]]),log(d[o[2]]),log(d[o[3]]));
    /* magnetization per atom of the first state, and (psi0, m psi1), (psi1, m psi1) */
    double *p=calloc(N,8),*q=calloc(N,8); for(int i=0;i<m;i++){ double x=z[i*m+o[0]],y=z[i*m+o[1]]; for(size_t s=0;s<N;s++){ p[s]+=x*V[i][s]; q[s]+=y*V[i][s]; } } double m00=0,m01=0,m11=0,mm0=0; for(size_t s=0;s<N;s++){ double u=S[s]/(double)A; m00+=u*p[s]*p[s]; m01+=u*p[s]*q[s]; m11+=u*q[s]*q[s]; mm0+=u*u*p[s]*p[s]; }
    printf(" %.12f %.12f %.12f %.12f\n",m00,fabs(m01),m11,mm0); fflush(stdout); free(d);free(e);free(z);free(p);free(q); }
  return 0; }
