// Exact values for a small block a x b x c with free walls, by going through all states site by site (a*b <= 26).
// usage: blocks warm a b c sx sy sz dir K ...     the number phi_B and chi_B of the test from the warm side; the start is the site (sx,sy,sz), and the
//                                                 bond from the start in the direction dir (0..5: +x -x +y -y +z -z) is missing
//        blocks bond a b c x1 y1 z1 x2 y2 z2 K ...   the correlation of two sites
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
static int a,b,c,ab,cs=-1,ce=-1; static long M;
static int id(int x,int y,int z){return x>=0&&x<a&&y>=0&&y<b&&z>=0&&z<c?x+a*(y+b*z):-1;}
static int cut(int i,int j){return cs>=0&&((i==cs&&j==ce)||(i==ce&&j==cs));}
// the bits of a state are the last a*b spins: bit 0 the site before, bit a-1 the neighbour in y, bit a*b-1 the neighbour in z
static void factors(int k,double t,double*f0,double*f1,int*n,int*bit){int x=k%a,y=k/a%b,z=k/ab,q[3]={x?k-1:-1,y?k-a:-1,z?k-ab:-1},p[3]={0,a-1,ab-1};*n=0;for(int d=0;d<3;d++)if(q[d]>=0&&!cut(k,q[d]))bit[(*n)++]=p[d];*f0=1+t;*f1=1-t;}
int main(int n,char**v){int warm=!strcmp(v[1],"warm");a=atoi(v[2]);b=atoi(v[3]);c=atoi(v[4]);ab=a*b;M=1L<<ab;int N=ab*c,arg;int s1=id(atoi(v[5]),atoi(v[6]),atoi(v[7])),s2=-1;
 if(warm){static const int D[6][3]={{1,0,0},{-1,0,0},{0,1,0},{0,-1,0},{0,0,1},{0,0,-1}};int d=atoi(v[8]);cs=s1;ce=id(atoi(v[5])+D[d][0],atoi(v[6])+D[d][1],atoi(v[7])+D[d][2]);arg=9;}else{s2=id(atoi(v[8]),atoi(v[9]),atoi(v[10]));arg=11;}
 int nv=warm?3:2;double*A[3],*B[3];for(int i=0;i<nv;i++){A[i]=malloc(8*M);B[i]=malloc(8*M);}
 for(;arg<n;arg++){double K=atof(v[arg]),t=tanh(K);for(int i=0;i<nv;i++)memset(A[i],0,8*M);A[0][0]=1;if(!warm)A[1][0]=1;
  for(int k=0;k<N;k++){int x=k%a,y=k/a%b,z=k/ab,out=(x==0)+(x==a-1)+(y==0)+(y==b-1)+(z==0)+(z==c-1);if(warm&&k==cs&&ce<0)out--;
   double f0,f1;int m,bit[3];factors(k,t,&f0,&f1,&m,bit);double mx=0;long H=M>>1;
   #pragma omp parallel for reduction(max:mx)
   for(long r=0;r<M;r++){int u=r&1;double s[3]={0,0,0};if(!(warm&&k==cs&&u))for(int top=0;top<2;top++){long o=(r>>1)|(top?H:0);double w=A[0][o];if(w==0&&nv==3)continue;double q=1;for(int d=0;d<m;d++)q*=(((o>>bit[d])&1)==u)?f0:f1;
      double g=u?-1:1;if(warm){s[0]+=q*w;s[1]+=q*(A[1][o]+out*g*w);s[2]+=q*(A[2][o]+g*w);}else{s[0]+=q*w;s[1]+=q*A[1][o]*((k==s1||k==s2)?g:1);}}
     for(int i=0;i<nv;i++)B[i][r]=s[i];if(s[0]>mx)mx=s[0];}
   for(int i=0;i<nv;i++){double*T=A[i];A[i]=B[i];B[i]=T;for(long r=0;r<M;r++)A[i][r]/=mx;}}
  double S[3]={0,0,0};for(int i=0;i<nv;i++)for(long r=0;r<M;r++)S[i]+=A[i][r];
  if(warm)printf("K %.8f  phi %.8f  chi %.6f\n",K,t*S[1]/S[0],S[2]/S[0]);else printf("K %.8f  correlation %.10f\n",K,S[1]/S[0]);fflush(stdout);}
 return 0;}
