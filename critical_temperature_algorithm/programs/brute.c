// exact values for small sets by going through all states (Gray code): brute K size (cube side, or -R2)
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
int main(int c,char**v){double K=atof(v[1]);int M=atoi(v[2]),X[64][3],n=0;if(M>0){for(int z=0;z<M;z++)for(int y=0;y<M;y++)for(int x=0;x<M;x++){X[n][0]=x;X[n][1]=y;X[n++][2]=z;}}else{int m=2;for(int z=-m;z<=m;z++)for(int y=-m;y<=m;y++)for(int x=-m;x<=m;x++)if(x*x+y*y+z*z<=-M){X[n][0]=x;X[n][1]=y;X[n++][2]=z;}}
 int nb[64][6],z[64]={0},bonds=0;for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(abs(X[i][0]-X[j][0])+abs(X[i][1]-X[j][1])+abs(X[i][2]-X[j][2])==1){nb[i][z[i]++]=j;bonds++;}bonds/=2;
 static double cnt[200][70];int s[64];for(int i=0;i<n;i++)s[i]=1;int E=bonds,S=n;for(unsigned long g=0;;){cnt[(E+bonds)/1>199?199:E+bonds][abs(S)]++;g++;if(g>>(n-1))break;int i=__builtin_ctzl(g);int h=0;for(int d=0;d<z[i];d++)h+=s[nb[i][d]];E-=2*s[i]*h;s[i]=-s[i];S+=2*s[i];}
 double Z=0,A=0,B=0;for(int e=0;e<200;e++)for(int m=0;m<=n;m++)if(cnt[e][m]){double w=cnt[e][m]*exp(K*(e-bonds));Z+=w;A+=w*m*m/(double)(n*n);B+=w*(e-bonds)/bonds;}
 printf("sites %d bonds %d: <S^2>/N^2 = %.6f, bond correlation %.6f\n",n,bonds,A/Z,B/Z);return 0;}
