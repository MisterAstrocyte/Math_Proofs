/* Number of ways to remove j cells from the cube of side m so that the half-surface k stays 3 m^2.
   Every choice of j cells is tried.   usage: remove m j */
#include <stdio.h>
#include <stdlib.h>
static int m,N,J,nb[1000][6],nn[1000],out[1000]; static char in[1000]; static long long cnt;
/* D = 2*(k - 3m^2) = (faces between removed cells and the rest) - (faces of removed cells on the surface of the cube) */
static void go(int first,int left,int D){
  if(!left){ if(D==0) cnt++; return; }
  for(int c=first;c+left<=N;c++){
    int e=0; for(int i=0;i<nn[c];i++) e+= in[nb[c][i]]? -1: 1;
    in[c]=1; go(c+1,left-1,D+e-out[c]); in[c]=0;
  }
}
int main(int a,char**v){
  m=atoi(v[1]); J=atoi(v[2]); N=m*m*m; int d[3]={1,m,m*m};
  for(int c=0;c<N;c++){ int x[3]={c%m,(c/m)%m,c/(m*m)}; for(int i=0;i<3;i++){ if(x[i]>0) nb[c][nn[c]++]=c-d[i]; else out[c]++; if(x[i]<m-1) nb[c][nn[c]++]=c+d[i]; else out[c]++; } }
  go(0,J,0); printf("%d %d %lld\n",m,J,cnt); return 0; }
