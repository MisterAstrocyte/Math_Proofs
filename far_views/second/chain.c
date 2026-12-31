// Lemma 28: from the bond (y,j) one reaches every bond (x,j') with |x|<=m by reflections that keep the bond A={0,e_i} fixed on one side of the plane,
// when |y|_max >= 3m+12.  Breadth first search over all allowed reflections.  usage: chain m starts seed
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n,W; static int id(int x,int y,int z,int d){return d+3*((x+n+2)+W*((y+n+2)+W*(z+n+2)));}
int main(int c,char**v){int m=atoi(v[1]),S=atoi(v[2]);srand(atoi(v[3]));n=3*m+12;W=2*n+5;int T=3*W*W*W;char*seen=malloc(T);int(*q)[4]=malloc(sizeof(int)*4*T);long bad=0,tests=0;
 for(int s=0;s<S;s++){int i=rand()%3,y[3],ax=rand()%3;for(int k=0;k<3;k++)y[k]=rand()%(2*n+1)-n;y[ax]=(rand()&1)?n:-n;int j=rand()%3;
  memset(seen,0,T);int h=0,t=0;q[t][0]=y[0];q[t][1]=y[1];q[t][2]=y[2];q[t][3]=j;t++;seen[id(y[0],y[1],y[2],j)]=1;
  #define PUSH(P,D) do{int*_p=(P);int _d=(D);int ok=1;for(int k=0;k<3;k++)if(_p[k]<-n-1||_p[k]>n+1)ok=0;if(ok&&!seen[id(_p[0],_p[1],_p[2],_d)]){seen[id(_p[0],_p[1],_p[2],_d)]=1;q[t][0]=_p[0];q[t][1]=_p[1];q[t][2]=_p[2];q[t][3]=_d;t++;}}while(0)
  while(h<t){int p[3]={q[h][0],q[h][1],q[h][2]},d=q[h][3];h++;
   for(int a=0;a<3;a++){int Al=0,Ah=(i==a),bl=p[a],bh=p[a]+(d==a);
     for(int c2=2*Ah;c2<=2*bl;c2++){int r[3]={p[0],p[1],p[2]};r[a]=c2-bh;PUSH(r,d);}
     for(int c2=2*bh;c2<=2*Al;c2++){int r[3]={p[0],p[1],p[2]};r[a]=c2-bh;PUSH(r,d);}}
   for(int a=0;a<3;a++)for(int b=a+1;b<3;b++)for(int sg=-1;sg<=1;sg+=2){ // f = u_a + sg*u_b
     int fa=(i==a)-0+sg*(i==b);int A0=fa<0?fa:0,A1=fa>0?fa:0;int f0=p[a]+sg*p[b],df=(d==a)+sg*(d==b);int B0=df<0?f0+df:f0,B1=df>0?f0+df:f0;
     for(int side=0;side<2;side++){int lo=side?B1:A1,hi=side?A0:B0;for(int k=lo;k<=hi;k++){int r[3]={p[0],p[1],p[2]},nd=d;
       if(sg<0){r[a]=p[b]+k;r[b]=p[a]-k;if(d==a)nd=b;else if(d==b)nd=a;}
       else{r[a]=k-p[b];r[b]=k-p[a];if(d==a){nd=b;r[b]-=1;}else if(d==b){nd=a;r[a]-=1;}}
       PUSH(r,nd);}}}
  }
  for(int x=-m;x<=m;x++)for(int yy=-m;yy<=m;yy++)for(int z=-m;z<=m;z++)for(int d=0;d<3;d++){tests++;if(!seen[id(x,yy,z,d)])bad++;}
 }
 printf("m=%d n=%d starts=%d targets tested=%ld not reached=%ld\n",m,n,S,tests,bad);}
