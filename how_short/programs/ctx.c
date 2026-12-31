
/* cost in bits of an adaptive arithmetic coder that reads a state atom by atom and predicts each atom from n atoms that were read before.
   use: ./ctx L states n file       the cost is the sum of -log2 p; a real arithmetic coder needs at most 2 bits more for the whole file */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
static const int D[16][3]={{0,0,-1},{0,-1,0},{-1,0,0},{0,-1,-1},{0,-1,1},{-1,0,-1},{-1,0,1},{-1,-1,0},{-1,1,0},{-1,-1,-1},{-1,-1,1},{-1,1,-1},{-1,1,1},{0,0,-2},{0,-2,0},{-2,0,0}};
int main(int c,char**v){int L=atoi(v[1]),S=atoi(v[2]),n=atoi(v[3]);long V=(long)L*L*L;uint8_t*x=malloc(V*S);FILE*f=fopen(v[4],"rb");if(fread(x,1,V*S,f)!=(size_t)(V*S))return 1;
 double tot=0;uint32_t(*N)[2]=calloc(1u<<n,8);
 for(int s=0;s<S;s++){uint8_t*y=x+V*s;for(int a=0,i=0;a<L;a++)for(int b=0;b<L;b++)for(int d=0;d<L;d++,i++){unsigned k=0;
   for(int j=0;j<n;j++){int A=a+D[j][0],B=b+D[j][1],E=d+D[j][2];int u=(A<0||B<0||E<0||B>=L||E>=L)?0:y[(A*L+B)*L+E];k|=(unsigned)u<<j;}
   int z=y[i];if(k&1){k=~k&((1u<<n)-1);z^=1;}          /* up and down are treated alike */
   uint32_t*q=N[k];tot-=log2((q[z]+.5)/(q[0]+q[1]+1.0));q[z]++;}}
 printf("%.5f\n",tot/(V*S));}
