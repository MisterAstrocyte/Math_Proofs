// Exact counts g(E,M) for the periodic cube 3x3x3 (2^27 states, Gray code), E = sum over the 81 bonds of s s', M = sum of the spins.
#include <stdio.h>
#include <stdint.h>
int main(){int nb[27][6];int8_t s[27];
 for(int z=0;z<3;z++)for(int y=0;y<3;y++)for(int x=0;x<3;x++){int i=x+3*(y+3*z);nb[i][0]=(x+1)%3+3*(y+3*z);nb[i][1]=(x+2)%3+3*(y+3*z);nb[i][2]=x+3*((y+1)%3+3*z);nb[i][3]=x+3*((y+2)%3+3*z);nb[i][4]=x+3*(y+3*((z+1)%3));nb[i][5]=x+3*(y+3*((z+2)%3));s[i]=1;}
 static uint64_t g[163][55];int E=81,M=27;g[E+81][M+27]++;
 for(uint32_t k=1;k<(1u<<27);k++){int i=__builtin_ctz(k);int h=0;for(int j=0;j<6;j++)h+=s[nb[i][j]];E-=2*s[i]*h;M-=2*s[i];s[i]=-s[i];g[E+81][M+27]++;}
 for(int e=0;e<163;e++)for(int m=0;m<55;m++)if(g[e][m])printf("%d %d %llu\n",e-81,m-27,(unsigned long long)g[e][m]);}
