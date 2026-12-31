// Number of minimal animals: connected sets of a+b+c-2 atoms that touch all six sides of the box a x b x c.
// Built by adding one atom outside the bounding box (every minimal animal is a tree and loses one layer when an end is removed).
#include <cstdio>
#include <map>
#include <array>
#include <vector>
#include <algorithm>
using namespace std; typedef unsigned __int128 M;
const int G=7; // grid of side 7 fits in 128 bits? use 5x5x5 -> 125 bits
static inline int id(int x,int y,int z){return x+5*(y+5*z);}
int main(){ map<array<int,3>,vector<M>> S; S[{1,1,1}]={(M)1};
  for(int s=4;s<=15;s++) for(int a=1;a<=5;a++)for(int b=1;b<=5;b++){int c=s-a-b; if(c<1||c>5)continue; vector<M> R;
    array<int,3> d={a,b,c};
    for(int k=0;k<3;k++){ if(d[k]==1)continue; auto e=d; e[k]--; for(M m: S[e]){
        // far side: new atom at coordinate e[k]; near side: shift by one, new atom at 0
        for(int side=0;side<2;side++){ M t=m; int p[3];
          if(side){ t=0; for(p[0]=0;p[0]<e[0];p[0]++)for(p[1]=0;p[1]<e[1];p[1]++)for(p[2]=0;p[2]<e[2];p[2]++) if(m>>id(p[0],p[1],p[2])&1){int q[3]={p[0],p[1],p[2]};q[k]++;t|=(M)1<<id(q[0],q[1],q[2]);} }
          int u=(k+1)%3,v=(k+2)%3; for(int i=0;i<e[u];i++)for(int j=0;j<e[v];j++){int q[3];q[u]=i;q[v]=j;q[k]=side?1:e[k]-1; if(t>>id(q[0],q[1],q[2])&1){q[k]=side?0:e[k]; R.push_back(t|(M)1<<id(q[0],q[1],q[2]));}} } } }
    sort(R.begin(),R.end()); R.erase(unique(R.begin(),R.end()),R.end()); if(a<=b&&b<=c)printf("%d %d %d %zu\n",a,b,c,R.size()); S[d]=R; 
    if(s>4) ; }
  return 0;}
