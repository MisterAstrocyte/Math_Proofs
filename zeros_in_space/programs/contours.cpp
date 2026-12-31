// Exact number C_b of contours per atom with area b <= 24 on the cubic lattice.
// contour = boundary of a finite set S of atoms whose plaquettes hang together through common edges (every edge has 0, 2 or 4 plaquettes).
// S is then connected through common faces or edges (18 neighbours); area b >= 6 V^(2/3), so V <= 8 is enough for b <= 24.
#include <cstdio>
#include <vector>
#include <map>
#include <array>
#include <set>
#include <algorithm>
#include <cstdlib>
using namespace std;
typedef array<int,3> P;
static const int R=9, W=2*R+1; static int NM; static vector<P> nb; static long long cnt[64], tot[16], conn_[16];
static inline int id(const P&p){return (p[0]+R)+W*((p[1]+R)+W*(p[2]+R));}
static vector<char> seen(W*W*W,0), in(W*W*W,0); static vector<P> cur;
static int off[3];
static void check(){ int n=cur.size(); tot[n]++; int area=0;
  static int pl[64]; int m=0;
  for(auto&c:cur){int i=id(c); for(int d=0;d<3;d++){ if(!in[i+off[d]]){ if(m<60)pl[m]=3*i+d; m++;} if(!in[i-off[d]]){ if(m<60)pl[m]=3*(i-off[d])+d; m++;} } }
  area=m; if(area>24) return;
  // plaquette (i,d) lies between cubes i and i+e_d; its edge with axis f=3-d-g is named by the smallest of the 4 cubes around it
  static int ed[64][4]; for(int k=0;k<m;k++){int i=pl[k]/3,d=pl[k]%3,c=0; for(int g=0;g<3;g++) if(g!=d){int f=3-d-g; ed[k][c++]=3*i+f; ed[k][c++]=3*(i-off[g])+f;}}
  bool vis[64]={0}; int st[64],sp=0,num=1; st[sp++]=0;vis[0]=true;
  while(sp){int k=st[--sp]; for(int l=0;l<m;l++) if(!vis[l]){bool t=false; for(int a=0;a<4&&!t;a++)for(int b=0;b<4;b++) if(ed[k][a]==ed[l][b]){t=true;break;} if(t){vis[l]=true;num++;st[sp++]=l;}}}
  if(num==m){cnt[area]++;}
}
static bool later(const P&p){ return p[2]>0||(p[2]==0&&(p[1]>0||(p[1]==0&&p[0]>=0))); }
static void grow(vector<P>&un){ // Redelmeier
  while(!un.empty()){ P c=un.back(); un.pop_back(); cur.push_back(c); in[id(c)]=1; check();
    if((int)cur.size()<NM){ vector<P> un2=un; vector<int> added; for(auto&d:nb){P q={c[0]+d[0],c[1]+d[1],c[2]+d[2]}; if(!later(q))continue; int i=id(q); if(!seen[i]){seen[i]=1;added.push_back(i);un2.push_back(q);} } grow(un2); for(int i:added)seen[i]=0; }
    in[id(c)]=0; cur.pop_back(); }
}
int main(int argc,char**argv){ NM=atoi(argv[1]); off[0]=1;off[1]=W;off[2]=W*W;
  for(int x=-1;x<=1;x++)for(int y=-1;y<=1;y++)for(int z=-1;z<=1;z++){int s=abs(x)+abs(y)+abs(z); if(s==1||s==2)nb.push_back({x,y,z});}
  vector<P> un={{0,0,0}}; seen[id(un[0])]=1; grow(un);
  for(int n=1;n<=NM;n++)printf("size %d animals %lld\n",n,tot[n]); for(int b=6;b<=24;b+=2)printf("area %d contours %lld\n",b,cnt[b]); }
