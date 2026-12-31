/* Exact polynomials Z_{a x b x c}(u,y) = sum over subsets A of the box of u^{k(A)} y^{|A|}
   k(A) = half the number of boundary faces of A in Z^3 = 3|A| - (number of neighbouring pairs in A).
   Site-by-site transfer in place.  usage: boxes a b cmax K N   (terms with k<=K; all of them have n<=N) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll;
int main(int c_,char**v){
  int a=atoi(v[1]),b=atoi(v[2]),cm=atoi(v[3]),K=atoi(v[4]),N=atoi(v[5]);
  int S=a*b; size_t ns=(size_t)1<<S, P=(size_t)(K+1)*(N+1);
  ll*f=calloc(ns*P,sizeof(ll)); if(!f){fprintf(stderr,"memory\n");return 1;}
  ll*g0=malloc(P*8),*g1=malloc(P*8); f[0]=1;
  for(int z=1;z<=cm;z++){
    for(int s=0;s<S;s++){
      int x=s%a,yy=s/a; size_t bit=(size_t)1<<s;
      for(size_t t=0;t<ns;t++) if(!(t&bit)){
        ll*f0=f+t*P,*f1=f+(t|bit)*P;
        int m=0; if(x>0&&(t>>(s-1)&1))m++; if(yy>0&&(t>>(s-a)&1))m++;
        int d0=3-m,d1=2-m;
        memset(g1,0,P*8);
        for(int k=0;k<=K;k++)for(int n=0;n<N;n++){
          if(k+d0<=K) g1[(size_t)(k+d0)*(N+1)+n+1]+=f0[(size_t)k*(N+1)+n];
          if(k+d1<=K) g1[(size_t)(k+d1)*(N+1)+n+1]+=f1[(size_t)k*(N+1)+n];
        }
        if(N>0) for(int k=0;k<=K;k++){ /* overflow in n must be empty */
          if((k+d0<=K&&f0[(size_t)k*(N+1)+N])||(k+d1<=K&&f1[(size_t)k*(N+1)+N])){fprintf(stderr,"N too small\n");return 2;} }
        for(size_t i=0;i<P;i++) g0[i]=f0[i]+f1[i];
        memcpy(f0,g0,P*8); memcpy(f1,g1,P*8);
      }
    }
    memset(g0,0,P*8);
    for(size_t t=0;t<ns;t++) for(size_t i=0;i<P;i++) g0[i]+=f[t*P+i];
    printf("box %d %d %d\n",a,b,z);
    for(int k=0;k<=K;k++)for(int n=0;n<=N;n++) if(g0[(size_t)k*(N+1)+n]) printf("%d %d %lld\n",k,n,g0[(size_t)k*(N+1)+n]);
    printf("end\n"); fflush(stdout);
  }
  return 0;}
