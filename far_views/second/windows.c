// Critical Ising magnet on a periodic cube N^3 (Swendsen-Wang), seen through tent windows of size L.
// For each window size: histogram of the energy H_L = sum h(x/L) (E_x - u), E_x = sum of the three bonds at x, and moments with the spin window M_L.
// Ordinary numbers (Monte Carlo).  usage: windows N seconds seed beta out.txt
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>
#include <time.h>
static uint64_t s[4];
static inline uint64_t rotl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static inline uint64_t rnd(void){uint64_t r=rotl(s[1]*5,7)*9,t=s[1]<<17;s[2]^=s[0];s[3]^=s[1];s[1]^=s[2];s[0]^=s[3];s[2]^=t;s[3]=rotl(s[3],45);return r;}
static uint64_t sm; static uint64_t splitmix(void){uint64_t z=(sm+=0x9e3779b97f4a7c15ULL);z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;return z^(z>>31);}
static int N,V; static int8_t *sp; static int *par; 
static inline int find(int x){while(par[x]!=x){par[x]=par[par[x]];x=par[x];}return x;}
static int *nb[3];
static void sweep(uint64_t thr){
  for(int i=0;i<V;i++)par[i]=i;
  for(int d=0;d<3;d++)for(int i=0;i<V;i++){int j=nb[d][i]; if(sp[i]==sp[j] && rnd()<thr){int a=find(i),b=find(j); if(a!=b){if(a<b)par[b]=a;else par[a]=b;}}}
  static int8_t *fl=0; if(!fl)fl=malloc(V);
  uint64_t bits=0;int nbits=0;
  for(int i=0;i<V;i++){ if(par[i]==i){ if(!nbits){bits=rnd();nbits=64;} fl[i]=(bits&1)?1:-1;bits>>=1;nbits--; } }
  for(int i=0;i<V;i++)sp[i]=sp[i]*fl[find(i)];
}
// moving sum of length L along axis with stride st, periodic
static void filt(float*a,int L,int axis){
  static float *tmp=0; if(!tmp)tmp=malloc(sizeof(float)*4096);
  int st=axis==0?1:axis==1?N:N*N;
  for(int u=0;u<N;u++)for(int v=0;v<N;v++){
    int b=axis==0?(u*N+v*N*N):axis==1?(u+v*N*N):(u+v*N);
    for(int i=0;i<N;i++)tmp[i]=a[b+i*st];
    double c=0;for(int i=0;i<L;i++)c+=tmp[i];
    for(int i=0;i<N;i++){a[b+i*st]=(float)c; c+=tmp[(i+L)%N]-tmp[i];}
  }
}
#define NB 2400
int main(int c,char**v){
  N=atoi(v[1]);double secs=atof(v[2]);sm=strtoull(v[3],0,10);double beta=atof(v[4]);FILE*out=fopen(v[5],"w");
  for(int i=0;i<4;i++)s[i]=splitmix();
  V=N*N*N;sp=malloc(V);par=malloc(4*V);for(int d=0;d<3;d++)nb[d]=malloc(4*V);
  for(int z=0;z<N;z++)for(int y=0;y<N;y++)for(int x=0;x<N;x++){int i=x+N*(y+N*z);nb[0][i]=(x+1)%N+N*(y+N*z);nb[1][i]=x+N*((y+1)%N+N*z);nb[2][i]=x+N*(y+N*((z+1)%N));sp[i]=(rnd()&1)?1:-1;}
  double p=1-exp(-2*beta);uint64_t thr=(uint64_t)(p*18446744073709551615.0);
  int Ls[5]={2,4,8,16,0},nL=0;while(Ls[nL]&&2*Ls[nL]<=N/2)nL++;
  double u3=3*0.3302022;                       // only a reference value; the true mean is subtracted later
  int blocks=16;
  static double hist[5][NB];                   // bins of width w[L]
  double wd[5];for(int l=0;l<nL;l++)wd[l]=0.02*sqrt(6.0*pow(Ls[l],3.2));
  float*a=malloc(4*V),*m=malloc(4*V),*e0=malloc(4*V);
  time_t t0=time(0);
  int therm=20*(int)sqrt(N)+200;for(int i=0;i<therm;i++)sweep(thr);
  long meas=0;
  for(int b=0;b<blocks;b++){
    memset(hist,0,sizeof hist);double A[5][8];memset(A,0,sizeof A);double eg=0;long n=0;
    while(difftime(time(0),t0)<secs*(b+1)/blocks){
      sweep(thr);sweep(thr);
      double es=0;for(int i=0;i<V;i++){int q=sp[i]*(sp[nb[0][i]]+sp[nb[1][i]]+sp[nb[2][i]]);e0[i]=(float)(q-u3);es+=q;}
      eg+=es/V;n++;meas++;
      for(int l=0;l<nL;l++){int L=Ls[l];
        for(int i=0;i<V;i++){a[i]=e0[i];m[i]=sp[i];}
        for(int ax=0;ax<3;ax++){filt(a,L,ax);filt(a,L,ax);filt(m,L,ax);filt(m,L,ax);}
        double f=1.0/((double)L*L*L);int st=L/2;if(st<1)st=1;
        for(int z=0;z<N;z+=st)for(int y=0;y<N;y+=st)for(int x=0;x<N;x+=st){int i=x+N*(y+N*z);
          double h=a[i]*f,q=m[i]*f;q*=q;int k=(int)floor(h/wd[l])+NB/2;if(k<0)k=0;if(k>=NB)k=NB-1;hist[l][k]++;
          A[l][0]++;A[l][1]+=h;A[l][2]+=h*h;A[l][3]+=q;A[l][4]+=q*q;A[l][5]+=q*h;A[l][6]+=h*h*h;A[l][7]+=h*h*h*h;}
      }
    }
    fprintf(out,"B %d %ld %.10f\n",b,n,eg/n);
    for(int l=0;l<nL;l++){fprintf(out,"M %d",Ls[l]);for(int k=0;k<8;k++)fprintf(out," %.12e",A[l][k]);fprintf(out,"\nH %d %.10e",Ls[l],wd[l]);for(int k=0;k<NB;k++)if(hist[l][k])fprintf(out," %d:%.0f",k,hist[l][k]);fprintf(out,"\n");}
    fflush(out);
  }
  fprintf(out,"END %ld\n",meas);fclose(out);return 0;}
