/* The conserved number of a thread and its eigenvalues.  The number  s = (chosen waiting bonds that start at a black atom) - (those that start at
   a white one)  never changes when a cell is added, so the matrix falls into blocks.  This program gives the largest eigenvalue of every block near
   the middle.  Its numbers are measured (power iteration in double precision), not proved.  usage: sectors kind p q r steps   (kinds as in ice.c)
   output: bits, then for every block  f  ln(eigenvalue)/atoms,  where f = s - (middle value) is a whole number for an even number of bits, else a half */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
static int natom,nb,S0[8],T0[8],G0[8],col[8];            /* atoms, bonds, their ends and steps, colour of the atoms (black 1, white -1) */
static void bond(int s,int t,int g){ S0[nb]=s; T0[nb]=t; G0[nb++]=g; }
int main(int c,char**v){ if(c<6) return 1; char M=v[1][0]; int p=atoi(v[2]),q=atoi(v[3]),r=atoi(v[4]),N=atoi(v[5]);
  if(M=='c'){ natom=2; col[0]=1; col[1]=-1; bond(0,1,0); bond(1,0,p); bond(0,1,q-p); bond(0,1,r-p); }                /* 0<p<q<r */
  else if(M=='h'){ natom=4; col[0]=1; col[1]=-1; col[2]=-1; col[3]=1;                                              /* 0<p<q, 0<r */
    bond(0,1,0); bond(0,1,p); bond(1,0,q-p); bond(0,2,0); bond(3,2,0); bond(2,3,p); bond(3,2,q-p); bond(3,1,r); }
  else { natom=1; col[0]=0; bond(0,0,p); bond(0,0,q); }
  int D=0,ring[8],len[8],off[8],B=0,in[8],ni=0; for(int i=0;i<nb;i++) if(G0[i]>0){ ring[D]=i; len[D]=G0[i]; off[D]=B; B+=G0[i]; D++; } else in[ni++]=i;
  u64 S=(u64)1<<B,TOP=0,TP[8]; for(int i=0;i<D;i++){ TP[i]=(u64)1<<(off[i]+len[i]-1); TOP|=TP[i]; }
  static int nl[256],wt[256][256]; static u64 ad[256][256];
  for(int a=0;a<(1<<D);a++) for(int b=0;b<(1<<D);b++){ int W=0;                  /* a: new bonds, b: old bonds that arrive now */
      for(int x=0;x<(1<<ni);x++){ int d[8]={0}; for(int i=0;i<D;i++){ if(a>>i&1) d[S0[ring[i]]]++; if((b>>i&1)!=(M=='s')) d[T0[ring[i]]]++; }
        for(int i=0;i<ni;i++) if(x>>i&1){ d[S0[in[i]]]++; d[T0[in[i]]]++; }
        int ok=1; for(int k=0;k<natom;k++) ok&=d[k]==2; W+=ok; }
      if(W){ u64 o=0; for(int i=0;i<D;i++) if(b>>i&1) o|=TP[i]; wt[a][nl[a]]=W; ad[a][nl[a]++]=o; } }
  /* the number (chosen waiting bonds that start at a black atom) - (those that start at a white one) never changes */
  u64 PL=0,MI=0; for(int i=0;i<D;i++){ u64 m=((((u64)1)<<len[i])-1)<<off[i]; if(col[S0[ring[i]]]>=0) PL|=m; else MI|=m; }
#define SEC(k) (__builtin_popcountll((k)&PL)-__builtin_popcountll((k)&MI)+64)
#define NEW(k) ({ int a_=0; for(int i_=0;i_<D;i_++) a_|=(int)((k)>>off[i_]&1)<<i_; a_; })
  double *w=malloc(S*8),*z=malloc(S*8); if(!w||!z){ puts("memory"); return 1; }
  #pragma omp parallel for
  for(u64 k=0;k<S;k++) w[k]=1;
  int np=__builtin_popcountll(PL),nm=__builtin_popcountll(MI); double L=1,ev[129];
  for(int n=1;n<=N;n++){ double A[129],Bb[129]; for(int i=0;i<129;i++) A[i]=Bb[i]=0;
    #pragma omp parallel
    { double x1[129],x2[129]; memset(x1,0,sizeof x1); memset(x2,0,sizeof x2);
      #pragma omp for
      for(u64 k=0;k<S;k++){ int a=NEW(k),s=SEC(k); u64 o=(k>>1)&~TOP; double x=0; for(int j=0;j<nl[a];j++) x+=wt[a][j]*w[o|ad[a][j]];
        x1[s]+=w[k]; x2[s]+=x; z[k]=x+L*w[k]; }
      #pragma omp critical
      for(int i=0;i<129;i++){ A[i]+=x1[i]; Bb[i]+=x2[i]; } }
    for(int i=0;i<129;i++) ev[i]=A[i]>0?Bb[i]/A[i]:0;
    double *e=w; w=z; z=e;
    #pragma omp parallel for
    for(u64 k=0;k<S;k++){ int s=SEC(k); w[k]/=A[s]*(ev[s]+L); } }
  printf("%d",B); for(int s=-nm;s<=np;s++){ double f=s-(np-nm)/2.; if(fabs(f)<=2.6) printf("  %g %.10f",f,log(ev[s+64])/natom); } puts(""); return 0; }
