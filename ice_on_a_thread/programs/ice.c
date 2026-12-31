/* Ice on a thread.  An ice crystal is wound on a line of cells 0, 1, 2, ...  Every cell holds the same atoms (oxygens); a bond of the kind i
   leads from the atom s_i in the cell n to the atom t_i in the cell n+g_i, g_i >= 0.  Every atom has four bonds.
   A state says for every bond whether it is chosen; the ice rule says: two chosen bonds at every atom (see the paper).
   The program adds one cell after the other.  It has to remember the bonds that still wait for their second atom: g_i bits for the kind i.
   T is the matrix that adds one cell, mu its spectral radius.  For every vector w > 0:  mu <= max (T w)/w.

   usage:  ice kind p q r steps tol       kind c: cubic ice, two atoms in a cell;  kind h: ordinary (hexagonal) ice, four atoms in a cell;
                                          kind s: square ice, one atom in a cell, steps p and q, r = 0; here a bit is an arrow, and the rule
                                                  is that as many arrows come in as go out
   If "chosen" and "not chosen" are exchanged everywhere, the ice rule still holds. So w can be taken with w(k) = w(all bits of k exchanged), and only the
   states whose highest bit is 0 are kept in memory: two lists of 2^(bits-1) single precision numbers (8 GB for 31 bits).
   1. A damped iteration gives w.  2. Every entry is a single precision number between 1e-19 and 1, so w*2^90 is a whole number.  The inequality
   den*(T w) <= num*w  is tested for every entry in whole numbers of 128 bits, without any rounding.
   output: bits, steps, num, den (= 10^9), W = (num/den)^(1/atoms) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
static int natom,nb,S0[8],T0[8],G0[8],col[8];            /* atoms, bonds, their ends and steps, colour of the atoms (black 1, white -1) */
static void bond(int s,int t,int g){ S0[nb]=s; T0[nb]=t; G0[nb++]=g; }
int main(int c,char**v){ if(c<7) return 1; char M=v[1][0]; int p=atoi(v[2]),q=atoi(v[3]),r=atoi(v[4]),N=atoi(v[5]); double tol=atof(v[6]);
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
  u64 H=S/2,ALL=S-1;
#define AT(k) ({ u64 q_=(k); if(q_>=H) q_=ALL^q_; w[q_]; })
#define SUM(k,x,VAL) { int a=NEW(k); u64 o=(k>>1)&~TOP; for(int j=0;j<nl[a];j++) x+=wt[a][j]*VAL(AT(o|ad[a][j])); }
  int mid2=__builtin_popcountll(PL)-__builtin_popcountll(MI);
#define BL(k) ({ int b_=2*(SEC(k)-64)-mid2; b_<0?-b_:b_; })                     /* k and its exchange lie in blocks with the same scale */
  float *w=malloc(H*4),*z=malloc(H*4); if(!w||!z){ puts("memory"); return 1; }
  #pragma omp parallel for
  for(u64 k=0;k<H;k++) w[k]=1;
  double hi=0,prev=0,L=2,top[129]; int n;
#define TOPS for(int i=0;i<129;i++) top[i]=0; \
  _Pragma("omp parallel") { double tp[129]; memset(tp,0,sizeof tp); \
    _Pragma("omp for") for(u64 k=0;k<H;k++){ int s=BL(k); if(w[k]>tp[s]) tp[s]=w[k]; } \
    _Pragma("omp critical") for(int i=0;i<129;i++) if(tp[i]>top[i]) top[i]=tp[i]; }
  for(n=1;n<=N;n++){ double mx=0,t=0;
    #pragma omp parallel for reduction(max:mx,t) schedule(static)
    for(u64 k=0;k<H;k++){ double x=0; SUM(k,x,(double)) double y=w[k]; if(y>1e-25){ double g=x/y; if(g>mx) mx=g; } x+=L*y; z[k]=x; if(x>t) t=x; }
    hi=mx; if(n>5) L=mx/2; float y=1/t;
    #pragma omp parallel for
    for(u64 k=0;k<H;k++) z[k]=z[k]*y+1e-30f;                                      /* never zero */
    float*e=w; w=z; z=e;
    if(n%10==0){ TOPS                                                            /* each value of the conserved number gets its own scale */
      #pragma omp parallel for
      for(u64 k=0;k<H;k++) w[k]/=top[BL(k)]; }
    if(n%20==0){ fprintf(stderr,"%d %.9f\n",n,pow(hi,1./natom)); if(fabs(prev-hi)<tol) break; prev=hi; } }
  free(z); TOPS
  #pragma omp parallel for
  for(u64 k=0;k<H;k++){ w[k]/=top[BL(k)]; if(w[k]<1e-19f) w[k]=1e-19f; }
  double mx=0;
  #pragma omp parallel for reduction(max:mx)
  for(u64 k=0;k<H;k++){ double x=0; SUM(k,x,(double)) double g=x/w[k]; if(g>mx) mx=g; }
  u64 den=1000000000ULL,num=(u64)ceil(mx*1e9)+1; long bad=0;
#define WHOLE(f) ((u128)ldexp((double)(f),90))                                     /* exact: f has 24 binary digits and f >= 1e-19 > 2^-64 */
  #pragma omp parallel for reduction(+:bad)
  for(u64 k=0;k<H;k++){ u128 x=0; SUM(k,x,WHOLE) if(!(w[k]>=9e-20f&&w[k]<=1.0f)||x*den>WHOLE(w[k])*num) bad++; }
  printf("%d %d %llu %llu %.9f %s\n",B,n,(unsigned long long)num,(unsigned long long)den,pow((double)num/den,1.0/natom),bad?"FAILED":"proved"); return bad!=0; }
