/* The magnet on a thread: atoms are the whole numbers, atom n has bonds to n-p, n-q, n-r (0<p<q<r).
   State = the last r spins; the new spin takes the place n mod r of the oldest one.
   A state and its mirror image (all spins turned) have equal weight, so only half of the vector is stored (top bit = +).
   Collatz-Wielandt: for any vector w>0 and the product B of r steps, min (Bw)/w <= lambda(B) <= max (Bw)/w.
   Output: ln lambda per atom, lower and upper limit.   usage: thread p q r K maxrounds tol */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>
static double *w; static float *old;
int main(int c,char**v){
  int p=atoi(v[1]),q=atoi(v[2]),r=atoi(v[3]); double K=atof(v[4]); int maxr=atoi(v[5]); double tol=atof(v[6]);
  int64_t N=(int64_t)1<<(r-1);
  w=malloc(N*sizeof(double)); old=malloc(N*sizeof(float)); if(!w||!old){puts("memory");return 1;}
  #pragma omp parallel for
  for(int64_t i=0;i<N;i++) w[i]=1.0;
  double ek=exp(K), em=exp(-K), lognorm=0; long n=0; double lo=0,hi=0;
  for(int round=1;round<=maxr;round++){
    #pragma omp parallel for
    for(int64_t i=0;i<N;i++) old[i]=(float)w[i];
    for(int j=0;j<r;j++,n++){
      int a=((j-p)%r+r)%r, b=((j-q)%r+r)%r;           /* places of the neighbours n-p, n-q */
      double F[4]; /* index: bit a + 2*bit b, bit 1 = spin down */
      for(int s=0;s<4;s++) F[s]=exp(K*((s&1?-1:1)+(s&2?-1:1)));
      if(j<r-1){
        int64_t J=(int64_t)1<<j; int m=j; if(a<m)m=a; if(b<m)m=b; int64_t run=(int64_t)1<<m; int64_t blocks=N>>m;
        #pragma omp parallel for schedule(static)
        for(int64_t t=0;t<blocks;t++){
          int64_t base=t<<m; if(base&J) continue;
          int sa=(a==r-1)?0:(base>>a)&1, sb=(b==r-1)?0:(base>>b)&1; 
          if(a==m||b==m||run<4){ /* the lowest place is j itself (then a,b are constant on the run) or a/b = m: base has that bit */ }
          double f=F[sa+2*sb], g=1.0/f; double *x=w+base,*y=w+base+J;
          double fe=f*ek,fm=f*em,ge=g*ek,gm=g*em;
          for(int64_t i=0;i<run;i++){ double u=x[i],d=y[i]; x[i]=fe*u+fm*d; y[i]=gm*u+ge*d; }
        }
      } else { /* top place: partner of s is the complement of s */
        int64_t M=N-1;
        #pragma omp parallel for schedule(static)
        for(int64_t s=0;s<N/2;s++){ int64_t z=M^s;
          int sa=(s>>a)&1,sb=(s>>b)&1; double f=F[sa+2*sb], u=w[s],d=w[z];
          /* spins of s with top + ; state (top -, s) = mirror of (top +, z) */
          w[s]=f*(ek*u+em*d);            /* new spin +, rest s */
          w[z]=(1.0/f)*(ek*d+em*u);      /* new spin +, rest z: neighbours are turned */
        }
      }
    }
    double mx=0,mn=1e300,nm=0;
    #pragma omp parallel for reduction(max:mx,nm) reduction(min:mn)
    for(int64_t i=0;i<N;i++){ double t=w[i]/old[i]; if(t>mx)mx=t; if(t<mn)mn=t; if(w[i]>nm)nm=w[i]; }
    lo=log(mn)/r; hi=log(mx)/r;
    double s=1.0/nm;
    #pragma omp parallel for
    for(int64_t i=0;i<N;i++) w[i]*=s;
    if(c>7) {printf("%d %.10f %.10f\n",round,lo,hi);fflush(stdout);}
    if(hi-lo<tol) {maxr=round;}
  }
  printf("%d %d %d %.12g %d %.10f %.10f\n",p,q,r,K,maxr,lo,hi);
  return 0; }
