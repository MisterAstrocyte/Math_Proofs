/* ipmdd.c   max t with A b >= t, |b_i| <= 1, primal-dual interior point method (Mehrotra) with about 30 digits (pairs of doubles).
   A: n x N, row by row, high and low parts.  Nothing in a proof rests on it: every functional it finds is checked with balls afterwards. */
#include <quadmath.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdio.h>
typedef __float128 Q; typedef double D; typedef struct{D h,l;} dd;
static inline dd mk(D x){return (dd){x,0};}
static inline dd add(dd a,dd b){D s=a.h+b.h,v=s-a.h,e=(a.h-(s-v))+(b.h-v),t=a.l+b.l,w=t-a.l,f=(a.l-(t-w))+(b.l-w); e+=t; D h=s+e; e=e-(h-s); e+=f; D g=h+e; return (dd){g,e-(g-h)};}
static inline dd neg(dd a){return (dd){-a.h,-a.l};}
static inline dd sub(dd a,dd b){return add(a,neg(b));}
static inline dd mul(dd a,dd b){D p=a.h*b.h,e=__builtin_fma(a.h,b.h,-p)+(a.h*b.l+a.l*b.h),h=p+e; return (dd){h,e-(h-p)};}
static inline dd dv(dd a,dd b){D q=a.h/b.h; dd r=sub(a,mul(b,mk(q))); D q2=r.h/b.h; r=sub(r,mul(b,mk(q2))); D q3=r.h/b.h; return add(add(mk(q),mk(q2)),mk(q3));}
static inline Q toq(dd a){return (Q)a.h+a.l;}
static inline dd fq(Q x){D h=(D)x; return (dd){h,(D)(x-h)};}
static inline void axpy(int n,D ah,D al,const D*restrict xh,const D*restrict xl,D*restrict yh,D*restrict yl){
  #pragma GCC ivdep
  for(int i=0;i<n;i++){ D p=ah*xh[i],e=__builtin_fma(ah,xh[i],-p)+(ah*xl[i]+al*xh[i]); D s=yh[i]+p,b=s-yh[i],t=(yh[i]-(s-b))+(p-b); t+=yl[i]+e; D h=s+t; yl[i]=t-(h-s); yh[i]=h; } }
int ipmdd(int n,int N,const D*Ah,const D*Al,D tmin,D good,int its,D*bh,D*bl,D*tout,D*ubout,int verbose){
  int P=N+1,M=(P+7)/8*8; D*Gh=aligned_alloc(64,sizeof(D)*(size_t)n*M),*Gl=aligned_alloc(64,sizeof(D)*(size_t)n*M); memset(Gl,0,sizeof(D)*(size_t)n*M); memset(Gh,0,sizeof(D)*(size_t)n*M);
  for(int r=0;r<n;r++){memcpy(Gh+(size_t)r*M,Ah+(size_t)r*N,8*N);memcpy(Gl+(size_t)r*M,Al+(size_t)r*N,8*N);Gh[(size_t)r*M+N]=-1;}
  #define V(name,len) dd*name=malloc(sizeof(dd)*(len))
  V(x,P);V(u,N);V(w,N);V(s,n);V(z,n);V(zu,N);V(zw,N);V(rd,P);V(dx,P);V(ds,n);V(dz,n);V(dzu,N);V(dzw,N);V(rs,n);V(ru,N);V(rw,N);V(d,n);V(tmp,n); D*gh=calloc(M,8),*gl=calloc(M,8);
  D*Kh=aligned_alloc(64,sizeof(D)*P*M),*Kl=aligned_alloc(64,sizeof(D)*P*M); Q*C=malloc(sizeof(Q)*P*P),*y=malloc(sizeof(Q)*P); D best=-INFINITY,ub=INFINITY; int it;
  /* start */ for(int i=0;i<N;i++)x[i]=mk(0); x[N]=mk(-1); for(int i=0;i<N;i++){u[i]=w[i]=mk(1);zu[i]=zw[i]=mk(1.0/n);} for(int r=0;r<n;r++){s[r]=mk(1);z[r]=mk(1.0/n);}
  void GT(dd*v,dd*o){ memset(gh,0,8*M);memset(gl,0,8*M); for(int r=0;r<n;r++)axpy(M,v[r].h,v[r].l,Gh+(size_t)r*M,Gl+(size_t)r*M,gh,gl); for(int i=0;i<P;i++)o[i]=(dd){gh[i],gl[i]}; }
  void GX(dd*v,dd*o){ for(int r=0;r<n;r++){ D*a=Gh+(size_t)r*M,*b=Gl+(size_t)r*M; dd t=mk(0); for(int i=0;i<P;i++)t=add(t,mul((dd){a[i],b[i]},v[i])); o[r]=t; } }
  int fac(void){ memset(Kh,0,sizeof(D)*P*M);memset(Kl,0,sizeof(D)*P*M);
    for(int r=0;r<n;r++){ D*a=Gh+(size_t)r*M,*b=Gl+(size_t)r*M; for(int i=0;i<P;i++){ dd c=mul(d[r],(dd){a[i],b[i]}); axpy((i+8)/8*8,c.h,c.l,a,b,Kh+i*M,Kl+i*M);} }
    for(int i=0;i<N;i++){ dd k=add((dd){Kh[i*M+i],Kl[i*M+i]},add(dv(zu[i],u[i]),dv(zw[i],w[i]))); Kh[i*M+i]=k.h;Kl[i*M+i]=k.l; }
    for(int i=0;i<P;i++)for(int j=0;j<=i;j++){ Q t=(Q)Kh[i*M+j]+Kl[i*M+j]; for(int k=0;k<j;k++)t-=C[i*P+k]*C[j*P+k]; if(i==j){ if(!(t>0))return 1; C[i*P+i]=sqrtq(t);} else C[i*P+j]=t/C[j*P+j]; } return 0; }
  void sol(dd*r,dd*o){ for(int i=0;i<P;i++){Q t=toq(r[i]);for(int k=0;k<i;k++)t-=C[i*P+k]*y[k];y[i]=t/C[i*P+i];} for(int i=P-1;i>=0;i--){Q t=y[i];for(int k=i+1;k<P;k++)t-=C[k*P+i]*y[k];y[i]=t/C[i*P+i];} for(int i=0;i<P;i++)o[i]=fq(y[i]); }
  void step(void){ dd r[P],q[P]; for(int k=0;k<n;k++)tmp[k]=dv(rs[k],s[k]); GT(tmp,q); for(int i=0;i<P;i++)r[i]=add(rd[i],q[i]); for(int i=0;i<N;i++)r[i]=add(r[i],sub(dv(rw[i],w[i]),dv(ru[i],u[i]))); sol(r,dx); GX(dx,ds);
    for(int k=0;k<n;k++)dz[k]=dv(sub(rs[k],mul(z[k],ds[k])),s[k]); for(int i=0;i<N;i++){dzu[i]=dv(add(ru[i],mul(zu[i],dx[i])),u[i]);dzw[i]=dv(sub(rw[i],mul(zw[i],dx[i])),w[i]);} }
  D amax(int m,dd*v,dd*dl,D sg){ D a=1; for(int i=0;i<m;i++){D e=sg*dl[i].h; if(e<0){D c=-v[i].h/e; if(c<a)a=c;}} return a; }
  for(it=0;it<its;it++){
    GT(z,rd); rd[N]=add(rd[N],mk(1)); dd sz=mk(0),l1=mk(0); for(int r=0;r<n;r++)sz=add(sz,z[r]); for(int i=0;i<N;i++){l1=add(l1,rd[i].h<0?neg(rd[i]):rd[i]);rd[i]=add(rd[i],sub(zw[i],zu[i]));}
    dd gap=mk(0); for(int r=0;r<n;r++)gap=add(gap,mul(s[r],z[r])); for(int i=0;i<N;i++)gap=add(gap,add(mul(u[i],zu[i]),mul(w[i],zw[i]))); D mu=gap.h/(n+2*N),q=l1.h/sz.h; if(q<ub)ub=q;
    dd xt=x[N]; x[N]=mk(0); GX(x,tmp); x[N]=xt; D ta=INFINITY,mx=1; for(int r=0;r<n;r++)if(tmp[r].h<ta)ta=tmp[r].h; for(int i=0;i<N;i++)if(fabs(x[i].h)>mx)mx=fabs(x[i].h); ta/=mx;
    if(ta>best){best=ta;for(int i=0;i<N;i++){bh[i]=x[i].h;bl[i]=x[i].l;}}
    if(verbose)printf("%d t %.3e ub %.3e gap %.1e\n",it,ta,ub,gap.h),fflush(stdout);
    if(ub<tmin)break; if(best>0&&best>=good*ub)break;
    for(int r=0;r<n;r++)d[r]=dv(z[r],s[r]); if(fac())break;
    for(int r=0;r<n;r++)rs[r]=neg(mul(s[r],z[r])); for(int i=0;i<N;i++){ru[i]=neg(mul(u[i],zu[i]));rw[i]=neg(mul(w[i],zw[i]));} step();
    D ap=fmin(amax(n,s,ds,1),fmin(amax(N,u,dx,-1),amax(N,w,dx,1))),ad=fmin(amax(n,z,dz,1),fmin(amax(N,zu,dzu,1),amax(N,zw,dzw,1))); D g2=0;
    for(int r=0;r<n;r++)g2+=(s[r].h+ap*ds[r].h)*(z[r].h+ad*dz[r].h); for(int i=0;i<N;i++)g2+=(u[i].h-ap*dx[i].h)*(zu[i].h+ad*dzu[i].h)+(w[i].h+ap*dx[i].h)*(zw[i].h+ad*dzw[i].h); D sg=pow(g2/gap.h,3); dd sm=mk(sg*mu);
    for(int r=0;r<n;r++)rs[r]=sub(sub(sm,mul(s[r],z[r])),mul(ds[r],dz[r])); for(int i=0;i<N;i++){ru[i]=add(sub(sm,mul(u[i],zu[i])),mul(dx[i],dzu[i]));rw[i]=sub(sub(sm,mul(w[i],zw[i])),mul(dx[i],dzw[i]));} step();
    ap=.995*fmin(amax(n,s,ds,1),fmin(amax(N,u,dx,-1),amax(N,w,dx,1))); ad=.995*fmin(amax(n,z,dz,1),fmin(amax(N,zu,dzu,1),amax(N,zw,dzw,1))); dd Ap=mk(ap),Ad=mk(ad);
    for(int i=0;i<P;i++)x[i]=add(x[i],mul(Ap,dx[i])); if(it%5==4)GX(x,s); else for(int r=0;r<n;r++)s[r]=add(s[r],mul(Ap,ds[r])); int bad=0; for(int r=0;r<n;r++)if(!(s[r].h>0))bad=1;
    for(int i=0;i<N;i++){u[i]=sub(mk(1),x[i]);w[i]=add(mk(1),x[i]);if(!(u[i].h>0&&w[i].h>0))bad=1;zu[i]=add(zu[i],mul(Ad,dzu[i]));zw[i]=add(zw[i],mul(Ad,dzw[i]));} for(int r=0;r<n;r++)z[r]=add(z[r],mul(Ad,dz[r])); if(bad)break; }
  *tout=best;*ubout=ub; free(Gh);free(Gl);free(x);free(u);free(w);free(s);free(z);free(zu);free(zw);free(rd);free(dx);free(ds);free(dz);free(dzu);free(dzw);free(rs);free(ru);free(rw);free(d);free(tmp);free(gh);free(gl);free(Kh);free(Kl);free(C);free(y); return it; }
