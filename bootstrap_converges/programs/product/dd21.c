
#include <quadmath.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdio.h>
typedef __float128 Q; typedef double D;
static inline void axpy(int n,D ah,D al,const D*restrict xh,const D*restrict xl,D*restrict yh,D*restrict yl){
  #pragma GCC ivdep
  for(int i=0;i<n;i++){ D p=ah*xh[i],e=__builtin_fma(ah,xh[i],-p)+(ah*xl[i]+al*xh[i]); D s=yh[i]+p,b=s-yh[i],t=(yh[i]-(s-b))+(p-b); t+=yl[i]+e; D h=s+t; yl[i]=t-(h-s); yh[i]=h; } }
static inline Q q(D h,D l){return (Q)h+l;}
static inline void sp(Q x,D*h,D*l){*h=(D)x;*l=(D)(x-*h);}
/* maximise c.x, sum x_j col_j = b, x>=0. col: nc x N quads. basis in/out (values>=nc: artificial). warm start allowed. */
int simplexdd2(int N,int nc,const Q*col,const D*cost,const Q*b,int*basis,Q*xB,Q*alpha,int maxit,D*tolp,int verbose,D*red,Q*art,int*state,const int*grp,int ng){ /* state in: 1 = art holds the artificial columns; out: 1 = stopped in phase I */ int keep=*state; *state=0; D tol=*tolp;
  int S=(nc+15)/8*8; D*H=aligned_alloc(64,sizeof(D)*N*S),*L=aligned_alloc(64,sizeof(D)*N*S); D*nr=malloc(sizeof(D)*nc);
  /* ROWSCALE */ D*rs=malloc(sizeof(D)*N); Q*bb=malloc(sizeof(Q)*N); for(int i=0;i<N;i++)rs[i]=1;
  for(int pass=0;pass<4;pass++){ D*m=calloc(N,8); for(int j=0;j<nc;j++){D t=0;for(int i=0;i<N;i++){D v=fabs((D)col[(size_t)j*N+i])*rs[i];if(v>t)t=v;} for(int i=0;i<N;i++)m[i]+=fabs((D)col[(size_t)j*N+i])*rs[i]/t;} for(int i=0;i<N;i++){int e;frexp(m[i]/nc,&e);rs[i]*=ldexp(1.0,-e);} free(m);}
  for(int i=0;i<N;i++)bb[i]=b[i]*rs[i]; b=bb;
  #pragma omp parallel for
  for(int j=0;j<nc;j++){Q s=0;for(int i=0;i<N;i++){Q v=col[(size_t)j*N+i]*rs[i];s+=v*v;} nr[j]=(D)(1/sqrtq(s)); int e;frexp(nr[j],&e);nr[j]=ldexp(1.0,e);} /* power of two: exact */
  #pragma omp parallel for
  for(int i=0;i<N;i++)for(int j=0;j<S;j++){ if(j<nc)sp(col[(size_t)j*N+i]*nr[j]*rs[i],&H[(size_t)i*S+j],&L[(size_t)i*S+j]); else H[(size_t)i*S+j]=L[(size_t)i*S+j]=0; }
  int M=(N+7)/8*8; size_t sz=sizeof(D)*N*M; D*Ah=aligned_alloc(64,sz),*Al=aligned_alloc(64,sz),*Bh=aligned_alloc(64,sz),*Bl=aligned_alloc(64,sz);
  D*ph=aligned_alloc(64,sizeof(D)*S),*pl=aligned_alloc(64,sizeof(D)*S),*ah=calloc(M,8),*al=calloc(M,8); Q*u=malloc(sizeof(Q)*N); int*ia=malloc(sizeof(int)*N);
  int it=0;
  for(int k=0;k<N;k++){ia[k]=basis[k]>=nc; if(ia[k]&&!keep){for(int i=0;i<N;i++)art[k*N+i]=0;art[k*N+k]=b[k]>=0?1:-1;}}
  int refac(void){ memset(Ah,0,sz);memset(Al,0,sz);memset(Bh,0,sz);memset(Bl,0,sz);
    for(int k=0;k<N;k++){for(int i=0;i<N;i++){ if(ia[k])sp(art[k*N+i],&Ah[i*M+k],&Al[i*M+k]); else {Ah[i*M+k]=H[(size_t)i*S+basis[k]];Al[i*M+k]=L[(size_t)i*S+basis[k]];}} Bh[k*M+k]=1;}
    for(int c=0;c<N;c++){int p=c;for(int r=c+1;r<N;r++)if(fabs(Ah[r*M+c])>fabs(Ah[p*M+c]))p=r; if(Ah[p*M+c]==0)return 1;
      if(p!=c)for(int j=0;j<N;j++){D t;t=Ah[c*M+j];Ah[c*M+j]=Ah[p*M+j];Ah[p*M+j]=t;t=Al[c*M+j];Al[c*M+j]=Al[p*M+j];Al[p*M+j]=t;t=Bh[c*M+j];Bh[c*M+j]=Bh[p*M+j];Bh[p*M+j]=t;t=Bl[c*M+j];Bl[c*M+j]=Bl[p*M+j];Bl[p*M+j]=t;}
      Q d=1/q(Ah[c*M+c],Al[c*M+c]); for(int j=0;j<N;j++){sp(q(Ah[c*M+j],Al[c*M+j])*d,&Ah[c*M+j],&Al[c*M+j]);sp(q(Bh[c*M+j],Bl[c*M+j])*d,&Bh[c*M+j],&Bl[c*M+j]);}
      for(int r=0;r<N;r++)if(r!=c){D fh=-Ah[r*M+c],fl=-Al[r*M+c]; if(fh!=0){axpy(N,fh,fl,Ah+c*M,Al+c*M,Ah+r*M,Al+r*M);axpy(N,fh,fl,Bh+c*M,Bl+c*M,Bh+r*M,Bl+r*M);}} }
    for(int k=0;k<N;k++){Q s=0;for(int i=0;i<N;i++)s+=q(Bh[k*M+i],Bl[k*M+i])*b[i];xB[k]=s;} return 0;}
  D*Ch=aligned_alloc(64,512*(size_t)N),*Cl=aligned_alloc(64,512*(size_t)N),*Uh=aligned_alloc(64,512*(size_t)N),*Ul=aligned_alloc(64,512*(size_t)N); D cs=0; for(int j=0;j<nc;j++)if(cost[j]*nr[j]>cs)cs=cost[j]*nr[j];
  if(refac()){it=-2;goto end;}
  { int neg=0; for(int k=0;k<N;k++)if(xB[k]<0){neg++; if(!ia[k]){ for(int i=0;i<N;i++)art[k*N+i]=-q(H[(size_t)i*S+basis[k]],L[(size_t)i*S+basis[k]]); ia[k]=1; } else for(int i=0;i<N;i++)art[k*N+i]=-art[k*N+i];} if(neg&&refac()){it=-2;goto end;} if(verbose&&neg)printf("%d flipped\n",neg); }
  for(;;){ Q sum=0; int na=0; for(int k=0;k<N;k++)if(ia[k]){na++;sum+=fabsq(xB[k]);} int ph1=na&&sum>1e-24Q;
    for(int i=0;i<N;i++){Q s=0;for(int k=0;k<N;k++){D c=ph1?(ia[k]?-1:0):(ia[k]?0:cost[basis[k]]*nr[basis[k]]); if(c!=0)s+=(Q)c*q(Bh[k*M+i],Bl[k*M+i]);}sp(s,&ah[i],&al[i]);alpha[i]=s;}
    #pragma omp parallel for schedule(static) num_threads(2)
    for(int t=0;t<2;t++){int a=t*(S/16*8),e=t?S:(S/16*8); memset(ph+a,0,8*(e-a));memset(pl+a,0,8*(e-a)); for(int i=0;i<N;i++)axpy(e-a,ah[i],al[i],H+(size_t)i*S+a,L+(size_t)i*S+a,ph+a,pl+a);}
    /* GAIN: the best column of every group is tried, the one with the largest real gain enters */
    D tl_=ph1?1e-21:tol*cs; D gb[64]; int gj[64]; for(int g=0;g<ng;g++){gb[g]=tl_;gj[g]=-1;}
    for(int j=0;j<nc;j++){D r=(ph1?0:cost[j]*nr[j])-ph[j]; if(r>gb[grp[j]]){gb[grp[j]]=r;gj[grp[j]]=j;}}
    int nk=0,cj[64]; D cr[64]; for(int g=0;g<ng;g++)if(gj[g]>=0){cj[nk]=gj[g];cr[nk++]=gb[g];}
    if(!nk){ if(ph1)*state=1; break; }
    for(int i=0;i<N;i++)for(int g=0;g<64;g++){Ch[i*64+g]=g<nk?H[(size_t)i*S+cj[g]]:0;Cl[i*64+g]=g<nk?L[(size_t)i*S+cj[g]]:0;}
    int w=(nk+7)/8*8;
    #pragma omp parallel for schedule(static)
    for(int k=0;k<N;k++){memset(Uh+k*64,0,512);memset(Ul+k*64,0,512);for(int i=0;i<N;i++)axpy(w,Bh[k*M+i],Bl[k*M+i],Ch+i*64,Cl+i*64,Uh+k*64,Ul+k*64);}
    int bg=-1,r=-1; D bestgain=-1,best=0; Q th=0;
    for(int g=0;g<nk;g++){ int rr=-1; D t=0; for(int k=0;k<N;k++){D uk=Uh[k*64+g]; if(!ph1&&ia[k]){if(fabs(uk)>1e-18){rr=k;t=0;break;}continue;} if(uk>1e-22){D v=xB[k]>0?(D)(xB[k]/uk):0;if(rr<0||v<t){t=v;rr=k;}}} if(rr<0)continue; D gain=t*cr[g]; if(gain>bestgain||(gain==bestgain&&cr[g]>best)){bestgain=gain;best=cr[g];bg=g;r=rr;} }
    if(bg<0){it=-3;break;}
    int bj=cj[bg]; for(int k=0;k<N;k++)u[k]=q(Uh[k*64+bg],Ul[k*64+bg]);
    if(!(ia[r]&&!ph1)){ r=-1; for(int k=0;k<N;k++){ if(!ph1&&ia[k])continue; if(u[k]>1e-22Q){Q t=xB[k]>0?xB[k]/u[k]:0; if(r<0||t<th){th=t;r=k;}} } } else th=0;
    if(r<0){it=-3;break;}
    Q d=1/u[r]; for(int k=0;k<N;k++)if(k!=r)xB[k]-=th*u[k]; xB[r]=th;basis[r]=bj;ia[r]=0;
    for(int i=0;i<N;i++)sp(q(Bh[r*M+i],Bl[r*M+i])*d,&Bh[r*M+i],&Bl[r*M+i]);
    for(int k=0;k<N;k++)if(k!=r){D fh,fl;sp(-u[k],&fh,&fl);axpy(N,fh,fl,Bh+r*M,Bl+r*M,Bh+k*M,Bl+k*M);}
    it++; if(it%60==0){ if(verbose&&it%600==0){printf("%d %s sum %.2e best %.2e\n",it,ph1?"I":"II",(D)sum,best);fflush(stdout);} if(refac()){it=-2;break;} for(int k=0;k<N;k++)if(xB[k]<0&&xB[k]>-1e-16Q)xB[k]=0; }
    if(it>=maxit)break; }
  if(it>=0){ for(int j=0;j<nc;j++)red[j]=ph[j]/nr[j]-(*state?0:cost[j]); for(int k=0;k<N;k++){ if(ia[k])basis[k]=nc+k; else xB[k]*=nr[basis[k]]; } }
  if(it>=0)for(int i=0;i<N;i++)alpha[i]*=rs[i];
  end: free(Ch);free(Cl);free(Uh);free(Ul);free(rs);free(bb);free(H);free(L);free(nr);free(Ah);free(Al);free(Bh);free(Bl);free(ph);free(pl);free(ah);free(al);free(u);free(ia);return it; }
int qsolve(int n,Q*A,Q*b){for(int c=0;c<n;c++){int p=c;for(int r=c+1;r<n;r++)if(fabsq(A[(size_t)r*n+c])>fabsq(A[(size_t)p*n+c]))p=r;if(A[(size_t)p*n+c]==0)return 1;if(p!=c){for(int j=c;j<n;j++){Q t=A[(size_t)c*n+j];A[(size_t)c*n+j]=A[(size_t)p*n+j];A[(size_t)p*n+j]=t;}Q t=b[c];b[c]=b[p];b[p]=t;}
  #pragma omp parallel for
  for(int r=c+1;r<n;r++){Q f=A[(size_t)r*n+c]/A[(size_t)c*n+c];if(f!=0){for(int j=c;j<n;j++)A[(size_t)r*n+j]-=f*A[(size_t)c*n+j];b[r]-=f*b[c];}}}
  for(int r=n-1;r>=0;r--){Q s=b[r];for(int j=r+1;j<n;j++)s-=A[(size_t)r*n+j]*b[j];b[r]=s/A[(size_t)r*n+r];}return 0;}
