/* reads a family of sets, computes the correlations at a given K with the upper bound of the even sum from the piece with all bonds, improves V by power iteration, writes the family again.
   usage: improve in K out iterations          (then: verify out K 5 135c) */
#include "common.hpp"
int main(int argc,char**argv){ double st=now(); double K=atof(argv[2]); int it=atoi(argv[4]); int q=0; for(int b=0;b<6;b++) for(int c=b+1;c<6;c++) PI[b][c]=PI[c][b]=q++; initsites(); Net N;
  FILE*f=fopen(argv[1],"rb"); u64 n,m; if(fread(&n,8,1,f)!=1||fread(&m,8,1,f)!=1) return 1; N.off.resize(n+1); N.s.resize(m); N.a.resize(m); N.to.resize(n); N.V.resize(n); size_t r=fread(N.off.data(),8,n+1,f)+fread(N.s.data(),2,m,f)+fread(N.a.data(),1,m,f)+fread(N.to.data(),24,n,f)+fread(N.V.data(),8,n,f); fclose(f); N.n=n; printf("%llu sets, %zu numbers, %.0fs\n",(unsigned long long)n,r,now()-st); fflush(stdout);
  Loc L; L.init("135c",300); L.setK(K); setfields(L); printf("K %.7f Z(6) %.7f Z(5) %.7f\n",K,L.zt[63],L.zt[62]); fflush(stdout); allenv(N,L,0,false); printf("correlations %.0fs\n",now()-st); fflush(stdout);
  const double t=L.t; const int NN=n; std::vector<double> U(n); std::vector<std::array<float,6>> W(n); auto ratio=[&](double&lo,long&cnt){ double hi=0; lo=9; cnt=0;
#pragma omp parallel for reduction(max:hi) reduction(min:lo) reduction(+:cnt) schedule(static)
    for(int i=0;i<NN;i++){ double a=stepsum(N.e[i].c,N.e[i].g,N.e[i].zup,t,N.to[i].data(),N.V.data()),x=a/N.V[i]; hi=std::max(hi,x); if(N.V[i]>1e-3) lo=std::min(lo,x); if(x>=1) cnt++; } return hi; };
  double lo; long cnt; for(int i=0;i<NN;i++) N.V[i]=std::max(N.V[i],1e-6); double hi=ratio(lo,cnt); printf("start: ratio %.9f .. %.9f, %ld sets at 1 or above\n",lo,hi,cnt); fflush(stdout);
  for(int k=0;k<it;){
#pragma omp parallel for schedule(static)
    for(int i=0;i<NN;i++){ double w[6]; effw(N,i,t,w); for(int b=0;b<6;b++) W[i][b]=w[b]; }
    for(int j=0;j<40&&k<it;j++,k++){ double mx=0;
#pragma omp parallel for reduction(max:mx) schedule(static)
      for(int i=0;i<NN;i++){ double a=0; const int*T=N.to[i].data(); const float*w=W[i].data(); for(int b=0;b<6;b++) if(T[b]>=0) a+=(double)w[b]*N.V[T[b]]; U[i]=a; mx=std::max(mx,a); }
#pragma omp parallel for schedule(static)
      for(int i=0;i<NN;i++) N.V[i]=std::max(1e-6,0.1*N.V[i]+0.9*U[i]/mx); }
    hi=ratio(lo,cnt); printf("%4d iterations: ratio %.9f .. %.9f, %ld sets at 1 or above, %.0fs\n",k,lo,hi,cnt,now()-st); fflush(stdout); }
  f=fopen(argv[3],"wb"); fwrite(&n,8,1,f); fwrite(&m,8,1,f); fwrite(N.off.data(),8,n+1,f); fwrite(N.s.data(),2,m,f); fwrite(N.a.data(),1,m,f); fwrite(N.to.data(),24,n,f); fwrite(N.V.data(),8,n,f); fclose(f); printf("written %.0fs\n",now()-st); return 0; }
