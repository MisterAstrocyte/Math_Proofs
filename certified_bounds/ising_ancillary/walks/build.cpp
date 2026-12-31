/* Builds the family of remembered sets: a set gets one more site where (flow of walks) x (gain from remembering that site) is largest.
   usage: build 3 135c K number_of_sets 0.35 file          the file is read by verify and sample.py */
#include "common.hpp"
#include <queue>
static double ST;
struct Ad{ Net N; std::vector<double> pi; std::vector<std::array<uint8_t,6>> lv; double t; };
/* chain of sets: full move, then drop the least important site again and again; element with n sites */
static bool chain(const St&s,int d,int n,St&r){ if(!move(s,d,r)) return false; if(r.n>n) forget(r,n); return true; }
static void flows(Ad&A,int it,double tol){ Net&N=A.N; int n=N.n; size_t old=A.pi.size(); A.pi.resize(n,0.); if(!old) std::fill(A.pi.begin(),A.pi.end(),1./n); std::vector<std::array<float,6>> W(n);
#pragma omp parallel for schedule(static)
  for(int i=0;i<n;i++){ double w[6]; effw(N,i,A.t,w); for(int b=0;b<6;b++) W[i][b]=w[b]; }
  std::vector<double> q(n); for(int k=0;k<it;k++){ std::fill(q.begin(),q.end(),0.); for(int i=0;i<n;i++){ double p=A.pi[i]; if(p==0) continue; for(int b=0;b<6;b++) if(N.to[i][b]>=0) q[N.to[i][b]]+=p*W[i][b]; } double s=0,df=0; for(double x:q) s+=x; for(int i=0;i<n;i++){ q[i]/=s; df+=fabs(q[i]-A.pi[i]); } A.pi.swap(q); if(df<tol) break; } }
int main(int argc,char**argv){ int k0=atoi(argv[1]); const char*pn=argv[2]; double K=atof(argv[3]); int Nmax=atoi(argv[4]); double fac=atof(argv[5]); const char*save=argc>6?argv[6]:0; ST=now(); int q=0; for(int b=0;b<6;b++) for(int c=b+1;c<6;c++) PI[b][c]=PI[c][b]=q++; initsites(); Ad A; Net&N=A.N; closure(N,k0); Loc L; L.init(pn,300); L.setK(K); setfields(L); A.t=L.t; allenv(N,L,0,false); double lo; double hi=solve(N,L.t,4000,1e-6,lo); printf("start k=%d: %d states growth %.7f %.0fs\n",k0,N.n,hi,now()-ST); fflush(stdout);
  A.lv.resize(N.n); for(int i=0;i<N.n;i++) for(int d=0;d<6;d++) A.lv[i][d]=N.to[i][d]>=0?N.off[N.to[i][d]+1]-N.off[N.to[i][d]]:0;
  float cutprev=0; while(N.n<Nmax){ flows(A,N.n>1000000?25:60,1e-3); int n=N.n; double norm=0; for(int i=0;i<n;i++) norm+=A.pi[i]*N.V[i]; int want=std::max(2000,std::min(Nmax-n,(int)(n*fac)));
    struct Cand{ u64 h; float g; int i; uint8_t d; }; int nt=omp_get_max_threads(); std::vector<std::vector<Cand>> cv(nt); std::vector<std::vector<std::array<int,3>>> re(nt);
#pragma omp parallel for schedule(dynamic,512)
    for(int i=0;i<n;i++){ int T=omp_get_thread_num(); St s=N.get(i),r; double w[6]; effw(N,i,A.t,w); for(int d=0;d<6;d++) if(N.to[i][d]>=0){ int full=s.n+1; while(true){ int m=A.lv[i][d]; if(m>=full) break; chain(s,d,m+1,r); int g; u64 h=canon(r,g); int it=N.key.find(h); if(it>=0){ re[T].push_back({i,d,it}); A.lv[i][d]=m+1; continue; }
            /* the site that the smaller set lacks: importance inside r */ double I[40],im=9; importance(r,I); im=1e9; int fa=6; for(int k=0;k<r.n;k++){ if(r.a[k]>0) im=std::min(im,I[k]); for(int c=0;c<6;c++) if(r.s[k]==O+dl[c]) fa--; } im*=pow(std::max(fa,1),1.47)*1.39e-3;
              { /* better: the gain of the same site in a smaller remembered set, if both sets are in the table */ St Tt,B; chain(s,d,m,Tt); int u=-1; for(int k=0;k<r.n;k++){ bool in=false; for(int l=0;l<Tt.n;l++) if(Tt.s[l]==r.s[k]) in=true; if(!in) u=r.s[k]; } double J[40]; importance(Tt,J); for(int tr=0;tr<2;tr++){ int v=-1; for(int k=0;k<Tt.n;k++) if(Tt.a[k]>0&&(v<0||J[k]<J[v])) v=k; if(v<0) break; int vs=Tt.s[v]; J[v]=1e30; St C; C.n=B.n=0; for(int k=0;k<Tt.n;k++) if(Tt.s[k]!=vs){ C.s[C.n]=Tt.s[k]; C.a[C.n++]=Tt.a[k]; } for(int k=0;k<r.n;k++) if(r.s[k]!=vs){ B.s[B.n]=r.s[k]; B.a[B.n++]=r.a[k]; } int jc=N.find(C); if(jc<0) continue; int jb=N.find(B); if(jb<0) continue; double g0=1-N.V[jb]/N.V[jc]; if(g0>0){ im=g0; break; } } } { float gg=(float)(A.pi[i]*w[d]*N.V[N.to[i][d]]/norm*im); if(gg>=0.12f*cutprev) cv[T].push_back({h,gg,i,(uint8_t)d}); } break; } } }
    for(auto&v:re) for(auto&x:v) N.to[x[0]][x[1]]=x[2]; std::vector<Cand> all; for(auto&v:cv) all.insert(all.end(),v.begin(),v.end()); std::sort(all.begin(),all.end(),[](const Cand&a,const Cand&b){ return a.h<b.h; }); std::vector<Cand> un; for(size_t i=0;i<all.size();){ Cand c=all[i]; double g=0; size_t j=i; while(j<all.size()&&all[j].h==c.h) g+=all[j++].g; c.g=g; un.push_back(c); i=j; }
    if((int)un.size()>want){ std::nth_element(un.begin(),un.begin()+want,un.end(),[](const Cand&a,const Cand&b){ return a.g>b.g; }); un.resize(want); } if(un.empty()) break; double gs=0; cutprev=1e30f; for(auto&c:un){ gs+=c.g; cutprev=std::min(cutprev,c.g); } int from=N.n; for(auto&v:cv) std::vector<Cand>().swap(v); std::vector<Cand>().swap(all);
    for(auto&c:un){ St s=N.get(c.i),r; chain(s,c.d,A.lv[c.i][c.d]+1,r); int j=N.add(r); N.to[c.i][c.d]=j; A.lv[c.i][c.d]++; }
    /* successors of the new states: the largest set of the chain that exists; at least k0 sites are kept */
    for(int i=from;i<N.n;i++){ St s=N.get(i),r; std::array<int,6> T; std::array<uint8_t,6> l; for(int d=0;d<6;d++){ T[d]=-1; l[d]=0; St full; if(!move(s,d,full)) continue; int m=full.n; r=full; while(true){ int j=N.find(r); if(j>=0){ T[d]=j; l[d]=r.n; break; } if(m<=k0){ T[d]=N.add(r); l[d]=r.n; break; } m--; r=full; forget(r,m); } } N.to.push_back(T); A.lv.push_back(l); }
    N.V.resize(N.n,0.); for(int i=from;i<N.n;i++) N.V[i]=0; { /* start value: the value of the set with one site less, if it exists */
#pragma omp parallel for schedule(dynamic,512)
      for(int i=from;i<N.n;i++){ St s=N.get(i); double v=0; while(s.n>1&&v<=0){ droplast(s); int j=N.find(s); if(j>=0&&j<from) v=N.V[j]; } N.V[i]=v>0?v:1e-3; } }
    allenv(N,L,from,false); hi=solve(N,L.t,N.n<300000?300:(N.n<1000000?120:50),1e-6,lo); double sz=(double)N.s.size()/N.n; printf("%9d states (%.2f sites) growth %.7f (%.7f) gain wanted %.2e %.0fs\n",N.n,sz,hi,lo,gs,now()-ST); fflush(stdout); }
  hi=solve(N,L.t,600,1e-9,lo); int mxs=0; for(int i=0;i<N.n;i++) mxs=std::max(mxs,(int)(N.off[i+1]-N.off[i])); printf("end: %d states, up to %d sites, growth %.7f (%.7f) %.0fs\n",N.n,mxs,hi,lo,now()-ST);
  if(save){ FILE*f=fopen(save,"wb"); u64 n=N.n,m=N.s.size(); fwrite(&n,8,1,f); fwrite(&m,8,1,f); fwrite(N.off.data(),8,n+1,f); fwrite(N.s.data(),2,m,f); fwrite(N.a.data(),1,m,f); fwrite(N.to.data(),24,n,f); fwrite(N.V.data(),8,n,f); fclose(f); }
  return 0; }
