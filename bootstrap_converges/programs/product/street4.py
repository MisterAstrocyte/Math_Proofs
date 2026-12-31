"""end of the street (largest size of sigma) with product functionals: second spin 2 field at least g.  dim 2 or 3"""
import os, sys, time, math, json, numpy as np
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from pf2 import *
SP2=list(range(0,62,2))+[72,88,108,132,160,200,260,340,500,1000,3000]
SP3=list(range(0,42,2))+[46,52,60,70,82,96]
class Street:
    def __init__(s,F,dim,g,g0=.5,spins=None,Tmax=60,dens=1.,extra=()):
        """extra: more conditions, (spin, lowest size) for further fields"""
        s.F=F; s.dim=dim; s.g=g; s.sp=list(spins or (SP2 if dim==2 else SP3)); s.nu=(dim-2)/2; D=[];L=[]; ex=dict(extra)
        for l in s.sp:
            lo=g0 if l==0 else (g if l==2 else l+2*s.nu); lo=ex.get(l,lo) if l!=2 else lo; t=0.
            while t<Tmax: D.append(lo+t); L.append(l); t+=min(.02+.045*t,.5+.05*t)/dens
        D.append(2+2*s.nu); L.append(2); s.D=D; s.L=L; s.iT=len(D)-1; s.hinf=np.concatenate([[1e-6],np.cumsum(.01+.0225*np.linspace(0,30,90)**1.2)]); s.hinf=s.hinf[s.hinf<60]+s.nu
    def columns(s,ds,D,L):
        T=s.F.at(ds); D=np.asarray(D,float)+1e-10; L=np.asarray(L,float); return col2(s.F,T,D,L) if s.dim==2 else col3c(s.F,T,np.where(np.abs(D-L-1)<1e-8,L+1,D),L)
    def start(s,ds):
        s.C=s.columns(ds,s.D,s.L); s.ds=ds
    def solve(s,ds,rounds=30,sep=1e-7,verbose=False,stop=1e-12,moreD=(),early=True,start=None,most=12000,late=1):
        """start: the points of the basis of an earlier solve at a nearby size of sigma; columns that come out negative are replaced by artificial ones in the simplex program.
        most: largest number of steps of one linear program (late times as many from the fifth round on); close to an end the last steps gain almost nothing"""
        T=s.F.at(ds); b=one(s.F,T); D=list(s.D)+[d for d,l in moreD if l<10**6]; L=list(s.L)+[l for _,l in moreD if l<10**6]; C=s.columns(ds,D,L); lp_=LP(b); hinf=np.concatenate([s.hinf,[d-1e9 for d,l in moreD if l>=10**6]])
        Ci=colinf(s.F,T,hinf) if s.dim==2 else colinf3(s.F,T,2*hinf); C=np.vstack([C,Ci]); D+=[1e9+h for h in hinf]; L+=[10**6]*len(hinf)
        rs=1/np.median(np.abs(C/np.abs(C).max(axis=1)[:,None]),axis=0).clip(1e-30); rs=2.**np.round(np.log2(rs)); lp_.b=b*rs; t0=time.time(); bas=None; art=None; its=0
        if start:
            ix={(round(d,7),int(l)):j for j,(d,l) in enumerate(zip(D,L))}; q=sorted({ix[(round(d,7),int(l))] for d,l in start if (round(d,7),int(l)) in ix}); bas=np.arange(len(D),len(D)+s.F.N); bas[:len(q)]=q
        for rd in range(rounds):
            g=np.unique(L,return_inverse=True)[1]; cap=most*(late if rd>3 else 1); r=lp_.solve(C*rs,g,bas,keep=art,maxit=cap); art=r['art']
            if r['it']<0 and rd==0 and start: r=lp_.solve(C*rs,g,None,maxit=3*most); art=r['art']
            full=r['it']>=cap
            if r['it']<0: return dict(ok=None,it=r['it'],rd=rd)
            its+=r['it']; pts=[(D[j],L[j]) for j in r['bs'] if j<len(D)]
            n=len(D); bs=r['bs']; x=r['x']/np.array([np.abs(C[j]*rs).max() if j<n else 1. for j in bs])*np.abs(lp_.b).max()
            f=sorted((L[j],D[j],float(v)) for j,v in zip(bs,x) if j<n and v>0)
            if verbose: print('   round',rd,'it',r['it'],'points',n,'t %.3e'%r['t'],'%.1f s'%(time.time()-t0),flush=True)
            if (not r['ph'] and not full) or r['t']<stop: return dict(ok=True,t=0.,fields=f,rd=rd,time=time.time()-t0,basis=pts,its=its)
            nd,nl=[],[]; Da,La=np.array(D),np.array(L)
            for l in np.unique(La):
                I=np.where(La==l)[0]; I=I[I!=s.iT] if l==2 else I; I=I[np.argsort(Da[I])]; d=Da[I]; q=r['red'][I]
                for k in range(1,len(I)-1):
                    if q[k]<=q[k-1] and q[k]<=q[k+1]:
                        h1,h2=d[k]-d[k-1],d[k+1]-d[k]; 
                        if min(h1,h2)<=0 or max(h1,h2)<sep: continue
                        s1=(q[k]-q[k-1])/h1; s2=(q[k+1]-q[k])/h2; c2=(s2-s1)/(h1+h2)
                        if c2<=0: continue
                        dn=(d[k-1]+d[k])/2-s1/(2*c2); dn=min(max(dn,d[k]-.5*h1),d[k]+.5*h2)
                        if abs(dn-d[k])<sep: dn=d[k]+(.4*h2 if h2>h1 else -.4*h1)
                        val=q[k-1]+s1*(dn-d[k-1])+c2*(dn-d[k-1])*(dn-d[k])              # only where the functional goes below zero between two points
                        if val<-1e-7*min(q[k-1],q[k+1]) and min(abs(dn-d[k-1]),abs(dn-d[k]),abs(dn-d[k+1]))>sep/4: nd.append(float(dn)); nl.append(int(l))
            done=not nd and not full
            if not nd or (full and rd>3): break
            hist=locals().get('hist') or []; hist.append(r['t'])
            if early and hist[-1]>1e-7 and len(hist)>4 and hist[-3]-hist[-1]<2e-3*hist[-1]: break             # more points do not help any more
            i6=[k for k,l in enumerate(nl) if l==10**6]; i3=[k for k in range(len(nl)) if nl[k]!=10**6]; N=np.empty((len(nd),s.F.N))
            if i3: N[i3]=s.columns(ds,[nd[k]-1e-10 for k in i3],[nl[k] for k in i3])
            if i6: h6=np.array([nd[k]-1e9 for k in i6]); N[i6]=colinf(s.F,T,h6) if s.dim==2 else colinf3(s.F,T,2*h6)
            C=np.vstack([C,N]); D+=nd; L+=nl; bas=np.array([j if j<n else j-n+len(D) for j in bs])
        al=(r['al'][0]+r['al'][1])*rs; tt=float(-(al@b)/(al@C[s.iT])*np.abs(C[s.iT]).max()/np.abs(b).max()); return dict(ok=False,t=tt,art=r['t'],fields=f,rd=rd,time=time.time()-t0,al=al,red=(D,L,r['red']),basis=pts,its=its,done=done)
def end(S,lo,hi,tol=1e-9,verbose=True,**k):
    """zero of the sum of artificial strengths as a function of the size of sigma, from above by secants"""
    a=hi; ra=S.solve(a,**k); t0=time.time()
    if verbose: print('  %.10f'%a,'possible' if ra['ok'] else 't %.3e'%ra['t'],'rounds',ra.get('rd'),'%.0f s'%ra.get('time',0),flush=True)
    assert not ra['ok']; b=(lo+hi)/2; low=lo; keep=None
    for _ in range(40):
        rb=S.solve(b,**k)
        if verbose: print('  %.10f'%b,'possible' if rb['ok'] else 't %.3e'%rb['t'],'rounds',rb.get('rd'),'%.0f s'%rb.get('time',0),flush=True)
        if rb['ok']: low=max(low,b); keep=rb; b=(a+low)/2
        else:
            z=b-rb['t']*(a-b)/(ra['t']-rb['t']) if ra['t']>rb['t'] else (low+b)/2; a,ra=b,rb; b=z if low<z<a else (low+a)/2
            if a-z<tol: return dict(hi=a,est=z,lo=low,res=ra,keep=keep)
        if a-low<tol: break
    return dict(hi=a,est=(a+low)/2,lo=low,res=ra,keep=keep)
def groupf(S,fields,tol=3e-3,pmin=0.):
    """joins neighbouring grid points into fields; says which sizes are fixed (stress tensor, gap, lowest allowed size)"""
    out=[]
    for l,d,p in fields:
        if out and out[-1][0]==l and d-out[-1][1]<tol*(1+.1*d) and not (l==2 and abs(out[-1][1]-2-2*S.nu)<1e-6): o=out[-1]; w=o[2]+p; out[-1]=[l,(o[1]*o[2]+d*p)/w,w]
        else: out.append([l,d,p])
    r=[]
    for l,d,p in out:
        lo=(S.g if l==2 else (None if l==0 or l>=10**6 else l+2*S.nu)); fix=(l==2 and abs(d-2-2*S.nu)<1e-6) or (lo is not None and abs(d-lo)<2e-6); r.append([l,(2+2*S.nu if (l==2 and abs(d-2-2*S.nu)<1e-6) else lo) if fix else d,p,fix])
    return r
def polish(S,ds,fields,steps=12,verbose=False,h=1e-5):
    """Newton's method for the end itself: N equations for the strengths, the free sizes and the size of sigma"""
    G=groupf(S,fields); K=len(G); free=[k for k,x in enumerate(G) if not x[3]]; n=K+len(free)+1; N=S.F.N
    if verbose: print('   fields',K,'free sizes',len(free),'unknowns',n,'equations',N)
    d=np.array([x[1] for x in G],float); l=np.array([x[0] for x in G]); s=ds
    def cols(s,d):
        T=S.F.at(s); C=np.empty((K,N)); i6=l>=10**6
        if (~i6).any(): C[~i6]=S.columns(s,d[~i6]-1e-10,l[~i6])
        if i6.any(): C[i6]=colinf(S.F,T,d[i6]-1e9) if S.dim==2 else colinf3(S.F,T,2*(d[i6]-1e9))
        return C,one(S.F,T)
    C,b=cols(s,d); nc=np.abs(C).max(axis=1); rs=1/np.median(np.abs(C/nc[:,None]),axis=0).clip(1e-30); A=(C/nc[:,None]*rs).T; w=1/np.abs(A).max(axis=1); p=np.linalg.lstsq(A*w[:,None],-b*rs*w,rcond=None)[0]; hist=[]
    for it in range(steps):
        C,b=cols(s,d); B=(C/nc[:,None]*rs).T; R=(B@p+b*rs); J=np.empty((N,n)); J[:,:K]=B
        dp=d.copy(); dm=d.copy(); dp[free]+=h; dm[free]-=h; Cp,_=cols(s,dp); Cm,_=cols(s,dm); D1=((Cp-Cm)/(2*h)/nc[:,None]*rs).T
        for q,k in enumerate(free): J[:,K+q]=D1[:,k]*p[k]
        e=1e-7; Cp,bp=cols(s+e,d); Cm,bm=cols(s-e,d); J[:,-1]=(((Cp-Cm)/nc[:,None]*rs).T@p+(bp-bm)*rs)/(2*e)
        W=1/np.maximum(np.abs(J[:,:K]).max(axis=1),1e-300); sc=1/np.maximum(np.abs(J*W[:,None]).max(axis=0),1e-300); x,res,rk,sv=np.linalg.lstsq(J*W[:,None]*sc,-R*W,rcond=1e-15); x=x*sc
        f=min(1.,.3/max(1e-30,np.abs(x[K:K+len(free)]).max()/.3)) if len(free) else 1.; p=p+f*x[:K]; d[free]+=f*x[K:K+len(free)]; s+=f*x[-1]; hist.append((s,float(np.abs(R*W).max()),float(sv[0]/sv[-1])))
        if verbose: print('   step',it,'s %.12f'%s,'rest %.1e'%hist[-1][1],'cond %.0e'%hist[-1][2])
        if len(hist)>2 and abs(hist[-1][0]-hist[-2][0])<1e-13: break
    return dict(s=s,fields=[(int(a),float(x),float(q/c),bool(g[3])) for a,x,q,c,g in zip(l,d,p,nc,G)],n=n,N=N,hist=hist,pos=bool((p>0).all()))
