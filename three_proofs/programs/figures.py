"""figures.py: draws the two figures from the data files (plain matplotlib)"""
import json, os, numpy as np
import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
H=os.path.dirname(os.path.abspath(__file__)); D=os.path.join(H,'..','data',''); O=os.path.join(H,'..','figures','')
plt.rcParams.update({'font.size':9,'axes.labelsize':9,'xtick.labelsize':7,'ytick.labelsize':7,'legend.fontsize':8,'legend.frameon':False,'axes.spines.top':False,'axes.spines.right':False,'savefig.bbox':'tight','pdf.fonttype':42})
def border():
    """u, T: how far the proved boxes reach upwards from T = 0 in every column (whole numbers only)"""
    d=json.load(open(D+'region_boxes.json')); U=d['N0']*2**d['depth']; g=np.zeros((U,U),bool)
    for k,i,j in d['proved']: w=2**(d['depth']-k); g[i*w:(i+1)*w,j*w:(j+1)*w]=True
    return np.arange(U)/U,np.argmin(np.c_[g,np.zeros(U,bool)],axis=1)/U
def map_line():
    u,T=border(); s=.5+u/2; low=2*s+1-u*T; E=np.array(json.load(open(D+'edges_g4.json'))); Q=[r for r in json.load(open(D+'outer_g4.json')) if r[2] is not None and r[1]>=.499]
    fig,ax=plt.subplots(figsize=(6.2,3.9)); C='#1f5f99'; K='#123a5e'; ax.fill_between(s,low,2*s+1,color='#a9cbe8',lw=0,zorder=2)
    for L,c,n in ((11,'#a8a8a8',6),(21,'#7d7d7d',11),(41,'#4a4a4a',21)):
        r=np.array([x[1:] for x in Q if x[0]==L and x[1]<=1.]); ax.plot(r[:,0],r[:,1],color=c,lw=1,zorder=1); ax.plot(r[:,0],r[:,2],color=c,lw=1,zorder=1); ax.text(1.008,r[-1,2],'%d%s'%(n,' equations' if n==6 else ''),color='#4a4a4a',fontsize=8,va='center')
    x=np.linspace(.5,1,50); ax.plot(x,2*x+1,color=C,lw=1.8,zorder=4); ax.plot(np.r_[.5,E[:,0],1],np.r_[2,E[:,2],2],color=C,lw=1.1,ls=(0,(4,2)),zorder=4); ax.plot([.5,1],[2,2],'o',color=C,ms=5,zorder=5,clip_on=False)
    ax.text(.893,2.6,'proved: an exact\nsolution exists',color=K,ha='center',va='center',zorder=6); ax.annotate('free fermions, e = 2s + 1',xy=(.69,2.38),xytext=(.515,2.86),color=K,fontsize=8,arrowprops=dict(arrowstyle='-',color=K,lw=.7,shrinkB=0),va='center')
    ax.text(.902,2.16,'searched with\nmore fields',color=K,fontsize=8,ha='center',va='center'); ax.text(.512,1.953,'free fermion, s = 1/2',fontsize=8,color=K,va='center'); ax.text(.988,1.94,'free boson, s = 1',fontsize=8,color=K,ha='right',va='center')
    ax.set(xlim=(.485,1.),ylim=(1.88,3.38),xlabel='dimension s of the outer field',ylabel='dimension e of the lowest field',xticks=[.5,.6,.7,.8,.9,1.],yticks=[2,2.25,2.5,2.75,3,3.25]); fig.savefig(O+'fig_map_line.pdf'); plt.close(fig)
def walker():
    d=json.load(open(D+'walker_mc.json')); W=json.load(open(D+'walks6.json')); De=d['D']; lam=De*(De-1); sig=(2*De-1)*np.sin(np.pi*(De-2*d['s']))/np.pi; t=np.array(d['table']); m=t[:,0]; bias,err,ex=-t[:,1]*lam/sig,t[:,2]*lam/abs(sig),-t[:,3]*lam/sig
    fig,(a,b)=plt.subplots(1,2,figsize=(6.6,2.85),gridspec_kw=dict(width_ratios=[1.15,1],wspace=.32)); E,Od='#1f5f99','#c2571a'
    for (t,x),o in zip(W,np.linspace(-.17,.17,6)):
        ev=x[-1]%2==0; c=E if ev else Od; t=np.array(t)*lam; y=np.array(x)+o; a.step(t,y,where='post',color=c,lw=1,alpha=.9); a.plot(t[-1],y[-1],'o' if ev else 's',color=c if ev else 'white',mec=c,mew=1.2,ms=5,zorder=5)
    a.plot(0,4,'k>',ms=5,zorder=6); a.plot([],[],'o',color=E,ms=5,label='dies on an even rung'); a.plot([],[],'s',color='white',mec=Od,mew=1.2,ms=5,label='dies on an odd rung'); a.legend(loc='upper right',borderaxespad=.1); a.set(xlabel='time in units of the mean life',ylabel='rung m',yticks=range(0,11,2),ylim=(-.4,13.2),xlim=(-.06,1.75))
    b.axhline(0,color='#999999',lw=.8,zorder=0); b.plot(m,ex,'_',color='black',ms=11,mew=1.3,label='exact'); b.errorbar(m,bias,yerr=2*err,fmt='o',color=E,ms=3.6,lw=1,label='dice, 400 000 walks each',zorder=3); b.set(xlabel='rung m where the walk starts',ylabel='P(even) \N{MINUS SIGN} P(odd) at death',xticks=range(0,11,2),ylim=(-.62,.9)); b.legend(loc='upper right',borderaxespad=.1)
    for q,l in ((a,'a'),(b,'b')): q.text(-.18,1.02,l,transform=q.transAxes,fontweight='bold',fontsize=10)
    fig.savefig(O+'fig_walker.pdf'); plt.close(fig)
if __name__=='__main__': os.makedirs(O,exist_ok=True); map_line(); walker(); print('drawn')
