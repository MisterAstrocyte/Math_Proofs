"""Draws figures/fig_zeros.pdf of the paper from the files in data/. Needs numpy and matplotlib."""
import os, sys, numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H)
from moments import c_values, window
plt.rcParams.update({'font.size':9,'axes.labelsize':9,'axes.titlesize':9,'legend.fontsize':8,'xtick.labelsize':7,'ytick.labelsize':7,'axes.spines.top':False,'axes.spines.right':False,'legend.frameon':False,'pdf.fonttype':3,'axes.titlelocation':'left'})
def zeros_from(a):
    N=len(a)-1; k=np.arange(N+1); g=np.linspace(0,np.pi,200*N+1)[:-1]+1e-9; R=lambda t: np.cos(np.outer(np.atleast_1d(t),k-N/2))@a
    v=R(g); i=np.where(np.sign(v[1:])!=np.sign(v[:-1]))[0]; lo,hi=g[i].copy(),g[i+1].copy(); s=np.sign(v[i])
    for _ in range(60):
        m=(lo+hi)/2; f=np.sign(R(m))==s; lo=np.where(f,m,lo); hi=np.where(f,hi,m)
    return (lo+hi)/2
def cube(K):
    a=np.array([float(l.split()[1]) for l in open(H+'/data/cube4_K%s.txt'%K)]); z=zeros_from((a+a[::-1])/2); assert len(z)==32; return z
def letter(ax,s,dx,dy=1.05): ax.text(dx,dy,s,transform=ax.transAxes,fontweight='bold',fontsize=10,ha='left',va='bottom')
fig=plt.figure(figsize=(6.2,4.3)); gs=fig.add_gridspec(2,3,height_ratios=[1.0,1.0],hspace=0.74,wspace=0.07,left=0.11,right=0.985,top=0.935,bottom=0.10)
dark,light='#2F6DA8','#CFE0F0'; al=np.linspace(0.6,179.4,300); ax=None
for i,(K,name) in enumerate((('0.15','$K=0.15$, hot'),('0.221654626','$K=K_{\\mathrm{c}}$, critical'),('0.8','$K=0.8$, cold'))):
    ax=fig.add_subplot(gs[0,i],sharey=ax if i else None); c=c_values(float(K)); w13=[window(c,np.radians(a)) for a in al]; w3=[window(c[:4],np.radians(a)) for a in al]
    f=lambda W,j: np.array([w[j] for w in W])-al/180
    h1=ax.fill_between(al,f(w3,0),f(w3,1),color=light,lw=0); h2=ax.fill_between(al,f(w13,0),f(w13,1),color=dark,alpha=.75,lw=0)
    z=np.degrees(cube(K)); xs=np.linspace(0,180,4001); h3,=ax.plot(xs,np.searchsorted(z,xs,side='right')/32-xs/180,color='black',lw=0.9)
    ax.set_xlim(0,180); ax.set_ylim(-0.4,0.4); ax.set_xticks([0,45,90,135] if i<2 else [0,45,90,135,180]); ax.set_title(name,x=0.12 if i else 0.0); ax.set_yticks([-.4,-.2,0,.2,.4])
    if i: ax.tick_params(labelleft=False)
    else: ax.set_ylabel('$F(\\alpha)$ minus even share')
    if i==1: ax.set_xlabel('angle $\\alpha$ (degrees)')
    letter(ax,'abc'[i],-0.27 if i==0 else 0.0)
fig.legend([h1,h2,h3],['window, sides $\\geq4$','window, sides $\\geq14$','exact zeros, $4{\\times}4{\\times}4$ atoms'],loc='upper center',bbox_to_anchor=(0.54,0.545),ncol=3)
bx=fig.add_subplot(gs[1,:]); K=0.8; c=c_values(K); z=cube('0.8'); j=np.arange(1,33); N=64
phi=lambda t,m: t+2*sum(c[n]*np.sin(n*t)/n for n in range(1,m+1))
for m,mk,col,lab,y in ((0,'o','#6B6B6B','evenly spread zeros',7e-5),(1,'s','#A85510','formula with one term, $c_1$',1e-8),(13,'^',dark,'formula with 13 terms, $c_1$ to $c_{13}$',2e-13)):
    d=abs(N*phi(z,m)-(2*j-1)*np.pi)/(2*np.pi); bx.plot(np.degrees(z),d,mk,ms=3.6,color=col,mfc=col if m else 'white',mew=.8); bx.text(90,y,lab,color=col,ha='center',va='center',fontsize=8)
lim=0.4154/(2*np.pi); bx.axhline(lim,color='black',lw=1.2); bx.text(90,lim*2.5,'proved limit for the formula with 13 terms',ha='center',va='bottom',fontsize=8)
bx.set_yscale('log'); bx.set_ylim(1e-14,30); bx.set_yticks([1e-12,1e-9,1e-6,1e-3,1]); bx.set_xlim(0,180); bx.set_xticks([0,45,90,135,180]); bx.set_xlabel('angle $\\theta_j$ of the zero (degrees)'); bx.set_ylabel('error / mean distance'); bx.minorticks_off()
letter(bx,'d',-0.083)
fig.savefig(os.path.join(H,'fig_zeros.pdf') if len(sys.argv)<2 else sys.argv[1])
