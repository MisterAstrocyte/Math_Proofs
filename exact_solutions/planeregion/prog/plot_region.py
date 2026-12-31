"""plot_region.py: draws ../plane_region.pdf (12 cm wide) from ../data/border.json (curve e_*, made here) and ../data/points_gap.json (proved pairs).  Plain matplotlib."""
import json, pathlib, sys
from fractions import Fraction
import numpy as np, matplotlib
matplotlib.use('Agg'); import matplotlib.pyplot as plt
H=pathlib.Path(__file__).resolve().parent.parent; D=H/'data'
P=lambda s,x: x**2*(4+x)*(1+x-2*s)-(x+1)*(x-4*s)*(3*x-4*s)*(4+4*s-x)
S0=0.149444391829498; street=lambda s:(8*s+2)/3
def estar(s):
    a,b=(4+4*s)/3,2.
    if s>=S0: return street(s)
    for _ in range(60):
        m=(a+b)/2; a,b=(m,b) if P(s,m)<0 else (a,m)
    return 2+4*s-b
def draw(sizes=(9,8,8)):
    s=np.r_[np.linspace(1e-4,S0,400),np.linspace(S0,.5,60)[1:]]; es=np.array([estar(x) for x in s]); json.dump(dict(s=s.tolist(),e_star=es.tolist()),open(D/'border.json','w'))
    pts=np.array([(float(Fraction(a)),float(Fraction(b))) for a,b,_ in json.load(open(D/'points_gap.json'))['proved']])
    fill,line,dark,strip='#c3d9ec','#1f5f99','#1a1a1a','#8a3b12'; base,ann,tick=sizes; plt.rcParams.update({'hatch.linewidth':.7,'mathtext.fontset':'cm'})
    fig=plt.figure(figsize=(12/2.54,10.2/2.54)); ax=fig.add_axes([.098,.105,.885,.88]); ins=fig.add_axes([.158,.692,.318,.283])
    x=np.linspace(0,.5,50); q=s[(s>=.125)&(s<=S0)]
    for a,big in ((ax,True),(ins,False)):
        a.fill_between(s,2*s,es,color=fill,lw=0,zorder=1); a.plot(s[s<=S0],es[s<=S0],color=line,lw=1.1,zorder=3)
        w=.05 if big else .022; a.fill_between(q,np.maximum(street(q)-w,es[(s>=.125)&(s<=S0)]),street(q),facecolor='white',edgecolor=strip,hatch='//////',lw=0,zorder=2)
        a.plot(x[x>=.125],street(x[x>=.125]),color='none'); xs=np.array([.125,.5]); a.plot(xs,street(xs),color=dark,lw=1.8,zorder=4,solid_capstyle='butt'); a.plot([.125,.125],[0,1],color=strip,lw=1.4,ls=(0,(6,1.6,1.4,1.6)),zorder=3)
        a.plot([.125],[1],'o',color=dark,ms=6,zorder=7,mec='white',mew=.6)
    ax.plot(x,2*x,color=line,lw=1.1,zorder=3); ax.plot(x,4*x,color=line,lw=1.,ls=(0,(4,2.2)),zorder=2)
    m=np.arange(4,15); ax.plot((m-2)/(2*(m+1)),street((m-2)/(2*(m+1))),'o',mfc='white',mec=dark,mew=.9,ms=3.6,zorder=6)
    ins.plot(pts[:,0],pts[:,1],'.',color=dark,ms=2.6,zorder=5)
    ax.set(xlim=(0,.503),ylim=(0,2.03),xticks=[0,.1,.2,.3,.4,.5],yticks=[0,.5,1,1.5,2]); ax.set_xlabel(r'$s$, dimension of $\sigma$',labelpad=2); ax.set_ylabel(r'$e$, dimension of the lowest scalar',labelpad=2)
    ins.set(xlim=(.1215,.1535),ylim=(.655,1.09),xticks=[.13,.14,.15],yticks=[.7,.8,.9,1.]); ins.tick_params(pad=1.5)
    fig.canvas.draw(); ang=lambda k: np.degrees(np.arctan2(*(ax.transData.transform((.4,.4*k))-ax.transData.transform((0,0)))[::-1]))
    T=lambda *a,**k: ax.text(*a,**dict(dict(fontsize=ann,color=dark,zorder=8),**k))
    T(.418,1.23,'exact solutions,\nproved by hand',ha='center',va='center',color='#12385c')
    T(.36,.665,r'generalized free field, $e=2s$',rotation=ang(2),rotation_mode='anchor',ha='center',va='top',color=line)
    T(.262,.985,r'$e=4s$',rotation=ang(4),rotation_mode='anchor',ha='center',va='top',color=line)
    T(.405,street(.405)+.045,'street of the plane magnets',rotation=ang(8/3),rotation_mode='anchor',ha='center',va='bottom')
    for k in (4,5,6): T((k-2)/(2*(k+1))+.006,street((k-2)/(2*(k+1)))-.022,('$m=4$' if k==4 else '$%d$'%k),ha='left',va='top')
    T(.116,1.0,'Ising magnet\n(1/8, 1)',ha='right',va='center'); T(.131,.075,r'$s=1/8$',color=strip,ha='left',va='center')
    ax.annotate(r'$e_*(s)$',xy=(.078,estar(.078)),xytext=(.028,.62),fontsize=ann,color=line,ha='center',va='center',arrowprops=dict(arrowstyle='-',color=line,lw=.7,shrinkA=1,shrinkB=1),zorder=8)
    ins.annotate('strip, width\nschematic',xy=(.1478,1.034),xytext=(.1529,.782),fontsize=ann,color=strip,ha='right',va='center',arrowprops=dict(arrowstyle='-',color=strip,lw=.7,shrinkA=1,shrinkB=0,relpos=(.72,1)),zorder=8)
    ins.text(.1529,.683,'dots: proved pairs',fontsize=ann,color=dark,ha='right',va='center',zorder=8)
    # frame of the inset and its place in the plane
    x0,x1=ins.get_xlim(); y0,y1=ins.get_ylim(); ax.plot([x0,x1,x1,x0,x0],[y0,y0,y1,y1,y0],color='#6b6b6b',lw=.7,zorder=5); inv=ax.transData.inverted(); bb=ins.get_position(); f=lambda u,v: inv.transform(fig.transFigure.transform((u,v)))
    for (a,b),(c,d) in (((x0,y1),f(bb.x0,bb.y0)),((x1,y1),f(bb.x1,bb.y0))): ax.plot([a,c],[b,d],color='#6b6b6b',lw=.6,zorder=1.5)
    for sp in ins.spines.values(): sp.set_visible(True); sp.set_color('#6b6b6b'); sp.set_linewidth(.7)
    ins.set_facecolor('white')
    return fig,ax,ins
if __name__=='__main__':
    plt.rcParams.update({'font.family':'DejaVu Sans','font.size':9,'axes.labelsize':9,'xtick.labelsize':8,'ytick.labelsize':8,'axes.spines.top':False,'axes.spines.right':False,'xtick.direction':'out','ytick.direction':'out','xtick.major.size':3,'ytick.major.size':3,'pdf.fonttype':42,'axes.linewidth':.8})
    fig,ax,ins=draw(); out=pathlib.Path(sys.argv[1]) if len(sys.argv)>1 else H/'plane_region.pdf'; fig.savefig(out); print('drawn',out.name)
