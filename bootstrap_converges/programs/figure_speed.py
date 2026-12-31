"""python3 figure_speed.py line.json line_size_0.75.json ends.json flat.json product_ends.json out.pdf     draws Figure 2 of the paper from the data files (matplotlib)."""
import sys, json, math, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from matplotlib.ticker import FixedLocator, NullLocator, FuncFormatter
plt.rcParams.update({'font.size':9,'axes.labelsize':9,'axes.titlesize':9,'xtick.labelsize':7,'ytick.labelsize':7,'axes.spines.top':False,'axes.spines.right':False,'axes.titlelocation':'left','savefig.bbox':'tight','pdf.fonttype':42})
line=json.load(open(sys.argv[1]))+json.load(open(sys.argv[2])); ends,flat,prod=[json.load(open(f)) for f in sys.argv[3:6]]
a_=lambda s:4*math.pi*s*math.gamma(4*s+4)/(2**(8*s+5)*math.gamma(s+1)**3*math.gamma(s+2))
fig,(a,b)=plt.subplots(1,2,figsize=(6.18,2.9),layout='constrained')
for s,c,m,lab in ((1.,'#08306b','s',r'$\Delta_\sigma=1$'),(.75,'#1f5fa8','D',r'$\Delta_\sigma=\frac{3}{4}$'),(.5,'#2f7fc4','o',r'$\Delta_\sigma=\frac{1}{2}$'),(.25,'#5b9bd0','^',r'$\Delta_\sigma=\frac{1}{4}$')):
    q=sorted((1/r['L'],float(r['error_times_L'])) for r in line if r['s']==s and r['L']>=23); x,y=zip(*q); a.plot(x,y,marker=m,ms=3.4,lw=1.1,color=c); a.plot([0],[a_(s)],marker=m,ms=5.5,mfc='white',mec=c,mew=1.2,ls='none',clip_on=False,zorder=5); a.annotate(lab,(x[-1],y[-1]),xytext=(5,0),textcoords='offset points',va='center',color=c,fontsize=8)
a.annotate('open marks:\nthe formula',(.0015,2.17),color='#6B6B6B',fontsize=8,va='center')
a.set(xlim=(0,.062),ylim=(0,4.5),xlabel='$1/L$   ($L$: order of the tests)',ylabel='$L\\,\\times$ (bound on the first\nfield minus the exact value)',title='One dimension'); a.xaxis.set_major_locator(FixedLocator([0,.01,.02,.03,.04]))
sp=[(r['N'],(r['lo']+r['hi'])/2-ends['magnet']) for r in ends['ends'] if r['gap']==5. and r['N'] in (21,36,55,78,105,136)]; pl=[(r['N'],(r['lo']+r['hi'])/2-.125) for r in flat if r['g']==5.]
ps=sorted((r['N'],(r['lo']+r['hi'])/2-prod['magnet_space']) for r in prod['ends'] if r['dimension']==3 and r['gap']==5.); pp=sorted((r['N'],(r['lo']+r['hi'])/2-.125) for r in prod['ends'] if r['dimension']==2 and r['gap']==5.)
for d,c,m,ls,lab,off,ha in ((sp,'#08306b','s','-','space, derivatives',(5,3),'left'),(ps,'#2f7fc4','o','-','space, products',(5,0),'left'),(pl,'#7a3503','D',(0,(4,1.5)),None,None,None),(pp,'#c8691f','^',(0,(4,1.5)),'plane, products',(5,0),'left')):
    x,y=zip(*d); b.plot(x,y,marker=m,ms=3.6,lw=1.2,color=c,ls=ls); lab and b.annotate(lab,(x[-1],y[-1]),xytext=off,textcoords='offset points',va='center',ha=ha,color=c,fontsize=8)
pl.sort(); b.annotate('plane,\nderivatives',pl[0],xytext=(-5,-2),textcoords='offset points',ha='right',va='center',color='#7a3503',fontsize=8)
b.set(xscale='log',yscale='log',xlim=(3.6,1150),ylim=(1e-9,2e-2),xlabel='number of tests',ylabel='end for the gap 5 minus\n$\\Delta_\\sigma$ of the critical Ising magnet',title='Two and three dimensions')
b.xaxis.set_major_locator(FixedLocator([20,50,100,200])); b.xaxis.set_minor_locator(NullLocator()); b.xaxis.set_major_formatter(FuncFormatter(lambda v,_:'%d'%v)); b.yaxis.set_major_locator(FixedLocator([10.**-k for k in range(9,1,-1)])); b.yaxis.set_minor_locator(NullLocator())
for ax,q in ((a,'a'),(b,'b')): ax.text(-.27,1.02,q,transform=ax.transAxes,fontweight='bold',fontsize=10,va='bottom')
fig.savefig(sys.argv[6])
