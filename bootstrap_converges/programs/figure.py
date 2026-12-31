"""python3 figure.py line.json ends.json flat.json out.pdf     draws the figure of the paper from the data files (matplotlib)."""
import sys, json, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from matplotlib.ticker import FixedLocator, NullLocator, FuncFormatter
plt.rcParams.update({'font.size':9,'axes.labelsize':9,'axes.titlesize':9,'xtick.labelsize':7,'ytick.labelsize':7,'axes.spines.top':False,'axes.spines.right':False,'axes.titlelocation':'left','savefig.bbox':'tight','pdf.fonttype':42})
line,ends,flat=[json.load(open(f)) for f in sys.argv[1:4]]
space={g:[(r['N'],(r['lo']+r['hi'])/2-ends['magnet']) for r in ends['ends'] if r['gap']==g and r['N'] in (21,36,55,78,105,136)] for g in (4.,5.)}; plane={g:[(r['N'],(r['lo']+r['hi'])/2-.125) for r in flat if r['g']==g] for g in (4.,5.)}
fig,(a,b)=plt.subplots(1,2,figsize=(6.18,2.75),layout='constrained')
for s,c,m,lab in ((1.,'#08306b','s',r'$\Delta_\sigma=1$'),(.5,'#2171b5','o',r'$\Delta_\sigma=\frac{1}{2}$'),(.25,'#4a90c4','^',r'$\Delta_\sigma=\frac{1}{4}$')):
    x,y=zip(*[(r['N'],r['bound']-r['exact']) for r in line if r['s']==s and (r['N']<=12 or r['N']%4==0)]); a.plot(x,y,marker=m,ms=3.6,lw=1.2,color=c); a.annotate(lab,(x[-1],y[-1]),xytext=(5,0),textcoords='offset points',va='center',color=c,fontsize=8)
a.plot([2,18],[.22/2,.22/18],color='#8a8a8a',lw=.9,ls=':'); a.annotate(r'falls like $1/N$',(2.05,.0185),color='#6B6B6B',fontsize=8)
a.set(xscale='log',yscale='log',xlim=(1.8,76),ylim=(.0065,1.3),xlabel='number of equations $N$',ylabel='bound on the first field\nminus the exact value',title='One dimension')
for d,c,m,ls,lab,off in ((space[4.],'#4a90c4','o','-','space, gap 4',(5,0)),(space[5.],'#08306b','s','-','space, gap 5',(5,0)),(plane[4.],'#b5611f','^',(0,(4,1.5)),'plane, gap 4',(3,-11)),(plane[5.],'#7a3503','D',(0,(4,1.5)),'plane, gap 5',(5,0))):
    x,y=zip(*d); b.plot(x,y,marker=m,ms=3.6,lw=1.2,color=c,ls=ls); b.annotate(lab,(x[-1],y[-1]),xytext=off,textcoords='offset points',va='center',color=c,fontsize=8)
b.set(xscale='log',yscale='log',xlim=(19,340),ylim=(1e-5,2e-2),xlabel='number of equations $N$',ylabel='end minus $\\Delta_\\sigma$ of\nthe critical Ising magnet',title='Two and three dimensions')
for ax,xt,yt,fy in ((a,[2,4,10,20,40],[.01,.02,.05,.1,.2,.5,1],True),(b,[21,36,55,78,136],[1e-5,1e-4,1e-3,1e-2],False)):
    ax.xaxis.set_major_locator(FixedLocator(xt)); ax.xaxis.set_minor_locator(NullLocator()); ax.xaxis.set_major_formatter(FuncFormatter(lambda v,_:'%d'%v)); ax.yaxis.set_major_locator(FixedLocator(yt)); ax.yaxis.set_minor_locator(NullLocator())
    if fy: ax.yaxis.set_major_formatter(FuncFormatter(lambda v,_:'%g'%v))
for ax,q in ((a,'a'),(b,'b')): ax.text(-.3,1.02,q,transform=ax.transAxes,fontweight='bold',fontsize=10,va='bottom')
fig.savefig(sys.argv[4])
