"""darts.py    share of the box .1<=s<=.23, .6<=e<=1.35 that is still allowed in the plane, from the stored maps (map_free.json, island_9.json, island_11.json, extent_13.json).  Uncertainty: every edge is known as an interval [passes, fails]."""
import json, numpy as np
D='maps/'; box=(.1,.23,.6,1.35); A=(box[1]-box[0])*(box[3]-box[2]); out={}
R=json.load(open(D+'map_free.json'))
for L in (7,9,11):
    r=sorted([q for q in R if q['L']==L],key=lambda q:q['s']); s=np.array([q['s'] for q in r]); lo=np.array([q['lo'] if q['lo'] else [np.nan]*2 for q in r]); hi=np.array([q['hi'] if q['hi'] else [np.nan]*2 for q in r])
    def area(w):   # w=0: values that pass, w=1: values that fail
        h=np.clip(hi[:,w],box[2],box[3])-np.clip(lo[:,w],box[2],box[3]); 
        ok=~np.isnan(h); i=np.flatnonzero(ok)[0]; ss=list(s[ok]); hh=list(h[ok]); a=0.
        # left tip between the last s without and the first with a solution: triangle/rectangle bounds; right end: constant to .23
        tip=s[i]-(s[i-1] if i else s[i]); a+=hh[0]*tip*(.5 if w==0 else 1.)*(0 if w==0 else 1); a+=np.trapezoid(hh,ss); a+=hh[-1]*(box[1]-ss[-1]); return a
    a0,a1=area(0),area(1); out['free %d'%L]=(a0/A,a1/A); print('no gap, L=%d: %d values of s, share between %.4f and %.4f, darts for one hit about %.1f'%(L,len(s),a0/A,a1/A,2*A/(a0+a1)))
    print('    ',[(q['s'],q['lo'] and round(q['lo'][0],4),q['hi'] and round(q['hi'][0],4)) for q in r])
def poly(p): x,y=np.array(p).T; return .5*abs(np.dot(x,np.roll(y,-1))-np.dot(y,np.roll(x,-1)))
for L in (9,11):
    q=json.load(open(D+'island_%d.json'%L)); a=poly([(r['s'],r['e']) for r in q['rays']]); n=len(q['rays']); a*=1/(np.sin(2*np.pi/n)/(2*np.pi/n)); out['gap %d'%L]=(a/A,a/A); print('gap, L=%d: %d rays, area %.3e, share %.3e, one hit in %.0f darts'%(L,n,a,a/A,A/a))
q=json.load(open(D+'extent_13.json')); j=3/4        # area in (s,e) = 3/4 area in (u,v): s=1/8+(u-v)3/8, e=1+u+v
for L in (9,11):
    r=json.load(open(D+'island_%d.json'%L))['rays']; u=[x['u'] for x in r]; v=[x['v'] for x in r]; m=[x for x in r if abs(x['angle']-np.pi/2)<.01 or abs(x['angle']-3*np.pi/2)<.01]; w=(max(u)-min(u)); h=m[0]['v']-m[1]['v']; a=poly([(x['u'],x['v']) for x in r]); print('  shape L=%d: length in u %.3e, width in v in the middle %.3e, area/(length*width) %.3f'%(L,w,h,a/w/h)); out['shape %d'%L]=a/w/h
w,h=q['u2']-q['u1'],q['v2']-q['v1']; f=[out['shape 9'],out['shape 11']]; a=[j*w*h*x for x in f]; out['gap 13']=(min(a)/A,max(a)/A); print('gap, L=13: only four ends known; area with the shape factors of L=9 and 11: %.2e to %.2e, share %.2e to %.2e, one hit in %.0f to %.0f darts'%(min(a),max(a),min(a)/A,max(a)/A,A/max(a),A/min(a)))
L=np.array([9,11,13.]); y=np.log([out['gap 9'][0],out['gap 11'][0],np.sqrt(out['gap 13'][0]*out['gap 13'][1])]); N=np.array([75,105,140.])
print('factor per step of L: %.1f (9 to 11), %.1f (11 to 13)'%(np.exp(y[0]-y[1]),np.exp(y[1]-y[2]))); print('law share = C L^-p: p = %.1f, %.1f;   share = C exp(-a L): a = %.2f, %.2f;   share = C N^-q: q = %.1f, %.1f'%(tuple(-np.diff(y)/np.diff(np.log(L)))+tuple(-np.diff(y)/np.diff(L))+tuple(-np.diff(y)/np.diff(np.log(N)))))
json.dump(out,open('./darts.json','w'),indent=1)
