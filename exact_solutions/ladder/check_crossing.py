"""check_crossing.py: independent test of the proved numbers: put the blocks into the crossing equation (mpmath, 40 digits), nothing about rungs, walkers or functionals is used."""
import os; HERE=os.path.dirname(os.path.abspath(__file__))
import json, sys, mpmath as mp
mp.mp.dps=40
def a(D,p=1): return mp.gamma(D)**2*mp.gamma(D+p-1)/(mp.gamma(p)**2*mp.gamma(2*D-1)*mp.gamma(D-p+1))
G=lambda D,z: z**D*mp.hyp2f1(D,D,2*D,z)
def q(s):
    s=str(s); return mp.mpf(int(s.split('/')[0]))/int(s.split('/')[1]) if '/' in s else mp.mpf(s.strip('[]').split(' ')[0])
def test(d,name):
    e=q(d.get('e0',d['e'])); g=q(d.get('g0',d['g'])); N=d['N']; D=[2*j+2+mp.mpf(d['gam'][j]) for j in range(N)]; P=[mp.mpf(x) for x in d['P']]
    F=lambda z: 1+g*a(e)*G(e,z)+mp.fsum(P[j]*a(D[j])*G(D[j],z) for j in range(N))
    def err(z): return mp.fsum(d['rad_P'][j]*a(D[j])*G(D[j],z)+P[j]*d['rad_gam'][j]*abs(a(D[j]+mp.mpf(10)**-12)*G(D[j]+mp.mpf(10)**-12,z)-a(D[j])*G(D[j],z))*mp.mpf(10)**12 for j in range(N))
    print(name,'e',mp.nstr(e,8),'g',mp.nstr(g,8),flush=True)
    for z in ('0.35','0.2','0.1','0.05'):
        z=mp.mpf(z); l=F(z)/z; r=F(1-z)/(1-z); b=err(z)/z+err(1-z)/(1-z); print('  z = %s: z^-1 F(z) = %s, reflected = %s, difference %s, allowed by the proved radii %s'%(mp.nstr(z,3),mp.nstr(l,14),mp.nstr(r,14),mp.nstr(l-r,3),mp.nstr(b,3)),flush=True)
if len(sys.argv)>1:
    for f in sys.argv[1:]: test(json.load(open(f)),os.path.basename(f))
else:
    for d in json.load(open(HERE+'/more.json')): test(d,'more.json')
