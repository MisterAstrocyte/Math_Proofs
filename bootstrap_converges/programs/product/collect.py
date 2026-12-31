"""collect.py folder out.json     collects the ends that ends.py found into one data file and turns the strengths into squared coefficients
Blocks: in the plane k_h(z) k_b(zb) + k_b(z) k_h(zb) with h = (size-spin)/2, b = (size+spin)/2, k_h(z) = z^h 2F1(h,h;2h;z);
in space the block that begins with z^h zb^b for z << zb << 1."""
import sys, os, json, math, glob
def nm(l): return math.exp(math.lgamma(l+1)-math.lgamma(l+.5)+math.lgamma(.5))/2                  # block of space / sum of plane blocks used in the program, l!/(2 (1/2)_l)
out=[]
for f in sorted(glob.glob(os.path.join(sys.argv[1],'*.json'))):
    r=json.load(open(f)); dim=r.get('dim',3); s=r['lo']; F=[]; A=[]
    for l,d,p in r['fields']:
        if l>=10**6 or d>400 or p<=0: continue                                              # infinite and very large spin: no effect inside the square
        d=float(l+1) if dim==3 and abs(d-l-1)<1e-8 else d+1e-10; q=p/(4.**d*math.sin(math.pi*(d-2*s)/2)**2)/(nm(l) if dim==3 else 1.)
        A.append([int(l),float('%.15g'%d),float('%.15g'%q)])
        if F and F[-1][0]==l and d-F[-1][1]<4e-4*d and not (l==2 and abs(F[-1][1]-dim)<1e-6): w=F[-1][2]+q; F[-1]=[l,(F[-1][1]*F[-1][2]+d*q)/w,w]       # two neighbouring grid points are one field
        else: F.append([int(l),d,q])
    out.append(dict(dimension=dim,gap=r['g'],M=r['M'],N=r['N'],lo=r['lo'],hi=r['hi'],fields=[[l,float('%.9g'%d),float('%.6g'%q)] for l,d,q in F],solution=A,functional=[float('%.17g'%x) for x in r['al']]))
out.sort(key=lambda r:(r['dimension'],-r['gap'],r['M'])); json.dump(dict(magnet_space=.5181488023,magnet_plane=.125,meaning='lo: a size of sigma that passes the tests, hi: one that does not; solution: [spin, size, squared coefficient] at lo, as it came out of the grid; fields: the same with neighbouring grid points joined; functional: excludes hi (ordinary numbers, no proof)',ends=out),open(sys.argv[2],'w'))
for r in out: m=.125 if r['dimension']==2 else .5181488023; print(r['dimension'],r['gap'],r['M'],r['N'],'%.10f %.10f'%(r['lo'],r['hi']),'%.4e %.4e'%(r['lo']-m,r['hi']-m),len(r['fields']),'fields')
