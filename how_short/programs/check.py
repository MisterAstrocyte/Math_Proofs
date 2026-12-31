"""How short can the critical magnet be written?   Repeats the numbers of the paper.   python3 check.py   (standard Python; gcc for part 5; about 20 seconds)"""
import math, os, re, subprocess, sys, json, zlib
from fractions import Fraction as F
from itertools import product
here = os.path.dirname(os.path.abspath(__file__)); os.chdir(here)
log2 = math.log2

print('1. The rule of luck: formulas in Polish notation, 32 signs, 5 bits for each sign')
SIGNS = ['0','1','2','3','4','5','6','7','8','9','D','+','-','*','/','^','sqrt','ln','exp','sin','cos','tan','atan','Gamma','zeta','pi','e','phi','gamma','G','sq','neg']
assert len(SIGNS) == 32 == len(set(SIGNS))
def zeta(s, N=60):      # Euler-Maclaurin
    return sum(k**-s for k in range(1, N)) + N**(1-s)/(s-1) + N**-s/2 + s*N**(-s-1)/12 - s*(s+1)*(s+2)*N**(-s-3)/720
def value(word):
    it = iter(word.split())
    def g():
        w = next(it); assert w in SIGNS, w
        if w.isdigit(): return float(w)
        if w == 'D': a = g(); b = g(); return 10*a + b            # writes numbers with more than one digit
        if w in '+-*/^': a = g(); b = g(); return a+b if w == '+' else a-b if w == '-' else a*b if w == '*' else a/b if w == '/' else a**b
        if w in ('pi','e','phi','gamma','G'): return dict(pi=math.pi, e=math.e, phi=(1+5**.5)/2, gamma=.5772156649015329, G=.915965594177219)[w]
        a = g(); return dict(sqrt=math.sqrt, ln=math.log, exp=math.exp, sin=math.sin, cos=math.cos, tan=math.tan, atan=math.atan, Gamma=math.gamma, zeta=zeta, sq=lambda x: x*x, neg=lambda x: -x)[w](a)
    v = g(); assert next(it, None) is None; return v
nu = 1/(3-1.412625255)
known = {'Dsigma': (0.5181488023, 3.3e-9), 'Depsilon': (1.412625255, 4.0e-8), 'nu': (nu, 4.0e-8*nu**2), 'Kc': (0.221654626, 5e-9)}
bits = {k: log2(1/(4*s)) for k, (x, s) in known.items()}           # window: two standard errors on both sides
for k in known: print('   %-9s %.10f +- %.1e   known bits %.1f' % (k, *known[k], bits[k]))
rows = [('plane','Dsigma','1/8','/ 1 8'), ('plane','Depsilon','1','1'), ('plane','Kc','ln(1+sqrt2)/2','/ ln + 1 sqrt 2 2'),
        ('space','Dsigma','(16-9 zeta(3))/10','/ - D 1 6 * 9 zeta 3 D 1 0'), ('space','Dsigma','571/1102','/ D D 5 7 1 D D D 1 1 0 2'),
        ('space','nu','(sqrt5233-61)/18','/ - sqrt D D D 5 2 3 3 D 6 1 D 1 8'), ('space','nu','ln((73-16 sqrt13)/(3e))','ln / - D 7 3 * D 1 6 sqrt D 1 3 * 3 e')]
table = []
for where, what, name, w in rows:
    n = len(w.split()); v = value(w); b = bits[what]; k = math.floor(b) - 5*n - 1
    dev = (v-known[what][0])/known[what][1] if where == 'space' else float('nan')
    table.append((where, what, name, n, 5*n, b, k)); print('   %-5s %-8s %-24s = %.10f  %2d signs %3d bits  known %.1f  k = %3d  %s' % (where, what, name, v, n, 5*n, b, k, '' if where == 'plane' else 'distance %.1f standard errors' % dev))
need = 35 + 1 + 7; print('   ln(1+sqrt2)/2 needs %d known bits for a chance of 1/128, that is %.1f digits' % (need, need*math.log10(2)))
print('   longest formula that can be judged with a chance of 1/32:', {k: (math.floor(b)-1-5)//5 for k, b in bits.items()}, 'signs')

print('2. The program that prints the critical point')
src = open('tc.py').read(); print('   %d signs, compressed %d bytes = %d bits' % (len(src), len(zlib.compress(src.encode(), 9)), 8*len(zlib.compress(src.encode(), 9))))
env = {}; exec(src.split('while 1:')[0], env); m = env['m']
def direct(t, n, f):     # an independent count with numbers in place of tuples
    N = n**3; nb = [(i, i+d) for i in range(N) for d, c in ((1, i % n), (n, i//n % n), (n*n, i//n//n)) if c < n-1]; z = u = 0
    for s in product((1, -1), repeat=N):
        w = F(1)
        for i, j in nb: w *= 1 + t*s[i]*s[j]
        z += w; u += w*f(s)
    return u/z
for t in (F(13, 60), F(7, 30)):
    a1 = m(t, 2, lambda s: s[(1,)*3]*sum(v*sum((i < 1)+(i > 0) for i in x) for x, v in s.items())); b1 = direct(t, 2, lambda s: 3*s[7]*sum(s))
    a2 = m(t, 2, lambda s: sum(s.values())**2); b2 = direct(t, 2, lambda s: sum(s)**2)
    assert a1 == b1 and a2 == b2; print('   cube of 2: t = %s: warm test %.4f (needs < 1), cold test %.3f (needs > %d); both programs agree exactly' % (t, t*a1, a2, 3*2**5))
print('   start: 1/5 = tanh %.4f and 1/4 = tanh %.4f' % (math.atanh(.2), math.atanh(.25)))

print('3. Proved limits for the bits per atom, from the table of the paper on the free energy')
T = [(0.0, math.log(2), math.log(2))] + [tuple(map(float, l.split()[:3])) for l in open('table.txt') if l[0] != '#']
def window(K, lo, hi):
    up = min((K*h1-K1*lo)/(K-K1) for K1, l1, h1 in T if K1 < K); dn = max((K2*lo-K*h2)/(K2-K) for K2, l2, h2 in T if K2 > K); return dn/math.log(2), min(1, up/math.log(2))
W = {K: window(K, lo, hi) for K, lo, hi in T if 0 < K < .5}
C0 = 0.252731009858663
def flo(K):
    r = -1
    for K1, l1, h1 in T:
        for K2, l2, h2 in T:
            if K1 < K2 < K: r = max(r, l2+(l2-h1)/(K2-K1)*(K-K2))
            if K < K1 < K2: r = max(r, l1-(h2-l1)/(K2-K1)*(K1-K))
    return r
a, b = 0.21717, 0.252732; low = 9
for i in range(401):
    K = a+(b-a)*i/400; K0 = max(a, K-(b-a)/400); t = math.tanh(K0); low = min(low, (flo(K0)-3*K*(t+1/t-1/C0)/2)/math.log(2))   # f grows and t + 1/t falls with K: so this holds between the points too
up = min((a*h1-K1*flo(a))/(a-K1) for K1, l1, h1 in T if K1 < a)/math.log(2)
print('   at the true critical point: between %.3f and %.3f bits per atom' % (math.floor(low*1000)/1000, math.ceil(up*1000)/1000))

print('4. The measured states (cube of 96^3 atoms, 4 states for each K)')
R = json.load(open('states.json')); print('        K   proved limits    entropy    3 atoms  9 atoms    gzip      xz')
for r in R: print('   %.4f   %.3f - %.3f   %.4f     %.4f   %.4f   %.4f  %.4f' % (r['K'], *W[r['K']], sum(r['s'])/2, r['c3'], r['c9'], r['gzip'], r['xz']))
for r in R: assert W[r['K']][0]-.002 <= sum(r['s'])/2 <= W[r['K']][1]+.002 and r['c9'] > r['s'][0]
c = next(r for r in R if abs(r['K']-0.221654626) < 1e-9); print('   at K_c: entropy (0.7778507 - 3 K_c %.5f)/ln 2 = %.3f bits; the coder needs %.1f percent more' % (c['e'], c['s'][0], 100*(c['c9']/c['s'][0]-1)))

print('5. A small run of the two C programs (cube of 32^3 atoms at K_c)')
try:
    for p in ('sw', 'ctx'): subprocess.run(['gcc', '-O3', '-o', '/tmp/short_'+p, p+'.c', '-lm'], check=True)
    e = float(subprocess.run(['/tmp/short_sw', '32', '0.221654626', '500', '100', '20', '7', '/tmp/short.bin'], capture_output=True, text=True).stdout)
    c = float(subprocess.run(['/tmp/short_ctx', '32', '20', '9', '/tmp/short.bin'], capture_output=True, text=True).stdout)
    print('   mean of sigma sigma\' for neighbours %.4f, coder with 9 atoms %.4f bits per atom' % (e, c))
except (OSError, subprocess.CalledProcessError): print('   left out, no gcc here')
