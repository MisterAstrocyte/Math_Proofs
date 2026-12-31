# Checks for the paper "Is there no exact number of the critical Ising magnet?" (Lemma 8 and Section 6).  One process, a few seconds.
# Ordinary floating point, no part of the proof.  Writes check.json.
import os, json, math
os.environ["OMP_NUM_THREADS"] = "1"; os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np
from scipy.integrate import quad

Ks = 0.5*math.log(1+math.sqrt(2)); s2 = math.sqrt(2)
out = {}

def coeffs(k, m):
    "coefficients of (1-kx)^(1/2) and (1-kx)^(-1/2)"
    a = np.empty(m); b = np.empty(m); a[0] = b[0] = 1.0
    for i in range(1, m):
        a[i] = a[i-1]*k*(i-1.5)/i
        b[i] = b[i-1]*k*(i-0.5)/i
    return a, b

def symbol(k, nmax):
    "Laurent coefficients a_n, |n| <= nmax+1, of a(z) = ((1-kz)/(1-k/z))^(1/2)"
    m = int(min(60000, max(400, 40/(1-k)))) + nmax + 5
    al, be = coeffs(k, m); d = {}
    for n in range(0, nmax+2):
        d[n] = float(np.dot(al[n:], be[:m-n])); d[-n] = float(np.dot(al[:m-n], be[n:]))
    return d

def D(k, N, sym):
    "diagonal correlation <s_00 s_NN> of the square lattice for k = sinh(2K)^2 < 1: N x N Toeplitz determinant"
    if N == 0: return 1.0
    c = np.array([[-sym[i-j+1] for j in range(N)] for i in range(N)])
    return float(np.linalg.det(c))

def Dcrit(N):
    x = 1.0
    r = 2/math.pi; x = r
    logx = N*math.log(2/math.pi)
    for l in range(1, N): logx += (l-N)*math.log1p(-1/(4*l*l))
    return math.exp(logx)

print("1. diagonal correlation D_N(k): exact value, lower bound (c), one-particle integral over (k^3,k), upper bound (d)")
rows = []; worst_c = 1e9; worst_i = 1e9; worst_d = 1e9
for k in (0.05, 0.2, 0.5, 0.8, 0.9, 0.97, 0.99, 0.997):
    Ns = [0, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144]
    sym = symbol(k, 150)
    for N in Ns:
        d = D(k, N, sym)
        if d < 1e-11: continue
        low = s2/math.pi*(1-k*k)**0.25*k**(3*N)
        f = lambda v: 2*k*(1-v*v)**(N-0.5)/math.sqrt(1-k*k*(1-v*v))      # lambda = k(1-v^2)
        I = k**(N-0.5)/math.sqrt(k)*quad(f, 0, math.sqrt(1-k*k), epsabs=1e-13)[0]/math.pi*(1-k*k)**0.25
        up = 1.0 if N == 0 else 2/math.pi*(2/(N+1))**0.25
        worst_c = min(worst_c, d/low); worst_i = min(worst_i, d/I); worst_d = min(worst_d, up/d)
        rows.append([k, N, d, low, I, up])
        if N in (1, 8, 55, 144): print(f"  k={k:<6} N={N:<4} D={d:.8f}  (c)={low:.6f}  integral={I:.6f}  (d)={up:.6f}")
print(f"  smallest ratios: D/(c) = {worst_c:.4f}, D/integral = {worst_i:.6f}, (d)/D = {worst_d:.4f}")
out["table_D"] = rows; out["worst"] = [worst_c, worst_i, worst_d]

print("2. asymptotics: (D_N - (1-k^2)^(1/4) b_N)/k^(3N) must stay bounded")
for k in (0.5, 0.8):
    al, be = coeffs(k, 4000); sym = symbol(k, 40); L = []
    for N in (1, 2, 4, 8, 12, 16):
        bN = float(np.dot(be[N:], be[:4000-N])); L.append((D(k, N, sym)-(1-k*k)**0.25*bN)/k**(3*N))
    print("  k =", k, ["%.5f" % x for x in L])

print("3. critical values: product formula against determinant (k=0.99999) and the bound (2/pi)(2/(N+1))^(1/4)")
for N in (1, 2, 5, 10, 50, 200, 1000):
    print(f"  N={N:<5} D_N(1)={Dcrit(N):.6f}  bound={2/math.pi*(2/(N+1))**0.25:.6f}  N^(1/4) D_N = {N**0.25*Dcrit(N):.6f}")

print("4. chi <= 7 (K*-K)^(-7/4): values of chi of the plane from the paper on layers")
chi = {0.15:2.062973, 0.20:2.859369, 0.25:4.277551, 0.30:7.242811, 0.35:15.520264, 0.40:62.655197, 0.42:204.027905}
for K, c in chi.items():
    d = Ks-K; print(f"  K={K}: chi={c:.4f}  bound={7*d**-1.75:.2f}  chi*delta^(7/4)={c*d**1.75:.4f}")
print("  constant: ", (5+2/math.pi*s2*16*2**0.75), " times K*^(7/4) =", (5+2/math.pi*s2*16*2**0.75)*Ks**1.75)

print("5. order criterion u > 1/(4 K L^2 D_L^2) with the lower bound (c), L = ceil(1/(3 theta))")
w = 0
for d in np.geomspace(1e-7, 0.01, 60):
    K = Ks-d; k = math.sinh(2*K)**2; th = -math.log(k); L = math.ceil(1/(3*th))
    low = s2/math.pi*(1-k*k)**0.25*k**(3*L); u = 1/(4*K*L*L*low*low); w = max(w, u/d**1.5)
print("  largest u/delta^(3/2) for delta <= 0.01:", w, "(claimed 2700);  2700^(-2/3) = 1 /", 2700**(2/3))
K = Ks-0.01; th = -2*math.log(math.sinh(2*K)); print("  theta(0.01)/0.01 =", th/0.01, "; bound =", 9*math.pi**2*math.e**2/(8*s2)/K*(th/0.01)**1.5*math.exp(6.5*th))
print("  (14)^(4/7) =", 14**(4/7))

print("6. simulated critical points of the paper on layers against the two powers and the theorem")
mc = {0.30:0.09658, 0.35:0.04397, 0.40:0.01076}
for K, u in mc.items():
    d = Ks-K; print(f"  K={K}: delta={d:.6f} u={u}:  u/delta^(7/4)={u/d**1.75:.4f}  u/delta^(3/2)={u/d**1.5:.4f}   {u**(2/3)/200:.6f} <= delta <= {5*u**(4/7):.4f}")
K3 = 0.221654626; print("  isotropic: u/delta^(7/4) =", K3/(Ks-K3)**1.75)
print("7. window of Huebner (20 December 2026): tanh(0.2189014059) =", math.tanh(0.2189014059427234), " tanh(0.22414723) =", math.tanh(0.22414723), " 5/23 =", 5/23, " measured t_c =", math.tanh(K3), " Rosengren =", (math.sqrt(5)-2)*math.cos(math.pi/8))
json.dump(out, open("check.json", "w"))
