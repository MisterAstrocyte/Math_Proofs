# Figure 1 of "Is there no exact number of the critical Ising magnet?": the edge of the critical surface.
# Start in this folder: python3 figure.py            writes edge.pdf
import math
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

KS = 0.5*math.log(1+math.sqrt(2))                       # critical coupling of one plane

# measured critical points: (coupling K in the planes, coupling u between the planes)
LAYERS = [(0.30, 0.09658), (0.35, 0.04397), (0.40, 0.01076)]   # our simulations, paper on layers (28 December 2026)
CUBE = 0.221654626                                             # equal bonds, Ferrenberg, Xu, Landau 2018


def root(f, lo, hi):
    "zero of a growing function by halving"
    for _ in range(200):
        mid = 0.5*(lo+hi)
        if f(mid) < 0: lo = mid
        else: hi = mid
    return 0.5*(lo+hi)


def zhang(u):
    "distance x = K_* - K for sinh 2K sinh 2(K'+K''+K'K''/K) = 1 with K = K' and K'' = u (Zhang 2007)"
    # with S = sinh 2K_* = 1 and C = cosh 2K_* = sqrt 2, sinh(2K_*-y) - 1 = 2 sinh(-y/2) cosh(2K_* - y/2) keeps all digits for small y
    sm = lambda y: 2*math.sinh(y/2)*math.cosh(2*KS+y/2)       # sinh(2K_*+y) - 1
    return root(lambda x: -(sm(-2*x)+sm(-2*x+4*u)+sm(-2*x)*sm(-2*x+4*u)), 0.0, KS)


def triangle(u):
    "the same for sinh 2K1 sinh 2K2 + sinh 2K2 sinh 2K3 + sinh 2K3 sinh 2K1 = 1 with K1 = K2 = K, K3 = u (right for the triangular lattice)"
    sm = lambda y: 2*math.sinh(y/2)*math.cosh(2*KS+y/2)
    return root(lambda x: -(sm(-2*x)*(2+sm(-2*x))+2*(1+sm(-2*x))*math.sinh(2*u)), 0.0, KS)


def make(width=5.6, height=3.7, sizes=(9, 8, 7)):
    u = np.logspace(-10, 0, 401)
    lo, hi = u**(2/3)/200, 5*u**(4/7)
    amp = (KS-LAYERS[-1][0])/LAYERS[-1][1]**(4/7)       # factor of the power 4/7 through the smallest measured point
    fig, ax = plt.subplots(figsize=(width, height))
    ax.fill_between(u, lo, hi, color="#C9DDF0", lw=0, zorder=1)
    ax.plot(u, lo, color="#5B86B3", lw=0.8, zorder=2); ax.plot(u, hi, color="#5B86B3", lw=0.8, zorder=2)
    ax.plot(u, amp*u**(4/7), color="#1F3B5C", lw=1.4, zorder=3)
    z = np.array([zhang(x) for x in u]); t = np.array([triangle(x) for x in u])
    ax.plot(u, z, color="#B0481E", lw=1.4, ls=(0, (5, 2)), zorder=4)
    ax.plot(u, t, color="#8A6A00", lw=1.2, ls=(0, (1.2, 1.6)), zorder=4)
    ax.plot([p[1] for p in LAYERS], [KS-p[0] for p in LAYERS], "o", ms=5, color="#1F3B5C", mec="white", mew=0.6, zorder=6)
    ax.plot([CUBE], [KS-CUBE], "s", ms=5, color="#1F3B5C", mec="white", mew=0.6, zorder=6)
    ax.set_xscale("log"); ax.set_yscale("log"); ax.set_xlim(1e-10, 1.6); ax.set_ylim(3e-11, 10)
    ax.set_xticks([1e-10, 1e-8, 1e-6, 1e-4, 1e-2, 1]); ax.set_yticks([1e-10, 1e-8, 1e-6, 1e-4, 1e-2, 1])
    ax.minorticks_off(); ax.grid(True, color="#E6E6E6", lw=0.5, zorder=0); ax.set_axisbelow(True)
    ax.set_xlabel("coupling $u$ between the planes", fontsize=sizes[0]); ax.set_ylabel(r"distance $K_*-K_c(u)$ from a single plane", fontsize=sizes[0])
    ax.tick_params(labelsize=sizes[2]); [ax.spines[s].set_visible(False) for s in ("top", "right")]
    ax.text(1.7e-10, 7e-8, "proved window", color="#33587F", fontsize=sizes[1], ha="left", va="bottom")
    ax.annotate("power 4/7", xy=(2e-5, amp*(2e-5)**(4/7)), xytext=(1.2e-6, 6e-2), color="#1F3B5C", fontsize=sizes[1], ha="center", va="bottom",
                arrowprops=dict(arrowstyle="-", color="#1F3B5C", lw=0.6, shrinkA=1, shrinkB=1))
    ax.annotate("measured", xy=(LAYERS[1][1], KS-LAYERS[1][0]), xytext=(1.6e-3, 1.6), color="#1F3B5C", fontsize=sizes[1], ha="center", va="bottom",
                arrowprops=dict(arrowstyle="-", color="#1F3B5C", lw=0.6, shrinkA=1, shrinkB=3))
    ax.text(3.2e-6, 2.2e-8, "Zhang 2007 (dashed) and\nthe triangular formula (dotted):\nregular at the edge, slope 1", color="#8C3714", fontsize=sizes[1], ha="left", va="center", linespacing=1.25)
    return fig, ax, dict(u=u, zhang=z, triangle=t, amp=amp)


if __name__ == "__main__":
    plt.rcParams.update({"font.family": "DejaVu Sans", "pdf.fonttype": 42, "axes.linewidth": 0.8})
    fig, ax, d = make()
    fig.tight_layout(); fig.savefig("edge.pdf")
    u = d["u"]; cross = [u[i] for i in range(len(u)-1) if (d["zhang"][i]-u[i]**(2/3)/200)*(d["zhang"][i+1]-u[i+1]**(2/3)/200) < 0]
    print("factor of the power 4/7: %.4f" % d["amp"])
    print("Zhang's formula leaves the proved window below u = %.2e" % root(lambda x: zhang(x)-x**(2/3)/200, 1e-9, 1e-5))
    print("triangular formula leaves it below u = %.2e" % root(lambda x: triangle(x)-x**(2/3)/200, 1e-9, 1e-5))
    for K, x in LAYERS+[(CUBE, CUBE)]:
        print("u = %.6f: measured distance %.6f, Zhang %.6f, triangular formula %.6f, window %.6f to %.4f" % (x, KS-K, zhang(x), triangle(x), x**(2/3)/200, 5*x**(4/7)))
