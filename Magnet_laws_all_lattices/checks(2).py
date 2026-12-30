"""Checks for the paper "Congruences for the high-temperature susceptibility of the Ising model".
Viet Dang, Dresden, Germany, 27 December 2026.

Part 1 tests both theorems on the coefficients chi_n(d), n = 1..20, that Butera and Pernici published
as polynomials in q = 2d (Phys. Rev. E 86, 011139 (2012), Table I, arXiv:1209.3592), for d = 2..200.
Part 2 tests the finite-domain version straight from the definition, on the ball |x|_1 <= 2 for d = 2..10.
Part 3 tests the laws for other lattices on published coefficients (OEIS, numbers in the table below).
Part 4 tests the theorem on fixed graphs on random graphs with a symmetry group, by counting all sets of bonds.
Needs Python 3.8 or later and nothing else. Running time: under a minute.
"""
import random
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial, gcd

# coefficients of q^1, q^2, ..., q^n
TABLE = {
  1: "1",
  2: "-1 1",
  3: "1 -2 1",
  4: "1 2 -3 1",
  5: "-3 2 4 -4 1",
  6: "-23 12 -2 7 -5 1",
  7: "61 -88 33 -8 11 -6 1",
  8: "813 -652 77 33 -17 16 -7 1",
  9: "-6145/3 10594/3 -5576/3 782/3 41 -30 22 -8 1",
  10: "-45837 141125/3 -41404/3 1132/3 595/3 60 -48 29 -9 1",
  11: "105297 -628610/3 140651 -112408/3 2791 128 94 -72 37 -10 1",
  12: "3721963 -13319981/3 5431963/3 -788360/3 -4413 7411/3 110/3 148 -103 46 -11 1",
  13: "-7921783 52372552/3 -13659106 4828108 -2268283/3 90088/3 6760/3 -278/3 228 -142 56 -12 1",
  14: "-414746143 1643435774/3 -269431329 179124608/3 -14257841/3 -633892/3 80084/3 2163 -282 341 -190 67 -13 1",
  15: "2545796651/3 -9973026754/5 5176873061/3 -2167816142/3 468273229/3 -78796706/5 347769 23674 6724/3 -1678/3 495 -248 79 -14 1",
  16: "61362596609 -436050363522/5 727440333881/15 -40303287247/3 1842802906 -1222190629/15 -29340047/5 951902/3 62404/3 7663/3 -2879/3 699 -317 92 -15 1",
  17: "-124150140027 1518632487582/5 -1406657809016/5 658765700268/5 -103041998423/3 24837980998/5 -1721035544/5 62822606/15 872213/3 53594/3 3198 -1526 963 -398 106 -16 1",
  18: "-35100413743831/3 791246681603369/45 -160125507535387/15 153498549866917/45 -9120432843283/15 2490068122951/45 -18614162023/15 -6630346477/45 58164043/15 803611/3 14580 12916/3 -6931/3 1298 -492 121 -17 1",
  19: "23668071765201 -893908363283714/15 870753648372433/15 -441756642770324/15 26108335469563/3 -7738214717002/5 797131628934/5 -119093401726/15 155233339/3 10791224/3 746245/3 31678/3 18163/3 -10124/3 1716 -600 137 -18 1",
  20: "2798133827599029 -65971006971414364/15 2855597663272273 -9089741189180104/9 1059691462407483/5 -1179114186108353/45 8227897945731/5 -109608216238/9 -18335572678/5 48537033 50129237/15 701276/3 15815/3 8677 -4792 2230 -723 154 -19 1"
}
POLY = {n: [Fraction(c) for c in s.split()] for n, s in TABLE.items()}


def v2(x):
    return (x & -x).bit_length() - 1


def chi(n, d):
    value = sum(c * (2 * d) ** (k + 1) for k, c in enumerate(POLY[n]))
    assert value.denominator == 1
    return int(value)


def part1():
    pairs = 0
    for d in range(2, 201):
        modulus = 4 * 2 ** v2(d * (d - 1))
        odd = d >> v2(d)
        g = 0
        for n in range(1, 21):
            x = chi(n, d)
            assert (x - 2 * d) % modulus == 0          # Theorem 1
            assert n * x % (2 * d) == 0                # Theorem 2
            if gcd(n, odd) == 1:
                assert (x - 2 * d) % (modulus * odd) == 0  # Corollary 3
            g = gcd(g, x - 2 * d)
            pairs += 1
        assert v2(g) == v2(modulus)                    # no higher power of two works
    print("part 1:", pairs, "pairs (d, n), no exception")


def mul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return r


def power(b, k):
    r = [1]
    for _ in range(k):
        r = mul(r, b)
    return r


def add(a, b, c=1):
    a = a + [0] * (len(b) - len(a))
    for i, x in enumerate(b):
        a[i] += c * x
    return a


def ball(d):
    """Z_r for r = 0, e1, 2 e1, e1 + e2 on the ball |x|_1 <= 2, as lists of coefficients of v^n.

    The spin at 0 is +1. The spins at distance 2 are summed by hand: the site e_a + e_b joins its two
    neighbours with the factor 1 + v^2 s s', the site 2 e_a gives the factor 1. The 2d spins at
    distance 1 are summed by the number of axes with the spins ++, --, +- and -+.
    """
    z0, z1, z2, z11 = [0], [0], [0], [0]
    for a, b, a2, b2 in product((1, -1), repeat=4):    # spins at e1, -e1, e2, -e2
        for pp in range(d - 1):
            for mm in range(d - 1 - pp):
                pm = d - 2 - pp - mm
                mult = factorial(d - 2) // (factorial(pp) * factorial(mm) * factorial(pm)) * 2 ** pm
                plus = 2 * pp + pm + [a, b, a2, b2].count(1)
                minus = 2 * d - plus
                opposite_equal = pp + mm + (a == b) + (a2 == b2)
                equal = comb(plus, 2) + comb(minus, 2) - opposite_equal
                unequal = plus * minus - (d - opposite_equal)
                base = mul(power([1, 1], plus), power([1, -1], minus))
                rest = power([1, 0, -1], unequal)
                w = mul(mul(base, power([1, 0, 1], equal)), rest)
                z0 = add(z0, w, mult)
                z1 = add(z1, w, mult * a)
                z2 = add(z2, [0] + w, mult * a)
                if a == a2:
                    z11 = add(z11, [0] + mul(mul(base, power([1, 0, 1], equal - 1)), rest), 2 * a * mult)
    norm = 4 ** d
    assert all(x % norm == 0 for z in (z0, z1, z2, z11) for x in z)
    return [[x // norm for x in z] for z in (z0, z1, z2, z11)]


def part2():
    for d in range(2, 11):
        z0, z1, z2, z11 = ball(d)
        modulus = 4 * 2 ** v2(d * (d - 1))
        total = add(add(add(z0[:], z1, 2 * d), z2, 2 * d), z11, 4 * comb(d, 2))
        right = add(add(z0[:], [0] + z0, 2 * d), [0, 0] + z0, 2 * d)
        diff = add(total[:], right, -1)
        assert all(x % modulus == 0 for x in diff)                             # Theorem 4, first part
        assert all(n * x % (2 * d) == 0 for n, x in enumerate(total))          # Theorem 4, second part
        assert all(x % (2 * 2 ** v2(d - 1)) == 0 for x in add(z1[:], [0] + z0, -1))      # Lemma 6, m = 1
        assert all(x % (2 * 2 ** v2(d - 1)) == 0 for x in add(z2[:], [0, 0] + z0, -1))   # Lemma 6, m = 2
        assert all(x % 2 == 0 for x in z11)                                    # Lemma 7
        g = 0
        for x in diff:
            g = gcd(g, x)
        print("part 2: d = %d, modulus %d, largest power of two that works: %d" % (d, modulus, 2 ** v2(g)))


# chi_1, chi_2, ...
SERIES = {
  "square": ("A002906", "4 12 36 100 276 740 1972 5172 13492 34876 89764 229628 585508 1486308 3763460 9497380 23918708 60080156 150660388 377009364 942106116 2350157268 5855734740 14569318492 36212402548 89896870204"),
  "simple cubic": ("A002913", "6 30 150 726 3510 16710 79494 375174 1769686 8306862 38975286 182265822 852063558 3973784886 18527532310 86228667894 401225368086 1864308847838 8660961643254 40190947325670 186475398518726 864404776466406 4006394107568934"),
  "body-centred cubic": ("A002914", "8 56 392 2648 17864 118760 789032 5201048 34268104 224679864 1472595144 9619740648 62823141192 409297617672 2665987056200 17333875251192 112680746646856 731466943653464 4747546469665832 30779106675700312 199518218638233896 1292141318087690824 8367300424426139624 54141252229349325768 350288350314921653160"),
  "face-centred cubic": ("A002921", "12 132 1404 14652 151116 1546332 15734460 159425580 1609987708 16215457188 162961837500 1634743178420 16373484437340 163778159931180 1636328839130860"),
  "triangular": ("A002920", "6 30 138 606 2586 10818 44574 181542 732678 2935218 11687202 46296210 182588850 717395262 2809372302 10969820358 42724062966 166015496838 643768299018 2491738141314 9628130289018 37146098272266 143110933254702 550643544948090"),
  "honeycomb": ("A002910", "3 6 12 24 48 90 168 318 600 1098 2004 3696 6792 12270 22140 40224 72888 130650 234012 421176 756624 1348998 2403840 4299018 7677840 13635630 24206220 43092888 76635984 135698970 240199320 426144654 755420328 1334488074"),
  "diamond": ("A003119", "4 12 36 108 324 948 2772 8076 23508 67980 196548 566820 1633956 4697412 13501492 38742652 111146820 318390684 911904996 2608952940 7463042916 21328259716"),
}


def part3():
    x = {k: [int(t) for t in s.split()] for k, (_, s) in SERIES.items()}
    sq, sc, bcc, fcc = (x[k] for k in ("square", "simple cubic", "body-centred cubic", "face-centred cubic"))
    assert all(c % 8 == 4 for c in sq) and all(c % 8 == 6 for c in sc)
    assert all(c % 16 == 8 for c in bcc)                                       # Theorem 13 (1)
    assert all(c % 8 == 4 for c in fcc) and all(c % 8 == 4 for c in x["diamond"])   # Theorem 13 (2), (4)
    assert all(c % 12 == 6 for c in x["triangular"])                           # Corollary 14 (i)
    assert all(c % 6 == 0 for c in x["honeycomb"][1:])                         # Corollary 14 (ii)
    assert all(n * c % 12 == 0 for n, c in enumerate(fcc, 1))                  # Corollary 14 (iii)
    assert all(c % 24 == 12 for n, c in enumerate(fcc, 1) if n % 3)
    assert all((a + 3 * b + 14) % 16 == 0 for a, b in zip(sc, sq))             # Corollary 15
    assert all((a + 2 * b) % 16 == 0 for a, b in zip(bcc, sq))
    assert all((a + 3 * b + 8) % 16 == 0 for a, b in zip(fcc, sq))
    print("part 3:", ", ".join("%s %d" % (k, len(v)) for k, v in x.items()), "coefficients, no exception")


def series(sites, bonds, top):
    """chi_0 ... chi_top of a finite graph with the marked site 0, by counting all sets of bonds."""
    bit = {s: 1 << i for i, s in enumerate(sites)}
    count = {0: [1] + [0] * top}                       # set of odd sites -> number of sets with n bonds
    for a, b in bonds:
        new = {k: p[:] for k, p in count.items()}
        for k, p in count.items():
            t = new.setdefault(k ^ bit[a] ^ bit[b], [0] * (top + 1))
            for i in range(top):
                t[i + 1] += p[i]
        count = new
    closed = count[0]
    total = closed[:]
    for s in sites:
        if s != 0 and bit[0] ^ bit[s] in count:
            total = [u + w for u, w in zip(total, count[bit[0] ^ bit[s]])]
    out = []
    for n in range(top + 1):
        out.append(total[n] - sum(out[k] * closed[n - k] for k in range(n)))
    return out


def group(cycles, size):
    """All products of the given permutations of 0 ... size-1, each written as a list of cycles."""
    gens = []
    for cyc in cycles:
        p = list(range(size))
        for c in cyc:
            for i, s in enumerate(c):
                p[s] = c[(i + 1) % len(c)]
        gens.append(tuple(p))
    seen = {tuple(range(size))}
    todo = list(seen)
    while todo:
        g = todo.pop()
        for h in gens:
            k = tuple(h[i] for i in g)
            if k not in seen:
                seen.add(k)
                todo.append(k)
    return sorted(seen)


def sign(g, orbit):
    s, done = 1, set()
    for i in orbit:
        length = 0
        while i not in done:
            done.add(i)
            i = g[i]
            length += 1
        if length:
            s *= (-1) ** (length - 1)
    return s


GROUPS = {
  "order 2": (9, [[(1, 2), (3, 4), (5, 6)]]),
  "order 4, not cyclic": (11, [[(1, 2), (3, 4), (7, 8)], [(1, 3), (2, 4), (5, 6)]]),
  "order 4, cyclic": (10, [[(1, 2, 3, 4), (5, 6), (7, 8)]]),
  "symmetries of a square": (11, [[(1, 2, 3, 4), (5, 6, 7, 8)], [(1, 3), (5, 6), (7, 8), (9, 10)]]),
  "three commuting mirrors": (12, [[(1, 2), (3, 4)], [(5, 6), (3, 4)], [(7, 8), (1, 2), (9, 10)]]),
  "quaternion group": (9, [[(1, 2, 3, 4), (5, 6, 7, 8)], [(1, 5, 3, 7), (2, 8, 4, 6)]]),
}


def part4():
    rng = random.Random(5)
    for name, (size, cycles) in GROUPS.items():
        g_all = group(cycles, size)
        orbits = sorted({tuple(sorted({g[s] for g in g_all})) for s in range(size)})
        graphs = tests = 0
        while graphs < 20:
            pairs = list(combinations(range(size), 2))
            rng.shuffle(pairs)
            bonds = set()
            for a, b in pairs:                         # add whole orbits of bonds, at most 20 bonds
                new = {tuple(sorted((g[a], g[b]))) for g in g_all}
                if len(bonds | new) <= 20:
                    bonds |= new
            if not any(0 in b for b in bonds):
                continue
            graphs += 1
            chi_g = {g: series([s for s in range(size) if g[s] == s],
                               [(a, b) for a, b in bonds if g[a] == a and g[b] == b], 8) for g in g_all}
            for orbit in [()] + orbits:                # the signs of g on one orbit are a homomorphism to +1, -1
                for n in range(1, 9):
                    assert sum(sign(g, orbit) * chi_g[g][n] for g in g_all) % len(g_all) == 0   # Theorem 10
                    tests += 1
        print("part 4: %s, %d elements: %d graphs, %d congruences, no exception" % (name, len(g_all), graphs, tests))


if __name__ == "__main__":
    part1()
    part2()
    part3()
    part4()
