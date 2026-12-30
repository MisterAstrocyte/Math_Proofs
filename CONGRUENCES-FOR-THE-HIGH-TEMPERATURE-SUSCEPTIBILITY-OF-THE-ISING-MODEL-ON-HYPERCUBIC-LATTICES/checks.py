"""Checks for the paper "Congruences for the high-temperature susceptibility of the Ising model on hypercubic lattices".

Part 1 tests both theorems on the coefficients chi_n(d), n = 1..20, that Butera and Pernici published
as polynomials in q = 2d (Phys. Rev. E 86, 011139 (2012), Table I, arXiv:1209.3592), for d = 2..200.
Part 2 tests the finite-domain version straight from the definition, on the ball |x|_1 <= 2 for d = 2..10.
Needs Python 3.8 or later and nothing else. Running time: under a minute.
"""
from fractions import Fraction
from itertools import product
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


if __name__ == "__main__":
    part1()
    part2()
