Ancillary files of "Certified bounds on the critical exponents and the critical coupling of the three-dimensional Ising model,
and the cubic lattice as a sum over spin structures"

Needed: Python 3 with numpy and python-flint (Arb), gcc for two programs in lattice, g++ with OpenMP for walks.

certificates   752 certificates of Theorem 1: sigma_21, sigma_36, sigma_55 (stages 1 to 3) and mixed_105, mixed_180 (stages 4 and 5).
               sigma_21_nogap: 406 certificates of Proposition 3, stage 1 without (A4): spin 2 from 3 on.
               mixed_105_nogap: the certificates of Proposition 4, sigma and epsilon together without (A4).
               mixed_180_nogap: the 842 certificates of Proposition 5, the island without (A4) with 180 equations, and 118 open boxes.
               Its functionals may change linearly in the box: alpha is a list of parts [[i, j], five lists], and the
               functional at the place (u, w) of the box, u and w from -1 to 1, is the sum of u^i w^j times the parts.
               sections: the five pieces of Ds, each with the slope of its boxes.
               box: Ds from, Ds to, De from, De to, in units of 1e-6. In mixed_105 and mixed_180 a box may be slanted:
               the last two numbers are De - slope*(Ds - 0.518).
               alpha: the coefficients of the functional as pairs (m, e), each meaning m * 2^e exactly.
               gap: 5.5 if the certificate uses the gap above the stress tensor, null if it does not.
               open: boxes that the stage does not exclude.
verify         sigma.py    verifies stages 1 to 3 in ball arithmetic   (python3 sigma.py 21)
               mixed.py    verifies stages 4 and 5 in ball arithmetic  (python3 mixed.py 180)
               cover.py    exact test that boxes and open boxes cover the start region, and what is left
               nogap.py    Propositions 3 and 4: python3 nogap.py sigma, nogap.py cover, nogap.py mixed, nogap.py mixedcover
                           Proposition 5: python3 nogap.py mixed180 (all certificates), nogap.py cover180 (the covering and the island)
               mixcertp.py, parcheck.py, fastcheck.py, sigcache.py and poscheck.cpp are used by nogap.py mixed180: the functional
               is expanded in the box in ball arithmetic, and poscheck.cpp decides whether the polynomials are positive, in doubles
               with a bound for every rounding (the bounds are explained in its comments). fastcheck.py compiles it with g++ on first use.
               sigma.py, mixed.py and nogap.py take a first and a last number, to verify a part:  python3 mixed.py 180 0 5
walks          the lower bound K_c > 0.21717, which needs no assumption
               verify.cpp  reads a certificate (sets D, targets D_b, values V) and tests every inclusion and every inequality
               sample.py   tests a random part of a certificate again; numpy only, no code in common with verify.cpp
               step.py     tests the inequality for one step on random small graphs by summing over all spins
               build.cpp   builds a family of sets; improve.cpp computes V for a family at another K
               small.bin   a certificate with 120006 sets for K_c > 0.2165
                 g++ -O3 -march=native -fopenmp -o verify verify.cpp
                 ./verify small.bin 0.2165 5 135c
                 python3 sample.py small.bin 0.2165 300 3
               The certificate for 0.21717 has 12000013 sets and 811 MB and is not included. Half an hour on two cores builds one of this size:
                 ./build 3 135c 0.2172 12000000 0.35 a.bin
                 ./improve a.bin 0.21717 b.bin 80
                 ./verify b.bin 0.21717 5 135c
               Ours was built by an earlier version of build.cpp, whose bound of the even sum Z was a little too small. This can change the choice
               of some sets, not their validity: improve and verify use the correct upper bound.
lattice        identity.py exact proof of the determinant identity behind the closed form of the symmetric term
               eight.py    counts the quadratic forms that vanish on all squares, for boxes up to 6x6x6
               arf.py      signed sum of all Pfaffians against the sum over all spin states
               gauss.py    the partition function at exp(-2K) = i
Everything runs on one ordinary computer. sigma.py and mixed.py first build their tables (minutes, up to an hour for
sigma.py 55) and then need from a few seconds to two minutes for a certificate. nogap.py mixed180 builds new tables for every
slab of Ds - De, about ten in all, and then needs about ten seconds for a certificate. A full verification takes several hours on two cores.
