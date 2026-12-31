# room.py: the twin of flat.py for three dimensions

Which sizes (s, e) of sigma and epsilon pass the first equations of the whole system <ssss>, <eeee>, <ssee>, <sese> in space (d = 3)? With d = 2 the same program works in the plane (used as a test).
Ordinary numbers, not proved: tables with 31 digits (pairs of doubles), solver with 16 digits (Clarabel).

    # Python 3.13 with numpy, scipy, mpmath and clarabel; build roomlib.so first (see "Files" below)
    import sys; sys.path.insert(0,'.'); from room import *
    F=Room(9)                                   # 75 equations; sigma the only odd, epsilon the only even scalar below 3; the rest as far as unitarity allows
    F=Room(9,G2=5.5)                            # T couples like s:e, every other spin 2 field has size >= 5.5
    F=Room(9,G2=5.5,gaps={('even',4):5.0226})   # spin 4 from 5.0226 on.  gaps: (sector 'even'/'odd', spin) -> smallest size;  G0, G0odd: smallest size of the other scalars
    F.prepare(.5,1.2,14)                        # optional, 10 to 30 s: odd blocks prepared for .5 <= e-s <= 1.2; then a table costs .02 s instead of 1 to 2 s
    d=F.ask(s,e)                                # distance of the identity from the cone; < 1e-9 = allowed
    d=F.ask(s,e,rounds=4,goal=3e-9)             # with new fields between the grid points (needed close to the edge of the island)
    d,g=F.slope(s,e)                            # distance and gradient (envelope theorem)
    (s,e),d,path=hunt(F)                        # from a blind start into the island (descent with memory): 9 starts of 9 in space hit after 10 to 29 tests with 75 equations; in the plane it often sticks far out in the valley: start again
    F.fields()                                  # sizes and strengths of the last nearest combination
    V,Q,one=F.vectors(s,e,E,O)                  # contributions of single fields (strength 1); one + sum = 0 for a solution
    Room(9,d=2,ref=(.125,1.),G0=2.,G2=4.)       # the plane, same numbers as Flat(9,G2=4.)

L = 7, 9, 11, 13: 50, 75, 105, 140 equations. One question costs about .2 to .5 s (L=7), .3 to 1 s (L=9; up to 3 s in the flat valley next to the island); L=11 was not timed.
Files: room.py, room.c, flat_copy.c (copy of plane/flat.c), roomlib.so (gcc -O3 -march=native -shared -fPIC -o roomlib.so room.c -lquadmath -lm; needs AVX-512).
Method: recursion (4) of the paper "Convergence of the numerical conformal bootstrap II: islands of several scalars" gives the layers of a block; all derivatives at the middle point are sums over the layers of E^p g_q(j), p + 2q <= L; a fixed table of fractions turns them into Taylor coefficients.

Checks (test_room.py; the second program for the Taylor coefficients is not in this package):
- plane: rows equal to the closed formulas of flat.py, difference 1e-16 (even blocks, G^(b,b), G^(-b,b), spins up to 100).
- space: Taylor coefficients equal to a second program (means of powers, doubles), 1e-13.
- generalized free fields in all four equations: |identity| .65 (plane), 1.12 (space), rest 4e-14 and 2e-13. This tests both odd blocks, all signs and the coupling of the equations.
- 38 published fields of the magnet in <ssss> (21 equations): |identity| .43, rest 3.8e-5, expected from their errors 2.4e-5.
- distance: equal to flat.py's solver with all fields at once in 5 digits; gradient equal to differences in 4 digits.
