# LUCK: finding the magnet's point by chance (31 December 2026)
Labels: PROVED, COMPUTED (ordinary numbers), SEARCHED (real tests of single points), SIMULATED (walkers on a stored map), QUOTED, FAILED, OPEN. Nothing here is proved except one line in 6. No new value of the magnet.
Point = (s,e) = sizes of sigma and epsilon. A test = distance d of the identity from the cone of the allowed fields; a hit = d < 3e-9. L = 7, 9, 11, 13 are 50, 75, 105, 140 equations.

## 0. room.py, the twin of flat.py for three dimensions  COMPUTED
README_room.md has the use and all checks: plane rows equal to flat.py (1e-16), free fields solve all four equations (rest 2e-13), 38 published fields in <ssss> (rest 3.8e-5, their errors give 2.4e-5), gradient equal to differences (4 digits). A test costs .2 to 1 s (L = 9).
**With 75 equations the region in space is already a small bent strip** (T couples like s:e, other spin 2 fields >= 5.5, spin 4 >= 5.0226, sigma and epsilon the only scalars below 3; stripes.py, SEARCHED at 9 values of s):
s .5172: e 1.3995-1.4011 | .5176: 1.4029-1.4064 | .518149: 1.4075-1.4132 | .5190: 1.4142-1.4208 | .5200: 1.4222-1.4261 | .5207: 1.4278-1.4292 | .5212: nothing (smallest d 9e-8). The left tip below .5172 was not followed; nine blind hunts from the whole box (part 3) found no other region. Ordinary numbers, fields between grid points added only where the functional was smallest.

## 1. Darts  COMPUTED (plane: darts.py from the stored maps; space: stripes)
| | equations | share of the box | darts for one hit |
|---|---|---|---|
| plane, no gap | 50 / 75 / 105 | .61 / .42 / .32 | 1.6 / 2.4 / 3.2 |
| plane, gap 4 behind T | 75 / 105 / 140 | 2.1e-4 / 4.0e-6 / 2.4e-7 | 4 700 / 253 000 / 4 200 000 |
| space, lists of part 0 | 75 | 2.3e-4 | 4 300 |
Boxes: plane .1-.23 x .6-1.35, space .5005-.6 x 1-1.7. For 50 equations the plane's island is not closed; for 140 only its four ends are known. With the gap the share falls 54 times, then 17 times per step of L (roughly L^-17 to L^-20); two steps do not tell a power from an exponential. Without the gap it falls slowly and need not go to 0.

## 2. Walkers in the plane (gap, 75 equations)  SIMULATED on a map of 581 real tests (landscape.py, walkers.py); read the check at the end
Energy ln d, blind start, 400 to 1500 walkers per setting. Tests per hit, runs given up after the best waiting time:
| walker | tests per hit |
|---|---|
| darts / blind random walk | 4 700 (outline) or 6 000 (map) / 4 000 to 6 000 (+- 30 to 70 %) |
| random steps of every scale (10^-3 ... 1), T = 0 | 422 +- 11 |
| the same with T = .05, .15, .3, .5, 1.3, 4 | 393, 399 (+- 10), 458, 578, 1 264, 3 213 |
| one step length (3 % of the box), T = 0 / .15 | 398 +- 22 / 344 +- 15 |
| **step length that learns (longer after a success, shorter after a failure), T = 0, .05, .15, .3, .5, 1, 2** | 799 +- 50, 689, 368, **317 +- 8**, 345, 419, 1 408 |
| control: compass search, no noise, no gradient | 1 133 +- 141 (only 5 % arrive without restart) |
| Levy steps with exponent .5 / 1 (best T) | 749 / 1 711 |
| parallel tempering / random restarts (best) | 1 009 / 624 |
| Langevin with gradient (best) | 812 +- 166 |
| control: steepest descent, no noise | 311 +- 32 (sticks in the narrow valley, restart after 20 tests) |
| **control: descent with memory (BFGS), no noise** | **76 +- 3** |
**Best amount of noise:** yes, there is one. For the walker whose step length learns it is T = .3 (between .15 and 1): 2.5 times fewer tests than at T = 0, 3.6 times fewer than the compass search without any noise. Reason: without noise the steps shrink on the wall of the narrow valley and the walker sticks (40 % arrive within 2000 tests at T = 0, all at T = .3). If steps of every scale are always tried, sticking is rare and noise gains only 6 % (2 to 3 errors, T chosen among nine). Above T = 1 noise costs more than it gives.
**The map flatters the hunter (check with real tests, real_check.py, plane_real_hunt.json):** three blind starts of the descent with memory in the plane, 210 real tests, 0 hits (two of the three with a shorter solver loop, 3 rounds instead of 5). All three stopped far out in the flat valley (s .17 to .20, d 7e-6 to 2e-5). From one of these starts the map hits after 31 tests, the real walker not after 80. Noise did not free it either: from the place where it stuck (s .17256, e 1.1567) 105 lucky real tests with T = .1 moved it to s .17188, e 1.1551, best d 6.7e-6 after 7.1e-6 (plane_real_luck_after_stuck.json). On the map 57 % of the starts hit. So the 76 is a number of the interpolated map, NOT confirmed; the other rows of the table were not checked with real tests at all.
**Does luck help?** Against darts: yes, 15 to 19 times fewer tests (on the map). Against searches without noise that see only the distance: yes, 2.5 to 3.6 times fewer. Against descent with memory, which also sees the gradient: on the map no, 4 times more tests; with real tests in the plane OPEN, in space no (part 3). (The gradient is counted as free; it costs two more tables, no new solution.)

## 3. Walkers in space  SEARCHED with real tests (space_walk.py), 75 equations, lists of part 0, blind start
| walker | starts | hits | tests |
|---|---|---|---|
| descent with memory, no noise | 9 | 9 | 10 18 18 20 20 24 25 27 29 (mean 21, about 15 s each) |
| luck (every scale, T = .1) | 2 | 1 | 41 hit; 233 stopped by the clock without a hit: 274 for one hit |
| darts | - | - | about 4 300 (part 1) |
Two lucky starts are too few to measure the difference (they fit the map of the plane, which is itself not confirmed); the better walker of part 2, step length that learns, was not tried in space. The hits lie at .5175 < s < .5207: walkers stop at the edge, so these places are no estimate of the magnet. hunt() in room.py does the walk.

## 4. The tail is noise  COMPUTED (tail.py, 50 equations). Calibration FAILED.
Every field except 1, sigma, epsilon, T is random: free size + shift in [-w,w], strength = free mean x (Gaussian)^2 (the Porter-Thomas law of random matrices), one noise level, fitted. Then all strengths can be integrated out exactly.
(a) Calibration first (calib.py): seven exactly known theories in the plane (m = 3.001 ... 12), true s given. The true e lies in the 68 % region 0 of 7 times, in the 95 % region 0 of 7 times, off by 3 to 27 widths, always on the same side (the model likes small e). So the cloud in space (s .5134(12), e 1.354(15), 4 widths from the published point) means nothing.
(b) Sizes given, strengths of epsilon and T predicted (pulls.py): plane, eight theories, 32 numbers: 13 within one error, 21 within two (should be 22 and 30). Error bars too small by 2.5 (ss epsilon) and 5 (T). For both magnets the numbers look good (space: ss epsilon 1.1081(25), published 1.1064; T/s^2 .3960(17), published .3962), for the other theories not, and with w = .4 space is off by 2.5 errors. So this agreement is not evidence.

## 5. Spacings  COMPUTED (spacings.py). Nothing can be said.
Ratio of neighbouring gaps (independent points .39, random matrices .53, equal steps 1). Published sizes in space: .48 +- .05 from 13 ratios, but most belong to the same three families; 4 or 5 are independent. Random corner solutions in the plane (corners.py, 50 equations): of 49 random directions only 12 gave a finite solution (31 have no finite maximum); even fields .59(7), .56(6), .51(5) for spin 0, 2, >= 4 from 51 ratios: above independent points by 2 to 3 errors, no difference to random matrices visible; but neighbouring grid points were merged, which removes small gaps, so even this is not safe. About .5 fields per length 2 and spin; one cannot compare this with the room for two fields.

## 6. The most random solution  COMPUTED (entropy.py, entropy_control.py), plane, no gap, 50 equations
PROVED (one line): the relative entropy is strictly convex, so at most one solution at fixed (s,e) is the most random one. At (1/8,1) its <ssss> strengths are close to the magnet: ss epsilon .249955 (exact .25), .32 of the way through the allowed range (magnet .37); T .94 (magnet .94). Other reference strengths change little.
It is no principle: lambda(eps,eps,eps)^2 comes out as 2.3 (exact 0) and follows the reference; for m = 3.3, 3.5, 4, 5, 7, 12 the most random value sits at .73 .76 .69 .52 .35 .18 of the range, the exact one at .80 .83 .86 .89 .91 .94. At the magnet the range is only .4 % wide, so every choice is close. 75 equations: iteration did not converge, not used.

## 7. For the gallery (folder gallery, data only)
1_two_hunters.json: paths of a lucky walker and of a hunter with memory, in the plane (T = 0, .1, 4) and in space.
2_best_noise.json: tests per hit against the temperature: too cold sticks, too hot wanders, the best is almost cold.
3_overconfident_cloud.json: seven error bars that are all too small: how a calibration unmasks a beautiful cloud.

## Known before (checked by title, one abstract read)
Metropolis walks on the logarithm of the truncated equations: Laio, Luviano Valenzuela, Serone arXiv:2206.05193 (page read, not the paper). Distance with gradient and BFGS: Navigator Function arXiv:2104.09518 (title only). Random tensors for heavy fields: arXiv:2308.03829 (title only). So the hunter of parts 2 and 3 is not a new method.
## Weak points
The walkers of part 2 run on an interpolated map that is too smooth far out in the valley: the control without noise hit there, but not with real tests (0 of 3). Only two lucky starts in space. No error control of the rounding (solver: 16 digits, 3e-9 is a convention). Steps, waiting times and T were tuned on the same map on which they are compared; walkers.py, compass.py: all rows of the table except the darts from the outline are simulations on this map.
