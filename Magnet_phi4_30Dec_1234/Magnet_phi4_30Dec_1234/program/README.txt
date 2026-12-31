Programs of the paper "One critical behaviour for all phi^4 magnets in Dyson's hierarchical model in dimension three"
(Dang Van Viet, Dresden, Germany, viet.dang.de@gmail.com, 30 December 2026)

upper_certificate.py   python3 upper_certificate.py
                       The calculation of Proposition 18 with whole numbers: the upper magnet U is followed for 62 doublings at two inverse
                       temperatures, and the entry condition is tested. Python only, a few seconds. Lean's kernel does the same calculation
                       inside AllMagnets.lean.
region_data.json       the approximate limit law and the functional of the growing direction (from the first paper), for this program.
phi_family.py          python3 phi_family.py OUT.json
                       The critical points of Table 1 and the curves of Figure 1 (needs mpmath, about four minutes). These numbers are
                       measured, not proved. The columns: magnet, critical point, critical point times mean square, first level from which on
                       the mean of phi^2 stays within 0.02 of 0.7174, and some values of this mean.
phi_family.json        its output.
