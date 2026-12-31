WITH FREE BONDS, THE ISING MAGNET IN SPACE IS AS HARD AS THE PERMANENT
Viet Dang, Dresden, 28 December 2026

permanent_paper_2026-12-28_1526.pdf   the paper, 9 pages
permanent_paper_2026-12-28_1526.tex   its LaTeX source; it needs figures/fig_gadget.pdf
figures/       the figure (the triangle, a chain, one vertex, the wiring in two layers)
lean/          the proof for Lean 4 of the local part (Gadget.lean) with its own README.txt
programs/      check.py       repeats every exact check of the paper: python3 check.py (standard Python only, exact
                              fractions, about one minute)
               check_out.txt  its output
techniques.txt the 28 techniques of the repository github.com/anthropics/formal-math (commit 6bb031d7), each in one
               sentence with its place there, and a ranked judgement of what each could do for the 44 open problems
               of the three-dimensional Ising magnet ("does not help" is a valid entry)

WHAT IS PROVED (without any assumption)
Give every bond e of the lattice its own variable v_e = tanh K_e. The high-temperature expansion turns the partition
function into a polynomial EG in these variables (sum over the sets of bonds with even degree at every atom).
For every m and every L >= 96 m^2 + 16, the permanent of an m x m matrix is obtained from EG of the slab L x L x 2
(and so of the cube L x L x L) by putting the matrix entries into m^2 bonds and one of eight constants
(0, 1, -1, 1/2, -1/4, 5/2, 25/4, (16/15)^(8 m^2) - 1) into all others. This holds over every field of characteristic
0 or at least 7. So these lattice polynomials are VNP-complete in Valiant's sense. The tool is a triangle of bonds
with the strengths 1/2, 1/2, -1/4 that allows the patterns 000, 011, 101 at its corners and forbids 110.

WHAT FOLLOWS ONLY IF VP != VNP (Valiant's conjecture)
No arithmetic circuit, determinant, Pfaffian or sum of polynomially many Pfaffians of polynomial size computes EG of
the slab or the cube (not even as a limit, under the stronger form of the conjecture); one layer has such a Pfaffian.
A proof of VP != VNP with the bound m^(c (log m)^(1/3)) was posted on 23 November 2026 in github.com/anthropics/
formal-math; it was found and written by an AI model of Anthropic and checked by Lean and a second kernel according
to its README; no human mathematician has checked it, as far as we found, and we did not run it. If it is right, every
circuit for the cube needs more than 2^((c' + o(1)) (log L)^(4/3)) gates.

WHAT IS CHECKED
By exact computation (programs/check.py): the triangle, the chain graph for m = 1, 2, 3, the exact projection for
m = 1, 2, 3, the wiring and EG of the slab itself for m = 1, 2 (up to 23 738 atoms), the version with physical bonds
(|v| <= 1/2 at a point) for m = 1, 2.
By Lean (lean/Gadget.lean): the triangle, the chains of every length and one vertex. Not by Lean: the step from the
vertices to the permanent, the projection, the wiring, the membership in VNP and the theorems.

WHAT WAS KNOWN BEFORE
The permanent is VNP-complete (Valiant 1979). Briquel and Koiran (2009) showed VNP-hardness of a very close parity
polynomial on 0/1 matrices under weaker reductions; de Rugy-Altherre (2012) the cut enumerator of the complete graph
with non-symmetric variables. Ground states of spin glasses in space are NP-hard (Barahona 1982, Istrail 2000). The
paper says what is new: the explicit projection onto fixed lattice boxes and its consequences.

WHAT IS NOT PROVED
Nothing follows for the ordinary magnet with equal bonds, for its critical temperature or for its exponents. The plane
in a magnetic field is open. The claimed lower bound has no explicit constants, so it covers no concrete box.
No human expert has checked the paper yet.

Made with Claude, an AI model by Anthropic.
