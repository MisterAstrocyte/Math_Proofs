What can be proved about the three-dimensional Ising model? Theorems for a list of open problems
Viet Dang, 27 December 2026. Made with Claude, an AI model by Anthropic. Not refereed.

ising_theorems.pdf, .tex    the paper; the .tex file needs the folder figures
lean/                       the proofs for Lean 4 (see lean/README.txt)
programs/check_theorems.py  repeats the numbers of the paper, about one minute; needs numpy and sympy (its output: check_output.txt)
programs/cube5.c, cube4.c   the polynomials of the cubes with 125 and 64 atoms (results: cube5.txt, cube4_field.txt)
programs/wall.c             the couplings below a block of free atoms at one K (result for 5 x 5 x 2 at K = 0.43932: wall_bonds.txt)
programs/wall_nodes.c, wall_interval.c
                            the same at the 17 points of wall_nodes.txt, and the proof that all couplings are positive between them
ising_twin.pdf              reference [10] of the paper
solvable_neighbour.pdf      reference [42] of the paper
