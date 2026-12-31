TWO THIRDS: HOW MUCH THE CLUSTERS OF A MAGNET AND OF PERCOLATION CAN FLUCTUATE
Viet Dang, Dresden, 28 December 2026

clusters_paper_2026-12-28_1517.pdf   the paper, 11 pages
clusters_paper_2026-12-28_1517.tex   its LaTeX source; it needs figures/fig_two_thirds.pdf
figures/       the figure
lean/          the proof for Lean 4 (Clusters.lean and the six files it needs) with its own README.txt
programs/      check.py       repeats the numbers of the paper: python3 check.py > check_out.txt (needs numpy, a few minutes)
               zeros.py       counts the zeros on the circle: python3 zeros.py > zeros_out.txt (needs nothing else)
               sim.c          simulation of critical cubes, for the magnet and for percolation
               cubes_*.txt    its results, one line for each of 40 blocks: side, colours, and the block means of
                              X/N^2, X^2/N^4, Y/N^4, n1/N, n1^2/N^2 with N = number of atoms
               check_out.txt, zeros_out.txt   what the programs printed

WHAT IS PROVED
n1 >= n2 >= ... are the numbers of atoms in the clusters. The first three statements hold on every finite network, for the
Ising magnet at every temperature and for percolation (independent open bonds).
1. The variance of the sum of the squares n^2 is at most two thirds of the mean of the sum of the fourth powers n^4.
   Lean has checked this for both models. A sharper form is proved on paper.
2. For four atoms the probability that they are joined in pairs, or all together, is at most the sum over the three ways to
   form pairs of the products of the probabilities for the pairs, and the same for 2k atoms. For the magnet this is the
   inequality of Lebowitz (1974) and Newman (1975). For percolation the proof is new as far as we know. Lean has checked the
   case of four atoms.
3. The probability that the sum of the squares is larger than u^2 times its mean is at most 2 exp(-u^2/2). So the largest
   cluster has a tail like a bell curve. Lean has checked this for the magnet.
4. The magnet on the cubic lattice, at the critical temperature or above it: the probability that a cluster has more than
   u L^(5/2) atoms in a cube of side L is at most 2 exp(-u^2/5.74).
5. The constant two thirds is the best one. The critical magnet in six and more dimensions reaches it (this uses quoted
   theorems, one of them from a preprint).
6. Close to the critical point in three and more dimensions the list of the cluster sizes has limits along subsequences
   that are not trivial. This is a statement about compactness.

WHAT IS COMPUTED OR MEASURED
With three and with four colours instead of two the inequality in 1 fails (complete graph with 400 and with 120 atoms,
floating-point numbers). In three dimensions the ratio of both sides stays near one half for the critical magnet and near
0.42 for critical percolation. All zeros that belong to percolation lie on a circle in every case we looked at.

WHAT IS NOT PROVED
That the sizes of the critical clusters in three dimensions have one limit. That the inequalities hold for a number of
colours between one and two. That percolation has the circle property of Lee and Yang. No human expert has checked the paper
yet.

Made with Claude, an AI model by Anthropic.
