THE LEAN PROOF THAT BELONGS TO THE PAPER
"Two thirds: how much the clusters of a magnet and of percolation can fluctuate"

Clusters.lean        963 lines. The theorems of this paper that Lean has checked.
Flow.lean            335 lines. From the paper "The paths of the Ising magnet under zooming out". Used only for cluster_variance_count.
Scaling.lean        1130 lines. From the paper "The scaling functions of the Ising magnet": the upper limit exp(h^2 <S^2> / 2).
CircleTheorem.lean   245 lines. The circle theorem of Lee and Yang for finite networks. Scaling.lean needs it.
Windows.lean         636 lines. From the paper "Limits for the universal amplitude ratios of the Ising magnet": the inequality of Lebowitz.
Walls.lean           757 lines. From the paper "The law of the walls in a long Ising magnet below the critical temperature".
Covering.lean        713 lines. The definitions of networks and partition functions, from the paper "The finite-size correction of the
                    Ising model counts its phases".
lakefile.toml, lean-toolchain   say which versions are used: Lean 4.33.0, Mathlib v4.33.0.

HOW TO CHECK IT
1. Install Lean: https://lean-lang.org/install
2. Open a terminal in this folder.
3. lake exe cache get        (downloads the finished files of Mathlib)
4. lake build                (about five minutes)
   The last lines list the axioms behind the theorems. They have to be
   propext, Classical.choice, Quot.sound and nothing else.
5. lake env leanchecker Clusters
   This passes the finished proof to the kernel of Lean once more. No output means: accepted. Always give the name of a
   file; without a name the program may go through all of Mathlib, which takes hours.

THE THEOREMS OF Clusters.lean          (for every finite network; m are the masses of the clusters for masses f >= 0 of the atoms)
fk_expansion             the expansion of Fortuin and Kasteleyn
second_moment            <S^2> = E sum m^2                              with S = sum f sigma, for the magnet
fourth_moment            <S^4> = E (3 (sum m^2)^2 - 2 sum m^4)
field_clusters           <exp(h S)> = E prod cosh(h m)
cluster_variance         the magnet, K >= 0:   Var(sum m^2) <= (2/3) E sum m^4                    (formula (2) of the paper)
cluster_variance_count   the magnet, f = 1, two atoms or more:   Var(sum n^2) <= (2/3) (E sum n^4 - E sum n^2)
cluster_gauss            the magnet:   E prod cosh(h m) <= exp(h^2 E sum m^2 / 2)                 (Theorem 3, first part)
cluster_tail             the magnet:   P(sum m^2 >= u^2 E sum m^2) <= 2 exp(-u^2/2)               (Theorem 3, second part)
van_den_berg_kesten      the inequality of van den Berg and Kesten for two events of the form
                         "there is an open set of bonds that belongs to a given family"
percolation_four         percolation:   P(x, y, z, t are joined in pairs, or all four)
                         <= P(x~y) P(z~t) + P(x~z) P(y~t) + P(x~t) P(y~z)                         (Theorem 2 for four atoms)
percolation_variance     percolation:   Var(sum m^2) <= (2/3) E sum m^4                           (formula (2) of the paper)

WHAT LEAN DOES NOT CHECK
- The sharper form (3) of Theorem 1, Theorem 2 for more than four atoms, Theorem 3 for percolation, Corollary 4,
  Propositions 5, 7 and 8, and Theorem 6.
- All numbers. They come from the programs in the folder programs.

WHAT A READER HAS TO CHECK
Lean checks the proof. Whether the statements say what the paper claims, a person has to check. For this, read the
definitions Net, sp, Z in Covering.lean, num and mean in Windows.lean, smag and total in Scaling.lean, the definitions in
Clusters.lean (joined, Cl, cl, mass, popen, wfk, fk, squares, fourths, wp, perc, ind, conn, even4), and the statements of
the theorems above.

The inequalities of Lebowitz (1974), of Newman (1975) and of van den Berg and Kesten (1985) are classical.

Made with Claude, an AI model by Anthropic, on 28 December 2026.
