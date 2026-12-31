THE LEAN PROOF THAT BELONGS TO THE PAPER
"The wall in an Ising magnet with strong vertical bonds becomes as wide as one likes"

Rough.lean                      474 lines. Theorem 2 of the paper, complete. It needs only Mathlib.
lean_out.txt                    what Lean printed: the axioms behind each theorem
lakefile.toml, lean-toolchain   say which versions are used: Lean 4.33.0, Mathlib v4.33.0.

HOW TO CHECK IT
1. Install Lean: https://lean-lang.org/install
2. Open a terminal in this folder.
3. lake exe cache get        (downloads the finished files of Mathlib)
4. lake build                (less than a minute)
   The last lines list the axioms behind the theorems. They have to be
   propext, Classical.choice, Quot.sound and nothing else.
5. lake env leanchecker Rough
   This passes the finished proof to the kernel of Lean once more. No output means: accepted.

THE DEFINITIONS
A column has N free spins (N = 2 H in the paper). A state of a column is a function Fin N -> Bool, false = down, true = up,
index 0 = lowest spin.
sg         the value -1 or +1 of a spin
ones       the number of up spins;   height c = N - ones c, the height of the wall counted from the bottom of the box
bub        the number of bubbles: places where a down spin follows an up spin (the spin below the column is down)
vert       the sum of the products of vertical neighbours, with a down spin below and an up spin above the column
inner      the energy sum inside the layers. K x y is counted for (x,y) and for (y,x), so a bond has the strength
           K x y + K y x. f x is the bond to a fixed column outside with the sorted spins r
weight     exp (inner + Kz * sum of vert)
clean      the states without a bubble

THE THEOREMS
vert_eq                each bubble lowers the vertical sum by 4
bubble_sum             sum over m of C(a,m) C(p,m) q^m <= exp (a p q)                               (formula (7))
gen_eq                 the columns with a down and p up spins have together the weight sum C(a,m) C(p,m) q^m
line_le, line_eq       the sorting inequality, with equality for sorted columns                     (formula (6))
mixture                the last step of the proof, for any finite set of states
wall_is_height_model   Theorem 2: with delta = |V| (N/2)^2 exp (-4 Kz) the probability of no bubble is at least exp (-delta),
                       and every event has the same probability in the magnet and in the magnet without bubbles up to
                       1 - exp (-delta)
clean_weight           a state without a bubble has the weight of the solid-on-solid model: a constant times
                       exp (-2 * (sum of K x y |height x - height y| + sum of f x |height x - height r|))

WHAT LEAN DOES NOT CHECK
- The limit of large boxes and Theorem 1. It uses theorems about the solid-on-solid model that are quoted.
- Theorem 3 (surface tension), Conjecture 4 with Theorem 5, Theorem 8, Proposition 9, and bonds between different heights
  (Section 6).
- All numbers. They come from the program in the folder programs.

WHAT A READER HAS TO CHECK
Lean checks the proof. Whether the definitions above say what the paper means, a person has to read and judge.

Made with Claude, an AI model by Anthropic.
