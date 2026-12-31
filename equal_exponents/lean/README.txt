THE LEAN PROOF THAT BELONGS TO THE PAPER
"Different magnets in space with provably equal critical exponents"

Decorated.lean      571 lines. The three finite statements of the paper that Lean has checked. The file needs only Mathlib.
lakefile.toml, lean-toolchain   say which versions are used: Lean 4.33.0, Mathlib v4.33.0.

HOW TO CHECK IT
1. Install Lean: https://lean-lang.org/install
2. Open a terminal in this folder.
3. lake exe cache get        (downloads the finished files of Mathlib)
4. lake build                (less than one minute)
   The last lines list the axioms behind the theorems. They have to be
   propext, Classical.choice, Quot.sound and nothing else.
5. lake env leanchecker Decorated
   This passes the finished proof to the kernel of Lean once more. No output means: accepted. Always give the name of the
   file; without a name the program may go through all of Mathlib, which takes hours.

THE THEOREMS
sandwich         Proposition 8 of the paper, for every finite magnet with free walls: outer atoms with bonds J >= 0, any finite
                 family of small ferromagnetic networks with inner atoms, each with any number of ends, and a field h >= 0 on
                 all atoms (h times the moment on inner atoms). The mean of every growing function of the outer spins lies between
                 its means in the magnet of the outer atoms alone in the field h and in the field h (1 + load).
bond_field       Lemma 9: a stronger bond is worth at most a field on its two ends.
same_exponent    If A(t/c) <= B(t) <= A(c t) for small t > 0 and ln A(t) / ln t tends to a number, then ln B(t) / ln t tends to the
                 same number. This is the step from the enclosure to equal exponents (Corollary 2).

WHAT LEAN DOES NOT CHECK
- The limit of large boxes, atoms that are held at +1, Griffiths' inequalities (a spin grows with every strength and field).
- That a network with two ends acts like one bond (formula (2)), and Lemma 7.
- Theorems 1, 3, 4 and 10 as a whole, and everything that the paper quotes.
- All numbers. They come from the programs in the folder programs.

WHAT A READER HAS TO CHECK
Lean checks the proof. Whether the statements say what the paper claims, a person has to check. For this, read the
definitions sp, field, mean, outer, Small, Small.cell, Cell.out, full, bare and load, and the statements of the three theorems.
`full` is the weight of the outer spins after the inner spins have been summed out in the field. `bare` is the same without a
field on the inner atoms.

The four functions theorem (Ahlswede and Daykin 1978) and the inequality of Fortuin, Kasteleyn and Ginibre (1971) are classical;
they are proved again in this file.

Made with Claude, an AI model by Anthropic, on 28 December 2026.
