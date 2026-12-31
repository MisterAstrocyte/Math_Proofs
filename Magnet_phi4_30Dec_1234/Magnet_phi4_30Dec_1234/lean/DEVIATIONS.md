# Where the Lean statements differ in form from the paper

* `κ = 2^(-5/3)` is given by the hypotheses `0 < κ` and `κ ^ 3 = 1 / 32`, which determine it (`Dyson.kappa` in `ManyMagnets.lean` shows that
  this number satisfies them).
* The law `μ` of an atom is a `Measure ℝ` with the property `Atom μ`: a probability measure, symmetric, all `exp (s * x ^ 2)` integrable, and
  the integral of `x ^ 2` is positive. "`μ ∈ K`" is `∃ q > 0, Narrower μ q`.
* `Narrower μ q` writes "the quotient rises first and then falls" as: for all `x < y < z` and all `C`, if the one function is at least `C`
  times the other one at `x` and at `z`, then also at `y`.
* The states of `2 ^ n` atoms are the type `Conf ℝ n` (pairs of pairs of ... real numbers), with the product measure `free μ n`. `gibbs` is the
  quotient of two integrals over it.
* The properties (a), (b), (c) of the paper are the definition `PhaseTransition` for laws, and `Transition` for finite lists. In (a) Lean also
  includes `l = 0`, where both sides are 1. The susceptibility at the critical point is infinite in the sense that `⟨S²⟩ / 2 ^ n` tends to infinity.
  "`M(β)` is the magnetization" is written as: `⟨(S / 2 ^ n)²⟩` tends to `M ^ 2` and `M ≥ 0`.
* `one_critical_behaviour` contains Theorem 1 (first part of the conclusion), and Theorem 4 together with the class of the paper
  "Universality for a whole class of magnets" (second part), with one `W` and one `γ` for everything. For finite lists the mean values are sums, as in
  the earlier files, and (d) is not repeated.
* `densities` is Theorem 2 together with the statement that `W` and `γ` are the ones of the spins 1, -1. The function `v` is given on the whole real line
  and continuous there; only its values for `w ≥ 0` matter. That `μ` is narrower than the laws of strength `q` is the lemma `Dyson.Gibbs.density_atom`.
* `phi_four` is Corollary 3.
* The three theorems have separate "there are `W` and `γ`". In the proofs the numbers are the same: `densities` and `phi_four` are deduced from
  `one_critical_behaviour`.
* Proposition 22 (moments) is `Dyson.Gibbs.moments_atom`. The remarks of Section 6, the example of the uniform law and all measured numbers
  (Table 1, Figure 1) are not in Lean.
