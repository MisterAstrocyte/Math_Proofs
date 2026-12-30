import Lean
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Different magnets, one limit: universality for Dyson's hierarchical magnet in dimension three

Viet Dang, Dresden, Germany, 28 December 2026

The magnet. `2 ^ n` atoms, each with one of finitely many spins. Two neighbouring atoms form a block, two neighbouring
blocks of two form a block of four, and so on. A block of `2 ^ k` atoms with the total spin `s` lowers the energy by
`κ ^ k / 2 * s ^ 2`, with `κ = 2 ^ (-5 / 3)`; written without roots: `κ > 0` and `κ ^ 3 = 1 / 32`. With this number the
magnet behaves like one in three dimensions (Dyson 1969). `β` is one divided by the temperature.

What is proved (`Dyson.universality`, at the end of the file). For six different magnets - the atoms can have the spins
`1, -1` or `1, 0, -1` or `3, 1, -1, -3` or `2, 1, 0, -1, -2` or `1, 0, 0, -1` (zero counted twice) or `2, 1, -1, -2` -
there is exactly one `β` at which the total spin `S`, measured in its natural scale, has a certain limit law, given by the
numbers `W l = lim ⟨(β κ ^ n S ^ 2) ^ l⟩`. The numbers `W l` are the same for all six magnets, and they do not belong to a
Gaussian law. The six critical temperatures are given with 13 to 15 digits.

How. Doubling the magnet acts on the mean values of the spin by an explicit quadratic map. Near an approximate fixed point
of this map one direction grows and all others shrink (sections 4, 5, 7, 11, 12). Between a temperature that is a little too
high and one that is a little too low there is one at which the magnet never leaves this region (section 6), and any
two sequences that stay there forever approach each other. That each of the six magnets enters the region after 58 doublings
is a calculation with whole numbers of 192 binary digits, done by Lean's kernel itself (sections 8 to 10, 13 to 15).
No `sorry`, no `native_decide`, no axioms besides the three usual ones.
-/

/-! ## 1. The magnet -/

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson

/-- The states of a magnet with `2 ^ n` atoms: two magnets with half as many atoms, side by side.
Every single atom has the states `ι`. -/
def Conf (ι : Type) : ℕ → Type
  | 0 => ι
  | n + 1 => Conf ι n × Conf ι n

instance instConf {ι : Type} [Fintype ι] : (n : ℕ) → Fintype (Conf ι n)
  | 0 => inferInstanceAs (Fintype ι)
  | n + 1 => @instFintypeProd _ _ (instConf n) (instConf n)

variable {ι : Type}

/-- The total spin; one atom in the state `i` has the spin `a i`. -/
def spin (a : ι → ℝ) : (n : ℕ) → Conf ι n → ℝ
  | 0 => a
  | n + 1 => fun x => spin a n x.1 + spin a n x.2

/-- Minus the energy: every block of `2 ^ k` atoms contributes `κ ^ k / 2` times the square of its spin. -/
noncomputable def bond (κ : ℝ) (a : ι → ℝ) : (n : ℕ) → Conf ι n → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun x => bond κ a n x.1 + bond κ a n x.2 + κ ^ (n + 1) / 2 * (spin a (n + 1) x) ^ 2

/-- Mean value of `f` at the inverse temperature `β`. -/
noncomputable def mean [Fintype ι] (κ : ℝ) (a : ι → ℝ) (β : ℝ) (n : ℕ) (f : Conf ι n → ℝ) : ℝ :=
  (∑ x, Real.exp (β * bond κ a n x) * f x) / ∑ x, Real.exp (β * bond κ a n x)

theorem hasSum_exp (x : ℝ) : HasSum (fun n : ℕ => x ^ n / n !) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

/-- Positivity survives multiplication with an exponential. -/
theorem nonneg_exp {α : Type} (s : Finset α) (c X : α → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ r : ℕ, 0 ≤ ∑ x ∈ s, c x * X x ^ r) : 0 ≤ ∑ x ∈ s, c x * Real.exp (t * X x) := by
  have H : HasSum (fun r : ℕ => ∑ x ∈ s, c x * ((t * X x) ^ r / r !))
      (∑ x ∈ s, c x * Real.exp (t * X x)) :=
    hasSum_sum fun x _ => (hasSum_exp _).mul_left _
  refine H.nonneg fun r => ?_
  have e : ∑ x ∈ s, c x * ((t * X x) ^ r / r !) = t ^ r / r ! * ∑ x ∈ s, c x * X x ^ r := by
    rw [mul_sum]; refine sum_congr rfl fun x _ => ?_; rw [mul_pow]; ring
  rw [e]; have := h r; positivity

/-- the mirror image of a state -/
def flip (τ : ι ≃ ι) : (n : ℕ) → Conf ι n ≃ Conf ι n
  | 0 => τ
  | n + 1 => Equiv.prodCongr (flip τ n) (flip τ n)

theorem spin_flip (a : ι → ℝ) (τ : ι ≃ ι) (h : ∀ i, a (τ i) = -a i) :
    ∀ (n : ℕ) (x : Conf ι n), spin a n (flip τ n x) = -spin a n x
  | 0, x => h x
  | n + 1, x => by
      change spin a n (flip τ n x.1) + spin a n (flip τ n x.2) = -(spin a n x.1 + spin a n x.2)
      rw [spin_flip a τ h n, spin_flip a τ h n]; ring

theorem bond_flip (κ : ℝ) (a : ι → ℝ) (τ : ι ≃ ι) (h : ∀ i, a (τ i) = -a i) :
    ∀ (n : ℕ) (x : Conf ι n), bond κ a n (flip τ n x) = bond κ a n x
  | 0, _ => rfl
  | n + 1, x => by
      have e := spin_flip a τ h (n + 1) x
      change bond κ a n (flip τ n x.1) + bond κ a n (flip τ n x.2)
        + κ ^ (n + 1) / 2 * (spin a (n + 1) (flip τ (n + 1) x)) ^ 2 = _
      rw [bond_flip κ a τ h n, bond_flip κ a τ h n, e, neg_sq]; rfl

variable [Fintype ι]

theorem odd_zero (κ : ℝ) (a : ι → ℝ) (τ : ι ≃ ι) (h : ∀ i, a (τ i) = -a i) (β : ℝ) (n : ℕ) {i : ℕ}
    (hi : Odd i) : ∑ x : Conf ι n, Real.exp (β * bond κ a n x) * spin a n x ^ i = 0 := by
  have e := Equiv.sum_comp (flip τ n) fun x => Real.exp (β * bond κ a n x) * spin a n x ^ i
  simp only [spin_flip a τ h, bond_flip κ a τ h, hi.neg_pow, mul_neg, sum_neg_distrib] at e
  linarith

/-- Two copies of the magnet, the first one colder: all these mean values are not negative
(Ginibre's form of the inequalities of Griffiths, Kelly and Sherman). -/
theorem two_copies {κ : ℝ} (hκ : 0 ≤ κ) (a : ι → ℝ) (τ : ι ≃ ι) (h : ∀ i, a (τ i) = -a i) {b b' : ℝ}
    (hb : 0 ≤ b) (hbb : b ≤ b') : ∀ (n i j : ℕ), 0 ≤ ∑ z : Conf ι n × Conf ι n,
      Real.exp (b' * bond κ a n z.1) * Real.exp (b * bond κ a n z.2)
        * ((spin a n z.1 + spin a n z.2) ^ i * (spin a n z.1 - spin a n z.2) ^ j)
  | 0, i, j => by
      change 0 ≤ ∑ z : ι × ι, Real.exp (b' * 0) * Real.exp (b * 0)
        * ((a z.1 + a z.2) ^ i * (a z.1 - a z.2) ^ j)
      simp only [mul_zero, Real.exp_zero, one_mul]
      rcases Nat.even_or_odd i with hi | hi
      · rcases Nat.even_or_odd j with hj | hj
        · exact sum_nonneg fun z _ => mul_nonneg (hi.pow_nonneg _) (hj.pow_nonneg _)
        · have e := Equiv.sum_comp (Equiv.prodComm ι ι) fun z : ι × ι =>
            (a z.1 + a z.2) ^ i * (a z.1 - a z.2) ^ j
          have : ∀ z : ι × ι, (a ((Equiv.prodComm ι ι) z).1 + a ((Equiv.prodComm ι ι) z).2) ^ i
              * (a ((Equiv.prodComm ι ι) z).1 - a ((Equiv.prodComm ι ι) z).2) ^ j
              = -((a z.1 + a z.2) ^ i * (a z.1 - a z.2) ^ j) := by
            intro z
            change (a z.2 + a z.1) ^ i * (a z.2 - a z.1) ^ j = _
            rw [show a z.2 - a z.1 = -(a z.1 - a z.2) by ring, hj.neg_pow, add_comm]; ring
          rw [sum_congr rfl fun z _ => this z, sum_neg_distrib] at e
          linarith
      · have e := Equiv.sum_comp ((Equiv.prodComm ι ι).trans (Equiv.prodCongr τ τ)) fun z : ι × ι =>
          (a z.1 + a z.2) ^ i * (a z.1 - a z.2) ^ j
        have : ∀ z : ι × ι, (a (((Equiv.prodComm ι ι).trans (Equiv.prodCongr τ τ)) z).1
            + a (((Equiv.prodComm ι ι).trans (Equiv.prodCongr τ τ)) z).2) ^ i
            * (a (((Equiv.prodComm ι ι).trans (Equiv.prodCongr τ τ)) z).1
            - a (((Equiv.prodComm ι ι).trans (Equiv.prodCongr τ τ)) z).2) ^ j
            = -((a z.1 + a z.2) ^ i * (a z.1 - a z.2) ^ j) := by
          intro z
          change (a (τ z.2) + a (τ z.1)) ^ i * (a (τ z.2) - a (τ z.1)) ^ j = _
          rw [h, h, show -a z.2 + -a z.1 = -(a z.1 + a z.2) by ring, hi.neg_pow,
            show -a z.2 - -a z.1 = a z.1 - a z.2 by ring]; ring
        rw [sum_congr rfl fun z _ => this z, sum_neg_distrib] at e
        linarith
  | n + 1, i, j => by
      have IH := two_copies hκ a τ h hb hbb n
      set P := Conf ι n × Conf ι n
      let W : P → ℝ := fun z => Real.exp (b' * bond κ a n z.1) * Real.exp (b * bond κ a n z.2)
      let u : P → ℝ := fun z => spin a n z.1 + spin a n z.2
      let v : P → ℝ := fun z => spin a n z.1 - spin a n z.2
      let U : P × P → ℝ := fun z => u z.1 + u z.2
      let V : P × P → ℝ := fun z => v z.1 + v z.2
      -- without the new bond
      have c1 : ∀ i j : ℕ, 0 ≤ ∑ z : P × P, W z.1 * W z.2 * (U z ^ i * V z ^ j) := by
        intro i j
        have e : ∀ z : P × P, W z.1 * W z.2 * (U z ^ i * V z ^ j)
            = ∑ k ∈ range (i + 1), ∑ l ∈ range (j + 1), (i.choose k * j.choose l : ℝ)
              * ((W z.1 * (u z.1 ^ k * v z.1 ^ l)) * (W z.2 * (u z.2 ^ (i - k) * v z.2 ^ (j - l)))) := by
          intro z
          change W z.1 * W z.2 * ((u z.1 + u z.2) ^ i * (v z.1 + v z.2) ^ j) = _
          rw [add_pow, add_pow, sum_mul_sum, mul_sum]
          refine sum_congr rfl fun k _ => ?_
          rw [mul_sum]; refine sum_congr rfl fun l _ => ?_; ring
        rw [sum_congr rfl fun z _ => e z, sum_comm]
        refine sum_nonneg fun k _ => ?_
        rw [sum_comm]
        refine sum_nonneg fun l _ => ?_
        rw [← mul_sum, Fintype.sum_prod_type]
        simp only []
        rw [← sum_mul_sum]
        have h1 := IH k l
        have h2 := IH (i - k) (j - l)
        positivity
      have hb' : 0 ≤ b' := hb.trans hbb
      have hα : 0 ≤ κ ^ (n + 1) * (b' + b) / 8 := by positivity
      have hγ : 0 ≤ κ ^ (n + 1) * (b' - b) / 4 := by
        have : 0 ≤ b' - b := by linarith
        positivity
      have c2 : ∀ i j : ℕ, 0 ≤ ∑ z : P × P, W z.1 * W z.2 * (U z ^ i * V z ^ j)
          * Real.exp (κ ^ (n + 1) * (b' + b) / 8 * U z ^ 2) := by
        intro i j
        refine nonneg_exp _ _ (fun z => U z ^ 2) hα fun r => ?_
        have := c1 (i + 2 * r) j
        refine this.trans_eq (sum_congr rfl fun z _ => ?_)
        rw [pow_add, pow_mul]; ring
      have c3 : ∀ i j : ℕ, 0 ≤ ∑ z : P × P, W z.1 * W z.2 * (U z ^ i * V z ^ j)
          * Real.exp (κ ^ (n + 1) * (b' + b) / 8 * U z ^ 2)
          * Real.exp (κ ^ (n + 1) * (b' + b) / 8 * V z ^ 2) := by
        intro i j
        refine nonneg_exp _ _ (fun z => V z ^ 2) hα fun r => ?_
        have := c2 i (j + 2 * r)
        refine this.trans_eq (sum_congr rfl fun z _ => ?_)
        rw [pow_add _ j, pow_mul]; ring
      have c4 : 0 ≤ ∑ z : P × P, W z.1 * W z.2 * (U z ^ i * V z ^ j)
          * Real.exp (κ ^ (n + 1) * (b' + b) / 8 * U z ^ 2)
          * Real.exp (κ ^ (n + 1) * (b' + b) / 8 * V z ^ 2)
          * Real.exp (κ ^ (n + 1) * (b' - b) / 4 * (U z * V z)) := by
        refine nonneg_exp _ _ (fun z => U z * V z) hγ fun r => ?_
        have := c3 (i + r) (j + r)
        refine this.trans_eq (sum_congr rfl fun z _ => ?_)
        rw [pow_add, pow_add, mul_pow]; ring
      refine c4.trans_eq ?_
      have e := Equiv.sum_comp (Equiv.prodProdProdComm (Conf ι n) (Conf ι n) (Conf ι n) (Conf ι n))
        fun z : (Conf ι n × Conf ι n) × (Conf ι n × Conf ι n) =>
          Real.exp (b' * bond κ a (n + 1) z.1) * Real.exp (b * bond κ a (n + 1) z.2)
            * ((spin a (n + 1) z.1 + spin a (n + 1) z.2) ^ i
              * (spin a (n + 1) z.1 - spin a (n + 1) z.2) ^ j)
      refine Eq.trans (sum_congr rfl fun z _ => ?_) e
      obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩ := z
      change Real.exp (b' * bond κ a n x1) * Real.exp (b * bond κ a n y1)
          * (Real.exp (b' * bond κ a n x2) * Real.exp (b * bond κ a n y2))
          * (((spin a n x1 + spin a n y1) + (spin a n x2 + spin a n y2)) ^ i
            * ((spin a n x1 - spin a n y1) + (spin a n x2 - spin a n y2)) ^ j)
          * Real.exp (κ ^ (n + 1) * (b' + b) / 8
              * ((spin a n x1 + spin a n y1) + (spin a n x2 + spin a n y2)) ^ 2)
          * Real.exp (κ ^ (n + 1) * (b' + b) / 8
              * ((spin a n x1 - spin a n y1) + (spin a n x2 - spin a n y2)) ^ 2)
          * Real.exp (κ ^ (n + 1) * (b' - b) / 4
              * (((spin a n x1 + spin a n y1) + (spin a n x2 + spin a n y2))
                * ((spin a n x1 - spin a n y1) + (spin a n x2 - spin a n y2))))
        = Real.exp (b' * (bond κ a n x1 + bond κ a n x2 + κ ^ (n + 1) / 2 * (spin a n x1 + spin a n x2) ^ 2))
          * Real.exp (b * (bond κ a n y1 + bond κ a n y2 + κ ^ (n + 1) / 2 * (spin a n y1 + spin a n y2) ^ 2))
          * (((spin a n x1 + spin a n x2) + (spin a n y1 + spin a n y2)) ^ i
            * ((spin a n x1 + spin a n x2) - (spin a n y1 + spin a n y2)) ^ j)
      rw [show (spin a n x1 + spin a n y1) + (spin a n x2 + spin a n y2)
          = (spin a n x1 + spin a n x2) + (spin a n y1 + spin a n y2) by ring,
        show (spin a n x1 - spin a n y1) + (spin a n x2 - spin a n y2)
          = (spin a n x1 + spin a n x2) - (spin a n y1 + spin a n y2) by ring]
      generalize spin a n x1 + spin a n x2 = X
      generalize spin a n y1 + spin a n y2 = Y
      have : ∀ A B C D E F G M : ℝ, Real.exp A * Real.exp B * (Real.exp C * Real.exp D) * M
          * Real.exp E * Real.exp F * Real.exp G = Real.exp (A + B + C + D + E + F + G) * M := by
        intro A B C D E F G M; simp only [Real.exp_add]; ring
      rw [this, ← Real.exp_add]
      congr 2; ring

/-- Colder magnets fluctuate more: the even moments of the spin grow with `β`. -/
theorem mean_mono {κ : ℝ} (hκ : 0 ≤ κ) (a : ι → ℝ) (τ : ι ≃ ι) (h : ∀ i, a (τ i) = -a i) [Nonempty ι]
    {b b' : ℝ} (hb : 0 ≤ b) (hbb : b ≤ b') (n l : ℕ) :
    mean κ a b n (fun x => (spin a n x ^ 2) ^ l) ≤ mean κ a b' n (fun x => (spin a n x ^ 2) ^ l) := by
  have : ∀ n, Nonempty (Conf ι n) := fun n => by
    induction n with
    | zero => exact inferInstanceAs (Nonempty ι)
    | succ n ih => have := ih; exact inferInstanceAs (Nonempty (Conf ι n × Conf ι n))
  have p : ∀ b : ℝ, 0 < ∑ x : Conf ι n, Real.exp (b * bond κ a n x) := fun b =>
    sum_pos (fun x _ => Real.exp_pos _) univ_nonempty
  unfold mean
  rw [div_le_div_iff₀ (p b) (p b'), ← sub_nonneg]
  have key : 0 ≤ ∑ z : Conf ι n × Conf ι n, Real.exp (b' * bond κ a n z.1) * Real.exp (b * bond κ a n z.2)
      * ((spin a n z.1 ^ 2) ^ l - (spin a n z.2 ^ 2) ^ l) := by
    have e : ∀ z : Conf ι n × Conf ι n, Real.exp (b' * bond κ a n z.1) * Real.exp (b * bond κ a n z.2)
        * ((spin a n z.1 ^ 2) ^ l - (spin a n z.2 ^ 2) ^ l)
        = ∑ j ∈ range (2 * l + 1), ((2 * l).choose j * (1 - (-1) ^ (2 * l - j)) / 2 ^ (2 * l) : ℝ)
          * (Real.exp (b' * bond κ a n z.1) * Real.exp (b * bond κ a n z.2)
            * ((spin a n z.1 + spin a n z.2) ^ j * (spin a n z.1 - spin a n z.2) ^ (2 * l - j))) := by
      intro z
      generalize Real.exp (b' * bond κ a n z.1) * Real.exp (b * bond κ a n z.2) = w
      generalize spin a n z.1 = X
      generalize spin a n z.2 = Y
      have h1 : ((X + Y) + (X - Y)) ^ (2 * l) = 2 ^ (2 * l) * (X ^ 2) ^ l := by
        rw [show X + Y + (X - Y) = 2 * X by ring, mul_pow, ← pow_mul]
      have h2 : ((X + Y) + -(X - Y)) ^ (2 * l) = 2 ^ (2 * l) * (Y ^ 2) ^ l := by
        rw [show X + Y + -(X - Y) = 2 * Y by ring, mul_pow, ← pow_mul]
      rw [add_pow] at h1 h2
      have h3 : (X ^ 2) ^ l - (Y ^ 2) ^ l = (∑ m ∈ range (2 * l + 1),
          ((X + Y) ^ m * (X - Y) ^ (2 * l - m) * ((2 * l).choose m : ℝ)
            - (X + Y) ^ m * (-(X - Y)) ^ (2 * l - m) * ((2 * l).choose m : ℝ))) / 2 ^ (2 * l) := by
        rw [sum_sub_distrib, h1, h2]; field_simp
      rw [h3, sum_div, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [neg_pow]; ring
    rw [sum_congr rfl fun z _ => e z, sum_comm]
    refine sum_nonneg fun j _ => ?_
    rw [← mul_sum]
    refine mul_nonneg ?_ (two_copies hκ a τ h hb hbb n j (2 * l - j))
    have : (0 : ℝ) ≤ 1 - (-1) ^ (2 * l - j) := by
      rcases neg_one_pow_eq_or ℝ (2 * l - j) with h | h <;> rw [h] <;> norm_num
    positivity
  refine key.trans_eq ?_
  rw [Fintype.sum_prod_type, sum_mul_sum, sum_mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun i j => Real.exp (b * bond κ a n i) * (spin a n i ^ 2) ^ l
    * Real.exp (b' * bond κ a n j)), ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  ring

end Dyson

/-! ## 2. The exact recursion for the mean values -/

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson

/-- the coefficient of the convolution -/
noncomputable def A (k p : ℕ) : ℝ := ((2 * (k + p)).choose (2 * k) : ℝ) * ((k ! : ℝ) * p !) / (k + p)!

theorem A_nonneg (k p : ℕ) : 0 ≤ A k p := by unfold A; positivity

theorem A_comm (k p : ℕ) : A k p = A p k := by
  unfold A
  rw [show 2 * (k + p) = 2 * k + 2 * p by ring, Nat.choose_symm_add, add_comm p k,
    show 2 * (k + p) = 2 * k + 2 * p by ring, mul_comm (k ! : ℝ)]

theorem mul_exp (t : ℝ) (m : ℕ) :
    HasSum (fun q : ℕ => (q.choose m : ℝ) * (t ^ q / q !)) (Real.exp t * (t ^ m / m !)) := by
  have h := (hasSum_exp t).mul_right (t ^ m / m !)
  rw [← hasSum_nat_add_iff' m]
  have z : ∑ i ∈ range m, (i.choose m : ℝ) * (t ^ i / i !) = 0 :=
    sum_eq_zero fun i hi => by rw [Nat.choose_eq_zero_of_lt (mem_range.1 hi)]; simp
  rw [z, sub_zero]
  have e : (fun n : ℕ => ((n + m).choose m : ℝ) * (t ^ (n + m) / (n + m)!))
      = fun n : ℕ => t ^ n / n ! * (t ^ m / m !) := by
    funext n
    have c : (((n + m).choose m : ℕ) : ℝ) * (n ! * m !) = (n + m)! := by
      have := Nat.add_choose_mul_factorial_mul_factorial n m
      rw [← this]; push_cast; ring
    have : ((n + m)! : ℝ) ≠ 0 := by positivity
    have h1 : (n ! : ℝ) ≠ 0 := by positivity
    have h2 : (m ! : ℝ) ≠ 0 := by positivity
    rw [pow_add]; field_simp; rw [← c]; ring
  rw [e]; exact h

theorem even_sum (f : ℕ → ℝ) (hf : ∀ i, Odd i → f i = 0) (q : ℕ) :
    ∑ i ∈ range (2 * q + 1), f i = ∑ k ∈ range (q + 1), f (2 * k) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 2 * (q + 1) + 1 = 2 * q + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun k => f (2 * k)) (q + 1), hf (2 * q + 1) ⟨q, rfl⟩, add_zero]; congr 1

variable {ι : Type} [Fintype ι]

/-- the unnormalised moments of `β κ ^ n (spin) ^ 2 / 2`, divided by `l !` -/
noncomputable def mom (κ : ℝ) (a : ι → ℝ) (β : ℝ) (n l : ℕ) : ℝ :=
  ∑ x : Conf ι n, Real.exp (β * bond κ a n x) * ((β * κ ^ n * spin a n x ^ 2 / 2) ^ l / l !)

theorem mom_eq (κ : ℝ) (a : ι → ℝ) (β : ℝ) (n l : ℕ) : mom κ a β n l
    = (β * κ ^ n / 2) ^ l / l ! * ∑ x : Conf ι n, Real.exp (β * bond κ a n x) * spin a n x ^ (2 * l) := by
  unfold mom; rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [show β * κ ^ n * spin a n x ^ 2 / 2 = β * κ ^ n / 2 * spin a n x ^ 2 by ring, mul_pow, pow_mul]; ring

theorem mom_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (a : ι → ℝ) {β : ℝ} (hβ : 0 ≤ β) (n l : ℕ) :
    0 ≤ mom κ a β n l := by
  unfold mom; exact sum_nonneg fun x _ => by positivity

/-- The exact recursion: from `2 ^ n` to `2 ^ (n + 1)` atoms. -/
theorem mom_succ (κ : ℝ) (a : ι → ℝ) (τ : ι ≃ ι) (h : ∀ i, a (τ i) = -a i) (β : ℝ) (n m : ℕ) :
    HasSum (fun q : ℕ => (q.choose m : ℝ) * (κ ^ q
      * ∑ z ∈ antidiagonal q, A z.1 z.2 * (mom κ a β n z.1 * mom κ a β n z.2))) (mom κ a β (n + 1) m) := by
  let w : Conf ι n → ℝ := fun x => Real.exp (β * bond κ a n x)
  let s : Conf ι n → ℝ := spin a n
  let t : Conf ι n × Conf ι n → ℝ := fun x => β * κ ^ (n + 1) / 2 * (s x.1 + s x.2) ^ 2
  have e1 : mom κ a β (n + 1) m
      = ∑ x : Conf ι n × Conf ι n, w x.1 * w x.2 * (Real.exp (t x) * (t x ^ m / m !)) := by
    unfold mom
    change ∑ x : Conf ι n × Conf ι n, _ = _
    refine sum_congr rfl fun x _ => ?_
    have h1 : β * bond κ a (n + 1) x = β * bond κ a n x.1 + β * bond κ a n x.2 + t x := by
      change β * (bond κ a n x.1 + bond κ a n x.2 + κ ^ (n + 1) / 2 * (s x.1 + s x.2) ^ 2) = _
      ring
    have h2 : β * κ ^ (n + 1) * spin a (n + 1) x ^ 2 / 2 = t x := by
      change β * κ ^ (n + 1) * (s x.1 + s x.2) ^ 2 / 2 = β * κ ^ (n + 1) / 2 * (s x.1 + s x.2) ^ 2
      ring
    rw [h1, h2, Real.exp_add, Real.exp_add]; ring
  rw [e1]
  have H := hasSum_sum (s := (univ : Finset (Conf ι n × Conf ι n)))
    fun x _ => (mul_exp (t x) m).mul_left (w x.1 * w x.2)
  suffices e0 : ∀ q : ℕ, ∑ x : Conf ι n × Conf ι n, w x.1 * w x.2 * ((q.choose m : ℝ) * (t x ^ q / q !))
      = (q.choose m : ℝ) * (κ ^ q
        * ∑ z ∈ antidiagonal q, A z.1 z.2 * (mom κ a β n z.1 * mom κ a β n z.2)) by
    simp only [e0] at H; exact H
  intro q
  let M : ℕ → ℝ := fun i => ∑ x : Conf ι n, w x * s x ^ i
  have hM : ∀ i, Odd i → M i = 0 := fun i hi => odd_zero κ a τ h β n hi
  have e2 : ∑ x : Conf ι n × Conf ι n, w x.1 * w x.2 * (s x.1 + s x.2) ^ (2 * q)
      = ∑ k ∈ range (q + 1), ((2 * q).choose (2 * k) : ℝ) * (M (2 * k) * M (2 * q - 2 * k)) := by
    have e3 : ∀ x : Conf ι n × Conf ι n, w x.1 * w x.2 * (s x.1 + s x.2) ^ (2 * q)
        = ∑ i ∈ range (2 * q + 1), ((2 * q).choose i : ℝ)
          * ((w x.1 * s x.1 ^ i) * (w x.2 * s x.2 ^ (2 * q - i))) := by
      intro x; rw [add_pow, mul_sum]; refine sum_congr rfl fun i _ => ?_; ring
    rw [sum_congr rfl fun x _ => e3 x, sum_comm]
    rw [← even_sum (fun i => ((2 * q).choose i : ℝ) * (M i * M (2 * q - i)))
      (fun i hi => by simp [hM i hi]) q]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum, Fintype.sum_prod_type, sum_mul_sum]
  have e4 : ∑ x : Conf ι n × Conf ι n, w x.1 * w x.2 * ((q.choose m : ℝ) * (t x ^ q / q !))
      = (q.choose m : ℝ) * ((β * κ ^ (n + 1) / 2) ^ q / q !
        * ∑ x : Conf ι n × Conf ι n, w x.1 * w x.2 * (s x.1 + s x.2) ^ (2 * q)) := by
    rw [mul_sum, mul_sum]; refine sum_congr rfl fun x _ => ?_
    change _ * (_ * ((β * κ ^ (n + 1) / 2 * (s x.1 + s x.2) ^ 2) ^ q / _)) = _
    rw [mul_pow, pow_mul]; ring
  rw [e4, e2]; congr 1; symm
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k p => A k p * (mom κ a β n k * mom κ a β n p)) q, mul_sum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk : k ≤ q := Nat.lt_succ_iff.1 (mem_range.1 hk)
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show k + p - k = p by omega, show 2 * (k + p) - 2 * k = 2 * p by omega, mom_eq, mom_eq]
  change _ * (A k p * (_ * M (2 * k) * (_ * M (2 * p)))) = _
  unfold A
  have h1 : (k ! : ℝ) ≠ 0 := by positivity
  have h2 : (p ! : ℝ) ≠ 0 := by positivity
  rw [show β * κ ^ (n + 1) / 2 = κ * (β * κ ^ n / 2) by ring, mul_pow, pow_add (β * κ ^ n / 2)]
  field_simp

end Dyson

/-! ## 3. The quadratic map on sequences -/

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson

/-! ### Weighted size of a sequence -/

/-- the sequence `f` has a finite size for the weights `v` -/
def Gd (v f : ℕ → ℝ) : Prop := Summable fun l => v l * |f l|

/-- the size of the sequence `f` for the weights `v` -/
noncomputable def nr (v f : ℕ → ℝ) : ℝ := ∑' l, v l * |f l|

section size
variable {v f g : ℕ → ℝ} (hv : ∀ l, 0 < v l)
include hv

theorem nr_nonneg : 0 ≤ nr v f := tsum_nonneg fun l => mul_nonneg (hv l).le (abs_nonneg _)

theorem coord (hf : Gd v f) (l : ℕ) : v l * |f l| ≤ nr v f :=
  hf.le_tsum l fun j _ => mul_nonneg (hv j).le (abs_nonneg _)

theorem Gd.add (hf : Gd v f) (hg : Gd v g) : Gd v (f + g) := by
  refine Summable.of_nonneg_of_le (fun l => mul_nonneg (hv l).le (abs_nonneg _)) (fun l => ?_)
    (Summable.add hf hg)
  rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (hv l).le

theorem nr_add_le (hf : Gd v f) (hg : Gd v g) : nr v (f + g) ≤ nr v f + nr v g := by
  unfold nr; rw [← Summable.tsum_add hf hg]
  refine Summable.tsum_le_tsum (fun l => ?_) (hf.add hv hg) (Summable.add hf hg)
  rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (hv l).le

omit hv in
theorem Gd.smul (c : ℝ) (hf : Gd v f) : Gd v (c • f) := by
  refine (Summable.mul_left |c| hf).congr fun l => ?_
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]; ring

omit hv in
theorem nr_smul (c : ℝ) : nr v (c • f) = |c| * nr v f := by
  unfold nr; rw [← tsum_mul_left]; congr 1; funext l
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]; ring

theorem Gd.sub (hf : Gd v f) (hg : Gd v g) : Gd v (f - g) := by
  have := hf.add hv (hg.smul (-1)); rwa [neg_one_smul, ← sub_eq_add_neg] at this

theorem nr_sub_le (hf : Gd v f) (hg : Gd v g) : nr v (f - g) ≤ nr v f + nr v g := by
  have := nr_add_le hv hf (hg.smul (-1))
  rwa [neg_one_smul, ← sub_eq_add_neg, ← neg_one_smul ℝ g, nr_smul, abs_neg, abs_one, one_mul] at this

omit hv in
theorem finite_size {s : Finset ℕ} (h : ∀ l ∉ s, f l = 0) :
    Gd v f ∧ nr v f = ∑ l ∈ s, v l * |f l| := by
  have : HasSum (fun l => v l * |f l|) (∑ l ∈ s, v l * |f l|) :=
    hasSum_sum_of_ne_finset_zero (fun l hl => by simp [h l hl])
  exact ⟨this.summable, this.tsum_eq⟩

/-- Column bounds of a matrix bound its action on sequences. -/
theorem op_bound {I : Type} {G : ℕ → I → ℝ} {F : I → ℝ} (hF : Summable F)
    (h : ∀ z, ∀ s : Finset ℕ, ∑ m ∈ s, v m * |G m z| ≤ F z) :
    (∀ m, Summable fun z => |G m z|) ∧ Gd v (fun m => ∑' z, G m z)
      ∧ nr v (fun m => ∑' z, G m z) ≤ ∑' z, F z := by
  have h1 : ∀ m z, v m * |G m z| ≤ F z := fun m z => by simpa using h z {m}
  have h2 : ∀ m, Summable fun z => v m * |G m z| := fun m =>
    Summable.of_nonneg_of_le (fun z => mul_nonneg (hv m).le (abs_nonneg _)) (h1 m) hF
  have h3 : ∀ m, Summable fun z => |G m z| := fun m =>
    (summable_mul_left_iff (hv m).ne').1 (h2 m)
  have h4 : ∀ s : Finset ℕ, ∑ m ∈ s, v m * |∑' z, G m z| ≤ ∑' z, F z := by
    intro s
    calc ∑ m ∈ s, v m * |∑' z, G m z| ≤ ∑ m ∈ s, ∑' z, v m * |G m z| := by
          refine sum_le_sum fun m _ => ?_
          rw [tsum_mul_left]
          have h5 : Summable fun z => ‖G m z‖ := h3 m
          exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm h5) (hv m).le
      _ = ∑' z, ∑ m ∈ s, v m * |G m z| := (Summable.tsum_finsetSum fun m _ => h2 m).symm
      _ ≤ ∑' z, F z := Summable.tsum_le_tsum (fun z => h z s) (summable_sum fun m _ => h2 m) hF
  have h6 : ∀ m, 0 ≤ v m * |∑' z, G m z| := fun m => mul_nonneg (hv m).le (abs_nonneg _)
  exact ⟨h3, summable_of_sum_le h6 h4, Real.tsum_le_of_sum_le h6 h4⟩

end size

/-! ### The coefficients -/

theorem A_fact (k p : ℕ) :
    A k p * ((2 * k)! * (2 * p)! * (k + p)!) = (2 * (k + p))! * (k ! * p !) := by
  unfold A
  have := Nat.add_choose_mul_factorial_mul_factorial (2 * k) (2 * p)
  rw [← Nat.choose_symm_add, ← mul_add] at this
  have h : ((k + p)! : ℝ) ≠ 0 := by positivity
  rw [← this]; push_cast; field_simp

theorem A_zero (p : ℕ) : A 0 p = 1 := by
  unfold A; simp only [zero_add, mul_zero, Nat.choose_zero_right, Nat.factorial_zero]
  have : (p ! : ℝ) ≠ 0 := by positivity
  push_cast; field_simp

theorem A_succ (k p : ℕ) : A (k + 1) p * (2 * k + 1) = A k p * (2 * (k + p) + 1) := by
  have h1 := A_fact (k + 1) p
  have h2 := A_fact k p
  rw [show 2 * (k + 1 + p) = 2 * (k + p) + 1 + 1 by ring, show 2 * (k + 1) = 2 * k + 1 + 1 by ring,
    show k + 1 + p = k + p + 1 by ring, Nat.factorial_succ (2 * (k + p) + 1),
    Nat.factorial_succ (2 * (k + p)), Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k),
    Nat.factorial_succ (k + p), Nat.factorial_succ k] at h1
  push_cast at h1 h2
  have a : (0 : ℝ) < (2 * k)! * (2 * p)! * (k + p)! := by positivity
  have b : (0 : ℝ) < 2 * (k + 1) * (k + p + 1) := by positivity
  have key : (A (k + 1) p * (2 * k + 1) - A k p * (2 * (k + p) + 1))
      * (((2 * k)! * (2 * p)! * (k + p)!) * (2 * (k + 1) * (k + p + 1))) = 0 := by
    linear_combination h1 - (2 * (k + p) + 1) * (2 * (k + 1) * (k + p + 1)) * h2
  rcases mul_eq_zero.1 key with h | h
  · linarith
  · exact absurd h (mul_pos a b).ne'

theorem A_le (k p : ℕ) : A k p ≤ 2 ^ (k + p) := by
  have diag : ∀ p, A p p ≤ 2 ^ (p + p) := by
    intro p
    induction p with
    | zero => rw [A_zero]; norm_num
    | succ p ih =>
      have h1 := A_succ p (p + 1)
      have h2 := A_succ p p
      rw [A_comm p (p + 1)] at h1
      push_cast at h1 h2
      have h0 := A_nonneg p p
      have a : (0 : ℝ) < 2 * p + 1 := by positivity
      have h3 : A (p + 1) (p + 1) * ((2 * p + 1) * (2 * p + 1))
          = A p p * ((4 * p + 1) * (4 * p + 3)) := by
        linear_combination (2 * (p : ℝ) + 1) * h1 + (4 * (p : ℝ) + 3) * h2
      have h4 : A p p * ((4 * p + 1) * (4 * p + 3)) ≤ (4 * A p p) * ((2 * p + 1) * (2 * p + 1)) := by
        nlinarith
      have h5 : A (p + 1) (p + 1) ≤ 4 * A p p := by
        rw [← h3] at h4; exact le_of_mul_le_mul_right h4 (mul_pos a a)
      calc _ ≤ 4 * A p p := h5
        _ ≤ 4 * 2 ^ (p + p) := by linarith
        _ = 2 ^ (p + 1 + (p + 1)) := by ring
  have up : ∀ d p, A (p + d) p ≤ 2 ^ (p + d + p) := by
    intro d p
    induction d with
    | zero => exact diag p
    | succ d ih =>
      have h1 := A_succ (p + d) p
      push_cast at h1
      have h0 := A_nonneg (p + d) p
      have a : (0 : ℝ) < 2 * (p + d) + 1 := by positivity
      have h2 : A (p + d + 1) p * (2 * (p + d) + 1) ≤ (2 * A (p + d) p) * (2 * (p + d) + 1) := by
        rw [h1]; nlinarith [Nat.cast_nonneg (α := ℝ) d]
      have h3 := le_of_mul_le_mul_right h2 a
      calc A (p + (d + 1)) p ≤ 2 * A (p + d) p := h3
        _ ≤ 2 * 2 ^ (p + d + p) := by linarith
        _ = 2 ^ (p + (d + 1) + p) := by ring
  rcases le_total p k with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; exact up d p
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; rw [A_comm, show k + (k + d) = k + d + k by ring]; exact up d k

/-- the coefficients of the quadratic map -/
noncomputable def S (κ : ℝ) (m k p : ℕ) : ℝ := κ ^ (k + p) * A k p * ((k + p).choose m)

theorem S_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (m k p : ℕ) : 0 ≤ S κ m k p := by
  unfold S; have := A_nonneg k p; positivity

theorem S_comm (κ : ℝ) (m k p : ℕ) : S κ m k p = S κ m p k := by
  unfold S; rw [A_comm, add_comm k p]

theorem S_big (κ : ℝ) {m k p : ℕ} (h : k + p < m) : S κ m k p = 0 := by
  unfold S; rw [Nat.choose_eq_zero_of_lt h]; simp

theorem S_zero (κ : ℝ) (k p : ℕ) : S κ 0 k p = κ ^ (k + p) * A k p := by unfold S; simp

theorem S_sum (κ x : ℝ) (k p : ℕ) : ∑ m ∈ range (k + p + 1), x ^ m * S κ m k p
    = (κ * (x + 1)) ^ (k + p) * A k p := by
  rw [mul_pow, add_pow, mul_sum, sum_mul]; refine sum_congr rfl fun m _ => ?_
  unfold S; rw [one_pow]; ring

theorem S_sum_le {κ x : ℝ} (hκ : 0 ≤ κ) (hx : 0 ≤ x) (k p : ℕ) (s : Finset ℕ) :
    ∑ m ∈ s, x ^ m * S κ m k p ≤ (κ * (x + 1)) ^ (k + p) * A k p := by
  rw [← S_sum]
  have h : HasSum (fun m => x ^ m * S κ m k p) (∑ m ∈ range (k + p + 1), x ^ m * S κ m k p) :=
    hasSum_sum_of_ne_finset_zero fun m hm => by rw [S_big κ (by simpa using hm), mul_zero]
  exact sum_le_hasSum s (fun m _ => mul_nonneg (pow_nonneg hx m) (S_nonneg hκ m k p)) h

/-! ### The quadratic map -/

/-- The quadratic map that doubles the magnet. -/
noncomputable def Q (κ : ℝ) (f g : ℕ → ℝ) (m : ℕ) : ℝ := ∑' z : ℕ × ℕ, S κ m z.1 z.2 * (f z.1 * g z.2)

/-- the weights `σ ^ l` -/
def pw (σ : ℝ) (l : ℕ) : ℝ := σ ^ l

section quad
variable {κ σ : ℝ} (hκ : 0 < κ) (hσ : 1 ≤ σ) (hs : 2 * (κ * (σ + 1)) ≤ σ) {f g f' g' : ℕ → ℝ}
include hκ hσ hs

omit hs hκ in
theorem pw_pos (l : ℕ) : 0 < pw σ l := by unfold pw; positivity

theorem S_col (k p : ℕ) (s : Finset ℕ) : ∑ m ∈ s, pw σ m * S κ m k p ≤ σ ^ k * σ ^ p := by
  refine (S_sum_le hκ.le (by linarith) k p s).trans ?_
  have h1 : (0 : ℝ) ≤ (κ * (σ + 1)) ^ (k + p) := by positivity
  calc _ ≤ (κ * (σ + 1)) ^ (k + p) * 2 ^ (k + p) := mul_le_mul_of_nonneg_left (A_le k p) h1
    _ = (2 * (κ * (σ + 1))) ^ (k + p) := by rw [mul_pow 2]; ring
    _ ≤ σ ^ (k + p) := pow_le_pow_left₀ (by positivity) hs _
    _ = _ := pow_add _ _ _

omit hκ hs in
theorem prod_summable (hf : Gd (pw σ) f) (hg : Gd (pw σ) g) :
    Summable (fun z : ℕ × ℕ => (pw σ z.1 * |f z.1|) * (pw σ z.2 * |g z.2|))
      ∧ ∑' z : ℕ × ℕ, (pw σ z.1 * |f z.1|) * (pw σ z.2 * |g z.2|) = nr (pw σ) f * nr (pw σ) g := by
  have p := fun l => (pw_pos hσ l).le
  have := Summable.mul_of_nonneg hf hg (fun l => mul_nonneg (p l) (abs_nonneg _))
    (fun l => mul_nonneg (p l) (abs_nonneg _))
  exact ⟨this, (Summable.tsum_mul_tsum hf hg this).symm⟩

theorem Q_main (hf : Gd (pw σ) f) (hg : Gd (pw σ) g) :
    (∀ m, Summable fun z : ℕ × ℕ => S κ m z.1 z.2 * (f z.1 * g z.2)) ∧ Gd (pw σ) (Q κ f g)
      ∧ nr (pw σ) (Q κ f g) ≤ nr (pw σ) f * nr (pw σ) g := by
  obtain ⟨h1, h2⟩ := prod_summable hσ hf hg
  have h := op_bound (fun l => pw_pos hσ l) (G := fun m (z : ℕ × ℕ) => S κ m z.1 z.2 * (f z.1 * g z.2)) h1
    (fun z s => by
      have e : ∑ m ∈ s, pw σ m * |S κ m z.1 z.2 * (f z.1 * g z.2)|
          = (∑ m ∈ s, pw σ m * S κ m z.1 z.2) * (|f z.1| * |g z.2|) := by
        rw [sum_mul]; refine sum_congr rfl fun m _ => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (S_nonneg hκ.le m z.1 z.2)]; ring
      rw [e]
      calc _ ≤ σ ^ z.1 * σ ^ z.2 * (|f z.1| * |g z.2|) :=
            mul_le_mul_of_nonneg_right (S_col hκ hσ hs z.1 z.2 s) (by positivity)
        _ = _ := by unfold pw; ring)
  rw [h2] at h
  exact ⟨fun m => (h.1 m).of_abs, h.2.1, h.2.2⟩

theorem Q_add_left (hf : Gd (pw σ) f) (hf' : Gd (pw σ) f') (hg : Gd (pw σ) g) :
    Q κ (f + f') g = Q κ f g + Q κ f' g := by
  funext m; change _ = Q κ f g m + Q κ f' g m
  unfold Q
  rw [← Summable.tsum_add ((Q_main hκ hσ hs hf hg).1 m) ((Q_main hκ hσ hs hf' hg).1 m)]
  congr 1; funext z; simp only [Pi.add_apply]; ring

omit hκ hσ hs in
theorem Q_comm (f g : ℕ → ℝ) : Q κ f g = Q κ g f := by
  funext m; unfold Q
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]; congr 1; funext z
  change S κ m z.2 z.1 * (f z.2 * g z.1) = _
  rw [S_comm]; ring

theorem Q_add_right (hf : Gd (pw σ) f) (hg : Gd (pw σ) g) (hg' : Gd (pw σ) g') :
    Q κ f (g + g') = Q κ f g + Q κ f g' := by
  rw [Q_comm, Q_add_left hκ hσ hs hg hg' hf, Q_comm g, Q_comm g']

omit hκ hσ hs in
theorem Q_smul_left (c : ℝ) (f g : ℕ → ℝ) : Q κ (c • f) g = c • Q κ f g := by
  funext m; change _ = c * Q κ f g m
  unfold Q; rw [← tsum_mul_left]; congr 1; funext z
  simp only [Pi.smul_apply, smul_eq_mul]; ring

omit hκ hσ hs in
theorem Q_smul_right (c : ℝ) (f g : ℕ → ℝ) : Q κ f (c • g) = c • Q κ f g := by
  rw [Q_comm, Q_smul_left, Q_comm]

/-- the constant term is small when the second sequence starts with zero -/
theorem Q_zero_le (hf : Gd (pw σ) f) (hg : Gd (pw σ) g) (h0 : g 0 = 0) :
    |Q κ f g 0| ≤ κ / σ * (nr (pw σ) f * nr (pw σ) g) := by
  obtain ⟨h1, h2⟩ := prod_summable hσ hf hg
  have hs1 := ((Q_main hκ hσ hs hf hg).1 0).abs
  have h3 : |Q κ f g 0| ≤ ∑' z : ℕ × ℕ, |S κ 0 z.1 z.2 * (f z.1 * g z.2)| := by
    have h5 : Summable fun z : ℕ × ℕ => ‖S κ 0 z.1 z.2 * (f z.1 * g z.2)‖ := hs1
    exact norm_tsum_le_tsum_norm h5
  refine h3.trans ?_
  rw [← h2, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun z => ?_) hs1 (h1.mul_left _)
  obtain ⟨k, p⟩ := z
  change |S κ 0 k p * (f k * g p)| ≤ κ / σ * ((σ ^ k * |f k|) * (σ ^ p * |g p|))
  have σp : 0 < σ := by linarith
  have h4κ : 4 * κ ≤ σ := by nlinarith
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [h0]; simp
  have key : S κ 0 k p ≤ κ / σ * σ ^ (k + p) := by
    rw [S_zero, div_mul_eq_mul_div, le_div_iff₀ σp]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [A_zero, mul_one, zero_add]
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
      have : κ ^ q ≤ σ ^ q := pow_le_pow_left₀ hκ.le (by linarith) _
      calc κ ^ (1 + q) * σ = κ * σ * κ ^ q := by ring
        _ ≤ κ * σ * σ ^ q := mul_le_mul_of_nonneg_left this (by positivity)
        _ = κ * σ ^ (1 + q) := by ring
    · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k + p by omega)
      have h6 : (2 * κ) ^ q ≤ σ ^ q := pow_le_pow_left₀ (by positivity) (by linarith) _
      have h7 := A_le k p
      have h8 : (0 : ℝ) ≤ κ ^ (k + p) := by positivity
      calc κ ^ (k + p) * A k p * σ ≤ κ ^ (k + p) * 2 ^ (k + p) * σ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 h8) σp.le
        _ = κ * σ * (4 * κ) * (2 * κ) ^ q := by rw [hq, mul_pow, pow_add, pow_add]; ring
        _ ≤ κ * σ * σ * σ ^ q := by gcongr
        _ = κ * σ ^ (k + p) := by rw [hq, pow_add]; ring
  rw [abs_mul, abs_mul, abs_of_nonneg (S_nonneg hκ.le 0 k p)]
  calc _ ≤ κ / σ * σ ^ (k + p) * (|f k| * |g p|) := mul_le_mul_of_nonneg_right key (by positivity)
    _ = _ := by rw [pow_add]; ring

end quad

/-! ### The moments of the magnet as sequences -/

theorem hasSum_antidiagonal {F : ℕ × ℕ → ℝ} (hF : Summable F) :
    HasSum (fun q => ∑ z ∈ antidiagonal q, F z) (∑' z, F z) := by
  have h := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.2 hF.hasSum
  refine h.sigma fun q => ?_
  have := hasSum_fintype (fun z : antidiagonal q => F z)
  rwa [Finset.sum_coe_sort (antidiagonal q) F] at this

variable {ι : Type} [Fintype ι]

theorem mom_good {κ σ : ℝ} (hκ : 0 < κ) (_ : 1 ≤ σ) (a : ι → ℝ) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    Gd (pw σ) (mom κ a β n) := by
  have h : ∀ x : Conf ι n, Summable fun l : ℕ =>
      Real.exp (β * bond κ a n x) * ((σ * (β * κ ^ n * spin a n x ^ 2 / 2)) ^ l / l !) :=
    fun x => ((hasSum_exp _).summable).mul_left _
  refine (summable_sum (s := (univ : Finset (Conf ι n))) fun x _ => h x).congr fun l => ?_
  rw [abs_of_nonneg (mom_nonneg hκ.le a hβ n l)]
  unfold mom pw; rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
  rw [mul_pow]; ring

theorem mom_rec {κ σ : ℝ} (hκ : 0 < κ) (hσ : 1 ≤ σ) (hs : 2 * (κ * (σ + 1)) ≤ σ) (a : ι → ℝ)
    (τ : ι ≃ ι) (h : ∀ i, a (τ i) = -a i) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    mom κ a β (n + 1) = Q κ (mom κ a β n) (mom κ a β n) := by
  funext m
  have g := mom_good hκ hσ a hβ n
  have h1 := hasSum_antidiagonal ((Q_main hκ hσ hs g g).1 m)
  refine (mom_succ κ a τ h β n m).unique ?_
  change HasSum _ (∑' z : ℕ × ℕ, S κ m z.1 z.2 * (mom κ a β n z.1 * mom κ a β n z.2))
  convert h1 using 2 with q
  rw [mul_sum, mul_sum]; refine sum_congr rfl fun z hz => ?_
  have hz : z.1 + z.2 = q := mem_antidiagonal.1 hz
  unfold S; rw [hz]; ring

end Dyson

/-! ## 4. One direction grows, all others shrink -/

open Filter Topology

namespace Dyson

/-- One direction (`X`) grows, all others (`Y`) shrink. If `X` stays bounded, then everything shrinks. -/
theorem cone {X Y : ℕ → ℝ} {α β γ δ a q μ C : ℝ} (hY : ∀ n, 0 ≤ Y n) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    (h1 : ∀ n, α * X n - β * Y n ≤ X (n + 1)) (h2 : ∀ n, Y (n + 1) ≤ γ * Y n + δ * X n)
    (hb : ∀ n, X n ≤ C) (ha : 0 < a) (hq : γ + δ * a ≤ q) (hq1 : q < 1) (hμ : 1 < μ)
    (hμ' : μ + β / a ≤ α) : (∀ n, X n ≤ a * Y n) ∧ ∀ n, Y n ≤ q ^ n * Y 0 := by
  have key : ∀ n, X n ≤ a * Y n := by
    by_contra! h
    obtain ⟨n, hn⟩ := h
    have x0 : 0 < X n := lt_of_le_of_lt (mul_nonneg ha.le (hY n)) hn
    have grow : ∀ k, a * Y (n + k) < X (n + k) ∧ μ ^ k * X n ≤ X (n + k) := by
      intro k
      induction k with
      | zero => exact ⟨hn, by simp⟩
      | succ k ih =>
        obtain ⟨i1, i2⟩ := ih
        have xk : 0 < X (n + k) := lt_of_lt_of_le (by positivity) i2
        have e1 := h1 (n + k)
        have e2 := h2 (n + k)
        have b1 : β * Y (n + k) ≤ β / a * X (n + k) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ ha]
          calc β * Y (n + k) * a = β * (a * Y (n + k)) := by ring
            _ ≤ β * X (n + k) := mul_le_mul_of_nonneg_left i1.le hβ
        have g1 : μ * X (n + k) ≤ X (n + (k + 1)) := by
          have : (μ + β / a) * X (n + k) ≤ α * X (n + k) := mul_le_mul_of_nonneg_right hμ' xk.le
          change _ ≤ X (n + k + 1); nlinarith
        have g2 : a * Y (n + (k + 1)) ≤ q * X (n + k) := by
          have t1 : a * Y (n + k + 1) ≤ a * (γ * Y (n + k) + δ * X (n + k)) :=
            mul_le_mul_of_nonneg_left e2 ha.le
          have t2 : γ * (a * Y (n + k)) ≤ γ * X (n + k) := mul_le_mul_of_nonneg_left i1.le hγ
          have t3 : (γ + δ * a) * X (n + k) ≤ q * X (n + k) := mul_le_mul_of_nonneg_right hq xk.le
          change a * Y (n + k + 1) ≤ _; nlinarith
        refine ⟨?_, ?_⟩
        · have : q * X (n + k) < μ * X (n + k) := mul_lt_mul_of_pos_right (by linarith) xk
          linarith
        · rw [pow_succ]
          have : μ * (μ ^ k * X n) ≤ μ * X (n + k) := mul_le_mul_of_nonneg_left i2 (by linarith)
          nlinarith
    have t := (tendsto_pow_atTop_atTop_of_one_lt hμ).eventually_gt_atTop (C / X n)
    obtain ⟨k, hk⟩ := t.exists
    rw [div_lt_iff₀ x0] at hk
    linarith [(grow k).2, hb (n + k)]
  refine ⟨key, fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have t1 := h2 n
    have t2 : δ * X n ≤ δ * (a * Y n) := mul_le_mul_of_nonneg_left (key n) hδ
    have t3 : (γ + δ * a) * Y n ≤ q * Y n := mul_le_mul_of_nonneg_right hq (hY n)
    have q0 : 0 ≤ q := le_trans (by positivity) hq
    have t4 : q * Y n ≤ q * (q ^ n * Y 0) := mul_le_mul_of_nonneg_left ih q0
    rw [pow_succ]; nlinarith

/-- Between a parameter that leaves the window at the top and one that leaves it at the bottom there is
one that never leaves it. -/
theorem survivor {B : Type} [TopologicalSpace B] [PreconnectedSpace B] (x : ℕ → B → ℝ)
    (hc : ∀ n, Continuous (x n)) (r : ℝ) (hr : 0 ≤ r)
    (hup : ∀ n b, (∀ k ≤ n, |x k b| ≤ r) → x n b = r → r < x (n + 1) b)
    (hdn : ∀ n b, (∀ k ≤ n, |x k b| ≤ r) → x n b = -r → x (n + 1) b < -r)
    (hp : ∃ p n, (∀ k < n, |x k p| ≤ r) ∧ r < x n p)
    (hq : ∃ p n, (∀ k < n, |x k p| ≤ r) ∧ x n p < -r) : ∃ b, ∀ n, |x n b| ≤ r := by
  by_contra! hno
  -- the first exit
  have first : ∀ b, ∃ n, (∀ k < n, |x k b| ≤ r) ∧ r < |x n b| := by
    intro b
    classical
    have h := hno b
    refine ⟨Nat.find h, fun k hk => not_lt.1 (Nat.find_min h hk), Nat.find_spec h⟩
  let U : Set B := {b | ∃ n, (∀ k < n, |x k b| ≤ r) ∧ r < x n b}
  let D : Set B := {b | ∃ n, (∀ k < n, |x k b| ≤ r) ∧ x n b < -r}
  have openU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro b ⟨n, h1, h2⟩
    have h3 : ∀ k < n, -r < x k b := by
      intro k hk
      rcases (abs_le.1 (h1 k hk)).1.lt_or_eq with h | h
      · exact h
      · exfalso
        have h4 := hdn k b (fun j hj => h1 j (lt_of_le_of_lt hj hk)) h.symm
        have h5 : -r ≤ r := (abs_le.1 (h1 k hk)).1.trans (abs_le.1 (h1 k hk)).2
        rcases (Nat.succ_le_of_lt hk).lt_or_eq with h6 | h6
        · linarith [(abs_le.1 (h1 (k + 1) h6)).1]
        · have : x n b < -r := by rw [← h6]; exact h4
          linarith
    have e1 : ∀ᶠ b' in 𝓝 b, r < x n b' := (hc n).continuousAt.eventually (lt_mem_nhds h2)
    have e2 : ∀ᶠ b' in 𝓝 b, ∀ k ∈ Finset.range n, -r < x k b' :=
      (Filter.eventually_all_finset _).2 fun k hk =>
        (hc k).continuousAt.eventually (lt_mem_nhds (h3 k (Finset.mem_range.1 hk)))
    filter_upwards [e1, e2] with b' f1 f2
    classical
    have h : ∃ n, r < x n b' := ⟨n, f1⟩
    refine ⟨Nat.find h, fun k hk => ?_, Nat.find_spec h⟩
    have k1 := not_lt.1 (Nat.find_min h hk)
    have k2 : k < n := lt_of_lt_of_le hk (Nat.find_min' h f1)
    exact abs_le.2 ⟨(f2 k (Finset.mem_range.2 k2)).le, k1⟩
  have openD : IsOpen D := by
    rw [isOpen_iff_mem_nhds]
    rintro b ⟨n, h1, h2⟩
    have h3 : ∀ k < n, x k b < r := by
      intro k hk
      rcases (abs_le.1 (h1 k hk)).2.lt_or_eq with h | h
      · exact h
      · exfalso
        have h4 := hup k b (fun j hj => h1 j (lt_of_le_of_lt hj hk)) h
        have h5 : -r ≤ r := (abs_le.1 (h1 k hk)).1.trans (abs_le.1 (h1 k hk)).2
        rcases (Nat.succ_le_of_lt hk).lt_or_eq with h6 | h6
        · linarith [(abs_le.1 (h1 (k + 1) h6)).2]
        · have : r < x n b := by rw [← h6]; exact h4
          linarith
    have e1 : ∀ᶠ b' in 𝓝 b, x n b' < -r := (hc n).continuousAt.eventually (gt_mem_nhds h2)
    have e2 : ∀ᶠ b' in 𝓝 b, ∀ k ∈ Finset.range n, x k b' < r :=
      (Filter.eventually_all_finset _).2 fun k hk =>
        (hc k).continuousAt.eventually (gt_mem_nhds (h3 k (Finset.mem_range.1 hk)))
    filter_upwards [e1, e2] with b' f1 f2
    classical
    have h : ∃ n, x n b' < -r := ⟨n, f1⟩
    refine ⟨Nat.find h, fun k hk => ?_, Nat.find_spec h⟩
    have k1 := not_lt.1 (Nat.find_min h hk)
    have k2 : k < n := lt_of_lt_of_le hk (Nat.find_min' h f1)
    exact abs_le.2 ⟨k1, (f2 k (Finset.mem_range.2 k2)).le⟩
  have cover : U ∪ D = Set.univ := by
    ext b; simp only [Set.mem_union, Set.mem_univ, iff_true]
    obtain ⟨n, h1, h2⟩ := first b
    rcases lt_abs.1 h2 with h | h
    · exact Or.inl ⟨n, h1, h⟩
    · exact Or.inr ⟨n, h1, by linarith⟩
  obtain ⟨b, ⟨n, h1, h2⟩, ⟨m, h3, h4⟩⟩ := nonempty_inter openU openD cover hp hq
  rcases lt_trichotomy n m with h | h | h
  · linarith [(abs_le.1 (h3 n h)).2]
  · subst h
    linarith
  · linarith [(abs_le.1 (h1 m h)).1]

/-- A parameter that starts on one side is driven out on this side. -/
theorem driven {x : ℕ → ℝ} {r ζ μ : ℝ} (hζ : 0 < ζ) (hμ : 1 < μ) (h0 : ζ ≤ x 0)
    (h : ∀ n, (∀ k ≤ n, |x k| ≤ r) → ζ ≤ x n → μ * x n ≤ x (n + 1)) :
    ∃ n, (∀ k < n, |x k| ≤ r) ∧ r < x n := by
  have ex : ∃ n, r < |x n| := by
    by_contra! hno
    have g : ∀ n, ζ ≤ x n ∧ μ ^ n * ζ ≤ x n := by
      intro n
      induction n with
      | zero => exact ⟨h0, by simpa using h0⟩
      | succ n ih =>
        have h1 := h n (fun k _ => hno k) ih.1
        have h2 : μ * ζ ≤ μ * x n := mul_le_mul_of_nonneg_left ih.1 (by linarith)
        have h3 : μ * (μ ^ n * ζ) ≤ μ * x n := mul_le_mul_of_nonneg_left ih.2 (by linarith)
        refine ⟨by nlinarith, by rw [pow_succ]; nlinarith⟩
    obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hμ).eventually_gt_atTop (r / ζ)).exists
    rw [div_lt_iff₀ hζ] at hk
    linarith [(g k).2, (abs_le.1 (hno k)).2]
  classical
  refine ⟨Nat.find ex, fun k hk => not_lt.1 (Nat.find_min ex hk), ?_⟩
  have hs := Nat.find_spec ex
  have hm := fun k (hk : k < Nat.find ex) => not_lt.1 (Nat.find_min ex hk)
  have g : ∀ n ≤ Nat.find ex, ζ ≤ x n := by
    intro n
    induction n with
    | zero => intro _; exact h0
    | succ n ih =>
      intro hn
      have h1 := h n (fun k hk => hm k (by omega)) (ih (by omega))
      have h2 := ih (by omega)
      nlinarith
  have := g _ le_rfl
  rwa [abs_of_pos (by linarith)] at hs

end Dyson

/-! ## 5. The region around the common limit -/

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson

/-- one doubling, normalised so that the constant term is one -/
noncomputable def step (κ : ℝ) (f : ℕ → ℝ) : ℕ → ℝ := (1 / Q κ f f 0) • Q κ f f

/-- The numbers of the proof: an approximate limit `bb`, the growing direction `v` with its functional
`ell`, weights `u`, and all constants, together with the inequalities between them. -/
structure Frame (κ : ℝ) where
  (σ qb lam ν ε Cu B Vs Vu Ls Nρ lρ rs ru rl eq rx ry R e0 eN E axx axy ayx ayy resx resy : ℝ)
  (bb v ell u : ℕ → ℝ)
  (N : ℕ)
  hκ : 0 < κ
  hσ : 1 ≤ σ
  hs : 2 * (κ * (σ + 1)) ≤ σ
  u_lo : ∀ l, σ ^ l ≤ u l
  u_hi : ∀ l, u l ≤ Cu * σ ^ l
  hCu : 0 ≤ Cu
  hqb : 0 < qb
  bb0 : bb 0 = 1
  v0 : v 0 = 0
  gbb : Gd (pw σ) bb
  gv : Gd (pw σ) v
  Lv : ∑ m ∈ range N, ell m * v m = 1
  hB : nr (pw σ) bb ≤ B
  hVs : nr (pw σ) v ≤ Vs
  hVu : nr u v ≤ Vu
  hLs0 : 0 ≤ Ls
  hLs : ∀ f, Gd (pw σ) f → |∑ m ∈ range N, ell m * f m| ≤ Ls * nr (pw σ) f
  -- the linear part shrinks everything except `v`
  main_u : ∀ y, Gd (pw σ) y → y 0 = 0 → ∑ m ∈ range N, ell m * y m = 0 →
    nr u ((2 / qb) • (Q κ bb y - Q κ bb y 0 • bb)) ≤ ν * nr u y
  main_l : ∀ y, Gd (pw σ) y → y 0 = 0 → ∑ m ∈ range N, ell m * y m = 0 →
    |∑ m ∈ range N, ell m * ((2 / qb) • (Q κ bb y - Q κ bb y 0 • bb)) m| ≤ ε * nr u y
  vec_u : nr u ((2 / qb) • (Q κ bb v - Q κ bb v 0 • bb) - lam • v) ≤ Nρ
  vec_l : |∑ m ∈ range N, ell m * ((2 / qb) • (Q κ bb v - Q κ bb v 0 • bb) - lam • v) m| ≤ lρ
  -- `bb` is almost a fixed point
  res_s : nr (pw σ) (Q κ bb bb - Q κ bb bb 0 • bb) ≤ rs
  res_u : nr u (Q κ bb bb - Q κ bb bb 0 • bb) ≤ ru
  res_l : |∑ m ∈ range N, ell m * (Q κ bb bb - Q κ bb bb 0 • bb) m| ≤ rl
  res_q : |Q κ bb bb 0 - qb| ≤ eq
  -- inequalities between the constants
  hrx : 0 ≤ rx
  hry : 0 ≤ ry
  hR : rx * Vs + ry ≤ R
  he0 : eq + κ / σ * ((2 * B + R) * R) ≤ e0
  he1 : e0 < qb
  heN : (rs + (2 * B + R) * R * (1 + κ / σ * B)) / (qb - e0) ≤ eN
  hE : (2 * R * (1 + κ / σ * B) + κ / σ * (2 * B + 2 * R) * eN) / (qb - e0)
    + e0 / (qb * (qb - e0)) * (2 * B * (1 + κ / σ * B)) ≤ E
  hE0 : 0 ≤ E
  hν : 0 ≤ ν
  hε : 0 ≤ ε
  haxx : lρ + Ls * E * Vs ≤ axx
  haxy : ε + Ls * E ≤ axy
  hayy : ν + Cu * E + Vu * (ε + Ls * E) ≤ ayy
  hayx : Nρ + Cu * E * Vs + Vu * (lρ + Ls * E * Vs) ≤ ayx
  hresx : rl / (qb - e0) ≤ resx
  hresy : ru / (qb - e0) + Vu * (rl / (qb - e0)) ≤ resy
  hinv : ayy * ry + ayx * rx + resy ≤ ry

namespace Frame

variable {κ : ℝ} (F : Frame κ)

/-- the functional that measures the growing direction -/
noncomputable def L (f : ℕ → ℝ) : ℝ := ∑ m ∈ range F.N, F.ell m * f m

/-- the rest -/
noncomputable def P (f : ℕ → ℝ) : ℕ → ℝ := f - F.L f • F.v

theorem L_add (f g : ℕ → ℝ) : F.L (f + g) = F.L f + F.L g := by
  unfold L; rw [← sum_add_distrib]; refine sum_congr rfl fun m _ => ?_; simp only [Pi.add_apply]; ring

theorem L_smul (c : ℝ) (f : ℕ → ℝ) : F.L (c • f) = c * F.L f := by
  unfold L; rw [mul_sum]; refine sum_congr rfl fun m _ => ?_; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem L_sub (f g : ℕ → ℝ) : F.L (f - g) = F.L f - F.L g := by
  unfold L; rw [← sum_sub_distrib]; refine sum_congr rfl fun m _ => ?_; simp only [Pi.sub_apply]; ring

theorem L_v : F.L F.v = 1 := F.Lv

theorem L_P (f : ℕ → ℝ) : F.L (F.P f) = 0 := by unfold P; rw [L_sub, L_smul, L_v]; ring

theorem split (f : ℕ → ℝ) : f = F.L f • F.v + F.P f := by unfold P; abel

theorem pw0 (l : ℕ) : 0 < pw F.σ l := pw_pos F.hσ l
theorem u0 (l : ℕ) : 0 < F.u l := lt_of_lt_of_le (F.pw0 l) (F.u_lo l)

theorem good_u {f : ℕ → ℝ} (h : Gd (pw F.σ) f) : Gd F.u f :=
  Summable.of_nonneg_of_le (fun l => mul_nonneg (F.u0 l).le (abs_nonneg _))
    (fun l => by
      have := mul_le_mul_of_nonneg_right (F.u_hi l) (abs_nonneg (f l))
      calc _ ≤ F.Cu * F.σ ^ l * |f l| := this
        _ = F.Cu * (pw F.σ l * |f l|) := by unfold pw; ring) (Summable.mul_left F.Cu h)

theorem nr_u_le {f : ℕ → ℝ} (h : Gd (pw F.σ) f) : nr F.u f ≤ F.Cu * nr (pw F.σ) f := by
  unfold nr; rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun l => ?_) (F.good_u h) (Summable.mul_left F.Cu h)
  have := mul_le_mul_of_nonneg_right (F.u_hi l) (abs_nonneg (f l))
  calc _ ≤ F.Cu * F.σ ^ l * |f l| := this
    _ = F.Cu * (pw F.σ l * |f l|) := by unfold pw; ring

theorem nr_le_u {f : ℕ → ℝ} (h : Gd (pw F.σ) f) : nr (pw F.σ) f ≤ nr F.u f :=
  Summable.tsum_le_tsum (fun l => mul_le_mul_of_nonneg_right (F.u_lo l) (abs_nonneg _)) h (F.good_u h)

theorem good_P {f : ℕ → ℝ} (h : Gd (pw F.σ) f) : Gd (pw F.σ) (F.P f) := h.sub F.pw0 (F.gv.smul _)

theorem P_zero {f : ℕ → ℝ} (h : f 0 = 0) : F.P f 0 = 0 := by
  change f 0 - F.L f * F.v 0 = 0; rw [h, F.v0]; ring

theorem size_le {f : ℕ → ℝ} (h : Gd (pw F.σ) f) :
    nr (pw F.σ) f ≤ |F.L f| * F.Vs + nr F.u (F.P f) := by
  conv_lhs => rw [F.split f]
  refine (nr_add_le F.pw0 (F.gv.smul _) (F.good_P h)).trans (add_le_add ?_ (F.nr_le_u (F.good_P h)))
  rw [nr_smul]; exact mul_le_mul_of_nonneg_left F.hVs (abs_nonneg _)

theorem B0 : 0 ≤ F.B := (nr_nonneg F.pw0).trans F.hB
theorem Vs0 : 0 ≤ F.Vs := (nr_nonneg F.pw0).trans F.hVs
theorem Vu0 : 0 ≤ F.Vu := (nr_nonneg F.u0).trans F.hVu
theorem R0 : 0 ≤ F.R := (add_nonneg (mul_nonneg F.hrx F.Vs0) F.hry).trans F.hR
theorem c0 : 0 ≤ κ / F.σ := div_nonneg F.hκ.le (by linarith [F.hσ])
theorem q0 : 0 < F.qb - F.e0 := sub_pos.2 F.he1

theorem Qgood {f g : ℕ → ℝ} (hf : Gd (pw F.σ) f) (hg : Gd (pw F.σ) g) : Gd (pw F.σ) (Q κ f g) :=
  (Q_main F.hκ F.hσ F.hs hf hg).2.1
theorem Qle {f g : ℕ → ℝ} (hf : Gd (pw F.σ) f) (hg : Gd (pw F.σ) g) :
    nr (pw F.σ) (Q κ f g) ≤ nr (pw F.σ) f * nr (pw F.σ) g := (Q_main F.hκ F.hσ F.hs hf hg).2.2

/-- the piece `Q f g - (Q f g)₀ c` -/
noncomputable def T (f g c : ℕ → ℝ) : ℕ → ℝ := Q κ f g - Q κ f g 0 • c

omit F in
theorem T_good (F : Frame κ) {f g c : ℕ → ℝ} (hf : Gd (pw F.σ) f) (hg : Gd (pw F.σ) g) (hc : Gd (pw F.σ) c) :
    Gd (pw F.σ) (T (κ := κ) f g c) := (F.Qgood hf hg).sub F.pw0 (hc.smul _)

omit F in
theorem T_le (F : Frame κ) {f g c : ℕ → ℝ} (hf : Gd (pw F.σ) f) (hg : Gd (pw F.σ) g) (hc : Gd (pw F.σ) c)
    (h0 : g 0 = 0) {a b : ℝ} (ha : nr (pw F.σ) f ≤ a) (hb : nr (pw F.σ) c ≤ b) :
    nr (pw F.σ) (T (κ := κ) f g c) ≤ a * (1 + κ / F.σ * b) * nr (pw F.σ) g := by
  have n1 := nr_nonneg (f := f) F.pw0
  have n2 := nr_nonneg (f := g) F.pw0
  have n3 := nr_nonneg (f := c) F.pw0
  have c1 := F.c0
  have h1 := nr_sub_le F.pw0 (F.Qgood hf hg) (hc.smul (Q κ f g 0))
  rw [nr_smul] at h1
  have h2 := F.Qle hf hg
  have h3 := Q_zero_le F.hκ F.hσ F.hs hf hg h0
  have h4 : |Q κ f g 0| * nr (pw F.σ) c ≤ κ / F.σ * (a * nr (pw F.σ) g) * b := by
    refine mul_le_mul (h3.trans ?_) hb n3 (by have := n1.trans ha; positivity)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha n2) c1
  have h5 : nr (pw F.σ) f * nr (pw F.σ) g ≤ a * nr (pw F.σ) g := mul_le_mul_of_nonneg_right ha n2
  change nr (pw F.σ) (Q κ f g - Q κ f g 0 • c) ≤ _
  nlinarith

/-- the small region around the approximate limit -/
def In (b : ℕ → ℝ) : Prop :=
  Gd (pw F.σ) b ∧ b 0 = 1 ∧ |F.L (b - F.bb)| ≤ F.rx ∧ nr F.u (F.P (b - F.bb)) ≤ F.ry

variable {F}

theorem In.sub_good {b : ℕ → ℝ} (h : F.In b) : Gd (pw F.σ) (b - F.bb) := h.1.sub F.pw0 F.gbb
theorem In.sub_zero {b : ℕ → ℝ} (h : F.In b) : (b - F.bb) 0 = 0 := by
  change b 0 - F.bb 0 = 0; rw [h.2.1, F.bb0]; ring

theorem In.near {b : ℕ → ℝ} (h : F.In b) : nr (pw F.σ) (b - F.bb) ≤ F.R := by
  refine (F.size_le h.sub_good).trans (le_trans ?_ F.hR)
  exact add_le_add (mul_le_mul_of_nonneg_right h.2.2.1 F.Vs0) h.2.2.2

/-- the approximate limit plus a small error is not larger than it should be -/
theorem sum_le {f g : ℕ → ℝ} (gf : Gd (pw F.σ) f) (gg : Gd (pw F.σ) g) {r s : ℝ}
    (hf : nr (pw F.σ) (f - F.bb) ≤ r) (hg : nr (pw F.σ) (g - F.bb) ≤ s) :
    nr (pw F.σ) (f + g) ≤ 2 * F.B + r + s := by
  have e : f + g = (f - F.bb) + ((g - F.bb) + (F.bb + F.bb)) := by abel
  have g1 := gf.sub F.pw0 F.gbb
  have g2 := gg.sub F.pw0 F.gbb
  have g3 := F.gbb.add F.pw0 F.gbb
  rw [e]
  have h1 := nr_add_le F.pw0 g1 (g2.add F.pw0 g3)
  have h2 := nr_add_le F.pw0 g2 g3
  have h3 := nr_add_le F.pw0 F.gbb F.gbb
  linarith [F.hB]

theorem self_zero : nr (pw F.σ) (F.bb - F.bb) ≤ 0 := by
  rw [sub_self]; unfold nr; simp

/-- difference of two squares -/
theorem Q_diff {f g : ℕ → ℝ} (gf : Gd (pw F.σ) f) (gg : Gd (pw F.σ) g) :
    Q κ f f - Q κ g g = Q κ (f + g) (f - g) := by
  have h1 := Q_add_left F.hκ F.hσ F.hs gf gg (gf.sub F.pw0 gg)
  have h2 : ∀ a, Gd (pw F.σ) a → Q κ a (f - g) = Q κ a f - Q κ a g := by
    intro a ha
    have := Q_add_right F.hκ F.hσ F.hs ha gf (gg.smul (-1))
    rw [Q_smul_right, neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
    exact this
  rw [h1, h2 f gf, h2 g gg, Q_comm g f]; abel

theorem In.q_near {b : ℕ → ℝ} (h : F.In b) : |Q κ b b 0 - F.qb| ≤ F.e0 := by
  have h1 := congrFun (Q_diff h.1 F.gbb) 0
  have h2 := Q_zero_le F.hκ F.hσ F.hs (h.1.add F.pw0 F.gbb) h.sub_good h.sub_zero
  have h3 := sum_le h.1 F.gbb h.near (self_zero (F := F))
  have c1 := F.c0
  have h4 : nr (pw F.σ) (b + F.bb) * nr (pw F.σ) (b - F.bb) ≤ (2 * F.B + F.R) * F.R :=
    mul_le_mul (by linarith) h.near (nr_nonneg F.pw0) (by linarith [F.B0, F.R0])
  have h5 : |Q κ b b 0 - Q κ F.bb F.bb 0| ≤ κ / F.σ * ((2 * F.B + F.R) * F.R) := by
    have e : Q κ b b 0 - Q κ F.bb F.bb 0 = Q κ (b + F.bb) (b - F.bb) 0 := h1
    rw [e]; exact h2.trans (mul_le_mul_of_nonneg_left h4 c1)
  have := abs_add_le (Q κ b b 0 - Q κ F.bb F.bb 0) (Q κ F.bb F.bb 0 - F.qb)
  rw [sub_add_sub_cancel] at this
  linarith [F.res_q, F.he0]

theorem In.q_pos {b : ℕ → ℝ} (h : F.In b) : F.qb - F.e0 ≤ Q κ b b 0 := by
  linarith [(abs_le.1 h.q_near).1]

theorem In.step_zero {b : ℕ → ℝ} (h : F.In b) : step κ b 0 = 1 := by
  have := h.q_pos; have := F.q0
  change 1 / Q κ b b 0 * Q κ b b 0 = 1
  rw [one_div, inv_mul_cancel₀ (by linarith)]

theorem In.step_good {b : ℕ → ℝ} (h : F.In b) : Gd (pw F.σ) (step κ b) := (F.Qgood h.1 h.1).smul _

/-- one step from the region, compared with the approximate limit -/
theorem In.step_sub {b : ℕ → ℝ} (h : F.In b) : step κ b - F.bb
    = (1 / Q κ b b 0) • (T (κ := κ) (b + F.bb) (b - F.bb) F.bb + T (κ := κ) F.bb F.bb F.bb) := by
  have h1 := h.q_pos; have h2 := F.q0
  have h3 : Q κ b b 0 ≠ 0 := by linarith
  have h4 := Q_diff h.1 F.gbb
  have h5 := congrFun h4 0
  unfold T
  rw [← h4]
  have h6 : Q κ (b + F.bb) (b - F.bb) 0 = Q κ b b 0 - Q κ F.bb F.bb 0 := h5.symm
  funext m
  simp only [step, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp; ring

theorem In.step_near {b : ℕ → ℝ} (h : F.In b) : nr (pw F.σ) (step κ b - F.bb) ≤ F.eN := by
  rw [h.step_sub, nr_smul]
  have h1 := h.q_pos; have h2 := F.q0
  have g1 := T_good F (h.1.add F.pw0 F.gbb) h.sub_good F.gbb
  have g2 := T_good F F.gbb F.gbb F.gbb
  have h3 := nr_add_le F.pw0 g1 g2
  have h4 := T_le F (h.1.add F.pw0 F.gbb) h.sub_good F.gbb h.sub_zero
    (a := 2 * F.B + F.R) (by linarith [sum_le h.1 F.gbb h.near (self_zero (F := F))]) F.hB
  have h5 : nr (pw F.σ) (T (κ := κ) F.bb F.bb F.bb) ≤ F.rs := F.res_s
  have B0 := F.B0; have R0 := F.R0; have c1 := F.c0
  have h6 : (2 * F.B + F.R) * (1 + κ / F.σ * F.B) * nr (pw F.σ) (b - F.bb)
      ≤ (2 * F.B + F.R) * (1 + κ / F.σ * F.B) * F.R :=
    mul_le_mul_of_nonneg_left h.near (by positivity)
  refine le_trans ?_ F.heN
  rw [abs_of_nonneg (by have : 0 < Q κ b b 0 := by linarith
                        positivity), div_mul_eq_mul_div, one_mul]
  refine div_le_div₀ ?_ (by linarith) h2 h1
  have : 0 ≤ F.rs := (nr_nonneg F.pw0).trans h5
  positivity

/-- The main estimate: the change of the difference of two magnets in one doubling. -/
theorem main {b b' c δ : ℕ → ℝ} (hb : F.In b) (hb' : F.In b') (gc : Gd (pw F.σ) c)
    (hc : nr (pw F.σ) (c - F.bb) ≤ F.eN) (gδ : Gd (pw F.σ) δ) (δ0 : δ 0 = 0) :
    |F.L ((1 / Q κ b b 0) • T (κ := κ) (b + b') δ c) - F.lam * F.L δ|
        ≤ F.axx * |F.L δ| + F.axy * nr F.u (F.P δ)
      ∧ nr F.u (F.P ((1 / Q κ b b 0) • T (κ := κ) (b + b') δ c))
        ≤ F.ayy * nr F.u (F.P δ) + F.ayx * |F.L δ| := by
  set q := Q κ b b 0 with hq
  have q1 := hb.q_pos; have q2 := F.q0
  have q3 : 0 < q := by linarith
  have c1 := F.c0; have B0 := F.B0; have R0 := F.R0; have eN0 : 0 ≤ F.eN := (nr_nonneg F.pw0).trans hc
  have Nδ0 := nr_nonneg (f := δ) F.pw0
  -- the linear part and the error
  let M : (ℕ → ℝ) → ℕ → ℝ := fun f => (2 / F.qb) • (Q κ F.bb f - Q κ F.bb f 0 • F.bb)
  let G := b + b' - (F.bb + F.bb)
  have gsum := hb.1.add F.pw0 hb'.1
  have gbb2 := F.gbb.add F.pw0 F.gbb
  have gG : Gd (pw F.σ) G := gsum.sub F.pw0 gbb2
  let Err : ℕ → ℝ := (1 / q) • (T (κ := κ) G δ F.bb - Q κ (b + b') δ 0 • (c - F.bb))
    + (1 / q - 1 / F.qb) • T (κ := κ) (F.bb + F.bb) δ F.bb
  have gcb := gc.sub F.pw0 F.gbb
  have gErr1 : Gd (pw F.σ) (T (κ := κ) G δ F.bb - Q κ (b + b') δ 0 • (c - F.bb)) :=
    (T_good F gG gδ F.gbb).sub F.pw0 (gcb.smul _)
  have gErr : Gd (pw F.σ) Err := (gErr1.smul _).add F.pw0 ((T_good F gbb2 gδ F.gbb).smul _)
  have eD : (1 / q) • T (κ := κ) (b + b') δ c = M δ + Err := by
    have s1 : Q κ (b + b') δ = Q κ G δ + Q κ (F.bb + F.bb) δ := by
      rw [← Q_add_left F.hκ F.hσ F.hs gG gbb2 gδ]; congr 1; exact (sub_add_cancel _ _).symm
    have s2 : Q κ (F.bb + F.bb) δ = Q κ F.bb δ + Q κ F.bb δ := Q_add_left F.hκ F.hσ F.hs F.gbb F.gbb gδ
    have hqb := F.hqb.ne'
    have hq0 := q3.ne'
    funext m
    have s1m := congrFun s1 m; have s2m := congrFun s2 m
    have s10 := congrFun s1 0; have s20 := congrFun s2 0
    simp only [Pi.add_apply] at s1m s2m s10 s20
    simp only [M, Err, T, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [s1m, s2m, s10, s20]; field_simp; ring
  have G_le : nr (pw F.σ) G ≤ 2 * F.R := by
    have e : G = (b - F.bb) + (b' - F.bb) := by simp only [G]; abel
    rw [e]; linarith [nr_add_le F.pw0 hb.sub_good hb'.sub_good, hb.near, hb'.near]
  have sum_b : nr (pw F.σ) (b + b') ≤ 2 * F.B + 2 * F.R := by
    linarith [sum_le hb.1 hb'.1 hb.near hb'.near]
  have Err_le : nr (pw F.σ) Err ≤ F.E * nr (pw F.σ) δ := by
    have t1 := T_le F gG gδ F.gbb δ0 G_le F.hB
    have t2 := T_le F gbb2 gδ F.gbb δ0 (a := 2 * F.B) (by linarith [nr_add_le F.pw0 F.gbb F.gbb, F.hB]) F.hB
    have t3 := Q_zero_le F.hκ F.hσ F.hs gsum gδ δ0
    have t4 : |Q κ (b + b') δ 0| * nr (pw F.σ) (c - F.bb)
        ≤ κ / F.σ * ((2 * F.B + 2 * F.R) * nr (pw F.σ) δ) * F.eN := by
      refine mul_le_mul (t3.trans ?_) hc (nr_nonneg F.pw0) (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sum_b Nδ0) c1
    have t5 := nr_add_le F.pw0 (gErr1.smul (1 / q)) ((T_good F gbb2 gδ F.gbb).smul (1 / q - 1 / F.qb))
    have t6 := nr_sub_le F.pw0 (T_good F gG gδ F.gbb) (gcb.smul (Q κ (b + b') δ 0))
    rw [nr_smul, nr_smul] at t5; rw [nr_smul] at t6
    have q4 : |1 / q| ≤ 1 / (F.qb - F.e0) := by
      rw [abs_of_pos (by positivity)]; exact one_div_le_one_div_of_le q2 q1
    have q5 : |1 / q - 1 / F.qb| ≤ F.e0 / (F.qb * (F.qb - F.e0)) := by
      have hqb := F.hqb
      rw [div_sub_div _ _ q3.ne' hqb.ne', one_mul, mul_one, abs_div, abs_of_pos (mul_pos q3 hqb)]
      have := hb.q_near
      rw [abs_sub_comm] at this
      refine div_le_div₀ ((abs_nonneg _).trans this) this (by positivity) ?_
      rw [mul_comm q]; exact mul_le_mul_of_nonneg_left q1 hqb.le
    have t7 : |1 / q| * nr (pw F.σ) (T (κ := κ) G δ F.bb - Q κ (b + b') δ 0 • (c - F.bb))
        ≤ 1 / (F.qb - F.e0) * ((2 * F.R * (1 + κ / F.σ * F.B) + κ / F.σ * (2 * F.B + 2 * F.R) * F.eN)
          * nr (pw F.σ) δ) := by
      refine mul_le_mul q4 (by linarith) (nr_nonneg F.pw0) (by positivity)
    have t8 : |1 / q - 1 / F.qb| * nr (pw F.σ) (T (κ := κ) (F.bb + F.bb) δ F.bb)
        ≤ F.e0 / (F.qb * (F.qb - F.e0)) * (2 * F.B * (1 + κ / F.σ * F.B) * nr (pw F.σ) δ) :=
      mul_le_mul q5 t2 (nr_nonneg F.pw0) ((abs_nonneg _).trans q5)
    have t9 := mul_le_mul_of_nonneg_right F.hE Nδ0
    calc nr (pw F.σ) Err ≤ _ := t5
      _ ≤ _ := add_le_add t7 t8
      _ = ((2 * F.R * (1 + κ / F.σ * F.B) + κ / F.σ * (2 * F.B + 2 * F.R) * F.eN) / (F.qb - F.e0)
          + F.e0 / (F.qb * (F.qb - F.e0)) * (2 * F.B * (1 + κ / F.σ * F.B))) * nr (pw F.σ) δ := by ring
      _ ≤ _ := t9
  -- coordinates
  set x := F.L δ with hx
  set y := F.P δ with hy
  have gy : Gd (pw F.σ) y := F.good_P gδ
  have y0 : y 0 = 0 := F.P_zero δ0
  have Ly : F.L y = 0 := F.L_P δ
  have Y0 := nr_nonneg (f := y) F.u0
  have size : nr (pw F.σ) δ ≤ |x| * F.Vs + nr F.u y := F.size_le gδ
  let ρ := M F.v - F.lam • F.v
  have gM : ∀ f, Gd (pw F.σ) f → Gd (pw F.σ) (M f) := fun f hf =>
    ((F.Qgood F.gbb hf).sub F.pw0 (F.gbb.smul _)).smul _
  have gρ : Gd (pw F.σ) ρ := (gM _ F.gv).sub F.pw0 (F.gv.smul _)
  have eM : M δ = x • (F.lam • F.v + ρ) + M y := by
    have s1 : Q κ F.bb δ = x • Q κ F.bb F.v + Q κ F.bb y := by
      rw [← Q_smul_right, ← Q_add_right F.hκ F.hσ F.hs F.gbb (F.gv.smul _) gy]
      congr 1; exact F.split δ
    funext m
    have s1m := congrFun s1 m; have s10 := congrFun s1 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at s1m s10
    simp only [M, ρ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [s1m, s10]; ring
  have m1 : nr F.u (M y) ≤ F.ν * nr F.u y := F.main_u y gy y0 Ly
  have m2 : |F.L (M y)| ≤ F.ε * nr F.u y := F.main_l y gy y0 Ly
  have r1 : nr F.u ρ ≤ F.Nρ := F.vec_u
  have r2 : |F.L ρ| ≤ F.lρ := F.vec_l
  have r3 : |F.L Err| ≤ F.Ls * (F.E * (|x| * F.Vs + nr F.u y)) :=
    (F.hLs Err gErr).trans (mul_le_mul_of_nonneg_left
      (Err_le.trans (mul_le_mul_of_nonneg_left size F.hE0)) F.hLs0)
  have r4 : nr F.u Err ≤ F.Cu * (F.E * (|x| * F.Vs + nr F.u y)) :=
    (F.nr_u_le gErr).trans (mul_le_mul_of_nonneg_left
      (Err_le.trans (mul_le_mul_of_nonneg_left size F.hE0)) F.hCu)
  have eL : F.L ((1 / q) • T (κ := κ) (b + b') δ c) - F.lam * x
      = x * F.L ρ + F.L (M y) + F.L Err := by
    rw [eD, L_add, eM, L_add, L_smul, L_add, L_smul, L_v]; ring
  have x_abs := abs_nonneg x
  have est1 : |F.L ((1 / q) • T (κ := κ) (b + b') δ c) - F.lam * x|
      ≤ (F.lρ + F.Ls * F.E * F.Vs) * |x| + (F.ε + F.Ls * F.E) * nr F.u y := by
    rw [eL]
    have h1 := abs_add_three (x * F.L ρ) (F.L (M y)) (F.L Err)
    have h2 : |x * F.L ρ| ≤ |x| * F.lρ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left r2 x_abs
    linarith
  refine ⟨est1.trans (add_le_add (mul_le_mul_of_nonneg_right F.haxx x_abs)
    (mul_le_mul_of_nonneg_right F.haxy Y0)), ?_⟩
  set x' := F.L ((1 / q) • T (κ := κ) (b + b') δ c) with hx'
  have eP : F.P ((1 / q) • T (κ := κ) (b + b') δ c)
      = (x • ρ + M y) + (Err + (-(x' - F.lam * x)) • F.v) := by
    unfold P; rw [← hx', eD, eM]
    funext m; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [eP]
  have g1 := (F.good_u gρ).smul x
  have g2 := F.good_u (gM y gy)
  have g3 := F.good_u gErr
  have g4 := (F.good_u F.gv).smul (-(x' - F.lam * x))
  have h1 := nr_add_le F.u0 (g1.add F.u0 g2) (g3.add F.u0 g4)
  have h2 := nr_add_le F.u0 g1 g2
  have h3 := nr_add_le F.u0 g3 g4
  rw [nr_smul] at h2 h3
  rw [abs_neg] at h3
  have h4 : |x| * nr F.u ρ ≤ |x| * F.Nρ := mul_le_mul_of_nonneg_left r1 x_abs
  have h5 : |x' - F.lam * x| * nr F.u F.v
      ≤ ((F.lρ + F.Ls * F.E * F.Vs) * |x| + (F.ε + F.Ls * F.E) * nr F.u y) * F.Vu :=
    mul_le_mul est1 F.hVu (nr_nonneg F.u0) ((abs_nonneg _).trans est1)
  have h6 := mul_le_mul_of_nonneg_right F.hayy Y0
  have h7 := mul_le_mul_of_nonneg_right F.hayx x_abs
  nlinarith

end Frame
end Dyson

/-! ## 6. Critical temperatures and the common limit -/

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson
namespace Frame

variable {κ : ℝ} {F : Frame κ}

theorem in_bb : F.In F.bb := by
  have z : F.bb - F.bb = 0 := sub_self _
  have L0 : F.L (0 : ℕ → ℝ) = 0 := by unfold L; simp
  refine ⟨F.gbb, F.bb0, ?_, ?_⟩
  · rw [z, L0, abs_zero]; exact F.hrx
  · rw [z]; unfold P; rw [L0, zero_smul, sub_zero]
    have : nr F.u (0 : ℕ → ℝ) = 0 := by unfold nr; simp
    rw [this]; exact F.hry

theorem T_diff {b b' : ℕ → ℝ} (h : F.In b) (h' : F.In b') : step κ b - step κ b'
    = (1 / Q κ b b 0) • T (κ := κ) (b + b') (b - b') (step κ b') := by
  have h1 := h.q_pos; have h1' := h'.q_pos; have h2 := F.q0
  have h3 : Q κ b b 0 ≠ 0 := by linarith
  have h3' : Q κ b' b' 0 ≠ 0 := by linarith
  have h4 := Q_diff h.1 h'.1
  have h5 := congrFun h4 0
  unfold T
  rw [← h4]
  have h6 : Q κ (b + b') (b - b') 0 = Q κ b b 0 - Q κ b' b' 0 := h5.symm
  funext m
  simp only [step, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp; ring

/-- In one doubling the difference of two magnets grows only in one direction. -/
theorem contract {b b' : ℕ → ℝ} (h : F.In b) (h' : F.In b') :
    |F.L (step κ b - step κ b') - F.lam * F.L (b - b')|
        ≤ F.axx * |F.L (b - b')| + F.axy * nr F.u (F.P (b - b'))
      ∧ nr F.u (F.P (step κ b - step κ b'))
        ≤ F.ayy * nr F.u (F.P (b - b')) + F.ayx * |F.L (b - b')| := by
  rw [T_diff h h']
  refine main h h' h'.step_good h'.step_near (h.1.sub F.pw0 h'.1) ?_
  change b 0 - b' 0 = 0; rw [h.2.1, h'.2.1]; ring

theorem axy0 : 0 ≤ F.axy := le_trans (add_nonneg F.hε (mul_nonneg F.hLs0 F.hE0)) F.haxy
theorem axx0 : 0 ≤ F.axx := by
  refine le_trans (add_nonneg ((abs_nonneg _).trans F.vec_l) ?_) F.haxx
  exact mul_nonneg (mul_nonneg F.hLs0 F.hE0) F.Vs0
theorem ayy0 : 0 ≤ F.ayy := by
  refine le_trans ?_ F.hayy
  have := F.Vu0; have := F.hν; have := F.hCu; have := F.hE0; have := F.hε; have := F.hLs0
  positivity
theorem ayx0 : 0 ≤ F.ayx := by
  refine le_trans ?_ F.hayx
  have := F.Vu0; have := F.hCu; have := F.hE0; have := F.hLs0; have := F.Vs0
  have h1 := (nr_nonneg F.u0).trans F.vec_u
  have h2 := (abs_nonneg _).trans F.vec_l
  positivity

/-- One step from the region: the growing coordinate, and the size of the rest. -/
theorem step_from {b : ℕ → ℝ} (h : F.In b) :
    |F.L (step κ b - F.bb) - F.lam * F.L (b - F.bb)|
        ≤ F.axx * |F.L (b - F.bb)| + F.axy * F.ry + F.resx
      ∧ nr F.u (F.P (step κ b - F.bb)) ≤ F.ry := by
  have eN0 : 0 ≤ F.eN := (nr_nonneg F.pw0).trans h.step_near
  have m := main h in_bb F.gbb ((self_zero (F := F)).trans eN0) h.sub_good h.sub_zero
  have h1 := h.q_pos; have h2 := F.q0
  have q3 : 0 < Q κ b b 0 := by linarith
  have w1 : |F.L (T (κ := κ) F.bb F.bb F.bb)| ≤ F.rl := F.res_l
  have w2 : nr F.u (T (κ := κ) F.bb F.bb F.bb) ≤ F.ru := F.res_u
  have gw := T_good F F.gbb F.gbb F.gbb
  have q4 : |1 / Q κ b b 0| ≤ 1 / (F.qb - F.e0) := by
    rw [abs_of_pos (by positivity)]; exact one_div_le_one_div_of_le h2 h1
  have w3 : |F.L ((1 / Q κ b b 0) • T (κ := κ) F.bb F.bb F.bb)| ≤ F.rl / (F.qb - F.e0) := by
    rw [L_smul, abs_mul]
    calc _ ≤ 1 / (F.qb - F.e0) * F.rl := mul_le_mul q4 w1 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have g1 := (T_good F (h.1.add F.pw0 F.gbb) h.sub_good F.gbb).smul (1 / Q κ b b 0)
  have g2 := gw.smul (1 / Q κ b b 0)
  have e : step κ b - F.bb = (1 / Q κ b b 0) • T (κ := κ) (b + F.bb) (b - F.bb) F.bb
      + (1 / Q κ b b 0) • T (κ := κ) F.bb F.bb F.bb := by rw [h.step_sub, smul_add]
  have x0 := abs_nonneg (F.L (b - F.bb))
  have Y0 := nr_nonneg (f := F.P (b - F.bb)) F.u0
  constructor
  · rw [e, L_add]
    have t := abs_add_le (F.L ((1 / Q κ b b 0) • T (κ := κ) (b + F.bb) (b - F.bb) F.bb)
      - F.lam * F.L (b - F.bb)) (F.L ((1 / Q κ b b 0) • T (κ := κ) F.bb F.bb F.bb))
    have t2 : F.axy * nr F.u (F.P (b - F.bb)) ≤ F.axy * F.ry := mul_le_mul_of_nonneg_left h.2.2.2 axy0
    rw [show F.L ((1 / Q κ b b 0) • T (κ := κ) (b + F.bb) (b - F.bb) F.bb)
      + F.L ((1 / Q κ b b 0) • T (κ := κ) F.bb F.bb F.bb) - F.lam * F.L (b - F.bb)
      = F.L ((1 / Q κ b b 0) • T (κ := κ) (b + F.bb) (b - F.bb) F.bb) - F.lam * F.L (b - F.bb)
        + F.L ((1 / Q κ b b 0) • T (κ := κ) F.bb F.bb F.bb) by ring]
    linarith [m.1, F.hresx]
  · have eP : F.P (step κ b - F.bb) = F.P ((1 / Q κ b b 0) • T (κ := κ) (b + F.bb) (b - F.bb) F.bb)
        + F.P ((1 / Q κ b b 0) • T (κ := κ) F.bb F.bb F.bb) := by
      rw [e]; unfold P; rw [L_add, add_smul]; abel
    rw [eP]
    have t := nr_add_le F.u0 (F.good_u (F.good_P g1)) (F.good_u (F.good_P g2))
    have t3 : nr F.u (F.P ((1 / Q κ b b 0) • T (κ := κ) F.bb F.bb F.bb)) ≤ F.resy := by
      refine le_trans ?_ F.hresy
      have s1 := nr_sub_le F.u0 (F.good_u g2)
        ((F.good_u F.gv).smul (F.L ((1 / Q κ b b 0) • T (κ := κ) F.bb F.bb F.bb)))
      rw [nr_smul, nr_smul] at s1
      have s2 : |1 / Q κ b b 0| * nr F.u (T (κ := κ) F.bb F.bb F.bb) ≤ F.ru / (F.qb - F.e0) := by
        calc _ ≤ 1 / (F.qb - F.e0) * F.ru := mul_le_mul q4 w2 (nr_nonneg F.u0) (by positivity)
          _ = _ := by ring
      have s3 : |F.L ((1 / Q κ b b 0) • T (κ := κ) F.bb F.bb F.bb)| * nr F.u F.v
          ≤ F.rl / (F.qb - F.e0) * F.Vu := mul_le_mul w3 F.hVu (nr_nonneg F.u0) ((abs_nonneg _).trans w3)
      unfold P; linarith
    have t4 : F.ayy * nr F.u (F.P (b - F.bb)) ≤ F.ayy * F.ry := mul_le_mul_of_nonneg_left h.2.2.2 ayy0
    have t5 : F.ayx * |F.L (b - F.bb)| ≤ F.ayx * F.rx := mul_le_mul_of_nonneg_left h.2.2.1 ayx0
    linarith [m.2, F.hinv]

theorem step_in {b : ℕ → ℝ} (h : F.In b) (hx : |F.L (step κ b - F.bb)| ≤ F.rx) : F.In (step κ b) :=
  ⟨h.step_good, h.step_zero, hx, (step_from h).2⟩

/-- Two magnets that stay in the region forever become equal, exponentially fast. -/
theorem same_limit {a q μ : ℝ} (ha : 0 < a) (hq : F.ayy + F.ayx * a ≤ q) (hq1 : q < 1) (hμ : 1 < μ)
    (hμ' : μ + F.axy / a ≤ F.lam - F.axx) {b b' : ℕ → ℕ → ℝ} (hb : ∀ n, F.In (b n)) (hb' : ∀ n, F.In (b' n))
    (sb : ∀ n, b (n + 1) = step κ (b n)) (sb' : ∀ n, b' (n + 1) = step κ (b' n)) (l : ℕ) :
    ∀ n, |b n l - b' n l| ≤ (a * F.Vs + 1) * (2 * F.ry) * q ^ n := by
  let X : ℕ → ℝ := fun n => |F.L (b n - b' n)|
  let Y : ℕ → ℝ := fun n => nr F.u (F.P (b n - b' n))
  have hY : ∀ n, 0 ≤ Y n := fun n => nr_nonneg F.u0
  have gd : ∀ n, Gd (pw F.σ) (b n - b' n) := fun n => (hb n).1.sub F.pw0 (hb' n).1
  have h1 : ∀ n, (F.lam - F.axx) * X n - F.axy * Y n ≤ X (n + 1) := by
    intro n
    have h := (contract (hb n) (hb' n)).1
    rw [← sb, ← sb'] at h
    have h2 := abs_sub_abs_le_abs_sub (F.lam * F.L (b n - b' n)) (F.L (b (n + 1) - b' (n + 1)))
    rw [abs_sub_comm (F.lam * _), abs_mul] at h2
    have h3 : F.lam * |F.L (b n - b' n)| ≤ |F.lam| * |F.L (b n - b' n)| :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
    change (F.lam - F.axx) * |F.L (b n - b' n)| - F.axy * nr F.u (F.P (b n - b' n))
      ≤ |F.L (b (n + 1) - b' (n + 1))|
    linarith
  have h2 : ∀ n, Y (n + 1) ≤ F.ayy * Y n + F.ayx * X n := by
    intro n
    have h := (contract (hb n) (hb' n)).2
    rw [← sb, ← sb'] at h; exact h
  have eq1 : ∀ n, b n - b' n = (b n - F.bb) - (b' n - F.bb) := fun n => by abel
  have hbd : ∀ n, X n ≤ 2 * F.rx := by
    intro n
    change |F.L (b n - b' n)| ≤ _
    rw [eq1, L_sub]
    have := abs_sub (F.L (b n - F.bb)) (F.L (b' n - F.bb))
    linarith [(hb n).2.2.1, (hb' n).2.2.1]
  have hY0 : Y 0 ≤ 2 * F.ry := by
    change nr F.u (F.P (b 0 - b' 0)) ≤ _
    have e : F.P (b 0 - b' 0) = F.P (b 0 - F.bb) - F.P (b' 0 - F.bb) := by
      rw [eq1]; unfold P; rw [L_sub (F := F) (b 0 - F.bb), sub_smul]; abel
    rw [e]
    have := nr_sub_le F.u0 (F.good_u (F.good_P (hb 0).sub_good)) (F.good_u (F.good_P (hb' 0).sub_good))
    linarith [(hb 0).2.2.2, (hb' 0).2.2.2]
  obtain ⟨k1, k2⟩ := cone hY axy0 ayx0 ayy0 h1 h2 hbd ha hq hq1 hμ hμ'
  intro n
  have q0 : 0 ≤ q := le_trans (add_nonneg ayy0 (mul_nonneg ayx0 ha.le)) hq
  have c1 := coord F.pw0 (gd n) l
  have c2 := F.size_le (gd n)
  have c3 : 1 ≤ pw F.σ l := by unfold pw; exact one_le_pow₀ F.hσ
  have c4 : |b n l - b' n l| ≤ pw F.σ l * |(b n - b' n) l| := by
    change |b n l - b' n l| ≤ pw F.σ l * |b n l - b' n l|
    nlinarith [abs_nonneg (b n l - b' n l)]
  have c5 : X n * F.Vs ≤ a * Y n * F.Vs := mul_le_mul_of_nonneg_right (k1 n) F.Vs0
  have c6 : Y n ≤ q ^ n * (2 * F.ry) := (k2 n).trans (mul_le_mul_of_nonneg_left hY0 (by positivity))
  have c7 : (a * F.Vs + 1) * Y n ≤ (a * F.Vs + 1) * (q ^ n * (2 * F.ry)) :=
    mul_le_mul_of_nonneg_left c6 (by have := F.Vs0; positivity)
  have c8 : |F.L (b n - b' n)| * F.Vs + nr F.u (F.P (b n - b' n)) = X n * F.Vs + Y n := rfl
  nlinarith

end Frame

/-! ### The magnets -/

section magnets
variable {ι : Type} [Fintype ι] [Nonempty ι]

omit [Fintype ι] in
theorem conf_nonempty (n : ℕ) : Nonempty (Conf ι n) := by
  induction n with
  | zero => exact inferInstanceAs (Nonempty ι)
  | succ n ih => have := ih; exact inferInstanceAs (Nonempty (Conf ι n × Conf ι n))

theorem mom_zero_pos (κ : ℝ) (a : ι → ℝ) (β : ℝ) (n : ℕ) : 0 < mom κ a β n 0 := by
  have := conf_nonempty (ι := ι) n
  unfold mom; exact sum_pos (fun x _ => by simp [Real.exp_pos]) univ_nonempty

/-- the normalised moments -/
noncomputable def hh (κ : ℝ) (a : ι → ℝ) (β : ℝ) (n : ℕ) : ℕ → ℝ := (1 / mom κ a β n 0) • mom κ a β n

theorem step_smul (κ : ℝ) {c : ℝ} (hc : c ≠ 0) (f : ℕ → ℝ) : step κ (c • f) = step κ f := by
  funext m
  change 1 / Q κ (c • f) (c • f) 0 * Q κ (c • f) (c • f) m = 1 / Q κ f f 0 * Q κ f f m
  rw [Q_smul_left, Q_smul_right]
  change 1 / (c * (c * Q κ f f 0)) * (c * (c * Q κ f f m)) = _
  field_simp

theorem hh_succ {κ σ : ℝ} (hκ : 0 < κ) (hσ : 1 ≤ σ) (hs : 2 * (κ * (σ + 1)) ≤ σ) (a : ι → ℝ)
    (τ : ι ≃ ι) (h : ∀ i, a (τ i) = -a i) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    hh κ a β (n + 1) = step κ (hh κ a β n) := by
  unfold hh
  rw [step_smul κ (by have := mom_zero_pos κ a β n; positivity)]
  unfold step; rw [← mom_rec hκ hσ hs a τ h hβ n]

omit [Nonempty ι] in
theorem mom_continuous (κ : ℝ) (a : ι → ℝ) (n l : ℕ) : Continuous fun β => mom κ a β n l := by
  unfold mom; fun_prop

theorem hh_continuous (κ : ℝ) (a : ι → ℝ) (n l : ℕ) : Continuous fun β => hh κ a β n l := by
  change Continuous fun β => 1 / mom κ a β n 0 * mom κ a β n l
  exact (continuous_const.div (mom_continuous κ a n 0) fun β => (mom_zero_pos κ a β n).ne').mul
    (mom_continuous κ a n l)

/-- Between a magnet that is a little too warm and one that is a little too cold there is a critical one:
it stays in the region forever. -/
theorem critical {κ : ℝ} (F : Frame κ) (a : ι → ℝ) (τ : ι ≃ ι) (h : ∀ i, a (τ i) = -a i) {β₁ β₂ : ℝ}
    (h1 : 0 < β₁) (h12 : β₁ ≤ β₂) (n₀ : ℕ) (hin : ∀ β ∈ Set.Icc β₁ β₂, F.In (hh κ a β n₀)) {ζ μ : ℝ} (hζ : 0 < ζ)
    (hζr : ζ ≤ F.rx) (hμ : 1 < μ) (hgrow : F.axy * F.ry + F.resx ≤ (F.lam - F.axx - μ) * ζ)
    (hlo : F.L (hh κ a β₁ n₀ - F.bb) ≤ -ζ) (hhi : ζ ≤ F.L (hh κ a β₂ n₀ - F.bb)) :
    ∃ β ∈ Set.Icc β₁ β₂, ∀ n, F.In (hh κ a β (n₀ + n)) := by
  let x : ℕ → Set.Icc β₁ β₂ → ℝ := fun n β => F.L (hh κ a β.1 (n₀ + n) - F.bb)
  have hc : ∀ n, Continuous (x n) := by
    intro n
    refine continuous_finsetSum _ fun m _ => continuous_const.mul ?_
    exact ((hh_continuous κ a (n₀ + n) m).comp continuous_subtype_val).sub continuous_const
  have pos : ∀ β : Set.Icc β₁ β₂, 0 ≤ β.1 := fun β => h1.le.trans β.2.1
  have next : ∀ n (β : Set.Icc β₁ β₂), hh κ a β.1 (n₀ + (n + 1)) = step κ (hh κ a β.1 (n₀ + n)) :=
    fun n β => hh_succ F.hκ F.hσ F.hs a τ h (pos β) (n₀ + n)
  have stay : ∀ n (β : Set.Icc β₁ β₂), (∀ k ≤ n, |x k β| ≤ F.rx) → F.In (hh κ a β.1 (n₀ + n)) := by
    intro n
    induction n with
    | zero => intro β _; exact hin β.1 β.2
    | succ n ih =>
      intro β hk
      have i1 := ih β fun k hk' => hk k (by omega)
      have i2 := hk (n + 1) le_rfl
      rw [next]; refine Frame.step_in i1 ?_
      have : x (n + 1) β = F.L (step κ (hh κ a β.1 (n₀ + n)) - F.bb) := by simp only [x]; rw [next]
      rwa [this] at i2
  -- growth of the unstable coordinate
  have axx0 := Frame.axx0 (F := F)
  have c0 : 0 < F.lam - F.axx - μ ∨ F.axy * F.ry + F.resx ≤ 0 := by
    by_contra! hcon
    nlinarith
  have est : ∀ n (β : Set.Icc β₁ β₂), (∀ k ≤ n, |x k β| ≤ F.rx) →
      |x (n + 1) β - F.lam * x n β| ≤ F.axx * |x n β| + F.axy * F.ry + F.resx := by
    intro n β hk
    have := (Frame.step_from (stay n β hk)).1
    simp only [x]; rw [next]; exact this
  have resx0 : 0 ≤ F.resx := le_trans (div_nonneg ((abs_nonneg _).trans F.res_l) F.q0.le) F.hresx
  have s0 : 0 ≤ F.axy * F.ry + F.resx := add_nonneg (mul_nonneg Frame.axy0 F.hry) resx0
  have c1 : 0 ≤ F.lam - F.axx - μ := by
    by_contra! hcon; nlinarith
  have up : ∀ n (β : Set.Icc β₁ β₂), (∀ k ≤ n, |x k β| ≤ F.rx) → ζ ≤ x n β → μ * x n β ≤ x (n + 1) β := by
    intro n β hk hx
    have e1 := (abs_le.1 (est n β hk)).1
    rw [abs_of_pos (hζ.trans_le hx)] at e1
    have e2 : (F.lam - F.axx - μ) * ζ ≤ (F.lam - F.axx - μ) * x n β := mul_le_mul_of_nonneg_left hx c1
    linarith
  have dn : ∀ n (β : Set.Icc β₁ β₂), (∀ k ≤ n, |x k β| ≤ F.rx) → ζ ≤ -x n β → μ * (-x n β) ≤ -x (n + 1) β := by
    intro n β hk hx
    have e1 := (abs_le.1 (est n β hk)).2
    rw [abs_of_neg (by linarith)] at e1
    have e2 : (F.lam - F.axx - μ) * ζ ≤ (F.lam - F.axx - μ) * (-x n β) := mul_le_mul_of_nonneg_left hx c1
    linarith
  have : PreconnectedSpace (Set.Icc β₁ β₂) := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨β, hβ⟩ := survivor x hc F.rx F.hrx
    (fun n β hk hx => by
      have := up n β hk (by rw [hx]; exact hζr)
      rw [hx] at this; nlinarith)
    (fun n β hk hx => by
      have := dn n β hk (by rw [hx, neg_neg]; exact hζr)
      rw [hx, neg_neg] at this; nlinarith)
    (by
      refine ⟨⟨β₂, h12, le_rfl⟩, ?_⟩
      exact driven (x := fun n => x n ⟨β₂, h12, le_rfl⟩) hζ hμ hhi fun n hk hx => up n _ hk hx)
    (by
      refine ⟨⟨β₁, le_rfl, h12⟩, ?_⟩
      obtain ⟨n, hn1, hn2⟩ := driven (x := fun n => -x n ⟨β₁, le_rfl, h12⟩) (r := F.rx) hζ hμ
        (by change ζ ≤ -F.L (hh κ a β₁ n₀ - F.bb); linarith)
        fun n hk hx => dn n _ (fun k hk' => by simpa using hk k hk') hx
      exact ⟨n, fun k hk => by simpa using hn1 k hk, by linarith⟩)
  exact ⟨β.1, β.2, fun n => stay n β fun k _ => hβ k⟩

omit [Nonempty ι] in
/-- the mean values in terms of the normalised moments -/
theorem mean_eq (κ : ℝ) (a : ι → ℝ) (β : ℝ) (n l : ℕ) :
    mean κ a β n (fun x => (β * κ ^ n * spin a n x ^ 2) ^ l) = 2 ^ l * l ! * hh κ a β n l := by
  have e0 : ∑ x : Conf ι n, Real.exp (β * bond κ a n x) = mom κ a β n 0 := by unfold mom; simp
  unfold mean; rw [e0]
  change _ = 2 ^ l * l ! * (1 / mom κ a β n 0 * mom κ a β n l)
  have e1 : ∑ x : Conf ι n, Real.exp (β * bond κ a n x) * (β * κ ^ n * spin a n x ^ 2) ^ l
      = 2 ^ l * l ! * mom κ a β n l := by
    unfold mom; rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
    have : (l ! : ℝ) ≠ 0 := by positivity
    rw [div_pow]; field_simp
  rw [e1]; ring

/-- There is at most one temperature with a given limit of the fluctuations. -/
theorem unique_temperature {κ : ℝ} (hκ : 0 ≤ κ) (a : ι → ℝ) (τ : ι ≃ ι) (h : ∀ i, a (τ i) = -a i) {w : ℝ}
    (hw : 0 < w) {β β' : ℝ} (hβ : 0 < β) (hβ' : 0 < β')
    (l1 : Tendsto (fun n => mean κ a β n fun x => (β * κ ^ n * spin a n x ^ 2) ^ 1) atTop (𝓝 w))
    (l2 : Tendsto (fun n => mean κ a β' n fun x => (β' * κ ^ n * spin a n x ^ 2) ^ 1) atTop (𝓝 w)) :
    β = β' := by
  have key : ∀ β β' : ℝ, 0 < β → β < β' →
      Tendsto (fun n => mean κ a β n fun x => (β * κ ^ n * spin a n x ^ 2) ^ 1) atTop (𝓝 w) →
      Tendsto (fun n => mean κ a β' n fun x => (β' * κ ^ n * spin a n x ^ 2) ^ 1) atTop (𝓝 w) → False := by
    intro β β' hβ hlt l1 l2
    have scale : ∀ b : ℝ, ∀ n, mean κ a b n (fun x => (b * κ ^ n * spin a n x ^ 2) ^ 1)
        = b * (κ ^ n * mean κ a b n fun x => (spin a n x ^ 2) ^ 1) := by
      intro b n; unfold mean
      rw [show b * (κ ^ n * ((∑ x : Conf ι n, Real.exp (b * bond κ a n x) * (spin a n x ^ 2) ^ 1)
        / ∑ x : Conf ι n, Real.exp (b * bond κ a n x)))
        = (b * κ ^ n * ∑ x : Conf ι n, Real.exp (b * bond κ a n x) * (spin a n x ^ 2) ^ 1)
        / ∑ x : Conf ι n, Real.exp (b * bond κ a n x) by ring, mul_sum]
      congr 1; refine sum_congr rfl fun x _ => ?_; ring
    have l3 : Tendsto (fun n => β' / β * mean κ a β n fun x => (β * κ ^ n * spin a n x ^ 2) ^ 1)
        atTop (𝓝 (β' / β * w)) := l1.const_mul _
    have h4 : β' / β * w ≤ w := by
      refine le_of_tendsto_of_tendsto' l3 l2 fun n => ?_
      rw [scale, scale]
      have m := mean_mono hκ a τ h hβ.le hlt.le n 1
      have : β' / β * (β * (κ ^ n * mean κ a β n fun x => (spin a n x ^ 2) ^ 1))
          = β' * (κ ^ n * mean κ a β n fun x => (spin a n x ^ 2) ^ 1) := by field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m (by positivity)) (hβ.trans hlt).le
    have h5 : 1 < β' / β := (one_lt_div hβ).2 hlt
    nlinarith
  rcases lt_trichotomy β β' with h | h | h
  · exact (key β β' hβ h l1 l2).elim
  · exact h
  · exact (key β' β hβ' h l2 l1).elim

end magnets
end Dyson

/-! ## 7. Linear part: estimates for infinitely many columns -/

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson

section
variable {κ σ : ℝ} (hκ : 0 < κ) (hσ : 1 ≤ σ) (hs : 2 * (κ * (σ + 1)) ≤ σ)

/-- the matrix of `Q bb` for a finite sequence `bb` -/
noncomputable def Kb (κ : ℝ) (bb : ℕ → ℝ) (K m p : ℕ) : ℝ := ∑ k ∈ range K, S κ m k p * bb k

theorem Kb_nonneg {bb : ℕ → ℝ} (hκ : 0 ≤ κ) (h0 : ∀ k, 0 ≤ bb k) (K m p : ℕ) : 0 ≤ Kb κ bb K m p :=
  sum_nonneg fun k _ => mul_nonneg (S_nonneg hκ m k p) (h0 k)

include hκ hσ hs in
/-- `Q bb y` as a sum over the columns -/
theorem Q_col {bb y : ℕ → ℝ} {K : ℕ} (hbb : ∀ k, K ≤ k → bb k = 0) (gb : Gd (pw σ) bb) (gy : Gd (pw σ) y)
    (m : ℕ) : HasSum (fun p => Kb κ bb K m p * y p) (Q κ bb y m) := by
  have h := (Q_main hκ hσ hs gb gy).1 m
  have h1 : HasSum (fun z : ℕ × ℕ => S κ m z.2 z.1 * (bb z.2 * y z.1)) (Q κ bb y m) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.2 h.hasSum
  refine h1.prod_fiberwise fun p => ?_
  have h2 : HasSum (fun k => S κ m k p * (bb k * y p)) (∑ k ∈ range K, S κ m k p * (bb k * y p)) :=
    hasSum_sum_of_ne_finset_zero fun k hk => by rw [hbb k (by simpa using hk)]; ring
  convert h2 using 1
  unfold Kb; rw [sum_mul]; refine sum_congr rfl fun k _ => ?_; ring

/-- the columns of the linear part without the growing direction -/
noncomputable def Rm (κ qb lam : ℝ) (bb v ell : ℕ → ℝ) (K m p : ℕ) : ℝ :=
  2 / qb * (Kb κ bb K m p - Kb κ bb K 0 p * bb m) - lam * v m * ell p

include hκ hσ hs in
theorem linear_col {bb v ell y : ℕ → ℝ} {K N : ℕ} (hbb : ∀ k, K ≤ k → bb k = 0) (gb : Gd (pw σ) bb)
    (hell : ∀ p, N ≤ p → ell p = 0) (gy : Gd (pw σ) y) (Ly : ∑ m ∈ range N, ell m * y m = 0) (qb lam : ℝ)
    (m : ℕ) : HasSum (fun p => Rm κ qb lam bb v ell K m p * y p)
      (((2 / qb) • (Q κ bb y - Q κ bb y 0 • bb)) m) := by
  have h1 := Q_col hκ hσ hs hbb gb gy m
  have h2 := Q_col hκ hσ hs hbb gb gy 0
  have h3 : HasSum (fun p => ell p * y p) 0 := by
    rw [← Ly]; exact hasSum_sum_of_ne_finset_zero fun k hk => by rw [hell k (by simpa using hk)]; ring
  have h4 := ((h1.sub (h2.mul_right (bb m))).mul_left (2 / qb)).sub (h3.mul_left (lam * v m))
  have e1 : (fun p => Rm κ qb lam bb v ell K m p * y p) = fun b => 2 / qb * (Kb κ bb K m b * y b
      - Kb κ bb K 0 b * y b * bb m) - lam * v m * (ell b * y b) := by funext p; unfold Rm; ring
  have e2 : ((2 / qb) • (Q κ bb y - Q κ bb y 0 • bb)) m
      = 2 / qb * (Q κ bb y m - Q κ bb y 0 * bb m) - lam * v m * 0 := by
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [e1, e2]; exact h4

include hκ hσ hs in
/-- column bounds give the contraction on all infinite sequences without the growing direction -/
theorem main_bounds {bb v ell u y : ℕ → ℝ} {K N : ℕ} (hbb : ∀ k, K ≤ k → bb k = 0) (gb : Gd (pw σ) bb)
    (hell : ∀ p, N ≤ p → ell p = 0) (Lv : ∑ m ∈ range N, ell m * v m = 1) (hu : ∀ l, 0 < u l)
    (gy : Gd (pw σ) y) (gyu : Gd u y) (y0 : y 0 = 0) (Ly : ∑ m ∈ range N, ell m * y m = 0) {qb lam ν ε : ℝ}
    (hc : ∀ p, 1 ≤ p → ∀ s : Finset ℕ, ∑ m ∈ s, u m * |Rm κ qb lam bb v ell K m p| ≤ ν * u p)
    (hl : ∀ p, 1 ≤ p → |∑ m ∈ range N, ell m * (Rm κ qb lam bb v ell K m p + lam * v m * ell p) - lam * ell p|
      ≤ ε * u p) :
    nr u ((2 / qb) • (Q κ bb y - Q κ bb y 0 • bb)) ≤ ν * nr u y
      ∧ |∑ m ∈ range N, ell m * ((2 / qb) • (Q κ bb y - Q κ bb y 0 • bb)) m| ≤ ε * nr u y := by
  have H := fun m => linear_col (v := v) hκ hσ hs hbb gb hell gy Ly qb lam m
  have e : (fun m => ∑' p, Rm κ qb lam bb v ell K m p * y p) = (2 / qb) • (Q κ bb y - Q κ bb y 0 • bb) :=
    funext fun m => (H m).tsum_eq
  constructor
  · have h := op_bound hu (G := fun m p => Rm κ qb lam bb v ell K m p * y p) (F := fun p => ν * (u p * |y p|))
      (Summable.mul_left ν gyu) (fun p s => by
        rcases Nat.eq_zero_or_pos p with rfl | hp
        · simp [y0]
        · have := mul_le_mul_of_nonneg_right (hc p hp s) (abs_nonneg (y p))
          calc _ = (∑ m ∈ s, u m * |Rm κ qb lam bb v ell K m p|) * |y p| := by
                rw [sum_mul]; refine sum_congr rfl fun m _ => ?_; rw [abs_mul]; ring
            _ ≤ _ := this
            _ = _ := by ring)
    rw [e, tsum_mul_left] at h; exact h.2.2
  · have h1 : HasSum (fun p => ∑ m ∈ range N, ell m * (Rm κ qb lam bb v ell K m p * y p))
        (∑ m ∈ range N, ell m * ((2 / qb) • (Q κ bb y - Q κ bb y 0 • bb)) m) :=
      hasSum_sum fun m _ => (H m).mul_left (ell m)
    have h2 : ∀ p, |∑ m ∈ range N, ell m * (Rm κ qb lam bb v ell K m p * y p)| ≤ ε * (u p * |y p|) := by
      intro p
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp [y0]
      · have e1 : ∑ m ∈ range N, ell m * (Rm κ qb lam bb v ell K m p * y p)
            = (∑ m ∈ range N, ell m * (Rm κ qb lam bb v ell K m p + lam * v m * ell p) - lam * ell p) * y p := by
          have : ∑ m ∈ range N, ell m * (Rm κ qb lam bb v ell K m p + lam * v m * ell p)
              = ∑ m ∈ range N, ell m * Rm κ qb lam bb v ell K m p + lam * ell p * ∑ m ∈ range N, ell m * v m := by
            rw [mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun m _ => ?_; ring
          rw [this, Lv, mul_one, add_sub_cancel_right, sum_mul]; refine sum_congr rfl fun m _ => ?_; ring
        rw [e1, abs_mul]
        calc _ ≤ ε * u p * |y p| := mul_le_mul_of_nonneg_right (hl p hp) (abs_nonneg _)
          _ = _ := by ring
    have h3 : Summable fun p => ε * (u p * |y p|) := Summable.mul_left ε gyu
    have h4 : Summable fun p => |∑ m ∈ range N, ell m * (Rm κ qb lam bb v ell K m p * y p)| :=
      Summable.of_nonneg_of_le (fun p => abs_nonneg _) h2 h3
    have h5 : Summable fun p => ‖∑ m ∈ range N, ell m * (Rm κ qb lam bb v ell K m p * y p)‖ := h4
    rw [← h1.tsum_eq]
    refine (norm_tsum_le_tsum_norm h5).trans ?_
    rw [show ε * nr u y = ∑' p, ε * (u p * |y p|) from tsum_mul_left.symm]
    exact Summable.tsum_le_tsum h2 h4 h3

/-- the coefficients decrease with the column number -/
theorem A_dec {y : ℝ} (hy : 0 ≤ y) (hσ0 : 0 < σ) {K P : ℕ} (h : y * (2 * (K + P) + 1) ≤ σ * (2 * P + 1))
    (hyσ : y ≤ σ) {k : ℕ} (hk : k ≤ K) :
    ∀ d, y ^ (k + (P + d)) * A k (P + d) ≤ y ^ (k + P) * A k P / σ ^ P * σ ^ (P + d) := by
  intro d
  induction d with
  | zero => rw [add_zero, div_mul_cancel₀ _ (by positivity)]
  | succ d ih =>
    have h1 := A_succ (P + d) k
    rw [A_comm (P + d + 1), A_comm (P + d)] at h1
    push_cast at h1
    have a : (0 : ℝ) < 2 * (P + d) + 1 := by positivity
    have h0 := A_nonneg k (P + d)
    have hkK : (k : ℝ) ≤ K := by exact_mod_cast hk
    have h2 : y * (2 * (k + P + d) + 1) ≤ σ * (2 * (P + d) + 1) := by
      have h3 : y * (2 * k) ≤ y * (2 * K) := mul_le_mul_of_nonneg_left (by linarith) hy
      have h4 : y * (2 * d) ≤ σ * (2 * d) := mul_le_mul_of_nonneg_right hyσ (by positivity)
      nlinarith
    have h5 : (y * A k (P + d + 1)) * (2 * (P + d) + 1) ≤ (σ * A k (P + d)) * (2 * (P + d) + 1) := by
      calc _ = y * (A k (P + d + 1) * (2 * (P + d) + 1)) := by ring
        _ = A k (P + d) * (y * (2 * (k + P + d) + 1)) := by rw [h1]; ring
        _ ≤ A k (P + d) * (σ * (2 * (P + d) + 1)) := mul_le_mul_of_nonneg_left h2 h0
        _ = _ := by ring
    have h6 := le_of_mul_le_mul_right h5 a
    calc y ^ (k + (P + (d + 1))) * A k (P + (d + 1)) = y ^ (k + (P + d)) * (y * A k (P + d + 1)) := by
          rw [show k + (P + (d + 1)) = k + (P + d) + 1 by ring, pow_succ]; ring_nf
      _ ≤ y ^ (k + (P + d)) * (σ * A k (P + d)) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = σ * (y ^ (k + (P + d)) * A k (P + d)) := by ring
      _ ≤ σ * (y ^ (k + P) * A k P / σ ^ P * σ ^ (P + d)) := mul_le_mul_of_nonneg_left ih hσ0.le
      _ = _ := by rw [show P + (d + 1) = P + d + 1 by ring, pow_succ]; ring

/-- the bound for all columns with a large number at once; `c m ≤ C x ^ m` are any weights -/
theorem tail_col (hκ : 0 < κ) {x : ℝ} (hx : 0 ≤ x) (hσ0 : 0 < σ) {bb c : ℕ → ℝ} (h0 : ∀ k, 0 ≤ bb k)
    {K P : ℕ} (hy : κ * (x + 1) * (2 * (K + P) + 1) ≤ σ * (2 * P + 1)) (hyσ : κ * (x + 1) ≤ σ) {C D : ℝ} (hC : 0 ≤ C)
    (hc0 : ∀ m, 0 ≤ c m) (hc : ∀ m, c m ≤ C * x ^ m) {s : Finset ℕ} (hD : ∑ m ∈ s, c m * bb m ≤ D) (d : ℕ) :
    ∑ m ∈ s, c m * (Kb κ bb (K + 1) m (P + d) + Kb κ bb (K + 1) 0 (P + d) * bb m)
      ≤ (C + D) * (∑ k ∈ range (K + 1), (κ * (x + 1)) ^ (k + P) * A k P * bb k) / σ ^ P * σ ^ (P + d) := by
  set y := κ * (x + 1) with hy'
  have y0 : 0 ≤ y := by positivity
  have hκy : κ ≤ y := by rw [hy']; nlinarith
  have D0 : 0 ≤ D := (sum_nonneg fun m _ => mul_nonneg (hc0 m) (h0 m)).trans hD
  let Z := ∑ k ∈ range (K + 1), y ^ (k + (P + d)) * A k (P + d) * bb k
  have s1 : ∑ m ∈ s, c m * Kb κ bb (K + 1) m (P + d) ≤ C * Z := by
    calc ∑ m ∈ s, c m * Kb κ bb (K + 1) m (P + d) ≤ ∑ m ∈ s, C * x ^ m * Kb κ bb (K + 1) m (P + d) :=
          sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hc m) (Kb_nonneg hκ.le h0 _ _ _)
      _ = C * ∑ k ∈ range (K + 1), (∑ m ∈ s, x ^ m * S κ m k (P + d)) * bb k := by
          unfold Kb; rw [mul_sum]
          have : ∀ m ∈ s, C * x ^ m * ∑ k ∈ range (K + 1), S κ m k (P + d) * bb k
              = ∑ k ∈ range (K + 1), C * (x ^ m * S κ m k (P + d) * bb k) := fun m _ => by
            rw [mul_sum]; refine sum_congr rfl fun k _ => ?_; ring
          rw [sum_congr rfl this, sum_comm]
          refine sum_congr rfl fun k _ => ?_
          rw [sum_mul, mul_sum]
      _ ≤ C * Z := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) hC
          exact mul_le_mul_of_nonneg_right (S_sum_le hκ.le hx k (P + d) s) (h0 k)
  have s2 : Kb κ bb (K + 1) 0 (P + d) ≤ Z := by
    refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (h0 k)
    rw [S_zero]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hκ.le hκy _) (A_nonneg _ _)
  have S0 : 0 ≤ Z := sum_nonneg fun k _ => mul_nonneg (mul_nonneg (by positivity) (A_nonneg _ _)) (h0 k)
  have s3 : ∑ m ∈ s, c m * (Kb κ bb (K + 1) 0 (P + d) * bb m) ≤ D * Z := by
    calc _ = (∑ m ∈ s, c m * bb m) * Kb κ bb (K + 1) 0 (P + d) := by
          rw [sum_mul]; refine sum_congr rfl fun m _ => ?_; ring
      _ ≤ D * Z := mul_le_mul hD s2 (Kb_nonneg hκ.le h0 _ _ _) D0
  have s4 : Z ≤ (∑ k ∈ range (K + 1), y ^ (k + P) * A k P * bb k) / σ ^ P * σ ^ (P + d) := by
    rw [sum_div, sum_mul]
    refine sum_le_sum fun k hk => ?_
    have := A_dec y0 hσ0 hy hyσ (Nat.lt_succ_iff.1 (mem_range.1 hk)) d
    calc _ ≤ y ^ (k + P) * A k P / σ ^ P * σ ^ (P + d) * bb k := mul_le_mul_of_nonneg_right this (h0 k)
      _ = _ := by ring
  calc _ = ∑ m ∈ s, c m * Kb κ bb (K + 1) m (P + d) + ∑ m ∈ s, c m * (Kb κ bb (K + 1) 0 (P + d) * bb m) := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun m _ => ?_; ring
    _ ≤ (C + D) * Z := by linarith
    _ ≤ (C + D) * ((∑ k ∈ range (K + 1), y ^ (k + P) * A k P * bb k) / σ ^ P * σ ^ (P + d)) :=
        mul_le_mul_of_nonneg_left s4 (by linarith)
    _ = _ := by ring

end
end Dyson

/-! ## 8. The calculation with whole numbers -/

/-! The algorithm, for whole numbers only. A number `x` stands for `x / 2 ^ 192`.
Everything is written with bare recursors, because Lean's kernel itself runs it. -/

namespace Dyson.Num

/-- `[a + s₀, s₀ + s₁, s₁ + s₂, …]` : multiplication by `1 + t` and addition of `a` -/
noncomputable def go (a : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun a => [a]) (fun b _ ih a => Nat.add a b :: ih b) l a

/-- the coefficients of `P (t + 1)` -/
noncomputable def shift (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun a _ ih => go a ih) l

/-- `x · l + r` for polynomials `l`, `r` and a number `x` -/
noncomputable def axpy (x : ℕ) (l : List ℕ) : List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun r => r)
    (fun b _ ih r => List.rec (motive := fun _ => List ℕ) (Nat.mul x b :: ih [])
      (fun c r' _ => Nat.add (Nat.mul x b) c :: ih r') r) l

/-- product of polynomials -/
noncomputable def conv (l r : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun a _ ih => axpy a r (0 :: ih)) l

/-- `aᵢ * M / dᵢ + e` -/
noncomputable def divL (M e : ℕ) (l : List ℕ) : List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun _ => [])
    (fun a _ ih r => List.rec (motive := fun _ => List ℕ) []
      (fun d r' _ => Nat.add (Nat.div (Nat.mul a M) d) e :: ih r') r) l

/-- `aᵢ * dᵢ * kᵢ / M + e` -/
noncomputable def mulL (M e : ℕ) (l : List ℕ) : List ℕ → List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ → List ℕ) (fun _ _ => [])
    (fun a _ ih r s => List.rec (motive := fun _ => List ℕ) []
      (fun d r' _ => List.rec (motive := fun _ => List ℕ) []
        (fun k s' _ => Nat.add (Nat.div (Nat.mul (Nat.mul a d) k) M) e :: ih r' s') s) r) l

/-- `Σ aₘ wₘ` -/
noncomputable def dot (l : List ℕ) : List ℕ → ℕ :=
  List.rec (motive := fun _ => List ℕ → ℕ) (fun _ => 0)
    (fun a _ ih r => List.rec (motive := fun _ => ℕ) 0 (fun w r' _ => Nat.add (Nat.mul a w) (ih r')) r) l

/-- `(2 q)! / q!` for `q = 0, 1, 2, …` -/
def dTab : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | n + 1, q, d => d :: dTab n (q + 1) (d * (2 * (2 * q + 1)))

/-- powers of `k / M`, multiplied by a start value; rounded down (`e = 0`) or up (`e = 1`) -/
def pTab (M k e : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, x => x :: pTab M k e n (x * k / M + e)

def ONE : ℕ := 6277101735386680763835789423207666416102355444464034512896
def MM : ℕ := 2 ^ 370
def MO : ℕ := MM * MM * ONE * ONE

/-- bounds for the quadratic map on two finite sequences -/
noncomputable def quad (e : ℕ) (D K f g : List ℕ) : List ℕ :=
  shift (mulL MO e (conv (divL MM e f D) (divL MM e g D)) D K)

/-- the state of the calculation: lower bounds, upper bounds, a bound for the rest, and a flag -/
structure St where
  lo : List ℕ
  hi : List ℕ
  T : ℕ
  ok : ℕ

/-- one doubling of the magnet, for the bounds -/
noncomputable def dbl (n : ℕ) (D Kl Kh W V C : List ℕ) (s : St) : St :=
  let cl := quad 0 D Kl s.lo s.lo
  let ch := quad 1 D Kh s.hi s.hi
  let E := (2 * (dot s.hi C / ONE + 1) * s.T + s.T * s.T) / ONE + 1
  let l0 := cl.headD 0
  let h0 := ch.headD 0 + E
  ⟨ONE :: ((cl.take n).drop 1).map fun c => c * ONE / h0,
   ONE :: List.zipWith (fun c v => (c + (E * v / ONE + 1)) * ONE / l0 + 1) ((ch.take n).drop 1) (V.drop 1),
   (dot (ch.drop n) (W.drop n) / ONE + 1 + E) * ONE / l0 + 1,
   s.ok * min 1 l0⟩

noncomputable def iter (n : ℕ) (D Kl Kh W V C : List ℕ) : ℕ → St → St
  | 0, s => s
  | k + 1, s => iter n D Kl Kh W V C k (dbl n D Kl Kh W V C s)

end Dyson.Num

/-! ## 9. The calculation is right: polynomials -/

open Finset
open scoped BigOperators Nat

namespace Dyson.Num

/-- the entry with the number `i` -/
def cf (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

@[simp] theorem cf_nil (i : ℕ) : cf [] i = 0 := by simp [cf]
@[simp] theorem cf_zero (a : ℕ) (l : List ℕ) : cf (a :: l) 0 = a := by simp [cf]
@[simp] theorem cf_succ (a : ℕ) (l : List ℕ) (i : ℕ) : cf (a :: l) (i + 1) = cf l i := by simp [cf]

theorem cf_big {l : List ℕ} {i : ℕ} (h : l.length ≤ i) : cf l i = 0 := by
  unfold cf; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem go_nil (a : ℕ) : go a [] = [a] := rfl
theorem go_cons (a b : ℕ) (l : List ℕ) : go a (b :: l) = (a + b) :: go b l := rfl

theorem cf_go : ∀ (l : List ℕ) (a : ℕ), cf (go a l) 0 = a + cf l 0
    ∧ ∀ i, cf (go a l) (i + 1) = cf l i + cf l (i + 1)
  | [], a => by simp [go_nil]
  | b :: l, a => by
      have h := cf_go l b
      refine ⟨by simp [go_cons], fun i => ?_⟩
      rw [go_cons, cf_succ]
      cases i with
      | zero => rw [h.1]; simp
      | succ i => rw [h.2 i]; simp

theorem shift_nil : shift [] = [] := rfl
theorem shift_cons (a : ℕ) (l : List ℕ) : shift (a :: l) = go a (shift l) := rfl

/-- `shift` replaces `t` by `t + 1` -/
theorem cf_shift : ∀ (l : List ℕ) (m : ℕ), cf (shift l) m = ∑ q ∈ range l.length, q.choose m * cf l q
  | [], m => by simp [shift_nil]
  | a :: l, m => by
      rw [shift_cons, List.length_cons, sum_range_succ', cf_zero]
      cases m with
      | zero =>
        rw [(cf_go _ _).1, cf_shift l 0]; simp [add_comm]
      | succ m =>
        rw [(cf_go _ _).2, cf_shift l m, cf_shift l (m + 1), ← sum_add_distrib]
        simp only [Nat.choose_zero_succ, zero_mul, add_zero, cf_succ]
        refine sum_congr rfl fun q _ => ?_
        rw [Nat.choose_succ_succ]; ring

theorem axpy_nil (x : ℕ) (r : List ℕ) : axpy x [] r = r := rfl
theorem axpy_cons_nil (x b : ℕ) (l : List ℕ) : axpy x (b :: l) [] = (x * b) :: axpy x l [] := rfl
theorem axpy_cons_cons (x b c : ℕ) (l r : List ℕ) :
    axpy x (b :: l) (c :: r) = (x * b + c) :: axpy x l r := rfl

theorem cf_axpy (x : ℕ) : ∀ (l r : List ℕ) (i : ℕ), cf (axpy x l r) i = x * cf l i + cf r i
  | [], r, i => by simp [axpy_nil]
  | b :: l, [], i => by
      rw [axpy_cons_nil]
      cases i with
      | zero => simp
      | succ i => rw [cf_succ, cf_axpy x l []]; simp
  | b :: l, c :: r, i => by
      rw [axpy_cons_cons]
      cases i with
      | zero => simp
      | succ i => rw [cf_succ, cf_axpy x l r]; simp

theorem length_axpy (x : ℕ) : ∀ (l r : List ℕ), (axpy x l r).length = max l.length r.length
  | [], r => by simp [axpy_nil]
  | b :: l, [] => by rw [axpy_cons_nil]; simp [length_axpy x l []]
  | b :: l, c :: r => by rw [axpy_cons_cons]; simp [length_axpy x l r]

theorem conv_nil (r : List ℕ) : conv [] r = [] := rfl
theorem conv_cons (a : ℕ) (l r : List ℕ) : conv (a :: l) r = axpy a r (0 :: conv l r) := rfl

/-- `conv` is the product of polynomials -/
theorem cf_conv : ∀ (l r : List ℕ) (q : ℕ), cf (conv l r) q = ∑ z ∈ antidiagonal q, cf l z.1 * cf r z.2
  | [], r, q => by simp [conv_nil]
  | a :: l, r, q => by
      rw [conv_cons, cf_axpy]
      cases q with
      | zero => simp
      | succ q => rw [cf_succ, cf_conv l r q, Finset.Nat.sum_antidiagonal_succ]; simp

theorem length_conv (r : List ℕ) (hr : 0 < r.length) : ∀ l : List ℕ, 0 < l.length →
    (conv l r).length = l.length + r.length - 1
  | [], h => by simp at h
  | [a], _ => by rw [conv_cons, conv_nil, length_axpy]; simp; omega
  | a :: b :: l, _ => by
      rw [conv_cons, length_axpy, List.length_cons, length_conv r hr (b :: l) (by simp)]
      simp only [List.length_cons]; omega

theorem divL_nil (M e : ℕ) (r : List ℕ) : divL M e [] r = [] := rfl
theorem divL_cons_nil (M e a : ℕ) (l : List ℕ) : divL M e (a :: l) [] = [] := rfl
theorem divL_cons_cons (M e a d : ℕ) (l r : List ℕ) :
    divL M e (a :: l) (d :: r) = (a * M / d + e) :: divL M e l r := rfl

theorem cf_divL (M e : ℕ) : ∀ (l r : List ℕ) (i : ℕ),
    cf (divL M e l r) i = if i < l.length ∧ i < r.length then cf l i * M / cf r i + e else 0
  | [], r, i => by simp [divL_nil]
  | a :: l, [], i => by simp [divL_cons_nil]
  | a :: l, d :: r, i => by
      rw [divL_cons_cons]
      cases i with
      | zero => simp
      | succ i => rw [cf_succ, cf_divL M e l r]; simp

theorem length_divL (M e : ℕ) : ∀ l r : List ℕ, (divL M e l r).length = min l.length r.length
  | [], r => by simp [divL_nil]
  | a :: l, [] => by simp [divL_cons_nil]
  | a :: l, d :: r => by rw [divL_cons_cons]; simp [length_divL M e l r]

theorem mulL_nil (M e : ℕ) (r s : List ℕ) : mulL M e [] r s = [] := rfl
theorem mulL_cons_nil (M e a : ℕ) (l s : List ℕ) : mulL M e (a :: l) [] s = [] := rfl
theorem mulL_cons_cons_nil (M e a d : ℕ) (l r : List ℕ) : mulL M e (a :: l) (d :: r) [] = [] := rfl
theorem mulL_cons (M e a d k : ℕ) (l r s : List ℕ) :
    mulL M e (a :: l) (d :: r) (k :: s) = (a * d * k / M + e) :: mulL M e l r s := rfl

theorem cf_mulL (M e : ℕ) : ∀ (l r s : List ℕ) (i : ℕ), cf (mulL M e l r s) i
    = if i < l.length ∧ i < r.length ∧ i < s.length then cf l i * cf r i * cf s i / M + e else 0
  | [], r, s, i => by simp [mulL_nil]
  | a :: l, [], s, i => by simp [mulL_cons_nil]
  | a :: l, d :: r, [], i => by simp [mulL_cons_cons_nil]
  | a :: l, d :: r, k :: s, i => by
      rw [mulL_cons]
      cases i with
      | zero => simp
      | succ i => rw [cf_succ, cf_mulL M e l r s]; simp

theorem length_mulL (M e : ℕ) : ∀ l r s : List ℕ,
    (mulL M e l r s).length = min l.length (min r.length s.length)
  | [], r, s => by simp [mulL_nil]
  | a :: l, [], s => by simp [mulL_cons_nil]
  | a :: l, d :: r, [] => by simp [mulL_cons_cons_nil]
  | a :: l, d :: r, k :: s => by rw [mulL_cons]; simp [length_mulL M e l r s]

theorem dot_nil (w : List ℕ) : dot [] w = 0 := rfl
theorem dot_cons_nil (a : ℕ) (l : List ℕ) : dot (a :: l) [] = 0 := rfl
theorem dot_cons (a w : ℕ) (l r : List ℕ) : dot (a :: l) (w :: r) = a * w + dot l r := rfl

theorem dot_eq : ∀ (l w : List ℕ) (n : ℕ), l.length ≤ n → dot l w = ∑ i ∈ range n, cf l i * cf w i
  | [], w, n, _ => by simp [dot_nil]
  | a :: l, [], n, _ => by simp [dot_cons_nil]
  | a :: l, w :: r, n, h => by
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at h; omega⟩
      rw [dot_cons, sum_range_succ', dot_eq l r n (by simpa using h)]; simp [add_comm]

/-! ### The tables -/

theorem length_dTab : ∀ n q d, (dTab n q d).length = n
  | 0, _, _ => rfl
  | n + 1, q, d => by simp [dTab, length_dTab n]

/-- `(2 q)! / q!` -/
noncomputable def Dn (q : ℕ) : ℝ := (2 * q)! / q !

theorem Dn_pos (q : ℕ) : 0 < Dn q := by unfold Dn; positivity

theorem Dn_succ (q : ℕ) : Dn (q + 1) = Dn q * (2 * (2 * q + 1)) := by
  unfold Dn
  rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ (2 * q),
    Nat.factorial_succ q]
  have : (q ! : ℝ) ≠ 0 := by positivity
  push_cast; field_simp; ring

theorem A_Dn (k p : ℕ) : A k p = Dn (k + p) / (Dn k * Dn p) := by
  have h := A_fact k p
  unfold Dn
  have h1 : ((2 * k)! : ℝ) ≠ 0 := by positivity
  have h2 : ((2 * p)! : ℝ) ≠ 0 := by positivity
  have h3 : ((k + p)! : ℝ) ≠ 0 := by positivity
  have h4 : (k ! : ℝ) ≠ 0 := by positivity
  have h5 : (p ! : ℝ) ≠ 0 := by positivity
  field_simp; linarith

theorem cf_dTab : ∀ (n q d i : ℕ), (d : ℝ) = Dn q → i < n → (cf (dTab n q d) i : ℝ) = Dn (q + i)
  | 0, _, _, i, _, h => by omega
  | n + 1, q, d, i, hd, h => by
      cases i with
      | zero => simp [dTab, hd]
      | succ i =>
        rw [dTab, cf_succ, cf_dTab n (q + 1) _ i (by push_cast; rw [Dn_succ, hd]) (by omega)]
        congr 1; ring

theorem length_pTab (M k e : ℕ) : ∀ n x, (pTab M k e n x).length = n
  | 0, _ => rfl
  | n + 1, x => by simp [pTab, length_pTab M k e n]

theorem pTab_low {M k : ℕ} (hM : 0 < M) {y : ℝ} (hy : (k : ℝ) / M ≤ y) : ∀ (n x i : ℕ) (z : ℝ), (x : ℝ) ≤ z →
    (cf (pTab M k 0 n x) i : ℝ) ≤ z * y ^ i
  | 0, x, i, z, hz => by
      have : (0 : ℝ) ≤ z := (Nat.cast_nonneg x).trans hz
      have : 0 ≤ y := le_trans (by positivity) hy
      simp only [pTab, cf_nil, Nat.cast_zero]; positivity
  | n + 1, x, i, z, hz => by
      cases i with
      | zero => simpa [pTab] using hz
      | succ i =>
        rw [pTab, cf_succ, pow_succ, mul_comm (y ^ i), ← mul_assoc]
        refine pTab_low hM hy n _ i (z * y) ?_
        have h1 : ((x * k / M : ℕ) : ℝ) ≤ (x * k : ℕ) / M := Nat.cast_div_le
        have hz0 : (0 : ℝ) ≤ z := (Nat.cast_nonneg x).trans hz
        rw [add_zero]
        calc _ ≤ _ := h1
          _ = x * (k / M) := by push_cast; ring
          _ ≤ z * y := mul_le_mul hz hy (by positivity) hz0

theorem div_up (a M : ℕ) (hM : 0 < M) : (a : ℝ) / M ≤ ((a / M + 1 : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hM)]
  have := (Nat.lt_div_mul_add (a := a) hM)
  have h2 : a ≤ (a / M + 1) * M := by rw [add_mul, one_mul]; exact this.le
  exact_mod_cast h2

theorem pTab_up {M k : ℕ} (hM : 0 < M) {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ (k : ℝ) / M) : ∀ (n x i : ℕ) (z : ℝ), i < n →
    0 ≤ z → z ≤ x → z * y ^ i ≤ (cf (pTab M k 1 n x) i : ℝ)
  | 0, x, i, z, hi, _, _ => by omega
  | n + 1, x, i, z, hi, z0, hz => by
      cases i with
      | zero => simpa [pTab] using hz
      | succ i =>
        rw [pTab, cf_succ, pow_succ, mul_comm (y ^ i), ← mul_assoc]
        refine pTab_up hM hy0 hy n _ i (z * y) (by omega) (by positivity) ?_
        refine le_trans ?_ (div_up (x * k) M hM)
        calc z * y ≤ x * (k / M) := mul_le_mul hz hy hy0 (by positivity)
          _ = _ := by push_cast; ring

/-! ### The quadratic map on finite sequences -/

theorem one_pos : 0 < ONE := by norm_num [ONE]
theorem mm_pos : 0 < MM := by norm_num [MM]
theorem mo_eq : (MO : ℝ) = (MM : ℝ) * MM * ONE * ONE := by unfold MO; push_cast; ring

variable {κ σ : ℝ} (hκ : 0 < κ) (hσ : 1 ≤ σ) (hs : 2 * (κ * (σ + 1)) ≤ σ)

include hκ hσ hs in
theorem Q_hasSum {f g : ℕ → ℝ} (gf : Gd (pw σ) f) (gg : Gd (pw σ) g) (m : ℕ) :
    HasSum (fun q => (q.choose m : ℝ) * (κ ^ q * ∑ z ∈ antidiagonal q, A z.1 z.2 * (f z.1 * g z.2))) (Q κ f g m) := by
  have h1 := hasSum_antidiagonal ((Q_main hκ hσ hs gf gg).1 m)
  change HasSum _ (∑' z : ℕ × ℕ, S κ m z.1 z.2 * (f z.1 * g z.2))
  convert h1 using 2 with q
  rw [mul_sum, mul_sum]; refine sum_congr rfl fun z hz => ?_
  have hz : z.1 + z.2 = q := mem_antidiagonal.1 hz
  unfold S; rw [hz]; ring

include hκ hσ hs in
/-- lower bounds -/
theorem quad_low {D K F G : List ℕ} {f g : ℕ → ℝ} (hD : ∀ i < D.length, (cf D i : ℝ) = Dn i)
    (hK : ∀ i, (cf K i : ℝ) ≤ ONE * κ ^ i) (f0 : ∀ i, 0 ≤ f i) (g0 : ∀ i, 0 ≤ g i) (gf : Gd (pw σ) f)
    (gg : Gd (pw σ) g) (hf : ∀ i, (cf F i : ℝ) ≤ f i * ONE) (hg : ∀ i, (cf G i : ℝ) ≤ g i * ONE) (m : ℕ) :
    (cf (quad 0 D K F G) m : ℝ) ≤ Q κ f g m * ONE := by
  have O : (0 : ℝ) < ONE := by exact_mod_cast one_pos
  have hMM : (0 : ℝ) < MM := by exact_mod_cast mm_pos
  have low : ∀ (F : List ℕ) (f : ℕ → ℝ), (∀ i, 0 ≤ f i) → (∀ i, (cf F i : ℝ) ≤ f i * ONE) →
      ∀ i, (cf (divL MM 0 F D) i : ℝ) ≤ f i * ONE * MM / Dn i := by
    intro F f f0 hf i
    have d0 := Dn_pos i
    rw [cf_divL]; split_ifs with h
    · rw [add_zero]
      refine Nat.cast_div_le.trans ?_
      rw [hD i h.2]; push_cast
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hf i) hMM.le) d0.le
    · have := f0 i; simp only [Nat.cast_zero]; positivity
  have hX : ∀ q, (cf (mulL MO 0 (conv (divL MM 0 F D) (divL MM 0 G D)) D K) q : ℝ)
      ≤ (κ ^ q * ∑ z ∈ antidiagonal q, A z.1 z.2 * (f z.1 * g z.2)) * ONE := by
    intro q
    have pos : 0 ≤ ∑ z ∈ antidiagonal q, A z.1 z.2 * (f z.1 * g z.2) :=
      sum_nonneg fun z _ => mul_nonneg (A_nonneg _ _) (mul_nonneg (f0 _) (g0 _))
    rw [cf_mulL]; split_ifs with h
    · rw [add_zero]
      refine Nat.cast_div_le.trans ?_
      push_cast
      rw [hD q h.2.1, cf_conv, mo_eq]; push_cast
      have h1 : (∑ z ∈ antidiagonal q, (cf (divL MM 0 F D) z.1 : ℝ) * cf (divL MM 0 G D) z.2) * Dn q
          ≤ (∑ z ∈ antidiagonal q, A z.1 z.2 * (f z.1 * g z.2)) * (MM * MM * ONE * ONE) := by
        rw [sum_mul, sum_mul]; refine sum_le_sum fun z hz => ?_
        have hz : z.1 + z.2 = q := mem_antidiagonal.1 hz
        have d1 := Dn_pos z.1; have d2 := Dn_pos z.2; have d3 := Dn_pos q
        rw [A_Dn, hz]
        calc _ ≤ (f z.1 * ONE * MM / Dn z.1) * (g z.2 * ONE * MM / Dn z.2) * Dn q := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul (low F f f0 hf _) (low G g g0 hg _)
                (Nat.cast_nonneg _) ?_) d3.le
              have := f0 z.1; positivity
          _ = _ := by field_simp
      rw [div_le_iff₀ (by positivity)]
      calc _ ≤ (∑ z ∈ antidiagonal q, A z.1 z.2 * (f z.1 * g z.2)) * (MM * MM * ONE * ONE) * (ONE * κ ^ q) :=
            mul_le_mul h1 (hK q) (Nat.cast_nonneg _) (by positivity)
        _ = _ := by ring
    · simp only [Nat.cast_zero]; positivity
  unfold quad; rw [cf_shift]; push_cast
  have H := (Q_hasSum hκ hσ hs gf gg m).mul_right (ONE : ℝ)
  refine le_trans (sum_le_sum fun q _ => ?_) (sum_le_hasSum _ (fun q _ => ?_) H)
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hX q) (Nat.cast_nonneg _)
  · have pos : 0 ≤ ∑ z ∈ antidiagonal q, A z.1 z.2 * (f z.1 * g z.2) :=
      sum_nonneg fun z _ => mul_nonneg (A_nonneg _ _) (mul_nonneg (f0 _) (g0 _))
    positivity

include hκ hσ hs in
/-- upper bounds, for sequences that end -/
theorem quad_up {D K F G : List ℕ} {f g : ℕ → ℝ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hD : ∀ i < D.length, (cf D i : ℝ) = Dn i) (lD : a + b ≤ D.length) (lK : a + b ≤ K.length)
    (hK : ∀ i < K.length, ONE * κ ^ i ≤ (cf K i : ℝ)) (f0 : ∀ i, 0 ≤ f i) (g0 : ∀ i, 0 ≤ g i)
    (lF : F.length = a) (lG : G.length = b) (fz : ∀ i, a ≤ i → f i = 0) (gz : ∀ i, b ≤ i → g i = 0)
    (gf : Gd (pw σ) f) (gg : Gd (pw σ) g)
    (hf : ∀ i < a, f i * ONE ≤ (cf F i : ℝ)) (hg : ∀ i < b, g i * ONE ≤ (cf G i : ℝ)) (m : ℕ) :
    Q κ f g m * ONE ≤ (cf (quad 1 D K F G) m : ℝ) := by
  have O : (0 : ℝ) < ONE := by exact_mod_cast one_pos
  have hMM : (0 : ℝ) < MM := by exact_mod_cast mm_pos
  have dpos : ∀ i < D.length, 0 < cf D i := fun i hi => by
    have := Dn_pos i; rw [← hD i hi] at this; exact_mod_cast this
  have up : ∀ (F : List ℕ) (f : ℕ → ℝ) (a : ℕ), F.length = a → a ≤ D.length → (∀ i, a ≤ i → f i = 0) →
      (∀ i < a, f i * ONE ≤ (cf F i : ℝ)) → ∀ i, f i * ONE * MM / Dn i ≤ (cf (divL MM 1 F D) i : ℝ) := by
    intro F f a lF aD fz hf i
    rcases lt_or_ge i a with h | h
    · rw [cf_divL, if_pos ⟨by omega, by omega⟩]
      refine le_trans ?_ (div_up _ _ (dpos i (by omega)))
      rw [hD i (by omega)]; push_cast
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hf i h) hMM.le) (Dn_pos i).le
    · rw [fz i h]; simp
  have lc : (conv (divL MM 1 F D) (divL MM 1 G D)).length = a + b - 1 := by
    rw [length_conv _ (by rw [length_divL]; omega) _ (by rw [length_divL]; omega), length_divL, length_divL]
    omega
  have hX : ∀ q < a + b - 1, (κ ^ q * ∑ z ∈ antidiagonal q, A z.1 z.2 * (f z.1 * g z.2)) * ONE
      ≤ (cf (mulL MO 1 (conv (divL MM 1 F D) (divL MM 1 G D)) D K) q : ℝ) := by
    intro q hq
    rw [cf_mulL, if_pos ⟨by omega, by omega, by omega⟩]
    refine le_trans ?_ (div_up _ _ (by unfold MO; have := one_pos; have := mm_pos; positivity))
    push_cast
    rw [hD q (by omega), cf_conv, mo_eq]; push_cast
    have h1 : (∑ z ∈ antidiagonal q, A z.1 z.2 * (f z.1 * g z.2)) * (MM * MM * ONE * ONE)
        ≤ (∑ z ∈ antidiagonal q, (cf (divL MM 1 F D) z.1 : ℝ) * cf (divL MM 1 G D) z.2) * Dn q := by
      rw [sum_mul, sum_mul]; refine sum_le_sum fun z hz => ?_
      have hz : z.1 + z.2 = q := mem_antidiagonal.1 hz
      have d1 := Dn_pos z.1; have d2 := Dn_pos z.2; have d3 := Dn_pos q
      rw [A_Dn, hz]
      calc _ = (f z.1 * ONE * MM / Dn z.1) * (g z.2 * ONE * MM / Dn z.2) * Dn q := by field_simp
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (up F f a lF (by omega) fz hf _)
            (up G g b lG (by omega) gz hg _) ?_ (Nat.cast_nonneg _)) d3.le
          have := g0 z.2; positivity
    have pos : 0 ≤ ∑ z ∈ antidiagonal q, A z.1 z.2 * (f z.1 * g z.2) :=
      sum_nonneg fun z _ => mul_nonneg (A_nonneg _ _) (mul_nonneg (f0 _) (g0 _))
    rw [le_div_iff₀ (by positivity)]
    calc _ = (∑ z ∈ antidiagonal q, A z.1 z.2 * (f z.1 * g z.2)) * (MM * MM * ONE * ONE) * (ONE * κ ^ q) := by ring
      _ ≤ _ := mul_le_mul h1 (hK q (by omega)) (by positivity) ((by positivity : (0:ℝ) ≤ _).trans h1)
  have fin : ∀ q, a + b - 1 ≤ q → ∑ z ∈ antidiagonal q, A z.1 z.2 * (f z.1 * g z.2) = 0 := by
    intro q hq; refine sum_eq_zero fun z hz => ?_
    have hz : z.1 + z.2 = q := mem_antidiagonal.1 hz
    rcases le_or_gt a z.1 with h | h
    · rw [fz _ h]; ring
    · rw [gz z.2 (by omega)]; ring
  have H := Q_hasSum hκ hσ hs gf gg m
  have H2 : HasSum (fun q => (q.choose m : ℝ) * (κ ^ q * ∑ z ∈ antidiagonal q, A z.1 z.2 * (f z.1 * g z.2)))
      (∑ q ∈ range (a + b - 1), (q.choose m : ℝ) * (κ ^ q * ∑ z ∈ antidiagonal q, A z.1 z.2 * (f z.1 * g z.2))) :=
    hasSum_sum_of_ne_finset_zero fun q hq => by rw [fin q (by simpa using hq)]; ring
  rw [H.unique H2]
  have lq : (mulL MO 1 (conv (divL MM 1 F D) (divL MM 1 G D)) D K).length = a + b - 1 := by
    rw [length_mulL, lc]; omega
  unfold quad; rw [cf_shift, lq, sum_mul]; push_cast
  refine sum_le_sum fun q hq => ?_
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hX q (mem_range.1 hq)) (Nat.cast_nonneg _)

end Dyson.Num

/-! ## 10. The calculation is right: bounds for one doubling -/

open Finset
open scoped BigOperators Nat

namespace Dyson.Num

theorem cf_drop (l : List ℕ) (n i : ℕ) : cf (l.drop n) i = cf l (n + i) := by
  unfold cf; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem cf_take (l : List ℕ) (n i : ℕ) : cf (l.take n) i = if i < n then cf l i else 0 := by
  unfold cf; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
  split_ifs <;> rfl

theorem cf_map (φ : ℕ → ℕ) (h : φ 0 = 0) (l : List ℕ) (i : ℕ) : cf (l.map φ) i = φ (cf l i) := by
  unfold cf; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp [h]

theorem cf_zipWith (ψ : ℕ → ℕ → ℕ) : ∀ (l r : List ℕ) (i : ℕ), i < l.length → i < r.length →
    cf (List.zipWith ψ l r) i = ψ (cf l i) (cf r i)
  | [], _, i, h, _ => by simp at h
  | a :: l, [], i, _, h => by simp at h
  | a :: l, b :: r, 0, _, _ => by simp
  | a :: l, b :: r, i + 1, h1, h2 => by
      simp only [List.zipWith_cons_cons, cf_succ]
      exact cf_zipWith ψ l r i (by simpa using h1) (by simpa using h2)

theorem headD_eq (l : List ℕ) : l.headD 0 = cf l 0 := by cases l <;> simp

/-- beginning and rest of a sequence -/
noncomputable def hd (n : ℕ) (f : ℕ → ℝ) (l : ℕ) : ℝ := if l < n then f l else 0
noncomputable def tl (n : ℕ) (f : ℕ → ℝ) (l : ℕ) : ℝ := if l < n then 0 else f l

theorem hd_tl (n : ℕ) (f : ℕ → ℝ) : hd n f + tl n f = f := by
  funext l; simp only [hd, tl, Pi.add_apply]; split_ifs <;> simp

theorem hd_nonneg {n : ℕ} {f : ℕ → ℝ} (h : ∀ i, 0 ≤ f i) (i : ℕ) : 0 ≤ hd n f i := by
  unfold hd; split_ifs; exacts [h i, le_rfl]
theorem tl_nonneg {n : ℕ} {f : ℕ → ℝ} (h : ∀ i, 0 ≤ f i) (i : ℕ) : 0 ≤ tl n f i := by
  unfold tl; split_ifs; exacts [le_rfl, h i]

theorem Gd_mono {v f g : ℕ → ℝ} (hv : ∀ l, 0 < v l) (h : ∀ l, |f l| ≤ |g l|) (gg : Gd v g) : Gd v f :=
  Summable.of_nonneg_of_le (fun l => mul_nonneg (hv l).le (abs_nonneg _))
    (fun l => mul_le_mul_of_nonneg_left (h l) (hv l).le) gg

theorem nr_mono {v f g : ℕ → ℝ} (hv : ∀ l, 0 < v l) (h : ∀ l, |f l| ≤ |g l|) (gg : Gd v g) : nr v f ≤ nr v g :=
  Summable.tsum_le_tsum (fun l => mul_le_mul_of_nonneg_left (h l) (hv l).le) (Gd_mono hv h gg) gg

theorem hd_abs (n : ℕ) (f : ℕ → ℝ) (l : ℕ) : |hd n f l| ≤ |f l| := by
  unfold hd; split_ifs; exacts [le_rfl, by simp]
theorem tl_abs (n : ℕ) (f : ℕ → ℝ) (l : ℕ) : |tl n f l| ≤ |f l| := by
  unfold tl; split_ifs; exacts [by simp, le_rfl]

variable {κ σ : ℝ} (hκ : 0 < κ) (hσ : 1 ≤ σ) (hs : 2 * (κ * (σ + 1)) ≤ σ)

include hκ hσ in
/-- the action of the beginning of a sequence on the rest is small -/
theorem Q_weight {f g c : ℕ → ℝ} {n : ℕ} (gg : Gd (pw σ) g) (fz : ∀ k, n ≤ k → f k = 0) (gz : ∀ p < n, g p = 0)
    (hc : ∀ k < n, ∀ p, n ≤ p → ∀ s : Finset ℕ, ∑ m ∈ s, pw σ m * S κ m k p ≤ c k * σ ^ p) (c0 : ∀ k, 0 ≤ c k) :
    nr (pw σ) (Q κ f g) ≤ (∑ k ∈ range n, c k * |f k|) * nr (pw σ) g := by
  have p0 := fun l => pw_pos hσ l
  have f1 : HasSum (fun k => c k * |f k|) (∑ k ∈ range n, c k * |f k|) :=
    hasSum_sum_of_ne_finset_zero fun k hk => by rw [fz k (by simpa using hk)]; simp
  have hF := Summable.mul_of_nonneg f1.summable gg (fun k => mul_nonneg (c0 k) (abs_nonneg _))
    (fun l => mul_nonneg (p0 l).le (abs_nonneg _))
  have h := op_bound p0 (G := fun m (z : ℕ × ℕ) => S κ m z.1 z.2 * (f z.1 * g z.2)) hF (fun z s => by
    have e : ∑ m ∈ s, pw σ m * |S κ m z.1 z.2 * (f z.1 * g z.2)|
        = (∑ m ∈ s, pw σ m * S κ m z.1 z.2) * (|f z.1| * |g z.2|) := by
      rw [sum_mul]; refine sum_congr rfl fun m _ => ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (S_nonneg hκ.le m z.1 z.2)]; ring
    rw [e]
    rcases le_or_gt n z.1 with h1 | h1
    · rw [fz _ h1]; simp
    · rcases lt_or_ge z.2 n with h2 | h2
      · rw [gz _ h2]; simp
      · calc _ ≤ c z.1 * σ ^ z.2 * (|f z.1| * |g z.2|) :=
              mul_le_mul_of_nonneg_right (hc _ h1 _ h2 s) (by positivity)
          _ = _ := by unfold pw; ring)
  refine h.2.2.trans (le_of_eq ?_)
  rw [← f1.tsum_eq]; exact (Summable.tsum_mul_tsum f1.summable gg hF).symm

/-- the bounds of a state hold for the sequence `f` -/
def Ok (σ : ℝ) (n : ℕ) (f : ℕ → ℝ) (s : St) : Prop :=
  s.hi.length = n ∧ (∀ i, (cf s.lo i : ℝ) ≤ f i * ONE) ∧ (∀ i < n, f i * ONE ≤ (cf s.hi i : ℝ))
    ∧ nr (pw σ) (tl n f) * ONE ≤ s.T

/-- the tables are right -/
structure Tab (κ σ : ℝ) (n : ℕ) (D Kl Kh W V C : List ℕ) : Prop where
  n0 : 0 < n
  lD : 2 * n ≤ D.length
  lK : 2 * n ≤ Kh.length
  lV : n ≤ V.length
  lW : 2 * n ≤ W.length
  hD : ∀ i < D.length, (cf D i : ℝ) = Dn i
  hKl : ∀ i, (cf Kl i : ℝ) ≤ ONE * κ ^ i
  hKh : ∀ i < Kh.length, ONE * κ ^ i ≤ (cf Kh i : ℝ)
  hW : ∀ i < W.length, ONE * σ ^ i ≤ (cf W i : ℝ)
  hV : ∀ i < V.length, ONE * σ⁻¹ ^ i ≤ (cf V i : ℝ)
  hC : ∀ k < n, ∀ p, n ≤ p → (κ * (σ + 1)) ^ (k + p) * A k p ≤ (cf C k : ℝ) / ONE * σ ^ p

include hκ hσ hs in
theorem dbl_ok {n : ℕ} {D Kl Kh W V C : List ℕ} (t : Tab κ σ n D Kl Kh W V C) {f : ℕ → ℝ} (_ : f 0 = 1)
    (fpos : ∀ i, 0 ≤ f i) (gf : Gd (pw σ) f) {s : St} (h : Ok σ n f s) (hok : (dbl n D Kl Kh W V C s).ok ≠ 0) :
    Ok σ n (step κ f) (dbl n D Kl Kh W V C s) := by
  obtain ⟨len, hlo, hhi, hT⟩ := h
  have O : (0 : ℝ) < ONE := by exact_mod_cast one_pos
  have p0 := fun l => pw_pos hσ l
  have n0 := t.n0
  set cl := quad 0 D Kl s.lo s.lo with hcl
  set ch := quad 1 D Kh s.hi s.hi with hch
  set E := (2 * (dot s.hi C / ONE + 1) * s.T + s.T * s.T) / ONE + 1 with hE
  have l0pos : 0 < cf cl 0 := by
    by_contra h0
    apply hok
    change s.ok * min 1 (cl.headD 0) = 0
    rw [headD_eq, Nat.eq_zero_of_not_pos h0]; simp
  -- beginning and rest
  have ghd := Gd_mono p0 (hd_abs n f) gf
  have gtl := Gd_mono p0 (tl_abs n f) gf
  have hz : ∀ i, n ≤ i → hd n f i = 0 := fun i hi => by unfold hd; rw [if_neg (by omega)]
  have tz : ∀ i < n, tl n f i = 0 := fun i hi => by unfold tl; rw [if_pos hi]
  have low := quad_low hκ hσ hs t.hD t.hKl fpos fpos gf gf hlo hlo
  have up := quad_up hκ hσ hs n0 n0 t.hD (by linarith [t.lD]) (by linarith [t.lK]) t.hKh (hd_nonneg fpos)
    (hd_nonneg fpos) len len hz hz ghd ghd
    (fun i hi => by unfold hd; rw [if_pos hi]; exact hhi i hi)
    (fun i hi => by unfold hd; rw [if_pos hi]; exact hhi i hi)
  rw [← hcl] at low; rw [← hch] at up
  let r : ℕ → ℝ := (2 : ℝ) • Q κ (hd n f) (tl n f) + Q κ (tl n f) (tl n f)
  have gr1 := (Q_main hκ hσ hs ghd gtl).2.1
  have gr2 := (Q_main hκ hσ hs gtl gtl).2.1
  have gr : Gd (pw σ) r := (gr1.smul 2).add p0 gr2
  have eQ : Q κ f f = Q κ (hd n f) (hd n f) + r := by
    conv_lhs => rw [← hd_tl n f]
    rw [Q_add_left hκ hσ hs ghd gtl (ghd.add p0 gtl), Q_add_right hκ hσ hs ghd ghd gtl,
      Q_add_right hκ hσ hs gtl ghd gtl, Q_comm (tl n f) (hd n f)]
    simp only [r]; rw [two_smul]; abel
  have rpos : ∀ m, 0 ≤ r m := by
    intro m
    have q0 : ∀ f g : ℕ → ℝ, (∀ i, 0 ≤ f i) → (∀ i, 0 ≤ g i) → 0 ≤ Q κ f g m := fun f g hf hg =>
      tsum_nonneg fun z => mul_nonneg (S_nonneg hκ.le _ _ _) (mul_nonneg (hf _) (hg _))
    have h1 := q0 _ _ (hd_nonneg (n := n) fpos) (tl_nonneg (n := n) fpos)
    have h2 := q0 _ _ (tl_nonneg (n := n) fpos) (tl_nonneg (n := n) fpos)
    simp only [r, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  -- the size of the error
  have T0 := nr_nonneg (f := tl n f) p0
  have rE : nr (pw σ) r * ONE ≤ E := by
    have w := Q_weight hκ hσ (c := fun k => (cf C k : ℝ) / ONE) gtl hz tz (fun k hk p hp s =>
      (S_sum_le hκ.le (by linarith) k p s).trans (t.hC k hk p hp)) (fun k => by positivity)
    have w2 := (Q_main hκ hσ hs gtl gtl).2.2
    have h1 := nr_add_le p0 (gr1.smul 2) gr2
    rw [nr_smul, abs_of_pos two_pos] at h1
    have h2 : (∑ k ∈ range n, (cf C k : ℝ) / ONE * |hd n f k|) * ONE ≤ (dot s.hi C / ONE + 1 : ℕ) := by
      refine le_trans ?_ (div_up _ _ one_pos)
      rw [dot_eq s.hi C n len.le, sum_mul]; push_cast; rw [sum_div]
      refine sum_le_sum fun k hk => ?_
      have hk := mem_range.1 hk
      have : hd n f k = f k := by unfold hd; rw [if_pos hk]
      rw [this, abs_of_nonneg (fpos k)]
      calc (cf C k : ℝ) / ONE * f k * ONE = cf C k * (f k * ONE) / ONE := by field_simp
        _ ≤ cf C k * (cf s.hi k) / ONE := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hhi k hk) (Nat.cast_nonneg _)) O.le
        _ = _ := by ring
    set X := ∑ k ∈ range n, (cf C k : ℝ) / ONE * |hd n f k| with hX
    have X0 : 0 ≤ X := sum_nonneg fun k _ => by positivity
    refine le_trans ?_ (div_up _ _ one_pos)
    rw [le_div_iff₀ O]
    push_cast at h2 ⊢
    have h3 : nr (pw σ) r ≤ 2 * (X * nr (pw σ) (tl n f)) + nr (pw σ) (tl n f) * nr (pw σ) (tl n f) := by
      refine h1.trans (add_le_add (mul_le_mul_of_nonneg_left w (by norm_num)) w2)
    calc nr (pw σ) r * ONE * ONE
        ≤ (2 * (X * nr (pw σ) (tl n f)) + nr (pw σ) (tl n f) * nr (pw σ) (tl n f)) * ONE * ONE := by gcongr
      _ = 2 * (X * ONE) * (nr (pw σ) (tl n f) * ONE) + (nr (pw σ) (tl n f) * ONE) * (nr (pw σ) (tl n f) * ONE) := by
          ring
      _ ≤ _ := by gcongr
  have rm : ∀ m, r m * ONE ≤ σ⁻¹ ^ m * E := by
    intro m
    have h1 := coord p0 gr m
    rw [abs_of_nonneg (rpos m)] at h1
    have h2 : (0 : ℝ) < pw σ m := p0 m
    have h3 : σ⁻¹ ^ m * pw σ m = 1 := by
      unfold pw; rw [← mul_pow, inv_mul_cancel₀ (by linarith), one_pow]
    have σi : (0 : ℝ) ≤ σ⁻¹ ^ m := by positivity
    calc r m * ONE = σ⁻¹ ^ m * (pw σ m * r m) * ONE := by rw [← mul_assoc, h3, one_mul]
      _ ≤ σ⁻¹ ^ m * nr (pw σ) r * ONE := by gcongr
      _ = σ⁻¹ ^ m * (nr (pw σ) r * ONE) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left rE σi
  -- the constant term
  set q := Q κ f f 0 with hq
  have ql : (cf cl 0 : ℝ) ≤ q * ONE := low 0
  have qpos : 0 < q := by
    have : (0 : ℝ) < cf cl 0 := by exact_mod_cast l0pos
    by_contra h0; push Not at h0
    nlinarith
  have qh : q * ONE ≤ ((cf ch 0 + E : ℕ) : ℝ) := by
    have h1 := congrFun eQ 0
    have h2 := rm 0
    rw [pow_zero, one_mul] at h2
    have h3 : q = Q κ (hd n f) (hd n f) 0 + r 0 := h1
    rw [h3, add_mul]; push_cast; linarith [up 0]
  have lcl : n ≤ ch.length := by
    have : ch.length = n + n - 1 := by
      have aux : ∀ l : List ℕ, (shift l).length = l.length := by
        intro l
        induction l with
        | nil => rfl
        | cons a l ih =>
          have g : ∀ (l : List ℕ) (a : ℕ), (go a l).length = l.length + 1 := by
            intro l
            induction l with
            | nil => intro a; rfl
            | cons b l ih => intro a; rw [go_cons, List.length_cons, ih, List.length_cons]
          rw [shift_cons, g, ih, List.length_cons]
      rw [hch]; unfold quad
      have := t.lD; have := t.lK
      rw [aux, length_mulL, length_conv _ (by rw [length_divL]; omega) _ (by rw [length_divL]; omega),
        length_divL]
      omega
    omega
  have sl : ∀ m, step κ f m = Q κ f f m / q := fun m => by
    change 1 / Q κ f f 0 * Q κ f f m = _; rw [← hq]; ring
  have lpos : (0 : ℝ) < cf cl 0 := by exact_mod_cast l0pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (ONE :: List.zipWith _ ((ch.take n).drop 1) (V.drop 1)).length = n
    simp only [List.length_cons, List.length_zipWith, List.length_drop, List.length_take]
    have := t.lV; omega
  · intro m
    change (cf (ONE :: ((cl.take n).drop 1).map fun c => c * ONE / (ch.headD 0 + E)) m : ℝ) ≤ _
    rw [headD_eq]
    cases m with
    | zero =>
      rw [cf_zero, sl, ← hq, div_self qpos.ne', one_mul]
    | succ m =>
      rw [cf_succ, cf_map _ (by simp), cf_drop, cf_take]
      have s0 : 0 ≤ step κ f (m + 1) * ONE := by
        rw [sl]
        have : 0 ≤ Q κ f f (m + 1) := tsum_nonneg fun z => mul_nonneg (S_nonneg hκ.le _ _ _) (mul_nonneg (fpos _) (fpos _))
        positivity
      split_ifs with hm
      · refine Nat.cast_div_le.trans ?_
        rw [show 1 + m = m + 1 by ring, sl]; push_cast at qh ⊢
        have h1 := low (m + 1)
        have hp : (0 : ℝ) < cf ch 0 + E := lt_of_lt_of_le (by positivity) qh
        rw [div_le_iff₀ hp, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ qpos]
        have h2 : (cf cl (m + 1) : ℝ) * (q * ONE) ≤ Q κ f f (m + 1) * ONE * (cf ch 0 + E) :=
          mul_le_mul h1 qh (by positivity) ((Nat.cast_nonneg _).trans h1)
        linarith
      · simpa using s0
  · intro m hm
    change _ ≤ (cf (ONE :: List.zipWith (fun c v => (c + (E * v / ONE + 1)) * ONE / cl.headD 0 + 1)
      ((ch.take n).drop 1) (V.drop 1)) m : ℝ)
    rw [headD_eq]
    cases m with
    | zero => rw [cf_zero, sl, ← hq, div_self qpos.ne', one_mul]
    | succ m =>
      have := t.lV
      rw [cf_succ, cf_zipWith _ _ _ _ (by simp only [List.length_drop, List.length_take]; omega)
        (by simp only [List.length_drop]; omega), cf_drop, cf_drop, cf_take, if_pos (by omega),
        show 1 + m = m + 1 by ring]
      refine le_trans ?_ (div_up _ _ l0pos)
      rw [sl, div_mul_eq_mul_div, div_le_div_iff₀ qpos lpos]
      have h1 := congrFun eQ (m + 1)
      have h2 := rm (m + 1)
      have h3 : σ⁻¹ ^ (m + 1) * E ≤ ((E * cf V (m + 1) / ONE + 1 : ℕ) : ℝ) := by
        refine le_trans ?_ (div_up _ _ one_pos)
        rw [le_div_iff₀ O]; push_cast
        have := t.hV (m + 1) (by omega)
        nlinarith [Nat.cast_nonneg (α := ℝ) E]
      have h4 : Q κ f f (m + 1) * ONE ≤ ((cf ch (m + 1) + (E * cf V (m + 1) / ONE + 1) : ℕ) : ℝ) := by
        rw [h1]; simp only [Pi.add_apply]; push_cast at h3 ⊢; rw [add_mul]
        linarith [up (m + 1)]
      have Q0 : 0 ≤ Q κ f f (m + 1) * ONE :=
        mul_nonneg (tsum_nonneg fun z => mul_nonneg (S_nonneg hκ.le _ _ _) (mul_nonneg (fpos _) (fpos _))) O.le
      calc Q κ f f (m + 1) * ONE * (cf cl 0) ≤ _ * (q * ONE) := mul_le_mul h4 ql lpos.le (Q0.trans h4)
        _ = _ := by push_cast; ring
  · change _ ≤ (((dot (ch.drop n) (W.drop n) / ONE + 1 + E) * ONE / cl.headD 0 + 1 : ℕ) : ℝ)
    rw [headD_eq]
    refine le_trans ?_ (div_up _ _ l0pos)
    have e1 : tl n (step κ f) = (1 / q) • (tl n (Q κ (hd n f) (hd n f)) + tl n r) := by
      funext m; simp only [tl, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      split_ifs
      · simp
      · rw [sl, eQ]; simp only [Pi.add_apply]; ring
    have ghh := (Q_main hκ hσ hs ghd ghd).2.1
    have b1 := nr_add_le p0 (Gd_mono p0 (tl_abs n _) ghh) (Gd_mono p0 (tl_abs n _) gr)
    have b2 : nr (pw σ) (tl n r) * ONE ≤ E := le_trans (mul_le_mul_of_nonneg_right (nr_mono p0 (tl_abs n _) gr) O.le) rE
    have b3 : nr (pw σ) (tl n (Q κ (hd n f) (hd n f))) * ONE ≤ ((dot (ch.drop n) (W.drop n) / ONE + 1 : ℕ) : ℝ) := by
      refine le_trans ?_ (div_up _ _ one_pos)
      have lc : ch.length ≤ 2 * n := by
        have hz : ∀ i, 2 * n ≤ i → cf ch i = 0 ∨ True := fun _ _ => Or.inr trivial
        have aux : ∀ l : List ℕ, (shift l).length = l.length := by
          intro l
          induction l with
          | nil => rfl
          | cons a l ih =>
            have g : ∀ (l : List ℕ) (a : ℕ), (go a l).length = l.length + 1 := by
              intro l
              induction l with
              | nil => intro a; rfl
              | cons b l ih => intro a; rw [go_cons, List.length_cons, ih, List.length_cons]
            rw [shift_cons, g, ih, List.length_cons]
        rw [hch]; unfold quad
        rw [aux, length_mulL, length_conv _ (by rw [length_divL]; have := t.lD; omega) _
          (by rw [length_divL]; have := t.lD; omega), length_divL]
        have := t.lD; omega
      have z1 : ∀ m ∉ range (2 * n), tl n (Q κ (hd n f) (hd n f)) m = 0 := by
        intro m hm
        have hm : 2 * n ≤ m := by simpa using hm
        have h1 := up m
        rw [cf_big (by omega)] at h1
        have h2 : 0 ≤ Q κ (hd n f) (hd n f) m := tsum_nonneg fun z =>
          mul_nonneg (S_nonneg hκ.le _ _ _) (mul_nonneg (hd_nonneg fpos _) (hd_nonneg fpos _))
        unfold tl; rw [if_neg (by omega)]
        push_cast at h1; nlinarith
      rw [(finite_size z1).2, sum_mul, dot_eq _ _ n (by simp only [List.length_drop]; omega)]
      rw [show 2 * n = n + n by ring, sum_range_add]
      have z2 : ∑ i ∈ range n, pw σ i * |tl n (Q κ (hd n f) (hd n f)) i| * ONE = 0 :=
        sum_eq_zero fun i hi => by unfold tl; rw [if_pos (mem_range.1 hi)]; simp
      rw [z2, zero_add]; push_cast; rw [sum_div]
      refine sum_le_sum fun i hi => ?_
      have hi := mem_range.1 hi
      rw [cf_drop, cf_drop]
      have h1 := up (n + i)
      have h2 : 0 ≤ Q κ (hd n f) (hd n f) (n + i) := tsum_nonneg fun z =>
        mul_nonneg (S_nonneg hκ.le _ _ _) (mul_nonneg (hd_nonneg fpos _) (hd_nonneg fpos _))
      have h3 := t.hW (n + i) (by have := t.lW; omega)
      unfold tl; rw [if_neg (by omega), abs_of_nonneg h2, le_div_iff₀ O]
      calc pw σ (n + i) * Q κ (hd n f) (hd n f) (n + i) * ONE * ONE
          = (Q κ (hd n f) (hd n f) (n + i) * ONE) * (ONE * σ ^ (n + i)) := by unfold pw; ring
        _ ≤ _ := mul_le_mul h1 h3 (by have := (p0 (n+i)).le; unfold pw at this; positivity) (Nat.cast_nonneg _)
    rw [e1, nr_smul, abs_of_pos (by positivity)]
    push_cast at b3 ⊢
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ qpos lpos]
    have b4 : nr (pw σ) (tl n (Q κ (hd n f) (hd n f)) + tl n r) * ONE
        ≤ (dot (ch.drop n) (W.drop n) / ONE : ℕ) + 1 + E := by
      calc _ ≤ (nr (pw σ) (tl n (Q κ (hd n f) (hd n f))) + nr (pw σ) (tl n r)) * ONE :=
            mul_le_mul_of_nonneg_right b1 O.le
        _ ≤ _ := by rw [add_mul]; linarith
    calc _ ≤ ((dot (ch.drop n) (W.drop n) / ONE : ℕ) + 1 + E : ℝ) * (q * ONE) :=
          mul_le_mul b4 ql lpos.le (by positivity)
      _ = _ := by ring

include hκ hσ hs in
/-- the bounds hold after any number of doublings -/
theorem iter_ok {n : ℕ} {D Kl Kh W V C : List ℕ} (t : Tab κ σ n D Kl Kh W V C) :
    ∀ (k : ℕ) (f : ℕ → ℕ → ℝ) (s : St), (∀ j, f j 0 = 1) → (∀ j i, 0 ≤ f j i) → (∀ j, Gd (pw σ) (f j)) →
      (∀ j, f (j + 1) = step κ (f j)) → Ok σ n (f 0) s → (iter n D Kl Kh W V C k s).ok ≠ 0 →
      Ok σ n (f k) (iter n D Kl Kh W V C k s)
  | 0, f, s, _, _, _, _, h, _ => h
  | k + 1, f, s, h1, h2, h3, h4, h, hok => by
      have aux : ∀ (k : ℕ) (s : St), (iter n D Kl Kh W V C k s).ok ≠ 0 → s.ok ≠ 0 := by
        intro k
        induction k with
        | zero => intro s h; exact h
        | succ k ih =>
          intro s h h0
          apply ih _ h
          change s.ok * _ = 0; rw [h0, zero_mul]
      have g1 := dbl_ok hκ hσ hs t (h1 0) (h2 0) (h3 0) h (aux k _ hok)
      rw [← h4 0] at g1
      exact iter_ok t k (fun j => f (j + 1)) _ (fun j => h1 _) (fun j => h2 _) (fun j => h3 _) (fun j => h4 _) g1 hok

end Dyson.Num

/-! ## 11. The numbers of the proof -/

open Finset
open scoped BigOperators Nat

namespace Dyson.Num

/-! ### The numbers -/

/-- `κ = 2 ^ (-5/3)`, multiplied by `2 ^ 192` and rounded down -/
def κN : ℕ := 1977163152186329286027834471693953516034327137270195060464

/-- the approximate limit, multiplied by `2 ^ 192` -/
def bbN : List ℕ := [6277101735386680763835789423207666416102355444464034512896, 2251667636848413792309647235923639302089453932010104946688, 1008177014517003513238028291704674312926406940396988923904, 434058138669895008546475582177292028601212420372815675392, 174283463683266460419590298788960029466281252938508664832, 65108254296397187980036460747266238544673315159917199360, 22712588397754410548116107164904996641193447516641689600, 7434601120275691645873861170773941946917429270947037184, 2294521952483069324589384214859345551142036297322856448, 670616608824815142605319834344201964715601191292108800, 186337724123133060733318703607041356454461051892662272, 49393797530554610763963192513463937666107888004759552, 12528987414672958795094939936611587814224230690586624, 3049352283064700149549804661211104262576738029010944, 713828929340432294359104838905306563231612558901248, 161068874558142347964714673743203582764419169386496, 35099495106495512835020382613058894665081910460416, 7399811482815912689292689550427316243932305686528, 1511675955870794058168588397643712330890683088896, 299668377439318561334121248771773723880741404672, 57721702492688429426797690217357005994619568128]

/-- the growing direction -/
def vN : List ℕ := [0, 6987182326479035109132047568286960055873490863069444702208, 5639208569066331889069905994385062797494116257345128366080, 3340905660824885346494145279232350415926018614158495318016, 1661833507586152686814732952020444311551946872432443260928, 727929687900918166522445516340288599580256503524023599104, 287945263043170268594510207072377991677366660071417708544, 104519318823752268813394884885401634476354408929579499520, 35207638749373493859255168582267897459964279821323730944, 11099315724644048976181156314670502741456193460329512960, 3296440327026048826455102399148899811362270345603055616, 927264328820964665483509878965172924650902961216552960, 248133747986040697452621610898570531077184227146465280, 63405787033963892203348662782563222524752977444470784, 15521147388454188991323132923446925668746003606405120, 3647908086777933683836397342459842417061207627268096]

/-- the functional that measures it -/
def ellN : List ℕ := [0, 784637716923335095479473677900958302012794430558004314112, 2221419398640292135252427929061891493371624958027504812032, 3202750407958551786143343141248523305614169993888038649856, 3744752873431851803070731148216992261717122218455143022592, 3918243354140497845105547636468983400996551081457925226496, 3815234754483215234697029863706724603086822538255638986752, 3527260471863534123694175804268308196893817589987647946752, 3133450022368826304406955303021776800032955765826474999808, 2695636365893005996583427926835899687299160878979951362048, 2257952859060993280326572425191745625000832392238244823040, 1848903834750399378141845964262063999495376921092255907840, 1484487877858555189062278783916714160923269590567798964224, 1171477709738989653006671888780029312965369643167358386176, 910363710959079682492975997631300415495828273248943996928, 697746370250328104097332611402236085559604995480291901440]

/-- influence of the higher moments on the lower ones -/
def tC : List ℕ := [39695354359314911523488759997745802842195787956, 2550663639770016150973883966137452367051647374809, 56088639571754152056728460021800387075766564357196, 759249016323923550963002506956666692080792635252043, 7527026783947919130961832486405509605644308359499035, 59471828173301365435999506707256684833996716323628370, 393722083074270030374460393051557959235258457351058195, 2257448852080199184497451337636497995176829613002887858, 11475428499508568509977051097092338833467755391601205816, 52627607484454766840757486966714122623667229031430842782, 220696384821364491711631651535636261484741811056858490370, 855365588087562370896203666475925553991443229387693134483, 3090636414238989258239611594831037175986781152559207360144, 10485649769021187401846230196146084111161630498111899387355, 33605100768144045301404979483322559679442259701341582582414, 102257853797059168331098507756516187250894458283461365463386, 296740294464807786557912538696323985657950004368552924591196, 824325255281389639459483748838878775353315630944771299252868, 2199425743312540488517499437243046217250565896556181975847414, 5653049695499187640539380902065162506283196638865842605161526, 14032946982332972008102340672937294744943891111150294270508238, 33722138882736283955848505566482933779857527251804111594424973, 78611261116132687745301717877201163925499669730746826224476423, 178103090573698811847185019899778671505158042341202915208160594, 392835938929446316807380658427519046246195301199086486800174082, 844836150004029903514872533339355253499091293503097279820221068, 1774044748651724767113094821368467462185985460927134171738727898, 3642039622799236817429525584644720992928504398407131688226716196, 7318531252245460894356599507714267320404348926254265151471052407, 14410286532059973203960034454471966930661190598422879541833216374, 27830723096838778095498194119494697938900415720859052248767882234, 52769219228493834509074957438475907052934497238661347544833028026, 98313448684663369186833457125580837697157586901512403635766421769, 180121941292810386054585586148713231923753992443780848689092433504, 324760479216607413528340772029730924453913045548179497040032926742, 576636813344107062390486895783351250943354383259972692324889322039, 1008937497614705805662543142408659258984311889363241009071137006784]

/-- `2 / qb` and the growth factor, multiplied by `2 ^ 20` -/
def tauN : ℕ := 1578861
def lamN : ℕ := 1496499

/-- the weights, in percent of `(43 / 25) ^ l` -/
def wtL : List ℕ := [100, 396, 170, 128, 172, 179, 154, 118]
def wtN (m : ℕ) : ℕ := wtL.getD m 100

def tD : List ℕ := dTab 74 0 1
def tKl : List ℕ := pTab ONE κN 0 74 ONE
def tKh : List ℕ := pTab ONE (κN + 1) 1 74 ONE
def tW : List ℕ := pTab 25 43 1 74 ONE
def tWl : List ℕ := pTab 25 43 0 74 ONE
def tV : List ℕ := pTab 43 25 1 37 ONE

/-- sums that the kernel can compute -/
def sumN : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

theorem sumN_eq : ∀ (n : ℕ) (f : ℕ → ℕ), sumN n f = ∑ i ∈ range n, f i
  | 0, f => by simp [sumN]
  | n + 1, f => by rw [sumN, sumN_eq n f, sum_range_succ]

def sumQ : ℕ → (ℕ → ℚ) → ℚ
  | 0, _ => 0
  | n + 1, f => sumQ n f + f n

theorem sumQ_eq : ∀ (n : ℕ) (f : ℕ → ℚ), sumQ n f = ∑ i ∈ range n, f i
  | 0, f => by simp [sumQ]
  | n + 1, f => by rw [sumQ, sumQ_eq n f, sum_range_succ]

theorem O : (0 : ℝ) < ONE := by exact_mod_cast one_pos

/-- `κ` lies between its two neighbours in the table -/
theorem κ_bounds {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) :
    (κN : ℝ) / ONE ≤ κ ∧ κ ≤ ((κN + 1 : ℕ) : ℝ) / ONE := by
  have O := O
  have h1 : κN ^ 3 * 32 ≤ ONE ^ 3 := by decide +kernel
  have h2 : ONE ^ 3 ≤ (κN + 1) ^ 3 * 32 := by decide +kernel
  constructor
  · by_contra hc; push Not at hc
    have h3 := pow_lt_pow_left₀ hc h0.le (n := 3) (by norm_num)
    rw [h, div_pow, div_lt_div_iff₀ (by norm_num) (by positivity)] at h3
    have h4 : (κN : ℝ) ^ 3 * 32 ≤ ONE ^ 3 := by exact_mod_cast h1
    linarith
  · by_contra hc; push Not at hc
    have h3 := pow_lt_pow_left₀ hc (by positivity) (n := 3) (by norm_num)
    rw [h, div_pow, div_lt_div_iff₀ (by positivity) (by norm_num)] at h3
    have h4 : (ONE : ℝ) ^ 3 ≤ ((κN + 1 : ℕ) : ℝ) ^ 3 * 32 := by exact_mod_cast h2
    linarith

theorem κ_le {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) : κ ≤ 3149802625 / 10000000000 := by
  refine (κ_bounds h0 h).2.trans ?_
  have h1 : (κN + 1) * 10000000000 ≤ 3149802625 * ONE := by decide +kernel
  rw [div_le_div_iff₀ O (by norm_num)]; exact_mod_cast h1

noncomputable abbrev σ : ℝ := 43 / 25

theorem hσ : (1 : ℝ) ≤ σ := by norm_num
theorem hs {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) : 2 * (κ * (σ + 1)) ≤ σ := by
  have := κ_le h0 h; norm_num; linarith

noncomputable def bb (l : ℕ) : ℝ := (cf bbN l : ℝ) / ONE
noncomputable def vv (l : ℕ) : ℝ := (cf vN l : ℝ) / ONE
noncomputable def ee (l : ℕ) : ℝ := (cf ellN l : ℝ) / ONE
noncomputable def uu (l : ℕ) : ℝ := (wtN l : ℝ) / 100 * σ ^ l

theorem bb_nonneg (l : ℕ) : 0 ≤ bb l := by unfold bb; positivity
theorem vv_nonneg (l : ℕ) : 0 ≤ vv l := by unfold vv; positivity
theorem ee_nonneg (l : ℕ) : 0 ≤ ee l := by unfold ee; positivity
theorem bb_zero {l : ℕ} (h : 21 ≤ l) : bb l = 0 := by unfold bb; rw [cf_big (l := bbN) h]; simp
theorem vv_zero {l : ℕ} (h : 16 ≤ l) : vv l = 0 := by unfold vv; rw [cf_big (l := vN) h]; simp
theorem ee_zero {l : ℕ} (h : 16 ≤ l) : ee l = 0 := by unfold ee; rw [cf_big (l := ellN) h]; simp

theorem wt_low (m : ℕ) : 100 ≤ wtN m := by
  rcases lt_or_ge m 8 with h | h
  · have : ∀ m < 8, 100 ≤ wtN m := by decide
    exact this m h
  · unfold wtN; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by exact h)]; rfl
theorem wt_high (m : ℕ) : wtN m ≤ 396 := by
  rcases lt_or_ge m 8 with h | h
  · have : ∀ m < 8, wtN m ≤ 396 := by decide
    exact this m h
  · unfold wtN; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by exact h)]; decide

theorem uu_low (l : ℕ) : σ ^ l ≤ uu l := by
  have h : (100 : ℝ) ≤ wtN l := by exact_mod_cast wt_low l
  have : (0 : ℝ) ≤ σ ^ l := by positivity
  unfold uu; nlinarith
theorem uu_high (l : ℕ) : uu l ≤ 396 / 100 * σ ^ l := by
  have h : (wtN l : ℝ) ≤ 396 := by exact_mod_cast wt_high l
  unfold uu; gcongr
theorem uu_pos (l : ℕ) : 0 < uu l := lt_of_lt_of_le (by positivity) (uu_low l)

/-! ### The tables are right -/

theorem tD_eq : ∀ i < tD.length, (cf tD i : ℝ) = Dn i := by
  intro i hi
  have : (cf tD i : ℝ) = Dn (0 + i) := cf_dTab 74 0 1 i (by unfold Dn; simp) (by rwa [tD, length_dTab] at hi)
  rwa [zero_add] at this

theorem tKl_low {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) (i : ℕ) : (cf tKl i : ℝ) ≤ ONE * κ ^ i :=
  pTab_low one_pos (κ_bounds h0 h).1 74 ONE i ONE le_rfl

theorem tKh_up {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) : ∀ i < tKh.length, ONE * κ ^ i ≤ (cf tKh i : ℝ) := by
  intro i hi
  exact pTab_up one_pos h0.le (κ_bounds h0 h).2 74 ONE i ONE (by rwa [tKh, length_pTab] at hi) O.le le_rfl

theorem tW_up : ∀ i < tW.length, ONE * σ ^ i ≤ (cf tW i : ℝ) := by
  intro i hi
  exact pTab_up (M := 25) (k := 43) (by norm_num) (by norm_num) (by norm_num) 74 ONE i ONE
    (by rwa [tW, length_pTab] at hi) O.le le_rfl

theorem tWl_low (i : ℕ) : (cf tWl i : ℝ) ≤ ONE * σ ^ i :=
  pTab_low (M := 25) (k := 43) (by norm_num) (by norm_num) 74 ONE i ONE le_rfl

theorem tV_up : ∀ i < tV.length, ONE * σ⁻¹ ^ i ≤ (cf tV i : ℝ) := by
  intro i hi
  exact pTab_up (M := 43) (k := 25) (by norm_num) (by norm_num) (by norm_num) 37 ONE i ONE
    (by rwa [tV, length_pTab] at hi) O.le le_rfl

/-- `A k p` as a fraction -/
def AQ (k p : ℕ) : ℚ := (((2 * (k + p))! * (k ! * p !) : ℕ) : ℚ) / (((2 * k)! * (2 * p)! * (k + p)! : ℕ) : ℚ)

theorem AQ_eq (k p : ℕ) : ((AQ k p : ℚ) : ℝ) = A k p := by
  unfold AQ; push_cast; rw [div_eq_iff (by positivity)]; exact (A_fact k p).symm

theorem tC_check : ∀ k < 37, (3149802625 / 10000000000 * (68 / 25) : ℚ) ^ (k + 37) * AQ k 37 * ONE
    ≤ cf tC k * (43 / 25) ^ 37 := by decide +kernel

theorem tab {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) : Tab κ σ 37 tD tKl tKh tW tV tC where
  n0 := by norm_num
  lD := by rw [tD, length_dTab]
  lK := by rw [tKh, length_pTab]
  lV := by rw [tV, length_pTab]
  lW := by rw [tW, length_pTab]
  hD := tD_eq
  hKl := tKl_low h0 h
  hKh := tKh_up h0 h
  hW := tW_up
  hV := tV_up
  hC := by
    intro k hk p hp
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hp
    have κl := κ_le h0 h
    have y0 : 0 ≤ κ * (σ + 1) := by positivity
    have h1 := A_dec (σ := σ) (y := κ * (σ + 1)) y0 (by norm_num) (K := 36) (P := 37)
      (by norm_num; linarith) (by norm_num; linarith) (k := k) (by omega) d
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have c := tC_check k hk
    have c' : ((3149802625 / 10000000000 * (68 / 25) : ℝ)) ^ (k + 37) * A k 37 * ONE ≤ cf tC k * (43 / 25) ^ 37 := by
      rw [← AQ_eq]; have c2 := (Rat.cast_le (K := ℝ)).2 c; push_cast at c2; exact c2
    rw [div_le_div_iff₀ (by positivity) O]
    refine le_trans ?_ c'
    have h2 : κ * (σ + 1) ≤ 3149802625 / 10000000000 * (68 / 25) := by norm_num; linarith
    gcongr
    exact A_nonneg _ _

/-! ### The matrix of the linear part -/

/-- a finite list as a sequence -/
noncomputable def sq (G : List ℕ) (l : ℕ) : ℝ := (cf G l : ℝ) / ONE

theorem sq_good (G : List ℕ) : Gd (pw σ) (sq G) :=
  (finite_size (s := range G.length) fun l hl => by
    unfold sq; rw [cf_big (by simpa using hl)]; simp).1

theorem sq_nonneg (G : List ℕ) (l : ℕ) : 0 ≤ sq G l := by unfold sq; positivity

/-- bounds for the product of the approximate limit with a finite sequence -/
theorem encl {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) {G : List ℕ} (l0 : 0 < G.length) (l1 : G.length ≤ 21) (m : ℕ) :
    (cf (quad 0 tD tKl bbN G) m : ℝ) ≤ Q κ bb (sq G) m * ONE
      ∧ Q κ bb (sq G) m * ONE ≤ (cf (quad 1 tD tKh bbN G) m : ℝ) := by
  have t := tab h0 h
  have e : ∀ (G : List ℕ) (i : ℕ), sq G i * ONE = cf G i := fun G i => by
    unfold sq; rw [div_mul_cancel₀ _ O.ne']
  constructor
  · exact quad_low h0 hσ (hs h0 h) t.hD t.hKl (sq_nonneg bbN) (sq_nonneg G) (sq_good bbN) (sq_good G)
      (fun i => (e _ i).ge) (fun i => (e _ i).ge) m
  · exact quad_up h0 hσ (hs h0 h) (a := 21) (b := G.length) (by norm_num) l0 t.hD (by have := t.lD; omega)
      (by have := t.lK; omega) t.hKh (sq_nonneg bbN) (sq_nonneg G) rfl rfl (fun i hi => bb_zero hi)
      (fun i hi => by unfold sq; rw [cf_big hi]; simp) (sq_good bbN) (sq_good G)
      (fun i _ => (e _ i).le) (fun i _ => (e _ i).le) m

/-- bound for `t (Q m - Q 0 · bb m) - l x` -/
def row (t l : ℕ) (hi lo : List ℕ) (xl xh m : ℕ) : ℕ :=
  max (t * cf hi m - (t * (cf lo 0 * cf bbN m / ONE) + l * xl)) (t * (cf hi 0 * cf bbN m / ONE + 1) + l * xh - t * cf lo m)

theorem row_spec {t l : ℕ} {hi lo : List ℕ} {xl xh m : ℕ} {Qm Q0 x : ℝ} (h1 : (cf lo m : ℝ) ≤ Qm * ONE)
    (h2 : Qm * ONE ≤ cf hi m) (h3 : (cf lo 0 : ℝ) ≤ Q0 * ONE) (h4 : Q0 * ONE ≤ cf hi 0) (h5 : (xl : ℝ) ≤ x * ONE)
    (h6 : x * ONE ≤ xh) : |t * (Qm - Q0 * bb m) - l * x| * ONE ≤ row t l hi lo xl xh m := by
  have O := O
  have b0 : (0 : ℝ) ≤ cf bbN m := Nat.cast_nonneg _
  have a1 : ((cf lo 0 * cf bbN m / ONE : ℕ) : ℝ) ≤ Q0 * bb m * ONE := by
    refine Nat.cast_div_le.trans ?_
    unfold bb; push_cast; rw [div_le_iff₀ O]
    calc _ ≤ Q0 * ONE * cf bbN m := mul_le_mul_of_nonneg_right h3 b0
      _ = _ := by field_simp
  have a2 : Q0 * bb m * ONE ≤ ((cf hi 0 * cf bbN m / ONE + 1 : ℕ) : ℝ) := by
    refine le_trans ?_ (div_up _ _ one_pos)
    unfold bb; push_cast; rw [le_div_iff₀ O]
    calc _ = Q0 * ONE * cf bbN m := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 b0
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have l0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have sub : ∀ a b : ℕ, (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := fun a b => by
    have : a ≤ (a - b) + b := by omega
    have : (a : ℝ) ≤ ((a - b : ℕ) : ℝ) + b := by exact_mod_cast this
    linarith
  rw [show |t * (Qm - Q0 * bb m) - l * x| * ONE = |t * (Qm - Q0 * bb m) - l * x| * |(ONE : ℝ)| by
    rw [abs_of_pos O], ← abs_mul]
  unfold row; rw [Nat.cast_max]
  refine abs_le'.2 ⟨le_max_of_le_left ?_, le_max_of_le_right ?_⟩
  · refine le_trans ?_ (sub _ _); push_cast at a1 ⊢
    have := mul_le_mul_of_nonneg_left h2 t0
    have := mul_le_mul_of_nonneg_left a1 t0
    have := mul_le_mul_of_nonneg_left h5 l0
    linarith
  · refine le_trans ?_ (sub _ _); push_cast at a2 ⊢
    have := mul_le_mul_of_nonneg_left h1 t0
    have := mul_le_mul_of_nonneg_left a2 t0
    have := mul_le_mul_of_nonneg_left h6 l0
    linarith

/-- a single `1` at the place `p` -/
def ep (p : ℕ) : List ℕ := List.replicate p 0 ++ [ONE]

theorem cf_ep (p i : ℕ) : cf (ep p) i = if i = p then ONE else 0 := by
  unfold cf ep
  rw [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_replicate]
  split_ifs with h1 h2 h2
  · omega
  · rw [List.getElem?_replicate, if_pos h1]; rfl
  · subst h2; simp
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl

theorem sq_ep (p : ℕ) : sq (ep p) = fun i => if i = p then (1 : ℝ) else 0 := by
  funext i; unfold sq; rw [cf_ep]; split_ifs
  · exact div_self O.ne'
  · simp

theorem Kb_eq {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) (m p : ℕ) : Kb κ bb 21 m p = Q κ bb (sq (ep p)) m := by
  have h1 := Q_col h0 hσ (hs h0 h) (K := 21) (fun k hk => bb_zero hk) (sq_good bbN) (sq_good (ep p)) m
  refine HasSum.unique ?_ h1
  have : HasSum (fun q => Kb κ bb 21 m q * sq (ep p) q) (Kb κ bb 21 m p * sq (ep p) p) :=
    hasSum_single p fun q hq => by rw [sq_ep]; simp [hq]
  rwa [show sq (ep p) p = 1 by rw [sq_ep]; simp, mul_one] at this

noncomputable def qb : ℝ := 2 / (tauN / 2 ^ 20)
noncomputable def lam : ℝ := lamN / 2 ^ 20

theorem two_qb : 2 / qb = tauN / 2 ^ 20 := by unfold qb; norm_num [tauN]

noncomputable def colSum (hi lo : List ℕ) (p : ℕ) : ℕ := sumN (21 + p) fun m =>
  wtN m * cf tW m * row tauN lamN hi lo (cf vN m * cf ellN p / ONE) (cf vN m * cf ellN p / ONE + 1) m

noncomputable def colOK (p : ℕ) : Prop := colSum (quad 1 tD tKh bbN (ep p)) (quad 0 tD tKl bbN (ep p)) p * 1000
    ≤ 931 * (wtN p * cf tWl p) * 2 ^ 20 * ONE

noncomputable def ellOK (hi lo : List ℕ) (p : ℕ) : Prop :=
  tauN * dot ellN hi * ONE * 100000000
      ≤ (tauN * cf lo 0 * dot ellN bbN + lamN * cf ellN p * ONE ^ 2) * 100000000 + 21 * 2 ^ 20 * wtN p * cf tWl p * ONE ^ 2
    ∧ (tauN * cf hi 0 * dot ellN bbN + lamN * cf ellN p * ONE ^ 2) * 100000000
      ≤ tauN * dot ellN lo * ONE * 100000000 + 21 * 2 ^ 20 * wtN p * cf tWl p * ONE ^ 2

noncomputable instance (p : ℕ) : Decidable (colOK p) := by unfold colOK; infer_instance
noncomputable instance (hi lo : List ℕ) (p : ℕ) : Decidable (ellOK hi lo p) := by unfold ellOK; infer_instance

theorem cols1 : ∀ p < 20, 1 ≤ p → colOK p := by decide +kernel
theorem cols2 : ∀ p < 20, 1 ≤ p → ellOK (quad 1 tD tKh bbN (ep p)) (quad 0 tD tKl bbN (ep p)) p := by decide +kernel

/-! ### From the checks to the estimates -/

theorem pow20 : (0 : ℝ) < 2 ^ 20 := by norm_num

theorem Rm_eq {κ : ℝ} (m p : ℕ) : Rm κ qb lam bb vv ee 21 m p * 2 ^ 20
    = tauN * (Kb κ bb 21 m p - Kb κ bb 21 0 p * bb m) - lamN * (vv m * ee p) := by
  unfold Rm; rw [two_qb]; unfold lam; field_simp

theorem Rm_zero {κ : ℝ} {m p : ℕ} (h : 21 + p ≤ m) (hp : 1 ≤ p) : Rm κ qb lam bb vv ee 21 m p = 0 := by
  have h1 : Kb κ bb 21 m p = 0 := sum_eq_zero fun k hk => by
    rw [S_big κ (by have := mem_range.1 hk; omega), zero_mul]
  unfold Rm; rw [h1, bb_zero (by omega), vv_zero (by omega)]; ring

theorem Rm_row {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) {p : ℕ} (hp : p < 20) (m : ℕ) :
    |Rm κ qb lam bb vv ee 21 m p| * (2 ^ 20 * ONE) ≤ row tauN lamN (quad 1 tD tKh bbN (ep p)) (quad 0 tD tKl bbN (ep p))
      (cf vN m * cf ellN p / ONE) (cf vN m * cf ellN p / ONE + 1) m := by
  have l1 : (ep p).length = p + 1 := by simp [ep]
  have e1 := encl h0 h (G := ep p) (by omega) (by omega) m
  have e2 := encl h0 h (G := ep p) (by omega) (by omega) 0
  rw [← Kb_eq h0 h] at e1 e2
  have O := O
  have x1 : vv m * ee p * ONE = (cf vN m * cf ellN p : ℕ) / (ONE : ℝ) := by unfold vv ee; push_cast; field_simp
  have := row_spec (t := tauN) (l := lamN) (xl := cf vN m * cf ellN p / ONE) (xh := cf vN m * cf ellN p / ONE + 1)
    (x := vv m * ee p) e1.1 e1.2 e2.1 e2.2 (by rw [x1]; exact Nat.cast_div_le) (by rw [x1]; exact div_up _ _ one_pos)
  rw [← Rm_eq, abs_mul, abs_of_pos pow20] at this
  linarith

/-- column bounds for the first columns -/
theorem col_small {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) {p : ℕ} (hp : p < 20) (hp1 : 1 ≤ p) (s : Finset ℕ) :
    ∑ m ∈ s, uu m * |Rm κ qb lam bb vv ee 21 m p| ≤ 931 / 1000 * uu p := by
  have O := O
  have H : HasSum (fun m => uu m * |Rm κ qb lam bb vv ee 21 m p|)
      (∑ m ∈ range (21 + p), uu m * |Rm κ qb lam bb vv ee 21 m p|) :=
    hasSum_sum_of_ne_finset_zero fun m hm => by rw [Rm_zero (by simpa using hm) hp1]; simp
  refine (sum_le_hasSum s (fun m _ => mul_nonneg (uu_pos m).le (abs_nonneg _)) H).trans ?_
  have c := cols1 p hp hp1
  unfold colOK colSum at c
  rw [sumN_eq] at c
  have c' : (∑ m ∈ range (21 + p), (wtN m : ℝ) * cf tW m * row tauN lamN (quad 1 tD tKh bbN (ep p))
      (quad 0 tD tKl bbN (ep p)) (cf vN m * cf ellN p / ONE) (cf vN m * cf ellN p / ONE + 1) m) * 1000
      ≤ 931 * (wtN p * cf tWl p) * 2 ^ 20 * ONE := by exact_mod_cast c
  have t : ∀ m ∈ range (21 + p), uu m * |Rm κ qb lam bb vv ee 21 m p| * (100 * ONE * (2 ^ 20 * ONE))
      ≤ (wtN m : ℝ) * cf tW m * row tauN lamN (quad 1 tD tKh bbN (ep p)) (quad 0 tD tKl bbN (ep p))
        (cf vN m * cf ellN p / ONE) (cf vN m * cf ellN p / ONE + 1) m := by
    intro m hm
    have r := Rm_row h0 h hp m
    have w := tW_up m (by rw [tW, length_pTab]; have := mem_range.1 hm; omega)
    unfold uu
    calc _ = (wtN m * (ONE * σ ^ m)) * (|Rm κ qb lam bb vv ee 21 m p| * (2 ^ 20 * ONE)) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg _)) r (by positivity) (by positivity)
  have t2 := sum_le_sum t
  rw [← sum_mul] at t2
  have w2 := tWl_low p
  have w3 : 931 * ((wtN p : ℝ) * cf tWl p) * 2 ^ 20 * ONE ≤ 931 * (wtN p * (ONE * σ ^ p)) * 2 ^ 20 * ONE := by gcongr
  have fin : (∑ m ∈ range (21 + p), uu m * |Rm κ qb lam bb vv ee 21 m p|) * (100 * ONE * (2 ^ 20 * ONE)) * 1000
      ≤ (931 / 1000 * uu p) * (100 * ONE * (2 ^ 20 * ONE)) * 1000 := by
    unfold uu at t2 ⊢
    calc _ ≤ _ := mul_le_mul_of_nonneg_right t2 (by norm_num)
      _ ≤ _ := c'
      _ ≤ _ := w3
      _ = _ := by ring
  exact le_of_mul_le_mul_right (le_of_mul_le_mul_right fin (by norm_num)) (by positivity)

theorem lenEll : ellN.length ≤ 16 := by decide +kernel

theorem dot_up {F G : List ℕ} {g : ℕ → ℝ} (hg : ∀ m, g m * ONE ≤ cf G m) (lF : F.length ≤ 16) :
    (∑ m ∈ range 16, (cf F m : ℝ) / ONE * g m) * (ONE * ONE) ≤ dot F G := by
  have O := O
  rw [dot_eq F G 16 lF, sum_mul]; push_cast
  refine sum_le_sum fun m _ => ?_
  calc (cf F m : ℝ) / ONE * g m * (ONE * ONE) = cf F m * (g m * ONE) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hg m) (Nat.cast_nonneg _)

theorem dot_low {F G : List ℕ} {g : ℕ → ℝ} (hg : ∀ m, (cf G m : ℝ) ≤ g m * ONE) (lF : F.length ≤ 16) :
    (dot F G : ℝ) ≤ (∑ m ∈ range 16, (cf F m : ℝ) / ONE * g m) * (ONE * ONE) := by
  have O := O
  rw [dot_eq F G 16 lF, sum_mul]; push_cast
  refine sum_le_sum fun m _ => ?_
  calc _ ≤ (cf F m : ℝ) * (g m * ONE) := mul_le_mul_of_nonneg_left (hg m) (Nat.cast_nonneg _)
    _ = (cf F m : ℝ) / ONE * g m * (ONE * ONE) := by field_simp

/-- the functional of the first columns -/
theorem ell_small {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) {p : ℕ} (hp : p < 20) (hp1 : 1 ≤ p) :
    |∑ m ∈ range 16, ee m * (Rm κ qb lam bb vv ee 21 m p + lam * vv m * ee p) - lam * ee p| ≤ 21 / 1000000 * uu p := by
  have O := O
  have l1 : (ep p).length = p + 1 := by simp [ep]
  have e1 := fun m => encl h0 h (G := ep p) (by omega) (by omega) m
  simp only [← Kb_eq h0 h] at e1
  have c := cols2 p hp hp1
  set hi := quad 1 tD tKh bbN (ep p)
  set lo := quad 0 tD tKl bbN (ep p)
  have d1 := dot_up (F := ellN) (fun m => (e1 m).2) lenEll
  have d2 := dot_low (F := ellN) (fun m => (e1 m).1) lenEll
  have d3 : (∑ m ∈ range 16, ee m * bb m) * (ONE * ONE) = dot ellN bbN := by
    rw [dot_eq ellN bbN 16 lenEll, sum_mul]; push_cast
    refine sum_congr rfl fun m _ => ?_; unfold ee bb; field_simp
  change (∑ m ∈ range 16, ee m * Kb κ bb 21 m p) * (ONE * ONE) ≤ _ at d1
  change _ ≤ (∑ m ∈ range 16, ee m * Kb κ bb 21 m p) * (ONE * ONE) at d2
  set X := ∑ m ∈ range 16, ee m * Kb κ bb 21 m p
  set b := ∑ m ∈ range 16, ee m * bb m
  set K0 := Kb κ bb 21 0 p
  have eX : ∑ m ∈ range 16, ee m * (Rm κ qb lam bb vv ee 21 m p + lam * vv m * ee p) - lam * ee p
      = (tauN * (X - K0 * b) - lamN * ee p) / 2 ^ 20 := by
    have : ∀ m, ee m * (Rm κ qb lam bb vv ee 21 m p + lam * vv m * ee p)
        = tauN / 2 ^ 20 * (ee m * Kb κ bb 21 m p - K0 * (ee m * bb m)) := fun m => by
      unfold Rm; rw [two_qb]; ring
    rw [sum_congr rfl fun m _ => this m, ← mul_sum, sum_sub_distrib, ← mul_sum]; unfold lam; ring
  rw [eX, abs_div, abs_of_pos pow20, div_le_iff₀ pow20]
  obtain ⟨c1, c2⟩ := c
  have c1' : (tauN : ℝ) * dot ellN hi * ONE * 100000000 ≤ (tauN * cf lo 0 * dot ellN bbN + lamN * cf ellN p * ONE ^ 2)
      * 100000000 + 21 * 2 ^ 20 * wtN p * cf tWl p * ONE ^ 2 := by exact_mod_cast c1
  have c2' : ((tauN : ℝ) * cf hi 0 * dot ellN bbN + lamN * cf ellN p * ONE ^ 2) * 100000000
      ≤ tauN * dot ellN lo * ONE * 100000000 + 21 * 2 ^ 20 * wtN p * cf tWl p * ONE ^ 2 := by exact_mod_cast c2
  have b0 : 0 ≤ b := sum_nonneg fun m _ => mul_nonneg (ee_nonneg m) (bb_nonneg m)
  have k1 := (e1 0).1
  have k2 := (e1 0).2
  have w := tWl_low p
  have eel : ee p * ONE = cf ellN p := by unfold ee; rw [div_mul_cancel₀ _ O.ne']
  have ue : 21 / 1000000 * uu p * 2 ^ 20 * (ONE ^ 3 * 100000000) = 21 * 2 ^ 20 * wtN p * (ONE * σ ^ p) * ONE ^ 2 := by
    unfold uu; ring
  have w' : 21 * 2 ^ 20 * (wtN p : ℝ) * cf tWl p * ONE ^ 2 ≤ 21 / 1000000 * uu p * 2 ^ 20 * (ONE ^ 3 * 100000000) := by
    rw [ue]; gcongr
  have T0 : (0 : ℝ) ≤ tauN := Nat.cast_nonneg _
  have f1 : tauN * (X * (ONE * ONE)) * ONE ≤ tauN * dot ellN hi * ONE := by gcongr
  have f2 : tauN * dot ellN lo * ONE ≤ tauN * (X * (ONE * ONE)) * ONE := by gcongr
  have f3 : tauN * (cf lo 0 : ℝ) * dot ellN bbN ≤ tauN * (K0 * ONE) * (b * (ONE * ONE)) := by
    rw [d3]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k1 T0) (Nat.cast_nonneg _)
  have f4 : tauN * (K0 * ONE) * (b * (ONE * ONE)) ≤ tauN * (cf hi 0 : ℝ) * dot ellN bbN := by
    rw [d3]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k2 T0) (Nat.cast_nonneg _)
  have P : (0 : ℝ) < ONE ^ 3 * 100000000 := by positivity
  refine abs_le'.2 ⟨le_of_mul_le_mul_right ?_ P, le_of_mul_le_mul_right ?_ P⟩
  · have : (tauN * (X - K0 * b) - lamN * ee p) * (ONE ^ 3 * 100000000)
        = (tauN * (X * (ONE * ONE)) * ONE - tauN * (K0 * ONE) * (b * (ONE * ONE)) - lamN * (ee p * ONE) * ONE ^ 2)
          * 100000000 := by ring
    rw [this, eel]; linarith
  · have : -(tauN * (X - K0 * b) - lamN * ee p) * (ONE ^ 3 * 100000000)
        = (tauN * (K0 * ONE) * (b * (ONE * ONE)) + lamN * (ee p * ONE) * ONE ^ 2 - tauN * (X * (ONE * ONE)) * ONE)
          * 100000000 := by ring
    rw [this, eel]; linarith

/-! ### All other columns -/

def bbq (k : ℕ) : ℚ := (cf bbN k : ℚ) / ONE
def tailQ (y : ℚ) : ℚ := sumQ 21 fun k => y ^ (k + 20) * AQ k 20 * bbq k

theorem tail1 : (tauN : ℚ) / 2 ^ 20 * (396 / 100 + 566 / 100) * tailQ (3149802625 / 10000000000 * (68 / 25))
    ≤ 931 / 1000 * (43 / 25) ^ 20 := by decide +kernel
theorem tail2 : (tauN : ℚ) / 2 ^ 20 * (3643 + 164 / 1000) * tailQ (3149802625 / 10000000000 * (3 / 2))
    ≤ 21 / 1000000 * (43 / 25) ^ 20 := by decide +kernel
theorem ub_check : sumN 21 (fun m => wtN m * cf tW m * cf bbN m) ≤ 566 * ONE ^ 2 := by decide +kernel
theorem lb_check : dot ellN bbN * 1000 ≤ 164 * ONE ^ 2 := by decide +kernel
theorem lx_check : ∀ m < 16, cf ellN m * 2 ^ m ≤ 3643 * ONE := by decide +kernel

theorem tailQ_le {y : ℝ} (y0 : 0 ≤ y) {z : ℚ} (hz : y ≤ z) :
    ∑ k ∈ range (20 + 1), y ^ (k + 20) * A k 20 * bb k ≤ (tailQ z : ℚ) := by
  unfold tailQ; rw [sumQ_eq]; push_cast
  refine sum_le_sum fun k _ => ?_
  have e : ((bbq k : ℚ) : ℝ) = bb k := by unfold bbq bb; push_cast; rfl
  rw [AQ_eq, e]
  have := A_nonneg k 20; have := bb_nonneg k
  gcongr

theorem uu_big {p : ℕ} (hp : 8 ≤ p) : uu p = σ ^ p := by
  have : wtN p = 100 := by unfold wtN; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hp]; rfl
  unfold uu; rw [this]; norm_num

theorem ub_real (s : Finset ℕ) : ∑ m ∈ s, uu m * bb m ≤ 566 / 100 := by
  have O := O
  have H : HasSum (fun m => uu m * bb m) (∑ m ∈ range 21, uu m * bb m) :=
    hasSum_sum_of_ne_finset_zero fun m hm => by rw [bb_zero (by simpa using hm)]; simp
  refine (sum_le_hasSum s (fun m _ => mul_nonneg (uu_pos m).le (bb_nonneg m)) H).trans ?_
  have c := ub_check
  rw [sumN_eq] at c
  have c' : (∑ m ∈ range 21, (wtN m : ℝ) * cf tW m * cf bbN m) ≤ 566 * ONE ^ 2 := by exact_mod_cast c
  have t : ∀ m ∈ range 21, uu m * bb m * (100 * ONE ^ 2) ≤ (wtN m : ℝ) * cf tW m * cf bbN m := by
    intro m hm
    have w := tW_up m (by rw [tW, length_pTab]; have := mem_range.1 hm; omega)
    unfold uu bb
    calc _ = wtN m * (ONE * σ ^ m) * cf bbN m := by field_simp
      _ ≤ _ := by gcongr
  have t2 := sum_le_sum t
  rw [← sum_mul] at t2
  have P : (0 : ℝ) < 100 * ONE ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ P
  linarith

theorem lb_real : ∑ m ∈ range 16, ee m * bb m ≤ 164 / 1000 := by
  have O := O
  have d3 : (∑ m ∈ range 16, ee m * bb m) * (ONE ^ 2) = dot ellN bbN := by
    rw [dot_eq ellN bbN 16 lenEll, sum_mul]; push_cast
    refine sum_congr rfl fun m _ => ?_; unfold ee bb; field_simp
  have c : (dot ellN bbN : ℝ) * 1000 ≤ 164 * ONE ^ 2 := by exact_mod_cast lb_check
  have P : (0 : ℝ) < ONE ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ P
  linarith

theorem ee_le (m : ℕ) : ee m ≤ 3643 * (1 / 2) ^ m := by
  rcases lt_or_ge m 16 with hm | hm
  · have c : (cf ellN m : ℝ) * 2 ^ m ≤ 3643 * ONE := by exact_mod_cast lx_check m hm
    unfold ee; rw [div_le_iff₀ O, one_div, inv_pow]
    rw [show (3643 : ℝ) * (2 ^ m)⁻¹ * ONE = 3643 * ONE / 2 ^ m by ring, le_div_iff₀ (by positivity)]; exact c
  · rw [ee_zero hm]; positivity

theorem col_big {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) (d : ℕ) :
    (∀ s : Finset ℕ, ∑ m ∈ s, uu m * |Rm κ qb lam bb vv ee 21 m (20 + d)| ≤ 931 / 1000 * uu (20 + d))
      ∧ |∑ m ∈ range 16, ee m * (Rm κ qb lam bb vv ee 21 m (20 + d) + lam * vv m * ee (20 + d)) - lam * ee (20 + d)|
        ≤ 21 / 1000000 * uu (20 + d) := by
  have κl := κ_le h0 h
  have tau0 : (0 : ℝ) ≤ tauN / 2 ^ 20 := by positivity
  have R : ∀ m, Rm κ qb lam bb vv ee 21 m (20 + d)
      = tauN / 2 ^ 20 * (Kb κ bb 21 m (20 + d) - Kb κ bb 21 0 (20 + d) * bb m) := fun m => by
    unfold Rm; rw [two_qb, ee_zero (by omega)]; ring
  have kn := fun m => Kb_nonneg (κ := κ) (bb := bb) h0.le bb_nonneg 21 m (20 + d)
  rw [uu_big (by omega)]
  constructor
  · intro s
    have t := tail_col (κ := κ) (σ := σ) h0 (x := σ) (by norm_num) (by norm_num) (bb := bb) (c := uu) bb_nonneg
      (K := 20) (P := 20) (by norm_num; linarith) (by norm_num; linarith) (C := 396 / 100) (D := 566 / 100) (by norm_num)
      (fun m => (uu_pos m).le) uu_high (s := s) (ub_real s) d
    have q := tailQ_le (y := κ * (σ + 1)) (by positivity) (z := 3149802625 / 10000000000 * (68 / 25))
      (by push_cast; norm_num; linarith)
    have c := (Rat.cast_le (K := ℝ)).2 tail1
    push_cast at c
    calc ∑ m ∈ s, uu m * |Rm κ qb lam bb vv ee 21 m (20 + d)|
        ≤ tauN / 2 ^ 20 * ∑ m ∈ s, uu m * (Kb κ bb 21 m (20 + d) + Kb κ bb 21 0 (20 + d) * bb m) := by
          rw [mul_sum]; refine sum_le_sum fun m _ => ?_
          rw [R, abs_mul, abs_of_nonneg tau0]
          have h1 : |Kb κ bb 21 m (20 + d) - Kb κ bb 21 0 (20 + d) * bb m|
              ≤ Kb κ bb 21 m (20 + d) + Kb κ bb 21 0 (20 + d) * bb m := by
            have h2 : 0 ≤ Kb κ bb 21 0 (20 + d) * bb m := mul_nonneg (kn 0) (bb_nonneg m)
            have h3 := kn m
            exact abs_le.2 ⟨by linarith, by linarith⟩
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 tau0) (uu_pos m).le
          linarith
      _ ≤ tauN / 2 ^ 20 * _ := mul_le_mul_of_nonneg_left t tau0
      _ ≤ tauN / 2 ^ 20 * ((396 / 100 + 566 / 100) * (tailQ (3149802625 / 10000000000 * (68 / 25)) : ℚ) / σ ^ 20
            * σ ^ (20 + d)) := by gcongr
      _ = (tauN / 2 ^ 20 * (396 / 100 + 566 / 100) * (tailQ (3149802625 / 10000000000 * (68 / 25)) : ℚ))
            / σ ^ 20 * σ ^ (20 + d) := by ring
      _ ≤ (931 / 1000 * (43 / 25) ^ 20) / σ ^ 20 * σ ^ (20 + d) := by gcongr
      _ = _ := by rw [mul_div_assoc, div_self (by positivity), mul_one]
  · have t := tail_col (κ := κ) (σ := σ) h0 (x := 1 / 2) (by norm_num) (by norm_num) (bb := bb) (c := ee) bb_nonneg
      (K := 20) (P := 20) (by norm_num; linarith) (by norm_num; linarith) (C := 3643) (D := 164 / 1000) (by norm_num)
      ee_nonneg ee_le (s := range 16) lb_real d
    have q := tailQ_le (y := κ * (1 / 2 + 1)) (by positivity) (z := 3149802625 / 10000000000 * (3 / 2))
      (by push_cast; norm_num; linarith)
    have c := (Rat.cast_le (K := ℝ)).2 tail2
    push_cast at c
    rw [ee_zero (show 16 ≤ 20 + d by omega), mul_zero, sub_zero]
    calc |∑ m ∈ range 16, ee m * (Rm κ qb lam bb vv ee 21 m (20 + d) + lam * vv m * 0)|
        ≤ tauN / 2 ^ 20 * ∑ m ∈ range 16, ee m * (Kb κ bb 21 m (20 + d) + Kb κ bb 21 0 (20 + d) * bb m) := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          rw [mul_sum]; refine sum_le_sum fun m _ => ?_
          rw [mul_zero, add_zero, R, abs_mul, abs_mul, abs_of_nonneg tau0, abs_of_nonneg (ee_nonneg m)]
          have h1 : |Kb κ bb 21 m (20 + d) - Kb κ bb 21 0 (20 + d) * bb m|
              ≤ Kb κ bb 21 m (20 + d) + Kb κ bb 21 0 (20 + d) * bb m := by
            have h2 : 0 ≤ Kb κ bb 21 0 (20 + d) * bb m := mul_nonneg (kn 0) (bb_nonneg m)
            have h3 := kn m
            exact abs_le.2 ⟨by linarith, by linarith⟩
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 tau0) (ee_nonneg m)
          linarith
      _ ≤ tauN / 2 ^ 20 * _ := mul_le_mul_of_nonneg_left t tau0
      _ ≤ tauN / 2 ^ 20 * ((3643 + 164 / 1000) * (tailQ (3149802625 / 10000000000 * (3 / 2)) : ℚ) / σ ^ 20
            * σ ^ (20 + d)) := by gcongr
      _ = (tauN / 2 ^ 20 * (3643 + 164 / 1000) * (tailQ (3149802625 / 10000000000 * (3 / 2)) : ℚ))
            / σ ^ 20 * σ ^ (20 + d) := by ring
      _ ≤ (21 / 1000000 * (43 / 25) ^ 20) / σ ^ 20 * σ ^ (20 + d) := by gcongr
      _ = _ := by rw [mul_div_assoc, div_self (by positivity), mul_one]

end Dyson.Num

/-! ## 12. All constants together -/

open Finset
open scoped BigOperators Nat

namespace Dyson.Num

/-! ### The remaining checks -/

noncomputable def hiV : List ℕ := quad 1 tD tKh bbN vN
noncomputable def loV : List ℕ := quad 0 tD tKl bbN vN
noncomputable def hiB : List ℕ := quad 1 tD tKh bbN bbN
noncomputable def loB : List ℕ := quad 0 tD tKl bbN bbN
noncomputable def rowV (m : ℕ) : ℕ := row tauN lamN hiV loV (cf vN m) (cf vN m) m
noncomputable def rowB (m : ℕ) : ℕ := row 1 0 hiB loB 0 0 m

theorem k_Lv : dot ellN vN = ONE * ONE := by decide +kernel
theorem k_B : sumN 21 (fun m => cf tW m * cf bbN m) * 10000 ≤ 30438 * ONE ^ 2 := by decide +kernel
theorem k_Vs : sumN 16 (fun m => cf tW m * cf vN m) * 1000 ≤ 14157 * ONE ^ 2 := by decide +kernel
theorem k_Vu : sumN 16 (fun m => wtN m * cf tW m * cf vN m) * 1000 ≤ 26266 * (100 * ONE ^ 2) := by decide +kernel
theorem k_Ls : ∀ m < 16, cf ellN m * 10000 ≤ 1197 * cf tWl m := by decide +kernel
theorem k_vu : sumN 36 (fun m => wtN m * cf tW m * rowV m) * 10000 ≤ 18 * (100 * 2 ^ 20 * ONE ^ 2) := by
  decide +kernel
theorem k_vl : sumN 16 (fun m => cf ellN m * rowV m) * 10000000 ≤ 5 * (2 ^ 20 * ONE ^ 2) := by decide +kernel
theorem k_rs : sumN 41 (fun m => cf tW m * rowB m) * 10000000 ≤ 3 * ONE ^ 2 := by decide +kernel
theorem k_ru : sumN 41 (fun m => wtN m * cf tW m * rowB m) * 10000000 ≤ 3 * (100 * ONE ^ 2) := by decide +kernel
theorem k_rl : sumN 16 (fun m => cf ellN m * rowB m) * 1000000000000 ≤ ONE ^ 2 := by decide +kernel
theorem k_q1 : cf hiB 0 * tauN * 100000000 ≤ (2 ^ 21 * 100000000 + 24 * tauN) * ONE := by decide +kernel
theorem k_q2 : 2 ^ 21 * 100000000 * ONE ≤ (cf loB 0 * 100000000 + 24 * ONE) * tauN := by decide +kernel

/-! ### Sizes of finite sequences -/

/-- size of a finite sequence from bounds for its entries -/
theorem size_fin {w f : ℕ → ℝ} {n : ℕ} (_ : ∀ m, 0 < w m) (h0 : ∀ m, n ≤ m → f m = 0) {r : ℕ → ℕ} {c b : ℝ}
    (hc : 0 < c) (h : ∀ m < n, w m * |f m| * c ≤ r m) (hr : (sumN n r : ℝ) ≤ b * c) :
    Gd w f ∧ nr w f ≤ b := by
  have H := finite_size (v := w) (f := f) (s := range n) fun l hl => h0 l (by simpa using hl)
  refine ⟨H.1, ?_⟩
  rw [H.2]
  refine le_of_mul_le_mul_right (le_trans ?_ hr) hc
  rw [sum_mul, sumN_eq]; push_cast
  exact sum_le_sum fun m hm => h m (mem_range.1 hm)

theorem ell_fin {f : ℕ → ℝ} {r : ℕ → ℕ} {c b : ℝ} (hc : 0 < c) (h : ∀ m < 16, ee m * |f m| * c ≤ r m)
    (hr : (sumN 16 r : ℝ) ≤ b * c) : |∑ m ∈ range 16, ee m * f m| ≤ b := by
  refine le_of_mul_le_mul_right (le_trans ?_ hr) hc
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hc.le).trans ?_
  rw [sum_mul, sumN_eq]; push_cast
  refine sum_le_sum fun m hm => ?_
  rw [abs_mul, abs_of_nonneg (ee_nonneg m)]; exact h m (mem_range.1 hm)

theorem w_up {m : ℕ} (hm : m < 74) : pw σ m * ONE ≤ cf tW m := by
  have := tW_up m (by rw [tW, length_pTab]; exact hm)
  unfold pw; linarith

theorem uu_up {m : ℕ} (hm : m < 74) : uu m * (100 * ONE) ≤ wtN m * cf tW m := by
  have := w_up hm
  unfold uu; unfold pw at this
  calc _ = wtN m * (σ ^ m * ONE) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)

theorem bb_mul (m : ℕ) : |bb m| * ONE = cf bbN m := by
  rw [abs_of_nonneg (bb_nonneg m)]; unfold bb; rw [div_mul_cancel₀ _ O.ne']
theorem vv_mul (m : ℕ) : |vv m| * ONE = cf vN m := by
  rw [abs_of_nonneg (vv_nonneg m)]; unfold vv; rw [div_mul_cancel₀ _ O.ne']
theorem ee_mul (m : ℕ) : ee m * ONE = cf ellN m := by unfold ee; rw [div_mul_cancel₀ _ O.ne']

section
variable {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32)
include h0 h

theorem Q_zero_of {G : List ℕ} {m : ℕ} (hm : 20 + G.length ≤ m) :
    Q κ bb (sq G) m = 0 := by
  have h1 := Q_hasSum h0 hσ (hs h0 h) (sq_good bbN) (sq_good G) m
  refine h1.unique ?_
  have : (fun q => (q.choose m : ℝ) * (κ ^ q * ∑ z ∈ antidiagonal q, A z.1 z.2 * (sq bbN z.1 * sq G z.2))) = 0 := by
    funext q
    rcases lt_or_ge q m with hq | hq
    · rw [Nat.choose_eq_zero_of_lt hq]; simp
    · have : ∑ z ∈ antidiagonal q, A z.1 z.2 * (sq bbN z.1 * sq G z.2) = 0 := sum_eq_zero fun z hz => by
        have hz : z.1 + z.2 = q := mem_antidiagonal.1 hz
        rcases le_or_gt 21 z.1 with h2 | h2
        · rw [show sq bbN z.1 = 0 from bb_zero h2]; ring
        · rw [show sq G z.2 = 0 by unfold sq; rw [cf_big (by omega)]; simp]; ring
      rw [this]; simp
  rw [this]; exact hasSum_zero

/-- the error of the growing direction -/
theorem vec_entry (m : ℕ) : |((2 / qb) • (Q κ bb vv - Q κ bb vv 0 • bb) - lam • vv) m| * (2 ^ 20 * ONE) ≤ rowV m := by
  have e1 := encl h0 h (G := vN) (by decide) (by decide) m
  have e2 := encl h0 h (G := vN) (by decide) (by decide) 0
  have x : vv m * ONE = cf vN m := by unfold vv; rw [div_mul_cancel₀ _ O.ne']
  have r := row_spec (t := tauN) (l := lamN) (xl := cf vN m) (xh := cf vN m) (x := vv m) e1.1 e1.2 e2.1 e2.2 x.ge x.le
  have e : ((2 / qb) • (Q κ bb vv - Q κ bb vv 0 • bb) - lam • vv) m * 2 ^ 20
      = tauN * (Q κ bb (sq vN) m - Q κ bb (sq vN) 0 * bb m) - lamN * vv m := by
    change (2 / qb * (Q κ bb vv m - Q κ bb vv 0 * bb m) - lam * vv m) * 2 ^ 20 = _
    rw [two_qb]; unfold lam; change _ = tauN * (Q κ bb vv m - Q κ bb vv 0 * bb m) - lamN * vv m; field_simp
  rw [← e, abs_mul, abs_of_pos pow20] at r
  calc _ = _ := by ring
    _ ≤ _ := r

theorem vec_zero {m : ℕ} (hm : 36 ≤ m) : ((2 / qb) • (Q κ bb vv - Q κ bb vv 0 • bb) - lam • vv) m = 0 := by
  have : Q κ bb vv m = 0 := Q_zero_of h0 h (G := vN) (by exact hm)
  change 2 / qb * (Q κ bb vv m - Q κ bb vv 0 * bb m) - lam * vv m = 0
  rw [this, bb_zero (by omega), vv_zero (by omega)]; ring

theorem res_entry (m : ℕ) : |(Q κ bb bb - Q κ bb bb 0 • bb) m| * ONE ≤ rowB m := by
  have e1 := encl h0 h (G := bbN) (by decide) (by decide) m
  have e2 := encl h0 h (G := bbN) (by decide) (by decide) 0
  have r := row_spec (t := 1) (l := 0) (xl := 0) (xh := 0) (x := 0) e1.1 e1.2 e2.1 e2.2 (by simp) (by simp)
  have e : (Q κ bb bb - Q κ bb bb 0 • bb) m
      = (1 : ℕ) * (Q κ bb (sq bbN) m - Q κ bb (sq bbN) 0 * bb m) - (0 : ℕ) * (0 : ℝ) := by
    change Q κ bb bb m - Q κ bb bb 0 * bb m = (1 : ℕ) * (Q κ bb bb m - Q κ bb bb 0 * bb m) - (0 : ℕ) * (0 : ℝ)
    push_cast; ring
  rw [e]; exact r

theorem res_zero {m : ℕ} (hm : 41 ≤ m) : (Q κ bb bb - Q κ bb bb 0 • bb) m = 0 := by
  have : Q κ bb bb m = 0 := Q_zero_of h0 h (G := bbN) (by exact hm)
  change Q κ bb bb m - Q κ bb bb 0 * bb m = 0
  rw [this, bb_zero (by omega)]; ring

theorem kσ : 0 ≤ κ / σ ∧ κ / σ ≤ 18313 / 100000 := by
  have := κ_le h0 h
  exact ⟨by positivity, by rw [div_le_iff₀ (by norm_num)]; norm_num; linarith⟩

omit h0 h in
theorem qb_eq : qb = 2097152 / 1578861 := by unfold qb; norm_num [tauN]

/-- All constants of the proof together. -/
noncomputable def frame : Frame κ where
  σ := σ
  qb := qb
  lam := lam
  ν := 931 / 1000
  ε := 21 / 1000000
  Cu := 396 / 100
  B := 3.0438
  Vs := 14.157
  Vu := 26.266
  Ls := 0.1197
  Nρ := 0.0018
  lρ := 0.0000005
  rs := 0.0000003
  ru := 0.0000003
  rl := 0.000000000001
  eq := 0.00000024
  rx := 0.000004
  ry := 0.0004
  R := 0.00045663
  e0 := 0.0005094
  eN := 0.003262
  E := 0.006549
  axx := 0.0111
  axy := 0.000805
  ayx := 0.6605
  ayy := 0.97808
  resx := 0.000000000000754
  resy := 0.000000226
  bb := bb
  v := vv
  ell := ee
  u := uu
  N := 16
  hκ := h0
  hσ := hσ
  hs := hs h0 h
  u_lo := uu_low
  u_hi := uu_high
  hCu := by norm_num
  hqb := by rw [qb_eq]; norm_num
  bb0 := by
    have : cf bbN 0 = ONE := by decide +kernel
    unfold bb; rw [this]; exact div_self O.ne'
  v0 := by
    have : cf vN 0 = 0 := by decide +kernel
    unfold vv; rw [this]; simp
  gbb := sq_good bbN
  gv := sq_good vN
  Lv := by
    have O := O
    have k := k_Lv
    rw [dot_eq ellN vN 16 lenEll] at k
    have k' : ∑ m ∈ range 16, (cf ellN m : ℝ) * cf vN m = ONE * ONE := by exact_mod_cast k
    have e : ∀ m, ee m * vv m = (cf ellN m : ℝ) * cf vN m / (ONE * ONE) := fun m => by
      unfold ee vv; field_simp
    rw [sum_congr rfl fun m _ => e m, ← sum_div, k']; exact div_self (by positivity)
  hB := (size_fin (n := 21) (r := fun m => cf tW m * cf bbN m) (c := ONE * ONE) (pw_pos hσ)
    (fun m hm => bb_zero hm) (by have := O; positivity) (fun m hm => by
      calc _ = pw σ m * ONE * (|bb m| * ONE) := by ring
        _ ≤ _ := by rw [bb_mul]; push_cast; exact mul_le_mul_of_nonneg_right (w_up (by omega)) (Nat.cast_nonneg _))
    (by have k : (sumN 21 (fun m => cf tW m * cf bbN m) : ℝ) * 10000 ≤ 30438 * ONE ^ 2 := by exact_mod_cast k_B
        linarith)).2
  hVs := (size_fin (n := 16) (r := fun m => cf tW m * cf vN m) (c := ONE * ONE) (pw_pos hσ)
    (fun m hm => vv_zero hm) (by have := O; positivity) (fun m hm => by
      calc _ = pw σ m * ONE * (|vv m| * ONE) := by ring
        _ ≤ _ := by rw [vv_mul]; push_cast; exact mul_le_mul_of_nonneg_right (w_up (by omega)) (Nat.cast_nonneg _))
    (by have k : (sumN 16 (fun m => cf tW m * cf vN m) : ℝ) * 1000 ≤ 14157 * ONE ^ 2 := by exact_mod_cast k_Vs
        linarith)).2
  hVu := (size_fin (n := 16) (r := fun m => wtN m * cf tW m * cf vN m) (c := 100 * ONE * ONE) uu_pos
    (fun m hm => vv_zero hm) (by have := O; positivity) (fun m hm => by
      calc _ = uu m * (100 * ONE) * (|vv m| * ONE) := by ring
        _ ≤ _ := by rw [vv_mul]; push_cast; exact mul_le_mul_of_nonneg_right (uu_up (by omega)) (Nat.cast_nonneg _))
    (by have k : (sumN 16 (fun m => wtN m * cf tW m * cf vN m) : ℝ) * 1000 ≤ 26266 * (100 * ONE ^ 2) := by
          exact_mod_cast k_Vu
        linarith)).2
  hLs0 := by norm_num
  hLs := by
    intro f gf
    have O := O
    have l : ∀ m < 16, ee m ≤ 0.1197 * pw σ m := by
      intro m hm
      have k : (cf ellN m : ℝ) * 10000 ≤ 1197 * cf tWl m := by exact_mod_cast k_Ls m hm
      have w := tWl_low m
      unfold ee pw; rw [div_le_iff₀ O]; linarith
    calc _ ≤ ∑ m ∈ range 16, |ee m * f m| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ range 16, 0.1197 * (pw σ m * |f m|) := sum_le_sum fun m hm => by
          rw [abs_mul, abs_of_nonneg (ee_nonneg m), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (l m (mem_range.1 hm)) (abs_nonneg _)
      _ = 0.1197 * ∑ m ∈ range 16, pw σ m * |f m| := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (gf.sum_le_tsum _ fun m _ => mul_nonneg (pw_pos hσ m).le (abs_nonneg _)) (by norm_num)
  main_u := by
    intro y gy y0 Ly
    have gyu : Gd uu y := Summable.of_nonneg_of_le (fun l => mul_nonneg (uu_pos l).le (abs_nonneg _))
      (fun l => by
        have := mul_le_mul_of_nonneg_right (uu_high l) (abs_nonneg (y l))
        calc _ ≤ 396 / 100 * σ ^ l * |y l| := this
          _ = 396 / 100 * (pw σ l * |y l|) := by unfold pw; ring) (Summable.mul_left (396 / 100) gy)
    refine (main_bounds (K := 21) (N := 16) (v := vv) (ell := ee) (lam := lam) (ε := 21 / 1000000) h0 hσ (hs h0 h)
      (fun k hk => bb_zero hk) (sq_good bbN) (fun p hp => ee_zero hp) ?_ uu_pos gy gyu y0 Ly
      (fun p hp s => ?_) fun p hp => ?_).1
    · have O := O
      have k := k_Lv
      rw [dot_eq ellN vN 16 lenEll] at k
      have k' : ∑ m ∈ range 16, (cf ellN m : ℝ) * cf vN m = ONE * ONE := by exact_mod_cast k
      have e : ∀ m, ee m * vv m = (cf ellN m : ℝ) * cf vN m / (ONE * ONE) := fun m => by
        unfold ee vv; field_simp
      rw [sum_congr rfl fun m _ => e m, ← sum_div, k']; exact div_self (by positivity)
    · rcases lt_or_ge p 20 with h1 | h1
      · exact col_small h0 h h1 hp s
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1; exact (col_big h0 h d).1 s
    · rcases lt_or_ge p 20 with h1 | h1
      · exact ell_small h0 h h1 hp
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1; exact (col_big h0 h d).2
  main_l := by
    intro y gy y0 Ly
    have gyu : Gd uu y := Summable.of_nonneg_of_le (fun l => mul_nonneg (uu_pos l).le (abs_nonneg _))
      (fun l => by
        have := mul_le_mul_of_nonneg_right (uu_high l) (abs_nonneg (y l))
        calc _ ≤ 396 / 100 * σ ^ l * |y l| := this
          _ = 396 / 100 * (pw σ l * |y l|) := by unfold pw; ring) (Summable.mul_left (396 / 100) gy)
    refine (main_bounds (K := 21) (N := 16) (v := vv) (ell := ee) (lam := lam) (ν := 931 / 1000) h0 hσ (hs h0 h)
      (fun k hk => bb_zero hk) (sq_good bbN) (fun p hp => ee_zero hp) ?_ uu_pos gy gyu y0 Ly
      (fun p hp s => ?_) fun p hp => ?_).2
    · have O := O
      have k := k_Lv
      rw [dot_eq ellN vN 16 lenEll] at k
      have k' : ∑ m ∈ range 16, (cf ellN m : ℝ) * cf vN m = ONE * ONE := by exact_mod_cast k
      have e : ∀ m, ee m * vv m = (cf ellN m : ℝ) * cf vN m / (ONE * ONE) := fun m => by
        unfold ee vv; field_simp
      rw [sum_congr rfl fun m _ => e m, ← sum_div, k']; exact div_self (by positivity)
    · rcases lt_or_ge p 20 with h1 | h1
      · exact col_small h0 h h1 hp s
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1; exact (col_big h0 h d).1 s
    · rcases lt_or_ge p 20 with h1 | h1
      · exact ell_small h0 h h1 hp
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1; exact (col_big h0 h d).2
  vec_u := (size_fin (n := 36) (r := fun m => wtN m * cf tW m * rowV m) (c := 100 * ONE * (2 ^ 20 * ONE)) uu_pos
    (fun m hm => vec_zero h0 h hm) (by have := O; positivity) (fun m hm => by
      have O := O
      calc _ = uu m * (100 * ONE) * (|((2 / qb) • (Q κ bb vv - Q κ bb vv 0 • bb) - lam • vv) m| * (2 ^ 20 * ONE)) := by
            ring
        _ ≤ _ := by push_cast; exact mul_le_mul (uu_up (by omega)) (vec_entry h0 h m) (by positivity) (by positivity))
    (by have k : (sumN 36 (fun m => wtN m * cf tW m * rowV m) : ℝ) * 10000 ≤ 18 * (100 * 2 ^ 20 * ONE ^ 2) := by
          exact_mod_cast k_vu
        linarith)).2
  vec_l := ell_fin (r := fun m => cf ellN m * rowV m) (c := ONE * (2 ^ 20 * ONE)) (by have := O; positivity)
    (fun m _ => by
      calc _ = ee m * ONE * (|((2 / qb) • (Q κ bb vv - Q κ bb vv 0 • bb) - lam • vv) m| * (2 ^ 20 * ONE)) := by ring
        _ ≤ _ := by rw [ee_mul]; push_cast; exact mul_le_mul_of_nonneg_left (vec_entry h0 h m) (Nat.cast_nonneg _))
    (by have k : (sumN 16 (fun m => cf ellN m * rowV m) : ℝ) * 10000000 ≤ 5 * (2 ^ 20 * ONE ^ 2) := by
          exact_mod_cast k_vl
        linarith)
  res_s := (size_fin (n := 41) (r := fun m => cf tW m * rowB m) (c := ONE * ONE) (pw_pos hσ)
    (fun m hm => res_zero h0 h hm) (by have := O; positivity) (fun m hm => by
      have O := O
      calc _ = pw σ m * ONE * (|(Q κ bb bb - Q κ bb bb 0 • bb) m| * ONE) := by ring
        _ ≤ _ := by push_cast; exact mul_le_mul (w_up (by omega)) (res_entry h0 h m) (by positivity) (by positivity))
    (by have k : (sumN 41 (fun m => cf tW m * rowB m) : ℝ) * 10000000 ≤ 3 * ONE ^ 2 := by exact_mod_cast k_rs
        linarith)).2
  res_u := (size_fin (n := 41) (r := fun m => wtN m * cf tW m * rowB m) (c := 100 * ONE * ONE) uu_pos
    (fun m hm => res_zero h0 h hm) (by have := O; positivity) (fun m hm => by
      have O := O
      calc _ = uu m * (100 * ONE) * (|(Q κ bb bb - Q κ bb bb 0 • bb) m| * ONE) := by ring
        _ ≤ _ := by push_cast; exact mul_le_mul (uu_up (by omega)) (res_entry h0 h m) (by positivity) (by positivity))
    (by have k : (sumN 41 (fun m => wtN m * cf tW m * rowB m) : ℝ) * 10000000 ≤ 3 * (100 * ONE ^ 2) := by
          exact_mod_cast k_ru
        linarith)).2
  res_l := ell_fin (r := fun m => cf ellN m * rowB m) (c := ONE * ONE) (by have := O; positivity)
    (fun m _ => by
      calc _ = ee m * ONE * (|(Q κ bb bb - Q κ bb bb 0 • bb) m| * ONE) := by ring
        _ ≤ _ := by rw [ee_mul]; push_cast; exact mul_le_mul_of_nonneg_left (res_entry h0 h m) (Nat.cast_nonneg _))
    (by have k : (sumN 16 (fun m => cf ellN m * rowB m) : ℝ) * 1000000000000 ≤ ONE ^ 2 := by exact_mod_cast k_rl
        linarith)
  res_q := by
    have O := O
    have e2 := encl h0 h (G := bbN) (by decide) (by decide) 0
    change (cf loB 0 : ℝ) ≤ Q κ bb bb 0 * ONE ∧ Q κ bb bb 0 * ONE ≤ cf hiB 0 at e2
    have k1 : (cf hiB 0 : ℝ) * tauN * 100000000 ≤ (2 ^ 21 * 100000000 + 24 * tauN) * ONE := by exact_mod_cast k_q1
    have k2 : (2 : ℝ) ^ 21 * 100000000 * ONE ≤ (cf loB 0 * 100000000 + 24 * ONE) * tauN := by exact_mod_cast k_q2
    have t : (tauN : ℝ) = 1578861 := by norm_num [tauN]
    rw [t] at k1 k2
    rw [qb_eq]
    refine abs_le.2 ⟨le_of_mul_le_mul_right ?_ O, le_of_mul_le_mul_right ?_ O⟩ <;> norm_num at * <;> linarith [e2.1, e2.2]
  hrx := by norm_num
  hry := by norm_num
  hR := by norm_num
  he0 := by obtain ⟨k0, k1⟩ := kσ h0 h; generalize κ / σ = k at *; norm_num; linarith
  he1 := by rw [qb_eq]; norm_num
  heN := by
    obtain ⟨k0, k1⟩ := kσ h0 h; generalize κ / σ = k at *
    rw [qb_eq, div_le_iff₀ (by norm_num)]; norm_num; linarith
  hE := by
    obtain ⟨k0, k1⟩ := kσ h0 h; generalize κ / σ = k at *
    rw [qb_eq]
    have a1 : (2 * 0.00045663 * (1 + k * 3.0438) + k * (2 * 3.0438 + 2 * 0.00045663) * 0.003262)
        / (2097152 / 1578861 - 0.0005094) ≤ (0.0038185 : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]; norm_num; linarith
    have a2 : 0.0005094 / (2097152 / 1578861 * (2097152 / 1578861 - 0.0005094)) * (2 * 3.0438 * (1 + k * 3.0438))
        ≤ (0.0027388 : ℝ) := by norm_num; linarith
    norm_num at a1 a2 ⊢; linarith
  hE0 := by norm_num
  hν := by norm_num
  hε := by norm_num
  haxx := by norm_num
  haxy := by norm_num
  hayy := by norm_num
  hayx := by norm_num
  hresx := by rw [qb_eq]; norm_num
  hresy := by rw [qb_eq]; norm_num
  hinv := by norm_num

end
end Dyson.Num

/-! ## 13. A certificate for one magnet -/

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson.Num

/-! ### The start: one atom -/

/-- `Σ (b sᵢ) ^ l / (k (2 · 10 ^ 20) ^ l l!)`, multiplied by `2 ^ 192`; `sᵢ` are the squares of the spins and
`β = b / 10 ^ 20` -/
def ent (k : ℕ) (s : ℕ → ℕ) (b l : ℕ) : ℕ :=
  sumN k (fun i => (b * s i) ^ l) * ONE / (k * (200000000000000000000 ^ l * l !))

def start (k : ℕ) (s : ℕ → ℕ) (b : ℕ) : St :=
  ⟨(List.range 37).map fun l => ent k s b l, (List.range 37).map fun l => ent k s b l + 1, 2 ^ 100, 1⟩

theorem cancel_pow {t : ℝ} (ht : 0 < t) {c D L : ℝ} (hc : 0 < c) (hD : 0 < D) (hL : 0 < L) (x : ℝ) (l : ℕ) :
    t ^ l * ((c * (x / t * D) ^ l) / (c * (D ^ l * L))) = x ^ l / L := by
  rw [mul_pow, div_pow]; field_simp

theorem cf_range (f : ℕ → ℕ) (n i : ℕ) : cf ((List.range n).map f) i = if i < n then f i else 0 := by
  unfold cf; rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  split_ifs with h
  · rw [List.getElem?_range h]; rfl
  · rw [List.getElem?_eq_none (by simpa using h)]; rfl

section
variable {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) (s : ℕ → ℕ)
  (hs' : ∀ i : Fin k, a i ^ 2 = s i)

include hk hs' in
theorem start_real (b l : ℕ) : hh κ a ((b : ℝ) / 100000000000000000000) 0 l
    = (∑ i ∈ range k, ((b * s i : ℕ) : ℝ) ^ l) / (k * (200000000000000000000 ^ l * l !)) := by
  have kp : (0 : ℝ) < k := by exact_mod_cast hk
  have e0 : mom κ a ((b : ℝ) / 100000000000000000000) 0 0 = k := by
    unfold mom
    change ∑ x : Fin k, Real.exp (_ * 0) * _ = _
    simp
  have e1 : mom κ a ((b : ℝ) / 100000000000000000000) 0 l
      = (∑ i ∈ range k, ((b * s i : ℕ) : ℝ) ^ l) / (200000000000000000000 ^ l * l !) := by
    unfold mom
    change ∑ x : Fin k, Real.exp (_ * 0) * ((_ * κ ^ 0 * a x ^ 2 / 2) ^ l / l !) = _
    rw [← Fin.sum_univ_eq_sum_range (fun i => ((b * s i : ℕ) : ℝ) ^ l) k, sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [hs' x, mul_zero, Real.exp_zero, one_mul, pow_zero, mul_one]
    have : ((b : ℝ) / 100000000000000000000 * (s x : ℝ) / 2) = ((b * s x : ℕ) : ℝ) / 200000000000000000000 := by
      push_cast; ring
    rw [this, div_pow]; field_simp
  change 1 / mom κ a _ 0 0 * mom κ a _ 0 l = _
  rw [e0, e1]; field_simp

include hk hs' in
theorem start_ok (b : ℕ) (hb : ∀ i < k, b * s i * 43 ≤ 11000000000000000000000) :
    Ok σ 37 (hh κ a ((b : ℝ) / 100000000000000000000) 0) (start k s b) := by
  have O := O
  have kp : (0 : ℝ) < k := by exact_mod_cast hk
  set f := hh κ a ((b : ℝ) / 100000000000000000000) 0 with hf
  have fr : ∀ l, f l = (∑ i ∈ range k, ((b * s i : ℕ) : ℝ) ^ l) / (k * (200000000000000000000 ^ l * l !)) :=
    start_real hk a s hs' b
  have fpos : ∀ l, 0 ≤ f l := fun l => by rw [fr]; positivity
  have dpos : ∀ l, 0 < k * (200000000000000000000 ^ l * l !) := fun l => by positivity
  have fe : ∀ l, f l * ONE = ((sumN k (fun i => (b * s i) ^ l) * ONE : ℕ) : ℝ)
      / ((k * (200000000000000000000 ^ l * l !) : ℕ) : ℝ) := fun l => by
    rw [fr, sumN_eq]; push_cast; ring
  refine ⟨by simp [start], fun i => ?_, fun i hi => ?_, ?_⟩
  · change ((cf ((List.range 37).map _) i : ℕ) : ℝ) ≤ _
    rw [cf_range]; split_ifs
    · rw [fe]; exact Nat.cast_div_le
    · have := fpos i; simp only [Nat.cast_zero]; positivity
  · change _ ≤ ((cf ((List.range 37).map fun l => ent k s b l + 1) i : ℕ) : ℝ)
    rw [cf_range, if_pos hi, fe]; exact div_up _ _ (dpos i)
  · -- the rest of the series
    have X0 : (0 : ℝ) ≤ 11 / 5 := by norm_num
    have term : ∀ l, σ ^ l * f l ≤ (11 / 5) ^ l / l ! := by
      intro l
      have lf : (0 : ℝ) < l ! := by positivity
      rw [fr]
      have e : ∑ i ∈ range k, ((b * s i : ℕ) : ℝ) ^ l ≤ k * (11 / 5 / σ * 200000000000000000000) ^ l := by
        calc _ ≤ ∑ i ∈ range k, (11 / 5 / σ * 200000000000000000000 : ℝ) ^ l := by
              refine sum_le_sum fun i hi => pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
              have c : ((b * s i : ℕ) : ℝ) * 43 ≤ 11000000000000000000000 := by exact_mod_cast hb i (mem_range.1 hi)
              norm_num at c ⊢; linarith
          _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
      calc σ ^ l * ((∑ i ∈ range k, ((b * s i : ℕ) : ℝ) ^ l) / (k * (200000000000000000000 ^ l * l !)))
          ≤ σ ^ l * ((k * (11 / 5 / σ * 200000000000000000000) ^ l) / (k * (200000000000000000000 ^ l * l !))) := by
            gcongr
        _ = _ := cancel_pow (by norm_num) kp (by norm_num) lf _ _
    have H := mul_exp (11 / 5) 37
    have le1 : ∀ l, pw σ l * |tl 37 f l| ≤ (l.choose 37 : ℝ) * ((11 / 5) ^ l / l !) := by
      intro l
      unfold tl; split_ifs with hl
      · simp only [abs_zero, mul_zero]; positivity
      · rw [abs_of_nonneg (fpos l)]
        have c : (1 : ℝ) ≤ l.choose 37 := by exact_mod_cast Nat.choose_pos (by omega)
        have t0 : (0 : ℝ) ≤ (11 / 5) ^ l / l ! := by positivity
        calc _ ≤ _ := term l
          _ ≤ _ := by nlinarith
    have S1 : Summable fun l => pw σ l * |tl 37 f l| :=
      Summable.of_nonneg_of_le (fun l => mul_nonneg (pw_pos hσ l).le (abs_nonneg _)) le1 H.summable
    have b1 : nr (pw σ) (tl 37 f) ≤ Real.exp (11 / 5) * ((11 / 5) ^ 37 / 37 !) := by
      rw [← H.tsum_eq]; exact Summable.tsum_le_tsum le1 S1 H.summable
    have b2 : Real.exp (11 / 5) ≤ 27 := by
      have e1 := Real.add_one_le_exp (-(1 / 5 : ℝ))
      have e2 : Real.exp (1 / 5) ≤ 5 / 4 := by
        have p := Real.exp_pos (1 / 5 : ℝ)
        have : Real.exp (-(1 / 5 : ℝ)) * Real.exp (1 / 5) = 1 := by rw [← Real.exp_add]; simp
        nlinarith
      calc Real.exp (11 / 5) = Real.exp (1 / 5) ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (5 / 4) ^ 11 := pow_le_pow_left₀ (Real.exp_pos _).le e2 _
        _ ≤ 27 := by norm_num
    change nr (pw σ) (tl 37 f) * ONE ≤ ((2 ^ 100 : ℕ) : ℝ)
    calc nr (pw σ) (tl 37 f) * ONE ≤ 27 * ((11 / 5) ^ 37 / 37 !) * (ONE : ℝ) := by
          refine mul_le_mul_of_nonneg_right (b1.trans ?_) O.le
          exact mul_le_mul_of_nonneg_right b2 (by positivity)
      _ ≤ _ := by
          have : (37 ! : ℕ) = 13763753091226345046315979581580902400000000 := by decide +kernel
          rw [this]; norm_num [ONE]

include h0 in
omit hs' in
theorem hh_nonneg {β : ℝ} (hβ : 0 ≤ β) [Nonempty (Fin k)] (n l : ℕ) : 0 ≤ hh κ a β n l := by
  change 0 ≤ 1 / mom κ a β n 0 * mom κ a β n l
  have := mom_zero_pos κ a β n; have := mom_nonneg h0.le a hβ n l; positivity

omit hs' in
theorem hh_zero [Nonempty (Fin k)] (β : ℝ) (n : ℕ) : hh κ a β n 0 = 1 := by
  change 1 / mom κ a β n 0 * mom κ a β n 0 = 1
  have := mom_zero_pos κ a β n; field_simp

include h0 in
omit hs' in
theorem hh_good [Nonempty (Fin k)] {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) : Gd (pw σ) (hh κ a β n) :=
  (mom_good h0 hσ a hβ n).smul _

include h0 in
omit hs' in
/-- colder magnets have larger moments -/
theorem hh_mono [Nonempty (Fin k)] (τ : Fin k ≃ Fin k) (ht : ∀ i, a (τ i) = -a i) {β β' : ℝ} (hβ : 0 ≤ β)
    (hb : β ≤ β') (n l : ℕ) : hh κ a β n l ≤ hh κ a β' n l := by
  have e : ∀ β : ℝ, hh κ a β n l
      = (β * κ ^ n / 2) ^ l / l ! * mean κ a β n (fun x => (spin a n x ^ 2) ^ l) := by
    intro β
    change 1 / mom κ a β n 0 * mom κ a β n l = _
    have e0 : ∑ x : Conf (Fin k) n, Real.exp (β * bond κ a n x) = mom κ a β n 0 := by unfold mom; simp
    unfold mean; rw [mom_eq κ a β n l, e0]
    simp only [pow_mul]; ring
  rw [e, e]
  have m := mean_mono h0.le a τ ht hβ hb n l
  have m0 : 0 ≤ mean κ a β n (fun x => (spin a n x ^ 2) ^ l) := by
    unfold mean; positivity
  have c : (β * κ ^ n / 2) ^ l / l ! ≤ (β' * κ ^ n / 2) ^ l / l ! := by gcongr
  exact mul_le_mul c m m0 (by have := hβ.trans hb; positivity)

end

/-! ### The certificate -/

noncomputable def run (k : ℕ) (s : ℕ → ℕ) (b : ℕ) : St := iter 37 tD tKl tKh tW tV tC 58 (start k s b)

/-- what the kernel checks for one magnet; `s1` and `s2` are the bounds after 58 doublings, at two temperatures -/
def Good (s1 s2 : St) : Prop :=
  s1.ok ≠ 0 ∧ s2.ok ≠ 0
    ∧ dot ellN s2.hi * 10000000 ≤ dot ellN bbN * 10000000 + 18 * ONE ^ 2
    ∧ dot ellN bbN * 10000000 ≤ dot ellN s1.lo * 10000000 + 18 * ONE ^ 2
    ∧ dot ellN bbN * 10000000 + 8 * ONE ^ 2 ≤ dot ellN s2.lo * 10000000
    ∧ dot ellN s1.hi * 10000000 + 8 * ONE ^ 2 ≤ dot ellN bbN * 10000000
    ∧ sumN 37 (fun m => wtN m * cf tW m * max (cf s2.hi m - cf bbN m) (cf bbN m - cf s1.lo m)) * 1000000
        + 396 * s2.T * ONE * 1000000 ≤ 352 * (100 * ONE ^ 2)

noncomputable instance (s1 s2 : St) : Decidable (Good s1 s2) := by unfold Good; infer_instance

theorem P1 : (0 : ℝ) < ONE ^ 2 := pow_pos O 2
theorem P2 : (0 : ℝ) < ONE ^ 2 * 10000000 := mul_pos P1 (by norm_num)
theorem P3 : (0 : ℝ) < 100 * ONE * ONE := mul_pos (mul_pos (by norm_num) O) O
theorem P4 : (0 : ℝ) < 100 * ONE := mul_pos (by norm_num) O

theorem ell_bounds {f : ℕ → ℝ} {F : List ℕ} : (∀ i < 16, f i * ONE ≤ cf F i) →
    (∑ m ∈ range 16, ee m * f m) * ONE ^ 2 ≤ dot ellN F := by
  intro hf
  rw [dot_eq ellN F 16 lenEll, sum_mul]; push_cast
  refine sum_le_sum fun m hm => ?_
  calc ee m * f m * ONE ^ 2 = (ee m * ONE) * (f m * ONE) := by ring
    _ ≤ _ := by rw [ee_mul]; exact mul_le_mul_of_nonneg_left (hf m (mem_range.1 hm)) (Nat.cast_nonneg _)

theorem ell_bounds' {f : ℕ → ℝ} {F : List ℕ} : (∀ i, (cf F i : ℝ) ≤ f i * ONE) →
    (dot ellN F : ℝ) ≤ (∑ m ∈ range 16, ee m * f m) * ONE ^ 2 := by
  intro hf
  rw [dot_eq ellN F 16 lenEll, sum_mul]; push_cast
  refine sum_le_sum fun m hm => ?_
  calc _ ≤ (ee m * ONE) * (f m * ONE) := by rw [ee_mul]; exact mul_le_mul_of_nonneg_left (hf m) (Nat.cast_nonneg _)
    _ = _ := by ring

theorem certificate {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) (s : ℕ → ℕ)
    (hs' : ∀ i : Fin k, a i ^ 2 = s i) (τ : Fin k ≃ Fin k) (ht : ∀ i, a (τ i) = -a i) {b1 b2 : ℕ} (hb1 : 0 < b1)
    (hb : b1 ≤ b2) (hb2 : ∀ i < k, b2 * s i * 43 ≤ 11000000000000000000000) (good : Good (run k s b1) (run k s b2)) :
    ∃ β : ℝ, (b1 : ℝ) / 100000000000000000000 ≤ β ∧ β ≤ (b2 : ℝ) / 100000000000000000000
      ∧ ∀ n, (frame h0 h).In (hh κ a β (58 + n)) := by
  have O := O
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨ok1, ok2, g1, g2, g3, g4, g5⟩ := good
  set β₁ : ℝ := (b1 : ℝ) / 100000000000000000000 with hβ₁
  set β₂ : ℝ := (b2 : ℝ) / 100000000000000000000 with hβ₂
  have p1 : 0 < β₁ := by have : (0 : ℝ) < b1 := by exact_mod_cast hb1
                         positivity
  have p12 : β₁ ≤ β₂ := by have : (b1 : ℝ) ≤ b2 := by exact_mod_cast hb
                           exact div_le_div_of_nonneg_right this (by norm_num)
  have O1 : Ok σ 37 (hh κ a β₁ 58) (run k s b1) :=
    iter_ok h0 hσ (hs h0 h) (tab h0 h) 58 (fun n => hh κ a β₁ n) _ (hh_zero a β₁) (hh_nonneg h0 a p1.le)
      (hh_good h0 a p1.le) (fun n => hh_succ h0 hσ (hs h0 h) a τ ht p1.le n)
      (start_ok hk a s hs' b1 fun i hi => le_trans (by gcongr) (hb2 i hi)) ok1
  have p2 : 0 < β₂ := p1.trans_le p12
  have O2 : Ok σ 37 (hh κ a β₂ 58) (run k s b2) :=
    iter_ok h0 hσ (hs h0 h) (tab h0 h) 58 (fun n => hh κ a β₂ n) _ (hh_zero a β₂) (hh_nonneg h0 a p2.le)
      (hh_good h0 a p2.le) (fun n => hh_succ h0 hσ (hs h0 h) a τ ht p2.le n) (start_ok hk a s hs' b2 hb2) ok2
  obtain ⟨-, lo1, hi1, -⟩ := O1
  obtain ⟨-, lo2, hi2, T2⟩ := O2
  have eB : (∑ m ∈ range 16, ee m * bb m) * ONE ^ 2 = dot ellN bbN := by
    rw [dot_eq ellN bbN 16 lenEll, sum_mul]; push_cast
    refine sum_congr rfl fun m _ => ?_; unfold ee bb; field_simp
  have L_eq : ∀ f : ℕ → ℝ, (frame h0 h).L (f - bb) = ∑ m ∈ range 16, ee m * f m - ∑ m ∈ range 16, ee m * bb m := by
    intro f
    change ∑ m ∈ range 16, ee m * (f m - bb m) = _
    rw [← sum_sub_distrib]; refine sum_congr rfl fun m _ => ?_; ring
  have g1' : (dot ellN (run k s b2).hi : ℝ) * 10000000 ≤ dot ellN bbN * 10000000 + 18 * ONE ^ 2 := by exact_mod_cast g1
  have g2' : (dot ellN bbN : ℝ) * 10000000 ≤ dot ellN (run k s b1).lo * 10000000 + 18 * ONE ^ 2 := by exact_mod_cast g2
  have g3' : (dot ellN bbN : ℝ) * 10000000 + 8 * ONE ^ 2 ≤ dot ellN (run k s b2).lo * 10000000 := by exact_mod_cast g3
  have g4' : (dot ellN (run k s b1).hi : ℝ) * 10000000 + 8 * ONE ^ 2 ≤ dot ellN bbN * 10000000 := by exact_mod_cast g4
  have P := P2
  have g5' : (sumN 37 (fun m => wtN m * cf tW m * max (cf (run k s b2).hi m - cf bbN m) (cf bbN m - cf (run k s b1).lo m)) : ℝ)
      * 1000000 + 396 * (run k s b2).T * ONE * 1000000 ≤ 352 * (100 * ONE ^ 2) := by exact_mod_cast g5
  clear g1 g2 g3 g4 g5
  have inside : ∀ β ∈ Set.Icc β₁ β₂, (frame h0 h).In (hh κ a β 58) := by
    intro β hβ
    have pβ : 0 < β := p1.trans_le hβ.1
    set f := hh κ a β 58 with hf
    have f1 : ∀ l, hh κ a β₁ 58 l ≤ f l := hh_mono h0 a τ ht p1.le hβ.1 58
    have f2 : ∀ l, f l ≤ hh κ a β₂ 58 l := hh_mono h0 a τ ht pβ.le hβ.2 58
    have fpos : ∀ l, 0 ≤ f l := hh_nonneg h0 a pβ.le 58
    have gf : Gd (pw σ) f := hh_good h0 a pβ.le 58
    have up : ∀ i < 37, f i * ONE ≤ cf (run k s b2).hi i := fun i hi =>
      (mul_le_mul_of_nonneg_right (f2 i) O.le).trans (hi2 i hi)
    have dn : ∀ i, (cf (run k s b1).lo i : ℝ) ≤ f i * ONE := fun i =>
      (lo1 i).trans (mul_le_mul_of_nonneg_right (f1 i) O.le)
    have x1 := ell_bounds (f := f) (F := (run k s b2).hi) fun i hi => up i (by omega)
    have x2 := ell_bounds' (f := f) (F := (run k s b1).lo) dn
    have xL : |(frame h0 h).L (f - bb)| ≤ 0.0000018 := by
      rw [L_eq]
      refine abs_le.2 ⟨le_of_mul_le_mul_right ?_ P, le_of_mul_le_mul_right ?_ P⟩
      · have : (∑ m ∈ range 16, ee m * f m - ∑ m ∈ range 16, ee m * bb m) * (ONE ^ 2 * 10000000)
            = (∑ m ∈ range 16, ee m * f m) * ONE ^ 2 * 10000000 - (∑ m ∈ range 16, ee m * bb m) * ONE ^ 2 * 10000000 := by
          ring
        rw [this, eB]; linarith
      · have : (∑ m ∈ range 16, ee m * f m - ∑ m ∈ range 16, ee m * bb m) * (ONE ^ 2 * 10000000)
            = (∑ m ∈ range 16, ee m * f m) * ONE ^ 2 * 10000000 - (∑ m ∈ range 16, ee m * bb m) * ONE ^ 2 * 10000000 := by
          ring
        rw [this, eB]; linarith
    -- the size of everything else
    have gd : Gd (pw σ) (f - bb) := gf.sub (pw_pos hσ) (sq_good bbN)
    have gt := Gd_mono (pw_pos hσ) (tl_abs 37 f) gf
    have split : f - bb = hd 37 (f - bb) + tl 37 f := by
      funext l; change f l - bb l = hd 37 (f - bb) l + tl 37 f l
      unfold hd tl; split_ifs with hl
      · rw [add_zero]; rfl
      · rw [bb_zero (by omega)]; ring
    have gh := Gd_mono (pw_pos hσ) (hd_abs 37 (f - bb)) gd
    have T3 : nr (pw σ) (tl 37 f) * ONE ≤ (run k s b2).T := by
      refine le_trans (mul_le_mul_of_nonneg_right (nr_mono (pw_pos hσ) (fun l => ?_)
        (Gd_mono (pw_pos hσ) (tl_abs 37 _) (hh_good h0 a p2.le 58))) O.le) T2
      unfold tl; split_ifs
      · simp
      · rw [abs_of_nonneg (fpos l), abs_of_nonneg ((fpos l).trans (f2 l))]; exact f2 l
    have sz : nr uu (f - bb) ≤ 0.000352 := by
      have a1 := nr_add_le uu_pos ((frame h0 h).good_u gh) ((frame h0 h).good_u gt)
      have a2 := (frame h0 h).nr_u_le gt
      change nr uu (tl 37 f) ≤ 396 / 100 * nr (pw σ) (tl 37 f) at a2
      change nr uu (hd 37 (f - bb) + tl 37 f) ≤ nr uu (hd 37 (f - bb)) + nr uu (tl 37 f) at a1
      rw [← split] at a1
      set r : ℕ → ℕ := fun m => wtN m * cf tW m * max (cf (run k s b2).hi m - cf bbN m) (cf bbN m - cf (run k s b1).lo m)
        with hr
      have a3 : nr uu (hd 37 (f - bb)) ≤ (sumN 37 r : ℝ) / (100 * ONE * ONE) := by
        refine (size_fin (n := 37) (r := r) (c := 100 * ONE * ONE) uu_pos
          (fun m hm => by unfold hd; rw [if_neg (by omega)]) P3 (fun m hm => ?_)
          (by rw [div_mul_cancel₀ _ P3.ne'])).2
        have e1 : hd 37 (f - bb) m = f m - bb m := by unfold hd; rw [if_pos hm]; rfl
        rw [e1]
        have sub : ∀ a b : ℕ, (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := fun a b => by
          have : a ≤ (a - b) + b := by omega
          have : (a : ℝ) ≤ ((a - b : ℕ) : ℝ) + b := by exact_mod_cast this
          linarith
        have b1' : bb m * ONE = cf bbN m := by unfold bb; rw [div_mul_cancel₀ _ O.ne']
        have e2 : |f m - bb m| * ONE
            ≤ ((max (cf (run k s b2).hi m - cf bbN m) (cf bbN m - cf (run k s b1).lo m) : ℕ) : ℝ) := by
          rw [show |f m - bb m| * ONE = |f m - bb m| * |(ONE : ℝ)| by rw [abs_of_pos O], ← abs_mul, Nat.cast_max]
          refine abs_le'.2 ⟨le_max_of_le_left (le_trans ?_ (sub _ _)), le_max_of_le_right (le_trans ?_ (sub _ _))⟩
          · have := up m hm; linarith
          · have := dn m; linarith
        calc _ = uu m * (100 * ONE) * (|f m - bb m| * ONE) := by ring
          _ ≤ _ := by
            rw [hr]; push_cast at e2 ⊢
            exact mul_le_mul (uu_up (by omega)) e2 (mul_nonneg (abs_nonneg _) O.le)
              (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have a4 : nr (pw σ) (tl 37 f) ≤ ((run k s b2).T : ℝ) / ONE := by rw [le_div_iff₀ O]; exact T3
      have a5 : (sumN 37 r : ℝ) / (100 * ONE * ONE) + 396 / 100 * (((run k s b2).T : ℝ) / ONE) ≤ 0.000352 := by
        rw [div_add' _ _ _ P3.ne', div_le_iff₀ P3]
        have : 396 / 100 * (((run k s b2).T : ℝ) / ONE) * (100 * ONE * ONE) = 396 * (run k s b2).T * ONE := by
          field_simp
        rw [this]; linarith
      linarith
    refine ⟨gf, hh_zero a β 58, xL.trans ?_, ?_⟩
    · change (0.0000018 : ℝ) ≤ 0.000004; norm_num
    · change nr uu (f - bb - (frame h0 h).L (f - bb) • vv) ≤ 0.0004
      have a1 := nr_sub_le uu_pos ((frame h0 h).good_u gd) (((frame h0 h).good_u (sq_good vN)).smul ((frame h0 h).L (f - bb)))
      rw [nr_smul] at a1
      change nr uu (f - bb - (frame h0 h).L (f - bb) • vv) ≤ nr uu (f - bb) + |(frame h0 h).L (f - bb)| * nr uu vv at a1
      have a2 : nr uu vv ≤ 26.266 := (frame h0 h).hVu
      have a3 : |(frame h0 h).L (f - bb)| * nr uu vv ≤ 0.0000018 * 26.266 :=
        mul_le_mul xL a2 (nr_nonneg uu_pos) (by norm_num)
      norm_num at a3 sz ⊢; linarith
  have hlo : (frame h0 h).L (hh κ a β₁ 58 - bb) ≤ -0.0000008 := by
    rw [L_eq]
    have x1 := ell_bounds (f := hh κ a β₁ 58) (F := (run k s b1).hi) fun i hi => hi1 i (by omega)
    refine le_of_mul_le_mul_right ?_ P
    have : (∑ m ∈ range 16, ee m * hh κ a β₁ 58 m - ∑ m ∈ range 16, ee m * bb m) * (ONE ^ 2 * 10000000)
        = (∑ m ∈ range 16, ee m * hh κ a β₁ 58 m) * ONE ^ 2 * 10000000
          - (∑ m ∈ range 16, ee m * bb m) * ONE ^ 2 * 10000000 := by ring
    rw [this, eB]; linarith
  have hhi : 0.0000008 ≤ (frame h0 h).L (hh κ a β₂ 58 - bb) := by
    rw [L_eq]
    have x1 := ell_bounds' (f := hh κ a β₂ 58) (F := (run k s b2).lo) lo2
    refine le_of_mul_le_mul_right ?_ P
    have : (∑ m ∈ range 16, ee m * hh κ a β₂ 58 m - ∑ m ∈ range 16, ee m * bb m) * (ONE ^ 2 * 10000000)
        = (∑ m ∈ range 16, ee m * hh κ a β₂ 58 m) * ONE ^ 2 * 10000000
          - (∑ m ∈ range 16, ee m * bb m) * ONE ^ 2 * 10000000 := by ring
    rw [this, eB]; linarith
  obtain ⟨β, hβ, hin⟩ := critical (frame h0 h) a τ ht p1 p12 58 inside (ζ := 0.0000008) (μ := 1.005)
    (by norm_num) (by change (0.0000008 : ℝ) ≤ 0.000004; norm_num) (by norm_num)
    (by
      change (0.000805 : ℝ) * 0.0004 + 0.000000000000754 ≤ (lam - 0.0111 - 1.005) * 0.0000008
      unfold lam; norm_num [lamN]) hlo hhi
  exact ⟨β, hβ.1, hβ.2, hin⟩

end Dyson.Num

/-! ## 14. Small portions for the kernel -/

/-! ### Doing the calculation in small portions

`lit% e` runs the calculation `e` in compiled code and puts the resulting numbers into the file. Nothing has to be
believed here: Lean's kernel does the same calculation once more and compares. -/

namespace Dyson.Num

section calculation
open Lean Meta Elab Term

deriving instance DecidableEq, ToExpr for St

namespace Fast

def axpy (x : ℕ) : List ℕ → List ℕ → List ℕ
  | [], r => r
  | b :: l, [] => x * b :: axpy x l []
  | b :: l, c :: r => (x * b + c) :: axpy x l r

def conv (l r : List ℕ) : List ℕ := l.foldr (fun a s => axpy a r (0 :: s)) []

def shift (l : List ℕ) : List ℕ := l.foldr (fun a s => List.zipWith (· + ·) (a :: s) (s ++ [0])) []

def quad (e : ℕ) (D K f : List ℕ) : List ℕ :=
  let F := List.zipWith (fun a d => a * MM / d + e) f D
  shift (List.zipWith (fun c y => c * y / MO + e) (conv F F) (List.zipWith (· * ·) D K))

def dbl (s : St) : St :=
  let cl := quad 0 tD tKl s.lo
  let ch := quad 1 tD tKh s.hi
  let E := (2 * ((List.zipWith (· * ·) s.hi tC).sum / ONE + 1) * s.T + s.T * s.T) / ONE + 1
  let l0 := cl.headD 0
  let h0 := ch.headD 0 + E
  ⟨ONE :: ((cl.take 37).drop 1).map fun c => c * ONE / h0,
   ONE :: List.zipWith (fun c v => (c + (E * v / ONE + 1)) * ONE / l0 + 1) ((ch.take 37).drop 1) (tV.drop 1),
   ((List.zipWith (· * ·) (ch.drop 37) (tW.drop 37)).sum / ONE + 1 + E) * ONE / l0 + 1,
   s.ok * min 1 l0⟩

def iter : ℕ → St → St
  | 0, s => s
  | k + 1, s => iter k (dbl s)

end Fast

unsafe def evalStUnsafe (e : Expr) : MetaM St := evalExpr St (mkConst ``St) e
@[implemented_by evalStUnsafe] opaque evalSt (e : Expr) : MetaM St

elab "lit% " t:term : term => do
  let e ← elabTermEnsuringType t (mkConst ``St)
  synthesizeSyntheticMVarsNoPostponing
  return toExpr (← evalSt (← instantiateMVars e))

/-- the calculation of the kernel, `n` doublings -/
noncomputable def it (n : ℕ) (s : St) : St := iter 37 tD tKl tKh tW tV tC n s

theorem it_add (i j : ℕ) (s : St) : it (i + j) s = it j (it i s) := by
  induction i generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.succ_add]; exact ih _

theorem run_eq (k : ℕ) (s : ℕ → ℕ) (b : ℕ) {s1 s2 s3 s4 s5 s6 : St} (h1 : it 10 (start k s b) = s1) (h2 : it 10 s1 = s2)
    (h3 : it 10 s2 = s3) (h4 : it 10 s3 = s4) (h5 : it 9 s4 = s5) (h6 : it 9 s5 = s6) : run k s b = s6 := by
  change it 58 _ = _
  rw [show (58 : ℕ) = 10 + (10 + (10 + (10 + (9 + 9)))) from rfl, it_add, h1, it_add, h2, it_add, h3, it_add, h4, it_add,
    h5, h6]

/-- `calculate n := k s b` : the magnet with `k` states, the squares `s` of the spins and the temperature `b / 10 ^ 20`;
the numbers after 58 doublings are called `n_6`, and `n : run k s b = n_6` -/
macro "calculate " n:ident " := " k:num ppSpace s:term:max ppSpace b:num : command => do
  let nm (i : ℕ) := mkIdent (n.getId.appendAfter s!"_{i}")
  let eq (i : ℕ) := mkIdent (n.getId.appendAfter s!"_eq{i}")
  let cmds ← `(
    def $(nm 1) : St := lit% (Fast.iter 10 (start $k $s $b))
    theorem $(eq 1) : it 10 (start $k $s $b) = $(nm 1) := by decide +kernel
    def $(nm 2) : St := lit% (Fast.iter 10 $(nm 1))
    theorem $(eq 2) : it 10 $(nm 1) = $(nm 2) := by decide +kernel
    def $(nm 3) : St := lit% (Fast.iter 10 $(nm 2))
    theorem $(eq 3) : it 10 $(nm 2) = $(nm 3) := by decide +kernel
    def $(nm 4) : St := lit% (Fast.iter 10 $(nm 3))
    theorem $(eq 4) : it 10 $(nm 3) = $(nm 4) := by decide +kernel
    def $(nm 5) : St := lit% (Fast.iter 9 $(nm 4))
    theorem $(eq 5) : it 9 $(nm 4) = $(nm 5) := by decide +kernel
    def $(nm 6) : St := lit% (Fast.iter 9 $(nm 5))
    theorem $(eq 6) : it 9 $(nm 5) = $(nm 6) := by decide +kernel
    theorem $n : run $k $s $b = $(nm 6) :=
      run_eq $k $s $b $(eq 1) $(eq 2) $(eq 3) $(eq 4) $(eq 5) $(eq 6))
  return cmds

end calculation

end Dyson.Num

/-! ## 15. The theorem -/

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson

/-- At the inverse temperature `β` the total spin `S` of `2 ^ n` atoms, measured in its natural scale, has a
limit for `n → ∞`: all mean values of `(β κ ^ n S²) ^ l` converge, to the numbers `W l`. -/
def HasLimit (κ : ℝ) {k : ℕ} (a : Fin k → ℝ) (β : ℝ) (W : ℕ → ℝ) : Prop :=
  ∀ l, Tendsto (fun n => mean κ a β n fun x => (β * κ ^ n * spin a n x ^ 2) ^ l) atTop (𝓝 (W l))

/-- Consequence: the mean value of `S ^ 4` divided by the square of the mean value of `S ^ 2` converges to
`W 2 / W 1 ^ 2`. If two magnets have the same limit `W`, they also share this number. -/
theorem HasLimit.ratio {κ : ℝ} (h0 : 0 < κ) {k : ℕ} {a : Fin k → ℝ} {β : ℝ} (hβ : 0 < β) {W : ℕ → ℝ}
    (h : HasLimit κ a β W) (w : 0 < W 1) :
    Tendsto (fun n => mean κ a β n (fun x => spin a n x ^ 4) / mean κ a β n (fun x => spin a n x ^ 2) ^ 2) atTop
      (𝓝 (W 2 / W 1 ^ 2)) := by
  have pull : ∀ n l : ℕ, mean κ a β n (fun x => (β * κ ^ n * spin a n x ^ 2) ^ l)
      = (β * κ ^ n) ^ l * mean κ a β n (fun x => spin a n x ^ (2 * l)) := by
    intro n l; unfold mean
    rw [← mul_div_assoc, mul_sum]; congr 1; refine sum_congr rfl fun x _ => ?_
    change Real.exp (β * bond κ a n x) * (β * κ ^ n * spin a n x ^ 2) ^ l
      = (β * κ ^ n) ^ l * (Real.exp (β * bond κ a n x) * spin a n x ^ (2 * l))
    rw [mul_pow, pow_mul]; ring
  refine ((h 2).div ((h 1).pow 2) (by positivity)).congr fun n => ?_
  have c : 0 < β * κ ^ n := by positivity
  change mean κ a β n (fun x => (β * κ ^ n * spin a n x ^ 2) ^ 2)
    / mean κ a β n (fun x => (β * κ ^ n * spin a n x ^ 2) ^ 1) ^ 2 = _
  rw [pull n 2, pull n 1, pow_one, mul_pow (β * κ ^ n), mul_div_mul_left _ _ (by positivity)]

namespace Num

variable {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32)

/-- a sequence that follows the doubling and stays in the region has a limit in the region -/
theorem has_limit {b : ℕ → ℕ → ℝ} (hb : ∀ n, (frame h0 h).In (b n)) (sb : ∀ n, b (n + 1) = step κ (b n)) (l : ℕ) :
    ∃ w, Tendsto (fun n => b n l) atTop (𝓝 w) := by
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (r := 0.985)
    (C := (0.01 * (frame h0 h).Vs + 1) * (2 * (frame h0 h).ry)) (by norm_num) fun n => ?_)
  rw [Real.dist_eq]
  exact Frame.same_limit (F := frame h0 h) (a := 0.01) (q := 0.985) (μ := 1.3) (by norm_num)
    (by change (0.97808 : ℝ) + 0.6605 * 0.01 ≤ 0.985; norm_num) (by norm_num) (by norm_num)
    (by change (1.3 : ℝ) + 0.000805 / 0.01 ≤ lam - 0.0111; unfold lam; norm_num [lamN])
    hb (fun n => hb (n + 1)) sb (fun n => sb (n + 1)) l n

/-- two such sequences have the same limit -/
theorem limit_eq {b b' : ℕ → ℕ → ℝ} (hb : ∀ n, (frame h0 h).In (b n)) (sb : ∀ n, b (n + 1) = step κ (b n))
    (hb' : ∀ n, (frame h0 h).In (b' n)) (sb' : ∀ n, b' (n + 1) = step κ (b' n)) {l : ℕ} {w : ℝ}
    (hw : Tendsto (fun n => b n l) atTop (𝓝 w)) : Tendsto (fun n => b' n l) atTop (𝓝 w) := by
  have d := Frame.same_limit (F := frame h0 h) (a := 0.01) (q := 0.985) (μ := 1.3) (by norm_num)
    (by change (0.97808 : ℝ) + 0.6605 * 0.01 ≤ 0.985; norm_num) (by norm_num) (by norm_num)
    (by change (1.3 : ℝ) + 0.000805 / 0.01 ≤ lam - 0.0111; unfold lam; norm_num [lamN]) hb' hb sb' sb l
  have g : Tendsto (fun n : ℕ => (0.01 * (frame h0 h).Vs + 1) * (2 * (frame h0 h).ry) * (0.985 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul
      ((0.01 * (frame h0 h).Vs + 1) * (2 * (frame h0 h).ry))
  have t : Tendsto (fun n => b' n l - b n l) atTop (𝓝 0) := squeeze_zero_norm d g
  simpa using t.add hw

/-- a magnet that reaches the region and stays there has the common limit -/
theorem magnet {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) (τ : Fin k ≃ Fin k) (ht : ∀ i, a (τ i) = -a i) {β : ℝ}
    (hβ : 0 < β) (hin : ∀ n, (frame h0 h).In (hh κ a β (58 + n))) {b : ℕ → ℕ → ℝ}
    (hb : ∀ n, (frame h0 h).In (b n)) (sb : ∀ n, b (n + 1) = step κ (b n)) {w : ℕ → ℝ}
    (hw : ∀ l, Tendsto (fun n => b n l) atTop (𝓝 (w l))) : HasLimit κ a β fun l => 2 ^ l * l ! * w l := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  intro l
  have t := limit_eq h0 h hb sb hin
    (fun n => hh_succ h0 hσ (hs h0 h) a τ ht hβ.le (58 + n)) (hw l)
  have t2 : Tendsto (fun n => hh κ a β (n + 58) l) atTop (𝓝 (w l)) := by
    refine t.congr fun n => ?_; rw [add_comm]
  have t3 := ((tendsto_add_atTop_iff_nat (f := fun n => hh κ a β n l) 58).1 t2).const_mul ((2 : ℝ) ^ l * l !)
  exact t3.congr fun n => (mean_eq κ a β n l).symm

/-! ### Six magnets -/

set_option Elab.async false

calculate ising_warm := 2 (fun _ => 1) 117903017044625401791
calculate ising_cold := 2 (fun _ => 1) 117903017044628544848

theorem good_ising : Good (run 2 (fun _ => 1) 117903017044625401791) (run 2 (fun _ => 1) 117903017044628544848) := by
  rw [ising_warm, ising_cold]; decide +kernel

calculate one_warm := 3 (fun i => [1, 0, 1].getD i 0) 149922609179235771701
calculate one_cold := 3 (fun i => [1, 0, 1].getD i 0) 149922609179238920339

theorem good_one : Good (run 3 (fun i => [1, 0, 1].getD i 0) 149922609179235771701) (run 3 (fun i => [1, 0, 1].getD i 0) 149922609179238920339) := by
  rw [one_warm, one_cold]; decide +kernel

calculate threehalf_warm := 4 (fun i => [9, 1, 1, 9].getD i 0) 19017208906354093940
calculate threehalf_cold := 4 (fun i => [9, 1, 1, 9].getD i 0) 19017208906354458590

theorem good_threehalf : Good (run 4 (fun i => [9, 1, 1, 9].getD i 0) 19017208906354093940) (run 4 (fun i => [9, 1, 1, 9].getD i 0) 19017208906354458590) := by
  rw [threehalf_warm, threehalf_cold]; decide +kernel

calculate two_warm := 5 (fun i => [4, 1, 0, 1, 4].getD i 0) 46509700828066022613
calculate two_cold := 5 (fun i => [4, 1, 0, 1, 4].getD i 0) 46509700828066876096

theorem good_two : Good (run 5 (fun i => [4, 1, 0, 1, 4].getD i 0) 46509700828066022613) (run 5 (fun i => [4, 1, 0, 1, 4].getD i 0) 46509700828066876096) := by
  rw [two_warm, two_cold]; decide +kernel

calculate dilute_warm := 4 (fun i => [1, 0, 0, 1].getD i 0) 175437795668520835162
calculate dilute_cold := 4 (fun i => [1, 0, 0, 1].getD i 0) 175437795668523882600

theorem good_dilute : Good (run 4 (fun i => [1, 0, 0, 1].getD i 0) 175437795668520835162) (run 4 (fun i => [1, 0, 0, 1].getD i 0) 175437795668523882600) := by
  rw [dilute_warm, dilute_cold]; decide +kernel

calculate mixed_warm := 4 (fun i => [4, 1, 1, 4].getD i 0) 41128352437512419162
calculate mixed_cold := 4 (fun i => [4, 1, 1, 4].getD i 0) 41128352437513297376

theorem good_mixed : Good (run 4 (fun i => [4, 1, 1, 4].getD i 0) 41128352437512419162) (run 4 (fun i => [4, 1, 1, 4].getD i 0) 41128352437513297376) := by
  rw [mixed_warm, mixed_cold]; decide +kernel

/-- reversing the order of the spins -/
def rev (k : ℕ) : Fin k ≃ Fin k := Fin.revPerm

section
variable {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) (s : ℕ → ℕ) (hs' : ∀ i : Fin k, a i ^ 2 = s i)
  (ht : ∀ i, a (rev k i) = -a i) {b1 b2 : ℕ} (hb1 : 0 < b1) (hb : b1 ≤ b2)
  (hb2 : ∀ i < k, b2 * s i * 43 ≤ 11000000000000000000000) (good : Good (run k s b1) (run k s b2))
include hk hs' ht hb1 hb hb2 good

theorem exists_critical : ∃ β : ℝ, (b1 : ℝ) / 100000000000000000000 ≤ β ∧ β ≤ (b2 : ℝ) / 100000000000000000000
    ∧ ∀ n, (frame h0 h).In (hh κ a β (58 + n)) :=
  certificate h0 h hk a s hs' (rev k) ht hb1 hb hb2 good

/-- the magnet with these spins: a critical temperature, unique, with the common limit -/
theorem one_magnet {b : ℕ → ℕ → ℝ} (hb' : ∀ n, (frame h0 h).In (b n)) (sb : ∀ n, b (n + 1) = step κ (b n))
    {w : ℕ → ℝ} (hw : ∀ l, Tendsto (fun n => b n l) atTop (𝓝 (w l))) (w1 : 0 < w 1) :
    ∃ β : ℝ, (b1 : ℝ) / 100000000000000000000 ≤ β ∧ β ≤ (b2 : ℝ) / 100000000000000000000
      ∧ HasLimit κ a β (fun l => 2 ^ l * l ! * w l)
      ∧ ∀ β' > 0, HasLimit κ a β' (fun l => 2 ^ l * l ! * w l) → β' = β := by
  obtain ⟨β, h1, h2, h3⟩ := exists_critical h0 h hk a s hs' ht hb1 hb hb2 good
  have p : 0 < β := lt_of_lt_of_le (by have : (0 : ℝ) < b1 := by exact_mod_cast hb1
                                       positivity) h1
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have lim := magnet h0 h hk a (rev k) ht p h3 hb' sb hw
  refine ⟨β, h1, h2, lim, fun β' hβ' lim' => ?_⟩
  exact unique_temperature h0.le a (rev k) ht (w := 2 ^ 1 * 1 ! * w 1) (by simpa using w1) hβ' p (lim' 1) (lim 1)

end

end Num

open Num in
/-- **Universality.** Dyson's hierarchical magnet in dimension three: a block of `2 ^ k` atoms with the total
spin `s` lowers the energy by `κ ^ k / 2 * s ^ 2`, with `κ = 2 ^ (-5 / 3)`. Six different magnets — their atoms
can have the spins listed below — have exactly one inverse temperature `β` each at which the total spin has the
limit `W`. The limit `W` is the same for all of them, and it is no Gaussian law (this would be `W 2 = 3 * W 1 ^ 2`). -/
theorem universality (κ : ℝ) (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) :
    ∃ W : ℕ → ℝ, (0.716 < W 1 ∧ W 1 < 0.719 ∧ 2.49 * W 1 ^ 2 < W 2 ∧ W 2 < 2.51 * W 1 ^ 2)
      ∧ (∃ β, 1.17903017044625 < β ∧ β < 1.17903017044629 ∧ HasLimit κ ![1, -1] β W
          ∧ ∀ β' > 0, HasLimit κ ![1, -1] β' W → β' = β)
      ∧ (∃ β, 1.49922609179235 < β ∧ β < 1.49922609179239 ∧ HasLimit κ ![1, 0, -1] β W
          ∧ ∀ β' > 0, HasLimit κ ![1, 0, -1] β' W → β' = β)
      ∧ (∃ β, 0.190172089063540 < β ∧ β < 0.190172089063545 ∧ HasLimit κ ![3, 1, -1, -3] β W
          ∧ ∀ β' > 0, HasLimit κ ![3, 1, -1, -3] β' W → β' = β)
      ∧ (∃ β, 0.465097008280660 < β ∧ β < 0.465097008280669 ∧ HasLimit κ ![2, 1, 0, -1, -2] β W
          ∧ ∀ β' > 0, HasLimit κ ![2, 1, 0, -1, -2] β' W → β' = β)
      ∧ (∃ β, 1.75437795668520 < β ∧ β < 1.75437795668524 ∧ HasLimit κ ![1, 0, 0, -1] β W
          ∧ ∀ β' > 0, HasLimit κ ![1, 0, 0, -1] β' W → β' = β)
      ∧ (∃ β, 0.411283524375124 < β ∧ β < 0.411283524375133 ∧ HasLimit κ ![2, 1, -1, -2] β W
          ∧ ∀ β' > 0, HasLimit κ ![2, 1, -1, -2] β' W → β' = β) := by
  -- the magnet with the spins 1 and -1 provides the limit
  have s0 : ∀ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i ^ 2 = ((1 : ℕ) : ℝ) := by intro i; fin_cases i <;> norm_num
  have t0 : ∀ i, (![1, -1] : Fin 2 → ℝ) (rev 2 i) = -(![1, -1] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> simp [rev]
  obtain ⟨β, h1, -, h3⟩ := exists_critical h0 h (by norm_num) ![1, -1] (fun _ => 1) s0 t0 (by norm_num) (by norm_num)
    (by intro i _; norm_num) good_ising
  have p : 0 < β := lt_of_lt_of_le (by norm_num) h1
  set b : ℕ → ℕ → ℝ := fun n => hh κ ![1, -1] β (58 + n) with hb
  have sb : ∀ n, b (n + 1) = step κ (b n) := fun n => hh_succ h0 hσ (hs h0 h) _ (rev 2) t0 p.le (58 + n)
  choose w hw using has_limit h0 h h3 sb
  -- its first two mean values
  have near : ∀ l, |w l - bb l| ≤ 0.00045663 / σ ^ l := by
    intro l
    refine le_of_tendsto ((hw l).sub_const _).abs (Eventually.of_forall fun n => ?_)
    have g := (h3 n).sub_good
    have c1 := coord (pw_pos hσ) g l
    have c2 := (frame h0 h).size_le g
    have c3 : |(frame h0 h).L (b n - bb)| ≤ 0.000004 := (h3 n).2.2.1
    have c4 : nr uu ((frame h0 h).P (b n - bb)) ≤ 0.0004 := (h3 n).2.2.2
    change nr (pw σ) (b n - bb) ≤ |(frame h0 h).L (b n - bb)| * 14.157 + nr uu ((frame h0 h).P (b n - bb)) at c2
    change pw σ l * |b n l - bb l| ≤ nr (pw σ) (b n - bb) at c1
    have s : 0 < σ ^ l := pow_pos (zero_lt_one.trans_le hσ) l
    rw [le_div_iff₀ s]
    unfold pw at c1
    calc |b n l - bb l| * σ ^ l = σ ^ l * |b n l - bb l| := by ring
      _ ≤ _ := c1
      _ ≤ _ := c2
      _ ≤ 0.00045663 := by nlinarith
  have B1 : 0.35871 < bb 1 ∧ bb 1 < 0.35872 := by
    have k1 : 35871 * ONE < cf bbN 1 * 100000 := by decide +kernel
    have k2 : cf bbN 1 * 100000 < 35872 * ONE := by decide +kernel
    have k1' : (35871 : ℝ) * ONE < cf bbN 1 * 100000 := by exact_mod_cast k1
    have k2' : (cf bbN 1 : ℝ) * 100000 < 35872 * ONE := by exact_mod_cast k2
    unfold bb; rw [lt_div_iff₀ O, div_lt_iff₀ O]; constructor <;> linarith
  have B2 : 0.16061 < bb 2 ∧ bb 2 < 0.16062 := by
    have k1 : 16061 * ONE < cf bbN 2 * 100000 := by decide +kernel
    have k2 : cf bbN 2 * 100000 < 16062 * ONE := by decide +kernel
    have k1' : (16061 : ℝ) * ONE < cf bbN 2 * 100000 := by exact_mod_cast k1
    have k2' : (cf bbN 2 : ℝ) * 100000 < 16062 * ONE := by exact_mod_cast k2
    unfold bb; rw [lt_div_iff₀ O, div_lt_iff₀ O]; constructor <;> linarith
  have n1 := abs_le.1 (near 1)
  have n2 := abs_le.1 (near 2)
  have w1 : 0.3584 < w 1 ∧ w 1 < 0.359 := by
    unfold σ at n1; norm_num at n1 B1 ⊢; constructor <;> linarith [n1.1, n1.2, B1.1, B1.2]
  have w2 : 0.16045 < w 2 ∧ w 2 < 0.16078 := by
    unfold σ at n2; norm_num at n2 B2 ⊢; constructor <;> linarith [n2.1, n2.2, B2.1, B2.2]
  have w1p : 0 < w 1 := by linarith [w1.1]
  refine ⟨fun l => 2 ^ l * l ! * w l, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Nat.factorial] at w1 w2 ⊢
    refine ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩
  · obtain ⟨β, h1, h2, h3⟩ := one_magnet h0 h (by norm_num) ![1, -1] (fun _ => 1) s0 t0 (by norm_num) (by norm_num)
      (by intro i _; norm_num) good_ising h3 sb hw w1p
    exact ⟨β, lt_of_lt_of_le (by norm_num) h1, lt_of_le_of_lt h2 (by norm_num), h3⟩
  · obtain ⟨β, h1, h2, h3⟩ := one_magnet h0 h (by norm_num) ![1, 0, -1] (fun i => [1, 0, 1].getD i 0)
      (by intro i; fin_cases i <;> simp) (by intro i; fin_cases i <;> simp [rev]) (by norm_num) (by norm_num)
      (by decide +kernel) good_one h3 sb hw w1p
    exact ⟨β, lt_of_lt_of_le (by norm_num) h1, lt_of_le_of_lt h2 (by norm_num), h3⟩
  · obtain ⟨β, h1, h2, h3⟩ := one_magnet h0 h (by norm_num) ![3, 1, -1, -3] (fun i => [9, 1, 1, 9].getD i 0)
      (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> simp [rev]) (by norm_num) (by norm_num)
      (by decide +kernel) good_threehalf h3 sb hw w1p
    exact ⟨β, lt_of_lt_of_le (by norm_num) h1, lt_of_le_of_lt h2 (by norm_num), h3⟩
  · obtain ⟨β, h1, h2, h3⟩ := one_magnet h0 h (by norm_num) ![2, 1, 0, -1, -2] (fun i => [4, 1, 0, 1, 4].getD i 0)
      (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> simp [rev]) (by norm_num) (by norm_num)
      (by decide +kernel) good_two h3 sb hw w1p
    exact ⟨β, lt_of_lt_of_le (by norm_num) h1, lt_of_le_of_lt h2 (by norm_num), h3⟩
  · obtain ⟨β, h1, h2, h3⟩ := one_magnet h0 h (by norm_num) ![1, 0, 0, -1] (fun i => [1, 0, 0, 1].getD i 0)
      (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> simp [rev]) (by norm_num) (by norm_num)
      (by decide +kernel) good_dilute h3 sb hw w1p
    exact ⟨β, lt_of_lt_of_le (by norm_num) h1, lt_of_le_of_lt h2 (by norm_num), h3⟩
  · obtain ⟨β, h1, h2, h3⟩ := one_magnet h0 h (by norm_num) ![2, 1, -1, -2] (fun i => [4, 1, 1, 4].getD i 0)
      (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> simp [rev]) (by norm_num) (by norm_num)
      (by decide +kernel) good_mixed h3 sb hw w1p
    exact ⟨β, lt_of_lt_of_le (by norm_num) h1, lt_of_le_of_lt h2 (by norm_num), h3⟩

end Dyson

#print axioms Dyson.universality
#print axioms Dyson.HasLimit.ratio
