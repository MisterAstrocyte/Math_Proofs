/-
The wall of a magnet with strong vertical bonds is a height model, up to an explicit error.
Belongs to the paper of Viet Dang, 28 December 2026. Made with Claude, an AI model by Anthropic.

A column has N free spins, `false` = down, `true` = up; index 0 is the lowest one. Below the column all spins are down,
above it all are up. A column without a bubble changes its sign once.
-/
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Finset

namespace Rough

/-- value +1 or -1 of a spin -/
noncomputable def sg (b : Bool) : ℝ := if b then 1 else -1

/-- number of up spins -/
def ones {n : ℕ} (c : Fin n → Bool) : ℕ := ∑ i, if c i then 1 else 0

/-- number of bubbles: places where a down spin follows an up spin; `b` is the spin below the column -/
def bub : Bool → (n : ℕ) → (Fin n → Bool) → ℕ
  | _, 0, _ => 0
  | b, n + 1, c => (if b = true ∧ c 0 = false then 1 else 0) + bub (c 0) n (fun i => c i.succ)

/-- sum of the products of vertical neighbours; `b` is the spin below the column, the spin above it is up -/
noncomputable def vert : Bool → (n : ℕ) → (Fin n → Bool) → ℝ
  | b, 0, _ => sg b
  | b, n + 1, c => sg b * sg (c 0) + vert (c 0) n (fun i => c i.succ)

/-- each bubble lowers the vertical sum by 4 -/
theorem vert_eq (n : ℕ) : ∀ (b : Bool) (c : Fin n → Bool),
    vert b n c = n + sg b - 4 * bub b n c := by
  induction n with
  | zero => intro b c; simp [vert, bub]
  | succ n ih =>
    intro b c
    simp only [vert, bub, ih]
    cases b <;> cases h : c 0 <;> simp [sg] <;> ring

/-! ### (i) the bubble sum -/

theorem bubble_sum (a p M : ℕ) (q : ℝ) (hq : 0 ≤ q) :
    ∑ m ∈ range M, (a.choose m : ℝ) * (p.choose m : ℝ) * q ^ m ≤ Real.exp (a * p * q) := by
  have hx : 0 ≤ (a : ℝ) * p * q := by positivity
  refine le_trans (sum_le_sum ?_) (Real.sum_le_exp_of_nonneg hx M)
  intro m _
  have h1 : (a.choose m : ℝ) ≤ (a : ℝ) ^ m / (m.factorial : ℝ) := Nat.choose_le_pow_div m a
  have hf1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast m.factorial_pos
  have hf : (0 : ℝ) < m.factorial := by linarith
  have h2 : (p.choose m : ℝ) ≤ (p : ℝ) ^ m :=
    le_trans (Nat.choose_le_pow_div m p) (div_le_self (by positivity) hf1)
  calc (a.choose m : ℝ) * (p.choose m : ℝ) * q ^ m
      ≤ ((a : ℝ) ^ m / (m.factorial : ℝ)) * (p : ℝ) ^ m * q ^ m := by gcongr
    _ = ((a : ℝ) * p * q) ^ m / (m.factorial : ℝ) := by rw [mul_pow, mul_pow]; ring

/-- all columns with `p` up spins, with the weight `q` for each bubble -/
noncomputable def gen (q : ℝ) (b : Bool) (n p : ℕ) : ℝ :=
  ∑ c : Fin n → Bool, if ones c = p then q ^ bub b n c else 0

theorem ones_cons {n : ℕ} (x : Bool) (c : Fin n → Bool) :
    ones (Fin.cons x c : Fin (n + 1) → Bool) = (if x then 1 else 0) + ones c := by
  unfold ones; rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]

theorem bub_cons {n : ℕ} (b x : Bool) (c : Fin n → Bool) :
    bub b (n + 1) (Fin.cons x c : Fin (n + 1) → Bool) = (if b = true ∧ x = false then 1 else 0) + bub x n c := by
  simp [bub]

theorem gen_succ (q : ℝ) (b : Bool) (n p : ℕ) :
    gen q b (n + 1) p = (if b then q else 1) * gen q false n p
      + (if p = 0 then 0 else gen q true n (p - 1)) := by
  unfold gen
  have e : ∀ (x : Bool) (c : Fin n → Bool),
      (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) (x, c) = (Fin.cons x c : Fin (n + 1) → Bool) := fun _ _ => rfl
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
  simp only [e]
  rw [Fintype.sum_bool, add_comm]
  congr 1
  · rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    simp only [ones_cons, bub_cons]
    cases b <;> by_cases h : ones c = p <;> simp [h, pow_add]
  · by_cases hp : p = 0
    · subst hp
      simp only [ones_cons, if_true]
      refine sum_eq_zero fun c _ => ?_
      rw [if_neg]; simp
    · rw [if_neg hp]
      refine sum_congr rfl fun c _ => ?_
      simp only [ones_cons, bub_cons]
      have : (1 + ones c = p) ↔ (ones c = p - 1) := by omega
      by_cases h : ones c = p - 1
      · have h'' : (if True then 1 else 0) + ones c = p := by simpa using this.2 h
        rw [if_pos h'', if_pos h]; simp
      · have h' : ¬ (1 + ones c = p) := fun e => h (this.1 e)
        simp [h, h']

theorem ones_le {n : ℕ} (c : Fin n → Bool) : ones c ≤ n := by
  unfold ones
  calc ∑ i, (if c i then 1 else 0) ≤ ∑ _i : Fin n, 1 := sum_le_sum fun i _ => by split <;> simp
    _ = n := by simp

theorem gen_big (q : ℝ) (b : Bool) (n p : ℕ) (h : n < p) : gen q b n p = 0 := by
  unfold gen
  refine sum_eq_zero fun c _ => if_neg ?_
  have := ones_le c; omega

/-- sum over the number of bubbles for `a` down and `p` up spins, down spin below the column -/
noncomputable def A (q : ℝ) (a p : ℕ) : ℝ :=
  ∑ m ∈ range (a + 1), (a.choose m : ℝ) * (p.choose m : ℝ) * q ^ m

/-- the same for `a + 1` down and `p` up spins, up spin below the column -/
noncomputable def B (q : ℝ) (a p : ℕ) : ℝ :=
  ∑ m ∈ range (a + 1), (a.choose m : ℝ) * ((p + 1).choose (m + 1) : ℝ) * q ^ (m + 1)

theorem A_zero_left (q : ℝ) (p : ℕ) : A q 0 p = 1 := by simp [A]

theorem A_zero_right (q : ℝ) (a : ℕ) : A q a 0 = 1 := by
  unfold A; rw [sum_range_succ']; simp

theorem A_succ (q : ℝ) (a p : ℕ) : A q (a + 1) (p + 1) = A q a (p + 1) + B q a p := by
  have e : A q a (p + 1) = ∑ m ∈ range (a + 1 + 1), (a.choose m : ℝ) * ((p + 1).choose m : ℝ) * q ^ m := by
    rw [sum_range_succ]; simp [A]
  rw [e, A, B, sum_range_succ', sum_range_succ' _ (a + 1)]
  have : ∀ m, ((a + 1).choose (m + 1) : ℝ) = a.choose m + a.choose (m + 1) := fun m => by
    rw [Nat.choose_succ_succ]; push_cast; ring
  simp only [this, add_mul, sum_add_distrib]
  simp; ring

theorem B_succ (q : ℝ) (a p : ℕ) : B q a (p + 1) = q * A q a (p + 1) + B q a p := by
  unfold A B
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [Nat.choose_succ_succ (p + 1) m]; push_cast; ring

theorem B_zero (q : ℝ) (a : ℕ) : B q a 0 = q := by
  unfold B; rw [sum_range_succ', sum_eq_zero fun m _ => by
    rw [Nat.choose_eq_zero_of_lt (by omega : 0 + 1 < m + 1 + 1)]; simp]
  simp

theorem gen_eq (q : ℝ) (n : ℕ) : ∀ a p, n = a + p →
    gen q false n p = A q a p ∧ gen q true n p = (if a = 0 then 1 else B q (a - 1) p) := by
  induction n with
  | zero =>
    intro a p h
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ p = 0 := by omega
    simp [gen, ones, bub, A]
  | succ n ih =>
    intro a p h
    rw [gen_succ, gen_succ]
    rcases a with _ | a <;> rcases p with _ | p
    · omega
    · have h1 := (ih 0 p (by omega)).2
      have h2 := gen_big q false n (p + 1) (by omega)
      simp [h1, h2, A_zero_left]
    · have h1 := (ih a 0 (by omega)).1
      simp [h1, A_zero_right, B_zero]
    · have h1 := (ih a (p + 1) (by omega)).1
      have h2 := (ih (a + 1) p (by omega)).2
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] at h2
      simp [h1, h2, A_succ, B_succ]

/-- the columns with `p` up and `a` down spins, together, weigh at most `exp (a p q)` times the one without a bubble -/
theorem gen_le (q : ℝ) (hq : 0 ≤ q) (a p : ℕ) : gen q false (a + p) p ≤ Real.exp (a * p * q) := by
  rw [(gen_eq q (a + p) a p rfl).1]; exact bubble_sum a p (a + 1) q hq

/-! ### (ii) sorting -/

/-- 0 or 1 as a real number -/
noncomputable def ind (b : Bool) : ℝ := if b then 1 else 0

theorem sg_mul (b c : Bool) : sg b * sg c = 1 - 2 * |ind b - ind c| := by
  cases b <;> cases c <;> norm_num [sg, ind]

theorem sum_ind {n : ℕ} (c : Fin n → Bool) : ∑ i, ind (c i) = ones c := by
  simp [ones, ind]

/-- two columns: the number of places where they differ is at least the difference of their numbers of up spins -/
theorem line_le {n : ℕ} (c d : Fin n → Bool) :
    ∑ i, sg (c i) * sg (d i) ≤ n - 2 * |(ones c : ℝ) - ones d| := by
  have h : |(ones c : ℝ) - ones d| ≤ ∑ i, |ind (c i) - ind (d i)| := by
    rw [← sum_ind, ← sum_ind, ← sum_sub_distrib]; exact abs_sum_le_sum_abs _ _
  simp only [sg_mul, sum_sub_distrib, ← mul_sum]
  simp; linarith

theorem comparable {n : ℕ} (c d : Fin n → Bool) (hc : Monotone c) (hd : Monotone d) :
    (∀ i, ind (c i) ≤ ind (d i)) ∨ (∀ i, ind (d i) ≤ ind (c i)) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hcon
  rcases le_total i j with h | h
  · have h1 := hc h
    revert hi hj h1
    cases c i <;> cases c j <;> cases d i <;> cases d j <;> simp [ind]
  · have h1 := hd h
    revert hi hj h1
    cases c i <;> cases c j <;> cases d i <;> cases d j <;> simp [ind]

/-- equality for sorted columns -/
theorem line_eq {n : ℕ} (c d : Fin n → Bool) (hc : Monotone c) (hd : Monotone d) :
    ∑ i, sg (c i) * sg (d i) = n - 2 * |(ones c : ℝ) - ones d| := by
  have h : ∑ i, |ind (c i) - ind (d i)| = |(ones c : ℝ) - ones d| := by
    rw [← sum_ind, ← sum_ind, ← sum_sub_distrib]
    rcases comparable c d hc hd with h | h
    · rw [abs_of_nonpos (sum_nonpos fun i _ => by linarith [h i]), ← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by rw [abs_of_nonpos (by linarith [h i])]
    · rw [abs_of_nonneg (sum_nonneg fun i _ => by linarith [h i])]
      exact sum_congr rfl fun i _ => by rw [abs_of_nonneg (by linarith [h i])]
  simp only [sg_mul, sum_sub_distrib, ← mul_sum, h]
  simp

/-- the sorted column with the same number of up spins -/
def srt {n : ℕ} (c : Fin n → Bool) : Fin n → Bool := fun i => decide (n - ones c ≤ (i : ℕ))

theorem srt_mono {n : ℕ} (c : Fin n → Bool) : Monotone (srt c) := by
  intro i j hij
  have h : (i : ℕ) ≤ j := hij
  by_cases h1 : n - ones c ≤ (i : ℕ)
  · have h2 : n - ones c ≤ (j : ℕ) := le_trans h1 h
    simp [srt, h1, h2]
  · simp [srt, h1]

theorem ones_srt {n : ℕ} (c : Fin n → Bool) : ones (srt c) = ones c := by
  have hp := ones_le c
  have e : ones (srt c) = ∑ i ∈ range n, if n - ones c ≤ i then 1 else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if n - ones c ≤ i then 1 else 0) n]
    simp [ones, srt]
  rw [e, ← card_filter]
  have : (range n).filter (fun i => n - ones c ≤ i) = Ico (n - ones c) n := by
    ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, Nat.card_Ico]; omega

theorem bub_mono (n : ℕ) : ∀ (b : Bool) (c : Fin n → Bool), Monotone c → (b = true → ∀ i, c i = true) →
    bub b n c = 0 := by
  induction n with
  | zero => intro b c _ _; rfl
  | succ n ih =>
    intro b c hc hb
    have h1 : ¬ (b = true ∧ c 0 = false) := by
      rintro ⟨h, h'⟩; have := hb h 0; simp [this] at h'
    simp only [bub, if_neg h1, zero_add]
    refine ih _ _ (fun i j hij => hc (Fin.succ_le_succ_iff.2 hij)) fun h i => ?_
    have := hc (Fin.zero_le i.succ)
    rw [h] at this
    cases h2 : c i.succ with
    | true => rfl
    | false => rw [h2] at this; exact absurd this (by decide)

theorem bub_srt {n : ℕ} (c : Fin n → Bool) : bub false n (srt c) = 0 :=
  bub_mono n false _ (srt_mono c) (by simp)

/-! ### (iii) the mixture bound -/

theorem mixture {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (G : Finset Ω) (δ : ℝ)
    (h0 : 0 < ∑ o ∈ G, w o) (h : ∑ o, w o ≤ Real.exp δ * ∑ o ∈ G, w o) (E : Finset Ω) :
    Real.exp (-δ) ≤ (∑ o ∈ G, w o) / ∑ o, w o ∧
    |(∑ o ∈ E, w o) / (∑ o, w o) - (∑ o ∈ E ∩ G, w o) / ∑ o ∈ G, w o| ≤ 1 - Real.exp (-δ) := by
  have hle : ∑ o ∈ G, w o ≤ ∑ o, w o := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun o _ _ => hw o
  have hs : ∑ o ∈ E, w o = ∑ o ∈ E ∩ G, w o + ∑ o ∈ E \ G, w o := (sum_inter_add_sum_sdiff E G w).symm
  have ht : ∑ o, w o = ∑ o ∈ G, w o + ∑ o ∈ univ \ G, w o := by
    rw [← sum_inter_add_sum_sdiff univ G w, univ_inter]
  have hu : ∑ o ∈ E \ G, w o ≤ ∑ o ∈ univ \ G, w o :=
    sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff (subset_univ _) le_rfl) fun o _ _ => hw o
  have hv : ∑ o ∈ E ∩ G, w o ≤ ∑ o ∈ G, w o :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right fun o _ _ => hw o
  have ha : 0 ≤ ∑ o ∈ E ∩ G, w o := sum_nonneg fun o _ => hw o
  have hb : 0 ≤ ∑ o ∈ E \ G, w o := sum_nonneg fun o _ => hw o
  set Z := ∑ o, w o
  set g := ∑ o ∈ G, w o
  set x := ∑ o ∈ E ∩ G, w o
  set y := ∑ o ∈ E \ G, w o
  have hZ : 0 < Z := lt_of_lt_of_le h0 hle
  have key : Real.exp (-δ) ≤ g / Z := by
    rw [le_div_iff₀ hZ, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos δ)]; exact h
  refine ⟨key, ?_⟩
  rw [hs]
  have hyZ : y ≤ Z - g := by linarith
  have e : (x + y) / Z - x / g = y / Z - (x / g) * (1 - g / Z) := by field_simp; ring
  have hxg : x / g ≤ 1 := (div_le_one h0).2 hv
  have hxg0 : 0 ≤ x / g := div_nonneg ha h0.le
  have hr : 0 ≤ 1 - g / Z := by rw [sub_nonneg, div_le_one hZ]; exact hle
  have hy1 : y / Z ≤ 1 - g / Z := by
    rw [le_sub_iff_add_le, ← add_div, div_le_one hZ]; linarith
  have hy0 : 0 ≤ y / Z := div_nonneg hb hZ.le
  rw [e, abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hxg hr]
  · nlinarith [mul_nonneg hxg0 hr]

/-! ### The whole magnet -/

section wall
variable {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}

/-- energy sum inside the layers: bonds `K x y` between the columns, and bonds `f x` to fixed columns outside with the spins `r` -/
noncomputable def inner (K : V → V → ℝ) (f : V → ℝ) (r : Fin N → Bool) (s : V → Fin N → Bool) : ℝ :=
  ∑ x, ∑ y, K x y * ∑ i, sg (s x i) * sg (s y i) + ∑ x, f x * ∑ i, sg (s x i) * sg (r i)

/-- the weight of a state, with the vertical bonds `Kz` -/
noncomputable def weight (K : V → V → ℝ) (f : V → ℝ) (r : Fin N → Bool) (Kz : ℝ) (s : V → Fin N → Bool) : ℝ :=
  Real.exp (inner K f r s + Kz * ∑ x, vert false N (s x))

/-- the states without a bubble -/
def clean : Finset (V → Fin N → Bool) := univ.filter fun s => ∀ x, bub false N (s x) = 0

omit [DecidableEq V] in
theorem inner_le (K : V → V → ℝ) (hK : ∀ x y, 0 ≤ K x y) (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) (r : Fin N → Bool)
    (hr : Monotone r) (s : V → Fin N → Bool) : inner K f r s ≤ inner K f r (fun x => srt (s x)) := by
  unfold inner
  refine add_le_add (sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hK x y))
    (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hf x))
  · rw [line_eq _ _ (srt_mono _) (srt_mono _), ones_srt, ones_srt]; exact line_le _ _
  · rw [line_eq _ _ (srt_mono _) hr, ones_srt]; exact line_le _ _

omit [DecidableEq V] in
theorem weight_eq (K : V → V → ℝ) (f : V → ℝ) (r : Fin N → Bool) (Kz : ℝ) (s : V → Fin N → Bool) :
    weight K f r Kz s = Real.exp (Kz * (Fintype.card V * (N - 1))) *
      (Real.exp (inner K f r s) * ∏ x, Real.exp (-4 * Kz) ^ bub false N (s x)) := by
  unfold weight
  have : ∏ x, Real.exp (-4 * Kz) ^ bub false N (s x) = Real.exp (∑ x, (bub false N (s x) : ℝ) * (-4 * Kz)) := by
    rw [Real.exp_sum]; exact prod_congr rfl fun x _ => (Real.exp_nat_mul _ _).symm
  rw [this, ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [vert_eq, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
  simp [sg]; ring

/-- the sum over all states is at most `exp (|V| H² q)` times the sum over the states without a bubble (`N = 2 H` spins) -/
theorem sum_le (K : V → V → ℝ) (hK : ∀ x y, 0 ≤ K x y) (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) (r : Fin N → Bool)
    (hr : Monotone r) (q : ℝ) (hq : 0 ≤ q) :
    ∑ s : V → Fin N → Bool, Real.exp (inner K f r s) * ∏ x, q ^ bub false N (s x) ≤
      Real.exp (Fintype.card V * (N / 2) ^ 2 * q) *
        ∑ s ∈ (clean : Finset (V → Fin N → Bool)), Real.exp (inner K f r s) * ∏ x, q ^ bub false N (s x) := by
  have hmem : ∀ s ∈ (univ : Finset (V → Fin N → Bool)), (fun x => srt (s x)) ∈ (clean : Finset (V → Fin N → Bool)) :=
    fun s _ => by simp [clean, bub_srt]
  rw [← sum_fiberwise_of_maps_to hmem, mul_sum]
  refine sum_le_sum fun t ht => ?_
  have ht' : ∏ x, q ^ bub false N (t x) = 1 := by
    simp only [clean, mem_filter, mem_univ, true_and] at ht
    simp [ht]
  rw [ht', mul_one]
  calc ∑ s ∈ univ.filter (fun s : V → Fin N → Bool => (fun x => srt (s x)) = t),
        Real.exp (inner K f r s) * ∏ x, q ^ bub false N (s x)
      ≤ ∑ s ∈ univ.filter (fun s : V → Fin N → Bool => (fun x => srt (s x)) = t),
        Real.exp (inner K f r t) * ∏ x, q ^ bub false N (s x) := by
        refine sum_le_sum fun s hs => mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun x _ => pow_nonneg hq _)
        have : (fun x => srt (s x)) = t := (mem_filter.1 hs).2
        rw [← this]; exact Real.exp_le_exp.2 (inner_le K hK f hf r hr s)
    _ ≤ ∑ s ∈ Fintype.piFinset (fun x => univ.filter fun c : Fin N → Bool => ones c = ones (t x)),
        Real.exp (inner K f r t) * ∏ x, q ^ bub false N (s x) := by
        refine sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) fun s _ _ =>
          mul_nonneg (Real.exp_pos _).le (prod_nonneg fun x _ => pow_nonneg hq _)
        have : (fun x => srt (s x)) = t := (mem_filter.1 hs).2
        rw [Fintype.mem_piFinset]
        intro x
        rw [← this]; simp [ones_srt]
    _ = Real.exp (inner K f r t) * ∏ x, gen q false N (ones (t x)) := by
        have e := prod_univ_sum (fun x : V => univ.filter fun c : Fin N → Bool => ones c = ones (t x))
          (fun _ c => q ^ bub false N c)
        rw [← mul_sum, ← e]
        congr 1
        exact prod_congr rfl fun x _ => by rw [gen, ← sum_filter]
    _ ≤ Real.exp (inner K f r t) * ∏ _x : V, Real.exp ((N / 2) ^ 2 * q) := by
        refine mul_le_mul_of_nonneg_left (prod_le_prod (fun x _ => ?_) fun x _ => ?_) (Real.exp_pos _).le
        · exact sum_nonneg fun c _ => by split <;> positivity
        · have hp := ones_le (t x)
          obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' hp
          have hg := gen_le q hq a (ones (t x))
          rw [← ha] at hg
          have hN : (N : ℝ) = a + ones (t x) := by exact_mod_cast ha
          refine hg.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hq))
          rw [hN]
          nlinarith [sq_nonneg ((a : ℝ) - ones (t x))]
    _ = _ := by
        rw [prod_const, ← Real.exp_nat_mul, card_univ, mul_comm]
        congr 2; ring

/-- **The wall is a height model up to `1 - exp (-|V| H² exp (-4 Kz))`.** `N = 2 H` free spins in each column, all down
below, all up above. (1) The probability of no bubble at all is at least `exp (-δ)`. (2) For every event the probability in
the magnet differs from the probability in the magnet without bubbles (the height model) by at most `1 - exp (-δ)`. -/
theorem wall_is_height_model (K : V → V → ℝ) (hK : ∀ x y, 0 ≤ K x y) (f : V → ℝ) (hf : ∀ x, 0 ≤ f x)
    (r : Fin N → Bool) (hr : Monotone r) (Kz : ℝ) (E : Finset (V → Fin N → Bool)) :
    let δ : ℝ := Fintype.card V * (N / 2) ^ 2 * Real.exp (-4 * Kz)
    let w := weight K f r Kz
    Real.exp (-δ) ≤ (∑ s ∈ clean, w s) / ∑ s, w s ∧
    |(∑ s ∈ E, w s) / (∑ s, w s) - (∑ s ∈ E ∩ clean, w s) / ∑ s ∈ clean, w s| ≤ 1 - Real.exp (-δ) := by
  intro δ w
  have hpos : ∀ s, 0 < w s := fun s => Real.exp_pos _
  refine mixture w (fun s => (hpos s).le) clean δ ?_ ?_ E
  · refine sum_pos (fun s _ => hpos s) ⟨fun _ => srt (fun _ => false), ?_⟩
    simp [clean, bub_srt]
  · have h := sum_le K hK f hf r hr (Real.exp (-4 * Kz)) (Real.exp_pos _).le
    simp only [w, weight_eq, ← mul_sum]
    calc _ ≤ Real.exp (Kz * (Fintype.card V * (N - 1))) * (Real.exp δ * _) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = _ := by ring

/-- a column without a bubble is sorted -/
theorem mono_of_bub (n : ℕ) : ∀ (b : Bool) (c : Fin n → Bool), bub b n c = 0 →
    Monotone c ∧ (b = true → ∀ i, c i = true) := by
  induction n with
  | zero => intro b c _; exact ⟨fun i => i.elim0, fun _ i => i.elim0⟩
  | succ n ih =>
    intro b c h
    simp only [bub, Nat.add_eq_zero_iff] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hm, ht⟩ := ih _ _ h2
    have h0 : b = true → c 0 = true := by
      intro hb
      cases h3 : c 0 with
      | true => rfl
      | false => simp [hb, h3] at h1
    refine ⟨fun i j hij => ?_, fun hb i => ?_⟩
    · induction i using Fin.cases with
      | zero =>
        cases h3 : c 0 with
        | false => exact Bool.false_le _
        | true =>
          induction j using Fin.cases with
          | zero => rw [h3]
          | succ j => rw [ht h3 j]
      | succ i =>
        induction j using Fin.cases with
        | zero => exact absurd hij (by simp)
        | succ j => exact hm (Fin.succ_le_succ_iff.1 hij)
    · induction i using Fin.cases with
      | zero => exact h0 hb
      | succ i => exact ht (h0 hb) i

/-- height of a column: the number of its down spins (counted from the bottom of the box) -/
noncomputable def height (c : Fin N → Bool) : ℝ := N - ones c

omit [DecidableEq V] in
/-- **Without a bubble the weight is that of the solid-on-solid height model**, up to one constant factor. -/
theorem clean_weight (K : V → V → ℝ) (f : V → ℝ) (r : Fin N → Bool) (hr : Monotone r) (Kz : ℝ)
    (s : V → Fin N → Bool) (hs : ∀ x, bub false N (s x) = 0) :
    weight K f r Kz s =
      Real.exp (Kz * (Fintype.card V * (N - 1)) + ((∑ x, ∑ y, K x y) + ∑ x, f x) * N) *
      Real.exp (-2 * (∑ x, ∑ y, K x y * |height (s x) - height (s y)| + ∑ x, f x * |height (s x) - height r|)) := by
  have hm : ∀ x, Monotone (s x) := fun x => (mono_of_bub N false (s x) (hs x)).1
  have e : ∀ c d : Fin N → Bool, |(ones c : ℝ) - ones d| = |height c - height d| := fun c d => by
    unfold height; rw [abs_sub_comm]; congr 1; ring
  rw [weight_eq, ← Real.exp_add]
  simp only [hs, pow_zero, prod_const_one, mul_one]
  rw [← Real.exp_add]
  congr 1
  have h1 : ∀ x y, K x y * ∑ i, sg (s x i) * sg (s y i) = K x y * N - 2 * (K x y * |height (s x) - height (s y)|) :=
    fun x y => by rw [line_eq _ _ (hm x) (hm y), e]; ring
  have h2 : ∀ x, f x * ∑ i, sg (s x i) * sg (r i) = f x * N - 2 * (f x * |height (s x) - height r|) :=
    fun x => by rw [line_eq _ _ (hm x) hr, e]; ring
  unfold inner
  simp only [h1, h2, sum_sub_distrib, ← mul_sum, ← sum_mul]
  ring

end wall

end Rough

#print axioms Rough.vert_eq
#print axioms Rough.bubble_sum
#print axioms Rough.line_le
#print axioms Rough.line_eq
#print axioms Rough.mixture
#print axioms Rough.gen_eq
#print axioms Rough.wall_is_height_model
#print axioms Rough.clean_weight
