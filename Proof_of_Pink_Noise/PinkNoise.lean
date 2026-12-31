/-
  PinkNoise.lean  (Lean 4.33, no library needed)

  Laws of the noise in thermal equilibrium, for every material whose parts jump or creep.
  (A part that swings, like a mass on a spring, is in equilibrium too and may break them.)
  In equilibrium the spectrum is a sum of relaxations with weights that are never negative.
  At one frequency each relaxation enters with a share w and with the balance
        t = (omega^2 tau^2 - 1) / (omega^2 tau^2 + 1),   -1 <= t <= 1,
  and the exponent of the noise there is   alpha = 1 + <t>.
  Its change per e-fold of frequency is    alpha' = 1 + <t>^2 - 2 <t^2>.
  The last parts treat a single switch between two levels (random telegraph noise), without and with memory.
  The laws for the exponent hold in every linearly ordered field, so for the real numbers and the rationals.
  The formulas for traps and switches hold in every field, so for the complex numbers too. The memory series
  holds in every ring, so for tables too.
  Not in Lean: the calculus that leads from a spectrum to these averages, the Laplace transforms and the
  logarithm of the trapping model.
  Dresden, 31 December 2026.
-/
open Lean.Grind

namespace PinkNoise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section ordered
variable {K : Type} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

theorem mul_nn {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := OrderedRing.mul_nonneg ha hb

theorem sq_nn (a : K) : 0 ≤ a * a := by
  rcases Std.le_total (a := a) (b := 0) with h | h
  · have := mul_nn (a := -a) (b := -a) (by grind) (by grind)
    grind
  · exact mul_nn h h

/-- total share, mean balance, mean square balance of a list of relaxations `(w, t)` -/
def W : List (K × K) → K
  | [] => 0
  | (w, _) :: L => w + W L
def M : List (K × K) → K
  | [] => 0
  | (w, t) :: L => w * t + M L
def Q : List (K × K) → K
  | [] => 0
  | (w, t) :: L => w * (t * t) + Q L

/-- shares are never negative and every balance lies between -1 and 1 -/
def Phys : List (K × K) → Prop
  | [] => True
  | (w, t) :: L => 0 ≤ w ∧ -1 ≤ t ∧ t ≤ 1 ∧ Phys L

theorem W_nn (L : List (K × K)) (h : Phys L) : 0 ≤ W L := by
  induction L with
  | nil => simp only [W]; grind
  | cons c L ih => obtain ⟨w, t⟩ := c; obtain ⟨a, _, _, d⟩ := h; have := ih d; simp only [W]; grind

theorem M_le (L : List (K × K)) (h : Phys L) : M L ≤ W L ∧ -(W L) ≤ M L := by
  induction L with
  | nil => simp only [W, M]; grind
  | cons c L ih =>
    obtain ⟨w, t⟩ := c; obtain ⟨a, b, c', d⟩ := h
    have := ih d
    have h1 := mul_nn a (b := 1 - t) (by grind)
    have h2 := mul_nn a (b := 1 + t) (by grind)
    simp only [W, M]; grind

theorem Q_le (L : List (K × K)) (h : Phys L) : Q L ≤ W L := by
  induction L with
  | nil => simp only [W, Q]; grind
  | cons c L ih =>
    obtain ⟨w, t⟩ := c; obtain ⟨a, b, c', d⟩ := h
    have := ih d
    have h1 := mul_nn a (mul_nn (a := 1 - t) (b := 1 + t) (by grind) (by grind))
    simp only [W, Q]; grind

/-- `<(t - m)^2>` is never negative -/
theorem spread_nn (L : List (K × K)) (h : Phys L) (m : K) : 0 ≤ Q L - 2 * m * M L + m * m * W L := by
  induction L with
  | nil => simp only [W, M, Q]; grind
  | cons c L ih =>
    obtain ⟨w, t⟩ := c; obtain ⟨a, _, _, d⟩ := h
    have := ih d
    have h1 := mul_nn a (sq_nn (t - m))
    simp only [W, M, Q]; grind

/-- the exponent and its change per e-fold of frequency -/
def alpha (L : List (K × K)) : K := 1 + M L
def alpha' (L : List (K × K)) : K := 1 + M L * M L - 2 * Q L

/-- **Law 1.** The exponent of equilibrium noise lies between 0 and 2. -/
theorem exponent_range (L : List (K × K)) (h : Phys L) (one : W L = 1) :
    0 ≤ alpha L ∧ alpha L ≤ 2 := by
  have := M_le L h
  unfold alpha; grind

/-- **Law 1, pink.** The exponent is exactly 1 if and only if fast and slow relaxations balance. -/
theorem pink_iff_balance (L : List (K × K)) : alpha L = 1 ↔ M L = 0 := by
  unfold alpha; constructor <;> intro h <;> grind

/-- **Law 2, upper edge.** `alpha' ≤ alpha (2 - alpha)`. -/
theorem slope_upper (L : List (K × K)) (h : Phys L) (one : W L = 1) :
    alpha' L ≤ alpha L * (2 - alpha L) := by
  have := spread_nn L h (M L)
  rw [one] at this
  have e : 2 * M L * M L = 2 * (M L * M L) := by grind
  have e1 : M L * M L * 1 = M L * M L := by grind
  rw [e, e1] at this
  unfold alpha alpha'; grind

/-- **Law 2, lower edge.** `-alpha (2 - alpha) ≤ alpha'`. -/
theorem slope_lower (L : List (K × K)) (h : Phys L) (one : W L = 1) :
    -(alpha L * (2 - alpha L)) ≤ alpha' L := by
  have := Q_le L h
  unfold alpha alpha'; grind

/-- One single relaxation sits exactly on the upper edge. -/
theorem single_on_edge (t : K) : alpha' [((1 : K), t)] = alpha [((1 : K), t)] * (2 - alpha [((1 : K), t)]) := by
  simp only [alpha, alpha', M, Q]; grind

/-- White noise plus 1/f^2 noise sits exactly on the lower edge. -/
theorem extremes_on_edge (p : K) :
    alpha' [(p, -1), (1 - p, (1 : K))] = -(alpha [(p, -1), (1 - p, (1 : K))] * (2 - alpha [(p, -1), (1 - p, (1 :
    K))])) := by
  simp only [alpha, alpha', M, Q]; grind

/-! ### The temperature law: every defect with its own barrier and its own attempt rate

A defect enters with a share `w`, the logarithm `l` of its attempt rate and `x = ln(omega/gamma)`; `t` stands
for `tanh x`.
Its barrier is `E/kT = x + l - o`, with `o = ln omega`. Heat changes ln S by the mean of `(E/kT) t`: this step
is calculus and not in Lean. -/

structure Defect (K : Type) where
  w : K
  l : K
  x : K
  t : K

/-- weighted sum of any quantity `g` of the defects -/
def Sum (g : Defect K → K) : List (Defect K) → K
  | [] => 0
  | d :: L => d.w * g d + Sum g L

/-- covariance of attempt rate and balance, for shares that add up to 1 -/
def Cov (L : List (Defect K)) : K := Sum (fun d => d.l * d.t) L - Sum (fun d => d.l) L * Sum (fun d => d.t) L

theorem barrier_split (L : List (Defect K)) (o : K) :
    Sum (fun d => (d.x + d.l - o) * d.t) L
      = Sum (fun d => d.x * d.t) L + Sum (fun d => d.l * d.t) L - o * Sum (fun d => d.t) L := by
  induction L with
  | nil => simp only [Sum]; grind
  | cons d L ih => simp only [Sum]; grind

/-- **Temperature law.** `<(E/kT) t> = <x t> + (alpha - 1)(<l> - ln omega) + Cov(l, t)`, where `alpha - 1 = <t>`. -/
theorem temperature_law (L : List (Defect K)) (o : K) :
    Sum (fun d => (d.x + d.l - o) * d.t) L
      = Sum (fun d => d.x * d.t) L
        + Sum (fun d => d.t) L * (Sum (fun d => d.l) L - o) + Cov L := by
  rw [barrier_split]; unfold Cov; grind

/-- One attempt rate for all defects: the covariance is zero, and the relation of Dutta, Dimon and Horn plus `<x
t> - 1` is left. -/
theorem one_rate (L : List (Defect K)) (c : K) (h : ∀ d ∈ L, d.l = c) (one : Sum (fun _ => 1) L = 1) : Cov L = 0 := by
  have a : Sum (fun d => d.l) L = c * Sum (fun _ => 1) L := by
    clear one
    induction L with
    | nil => simp only [Sum]; grind
    | cons d L ih =>
      have h1 := h d (by simp)
      have h2 := ih (fun e he => h e (by simp [he]))
      simp only [Sum]; grind
  have b : Sum (fun d => d.l * d.t) L = c * Sum (fun d => d.t) L := by
    clear one a
    induction L with
    | nil => simp only [Sum]; grind
    | cons d L ih =>
      have h1 := h d (by simp)
      have h2 := ih (fun e he => h e (by simp [he]))
      simp only [Sum]; grind
  unfold Cov; rw [a, b, one]; grind

/-- shares never negative, balances between -1 and 1 -/
def Real' (L : List (Defect K)) : Prop := ∀ d ∈ L, 0 ≤ d.w ∧ -1 ≤ d.t ∧ d.t ≤ 1

/-- `<(p (l - m) + q (t - n))^2>` is never negative -/
theorem square_nn (L : List (Defect K)) (h : Real' L) (p q m n : K) :
    0 ≤ p * p * (Sum (fun d => d.l * d.l) L - 2 * m * Sum (fun d => d.l) L + m * m * Sum (fun _ => 1) L)
      + 2 * p * q * (Sum (fun d => d.l * d.t) L - n * Sum (fun d => d.l) L
              - m * Sum (fun d => d.t) L + m * n * Sum (fun _ => 1) L)
      + q * q * (Sum (fun d => d.t * d.t) L - 2 * n * Sum (fun d => d.t) L + n * n * Sum (fun _ => 1) L) := by
  induction L with
  | nil => simp only [Sum]; grind
  | cons d L ih =>
    have h1 := (h d (by simp)).1
    have h2 := ih (fun e he => h e (by simp [he]))
    have h3 := mul_nn h1 (sq_nn (p * (d.l - m) + q * (d.t - n)))
    simp only [Sum]; grind

theorem squares_le (L : List (Defect K)) (h : Real' L) : Sum (fun d => d.t * d.t) L ≤ Sum (fun _ => 1) L := by
  induction L with
  | nil => simp only [Sum]; grind
  | cons d L ih =>
    obtain ⟨h1, h2, h3⟩ := h d (by simp)
    have h4 := ih (fun e he => h e (by simp [he]))
    have h5 := mul_nn h1 (mul_nn (a := 1 - d.t) (b := 1 + d.t) (by grind) (by grind))
    simp only [Sum]; grind

/-- variance of the logarithm of the attempt rate -/
def Var (L : List (Defect K)) : K := Sum (fun d => d.l * d.l) L - Sum (fun d => d.l) L * Sum (fun d => d.l) L

/-- **Least spread of the attempt rates**, free of roots: `Cov^2 <= Var(l) * alpha (2 - alpha)` with `alpha = 1
+ <t>`. -/
theorem least_spread (L : List (Defect K)) (h : Real' L) (one : Sum (fun _ => 1) L = 1) :
    Cov L * Cov L ≤ Var L * ((1 + Sum (fun d => d.t) L) * (1 - Sum (fun d => d.t) L)) := by
  have form : ∀ p q : K, 0 ≤ p * p * Var L + 2 * p * q * Cov L
      + q * q * ((1 + Sum (fun d => d.t) L) * (1 - Sum (fun d => d.t) L)) := by
    intro p q
    have a := square_nn L h p q (Sum (fun d => d.l) L) (Sum (fun d => d.t) L)
    have b := mul_nn (sq_nn q) (b := 1 - Sum (fun d => d.t * d.t) L) (by have := squares_le L h; grind)
    unfold Var Cov
    rw [one] at a
    grind
  generalize (1 + Sum (fun d => d.t) L) * (1 - Sum (fun d => d.t) L) = B at form ⊢
  generalize Cov L = C at form ⊢
  generalize Var L = A at form ⊢
  have hA : 0 ≤ A := by have := form 1 0; grind
  have hB : 0 ≤ B := by have := form 0 1; grind
  by_cases hz : B = 0
  · -- then 0 <= p^2 A + 2 p C for all p, which forces C = 0
    have h1 := form (-C) (A + 1)
    have h2 := mul_nn (sq_nn C) hA
    have h3 := sq_nn C
    have h4 : 0 ≤ -(C * C * (A + 2)) := by rw [hz] at h1; grind
    rw [hz]; grind
  · have pos : 0 < B := by grind
    have h1 := form B (-C)
    have e : B * B * A + 2 * B * (-C) * C + (-C) * (-C) * B = B * (A * B - C * C) := by grind
    rw [e] at h1
    rcases Std.le_total (a := 0) (b := A * B - C * C) with g | g
    · grind
    · by_cases k : A * B - C * C = 0
      · grind
      · have n : 0 < -(A * B - C * C) := by grind
        have := OrderedRing.mul_pos pos n
        grind

end ordered

/-! ### The star formula: one free state, any number of traps `(c, e)` (capture, release)

From here on no order is used. So the statements hold for complex numbers too, at `s = i omega`, where the page
needs them. -/
section field
variable {K : Type} [Field K]

/-- `sum c/(s+e)` -/
def Kern : List (K × K) → K → K
  | [], _ => 0
  | (c, e) :: L, s => c / (s + e) + Kern L s
/-- total capture rate and total return flow when each trap holds `c F/(s+e)` -/
def Cap : List (K × K) → K
  | [] => 0
  | (c, _) :: L => c + Cap L
def Ret : List (K × K) → K → K → K
  | [], _, _ => 0
  | (c, e) :: L, s, F => e * (c * F / (s + e)) + Ret L s F

def Apart : List (K × K) → K → Prop
  | [], _ => True
  | (_, e) :: L, s => s + e ≠ 0 ∧ Apart L s

theorem ret_eq (L : List (K × K)) (s F : K) (h : Apart L s) : Ret L s F = Cap L * F - s * F * Kern L s := by
  induction L with
  | nil => simp only [Ret, Cap, Kern]; grind
  | cons a L ih =>
    obtain ⟨c, e⟩ := a; obtain ⟨h1, h2⟩ := h
    have := ih h2
    have hi : (s + e) * (s + e)⁻¹ = 1 := Field.mul_inv_cancel h1
    simp only [Ret, Cap, Kern]
    have : e * (c * F / (s + e)) = c * F - s * F * (c / (s + e)) := by
      have e1 : c * F / (s + e) = c * F * (s + e)⁻¹ := by grind
      have e2 : c / (s + e) = c * (s + e)⁻¹ := by grind
      rw [e1, e2]; grind
    grind

/-- **Star formula.** `F = 1/(s (1 + K(s)))` solves the balance equation of the free state,
    `s F - 1 = return flow - capture`, for every list of traps. -/
theorem star (L : List (K × K)) (s F : K) (h : Apart L s) (hF : F * (s * (1 + Kern L s)) = 1) :
    s * F - 1 = Ret L s F - Cap L * F := by
  have := ret_eq L s F h
  grind

/-! ### The running strength of marginal trapping -/

/-- `g(L) = h/(1 + h L)`: two steps of coarse graining are one step -/
theorem flow_composes (h a b : K) (h1 : 1 + h * a ≠ 0) (h2 : 1 + h * (a + b) ≠ 0) :
    (h / (1 + h * a)) / (1 + (h / (1 + h * a)) * b) = h / (1 + h * (a + b)) := by
  have i1 : (1 + h * a) * (1 + h * a)⁻¹ = 1 := Field.mul_inv_cancel h1
  have i2 : (1 + h * (a + b)) * (1 + h * (a + b))⁻¹ = 1 := Field.mul_inv_cancel h2
  have e : 1 + (h / (1 + h * a)) * b = (1 + h * (a + b)) * (1 + h * a)⁻¹ := by grind
  have h3 : 1 + (h / (1 + h * a)) * b ≠ 0 := by
    intro z; rw [e] at z
    have : (1 + h * (a + b)) * (1 + h * a)⁻¹ * ((1 + h * a) * (1 + h * (a + b))⁻¹) = 1 := by grind
    rw [z] at this; grind
  have i3 : (1 + (h / (1 + h * a)) * b) * (1 + (h / (1 + h * a)) * b)⁻¹ = 1 := Field.mul_inv_cancel h3
  grind

/-! ### One switch whose waiting times are mixtures of simple decays -/

/-- **Hidden balance.** "On" runs out at the speed `a` (chosen with share `p`), "off" at the speed `b` (share `q`).
    In the steady state the flow from this "on" to this "off" equals the flow back. -/
theorem hidden_balance (z p a q b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    (z * (p / a)) * (a * q) = (z * (q / b)) * (b * p) := by
  have i1 : a * a⁻¹ = 1 := Field.mul_inv_cancel ha
  have i2 : b * b⁻¹ = 1 := Field.mul_inv_cancel hb
  have e1 : p / a = p * a⁻¹ := by grind
  have e2 : q / b = q * b⁻¹ := by grind
  have l : (z * (p * a⁻¹)) * (a * q) = z * p * q * (a * a⁻¹) := by grind
  have r : (z * (q * b⁻¹)) * (b * p) = z * p * q * (b * b⁻¹) := by grind
  rw [e1, e2, l, r, i1, i2]

/-- **Telegraph formula**, free of divisions. `x`, `y` are the transforms of the two waits at `s`, `m` the mean of "on".
    `U`, `V`: chance to be on after a fresh switch to on or off. `r`: rest of a running wait. `A`: chance to be
    on, given on at the start. -/
theorem telegraph (s m x y g r h U V A : K)
    (hg : s * g = 1 - x) (hr : s * m * r = 1 - x) (hh : s * h = 1 - r)
    (hU : U = g + x * V) (hV : V = y * U) (hA : A = h + r * V) :
    s * s * m * (1 - x * y) * A = s * m * (1 - x * y) - (1 - x) * (1 - y) := by
  have u : (1 - x * y) * U = g := by grind
  have v : s * ((1 - x * y) * V) = y * (1 - x) := by
    have : s * ((1 - x * y) * V) = y * (s * ((1 - x * y) * U)) := by rw [hV]; grind
    rw [this, u, hg]
  have a1 : s * s * m * (1 - x * y) * h = (1 - x * y) * (s * m - (1 - x)) := by
    have : s * s * m * (1 - x * y) * h = (1 - x * y) * (s * m * (s * h)) := by grind
    rw [this, hh]
    have : s * m * (1 - r) = s * m - s * m * r := by grind
    rw [this, hr]
  have a2 : s * s * m * (1 - x * y) * (r * V) = (1 - x) * (y * (1 - x)) := by
    have : s * s * m * (1 - x * y) * (r * V) = (s * m * r) * (s * ((1 - x * y) * V)) := by grind
    rw [this, hr, v]
  have a3 : s * s * m * (1 - x * y) * A = s * s * m * (1 - x * y) * h + s * s * m * (1 - x * y) * (r * V) := by
    rw [hA]; grind
  rw [a3, a1, a2]; grind
/-- **Hidden balance with memory.** Each mode of "on" (share `p` per cycle, speed `a`) is followed by a mode of
"off" (share `q`, speed `b`)
    with the chance `P`, and the other way round with the chance `R`. If as many cycles go from the one to the
    other as back, `p P = q R`,
    then the flows in the steady state cancel for this pair: such a switch can be in equilibrium. -/
theorem hidden_balance_modes (z p a q b P R : K) (ha : a ≠ 0) (hb : b ≠ 0) (h : p * P = q * R) :
    (z * (p / a)) * (a * P) = (z * (q / b)) * (b * R) := by
  have i1 : a * a⁻¹ = 1 := Field.mul_inv_cancel ha
  have i2 : b * b⁻¹ = 1 := Field.mul_inv_cancel hb
  have e1 : p / a = p * a⁻¹ := by grind
  have e2 : q / b = q * b⁻¹ := by grind
  have l : (z * (p * a⁻¹)) * (a * P) = z * (p * P) * (a * a⁻¹) := by grind
  have r : (z * (q * b⁻¹)) * (b * R) = z * (q * R) * (b * b⁻¹) := by grind
  rw [e1, e2, l, r, i1, i2, h]

end field

/-! ### Memory: the alternating series of tables

`x` stands for the table `D J`. Tables do not commute, so this is proved in every ring, commutative or not. -/
section tables
variable {R : Type} [Ring R]

/-- `1 - x + x^2 - ...` with `n` terms, and what is left over, `(-x)^n` -/
def Ser (x : R) : Nat → R
  | 0 => 0
  | n + 1 => 1 - x * Ser x n
def Left (x : R) : Nat → R
  | 0 => 1
  | n + 1 => -(x * Left x n)

/-- **Memory formula.** `(1 + x)(1 - x + x^2 - ...) = 1 - (-x)^n`. So the series is `(1 + x)^{-1}` as soon as
the rest fades. -/
theorem memory_series (x : R) (n : Nat) : (1 + x) * Ser x n = 1 - Left x n := by
  induction n with
  | zero => simp only [Ser, Left]; grind
  | succ n ih =>
    simp only [Ser, Left]
    have e : (1 + x) * (1 - x * Ser x n) = 1 + x - x * ((1 + x) * Ser x n) := by grind
    rw [e, ih]; grind

/-- If `y` is the inverse of `1 + x`, the series differs from it by `y (-x)^n` only. -/
theorem memory_rest (x y : R) (n : Nat) (h : y * (1 + x) = 1) : Ser x n = y - y * Left x n := by
  have a : y * ((1 + x) * Ser x n) = y * (1 - Left x n) := by rw [memory_series]
  have b : y * ((1 + x) * Ser x n) = (y * (1 + x)) * Ser x n := (Semiring.mul_assoc _ _ _).symm
  rw [b, h] at a
  have c : Ser x n = 1 * Ser x n := by grind
  rw [c, a]; grind
end tables
end PinkNoise

#print axioms PinkNoise.exponent_range
#print axioms PinkNoise.pink_iff_balance
#print axioms PinkNoise.slope_upper
#print axioms PinkNoise.slope_lower
#print axioms PinkNoise.single_on_edge
#print axioms PinkNoise.extremes_on_edge
#print axioms PinkNoise.star
#print axioms PinkNoise.flow_composes
#print axioms PinkNoise.hidden_balance
#print axioms PinkNoise.telegraph
#print axioms PinkNoise.hidden_balance_modes
#print axioms PinkNoise.memory_series
#print axioms PinkNoise.memory_rest
#print axioms PinkNoise.temperature_law
#print axioms PinkNoise.one_rate
#print axioms PinkNoise.least_spread
