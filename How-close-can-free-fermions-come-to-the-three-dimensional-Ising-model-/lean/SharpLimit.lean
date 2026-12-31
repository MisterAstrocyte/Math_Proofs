import TwinBound

/-
  The sharp limit for solvable twins of a magnet, and the model that reaches it. For Lean 4 with Mathlib (checked with version 4.33.0 of both).
  27 December 2026. TwinBound.lean has to be compiled before. Made with Claude, an AI model by Anthropic.

  A free model has one fermion for every end of a bond. Its determinant is that of `atoms m r + bonds p s`, both defined in TwinBound.lean:
  `m x a b` is the pair weight of the ends `a` and `b` at the atom `x`, `r i ^ 2` is the strength `tanh K` of the bond at the end `i`,
  and `bonds p s` joins the two ends of every bond.

  THE THEOREMS
    `FreeTwin.sharp_norm`              An antisymmetric matrix with `z` rows and complex entries of size at most one makes no vector longer than by the factor
                                       `limit z = ((4 + 3 √2) z - 12 + 6 √2) / 12`. For six rows this is `1 + 2 √2`, and there it cannot be improved.
    `FreeTwin.free_twin_no_zero_sharp` Every finite network with at most `z` ends at every atom, any pair weights of size at most one, also different from atom
                                       to atom, any real or complex bond strengths up to `t`: no zero while `t * limit z < 1`.
    `FreeTwin.six_sharp`               Six bonds at every atom: no zero for `tanh K < 1 / (1 + 2 √2) = 0.26120…`, that is `K < 0.26740`.
    `FreeTwin.cubic_box`               The limit is reached. In a cubic box of any size with periodic ends, the model in which the fermion points along the bonds
                                       (`octa`) has a zero exactly at `tanh K = 1 / (1 + 2 √2)`.
    `FreeTwin.octa_four`, `octa_six`   In this model the weight of an atom where four or six ends meet is at most one in size.

  There is no `sorry`. The last lines print the axioms: only propext, Classical.choice and Quot.sound.
  NOT IN THIS FILE: that a transition needs zeros close to the real axis, the formula for the free energy of the model, and the theorem of Fröhlich, Simon and
  Spencer that the cubic magnet orders at `K = 0.25273` at the latest. Those are proofs on paper, computer algebra, or quoted.
-/
open Matrix Finset ComplexConjugate
noncomputable section
namespace FreeTwin

/-- a spinor `(u, w)` as a length and a point `(X, Y, Z)` on the unit sphere -/
theorem on_sphere (u w : ℂ) : ∃ c X Y Z : ℝ, 0 ≤ c ∧ c ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 ∧ X ^ 2 + Y ^ 2 + Z ^ 2 = 1 ∧
    c ^ 2 * X = 2 * (u.re * w.re + u.im * w.im) ∧ c ^ 2 * Y = 2 * (u.re * w.im - u.im * w.re) ∧ c ^ 2 * Z = ‖u‖ ^ 2 - ‖w‖ ^ 2 := by
  have nu : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have nw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  set r := ‖u‖ ^ 2 + ‖w‖ ^ 2 with hr
  have r0 : 0 ≤ r := by positivity
  rcases eq_or_lt_of_le r0 with h | h
  · have hu : u.re ^ 2 + u.im ^ 2 = 0 := by nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖w‖]
    have hw : w.re ^ 2 + w.im ^ 2 = 0 := by nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖w‖]
    have a1 : u.re = 0 := by nlinarith [sq_nonneg u.re, sq_nonneg u.im]
    have a2 : u.im = 0 := by nlinarith [sq_nonneg u.re, sq_nonneg u.im]
    refine ⟨0, 0, 0, 1, le_refl _, by rw [← h]; ring, by ring, by rw [a1, a2]; ring, by rw [a1, a2]; ring, by rw [nu, nw, hu, hw]; ring⟩
  · have rne : r ≠ 0 := h.ne'
    refine ⟨Real.sqrt r, 2 * (u.re * w.re + u.im * w.im) / r, 2 * (u.re * w.im - u.im * w.re) / r, (‖u‖ ^ 2 - ‖w‖ ^ 2) / r, Real.sqrt_nonneg _,
      Real.sq_sqrt r0, ?_, ?_, ?_, ?_⟩
    · rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 rne), hr, nu, nw]; ring
    all_goals rw [Real.sq_sqrt r0]; field_simp

/-- the area of two spinors is half of the distance of their points -/
theorem area (u w u' w' : ℂ) (c X Y Z c' X' Y' Z' : ℝ) (h1 : c ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2) (h2 : c ^ 2 * X = 2 * (u.re * w.re + u.im * w.im))
    (h3 : c ^ 2 * Y = 2 * (u.re * w.im - u.im * w.re)) (h4 : c ^ 2 * Z = ‖u‖ ^ 2 - ‖w‖ ^ 2)
    (h1' : c' ^ 2 = ‖u'‖ ^ 2 + ‖w'‖ ^ 2) (h2' : c' ^ 2 * X' = 2 * (u'.re * w'.re + u'.im * w'.im))
    (h3' : c' ^ 2 * Y' = 2 * (u'.re * w'.im - u'.im * w'.re)) (h4' : c' ^ 2 * Z' = ‖u'‖ ^ 2 - ‖w'‖ ^ 2) :
    2 * ‖u * w' - u' * w‖ ^ 2 = c ^ 2 * c' ^ 2 * (1 - (X * X' + Y * Y' + Z * Z')) := by
  have n : ∀ x : ℂ, ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by intro x; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have e : c ^ 2 * c' ^ 2 * (1 - (X * X' + Y * Y' + Z * Z')) = c ^ 2 * c' ^ 2 - (c ^ 2 * X) * (c' ^ 2 * X') - (c ^ 2 * Y) * (c' ^ 2 * Y') - (c ^ 2 * Z) * (c' ^ 2 * Z') := by ring
  rw [e, h2, h3, h4, h2', h3', h4', h1, h1', n, n, n, n, n]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  ring

/-- the certificate: a parabola in the cosine `t` above the distance `√(2 - 2t)`, touching it at `t = 0` and meeting it at `t = -1` -/
def cert (t : ℝ) : ℝ := √2 - √2 / 2 * t - (3 * √2 / 2 - 2) * t ^ 2

theorem kappa : 0 < 3 * √2 / 2 - 2 := by
  have : (4 / 3 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

theorem below (t : ℝ) (h1 : -1 ≤ t) (h2 : t ≤ 1) : √(2 - 2 * t) ≤ cert t := by
  set x := √(2 - 2 * t) with hx
  have x0 : 0 ≤ x := Real.sqrt_nonneg _
  have x2 : x ^ 2 = 2 - 2 * t := Real.sq_sqrt (by linarith)
  have x3 : x ≤ 2 := by nlinarith
  have s2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have s0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have ht : t = 1 - x ^ 2 / 2 := by linarith
  have e : cert t - x = (3 * √2 / 2 - 2) / 4 * ((x - √2) ^ 2 * ((2 - x) * (x + 2 + 2 * √2))) := by
    unfold cert; rw [ht]; ring_nf
    have s3 : √2 ^ 2 = 2 := by rw [pow_two]; exact s2
    have s4 : √2 ^ 3 = 2 * √2 := by rw [pow_succ, s3]
    have s5 : √2 ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, s3]; norm_num
    simp only [s3, s4, s5]; ring
  have : 0 ≤ cert t - x := by
    rw [e]
    have k := kappa
    have : 0 ≤ (2 - x) * (x + 2 + 2 * √2) := mul_nonneg (by linarith) (by linarith)
    positivity
  linarith

variable {ι : Type*} [Fintype ι]

/-- the sum of the certificate over all pairs of points, with weights -/
theorem spread (c X Y Z : ι → ℝ) (h1 : ∀ a, X a ^ 2 + Y a ^ 2 + Z a ^ 2 = 1) :
    ∑ a, ∑ b, c a * c b * cert (X a * X b + Y a * Y b + Z a * Z b) ≤ (√2 / 2 + 2 / 3) * (Fintype.card ι * ∑ a, c a ^ 2) := by
  have e : ∑ a, ∑ b, c a * c b * cert (X a * X b + Y a * Y b + Z a * Z b) =
      √2 * ((∑ a, c a) * ∑ a, c a) - √2 / 2 * ((∑ a, c a * X a) * (∑ a, c a * X a) + (∑ a, c a * Y a) * (∑ a, c a * Y a) + (∑ a, c a * Z a) * (∑ a, c a * Z a))
      - (3 * √2 / 2 - 2) * ((∑ a, c a * X a ^ 2) * (∑ a, c a * X a ^ 2) + (∑ a, c a * Y a ^ 2) * (∑ a, c a * Y a ^ 2) + (∑ a, c a * Z a ^ 2) * (∑ a, c a * Z a ^ 2)
        + 2 * ((∑ a, c a * (X a * Y a)) * (∑ a, c a * (X a * Y a)) + (∑ a, c a * (X a * Z a)) * (∑ a, c a * (X a * Z a)) + (∑ a, c a * (Y a * Z a)) * (∑ a, c a * (Y a * Z a)))) := by
    have m : ∀ f g : ι → ℝ, (∑ a, f a) * ∑ b, g b = ∑ a, ∑ b, f a * g b := fun f g => Finset.sum_mul_sum _ _ _ _
    rw [m, m, m, m, m, m, m, m, m, m]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    unfold cert; ring
  have tr : (∑ a, c a * X a ^ 2) + (∑ a, c a * Y a ^ 2) + (∑ a, c a * Z a ^ 2) = ∑ a, c a := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_add, ← mul_add, h1, mul_one]
  have cs2 : (∑ a, c a) ^ 2 ≤ Fintype.card ι * ∑ a, c a ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun _ => (1 : ℝ)) c
    simpa [Finset.card_univ] using this
  rw [e]
  have k := kappa
  have s0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  generalize (∑ a, c a * X a ^ 2) = p at *
  generalize (∑ a, c a * Y a ^ 2) = q at *
  generalize (∑ a, c a * Z a ^ 2) = r at *
  generalize (∑ a, c a * (X a * Y a)) = p' at *
  generalize (∑ a, c a * (X a * Z a)) = q' at *
  generalize (∑ a, c a * (Y a * Z a)) = r' at *
  generalize (∑ a, c a * X a) = f at *
  generalize (∑ a, c a * Y a) = g at *
  generalize (∑ a, c a * Z a) = h at *
  rw [← tr] at cs2 ⊢
  have a1 : (p + q + r) ^ 2 / 3 ≤ p * p + q * q + r * r + 2 * (p' * p' + q' * q' + r' * r') := by
    nlinarith [sq_nonneg (p - q), sq_nonneg (q - r), sq_nonneg (p - r), mul_self_nonneg p', mul_self_nonneg q', mul_self_nonneg r']
  have a2 : 0 ≤ f * f + g * g + h * h := add_nonneg (add_nonneg (mul_self_nonneg f) (mul_self_nonneg g)) (mul_self_nonneg h)
  have a3 := mul_le_mul_of_nonneg_left a1 k.le
  have a4 : 0 ≤ √2 / 2 * (f * f + g * g + h * h) := mul_nonneg (by positivity) a2
  have a5 := mul_le_mul_of_nonneg_left cs2 (by positivity : 0 ≤ √2 / 2 + 2 / 3)
  calc _ ≤ √2 * ((p + q + r) * (p + q + r)) - (3 * √2 / 2 - 2) * ((p + q + r) ^ 2 / 3) := by linarith
    _ = (√2 / 2 + 2 / 3) * (p + q + r) ^ 2 := by ring
    _ ≤ _ := a5

/-- the limit for an atom with `z` ends -/
def limit (z : ℕ) : ℝ := ((√2 / 2 + 2 / 3) * z - (2 - √2)) / 2

theorem limit_six : limit 6 = 1 + 2 * √2 := by unfold limit; push_cast; ring

theorem limit_pos (z : ℕ) (hz : 0 < z) : 0 < limit z := by
  have h : (4 / 3 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have : (1 : ℝ) ≤ z := by exact_mod_cast hz
  unfold limit; nlinarith

/-- all areas of the spinors at one atom together -/
theorem areas (u w : ι → ℂ) : ∑ a, ∑ b, ‖u a * w b - u b * w a‖ ≤ limit (Fintype.card ι) * ∑ a, (‖u a‖ ^ 2 + ‖w a‖ ^ 2) := by
  classical
  choose c X Y Z c0 h1 hs h2 h3 h4 using fun a => on_sphere (u a) (w a)
  have key : ∀ a b, 2 * ‖u a * w b - u b * w a‖ ≤ c a * c b * cert (X a * X b + Y a * Y b + Z a * Z b) - if a = b then c a ^ 2 * (2 - √2) else 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have e1 : X a * X a + Y a * Y a + Z a * Z a = 1 := by have := hs a; nlinarith
      rw [e1, if_pos rfl]
      have e2 : u a * w a - u a * w a = 0 := sub_self _
      rw [e2, norm_zero]
      unfold cert; apply le_of_eq; ring
    · rw [if_neg hab, sub_zero]
      set t := X a * X b + Y a * Y b + Z a * Z b with ht
      have t1 : t ≤ 1 := by nlinarith [hs a, hs b, sq_nonneg (X a - X b), sq_nonneg (Y a - Y b), sq_nonneg (Z a - Z b)]
      have t2 : -1 ≤ t := by nlinarith [hs a, hs b, sq_nonneg (X a + X b), sq_nonneg (Y a + Y b), sq_nonneg (Z a + Z b)]
      have ar := area (u a) (w a) (u b) (w b) (c a) (X a) (Y a) (Z a) (c b) (X b) (Y b) (Z b) (h1 a) (h2 a) (h3 a) (h4 a) (h1 b) (h2 b) (h3 b) (h4 b)
      rw [← ht] at ar
      have cc : 0 ≤ c a * c b := mul_nonneg (c0 a) (c0 b)
      have q : 2 * ‖u a * w b - u b * w a‖ ≤ c a * c b * √(2 - 2 * t) := by
        refine le_of_sq_le_sq ?_ (mul_nonneg cc (Real.sqrt_nonneg _))
        rw [mul_pow (c a * c b), Real.sq_sqrt (by linarith)]
        apply le_of_eq
        linear_combination 2 * ar
      exact q.trans (mul_le_mul_of_nonneg_left (below t t2 t1) cc)
  have s1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => key a b
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.mul_sum, ← Finset.sum_mul] at s1
  have s2 := spread c X Y Z hs
  have s3 : ∑ a, (‖u a‖ ^ 2 + ‖w a‖ ^ 2) = ∑ a, c a ^ 2 := Finset.sum_congr rfl fun a _ => (h1 a).symm
  rw [s3]; unfold limit
  linarith

/-- **The sharp norm.** An antisymmetric matrix with `z` rows and entries of size at most one makes no vector longer than by the factor `limit z`. -/
theorem sharp_norm (M : ι → ι → ℂ) (hM : ∀ a b, M b a = -M a b) (h1 : ∀ a b, ‖M a b‖ ≤ 1) (hz : 0 < Fintype.card ι) (v : ι → ℂ) :
    sq (fun a => ∑ b, M a b * v b) ≤ limit (Fintype.card ι) ^ 2 * sq v := by
  set B := limit (Fintype.card ι) with hB
  have B0 : 0 < B := limit_pos _ hz
  set y : ι → ℂ := fun a => ∑ b, M a b * v b with hy
  set u : ι → ℂ := fun a => ((B⁻¹ : ℝ) : ℂ) * conj (y a) with hu
  have e1 : ∑ a, u a * y a = ((B⁻¹ * sq y : ℝ) : ℂ) := by
    push_cast; rw [sq_cast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hu]; push_cast; ring
  have e2 : 2 * ∑ a, u a * y a = ∑ a, ∑ b, M a b * (u a * v b - u b * v a) := by
    have h3 : ∑ a, u a * y a = ∑ a, ∑ b, M a b * (u a * v b) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [hy, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    have h4 : ∑ a, ∑ b, M a b * (u b * v a) = -∑ a, ∑ b, M a b * (u a * v b) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hM a b]; ring
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [h4, h3]; ring
  have e3 : ‖∑ a, ∑ b, M a b * (u a * v b - u b * v a)‖ ≤ ∑ a, ∑ b, ‖u a * v b - u b * v a‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_))
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (h1 a b)
  have e4 := e3.trans (areas u v)
  have hs : sq y ≥ 0 := sq_nonneg' y
  have e5 : ‖(2 * ((B⁻¹ * sq y : ℝ) : ℂ))‖ = 2 * (B⁻¹ * sq y) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; norm_num
  have e6 : ∑ a, (‖u a‖ ^ 2 + ‖v a‖ ^ 2) = B⁻¹ ^ 2 * sq y + sq v := by
    rw [Finset.sum_add_distrib]; congr 1
    unfold sq; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hu, norm_mul, Complex.norm_real, RCLike.norm_conj, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [← e2, e1, e5, e6, ← hB] at e4
  have e7 : B * (B⁻¹ ^ 2 * sq y + sq v) = B⁻¹ * sq y + B * sq v := by field_simp
  rw [e7] at e4
  have e8 : B⁻¹ * sq y ≤ B * sq v := by linarith
  have e9 := mul_le_mul_of_nonneg_left e8 B0.le
  rw [← mul_assoc, mul_inv_cancel₀ B0.ne', one_mul] at e9
  calc sq y ≤ B * (B * sq v) := e9
    _ = B ^ 2 * sq v := by ring

section Networks
variable {V : Type*} [Fintype V] [DecidableEq V] {z : ℕ}

/-- **No zero, sharp form.** Every network with at most `z` ends at every atom, any pair weights of size at most one, different from atom to atom,
any real or complex bond strengths of size at most `t`: no zero while `t * limit z < 1`. -/
theorem free_twin_no_zero_sharp (m : V → Fin z → Fin z → ℂ) (hm : ∀ x a b, m x b a = -m x a b) (h1 : ∀ x a b, ‖m x a b‖ ≤ 1)
    (r : V × Fin z → ℂ) (t : ℝ) (hr : ∀ i, ‖r i‖ ^ 2 ≤ t) (t0 : 0 ≤ t) (hz : 0 < z) (ht : t * limit z < 1)
    (p : Equiv.Perm (V × Fin z)) (s : V × Fin z → ℂ) (hs : ∀ i, ‖s i‖ = 1) : (atoms m r + bonds p s).det ≠ 0 := by
  have key : ∀ x (w : Fin z → ℂ), sq (fun a => ∑ b, m x a b * w b) ≤ limit z ^ 2 * sq w := by
    intro x w
    have := sharp_norm (m x) (hm x) (h1 x) (by simpa using hz) w
    simpa using this
  have l0 := limit_pos z hz
  have hc : t ^ 2 * limit z ^ 2 < 1 := by
    have h0 : 0 ≤ t * limit z := mul_nonneg t0 l0.le
    nlinarith
  exact det_ne_zero _ _ _ hc (bonds_keep p s hs) (atoms_bound m _ key (sq_nonneg _) r t hr t0)

/-- six bonds at every atom, as in the cubic lattice: no zero for `tanh K < 1 / (1 + 2 √2) = 0.2612…` -/
theorem six_sharp (m : V → Fin 6 → Fin 6 → ℂ) (hm : ∀ x a b, m x b a = -m x a b) (h1 : ∀ x a b, ‖m x a b‖ ≤ 1)
    (r : V × Fin 6 → ℂ) (t : ℝ) (hr : ∀ i, ‖r i‖ ^ 2 ≤ t) (t0 : 0 ≤ t) (ht : t < 1 / (1 + 2 * √2))
    (p : Equiv.Perm (V × Fin 6)) (s : V × Fin 6 → ℂ) (hs : ∀ i, ‖s i‖ = 1) : (atoms m r + bonds p s).det ≠ 0 := by
  refine free_twin_no_zero_sharp m hm h1 r t hr t0 (by norm_num) ?_ p s hs
  rw [limit_six]
  have : 0 < 1 + 2 * √2 := by positivity
  rwa [lt_div_iff₀ this] at ht
end Networks

/-! ### The limit is reached -/

/-- half of the square root of two -/
def q : ℂ := ((√2 / 2 : ℝ) : ℂ)
theorem q_sq : q * q = 1 / 2 := by
  unfold q; rw [← Complex.ofReal_mul]
  have : √2 / 2 * (√2 / 2) = 1 / 2 := by have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num); nlinarith
  rw [this]; push_cast; ring

/-- The solvable neighbour: the fermion points along the bonds. The ends `+x -x +y -y +z -z` are `0 1 2 3 4 5`. -/
def octa : Fin 6 → Fin 6 → ℂ := ![
  ![0, -1, -(1 + Complex.I) * q, -(1 + Complex.I) * q, -1, -1],
  ![1, 0, (1 - Complex.I) * q, -(1 - Complex.I) * q, 1, -1],
  ![(1 + Complex.I) * q, -(1 - Complex.I) * q, 0, -1, Complex.I, -1],
  ![(1 + Complex.I) * q, (1 - Complex.I) * q, 1, 0, 1, -Complex.I],
  ![1, -1, -Complex.I, -1, 0, -1],
  ![1, 1, 1, Complex.I, 1, 0]]

theorem octa_antisymm : ∀ a b, octa b a = -octa a b := by
  intro a b
  fin_cases a <;> fin_cases b <;> simp [octa] <;> ring

theorem octa_size : ∀ a b, ‖octa a b‖ ≤ 1 := by
  have hq : ‖q‖ = √2 / 2 := by unfold q; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have s2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h1 : ‖(1 + Complex.I : ℂ)‖ = √2 := by
    rw [Complex.norm_def, Complex.normSq_apply]; norm_num
  have h2 : ‖(1 - Complex.I : ℂ)‖ = √2 := by
    rw [Complex.norm_def, Complex.normSq_apply]; norm_num
  have h3 : √2 * (√2 / 2) = 1 := by nlinarith
  have h4 : ‖(-Complex.I + -1 : ℂ)‖ = √2 := by rw [show (-Complex.I + -1 : ℂ) = -(1 + Complex.I) by ring, norm_neg, h1]
  have h5 : ‖(Complex.I - 1 : ℂ)‖ = √2 := by rw [show (Complex.I - 1 : ℂ) = -(1 - Complex.I) by ring, norm_neg, h2]
  intro a b
  fin_cases a <;> fin_cases b <;> simp [octa, hq, h1, h2, h3, h4, h5]

/-- the wave that costs nothing: the same at every atom -/
def still : Fin 6 → ℂ := ![q, -q, Complex.I * q, -q, 0, -1]

/-- the sign of a bond, seen from its two ends -/
def side : Fin 6 → ℂ := ![1, -1, 1, -1, 1, -1]

theorem octa_still : ∀ a, ∑ b, octa a b * still b = -((1 + 2 * √2 : ℝ) : ℂ) * (side a * still (opp a)) := by
  have hq := q_sq
  have hs : ((√2 : ℝ) : ℂ) = 2 * q := by unfold q; push_cast; ring
  have hI := Complex.I_mul_I
  intro a
  push_cast
  rw [hs]
  fin_cases a <;> simp [Fin.sum_univ_six, octa, still, side, opp] <;> ring_nf <;> simp only [pow_two, hq, hI] <;> ring_nf

/-- **The limit is reached.** `V` is the set of atoms and `τ a x` the atom that one finds from `x` along the end `a`. The bond joins the end `a` of `x` to the
opposite end of `τ a x`. With the weights of the octahedron and `tanh K = 1 / (1 + 2 √2)` on every bond the determinant is zero. -/
theorem limit_is_reached {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (τ : Fin 6 → V → V)
    (p : Equiv.Perm (V × Fin 6)) (hp : ∀ x a, p (x, a) = (τ a x, opp a)) (r : ℂ) (hr : r * r = ((1 / (1 + 2 * √2) : ℝ) : ℂ)) :
    (atoms (fun _ : V => octa) (fun _ => r) + bonds p fun i => side i.2).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun i => still i.2, ?_, ?_⟩
  · intro h
    have := congrFun h (Classical.arbitrary V, 5)
    simp [still] at this
  · have B0 : (1 + 2 * √2 : ℝ) ≠ 0 := by positivity
    funext ⟨x, a⟩
    rw [Matrix.add_mulVec, Pi.add_apply, atoms_mulVec]
    have e : (bonds p (fun i : V × Fin 6 => side i.2) *ᵥ fun i => still i.2) (x, a) = side a * still (opp a) := by
      simp [bonds, Matrix.mulVec, dotProduct, hp]
    have e2 : ∑ b, octa a b * (r * still b) = r * ∑ b, octa a b * still b := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    rw [e, e2, octa_still, ← mul_assoc, hr]
    have h1 : ((1 / (1 + 2 * √2) : ℝ) : ℂ) * ((1 + 2 * √2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, one_div, inv_mul_cancel₀ B0, Complex.ofReal_one]
    simp only [Pi.zero_apply]
    linear_combination (-(side a * still (opp a))) * h1

/-- the six steps in a box with periodic ends -/
def stepBox (L₁ L₂ L₃ : ℕ) : Fin 6 → ZMod L₁ × ZMod L₂ × ZMod L₃ → ZMod L₁ × ZMod L₂ × ZMod L₃ := ![
  fun x => (x.1 + 1, x.2.1, x.2.2), fun x => (x.1 - 1, x.2.1, x.2.2), fun x => (x.1, x.2.1 + 1, x.2.2),
  fun x => (x.1, x.2.1 - 1, x.2.2), fun x => (x.1, x.2.1, x.2.2 + 1), fun x => (x.1, x.2.1, x.2.2 - 1)]

/-- the bonds of the box: the end `a` of `x` meets the opposite end of the next atom -/
def bondBox (L₁ L₂ L₃ : ℕ) : Equiv.Perm ((ZMod L₁ × ZMod L₂ × ZMod L₃) × Fin 6) where
  toFun i := (stepBox L₁ L₂ L₃ i.2 i.1, opp i.2)
  invFun i := (stepBox L₁ L₂ L₃ i.2 i.1, opp i.2)
  left_inv := by rintro ⟨⟨x, y, z⟩, a⟩; fin_cases a <;> simp [stepBox, opp]
  right_inv := by rintro ⟨⟨x, y, z⟩, a⟩; fin_cases a <;> simp [stepBox, opp]

/-- the cubic lattice, a box of any size with periodic ends: the solvable neighbour becomes critical exactly at `tanh K = 1 / (1 + 2 √2)` -/
theorem cubic_box (L₁ L₂ L₃ : ℕ) [NeZero L₁] [NeZero L₂] [NeZero L₃] :
    (atoms (fun _ : ZMod L₁ × ZMod L₂ × ZMod L₃ => octa) (fun _ => ((√(1 / (1 + 2 * √2)) : ℝ) : ℂ)) + bonds (bondBox L₁ L₂ L₃) fun i => side i.2).det = 0 := by
  refine limit_is_reached (stepBox L₁ L₂ L₃) (bondBox L₁ L₂ L₃) (fun _ _ => rfl) _ ?_
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]

/-! ### The weights of four and of six ends -/
/-- the weight of an atom where four ends meet, and of one where all six are used: Pfaffians of the pair weights -/
def four (w : Fin 6 → Fin 6 → ℂ) (a b c d : Fin 6) : ℂ := w a b * w c d - w a c * w b d + w a d * w b c
def six (w : Fin 6 → Fin 6 → ℂ) : ℂ :=
  w 0 1 * four w 2 3 4 5 - w 0 2 * four w 1 3 4 5 + w 0 3 * four w 1 2 4 5 - w 0 4 * four w 1 2 3 5 + w 0 5 * four w 1 2 3 4

theorem small (z : ℂ) (h : z.re * z.re + z.im * z.im ≤ 1) : ‖z‖ ≤ 1 := by
  have : ‖z‖ ^ 2 ≤ 1 := by rw [Complex.sq_norm, Complex.normSq_apply]; exact h
  nlinarith [norm_nonneg z]

theorem powers : √2 ^ 2 = 2 ∧ √2 ^ 3 = 2 * √2 ∧ √2 ^ 4 = 4 := by
  have h : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨h, by rw [pow_succ, h], ?_⟩
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h]; norm_num

/-- any four ends: the weight is at most one in size -/
theorem octa_four (a b c d : Fin 6) (h1 : a < b) (h2 : b < c) (h3 : c < d) : ‖four octa a b c d‖ ≤ 1 := by
  have key : ∀ a b c d : Fin 6, a < b → b < c → c < d → (a, b, c, d) ∈ ([(0, 1, 2, 3), (0, 1, 2, 4), (0, 1, 2, 5), (0, 1, 3, 4), (0, 1, 3, 5), (0, 1, 4, 5),
    (0, 2, 3, 4), (0, 2, 3, 5), (0, 2, 4, 5), (0, 3, 4, 5), (1, 2, 3, 4), (1, 2, 3, 5), (1, 2, 4, 5), (1, 3, 4, 5), (2, 3, 4, 5)] : List (Fin 6 × Fin 6 × Fin 6 × Fin 6)) := by decide
  obtain ⟨p2, p3, p4⟩ := powers
  have s1 : 1 ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  have := key a b c d h1 h2 h3
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  refine small _ ?_
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl, rfl, rfl⟩ := h <;>
    simp [four, octa, q] <;> ring_nf <;> simp only [p2, p4] <;> linarith

/-- all six ends: the weight is `4 √2 - 5 = 0.6568…` in size, so at most one -/
theorem octa_six : ‖six octa‖ ≤ 1 := by
  obtain ⟨p2, p3, p4⟩ := powers
  have s1 : (7 / 5 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  refine small _ ?_
  simp [six, four, octa, q]
  ring_nf
  rw [p2, p3, p4]
  linarith
end FreeTwin
#print axioms FreeTwin.sharp_norm
#print axioms FreeTwin.free_twin_no_zero_sharp
#print axioms FreeTwin.six_sharp
#print axioms FreeTwin.limit_is_reached
#print axioms FreeTwin.cubic_box
#print axioms FreeTwin.octa_four
#print axioms FreeTwin.octa_six
