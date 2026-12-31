/-
Steps of the paper "Is there no exact number of the critical Ising magnet?"
(Dang Van Viet, 31 December 2026; made with Claude, an AI model by Anthropic).  Lean 4.33 with Mathlib.

From one plane to the edge (Theorem 5).  d = K_* - K_c(u) or a smaller distance.
1. `leave_planes`      X <= c + 2 c t X and 2 c t < 1 give X <= c/(1 - 2 c t).
2. `upper_side`        1 <= 2 chi u and chi <= 7 d^(-7/4) give d <= 5 u^(4/7).
3. `cold`              L^4 D <= L^3/(2 sqrt(u K)) gives u <= 1/(4 K L^2 D^2).
4. `lower_side`        if every d <= 1/100 with 2700 d^(3/2) < u is a proved distance, then u^(2/3)/200 is one.

From the edge to the equations (Corollary 6 and Theorem 7).  f(u) stands for K_* - K_c(u).
5. `no_derivative`     a u^(2/3) <= f(u) makes f(u)/u tend to infinity: no derivative at the edge.
6. `power_window`      a u^alpha <= f(u) <= b u^beta along any sequence u -> 0: if f(u)/u^r has a limit c with c ≠ 0, then beta <= r <= alpha.
7. `order_three`       with the two sides of Theorem 5 and r = p/q: q >= 3.   So the zero of the equation has at least the order 3.
8. `order_seven`       with the exact power 4/7 of Theorem 7: 7 divides q.
9. `no_square_root`    r = j/2 is impossible.

What digits can show (Proposition 4(c)).
10. `printed`          the program X_M prints one real number: all its fractions fit within 2^-n.

Lean has not checked the one-plane lemma, the inequalities of statistical mechanics, the theorem of Puiseux or the proof of Theorem 7.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open Filter Topology

namespace Edge

theorem leave_planes (X c t : ℝ) (h : X ≤ c + 2 * c * t * X) (ht : 2 * c * t < 1) : X ≤ c / (1 - 2 * c * t) := by
  have h0 : 0 < 1 - 2 * c * t := by linarith
  rw [le_div_iff₀ h0]; nlinarith

theorem upper_side (d u chi : ℝ) (hd : 0 < d) (hu : 0 < u) (h1 : 1 ≤ 2 * chi * u)
    (h2 : chi ≤ 7 * d ^ (-(7 / 4) : ℝ)) : d ≤ 5 * u ^ (4 / 7 : ℝ) := by
  have hp : 0 < d ^ (7 / 4 : ℝ) := Real.rpow_pos_of_pos hd _
  have h3 : d ^ (7 / 4 : ℝ) ≤ 14 * u := by
    rw [Real.rpow_neg hd.le] at h2
    have h4 : 1 ≤ 2 * (7 * (d ^ (7 / 4 : ℝ))⁻¹) * u := by nlinarith
    have h5 : 2 * (7 * (d ^ (7 / 4 : ℝ))⁻¹) * u = 14 * u / d ^ (7 / 4 : ℝ) := by field_simp; norm_num
    rw [h5, le_div_iff₀ hp, one_mul] at h4
    exact h4
  have h6 : (d ^ (7 / 4 : ℝ)) ^ (4 / 7 : ℝ) = d := by
    rw [← Real.rpow_mul hd.le]; norm_num
  have h7 : (14 : ℝ) ^ (4 / 7 : ℝ) ≤ 5 := by
    have h8 : ((5 : ℝ) ^ (7 : ℕ)) ^ (1 / 7 : ℝ) = 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h9 : (14 : ℝ) ^ (4 / 7 : ℝ) = ((14 : ℝ) ^ (4 : ℕ)) ^ (1 / 7 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h9, ← h8]
    exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  calc d = (d ^ (7 / 4 : ℝ)) ^ (4 / 7 : ℝ) := h6.symm
    _ ≤ (14 * u) ^ (4 / 7 : ℝ) := Real.rpow_le_rpow hp.le h3 (by norm_num)
    _ = 14 ^ (4 / 7 : ℝ) * u ^ (4 / 7 : ℝ) := Real.mul_rpow (by norm_num) hu.le
    _ ≤ 5 * u ^ (4 / 7 : ℝ) := mul_le_mul_of_nonneg_right h7 (Real.rpow_nonneg hu.le _)

theorem cold (u K L D : ℝ) (hu : 0 < u) (hK : 0 < K) (hL : 0 < L) (hD : 0 < D)
    (h : L ^ 4 * D ≤ L ^ 3 / (2 * Real.sqrt (u * K))) : u ≤ 1 / (4 * K * L ^ 2 * D ^ 2) := by
  have hs : 0 < Real.sqrt (u * K) := Real.sqrt_pos.mpr (mul_pos hu hK)
  have hsq : Real.sqrt (u * K) ^ 2 = u * K := Real.sq_sqrt (mul_pos hu hK).le
  set s := Real.sqrt (u * K) with hsdef
  rw [le_div_iff₀ (by positivity)] at h
  have h3 : 0 < L ^ 3 := by positivity
  have h1 : 2 * L * D * s ≤ 1 := by
    have : L ^ 3 * (2 * L * D * s) ≤ L ^ 3 * 1 := by nlinarith
    exact le_of_mul_le_mul_left this h3
  have h2 : (2 * L * D * s) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ 2 * L * D * s := by positivity
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  have e : (2 * L * D * s) ^ 2 = u * (4 * K * L ^ 2 * D ^ 2) := by
    calc (2 * L * D * s) ^ 2 = 4 * L ^ 2 * D ^ 2 * s ^ 2 := by ring
      _ = u * (4 * K * L ^ 2 * D ^ 2) := by rw [hsq]; ring
  linarith

theorem lower_side (u D : ℝ) (hu : 0 < u) (hu1 : u ≤ 1)
    (h : ∀ d : ℝ, 0 < d → d ≤ 1 / 100 → 2700 * d ^ (3 / 2 : ℝ) < u → d ≤ D) : u ^ (2 / 3 : ℝ) / 200 ≤ D := by
  have hp : 0 < u ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hu _
  have hle : u ^ (2 / 3 : ℝ) ≤ 1 := Real.rpow_le_one hu.le hu1 (by norm_num)
  refine h _ (by positivity) (by linarith) ?_
  have h1 : (u ^ (2 / 3 : ℝ) / 200) ^ (3 / 2 : ℝ) = u / 200 ^ (3 / 2 : ℝ) := by
    rw [Real.div_rpow hp.le (by norm_num), ← Real.rpow_mul hu.le]; norm_num
  have h2 : (2700 : ℝ) < 200 ^ (3 / 2 : ℝ) := by
    have h3 : ((2700 : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = 2700 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h4 : (200 : ℝ) ^ (3 / 2 : ℝ) = ((200 : ℝ) ^ (3 : ℕ)) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h4, ← h3]
    exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  have h5 : (0 : ℝ) < 200 ^ (3 / 2 : ℝ) := by positivity
  rw [h1, mul_div_assoc', div_lt_iff₀ h5]
  nlinarith

theorem near_zero : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u ∧ u ≤ 1 := by
  have h : Set.Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT (by norm_num)
  exact h

theorem no_derivative (f : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (h : ∀ u : ℝ, 0 < u → u ≤ 1 → a * u ^ (2 / 3 : ℝ) ≤ f u) :
    Tendsto (fun u => f u / u) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun u : ℝ => a * u ^ (-(1 / 3) : ℝ)) (𝓝[>] 0) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by norm_num)).const_mul_atTop ha
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [near_zero] with u hu
  have h2 := h u hu.1 hu.2
  rw [le_div_iff₀ hu.1]
  have h3 : u ^ (-(1 / 3) : ℝ) * u = u ^ (2 / 3 : ℝ) := by
    calc u ^ (-(1 / 3) : ℝ) * u = u ^ (-(1 / 3) : ℝ) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = u ^ (-(1 / 3) + 1 : ℝ) := (Real.rpow_add hu.1 _ _).symm
      _ = u ^ (2 / 3 : ℝ) := by norm_num
  calc a * u ^ (-(1 / 3) : ℝ) * u = a * (u ^ (-(1 / 3) : ℝ) * u) := by ring
    _ = a * u ^ (2 / 3 : ℝ) := by rw [h3]
    _ ≤ f u := h2

theorem power_window (f : ℝ → ℝ) (l : Filter ℝ) [l.NeBot] (hl : l ≤ 𝓝[>] 0) (a b α β c r : ℝ) (ha : 0 < a)
    (h1 : ∀ᶠ u in l, a * u ^ α ≤ f u) (h2 : ∀ᶠ u in l, f u ≤ b * u ^ β) (hc : c ≠ 0)
    (hlim : Tendsto (fun u => f u / u ^ r) l (𝓝 c)) : β ≤ r ∧ r ≤ α := by
  have hpos : ∀ᶠ u : ℝ in l, 0 < u := (near_zero.filter_mono hl).mono fun u hu => hu.1
  constructor
  · by_contra hlt
    push Not at hlt
    have hs : 0 < β - r := by linarith
    have hz : Tendsto (fun u : ℝ => b * u ^ (β - r)) l (𝓝 0) := by
      have h0 : Tendsto (fun u : ℝ => u ^ (β - r)) (𝓝 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const (0 : ℝ) (β - r) (Or.inr hs.le)).tendsto
        rwa [Real.zero_rpow hs.ne'] at this
      have h0' : Tendsto (fun u : ℝ => u ^ (β - r)) l (𝓝 0) := h0.mono_left (hl.trans nhdsWithin_le_nhds)
      simpa using h0'.const_mul b
    have hsq : Tendsto (fun u => f u / u ^ r) l (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz ?_ ?_
      · filter_upwards [h1, hpos] with u hu hp
        have : 0 < a * u ^ α := mul_pos ha (Real.rpow_pos_of_pos hp _)
        exact div_nonneg (by linarith) (Real.rpow_nonneg hp.le _)
      · filter_upwards [h2, hpos] with u hu hp
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hp _), mul_assoc, ← Real.rpow_add hp]
        simpa using hu
    exact hc (tendsto_nhds_unique hlim hsq)
  · by_contra hlt
    push Not at hlt
    have hs : α - r < 0 := by linarith
    have hi : Tendsto (fun u : ℝ => a * u ^ (α - r)) l atTop :=
      ((tendsto_rpow_neg_nhdsGT_zero hs).const_mul_atTop ha).mono_left hl
    have hi' : Tendsto (fun u => f u / u ^ r) l atTop := by
      refine tendsto_atTop_mono' _ ?_ hi
      filter_upwards [h1, hpos] with u hu hp
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hp _), mul_assoc, ← Real.rpow_add hp]
      simpa using hu
    exact not_tendsto_nhds_of_tendsto_atTop hi' c hlim

/-- a fraction between 4/7 and 2/3 has a denominator of at least 3 -/
theorem window_three (p q : ℕ) (hq : 0 < q) (h1 : 4 * q ≤ 7 * p) (h2 : 3 * p ≤ 2 * q) : 3 ≤ q := by
  by_contra hlt
  have hq2 : q = 1 ∨ q = 2 := by omega
  rcases hq2 with rfl | rfl <;> omega

theorem order_three (f : ℝ → ℝ) (l : Filter ℝ) [l.NeBot] (hl : l ≤ 𝓝[>] 0)
    (h1 : ∀ᶠ u in l, 1 / 200 * u ^ (2 / 3 : ℝ) ≤ f u) (h2 : ∀ᶠ u in l, f u ≤ 5 * u ^ (4 / 7 : ℝ))
    (c : ℝ) (hc : c ≠ 0) (p q : ℕ) (hq : 0 < q) (hlim : Tendsto (fun u => f u / u ^ ((p : ℝ) / q)) l (𝓝 c)) : 3 ≤ q := by
  obtain ⟨h3, h4⟩ := power_window f l hl (1 / 200) 5 (2 / 3) (4 / 7) c _ (by norm_num) h1 h2 hc hlim
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [le_div_iff₀ hq'] at h3
  rw [div_le_iff₀ hq'] at h4
  refine window_three p q hq ?_ ?_
  · have : (4 * q : ℝ) ≤ 7 * p := by linarith
    exact_mod_cast this
  · have : (3 * p : ℝ) ≤ 2 * q := by linarith
    exact_mod_cast this

theorem order_seven (f : ℝ → ℝ) (l : Filter ℝ) [l.NeBot] (hl : l ≤ 𝓝[>] 0) (a b : ℝ) (ha : 0 < a)
    (h1 : ∀ᶠ u in l, a * u ^ (4 / 7 : ℝ) ≤ f u) (h2 : ∀ᶠ u in l, f u ≤ b * u ^ (4 / 7 : ℝ))
    (c : ℝ) (hc : c ≠ 0) (p q : ℕ) (hq : 0 < q) (hlim : Tendsto (fun u => f u / u ^ ((p : ℝ) / q)) l (𝓝 c)) : 7 ∣ q := by
  obtain ⟨h3, h4⟩ := power_window f l hl a b (4 / 7) (4 / 7) c _ ha h1 h2 hc hlim
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h5 : (p : ℝ) / q = 4 / 7 := le_antisymm h4 h3
  rw [div_eq_div_iff hq'.ne' (by norm_num)] at h5
  have h6 : p * 7 = 4 * q := by exact_mod_cast h5
  omega

theorem no_square_root (f : ℝ → ℝ) (l : Filter ℝ) [l.NeBot] (hl : l ≤ 𝓝[>] 0)
    (h1 : ∀ᶠ u in l, 1 / 200 * u ^ (2 / 3 : ℝ) ≤ f u) (h2 : ∀ᶠ u in l, f u ≤ 5 * u ^ (4 / 7 : ℝ))
    (c : ℝ) (hc : c ≠ 0) (j : ℕ) : ¬ Tendsto (fun u => f u / u ^ ((j : ℝ) / 2)) l (𝓝 c) := by
  intro hlim
  have h := order_three f l hl h1 h2 c hc j 2 (by norm_num) (by exact_mod_cast hlim)
  omega

/-- The program `X_M` of Proposition 4(c): if `M` stops after `h` steps, the fraction printed for `n < h` is still within `2^-n` of the final one. -/
theorem printed (y : ℝ) (a : ℕ → ℚ) (ha : ∀ n, |(a n : ℝ) - y| ≤ (1 / 2 : ℝ) ^ n) (n h : ℕ) (hn : n < h) :
    |(a (n + 1) : ℝ) - a h| ≤ (1 / 2 : ℝ) ^ n := by
  have h1 := ha (n + 1)
  have h2 := ha h
  have h3 : (1 / 2 : ℝ) ^ h ≤ (1 / 2 : ℝ) ^ (n + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have h4 : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n / 2 := by rw [pow_succ]; ring
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Edge

#print axioms Edge.leave_planes
#print axioms Edge.upper_side
#print axioms Edge.cold
#print axioms Edge.lower_side
#print axioms Edge.no_derivative
#print axioms Edge.power_window
#print axioms Edge.order_three
#print axioms Edge.order_seven
#print axioms Edge.no_square_root
#print axioms Edge.printed
