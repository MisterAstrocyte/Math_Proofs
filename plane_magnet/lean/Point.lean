import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
/-! The algebraic step from an island to a point for the magnet of the plane.
The polynomials are the Gram determinants computed exactly by gram.py. -/

/-- vacuum, level 6 -/
noncomputable def vac6 (c : ℝ) : ℝ := 3/4 * c^4 * (2*c-1) * (7*c+68) * (5*c+22)^2
/-- vacuum, level 12 -/
noncomputable def vac12 (c : ℝ) : ℝ := 1749600 * c^21 * (10*c-7) * (13*c+350) * (7*c+25) * (11*c+232)^2 * (3*c+46)^4 * (5*c+3)^5 * (7*c+68)^8 * (2*c-1)^10 * (5*c+22)^15
/-- a primary of weight h at c = 1/2, levels 2, 3, 4 -/
noncomputable def g2 (h : ℝ) : ℝ := h * (16*h-1) * (2*h-1)
noncomputable def g3 (h : ℝ) : ℝ := 12 * h^2 * (3*h-5) * (16*h-1) * (2*h-1)^2
noncomputable def g4 (h : ℝ) : ℝ := 12 * h^3 * (16*h-21) * (2*h-7) * (3*h-5) * (2*h-1)^3 * (16*h-1)^3

theorem vac6_neg {c : ℝ} (h0 : 0 < c) (h1 : c < 1/2) : vac6 c < 0 := by
  have a : 0 < 1 - 2*c := by linarith
  have p : 0 < 3/4 * c^4 * (1-2*c) * (7*c+68) * (5*c+22)^2 := by positivity
  unfold vac6; nlinarith [p]

theorem vac12_neg {c : ℝ} (h0 : 1/2 < c) (h1 : c < 7/10) : vac12 c < 0 := by
  have hc : 0 < c := by linarith
  have a : 0 < 7 - 10*c := by linarith
  have b : 0 < 2*c - 1 := by linarith
  have p : 0 < 1749600 * c^21 * (7-10*c) * (13*c+350) * (7*c+25) * (11*c+232)^2 * (3*c+46)^4 * (5*c+3)^5 * (7*c+68)^8 * (2*c-1)^10 * (5*c+22)^15 := by positivity
  have e : vac12 c = -(1749600 * c^21 * (7-10*c) * (13*c+350) * (7*c+25) * (11*c+232)^2 * (3*c+46)^4 * (5*c+3)^5 * (7*c+68)^8 * (2*c-1)^10 * (5*c+22)^15) := by unfold vac12; ring
  rw [e]; linarith

theorem g2_neg {h : ℝ} (h0 : 1/16 < h) (h1 : h < 1/2) : g2 h < 0 := by
  have a : 0 < 16*h-1 := by linarith
  have b : 0 < 1-2*h := by linarith
  have c : 0 < h := by linarith
  have p : 0 < h * (16*h-1) * (1-2*h) := by positivity
  have e : g2 h = -(h * (16*h-1) * (1-2*h)) := by unfold g2; ring
  rw [e]; linarith

theorem g3_neg {h : ℝ} (h0 : 1/2 < h) (h1 : h < 5/3) : g3 h < 0 := by
  have a : 0 < 16*h-1 := by linarith
  have b : 0 < 2*h-1 := by linarith
  have c : 0 < h := by linarith
  have d : 0 < 5-3*h := by linarith
  have p : 0 < 12 * h^2 * (5-3*h) * (16*h-1) * (2*h-1)^2 := by positivity
  have e : g3 h = -(12 * h^2 * (5-3*h) * (16*h-1) * (2*h-1)^2) := by unfold g3; ring
  rw [e]; linarith

theorem g4_neg {h : ℝ} (h0 : 0 < h) (h1 : h < 1/16) : g4 h < 0 := by
  have a : 0 < 1-16*h := by linarith
  have b : 0 < 1-2*h := by linarith
  have d : 0 < 5-3*h := by linarith
  have f : 0 < 21-16*h := by linarith
  have g : 0 < 7-2*h := by linarith
  have p : 0 < 12 * h^3 * (21-16*h) * (7-2*h) * (5-3*h) * (1-2*h)^3 * (1-16*h)^3 := by positivity
  have e : g4 h = -(12 * h^3 * (21-16*h) * (7-2*h) * (5-3*h) * (1-2*h)^3 * (1-16*h)^3) := by unfold g4; ring
  rw [e]; linarith

/-- From the island to the point: if crossing gives c < 7/10 and no Gram determinant is negative, then c = 1/2, h_sigma = 1/16, h_epsilon = 1/2. -/
theorem island_to_point {c h k : ℝ} (hc : 0 < c) (hc' : c < 7/10) (d6 : 0 ≤ vac6 c) (d12 : 0 ≤ vac12 c)
    (hh : 0 < h) (hh' : h < 1/2) (s2 : c = 1/2 → 0 ≤ g2 h) (s4 : c = 1/2 → 0 ≤ g4 h)
    (hk : 1/16 < k) (hk' : k < 5/3) (e2 : c = 1/2 → 0 ≤ g2 k) (e3 : c = 1/2 → 0 ≤ g3 k) :
    c = 1/2 ∧ h = 1/16 ∧ k = 1/2 := by
  have C : c = 1/2 := by
    rcases lt_trichotomy c (1/2) with a | a | a
    · exact absurd d6 (not_le.mpr (vac6_neg hc a))
    · exact a
    · exact absurd d12 (not_le.mpr (vac12_neg a hc'))
  refine ⟨C, ?_, ?_⟩
  · rcases lt_trichotomy h (1/16) with a | a | a
    · exact absurd (s4 C) (not_le.mpr (g4_neg hh a))
    · exact a
    · exact absurd (s2 C) (not_le.mpr (g2_neg a hh'))
  · rcases lt_trichotomy k (1/2) with a | a | a
    · exact absurd (e2 C) (not_le.mpr (g2_neg hk a))
    · exact a
    · exact absurd (e3 C) (not_le.mpr (g3_neg a hk'))

/-- one of the two central charges is below 7/10 if their harmonic mean is -/
theorem one_is_small {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (h : 20/7 < 1/c + 1/d) : c < 7/10 ∨ d < 7/10 := by
  by_contra H
  push_neg at H
  obtain ⟨a, b⟩ := H
  have x : 1/c ≤ 10/7 := by rw [div_le_iff₀ hc]; linarith
  have y : 1/d ≤ 10/7 := by rw [div_le_iff₀ hd]; linarith
  linarith

/-- the function X = a f2/2 - 2 b f1 changes its sign under the crossing matrix (r*r = 2) -/
theorem crossing_sign (a b f g r : ℝ) (hr : r * r = 2) :
    ((a + 2*b)/r) * (r * (f - g/2)) / 2 - 2 * ((a/2 - b)/r) * ((f + g/2)/r) = -(a*g/2 - 2*b*f) := by
  have h0 : r ≠ 0 := by rintro rfl; norm_num at hr
  have h1 : ((a + 2*b)/r) * (r * (f - g/2)) = (a+2*b)*(f-g/2) := by field_simp
  have h2 : ((a/2 - b)/r) * ((f + g/2)/r) = (a/2-b)*(f+g/2)/2 := by
    rw [div_mul_div_comm, hr]
  rw [mul_assoc 2, h1, h2]; ring

/-- four spins on the edge of a planar graph: clusters give the Pfaffian -/
theorem edge_pfaffian {z z12 z34 z13 z24 z14 z23 p q r : ℝ} (h1 : z12*z34 = z*(p+q)) (h2 : z13*z24 = z*p) (h3 : z14*z23 = z*(p+r)) (h : p+q+r = 1) :
    z = z12*z34 - z13*z24 + z14*z23 := by
  rw [h1, h2, h3]; linear_combination -z*h

#print axioms island_to_point
#print axioms one_is_small
#print axioms crossing_sign
#print axioms edge_pfaffian
