import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push

/-! The doubling map of a hierarchical magnet, on polynomials: two exact identities.

`W N g` is the average of `g (z + Z)` over a standard normal `Z`, written as the sum of `g^(2j) / (2^j j!)`, `j < N`;
for `N > natDegree g` this is the complete sum.  `T s N f g` is the (bilinear) doubling map: multiply, shrink by `s`, average.
`shift_identity`: `2 T(f, f') = s⁻¹ (T(f,f))'`.   `tilt_identity`: `2 T(f, X f) = 2 s (X T(f,f) + (T(f,f))')`. -/

open Polynomial

namespace Twist
variable {R : Type*} [Field R]

noncomputable def W (N : ℕ) (g : R[X]) : R[X] :=
  ∑ j ∈ Finset.range N, C ((1 : R) / (2 ^ j * (j.factorial : R))) * derivative^[2 * j] g

noncomputable def T (s : R) (N : ℕ) (f g : R[X]) : R[X] := W N ((f * g).comp (C s * X))

theorem W_smul (N : ℕ) (a : R) (g : R[X]) : W N (C a * g) = C a * W N g := by
  unfold W
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iterate_derivative_C_mul]; ring

theorem W_deriv (N : ℕ) (g : R[X]) : derivative (W N g) = W N (derivative g) := by
  unfold W
  rw [derivative_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [derivative_C_mul, (Function.iterate_succ_apply' derivative (2 * j) g).symm.trans (Function.iterate_succ_apply derivative (2 * j) g)]

theorem iter_X_mul (k : ℕ) (g : R[X]) :
    derivative^[k + 1] (X * g) = X * derivative^[k + 1] g + C ((k : R) + 1) * derivative^[k] g := by
  induction k with
  | zero => simp [derivative_mul, add_comm]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [derivative_add, derivative_mul, derivative_X, derivative_C, Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one, C_add, C_1, derivative_one]
    ring

/-- Gaussian integration by parts. -/
theorem W_X [CharZero R] (N : ℕ) (g : R[X]) : W (N + 1) (X * g) = X * W (N + 1) g + derivative (W N g) := by
  unfold W
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun j => C ((1 : R) / (2 ^ j * (j.factorial : R))) * derivative^[2 * j] g),
    derivative_sum, mul_add, Finset.mul_sum]
  have h : ∀ j : ℕ, C ((1 : R) / (2 ^ (j + 1) * ((j + 1).factorial : R))) * derivative^[2 * (j + 1)] (X * g)
      = X * (C ((1 : R) / (2 ^ (j + 1) * ((j + 1).factorial : R))) * derivative^[2 * (j + 1)] g)
        + derivative (C ((1 : R) / (2 ^ j * (j.factorial : R))) * derivative^[2 * j] g) := by
    intro j
    have e : 2 * (j + 1) = (2 * j + 1) + 1 := by ring
    rw [e, iter_X_mul, derivative_C_mul, ← Function.iterate_succ_apply' derivative (2 * j) g]
    have c : (1 : R) / (2 ^ (j + 1) * ((j + 1).factorial : R)) * (((2 * j + 1 : ℕ) : R) + 1) = 1 / (2 ^ j * (j.factorial : R)) := by
      have h1 : (j.factorial : R) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
      have h2 : ((j : R) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
      rw [Nat.factorial_succ]; push_cast; field_simp; ring
    rw [← c, C_mul]; ring
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib]
  simp; ring

/-- A shift of the spins, for every polynomial `f`: the derivative of the doubled magnet. -/
theorem shift_identity (s : R) (N : ℕ) (f : R[X]) :
    C s * (2 * T s N f (derivative f)) = derivative (T s N f f) := by
  unfold T
  rw [W_deriv, derivative_comp]
  have h : (derivative (C s * X : R[X])) * ((derivative (f * f)).comp (C s * X)) = C (2 * s) * ((f * derivative f).comp (C s * X)) := by
    rw [derivative_C_mul, derivative_X, derivative_mul]
    simp only [add_comp, mul_comp, C_mul, mul_one]
    rw [show (C (2 : R)) = (2 : R[X]) from rfl]; ring
  rw [h, W_smul, C_mul, show (C (2 : R)) = (2 : R[X]) from rfl]; ring

/-- A field on the spins, for every polynomial `f`. -/
theorem tilt_identity [CharZero R] (s : R) (N : ℕ) (f : R[X]) :
    2 * T s (N + 1) f (X * f) = C (2 * s) * (X * T s (N + 1) f f + derivative (T s N f f)) := by
  unfold T
  have h : (f * (X * f)).comp (C s * X) = C s * (X * (f * f).comp (C s * X)) := by
    simp only [mul_comp, X_comp]; ring
  rw [h, W_smul, W_X, C_mul, show (C (2 : R)) = (2 : R[X]) from rfl]; ring

/-- For `2 N > natDegree g` the sum is complete: more terms change nothing. -/
theorem W_complete (N : ℕ) (g : R[X]) (h : g.natDegree < 2 * N) : W (N + 1) g = W N g := by
  unfold W
  rw [Finset.sum_range_succ, iterate_derivative_eq_zero h]; simp

end Twist

#print axioms Twist.shift_identity
#print axioms Twist.tilt_identity
#print axioms Twist.W_complete
