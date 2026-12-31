/-
  The magnet and its twin with a smooth symmetry. A complete proof for Lean 4 (checked with version 4.33.0), without Mathlib.
  27 December 2026. Companion file: TwinHaar.lean, which puts in the group SO(k) with Haar's measure and real couplings.

  THE GAUGE THEORY
    A lattice (`Lattice`) is a finite list of points and a finite list of bonds. On every point there are k two-component fields ψ^a (anticommuting
    numbers) with the mass term M ψ₁ψ₂, on every bond a k × k matrix O with determinant one and the hopping term Σ_ab ξ_a O_ab η_b. Here ξ_a is
    a combination of ψ₁, ψ₂ at the first end of the bond and η_b one at the second end. `Zgauge` is the average over all matrices O (`Gauge`)
    of the integral over all fields (`Berezin`, built from nothing in part B). There is no other term for O: the gauge coupling is infinite.

  WHAT IS PROVED
    `every_network`      Every finite network of atoms, every coupling on every bond, every even number k of colours: on the network of rings `dec`
                         the gauge theory is exactly the magnet. The same for products of spins: a spin is all k colours together at one point.
    `one_point_each`     Networks with two kinds of atoms and at most three bonds at each atom need no rings.
    `cubic_plane_box`    The cubic magnet on a periodic box of any size with four points for each atom and three directions in a plane, for every even k.
    `cubic_twin_box`     The same with the directions of a tetrahedron. Then k has to be a multiple of 6.
    `six_is_needed`      A ring of four points shows that 6 is needed for the tetrahedron.
    `twin_general`, `spins_are_baryons`   the common core: any lattice with at most three bonds at a point.
    `odd_is_free`        With an odd number of colours the gauge theory is one free fermion.
    `gauge_expansion`    The exact expansion in sets of bonds on any lattice, for even k.
    `correlation`        Spin correlations also as ratios of partition functions.

  WHAT IS NOT PROVED HERE
    That the same gauge theory at weak coupling, in the continuum, has the same critical point. That is still a conjecture.

  To check it yourself:  lean Twin.lean      The last lines print the axioms that were used.
-/
open Lean.Grind
set_option linter.unusedSectionVars false
/-
The twin with a smooth symmetry, checked by Lean's kernel. Part A: lists, reorderings, and the integral over
anticommuting numbers (Berezin), built explicitly. Only Lean's core library is used, no Mathlib.
-/
namespace Twin

/-! ### Sums and products along a list (the order matters: the ring need not be commutative) -/
section Lists
variable {α β : Type} {A : Type} [Ring A]

def sumL : List α → (α → A) → A
  | [], _ => 0
  | a :: l, f => f a + sumL l f
def prodL : List α → (α → A) → A
  | [], _ => 1
  | a :: l, f => f a * prodL l f

@[simp] theorem sumL_nil (f : α → A) : sumL [] f = 0 := rfl
@[simp] theorem sumL_cons (a : α) (l) (f : α → A) : sumL (a :: l) f = f a + sumL l f := rfl
@[simp] theorem prodL_nil (f : α → A) : prodL [] f = 1 := rfl
@[simp] theorem prodL_cons (a : α) (l) (f : α → A) : prodL (a :: l) f = f a * prodL l f := rfl

theorem sumL_congr {l : List α} {f g : α → A} (h : ∀ a ∈ l, f a = g a) : sumL l f = sumL l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sumL_cons]; rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]
theorem prodL_congr {l : List α} {f g : α → A} (h : ∀ a ∈ l, f a = g a) : prodL l f = prodL l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [prodL_cons]; rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]
theorem sumL_append (l m : List α) (f : α → A) : sumL (l ++ m) f = sumL l f + sumL m f := by
  induction l with
  | nil => simp; grind
  | cons a l ih => simp only [List.cons_append, sumL_cons, ih]; grind
theorem prodL_append (l m : List α) (f : α → A) : prodL (l ++ m) f = prodL l f * prodL m f := by
  induction l with
  | nil => simp; grind
  | cons a l ih => simp only [List.cons_append, prodL_cons, ih]; grind
theorem sumL_map (l : List α) (g : α → β) (f : β → A) : sumL (l.map g) f = sumL l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, sumL_cons, ih]
theorem prodL_map (l : List α) (g : α → β) (f : β → A) : prodL (l.map g) f = prodL l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, prodL_cons, ih]
theorem prodL_flatMap (l : List α) (g : α → List β) (f : β → A) :
    prodL (l.flatMap g) f = prodL l (fun a => prodL (g a) f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, prodL_append, prodL_cons, ih]
theorem mul_sumL (l : List α) (c : A) (f : α → A) : c * sumL l f = sumL l (fun a => c * f a) := by
  induction l with
  | nil => simp; grind
  | cons a l ih => simp only [sumL_cons, ← ih]; grind
theorem sumL_mul (l : List α) (c : A) (f : α → A) : sumL l f * c = sumL l (fun a => f a * c) := by
  induction l with
  | nil => simp; grind
  | cons a l ih => simp only [sumL_cons, ← ih]; grind
theorem sumL_add (l : List α) (f g : α → A) : sumL l (fun a => f a + g a) = sumL l f + sumL l g := by
  induction l with
  | nil => simp; grind
  | cons a l ih => simp only [sumL_cons, ih]; grind
theorem sumL_zero {l : List α} {f : α → A} (h : ∀ a ∈ l, f a = 0) : sumL l f = 0 := by
  rw [sumL_congr h]; clear h; induction l with
  | nil => rfl
  | cons a l ih => simp only [sumL_cons, ih]; grind

/-- all parts of a list -/
def subs : List α → List (List α)
  | [] => [[]]
  | a :: l => subs l ++ (subs l).map (a :: ·)

/-- multiplying out: a product of (1 + X) is the sum over all parts of the list -/
theorem prodL_one_add (l : List α) (X : α → A) :
    prodL l (fun a => 1 + X a) = sumL (subs l) (fun s => prodL s X) := by
  induction l with
  | nil => simp [subs]; grind
  | cons a l ih =>
    simp only [prodL_cons, subs, sumL_append, sumL_map, ← mul_sumL, ← ih]; grind

theorem mem_subs_sublist {l s : List α} (h : s ∈ subs l) : s.Sublist l := by
  induction l generalizing s with
  | nil => simp [subs] at h; subst h; exact List.Sublist.slnil
  | cons a l ih =>
    simp only [subs, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨t, ht, rfl⟩
    · exact (ih h).cons a
    · exact (ih ht).cons_cons a
end Lists

/-! ### Products in a commutative ring may be reordered -/
section Comm
variable {α : Type} {R : Type} [CommRing R]
theorem prodL_perm {l m : List α} (h : l.Perm m) (f : α → R) : prodL l f = prodL m f := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [prodL_cons, ih]
  | swap a b l => simp only [prodL_cons]; grind
  | trans _ _ h1 h2 => exact h1.trans h2
theorem prodL_mul (l : List α) (f g : α → R) : prodL l (fun a => f a * g a) = prodL l f * prodL l g := by
  induction l with
  | nil => simp; grind
  | cons a l ih => simp only [prodL_cons, ih]; grind
theorem sumL_perm {l m : List α} (h : l.Perm m) (f : α → R) : sumL l f = sumL m f := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [sumL_cons, ih]
  | swap a b l => simp only [sumL_cons]; grind
  | trans _ _ h1 h2 => exact h1.trans h2
theorem prodL_pow (l : List α) (f : α → R) (n : Nat) : prodL l (fun a => f a ^ n) = prodL l f ^ n := by
  induction l with
  | nil => simp only [prodL_nil]; induction n with
    | zero => grind
    | succ n ih => rw [Semiring.pow_succ, ← ih]; grind
  | cons a l ih =>
    simp only [prodL_cons, ih]; clear ih; induction n with
    | zero => grind
    | succ n ih => simp only [Semiring.pow_succ, ← ih]; grind
theorem prodL_const (l : List α) (c : R) : prodL l (fun _ => c) = c ^ l.length := by
  induction l with
  | nil => simp; grind
  | cons a l ih => simp only [prodL_cons, ih, List.length_cons, Semiring.pow_succ]; grind
theorem prodL_zero {l : List α} {f : α → R} {a : α} (ha : a ∈ l) (h : f a = 0) : prodL l f = 0 := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [prodL_cons]; rcases List.mem_cons.mp ha with rfl | hb
    · rw [h]; grind
    · rw [ih hb]; grind
end Comm

/-! ### Anticommuting families: a reordering gives one sign, the same for every family -/
def Anti {ι A : Type} [Ring A] (f : ι → A) : Prop := ∀ i j, f i * f j = -(f j * f i)
def sg {A : Type} [Ring A] (b : Bool) : A := if b then -1 else 1

theorem perm_sign {ι : Type} {l m : List ι} (h : l.Perm m) :
    ∃ b : Bool, ∀ (A : Type) [Ring A] (f : ι → A), Anti f → prodL l f = sg b * prodL m f := by
  induction h with
  | nil => exact ⟨false, fun A _ f _ => by simp [sg]; grind⟩
  | cons a _ ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨b, fun A _ f hf => ?_⟩
    simp only [prodL_cons, hb A f hf]; cases b <;> simp [sg] <;> grind
  | swap a b l =>
    refine ⟨true, fun A _ f hf => ?_⟩
    simp only [prodL_cons, sg, if_true]
    calc f b * (f a * prodL l f) = (f b * f a) * prodL l f := by grind
      _ = -(f a * f b) * prodL l f := by rw [hf b a]
      _ = -1 * (f a * (f b * prodL l f)) := by grind
  | trans _ _ h1 h2 =>
    obtain ⟨b, hb⟩ := h1; obtain ⟨c, hc⟩ := h2
    refine ⟨xor b c, fun A _ f hf => ?_⟩
    rw [hb A f hf, hc A f hf]; cases b <;> cases c <;> simp [sg] <;> grind

/-- pairs of anticommuting elements commute with each other, so a double product may be read by rows or by columns -/
theorem comm_prodL {β : Type} {A : Type} [Ring A] (l : List β) (x : A) (g : β → A) (h : ∀ b ∈ l, x * g b = g b * x) :
    x * prodL l g = prodL l g * x := by
  induction l with
  | nil => simp; grind
  | cons b l ih =>
    have h1 := h b (by simp); have h2 := ih (fun c hc => h c (by simp [hc]))
    simp only [prodL_cons]
    calc x * (g b * prodL l g) = (x * g b) * prodL l g := by grind
      _ = g b * (x * prodL l g) := by rw [h1]; grind
      _ = g b * prodL l g * x := by rw [h2]; grind
theorem prodL_mul_comm {β : Type} {A : Type} [Ring A] (l : List β) (f g : β → A)
    (h : ∀ a b, f a * g b = g b * f a) : prodL l (fun b => f b * g b) = prodL l f * prodL l g := by
  induction l with
  | nil => simp; grind
  | cons b l ih =>
    simp only [prodL_cons, ih]
    have := comm_prodL l (g b) f (fun c _ => (h c b).symm)
    calc f b * g b * (prodL l f * prodL l g) = f b * (g b * prodL l f) * prodL l g := by grind
      _ = f b * prodL l f * (g b * prodL l g) := by rw [this]; grind
theorem prodL_swap {α β : Type} {A : Type} [Ring A] (l : List α) (m : List β) (g : α → β → A)
    (h : ∀ a b a' b', g a b * g a' b' = g a' b' * g a b) :
    prodL l (fun a => prodL m (fun b => g a b)) = prodL m (fun b => prodL l (fun a => g a b)) := by
  induction l with
  | nil =>
    simp only [prodL_nil]; induction m with
    | nil => rfl
    | cons b m ih => simp only [prodL_cons, ← ih]; grind
  | cons a l ih =>
    simp only [prodL_cons, ih]
    rw [prodL_mul_comm m (fun b => g a b) (fun b => prodL l (fun a => g a b))]
    intro b b'
    exact comm_prodL l (g a b) (fun a' => g a' b') (fun a' _ => h a b a' b')

/-! ### One more anticommuting number: elements a + θ b with θθ = 0 and θ x = x̄ θ -/
class Super (A : Type) extends Ring A where
  bar : A → A
  bar_add : ∀ a b, bar (a + b) = bar a + bar b
  bar_mul : ∀ a b, bar (a * b) = bar a * bar b
  bar_one : bar 1 = 1
  bar_bar : ∀ a, bar (bar a) = a
export Super (bar)

theorem bar_zero {A : Type} [Super A] : bar (0 : A) = 0 := by
  have h := Super.bar_add (0 : A) 0
  have h0 : (0 : A) + 0 = 0 := by grind
  rw [h0] at h; grind
theorem bar_neg {A : Type} [Super A] (a : A) : bar (-a) = - bar a := by
  have h := Super.bar_add (-a) a
  have : (-a) + a = 0 := by grind
  rw [this, bar_zero] at h; grind

@[ext] structure Ext (A : Type) where
  re : A
  th : A
namespace Ext
variable {A : Type} [Super A]
instance : Add (Ext A) := ⟨fun x y => ⟨x.re + y.re, x.th + y.th⟩⟩
instance : Mul (Ext A) := ⟨fun x y => ⟨x.re * y.re, x.th * y.re + bar x.re * y.th⟩⟩
instance : Neg (Ext A) := ⟨fun x => ⟨-x.re, -x.th⟩⟩
instance : Sub (Ext A) := ⟨fun x y => x + -y⟩
def ofN (n : Nat) : Ext A := ⟨OfNat.ofNat n, 0⟩
instance (n : Nat) : OfNat (Ext A) n := ⟨ofN n⟩
instance : NatCast (Ext A) := ⟨ofN⟩
instance : IntCast (Ext A) := ⟨fun z => match z with | .ofNat n => ofN n | .negSucc n => -ofN (n+1)⟩
instance : SMul Nat (Ext A) := ⟨fun n x => ofN n * x⟩
instance : SMul Int (Ext A) := ⟨fun z x => match z with | .ofNat n => ofN n * x | .negSucc n => -(ofN (n+1) * x)⟩
def npow (x : Ext A) : Nat → Ext A
  | 0 => ofN 1
  | n+1 => npow x n * x
instance : HPow (Ext A) Nat (Ext A) := ⟨npow⟩
theorem add_def (x y : Ext A) : x + y = ⟨x.re + y.re, x.th + y.th⟩ := rfl
theorem mul_def (x y : Ext A) : x * y = ⟨x.re * y.re, x.th * y.re + bar x.re * y.th⟩ := rfl
theorem neg_def (x : Ext A) : -x = ⟨-x.re, -x.th⟩ := rfl
theorem zero_def : (0 : Ext A) = ⟨0, 0⟩ := rfl
theorem one_def : (1 : Ext A) = ⟨1, 0⟩ := rfl
theorem lit_def (n : Nat) : (OfNat.ofNat n : Ext A) = ⟨OfNat.ofNat n, 0⟩ := rfl
theorem ofN_def (n : Nat) : (ofN n : Ext A) = ⟨OfNat.ofNat n, 0⟩ := rfl

instance instRing : Ring (Ext A) where
  add_zero x := by simp only [add_def, zero_def]; ext <;> grind
  add_comm x y := by simp only [add_def]; ext <;> grind
  add_assoc x y z := by simp only [add_def]; ext <;> grind
  mul_assoc x y z := by simp only [mul_def, Super.bar_mul]; ext <;> grind
  mul_one x := by simp only [mul_def, one_def]; ext <;> grind
  one_mul x := by simp only [mul_def, one_def, Super.bar_one]; ext <;> grind
  left_distrib x y z := by simp only [mul_def, add_def]; ext <;> grind
  right_distrib x y z := by simp only [mul_def, add_def, Super.bar_add]; ext <;> grind
  zero_mul x := by simp only [mul_def, zero_def, bar_zero]; ext <;> grind
  mul_zero x := by simp only [mul_def, zero_def]; ext <;> grind
  pow_zero x := rfl
  pow_succ x n := rfl
  ofNat_succ n := by
    show (ofN (n+1) : Ext A) = ofN n + ofN 1
    simp only [ofN_def, add_def]; ext
    · exact Semiring.ofNat_succ n
    · show (0 : A) = 0 + 0; grind
  neg_add_cancel x := by simp only [neg_def, add_def, zero_def]; ext <;> grind
  sub_eq_add_neg x y := rfl
  neg_zsmul i x := by
    match i with
    | .ofNat 0 => show (ofN 0 * x : Ext A) = -(ofN 0 * x); simp only [ofN_def, mul_def, neg_def]; ext <;> simp only [bar_zero] <;> grind
    | .ofNat (n+1) => rfl
    | .negSucc n => show (ofN (n+1) * x : Ext A) = - -(ofN (n+1) * x); simp only [neg_def]; ext <;> grind
  intCast_neg i := by
    match i with
    | .ofNat 0 => show (ofN 0 : Ext A) = -(ofN 0); simp only [ofN_def, neg_def]; ext <;> grind
    | .ofNat (n+1) => rfl
    | .negSucc n => show (ofN (n+1) : Ext A) = - -(ofN (n+1)); simp only [neg_def]; ext <;> grind

instance instSuper : Super (Ext A) where
  bar x := ⟨bar x.re, -bar x.th⟩
  bar_add x y := by simp only [add_def, Super.bar_add]; ext <;> grind
  bar_mul x y := by simp only [mul_def, Super.bar_mul, Super.bar_add, Super.bar_bar]; ext <;> grind
  bar_one := by simp only [one_def, Super.bar_one, bar_zero]; ext <;> grind
  bar_bar x := by simp only [Super.bar_bar, bar_neg]; ext <;> grind
theorem bar_def (x : Ext A) : bar x = ⟨bar x.re, -bar x.th⟩ := rfl

/-- the old elements inside the new ring, and the new anticommuting number -/
def emb (a : A) : Ext A := ⟨a, 0⟩
def θ : Ext A := ⟨0, 1⟩
theorem emb_add (a b : A) : emb (a + b) = emb a + emb b := by simp only [emb, add_def]; ext <;> grind
theorem emb_mul (a b : A) : emb (a * b) = emb a * emb b := by simp only [emb, mul_def]; ext <;> grind
theorem emb_one : emb (1 : A) = 1 := rfl
theorem emb_zero : emb (0 : A) = 0 := rfl
theorem emb_neg (a : A) : emb (-a) = -emb a := by simp only [emb, neg_def]; ext <;> grind
end Ext
end Twin

/- Part B: the algebra of anticommuting numbers ψ₁(p), ψ₂(p), two for every point p, and Berezin's integral over all of them
   with the mass term exp(M ψ₁ψ₂) at every point. Everything is built, nothing is assumed. -/
namespace Twin

/-- what the rest of the proof uses of the algebra and the integral -/
structure Berezin (R : Type) [CommRing R] (P : Type) (pts : List P) (M : R) where
  A : Type
  [ring : Ring A]
  c : R → A
  c_add : ∀ r s, c (r + s) = c r + c s
  c_mul : ∀ r s, c (r * s) = c r * c s
  c_one : c 1 = 1
  c_comm : ∀ r a, c r * a = a * c r
  ψ₁ : P → A
  ψ₂ : P → A
  anti₁₁ : ∀ p q, ψ₁ p * ψ₁ q = -(ψ₁ q * ψ₁ p)
  anti₂₂ : ∀ p q, ψ₂ p * ψ₂ q = -(ψ₂ q * ψ₂ p)
  anti₁₂ : ∀ p q, ψ₁ p * ψ₂ q = -(ψ₂ q * ψ₁ p)
  sq₁ : ∀ p, ψ₁ p * ψ₁ p = 0
  sq₂ : ∀ p, ψ₂ p * ψ₂ p = 0
  int : A → R
  int_add : ∀ a b, int (a + b) = int a + int b
  int_smul : ∀ r a, int (c r * a) = r * int a
  int_prod : ∀ α β₁ β₂ γ : P → R,
    int (prodL pts fun p => c (α p) + c (β₁ p) * ψ₁ p + c (β₂ p) * ψ₂ p + c (γ p) * (ψ₁ p * ψ₂ p))
      = prodL pts fun p => γ p + M * α p
attribute [instance] Berezin.ring

section Model
open Ext

section Tools
variable {A : Type} [Super A]
theorem bar_emb (a : A) : bar (emb a) = emb (bar a) := by
  simp only [emb, bar_def, bar_zero]; ext <;> grind
theorem emb_comm {a : A} (h : ∀ x, a * x = x * a) (hb : bar a = a) (x : Ext A) : emb a * x = x * emb a := by
  simp only [emb, mul_def, hb]; ext
  · exact h _
  · have := h x.th; simp only [this]; grind
theorem bar_theta : bar (θ : Ext A) = -θ := by
  simp only [θ, bar_def, neg_def, bar_zero, Super.bar_one]; ext <;> grind
theorem theta_sq : (θ : Ext A) * θ = 0 := by
  simp only [θ, mul_def, zero_def, bar_zero]; ext <;> grind
theorem theta_emb {x : A} (h : bar x = -x) : θ * emb x = -(emb x * θ) := by
  simp only [θ, emb, mul_def, neg_def, bar_zero, h]; ext <;> grind
theorem emb_theta {x : A} (h : bar x = -x) : emb x * θ = -(θ * emb x) := by
  rw [theta_emb h]; grind
theorem emb_anti {x y : A} (h : x * y = -(y * x)) : emb x * emb y = -(emb y * emb x) := by
  rw [← emb_mul, ← emb_mul, h, emb_neg]
theorem bar_emb_neg {x : A} (h : bar x = -x) : bar (emb x) = -emb x := by rw [bar_emb, h, emb_neg]
theorem prodL_emb {α : Type} (m : List α) (f : α → A) : prodL m (fun a => emb (f a)) = emb (prodL m f) := by
  induction m with
  | nil => rfl
  | cons a m ih => simp only [prodL_cons, ih, emb_mul]
end Tools

/-- the data of `Berezin`, on a ring that also has the map `bar`, which changes the sign of every ψ -/
structure SBer (R : Type) [CommRing R] (P : Type) (pts : List P) (M : R) where
  A : Type
  [sup : Super A]
  c : R → A
  c_add : ∀ r s, c (r + s) = c r + c s
  c_mul : ∀ r s, c (r * s) = c r * c s
  c_one : c 1 = 1
  c_comm : ∀ r a, c r * a = a * c r
  ψ₁ : P → A
  ψ₂ : P → A
  anti₁₁ : ∀ p q, ψ₁ p * ψ₁ q = -(ψ₁ q * ψ₁ p)
  anti₂₂ : ∀ p q, ψ₂ p * ψ₂ q = -(ψ₂ q * ψ₂ p)
  anti₁₂ : ∀ p q, ψ₁ p * ψ₂ q = -(ψ₂ q * ψ₁ p)
  sq₁ : ∀ p, ψ₁ p * ψ₁ p = 0
  sq₂ : ∀ p, ψ₂ p * ψ₂ p = 0
  int : A → R
  int_add : ∀ a b, int (a + b) = int a + int b
  int_smul : ∀ r a, int (c r * a) = r * int a
  int_prod : ∀ α β₁ β₂ γ : P → R,
    int (prodL pts fun p => c (α p) + c (β₁ p) * ψ₁ p + c (β₂ p) * ψ₂ p + c (γ p) * (ψ₁ p * ψ₂ p))
      = prodL pts fun p => γ p + M * α p
  bar_c : ∀ r, bar (c r) = c r
  bar_ψ₁ : ∀ p, bar (ψ₁ p) = -ψ₁ p
  bar_ψ₂ : ∀ p, bar (ψ₂ p) = -ψ₂ p
attribute [instance] SBer.sup

variable {R : Type} [CommRing R] {P : Type}

@[reducible] def base : Super R := { (inferInstance : Ring R) with
  bar := id, bar_add := fun _ _ => rfl, bar_mul := fun _ _ => rfl, bar_one := rfl, bar_bar := fun _ => rfl }

/-- no points: only the numbers -/
def start (M : R) : SBer R P [] M :=
  letI := base (R := R)
  { A := R, c := id, c_add := fun _ _ => rfl, c_mul := fun _ _ => rfl, c_one := rfl
    c_comm := fun r a => CommSemiring.mul_comm r a
    ψ₁ := fun _ => 0, ψ₂ := fun _ => 0
    anti₁₁ := fun _ _ => by grind
    anti₂₂ := fun _ _ => by grind
    anti₁₂ := fun _ _ => by grind
    sq₁ := fun _ => by grind
    sq₂ := fun _ => by grind
    int := id, int_add := fun _ _ => rfl, int_smul := fun _ _ => rfl, int_prod := fun _ _ _ _ => rfl
    bar_c := fun _ => rfl
    bar_ψ₁ := fun _ => by show (0 : R) = -0; grind
    bar_ψ₂ := fun _ => by show (0 : R) = -0; grind }

/-- one more point q: two new anticommuting numbers θ (= ψ₁ at q) and emb θ (= ψ₂ at q).
    The integral over them, ∫dψ₁dψ₂ (1 + M ψ₁ψ₂) F, is the coefficient of ψ₁ψ₂ plus M times the constant part. -/
def step [DecidableEq P] (M : R) (q : P) (l : List P) (hq : q ∉ l) (B : SBer R P l M) : SBer R P (q :: l) M where
  A := Ext (Ext B.A)
  c r := emb (emb (B.c r))
  c_add r s := by rw [B.c_add, emb_add, emb_add]
  c_mul r s := by rw [B.c_mul, emb_mul, emb_mul]
  c_one := by rw [B.c_one, emb_one, emb_one]
  c_comm r a := emb_comm (emb_comm (B.c_comm r) (B.bar_c r)) (by rw [bar_emb, B.bar_c]) a
  ψ₁ p := if p = q then θ else emb (emb (B.ψ₁ p))
  ψ₂ p := if p = q then emb θ else emb (emb (B.ψ₂ p))
  anti₁₁ a b := by
    split <;> split
    · rw [theta_sq]; grind
    · exact theta_emb (bar_emb_neg (B.bar_ψ₁ b))
    · exact emb_theta (bar_emb_neg (B.bar_ψ₁ a))
    · exact emb_anti (emb_anti (B.anti₁₁ a b))
  anti₂₂ a b := by
    split <;> split
    · rw [← emb_mul, theta_sq, emb_zero]; grind
    · exact emb_anti (theta_emb (B.bar_ψ₂ b))
    · exact emb_anti (emb_theta (B.bar_ψ₂ a))
    · exact emb_anti (emb_anti (B.anti₂₂ a b))
  anti₁₂ a b := by
    split <;> split
    · exact theta_emb bar_theta
    · exact theta_emb (bar_emb_neg (B.bar_ψ₂ b))
    · exact emb_anti (emb_theta (B.bar_ψ₁ a))
    · exact emb_anti (emb_anti (B.anti₁₂ a b))
  sq₁ a := by
    split
    · exact theta_sq
    · rw [← emb_mul, ← emb_mul, B.sq₁]; rfl
  sq₂ a := by
    split
    · rw [← emb_mul, theta_sq]; rfl
    · rw [← emb_mul, ← emb_mul, B.sq₂]; rfl
  int F := B.int (F.th.th + B.c M * F.re.re)
  int_add a b := by rw [← B.int_add]; congr 1; simp only [add_def]; grind
  int_smul r a := by
    rw [← B.int_smul]; congr 1
    simp only [mul_def, emb, add_def, bar_def, B.bar_c, zero_def, bar_zero]
    have h := B.c_comm r (B.c M)
    have : B.c M * (B.c r * a.re.re) = B.c r * (B.c M * a.re.re) := by
      rw [← Semiring.mul_assoc, ← h, Semiring.mul_assoc]
    rw [this]; grind
  int_prod α β₁ β₂ γ := by
    have e : (prodL l fun p => (emb (emb (B.c (α p))) + emb (emb (B.c (β₁ p))) * (if p = q then θ else emb (emb (B.ψ₁ p)))
          + emb (emb (B.c (β₂ p))) * (if p = q then emb θ else emb (emb (B.ψ₂ p)))
          + emb (emb (B.c (γ p))) * ((if p = q then θ else emb (emb (B.ψ₁ p))) * (if p = q then emb θ else emb (emb (B.ψ₂ p)))) : Ext (Ext B.A)))
        = emb (emb (prodL l fun p => B.c (α p) + B.c (β₁ p) * B.ψ₁ p + B.c (β₂ p) * B.ψ₂ p + B.c (γ p) * (B.ψ₁ p * B.ψ₂ p))) := by
      rw [← prodL_emb, ← prodL_emb]; apply prodL_congr; intro p hp
      have hpq : p ≠ q := fun h => hq (h ▸ hp)
      simp only [if_neg hpq, emb_add, emb_mul]
    rw [prodL_cons, e, prodL_cons, ← B.int_prod α β₁ β₂ γ, ← B.int_smul]
    generalize (prodL l fun p => B.c (α p) + B.c (β₁ p) * B.ψ₁ p + B.c (β₂ p) * B.ψ₂ p + B.c (γ p) * (B.ψ₁ p * B.ψ₂ p)) = X
    congr 1
    simp only [if_true, mul_def, add_def, emb, θ, zero_def, one_def, bar_def, B.bar_c, bar_zero, Super.bar_one, B.c_add, B.c_mul]
    grind
  bar_c r := by rw [bar_emb, bar_emb, B.bar_c]
  bar_ψ₁ a := by
    split
    · exact bar_theta
    · rw [bar_emb, bar_emb, B.bar_ψ₁, emb_neg, emb_neg]
  bar_ψ₂ a := by
    split
    · rw [bar_emb, bar_theta, emb_neg]
    · rw [bar_emb, bar_emb, B.bar_ψ₂, emb_neg, emb_neg]

def build [DecidableEq P] (M : R) : (pts : List P) → pts.Nodup → SBer R P pts M
  | [], _ => start M
  | q :: l, h => step M q l (List.nodup_cons.mp h).1 (build M l (List.nodup_cons.mp h).2)

/-- the algebra and the integral exist for every list of different points -/
def model [DecidableEq P] (M : R) (pts : List P) (h : pts.Nodup) : Berezin R P pts M :=
  let B := build M pts h
  { A := B.A, c := B.c, c_add := B.c_add, c_mul := B.c_mul, c_one := B.c_one, c_comm := B.c_comm, ψ₁ := B.ψ₁, ψ₂ := B.ψ₂
    anti₁₁ := B.anti₁₁, anti₂₂ := B.anti₂₂, anti₁₂ := B.anti₁₂, sq₁ := B.sq₁, sq₂ := B.sq₂
    int := B.int, int_add := B.int_add, int_smul := B.int_smul, int_prod := B.int_prod }
end Model
end Twin

/- Part C: the lattice gauge theory at infinite coupling, and its exact expansion in sets of bonds. -/
namespace Twin

/-! ### The gauge group -/
/-- determinant one, in the words of exterior algebra: the k new combinations have the same product as the k old ones -/
def DetOne {R : Type} [CommRing R] {C : Type} (cols : List C) (m : C → C → R) : Prop :=
  ∀ (A : Type) [Ring A] (c : R → A), (∀ r s, c (r + s) = c r + c s) → (∀ r s, c (r * s) = c r * c s) → c 1 = 1 →
    (∀ r a, c r * a = a * c r) → ∀ η : C → A, Anti η → (∀ a, η a * η a = 0) →
    prodL cols (fun a => sumL cols fun b => c (m a b) * η b) = prodL cols η

/-- A set Ω of matrices with determinant one and an average E over it. The average has to be additive only for a class of good functions
    that contains the constants and is closed under sums and under multiplication with a matrix entry (so all polynomials in the entries
    are good). It has to give 1 for 1, and it must not change when the signs of two rows are changed.
    The file TwinHaar.lean shows that Haar's average over SO(k) is of this kind; there the good functions are the continuous ones. -/
structure Gauge (R : Type) [CommRing R] {C : Type} [DecidableEq C] (cols : List C) where
  Ω : Type
  mat : Ω → C → C → R
  Good : (Ω → R) → Prop
  good_const : ∀ r, Good fun _ => r
  good_add : ∀ f g, Good f → Good g → Good fun o => f o + g o
  good_mat : ∀ a b f, Good f → Good fun o => mat o a b * f o
  E : (Ω → R) → R
  E_add : ∀ f g, Good f → Good g → E (fun o => f o + g o) = E f + E g
  E_smul : ∀ r f, E (fun o => r * f o) = r * E f
  E_one : E (fun _ => 1) = 1
  flip : ∀ a ∈ cols, ∀ b ∈ cols, a ≠ b → ∃ φ : Ω → Ω, (∀ f, E (fun o => f (φ o)) = E f) ∧
    ∀ o x y, mat (φ o) x y = if x = a ∨ x = b then -mat o x y else mat o x y
  det : ∀ o, DetOne cols (mat o)

/-! ### The lattice -/
/-- bonds, sites, and for every site the list of bond ends that sit there; every bond end sits at exactly one site -/
structure Lattice (B X : Type) where
  bonds : List B
  sites : List X
  att : B × Bool → X
  inc : X → List (B × Bool)
  inc_att : ∀ x ∈ sites, ∀ ℓ ∈ inc x, att ℓ = x
  hand : (sites.flatMap inc).Perm (bonds.flatMap fun e => [(e, false), (e, true)])

section Theory
variable {R : Type} [CommRing R] {B X C : Type} [DecidableEq B] [DecidableEq C]
variable (L : Lattice B X) (cols : List C) (M : R)

/-- one pair ψ₁, ψ₂ for every colour a and every site x -/
def points : List (C × X) := cols.flatMap fun a => L.sites.map fun x => (a, x)

variable (Br : Berezin R (C × X) (points L cols) M) (u : B × Bool → R × R) (G : Gauge R cols)

/-- the combination of ψ₁, ψ₂ that a bond end uses, for colour a -/
def leg (ℓ : B × Bool) (a : C) : Br.A := Br.c (u ℓ).1 * Br.ψ₁ (a, L.att ℓ) + Br.c (u ℓ).2 * Br.ψ₂ (a, L.att ℓ)
/-- exp of the hopping term Σ_ab ξ_a O_ab η_b of the bond e: the k² terms commute and have square zero -/
def hop (e : B) (o : G.Ω) : Br.A :=
  prodL cols fun a => prodL cols fun b => 1 + Br.c (G.mat o a b) * (leg L cols M Br u (e, false) a * leg L cols M Br u (e, true) b)
/-- integrate over one gauge matrix for each bond of the list, and over all ψ -/
def avg (W : Br.A) : List B → R
  | [] => Br.int W
  | e :: l => G.E fun o => avg (W * hop L cols M Br u G e o) l
/-- the partition function of the gauge theory -/
def Zgauge : R := avg L cols M Br u G 1 L.bonds

/-! ### All bond ends anticommute -/
section Anti
variable {A : Type} [Ring A]
theorem cc {R : Type} [CommRing R] {c : R → A} (hm : ∀ r s, c (r * s) = c r * c s) (hc : ∀ r a, c r * a = a * c r) (r s : R) (x y : A) :
    (c r * x) * (c s * y) = c (r * s) * (x * y) := by
  rw [hm]; calc (c r * x) * (c s * y) = c r * (x * c s) * y := by grind
    _ = c r * (c s * x) * y := by rw [hc s x]
    _ = _ := by grind
theorem pair_comm {x y z w : A} (h1 : x * z = -(z * x)) (h2 : x * w = -(w * x)) (h3 : y * z = -(z * y)) (h4 : y * w = -(w * y)) :
    (x * y) * (z * w) = (z * w) * (x * y) := by
  calc (x * y) * (z * w) = x * (y * z) * w := by grind
    _ = -(x * z) * (y * w) := by rw [h3]; grind
    _ = -(z * (x * w) * y) := by rw [h1, h4]; grind
    _ = _ := by rw [h2]; grind
end Anti

theorem c_zero : Br.c 0 = 0 := by
  have h := Br.c_add 0 0
  have h0 : (0 : R) + 0 = 0 := by grind
  rw [h0] at h; grind
theorem c_neg (r : R) : Br.c (-r) = -Br.c r := by
  have h := Br.c_add (-r) r
  have h0 : (-r) + r = 0 := by grind
  rw [h0, c_zero] at h; grind
theorem int_neg (a : Br.A) : Br.int (-a) = -Br.int a := by
  have h := Br.int_smul (-1) a
  rw [c_neg, Br.c_one] at h
  have e : -1 * a = -a := by grind
  rw [e] at h; rw [h]; grind

theorem leg_anti (ℓ m : B × Bool) (a b : C) :
    leg L cols M Br u ℓ a * leg L cols M Br u m b = -(leg L cols M Br u m b * leg L cols M Br u ℓ a) := by
  unfold leg
  simp only [Semiring.left_distrib, Semiring.right_distrib, cc Br.c_mul Br.c_comm]
  rw [Br.anti₁₁ (a, _) (b, _), Br.anti₂₂ (a, _) (b, _), Br.anti₁₂ (a, _) (b, _)]
  have h : Br.ψ₂ (a, L.att ℓ) * Br.ψ₁ (b, L.att m) = -(Br.ψ₁ (b, L.att m) * Br.ψ₂ (a, L.att ℓ)) := by
    have := Br.anti₁₂ (b, L.att m) (a, L.att ℓ); rw [this]; grind
  rw [h]
  rw [CommSemiring.mul_comm (u ℓ).1 (u m).1, CommSemiring.mul_comm (u ℓ).2 (u m).1, CommSemiring.mul_comm (u ℓ).1 (u m).2,
    CommSemiring.mul_comm (u ℓ).2 (u m).2]
  grind
theorem leg_pair (ℓ m : B × Bool) (a : C) (x : X) (h1 : L.att ℓ = x) (h2 : L.att m = x) :
    leg L cols M Br u ℓ a * leg L cols M Br u m a
      = Br.c ((u ℓ).1 * (u m).2 - (u ℓ).2 * (u m).1) * (Br.ψ₁ (a, x) * Br.ψ₂ (a, x)) := by
  unfold leg
  simp only [Semiring.left_distrib, Semiring.right_distrib, cc Br.c_mul Br.c_comm, h1, h2, Br.sq₁, Br.sq₂]
  have h : Br.ψ₂ (a, x) * Br.ψ₁ (a, x) = -(Br.ψ₁ (a, x) * Br.ψ₂ (a, x)) := by
    have := Br.anti₁₂ (a, x) (a, x); rw [this]; grind
  have e : (u ℓ).1 * (u m).2 - (u ℓ).2 * (u m).1 = (u ℓ).1 * (u m).2 + -((u ℓ).2 * (u m).1) := by grind
  rw [h, e, Br.c_add, c_neg]; grind
theorem leg_sq (ℓ : B × Bool) (a : C) : leg L cols M Br u ℓ a * leg L cols M Br u ℓ a = 0 := by
  rw [leg_pair L cols M Br u ℓ ℓ a (L.att ℓ) rfl rfl]
  have e : (u ℓ).1 * (u ℓ).2 - (u ℓ).2 * (u ℓ).1 = 0 := by grind
  rw [e, c_zero]; grind

/-! ### One row of the hopping term -/
theorem exp_row {A : Type} [Ring A] {c : R → A} (hc : ∀ r a, c r * a = a * c r) (ξ : A) (hξ : ξ * ξ = 0)
    (l : List C) (m : C → R) (η : C → A) (h : ∀ b, ξ * η b = -(η b * ξ)) :
    prodL l (fun b => 1 + c (m b) * (ξ * η b)) = 1 + ξ * sumL l (fun b => c (m b) * η b) := by
  induction l with
  | nil => simp; grind
  | cons b l ih =>
    simp only [prodL_cons, sumL_cons, ih]
    generalize sumL l (fun b => c (m b) * η b) = S
    have h1 : c (m b) * (ξ * η b) = ξ * (c (m b) * η b) := by
      calc c (m b) * (ξ * η b) = (c (m b) * ξ) * η b := by grind
        _ = _ := by rw [hc]; grind
    have h2 : (c (m b) * (ξ * η b)) * (ξ * S) = 0 := by
      calc (c (m b) * (ξ * η b)) * (ξ * S) = c (m b) * ξ * (η b * ξ) * S := by grind
        _ = c (m b) * ξ * (-(ξ * η b)) * S := by rw [h b]; grind
        _ = -(c (m b) * (ξ * ξ) * η b * S) := by grind
        _ = 0 := by rw [hξ]; grind
    calc (1 + c (m b) * (ξ * η b)) * (1 + ξ * S)
        = 1 + c (m b) * (ξ * η b) + ξ * S + (c (m b) * (ξ * η b)) * (ξ * S) := by grind
      _ = _ := by rw [h2, h1]; grind
theorem anti_sum {A : Type} [Ring A] {c : R → A} (hc : ∀ r a, c r * a = a * c r) (ξ : A) (l : List C) (m : C → R) (η : C → A)
    (h : ∀ b, ξ * η b = -(η b * ξ)) : ξ * sumL l (fun b => c (m b) * η b) = -(sumL l (fun b => c (m b) * η b) * ξ) := by
  induction l with
  | nil => simp; grind
  | cons b l ih =>
    simp only [sumL_cons, Semiring.left_distrib, Semiring.right_distrib, ih]
    have : ξ * (c (m b) * η b) = -(c (m b) * η b * ξ) := by
      calc ξ * (c (m b) * η b) = (ξ * c (m b)) * η b := by grind
        _ = c (m b) * (ξ * η b) := by rw [← hc]; grind
        _ = _ := by rw [h b]; grind
    rw [this]; grind

/-! ### Parts of a list of colours -/
theorem length_subs {α : Type} {l s : List α} (h : s ∈ subs l) : s.length ≤ l.length := (mem_subs_sublist h).length_le
theorem sumL_subs_bot {α : Type} (l : List α) (f : List α → R) (h : ∀ s ∈ subs l, s ≠ [] → f s = 0) : sumL (subs l) f = f [] := by
  induction l with
  | nil => simp [subs]; grind
  | cons a l ih =>
    simp only [subs, sumL_append, sumL_map]
    rw [ih (fun s hs => h s (by simp [subs, hs])), sumL_zero]
    · grind
    · intro s hs; exact h _ (by simp only [subs, List.mem_append, List.mem_map]; exact Or.inr ⟨s, hs, rfl⟩) (by simp)
theorem sumL_subs_top {α : Type} (l : List α) (f : List α → R) (h : ∀ s ∈ subs l, s ≠ l → f s = 0) : sumL (subs l) f = f l := by
  induction l generalizing f with
  | nil => simp [subs]; grind
  | cons a l ih =>
    simp only [subs, sumL_append, sumL_map]
    rw [ih (fun s => f (a :: s)), sumL_zero]
    · grind
    · intro s hs; refine h s (by simp [subs, hs]) ?_
      intro e; have := length_subs hs; rw [e] at this; simp at this; omega
    · intro s hs hne; refine h _ (by simp only [subs, List.mem_append, List.mem_map]; exact Or.inr ⟨s, hs, rfl⟩) ?_
      intro e; exact hne (List.cons.inj e).2
theorem sumL_subs_ends {α : Type} (l : List α) (hl : l ≠ []) (f : List α → R) (h : ∀ s ∈ subs l, s ≠ [] → s ≠ l → f s = 0) :
    sumL (subs l) f = f [] + f l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a l =>
    simp only [subs, sumL_append, sumL_map]
    rw [sumL_subs_bot l f, sumL_subs_top l (fun s => f (a :: s))]
    · intro s hs hne; refine h _ (by simp only [subs, List.mem_append, List.mem_map]; exact Or.inr ⟨s, hs, rfl⟩) (by simp) ?_
      intro e; exact hne (List.cons.inj e).2
    · intro s hs hne; refine h s (by simp [subs, hs]) hne ?_
      intro e; have := length_subs hs; rw [e] at this; simp at this; omega
theorem exists_missing {α : Type} {s l : List α} (h : s.Sublist l) (hl : l.Nodup) (hne : s ≠ l) : ∃ b ∈ l, b ∉ s := by
  induction h with
  | slnil => exact absurd rfl hne
  | @cons s l a h _ =>
    exact ⟨a, by simp, fun ha => (List.nodup_cons.mp hl).1 (h.subset ha)⟩
  | @cons_cons s l a h ih =>
    obtain ⟨b, hb, hbs⟩ := ih (List.nodup_cons.mp hl).2 (fun e => hne (by rw [e]))
    refine ⟨b, by simp [hb], ?_⟩
    intro hb'; rcases List.mem_cons.mp hb' with rfl | hb'
    · exact (List.nodup_cons.mp hl).1 hb
    · exact hbs hb'
theorem prod_flip {α A : Type} [Ring A] {s : List α} (hs : s.Nodup) {a : α} (ha : a ∈ s) {f g : α → A} (h1 : f a = -g a)
    (h2 : ∀ x ∈ s, x ≠ a → f x = g x) : prodL s f = -prodL s g := by
  induction s with
  | nil => simp at ha
  | cons b s ih =>
    have hb := List.nodup_cons.mp hs
    simp only [prodL_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · rw [h1, prodL_congr (fun x hx => h2 x (by simp [hx]) (fun e => hb.1 (e ▸ hx)))]; grind
    · rw [ih hb.2 ha' (fun x hx => h2 x (by simp [hx])), h2 b (by simp) (fun e => hb.1 (e ▸ ha'))]; grind

/-! ### The average over the gauge group: either no colour crosses the bond or all of them do -/
/-- all colours cross the bond e together -/
def baryon (e : B) : Br.A := prodL cols fun a => leg L cols M Br u (e, false) a * leg L cols M Br u (e, true) a

theorem two_rows (l : List C) :
    (l.flatMap fun a => [(a, false), (a, true)]).Perm (l.map (fun a => (a, false)) ++ l.map (fun a => (a, true))) := by
  induction l with
  | nil => exact List.Perm.nil
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append]
    refine List.Perm.cons _ ?_
    exact (List.Perm.cons _ ih).trans List.perm_middle.symm

theorem full_cross (e : B) (o : G.Ω) :
    prodL cols (fun a => leg L cols M Br u (e, false) a * sumL cols fun b => Br.c (G.mat o a b) * leg L cols M Br u (e, true) b)
      = baryon L cols M Br u e := by
  obtain ⟨b, hb⟩ := perm_sign (two_rows cols)
  let θ := fun a => sumL cols fun b => Br.c (G.mat o a b) * leg L cols M Br u (e, true) b
  let F : C × Bool → Br.A := fun i => if i.2 then θ i.1 else leg L cols M Br u (e, false) i.1
  let F' : C × Bool → Br.A := fun i => leg L cols M Br u (e, i.2) i.1
  have hξθ : ∀ a b', leg L cols M Br u (e, false) a * θ b' = -(θ b' * leg L cols M Br u (e, false) a) := fun a b' =>
    anti_sum Br.c_comm _ cols (fun b => G.mat o b' b) _ (fun b => leg_anti L cols M Br u _ _ _ _)
  have hηθ : ∀ a b', leg L cols M Br u (e, true) a * θ b' = -(θ b' * leg L cols M Br u (e, true) a) := fun a b' =>
    anti_sum Br.c_comm _ cols (fun b => G.mat o b' b) _ (fun b => leg_anti L cols M Br u _ _ _ _)
  have hF : Anti F := by
    rintro ⟨a, i⟩ ⟨b', j⟩
    cases i <;> cases j <;> simp only [F, if_true, Bool.false_eq_true, if_false]
    · exact leg_anti L cols M Br u _ _ _ _
    · exact hξθ a b'
    · rw [hξθ b' a]; grind
    · refine anti_sum Br.c_comm _ cols (fun b => G.mat o b' b) _ (fun b => ?_)
      rw [hηθ b a]; grind
  have hF' : Anti F' := fun i j => leg_anti L cols M Br u _ _ _ _
  have e1 := hb Br.A F hF
  have e2 := hb Br.A F' hF'
  simp only [prodL_flatMap, prodL_append, prodL_map, prodL_cons, prodL_nil, F, F', if_true, Bool.false_eq_true, if_false] at e1 e2
  have hd := G.det o Br.A Br.c Br.c_add Br.c_mul Br.c_one Br.c_comm (fun a => leg L cols M Br u (e, true) a)
    (fun a b => leg_anti L cols M Br u _ _ _ _) (fun a => leg_sq L cols M Br u _ _)
  have one : ∀ x y : Br.A, x * (y * 1) = x * y := fun x y => by grind
  simp only [one] at e1 e2
  unfold baryon
  rw [e2, ← hd]; exact e1

/-! ### Only polynomials in the matrix entries are averaged -/
theorem good_sum {ι : Type} (l : List ι) (f : ι → G.Ω → R) (h : ∀ i ∈ l, G.Good (f i)) : G.Good fun o => sumL l fun i => f i o := by
  induction l with
  | nil => simp only [sumL_nil]; exact G.good_const 0
  | cons i l ih => simp only [sumL_cons]; exact G.good_add _ _ (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
theorem E_sum {ι : Type} (l : List ι) (f : ι → G.Ω → R) (h : ∀ i ∈ l, G.Good (f i)) :
    G.E (fun o => sumL l fun i => f i o) = sumL l fun i => G.E (f i) := by
  induction l with
  | nil =>
    have := G.E_smul 0 (fun _ => 1)
    have h0 : (fun _ : G.Ω => (0 : R) * 1) = fun _ => 0 := by funext; grind
    rw [h0] at this; simp only [sumL_nil, this]; grind
  | cons i l ih =>
    simp only [sumL_cons]
    rw [G.E_add _ _ (h i (by simp)) (good_sum cols G l f fun j hj => h j (by simp [hj])), ih fun j hj => h j (by simp [hj])]
/-- a row of the hopping term: the fermion ξ_a at the first end times the rotated fermion (O η)_a at the second end -/
def row (e : B) (o : G.Ω) (a : C) : Br.A :=
  leg L cols M Br u (e, false) a * sumL cols fun b => Br.c (G.mat o a b) * leg L cols M Br u (e, true) b
theorem good_rows (e : B) (s : List C) (T : Br.A → R) (hT : ∀ a b, T (a + b) = T a + T b) (hTs : ∀ r a, T (Br.c r * a) = r * T a) :
    G.Good fun o => T (prodL s (row L cols M Br u G e o)) := by
  induction s generalizing T with
  | nil => simp only [prodL_nil]; exact G.good_const _
  | cons a s ih =>
    have T0 : T 0 = 0 := by
      have := hT 0 0
      have h0 : (0 : Br.A) + 0 = 0 := by grind
      rw [h0] at this; grind
    have key : ∀ l : List C, G.Good fun o => T ((leg L cols M Br u (e, false) a * sumL l fun b => Br.c (G.mat o a b) * leg L cols M Br u (e, true) b)
        * prodL s (row L cols M Br u G e o)) := by
      intro l; induction l with
      | nil =>
        have : (fun o => T ((leg L cols M Br u (e, false) a * sumL [] fun b => Br.c (G.mat o a b) * leg L cols M Br u (e, true) b)
            * prodL s (row L cols M Br u G e o))) = fun _ => 0 := by
          funext o; simp only [sumL_nil]
          have : ∀ p q : Br.A, p * 0 * q = 0 := fun p q => by grind
          rw [this, T0]
        rw [this]; exact G.good_const 0
      | cons b l ihl =>
        have h1 := ih (fun x => T (leg L cols M Br u (e, false) a * leg L cols M Br u (e, true) b * x))
          (fun p q => by rw [← hT]; congr 1; grind)
          (fun r p => by
            rw [← hTs]; congr 1
            generalize leg L cols M Br u (e, false) a * leg L cols M Br u (e, true) b = y
            calc y * (Br.c r * p) = (y * Br.c r) * p := by grind
              _ = _ := by rw [← Br.c_comm]; grind)
        have h2 := G.good_add _ _ (G.good_mat a b _ h1) ihl
        have : (fun o => T ((leg L cols M Br u (e, false) a * sumL (b :: l) fun b => Br.c (G.mat o a b) * leg L cols M Br u (e, true) b)
            * prodL s (row L cols M Br u G e o)))
            = fun o => G.mat o a b * T (leg L cols M Br u (e, false) a * leg L cols M Br u (e, true) b * prodL s (row L cols M Br u G e o))
              + T ((leg L cols M Br u (e, false) a * sumL l fun b => Br.c (G.mat o a b) * leg L cols M Br u (e, true) b)
                * prodL s (row L cols M Br u G e o)) := by
          funext o; rw [← hTs, ← hT]; congr 1; simp only [sumL_cons]
          generalize leg L cols M Br u (e, false) a = x; generalize leg L cols M Br u (e, true) b = y
          generalize prodL s (row L cols M Br u G e o) = z
          generalize (sumL l fun b => Br.c (G.mat o a b) * leg L cols M Br u (e, true) b) = w
          have q := Br.c_comm (G.mat o a b) x
          calc x * (Br.c (G.mat o a b) * y + w) * z = (x * Br.c (G.mat o a b)) * y * z + x * w * z := by grind
            _ = _ := by rw [← q]; grind
        rw [this]; exact h2
    exact key cols

section Mean
variable (hreg : ∀ x : R, x + x = 0 → x = 0) (hn : cols.Nodup) (hne : cols ≠ [])
include hreg hn hne

theorem mean_hop (e : B) (T : Br.A → R) (hT : ∀ a b, T (a + b) = T a + T b) (hTs : ∀ r a, T (Br.c r * a) = r * T a) :
    G.E (fun o => T (hop L cols M Br u G e o)) = T (1 + baryon L cols M Br u e) := by
  have hTn : ∀ a, T (-a) = -T a := fun a => by
    have := hTs (-1) a; rw [c_neg, Br.c_one] at this
    have e1 : -1 * a = -a := by grind
    rw [e1] at this; rw [this]; grind
  let Y : G.Ω → C → Br.A := row L cols M Br u G e
  have h1 : ∀ o, hop L cols M Br u G e o = sumL (subs cols) fun s => prodL s (Y o) := fun o => by
    rw [← prodL_one_add]; unfold hop; apply prodL_congr; intro a _
    exact exp_row Br.c_comm _ (leg_sq L cols M Br u _ _) cols _ _ (fun b => leg_anti L cols M Br u _ _ _ _)
  have Tsum : ∀ (l : List (List C)) (f : List C → Br.A), T (sumL l f) = sumL l (fun s => T (f s)) := by
    intro l f; induction l with
    | nil =>
      have := hT 0 0
      have h0 : (0 : Br.A) + 0 = 0 := by grind
      rw [h0] at this; simp only [sumL_nil]; grind
    | cons s l ih => simp only [sumL_cons, hT, ih]
  have Econst : ∀ r : R, G.E (fun _ => r) = r := by
    intro r; have := G.E_smul r (fun _ => 1); rw [G.E_one] at this
    have h0 : (fun _ : G.Ω => r * 1) = fun _ => r := by funext; grind
    rw [h0] at this; rw [this]; grind
  simp only [h1, Tsum]
  rw [E_sum cols G (subs cols) (fun s o => T (prodL s (Y o))) (fun s _ => good_rows L cols M Br u G e s T hT hTs), sumL_subs_ends cols hne]
  · have hfull : ∀ o, prodL cols (Y o) = baryon L cols M Br u e := full_cross L cols M Br u G e
    simp only [prodL_nil, hfull, Econst, hT]
  · intro s hs h0 hc
    have hsub := mem_subs_sublist hs
    obtain ⟨b, hb, hbs⟩ := exists_missing hsub hn hc
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil s h0
    have hab : a ≠ b := fun h => hbs (h ▸ ha)
    obtain ⟨φ, hφ, hm⟩ := G.flip a (hsub.subset ha) b hb hab
    have key : ∀ o, prodL s (Y (φ o)) = -prodL s (Y o) := fun o => by
      refine prod_flip (hsub.nodup hn) ha ?_ ?_
      · show _ * _ = -(_ * _)
        have : (fun b => Br.c (G.mat (φ o) a b) * leg L cols M Br u (e, true) b)
            = fun b => (-1) * (Br.c (G.mat o a b) * leg L cols M Br u (e, true) b) := by
          funext y; rw [hm, if_pos (Or.inl rfl), c_neg]; grind
        rw [this, ← mul_sumL]; grind
      · intro x hx hxa
        have hxb : x ≠ b := fun h => hbs (h ▸ hx)
        show _ * _ = _ * _
        congr 1; apply sumL_congr; intro y _
        rw [hm, if_neg (fun h => h.elim hxa hxb)]
    have e1 := hφ (fun o => T (prodL s (Y o)))
    simp only [key, hTn] at e1
    have e2 := G.E_smul (-1) (fun o => T (prodL s (Y o)))
    have e3 : (fun o => (-1 : R) * T (prodL s (Y o))) = fun o => -T (prodL s (Y o)) := by funext; grind
    rw [e3, e1] at e2
    exact hreg _ (by grind)

theorem avg_eq (l : List B) (W : Br.A) :
    avg L cols M Br u G W l = Br.int (W * prodL l fun e => 1 + baryon L cols M Br u e) := by
  induction l generalizing W with
  | nil => simp only [avg, prodL_nil]; congr 1; grind
  | cons e l ih =>
    simp only [avg, ih, prodL_cons]
    have := mean_hop L cols M Br u G hreg hn hne e (fun x => Br.int (W * x * prodL l fun e => 1 + baryon L cols M Br u e))
      (fun a b => by rw [← Br.int_add]; congr 1; grind) (fun r a => by
        rw [← Br.int_smul]; congr 1
        generalize (prodL l fun e => 1 + baryon L cols M Br u e) = P
        calc W * (Br.c r * a) * P = (W * Br.c r) * a * P := by grind
          _ = _ := by rw [← Br.c_comm]; grind)
    rw [this]; congr 1; grind

theorem Zgauge_sum : Zgauge L cols M Br u G = sumL (subs L.bonds) fun S => Br.int (prodL S (baryon L cols M Br u)) := by
  unfold Zgauge
  rw [avg_eq L cols M Br u G hreg hn hne]
  have h : (1 : Br.A) * prodL L.bonds (fun e => 1 + baryon L cols M Br u e) = sumL (subs L.bonds) fun S => prodL S (baryon L cols M Br u) := by
    rw [← prodL_one_add]; grind
  rw [h]
  generalize subs L.bonds = l
  induction l with
  | nil =>
    have := Br.int_add 0 0
    have h0 : (0 : Br.A) + 0 = 0 := by grind
    rw [h0] at this; simp only [sumL_nil]; grind
  | cons s l ih => simp only [sumL_cons, Br.int_add, ih]
end Mean
end Theory
end Twin

/- Part D: every set of bonds, site by site. The gauge theory on any lattice, and the magnet on the same lattice. -/
namespace Twin
section Sites
variable {R : Type} [CommRing R] {B X C : Type} [DecidableEq B] [DecidableEq C]
variable (L : Lattice B X) (cols : List C) (M : R)
variable (Br : Berezin R (C × X) (points L cols) M) (u : B × Bool → R × R) (G : Gauge R cols)

/-- the ends at site x of the bonds in the set S -/
def ends (S : List B) (x : X) : List (B × Bool) := (L.inc x).filter fun ℓ => decide (ℓ.1 ∈ S)
/-- the determinant of the two combinations used by two bond ends -/
def det2 (ℓ m : B × Bool) : R := (u ℓ).1 * (u m).2 - (u ℓ).2 * (u m).1
/-- what one site gives for one colour: M if no bond arrives, the determinant if two arrive, else 0 -/
def J : List (B × Bool) → R
  | [] => M
  | [_] => 0
  | [ℓ, m] => det2 u ℓ m
  | _ :: _ :: _ :: _ => 0

/-! the four coefficients of the product of the bond ends at one site -/
def k0 : List (B × Bool) → R | [] => 1 | _ => 0
def k1 : List (B × Bool) → R | [ℓ] => (u ℓ).1 | _ => 0
def k2 : List (B × Bool) → R | [ℓ] => (u ℓ).2 | _ => 0
def k3 : List (B × Bool) → R | [ℓ, m] => det2 u ℓ m | _ => 0
theorem J_eq (s : List (B × Bool)) : k3 u s + M * k0 s = J M u s := by
  match s with
  | [] => simp only [k3, k0, J]; grind
  | [_] => simp only [k3, k0, J]; grind
  | [_, _] => simp only [k3, k0, J]; grind
  | _ :: _ :: _ :: _ => simp only [k3, k0, J]; grind

theorem local_eq (a : C) (x : X) (s : List (B × Bool)) (hs : ∀ ℓ ∈ s, L.att ℓ = x) :
    prodL s (fun ℓ => leg L cols M Br u ℓ a) = Br.c (k0 s) + Br.c (k1 u s) * Br.ψ₁ (a, x) + Br.c (k2 u s) * Br.ψ₂ (a, x)
      + Br.c (k3 u s) * (Br.ψ₁ (a, x) * Br.ψ₂ (a, x)) := by
  match s with
  | [] => simp only [prodL_nil, k0, k1, k2, k3, Br.c_one, c_zero]; grind
  | [ℓ] =>
    simp only [prodL_cons, prodL_nil, k0, k1, k2, k3, c_zero]
    unfold leg; rw [hs ℓ (by simp)]; grind
  | [ℓ, m] =>
    simp only [prodL_cons, prodL_nil, k0, k1, k2, k3, c_zero]
    have e : ∀ p q : Br.A, p * (q * 1) = p * q := fun p q => by grind
    rw [e, leg_pair L cols M Br u ℓ m a x (hs ℓ (by simp)) (hs m (by simp))]; unfold det2; grind
  | ℓ :: m :: n :: t =>
    simp only [prodL_cons, k0, k1, k2, k3, c_zero]
    generalize prodL t (fun ℓ => leg L cols M Br u ℓ a) = T
    have h2 := leg_pair L cols M Br u ℓ m a x (hs ℓ (by simp)) (hs m (by simp))
    have h3 : (Br.ψ₁ (a, x) * Br.ψ₂ (a, x)) * leg L cols M Br u n a = 0 := by
      have hn : L.att n = x := hs n (by simp)
      unfold leg; rw [hn]
      generalize (u n).1 = r; generalize (u n).2 = s
      have ha := Br.anti₁₂ (a, x) (a, x); have h1 := Br.sq₁ (a, x); have hq := Br.sq₂ (a, x)
      clear h2 hs hn
      generalize Br.ψ₁ (a, x) = p at *; generalize Br.ψ₂ (a, x) = q at *
      calc p * q * (Br.c r * p + Br.c s * q) = p * (q * Br.c r) * p + p * (q * Br.c s) * q := by grind
        _ = p * (Br.c r * q) * p + p * (Br.c s * q) * q := by rw [← Br.c_comm, ← Br.c_comm]
        _ = (p * Br.c r) * (q * p) + (p * Br.c s) * (q * q) := by grind
        _ = (Br.c r * p) * (q * p) + (Br.c s * p) * (q * q) := by rw [← Br.c_comm, ← Br.c_comm]
        _ = Br.c r * (p * q) * p + (Br.c s * p) * (q * q) := by grind
        _ = -(Br.c r * q * (p * p)) + (Br.c s * p) * (q * q) := by rw [ha]; grind
        _ = 0 := by rw [h1, hq]; grind
    calc leg L cols M Br u ℓ a * (leg L cols M Br u m a * (leg L cols M Br u n a * T))
        = (leg L cols M Br u ℓ a * leg L cols M Br u m a) * leg L cols M Br u n a * T := by grind
      _ = Br.c ((u ℓ).1 * (u m).2 - (u ℓ).2 * (u m).1) * ((Br.ψ₁ (a, x) * Br.ψ₂ (a, x)) * leg L cols M Br u n a) * T := by rw [h2]; grind
      _ = _ := by rw [h3]; grind

theorem filter_part {l S : List B} (hl : l.Nodup) (hS : S ∈ subs l) : l.filter (fun e => decide (e ∈ S)) = S := by
  induction l generalizing S with
  | nil => simp [subs] at hS; subst hS; rfl
  | cons b l ih =>
    have hb := List.nodup_cons.mp hl
    simp only [subs, List.mem_append, List.mem_map] at hS
    rcases hS with h | ⟨T, hT, rfl⟩
    · have : b ∉ S := fun h' => hb.1 ((mem_subs_sublist h).subset h')
      rw [List.filter_cons_of_neg (by simpa using this), ih hb.2 h]
    · rw [List.filter_cons_of_pos (by simp)]
      congr 1
      rw [← ih hb.2 hT]
      apply List.filter_congr; intro e he
      have hne : e ≠ b := fun h => hb.1 (h ▸ he)
      have e1 := ih hb.2 hT
      rw [e1]; simp [hne]

/-- the bond ends of the set S, listed bond by bond or site by site -/
theorem ends_perm (hb : L.bonds.Nodup) {S : List B} (hS : S ∈ subs L.bonds) :
    (S.flatMap fun e => [(e, false), (e, true)]).Perm (L.sites.flatMap (ends L S)) := by
  have h := (L.hand.filter fun ℓ => decide (ℓ.1 ∈ S)).symm
  have e1 : ((L.bonds.flatMap fun e => [(e, false), (e, true)]).filter fun ℓ => decide (ℓ.1 ∈ S)) = S.flatMap fun e => [(e, false), (e, true)] := by
    have : ∀ l : List B, ((l.flatMap fun e => [(e, false), (e, true)]).filter fun ℓ => decide (ℓ.1 ∈ S))
        = (l.filter fun e => decide (e ∈ S)).flatMap fun e => [(e, false), (e, true)] := by
      intro l; induction l with
      | nil => rfl
      | cons e l ih =>
        simp only [List.flatMap_cons, List.filter_append, ih]
        by_cases he : e ∈ S
        · rw [List.filter_cons_of_pos (l := l) (by simpa using he)]; simp [he]
        · rw [List.filter_cons_of_neg (l := l) (by simpa using he)]; simp [he]
    rw [this, filter_part hb hS]
  have e2 : ((L.sites.flatMap L.inc).filter fun ℓ => decide (ℓ.1 ∈ S)) = L.sites.flatMap (ends L S) := by
    generalize L.sites = l
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.flatMap_cons, List.filter_append, ih]; rfl
  rw [e1, e2] at h; exact h

theorem even_signs {α A : Type} [Ring A] (l : List α) (b : Bool) (f : α → A) (hl : l.length % 2 = 0) :
    prodL l (fun a => sg b * f a) = prodL l f := by
  cases b with
  | false => apply prodL_congr; intro a _; simp [sg]; grind
  | true =>
    have : ∀ l : List α, prodL l (fun a => (sg true : A) * f a) = (if l.length % 2 = 0 then 1 else -1) * prodL l f := by
      intro l; induction l with
      | nil => simp; grind
      | cons a l ih =>
        simp only [prodL_cons, ih, List.length_cons]
        by_cases h : l.length % 2 = 0
        · have h' : ¬ (l.length + 1) % 2 = 0 := by omega
          rw [if_pos h, if_neg h']; simp only [sg, if_true]; grind
        · have h' : (l.length + 1) % 2 = 0 := by omega
          rw [if_neg h, if_pos h']; simp only [sg, if_true]; grind
    rw [this, if_pos hl]; grind

/-- one set of bonds: the integral is a product over the sites of the k-th powers -/
theorem one_set (hb : L.bonds.Nodup) (hk : cols.length % 2 = 0) {S : List B} (hS : S ∈ subs L.bonds) :
    Br.int (prodL S (baryon L cols M Br u)) = prodL L.sites fun x => J M u (ends L S x) ^ cols.length := by
  obtain ⟨b, hperm⟩ := perm_sign (ends_perm L hb hS)
  have h1 : prodL S (baryon L cols M Br u)
      = prodL cols fun a => prodL S fun e => leg L cols M Br u (e, false) a * leg L cols M Br u (e, true) a := by
    unfold baryon
    exact prodL_swap S cols (fun e a => leg L cols M Br u (e, false) a * leg L cols M Br u (e, true) a)
      (fun _ _ _ _ => pair_comm (leg_anti L cols M Br u _ _ _ _) (leg_anti L cols M Br u _ _ _ _)
        (leg_anti L cols M Br u _ _ _ _) (leg_anti L cols M Br u _ _ _ _))
  have h2 : ∀ a, prodL S (fun e => leg L cols M Br u (e, false) a * leg L cols M Br u (e, true) a)
      = sg b * prodL L.sites fun x => prodL (ends L S x) fun ℓ => leg L cols M Br u ℓ a := by
    intro a
    have := hperm Br.A (fun ℓ => leg L cols M Br u ℓ a) (fun i j => leg_anti L cols M Br u _ _ _ _)
    rw [prodL_flatMap, prodL_flatMap] at this
    rw [← this]; apply prodL_congr; intro e _
    simp only [prodL_cons, prodL_nil]; grind
  have h3 : prodL S (baryon L cols M Br u)
      = prodL (points L cols) fun p => prodL (ends L S p.2) fun ℓ => leg L cols M Br u ℓ p.1 := by
    rw [h1, prodL_congr (fun a _ => h2 a), even_signs cols b _ hk]
    unfold points; rw [prodL_flatMap]; apply prodL_congr; intro a _; rw [prodL_map]
  have h4 : ∀ p ∈ points L cols, prodL (ends L S p.2) (fun ℓ => leg L cols M Br u ℓ p.1)
      = Br.c (k0 (ends L S p.2)) + Br.c (k1 u (ends L S p.2)) * Br.ψ₁ p + Br.c (k2 u (ends L S p.2)) * Br.ψ₂ p
        + Br.c (k3 u (ends L S p.2)) * (Br.ψ₁ p * Br.ψ₂ p) := by
    rintro ⟨a, x⟩ hp
    have hx : x ∈ L.sites := by
      simp only [points, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hp
      obtain ⟨_, _, y, hy, _, rfl⟩ := hp; exact hy
    exact local_eq L cols M Br u a x _ (fun ℓ hℓ => L.inc_att x hx ℓ (List.mem_filter.mp hℓ).1)
  rw [h3, prodL_congr h4, Br.int_prod (fun p => k0 (ends L S p.2)) (fun p => k1 u (ends L S p.2)) (fun p => k2 u (ends L S p.2))
    (fun p => k3 u (ends L S p.2))]
  unfold points
  rw [prodL_flatMap, prodL_congr (g := fun _ => prodL L.sites fun x => J M u (ends L S x)) (fun a _ => by
    rw [prodL_map]; apply prodL_congr; intro x _; exact J_eq M u _), prodL_const, ← prodL_pow]

/-- THE EXPANSION: for every even number k of colours and every lattice, the gauge theory at infinite coupling is a sum over sets of
    bonds, and each set gives a product over the sites. -/
theorem gauge_expansion (hreg : ∀ x : R, x + x = 0 → x = 0) (hn : cols.Nodup) (hne : cols ≠ []) (hb : L.bonds.Nodup)
    (hk : cols.length % 2 = 0) :
    Zgauge L cols M Br u G = sumL (subs L.bonds) fun S => prodL L.sites fun x => J M u (ends L S x) ^ cols.length := by
  rw [Zgauge_sum L cols M Br u G hreg hn hne]
  exact sumL_congr fun S hS => one_set L cols M Br u hb hk hS
end Sites
end Twin

/- Part E: lattices with at most three bonds at every site: there the gauge theory is the magnet. -/
namespace Twin
section Magnet
variable {R : Type} [CommRing R] {X : Type} [DecidableEq X]

def upd (s : X → R) (x : X) (v : R) : X → R := fun y => if y = x then v else s y
/-- the sum over all ways to put +1 or -1 on the sites of a list -/
def sumS : List X → ((X → R) → R) → R
  | [], F => F fun _ => 1
  | x :: l, F => sumS l fun s => F (upd s x 1) + F (upd s x (-1))

theorem sumS_add (l : List X) (F H : (X → R) → R) : sumS l (fun s => F s + H s) = sumS l F + sumS l H := by
  induction l generalizing F H with
  | nil => rfl
  | cons x l ih => simp only [sumS]; rw [← ih]; congr 1; funext s; grind
theorem sumS_mul (l : List X) (c : R) (F : (X → R) → R) : sumS l (fun s => c * F s) = c * sumS l F := by
  induction l generalizing F with
  | nil => rfl
  | cons x l ih => simp only [sumS]; rw [← ih]; congr 1; funext s; grind
theorem sumS_zero (l : List X) : sumS l (fun _ => (0 : R)) = 0 := by
  have := sumS_mul l (0 : R) (fun _ => 0)
  have h : (fun _ : X → R => (0 : R) * 0) = fun _ => 0 := by funext; grind
  rw [h] at this; rw [this]; grind
theorem sumS_sumL {α : Type} (l : List X) (m : List α) (F : α → (X → R) → R) :
    sumS l (fun s => sumL m fun a => F a s) = sumL m fun a => sumS l (F a) := by
  induction m with
  | nil => exact sumS_zero l
  | cons a m ih => simp only [sumL_cons]; rw [sumS_add, ih]
theorem sumS_prod (l : List X) (hl : l.Nodup) (h : X → R → R) :
    sumS l (fun s => prodL l fun x => h x (s x)) = prodL l fun x => h x 1 + h x (-1) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx := List.nodup_cons.mp hl
    simp only [sumS, prodL_cons]
    have e : ∀ (s : X → R) v, (prodL l fun y => h y (upd s x v y)) = prodL l fun y => h y (s y) := by
      intro s v; apply prodL_congr; intro y hy
      have : y ≠ x := fun e => hx.1 (e ▸ hy)
      simp only [upd, if_neg this]
    have e0 : ∀ (s : X → R) v, upd s x v x = v := fun s v => by simp [upd]
    simp only [e, e0]
    rw [← ih hx.2, ← sumS_mul]; congr 1; funext s; grind
end Magnet

section Three
variable {R : Type} [CommRing R] {B X C : Type} [DecidableEq B] [DecidableEq C] [DecidableEq X]
variable (L : Lattice B X) (cols : List C) (M : R)
variable (Br : Berezin R (C × X) (points L cols) M) (u : B × Bool → R × R) (G : Gauge R cols)

/-- the magnet: spins ±1 on the sites, weight 1 + t s s' for each bond (that is exp(K s s') / cosh K with t = tanh K) -/
def Zmagnet (t : B → R) : R :=
  sumS L.sites fun s => prodL L.bonds fun e => 1 + t e * (s (L.att (e, false)) * s (L.att (e, true)))

theorem magnet_set (t : B → R) (hs : L.sites.Nodup) (hb : L.bonds.Nodup) {S : List B} (hS : S ∈ subs L.bonds) :
    sumS L.sites (fun s => prodL S fun e => t e * (s (L.att (e, false)) * s (L.att (e, true))))
      = prodL S t * prodL L.sites fun x => if (ends L S x).length % 2 = 0 then 2 else 0 := by
  have h1 : ∀ s : X → R, prodL S (fun e => t e * (s (L.att (e, false)) * s (L.att (e, true))))
      = prodL S t * prodL L.sites fun x => (s x) ^ (ends L S x).length := by
    intro s
    rw [prodL_mul]; congr 1
    have := prodL_perm (ends_perm L hb hS) fun ℓ => s (L.att ℓ)
    rw [prodL_flatMap, prodL_flatMap] at this
    have e1 : prodL S (fun e => prodL [(e, false), (e, true)] fun ℓ => s (L.att ℓ)) = prodL S fun e => s (L.att (e, false)) * s (L.att (e, true)) := by
      apply prodL_congr; intro e _; simp only [prodL_cons, prodL_nil]; grind
    rw [← e1, this]; apply prodL_congr; intro x hx
    rw [← prodL_const]; apply prodL_congr; intro ℓ hℓ
    rw [L.inc_att x hx ℓ (List.mem_filter.mp hℓ).1]
  simp only [h1]
  rw [sumS_mul, sumS_prod L.sites hs fun x v => v ^ (ends L S x).length]
  congr 1; apply prodL_congr; intro x _
  generalize (ends L S x).length = n
  have p1 : ∀ n : Nat, (1 : R) ^ n = 1 := by
    intro n; induction n with
    | zero => grind
    | succ n ih => rw [Semiring.pow_succ, ih]; grind
  have p2 : ∀ n : Nat, (-1 : R) ^ n = if n % 2 = 0 then 1 else -1 := by
    intro n; induction n with
    | zero => simp; grind
    | succ n ih =>
      rw [Semiring.pow_succ, ih]
      by_cases h : n % 2 = 0
      · have h' : ¬ (n + 1) % 2 = 0 := by omega
        rw [if_pos h, if_neg h']; grind
      · have h' : (n + 1) % 2 = 0 := by omega
        rw [if_neg h, if_pos h']; grind
  rw [p1, p2]; split <;> grind

/-- THE THEOREM ON ANY LATTICE WITH AT MOST THREE BONDS AT A SITE. If at every site the k-th power of the determinant of two bond ends
    is M^k g g', then 2^sites times the gauge theory is M^(k sites) times the magnet with t = g g' on each bond. -/
theorem twin_general (g : B × Bool → R) (hreg : ∀ x : R, x + x = 0 → x = 0) (hn : cols.Nodup) (hne : cols ≠ [])
    (hb : L.bonds.Nodup) (hs : L.sites.Nodup) (hk : cols.length % 2 = 0)
    (h3 : ∀ x ∈ L.sites, (L.inc x).length ≤ 3)
    (hg : ∀ x ∈ L.sites, ∀ ℓ m, [ℓ, m].Sublist (L.inc x) → det2 u ℓ m ^ cols.length = M ^ cols.length * (g ℓ * g m)) :
    2 ^ L.sites.length * Zgauge L cols M Br u G
      = (M ^ cols.length) ^ L.sites.length * Zmagnet L fun e => g (e, false) * g (e, true) := by
  have hk0 : cols.length ≠ 0 := by
    intro h; exact hne (List.eq_nil_of_length_eq_zero h)
  have z : (0 : R) ^ cols.length = 0 := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk0; rw [hn, Semiring.pow_succ]; grind
  rw [gauge_expansion L cols M Br u G hreg hn hne hb hk]
  unfold Zmagnet
  simp only [prodL_one_add]
  rw [sumS_sumL, mul_sumL, mul_sumL]
  apply sumL_congr; intro S hS
  rw [magnet_set L _ hs hb hS]
  have e1 : prodL S (fun e => g (e, false) * g (e, true)) = prodL L.sites fun x => prodL (ends L S x) g := by
    have := prodL_perm (ends_perm L hb hS) g
    rw [prodL_flatMap, prodL_flatMap] at this
    rw [← this]; apply prodL_congr; intro e _; simp only [prodL_cons, prodL_nil]; grind
  rw [e1, ← prodL_const, ← prodL_const, ← prodL_mul, ← prodL_mul, ← prodL_mul]
  apply prodL_congr; intro x hx
  have hsub : (ends L S x).Sublist (L.inc x) := List.filter_sublist
  have hlen := Nat.le_trans hsub.length_le (h3 x hx)
  match h : ends L S x with
  | [] => simp only [J, prodL_nil, List.length_nil]; simp; grind
  | [ℓ] => simp only [J, z]; simp; grind
  | [ℓ, m] =>
    rw [h] at hsub
    simp only [J, hg x hx ℓ m hsub, prodL_cons, prodL_nil]; simp; grind
  | [_, _, _] => simp only [J, z]; simp; grind
  | _ :: _ :: _ :: _ :: _ => rw [h] at hlen; simp at hlen
end Three
end Twin

/- Part F: the cubic magnet of any size. Every atom becomes a chain of four points, every point has three bonds, and the bonds point
   to the corners of a tetrahedron. With k = 6n colours the gauge theory is exactly the cubic magnet. -/
namespace Twin

/-! ### The tetrahedron -/
section Tetra
variable {R : Type} [CommRing R] (i r h : R)
/-- the four directions (x,y,z)/√3 -/
def dir : Fin 4 → R × R × R
  | 0 => (1, 1, 1) | 1 => (1, -1, -1) | 2 => (-1, 1, -1) | 3 => (-1, -1, 1)
/-- √3 (1 - t·σ) = U Wᵀ has rank one (r = √3, h = 1/2) -/
def U (c : Fin 4) : R × R := (r - (dir c).2.2, -(dir c).1 - i * (dir c).2.1)
def W (c : Fin 4) : R × R := (1, (-(dir c).1 + i * (dir c).2.1) * (r + (dir c).2.2) * h)

theorem rank_one (hi : i * i = -1) (hr : r * r = 3) (hh : 2 * h = 1) (c : Fin 4) :
    (U i r c).1 * (W i r h c).1 = r - (dir c).2.2 ∧
    (U i r c).1 * (W i r h c).2 = -(dir c).1 + i * (dir c).2.1 ∧
    (U i r c).2 * (W i r h c).1 = -(dir c).1 - i * (dir c).2.1 ∧
    (U i r c).2 * (W i r h c).2 = r + (dir c).2.2 := by
  match c with
  | 0 => simp only [U, W, dir]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  | 1 => simp only [U, W, dir]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  | 2 => simp only [U, W, dir]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  | 3 => simp only [U, W, dir]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- the sixth power of every determinant splits into one factor for each of the two bonds -/
def gU : Fin 4 → R
  | 0 => (96 * r - 160) * (1 + i) | 1 => (96 * r + 160) * (1 - i) | 2 => -((96 * r + 160) * (1 - i)) | 3 => -((96 * r - 160) * (1 + i))
def gW : Fin 4 → R
  | 0 => (12 * r + 20) * (1 - i) | 1 => (12 * r - 20) * (1 + i) | 2 => -((12 * r - 20) * (1 + i)) | 3 => -((12 * r + 20) * (1 - i))
theorem g_bond (hi : i * i = -1) (hr : r * r = 3) (c : Fin 4) : gU i r c * gW i r c = 512 := by
  match c with
  | 0 => simp only [gU, gW]; grind
  | 1 => simp only [gU, gW]; grind
  | 2 => simp only [gU, gW]; grind
  | 3 => simp only [gU, gW]; grind

theorem six (x y : R) (h1 : x * x = y) (z : R) (h2 : y * y * y = z) : x ^ 6 = z := by grind
def dt (p q : R × R) : R := p.1 * q.2 - p.2 * q.1

theorem sixU (hi : i * i = -1) (hr : r * r = 3) (c d : Fin 4) (hcd : c ≠ d) :
    dt (U i r c) (U i r d) ^ 6 = gU i r c * gU i r d := by
  match c, d with
  | 0, 0 => exact absurd rfl hcd
  | 1, 1 => exact absurd rfl hcd
  | 2, 2 => exact absurd rfl hcd
  | 3, 3 => exact absurd rfl hcd
  | 0, 1 => simp only [dt, U, gU, dir]; grind
  | 0, 2 => simp only [dt, U, gU, dir]; grind
  | 0, 3 => simp only [dt, U, gU, dir]; grind
  | 1, 0 => simp only [dt, U, gU, dir]; grind
  | 1, 2 => simp only [dt, U, gU, dir]; grind
  | 1, 3 => simp only [dt, U, gU, dir]; grind
  | 2, 0 => simp only [dt, U, gU, dir]; grind
  | 2, 1 => simp only [dt, U, gU, dir]; grind
  | 2, 3 => simp only [dt, U, gU, dir]; grind
  | 3, 0 => simp only [dt, U, gU, dir]; grind
  | 3, 1 => simp only [dt, U, gU, dir]; grind
  | 3, 2 => simp only [dt, U, gU, dir]; grind
theorem sixW (hi : i * i = -1) (hr : r * r = 3) (hh : 2 * h = 1) (c d : Fin 4) (hcd : c ≠ d) :
    dt (W i r h c) (W i r h d) ^ 6 = gW i r c * gW i r d := by
  match c, d with
  | 0, 0 => exact absurd rfl hcd
  | 1, 1 => exact absurd rfl hcd
  | 2, 2 => exact absurd rfl hcd
  | 3, 3 => exact absurd rfl hcd
  | 0, 1 => simp only [dt, W, gW, dir]; grind
  | 0, 2 => simp only [dt, W, gW, dir]; grind
  | 0, 3 => simp only [dt, W, gW, dir]; grind
  | 1, 0 => simp only [dt, W, gW, dir]; grind
  | 1, 2 => simp only [dt, W, gW, dir]; grind
  | 1, 3 => simp only [dt, W, gW, dir]; grind
  | 2, 0 => simp only [dt, W, gW, dir]; grind
  | 2, 1 => simp only [dt, W, gW, dir]; grind
  | 2, 3 => simp only [dt, W, gW, dir]; grind
  | 3, 0 => simp only [dt, W, gW, dir]; grind
  | 3, 1 => simp only [dt, W, gW, dir]; grind
  | 3, 2 => simp only [dt, W, gW, dir]; grind
end Tetra
end Twin

/- Part G: the cubic lattice with chains of four points, and the final theorem. -/
namespace Twin

/-- the atoms of the magnet and the steps in the three directions. Any finite set of atoms on which the three steps are one-to-one
    is allowed: a periodic box of any size Lx × Ly × Lz is one example. -/
structure Box (V : Type) where
  verts : List V
  nodup : verts.Nodup
  fwd : Fin 3 → V → V
  bwd : Fin 3 → V → V
  fwd_bwd : ∀ μ, ∀ v ∈ verts, fwd μ (bwd μ v) = v
  bwd_perm : ∀ μ, (verts.map (bwd μ)).Perm verts

section Cubic
variable {V : Type} [DecidableEq V] (X : Box V)

/-- point j of the chain of atom v is (v, j). The bonds of atom v are (v, 0), (v, 1), (v, 2), the chain 0-1-2-3, and (v, 3), (v, 4), (v, 5),
    the bonds of the magnet to the next atoms in the directions x, y, z. -/
def attC : (V × Fin 6) × Bool → V × Fin 4
  | ((v, 0), false) => (v, 0) | ((v, 0), true) => (v, 1)
  | ((v, 1), false) => (v, 2) | ((v, 1), true) => (v, 1)
  | ((v, 2), false) => (v, 2) | ((v, 2), true) => (v, 3)
  | ((v, 3), false) => (v, 0) | ((v, 3), true) => (X.fwd 0 v, 1)
  | ((v, 4), false) => (v, 0) | ((v, 4), true) => (X.fwd 1 v, 3)
  | ((v, 5), false) => (v, 2) | ((v, 5), true) => (X.fwd 2 v, 3)
/-- the three bond ends at each point -/
def incC : V × Fin 4 → List ((V × Fin 6) × Bool)
  | (v, 0) => [((v, 3), false), ((v, 4), false), ((v, 0), false)]
  | (v, 1) => [((v, 0), true), ((v, 1), true), ((X.bwd 0 v, 3), true)]
  | (v, 2) => [((v, 1), false), ((v, 2), false), ((v, 5), false)]
  | (v, 3) => [((v, 2), true), ((X.bwd 1 v, 4), true), ((X.bwd 2 v, 5), true)]
def sitesC : List (V × Fin 4) := X.verts.flatMap fun v => [(v, 0), (v, 1), (v, 2), (v, 3)]
def bondsC : List (V × Fin 6) := X.verts.flatMap fun v => [(v, 0), (v, 1), (v, 2), (v, 3), (v, 4), (v, 5)]

/-! every bond end is listed exactly once -/
theorem flat_split {α β : Type} (l : List α) (f g : α → List β) :
    (l.flatMap fun a => f a ++ g a).Perm (l.flatMap f ++ l.flatMap g) := by
  induction l with
  | nil => exact List.Perm.nil
  | cons a l ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    refine List.Perm.append_left _ ?_
    refine (List.Perm.append_left _ ih).trans ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
theorem flat_perm {α β : Type} (l : List α) (f g : α → List β) (h : ∀ a, (f a).Perm (g a)) : (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => exact List.Perm.nil
  | cons a l ih => simp only [List.flatMap_cons]; exact (h a).append ih
theorem flat_shift {α β : Type} (l : List α) (b : α → α) (hb : (l.map b).Perm l) (f : α → List β) (g : α → β) :
    (l.flatMap fun a => f a ++ [g (b a)]).Perm (l.flatMap fun a => f a ++ [g a]) := by
  refine (flat_split l f fun a => [g (b a)]).trans (List.Perm.trans ?_ (flat_split l f fun a => [g a]).symm)
  refine List.Perm.append_left _ ?_
  have e : ∀ (l : List α) (q : α → β), (l.flatMap fun a => [q a]) = l.map q := by
    intro l q; induction l with
    | nil => rfl
    | cons a l ih => simp only [List.flatMap_cons, List.map_cons, ih]; rfl
  rw [e l fun a => g (b a), e l g]
  have := hb.map g
  rw [List.map_map] at this; exact this

/-- the twelve bond ends, by number: 2j for the first end of bond j and 2j+1 for the second -/
def ed (w : Fin 3 → V) (v : V) : Fin 12 → (V × Fin 6) × Bool
  | 0 => ((v, 0), false) | 1 => ((v, 0), true) | 2 => ((v, 1), false) | 3 => ((v, 1), true) | 4 => ((v, 2), false) | 5 => ((v, 2), true)
  | 6 => ((v, 3), false) | 7 => ((w 0, 3), true) | 8 => ((v, 4), false) | 9 => ((w 1, 4), true) | 10 => ((v, 5), false) | 11 => ((w 2, 5), true)

theorem handC : ((sitesC X).flatMap (incC X)).Perm ((bondsC X).flatMap fun e => [(e, false), (e, true)]) := by
  have a1 : (sitesC X).flatMap (incC X) = X.verts.flatMap fun v =>
      (([6, 8, 0, 1, 3, 7, 2, 4, 10, 5, 9, 11] : List (Fin 12)).map (ed (fun μ => X.bwd μ v) v)) := by
    unfold sitesC; generalize X.verts = l; induction l with
    | nil => rfl
    | cons v l ih => simp only [List.flatMap_cons, List.flatMap_append, ih]; rfl
  have a2 : ((bondsC X).flatMap fun e => [(e, false), (e, true)]) = X.verts.flatMap fun v =>
      (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List (Fin 12)).map (ed (fun _ => v) v)) := by
    unfold bondsC; generalize X.verts = l; induction l with
    | nil => rfl
    | cons v l ih => simp only [List.flatMap_cons, List.flatMap_append, ih]; rfl
  rw [a1, a2]
  have p1 : ([6, 8, 0, 1, 3, 7, 2, 4, 10, 5, 9, 11] : List (Fin 12)).Perm [6, 8, 0, 1, 3, 2, 4, 10, 5, 7, 9, 11] := by decide
  have p2 : ([6, 8, 0, 1, 3, 2, 4, 10, 5, 7, 9, 11] : List (Fin 12)).Perm [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by decide
  refine (flat_perm _ _ _ fun v => p1.map _).trans (List.Perm.trans ?_ (flat_perm _ _ _ fun v => p2.map _))
  -- the three ends that sit at the next atom are moved back, one direction at a time
  let F : V → List ((V × Fin 6) × Bool) := fun v => [((v, 3), false), ((v, 4), false), ((v, 0), false), ((v, 0), true), ((v, 1), true),
    ((v, 1), false), ((v, 2), false), ((v, 5), false), ((v, 2), true)]
  show (X.verts.flatMap fun v => (F v ++ [((X.bwd 0 v, 3), true)] ++ [((X.bwd 1 v, 4), true)]) ++ [((X.bwd 2 v, 5), true)]).Perm
    (X.verts.flatMap fun v => (F v ++ [((v, 3), true)] ++ [((v, 4), true)]) ++ [((v, 5), true)])
  refine (flat_shift _ _ (X.bwd_perm 2) (fun v => F v ++ [((X.bwd 0 v, 3), true)] ++ [((X.bwd 1 v, 4), true)]) fun v => ((v, 5), true)).trans ?_
  have sw : ∀ (a b c : (V × Fin 6) × Bool) (l : List ((V × Fin 6) × Bool)), (l ++ [a] ++ [b] ++ [c]).Perm (l ++ [a] ++ [c] ++ [b]) := by
    intro a b c l; rw [List.append_assoc (l ++ [a]), List.append_assoc (l ++ [a])]
    exact List.Perm.append_left _ (List.Perm.swap _ _ _)
  refine (flat_perm _ _ _ fun v => sw _ _ _ _).trans ?_
  refine (flat_shift _ _ (X.bwd_perm 1) (fun v => F v ++ [((X.bwd 0 v, 3), true)] ++ [((v, 5), true)]) fun v => ((v, 4), true)).trans ?_
  have sw' : ∀ (a b c : (V × Fin 6) × Bool) (l : List ((V × Fin 6) × Bool)), (l ++ [a] ++ [b] ++ [c]).Perm (l ++ [c] ++ [b] ++ [a]) := by
    intro a b c l; simp only [List.append_assoc]
    refine List.Perm.append_left _ ?_
    exact (List.Perm.swap b a [c]).trans ((List.Perm.cons b (List.Perm.swap c a [])).trans (List.Perm.swap c b [a]))
  refine (flat_perm _ _ _ fun v => sw' _ _ _ _).trans ?_
  refine (flat_shift _ _ (X.bwd_perm 0) (fun v => F v ++ [((v, 4), true)] ++ [((v, 5), true)]) fun v => ((v, 3), true)).trans ?_
  refine flat_perm _ _ _ fun v => ?_
  exact (sw _ _ _ _).trans ((sw' _ _ _ _).trans ((sw _ _ _ _).trans (sw' _ _ _ _)))

theorem mem_sitesC {x : V × Fin 4} : x ∈ sitesC X ↔ x.1 ∈ X.verts := by
  obtain ⟨v, j⟩ := x
  simp only [sitesC, List.mem_flatMap]
  constructor
  · rintro ⟨w, hw, h⟩; simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h <;> (rw [h.1]; exact hw)
  · intro h; refine ⟨v, h, ?_⟩
    match j with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | 3 => simp

/-- the lattice of the gauge theory -/
def cubic : Lattice (V × Fin 6) (V × Fin 4) where
  bonds := bondsC X
  sites := sitesC X
  att := attC X
  inc := incC X
  inc_att := by
    rintro ⟨v, j⟩ hx ℓ hℓ
    have hv : v ∈ X.verts := (mem_sitesC X).mp hx
    match j with
    | 0 => simp only [incC, List.mem_cons, List.not_mem_nil, or_false] at hℓ; rcases hℓ with rfl | rfl | rfl <;> rfl
    | 1 =>
      simp only [incC, List.mem_cons, List.not_mem_nil, or_false] at hℓ
      rcases hℓ with rfl | rfl | rfl
      · rfl
      · rfl
      · simp only [attC, X.fwd_bwd 0 v hv]
    | 2 => simp only [incC, List.mem_cons, List.not_mem_nil, or_false] at hℓ; rcases hℓ with rfl | rfl | rfl <;> rfl
    | 3 =>
      simp only [incC, List.mem_cons, List.not_mem_nil, or_false] at hℓ
      rcases hℓ with rfl | rfl | rfl
      · rfl
      · simp only [attC, X.fwd_bwd 1 v hv]
      · simp only [attC, X.fwd_bwd 2 v hv]
  hand := handC X

theorem nodup_blocks {β : Type} (l : List V) (hl : l.Nodup) (js : List β) (hj : js.Nodup) : (l.flatMap fun v => js.map fun j => (v, j)).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons v l ih =>
    have hv := List.nodup_cons.mp hl
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨?_, ih hv.2, ?_⟩
    · exact List.Pairwise.map _ (fun a b h e => h (Prod.mk.inj e).2) hj
    · intro x hx y hy e; subst e
      simp only [List.mem_map] at hx; simp only [List.mem_flatMap, List.mem_map] at hy
      obtain ⟨a, _, rfl⟩ := hx; obtain ⟨w, hw, b, _, hb⟩ := hy
      exact hv.1 ((Prod.mk.inj hb).1 ▸ hw)
theorem sites_nodup : (cubic X).sites.Nodup := nodup_blocks X.verts X.nodup [0, 1, 2, 3] (by decide)
theorem bonds_nodup : (cubic X).bonds.Nodup := nodup_blocks X.verts X.nodup [0, 1, 2, 3, 4, 5] (by decide)

section Main
variable {R : Type} [CommRing R]

/-! ### Four points of a chain behave as one spin -/
def chain (s : V × Fin 4 → R) (v : V) : R :=
  (1 + s (v, 0) * s (v, 1)) * (1 + s (v, 2) * s (v, 1)) * (1 + s (v, 2) * s (v, 3))

theorem fuse (l : List V) (hl : l.Nodup) (H : (V × Fin 4 → R) → R) :
    sumS (l.flatMap fun v => [(v, (0 : Fin 4)), (v, 1), (v, 2), (v, 3)]) (fun s => prodL l (chain s) * H s)
      = 8 ^ l.length * sumS l (fun σ => H fun p => σ p.1) := by
  induction l generalizing H with
  | nil => simp only [List.flatMap_nil, sumS, prodL_nil, List.length_nil]; grind
  | cons v l ih =>
    have hv := List.nodup_cons.mp hl
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, sumS, prodL_cons, List.length_cons]
    -- signs of the four points of the first chain
    let up : (V × Fin 4 → R) → R → R → R → R → (V × Fin 4 → R) := fun s a b c d =>
      upd (upd (upd (upd s (v, 3) d) (v, 2) c) (v, 1) b) (v, 0) a
    have key : ∀ (s : V × Fin 4 → R) a b c d, chain (up s a b c d) v * prodL l (chain (up s a b c d)) * H (up s a b c d)
        = ((1 + a * b) * (1 + c * b) * (1 + c * d)) * (prodL l (chain s) * H (up s a b c d)) := by
      intro s a b c d
      have e1 : chain (up s a b c d) v = (1 + a * b) * (1 + c * b) * (1 + c * d) := by simp [chain, up, upd]
      have e2 : prodL l (chain (up s a b c d)) = prodL l (chain s) := by
        apply prodL_congr; intro w hw
        have : w ≠ v := fun e => hv.1 (e ▸ hw)
        simp [chain, up, upd, this]
      rw [e1, e2]; grind
    have k2 := key; simp only [up] at k2
    simp only [k2]
    have e8 : (fun s : V × Fin 4 → R => prodL l (chain s) * (8 * (H (up s 1 1 1 1) + H (up s (-1) (-1) (-1) (-1))))) = _ := rfl
    have ih' := ih hv.2 fun s => 8 * (H (up s 1 1 1 1) + H (up s (-1) (-1) (-1) (-1)))
    have e : (8 : R) ^ (l.length + 1) * sumS l (fun s => (H fun p => upd s v 1 p.1) + H fun p => upd s v (-1) p.1)
        = 8 ^ l.length * sumS l fun σ => 8 * (H (up (fun p => σ p.1) 1 1 1 1) + H (up (fun p => σ p.1) (-1) (-1) (-1) (-1))) := by
      rw [sumS_mul, Semiring.pow_succ]
      have f : ∀ (σ : V → R) (x : R), (fun p : V × Fin 4 => upd σ v x p.1) = up (fun p => σ p.1) x x x x := by
        intro σ x; funext ⟨w, j⟩
        by_cases h : w = v
        · subst h
          match j with
          | 0 => simp [up, upd]
          | 1 => simp [up, upd]
          | 2 => simp [up, upd]
          | 3 => simp [up, upd]
        · simp [up, upd, h]
      simp only [f]; grind
    rw [e, ← ih']
    congr 1; funext s; simp only [up]; grind

/-- the cubic magnet: spins ±1 on the atoms, weight 1 + T σσ' for each of the three bonds of every atom, T = tanh K -/
def Zcube (T : V → Fin 3 → R) : R :=
  sumS X.verts fun σ => prodL X.verts fun v =>
    (1 + T v 0 * (σ v * σ (X.fwd 0 v))) * (1 + T v 1 * (σ v * σ (X.fwd 1 v))) * (1 + T v 2 * (σ v * σ (X.fwd 2 v)))

theorem chain_magnet (t : V × Fin 6 → R) (T : V → Fin 3 → R) (h0 : ∀ v, t (v, 0) = 1) (h1 : ∀ v, t (v, 1) = 1) (h2 : ∀ v, t (v, 2) = 1)
    (h3 : ∀ v, t (v, 3) = T v 0) (h4 : ∀ v, t (v, 4) = T v 1) (h5 : ∀ v, t (v, 5) = T v 2) :
    Zmagnet (cubic X) t = 8 ^ X.verts.length * Zcube X T := by
  unfold Zcube
  rw [← fuse X.verts X.nodup fun s => prodL X.verts fun v =>
    (1 + T v 0 * (s (v, 0) * s (X.fwd 0 v, 0))) * (1 + T v 1 * (s (v, 0) * s (X.fwd 1 v, 0))) * (1 + T v 2 * (s (v, 0) * s (X.fwd 2 v, 0)))]
  -- a chain factor allows to move from any point of a chain to its first point
  have e : ∀ F K : (V × Fin 4 → R) → R, (∀ s, (∀ p, s p = 1 ∨ s p = -1) → F s = K s) → ∀ l : List (V × Fin 4), sumS l F = sumS l K := by
    intro F K hFK l
    have : ∀ (l : List (V × Fin 4)) (F K : (V × Fin 4 → R) → R), (∀ s, (∀ p, s p = 1 ∨ s p = -1) → F s = K s) → sumS l F = sumS l K := by
      intro l; induction l with
      | nil => intro F K h; exact h _ fun _ => Or.inl rfl
      | cons x l ih =>
        intro F K h; simp only [sumS]; apply ih; intro s hs
        have hu : ∀ v : R, (v = 1 ∨ v = -1) → ∀ p, upd s x v p = 1 ∨ upd s x v p = -1 := by
          intro v hv p; unfold upd; split
          · exact hv
          · exact hs p
        rw [h _ (hu 1 (Or.inl rfl)), h _ (hu (-1) (Or.inr rfl))]
    exact this l F K hFK
  refine e _ _ ?_ _
  intro s hs
  show prodL (X.verts.flatMap fun v => [(v, 0), (v, 1), (v, 2), (v, 3), (v, 4), (v, 5)]) _ = _
  rw [prodL_flatMap]
  -- the ends that sit at the next atom: collect the chain factors first
  have g1 : prodL X.verts (fun v => prodL [(v, (0 : Fin 6)), (v, 1), (v, 2), (v, 3), (v, 4), (v, 5)] fun e =>
        1 + t e * (s ((cubic X).att (e, false)) * s ((cubic X).att (e, true))))
      = prodL X.verts (chain s) * prodL X.verts fun v => (1 + T v 0 * (s (v, 0) * s (X.fwd 0 v, 1))) * (1 + T v 1 * (s (v, 0) * s (X.fwd 1 v, 3)))
          * (1 + T v 2 * (s (v, 2) * s (X.fwd 2 v, 3))) := by
    rw [← prodL_mul]; apply prodL_congr; intro v _
    simp only [prodL_cons, prodL_nil, cubic, attC, h0, h1, h2, h3, h4, h5, chain]; grind
  rw [g1]
  by_cases hall : ∀ v ∈ X.verts, s (v, 1) = s (v, 0) ∧ s (v, 2) = s (v, 0) ∧ s (v, 3) = s (v, 0)
  · congr 1; apply prodL_congr; intro v hv
    have hf : ∀ μ, X.fwd μ v ∈ X.verts := by
      intro μ
      have hm : v ∈ X.verts.map (X.bwd μ) := (X.bwd_perm μ).mem_iff.mpr hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
      rw [X.fwd_bwd μ w hw]; exact hw
    rw [(hall _ (hf 0)).1, (hall _ (hf 1)).2.2, (hall _ (hf 2)).2.2, (hall v hv).2.1]
  · have : prodL X.verts (chain s) = 0 := by
      have hex : ∃ v ∈ X.verts, ¬(s (v, 1) = s (v, 0) ∧ s (v, 2) = s (v, 0) ∧ s (v, 3) = s (v, 0)) := by
        apply Classical.byContradiction; intro hn; apply hall; intro v hv
        apply Classical.byContradiction; intro hc; exact hn ⟨v, hv, hc⟩
      obtain ⟨v, hv, hc⟩ := hex
      refine prodL_zero hv ?_
      unfold chain
      rcases hs (v, 0) with a | a <;> rcases hs (v, 1) with b | b <;> rcases hs (v, 2) with c | c <;> rcases hs (v, 3) with d | d <;>
        rw [a, b, c, d] <;> rw [a, b, c, d] at hc <;> first | (exact absurd ⟨rfl, rfl, rfl⟩ hc) | grind
    rw [this]; grind

/-! ### The gauge theory on this lattice -/
/-- A choice of directions (corners of the tetrahedron, 0 to 3) for all bonds is allowed if the three bonds at every point differ. -/
structure Dirs (col : V × Fin 6 → Fin 4) : Prop where
  p0 : ∀ v ∈ X.verts, col (v, 3) ≠ col (v, 4) ∧ col (v, 3) ≠ col (v, 0) ∧ col (v, 4) ≠ col (v, 0)
  p1 : ∀ v ∈ X.verts, col (v, 0) ≠ col (v, 1) ∧ col (v, 0) ≠ col (X.bwd 0 v, 3) ∧ col (v, 1) ≠ col (X.bwd 0 v, 3)
  p2 : ∀ v ∈ X.verts, col (v, 1) ≠ col (v, 2) ∧ col (v, 1) ≠ col (v, 5) ∧ col (v, 2) ≠ col (v, 5)
  p3 : ∀ v ∈ X.verts, col (v, 2) ≠ col (X.bwd 1 v, 4) ∧ col (v, 2) ≠ col (X.bwd 2 v, 5) ∧ col (X.bwd 1 v, 4) ≠ col (X.bwd 2 v, 5)
/-- outer bonds x, y, z in the directions 0, 1, 2; the chain of an atom of kind false is 2, 1, 3 and of kind true 3, 1, 3.
    The two kinds may be mixed in any way, for example alternate from layer to layer. -/
def kinds (kind : V → Bool) : V × Fin 6 → Fin 4
  | (v, 0) => if kind v then 3 else 2 | (_, 1) => 1 | (_, 2) => 3 | (_, 3) => 0 | (_, 4) => 1 | (_, 5) => 2
theorem kinds_ok (kind : V → Bool) : Dirs X (kinds kind) where
  p0 v _ := by simp only [kinds]; cases kind v <;> decide
  p1 v _ := by simp only [kinds]; cases kind v <;> decide
  p2 v _ := by simp only [kinds]; decide
  p3 v _ := by simp only [kinds]; decide
variable (col : V × Fin 6 → Fin 4)
variable (i r h : R)
/-- the combinations of ψ₁, ψ₂ at the two ends: the hopping term of the bond e is str e · ψᵀ ε √3(1 - t·σ) O ψ' -/
def legs (str : V × Fin 6 → R) : (V × Fin 6) × Bool → R × R
  | (e, false) => (str e * (U i r (col e)).2, -(str e * (U i r (col e)).1))
  | (e, true) => W i r h (col e)
def wgt (n : Nat) (str : V × Fin 6 → R) : (V × Fin 6) × Bool → R
  | (e, false) => (str e ^ 6 * gU i r (col e)) ^ n
  | (e, true) => (gW i r (col e)) ^ n

theorem mpow (a b : R) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => grind
  | succ n ih => rw [Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_succ, ih]; grind
theorem powmul (a : R) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => simp; grind
  | succ n ih => rw [Nat.mul_succ, Semiring.pow_add, ih, Semiring.pow_succ]
theorem onepow (n : Nat) : (1 : R) ^ n = 1 := by
  induction n with
  | zero => grind
  | succ n ih => rw [Semiring.pow_succ, ih]; grind

theorem det_ff (hi : i * i = -1) (hr : r * r = 3) (n : Nat) (str : V × Fin 6 → R) (e f : V × Fin 6) (hc : col e ≠ col f) :
    det2 (legs col i r h str) (e, false) (f, false) ^ (6 * n) = wgt col i r n str (e, false) * wgt col i r n str (f, false) := by
  have h1 : det2 (legs col i r h str) (e, false) (f, false) = (str e * str f) * dt (U i r (col e)) (U i r (col f)) := by
    simp only [det2, legs, dt]; grind
  rw [powmul, h1, mpow, sixU i r hi hr _ _ hc]; simp only [wgt]; rw [← mpow]; congr 1; rw [mpow]; grind
theorem det_tt (hi : i * i = -1) (hr : r * r = 3) (hh : 2 * h = 1) (n : Nat) (str : V × Fin 6 → R) (e f : V × Fin 6)
    (hc : col e ≠ col f) :
    det2 (legs col i r h str) (e, true) (f, true) ^ (6 * n) = wgt col i r n str (e, true) * wgt col i r n str (f, true) := by
  have h1 : det2 (legs col i r h str) (e, true) (f, true) = dt (W i r h (col e)) (W i r h (col f)) := rfl
  rw [powmul, h1, sixW i r h hi hr hh _ _ hc]; simp only [wgt]; rw [← mpow]

theorem pairs {α : Type} {a b c x y : α} (hs : [x, y].Sublist [a, b, c]) : (x = a ∧ y = b) ∨ (x = a ∧ y = c) ∨ (x = b ∧ y = c) := by
  cases hs with
  | cons _ h1 =>
    cases h1 with
    | cons _ h2 => have := h2.length_le; simp at this
    | cons_cons _ h2 => right; right; exact ⟨rfl, by simpa using h2⟩
  | cons_cons _ h1 =>
    have : y ∈ [b, c] := by simpa using h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr (Or.inl ⟨rfl, h⟩)

/-- THE THEOREM. Take any ring of numbers with i² = -1, r² = 3, 2h = 1 in which 2 is not a zero divisor (the complex numbers with
    i, √3, 1/2). Take k = 6n colours, n ≥ 1, an average over a group of k × k matrices with determinant one as in `Gauge` (SO(k) with
    Haar's average), one pair ψ₁, ψ₂ per colour and point with mass term ψ₁ψ₂, and on every bond the hopping term
    str · ψᵀ ε √3 (1 - t·σ) O ψ' with (512 str⁶)ⁿ = 1 on the chains and = T on the bonds of the magnet.
    Then 2^(number of atoms) times the partition function of the gauge theory at infinite coupling is the partition function of the
    cubic magnet, for every size of the box and every choice of the couplings T. -/
theorem cubic_twin (hcol : Dirs X col) {C : Type} [DecidableEq C] (cols : List C) (n : Nat) (hk : cols.length = 6 * n) (hn : 0 < n) (hcols : cols.Nodup)
    (Br : Berezin R (C × (V × Fin 4)) (points (cubic X) cols) 1) (G : Gauge R cols)
    (hreg : ∀ x : R, x + x = 0 → x = 0) (hi : i * i = -1) (hr : r * r = 3) (hh : 2 * h = 1)
    (str : V × Fin 6 → R) (T : V → Fin 3 → R)
    (hchain : ∀ v, (512 * str (v, 0) ^ 6) ^ n = 1 ∧ (512 * str (v, 1) ^ 6) ^ n = 1 ∧ (512 * str (v, 2) ^ 6) ^ n = 1)
    (hT : ∀ v, (512 * str (v, 3) ^ 6) ^ n = T v 0 ∧ (512 * str (v, 4) ^ 6) ^ n = T v 1 ∧ (512 * str (v, 5) ^ 6) ^ n = T v 2) :
    2 ^ X.verts.length * Zgauge (cubic X) cols 1 Br (legs col i r h str) G = Zcube X T := by
  have hne : cols ≠ [] := by intro e; rw [e] at hk; simp at hk; omega
  have main := twin_general (cubic X) cols 1 Br (legs col i r h str) G (wgt col i r n str) hreg hcols hne (bonds_nodup X) (sites_nodup X)
    (by rw [hk]; omega)
    (by
      rintro ⟨v, j⟩ _
      match j with
      | 0 => exact Nat.le_refl 3
      | 1 => exact Nat.le_refl 3
      | 2 => exact Nat.le_refl 3
      | 3 => exact Nat.le_refl 3)
    (by
      rintro ⟨v, j⟩ hx ℓ m hs
      have hv : v ∈ X.verts := (mem_sitesC X).mp hx
      rw [hk, onepow]
      have o : ∀ z : R, 1 * z = z := fun z => by grind
      rw [o]
      match j with
      | 0 =>
        rcases pairs hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact det_ff col i r h hi hr n str _ _ (hcol.p0 v hv).1
        · exact det_ff col i r h hi hr n str _ _ (hcol.p0 v hv).2.1
        · exact det_ff col i r h hi hr n str _ _ (hcol.p0 v hv).2.2
      | 1 =>
        rcases pairs hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact det_tt col i r h hi hr hh n str _ _ (hcol.p1 v hv).1
        · exact det_tt col i r h hi hr hh n str _ _ (hcol.p1 v hv).2.1
        · exact det_tt col i r h hi hr hh n str _ _ (hcol.p1 v hv).2.2
      | 2 =>
        rcases pairs hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact det_ff col i r h hi hr n str _ _ (hcol.p2 v hv).1
        · exact det_ff col i r h hi hr n str _ _ (hcol.p2 v hv).2.1
        · exact det_ff col i r h hi hr n str _ _ (hcol.p2 v hv).2.2
      | 3 =>
        rcases pairs hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact det_tt col i r h hi hr hh n str _ _ (hcol.p3 v hv).1
        · exact det_tt col i r h hi hr hh n str _ _ (hcol.p3 v hv).2.1
        · exact det_tt col i r h hi hr hh n str _ _ (hcol.p3 v hv).2.2)
  have ht : ∀ e : V × Fin 6, wgt col i r n str (e, false) * wgt col i r n str (e, true) = (512 * str e ^ 6) ^ n := by
    intro e; simp only [wgt]; rw [← mpow]; congr 1
    calc str e ^ 6 * gU i r (col e) * gW i r (col e) = str e ^ 6 * (gU i r (col e) * gW i r (col e)) := by grind
      _ = _ := by rw [g_bond i r hi hr]; grind
  have hm := chain_magnet X (fun e => wgt col i r n str (e, false) * wgt col i r n str (e, true)) T
    (fun v => by rw [ht]; exact (hchain v).1) (fun v => by rw [ht]; exact (hchain v).2.1) (fun v => by rw [ht]; exact (hchain v).2.2)
    (fun v => by rw [ht]; exact (hT v).1) (fun v => by rw [ht]; exact (hT v).2.1) (fun v => by rw [ht]; exact (hT v).2.2)
  rw [hm, onepow, onepow] at main
  have hlen : (cubic X).sites.length = 4 * X.verts.length := by
    show (X.verts.flatMap _).length = _
    generalize X.verts = l; induction l with
    | nil => rfl
    | cons v l ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]; omega
  rw [hlen] at main
  -- 2^(4N) Z = 8^N Zcube, and 8 is not a zero divisor
  have canc : ∀ (N : Nat) (a b : R), 8 ^ N * a = 8 ^ N * b → a = b := by
    intro N; induction N with
    | zero => intro a b hab; grind
    | succ N ih =>
      intro a b hab; rw [Semiring.pow_succ] at hab
      have h8 : (8 : R) * a = 8 * b := ih (8 * a) (8 * b) (by grind)
      have q1 : (a - b) + (a - b) + ((a - b) + (a - b)) + ((a - b) + (a - b) + ((a - b) + (a - b))) = 0 := by grind
      have q2 := hreg _ (hreg _ (hreg _ q1))
      grind
  apply canc X.verts.length
  have e16 : (2 : R) ^ (4 * X.verts.length) = 8 ^ X.verts.length * 2 ^ X.verts.length := by
    rw [powmul, ← mpow]; congr 1; grind
  rw [e16] at main; grind
end Main
end Cubic
end Twin

/- Part H: the assumptions of the theorem can be met. The integral exists (part B), a gauge group exists, the periodic box exists,
   and the numbers i, √3, 1/2 exist. -/
namespace Twin

/-! ### Determinant one in the usual sense -/
theorem det_two {R : Type} [CommRing R] (m : Fin 2 → Fin 2 → R) (hd : m 0 0 * m 1 1 - m 0 1 * m 1 0 = 1) : DetOne [0, 1] m := by
  intro A _ c hadd hmul h1 hc η ha hs
  simp only [prodL_cons, prodL_nil, sumL_cons, sumL_nil]
  have e1 : ∀ x : A, x * 1 = x := fun x => by grind
  have e0 : ∀ x : A, x + 0 = x := fun x => by grind
  simp only [e1, e0, Semiring.left_distrib, Semiring.right_distrib, cc hmul hc, hs]
  have h10 := ha 1 0
  have hneg : c (-(m 0 1 * m 1 0)) = -c (m 0 1 * m 1 0) := by
    have q := hadd (-(m 0 1 * m 1 0)) (m 0 1 * m 1 0)
    have q0 := hadd 0 0
    have z1 : -(m 0 1 * m 1 0) + m 0 1 * m 1 0 = 0 := by grind
    have z2 : (0 : R) + 0 = 0 := by grind
    rw [z1] at q; rw [z2] at q0; grind
  have key : c (m 0 0 * m 1 1) + -c (m 0 1 * m 1 0) = 1 := by
    rw [← hneg, ← hadd, ← h1]; congr 1; grind
  rw [h10]
  calc _ = (c (m 0 0 * m 1 1) + -c (m 0 1 * m 1 0)) * (η 0 * η 1) := by grind
    _ = _ := by rw [key]; grind

/-! ### A gauge group: diagonal signs with product one. It lies in SO(k), and the theorem gives the same answer for it as for SO(k). -/
section Signs
variable {R : Type} [CommRing R] (h : R) (hh : 2 * h = 1) {C : Type} [DecidableEq C]
def updB (s : C → Bool) (x : C) (v : Bool) : C → Bool := fun y => if y = x then v else s y
def avgB : List C → ((C → Bool) → R) → R
  | [], f => f fun _ => false
  | x :: l, f => avgB l fun s => h * (f (updB s x true) + f (updB s x false))
def tog (x : C) (s : C → Bool) : C → Bool := updB s x (!s x)
theorem avgB_add (l : List C) (f g : (C → Bool) → R) : avgB h l (fun s => f s + g s) = avgB h l f + avgB h l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons x l ih => simp only [avgB]; rw [← ih]; congr 1; funext s; grind
theorem avgB_smul (l : List C) (r : R) (f : (C → Bool) → R) : avgB h l (fun s => r * f s) = r * avgB h l f := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih => simp only [avgB]; rw [← ih]; congr 1; funext s; grind
include hh in
theorem avgB_one (l : List C) : avgB h l (fun _ => 1) = 1 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [avgB]; rw [← ih]; congr 1; funext s; grind
theorem avgB_tog (l : List C) (x : C) (hx : x ∈ l) (f : (C → Bool) → R) : avgB h l (fun s => f (tog x s)) = avgB h l f := by
  induction l generalizing f with
  | nil => simp at hx
  | cons y l ih =>
    simp only [avgB]
    by_cases hxy : x = y
    · subst hxy; congr 1; funext s
      have e : ∀ v, tog x (updB s x v) = updB s x (!v) := by
        intro v; funext z; by_cases hz : z = x <;> simp [tog, updB, hz]
      rw [e, e]; simp only [Bool.not_true, Bool.not_false]; grind
    · have hx' : x ∈ l := by rcases List.mem_cons.mp hx with h | h; exact absurd h hxy; exact h
      rw [← ih hx' fun s => h * (f (updB s y true) + f (updB s y false))]
      congr 1; funext s
      have e : ∀ v, tog x (updB s y v) = updB (tog x s) y v := by
        intro v; funext z
        by_cases h1 : z = x
        · subst h1; simp [tog, updB, hxy]
        · simp [tog, updB, h1]
      rw [e, e]
theorem sg_not (b : Bool) : (sg (!b) : R) = -sg b := by cases b <;> simp [sg] <;> grind

variable (a₀ : C) (rest : List C) (hnd : (a₀ :: rest).Nodup)
/-- the sign of row x; the first one is fixed by the product being one -/
def sgn (s : C → Bool) (x : C) : R := if x = a₀ then prodL rest (fun y => sg (s y)) else sg (s x)
def signMat (s : C → Bool) (x y : C) : R := if x = y then sgn a₀ rest s x else 0

include hnd in
theorem sgn_tog (x : C) (hx : x ∈ rest) (s : C → Bool) (y : C) :
    (sgn a₀ rest (tog x s) y : R) = if y = x ∨ y = a₀ then -sgn a₀ rest s y else sgn a₀ rest s y := by
  have h0 := List.nodup_cons.mp hnd
  have hx0 : x ≠ a₀ := fun e => h0.1 (e ▸ hx)
  unfold sgn
  by_cases hy : y = a₀
  · rw [if_pos hy, if_pos hy, if_pos (Or.inr hy)]
    refine prod_flip h0.2 hx ?_ ?_
    · have : tog x s x = !s x := by simp [tog, updB]
      rw [this, sg_not]
    · intro z _ hz; have : tog x s z = s z := by simp [tog, updB, hz]
      rw [this]
  · rw [if_neg hy, if_neg hy]
    by_cases hyx : y = x
    · subst hyx; rw [if_pos (Or.inl rfl)]
      have : tog y s y = !s y := by simp [tog, updB]
      rw [this, sg_not]
    · rw [if_neg (by intro h; exact h.elim hyx hy)]
      have : tog x s y = s y := by simp [tog, updB, hyx]
      rw [this]

def signs : Gauge R (a₀ :: rest) where
  Ω := C → Bool
  mat := signMat a₀ rest
  Good := fun _ => True
  good_const := fun _ => trivial
  good_add := fun _ _ _ _ => trivial
  good_mat := fun _ _ _ _ => trivial
  E := avgB h rest
  E_add := fun f g _ _ => avgB_add h rest f g
  E_smul := avgB_smul h rest
  E_one := avgB_one h hh rest
  flip := by
    intro a ha b hb hab
    have neg : ∀ x : R, - -x = x := fun x => by grind
    have z : (0 : R) = -0 := by grind
    by_cases ha0 : a = a₀
    · have hb' : b ∈ rest := by
        rcases List.mem_cons.mp hb with e | e
        · exact absurd (ha0.trans e.symm) hab
        · exact e
      refine ⟨tog b, fun f => avgB_tog h rest b hb' f, ?_⟩
      intro o x y; unfold signMat; rw [sgn_tog a₀ rest hnd b hb', ha0]
      by_cases hxy : x = y <;> by_cases h1 : x = a₀ <;> by_cases h2 : x = b <;> simp [hxy, h1, h2] <;> grind
    · by_cases hb0 : b = a₀
      · have ha' : a ∈ rest := by
          rcases List.mem_cons.mp ha with e | e
          · exact absurd e ha0
          · exact e
        refine ⟨tog a, fun f => avgB_tog h rest a ha' f, ?_⟩
        intro o x y; unfold signMat; rw [sgn_tog a₀ rest hnd a ha', hb0]
        by_cases hxy : x = y <;> by_cases h1 : x = a₀ <;> by_cases h2 : x = a <;> simp [hxy, h1, h2] <;> grind
      · have ha' : a ∈ rest := by
          rcases List.mem_cons.mp ha with e | e
          · exact absurd e ha0
          · exact e
        have hb' : b ∈ rest := by
          rcases List.mem_cons.mp hb with e | e
          · exact absurd e hb0
          · exact e
        refine ⟨fun s => tog b (tog a s), fun f => ?_, ?_⟩
        · rw [avgB_tog h rest a ha' fun s => f (tog b s)]; exact avgB_tog h rest b hb' f
        · intro o x y; unfold signMat; rw [sgn_tog a₀ rest hnd b hb', sgn_tog a₀ rest hnd a ha']
          by_cases hxy : x = y
          · rw [if_pos hxy, if_pos hxy]
            by_cases h0 : x = a₀
            · have h1 : x ≠ a := fun e => ha0 (e ▸ h0)
              have h2 : x ≠ b := fun e => hb0 (e ▸ h0)
              rw [if_pos (Or.inr h0), if_pos (Or.inr h0), if_neg (fun e => e.elim h1 h2), neg]
            · by_cases h1 : x = a
              · have h2 : x ≠ b := fun e => hab (h1.symm.trans e)
                rw [if_neg (fun e => e.elim h2 h0), if_pos (Or.inl h1), if_pos (Or.inl h1)]
              · by_cases h2 : x = b
                · rw [if_pos (Or.inl h2), if_neg (fun e => e.elim h1 h0), if_pos (Or.inr h2)]
                · rw [if_neg (fun e => e.elim h2 h0), if_neg (fun e => e.elim h1 h0), if_neg (fun e => e.elim h1 h2)]
          · rw [if_neg hxy, if_neg hxy]; split
            · exact z
            · rfl
  det := by
    intro o A _ c hadd hmul h1 hc η _ _
    have c0 : c 0 = 0 := by
      have q := hadd 0 0
      have z : (0 : R) + 0 = 0 := by grind
      rw [z] at q; grind
    -- a row has one entry
    have row : ∀ (l : List C), l.Nodup → ∀ x ∈ l, sumL l (fun y => c (signMat a₀ rest o x y) * η y) = c (sgn a₀ rest o x) * η x := by
      intro l hl x hx; induction l with
      | nil => simp at hx
      | cons y l ih =>
        have hy := List.nodup_cons.mp hl
        simp only [sumL_cons]
        rcases List.mem_cons.mp hx with rfl | hx'
        · rw [sumL_zero]
          · simp only [signMat, if_true]; grind
          · intro w hw; have : x ≠ w := fun e => hy.1 (e ▸ hw)
            simp only [signMat, if_neg this, c0]; grind
        · have : x ≠ y := fun e => hy.1 (e ▸ hx')
          rw [ih hy.2 hx']; simp only [signMat, if_neg this, c0]; grind
    rw [prodL_congr fun x hx => row _ hnd x hx]
    have pull : ∀ (l : List C) (f : C → R), prodL l (fun x => c (f x) * η x) = c (prodL l f) * prodL l η := by
      intro l f; induction l with
      | nil => simp only [prodL_nil, h1]; grind
      | cons x l ih => simp only [prodL_cons, ih]; rw [cc hmul hc]
    rw [pull]
    have h0 := List.nodup_cons.mp hnd
    have hp : prodL (a₀ :: rest) (sgn a₀ rest o) = (1 : R) := by
      simp only [prodL_cons]
      have e1 : (sgn a₀ rest o a₀ : R) = prodL rest fun y => sg (o y) := by simp [sgn]
      have e2 : prodL rest (sgn a₀ rest o) = (prodL rest fun y => sg (o y) : R) := by
        apply prodL_congr; intro y hy; have : y ≠ a₀ := fun e => h0.1 (e ▸ hy)
        simp [sgn, this]
      rw [e1, e2, ← prodL_mul]
      have : ∀ y : C, (sg (o y) : R) * sg (o y) = 1 := by intro y; cases o y <;> simp [sg] <;> grind
      simp only [this]; rw [prodL_const]; exact onepow _
    rw [hp, h1]; grind
end Signs

/-! ### The periodic box of any size -/
theorem fin_sub_add {L : Nat} [NeZero L] (x : Fin L) : x - 1 + 1 = x := by grind
theorem fin_add_sub {L : Nat} [NeZero L] (x : Fin L) : x + 1 - 1 = x := by grind
def torus (Lx Ly Lz : Nat) [NeZero Lx] [NeZero Ly] [NeZero Lz] : Box (Fin Lx × Fin Ly × Fin Lz) where
  verts := (List.finRange Lx).flatMap fun x => ((List.finRange Ly).flatMap fun y => (List.finRange Lz).map fun z => (y, z)).map fun p => (x, p)
  nodup := nodup_blocks _ (List.nodup_finRange Lx) _ (nodup_blocks _ (List.nodup_finRange Ly) _ (List.nodup_finRange Lz))
  fwd μ v := match μ with
    | 0 => (v.1 + 1, v.2.1, v.2.2) | 1 => (v.1, v.2.1 + 1, v.2.2) | 2 => (v.1, v.2.1, v.2.2 + 1)
  bwd μ v := match μ with
    | 0 => (v.1 - 1, v.2.1, v.2.2) | 1 => (v.1, v.2.1 - 1, v.2.2) | 2 => (v.1, v.2.1, v.2.2 - 1)
  fwd_bwd μ v _ := by
    obtain ⟨x, y, z⟩ := v
    match μ with
    | 0 => simp [fin_sub_add]
    | 1 => simp [fin_sub_add]
    | 2 => simp [fin_sub_add]
  bwd_perm μ := by
    have full : ∀ v : Fin Lx × Fin Ly × Fin Lz,
        v ∈ (List.finRange Lx).flatMap fun x => ((List.finRange Ly).flatMap fun y => (List.finRange Lz).map fun z => (y, z)).map fun p => (x, p) := by
      rintro ⟨x, y, z⟩; simp [List.mem_flatMap]
    have nd := nodup_blocks _ (List.nodup_finRange Lx) _ (nodup_blocks _ (List.nodup_finRange Ly) (List.finRange Lz) (List.nodup_finRange Lz))
    rw [List.perm_ext_iff_of_nodup]
    · intro v; constructor
      · intro _; exact full v
      · intro _; rw [List.mem_map]
        obtain ⟨x, y, z⟩ := v
        match μ with
        | 0 => exact ⟨(x + 1, y, z), full _, by simp [fin_add_sub]⟩
        | 1 => exact ⟨(x, y + 1, z), full _, by simp [fin_add_sub]⟩
        | 2 => exact ⟨(x, y, z + 1), full _, by simp [fin_add_sub]⟩
    · refine List.Pairwise.map _ (fun a b hab e => hab ?_) nd
      obtain ⟨x, y, z⟩ := a; obtain ⟨x', y', z'⟩ := b
      have inj : ∀ {L : Nat} [NeZero L] {p q : Fin L}, p - 1 = q - 1 → p = q := by
        intro L _ p q e; have := congrArg (· + 1) e; simpa [fin_sub_add] using this
      match μ with
      | 0 => simp only [Prod.mk.injEq] at e ⊢; exact ⟨inj e.1, e.2⟩
      | 1 => simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.1, inj e.2.1, e.2.2⟩
      | 2 => simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.1, e.2.1, inj e.2.2⟩
    · exact nd

theorem points_nodup {B X C : Type} [DecidableEq C] (L : Lattice B X) (hs : L.sites.Nodup) (cols : List C) (hc : cols.Nodup) : (points L cols).Nodup :=
  nodup_blocks cols hc L.sites hs

/-- the theorem with everything built: periodic box of any size, the explicit integral, and any gauge average -/
theorem cubic_twin_box (Lx Ly Lz : Nat) [NeZero Lx] [NeZero Ly] [NeZero Lz] {R : Type} [CommRing R] (i r h : R)
    (hreg : ∀ x : R, x + x = 0 → x = 0) (hi : i * i = -1) (hr : r * r = 3) (hh : 2 * h = 1) (n : Nat) (hn : 0 < n)
    (G : Gauge R (List.finRange (6 * n))) (str : (Fin Lx × Fin Ly × Fin Lz) × Fin 6 → R) (T : Fin Lx × Fin Ly × Fin Lz → Fin 3 → R)
    (kind : Fin Lx × Fin Ly × Fin Lz → Bool)
    (hchain : ∀ v, (512 * str (v, 0) ^ 6) ^ n = 1 ∧ (512 * str (v, 1) ^ 6) ^ n = 1 ∧ (512 * str (v, 2) ^ 6) ^ n = 1)
    (hT : ∀ v, (512 * str (v, 3) ^ 6) ^ n = T v 0 ∧ (512 * str (v, 4) ^ 6) ^ n = T v 1 ∧ (512 * str (v, 5) ^ 6) ^ n = T v 2) :
    2 ^ (torus Lx Ly Lz).verts.length
        * Zgauge (cubic (torus Lx Ly Lz)) (List.finRange (6 * n)) 1
            (model 1 _ (points_nodup _ (sites_nodup _) _ (List.nodup_finRange _))) (legs (kinds kind) i r h str) G
      = Zcube (torus Lx Ly Lz) T :=
  cubic_twin (torus Lx Ly Lz) (kinds kind) i r h (kinds_ok (torus Lx Ly Lz) kind) (List.finRange (6 * n)) n (List.length_finRange) hn (List.nodup_finRange _) _ G hreg hi hr hh str T hchain hT

/-! ### Spin correlations are ratios of the same partition functions -/
section Corr
variable {V : Type} [DecidableEq V] (X : Box V) {R : Type} [CommRing R]
theorem sumS_signs {Y : Type} [DecidableEq Y] (l : List Y) (F K : (Y → R) → R) (h : ∀ s, (∀ p, s p = 1 ∨ s p = -1) → F s = K s) :
    sumS l F = sumS l K := by
  induction l generalizing F K with
  | nil => exact h _ fun _ => Or.inl rfl
  | cons x l ih =>
    simp only [sumS]; apply ih; intro s hs
    have hu : ∀ v : R, (v = 1 ∨ v = -1) → ∀ p, upd s x v p = 1 ∨ upd s x v p = -1 := by
      intro v hv p; unfold upd; split
      · exact hv
      · exact hs p
    rw [h _ (hu 1 (Or.inl rfl)), h _ (hu (-1) (Or.inr rfl))]
/-- the product of σσ' over the marked bonds. If the marked bonds are a path from a to b, this is σ_a σ_b. -/
def line (q : V → Fin 3 → Bool) (f : V → Fin 3 → R) : R := prodL X.verts fun v =>
  (if q v 0 then f v 0 else 1) * (if q v 1 then f v 1 else 1) * (if q v 2 then f v 2 else 1)
/-- With T' = 1/T on the marked bonds: the sum over spins with σσ' inserted on the marked bonds is the product of T over these bonds
    times the partition function of the magnet with T' in place of T there. By `cubic_twin` this is again a partition function of the
    gauge theory, with other hopping strengths along the path. So every spin correlation of the magnet is a ratio of two partition
    functions of the gauge theory. -/
theorem correlation (q : V → Fin 3 → Bool) (T T' : V → Fin 3 → R) (hinv : ∀ v μ, T v μ * T' v μ = 1) :
    sumS X.verts (fun σ => line X q (fun v μ => σ v * σ (X.fwd μ v)) * prodL X.verts fun v =>
        (1 + T v 0 * (σ v * σ (X.fwd 0 v))) * (1 + T v 1 * (σ v * σ (X.fwd 1 v))) * (1 + T v 2 * (σ v * σ (X.fwd 2 v))))
      = line X q T * Zcube X fun v μ => if q v μ then T' v μ else T v μ := by
  unfold Zcube
  rw [← sumS_mul]
  refine sumS_signs _ _ _ fun s hs => ?_
  unfold line
  rw [← prodL_mul, ← prodL_mul]
  apply prodL_congr; intro v _
  have one : ∀ μ, (if q v μ then s v * s (X.fwd μ v) else 1) * (1 + T v μ * (s v * s (X.fwd μ v)))
      = (if q v μ then T v μ else 1) * (1 + (if q v μ then T' v μ else T v μ) * (s v * s (X.fwd μ v))) := by
    intro μ
    have h1 := hinv v μ
    cases q v μ with
    | false => simp only [Bool.false_eq_true, if_false]
    | true =>
      simp only [if_true]
      rcases hs v with a | a <;> rcases hs (X.fwd μ v) with b | b <;> rw [a, b] <;> grind
  have o0 := one 0; have o1 := one 1; have o2 := one 2
  grind
/-- the weight of a bond in the usual form: with w₊ = e^K, w₋ = e^-K, c = cosh K and c T = sinh K -/
theorem boltzmann (c T wp wm : R) (h1 : wp = c + c * T) (h2 : wm = c - c * T) (x : R) :
    (x = 1 → c * (1 + T * x) = wp) ∧ (x = -1 → c * (1 + T * x) = wm) := by
  constructor <;> intro h <;> rw [h] <;> grind
end Corr

/-! ### The numbers exist, too: a small example that Lean can compute, the numbers modulo 73 -/
example : (27 : Fin 73) * 27 = -1 ∧ (21 : Fin 73) * 21 = 3 ∧ (2 : Fin 73) * 37 = 1 ∧ (∀ x : Fin 73, x + x = 0 → x = 0)
    ∧ (512 * (1 : Fin 73) ^ 6) ^ 1 = 1 ∧ (512 * (5 : Fin 73) ^ 6) ^ 1 = 3 := by decide
/-- a control: with k = 6 the powers of the determinants split into one factor per bond, with k = 2, 4 and 8 they do not -/
def splits (k : Nat) : Bool := decide (dt (U (27 : Fin 73) 21 0) (U 27 21 1) ^ k * dt (U 27 21 2) (U 27 21 3) ^ k
  = dt (U (27 : Fin 73) 21 0) (U 27 21 2) ^ k * dt (U 27 21 1) (U 27 21 3) ^ k)
example : splits 6 = true ∧ splits 12 = true ∧ splits 2 = false ∧ splits 4 = false ∧ splits 8 = false := by decide
end Twin

/- Part I: any number of colours. An even number gives a magnet, an odd number gives one free fermion. -/
namespace Twin
section AnyNumber
variable {R : Type} [CommRing R] {B X : Type} [DecidableEq B]

theorem sg_mul_sg {A : Type} [Ring A] (b : Bool) (x : A) : sg b * (sg b * x) = x := by cases b <;> simp [sg] <;> grind

/-- the same sign in front of every colour: it survives only if the number of colours is odd -/
theorem row_signs {α A : Type} [Ring A] (l : List α) (b : Bool) (f : α → A) :
    prodL l (fun a => sg b * f a) = sg (b && decide (l.length % 2 = 1)) * prodL l f := by
  cases b with
  | false => simp only [Bool.false_and]; rw [prodL_congr (g := f) (fun a _ => by simp [sg]; grind)]; simp [sg]; grind
  | true =>
    simp only [Bool.true_and]
    induction l with
    | nil => simp [sg]; grind
    | cons a l ih =>
      simp only [prodL_cons, ih, List.length_cons]
      by_cases h : l.length % 2 = 1
      · have h' : ¬ (l.length + 1) % 2 = 1 := by omega
        simp only [h, h', decide_true, decide_false, sg, if_true, Bool.false_eq_true, if_false]; grind
      · have h' : (l.length + 1) % 2 = 1 := by omega
        simp only [h, h', decide_true, decide_false, sg, if_true, Bool.false_eq_true, if_false]; grind

theorem int_sg {P : Type} {pts : List P} {M : R} (Br : Berezin R P pts M) (b : Bool) (x : Br.A) : Br.int (sg b * x) = sg b * Br.int x := by
  cases b with
  | false => simp only [sg, Bool.false_eq_true, if_false]; rw [show (1 : Br.A) * x = x by grind]; grind
  | true =>
    simp only [sg, if_true]
    have h := Br.int_smul (-1) x
    have h0 := Br.c_add (-1) 1
    have e0 : (-1 : R) + 1 = 0 := by grind
    have z := Br.c_add 0 0
    have e1 : (0 : R) + 0 = 0 := by grind
    rw [e1] at z; rw [e0, Br.c_one] at h0
    have e : Br.c (-1) = -1 := by grind
    rw [e] at h; exact h

/-- One set of bonds, for any number of colours: a sign that depends only on the set, to the power of the number of colours, times a
    product over the sites. -/
theorem one_set_any (L : Lattice B X) (hb : L.bonds.Nodup) {S : List B} (hS : S ∈ subs L.bonds) :
    ∃ b : Bool, ∀ (C : Type) [DecidableEq C] (cols : List C) (M : R) (Br : Berezin R (C × X) (points L cols) M) (u : B × Bool → R × R),
      Br.int (prodL S (baryon L cols M Br u))
        = sg (b && decide (cols.length % 2 = 1)) * prodL L.sites fun x => J M u (ends L S x) ^ cols.length := by
  obtain ⟨b, hperm⟩ := perm_sign (ends_perm L hb hS)
  refine ⟨b, fun C _ cols M Br u => ?_⟩
  have h1 : prodL S (baryon L cols M Br u)
      = prodL cols fun a => prodL S fun e => leg L cols M Br u (e, false) a * leg L cols M Br u (e, true) a := by
    unfold baryon
    exact prodL_swap S cols (fun e a => leg L cols M Br u (e, false) a * leg L cols M Br u (e, true) a)
      (fun _ _ _ _ => pair_comm (leg_anti L cols M Br u _ _ _ _) (leg_anti L cols M Br u _ _ _ _)
        (leg_anti L cols M Br u _ _ _ _) (leg_anti L cols M Br u _ _ _ _))
  have h2 : ∀ a, prodL S (fun e => leg L cols M Br u (e, false) a * leg L cols M Br u (e, true) a)
      = sg b * prodL L.sites fun x => prodL (ends L S x) fun ℓ => leg L cols M Br u ℓ a := by
    intro a
    have := hperm Br.A (fun ℓ => leg L cols M Br u ℓ a) (fun i j => leg_anti L cols M Br u _ _ _ _)
    rw [prodL_flatMap, prodL_flatMap] at this
    rw [← this]; apply prodL_congr; intro e _
    simp only [prodL_cons, prodL_nil]; grind
  have h3 : prodL S (baryon L cols M Br u)
      = sg (b && decide (cols.length % 2 = 1)) * prodL (points L cols) fun p => prodL (ends L S p.2) fun ℓ => leg L cols M Br u ℓ p.1 := by
    rw [h1, prodL_congr (fun a _ => h2 a), row_signs cols b]
    unfold points; rw [prodL_flatMap]; congr 1; apply prodL_congr; intro a _; rw [prodL_map]
  have h4 : ∀ p ∈ points L cols, prodL (ends L S p.2) (fun ℓ => leg L cols M Br u ℓ p.1)
      = Br.c (k0 (ends L S p.2)) + Br.c (k1 u (ends L S p.2)) * Br.ψ₁ p + Br.c (k2 u (ends L S p.2)) * Br.ψ₂ p
        + Br.c (k3 u (ends L S p.2)) * (Br.ψ₁ p * Br.ψ₂ p) := by
    rintro ⟨a, x⟩ hp
    have hx : x ∈ L.sites := by
      simp only [points, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hp
      obtain ⟨_, _, y, hy, _, rfl⟩ := hp; exact hy
    exact local_eq L cols M Br u a x _ (fun ℓ hℓ => L.inc_att x hx ℓ (List.mem_filter.mp hℓ).1)
  rw [h3, int_sg, prodL_congr h4, Br.int_prod (fun p => k0 (ends L S p.2)) (fun p => k1 u (ends L S p.2)) (fun p => k2 u (ends L S p.2))
    (fun p => k3 u (ends L S p.2))]
  unfold points
  rw [prodL_flatMap, prodL_congr (g := fun _ => prodL L.sites fun x => J M u (ends L S x)) (fun a _ => by
    rw [prodL_map]; apply prodL_congr; intro x _; exact J_eq M u _), prodL_const, ← prodL_pow]

/-- one free fermion: one colour and no gauge field -/
def Zfree (L : Lattice B X) (M : R) (Br : Berezin R (Unit × X) (points L [()]) M) (u : B × Bool → R × R) : R :=
  Br.int (prodL L.bonds fun e => 1 + leg L [()] M Br u (e, false) () * leg L [()] M Br u (e, true) ())

/-- ODD NUMBERS OF COLOURS: the gauge theory at infinite coupling is one free fermion. Its mass is M^k, and the determinants of its
    hopping terms at every site are the k-th powers of the old ones. -/
theorem odd_is_free {C : Type} [DecidableEq C] (L : Lattice B X) (cols : List C) (M : R) (Br : Berezin R (C × X) (points L cols) M)
    (u : B × Bool → R × R) (G : Gauge R cols) (Br₁ : Berezin R (Unit × X) (points L [()]) (M ^ cols.length)) (u₁ : B × Bool → R × R)
    (hreg : ∀ x : R, x + x = 0 → x = 0) (hn : cols.Nodup) (hb : L.bonds.Nodup) (hk : cols.length % 2 = 1)
    (hu : ∀ x ∈ L.sites, ∀ ℓ m, [ℓ, m].Sublist (L.inc x) → det2 u₁ ℓ m = det2 u ℓ m ^ cols.length) :
    Zgauge L cols M Br u G = Zfree L (M ^ cols.length) Br₁ u₁ := by
  have hne : cols ≠ [] := by intro e; rw [e] at hk; simp at hk
  rw [Zgauge_sum L cols M Br u G hreg hn hne]
  have h1 : Zfree L (M ^ cols.length) Br₁ u₁ = sumL (subs L.bonds) fun S => Br₁.int (prodL S (baryon L [()] (M ^ cols.length) Br₁ u₁)) := by
    unfold Zfree
    have e : ∀ e, leg L [()] (M ^ cols.length) Br₁ u₁ (e, false) () * leg L [()] (M ^ cols.length) Br₁ u₁ (e, true) ()
        = baryon L [()] (M ^ cols.length) Br₁ u₁ e := by
      intro e; unfold baryon; simp only [prodL_cons, prodL_nil]; grind
    simp only [e, prodL_one_add]
    generalize subs L.bonds = l
    induction l with
    | nil =>
      have := Br₁.int_add 0 0
      have h0 : (0 : Br₁.A) + 0 = 0 := by grind
      rw [h0] at this; simp only [sumL_nil]; grind
    | cons s l ih => simp only [sumL_cons, Br₁.int_add, ih]
  rw [h1]; apply sumL_congr; intro S hS
  obtain ⟨b, h⟩ := one_set_any (R := R) L hb hS
  rw [h C cols M Br u, h Unit [()] _ Br₁ u₁]
  have o1 : decide (cols.length % 2 = 1) = true := by simp [hk]
  have o2 : decide (([()] : List Unit).length % 2 = 1) = true := by decide
  rw [o1, o2]; congr 1; apply prodL_congr; intro x hx
  have hk0 : cols.length ≠ 0 := by omega
  have z : (0 : R) ^ cols.length = 0 := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk0; rw [hn, Semiring.pow_succ]; grind
  have p1 : ∀ y : R, y ^ ([()] : List Unit).length = y := by intro y; show y ^ 1 = y; grind
  rw [p1]
  have hsub : (ends L S x).Sublist (L.inc x) := List.filter_sublist
  match h : ends L S x with
  | [] => simp only [J]
  | [ℓ] => simp only [J, z]
  | [ℓ, m] => rw [h] at hsub; simp only [J]; exact (hu x hx ℓ m hsub).symm
  | _ :: _ :: _ :: _ => simp only [J, z]

/-- the spinors that `odd_is_free` asks for exist at every site with at most three bonds, if one determinant can be divided by -/
theorem three_spinors (w12 w13 w23 v : R) (hv : w12 * v = 1) :
    dt ((1, 0) : R × R) (0, w12) = w12 ∧ dt ((1, 0) : R × R) (-(w23 * v), w13) = w13 ∧ dt ((0, w12) : R × R) (-(w23 * v), w13) = w23 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [dt] <;> grind
end AnyNumber
end Twin

/- Part J: spins are baryons. On every lattice with at most three bonds at a site, all colours together at one point behave as a spin. -/
namespace Twin
section Spins
variable {R : Type} [CommRing R] {B X C : Type} [DecidableEq B] [DecidableEq C] [DecidableEq X]
variable (L : Lattice B X) (cols : List C) (M : R)
variable (Br : Berezin R (C × X) (points L cols) M) (u : B × Bool → R × R) (G : Gauge R cols)

/-- `twin_general` for one set of bonds -/
theorem twin_term (g : B × Bool → R) (hne : cols ≠ []) (hb : L.bonds.Nodup) (hs : L.sites.Nodup) (hk : cols.length % 2 = 0)
    (h3 : ∀ x ∈ L.sites, (L.inc x).length ≤ 3)
    (hg : ∀ x ∈ L.sites, ∀ ℓ m, [ℓ, m].Sublist (L.inc x) → det2 u ℓ m ^ cols.length = M ^ cols.length * (g ℓ * g m))
    {S : List B} (hS : S ∈ subs L.bonds) :
    2 ^ L.sites.length * Br.int (prodL S (baryon L cols M Br u))
      = (M ^ cols.length) ^ L.sites.length
        * sumS L.sites fun s => prodL S fun e => g (e, false) * g (e, true) * (s (L.att (e, false)) * s (L.att (e, true))) := by
  have hk0 : cols.length ≠ 0 := by intro h; exact hne (List.eq_nil_of_length_eq_zero h)
  have z : (0 : R) ^ cols.length = 0 := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk0; rw [hn, Semiring.pow_succ]; grind
  rw [one_set L cols M Br u hb hk hS, magnet_set L (fun e => g (e, false) * g (e, true)) hs hb hS]
  have e1 : prodL S (fun e => g (e, false) * g (e, true)) = prodL L.sites fun x => prodL (ends L S x) g := by
    have := prodL_perm (ends_perm L hb hS) g
    rw [prodL_flatMap, prodL_flatMap] at this
    rw [← this]; apply prodL_congr; intro e _; simp only [prodL_cons, prodL_nil]; grind
  rw [e1, ← prodL_const, ← prodL_const, ← prodL_mul, ← prodL_mul, ← prodL_mul]
  apply prodL_congr; intro x hx
  have hsub : (ends L S x).Sublist (L.inc x) := List.filter_sublist
  have hlen := Nat.le_trans hsub.length_le (h3 x hx)
  match h : ends L S x with
  | [] => simp only [J, prodL_nil, List.length_nil]; simp; grind
  | [ℓ] => simp only [J, z]; simp; grind
  | [ℓ, m] =>
    rw [h] at hsub
    simp only [J, hg x hx ℓ m hsub, prodL_cons, prodL_nil]; simp; grind
  | [_, _, _] => simp only [J, z]; simp; grind
  | _ :: _ :: _ :: _ :: _ => rw [h] at hlen; simp at hlen

theorem nil_mem_subs {α : Type} (l : List α) : [] ∈ subs l := by
  induction l with
  | nil => simp [subs]
  | cons a l ih => simp only [subs, List.mem_append]; exact Or.inl ih
theorem self_mem_subs {α : Type} (l : List α) : l ∈ subs l := by
  induction l with
  | nil => simp [subs]
  | cons a l ih => simp only [subs, List.mem_append, List.mem_map]; exact Or.inr ⟨_, ih, rfl⟩
theorem append_mem_subs {α : Type} {F P S l : List α} (hP : P ∈ subs F) (h : S ∈ subs l) : P ++ S ∈ subs (F ++ l) := by
  induction F generalizing P with
  | nil => simp [subs] at hP; subst hP; exact h
  | cons a F ih =>
    simp only [List.cons_append, subs, List.mem_append, List.mem_map] at hP ⊢
    rcases hP with hP | ⟨Q, hQ, rfl⟩
    · exact Or.inl (ih hP)
    · exact Or.inr ⟨_, ih hQ, rfl⟩

theorem int_sumL {P ι : Type} {pts : List P} (Br : Berezin R P pts M) (l : List ι) (f : ι → Br.A) :
    Br.int (sumL l f) = sumL l fun s => Br.int (f s) := by
  induction l with
  | nil =>
    have := Br.int_add 0 0
    have h0 : (0 : Br.A) + 0 = 0 := by grind
    rw [h0] at this; simp only [sumL_nil]; grind
  | cons s l ih => simp only [sumL_cons, Br.int_add, ih]

/-- SPINS ARE BARYONS. The bonds of the lattice are split into a list F and a list l. The gauge theory and the magnet live on l only. The
    bonds of F only mark pairs of points. For every bond e of a part P of F the k fermions at its first end and the k fermions at its second end
    are inserted: B_x B_y with B_x = ∏_a ξ_a. In the magnet this is the product of the two spins s_x s_y, times the number g g' of that bond.
    With F = P = [] this is `twin_general`. -/
theorem spins_are_baryons (g : B × Bool → R) (hreg : ∀ x : R, x + x = 0 → x = 0) (hn : cols.Nodup) (hne : cols ≠ [])
    (hb : L.bonds.Nodup) (hs : L.sites.Nodup) (hk : cols.length % 2 = 0)
    (h3 : ∀ x ∈ L.sites, (L.inc x).length ≤ 3)
    (hg : ∀ x ∈ L.sites, ∀ ℓ m, [ℓ, m].Sublist (L.inc x) → det2 u ℓ m ^ cols.length = M ^ cols.length * (g ℓ * g m))
    (F l : List B) (hF : L.bonds = F ++ l) {P : List B} (hP : P ∈ subs F) :
    2 ^ L.sites.length * avg L cols M Br u G (prodL P (baryon L cols M Br u)) l
      = (M ^ cols.length) ^ L.sites.length * sumS L.sites fun s =>
          (prodL P fun e => g (e, false) * g (e, true) * (s (L.att (e, false)) * s (L.att (e, true))))
          * prodL l fun e => 1 + g (e, false) * g (e, true) * (s (L.att (e, false)) * s (L.att (e, true))) := by
  rw [avg_eq L cols M Br u G hreg hn hne, prodL_one_add, mul_sumL, int_sumL]
  simp only [prodL_one_add, mul_sumL]
  rw [sumS_sumL, mul_sumL]
  apply sumL_congr; intro S hS
  have := twin_term L cols M Br u g hne hb hs hk h3 hg (S := P ++ S) (by rw [hF]; exact append_mem_subs hP hS)
  simp only [prodL_append] at this
  exact this
end Spins

/- Part K: any three directions in a plane. The angle of a loop is then a multiple of 180 degrees, and every even number of colours will do. -/
section Plane
variable {R : Type} [CommRing R] (ω : R)
/-- 1 - (cos θ σx + sin θ σy) = U Wᵀ for the three angles θ = 0, 120, 240 degrees; ω = exp(120° i) -/
def Up : Fin 3 → R × R | 0 => (1, -1) | 1 => (1, -ω) | 2 => (1, -(ω * ω))
def Wp : Fin 3 → R × R | 0 => (1, -1) | 1 => (1, -(ω * ω)) | 2 => (1, -ω)
def pw : Fin 3 → R | 0 => 1 | 1 => ω | 2 => ω * ω
/-- the hopping matrix 1 - t·σ has the entries 1, -ω̄^d, -ω^d, 1, where ω̄^d ω^d = 1: it is of rank one -/
theorem rank_one_plane (hω : ω * ω + ω + 1 = 0) (d : Fin 3) :
    (Up ω d).1 * (Wp ω d).1 = 1 ∧ (Up ω d).2 * (Wp ω d).2 = 1 ∧ (Up ω d).2 * (Wp ω d).1 = -pw ω d ∧
    (Up ω d).1 * (Wp ω d).2 * pw ω d = -1 := by
  match d with
  | 0 => simp only [Up, Wp, pw]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  | 1 => simp only [Up, Wp, pw]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  | 2 => simp only [Up, Wp, pw]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
def gUp : Fin 3 → R | 0 => ω - ω * ω | 1 => (ω - ω * ω) * ω | 2 => (ω - ω * ω) * (ω * ω)
def gWp : Fin 3 → R | 0 => ω - ω * ω | 1 => (ω - ω * ω) * (ω * ω) | 2 => (ω - ω * ω) * ω
theorem g_plane (hω : ω * ω + ω + 1 = 0) (d : Fin 3) : gUp ω d * gWp ω d = -3 := by
  match d with
  | 0 => simp only [gUp, gWp]; grind
  | 1 => simp only [gUp, gWp]; grind
  | 2 => simp only [gUp, gWp]; grind
theorem twoU (hω : ω * ω + ω + 1 = 0) (c d : Fin 3) (h : c ≠ d) : dt (Up ω c) (Up ω d) ^ 2 = gUp ω c * gUp ω d := by
  match c, d with
  | 0, 0 => exact absurd rfl h
  | 1, 1 => exact absurd rfl h
  | 2, 2 => exact absurd rfl h
  | 0, 1 => simp only [dt, Up, gUp]; grind
  | 0, 2 => simp only [dt, Up, gUp]; grind
  | 1, 0 => simp only [dt, Up, gUp]; grind
  | 1, 2 => simp only [dt, Up, gUp]; grind
  | 2, 0 => simp only [dt, Up, gUp]; grind
  | 2, 1 => simp only [dt, Up, gUp]; grind
theorem twoW (hω : ω * ω + ω + 1 = 0) (c d : Fin 3) (h : c ≠ d) : dt (Wp ω c) (Wp ω d) ^ 2 = gWp ω c * gWp ω d := by
  match c, d with
  | 0, 0 => exact absurd rfl h
  | 1, 1 => exact absurd rfl h
  | 2, 2 => exact absurd rfl h
  | 0, 1 => simp only [dt, Wp, gWp]; grind
  | 0, 2 => simp only [dt, Wp, gWp]; grind
  | 1, 0 => simp only [dt, Wp, gWp]; grind
  | 1, 2 => simp only [dt, Wp, gWp]; grind
  | 2, 0 => simp only [dt, Wp, gWp]; grind
  | 2, 1 => simp only [dt, Wp, gWp]; grind
variable {B : Type} (col : B → Fin 3)
/-- the combinations of ψ₁, ψ₂ at the two ends of the bond e: its hopping term is str e · ψᵀ ε (1 - t·σ) O ψ' -/
def legsP (str : B → R) : B × Bool → R × R
  | (e, false) => (str e * (Up ω (col e)).2, -(str e * (Up ω (col e)).1))
  | (e, true) => Wp ω (col e)
def wgtP (n : Nat) (str : B → R) : B × Bool → R
  | (e, false) => (str e ^ 2 * gUp ω (col e)) ^ n
  | (e, true) => (gWp ω (col e)) ^ n
theorem det_plane (hω : ω * ω + ω + 1 = 0) (n : Nat) (str : B → R) (e f : B) (j : Bool) (hc : col e ≠ col f) :
    det2 (legsP ω col str) (e, j) (f, j) ^ (2 * n) = wgtP ω col n str (e, j) * wgtP ω col n str (f, j) := by
  cases j with
  | false =>
    have h1 : det2 (legsP ω col str) (e, false) (f, false) = (str e * str f) * dt (Up ω (col e)) (Up ω (col f)) := by
      simp only [det2, legsP, dt]; grind
    rw [powmul, h1, mpow, twoU ω hω _ _ hc]; simp only [wgtP]; rw [← mpow]; congr 1; rw [mpow]; grind
  | true =>
    have h1 : det2 (legsP ω col str) (e, true) (f, true) = dt (Wp ω (col e)) (Wp ω (col f)) := rfl
    rw [powmul, h1, twoW ω hω _ _ hc]; simp only [wgtP]; rw [← mpow]
theorem wgt_plane (hω : ω * ω + ω + 1 = 0) (n : Nat) (str : B → R) (e : B) :
    wgtP ω col n str (e, false) * wgtP ω col n str (e, true) = (-3 * str e ^ 2) ^ n := by
  simp only [wgtP]; rw [← mpow]; congr 1
  calc str e ^ 2 * gUp ω (col e) * gWp ω (col e) = str e ^ 2 * (gUp ω (col e) * gWp ω (col e)) := by grind
    _ = _ := by rw [g_plane ω hω]; grind
end Plane
end Twin

/- Part L: every finite network. Every atom becomes a closed ring of points, two points for every bond that ends there. -/
namespace Twin

/-! ### The neighbours in a ring -/
section Cyclic
variable {H : Type} [DecidableEq H]
/-- the last element of p :: l -/
def lastD : H → List H → H
  | p, [] => p
  | _, a :: t => lastD a t
/-- the element before ℓ in a list, p for the first one -/
def prvA (p : H) : List H → H → H
  | [], ℓ => ℓ
  | a :: t, ℓ => if ℓ = a then p else prvA a t ℓ
/-- the element after ℓ in a list, z for the last one -/
def nxtA (z : H) : List H → H → H
  | [], ℓ => ℓ
  | [a], ℓ => if ℓ = a then z else ℓ
  | a :: b :: t, ℓ => if ℓ = a then b else nxtA z (b :: t) ℓ
/-- the neighbours if the list is closed to a ring -/
def prv : List H → H → H
  | [], ℓ => ℓ
  | a :: t, ℓ => prvA (lastD a t) (a :: t) ℓ
def nxt : List H → H → H
  | [], ℓ => ℓ
  | a :: t, ℓ => nxtA a (a :: t) ℓ

theorem lastD_mem (t : List H) (a : H) : lastD a t ∈ a :: t := by
  induction t generalizing a with
  | nil => simp [lastD]
  | cons b t ih => simp only [lastD]; exact List.mem_cons_of_mem _ (ih b)
theorem prvA_mem (t : List H) (p ℓ : H) (h : ℓ ∈ t) : prvA p t ℓ ∈ p :: t := by
  induction t generalizing p with
  | nil => simp at h
  | cons a t ih =>
    simp only [prvA]; split
    · simp
    · rename_i hne
      have : ℓ ∈ t := by rcases List.mem_cons.mp h with e | e; exact absurd e hne; exact e
      exact List.mem_cons_of_mem _ (ih a this)
theorem nxtA_ne (z a : H) (t : List H) (ℓ : H) (h : ℓ ∈ t) (hne : ℓ ≠ a) : nxtA z (a :: t) ℓ = nxtA z t ℓ := by
  cases t with
  | nil => simp at h
  | cons b t => simp only [nxtA, if_neg hne]
theorem nxtA_last (t : List H) (a z : H) (h : (a :: t).Nodup) : nxtA z (a :: t) (lastD a t) = z := by
  induction t generalizing a with
  | nil => simp [nxtA, lastD]
  | cons b t ih =>
    have hn := List.nodup_cons.mp h
    have hm := lastD_mem t b
    simp only [lastD]
    rw [nxtA_ne z a (b :: t) _ hm (fun e => hn.1 (e ▸ hm))]; exact ih b hn.2
theorem nxtA_prvA (t : List H) (a z : H) (h : (a :: t).Nodup) (ℓ : H) (hℓ : ℓ ∈ t) : nxtA z (a :: t) (prvA a t ℓ) = ℓ := by
  induction t generalizing a with
  | nil => simp at hℓ
  | cons b t ih =>
    have hn := List.nodup_cons.mp h
    simp only [prvA]
    by_cases e : ℓ = b
    · subst e; simp [nxtA]
    · rw [if_neg e]
      have hℓ' : ℓ ∈ t := by rcases List.mem_cons.mp hℓ with e' | e'; exact absurd e' e; exact e'
      have hm := prvA_mem t b ℓ hℓ'
      rw [nxtA_ne z a (b :: t) _ hm (fun e' => hn.1 (e' ▸ hm))]; exact ih b hn.2 hℓ'
theorem nxt_prv (l : List H) (h : l.Nodup) (ℓ : H) (hℓ : ℓ ∈ l) : nxt l (prv l ℓ) = ℓ := by
  cases l with
  | nil => simp at hℓ
  | cons a t =>
    simp only [nxt, prv]
    by_cases e : ℓ = a
    · subst e
      have : prvA (lastD ℓ t) (ℓ :: t) ℓ = lastD ℓ t := by simp [prvA]
      rw [this]; exact nxtA_last t ℓ ℓ h
    · have hℓ' : ℓ ∈ t := by rcases List.mem_cons.mp hℓ with e' | e'; exact absurd e' e; exact e'
      have : prvA (lastD a t) (a :: t) ℓ = prvA a t ℓ := by simp [prvA, e]
      rw [this]; exact nxtA_prvA t a a h ℓ hℓ'
theorem map_prvA (t : List H) (a p : H) (h : (a :: t).Nodup) : (a :: t).map (prvA p (a :: t)) ++ [lastD a t] = p :: a :: t := by
  induction t generalizing a p with
  | nil => simp [prvA, lastD]
  | cons b t ih =>
    have hn := List.nodup_cons.mp h
    have e1 : (b :: t).map (prvA p (a :: b :: t)) = (b :: t).map (prvA a (b :: t)) := by
      apply List.map_congr_left; intro x hx
      have : x ≠ a := fun e => hn.1 (e ▸ hx)
      show (if x = a then p else prvA a (b :: t) x) = _
      rw [if_neg this]
    have e2 : prvA p (a :: b :: t) a = p := by simp [prvA]
    rw [List.map_cons, e1, e2]
    show p :: ((b :: t).map (prvA a (b :: t)) ++ [lastD b t]) = _
    rw [ih b a hn.2]
theorem prv_perm (l : List H) (h : l.Nodup) : (l.map (prv l)).Perm l := by
  cases l with
  | nil => exact List.Perm.nil
  | cons a t =>
    have e := map_prvA t a (lastD a t) h
    have p : (lastD a t :: (a :: t).map (prvA (lastD a t) (a :: t))).Perm (lastD a t :: a :: t) := by
      rw [← e]; exact (List.perm_append_comm (l₁ := [lastD a t]))
    exact p.cons_inv
end Cyclic

/-! ### Summing over the spins of one ring -/
section RingSum
variable {R : Type} [CommRing R] {Y : Type} [DecidableEq Y]
/-- the sum over the signs of the sites in a list, the other sites keep the values of s -/
def sumB : List Y → ((Y → R) → R) → (Y → R) → R
  | [], F, s => F s
  | x :: l, F, s => sumB l (fun s' => F (upd s' x 1) + F (upd s' x (-1))) s
theorem sumS_append (l m : List Y) (F : (Y → R) → R) : sumS (l ++ m) F = sumS m fun s => sumB l F s := by
  induction l generalizing F with
  | nil => rfl
  | cons x l ih => simp only [List.cons_append, sumS, sumB, ih]
theorem sumB_congr (l : List Y) (F K : (Y → R) → R) (h : ∀ s, F s = K s) (s : Y → R) : sumB l F s = sumB l K s := by
  have : F = K := funext h
  rw [this]
/-- all sites of the list get the value v -/
def setL (s : Y → R) : List Y → R → Y → R
  | [], _ => s
  | x :: l, v => upd (setL s l v) x v
theorem setL_mem (s : Y → R) (l : List Y) (v : R) (y : Y) (h : y ∈ l) : setL s l v y = v := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    simp only [setL, upd]; split
    · rfl
    · rename_i hne; exact ih (by rcases List.mem_cons.mp h with e | e; exact absurd e hne; exact e)
theorem setL_not_mem (s : Y → R) (l : List Y) (v : R) (y : Y) (h : y ∉ l) : setL s l v y = s y := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.mem_cons, _root_.not_or] at h
    simp only [setL, upd, if_neg h.1]; exact ih h.2

variable {H : Type} [DecidableEq H]
/-- the two points of every bond end -/
def blk (l : List H) : List (H × Bool) := l.flatMap fun ℓ => [(ℓ, false), (ℓ, true)]
theorem mem_blk {l : List H} {y : H × Bool} : y ∈ blk l ↔ y.1 ∈ l := by
  obtain ⟨ℓ, j⟩ := y
  simp only [blk, List.mem_flatMap, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨m, hm, h | h⟩ <;> (rw [h.1]; exact hm)
  · intro h; refine ⟨ℓ, h, ?_⟩; cases j <;> simp
/-- the bonds of an open chain -/
def pathP : List H → (H × Bool → R) → R
  | [], _ => 1
  | [a], s => 1 + s (a, false) * s (a, true)
  | a :: b :: t, s => (1 + s (a, false) * s (a, true)) * (1 + s (b, false) * s (a, true)) * pathP (b :: t) s
theorem pathP_congr (l : List H) (s s' : H × Bool → R) (h : ∀ ℓ ∈ l, ∀ j, s (ℓ, j) = s' (ℓ, j)) : pathP l s = pathP l s' := by
  match l with
  | [] => rfl
  | [a] => simp only [pathP]; rw [h a (by simp), h a (by simp)]
  | a :: b :: t =>
    simp only [pathP]
    rw [h a (by simp), h a (by simp), h b (by simp), pathP_congr (b :: t) s s' (fun ℓ hℓ j => h ℓ (List.mem_cons_of_mem _ hℓ) j)]

theorem path_sum (t : List H) (a : H) (hn : (a :: t).Nodup) (K : (H × Bool → R) → R) (s : H × Bool → R) :
    sumB (blk (a :: t)) (fun s => pathP (a :: t) s * K s) s
      = 2 ^ (2 * t.length + 1) * (K (setL s (blk (a :: t)) 1) + K (setL s (blk (a :: t)) (-1))) := by
  induction t generalizing a K with
  | nil =>
    show sumB [(a, false), (a, true)] _ s = _
    have p : ∀ v w : R, pathP [a] (upd (upd s (a, true) w) (a, false) v) = 1 + v * w := by intro v w; simp [pathP, upd]
    simp only [sumB, p]
    show _ = 2 ^ 1 * (K (upd (upd s (a, true) 1) (a, false) 1) + K (upd (upd s (a, true) (-1)) (a, false) (-1)))
    grind
  | cons b t ih =>
    have h := List.nodup_cons.mp hn
    have hab : a ≠ b := fun e => h.1 (by simp [e])
    -- the function that is left after the sum over the two points of the first bond end
    let K' : (H × Bool → R) → R := fun s => 2 * ((1 + s (b, false)) * K (upd (upd s (a, true) 1) (a, false) 1)
      + (1 - s (b, false)) * K (upd (upd s (a, true) (-1)) (a, false) (-1)))
    have p : ∀ (s : H × Bool → R) (v w : R), pathP (a :: b :: t) (upd (upd s (a, true) w) (a, false) v)
        = (1 + v * w) * (1 + s (b, false) * w) * pathP (b :: t) s := by
      intro s v w
      simp only [pathP]
      rw [pathP_congr (b :: t) (upd (upd s (a, true) w) (a, false) v) s]
      · simp [upd, Ne.symm hab]
      · intro ℓ hℓ j
        have : ℓ ≠ a := fun e => h.1 (e ▸ hℓ)
        simp [upd, this]
    have e1 : sumB (blk (a :: b :: t)) (fun s => pathP (a :: b :: t) s * K s) s = sumB (blk (b :: t)) (fun s => pathP (b :: t) s * K' s) s := by
      show sumB ((a, false) :: (a, true) :: blk (b :: t)) _ s = _
      simp only [sumB, p]
      apply sumB_congr; intro s; simp only [K']; grind
    rw [e1, ih b h.2 K']
    have hm : (b, false) ∈ blk (b :: t) := mem_blk.mpr (by simp)
    simp only [K', setL_mem _ _ _ _ hm, List.length_cons]
    show _ = _ * (K (upd (upd (setL s (blk (b :: t)) 1) (a, true) 1) (a, false) 1)
      + K (upd (upd (setL s (blk (b :: t)) (-1)) (a, true) (-1)) (a, false) (-1)))
    have e2 : (2 : R) ^ (2 * (t.length + 1) + 1) = 2 ^ (2 * t.length + 1) * 4 := by
      rw [show 2 * (t.length + 1) + 1 = (2 * t.length + 1) + 1 + 1 by omega, Semiring.pow_succ, Semiring.pow_succ]; grind
    rw [e2]; grind

/-- the bonds of a closed ring, all infinitely strong -/
def ringP (l : List H) (s : H × Bool → R) : R :=
  prodL l fun ℓ => (1 + s (ℓ, false) * s (ℓ, true)) * (1 + s (nxt l ℓ, false) * s (ℓ, true))
theorem nxt_mem (l : List H) (ℓ : H) (h : ℓ ∈ l) : nxt l ℓ ∈ l := by
  have aux : ∀ (t : List H) (z ℓ : H), ℓ ∈ t → nxtA z t ℓ ∈ z :: t := by
    intro t; induction t with
    | nil => intro z ℓ h; simp at h
    | cons a t ih =>
      intro z ℓ h
      cases t with
      | nil => simp only [nxtA]; split <;> simp_all
      | cons b t =>
        simp only [nxtA]; split
        · simp
        · rename_i hne
          have : ℓ ∈ b :: t := by rcases List.mem_cons.mp h with e | e; exact absurd e hne; exact e
          have := ih z ℓ this
          rcases List.mem_cons.mp this with e | e
          · rw [e]; simp
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)
  cases l with
  | nil => simp at h
  | cons a t => have := aux (a :: t) a ℓ h; simpa [nxt] using this
theorem ringP_congr (l : List H) (s s' : H × Bool → R) (h : ∀ ℓ ∈ l, ∀ j, s (ℓ, j) = s' (ℓ, j)) : ringP l s = ringP l s' := by
  unfold ringP; apply prodL_congr; intro ℓ hℓ
  rw [h ℓ hℓ, h ℓ hℓ, h _ (nxt_mem l ℓ hℓ)]
theorem ringP_eq (a : H) (t : List H) (hn : (a :: t).Nodup) (s : H × Bool → R) :
    ringP (a :: t) s = pathP (a :: t) s * (1 + s (a, false) * s (lastD a t, true)) := by
  have aux : ∀ (t : List H) (a z : H), (a :: t).Nodup →
      (prodL (a :: t) fun ℓ => (1 + s (ℓ, false) * s (ℓ, true)) * (1 + s (nxtA z (a :: t) ℓ, false) * s (ℓ, true)))
        = pathP (a :: t) s * (1 + s (z, false) * s (lastD a t, true)) := by
    intro t; induction t with
    | nil => intro a z _; simp only [prodL_cons, prodL_nil, pathP, nxtA, if_true, lastD]; grind
    | cons b t ih =>
      intro a z hn
      have h := List.nodup_cons.mp hn
      rw [prodL_cons, prodL_congr (g := fun ℓ => (1 + s (ℓ, false) * s (ℓ, true)) * (1 + s (nxtA z (b :: t) ℓ, false) * s (ℓ, true))), ih b z h.2]
      · have : nxtA z (a :: b :: t) a = b := by simp [nxtA]
        rw [this]; simp only [pathP, lastD]; grind
      · intro ℓ hℓ
        rw [nxtA_ne z a (b :: t) ℓ hℓ (fun e => h.1 (e ▸ hℓ))]
  exact aux t a a hn
theorem ring_sum (l : List H) (hl : l ≠ []) (hn : l.Nodup) (K : (H × Bool → R) → R) (s : H × Bool → R) :
    sumB (blk l) (fun s => ringP l s * K s) s = 2 ^ (2 * l.length) * (K (setL s (blk l) 1) + K (setL s (blk l) (-1))) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t =>
    have e : ∀ s : H × Bool → R, ringP (a :: t) s * K s = pathP (a :: t) s * ((1 + s (a, false) * s (lastD a t, true)) * K s) := by
      intro s; rw [ringP_eq a t hn]; grind
    rw [sumB_congr _ _ _ e, path_sum t a hn (fun s => (1 + s (a, false) * s (lastD a t, true)) * K s)]
    have h1 : ∀ v : R, setL s (blk (a :: t)) v (a, false) = v := fun v => setL_mem _ _ _ _ (mem_blk.mpr (by simp))
    have h2 : ∀ v : R, setL s (blk (a :: t)) v (lastD a t, true) = v := fun v => setL_mem _ _ _ _ (mem_blk.mpr (lastD_mem t a))
    simp only [h1, h2, List.length_cons]
    rw [show 2 * (t.length + 1) = (2 * t.length + 1) + 1 by omega, Semiring.pow_succ]; grind
end RingSum
end Twin

/- Part M: the network of rings as a lattice. -/
namespace Twin

/-- the bonds of the decorated network: the old bonds, and two ring bonds for every old bond end -/
inductive DB (B : Type) where
  | out (b : B) | inn (ℓ : B × Bool) | lnk (ℓ : B × Bool)
deriving DecidableEq

section Decorate
variable {B X : Type} [DecidableEq B] [DecidableEq X] (L : Lattice B X)

/-- all bond ends, atom by atom -/
def halfs : List (B × Bool) := L.sites.flatMap L.inc
theorem halfs_nodup (hb : L.bonds.Nodup) : (halfs L).Nodup :=
  L.hand.nodup_iff.mpr (nodup_blocks L.bonds hb [false, true] (by decide))
theorem inc_nodup (hb : L.bonds.Nodup) (x : X) (hx : x ∈ L.sites) : (L.inc x).Nodup := by
  have h := halfs_nodup L hb
  unfold halfs at h
  generalize L.sites = l at *
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    simp only [List.flatMap_cons, List.nodup_append] at h
    rcases List.mem_cons.mp hx with e | e
    · rw [e]; exact h.1
    · exact ih e h.2.1
theorem mem_halfs {ℓ : B × Bool} (h : ℓ ∈ halfs L) : L.att ℓ ∈ L.sites ∧ ℓ ∈ L.inc (L.att ℓ) := by
  simp only [halfs, List.mem_flatMap] at h
  obtain ⟨x, hx, hℓ⟩ := h
  have := L.inc_att x hx ℓ hℓ
  rw [this]; exact ⟨hx, hℓ⟩
theorem bond_ends {b : B} (h : b ∈ L.bonds) (j : Bool) : (b, j) ∈ halfs L := by
  refine L.hand.symm.subset ?_
  simp only [List.mem_flatMap]; exact ⟨b, h, by cases j <;> simp⟩

/-- the next and the previous bond end at the same atom -/
def nx (ℓ : B × Bool) : B × Bool := nxt (L.inc (L.att ℓ)) ℓ
def pv (ℓ : B × Bool) : B × Bool := prv (L.inc (L.att ℓ)) ℓ
theorem prv_mem {H : Type} [DecidableEq H] (l : List H) (hl : l.Nodup) (ℓ : H) (h : ℓ ∈ l) : prv l ℓ ∈ l :=
  (prv_perm l hl).subset (List.mem_map_of_mem h)
theorem nx_pv (hb : L.bonds.Nodup) {ℓ : B × Bool} (h : ℓ ∈ halfs L) : nx L (pv L ℓ) = ℓ := by
  obtain ⟨hx, hℓ⟩ := mem_halfs L h
  have hn := inc_nodup L hb _ hx
  have hp : L.att (pv L ℓ) = L.att ℓ := L.inc_att _ hx _ (prv_mem _ hn ℓ hℓ)
  unfold nx; rw [hp]; exact nxt_prv _ hn ℓ hℓ
theorem pv_perm (hb : L.bonds.Nodup) : ((halfs L).map (pv L)).Perm (halfs L) := by
  have : ∀ l : List X, (∀ x ∈ l, x ∈ L.sites) → ((l.flatMap L.inc).map (pv L)).Perm (l.flatMap L.inc) := by
    intro l; induction l with
    | nil => intro _; exact List.Perm.nil
    | cons x l ih =>
      intro h
      simp only [List.flatMap_cons, List.map_append]
      refine List.Perm.append ?_ (ih fun y hy => h y (by simp [hy]))
      have e : (L.inc x).map (pv L) = (L.inc x).map (prv (L.inc x)) := by
        apply List.map_congr_left; intro ℓ hℓ
        unfold pv; rw [L.inc_att x (h x (by simp)) ℓ hℓ]
      rw [e]; exact prv_perm _ (inc_nodup L hb x (h x (by simp)))
  exact this _ fun _ h => h

/-- the ring bonds -/
def rings : List (DB B) := (halfs L).flatMap fun ℓ => [DB.inn ℓ, DB.lnk ℓ]
/-- the ends of the bonds: bond b of the network goes from the first point of its first end to the second point of its second end; inn ℓ joins the
    two points of the bond end ℓ, and lnk ℓ joins the second point of ℓ with the first point of the next bond end at the same atom -/
def attD : DB B × Bool → (B × Bool) × Bool
  | (.out b, j) => ((b, j), j)
  | (.inn ℓ, j) => (ℓ, j)
  | (.lnk ℓ, true) => (ℓ, true)
  | (.lnk ℓ, false) => (nx L ℓ, false)
def incD : (B × Bool) × Bool → List (DB B × Bool)
  | (ℓ, false) => (.inn ℓ, false) :: (.lnk (pv L ℓ), false) :: (if ℓ.2 = false then [(.out ℓ.1, false)] else [])
  | (ℓ, true) => (.inn ℓ, true) :: (.lnk ℓ, true) :: (if ℓ.2 = true then [(.out ℓ.1, true)] else [])

theorem handD (hb : L.bonds.Nodup) :
    ((blk (halfs L)).flatMap (incD L)).Perm ((L.bonds.map DB.out ++ rings L).flatMap fun e => [(e, false), (e, true)]) := by
  -- the ends of the old bonds
  let o : B × Bool → DB B × Bool := fun ℓ => (.out ℓ.1, ℓ.2)
  let F : B × Bool → List (DB B × Bool) := fun ℓ => [o ℓ, (.inn ℓ, false), (.inn ℓ, true), (.lnk ℓ, true)]
  have h1 : ((blk (halfs L)).flatMap (incD L)).Perm ((halfs L).flatMap fun ℓ => F ℓ ++ [(.lnk (pv L ℓ), false)]) := by
    unfold blk; rw [List.flatMap_assoc]
    refine flat_perm _ _ _ fun ℓ => ?_
    obtain ⟨b, j⟩ := ℓ
    cases j with
    | false =>
      show ([(DB.inn (b, false), false), (.lnk (pv L (b, false)), false), (.out b, false), (.inn (b, false), true), (.lnk (b, false), true)] : List (DB B × Bool)).Perm
        [(.out b, false), (.inn (b, false), false), (.inn (b, false), true), (.lnk (b, false), true), (.lnk (pv L (b, false)), false)]
      generalize ((DB.inn (b, false), false) : DB B × Bool) = p; generalize ((DB.lnk (pv L (b, false)), false) : DB B × Bool) = q
      generalize ((DB.out b, false) : DB B × Bool) = r; generalize ((DB.inn (b, false), true) : DB B × Bool) = s
      generalize ((DB.lnk (b, false), true) : DB B × Bool) = t
      refine (List.Perm.cons p (List.Perm.swap r q [s, t])).trans ((List.Perm.swap r p [q, s, t]).trans (List.Perm.cons r (List.Perm.cons p ?_)))
      exact (List.Perm.swap s q [t]).trans (List.Perm.cons s (List.Perm.swap t q []))
    | true =>
      show ([(DB.inn (b, true), false), (.lnk (pv L (b, true)), false), (.inn (b, true), true), (.lnk (b, true), true), (.out b, true)] : List (DB B × Bool)).Perm
        [(.out b, true), (.inn (b, true), false), (.inn (b, true), true), (.lnk (b, true), true), (.lnk (pv L (b, true)), false)]
      generalize ((DB.inn (b, true), false) : DB B × Bool) = p; generalize ((DB.lnk (pv L (b, true)), false) : DB B × Bool) = q
      generalize ((DB.out b, true) : DB B × Bool) = r; generalize ((DB.inn (b, true), true) : DB B × Bool) = s
      generalize ((DB.lnk (b, true), true) : DB B × Bool) = t
      refine (List.perm_append_comm (l₁ := [p, q, s, t]) (l₂ := [r])).trans (List.Perm.cons r (List.Perm.cons p ?_))
      exact (List.Perm.swap s q [t]).trans (List.Perm.cons s (List.Perm.swap t q []))
  have h2 := flat_shift (halfs L) (pv L) (pv_perm L hb) F fun ℓ => ((.lnk ℓ, false) : DB B × Bool)
  have h3 : ((halfs L).flatMap fun ℓ => F ℓ ++ [((.lnk ℓ, false) : DB B × Bool)]).Perm
      ((halfs L).flatMap (fun ℓ => [o ℓ]) ++ (halfs L).flatMap fun ℓ => [(.inn ℓ, false), (.inn ℓ, true), (.lnk ℓ, false), (.lnk ℓ, true)]) := by
    refine List.Perm.trans (flat_perm _ _ (fun ℓ => [o ℓ] ++ [(.inn ℓ, false), (.inn ℓ, true), (.lnk ℓ, false), (.lnk ℓ, true)]) fun ℓ => ?_) (flat_split _ _ _)
    exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ [])))
  refine (h1.trans (h2.trans h3)).trans ?_
  rw [List.flatMap_append]
  refine List.Perm.append ?_ ?_
  · have e : ∀ l : List (B × Bool), (l.flatMap fun ℓ => [o ℓ]) = l.map o := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih => simp only [List.flatMap_cons, List.map_cons, ih]; rfl
    rw [e]
    have := L.hand.map o
    refine this.trans (List.Perm.of_eq ?_)
    generalize L.bonds = l; induction l with
    | nil => rfl
    | cons b l ih => simp only [List.flatMap_cons, List.map_append, List.map_cons, ih]; rfl
  · unfold rings; rw [List.flatMap_assoc]; exact List.Perm.refl _

/-- the decorated network, a lattice with two or three bonds at every point -/
def dec (hb : L.bonds.Nodup) : Lattice (DB B) ((B × Bool) × Bool) where
  bonds := L.bonds.map DB.out ++ rings L
  sites := blk (halfs L)
  att := attD L
  inc := incD L
  inc_att := by
    rintro ⟨ℓ, j⟩ hx e he
    have hℓ : ℓ ∈ halfs L := mem_blk.mp hx
    obtain ⟨b, i⟩ := ℓ
    cases j <;> cases i <;>
      simp only [incD, List.mem_cons, List.not_mem_nil, or_false, if_true, Bool.false_eq_true, Bool.true_eq_false, if_false] at he
    · rcases he with rfl | rfl | rfl
      · rfl
      · simp only [attD, nx_pv L hb hℓ]
      · rfl
    · rcases he with rfl | rfl
      · rfl
      · simp only [attD, nx_pv L hb hℓ]
    · rcases he with rfl | rfl <;> rfl
    · rcases he with rfl | rfl | rfl <;> rfl
  hand := handD L hb

theorem dec_sites (hb : L.bonds.Nodup) : (dec L hb).sites.Nodup := nodup_blocks (halfs L) (halfs_nodup L hb) [false, true] (by decide)
theorem dec_bonds (hb : L.bonds.Nodup) : (dec L hb).bonds.Nodup := by
  show (L.bonds.map DB.out ++ rings L).Nodup
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · exact List.Pairwise.map _ (fun a b h e => h (DB.out.inj e)) hb
  · have h := nodup_blocks (halfs L) (halfs_nodup L hb) [false, true] (by decide)
    let f : (B × Bool) × Bool → DB B := fun p => if p.2 then DB.lnk p.1 else DB.inn p.1
    have e : rings L = ((halfs L).flatMap fun v => [false, true].map fun j => (v, j)).map f := by
      unfold rings; generalize halfs L = l; induction l with
      | nil => rfl
      | cons a l ih => simp only [List.flatMap_cons, List.map_append, ih]; rfl
    rw [e]
    refine List.Pairwise.map _ (fun p q hpq hf => hpq ?_) h
    obtain ⟨p, i⟩ := p; obtain ⟨q, j⟩ := q
    cases i <;> cases j <;> simp [f] at hf <;> simp [hf]
  · intro p hp q hq e
    simp only [List.mem_map] at hp; obtain ⟨b, _, rfl⟩ := hp
    simp only [rings, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hq
    obtain ⟨ℓ, _, rfl | rfl⟩ := hq <;> cases e

/-- the three directions: 2 for the bonds of the network, 1 and 0 for the ring bonds -/
def colD : DB B → Fin 3
  | .out _ => 2 | .inn _ => 1 | .lnk _ => 0
end Decorate
end Twin

/- Part N: the theorem for every finite network. -/
namespace Twin
section Every
variable {R : Type} [CommRing R] {B X C : Type} [DecidableEq B] [DecidableEq C] [DecidableEq X] (L : Lattice B X)

theorem alg1 (c p a b : R) : c * (p * a + p * b) = p * (c * (a + b)) := by grind
theorem alg2 (p c s : R) : p * (c * s) = c * p * s := by grind
/-- every point of a ring gets the spin of its atom -/
def lift (σ : X → R) : (B × Bool) × Bool → R := fun y => σ (L.att y.1)

/-- all rings at once: the points of a ring carry one common spin, and the ring of an atom with d bond ends gives the factor 2^(2d) -/
theorem fuse_all (hb : L.bonds.Nodup) (l : List X) (hl : l.Nodup) (hsub : ∀ x ∈ l, x ∈ L.sites) (hin : ∀ x ∈ l, L.inc x ≠ [])
    (K : ((B × Bool) × Bool → R) → R) (hK : ∀ s s' : (B × Bool) × Bool → R, (∀ x ∈ l, ∀ y ∈ blk (L.inc x), s y = s' y) → K s = K s') :
    sumS (l.flatMap fun x => blk (L.inc x)) (fun s => prodL l (fun x => ringP (L.inc x) s) * K s)
      = prodL l (fun x => (2 : R) ^ (2 * (L.inc x).length)) * sumS l fun σ => K (lift L σ) := by
  induction l generalizing K with
  | nil =>
    simp only [List.flatMap_nil, sumS, prodL_nil]
    congr 1
  | cons x l ih =>
    have hx := List.nodup_cons.mp hl
    have hxs := hsub x (by simp)
    have hat : ∀ ℓ ∈ L.inc x, L.att ℓ = x := L.inc_att x hxs
    -- a point of another ring is not a point of this ring
    have far : ∀ x' ∈ l, ∀ y ∈ blk (L.inc x'), y ∉ blk (L.inc x) := by
      intro x' hx' y hy hy'
      have h1 := L.inc_att x' (hsub x' (by simp [hx'])) _ (mem_blk.mp hy)
      have h2 := hat _ (mem_blk.mp hy')
      exact hx.1 (h2 ▸ h1 ▸ hx')
    have others : ∀ (s : (B × Bool) × Bool → R) (v : R), prodL l (fun x' => ringP (L.inc x') (setL s (blk (L.inc x)) v)) = prodL l fun x' => ringP (L.inc x') s := by
      intro s v; apply prodL_congr; intro x' hx'
      apply ringP_congr; intro ℓ hℓ j
      exact setL_not_mem _ _ _ _ (far x' hx' _ (mem_blk.mpr hℓ))
    simp only [List.flatMap_cons]
    rw [sumS_append]
    -- the sum over the ring of x
    let K' : ((B × Bool) × Bool → R) → R := fun s => 2 ^ (2 * (L.inc x).length) * (K (setL s (blk (L.inc x)) 1) + K (setL s (blk (L.inc x)) (-1)))
    have e1 : ∀ s : (B × Bool) × Bool → R,
        sumB (blk (L.inc x)) (fun s => prodL (x :: l) (fun x => ringP (L.inc x) s) * K s) s = prodL l (fun x => ringP (L.inc x) s) * K' s := by
      intro s
      rw [sumB_congr _ _ (fun s => ringP (L.inc x) s * (prodL l (fun x => ringP (L.inc x) s) * K s)) (fun s => by simp only [prodL_cons]; exact Semiring.mul_assoc _ _ _)]
      rw [ring_sum (L.inc x) (hin x (by simp)) (inc_nodup L hb x hxs) (fun s => prodL l (fun x => ringP (L.inc x) s) * K s) s]
      simp only [others, K']; exact alg1 _ _ _ _
    simp only [e1]
    rw [ih hx.2 (fun y hy => hsub y (by simp [hy])) (fun y hy => hin y (by simp [hy])) K' ?_]
    · -- the spin of the atom x
      have e2 : ∀ (σ : X → R) (v : R), K (setL (lift L σ) (blk (L.inc x)) v) = K (lift L (upd σ x v)) := by
        intro σ v; apply hK; intro x' hx' y hy
        rcases List.mem_cons.mp hx' with e | e
        · subst e
          rw [setL_mem _ _ _ _ hy]
          have := hat _ (mem_blk.mp hy)
          simp [lift, upd, this]
        · rw [setL_not_mem _ _ _ _ (far x' e y hy)]
          have h1 := L.inc_att x' (hsub x' (by simp [e])) _ (mem_blk.mp hy)
          have h2 : x' ≠ x := fun h => hx.1 (h ▸ e)
          simp [lift, upd, h1, h2]
      simp only [K', e2, sumS, prodL_cons]
      rw [sumS_mul]; exact alg2 _ _ _
    · intro s s' h
      have e3 : ∀ v : R, K (setL s (blk (L.inc x)) v) = K (setL s' (blk (L.inc x)) v) := by
        intro v; apply hK; intro x' hx' y hy
        rcases List.mem_cons.mp hx' with e | e
        · subst e; rw [setL_mem _ _ _ _ hy, setL_mem _ _ _ _ hy]
        · rw [setL_not_mem _ _ _ _ (far x' e y hy), setL_not_mem _ _ _ _ (far x' e y hy)]; exact h x' e y hy
      simp only [K', e3]

theorem blk_halfs : blk (halfs L) = L.sites.flatMap fun x => blk (L.inc x) := by
  unfold halfs blk; rw [List.flatMap_assoc]
theorem blk_length {H : Type} (l : List H) : (blk l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have : (blk (a :: l)).length = 2 + (blk l).length := by unfold blk; simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
    rw [this, ih, List.length_cons]; omega

/-- the ring bonds of the decorated network -/
theorem rings_prod (t : DB B → R) (hring : ∀ ℓ, t (.inn ℓ) = 1 ∧ t (.lnk ℓ) = 1) (s : (B × Bool) × Bool → R) :
    prodL (rings L) (fun e => 1 + t e * (s (attD L (e, false)) * s (attD L (e, true)))) = prodL L.sites fun x => ringP (L.inc x) s := by
  unfold rings halfs
  rw [prodL_flatMap, prodL_flatMap]
  apply prodL_congr; intro x hx
  unfold ringP; apply prodL_congr; intro ℓ hℓ
  simp only [prodL_cons, prodL_nil, (hring ℓ).1, (hring ℓ).2, attD, nx, L.inc_att x hx ℓ hℓ]; grind

theorem subs_map {α β : Type} (f : α → β) {P F : List α} (h : P ∈ subs F) : P.map f ∈ subs (F.map f) := by
  induction F generalizing P with
  | nil => simp [subs] at h; subst h; simp [subs]
  | cons a F ih =>
    simp only [List.map_cons, subs, List.mem_append, List.mem_map] at h ⊢
    rcases h with h | ⟨Q, hQ, rfl⟩
    · exact Or.inl (ih h)
    · exact Or.inr ⟨_, ih hQ, rfl⟩

theorem pow_canc (hreg : ∀ x : R, x + x = 0 → x = 0) (N : Nat) (a b : R) (h : 2 ^ N * a = 2 ^ N * b) : a = b := by
  induction N generalizing a b with
  | zero => grind
  | succ N ih =>
    rw [Semiring.pow_succ] at h
    have h2 : (2 : R) * a = 2 * b := ih (2 * a) (2 * b) (by grind)
    have q := hreg (a - b) (by grind)
    grind

/-- EVERY MAGNET. Take any finite network of atoms with at least one bond at every atom, any even number k = 2n of colours, and any average over
    k × k matrices with determinant one as in `Gauge`. On the decorated network put one two-component Majorana field with k colours, and on
    every bond the hopping term str · ψᵀ ε (1 - t·σ) O ψ' with one of three directions t in a plane. If (-3 str²)ⁿ = 1 on the ring bonds and
    = T on the bonds of the network, then the gauge theory at infinite coupling is the magnet with the weight 1 + T σσ' on every bond.
    The bonds are split into two lists F and l. The bonds of l carry the coupling. The bonds of F only mark pairs of atoms. For every bond of a
    part P of F the k fermions at its two ends are inserted, and this gives T σσ' for the two atoms at its ends. So P = [] is the partition
    function, one bond in P gives the correlation of two spins, and so on. -/
theorem every_network (hb : L.bonds.Nodup) (hs : L.sites.Nodup) (hiso : ∀ x ∈ L.sites, L.inc x ≠ [])
    (F l : List B) (hF : L.bonds = F ++ l) {P : List B} (hP : P ∈ subs F) (cols : List C) (n : Nat) (hk : cols.length = 2 * n) (hn : 0 < n) (hcols : cols.Nodup)
    (Br : Berezin R (C × ((B × Bool) × Bool)) (points (dec L hb) cols) 1) (G : Gauge R cols)
    (hreg : ∀ x : R, x + x = 0 → x = 0) (ω : R) (hω : ω * ω + ω + 1 = 0) (str : DB B → R) (T : B → R)
    (hring : ∀ ℓ, (-3 * str (.inn ℓ) ^ 2) ^ n = 1 ∧ (-3 * str (.lnk ℓ) ^ 2) ^ n = 1) (hT : ∀ b, (-3 * str (.out b) ^ 2) ^ n = T b) :
    avg (dec L hb) cols 1 Br (legsP ω colD str) G (prodL (P.map DB.out) (baryon (dec L hb) cols 1 Br (legsP ω colD str)))
        (l.map DB.out ++ rings L)
      = sumS L.sites fun σ => (prodL P fun b => T b * (σ (L.att (b, false)) * σ (L.att (b, true))))
          * prodL l fun b => 1 + T b * (σ (L.att (b, false)) * σ (L.att (b, true))) := by
  have hne : cols ≠ [] := by intro e; rw [e] at hk; simp at hk; omega
  have main := spins_are_baryons (dec L hb) cols 1 Br (legsP ω colD str) G (wgtP ω colD n str) hreg hcols hne (dec_bonds L hb) (dec_sites L hb)
    (by rw [hk]; omega)
    (by
      rintro ⟨⟨b, i⟩, j⟩ _
      cases i <;> cases j <;> show List.length _ ≤ 3 <;> simp [dec, incD])
    (by
      rintro ⟨⟨b, i⟩, j⟩ _ ℓ m hsub
      rw [hk, onepow]
      have o : ∀ z : R, 1 * z = z := fun z => by grind
      rw [o]
      -- at most three ends, all of one kind, with three different directions
      have hsub' : [ℓ, m].Sublist [((DB.inn (b, i) : DB B), j), ((.lnk (if j then (b, i) else pv L (b, i)) : DB B), j), ((.out b : DB B), j)] := by
        refine hsub.trans ?_
        show List.Sublist (incD L ((b, i), j)) _
        cases i <;> cases j <;> simp [incD]
      rcases pairs hsub' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact det_plane ω colD hω n str _ _ j (by simp only [colD]; decide))
    (F.map DB.out) (l.map DB.out ++ rings L) (by show L.bonds.map DB.out ++ rings L = _; rw [hF, List.map_append, List.append_assoc])
    (subs_map DB.out hP)
  simp only [wgt_plane ω colD hω] at main
  rw [onepow, onepow] at main
  -- the magnet on the decorated network
  have e : ∀ s : (B × Bool) × Bool → R,
      (prodL (P.map DB.out) fun e => (-3 * str e ^ 2) ^ n * (s ((dec L hb).att (e, false)) * s ((dec L hb).att (e, true))))
        * (prodL (l.map DB.out ++ rings L) fun e => 1 + (-3 * str e ^ 2) ^ n * (s ((dec L hb).att (e, false)) * s ((dec L hb).att (e, true))))
      = prodL L.sites (fun x => ringP (L.inc x) s) * ((prodL P fun b => T b * (s ((b, false), false) * s ((b, true), true)))
          * prodL l fun b => 1 + T b * (s ((b, false), false) * s ((b, true), true))) := by
    intro s
    rw [prodL_append, prodL_map, prodL_map]
    have r := rings_prod L (fun e => (-3 * str e ^ 2) ^ n) hring s
    show _ * (_ * prodL (rings L) (fun e => 1 + (-3 * str e ^ 2) ^ n * (s (attD L (e, false)) * s (attD L (e, true))))) = _
    rw [r]
    have f1 : (prodL P fun b => (-3 * str (.out b) ^ 2) ^ n * (s ((dec L hb).att (.out b, false)) * s ((dec L hb).att (.out b, true))))
        = prodL P fun b => T b * (s ((b, false), false) * s ((b, true), true)) := prodL_congr fun b _ => by rw [hT]; rfl
    have f2 : (prodL l fun b => 1 + (-3 * str (.out b) ^ 2) ^ n * (s ((dec L hb).att (.out b, false)) * s ((dec L hb).att (.out b, true))))
        = prodL l fun b => 1 + T b * (s ((b, false), false) * s ((b, true), true)) := prodL_congr fun b _ => by rw [hT]; rfl
    rw [f1, f2]; grind
  simp only [e] at main
  have hsites : (dec L hb).sites = L.sites.flatMap fun x => blk (L.inc x) := blk_halfs L
  rw [hsites] at main
  rw [fuse_all L hb L.sites hs (fun _ h => h) hiso (fun s => (prodL P fun b => T b * (s ((b, false), false) * s ((b, true), true)))
          * prodL l fun b => 1 + T b * (s ((b, false), false) * s ((b, true), true))) ?_] at main
  · have hlen : ∀ l : List X, prodL l (fun x => (2 : R) ^ (2 * (L.inc x).length)) = 2 ^ (l.flatMap fun x => blk (L.inc x)).length := by
      intro l; induction l with
      | nil => show (1 : R) = 2 ^ 0; grind
      | cons x l ih => simp only [prodL_cons, ih, List.flatMap_cons, List.length_append, blk_length, Semiring.pow_add]
    rw [hlen] at main
    have o : ∀ z : R, 1 * z = z := fun z => by grind
    rw [o] at main
    exact pow_canc hreg _ _ _ main
  · intro s s' h
    have hh : ∀ b ∈ L.bonds, ∀ j i, s ((b, j), i) = s' ((b, j), i) := by
      intro b hb' j i
      obtain ⟨h1, h2⟩ := mem_halfs L (bond_ends L hb' j)
      exact h _ h1 _ (mem_blk.mpr h2)
    congr 1
    · apply prodL_congr; intro b hb'
      have : b ∈ L.bonds := by rw [hF]; simp [(mem_subs_sublist hP).subset hb']
      rw [hh b this, hh b this]
    · apply prodL_congr; intro b hb'
      have : b ∈ L.bonds := by rw [hF]; simp [hb']
      rw [hh b this, hh b this]
end Every
end Twin

/- Part O: the cubic magnet once more, with the same four points for each atom, but with three directions in a plane.
   Then every even number of colours will do, also two. -/
namespace Twin
section CubicPlane
variable {V : Type} [DecidableEq V] (X : Box V) {R : Type} [CommRing R]
/-- outer bonds x, y, z in the directions 0, 1, 2 and the chain of every atom in the directions 2, 1, 0: the three directions at every point differ -/
def flat : V × Fin 6 → Fin 3
  | (_, 0) => 2 | (_, 1) => 1 | (_, 2) => 0 | (_, 3) => 0 | (_, 4) => 1 | (_, 5) => 2

/-- THE CUBIC MAGNET WITH ANY EVEN NUMBER OF COLOURS. As in `cubic_twin`, but the hopping term of the bond e is str e · ψᵀ ε (1 - t·σ) O ψ' with three
    directions t in a plane, (-3 str²)ⁿ = 1 on the chains and = T on the bonds of the magnet, and the number of colours is 2n, n ≥ 1. -/
theorem cubic_plane {C : Type} [DecidableEq C] (cols : List C) (n : Nat) (hk : cols.length = 2 * n) (hn : 0 < n) (hcols : cols.Nodup)
    (Br : Berezin R (C × (V × Fin 4)) (points (cubic X) cols) 1) (G : Gauge R cols)
    (hreg : ∀ x : R, x + x = 0 → x = 0) (ω : R) (hω : ω * ω + ω + 1 = 0)
    (str : V × Fin 6 → R) (T : V → Fin 3 → R)
    (hchain : ∀ v, (-3 * str (v, 0) ^ 2) ^ n = 1 ∧ (-3 * str (v, 1) ^ 2) ^ n = 1 ∧ (-3 * str (v, 2) ^ 2) ^ n = 1)
    (hT : ∀ v, (-3 * str (v, 3) ^ 2) ^ n = T v 0 ∧ (-3 * str (v, 4) ^ 2) ^ n = T v 1 ∧ (-3 * str (v, 5) ^ 2) ^ n = T v 2) :
    2 ^ X.verts.length * Zgauge (cubic X) cols 1 Br (legsP ω flat str) G = Zcube X T := by
  have hne : cols ≠ [] := by intro e; rw [e] at hk; simp at hk; omega
  have main := twin_general (cubic X) cols 1 Br (legsP ω flat str) G (wgtP ω flat n str) hreg hcols hne (bonds_nodup X) (sites_nodup X)
    (by rw [hk]; omega)
    (by
      rintro ⟨v, j⟩ _
      match j with
      | 0 => exact Nat.le_refl 3
      | 1 => exact Nat.le_refl 3
      | 2 => exact Nat.le_refl 3
      | 3 => exact Nat.le_refl 3)
    (by
      rintro ⟨v, j⟩ hx ℓ m hs
      rw [hk, onepow]
      have o : ∀ z : R, 1 * z = z := fun z => by grind
      rw [o]
      match j with
      | 0 => rcases pairs hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact det_plane ω flat hω n str _ _ false (by simp only [flat]; decide)
      | 1 => rcases pairs hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact det_plane ω flat hω n str _ _ true (by simp only [flat]; decide)
      | 2 => rcases pairs hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact det_plane ω flat hω n str _ _ false (by simp only [flat]; decide)
      | 3 => rcases pairs hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact det_plane ω flat hω n str _ _ true (by simp only [flat]; decide))
  have ht : ∀ e : V × Fin 6, wgtP ω flat n str (e, false) * wgtP ω flat n str (e, true) = (-3 * str e ^ 2) ^ n := wgt_plane ω flat hω n str
  have hm := chain_magnet X (fun e => wgtP ω flat n str (e, false) * wgtP ω flat n str (e, true)) T
    (fun v => by rw [ht]; exact (hchain v).1) (fun v => by rw [ht]; exact (hchain v).2.1) (fun v => by rw [ht]; exact (hchain v).2.2)
    (fun v => by rw [ht]; exact (hT v).1) (fun v => by rw [ht]; exact (hT v).2.1) (fun v => by rw [ht]; exact (hT v).2.2)
  rw [hm, onepow, onepow] at main
  have hlen : (cubic X).sites.length = 4 * X.verts.length := by
    show (X.verts.flatMap _).length = _
    generalize X.verts = l; induction l with
    | nil => rfl
    | cons v l ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]; omega
  rw [hlen] at main
  have canc : ∀ (N : Nat) (a b : R), 8 ^ N * a = 8 ^ N * b → a = b := by
    intro N; induction N with
    | zero => intro a b hab; grind
    | succ N ih =>
      intro a b hab; rw [Semiring.pow_succ] at hab
      have h8 : (8 : R) * a = 8 * b := ih (8 * a) (8 * b) (by grind)
      have q1 : (a - b) + (a - b) + ((a - b) + (a - b)) + ((a - b) + (a - b) + ((a - b) + (a - b))) = 0 := by grind
      have q2 := hreg _ (hreg _ (hreg _ q1))
      grind
  apply canc X.verts.length
  have e16 : (2 : R) ^ (4 * X.verts.length) = 8 ^ X.verts.length * 2 ^ X.verts.length := by
    rw [powmul, ← mpow]; congr 1; grind
  rw [e16] at main; grind

/-- the same with everything built: a periodic box of any size, the explicit integral, and any gauge average -/
theorem cubic_plane_box (Lx Ly Lz : Nat) [NeZero Lx] [NeZero Ly] [NeZero Lz] {R : Type} [CommRing R]
    (hreg : ∀ x : R, x + x = 0 → x = 0) (ω : R) (hω : ω * ω + ω + 1 = 0) (n : Nat) (hn : 0 < n)
    (G : Gauge R (List.finRange (2 * n))) (str : (Fin Lx × Fin Ly × Fin Lz) × Fin 6 → R) (T : Fin Lx × Fin Ly × Fin Lz → Fin 3 → R)
    (hchain : ∀ v, (-3 * str (v, 0) ^ 2) ^ n = 1 ∧ (-3 * str (v, 1) ^ 2) ^ n = 1 ∧ (-3 * str (v, 2) ^ 2) ^ n = 1)
    (hT : ∀ v, (-3 * str (v, 3) ^ 2) ^ n = T v 0 ∧ (-3 * str (v, 4) ^ 2) ^ n = T v 1 ∧ (-3 * str (v, 5) ^ 2) ^ n = T v 2) :
    2 ^ (torus Lx Ly Lz).verts.length
        * Zgauge (cubic (torus Lx Ly Lz)) (List.finRange (2 * n)) 1
            (model 1 _ (points_nodup _ (sites_nodup _) _ (List.nodup_finRange _))) (legsP ω flat str) G
      = Zcube (torus Lx Ly Lz) T :=
  cubic_plane (torus Lx Ly Lz) (List.finRange (2 * n)) n (List.length_finRange) hn (List.nodup_finRange _) _ G hreg ω hω str T hchain hT
end CubicPlane
end Twin

/- Part P: networks that need no rings. Every atom is one point of the gauge theory. -/
namespace Twin
section OnePoint
variable {B X : Type} [DecidableEq B] [DecidableEq X] (L : Lattice B X)

theorem at_most_three {H : Type} (c : H → Fin 3) : ∀ l : List H, (∀ ℓ m, [ℓ, m].Sublist l → c ℓ ≠ c m) → l.length ≤ 3
  | [], _ => by simp
  | [_], _ => by simp
  | [_, _], _ => by simp
  | [_, _, _], _ => by simp
  | p :: q :: r :: s :: l, h => by
    exfalso
    have h1 := h p q (by simp)
    have h2 := h p r (List.Sublist.cons_cons _ (List.Sublist.cons _ (by simp)))
    have h3 := h p s (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.cons _ (by simp))))
    have h4 := h q r (List.Sublist.cons _ (by simp))
    have h5 := h q s (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _ (by simp))))
    have h6 := h r s (List.Sublist.cons _ (List.Sublist.cons _ (by simp)))
    generalize c p = x at *; generalize c q = y at *; generalize c r = z at *; generalize c s = w at *
    omega

/-- ONE POINT FOR EACH ATOM. No rings are needed on a network where every atom is the first end of all its bonds or the second end of all its bonds
    (kind false or true), if the bonds at an atom have different directions, out of three directions in a plane. Then an atom has at most three bonds. -/
theorem one_point_each {R : Type} [CommRing R] {C : Type} [DecidableEq C] (cols : List C) (Br : Berezin R (C × X) (points L cols) 1) (G : Gauge R cols)
    (hreg : ∀ x : R, x + x = 0 → x = 0) (hcols : cols.Nodup) (hb : L.bonds.Nodup) (hs : L.sites.Nodup) (n : Nat) (hk : cols.length = 2 * n) (hn : 0 < n)
    (ω : R) (hω : ω * ω + ω + 1 = 0) (col : B → Fin 3) (str T : B → R) (kind : X → Bool) (hkind : ∀ x ∈ L.sites, ∀ ℓ ∈ L.inc x, ℓ.2 = kind x)
    (hcol : ∀ x ∈ L.sites, ∀ ℓ m, [ℓ, m].Sublist (L.inc x) → col ℓ.1 ≠ col m.1) (hT : ∀ e, (-3 * str e ^ 2) ^ n = T e) :
    2 ^ L.sites.length * Zgauge L cols 1 Br (legsP ω col str) G = Zmagnet L T := by
  have hne : cols ≠ [] := by intro e; rw [e] at hk; simp at hk; omega
  have main := twin_general L cols 1 Br (legsP ω col str) G (wgtP ω col n str) hreg hcols hne hb hs (by rw [hk]; omega)
    (fun x hx => at_most_three (fun ℓ => col ℓ.1) _ (hcol x hx))
    (by
      intro x hx ℓ m hs
      rw [hk, onepow]
      have o : ∀ z : R, 1 * z = z := fun z => by grind
      rw [o]
      have k1 := hkind x hx ℓ (hs.subset (by simp))
      have k2 := hkind x hx m (hs.subset (by simp))
      have hc := hcol x hx ℓ m hs
      obtain ⟨e, i⟩ := ℓ; obtain ⟨f, j⟩ := m
      simp only at k1 k2 hc
      rw [k1, k2]
      exact det_plane ω col hω n str e f (kind x) hc)
  have ht : (fun e => wgtP ω col n str (e, false) * wgtP ω col n str (e, true)) = T := by
    funext e; rw [wgt_plane ω col hω n str, hT]
  rw [ht, onepow, onepow] at main
  rw [main]; grind
end OnePoint
end Twin

/- Part Q: the number six is needed for the four directions of the tetrahedron. A ring of four points shows it. -/
namespace Twin
section SixIsNeeded
/-- a ring of four points: the bonds 0, 1, 2, 3 join the points 0-1, 2-1, 2-3, 0-3 -/
def ring4 : Lattice (Fin 4) (Fin 4) where
  bonds := [0, 1, 2, 3]
  sites := [0, 1, 2, 3]
  att := fun ℓ => match ℓ with
    | (0, false) => 0 | (0, true) => 1 | (1, false) => 2 | (1, true) => 1 | (2, false) => 2 | (2, true) => 3 | (3, false) => 0 | (3, true) => 3
  inc := fun x => match x with
    | 0 => [(0, false), (3, false)] | 1 => [(0, true), (1, true)] | 2 => [(1, false), (2, false)] | 3 => [(2, true), (3, true)]
  inc_att := by decide
  hand := by decide

variable {R : Type} [CommRing R]
/-- the gauge theory on this ring, for any hopping of rank one and any even number of colours: no bond at all, or the whole ring -/
theorem ring4_gauge {C : Type} [DecidableEq C] (cols : List C) (Br : Berezin R (C × Fin 4) (points ring4 cols) 1) (u : Fin 4 × Bool → R × R) (G : Gauge R cols)
    (hreg : ∀ x : R, x + x = 0 → x = 0) (hn : cols.Nodup) (hne : cols ≠ []) (hk : cols.length % 2 = 0) :
    Zgauge ring4 cols 1 Br u G = 1 + (det2 u (0, false) (3, false) * det2 u (0, true) (1, true) * det2 u (1, false) (2, false) * det2 u (2, true) (3, true)) ^ cols.length := by
  have z : (0 : R) ^ cols.length = 0 := by
    have hk0 : cols.length ≠ 0 := fun h => hne (List.eq_nil_of_length_eq_zero h)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0; rw [hm, Semiring.pow_succ]; grind
  rw [gauge_expansion ring4 cols 1 Br u G hreg hn hne (by decide) hk]
  have o := onepow (R := R) cols.length
  simp only [ring4, subs, List.map_cons, List.map_nil, List.cons_append, List.nil_append, sumL_cons, sumL_nil, prodL_cons, prodL_nil, ends]
  simp [J, z, o, mpow]
  grind
/-- the magnet on this ring -/
theorem ring4_magnet (T : Fin 4 → R) : Zmagnet ring4 T = 16 * (1 + T 0 * T 1 * T 2 * T 3) := by
  simp only [Zmagnet, ring4, sumS, prodL_cons, prodL_nil, upd]
  simp
  grind

variable (i r h : R)
/-- directions of the four bonds: 0, 3, 1, 2, all four corners of the tetrahedron -/
def col4 : Fin 4 → Fin 4 | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2
/-- the hopping term of the bond e is str e · ψᵀ ε √3 (1 - t·σ) O ψ', as in `legs` -/
def legs4 (str : Fin 4 → R) : Fin 4 × Bool → R × R
  | (e, false) => (str e * (U i r (col4 e)).2, -(str e * (U i r (col4 e)).1))
  | (e, true) => W i r h (col4 e)
/-- ω = (-1 + i√3)/2 is the turn by 120 degrees -/
theorem omega_eq (hi : i * i = -1) (hr : r * r = 3) (hh : 2 * h = 1) : ((-1 + i * r) * h) * ((-1 + i * r) * h) + (-1 + i * r) * h + 1 = 0 := by grind
/-- once around the ring the determinants turn by 60 degrees: the square of their product is 64² ω -/
theorem one_face (hi : i * i = -1) (hr : r * r = 3) (hh : 2 * h = 1) :
    (dt (U i r 0) (U i r 2) * dt (W i r h 0) (W i r h 3) * dt (U i r 3) (U i r 1) * dt (W i r h 1) (W i r h 2)) ^ 2 = 4096 * ((-1 + i * r) * h) := by
  simp only [dt, U, W, dir]; grind

/-- SIX IS NEEDED. The gauge theory with k = 2n colours on the ring of four points gives the magnet's 1 + T₀T₁T₂T₃ with a further factor ωⁿ, ω = exp(120° i).
    The factor is one only if 3 divides n, that is if 6 divides the number of colours. Here T = (8 str²)ⁿ, as on the cubic lattice. -/
theorem six_is_needed {C : Type} [DecidableEq C] (cols : List C) (Br : Berezin R (C × Fin 4) (points ring4 cols) 1) (G : Gauge R cols)
    (hreg : ∀ x : R, x + x = 0 → x = 0) (hn : cols.Nodup) (n : Nat) (hk : cols.length = 2 * n) (h0 : 0 < n)
    (hi : i * i = -1) (hr : r * r = 3) (hh : 2 * h = 1) (str T : Fin 4 → R) (hT : ∀ e, (8 * str e ^ 2) ^ n = T e) :
    Zgauge ring4 cols 1 Br (legs4 i r h str) G = 1 + ((-1 + i * r) * h) ^ n * (T 0 * T 1 * T 2 * T 3) := by
  have hne : cols ≠ [] := by intro e; rw [e] at hk; simp at hk; omega
  rw [ring4_gauge cols Br _ G hreg hn hne (by omega), hk, powmul]
  have e1 : (det2 (legs4 i r h str) (0, false) (3, false) * det2 (legs4 i r h str) (0, true) (1, true) * det2 (legs4 i r h str) (1, false) (2, false)
      * det2 (legs4 i r h str) (2, true) (3, true)) ^ 2
      = ((-1 + i * r) * h) * ((8 * str 0 ^ 2) * (8 * str 1 ^ 2) * (8 * str 2 ^ 2) * (8 * str 3 ^ 2)) := by
    have e2 : det2 (legs4 i r h str) (0, false) (3, false) * det2 (legs4 i r h str) (0, true) (1, true) * det2 (legs4 i r h str) (1, false) (2, false)
        * det2 (legs4 i r h str) (2, true) (3, true)
        = (str 0 * str 1 * str 2 * str 3) * (dt (U i r 0) (U i r 2) * dt (W i r h 0) (W i r h 3) * dt (U i r 3) (U i r 1) * dt (W i r h 1) (W i r h 2)) := by
      simp only [det2, legs4, col4, dt]; grind
    rw [e2, mpow, one_face i r h hi hr hh]; grind
  rw [e1]
  generalize (-1 + i * r) * h = ω
  rw [mpow, mpow, mpow, mpow, hT, hT, hT, hT]
end SixIsNeeded
end Twin

/- Part R: small examples that Lean computes, with the numbers modulo 73. They show that the definitions are not empty. -/
namespace Twin
/-- two points joined by three bonds -/
def theta : Lattice (Fin 3) (Fin 2) where
  bonds := [0, 1, 2]
  sites := [0, 1]
  att := fun ℓ => if ℓ.2 then 1 else 0
  inc := fun x => if x = 0 then [(0, false), (1, false), (2, false)] else [(0, true), (1, true), (2, true)]
  inc_att := by decide
  hand := by decide
def exStr : Fin 3 → Fin 73 | 0 => 5 | 1 => 11 | 2 => 20
/-- the gauge theory with k colours and the three directions in a plane, averaged over the diagonal signs with product one -/
def exGauge (k : Nat) (hk : (List.finRange (k + 1)).Nodup) : Fin 73 :=
  Zgauge theta (List.finRange (k + 1)) 1 (model 1 _ (points_nodup theta (by decide) _ hk)) (legsP 8 id exStr)
    (by
      have h : List.finRange (k + 1) = 0 :: (List.finRange k).map Fin.succ := List.finRange_succ
      rw [h] at hk ⊢
      exact signs (37 : Fin 73) (by decide) 0 _ hk)
def exMagnet (n : Nat) : Fin 73 := Zmagnet theta fun e => (-3 * exStr e ^ 2) ^ n
#eval (4 * exGauge 1 (List.nodup_finRange _), exMagnet 1)
end Twin

#print axioms Twin.every_network
#print axioms Twin.one_point_each
#print axioms Twin.cubic_plane_box
#print axioms Twin.cubic_twin_box
#print axioms Twin.six_is_needed
#print axioms Twin.ring4_magnet
#print axioms Twin.cubic_twin
#print axioms Twin.twin_general
#print axioms Twin.spins_are_baryons
#print axioms Twin.odd_is_free
#print axioms Twin.gauge_expansion
#print axioms Twin.correlation
#print axioms Twin.signs
#print axioms Twin.model
#print axioms Twin.det_two
