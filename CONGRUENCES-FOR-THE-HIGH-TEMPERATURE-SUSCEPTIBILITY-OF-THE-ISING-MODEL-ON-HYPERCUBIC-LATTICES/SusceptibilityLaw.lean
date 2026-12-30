/-
  A law for the susceptibility of the cubic magnet. A complete proof for Lean 4 (checked with version 4.33.0), without Mathlib.

  WHAT IS PROVED (at the end of the file)
    Let  χ = 1 + 6 v + 30 v² + 150 v³ + 726 v⁴ + …  with v = tanh K be the high-temperature series of the susceptibility
    of the Ising magnet on the simple cubic lattice, with equal bonds and without a field. Then
      first_law    χ_n leaves the remainder 6 when divided by 8, for every n ≥ 1
      second_law   χ_n is divisible by 3 unless n is
      magnet_law   χ_n leaves the remainder 6 when divided by 24, for every n that is not divisible by 3
      chi_box      χ_n is the same number in every box that reaches at least n steps from the origin.

  HOW χ_n IS DEFINED HERE
    A box holds the atoms from -R to R in each direction. A set of bonds has the ends 0 and r if exactly these two atoms touch an
    odd number of its bonds (for r = 0: no atom does, the set is closed). With
      N R n r      = number of sets of n bonds in the box with the ends 0 and r
      total R n    = sum of N R n r over all atoms r of the box
      closed R n   = N R n 0
    the series is  χ = (Σ total R n vⁿ) / (Σ closed R n vⁿ),  and `chi n` is its coefficient for the box R = n.

  WHAT IS NOT PROVED HERE
    That this quotient is the susceptibility Σ_r ⟨σ_0 σ_r⟩. This is the textbook expansion of van der Waerden (1941).

  Check it with:  lean SusceptibilityLaw.lean      (no output but the lists of axioms means: accepted)
-/
namespace Magnet

/-! ### Part A. Counting in a finite list without repetitions -/
section Count
open Classical
variable {α : Type}

/-- number of members of the list `l` with the property `P` -/
noncomputable def cnt (l : List α) (P : α → Prop) : Nat := l.countP fun a => decide (P a)

theorem cnt_congr {l : List α} {P Q : α → Prop} (h : ∀ a ∈ l, (P a ↔ Q a)) : cnt l P = cnt l Q := by
  unfold cnt; apply List.countP_congr; intro a ha; simp [h a ha]

theorem cnt_split (l : List α) (P Q : α → Prop) : cnt l P = cnt l (fun a => P a ∧ Q a) + cnt l (fun a => P a ∧ ¬ Q a) := by
  unfold cnt; induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.countP_cons, ih]
    by_cases h1 : P a <;> by_cases h2 : Q a <;> simp [h1, h2] <;> omega

theorem cnt_zero {l : List α} {P : α → Prop} (h : ∀ a ∈ l, ¬ P a) : cnt l P = 0 := by
  unfold cnt; rw [List.countP_eq_zero]; intro a ha; simp [h a ha]

theorem cnt_or {l : List α} {P Q : α → Prop} (h : ∀ a ∈ l, ¬ (P a ∧ Q a)) : cnt l (fun a => P a ∨ Q a) = cnt l P + cnt l Q := by
  rw [cnt_split l (fun a => P a ∨ Q a) P]
  congr 1 <;> apply cnt_congr <;> intro a ha <;> have := h a ha <;> grind

/-- `g` permutes the list, `h` is its inverse -/
structure Moves (l : List α) (g h : α → α) : Prop where
  mem : ∀ a ∈ l, g a ∈ l
  mem' : ∀ a ∈ l, h a ∈ l
  left : ∀ a, h (g a) = a
  right : ∀ a, g (h a) = a

theorem Moves.perm {l : List α} {g h : α → α} (m : Moves l g h) (nd : l.Nodup) : (l.map g).Perm l := by
  apply (List.perm_ext_iff_of_nodup _ nd).2
  · intro a; simp only [List.mem_map]; constructor
    · rintro ⟨b, hb, rfl⟩; exact m.mem b hb
    · intro ha; exact ⟨h a, m.mem' a ha, m.right a⟩
  · refine List.Pairwise.map g ?_ nd
    intro a b hab e; apply hab; rw [← m.left a, ← m.left b, e]

theorem cnt_map {l : List α} {g h : α → α} (m : Moves l g h) (nd : l.Nodup) (P : α → Prop) : cnt l (fun a => P (g a)) = cnt l P := by
  unfold cnt
  conv => rhs; rw [← (m.perm nd).countP_eq, List.countP_map]
  rfl

/-- the place of `a` in the list; it is used only to choose one member of each family -/
noncomputable def ix : List α → α → Nat
  | [], _ => 0
  | b :: l, a => if a = b then 0 else ix l a + 1
theorem ix_inj {l : List α} {a b : α} (ha : a ∈ l) (h : ix l a = ix l b) : a = b := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    simp only [ix] at h
    by_cases h1 : a = c <;> by_cases h2 : b = c
    · rw [h1, h2]
    · simp [h1, h2] at h
    · simp [h1, h2] at h
    · simp only [h1, h2, if_false] at h
      exact ih (by simpa [h1] using ha) (by omega)

/-- pairs: a symmetry of order two without fixed members -/
theorem two_dvd {l : List α} {g : α → α} (m : Moves l g g) (nd : l.Nodup) {P : α → Prop}
    (inv : ∀ a ∈ l, (P (g a) ↔ P a)) (free : ∀ a ∈ l, P a → g a ≠ a) : 2 ∣ cnt l P := by
  have h1 := cnt_split l P (fun a => ix l a < ix l (g a))
  have h2 : cnt l (fun a => P a ∧ ¬ ix l a < ix l (g a)) = cnt l (fun a => P a ∧ ix l a < ix l (g a)) := by
    rw [← cnt_map m nd (fun a => P a ∧ ix l a < ix l (g a))]
    apply cnt_congr; intro a ha; rw [m.left a, inv a ha]
    constructor
    · rintro ⟨p, q⟩; refine ⟨p, ?_⟩; have : ix l (g a) ≠ ix l a := fun e => free a ha p (ix_inj (m.mem a ha) e); omega
    · rintro ⟨p, q⟩; exact ⟨p, by omega⟩
  omega

/-- threes: a symmetry of order three without fixed members -/
theorem three_dvd {l : List α} {g h : α → α} (m : Moves l g h) (nd : l.Nodup) (o3 : ∀ a, g (g a) = h a) {P : α → Prop}
    (inv : ∀ a ∈ l, (P (g a) ↔ P a)) (free : ∀ a ∈ l, P a → g a ≠ a) : 3 ∣ cnt l P := by
  let M : α → Prop := fun a => P a ∧ ix l a < ix l (g a) ∧ ix l a < ix l (h a)
  have g3 : ∀ a, g (h a) = a := m.right
  have hg : ∀ a, h (g a) = a := m.left
  have hh : ∀ a, h (h a) = g a := fun a => by rw [← o3 (h a), g3 a]
  have inv' : ∀ a ∈ l, (P (h a) ↔ P a) := fun a ha => by rw [← inv (h a) (m.mem' a ha), g3 a]
  have ne : ∀ a ∈ l, P a → ix l (g a) ≠ ix l a ∧ ix l (h a) ≠ ix l a ∧ ix l (g a) ≠ ix l (h a) := by
    intro a ha p
    refine ⟨fun e => free a ha p (ix_inj (m.mem a ha) e), fun e => ?_, fun e => ?_⟩
    · have := ix_inj (m.mem' a ha) e; exact free a ha p (by rw [← o3 a] at this; have t := congrArg h this; rw [hg, o3 a] at *; rw [← this]; simp_all)
    · have := ix_inj (m.mem a ha) e; have q := (inv a ha).2 p
      exact free (g a) (m.mem a ha) q (by rw [o3 a]; exact this.symm)
  have e1 : cnt l (fun a => M (g a)) = cnt l M := cnt_map m nd M
  have m' : Moves l h g := ⟨m.mem', m.mem, m.right, m.left⟩
  have e2 : cnt l (fun a => M (h a)) = cnt l M := cnt_map m' nd M
  have s1 := cnt_split l P M
  have s2 := cnt_split l (fun a => P a ∧ ¬ M a) (fun a => M (g a))
  have a1 : cnt l (fun a => P a ∧ M a) = cnt l M := cnt_congr fun a _ => ⟨fun x => x.2, fun x => ⟨x.1, x⟩⟩
  have a2 : cnt l (fun a => (P a ∧ ¬ M a) ∧ M (g a)) = cnt l (fun a => M (g a)) := by
    apply cnt_congr; intro a ha; constructor
    · exact fun x => x.2
    · intro x; refine ⟨⟨(inv a ha).1 x.1, fun y => ?_⟩, x⟩
      have x3 := x.2.2; have y2 := y.2.1; simp only [hg a] at x3; omega
  have a3 : cnt l (fun a => (P a ∧ ¬ M a) ∧ ¬ M (g a)) = cnt l (fun a => M (h a)) := by
    apply cnt_congr; intro a ha; constructor
    · rintro ⟨⟨p, x⟩, y⟩
      have n := ne a ha p
      have x' : ¬ (ix l a < ix l (g a) ∧ ix l a < ix l (h a)) := fun z => x ⟨p, z⟩
      have y' : ¬ (ix l (g a) < ix l (h a) ∧ ix l (g a) < ix l a) := by
        intro z; apply y; refine ⟨(inv a ha).2 p, ?_, ?_⟩
        · rw [o3 a]; exact z.1
        · rw [hg a]; exact z.2
      refine ⟨(inv' a ha).2 p, ?_, ?_⟩
      · rw [g3 a]; omega
      · rw [hh a]; omega
    · rintro ⟨p, x, y⟩
      rw [g3 a] at x; rw [hh a] at y
      refine ⟨⟨(inv' a ha).1 p, fun z => ?_⟩, fun z => ?_⟩
      · have := z.2.2; omega
      · have := z.2.1; rw [o3 a] at this; omega
  omega

/-- fours: two commuting symmetries of order two such that neither they nor their product keep a member -/
theorem four_dvd {l : List α} {f g : α → α} (mf : Moves l f f) (mg : Moves l g g) (nd : l.Nodup) (com : ∀ a, f (g a) = g (f a))
    {P : α → Prop} (invf : ∀ a ∈ l, (P (f a) ↔ P a)) (invg : ∀ a ∈ l, (P (g a) ↔ P a))
    (f1 : ∀ a ∈ l, P a → f a ≠ a) (f2 : ∀ a ∈ l, P a → g a ≠ a) (f3 : ∀ a ∈ l, P a → f (g a) ≠ a) : 4 ∣ cnt l P := by
  -- the members that stand before their image under f: g acts on pairs {a, f a}
  let k : α → α := fun a => if ix l (g a) < ix l (f (g a)) then g a else f (g a)
  let Q : α → Prop := fun a => P a ∧ ix l a < ix l (f a)
  have ff : ∀ a, f (f a) = a := mf.left
  have gg : ∀ a, g (g a) = a := mg.left
  have h1 := cnt_split l P (fun a => ix l a < ix l (f a))
  have h2 : cnt l (fun a => P a ∧ ¬ ix l a < ix l (f a)) = cnt l Q := by
    rw [← cnt_map mf nd Q]
    apply cnt_congr; intro a ha; show _ ↔ (P (f a) ∧ ix l (f a) < ix l (f (f a))); rw [ff a, invf a ha]
    constructor
    · rintro ⟨p, q⟩; refine ⟨p, ?_⟩; have : ix l (f a) ≠ ix l a := fun e => f1 a ha p (ix_inj (mf.mem a ha) e); omega
    · rintro ⟨p, q⟩; exact ⟨p, by omega⟩
  -- split Q by comparing the smaller members of the pairs {a, f a} and {g a, f (g a)}
  let mn : α → Nat := fun a => min (ix l a) (ix l (f a))
  have mnf : ∀ a, mn (f a) = mn a := fun a => by simp only [mn, ff a]; omega
  have h3 := cnt_split l P (fun a => mn a < mn (g a))
  have h4 : cnt l (fun a => P a ∧ ¬ mn a < mn (g a)) = cnt l (fun a => P a ∧ mn a < mn (g a)) := by
    rw [← cnt_map mg nd (fun a => P a ∧ mn a < mn (g a))]
    apply cnt_congr; intro a ha; rw [gg a, invg a ha]
    have key : P a → mn (g a) ≠ mn a := by
      intro p e
      have hga := mg.mem a ha; have hfa := mf.mem a ha; have hfga := mf.mem _ hga
      simp only [mn] at e
      have : ix l (g a) = ix l a ∨ ix l (g a) = ix l (f a) ∨ ix l (f (g a)) = ix l a ∨ ix l (f (g a)) = ix l (f a) := by omega
      rcases this with h | h | h | h
      · exact f2 a ha p (ix_inj hga h)
      · have := ix_inj hga h; exact f3 a ha p (by rw [this, ff a])
      · exact f3 a ha p (ix_inj hfga h)
      · have := ix_inj hfga h; exact f2 a ha p (by rw [← ff (g a), this, ff a])
    constructor
    · rintro ⟨p, q⟩; have := key p; exact ⟨p, by omega⟩
    · rintro ⟨p, q⟩; exact ⟨p, by omega⟩
  have h5 : 2 ∣ cnt l (fun a => P a ∧ mn a < mn (g a)) := by
    apply two_dvd mf nd
    · intro a ha; rw [invf a ha, ← com a, mnf, mnf]
    · intro a ha p; exact f1 a ha p.1
  omega
end Count

/-! ### Part B. Bonds of the cubic lattice, sets of bonds, and their ends -/

instance : Std.Commutative xor := ⟨Bool.xor_comm⟩
instance : Std.Associative xor := ⟨Bool.xor_assoc⟩
/-- directions of the bonds -/
inductive Dir | x | y | z deriving DecidableEq
/-- the bond that starts at the atom (a, b, c) and goes one step forward in the direction d -/
structure Bond where
  d : Dir
  a : Int
  b : Int
  c : Int
deriving DecidableEq
/-- an atom -/
abbrev Atom := Int × Int × Int
/-- a set of bonds, as a function: `true` means that the bond belongs to the set -/
abbrev BondSet := Bond → Bool

/-- does the atom touch an odd number of bonds of the set? (six bonds meet at every atom) -/
def odd (w : BondSet) (p : Atom) : Bool :=
  (w ⟨.x, p.1, p.2.1, p.2.2⟩ ^^ w ⟨.x, p.1 - 1, p.2.1, p.2.2⟩) ^^
  ((w ⟨.y, p.1, p.2.1, p.2.2⟩ ^^ w ⟨.y, p.1, p.2.1 - 1, p.2.2⟩) ^^
   (w ⟨.z, p.1, p.2.1, p.2.2⟩ ^^ w ⟨.z, p.1, p.2.1, p.2.2 - 1⟩))

/-- the ends of the set are exactly 0 and r; for r = 0 the set has no end, it is closed -/
def Ends (w : BondSet) (r : Atom) : Prop := ∀ p, odd w p = (decide (p = (0, 0, 0)) ^^ decide (p = r))

/-- the whole numbers from -R to R -/
def ints (R : Nat) : List Int := (List.range (2 * R + 1)).map fun (i : Nat) => (i : Int) - (R : Int)
theorem mem_ints {R : Nat} {i : Int} : i ∈ ints R ↔ -(R : Int) ≤ i ∧ i ≤ R := by
  simp only [ints, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro h; exact ⟨(i + R).toNat, by omega, by omega⟩
theorem nodup_ints (R : Nat) : (ints R).Nodup := by
  refine List.Pairwise.map _ ?_ List.nodup_range
  intro a b h e; apply h; omega

/-- the atoms of the box with 2R+1 atoms along each edge, the origin in the middle -/
def atoms (R : Nat) : List Atom := (ints R).flatMap fun a => (ints R).flatMap fun b => (ints R).map fun c => (a, b, c)
theorem mem_atoms {R : Nat} {p : Atom} : p ∈ atoms R ↔ p.1 ∈ ints R ∧ p.2.1 ∈ ints R ∧ p.2.2 ∈ ints R := by
  obtain ⟨a, b, c⟩ := p
  simp only [atoms, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a', ha, b', hb, c', hc, e⟩; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e; exact ⟨ha, hb, hc⟩
  · rintro ⟨ha, hb, hc⟩; exact ⟨a, ha, b, hb, c, hc, rfl⟩

theorem nodup_flatMap {α β : Type} {l : List α} {f : α → List β} (h : l.Nodup) (h1 : ∀ a ∈ l, (f a).Nodup)
    (h2 : ∀ a ∈ l, ∀ b ∈ l, ∀ x, x ∈ f a → x ∈ f b → a = b) : (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.nodup_append]
    rw [List.nodup_cons] at h
    refine ⟨h1 a (by simp), ih h.2 (fun b hb => h1 b (by simp [hb])) (fun b hb c hc => h2 b (by simp [hb]) c (by simp [hc])), ?_⟩
    intro x hx y hy e; subst e
    rw [List.mem_flatMap] at hy; obtain ⟨b, hb, hxb⟩ := hy
    have := h2 a (by simp) b (by simp [hb]) x hx hxb; subst this; exact h.1 hb

theorem nodup_atoms (R : Nat) : (atoms R).Nodup := by
  apply nodup_flatMap (nodup_ints R)
  · intro a _; apply nodup_flatMap (nodup_ints R)
    · intro b _; refine List.Pairwise.map _ ?_ (nodup_ints R); intro c c' h e; exact h (by simpa using e)
    · intro b _ b' _ x h h'; simp only [List.mem_map] at h h'; obtain ⟨c, _, rfl⟩ := h; obtain ⟨c', _, e⟩ := h'
      simp only [Prod.mk.injEq] at e; exact e.2.1.symm
  · intro a _ a' _ x h h'; simp only [List.mem_flatMap, List.mem_map] at h h'
    obtain ⟨b, _, c, _, rfl⟩ := h; obtain ⟨b', _, c', _, e⟩ := h'; simp only [Prod.mk.injEq] at e; exact e.1.symm

/-- both ends of the bond lie in the box -/
def InBox (R : Nat) (e : Bond) : Prop :=
  (-(R : Int) ≤ e.a ∧ e.a ≤ R) ∧ (-(R : Int) ≤ e.b ∧ e.b ≤ R) ∧ (-(R : Int) ≤ e.c ∧ e.c ≤ R) ∧
  (match e.d with | .x => e.a < R | .y => e.b < R | .z => e.c < R)
instance (R : Nat) (e : Bond) : Decidable (InBox R e) := by
  unfold InBox; cases e.d <;> infer_instance
/-- all bonds of the box -/
def bonds (R : Nat) : List Bond :=
  ([Dir.x, .y, .z].flatMap fun d => (atoms R).map fun p => (⟨d, p.1, p.2.1, p.2.2⟩ : Bond)).filter fun e => decide (InBox R e)
theorem mem_bonds {R : Nat} {e : Bond} : e ∈ bonds R ↔ InBox R e := by
  simp only [bonds, List.mem_filter, decide_eq_true_eq, List.mem_flatMap, List.mem_map]
  constructor
  · exact fun h => h.2
  · intro h; refine ⟨⟨e.d, by cases e.d <;> simp, (e.a, e.b, e.c), ?_, rfl⟩, h⟩
    rw [mem_atoms]; exact ⟨mem_ints.2 h.1, mem_ints.2 h.2.1, mem_ints.2 h.2.2.1⟩
theorem nodup_bonds (R : Nat) : (bonds R).Nodup := by
  refine List.Pairwise.filter _ ?_
  apply nodup_flatMap (by decide)
  · intro d _; refine List.Pairwise.map _ ?_ (nodup_atoms R)
    intro p q h e; apply h; obtain ⟨p1, p2, p3⟩ := p; obtain ⟨q1, q2, q3⟩ := q; simp only [Bond.mk.injEq] at e; simp [e.2.1, e.2.2.1, e.2.2.2]
  · intro d _ d' _ x h h'; simp only [List.mem_map] at h h'
    obtain ⟨p, _, rfl⟩ := h; obtain ⟨q, _, e⟩ := h'; simp only [Bond.mk.injEq] at e; exact e.1.symm

/-- all sets of bonds from the list `L` -/
def subsets : List Bond → List BondSet
  | [] => [fun _ => false]
  | e :: L => subsets L ++ (subsets L).map fun w f => if f = e then true else w f
theorem mem_subsets {L : List Bond} {w : BondSet} : w ∈ subsets L ↔ ∀ e, w e = true → e ∈ L := by
  induction L generalizing w with
  | nil =>
    simp only [subsets, List.mem_singleton]
    constructor
    · intro h; subst h; simp
    · intro h; funext e; have := h e; cases hw : w e <;> simp_all
  | cons e L ih =>
    simp only [subsets, List.mem_append, List.mem_map]
    constructor
    · rintro (h | ⟨u, hu, rfl⟩) f hf
      · exact List.mem_cons_of_mem _ (ih.1 h f hf)
      · by_cases h : f = e
        · simp [h]
        · simp only [h, if_false] at hf; exact List.mem_cons_of_mem _ (ih.1 hu f hf)
    · intro h
      cases hw : w e with
      | false =>
        left; apply ih.2; intro f hf
        have := h f hf; simp only [List.mem_cons] at this
        rcases this with rfl | h'
        · simp [hw] at hf
        · exact h'
      | true =>
        right; refine ⟨fun f => if f = e then false else w f, ih.2 ?_, ?_⟩
        · intro f hf; by_cases h1 : f = e
          · simp [h1] at hf
          · simp only [h1, if_false] at hf; have := h f hf; simp only [List.mem_cons, h1, false_or] at this; exact this
        · funext f; by_cases h1 : f = e <;> simp [h1, hw]
theorem nodup_subsets {L : List Bond} (h : L.Nodup) : (subsets L).Nodup := by
  induction L with
  | nil => simp [subsets]
  | cons e L ih =>
    rw [List.nodup_cons] at h
    have off : ∀ w ∈ subsets L, w e = false := by
      intro w hw; cases hh : w e with
      | false => rfl
      | true => exact absurd (mem_subsets.1 hw e hh) h.1
    rw [subsets, List.nodup_append]
    refine ⟨ih h.2, ?_, ?_⟩
    · have key : ∀ u ∈ subsets L, ∀ v ∈ subsets L, (fun f => if f = e then true else u f) = (fun f => if f = e then true else v f) → u = v := by
        intro u hu v hv q; funext f
        by_cases h1 : f = e
        · rw [h1, off u hu, off v hv]
        · have := congrFun q f; simpa [h1] using this
      have := ih h.2
      unfold List.Nodup at *
      rw [List.pairwise_map]
      exact List.Pairwise.imp_of_mem (fun hu hv n q => n (key _ hu _ hv q)) this
    · intro w hw v hv q; subst q
      simp only [List.mem_map] at hv; obtain ⟨u, _, rfl⟩ := hv
      have := off _ hw; simp at this

/-- all sets of bonds of the box -/
def sets (R : Nat) : List BondSet := subsets (bonds R)
theorem mem_sets {R : Nat} {w : BondSet} : w ∈ sets R ↔ ∀ e, w e = true → InBox R e := by
  unfold sets; rw [mem_subsets]; constructor <;> intro h e he
  · exact mem_bonds.1 (h e he)
  · exact mem_bonds.2 (h e he)
theorem nodup_sets (R : Nat) : (sets R).Nodup := nodup_subsets (nodup_bonds R)
/-- number of bonds in the set -/
def size (R : Nat) (w : BondSet) : Nat := (bonds R).countP w

/-! #### Symmetries of the cube, acting on atoms and bonds -/
/-- a symmetry: `f` moves the bonds, `f'` moves them back, `q` moves the atoms -/
structure Sym (R : Nat) (f f' : Bond → Bond) (q q' : Atom → Atom) : Prop where
  box : ∀ e, InBox R e → InBox R (f e)
  box' : ∀ e, InBox R e → InBox R (f' e)
  left : ∀ e, f' (f e) = e
  right : ∀ e, f (f' e) = e
  odd : ∀ w p, odd (fun e => w (f e)) p = Magnet.odd w (q p)
  qleft : ∀ p, q' (q p) = p
  qright : ∀ p, q (q' p) = p
  zero : q (0, 0, 0) = (0, 0, 0)
  at_box : ∀ p, p ∈ atoms R ↔ q p ∈ atoms R

theorem Sym.moves {R f f' q q'} (s : Sym R f f' q q') : Moves (sets R) (fun w e => w (f e)) (fun w e => w (f' e)) where
  mem := fun w hw => mem_sets.2 fun e he => by have := s.box' _ (mem_sets.1 hw _ he); rwa [s.left] at this
  mem' := fun w hw => mem_sets.2 fun e he => by have := s.box _ (mem_sets.1 hw _ he); rwa [s.right] at this
  left := fun w => by funext e; simp [s.right]
  right := fun w => by funext e; simp [s.left]
theorem Sym.size {R f f' q q'} (s : Sym R f f' q q') (w : BondSet) : size R (fun e => w (f e)) = Magnet.size R w := by
  have m : Moves (bonds R) f f' := ⟨fun e h => mem_bonds.2 (s.box e (mem_bonds.1 h)), fun e h => mem_bonds.2 (s.box' e (mem_bonds.1 h)), s.left, s.right⟩
  unfold Magnet.size
  conv => rhs; rw [← (m.perm (nodup_bonds R)).countP_eq, List.countP_map]
  rfl
/-- the ends move along: the moved set has the ends 0 and r exactly if the old one has the ends 0 and q r -/
theorem Sym.ends {R f f' q q'} (s : Sym R f f' q q') (w : BondSet) (r : Atom) : Ends (fun e => w (f e)) r ↔ Ends w (q r) := by
  have inj : ∀ a b, q a = q b ↔ a = b := fun a b => ⟨fun h => by rw [← s.qleft a, ← s.qleft b, h], fun h => by rw [h]⟩
  have z : ∀ p, (q p = (0, 0, 0)) ↔ p = (0, 0, 0) := fun p => by have := inj p (0, 0, 0); rwa [s.zero] at this
  constructor
  · intro h p
    have := h (q' p); rw [s.odd, s.qright] at this; rw [this]
    have e1 : (q' p = (0, 0, 0)) ↔ p = (0, 0, 0) := by rw [← z, s.qright]
    have e2 : (q' p = r) ↔ p = q r := by rw [← inj, s.qright]
    simp only [e1, e2]
  · intro h p; rw [s.odd, h (q p)]; simp only [z, inj]

/-- mirror x → -x, y → -y, z → -z -/
def mx : Bond → Bond | ⟨.x, a, b, c⟩ => ⟨.x, -a - 1, b, c⟩ | ⟨.y, a, b, c⟩ => ⟨.y, -a, b, c⟩ | ⟨.z, a, b, c⟩ => ⟨.z, -a, b, c⟩
def my : Bond → Bond | ⟨.x, a, b, c⟩ => ⟨.x, a, -b, c⟩ | ⟨.y, a, b, c⟩ => ⟨.y, a, -b - 1, c⟩ | ⟨.z, a, b, c⟩ => ⟨.z, a, -b, c⟩
def mz : Bond → Bond | ⟨.x, a, b, c⟩ => ⟨.x, a, b, -c⟩ | ⟨.y, a, b, c⟩ => ⟨.y, a, b, -c⟩ | ⟨.z, a, b, c⟩ => ⟨.z, a, b, -c - 1⟩
/-- mirrors that exchange x and y, or y and z -/
def sxy : Bond → Bond | ⟨.x, a, b, c⟩ => ⟨.y, b, a, c⟩ | ⟨.y, a, b, c⟩ => ⟨.x, b, a, c⟩ | ⟨.z, a, b, c⟩ => ⟨.z, b, a, c⟩
def syz : Bond → Bond | ⟨.x, a, b, c⟩ => ⟨.x, a, c, b⟩ | ⟨.y, a, b, c⟩ => ⟨.z, a, c, b⟩ | ⟨.z, a, b, c⟩ => ⟨.y, a, c, b⟩
/-- a third of a turn around the diagonal, and back -/
def tu : Bond → Bond | ⟨.x, a, b, c⟩ => ⟨.y, c, a, b⟩ | ⟨.y, a, b, c⟩ => ⟨.z, c, a, b⟩ | ⟨.z, a, b, c⟩ => ⟨.x, c, a, b⟩
def tu' : Bond → Bond | ⟨.y, a, b, c⟩ => ⟨.x, b, c, a⟩ | ⟨.z, a, b, c⟩ => ⟨.y, b, c, a⟩ | ⟨.x, a, b, c⟩ => ⟨.z, b, c, a⟩

theorem n1 (a : Int) : -a - 1 = -(a + 1) := by omega
theorem n2 (a : Int) : -(a - 1) - 1 = -a := by omega

macro "symm_tac" : tactic => `(tactic| (
  constructor
  · rintro ⟨d, a, b, c⟩ h; cases d <;> simp only [InBox, mx, my, mz, sxy, syz, tu, tu'] at * <;> omega
  · rintro ⟨d, a, b, c⟩ h; cases d <;> simp only [InBox, mx, my, mz, sxy, syz, tu, tu'] at * <;> omega
  · rintro ⟨d, a, b, c⟩; cases d <;> simp only [mx, my, mz, sxy, syz, tu, tu', Bond.mk.injEq] <;> simp <;> omega
  · rintro ⟨d, a, b, c⟩; cases d <;> simp only [mx, my, mz, sxy, syz, tu, tu', Bond.mk.injEq] <;> simp <;> omega
  · rintro w ⟨a, b, c⟩; simp only [Magnet.odd, mx, my, mz, sxy, syz, tu, tu', n2]; ac_rfl
  · rintro ⟨a, b, c⟩; simp
  · rintro ⟨a, b, c⟩; simp
  · simp
  · rintro ⟨a, b, c⟩; simp only [mem_atoms, mem_ints]; omega))
theorem Mx (R) : Sym R mx mx (fun p => (-p.1, p.2.1, p.2.2)) (fun p => (-p.1, p.2.1, p.2.2)) := by symm_tac
theorem My (R) : Sym R my my (fun p => (p.1, -p.2.1, p.2.2)) (fun p => (p.1, -p.2.1, p.2.2)) := by symm_tac
theorem Mz (R) : Sym R mz mz (fun p => (p.1, p.2.1, -p.2.2)) (fun p => (p.1, p.2.1, -p.2.2)) := by symm_tac
theorem Sxy (R) : Sym R sxy sxy (fun p => (p.2.1, p.1, p.2.2)) (fun p => (p.2.1, p.1, p.2.2)) := by symm_tac
theorem Syz (R) : Sym R syz syz (fun p => (p.1, p.2.2, p.2.1)) (fun p => (p.1, p.2.2, p.2.1)) := by symm_tac
theorem Tu (R) : Sym R tu tu' (fun p => (p.2.2, p.1, p.2.1)) (fun p => (p.2.1, p.2.2, p.1)) := by symm_tac

/-! ### Part C. The numbers of bond sets, modulo 2, 4 and 8 -/

/-- the number of sets with n bonds in the box whose ends are 0 and r (r = 0: closed sets) -/
noncomputable def N (R n : Nat) (r : Atom) : Nat := cnt (sets R) fun w => size R w = n ∧ Ends w r

/-! #### A line of bonds: its parities fix it from the left end -/
theorem line_seg {R : Nat} {m : Int} {u : Int → Bool} (hm : 0 ≤ m) (h0 : ∀ i, i < -(R : Int) → u i = false)
    (h : ∀ i, (u i ^^ u (i - 1)) = (decide (i = 0) ^^ decide (i = m))) (i : Int) : u i = decide (0 ≤ i ∧ i < m) := by
  have key : ∀ k : Nat, u (-(R : Int) - 1 + k) = decide (0 ≤ -(R : Int) - 1 + k ∧ -(R : Int) - 1 + k < m) := by
    intro k; induction k with
    | zero => rw [h0 _ (by omega)]; symm; simp; omega
    | succ k ih =>
      have := h (-(R : Int) - 1 + (k + 1 : Nat))
      rw [show -(R : Int) - 1 + ((k + 1 : Nat) : Int) - 1 = -(R : Int) - 1 + k by omega, ih] at this
      generalize hj : -(R : Int) - 1 + (k : Int) = j at *
      rw [show -(R : Int) - 1 + ((k + 1 : Nat) : Int) = j + 1 by omega] at *
      rw [Bool.eq_iff_iff] at *
      cases hu : u (j + 1) <;> simp only [hu] at this ⊢ <;> by_cases a1 : 0 ≤ j <;> by_cases a2 : j < m <;> by_cases a3 : j + 1 = 0 <;> by_cases a4 : j + 1 = m <;>
        simp [a1, a2, a3, a4] at this ⊢ <;> omega
  by_cases hi : i < -(R : Int)
  · rw [h0 i hi]; symm; simp; omega
  · have := key (i + R + 1).toNat
    rwa [show -(R : Int) - 1 + ((i + R + 1).toNat : Int) = i by omega] at this

theorem line_one {R : Nat} {u : Int → Bool} (h0 : ∀ i, i < -(R : Int) → u i = false)
    (h : ∀ i, (u i ^^ u (i - 1)) = decide (i = 0)) (i : Int) : u i = decide (0 ≤ i) := by
  have key : ∀ k : Nat, u (-(R : Int) - 1 + k) = decide (0 ≤ -(R : Int) - 1 + k) := by
    intro k; induction k with
    | zero => rw [h0 _ (by omega)]; symm; simp; omega
    | succ k ih =>
      have := h (-(R : Int) - 1 + (k + 1 : Nat))
      rw [show -(R : Int) - 1 + ((k + 1 : Nat) : Int) - 1 = -(R : Int) - 1 + k by omega, ih] at this
      generalize hj : -(R : Int) - 1 + (k : Int) = j at *
      rw [show -(R : Int) - 1 + ((k + 1 : Nat) : Int) = j + 1 by omega] at *
      cases hu : u (j + 1) <;> simp only [hu] at this ⊢ <;> by_cases a1 : 0 ≤ j <;> by_cases a3 : j + 1 = 0 <;> simp [a1, a3] at this ⊢ <;> omega
  by_cases hi : i < -(R : Int)
  · rw [h0 i hi]; symm; simp; omega
  · have := key (i + R + 1).toNat
    rwa [show -(R : Int) - 1 + ((i + R + 1).toNat : Int) = i by omega] at this

theorem out_false {R : Nat} {w : BondSet} (hw : w ∈ sets R) {e : Bond} (h : ¬ InBox R e) : w e = false := by
  cases hh : w e with
  | false => rfl
  | true => exact absurd (mem_sets.1 hw e hh) h

/-! #### The bonds beside the axis -/
/-- the four bonds beside the axis at the atom (i, 0, 0) -/
def side (w : BondSet) (i : Int) : Bool := (w ⟨.y, i, 0, 0⟩ ^^ w ⟨.y, i, 0 - 1, 0⟩) ^^ (w ⟨.z, i, 0, 0⟩ ^^ w ⟨.z, i, 0, 0 - 1⟩)
/-- an even number of them at every atom of the axis -/
def Even4 (w : BondSet) : Prop := ∀ i, side w i = false

theorem axis_bonds {R : Nat} {w : BondSet} (hw : w ∈ sets R) {m : Int} (hm : 0 ≤ m) (h : Ends w (m, 0, 0)) (e : Even4 w) (i : Int) :
    w ⟨.x, i, 0, 0⟩ = decide (0 ≤ i ∧ i < m) := by
  apply line_seg (R := R) (u := fun i => w ⟨.x, i, 0, 0⟩) hm
  · intro i hi; apply out_false hw; simp only [InBox]; omega
  · intro i; have a := h (i, 0, 0); have b := e i
    simp only [odd, side] at a b; rw [b] at a; simpa using a

theorem side_my (w : BondSet) (i : Int) : side (fun e => w (my e)) i = side w i := by simp only [side, my]; simp only [Int.neg_zero, Int.zero_sub, Int.neg_neg, Int.sub_self]; ac_rfl
theorem side_mz (w : BondSet) (i : Int) : side (fun e => w (mz e)) i = side w i := by simp only [side, mz]; simp only [Int.neg_zero, Int.zero_sub, Int.neg_neg, Int.sub_self]; ac_rfl
theorem side_syz (w : BondSet) (i : Int) : side (fun e => w (syz e)) i = side w i := by simp only [side, syz]; ac_rfl

/-- a set that is its own image under half a turn around the axis is even beside the axis -/
theorem half_turn {w : BondSet} (h : (fun e => w (my (mz e))) = w) : Even4 w := by
  intro i
  have a := congrFun h ⟨.y, i, 0, 0⟩; have b := congrFun h ⟨.z, i, 0, 0⟩
  simp only [my, mz] at a b
  simp only [side]
  simp only [Int.neg_zero, Int.zero_sub] at a b ⊢
  rw [a, b]; simp

/-- families of 4 or 8: the sets that are not even beside the axis -/
theorem four (R n : Nat) (m : Int) : 4 ∣ cnt (sets R) (fun w => (size R w = n ∧ Ends w (m, 0, 0)) ∧ ¬ Even4 w) := by
  let P : BondSet → Prop := fun w => (size R w = n ∧ Ends w (m, 0, 0)) ∧ ¬ Even4 w
  let fy : BondSet → BondSet := fun w e => w (my e)
  let fz : BondSet → BondSet := fun w e => w (mz e)
  let fs : BondSet → BondSet := fun w e => w (syz e)
  have My' := My R; have Mz' := Mz R; have Ss := Syz R
  have nd := nodup_sets R
  have Py : ∀ w, P (fy w) ↔ P w := fun w => by
    simp only [P, fy, My'.size, My'.ends, Even4, side_my]; simp
  have Pz : ∀ w, P (fz w) ↔ P w := fun w => by
    simp only [P, fz, Mz'.size, Mz'.ends, Even4, side_mz]; simp
  have Ps : ∀ w, P (fs w) ↔ P w := fun w => by
    simp only [P, fs, Ss.size, Ss.ends, Even4, side_syz]
  have yy : ∀ w, fy (fy w) = w := My'.moves.left
  have zz : ∀ w, fz (fz w) = w := Mz'.moves.left
  have yz : ∀ w, fy (fz w) = fz (fy w) := fun w => by
    funext ⟨d, a, b, c⟩; cases d <;> rfl
  have ys : ∀ w, fy (fs w) = fs (fz w) := fun w => by
    funext ⟨d, a, b, c⟩; cases d <;> rfl
  have no : ∀ w, P w → fy (fz w) ≠ w := by
    intro w p h; apply p.2; apply half_turn
    have : (fun e => w (my (mz e))) = fz (fy w) := rfl
    rw [this, ← yz]; exact h
  -- the sets kept by the first mirror, by the second, and the rest
  have s1 := cnt_split (sets R) P (fun w => fy w = w)
  have s2 := cnt_split (sets R) (fun w => P w ∧ ¬ fy w = w) (fun w => fz w = w)
  have e1 : cnt (sets R) (fun w => (P w ∧ ¬ fy w = w) ∧ fz w = w) = cnt (sets R) (fun w => P w ∧ fz w = w) := by
    apply cnt_congr; intro w _; constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · exact fun h => ⟨⟨h.1, fun q => no w h.1 (by rw [h.2, q])⟩, h.2⟩
  have e2 : cnt (sets R) (fun w => P w ∧ fz w = w) = cnt (sets R) (fun w => P w ∧ fy w = w) := by
    rw [← cnt_map Ss.moves nd (fun w => P w ∧ fy w = w)]
    apply cnt_congr; intro w _
    show _ ↔ (P (fs w) ∧ fy (fs w) = fs w)
    rw [Ps, ys]
    have ss : ∀ w, fs (fs w) = w := Ss.moves.left
    constructor
    · exact fun h => ⟨h.1, by rw [h.2]⟩
    · exact fun h => ⟨h.1, (ss _).symm.trans ((congrArg fs h.2).trans (ss _))⟩
  have d2 : 2 ∣ cnt (sets R) (fun w => P w ∧ fy w = w) := by
    apply two_dvd Mz'.moves nd
    · intro w _; show (P (fz w) ∧ fy (fz w) = fz w) ↔ _
      rw [Pz, yz]; constructor
      · exact fun h => ⟨h.1, (zz _).symm.trans ((congrArg fz h.2).trans (zz _))⟩
      · exact fun h => ⟨h.1, by rw [h.2]⟩
    · intro w _ h q; exact no w h.1 (by show fy (fz w) = w; rw [show fz w = w from q, h.2])
  have d4 : 4 ∣ cnt (sets R) (fun w => (P w ∧ ¬ fy w = w) ∧ ¬ fz w = w) := by
    apply four_dvd My'.moves Mz'.moves nd yz
    · intro w _; show ((P (fy w) ∧ ¬ fy (fy w) = fy w) ∧ ¬ fz (fy w) = fy w) ↔ _
      rw [Py, yy, ← yz]
      have : (fy (fz w) = fy w) ↔ fz w = w := ⟨fun h => (yy _).symm.trans ((congrArg fy h).trans (yy _)), fun h => by rw [h]⟩
      rw [this, eq_comm (a := w)]
    · intro w _; show ((P (fz w) ∧ ¬ fy (fz w) = fz w) ∧ ¬ fz (fz w) = fz w) ↔ _
      rw [Pz, zz, yz]
      have : (fz (fy w) = fz w) ↔ fy w = w := ⟨fun h => (zz _).symm.trans ((congrArg fz h).trans (zz _)), fun h => by rw [h]⟩
      rw [this, eq_comm (a := w)]
    · intro w _ h; exact h.1.2
    · intro w _ h; exact h.2
    · intro w _ h; exact no w h.1.1
  show 4 ∣ cnt (sets R) P
  omega

/-! #### Shortening the straight piece bond by bond -/
/-- take the bond e away if it is there, add it if it is not -/
def flip (e : Bond) (w : BondSet) : BondSet := fun f => if f = e then !(w f) else w f
theorem flip_flip (e : Bond) (w : BondSet) : flip e (flip e w) = w := by funext f; by_cases h : f = e <;> simp [flip, h]
theorem flip_moves {R : Nat} {e : Bond} (he : InBox R e) : Moves (sets R) (flip e) (flip e) := by
  have : ∀ w ∈ sets R, flip e w ∈ sets R := by
    intro w hw; rw [mem_sets]; intro f hf
    by_cases h : f = e
    · rw [h]; exact he
    · simp only [flip, h, if_false] at hf; exact mem_sets.1 hw f hf
  exact ⟨this, this, flip_flip e, flip_flip e⟩
theorem size_flip {R : Nat} {e : Bond} (he : InBox R e) {w : BondSet} (h : w e = true) : size R (flip e w) + 1 = size R w := by
  have key : ∀ L : List Bond, L.Nodup → e ∈ L → L.countP (flip e w) + 1 = L.countP w := by
    intro L; induction L with
    | nil => simp
    | cons f L ih =>
      intro nd hm; rw [List.nodup_cons] at nd
      by_cases hf : f = e
      · subst hf
        have : L.countP (flip f w) = L.countP w := by
          apply List.countP_congr; intro g hg
          have : g ≠ f := fun q => nd.1 (q ▸ hg)
          simp [flip, this]
        rw [List.countP_cons, List.countP_cons, this]; simp [flip, h]
      · have := ih nd.2 (by simpa [Ne.symm hf] using hm)
        rw [List.countP_cons, List.countP_cons]
        have e1 : flip e w f = w f := by simp [flip, hf]
        rw [e1]; omega
  exact key _ (nodup_bonds R) (mem_bonds.2 he)
theorem odd_flip (w : BondSet) (m : Int) (p : Atom) :
    odd (flip ⟨.x, m, 0, 0⟩ w) p = (odd w p ^^ (decide (p = (m, 0, 0)) ^^ decide (p = (m + 1, 0, 0)))) := by
  obtain ⟨a, b, c⟩ := p
  have fl : ∀ f, flip ⟨.x, m, 0, 0⟩ w f = (w f ^^ decide (f = ⟨.x, m, 0, 0⟩)) := by
    intro f; by_cases h : f = ⟨.x, m, 0, 0⟩ <;> simp [flip, h]
  simp only [odd, fl, Bond.mk.injEq, Prod.mk.injEq]
  have e1 : (a - 1 = m) ↔ a = m + 1 := by omega
  simp only [e1, true_and, reduceCtorEq, false_and, decide_false, Bool.xor_false]
  ac_rfl

/-- even sets with n bonds and the ends 0 and (m, 0, 0) -/
noncomputable def G (R n : Nat) (m : Int) : Nat := cnt (sets R) fun w => (size R w = n ∧ Ends w (m, 0, 0)) ∧ Even4 w
theorem side_flip (w : BondSet) (m i : Int) : side (flip ⟨.x, m, 0, 0⟩ w) i = side w i := by simp [side, flip]
theorem ends_flip (w : BondSet) {m : Int} : Ends (flip ⟨.x, m, 0, 0⟩ w) (m, 0, 0) ↔ Ends w (m + 1, 0, 0) := by
  unfold Ends
  constructor <;> intro h p <;> have := h p <;> rw [odd_flip] at * <;>
    cases h1 : odd w p <;> cases h2 : decide (p = (0, 0, 0)) <;> cases h3 : decide (p = (m, 0, 0)) <;> cases h4 : decide (p = (m + 1, 0, 0)) <;> simp_all

theorem G_step {R n m : Nat} (hm : m < R) : G R (n + 1) ((m : Int) + 1) = G R n m := by
  have he : InBox R ⟨.x, m, 0, 0⟩ := by simp only [InBox]; omega
  unfold G
  rw [← cnt_map (flip_moves he) (nodup_sets R) (fun w => (size R w = n ∧ Ends w (m, 0, 0)) ∧ Even4 w)]
  apply cnt_congr; intro w hw
  simp only [ends_flip, Even4, side_flip]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have : w ⟨.x, m, 0, 0⟩ = true := by rw [axis_bonds hw (by omega) h2 h3]; simp; omega
    have := size_flip he this; exact ⟨⟨by omega, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have : w ⟨.x, m, 0, 0⟩ = true := by rw [axis_bonds hw (by omega) h2 h3]; simp; omega
    have := size_flip he this; exact ⟨⟨by omega, h2⟩, h3⟩
theorem G_zero {R m : Nat} (hm : m < R) : G R 0 ((m : Int) + 1) = 0 := by
  have he : InBox R ⟨.x, m, 0, 0⟩ := by simp only [InBox]; omega
  apply cnt_zero; rintro w hw ⟨⟨h1, h2⟩, h3⟩
  have : w ⟨.x, m, 0, 0⟩ = true := by rw [axis_bonds hw (by omega) h2 h3]; simp; omega
  have := size_flip he this; omega
theorem G_all {R m : Nat} (hm : m ≤ R) (n : Nat) : G R n m = if m ≤ n then G R (n - m) 0 else 0 := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    cases n with
    | zero => rw [Int.natCast_add_one, G_zero (by omega)]; simp
    | succ n => rw [Int.natCast_add_one, G_step (by omega), ih (by omega)]; simp

/-- **Line (4) of the board.** Along the axis: N(n; 0, m) and N(n-m; closed) have the same remainder modulo 4. -/
theorem axis_law {R m : Nat} (hm : m ≤ R) (n : Nat) : ∃ k : Int, (N R n (m, 0, 0) : Int) = (if m ≤ n then (N R (n - m) (0, 0, 0) : Int) else 0) + 4 * k := by
  have a := cnt_split (sets R) (fun w => size R w = n ∧ Ends w (m, 0, 0)) Even4
  obtain ⟨k, hk⟩ := four R n m
  have g := G_all hm n
  unfold G at g
  by_cases h : m ≤ n
  · have b := cnt_split (sets R) (fun w => size R w = n - m ∧ Ends w (0, 0, 0)) Even4
    obtain ⟨j, hj⟩ := four R (n - m) 0
    rw [if_pos h] at g ⊢
    refine ⟨k - j, ?_⟩; unfold N; omega
  · rw [if_neg h] at g ⊢; refine ⟨k, ?_⟩; unfold N; omega

/-- **Line (6) of the board.** No set that is its own mirror image under x ↔ y has the ends 0 and (a, a, 0) with a ≠ 0. -/
theorem no_mirror {R : Nat} {w : BondSet} (hw : w ∈ sets R) (h : (fun e => w (sxy e)) = w) {a : Int} (ha : a ≠ 0) (e : Ends w (a, a, 0)) : False := by
  have u := line_one (R := R) (u := fun i => w ⟨.z, 0, 0, i⟩) (fun i hi => out_false hw (by simp only [InBox]; omega)) (fun i => by
    have o := e (0, 0, i)
    have x1 := congrFun h ⟨.x, 0, 0, i⟩; have x2 := congrFun h ⟨.x, 0 - 1, 0, i⟩
    simp only [sxy] at x1 x2
    simp only [odd, ← x1, ← x2] at o
    have : ¬ ((0, 0, i) = (a, a, (0 : Int))) := by simp; omega
    simp only [this, decide_false, Bool.xor_false, Prod.mk.injEq, true_and] at o
    rw [← o]; generalize w _ = p; generalize w _ = q; cases p <;> cases q <;> simp) R
  have := out_false hw (e := ⟨.z, 0, 0, R⟩) (by simp only [InBox]; omega)
  simp only [this] at u; symm at u; simp at u

/-! ### Part D. All end points together, and the two laws -/

/-- two sums over the same list whose terms agree up to multiples of d -/
theorem sum_mod {α : Type} (d : Int) (l : List α) (f g : α → Int) (h : ∀ a ∈ l, d ∣ f a - g a) : d ∣ (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (by simp); have h2 := ih fun b hb => h b (by simp [hb])
    simp only [List.map_cons, List.sum_cons]
    obtain ⟨x, hx⟩ := h1; obtain ⟨y, hy⟩ := h2; exact ⟨x + y, by rw [Int.mul_add]; omega⟩
theorem sum_mul {α : Type} (c : Int) (l : List α) (f : α → Int) : (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

/-- the ends determine the end point -/
theorem ends_unique {w : BondSet} {r s : Atom} (h : Ends w r) (k : Ends w s) : r = s := by
  have a := h r; have b := k r; rw [a] at b
  by_cases e : r = s
  · exact e
  · simp [e] at b

/-- numerator of the susceptibility: all sets with n bonds, summed over the end point r in the box -/
noncomputable def total (R n : Nat) : Nat := ((atoms R).map fun r => N R n r).sum

/-- the sets with n bonds whose end point r has the property P -/
noncomputable def E (R n : Nat) (P : Atom → Prop) : Nat := cnt (sets R) fun w => size R w = n ∧ ∃ r, r ∈ atoms R ∧ P r ∧ Ends w r

theorem E_congr {R n : Nat} {P Q : Atom → Prop} (h : ∀ r ∈ atoms R, (P r ↔ Q r)) : E R n P = E R n Q := by
  apply cnt_congr; intro w _
  constructor <;> rintro ⟨a, r, b, c, d⟩
  · exact ⟨a, r, b, (h r b).1 c, d⟩
  · exact ⟨a, r, b, (h r b).2 c, d⟩
theorem E_split (R n : Nat) (P Q : Atom → Prop) : E R n P = E R n (fun r => P r ∧ Q r) + E R n (fun r => P r ∧ ¬ Q r) := by
  unfold E
  rw [cnt_split _ _ (fun w => ∃ r, Q r ∧ Ends w r)]
  congr 1 <;> apply cnt_congr <;> intro w _
  · constructor
    · rintro ⟨⟨a, r, b, c, d⟩, s, e, f⟩; have := ends_unique d f; subst this; exact ⟨a, r, b, ⟨c, e⟩, d⟩
    · rintro ⟨a, r, b, ⟨c, e⟩, d⟩; exact ⟨⟨a, r, b, c, d⟩, r, e, d⟩
  · constructor
    · rintro ⟨⟨a, r, b, c, d⟩, e⟩; exact ⟨a, r, b, ⟨c, fun q => e ⟨r, q, d⟩⟩, d⟩
    · rintro ⟨a, r, b, ⟨c, e⟩, d⟩; refine ⟨⟨a, r, b, c, d⟩, ?_⟩; rintro ⟨s, q, f⟩; have := ends_unique d f; subst this; exact e q
theorem E_sym {R n : Nat} {f f' q q'} (s : Sym R f f' q q') (P : Atom → Prop) : E R n (fun r => P (q r)) = E R n P := by
  symm; unfold E
  rw [← cnt_map s.moves (nodup_sets R) (fun w => size R w = n ∧ ∃ r, r ∈ atoms R ∧ P (q r) ∧ Ends w r)]
  apply cnt_congr; intro w _
  rw [s.size]
  constructor
  · rintro ⟨a, r, b, c, d⟩
    exact ⟨a, q' r, (s.at_box _).2 (by rwa [s.qright]), by rwa [s.qright], by rw [s.ends, s.qright]; exact d⟩
  · rintro ⟨a, r, b, c, d⟩
    exact ⟨a, q r, (s.at_box _).1 b, c, (s.ends w r).1 d⟩

/-- a mirror: the places on it, and twice the places on one side -/
theorem half {R n : Nat} {f f' q q'} (s : Sym R f f' q q') (P Z L : Atom → Prop) (hP : ∀ r, P (q r) ↔ P r)
    (h : ∀ r, L (q r) ↔ (¬ Z r ∧ ¬ L r)) (h' : ∀ r, L r → ¬ Z r) :
    E R n P = E R n (fun r => P r ∧ Z r) + 2 * E R n (fun r => P r ∧ L r) := by
  have a := E_split R n P Z
  have b := E_split R n (fun r => P r ∧ ¬ Z r) L
  have c : E R n (fun r => (P r ∧ ¬ Z r) ∧ L r) = E R n (fun r => P r ∧ L r) :=
    E_congr fun r _ => ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, h' r x.2⟩, x.2⟩⟩
  have d : E R n (fun r => (P r ∧ ¬ Z r) ∧ ¬ L r) = E R n (fun r => P r ∧ L r) := by
    rw [← E_sym s (fun r => P r ∧ L r)]
    apply E_congr; intro r _; show _ ↔ (P (q r) ∧ L (q r)); rw [hP, h]
    constructor
    · exact fun x => ⟨x.1.1, x.1.2, x.2⟩
    · exact fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  omega

/-- **Line (7) of the board:** all end points sorted by the symmetry of the cube. -/
theorem sorted (R n : Nat) : E R n (fun _ => True)
    = N R n (0, 0, 0) + 6 * E R n (fun r => r.1 > 0 ∧ r.2.1 = 0 ∧ r.2.2 = 0)
      + 12 * E R n (fun r => r.1 > 0 ∧ r.2.1 > 0 ∧ r.2.2 = 0) + 8 * E R n (fun r => r.1 > 0 ∧ r.2.1 > 0 ∧ r.2.2 > 0) := by
  have X := fun P hP => half (n := n) (Mx R) P (fun r => r.1 = 0) (fun r => r.1 > 0) hP (fun r => by show -r.1 > 0 ↔ _; omega) (fun r => by omega)
  have Y := fun P hP => half (n := n) (My R) P (fun r => r.2.1 = 0) (fun r => r.2.1 > 0) hP (fun r => by show -r.2.1 > 0 ↔ _; omega) (fun r => by omega)
  have Z := fun P hP => half (n := n) (Mz R) P (fun r => r.2.2 = 0) (fun r => r.2.2 > 0) hP (fun r => by show -r.2.2 > 0 ↔ _; omega) (fun r => by omega)
  have x := X (fun _ => True) (fun _ => Iff.rfl)
  have y0 := Y (fun r => True ∧ r.1 = 0) (fun _ => Iff.rfl)
  have y1 := Y (fun r => True ∧ r.1 > 0) (fun _ => Iff.rfl)
  have z00 := Z (fun r => (True ∧ r.1 = 0) ∧ r.2.1 = 0) (fun _ => Iff.rfl)
  have z01 := Z (fun r => (True ∧ r.1 = 0) ∧ r.2.1 > 0) (fun _ => Iff.rfl)
  have z10 := Z (fun r => (True ∧ r.1 > 0) ∧ r.2.1 = 0) (fun _ => Iff.rfl)
  have z11 := Z (fun r => (True ∧ r.1 > 0) ∧ r.2.1 > 0) (fun _ => Iff.rfl)
  have o : E R n (fun r => ((True ∧ r.1 = 0) ∧ r.2.1 = 0) ∧ r.2.2 = 0) = N R n (0, 0, 0) := by
    unfold E N; apply cnt_congr; intro w _
    constructor
    · rintro ⟨a, ⟨r1, r2, r3⟩, b, c, d⟩; simp only at c; obtain ⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩ := c; exact ⟨a, d⟩
    · rintro ⟨a, d⟩; exact ⟨a, (0, 0, 0), by simp only [mem_atoms, mem_ints]; omega, by simp, d⟩
  -- the axis points
  have a1 : E R n (fun r => ((True ∧ r.1 > 0) ∧ r.2.1 = 0) ∧ r.2.2 = 0) = E R n (fun r => r.1 > 0 ∧ r.2.1 = 0 ∧ r.2.2 = 0) := E_congr fun r _ => by simp only [true_and]; omega
  have a2 : E R n (fun r => ((True ∧ r.1 = 0) ∧ r.2.1 > 0) ∧ r.2.2 = 0) = E R n (fun r => r.1 > 0 ∧ r.2.1 = 0 ∧ r.2.2 = 0) := by
    rw [← E_sym (Sxy R) (fun r => r.1 > 0 ∧ r.2.1 = 0 ∧ r.2.2 = 0)]; exact E_congr fun r _ => by show _ ↔ (r.2.1 > 0 ∧ r.1 = 0 ∧ r.2.2 = 0); simp only [true_and]; omega
  have a3 : E R n (fun r => ((True ∧ r.1 = 0) ∧ r.2.1 = 0) ∧ r.2.2 > 0) = E R n (fun r => ((True ∧ r.1 = 0) ∧ r.2.1 > 0) ∧ r.2.2 = 0) := by
    rw [← E_sym (Syz R) (fun r => ((True ∧ r.1 = 0) ∧ r.2.1 > 0) ∧ r.2.2 = 0)]; exact E_congr fun r _ => by show _ ↔ (((True ∧ r.1 = 0) ∧ r.2.2 > 0) ∧ r.2.1 = 0); simp only [true_and]; omega
  -- the points in the planes
  have b1 : E R n (fun r => ((True ∧ r.1 > 0) ∧ r.2.1 > 0) ∧ r.2.2 = 0) = E R n (fun r => r.1 > 0 ∧ r.2.1 > 0 ∧ r.2.2 = 0) := E_congr fun r _ => by simp only [true_and]; omega
  have b2 : E R n (fun r => ((True ∧ r.1 > 0) ∧ r.2.1 = 0) ∧ r.2.2 > 0) = E R n (fun r => r.1 > 0 ∧ r.2.1 > 0 ∧ r.2.2 = 0) := by
    rw [← E_sym (Syz R) (fun r => r.1 > 0 ∧ r.2.1 > 0 ∧ r.2.2 = 0)]; exact E_congr fun r _ => by show _ ↔ (r.1 > 0 ∧ r.2.2 > 0 ∧ r.2.1 = 0); simp only [true_and]; omega
  have b3 : E R n (fun r => ((True ∧ r.1 = 0) ∧ r.2.1 > 0) ∧ r.2.2 > 0) = E R n (fun r => ((True ∧ r.1 > 0) ∧ r.2.1 = 0) ∧ r.2.2 > 0) := by
    rw [← E_sym (Sxy R) (fun r => ((True ∧ r.1 > 0) ∧ r.2.1 = 0) ∧ r.2.2 > 0)]; exact E_congr fun r _ => by show _ ↔ (((True ∧ r.2.1 > 0) ∧ r.1 = 0) ∧ r.2.2 > 0); simp only [true_and]; omega
  have c1 : E R n (fun r => ((True ∧ r.1 > 0) ∧ r.2.1 > 0) ∧ r.2.2 > 0) = E R n (fun r => r.1 > 0 ∧ r.2.1 > 0 ∧ r.2.2 > 0) := E_congr fun r _ => by simp only [true_and]; omega
  omega

/-- the sets that end in a plane, off the axes, come in pairs -/
theorem plane_even (R n : Nat) : 2 ∣ E R n (fun r => r.1 > 0 ∧ r.2.1 > 0 ∧ r.2.2 = 0) := by
  have s := Sxy R
  apply two_dvd s.moves (nodup_sets R)
  · intro w _; rw [s.size]
    constructor
    · rintro ⟨a, r, b, c, d⟩; exact ⟨a, _, (s.at_box _).1 b, ⟨c.2.1, c.1, c.2.2⟩, (s.ends w r).1 d⟩
    · rintro ⟨a, r, b, c, d⟩; exact ⟨a, (r.2.1, r.1, r.2.2), (s.at_box _).1 b, ⟨c.2.1, c.1, c.2.2⟩, (s.ends w _).2 d⟩
  · rintro w hw ⟨a, r, b, c, d⟩ h
    have d' : Ends w (r.2.1, r.1, r.2.2) := (s.ends w r).1 (by rw [h]; exact d)
    have e := ends_unique d d'
    obtain ⟨r1, r2, r3⟩ := r; simp only [Prod.mk.injEq] at e c; obtain ⟨e1, _, _⟩ := e; subst e1
    obtain ⟨c1, _, c3⟩ := c; subst c3
    exact no_mirror hw h (by omega) d

theorem total_eq (R n : Nat) : total R n = E R n (fun _ => True) := by
  have key : ∀ V : List Atom, V.Nodup → (V.map fun r => N R n r).sum = cnt (sets R) fun w => size R w = n ∧ ∃ r, r ∈ V ∧ Ends w r := by
    intro V; induction V with
    | nil => intro _; symm; apply cnt_zero; simp
    | cons r V ih =>
      intro nd; rw [List.nodup_cons] at nd
      rw [List.map_cons, List.sum_cons, ih nd.2]; unfold N
      rw [← cnt_or]
      · apply cnt_congr; intro w _
        constructor
        · rintro (⟨a, b⟩ | ⟨a, s, b, c⟩)
          · exact ⟨a, r, by simp, b⟩
          · exact ⟨a, s, by simp [b], c⟩
        · rintro ⟨a, s, b, c⟩; rw [List.mem_cons] at b; rcases b with rfl | b
          · exact Or.inl ⟨a, c⟩
          · exact Or.inr ⟨a, s, b, c⟩
      · rintro w _ ⟨⟨_, b⟩, _, s, c, d⟩; have := ends_unique b d; subst this; exact nd.1 c
  unfold total; rw [key _ (nodup_atoms R)]; unfold E
  apply cnt_congr; intro w _; simp

/-- the points of the axis one by one -/
theorem axis_sum (R n : Nat) : E R n (fun r => r.1 > 0 ∧ r.2.1 = 0 ∧ r.2.2 = 0) = ((List.range R).map fun m => N R n (((m + 1 : Nat) : Int), 0, 0)).sum := by
  have key : ∀ M, M ≤ R → ((List.range M).map fun m => N R n (((m + 1 : Nat) : Int), 0, 0)).sum = E R n (fun r => (r.1 > 0 ∧ r.1 ≤ M) ∧ r.2.1 = 0 ∧ r.2.2 = 0) := by
    intro M; induction M with
    | zero => intro _; symm; apply cnt_zero; rintro w _ ⟨_, r, _, c, _⟩; omega
    | succ M ih =>
      intro hM
      rw [List.range_succ, List.map_append, List.sum_append, ih (by omega), E_split R n (fun r => (r.1 > 0 ∧ r.1 ≤ ((M + 1 : Nat) : Int)) ∧ r.2.1 = 0 ∧ r.2.2 = 0) (fun r => r.1 ≤ M)]
      congr 1
      · apply E_congr; intro r _; omega
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        unfold N E; apply cnt_congr; intro w _
        constructor
        · rintro ⟨a, b⟩; exact ⟨a, (((M + 1 : Nat) : Int), 0, 0), by simp only [mem_atoms, mem_ints]; omega, ⟨⟨⟨by show ((M + 1 : Nat) : Int) > 0; omega, Int.le_refl _⟩, rfl, rfl⟩, by show ¬ ((M + 1 : Nat) : Int) ≤ M; omega⟩, b⟩
        · rintro ⟨a, ⟨r1, r2, r3⟩, b, c, d⟩; simp only at c; obtain ⟨⟨⟨c1, c2⟩, c3, c4⟩, c5⟩ := c; subst c3; subst c4
          have : r1 = ((M + 1 : Nat) : Int) := by omega
          subst this; exact ⟨a, d⟩
  rw [key R (Nat.le_refl R)]
  apply E_congr; intro r hr; rw [mem_atoms, mem_ints] at hr; omega

/-- **The heart of the first law:** the numerator, modulo 8, in terms of closed sets alone. -/
theorem total_mod8 {R n : Nat} (hn : n ≤ R) : (8 : Int) ∣ (total R n : Int) - (N R n (0, 0, 0) + 6 * ((List.range n).map fun j => (N R j (0, 0, 0) : Int)).sum) := by
  have a := sorted R n; rw [← total_eq] at a
  obtain ⟨p, hp⟩ := plane_even R n
  have b := axis_sum R n
  -- the axis points modulo 4
  have c : (4 : Int) ∣ ((List.range R).map fun m => (N R n (((m + 1 : Nat) : Int), 0, 0) : Int)).sum
      - ((List.range R).map fun m => if m + 1 ≤ n then (N R (n - (m + 1)) (0, 0, 0) : Int) else 0).sum := by
    apply sum_mod; intro m hm; rw [List.mem_range] at hm
    obtain ⟨k, hk⟩ := axis_law (R := R) (m := m + 1) (by omega) n
    exact ⟨k, by rw [hk]; omega⟩
  have cast : ((List.range R).map fun m => (N R n (((m + 1 : Nat) : Int), 0, 0) : Int)).sum = (((List.range R).map fun m => N R n (((m + 1 : Nat) : Int), 0, 0)).sum : Nat) := by
    generalize List.range R = l; induction l with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  -- reorder: m + 1 = 1 … n against j = 0 … n - 1
  have d : ((List.range R).map fun m => if m + 1 ≤ n then (N R (n - (m + 1)) (0, 0, 0) : Int) else 0).sum = ((List.range n).map fun j => (N R j (0, 0, 0) : Int)).sum := by
    have cut : ∀ t, n + t ≤ R → ((List.range (n + t)).map fun m => if m + 1 ≤ n then (N R (n - (m + 1)) (0, 0, 0) : Int) else 0).sum
        = ((List.range n).map fun m => (N R (n - (m + 1)) (0, 0, 0) : Int)).sum := by
      intro t; induction t with
      | zero => intro _; congr 1; apply List.map_congr_left; intro m hm; rw [List.mem_range] at hm; rw [if_pos (by omega)]
      | succ t ih => intro h; rw [show n + (t + 1) = (n + t) + 1 by omega, List.range_succ, List.map_append, List.sum_append, ih (by omega)]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; rw [if_neg (by omega)]; simp
    have := cut (R - n) (by omega); rw [show n + (R - n) = R by omega] at this; rw [this]
    have rev : ∀ (F : Nat → Int) n, ((List.range n).map fun m => F (n - (m + 1))).sum = ((List.range n).map F).sum := by
      intro F n; induction n with
      | zero => rfl
      | succ n ih =>
        conv => lhs; rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
        rw [List.range_succ, List.map_append, List.sum_append, ← ih]
        have : ((fun m => F (n + 1 - (m + 1))) ∘ Nat.succ) = fun m => F (n - (m + 1)) := by funext m; simp only [Function.comp]; congr 1; omega
        rw [this]; simp; omega
    exact rev (fun j => (N R j (0, 0, 0) : Int)) n
  rw [d, cast, ← b] at c
  obtain ⟨k, hk⟩ := c
  exact ⟨(E R n (fun r => r.1 > 0 ∧ r.2.1 > 0 ∧ r.2.2 > 0) : Int) + 3 * p + 3 * k, by omega⟩

/-! #### Divisibility by three -/
theorem o3 : ∀ e, tu (tu e) = tu' e := by rintro ⟨d, a, b, c⟩; cases d <;> rfl
theorem tu_ne (e : Bond) : tu e ≠ e := by obtain ⟨d, a, b, c⟩ := e; cases d <;> simp [tu]
/-- if the third of a turn keeps the set, its bonds come in threes -/
theorem size_three {R : Nat} {w : BondSet} (h : (fun e => w (tu e)) = w) : 3 ∣ size R w := by
  have m : Moves (bonds R) tu tu' := ⟨fun e h => mem_bonds.2 ((Tu R).box e (mem_bonds.1 h)), fun e h => mem_bonds.2 ((Tu R).box' e (mem_bonds.1 h)), (Tu R).left, (Tu R).right⟩
  have : size R w = cnt (bonds R) (fun e => w e = true) := by unfold size cnt; apply List.countP_congr; intro e _; simp
  rw [this]
  exact three_dvd m (nodup_bonds R) o3 (fun e _ => by have q : w (tu e) = w e := congrFun h e; rw [q]) (fun e _ _ => tu_ne e)
theorem turn3 (w : BondSet) : (fun e => (fun e => (fun e => w (tu e)) e) (tu e)) = fun e => w (tu' e) := by funext e; simp only [o3]
theorem total_mod3 {R n : Nat} (hn : ¬ 3 ∣ n) : 3 ∣ total R n := by
  rw [total_eq]
  have s := Tu R
  refine three_dvd s.moves (nodup_sets R) turn3 ?_ ?_
  · intro w _; rw [s.size]
    constructor
    · rintro ⟨a, r, b, c, d⟩; exact ⟨a, _, (s.at_box _).1 b, trivial, (s.ends w r).1 d⟩
    · rintro ⟨a, r, b, c, d⟩; exact ⟨a, (r.2.1, r.2.2, r.1), (s.at_box _).2 b, trivial, (s.ends w _).2 d⟩
  · rintro w _ ⟨a, _⟩ h; apply hn; rw [← a]; exact size_three h
theorem closed_mod3 {R n : Nat} (hn : ¬ 3 ∣ n) : 3 ∣ N R n (0, 0, 0) := by
  have s := Tu R
  refine three_dvd s.moves (nodup_sets R) turn3 ?_ ?_
  · intro w _; rw [s.size, s.ends]
  · rintro w _ ⟨a, _⟩ h; apply hn; rw [← a]; exact size_three h

/-- there is exactly one set without bonds -/
theorem closed_zero (R : Nat) : N R 0 (0, 0, 0) = 1 := by
  have e0 : (fun _ => false : BondSet) ∈ sets R := mem_sets.2 (by simp)
  have : ∀ l : List BondSet, l.Nodup → (fun _ => false : BondSet) ∈ l → cnt l (fun w => w = fun _ => false) = 1 := by
    intro l; unfold cnt; induction l with
    | nil => simp
    | cons a l ih =>
      intro nd h; rw [List.nodup_cons] at nd; rw [List.countP_cons]
      by_cases ha : a = fun _ => false
      · have z : cnt l (fun w => w = fun _ => false) = 0 := cnt_zero fun b hb q => nd.1 (by rw [ha, ← q]; exact hb)
        unfold cnt at z; rw [z]; simp [ha]
      · have := ih nd.2 (by simpa [Ne.symm ha] using h); rw [this]; simp [ha]
  rw [← this (sets R) (nodup_sets R) e0]
  apply cnt_congr; intro w hw
  constructor
  · rintro ⟨a, _⟩; funext e
    cases h : w e with
    | false => rfl
    | true =>
      unfold size at a; rw [List.countP_eq_zero] at a
      exact absurd h (a e (mem_bonds.2 (mem_sets.1 hw e h)))
  · intro h; subst h; refine ⟨by simp [size], ?_⟩
    intro p; simp [odd]

/-! ### The two laws -/
/-- `X` is the power series (total) / (closed): the susceptibility of the box. Written without division:
    total n = closed 0 · X n + closed 1 · X (n-1) + … + closed n · X 0 for every n. -/
def IsChi (R : Nat) (X : Nat → Int) : Prop :=
  ∀ n, ((List.range (n + 1)).map fun k => (N R k (0, 0, 0) : Int) * X (n - k)).sum = total R n

theorem chi_split {R : Nat} {X : Nat → Int} (h : IsChi R X) (n : Nat) :
    X n + ((List.range n).map fun k => (N R (k + 1) (0, 0, 0) : Int) * X (n - (k + 1))).sum = total R n := by
  have := h n
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, closed_zero] at this
  simp only [Nat.sub_zero, Int.natCast_one, Int.one_mul] at this
  exact this

/-- **First law.** In the box from -R to R every coefficient from 1 to R leaves the remainder 6 when divided by 8. -/
theorem law8 {R : Nat} {X : Nat → Int} (h : IsChi R X) {n : Nat} (h1 : 1 ≤ n) (hn : n ≤ R) : X n % 8 = 6 := by
  have zero : (8 : Int) ∣ X 0 - 1 := by
    have a := chi_split h 0; have b := total_mod8 (R := R) (n := 0) (by omega)
    simp only [List.range_zero, List.map_nil, List.sum_nil] at a b; rw [closed_zero] at b; omega
  have key : ∀ n, 1 ≤ n → n ≤ R → (8 : Int) ∣ X n - 6 := by
    intro n; induction n using Nat.strongRecOn with
    | _ n ih =>
      intro h1 hn
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have a := chi_split h (n + 1)
      rw [List.range_succ, List.map_append, List.sum_append] at a
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.sub_self, Int.add_zero] at a
      have b : (8 : Int) ∣ ((List.range n).map fun k => (N R (k + 1) (0, 0, 0) : Int) * X (n + 1 - (k + 1))).sum - ((List.range n).map fun k => 6 * (N R (k + 1) (0, 0, 0) : Int)).sum := by
        apply sum_mod; intro k hk; rw [List.mem_range] at hk
        obtain ⟨t, ht⟩ := ih (n + 1 - (k + 1)) (by omega) (by omega) (by omega)
        refine ⟨(N R (k + 1) (0, 0, 0) : Int) * t, ?_⟩
        rw [show X (n + 1 - (k + 1)) = 8 * t + 6 by omega]; grind
      rw [sum_mul] at b
      have c := total_mod8 hn
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, closed_zero] at c
      obtain ⟨t, ht⟩ := zero
      have e : (N R (n + 1) (0, 0, 0) : Int) * X 0 = N R (n + 1) (0, 0, 0) + 8 * ((N R (n + 1) (0, 0, 0) : Int) * t) := by
        rw [show X 0 = 8 * t + 1 by omega]; grind
      rw [e] at a
      have g : ((List.range n).map ((fun j => (N R j (0, 0, 0) : Int)) ∘ Nat.succ)).sum = ((List.range n).map fun k => (N R (k + 1) (0, 0, 0) : Int)).sum := rfl
      rw [g] at c
      omega
  have := key n h1 hn; omega

/-- **Second law.** Every coefficient whose number is not divisible by 3 is divisible by 3. -/
theorem law3 {R : Nat} {X : Nat → Int} (h : IsChi R X) {n : Nat} (hn : ¬ 3 ∣ n) : (3 : Int) ∣ X n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    have a := chi_split h n
    have b : (3 : Int) ∣ ((List.range n).map fun k => (N R (k + 1) (0, 0, 0) : Int) * X (n - (k + 1))).sum - ((List.range n).map fun _ => (0 : Int)).sum := by
      apply sum_mod; intro k hk; rw [List.mem_range] at hk; rw [Int.sub_zero]
      by_cases q : 3 ∣ k + 1
      · exact Int.dvd_mul_of_dvd_right (ih _ (by omega) (by omega))
      · obtain ⟨t, ht⟩ := closed_mod3 (R := R) q
        exact Int.dvd_mul_of_dvd_left ⟨t, by omega⟩
    have z : ((List.range n).map fun _ => (0 : Int)).sum = 0 := by
      generalize List.range n = l; induction l with
      | nil => rfl
      | cons x l ih => simp [ih]
    obtain ⟨t, ht⟩ := total_mod3 (R := R) hn
    omega

/-- **Both together:** remainder 6 modulo 24 whenever 3 does not divide n. -/
theorem law24 {R : Nat} {X : Nat → Int} (h : IsChi R X) {n : Nat} (hn : n ≤ R) (h3 : ¬ 3 ∣ n) : X n % 24 = 6 := by
  have a := law8 h (n := n) (by omega) hn
  have b := law3 h h3
  omega

/-! ### Part E. The endless magnet: a larger box does not change the coefficients up to R -/

/-- the two ends of a bond -/
def src (e : Bond) : Atom := (e.a, e.b, e.c)
def tgt (e : Bond) : Atom := match e.d with | .x => (e.a + 1, e.b, e.c) | .y => (e.a, e.b + 1, e.c) | .z => (e.a, e.b, e.c + 1)

/-- the atoms that can be reached from 0 along bonds of the set -/
inductive Reach (w : BondSet) : Atom → Prop
  | zero : Reach w (0, 0, 0)
  | fwd (e : Bond) : w e = true → Reach w (src e) → Reach w (tgt e)
  | bwd (e : Bond) : w e = true → Reach w (tgt e) → Reach w (src e)

/-! #### The number of odd atoms of a finite set is even -/
theorem cnt_bool {α : Type} (l : List α) (Q : α → Bool) : cnt l (fun p => Q p = true) = l.countP Q := by
  unfold cnt; congr 1; funext a; simp
theorem cnt_flip2 {l : List Atom} (nd : l.Nodup) (P : Atom → Bool) {s t : Atom} (hs : s ∈ l) (ht : t ∈ l) :
    2 ∣ cnt l (fun p => P p = true) ↔ 2 ∣ cnt l (fun p => (P p ^^ (decide (p = s) ^^ decide (p = t))) = true) := by
  have key : ∀ (l : List Atom), l.Nodup → ∀ (Q : Atom → Bool) (s : Atom),
      ((s ∈ l → (l.countP Q + 1) % 2 = l.countP (fun p => Q p ^^ decide (p = s)) % 2)
      ∧ (s ∉ l → l.countP Q = l.countP (fun p => Q p ^^ decide (p = s)))) := by
    intro l; induction l with
    | nil => intro _ Q s; simp
    | cons a l ih =>
      intro nd Q s; rw [List.nodup_cons] at nd
      have i := ih nd.2 Q s
      simp only [List.countP_cons, List.mem_cons]
      by_cases h : a = s
      · subst h
        have j := i.2 nd.1
        constructor
        · intro _; rw [← j]; cases hq : Q a <;> simp <;> omega
        · intro h; simp at h
      · have h' : s ≠ a := Ne.symm h
        constructor
        · intro m; have j := i.1 (by simpa [h'] using m); simp only [h, decide_false, Bool.xor_false]; omega
        · intro m; have j := i.2 (fun q => m (Or.inr q)); simp only [h, decide_false, Bool.xor_false]; omega
  have k1 := (key l nd P s).1 hs
  have k2 := (key l nd (fun p => P p ^^ decide (p = s)) t).1 ht
  simp only [Bool.xor_assoc] at k2
  rw [cnt_bool, cnt_bool]
  omega

theorem odd_add (w : BondSet) (e : Bond) (he : w e = false) (p : Atom) :
    odd (fun f => if f = e then true else w f) p = (odd w p ^^ (decide (p = src e) ^^ decide (p = tgt e))) := by
  obtain ⟨a, b, c⟩ := p; obtain ⟨d, x, y, z⟩ := e
  have fl : (fun f => if f = (⟨d, x, y, z⟩ : Bond) then true else w f) = fun f => (w f ^^ decide (f = ⟨d, x, y, z⟩)) := by
    funext f; by_cases h : f = ⟨d, x, y, z⟩ <;> simp [h, he]
  have e1 : (a - 1 = x) ↔ a = x + 1 := by omega
  have e2 : (b - 1 = y) ↔ b = y + 1 := by omega
  have e3 : (c - 1 = z) ↔ c = z + 1 := by omega
  rw [fl]
  cases d <;> simp only [odd, Bond.mk.injEq, Prod.mk.injEq, src, tgt, e1, e2, e3, true_and, reduceCtorEq, false_and, decide_false, Bool.xor_false] <;> ac_rfl

theorem handshake {R : Nat} {w : BondSet} (hw : w ∈ sets R) : 2 ∣ cnt (atoms R) (fun p => odd w p = true) := by
  have key : ∀ L : List Bond, L.Nodup → (∀ e ∈ L, InBox R e) → ∀ w ∈ subsets L, 2 ∣ cnt (atoms R) (fun p => odd w p = true) := by
    intro L; induction L with
    | nil =>
      intro _ _ w hw; simp only [subsets, List.mem_singleton] at hw; subst hw
      rw [cnt_zero (by simp [odd])]; exact Nat.dvd_zero 2
    | cons e L ih =>
      intro nd hb w hw; rw [List.nodup_cons] at nd
      have ih' := ih nd.2 fun f hf => hb f (by simp [hf])
      simp only [subsets, List.mem_append, List.mem_map] at hw
      rcases hw with hw | ⟨u, hu, rfl⟩
      · exact ih' w hw
      · have ue : u e = false := by
          cases h : u e with
          | false => rfl
          | true => exact absurd (mem_subsets.1 hu e h) nd.1
        have := ih' u hu
        simp only [odd_add u e ue]
        have bx := hb e (by simp)
        refine (cnt_flip2 (nodup_atoms R) (odd u) (s := src e) (t := tgt e) ?_ ?_).1 this
        · obtain ⟨d, a, b, c⟩ := e; simp only [mem_atoms, mem_ints, src]; simp only [InBox] at bx; omega
        · obtain ⟨d, a, b, c⟩ := e; cases d <;> simp only [mem_atoms, mem_ints, tgt] <;> simp only [InBox] at bx <;> omega
  exact key _ (nodup_bonds R) (fun e he => mem_bonds.1 he) w hw

/-- a finite set cannot have the single end 0 -/
theorem no_single {R : Nat} {w : BondSet} (hw : w ∈ sets R) (h : ∀ p, odd w p = decide (p = (0, 0, 0))) : False := by
  have a := handshake hw
  have z : (0, 0, 0) ∈ atoms R := by simp only [mem_atoms, mem_ints]; omega
  have : ∀ l : List Atom, l.Nodup → (0, 0, 0) ∈ l → cnt l (fun p => odd w p = true) = 1 := by
    intro l; induction l with
    | nil => simp
    | cons b l ih =>
      intro nd m; rw [List.nodup_cons] at nd
      by_cases hb : b = (0, 0, 0)
      · have q : cnt l (fun p => odd w p = true) = 0 := cnt_zero fun c hc o => by
          rw [h c] at o; simp only [decide_eq_true_eq] at o; exact nd.1 (by rw [hb, ← o]; exact hc)
        unfold cnt at *; rw [List.countP_cons, q]; simp only [h b]; simp [hb]
      · have q := ih nd.2 (by simpa [Ne.symm hb] using m)
        unfold cnt at *; rw [List.countP_cons, q]; simp only [h b]; simp [hb]
  rw [this _ (nodup_atoms R) z] at a; omega

/-! #### The piece that hangs together with 0 -/
section Swap
open Classical
/-- bonds of `w` that can be reached from 0 -/
noncomputable def near (w : BondSet) (e : Bond) : Bool := decide (Reach w (src e))
def either (v w : BondSet) : BondSet := fun e => v e || w e
/-- keep the piece of 0, exchange everything else between the two sets -/
noncomputable def swap1 (v w : BondSet) : BondSet := fun e => if near (either v w) e then v e else w e

theorem either_swap (v w : BondSet) : either (swap1 v w) (swap1 w v) = either v w := by
  have c : either w v = either v w := by funext e; simp [either, Bool.or_comm]
  funext e; show (swap1 v w e || swap1 w v e) = (v e || w e); simp only [swap1, c]
  by_cases h : near (either v w) e <;> simp [h, Bool.or_comm]
theorem either_comm (v w : BondSet) : either w v = either v w := by funext e; simp [either, Bool.or_comm]
theorem swap_swap (v w : BondSet) : swap1 (swap1 v w) (swap1 w v) = v := by
  funext e
  have := either_swap v w
  unfold swap1 at *; rw [this, either_comm v w]
  by_cases h : near (either v w) e <;> simp [h]

/-- around an atom of the piece nothing is exchanged, around the others everything -/
theorem odd_swap (v w : BondSet) (p : Atom) : odd (swap1 v w) p = if Reach (either v w) p then odd v p else odd w p := by
  let u := either v w
  -- a bond at p that is there belongs to the piece exactly if p does
  have s : ∀ e, src e = p → swap1 v w e = if Reach u p then v e else w e := by
    intro e h; simp only [swap1, near, h]; by_cases r : Reach (either v w) p <;> simp [r, u]
  have t : ∀ e, tgt e = p → swap1 v w e = if Reach u p then v e else w e := by
    intro e h; simp only [swap1, near]
    cases hu : u e with
    | false =>
      have : v e = false ∧ w e = false := by simpa [u, either] using hu
      simp [this.1, this.2]
    | true =>
      have : Reach (either v w) (src e) ↔ Reach u p := ⟨fun r => h ▸ Reach.fwd e hu r, fun r => Reach.bwd e hu (h ▸ r)⟩
      simp only [this]; by_cases r : Reach u p <;> simp [r]
  obtain ⟨a, b, c⟩ := p
  have q1 := s ⟨.x, a, b, c⟩ rfl; have q2 := t ⟨.x, a - 1, b, c⟩ (by simp [tgt])
  have q3 := s ⟨.y, a, b, c⟩ rfl; have q4 := t ⟨.y, a, b - 1, c⟩ (by simp [tgt])
  have q5 := s ⟨.z, a, b, c⟩ rfl; have q6 := t ⟨.z, a, b, c - 1⟩ (by simp [tgt])
  simp only [odd, q1, q2, q3, q4, q5, q6]
  by_cases r : Reach u (a, b, c)
  · simp only [r, if_true, show Reach (either v w) (a, b, c) from r]
  · simp only [r, if_false, show ¬ Reach (either v w) (a, b, c) from r]
end Swap

/-! #### The piece of 0 cannot leave a box that has at least as many layers as there are bonds -/
def Lev (f : Atom → Int) (i : Int) (e : Bond) : Prop := (f (src e) = i ∧ f (tgt e) = i + 1) ∨ (f (src e) = i + 1 ∧ f (tgt e) = i)

theorem cross {f : Atom → Int} (f0 : f (0, 0, 0) = 0) (hf : ∀ e, f (tgt e) - f (src e) ≤ 1 ∧ f (src e) - f (tgt e) ≤ 1)
    {w : BondSet} {p : Atom} (h : Reach w p) : ∀ i, 0 ≤ i → i < f p → ∃ e, w e = true ∧ Lev f i e := by
  induction h with
  | zero => intro i a b; omega
  | fwd e he _ ih =>
    intro i a b; have := hf e
    by_cases c : i < f (src e)
    · exact ih i a c
    · exact ⟨e, he, Or.inl ⟨by omega, by omega⟩⟩
  | bwd e he _ ih =>
    intro i a b; have := hf e
    by_cases c : i < f (tgt e)
    · exact ih i a c
    · exact ⟨e, he, Or.inr ⟨by omega, by omega⟩⟩

theorem cnt_pos {α : Type} {l : List α} {P : α → Prop} {a : α} (ha : a ∈ l) (h : P a) : 0 < cnt l P := by
  unfold cnt; rw [List.countP_pos_iff]; exact ⟨a, ha, by simpa using h⟩

theorem far {R : Nat} {f : Atom → Int} (f0 : f (0, 0, 0) = 0) (hf : ∀ e, f (tgt e) - f (src e) ≤ 1 ∧ f (src e) - f (tgt e) ≤ 1)
    {w : BondSet} (hw : w ∈ sets R) {p : Atom} (h : Reach w p) : f p ≤ size R w := by
  have key : ∀ n : Nat, (n : Int) ≤ f p → n ≤ cnt (bonds R) (fun e => w e = true ∧ (f (src e) < n ∨ f (tgt e) < n)) := by
    intro n; induction n with
    | zero => intro _; omega
    | succ n ih =>
      intro hn
      have i := ih (by omega)
      obtain ⟨e, he, le⟩ := cross f0 hf h n (by omega) (by omega)
      have s := cnt_split (bonds R) (fun e => w e = true ∧ (f (src e) < (n + 1 : Nat) ∨ f (tgt e) < (n + 1 : Nat))) (fun e => f (src e) < n ∨ f (tgt e) < n)
      have a : cnt (bonds R) (fun e => (w e = true ∧ (f (src e) < (n + 1 : Nat) ∨ f (tgt e) < (n + 1 : Nat))) ∧ (f (src e) < n ∨ f (tgt e) < n))
          = cnt (bonds R) (fun e => w e = true ∧ (f (src e) < n ∨ f (tgt e) < n)) := by
        apply cnt_congr; intro g _; constructor
        · exact fun x => ⟨x.1.1, x.2⟩
        · exact fun x => ⟨⟨x.1, by have := x.2; omega⟩, x.2⟩
      have b : 0 < cnt (bonds R) (fun e => (w e = true ∧ (f (src e) < (n + 1 : Nat) ∨ f (tgt e) < (n + 1 : Nat))) ∧ ¬ (f (src e) < n ∨ f (tgt e) < n)) := by
        refine cnt_pos (mem_bonds.2 (mem_sets.1 hw e he)) ⟨⟨he, ?_⟩, ?_⟩ <;> unfold Lev at le <;> omega
      omega
  by_cases c : f p ≤ 0
  · omega
  · have k := key (f p).toNat (by omega)
    have : cnt (bonds R) (fun e => w e = true ∧ (f (src e) < ((f p).toNat : Int) ∨ f (tgt e) < ((f p).toNat : Int))) ≤ size R w := by
      have q := cnt_split (bonds R) (fun e => w e = true) (fun e => f (src e) < ((f p).toNat : Int) ∨ f (tgt e) < ((f p).toNat : Int))
      rw [cnt_bool] at q; unfold size; omega
    omega

theorem reach_box {R R' : Nat} {w : BondSet} (hw : w ∈ sets R') (hs : size R' w ≤ R) {p : Atom} (h : Reach w p) : p ∈ atoms R := by
  have t : ∀ e : Bond, e.d = .x ∨ e.d = .y ∨ e.d = .z := fun e => by cases e.d <;> simp
  have T : ∀ e : Bond, tgt e = (e.a + 1, e.b, e.c) ∨ tgt e = (e.a, e.b + 1, e.c) ∨ tgt e = (e.a, e.b, e.c + 1) := fun ⟨d, a, b, c⟩ => by cases d <;> simp [tgt]
  have h1 := far (f := fun p => p.1) rfl (fun e => by rcases T e with q | q | q <;> simp only [q, src] <;> omega) hw h
  have h2 := far (f := fun p => -p.1) rfl (fun e => by rcases T e with q | q | q <;> simp only [q, src] <;> omega) hw h
  have h3 := far (f := fun p => p.2.1) rfl (fun e => by rcases T e with q | q | q <;> simp only [q, src] <;> omega) hw h
  have h4 := far (f := fun p => -p.2.1) rfl (fun e => by rcases T e with q | q | q <;> simp only [q, src] <;> omega) hw h
  have h5 := far (f := fun p => p.2.2) rfl (fun e => by rcases T e with q | q | q <;> simp only [q, src] <;> omega) hw h
  have h6 := far (f := fun p => -p.2.2) rfl (fun e => by rcases T e with q | q | q <;> simp only [q, src] <;> omega) hw h
  simp only [mem_atoms, mem_ints] at *; omega

/-! #### Pairs of sets, and the exchange -/
theorem size_either (R : Nat) (v w : BondSet) : size R (either v w) ≤ size R v + size R w := by
  unfold size; generalize bonds R = L; induction L with
  | nil => simp
  | cons e L ih =>
    have q : either v w e = (v e || w e) := rfl
    simp only [List.countP_cons, q]
    cases h1 : v e <;> cases h2 : w e <;> simp only [Bool.or_true, Bool.or_false, Bool.or_self, if_true, Bool.false_eq_true, if_false] <;> omega
theorem size_swap (R : Nat) (v w : BondSet) : size R (swap1 v w) + size R (swap1 w v) = size R v + size R w := by
  unfold size; generalize bonds R = L; induction L with
  | nil => simp
  | cons e L ih =>
    simp only [List.countP_cons]
    have : ((if swap1 v w e = true then 1 else 0) + (if swap1 w v e = true then 1 else 0) : Nat) = (if v e = true then 1 else 0) + (if w e = true then 1 else 0) := by
      unfold swap1; rw [either_comm v w]; by_cases h : near (either v w) e = true <;> simp [h]; omega
    omega

/-- all pairs of sets of the box -/
def pairs (S : List BondSet) (T : List BondSet) : List (BondSet × BondSet) := S.flatMap fun v => T.map fun w => (v, w)
theorem mem_pairs {S T : List BondSet} {x : BondSet × BondSet} : x ∈ pairs S T ↔ x.1 ∈ S ∧ x.2 ∈ T := by
  obtain ⟨v, w⟩ := x; simp only [pairs, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, e⟩; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e; exact ⟨ha, hb⟩
  · rintro ⟨a, b⟩; exact ⟨v, a, w, b, rfl⟩
theorem nodup_pairs {S : List BondSet} (h : S.Nodup) : (pairs S S).Nodup := by
  apply nodup_flatMap h
  · intro a _; refine List.Pairwise.map _ ?_ h; intro c c' h e; exact h (by simpa using e)
  · intro a _ b _ x h h'; simp only [List.mem_map] at h h'; obtain ⟨c, _, rfl⟩ := h; obtain ⟨c', _, e⟩ := h'; simp only [Prod.mk.injEq] at e; exact e.1.symm

theorem swap_moves (R : Nat) : Moves (pairs (sets R) (sets R)) (fun x => (swap1 x.1 x.2, swap1 x.2 x.1)) (fun x => (swap1 x.1 x.2, swap1 x.2 x.1)) := by
  have m : ∀ v w, v ∈ sets R → w ∈ sets R → swap1 v w ∈ sets R := by
    intro v w hv hw; rw [mem_sets] at *; intro e he; unfold swap1 at he
    by_cases h : near (either v w) e = true <;> simp only [h, if_true] at he
    · exact hv e he
    · exact hw e (by simpa using he)
  have k : ∀ x ∈ pairs (sets R) (sets R), (swap1 x.1 x.2, swap1 x.2 x.1) ∈ pairs (sets R) (sets R) := fun x hx => by
    rw [mem_pairs] at *; exact ⟨m _ _ hx.1 hx.2, m _ _ hx.2 hx.1⟩
  have i : ∀ x : BondSet × BondSet, (swap1 (swap1 x.1 x.2) (swap1 x.2 x.1), swap1 (swap1 x.2 x.1) (swap1 x.1 x.2)) = x := fun x => by
    rw [swap_swap, swap_swap]
  exact ⟨k, k, i, i⟩

open Classical in
/-- the exchange: (closed in the large box, ends 0 and r in the small box) ↔ (closed in the small box, ends 0 and r in the large box) -/
theorem exchange {R R' n : Nat} (hR : R ≤ R') (hn : n ≤ R) :
    cnt (pairs (sets R') (sets R')) (fun x => size R' x.1 + size R' x.2 = n ∧ Ends x.1 (0, 0, 0) ∧ (x.2 ∈ sets R ∧ ∃ r, r ∈ atoms R ∧ Ends x.2 r))
    = cnt (pairs (sets R') (sets R')) (fun x => size R' x.1 + size R' x.2 = n ∧ (x.1 ∈ sets R ∧ Ends x.1 (0, 0, 0)) ∧ ∃ r, r ∈ atoms R' ∧ Ends x.2 r) := by
  have big : ∀ r, r ∈ atoms R → r ∈ atoms R' := fun r h => by simp only [mem_atoms, mem_ints] at *; omega
  -- the end point r hangs together with 0
  have join : ∀ v w r, v ∈ sets R' → w ∈ sets R' → Ends v (0, 0, 0) → Ends w r → Reach (either v w) r := by
    intro v w r hv hw ev ew
    apply Classical.byContradiction; intro nr
    -- otherwise the piece of 0 in w would have the single end 0
    have z : (fun _ => false : BondSet) ∈ sets R' := mem_sets.2 (by simp)
    let u : BondSet := fun e => if near (either v w) e then w e else false
    have hu : u ∈ sets R' := mem_sets.2 fun e he => by
      by_cases h : near (either v w) e = true
      · exact mem_sets.1 hw e (by simpa [u, h] using he)
      · simp [u, h] at he
    apply no_single hu; intro p
    have od : odd u p = if Reach (either v w) p then odd w p else false := by
      have s : ∀ e, src e = p → u e = if Reach (either v w) p then w e else false := by
        intro e h; simp only [u, near, h]; by_cases r : Reach (either v w) p <;> simp [r]
      have t : ∀ e, tgt e = p → u e = if Reach (either v w) p then w e else false := by
        intro e h; simp only [u, near]
        cases hu : either v w e with
        | false =>
          have : v e = false ∧ w e = false := by simpa [either] using hu
          simp [this.2]
        | true =>
          have : Reach (either v w) (src e) ↔ Reach (either v w) p := ⟨fun r => h ▸ Reach.fwd e hu r, fun r => Reach.bwd e hu (h ▸ r)⟩
          simp only [this]; by_cases r : Reach (either v w) p <;> simp [r]
      obtain ⟨a, b, c⟩ := p
      have q1 := s ⟨.x, a, b, c⟩ rfl; have q2 := t ⟨.x, a - 1, b, c⟩ (by simp [tgt])
      have q3 := s ⟨.y, a, b, c⟩ rfl; have q4 := t ⟨.y, a, b - 1, c⟩ (by simp [tgt])
      have q5 := s ⟨.z, a, b, c⟩ rfl; have q6 := t ⟨.z, a, b, c - 1⟩ (by simp [tgt])
      simp only [odd, q1, q2, q3, q4, q5, q6]
      by_cases r : Reach (either v w) (a, b, c) <;> simp [r]
    rw [od]
    by_cases rp : Reach (either v w) p
    · rw [if_pos rp, ew p]
      have : p ≠ r := fun q => nr (q ▸ rp)
      simp [this]
    · rw [if_neg rp]; symm; simp only [decide_eq_false_iff_not]; intro q; exact rp (q ▸ Reach.zero)
  -- the piece of 0 lies in the small box
  have inner : ∀ v w e, v ∈ sets R' → w ∈ sets R' → size R' v + size R' w = n → either v w e = true → near (either v w) e = true → InBox R e := by
    intro v w e hv hw hs he hr
    have hvw : either v w ∈ sets R' := mem_sets.2 fun f hf => by
      simp only [either, Bool.or_eq_true] at hf; rcases hf with hf | hf
      · exact mem_sets.1 hv f hf
      · exact mem_sets.1 hw f hf
    have sz : size R' (either v w) ≤ R := by have := size_either R' v w; omega
    have r1 : Reach (either v w) (src e) := by simpa [near] using hr
    have b1 := reach_box hvw sz r1
    have b2 := reach_box hvw sz (Reach.fwd e he r1)
    obtain ⟨d, a, b, c⟩ := e
    cases d <;> simp only [mem_atoms, mem_ints, src, tgt] at b1 b2 <;> simp only [InBox] <;> omega
  -- how the ends change under the exchange
  have endv : ∀ v w r, v ∈ sets R' → w ∈ sets R' → Ends v (0, 0, 0) → Ends w r → Ends (swap1 v w) (0, 0, 0) ∧ Ends (swap1 w v) r := by
    intro v w r hv hw ev ew
    have j := join v w r hv hw ev ew
    constructor
    · intro p; rw [odd_swap]
      by_cases rp : Reach (either v w) p
      · rw [if_pos rp]; exact ev p
      · rw [if_neg rp, ew p]
        have a : p ≠ (0, 0, 0) := fun q => rp (q ▸ Reach.zero)
        have b : p ≠ r := fun q => rp (q ▸ j)
        simp [a, b]
    · intro p; rw [odd_swap, either_comm v w]
      by_cases rp : Reach (either v w) p
      · rw [if_pos rp]; exact ew p
      · rw [if_neg rp, ev p]
        have a : p ≠ (0, 0, 0) := fun q => rp (q ▸ Reach.zero)
        have b : p ≠ r := fun q => rp (q ▸ j)
        simp [a, b]
  -- after the exchange the first set lies in the small box if the second did, and the other way round
  have small : ∀ v w, v ∈ sets R' → w ∈ sets R' → size R' v + size R' w = n → w ∈ sets R → swap1 v w ∈ sets R := by
    intro v w hv hw hs hR; rw [mem_sets]; intro e he; unfold swap1 at he
    by_cases h : near (either v w) e = true
    · simp only [h, if_true] at he; exact inner v w e hv hw hs (by simp [either, he]) h
    · exact mem_sets.1 hR e (by simpa [h] using he)
  rw [← cnt_map (swap_moves R') (nodup_pairs (nodup_sets R')) (fun x => size R' x.1 + size R' x.2 = n ∧ (x.1 ∈ sets R ∧ Ends x.1 (0, 0, 0)) ∧ ∃ r, r ∈ atoms R' ∧ Ends x.2 r)]
  apply cnt_congr; rintro ⟨v, w⟩ hx; rw [mem_pairs] at hx; obtain ⟨hv, hw⟩ := hx
  simp only at hv hw ⊢
  rw [size_swap]
  constructor
  · rintro ⟨hs, ev, hR', r, hr, ew⟩
    have e := endv v w r hv hw ev ew
    exact ⟨hs, ⟨small v w hv hw hs hR', e.1⟩, r, big r hr, e.2⟩
  · rintro ⟨hs, ⟨hS, ev'⟩, r, hr, ew'⟩
    have mv := (swap_moves R').mem (v, w) (mem_pairs.2 ⟨hv, hw⟩); rw [mem_pairs] at mv
    have e := endv _ _ r mv.1 mv.2 ev' ew'
    rw [swap_swap, swap_swap] at e
    have hs' : size R' (swap1 w v) + size R' (swap1 v w) = n := by rw [size_swap]; omega
    have wR := small _ _ mv.2 mv.1 hs' hS
    simp only at wR; rw [swap_swap] at wR
    have hvw : either v w ∈ sets R' := mem_sets.2 fun f hf => by
      simp only [either, Bool.or_eq_true] at hf; rcases hf with hf | hf
      · exact mem_sets.1 hv f hf
      · exact mem_sets.1 hw f hf
    have rR := reach_box (R := R) hvw (by have := size_either R' v w; omega) (join v w r hv hw e.1 e.2)
    exact ⟨hs, e.1, wR, r, rR, e.2⟩

/-! #### Products of power series, written with their coefficients -/
def conv (f g : Nat → Int) (n : Nat) : Int := ((List.range (n + 1)).map fun k => f k * g (n - k)).sum

theorem conv_succ (f g : Nat → Int) (n : Nat) : conv f g (n + 1) = f 0 * g (n + 1) + conv (fun k => f (k + 1)) g n := by
  unfold conv; rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  congr 1; congr 1; apply List.map_congr_left; intro k _; simp only [Function.comp]; rw [Nat.succ_eq_add_one, Nat.add_sub_add_right]
theorem conv_zero (f g : Nat → Int) : conv f g 0 = f 0 * g 0 := by simp [conv]
theorem conv_add (f f' g : Nat → Int) (c : Int) (n : Nat) : conv (fun k => c * f k + f' k) g n = c * conv f g n + conv f' g n := by
  unfold conv; generalize List.range (n + 1) = l; induction l with
  | nil => simp
  | cons k l ih => simp only [List.map_cons, List.sum_cons, ih]; grind
theorem conv_assoc (f g h : Nat → Int) (n : Nat) : conv (conv f g) h n = conv f (conv g h) n := by
  induction n generalizing f with
  | zero => simp only [conv_zero]; grind
  | succ n ih =>
    rw [conv_succ, conv_succ f]
    have e : (fun k => conv f g (k + 1)) = fun k => f 0 * g (k + 1) + conv (fun k => f (k + 1)) g k := by funext k; rw [conv_succ]
    rw [e, conv_add (fun k => g (k + 1)) (conv (fun k => f (k + 1)) g) h (f 0) n, ih, conv_zero, conv_succ g]; grind
theorem conv_comm (f g : Nat → Int) (n : Nat) : conv f g n = conv g f n := by
  have rev : ∀ (F : Nat → Int) m, ((List.range m).map fun k => F (m - (k + 1))).sum = ((List.range m).map F).sum := by
    intro F m; induction m with
    | zero => rfl
    | succ m ih =>
      conv => lhs; rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      rw [List.range_succ, List.map_append, List.sum_append, ← ih]
      have : ((fun k => F (m + 1 - (k + 1))) ∘ Nat.succ) = fun k => F (m - (k + 1)) := by funext k; simp only [Function.comp]; congr 1; omega
      rw [this]; simp; omega
  unfold conv; rw [← rev]
  congr 1; apply List.map_congr_left; intro k hk; rw [List.mem_range] at hk
  rw [show n - (n + 1 - (k + 1)) = k by omega, show n + 1 - (k + 1) = n - k by omega, Int.mul_comm]
theorem conv_congr {f g f' g' : Nat → Int} {n : Nat} (h : ∀ k, k ≤ n → f k = f' k) (h' : ∀ k, k ≤ n → g k = g' k) : conv f g n = conv f' g' n := by
  unfold conv; congr 1; apply List.map_congr_left; intro k hk; rw [List.mem_range] at hk; rw [h k (by omega), h' (n - k) (by omega)]
/-- a series that starts with 1 can be cancelled -/
theorem conv_cancel {w x y : Nat → Int} (w0 : w 0 = 1) {M : Nat} (h : ∀ n, n ≤ M → conv w x n = conv w y n) : ∀ n, n ≤ M → x n = y n := by
  intro n; induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn; have a := h n hn
    unfold conv at a; rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_map, List.map_map, w0] at a
    have : (List.range n).map ((fun k => w k * x (n - k)) ∘ Nat.succ) = (List.range n).map ((fun k => w k * y (n - k)) ∘ Nat.succ) := by
      apply List.map_congr_left; intro k hk; rw [List.mem_range] at hk; simp only [Function.comp]; rw [ih (n - k.succ) (by omega) (by omega)]
    rw [this] at a; simp only [Nat.sub_zero, Int.one_mul] at a; omega

/-! #### Counting pairs by the sizes of both sets -/
theorem pick (a : Nat) (d : Nat → Int) (m : Nat) : ((List.range m).map fun k => (if a = k then 1 else 0) * d k).sum = if a < m then d a else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    by_cases h : a = m
    · subst h; simp
    · by_cases h1 : a < m
      · have h2 : a < m + 1 := by omega
        simp [h, h1, h2]
      · have h2 : ¬ a < m + 1 := by omega
        simp [h, h1, h2]

theorem cnt_append {α : Type} (l m : List α) (P : α → Prop) : cnt (l ++ m) P = cnt l P + cnt m P := by unfold cnt; rw [List.countP_append]

open Classical in
theorem cnt_pairs (s : BondSet → Nat) (S T : List BondSet) (A B : BondSet → Prop) (n : Nat) :
    (cnt (pairs S T) (fun x => s x.1 + s x.2 = n ∧ A x.1 ∧ B x.2) : Int)
      = conv (fun k => cnt S fun v => s v = k ∧ A v) (fun k => cnt T fun w => s w = k ∧ B w) n := by
  induction S with
  | nil => unfold conv; simp only [pairs, List.flatMap_nil, cnt, List.countP_nil]; generalize List.range (n + 1) = l; induction l with
    | nil => rfl
    | cons k l ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; simp
  | cons v S ih =>
    have e : pairs (v :: S) T = (T.map fun w => (v, w)) ++ pairs S T := by simp [pairs]
    rw [e, cnt_append, Int.natCast_add, ih]
    have c1 : cnt (T.map fun w => (v, w)) (fun x => s x.1 + s x.2 = n ∧ A x.1 ∧ B x.2) = cnt T (fun w => s v + s w = n ∧ A v ∧ B w) := by
      unfold cnt; rw [List.countP_map]; rfl
    rw [c1]
    have c2 : (fun k => (cnt (v :: S) (fun u => s u = k ∧ A u) : Int)) = fun k => 1 * (if s v = k ∧ A v then 1 else 0) + (cnt S fun u => s u = k ∧ A u : Int) := by
      funext k; unfold cnt; rw [List.countP_cons]
      by_cases h : s v = k ∧ A v <;> simp [h] <;> omega
    rw [c2, conv_add (fun k => if s v = k ∧ A v then 1 else 0) _ _ 1 n, Int.one_mul]
    congr 1
    by_cases hA : A v
    · have := pick (s v) (fun k => (cnt T fun w => s w = n - k ∧ B w : Int)) (n + 1)
      unfold conv; simp only [hA, and_true, true_and]; rw [this]
      by_cases h : s v < n + 1
      · rw [if_pos h]; congr 1; apply cnt_congr; intro w _; constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by omega, b⟩
      · rw [if_neg h, cnt_zero]; rfl
        rintro w _ ⟨a, _⟩; omega
    · rw [cnt_zero (by rintro w _ ⟨_, a, _⟩; exact hA a)]
      unfold conv; simp only [hA, and_false, if_false, Int.zero_mul]
      generalize List.range (n + 1) = l; induction l with
      | nil => rfl
      | cons k l ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; simp

/-! #### The small box inside the large one -/
theorem perm_in {α : Type} {l m : List α} (hl : l.Nodup) (hm : m.Nodup) (h : ∀ a ∈ l, a ∈ m) (P : α → Prop) : cnt l P = cnt m (fun a => a ∈ l ∧ P a) := by
  classical
  have p : (m.filter fun a => decide (a ∈ l)).Perm l := by
    apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ hm) hl).2
    intro a; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun x => x.2, fun x => ⟨h a x, x⟩⟩
  unfold cnt; rw [← p.countP_eq, List.countP_filter]; apply List.countP_congr; intro a _; simp [and_comm]
theorem box_mono {R R' : Nat} (hR : R ≤ R') {e : Bond} (h : InBox R e) : InBox R' e := by
  obtain ⟨d, a, b, c⟩ := e; cases d <;> simp only [InBox] at * <;> omega
theorem sets_mono {R R' : Nat} (hR : R ≤ R') {w : BondSet} (h : w ∈ sets R) : w ∈ sets R' :=
  mem_sets.2 fun e he => box_mono hR (mem_sets.1 h e he)
theorem size_mono {R R' : Nat} (hR : R ≤ R') {w : BondSet} (h : w ∈ sets R) : size R w = size R' w := by
  have := perm_in (nodup_bonds R) (nodup_bonds R') (fun e he => mem_bonds.2 (box_mono hR (mem_bonds.1 he))) (fun e => w e = true)
  unfold size; rw [← cnt_bool, ← cnt_bool, this]
  apply cnt_congr; intro e _; exact ⟨fun x => x.2, fun x => ⟨mem_bonds.2 (mem_sets.1 h e x), x⟩⟩

noncomputable def closed (R : Nat) (k : Nat) : Int := N R k (0, 0, 0)
noncomputable def tot (R : Nat) (k : Nat) : Int := total R k

theorem total_cnt (R n : Nat) : total R n = cnt (sets R) (fun w => size R w = n ∧ ∃ r, r ∈ atoms R ∧ Ends w r) := by
  rw [total_eq]; unfold E; apply cnt_congr; intro w _; simp
theorem closed_in {R R' : Nat} (hR : R ≤ R') (k : Nat) : closed R k = cnt (sets R') (fun w => size R' w = k ∧ (w ∈ sets R ∧ Ends w (0, 0, 0))) := by
  unfold closed N; rw [perm_in (nodup_sets R) (nodup_sets R') (fun w hw => sets_mono hR hw)]
  congr 1; apply cnt_congr; intro w _
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨by rw [← size_mono hR a]; exact b, a, c⟩
  · rintro ⟨b, a, c⟩; exact ⟨a, by rw [size_mono hR a]; exact b, c⟩
theorem tot_in {R R' : Nat} (hR : R ≤ R') (k : Nat) : tot R k = cnt (sets R') (fun w => size R' w = k ∧ (w ∈ sets R ∧ ∃ r, r ∈ atoms R ∧ Ends w r)) := by
  unfold tot; rw [total_cnt, perm_in (nodup_sets R) (nodup_sets R') (fun w hw => sets_mono hR hw)]
  congr 1; apply cnt_congr; intro w _
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨by rw [← size_mono hR a]; exact b, a, c⟩
  · rintro ⟨b, a, c⟩; exact ⟨a, by rw [size_mono hR a]; exact b, c⟩

/-- closed(large) · total(small) = closed(small) · total(large), up to the order R -/
theorem cross_products {R R' n : Nat} (hR : R ≤ R') (hn : n ≤ R) : conv (closed R') (tot R) n = conv (closed R) (tot R') n := by
  have a := cnt_pairs (size R') (sets R') (sets R') (fun w => Ends w (0, 0, 0)) (fun w => w ∈ sets R ∧ ∃ r, r ∈ atoms R ∧ Ends w r) n
  have b := cnt_pairs (size R') (sets R') (sets R') (fun w => w ∈ sets R ∧ Ends w (0, 0, 0)) (fun w => ∃ r, r ∈ atoms R' ∧ Ends w r) n
  rw [exchange hR hn, b] at a
  have e1 : closed R' = fun k => (cnt (sets R') fun w => size R' w = k ∧ Ends w (0, 0, 0) : Int) := rfl
  have e2 : tot R = fun k => (cnt (sets R') (fun w => size R' w = k ∧ (w ∈ sets R ∧ ∃ r, r ∈ atoms R ∧ Ends w r)) : Int) := by funext k; exact tot_in hR k
  have e3 : closed R = fun k => (cnt (sets R') (fun w => size R' w = k ∧ (w ∈ sets R ∧ Ends w (0, 0, 0))) : Int) := by funext k; exact closed_in hR k
  have e4 : tot R' = fun k => (cnt (sets R') (fun w => size R' w = k ∧ ∃ r, r ∈ atoms R' ∧ Ends w r) : Int) := by funext k; unfold tot; rw [total_cnt]
  rw [e1, e2, e3, e4]; exact a.symm

theorem closed0 (R : Nat) : closed R 0 = 1 := by unfold closed; rw [closed_zero]; rfl
theorem isChi_iff {R : Nat} {X : Nat → Int} : IsChi R X ↔ ∀ n, conv (closed R) X n = tot R n := Iff.rfl

/-- **The coefficients do not depend on the box**, as long as their number is at most R. -/
theorem same {R R' : Nat} (hR : R ≤ R') {X X' : Nat → Int} (h : IsChi R X) (h' : IsChi R' X') {n : Nat} (hn : n ≤ R) : X n = X' n := by
  rw [isChi_iff] at h h'
  refine conv_cancel (w := conv (closed R') (closed R)) (M := R) ?_ ?_ n hn
  · rw [conv_zero, closed0, closed0]; rfl
  · intro n hn
    have l : conv (conv (closed R') (closed R)) X n = conv (closed R') (tot R) n := by
      rw [conv_assoc]; exact conv_congr (fun _ _ => rfl) (fun k _ => h k)
    have r : conv (conv (closed R') (closed R)) X' n = conv (closed R) (tot R') n := by
      rw [show conv (closed R') (closed R) = conv (closed R) (closed R') from funext fun k => conv_comm _ _ k, conv_assoc]
      exact conv_congr (fun _ _ => rfl) (fun k _ => h' k)
    rw [l, r]; exact cross_products hR hn

/-! #### The coefficients themselves -/
/-- the coefficients of (total) / (closed) in the box R, by long division -/
noncomputable def chiBox (R n : Nat) : Int :=
  tot R n - ((List.range n).attach.map fun k => closed R (n - k.1) * chiBox R k.1).sum
termination_by n
decreasing_by exact List.mem_range.1 k.2

theorem chiBox_spec (R : Nat) : IsChi R (chiBox R) := by
  rw [isChi_iff]; intro n
  rw [conv_comm]; unfold conv
  rw [List.range_succ, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.sub_self, closed0]
  have := chiBox.eq_1 R n
  have e : ((List.range n).attach.map fun k => closed R (n - k.1) * chiBox R k.1).sum = ((List.range n).map fun k => chiBox R k * closed R (n - k)).sum := by
    conv => rhs; rw [← List.attach_map_subtype_val (List.range n), List.map_map]
    congr 1; apply List.map_congr_left; intro k _; simp only [Function.comp]; rw [Int.mul_comm]
  rw [e] at this; omega

/-- **χ_n**, the coefficient of v^n (v = tanh K) in the susceptibility of the endless cubic magnet:
    the coefficient of any box that reaches at least n steps from the origin (theorem `chi_box`). -/
noncomputable def chi (n : Nat) : Int := chiBox n n
theorem chi_box {R n : Nat} (h : n ≤ R) {X : Nat → Int} (hX : IsChi R X) : X n = chi n := (same h (chiBox_spec n) hX (Nat.le_refl n)).symm

/-- **First law.** χ_n leaves the remainder 6 when divided by 8, for every n ≥ 1. -/
theorem first_law (n : Nat) (h : 1 ≤ n) : chi n % 8 = 6 := law8 (chiBox_spec n) h (Nat.le_refl n)
/-- **Second law.** χ_n is divisible by 3 unless n is. -/
theorem second_law (n : Nat) (h : ¬ 3 ∣ n) : (3 : Int) ∣ chi n := law3 (chiBox_spec n) h
/-- **Both laws together.** -/
theorem magnet_law (n : Nat) (h : ¬ 3 ∣ n) : chi n % 24 = 6 := law24 (chiBox_spec n) (Nat.le_refl n) h

end Magnet

#print axioms Magnet.first_law
#print axioms Magnet.second_law
#print axioms Magnet.magnet_law
#print axioms Magnet.chi_box
