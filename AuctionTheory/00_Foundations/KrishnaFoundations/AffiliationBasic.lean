/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.SupClosed

/-!
# Affiliated functions

Krishna, *Auction Theory*, Appendix D, pp. 285-286: the affiliation inequality (D.1), stated for a
real function on any lattice, so that one definition serves `ℝ × ℝ`, `ι → ℝ` and `ℝ × (Fin n → ℝ)`.

* `AffiliatedOn S f` is (D.1) for points of `S`; `Affiliated f` is (D.1) everywhere. A density on
  a product of intervals `S`, extended by zero, satisfies the second iff it satisfies the first.
* Rules: products of affiliated functions, products of functions of one variable (independence),
  nondecreasing coordinatewise transformations, indicators of sublattices.
* The pairwise criterion: a positive function on a product of intervals is affiliated iff (D.1)
  holds when only two coordinates vary.
-/

namespace Krishna.Foundations

variable {α β ι : Type*}

/-- **Equation (D.1)** (Krishna, p. 285), on the whole lattice: `f x * f y` is at most the
product of the values of `f` at the join and at the meet. For `ι → ℝ` the join and the meet are
the component-wise maximum and minimum. -/
def Affiliated [Lattice α] (f : α → ℝ) : Prop :=
  ∀ x y, f x * f y ≤ f (x ⊔ y) * f (x ⊓ y)

/-- **Equation (D.1)** (Krishna, p. 285), for points of a set `S`, such as the product of
intervals on which the density lives. -/
def AffiliatedOn [Lattice α] (S : Set α) (f : α → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, f x * f y ≤ f (x ⊔ y) * f (x ⊓ y)

/-- The inequality on the whole lattice restricts to any set. -/
theorem Affiliated.affiliatedOn [Lattice α] {f : α → ℝ} (h : Affiliated f) (S : Set α) :
    AffiliatedOn S f :=
  fun x _ y _ => h x y

/-- The inequality on the whole lattice is the inequality on the set of all points. -/
theorem affiliatedOn_univ [Lattice α] {f : α → ℝ} :
    AffiliatedOn Set.univ f ↔ Affiliated f :=
  ⟨fun h x y => h x trivial y trivial, fun h => h.affiliatedOn _⟩

/-- Affiliation on a set passes to subsets. -/
theorem AffiliatedOn.mono [Lattice α] {S T : Set α} {f : α → ℝ} (h : AffiliatedOn T f)
    (hST : S ⊆ T) : AffiliatedOn S f :=
  fun x hx y hy => h x (hST hx) y (hST hy)

/-- Krishna, p. 285: a nonnegative function that is affiliated on a sublattice, in particular on
a product of intervals, remains affiliated when it is extended by zero. -/
theorem AffiliatedOn.indicator [Lattice α] {S : Set α} {f : α → ℝ} (h : AffiliatedOn S f)
    (hS : IsSublattice S) (hf : ∀ x ∈ S, 0 ≤ f x) : Affiliated (S.indicator f) := by
  intro x y
  have h0 : ∀ z, 0 ≤ S.indicator f z := fun z => Set.indicator_nonneg hf z
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy,
        Set.indicator_of_mem (hS.supClosed hx hy), Set.indicator_of_mem (hS.infClosed hx hy)]
      exact h x hx y hy
    · rw [Set.indicator_of_notMem hy, mul_zero]
      exact mul_nonneg (h0 _) (h0 _)
  · rw [Set.indicator_of_notMem hx, zero_mul]
    exact mul_nonneg (h0 _) (h0 _)

/-- The extension by zero is affiliated iff the function is affiliated on the sublattice. -/
theorem affiliated_indicator_iff [Lattice α] {S : Set α} {f : α → ℝ} (hS : IsSublattice S)
    (hf : ∀ x ∈ S, 0 ≤ f x) : Affiliated (S.indicator f) ↔ AffiliatedOn S f := by
  refine ⟨fun h x hx y hy => ?_, fun h => h.indicator hS hf⟩
  have := h x y
  rwa [Set.indicator_of_mem hx, Set.indicator_of_mem hy,
    Set.indicator_of_mem (hS.supClosed hx hy), Set.indicator_of_mem (hS.infClosed hx hy)] at this

/-- A product of sets of real numbers (or of any chains) is a sublattice. -/
theorem isSublattice_pi_linearOrder {γ : ι → Type*} [∀ i, LinearOrder (γ i)]
    (s : Set ι) (I : ∀ i, Set (γ i)) : IsSublattice (s.pi I) :=
  ⟨supClosed_pi fun _ _ => LinearOrder.supClosed _,
    infClosed_pi fun _ _ => LinearOrder.infClosed _⟩

/-- A product of two sublattices is a sublattice. -/
theorem isSublattice_prod_set [Lattice α] [Lattice β] {S : Set α} {T : Set β}
    (hS : IsSublattice S) (hT : IsSublattice T) : IsSublattice (S ×ˢ T) :=
  ⟨fun _ hx _ hy => ⟨hS.supClosed hx.1 hy.1, hT.supClosed hx.2 hy.2⟩,
    fun _ hx _ hy => ⟨hS.infClosed hx.1 hy.1, hT.infClosed hx.2 hy.2⟩⟩

/-- An order interval of a lattice is a sublattice. -/
theorem isSublattice_Icc [Lattice α] (a b : α) : IsSublattice (Set.Icc a b) :=
  ⟨fun _ hx _ hy => ⟨le_sup_of_le_left hx.1, sup_le hx.2 hy.2⟩,
    fun _ hx _ hy => ⟨le_inf hx.1 hy.1, inf_le_of_left_le hx.2⟩⟩

/-- Every function of one real variable is affiliated, with equality in (D.1). -/
theorem affiliated_eq_of_linearOrder [LinearOrder α] (f : α → ℝ) (x y : α) :
    f (x ⊔ y) * f (x ⊓ y) = f x * f y := by
  rcases le_total x y with h | h
  · rw [sup_eq_right.2 h, inf_eq_left.2 h, mul_comm]
  · rw [sup_eq_left.2 h, inf_eq_right.2 h]

/-- Every function on a chain is affiliated. -/
theorem affiliated_of_linearOrder [LinearOrder α] (f : α → ℝ) : Affiliated f :=
  fun x y => (affiliated_eq_of_linearOrder f x y).ge

/-- A constant multiple of an affiliated function is affiliated. -/
theorem Affiliated.const_mul [Lattice α] {f : α → ℝ} (h : Affiliated f) (c : ℝ) :
    Affiliated fun x => c * f x := by
  intro x y
  have := mul_le_mul_of_nonneg_left (h x y) (mul_self_nonneg c)
  calc c * f x * (c * f y) = c * c * (f x * f y) := by ring
    _ ≤ c * c * (f (x ⊔ y) * f (x ⊓ y)) := this
    _ = _ := by ring

/-- The product of nonnegative affiliated functions is affiliated. -/
theorem Affiliated.mul [Lattice α] {f g : α → ℝ} (hf : Affiliated f) (hg : Affiliated g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) : Affiliated fun x => f x * g x := by
  intro x y
  calc f x * g x * (f y * g y) = f x * f y * (g x * g y) := by ring
    _ ≤ f (x ⊔ y) * f (x ⊓ y) * (g (x ⊔ y) * g (x ⊓ y)) :=
      mul_le_mul (hf x y) (hg x y) (mul_nonneg (hg0 _) (hg0 _)) (mul_nonneg (hf0 _) (hf0 _))
    _ = _ := by ring

/-- A finite product of nonnegative affiliated functions is affiliated. -/
theorem affiliated_finset_prod {κ : Type*} [Lattice α] (s : Finset κ) {f : κ → α → ℝ}
    (hf : ∀ k ∈ s, Affiliated (f k)) (hf0 : ∀ k ∈ s, ∀ x, 0 ≤ f k x) :
    Affiliated fun x => ∏ k ∈ s, f k x := by
  intro x y
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun k hk => mul_nonneg (hf0 k hk _) (hf0 k hk _)) ?_
  exact fun k hk => hf k hk x y

/-- Affiliation is preserved by composition with a map that preserves joins and meets. -/
theorem Affiliated.comp [Lattice α] [Lattice β] {f : β → ℝ} (h : Affiliated f) {φ : α → β}
    (hsup : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y) (hinf : ∀ x y, φ (x ⊓ y) = φ x ⊓ φ y) :
    Affiliated fun x => f (φ x) := by
  intro x y
  simp only [hsup, hinf]
  exact h _ _

/-- **Independence implies affiliation** (Krishna, p. 285, consequence of (D.1)): a product of
functions of single coordinates satisfies (D.1) with equality. -/
theorem affiliated_of_independent [Fintype ι] {γ : ι → Type*} [∀ i, LinearOrder (γ i)]
    (f : ∀ i, γ i → ℝ) : Affiliated fun x : ∀ i, γ i => ∏ i, f i (x i) := by
  intro x y
  refine le_of_eq ?_
  simp only [← Finset.prod_mul_distrib, Pi.sup_apply, Pi.inf_apply]
  exact Finset.prod_congr rfl fun i _ => (affiliated_eq_of_linearOrder (f i) _ _).symm

/-- Two independent variables: `f x * g y` is affiliated. -/
theorem affiliated_of_independent_two [LinearOrder α] [LinearOrder β] (f : α → ℝ) (g : β → ℝ) :
    Affiliated fun p : α × β => f p.1 * g p.2 := by
  intro x y
  have h1 := affiliated_eq_of_linearOrder f x.1 y.1
  have h2 := affiliated_eq_of_linearOrder g x.2 y.2
  refine le_of_eq ?_
  calc f x.1 * g x.2 * (f y.1 * g y.2) = f x.1 * f y.1 * (g x.2 * g y.2) := by ring
    _ = f (x.1 ⊔ y.1) * f (x.1 ⊓ y.1) * (g (x.2 ⊔ y.2) * g (x.2 ⊓ y.2)) := by rw [h1, h2]
    _ = _ := by simp only [Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf]; ring

/-- **Monotone transformations.** If each `φ i` is nondecreasing, then `f ∘ φ` (coordinatewise)
is affiliated whenever `f` is. -/
theorem Affiliated.comp_monotone {γ δ : ι → Type*} [∀ i, LinearOrder (γ i)]
    [∀ i, Lattice (δ i)] {f : (∀ i, δ i) → ℝ} (h : Affiliated f) {φ : ∀ i, γ i → δ i}
    (hφ : ∀ i, Monotone (φ i)) : Affiliated fun x : ∀ i, γ i => f fun i => φ i (x i) :=
  h.comp (fun x y => funext fun i => (hφ i).map_sup (x i) (y i))
    fun x y => funext fun i => (hφ i).map_inf (x i) (y i)

/-- The density of increasing functions `Z i = φ i (X i)` of affiliated variables, which is
`f (ψ z) * ∏ i, w i (z i)` with `ψ i` the inverse of `φ i` and `w i ≥ 0` its derivative, is
affiliated. -/
theorem Affiliated.change_of_variables [Fintype ι] {f : (ι → ℝ) → ℝ} (h : Affiliated f)
    (hf : ∀ x, 0 ≤ f x) {ψ : ι → ℝ → ℝ} (hψ : ∀ i, Monotone (ψ i)) {w : ι → ℝ → ℝ}
    (hw : ∀ i t, 0 ≤ w i t) :
    Affiliated fun z : ι → ℝ => f (fun i => ψ i (z i)) * ∏ i, w i (z i) :=
  (h.comp_monotone hψ).mul (affiliated_of_independent w) (fun _ => hf _)
    fun _ => Finset.prod_nonneg fun i _ => hw i _

/-- The indicator of a sublattice is affiliated. -/
theorem affiliated_indicator_one [Lattice α] {S : Set α} (hS : IsSublattice S) :
    Affiliated (S.indicator fun _ => (1 : ℝ)) :=
  AffiliatedOn.indicator (fun _ _ _ _ => le_rfl) hS fun _ _ => zero_le_one

/-! ### The pairwise criterion -/

/-- Supermodularity on a product of chains, from two coordinates to one coordinate against
many: if `g` has increasing differences in each pair of coordinates, then the gain from raising
coordinate `i` is nondecreasing in the other coordinates. -/
theorem supermodular_raise_one [Finite ι] [DecidableEq ι] {I : ι → Set ℝ} {g : (ι → ℝ) → ℝ}
    (hg : ∀ x ∈ Set.univ.pi I, ∀ i j, i ≠ j → ∀ s ∈ I i, ∀ t ∈ I j, x i ≤ s → x j ≤ t →
      g (Function.update x i s) + g (Function.update x j t) ≤
        g (Function.update (Function.update x i s) j t) + g x)
    {u b : ι → ℝ} (hu : u ∈ Set.univ.pi I) (hb : b ∈ Set.univ.pi I) (hub : u ≤ b) (i : ι)
    (hi : b i = u i) {s : ℝ} (hs : s ∈ I i) (his : u i ≤ s) :
    g (Function.update u i s) + g b ≤ g (Function.update b i s) + g u := by
  cases nonempty_fintype ι
  have key : ∀ T : Finset ι, g (Function.update u i s) + g (T.piecewise b u) ≤
      g (Function.update (T.piecewise b u) i s) + g u := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert j T hj ih =>
      have hTi : T.piecewise b u i = u i := by
        by_cases h : i ∈ T <;> simp [h, hi]
      by_cases hij : i = j
      · subst hij
        have : (insert i T).piecewise b u = T.piecewise b u := by
          rw [Finset.piecewise_insert, hi, ← hTi, Function.update_eq_self]
        rw [this]
        exact ih
      · have hmem : T.piecewise b u ∈ Set.univ.pi I := by
          intro k _
          by_cases h : k ∈ T
          · simpa [h] using hb k trivial
          · simpa [h] using hu k trivial
        have hTj : T.piecewise b u j = u j := by simp [hj]
        have := hg _ hmem i j hij s hs (b j) (hb j trivial) (hTi.trans_le his)
          (hTj.trans_le (hub j))
        rw [Finset.piecewise_insert, Function.update_comm (Ne.symm hij)]
        linarith
  simpa using key Finset.univ

/-- Supermodularity on a product of chains follows from increasing differences in each pair of
coordinates. -/
theorem supermodular_of_pairwise [Finite ι] [DecidableEq ι] {I : ι → Set ℝ} {g : (ι → ℝ) → ℝ}
    (hg : ∀ x ∈ Set.univ.pi I, ∀ i j, i ≠ j → ∀ s ∈ I i, ∀ t ∈ I j, x i ≤ s → x j ≤ t →
      g (Function.update x i s) + g (Function.update x j t) ≤
        g (Function.update (Function.update x i s) j t) + g x)
    {a b : ι → ℝ} (ha : a ∈ Set.univ.pi I) (hb : b ∈ Set.univ.pi I) :
    g a + g b ≤ g (a ⊔ b) + g (a ⊓ b) := by
  cases nonempty_fintype ι
  have hL := isSublattice_pi_linearOrder Set.univ I
  have hu := hL.infClosed ha hb
  have key : ∀ T : Finset ι, g (T.piecewise a (a ⊓ b)) + g b ≤
      g (T.piecewise a (a ⊓ b) ⊔ b) + g (a ⊓ b) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [add_comm]
    | insert j T hj ih =>
      set c := T.piecewise a (a ⊓ b) with hc
      have hcj : c j = a j ⊓ b j := by simp [hc, hj]
      have hcm : c ∈ Set.univ.pi I := by
        intro k _
        by_cases h : k ∈ T
        · simpa [hc, h] using ha k trivial
        · simpa [hc, h] using hu k trivial
      rw [Finset.piecewise_insert, ← hc]
      rcases le_total (a j) (b j) with h | h
      · have : Function.update c j (a j) = c := by
          rw [show a j = c j by rw [hcj, inf_eq_left.2 h], Function.update_eq_self]
        rw [this]
        exact ih
      · have hcb : (c ⊔ b) j = c j := by
          rw [Pi.sup_apply, hcj, inf_eq_right.2 h, sup_idem]
        have h1 := supermodular_raise_one hg hcm (hL.supClosed hcm hb) le_sup_left j hcb
          (ha j trivial) (hcj.trans_le inf_le_left)
        have h2 : Function.update c j (a j) ⊔ b = Function.update (c ⊔ b) j (a j) := by
          ext k
          by_cases hk : k = j
          · subst hk
            simp [h]
          · simp [hk]
        rw [h2]
        linarith
  simpa using key Finset.univ

/-- A positive function is affiliated on a sublattice iff its logarithm is supermodular there
(Krishna, footnote 1, p. 285). -/
theorem affiliatedOn_iff_log_supermodular [Lattice α] {S : Set α} {f : α → ℝ}
    (hS : IsSublattice S) (hf : ∀ x ∈ S, 0 < f x) :
    AffiliatedOn S f ↔ ∀ x ∈ S, ∀ y ∈ S,
      Real.log (f x) + Real.log (f y) ≤ Real.log (f (x ⊔ y)) + Real.log (f (x ⊓ y)) := by
  refine forall₂_congr fun x hx => forall₂_congr fun y hy => ?_
  have h1 := hf x hx
  have h2 := hf y hy
  have h3 := hf _ (hS.supClosed hx hy)
  have h4 := hf _ (hS.infClosed hx hy)
  rw [← Real.log_mul h1.ne' h2.ne', ← Real.log_mul h3.ne' h4.ne',
    Real.log_le_log_iff (mul_pos h1 h2) (mul_pos h3 h4)]

/-- **Pairwise criterion for affiliation.** A function that is positive on a product of sets of
reals, such as a product of intervals, is affiliated there iff (D.1) holds for every two points
that are obtained from a common point by raising one coordinate each. Positivity is needed. -/
theorem affiliatedOn_pi_iff_pairwise [Finite ι] [DecidableEq ι] {I : ι → Set ℝ}
    {f : (ι → ℝ) → ℝ} (hf : ∀ x ∈ Set.univ.pi I, 0 < f x) :
    AffiliatedOn (Set.univ.pi I) f ↔
      ∀ x ∈ Set.univ.pi I, ∀ i j, i ≠ j → ∀ s ∈ I i, ∀ t ∈ I j, x i ≤ s → x j ≤ t →
        f (Function.update x i s) * f (Function.update x j t) ≤
          f (Function.update (Function.update x i s) j t) * f x := by
  have hup : ∀ x ∈ Set.univ.pi I, ∀ i, ∀ s ∈ I i, Function.update x i s ∈ Set.univ.pi I := by
    intro x hx i s hs k _
    by_cases hk : k = i
    · subst hk
      simpa using hs
    · simpa [hk] using hx k trivial
  constructor
  · intro h x hx i j hij s hs t ht hxs hxt
    have := h _ (hup x hx i s hs) _ (hup x hx j t ht)
    have e1 : Function.update x i s ⊔ Function.update x j t =
        Function.update (Function.update x i s) j t := by
      ext k
      by_cases hk : k = j
      · subst hk
        simp [Ne.symm hij, hxt]
      · by_cases hk' : k = i
        · subst hk'
          simp [hij, hxs]
        · simp [hk, hk']
    have e2 : Function.update x i s ⊓ Function.update x j t = x := by
      ext k
      by_cases hk : k = j
      · subst hk
        simp [Ne.symm hij, hxt]
      · by_cases hk' : k = i
        · subst hk'
          simp [hij, hxs]
        · simp [hk, hk']
    rwa [e1, e2] at this
  · intro h
    rw [affiliatedOn_iff_log_supermodular (isSublattice_pi_linearOrder _ _) hf]
    intro x hx y hy
    refine supermodular_of_pairwise (g := fun x => Real.log (f x)) ?_ hx hy
    intro x hx i j hij s hs t ht hxs hxt
    have h1 := hf _ (hup x hx i s hs)
    have h2 := hf _ (hup x hx j t ht)
    have h3 := hf _ (hup _ (hup x hx i s hs) j t ht)
    have h4 := hf x hx
    rw [← Real.log_mul h1.ne' h2.ne', ← Real.log_mul h3.ne' h4.ne',
      Real.log_le_log_iff (mul_pos h1 h2) (mul_pos h3 h4)]
    exact h x hx i j hij s hs t ht hxs hxt

/-- **Two variables** (Krishna, p. 286, first display): (D.1) for a function of two real variables
is `f (x', y) * f (x, y') ≤ f (x, y) * f (x', y')` for `x ≤ x'` and `y ≤ y'`. No positivity is
needed. The first variable may itself be a vector on one side of the equivalence, see
`Affiliated.cross_le`. -/
theorem affiliated_prod_iff [LinearOrder α] [LinearOrder β] {f : α × β → ℝ} :
    Affiliated f ↔ ∀ x x' y y', x ≤ x' → y ≤ y' →
      f (x', y) * f (x, y') ≤ f (x, y) * f (x', y') := by
  constructor
  · intro h x x' y y' hx hy
    have := h (x', y) (x, y')
    rw [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hx, sup_eq_right.2 hy, inf_eq_right.2 hx,
      inf_eq_left.2 hy] at this
    linarith
  · rintro h ⟨x, y⟩ ⟨x', y'⟩
    rw [Prod.mk_sup_mk, Prod.mk_inf_mk]
    rcases le_total x x' with hx | hx <;> rcases le_total y y' with hy | hy
    · simp [hx, hy, mul_comm]
    · have := h x x' y' y hx hy
      simp only [sup_eq_right.2 hx, sup_eq_left.2 hy, inf_eq_left.2 hx, inf_eq_right.2 hy]
      linarith
    · have := h x' x y y' hx hy
      simp only [sup_eq_left.2 hx, sup_eq_right.2 hy, inf_eq_right.2 hx, inf_eq_left.2 hy]
      linarith
    · simp [hx, hy]

/-- The cross inequality for a (vector) conditioning variable `x ≤ x'` and any second variable
`y ≤ y'` (Krishna, pp. 286-287). -/
theorem Affiliated.cross_le [Lattice α] [Lattice β] {f : α × β → ℝ} (h : Affiliated f)
    {x x' : α} {y y' : β} (hx : x ≤ x') (hy : y ≤ y') :
    f (x', y) * f (x, y') ≤ f (x, y) * f (x', y') := by
  have := h (x', y) (x, y')
  rw [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hx, sup_eq_right.2 hy, inf_eq_right.2 hx,
    inf_eq_left.2 hy] at this
  linarith

/-- The two-point inequality with a monotone first argument: for `x ≤ x'`,
`f (x, y) * f (x', z) ≤ f (x, y ⊓ z) * f (x', y ⊔ z)`. -/
theorem Affiliated.slice_le [Lattice α] [Lattice β] {f : α × β → ℝ} (h : Affiliated f)
    {x x' : α} (hx : x ≤ x') (y z : β) :
    f (x, y) * f (x', z) ≤ f (x', y ⊔ z) * f (x, y ⊓ z) := by
  have := h (x, y) (x', z)
  rwa [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hx, inf_eq_left.2 hx] at this

end Krishna.Foundations
