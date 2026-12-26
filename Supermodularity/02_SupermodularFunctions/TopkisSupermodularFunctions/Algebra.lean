/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Hom.Lattice
import TopkisSupermodularFunctions.Definitions

/-!
# Operations that preserve supermodularity and increasing differences

Topkis, *Supermodularity and Complementarity*, Section 2.6.1 (p. 42) and Section 2.6.2
(pp. 49-50): the symmetry of increasing differences in the two variables, Lemma 2.6.1 (positive
multiples, sums, pointwise limits), its versions for submodular functions, for increasing
differences and for the strict notions, and Corollary 2.6.2 (expected values).

The basic calculus used by the later modules is also here: restatements of the submodular
definitions without the minus sign, restriction to a subset, composition with lattice
homomorphisms and order isomorphisms, the dual order, chains, and finite sums. All results are for
functions on a subset `S` of a lattice, and none of them needs `S` to be a sublattice.
-/

namespace Topkis.SupermodularFunctions

/-! ### Restatements -/

/-- Submodularity without the minus sign (Topkis, p. 43). -/
theorem submodularOn_iff {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α} :
    SubmodularOn f S ↔ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y :=
  ⟨fun h x hx y hy => by have := h hx hy; linarith,
    fun h x hx y hy => by have := h hx hy; linarith⟩

/-- Strict submodularity without the minus sign (Topkis, p. 43). -/
theorem strictSubmodularOn_iff {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α} :
    StrictSubmodularOn f S ↔ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ¬ x ≤ y → ¬ y ≤ x →
      f (x ⊔ y) + f (x ⊓ y) < f x + f y :=
  ⟨fun h x hx y hy h1 h2 => by have := h hx hy h1 h2; linarith,
    fun h x hx y hy h1 h2 => by have := h hx hy h1 h2; linarith⟩

/-- The negative of a submodular function is supermodular. -/
theorem supermodularOn_neg_iff {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α} :
    SupermodularOn (fun x => -f x) S ↔ SubmodularOn f S := Iff.rfl

/-- The negative of a supermodular function is submodular. -/
theorem submodularOn_neg_iff {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α} :
    SubmodularOn (fun x => -f x) S ↔ SupermodularOn f S := by
  simp [SubmodularOn]

/-- The negative of a strictly supermodular function is strictly submodular. -/
theorem strictSubmodularOn_neg_iff {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α} :
    StrictSubmodularOn (fun x => -f x) S ↔ StrictSupermodularOn f S := by
  simp [StrictSubmodularOn]

/-- A valuation satisfies the defining inequality with equality (Topkis, p. 43). -/
theorem valuationOn_iff {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α} :
    ValuationOn f S ↔ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → f (x ⊔ y) + f (x ⊓ y) = f x + f y :=
  ⟨fun h _ hx _ hy => le_antisymm (submodularOn_iff.1 h.2 hx hy) (h.1 hx hy),
    fun h => ⟨fun _ hx _ hy => (h hx hy).ge,
      submodularOn_iff.2 fun _ hx _ hy => (h hx hy).le⟩⟩

/-- Decreasing differences without the minus sign (Topkis, p. 42). -/
theorem decreasingDiffOn_iff {α τ : Type*} [Preorder α] [Preorder τ] {f : α → τ → ℝ}
    {S : Set (α × τ)} : DecreasingDiffOn f S ↔ ∀ ⦃x y : α⦄ ⦃s t : τ⦄, x ≤ y → s ≤ t →
      (x, s) ∈ S → (y, s) ∈ S → (x, t) ∈ S → (y, t) ∈ S → f y t - f y s ≤ f x t - f x s :=
  ⟨fun h _ _ _ _ h1 h2 a b c d => by have := h h1 h2 a b c d; linarith,
    fun h _ _ _ _ h1 h2 a b c d => by have := h h1 h2 a b c d; linarith⟩

/-- Strictly decreasing differences without the minus sign (Topkis, p. 42). -/
theorem strictDecreasingDiffOn_iff {α τ : Type*} [Preorder α] [Preorder τ] {f : α → τ → ℝ}
    {S : Set (α × τ)} : StrictDecreasingDiffOn f S ↔ ∀ ⦃x y : α⦄ ⦃s t : τ⦄, x < y → s < t →
      (x, s) ∈ S → (y, s) ∈ S → (x, t) ∈ S → (y, t) ∈ S → f y t - f y s < f x t - f x s :=
  ⟨fun h _ _ _ _ h1 h2 a b c d => by have := h h1 h2 a b c d; linarith,
    fun h _ _ _ _ h1 h2 a b c d => by have := h h1 h2 a b c d; linarith⟩

/-- The negative has decreasing differences exactly when the function has increasing ones. -/
theorem decreasingDiffOn_neg_iff {α τ : Type*} [Preorder α] [Preorder τ] {f : α → τ → ℝ}
    {S : Set (α × τ)} : DecreasingDiffOn (fun x t => -f x t) S ↔ IncreasingDiffOn f S := by
  simp [DecreasingDiffOn]

/-- `f` has **decreasing differences** on a subset `S` of a product `∀ i, X i`
(Topkis, p. 42). -/
def DecreasingDiffPiOn {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, Preorder (X i)]
    (f : (∀ i, X i) → ℝ) (S : Set (∀ i, X i)) : Prop :=
  IncreasingDiffPiOn (fun x => -f x) S

/-- `f` has **strictly decreasing differences** on a subset `S` of a product (Topkis, p. 42). -/
def StrictDecreasingDiffPiOn {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, Preorder (X i)]
    (f : (∀ i, X i) → ℝ) (S : Set (∀ i, X i)) : Prop :=
  StrictIncreasingDiffPiOn (fun x => -f x) S

/-- Decreasing differences on a product, pair of coordinates by pair of coordinates. -/
theorem decreasingDiffPiOn_iff {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, Preorder (X i)]
    {f : (∀ i, X i) → ℝ} {S : Set (∀ i, X i)} : DecreasingDiffPiOn f S ↔
      ∀ ⦃i j : ι⦄, i ≠ j → ∀ z : ∀ i, X i,
        DecreasingDiffOn (fun a b => f (Function.update (Function.update z i a) j b))
          {p | Function.update (Function.update z i p.1) j p.2 ∈ S} := Iff.rfl

/-- The negative has decreasing differences exactly when the function has increasing ones. -/
theorem decreasingDiffPiOn_neg_iff {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, Preorder (X i)] {f : (∀ i, X i) → ℝ} {S : Set (∀ i, X i)} :
    DecreasingDiffPiOn (fun x => -f x) S ↔ IncreasingDiffPiOn f S := by
  simp [DecreasingDiffPiOn]

/-! ### The two variables play the same role -/

/-- **Symmetry of increasing differences** (Topkis, p. 42): the definition does not distinguish
between the first and the second variable. -/
theorem claim_2_6_increasingDiff_symm {α τ : Type*} [Preorder α] [Preorder τ] {f : α → τ → ℝ}
    {S : Set (α × τ)} :
    IncreasingDiffOn f S ↔ IncreasingDiffOn (fun t x => f x t) (Prod.swap ⁻¹' S) :=
  ⟨fun h _ _ _ _ h1 h2 a b c d => by have := h h2 h1 a c b d; linarith,
    fun h _ _ _ _ h1 h2 a b c d => by have := h h2 h1 a c b d; linarith⟩

/-- Symmetry of strictly increasing differences (Topkis, p. 42). -/
theorem claim_2_6_strictIncreasingDiff_symm {α τ : Type*} [Preorder α] [Preorder τ]
    {f : α → τ → ℝ} {S : Set (α × τ)} :
    StrictIncreasingDiffOn f S ↔ StrictIncreasingDiffOn (fun t x => f x t) (Prod.swap ⁻¹' S) :=
  ⟨fun h _ _ _ _ h1 h2 a b c d => by have := h h2 h1 a c b d; linarith,
    fun h _ _ _ _ h1 h2 a b c d => by have := h h2 h1 a c b d; linarith⟩

/-- The definition as the book words it (Topkis, p. 42): for `s < t`, the difference
`f x t - f x s` is increasing in `x` on the intersection of the sections at `s` and `t`. -/
theorem claim_2_6_increasingDiff_sections {α τ : Type*} [Preorder α] [PartialOrder τ]
    {f : α → τ → ℝ} {S : Set (α × τ)} : IncreasingDiffOn f S ↔ ∀ ⦃s t : τ⦄, s < t →
      MonotoneOn (fun x => f x t - f x s) (Lattices.sectionAt S t ∩ Lattices.sectionAt S s) := by
  constructor
  · intro h s t hst x hx y hy hxy
    exact h hxy hst.le hx.2 hy.2 hx.1 hy.1
  · intro h x y s t hxy hst a b c d
    rcases hst.eq_or_lt with rfl | hlt
    · simp
    · exact h hlt ⟨c, a⟩ ⟨d, b⟩ hxy

/-- The strict definition as the book words it (Topkis, p. 42). -/
theorem claim_2_6_strictIncreasingDiff_sections {α τ : Type*} [Preorder α] [Preorder τ]
    {f : α → τ → ℝ} {S : Set (α × τ)} : StrictIncreasingDiffOn f S ↔ ∀ ⦃s t : τ⦄, s < t →
      StrictMonoOn (fun x => f x t - f x s)
        (Lattices.sectionAt S t ∩ Lattices.sectionAt S s) :=
  ⟨fun h _ _ hst _ hx _ hy hxy => h hxy hst hx.2 hy.2 hx.1 hy.1,
    fun h _ _ _ _ hxy hst a b c d => h hst ⟨c, a⟩ ⟨d, b⟩ hxy⟩

/-! ### Restriction, chains, homomorphisms and the dual order -/

/-- Supermodularity passes to subsets. -/
theorem SupermodularOn.mono {α : Type*} [Lattice α] {f : α → ℝ} {S T : Set α}
    (h : SupermodularOn f T) (hST : S ⊆ T) : SupermodularOn f S :=
  fun _ hx _ hy => h (hST hx) (hST hy)

/-- Strict supermodularity passes to subsets. -/
theorem StrictSupermodularOn.mono {α : Type*} [Lattice α] {f : α → ℝ} {S T : Set α}
    (h : StrictSupermodularOn f T) (hST : S ⊆ T) : StrictSupermodularOn f S :=
  fun _ hx _ hy => h (hST hx) (hST hy)

/-- Submodularity passes to subsets. -/
theorem SubmodularOn.mono {α : Type*} [Lattice α] {f : α → ℝ} {S T : Set α}
    (h : SubmodularOn f T) (hST : S ⊆ T) : SubmodularOn f S :=
  SupermodularOn.mono h hST

/-- Increasing differences pass to subsets. -/
theorem IncreasingDiffOn.mono {α τ : Type*} [Preorder α] [Preorder τ] {f : α → τ → ℝ}
    {S T : Set (α × τ)} (h : IncreasingDiffOn f T) (hST : S ⊆ T) : IncreasingDiffOn f S :=
  fun _ _ _ _ h1 h2 a b c d => h h1 h2 (hST a) (hST b) (hST c) (hST d)

/-- Strictly increasing differences pass to subsets. -/
theorem StrictIncreasingDiffOn.mono {α τ : Type*} [Preorder α] [Preorder τ] {f : α → τ → ℝ}
    {S T : Set (α × τ)} (h : StrictIncreasingDiffOn f T) (hST : S ⊆ T) :
    StrictIncreasingDiffOn f S :=
  fun _ _ _ _ h1 h2 a b c d => h h1 h2 (hST a) (hST b) (hST c) (hST d)

/-- Increasing differences on a product pass to subsets. -/
theorem IncreasingDiffPiOn.mono {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, Preorder (X i)] {f : (∀ i, X i) → ℝ} {S T : Set (∀ i, X i)}
    (h : IncreasingDiffPiOn f T) (hST : S ⊆ T) : IncreasingDiffPiOn f S :=
  fun _ _ hij z => (h hij z).mono fun _ hp => hST hp

/-- Supermodularity only depends on the values on a sublattice. -/
theorem SupermodularOn.congr {α : Type*} [Lattice α] {f g : α → ℝ} {S : Set α}
    (h : SupermodularOn f S) (hS : IsSublattice S) (hfg : ∀ x ∈ S, f x = g x) :
    SupermodularOn g S := fun x hx y hy => by
  rw [← hfg x hx, ← hfg y hy, ← hfg _ (hS.supClosed hx hy), ← hfg _ (hS.infClosed hx hy)]
  exact h hx hy

/-- Strict supermodularity only depends on the values on a sublattice. -/
theorem StrictSupermodularOn.congr {α : Type*} [Lattice α] {f g : α → ℝ} {S : Set α}
    (h : StrictSupermodularOn f S) (hS : IsSublattice S) (hfg : ∀ x ∈ S, f x = g x) :
    StrictSupermodularOn g S := fun x hx y hy => by
  rw [← hfg x hx, ← hfg y hy, ← hfg _ (hS.supClosed hx hy), ← hfg _ (hS.infClosed hx hy)]
  exact h hx hy

/-- The defining inequality holds with equality at comparable points. -/
theorem add_eq_of_comparable {α : Type*} [Lattice α] (f : α → ℝ) {x y : α}
    (h : x ≤ y ∨ y ≤ x) : f x + f y = f (x ⊔ y) + f (x ⊓ y) := by
  rcases h with h | h
  · rw [sup_eq_right.2 h, inf_eq_left.2 h, add_comm]
  · rw [sup_eq_left.2 h, inf_eq_right.2 h]

/-- To prove supermodularity it is enough to look at unordered pairs. -/
theorem supermodularOn_of_unordered {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α}
    (h : ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ¬ x ≤ y → ¬ y ≤ x → f x + f y ≤ f (x ⊔ y) + f (x ⊓ y)) :
    SupermodularOn f S := fun x hx y hy => by
  by_cases hc : x ≤ y ∨ y ≤ x
  · exact (add_eq_of_comparable f hc).le
  · exact h hx hy (fun h => hc (.inl h)) fun h => hc (.inr h)

/-- A strictly supermodular function is supermodular. -/
theorem StrictSupermodularOn.supermodularOn {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α}
    (h : StrictSupermodularOn f S) : SupermodularOn f S :=
  supermodularOn_of_unordered fun _ hx _ hy h1 h2 => (h hx hy h1 h2).le

/-- A strictly submodular function is submodular. -/
theorem StrictSubmodularOn.submodularOn {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α}
    (h : StrictSubmodularOn f S) : SubmodularOn f S :=
  StrictSupermodularOn.supermodularOn h

/-- Strictly increasing differences imply increasing differences. -/
theorem StrictIncreasingDiffOn.increasingDiffOn {α τ : Type*} [PartialOrder α] [PartialOrder τ]
    {f : α → τ → ℝ} {S : Set (α × τ)} (h : StrictIncreasingDiffOn f S) :
    IncreasingDiffOn f S := by
  intro x y s t hxy hst a b c d
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  rcases hst.eq_or_lt with rfl | hst
  · simp
  exact (h hxy hst a b c d).le

/-- Strictly increasing differences on a product imply increasing differences. -/
theorem StrictIncreasingDiffPiOn.increasingDiffPiOn {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, PartialOrder (X i)] {f : (∀ i, X i) → ℝ} {S : Set (∀ i, X i)}
    (h : StrictIncreasingDiffPiOn f S) : IncreasingDiffPiOn f S :=
  fun _ _ hij z => (h hij z).increasingDiffOn

/-- **Example 2.6.2(a)** (Topkis, p. 46), strict part used in Corollary 2.6.1: on a chain every
function is strictly supermodular, there being no unordered points. -/
theorem strictSupermodularOn_of_linearOrder {α : Type*} [LinearOrder α] (f : α → ℝ) (S : Set α) :
    StrictSupermodularOn f S := fun x _ y _ h1 h2 => ((le_total x y).elim h1 h2).elim

/-- **Example 2.6.2(a)** (Topkis, p. 46): every real-valued function on (a subset of) a chain is a
valuation. -/
theorem example_2_6_2_a {α : Type*} [LinearOrder α] (f : α → ℝ) (S : Set α) :
    ValuationOn f S :=
  ⟨(strictSupermodularOn_of_linearOrder f S).supermodularOn,
    (strictSupermodularOn_of_linearOrder (fun x => -f x) S).supermodularOn⟩

/-- **Example 2.6.2(a)** (Topkis, p. 46): every real-valued function on a subset of the real line
is a valuation. -/
theorem example_2_6_2_a_real (f : ℝ → ℝ) (S : Set ℝ) : ValuationOn f S := example_2_6_2_a f S

/-- Composition with a lattice homomorphism. -/
theorem SupermodularOn.comp_latticeHom {α β : Type*} [Lattice α] [Lattice β] {f : β → ℝ}
    {T : Set β} (h : SupermodularOn f T) (φ : LatticeHom α β) {S : Set α} (hS : Set.MapsTo φ S T) :
    SupermodularOn (fun x => f (φ x)) S := fun x hx y hy => by
  simpa only [map_sup, map_inf] using h (hS hx) (hS hy)

/-- Composition of a submodular function with a lattice homomorphism. -/
theorem SubmodularOn.comp_latticeHom {α β : Type*} [Lattice α] [Lattice β] {f : β → ℝ}
    {T : Set β} (h : SubmodularOn f T) (φ : LatticeHom α β) {S : Set α} (hS : Set.MapsTo φ S T) :
    SubmodularOn (fun x => f (φ x)) S :=
  SupermodularOn.comp_latticeHom h φ hS

/-- Composition of a strictly supermodular function with an injective lattice homomorphism. -/
theorem StrictSupermodularOn.comp_latticeHom {α β : Type*} [Lattice α] [Lattice β] {f : β → ℝ}
    {T : Set β} (h : StrictSupermodularOn f T) (φ : LatticeHom α β) (hφ : Function.Injective φ)
    {S : Set α} (hS : Set.MapsTo φ S T) : StrictSupermodularOn (fun x => f (φ x)) S := by
  have key : ∀ x y, φ x ≤ φ y → x ≤ y := fun x y hxy =>
    inf_eq_left.1 (hφ (by rw [map_inf, inf_eq_left.2 hxy]))
  intro x hx y hy h1 h2
  simpa only [map_sup, map_inf] using
    h (hS hx) (hS hy) (fun h => h1 (key _ _ h)) fun h => h2 (key _ _ h)

/-- Supermodularity on the image under a lattice homomorphism. -/
theorem supermodularOn_image_iff {α β : Type*} [Lattice α] [Lattice β] {f : β → ℝ}
    (φ : LatticeHom α β) {S : Set α} :
    SupermodularOn f (φ '' S) ↔ SupermodularOn (fun x => f (φ x)) S := by
  refine ⟨fun h => h.comp_latticeHom φ (Set.mapsTo_image φ S), ?_⟩
  rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  simpa only [map_sup, map_inf] using h hx hy

/-- Composition with an order isomorphism between lattices. -/
theorem supermodularOn_comp_orderIso {α β : Type*} [Lattice α] [Lattice β] {f : β → ℝ}
    (e : α ≃o β) {T : Set β} :
    SupermodularOn (fun x => f (e x)) (e ⁻¹' T) ↔ SupermodularOn f T := by
  constructor
  · intro h x hx y hy
    have := h (x := e.symm x) (by simpa using hx) (y := e.symm y) (by simpa using hy)
    simpa [map_sup, map_inf] using this
  · intro h x hx y hy
    simpa only [map_sup, map_inf] using h hx hy

/-- Composition of a strictly supermodular function with an order isomorphism. -/
theorem strictSupermodularOn_comp_orderIso {α β : Type*} [Lattice α] [Lattice β] {f : β → ℝ}
    (e : α ≃o β) {T : Set β} :
    StrictSupermodularOn (fun x => f (e x)) (e ⁻¹' T) ↔ StrictSupermodularOn f T := by
  constructor
  · intro h x hx y hy h1 h2
    have := h (x := e.symm x) (by simpa using hx) (y := e.symm y) (by simpa using hy)
      (by simpa using h1) (by simpa using h2)
    simpa [map_sup, map_inf] using this
  · intro h x hx y hy h1 h2
    simpa only [map_sup, map_inf] using h hx hy (by simpa using h1) (by simpa using h2)

/-- Supermodularity does not change when the order is reversed. -/
theorem supermodularOn_dual_iff {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α} :
    SupermodularOn (fun x : αᵒᵈ => f (OrderDual.ofDual x)) (OrderDual.ofDual ⁻¹' S) ↔
      SupermodularOn f S :=
  ⟨fun h x hx y hy => (h (x := OrderDual.toDual x) hx (y := OrderDual.toDual y) hy).trans_eq
      (add_comm _ _),
    fun h _ hx _ hy => (h hx hy).trans_eq (add_comm _ _)⟩

/-- Strict supermodularity does not change when the order is reversed. -/
theorem strictSupermodularOn_dual_iff {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α} :
    StrictSupermodularOn (fun x : αᵒᵈ => f (OrderDual.ofDual x)) (OrderDual.ofDual ⁻¹' S) ↔
      StrictSupermodularOn f S :=
  ⟨fun h x hx y hy h1 h2 =>
      (h (x := OrderDual.toDual x) hx (y := OrderDual.toDual y) hy h2 h1).trans_eq (add_comm _ _),
    fun h _ hx _ hy h1 h2 => (h hx hy h2 h1).trans_eq (add_comm _ _)⟩

/-- Increasing differences survive increasing changes of the two variables. -/
theorem IncreasingDiffOn.comp_monotone {α τ α' τ' : Type*} [Preorder α] [Preorder τ]
    [Preorder α'] [Preorder τ'] {f : α → τ → ℝ} {S : Set (α × τ)} (h : IncreasingDiffOn f S)
    {φ : α' → α} {ψ : τ' → τ} (hφ : Monotone φ) (hψ : Monotone ψ) :
    IncreasingDiffOn (fun x t => f (φ x) (ψ t)) {p | (φ p.1, ψ p.2) ∈ S} :=
  fun _ _ _ _ h1 h2 a b c d => h (hφ h1) (hψ h2) a b c d

/-! ### Lemma 2.6.1 -/

/-- **Lemma 2.6.1(a)** (Topkis, p. 49): a positive multiple of a supermodular function is
supermodular. -/
theorem lemma_2_6_1_a {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α} (h : SupermodularOn f S)
    {c : ℝ} (hc : 0 < c) : SupermodularOn (fun x => c * f x) S := fun x hx y hy => by
  have := mul_le_mul_of_nonneg_left (h hx hy) hc.le
  linarith

/-- **Lemma 2.6.1(b)** (Topkis, p. 49): the sum of two supermodular functions is supermodular. -/
theorem lemma_2_6_1_b {α : Type*} [Lattice α] {f g : α → ℝ} {S : Set α} (hf : SupermodularOn f S)
    (hg : SupermodularOn g S) : SupermodularOn (fun x => f x + g x) S := fun x hx y hy => by
  have := hf hx hy
  have := hg hx hy
  linarith

/-- Pointwise limit of supermodular functions along any nontrivial filter. The points `x ⊔ y` and
`x ⊓ y` have to be in the set where the functions converge. -/
theorem supermodularOn_of_tendsto {α κ : Type*} [Lattice α] {l : Filter κ} [l.NeBot]
    {F : κ → α → ℝ} {f : α → ℝ} {S : Set α} (hS : IsSublattice S)
    (hF : ∀ k, SupermodularOn (F k) S)
    (hlim : ∀ x ∈ S, Filter.Tendsto (fun k => F k x) l (nhds (f x))) : SupermodularOn f S :=
  fun x hx y hy => le_of_tendsto_of_tendsto' ((hlim x hx).add (hlim y hy))
    ((hlim _ (hS.supClosed hx hy)).add (hlim _ (hS.infClosed hx hy))) fun k => hF k hx hy

/-- **Lemma 2.6.1(c)** (Topkis, p. 49): the pointwise limit of a sequence of supermodular
functions is supermodular. -/
theorem lemma_2_6_1_c {α : Type*} [Lattice α] {F : ℕ → α → ℝ} {f : α → ℝ} {S : Set α}
    (hS : IsSublattice S) (hF : ∀ k, SupermodularOn (F k) S)
    (hlim : ∀ x ∈ S, Filter.Tendsto (fun k => F k x) Filter.atTop (nhds (f x))) :
    SupermodularOn f S := supermodularOn_of_tendsto hS hF hlim

/-- Lemma 2.6.1(a) for submodular functions. -/
theorem lemma_2_6_1_a_submodular {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α}
    (h : SubmodularOn f S) {c : ℝ} (hc : 0 < c) : SubmodularOn (fun x => c * f x) S := by
  simpa [SubmodularOn] using lemma_2_6_1_a h hc

/-- Lemma 2.6.1(b) for submodular functions. -/
theorem lemma_2_6_1_b_submodular {α : Type*} [Lattice α] {f g : α → ℝ} {S : Set α}
    (hf : SubmodularOn f S) (hg : SubmodularOn g S) : SubmodularOn (fun x => f x + g x) S := by
  have := lemma_2_6_1_b hf hg
  simpa [SubmodularOn, add_comm] using this

/-- Lemma 2.6.1(c) for submodular functions. -/
theorem lemma_2_6_1_c_submodular {α : Type*} [Lattice α] {F : ℕ → α → ℝ} {f : α → ℝ} {S : Set α}
    (hS : IsSublattice S) (hF : ∀ k, SubmodularOn (F k) S)
    (hlim : ∀ x ∈ S, Filter.Tendsto (fun k => F k x) Filter.atTop (nhds (f x))) :
    SubmodularOn f S := lemma_2_6_1_c hS hF fun x hx => (hlim x hx).neg

/-- Lemma 2.6.1(a) for strictly supermodular functions (Topkis, p. 49, text). -/
theorem lemma_2_6_1_a_strict {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α}
    (h : StrictSupermodularOn f S) {c : ℝ} (hc : 0 < c) :
    StrictSupermodularOn (fun x => c * f x) S := fun x hx y hy h1 h2 => by
  have := mul_lt_mul_of_pos_left (h hx hy h1 h2) hc
  linarith

/-- Lemma 2.6.1(b) for strictly supermodular functions (Topkis, p. 49, text). It is enough that
one of the two functions is strictly supermodular. -/
theorem lemma_2_6_1_b_strict {α : Type*} [Lattice α] {f g : α → ℝ} {S : Set α}
    (hf : StrictSupermodularOn f S) (hg : SupermodularOn g S) :
    StrictSupermodularOn (fun x => f x + g x) S := fun x hx y hy h1 h2 => by
  have := hf hx hy h1 h2
  have := hg hx hy
  linarith

/-- A supermodular function plus a strictly supermodular one is strictly supermodular. -/
theorem SupermodularOn.add_strict {α : Type*} [Lattice α] {f g : α → ℝ} {S : Set α}
    (hf : SupermodularOn f S) (hg : StrictSupermodularOn g S) :
    StrictSupermodularOn (fun x => f x + g x) S := by
  simpa only [add_comm] using lemma_2_6_1_b_strict hg hf

/-- Lemma 2.6.1(c) fails for strictly supermodular functions (Topkis, p. 49, text): the functions
`x₁ x₂ / (k + 1)` on the plane are strictly supermodular and tend to `0`, which is not. -/
theorem claim_2_6_strict_limit_false : ∃ (F : ℕ → ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ),
    (∀ k, StrictSupermodularOn (F k) Set.univ) ∧
      (∀ x, Filter.Tendsto (fun k => F k x) Filter.atTop (nhds (f x))) ∧
      ¬ StrictSupermodularOn f Set.univ := by
  refine ⟨fun k x => 1 / ((k : ℝ) + 1) * (x.1 * x.2), fun _ => 0, fun k => ?_, fun x => ?_, ?_⟩
  · refine lemma_2_6_1_a_strict ?_ (by positivity)
    rintro ⟨a, b⟩ - ⟨c, d⟩ - h1 h2
    simp only [Prod.mk_le_mk, not_and_or, not_le] at h1 h2
    rcases le_total a c with hac | hac <;> rcases le_total b d with hbd | hbd
    · rcases h1 with h | h <;> linarith
    · have hac' : a < c := by rcases h2 with h | h <;> linarith
      have hbd' : d < b := by rcases h1 with h | h <;> linarith
      simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hac, sup_eq_left.2 hbd,
        inf_eq_left.2 hac, inf_eq_right.2 hbd]
      nlinarith [mul_pos (sub_pos.2 hac') (sub_pos.2 hbd')]
    · have hac' : c < a := by rcases h1 with h | h <;> linarith
      have hbd' : b < d := by rcases h2 with h | h <;> linarith
      simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hac, sup_eq_right.2 hbd,
        inf_eq_right.2 hac, inf_eq_left.2 hbd]
      nlinarith [mul_pos (sub_pos.2 hac') (sub_pos.2 hbd')]
    · rcases h2 with h | h <;> linarith
  · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (x.1 * x.2)
  · intro h
    have := h (Set.mem_univ ((1 : ℝ), (0 : ℝ))) (Set.mem_univ ((0 : ℝ), (1 : ℝ)))
      (by simp) (by simp)
    simp at this

/-- A constant function is supermodular. -/
theorem supermodularOn_const {α : Type*} [Lattice α] (c : ℝ) (S : Set α) :
    SupermodularOn (fun _ => c) S := fun _ _ _ _ => le_rfl

/-- A nonnegative multiple of a supermodular function is supermodular. -/
theorem SupermodularOn.const_mul {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α}
    (h : SupermodularOn f S) {c : ℝ} (hc : 0 ≤ c) : SupermodularOn (fun x => c * f x) S := by
  rcases hc.eq_or_lt with rfl | hc
  · simpa using supermodularOn_const (0 : ℝ) S
  · exact lemma_2_6_1_a h hc

/-- A nonnegative multiple of a submodular function is submodular. -/
theorem SubmodularOn.const_mul {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α}
    (h : SubmodularOn f S) {c : ℝ} (hc : 0 ≤ c) : SubmodularOn (fun x => c * f x) S := by
  simpa [SubmodularOn] using SupermodularOn.const_mul h hc

/-- A finite sum of supermodular functions is supermodular. -/
theorem supermodularOn_sum {α κ : Type*} [Lattice α] {F : κ → α → ℝ} {S : Set α} (s : Finset κ)
    (h : ∀ k ∈ s, SupermodularOn (F k) S) : SupermodularOn (fun x => ∑ k ∈ s, F k x) S :=
  fun x hx y hy => by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k hk => h k hk hx hy

/-- A finite sum of submodular functions is submodular. -/
theorem submodularOn_sum {α κ : Type*} [Lattice α] {F : κ → α → ℝ} {S : Set α} (s : Finset κ)
    (h : ∀ k ∈ s, SubmodularOn (F k) S) : SubmodularOn (fun x => ∑ k ∈ s, F k x) S := by
  have := supermodularOn_sum s h
  simpa [SubmodularOn] using this

/-- The difference of a supermodular and a submodular function is supermodular. -/
theorem SupermodularOn.sub {α : Type*} [Lattice α] {f g : α → ℝ} {S : Set α}
    (hf : SupermodularOn f S) (hg : SubmodularOn g S) : SupermodularOn (fun x => f x - g x) S := by
  simpa only [sub_eq_add_neg] using lemma_2_6_1_b hf hg

/-- The difference of a submodular and a supermodular function is submodular. -/
theorem SubmodularOn.sub {α : Type*} [Lattice α] {f g : α → ℝ} {S : Set α}
    (hf : SubmodularOn f S) (hg : SupermodularOn g S) : SubmodularOn (fun x => f x - g x) S := by
  simpa only [sub_eq_add_neg] using
    lemma_2_6_1_b_submodular hf (submodularOn_neg_iff.2 hg)

/-- The sum of two valuations is a valuation. -/
theorem ValuationOn.add {α : Type*} [Lattice α] {f g : α → ℝ} {S : Set α}
    (hf : ValuationOn f S) (hg : ValuationOn g S) : ValuationOn (fun x => f x + g x) S :=
  ⟨lemma_2_6_1_b hf.1 hg.1, lemma_2_6_1_b_submodular hf.2 hg.2⟩

/-- The negative of a valuation is a valuation. -/
theorem ValuationOn.neg {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α}
    (hf : ValuationOn f S) : ValuationOn (fun x => -f x) S :=
  ⟨hf.2, submodularOn_neg_iff.2 hf.1⟩

/-- Every multiple of a valuation is a valuation. -/
theorem ValuationOn.const_mul {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α}
    (hf : ValuationOn f S) (c : ℝ) : ValuationOn (fun x => c * f x) S := by
  rw [valuationOn_iff] at hf ⊢
  intro x hx y hy
  rw [← mul_add, ← mul_add, hf hx hy]

/-- The supermodular functions on a sublattice form a **closed convex cone** in the space of all
real-valued functions with pointwise convergence (Topkis, p. 49, text). -/
theorem claim_2_6_closed_convex_cone {α : Type*} [Lattice α] (S : Set α) :
    IsClosed {f : α → ℝ | SupermodularOn f S} ∧ Convex ℝ {f : α → ℝ | SupermodularOn f S} ∧
      (∀ f ∈ {f : α → ℝ | SupermodularOn f S}, ∀ c : ℝ, 0 ≤ c →
        c • f ∈ {f : α → ℝ | SupermodularOn f S}) := by
  refine ⟨?_, ?_, fun f hf c hc => SupermodularOn.const_mul hf hc⟩
  · simp only [SupermodularOn, Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun y =>
      isClosed_iInter fun _ => isClosed_le ?_ ?_ <;> fun_prop
  · intro f hf g hg a b ha hb _
    exact lemma_2_6_1_b (SupermodularOn.const_mul hf ha) (SupermodularOn.const_mul hg hb)

/-! ### Lemma 2.6.1 for increasing differences -/

/-- Lemma 2.6.1(a) for increasing differences, with a nonnegative multiple
(Topkis, p. 49, text). -/
theorem lemma_2_6_1_a_increasingDiff {α τ : Type*} [Preorder α] [Preorder τ] {f : α → τ → ℝ}
    {S : Set (α × τ)} (h : IncreasingDiffOn f S) {c : ℝ} (hc : 0 ≤ c) :
    IncreasingDiffOn (fun x t => c * f x t) S := fun _ _ _ _ h1 h2 a b c' d => by
  have := mul_le_mul_of_nonneg_left (h h1 h2 a b c' d) hc
  linarith

/-- Lemma 2.6.1(b) for increasing differences (Topkis, p. 49, text). -/
theorem lemma_2_6_1_b_increasingDiff {α τ : Type*} [Preorder α] [Preorder τ] {f g : α → τ → ℝ}
    {S : Set (α × τ)} (hf : IncreasingDiffOn f S) (hg : IncreasingDiffOn g S) :
    IncreasingDiffOn (fun x t => f x t + g x t) S := fun _ _ _ _ h1 h2 a b c d => by
  have := hf h1 h2 a b c d
  have := hg h1 h2 a b c d
  linarith

/-- Lemma 2.6.1(c) for increasing differences (Topkis, p. 49, text). The set `S` is arbitrary. -/
theorem lemma_2_6_1_c_increasingDiff {α τ : Type*} [Preorder α] [Preorder τ]
    {F : ℕ → α → τ → ℝ} {f : α → τ → ℝ} {S : Set (α × τ)} (hF : ∀ k, IncreasingDiffOn (F k) S)
    (hlim : ∀ p ∈ S, Filter.Tendsto (fun k => F k p.1 p.2) Filter.atTop (nhds (f p.1 p.2))) :
    IncreasingDiffOn f S := fun _ _ _ _ h1 h2 a b c d =>
  le_of_tendsto_of_tendsto' ((hlim _ c).sub (hlim _ a)) ((hlim _ d).sub (hlim _ b))
    fun k => hF k h1 h2 a b c d

/-- Lemma 2.6.1(a) for strictly increasing differences (Topkis, p. 49, text). -/
theorem lemma_2_6_1_a_strictIncreasingDiff {α τ : Type*} [Preorder α] [Preorder τ]
    {f : α → τ → ℝ} {S : Set (α × τ)} (h : StrictIncreasingDiffOn f S) {c : ℝ} (hc : 0 < c) :
    StrictIncreasingDiffOn (fun x t => c * f x t) S := fun _ _ _ _ h1 h2 a b c' d => by
  have := mul_lt_mul_of_pos_left (h h1 h2 a b c' d) hc
  linarith

/-- Lemma 2.6.1(b) for strictly increasing differences; one of the two functions may have
increasing differences only (Topkis, p. 49, text). -/
theorem lemma_2_6_1_b_strictIncreasingDiff {α τ : Type*} [PartialOrder α] [PartialOrder τ]
    {f g : α → τ → ℝ} {S : Set (α × τ)} (hf : StrictIncreasingDiffOn f S)
    (hg : IncreasingDiffOn g S) : StrictIncreasingDiffOn (fun x t => f x t + g x t) S :=
  fun _ _ _ _ h1 h2 a b c d => by
    have := hf h1 h2 a b c d
    have := hg h1.le h2.le a b c d
    linarith

/-- Lemma 2.6.1 for increasing differences on a subset of a product of any number of ordered sets:
nonnegative multiples, sums and limits of sequences (Topkis, p. 49, text). -/
theorem lemma_2_6_1_increasingDiffPi {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, Preorder (X i)] {S : Set (∀ i, X i)} :
    (∀ (f : (∀ i, X i) → ℝ) (c : ℝ), 0 ≤ c → IncreasingDiffPiOn f S →
      IncreasingDiffPiOn (fun x => c * f x) S) ∧
    (∀ f g : (∀ i, X i) → ℝ, IncreasingDiffPiOn f S → IncreasingDiffPiOn g S →
      IncreasingDiffPiOn (fun x => f x + g x) S) ∧
    (∀ (F : ℕ → (∀ i, X i) → ℝ) (f : (∀ i, X i) → ℝ), (∀ k, IncreasingDiffPiOn (F k) S) →
      (∀ x ∈ S, Filter.Tendsto (fun k => F k x) Filter.atTop (nhds (f x))) →
      IncreasingDiffPiOn f S) :=
  ⟨fun _ _ hc hf _ _ hij z => lemma_2_6_1_a_increasingDiff (hf hij z) hc,
    fun _ _ hf hg _ _ hij z => lemma_2_6_1_b_increasingDiff (hf hij z) (hg hij z),
    fun _ _ hF hlim _ _ hij z => lemma_2_6_1_c_increasingDiff (fun k => hF k hij z)
      fun _ hp => hlim _ hp⟩

/-! ### Corollary 2.6.2 -/

/-- Integrals of supermodular functions for an arbitrary measure. -/
theorem supermodularOn_integral {α W : Type*} [Lattice α] [MeasurableSpace W]
    {μ : MeasureTheory.Measure W} {g : α → W → ℝ} {S : Set α} (hS : IsSublattice S)
    (hint : ∀ x ∈ S, MeasureTheory.Integrable (g x) μ)
    (hg : ∀ w, SupermodularOn (fun x => g x w) S) :
    SupermodularOn (fun x => ∫ w, g x w ∂μ) S := fun x hx y hy => by
  rw [← MeasureTheory.integral_add (hint x hx) (hint y hy),
    ← MeasureTheory.integral_add (hint _ (hS.supClosed hx hy)) (hint _ (hS.infClosed hx hy))]
  exact MeasureTheory.integral_mono ((hint x hx).add (hint y hy))
    ((hint _ (hS.supClosed hx hy)).add (hint _ (hS.infClosed hx hy))) fun w => hg w hx hy

/-- **Corollary 2.6.2** (Topkis, p. 50): the expected value of a supermodular function is
supermodular. The distribution is a probability measure on a measurable space `W`. -/
theorem corollary_2_6_2 {α W : Type*} [Lattice α] [MeasurableSpace W]
    (μ : MeasureTheory.Measure W) [MeasureTheory.IsProbabilityMeasure μ] {g : α → W → ℝ}
    {S : Set α} (hS : IsSublattice S) (hint : ∀ x ∈ S, MeasureTheory.Integrable (g x) μ)
    (hg : ∀ w, SupermodularOn (fun x => g x w) S) :
    SupermodularOn (fun x => ∫ w, g x w ∂μ) S := supermodularOn_integral hS hint hg

/-- Corollary 2.6.2 for submodular functions. -/
theorem corollary_2_6_2_submodular {α W : Type*} [Lattice α] [MeasurableSpace W]
    (μ : MeasureTheory.Measure W) {g : α → W → ℝ} {S : Set α} (hS : IsSublattice S)
    (hint : ∀ x ∈ S, MeasureTheory.Integrable (g x) μ)
    (hg : ∀ w, SubmodularOn (fun x => g x w) S) : SubmodularOn (fun x => ∫ w, g x w ∂μ) S := by
  have := supermodularOn_integral (g := fun x w => -g x w) hS (fun x hx => (hint x hx).neg) hg
  simpa [SubmodularOn, MeasureTheory.integral_neg] using this

/-- Expected values preserve increasing differences. -/
theorem increasingDiffOn_integral {α τ W : Type*} [Preorder α] [Preorder τ] [MeasurableSpace W]
    {μ : MeasureTheory.Measure W} {g : α → τ → W → ℝ} {S : Set (α × τ)}
    (hint : ∀ p ∈ S, MeasureTheory.Integrable (g p.1 p.2) μ)
    (hg : ∀ w, IncreasingDiffOn (fun x t => g x t w) S) :
    IncreasingDiffOn (fun x t => ∫ w, g x t w ∂μ) S := fun x y s t h1 h2 a b c d => by
  rw [← MeasureTheory.integral_sub (hint _ c) (hint _ a),
    ← MeasureTheory.integral_sub (hint _ d) (hint _ b)]
  exact MeasureTheory.integral_mono ((hint _ c).sub (hint _ a)) ((hint _ d).sub (hint _ b))
    fun w => hg w h1 h2 a b c d

/-- The analogue for concave functions (Topkis, p. 50, text): the expected value of a concave
function is concave. -/
theorem claim_2_6_concave_expected_value {E W : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace W] {μ : MeasureTheory.Measure W} {g : E → W → ℝ} {S : Set E}
    (hS : Convex ℝ S) (hint : ∀ x ∈ S, MeasureTheory.Integrable (g x) μ)
    (hg : ∀ w, ConcaveOn ℝ S fun x => g x w) : ConcaveOn ℝ S fun x => ∫ w, g x w ∂μ := by
  refine ⟨hS, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_add ((hint x hx).const_mul a) ((hint y hy).const_mul b)]
  exact MeasureTheory.integral_mono (((hint x hx).const_mul a).add ((hint y hy).const_mul b))
    (hint _ (hS hx hy ha hb hab)) fun w => (hg w).2 hx hy ha hb hab

/-- The concave functions on a convex set form a closed convex cone too (Topkis, p. 49, text). -/
theorem claim_2_6_concave_cone {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    (hS : Convex ℝ S) : IsClosed {f : E → ℝ | ConcaveOn ℝ S f} ∧
      Convex ℝ {f : E → ℝ | ConcaveOn ℝ S f} ∧
      ∀ f ∈ {f : E → ℝ | ConcaveOn ℝ S f}, ∀ c : ℝ, 0 ≤ c →
        c • f ∈ {f : E → ℝ | ConcaveOn ℝ S f} := by
  refine ⟨?_, fun f hf g hg a b ha hb _ => (hf.smul ha).add (hg.smul hb),
    fun f hf c hc => hf.smul hc⟩
  have : {f : E → ℝ | ConcaveOn ℝ S f} = ⋂ (x ∈ S) (y ∈ S) (a : ℝ) (b : ℝ) (_ : 0 ≤ a)
      (_ : 0 ≤ b) (_ : a + b = 1), {f : E → ℝ | a * f x + b * f y ≤ f (a • x + b • y)} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h x hx y hy a b ha hb hab => h.2 hx hy ha hb hab,
      fun h => ⟨hS, fun x hx y hy a b ha hb hab => h x hx y hy a b ha hb hab⟩⟩
  rw [this]
  refine isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun y =>
    isClosed_iInter fun _ => isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le ?_ ?_ <;> fun_prop

end Topkis.SupermodularFunctions
