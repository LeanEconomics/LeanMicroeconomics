import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Function.Basic
import TopkisLattices.Basics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Hom.Lattice
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import TopkisLattices.IncreasableCovers
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Convex.Continuous
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Data.Set.Finite.Lattice
import TopkisLattices.Orders
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Prod.Lex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TopkisLattices.IntervalTopology
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Order.Preorder.Chain
import TopkisLattices.InequalitySystems
import TopkisLattices.Sublattices
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Supermodularity, increasing differences and their ordinal versions

The definitions of Topkis, *Supermodularity and Complementarity*, Sections 2.6.1 (pp. 42-43) and
2.6.3 (p. 59), for functions on a subset of a lattice or of a product. Sets of maximizers are
`argmaxOn`.

* `SupermodularOn`, `StrictSupermodularOn`, `SubmodularOn`, `StrictSubmodularOn`, `ValuationOn`:
  real-valued functions on a set `S` in a lattice. The book takes `S` to be a sublattice; a
  theorem assumes this when it needs it.
* `IncreasingDiffOn` and its variants: functions on a subset of a product of two ordered sets.
* `IncreasingDiffPiOn` and its variants: functions on a subset of a product `∀ i, X i`, for each
  pair of distinct coordinates with the others fixed.
* `QuasisupermodularOn`, `SingleCrossingOn`, `StrictSingleCrossingOn`: values in an ordered set.
-/

namespace Topkis.SupermodularFunctions

/-- `f` is **supermodular** on `S` (Topkis, p. 43). -/
def SupermodularOn {α : Type*} [Lattice α] (f : α → ℝ) (S : Set α) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → f x + f y ≤ f (x ⊔ y) + f (x ⊓ y)

/-- `f` is **strictly supermodular** on `S`: the inequality is strict for unordered points
(Topkis, p. 43). -/
def StrictSupermodularOn {α : Type*} [Lattice α] (f : α → ℝ) (S : Set α) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ¬ x ≤ y → ¬ y ≤ x → f x + f y < f (x ⊔ y) + f (x ⊓ y)

/-- `f` is **submodular** on `S` when `-f` is supermodular (Topkis, p. 43). -/
def SubmodularOn {α : Type*} [Lattice α] (f : α → ℝ) (S : Set α) : Prop :=
  SupermodularOn (fun x => -f x) S

/-- `f` is **strictly submodular** on `S` when `-f` is strictly supermodular (Topkis, p. 43). -/
def StrictSubmodularOn {α : Type*} [Lattice α] (f : α → ℝ) (S : Set α) : Prop :=
  StrictSupermodularOn (fun x => -f x) S

/-- A **valuation** is both supermodular and submodular (Topkis, p. 43). -/
def ValuationOn {α : Type*} [Lattice α] (f : α → ℝ) (S : Set α) : Prop :=
  SupermodularOn f S ∧ SubmodularOn f S

/-- `f x t` has **increasing differences** in `(x, t)` on `S ⊆ α × τ` (Topkis, p. 42). -/
def IncreasingDiffOn {α τ : Type*} [Preorder α] [Preorder τ] (f : α → τ → ℝ) (S : Set (α × τ)) :
    Prop :=
  ∀ ⦃x y : α⦄ ⦃s t : τ⦄, x ≤ y → s ≤ t → (x, s) ∈ S → (y, s) ∈ S → (x, t) ∈ S → (y, t) ∈ S →
    f x t - f x s ≤ f y t - f y s

/-- `f x t` has **strictly increasing differences** in `(x, t)` on `S` (Topkis, p. 42). -/
def StrictIncreasingDiffOn {α τ : Type*} [Preorder α] [Preorder τ] (f : α → τ → ℝ)
    (S : Set (α × τ)) : Prop :=
  ∀ ⦃x y : α⦄ ⦃s t : τ⦄, x < y → s < t → (x, s) ∈ S → (y, s) ∈ S → (x, t) ∈ S → (y, t) ∈ S →
    f x t - f x s < f y t - f y s

/-- `f x t` has **decreasing differences** in `(x, t)` on `S` (Topkis, p. 42). -/
def DecreasingDiffOn {α τ : Type*} [Preorder α] [Preorder τ] (f : α → τ → ℝ) (S : Set (α × τ)) :
    Prop :=
  IncreasingDiffOn (fun x t => -f x t) S

/-- `f x t` has **strictly decreasing differences** in `(x, t)` on `S` (Topkis, p. 42). -/
def StrictDecreasingDiffOn {α τ : Type*} [Preorder α] [Preorder τ] (f : α → τ → ℝ)
    (S : Set (α × τ)) : Prop :=
  StrictIncreasingDiffOn (fun x t => -f x t) S

/-- `f` has **increasing differences** on a subset `S` of a product `∀ i, X i`: it has increasing
differences in each pair of distinct coordinates, the others being fixed (Topkis, p. 42). -/
def IncreasingDiffPiOn {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, Preorder (X i)]
    (f : (∀ i, X i) → ℝ) (S : Set (∀ i, X i)) : Prop :=
  ∀ ⦃i j : ι⦄, i ≠ j → ∀ z : ∀ i, X i,
    IncreasingDiffOn (fun a b => f (Function.update (Function.update z i a) j b))
      {p | Function.update (Function.update z i p.1) j p.2 ∈ S}

/-- `f` has **strictly increasing differences** on a subset `S` of a product (Topkis, p. 42). -/
def StrictIncreasingDiffPiOn {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, Preorder (X i)]
    (f : (∀ i, X i) → ℝ) (S : Set (∀ i, X i)) : Prop :=
  ∀ ⦃i j : ι⦄, i ≠ j → ∀ z : ∀ i, X i,
    StrictIncreasingDiffOn (fun a b => f (Function.update (Function.update z i a) j b))
      {p | Function.update (Function.update z i p.1) j p.2 ∈ S}

/-- `f` is **quasisupermodular** on `S`, with values in an ordered set (Topkis, p. 59). -/
def QuasisupermodularOn {α β : Type*} [Lattice α] [Preorder β] (f : α → β) (S : Set α) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → (f (x ⊓ y) ≤ f x → f y ≤ f (x ⊔ y)) ∧
    (f (x ⊓ y) < f x → f y < f (x ⊔ y))

/-- `f x t` has the **single crossing property** in `(x, t)` on `S` (Topkis, p. 59). -/
def SingleCrossingOn {α τ β : Type*} [Preorder α] [Preorder τ] [Preorder β] (f : α → τ → β)
    (S : Set (α × τ)) : Prop :=
  ∀ ⦃x y : α⦄ ⦃s t : τ⦄, x < y → s < t → (x, s) ∈ S → (y, s) ∈ S → (x, t) ∈ S → (y, t) ∈ S →
    (f x s ≤ f y s → f x t ≤ f y t) ∧ (f x s < f y s → f x t < f y t)

/-- `f x t` has the **strict single crossing property** in `(x, t)` on `S` (Topkis, p. 59). -/
def StrictSingleCrossingOn {α τ β : Type*} [Preorder α] [Preorder τ] [Preorder β] (f : α → τ → β)
    (S : Set (α × τ)) : Prop :=
  ∀ ⦃x y : α⦄ ⦃s t : τ⦄, x < y → s < t → (x, s) ∈ S → (y, s) ∈ S → (x, t) ∈ S → (y, t) ∈ S →
    f x s ≤ f y s → f x t < f y t

/-- The set of maximizers of `f` on `S`. -/
def argmaxOn {α β : Type*} [Preorder β] (f : α → β) (S : Set α) : Set α :=
  {x | x ∈ S ∧ ∀ y ∈ S, f y ≤ f x}

/-- Membership in the set of maximizers. -/
theorem mem_argmaxOn {α β : Type*} [Preorder β] {f : α → β} {S : Set α} {x : α} :
    x ∈ argmaxOn f S ↔ x ∈ S ∧ ∀ y ∈ S, f y ≤ f x := Iff.rfl

end Topkis.SupermodularFunctions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Supermodularity and increasing differences

Topkis, *Supermodularity and Complementarity*, Section 2.6.1, pp. 42-49: Theorem 2.6.1
(supermodularity implies increasing differences), Theorem 2.6.2 (increasing differences and
supermodularity in each component imply supermodularity on a finite product of lattices),
Corollary 2.6.1 (finite products of chains), Example 2.6.1 (infinitely many chains), Theorem 2.6.4
(valuations are the separable functions), and the surrounding claims.

* The domain of Theorem 2.6.2, Corollary 2.6.1 and Theorem 2.6.4 is a box
  `Set.univ.pi S`, a product of sublattices `S i` of the factors. The book's full product is
  `S i = Set.univ`; boxes also cover the nonnegative orthant.
* Theorem 2.6.1 holds on every subset `S` of the product; `S` need not be a sublattice.
* Each result has a version for functions `f x t` on `α × τ` (suffix `_prod`).
* Theorem 2.6.4 needs at least one factor: for the empty product a sum of no functions is `0`.
-/

namespace Topkis.SupermodularFunctions

/-! ### Theorem 2.6.1 -/

/-- Join of two points that agree off `i` and `j`. -/
theorem update_update_sup {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, Lattice (X i)]
    (z : ∀ i, X i) {i j : ι} (a a' : X i) (b b' : X j) :
    Function.update (Function.update z i a) j b ⊔ Function.update (Function.update z i a') j b' =
      Function.update (Function.update z i (a ⊔ a')) j (b ⊔ b') := by
  rw [Function.update_sup, Function.update_sup]
  funext k
  by_cases hk : k = j
  · subst hk; simp
  · simp [hk]

/-- Meet of two points that agree off `i` and `j`. -/
theorem update_update_inf {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, Lattice (X i)]
    (z : ∀ i, X i) {i j : ι} (a a' : X i) (b b' : X j) :
    Function.update (Function.update z i a) j b ⊓ Function.update (Function.update z i a') j b' =
      Function.update (Function.update z i (a ⊓ a')) j (b ⊓ b') := by
  rw [Function.update_inf, Function.update_inf]
  funext k
  by_cases hk : k = j
  · subst hk; simp
  · simp [hk]

/-- **Theorem 2.6.1** for functions `f x t` (Topkis, p. 44): supermodularity implies increasing
differences. -/
theorem theorem_2_6_1_prod {α τ : Type*} [Lattice α] [Lattice τ] {f : α → τ → ℝ}
    {S : Set (α × τ)} (h : SupermodularOn (fun p : α × τ => f p.1 p.2) S) :
    IncreasingDiffOn f S := by
  intro x y s t hxy hst _ hb hc _
  have := h hb hc
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hxy, sup_eq_right.2 hst,
    inf_eq_right.2 hxy, inf_eq_left.2 hst] at this
  linarith

/-- **Theorem 2.6.1** for functions `f x t`, strict version (Topkis, p. 44). -/
theorem theorem_2_6_1_prod_strict {α τ : Type*} [Lattice α] [Lattice τ] {f : α → τ → ℝ}
    {S : Set (α × τ)} (h : StrictSupermodularOn (fun p : α × τ => f p.1 p.2) S) :
    StrictIncreasingDiffOn f S := by
  intro x y s t hxy hst _ hb hc _
  have := h hb hc (fun h => hxy.not_ge h.1) fun h => hst.not_ge h.2
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hxy.le, sup_eq_right.2 hst.le,
    inf_eq_right.2 hxy.le, inf_eq_left.2 hst.le] at this
  linarith

/-- **Theorem 2.6.1** for functions `f x t` and submodularity (Topkis, p. 44). -/
theorem theorem_2_6_1_prod_submodular {α τ : Type*} [Lattice α] [Lattice τ] {f : α → τ → ℝ}
    {S : Set (α × τ)} (h : SubmodularOn (fun p : α × τ => f p.1 p.2) S) :
    DecreasingDiffOn f S := theorem_2_6_1_prod (f := fun x t => -f x t) h

/-- **Theorem 2.6.1** (Topkis, p. 44): a supermodular function on a sublattice of a product of
lattices, with any index set, has increasing differences. The set `S` may be any subset. -/
theorem theorem_2_6_1 {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, Lattice (X i)]
    {f : (∀ i, X i) → ℝ} {S : Set (∀ i, X i)} (h : SupermodularOn f S) :
    IncreasingDiffPiOn f S := by
  intro i j _ z x y s t hxy hst _ hb hc _
  have := h hb hc
  simp only [update_update_sup, update_update_inf, sup_eq_left.2 hxy, sup_eq_right.2 hst,
    inf_eq_right.2 hxy, inf_eq_left.2 hst] at this
  linarith

/-- **Theorem 2.6.1**, strict version (Topkis, p. 44): a strictly supermodular function has
strictly increasing differences. -/
theorem theorem_2_6_1_strict {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, Lattice (X i)]
    {f : (∀ i, X i) → ℝ} {S : Set (∀ i, X i)} (h : StrictSupermodularOn f S) :
    StrictIncreasingDiffPiOn f S := by
  intro i j hij z x y s t hxy hst _ hb hc _
  have := h hb hc (fun h => hxy.not_ge (by simpa [hij] using h i))
    fun h => hst.not_ge (by simpa using h j)
  simp only [update_update_sup, update_update_inf, sup_eq_left.2 hxy.le, sup_eq_right.2 hst.le,
    inf_eq_right.2 hxy.le, inf_eq_left.2 hst.le] at this
  linarith

/-- **Theorem 2.6.1** for submodular functions (Topkis, p. 44). -/
theorem theorem_2_6_1_submodular {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {f : (∀ i, X i) → ℝ} {S : Set (∀ i, X i)} (h : SubmodularOn f S) :
    DecreasingDiffPiOn f S := theorem_2_6_1 h

/-- **Theorem 2.6.1** for strictly submodular functions (Topkis, p. 44). -/
theorem theorem_2_6_1_strictSubmodular {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {f : (∀ i, X i) → ℝ} {S : Set (∀ i, X i)}
    (h : StrictSubmodularOn f S) : StrictDecreasingDiffPiOn f S := theorem_2_6_1_strict h

/-! ### Increasing differences on boxes -/

/-- Changing one coordinate stays in a box. -/
theorem update_mem_box {ι : Type*} [DecidableEq ι] {X : ι → Type*} {S : ∀ i, Set (X i)}
    {u : ∀ i, X i} (hu : u ∈ Set.univ.pi S) {i : ι} {a : X i} (ha : a ∈ S i) :
    Function.update u i a ∈ Set.univ.pi S := by
  intro k _
  by_cases hk : k = i
  · subst hk; simpa using ha
  · simpa [hk] using hu k trivial

/-- Mixing two points of a box stays in the box. -/
theorem piecewise_mem_box {ι : Type*} [DecidableEq ι] {X : ι → Type*} {S : ∀ i, Set (X i)}
    {u v : ∀ i, X i} (hu : u ∈ Set.univ.pi S) (hv : v ∈ Set.univ.pi S) (s : Finset ι) :
    s.piecewise u v ∈ Set.univ.pi S := by
  intro k _
  by_cases hk : k ∈ s
  · simpa [hk] using hu k trivial
  · simpa [hk] using hv k trivial

/-- A product of sublattices is a sublattice. -/
theorem isSublattice_box {ι : Type*} {X : ι → Type*} [∀ i, Lattice (X i)] {S : ∀ i, Set (X i)}
    (hS : ∀ i, IsSublattice (S i)) : IsSublattice (Set.univ.pi S) :=
  ⟨fun _ hx _ hy i _ => (hS i).supClosed (hx i trivial) (hy i trivial),
    fun _ hx _ hy i _ => (hS i).infClosed (hx i trivial) (hy i trivial)⟩

/-- Increasing differences on a box: the fixed coordinates may be taken in the box. -/
theorem increasingDiffPiOn_box_iff {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, Preorder (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)} :
    IncreasingDiffPiOn f (Set.univ.pi S) ↔ ∀ ⦃i j : ι⦄, i ≠ j → ∀ z ∈ Set.univ.pi S,
      ∀ a ∈ S i, ∀ a' ∈ S i, a ≤ a' → ∀ b ∈ S j, ∀ b' ∈ S j, b ≤ b' →
        f (Function.update (Function.update z i a) j b') -
            f (Function.update (Function.update z i a) j b) ≤
          f (Function.update (Function.update z i a') j b') -
            f (Function.update (Function.update z i a') j b) := by
  constructor
  · intro h i j hij z hz a ha a' ha' haa b hb b' hb' hbb
    exact h hij z haa hbb (update_mem_box (update_mem_box hz ha) hb)
      (update_mem_box (update_mem_box hz ha') hb) (update_mem_box (update_mem_box hz ha) hb')
      (update_mem_box (update_mem_box hz ha') hb')
  · intro h i j hij z a a' b b' haa hbb h1 h2 h3 _
    have key : ∀ c d, Function.update (Function.update
        (Function.update (Function.update z i a) j b) i c) j d =
          Function.update (Function.update z i c) j d := by
      intro c d
      rw [Function.update_comm hij.symm b c, Function.update_idem, Function.update_idem]
    have := h hij _ h1 a (by simpa [hij] using h1 i trivial) a'
      (by simpa [hij] using h2 i trivial) haa b (by simpa using h1 j trivial) b'
      (by simpa using h3 j trivial) hbb
    simpa only [key] using this

/-- Strictly increasing differences on a box: the fixed coordinates may be taken in the box. -/
theorem strictIncreasingDiffPiOn_box_iff {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, Preorder (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)} :
    StrictIncreasingDiffPiOn f (Set.univ.pi S) ↔ ∀ ⦃i j : ι⦄, i ≠ j → ∀ z ∈ Set.univ.pi S,
      ∀ a ∈ S i, ∀ a' ∈ S i, a < a' → ∀ b ∈ S j, ∀ b' ∈ S j, b < b' →
        f (Function.update (Function.update z i a) j b') -
            f (Function.update (Function.update z i a) j b) <
          f (Function.update (Function.update z i a') j b') -
            f (Function.update (Function.update z i a') j b) := by
  constructor
  · intro h i j hij z hz a ha a' ha' haa b hb b' hb' hbb
    exact h hij z haa hbb (update_mem_box (update_mem_box hz ha) hb)
      (update_mem_box (update_mem_box hz ha') hb) (update_mem_box (update_mem_box hz ha) hb')
      (update_mem_box (update_mem_box hz ha') hb')
  · intro h i j hij z a a' b b' haa hbb h1 h2 h3 _
    have key : ∀ c d, Function.update (Function.update
        (Function.update (Function.update z i a) j b) i c) j d =
          Function.update (Function.update z i c) j d := by
      intro c d
      rw [Function.update_comm hij.symm b c, Function.update_idem, Function.update_idem]
    have := h hij _ h1 a (by simpa [hij] using h1 i trivial) a'
      (by simpa [hij] using h2 i trivial) haa b (by simpa using h1 j trivial) b'
      (by simpa using h3 j trivial) hbb
    simpa only [key] using this

/-- With finitely many coordinates, increasing differences for single coordinates add up: the gain
from raising coordinate `i` is increasing in all the other coordinates together. -/
theorem IncreasingDiffPiOn.step_le {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Preorder (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)}
    (h : IncreasingDiffPiOn f (Set.univ.pi S)) {i : ι} {p q : X i} (hp : p ∈ S i) (hq : q ∈ S i)
    (hpq : p ≤ q) {u v : ∀ i, X i} (hu : u ∈ Set.univ.pi S) (hv : v ∈ Set.univ.pi S)
    (huv : ∀ k, k ≠ i → u k ≤ v k) :
    f (Function.update u i q) - f (Function.update u i p) ≤
      f (Function.update v i q) - f (Function.update v i p) := by
  cases nonempty_fintype ι
  have key : ∀ s : Finset ι, i ∉ s → f (Function.update u i q) - f (Function.update u i p) ≤
      f (Function.update (s.piecewise v u) i q) - f (Function.update (s.piecewise v u) i p) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      intro hi
      have hij : i ≠ j := fun e => hi (e ▸ Finset.mem_insert_self _ _)
      refine (ih fun h' => hi (Finset.mem_insert_of_mem h')).trans ?_
      have hw := piecewise_mem_box hv hu s
      have := increasingDiffPiOn_box_iff.1 h hij _ hw p hp q hq hpq (u j) (hu j trivial)
        (v j) (hv j trivial) (huv j hij.symm)
      have e1 : ∀ c, Function.update (Function.update (s.piecewise v u) i c) j (u j) =
          Function.update (s.piecewise v u) i c := by
        intro c
        rw [Function.update_comm hij, show Function.update (s.piecewise v u) j (u j) =
          s.piecewise v u from by
            conv_rhs => rw [← Function.update_eq_self j (s.piecewise v u)]
            rw [Finset.piecewise_eq_of_notMem _ _ _ hj]]
      have e2 : ∀ c, Function.update (Function.update (s.piecewise v u) i c) j (v j) =
          Function.update ((insert j s).piecewise v u) i c := by
        intro c
        rw [Function.update_comm hij, Finset.piecewise_insert]
      simp only [e1, e2] at this
      linarith
  have := key (Finset.univ.erase i) (Finset.notMem_erase _ _)
  have e : ∀ c, Function.update ((Finset.univ.erase i).piecewise v u) i c =
      Function.update v i c := by
    intro c
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  simpa only [e] using this

/-- The strict version of `IncreasingDiffPiOn.step_le`: one of the other coordinates increases
strictly. -/
theorem StrictIncreasingDiffPiOn.step_lt {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, PartialOrder (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)}
    (h : StrictIncreasingDiffPiOn f (Set.univ.pi S)) {i : ι} {p q : X i} (hp : p ∈ S i)
    (hq : q ∈ S i) (hpq : p < q) {u v : ∀ i, X i} (hu : u ∈ Set.univ.pi S)
    (hv : v ∈ Set.univ.pi S) (huv : ∀ k, k ≠ i → u k ≤ v k) {j : ι} (hji : j ≠ i)
    (hj : u j < v j) :
    f (Function.update u i q) - f (Function.update u i p) <
      f (Function.update v i q) - f (Function.update v i p) := by
  have h1 := h.increasingDiffPiOn.step_le (u := u) (v := Function.update v j (u j)) hp hq hpq.le hu
    (update_mem_box hv (hu j trivial)) (fun k hk => by
      by_cases hkj : k = j
      · subst hkj; simp
      · simpa [hkj] using huv k hk)
  have h2 := strictIncreasingDiffPiOn_box_iff.1 h hji.symm v hv p hp q hq hpq (u j) (hu j trivial)
    (v j) (hv j trivial) hj
  have e1 : ∀ c, Function.update (Function.update v i c) j (v j) = Function.update v i c := by
    intro c
    rw [Function.update_comm hji.symm, Function.update_eq_self]
  simp only [e1, Function.update_comm hji.symm] at h2
  linarith

/-! ### Theorem 2.6.2 and Corollary 2.6.1 -/

/-- The telescoping step of Theorem 2.6.2, for the coordinates in a finite set `s`. -/
theorem supermodular_telescope {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)}
    (hS : ∀ i, IsSublattice (S i)) (h : IncreasingDiffPiOn f (Set.univ.pi S))
    (hc : ∀ i, ∀ z ∈ Set.univ.pi S, SupermodularOn (fun a => f (Function.update z i a)) (S i))
    {x y : ∀ i, X i} (hx : x ∈ Set.univ.pi S) (hy : y ∈ Set.univ.pi S) (s : Finset ι) :
    f (s.piecewise x (x ⊓ y)) - f (x ⊓ y) ≤ f (s.piecewise (x ⊔ y) y) - f y := by
  cases nonempty_fintype ι
  have hsup := (isSublattice_box hS).supClosed hx hy
  have hinf := (isSublattice_box hS).infClosed hx hy
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hu := piecewise_mem_box hx hinf s
    have hv := piecewise_mem_box hsup hy s
    have h1 := h.step_le (u := s.piecewise x (x ⊓ y)) (v := s.piecewise (x ⊔ y) y)
      (hinf i trivial) (hx i trivial) inf_le_left hu hv (fun k _ => by
        by_cases hk : k ∈ s <;> simp [hk])
    have h2 := hc i _ hv (hx i trivial) (hy i trivial)
    have e1 : Function.update (s.piecewise x (x ⊓ y)) i ((x ⊓ y) i) = s.piecewise x (x ⊓ y) := by
      conv_rhs => rw [← Function.update_eq_self i (s.piecewise x (x ⊓ y))]
      rw [Finset.piecewise_eq_of_notMem _ _ _ hi]
    have e2 : Function.update (s.piecewise (x ⊔ y) y) i (y i) = s.piecewise (x ⊔ y) y := by
      conv_rhs => rw [← Function.update_eq_self i (s.piecewise (x ⊔ y) y)]
      rw [Finset.piecewise_eq_of_notMem _ _ _ hi]
    rw [Finset.piecewise_insert, Finset.piecewise_insert]
    simp only [e1] at h1
    simp only [e2] at h2
    simp only [Pi.inf_apply] at h1
    simp only [Pi.sup_apply]
    linarith

/-- **Theorem 2.6.2** (Topkis, p. 45) on a product of sublattices: on a finite product of lattices,
increasing differences and supermodularity in each component imply supermodularity. -/
theorem theorem_2_6_2_box {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)}
    (hS : ∀ i, IsSublattice (S i)) (h : IncreasingDiffPiOn f (Set.univ.pi S))
    (hc : ∀ i, ∀ z ∈ Set.univ.pi S, SupermodularOn (fun a => f (Function.update z i a)) (S i)) :
    SupermodularOn f (Set.univ.pi S) := by
  cases nonempty_fintype ι
  intro x hx y hy
  have := supermodular_telescope hS h hc hx hy Finset.univ
  simp only [Finset.piecewise_univ] at this
  linarith

/-- **Theorem 2.6.2** (Topkis, p. 45), strict version, on a product of sublattices. -/
theorem theorem_2_6_2_box_strict {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)}
    (hS : ∀ i, IsSublattice (S i)) (h : StrictIncreasingDiffPiOn f (Set.univ.pi S))
    (hc : ∀ i, ∀ z ∈ Set.univ.pi S,
      StrictSupermodularOn (fun a => f (Function.update z i a)) (S i)) :
    StrictSupermodularOn f (Set.univ.pi S) := by
  cases nonempty_fintype ι
  intro x hx y hy hxy hyx
  have hsup := (isSublattice_box hS).supClosed hx hy
  have hinf := (isSublattice_box hS).infClosed hx hy
  -- it is enough to find a coordinate whose step, taken last, is strict
  have main : ∀ i, f (Function.update x i (x i)) - f (Function.update x i (x i ⊓ y i)) <
      f (Function.update (x ⊔ y) i (x i ⊔ y i)) - f (Function.update (x ⊔ y) i (y i)) →
      f x + f y < f (x ⊔ y) + f (x ⊓ y) := by
    intro i hi
    have ht := supermodular_telescope hS h.increasingDiffPiOn
      (fun i z hz => (hc i z hz).supermodularOn) hx hy (Finset.univ.erase i)
    have e1 : (Finset.univ.erase i).piecewise x (x ⊓ y) =
        Function.update x i (x i ⊓ y i) := by
      funext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    have e2 : (Finset.univ.erase i).piecewise (x ⊔ y) y =
        Function.update (x ⊔ y) i (y i) := by
      funext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    have e3 : Function.update (x ⊔ y) i (x i ⊔ y i) = x ⊔ y :=
      Function.update_eq_self i (x ⊔ y)
    rw [e1, e2] at ht
    rw [e3, Function.update_eq_self] at hi
    linarith
  have weak : ∀ i, f (Function.update x i (x i)) - f (Function.update x i (x i ⊓ y i)) ≤
      f (Function.update (x ⊔ y) i (x i)) - f (Function.update (x ⊔ y) i (x i ⊓ y i)) := fun i =>
    h.increasingDiffPiOn.step_le (hinf i trivial) (hx i trivial) inf_le_left hx hsup
      fun k _ => le_sup_left
  by_cases hcomp : ∃ i, ¬ x i ≤ y i ∧ ¬ y i ≤ x i
  · obtain ⟨i, h1, h2⟩ := hcomp
    have := hc i _ hsup (hx i trivial) (hy i trivial) h1 h2
    exact main i (by have := weak i; simp only at *; linarith)
  · push Not at hcomp
    obtain ⟨i, hi⟩ : ∃ i, ¬ x i ≤ y i := by simpa [Pi.le_def] using hxy
    obtain ⟨j, hj⟩ : ∃ j, ¬ y j ≤ x j := by simpa [Pi.le_def] using hyx
    have hyi : y i ≤ x i := hcomp i hi
    have hji : j ≠ i := fun e => hj (e ▸ hyi)
    refine main i ?_
    have h1 : x i ⊓ y i = y i := inf_eq_right.2 hyi
    have h2 : x i ⊔ y i = x i := sup_eq_left.2 hyi
    rw [h1, h2]
    exact h.step_lt (hy i trivial) (hx i trivial) (lt_of_le_not_ge hyi hi) hx hsup
      (fun k _ => le_sup_left) hji (lt_of_le_not_ge le_sup_left fun hle =>
        hj (le_sup_right.trans hle))

/-- The full product as a box. -/
theorem box_univ {ι : Type*} {X : ι → Type*} :
    Set.univ.pi (fun i => (Set.univ : Set (X i))) = Set.univ := Set.pi_univ _

/-- **Theorem 2.6.2** (Topkis, p. 45): on a finite product of lattices, a function with increasing
differences that is supermodular in each component is supermodular. -/
theorem theorem_2_6_2 {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {f : (∀ i, X i) → ℝ} (h : IncreasingDiffPiOn f Set.univ)
    (hc : ∀ i, ∀ z, SupermodularOn (fun a => f (Function.update z i a)) Set.univ) :
    SupermodularOn f Set.univ := by
  rw [← box_univ] at h ⊢
  exact theorem_2_6_2_box (fun _ => isSublattice_univ) h fun i z _ => hc i z

/-- **Theorem 2.6.2** (Topkis, p. 45), strict version. -/
theorem theorem_2_6_2_strict {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {f : (∀ i, X i) → ℝ} (h : StrictIncreasingDiffPiOn f Set.univ)
    (hc : ∀ i, ∀ z, StrictSupermodularOn (fun a => f (Function.update z i a)) Set.univ) :
    StrictSupermodularOn f Set.univ := by
  rw [← box_univ] at h ⊢
  exact theorem_2_6_2_box_strict (fun _ => isSublattice_univ) h fun i z _ => hc i z

/-- **Theorem 2.6.2** for submodular functions, on a product of sublattices. -/
theorem theorem_2_6_2_submodular {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)}
    (hS : ∀ i, IsSublattice (S i)) (h : DecreasingDiffPiOn f (Set.univ.pi S))
    (hc : ∀ i, ∀ z ∈ Set.univ.pi S, SubmodularOn (fun a => f (Function.update z i a)) (S i)) :
    SubmodularOn f (Set.univ.pi S) := theorem_2_6_2_box hS h hc

/-- **Theorem 2.6.2** for strictly submodular functions, on a product of sublattices. -/
theorem theorem_2_6_2_strictSubmodular {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)}
    (hS : ∀ i, IsSublattice (S i)) (h : StrictDecreasingDiffPiOn f (Set.univ.pi S))
    (hc : ∀ i, ∀ z ∈ Set.univ.pi S,
      StrictSubmodularOn (fun a => f (Function.update z i a)) (S i)) :
    StrictSubmodularOn f (Set.univ.pi S) := theorem_2_6_2_box_strict hS h hc

/-- **Theorem 2.6.2** for functions `f x t` on a product of two sublattices (Topkis, p. 45). -/
theorem theorem_2_6_2_prod {α τ : Type*} [Lattice α] [Lattice τ] {f : α → τ → ℝ} {A : Set α}
    {T : Set τ} (hA : IsSublattice A) (hT : IsSublattice T) (h : IncreasingDiffOn f (A ×ˢ T))
    (h1 : ∀ t ∈ T, SupermodularOn (fun x => f x t) A)
    (h2 : ∀ x ∈ A, SupermodularOn (fun t => f x t) T) :
    SupermodularOn (fun p : α × τ => f p.1 p.2) (A ×ˢ T) := by
  rintro ⟨x, s⟩ ⟨hx, hs⟩ ⟨y, t⟩ ⟨hy, ht⟩
  simp only at hx hs hy ht
  have hj := hA.supClosed hx hy
  have hm := hA.infClosed hx hy
  have kj := hT.supClosed hs ht
  have km := hT.infClosed hs ht
  have a1 := h1 s hs hx hy
  have a2 := h (x := y) (y := x ⊔ y) (s := s) (t := s ⊔ t) le_sup_right le_sup_left
    ⟨hy, hs⟩ ⟨hj, hs⟩ ⟨hy, kj⟩ ⟨hj, kj⟩
  have a3 := h2 y hy hs ht
  have a4 := h (x := x ⊓ y) (y := y) (s := s ⊓ t) (t := s) inf_le_right inf_le_left
    ⟨hm, km⟩ ⟨hy, km⟩ ⟨hm, hs⟩ ⟨hy, hs⟩
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
  linarith

/-- **Theorem 2.6.2** for functions `f x t`, strict version (Topkis, p. 45). -/
theorem theorem_2_6_2_prod_strict {α τ : Type*} [Lattice α] [Lattice τ] {f : α → τ → ℝ}
    {A : Set α} {T : Set τ} (hA : IsSublattice A) (hT : IsSublattice T)
    (h : StrictIncreasingDiffOn f (A ×ˢ T)) (h1 : ∀ t ∈ T, StrictSupermodularOn (fun x => f x t) A)
    (h2 : ∀ x ∈ A, StrictSupermodularOn (fun t => f x t) T) :
    StrictSupermodularOn (fun p : α × τ => f p.1 p.2) (A ×ˢ T) := by
  rintro ⟨x, s⟩ ⟨hx, hs⟩ ⟨y, t⟩ ⟨hy, ht⟩ hn1 hn2
  simp only at hx hs hy ht
  have hj := hA.supClosed hx hy
  have hm := hA.infClosed hx hy
  have kj := hT.supClosed hs ht
  have km := hT.infClosed hs ht
  have h' := h.increasingDiffOn
  have a1 := (h1 s hs).supermodularOn hx hy
  have a2 := h' (x := y) (y := x ⊔ y) (s := s) (t := s ⊔ t) le_sup_right le_sup_left
    ⟨hy, hs⟩ ⟨hj, hs⟩ ⟨hy, kj⟩ ⟨hj, kj⟩
  have a3 := (h2 y hy).supermodularOn hs ht
  have a4 := h' (x := x ⊓ y) (y := y) (s := s ⊓ t) (t := s) inf_le_right inf_le_left
    ⟨hm, km⟩ ⟨hy, km⟩ ⟨hm, hs⟩ ⟨hy, hs⟩
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
  simp only [Prod.mk_le_mk, not_and_or] at hn1 hn2
  by_cases c1 : ¬ x ≤ y ∧ ¬ y ≤ x
  · have := h1 s hs hx hy c1.1 c1.2
    linarith
  by_cases c2 : ¬ s ≤ t ∧ ¬ t ≤ s
  · have := h2 y hy hs ht c2.1 c2.2
    linarith
  simp only [not_and_or, not_not] at c1 c2
  rcases c1 with hxy | hyx
  · have hst : ¬ s ≤ t := by tauto
    have hts : t ≤ s := c2.resolve_left hst
    have hyx : ¬ y ≤ x := by tauto
    have := h (lt_of_le_not_ge hxy hyx) (lt_of_le_not_ge hts hst) ⟨hx, ht⟩ ⟨hy, ht⟩ ⟨hx, hs⟩
      ⟨hy, hs⟩
    rw [sup_eq_right.2 hxy, inf_eq_left.2 hxy, sup_eq_left.2 hts, inf_eq_right.2 hts]
    linarith
  · by_cases hxy : x ≤ y
    · obtain rfl := le_antisymm hxy hyx
      exfalso
      rcases c2 with c | c
      · exact hn1.elim (fun h => h le_rfl) fun h => h c
      · exact hn2.elim (fun h => h le_rfl) fun h => h c
    · have hts : ¬ t ≤ s := by tauto
      have hst : s ≤ t := c2.resolve_right hts
      have := h (lt_of_le_not_ge hyx hxy) (lt_of_le_not_ge hst hts) ⟨hy, hs⟩ ⟨hx, hs⟩ ⟨hy, ht⟩
        ⟨hx, ht⟩
      rw [sup_eq_left.2 hyx, inf_eq_right.2 hyx, sup_eq_right.2 hst, inf_eq_left.2 hst]
      linarith

/-- **Corollary 2.6.1** (Topkis, p. 45) together with Theorem 2.6.1: on a box in a finite product
of chains, supermodularity and increasing differences are the same. -/
theorem corollary_2_6_1_box {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)} :
    SupermodularOn f (Set.univ.pi S) ↔ IncreasingDiffPiOn f (Set.univ.pi S) :=
  ⟨theorem_2_6_1, fun h => theorem_2_6_2_box
    (fun _ => ⟨fun _ hx _ hy => LinearOrder.supClosed _ hx hy,
      fun _ hx _ hy => LinearOrder.infClosed _ hx hy⟩) h fun _ _ _ => (example_2_6_2_a _ _).1⟩

/-- **Corollary 2.6.1** (Topkis, p. 45), strict version, with its converse, on a box. -/
theorem corollary_2_6_1_box_strict {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)} :
    StrictSupermodularOn f (Set.univ.pi S) ↔ StrictIncreasingDiffPiOn f (Set.univ.pi S) :=
  ⟨theorem_2_6_1_strict, fun h => theorem_2_6_2_box_strict
    (fun _ => ⟨fun _ hx _ hy => LinearOrder.supClosed _ hx hy,
      fun _ hx _ hy => LinearOrder.infClosed _ hx hy⟩) h
      fun _ _ _ => strictSupermodularOn_of_linearOrder _ _⟩

/-- **Corollary 2.6.1** for submodular functions, on a box. -/
theorem corollary_2_6_1_box_submodular {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)} :
    SubmodularOn f (Set.univ.pi S) ↔ DecreasingDiffPiOn f (Set.univ.pi S) := corollary_2_6_1_box

/-- **Corollary 2.6.1** for strictly submodular functions, on a box. -/
theorem corollary_2_6_1_box_strictSubmodular {ι : Type*} [Finite ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, LinearOrder (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)} :
    StrictSubmodularOn f (Set.univ.pi S) ↔ StrictDecreasingDiffPiOn f (Set.univ.pi S) :=
  corollary_2_6_1_box_strict

/-- **Corollary 2.6.1** (Topkis, p. 45): on a finite product of chains, increasing differences
imply supermodularity. -/
theorem corollary_2_6_1 {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {f : (∀ i, X i) → ℝ} (h : IncreasingDiffPiOn f Set.univ) :
    SupermodularOn f Set.univ := by
  rw [← box_univ] at h ⊢
  exact corollary_2_6_1_box.2 h

/-- **Corollary 2.6.1** (Topkis, p. 45), strict version. -/
theorem corollary_2_6_1_strict {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {f : (∀ i, X i) → ℝ} (h : StrictIncreasingDiffPiOn f Set.univ) :
    StrictSupermodularOn f Set.univ := by
  rw [← box_univ] at h ⊢
  exact corollary_2_6_1_box_strict.2 h

/-- The characterisation of p. 43: on a finite product of chains a function has increasing
differences exactly when it is supermodular. -/
theorem claim_2_6_supermodular_iff_increasingDiff {ι : Type*} [Finite ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, LinearOrder (X i)] {f : (∀ i, X i) → ℝ} :
    SupermodularOn f Set.univ ↔ IncreasingDiffPiOn f Set.univ := ⟨theorem_2_6_1, corollary_2_6_1⟩

/-- **Corollary 2.6.1** for functions `f x t` of two variables in chains, on a rectangle. -/
theorem corollary_2_6_1_prod {α τ : Type*} [LinearOrder α] [LinearOrder τ] {f : α → τ → ℝ}
    {A : Set α} {T : Set τ} : SupermodularOn (fun p : α × τ => f p.1 p.2) (A ×ˢ T) ↔
      IncreasingDiffOn f (A ×ˢ T) :=
  ⟨theorem_2_6_1_prod, fun h => theorem_2_6_2_prod
    ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩
    ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩ h
    (fun _ _ => (example_2_6_2_a _ _).1) fun _ _ => (example_2_6_2_a _ _).1⟩

/-- **Corollary 2.6.1** for functions `f x t` of two variables in chains, strict version. -/
theorem corollary_2_6_1_prod_strict {α τ : Type*} [LinearOrder α] [LinearOrder τ]
    {f : α → τ → ℝ} {A : Set α} {T : Set τ} :
    StrictSupermodularOn (fun p : α × τ => f p.1 p.2) (A ×ˢ T) ↔
      StrictIncreasingDiffOn f (A ×ˢ T) :=
  ⟨theorem_2_6_1_prod_strict, fun h => theorem_2_6_2_prod_strict
    ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩
    ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩ h
    (fun _ _ => strictSupermodularOn_of_linearOrder _ _)
    fun _ _ => strictSupermodularOn_of_linearOrder _ _⟩

/-- **Corollary 2.6.1** for submodular functions `f x t` of two variables in chains. -/
theorem corollary_2_6_1_prod_submodular {α τ : Type*} [LinearOrder α] [LinearOrder τ]
    {f : α → τ → ℝ} {A : Set α} {T : Set τ} :
    SubmodularOn (fun p : α × τ => f p.1 p.2) (A ×ˢ T) ↔ DecreasingDiffOn f (A ×ˢ T) :=
  corollary_2_6_1_prod (f := fun x t => -f x t)

/-- **Corollary 2.6.1** for strictly submodular functions `f x t` of two variables in chains. -/
theorem corollary_2_6_1_prod_strictSubmodular {α τ : Type*} [LinearOrder α] [LinearOrder τ]
    {f : α → τ → ℝ} {A : Set α} {T : Set τ} :
    StrictSubmodularOn (fun p : α × τ => f p.1 p.2) (A ×ˢ T) ↔
      StrictDecreasingDiffOn f (A ×ˢ T) :=
  corollary_2_6_1_prod_strict (f := fun x t => -f x t)

/-- Two is enough (Topkis, p. 44): on a finite product of chains, supermodularity is the same as
supermodularity in each pair of coordinates, the others being fixed. -/
theorem claim_2_6_pairwise {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)} :
    SupermodularOn f (Set.univ.pi S) ↔ ∀ ⦃i j : ι⦄, i ≠ j → ∀ z ∈ Set.univ.pi S,
      SupermodularOn (fun p : X i × X j => f (Function.update (Function.update z i p.1) j p.2))
        (S i ×ˢ S j) := by
  rw [corollary_2_6_1_box, increasingDiffPiOn_box_iff]
  refine forall₂_congr fun i j => forall₃_congr fun _ z _ => ?_
  rw [corollary_2_6_1_prod (f := fun a b => f (Function.update (Function.update z i a) j b))]
  exact ⟨fun h a a' b b' h1 h2 m1 m2 m3 _ => h a m1.1 a' m2.1 h1 b m1.2 b' m3.2 h2,
    fun h a ha a' ha' h1 b hb b' hb' h2 => h h1 h2 ⟨ha, hb⟩ ⟨ha', hb⟩ ⟨ha, hb'⟩ ⟨ha', hb'⟩⟩

/-- The reformulation of Corollary 2.6.1 on p. 47: on a finite product of chains it is enough to
check the pairs `x`, `y` that each differ from `x ⊓ y` in exactly one component. -/
theorem claim_2_6_four_element {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)}
    (h : ∀ x ∈ Set.univ.pi S, ∀ y ∈ Set.univ.pi S, (∃! i, x i ≠ (x ⊓ y) i) →
      (∃! j, y j ≠ (x ⊓ y) j) → SupermodularOn f {x, y, x ⊔ y, x ⊓ y}) :
    SupermodularOn f (Set.univ.pi S) := by
  classical
  rw [corollary_2_6_1_box, increasingDiffPiOn_box_iff]
  intro i j hij z hz a ha a' ha' haa b hb b' hb' hbb
  rcases haa.eq_or_lt with rfl | haa
  · exact le_rfl
  rcases hbb.eq_or_lt with rfl | hbb
  · simp
  have e2 := update_update_inf z a' a b b'
  have e1 := update_update_sup z a' a b b'
  rw [inf_eq_right.2 haa.le, inf_eq_left.2 hbb.le] at e2
  rw [sup_eq_left.2 haa.le, sup_eq_right.2 hbb.le] at e1
  have := h _ (update_mem_box (update_mem_box hz ha') hb) _
    (update_mem_box (update_mem_box hz ha) hb') (by
      rw [e2]
      refine ⟨i, by simpa [hij] using haa.ne', fun k hk => ?_⟩
      by_contra hki
      apply hk
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj, hki]) (by
      rw [e2]
      refine ⟨j, by simpa using hbb.ne', fun k hk => ?_⟩
      by_contra hkj
      apply hk
      simp [hkj])
  have := this (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  rw [e1, e2] at this
  linarith

/-! ### Example 2.6.1 -/

/-- The function of **Example 2.6.1** (Topkis, p. 45) on the sequences of zeros and ones: `1` when
infinitely many terms are `1`, and `0` otherwise. -/
noncomputable def infinitelyManyOnes (x : ℕ → Fin 2) : ℝ :=
  open Classical in if {i | x i = 1}.Infinite then 1 else 0

/-- Changing one term does not change the value of the function of Example 2.6.1. -/
theorem infinitelyManyOnes_update (x : ℕ → Fin 2) (i : ℕ) (a : Fin 2) :
    infinitelyManyOnes (Function.update x i a) = infinitelyManyOnes x := by
  have key : ∀ (y : ℕ → Fin 2) (b : Fin 2), {k | y k = 1}.Infinite →
      {k | Function.update y i b k = 1}.Infinite := by
    intro y b h
    refine (h.sdiff (Set.finite_singleton i)).mono fun k hk => ?_
    have h1 : k ≠ i := hk.2
    have h2 : y k = 1 := hk.1
    change Function.update y i b k = 1
    rw [Function.update_of_ne h1, h2]
  have h2 : {k | Function.update x i a k = 1}.Infinite ↔ {k | x k = 1}.Infinite :=
    ⟨fun h => by simpa using key _ (x i) h, key x a⟩
  by_cases h : {k | x k = 1}.Infinite
  · exact (ite_eq_left (h2.2 h)).trans (ite_eq_left h).symm
  · exact (ite_eq_right fun h' => h (h2.1 h')).trans (ite_eq_right h).symm

/-- **Example 2.6.1** (Topkis, pp. 45-46): on a product of countably many two-point chains a
function can have increasing and decreasing differences without being supermodular. -/
theorem example_2_6_1 : IncreasingDiffPiOn infinitelyManyOnes Set.univ ∧
    DecreasingDiffPiOn infinitelyManyOnes Set.univ ∧
    ¬ SupermodularOn infinitelyManyOnes Set.univ := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · intro i j _ z x y s t _ _ _ _ _ _
    simp [infinitelyManyOnes_update]
  · intro i j _ z x y s t _ _ _ _ _ _
    simp [infinitelyManyOnes_update]
  · have h1 := h (Set.mem_univ fun i : ℕ => if Even i then (0 : Fin 2) else 1)
      (Set.mem_univ fun i : ℕ => if Even i then (1 : Fin 2) else 0)
    have hinj : ∀ c : ℕ, Function.Injective fun k : ℕ => 2 * k + c := by
      intro c a b hab
      simp only at hab
      omega
    have a1 : infinitelyManyOnes (fun i : ℕ => if Even i then (0 : Fin 2) else 1) = 1 := by
      refine ite_eq_left ((Set.infinite_range_of_injective (hinj 1)).mono ?_)
      rintro _ ⟨k, rfl⟩
      change (if Even (2 * k + 1) then (0 : Fin 2) else 1) = 1
      simp
    have a2 : infinitelyManyOnes (fun i : ℕ => if Even i then (1 : Fin 2) else 0) = 1 := by
      refine ite_eq_left ((Set.infinite_range_of_injective (hinj 0)).mono ?_)
      rintro _ ⟨k, rfl⟩
      change (if Even (2 * k + 0) then (1 : Fin 2) else 0) = 1
      simp
    have a3 : infinitelyManyOnes ((fun i : ℕ => if Even i then (0 : Fin 2) else 1) ⊓
        fun i : ℕ => if Even i then (1 : Fin 2) else 0) = 0 := by
      refine ite_eq_right fun h => h ?_
      convert Set.finite_empty
      ext i
      by_cases hi : Even i <;> simp [hi]
    have a4 : infinitelyManyOnes ((fun i : ℕ => if Even i then (0 : Fin 2) else 1) ⊔
        fun i : ℕ => if Even i then (1 : Fin 2) else 0) ≤ 1 := by
      unfold infinitelyManyOnes
      split_ifs <;> norm_num
    linarith

/-! ### Theorem 2.6.4 -/

/-- `f` is **separable** on a set in a product: it is a sum of functions of the single coordinates
(Topkis, p. 48). -/
def SeparableOn {ι : Type*} [Fintype ι] {X : ι → Type*} (f : (∀ i, X i) → ℝ)
    (S : Set (∀ i, X i)) : Prop :=
  ∃ g : ∀ i, X i → ℝ, ∀ x ∈ S, f x = ∑ i, g i (x i)

/-- A separable function on a sublattice of a finite product of chains is a valuation (Topkis,
p. 49, first half of the proof of Theorem 2.6.4). -/
theorem SeparableOn.valuationOn {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {f : (∀ i, X i) → ℝ} {S : Set (∀ i, X i)} (h : SeparableOn f S) (hS : IsSublattice S) :
    ValuationOn f S := by
  obtain ⟨g, hg⟩ := h
  rw [valuationOn_iff]
  intro x hx y hy
  rw [hg x hx, hg y hy, hg _ (hS.supClosed hx hy), hg _ (hS.infClosed hx hy),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (valuationOn_iff.1 (example_2_6_2_a (g i) Set.univ)
    (Set.mem_univ (x i)) (Set.mem_univ (y i)))

/-- On a product of sublattices, a function that has both increasing and decreasing differences is
separable. The factors may be any lattices. -/
theorem separableOn_of_increasingDiff_decreasingDiff {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {X : ι → Type*} [∀ i, Lattice (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)}
    (hS : ∀ i, IsSublattice (S i)) (h1 : IncreasingDiffPiOn f (Set.univ.pi S))
    (h2 : DecreasingDiffPiOn f (Set.univ.pi S)) : SeparableOn f (Set.univ.pi S) := by
  classical
  rcases (Set.univ.pi S).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · exact ⟨fun _ _ => 0, fun x hx => by rw [he] at hx; exact hx.elim⟩
  -- the gain in coordinate `i` does not depend on the others
  have step1 : ∀ i, ∀ p ∈ S i, ∀ q ∈ S i, p ≤ q → ∀ u ∈ Set.univ.pi S, ∀ v ∈ Set.univ.pi S,
      u ≤ v → f (Function.update u i q) - f (Function.update u i p) =
        f (Function.update v i q) - f (Function.update v i p) := by
    intro i p hp q hq hpq u hu v hv huv
    have a := h1.step_le hp hq hpq hu hv fun k _ => huv k
    have b := IncreasingDiffPiOn.step_le h2 hp hq hpq hu hv fun k _ => huv k
    linarith
  have step2 : ∀ i, ∀ p ∈ S i, ∀ q ∈ S i, p ≤ q → ∀ u ∈ Set.univ.pi S, ∀ v ∈ Set.univ.pi S,
      f (Function.update u i q) - f (Function.update u i p) =
        f (Function.update v i q) - f (Function.update v i p) := by
    intro i p hp q hq hpq u hu v hv
    have hm := (isSublattice_box hS).infClosed hu hv
    exact (step1 i p hp q hq hpq _ hm u hu inf_le_left).symm.trans
      (step1 i p hp q hq hpq _ hm v hv inf_le_right)
  have step3 : ∀ i, ∀ p ∈ S i, ∀ q ∈ S i, ∀ u ∈ Set.univ.pi S, ∀ v ∈ Set.univ.pi S,
      f (Function.update u i q) - f (Function.update u i p) =
        f (Function.update v i q) - f (Function.update v i p) := by
    intro i p hp q hq u hu v hv
    have hm := (hS i).infClosed hp hq
    have a := step2 i _ hm p hp inf_le_left u hu v hv
    have b := step2 i _ hm q hq inf_le_right u hu v hv
    linarith
  have tele : ∀ x ∈ Set.univ.pi S, ∀ s : Finset ι, f (s.piecewise x x₀) =
      f x₀ + ∑ i ∈ s, (f (Function.update x₀ i (x i)) - f x₀) := by
    intro x hx s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.piecewise_insert]
      have := step3 i (x₀ i) (hx₀ i trivial) (x i) (hx i trivial) _
        (piecewise_mem_box hx hx₀ s) x₀ hx₀
      have e : Function.update (s.piecewise x x₀) i (x₀ i) = s.piecewise x x₀ := by
        conv_rhs => rw [← Function.update_eq_self i (s.piecewise x x₀)]
        rw [Finset.piecewise_eq_of_notMem _ _ _ hi]
      rw [e, Function.update_eq_self] at this
      linarith
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨fun i a => f (Function.update x₀ i a) - f x₀ + if i = i₀ then f x₀ else 0,
    fun x hx => ?_⟩
  have := tele x hx Finset.univ
  rw [Finset.piecewise_univ] at this
  rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i₀]
  simp [add_comm]

/-- **Theorem 2.6.4** (Topkis, p. 48) on a box: on a finite nonempty product of chains, a function
is separable if and only if it is a valuation. -/
theorem theorem_2_6_4_box {ι : Type*} [Fintype ι] [Nonempty ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)} :
    SeparableOn f (Set.univ.pi S) ↔ ValuationOn f (Set.univ.pi S) := by
  classical
  have hS : ∀ i, IsSublattice (S i) := fun _ =>
    ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩
  exact ⟨fun h => h.valuationOn (isSublattice_box hS), fun h =>
    separableOn_of_increasingDiff_decreasingDiff hS (theorem_2_6_1 h.1)
      (theorem_2_6_1_submodular h.2)⟩

/-- **Theorem 2.6.4** (Topkis, p. 48): on a finite nonempty product of chains, a function is
separable if and only if it is a valuation. -/
theorem theorem_2_6_4 {ι : Type*} [Fintype ι] [Nonempty ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {f : (∀ i, X i) → ℝ} :
    SeparableOn f Set.univ ↔ ValuationOn f Set.univ := by
  rw [← box_univ]
  exact theorem_2_6_4_box

/-- A finite sum of functions of single coordinates is a valuation on every subset of a product of
chains. -/
theorem valuationOn_sum_apply {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, LinearOrder (X i)]
    (g : ∀ i, X i → ℝ) (S : Set (∀ i, X i)) : ValuationOn (fun x => ∑ i, g i (x i)) S := by
  have h : ValuationOn (fun x : ∀ i, X i => ∑ i, g i (x i)) Set.univ :=
    SeparableOn.valuationOn ⟨g, fun _ _ => rfl⟩ isSublattice_univ
  exact ⟨h.1.mono (Set.subset_univ _), h.2.mono (Set.subset_univ _)⟩

/-- A linear function `x ↦ p · x` is a valuation on every subset of `ℝⁿ`. -/
theorem valuationOn_linear {ι : Type*} [Fintype ι] (p : ι → ℝ) (S : Set (ι → ℝ)) :
    ValuationOn (fun x => ∑ i, p i * x i) S := valuationOn_sum_apply (fun i a => p i * a) S

/-! ### Complementarity as additional utility -/

/-- The economic reading of increasing differences (Topkis, pp. 42-43): `f` has increasing
differences on `ℝⁿ` exactly when the additional utility `f (x + ε uⁱ) - f x` of `ε > 0` more units
of any product `i` is increasing in the level of every other product `j`. -/
theorem claim_2_6_additional_utility {ι : Type*} [DecidableEq ι] {f : (ι → ℝ) → ℝ} :
    IncreasingDiffPiOn f Set.univ ↔ ∀ i, ∀ ε > (0 : ℝ), ∀ j, j ≠ i → ∀ x : ι → ℝ,
      Monotone fun b => f (Function.update x j b + Pi.single i ε) - f (Function.update x j b) := by
  have e : ∀ {i j : ι}, j ≠ i → ∀ (x : ι → ℝ) (b ε : ℝ), Function.update x j b + Pi.single i ε =
      Function.update (Function.update x i (x i + ε)) j b := by
    intro i j hji x b ε
    funext k
    by_cases hkj : k = j
    · subst hkj; simp [hji]
    · by_cases hki : k = i
      · subst hki; simp [hkj]
      · simp [hkj, hki]
  have e' : ∀ {i j : ι}, j ≠ i → ∀ (x : ι → ℝ) (b : ℝ), Function.update x j b =
      Function.update (Function.update x i (x i)) j b := fun _ x b => by
    rw [Function.update_eq_self]
  constructor
  · intro h i ε hε j hji x b b' hbb
    have := h hji.symm x (x := x i) (y := x i + ε) (by linarith) hbb trivial trivial trivial trivial
    simp only [e hji]
    rw [e' hji x b, e' hji x b']
    linarith
  · intro h i j hij z a a' b b' haa hbb _ _ _ _
    rcases haa.eq_or_lt with rfl | haa
    · exact le_rfl
    have := h i (a' - a) (by linarith) j hij.symm (Function.update z i a) hbb
    simp only [e hij.symm] at this
    simp only [Function.update_self, Function.update_idem, add_sub_cancel] at this
    linarith

/-- The version for **substitutes** (Topkis, p. 43): decreasing differences mean that the
additional utility of more of product `i` is decreasing in the level of every other product. -/
theorem claim_2_6_additional_utility_substitutes {ι : Type*} [DecidableEq ι] {f : (ι → ℝ) → ℝ} :
    DecreasingDiffPiOn f Set.univ ↔ ∀ i, ∀ ε > (0 : ℝ), ∀ j, j ≠ i → ∀ x : ι → ℝ,
      Antitone fun b => f (Function.update x j b + Pi.single i ε) - f (Function.update x j b) := by
  refine claim_2_6_additional_utility.trans ?_
  refine forall_congr' fun i => forall₂_congr fun ε _ => forall₂_congr fun j _ =>
    forall_congr' fun x => forall₂_congr fun b b' => forall_congr' fun _ => ?_
  simp only
  constructor <;> intro h <;> linarith

end Topkis.SupermodularFunctions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Supermodularity on a sublattice of a finite product of chains

Topkis, *Supermodularity and Complementarity*, pp. 47-48: Theorem 2.6.3 and the remarks around it.
On an arbitrary sublattice `S` of a finite product of chains, supermodularity has to be checked only
for the unordered pairs `x`, `y` for which `S` meets the box `∏ {x i, y i}` in the four points
`x`, `y`, `x ⊔ y`, `x ⊓ y` alone.

These are exactly the pairs that correspond to distinct increasable covers for `x ⊓ y` in the part
of `S` inside the box (`claim_2_6_four_points_iff_covers`). Covers in `S` itself would not be
enough: `claim_2_6_covers_in_set_false`.
-/

namespace Topkis.SupermodularFunctions

/-- The two cases of the induction for Theorem 2.6.3. If `x`, `y` are unordered in a sublattice of
a product of chains and the box spanned by them contains a fifth point of `S`, then there is a point
of `S` in the box strictly between `x ⊓ y` and one of `x`, `y`. -/
theorem exists_between_of_box_ne {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {S : Set (∀ i, X i)} (hS : IsSublattice S) {x y : ∀ i, X i} (hx : x ∈ S) (hy : y ∈ S)
    (hne : S ∩ Set.univ.pi (fun i => {x i, y i}) ≠ {x, y, x ⊔ y, x ⊓ y}) :
    ∃ a ∈ S, (∀ i, a i = x i ∨ a i = y i) ∧
      ((x ⊓ y < a ∧ a < x) ∨ (x ⊓ y < a ∧ a < y)) := by
  by_contra hcon
  push Not at hcon
  apply hne
  refine Set.Subset.antisymm ?_ ?_
  · rintro z ⟨hz, hzbox⟩
    have hzi : ∀ i, z i = x i ∨ z i = y i := fun i => hzbox i trivial
    have hzle : z ≤ x ⊔ y := fun i => by
      rcases hzi i with h | h <;> rw [h]
      exacts [le_sup_left, le_sup_right]
    have hlez : x ⊓ y ≤ z := fun i => by
      rcases hzi i with h | h <;> rw [h]
      exacts [inf_le_left, inf_le_right]
    have hdec : z = z ⊓ x ⊔ z ⊓ y := by rw [← inf_sup_left, inf_eq_left.2 hzle]
    have h1 := hcon (z ⊓ x) (hS.infClosed hz hx) (fun i => by
      rcases min_choice (z i) (x i) with h | h
      · exact (hzi i).imp (fun e => h.trans e) fun e => h.trans e
      · exact Or.inl h)
    have h2 := hcon (z ⊓ y) (hS.infClosed hz hy) (fun i => by
      rcases min_choice (z i) (y i) with h | h
      · exact (hzi i).imp (fun e => h.trans e) fun e => h.trans e
      · exact Or.inr h)
    have m1 : x ⊓ y ≤ z ⊓ x := le_inf hlez inf_le_left
    have m2 : x ⊓ y ≤ z ⊓ y := le_inf hlez inf_le_right
    have c1 : z ⊓ x = x ⊓ y ∨ z ⊓ x = x := by
      rcases m1.eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by_contra fun hn => h1.1 h (lt_of_le_of_ne inf_le_right hn))
    have c2 : z ⊓ y = x ⊓ y ∨ z ⊓ y = y := by
      rcases m2.eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by_contra fun hn => h2.2 h (lt_of_le_of_ne inf_le_right hn))
    rcases c1 with e1 | e1 <;> rcases c2 with e2 | e2 <;> rw [e1, e2] at hdec <;> rw [hdec]
    · simp
    · simp
    · simp
    · simp
  · rintro _ (rfl | rfl | rfl | rfl)
    · exact ⟨hx, fun i _ => Or.inl rfl⟩
    · exact ⟨hy, fun i _ => Or.inr rfl⟩
    · exact ⟨hS.supClosed hx hy, fun i _ => max_choice (x i) (y i)⟩
    · exact ⟨hS.infClosed hx hy, fun i _ => min_choice (x i) (y i)⟩

/-- The lattice identities that split the pair `x`, `y` at a point `a` between `x ⊓ y` and `x`. -/
theorem split_pair_identities {α : Type*} [DistribLattice α] {x y a : α} (h1 : x ⊓ y ≤ a)
    (h2 : a ≤ x) : a ⊓ y = x ⊓ y ∧ x ⊓ (a ⊔ y) = a ∧ x ⊔ (a ⊔ y) = x ⊔ y := by
  refine ⟨le_antisymm (inf_le_inf_right y h2) (le_inf h1 inf_le_right), ?_, ?_⟩
  · rw [inf_sup_left, inf_eq_right.2 h2, sup_eq_left.2 h1]
  · rw [← sup_assoc, sup_eq_left.2 h2]

/-- **Theorem 2.6.3**, strict version (Topkis, p. 47): let `S` be a sublattice of a finite product
of chains. If `f` is strictly supermodular on `{x, y, x ⊔ y, x ⊓ y}` for all unordered `x`, `y` in
`S` for which these are the only points of `S` whose components are all taken from `x` or `y`, then
`f` is strictly supermodular on `S`. -/
theorem theorem_2_6_3_strict {ι : Type*} [Finite ι] {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {f : (∀ i, X i) → ℝ} {S : Set (∀ i, X i)} (hS : IsSublattice S)
    (h : ∀ x ∈ S, ∀ y ∈ S, ¬ x ≤ y → ¬ y ≤ x →
      S ∩ Set.univ.pi (fun i => {x i, y i}) = {x, y, x ⊔ y, x ⊓ y} →
      StrictSupermodularOn f {x, y, x ⊔ y, x ⊓ y}) : StrictSupermodularOn f S := by
  classical
  cases nonempty_fintype ι
  have main : ∀ n : ℕ, ∀ x ∈ S, ∀ y ∈ S, (Finset.univ.filter fun i => x i ≠ y i).card = n →
      ¬ x ≤ y → ¬ y ≤ x → f x + f y < f (x ⊔ y) + f (x ⊓ y) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx y hy hn hxy hyx
      -- a split point below `x` reduces the pair to two pairs with fewer different components
      have step : ∀ u ∈ S, ∀ v ∈ S, (Finset.univ.filter fun i => u i ≠ v i).card = n →
          ¬ v ≤ u → ∀ a ∈ S, (∀ i, a i = u i ∨ a i = v i) → u ⊓ v < a → a < u →
          f u + f v < f (u ⊔ v) + f (u ⊓ v) := by
        intro u hu v hv hc hvu a ha hai h1 h2
        obtain ⟨e1, e2, e3⟩ := split_pair_identities h1.le h2.le
        have hav := hS.supClosed ha hv
        have hle : ∀ i, u i = v i → a i = v i := fun i hi =>
          (hai i).elim (fun h => h.trans hi) id
        have s1 := ih _ (by
          rw [← hc]
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ?_)
          · intro i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact fun hi e => hi (hle i e)
          · obtain ⟨-, i, hi⟩ := Pi.lt_def.1 h2
            refine ⟨i, by
              simpa using fun e => hi.ne ((hle i e).trans e.symm), ?_⟩
            simpa using (hai i).resolve_left hi.ne) a ha v hv rfl
          (fun hle' => h1.ne' (by rw [← e1, inf_eq_left.2 hle'])) fun hle' =>
            hvu (hle'.trans h2.le)
        have s2 := ih _ (by
          rw [← hc]
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ?_)
          · intro i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            intro hi e
            apply hi
            rw [Pi.sup_apply, hle i e, sup_idem, e]
          · obtain ⟨-, i, hi⟩ := Pi.lt_def.1 h1
            have hau : a i = u i := (hai i).resolve_right fun e => by
              have h3 : a i ≤ u i := h2.le i
              rw [Pi.inf_apply, inf_eq_right.2 (e ▸ h3), e] at hi
              exact lt_irrefl _ hi
            have hvu' : v i < u i := by
              rw [Pi.inf_apply, hau, inf_lt_left] at hi
              exact not_le.1 hi
            refine ⟨i, by simpa using hvu'.ne', ?_⟩
            simpa [hau] using hvu'.le) u hu (a ⊔ v) hav rfl
          (fun hle' => h2.ne (by rw [← e2, inf_eq_left.2 hle'])) fun hle' =>
            hvu (le_sup_right.trans hle')
        rw [e2, e3] at s2
        rw [e1] at s1
        linarith
      by_cases hbox : S ∩ Set.univ.pi (fun i => {x i, y i}) = {x, y, x ⊔ y, x ⊓ y}
      · exact h x hx y hy hxy hyx hbox (Set.mem_insert _ _)
          (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) hxy hyx
      · obtain ⟨a, ha, hai, h1 | h1⟩ := exists_between_of_box_ne hS hx hy hbox
        · exact step x hx y hy hn hyx a ha hai h1.1 h1.2
        · have := step y hy x hx (by rw [← hn]; simp only [ne_comm]) hxy a ha
            (fun i => (hai i).symm) (by rw [inf_comm]; exact h1.1) h1.2
          rw [sup_comm, inf_comm, add_comm] at this
          exact this
  exact fun x hx y hy => main _ x hx y hy rfl

/-- **Theorem 2.6.3** (Topkis, p. 47): let `S` be a sublattice of a finite product of chains. If
`f` is supermodular on `{x, y, x ⊔ y, x ⊓ y}` for all unordered `x`, `y` in `S` for which these are
the only points of `S` whose components are all taken from `x` or `y`, then `f` is supermodular on
`S`. -/
theorem theorem_2_6_3 {ι : Type*} [Finite ι] {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {f : (∀ i, X i) → ℝ} {S : Set (∀ i, X i)} (hS : IsSublattice S)
    (h : ∀ x ∈ S, ∀ y ∈ S, ¬ x ≤ y → ¬ y ≤ x →
      S ∩ Set.univ.pi (fun i => {x i, y i}) = {x, y, x ⊔ y, x ⊓ y} →
      SupermodularOn f {x, y, x ⊔ y, x ⊓ y}) : SupermodularOn f S := by
  classical
  cases nonempty_fintype ι
  have main : ∀ n : ℕ, ∀ x ∈ S, ∀ y ∈ S, (Finset.univ.filter fun i => x i ≠ y i).card = n →
      ¬ x ≤ y → ¬ y ≤ x → f x + f y ≤ f (x ⊔ y) + f (x ⊓ y) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx y hy hn hxy hyx
      have step : ∀ u ∈ S, ∀ v ∈ S, (Finset.univ.filter fun i => u i ≠ v i).card = n →
          ¬ v ≤ u → ∀ a ∈ S, (∀ i, a i = u i ∨ a i = v i) → u ⊓ v < a → a < u →
          f u + f v ≤ f (u ⊔ v) + f (u ⊓ v) := by
        intro u hu v hv hc hvu a ha hai h1 h2
        obtain ⟨e1, e2, e3⟩ := split_pair_identities h1.le h2.le
        have hav := hS.supClosed ha hv
        have hle : ∀ i, u i = v i → a i = v i := fun i hi =>
          (hai i).elim (fun h => h.trans hi) id
        have s1 := ih _ (by
          rw [← hc]
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ?_)
          · intro i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact fun hi e => hi (hle i e)
          · obtain ⟨-, i, hi⟩ := Pi.lt_def.1 h2
            refine ⟨i, by
              simpa using fun e => hi.ne ((hle i e).trans e.symm), ?_⟩
            simpa using (hai i).resolve_left hi.ne) a ha v hv rfl
          (fun hle' => h1.ne' (by rw [← e1, inf_eq_left.2 hle'])) fun hle' =>
            hvu (hle'.trans h2.le)
        have s2 := ih _ (by
          rw [← hc]
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ?_)
          · intro i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            intro hi e
            apply hi
            rw [Pi.sup_apply, hle i e, sup_idem, e]
          · obtain ⟨-, i, hi⟩ := Pi.lt_def.1 h1
            have hau : a i = u i := (hai i).resolve_right fun e => by
              have h3 : a i ≤ u i := h2.le i
              rw [Pi.inf_apply, inf_eq_right.2 (e ▸ h3), e] at hi
              exact lt_irrefl _ hi
            have hvu' : v i < u i := by
              rw [Pi.inf_apply, hau, inf_lt_left] at hi
              exact not_le.1 hi
            refine ⟨i, by simpa using hvu'.ne', ?_⟩
            simpa [hau] using hvu'.le) u hu (a ⊔ v) hav rfl
          (fun hle' => h2.ne (by rw [← e2, inf_eq_left.2 hle'])) fun hle' =>
            hvu (le_sup_right.trans hle')
        rw [e2, e3] at s2
        rw [e1] at s1
        linarith
      by_cases hbox : S ∩ Set.univ.pi (fun i => {x i, y i}) = {x, y, x ⊔ y, x ⊓ y}
      · exact h x hx y hy hxy hyx hbox (Set.mem_insert _ _)
          (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · obtain ⟨a, ha, hai, h1 | h1⟩ := exists_between_of_box_ne hS hx hy hbox
        · exact step x hx y hy hn hyx a ha hai h1.1 h1.2
        · have := step y hy x hx (by rw [← hn]; simp only [ne_comm]) hxy a ha
            (fun i => (hai i).symm) (by rw [inf_comm]; exact h1.1) h1.2
          rw [sup_comm, inf_comm, add_comm] at this
          exact this
  exact supermodularOn_of_unordered fun x hx y hy => main _ x hx y hy rfl

/-- **Theorem 2.6.3** with its converse: the condition on four-point boxes characterises the
supermodular functions on a sublattice of a finite product of chains (Topkis, p. 47). -/
theorem theorem_2_6_3_iff {ι : Type*} [Finite ι] {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {f : (∀ i, X i) → ℝ} {S : Set (∀ i, X i)} (hS : IsSublattice S) :
    SupermodularOn f S ↔ ∀ x ∈ S, ∀ y ∈ S, ¬ x ≤ y → ¬ y ≤ x →
      S ∩ Set.univ.pi (fun i => {x i, y i}) = {x, y, x ⊔ y, x ⊓ y} →
      f x + f y ≤ f (x ⊔ y) + f (x ⊓ y) := by
  refine ⟨fun h x hx y hy _ _ _ => h hx hy, fun h => theorem_2_6_3 hS ?_⟩
  intro x hx y hy hxy hyx hbox
  refine supermodularOn_of_unordered ?_
  rintro u hu v hv h1 h2
  have hxy' := h x hx y hy hxy hyx hbox
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
    first
    | exact hxy'
    | (rw [sup_comm, inf_comm, add_comm]; exact hxy')
    | exact absurd le_rfl h1
    | exact absurd le_sup_left h1
    | exact absurd le_sup_right h1
    | exact absurd inf_le_left h1
    | exact absurd inf_le_right h1
    | exact absurd le_sup_left h2
    | exact absurd le_sup_right h2
    | exact absurd inf_le_left h2
    | exact absurd inf_le_right h2
    | exact absurd (inf_le_left.trans le_sup_left) h1
    | exact absurd (inf_le_left.trans le_sup_left) h2

/-- **Theorem 2.6.3** for submodular functions (Topkis, p. 47). -/
theorem theorem_2_6_3_submodular {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {f : (∀ i, X i) → ℝ} {S : Set (∀ i, X i)} (hS : IsSublattice S)
    (h : ∀ x ∈ S, ∀ y ∈ S, ¬ x ≤ y → ¬ y ≤ x →
      S ∩ Set.univ.pi (fun i => {x i, y i}) = {x, y, x ⊔ y, x ⊓ y} →
      SubmodularOn f {x, y, x ⊔ y, x ⊓ y}) : SubmodularOn f S := theorem_2_6_3 hS h

/-- **Theorem 2.6.3** for strictly submodular functions (Topkis, p. 47). -/
theorem theorem_2_6_3_strictSubmodular {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {f : (∀ i, X i) → ℝ} {S : Set (∀ i, X i)} (hS : IsSublattice S)
    (h : ∀ x ∈ S, ∀ y ∈ S, ¬ x ≤ y → ¬ y ≤ x →
      S ∩ Set.univ.pi (fun i => {x i, y i}) = {x, y, x ⊔ y, x ⊓ y} →
      StrictSubmodularOn f {x, y, x ⊔ y, x ⊓ y}) : StrictSubmodularOn f S :=
  theorem_2_6_3_strict hS h

/-! ### Increasable covers -/

/-- The pairs of Theorem 2.6.3 are the pairs that correspond to distinct increasable covers for
`x ⊓ y` in the part `B` of `S` inside the box spanned by `x` and `y` (Topkis, p. 47, text). -/
theorem claim_2_6_four_points_iff_covers {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {S : Set (∀ i, X i)} (hS : IsSublattice S) {x y : ∀ i, X i}
    (hx : x ∈ S) (hy : y ∈ S) :
    (¬ x ≤ y ∧ ¬ y ≤ x ∧ S ∩ Set.univ.pi (fun i => {x i, y i}) = {x, y, x ⊔ y, x ⊓ y}) ↔
      ∃ I J, I ≠ J ∧
        Lattices.IsIncreasableCover (S ∩ Set.univ.pi fun i => {x i, y i}) (x ⊓ y) I ∧
        Lattices.IsIncreasableCover (S ∩ Set.univ.pi fun i => {x i, y i}) (x ⊓ y) J ∧
        Lattices.CorrespondsTo (S ∩ Set.univ.pi fun i => {x i, y i}) (x ⊓ y) I x ∧
        Lattices.CorrespondsTo (S ∩ Set.univ.pi fun i => {x i, y i}) (x ⊓ y) J y := by
  constructor
  · rintro ⟨hxy, hyx, hbox⟩
    obtain ⟨z, hz, w, hw, -, ⟨I, J, hIJ, hI, hJ, hzI, hwJ⟩, hzx, hwy, h1, h2⟩ :=
      Lattices.theorem_2_2_3_c hS hx hy hxy hyx
    have hzm : z ≠ x ⊓ y := fun e => h2.ne (by rw [e, sup_eq_left.2 inf_le_right])
    have hwm : w ≠ x ⊓ y := fun e => h1.ne (by rw [e, sup_eq_left.2 inf_le_left])
    have hzx' : z = x := by
      rw [hbox] at hz
      rcases hz with h | h | h | h
      · exact h
      · exact absurd (h ▸ hzx) hyx
      · exact absurd (le_sup_right.trans (h ▸ hzx)) hyx
      · exact absurd h hzm
    have hwy' : w = y := by
      rw [hbox] at hw
      rcases hw with h | h | h | h
      · exact absurd (h ▸ hwy) hxy
      · exact h
      · exact absurd (le_sup_left.trans (h ▸ hwy)) hxy
      · exact absurd h hwm
    subst hzx' hwy'
    exact ⟨I, J, hIJ, hI, hJ, hzI, hwJ⟩
  · rintro ⟨I, J, hIJ, hI, hJ, hxI, hyJ⟩
    have hB : IsSublattice (S ∩ Set.univ.pi fun i => {x i, y i}) :=
      hS.inter (isSublattice_box fun _ =>
        ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩)
    have hbox := Lattices.theorem_2_2_3_b hB hI hJ hIJ hxI hyJ
    rw [Set.inter_assoc, Set.inter_self] at hbox
    refine ⟨fun hle => ?_, fun hle => ?_, hbox⟩
    · obtain ⟨i, hi⟩ := hI.1
      have := (hxI.2.2 i).2 hi
      rw [inf_eq_left.2 hle] at this
      exact lt_irrefl _ this
    · obtain ⟨i, hi⟩ := hJ.1
      have := (hyJ.2.2 i).2 hi
      rw [inf_eq_right.2 hle] at this
      exact lt_irrefl _ this

/-- The sublattice of the counterexample `claim_2_6_covers_in_set_false`: the second component
jumps from `0` to `1` when the first one reaches `1`; the third is free. -/
def jumpSet : Set (Fin 3 → ℝ) := {v | (v 0 < 1 ∧ v 1 = 0) ∨ (1 ≤ v 0 ∧ v 1 = 1)}

/-- `jumpSet` is a sublattice of `ℝ³`. -/
theorem isSublattice_jumpSet : IsSublattice jumpSet := by
  constructor
  · rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩) y (⟨h3, h4⟩ | ⟨h3, h4⟩)
    · exact Or.inl ⟨by simp [h1, h3], by simp [h2, h4]⟩
    · exact Or.inr ⟨by simp [h3], by simp [h2, h4]⟩
    · exact Or.inr ⟨by simp [h1], by simp [h2, h4]⟩
    · exact Or.inr ⟨by simp [h1], by simp [h2, h4]⟩
  · rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩) y (⟨h3, h4⟩ | ⟨h3, h4⟩)
    · exact Or.inl ⟨by simp [h1], by simp [h2, h4]⟩
    · exact Or.inl ⟨by simp [h1], by simp [h2, h4]⟩
    · exact Or.inl ⟨by simp [h3], by simp [h2, h4]⟩
    · exact Or.inr ⟨by simp [h1, h3], by simp [h2, h4]⟩

/-- In Theorem 2.6.3 the increasable covers have to be taken inside the box of the two points. For
covers in the sublattice `S` itself the condition is too weak (Topkis, p. 47, text): on `jumpSet`
the function `-v₂ v₃` satisfies the inequality for all pairs that correspond to distinct increasable
covers for `x ⊓ y` in `S`, but it is not supermodular. -/
theorem claim_2_6_covers_in_set_false :
    (∀ x ∈ jumpSet, ∀ y ∈ jumpSet, (∃ I J, I ≠ J ∧
      Lattices.IsIncreasableCover jumpSet (x ⊓ y) I ∧
      Lattices.IsIncreasableCover jumpSet (x ⊓ y) J ∧
      Lattices.CorrespondsTo jumpSet (x ⊓ y) I x ∧
      Lattices.CorrespondsTo jumpSet (x ⊓ y) J y) →
      -(x 1 * x 2) + -(y 1 * y 2) ≤ -((x ⊔ y) 1 * (x ⊔ y) 2) + -((x ⊓ y) 1 * (x ⊓ y) 2)) ∧
    ¬ SupermodularOn (fun v : Fin 3 → ℝ => -(v 1 * v 2)) jumpSet := by
  constructor
  · rintro x hx y hy ⟨I, J, hIJ, hI, hJ, hxI, hyJ⟩
    -- the second component is constant on each pair of covers
    have key : ∀ (m z : Fin 3 → ℝ) (K : Set (Fin 3)), m ∈ jumpSet →
        Lattices.IsIncreasableCover jumpSet m K → Lattices.CorrespondsTo jumpSet m K z →
        m 1 = z 1 := by
      intro m z K hm hK hz
      by_contra hne
      have hlt : m 1 < z 1 := lt_of_le_of_ne (hz.2.1 1) hne
      have h1K : (1 : Fin 3) ∈ K := (hz.2.2 1).1 hlt
      have hm0 : m 0 < 1 ∧ m 1 = 0 := by
        rcases hm with h | h
        · exact h
        · rcases hz.1 with h' | h' <;> linarith
      have hz0 : 1 ≤ z 0 := by
        rcases hz.1 with h' | h'
        · linarith
        · exact h'.1
      have h0K : (0 : Fin 3) ∈ K := (hz.2.2 0).1 (by linarith)
      have hinc : Lattices.IsIncreasable jumpSet m {0} :=
        Lattices.isIncreasable_singleton (a := (m 0 + 1) / 2) (by linarith)
          (Or.inl ⟨by simp; linarith, by simpa using hm0.2⟩)
      have := hK.eq_singleton hinc h0K
      rw [this] at h1K
      simp at h1K
    have hm := isSublattice_jumpSet.infClosed hx hy
    have e1 := key _ _ _ hm hI hxI
    have e2 := key _ _ _ hm hJ hyJ
    have e3 : (x ⊔ y) 1 = x 1 := by rw [Pi.sup_apply, ← e1, ← e2, sup_idem]
    rw [e1] at e2
    rw [e3, e1, ← e2, Pi.sup_apply, Pi.inf_apply]
    have : x 2 ⊔ y 2 + x 2 ⊓ y 2 = x 2 + y 2 := max_add_min (x 2) (y 2)
    have := congrArg (x 1 * ·) this
    linarith
  · intro h
    have := h (x := ![1, 1, 0]) (Or.inr (by simp)) (y := ![0, 0, 1]) (Or.inl (by simp))
    simp at this
    norm_num at this

end Topkis.SupermodularFunctions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Increasing differences and derivatives

Topkis, *Supermodularity and Complementarity*, p. 42 (and pp. 43-44, 53-54, where the criteria are
used): a differentiable function on `ℝⁿ` has increasing differences exactly when each partial
derivative is increasing in every other variable, and a twice differentiable one exactly when all
the mixed second partial derivatives are nonnegative.

* `partialDeriv f i x` is the derivative of `f` in coordinate `i` alone. It equals
  `fderiv ℝ f x (Pi.single i 1)` where `f` is differentiable (`partialDeriv_eq_fderiv`).
* The criteria are proved on boxes `Set.univ.pi S`, where each `S i` is convex with nonempty
  interior; `S i = Set.univ` gives the statements of the book.
* For functions `f x t` with `x` real, the parameter `t` may lie in any ordered set (suffix
  `_param`).
* The criteria with the derivatives only in the interior and `f` continuous on the box
  (suffix `_interior`) apply to cost functions on the nonnegative orthant.
-/

namespace Topkis.SupermodularFunctions

/-! ### One real variable and a parameter -/

/-- For `f x t` differentiable in the real variable `x`, increasing differences in `(x, t)` mean
that the derivative in `x` is increasing in `t`. The parameter `t` lies in an ordered set. -/
theorem increasingDiffOn_iff_deriv_param {τ : Type*} [Preorder τ] {f : ℝ → τ → ℝ} {A : Set ℝ}
    {T : Set τ} (hA : Convex ℝ A) (hne : (interior A).Nonempty)
    (hd : ∀ a ∈ A, ∀ t ∈ T, DifferentiableAt ℝ (fun x => f x t) a) :
    IncreasingDiffOn f (A ×ˢ T) ↔ ∀ a ∈ A, MonotoneOn (fun t => deriv (fun x => f x t) a) T := by
  constructor
  · intro h a ha s hs t ht hst
    have hmono : MonotoneOn (fun x => f x t - f x s) A := fun x hx y hy hxy =>
      h hxy hst ⟨hx, hs⟩ ⟨hy, hs⟩ ⟨hx, ht⟩ ⟨hy, ht⟩
    have h1 : 0 ≤ derivWithin (fun x => f x t - f x s) A a := hmono.derivWithin_nonneg
    have h2 := (hd a ha t ht).sub (hd a ha s hs)
    have h3 := h2.derivWithin (uniqueDiffOn_convex hA hne a ha)
    have h4 := deriv_fun_sub (hd a ha t ht) (hd a ha s hs)
    have h5 : derivWithin (fun x => f x t - f x s) A a = deriv (fun x => f x t - f x s) a := h3
    simp only
    linarith
  · intro h x y s t hxy hst hxs hys hxt _
    have hs : s ∈ T := hxs.2
    have ht : t ∈ T := hxt.2
    have hmono : MonotoneOn (fun x => f x t - f x s) A := by
      refine monotoneOn_of_deriv_nonneg hA (fun a ha =>
        ((hd a ha t ht).sub (hd a ha s hs)).continuousAt.continuousWithinAt) (fun a ha =>
        ((hd a (interior_subset ha) t ht).sub
          (hd a (interior_subset ha) s hs)).differentiableWithinAt) fun a ha => ?_
      rw [deriv_fun_sub (hd a (interior_subset ha) t ht) (hd a (interior_subset ha) s hs)]
      exact sub_nonneg.2 (h a (interior_subset ha) hs ht hst)
    exact hmono hxs.1 hys.1 hxy

/-- The strict criterion: if the derivative in `x` is strictly increasing in the parameter, the
function has strictly increasing differences. -/
theorem strictIncreasingDiffOn_of_deriv_param {τ : Type*} [Preorder τ] {f : ℝ → τ → ℝ}
    {A : Set ℝ} {T : Set τ} (hA : Convex ℝ A)
    (hd : ∀ a ∈ A, ∀ t ∈ T, DifferentiableAt ℝ (fun x => f x t) a)
    (h : ∀ a ∈ A, StrictMonoOn (fun t => deriv (fun x => f x t) a) T) :
    StrictIncreasingDiffOn f (A ×ˢ T) := by
  intro x y s t hxy hst hxs hys hxt _
  have hs : s ∈ T := hxs.2
  have ht : t ∈ T := hxt.2
  have hmono : StrictMonoOn (fun x => f x t - f x s) A := by
    refine strictMonoOn_of_deriv_pos hA (fun a ha =>
      ((hd a ha t ht).sub (hd a ha s hs)).continuousAt.continuousWithinAt) fun a ha => ?_
    rw [deriv_fun_sub (hd a (interior_subset ha) t ht) (hd a (interior_subset ha) s hs)]
    exact sub_pos.2 (h a (interior_subset ha) hs ht hst)
  exact hmono hxs.1 hys.1 hxy

/-- A function that is differentiable at the points of a convex set with nonempty interior is
increasing there exactly when its derivative is nonnegative. -/
theorem monotoneOn_iff_deriv_nonneg {g : ℝ → ℝ} {T : Set ℝ} (hT : Convex ℝ T)
    (hne : (interior T).Nonempty) (hd : ∀ t ∈ T, DifferentiableAt ℝ g t) :
    MonotoneOn g T ↔ ∀ t ∈ T, 0 ≤ deriv g t := by
  refine ⟨fun h t ht => ?_, fun h => monotoneOn_of_deriv_nonneg hT
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableWithinAt)
    fun t ht => h t (interior_subset ht)⟩
  rw [← (hd t ht).derivWithin (uniqueDiffOn_convex hT hne t ht)]
  exact h.derivWithin_nonneg

/-- The second-derivative criterion for functions `f x t` of two real variables. -/
theorem increasingDiffOn_iff_deriv2 {f : ℝ → ℝ → ℝ} {A T : Set ℝ} (hA : Convex ℝ A)
    (hAne : (interior A).Nonempty) (hT : Convex ℝ T) (hTne : (interior T).Nonempty)
    (hd : ∀ a ∈ A, ∀ t ∈ T, DifferentiableAt ℝ (fun x => f x t) a)
    (hd2 : ∀ a ∈ A, ∀ t ∈ T, DifferentiableAt ℝ (fun s => deriv (fun x => f x s) a) t) :
    IncreasingDiffOn f (A ×ˢ T) ↔
      ∀ a ∈ A, ∀ t ∈ T, 0 ≤ deriv (fun s => deriv (fun x => f x s) a) t := by
  rw [increasingDiffOn_iff_deriv_param hA hAne hd]
  exact forall₂_congr fun a ha => monotoneOn_iff_deriv_nonneg hT hTne (hd2 a ha)

/-- A positive mixed second derivative gives strictly increasing differences. -/
theorem strictIncreasingDiffOn_of_deriv2_pos {f : ℝ → ℝ → ℝ} {A T : Set ℝ} (hA : Convex ℝ A)
    (hT : Convex ℝ T) (hd : ∀ a ∈ A, ∀ t ∈ T, DifferentiableAt ℝ (fun x => f x t) a)
    (hd2 : ∀ a ∈ A, ∀ t ∈ T, DifferentiableAt ℝ (fun s => deriv (fun x => f x s) a) t)
    (h : ∀ a ∈ A, ∀ t ∈ T, 0 < deriv (fun s => deriv (fun x => f x s) a) t) :
    StrictIncreasingDiffOn f (A ×ˢ T) :=
  strictIncreasingDiffOn_of_deriv_param hA hd fun a ha => strictMonoOn_of_deriv_pos hT
    (fun t ht => (hd2 a ha t ht).continuousAt.continuousWithinAt)
    fun t ht => h a ha t (interior_subset ht)

/-! ### Partial derivatives -/

/-- The **partial derivative** of `f` with respect to coordinate `i` at `x`. -/
noncomputable def partialDeriv {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ) (i : ι)
    (x : ι → ℝ) : ℝ :=
  deriv (fun a => f (Function.update x i a)) (x i)

/-- Where `f` is differentiable, the partial derivative is the Fréchet derivative applied to the
unit vector. -/
theorem partialDeriv_eq_fderiv {ι : Type*} [Finite ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ} {i : ι}
    {x : ι → ℝ} (h : DifferentiableAt ℝ f x) :
    partialDeriv f i x = fderiv ℝ f x (Pi.single i 1) := by
  cases nonempty_fintype ι
  have h1 := hasDerivAt_update x i (x i)
  have h2 : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]; exact h.hasFDerivAt
  exact (h2.comp_hasDerivAt (x i) h1).deriv

/-- A differentiable function is differentiable in each coordinate. -/
theorem differentiableAt_update {ι : Type*} [Finite ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ} {i : ι}
    {x : ι → ℝ} (h : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun a => f (Function.update x i a)) (x i) := by
  cases nonempty_fintype ι
  have h2 : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]; exact h.hasFDerivAt
  exact (h2.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))).differentiableAt

/-- The partial derivative of the negative. -/
theorem partialDeriv_neg {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ) (i : ι) :
    partialDeriv (fun x => -f x) i = fun x => -partialDeriv f i x := by
  funext x
  exact deriv.fun_neg

/-- The partial derivative at a point where coordinate `i` is changed. -/
theorem partialDeriv_update {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ) (i : ι) (x : ι → ℝ)
    (a : ℝ) : partialDeriv f i (Function.update x i a) =
      deriv (fun c => f (Function.update x i c)) a := by
  simp [partialDeriv]

/-! ### The criteria for functions of several variables -/

/-- The first-derivative criterion on a box: `f` has increasing differences exactly when each
partial derivative is increasing in every other coordinate. -/
theorem claim_2_6_deriv_box {ι : Type*} [DecidableEq ι] {f : (ι → ℝ) → ℝ} {S : ι → Set ℝ}
    (hS : ∀ i, Convex ℝ (S i)) (hne : ∀ i, (interior (S i)).Nonempty)
    (hd : ∀ i, ∀ x ∈ Set.univ.pi S,
      DifferentiableAt ℝ (fun a => f (Function.update x i a)) (x i)) :
    IncreasingDiffPiOn f (Set.univ.pi S) ↔ ∀ ⦃i j : ι⦄, i ≠ j → ∀ x ∈ Set.univ.pi S,
      MonotoneOn (fun b => partialDeriv f i (Function.update x j b)) (S j) := by
  rw [increasingDiffPiOn_box_iff]
  refine forall₂_congr fun i j => forall_congr' fun hij => ?_
  have e : ∀ x : ι → ℝ, ∀ a b, partialDeriv f i (Function.update (Function.update x i a) j b) =
      deriv (fun c => f (Function.update (Function.update x i c) j b)) a := by
    intro x a b
    rw [Function.update_comm hij, partialDeriv_update]
    simp only [Function.update_comm hij]
  have hd' : ∀ x ∈ Set.univ.pi S, ∀ a ∈ S i, ∀ b ∈ S j,
      DifferentiableAt ℝ (fun c => f (Function.update (Function.update x i c) j b)) a := by
    intro x hx a ha b hb
    have := hd i _ (update_mem_box (update_mem_box hx hb) ha)
    simpa [Function.update_comm hij] using this
  constructor
  · intro h x hx
    have := (increasingDiffOn_iff_deriv_param (f := fun a b =>
      f (Function.update (Function.update x i a) j b)) (hS i) (hne i) (hd' x hx)).1
      (fun a a' b b' h1 h2 m1 m2 m3 _ => h x hx a m1.1 a' m2.1 h1 b m1.2 b' m3.2 h2)
      (x i) (hx i trivial)
    intro b hb b' hb' hbb
    have := this hb hb' hbb
    simp only [← e, Function.update_eq_self] at this
    exact this
  · intro h x hx a ha a' ha' haa b hb b' hb' hbb
    refine (increasingDiffOn_iff_deriv_param (f := fun a b =>
      f (Function.update (Function.update x i a) j b)) (T := S j) (hS i) (hne i) (hd' x hx)).2 ?_
      haa hbb ⟨ha, hb⟩ ⟨ha', hb⟩ ⟨ha, hb'⟩ ⟨ha', hb'⟩
    intro c hc b hb b' hb' hbb
    have := h _ (update_mem_box hx hc) hb hb' hbb
    simp only [e] at this
    exact this

/-- The second-derivative criterion on a box: `f` has increasing differences exactly when all the
mixed second partial derivatives are nonnegative. -/
theorem claim_2_6_deriv2_box {ι : Type*} [DecidableEq ι] {f : (ι → ℝ) → ℝ} {S : ι → Set ℝ}
    (hS : ∀ i, Convex ℝ (S i)) (hne : ∀ i, (interior (S i)).Nonempty)
    (hd : ∀ i, ∀ x ∈ Set.univ.pi S,
      DifferentiableAt ℝ (fun a => f (Function.update x i a)) (x i))
    (hd2 : ∀ ⦃i j⦄, i ≠ j → ∀ x ∈ Set.univ.pi S,
      DifferentiableAt ℝ (fun b => partialDeriv f i (Function.update x j b)) (x j)) :
    IncreasingDiffPiOn f (Set.univ.pi S) ↔ ∀ ⦃i j : ι⦄, i ≠ j → ∀ x ∈ Set.univ.pi S,
      0 ≤ partialDeriv (partialDeriv f i) j x := by
  rw [claim_2_6_deriv_box hS hne hd]
  refine forall₂_congr fun i j => forall_congr' fun hij => ?_
  have hd2' : ∀ x ∈ Set.univ.pi S, ∀ b ∈ S j,
      DifferentiableAt ℝ (fun b => partialDeriv f i (Function.update x j b)) b := by
    intro x hx b hb
    simpa using hd2 hij _ (update_mem_box hx hb)
  constructor
  · intro h x hx
    exact (monotoneOn_iff_deriv_nonneg (hS j) (hne j) (hd2' x hx)).1 (h x hx) (x j) (hx j trivial)
  · intro h x hx
    refine (monotoneOn_iff_deriv_nonneg (hS j) (hne j) (hd2' x hx)).2 fun b hb => ?_
    simpa [partialDeriv_update (partialDeriv f i) j x b] using h _ (update_mem_box hx hb)

/-- The second-derivative criterion on a box for decreasing differences. -/
theorem claim_2_6_deriv2_box_decreasing {ι : Type*} [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    {S : ι → Set ℝ} (hS : ∀ i, Convex ℝ (S i)) (hne : ∀ i, (interior (S i)).Nonempty)
    (hd : ∀ i, ∀ x ∈ Set.univ.pi S,
      DifferentiableAt ℝ (fun a => f (Function.update x i a)) (x i))
    (hd2 : ∀ ⦃i j⦄, i ≠ j → ∀ x ∈ Set.univ.pi S,
      DifferentiableAt ℝ (fun b => partialDeriv f i (Function.update x j b)) (x j)) :
    DecreasingDiffPiOn f (Set.univ.pi S) ↔ ∀ ⦃i j : ι⦄, i ≠ j → ∀ x ∈ Set.univ.pi S,
      partialDeriv (partialDeriv f i) j x ≤ 0 := by
  have := claim_2_6_deriv2_box (f := fun x => -f x) hS hne (fun i x hx => (hd i x hx).neg)
    (fun i j hij x hx => by
      rw [partialDeriv_neg]
      exact (hd2 hij x hx).neg)
  rw [DecreasingDiffPiOn, this]
  simp only [partialDeriv_neg, Left.nonneg_neg_iff]

/-- Positive mixed second partial derivatives on a box give strictly increasing differences. -/
theorem strictIncreasingDiffPiOn_of_deriv2_pos {ι : Type*} [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    {S : ι → Set ℝ} (hS : ∀ i, Convex ℝ (S i))
    (hd : ∀ i, ∀ x ∈ Set.univ.pi S,
      DifferentiableAt ℝ (fun a => f (Function.update x i a)) (x i))
    (hd2 : ∀ ⦃i j⦄, i ≠ j → ∀ x ∈ Set.univ.pi S,
      DifferentiableAt ℝ (fun b => partialDeriv f i (Function.update x j b)) (x j))
    (h : ∀ ⦃i j : ι⦄, i ≠ j → ∀ x ∈ Set.univ.pi S, 0 < partialDeriv (partialDeriv f i) j x) :
    StrictIncreasingDiffPiOn f (Set.univ.pi S) := by
  rw [strictIncreasingDiffPiOn_box_iff]
  intro i j hij x hx a ha a' ha' haa b hb b' hb' hbb
  have e : ∀ a b, deriv (fun c => f (Function.update (Function.update x i c) j b)) a =
      partialDeriv f i (Function.update (Function.update x i a) j b) := by
    intro a b
    rw [Function.update_comm hij, partialDeriv_update]
    simp only [Function.update_comm hij]
  refine strictIncreasingDiffOn_of_deriv_param (f := fun a b =>
      f (Function.update (Function.update x i a) j b)) (T := S j) (hS i) ?_ ?_
      haa hbb ⟨ha, hb⟩ ⟨ha', hb⟩ ⟨ha, hb'⟩ ⟨ha', hb'⟩
  · intro a ha b hb
    have := hd i _ (update_mem_box (update_mem_box hx hb) ha)
    simpa [Function.update_comm hij] using this
  · intro a ha
    simp only [e]
    have hxa := update_mem_box hx ha
    refine strictMonoOn_of_deriv_pos (hS j) (fun b hb => ?_) fun b hb => ?_
    · have := hd2 hij _ (update_mem_box hxa hb)
      simp only [Function.update_idem, Function.update_self] at this
      exact this.continuousAt.continuousWithinAt
    · rw [← partialDeriv_update (partialDeriv f i) j]
      exact h hij _ (update_mem_box hxa (interior_subset hb))

/-- **First-derivative criterion** (Topkis, p. 42): a differentiable function on `ℝⁿ` has
increasing differences if and only if `∂f/∂xᵢ` is increasing in `xⱼ` for all distinct `i`, `j`. -/
theorem claim_2_6_deriv {ι : Type*} [Finite ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hf : Differentiable ℝ f) : IncreasingDiffPiOn f Set.univ ↔ ∀ ⦃i j : ι⦄, i ≠ j → ∀ x,
      Monotone fun b => fderiv ℝ f (Function.update x j b) (Pi.single i 1) := by
  rw [← box_univ, claim_2_6_deriv_box (fun _ => convex_univ) (by simp)
    fun i x _ => differentiableAt_update (hf x)]
  simp [partialDeriv_eq_fderiv (hf _), monotoneOn_univ]

/-- A twice continuously differentiable function meets the hypotheses of the second-derivative
criteria. -/
theorem differentiableAt_partialDeriv {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    {x : ι → ℝ} (h : ContDiffAt ℝ 2 f x) (i : ι) : DifferentiableAt ℝ (partialDeriv f i) x := by
  have h1 : ∀ᶠ y in nhds x, DifferentiableAt ℝ f y := by
    filter_upwards [h.eventually (by simp)] with y hy
    exact hy.differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Pi.single i 1)) x :=
    ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const _)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [h1] with y hy
  exact partialDeriv_eq_fderiv hy

/-- **Second-derivative criterion** (Topkis, p. 42): a twice differentiable function on `ℝⁿ` has
increasing differences if and only if `∂²f/∂xᵢ∂xⱼ ≥ 0` for all distinct `i`, `j`. Differentiability
of the derivative is enough; it need not be continuous. -/
theorem claim_2_6_deriv2 {ι : Type*} [Finite ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (hf2 : Differentiable ℝ (fderiv ℝ f)) :
    IncreasingDiffPiOn f Set.univ ↔ ∀ ⦃i j : ι⦄, i ≠ j → ∀ x,
      0 ≤ partialDeriv (partialDeriv f i) j x := by
  cases nonempty_fintype ι
  have h : ∀ i, Differentiable ℝ (partialDeriv f i) := by
    intro i
    have : partialDeriv f i = fun y => fderiv ℝ f y (Pi.single i 1) :=
      funext fun y => partialDeriv_eq_fderiv (hf y)
    rw [this]
    exact hf2.clm_apply (differentiable_const _)
  rw [← box_univ, claim_2_6_deriv2_box (fun _ => convex_univ) (by simp)
    (fun i x _ => differentiableAt_update (hf x)) fun i j _ x _ => differentiableAt_update (h i x)]
  simp

/-- The second-derivative criterion for supermodular functions on a box in `ℝⁿ` (Topkis, p. 44):
a condition on the mixed second partial derivatives. -/
theorem claim_2_6_supermodular_deriv2 {ι : Type*} [Finite ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    {S : ι → Set ℝ} (hS : ∀ i, Convex ℝ (S i)) (hne : ∀ i, (interior (S i)).Nonempty)
    (hd : ∀ i, ∀ x ∈ Set.univ.pi S,
      DifferentiableAt ℝ (fun a => f (Function.update x i a)) (x i))
    (hd2 : ∀ ⦃i j⦄, i ≠ j → ∀ x ∈ Set.univ.pi S,
      DifferentiableAt ℝ (fun b => partialDeriv f i (Function.update x j b)) (x j)) :
    SupermodularOn f (Set.univ.pi S) ↔ ∀ ⦃i j : ι⦄, i ≠ j → ∀ x ∈ Set.univ.pi S,
      0 ≤ partialDeriv (partialDeriv f i) j x :=
  corollary_2_6_1_box.trans (claim_2_6_deriv2_box hS hne hd hd2)

/-- The second-derivative criterion for submodular functions on a box in `ℝⁿ`. -/
theorem claim_2_6_submodular_deriv2 {ι : Type*} [Finite ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    {S : ι → Set ℝ} (hS : ∀ i, Convex ℝ (S i)) (hne : ∀ i, (interior (S i)).Nonempty)
    (hd : ∀ i, ∀ x ∈ Set.univ.pi S,
      DifferentiableAt ℝ (fun a => f (Function.update x i a)) (x i))
    (hd2 : ∀ ⦃i j⦄, i ≠ j → ∀ x ∈ Set.univ.pi S,
      DifferentiableAt ℝ (fun b => partialDeriv f i (Function.update x j b)) (x j)) :
    SubmodularOn f (Set.univ.pi S) ↔ ∀ ⦃i j : ι⦄, i ≠ j → ∀ x ∈ Set.univ.pi S,
      partialDeriv (partialDeriv f i) j x ≤ 0 :=
  corollary_2_6_1_box_submodular.trans (claim_2_6_deriv2_box_decreasing hS hne hd hd2)

/-! ### Derivatives in the interior only -/

/-- If `f` is continuous on a box and has increasing differences on the interior of the box, then it
has increasing differences on the whole box. -/
theorem increasingDiffPiOn_of_interior {ι : Type*} [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    {S : ι → Set ℝ} (hS : ∀ i, Convex ℝ (S i)) (hne : ∀ i, (interior (S i)).Nonempty)
    (hf : ContinuousOn f (Set.univ.pi S))
    (h : IncreasingDiffPiOn f (Set.univ.pi fun i => interior (S i))) :
    IncreasingDiffPiOn f (Set.univ.pi S) := by
  choose c hc using hne
  rw [increasingDiffPiOn_box_iff] at h ⊢
  intro i j hij z hz a ha a' ha' haa b hb b' hb' hbb
  -- move every point a little towards `c`
  set m : ℝ → ι → ℝ → ℝ := fun ε k w => (1 - ε) * w + ε * c k with hm
  have hmem : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ k, ∀ w ∈ S k, m ε k w ∈ interior (S k) := by
    intro ε hε k w hw
    have := (hS k).combo_self_interior_mem_interior hw (hc k) (a := 1 - ε) (b := ε)
      (by linarith [hε.2]) hε.1 (by ring)
    simpa [hm] using this
  have hmono : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ k, ∀ v w, v ≤ w → m ε k v ≤ m ε k w := by
    intro ε hε k v w hvw
    have := mul_le_mul_of_nonneg_left hvw (by linarith [hε.2] : (0 : ℝ) ≤ 1 - ε)
    simp only [hm]
    linarith
  have hup : ∀ ε, ∀ p q, (fun k => m ε k (Function.update (Function.update z i p) j q k)) =
      Function.update (Function.update (fun k => m ε k (z k)) i (m ε i p)) j (m ε j q) := by
    intro ε p q
    funext k
    by_cases hkj : k = j
    · subst hkj; simp
    · by_cases hki : k = i
      · subst hki; simp [hkj]
      · simp [hkj, hki]
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT one_pos
  have hlim : ∀ w ∈ Set.univ.pi S, Filter.Tendsto (fun ε => f fun k => m ε k (w k))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (f w)) := by
    intro w hw
    refine (hf w hw).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have hcont : Continuous fun ε : ℝ => fun k => m ε k (w k) := by
        refine continuous_pi fun k => ?_
        simp only [hm]
        fun_prop
      have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa [hm] using this
    · filter_upwards [hev] with ε hε k _
      exact interior_subset (hmem ε hε k _ (hw k trivial))
  have p1 := update_mem_box (update_mem_box hz ha) hb
  have p2 := update_mem_box (update_mem_box hz ha) hb'
  have p3 := update_mem_box (update_mem_box hz ha') hb
  have p4 := update_mem_box (update_mem_box hz ha') hb'
  refine le_of_tendsto_of_tendsto ((hlim _ p2).sub (hlim _ p1)) ((hlim _ p4).sub (hlim _ p3)) ?_
  filter_upwards [hev] with ε hε
  simp only [hup]
  exact h hij _ (fun k _ => hmem ε hε k _ (hz k trivial)) _ (hmem ε hε i a ha) _
    (hmem ε hε i a' ha') (hmono ε hε i _ _ haa) _ (hmem ε hε j b hb) _ (hmem ε hε j b' hb')
    (hmono ε hε j _ _ hbb)

/-- The second-derivative criterion with the derivatives only in the interior: `f` is continuous on
the box and has the partial derivatives at interior points. -/
theorem claim_2_6_deriv2_interior {ι : Type*} [DecidableEq ι] {f : (ι → ℝ) → ℝ} {S : ι → Set ℝ}
    (hS : ∀ i, Convex ℝ (S i)) (hne : ∀ i, (interior (S i)).Nonempty)
    (hf : ContinuousOn f (Set.univ.pi S))
    (hd : ∀ i, ∀ x ∈ Set.univ.pi fun i => interior (S i),
      DifferentiableAt ℝ (fun a => f (Function.update x i a)) (x i))
    (hd2 : ∀ ⦃i j⦄, i ≠ j → ∀ x ∈ Set.univ.pi fun i => interior (S i),
      DifferentiableAt ℝ (fun b => partialDeriv f i (Function.update x j b)) (x j)) :
    IncreasingDiffPiOn f (Set.univ.pi S) ↔ ∀ ⦃i j : ι⦄, i ≠ j →
      ∀ x ∈ Set.univ.pi fun i => interior (S i), 0 ≤ partialDeriv (partialDeriv f i) j x := by
  rw [← claim_2_6_deriv2_box (fun i => (hS i).interior) (by simpa using hne) hd hd2]
  exact ⟨fun h => h.mono (Set.pi_mono fun _ _ => interior_subset),
    increasingDiffPiOn_of_interior hS hne hf⟩

end Topkis.SupermodularFunctions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Supermodular functions of a linear form

Topkis, *Supermodularity and Complementarity*, pp. 48 and 50-53: affine functions, Lemma 2.6.2 on
the function `g (∑ aᵢ xᵢ)`, the discussion before it, superadditive and additive functions, and
Example 2.6.4 (a discontinuous additive function).

* Lemma 2.6.2 is proved with weaker sign conditions: part (a) for `aᵢ ≥ 0`, parts (c), (d), (e) when
  two (three) of the coefficients have the stated signs. The printed parts are special cases, and
  this form gives the necessary and sufficient conditions announced on p. 50.
* `convexOn_of_midpoint` is the step "by continuity in the interior" of the book's proof: `g` may
  jump at an endpoint of its domain.
-/

namespace Topkis.SupermodularFunctions

/-! ### Convexity on the line -/

/-- For a convex function on the line the increment over a step of given length is increasing. -/
theorem convexOn_increment {φ : ℝ → ℝ} {Z : Set ℝ} (h : ConvexOn ℝ Z φ) {p q d : ℝ} (hp : p ∈ Z)
    (hq : q + d ∈ Z) (hpq : p ≤ q) (hd : 0 ≤ d) : φ (p + d) - φ p ≤ φ (q + d) - φ q := by
  rcases hpq.eq_or_lt with rfl | hpq
  · exact le_rfl
  have hL : 0 < q + d - p := by linarith
  have h1 := h.2 hp hq (show 0 ≤ (q - p) / (q + d - p) from div_nonneg (by linarith) hL.le)
    (show 0 ≤ d / (q + d - p) from div_nonneg hd hL.le) (by field_simp; ring)
  have h2 := h.2 hp hq (show 0 ≤ d / (q + d - p) from div_nonneg hd hL.le)
    (show 0 ≤ (q - p) / (q + d - p) from div_nonneg (by linarith) hL.le) (by field_simp; ring)
  simp only [smul_eq_mul] at h1 h2
  have e1 : (q - p) / (q + d - p) * p + d / (q + d - p) * (q + d) = p + d := by field_simp; ring
  have e2 : d / (q + d - p) * p + (q - p) / (q + d - p) * (q + d) = q := by field_simp; ring
  rw [e1] at h1
  rw [e2] at h2
  have e3 : (q - p) / (q + d - p) + d / (q + d - p) = 1 := by field_simp; ring
  have e4 : ((q - p) / (q + d - p) * φ p + d / (q + d - p) * φ (q + d)) +
      (d / (q + d - p) * φ p + (q - p) / (q + d - p) * φ (q + d)) = φ p + φ (q + d) := by
    linear_combination (φ p + φ (q + d)) * e3
  linarith

/-- A function on a convex set of real numbers that is midpoint convex, and continuous in the
interior, is convex. No continuity is assumed at the endpoints. -/
theorem convexOn_of_midpoint {g : ℝ → ℝ} {Y : Set ℝ} (hY : Convex ℝ Y)
    (hg : ContinuousOn g (interior Y))
    (hmid : ∀ y ∈ Y, ∀ z ∈ Y, y < z → 2 * g ((y + z) / 2) ≤ g y + g z) : ConvexOn ℝ Y g := by
  refine LinearOrder.convexOn_of_lt hY fun y hy z hz hyz a b ha hb hab => ?_
  -- the excess of `g` over the chord, as a function of the weight `t` of `z`
  set γ : ℝ → ℝ := fun t => (1 - t) * y + t * z with hγ
  set h : ℝ → ℝ := fun t => g (γ t) - ((1 - t) * g y + t * g z) with hh
  have hγmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Y := fun t ht => by
    have := hY hy hz (a := 1 - t) (b := t) (by linarith [ht.2]) ht.1 (by ring)
    simpa [hγ] using this
  set C : Set ℝ := {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ h t ≤ 0} with hC
  have h0 : (0 : ℝ) ∈ C := ⟨by simp, by simp [hh, hγ]⟩
  have h1 : (1 : ℝ) ∈ C := ⟨by simp, by simp [hh, hγ]⟩
  have hclosed : IsClosed C := by
    refine isClosed_of_closure_subset fun t ht => ?_
    have htI : t ∈ Set.Icc (0 : ℝ) 1 :=
      closure_minimal (fun s hs => hs.1) isClosed_Icc ht
    rcases htI.1.eq_or_lt with rfl | h0t
    · exact h0
    rcases htI.2.eq_or_lt with rfl | ht1
    · exact h1
    refine ⟨htI, not_lt.1 fun hpos => ?_⟩
    have hint : γ t ∈ interior Y := by
      refine interior_maximal (fun w hw => ?_) isOpen_Ioo
        (show γ t ∈ Set.Ioo y z from ⟨?_, ?_⟩)
      · exact hY.ordConnected.out hy hz ⟨hw.1.le, hw.2.le⟩
      · have := mul_pos h0t (sub_pos.2 hyz)
        simp only [hγ]; linarith
      · have := mul_pos (sub_pos.2 ht1) (sub_pos.2 hyz)
        simp only [hγ]; linarith
    have hγc : Continuous γ := by simp only [hγ]; fun_prop
    have hcont : ContinuousAt h t := by
      have a1 : ContinuousAt (fun s => g (γ s)) t :=
        ContinuousAt.comp (hg.continuousAt (isOpen_interior.mem_nhds hint)) hγc.continuousAt
      exact a1.sub (by fun_prop)
    obtain ⟨s, hsC, hs⟩ := ((mem_closure_iff_frequently.1 ht).and_eventually
      (hcont.eventually (lt_mem_nhds hpos))).exists
    exact absurd hsC.2 (not_le.2 hs)
  have hmidC : ∀ s ∈ C, ∀ t ∈ C, s < t → (s + t) / 2 ∈ C := by
    intro s hs t ht hst
    refine ⟨⟨by linarith [hs.1.1, ht.1.1], by linarith [hs.1.2, ht.1.2]⟩, ?_⟩
    have e : γ ((s + t) / 2) = (γ s + γ t) / 2 := by simp only [hγ]; ring
    have hlt : γ s < γ t := by
      have := mul_pos (sub_pos.2 hst) (sub_pos.2 hyz)
      simp only [hγ]; linarith
    have := hmid _ (hγmem s hs.1) _ (hγmem t ht.1) hlt
    have a1 := hs.2
    have a2 := ht.2
    simp only [hh] at a1 a2 ⊢
    rw [e]
    linarith
  have hbC : b ∈ C := by
    by_contra hbC
    have hbI : 0 ≤ b ∧ b ≤ 1 := ⟨hb.le, by linarith⟩
    have k1 : sSup (C ∩ Set.Iic b) ∈ C ∩ Set.Iic b :=
      (hclosed.inter isClosed_Iic).csSup_mem ⟨0, h0, hbI.1⟩ ⟨b, fun s hs => hs.2⟩
    have k2 : sInf (C ∩ Set.Ici b) ∈ C ∩ Set.Ici b :=
      (hclosed.inter isClosed_Ici).csInf_mem ⟨1, h1, hbI.2⟩ ⟨b, fun s hs => hs.2⟩
    set s := sSup (C ∩ Set.Iic b)
    set t := sInf (C ∩ Set.Ici b)
    have hs : s < b := lt_of_le_of_ne k1.2 fun e => hbC (e ▸ k1.1)
    have ht : b < t := lt_of_le_of_ne k2.2 fun e => hbC (e ▸ k2.1)
    have hm := hmidC s k1.1 t k2.1 (hs.trans ht)
    rcases le_total ((s + t) / 2) b with hle | hle
    · have : (s + t) / 2 ≤ s := le_csSup ⟨b, fun s hs => hs.2⟩ ⟨hm, hle⟩
      linarith
    · have : t ≤ (s + t) / 2 := csInf_le ⟨b, fun s hs => hs.2⟩ ⟨hm, hle⟩
      linarith
  have := hbC.2
  simp only [hh, hγ, show 1 - b = a by linarith] at this
  simp only [smul_eq_mul]
  linarith

/-- A function on a set of real numbers is **affine** there: a linear function plus a constant
(Topkis, p. 48). -/
def IsAffineOn (g : ℝ → ℝ) (Y : Set ℝ) : Prop := ∃ c d : ℝ, ∀ y ∈ Y, g y = c * y + d

/-- A function that is both convex and concave on a set of real numbers is affine there. -/
theorem isAffineOn_of_convexOn_concaveOn {g : ℝ → ℝ} {Y : Set ℝ} (h1 : ConvexOn ℝ Y g)
    (h2 : ConcaveOn ℝ Y g) : IsAffineOn g Y := by
  have key : ∀ p ∈ Y, ∀ q, ∀ r ∈ Y, p ≤ q → q ≤ r →
      (r - p) * g q = (r - q) * g p + (q - p) * g r := by
    intro p hp q r hr hpq hqr
    rcases (hpq.trans hqr).eq_or_lt with rfl | hpr
    · obtain rfl := le_antisymm hpq hqr
      ring
    have hL : 0 < r - p := sub_pos.2 hpr
    have a1 := h1.2 hp hr (show 0 ≤ (r - q) / (r - p) from div_nonneg (by linarith) hL.le)
      (show 0 ≤ (q - p) / (r - p) from div_nonneg (by linarith) hL.le) (by field_simp; ring)
    have a2 := h2.2 hp hr (show 0 ≤ (r - q) / (r - p) from div_nonneg (by linarith) hL.le)
      (show 0 ≤ (q - p) / (r - p) from div_nonneg (by linarith) hL.le) (by field_simp; ring)
    have e : (r - q) / (r - p) * p + (q - p) / (r - p) * r = q := by field_simp; ring
    simp only [smul_eq_mul, e] at a1 a2
    have := le_antisymm a1 a2
    rw [this]
    field_simp
  by_cases hsub : Y.Subsingleton
  · rcases Y.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
    · exact ⟨0, 0, fun _ h => h.elim⟩
    · exact ⟨0, g y₀, fun y hy => by rw [hsub hy hy₀]; ring⟩
  obtain ⟨u, hu, v, hv, huv⟩ := Set.not_subsingleton_iff.1 hsub |>.exists_lt
  have hL : v - u ≠ 0 := (sub_pos.2 huv).ne'
  refine ⟨(g v - g u) / (v - u), g u - (g v - g u) / (v - u) * u, fun y hy => ?_⟩
  field_simp
  rcases le_total y u with h | h
  · have := key y hy u v hv h huv.le
    linarith
  rcases le_total y v with h' | h'
  · have := key u hu y v hv h h'
    linarith
  · have := key u hu v y hy huv.le h'
    linarith

/-- A function is both concave and convex on a real vector space, such as `ℝⁿ`, if and only if it is
affine: the sum of a linear function and a constant (Topkis, p. 48, text). -/
theorem claim_2_6_affine_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ} :
    (ConcaveOn ℝ Set.univ f ∧ ConvexOn ℝ Set.univ f) ↔
      ∃ (l : E →ₗ[ℝ] ℝ) (c : ℝ), ∀ x, f x = l x + c := by
  constructor
  · rintro ⟨h1, h2⟩
    have h : ∀ x y : E, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        f (a • x + b • y) = a * f x + b * f y := fun x y a b ha hb hab =>
      le_antisymm (h2.2 trivial trivial ha hb hab) (h1.2 trivial trivial ha hb hab)
    set k : E → ℝ := fun x => f x - f 0 with hk
    have k1 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x, k (t • x) = t * k x := by
      intro t h0 h1 x
      have := h x 0 t (1 - t) h0 (by linarith) (by ring)
      rw [smul_zero, add_zero] at this
      simp only [hk, this]
      ring
    have k2 : ∀ t : ℝ, 0 ≤ t → ∀ x, k (t • x) = t * k x := by
      intro t h0 x
      rcases le_total t 1 with h1 | h1
      · exact k1 t h0 h1 x
      · have ht : 0 < t := by linarith
        have := k1 t⁻¹ (inv_nonneg.2 h0) (inv_le_one_of_one_le₀ h1) (t • x)
        rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this
        rw [this, mul_inv_cancel_left₀ ht.ne']
    have k3 : ∀ x y, k (x + y) = k x + k y := by
      intro x y
      have a1 := h x y (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      have a2 := k1 (1 / 2) (by norm_num) (by norm_num) (x + y)
      rw [smul_add] at a2
      simp only [hk] at a2 ⊢
      linarith
    have k4 : ∀ x, k (-x) = -k x := by
      intro x
      have := k3 x (-x)
      rw [add_neg_cancel] at this
      have h0 : k 0 = 0 := by simp [hk]
      linarith
    have k5 : ∀ (t : ℝ) x, k (t • x) = t * k x := by
      intro t x
      rcases le_total 0 t with h0 | h0
      · exact k2 t h0 x
      · have := k2 (-t) (by linarith) x
        rw [neg_smul, k4] at this
        linarith
    exact ⟨{ toFun := k, map_add' := k3, map_smul' := fun t x => k5 t x }, f 0,
      fun x => by simp [hk]⟩
  · rintro ⟨l, c, h⟩
    refine ⟨⟨convex_univ, fun x _ y _ a b _ _ hab => ?_⟩,
      ⟨convex_univ, fun x _ y _ a b _ _ hab => ?_⟩⟩ <;>
    · simp only [h, map_add, map_smul, smul_eq_mul]
      have : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      linarith

/-! ### Lemma 2.6.2 -/

/-- **Lemma 2.6.2(a)** (Topkis, p. 50): a convex function of a linear form with nonnegative
coefficients is supermodular, on every sublattice on which the linear form takes values in the
domain of `g`. The book has positive coefficients. -/
theorem lemma_2_6_2_a {ι : Type*} [Fintype ι] {a : ι → ℝ} {g : ℝ → ℝ} {X : Set (ι → ℝ)}
    {Y : Set ℝ} (hX : IsSublattice X) (hXY : ∀ x ∈ X, ∑ i, a i * x i ∈ Y) (ha : ∀ i, 0 ≤ a i)
    (hg : ConvexOn ℝ Y g) : SupermodularOn (fun x => g (∑ i, a i * x i)) X := by
  intro x hx y hy
  have hv := valuationOn_iff.1 (valuationOn_linear a X) hx hy
  have h1 : ∑ i, a i * (x ⊓ y) i ≤ ∑ i, a i * y i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left inf_le_right (ha i)
  have h2 : ∑ i, a i * (x ⊓ y) i ≤ ∑ i, a i * x i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left inf_le_left (ha i)
  have e : ∑ i, a i * y i + (∑ i, a i * x i - ∑ i, a i * (x ⊓ y) i) =
      ∑ i, a i * (x ⊔ y) i := by linarith
  have := convexOn_increment hg (d := ∑ i, a i * x i - ∑ i, a i * (x ⊓ y) i)
    (hXY _ (hX.infClosed hx hy)) (by rw [e]; exact hXY _ (hX.supClosed hx hy)) h1 (by linarith)
  rw [e, add_sub_cancel] at this
  simp only
  linarith

/-- Lemma 2.6.2(a) for nonpositive coefficients (Topkis, p. 50, text). -/
theorem lemma_2_6_2_a_nonpos {ι : Type*} [Fintype ι] {a : ι → ℝ} {g : ℝ → ℝ} {X : Set (ι → ℝ)}
    {Y : Set ℝ} (hX : IsSublattice X) (hXY : ∀ x ∈ X, ∑ i, a i * x i ∈ Y) (ha : ∀ i, a i ≤ 0)
    (hg : ConvexOn ℝ Y g) : SupermodularOn (fun x => g (∑ i, a i * x i)) X := by
  intro x hx y hy
  have hv := valuationOn_iff.1 (valuationOn_linear a X) hx hy
  have h1 : ∑ i, a i * (x ⊔ y) i ≤ ∑ i, a i * y i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonpos_left le_sup_right (ha i)
  have h2 : ∑ i, a i * (x ⊔ y) i ≤ ∑ i, a i * x i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonpos_left le_sup_left (ha i)
  have e : ∑ i, a i * y i + (∑ i, a i * x i - ∑ i, a i * (x ⊔ y) i) =
      ∑ i, a i * (x ⊓ y) i := by linarith
  have := convexOn_increment hg (d := ∑ i, a i * x i - ∑ i, a i * (x ⊔ y) i)
    (hXY _ (hX.supClosed hx hy)) (by rw [e]; exact hXY _ (hX.infClosed hx hy)) h1 (by linarith)
  rw [e, add_sub_cancel] at this
  simp only
  linarith

/-- Lemma 2.6.2(a) for concave functions: a concave function of a linear form with nonnegative
coefficients is submodular. -/
theorem lemma_2_6_2_a_concave {ι : Type*} [Fintype ι] {a : ι → ℝ} {g : ℝ → ℝ} {X : Set (ι → ℝ)}
    {Y : Set ℝ} (hX : IsSublattice X) (hXY : ∀ x ∈ X, ∑ i, a i * x i ∈ Y) (ha : ∀ i, 0 ≤ a i)
    (hg : ConcaveOn ℝ Y g) : SubmodularOn (fun x => g (∑ i, a i * x i)) X :=
  lemma_2_6_2_a (g := fun y => -g y) hX hXY ha hg.neg

/-- Lemma 2.6.2(b) for a linear form in which exactly two coefficients of opposite sign may be
nonzero (Topkis, p. 50, text): if `g` is concave, the composition is supermodular. The set `X` need
not be a sublattice here. -/
theorem lemma_2_6_2_b_general {ι : Type*} [Fintype ι] {a : ι → ℝ} {g : ℝ → ℝ} {X : Set (ι → ℝ)}
    {Y : Set ℝ} (hXY : ∀ x ∈ X, ∑ i, a i * x i ∈ Y) {i j : ι} (hij : i ≠ j)
    (hi : 0 ≤ a i) (hj : a j ≤ 0) (h0 : ∀ k, k ≠ i → k ≠ j → a k = 0) (hg : ConcaveOn ℝ Y g) :
    SupermodularOn (fun x => g (∑ i, a i * x i)) X := by
  classical
  have hsum : ∀ x : ι → ℝ, ∑ k, a k * x k = a i * x i + a j * x j := by
    intro x
    rw [← Finset.sum_pair (f := fun k => a k * x k) hij]
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [h0 k hk.1 hk.2, zero_mul]
  simp only [hsum] at hXY ⊢
  -- the case in which `x` is lower in coordinate `i` and higher in coordinate `j`
  have key : ∀ x ∈ X, ∀ y ∈ X, x i ≤ y i → y j ≤ x j →
      g (a i * x i + a j * x j) + g (a i * y i + a j * y j) ≤
        g (a i * y i + a j * x j) + g (a i * x i + a j * y j) := by
    intro x hx y hy h1 h2
    have d1 : 0 ≤ a i * (y i - x i) := mul_nonneg hi (by linarith)
    have d2 : 0 ≤ a j * (y j - x j) := mul_nonneg_of_nonpos_of_nonpos hj (by linarith)
    have := convexOn_increment hg.neg (p := a i * x i + a j * x j) (q := a i * x i + a j * y j)
      (d := a i * (y i - x i)) (hXY x hx) (by
        have := hXY y hy
        rwa [show a i * x i + a j * y j + a i * (y i - x i) = a i * y i + a j * y j by ring])
      (by linarith) d1
    rw [show a i * x i + a j * y j + a i * (y i - x i) = a i * y i + a j * y j by ring,
      show a i * x i + a j * x j + a i * (y i - x i) = a i * y i + a j * x j by ring] at this
    simp only [Pi.neg_apply] at this
    linarith
  intro x hx y hy
  simp only [Pi.sup_apply, Pi.inf_apply]
  rcases le_total (x i) (y i) with h1 | h1 <;> rcases le_total (x j) (y j) with h2 | h2
  · rw [sup_eq_right.2 h1, sup_eq_right.2 h2, inf_eq_left.2 h1, inf_eq_left.2 h2, add_comm]
  · rw [sup_eq_right.2 h1, sup_eq_left.2 h2, inf_eq_left.2 h1, inf_eq_right.2 h2]
    exact key x hx y hy h1 h2
  · rw [sup_eq_left.2 h1, sup_eq_right.2 h2, inf_eq_right.2 h1, inf_eq_left.2 h2, add_comm]
    exact key y hy x hx h1 h2
  · rw [sup_eq_left.2 h1, sup_eq_left.2 h2, inf_eq_right.2 h1, inf_eq_right.2 h2]

/-- **Lemma 2.6.2(b)** (Topkis, p. 50): for `n = 2`, `a₁ > 0`, `a₂ < 0` and `g` concave, the
function `g (a₁ x₁ + a₂ x₂)` is supermodular. -/
theorem lemma_2_6_2_b {a : Fin 2 → ℝ} {g : ℝ → ℝ} {X : Set (Fin 2 → ℝ)} {Y : Set ℝ}
    (hXY : ∀ x ∈ X, ∑ i, a i * x i ∈ Y) (h0 : 0 < a 0) (h1 : a 1 < 0)
    (hg : ConcaveOn ℝ Y g) : SupermodularOn (fun x => g (∑ i, a i * x i)) X :=
  lemma_2_6_2_b_general hXY (i := 0) (j := 1) (by simp) h0.le h1.le
    (fun k h h' => by omega) hg

/-- The inequality behind the necessity parts of Lemma 2.6.2: raise two different coordinates of a
point of an increasing set. -/
theorem linearForm_two_steps {ι : Type*} [Fintype ι] {a : ι → ℝ} {g : ℝ → ℝ} {X : Set (ι → ℝ)}
    (hX : IsUpperSet X) (hf : SupermodularOn (fun x => g (∑ i, a i * x i)) X) {i j : ι}
    (hij : i ≠ j) {x : ι → ℝ} (hx : x ∈ X) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    g (∑ k, a k * x k + a i * ε) + g (∑ k, a k * x k + a j * δ) ≤
      g (∑ k, a k * x k + a i * ε + a j * δ) + g (∑ k, a k * x k) := by
  classical
  have hs : ∀ (y : ι → ℝ) (k : ι) (c : ℝ),
      ∑ l, a l * (y + Pi.single k c : ι → ℝ) l = ∑ l, a l * y l + a k * c := by
    intro y k c
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single k (fun l _ hl => by simp [hl]) (by simp)]
    simp
  have h1 : x ≤ x + Pi.single i ε := le_add_of_nonneg_right (Pi.single_nonneg.2 hε)
  have h2 : x ≤ x + Pi.single j δ := le_add_of_nonneg_right (Pi.single_nonneg.2 hδ)
  have := hf (hX h1 hx) (hX h2 hx)
  have e1 : (x + Pi.single i ε) ⊔ (x + Pi.single j δ) = x + Pi.single i ε + Pi.single j δ := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [hij, hε]
    · by_cases hkj : k = j
      · subst hkj; simp [hki, hδ]
      · simp [hki, hkj]
  have e2 : (x + Pi.single i ε) ⊓ (x + Pi.single j δ) = x := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [hij, hε]
    · by_cases hkj : k = j
      · subst hkj; simp [hki, hδ]
      · simp [hki, hkj]
  simp only [e1, e2, hs] at this
  exact this

/-- **Lemma 2.6.2(c)** with two positive coefficients, the others being arbitrary: on an increasing
set, if `g (∑ aᵢ xᵢ)` is supermodular then `g` is convex. -/
theorem lemma_2_6_2_c_general {ι : Type*} [Fintype ι] {a : ι → ℝ} {g : ℝ → ℝ} {X : Set (ι → ℝ)}
    {Y : Set ℝ} (hY : Convex ℝ Y) (hX : IsUpperSet X)
    (hXY : Y = (fun x : ι → ℝ => ∑ i, a i * x i) '' X) (hg : ContinuousOn g (interior Y)) {i j : ι}
    (hij : i ≠ j) (hi : 0 < a i) (hj : 0 < a j)
    (hf : SupermodularOn (fun x => g (∑ i, a i * x i)) X) : ConvexOn ℝ Y g := by
  refine convexOn_of_midpoint hY hg fun y hy z hz hyz => ?_
  rw [hXY] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  simp only at hyz ⊢
  set s := ∑ k, a k * x k
  have := linearForm_two_steps hX hf hij hx (ε := (z - s) / (2 * a i)) (δ := (z - s) / (2 * a j))
    (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith))
  rw [show a i * ((z - s) / (2 * a i)) = (z - s) / 2 by field_simp,
    show a j * ((z - s) / (2 * a j)) = (z - s) / 2 by field_simp] at this
  have e1 : s + (z - s) / 2 = (s + z) / 2 := by ring
  have e2 : s + (z - s) / 2 + (z - s) / 2 = z := by ring
  change g (s + (z - s) / 2) + g (s + (z - s) / 2) ≤ g (s + (z - s) / 2 + (z - s) / 2) + g s
    at this
  rw [e2, e1] at this
  linarith

/-- Lemma 2.6.2(c) with two negative coefficients (Topkis, p. 50, text). -/
theorem lemma_2_6_2_c_neg {ι : Type*} [Fintype ι] {a : ι → ℝ} {g : ℝ → ℝ} {X : Set (ι → ℝ)}
    {Y : Set ℝ} (hY : Convex ℝ Y) (hX : IsUpperSet X)
    (hXY : Y = (fun x : ι → ℝ => ∑ i, a i * x i) '' X) (hg : ContinuousOn g (interior Y)) {i j : ι}
    (hij : i ≠ j) (hi : a i < 0) (hj : a j < 0)
    (hf : SupermodularOn (fun x => g (∑ i, a i * x i)) X) : ConvexOn ℝ Y g := by
  refine convexOn_of_midpoint hY hg fun y hy z hz hyz => ?_
  rw [hXY] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  simp only at hyz ⊢
  set s := ∑ k, a k * x k
  have := linearForm_two_steps hX hf hij hx (ε := (y - s) / (2 * a i)) (δ := (y - s) / (2 * a j))
    (div_nonneg_of_nonpos (by linarith) (by linarith))
    (div_nonneg_of_nonpos (by linarith) (by linarith))
  rw [show a i * ((y - s) / (2 * a i)) = (y - s) / 2 by field_simp [hi.ne],
    show a j * ((y - s) / (2 * a j)) = (y - s) / 2 by field_simp [hj.ne]] at this
  have e1 : s + (y - s) / 2 = (y + s) / 2 := by ring
  have e2 : s + (y - s) / 2 + (y - s) / 2 = y := by ring
  change g (s + (y - s) / 2) + g (s + (y - s) / 2) ≤ g (s + (y - s) / 2 + (y - s) / 2) + g s
    at this
  rw [e2, e1] at this
  linarith

/-- **Lemma 2.6.2(d)** with one positive and one negative coefficient, the others being arbitrary:
on an increasing set, if `g (∑ aᵢ xᵢ)` is supermodular then `g` is concave. -/
theorem lemma_2_6_2_d_general {ι : Type*} [Fintype ι] {a : ι → ℝ} {g : ℝ → ℝ} {X : Set (ι → ℝ)}
    {Y : Set ℝ} (hY : Convex ℝ Y) (hX : IsUpperSet X)
    (hXY : Y = (fun x : ι → ℝ => ∑ i, a i * x i) '' X) (hg : ContinuousOn g (interior Y)) {i j : ι}
    (hi : 0 < a i) (hj : a j < 0)
    (hf : SupermodularOn (fun x => g (∑ i, a i * x i)) X) : ConcaveOn ℝ Y g := by
  have hij : i ≠ j := fun e => by rw [e] at hi; linarith
  refine neg_convexOn_iff.1 (convexOn_of_midpoint hY hg.neg fun y hy z hz hyz => ?_)
  have hm : (y + z) / 2 ∈ Y := by
    have := hY hy hz (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul] at this
    rwa [show 1 / 2 * y + 1 / 2 * z = (y + z) / 2 by ring] at this
  rw [hXY] at hm
  obtain ⟨x, hx, hs⟩ := hm
  simp only at hs
  have := linearForm_two_steps hX hf hij hx (ε := (z - y) / (2 * a i)) (δ := (y - z) / (2 * a j))
    (div_nonneg (by linarith) (by linarith))
    (div_nonneg_of_nonpos (by linarith) (by linarith))
  rw [show a i * ((z - y) / (2 * a i)) = (z - y) / 2 by field_simp,
    show a j * ((y - z) / (2 * a j)) = (y - z) / 2 by field_simp [hj.ne], hs] at this
  rw [show (y + z) / 2 + (z - y) / 2 = z by ring, show (y + z) / 2 + (y - z) / 2 = y by ring,
    show z + (y - z) / 2 = (y + z) / 2 by ring] at this
  simp only [Pi.neg_apply]
  linarith

/-- **Lemma 2.6.2(c)** (Topkis, p. 51): for `n ≥ 2` and `aᵢ > 0`, if `g (∑ aᵢ xᵢ)` is supermodular
on the increasing set `X`, and `g` is continuous in the interior of `Y = {∑ aᵢ xᵢ : x ∈ X}`, then
`g` is convex on `Y`. -/
theorem lemma_2_6_2_c {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ} {g : ℝ → ℝ} {X : Set (Fin n → ℝ)}
    {Y : Set ℝ} (hY : Convex ℝ Y) (hX : IsUpperSet X)
    (hXY : Y = (fun x : Fin n → ℝ => ∑ i, a i * x i) '' X) (hg : ContinuousOn g (interior Y))
    (ha : ∀ i, 0 < a i) (hf : SupermodularOn (fun x => g (∑ i, a i * x i)) X) : ConvexOn ℝ Y g :=
  lemma_2_6_2_c_general hY hX hXY hg (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
    (by simp) (ha _) (ha _) hf

/-- **Lemma 2.6.2(d)** (Topkis, p. 51): for `n = 2`, `a₁ > 0` and `a₂ < 0`, if `g (a₁ x₁ + a₂ x₂)`
is supermodular on the increasing set `X` then `g` is concave on `Y`. -/
theorem lemma_2_6_2_d {a : Fin 2 → ℝ} {g : ℝ → ℝ} {X : Set (Fin 2 → ℝ)} {Y : Set ℝ}
    (hY : Convex ℝ Y) (hX : IsUpperSet X)
    (hXY : Y = (fun x : Fin 2 → ℝ => ∑ i, a i * x i) '' X) (hg : ContinuousOn g (interior Y))
    (h0 : 0 < a 0) (h1 : a 1 < 0) (hf : SupermodularOn (fun x => g (∑ i, a i * x i)) X) :
    ConcaveOn ℝ Y g := lemma_2_6_2_d_general hY hX hXY hg h0 h1 hf

/-- **Lemma 2.6.2(e)** (Topkis, p. 51): for `n ≥ 3`, `a₁ > 0`, `a₂ > 0` and `a₃ < 0`, if
`g (∑ aᵢ xᵢ)` is supermodular on the increasing set `X` then `g` is affine on `Y`. The other
coefficients are arbitrary. -/
theorem lemma_2_6_2_e {n : ℕ} (hn : 3 ≤ n) {a : Fin n → ℝ} {g : ℝ → ℝ} {X : Set (Fin n → ℝ)}
    {Y : Set ℝ} (hY : Convex ℝ Y) (hX : IsUpperSet X)
    (hXY : Y = (fun x : Fin n → ℝ => ∑ i, a i * x i) '' X) (hg : ContinuousOn g (interior Y))
    (h0 : 0 < a ⟨0, by omega⟩) (h1 : 0 < a ⟨1, by omega⟩) (h2 : a ⟨2, by omega⟩ < 0)
    (hf : SupermodularOn (fun x => g (∑ i, a i * x i)) X) : IsAffineOn g Y :=
  isAffineOn_of_convexOn_concaveOn (lemma_2_6_2_c_general hY hX hXY hg (by simp) h0 h1 hf)
    (lemma_2_6_2_d_general hY hX hXY hg h0 h2 hf)

/-- The characterisation of p. 50 when the nonzero coefficients have one sign and at least two are
nonzero: `g (∑ aᵢ xᵢ)` is supermodular if and only if `g` is convex. -/
theorem claim_2_6_same_sign_iff {ι : Type*} [Fintype ι] {a : ι → ℝ} {g : ℝ → ℝ}
    {X : Set (ι → ℝ)} {Y : Set ℝ} (hY : Convex ℝ Y) (hXs : IsSublattice X) (hX : IsUpperSet X)
    (hXY : Y = (fun x : ι → ℝ => ∑ i, a i * x i) '' X) (hg : ContinuousOn g (interior Y))
    (ha : (∀ i, 0 ≤ a i) ∨ ∀ i, a i ≤ 0) {i j : ι} (hij : i ≠ j) (hi : a i ≠ 0) (hj : a j ≠ 0) :
    SupermodularOn (fun x => g (∑ i, a i * x i)) X ↔ ConvexOn ℝ Y g := by
  have hmem : ∀ x ∈ X, ∑ i, a i * x i ∈ Y := fun x hx => hXY ▸ Set.mem_image_of_mem _ hx
  rcases ha with ha | ha
  · exact ⟨lemma_2_6_2_c_general hY hX hXY hg hij (lt_of_le_of_ne (ha i) hi.symm)
      (lt_of_le_of_ne (ha j) hj.symm), lemma_2_6_2_a hXs hmem ha⟩
  · exact ⟨lemma_2_6_2_c_neg hY hX hXY hg hij (lt_of_le_of_ne (ha i) hi)
      (lt_of_le_of_ne (ha j) hj), lemma_2_6_2_a_nonpos hXs hmem ha⟩

/-- The characterisation of p. 50 when exactly two coefficients are nonzero and they have different
signs: `g (∑ aᵢ xᵢ)` is supermodular if and only if `g` is concave. -/
theorem claim_2_6_opposite_sign_iff {ι : Type*} [Fintype ι] {a : ι → ℝ} {g : ℝ → ℝ}
    {X : Set (ι → ℝ)} {Y : Set ℝ} (hY : Convex ℝ Y) (hX : IsUpperSet X)
    (hXY : Y = (fun x : ι → ℝ => ∑ i, a i * x i) '' X) (hg : ContinuousOn g (interior Y)) {i j : ι}
    (hi : 0 < a i) (hj : a j < 0) (h0 : ∀ k, k ≠ i → k ≠ j → a k = 0) :
    SupermodularOn (fun x => g (∑ i, a i * x i)) X ↔ ConcaveOn ℝ Y g :=
  ⟨lemma_2_6_2_d_general hY hX hXY hg hi hj, lemma_2_6_2_b_general
    (fun x hx => hXY ▸ Set.mem_image_of_mem _ hx) (fun e => by rw [e] at hi; linarith) hi.le hj.le
    h0⟩

/-- The necessary condition of p. 50: if `g (∑ aᵢ xᵢ)` is supermodular and `g` is not affine, then
all the nonzero coefficients have the same sign, or exactly two are nonzero and these have different
signs. -/
theorem claim_2_6_sign_necessary {ι : Type*} [Fintype ι] {a : ι → ℝ} {g : ℝ → ℝ}
    {X : Set (ι → ℝ)} {Y : Set ℝ} (hY : Convex ℝ Y) (hX : IsUpperSet X)
    (hXY : Y = (fun x : ι → ℝ => ∑ i, a i * x i) '' X) (hg : ContinuousOn g (interior Y))
    (hf : SupermodularOn (fun x => g (∑ i, a i * x i)) X) (hna : ¬ IsAffineOn g Y) :
    (∀ i, 0 ≤ a i) ∨ (∀ i, a i ≤ 0) ∨
      ∃ i j, 0 < a i ∧ a j < 0 ∧ ∀ k, k ≠ i → k ≠ j → a k = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨j, hj⟩, ⟨i, hi⟩, h⟩ := hcon
  obtain ⟨k, hki, hkj, hk⟩ := h i j hi hj
  refine hna (isAffineOn_of_convexOn_concaveOn ?_ (lemma_2_6_2_d_general hY hX hXY hg hi hj hf))
  rcases lt_or_gt_of_ne hk with hk | hk
  · exact lemma_2_6_2_c_neg hY hX hXY hg hkj hk hj hf
  · exact lemma_2_6_2_c_general hY hX hXY hg hki hk hi hf

/-! ### Additive functions and Example 2.6.4 -/

/-- `f` is **superadditive** on `S` (Topkis, p. 52). The book takes `S` to be closed under
addition. -/
def SuperadditiveOn {α : Type*} [Add α] (f : α → ℝ) (S : Set α) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → f x + f y ≤ f (x + y)

/-- `f` is **subadditive** on `S` when `-f` is superadditive (Topkis, p. 52). -/
def SubadditiveOn {α : Type*} [Add α] (f : α → ℝ) (S : Set α) : Prop :=
  SuperadditiveOn (fun x => -f x) S

/-- `f` is **additive** on `S` when it is superadditive and subadditive (Topkis, p. 52). -/
def AdditiveOn {α : Type*} [Add α] (f : α → ℝ) (S : Set α) : Prop :=
  SuperadditiveOn f S ∧ SubadditiveOn f S

/-- Subadditivity without the minus sign. -/
theorem subadditiveOn_iff {α : Type*} [Add α] {f : α → ℝ} {S : Set α} :
    SubadditiveOn f S ↔ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → f (x + y) ≤ f x + f y :=
  ⟨fun h x hx y hy => by have := h hx hy; linarith,
    fun h x hx y hy => by have := h hx hy; linarith⟩

/-- Additivity as an equation. -/
theorem additiveOn_iff {α : Type*} [Add α] {f : α → ℝ} {S : Set α} :
    AdditiveOn f S ↔ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → f (x + y) = f x + f y :=
  ⟨fun h _ hx _ hy => le_antisymm (subadditiveOn_iff.1 h.2 hx hy) (h.1 hx hy),
    fun h => ⟨fun _ hx _ hy => (h hx hy).ge,
      subadditiveOn_iff.2 fun _ hx _ hy => (h hx hy).le⟩⟩

/-- There is an additive function on the line that is continuous at no point (Topkis, p. 52, from
Hardy, Littlewood and Pólya). It is a projection of `ℝ`, as a vector space over the rational
numbers, onto the line spanned by `1`. -/
theorem exists_additive_nowhere_continuous :
    ∃ g : ℝ →+ ℝ, ∀ x, ¬ ContinuousAt g x := by
  obtain ⟨p, hp⟩ := (Submodule.span ℚ {(1 : ℝ)}).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  set g : ℝ →+ ℝ := ((Submodule.span ℚ {(1 : ℝ)}).subtype.comp p).toAddMonoidHom with hgdef
  have hg1 : g 1 = 1 := by
    have h1 : (1 : ℝ) ∈ Submodule.span ℚ {(1 : ℝ)} := Submodule.mem_span_singleton_self 1
    have := LinearMap.congr_fun hp ⟨1, h1⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at this
    change ((p 1 : Submodule.span ℚ {(1 : ℝ)}) : ℝ) = 1
    rw [this]
  have hgrat : ∀ x, ∃ q : ℚ, g x = q := by
    intro x
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1 (p x).2
    exact ⟨q, by
      change ((p x : Submodule.span ℚ {(1 : ℝ)}) : ℝ) = q
      rw [← hq, Rat.smul_def, mul_one]⟩
  refine ⟨g, fun x hx => ?_⟩
  have h0 : ContinuousAt g 0 := by
    have h1 : ContinuousAt (fun y : ℝ => g (y + x)) 0 :=
      ContinuousAt.comp (f := fun y : ℝ => y + x) (g := g) (by simpa using hx) (by fun_prop)
    have h2 := h1.sub (continuousAt_const (y := g x))
    refine h2.congr (Filter.Eventually.of_forall fun y => ?_)
    simp
  have hc : Continuous g := continuous_of_continuousAt_zero g h0
  have h3 : g (Real.sqrt 2) = Real.sqrt 2 := by
    have := map_real_smul g hc (Real.sqrt 2) 1
    rwa [smul_eq_mul, mul_one, hg1, smul_eq_mul, mul_one] at this
  obtain ⟨q, hq⟩ := hgrat (Real.sqrt 2)
  exact irrational_sqrt_two ⟨q, by rw [← hq, h3]⟩

/-- An additive function of a linear form is a valuation (Topkis, p. 53). -/
theorem valuationOn_additive_comp {ι : Type*} [Fintype ι] (g : ℝ →+ ℝ) (a : ι → ℝ)
    (S : Set (ι → ℝ)) : ValuationOn (fun x => g (∑ i, a i * x i)) S := by
  rw [valuationOn_iff]
  intro x hx y hy
  rw [← map_add, ← map_add, valuationOn_iff.1 (valuationOn_linear a S) hx hy]

/-- A function on the line that is continuous at no point is not convex on a set with nonempty
interior. -/
theorem not_convexOn_of_nowhere_continuous {g : ℝ → ℝ} (h : ∀ x, ¬ ContinuousAt g x) {Y : Set ℝ}
    (hY : (interior Y).Nonempty) : ¬ ConvexOn ℝ Y g := by
  obtain ⟨y, hy⟩ := hY
  intro hc
  have := (hc.subset interior_subset hc.1.interior).continuousOn isOpen_interior
  exact h y (this.continuousAt (isOpen_interior.mem_nhds hy))

/-- A function on the line that is continuous at no point is not concave on a set with nonempty
interior. -/
theorem not_concaveOn_of_nowhere_continuous {g : ℝ → ℝ} (h : ∀ x, ¬ ContinuousAt g x) {Y : Set ℝ}
    (hY : (interior Y).Nonempty) : ¬ ConcaveOn ℝ Y g := fun hc =>
  not_convexOn_of_nowhere_continuous (g := -g)
    (fun x hx => h x (by simpa using hx.neg)) hY hc.neg

/-- **Example 2.6.4** (Topkis, pp. 52-53): there is an additive function `g` on the line that is
nowhere continuous. It is neither convex nor concave nor affine, but `g (∑ aᵢ xᵢ)` is a valuation on
`ℝⁿ` for all coefficients. So continuity cannot be dropped in parts (c), (d) and (e) of
Lemma 2.6.2. -/
theorem example_2_6_4 : ∃ g : ℝ → ℝ, AdditiveOn g Set.univ ∧ (∀ x, ¬ ContinuousAt g x) ∧
    ¬ ConvexOn ℝ Set.univ g ∧ ¬ ConcaveOn ℝ Set.univ g ∧ ¬ IsAffineOn g Set.univ ∧
    ∀ (n : ℕ) (a : Fin n → ℝ), ValuationOn (fun x : Fin n → ℝ => g (∑ i, a i * x i)) Set.univ := by
  obtain ⟨g, hg⟩ := exists_additive_nowhere_continuous
  refine ⟨g, additiveOn_iff.2 fun x _ y _ => map_add g x y, hg,
    not_convexOn_of_nowhere_continuous hg (by simp),
    not_concaveOn_of_nowhere_continuous hg (by simp), ?_, fun n a =>
      valuationOn_additive_comp g a _⟩
  rintro ⟨c, d, h⟩
  have : (g : ℝ → ℝ) = fun y => c * y + d := funext fun y => h y trivial
  exact hg 0 (by rw [this]; fun_prop)

end Topkis.SupermodularFunctions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Generalized compositions and products

Topkis, *Supermodularity and Complementarity*, pp. 55-58: Lemma 2.6.4 (the function
`g (f₁ x, ..., fₖ x, x)`), its special case for an increasing convex function of an increasing
supermodular function, and Corollary 2.6.3 (products of nonnegative supermodular functions).

The domain `X` is a sublattice of any lattice. The inequality (2.6.2) of the book is isolated as
`increment_le_of_increasingDiff_convex`: a function on a box that has increasing differences and is
convex in each variable has increments `G (u + δ) - G u` that increase in `u`. It is used again
for cost complementarity.
-/

namespace Topkis.SupermodularFunctions

/-! ### Increments of a function that is supermodular and convex in each variable -/

/-- If `G` has increasing differences on a box and is convex in each variable, then the increment
`G (u + δ) - G u`, with `δ ≥ 0`, is increasing in `u`. -/
theorem increment_le_of_increasingDiff_convex {ι : Type*} [Finite ι] [DecidableEq ι]
    {G : (ι → ℝ) → ℝ} {Z : ι → Set ℝ} (h : IncreasingDiffPiOn G (Set.univ.pi Z))
    (hc : ∀ i, ∀ z ∈ Set.univ.pi Z, ConvexOn ℝ (Z i) fun a => G (Function.update z i a))
    {u v δ : ι → ℝ} (hu : u ∈ Set.univ.pi Z) (hv : v ∈ Set.univ.pi Z)
    (hud : u + δ ∈ Set.univ.pi Z) (hvd : v + δ ∈ Set.univ.pi Z) (huv : u ≤ v) (hδ : 0 ≤ δ) :
    G (u + δ) - G u ≤ G (v + δ) - G v := by
  cases nonempty_fintype ι
  have key : ∀ s : Finset ι, G (s.piecewise (u + δ) u) - G u ≤
      G (s.piecewise (v + δ) v) - G v := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have hu' := piecewise_mem_box hud hu s
      have hv' := piecewise_mem_box hvd hv s
      have h1 := h.step_le (hu i trivial) (hud i trivial)
        (le_add_of_nonneg_right (hδ i)) hu' hv' (fun k _ => by
          by_cases hk : k ∈ s <;> simp [hk, huv k])
      have h2 := convexOn_increment (hc i _ hv') (hu i trivial) (hvd i trivial) (huv i) (hδ i)
      have e : ∀ w : ι → ℝ, Function.update (s.piecewise (w + δ) w) i (w i) =
          s.piecewise (w + δ) w := by
        intro w
        conv_rhs => rw [← Function.update_eq_self i (s.piecewise (w + δ) w)]
        rw [Finset.piecewise_eq_of_notMem _ _ _ hi]
      rw [Finset.piecewise_insert, Finset.piecewise_insert]
      simp only [e, Pi.add_apply] at h1 h2 ⊢
      linarith
  simpa using key Finset.univ

/-! ### Lemma 2.6.4 -/

/-- **Lemma 2.6.4** (Topkis, p. 56): let `X` be a sublattice of a lattice, let the finitely many
functions `fᵢ` be increasing and supermodular on `X` with values in the convex sets `Zᵢ`, and let
`g (z, x)` be supermodular in `(z, x)` on `(∏ Zᵢ) × X`, and increasing and convex in each `zᵢ`.
Then `g (f₁ x, ..., fₖ x, x)` is supermodular on `X`. -/
theorem lemma_2_6_4 {α κ : Type*} [Lattice α] [Finite κ] [DecidableEq κ] {X : Set α}
    (hX : IsSublattice X) {f : κ → α → ℝ} {Z : κ → Set ℝ} {g : (κ → ℝ) → α → ℝ}
    (hfm : ∀ i, MonotoneOn (f i) X) (hfs : ∀ i, SupermodularOn (f i) X)
    (hZ : ∀ i, Convex ℝ (Z i)) (hfZ : ∀ i, ∀ x ∈ X, f i x ∈ Z i)
    (hg : SupermodularOn (fun p : (κ → ℝ) × α => g p.1 p.2) (Set.univ.pi Z ×ˢ X))
    (hgm : ∀ i, ∀ z ∈ Set.univ.pi Z, ∀ x ∈ X,
      MonotoneOn (fun a => g (Function.update z i a) x) (Z i))
    (hgc : ∀ i, ∀ z ∈ Set.univ.pi Z, ∀ x ∈ X,
      ConvexOn ℝ (Z i) fun a => g (Function.update z i a) x) :
    SupermodularOn (fun x => g (fun i => f i x) x) X := by
  cases nonempty_fintype κ
  intro x hx y hy
  have hj := hX.supClosed hx hy
  have hm := hX.infClosed hx hy
  set F : α → κ → ℝ := fun x i => f i x with hF
  have hFmem : ∀ x ∈ X, F x ∈ Set.univ.pi Z := fun x hx i _ => hfZ i x hx
  have hBP : F (x ⊓ y) ≤ F x := fun i => hfm i hm hx inf_le_left
  have hBQ : F (x ⊓ y) ≤ F y := fun i => hfm i hm hy inf_le_right
  have hPA : F x ≤ F (x ⊔ y) := fun i => hfm i hx hj le_sup_left
  have hQA : F y ≤ F (x ⊔ y) := fun i => hfm i hy hj le_sup_right
  -- `w = f (x ⊔ y) + f (x ⊓ y) - f y`
  set w : κ → ℝ := F (x ⊔ y) + F (x ⊓ y) - F y with hw
  have hPw : F x ≤ w := fun i => by
    have := hfs i hx hy
    simp only [hw, hF, Pi.sub_apply, Pi.add_apply]
    linarith
  have hwA : w ≤ F (x ⊔ y) := fun i => by
    have := hBQ i
    simp only [hw, Pi.sub_apply, Pi.add_apply]
    linarith
  have hwmem : w ∈ Set.univ.pi Z := fun i _ =>
    (hZ i).ordConnected.out (hFmem x hx i trivial) (hFmem _ hj i trivial) ⟨hPw i, hwA i⟩
  -- monotonicity in all the `zᵢ` together
  have hmono : ∀ s : Finset κ, g (F x) (x ⊔ y) ≤ g (s.piecewise w (F x)) (x ⊔ y) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      refine ih.trans ?_
      have hmem := piecewise_mem_box hwmem (hFmem x hx) s
      have := hgm i _ hmem _ hj (hFmem x hx i trivial) (hwmem i trivial) (hPw i)
      simp only at this
      have e : Function.update (s.piecewise w (F x)) i (F x i) = s.piecewise w (F x) := by
        conv_rhs => rw [← Function.update_eq_self i (s.piecewise w (F x))]
        rw [Finset.piecewise_eq_of_notMem _ _ _ hi]
      rwa [e, ← Finset.piecewise_insert] at this
  have s1 : g (F x) (x ⊔ y) ≤ g w (x ⊔ y) := by simpa using hmono Finset.univ
  -- the book's inequality (2.6.2)
  have s2 : g (F y) (x ⊔ y) - g (F (x ⊓ y)) (x ⊔ y) ≤
      g (F (x ⊔ y)) (x ⊔ y) - g w (x ⊔ y) := by
    have hid : IncreasingDiffPiOn (fun z => g z (x ⊔ y)) (Set.univ.pi Z) := by
      refine theorem_2_6_1 fun z hz z' hz' => ?_
      have := hg (x := (z, x ⊔ y)) ⟨hz, hj⟩ (y := (z', x ⊔ y)) ⟨hz', hj⟩
      simpa using this
    have e1 : F (x ⊓ y) + (F y - F (x ⊓ y)) = F y := by abel
    have e2 : w + (F y - F (x ⊓ y)) = F (x ⊔ y) := by rw [hw]; abel
    have := increment_le_of_increasingDiff_convex hid (fun i z hz => hgc i z hz _ hj)
      (hFmem _ hm) hwmem (by rw [e1]; exact hFmem y hy) (by rw [e2]; exact hFmem _ hj)
      (hBP.trans hPw) (sub_nonneg.2 hBQ)
    rwa [e1, e2] at this
  have s3 := hg (x := (F x, x)) ⟨hFmem x hx, hx⟩ (y := (F (x ⊓ y), x ⊔ y)) ⟨hFmem _ hm, hj⟩
  have s4 := hg (x := (F y, y)) ⟨hFmem y hy, hy⟩ (y := (F (x ⊓ y), x)) ⟨hFmem _ hm, hx⟩
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hBP, inf_eq_right.2 hBP,
    sup_eq_left.2 hBQ, inf_eq_right.2 hBQ, sup_eq_right.2 (le_sup_left : x ≤ x ⊔ y),
    inf_eq_left.2 (le_sup_left : x ≤ x ⊔ y)] at s3 s4
  rw [sup_comm y x, inf_comm y x] at s4
  change g (F x) x + g (F y) y ≤ g (F (x ⊔ y)) (x ⊔ y) + g (F (x ⊓ y)) (x ⊓ y)
  linarith

/-- **Lemma 2.6.4**, the version in parentheses (Topkis, p. 56): the `fᵢ` are increasing and
submodular, and `g` is decreasing and convex in each `zᵢ`. -/
theorem lemma_2_6_4_submodular {α κ : Type*} [Lattice α] [Finite κ] [DecidableEq κ] {X : Set α}
    (hX : IsSublattice X) {f : κ → α → ℝ} {Z : κ → Set ℝ} {g : (κ → ℝ) → α → ℝ}
    (hfm : ∀ i, MonotoneOn (f i) X) (hfs : ∀ i, SubmodularOn (f i) X)
    (hZ : ∀ i, Convex ℝ (Z i)) (hfZ : ∀ i, ∀ x ∈ X, f i x ∈ Z i)
    (hg : SupermodularOn (fun p : (κ → ℝ) × α => g p.1 p.2) (Set.univ.pi Z ×ˢ X))
    (hgm : ∀ i, ∀ z ∈ Set.univ.pi Z, ∀ x ∈ X,
      AntitoneOn (fun a => g (Function.update z i a) x) (Z i))
    (hgc : ∀ i, ∀ z ∈ Set.univ.pi Z, ∀ x ∈ X,
      ConvexOn ℝ (Z i) fun a => g (Function.update z i a) x) :
    SupermodularOn (fun x => g (fun i => f i x) x) X := by
  cases nonempty_fintype κ
  intro x hx y hy
  have hj := hX.supClosed hx hy
  have hm := hX.infClosed hx hy
  set F : α → κ → ℝ := fun x i => f i x with hF
  have hFmem : ∀ x ∈ X, F x ∈ Set.univ.pi Z := fun x hx i _ => hfZ i x hx
  have hBP : F (x ⊓ y) ≤ F x := fun i => hfm i hm hx inf_le_left
  have hBQ : F (x ⊓ y) ≤ F y := fun i => hfm i hm hy inf_le_right
  have hQA : F y ≤ F (x ⊔ y) := fun i => hfm i hy hj le_sup_right
  set w : κ → ℝ := F (x ⊔ y) + F (x ⊓ y) - F y with hw
  have hwP : w ≤ F x := fun i => by
    have := submodularOn_iff.1 (hfs i) hx hy
    simp only [hw, hF, Pi.sub_apply, Pi.add_apply]
    linarith
  have hBw : F (x ⊓ y) ≤ w := fun i => by
    have := hQA i
    simp only [hw, Pi.sub_apply, Pi.add_apply]
    linarith
  have hwmem : w ∈ Set.univ.pi Z := fun i _ =>
    (hZ i).ordConnected.out (hFmem _ hm i trivial) (hFmem x hx i trivial) ⟨hBw i, hwP i⟩
  have hmono : ∀ s : Finset κ, g (F x) (x ⊔ y) ≤ g (s.piecewise w (F x)) (x ⊔ y) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      refine ih.trans ?_
      have hmem := piecewise_mem_box hwmem (hFmem x hx) s
      have := hgm i _ hmem _ hj (hwmem i trivial) (hFmem x hx i trivial) (hwP i)
      simp only at this
      have e : Function.update (s.piecewise w (F x)) i (F x i) = s.piecewise w (F x) := by
        conv_rhs => rw [← Function.update_eq_self i (s.piecewise w (F x))]
        rw [Finset.piecewise_eq_of_notMem _ _ _ hi]
      rwa [e, ← Finset.piecewise_insert] at this
  have s1 : g (F x) (x ⊔ y) ≤ g w (x ⊔ y) := by simpa using hmono Finset.univ
  have s2 : g (F y) (x ⊔ y) - g (F (x ⊓ y)) (x ⊔ y) ≤
      g (F (x ⊔ y)) (x ⊔ y) - g w (x ⊔ y) := by
    have hid : IncreasingDiffPiOn (fun z => g z (x ⊔ y)) (Set.univ.pi Z) := by
      refine theorem_2_6_1 fun z hz z' hz' => ?_
      have := hg (x := (z, x ⊔ y)) ⟨hz, hj⟩ (y := (z', x ⊔ y)) ⟨hz', hj⟩
      simpa using this
    have e1 : F (x ⊓ y) + (F y - F (x ⊓ y)) = F y := by abel
    have e2 : w + (F y - F (x ⊓ y)) = F (x ⊔ y) := by rw [hw]; abel
    have := increment_le_of_increasingDiff_convex hid (fun i z hz => hgc i z hz _ hj)
      (hFmem _ hm) hwmem (by rw [e1]; exact hFmem y hy) (by rw [e2]; exact hFmem _ hj)
      hBw (sub_nonneg.2 hBQ)
    rwa [e1, e2] at this
  have s3 := hg (x := (F x, x)) ⟨hFmem x hx, hx⟩ (y := (F (x ⊓ y), x ⊔ y)) ⟨hFmem _ hm, hj⟩
  have s4 := hg (x := (F y, y)) ⟨hFmem y hy, hy⟩ (y := (F (x ⊓ y), x)) ⟨hFmem _ hm, hx⟩
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hBP, inf_eq_right.2 hBP,
    sup_eq_left.2 hBQ, inf_eq_right.2 hBQ, sup_eq_right.2 (le_sup_left : x ≤ x ⊔ y),
    inf_eq_left.2 (le_sup_left : x ≤ x ⊔ y)] at s3 s4
  rw [sup_comm y x, inf_comm y x] at s4
  change g (F x) x + g (F y) y ≤ g (F (x ⊔ y)) (x ⊔ y) + g (F (x ⊓ y)) (x ⊓ y)
  linarith

/-- **Lemma 2.6.4** for one inner function, `k = 1` (Topkis, p. 55): `g (f x, x)` is supermodular
when `f` is increasing and supermodular and `g (z, x)` is supermodular, and increasing and convex
in `z`. -/
theorem lemma_2_6_4_one {α : Type*} [Lattice α] {X : Set α} (hX : IsSublattice X) {f : α → ℝ}
    {Z : Set ℝ} {g : ℝ → α → ℝ} (hfm : MonotoneOn f X) (hfs : SupermodularOn f X)
    (hZ : Convex ℝ Z) (hfZ : ∀ x ∈ X, f x ∈ Z)
    (hg : SupermodularOn (fun p : ℝ × α => g p.1 p.2) (Z ×ˢ X))
    (hgm : ∀ x ∈ X, MonotoneOn (fun a => g a x) Z)
    (hgc : ∀ x ∈ X, ConvexOn ℝ Z fun a => g a x) : SupermodularOn (fun x => g (f x) x) X := by
  refine lemma_2_6_4 (κ := Unit) (f := fun _ => f) (Z := fun _ => Z) (g := fun z x => g (z ()) x)
    hX (fun _ => hfm) (fun _ => hfs) (fun _ => hZ) (fun _ => hfZ) ?_ ?_ ?_
  · rintro ⟨z, x⟩ ⟨hz, hx⟩ ⟨z', x'⟩ ⟨hz', hx'⟩
    exact hg (x := (z (), x)) ⟨hz () trivial, hx⟩ (y := (z' (), x')) ⟨hz' () trivial, hx'⟩
  · intro _ z _ x hx
    simpa using hgm x hx
  · intro _ z _ x hx
    simpa using hgc x hx

/-! ### Convex transformations of supermodular functions -/

/-- The four-point inequality for an increasing convex function: `b ≤ q ≤ a` and
`p + q ≤ a + b` give `φ p + φ q ≤ φ a + φ b`. -/
theorem convex_four_point {φ : ℝ → ℝ} {Z : Set ℝ} (hφ : ConvexOn ℝ Z φ) (hm : MonotoneOn φ Z)
    {a b p q : ℝ} (ha : a ∈ Z) (hb : b ∈ Z) (hp : p ∈ Z) (hbq : b ≤ q)
    (hqa : q ≤ a) (h : p + q ≤ a + b) : φ p + φ q ≤ φ a + φ b := by
  have hw : a + b - q ∈ Z := hφ.1.ordConnected.out hb ha ⟨by linarith, by linarith⟩
  have h1 := hm hp hw (by linarith)
  have h2 := convexOn_increment hφ (p := b) (q := a + b - q) (d := q - b) hb
    (by rwa [show a + b - q + (q - b) = a by ring]) (by linarith) (by linarith)
  rw [show b + (q - b) = q by ring, show a + b - q + (q - b) = a by ring] at h2
  linarith

/-- An increasing convex function of an increasing (decreasing) supermodular function is
supermodular (Topkis, pp. 55-56 and 58). -/
theorem claim_2_6_convex_comp {α : Type*} [Lattice α] {X : Set α} (hX : IsSublattice X)
    {f : α → ℝ} {Z : Set ℝ} {φ : ℝ → ℝ} (hfm : MonotoneOn f X ∨ AntitoneOn f X)
    (hfs : SupermodularOn f X) (hfZ : ∀ x ∈ X, f x ∈ Z) (hφ : ConvexOn ℝ Z φ)
    (hm : MonotoneOn φ Z) : SupermodularOn (fun x => φ (f x)) X := by
  intro x hx y hy
  have hj := hX.supClosed hx hy
  have hi := hX.infClosed hx hy
  have h := hfs hx hy
  rcases hfm with hf | hf
  · exact convex_four_point hφ hm (hfZ _ hj) (hfZ _ hi) (hfZ x hx)
      (hf hi hy inf_le_right) (hf hy hj le_sup_right) h
  · have := convex_four_point hφ hm (hfZ _ hi) (hfZ _ hj) (hfZ x hx)
      (hf hy hj le_sup_right) (hf hi hy inf_le_right) (by linarith)
    simp only
    linarith

/-- A decreasing convex function of an increasing (decreasing) submodular function is supermodular
(Topkis, p. 56). -/
theorem claim_2_6_convex_comp_submodular {α : Type*} [Lattice α] {X : Set α}
    (hX : IsSublattice X) {f : α → ℝ} {Z : Set ℝ} {φ : ℝ → ℝ}
    (hfm : MonotoneOn f X ∨ AntitoneOn f X) (hfs : SubmodularOn f X) (hfZ : ∀ x ∈ X, f x ∈ Z)
    (hφ : ConvexOn ℝ Z φ) (hm : AntitoneOn φ Z) : SupermodularOn (fun x => φ (f x)) X := by
  have hφ' : ConvexOn ℝ (-Z) fun z => φ (-z) := by
    refine ⟨hφ.1.neg, fun x hx y hy a b ha hb hab => ?_⟩
    have := hφ.2 hx hy ha hb hab
    simp only [smul_eq_mul] at this ⊢
    rwa [show -(a * x + b * y) = a * -x + b * -y by ring]
  have := claim_2_6_convex_comp (f := fun x => -f x) (Z := -Z) (φ := fun z => φ (-z)) hX
    (hfm.symm.imp (fun h => h.neg) fun h => h.neg) hfs (fun x hx => by simpa using hfZ x hx) hφ'
    fun x hx y hy hxy => hm hy hx (by linarith)
  simpa using this

/-- An increasing concave function of an increasing (decreasing) submodular function is
submodular. -/
theorem claim_2_6_concave_comp {α : Type*} [Lattice α] {X : Set α} (hX : IsSublattice X)
    {f : α → ℝ} {Z : Set ℝ} {φ : ℝ → ℝ} (hfm : MonotoneOn f X ∨ AntitoneOn f X)
    (hfs : SubmodularOn f X) (hfZ : ∀ x ∈ X, f x ∈ Z) (hφ : ConcaveOn ℝ Z φ)
    (hm : MonotoneOn φ Z) : SubmodularOn (fun x => φ (f x)) X :=
  claim_2_6_convex_comp_submodular (φ := fun z => -φ z) hX hfm hfs hfZ hφ.neg hm.neg

/-- The analogue for convex functions (Topkis, p. 56, from Rockafellar): an increasing convex
function of a convex function is convex. -/
theorem claim_2_6_convex_comp_convex {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    {f : E → ℝ} {φ : ℝ → ℝ} {Z : Set ℝ} (hf : ConvexOn ℝ S f) (hfZ : ∀ x ∈ S, f x ∈ Z)
    (hφ : ConvexOn ℝ Z φ) (hm : MonotoneOn φ Z) : ConvexOn ℝ S fun x => φ (f x) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab => ?_⟩
  exact (hm (hfZ _ (hf.1 hx hy ha hb hab)) (hφ.1 (hfZ x hx) (hfZ y hy) ha hb hab)
    (hf.2 hx hy ha hb hab)).trans (hφ.2 (hfZ x hx) (hfZ y hy) ha hb hab)

/-! ### Corollary 2.6.3 -/

/-- The four-point inequality for products of nonnegative numbers. -/
theorem mul_four_point {a₁ b₁ p₁ q₁ a₂ b₂ p₂ q₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hp₁ : b₁ ≤ p₁) (hq₁ : b₁ ≤ q₁) (hp₂ : b₂ ≤ p₂) (hq₂ : b₂ ≤ q₂) (h₁ : p₁ + q₁ ≤ a₁ + b₁)
    (h₂ : p₂ + q₂ ≤ a₂ + b₂) : p₁ * p₂ + q₁ * q₂ ≤ a₁ * a₂ + b₁ * b₂ := by
  have h3 : (p₁ + q₁ - b₁) * (p₂ + q₂ - b₂) ≤ a₁ * a₂ :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.2 hp₁) (sub_nonneg.2 hq₂),
    mul_nonneg (sub_nonneg.2 hq₁) (sub_nonneg.2 hp₂)]

/-- The product of two nonnegative supermodular functions that are both increasing, or both
decreasing, is supermodular. -/
theorem SupermodularOn.mul {α : Type*} [Lattice α] {X : Set α} (hX : IsSublattice X)
    {f g : α → ℝ} (hf0 : ∀ x ∈ X, 0 ≤ f x) (hg0 : ∀ x ∈ X, 0 ≤ g x)
    (hm : (MonotoneOn f X ∧ MonotoneOn g X) ∨ (AntitoneOn f X ∧ AntitoneOn g X))
    (hf : SupermodularOn f X) (hg : SupermodularOn g X) :
    SupermodularOn (fun x => f x * g x) X := by
  intro x hx y hy
  have hj := hX.supClosed hx hy
  have hi := hX.infClosed hx hy
  have h1 := hf hx hy
  have h2 := hg hx hy
  rcases hm with ⟨mf, mg⟩ | ⟨mf, mg⟩
  · exact mul_four_point (hf0 _ hi) (hg0 _ hi) (mf hi hx inf_le_left) (mf hi hy inf_le_right)
      (mg hi hx inf_le_left) (mg hi hy inf_le_right) h1 h2
  · have := mul_four_point (a₁ := f (x ⊓ y)) (a₂ := g (x ⊓ y)) (hf0 _ hj) (hg0 _ hj)
      (mf hx hj le_sup_left) (mf hy hj le_sup_right) (mg hx hj le_sup_left) (mg hy hj le_sup_right)
      (by linarith) (by linarith)
    simp only
    linarith

/-- **Corollary 2.6.3** (Topkis, p. 58): the product of finitely many nonnegative, increasing and
supermodular functions is nonnegative, increasing and supermodular. -/
theorem corollary_2_6_3 {α κ : Type*} [Lattice α] {X : Set α} (hX : IsSublattice X)
    {f : κ → α → ℝ} (s : Finset κ) (h0 : ∀ i ∈ s, ∀ x ∈ X, 0 ≤ f i x)
    (hm : ∀ i ∈ s, MonotoneOn (f i) X) (hf : ∀ i ∈ s, SupermodularOn (f i) X) :
    (∀ x ∈ X, 0 ≤ ∏ i ∈ s, f i x) ∧ MonotoneOn (fun x => ∏ i ∈ s, f i x) X ∧
      SupermodularOn (fun x => ∏ i ∈ s, f i x) X := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [monotoneOn_const], by simpa using supermodularOn_const 1 X⟩
  | insert i s hi ih =>
    obtain ⟨a1, a2, a3⟩ := ih (fun j hj => h0 j (Finset.mem_insert_of_mem hj))
      (fun j hj => hm j (Finset.mem_insert_of_mem hj))
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have b1 := h0 i (Finset.mem_insert_self i s)
    have b2 := hm i (Finset.mem_insert_self i s)
    simp only [Finset.prod_insert hi]
    exact ⟨fun x hx => mul_nonneg (b1 x hx) (a1 x hx),
      fun x hx y hy hxy => mul_le_mul (b2 hx hy hxy) (a2 hx hy hxy) (a1 x hx) (b1 y hy),
      SupermodularOn.mul hX b1 a1 (Or.inl ⟨b2, a2⟩) (hf i (Finset.mem_insert_self i s)) a3⟩

/-- **Corollary 2.6.3**, the version in parentheses (Topkis, p. 58): the product of finitely many
nonnegative, decreasing and supermodular functions is nonnegative, decreasing and supermodular. -/
theorem corollary_2_6_3_decreasing {α κ : Type*} [Lattice α] {X : Set α} (hX : IsSublattice X)
    {f : κ → α → ℝ} (s : Finset κ) (h0 : ∀ i ∈ s, ∀ x ∈ X, 0 ≤ f i x)
    (hm : ∀ i ∈ s, AntitoneOn (f i) X) (hf : ∀ i ∈ s, SupermodularOn (f i) X) :
    (∀ x ∈ X, 0 ≤ ∏ i ∈ s, f i x) ∧ AntitoneOn (fun x => ∏ i ∈ s, f i x) X ∧
      SupermodularOn (fun x => ∏ i ∈ s, f i x) X := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [antitoneOn_const], by simpa using supermodularOn_const 1 X⟩
  | insert i s hi ih =>
    obtain ⟨a1, a2, a3⟩ := ih (fun j hj => h0 j (Finset.mem_insert_of_mem hj))
      (fun j hj => hm j (Finset.mem_insert_of_mem hj))
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have b1 := h0 i (Finset.mem_insert_self i s)
    have b2 := hm i (Finset.mem_insert_self i s)
    simp only [Finset.prod_insert hi]
    exact ⟨fun x hx => mul_nonneg (b1 x hx) (a1 x hx),
      fun x hx y hy hxy => mul_le_mul (b2 hx hy hxy) (a2 hx hy hxy) (a1 y hy) (b1 x hx),
      SupermodularOn.mul hX b1 a1 (Or.inr ⟨b2, a2⟩) (hf i (Finset.mem_insert_self i s)) a3⟩

end Topkis.SupermodularFunctions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Supermodular set functions

Topkis, *Supermodularity and Complementarity*, p. 43 (complementary activities), Example 2.6.2,
parts (b), the last sentence of (f), and (i), pp. 46-47.

* `supermodularOn_indicatorVector_iff`, `example_2_6_2_b_real`: a supermodular function on a
  sublattice of a power set is the same thing as one on a sublattice of `{0, 1}^S`, or of `ℝ^S`.
* For functions on finite subsets: supermodularity is increasing marginal value
  (`supermodularOn_finset_iff_marginal`), and it is enough to add two elements to a set
  (`supermodularOn_finset_iff_pair`).
* The book reads complementarity of the activities in a set `S` as "the additional value of an
  activity increases with the set of activities available". For finite `S` this is the same as
  increasing differences on `{0, 1}^S` (`claim_2_6_marginal_iff`), but not for infinite `S`
  (`claim_2_6_marginal_infinite_false`).
-/

namespace Topkis.SupermodularFunctions

/-! ### Example 2.6.2(b) -/

/-- **Example 2.6.2(b)** (Topkis, p. 46): for a function on a sublattice of a power set ordered by
inclusion, supermodularity is an inequality for unions and intersections. -/
theorem example_2_6_2_b {ι : Type*} {f : Set ι → ℝ} {𝒳 : Set (Set ι)} :
    SupermodularOn f 𝒳 ↔ ∀ A ∈ 𝒳, ∀ B ∈ 𝒳, f A + f B ≤ f (A ∪ B) + f (A ∩ B) :=
  ⟨fun h _ hA _ hB => h hA hB, fun h _ hA _ hB => h _ hA _ hB⟩

/-- The order isomorphism of the subsets of `ι` with `{0, 1}^ι` given by indicator vectors. -/
noncomputable def indicatorIso (ι : Type*) : Set ι ≃o (ι → Fin 2) where
  toEquiv := Equiv.ofBijective Lattices.indicatorVector Lattices.example_2_2_1_d.2.2
  map_rel_iff' := fun {S T} => (Lattices.example_2_2_1_d.2.1 S T).symm

/-- A supermodular function on a sublattice of a power set is the same thing as a supermodular
function on a sublattice of `{0, 1}^S` (Topkis, Example 2.6.2(b), p. 46). -/
theorem supermodularOn_indicatorVector_iff {ι : Type*} {f : (ι → Fin 2) → ℝ}
    {T : Set (ι → Fin 2)} : SupermodularOn (fun A : Set ι => f (Lattices.indicatorVector A))
      (Lattices.indicatorVector ⁻¹' T) ↔ SupermodularOn f T :=
  supermodularOn_comp_orderIso (indicatorIso ι)

/-- The indicator vector of a set as a point of `ℝ^S`, as a lattice homomorphism. -/
noncomputable def indicatorHom (ι : Type*) : LatticeHom (Set ι) (ι → ℝ) where
  toFun A := A.indicator 1
  map_sup' A B := by
    classical
    funext i
    by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [hA, hB]
  map_inf' A B := by
    classical
    funext i
    by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [hA, hB]

/-- The indicator vector determines the set. -/
theorem indicatorHom_injective (ι : Type*) : Function.Injective (indicatorHom ι) := by
  intro A B h
  exact Set.indicator_one_inj ℝ h

/-- **Example 2.6.2(b)** (Topkis, p. 46): a supermodular function on a sublattice of a power set is
equivalent to a supermodular function on a sublattice of `ℝ^S`. Each set function `f` is the
restriction of a function `F` on `ℝ^S` to the indicator vectors, and for each sublattice `𝒳` of sets
the indicator vectors form a sublattice on which `F` is supermodular exactly when `f` is
supermodular on `𝒳`. The index set need not be finite. -/
theorem example_2_6_2_b_real {ι : Type*} (f : Set ι → ℝ) : ∃ F : (ι → ℝ) → ℝ,
    (∀ A, F (indicatorHom ι A) = f A) ∧ ∀ 𝒳 : Set (Set ι), IsSublattice 𝒳 →
      IsSublattice (indicatorHom ι '' 𝒳) ∧
        (SupermodularOn F (indicatorHom ι '' 𝒳) ↔ SupermodularOn f 𝒳) := by
  refine ⟨fun x => f (Function.invFun (indicatorHom ι) x), fun A =>
    congrArg f (Function.leftInverse_invFun (indicatorHom_injective ι) A), fun 𝒳 h𝒳 => ⟨?_, ?_⟩⟩
  · exact h𝒳.image (indicatorHom ι)
  · rw [supermodularOn_image_iff]
    simp only [Function.leftInverse_invFun (indicatorHom_injective ι) _]

/-! ### Marginal values -/

/-- For functions on the finite subsets of a set, supermodularity means that the additional value
of an element is increasing in the set to which it is added. -/
theorem supermodularOn_finset_iff_marginal {ι : Type*} [DecidableEq ι] {g : Finset ι → ℝ} :
    SupermodularOn g Set.univ ↔ ∀ ⦃A B : Finset ι⦄, A ⊆ B → ∀ i, i ∉ B →
      g (insert i A) - g A ≤ g (insert i B) - g B := by
  constructor
  · intro h A B hAB i hi
    have := h (Set.mem_univ (insert i A)) (Set.mem_univ B)
    have e1 : insert i A ⊔ B = insert i B := by
      change insert i A ∪ B = _
      rw [Finset.insert_union, Finset.union_eq_right.2 hAB]
    have e2 : insert i A ⊓ B = A := by
      change insert i A ∩ B = _
      rw [Finset.insert_inter_of_notMem hi, Finset.inter_eq_left.2 hAB]
    rw [e1, e2] at this
    linarith
  · intro h A _ B _
    -- add the elements of `A \ B` one at a time to `A ∩ B` and to `B`
    have key : ∀ D : Finset ι, D ⊆ A \ B → g (A ∩ B ∪ D) - g (A ∩ B) ≤ g (B ∪ D) - g B := by
      intro D
      induction D using Finset.induction_on with
      | empty => simp
      | insert i D hi ih =>
        intro hD
        have h1 := ih ((Finset.subset_insert i D).trans hD)
        have hiB : i ∉ B := (Finset.mem_sdiff.1 (hD (Finset.mem_insert_self i D))).2
        have h2 := h (Finset.union_subset_union_left (t := D)
          (Finset.inter_subset_right : A ∩ B ⊆ B)) i (by simp [hiB, hi])
        rw [Finset.union_insert, Finset.union_insert]
        linarith
    have := key _ subset_rfl
    have e1 : A ∩ B ∪ A \ B = A := by rw [Finset.union_comm, Finset.sdiff_union_inter]
    have e2 : B ∪ A \ B = A ⊔ B := by
      rw [Finset.union_sdiff_self_eq_union, Finset.union_comm]; rfl
    rw [e1, e2] at this
    change g A + g B ≤ g (A ⊔ B) + g (A ∩ B)
    linarith

/-- For functions on the finite subsets of a set, it is enough to compare the effects of adding two
different elements. -/
theorem supermodularOn_finset_iff_pair {ι : Type*} [DecidableEq ι] {g : Finset ι → ℝ} :
    SupermodularOn g Set.univ ↔ ∀ (A : Finset ι) (i j : ι), i ≠ j → i ∉ A → j ∉ A →
      g (insert i A) + g (insert j A) ≤ g (insert i (insert j A)) + g A := by
  rw [supermodularOn_finset_iff_marginal]
  constructor
  · intro h A i j hij hi hj
    have := h (Finset.subset_insert j A) i (by simp [hij, hi])
    linarith
  · intro h A B hAB i hi
    have key : ∀ D : Finset ι, D ⊆ B → g (insert i A) - g A ≤
        g (insert i (A ∪ D)) - g (A ∪ D) := by
      intro D
      induction D using Finset.induction_on with
      | empty => simp
      | insert j D hj ih =>
        intro hD
        have h1 := ih ((Finset.subset_insert j D).trans hD)
        rw [Finset.union_insert]
        by_cases hjA : j ∈ A ∪ D
        · rwa [Finset.insert_eq_of_mem hjA]
        · have hij : i ≠ j := fun e => hi (e ▸ hD (Finset.mem_insert_self j D))
          have hiD : i ∉ A ∪ D := fun h' => hi (Finset.union_subset hAB
            ((Finset.subset_insert j D).trans hD) h')
          have := h (A ∪ D) i j hij hiD hjA
          linarith
    have := key B subset_rfl
    rwa [Finset.union_eq_right.2 hAB] at this

/-- Setting one component of an indicator vector to `1` or to `0`. -/
theorem update_indicatorVector {ι : Type*} [DecidableEq ι] (A : Set ι) (i : ι) :
    Function.update (Lattices.indicatorVector A) i 1 = Lattices.indicatorVector (insert i A) ∧
      Function.update (Lattices.indicatorVector A) i 0 =
        Lattices.indicatorVector (A \ {i}) := by
  constructor <;> funext k <;> by_cases hk : k = i <;> by_cases hA : k ∈ A <;>
    simp [Lattices.indicatorVector, hk, hA]

/-- For a function on `{0, 1}^S`, increasing differences are the comparison of the effects of
adding two different elements to a set. The set `S` may be infinite. -/
theorem increasingDiffPiOn_indicator_iff {ι : Type*} [DecidableEq ι] {f : (ι → Fin 2) → ℝ}
    {g : Set ι → ℝ} (hfg : ∀ A, f (Lattices.indicatorVector A) = g A) :
    IncreasingDiffPiOn f Set.univ ↔ ∀ (A : Set ι) (i j : ι), i ≠ j → i ∉ A → j ∉ A →
      g (insert i A) + g (insert j A) ≤ g (insert i (insert j A)) + g A := by
  have h01 : (0 : Fin 2) ≤ 1 := by decide
  have hlt : ∀ p q : Fin 2, p < q → p = 0 ∧ q = 1 := by decide
  -- the four points over a set `A` that contains neither `i` nor `j`
  have four : ∀ (A : Set ι) (i j : ι), i ≠ j → i ∉ A → j ∉ A →
      f (Function.update (Function.update (Lattices.indicatorVector A) i 0) j 0) = g A ∧
      f (Function.update (Function.update (Lattices.indicatorVector A) i 1) j 0) =
        g (insert i A) ∧
      f (Function.update (Function.update (Lattices.indicatorVector A) i 0) j 1) =
        g (insert j A) ∧
      f (Function.update (Function.update (Lattices.indicatorVector A) i 1) j 1) =
        g (insert i (insert j A)) := by
    intro A i j hij hi hj
    have e1 : A \ {i} = A := Set.sdiff_singleton_eq_self hi
    have e2 : A \ {j} = A := Set.sdiff_singleton_eq_self hj
    have e3 : insert i A \ {j} = insert i A :=
      Set.sdiff_singleton_eq_self (by simp [hij.symm, hj])
    simp only [(update_indicatorVector _ _).1, (update_indicatorVector _ _).2, hfg, e1, e2, e3,
      Set.insert_comm i j A, true_and]
  constructor
  · intro h A i j hij hi hj
    obtain ⟨e1, e2, e3, e4⟩ := four A i j hij hi hj
    have := h hij (Lattices.indicatorVector A) (x := (0 : Fin 2)) (y := (1 : Fin 2))
      (s := (0 : Fin 2)) (t := (1 : Fin 2)) h01 h01 trivial trivial trivial trivial
    simp only [e1, e2, e3, e4] at this
    linarith
  · intro h i j hij z a a' b b' haa hbb _ _ _ _
    rcases haa.eq_or_lt with rfl | haa
    · exact le_rfl
    rcases hbb.eq_or_lt with rfl | hbb
    · simp
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ a' = 1 := hlt a a' haa
    obtain ⟨rfl, rfl⟩ : b = 0 ∧ b' = 1 := hlt b b' hbb
    obtain ⟨A, hA⟩ := Lattices.example_2_2_1_d.2.2.2
      (Function.update (Function.update z i 0) j 0)
    have key : ∀ p q, Function.update (Function.update z i p) j q =
        Function.update (Function.update (Lattices.indicatorVector A) i p) j q := by
      intro p q
      rw [hA]
      funext k
      by_cases hkj : k = j
      · subst hkj; simp
      · by_cases hki : k = i
        · subst hki; simp [hkj]
        · simp [hkj, hki]
    have hmem : ∀ k, Lattices.indicatorVector A k = 0 → k ∉ A := fun k hk hkA => by
      simp [Lattices.indicatorVector, hkA] at hk
    have hi : i ∉ A := hmem i (by rw [hA]; simp [hij])
    have hj : j ∉ A := hmem j (by rw [hA]; simp)
    obtain ⟨e1, e2, e3, e4⟩ := four A i j hij hi hj
    simp only [key, e1, e2, e3, e4]
    linarith [h A i j hij hi hj]

/-- **Complementary activities** (Topkis, p. 43): for a finite set `S` of activities, a function on
`{0, 1}^S` has increasing differences if and only if the additional value of each additional
activity is increasing with the set of other activities available. -/
theorem claim_2_6_marginal_iff {ι : Type*} [Finite ι] [DecidableEq ι] {f : (ι → Fin 2) → ℝ}
    {g : Set ι → ℝ} (hfg : ∀ A, f (Lattices.indicatorVector A) = g A) :
    IncreasingDiffPiOn f Set.univ ↔ ∀ ⦃A B : Set ι⦄, A ⊆ B → ∀ i, i ∉ B →
      g (insert i A) - g A ≤ g (insert i B) - g B := by
  rw [increasingDiffPiOn_indicator_iff hfg]
  constructor
  · intro h A B hAB i hi
    have hfin : ∀ D : Set ι, D.Finite → D ⊆ B →
        g (insert i A) - g A ≤ g (insert i (A ∪ D)) - g (A ∪ D) := by
      intro D hD
      induction D, hD using Set.Finite.induction_on with
      | empty => simp
      | @insert j D _ _ ih =>
        intro hDB
        have h1 := ih ((Set.subset_insert j D).trans hDB)
        rw [Set.union_insert]
        by_cases hjA : j ∈ A ∪ D
        · rwa [Set.insert_eq_of_mem hjA]
        · have hij : i ≠ j := fun e => hi (e ▸ hDB (Set.mem_insert j D))
          have hiD : i ∉ A ∪ D := fun h' => hi (Set.union_subset hAB
            ((Set.subset_insert j D).trans hDB) h')
          have := h (A ∪ D) i j hij hiD hjA
          linarith
    have := hfin B (Set.toFinite B) subset_rfl
    rwa [Set.union_eq_self_of_subset_left hAB] at this
  · intro h A i j hij hi hj
    have := h (Set.subset_insert j A) i (by simp [hij, hi])
    linarith

/-- For infinitely many activities the reading on p. 43 of the book fails: a function on `{0, 1}^S`
can have increasing differences although the additional value of an activity is smaller at a larger
set of other activities. Here activity `0` costs one unit when infinitely many are available. -/
theorem claim_2_6_marginal_infinite_false : ∃ (f : (ℕ → Fin 2) → ℝ) (g : Set ℕ → ℝ),
    (∀ A, f (Lattices.indicatorVector A) = g A) ∧ IncreasingDiffPiOn f Set.univ ∧
      ¬ ∀ ⦃A B : Set ℕ⦄, A ⊆ B → ∀ i, i ∉ B → g (insert i A) - g A ≤ g (insert i B) - g B := by
  classical
  set g : Set ℕ → ℝ := fun A => if 0 ∈ A ∧ A.Infinite then -1 else 0 with hg
  have hfg : ∀ A, g ((indicatorIso ℕ).symm (Lattices.indicatorVector A)) = g A := fun A =>
    congrArg g ((indicatorIso ℕ).symm_apply_apply A)
  refine ⟨fun x => g ((indicatorIso ℕ).symm x), g, hfg, ?_, ?_⟩
  · rw [increasingDiffPiOn_indicator_iff hfg]
    intro A i j hij hi hj
    have hinf : ∀ (B : Set ℕ) (k : ℕ), (insert k B).Infinite ↔ B.Infinite := fun B k => by
      rw [Set.Infinite, Set.Infinite, Set.finite_insert]
    simp only [hg, hinf, Set.mem_insert_iff]
    by_cases h0i : 0 = i
    · have h0j : 0 ≠ j := fun e => hij (h0i.symm.trans e)
      have h0A : 0 ∉ A := h0i ▸ hi
      simp [h0i.symm, h0j, h0A]
    · by_cases h0j : 0 = j
      · have h0A : 0 ∉ A := h0j ▸ hj
        simp [h0i, h0j.symm, h0A]
      · simp [h0i, h0j]
  · intro h
    have := h (Set.empty_subset {n : ℕ | 0 < n}) 0 (by simp)
    have hinf : (insert 0 {n : ℕ | 0 < n}).Infinite := by
      refine Set.infinite_of_injective_forall_mem (f := id) Function.injective_id fun n => ?_
      rcases Nat.eq_zero_or_pos n with h | h
      · exact Or.inl h
      · exact Or.inr h
    have a1 : g (insert 0 {n : ℕ | 0 < n}) = -1 := by simp [hg, hinf]
    have a2 : g {n : ℕ | 0 < n} = 0 := by simp [hg]
    have a3 : g (insert 0 ∅) = 0 := by simp [hg]
    have a4 : g ∅ = 0 := by simp [hg]
    rw [a1, a2, a3, a4] at this
    norm_num at this

/-! ### Two supermodular set functions -/

/-- The set function `min {αᵢ : i ∈ A}`, with the value `c` at the empty set. -/
noncomputable def minOver {ι : Type*} (α : ι → ℝ) (c : ℝ) (A : Finset ι) : ℝ :=
  if h : A.Nonempty then A.inf' h α else c

/-- **Example 2.6.2(f)**, last sentence (Topkis, p. 46): `A ↦ min {αᵢ : i ∈ A}` is supermodular on
the finite subsets of a set, when its value at the empty set is at least every `αᵢ`. The book does
not give that value. -/
theorem example_2_6_2_f_sets {ι : Type*} [DecidableEq ι] (α : ι → ℝ) {c : ℝ} (hc : ∀ i, α i ≤ c) :
    SupermodularOn (minOver α c) Set.univ := by
  have hanti : ∀ A B : Finset ι, A ⊆ B → minOver α c B ≤ minOver α c A := by
    intro A B hAB
    unfold minOver
    by_cases hA : A.Nonempty
    · rw [dite_eq_left hA, dite_eq_left (hA.mono hAB)]
      exact Finset.inf'_mono α hAB hA
    · rw [dite_eq_right hA]
      split_ifs with hB
      · obtain ⟨i, hi⟩ := hB
        exact (Finset.inf'_le α hi).trans (hc i)
      · exact le_rfl
  have hunion : ∀ A B : Finset ι, minOver α c A ⊓ minOver α c B ≤ minOver α c (A ∪ B) := by
    intro A B
    by_cases hA : A.Nonempty
    · by_cases hB : B.Nonempty
      · refine le_of_eq ?_
        unfold minOver
        rw [dite_eq_left hA, dite_eq_left hB, dite_eq_left (hA.mono Finset.subset_union_left),
          Finset.inf'_union hA hB]
      · rw [Finset.not_nonempty_iff_eq_empty.1 hB, Finset.union_empty]
        exact inf_le_left
    · rw [Finset.not_nonempty_iff_eq_empty.1 hA, Finset.empty_union]
      exact inf_le_right
  intro A _ B _
  have h1 := hunion A B
  have h2 := sup_le (hanti _ _ (Finset.inter_subset_left : A ∩ B ⊆ A))
    (hanti _ _ (Finset.inter_subset_right : A ∩ B ⊆ B))
  have h3 : minOver α c A ⊓ minOver α c B + minOver α c A ⊔ minOver α c B =
      minOver α c A + minOver α c B := min_add_max _ _
  change _ ≤ minOver α c (A ∪ B) + minOver α c (A ∩ B)
  linarith

/-- The condition on the value at the empty set in `example_2_6_2_f_sets` is necessary when there
are at least two indices. -/
theorem example_2_6_2_f_sets_iff {ι : Type*} [DecidableEq ι] [Nontrivial ι] (α : ι → ℝ) {c : ℝ} :
    SupermodularOn (minOver α c) Set.univ ↔ ∀ i, α i ≤ c := by
  refine ⟨fun h i => ?_, example_2_6_2_f_sets α⟩
  obtain ⟨j, hj⟩ := exists_ne i
  have h1 := h (Set.mem_univ {i}) (Set.mem_univ {j})
  have e1 : ∀ k, minOver α c {k} = α k := fun k => by simp [minOver]
  have e2 : minOver α c ({i} ⊓ {j}) = c := by
    have : ({i} : Finset ι) ⊓ {j} = ∅ := by
      change ({i} : Finset ι) ∩ {j} = ∅
      simp [hj]
    rw [this]
    simp [minOver]
  have e3 : minOver α c ({i} ⊔ {j}) ≤ α j := by
    have hmem : j ∈ ({i} ⊔ {j} : Finset ι) := Finset.mem_union_right _ (Finset.mem_singleton_self j)
    unfold minOver
    rw [dite_eq_left ⟨j, hmem⟩]
    exact Finset.inf'_le α hmem
  rw [e1, e1, e2] at h1
  linarith

/-- **Example 2.6.2(i)** (Topkis, p. 47): for a fixed set `Q`, the function that is `1` at the sets
that contain `Q` and `0` at the others is supermodular on all subsets of a set. -/
theorem example_2_6_2_i {ι : Type*} (Q : Set ι) (f : Set ι → ℝ) (h1 : ∀ A, Q ⊆ A → f A = 1)
    (h0 : ∀ A, (Q \ A).Nonempty → f A = 0) : SupermodularOn f Set.univ := by
  have h0' : ∀ A, ¬ Q ⊆ A → f A = 0 := fun A h => h0 A (Set.sdiff_nonempty.2 h)
  have hle : ∀ A, 0 ≤ f A := fun A => by
    by_cases h : Q ⊆ A
    · rw [h1 A h]; exact zero_le_one
    · rw [h0' A h]
  intro A _ B _
  change f A + f B ≤ f (A ∪ B) + f (A ∩ B)
  by_cases hA : Q ⊆ A <;> by_cases hB : Q ⊆ B
  · rw [h1 A hA, h1 B hB, h1 _ (Set.subset_inter hA hB),
      h1 _ (hA.trans Set.subset_union_left)]
  · rw [h1 A hA, h0' B hB, h1 _ (hA.trans Set.subset_union_left)]
    linarith [hle (A ∩ B)]
  · rw [h0' A hA, h1 B hB, h1 _ (hB.trans Set.subset_union_right)]
    linarith [hle (A ∩ B)]
  · rw [h0' A hA, h0' B hB]
    linarith [hle (A ∩ B), hle (A ∪ B)]

end Topkis.SupermodularFunctions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Examples of supermodular functions

Topkis, *Supermodularity and Complementarity*, Example 2.6.2, parts (c)-(h) (pp. 46-47), the remark
on continuity (p. 47), Example 2.6.3 (p. 50) and Example 2.6.5 (p. 58).

* Part (a) is `example_2_6_2_a` in `Algebra`; parts (b), (i) and the set function of (f) are in
  `SetFunctions`.
* In the Cobb-Douglas function of part (e) a zero exponent gives the factor `1`, also at `0`.
* A pair `(x, t)` of vectors is an element of `(ι → ℝ) × (ι → ℝ)`.
-/

namespace Topkis.SupermodularFunctions

/-! ### Functions of one coordinate, products and inner products -/

/-- A function of one coordinate that lies in a chain is a valuation on every subset of a
product. -/
theorem valuationOn_apply {ι : Type*} {X : ι → Type*} [∀ i, Lattice (X i)] {β : Type*}
    [LinearOrder β] (i : ι) (e : X i → β) (he : ∀ a b, e (a ⊔ b) = e a ⊔ e b ∧
      e (a ⊓ b) = e a ⊓ e b) (g : β → ℝ) (S : Set (∀ i, X i)) :
    ValuationOn (fun x => g (e (x i))) S := by
  rw [valuationOn_iff]
  intro x _ y _
  simp only [Pi.sup_apply, Pi.inf_apply, he]
  exact valuationOn_iff.1 (example_2_6_2_a g Set.univ) (Set.mem_univ _) (Set.mem_univ _)

/-- A real function of one real coordinate is a valuation on every subset of `ℝⁿ`. -/
theorem valuationOn_coord {ι : Type*} (i : ι) (g : ℝ → ℝ) (S : Set (ι → ℝ)) :
    ValuationOn (fun x => g (x i)) S :=
  valuationOn_apply i (fun a => a) (fun _ _ => ⟨rfl, rfl⟩) g S

/-- The scalar inequality behind the supermodularity of the product of two variables. -/
theorem mul_add_mul_le_sup_inf (a b c d : ℝ) :
    a * b + c * d ≤ (a ⊔ c) * (b ⊔ d) + (a ⊓ c) * (b ⊓ d) := by
  rcases le_total a c with h1 | h1 <;> rcases le_total b d with h2 | h2
  · rw [sup_eq_right.2 h1, sup_eq_right.2 h2, inf_eq_left.2 h1, inf_eq_left.2 h2]; linarith
  · rw [sup_eq_right.2 h1, sup_eq_left.2 h2, inf_eq_left.2 h1, inf_eq_right.2 h2]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  · rw [sup_eq_left.2 h1, sup_eq_right.2 h2, inf_eq_right.2 h1, inf_eq_left.2 h2]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  · rw [sup_eq_left.2 h1, sup_eq_left.2 h2, inf_eq_right.2 h1, inf_eq_right.2 h2]

/-- **Example 2.6.2(c)** (Topkis, p. 46): `x₁ x₂` is supermodular on `ℝ²`. -/
theorem example_2_6_2_c : SupermodularOn (fun x : Fin 2 → ℝ => x 0 * x 1) Set.univ :=
  fun x _ y _ => mul_add_mul_le_sup_inf (x 0) (x 1) (y 0) (y 1)

/-- **Example 2.6.2(c)** on `ℝ × ℝ`. -/
theorem example_2_6_2_c_prod : SupermodularOn (fun x : ℝ × ℝ => x.1 * x.2) Set.univ :=
  fun x _ y _ => mul_add_mul_le_sup_inf x.1 x.2 y.1 y.2

/-- **Example 2.6.2(d)** (Topkis, p. 46): the inner product `x · t` is supermodular in `(x, t)`. -/
theorem example_2_6_2_d {ι : Type*} [Fintype ι] :
    SupermodularOn (fun p : (ι → ℝ) × (ι → ℝ) => ∑ i, p.1 i * p.2 i) Set.univ :=
  supermodularOn_sum Finset.univ fun i _ p _ q _ =>
    mul_add_mul_le_sup_inf (p.1 i) (p.2 i) (q.1 i) (q.2 i)

/-- **Example 2.6.2(e)** (Topkis, p. 46): the Cobb-Douglas function `∏ xᵢ ^ αᵢ` with exponents
`αᵢ ≥ 0` is supermodular on the nonnegative orthant. -/
theorem example_2_6_2_e {ι : Type*} [Fintype ι] {α : ι → ℝ} (hα : ∀ i, 0 ≤ α i) :
    SupermodularOn (fun x : ι → ℝ => ∏ i, x i ^ α i) {x | 0 ≤ x} := by
  refine (corollary_2_6_3 (X := {x : ι → ℝ | 0 ≤ x}) (f := fun i x => x i ^ α i) ?_ Finset.univ
    (fun i _ x hx => Real.rpow_nonneg (hx i) _)
    (fun i _ x hx y _ hxy => Real.rpow_le_rpow (hx i) (Pi.le_def.1 hxy i) (hα i))
    fun i _ => (valuationOn_coord i (fun a => a ^ α i) _).1).2.2
  exact ⟨fun x hx y _ => (show (0 : ι → ℝ) ≤ x ⊔ y from le_sup_of_le_left hx),
    fun x hx y hy => (show (0 : ι → ℝ) ≤ x ⊓ y from le_inf hx hy)⟩

/-! ### Minima -/

/-- **Example 2.6.2(f)**, general form (Topkis, p. 46): the minimum of finitely many increasing
(all of them decreasing) functions `fᵢ` of the single coordinates is supermodular. The coordinates
may lie in any chains. -/
theorem example_2_6_2_f {ι : Type*} [Fintype ι] [Nonempty ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {f : ∀ i, X i → ℝ} (h : (∀ i, Monotone (f i)) ∨ ∀ i, Antitone (f i)) :
    SupermodularOn (fun x : ∀ i, X i => Finset.univ.inf' Finset.univ_nonempty fun i => f i (x i))
      Set.univ := by
  set F : (∀ i, X i) → ℝ := fun x => Finset.univ.inf' Finset.univ_nonempty fun i => f i (x i)
    with hF
  have hle : ∀ x i, F x ≤ f i (x i) := fun x i =>
    Finset.inf'_le (fun i => f i (x i)) (Finset.mem_univ i)
  rcases h with h | h
  · have hmono : Monotone F := fun x y hxy => Finset.le_inf' _ _ fun i _ =>
      (hle x i).trans (h i (hxy i))
    intro x _ y _
    have h1 : F x ⊓ F y ≤ F (x ⊓ y) := by
      refine Finset.le_inf' _ _ fun i _ => ?_
      rw [Pi.inf_apply, (h i).map_inf]
      exact inf_le_inf (hle x i) (hle y i)
    have h2 := sup_le (hmono (le_sup_left : x ≤ x ⊔ y)) (hmono (le_sup_right : y ≤ x ⊔ y))
    have h3 : F x ⊓ F y + F x ⊔ F y = F x + F y := min_add_max _ _
    linarith
  · have hanti : Antitone F := fun x y hxy => Finset.le_inf' _ _ fun i _ =>
      (hle y i).trans (h i (hxy i))
    intro x _ y _
    have h1 : F x ⊓ F y ≤ F (x ⊔ y) := by
      refine Finset.le_inf' _ _ fun i _ => ?_
      rw [Pi.sup_apply, (h i).map_sup]
      exact inf_le_inf (hle x i) (hle y i)
    have h2 := sup_le (hanti (inf_le_left : x ⊓ y ≤ x)) (hanti (inf_le_right : x ⊓ y ≤ y))
    have h3 : F x ⊓ F y + F x ⊔ F y = F x + F y := min_add_max _ _
    linarith

/-- **Example 2.6.2(f)** (Topkis, p. 46): the utility function for perfect complements,
`min {αᵢ xᵢ}` with all `αᵢ ≥ 0` (all `αᵢ ≤ 0`), is supermodular on `ℝⁿ`, for `n ≥ 1`. -/
theorem example_2_6_2_f_perfect_complements {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → ℝ}
    (h : (∀ i, 0 ≤ α i) ∨ ∀ i, α i ≤ 0) : SupermodularOn
      (fun x : ι → ℝ => Finset.univ.inf' Finset.univ_nonempty fun i => α i * x i) Set.univ :=
  example_2_6_2_f (f := fun i a => α i * a) (h.imp
    (fun h i _ _ hab => mul_le_mul_of_nonneg_left hab (h i))
    fun h i _ _ hab => mul_le_mul_of_nonpos_left hab (h i))

/-! ### Distances -/

/-- A concave function of the difference of two real variables satisfies the supermodular
inequality. -/
theorem concave_sub_le_sup_inf {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) (a b c d : ℝ) :
    φ (a - b) + φ (c - d) ≤ φ (a ⊔ c - b ⊔ d) + φ (a ⊓ c - b ⊓ d) := by
  have key : ∀ a b c d : ℝ, a ≤ c → d ≤ b → φ (a - b) + φ (c - d) ≤ φ (c - b) + φ (a - d) := by
    intro a b c d h1 h2
    have := convexOn_increment hφ.neg (p := a - b) (q := a - d) (d := c - a) trivial trivial
      (by linarith) (by linarith)
    rw [show a - b + (c - a) = c - b by ring, show a - d + (c - a) = c - d by ring] at this
    simp only [Pi.neg_apply] at this
    linarith
  rcases le_total a c with h1 | h1 <;> rcases le_total b d with h2 | h2
  · rw [sup_eq_right.2 h1, sup_eq_right.2 h2, inf_eq_left.2 h1, inf_eq_left.2 h2]; linarith
  · rw [sup_eq_right.2 h1, sup_eq_left.2 h2, inf_eq_left.2 h1, inf_eq_right.2 h2]
    exact key a b c d h1 h2
  · rw [sup_eq_left.2 h1, sup_eq_right.2 h2, inf_eq_right.2 h1, inf_eq_left.2 h2]
    linarith [key c d a b h1 h2]
  · rw [sup_eq_left.2 h1, sup_eq_left.2 h2, inf_eq_right.2 h1, inf_eq_right.2 h2]

/-- For concave `φᵢ`, the function `∑ φᵢ (xᵢ - zᵢ)` is supermodular in `(x, z)`. -/
theorem supermodularOn_sum_concave_sub {ι : Type*} [Fintype ι] {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, ConcaveOn ℝ Set.univ (φ i)) :
    SupermodularOn (fun p : (ι → ℝ) × (ι → ℝ) => ∑ i, φ i (p.1 i - p.2 i)) Set.univ :=
  supermodularOn_sum Finset.univ fun i _ p _ q _ =>
    concave_sub_le_sup_inf (hφ i) (p.1 i) (p.2 i) (q.1 i) (q.2 i)

/-- **Example 2.6.2(g)** (Topkis, p. 46): `-∑ |xᵢ - zᵢ|` is supermodular in `(x, z)`. -/
theorem example_2_6_2_g {ι : Type*} [Fintype ι] :
    SupermodularOn (fun p : (ι → ℝ) × (ι → ℝ) => -∑ i, |p.1 i - p.2 i|) Set.univ := by
  have h : ConcaveOn ℝ Set.univ fun a : ℝ => -|a| := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
    have := abs_add_le (a * x) (b * y)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at this
    simp only [smul_eq_mul]
    linarith
  simpa using supermodularOn_sum_concave_sub (φ := fun _ : ι => fun a => -|a|) fun _ => h

/-- **Example 2.6.2(h)** (Topkis, p. 46): `-|x - z|² = -∑ (xᵢ - zᵢ)²` is supermodular in
`(x, z)`. -/
theorem example_2_6_2_h {ι : Type*} [Fintype ι] :
    SupermodularOn (fun p : (ι → ℝ) × (ι → ℝ) => -∑ i, (p.1 i - p.2 i) ^ 2) Set.univ := by
  have h : ConcaveOn ℝ Set.univ fun a : ℝ => -a ^ 2 := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have e : a = 1 - b := by linarith
    subst e
    simp only [smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  simpa using supermodularOn_sum_concave_sub (φ := fun _ : ι => fun a => -a ^ 2) fun _ => h

/-- **Example 2.6.2(h)**, the remark in parentheses (Topkis, p. 46): for `n ≥ 2` the negative of the
Euclidean distance, `-(∑ (xᵢ - zᵢ)²)^(1/2)`, is not supermodular in `(x, z)`. -/
theorem example_2_6_2_h_distance {n : ℕ} (hn : 2 ≤ n) : ¬ SupermodularOn
    (fun p : (Fin n → ℝ) × (Fin n → ℝ) => -Real.sqrt (∑ i, (p.1 i - p.2 i) ^ 2)) Set.univ := by
  intro h
  set i : Fin n := ⟨0, by omega⟩
  set j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  -- compare the points `uⁱ` and `-uʲ`, with `z = 0`; one of the four distances is `0`
  have hs : ∀ (k : Fin n) (c : ℝ),
      ∑ l, ((Pi.single k c : Fin n → ℝ) l - (0 : Fin n → ℝ) l) ^ 2 = c ^ 2 := by
    intro k c
    rw [Finset.sum_eq_single k (fun l _ hl => by simp [hl]) (by simp)]
    simp
  have h1 := h (Set.mem_univ ((Pi.single i 1 + Pi.single j (-1) : Fin n → ℝ), (0 : Fin n → ℝ)))
    (Set.mem_univ ((0 : Fin n → ℝ), (0 : Fin n → ℝ)))
  have e1 : (Pi.single i 1 + Pi.single j (-1) : Fin n → ℝ) ⊔ 0 = Pi.single i 1 := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]
  have e2 : (Pi.single i 1 + Pi.single j (-1) : Fin n → ℝ) ⊓ 0 = Pi.single j (-1) := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]
  have e3 : ∑ l, ((Pi.single i 1 + Pi.single j (-1) : Fin n → ℝ) l - (0 : Fin n → ℝ) l) ^ 2 =
      2 := by
    rw [← Finset.sum_subset (Finset.subset_univ {i, j}) (fun l _ hl => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      simp [hl.1, hl.2]), Finset.sum_pair hij]
    simp [hij, hij.symm]
    norm_num
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, e1, e2, e3, hs, sup_idem, inf_idem] at h1
  have e4 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  simp at h1
  linarith

/-- Supermodular functions on `ℝⁿ` need not have any regularity (Topkis, p. 47, text): for `n ≥ 1`
there is one that is continuous at no point. -/
theorem claim_2_6_no_regularity {n : ℕ} (hn : 1 ≤ n) :
    ∃ f : (Fin n → ℝ) → ℝ, SupermodularOn f Set.univ ∧ ∀ x, ¬ ContinuousAt f x := by
  obtain ⟨g, hg⟩ := exists_additive_nowhere_continuous
  set i : Fin n := ⟨0, by omega⟩
  refine ⟨fun x => g (x i), (valuationOn_coord i g _).1, fun x hx => hg (x i) ?_⟩
  have h1 : ContinuousAt (fun a : ℝ => Function.update x i a) (x i) := by fun_prop
  have h2 : ContinuousAt (fun a : ℝ => g (Function.update x i a i)) (x i) :=
    ContinuousAt.comp (f := fun a : ℝ => Function.update x i a)
      (g := fun x : Fin n → ℝ => g (x i))
      (by rw [Function.update_eq_self]; exact hx) h1
  simpa using h2

/-! ### Example 2.6.3 -/

/-- **Example 2.6.3** (Topkis, p. 50): if the consumer's utility `f` is supermodular on the
sublattice `X` of `ℝⁿ`, then with `t = -p` the net value `f x + t · x` is supermodular in `(x, t)`
on `X × ℝⁿ`. -/
theorem example_2_6_3 {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hf : SupermodularOn f X) : SupermodularOn
      (fun p : (ι → ℝ) × (ι → ℝ) => f p.1 + ∑ i, p.2 i * p.1 i) (X ×ˢ Set.univ) := by
  refine lemma_2_6_1_b (fun p hp q hq => hf hp.1 hq.1) ?_
  have := (example_2_6_2_d (ι := ι)).mono (Set.subset_univ (X ×ˢ Set.univ))
  simpa only [mul_comm] using this

/-- The remaining claims of **Example 2.6.3** (Topkis, p. 50): the products are complementary, and
at each price vector `p` the net value `f x - p · x` is supermodular in `x`. -/
theorem example_2_6_3_net_value {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    {X : Set (ι → ℝ)} (hf : SupermodularOn f X) (p : ι → ℝ) :
    IncreasingDiffPiOn f X ∧ SupermodularOn (fun x => f x - ∑ i, p i * x i) X :=
  ⟨theorem_2_6_1 hf, hf.sub (valuationOn_linear p X).2⟩

/-! ### Example 2.6.5 -/

/-- **Example 2.6.5** (Topkis, p. 58): on `X = [1, ∞) × [1, ∞)` the function `f x = x₁ + x₂` is
strictly increasing and supermodular, and `log` is strictly increasing on the positive numbers, but
`h x = log (x₁ + x₂)` is not supermodular on `X`. Indeed it is strictly submodular. -/
theorem example_2_6_5 : StrictMono (fun x : ℝ × ℝ => x.1 + x.2) ∧
    SupermodularOn (fun x : ℝ × ℝ => x.1 + x.2) (Set.Ici 1 ×ˢ Set.Ici 1) ∧
    StrictMonoOn Real.log (Set.Ioi 0) ∧
    StrictSubmodularOn (fun x : ℝ × ℝ => Real.log (x.1 + x.2)) (Set.Ici 1 ×ˢ Set.Ici 1) ∧
    ¬ SupermodularOn (fun x : ℝ × ℝ => Real.log (x.1 + x.2)) (Set.Ici 1 ×ˢ Set.Ici 1) := by
  have hstrict : StrictSubmodularOn (fun x : ℝ × ℝ => Real.log (x.1 + x.2))
      (Set.Ici 1 ×ˢ Set.Ici 1) := by
    refine (corollary_2_6_1_prod_strictSubmodular (f := fun a b => Real.log (a + b))).2 ?_
    rw [strictDecreasingDiffOn_iff]
    rintro x y s t hxy hst ⟨hx, hs⟩ ⟨hy, _⟩ ⟨_, ht⟩ _
    simp only [Set.mem_Ici] at hx hs hy ht
    have h1 : Real.log ((y + t) * (x + s)) < Real.log ((x + t) * (y + s)) :=
      Real.log_lt_log (by positivity) (by nlinarith [mul_pos (sub_pos.2 hxy) (sub_pos.2 hst)])
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at h1
    linarith
  refine ⟨fun x y hxy => ?_, fun x _ y _ => ?_, Real.strictMonoOn_log, hstrict, fun h => ?_⟩
  · rcases Prod.lt_iff.1 hxy with h | h
    · exact add_lt_add_of_lt_of_le h.1 h.2
    · exact add_lt_add_of_le_of_lt h.1 h.2
  · have h1 : x.1 ⊔ y.1 + x.1 ⊓ y.1 = x.1 + y.1 := max_add_min _ _
    have h2 : x.2 ⊔ y.2 + x.2 ⊓ y.2 = x.2 + y.2 := max_add_min _ _
    simp only [Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf]
    linarith
  · have a1 : ((2 : ℝ), (1 : ℝ)) ∈ Set.Ici (1 : ℝ) ×ˢ Set.Ici (1 : ℝ) := by
      constructor <;> norm_num
    have a2 : ((1 : ℝ), (2 : ℝ)) ∈ Set.Ici (1 : ℝ) ×ˢ Set.Ici (1 : ℝ) := by
      constructor <;> norm_num
    have h1 := h a1 a2
    have h2 := strictSubmodularOn_iff.1 hstrict a1 a2 (by simp) (by simp)
    linarith

/-- The derivative used in **Example 2.6.5** (Topkis, p. 58):
`∂² log (x₁ + x₂) / ∂x₁ ∂x₂ = -1 / (x₁ + x₂)²`, which is negative. -/
theorem example_2_6_5_deriv {x₁ x₂ : ℝ} (h₁ : 1 ≤ x₁) (h₂ : 1 ≤ x₂) :
    deriv (fun b => deriv (fun a => Real.log (a + b)) x₁) x₂ = -1 / (x₁ + x₂) ^ 2 ∧
      -1 / (x₁ + x₂) ^ 2 < 0 := by
  have hpos : 0 < x₁ + x₂ := by linarith
  refine ⟨?_, div_neg_of_neg_of_pos (by norm_num) (by positivity)⟩
  have h1 : ∀ᶠ b in nhds x₂, deriv (fun a => Real.log (a + b)) x₁ = (x₁ + b)⁻¹ := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < x₂ by linarith)] with b hb
    have h := ((hasDerivAt_id x₁).add_const b).log (by simp only [id]; linarith)
    simpa using h.deriv
  rw [Filter.EventuallyEq.deriv_eq h1]
  have h : HasDerivAt (fun b => (x₁ + b)⁻¹) (-1 / (x₁ + x₂) ^ 2) x₂ :=
    ((hasDerivAt_id x₂).const_add x₁).inv (by simp only [id]; exact hpos.ne')
  exact h.deriv

end Topkis.SupermodularFunctions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Cost functions: cost complementarity, economies of scope, supportability

Topkis, *Supermodularity and Complementarity*, pp. 53-55. The production vectors are the
nonnegative vectors `x : ι → ℝ` for a finite set `ι` of products, and `c` is a cost function.

* Weak cost complementarity is submodularity for `x ≥ 0`
  (`claim_2_6_weakCostComplementarity_iff_submodular`); cost complementarity is submodularity of
  `c (x + y)` in `(x, y)` (`claim_2_6_costComplementarity_iff`).
* With continuity, cost complementarity is submodularity together with concavity in each component
  (`claim_2_6_costComplementarity_iff_concave`).
* Lemma 2.6.3: with continuity and `c 0 ≥ 0`, cost complementarity implies supportability. The
  proof adds one product at a time, as the book's price vector does. Without continuity the
  conclusion fails (`lemma_2_6_3_continuity_needed`).
* The claims for twice differentiable `c` use the partial derivatives of `DerivativeCriteria`,
  taken at all `x ≥ 0`, or only at `x > 0` for a `c` that is continuous for `x ≥ 0`.
-/

namespace Topkis.SupermodularFunctions

/-! ### Definitions -/

/-- **Weak cost complementarity** (Topkis, p. 53): inequality (2.6.1) for nonnegative vectors such
that `y i > 0` implies `z i = 0`. -/
def WeakCostComplementarity {ι : Type*} (c : (ι → ℝ) → ℝ) : Prop :=
  ∀ x y z : ι → ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → (∀ i, 0 < y i → z i = 0) →
    c (x + y + z) - c (x + z) ≤ c (x + y) - c x

/-- **Cost complementarity** (Topkis, p. 53): inequality (2.6.1) for all nonnegative vectors. -/
def CostComplementarity {ι : Type*} (c : (ι → ℝ) → ℝ) : Prop :=
  ∀ x y z : ι → ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → c (x + y + z) - c (x + z) ≤ c (x + y) - c x

/-- **Economies of scope** (Topkis, p. 54). -/
def EconomiesOfScope {ι : Type*} (c : (ι → ℝ) → ℝ) : Prop :=
  ∀ x y : ι → ℝ, 0 ≤ x → 0 ≤ y → x ⊓ y = 0 → c (x + y) ≤ c x + c y

/-- A cost function is **supportable** (Topkis, p. 54): for each production vector `x ≠ 0` there are
prices at which the profit is zero at `x` and not positive at any smaller production vector. -/
def Supportable {ι : Type*} [Fintype ι] (c : (ι → ℝ) → ℝ) : Prop :=
  ∀ x : ι → ℝ, 0 ≤ x → x ≠ 0 → ∃ p : ι → ℝ, ∑ i, p i * x i = c x ∧
    ∀ y : ι → ℝ, 0 ≤ y → y ≤ x → ∑ i, p i * y i ≤ c y

/-- The nonnegative orthant as a box. -/
theorem orthant_eq_box {ι : Type*} :
    {x : ι → ℝ | 0 ≤ x} = Set.univ.pi fun _ => Set.Ici (0 : ℝ) := by
  ext x
  simp [Pi.le_def]

/-! ### Weak cost complementarity -/

/-- The remark after (2.6.1) (Topkis, p. 53): if `y i > 0` implies `z i = 0`, then
`y ⊔ z = y + z` and `y ⊓ z = 0`. -/
theorem claim_2_6_disjoint_support {ι : Type*} {y z : ι → ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : ∀ i, 0 < y i → z i = 0) : y ⊔ z = y + z ∧ y ⊓ z = 0 := by
  constructor <;> funext i <;> rcases (Pi.le_def.1 hy i).eq_or_lt with h0 | h0
  · have h1 : y i = 0 := h0.symm
    simpa [h1] using hz i
  · simpa [h i h0] using hy i
  · have h1 : y i = 0 := h0.symm
    simpa [h1] using hz i
  · simpa [h i h0] using hy i

/-- Cost complementarity implies weak cost complementarity (Topkis, p. 54). -/
theorem CostComplementarity.weak {ι : Type*} {c : (ι → ℝ) → ℝ} (h : CostComplementarity c) :
    WeakCostComplementarity c := fun x y z hx hy hz _ => h x y z hx hy hz

/-- Weak cost complementarity is submodularity of the cost function for `x ≥ 0` (Topkis, p. 53). -/
theorem claim_2_6_weakCostComplementarity_iff_submodular {ι : Type*} {c : (ι → ℝ) → ℝ} :
    WeakCostComplementarity c ↔ SubmodularOn c {x | 0 ≤ x} := by
  rw [submodularOn_iff]
  constructor
  · intro h u hu v hv
    have hu' : (0 : ι → ℝ) ≤ u := hu
    have hv' : (0 : ι → ℝ) ≤ v := hv
    have := h (u ⊓ v) (u - u ⊓ v) (v - u ⊓ v) (le_inf hu' hv') (sub_nonneg.2 inf_le_left)
      (sub_nonneg.2 inf_le_right) (fun i hi => by
        simp only [Pi.sub_apply, Pi.inf_apply] at hi ⊢
        rcases le_total (u i) (v i) with h1 | h1
        · rw [inf_eq_left.2 h1] at hi; linarith
        · rw [inf_eq_right.2 h1, sub_self])
    have e : u ⊓ v + (u - u ⊓ v) + (v - u ⊓ v) = u ⊔ v := by
      have := inf_add_sup u v
      rw [← sub_eq_zero] at this ⊢
      rw [← neg_eq_zero, ← this]
      abel
    rw [e, add_sub_cancel, add_sub_cancel] at this
    linarith
  · intro h x y z hx hy hz hyz
    obtain ⟨e1, e2⟩ := claim_2_6_disjoint_support hy hz hyz
    have := h (x := x + y) (add_nonneg hx hy) (y := x + z) (add_nonneg hx hz)
    rw [← add_sup, ← add_inf, e1, e2, add_zero, ← add_assoc] at this
    linarith

/-- Weak cost complementarity is the property of decreasing differences for `x ≥ 0`
(Topkis, p. 53). -/
theorem claim_2_6_weakCostComplementarity_iff_decreasingDiff {ι : Type*} [Finite ι]
    [DecidableEq ι] {c : (ι → ℝ) → ℝ} :
    WeakCostComplementarity c ↔ DecreasingDiffPiOn c {x | 0 ≤ x} := by
  rw [claim_2_6_weakCostComplementarity_iff_submodular, orthant_eq_box]
  exact corollary_2_6_1_box_submodular

/-- It is enough to add units of a single other product in the definition of weak cost
complementarity (Topkis, p. 53). -/
theorem claim_2_6_weakCostComplementarity_iff_unit {ι : Type*} [Finite ι] [DecidableEq ι]
    {c : (ι → ℝ) → ℝ} : WeakCostComplementarity c ↔ ∀ x y : ι → ℝ, 0 ≤ x → 0 ≤ y → ∀ i, y i = 0 →
      ∀ ε > (0 : ℝ), c (x + y + Pi.single i ε) - c (x + Pi.single i ε) ≤ c (x + y) - c x := by
  constructor
  · intro h x y hx hy i hi ε hε
    refine h x y (Pi.single i ε) hx hy (Pi.single_nonneg.2 hε.le) fun k hk => ?_
    have : k ≠ i := fun e => by rw [e, hi] at hk; exact lt_irrefl _ hk
    simp [this]
  · intro h
    rw [claim_2_6_weakCostComplementarity_iff_decreasingDiff, orthant_eq_box, DecreasingDiffPiOn,
      increasingDiffPiOn_box_iff]
    intro i j hij z hz a ha a' ha' haa b hb b' hb' hbb
    rcases hbb.eq_or_lt with rfl | hbb
    · simp
    have hmem : Function.update (Function.update z i a) j b ∈
        Set.univ.pi fun _ => Set.Ici (0 : ℝ) :=
      update_mem_box (update_mem_box hz ha) hb
    have := h (Function.update (Function.update z i a) j b) (Pi.single i (a' - a))
      (fun k => hmem k trivial) (Pi.single_nonneg.2 (sub_nonneg.2 haa)) j (by simp [hij.symm])
      (b' - b) (sub_pos.2 hbb)
    have e : ∀ p q : ℝ, Function.update (Function.update z i a) j b + Pi.single i (p - a) +
        Pi.single j (q - b) = Function.update (Function.update z i p) j q := by
      intro p q
      funext k
      by_cases hkj : k = j
      · subst hkj; simp [hij.symm]
      · by_cases hki : k = i
        · subst hki; simp [hkj]
        · simp [hkj, hki]
    have e1 := e a' b'
    have e2 := e a b'
    have e3 := e a' b
    simp only [sub_self, Pi.single_zero, add_zero] at e2 e3
    rw [e1, e2, e3] at this
    linarith

/-- For a cost function with second partial derivatives at all `x ≥ 0`, weak cost complementarity
means that the mixed ones are nonpositive (Topkis, p. 53). -/
theorem claim_2_6_weakCostComplementarity_deriv {ι : Type*} [Finite ι] [DecidableEq ι]
    {c : (ι → ℝ) → ℝ}
    (hd : ∀ i, ∀ x : ι → ℝ, 0 ≤ x →
      DifferentiableAt ℝ (fun a => c (Function.update x i a)) (x i))
    (hd2 : ∀ ⦃i j⦄, i ≠ j → ∀ x : ι → ℝ, 0 ≤ x →
      DifferentiableAt ℝ (fun b => partialDeriv c i (Function.update x j b)) (x j)) :
    WeakCostComplementarity c ↔ ∀ ⦃i j : ι⦄, i ≠ j → ∀ x : ι → ℝ, 0 ≤ x →
      partialDeriv (partialDeriv c i) j x ≤ 0 := by
  have hb : ∀ x : ι → ℝ, x ∈ Set.univ.pi (fun _ : ι => Set.Ici (0 : ℝ)) ↔ 0 ≤ x := fun x => by
    rw [← orthant_eq_box]; rfl
  rw [claim_2_6_weakCostComplementarity_iff_submodular, orthant_eq_box,
    claim_2_6_submodular_deriv2 (fun _ => convex_Ici 0) (by simp)
      (fun i x hx => hd i x ((hb x).1 hx)) fun i j hij x hx => hd2 hij x ((hb x).1 hx)]
  simp only [hb]

/-- The same criterion with the derivatives at `x > 0` only, for a cost function that is continuous
for `x ≥ 0` (Topkis, p. 53). -/
theorem claim_2_6_weakCostComplementarity_deriv_interior {ι : Type*} [Finite ι] [DecidableEq ι]
    {c : (ι → ℝ) → ℝ} (hc : ContinuousOn c {x | 0 ≤ x})
    (hd : ∀ i, ∀ x : ι → ℝ, (∀ k, 0 < x k) →
      DifferentiableAt ℝ (fun a => c (Function.update x i a)) (x i))
    (hd2 : ∀ ⦃i j⦄, i ≠ j → ∀ x : ι → ℝ, (∀ k, 0 < x k) →
      DifferentiableAt ℝ (fun b => partialDeriv c i (Function.update x j b)) (x j)) :
    WeakCostComplementarity c ↔ ∀ ⦃i j : ι⦄, i ≠ j → ∀ x : ι → ℝ, (∀ k, 0 < x k) →
      partialDeriv (partialDeriv c i) j x ≤ 0 := by
  have hb : ∀ x : ι → ℝ, x ∈ Set.univ.pi (fun _ : ι => interior (Set.Ici (0 : ℝ))) ↔
      ∀ k, 0 < x k := fun x => by simp
  rw [orthant_eq_box] at hc
  rw [claim_2_6_weakCostComplementarity_iff_decreasingDiff, orthant_eq_box, DecreasingDiffPiOn,
    claim_2_6_deriv2_interior (f := fun x => -c x) (fun _ => convex_Ici 0) (by simp) hc.neg
      (fun i x hx => (hd i x ((hb x).1 hx)).neg) fun i j hij x hx => by
        rw [partialDeriv_neg]
        exact (hd2 hij x ((hb x).1 hx)).neg]
  simp only [hb, partialDeriv_neg, Left.nonneg_neg_iff]

/-! ### Cost complementarity -/

/-- Cost complementarity is submodularity of `c (x + y)` in `(x, y)` for `x ≥ 0` and `y ≥ 0`
(Topkis, p. 53). -/
theorem claim_2_6_costComplementarity_iff {ι : Type*} {c : (ι → ℝ) → ℝ} :
    CostComplementarity c ↔ SubmodularOn (fun p : (ι → ℝ) × (ι → ℝ) => c (p.1 + p.2))
      ({x | 0 ≤ x} ×ˢ {y | 0 ≤ y}) := by
  rw [submodularOn_iff]
  constructor
  · rintro h ⟨u, v⟩ ⟨hu, hv⟩ ⟨u', v'⟩ ⟨hu', hv'⟩
    replace hu : (0 : ι → ℝ) ≤ u := hu
    replace hv : (0 : ι → ℝ) ≤ v := hv
    replace hu' : (0 : ι → ℝ) ≤ u' := hu'
    replace hv' : (0 : ι → ℝ) ≤ v' := hv'
    have := h (u ⊓ u' + v ⊓ v') (u - u ⊓ u' + (v - v ⊓ v')) (u' - u ⊓ u' + (v' - v ⊓ v'))
      (add_nonneg (le_inf hu hu') (le_inf hv hv'))
      (add_nonneg (sub_nonneg.2 inf_le_left) (sub_nonneg.2 inf_le_left))
      (add_nonneg (sub_nonneg.2 inf_le_right) (sub_nonneg.2 inf_le_right))
    have s1 : u ⊔ u' = u + u' - u ⊓ u' := by rw [← inf_add_sup u u', add_sub_cancel_left]
    have s2 : v ⊔ v' = v + v' - v ⊓ v' := by rw [← inf_add_sup v v', add_sub_cancel_left]
    have e1 : u ⊓ u' + v ⊓ v' + (u - u ⊓ u' + (v - v ⊓ v')) = u + v := by abel
    have e2 : u ⊓ u' + v ⊓ v' + (u' - u ⊓ u' + (v' - v ⊓ v')) = u' + v' := by abel
    have e3 : u + v + (u' - u ⊓ u' + (v' - v ⊓ v')) = u ⊔ u' + v ⊔ v' := by
      rw [s1, s2]; abel
    rw [e1, e2, e3] at this
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    linarith
  · intro h x y z hx hy hz
    have := h (x := (x + y, 0)) ⟨add_nonneg hx hy, le_refl (0 : ι → ℝ)⟩ (y := (x, z)) ⟨hx, hz⟩
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 (le_add_of_nonneg_right hy),
      inf_eq_right.2 (le_add_of_nonneg_right hy), sup_eq_right.2 hz, inf_eq_left.2 hz,
      add_zero] at this
    linarith

/-- Cost complementarity implies that the cost function is submodular for `x ≥ 0`
(Topkis, p. 53). -/
theorem claim_2_6_costComplementarity_submodular {ι : Type*} {c : (ι → ℝ) → ℝ}
    (h : CostComplementarity c) : SubmodularOn c {x | 0 ≤ x} :=
  claim_2_6_weakCostComplementarity_iff_submodular.1 h.weak

/-- Cost complementarity gives concavity in a component in which the cost function is
continuous. -/
theorem CostComplementarity.concaveOn_update {ι : Type*} [DecidableEq ι] {c : (ι → ℝ) → ℝ}
    (h : CostComplementarity c) {x : ι → ℝ} (hx : 0 ≤ x) {i : ι}
    (hc : ContinuousOn (fun a => c (Function.update x i a)) (Set.Ici 0)) :
    ConcaveOn ℝ (Set.Ici 0) fun a => c (Function.update x i a) := by
  refine neg_convexOn_iff.1 (convexOn_of_midpoint (convex_Ici 0)
    (hc.neg.mono interior_subset) fun y hy z _ hyz => ?_)
  have hx' : 0 ≤ Function.update x i y := fun k => by
    by_cases hk : k = i
    · subst hk; simpa using hy
    · simpa [hk] using hx k
  have hs : (0 : ι → ℝ) ≤ Pi.single i ((z - y) / 2) := Pi.single_nonneg.2 (by linarith)
  have := h _ _ _ hx' hs hs
  have e1 : Function.update x i y + Pi.single i ((z - y) / 2) =
      Function.update x i ((y + z) / 2) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp; ring
    · simp [hk]
  have e2 : Function.update x i ((y + z) / 2) + Pi.single i ((z - y) / 2) =
      Function.update x i z := by
    funext k
    by_cases hk : k = i
    · subst hk; simp; ring
    · simp [hk]
  rw [e1, e2] at this
  simp only [Pi.neg_apply]
  linarith

/-- Restriction of a continuous cost function to one component. -/
theorem continuousOn_update_orthant {ι : Type*} [DecidableEq ι] {c : (ι → ℝ) → ℝ}
    (hc : ContinuousOn c {x | 0 ≤ x}) {x : ι → ℝ} (hx : 0 ≤ x) (i : ι) :
    ContinuousOn (fun a => c (Function.update x i a)) (Set.Ici 0) := by
  refine hc.comp (f := fun a : ℝ => Function.update x i a) (by fun_prop) fun a ha k => ?_
  by_cases hk : k = i
  · subst hk; simpa using ha
  · simpa [hk] using hx k

/-- Cost complementarity and continuity imply that the cost function is concave in each component
(Topkis, p. 53). -/
theorem claim_2_6_costComplementarity_concave {ι : Type*} [DecidableEq ι] {c : (ι → ℝ) → ℝ}
    (h : CostComplementarity c) (hc : ContinuousOn c {x | 0 ≤ x}) {x : ι → ℝ} (hx : 0 ≤ x)
    (i : ι) : ConcaveOn ℝ (Set.Ici 0) fun a => c (Function.update x i a) :=
  h.concaveOn_update hx (continuousOn_update_orthant hc hx i)

/-- Conversely, a cost function that is submodular and concave in each component exhibits cost
complementarity (Topkis, p. 53). No continuity is needed. -/
theorem claim_2_6_costComplementarity_of_concave {ι : Type*} [Finite ι] [DecidableEq ι]
    {c : (ι → ℝ) → ℝ} (hs : SubmodularOn c {x | 0 ≤ x})
    (hcv : ∀ x : ι → ℝ, 0 ≤ x → ∀ i,
      ConcaveOn ℝ (Set.Ici 0) fun a => c (Function.update x i a)) : CostComplementarity c := by
  intro x y z hx hy hz
  rw [orthant_eq_box] at hs
  have hb : ∀ x : ι → ℝ, 0 ≤ x → x ∈ Set.univ.pi (fun _ : ι => Set.Ici (0 : ℝ)) :=
    fun x hx k _ => hx k
  have := increment_le_of_increasingDiff_convex (G := fun x => -c x) (theorem_2_6_1 hs)
    (fun i w hw => (hcv w (fun k => hw k trivial) i).neg) (u := x) (v := x + z) (δ := y)
    (hb _ hx) (hb _ (add_nonneg hx hz)) (hb _ (add_nonneg hx hy))
    (hb _ (add_nonneg (add_nonneg hx hz) hy)) (le_add_of_nonneg_right hz) hy
  rw [add_right_comm x z y] at this
  linarith

/-- For a continuous cost function, cost complementarity is submodularity together with concavity
in each component (Topkis, p. 53). -/
theorem claim_2_6_costComplementarity_iff_concave {ι : Type*} [Finite ι] [DecidableEq ι]
    {c : (ι → ℝ) → ℝ} (hc : ContinuousOn c {x | 0 ≤ x}) :
    CostComplementarity c ↔ SubmodularOn c {x | 0 ≤ x} ∧ ∀ x : ι → ℝ, 0 ≤ x → ∀ i,
      ConcaveOn ℝ (Set.Ici 0) fun a => c (Function.update x i a) :=
  ⟨fun h => ⟨claim_2_6_costComplementarity_submodular h,
    fun _ hx i => claim_2_6_costComplementarity_concave h hc hx i⟩,
    fun h => claim_2_6_costComplementarity_of_concave h.1 h.2⟩

/-- For a cost function with second partial derivatives at all `x ≥ 0`, cost complementarity means
that all of them, not only the mixed ones, are nonpositive (Topkis, pp. 53-54). -/
theorem claim_2_6_costComplementarity_deriv {ι : Type*} [Finite ι] [DecidableEq ι]
    {c : (ι → ℝ) → ℝ}
    (hd : ∀ i, ∀ x : ι → ℝ, 0 ≤ x →
      DifferentiableAt ℝ (fun a => c (Function.update x i a)) (x i))
    (hd2 : ∀ i j, ∀ x : ι → ℝ, 0 ≤ x →
      DifferentiableAt ℝ (fun b => partialDeriv c i (Function.update x j b)) (x j)) :
    CostComplementarity c ↔ ∀ i j : ι, ∀ x : ι → ℝ, 0 ≤ x →
      partialDeriv (partialDeriv c i) j x ≤ 0 := by
  have hup : ∀ x : ι → ℝ, 0 ≤ x → ∀ i, ∀ a ∈ Set.Ici (0 : ℝ), 0 ≤ Function.update x i a := by
    intro x hx i a ha k
    by_cases hk : k = i
    · subst hk; simpa using ha
    · simpa [hk] using hx k
  -- the component function and its derivative
  have d1 : ∀ x : ι → ℝ, 0 ≤ x → ∀ i, ∀ a ∈ Set.Ici (0 : ℝ),
      DifferentiableAt ℝ (fun a => -c (Function.update x i a)) a := by
    intro x hx i a ha
    have := hd i _ (hup x hx i a ha)
    simp only [Function.update_idem, Function.update_self] at this
    exact this.neg
  have e1 : ∀ x : ι → ℝ, ∀ i, deriv (fun a => -c (Function.update x i a)) =
      fun a => -partialDeriv c i (Function.update x i a) := by
    intro x i
    funext a
    rw [partialDeriv_update]
    exact deriv.fun_neg
  have d2 : ∀ x : ι → ℝ, 0 ≤ x → ∀ i, ∀ a ∈ Set.Ici (0 : ℝ),
      DifferentiableAt ℝ (fun a => -partialDeriv c i (Function.update x i a)) a := by
    intro x hx i a ha
    have := hd2 i i _ (hup x hx i a ha)
    simp only [Function.update_idem, Function.update_self] at this
    exact this.neg
  have e2 : ∀ x : ι → ℝ, ∀ i a, deriv (fun a => -partialDeriv c i (Function.update x i a)) a =
      -partialDeriv (partialDeriv c i) i (Function.update x i a) := by
    intro x i a
    rw [partialDeriv_update (partialDeriv c i) i x a]
    exact deriv.fun_neg
  have hne : (interior (Set.Ici (0 : ℝ))).Nonempty := by simp
  have hconc : (∀ x : ι → ℝ, 0 ≤ x → ∀ i,
      ConcaveOn ℝ (Set.Ici 0) fun a => c (Function.update x i a)) ↔
      ∀ i, ∀ x : ι → ℝ, 0 ≤ x → partialDeriv (partialDeriv c i) i x ≤ 0 := by
    constructor
    · intro h i x hx
      have h1 : MonotoneOn (deriv fun a => -c (Function.update x i a)) (Set.Ici 0) :=
        ConvexOn.monotoneOn_deriv (h x hx i).neg (d1 x hx i)
      rw [e1] at h1
      have h2 := (monotoneOn_iff_deriv_nonneg (convex_Ici 0) hne (d2 x hx i)).1 h1 (x i) (hx i)
      rw [e2, Function.update_eq_self] at h2
      linarith
    · intro h x hx i
      refine neg_convexOn_iff.1 (MonotoneOn.convexOn_of_deriv (convex_Ici 0)
        (fun a ha => (d1 x hx i a ha).continuousAt.continuousWithinAt)
        (fun a ha => (d1 x hx i a (interior_subset ha)).differentiableWithinAt) ?_)
      refine MonotoneOn.mono (s := Set.Ici 0) ?_ interior_subset
      change MonotoneOn (deriv fun a => -c (Function.update x i a)) (Set.Ici 0)
      rw [e1]
      refine (monotoneOn_iff_deriv_nonneg (convex_Ici 0) hne (d2 x hx i)).2 fun a ha => ?_
      rw [e2]
      linarith [h i _ (hup x hx i a ha)]
  have hw := claim_2_6_weakCostComplementarity_deriv hd fun i j _ => hd2 i j
  constructor
  · intro h i j x hx
    by_cases hij : i = j
    · subst hij
      exact hconc.1 (fun x hx i => h.concaveOn_update hx fun a ha => by
        have h1 := (d1 x hx i a ha).neg.continuousAt.continuousWithinAt (s := Set.Ici 0)
        refine h1.congr (fun b _ => ?_) ?_ <;> simp) i x hx
    · exact hw.1 h.weak hij x hx
  · intro h
    exact claim_2_6_costComplementarity_of_concave
      (claim_2_6_weakCostComplementarity_iff_submodular.1 (hw.2 fun i j _ => h i j))
      (hconc.2 fun i => h i i)

/-! ### Subadditivity, economies of scope and natural monopoly -/

/-- A subadditive cost function exhibits economies of scope (Topkis, p. 54). -/
theorem claim_2_6_subadditive_economiesOfScope {ι : Type*} {c : (ι → ℝ) → ℝ}
    (h : SubadditiveOn c {x | 0 ≤ x}) : EconomiesOfScope c :=
  fun _ _ hx hy _ => subadditiveOn_iff.1 h hx hy

/-- If `c 0 = 0`, cost complementarity implies subadditivity (Topkis, p. 54); `c 0 ≥ 0` is
enough. -/
theorem claim_2_6_costComplementarity_subadditive {ι : Type*} {c : (ι → ℝ) → ℝ}
    (h : CostComplementarity c) (h0 : 0 ≤ c 0) : SubadditiveOn c {x | 0 ≤ x} :=
  subadditiveOn_iff.2 fun x hx y hy => by
    have := h 0 x y le_rfl hx hy
    rw [zero_add, zero_add] at this
    linarith

/-- If `c 0 = 0`, weak cost complementarity implies economies of scope (Topkis, p. 54); `c 0 ≥ 0` is
enough. -/
theorem claim_2_6_weakCostComplementarity_economiesOfScope {ι : Type*} {c : (ι → ℝ) → ℝ}
    (h : WeakCostComplementarity c) (h0 : 0 ≤ c 0) : EconomiesOfScope c := by
  intro x y hx hy hxy
  have := h 0 x y le_rfl hx hy fun i hi => by
    have h1 : x i ⊓ y i = 0 := congrFun hxy i
    rcases le_total (x i) (y i) with h2 | h2
    · rw [inf_eq_left.2 h2] at h1; linarith
    · rwa [inf_eq_right.2 h2] at h1
  rw [zero_add, zero_add] at this
  linarith

/-- **Natural monopoly** (Topkis, p. 54): if the common cost function of the firms is subadditive,
then one firm produces any total output at no greater cost than several firms together. -/
theorem claim_2_6_natural_monopoly {ι κ : Type*} {c : (ι → ℝ) → ℝ}
    (h : SubadditiveOn c {x | 0 ≤ x}) {s : Finset κ} (hs : s.Nonempty) (x : κ → ι → ℝ)
    (hx : ∀ k ∈ s, 0 ≤ x k) : c (∑ k ∈ s, x k) ≤ ∑ k ∈ s, c (x k) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton k => simp
  | cons k s hk hs ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have h1 := ih fun l hl => hx l (Finset.mem_cons_of_mem hl)
    have h2 := subadditiveOn_iff.1 h (hx k (Finset.mem_cons_self k s))
      (Finset.sum_nonneg fun l hl => hx l (Finset.mem_cons_of_mem hl))
    linarith

/-! ### Lemma 2.6.3 -/

/-- The construction behind Lemma 2.6.3: a submodular cost function that is concave in each
component, with `c 0 ≥ 0`, is supportable. The prices are built by adding one product at a time;
the price of a new product is the additional cost per unit. -/
theorem supportable_of_submodular_concave {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : (ι → ℝ) → ℝ} (hs : SubmodularOn c {x | 0 ≤ x})
    (hcv : ∀ x : ι → ℝ, 0 ≤ x → ∀ i, ConcaveOn ℝ (Set.Ici 0) fun a => c (Function.update x i a))
    (h0 : 0 ≤ c 0) : Supportable c := by
  rw [orthant_eq_box] at hs
  have hid : IncreasingDiffPiOn (fun x => -c x) (Set.univ.pi fun _ : ι => Set.Ici (0 : ℝ)) :=
    theorem_2_6_1 hs
  have hup : ∀ x : ι → ℝ, 0 ≤ x → ∀ i, ∀ a : ℝ, 0 ≤ a → 0 ≤ Function.update x i a := by
    intro x hx i a ha k
    by_cases hk : k = i
    · subst hk; simpa using ha
    · simpa [hk] using hx k
  have hsum : ∀ (p y : ι → ℝ) (i : ι) (q : ℝ), ∑ k, Function.update p i q k * y k =
      ∑ k, p k * Function.update y i 0 k + q * y i := by
    intro p y i q
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ) (fun k => p k * Function.update y i 0 k)
        (Finset.mem_univ i)]
    have : ∑ k ∈ Finset.univ.erase i, Function.update p i q k * y k =
        ∑ k ∈ Finset.univ.erase i, p k * Function.update y i 0 k :=
      Finset.sum_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
    rw [this]
    simp
    ring
  -- the bound on the additional cost of the units `y i` of product `i`
  have hstep : ∀ x y : ι → ℝ, 0 ≤ y → y ≤ x → ∀ i, 0 < x i →
      (c x - c (Function.update x i 0)) / x i * y i ≤ c y - c (Function.update y i 0) := by
    intro x y hy hyx i hi
    have hx : 0 ≤ x := hy.trans hyx
    have h1 := hid.step_le (i := i) (p := 0) (q := x i) (Set.mem_Ici.2 le_rfl) (hx i) (hx i)
      (u := y) (v := x) (fun k _ => hy k) (fun k _ => hx k) fun k _ => hyx k
    rw [Function.update_eq_self] at h1
    have h2 := (hcv y hy i).2 (Set.mem_Ici.2 (hx i)) (Set.mem_Ici.2 (le_refl (0 : ℝ)))
      (show 0 ≤ y i / x i from div_nonneg (hy i) hi.le)
      (show 0 ≤ 1 - y i / x i from sub_nonneg.2 ((div_le_one hi).2 (hyx i))) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ _ hi.ne',
      Function.update_eq_self] at h2
    have h3 := mul_le_mul_of_nonneg_left
      (show c x - c (Function.update x i 0) ≤
        c (Function.update y i (x i)) - c (Function.update y i 0) by linarith)
      (show 0 ≤ y i / x i from div_nonneg (hy i) hi.le)
    have e : (c x - c (Function.update x i 0)) / x i * y i =
        y i / x i * (c x - c (Function.update x i 0)) := by ring
    rw [e]
    linarith
  have key : ∀ s : Finset ι, ∀ x : ι → ℝ, 0 ≤ x → (∀ i, i ∉ s → x i = 0) → x ≠ 0 →
      ∃ p : ι → ℝ, ∑ i, p i * x i = c x ∧
        ∀ y : ι → ℝ, 0 ≤ y → y ≤ x → ∑ i, p i * y i ≤ c y := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun x _ hx0 hne => absurd (funext fun i => hx0 i (by simp)) hne
    | insert i s _ ih =>
      intro x hx hx0 hne
      by_cases hxi : x i = 0
      · refine ih x hx (fun k hk => ?_) hne
        by_cases hki : k = i
        · rw [hki, hxi]
        · exact hx0 k (by simp [hki, hk])
      have hpos : 0 < x i := lt_of_le_of_ne (hx i) (Ne.symm hxi)
      have hw := hup x hx i 0 le_rfl
      by_cases hw0 : Function.update x i 0 = 0
      · refine ⟨Function.update 0 i (c x / x i), ?_, fun y hy hyx => ?_⟩
        · rw [hsum]
          simp [div_mul_cancel₀ _ hxi]
        · rw [hsum]
          have hy0 : Function.update y i 0 = 0 := by
            refine le_antisymm ?_ (hup y hy i 0 le_rfl)
            rw [← hw0]
            intro k
            by_cases hk : k = i
            · subst hk; simp
            · simpa [hk] using hyx k
          have h1 := hstep x y hy hyx i hpos
          rw [hw0, hy0] at h1
          have h2 : c 0 / x i * y i ≤ c 0 := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
            exact mul_le_mul_of_nonneg_left (hyx i) h0
          have h3 : (c x - c 0) / x i * y i = c x / x i * y i - c 0 / x i * y i := by ring
          simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
          linarith
      · obtain ⟨p, hp1, hp2⟩ := ih _ hw (fun k hk => by
          by_cases hki : k = i
          · subst hki; simp
          · simpa [hki] using hx0 k (by simp [hki, hk])) hw0
        refine ⟨Function.update p i ((c x - c (Function.update x i 0)) / x i), ?_,
          fun y hy hyx => ?_⟩
        · rw [hsum, hp1, div_mul_cancel₀ _ hxi]
          ring
        · rw [hsum]
          have h1 := hp2 _ (hup y hy i 0 le_rfl) (fun k => by
            by_cases hk : k = i
            · subst hk; simp
            · simpa [hk] using hyx k)
          have h2 := hstep x y hy hyx i hpos
          linarith
  exact fun x hx hne => key Finset.univ x hx (fun i hi => absurd (Finset.mem_univ i) hi) hne

/-- **Lemma 2.6.3** (Topkis, p. 54, from Sharkey and Telser): if the cost function exhibits cost
complementarity, is continuous for `x ≥ 0`, and `c 0 ≥ 0`, then it is supportable. -/
theorem lemma_2_6_3 {ι : Type*} [Fintype ι] {c : (ι → ℝ) → ℝ} (h : CostComplementarity c)
    (hc : ContinuousOn c {x | 0 ≤ x}) (h0 : 0 ≤ c 0) : Supportable c := by
  classical
  exact supportable_of_submodular_concave (claim_2_6_costComplementarity_submodular h)
    (fun _ hx i => claim_2_6_costComplementarity_concave h hc hx i) h0

/-- An additive function that is continuous at no point cannot have `g t / t` decreasing on
`(0, 1]`. -/
theorem additive_ratio_not_antitone {g : ℝ →+ ℝ} (hg : ∀ x, ¬ ContinuousAt g x) :
    ¬ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t * g 1 ≤ g t := by
  intro h
  -- the inequality at `t` and at `1 - t` gives equality on `[0, 1]`
  have h1 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → g t = t * g 1 := by
    intro t h0 h1
    have a1 := h t h0 h1
    have a2 := h (1 - t) (by linarith) (by linarith)
    rw [map_sub] at a2
    linarith
  refine hg (1 / 2) ?_
  have h2 : ContinuousAt (fun t : ℝ => t * g 1) (1 / 2) := by fun_prop
  refine h2.congr ?_
  filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (1 : ℝ) / 2 < 1 by norm_num)] with t ht
  exact (h1 t ht.1.le ht.2.le).symm

/-- Without continuity, cost complementarity implies neither concavity in each component (Topkis,
p. 53) nor supportability, even for one product and `c 0 = 0`. So continuity cannot be dropped in
Lemma 2.6.3. -/
theorem lemma_2_6_3_continuity_needed : ∃ c : (Fin 1 → ℝ) → ℝ, CostComplementarity c ∧ c 0 = 0 ∧
    ¬ ConcaveOn ℝ (Set.Ici 0) (fun a => c (Function.update 0 0 a)) ∧ ¬ Supportable c := by
  obtain ⟨g, hg⟩ := exists_additive_nowhere_continuous
  refine ⟨fun x => g (x 0), fun x y z _ _ _ => ?_, by simp, ?_, fun h => ?_⟩
  · simp only [Pi.add_apply, map_add]
    linarith
  · simpa using not_concaveOn_of_nowhere_continuous hg (Y := Set.Ici 0) (by simp)
  · obtain ⟨p, h1, h2⟩ := h 1 zero_le_one one_ne_zero
    refine additive_ratio_not_antitone hg fun t ht0 ht1 => ?_
    have h3 := h2 (fun _ => t) (fun _ => ht0) fun _ => ht1
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.one_apply,
      mul_one] at h1 h3
    rw [← h1]
    linarith

/-- A concrete instance: with two products and the cost `c x = min (x₀ + x₁) 1`, all the hypotheses
of Lemma 2.6.3 hold, so this cost function is supportable. -/
theorem lemma_2_6_3_instance : CostComplementarity (fun x : Fin 2 → ℝ => min (x 0 + x 1) 1) ∧
    Supportable fun x : Fin 2 → ℝ => min (x 0 + x 1) 1 := by
  have h : CostComplementarity fun x : Fin 2 → ℝ => min (x 0 + x 1) 1 := by
    intro x y z _ hy hz
    have h1 : 0 ≤ y 0 + y 1 := add_nonneg (hy 0) (hy 1)
    have h2 : 0 ≤ z 0 + z 1 := add_nonneg (hz 0) (hz 1)
    simp only [Pi.add_apply]
    rcases min_cases (x 0 + y 0 + z 0 + (x 1 + y 1 + z 1)) 1 with h3 | h3 <;>
      rcases min_cases (x 0 + z 0 + (x 1 + z 1)) 1 with h4 | h4 <;>
      rcases min_cases (x 0 + y 0 + (x 1 + y 1)) 1 with h5 | h5 <;>
      rcases min_cases (x 0 + x 1) 1 with h6 | h6 <;> linarith
  exact ⟨h, lemma_2_6_3 h (by fun_prop) (by simp)⟩

end Topkis.SupermodularFunctions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Quasisupermodular functions and the single crossing property

Topkis, *Supermodularity and Complementarity*, Section 2.6.3 (pp. 58-64): Lemma 2.6.5,
Examples 2.6.6-2.6.10, Theorems 2.6.5 and 2.6.6 (linear perturbations), and the text claims.

* `f x t` has the single crossing property "in `(t, x)`" when `fun t x => f x t` has it on
  `Prod.swap ⁻¹' S`.
* The functions `f` are defined on the whole type and the properties are asserted on a set `S`.
* Finite examples use `Fin n` for the chains, numbered from `0`.
* Theorem 2.6.6 holds for every subset `S` of `ℝⁿ × T` and every partially ordered `T`.
-/

namespace Topkis.SupermodularFunctions

/-! ### Lemma 2.6.5 -/

/-- **Lemma 2.6.5(a)** (Topkis, p. 60): every function from a chain to a partially ordered set is
quasisupermodular. -/
theorem lemma_2_6_5_a {α β : Type*} [LinearOrder α] [Preorder β] (f : α → β) (S : Set α) :
    QuasisupermodularOn f S := by
  intro x _ y _
  rcases le_total x y with h | h
  · rw [inf_eq_left.2 h, sup_eq_right.2 h]
    exact ⟨fun _ => le_rfl, fun h' => absurd h' (lt_irrefl _)⟩
  · rw [inf_eq_right.2 h, sup_eq_left.2 h]
    exact ⟨id, id⟩

/-- **Lemma 2.6.5(b)** (Topkis, p. 60): a supermodular function is quasisupermodular. -/
theorem lemma_2_6_5_b {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α} (h : SupermodularOn f S) :
    QuasisupermodularOn f S := fun x hx y hy => by
  have := h hx hy
  constructor <;> intro h' <;> linarith

/-- **Lemma 2.6.5(c)** (Topkis, p. 60): a quasisupermodular function on a sublattice of a product of
two lattices has the single crossing property in `(x₁, x₂)` and in `(x₂, x₁)`. The set may be any
subset. -/
theorem lemma_2_6_5_c {α τ β : Type*} [Lattice α] [Lattice τ] [Preorder β] {f : α → τ → β}
    {S : Set (α × τ)} (h : QuasisupermodularOn (fun p : α × τ => f p.1 p.2) S) :
    SingleCrossingOn f S ∧ SingleCrossingOn (fun t x => f x t) (Prod.swap ⁻¹' S) := by
  constructor
  · intro x y s t hxy hst _ hb hc _
    have := h hb hc
    simpa only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hxy.le, sup_eq_right.2 hst.le,
      inf_eq_right.2 hxy.le, inf_eq_left.2 hst.le] using this
  · intro s t x y hst hxy _ hb hc _
    have := h (x := (x, t)) hb (y := (y, s)) hc
    simpa only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hxy.le, sup_eq_left.2 hst.le,
      inf_eq_left.2 hxy.le, inf_eq_right.2 hst.le] using this

/-- **Lemma 2.6.5(d)** (Topkis, p. 60): on a sublattice of a product of two chains, the single
crossing property in `(x₁, x₂)` and in `(x₂, x₁)` implies quasisupermodularity. -/
theorem lemma_2_6_5_d {α τ β : Type*} [LinearOrder α] [LinearOrder τ] [Preorder β]
    {f : α → τ → β} {S : Set (α × τ)} (hS : IsSublattice S) (h1 : SingleCrossingOn f S)
    (h2 : SingleCrossingOn (fun t x => f x t) (Prod.swap ⁻¹' S)) :
    QuasisupermodularOn (fun p : α × τ => f p.1 p.2) S := by
  rintro ⟨a, b⟩ hx ⟨c, d⟩ hy
  have hj := hS.supClosed hx hy
  have hm := hS.infClosed hx hy
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk] at hj hm ⊢
  rcases le_total a c with hac | hac
  · rcases le_or_gt b d with hbd | hbd
    · rw [inf_eq_left.2 hac, inf_eq_left.2 hbd, sup_eq_right.2 hac, sup_eq_right.2 hbd]
      exact ⟨fun _ => le_rfl, fun h' => absurd h' (lt_irrefl _)⟩
    · rw [inf_eq_left.2 hac, inf_eq_right.2 hbd.le, sup_eq_right.2 hac, sup_eq_left.2 hbd.le]
        at *
      rcases hac.eq_or_lt with rfl | hac
      · exact ⟨id, id⟩
      · exact h2 hbd hac hm hx hy hj
  · rcases le_or_gt d b with hbd | hbd
    · rw [inf_eq_right.2 hac, inf_eq_right.2 hbd, sup_eq_left.2 hac, sup_eq_left.2 hbd]
      exact ⟨id, id⟩
    · rw [inf_eq_right.2 hac, inf_eq_left.2 hbd.le, sup_eq_left.2 hac, sup_eq_right.2 hbd.le]
        at *
      rcases hac.eq_or_lt with rfl | hac
      · exact ⟨fun _ => le_rfl, fun h' => absurd h' (lt_irrefl _)⟩
      · exact h1 hac hbd hm hx hy hj

/-- Increasing differences imply the single crossing property. -/
theorem IncreasingDiffOn.singleCrossingOn {α τ : Type*} [Preorder α] [Preorder τ]
    {f : α → τ → ℝ} {S : Set (α × τ)} (h : IncreasingDiffOn f S) : SingleCrossingOn f S :=
  fun _ _ _ _ hxy hst a b c d => by
    have := h hxy.le hst.le a b c d
    constructor <;> intro h' <;> linarith

/-- Strictly increasing differences imply the strict single crossing property. -/
theorem StrictIncreasingDiffOn.strictSingleCrossingOn {α τ : Type*} [Preorder α] [Preorder τ]
    {f : α → τ → ℝ} {S : Set (α × τ)} (h : StrictIncreasingDiffOn f S) :
    StrictSingleCrossingOn f S := fun _ _ _ _ hxy hst a b c d h' => by
  have := h hxy hst a b c d
  linarith

/-- The strict single crossing property implies the single crossing property. -/
theorem StrictSingleCrossingOn.singleCrossingOn {α τ β : Type*} [Preorder α] [Preorder τ]
    [Preorder β] {f : α → τ → β} {S : Set (α × τ)} (h : StrictSingleCrossingOn f S) :
    SingleCrossingOn f S := fun _ _ _ _ hxy hst a b c d =>
  ⟨fun h' => (h hxy hst a b c d h').le, fun h' => h hxy hst a b c d h'.le⟩

/-- **Lemma 2.6.5(e)** (Topkis, p. 60): a function with increasing differences on a subset of a
product of two partially ordered sets has the single crossing property in `(x₁, x₂)` and in
`(x₂, x₁)`. -/
theorem lemma_2_6_5_e {α τ : Type*} [Preorder α] [Preorder τ] {f : α → τ → ℝ} {S : Set (α × τ)}
    (h : IncreasingDiffOn f S) :
    SingleCrossingOn f S ∧ SingleCrossingOn (fun t x => f x t) (Prod.swap ⁻¹' S) :=
  ⟨h.singleCrossingOn, (claim_2_6_increasingDiff_symm.1 h).singleCrossingOn⟩

/-- **Lemma 2.6.5(f)** (Topkis, p. 60): a strictly increasing function of a quasisupermodular
function with values in a chain is quasisupermodular. It is enough that `g` is strictly increasing
on the values of `f`. -/
theorem lemma_2_6_5_f {α β γ : Type*} [Lattice α] [LinearOrder β] [Preorder γ] {f : α → β}
    {g : β → γ} {S : Set α} (hS : IsSublattice S) (hf : QuasisupermodularOn f S)
    (hg : StrictMonoOn g (f '' S)) : QuasisupermodularOn (fun x => g (f x)) S := by
  intro x hx y hy
  have mx := Set.mem_image_of_mem f hx
  have my := Set.mem_image_of_mem f hy
  have mj := Set.mem_image_of_mem f (hS.supClosed hx hy)
  have mm := Set.mem_image_of_mem f (hS.infClosed hx hy)
  exact ⟨fun h => (hg.le_iff_le my mj).2 ((hf hx hy).1 ((hg.le_iff_le mm mx).1 h)),
    fun h => (hg.lt_iff_lt my mj).2 ((hf hx hy).2 ((hg.lt_iff_lt mm mx).1 h))⟩

/-- **Lemma 2.6.5(g)** (Topkis, p. 60): a strictly increasing function of a function with the single
crossing property and values in a chain has the single crossing property. -/
theorem lemma_2_6_5_g {α τ β γ : Type*} [Preorder α] [Preorder τ] [LinearOrder β] [Preorder γ]
    {f : α → τ → β} {g : β → γ} {S : Set (α × τ)} (hf : SingleCrossingOn f S)
    (hg : StrictMonoOn g ((fun p : α × τ => f p.1 p.2) '' S)) :
    SingleCrossingOn (fun x t => g (f x t)) S := by
  intro x y s t hxy hst a b c d
  have ma := Set.mem_image_of_mem (fun p : α × τ => f p.1 p.2) a
  have mb := Set.mem_image_of_mem (fun p : α × τ => f p.1 p.2) b
  have mc := Set.mem_image_of_mem (fun p : α × τ => f p.1 p.2) c
  have md := Set.mem_image_of_mem (fun p : α × τ => f p.1 p.2) d
  have h := hf hxy hst a b c d
  exact ⟨fun h' => (hg.le_iff_le mc md).2 (h.1 ((hg.le_iff_le ma mb).1 h')),
    fun h' => (hg.lt_iff_lt mc md).2 (h.2 ((hg.lt_iff_lt ma mb).1 h'))⟩

/-- In parts (f) and (g) of Lemma 2.6.5 the range has to be a chain (Topkis, p. 60, text): a
quasisupermodular function into `ℝ × ℝ` whose values are unordered can be mapped by a strictly
increasing function to a real function that is not quasisupermodular and does not have the single
crossing property. -/
theorem claim_2_6_chain_range_needed : ∃ (f : Fin 2 → Fin 2 → ℝ × ℝ) (g : ℝ × ℝ → ℝ),
    QuasisupermodularOn (fun p : Fin 2 × Fin 2 => f p.1 p.2) Set.univ ∧ StrictMono g ∧
    ¬ SingleCrossingOn (fun x t => g (f x t)) Set.univ ∧
    ¬ QuasisupermodularOn (fun p : Fin 2 × Fin 2 => g (f p.1 p.2)) Set.univ := by
  set v : Fin 2 → Fin 2 → ℝ := fun x t => if x = t then (if x = 0 then 0 else -1) else 1 with hv
  have hns : ¬ SingleCrossingOn (fun x t => 2 * v x t + -v x t) Set.univ := by
    intro h
    have := (h (x := 0) (y := 1) (s := 0) (t := 1) (by decide) (by decide) trivial trivial trivial
      trivial).1 (by simp [hv])
    simp [hv] at this
    norm_num at this
  refine ⟨fun x t => (v x t, -v x t), fun p => 2 * p.1 + p.2, ?_, ?_, hns,
    fun h => hns (lemma_2_6_5_c h).1⟩
  · have e : ∀ a b : ℝ, (a, -a) ≤ (b, -b) → a = b := fun a b h =>
      le_antisymm h.1 (neg_le_neg_iff.1 h.2)
    rintro ⟨x, t⟩ _ ⟨x', t'⟩ _
    refine ⟨fun h => ?_, fun h => absurd (e _ _ h.le) fun h' => h.ne (by simp only [h'])⟩
    have := e _ _ h
    revert this
    fin_cases x <;> fin_cases t <;> fin_cases x' <;> fin_cases t' <;> simp [hv] <;> norm_num
  · intro p q hpq
    rcases Prod.lt_iff.1 hpq with h | h <;> simp only <;> linarith [h.1, h.2]

/-! ### Text claims on quasisupermodular functions -/

/-- A strictly increasing function on a lattice is quasisupermodular (Topkis, p. 61, text). -/
theorem claim_2_6_strictMono_quasisupermodular {α β : Type*} [Lattice α] [Preorder β]
    {f : α → β} {S : Set α} (hS : IsSublattice S) (hf : StrictMonoOn f S) :
    QuasisupermodularOn f S := by
  intro x hx y hy
  have hj := hS.supClosed hx hy
  refine ⟨fun _ => ?_, fun h => ?_⟩
  · rcases (le_sup_right : y ≤ x ⊔ y).eq_or_lt with h | h
    · exact (congrArg f h).le
    · exact (hf hy hj h).le
  · rcases (le_sup_right : y ≤ x ⊔ y).eq_or_lt with h' | h'
    · rw [inf_eq_left.2 (sup_eq_right.1 h'.symm)] at h
      exact absurd h (lt_irrefl _)
    · exact hf hy hj h'

/-- A quasisupermodular function from a lattice to a chain is quasisupermodular on the dual lattice
(Topkis, p. 60, text). -/
theorem claim_2_6_quasisupermodular_dual {α β : Type*} [Lattice α] [LinearOrder β] {f : α → β}
    {S : Set α} : QuasisupermodularOn (fun x : αᵒᵈ => f (OrderDual.ofDual x))
      (OrderDual.ofDual ⁻¹' S) ↔ QuasisupermodularOn f S := by
  constructor
  · intro h x hx y hy
    have := h (x := OrderDual.toDual y) hy (y := OrderDual.toDual x) hx
    constructor
    · intro h1
      by_contra h2
      have h3 : f (x ⊔ y) < f y := not_le.1 h2
      have h4 : f x < f (y ⊓ x) := this.2 (by
        change f (y ⊔ x) < f y
        rwa [sup_comm])
      rw [inf_comm] at h4
      exact h4.not_ge h1
    · intro h1
      by_contra h2
      have h3 : f (x ⊔ y) ≤ f y := not_lt.1 h2
      have h4 : f x ≤ f (y ⊓ x) := this.1 (by
        change f (y ⊔ x) ≤ f y
        rwa [sup_comm])
      rw [inf_comm] at h4
      exact h4.not_gt h1
  · intro h x hx y hy
    have := h (x := OrderDual.ofDual y) hy (y := OrderDual.ofDual x) hx
    constructor
    · intro h1
      by_contra h2
      have h3 : f (OrderDual.ofDual y ⊓ OrderDual.ofDual x) < f (OrderDual.ofDual y) := by
        rw [inf_comm]; exact not_le.1 h2
      have h4 := this.2 h3
      rw [sup_comm] at h4
      exact h4.not_ge h1
    · intro h1
      by_contra h2
      have h3 : f (OrderDual.ofDual y ⊓ OrderDual.ofDual x) ≤ f (OrderDual.ofDual y) := by
        rw [inf_comm]; exact not_lt.1 h2
      have h4 := this.1 h3
      rw [sup_comm] at h4
      exact h4.not_gt h1

/-- Every strictly increasing function of a supermodular function is quasisupermodular
(Topkis, p. 60, text). -/
theorem claim_2_6_strictMono_comp_supermodular {α γ : Type*} [Lattice α] [Preorder γ]
    {f : α → ℝ} {g : ℝ → γ} {S : Set α} (hS : IsSublattice S) (hf : SupermodularOn f S)
    (hg : StrictMonoOn g (f '' S)) : QuasisupermodularOn (fun x => g (f x)) S :=
  lemma_2_6_5_f hS (lemma_2_6_5_b hf) hg

/-- The point of a product with the components in `I` taken from `u` and the others from `w`. -/
def joinComponents {ι : Type*} {X : ι → Type*} (I : Set ι) [DecidablePred (· ∈ I)]
    (u : ∀ i : I, X i) (w : ∀ i : {i // i ∉ I}, X i) : ∀ i, X i :=
  fun i => if h : i ∈ I then u ⟨i, h⟩ else w ⟨i, h⟩

/-- Consequence of Lemma 2.6.5 stated on pp. 59-60 of the book: on a product of chains `X i`,
`f` is quasisupermodular if for each proper nonempty set `I` of indices `f (x_I, x_{N \ I})` has
the single crossing property in `(x_I, x_{N \ I})`. The converse holds too, and the number of
chains may be infinite. -/
theorem claim_2_6_singleCrossing_partition {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {β : Type*} [Preorder β] {f : (∀ i, X i) → β} : open Classical in
    QuasisupermodularOn f Set.univ ↔ ∀ I : Set ι, I.Nonempty → Iᶜ.Nonempty →
      SingleCrossingOn (fun (u : ∀ i : I, X i) (w : ∀ i : {i // i ∉ I}, X i) =>
        f (joinComponents I u w)) Set.univ := by
  classical
  constructor
  · intro h I _ _ u u' w w' hu hw _ _ _ _
    have := h (Set.mem_univ (joinComponents I u' w)) (Set.mem_univ (joinComponents I u w'))
    have e1 : joinComponents I u' w ⊔ joinComponents I u w' = joinComponents I u' w' := by
      funext i
      by_cases hi : i ∈ I
      · simp [joinComponents, hi, Pi.le_def.1 hu.le ⟨i, hi⟩]
      · simp [joinComponents, hi, Pi.le_def.1 hw.le ⟨i, hi⟩]
    have e2 : joinComponents I u' w ⊓ joinComponents I u w' = joinComponents I u w := by
      funext i
      by_cases hi : i ∈ I
      · simp [joinComponents, hi, Pi.le_def.1 hu.le ⟨i, hi⟩]
      · simp [joinComponents, hi, Pi.le_def.1 hw.le ⟨i, hi⟩]
    rwa [e1, e2] at this
  · intro h x _ y _
    by_cases hxy : x ≤ y
    · rw [inf_eq_left.2 hxy, sup_eq_right.2 hxy]
      exact ⟨fun _ => le_rfl, fun h' => absurd h' (lt_irrefl _)⟩
    by_cases hyx : y ≤ x
    · rw [inf_eq_right.2 hyx, sup_eq_left.2 hyx]
      exact ⟨id, id⟩
    obtain ⟨i, hi⟩ : ∃ i, ¬ x i ≤ y i := by simpa [Pi.le_def] using hxy
    obtain ⟨j, hj⟩ : ∃ j, ¬ y j ≤ x j := by simpa [Pi.le_def] using hyx
    set I : Set ι := {i | y i < x i} with hI
    have hiI : i ∈ I := not_le.1 hi
    have hjI : j ∉ I := fun h' => hj (le_of_lt h')
    have hlow : ∀ k, k ∉ I → x k ≤ y k := fun k hk => not_lt.1 hk
    have := h I ⟨i, hiI⟩ ⟨j, hjI⟩ (x := fun k => y k) (y := fun k => x k)
      (s := fun k => x k) (t := fun k => y k)
      (Pi.lt_def.2 ⟨fun k => le_of_lt k.2, ⟨i, hiI⟩, hiI⟩)
      (Pi.lt_def.2 ⟨fun k => hlow k k.2, ⟨j, hjI⟩, not_le.1 hj⟩) trivial trivial trivial trivial
    have e : ∀ (D : DecidablePred (· ∈ I)) (p q r : ∀ i, X i), (∀ k ∈ I, r k = p k) →
        (∀ k, k ∉ I → r k = q k) →
        @joinComponents ι X I D (fun k => p k) (fun k => q k) = r := by
      intro D p q r h1 h2
      funext k
      by_cases hk : k ∈ I
      · simp [joinComponents, hk, h1 k hk]
      · simp [joinComponents, hk, h2 k hk]
    beta_reduce at this
    rw [e _ y x (x ⊓ y) (fun k hk => inf_eq_right.2 (le_of_lt hk))
        (fun k hk => inf_eq_left.2 (hlow k hk)),
      e _ x x x (fun _ _ => rfl) (fun _ _ => rfl), e _ y y y (fun _ _ => rfl) (fun _ _ => rfl),
      e _ x y (x ⊔ y) (fun k hk => sup_eq_left.2 (le_of_lt hk))
        (fun k hk => sup_eq_right.2 (hlow k hk))] at this
    exact this

/-! ### Examples 2.6.6 and 2.6.7 -/

/-- The function of **Example 2.6.6** (Topkis, p. 61), from `{1, 2} × {1, 2, 3, 4}` to the chain
`a < b < c < d < e`; both are numbered from `0`. -/
def milgromShannonExample (p : Fin 2 × Fin 4) : Fin 5 :=
  (![![0, 1, 1, 0], ![2, 3, 4, 2]] : Fin 2 → Fin 4 → Fin 5) p.1 p.2

/-- **Example 2.6.6** (Topkis, p. 61), first claim: the function is quasisupermodular. -/
theorem example_2_6_6_quasisupermodular :
    QuasisupermodularOn milgromShannonExample Set.univ := by
  have h : ∀ x y : Fin 2 × Fin 4,
      (milgromShannonExample (x ⊓ y) ≤ milgromShannonExample x →
        milgromShannonExample y ≤ milgromShannonExample (x ⊔ y)) ∧
      (milgromShannonExample (x ⊓ y) < milgromShannonExample x →
        milgromShannonExample y < milgromShannonExample (x ⊔ y)) := by decide
  exact fun x _ y _ => h x y

/-- **Example 2.6.6** (Topkis, p. 61): no strictly increasing real function `g` on the chain makes
`g (f x)` supermodular. -/
theorem example_2_6_6 (g : Fin 5 → ℝ) (hg : StrictMono g) :
    ¬ SupermodularOn (fun x => g (milgromShannonExample x)) Set.univ := by
  intro h
  have h1 := h (Set.mem_univ ((1, 0) : Fin 2 × Fin 4)) (Set.mem_univ ((0, 1) : Fin 2 × Fin 4))
  have h2 := h (Set.mem_univ ((1, 2) : Fin 2 × Fin 4)) (Set.mem_univ ((0, 3) : Fin 2 × Fin 4))
  have h3 := hg (show (3 : Fin 5) < 4 by decide)
  have e1 : ((1, 0) : Fin 2 × Fin 4) ⊔ (0, 1) = (1, 1) := by decide
  have e2 : ((1, 0) : Fin 2 × Fin 4) ⊓ (0, 1) = (0, 0) := by decide
  have e3 : ((1, 2) : Fin 2 × Fin 4) ⊔ (0, 3) = (1, 3) := by decide
  have e4 : ((1, 2) : Fin 2 × Fin 4) ⊓ (0, 3) = (0, 2) := by decide
  rw [e1, e2] at h1
  rw [e3, e4] at h2
  have v : milgromShannonExample (0, 0) = 0 ∧ milgromShannonExample (0, 1) = 1 ∧
      milgromShannonExample (0, 2) = 1 ∧ milgromShannonExample (0, 3) = 0 ∧
      milgromShannonExample (1, 0) = 2 ∧ milgromShannonExample (1, 1) = 3 ∧
      milgromShannonExample (1, 2) = 4 ∧ milgromShannonExample (1, 3) = 2 := by decide
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := v
  simp only [v1, v2, v3, v4, v5, v6, v7, v8] at h1 h2
  linarith

/-- **Example 2.6.6**, conclusion (Topkis, p. 61): the quasisupermodular function `f` is not a
strictly increasing transformation of a supermodular function. -/
theorem example_2_6_6_not_transformation : ¬ ∃ (u : Fin 2 × Fin 4 → ℝ) (h : ℝ → Fin 5),
    SupermodularOn u Set.univ ∧ StrictMonoOn h (Set.range u) ∧
      ∀ x, h (u x) = milgromShannonExample x := by
  rintro ⟨u, h, hu, hh, huh⟩
  -- on the values of `f` the inverse of `h` is strictly increasing
  have hsurj : ∀ c : Fin 5, ∃ x, milgromShannonExample x = c := by decide
  choose s hs using hsurj
  refine example_2_6_6 (fun c => u (s c)) (fun c d hcd => ?_) ?_
  · refine (hh.lt_iff_lt (Set.mem_range_self _) (Set.mem_range_self _)).1 ?_
    rwa [huh, huh, hs, hs]
  · have e : (fun x => u (s (milgromShannonExample x))) = u := by
      funext x
      refine hh.injOn (Set.mem_range_self _) (Set.mem_range_self _) ?_
      rw [huh, huh, hs]
    rw [e]
    exact hu

/-- The remark after Example 2.6.6 (Topkis, p. 61): since the range is a finite chain, the function
can be represented by a real-valued quasisupermodular function. -/
theorem example_2_6_6_real_valued : ∃ g : Fin 5 → ℝ, StrictMono g ∧
    QuasisupermodularOn (fun x => g (milgromShannonExample x)) Set.univ := by
  have hg : StrictMono fun c : Fin 5 => ((c : ℕ) : ℝ) := fun a b hab => Nat.cast_lt.2 hab
  exact ⟨fun c => ((c : ℕ) : ℝ), hg, lemma_2_6_5_f (g := fun c : Fin 5 => ((c : ℕ) : ℝ))
    isSublattice_univ example_2_6_6_quasisupermodular (hg.strictMonoOn _)⟩

/-- There is no strictly increasing real-valued function on the plane with the lexicographic order
(Topkis, pp. 61-62, from Debreu): a rational number between the values at `(z, 0)` and `(z, 1)`
would embed the real numbers in the rational ones. -/
theorem claim_2_6_lex_not_representable : ¬ ∃ g : ℝ ×ₗ ℝ → ℝ, StrictMono g := by
  rintro ⟨g, hg⟩
  have h1 : ∀ z : ℝ, ∃ q : ℚ, g (toLex (z, 0)) < q ∧ (q : ℝ) < g (toLex (z, 1)) := fun z =>
    exists_rat_btwn (hg (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, zero_lt_one⟩)))
  choose q hq using h1
  have hmono : StrictMono q := by
    intro z w hzw
    have h2 : g (toLex (z, 1)) < g (toLex (w, 0)) := hg (Prod.Lex.toLex_lt_toLex.2 (Or.inl hzw))
    exact Rat.cast_lt.1 ((hq z).2.trans (h2.trans (hq w).1))
  have : Countable ℝ := hmono.injective.countable
  exact not_countable (α := ℝ) this

/-- **Example 2.6.7** (Topkis, p. 61): the identity from `ℝ²` with the componentwise order to `ℝ²`
with the lexicographic order is strictly increasing, hence quasisupermodular, and its range is a
chain. It is not a strictly increasing transformation of any real-valued function. -/
theorem example_2_6_7 : StrictMono (toLex : ℝ × ℝ → ℝ ×ₗ ℝ) ∧
    QuasisupermodularOn (toLex : ℝ × ℝ → ℝ ×ₗ ℝ) Set.univ ∧
    ¬ ∃ (g : ℝ × ℝ → ℝ) (h : ℝ → ℝ ×ₗ ℝ), StrictMonoOn h (Set.range g) ∧
      ∀ x, h (g x) = toLex x := by
  have hs : StrictMono (toLex : ℝ × ℝ → ℝ ×ₗ ℝ) := Prod.Lex.toLex_strictMono
  refine ⟨hs, claim_2_6_strictMono_quasisupermodular isSublattice_univ (hs.strictMonoOn _), ?_⟩
  rintro ⟨g, h, hh, hgh⟩
  refine claim_2_6_lex_not_representable ⟨fun x => g (ofLex x), fun x y hxy => ?_⟩
  refine (hh.lt_iff_lt (Set.mem_range_self _) (Set.mem_range_self _)).1 ?_
  rwa [hgh, hgh, toLex_ofLex, toLex_ofLex]

/-! ### Examples 2.6.8, 2.6.9 and 2.6.10 -/

/-- The values of the function of **Example 2.6.8** (Topkis, p. 63) on `{0, 1}³`. -/
def shannonTable (x : Fin 3 → Fin 2) : ℕ :=
  (![![![3, 2], ![2, 4]], ![![2, 0], ![0, 1]]] : Fin 2 → Fin 2 → Fin 2 → ℕ) (x 0) (x 1) (x 2)

/-- **Example 2.6.8** (Topkis, p. 63): a real function on `{0, 1}³` that has the single crossing
property in each pair of components, and is quasisupermodular in each pair, but is not
quasisupermodular. -/
theorem example_2_6_8 : (∀ i j : Fin 3, i ≠ j → ∀ z : Fin 3 → Fin 2,
      SingleCrossingOn (fun a b =>
        (shannonTable (Function.update (Function.update z i a) j b) : ℝ)) Set.univ ∧
      QuasisupermodularOn (fun p : Fin 2 × Fin 2 =>
        (shannonTable (Function.update (Function.update z i p.1) j p.2) : ℝ)) Set.univ) ∧
    ¬ QuasisupermodularOn (fun x => (shannonTable x : ℝ)) Set.univ := by
  have h : ∀ i j : Fin 3, i ≠ j → ∀ z : Fin 3 → Fin 2,
      (shannonTable (Function.update (Function.update z i 0) j 0) ≤
          shannonTable (Function.update (Function.update z i 1) j 0) →
        shannonTable (Function.update (Function.update z i 0) j 1) ≤
          shannonTable (Function.update (Function.update z i 1) j 1)) ∧
      (shannonTable (Function.update (Function.update z i 0) j 0) <
          shannonTable (Function.update (Function.update z i 1) j 0) →
        shannonTable (Function.update (Function.update z i 0) j 1) <
          shannonTable (Function.update (Function.update z i 1) j 1)) := by decide +kernel
  have h01 : ∀ a b : Fin 2, a < b → a = 0 ∧ b = 1 := by decide
  have hsc : ∀ i j : Fin 3, i ≠ j → ∀ z : Fin 3 → Fin 2, SingleCrossingOn (fun a b =>
      (shannonTable (Function.update (Function.update z i a) j b) : ℝ)) Set.univ := by
    intro i j hij z x y s t hxy hst _ _ _ _
    obtain ⟨rfl, rfl⟩ := h01 x y hxy
    obtain ⟨rfl, rfl⟩ := h01 s t hst
    simpa only [Nat.cast_le, Nat.cast_lt] using h i j hij z
  refine ⟨fun i j hij z => ⟨hsc i j hij z, ?_⟩, fun hq => ?_⟩
  · refine lemma_2_6_5_d (f := fun a b =>
      (shannonTable (Function.update (Function.update z i a) j b) : ℝ)) isSublattice_univ
      (hsc i j hij z) ?_
    have := hsc j i hij.symm z
    simp only [Function.update_comm hij.symm] at this
    exact this
  · have := (hq (Set.mem_univ (![0, 1, 1] : Fin 3 → Fin 2))
      (Set.mem_univ (![1, 0, 0] : Fin 3 → Fin 2))).1
    have e1 : (![0, 1, 1] : Fin 3 → Fin 2) ⊓ ![1, 0, 0] = ![0, 0, 0] := by decide
    have e2 : (![0, 1, 1] : Fin 3 → Fin 2) ⊔ ![1, 0, 0] = ![1, 1, 1] := by decide
    rw [e1, e2] at this
    have v : shannonTable ![0, 0, 0] = 3 ∧ shannonTable ![0, 1, 1] = 4 ∧
        shannonTable ![1, 0, 0] = 2 ∧ shannonTable ![1, 1, 1] = 1 := by decide
    obtain ⟨v1, v2, v3, v4⟩ := v
    simp only [v1, v2, v3, v4] at this
    norm_num at this

/-- **Example 2.6.9** (Topkis, p. 63): with `f(0,0) = 1`, `f(1,0) = 4`, `f(0,1) = 2`,
`f(1,1) = 3` the function `f x t` has the single crossing property in `(x, t)` but not in
`(t, x)`. -/
theorem example_2_6_9 (f : Fin 2 → Fin 2 → ℝ) (h00 : f 0 0 = 1) (h10 : f 1 0 = 4)
    (h01 : f 0 1 = 2) (h11 : f 1 1 = 3) :
    SingleCrossingOn f Set.univ ∧ ¬ SingleCrossingOn (fun t x => f x t) Set.univ := by
  have key : ∀ a b : Fin 2, a < b → a = 0 ∧ b = 1 := by decide
  constructor
  · intro x y s t hxy hst _ _ _ _
    obtain ⟨rfl, rfl⟩ := key x y hxy
    obtain ⟨rfl, rfl⟩ := key s t hst
    rw [h00, h10, h01, h11]
    norm_num
  · intro h
    have := (h (x := 0) (y := 1) (s := 0) (t := 1) (by decide) (by decide) trivial trivial trivial
      trivial).1
    simp only [h00, h10, h01, h11] at this
    norm_num at this

/-- The functions of **Example 2.6.10** (Topkis, p. 63) on `{0, 1}²`: the value at `(1, 1)` is
`1 + ε`. -/
noncomputable def limitExample (ε : ℝ) (x t : Fin 2) : ℝ :=
  if x = 0 ∧ t = 0 then 0 else if x = 1 ∧ t = 1 then 1 + ε else 1

/-- **Example 2.6.10** (Topkis, p. 63): the functions `f_k`, `k ≥ 1`, are quasisupermodular (and
have the single crossing property), but their pointwise limit is not quasisupermodular and does not
have the single crossing property. -/
theorem example_2_6_10 :
    (∀ k : ℕ, 1 ≤ k → QuasisupermodularOn
      (fun p : Fin 2 × Fin 2 => limitExample (1 / k) p.1 p.2) Set.univ ∧
      SingleCrossingOn (limitExample (1 / k)) Set.univ) ∧
    (∀ x t, Filter.Tendsto (fun k : ℕ => limitExample (1 / k) x t) Filter.atTop
      (nhds (limitExample 0 x t))) ∧
    ¬ QuasisupermodularOn (fun p : Fin 2 × Fin 2 => limitExample 0 p.1 p.2) Set.univ ∧
    ¬ SingleCrossingOn (limitExample 0) Set.univ := by
  have key : ∀ a b : Fin 2, a < b → a = 0 ∧ b = 1 := by decide
  have hns : ¬ SingleCrossingOn (limitExample 0) Set.univ := by
    intro h
    have := (h (x := 0) (y := 1) (s := 0) (t := 1) (by decide) (by decide) trivial trivial trivial
      trivial).2
    simp [limitExample] at this
  refine ⟨fun k hk => ?_, fun x t => ?_, fun h => hns (lemma_2_6_5_c h).1, hns⟩
  · have hpos : (0 : ℝ) < 1 / k := by
      have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
    have hsym : ∀ a b, limitExample (1 / k) a b = limitExample (1 / k) b a := fun a b => by
      simp only [limitExample, and_comm]
    have hsc : SingleCrossingOn (limitExample (1 / k)) Set.univ := by
      intro x y s t hxy hst _ _ _ _
      obtain ⟨rfl, rfl⟩ := key x y hxy
      obtain ⟨rfl, rfl⟩ := key s t hst
      have a1 : limitExample (1 / k) 0 1 = 1 := by simp [limitExample]
      have a2 : limitExample (1 / k) 1 1 = 1 + 1 / k := by simp [limitExample]
      rw [a1, a2]
      constructor <;> intro _ <;> linarith
    refine ⟨lemma_2_6_5_d isSublattice_univ hsc ?_, hsc⟩
    simp only [Set.preimage_univ]
    have e : (fun t x => limitExample (1 / k) x t) = limitExample (1 / k) :=
      funext fun a => funext fun b => hsym b a
    rw [e]
    exact hsc
  · have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) + 1 / k) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    unfold limitExample
    split_ifs
    · exact tendsto_const_nhds
    · exact h0
    · exact tendsto_const_nhds

/-! ### Theorems 2.6.5 and 2.6.6 -/

/-- For a nonzero vector `v` every number is an inner product `p · v`. -/
theorem exists_dot_eq {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) (r : ℝ) :
    ∃ p : ι → ℝ, ∑ i, p i * v i = r := by
  have hpos : 0 < ∑ i, v i * v i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i,
      mul_self_pos.2 hi⟩
  refine ⟨fun i => r / (∑ i, v i * v i) * v i, ?_⟩
  simp only [mul_assoc]
  rw [← Finset.mul_sum, div_mul_cancel₀ _ hpos.ne']

/-- **Theorem 2.6.5** (Topkis, p. 63): on a sublattice `X` of `ℝⁿ`, the function `f x + p · x` is
quasisupermodular for every `p` if and only if `f` is supermodular. The proof uses no property of
the set `X`. -/
theorem theorem_2_6_5 {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)} :
    (∀ p : ι → ℝ, QuasisupermodularOn (fun x => f x + ∑ i, p i * x i) X) ↔
      SupermodularOn f X := by
  constructor
  · intro h x hx y hy
    by_contra hcon
    rw [not_le] at hcon
    have hv : y - x ⊔ y ≠ 0 := by
      intro e
      have hle : x ≤ y := by rw [sub_eq_zero.1 e]; exact le_sup_left
      have := add_eq_of_comparable f (Or.inl hle)
      linarith
    obtain ⟨r, hr1, hr2⟩ := exists_between
      (show f (x ⊔ y) - f y < f x - f (x ⊓ y) by linarith)
    obtain ⟨p, hp⟩ := exists_dot_eq hv r
    have hval := valuationOn_iff.1 (valuationOn_linear p X) hx hy
    have hp' : ∑ i, p i * y i - ∑ i, p i * (x ⊔ y) i = r := by
      rw [← hp, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply]; ring
    have h2 := (h p hx hy).2 (by simp only; linarith)
    simp only at h2
    linarith
  · exact fun h p => lemma_2_6_5_b (lemma_2_6_1_b h (valuationOn_linear p X).1)

/-- **Theorem 2.6.6** (Topkis, p. 64): `f x t + p · x` has the single crossing property in `(x, t)`
on `S ⊆ ℝⁿ × T` for every `p` if and only if `f` has increasing differences in `(x, t)` on `S`. In
the book `T` is a chain and `S` a sublattice; neither is needed. -/
theorem theorem_2_6_6 {ι τ : Type*} [Fintype ι] [PartialOrder τ] {f : (ι → ℝ) → τ → ℝ}
    {S : Set ((ι → ℝ) × τ)} :
    (∀ p : ι → ℝ, SingleCrossingOn (fun x t => f x t + ∑ i, p i * x i) S) ↔
      IncreasingDiffOn f S := by
  constructor
  · intro h x y s t hxy hst a b c d
    rcases hxy.eq_or_lt with rfl | hxy
    · exact le_rfl
    rcases hst.eq_or_lt with rfl | hst
    · simp
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨r, hr1, hr2⟩ := exists_between
      (show f y t - f x t < f y s - f x s by linarith)
    obtain ⟨p, hp⟩ := exists_dot_eq (sub_ne_zero.2 hxy.ne) r
    have hp' : ∑ i, p i * x i - ∑ i, p i * y i = r := by
      rw [← hp, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply]; ring
    have h2 := (h p hxy hst a b c d).2 (by linarith)
    linarith
  · intro h p
    refine IncreasingDiffOn.singleCrossingOn fun x y s t hxy hst a b c d => ?_
    have := h hxy hst a b c d
    linarith

/-- The sum of a quasisupermodular function and a linear function need not be quasisupermodular
(Topkis, p. 62, text). Here `f x = -exp (-(x₀ + x₁))` on `ℝ²`, which is strictly increasing. -/
theorem claim_2_6_sum_quasisupermodular_false : ∃ (f : (Fin 2 → ℝ) → ℝ) (p : Fin 2 → ℝ),
    QuasisupermodularOn f Set.univ ∧
      QuasisupermodularOn (fun x : Fin 2 → ℝ => ∑ i, p i * x i) Set.univ ∧
      ¬ QuasisupermodularOn (fun x => f x + ∑ i, p i * x i) Set.univ := by
  set f : (Fin 2 → ℝ) → ℝ := fun x => -Real.exp (-(x 0 + x 1)) with hf
  have hq : QuasisupermodularOn f Set.univ := by
    refine claim_2_6_strictMono_quasisupermodular isSublattice_univ fun x _ y _ hxy => ?_
    have h1 : x 0 + x 1 < y 0 + y 1 := by
      obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 hxy
      have h0 := hle 0
      have h1 := hle 1
      fin_cases i
      · exact add_lt_add_of_lt_of_le hi h1
      · exact add_lt_add_of_le_of_lt h0 hi
    exact neg_lt_neg (Real.exp_lt_exp.2 (neg_lt_neg h1))
  have hns : ¬ SupermodularOn f Set.univ := by
    intro h
    have h1 := h (Set.mem_univ (![1, 0] : Fin 2 → ℝ)) (Set.mem_univ (![0, 1] : Fin 2 → ℝ))
    have e1 : f ![1, 0] = -Real.exp (-1) := by simp [hf]
    have e2 : f ![0, 1] = -Real.exp (-1) := by simp [hf]
    have e3 : f (![1, 0] ⊔ ![0, 1]) = -(Real.exp (-1) * Real.exp (-1)) := by
      rw [← Real.exp_add]
      simp [hf]
    have e4 : f (![1, 0] ⊓ ![0, 1]) = -1 := by simp [hf]
    rw [e1, e2, e3, e4] at h1
    have h2 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 h2)]
  have hex : ¬ ∀ p : Fin 2 → ℝ, QuasisupermodularOn (fun x => f x + ∑ i, p i * x i) Set.univ :=
    fun h => hns (theorem_2_6_5.1 h)
  push Not at hex
  obtain ⟨p, hp⟩ := hex
  exact ⟨f, p, hq, lemma_2_6_5_b (valuationOn_linear p _).1, hp⟩

end Topkis.SupermodularFunctions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Log-supermodularity

Topkis, *Supermodularity and Complementarity*, Section 2.6.4 (pp. 64-66): log-supermodular and
log-submodular functions, condition (2.6.3), multiplicative separability, Lemma 2.6.6 and
Example 2.6.11.

* The functions are defined on the whole type, and positivity and the inequality are asserted on a
  set `S`; where values at `x ⊔ y` and `x ⊓ y` have to be positive, `S` is a sublattice.
* Multiplicative separability needs at least one factor, as Theorem 2.6.4 does.
* In Example 2.6.11 the prices form a convex set of positive numbers with an interior point.
-/

namespace Topkis.SupermodularFunctions

/-! ### Definitions and condition (2.6.3) -/

/-- **Log-supermodular** (Topkis, p. 64): positive on `S`, with a supermodular logarithm. -/
def LogSupermodularOn {α : Type*} [Lattice α] (f : α → ℝ) (S : Set α) : Prop :=
  (∀ x ∈ S, 0 < f x) ∧ SupermodularOn (fun x => Real.log (f x)) S

/-- **Log-submodular** (Topkis, p. 64): positive on `S`, with a submodular logarithm. -/
def LogSubmodularOn {α : Type*} [Lattice α] (f : α → ℝ) (S : Set α) : Prop :=
  (∀ x ∈ S, 0 < f x) ∧ SubmodularOn (fun x => Real.log (f x)) S

/-- **Condition (2.6.3)** (Topkis, p. 64): a positive function is log-supermodular if and only if
`f x * f y ≤ f (x ⊔ y) * f (x ⊓ y)`. -/
theorem claim_2_6_logSupermodular_iff {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α}
    (hS : IsSublattice S) : LogSupermodularOn f S ↔ (∀ x ∈ S, 0 < f x) ∧
      ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → f x * f y ≤ f (x ⊔ y) * f (x ⊓ y) := by
  refine and_congr_right fun hpos => forall₂_congr fun x hx => forall₂_congr fun y hy => ?_
  have h1 := hpos x hx
  have h2 := hpos y hy
  have h3 := hpos _ (hS.supClosed hx hy)
  have h4 := hpos _ (hS.infClosed hx hy)
  rw [← Real.log_mul h1.ne' h2.ne', ← Real.log_mul h3.ne' h4.ne',
    Real.log_le_log_iff (mul_pos h1 h2) (mul_pos h3 h4)]

/-- Condition (2.6.3) with the inequality reversed, for log-submodular functions. -/
theorem claim_2_6_logSubmodular_iff {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α}
    (hS : IsSublattice S) : LogSubmodularOn f S ↔ (∀ x ∈ S, 0 < f x) ∧
      ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → f (x ⊔ y) * f (x ⊓ y) ≤ f x * f y := by
  unfold LogSubmodularOn
  rw [submodularOn_iff]
  refine and_congr_right fun hpos => forall₂_congr fun x hx => forall₂_congr fun y hy => ?_
  have h1 := hpos x hx
  have h2 := hpos y hy
  have h3 := hpos _ (hS.supClosed hx hy)
  have h4 := hpos _ (hS.infClosed hx hy)
  rw [← Real.log_mul h1.ne' h2.ne', ← Real.log_mul h3.ne' h4.ne',
    Real.log_le_log_iff (mul_pos h3 h4) (mul_pos h1 h2)]

/-- A function is log-submodular if and only if its reciprocal is log-supermodular. -/
theorem logSupermodularOn_inv_iff {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α} :
    LogSupermodularOn (fun x => (f x)⁻¹) S ↔ LogSubmodularOn f S := by
  simp only [LogSupermodularOn, LogSubmodularOn, SubmodularOn, inv_pos, Real.log_inv]

/-! ### Text claims, pp. 64-65 -/

/-- A log-supermodular function is quasisupermodular (Topkis, p. 64). -/
theorem claim_2_6_logSupermodular_quasisupermodular {α : Type*} [Lattice α] {f : α → ℝ}
    {S : Set α} (hS : IsSublattice S) (h : LogSupermodularOn f S) : QuasisupermodularOn f S := by
  have h1 := claim_2_6_strictMono_comp_supermodular hS h.2 (Real.exp_strictMono.strictMonoOn _)
  intro x hx y hy
  have h2 := h1 hx hy
  simpa only [Real.exp_log (h.1 x hx), Real.exp_log (h.1 y hy),
    Real.exp_log (h.1 _ (hS.supClosed hx hy)), Real.exp_log (h.1 _ (hS.infClosed hx hy))] using h2

/-- A positive function on a chain is log-supermodular and log-submodular (Topkis, p. 64). -/
theorem claim_2_6_log_chain {α : Type*} [LinearOrder α] {f : α → ℝ} {S : Set α}
    (hf : ∀ x ∈ S, 0 < f x) : LogSupermodularOn f S ∧ LogSubmodularOn f S :=
  ⟨⟨hf, (example_2_6_2_a _ S).1⟩, ⟨hf, (example_2_6_2_a _ S).2⟩⟩

/-- The product of log-supermodular functions is log-supermodular (Topkis, p. 64). -/
theorem LogSupermodularOn.mul {α : Type*} [Lattice α] {f g : α → ℝ} {S : Set α}
    (hS : IsSublattice S) (hf : LogSupermodularOn f S) (hg : LogSupermodularOn g S) :
    LogSupermodularOn (fun x => f x * g x) S := by
  refine ⟨fun x hx => mul_pos (hf.1 x hx) (hg.1 x hx),
    (lemma_2_6_1_b hf.2 hg.2).congr hS fun x hx => ?_⟩
  exact (Real.log_mul (hf.1 x hx).ne' (hg.1 x hx).ne').symm

/-- The product of finitely many log-supermodular functions is log-supermodular (Topkis, p. 64). -/
theorem claim_2_6_logSupermodular_prod {α κ : Type*} [Lattice α] {f : κ → α → ℝ} {S : Set α}
    (hS : IsSublattice S) (s : Finset κ) (hf : ∀ k ∈ s, LogSupermodularOn (f k) S) :
    LogSupermodularOn (fun x => ∏ k ∈ s, f k x) S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨fun _ _ => one_pos, supermodularOn_const _ S⟩
  | insert k s hk ih =>
    simp only [Finset.prod_insert hk]
    exact (hf k (Finset.mem_insert_self k s)).mul hS
      (ih fun l hl => hf l (Finset.mem_insert_of_mem hl))

/-- A positive scalar times a log-supermodular function is log-supermodular (Topkis, p. 64). -/
theorem claim_2_6_logSupermodular_const_mul {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α}
    (hS : IsSublattice S) (hf : LogSupermodularOn f S) {c : ℝ} (hc : 0 < c) :
    LogSupermodularOn (fun x => c * f x) S :=
  LogSupermodularOn.mul hS ⟨fun _ _ => hc, supermodularOn_const _ S⟩ hf

/-- A positive pointwise limit of log-supermodular functions is log-supermodular
(Topkis, pp. 64-65). -/
theorem claim_2_6_logSupermodular_limit {α κ : Type*} [Lattice α] {l : Filter κ} [l.NeBot]
    {F : κ → α → ℝ} {f : α → ℝ} {S : Set α} (hS : IsSublattice S)
    (hF : ∀ k, LogSupermodularOn (F k) S)
    (hlim : ∀ x ∈ S, Filter.Tendsto (fun k => F k x) l (nhds (f x))) (hf : ∀ x ∈ S, 0 < f x) :
    LogSupermodularOn f S :=
  ⟨hf, supermodularOn_of_tendsto hS (fun k => (hF k).2) fun x hx =>
    (hlim x hx).log (hf x hx).ne'⟩

/-- By Example 2.6.5 the sum of two increasing log-supermodular functions need not be
log-supermodular, and a strictly increasing separable function need not be log-supermodular
(Topkis, p. 65). Here the functions are `x₁`, `x₂` and `x₁ + x₂` for `x₁ ≥ 1`, `x₂ ≥ 1`. -/
theorem claim_2_6_logSupermodular_sum_false :
    LogSupermodularOn (fun x : ℝ × ℝ => x.1) (Set.Ici 1 ×ˢ Set.Ici 1) ∧
    LogSupermodularOn (fun x : ℝ × ℝ => x.2) (Set.Ici 1 ×ˢ Set.Ici 1) ∧
    Monotone (fun x : ℝ × ℝ => x.1) ∧ Monotone (fun x : ℝ × ℝ => x.2) ∧
    StrictMono (fun x : ℝ × ℝ => x.1 + x.2) ∧
    ¬ LogSupermodularOn (fun x : ℝ × ℝ => x.1 + x.2) (Set.Ici 1 ×ˢ Set.Ici 1) := by
  refine ⟨⟨fun x hx => lt_of_lt_of_le one_pos hx.1, fun x _ y _ => ?_⟩,
    ⟨fun x hx => lt_of_lt_of_le one_pos hx.2, fun x _ y _ => ?_⟩, fun _ _ h => h.1,
    fun _ _ h => h.2, example_2_6_5.1, fun h => example_2_6_5.2.2.2.2 h.2⟩
  · exact (example_2_6_2_a_real Real.log Set.univ).1 (Set.mem_univ x.1) (Set.mem_univ y.1)
  · exact (example_2_6_2_a_real Real.log Set.univ).1 (Set.mem_univ x.2) (Set.mem_univ y.2)

/-! ### Multiplicative separability -/

/-- **Multiplicatively separable** (Topkis, p. 65): `f x = ∏ i, g i (x i)` on `S`. -/
def MultiplicativelySeparableOn {ι : Type*} [Fintype ι] {X : ι → Type*} (f : (∀ i, X i) → ℝ)
    (S : Set (∀ i, X i)) : Prop :=
  ∃ g : ∀ i, X i → ℝ, ∀ x ∈ S, f x = ∏ i, g i (x i)

/-- The Cobb-Douglas function is multiplicatively separable (Topkis, p. 65). -/
theorem claim_2_6_cobbDouglas_multiplicativelySeparable {ι : Type*} [Fintype ι] (α : ι → ℝ)
    (S : Set (ι → ℝ)) : MultiplicativelySeparableOn (fun x : ι → ℝ => ∏ i, x i ^ α i) S :=
  ⟨fun i a => a ^ α i, fun _ _ => rfl⟩

/-- A positive function is multiplicatively separable if and only if its logarithm is
separable. -/
theorem multiplicativelySeparableOn_iff_log {ι : Type*} [Fintype ι] {X : ι → Type*}
    {f : (∀ i, X i) → ℝ} {S : Set (∀ i, X i)} (hf : ∀ x ∈ S, 0 < f x) :
    MultiplicativelySeparableOn f S ↔ SeparableOn (fun x => Real.log (f x)) S := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨fun i a => Real.log (g i a), fun x hx => ?_⟩
    have h1 : ∏ i, g i (x i) ≠ 0 := by rw [← hg x hx]; exact (hf x hx).ne'
    simp only [hg x hx]
    exact Real.log_prod fun i _ => Finset.prod_ne_zero_iff.1 h1 i (Finset.mem_univ i)
  · rintro ⟨g, hg⟩
    refine ⟨fun i a => Real.exp (g i a), fun x hx => ?_⟩
    rw [← Real.exp_sum, ← hg x hx, Real.exp_log (hf x hx)]

/-- Consequence of Theorem 2.6.4 (Topkis, p. 65): a positive function on a product of finitely many
chains is log-supermodular and log-submodular if and only if it is multiplicatively separable. -/
theorem claim_2_6_multiplicativelySeparable_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {X : ι → Type*} [∀ i, LinearOrder (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)}
    (hf : ∀ x ∈ Set.univ.pi S, 0 < f x) :
    (LogSupermodularOn f (Set.univ.pi S) ∧ LogSubmodularOn f (Set.univ.pi S)) ↔
      MultiplicativelySeparableOn f (Set.univ.pi S) := by
  rw [multiplicativelySeparableOn_iff_log hf, theorem_2_6_4_box]
  exact ⟨fun h => ⟨h.1.2, h.2.2⟩, fun h => ⟨⟨hf, h.1⟩, ⟨hf, h.2⟩⟩⟩

/-- The Cobb-Douglas function is log-supermodular and log-submodular for `x > 0`, for all real
exponents (Topkis, p. 65). -/
theorem claim_2_6_cobbDouglas_log {ι : Type*} [Fintype ι] [Nonempty ι] (α : ι → ℝ) :
    LogSupermodularOn (fun x : ι → ℝ => ∏ i, x i ^ α i) (Set.univ.pi fun _ => Set.Ioi 0) ∧
      LogSubmodularOn (fun x : ι → ℝ => ∏ i, x i ^ α i) (Set.univ.pi fun _ => Set.Ioi 0) :=
  (claim_2_6_multiplicativelySeparable_iff fun _ hx =>
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hx i trivial) _).2
    (claim_2_6_cobbDouglas_multiplicativelySeparable α _)

/-! ### Lemma 2.6.6 -/

/-- For a monotone function the increments over the meet have the same sign. -/
theorem mul_increment_nonneg {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α} (hS : IsSublattice S)
    (hm : MonotoneOn f S ∨ AntitoneOn f S) {x y : α} (hx : x ∈ S) (hy : y ∈ S) :
    0 ≤ (f x - f (x ⊓ y)) * (f y - f (x ⊓ y)) := by
  have hi := hS.infClosed hx hy
  rcases hm with hm | hm
  · exact mul_nonneg (sub_nonneg.2 (hm hi hx inf_le_left)) (sub_nonneg.2 (hm hi hy inf_le_right))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hm hi hx inf_le_left))
      (sub_nonpos.2 (hm hi hy inf_le_right))

/-- **Lemma 2.6.6(a)** (Topkis, p. 65): a log-supermodular function that is increasing, or
decreasing, is supermodular. -/
theorem lemma_2_6_6_a {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α} (hS : IsSublattice S)
    (hm : MonotoneOn f S ∨ AntitoneOn f S) (h : LogSupermodularOn f S) : SupermodularOn f S := by
  intro x hx y hy
  have h1 := ((claim_2_6_logSupermodular_iff hS).1 h).2 hx hy
  have h2 := mul_increment_nonneg hS hm hx hy
  refine le_of_mul_le_mul_right ?_ (h.1 _ (hS.infClosed hx hy))
  nlinarith

/-- **Lemma 2.6.6(b)** (Topkis, p. 65): a positive submodular function that is increasing, or
decreasing, is log-submodular. -/
theorem lemma_2_6_6_b {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α} (hS : IsSublattice S)
    (hf : ∀ x ∈ S, 0 < f x) (hm : MonotoneOn f S ∨ AntitoneOn f S) (h : SubmodularOn f S) :
    LogSubmodularOn f S := by
  refine (claim_2_6_logSubmodular_iff hS).2 ⟨hf, fun x hx y hy => ?_⟩
  have h1 := submodularOn_iff.1 h hx hy
  have h2 := mul_increment_nonneg hS hm hx hy
  have h3 := mul_le_mul_of_nonneg_right h1 (hf _ (hS.infClosed hx hy)).le
  nlinarith

/-! ### Example 2.6.11 -/

/-- The **price elasticity of demand** `-(∂f/∂p) / (f / p)` (Topkis, p. 66). -/
noncomputable def priceElasticity {τ : Type*} (f : ℝ → τ → ℝ) (p : ℝ) (t : τ) : ℝ :=
  -deriv (fun q => f q t) p / (f p t / p)

/-- **Example 2.6.11** (Topkis, p. 66), the formula: the price elasticity of demand is
`-p ∂ log f / ∂p`. -/
theorem example_2_6_11_formula {τ : Type*} {f : ℝ → τ → ℝ} {p : ℝ} {t : τ}
    (hf : 0 < f p t) (hd : DifferentiableAt ℝ (fun q => f q t) p) :
    priceElasticity f p t = -p * deriv (fun q => Real.log (f q t)) p := by
  rw [deriv.log hd hf.ne', priceElasticity, div_div_eq_mul_div]
  ring

/-- **Example 2.6.11** (Topkis, pp. 65-66): for a positive demand function that is differentiable in
the price, the price elasticity is decreasing in `t` if and only if `log f` has increasing
differences in `(p, t)`. The prices form a convex set `P` of positive numbers with an interior
point, and `t` is in a subset `T` of a partially ordered set. -/
theorem example_2_6_11 {τ : Type*} [Preorder τ] {f : ℝ → τ → ℝ} {P : Set ℝ} {T : Set τ}
    (hP : Convex ℝ P) (hne : (interior P).Nonempty) (hpos : ∀ p ∈ P, 0 < p)
    (hf : ∀ p ∈ P, ∀ t ∈ T, 0 < f p t)
    (hd : ∀ p ∈ P, ∀ t ∈ T, DifferentiableAt ℝ (fun q => f q t) p) :
    (∀ p ∈ P, AntitoneOn (priceElasticity f p) T) ↔
      IncreasingDiffOn (fun p t => Real.log (f p t)) (P ×ˢ T) := by
  rw [increasingDiffOn_iff_deriv_param hP hne fun p hp t ht =>
    (hd p hp t ht).log (hf p hp t ht).ne']
  refine forall₂_congr fun p hp => ?_
  have h0 := hpos p hp
  constructor
  · intro h s hs t ht hst
    have := h hs ht hst
    rw [example_2_6_11_formula (hf p hp s hs) (hd p hp s hs),
      example_2_6_11_formula (hf p hp t ht) (hd p hp t ht)] at this
    exact le_of_mul_le_mul_left (by linarith) h0
  · intro h s hs t ht hst
    have := mul_le_mul_of_nonneg_left (h hs ht hst) h0.le
    rw [example_2_6_11_formula (hf p hp s hs) (hd p hp s hs),
      example_2_6_11_formula (hf p hp t ht) (hd p hp t ht)]
    linarith

/-- **Example 2.6.11**, second claim (Topkis, p. 66): if the demand function is log-supermodular in
`(p, t)`, then the price elasticity of demand is decreasing in `t`. -/
theorem example_2_6_11_of_logSupermodular {τ : Type*} [Lattice τ] {f : ℝ → τ → ℝ} {P : Set ℝ}
    {T : Set τ} (hP : Convex ℝ P) (hne : (interior P).Nonempty) (hpos : ∀ p ∈ P, 0 < p)
    (hd : ∀ p ∈ P, ∀ t ∈ T, DifferentiableAt ℝ (fun q => f q t) p)
    (h : LogSupermodularOn (fun x : ℝ × τ => f x.1 x.2) (P ×ˢ T)) :
    ∀ p ∈ P, AntitoneOn (priceElasticity f p) T :=
  (example_2_6_11 hP hne hpos (fun p hp t ht => h.1 (p, t) ⟨hp, ht⟩) hd).2
    (theorem_2_6_1_prod (f := fun p t => Real.log (f p t)) h.2)

/-- **Example 2.6.11**, third claim (Topkis, p. 66): if `t` is in a chain, then the demand function
is log-supermodular in `(p, t)` if and only if the price elasticity is decreasing in `t`. -/
theorem example_2_6_11_chain {τ : Type*} [LinearOrder τ] {f : ℝ → τ → ℝ} {P : Set ℝ} {T : Set τ}
    (hP : Convex ℝ P) (hne : (interior P).Nonempty) (hpos : ∀ p ∈ P, 0 < p)
    (hf : ∀ p ∈ P, ∀ t ∈ T, 0 < f p t)
    (hd : ∀ p ∈ P, ∀ t ∈ T, DifferentiableAt ℝ (fun q => f q t) p) :
    LogSupermodularOn (fun x : ℝ × τ => f x.1 x.2) (P ×ˢ T) ↔
      ∀ p ∈ P, AntitoneOn (priceElasticity f p) T :=
  ⟨example_2_6_11_of_logSupermodular hP hne hpos hd, fun h =>
    ⟨fun x hx => hf x.1 hx.1 x.2 hx.2, (corollary_2_6_1_prod
      (f := fun p t => Real.log (f p t))).2 ((example_2_6_11 hP hne hpos hf hd).1 h)⟩⟩

/-- An instance of Example 2.6.11: the demand `f p t = p ^ (-exp (-t))` for `p > 0` has price
elasticity `exp (-t)`, which is decreasing in `t`; so the demand is log-supermodular. -/
theorem example_2_6_11_instance :
    LogSupermodularOn (fun x : ℝ × ℝ => x.1 ^ (-Real.exp (-x.2))) (Set.Ioi 0 ×ˢ Set.univ) := by
  refine (example_2_6_11_chain (f := fun p t : ℝ => p ^ (-Real.exp (-t))) (convex_Ioi 0)
    (by simp) (fun p hp => hp) (fun p hp t _ => Real.rpow_pos_of_pos hp _)
    fun p hp t _ =>
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hp))).differentiableAt).2 ?_
  intro p hp s _ t _ hst
  have hp0 : (0 : ℝ) < p := hp
  have key : ∀ r : ℝ, priceElasticity (fun p t : ℝ => p ^ (-Real.exp (-t))) p r =
      Real.exp (-r) := by
    intro r
    have h1 : 0 < p ^ (-Real.exp (-r)) := Real.rpow_pos_of_pos hp0 _
    rw [priceElasticity, (Real.hasDerivAt_rpow_const (Or.inl hp0.ne')).deriv,
      Real.rpow_sub_one hp0.ne']
    field_simp
  rw [key, key]
  exact Real.exp_le_exp.2 (neg_le_neg hst)

end Topkis.SupermodularFunctions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Sets of maximizers of a supermodular function

Topkis, *Supermodularity and Complementarity*, Section 2.7.1, pp. 66-70, apart from the converses
in `MaximizerConverses`: the maximizers of a supermodular or quasisupermodular function form a
sublattice (Theorems 2.7.1, 2.7.2), which has a greatest and a least element when the domain is
finite, or compact in `ℝⁿ` with an upper semicontinuous objective (Corollary 2.7.1); the maximizers
of a strictly supermodular function form a chain (Theorem 2.7.5).

The domain is a sublattice `S` of a lattice. A sublattice may be empty, so no existence of a
maximizer is assumed or concluded in the three theorems. Each result has a version for the
minimizers of a submodular function, written `argmaxOn (fun x => -f x) S`. The analogous facts
about concave functions that the book mentions are included.
-/

namespace Topkis.SupermodularFunctions

open Topkis.Lattices

/-- The minimizers of `f` are the maximizers of `-f`. -/
theorem maximizers_mem_argmaxOn_neg {α : Type*} {f : α → ℝ} {S : Set α} {x : α} :
    x ∈ argmaxOn (fun x => -f x) S ↔ x ∈ S ∧ ∀ y ∈ S, f x ≤ f y :=
  and_congr_right fun _ => forall₂_congr fun _ _ => neg_le_neg_iff

/-- The set of maximizers is contained in the feasible set. -/
theorem maximizers_subset {α β : Type*} [Preorder β] {f : α → β} {S : Set α} :
    argmaxOn f S ⊆ S := fun _ hx => hx.1

/-! ### Theorems 2.7.1, 2.7.2 and 2.7.5 -/

/-- **Theorem 2.7.2** (Topkis, p. 67): the maximizers of a quasisupermodular function from a
lattice into a chain form a sublattice. The domain is a sublattice `S`. -/
theorem theorem_2_7_2 {α β : Type*} [Lattice α] [LinearOrder β] {f : α → β} {S : Set α}
    (hS : IsSublattice S) (hf : QuasisupermodularOn f S) : IsSublattice (argmaxOn f S) := by
  have key : ∀ x ∈ argmaxOn f S, ∀ y ∈ argmaxOn f S, x ⊔ y ∈ argmaxOn f S ∧
      x ⊓ y ∈ argmaxOn f S := by
    intro x hx y hy
    have hsup := hS.supClosed hx.1 hy.1
    have hinf := hS.infClosed hx.1 hy.1
    have h := hf hx.1 hy.1
    have h1 : f x ≤ f (x ⊓ y) := not_lt.1 fun hlt => (h.2 hlt).not_ge (hy.2 _ hsup)
    have h2 : f y ≤ f (x ⊔ y) := h.1 (hx.2 _ hinf)
    exact ⟨⟨hsup, fun z hz => (hy.2 z hz).trans h2⟩, ⟨hinf, fun z hz => (hx.2 z hz).trans h1⟩⟩
  exact ⟨fun x hx y hy => (key x hx y hy).1, fun x hx y hy => (key x hx y hy).2⟩

/-- **Theorem 2.7.1** (Topkis, p. 66): the maximizers of a supermodular function on a lattice form
a sublattice. The domain is a sublattice `S`. -/
theorem theorem_2_7_1 {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α} (hS : IsSublattice S)
    (hf : SupermodularOn f S) : IsSublattice (argmaxOn f S) :=
  theorem_2_7_2 hS fun x hx y hy =>
    ⟨fun h => by linarith [hf hx hy], fun h => by linarith [hf hx hy]⟩

/-- **Theorem 2.7.1** (Topkis, p. 66) for a function that is supermodular on the whole lattice. -/
theorem theorem_2_7_1_univ {α : Type*} [Lattice α] {f : α → ℝ}
    (hf : SupermodularOn f Set.univ) : IsSublattice (argmaxOn f Set.univ) :=
  theorem_2_7_1 ⟨fun _ _ _ _ => Set.mem_univ _, fun _ _ _ _ => Set.mem_univ _⟩ hf

/-- **Theorem 2.7.1** (Topkis, p. 66), dual version: the minimizers of a submodular function on a
sublattice form a sublattice. -/
theorem theorem_2_7_1_min {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α} (hS : IsSublattice S)
    (hf : SubmodularOn f S) : IsSublattice {x | x ∈ S ∧ ∀ y ∈ S, f x ≤ f y} := by
  have h := theorem_2_7_1 hS hf
  rwa [show argmaxOn (fun x => -f x) S = {x | x ∈ S ∧ ∀ y ∈ S, f x ≤ f y} from
    Set.ext fun _ => maximizers_mem_argmaxOn_neg] at h

/-- **Theorem 2.7.5** (Topkis, p. 69): the maximizers of a strictly supermodular function on a
lattice form a chain. -/
theorem theorem_2_7_5 {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α} (hS : IsSublattice S)
    (hf : StrictSupermodularOn f S) : IsChain (· ≤ ·) (argmaxOn f S) := by
  intro x hx y hy _
  by_contra h
  rw [not_or] at h
  linarith [hf hx.1 hy.1 h.1 h.2, hy.2 _ (hS.supClosed hx.1 hy.1),
    hx.2 _ (hS.infClosed hx.1 hy.1)]

/-- **Theorem 2.7.5** (Topkis, p. 69), dual version: the minimizers of a strictly submodular
function on a sublattice form a chain. -/
theorem theorem_2_7_5_min {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α} (hS : IsSublattice S)
    (hf : StrictSubmodularOn f S) : IsChain (· ≤ ·) {x | x ∈ S ∧ ∀ y ∈ S, f x ≤ f y} := by
  have h := theorem_2_7_5 hS hf
  rwa [show argmaxOn (fun x => -f x) S = {x | x ∈ S ∧ ∀ y ∈ S, f x ≤ f y} from
    Set.ext fun _ => maximizers_mem_argmaxOn_neg] at h

/-! ### Corollary 2.7.1 -/

/-- A real-valued function attains its maximum on a nonempty finite set. -/
theorem maximizers_nonempty_of_finite {α : Type*} {f : α → ℝ} {S : Set α} (hfin : S.Finite)
    (hne : S.Nonempty) : (argmaxOn f S).Nonempty := by
  obtain ⟨x, hx, h⟩ := hfin.exists_maximalFor f S hne
  exact ⟨x, hx, fun y hy => (le_total (f y) (f x)).elim id fun h' => h hy h'⟩

/-- **Corollary 2.7.1(a)** (Topkis, p. 67): the maximizers of a supermodular function on a nonempty
finite lattice `S` form a nonempty subcomplete sublattice. -/
theorem corollary_2_7_1_a {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α} (hS : IsSublattice S)
    (hf : SupermodularOn f S) (hfin : S.Finite) (hne : S.Nonempty) :
    (argmaxOn f S).Nonempty ∧ IsSubcomplete (argmaxOn f S) :=
  ⟨maximizers_nonempty_of_finite hfin hne,
    claim_2_3_finite_subcomplete (theorem_2_7_1 hS hf) (hfin.subset maximizers_subset)⟩

/-- **Corollary 2.7.1(b)** (Topkis, p. 67): the maximizers of an upper semicontinuous supermodular
function on a nonempty compact sublattice of `ℝⁿ` form a nonempty compact and subcomplete
sublattice of `ℝⁿ`. -/
theorem corollary_2_7_1_b {ι : Type*} {f : (ι → ℝ) → ℝ} {S : Set (ι → ℝ)} (hS : IsSublattice S)
    (hf : SupermodularOn f S) (hc : IsCompact S) (hne : S.Nonempty)
    (husc : UpperSemicontinuousOn f S) :
    (argmaxOn f S).Nonempty ∧ IsCompact (argmaxOn f S) ∧ IsSubcomplete (argmaxOn f S) := by
  obtain ⟨x, hx, hmax⟩ := husc.exists_isMaxOn hne hc
  have heq : argmaxOn f S = S ∩ f ⁻¹' Set.Ici (f x) := Set.ext fun y =>
    ⟨fun hy => ⟨hy.1, hy.2 x hx⟩, fun hy => ⟨hy.1, fun z hz => (hmax hz).trans hy.2⟩⟩
  have hcomp : IsCompact (argmaxOn f S) := by
    rw [heq]
    exact husc.isCompact_inter_preimage_Ici hc _
  exact ⟨⟨x, hx, fun y hy => hmax hy⟩, hcomp, (theorem_2_3_1 (theorem_2_7_1 hS hf)).2 hcomp⟩

/-- **Corollary 2.7.1**, last statement (Topkis, p. 67), under the conditions of part (a): there
are a greatest and a least maximizer. -/
theorem corollary_2_7_1_a_greatest_least {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α}
    (hS : IsSublattice S) (hf : SupermodularOn f S) (hfin : S.Finite) (hne : S.Nonempty) :
    (∃ g, IsGreatest (argmaxOn f S) g) ∧ ∃ l, IsLeast (argmaxOn f S) l :=
  have h := corollary_2_7_1_a hS hf hfin hne
  ⟨h.2.exists_isGreatest h.1, h.2.exists_isLeast h.1⟩

/-- **Corollary 2.7.1**, last statement (Topkis, p. 67), under the conditions of part (b): there
are a greatest and a least maximizer. -/
theorem corollary_2_7_1_b_greatest_least {ι : Type*} {f : (ι → ℝ) → ℝ} {S : Set (ι → ℝ)}
    (hS : IsSublattice S) (hf : SupermodularOn f S) (hc : IsCompact S) (hne : S.Nonempty)
    (husc : UpperSemicontinuousOn f S) :
    (∃ g, IsGreatest (argmaxOn f S) g) ∧ ∃ l, IsLeast (argmaxOn f S) l :=
  have h := corollary_2_7_1_b hS hf hc hne husc
  ⟨h.2.2.exists_isGreatest h.1, h.2.2.exists_isLeast h.1⟩

/-! ### The analogous properties of concave functions -/

/-- **The analogue of Theorem 2.7.1** (Topkis, p. 66): the maximizers of a concave function on a
convex set form a convex set. -/
theorem claim_2_7_concave_argmax_convex {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ}
    {S : Set E} (hf : ConcaveOn ℝ S f) : Convex ℝ (argmaxOn f S) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hf.1 hx.1 hy.1 ha hb hab, fun z hz => ?_⟩
  have h := hf.2 hx.1 hy.1 ha hb hab
  simp only [smul_eq_mul] at h
  calc f z = a * f z + b * f z := by rw [← add_mul, hab, one_mul]
    _ ≤ a * f x + b * f y :=
      add_le_add (mul_le_mul_of_nonneg_left (hx.2 z hz) ha)
        (mul_le_mul_of_nonneg_left (hy.2 z hz) hb)
    _ ≤ _ := h

/-- **The analogue of Theorem 2.7.5** (Topkis, p. 69): a strictly concave function on a convex set
has at most one maximizer. -/
theorem claim_2_7_strictConcave_argmax_subsingleton {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} {S : Set E} (hf : StrictConcaveOn ℝ S f) : (argmaxOn f S).Subsingleton := by
  intro x hx y hy
  by_contra hxy
  have h := hf.2 hx.1 hy.1 hxy (half_pos one_pos) (half_pos one_pos) (add_halves (1 : ℝ))
  have h1 := hx.2 _ (hf.1 hx.1 hy.1 (half_pos one_pos).le (half_pos one_pos).le
    (add_halves (1 : ℝ)))
  have h2 := hx.2 y hy.1
  have h3 := hy.2 x hx.1
  simp only [smul_eq_mul] at h
  linarith

end Topkis.SupermodularFunctions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Supermodular functions characterized by their sets of maximizers

Topkis, *Supermodularity and Complementarity*, Section 2.7.1, pp. 67-69: the converses of Theorem
2.7.1. A function on a sublattice of `ℝⁿ` is supermodular if each linear perturbation of it has a
sublattice of maximizers on each sublattice of the domain (Theorem 2.7.3). A function on a
sublattice of a product of finitely many chains, with bounded differences, is supermodular if each
separable perturbation of it has a sublattice of maximizers on the whole domain (Theorem 2.7.4).

Separable functions are `Topkis.Lattices.IsSeparable`. Together with Theorem 2.7.1 the converses
give characterizations, `theorem_2_7_3_iff` and `theorem_2_7_4_iff`.
-/

namespace Topkis.SupermodularFunctions

open Topkis.Lattices

/-! ### Perturbations -/

/-- A separable function on a product of chains is a valuation. -/
theorem converses_separable_eq {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {w : (∀ i, X i) → ℝ} (hw : IsSeparable w) (x y : ∀ i, X i) :
    w (x ⊔ y) + w (x ⊓ y) = w x + w y := by
  obtain ⟨g, hg⟩ := hw
  simp only [hg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.sup_apply, Pi.inf_apply]
  rcases le_total (x i) (y i) with h | h
  · rw [sup_eq_right.2 h, inf_eq_left.2 h, add_comm]
  · rw [sup_eq_left.2 h, inf_eq_right.2 h]

/-- **Linear perturbations are separable** (Topkis, p. 67), so the perturbations of Theorem 2.7.3
are among those of Theorem 2.7.4. -/
theorem claim_2_7_linear_separable {ι : Type*} [Fintype ι] (t : ι → ℝ) :
    IsSeparable fun x : ι → ℝ => ∑ i, t i * x i :=
  ⟨fun i a => t i * a, fun _ => rfl⟩

/-- Adding a separable function preserves supermodularity. -/
theorem converses_add_separable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {f w : (∀ i, X i) → ℝ} {S : Set (∀ i, X i)} (hf : SupermodularOn f S) (hw : IsSeparable w) :
    SupermodularOn (fun x => f x + w x) S := fun x hx y hy => by
  have h1 := hf hx hy
  have h2 := converses_separable_eq hw x y
  simp only
  linarith

/-- The four points generated by `x` and `y` form a sublattice. -/
theorem converses_four_isSublattice {α : Type*} [Lattice α] (x y : α) :
    IsSublattice ({x, y, x ⊔ y, x ⊓ y} : Set α) := by
  have h1 : x ⊓ y ≤ x ⊔ y := inf_le_left.trans le_sup_left
  constructor
  · rintro a (rfl | rfl | rfl | rfl) b (rfl | rfl | rfl | rfl) <;>
      simp [sup_comm, h1]
  · rintro a (rfl | rfl | rfl | rfl) b (rfl | rfl | rfl | rfl) <;>
      simp [inf_comm, h1]

/-- For unordered `x` and `y` the set `{x, y}` is not a sublattice. -/
theorem converses_pair_not_isSublattice {α : Type*} [Lattice α] {x y : α} (hxy : ¬x ≤ y)
    (hyx : ¬y ≤ x) : ¬IsSublattice ({x, y} : Set α) := by
  intro h
  rcases h.supClosed (Or.inl rfl) (Or.inr rfl) with h1 | h1
  · exact hyx (sup_eq_left.1 h1)
  · exact hxy (sup_eq_right.1 h1)

/-- If `F` is equal at `x` and `y`, equal at their join and meet, and smaller at the join, then its
maximizers on the four points are `x` and `y`. -/
theorem converses_argmax_four {α : Type*} [Lattice α] {F : α → ℝ} {x y : α} (h1 : F x = F y)
    (h2 : F (x ⊔ y) = F (x ⊓ y)) (h3 : F (x ⊔ y) < F x) :
    argmaxOn F {x, y, x ⊔ y, x ⊓ y} = {x, y} := by
  ext z
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, hz⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd (hz x (Or.inl rfl)) (not_le.2 h3)
    · exact absurd (hz x (Or.inl rfl)) (not_le.2 (h2 ▸ h3))
  · have h4 : ∀ v ∈ ({x, y, x ⊔ y, x ⊓ y} : Set α), F v ≤ F x := by
      rintro v (rfl | rfl | rfl | rfl)
      · exact le_rfl
      · exact h1.ge
      · exact h3.le
      · exact (h2 ▸ h3).le
    rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, h4⟩
    · exact ⟨Or.inr (Or.inl rfl), fun v hv => (h4 v hv).trans h1.le⟩

/-! ### Theorem 2.7.3 -/

/-- **Theorem 2.7.3**, second statement (Topkis, pp. 67-68): if a function `f` on a sublattice `X`
of `ℝⁿ` is not supermodular, then there are unordered `x` and `y` in `X` and a vector `t` such that
the maximizers of `f z + t · z` on the sublattice `{x, y, x ⊔ y, x ⊓ y}` of `X` are `x` and `y`. -/
theorem theorem_2_7_3_moreover {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) (hf : ¬SupermodularOn f X) :
    ∃ x ∈ X, ∃ y ∈ X, ¬x ≤ y ∧ ¬y ≤ x ∧ ({x, y, x ⊔ y, x ⊓ y} : Set (ι → ℝ)) ⊆ X ∧
      ∃ t : ι → ℝ, argmaxOn (fun z => f z + ∑ i, t i * z i) {x, y, x ⊔ y, x ⊓ y} = {x, y} := by
  classical
  simp only [SupermodularOn, not_forall, not_le] at hf
  obtain ⟨x, hx, y, hy, hlt⟩ := hf
  have hxy : ¬x ≤ y := fun h => by
    rw [sup_eq_right.2 h, inf_eq_left.2 h] at hlt
    linarith
  have hyx : ¬y ≤ x := fun h => by
    rw [sup_eq_left.2 h, inf_eq_right.2 h] at hlt
    linarith
  refine ⟨x, hx, y, hy, hxy, hyx, ?_, ?_⟩
  · rintro z (rfl | rfl | rfl | rfl)
    exacts [hx, hy, hX.supClosed hx hy, hX.infClosed hx hy]
  · obtain ⟨j, hj⟩ := not_forall.1 hxy
    obtain ⟨i, hi⟩ := not_forall.1 hyx
    rw [not_le] at hi hj
    set a := (f y - f x + f (x ⊔ y) - f (x ⊓ y)) / (2 * (x i - y i)) with ha
    set b := (f y - f x - f (x ⊔ y) + f (x ⊓ y)) / (2 * (x j - y j)) with hb
    have hi0 : x i - y i ≠ 0 := (sub_neg.2 hi).ne
    have hj0 : x j - y j ≠ 0 := (sub_pos.2 hj).ne'
    have ha' : a * (x i - y i) = (f y - f x + f (x ⊔ y) - f (x ⊓ y)) / 2 := by
      rw [ha]
      field_simp
    have hb' : b * (x j - y j) = (f y - f x - f (x ⊔ y) + f (x ⊓ y)) / 2 := by
      rw [hb]
      field_simp
    have hsum : ∀ z : ι → ℝ, ∑ k, (Pi.single i a + Pi.single j b : ι → ℝ) k * z k =
        a * z i + b * z j := fun z => by
      simp [add_mul, Finset.sum_add_distrib, Pi.single_apply]
    have e1 : (x ⊔ y) i = y i := sup_eq_right.2 hi.le
    have e2 : (x ⊔ y) j = x j := sup_eq_left.2 hj.le
    have e3 : (x ⊓ y) i = x i := inf_eq_left.2 hi.le
    have e4 : (x ⊓ y) j = y j := inf_eq_right.2 hj.le
    refine ⟨Pi.single i a + Pi.single j b, converses_argmax_four ?_ ?_ ?_⟩ <;>
      simp only [hsum, e1, e2, e3, e4] <;> linarith

/-- **Theorem 2.7.3** (Topkis, p. 67): let `f` be a function on a sublattice `X` of `ℝⁿ`. If the
maximizers of `f x + t · x` on `X'` form a sublattice for each sublattice `X'` of `X` and each `t`
in `ℝⁿ`, then `f` is supermodular on `X`. -/
theorem theorem_2_7_3 {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X)
    (h : ∀ X' ⊆ X, IsSublattice X' → ∀ t : ι → ℝ,
      IsSublattice (argmaxOn (fun x => f x + ∑ i, t i * x i) X')) :
    SupermodularOn f X := by
  by_contra hf
  obtain ⟨x, -, y, -, hxy, hyx, hsub, t, ht⟩ := theorem_2_7_3_moreover hX hf
  have h1 := h _ hsub (converses_four_isSublattice x y) t
  rw [ht] at h1
  exact converses_pair_not_isSublattice hxy hyx h1

/-- **The characterization given by Theorems 2.7.1 and 2.7.3** (Topkis, p. 67): `f` is supermodular
on a sublattice `X` of `ℝⁿ` if and only if, for each sublattice of `X`, each linear perturbation of
`f` has a sublattice of maximizers. -/
theorem theorem_2_7_3_iff {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) :
    SupermodularOn f X ↔ ∀ X' ⊆ X, IsSublattice X' → ∀ t : ι → ℝ,
      IsSublattice (argmaxOn (fun x => f x + ∑ i, t i * x i) X') :=
  ⟨fun hf _ hsub hX' t => theorem_2_7_1 hX'
    (converses_add_separable (fun _ hx _ hy => hf (hsub hx) (hsub hy))
      (claim_2_7_linear_separable t)), theorem_2_7_3 hX⟩

/-! ### Theorem 2.7.4 -/

/-- **A pair that violates supermodularity and generates only four points** (first step of the proof
of Theorem 2.7.4, Topkis, p. 68; it is the contrapositive of Theorem 2.6.3). If `f` is not
supermodular on a sublattice `S` of a product of finitely many chains, then the supermodular
inequality fails for some `x`, `y` in `S` such that the elements of `S` whose components are all
taken from `x` or `y` are `x`, `y`, `x ⊔ y` and `x ⊓ y`. -/
theorem converses_exists_pair {ι : Type*} [Finite ι] {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {f : (∀ i, X i) → ℝ} {S : Set (∀ i, X i)} (hS : IsSublattice S) (hf : ¬SupermodularOn f S) :
    ∃ x ∈ S, ∃ y ∈ S, f (x ⊔ y) + f (x ⊓ y) < f x + f y ∧
      S ∩ Set.univ.pi (fun i => {x i, y i}) = {x, y, x ⊔ y, x ⊓ y} := by
  simp only [SupermodularOn, not_forall, not_le] at hf
  obtain ⟨x, hx, y, hy, hlt⟩ := hf
  -- induction on the number of components at which `x` and `y` differ
  induction hn : {i | x i ≠ y i}.ncard using Nat.strong_induction_on generalizing x y with
  | _ n ih =>
    have hxy : ¬x ≤ y := fun h => by
      rw [sup_eq_right.2 h, inf_eq_left.2 h] at hlt
      linarith
    have hyx : ¬y ≤ x := fun h => by
      rw [sup_eq_left.2 h, inf_eq_right.2 h] at hlt
      linarith
    obtain ⟨z, ⟨hz, hzb⟩, w, ⟨hw, hwb⟩, hbox, ⟨I, J, -, -, -, hzI, hwJ⟩, hzx, hwy, hxw, hyz⟩ :=
      theorem_2_2_3_c hS hx hy hxy hyx
    have hmz : x ⊓ y ≤ z := hzI.2.1
    have hmw : x ⊓ y ≤ w := hwJ.2.1
    -- where `x` and `y` agree, so do all four points
    have hagree : ∀ i, x i = y i → z i = x i ∧ w i = x i := fun i h => by
      have h1 : z i = x i ∨ z i = y i := hzb i (Set.mem_univ i)
      have h2 : w i = x i ∨ w i = y i := hwb i (Set.mem_univ i)
      rw [← h] at h1 h2
      exact ⟨h1.elim id id, h2.elim id id⟩
    -- a component at which `z` is `x` and `w` is `y`
    obtain ⟨i, hi⟩ : ∃ i, y i < z i := by
      by_contra h
      push Not at h
      exact hyz.not_ge (sup_le le_rfl h)
    have hzi : z i = x i := (hzb i (Set.mem_univ i)).resolve_right hi.ne'
    have hyxi : y i < x i := hzi ▸ hi
    have hwi : w i = y i := (hwy i).antisymm (by
      have := hmw i
      rwa [Pi.inf_apply, inf_eq_right.2 hyxi.le] at this)
    -- a component at which `w` is `y` and `z` is `x`
    obtain ⟨j, hj⟩ : ∃ j, x j < w j := by
      by_contra h
      push Not at h
      exact hxw.not_ge (sup_le le_rfl h)
    have hwj : w j = y j := (hwb j (Set.mem_univ j)).resolve_left hj.ne'
    have hxyj : x j < y j := hwj ▸ hj
    have hzj : z j = x j := (hzx j).antisymm (by
      have := hmz j
      rwa [Pi.inf_apply, inf_eq_left.2 hxyj.le] at this)
    have hcard : ∀ a b : ∀ i, X i, (∀ k, x k = y k → a k = b k) →
        (∃ k, x k ≠ y k ∧ a k = b k) → {k | a k ≠ b k}.ncard < n := by
      rintro a b h1 ⟨k, h2, h3⟩
      rw [← hn]
      exact Set.ncard_lt_ncard ⟨fun l hl h => hl (h1 l h), fun h => h h2 h3⟩ (Set.toFinite _)
    have hzw := hS.supClosed hz hw
    have hxwS := hS.supClosed hx hw
    have hyzS := hS.supClosed hy hz
    -- lattice identities
    have m1 : z ⊓ w = x ⊓ y := le_antisymm (inf_le_inf hzx hwy) (le_inf hmz hmw)
    have j2 : x ⊔ (z ⊔ w) = x ⊔ w := by rw [← sup_assoc, sup_eq_left.2 hzx]
    have hxw' : x ⊓ w ≤ z := (inf_le_inf_left x hwy).trans hmz
    have hyz' : y ⊓ z ≤ w := by
      rw [inf_comm]
      exact (inf_le_inf_right y hzx).trans hmw
    have m2 : x ⊓ (z ⊔ w) = z := by rw [inf_sup_left, inf_eq_right.2 hzx, sup_eq_left.2 hxw']
    have j3 : y ⊔ (z ⊔ w) = y ⊔ z := by
      rw [sup_comm z w, ← sup_assoc, sup_eq_left.2 hwy]
    have m3 : y ⊓ (z ⊔ w) = w := by rw [inf_sup_left, inf_eq_right.2 hwy, sup_eq_right.2 hyz']
    have j4 : x ⊔ w ⊔ (y ⊔ z) = x ⊔ y := by
      rw [sup_sup_sup_comm, sup_comm w z, ← sup_sup_sup_comm, sup_eq_left.2 hzx,
        sup_eq_left.2 hwy]
    have m4 : (x ⊔ w) ⊓ (y ⊔ z) = z ⊔ w := by
      apply le_antisymm
      · rw [inf_sup_right, inf_sup_left, inf_sup_left]
        refine sup_le (sup_le (hmz.trans le_sup_left) (inf_le_right.trans le_sup_left))
          (sup_le (inf_le_left.trans le_sup_right) (inf_le_left.trans le_sup_right))
      · exact sup_le (le_inf (hzx.trans le_sup_left) le_sup_right)
          (le_inf le_sup_right (hwy.trans le_sup_left))
    by_cases h1 : f (z ⊔ w) + f (z ⊓ w) < f z + f w
    · exact ⟨z, hz, w, hw, h1, hbox⟩
    by_cases h2 : f (x ⊔ (z ⊔ w)) + f (x ⊓ (z ⊔ w)) < f x + f (z ⊔ w)
    · refine ih _ (hcard _ _ (fun k hk => ?_) ⟨i, hyxi.ne', ?_⟩) x hx (z ⊔ w) hzw h2 rfl
      · rw [Pi.sup_apply, (hagree k hk).1, (hagree k hk).2, sup_idem]
      · rw [Pi.sup_apply, hzi, hwi, sup_eq_left.2 hyxi.le]
    by_cases h3 : f (y ⊔ (z ⊔ w)) + f (y ⊓ (z ⊔ w)) < f y + f (z ⊔ w)
    · refine ih _ (hcard _ _ (fun k hk => ?_) ⟨j, hxyj.ne, ?_⟩) y hy (z ⊔ w) hzw h3 rfl
      · rw [Pi.sup_apply, (hagree k hk).1, (hagree k hk).2, sup_idem, hk]
      · rw [Pi.sup_apply, hzj, hwj, sup_eq_right.2 hxyj.le]
    by_cases h4 : f (x ⊔ w ⊔ (y ⊔ z)) + f ((x ⊔ w) ⊓ (y ⊔ z)) < f (x ⊔ w) + f (y ⊔ z)
    · refine ih _ (hcard _ _ (fun k hk => ?_) ⟨i, hyxi.ne', ?_⟩) (x ⊔ w) hxwS (y ⊔ z) hyzS h4 rfl
      · rw [Pi.sup_apply, Pi.sup_apply, (hagree k hk).1, (hagree k hk).2, hk]
      · rw [Pi.sup_apply, Pi.sup_apply, hzi, hwi, sup_comm]
    rw [m1] at h1
    rw [j2, m2] at h2
    rw [j3, m3] at h3
    rw [j4, m4] at h4
    linarith

/-- **Theorem 2.7.4** (Topkis, p. 68): let `f` be a function on a sublattice `S` of a product of
finitely many chains, with `f y - f x < γ / 2` for some `γ` and all `x`, `y` in `S`. If the
maximizers of `f x + w x` on `S` form a sublattice for each separable function `w`, then `f` is
supermodular on `S`. -/
theorem theorem_2_7_4 {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {f : (∀ i, X i) → ℝ} {S : Set (∀ i, X i)} (hS : IsSublattice S)
    (hγ : ∃ γ : ℝ, ∀ x ∈ S, ∀ y ∈ S, f y - f x < γ / 2)
    (h : ∀ w : (∀ i, X i) → ℝ, IsSeparable w → IsSublattice (argmaxOn (fun x => f x + w x) S)) :
    SupermodularOn f S := by
  classical
  by_contra hf
  obtain ⟨x, hx, y, hy, hlt, hbox⟩ := converses_exists_pair hS hf
  obtain ⟨γ, hγ⟩ := hγ
  have hxy : ¬x ≤ y := fun h => by
    rw [sup_eq_right.2 h, inf_eq_left.2 h] at hlt
    linarith
  have hyx : ¬y ≤ x := fun h => by
    rw [sup_eq_left.2 h, inf_eq_right.2 h] at hlt
    linarith
  obtain ⟨j, hj⟩ := not_forall.1 hxy
  obtain ⟨i, hi⟩ := not_forall.1 hyx
  rw [not_le] at hi hj
  have hij : i ≠ j := by
    rintro rfl
    exact lt_asymm hi hj
  have hsup := hS.supClosed hx hy
  have hinf := hS.infClosed hx hy
  set a := (f x - f y - f (x ⊔ y) + f (x ⊓ y)) / 2 with ha
  set b := (f x - f y + f (x ⊔ y) - f (x ⊓ y)) / 2 with hb
  let c : ι → ℝ := fun k => if k = i then a else if k = j then b else 0
  have hci : c i = a := by simp [c]
  have hcj : c j = b := by simp [c, hij.symm]
  have hc0 : ∀ k, k ≠ i ∧ k ≠ j → c k = 0 := fun k hk => by simp [c, hk.1, hk.2]
  let g : ∀ k, X k → ℝ := fun k v => if v = x k then 0 else if v = y k then c k else -γ
  have hgx : ∀ k, g k (x k) = 0 := fun k => by simp [g]
  have hgy : ∀ k, x k ≠ y k → g k (y k) = c k := fun k hk => by simp [g, hk.symm]
  let w : (∀ i, X i) → ℝ := fun z => ∑ k, g k (z k)
  have hw : IsSeparable w := ⟨g, fun _ => rfl⟩
  -- the value of `w` at a point whose components are taken from `x` or `y`
  have hwbox : ∀ z : ∀ i, X i, (∀ k, z k = x k ∨ z k = y k) → w z = g i (z i) + g j (z j) := by
    intro z hz
    refine Fintype.sum_eq_add i j hij fun k hk => ?_
    rcases hz k with h1 | h1
    · rw [h1, hgx]
    · by_cases h2 : x k = y k
      · rw [h1, ← h2, hgx]
      · rw [h1, hgy k h2, hc0 k hk]
  have hwx : w x = 0 := by rw [hwbox x fun k => Or.inl rfl, hgx, hgx, add_zero]
  have hwy : w y = a + b := by
    rw [hwbox y fun k => Or.inr rfl, hgy i hi.ne, hgy j hj.ne', hci, hcj]
  have hws : w (x ⊔ y) = a := by
    rw [hwbox (x ⊔ y) fun k => max_choice (x k) (y k), Pi.sup_apply, Pi.sup_apply,
      sup_eq_right.2 hi.le, sup_eq_left.2 hj.le, hgy i hi.ne, hgx, hci, add_zero]
  have hwi : w (x ⊓ y) = b := by
    rw [hwbox (x ⊓ y) fun k => min_choice (x k) (y k), Pi.inf_apply, Pi.inf_apply,
      inf_eq_left.2 hi.le, inf_eq_right.2 hj.le, hgy j hj.ne', hgx, hcj, zero_add]
  have hγ0 : 0 < γ := by linarith [hγ x hx x hx]
  have hF1 : f x + w x = f y + w y := by rw [hwx, hwy]; linarith
  have hF2 : f (x ⊔ y) + w (x ⊔ y) = f (x ⊓ y) + w (x ⊓ y) := by rw [hws, hwi]; linarith
  have hF3 : f (x ⊔ y) + w (x ⊔ y) < f x + w x := by rw [hwx, hws]; linarith
  -- the other points of `S` are worse than `x`
  have hout : ∀ z ∈ S, z ∉ Set.univ.pi (fun i => ({x i, y i} : Set (X i))) →
      f z + w z < f x + w x := by
    intro z hz hzb
    obtain ⟨k, hk⟩ : ∃ k, ¬(z k = x k ∨ z k = y k) := by
      by_contra h1
      push Not at h1
      exact hzb fun k _ => h1 k
    rw [not_or] at hk
    have h1 : ∀ l, g l (z l) ≤ max (c l) 0 + if l = k then -γ else 0 := by
      intro l
      by_cases hl : l = k
      · subst hl
        simp only [g, hk.1, hk.2, ↓reduceIte]
        linarith [le_max_right (c l) 0]
      · simp only [g, hl, ↓reduceIte, add_zero]
        split_ifs
        · exact le_max_right _ _
        · exact le_max_left _ _
        · exact (neg_nonpos.2 hγ0.le).trans (le_max_right _ _)
    have h2 : w z ≤ max a 0 + max b 0 - γ := by
      refine (Finset.sum_le_sum fun l _ => h1 l).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k, Fintype.sum_eq_add i j hij
        fun l hl => by rw [hc0 l hl, max_self], hci, hcj]
      simp [sub_eq_add_neg]
    have h3 := hγ x hx z hz
    have h4 := hγ y hy x hx
    have h5 := hγ _ hsup _ hinf
    have h6 := hγ _ hinf _ hsup
    rw [hwx]
    rcases max_cases a 0 with ⟨h7, -⟩ | ⟨h7, -⟩ <;> rcases max_cases b 0 with ⟨h8, -⟩ | ⟨h8, -⟩ <;>
      rw [h7, h8] at h2 <;> linarith
  have harg : argmaxOn (fun z => f z + w z) S = {x, y} := by
    rw [← converses_argmax_four (F := fun z => f z + w z) hF1 hF2 hF3, ← hbox]
    ext z
    constructor
    · rintro ⟨hz, hmax⟩
      have hzb : z ∈ Set.univ.pi (fun i => ({x i, y i} : Set (X i))) := by
        by_contra hzb
        exact (hout z hz hzb).not_ge (hmax x hx)
      exact ⟨⟨hz, hzb⟩, fun v hv => hmax v hv.1⟩
    · rintro ⟨hz, hmax⟩
      refine ⟨hz.1, fun v hv => ?_⟩
      by_cases hvb : v ∈ Set.univ.pi (fun i => ({x i, y i} : Set (X i)))
      · exact hmax v ⟨hv, hvb⟩
      · exact (hout v hv hvb).le.trans (hmax x ⟨hx, fun _ _ => Or.inl rfl⟩)
  have h1 := h w hw
  rw [harg] at h1
  exact converses_pair_not_isSublattice hxy hyx h1

/-- **The characterization given by Theorems 2.7.1 and 2.7.4** (Topkis, pp. 67-68): a function with
bounded differences on a sublattice of a product of finitely many chains is supermodular if and only
if each separable perturbation of it has a sublattice of maximizers. -/
theorem theorem_2_7_4_iff {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {f : (∀ i, X i) → ℝ} {S : Set (∀ i, X i)} (hS : IsSublattice S)
    (hγ : ∃ γ : ℝ, ∀ x ∈ S, ∀ y ∈ S, f y - f x < γ / 2) :
    SupermodularOn f S ↔ ∀ w : (∀ i, X i) → ℝ, IsSeparable w →
      IsSublattice (argmaxOn (fun x => f x + w x) S) :=
  ⟨fun hf _ hw => theorem_2_7_1 hS (converses_add_separable hf hw), theorem_2_7_4 hS hγ⟩

end Topkis.SupermodularFunctions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Preservation of supermodularity under maximization

Topkis, *Supermodularity and Complementarity*, Section 2.7.2, pp. 70-71: if `f (x, t)` is
supermodular on a sublattice `S` of `α × τ`, then its supremum over the section of `S` at `t` is
supermodular in `t` on the projection of `S` (Theorem 2.7.6); if `f` is strictly supermodular and
the maxima are attained, then the maximum is strictly supermodular (Theorem 2.7.7).

* `partialSup f S t` and `partialInf f S t` are the supremum and the infimum over the section of
  `S` at `t`. "Finite on the projection" is the hypothesis that `f` is bounded above on each
  section; a section at a point of the projection is nonempty.
* The versions ending in `_isLUB` are for any function `g` whose value `g t` is the least upper
  bound over the section. They do not use `sSup` and need no separate boundedness hypothesis.
  The versions ending in `_max` are for an attained maximum.
* `preservation_map` maximizes over the fibres of a map that preserves the lattice operations. The
  theorems of the book are the case of a projection.
* Versions ending in `_min` are the dual ones: minimizing a submodular function.
-/

namespace Topkis.SupermodularFunctions

open Topkis.Lattices

/-- The supremum of `f (x, t)` over `x` in the section of `S` at `t` (Topkis, p. 70). -/
noncomputable def partialSup {α τ : Type*} (f : α × τ → ℝ) (S : Set (α × τ)) (t : τ) : ℝ :=
  sSup ((fun x => f (x, t)) '' sectionAt S t)

/-- The infimum of `f (x, t)` over `x` in the section of `S` at `t`. -/
noncomputable def partialInf {α τ : Type*} (f : α × τ → ℝ) (S : Set (α × τ)) (t : τ) : ℝ :=
  sInf ((fun x => f (x, t)) '' sectionAt S t)

/-- The section of `S` at a point of its projection is nonempty. -/
theorem preservation_section_nonempty {α τ : Type*} {S : Set (α × τ)} {t : τ}
    (ht : t ∈ Prod.snd '' S) : (sectionAt S t).Nonempty := by
  obtain ⟨⟨x, _⟩, hx, rfl⟩ := ht
  exact ⟨x, hx⟩

/-- On the projection, `partialSup` is the least upper bound over the section when `f` is bounded
above on the section. -/
theorem partialSup_isLUB {α τ : Type*} {f : α × τ → ℝ} {S : Set (α × τ)} {t : τ}
    (ht : t ∈ Prod.snd '' S) (hb : BddAbove ((fun x => f (x, t)) '' sectionAt S t)) :
    IsLUB ((fun x => f (x, t)) '' sectionAt S t) (partialSup f S t) :=
  isLUB_csSup ((preservation_section_nonempty ht).image _) hb

/-- On the projection, `partialInf` is the greatest lower bound over the section when `f` is
bounded below on the section. -/
theorem partialInf_isGLB {α τ : Type*} {f : α × τ → ℝ} {S : Set (α × τ)} {t : τ}
    (ht : t ∈ Prod.snd '' S) (hb : BddBelow ((fun x => f (x, t)) '' sectionAt S t)) :
    IsGLB ((fun x => f (x, t)) '' sectionAt S t) (partialInf f S t) :=
  isGLB_csInf ((preservation_section_nonempty ht).image _) hb

/-- `partialSup` is the attained maximum when there is one. -/
theorem partialSup_eq_of_isGreatest {α τ : Type*} {f : α × τ → ℝ} {S : Set (α × τ)} {t : τ}
    {m : ℝ} (h : IsGreatest ((fun x => f (x, t)) '' sectionAt S t) m) : partialSup f S t = m :=
  h.csSup_eq

/-- `partialInf` is the attained minimum when there is one. -/
theorem partialInf_eq_of_isLeast {α τ : Type*} {f : α × τ → ℝ} {S : Set (α × τ)} {t : τ}
    {m : ℝ} (h : IsLeast ((fun x => f (x, t)) '' sectionAt S t) m) : partialInf f S t = m :=
  h.csInf_eq

/-! ### Maximizing over the fibres of a map -/

/-- **Supermodularity under maximization over fibres**, the general form of Theorem 2.7.6 (Topkis,
p. 70): let `f` be supermodular on a sublattice `S`, let the map `p` preserve the lattice operations
on `S`, and let `g t` be the finite supremum of `f` over the points of `S` that `p` sends to `t`.
Then `g` is supermodular on the image of `S`. -/
theorem preservation_map {α τ : Type*} [Lattice α] [Lattice τ] {f : α → ℝ} {S : Set α}
    (hS : IsSublattice S) (hf : SupermodularOn f S) {p : α → τ}
    (hsup : ∀ x ∈ S, ∀ y ∈ S, p (x ⊔ y) = p x ⊔ p y)
    (hinf : ∀ x ∈ S, ∀ y ∈ S, p (x ⊓ y) = p x ⊓ p y) {g : τ → ℝ}
    (hg : ∀ t ∈ p '' S, IsLUB (f '' {x | x ∈ S ∧ p x = t}) (g t)) :
    SupermodularOn g (p '' S) := by
  intro s hs t ht
  have key : ∀ x, x ∈ S → p x = s → ∀ y, y ∈ S → p y = t →
      f x + f y ≤ g (s ⊔ t) + g (s ⊓ t) := by
    rintro x hx rfl y hy rfl
    have h1 := hS.supClosed hx hy
    have h2 := hS.infClosed hx hy
    have h3 := (hg (p x ⊔ p y) ⟨_, h1, hsup x hx y hy⟩).1 ⟨_, ⟨h1, hsup x hx y hy⟩, rfl⟩
    have h4 := (hg (p x ⊓ p y) ⟨_, h2, hinf x hx y hy⟩).1 ⟨_, ⟨h2, hinf x hx y hy⟩, rfl⟩
    linarith [hf hx hy]
  have h1 : ∀ x, x ∈ S → p x = s → f x ≤ g (s ⊔ t) + g (s ⊓ t) - g t := by
    intro x hx hxs
    have : g t ≤ g (s ⊔ t) + g (s ⊓ t) - f x := (hg t ht).2 (by
      rintro _ ⟨y, ⟨hy, hyt⟩, rfl⟩
      linarith [key x hx hxs y hy hyt])
    linarith
  have h2 : g s ≤ g (s ⊔ t) + g (s ⊓ t) - g t := (hg s hs).2 (by
    rintro _ ⟨x, ⟨hx, hxs⟩, rfl⟩
    exact h1 x hx hxs)
  linarith

/-- **Strict supermodularity under maximization over fibres**, the general form of Theorem 2.7.7
(Topkis, p. 71). The maximum over each fibre is attained. -/
theorem preservation_map_strict {α τ : Type*} [Lattice α] [Lattice τ] {f : α → ℝ} {S : Set α}
    (hS : IsSublattice S) (hf : StrictSupermodularOn f S) {p : α → τ}
    (hsup : ∀ x ∈ S, ∀ y ∈ S, p (x ⊔ y) = p x ⊔ p y)
    (hinf : ∀ x ∈ S, ∀ y ∈ S, p (x ⊓ y) = p x ⊓ p y) {g : τ → ℝ}
    (hg : ∀ t ∈ p '' S, IsGreatest (f '' {x | x ∈ S ∧ p x = t}) (g t)) :
    StrictSupermodularOn g (p '' S) := by
  intro s hs t ht hst hts
  obtain ⟨x, ⟨hx, rfl⟩, hgx⟩ := (hg s hs).1
  obtain ⟨y, ⟨hy, rfl⟩, hgy⟩ := (hg t ht).1
  have h1 := hS.supClosed hx hy
  have h2 := hS.infClosed hx hy
  have h3 := (hg (p x ⊔ p y) ⟨_, h1, hsup x hx y hy⟩).2 ⟨_, ⟨h1, hsup x hx y hy⟩, rfl⟩
  have h4 := (hg (p x ⊓ p y) ⟨_, h2, hinf x hx y hy⟩).2 ⟨_, ⟨h2, hinf x hx y hy⟩, rfl⟩
  have h5 : ¬x ≤ y := fun h => hst (by
    have h6 := hsup x hx y hy
    rw [sup_eq_right.2 h] at h6
    exact h6 ▸ le_sup_left)
  have h6 : ¬y ≤ x := fun h => hts (by
    have h6 := hsup x hx y hy
    rw [sup_eq_left.2 h] at h6
    exact h6 ▸ le_sup_right)
  linarith [hf hx hy h5 h6]

/-- The values of `f` on a section are its values on a fibre of the projection. -/
theorem preservation_image_section {α τ : Type*} (f : α × τ → ℝ) (S : Set (α × τ)) (t : τ) :
    f '' {q | q ∈ S ∧ q.2 = t} = (fun x => f (x, t)) '' sectionAt S t := by
  ext r
  constructor
  · rintro ⟨⟨x, _⟩, ⟨hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x, t), ⟨hx, rfl⟩, rfl⟩

/-! ### Theorem 2.7.6 -/

/-- **Theorem 2.7.6** (Topkis, p. 70), for any function `g` whose value at each point `t` of the
projection of `S` is the least upper bound of `f (x, t)` over the section of `S` at `t`. -/
theorem theorem_2_7_6_isLUB {α τ : Type*} [Lattice α] [Lattice τ] {f : α × τ → ℝ}
    {S : Set (α × τ)} (hS : IsSublattice S) (hf : SupermodularOn f S) {g : τ → ℝ}
    (hg : ∀ t ∈ Prod.snd '' S, IsLUB ((fun x => f (x, t)) '' sectionAt S t) (g t)) :
    SupermodularOn g (Prod.snd '' S) :=
  preservation_map hS hf (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) fun t ht => by
    rw [preservation_image_section]
    exact hg t ht

/-- **Theorem 2.7.6** (Topkis, p. 70): if `f (x, t)` is supermodular on a sublattice `S` of `α × τ`
and its supremum over the section of `S` at `t` is finite for each `t` in the projection of `S`,
then this supremum is supermodular in `t` on the projection. No maximum need be attained. -/
theorem theorem_2_7_6 {α τ : Type*} [Lattice α] [Lattice τ] {f : α × τ → ℝ} {S : Set (α × τ)}
    (hS : IsSublattice S) (hf : SupermodularOn f S)
    (hb : ∀ t ∈ Prod.snd '' S, BddAbove ((fun x => f (x, t)) '' sectionAt S t)) :
    SupermodularOn (partialSup f S) (Prod.snd '' S) :=
  theorem_2_7_6_isLUB hS hf fun t ht => partialSup_isLUB ht (hb t ht)

/-- **Theorem 2.7.6** (Topkis, p. 70) with attained maxima. -/
theorem theorem_2_7_6_max {α τ : Type*} [Lattice α] [Lattice τ] {f : α × τ → ℝ}
    {S : Set (α × τ)} (hS : IsSublattice S) (hf : SupermodularOn f S) {g : τ → ℝ}
    (hg : ∀ t ∈ Prod.snd '' S, IsGreatest ((fun x => f (x, t)) '' sectionAt S t) (g t)) :
    SupermodularOn g (Prod.snd '' S) :=
  theorem_2_7_6_isLUB hS hf fun t ht => (hg t ht).isLUB

/-- **Theorem 2.7.6** (Topkis, p. 70) with finite sections: the maxima are attained and the maximum
is supermodular. -/
theorem theorem_2_7_6_finite {α τ : Type*} [Lattice α] [Lattice τ] {f : α × τ → ℝ}
    {S : Set (α × τ)} (hS : IsSublattice S) (hf : SupermodularOn f S)
    (hfin : ∀ t ∈ Prod.snd '' S, (sectionAt S t).Finite) :
    SupermodularOn (partialSup f S) (Prod.snd '' S) ∧ ∀ t ∈ Prod.snd '' S,
      ∃ x ∈ sectionAt S t, f (x, t) = partialSup f S t :=
  ⟨theorem_2_7_6 hS hf fun t ht => ((hfin t ht).image _).bddAbove, fun t ht =>
    ((preservation_section_nonempty ht).image _).csSup_mem ((hfin t ht).image _)⟩

/-- **Theorem 2.7.6** (Topkis, p. 70) with a feasible set `X` that does not depend on the parameter:
if `f (x, t)` is supermodular on `X × D` for sublattices `X` and `D`, `X` is nonempty and `f` is
bounded above in `x` for each `t`, then the supremum over `X` is supermodular in `t` on `D`. -/
theorem theorem_2_7_6_prod {α τ : Type*} [Lattice α] [Lattice τ] {f : α × τ → ℝ} {X : Set α}
    {D : Set τ} (hX : IsSublattice X) (hD : IsSublattice D) (hne : X.Nonempty)
    (hf : SupermodularOn f (X ×ˢ D)) (hb : ∀ t ∈ D, BddAbove ((fun x => f (x, t)) '' X)) :
    SupermodularOn (fun t => sSup ((fun x => f (x, t)) '' X)) D := by
  have hS : IsSublattice (X ×ˢ D) :=
    ⟨fun a ha b hb => ⟨hX.supClosed ha.1 hb.1, hD.supClosed ha.2 hb.2⟩,
      fun a ha b hb => ⟨hX.infClosed ha.1 hb.1, hD.infClosed ha.2 hb.2⟩⟩
  have h := theorem_2_7_6_isLUB hS hf (g := fun t => sSup ((fun x => f (x, t)) '' X)) (by
    rintro _ ⟨⟨x, t⟩, ⟨_, ht⟩, rfl⟩
    have hsec : sectionAt (X ×ˢ D) t = X := Set.ext fun y => ⟨fun h => h.1, fun h => ⟨h, ht⟩⟩
    rw [hsec]
    exact isLUB_csSup (hne.image _) (hb t ht))
  rwa [Set.snd_image_prod hne] at h

/-- **Theorem 2.7.6** (Topkis, p. 70) for a finite feasible set given as a `Finset`. -/
theorem theorem_2_7_6_finset {α τ : Type*} [Lattice α] [Lattice τ] {f : α × τ → ℝ}
    {X : Finset α} {D : Set τ} (hX : IsSublattice (X : Set α)) (hD : IsSublattice D)
    (hne : X.Nonempty) (hf : SupermodularOn f ((X : Set α) ×ˢ D)) :
    SupermodularOn (fun t => X.sup' hne fun x => f (x, t)) D := by
  have h := theorem_2_7_6_prod hX hD hne hf fun t _ => (X.finite_toSet.image _).bddAbove
  simpa only [Finset.sup'_eq_csSup_image] using h

/-! ### Theorem 2.7.7 -/

/-- **Theorem 2.7.7** (Topkis, p. 71): if `f (x, t)` is strictly supermodular on a sublattice `S` of
`α × τ` and `g t` is its attained maximum over the section of `S` at `t`, for each `t` in the
projection of `S`, then `g` is strictly supermodular on the projection. -/
theorem theorem_2_7_7 {α τ : Type*} [Lattice α] [Lattice τ] {f : α × τ → ℝ} {S : Set (α × τ)}
    (hS : IsSublattice S) (hf : StrictSupermodularOn f S) {g : τ → ℝ}
    (hg : ∀ t ∈ Prod.snd '' S, IsGreatest ((fun x => f (x, t)) '' sectionAt S t) (g t)) :
    StrictSupermodularOn g (Prod.snd '' S) :=
  preservation_map_strict hS hf (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) fun t ht => by
    rw [preservation_image_section]
    exact hg t ht

/-- **Theorem 2.7.7** (Topkis, p. 71) for the function `partialSup`. The maximum is attained when
some point of the section is a maximizer. -/
theorem theorem_2_7_7_partialSup {α τ : Type*} [Lattice α] [Lattice τ] {f : α × τ → ℝ}
    {S : Set (α × τ)} (hS : IsSublattice S) (hf : StrictSupermodularOn f S)
    (hg : ∀ t ∈ Prod.snd '' S, (argmaxOn (fun x => f (x, t)) (sectionAt S t)).Nonempty) :
    StrictSupermodularOn (partialSup f S) (Prod.snd '' S) :=
  theorem_2_7_7 hS hf fun t ht => by
    obtain ⟨x, hx, hmax⟩ := hg t ht
    have h : IsGreatest ((fun x => f (x, t)) '' sectionAt S t) (f (x, t)) :=
      ⟨⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmax y hy⟩
    rwa [partialSup_eq_of_isGreatest h]

/-! ### Minimizing a submodular function -/

/-- **Theorem 2.7.6** (Topkis, p. 70), dual version: if `f (x, t)` is submodular on a sublattice `S`
of `α × τ` and `g t` is its greatest lower bound over the section of `S` at `t`, then `g` is
submodular on the projection of `S`. -/
theorem theorem_2_7_6_min_isGLB {α τ : Type*} [Lattice α] [Lattice τ] {f : α × τ → ℝ}
    {S : Set (α × τ)} (hS : IsSublattice S) (hf : SubmodularOn f S) {g : τ → ℝ}
    (hg : ∀ t ∈ Prod.snd '' S, IsGLB ((fun x => f (x, t)) '' sectionAt S t) (g t)) :
    SubmodularOn g (Prod.snd '' S) :=
  theorem_2_7_6_isLUB hS hf fun t ht => by
    refine ⟨?_, fun b hb => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact neg_le_neg ((hg t ht).1 ⟨x, hx, rfl⟩)
    · refine neg_le.1 ((hg t ht).2 ?_)
      rintro _ ⟨x, hx, rfl⟩
      exact neg_le.1 (hb ⟨x, hx, rfl⟩)

/-- **Theorem 2.7.6** (Topkis, p. 70), dual version: the finite infimum of a submodular function
`f (x, t)` over the sections of a sublattice is submodular in `t` on the projection. -/
theorem theorem_2_7_6_min {α τ : Type*} [Lattice α] [Lattice τ] {f : α × τ → ℝ}
    {S : Set (α × τ)} (hS : IsSublattice S) (hf : SubmodularOn f S)
    (hb : ∀ t ∈ Prod.snd '' S, BddBelow ((fun x => f (x, t)) '' sectionAt S t)) :
    SubmodularOn (partialInf f S) (Prod.snd '' S) :=
  theorem_2_7_6_min_isGLB hS hf fun t ht => partialInf_isGLB ht (hb t ht)

/-- **Theorem 2.7.7** (Topkis, p. 71), dual version: the attained minimum of a strictly submodular
function `f (x, t)` over the sections of a sublattice is strictly submodular in `t`. -/
theorem theorem_2_7_7_min {α τ : Type*} [Lattice α] [Lattice τ] {f : α × τ → ℝ}
    {S : Set (α × τ)} (hS : IsSublattice S) (hf : StrictSubmodularOn f S) {g : τ → ℝ}
    (hg : ∀ t ∈ Prod.snd '' S, IsLeast ((fun x => f (x, t)) '' sectionAt S t) (g t)) :
    StrictSubmodularOn g (Prod.snd '' S) :=
  theorem_2_7_7 hS hf fun t ht => by
    obtain ⟨x, hx, hxg⟩ := (hg t ht).1
    refine ⟨⟨x, hx, congrArg Neg.neg hxg⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact neg_le_neg ((hg t ht).2 ⟨y, hy, rfl⟩)

/-! ### The analogous property of concave functions -/

/-- **Concavity under maximization** (Dantzig; Topkis, p. 70): if `f (x, t)` is concave on a convex
set `S` and `g t` is its finite supremum over the section of `S` at `t`, then `g` is concave on the
projection of `S`. -/
theorem claim_2_7_concave_partialSup {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {f : E × F → ℝ} {S : Set (E × F)} (hf : ConcaveOn ℝ S f)
    {g : F → ℝ}
    (hg : ∀ t ∈ Prod.snd '' S, IsLUB ((fun x => f (x, t)) '' sectionAt S t) (g t)) :
    ConcaveOn ℝ (Prod.snd '' S) g := by
  refine ⟨hf.1.linear_image (LinearMap.snd ℝ E F), fun s hs t ht a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have key : ∀ x ∈ sectionAt S s, ∀ y ∈ sectionAt S t,
      a * f (x, s) + b * f (y, t) ≤ g (a • s + b • t) := by
    intro x hx y hy
    have h1 := hf.1 hx hy ha hb hab
    exact (hf.2 hx hy ha hb hab).trans ((hg _ ⟨_, h1, rfl⟩).1 ⟨a • x + b • y, h1, rfl⟩)
  have scale : ∀ (c : ℝ) (u : F) (C : ℝ), 0 ≤ c → u ∈ Prod.snd '' S →
      (∀ x ∈ sectionAt S u, c * f (x, u) ≤ C) → c * g u ≤ C := by
    intro c u C hc hu h
    rcases hc.eq_or_lt with rfl | hc
    · obtain ⟨x, hx⟩ := preservation_section_nonempty hu
      simpa using h x hx
    · rw [← le_div_iff₀' hc]
      refine (hg u hu).2 ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (le_div_iff₀' hc).2 (h x hx)
  have h1 : ∀ x ∈ sectionAt S s, a * f (x, s) ≤ g (a • s + b • t) - b * g t := fun x hx => by
    have := scale b t (g (a • s + b • t) - a * f (x, s)) hb ht fun y hy => by
      linarith [key x hx y hy]
    linarith
  linarith [scale a s _ ha hs h1]

end Topkis.SupermodularFunctions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Complementary products under optimization

Topkis, *Supermodularity and Complementarity*, Section 2.7.2, pp. 71-73: Examples 2.7.1-2.7.3 and
Corollaries 2.7.2-2.7.4, which apply Theorem 2.7.6 to the three consumption models of Examples
2.1.1-2.1.3 (pp. 8-9). Products are complements when the utility function has increasing differences
in the consumption levels, `IncreasingDiffPiOn`.

* `optimizedUtility f X I`: utility after optimizing over the products in `I` (Example 2.7.1).
* `netValue f X p`: the optimal value of `f x - p · x` over `X` at prices `p` (Example 2.7.2).
* `availableUtility f X I`: optimal utility when only the products in `I` are available (Example
  2.7.3).

The set of products is any type `ι`, finite only where a sum over the products is taken.
-/

namespace Topkis.SupermodularFunctions

open Topkis.Lattices

/-- A supermodular function on a subset of a product has increasing differences. This is the step
from supermodularity to complementarity that Examples 2.7.1-2.7.3 use. -/
theorem complementary_increasingDiff {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {f : (∀ i, X i) → ℝ} {S : Set (∀ i, X i)} (hf : SupermodularOn f S) :
    IncreasingDiffPiOn f S := by
  intro i j hij z x y s t hxy hst _ hys hxt _
  have hsup : Function.update (Function.update z i x) j t ⊔
      Function.update (Function.update z i y) j s =
      Function.update (Function.update z i y) j t := by
    funext k
    by_cases hk : k = j
    · subst hk
      simp [sup_eq_left.2 hst]
    · by_cases hk' : k = i
      · subst hk'
        simp [hk, sup_eq_right.2 hxy]
      · simp [hk, hk']
  have hinf : Function.update (Function.update z i x) j t ⊓
      Function.update (Function.update z i y) j s =
      Function.update (Function.update z i x) j s := by
    funext k
    by_cases hk : k = j
    · subst hk
      simp [inf_eq_right.2 hst]
    · by_cases hk' : k = i
      · subst hk'
        simp [hk, inf_eq_left.2 hxy]
      · simp [hk, hk']
  have h := hf hxt hys
  rw [hsup, hinf] at h
  simp only
  linarith

/-! ### Optimizing over some of the products: Example 2.7.1 and Corollary 2.7.2 -/

/-- The projection of a vector on the coordinates in `J`. -/
def coordProj {ι : Type*} (J : Set ι) (x : ι → ℝ) : J → ℝ := fun i => x i

/-- The utility that remains after optimizing over the products in `I` (Topkis, p. 71): the supremum
of `f x` over the vectors `x` in `X` whose coordinates outside `I` are given by `y`. -/
noncomputable def optimizedUtility {ι : Type*} (f : (ι → ℝ) → ℝ) (X : Set (ι → ℝ)) (I : Set ι)
    (y : ↥Iᶜ → ℝ) : ℝ :=
  sSup (f '' {x | x ∈ X ∧ coordProj Iᶜ x = y})

/-- **Corollary 2.7.2** (Topkis, p. 71): if `f` is supermodular and bounded above on a sublattice
`X` of `ℝⁿ`, then its supremum over the coordinates in `I` is supermodular in the other coordinates,
on the projection of `X`. The book takes `I` nonempty and different from the set of all indices;
this is not needed. -/
theorem corollary_2_7_2 {ι : Type*} {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)} (hX : IsSublattice X)
    (hf : SupermodularOn f X) (hb : BddAbove (f '' X)) (I : Set ι) :
    SupermodularOn (optimizedUtility f X I) (coordProj Iᶜ '' X) :=
  preservation_map hX hf (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) fun y hy => by
    obtain ⟨x, hx, hxy⟩ := hy
    exact isLUB_csSup ⟨f x, x, ⟨hx, hxy⟩, rfl⟩
      (hb.mono (Set.image_mono fun _ h => h.1))

/-- **Example 2.7.1** (Topkis, p. 71): if utility `f` is supermodular and bounded above on a
sublattice `X` of `ℝⁿ`, then the products are complements, the utility that remains after optimizing
over the products in `I` is supermodular, and the other products remain complements. -/
theorem example_2_7_1 {ι : Type*} [DecidableEq ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) (hf : SupermodularOn f X) (hb : BddAbove (f '' X)) (I : Set ι) :
    IncreasingDiffPiOn f X ∧ SupermodularOn (optimizedUtility f X I) (coordProj Iᶜ '' X) ∧
      IncreasingDiffPiOn (optimizedUtility f X I) (coordProj Iᶜ '' X) :=
  have h := corollary_2_7_2 hX hf hb I
  ⟨complementary_increasingDiff hf, h, complementary_increasingDiff h⟩

/-! ### Prices: Example 2.7.2 and Corollary 2.7.3 -/

/-- The optimal net value at prices `p` (Topkis, p. 72): the supremum of `f x - p · x` over `X`. -/
noncomputable def netValue {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) (X : Set (ι → ℝ))
    (p : ι → ℝ) : ℝ :=
  sSup ((fun x => f x - ∑ i, p i * x i) '' X)

/-- The product `a b` is supermodular on the plane. -/
theorem complementary_mul_supermodular (a b c d : ℝ) :
    a * b + c * d ≤ max a c * max b d + min a c * min b d := by
  rcases le_total a c with h1 | h1 <;> rcases le_total b d with h2 | h2 <;>
    simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, h1, h2] <;>
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

/-- **Example 2.7.2**, first step (Topkis, p. 72): if `f` is supermodular on `X`, then `f x + t · x`
is supermodular in `(x, t)` on `X × ℝⁿ`. -/
theorem example_2_7_2_joint {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hf : SupermodularOn f X) :
    SupermodularOn (fun q : (ι → ℝ) × (ι → ℝ) => f q.1 + ∑ i, q.2 i * q.1 i)
      (X ×ˢ Set.univ) := by
  intro p hp q hq
  have h1 := hf hp.1 hq.1
  have h2 : ∑ i, p.2 i * p.1 i + ∑ i, q.2 i * q.1 i ≤
      ∑ i, (p ⊔ q).2 i * (p ⊔ q).1 i + ∑ i, (p ⊓ q).2 i * (p ⊓ q).1 i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => complementary_mul_supermodular _ _ _ _
  have h3 : f (p.1 ⊔ q.1) = f (p ⊔ q).1 := rfl
  have h4 : f (p.1 ⊓ q.1) = f (p ⊓ q).1 := rfl
  simp only
  linarith

/-- **Example 2.7.2**, second step (Topkis, p. 72): if `f x + t · x` is bounded above on `X` for
each `t`, then its supremum over `X` is supermodular in `t`. -/
theorem example_2_7_2_supermodular {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) (hne : X.Nonempty) (hf : SupermodularOn f X)
    (hb : ∀ t : ι → ℝ, BddAbove ((fun x => f x + ∑ i, t i * x i) '' X)) :
    SupermodularOn (fun t : ι → ℝ => sSup ((fun x => f x + ∑ i, t i * x i) '' X)) Set.univ :=
  theorem_2_7_6_prod (f := fun q : (ι → ℝ) × (ι → ℝ) => f q.1 + ∑ i, q.2 i * q.1 i) hX
    ⟨fun _ _ _ _ => Set.mem_univ _, fun _ _ _ _ => Set.mem_univ _⟩ hne (example_2_7_2_joint hf)
    fun t _ => hb t

/-- The net value at prices `p` is the value of the problem of Example 2.7.2 at `t = -p`. -/
theorem complementary_netValue_eq {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) (X : Set (ι → ℝ))
    (p : ι → ℝ) :
    netValue f X p = sSup ((fun x => f x + ∑ i, (-p) i * x i) '' X) := by
  simp only [netValue, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- **Corollary 2.7.3** (Topkis, p. 72): if `f` is supermodular on a sublattice `X` of `ℝⁿ` and the
supremum `h p` of `f x - p · x` over `X` is finite for each `p`, then `h` is supermodular. Finite
means that `X` is nonempty and `f x - p · x` is bounded above. -/
theorem corollary_2_7_3 {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) (hne : X.Nonempty) (hf : SupermodularOn f X)
    (hb : ∀ p : ι → ℝ, BddAbove ((fun x => f x - ∑ i, p i * x i) '' X)) :
    SupermodularOn (netValue f X) Set.univ := by
  have h := example_2_7_2_supermodular hX hne hf fun t => by
    have h1 := hb (-t)
    simpa only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add] using h1
  intro p _ q _
  have h1 := h (Set.mem_univ (-p)) (Set.mem_univ (-q))
  rw [← neg_inf, ← neg_sup] at h1
  simp only [complementary_netValue_eq]
  linarith

/-- **Example 2.7.2**, convexity (Topkis, p. 72): the optimal net value is convex in prices. -/
theorem example_2_7_2_convex {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hne : X.Nonempty) (hb : ∀ p : ι → ℝ, BddAbove ((fun x => f x - ∑ i, p i * x i) '' X)) :
    ConvexOn ℝ Set.univ (netValue f X) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb' hab => ?_⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have h1 := mul_le_mul_of_nonneg_left (le_csSup (hb p) ⟨x, hx, rfl⟩) ha
  have h2 := mul_le_mul_of_nonneg_left (le_csSup (hb q) ⟨x, hx, rfl⟩) hb'
  have h3 : ∑ i, (a • p + b • q) i * x i = a * ∑ i, p i * x i + b * ∑ i, q i * x i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h4 : f x = a * f x + b * f x := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul, netValue] at h1 h2 ⊢
  rw [h3]
  linarith

/-- **Example 2.7.2**, conclusion (Topkis, p. 72): the increase `h (p - ε uⁱ) - h p` in the optimal
net value from lowering the price of product `i` by `ε > 0` is a decreasing function of the initial
price vector `p`, its component `i` included. The book also takes `ε ≤ pᵢ`; this is not needed. -/
theorem example_2_7_2 {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    {X : Set (ι → ℝ)} (hX : IsSublattice X) (hne : X.Nonempty) (hf : SupermodularOn f X)
    (hb : ∀ p : ι → ℝ, BddAbove ((fun x => f x - ∑ i, p i * x i) '' X)) (i : ι) {ε : ℝ}
    (hε : 0 < ε) :
    Antitone fun p : ι → ℝ => netValue f X (p - Pi.single i ε) - netValue f X p := by
  have hsm := corollary_2_7_3 hX hne hf hb
  have hcv := example_2_7_2_convex hne hb
  set h := netValue f X with hh
  intro p q hpq
  -- raise the other prices first, then the price of product `i`
  have step1 : h (Function.update q i (p i) - Pi.single i ε) - h (Function.update q i (p i)) ≤
      h (p - Pi.single i ε) - h p := by
    have h1 := hsm (Set.mem_univ p) (Set.mem_univ (Function.update q i (p i) - Pi.single i ε))
    have h2 : p ⊔ (Function.update q i (p i) - Pi.single i ε) = Function.update q i (p i) := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp [hε.le]
      · simp [hk, hpq k]
    have h3 : p ⊓ (Function.update q i (p i) - Pi.single i ε) = p - Pi.single i ε := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp [hε.le]
      · simp [hk, hpq k]
    rw [h2, h3] at h1
    linarith
  have step2 : h (q - Pi.single i ε) - h q ≤
      h (Function.update q i (p i) - Pi.single i ε) - h (Function.update q i (p i)) := by
    have hδ : 0 ≤ q i - p i := sub_nonneg.2 (hpq i)
    have hs : 0 < q i - p i + ε := by linarith
    have hab : ε / (q i - p i + ε) + (q i - p i) / (q i - p i + ε) = 1 := by
      rw [← add_div, add_comm ε, div_self hs.ne']
    have ha : 0 ≤ ε / (q i - p i + ε) := div_nonneg hε.le hs.le
    have hb' : 0 ≤ (q i - p i) / (q i - p i + ε) := div_nonneg hδ hs.le
    have h1 := hcv.2 (Set.mem_univ (Function.update q i (p i) - Pi.single i ε)) (Set.mem_univ q)
      ha hb' hab
    have h2 := hcv.2 (Set.mem_univ q) (Set.mem_univ (Function.update q i (p i) - Pi.single i ε))
      ha hb' hab
    have e1 : (ε / (q i - p i + ε)) • (Function.update q i (p i) - Pi.single i ε) +
        ((q i - p i) / (q i - p i + ε)) • q = q - Pi.single i ε := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Function.update_self,
          Pi.single_eq_same, smul_eq_mul]
        field_simp
        ring
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Function.update_of_ne hk,
          Pi.single_eq_of_ne hk, smul_eq_mul, sub_zero]
        rw [← add_mul, hab, one_mul]
    have e2 : (ε / (q i - p i + ε)) • q + ((q i - p i) / (q i - p i + ε)) •
        (Function.update q i (p i) - Pi.single i ε) = Function.update q i (p i) := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Function.update_self,
          Pi.single_eq_same, smul_eq_mul]
        field_simp
        ring
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Function.update_of_ne hk,
          Pi.single_eq_of_ne hk, smul_eq_mul, sub_zero]
        rw [← add_mul, hab, one_mul]
    rw [e1] at h1
    rw [e2] at h2
    simp only [smul_eq_mul] at h1 h2
    have h3 : ∀ A B : ℝ, (ε / (q i - p i + ε) * A + (q i - p i) / (q i - p i + ε) * B) +
        (ε / (q i - p i + ε) * B + (q i - p i) / (q i - p i + ε) * A) = A + B := fun A B => by
      linear_combination (A + B) * hab
    linarith [h3 (h (Function.update q i (p i) - Pi.single i ε)) (h q)]
  exact step2.trans step1

/-! ### Available products: Example 2.7.3 and Corollary 2.7.4 -/

/-- The optimal utility when only the products in `I` are available (Topkis, p. 72): the supremum of
`f x` over the vectors `x` in `X` whose coordinates outside `I` are zero. -/
noncomputable def availableUtility {ι : Type*} (f : (ι → ℝ) → ℝ) (X : Set (ι → ℝ))
    (I : Set ι) : ℝ :=
  sSup (f '' {x | x ∈ X ∧ ∀ i ∉ I, x i = 0})

/-- **Example 2.7.3**, feasible pairs (Topkis, p. 72): for a sublattice `X` of nonnegative vectors,
the pairs `(x, I)` with `x` in `X` and `x i = 0` for each `i` outside `I` form a sublattice of
`ℝⁿ × 𝒫(N)`. -/
theorem example_2_7_3_sublattice {ι : Type*} {X : Set (ι → ℝ)} (hX : IsSublattice X)
    (hnn : ∀ x ∈ X, 0 ≤ x) :
    IsSublattice {q : (ι → ℝ) × Set ι | q.1 ∈ X ∧ ∀ i ∉ q.2, q.1 i = 0} := by
  constructor
  · rintro ⟨x, I⟩ ⟨hx, hxI⟩ ⟨y, J⟩ ⟨hy, hyJ⟩
    refine ⟨hX.supClosed hx hy, fun i hi => ?_⟩
    have h1 : x i = 0 := hxI i fun h => hi (Or.inl h)
    have h2 : y i = 0 := hyJ i fun h => hi (Or.inr h)
    exact (congrArg₂ max h1 h2).trans (max_self 0)
  · rintro ⟨x, I⟩ ⟨hx, hxI⟩ ⟨y, J⟩ ⟨hy, hyJ⟩
    refine ⟨hX.infClosed hx hy, fun i hi => ?_⟩
    by_cases h : i ∈ I
    · have h2 : y i = 0 := hyJ i fun h' => hi ⟨h, h'⟩
      exact (congrArg (min (x i)) h2).trans (min_eq_right (hnn x hx i))
    · exact (congrArg (min · (y i)) (hxI i h)).trans (min_eq_left (hnn y hy i))

/-- **Corollary 2.7.4** (Topkis, p. 73): let `X` be a sublattice of `ℝⁿ` that contains `0` and
consists of nonnegative vectors, and let `f` be supermodular and bounded above on `X`. Then the
optimal utility is supermodular in the set `I` of available products, on the power set. -/
theorem corollary_2_7_4 {ι : Type*} {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)} (hX : IsSublattice X)
    (h0 : 0 ∈ X) (hnn : ∀ x ∈ X, 0 ≤ x) (hf : SupermodularOn f X) (hb : BddAbove (f '' X)) :
    SupermodularOn (availableUtility f X) (Set.univ : Set (Set ι)) := by
  have h := theorem_2_7_6_isLUB (f := fun q : (ι → ℝ) × Set ι => f q.1)
    (g := availableUtility f X) (example_2_7_3_sublattice hX hnn)
    (fun p hp q hq => hf hp.1 hq.1) fun I _ =>
      isLUB_csSup ⟨f 0, 0, ⟨h0, fun _ _ => rfl⟩, rfl⟩ (hb.mono (Set.image_mono fun _ h => h.1))
  exact fun I _ J _ => h ⟨(0, I), ⟨h0, fun _ _ => rfl⟩, rfl⟩ ⟨(0, J), ⟨h0, fun _ _ => rfl⟩, rfl⟩

/-- **Corollary 2.7.4** (Topkis, p. 73) with the available products given as a `Finset`. -/
theorem corollary_2_7_4_finset {ι : Type*} [DecidableEq ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) (h0 : 0 ∈ X) (hnn : ∀ x ∈ X, 0 ≤ x) (hf : SupermodularOn f X)
    (hb : BddAbove (f '' X)) :
    SupermodularOn (fun I : Finset ι => availableUtility f X I) Set.univ := by
  intro I _ J _
  have h := corollary_2_7_4 hX h0 hnn hf hb (Set.mem_univ (I : Set ι)) (Set.mem_univ (J : Set ι))
  simp only [Finset.sup_eq_union, Finset.inf_eq_inter, Finset.coe_union, Finset.coe_inter]
  exact h

/-- **Example 2.7.3** (Topkis, p. 72): under the hypotheses of Corollary 2.7.4 the products are
complements, and the additional utility from having one more product `i` available is an increasing
function of the set of products already available. -/
theorem example_2_7_3 {ι : Type*} [DecidableEq ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) (h0 : 0 ∈ X) (hnn : ∀ x ∈ X, 0 ≤ x) (hf : SupermodularOn f X)
    (hb : BddAbove (f '' X)) :
    IncreasingDiffPiOn f X ∧ ∀ (i : ι) (I J : Set ι), I ⊆ J → i ∉ J →
      availableUtility f X (insert i I) - availableUtility f X I ≤
        availableUtility f X (insert i J) - availableUtility f X J := by
  refine ⟨complementary_increasingDiff hf, fun i I J hIJ hi => ?_⟩
  have h := corollary_2_7_4 hX h0 hnn hf hb (Set.mem_univ (insert i I)) (Set.mem_univ J)
  have h1 : insert i I ⊔ J = insert i J := by
    exact Set.insert_union.trans (by rw [Set.union_eq_self_of_subset_left hIJ])
  have h2 : insert i I ⊓ J = I := by
    exact (Set.insert_inter_of_notMem hi).trans (Set.inter_eq_left.2 hIJ)
  rw [h1, h2] at h
  linarith

end Topkis.SupermodularFunctions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Supermodular extensions and sets of maximizers

Topkis, *Supermodularity and Complementarity*, Section 2.7.2, pp. 73-74: a supermodular function on
a finite sublattice of `ℝⁿ`, or a continuously differentiable one on a compact sublattice, has a
supermodular extension to `ℝⁿ` (Theorem 2.7.8); its application to the edges of an acyclic network
(Example 2.7.4); and each nonempty compact sublattice of `ℝⁿ` is the set of unconstrained maximizers
of a supermodular function on `ℝⁿ` (Theorem 2.7.9).

Both constructions maximize a penalized function `f x - γ ∑ |xᵢ - zᵢ|` over `x` and use Theorem
2.7.6. `extension_of_penalty` does this on any lattice, for any distance whose negative is
supermodular. The extension theorem then needs only the inequality (2.7.5), and Theorem 2.7.9 only
that the sublattice is closed. "`h` is an extension of `f` from `X`" (p. 73) is
`Set.EqOn h f X`.
-/

namespace Topkis.SupermodularFunctions

open Topkis.Lattices

/-- The distance `∑ i, |x i - z i|` on `ℝⁿ` that the penalties use (Topkis, p. 73). -/
def l1Dist {ι : Type*} [Fintype ι] (x z : ι → ℝ) : ℝ := ∑ i, |x i - z i|

/-- The scalar inequality behind the supermodularity of `-|a - b|`. -/
theorem extension_abs_max_min (a b c d : ℝ) :
    |max a c - max b d| + |min a c - min b d| ≤ |a - b| + |c - d| := by
  rcases le_total a c with h1 | h1 <;> rcases le_total b d with h2 | h2 <;>
    simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, h1, h2] <;>
    rcases abs_cases (a - b) with h3 | h3 <;> rcases abs_cases (c - d) with h4 | h4 <;>
    rcases abs_cases (c - b) with h5 | h5 <;> rcases abs_cases (a - d) with h6 | h6 <;>
    linarith

/-- For an increasing function `u` on a chain, `-|u a - u b|` satisfies the supermodular inequality
in `(a, b)`. -/
theorem extension_abs_chain {α : Type*} [LinearOrder α] {u : α → ℝ} (hu : Monotone u)
    (a b c d : α) :
    |u (a ⊔ c) - u (b ⊔ d)| + |u (a ⊓ c) - u (b ⊓ d)| ≤ |u a - u b| + |u c - u d| := by
  rw [hu.map_sup, hu.map_sup, hu.map_inf, hu.map_inf]
  exact extension_abs_max_min _ _ _ _

/-- The function `-∑ i, |x i - z i|` is supermodular in `(x, z)` on `ℝⁿ × ℝⁿ`, as used in the
proofs of Theorems 2.7.8 and 2.7.9 (Topkis, pp. 73-74). -/
theorem extension_l1_supermodular {ι : Type*} [Fintype ι] :
    SupermodularOn (fun q : (ι → ℝ) × (ι → ℝ) => -l1Dist q.1 q.2) Set.univ := by
  intro p _ q _
  have h : l1Dist (p ⊔ q).1 (p ⊔ q).2 + l1Dist (p ⊓ q).1 (p ⊓ q).2 ≤
      l1Dist p.1 p.2 + l1Dist q.1 q.2 := by
    simp only [l1Dist, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => extension_abs_max_min _ _ _ _
  linarith

/-- The distance of a point from itself is zero. -/
theorem l1Dist_self {ι : Type*} [Fintype ι] (x : ι → ℝ) : l1Dist x x = 0 := by
  simp [l1Dist]

/-- The distance is symmetric. -/
theorem l1Dist_comm {ι : Type*} [Fintype ι] (x z : ι → ℝ) : l1Dist x z = l1Dist z x :=
  Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _

/-- The triangle inequality. -/
theorem l1Dist_triangle {ι : Type*} [Fintype ι] (x y z : ι → ℝ) :
    l1Dist x z ≤ l1Dist x y + l1Dist y z := by
  rw [l1Dist, l1Dist, l1Dist, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_sub_le _ _ _

/-- The distance is at least the distance in the maximum norm. -/
theorem dist_le_l1Dist {ι : Type*} [Fintype ι] (x z : ι → ℝ) : dist x z ≤ l1Dist x z := by
  refine (dist_pi_le_iff (Finset.sum_nonneg fun i _ => abs_nonneg _)).2 fun i => ?_
  rw [Real.dist_eq]
  exact Finset.single_le_sum (f := fun i => |x i - z i|) (fun i _ => abs_nonneg _)
    (Finset.mem_univ i)

/-- Distinct points have positive distance. -/
theorem l1Dist_pos {ι : Type*} [Fintype ι] {x z : ι → ℝ} (h : x ≠ z) : 0 < l1Dist x z :=
  (dist_pos.2 h).trans_le (dist_le_l1Dist x z)

/-! ### Theorem 2.7.8 -/

/-- **The construction in Theorem 2.7.8** (Topkis, p. 73) on any lattice. Let `d` be a distance with
`-d` supermodular in the pair of points, let `f` be supermodular on a nonempty sublattice `X`, and
suppose that `f x - γ d(x, z) ≤ f z` on `X`, which is inequality (2.7.5). Then
`h z = sup {f x - γ d(x, z) | x ∈ X}` is a supermodular extension of `f`. -/
theorem extension_of_penalty {α : Type*} [Lattice α] {f : α → ℝ} {X : Set α}
    (hX : IsSublattice X) (hne : X.Nonempty) (hf : SupermodularOn f X) {d : α → α → ℝ}
    (hd0 : ∀ x, d x x = 0) (hcomm : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hsm : SupermodularOn (fun q : α × α => -d q.1 q.2) Set.univ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hpen : ∀ x ∈ X, ∀ z ∈ X, f x - γ * d x z ≤ f z) :
    SupermodularOn (fun z => sSup ((fun x => f x - γ * d x z) '' X)) Set.univ ∧
      Set.EqOn (fun z => sSup ((fun x => f x - γ * d x z) '' X)) f X := by
  obtain ⟨x₀, hx₀⟩ := hne
  constructor
  · refine theorem_2_7_6_prod (f := fun q : α × α => f q.1 - γ * d q.1 q.2) hX
      ⟨fun _ _ _ _ => Set.mem_univ _, fun _ _ _ _ => Set.mem_univ _⟩ ⟨x₀, hx₀⟩ ?_ ?_
    · intro p hp q hq
      have h1 := hf hp.1 hq.1
      have h2 := mul_le_mul_of_nonneg_left (hsm (Set.mem_univ p) (Set.mem_univ q)) hγ
      simp only [mul_add, mul_neg] at h2
      have h3 : f (p.1 ⊔ q.1) = f (p ⊔ q).1 := rfl
      have h4 : f (p.1 ⊓ q.1) = f (p ⊓ q).1 := rfl
      simp only
      linarith
    · intro z _
      refine ⟨f x₀ + γ * d x₀ z, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have h1 := hpen x hx x₀ hx₀
      have h2 := mul_le_mul_of_nonneg_left (htri x z x₀) hγ
      rw [hcomm z x₀, mul_add] at h2
      simp only
      linarith
  · intro z hz
    have h : IsGreatest ((fun x => f x - γ * d x z) '' X) (f z) :=
      ⟨⟨z, hz, by simp [hd0]⟩, by rintro _ ⟨x, hx, rfl⟩; exact hpen x hx z hz⟩
    exact h.csSup_eq

/-- Inequality (2.7.5) holds for some `γ` on each finite set (Topkis, p. 73). -/
theorem extension_exists_penalty_finite {α : Type*} (f : α → ℝ) {X : Set α} (hX : X.Finite)
    {d : α → α → ℝ} (hd0 : ∀ x, d x x = 0) (hpos : ∀ x y, x ≠ y → 0 < d x y) :
    ∃ γ, 0 ≤ γ ∧ ∀ x ∈ X, ∀ z ∈ X, f x - γ * d x z ≤ f z := by
  obtain ⟨M, hM⟩ := ((hX.prod hX).image fun q : α × α => (f q.1 - f q.2) / d q.1 q.2).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun x hx z hz => ?_⟩
  by_cases h : x = z
  · subst h
    simp [hd0]
  · have h1 : (f x - f z) / d x z ≤ max M 0 :=
      (hM ⟨(x, z), ⟨hx, hz⟩, rfl⟩).trans (le_max_left _ _)
    rw [div_le_iff₀ (hpos x z h)] at h1
    linarith

/-- **Theorem 2.7.8** (Topkis, p. 73) under inequality (2.7.5) alone: a supermodular function on a
nonempty sublattice `X` of `ℝⁿ` with `f x - γ ∑ |xᵢ - zᵢ| ≤ f z` on `X` has a supermodular
extension to `ℝⁿ`. -/
theorem theorem_2_7_8_of_penalty {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) (hne : X.Nonempty) (hf : SupermodularOn f X) {γ : ℝ} (hγ : 0 ≤ γ)
    (hpen : ∀ x ∈ X, ∀ z ∈ X, f x - γ * ∑ i, |x i - z i| ≤ f z) :
    ∃ h : (ι → ℝ) → ℝ, SupermodularOn h Set.univ ∧ Set.EqOn h f X :=
  ⟨_, extension_of_penalty hX hne hf l1Dist_self l1Dist_comm l1Dist_triangle
    extension_l1_supermodular hγ hpen⟩

/-- **Theorem 2.7.8** (Topkis, p. 73) for a function that is Lipschitz on the sublattice, which need
be neither finite nor compact. -/
theorem theorem_2_7_8_lipschitz {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) (hne : X.Nonempty) (hf : SupermodularOn f X) {K : NNReal}
    (hK : LipschitzOnWith K f X) :
    ∃ h : (ι → ℝ) → ℝ, SupermodularOn h Set.univ ∧ Set.EqOn h f X := by
  refine theorem_2_7_8_of_penalty hX hne hf K.2 fun x hx z hz => ?_
  have h1 := hK.dist_le_mul x hx z hz
  have h2 := mul_le_mul_of_nonneg_left (dist_le_l1Dist x z) K.2
  rw [Real.dist_eq] at h1
  have h3 := (le_abs_self _).trans (h1.trans h2)
  rw [l1Dist] at h3
  linarith

/-- **Theorem 2.7.8** (Topkis, p. 73): let `f` be supermodular on a nonempty sublattice `X` of `ℝⁿ`,
and suppose either that `X` is finite, or that `X` is compact and `f` is continuously
differentiable on a compact convex set that contains `X`. Then `f` has a supermodular extension
from `X` to `ℝⁿ`. -/
theorem theorem_2_7_8 {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) (hne : X.Nonempty) (hf : SupermodularOn f X)
    (h : X.Finite ∨ (IsCompact X ∧ ∃ C, IsCompact C ∧ Convex ℝ C ∧ X ⊆ C ∧ ContDiffOn ℝ 1 f C)) :
    ∃ h : (ι → ℝ) → ℝ, SupermodularOn h Set.univ ∧ Set.EqOn h f X := by
  rcases h with hfin | ⟨-, C, hC, hconv, hXC, hdiff⟩
  · obtain ⟨γ, hγ, hpen⟩ := extension_exists_penalty_finite f hfin (d := l1Dist) l1Dist_self
      fun _ _ => l1Dist_pos
    exact theorem_2_7_8_of_penalty hX hne hf hγ hpen
  · obtain ⟨K, hK⟩ := hdiff.exists_lipschitzOnWith one_ne_zero hconv hC
    exact theorem_2_7_8_lipschitz hX hne hf (hK.mono hXC)

/-- **The analogue of Theorem 2.7.8 for concave functions** (Topkis, p. 73): a concave function that
is continuously differentiable on a nonempty compact convex set has a concave extension to the
whole space. -/
theorem claim_2_7_concave_extension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {X : Set E} (hne : X.Nonempty) (hc : IsCompact X) (hf : ConcaveOn ℝ X f)
    (hdiff : ContDiffOn ℝ 1 f X) :
    ∃ h : E → ℝ, ConcaveOn ℝ Set.univ h ∧ Set.EqOn h f X := by
  obtain ⟨K, hK⟩ := hdiff.exists_lipschitzOnWith one_ne_zero hf.1 hc
  have hK0 : (0 : ℝ) ≤ K := K.2
  have hpen : ∀ x ∈ X, ∀ z ∈ X, f x - K * ‖x - z‖ ≤ f z := fun x hx z hz => by
    have h1 := hK.dist_le_mul x hx z hz
    rw [Real.dist_eq, dist_eq_norm] at h1
    linarith [le_abs_self (f x - f z)]
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨fun z => sSup ((fun x => f x - K * ‖x - z‖) '' X), ?_, fun z hz => ?_⟩
  · have hconc : ConcaveOn ℝ (X ×ˢ (Set.univ : Set E)) fun q => f q.1 - K * ‖q.1 - q.2‖ := by
      refine ⟨hf.1.prod convex_univ, fun p hp q hq a b ha hb hab => ?_⟩
      have h1 := hf.2 hp.1 hq.1 ha hb hab
      have h2 : ‖(a • p + b • q).1 - (a • p + b • q).2‖ ≤
          a * ‖p.1 - p.2‖ + b * ‖q.1 - q.2‖ := by
        have h3 : (a • p + b • q).1 - (a • p + b • q).2 =
            a • (p.1 - p.2) + b • (q.1 - q.2) := by
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_sub]
          abel
        rw [h3]
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      have h4 := mul_le_mul_of_nonneg_left h2 hK0
      simp only [smul_eq_mul] at h1 ⊢
      have h5 : f (a • p + b • q).1 = f (a • p.1 + b • q.1) := rfl
      rw [h5]
      linarith
    have h := claim_2_7_concave_partialSup hconc
      (g := fun z => sSup ((fun x => f x - K * ‖x - z‖) '' X)) (by
        intro z _
        have hsec : sectionAt (X ×ˢ (Set.univ : Set E)) z = X :=
          Set.ext fun y => ⟨fun h => h.1, fun h => ⟨h, Set.mem_univ _⟩⟩
        rw [hsec]
        refine isLUB_csSup (Set.Nonempty.image _ ⟨x₀, hx₀⟩) ⟨f x₀ + K * ‖z - x₀‖, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        have h1 := hpen x hx x₀ hx₀
        have h2 := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub x z x₀) hK0
        simp only
        linarith)
    rwa [Set.snd_image_prod ⟨x₀, hx₀⟩] at h
  · have h : IsGreatest ((fun x => f x - K * ‖x - z‖) '' X) (f z) :=
      ⟨⟨z, hz, by simp⟩, by rintro _ ⟨x, hx, rfl⟩; exact hpen x hx z hz⟩
    exact h.csSup_eq

/-! ### Example 2.7.4 -/

/-- **Finite sublattices of a product of two chains** (the form of Theorem 2.7.8, Topkis, p. 73,
behind Example 2.7.4): if each chain has a strictly increasing real-valued function, then each
supermodular function on a finite sublattice of the product has a supermodular extension to the
product. -/
theorem extension_two_chains {α β : Type*} [LinearOrder α] [LinearOrder β] {u : α → ℝ}
    {v : β → ℝ} (hu : StrictMono u) (hv : StrictMono v) {f : α × β → ℝ} {X : Set (α × β)}
    (hX : IsSublattice X) (hfin : X.Finite) (hf : SupermodularOn f X) :
    ∃ h : α × β → ℝ, SupermodularOn h Set.univ ∧ Set.EqOn h f X := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, fun _ _ _ _ => le_rfl, Set.eqOn_empty _ _⟩
  let d : α × β → α × β → ℝ := fun p q => |u p.1 - u q.1| + |v p.2 - v q.2|
  have hd0 : ∀ p, d p p = 0 := fun p => by simp [d]
  have hpos : ∀ p q, p ≠ q → 0 < d p q := fun p q hpq => by
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
      exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.2 (sub_ne_zero.2 (hv.injective.ne h2)))
    · exact add_pos_of_pos_of_nonneg (abs_pos.2 (sub_ne_zero.2 (hu.injective.ne h1))) (abs_nonneg _)
  obtain ⟨γ, hγ, hpen⟩ := extension_exists_penalty_finite f hfin hd0 hpos
  refine ⟨_, extension_of_penalty hX hne hf hd0
    (fun p q => congrArg₂ (· + ·) (abs_sub_comm _ _) (abs_sub_comm _ _)) (fun p q r => ?_)
    (fun p _ q _ => ?_) hγ hpen⟩
  · have h1 := abs_sub_le (u p.1) (u q.1) (u r.1)
    have h2 := abs_sub_le (v p.2) (v q.2) (v r.2)
    simp only [d]
    linarith
  · have h1 := extension_abs_chain hu.monotone p.1.1 p.2.1 q.1.1 q.2.1
    have h2 := extension_abs_chain hv.monotone p.1.2 p.2.2 q.1.2 q.2.2
    simp only [d, Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf]
    linarith

/-- The directed edges `(i, j)`, `1 ≤ i < j ≤ n`, of an acyclic network with `n` nodes, as points of
the plane (Topkis, p. 73). -/
def acyclicEdges (n : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ i j : ℤ, 1 ≤ i ∧ i < j ∧ j ≤ n ∧ p = ((i : ℝ), (j : ℝ))}

/-- The directed edges `(i, j)`, `1 ≤ i ≤ n` and `1 ≤ j ≤ n`, of the full network with `n` nodes, as
points of the plane (Topkis, p. 73). -/
def fullEdges (n : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ i j : ℤ, 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n ∧ p = ((i : ℝ), (j : ℝ))}

/-- **Example 2.7.4** (Topkis, p. 73): the edges of the acyclic network with `n` nodes form a
sublattice of the plane contained in the edges of the full network, and each supermodular function
on them has an extension to a supermodular function on the edges of the full network. -/
theorem example_2_7_4 (n : ℕ) : IsSublattice (acyclicEdges n) ∧ acyclicEdges n ⊆ fullEdges n ∧
    ∀ f : ℝ × ℝ → ℝ, SupermodularOn f (acyclicEdges n) →
      ∃ h : ℝ × ℝ → ℝ, SupermodularOn h (fullEdges n) ∧ Set.EqOn h f (acyclicEdges n) := by
  have hT : IsSublattice (acyclicEdges n) := example_2_2_7_d n
  refine ⟨hT, ?_, fun f hf => ?_⟩
  · rintro _ ⟨i, j, h1, h2, h3, rfl⟩
    exact ⟨i, j, h1, by omega, by omega, h3, rfl⟩
  · have hfin : (acyclicEdges n).Finite := by
      refine (((Set.finite_Icc (1 : ℤ) n).prod (Set.finite_Icc (1 : ℤ) n)).image
        fun q : ℤ × ℤ => ((q.1 : ℝ), (q.2 : ℝ))).subset ?_
      rintro _ ⟨i, j, h1, h2, h3, rfl⟩
      exact ⟨(i, j), ⟨⟨h1, by omega⟩, ⟨by omega, h3⟩⟩, rfl⟩
    obtain ⟨h, h1, h2⟩ := extension_two_chains strictMono_id strictMono_id hT hfin hf
    exact ⟨h, fun x _ y _ => h1 (Set.mem_univ x) (Set.mem_univ y), h2⟩

/-- **Example 2.7.4** (Topkis, p. 73) with the nodes indexed by `Fin n`: each supermodular function
on the pairs `(i, j)` with `i < j` has a supermodular extension to all pairs. -/
theorem example_2_7_4_fin (n : ℕ) (f : Fin n × Fin n → ℝ)
    (hf : SupermodularOn f {q | q.1 < q.2}) :
    ∃ h : Fin n × Fin n → ℝ, SupermodularOn h Set.univ ∧ ∀ i j, i < j → h (i, j) = f (i, j) := by
  have hu : StrictMono fun i : Fin n => ((i : ℕ) : ℝ) := fun i j hij => Nat.cast_lt.2 hij
  have hT : IsSublattice {q : Fin n × Fin n | q.1 < q.2} :=
    ⟨fun p (hp : p.1 < p.2) q (hq : q.1 < q.2) => sup_lt_iff.2
        ⟨hp.trans_le le_sup_left, hq.trans_le le_sup_right⟩,
      fun p (hp : p.1 < p.2) q (hq : q.1 < q.2) => lt_inf_iff.2
        ⟨inf_le_left.trans_lt hp, inf_le_right.trans_lt hq⟩⟩
  obtain ⟨h, h1, h2⟩ := extension_two_chains hu hu hT (Set.toFinite _) hf
  exact ⟨h, h1, fun i j hij => h2 (show (i, j) ∈ {q : Fin n × Fin n | q.1 < q.2} from hij)⟩

/-! ### Theorem 2.7.9 -/

/-- **Theorem 2.7.9** (Topkis, p. 74) for closed sublattices: each nonempty closed sublattice `X` of
`ℝⁿ` is the set of maximizers over `ℝⁿ` of a supermodular function, for example of
`x ↦ sup {-∑ |xᵢ - zᵢ| | z ∈ X}`. -/
theorem theorem_2_7_9_closed {ι : Type*} [Finite ι] {X : Set (ι → ℝ)} (hX : IsSublattice X)
    (hne : X.Nonempty) (hcl : IsClosed X) :
    ∃ f : (ι → ℝ) → ℝ, SupermodularOn f Set.univ ∧ argmaxOn f Set.univ = X := by
  have := Fintype.ofFinite ι
  have h := extension_of_penalty (f := fun _ => 0) hX hne (fun _ _ _ _ => le_rfl) l1Dist_self
    l1Dist_comm l1Dist_triangle extension_l1_supermodular zero_le_one fun x _ z _ => by
      have := (dist_nonneg (x := x) (y := z)).trans (dist_le_l1Dist x z)
      simpa using this
  set f : (ι → ℝ) → ℝ := fun z => sSup ((fun x => 0 - 1 * l1Dist x z) '' X) with hfdef
  have hlt : ∀ z, z ∉ X → f z < 0 := by
    intro z hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl z hz
    have h1 : f z ≤ -ε := csSup_le (hne.image _) (by
      rintro _ ⟨x, hx, rfl⟩
      have h2 : ε ≤ dist x z := not_lt.1 fun h2 => hball h2 hx
      linarith [dist_le_l1Dist x z])
    linarith
  have hle : ∀ z, f z ≤ 0 := fun z => by
    by_cases hz : z ∈ X
    · exact (h.2 hz).le
    · exact (hlt z hz).le
  refine ⟨f, h.1, Set.ext fun z => ⟨fun hz => ?_, fun hz => ⟨Set.mem_univ _, fun y _ => ?_⟩⟩⟩
  · by_contra hzX
    obtain ⟨x, hx⟩ := hne
    have h1 := hz.2 x (Set.mem_univ x)
    have h2 : f x = 0 := h.2 hx
    linarith [hlt z hzX]
  · have h2 : f z = 0 := h.2 hz
    rw [h2]
    exact hle y

/-- **Theorem 2.7.9** (Topkis, p. 74): each nonempty compact sublattice `X` of `ℝⁿ` is the set of
maximizers over `ℝⁿ` of some supermodular function. -/
theorem theorem_2_7_9 {ι : Type*} [Finite ι] {X : Set (ι → ℝ)} (hX : IsSublattice X)
    (hne : X.Nonempty) (hc : IsCompact X) :
    ∃ f : (ι → ℝ) → ℝ, SupermodularOn f Set.univ ∧ X = argmaxOn f Set.univ :=
  have ⟨f, h1, h2⟩ := theorem_2_7_9_closed hX hne hc.isClosed
  ⟨f, h1, h2.symm⟩

end Topkis.SupermodularFunctions

set_option linter.style.longLine false
#print axioms Topkis.SupermodularFunctions.SupermodularOn
#print axioms Topkis.SupermodularFunctions.StrictSupermodularOn
#print axioms Topkis.SupermodularFunctions.SubmodularOn
#print axioms Topkis.SupermodularFunctions.StrictSubmodularOn
#print axioms Topkis.SupermodularFunctions.ValuationOn
#print axioms Topkis.SupermodularFunctions.IncreasingDiffOn
#print axioms Topkis.SupermodularFunctions.StrictIncreasingDiffOn
#print axioms Topkis.SupermodularFunctions.DecreasingDiffOn
#print axioms Topkis.SupermodularFunctions.StrictDecreasingDiffOn
#print axioms Topkis.SupermodularFunctions.IncreasingDiffPiOn
#print axioms Topkis.SupermodularFunctions.StrictIncreasingDiffPiOn
#print axioms Topkis.SupermodularFunctions.QuasisupermodularOn
#print axioms Topkis.SupermodularFunctions.SingleCrossingOn
#print axioms Topkis.SupermodularFunctions.StrictSingleCrossingOn
#print axioms Topkis.SupermodularFunctions.argmaxOn
#print axioms Topkis.SupermodularFunctions.mem_argmaxOn
#print axioms Topkis.SupermodularFunctions.submodularOn_iff
#print axioms Topkis.SupermodularFunctions.strictSubmodularOn_iff
#print axioms Topkis.SupermodularFunctions.supermodularOn_neg_iff
#print axioms Topkis.SupermodularFunctions.submodularOn_neg_iff
#print axioms Topkis.SupermodularFunctions.strictSubmodularOn_neg_iff
#print axioms Topkis.SupermodularFunctions.valuationOn_iff
#print axioms Topkis.SupermodularFunctions.decreasingDiffOn_iff
#print axioms Topkis.SupermodularFunctions.strictDecreasingDiffOn_iff
#print axioms Topkis.SupermodularFunctions.decreasingDiffOn_neg_iff
#print axioms Topkis.SupermodularFunctions.DecreasingDiffPiOn
#print axioms Topkis.SupermodularFunctions.StrictDecreasingDiffPiOn
#print axioms Topkis.SupermodularFunctions.decreasingDiffPiOn_iff
#print axioms Topkis.SupermodularFunctions.decreasingDiffPiOn_neg_iff
#print axioms Topkis.SupermodularFunctions.claim_2_6_increasingDiff_symm
#print axioms Topkis.SupermodularFunctions.claim_2_6_strictIncreasingDiff_symm
#print axioms Topkis.SupermodularFunctions.claim_2_6_increasingDiff_sections
#print axioms Topkis.SupermodularFunctions.claim_2_6_strictIncreasingDiff_sections
#print axioms Topkis.SupermodularFunctions.SupermodularOn.mono
#print axioms Topkis.SupermodularFunctions.StrictSupermodularOn.mono
#print axioms Topkis.SupermodularFunctions.SubmodularOn.mono
#print axioms Topkis.SupermodularFunctions.IncreasingDiffOn.mono
#print axioms Topkis.SupermodularFunctions.StrictIncreasingDiffOn.mono
#print axioms Topkis.SupermodularFunctions.IncreasingDiffPiOn.mono
#print axioms Topkis.SupermodularFunctions.SupermodularOn.congr
#print axioms Topkis.SupermodularFunctions.StrictSupermodularOn.congr
#print axioms Topkis.SupermodularFunctions.add_eq_of_comparable
#print axioms Topkis.SupermodularFunctions.supermodularOn_of_unordered
#print axioms Topkis.SupermodularFunctions.StrictSupermodularOn.supermodularOn
#print axioms Topkis.SupermodularFunctions.StrictSubmodularOn.submodularOn
#print axioms Topkis.SupermodularFunctions.StrictIncreasingDiffOn.increasingDiffOn
#print axioms Topkis.SupermodularFunctions.StrictIncreasingDiffPiOn.increasingDiffPiOn
#print axioms Topkis.SupermodularFunctions.strictSupermodularOn_of_linearOrder
#print axioms Topkis.SupermodularFunctions.example_2_6_2_a
#print axioms Topkis.SupermodularFunctions.example_2_6_2_a_real
#print axioms Topkis.SupermodularFunctions.SupermodularOn.comp_latticeHom
#print axioms Topkis.SupermodularFunctions.SubmodularOn.comp_latticeHom
#print axioms Topkis.SupermodularFunctions.StrictSupermodularOn.comp_latticeHom
#print axioms Topkis.SupermodularFunctions.supermodularOn_image_iff
#print axioms Topkis.SupermodularFunctions.supermodularOn_comp_orderIso
#print axioms Topkis.SupermodularFunctions.strictSupermodularOn_comp_orderIso
#print axioms Topkis.SupermodularFunctions.supermodularOn_dual_iff
#print axioms Topkis.SupermodularFunctions.strictSupermodularOn_dual_iff
#print axioms Topkis.SupermodularFunctions.IncreasingDiffOn.comp_monotone
#print axioms Topkis.SupermodularFunctions.lemma_2_6_1_a
#print axioms Topkis.SupermodularFunctions.lemma_2_6_1_b
#print axioms Topkis.SupermodularFunctions.supermodularOn_of_tendsto
#print axioms Topkis.SupermodularFunctions.lemma_2_6_1_c
#print axioms Topkis.SupermodularFunctions.lemma_2_6_1_a_submodular
#print axioms Topkis.SupermodularFunctions.lemma_2_6_1_b_submodular
#print axioms Topkis.SupermodularFunctions.lemma_2_6_1_c_submodular
#print axioms Topkis.SupermodularFunctions.lemma_2_6_1_a_strict
#print axioms Topkis.SupermodularFunctions.lemma_2_6_1_b_strict
#print axioms Topkis.SupermodularFunctions.SupermodularOn.add_strict
#print axioms Topkis.SupermodularFunctions.claim_2_6_strict_limit_false
#print axioms Topkis.SupermodularFunctions.supermodularOn_const
#print axioms Topkis.SupermodularFunctions.SupermodularOn.const_mul
#print axioms Topkis.SupermodularFunctions.SubmodularOn.const_mul
#print axioms Topkis.SupermodularFunctions.supermodularOn_sum
#print axioms Topkis.SupermodularFunctions.submodularOn_sum
#print axioms Topkis.SupermodularFunctions.SupermodularOn.sub
#print axioms Topkis.SupermodularFunctions.SubmodularOn.sub
#print axioms Topkis.SupermodularFunctions.ValuationOn.add
#print axioms Topkis.SupermodularFunctions.ValuationOn.neg
#print axioms Topkis.SupermodularFunctions.ValuationOn.const_mul
#print axioms Topkis.SupermodularFunctions.claim_2_6_closed_convex_cone
#print axioms Topkis.SupermodularFunctions.lemma_2_6_1_a_increasingDiff
#print axioms Topkis.SupermodularFunctions.lemma_2_6_1_b_increasingDiff
#print axioms Topkis.SupermodularFunctions.lemma_2_6_1_c_increasingDiff
#print axioms Topkis.SupermodularFunctions.lemma_2_6_1_a_strictIncreasingDiff
#print axioms Topkis.SupermodularFunctions.lemma_2_6_1_b_strictIncreasingDiff
#print axioms Topkis.SupermodularFunctions.lemma_2_6_1_increasingDiffPi
#print axioms Topkis.SupermodularFunctions.supermodularOn_integral
#print axioms Topkis.SupermodularFunctions.corollary_2_6_2
#print axioms Topkis.SupermodularFunctions.corollary_2_6_2_submodular
#print axioms Topkis.SupermodularFunctions.increasingDiffOn_integral
#print axioms Topkis.SupermodularFunctions.claim_2_6_concave_expected_value
#print axioms Topkis.SupermodularFunctions.claim_2_6_concave_cone
#print axioms Topkis.SupermodularFunctions.update_update_sup
#print axioms Topkis.SupermodularFunctions.update_update_inf
#print axioms Topkis.SupermodularFunctions.theorem_2_6_1_prod
#print axioms Topkis.SupermodularFunctions.theorem_2_6_1_prod_strict
#print axioms Topkis.SupermodularFunctions.theorem_2_6_1_prod_submodular
#print axioms Topkis.SupermodularFunctions.theorem_2_6_1
#print axioms Topkis.SupermodularFunctions.theorem_2_6_1_strict
#print axioms Topkis.SupermodularFunctions.theorem_2_6_1_submodular
#print axioms Topkis.SupermodularFunctions.theorem_2_6_1_strictSubmodular
#print axioms Topkis.SupermodularFunctions.update_mem_box
#print axioms Topkis.SupermodularFunctions.piecewise_mem_box
#print axioms Topkis.SupermodularFunctions.isSublattice_box
#print axioms Topkis.SupermodularFunctions.increasingDiffPiOn_box_iff
#print axioms Topkis.SupermodularFunctions.strictIncreasingDiffPiOn_box_iff
#print axioms Topkis.SupermodularFunctions.IncreasingDiffPiOn.step_le
#print axioms Topkis.SupermodularFunctions.StrictIncreasingDiffPiOn.step_lt
#print axioms Topkis.SupermodularFunctions.supermodular_telescope
#print axioms Topkis.SupermodularFunctions.theorem_2_6_2_box
#print axioms Topkis.SupermodularFunctions.theorem_2_6_2_box_strict
#print axioms Topkis.SupermodularFunctions.box_univ
#print axioms Topkis.SupermodularFunctions.theorem_2_6_2
#print axioms Topkis.SupermodularFunctions.theorem_2_6_2_strict
#print axioms Topkis.SupermodularFunctions.theorem_2_6_2_submodular
#print axioms Topkis.SupermodularFunctions.theorem_2_6_2_strictSubmodular
#print axioms Topkis.SupermodularFunctions.theorem_2_6_2_prod
#print axioms Topkis.SupermodularFunctions.theorem_2_6_2_prod_strict
#print axioms Topkis.SupermodularFunctions.corollary_2_6_1_box
#print axioms Topkis.SupermodularFunctions.corollary_2_6_1_box_strict
#print axioms Topkis.SupermodularFunctions.corollary_2_6_1_box_submodular
#print axioms Topkis.SupermodularFunctions.corollary_2_6_1_box_strictSubmodular
#print axioms Topkis.SupermodularFunctions.corollary_2_6_1
#print axioms Topkis.SupermodularFunctions.corollary_2_6_1_strict
#print axioms Topkis.SupermodularFunctions.claim_2_6_supermodular_iff_increasingDiff
#print axioms Topkis.SupermodularFunctions.corollary_2_6_1_prod
#print axioms Topkis.SupermodularFunctions.corollary_2_6_1_prod_strict
#print axioms Topkis.SupermodularFunctions.corollary_2_6_1_prod_submodular
#print axioms Topkis.SupermodularFunctions.corollary_2_6_1_prod_strictSubmodular
#print axioms Topkis.SupermodularFunctions.claim_2_6_pairwise
#print axioms Topkis.SupermodularFunctions.claim_2_6_four_element
#print axioms Topkis.SupermodularFunctions.infinitelyManyOnes
#print axioms Topkis.SupermodularFunctions.infinitelyManyOnes_update
#print axioms Topkis.SupermodularFunctions.example_2_6_1
#print axioms Topkis.SupermodularFunctions.SeparableOn
#print axioms Topkis.SupermodularFunctions.SeparableOn.valuationOn
#print axioms Topkis.SupermodularFunctions.separableOn_of_increasingDiff_decreasingDiff
#print axioms Topkis.SupermodularFunctions.theorem_2_6_4_box
#print axioms Topkis.SupermodularFunctions.theorem_2_6_4
#print axioms Topkis.SupermodularFunctions.valuationOn_sum_apply
#print axioms Topkis.SupermodularFunctions.valuationOn_linear
#print axioms Topkis.SupermodularFunctions.claim_2_6_additional_utility
#print axioms Topkis.SupermodularFunctions.claim_2_6_additional_utility_substitutes
#print axioms Topkis.SupermodularFunctions.exists_between_of_box_ne
#print axioms Topkis.SupermodularFunctions.split_pair_identities
#print axioms Topkis.SupermodularFunctions.theorem_2_6_3_strict
#print axioms Topkis.SupermodularFunctions.theorem_2_6_3
#print axioms Topkis.SupermodularFunctions.theorem_2_6_3_iff
#print axioms Topkis.SupermodularFunctions.theorem_2_6_3_submodular
#print axioms Topkis.SupermodularFunctions.theorem_2_6_3_strictSubmodular
#print axioms Topkis.SupermodularFunctions.claim_2_6_four_points_iff_covers
#print axioms Topkis.SupermodularFunctions.jumpSet
#print axioms Topkis.SupermodularFunctions.isSublattice_jumpSet
#print axioms Topkis.SupermodularFunctions.claim_2_6_covers_in_set_false
#print axioms Topkis.SupermodularFunctions.increasingDiffOn_iff_deriv_param
#print axioms Topkis.SupermodularFunctions.strictIncreasingDiffOn_of_deriv_param
#print axioms Topkis.SupermodularFunctions.monotoneOn_iff_deriv_nonneg
#print axioms Topkis.SupermodularFunctions.increasingDiffOn_iff_deriv2
#print axioms Topkis.SupermodularFunctions.strictIncreasingDiffOn_of_deriv2_pos
#print axioms Topkis.SupermodularFunctions.partialDeriv
#print axioms Topkis.SupermodularFunctions.partialDeriv_eq_fderiv
#print axioms Topkis.SupermodularFunctions.differentiableAt_update
#print axioms Topkis.SupermodularFunctions.partialDeriv_neg
#print axioms Topkis.SupermodularFunctions.partialDeriv_update
#print axioms Topkis.SupermodularFunctions.claim_2_6_deriv_box
#print axioms Topkis.SupermodularFunctions.claim_2_6_deriv2_box
#print axioms Topkis.SupermodularFunctions.claim_2_6_deriv2_box_decreasing
#print axioms Topkis.SupermodularFunctions.strictIncreasingDiffPiOn_of_deriv2_pos
#print axioms Topkis.SupermodularFunctions.claim_2_6_deriv
#print axioms Topkis.SupermodularFunctions.differentiableAt_partialDeriv
#print axioms Topkis.SupermodularFunctions.claim_2_6_deriv2
#print axioms Topkis.SupermodularFunctions.claim_2_6_supermodular_deriv2
#print axioms Topkis.SupermodularFunctions.claim_2_6_submodular_deriv2
#print axioms Topkis.SupermodularFunctions.increasingDiffPiOn_of_interior
#print axioms Topkis.SupermodularFunctions.claim_2_6_deriv2_interior
#print axioms Topkis.SupermodularFunctions.convexOn_increment
#print axioms Topkis.SupermodularFunctions.convexOn_of_midpoint
#print axioms Topkis.SupermodularFunctions.IsAffineOn
#print axioms Topkis.SupermodularFunctions.isAffineOn_of_convexOn_concaveOn
#print axioms Topkis.SupermodularFunctions.claim_2_6_affine_iff
#print axioms Topkis.SupermodularFunctions.lemma_2_6_2_a
#print axioms Topkis.SupermodularFunctions.lemma_2_6_2_a_nonpos
#print axioms Topkis.SupermodularFunctions.lemma_2_6_2_a_concave
#print axioms Topkis.SupermodularFunctions.lemma_2_6_2_b_general
#print axioms Topkis.SupermodularFunctions.lemma_2_6_2_b
#print axioms Topkis.SupermodularFunctions.linearForm_two_steps
#print axioms Topkis.SupermodularFunctions.lemma_2_6_2_c_general
#print axioms Topkis.SupermodularFunctions.lemma_2_6_2_c_neg
#print axioms Topkis.SupermodularFunctions.lemma_2_6_2_d_general
#print axioms Topkis.SupermodularFunctions.lemma_2_6_2_c
#print axioms Topkis.SupermodularFunctions.lemma_2_6_2_d
#print axioms Topkis.SupermodularFunctions.lemma_2_6_2_e
#print axioms Topkis.SupermodularFunctions.claim_2_6_same_sign_iff
#print axioms Topkis.SupermodularFunctions.claim_2_6_opposite_sign_iff
#print axioms Topkis.SupermodularFunctions.claim_2_6_sign_necessary
#print axioms Topkis.SupermodularFunctions.SuperadditiveOn
#print axioms Topkis.SupermodularFunctions.SubadditiveOn
#print axioms Topkis.SupermodularFunctions.AdditiveOn
#print axioms Topkis.SupermodularFunctions.subadditiveOn_iff
#print axioms Topkis.SupermodularFunctions.additiveOn_iff
#print axioms Topkis.SupermodularFunctions.exists_additive_nowhere_continuous
#print axioms Topkis.SupermodularFunctions.valuationOn_additive_comp
#print axioms Topkis.SupermodularFunctions.not_convexOn_of_nowhere_continuous
#print axioms Topkis.SupermodularFunctions.not_concaveOn_of_nowhere_continuous
#print axioms Topkis.SupermodularFunctions.example_2_6_4
#print axioms Topkis.SupermodularFunctions.increment_le_of_increasingDiff_convex
#print axioms Topkis.SupermodularFunctions.lemma_2_6_4
#print axioms Topkis.SupermodularFunctions.lemma_2_6_4_submodular
#print axioms Topkis.SupermodularFunctions.lemma_2_6_4_one
#print axioms Topkis.SupermodularFunctions.convex_four_point
#print axioms Topkis.SupermodularFunctions.claim_2_6_convex_comp
#print axioms Topkis.SupermodularFunctions.claim_2_6_convex_comp_submodular
#print axioms Topkis.SupermodularFunctions.claim_2_6_concave_comp
#print axioms Topkis.SupermodularFunctions.claim_2_6_convex_comp_convex
#print axioms Topkis.SupermodularFunctions.mul_four_point
#print axioms Topkis.SupermodularFunctions.SupermodularOn.mul
#print axioms Topkis.SupermodularFunctions.corollary_2_6_3
#print axioms Topkis.SupermodularFunctions.corollary_2_6_3_decreasing
#print axioms Topkis.SupermodularFunctions.example_2_6_2_b
#print axioms Topkis.SupermodularFunctions.indicatorIso
#print axioms Topkis.SupermodularFunctions.supermodularOn_indicatorVector_iff
#print axioms Topkis.SupermodularFunctions.indicatorHom
#print axioms Topkis.SupermodularFunctions.indicatorHom_injective
#print axioms Topkis.SupermodularFunctions.example_2_6_2_b_real
#print axioms Topkis.SupermodularFunctions.supermodularOn_finset_iff_marginal
#print axioms Topkis.SupermodularFunctions.supermodularOn_finset_iff_pair
#print axioms Topkis.SupermodularFunctions.update_indicatorVector
#print axioms Topkis.SupermodularFunctions.increasingDiffPiOn_indicator_iff
#print axioms Topkis.SupermodularFunctions.claim_2_6_marginal_iff
#print axioms Topkis.SupermodularFunctions.claim_2_6_marginal_infinite_false
#print axioms Topkis.SupermodularFunctions.minOver
#print axioms Topkis.SupermodularFunctions.example_2_6_2_f_sets
#print axioms Topkis.SupermodularFunctions.example_2_6_2_f_sets_iff
#print axioms Topkis.SupermodularFunctions.example_2_6_2_i
#print axioms Topkis.SupermodularFunctions.valuationOn_apply
#print axioms Topkis.SupermodularFunctions.valuationOn_coord
#print axioms Topkis.SupermodularFunctions.mul_add_mul_le_sup_inf
#print axioms Topkis.SupermodularFunctions.example_2_6_2_c
#print axioms Topkis.SupermodularFunctions.example_2_6_2_c_prod
#print axioms Topkis.SupermodularFunctions.example_2_6_2_d
#print axioms Topkis.SupermodularFunctions.example_2_6_2_e
#print axioms Topkis.SupermodularFunctions.example_2_6_2_f
#print axioms Topkis.SupermodularFunctions.example_2_6_2_f_perfect_complements
#print axioms Topkis.SupermodularFunctions.concave_sub_le_sup_inf
#print axioms Topkis.SupermodularFunctions.supermodularOn_sum_concave_sub
#print axioms Topkis.SupermodularFunctions.example_2_6_2_g
#print axioms Topkis.SupermodularFunctions.example_2_6_2_h
#print axioms Topkis.SupermodularFunctions.example_2_6_2_h_distance
#print axioms Topkis.SupermodularFunctions.claim_2_6_no_regularity
#print axioms Topkis.SupermodularFunctions.example_2_6_3
#print axioms Topkis.SupermodularFunctions.example_2_6_3_net_value
#print axioms Topkis.SupermodularFunctions.example_2_6_5
#print axioms Topkis.SupermodularFunctions.example_2_6_5_deriv
#print axioms Topkis.SupermodularFunctions.WeakCostComplementarity
#print axioms Topkis.SupermodularFunctions.CostComplementarity
#print axioms Topkis.SupermodularFunctions.EconomiesOfScope
#print axioms Topkis.SupermodularFunctions.Supportable
#print axioms Topkis.SupermodularFunctions.orthant_eq_box
#print axioms Topkis.SupermodularFunctions.claim_2_6_disjoint_support
#print axioms Topkis.SupermodularFunctions.CostComplementarity.weak
#print axioms Topkis.SupermodularFunctions.claim_2_6_weakCostComplementarity_iff_submodular
#print axioms Topkis.SupermodularFunctions.claim_2_6_weakCostComplementarity_iff_decreasingDiff
#print axioms Topkis.SupermodularFunctions.claim_2_6_weakCostComplementarity_iff_unit
#print axioms Topkis.SupermodularFunctions.claim_2_6_weakCostComplementarity_deriv
#print axioms Topkis.SupermodularFunctions.claim_2_6_weakCostComplementarity_deriv_interior
#print axioms Topkis.SupermodularFunctions.claim_2_6_costComplementarity_iff
#print axioms Topkis.SupermodularFunctions.claim_2_6_costComplementarity_submodular
#print axioms Topkis.SupermodularFunctions.CostComplementarity.concaveOn_update
#print axioms Topkis.SupermodularFunctions.continuousOn_update_orthant
#print axioms Topkis.SupermodularFunctions.claim_2_6_costComplementarity_concave
#print axioms Topkis.SupermodularFunctions.claim_2_6_costComplementarity_of_concave
#print axioms Topkis.SupermodularFunctions.claim_2_6_costComplementarity_iff_concave
#print axioms Topkis.SupermodularFunctions.claim_2_6_costComplementarity_deriv
#print axioms Topkis.SupermodularFunctions.claim_2_6_subadditive_economiesOfScope
#print axioms Topkis.SupermodularFunctions.claim_2_6_costComplementarity_subadditive
#print axioms Topkis.SupermodularFunctions.claim_2_6_weakCostComplementarity_economiesOfScope
#print axioms Topkis.SupermodularFunctions.claim_2_6_natural_monopoly
#print axioms Topkis.SupermodularFunctions.supportable_of_submodular_concave
#print axioms Topkis.SupermodularFunctions.lemma_2_6_3
#print axioms Topkis.SupermodularFunctions.additive_ratio_not_antitone
#print axioms Topkis.SupermodularFunctions.lemma_2_6_3_continuity_needed
#print axioms Topkis.SupermodularFunctions.lemma_2_6_3_instance
#print axioms Topkis.SupermodularFunctions.lemma_2_6_5_a
#print axioms Topkis.SupermodularFunctions.lemma_2_6_5_b
#print axioms Topkis.SupermodularFunctions.lemma_2_6_5_c
#print axioms Topkis.SupermodularFunctions.lemma_2_6_5_d
#print axioms Topkis.SupermodularFunctions.IncreasingDiffOn.singleCrossingOn
#print axioms Topkis.SupermodularFunctions.StrictIncreasingDiffOn.strictSingleCrossingOn
#print axioms Topkis.SupermodularFunctions.StrictSingleCrossingOn.singleCrossingOn
#print axioms Topkis.SupermodularFunctions.lemma_2_6_5_e
#print axioms Topkis.SupermodularFunctions.lemma_2_6_5_f
#print axioms Topkis.SupermodularFunctions.lemma_2_6_5_g
#print axioms Topkis.SupermodularFunctions.claim_2_6_chain_range_needed
#print axioms Topkis.SupermodularFunctions.claim_2_6_strictMono_quasisupermodular
#print axioms Topkis.SupermodularFunctions.claim_2_6_quasisupermodular_dual
#print axioms Topkis.SupermodularFunctions.claim_2_6_strictMono_comp_supermodular
#print axioms Topkis.SupermodularFunctions.joinComponents
#print axioms Topkis.SupermodularFunctions.claim_2_6_singleCrossing_partition
#print axioms Topkis.SupermodularFunctions.milgromShannonExample
#print axioms Topkis.SupermodularFunctions.example_2_6_6_quasisupermodular
#print axioms Topkis.SupermodularFunctions.example_2_6_6
#print axioms Topkis.SupermodularFunctions.example_2_6_6_not_transformation
#print axioms Topkis.SupermodularFunctions.example_2_6_6_real_valued
#print axioms Topkis.SupermodularFunctions.claim_2_6_lex_not_representable
#print axioms Topkis.SupermodularFunctions.example_2_6_7
#print axioms Topkis.SupermodularFunctions.shannonTable
#print axioms Topkis.SupermodularFunctions.example_2_6_8
#print axioms Topkis.SupermodularFunctions.example_2_6_9
#print axioms Topkis.SupermodularFunctions.limitExample
#print axioms Topkis.SupermodularFunctions.example_2_6_10
#print axioms Topkis.SupermodularFunctions.exists_dot_eq
#print axioms Topkis.SupermodularFunctions.theorem_2_6_5
#print axioms Topkis.SupermodularFunctions.theorem_2_6_6
#print axioms Topkis.SupermodularFunctions.claim_2_6_sum_quasisupermodular_false
#print axioms Topkis.SupermodularFunctions.LogSupermodularOn
#print axioms Topkis.SupermodularFunctions.LogSubmodularOn
#print axioms Topkis.SupermodularFunctions.claim_2_6_logSupermodular_iff
#print axioms Topkis.SupermodularFunctions.claim_2_6_logSubmodular_iff
#print axioms Topkis.SupermodularFunctions.logSupermodularOn_inv_iff
#print axioms Topkis.SupermodularFunctions.claim_2_6_logSupermodular_quasisupermodular
#print axioms Topkis.SupermodularFunctions.claim_2_6_log_chain
#print axioms Topkis.SupermodularFunctions.LogSupermodularOn.mul
#print axioms Topkis.SupermodularFunctions.claim_2_6_logSupermodular_prod
#print axioms Topkis.SupermodularFunctions.claim_2_6_logSupermodular_const_mul
#print axioms Topkis.SupermodularFunctions.claim_2_6_logSupermodular_limit
#print axioms Topkis.SupermodularFunctions.claim_2_6_logSupermodular_sum_false
#print axioms Topkis.SupermodularFunctions.MultiplicativelySeparableOn
#print axioms Topkis.SupermodularFunctions.claim_2_6_cobbDouglas_multiplicativelySeparable
#print axioms Topkis.SupermodularFunctions.multiplicativelySeparableOn_iff_log
#print axioms Topkis.SupermodularFunctions.claim_2_6_multiplicativelySeparable_iff
#print axioms Topkis.SupermodularFunctions.claim_2_6_cobbDouglas_log
#print axioms Topkis.SupermodularFunctions.mul_increment_nonneg
#print axioms Topkis.SupermodularFunctions.lemma_2_6_6_a
#print axioms Topkis.SupermodularFunctions.lemma_2_6_6_b
#print axioms Topkis.SupermodularFunctions.priceElasticity
#print axioms Topkis.SupermodularFunctions.example_2_6_11_formula
#print axioms Topkis.SupermodularFunctions.example_2_6_11
#print axioms Topkis.SupermodularFunctions.example_2_6_11_of_logSupermodular
#print axioms Topkis.SupermodularFunctions.example_2_6_11_chain
#print axioms Topkis.SupermodularFunctions.example_2_6_11_instance
#print axioms Topkis.SupermodularFunctions.maximizers_mem_argmaxOn_neg
#print axioms Topkis.SupermodularFunctions.maximizers_subset
#print axioms Topkis.SupermodularFunctions.theorem_2_7_2
#print axioms Topkis.SupermodularFunctions.theorem_2_7_1
#print axioms Topkis.SupermodularFunctions.theorem_2_7_1_univ
#print axioms Topkis.SupermodularFunctions.theorem_2_7_1_min
#print axioms Topkis.SupermodularFunctions.theorem_2_7_5
#print axioms Topkis.SupermodularFunctions.theorem_2_7_5_min
#print axioms Topkis.SupermodularFunctions.maximizers_nonempty_of_finite
#print axioms Topkis.SupermodularFunctions.corollary_2_7_1_a
#print axioms Topkis.SupermodularFunctions.corollary_2_7_1_b
#print axioms Topkis.SupermodularFunctions.corollary_2_7_1_a_greatest_least
#print axioms Topkis.SupermodularFunctions.corollary_2_7_1_b_greatest_least
#print axioms Topkis.SupermodularFunctions.claim_2_7_concave_argmax_convex
#print axioms Topkis.SupermodularFunctions.claim_2_7_strictConcave_argmax_subsingleton
#print axioms Topkis.SupermodularFunctions.converses_separable_eq
#print axioms Topkis.SupermodularFunctions.claim_2_7_linear_separable
#print axioms Topkis.SupermodularFunctions.converses_add_separable
#print axioms Topkis.SupermodularFunctions.converses_four_isSublattice
#print axioms Topkis.SupermodularFunctions.converses_pair_not_isSublattice
#print axioms Topkis.SupermodularFunctions.converses_argmax_four
#print axioms Topkis.SupermodularFunctions.theorem_2_7_3_moreover
#print axioms Topkis.SupermodularFunctions.theorem_2_7_3
#print axioms Topkis.SupermodularFunctions.theorem_2_7_3_iff
#print axioms Topkis.SupermodularFunctions.converses_exists_pair
#print axioms Topkis.SupermodularFunctions.theorem_2_7_4
#print axioms Topkis.SupermodularFunctions.theorem_2_7_4_iff
#print axioms Topkis.SupermodularFunctions.partialSup
#print axioms Topkis.SupermodularFunctions.partialInf
#print axioms Topkis.SupermodularFunctions.preservation_section_nonempty
#print axioms Topkis.SupermodularFunctions.partialSup_isLUB
#print axioms Topkis.SupermodularFunctions.partialInf_isGLB
#print axioms Topkis.SupermodularFunctions.partialSup_eq_of_isGreatest
#print axioms Topkis.SupermodularFunctions.partialInf_eq_of_isLeast
#print axioms Topkis.SupermodularFunctions.preservation_map
#print axioms Topkis.SupermodularFunctions.preservation_map_strict
#print axioms Topkis.SupermodularFunctions.preservation_image_section
#print axioms Topkis.SupermodularFunctions.theorem_2_7_6_isLUB
#print axioms Topkis.SupermodularFunctions.theorem_2_7_6
#print axioms Topkis.SupermodularFunctions.theorem_2_7_6_max
#print axioms Topkis.SupermodularFunctions.theorem_2_7_6_finite
#print axioms Topkis.SupermodularFunctions.theorem_2_7_6_prod
#print axioms Topkis.SupermodularFunctions.theorem_2_7_6_finset
#print axioms Topkis.SupermodularFunctions.theorem_2_7_7
#print axioms Topkis.SupermodularFunctions.theorem_2_7_7_partialSup
#print axioms Topkis.SupermodularFunctions.theorem_2_7_6_min_isGLB
#print axioms Topkis.SupermodularFunctions.theorem_2_7_6_min
#print axioms Topkis.SupermodularFunctions.theorem_2_7_7_min
#print axioms Topkis.SupermodularFunctions.claim_2_7_concave_partialSup
#print axioms Topkis.SupermodularFunctions.complementary_increasingDiff
#print axioms Topkis.SupermodularFunctions.coordProj
#print axioms Topkis.SupermodularFunctions.optimizedUtility
#print axioms Topkis.SupermodularFunctions.corollary_2_7_2
#print axioms Topkis.SupermodularFunctions.example_2_7_1
#print axioms Topkis.SupermodularFunctions.netValue
#print axioms Topkis.SupermodularFunctions.complementary_mul_supermodular
#print axioms Topkis.SupermodularFunctions.example_2_7_2_joint
#print axioms Topkis.SupermodularFunctions.example_2_7_2_supermodular
#print axioms Topkis.SupermodularFunctions.complementary_netValue_eq
#print axioms Topkis.SupermodularFunctions.corollary_2_7_3
#print axioms Topkis.SupermodularFunctions.example_2_7_2_convex
#print axioms Topkis.SupermodularFunctions.example_2_7_2
#print axioms Topkis.SupermodularFunctions.availableUtility
#print axioms Topkis.SupermodularFunctions.example_2_7_3_sublattice
#print axioms Topkis.SupermodularFunctions.corollary_2_7_4
#print axioms Topkis.SupermodularFunctions.corollary_2_7_4_finset
#print axioms Topkis.SupermodularFunctions.example_2_7_3
#print axioms Topkis.SupermodularFunctions.l1Dist
#print axioms Topkis.SupermodularFunctions.extension_abs_max_min
#print axioms Topkis.SupermodularFunctions.extension_abs_chain
#print axioms Topkis.SupermodularFunctions.extension_l1_supermodular
#print axioms Topkis.SupermodularFunctions.l1Dist_self
#print axioms Topkis.SupermodularFunctions.l1Dist_comm
#print axioms Topkis.SupermodularFunctions.l1Dist_triangle
#print axioms Topkis.SupermodularFunctions.dist_le_l1Dist
#print axioms Topkis.SupermodularFunctions.l1Dist_pos
#print axioms Topkis.SupermodularFunctions.extension_of_penalty
#print axioms Topkis.SupermodularFunctions.extension_exists_penalty_finite
#print axioms Topkis.SupermodularFunctions.theorem_2_7_8_of_penalty
#print axioms Topkis.SupermodularFunctions.theorem_2_7_8_lipschitz
#print axioms Topkis.SupermodularFunctions.theorem_2_7_8
#print axioms Topkis.SupermodularFunctions.claim_2_7_concave_extension
#print axioms Topkis.SupermodularFunctions.extension_two_chains
#print axioms Topkis.SupermodularFunctions.acyclicEdges
#print axioms Topkis.SupermodularFunctions.fullEdges
#print axioms Topkis.SupermodularFunctions.example_2_7_4
#print axioms Topkis.SupermodularFunctions.example_2_7_4_fin
#print axioms Topkis.SupermodularFunctions.theorem_2_7_9_closed
#print axioms Topkis.SupermodularFunctions.theorem_2_7_9
