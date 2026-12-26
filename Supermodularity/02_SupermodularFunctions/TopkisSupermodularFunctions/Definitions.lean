/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Function.Basic
import TopkisLattices.Basics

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
