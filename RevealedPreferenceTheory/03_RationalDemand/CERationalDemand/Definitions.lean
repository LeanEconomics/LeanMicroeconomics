/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.OrderPairs
import CEFoundations.UtilityRepresentation

/-!
# Consumption datasets

Chambers and Echenique, *Revealed Preference Theory*, Chapter 3 (pp. 34-48): consumption spaces,
datasets, the revealed preference pair, the axioms WARP, GARP and SARP, and rationalization.

Bundles and prices are vectors `ι → ℝ` over a finite set `ι` of goods, with `p ⬝ᵥ x` for the
book's `p · x`. The observations are indexed by a type `κ`; the book has `κ = {1, …, K}` with
`K ≥ 1`, and a theorem assumes `[Finite κ]` and `[Nonempty κ]` where it needs them. Preferences on
the consumption space `X` are relations on the subtype `X`. The revealed preference relations are
stated on the whole space: every bundle in a cycle is an observed one, so nothing changes.
-/

namespace CE.RationalDemand

open CE.Foundations

/-- A **consumption space** (Chambers-Echenique, p. 34): a set of nonnegative bundles in which one
can always add a little of every good. -/
structure IsConsumptionSpace {ι : Type*} (X : Set (ι → ℝ)) : Prop where
  nonneg : ∀ x ∈ X, 0 ≤ x
  add_mem : ∀ x ∈ X, ∀ ε > 0, ∃ δ, 0 < δ ∧ δ < ε ∧ (x + fun _ => δ) ∈ X

/-- A **consumption dataset** (p. 35): bundles `x k` in `X` bought at strictly positive prices
`p k`. The expenditure `p k ⬝ᵥ x k` is the income. -/
structure Dataset (κ : Type*) {ι : Type*} (X : Set (ι → ℝ)) where
  /-- the observed bundles -/
  x : κ → ι → ℝ
  /-- the observed prices -/
  p : κ → ι → ℝ
  mem : ∀ k, x k ∈ X
  price_pos : ∀ k i, 0 < p k i

namespace Dataset

variable {κ ι : Type*} [Fintype ι] {X : Set (ι → ℝ)}

/-- The revealed preference relation `≽ᴿ` (p. 36). -/
def Revealed (D : Dataset κ X) (x y : ι → ℝ) : Prop :=
  ∃ k, x = D.x k ∧ D.p k ⬝ᵥ y ≤ D.p k ⬝ᵥ D.x k

/-- The strict revealed preference relation `≻ᴿ` (p. 36). -/
def StrictlyRevealed (D : Dataset κ X) (x y : ι → ℝ) : Prop :=
  ∃ k, x = D.x k ∧ D.p k ⬝ᵥ y < D.p k ⬝ᵥ D.x k

/-- The **weak axiom of revealed preference** (p. 35). -/
def WARP (D : Dataset κ X) : Prop :=
  ∀ k l, D.p k ⬝ᵥ D.x l ≤ D.p k ⬝ᵥ D.x k → ¬ D.p l ⬝ᵥ D.x k < D.p l ⬝ᵥ D.x l

/-- The **generalized axiom of revealed preference** (p. 37). -/
def GARP (D : Dataset κ X) : Prop :=
  AcyclicPair D.Revealed D.StrictlyRevealed

/-- `R` **weakly rationalizes** the dataset (p. 35). -/
def WeaklyRationalizes (R : X → X → Prop) (D : Dataset κ X) : Prop :=
  ∀ k, ∀ y : X, D.p k ⬝ᵥ (y : ι → ℝ) ≤ D.p k ⬝ᵥ D.x k → R ⟨D.x k, D.mem k⟩ y

/-- The utility `u` **weakly rationalizes** the dataset (p. 35). -/
def UtilityRationalizes (u : (ι → ℝ) → ℝ) (D : Dataset κ X) : Prop :=
  ∀ k, ∀ y ∈ X, D.p k ⬝ᵥ y ≤ D.p k ⬝ᵥ D.x k → u y ≤ u (D.x k)

end Dataset

end CE.RationalDemand
