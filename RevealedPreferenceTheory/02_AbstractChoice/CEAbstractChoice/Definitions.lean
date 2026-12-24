/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.OrderPairs

/-!
# Choice functions and their revealed preference pairs

Chambers and Echenique, *Revealed Preference Theory*, Chapter 2 (pp. 15-28): definitions.

A choice function is defined on a family of nonempty budget sets and chooses a nonempty subset of
each. In Lean `c.choice` is defined on all sets, but only its values on `c.budgets` matter: every
notion below refers to budgets only.
-/

namespace CE.AbstractChoice

open CE.Foundations

/-- A **choice function** on a family of nonempty budget sets (Chambers-Echenique, p. 15). -/
structure ChoiceFunction (X : Type*) where
  /-- the family of budget sets -/
  budgets : Set (Set X)
  /-- the chosen elements -/
  choice : Set X → Set X
  budget_nonempty : ∀ B ∈ budgets, B.Nonempty
  choice_nonempty : ∀ B ∈ budgets, (choice B).Nonempty
  choice_subset : ∀ B ∈ budgets, choice B ⊆ B

namespace ChoiceFunction

variable {X : Type*}

/-- `R` **strongly rationalizes** `c` (p. 15): `c(B)` is the set of all best elements of `B`. -/
def StronglyRationalizes (R : X → X → Prop) (c : ChoiceFunction X) : Prop :=
  ∀ B ∈ c.budgets, c.choice B = {x | x ∈ B ∧ ∀ y ∈ B, R x y}

/-- `c` is **strongly rationalizable** (p. 15). -/
def StronglyRationalizable (c : ChoiceFunction X) : Prop :=
  ∃ R : X → X → Prop, StronglyRationalizes R c

/-- `R` **weakly rationalizes** `c` (p. 16): chosen elements are best elements. -/
def WeaklyRationalizes (R : X → X → Prop) (c : ChoiceFunction X) : Prop :=
  ∀ B ∈ c.budgets, c.choice B ⊆ {x | x ∈ B ∧ ∀ y ∈ B, R x y}

/-- `x ≽ᶜ y` (p. 16): `x` is chosen from a budget that contains `y`. -/
def Revealed (c : ChoiceFunction X) (x y : X) : Prop :=
  ∃ B ∈ c.budgets, x ∈ B ∧ y ∈ B ∧ x ∈ c.choice B

/-- `x ≻ᶜ y` (p. 16): `x` is chosen from a budget that contains `y`, and `y` is not. -/
def StrictlyRevealed (c : ChoiceFunction X) (x y : X) : Prop :=
  ∃ B ∈ c.budgets, x ∈ B ∧ y ∈ B ∧ x ∈ c.choice B ∧ y ∉ c.choice B

/-- `c` is **congruent** (p. 18): its revealed preference pair is acyclic. -/
def Congruent (c : ChoiceFunction X) : Prop :=
  AcyclicPair c.Revealed c.StrictlyRevealed

/-- The **weak axiom of revealed preference** (p. 19). -/
def WeakAxiom (c : ChoiceFunction X) : Prop :=
  ∀ x y, c.Revealed x y → ¬ c.StrictlyRevealed y x

/-- The choice function is **single-valued** (p. 18). -/
def SingleValued (c : ChoiceFunction X) : Prop :=
  ∀ B ∈ c.budgets, ∃ x, c.choice B = {x}

/-- The revealed preference pair is an order pair (p. 16). -/
theorem revealed_isOrderPair (c : ChoiceFunction X) :
    IsOrderPair c.Revealed c.StrictlyRevealed :=
  fun _ _ ⟨B, hB, hx, hy, hc, _⟩ => ⟨B, hB, hx, hy, hc⟩

end ChoiceFunction

/-- `R` is **monotonic** with respect to an order pair (p. 25): `R` with its strict part extends
the pair. -/
def MonotonicWrt {X : Type*} (R ge gt : X → X → Prop) : Prop :=
  OrderPairExtends R (StrictPart R) ge gt

/-- `B` is **comprehensive** (p. 25): it contains everything below its elements. -/
def Comprehensive {X : Type*} (ge : X → X → Prop) (B : Set X) : Prop :=
  ∀ x ∈ B, ∀ y, ge x y → y ∈ B

end CE.AbstractChoice
