/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic

/-!
# Systems of choice probabilities

Chambers and Echenique, *Revealed Preference Theory*, Chapter 7 (pp. 95-96, 103, 107, 109). The set
`X` of alternatives may be infinite; choice sets are finite.
-/

namespace CE.StochasticChoice

/-- A **system of choice probabilities** (Chambers-Echenique, p. 95): for every nonempty finite set
`A` of alternatives, `P A` is a probability distribution on `A`. The value `P A x` for `x ∉ A` is
set to zero. -/
structure ChoiceProbabilities (X : Type*) where
  /-- the probability `P_A(x)` of choosing `x` from `A` -/
  P : Finset X → X → ℝ
  nonneg : ∀ A x, 0 ≤ P A x
  eq_zero : ∀ A, ∀ x ∉ A, P A x = 0
  sum_eq_one : ∀ A : Finset X, A.Nonempty → ∑ x ∈ A, P A x = 1

namespace ChoiceProbabilities

variable {X : Type*}

/-- **Regularity**, or monotonicity (pp. 96, 109): an alternative is chosen less often from a larger
set. -/
def Regular (C : ChoiceProbabilities X) : Prop :=
  ∀ A B : Finset X, A ⊆ B → ∀ x ∈ A, C.P B x ≤ C.P A x

/-- **Luce's independence of irrelevant alternatives** (p. 103). -/
def LIIA [DecidableEq X] (C : ChoiceProbabilities X) : Prop :=
  ∀ A : Finset X, ∀ x ∈ A, ∀ y ∈ A, C.P A x * C.P {x, y} y = C.P {x, y} x * C.P A y

end ChoiceProbabilities

end CE.StochasticChoice
