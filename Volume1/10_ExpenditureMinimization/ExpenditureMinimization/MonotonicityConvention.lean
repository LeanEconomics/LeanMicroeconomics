/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ExpenditureMinimization.PreferenceProperties.ContinuousUtility

/-!
# Jackson's monotonicity convention

Kreps I, Problem 10.5, p. 256. The utility has the book's nonnegative-orthant
domain. Its ordinary subspace metric gives the local-insatiability condition.
The equivalence is an application of the Chapter 2 result, with its utility
representation made explicit.
-/

namespace Kreps.ExpenditureMinimization

open Kreps.ExpenditureMinimization.PreferenceProperties

/-- **Problem 10.5:** for continuous utility, monotonicity plus local insatiability
is equivalent to a strict utility increase when every commodity increases. -/
theorem problem_10_5 {k : ℕ} (u : NonnegativeOrthant k → ℝ) (hu : Continuous u) :
    (Monotone u ∧ ∀ x, ∀ ε > 0, ∃ y, dist y x ≤ ε ∧ u x < u y) ↔
      ∀ x y, (∀ i, x.val i < y.val i) → u x < u y := by
  have hr : Rational (UtilityPref u) :=
    ⟨fun x y => le_total (u y) (u x), fun _ _ _ hxy hyz => le_trans hyz hxy⟩
  have hrep : Represents u (UtilityPref u) := fun _ _ => Iff.rfl
  have h := (problem_2_6 hr (continuousPreference_of_continuous_utility hu)).symm
  rw [proposition_2_2_monotone hrep, locallyInsatiable_iff_utility hrep] at h
  refine h.trans ?_
  constructor
  · intro hs x y hxy
    exact (strict_iff_utility_lt hrep y x).mp (hs y x hxy)
  · intro hs x y hyx
    exact (strict_iff_utility_lt hrep x y).mpr (hs y x hyx)

end Kreps.ExpenditureMinimization
