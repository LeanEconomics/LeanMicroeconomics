/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.SignedRewards

/-!
# A mixed-sign witness with infinite loss

Supplementary nonvacuity check for Proposition A6.11. Receiving one unit initially
and losing one unit at every later date satisfies the positive-total bound, although
total utility and its expectation are negative infinity. This is a witness for the
general theorem's hypotheses, not a substitute for any literal Appendix 6 application.
-/

namespace Kreps.DynamicChoice

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {Ω : Type*}

/-- A positive initial reward followed by an unending sequence of negative rewards. -/
def mixedInfiniteLoss (n : ℕ) (_ω : Ω) : ℝ := if n = 0 then 1 else -1

/-- The positive part is one at the first date and zero thereafter. -/
theorem mixedInfiniteLoss_positive (n : ℕ) (ω : Ω) :
    positiveReward mixedInfiniteLoss n ω = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0 <;> simp [positiveReward, mixedInfiniteLoss, hn]

/-- The negative part is zero initially and one thereafter. -/
theorem mixedInfiniteLoss_negative (n : ℕ) (ω : Ω) :
    negativeReward mixedInfiniteLoss n ω = if n = 0 then 0 else 1 := by
  by_cases hn : n = 0 <;> simp [negativeReward, mixedInfiniteLoss, hn]

/-- The uniform positive-total bound is exactly one. -/
theorem mixedInfiniteLoss_positive_total (ω : Ω) :
    totalReward (positiveReward mixedInfiniteLoss) ω = 1 := by
  simp [totalReward, mixedInfiniteLoss_positive]

/-- The negative cumulative magnitude is infinite. -/
theorem mixedInfiniteLoss_negative_total (ω : Ω) :
    totalReward (negativeReward mixedInfiniteLoss) ω = ∞ := by
  unfold totalReward
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [mixedInfiniteLoss_negative, ↓reduceIte, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, zero_add]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-- Consequently the full path utility is negative infinity. -/
theorem mixedInfiniteLoss_total (ω : Ω) : signedTotalReward mixedInfiniteLoss ω = ⊥ := by
  simp [signedTotalReward, mixedInfiniteLoss_positive_total, mixedInfiniteLoss_negative_total]

variable [MeasurableSpace Ω]

/-- Every period reward in the witness is measurable under any measurable path structure. -/
theorem mixedInfiniteLoss_measurable (n : ℕ) : Measurable (mixedInfiniteLoss n : Ω → ℝ) :=
  measurable_const

/-- The canonical expected value retains the negative-infinite endpoint. -/
theorem mixedInfiniteLoss_expectation (μ : Measure Ω) [IsProbabilityMeasure μ] :
    extendedExpectation μ (signedTotalReward mixedInfiniteLoss) = ⊥ := by
  simp [extendedExpectation, mixedInfiniteLoss_total]

/-- A6.11 gives convergence in this mixed-sign example without absolute integrability. -/
theorem mixedInfiniteLoss_values_converge (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Tendsto (fun n => extendedExpectation μ (signedTruncatedReward mixedInfiniteLoss n)) atTop
      (𝓝 (⊥ : EReal)) := by
  rw [← mixedInfiniteLoss_expectation μ]
  apply proposition_A6_11 μ mixedInfiniteLoss_measurable
  exact Or.inl ⟨1, fun ω => by simp [mixedInfiniteLoss_positive_total]⟩

end Kreps.DynamicChoice
