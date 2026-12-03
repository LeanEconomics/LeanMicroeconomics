/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.DiscountedRewards

/-!
# Zero discount and continuation comparisons

Kreps I, Appendix 6, pp. 501 and 503. The initial formulation allows zero discount.
The subsequent claim that original optimality is equivalent to continuation optimality
needs strictly positive discount: after date zero, multiplication by zero erases every
continuation comparison. A bounded two-reward example exposes this endpoint explicitly.
The geometric convergence results remain valid at zero discount.
-/

namespace Kreps.DynamicChoice

/-- Zero discount keeps only the first reward, for every real reward sequence. -/
theorem discountedTotal_zero {Ω : Type*} (r : ℕ → Ω → ℝ) (ω : Ω) :
    discountedTotal 0 r ω = r 0 ω := by
  simp [discountedTotal, zero_pow_eq]

/-- Two complete histories share a zero first reward and differ only in the second reward. -/
def delayedBinaryReward (n : ℕ) (b : Bool) : ℝ := if n = 1 ∧ b = true then 1 else 0

/-- The endpoint example satisfies the source's bounded reward assumption. -/
theorem delayedBinaryReward_bound (n : ℕ) (b : Bool) : ‖delayedBinaryReward n b‖ ≤ 1 := by
  unfold delayedBinaryReward
  split <;> norm_num

/-- Both histories have the same original date-zero discounted utility. -/
theorem delayedBinaryReward_original (b : Bool) :
    discountedTotal 0 delayedBinaryReward b = 0 := by
  rw [discountedTotal_zero]
  simp [delayedBinaryReward]

/-- Their date-one current-unit continuation utilities are strictly ordered. -/
theorem delayedBinaryReward_continuation :
    discountedTotal 0 (fun n => delayedBinaryReward (n + 1)) false <
      discountedTotal 0 (fun n => delayedBinaryReward (n + 1)) true := by
  simp [discountedTotal_zero, delayedBinaryReward]

/-- Original utility maximization does not preserve continuation maximization at zero discount. -/
theorem zero_discount_optimality_counterexample :
    (∀ b, discountedTotal 0 delayedBinaryReward b ≤
      discountedTotal 0 delayedBinaryReward false) ∧
    ¬ (∀ b, discountedTotal 0 (fun n => delayedBinaryReward (n + 1)) b ≤
      discountedTotal 0 (fun n => delayedBinaryReward (n + 1)) false) := by
  constructor
  · intro b
    simp [delayedBinaryReward_original]
  · intro h
    exact (not_le_of_gt delayedBinaryReward_continuation) (h true)

/-- Positive discount preserves continuation comparisons at every date. -/
theorem positive_discount_continuation_order {δ : ℝ} (hδ : 0 < δ) (t : ℕ)
    (past v w : ℝ) :
    past + δ ^ t * v ≤ past + δ ^ t * w ↔ v ≤ w := by
  rw [add_le_add_iff_left, mul_le_mul_iff_right₀ (pow_pos hδ t)]

end Kreps.DynamicChoice
