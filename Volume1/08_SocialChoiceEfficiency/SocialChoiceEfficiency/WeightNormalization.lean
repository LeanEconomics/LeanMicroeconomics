/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.UtilityPossibilities
import SocialChoiceEfficiency.SharingTransfers

/-!
# Normalizing welfare weights

Kreps I, p. 179. Positive rescaling preserves all weighted maximizers, and any
nonzero nonnegative finite weight vector can therefore be normalized to sum to one.
-/

namespace Kreps.SocialChoiceEfficiency

variable {H X : Type*} [Fintype H]

/-- Positive scaling leaves every pairwise comparison of weighted utility unchanged. -/
theorem weighted_sum_positive_scale (a : H → ℝ) (u : H → X → ℝ)
    {t : ℝ} (ht : 0 < t) (x y : X) :
    (∑ h, (t * a h) * u h x) ≤ (∑ h, (t * a h) * u h y) ↔
      (∑ h, a h * u h x) ≤ (∑ h, a h * u h y) := by
  simp only [mul_assoc, ← Finset.mul_sum, mul_le_mul_iff_right₀ ht]

/-- Nonnegative nonzero weights can be normalized without changing any maximizing comparisons. -/
theorem welfare_weights_normalize (a : H → ℝ) (ha : ∀ h, 0 ≤ a h) (hne : a ≠ 0)
    (u : H → X → ℝ) :
    ∃ b : H → ℝ, (∀ h, 0 ≤ b h) ∧ (∑ h, b h) = 1 ∧
      ∀ x y, (∑ h, b h * u h x) ≤ (∑ h, b h * u h y) ↔
        (∑ h, a h * u h x) ≤ (∑ h, a h * u h y) := by
  obtain ⟨i, hi⟩ := nonzero_weights_positive ha hne
  have hsum : 0 < ∑ h, a h :=
    lt_of_lt_of_le hi (Finset.single_le_sum (fun h _ => ha h) (Finset.mem_univ i))
  refine ⟨fun h => (1 / (∑ j, a j)) * a h,
    fun h => mul_nonneg (one_div_nonneg.mpr hsum.le) (ha h), ?_, ?_⟩
  · rw [← Finset.mul_sum, one_div_mul_cancel (ne_of_gt hsum)]
  · exact weighted_sum_positive_scale a u (one_div_pos.mpr hsum)

end Kreps.SocialChoiceEfficiency
