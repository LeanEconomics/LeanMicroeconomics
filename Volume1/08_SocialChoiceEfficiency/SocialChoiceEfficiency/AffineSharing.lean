/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.CARAUtility

/-!
# Affine sharing from a common state index

An algebraic step in Kreps I, p. 191: a common state-dependent term in household
consumption, with coefficients given by risk tolerance, yields the printed affine
sharing rule once the state resource constraints bind.
-/

namespace Kreps.SocialChoiceEfficiency

variable {H S : Type*} [Fintype H] [Nonempty H]

/-- A common state index and adding-up give risk-tolerance-proportional affine sharing. -/
theorem affine_sharing_from_common_index (τ : H → ℝ) (hτ : ∀ h, 0 < τ h)
    (b : H → ℝ) (r w : S → ℝ) (x : SyndicateAllocation H S)
    (hx : ∀ s h, x s h = τ h * (b h + r s)) (hsum : ∀ s, ∑ h, x s h = w s) :
    ∃ k : H → ℝ, (∑ h, k h) = 0 ∧
      ∀ s h, x s h = τ h / (∑ j, τ j) * w s + k h := by
  let T := ∑ h, τ h
  let A := ∑ h, τ h * b h
  have hT : 0 < T := Finset.sum_pos (fun h _ => hτ h) Finset.univ_nonempty
  have hw : ∀ s, w s = A + T * r s := by
    intro s
    rw [← hsum s]
    simp_rw [hx, mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  refine ⟨fun h => τ h * b h - τ h / T * A, ?_, ?_⟩
  · rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div]
    change A - (T / T) * A = 0
    simp [ne_of_gt hT]
  · intro s h
    rw [hx, hw]
    change τ h * (b h + r s) = τ h / T * (A + T * r s) + (τ h * b h - τ h / T * A)
    field_simp
    ring

end Kreps.SocialChoiceEfficiency
