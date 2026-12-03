/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.SharingFirstOrder

/-!
# Disagreement between risk-neutral members

Kreps I, Problem 8.9, pp. 195–196. At an unrestricted maximum every pair of
weighted marginal utilities must agree state by state. For affine utilities,
normalization of subjective probabilities makes this impossible when the
probability vectors differ and either member has positive weight.
-/

namespace Kreps.SocialChoiceEfficiency

variable {H S : Type*} [Fintype H] [Fintype S]

/-- Affine utilities have constant derivatives. -/
theorem affine_utility_derivative {U : ℝ → ℝ} (a b : ℝ)
    (hU : ∀ t, U t = a * t + b) (t : ℝ) : deriv U t = a := by
  have he : U = fun t => a * t + b := funext hU
  rw [he]
  simp

/-- **Problem 8.9**, disagreeing risk-neutral members cannot have an unrestricted optimum. -/
theorem problem_8_9_risk_neutral (w : S → ℝ) (U : H → ℝ → ℝ) (π : H → S → ℝ)
    (hd : ∀ h, Differentiable ℝ (U h)) (a : H → ℝ) (i j : H)
    (ai bi aj bj : ℝ) (hai : 0 < ai) (haj : 0 < aj)
    (hUi : ∀ t, U i t = ai * t + bi) (hUj : ∀ t, U j t = aj * t + bj)
    (hi : ∑ s, π i s = 1) (hj : ∑ s, π j s = 1)
    (hweight : 0 < a i ∨ 0 < a j) (hdisagree : ∃ s, π i s ≠ π j s)
    {x : SyndicateAllocation H S} (hx : x ∈ SharingDomain w False) :
    ¬∀ y ∈ SharingDomain w False, SyndicateWelfare U π a y ≤ SyndicateWelfare U π a x := by
  intro hm
  have he : ∀ s, (a i * ai) * π i s = (a j * aj) * π j s := by
    intro s
    have hs := unrestricted_marginals_equal U (fun h => a h * π h s) hd (w s) (hx s)
      ((proposition_8_12 w U π a False hx).mp hm s) i j
    rw [affine_utility_derivative ai bi hUi, affine_utility_derivative aj bj hUj] at hs
    nlinarith only [hs]
  have heq : a i * ai = a j * aj := by
    have hs := Finset.sum_congr rfl fun s (_ : s ∈ Finset.univ) => he s
    simpa only [← Finset.mul_sum, hi, hj, mul_one] using hs
  have hpos : 0 < a i * ai := by
    rcases hweight with h | h
    · exact mul_pos h hai
    · rw [heq]
      exact mul_pos h haj
  obtain ⟨s, hs⟩ := hdisagree
  apply hs
  apply mul_left_cancel₀ (ne_of_gt hpos)
  rw [he s, heq]

end Kreps.SocialChoiceEfficiency
