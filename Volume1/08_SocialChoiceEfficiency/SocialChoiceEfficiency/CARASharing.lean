/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.AffineSharing
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Efficient CARA sharing

Kreps I, p. 191, fifth conclusion and Problem 8.10. With common positive beliefs
and unrestricted net consumption, every efficient CARA rule is affine in total
resources, with slopes proportional to risk tolerances. Every such affine rule
is efficient, and the intercepts sum to zero.
-/

namespace Kreps.SocialChoiceEfficiency

variable {H S : Type*} [Fintype H] [Fintype S] [Nonempty H] [Nonempty S]

/-- **Problem 8.10**, efficient CARA consumption has the printed risk-tolerance slopes. -/
theorem cara_efficient_affine (μ : H → ℝ) (hμ : ∀ h, 0 < μ h) (w π : S → ℝ)
    (hπ : ∀ s, 0 < π s) {x : SyndicateAllocation H S}
    (he : ParetoEfficient
      (fun h => UtilityPref (SyndicateUtility (fun h => ExponentialUtility (μ h)) (fun _ => π) h))
      (SharingDomain w False) x) :
    ∃ k : H → ℝ, (∑ h, k h) = 0 ∧
      ∀ s h, x s h = (1 / μ h) / (∑ j, 1 / μ j) * w s + k h := by
  let U := fun h => ExponentialUtility (μ h)
  have hUc : ∀ h, ConcaveOn ℝ Set.univ (U h) :=
    fun h => (exponentialUtility_strictConcave (hμ h)).concaveOn
  have hUm : ∀ h, StrictMono (U h) := fun h => exponentialUtility_strictMono (hμ h)
  have hd : ∀ h, Differentiable ℝ (U h) :=
    fun h t => (exponentialUtility_hasDerivAt (μ h) t).differentiableAt
  obtain ⟨a, ha, hne, hmax⟩ :=
    (sharing_efficient_iff_weights w U (fun _ => π) hUc hUm (fun _ => hπ) False he.1).mp he
  have hapos : ∀ h, 0 < a h := by
    intro h
    by_contra hn
    have hz : a h = 0 := le_antisymm (not_lt.mp hn) (ha h)
    exact problem_8_8a w U (fun _ => π) hUm (fun _ => hπ) ha hne hz he.1 hmax
  let j := Classical.arbitrary H
  let L : S → ℝ := fun s => a j * μ j * Real.exp (-μ j * x s j)
  have hequal : ∀ s h, a h * μ h * Real.exp (-μ h * x s h) = L s := by
    intro s h
    have hm := unrestricted_marginals_equal U (fun h => a h * π s) hd (w s) (he.1 s)
      ((proposition_8_12 w U (fun _ => π) a False he.1).mp hmax s) h j
    have hder : ∀ h, deriv (U h) (x s h) = μ h * Real.exp (-μ h * x s h) :=
      fun h => (exponentialUtility_hasDerivAt (μ h) (x s h)).deriv
    simp_rw [hder] at hm
    apply (mul_left_cancel₀ (ne_of_gt (hπ s)))
    change π s * (a h * μ h * Real.exp (-μ h * x s h)) =
      π s * (a j * μ j * Real.exp (-μ j * x s j))
    nlinarith only [hm]
  have hform : ∀ s h, x s h = (1 / μ h) * (Real.log (a h * μ h) + -Real.log (L s)) := by
    intro s h
    have hl := congrArg Real.log (hequal s h)
    rw [Real.log_mul (ne_of_gt (mul_pos (hapos h) (hμ h))) (Real.exp_ne_zero _),
      Real.log_exp] at hl
    rw [one_div, inv_mul_eq_div]
    apply (eq_div_iff (ne_of_gt (hμ h))).mpr
    linarith
  exact affine_sharing_from_common_index (fun h => 1 / μ h) (fun h => one_div_pos.mpr (hμ h))
    (fun h => Real.log (a h * μ h)) (fun s => -Real.log (L s)) w x hform
    (sharing_maximum_binding w U (fun _ => π) hUm (fun _ => hπ) False ha hne he.1 hmax)

/-- Every CARA affine sharing rule with the printed slopes and zero-sum intercepts is efficient. -/
theorem cara_affine_efficient (μ : H → ℝ) (hμ : ∀ h, 0 < μ h) (w π : S → ℝ)
    (hπ : ∀ s, 0 < π s) (k : H → ℝ) (hk : ∑ h, k h = 0)
    {x : SyndicateAllocation H S}
    (hx : ∀ s h, x s h = (1 / μ h) / (∑ j, 1 / μ j) * w s + k h) :
    ParetoEfficient
      (fun h => UtilityPref (SyndicateUtility (fun h => ExponentialUtility (μ h)) (fun _ => π) h))
      (SharingDomain w False) x := by
  let U := fun h => ExponentialUtility (μ h)
  let T := ∑ h, 1 / μ h
  have hT : 0 < T := Finset.sum_pos (fun h _ => one_div_pos.mpr (hμ h)) Finset.univ_nonempty
  have hbind : ∀ s, ∑ h, x s h = w s := by
    intro s
    simp_rw [hx]
    rw [Finset.sum_add_distrib, hk, add_zero, ← Finset.sum_mul, ← Finset.sum_div]
    change (T / T) * w s = w s
    rw [div_self (ne_of_gt hT), one_mul]
  have hf : x ∈ SharingDomain w False := fun s => ⟨(hbind s).le, by simp⟩
  let a := fun h => Real.exp (μ h * k h) / μ h
  have ha : ∀ h, 0 < a h := fun h => div_pos (Real.exp_pos _) (hμ h)
  have hne : a ≠ 0 := by
    intro hz
    have he := congrFun hz (Classical.arbitrary H)
    exact (ne_of_gt (ha _)) he
  apply (sharing_efficient_iff_foc w U (fun _ => π)
    (fun h => (exponentialUtility_strictConcave (hμ h)).concaveOn)
    (fun h => exponentialUtility_strictMono (hμ h))
    (fun h t => (exponentialUtility_hasDerivAt (μ h) t).differentiableAt)
    (fun _ => hπ) False hf).mpr
  refine ⟨a, fun h => (ha h).le, hne, fun s => ⟨hbind s, π s * Real.exp (-w s / T),
    (mul_pos (hπ s) (Real.exp_pos _)).le, fun h => ⟨by simp, fun _ => ?_⟩⟩⟩
  rw [(exponentialUtility_hasDerivAt (μ h) (x s h)).deriv]
  have hexp : μ h * k h + -μ h * x s h = -w s / T := by
    rw [hx]
    change μ h * k h + -μ h * ((1 / μ h) / T * w s + k h) = -w s / T
    field_simp [ne_of_gt (hμ h)]
    ring
  calc
    a h * π s * (μ h * Real.exp (-μ h * x s h)) =
        π s * (Real.exp (μ h * k h) * Real.exp (-μ h * x s h)) := by
      dsimp [a]
      field_simp [ne_of_gt (hμ h)]
    _ = π s * Real.exp (-w s / T) := by rw [← Real.exp_add, hexp]

end Kreps.SocialChoiceEfficiency
