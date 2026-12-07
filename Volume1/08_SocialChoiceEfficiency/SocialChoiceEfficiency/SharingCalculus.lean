/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.SharingResources
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Calculus for statewise sharing

Kreps I, pp. 190–191. Tangent bounds for concave utility and derivatives of
budget-preserving transfers provide the first-order optimality arguments.
The tangent proof is adapted from Chapter 6, `ImperfectInsurance.wealth_concave_tangent`.
-/

namespace Kreps.SocialChoiceEfficiency

variable {H : Type*} [Fintype H]

omit [Fintype H] in
/-- A differentiable concave utility lies below its tangent at any consumption. -/
theorem sharing_concave_tangent {U : ℝ → ℝ} (hc : ConcaveOn ℝ Set.univ U)
    (hd : Differentiable ℝ U) (x y : ℝ) : U y - U x ≤ deriv U x * (y - x) := by
  rcases lt_trichotomy x y with hh | rfl | hh
  · have he := hc.slope_le_deriv (Set.mem_univ _) (Set.mem_univ _) hh (hd x)
    rw [slope_def_field] at he
    exact (div_le_iff₀ (sub_pos.mpr hh)).mp he
  · simp
  · have he := hc.deriv_le_slope (Set.mem_univ _) (Set.mem_univ _) hh (hd x)
    rw [slope_def_field] at he
    linarith only [(le_div_iff₀ (sub_pos.mpr hh)).mp he]

omit [Fintype H] in
/-- A differentiable objective maximal on a right interval has a nonpositive derivative. -/
theorem right_maximum_derivative_nonpos {f : ℝ → ℝ} {d f' : ℝ} (hd : 0 < d)
    (hf : HasDerivAt f f' 0) (hm : ∀ t ∈ Set.Icc 0 d, f t ≤ f 0) : f' ≤ 0 := by
  have hm' : IsMaxOn f (Set.Icc 0 d) 0 := hm
  have ht : d ∈ posTangentConeAt (Set.Icc 0 d) 0 := by
    simpa using sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc (0 : ℝ) d).segment_subset (show 0 ∈ Set.Icc 0 d from ⟨le_rfl, hd.le⟩)
        (show d ∈ Set.Icc 0 d from ⟨hd.le, le_rfl⟩))
  have he := hm'.isLocalMaxOn.hasFDerivWithinAt_nonpos hf.hasFDerivAt.hasFDerivWithinAt ht
  have hh : d * f' ≤ 0 := by simpa using he
  exact nonpos_of_mul_nonpos_right hh hd

omit [Fintype H] in
/-- The derivative of the transfer objective is the difference of weighted marginal utilities. -/
theorem sharing_transfer_derivative (U : H → ℝ → ℝ) (c v : H → ℝ)
    (hd : ∀ h, Differentiable ℝ (U h)) (i j : H) :
    HasDerivAt (fun t : ℝ => c i * U i (v i + t) + c j * U j (v j - t))
      (c i * deriv (U i) (v i) - c j * deriv (U j) (v j)) 0 := by
  have hi : HasDerivAt (fun t : ℝ => v i + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (v i)
  have hj : HasDerivAt (fun t : ℝ => v j - t) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub (v j)
  have hdi := ((hd i (v i + 0)).hasDerivAt.comp (0 : ℝ) hi).const_mul (c i)
  have hdj := ((hd j (v j - 0)).hasDerivAt.comp (0 : ℝ) hj).const_mul (c j)
  convert hdi.add hdj using 1
  · rfl
  · simp only [add_zero, sub_zero, mul_one, mul_neg_one]
    ring

/-- Tangent inequalities bound the change in weighted utility by weighted marginal changes. -/
theorem state_welfare_tangent (U : H → ℝ → ℝ) (c v z : H → ℝ)
    (hc : ∀ h, 0 ≤ c h) (hU : ∀ h, ConcaveOn ℝ Set.univ (U h))
    (hd : ∀ h, Differentiable ℝ (U h)) :
    (∑ h, c h * U h (z h)) - (∑ h, c h * U h (v h)) ≤
      ∑ h, c h * deriv (U h) (v h) * (z h - v h) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro h _
  have he := mul_le_mul_of_nonneg_left (sharing_concave_tangent (hU h) (hd h) (v h) (z h))
    (hc h)
  nlinarith only [he]

end Kreps.SocialChoiceEfficiency
