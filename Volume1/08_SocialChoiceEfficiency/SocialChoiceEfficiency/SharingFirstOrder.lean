/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.SharingCalculus

/-!
# Statewise first-order conditions

Kreps I, pp. 190–191. Budget-preserving transfers give equality of weighted
marginal utilities without lower bounds, and the complementary inequality when
nonnegative consumption is imposed. Concavity makes the conditions sufficient.
-/

namespace Kreps.SocialChoiceEfficiency

variable {H : Type*} [Fintype H]

/-- At an unrestricted optimum, every pair of weighted marginal utilities agrees. -/
theorem unrestricted_marginals_equal (U : H → ℝ → ℝ) (c : H → ℝ)
    (hd : ∀ h, Differentiable ℝ (U h)) (w : ℝ) {v : H → ℝ}
    (hv : v ∈ StateFeasible w False)
    (hm : ∀ z ∈ StateFeasible w False, (∑ h, c h * U h (z h)) ≤ ∑ h, c h * U h (v h))
    (i j : H) : c i * deriv (U i) (v i) = c j * deriv (U j) (v j) := by
  by_cases hij : i = j
  · subst hij; rfl
  let f := fun t : ℝ => c i * U i (v i + t) + c j * U j (v j - t)
  have hf : ∀ t, f t ≤ f 0 := by
    intro t
    have he := hm (SharingTransfer v i j t)
      ⟨by simpa [sharingTransfer_sum v hij t] using hv.1, by simp⟩
    rw [sharingTransfer_welfare U c v hij t] at he
    dsimp [f]
    simp only [add_zero, sub_zero]
    linarith
  have he := (show IsLocalMax f 0 from Filter.Eventually.of_forall hf).hasDerivAt_eq_zero
    (sharing_transfer_derivative U c v hd i j)
  linarith

/-- A household with positive consumption has maximal weighted marginal utility. -/
theorem nonnegative_marginal_le (U : H → ℝ → ℝ) (c : H → ℝ)
    (hd : ∀ h, Differentiable ℝ (U h)) (w : ℝ) {v : H → ℝ}
    (hv : v ∈ StateFeasible w True)
    (hm : ∀ z ∈ StateFeasible w True, (∑ h, c h * U h (z h)) ≤ ∑ h, c h * U h (v h))
    (i j : H) (hj : 0 < v j) : c i * deriv (U i) (v i) ≤ c j * deriv (U j) (v j) := by
  by_cases hij : i = j
  · subst hij; rfl
  let f := fun t : ℝ => c i * U i (v i + t) + c j * U j (v j - t)
  have hf : ∀ t ∈ Set.Icc 0 (v j), f t ≤ f 0 := by
    intro t ht
    have he := hm (SharingTransfer v i j t)
      ⟨by simpa [sharingTransfer_sum v hij t] using hv.1,
        fun _ => sharingTransfer_nonnegative (hv.2 trivial) ht.1 ht.2⟩
    rw [sharingTransfer_welfare U c v hij t] at he
    dsimp [f]
    simp only [add_zero, sub_zero]
    linarith
  have he := right_maximum_derivative_nonpos hj (sharing_transfer_derivative U c v hd i j) hf
  linarith

/-- Equal weighted marginal utilities with a nonnegative resource multiplier are sufficient. -/
theorem unrestricted_foc_sufficient (U : H → ℝ → ℝ) (c : H → ℝ)
    (hc : ∀ h, 0 ≤ c h) (hU : ∀ h, ConcaveOn ℝ Set.univ (U h))
    (hd : ∀ h, Differentiable ℝ (U h)) {w lam : ℝ} (hlam : 0 ≤ lam) {v : H → ℝ}
    (hv : ∑ h, v h = w) (hmarg : ∀ h, c h * deriv (U h) (v h) = lam) :
    ∀ z ∈ StateFeasible w False, (∑ h, c h * U h (z h)) ≤ ∑ h, c h * U h (v h) := by
  intro z hz
  have he := state_welfare_tangent U c v z hc hU hd
  simp_rw [hmarg] at he
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hv] at he
  have hn := mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hz.1)
  linarith

/-- The nonnegative complementary first-order conditions are sufficient for optimality. -/
theorem nonnegative_foc_sufficient (U : H → ℝ → ℝ) (c : H → ℝ)
    (hc : ∀ h, 0 ≤ c h) (hU : ∀ h, ConcaveOn ℝ Set.univ (U h))
    (hd : ∀ h, Differentiable ℝ (U h)) {w lam : ℝ} (hlam : 0 ≤ lam) {v : H → ℝ}
    (hv : v ∈ StateFeasible w True) (hbind : ∑ h, v h = w)
    (hmarg : ∀ h, c h * deriv (U h) (v h) ≤ lam)
    (hcomp : ∀ h, 0 < v h → c h * deriv (U h) (v h) = lam) :
    ∀ z ∈ StateFeasible w True, (∑ h, c h * U h (z h)) ≤ ∑ h, c h * U h (v h) := by
  intro z hz
  have he := state_welfare_tangent U c v z hc hU hd
  have hsum : (∑ h, c h * deriv (U h) (v h) * (z h - v h)) ≤
      ∑ h, lam * (z h - v h) := by
    apply Finset.sum_le_sum
    intro h _
    by_cases hp : 0 < v h
    · rw [hcomp h hp]
    · have hzero : v h = 0 := le_antisymm (not_lt.mp hp) (hv.2 trivial h)
      rw [hzero, sub_zero]
      simpa [hzero] using mul_le_mul_of_nonneg_right (hmarg h) (hz.2 trivial h)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hbind] at hsum
  have hn := mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hz.1)
  linarith


/-- The nonnegative conditions are necessary and sufficient, including zero total wealth. -/
theorem nonnegative_optimum_iff_foc [Nonempty H] (U : H → ℝ → ℝ) (c : H → ℝ)
    (hc : ∀ h, 0 ≤ c h) (hne : c ≠ 0) (hU : ∀ h, ConcaveOn ℝ Set.univ (U h))
    (hUm : ∀ h, StrictMono (U h)) (hd : ∀ h, Differentiable ℝ (U h))
    (w : ℝ) {v : H → ℝ} (hv : v ∈ StateFeasible w True) :
    (∀ z ∈ StateFeasible w True, (∑ h, c h * U h (z h)) ≤ ∑ h, c h * U h (v h)) ↔
      (∑ h, v h) = w ∧ ∃ lam : ℝ, 0 ≤ lam ∧
        (∀ h, c h * deriv (U h) (v h) ≤ lam) ∧
        (∀ h, 0 < v h → c h * deriv (U h) (v h) = lam) := by
  classical
  constructor
  · intro hm
    obtain ⟨i, hi⟩ := nonzero_weights_positive hc hne
    refine ⟨state_maximum_binding U c hi (hUm i) w True hv hm, ?_⟩
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
      (fun h => c h * deriv (U h) (v h)) Finset.univ_nonempty
    refine ⟨c j * deriv (U j) (v j),
      mul_nonneg (hc j) (hUm j).monotone.deriv_nonneg, fun h => hj h (Finset.mem_univ h), ?_⟩
    intro h hh
    exact le_antisymm (hj h (Finset.mem_univ h))
      (nonnegative_marginal_le U c hd w hv hm j h hh)
  · rintro ⟨hbind, lam, hlam, hmarg, hcomp⟩
    exact nonnegative_foc_sufficient U c hc hU hd hlam hv hbind hmarg hcomp

/-- The unrestricted conditions are necessary and sufficient for any nonzero nonnegative weights. -/
theorem unrestricted_optimum_iff_foc (U : H → ℝ → ℝ) (c : H → ℝ)
    (hc : ∀ h, 0 ≤ c h) (hne : c ≠ 0) (hU : ∀ h, ConcaveOn ℝ Set.univ (U h))
    (hUm : ∀ h, StrictMono (U h)) (hd : ∀ h, Differentiable ℝ (U h))
    (w : ℝ) {v : H → ℝ} (hv : v ∈ StateFeasible w False) :
    (∀ z ∈ StateFeasible w False, (∑ h, c h * U h (z h)) ≤ ∑ h, c h * U h (v h)) ↔
      (∑ h, v h) = w ∧ ∃ lam : ℝ, 0 ≤ lam ∧
        ∀ h, c h * deriv (U h) (v h) = lam := by
  constructor
  · intro hm
    obtain ⟨i, hi⟩ := nonzero_weights_positive hc hne
    exact ⟨state_maximum_binding U c hi (hUm i) w False hv hm,
      c i * deriv (U i) (v i), mul_nonneg (hc i) (hUm i).monotone.deriv_nonneg,
      fun h => unrestricted_marginals_equal U c hd w hv hm h i⟩
  · rintro ⟨hbind, lam, hlam, hmarg⟩
    exact unrestricted_foc_sufficient U c hc hU hd hlam hbind hmarg
end Kreps.SocialChoiceEfficiency
