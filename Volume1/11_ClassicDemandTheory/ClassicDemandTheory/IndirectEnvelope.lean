/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.IndirectBudgetRepairs

/-!
# Marginal income value, budget multipliers, and Roy's identity

Kreps I, Proposition 11.1 and Corollaries 11.2–11.3, pp. 262–269. These wrappers
derive differentiability from C¹ utility on the orthant, local nonsatiation and local
uniqueness. Demand differentiability and convex preferences are not assumed. The
cross-multiplied Roy identity includes zero marginal utility of income; its ratio form
requires a nonzero denominator, as the discussion on p. 263 explicitly recognizes.
-/

namespace Kreps.ClassicDemandTheory

open ClassicalDemand ConsumerChoice Filter Topology

variable {k : ℕ}

/-- Positive income and budget exhaustion imply that at least one good is consumed. -/
theorem exists_positive_consumption {u : (Fin k → ℝ) → ℝ}
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {a : (Fin k → ℝ) × ℝ} (ha : PWDomain a.1 a.2) {x : Fin k → ℝ}
    (hx : x ∈ walrasianDemand u a.1 a.2) : ∃ j, 0 < x j := by
  by_contra hn
  push Not at hn
  have hz : x = 0 := funext fun j => le_antisymm (hn j) (hx.1.1 j)
  have hb := proposition_3_D_2_ii (representsOn_utilityPref _ u) hl hx
  rw [hz, dotProduct_zero] at hb
  linarith [ha.2]

/-- A locally unique complete correspondence admits a local single-valued selection. -/
theorem singleton_selection_of_locally_unique {a : (Fin k → ℝ) × ℝ}
    {u : (Fin k → ℝ) → ℝ}
    (h : ∀ᶠ q in 𝓝 a, ∃! x, x ∈ walrasianDemand u q.1 q.2) :
    ∃ s : ((Fin k → ℝ) × ℝ) → Fin k → ℝ,
      ∀ᶠ q in 𝓝 a, walrasianDemand u q.1 q.2 = {s q} := by
  classical
  let s := fun q : (Fin k → ℝ) × ℝ =>
    if hq : ∃! x, x ∈ walrasianDemand u q.1 q.2 then hq.choose else 0
  refine ⟨s, ?_⟩
  filter_upwards [h] with q hq
  rw [Set.eq_singleton_iff_unique_mem]
  simpa only [s, dite_eq_left hq] using hq.choose_spec

/-- **Proposition 11.1, primitive existence form:** local unique solutions imply an actual
joint derivative of indirect utility, including boundary optima. -/
theorem indirectUtility_differentiableAt_of_unique {u : (Fin k → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 1 u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {a : (Fin k → ℝ) × ℝ} (ha : PWDomain a.1 a.2)
    (h : ∀ᶠ q in 𝓝 a, ∃! x, x ∈ walrasianDemand u q.1 q.2) :
    DifferentiableAt ℝ (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) a := by
  obtain ⟨s, hs⟩ := singleton_selection_of_locally_unique h
  have hx : s a ∈ walrasianDemand u a.1 a.2 := by rw [hs.self_of_nhds]; rfl
  obtain ⟨j, hj⟩ := exists_positive_consumption hl ha hx
  exact (proposition_11_1 hu hl ha hs j hj).differentiableAt

variable {u : (Fin k → ℝ) → ℝ} (hu : ContDiffOn ℝ 1 u (nonnegOrthant k))
  (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
  {a : (Fin k → ℝ) × ℝ} (ha : PWDomain a.1 a.2)
  {s : ((Fin k → ℝ) × ℝ) → Fin k → ℝ}
  (hs : ∀ᶠ q in 𝓝 a, walrasianDemand u q.1 q.2 = {s q})

include hu hl ha hs

/-- **Proposition 11.1:** marginal income value is marginal utility per unit price of any
positively consumed good; each price derivative is minus demand times that value. -/
theorem proposition_11_1_partials (j : Fin k) (hj : 0 < s a j) :
    let D := fderiv ℝ (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) a
    let U := fderivWithin ℝ u (nonnegOrthant k) (s a)
    D (0, 1) = U (Pi.single j 1) / a.1 j ∧
      ∀ i, D (Pi.single i 1, 0) = -(U (Pi.single j 1) / a.1 j) * s a i := by
  dsimp only
  rw [(proposition_11_1 hu hl ha hs j hj).fderiv]
  constructor
  · simp [ContinuousLinearMap.comp_apply, BudgetDiscrepancy,
      ContinuousLinearMap.smulRight_apply, dualityDotCLM_apply, div_eq_mul_inv]
    ring
  · intro i
    simp [ContinuousLinearMap.comp_apply, BudgetDiscrepancy,
      ContinuousLinearMap.smulRight_apply, dualityDotCLM_apply, div_eq_mul_inv]
    ring

/-- **Corollary 11.2:** every budget multiplier satisfying complementary slackness on
consumed goods equals the marginal indirect utility of income (Kreps I, p. 262). -/
theorem corollary_11_2 (lam : ℝ)
    (hlam : ∀ j, 0 < s a j →
      fderivWithin ℝ u (nonnegOrthant k) (s a) (Pi.single j 1) = lam * a.1 j) :
    lam = fderiv ℝ (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) a (0, 1) := by
  have hx : s a ∈ walrasianDemand u a.1 a.2 := by rw [hs.self_of_nhds]; rfl
  obtain ⟨j, hj⟩ := exists_positive_consumption hl ha hx
  rw [(proposition_11_1_partials hu hl ha hs j hj).1, hlam j hj,
    mul_div_cancel_right₀ _ (ha.1 j).ne']

/-- **Corollary 11.3:** Roy's identity derived from primitive assumptions. The
cross-multiplied equation holds even when marginal utility of income is zero. -/
theorem corollary_11_3 :
    let D := fderiv ℝ (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) a
    (∀ i, D (Pi.single i 1, 0) + D (0, 1) * s a i = 0) ∧
      (D (0, 1) ≠ 0 → ∀ i, s a i = -(D (Pi.single i 1, 0) / D (0, 1))) := by
  have hx : s a ∈ walrasianDemand u a.1 a.2 := by rw [hs.self_of_nhds]; rfl
  obtain ⟨j, hj⟩ := exists_positive_consumption hl ha hx
  have hf := proposition_11_1_partials hu hl ha hs j hj
  dsimp only at hf ⊢
  refine ⟨fun i => ?_, fun hn i => ?_⟩
  · rw [hf.1, hf.2 i]
    ring
  · rw [hf.1] at hn
    rw [hf.1, hf.2 i, neg_mul, neg_div, neg_neg, mul_div_cancel_left₀ _ hn]

end Kreps.ClassicDemandTheory
