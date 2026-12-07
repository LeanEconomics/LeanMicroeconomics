/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.SmoothExpenditure

/-!
# Continuous envelope derivatives and joint expenditure smoothness

Kreps I, Proposition 11.1 and Problem 11.2, pp. 262 and 287.
C¹ primitive utility and locally unique demand imply C¹ indirect utility.
Berge continuity, continuity of the within-orthant gradient, and a locally
positive consumed good make the envelope derivative continuous. No derivative
of demand is needed. A nonzero marginal utility on that consumed good then
gives C¹ expenditure jointly in prices and utility through the implicit income
inverse and the exact duality identities.
-/

namespace Kreps.ClassicDemandTheory
open ClassicalDemand ConsumerChoice Filter Topology

/-- The envelope derivative selected using a fixed positively consumed good. -/
noncomputable def indirectDerivativeField {k : ℕ} (u : (Fin k → ℝ) → ℝ)
    (s : ((Fin k → ℝ) × ℝ) → Fin k → ℝ) (j : Fin k)
    (q : (Fin k → ℝ) × ℝ) : ((Fin k → ℝ) × ℝ) →L[ℝ] ℝ :=
  (fderivWithin ℝ u (nonnegOrthant k) (s q)).comp
    (((q.1 j)⁻¹ • BudgetDiscrepancy (s q)).smulRight (Pi.single j 1 : Fin k → ℝ))

/-- The envelope derivative equals marginal utility per price times the budget discrepancy. -/
theorem indirectDerivativeField_eq {k : ℕ} (u : (Fin k → ℝ) → ℝ)
    (s : ((Fin k → ℝ) × ℝ) → Fin k → ℝ) (j : Fin k) (q : (Fin k → ℝ) × ℝ) :
    indirectDerivativeField u s j q =
      (fderivWithin ℝ u (nonnegOrthant k) (s q) (Pi.single j 1) / q.1 j) •
        BudgetDiscrepancy (s q) := by
  apply ContinuousLinearMap.ext
  intro v
  simp [indirectDerivativeField, ContinuousLinearMap.comp_apply, map_smul,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

/-- C¹ primitive utility and a continuous feasible selection give a continuous envelope
derivative field. -/
theorem indirectDerivativeField_continuousAt {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 1 u (nonnegOrthant k))
    {s : ((Fin k → ℝ) × ℝ) → Fin k → ℝ} {a : (Fin k → ℝ) × ℝ}
    (hsc : ContinuousAt s a) (hs : ∀ᶠ q in 𝓝 a, s q ∈ nonnegOrthant k)
    (j : Fin k) (hp : a.1 j ≠ 0) : ContinuousAt (indirectDerivativeField u s j) a := by
  have hg : ContinuousAt (fun q => fderivWithin ℝ u (nonnegOrthant k) (s q)) a := by
    exact (hu.continuousOn_fderivWithin (uniqueDiffOn_nonnegOrthant k) le_rfl
      (s a) hs.self_of_nhds).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hsc, hs⟩)
  have hd : ContinuousAt (fun q => dualityDotCLM (s q)) a := by
    simpa only [Function.comp_def, dualityDotLin_apply] using
      dualityDotLin.continuous.continuousAt.comp hsc
  have hb : ContinuousAt (fun q => BudgetDiscrepancy (s q)) a := by
    unfold BudgetDiscrepancy
    fun_prop
  have hcoef : ContinuousAt
      (fun q => fderivWithin ℝ u (nonnegOrthant k) (s q) (Pi.single j 1)) a := by fun_prop
  have hp' : ContinuousAt (fun q : (Fin k → ℝ) × ℝ => q.1 j) a := by fun_prop
  change ContinuousAt (fun q => indirectDerivativeField u s j q) a
  simp_rw [indirectDerivativeField_eq]
  exact (hcoef.div hp' hp).smul hb

/-- C¹ utility, local nonsatiation and locally unique demand imply C¹ indirect utility at
positive prices and income. -/
theorem indirectUtility_contDiffAt_of_unique {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 1 u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {a : (Fin k → ℝ) × ℝ} (ha : PWDomain a.1 a.2)
    {s : ((Fin k → ℝ) × ℝ) → Fin k → ℝ}
    (hs : ∀ᶠ q in 𝓝 a, walrasianDemand u q.1 q.2 = {s q}) :
    ContDiffAt ℝ 1 (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) a := by
  have hx : s a ∈ walrasianDemand u a.1 a.2 := by rw [hs.self_of_nhds]; rfl
  obtain ⟨j, hj⟩ := exists_positive_consumption hl ha hx
  have hsc := local_demand_continuousAt hu.continuousOn ha hs
  have hpos : ∀ᶠ q in 𝓝 a, 0 < s q j :=
    ((continuous_apply j).continuousAt.comp hsc).eventually (eventually_gt_nhds hj)
  have hp := positive_near (f := fun q : (Fin k → ℝ) × ℝ => q.1) continuousAt_fst ha.1
  have hy : ∀ᶠ q in 𝓝 a, 0 < q.2 := continuousAt_snd.eventually (eventually_gt_nhds ha.2)
  have hnear : ∀ᶠ q in 𝓝 a,
      PWDomain q.1 q.2 ∧ walrasianDemand u q.1 q.2 = {s q} ∧ 0 < s q j := by
    filter_upwards [hp, hy, hs, hpos] with q hqp hqy hqs hqpos
    exact ⟨⟨hqp, hqy⟩, hqs, hqpos⟩
  obtain ⟨U, hUsub, hUopen, haU⟩ := mem_nhds_iff.mp hnear
  have hloc (q) (hq : q ∈ U) : ∀ᶠ r in 𝓝 q, walrasianDemand u r.1 r.2 = {s r} := by
    filter_upwards [hUopen.mem_nhds hq] with r hr
    exact (hUsub hr).2.1
  rw [contDiffAt_one_iff]
  refine ⟨indirectDerivativeField u s j, U, hUopen.mem_nhds haU, ?_, ?_⟩
  · intro q hq
    apply ContinuousAt.continuousWithinAt
    apply indirectDerivativeField_continuousAt hu
      (local_demand_continuousAt hu.continuousOn (hUsub hq).1 (hloc q hq)) ?_ j
      ((hUsub hq).1.1 j).ne'
    filter_upwards [hloc q hq] with r hr
    exact (show s r ∈ walrasianDemand u r.1 r.2 by rw [hr]; rfl).1.1
  · intro q hq
    exact proposition_11_1 hu hl (hUsub hq).1 (hloc q hq) j (hUsub hq).2.2

/-- Problem 11.2: primitive C¹ utility gives jointly C¹ expenditure when a consumed good has
nonzero marginal utility. -/
theorem problem_11_2_jointExpenditure {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 1 u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {a : (Fin k → ℝ) × ℝ} (ha : PWDomain a.1 a.2)
    {s : ((Fin k → ℝ) × ℝ) → Fin k → ℝ}
    (hs : ∀ᶠ q in 𝓝 a, walrasianDemand u q.1 q.2 = {s q})
    (j : Fin k) (hj : 0 < s a j)
    (hgrad : fderivWithin ℝ u (nonnegOrthant k) (s a) (Pi.single j 1) ≠ 0) :
    ContDiffAt ℝ 1 (fun q : (Fin k → ℝ) × ℝ => expenditure u q.1 q.2)
      (a.1, indirectUtility u a.1 a.2) := by
  apply problem_11_3_joint hu.continuousOn hl ha
    (indirectUtility_contDiffAt_of_unique hu hl ha hs)
  rw [(proposition_11_1_partials hu hl ha hs j hj).1]
  exact div_ne_zero hgrad (ha.1 j).ne'

end Kreps.ClassicDemandTheory
