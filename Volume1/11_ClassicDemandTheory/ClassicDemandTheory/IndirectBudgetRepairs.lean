/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.LocalDemandContinuity
import ClassicDemandTheory.IndirectEnvelopeWithin
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# The two budget repairs in the indirect-utility envelope proof

Kreps I, Proposition 11.1, pp. 262–269, especially equation (11.1). The old bundle
is repaired to the new budget, and the new optimum is repaired to the old budget,
by changing one initially consumed good. The optimizer need only be continuous.
The derivative of primitive utility is taken within the nonnegative orthant, including
boundary optima; no smooth extension outside the consumption set is assumed.
-/

namespace Kreps.ClassicDemandTheory

open ClassicalDemand ConsumerChoice Filter Topology

variable {k : ℕ}

/-- Adjust one coordinate so that the resulting bundle spends exactly the given income. -/
noncomputable def CoordinateBudgetRepair (p : Fin k → ℝ) (y : ℝ) (x : Fin k → ℝ)
    (j : Fin k) : Fin k → ℝ := x + ((y - p ⬝ᵥ x) / p j) • (Pi.single j 1 : Fin k → ℝ)

/-- An already exhausted budget needs no repair. -/
theorem coordinateBudgetRepair_self {p x : Fin k → ℝ} {y : ℝ} (h : p ⬝ᵥ x = y)
    (j : Fin k) : CoordinateBudgetRepair p y x j = x := by
  simp [CoordinateBudgetRepair, h]

/-- A nonzero price makes the repaired budget bind exactly. -/
theorem coordinateBudgetRepair_expenditure {p : Fin k → ℝ} (y : ℝ) (x : Fin k → ℝ)
    (j : Fin k) (hp : p j ≠ 0) : p ⬝ᵥ CoordinateBudgetRepair p y x j = y := by
  simp only [CoordinateBudgetRepair, dotProduct_add, dotProduct_smul, dotProduct_single,
    mul_one, smul_eq_mul]
  rw [div_mul_cancel₀ _ hp]
  ring

/-- Only the repaired coordinate needs a new nonnegativity check. -/
theorem coordinateBudgetRepair_nonnegative {p x : Fin k → ℝ} {y : ℝ} {j : Fin k}
    (hx : x ∈ nonnegOrthant k) (hj : 0 ≤ CoordinateBudgetRepair p y x j j) :
    CoordinateBudgetRepair p y x j ∈ nonnegOrthant k := by
  intro i
  by_cases hi : i = j
  · subst i
    exact hj
  · simpa [CoordinateBudgetRepair, Pi.single_apply, hi] using hx i

/-- The first-order budget discrepancy: additional income less the old bundle's price effect. -/
noncomputable def BudgetDiscrepancy (x : Fin k → ℝ) : ((Fin k → ℝ) × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ _ _ - (dualityDotCLM x).comp (ContinuousLinearMap.fst ℝ _ _)

/-- A price displacement times a continuous optimizing bundle has its expected derivative. -/
theorem price_change_dot_hasFDerivAt {a : (Fin k → ℝ) × ℝ}
    {s : ((Fin k → ℝ) × ℝ) → Fin k → ℝ} (hs : ContinuousAt s a) :
    HasFDerivAt (fun q => (q.1 - a.1) ⬝ᵥ s q)
      ((dualityDotCLM (s a)).comp (ContinuousLinearMap.fst ℝ _ _)) a := by
  have hi (i : Fin k) : HasFDerivAt (fun q => (q.1 i - a.1 i) * s q i)
      ((s a i) • ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.fst ℝ (Fin k → ℝ) ℝ))) a := by
    apply hasFDerivAt_mul_continuous_zero
    · exact (((ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp a
        (hasFDerivAt_fst (𝕜 := ℝ) (p := a))).sub_const _)
    · exact sub_self _
    · exact (continuous_apply i).continuousAt.comp hs
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hi i)
  convert hsum using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro q
    simp [ContinuousLinearMap.comp_apply, dualityDotCLM_apply, dotProduct]

/-- The nonnegative orthant has unique within-domain derivatives, including its boundary. -/
theorem uniqueDiffOn_nonnegOrthant (k : ℕ) : UniqueDiffOn ℝ (nonnegOrthant k) := by
  simpa [nonnegOrthant, Set.pi] using
    (UniqueDiffOn.univ_pi (fun _ : Fin k => uniqueDiffOn_Ici (0 : ℝ)))

set_option maxHeartbeats 600000 in
-- The two repair derivatives elaborate several nested continuous-linear-map compositions.
/-- **Proposition 11.1:** local singleton demand and C¹ primitive utility give the full
indirect-utility derivative without differentiating demand (Kreps I, pp. 262–269). -/
theorem proposition_11_1 {u : (Fin k → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 1 u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {a : (Fin k → ℝ) × ℝ} (ha : PWDomain a.1 a.2)
    {s : ((Fin k → ℝ) × ℝ) → Fin k → ℝ}
    (hs : ∀ᶠ q in 𝓝 a, walrasianDemand u q.1 q.2 = {s q})
    (j : Fin k) (hj : 0 < s a j) :
    HasFDerivAt (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2)
      ((fderivWithin ℝ u (nonnegOrthant k) (s a)).comp
        (((a.1 j)⁻¹ • BudgetDiscrepancy (s a)).smulRight
          (Pi.single j 1 : Fin k → ℝ))) a := by
  have hsa : s a ∈ walrasianDemand u a.1 a.2 := by rw [hs.self_of_nhds]; rfl
  have hbudget := proposition_3_D_2_ii (representsOn_utilityPref _ u) hl hsa
  have hsc := local_demand_continuousAt hu.continuousOn ha hs
  let lo := fun q : (Fin k → ℝ) × ℝ => CoordinateBudgetRepair q.1 q.2 (s a) j
  let hi := fun q : (Fin k → ℝ) × ℝ => CoordinateBudgetRepair a.1 a.2 (s q) j
  let A : ((Fin k → ℝ) × ℝ) →L[ℝ] (Fin k → ℝ) :=
    ((a.1 j)⁻¹ • BudgetDiscrepancy (s a)).smulRight ((Pi.single j 1 : Fin k → ℝ))
  have hlo0 : lo a = s a := coordinateBudgetRepair_self hbudget j
  have hhi0 : hi a = s a := coordinateBudgetRepair_self hbudget j
  have hn : HasFDerivAt (fun q : (Fin k → ℝ) × ℝ => q.2 - q.1 ⬝ᵥ s a)
      (BudgetDiscrepancy (s a)) a :=
    hasFDerivAt_snd.sub ((duality_hasFDerivAt_dot_left (s a) a.1).comp a hasFDerivAt_fst)
  have hn0 : a.2 - a.1 ⬝ᵥ s a = 0 := by rw [hbudget]; ring
  have hinv : ContinuousAt (fun q : (Fin k → ℝ) × ℝ => (q.1 j)⁻¹) a :=
    (((continuous_apply j).comp continuous_fst).continuousAt.inv₀ (ha.1 j).ne')
  have hdlo := (hasFDerivAt_mul_continuous_zero hn hn0 hinv).smul_const
    (Pi.single j 1 : Fin k → ℝ)
  have hlo : HasFDerivAt lo A a := by
    simpa only [lo, CoordinateBudgetRepair, div_eq_mul_inv] using hdlo.const_add (s a)
  have hhi : ContinuousAt hi a := by
    have hc : ContinuousAt (fun q => (a.2 - a.1 ⬝ᵥ s q) / a.1 j) a := by
      simpa only [Function.comp_def, dualityDotCLM_apply, Pi.sub_apply] using
        ((continuousAt_const (y := a.2)).sub
          ((dualityDotCLM a.1).continuous.continuousAt.comp hsc)).div_const (a.1 j)
    exact hsc.add (hc.smul (continuousAt_const (y := (Pi.single j 1 : Fin k → ℝ))))
  have hdom : ∀ᶠ q : (Fin k → ℝ) × ℝ in 𝓝 a, PWDomain q.1 q.2 := by
    have hp := continuous_fst.continuousAt.eventually (relations_eventually_strictlyPositive ha.1)
    have hy := continuous_snd.continuousAt.eventually (eventually_gt_nhds ha.2)
    exact hp.and hy
  have hbs : ∀ᶠ q in 𝓝 a, q.1 ⬝ᵥ s q = q.2 := by
    filter_upwards [hs] with q hq
    have hmem : s q ∈ walrasianDemand u q.1 q.2 := by rw [hq]; rfl
    exact proposition_3_D_2_ii (representsOn_utilityPref _ u) hl hmem
  have hdiff : HasFDerivAt (fun q => s q - hi q) A a := by
    have hg := ((hasFDerivAt_snd.sub_const a.2).sub (price_change_dot_hasFDerivAt hsc))
    have hd := (hg.const_mul (a.1 j)⁻¹).smul_const ((Pi.single j 1 : Fin k → ℝ))
    apply hd.congr_of_eventuallyEq
    filter_upwards [hbs] with q hq
    ext i
    simp only [hi, CoordinateBudgetRepair, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, sub_dotProduct, hq, div_eq_mul_inv]
    ring
  have hloPos : ∀ᶠ q in 𝓝 a, 0 < lo q j :=
    ((continuous_apply j).continuousAt.comp hlo.continuousAt).eventually
      (eventually_gt_nhds (by simpa only [Function.comp_apply, hlo0] using hj))
  have hhiPos : ∀ᶠ q in 𝓝 a, 0 < hi q j :=
    ((continuous_apply j).continuousAt.comp hhi).eventually
      (eventually_gt_nhds (by simpa only [Function.comp_apply, hhi0] using hj))
  have hlos : ∀ᶠ q in 𝓝 a, lo q ∈ nonnegOrthant k := by
    filter_upwards [hloPos] with q hq
    exact coordinateBudgetRepair_nonnegative hsa.1.1 hq.le
  have hys : ∀ᶠ q in 𝓝 a, s q ∈ nonnegOrthant k := by
    filter_upwards [hs] with q hq
    have hx : s q ∈ walrasianDemand u q.1 q.2 := by rw [hq]; rfl
    exact hx.1.1
  have hhis : ∀ᶠ q in 𝓝 a, hi q ∈ nonnegOrthant k := by
    filter_upwards [hys, hhiPos] with q hq hpos
    exact coordinateBudgetRepair_nonnegative hq hpos.le
  apply optimalValue_hasFDerivAt_of_withinRepairs
    (convex_nonnegOrthant k) (uniqueDiffOn_nonnegOrthant k) hu hsa.1.1
    (v := fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2)
    (lo := lo) (y := s) (hi := hi) (indirectUtility_eq_of_mem hsa) hlo0 hlo
    (tendsto_nhdsWithin_iff.mpr ⟨by simpa only [hlo0] using hlo.continuousAt.tendsto, hlos⟩)
    (tendsto_nhdsWithin_iff.mpr ⟨hsc.tendsto, hys⟩)
    (tendsto_nhdsWithin_iff.mpr ⟨by simpa only [hhi0] using hhi.tendsto, hhis⟩)
    rfl hhi0 hdiff
  · filter_upwards [hdom, hloPos] with q hq hlq
    apply le_indirectUtility hu.continuousOn hq.1
    exact ⟨coordinateBudgetRepair_nonnegative hsa.1.1 hlq.le,
      (coordinateBudgetRepair_expenditure q.2 (s a) j (hq.1 j).ne').le⟩
  · filter_upwards [hs, hhiPos] with q hq hhq
    have hx : s q ∈ walrasianDemand u q.1 q.2 := by rw [hq]; rfl
    have hfeas : hi q ∈ budgetSet a.1 a.2 :=
      ⟨coordinateBudgetRepair_nonnegative hx.1.1 hhq.le,
        (coordinateBudgetRepair_expenditure a.2 (s q) j (ha.1 j).ne').le⟩
    have hupper := hsa.2 (hi q) hfeas
    rw [indirectUtility_eq_of_mem hx, indirectUtility_eq_of_mem hsa]
    linarith

end Kreps.ClassicDemandTheory
