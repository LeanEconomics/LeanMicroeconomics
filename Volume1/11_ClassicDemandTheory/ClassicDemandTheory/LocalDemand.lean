/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.NonconvexEnvelope

/-!
# Local demand identities without a global convexity assumption

Kreps I, Section 11.1 and Proposition 11.12, pp. 258–261 and 280–281.
Local single-valuedness is stated as equality of the complete demand correspondence
with the singleton containing the selected bundle. These statements require neither
global uniqueness nor convexity of preferences. The derivative of expenditure follows
from the nonconvex compact-envelope theorem.
-/

namespace Kreps.ClassicDemandTheory

open ClassicalDemand ConsumerChoice Filter Topology

variable {k : ℕ}

/-- A unique Hicksian bundle gives the derivative of expenditure, without convexity. -/
theorem expenditure_derivative_of_singleton {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {v : ℝ} {x : Fin k → ℝ} (hx : hicksianDemand u p v = {x}) :
    HasFDerivAt (fun q => expenditure u q v) (dualityDotCLM x) p :=
  vcost_shephard (isClosed_empConstraintSet hu v) (fun _ hz => hz.1) hp hx

/-- **Section 11.1:** Roy's identity in a form valid even at zero marginal utility of income.
The ratio form follows when that marginal utility is nonzero (p. 263). -/
theorem roys_identity_local {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {p : Fin k → ℝ} {y : ℝ} (hpy : PWDomain p y) {x : Fin k → ℝ}
    (hx : walrasianDemand u p y = {x})
    {Dv : ((Fin k → ℝ) × ℝ) →L[ℝ] ℝ}
    (hDv : HasFDerivAt (fun z : (Fin k → ℝ) × ℝ => indirectUtility u z.1 z.2) Dv (p, y)) :
    (∀ i, Dv (Pi.single i 1, 0) + Dv (0, 1) * x i = 0) ∧
      (Dv (0, 1) ≠ 0 → ∀ i, x i = -(Dv (Pi.single i 1, 0) / Dv (0, 1))) := by
  have hr := representsOn_utilityPref (nonnegOrthant k) u
  have hxm : x ∈ walrasianDemand u p y := by rw [hx]; rfl
  set v := indirectUtility u p y with hv
  have hv0 : u 0 < v := relations_indirectUtility_gt_zero hr hu hl hpy.1 hpy.2
  have hne : ∃ z ∈ nonnegOrthant k, v ≤ u z :=
    ⟨x, hxm.1.1, (indirectUtility_eq_of_mem hxm).le⟩
  have hhs : hicksianDemand u p v = {x} := by
    rw [← equation_3_E_4_right hr hu hl hpy.1 hpy.2.le]
    exact hx
  have he := expenditure_derivative_of_singleton hu hpy.1 hhs
  have heq : expenditure u p v = y := equation_3_E_1_left hr hu hl hpy.1 hpy.2.le
  have hpair := (hasFDerivAt_id p).prodMk he
  have hd' : HasFDerivAt (fun z : (Fin k → ℝ) × ℝ => indirectUtility u z.1 z.2)
      Dv (p, expenditure u p v) := by rw [heq]; exact hDv
  have hchain := hd'.comp p hpair
  have hconst : (fun q => indirectUtility u q (expenditure u q v)) =ᶠ[𝓝 p] fun _ => v := by
    filter_upwards [relations_eventually_strictlyPositive hpy.1] with q hq
    exact equation_3_E_1_right hu hq hv0 hne
  have hz : HasFDerivAt (fun q => indirectUtility u q (expenditure u q v)) 0 p :=
    (hasFDerivAt_const (𝕜 := ℝ) v p).congr_of_eventuallyEq hconst
  have hzero := hchain.unique hz
  have hcross : ∀ i, Dv (Pi.single i 1, 0) + Dv (0, 1) * x i = 0 := by
    intro i
    have h := congrArg (fun f : (Fin k → ℝ) →L[ℝ] ℝ => f (Pi.single i 1)) hzero
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, dualityDotCLM_apply, dotProduct_single, mul_one,
      zero_apply] at h
    have hsplit : ((Pi.single i 1 : Fin k → ℝ), x i) =
        (Pi.single i 1, 0) + x i • ((0 : Fin k → ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul] at h
    linarith
  refine ⟨hcross, fun hn i => ?_⟩
  have h := hcross i
  field_simp
  linarith

/-- **Section 11.1:** the Slutsky equation under local uniqueness of both demand functions. -/
theorem slutsky_equation_local {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {p : Fin k → ℝ} {y : ℝ} (hpy : PWDomain p y)
    {d : DemandFunction k} {h : (Fin k → ℝ) → (Fin k → ℝ)}
    (hd : ∀ᶠ z : (Fin k → ℝ) × ℝ in 𝓝 (p, y), walrasianDemand u z.1 z.2 = {d z.1 z.2})
    (hh : ∀ᶠ q in 𝓝 p, hicksianDemand u q (indirectUtility u p y) = {h q})
    {D : ((Fin k → ℝ) × ℝ) →L[ℝ] (Fin k → ℝ)}
    (hD : HasFDerivAt (Function.uncurry d) D (p, y)) :
    HasFDerivAt h
      (D.comp ((ContinuousLinearMap.id ℝ (Fin k → ℝ)).prod (dualityDotCLM (d p y)))) p := by
  have hr := representsOn_utilityPref (nonnegOrthant k) u
  set v := indirectUtility u p y with hv
  have hd0 := hd.self_of_nhds
  have hdp : d p y ∈ walrasianDemand u p y := by rw [hd0]; rfl
  have hv0 : u 0 < v := relations_indirectUtility_gt_zero hr hu hl hpy.1 hpy.2
  have hne : ∃ z ∈ nonnegOrthant k, v ≤ u z :=
    ⟨d p y, hdp.1.1, (indirectUtility_eq_of_mem hdp).le⟩
  have hhs : hicksianDemand u p v = {d p y} := by
    rw [← equation_3_E_4_right hr hu hl hpy.1 hpy.2.le]
    exact hd0
  have he := expenditure_derivative_of_singleton hu hpy.1 hhs
  have heq : expenditure u p v = y := equation_3_E_1_left hr hu hl hpy.1 hpy.2.le
  have hpair := (hasFDerivAt_id p).prodMk he
  have hd' : HasFDerivAt (Function.uncurry d) D (p, expenditure u p v) := by
    rw [heq]
    exact hD
  have hchain := hd'.comp p hpair
  apply hchain.congr_of_eventuallyEq
  have ht : Tendsto (fun q => (q, expenditure u q v)) (𝓝 p) (𝓝 (p, y)) := by
    rw [← heq]
    exact hpair.continuousAt.tendsto
  filter_upwards [ht.eventually hd, hh, relations_eventually_strictlyPositive hpy.1]
    with q hdq hhq hq
  have hid := equation_3_E_4_left hr hu hl hq hv0 hne
  rw [hdq, hhq] at hid
  exact Set.singleton_injective hid

end Kreps.ClassicDemandTheory
