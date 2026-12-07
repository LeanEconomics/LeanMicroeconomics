/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Aggregation.ClassicalDemand.RelationsBasic
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Gorman indirect utility implies common affine demand

Kreps I, Problem 13.2(b), p. 327. The hypothesis is a local equality for the
actual indirect utility defined by the consumer problem. Roy identity is proved
from local optimality along the cost of an observed optimal bundle, using the
existing consumer-choice definitions and budget-exhaustion theorem. It does not
assume strict convexity or smooth demand. Differentiable Gorman coefficients
then give the demand formula. Local nonsatiation and continuity imply that the
common income coefficient is strictly positive, so division is justified rather
than imposed as an extra assumption. Existence yields equality of the full
demand correspondence with the singleton affine bundle. The neighborhood
hypothesis preserves the source's open price-income-domain qualification.
-/

namespace Kreps.Aggregation
open ConsumerChoice ClassicalDemand Preference

/-- Roy identity follows from a local minimum along the cost of the observed optimal bundle.
Neither strict convexity nor differentiability of demand is assumed. -/
theorem roy_from_actual_indirect {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {p : Fin k → ℝ} {w : ℝ} (hp : StrictlyPositive p)
    {x : Fin k → ℝ} (hx : x ∈ walrasianDemand u p w)
    {D : ((Fin k → ℝ) × ℝ) →L[ℝ] ℝ}
    (hD : HasFDerivAt (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) D (p, w)) :
    ∀ l, D (Pi.single l 1, 0) + D (0, 1) * x l = 0 := by
  have hb : p ⬝ᵥ x = w := proposition_3_D_2_ii (representsOn_utilityPref _ u) hl hx
  have hdot : HasFDerivAt (fun q : Fin k → ℝ => q ⬝ᵥ x) (dualityDotCLM x) p := by
    convert (dualityDotCLM x).hasFDerivAt using 1
    funext q
    exact (dualityDotCLM_apply x q).trans (dotProduct_comm x q) |>.symm
  have hdpath := (hasFDerivAt_id p).prodMk hdot
  have hd := hD
  rw [← hb] at hd
  have hc := hd.comp p hdpath
  have hm : IsLocalMin (fun q : Fin k → ℝ => indirectUtility u q (q ⬝ᵥ x)) p := by
    filter_upwards [relations_eventually_strictlyPositive hp] with q hq
    rw [hb, indirectUtility_eq_of_mem hx]
    exact le_indirectUtility hu hq ⟨hx.1.1, le_rfl⟩
  have hz := hm.hasFDerivAt_eq_zero hc
  intro l
  have hv := congrArg (fun f : (Fin k → ℝ) →L[ℝ] ℝ => f (Pi.single l 1)) hz
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, dualityDotCLM_apply, dotProduct_single, mul_one,
    zero_apply] at hv
  have he : ((Pi.single l 1 : Fin k → ℝ), x l) =
      (Pi.single l 1, 0) + x l • ((0 : Fin k → ℝ), (1 : ℝ)) := by ext <;> simp
  rw [he, map_add, map_smul, smul_eq_mul] at hv
  linarith

/-- The joint price-income derivative dictated by the Gorman indirect-utility formula. -/
noncomputable def gormanValueDerivative {k : ℕ} (p : Fin k → ℝ) (w : ℝ)
    (B : (Fin k → ℝ) → ℝ) (DA DB : (Fin k → ℝ) →L[ℝ] ℝ) :
    ((Fin k → ℝ) × ℝ) →L[ℝ] ℝ :=
  DA.comp (ContinuousLinearMap.fst ℝ (Fin k → ℝ) ℝ) +
    w • DB.comp (ContinuousLinearMap.fst ℝ (Fin k → ℝ) ℝ) +
    B p • ContinuousLinearMap.snd ℝ (Fin k → ℝ) ℝ

/-- Differentiating the Gorman formula gives its actual joint Frechet derivative. -/
theorem gormanValue_hasFDerivAt {k : ℕ} {A B : (Fin k → ℝ) → ℝ}
    {p : Fin k → ℝ} (w : ℝ) {DA DB : (Fin k → ℝ) →L[ℝ] ℝ}
    (hA : HasFDerivAt A DA p) (hB : HasFDerivAt B DB p) :
    HasFDerivAt (fun q : (Fin k → ℝ) × ℝ => A q.1 + B q.1 * q.2)
      (gormanValueDerivative p w B DA DB) (p, w) := by
  have ha := hA.comp (p, w) (hasFDerivAt_fst (𝕜 := ℝ) (p := (p, w)))
  have hb := hB.comp (p, w) (hasFDerivAt_fst (𝕜 := ℝ) (p := (p, w)))
  simpa only [gormanValueDerivative, add_assoc, add_comm, add_left_comm,
    Function.comp_apply] using
    ha.fun_add (hb.fun_mul (hasFDerivAt_snd (𝕜 := ℝ) (p := (p, w))))

/-- Roy identity turns a locally Gorman actual indirect value into the common-affine demand
formula. -/
theorem gorman_demand_affine {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {p : Fin k → ℝ} {w : ℝ} (hp : StrictlyPositive p)
    {x : Fin k → ℝ} (hx : x ∈ walrasianDemand u p w)
    {A B : (Fin k → ℝ) → ℝ} {DA DB : (Fin k → ℝ) →L[ℝ] ℝ}
    (hA : HasFDerivAt A DA p) (hB : HasFDerivAt B DB p) (hb : B p ≠ 0)
    (hform : (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) =ᶠ[nhds (p, w)]
      fun q => A q.1 + B q.1 * q.2) :
    ∀ l, x l = -(DA (Pi.single l 1) / B p) + w * -(DB (Pi.single l 1) / B p) := by
  have hd := (gormanValue_hasFDerivAt w hA hB).congr_of_eventuallyEq hform
  have hr := roy_from_actual_indirect hu hl hp hx hd
  intro l
  have he := hr l
  simp [gormanValueDerivative] at he
  field_simp
  nlinarith

/-- Actual indirect utility is strictly increasing in nonnegative income, so a locally Gorman
income coefficient is positive. -/
theorem gorman_income_coefficient_pos {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {p : Fin k → ℝ} {w : ℝ} (hp : StrictlyPositive p) (hw : 0 ≤ w)
    {A B : (Fin k → ℝ) → ℝ}
    (hform : (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) =ᶠ[nhds (p, w)]
      fun q => A q.1 + B q.1 * q.2) : 0 < B p := by
  have hc : Continuous (fun y : ℝ => (p, y)) := by fun_prop
  have he := (hc.tendsto w).eventually hform
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.mp he
  have ht : dist (w + ε / 2) w < ε := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    linarith
  have hv := proposition_3_D_3_ii_wealth (representsOn_utilityPref _ u) hu hl hp hw
    (show w < w + ε / 2 by linarith)
  have he0 := he.self_of_nhds
  have he1 := hnear ht
  dsimp only at he0 he1
  rw [he1, he0] at hv
  nlinarith

/-- Problem 13.2(b): locally Gorman actual indirect utilities imply singleton demand
correspondences with consumer-specific intercepts and a common slope. -/
theorem problem_13_2b {ι : Type*} {k : ℕ}
    {u : ι → (Fin k → ℝ) → ℝ}
    (hu : ∀ i, ContinuousOn (u i) (nonnegOrthant k))
    (hl : ∀ i, LocallyNonsatiated (nonnegOrthant k) (utilityPref (u i)))
    {A : ι → (Fin k → ℝ) → ℝ} {B : (Fin k → ℝ) → ℝ}
    {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {DA : ι → (Fin k → ℝ) →L[ℝ] ℝ} {DB : (Fin k → ℝ) →L[ℝ] ℝ}
    (hA : ∀ i, HasFDerivAt (A i) (DA i) p) (hB : HasFDerivAt B DB p)
    {U : ι → Set ℝ}
    (hform : ∀ i y, y ∈ U i →
      (fun q : (Fin k → ℝ) × ℝ => indirectUtility (u i) q.1 q.2) =ᶠ[nhds (p, y)]
        fun q => A i q.1 + B q.1 * q.2) :
    ∃ a : ι → Fin k → ℝ, ∃ b : Fin k → ℝ, ∀ i y, y ∈ U i → 0 ≤ y →
      walrasianDemand (u i) p y = {a i + y • b} := by
  refine ⟨fun i l => -(DA i (Pi.single l 1) / B p),
    fun l => -(DB (Pi.single l 1) / B p), ?_⟩
  intro i y hy hpos
  have hb := gorman_income_coefficient_pos (hu i) (hl i) hp hpos (hform i y hy)
  have hf : ∀ x ∈ walrasianDemand (u i) p y,
      x = (fun l => -(DA i (Pi.single l 1) / B p)) +
        y • (fun l => -(DB (Pi.single l 1) / B p)) := by
    intro x hx
    funext l
    exact gorman_demand_affine (hu i) (hl i) hp hx (hA i) hB hb.ne' (hform i y hy) l
  obtain ⟨x, hx⟩ := proposition_3_D_1 (hu i) hp hpos
  rw [Set.eq_singleton_iff_unique_mem]
  exact ⟨by rw [← hf x hx]; exact hx, hf⟩

end Kreps.Aggregation
