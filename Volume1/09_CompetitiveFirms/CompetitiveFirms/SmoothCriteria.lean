/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CompetitiveFirms.CandidateProfit
import CompetitiveFirms.ProfitEnvelope
import Mathlib.Analysis.Convex.Deriv

/-!
# Differentiable profit and supply criteria

Kreps, Section 9.8, especially p. 222. A twice differentiable profit candidate is
rationalizable exactly when it is homogeneous of degree one and its Hessian is
positive semidefinite. A differentiable supply candidate is rationalizable exactly
when it is homogeneous of degree zero with symmetric positive semidefinite Jacobian.

The converse constructs the closed convex free-disposal technology, proves recession,
and establishes actual singleton supply. Convexity is derived along line segments;
neither rationalization nor convexity is assumed in the sufficient criteria.
-/

namespace Kreps.CompetitiveFirms
open ConsumerChoice ClassicalDemand Filter Topology

/-- A positive semidefinite derivative of the gradient gives convexity on any convex domain. -/
theorem convex_of_gradient_derivative_nonnegative {k : ℕ} {S : Set (Fin k → ℝ)}
    (hS : Convex ℝ S) {f : (Fin k → ℝ) → ℝ} {g : (Fin k → ℝ) → Fin k → ℝ}
    {D : (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)}
    (hf : ∀ p ∈ S, HasFDerivAt f (dualityDotCLM (g p)) p)
    (hg : ∀ p ∈ S, HasFDerivAt g (D p) p)
    (hD : ∀ p ∈ S, ∀ v, 0 ≤ v ⬝ᵥ D p v) : ConvexOn ℝ S f := by
  refine ⟨hS, ?_⟩
  intro x hx y hy a b ha hb hab
  let v := y - x
  let l := fun t : ℝ => x + t • v
  have hl : ∀ t ∈ Set.Icc (0 : ℝ) 1, l t ∈ S := by
    intro t ht
    have h := hS hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring : 1 - t + t = 1)
    convert h using 1
    dsimp [l, v]
    module
  have hld : ∀ t, HasDerivAt l v t := fun t => by
    simpa [l] using ((hasDerivAt_id t).smul_const v).const_add x
  have hfd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t => f (l t)) (g (l t) ⬝ᵥ v) t := by
    intro t ht
    simpa only [Function.comp_def, dualityDotCLM_apply] using
      (hf _ (hl t ht)).comp_hasDerivAt t (hld t)
  have hgd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t => g (l t) ⬝ᵥ v) (v ⬝ᵥ D (l t) v) t := by
    intro t ht
    have h := (dualityDotCLM v).hasFDerivAt.comp_hasDerivAt t
      ((hg _ (hl t ht)).comp_hasDerivAt t (hld t))
    simpa only [Function.comp_def, dualityDotCLM_apply, dotProduct_comm] using h
  have hc : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t => f (l t)) := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f' := fun t => g (l t) ⬝ᵥ v)
      (f'' := fun t => v ⬝ᵥ D (l t) v) (convex_Icc 0 1)
    · exact fun t ht => (hfd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hfd t (interior_subset ht)).hasDerivWithinAt
    · exact fun t ht => (hgd t (interior_subset ht)).hasDerivWithinAt
    · exact fun t ht => hD _ (hl t (interior_subset ht)) v
  have h := hc.2 (by simp : (0 : ℝ) ∈ Set.Icc 0 1)
    (by simp : (1 : ℝ) ∈ Set.Icc 0 1) ha hb hab
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h
  have h0 : l 0 = x := by simp [l]
  have h1 : l 1 = y := by dsimp [l, v]; module
  have hb' : l b = a • x + b • y := by
    rw [show a = 1 - b by linarith]
    dsimp [l, v]
    module
  simpa only [h0, h1, hb', smul_eq_mul] using h

/-- Euler identity for a differentiable degree-zero supply candidate on positive prices. -/
theorem homogeneous_zero_derivative {k : ℕ} {z : (Fin k → ℝ) → Fin k → ℝ}
    (hh : ∀ p, StrictlyPositive p → ∀ a : ℝ, 0 < a → z (a • p) = z p)
    {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {D : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)} (hD : HasFDerivAt z D p) : D p = 0 := by
  have hl : HasDerivAt (fun t : ℝ => t • p) p 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const p
  have hD' : HasFDerivAt z D ((1 : ℝ) • p) := by simpa using hD
  have hd := hD'.comp_hasDerivAt (1 : ℝ) hl
  have he : (fun t : ℝ => z (t • p)) =ᶠ[𝓝 1] fun _ => z p := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact hh p hp t ht
  exact (hd.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const _ _)

/-- A symmetric Jacobian defines a symmetric bilinear form. -/
theorem symmetric_jacobian_dot {k : ℕ} (D : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ))
    (hs : ∀ i j, jacobian D i j = jacobian D j i) (v w : Fin k → ℝ) :
    v ⬝ᵥ D w = w ⬝ᵥ D v := by
  have ht : (jacobian D).transpose = jacobian D := Matrix.ext fun i j => hs j i
  rw [← jacobian_mulVec, ← jacobian_mulVec]
  conv_lhs => rw [← ht]
  exact Matrix.dotProduct_transpose_mulVec _ _ _

/-- Symmetry and the Euler identity make candidate supply the gradient of its implicit profit. -/
theorem candidate_supply_profit_derivative {k : ℕ} {z : (Fin k → ℝ) → Fin k → ℝ}
    {p : Fin k → ℝ} {D : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)}
    (hd : HasFDerivAt z D p) (he : D p = 0)
    (hs : ∀ i j, jacobian D i j = jacobian D j i) :
    HasFDerivAt (fun q => q ⬝ᵥ z q) (dualityDotCLM (z p)) p := by
  have hd' : HasFDerivAt (fun q => ∑ i, q i * z q i)
      (∑ i, (p i • ((ContinuousLinearMap.proj i).comp D) +
        z p i • ContinuousLinearMap.proj i)) p := by
    apply HasFDerivAt.fun_sum
    intro i _
    have hz : HasFDerivAt (fun q => z q i) ((ContinuousLinearMap.proj i).comp D) p := by
      simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
        ((ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp p hd)
    exact (hasFDerivAt_apply i p).mul hz
  have heq : (∑ i, (p i • ((ContinuousLinearMap.proj i).comp D) +
        z p i • ContinuousLinearMap.proj i)) = dualityDotCLM (z p) := by
    ext v
    simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_add_distrib,
      dualityDotCLM_apply]
    change p ⬝ᵥ D v + z p ⬝ᵥ v = z p ⬝ᵥ v
    rw [symmetric_jacobian_dot D hs p v, he, dotProduct_zero, zero_add]
  exact heq ▸ hd'

/-- A nonnegative Hessian implies convexity of the twice differentiable profit candidate. -/
theorem profit_hessian_convex {k : ℕ} {π : (Fin k → ℝ) → ℝ}
    (hf : ∀ p, StrictlyPositive p → DifferentiableAt ℝ π p)
    (hg : ∀ p, StrictlyPositive p →
      DifferentiableAt ℝ (fun q => gradientVec (fderiv ℝ π q)) p)
    (hH : ∀ p, StrictlyPositive p → PosSemidefMWG (hessianMatrix π p)) :
    ConvexOn ℝ (posPrices k) π := by
  apply convex_of_gradient_derivative_nonnegative (g := fun q => gradientVec (fderiv ℝ π q))
    (D := fun q => fderiv ℝ (fun q => gradientVec (fderiv ℝ π q)) q)
    (exp_convex_strictlyPositive k)
  · intro p hp
    rw [dualityDotCLM_gradientVec]
    exact (hf p hp).hasFDerivAt
  · exact fun p hp => (hg p hp).hasFDerivAt
  · intro p hp v
    simpa only [PosSemidefMWG, hessianMatrix, jacobian_mulVec] using hH p hp v

/-- Page 222: the Hessian and homogeneity criteria construct an attained finite profit function. -/
theorem smooth_profit_criterion {k : ℕ} {π : (Fin k → ℝ) → ℝ}
    (hh : HD1OnPos π)
    (hf : ∀ p, StrictlyPositive p → DifferentiableAt ℝ π p)
    (hg : ∀ p, StrictlyPositive p →
      DifferentiableAt ℝ (fun q => gradientVec (fderiv ℝ π q)) p)
    (hH : ∀ p, StrictlyPositive p → PosSemidefMWG (hessianMatrix π p)) :
    IsClosed (RecoveredTechnology π) ∧ Convex ℝ (RecoveredTechnology π) ∧
      FreeDisposal (RecoveredTechnology π) ∧ RecessionProperty (RecoveredTechnology π) ∧
      ∀ p : Fin k → ℝ, StrictlyPositive p →
        (supply (RecoveredTechnology π) p).Nonempty ∧
          profitFn (RecoveredTechnology π) p = (π p : EReal) :=
  proposition_9_14 (profit_hessian_convex hf hg hH) hh

/-- Page 222: homogeneous symmetric positive semidefinite supply is the unique supply of a firm. -/
theorem smooth_supply_criterion {k : ℕ} {z : (Fin k → ℝ) → Fin k → ℝ}
    (hh : ∀ p, StrictlyPositive p → ∀ a : ℝ, 0 < a → z (a • p) = z p)
    (hd : ∀ p, StrictlyPositive p → DifferentiableAt ℝ z p)
    (hs : ∀ p, StrictlyPositive p → ∀ i j,
      jacobian (fderiv ℝ z p) i j = jacobian (fderiv ℝ z p) j i)
    (hD : ∀ p, StrictlyPositive p → PosSemidefMWG (jacobian (fderiv ℝ z p))) :
    ∃ Z : Set (Fin k → ℝ), IsClosed Z ∧ Convex ℝ Z ∧ FreeDisposal Z ∧
      RecessionProperty Z ∧ ∀ p, StrictlyPositive p →
        supply Z p = {z p} ∧ profitFn Z p = ((p ⬝ᵥ z p : ℝ) : EReal) := by
  let π := fun p => p ⬝ᵥ z p
  have hder : ∀ p, StrictlyPositive p → HasFDerivAt π (dualityDotCLM (z p)) p := by
    intro p hp
    exact candidate_supply_profit_derivative (hd p hp).hasFDerivAt
      (homogeneous_zero_derivative hh hp (hd p hp).hasFDerivAt) (hs p hp)
  have hconv : ConvexOn ℝ (posPrices k) π := by
    apply convex_of_gradient_derivative_nonnegative (exp_convex_strictlyPositive k)
      hder (fun p hp => (hd p hp).hasFDerivAt)
    intro p hp v
    simpa only [jacobian_mulVec] using hD p hp v
  have hhom : HD1OnPos π := by
    intro p hp a ha
    simp only [π, hh p hp a ha, smul_dotProduct, smul_eq_mul]
  have htech := proposition_9_14 hconv hhom
  refine ⟨RecoveredTechnology π, htech.1, htech.2.1, htech.2.2.1, htech.2.2.2.1, ?_⟩
  intro p hp
  have hz : z p ∈ supply (RecoveredTechnology π) p := by
    have hsupport : ∀ q, StrictlyPositive q → π p + z p ⬝ᵥ (q - p) ≤ π q := by
      intro q hq
      have h := integ_concave_le_tangent hconv.neg hp hq (hder p hp).neg
      simp only [Pi.neg_apply, neg_apply, dualityDotCLM_apply] at h
      linarith
    obtain ⟨he, hmem⟩ := homogeneous_subgradient_linear hhom hp hsupport
    exact ⟨hmem, fun w hw => (hw ⟨p, hp⟩).trans_eq he.symm⟩
  have heq : ∀ᶠ q in 𝓝 p, profit (RecoveredTechnology π) q = π q := by
    filter_upwards [(relations_isOpen_strictlyPositive k).mem_nhds hp] with q hq
    obtain ⟨w, hw, hval⟩ := recoveredTechnology_attainment hconv hhom hq
    exact (profit_eq_of_mem_supply hw).trans hval
  have hdπ : DifferentiableAt ℝ (profit (RecoveredTechnology π)) p :=
    (hder p hp).differentiableAt.congr_of_eventuallyEq heq
  obtain ⟨w, hw, _⟩ := proposition_9_21 htech.1 ⟨z p, hz.1⟩
    (finitePositiveProfit_eventually
      (finitePositiveProfit_of_recession htech.2.2.2.1) hp) hdπ
  have hzw : z p = w := by simpa only [hw, Set.mem_singleton_iff] using hz
  exact ⟨hzw ▸ hw, (htech.2.2.2.2 p hp).2⟩

/-- Actual differentiable singleton supply satisfies all three practical criteria. -/
theorem smooth_supply_necessary {k : ℕ} {Z : Set (Fin k → ℝ)}
    {z : (Fin k → ℝ) → Fin k → ℝ}
    (hz : ∀ p, StrictlyPositive p → supply Z p = {z p})
    (hd : ∀ p, StrictlyPositive p → DifferentiableAt ℝ z p) :
    (∀ p, StrictlyPositive p → ∀ a : ℝ, 0 < a → z (a • p) = z p) ∧
      ∀ p, StrictlyPositive p →
        (∀ i j, jacobian (fderiv ℝ z p) i j = jacobian (fderiv ℝ z p) j i) ∧
        PosSemidefMWG (jacobian (fderiv ℝ z p)) := by
  constructor
  · intro p hp a ha
    have hpa : StrictlyPositive (a • p) := fun i => mul_pos ha (hp i)
    apply Set.singleton_injective
    rw [← hz _ hpa, proposition_5_C_1_iv Z p ha, hz p hp]
  · intro p hp
    have hsel : ∀ᶠ q in 𝓝 p, z q ∈ supply Z q := by
      filter_upwards [(relations_isOpen_strictlyPositive k).mem_nhds hp] with q hq
      rw [hz q hq]
      rfl
    exact ⟨proposition_5_C_1_vii_symm hsel (hd p hp).hasFDerivAt,
      proposition_5_C_1_vii_psd hsel (hd p hp).hasFDerivAt⟩

/-- The exact differentiable supply rationalization criterion, including the constructed
technology. -/
theorem smooth_supply_iff {k : ℕ} {z : (Fin k → ℝ) → Fin k → ℝ}
    (hd : ∀ p, StrictlyPositive p → DifferentiableAt ℝ z p) :
    (∃ Z : Set (Fin k → ℝ), IsClosed Z ∧ Convex ℝ Z ∧ FreeDisposal Z ∧
      RecessionProperty Z ∧ ∀ p, StrictlyPositive p → supply Z p = {z p}) ↔
    (∀ p, StrictlyPositive p → ∀ a : ℝ, 0 < a → z (a • p) = z p) ∧
      ∀ p, StrictlyPositive p →
        (∀ i j, jacobian (fderiv ℝ z p) i j = jacobian (fderiv ℝ z p) j i) ∧
        PosSemidefMWG (jacobian (fderiv ℝ z p)) := by
  constructor
  · rintro ⟨Z, _, _, _, _, hZ⟩
    exact smooth_supply_necessary hZ hd
  · rintro ⟨hh, hD⟩
    obtain ⟨Z, hc, hv, hf, hr, hz⟩ := smooth_supply_criterion hh hd
      (fun p hp => (hD p hp).1) (fun p hp => (hD p hp).2)
    exact ⟨Z, hc, hv, hf, hr, fun p hp => (hz p hp).1⟩

/-- An actual smooth finite profit function is degree-one homogeneous with nonnegative Hessian. -/
theorem smooth_profit_necessary {k : ℕ} {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    (hne : Z.Nonempty) {π : (Fin k → ℝ) → ℝ}
    (hπ : ∀ p, StrictlyPositive p → profitFn Z p = (π p : EReal))
    (hf : ∀ p, StrictlyPositive p → DifferentiableAt ℝ π p)
    (hg : ∀ p, StrictlyPositive p →
      DifferentiableAt ℝ (fun q => gradientVec (fderiv ℝ π q)) p) :
    HD1OnPos π ∧ ∀ p, StrictlyPositive p → PosSemidefMWG (hessianMatrix π p) := by
  have hfin : FinitePositiveProfit Z := by
    intro p hp
    apply profitFn_lt_top_iff.mp
    rw [hπ p hp]
    exact EReal.coe_lt_top _
  have hreal : ∀ p, StrictlyPositive p → profit Z p = π p := by
    intro p hp
    exact EReal.coe_eq_coe_iff.mp ((profitFn_eq_coe hne (hfin p hp)).symm.trans (hπ p hp))
  have heq : ∀ p, StrictlyPositive p → profit Z =ᶠ[𝓝 p] π := by
    intro p hp
    filter_upwards [(relations_isOpen_strictlyPositive k).mem_nhds hp] with q hq
    exact hreal q hq
  have hsingle : ∀ p, StrictlyPositive p →
      supply Z p = {gradientVec (fderiv ℝ π p)} := by
    intro p hp
    obtain ⟨w, hw, hder⟩ := proposition_9_21 hcl hne
      (finitePositiveProfit_eventually hfin hp)
      ((hf p hp).congr_of_eventuallyEq (heq p hp))
    have he : gradientVec (fderiv ℝ π p) = w := by
      rw [← (heq p hp).fderiv_eq, hder, gradientVec_dualityDotCLM]
    rw [hw, he]
  constructor
  · intro p hp a ha
    have hpa : StrictlyPositive (a • p) := fun i => mul_pos ha (hp i)
    have h := proposition_5_C_1_i Z p ha
    rw [hπ _ hpa, hπ p hp, ← EReal.coe_mul] at h
    exact EReal.coe_eq_coe_iff.mp h
  · intro p hp
    exact ((smooth_supply_necessary hsingle hg).2 p hp).2

/-- The exact twice differentiable profit criterion with explicit first and gradient
differentiability. -/
theorem smooth_profit_iff {k : ℕ} {π : (Fin k → ℝ) → ℝ}
    (hf : ∀ p, StrictlyPositive p → DifferentiableAt ℝ π p)
    (hg : ∀ p, StrictlyPositive p →
      DifferentiableAt ℝ (fun q => gradientVec (fderiv ℝ π q)) p) :
    (∃ Z : Set (Fin k → ℝ), IsClosed Z ∧ Z.Nonempty ∧ Convex ℝ Z ∧ FreeDisposal Z ∧
      RecessionProperty Z ∧ ∀ p, StrictlyPositive p → profitFn Z p = (π p : EReal)) ↔
    HD1OnPos π ∧ ∀ p, StrictlyPositive p → PosSemidefMWG (hessianMatrix π p) := by
  constructor
  · rintro ⟨Z, hc, hn, _, _, _, hZ⟩
    exact smooth_profit_necessary hc hn hZ hf hg
  · rintro ⟨hh, hH⟩
    have h := smooth_profit_criterion hh hf hg hH
    obtain ⟨z, hz⟩ := (h.2.2.2.2 (fun _ => 1) (fun _ => zero_lt_one)).1
    exact ⟨RecoveredTechnology π, h.1, ⟨z, hz.1⟩, h.2.1, h.2.2.1,
      h.2.2.2.1, fun p hp => (h.2.2.2.2 p hp).2⟩

end Kreps.CompetitiveFirms
