/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.DiscountedValueIteration

/-!
# Consistency of bounded and extended signed utility

Kreps I, Appendix 6, pp. 502–503 and 519–521. Bounded discounted utility is absolutely
summable and integrable. Its real value and expectation agree with the general signed
extended-real definitions used for one-sided convergence.
-/

namespace Kreps.DynamicChoice

open MeasureTheory Filter
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The extended expectation agrees with the Bochner integral whenever the latter is integrable. -/
theorem extendedExpectation_coe_integral {μ : Measure Ω} {f : Ω → ℝ} (hf : Integrable f μ) :
    extendedExpectation μ (fun ω => (f ω : EReal)) = ((∫ ω, f ω ∂μ : ℝ) : EReal) := by
  have hp : (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) ≠ ∞ := by
    have h := (lintegral_ofReal_ne_top_iff_integrable hf.pos_part.aestronglyMeasurable
      (ae_of_all μ (fun ω => le_max_right (f ω) 0))).mpr hf.pos_part
    simpa using h
  have hn : (∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ) ≠ ∞ := by
    have h := (lintegral_ofReal_ne_top_iff_integrable hf.neg_part.aestronglyMeasurable
      (ae_of_all μ (fun ω => le_max_right (-f ω) 0))).mpr hf.neg_part
    simpa using h
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, EReal.coe_sub,
    EReal.coe_ennreal_toReal hp, EReal.coe_ennreal_toReal hn]
  simp [extendedExpectation, ← EReal.coe_neg]

omit [MeasurableSpace Ω] in
/-- Absolute summability identifies general signed path utility with the real series sum. -/
theorem signedTotalReward_eq_coe_tsum (r : ℕ → Ω → ℝ) (ω : Ω)
    (hs : Summable (fun n => r n ω)) :
    signedTotalReward r ω = ((∑' n, r n ω : ℝ) : EReal) := by
  have hfin : totalReward (positiveReward r) ω ≠ ∞ := hs.tsum_ofReal_ne_top
  have he := signed_reward_path_converges r ω (Or.inl hfin)
  have hr := continuous_coe_real_ereal.tendsto (∑' n, r n ω) |>.comp hs.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique he hr

omit [MeasurableSpace Ω] in
/-- Uniform boundedness makes the extended and real discounted path utilities identical. -/
theorem signedDiscountedTotal_eq_real {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (r : ℕ → Ω → ℝ) (hr : ∀ n ω, ‖r n ω‖ ≤ M) (ω : Ω) :
    signedTotalReward (fun n ω => δ ^ n * r n ω) ω = (discountedTotal δ r ω : EReal) :=
  signedTotalReward_eq_coe_tsum _ ω (discountedReward_summable hδ hδ' r hr ω)

/-- Infinite expected discounted values use the same semantics in the real and extended theories. -/
theorem signedDiscountedExpectation_eq_real (μ : Measure Ω) [IsProbabilityMeasure μ]
    {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) {r : ℕ → Ω → ℝ}
    (hr : ∀ n, Measurable (r n)) (hbound : ∀ n ω, ‖r n ω‖ ≤ M) :
    extendedExpectation μ (signedTotalReward (fun n ω => δ ^ n * r n ω)) =
      ((∫ ω, discountedTotal δ r ω ∂μ : ℝ) : EReal) := by
  have he : signedTotalReward (fun n ω => δ ^ n * r n ω) =
      fun ω => (discountedTotal δ r ω : EReal) :=
    funext (signedDiscountedTotal_eq_real hδ hδ' r hbound)
  rw [he]
  exact extendedExpectation_coe_integral (discountedTotal_integrable μ hδ hδ' hr hbound)

/-- Finite expected discounted values also agree exactly with their extended counterparts. -/
theorem signedDiscountedTruncationExpectation_eq_real (μ : Measure Ω) [IsProbabilityMeasure μ]
    {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) {r : ℕ → Ω → ℝ}
    (hr : ∀ n, Measurable (r n)) (hbound : ∀ n ω, ‖r n ω‖ ≤ M) (N : ℕ) :
    extendedExpectation μ (signedTruncatedReward (fun n ω => δ ^ n * r n ω) N) =
      ((∫ ω, discountedTruncation δ r N ω ∂μ : ℝ) : EReal) :=
  extendedExpectation_coe_integral (discountedTruncation_integrable μ hδ hδ' hr hbound N)

end Kreps.DynamicChoice
