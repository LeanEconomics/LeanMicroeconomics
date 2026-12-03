/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.OneSidedConvergence

/-!
# Finite translations of one-sided extended expectations

Kreps I, Appendix 6, pp. 494–495. Uniform epsilon-optimal continuation choices
are compared by translating conditional utility by a finite constant. The identities
below retain an infinite expected utility on the unbounded side.
-/

namespace Kreps.DynamicChoice

open MeasureTheory
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
/-- Adding a nonnegative finite constant preserves a uniform lower bound. -/
theorem ereal_add_preserves_lower_bound {f : Ω → EReal} (K ε : ℝ≥0)
    (hb : ∀ ω, -((K : ℝ) : EReal) ≤ f ω) :
    ∀ ω, -((K : ℝ) : EReal) ≤ f ω + ((ε : ℝ) : EReal) := by
  intro ω
  apply (hb ω).trans
  have h := add_le_add (le_refl (f ω)) (EReal.coe_nonneg.mpr ε.coe_nonneg)
  simpa only [EReal.coe_zero, add_zero] using h

/-- Finite nonnegative increments commute with expectation for lower-bounded utility. -/
theorem extendedExpectation_add_lower (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → EReal} (hf : Measurable f) (K ε : ℝ≥0)
    (hb : ∀ ω, -((K : ℝ) : EReal) ≤ f ω) :
    extendedExpectation μ (fun ω => f ω + ((ε : ℝ) : EReal)) =
      extendedExpectation μ f + ((ε : ℝ) : EReal) := by
  have hn ω : 0 ≤ f ω + ((K : ℝ) : EReal) := by
    have h := add_le_add (hb ω) (le_refl ((K : ℝ) : EReal))
    simpa only [← EReal.coe_neg, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero] using h
  have he ω : (f ω + ((ε : ℝ) : EReal) + ((K : ℝ) : EReal)).toENNReal =
      (f ω + ((K : ℝ) : EReal)).toENNReal + (ε : ℝ≥0∞) := by
    rw [add_right_comm, EReal.toENNReal_add (hn ω) (EReal.coe_nonneg.mpr ε.coe_nonneg)]
    simp only [EReal.real_coe_toENNReal, ENNReal.ofReal_coe_nnreal]
  rw [extendedExpectation_lower_shift μ (f := fun ω => f ω + ((ε : ℝ) : EReal))
    (hf.add measurable_const) K
    (ereal_add_preserves_lower_bound K ε hb), extendedExpectation_lower_shift μ hf K hb]
  simp_rw [he]
  rw [lintegral_add_left (f := fun ω => (f ω + ((K : ℝ) : EReal)).toENNReal)
    (EReal.continuous_toENNReal.measurable.comp (hf.add measurable_const)), lintegral_const,
    measure_univ, mul_one, EReal.coe_ennreal_add, EReal.coe_nnreal_eq_coe_real]
  simp only [sub_eq_add_neg, add_comm, add_left_comm]

/-- Finite nonnegative deductions commute with expectation for upper-bounded utility. -/
theorem extendedExpectation_sub_upper (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → EReal} (hf : Measurable f) (K ε : ℝ≥0)
    (hb : ∀ ω, f ω ≤ ((K : ℝ) : EReal)) :
    extendedExpectation μ (fun ω => f ω - ((ε : ℝ) : EReal)) =
      extendedExpectation μ f - ((ε : ℝ) : EReal) := by
  have hl ω := EReal.neg_le_neg_iff.mpr (hb ω)
  have he : (fun ω => f ω - ((ε : ℝ) : EReal)) =
      fun ω => -(-f ω + ((ε : ℝ) : EReal)) := by
    funext ω
    rw [EReal.neg_add (Or.inr (by simp)) (Or.inr (by simp)), neg_neg, sub_eq_add_neg]
  rw [he, extendedExpectation_neg μ (quasiIntegrable_of_lower_bound μ K
    (ereal_add_preserves_lower_bound K ε hl)),
    extendedExpectation_add_lower μ (f := fun ω => -f ω) hf.neg K ε hl,
    extendedExpectation_neg μ (quasiIntegrable_of_upper_bound μ K hb)]
  rw [EReal.neg_add (Or.inr (by simp)) (Or.inr (by simp)), neg_neg, sub_eq_add_neg]

end Kreps.DynamicChoice
