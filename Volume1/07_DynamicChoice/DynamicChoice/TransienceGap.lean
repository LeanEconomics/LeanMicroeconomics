/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.PolicyImprovement
import Mathlib.Probability.Distributions.Geometric
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# The missing envelope bound in the transience argument

Kreps I, Definition A6.9 and the proof of A6.10, pp. 517–518. This countable
history model has nonnegative utility, zero utility on a probability-one set, and
upper envelopes converging to zero there. Nevertheless every expected upper
envelope is positive infinity. Thus the proof's reverse monotone-convergence step
cannot follow from the printed transience hypotheses alone. This is a counterexample
to that analytic step, not a fully specified strategic counterexample to A6.10.
-/

namespace Kreps.DynamicChoice

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

/-- A terminal time and an outcome: false pays zero, true pays positive infinity. -/
noncomputable def envelopeGapUtility (ω : ℕ × Bool) : EReal := if ω.2 then ⊤ else 0

/-- A terminal outcome is observed strictly after its terminal time. -/
def envelopeGapHistory (t : ℕ) (ω : ℕ × Bool) : Option (ℕ × Bool) :=
  if ω.1 < t then some ω else none

/-- Observations in the countable counterexample have perfect recall. -/
theorem envelopeGapHistory_refines : HistoryRefines envelopeGapHistory := by
  intro s t hst ω η he
  by_cases hw : ω.1 < s
  · have hwt : ω.1 < t := hw.trans_le hst
    have heq : ω = η := by
      unfold envelopeGapHistory at he
      rw [ite_eq_left hwt] at he
      split_ifs at he with hηt
      exact Option.some.inj he
    rw [heq]
  · by_cases hη : η.1 < s
    · have hηt : η.1 < t := hη.trans_le hst
      have heq : η = ω := by
        unfold envelopeGapHistory at he
        rw [ite_eq_left hηt] at he
        split_ifs at he with hwt
        exact (Option.some.inj he).symm
      rw [← heq]
    · simp [envelopeGapHistory, hw, hη]

/-- The upper envelope is known utility after termination, and infinity beforehand. -/
theorem envelopeGap_upper (t : ℕ) (ω : ℕ × Bool) :
    upperHistoryEnvelope envelopeGapHistory envelopeGapUtility t ω =
      if ω.1 < t then envelopeGapUtility ω else ⊤ := by
  by_cases hw : ω.1 < t
  · rw [ite_eq_left hw]
    apply le_antisymm
    · apply iSup_le
      intro η
      apply iSup_le
      intro he
      have hη : η = ω := by
        unfold envelopeGapHistory at he
        rw [ite_eq_left hw] at he
        split_ifs at he with hη
        exact Option.some.inj he
      rw [hη]
    · exact utility_le_upperHistoryEnvelope _ _ _ _
  · rw [ite_eq_right hw]
    apply top_le_iff.mp
    apply le_iSup_of_le (t, true)
    have he : envelopeGapHistory t (t, true) = envelopeGapHistory t ω := by
      simp [envelopeGapHistory, hw]
    exact le_iSup_of_le he (by simp [envelopeGapUtility])

/-- The law assigns geometric terminal times to zero-payoff histories. -/
noncomputable def envelopeGapLaw : Measure (ℕ × Bool) :=
  (geometricMeasure ⟨1 / 2, by norm_num⟩).map (fun n => (n, false))

/-- The counterexample law is a probability law. -/
theorem envelopeGapLaw_probability : IsProbabilityMeasure envelopeGapLaw :=
  by unfold envelopeGapLaw; infer_instance

attribute [instance] envelopeGapLaw_probability

/-- Utility has a global lower bound, as allowed in the footnote on p. 517. -/
theorem envelopeGapUtility_nonneg (ω : ℕ × Bool) : 0 ≤ envelopeGapUtility ω := by
  simp only [envelopeGapUtility]
  split <;> simp

/-- On every history in the law's support the upper envelopes eventually equal zero. -/
theorem envelopeGap_upper_tendsto (m : ℕ) :
    Tendsto (fun n => upperHistoryEnvelope envelopeGapHistory envelopeGapUtility n (m, false))
      atTop (𝓝 (0 : EReal)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop m] with n hn
  simp [envelopeGap_upper, hn, envelopeGapUtility]

/-- The utility and convergence requirements hold almost surely, with upper bound zero. -/
theorem envelopeGap_full_probability :
    ∀ᵐ ω ∂envelopeGapLaw, envelopeGapUtility ω = 0 ∧
      Tendsto (fun n => upperHistoryEnvelope envelopeGapHistory envelopeGapUtility n ω)
        atTop (𝓝 (envelopeGapUtility ω)) := by
  rw [envelopeGapLaw, ae_map_iff (measurable_of_countable _).aemeasurable
    (Set.to_countable _).measurableSet]
  exact Eventually.of_forall fun m => by
    constructor
    · simp [envelopeGapUtility]
    · simpa only [envelopeGapUtility, Bool.false_eq_true, ite_eq_right, not_false_eq_true]
        using envelopeGap_upper_tendsto m

/-- Every expected upper envelope is infinite, despite almost-sure convergence to zero. -/
theorem envelopeGap_expectation (t : ℕ) :
    extendedExpectation envelopeGapLaw
      (upperHistoryEnvelope envelopeGapHistory envelopeGapUtility t) = ⊤ := by
  let μ := geometricMeasure (⟨1 / 2, by norm_num⟩ : unitInterval)
  have hp : μ {t} ≠ 0 := by
    have hhalf : (⟨1 / 2, by norm_num⟩ : unitInterval) ≠ 0 := by
      intro he
      have := congrArg Subtype.val he
      norm_num at this
    rw [geometricMeasure_singleton hhalf]
    positivity
  have hi : (∫⁻ m, (upperHistoryEnvelope envelopeGapHistory envelopeGapUtility t
      (m, false)).toENNReal ∂μ) = ∞ := by
    rw [lintegral_countable']
    apply top_le_iff.mp
    have h := ENNReal.le_tsum (f := fun m =>
      (upperHistoryEnvelope envelopeGapHistory envelopeGapUtility t (m, false)).toENNReal *
        μ {m}) t
    simpa [envelopeGap_upper, hp] using h
  have hn : ∀ m, (-upperHistoryEnvelope envelopeGapHistory envelopeGapUtility t
      (m, false)).toENNReal = 0 := by
    intro m
    rw [envelopeGap_upper]
    split <;> simp [envelopeGapUtility]
  unfold extendedExpectation envelopeGapLaw
  rw [lintegral_map (measurable_of_countable _) (measurable_of_countable _),
    lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  rw [hi]
  simp only [hn, lintegral_zero, EReal.coe_ennreal_top, EReal.coe_ennreal_zero, sub_zero]

/-- The actual expected utility is zero. -/
theorem envelopeGap_value : extendedExpectation envelopeGapLaw envelopeGapUtility = 0 := by
  calc
    _ = extendedExpectation envelopeGapLaw (fun _ => (0 : EReal)) :=
      extendedExpectation_congr_ae _ (envelopeGap_full_probability.mono fun _ h => h.1)
    _ = _ := by simpa using extendedExpectation_const envelopeGapLaw 0

/-- The convergence of upper-envelope expectations asserted in the proof is false here. -/
theorem envelopeGap_no_expectation_convergence :
    ¬ Tendsto (fun n => extendedExpectation envelopeGapLaw
      (upperHistoryEnvelope envelopeGapHistory envelopeGapUtility n)) atTop
        (𝓝 (extendedExpectation envelopeGapLaw envelopeGapUtility)) := by
  simp only [envelopeGap_expectation, envelopeGap_value]
  intro h
  have he : (⊤ : EReal) = 0 := tendsto_nhds_unique tendsto_const_nhds h
  exact EReal.top_ne_zero he

end Kreps.DynamicChoice
