/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.ExtendedExpectation
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# One-sided convergence of signed extended expectations

Kreps I, Proposition A6.7, pp. 500–502. Monotone convergence remains valid when
utility is bounded on only one side. The other side can have infinite expectation.
Shifting by a finite constant reduces the argument to nonnegative integration.
-/

namespace Kreps.DynamicChoice

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A finite lower bound permits nonnegative integration after translation. -/
theorem extendedExpectation_lower_shift (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → EReal} (hf : Measurable f) (K : ℝ≥0)
    (hb : ∀ ω, -((K : ℝ) : EReal) ≤ f ω) :
    extendedExpectation μ f =
      ((∫⁻ ω, (f ω + ((K : ℝ) : EReal)).toENNReal ∂μ) : EReal) - (K : ℝ) := by
  have hn : ∀ ω, 0 ≤ f ω + ((K : ℝ) : EReal) := by
    intro ω
    have h := add_le_add (hb ω) (le_refl ((K : ℝ) : EReal))
    simpa only [← EReal.coe_neg, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero] using h
  have he : f = fun ω =>
      ((f ω + ((K : ℝ) : EReal)).toENNReal : EReal) - ((K : ℝ≥0∞) : EReal) := by
    funext ω
    rw [EReal.coe_toENNReal (hn ω)]
    exact EReal.add_sub_cancel_right.symm
  calc
    _ = extendedExpectation μ (fun ω =>
        ((f ω + ((K : ℝ) : EReal)).toENNReal : EReal) - ((K : ℝ≥0∞) : EReal)) :=
      congrArg (extendedExpectation μ) he
    _ = _ := by
      rw [extendedExpectation_difference (f := fun ω =>
        (f ω + ((K : ℝ) : EReal)).toENNReal) (g := fun _ => (K : ℝ≥0∞))
        (EReal.continuous_toENNReal.measurable.comp (hf.add measurable_const))
        measurable_const (Or.inr (by simp))]
      simp only [lintegral_const, measure_univ, mul_one]
      congr 1

/-- Increasing utility with a common finite lower bound satisfies monotone convergence. -/
theorem extendedExpectation_tendsto_monotone (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : ℕ → Ω → EReal} {u : Ω → EReal}
    (hf : ∀ n, Measurable (f n)) (hu : Measurable u) (K : ℝ≥0)
    (hb : ∀ n ω, -((K : ℝ) : EReal) ≤ f n ω)
    (hbu : ∀ ω, -((K : ℝ) : EReal) ≤ u ω)
    (hm : ∀ ω, Monotone (fun n => f n ω))
    (ht : ∀ ω, Tendsto (fun n => f n ω) atTop (𝓝 (u ω))) :
    Tendsto (fun n => extendedExpectation μ (f n)) atTop
      (𝓝 (extendedExpectation μ u)) := by
  have hshift (ω : Ω) :
      Tendsto (fun n => f n ω + ((K : ℝ) : EReal)) atTop
        (𝓝 (u ω + ((K : ℝ) : EReal))) := by
    exact (EReal.continuousAt_add (p := (u ω, ((K : ℝ) : EReal))) (Or.inr (by simp))
      (Or.inr (by simp))).tendsto.comp
        (by rw [nhds_prod_eq]; exact (ht ω).prodMk tendsto_const_nhds)
  have hi := lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (EReal.continuous_toENNReal.measurable.comp
      ((hf n).add measurable_const)).aemeasurable)
    (Eventually.of_forall (fun ω i j hij =>
      EReal.toENNReal_le_toENNReal (add_le_add (hm ω hij) le_rfl)))
    (Eventually.of_forall (fun ω =>
      EReal.continuous_toENNReal.tendsto _ |>.comp (hshift ω))) (μ := μ)
  simp_rw [extendedExpectation_lower_shift μ (hf _) K (hb _)]
  rw [extendedExpectation_lower_shift μ hu K hbu]
  exact (EReal.continuousAt_add (p :=
    (((∫⁻ ω, (u ω + ((K : ℝ) : EReal)).toENNReal ∂μ) : EReal), -((K : ℝ) : EReal)))
    (Or.inr (by simp))
    (Or.inr (by simp))).tendsto.comp
      (by rw [nhds_prod_eq]
          exact (continuous_coe_ennreal_ereal.tendsto _ |>.comp hi).prodMk
            tendsto_const_nhds)

/-- A uniform finite lower bound guarantees quasi-integrability. -/
theorem quasiIntegrable_of_lower_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → EReal} (K : ℝ≥0) (hb : ∀ ω, -((K : ℝ) : EReal) ≤ f ω) :
    QuasiIntegrable μ f := by
  right
  apply ne_top_of_le_ne_top (ENNReal.coe_ne_top : (K : ℝ≥0∞) ≠ ∞)
  calc
    _ ≤ ∫⁻ _ : Ω, (K : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro ω
      have h := EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (hb ω))
      simpa only [neg_neg, EReal.real_coe_toENNReal, ENNReal.ofReal_coe_nnreal] using h
    _ = _ := by simp

/-- Negation commutes with every well-defined signed extended expectation. -/
theorem extendedExpectation_neg (μ : Measure Ω) {f : Ω → EReal}
    (hf : QuasiIntegrable μ f) :
    extendedExpectation μ (fun ω => -f ω) = -extendedExpectation μ f := by
  unfold extendedExpectation
  simp only [neg_neg]
  exact (ennreal_difference_neg hf).symm

/-- A uniform finite upper bound guarantees quasi-integrability. -/
theorem quasiIntegrable_of_upper_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → EReal} (K : ℝ≥0) (hb : ∀ ω, f ω ≤ ((K : ℝ) : EReal)) :
    QuasiIntegrable μ f := by
  left
  apply ne_top_of_le_ne_top (ENNReal.coe_ne_top : (K : ℝ≥0∞) ≠ ∞)
  calc
    _ ≤ ∫⁻ _ : Ω, (K : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro ω
      have h := EReal.toENNReal_le_toENNReal (hb ω)
      simpa only [EReal.real_coe_toENNReal, ENNReal.ofReal_coe_nnreal] using h
    _ = _ := by simp

/-- Order of payoffs passes to their signed extended expectations. -/
theorem extendedExpectation_mono (μ : Measure Ω) {f g : Ω → EReal}
    (h : ∀ ω, f ω ≤ g ω) : extendedExpectation μ f ≤ extendedExpectation μ g := by
  apply EReal.sub_le_sub
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (lintegral_mono fun ω => EReal.toENNReal_le_toENNReal (h ω))
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (lintegral_mono fun ω => EReal.toENNReal_le_toENNReal
        (EReal.neg_le_neg_iff.mpr (h ω)))

/-- The extended expectation of a finite constant equals that constant. -/
theorem extendedExpectation_const (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℝ) :
    extendedExpectation μ (fun _ => (c : EReal)) = c := by
  simp only [extendedExpectation, lintegral_const, measure_univ, mul_one,
    EReal.real_coe_toENNReal, ← EReal.coe_neg, EReal.coe_ennreal_ofReal]
  rw [← EReal.coe_sub]
  congr 1
  rcases le_total 0 c with h | h
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]

/-- Almost-sure payoff order suffices for comparison of extended expectations. -/
theorem extendedExpectation_mono_ae (μ : Measure Ω) {f g : Ω → EReal}
    (h : ∀ᵐ ω ∂μ, f ω ≤ g ω) : extendedExpectation μ f ≤ extendedExpectation μ g := by
  apply EReal.sub_le_sub
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (lintegral_mono_ae (h.mono fun _ hw => EReal.toENNReal_le_toENNReal hw))
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (lintegral_mono_ae (h.mono fun _ hw =>
        EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr hw)))

/-- Almost-surely equal utility has the same extended expectation. -/
theorem extendedExpectation_congr_ae (μ : Measure Ω) {f g : Ω → EReal}
    (h : f =ᵐ[μ] g) : extendedExpectation μ f = extendedExpectation μ g :=
  le_antisymm (extendedExpectation_mono_ae μ (h.mono fun _ hw => hw.le))
    (extendedExpectation_mono_ae μ (h.mono fun _ hw => hw.ge))

/-- Probability expectations preserve constants, including both infinite endpoints. -/
theorem extendedExpectation_const_ereal (μ : Measure Ω) [IsProbabilityMeasure μ] (c : EReal) :
    extendedExpectation μ (fun _ => c) = c := by
  induction c using EReal.rec with
  | bot => simp [extendedExpectation]
  | coe r => exact extendedExpectation_const μ r
  | top => simp [extendedExpectation]

/-- Decreasing utility with a common finite upper bound satisfies monotone convergence. -/
theorem extendedExpectation_tendsto_antitone (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : ℕ → Ω → EReal} {u : Ω → EReal}
    (hf : ∀ n, Measurable (f n)) (hu : Measurable u) (K : ℝ≥0)
    (hb : ∀ n ω, f n ω ≤ ((K : ℝ) : EReal))
    (hbu : ∀ ω, u ω ≤ ((K : ℝ) : EReal))
    (hm : ∀ ω, Antitone (fun n => f n ω))
    (ht : ∀ ω, Tendsto (fun n => f n ω) atTop (𝓝 (u ω))) :
    Tendsto (fun n => extendedExpectation μ (f n)) atTop
      (𝓝 (extendedExpectation μ u)) := by
  have hl n ω := EReal.neg_le_neg_iff.mpr (hb n ω)
  have hlu ω := EReal.neg_le_neg_iff.mpr (hbu ω)
  have hc := extendedExpectation_tendsto_monotone μ (fun n => (hf n).neg) hu.neg K
    hl hlu (fun ω i j hij => EReal.neg_le_neg_iff.mpr (hm ω hij)) (fun ω => (ht ω).neg)
  have he n : extendedExpectation μ (f n) =
      -extendedExpectation μ (fun ω => -f n ω) := by
    have h := extendedExpectation_neg μ (quasiIntegrable_of_lower_bound μ K (hl n))
    simpa only [neg_neg] using h
  have heu : extendedExpectation μ u = -extendedExpectation μ (fun ω => -u ω) := by
    have h := extendedExpectation_neg μ (quasiIntegrable_of_lower_bound μ K hlu)
    simpa only [neg_neg] using h
  simp_rw [he]
  rw [heu]
  exact hc.neg

end Kreps.DynamicChoice
