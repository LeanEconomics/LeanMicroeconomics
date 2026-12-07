/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.OneSidedConvergence

/-!
# Almost-sure one-sided extended convergence

Kreps I, Proposition A6.10, pp. 517–518. Pointwise convergence can be weakened to
almost-sure convergence. The common one-sided bound on the approximating functions
is retained: a bound on the limiting function alone cannot replace it.
-/

namespace Kreps.DynamicChoice

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Increasing utility with a common finite lower bound satisfies monotone convergence. -/
theorem extendedExpectation_tendsto_monotone_ae (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : ℕ → Ω → EReal} {u : Ω → EReal}
    (hf : ∀ n, Measurable (f n)) (hu : Measurable u) (K : ℝ≥0)
    (hb : ∀ n ω, -((K : ℝ) : EReal) ≤ f n ω)
    (hbu : ∀ ω, -((K : ℝ) : EReal) ≤ u ω)
    (hm : ∀ ω, Monotone (fun n => f n ω))
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 (u ω))) :
    Tendsto (fun n => extendedExpectation μ (f n)) atTop
      (𝓝 (extendedExpectation μ u)) := by
  have hshift : ∀ᵐ ω ∂μ,
      Tendsto (fun n => f n ω + ((K : ℝ) : EReal)) atTop
        (𝓝 (u ω + ((K : ℝ) : EReal))) := by
    filter_upwards [ht] with ω hω
    exact (EReal.continuousAt_add (p := (u ω, ((K : ℝ) : EReal))) (Or.inr (by simp))
      (Or.inr (by simp))).tendsto.comp
        (by rw [nhds_prod_eq]; exact hω.prodMk tendsto_const_nhds)
  have hi := lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (EReal.continuous_toENNReal.measurable.comp
      ((hf n).add measurable_const)).aemeasurable)
    (Eventually.of_forall (fun ω i j hij =>
      EReal.toENNReal_le_toENNReal (add_le_add (hm ω hij) le_rfl)))
    (hshift.mono fun ω hω => EReal.continuous_toENNReal.tendsto _ |>.comp hω) (μ := μ)
  simp_rw [extendedExpectation_lower_shift μ (hf _) K (hb _)]
  rw [extendedExpectation_lower_shift μ hu K hbu]
  exact (EReal.continuousAt_add (p :=
    (((∫⁻ ω, (u ω + ((K : ℝ) : EReal)).toENNReal ∂μ) : EReal), -((K : ℝ) : EReal)))
    (Or.inr (by simp))
    (Or.inr (by simp))).tendsto.comp
      (by rw [nhds_prod_eq]
          exact (continuous_coe_ennreal_ereal.tendsto _ |>.comp hi).prodMk
            tendsto_const_nhds)

/-- Decreasing utility with a common finite upper bound satisfies monotone convergence. -/
theorem extendedExpectation_tendsto_antitone_ae (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : ℕ → Ω → EReal} {u : Ω → EReal}
    (hf : ∀ n, Measurable (f n)) (hu : Measurable u) (K : ℝ≥0)
    (hb : ∀ n ω, f n ω ≤ ((K : ℝ) : EReal))
    (hbu : ∀ ω, u ω ≤ ((K : ℝ) : EReal))
    (hm : ∀ ω, Antitone (fun n => f n ω))
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 (u ω))) :
    Tendsto (fun n => extendedExpectation μ (f n)) atTop
      (𝓝 (extendedExpectation μ u)) := by
  have hl n ω := EReal.neg_le_neg_iff.mpr (hb n ω)
  have hlu ω := EReal.neg_le_neg_iff.mpr (hbu ω)
  have hc := extendedExpectation_tendsto_monotone_ae μ (fun n => (hf n).neg) hu.neg K
    hl hlu (fun ω i j hij => EReal.neg_le_neg_iff.mpr (hm ω hij)) (ht.mono fun _ hω => hω.neg)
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
