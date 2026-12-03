/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Data.EReal.Operations
import Mathlib.Tactic

/-!
# Quasi-integrable extended expectation

Kreps I, Appendix 6, pp. 491–494 and Proposition A6.11, pp. 519–520. Expectations
of signed extended utility are differences of positive and negative Lebesgue integrals.
The decomposition theorem permits any nonnegative decomposition with at least one
finite expected component, rather than assuming absolute integrability.
-/

namespace Kreps.DynamicChoice

open MeasureTheory Filter
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Extended expectation by positive and negative parts; used under quasi-integrability. -/
noncomputable def extendedExpectation (μ : Measure Ω) (f : Ω → EReal) : EReal :=
  ((∫⁻ ω, (f ω).toENNReal ∂μ) : EReal) - ((∫⁻ ω, (-f ω).toENNReal ∂μ) : EReal)

/-- At least one of the positive and negative expected parts is finite. -/
def QuasiIntegrable (μ : Measure Ω) (f : Ω → EReal) : Prop :=
  (∫⁻ ω, (f ω).toENNReal ∂μ) ≠ ∞ ∨ (∫⁻ ω, (-f ω).toENNReal ∂μ) ≠ ∞

/-- A finite nonnegative integral is almost surely finite. -/
theorem finite_component_ae {μ : Measure Ω} {f g : Ω → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (hfin : (∫⁻ ω, f ω ∂μ) ≠ ∞ ∨ (∫⁻ ω, g ω ∂μ) ≠ ∞) :
    ∀ᵐ ω ∂μ, f ω ≠ ∞ ∨ g ω ≠ ∞ := by
  rcases hfin with hf' | hg'
  · exact (ae_lt_top hf hf').mono fun _ h => Or.inl h.ne
  · exact (ae_lt_top hg hg').mono fun _ h => Or.inr h.ne

/-- Negating a well-defined difference exchanges its two nonnegative components. -/
theorem ennreal_difference_neg {a b : ℝ≥0∞} (h : a ≠ ∞ ∨ b ≠ ∞) :
    -((a : EReal) - b) = (b : EReal) - a := by
  have htop : (a : EReal) ≠ ⊤ ∨ (b : EReal) ≠ ⊤ := by
    simpa only [ne_eq, EReal.coe_ennreal_eq_top_iff] using h
  rw [EReal.neg_sub (Or.inl (EReal.coe_ennreal_ne_bot _)) htop,
    sub_eq_add_neg, add_comm]

/-- A common finite nonnegative summand cancels from an extended-real difference. -/
theorem ennreal_difference_cancel (a b c : ℝ≥0∞) (hc : c ≠ ∞) :
    ((a + c : ℝ≥0∞) : EReal) - ((b + c : ℝ≥0∞) : EReal) =
      (a : EReal) - b := by
  rw [EReal.coe_ennreal_add, EReal.coe_ennreal_add,
    EReal.add_sub_add_comm (Or.inl (EReal.coe_ennreal_ne_bot _))
      (Or.inr (EReal.coe_ennreal_ne_bot _)),
    EReal.sub_self (by simpa only [ne_eq, EReal.coe_ennreal_eq_top_iff] using hc)
      (EReal.coe_ennreal_ne_bot _), add_zero]

/-- The extended expectation of a difference is the difference of the component integrals. -/
theorem extendedExpectation_difference {μ : Measure Ω} {f g : Ω → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (hfin : (∫⁻ ω, f ω ∂μ) ≠ ∞ ∨ (∫⁻ ω, g ω ∂μ) ≠ ∞) :
    extendedExpectation μ (fun ω => (f ω : EReal) - g ω) =
      ((∫⁻ ω, f ω ∂μ) : EReal) - ((∫⁻ ω, g ω ∂μ) : EReal) := by
  have hmin : (∫⁻ ω, min (f ω) (g ω) ∂μ) ≠ ∞ := by
    rcases hfin with h | h
    · exact ne_top_of_le_ne_top h (lintegral_mono fun ω => min_le_left _ _)
    · exact ne_top_of_le_ne_top h (lintegral_mono fun ω => min_le_right _ _)
  have hfdecomp : (∫⁻ ω, f ω ∂μ) =
      (∫⁻ ω, f ω - g ω ∂μ) + (∫⁻ ω, min (f ω) (g ω) ∂μ) := by
    calc
      _ = ∫⁻ ω, (f ω - g ω) + min (f ω) (g ω) ∂μ :=
        lintegral_congr fun ω => tsub_add_min.symm
      _ = _ := lintegral_add_left (hf.sub hg) _
  have hgdecomp : (∫⁻ ω, g ω ∂μ) =
      (∫⁻ ω, g ω - f ω ∂μ) + (∫⁻ ω, min (f ω) (g ω) ∂μ) := by
    calc
      _ = ∫⁻ ω, (g ω - f ω) + min (f ω) (g ω) ∂μ :=
        lintegral_congr fun ω => by rw [min_comm, tsub_add_min]
      _ = _ := lintegral_add_left (hg.sub hf) _
  have hneg : (∫⁻ ω, (-((f ω : EReal) - g ω)).toENNReal ∂μ) =
      ∫⁻ ω, g ω - f ω ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [finite_component_ae hf hg hfin] with ω hω
    rw [ennreal_difference_neg hω, EReal.toENNReal_sub (EReal.coe_ennreal_nonneg _),
      EReal.toENNReal_coe, EReal.toENNReal_coe]
  unfold extendedExpectation
  simp_rw [EReal.toENNReal_sub (EReal.coe_ennreal_nonneg _), EReal.toENNReal_coe]
  rw [hneg, hfdecomp, hgdecomp, ennreal_difference_cancel _ _ _ hmin]

/-- A nonnegative decomposition with one finite expected part is quasi-integrable. -/
theorem quasiIntegrable_difference {μ : Measure Ω} {f g : Ω → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (hfin : (∫⁻ ω, f ω ∂μ) ≠ ∞ ∨ (∫⁻ ω, g ω ∂μ) ≠ ∞) :
    QuasiIntegrable μ (fun ω => (f ω : EReal) - g ω) := by
  rcases hfin with hp | hn
  · left
    apply ne_top_of_le_ne_top hp
    apply lintegral_mono
    intro ω
    dsimp only
    rw [EReal.toENNReal_sub (EReal.coe_ennreal_nonneg _),
      EReal.toENNReal_coe, EReal.toENNReal_coe]
    exact tsub_le_self
  · right
    apply ne_top_of_le_ne_top hn
    apply lintegral_mono_ae
    filter_upwards [finite_component_ae hf hg (Or.inr hn)] with ω hω
    rw [ennreal_difference_neg hω, EReal.toENNReal_sub (EReal.coe_ennreal_nonneg _),
      EReal.toENNReal_coe, EReal.toENNReal_coe]
    exact tsub_le_self

end Kreps.DynamicChoice
