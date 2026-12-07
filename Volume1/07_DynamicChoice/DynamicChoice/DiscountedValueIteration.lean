/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.DiscountedRewards

/-!
# Uniform approximation and optimal discounted values

Kreps I, Proposition A6.12(b), pp. 520–521. Uniform tail bounds pass through the
supremum over arbitrary strategy spaces. Suprema need not be attained, and each
strategy may induce a different probability law on a different realized path.
-/

namespace Kreps.DynamicChoice

open MeasureTheory Filter Set
open scoped Topology

variable {P Ω : Type*}

/-- Uniform closeness transfers an upper bound between arbitrary real-valued families. -/
theorem boundedAbove_of_uniform_distance (f g : P → ℝ) (hf : BddAbove (range f))
    {ε : ℝ} (h : ∀ p, ‖f p - g p‖ ≤ ε) : BddAbove (range g) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C + ε, ?_⟩
  rintro _ ⟨p, rfl⟩
  have hp := hC (mem_range_self p)
  have he := (abs_sub_le_iff.mp (h p)).2
  linarith

/-- The supremum over an arbitrary nonempty index set preserves a uniform error bound. -/
theorem supremum_uniform_distance [Nonempty P] (f g : P → ℝ)
    (hf : BddAbove (range f)) {ε : ℝ} (h : ∀ p, ‖f p - g p‖ ≤ ε) :
    ‖sSup (range f) - sSup (range g)‖ ≤ ε := by
  have hg := boundedAbove_of_uniform_distance f g hf h
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  constructor
  · apply sub_le_iff_le_add.mpr
    apply csSup_le (range_nonempty f)
    rintro _ ⟨p, rfl⟩
    have he := (abs_sub_le_iff.mp (h p)).1
    have hp := le_csSup hg (mem_range_self p)
    linarith
  · apply sub_le_iff_le_add.mpr
    apply csSup_le (range_nonempty g)
    rintro _ ⟨p, rfl⟩
    have he := (abs_sub_le_iff.mp (h p)).2
    have hp := le_csSup hf (mem_range_self p)
    linarith

/-- Pointwise optimization commutes with a uniformly vanishing real-valued approximation error. -/
theorem optimal_values_converge_of_uniform_error [Nonempty P]
    (V : P → ℝ) (v : ℕ → P → ℝ) (hV : BddAbove (range V))
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hbound : ∀ n p, ‖V p - v n p‖ ≤ ε n) :
    Tendsto (fun n => sSup (range (v n))) atTop (𝓝 (sSup (range V))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun n => ?_) hε
  simpa only [norm_sub_rev] using supremum_uniform_distance V (v n) hV (hbound n)

variable [MeasurableSpace Ω]

/-- The expected discounted infinite utility of each strategy. -/
noncomputable def discountedStrategyValue (μ : P → Measure Ω)
    (δ : ℝ) (r : P → ℕ → Ω → ℝ) (σ : P) : ℝ :=
  ∫ ω, discountedTotal δ (r σ) ω ∂μ σ

/-- The expected discounted utility of each strategy truncated at a common horizon. -/
noncomputable def discountedTruncatedStrategyValue (μ : P → Measure Ω)
    (δ : ℝ) (r : P → ℕ → Ω → ℝ) (N : ℕ) (σ : P) : ℝ :=
  ∫ ω, discountedTruncation δ (r σ) N ω ∂μ σ

/-- Bounded rewards give an upper bound independent of the strategy and its probability law. -/
theorem discountedStrategyValues_bddAbove (μ : P → Measure Ω)
    [∀ σ, IsProbabilityMeasure (μ σ)] {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (r : P → ℕ → Ω → ℝ) (hbound : ∀ σ n ω, ‖r σ n ω‖ ≤ M) :
    BddAbove (range (discountedStrategyValue μ δ r)) := by
  refine ⟨M / (1 - δ), ?_⟩
  rintro _ ⟨σ, rfl⟩
  have hn : ‖discountedStrategyValue μ δ r σ‖ ≤ M / (1 - δ) := by
    simpa [discountedStrategyValue] using norm_integral_le_of_norm_le_const
      (ae_of_all (μ σ) (discountedTotal_norm_le hδ hδ' (r σ) (hbound σ)))
  exact (le_abs_self _).trans hn

/-- The sharp geometric error bound also holds between the two optimal values. -/
theorem discounted_optimal_value_error [Nonempty P] (μ : P → Measure Ω)
    [∀ σ, IsProbabilityMeasure (μ σ)] {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (r : P → ℕ → Ω → ℝ) (hr : ∀ σ n, Measurable (r σ n))
    (hbound : ∀ σ n ω, ‖r σ n ω‖ ≤ M) (N : ℕ) :
    ‖sSup (range (discountedStrategyValue μ δ r)) -
      sSup (range (discountedTruncatedStrategyValue μ δ r N))‖ ≤ δ ^ N * (M / (1 - δ)) := by
  apply supremum_uniform_distance _ _ (discountedStrategyValues_bddAbove μ hδ hδ' r hbound)
  intro σ
  exact discounted_expectation_tail_bound (μ σ) hδ hδ' (hr σ) (hbound σ) N

/-- **Proposition A6.12(b)**, the bounded-discounted case on arbitrary strategy/path spaces. -/
theorem proposition_A6_12b_discounted [Nonempty P] (μ : P → Measure Ω)
    [∀ σ, IsProbabilityMeasure (μ σ)] {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (r : P → ℕ → Ω → ℝ) (hr : ∀ σ n, Measurable (r σ n))
    (hbound : ∀ σ n ω, ‖r σ n ω‖ ≤ M) :
    Tendsto (fun N => sSup (range (discountedTruncatedStrategyValue μ δ r N))) atTop
      (𝓝 (sSup (range (discountedStrategyValue μ δ r)))) := by
  apply optimal_values_converge_of_uniform_error _ _
    (discountedStrategyValues_bddAbove μ hδ hδ' r hbound)
    (fun N => δ ^ N * (M / (1 - δ)))
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ hδ').mul_const (M / (1 - δ))
  · intro N σ
    exact discounted_expectation_tail_bound (μ σ) hδ hδ' (hr σ) (hbound σ) N

end Kreps.DynamicChoice
