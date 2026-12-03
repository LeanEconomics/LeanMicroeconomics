/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.PositiveRewards
import DynamicChoice.ExtendedExpectation
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Signed rewards and one-sided convergence

Kreps I, Proposition A6.11, pp. 519–520. Discount factors are absorbed into the real
per-period rewards. Neither histories nor individual rewards need be bounded or finite
in number. A finite expected positive or negative total is sufficient; the book's
one-sided uniform path bound implies this condition under every probability law.
-/

namespace Kreps.DynamicChoice

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {Ω : Type*}

/-- Positive part of each possibly signed period reward. -/
noncomputable def positiveReward (r : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (r n ω)

/-- Magnitude of the negative part of each period reward. -/
noncomputable def negativeReward (r : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (-r n ω)

/-- The literal finite sum of real rewards, embedded in the extended real line. -/
noncomputable def signedTruncatedReward (r : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : EReal :=
  (∑ k ∈ Finset.range n, r k ω : ℝ)

/-- Infinite additive utility, defined by its positive and negative reward totals. -/
noncomputable def signedTotalReward (r : ℕ → Ω → ℝ) (ω : Ω) : EReal :=
  (totalReward (positiveReward r) ω : EReal) - (totalReward (negativeReward r) ω : EReal)

/-- The positive and negative parts recover the original real reward. -/
theorem real_reward_decomposition (x : ℝ) :
    (ENNReal.ofReal x : EReal) - (ENNReal.ofReal (-x) : EReal) = (x : EReal) := by
  by_cases hx : 0 ≤ x
  · have hn : ENNReal.ofReal (-x) = 0 := ENNReal.ofReal_eq_zero.mpr (by linarith)
    rw [hn, EReal.coe_ennreal_zero, sub_zero, EReal.coe_ennreal_ofReal,
      max_eq_left hx]
  · have hp : ENNReal.ofReal x = 0 := ENNReal.ofReal_eq_zero.mpr (by linarith)
    rw [hp, EReal.coe_ennreal_zero, zero_sub, EReal.coe_ennreal_ofReal,
      max_eq_left (by linarith : 0 ≤ -x), ← EReal.coe_neg, neg_neg]

/-- Finite signed sums equal the difference of the two cumulative reward parts. -/
theorem signedTruncatedReward_decomposition (r : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    signedTruncatedReward r n ω =
      (truncatedReward (positiveReward r) n ω : EReal) -
        (truncatedReward (negativeReward r) n ω : EReal) := by
  induction n with
  | zero => simp [signedTruncatedReward, truncatedReward]
  | succ n ih =>
    dsimp only [signedTruncatedReward, truncatedReward] at ih
    simp only [signedTruncatedReward, truncatedReward, Finset.sum_range_succ,
      EReal.coe_add, EReal.coe_ennreal_add]
    rw [EReal.add_sub_add_comm (Or.inl (EReal.coe_ennreal_ne_bot _))
      (Or.inr (EReal.coe_ennreal_ne_bot _))]
    rw [← ih]
    congr 1
    exact (real_reward_decomposition (r n ω)).symm

variable [MeasurableSpace Ω]

/-- The positive period reward is measurable. -/
theorem positiveReward_measurable {r : ℕ → Ω → ℝ} (hr : ∀ n, Measurable (r n)) (n : ℕ) :
    Measurable (positiveReward r n) := (hr n).ennreal_ofReal

/-- The negative period reward magnitude is measurable. -/
theorem negativeReward_measurable {r : ℕ → Ω → ℝ} (hr : ∀ n, Measurable (r n)) (n : ℕ) :
    Measurable (negativeReward r n) := (hr n).neg.ennreal_ofReal

omit [MeasurableSpace Ω] in
/-- A nonnegative truncated reward is bounded by the corresponding total reward. -/
theorem truncatedReward_le_total (r : ℕ → Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) :
    truncatedReward r n ω ≤ totalReward r ω := by
  rw [totalReward_eq_iSup]
  exact le_iSup (fun k => truncatedReward r k ω) n

/-- The same bound holds for expected rewards. -/
theorem truncatedRewardValue_le_total (μ : Measure Ω) (r : ℕ → Ω → ℝ≥0∞) (n : ℕ) :
    truncatedRewardValue μ r n ≤ totalRewardValue μ r :=
  lintegral_mono (truncatedReward_le_total r n)

/-- A finite expected positive or negative cumulative reward makes truncations well-defined. -/
theorem signedTruncatedValue_decomposition {μ : Measure Ω} {r : ℕ → Ω → ℝ}
    (hr : ∀ n, Measurable (r n))
    (hfin : totalRewardValue μ (positiveReward r) ≠ ∞ ∨
      totalRewardValue μ (negativeReward r) ≠ ∞) (n : ℕ) :
    extendedExpectation μ (signedTruncatedReward r n) =
      (truncatedRewardValue μ (positiveReward r) n : EReal) -
        (truncatedRewardValue μ (negativeReward r) n : EReal) := by
  have he : signedTruncatedReward r n = fun ω =>
      (truncatedReward (positiveReward r) n ω : EReal) -
        (truncatedReward (negativeReward r) n ω : EReal) :=
    funext (signedTruncatedReward_decomposition r n)
  rw [he]
  apply extendedExpectation_difference
    (truncatedReward_measurable (positiveReward_measurable hr) n)
    (truncatedReward_measurable (negativeReward_measurable hr) n)
  rcases hfin with hp | hn
  · exact Or.inl (ne_top_of_le_ne_top hp (truncatedRewardValue_le_total μ _ n))
  · exact Or.inr (ne_top_of_le_ne_top hn (truncatedRewardValue_le_total μ _ n))

/-- Expected infinite utility agrees with the difference of the expected cumulative parts. -/
theorem signedTotalValue_decomposition {μ : Measure Ω} {r : ℕ → Ω → ℝ}
    (hr : ∀ n, Measurable (r n))
    (hfin : totalRewardValue μ (positiveReward r) ≠ ∞ ∨
      totalRewardValue μ (negativeReward r) ≠ ∞) :
    extendedExpectation μ (signedTotalReward r) =
      (totalRewardValue μ (positiveReward r) : EReal) -
        (totalRewardValue μ (negativeReward r) : EReal) := by
  exact extendedExpectation_difference
    (.tsum (positiveReward_measurable hr))
    (.tsum (negativeReward_measurable hr)) hfin

/-- Signed strategy values converge whenever one cumulative expected part is finite. -/
theorem signed_strategy_value_converges {μ : Measure Ω} {r : ℕ → Ω → ℝ}
    (hr : ∀ n, Measurable (r n))
    (hfin : totalRewardValue μ (positiveReward r) ≠ ∞ ∨
      totalRewardValue μ (negativeReward r) ≠ ∞) :
    Tendsto (fun n => extendedExpectation μ (signedTruncatedReward r n)) atTop
      (𝓝 (extendedExpectation μ (signedTotalReward r))) := by
  simp_rw [signedTruncatedValue_decomposition hr hfin]
  rw [signedTotalValue_decomposition hr hfin]
  have hp := continuous_coe_ennreal_ereal.tendsto
    (totalRewardValue μ (positiveReward r)) |>.comp
      (positive_strategy_value_converges μ (positiveReward_measurable hr))
  have hn := continuous_coe_ennreal_ereal.tendsto
    (totalRewardValue μ (negativeReward r)) |>.comp
      (positive_strategy_value_converges μ (negativeReward_measurable hr))
  have htop : (totalRewardValue μ (positiveReward r) : EReal) ≠ ⊤ ∨
      -(totalRewardValue μ (negativeReward r) : EReal) ≠ ⊥ := by
    simpa only [ne_eq, EReal.neg_eq_bot_iff, EReal.coe_ennreal_eq_top_iff] using hfin
  exact (EReal.continuousAt_add htop (Or.inl (EReal.coe_ennreal_ne_bot _))).tendsto.comp
    (by rw [nhds_prod_eq]; exact hp.prodMk hn.neg)

/-- The infinite additive utility is quasi-integrable under the one-sided expectation bound. -/
theorem signedTotalReward_quasiIntegrable {μ : Measure Ω} {r : ℕ → Ω → ℝ}
    (hr : ∀ n, Measurable (r n))
    (hfin : totalRewardValue μ (positiveReward r) ≠ ∞ ∨
      totalRewardValue μ (negativeReward r) ≠ ∞) :
    QuasiIntegrable μ (signedTotalReward r) :=
  quasiIntegrable_difference (.tsum (positiveReward_measurable hr))
    (.tsum (negativeReward_measurable hr)) hfin

omit [MeasurableSpace Ω] in
/-- The extended additive utility is the actual limit of finite real reward sums. -/
theorem signed_reward_path_converges (r : ℕ → Ω → ℝ) (ω : Ω)
    (hfin : totalReward (positiveReward r) ω ≠ ∞ ∨ totalReward (negativeReward r) ω ≠ ∞) :
    Tendsto (fun n => signedTruncatedReward r n ω) atTop (𝓝 (signedTotalReward r ω)) := by
  have hpos : Tendsto (fun n => truncatedReward (positiveReward r) n ω) atTop
      (𝓝 (totalReward (positiveReward r) ω)) := by
    rw [totalReward_eq_iSup]
    exact tendsto_atTop_iSup (fun _ _ h => truncatedReward_monotone _ h ω)
  have hneg : Tendsto (fun n => truncatedReward (negativeReward r) n ω) atTop
      (𝓝 (totalReward (negativeReward r) ω)) := by
    rw [totalReward_eq_iSup]
    exact tendsto_atTop_iSup (fun _ _ h => truncatedReward_monotone _ h ω)
  have hp := continuous_coe_ennreal_ereal.tendsto
    (totalReward (positiveReward r) ω) |>.comp hpos
  have hn := continuous_coe_ennreal_ereal.tendsto
    (totalReward (negativeReward r) ω) |>.comp hneg
  have htop : (totalReward (positiveReward r) ω : EReal) ≠ ⊤ ∨
      -(totalReward (negativeReward r) ω : EReal) ≠ ⊥ := by
    simpa only [ne_eq, EReal.neg_eq_bot_iff, EReal.coe_ennreal_eq_top_iff] using hfin
  simp_rw [signedTruncatedReward_decomposition]
  exact (EReal.continuousAt_add htop (Or.inl (EReal.coe_ennreal_ne_bot _))).tendsto.comp
    (by rw [nhds_prod_eq]; exact hp.prodMk hn.neg)

/-- A uniform finite bound on pathwise nonnegative totals bounds their expectation. -/
theorem totalRewardValue_finite_of_uniform_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : ℕ → Ω → ℝ≥0∞) {C : ℝ≥0} (hC : ∀ ω, totalReward r ω ≤ C) :
    totalRewardValue μ r ≠ ∞ := by
  apply ne_top_of_le_ne_top (ENNReal.coe_ne_top : (C : ℝ≥0∞) ≠ ∞)
  calc
    totalRewardValue μ r ≤ ∫⁻ _ : Ω, (C : ℝ≥0∞) ∂μ := lintegral_mono hC
    _ = C := by simp

/-- **Proposition A6.11**, pp. 519–520: the source's one-sided uniform path bound suffices. -/
theorem proposition_A6_11 (μ : Measure Ω) [IsProbabilityMeasure μ] {r : ℕ → Ω → ℝ}
    (hr : ∀ n, Measurable (r n))
    (hbound : (∃ C : ℝ≥0, ∀ ω, totalReward (positiveReward r) ω ≤ C) ∨
      (∃ C : ℝ≥0, ∀ ω, totalReward (negativeReward r) ω ≤ C)) :
    Tendsto (fun n => extendedExpectation μ (signedTruncatedReward r n)) atTop
      (𝓝 (extendedExpectation μ (signedTotalReward r))) := by
  apply signed_strategy_value_converges hr
  rcases hbound with ⟨C, hC⟩ | ⟨C, hC⟩
  · exact Or.inl (totalRewardValue_finite_of_uniform_bound μ _ hC)
  · exact Or.inr (totalRewardValue_finite_of_uniform_bound μ _ hC)

/-- **Proposition A6.12(a)** with both infinite endpoints and arbitrary signed values. -/
theorem proposition_A6_12a {P : Type*} (v : P → ℕ → EReal) (V : P → EReal)
    (hv : ∀ σ, Tendsto (v σ) atTop (𝓝 (V σ))) :
    (⨆ σ, V σ) ≤ liminf (fun n => ⨆ σ, v σ n) atTop := by
  have he : (fun σ => liminf (v σ) atTop) = V := funext fun σ => (hv σ).liminf_eq
  rw [← he]
  exact iSup_liminf_le_liminf_iSup

omit [MeasurableSpace Ω] in
/-- Removing an initial segment can only reduce a nonnegative cumulative path reward. -/
theorem totalReward_shift_le (r : ℕ → Ω → ℝ≥0∞) (t : ℕ) (ω : Ω) :
    totalReward (fun n => r (n + t)) ω ≤ totalReward r ω :=
  ENNReal.tsum_comp_le_tsum_of_injective (fun _ _ h => Nat.add_right_cancel h)
    (fun n => r n ω)

/-- A6.11 applies at every starting date and under any chosen conditional probability law. -/
theorem signed_strategy_value_converges_from_date (μ : Measure Ω) [IsProbabilityMeasure μ]
    {r : ℕ → Ω → ℝ} (hr : ∀ n, Measurable (r n))
    (hbound : (∃ C : ℝ≥0, ∀ ω, totalReward (positiveReward r) ω ≤ C) ∨
      (∃ C : ℝ≥0, ∀ ω, totalReward (negativeReward r) ω ≤ C)) (t : ℕ) :
    Tendsto (fun n => extendedExpectation μ
      (signedTruncatedReward (fun k => r (k + t)) n)) atTop
      (𝓝 (extendedExpectation μ (signedTotalReward (fun k => r (k + t))))) := by
  apply proposition_A6_11 μ (fun n => hr (n + t))
  rcases hbound with ⟨C, hC⟩ | ⟨C, hC⟩
  · exact Or.inl ⟨C, fun ω => (totalReward_shift_le (positiveReward r) t ω).trans (hC ω)⟩
  · exact Or.inr ⟨C, fun ω => (totalReward_shift_le (negativeReward r) t ω).trans (hC ω)⟩

omit [MeasurableSpace Ω] in
/-- Rescaling and shifting discounted rewards preserves a bound on either cumulative part. -/
theorem signed_parts_scaled_shift_bound (r : ℕ → Ω → ℝ) (t : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (ω : Ω) :
    totalReward (positiveReward (fun n ω => c * r (n + t) ω)) ω ≤
      ENNReal.ofReal c * totalReward (positiveReward r) ω ∧
    totalReward (negativeReward (fun n ω => c * r (n + t) ω)) ω ≤
      ENNReal.ofReal c * totalReward (negativeReward r) ω := by
  constructor
  · simp only [totalReward, positiveReward, ENNReal.ofReal_mul hc, ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl (totalReward_shift_le (positiveReward r) t ω)
  · simp only [totalReward, negativeReward, ← mul_neg, ENNReal.ofReal_mul hc,
      ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl (totalReward_shift_le (negativeReward r) t ω)

/-- Every date's relative discount normalization is permitted, with `c = δ⁻ᵗ` when `δ > 0`. -/
theorem signed_strategy_value_converges_scaled_from_date (μ : Measure Ω)
    [IsProbabilityMeasure μ] {r : ℕ → Ω → ℝ} (hr : ∀ n, Measurable (r n))
    (hbound : (∃ C : ℝ≥0, ∀ ω, totalReward (positiveReward r) ω ≤ C) ∨
      (∃ C : ℝ≥0, ∀ ω, totalReward (negativeReward r) ω ≤ C))
    (t : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n => extendedExpectation μ
      (signedTruncatedReward (fun k ω => c * r (k + t) ω) n)) atTop
      (𝓝 (extendedExpectation μ (signedTotalReward (fun k ω => c * r (k + t) ω)))) := by
  apply signed_strategy_value_converges (fun n => measurable_const.mul (hr (n + t)))
  rcases hbound with ⟨C, hC⟩ | ⟨C, hC⟩
  · left
    apply ne_top_of_le_ne_top (b := ENNReal.ofReal c * (C : ℝ≥0∞))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)
    calc
      _ ≤ ∫⁻ _ : Ω, ENNReal.ofReal c * (C : ℝ≥0∞) ∂μ := by
        apply lintegral_mono
        intro ω
        exact (signed_parts_scaled_shift_bound r t hc ω).1.trans
          (mul_le_mul' le_rfl (hC ω))
      _ = _ := by simp
  · right
    apply ne_top_of_le_ne_top (b := ENNReal.ofReal c * (C : ℝ≥0∞))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)
    calc
      _ ≤ ∫⁻ _ : Ω, ENNReal.ofReal c * (C : ℝ≥0∞) ∂μ := by
        apply lintegral_mono
        intro ω
        exact (signed_parts_scaled_shift_bound r t hc ω).2.trans
          (mul_le_mul' le_rfl (hC ω))
      _ = _ := by simp

/-- The source's nonnegative special case retains positive-infinite expected utility. -/
theorem nonnegative_signed_strategy_value_converges (μ : Measure Ω) [IsProbabilityMeasure μ]
    {r : ℕ → Ω → ℝ} (hr : ∀ n, Measurable (r n)) (hpos : ∀ n ω, 0 ≤ r n ω) :
    Tendsto (fun n => extendedExpectation μ (signedTruncatedReward r n)) atTop
      (𝓝 (extendedExpectation μ (signedTotalReward r))) := by
  apply proposition_A6_11 μ hr
  right
  refine ⟨0, fun ω => ?_⟩
  simp [totalReward, negativeReward, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (hpos _ _))]

/-- The source's nonpositive special case retains negative-infinite expected utility. -/
theorem nonpositive_signed_strategy_value_converges (μ : Measure Ω) [IsProbabilityMeasure μ]
    {r : ℕ → Ω → ℝ} (hr : ∀ n, Measurable (r n)) (hneg : ∀ n ω, r n ω ≤ 0) :
    Tendsto (fun n => extendedExpectation μ (signedTruncatedReward r n)) atTop
      (𝓝 (extendedExpectation μ (signedTotalReward r))) := by
  apply proposition_A6_11 μ hr
  left
  refine ⟨0, fun ω => ?_⟩
  simp [totalReward, positiveReward, ENNReal.ofReal_eq_zero.mpr (hneg _ _)]

end Kreps.DynamicChoice
