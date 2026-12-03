/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic

/-!
# Positive rewards and infinite-horizon value iteration

Kreps I, Appendix 6, Propositions A6.11 and A6.12, pp. 519–521. On arbitrary
measurable path spaces, nonnegative rewards yield convergence of truncated strategy
values and optimal values. Infinite expectations are retained. The lower-bound result
for optimal truncated values needs only convergence for each fixed strategy.
-/

namespace Kreps.DynamicChoice

open MeasureTheory Filter
open scoped ENNReal Topology

variable {Ω P : Type*}

/-- Sum of the first `n` nonnegative path rewards, with any discounting included in the rewards. -/
noncomputable def truncatedReward (r : ℕ → Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range n, r k ω

/-- The infinite-horizon path reward, including positive infinity. -/
noncomputable def totalReward (r : ℕ → Ω → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ := ∑' n, r n ω

variable [MeasurableSpace Ω]

/-- Expected truncated path reward under the strategy's induced probability law. -/
noncomputable def truncatedRewardValue (μ : Measure Ω) (r : ℕ → Ω → ℝ≥0∞)
    (n : ℕ) : ℝ≥0∞ := ∫⁻ ω, truncatedReward r n ω ∂μ

/-- Expected infinite-horizon reward, with no finiteness assumption. -/
noncomputable def totalRewardValue (μ : Measure Ω) (r : ℕ → Ω → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, totalReward r ω ∂μ

omit [MeasurableSpace Ω] in
/-- Extending the horizon weakly increases a nonnegative path reward. -/
theorem truncatedReward_monotone (r : ℕ → Ω → ℝ≥0∞) : Monotone (truncatedReward r) := by
  intro m n h ω
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

omit [MeasurableSpace Ω] in
/-- The infinite path reward is the supremum of its finite truncations. -/
theorem totalReward_eq_iSup (r : ℕ → Ω → ℝ≥0∞) (ω : Ω) :
    totalReward r ω = ⨆ n, truncatedReward r n ω := ENNReal.tsum_eq_iSup_nat

/-- Truncated rewards are measurable whenever the individual rewards are measurable. -/
theorem truncatedReward_measurable {r : ℕ → Ω → ℝ≥0∞}
    (hr : ∀ n, Measurable (r n)) (n : ℕ) : Measurable (truncatedReward r n) := by
  apply Finset.measurable_sum
  intro k hk
  exact hr k

/-- Truncated expected rewards increase with the horizon. -/
theorem truncatedRewardValue_monotone (μ : Measure Ω) (r : ℕ → Ω → ℝ≥0∞) :
    Monotone (truncatedRewardValue μ r) := by
  intro m n h
  exact lintegral_mono (truncatedReward_monotone r h)

/-- Monotone convergence identifies the expectation of the infinite reward. -/
theorem totalRewardValue_eq_iSup (μ : Measure Ω) {r : ℕ → Ω → ℝ≥0∞}
    (hr : ∀ n, Measurable (r n)) :
    totalRewardValue μ r = ⨆ n, truncatedRewardValue μ r n := by
  unfold totalRewardValue
  simp_rw [totalReward_eq_iSup]
  exact lintegral_iSup (truncatedReward_measurable hr) (truncatedReward_monotone r)

/-- **Proposition A6.11**, nonnegative-reward case on general measurable path spaces. -/
theorem positive_strategy_value_converges (μ : Measure Ω) {r : ℕ → Ω → ℝ≥0∞}
    (hr : ∀ n, Measurable (r n)) :
    Tendsto (truncatedRewardValue μ r) atTop (𝓝 (totalRewardValue μ r)) := by
  rw [totalRewardValue_eq_iSup μ hr]
  exact tendsto_atTop_iSup (truncatedRewardValue_monotone μ r)

/-- **Proposition A6.12a** for nonnegative extended values, without monotonicity of truncations. -/
theorem optimal_value_le_liminf (v : P → ℕ → ℝ≥0∞) (V : P → ℝ≥0∞)
    (hv : ∀ σ, Tendsto (v σ) atTop (𝓝 (V σ))) :
    (⨆ σ, V σ) ≤ liminf (fun n => ⨆ σ, v σ n) atTop := by
  have he : (fun σ => liminf (v σ) atTop) = V := funext fun σ => (hv σ).liminf_eq
  rw [← he]
  exact iSup_liminf_le_liminf_iSup

/-- The infinite positive-reward optimum is the supremum of the finite-horizon optima. -/
theorem positive_optimal_value_eq_iSup (μ : P → Measure Ω) (r : P → ℕ → Ω → ℝ≥0∞)
    (hr : ∀ σ n, Measurable (r σ n)) :
    (⨆ σ, totalRewardValue (μ σ) (r σ)) =
      ⨆ n, ⨆ σ, truncatedRewardValue (μ σ) (r σ) n := by
  simp_rw [totalRewardValue_eq_iSup _ (hr _)]
  exact iSup_comm

/-- **Proposition A6.12b**, the positive-reward case, including infinite optimal values. -/
theorem positive_optimal_value_converges (μ : P → Measure Ω) (r : P → ℕ → Ω → ℝ≥0∞)
    (hr : ∀ σ n, Measurable (r σ n)) :
    Tendsto (fun n => ⨆ σ, truncatedRewardValue (μ σ) (r σ) n) atTop
      (𝓝 (⨆ σ, totalRewardValue (μ σ) (r σ))) := by
  rw [positive_optimal_value_eq_iSup μ r hr]
  apply tendsto_atTop_iSup
  intro m n h
  exact iSup_mono fun σ => truncatedRewardValue_monotone (μ σ) (r σ) h

end Kreps.DynamicChoice
