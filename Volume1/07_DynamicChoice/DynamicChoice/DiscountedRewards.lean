/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.SignedRewards
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Uniformly bounded discounted rewards

Kreps I, Proposition A6.8(c), p. 502, and Proposition A6.12(b), pp. 520–521.
Uniform geometric tail estimates hold over arbitrary complete history spaces.
The discount factor may be zero; no finite-state or attainment hypothesis is used.
-/

namespace Kreps.DynamicChoice

open MeasureTheory Filter
open scoped Topology

variable {Ω : Type*}

/-- Real infinite-horizon discounted utility under uniform boundedness. -/
noncomputable def discountedTotal (δ : ℝ) (r : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑' n, δ ^ n * r n ω

/-- Literal discounted utility accumulated before horizon `N`. -/
noncomputable def discountedTruncation (δ : ℝ) (r : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  ∑ n ∈ Finset.range N, δ ^ n * r n ω

/-- Geometric summability dominates every path's bounded discounted reward series. -/
theorem discountedReward_summable {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (r : ℕ → Ω → ℝ) (hr : ∀ n ω, ‖r n ω‖ ≤ M) (ω : Ω) :
    Summable (fun n => δ ^ n * r n ω) := by
  apply ((summable_geometric_of_lt_one hδ hδ').mul_right M).of_norm_bounded
  intro n
  rw [norm_mul, norm_pow, Real.norm_of_nonneg hδ]
  exact mul_le_mul_of_nonneg_left (hr n ω) (pow_nonneg hδ n)

/-- The absolute value of each full path utility is bounded by the geometric majorant. -/
theorem discountedTotal_norm_le {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (r : ℕ → Ω → ℝ) (hr : ∀ n ω, ‖r n ω‖ ≤ M) (ω : Ω) :
    ‖discountedTotal δ r ω‖ ≤ M / (1 - δ) := by
  have hg := (summable_geometric_of_lt_one hδ hδ').mul_right M
  have hb : ∀ n, ‖δ ^ n * r n ω‖ ≤ δ ^ n * M := by
    intro n
    rw [norm_mul, norm_pow, Real.norm_of_nonneg hδ]
    exact mul_le_mul_of_nonneg_left (hr n ω) (pow_nonneg hδ n)
  have hn : Summable (fun n => ‖δ ^ n * r n ω‖) :=
    hg.of_norm_bounded (fun n => by simpa only [norm_norm] using hb n)
  calc
    ‖discountedTotal δ r ω‖ ≤ ∑' n, ‖δ ^ n * r n ω‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n, δ ^ n * M := hn.tsum_le_tsum hb hg
    _ = M / (1 - δ) := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one hδ hδ']
      ring

/-- The infinite utility decomposes exactly into its initial segment and discounted tail. -/
theorem discountedTotal_split {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (r : ℕ → Ω → ℝ) (hr : ∀ n ω, ‖r n ω‖ ≤ M) (N : ℕ) (ω : Ω) :
    discountedTotal δ r ω = discountedTruncation δ r N ω +
      δ ^ N * discountedTotal δ (fun n => r (n + N)) ω := by
  have hs := discountedReward_summable hδ hδ' r hr ω
  rw [discountedTotal, ← hs.sum_add_tsum_nat_add N]
  congr 1
  simp only [pow_add, discountedTotal, ← tsum_mul_left]
  apply tsum_congr
  intro n
  ring

/-- The uniform geometric tail bound, including the zero-discount endpoint. -/
theorem discounted_tail_bound {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (r : ℕ → Ω → ℝ) (hr : ∀ n ω, ‖r n ω‖ ≤ M) (N : ℕ) (ω : Ω) :
    ‖discountedTotal δ r ω - discountedTruncation δ r N ω‖ ≤
      δ ^ N * (M / (1 - δ)) := by
  rw [discountedTotal_split hδ hδ' r hr N ω, add_sub_cancel_left,
    norm_mul, norm_pow, Real.norm_of_nonneg hδ]
  exact mul_le_mul_of_nonneg_left
    (discountedTotal_norm_le hδ hδ' _ (fun n ω => hr (n + N) ω) ω) (pow_nonneg hδ N)

variable [MeasurableSpace Ω]

/-- Infinite discounted utility is measurable when all period rewards are measurable. -/
theorem discountedTotal_measurable (δ : ℝ) {r : ℕ → Ω → ℝ}
    (hr : ∀ n, Measurable (r n)) : Measurable (discountedTotal δ r) :=
  Measurable.tsum (fun n => measurable_const.mul (hr n))

/-- Finite discounted utility is measurable under the same primitive assumption. -/
theorem discountedTruncation_measurable (δ : ℝ) {r : ℕ → Ω → ℝ}
    (hr : ∀ n, Measurable (r n)) (N : ℕ) : Measurable (discountedTruncation δ r N) :=
  Finset.measurable_sum _ (fun n _ => measurable_const.mul (hr n))

/-- Bounded discounted total utility is integrable under every probability law. -/
theorem discountedTotal_integrable (μ : Measure Ω) [IsProbabilityMeasure μ]
    {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) {r : ℕ → Ω → ℝ}
    (hr : ∀ n, Measurable (r n)) (hbound : ∀ n ω, ‖r n ω‖ ≤ M) :
    Integrable (discountedTotal δ r) μ :=
  (integrable_const (M / (1 - δ))).mono' (discountedTotal_measurable δ hr).aestronglyMeasurable
    (ae_of_all _ (discountedTotal_norm_le hδ hδ' r hbound))

/-- Every finite discounted utility is integrable under the same uniform reward bound. -/
theorem discountedTruncation_integrable (μ : Measure Ω) [IsProbabilityMeasure μ]
    {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) {r : ℕ → Ω → ℝ}
    (hr : ∀ n, Measurable (r n)) (hbound : ∀ n ω, ‖r n ω‖ ≤ M) (N : ℕ) :
    Integrable (discountedTruncation δ r N) μ := by
  have htotal := discountedTotal_integrable μ hδ hδ' hr hbound
  have htail := discountedTotal_integrable μ hδ hδ'
    (fun n => hr (n + N)) (fun n ω => hbound (n + N) ω)
  have he : discountedTruncation δ r N = fun ω =>
      discountedTotal δ r ω - δ ^ N * discountedTotal δ (fun n => r (n + N)) ω := by
    funext ω
    rw [discountedTotal_split hδ hδ' r hbound N ω]
    ring
  rw [he]
  exact htotal.sub (htail.const_mul _)

/-- Taking expectations preserves the same uniform tail estimate. -/
theorem discounted_expectation_tail_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) {r : ℕ → Ω → ℝ}
    (hr : ∀ n, Measurable (r n)) (hbound : ∀ n ω, ‖r n ω‖ ≤ M) (N : ℕ) :
    ‖(∫ ω, discountedTotal δ r ω ∂μ) - (∫ ω, discountedTruncation δ r N ω ∂μ)‖ ≤
      δ ^ N * (M / (1 - δ)) := by
  rw [← integral_sub (discountedTotal_integrable μ hδ hδ' hr hbound)
    (discountedTruncation_integrable μ hδ hδ' hr hbound N)]
  simpa using norm_integral_le_of_norm_le_const
    (ae_of_all μ (discounted_tail_bound hδ hδ' r hbound N))

end Kreps.DynamicChoice
