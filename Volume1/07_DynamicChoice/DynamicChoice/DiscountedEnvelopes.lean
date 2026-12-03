/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.BoundedSignedBridge
import DynamicChoice.HistoryEnvelopes

/-!
# Upper and lower convergence for bounded discounted utility

Kreps I, Proposition A6.8(c), p. 502. Compatible histories have the same realized
initial rewards. Their remaining utilities differ by at most twice the geometric
tail bound. This proves upper and lower convergence on arbitrary history spaces.
The associated strategy-optimality implications also require Proposition A6.7.
-/

namespace Kreps.DynamicChoice

open Filter
open scoped Topology

variable {Ω H : Type*}

/-- Every signed reward is determined by the history after that reward is received. -/
def SignedRewardAdapted (history : ℕ → Ω → H) (r : ℕ → Ω → ℝ) : Prop :=
  ∀ n t, n < t → ∀ ω η, history t ω = history t η → r n ω = r n η

/-- Compatible histories have exactly the same accumulated discounted rewards. -/
theorem discountedTruncation_eq_of_history (history : ℕ → Ω → H) (r : ℕ → Ω → ℝ)
    (hr : SignedRewardAdapted history r) (δ : ℝ) {t : ℕ} {ω η : Ω}
    (he : history t ω = history t η) :
    discountedTruncation δ r t ω = discountedTruncation δ r t η := by
  apply Finset.sum_congr rfl
  intro n hn
  rw [hr n t (Finset.mem_range.mp hn) ω η he]

/-- Compatible full histories differ only through two uniformly small continuation tails. -/
theorem discounted_compatible_history_bound (history : ℕ → Ω → H) (r : ℕ → Ω → ℝ)
    (ha : SignedRewardAdapted history r) {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hb : ∀ n ω, ‖r n ω‖ ≤ M) {t : ℕ} {ω η : Ω}
    (he : history t ω = history t η) :
    ‖discountedTotal δ r η - discountedTotal δ r ω‖ ≤ 2 * δ ^ t * (M / (1 - δ)) := by
  have hω := discounted_tail_bound hδ hδ' r hb t ω
  have hη := discounted_tail_bound hδ hδ' r hb t η
  have hs := discountedTruncation_eq_of_history history r ha δ he
  have ht := norm_sub_le_norm_sub_add_norm_sub
    (discountedTotal δ r η) (discountedTruncation δ r t ω)
    (discountedTotal δ r ω)
  rw [norm_sub_rev (discountedTruncation δ r t ω) (discountedTotal δ r ω)] at ht
  rw [← hs] at hη
  linarith

/-- The source's upper-envelope error bound, with extended suprema over all continuations. -/
theorem discounted_upper_envelope_bound (history : ℕ → Ω → H) (r : ℕ → Ω → ℝ)
    (ha : SignedRewardAdapted history r) {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hb : ∀ n ω, ‖r n ω‖ ≤ M) (t : ℕ) (ω : Ω) :
    upperHistoryEnvelope history (fun η => (discountedTotal δ r η : EReal)) t ω ≤
      ((discountedTotal δ r ω + 2 * δ ^ t * (M / (1 - δ)) : ℝ) : EReal) := by
  apply iSup_le
  intro η
  apply iSup_le
  intro he
  apply EReal.coe_le_coe
  have h := discounted_compatible_history_bound history r ha hδ hδ' hb he.symm
  have hp := (abs_le.mp h).2
  linarith

/-- The matching lower-envelope bound uses the same constant and retains all histories. -/
theorem discounted_lower_envelope_bound (history : ℕ → Ω → H) (r : ℕ → Ω → ℝ)
    (ha : SignedRewardAdapted history r) {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hb : ∀ n ω, ‖r n ω‖ ≤ M) (t : ℕ) (ω : Ω) :
    ((discountedTotal δ r ω - 2 * δ ^ t * (M / (1 - δ)) : ℝ) : EReal) ≤
      lowerHistoryEnvelope history (fun η => (discountedTotal δ r η : EReal)) t ω := by
  apply le_iInf
  intro η
  apply le_iInf
  intro he
  apply EReal.coe_le_coe
  have h := discounted_compatible_history_bound history r ha hδ hδ' hb he.symm
  have hp := (abs_le.mp h).1
  linarith

/-- **Proposition A6.8(c)**: the upper envelope converges to bounded discounted utility. -/
theorem discounted_upper_envelope_converges (history : ℕ → Ω → H) (r : ℕ → Ω → ℝ)
    (ha : SignedRewardAdapted history r) {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hb : ∀ n ω, ‖r n ω‖ ≤ M) (ω : Ω) :
    Tendsto (fun t => upperHistoryEnvelope history
      (fun η => (discountedTotal δ r η : EReal)) t ω) atTop
      (𝓝 (discountedTotal δ r ω : EReal)) := by
  have he : Tendsto (fun t => 2 * δ ^ t * (M / (1 - δ))) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hδ hδ').const_mul 2).mul_const
      (M / (1 - δ))
  have hu : Tendsto (fun t =>
      ((discountedTotal δ r ω + 2 * δ ^ t * (M / (1 - δ)) : ℝ) : EReal)) atTop
      (𝓝 (discountedTotal δ r ω : EReal)) := by
    simpa only [Function.comp_def, add_zero] using
      continuous_coe_real_ereal.tendsto (discountedTotal δ r ω + 0) |>.comp
      (he.const_add (discountedTotal δ r ω))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun t => utility_le_upperHistoryEnvelope history
      (fun η => (discountedTotal δ r η : EReal)) t ω)
    (discounted_upper_envelope_bound history r ha hδ hδ' hb · ω)

/-- **Proposition A6.8(c)**: the lower envelope also converges to the same utility. -/
theorem discounted_lower_envelope_converges (history : ℕ → Ω → H) (r : ℕ → Ω → ℝ)
    (ha : SignedRewardAdapted history r) {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hb : ∀ n ω, ‖r n ω‖ ≤ M) (ω : Ω) :
    Tendsto (fun t => lowerHistoryEnvelope history
      (fun η => (discountedTotal δ r η : EReal)) t ω) atTop
      (𝓝 (discountedTotal δ r ω : EReal)) := by
  have he : Tendsto (fun t => 2 * δ ^ t * (M / (1 - δ))) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hδ hδ').const_mul 2).mul_const
      (M / (1 - δ))
  have hl : Tendsto (fun t =>
      ((discountedTotal δ r ω - 2 * δ ^ t * (M / (1 - δ)) : ℝ) : EReal)) atTop
      (𝓝 (discountedTotal δ r ω : EReal)) := by
    simpa only [Function.comp_def, sub_zero] using
      continuous_coe_real_ereal.tendsto (discountedTotal δ r ω - 0) |>.comp
      (he.const_sub (discountedTotal δ r ω))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (discounted_lower_envelope_bound history r ha hδ hδ' hb · ω)
    (fun t => lowerHistoryEnvelope_le_utility history
      (fun η => (discountedTotal δ r η : EReal)) t ω)

end Kreps.DynamicChoice
