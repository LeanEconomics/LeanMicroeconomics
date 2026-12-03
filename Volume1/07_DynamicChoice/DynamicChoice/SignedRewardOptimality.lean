/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.SignedOptimality
import DynamicChoice.NegativeEnvelopes
import DynamicChoice.DiscountedEnvelopes

/-!
# Reward conditions implying optimality

Kreps I, Proposition A6.8, pp. 501–504. The history-envelope convergence results
combine with the signed verification theorem. Infinite cumulative rewards and losses
remain in the domain; no bounded or finite-state replacement is made.
-/

namespace Kreps.DynamicChoice

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

variable {Ω S P : Type*}

/-- Positive rewards have lower-convergent utility in the signed extended-real domain. -/
theorem positive_rewards_ereal_lower_convergence (history : ℕ → Ω → S)
    (r : ℕ → Ω → ℝ≥0∞) (hr : RewardAdapted history r) (ω : Ω) :
    Tendsto (fun t => lowerHistoryEnvelope history
      (fun η => (totalReward r η : EReal)) t ω) atTop (𝓝 (totalReward r ω : EReal)) := by
  have ht : Tendsto (fun t => truncatedReward r t ω) atTop (𝓝 (totalReward r ω)) := by
    rw [totalReward_eq_iSup]
    exact tendsto_atTop_iSup (fun _ _ h => truncatedReward_monotone r h ω)
  have hp := continuous_coe_ennreal_ereal.tendsto _ |>.comp ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hp tendsto_const_nhds
  · intro t
    apply le_iInf
    intro η
    apply le_iInf
    intro he
    apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    exact (truncatedReward_le_lowerEnvelope history r hr t ω).trans
      (iInf_le_of_le η (iInf_le_of_le he le_rfl))
  · exact fun t => lowerHistoryEnvelope_le_utility history
      (fun η => (totalReward r η : EReal)) t ω

variable {H : ℕ → Type*} [MeasurableSpace Ω] [∀ t, MeasurableSpace (H t)]
  [∀ t, Countable (H t)] [∀ t, MeasurableSingletonClass (H t)]

/-- **Proposition A6.8(a)**: with positive rewards, every unimprovable strategy is optimal. -/
theorem proposition_A6_8a (D : SignedPathProblem Ω H P) (hh : HistoryRefines D.record)
    (r : ℕ → Ω → ℝ≥0∞) (hm : ∀ n, Measurable (r n)) (hr : RewardAdapted D.record r)
    {σ : P} (hσ : SignedUnimprovable D (fun ω => (totalReward r ω : EReal)) σ)
    (t : ℕ) (h : H t) :
    signedPathValue D (fun ω => (totalReward r ω : EReal)) σ t h =
      signedOptimalValue D (fun ω => (totalReward r ω : EReal)) t h := by
  have hu : Measurable (fun ω => (totalReward r ω : EReal)) :=
    continuous_coe_ennreal_ereal.measurable.comp (Measurable.tsum hm)
  apply unimprovable_optimal_lower_convergent D hh hu 0
  · intro ω
    simpa only [NNReal.coe_zero, EReal.coe_zero, neg_zero] using
      EReal.coe_ennreal_nonneg (totalReward r ω)
  · exact positive_rewards_ereal_lower_convergence D.record r hr
  · exact hσ

/-- **Proposition A6.8(b)**: with negative rewards, every conserving strategy is optimal. -/
theorem proposition_A6_8b (D : SignedPathProblem Ω H P) (hh : HistoryRefines D.record)
    (c : ℕ → Ω → ℝ≥0∞) (hm : ∀ n, Measurable (c n)) (hc : RewardAdapted D.record c)
    {σ : P} (hσ : SignedConserving D (fun ω => -(totalReward c ω : EReal)) σ)
    (t : ℕ) (h : H t) :
    signedPathValue D (fun ω => -(totalReward c ω : EReal)) σ t h =
      signedOptimalValue D (fun ω => -(totalReward c ω : EReal)) t h := by
  have hu : Measurable (fun ω => -(totalReward c ω : EReal)) :=
    (continuous_coe_ennreal_ereal.measurable.comp (Measurable.tsum hm)).neg
  apply conserving_optimal_upper_convergent D hh hu 0
  · intro ω
    simpa only [NNReal.coe_zero, EReal.coe_zero, EReal.neg_le_zero] using
      EReal.coe_ennreal_nonneg (totalReward c ω)
  · exact negative_rewards_upper_convergence D.record c hc
  · exact hσ

/-- **Proposition A6.8(c)**: either verification condition suffices for bounded discounting. -/
theorem proposition_A6_8c (D : SignedPathProblem Ω H P) (hh : HistoryRefines D.record)
    (r : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (r n)) (hr : SignedRewardAdapted D.record r)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (M : ℝ≥0)
    (hb : ∀ n ω, ‖r n ω‖ ≤ (M : ℝ)) {σ : P}
    (hσ : SignedConserving D (fun ω => (discountedTotal δ r ω : EReal)) σ ∨
      SignedUnimprovable D (fun ω => (discountedTotal δ r ω : EReal)) σ)
    (t : ℕ) (h : H t) :
    signedPathValue D (fun ω => (discountedTotal δ r ω : EReal)) σ t h =
      signedOptimalValue D (fun ω => (discountedTotal δ r ω : EReal)) t h := by
  let K : ℝ≥0 := ⟨(M : ℝ) / (1 - δ), div_nonneg M.coe_nonneg (sub_pos.mpr hδ').le⟩
  have hu : Measurable (fun ω => (discountedTotal δ r ω : EReal)) :=
    continuous_coe_real_ereal.measurable.comp (discountedTotal_measurable δ hm)
  have hp ω : (discountedTotal δ r ω : EReal) ≤ ((K : ℝ) : EReal) :=
    EReal.coe_le_coe (abs_le.mp (discountedTotal_norm_le hδ hδ' r hb ω)).2
  have hn ω : -((K : ℝ) : EReal) ≤ (discountedTotal δ r ω : EReal) := by
    rw [← EReal.coe_neg]
    exact EReal.coe_le_coe (abs_le.mp (discountedTotal_norm_le hδ hδ' r hb ω)).1
  rcases hσ with hc | hi
  · exact conserving_optimal_upper_convergent D hh hu K hp
      (discounted_upper_envelope_converges D.record r hr hδ hδ' hb) hc t h
  · exact unimprovable_optimal_lower_convergent D hh hu K hn
      (discounted_lower_envelope_converges D.record r hr hδ hδ' hb) hi t h

end Kreps.DynamicChoice
