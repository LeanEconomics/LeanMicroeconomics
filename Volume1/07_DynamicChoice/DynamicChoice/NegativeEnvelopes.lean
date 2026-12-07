/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.HistoryEnvelopes
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Upper convergence of negative rewards

Kreps I, Proposition A6.8(b), p. 502. Nonpositive rewards are negatives of
nonnegative costs. Already incurred costs bound every compatible continuation,
including paths with infinite total cost and utility equal to minus infinity.
-/

namespace Kreps.DynamicChoice

open Filter
open scoped ENNReal Topology

variable {Ω H : Type*}

/-- Incurred costs give an upper bound on the utility of every compatible continuation. -/
theorem negative_rewards_upper_envelope_bound (history : ℕ → Ω → H)
    (c : ℕ → Ω → ℝ≥0∞) (hc : RewardAdapted history c) (t : ℕ) (ω : Ω) :
    upperHistoryEnvelope history (fun η => -(totalReward c η : EReal)) t ω ≤
      -(truncatedReward c t ω : EReal) := by
  apply iSup_le
  intro η
  apply iSup_le
  intro he
  apply EReal.neg_le_neg_iff.mpr
  apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
  have ht := truncatedReward_le_lowerEnvelope history c hc t ω
  exact ht.trans (iInf_le_of_le η (iInf_le_of_le he le_rfl))

/-- **Proposition A6.8(b)**: nonpositive adapted rewards have upper-convergent utility. -/
theorem negative_rewards_upper_convergence (history : ℕ → Ω → H)
    (c : ℕ → Ω → ℝ≥0∞) (hc : RewardAdapted history c) (ω : Ω) :
    Tendsto (fun t => upperHistoryEnvelope history
      (fun η => -(totalReward c η : EReal)) t ω) atTop
        (𝓝 (-(totalReward c ω : EReal))) := by
  have ht : Tendsto (fun t => truncatedReward c t ω) atTop (𝓝 (totalReward c ω)) := by
    rw [totalReward_eq_iSup]
    exact tendsto_atTop_iSup (fun _ _ h => truncatedReward_monotone c h ω)
  have hn := (continuous_coe_ennreal_ereal.tendsto _ |>.comp ht).neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hn
    (fun t => utility_le_upperHistoryEnvelope history
      (fun η => -(totalReward c η : EReal)) t ω)
    (fun t => negative_rewards_upper_envelope_bound history c hc t ω)

end Kreps.DynamicChoice
