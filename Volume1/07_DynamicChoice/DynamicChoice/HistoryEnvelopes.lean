/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.PositiveRewards

/-!
# Upper and lower continuation envelopes

Kreps I, Definition A6.6 and Proposition A6.8(a), pp. 499–502. Envelopes range over
all complete histories sharing the currently observed partial history. Perfect recall
makes the upper envelopes decrease and the lower envelopes increase. Nonnegative
adapted rewards imply lower convergence, even when total utility is infinite.
-/

namespace Kreps.DynamicChoice

open Filter
open scoped ENNReal Topology

variable {Ω H V : Type*} [CompleteLattice V]

/-- Later histories retain all information recorded earlier. -/
def HistoryRefines (history : ℕ → Ω → H) : Prop :=
  ∀ s t, s ≤ t → ∀ ω η, history t ω = history t η → history s ω = history s η

/-- Best utility still compatible with the observed partial history. -/
noncomputable def upperHistoryEnvelope (history : ℕ → Ω → H) (u : Ω → V)
    (t : ℕ) (ω : Ω) : V := ⨆ η, ⨆ (_ : history t η = history t ω), u η

/-- Worst utility still compatible with the observed partial history. -/
noncomputable def lowerHistoryEnvelope (history : ℕ → Ω → H) (u : Ω → V)
    (t : ℕ) (ω : Ω) : V := ⨅ η, ⨅ (_ : history t η = history t ω), u η

/-- Realized utility always lies below its upper continuation envelope. -/
theorem utility_le_upperHistoryEnvelope (history : ℕ → Ω → H) (u : Ω → V)
    (t : ℕ) (ω : Ω) : u ω ≤ upperHistoryEnvelope history u t ω :=
  le_iSup_of_le ω (le_iSup_of_le rfl le_rfl)

/-- Realized utility always lies above its lower continuation envelope. -/
theorem lowerHistoryEnvelope_le_utility (history : ℕ → Ω → H) (u : Ω → V)
    (t : ℕ) (ω : Ω) : lowerHistoryEnvelope history u t ω ≤ u ω :=
  iInf_le_of_le ω (iInf_le_of_le rfl le_rfl)

/-- Information accumulation decreases the upper continuation envelope. -/
theorem upperHistoryEnvelope_antitone (history : ℕ → Ω → H) (hh : HistoryRefines history)
    (u : Ω → V) (ω : Ω) : Antitone (fun t => upperHistoryEnvelope history u t ω) := by
  intro s t hst
  apply iSup_le
  intro η
  apply iSup_le
  intro he
  exact le_iSup_of_le η (le_iSup_of_le (hh s t hst η ω he) le_rfl)

/-- Information accumulation increases the lower continuation envelope. -/
theorem lowerHistoryEnvelope_monotone (history : ℕ → Ω → H) (hh : HistoryRefines history)
    (u : Ω → V) (ω : Ω) : Monotone (fun t => lowerHistoryEnvelope history u t ω) := by
  intro s t hst
  apply le_iInf
  intro η
  apply le_iInf
  intro he
  exact iInf_le_of_le η (iInf_le_of_le (hh s t hst η ω he) le_rfl)

/-- A bound on all possible histories bounds every upper continuation envelope. -/
theorem upperHistoryEnvelope_le (history : ℕ → Ω → H) (u : Ω → V) {b : V}
    (hu : ∀ ω, u ω ≤ b) (t : ℕ) (ω : Ω) : upperHistoryEnvelope history u t ω ≤ b := by
  exact iSup_le fun η => iSup_le fun _ => hu η

/-- Reward at index `n` is known by every history strictly later than `n`. -/
def RewardAdapted (history : ℕ → Ω → H) (r : ℕ → Ω → ℝ≥0∞) : Prop :=
  ∀ n t, n < t → ∀ ω η, history t ω = history t η → r n ω = r n η

/-- Every realized partial reward is a lower bound for all compatible complete histories. -/
theorem truncatedReward_le_lowerEnvelope (history : ℕ → Ω → H) (r : ℕ → Ω → ℝ≥0∞)
    (hr : RewardAdapted history r) (t : ℕ) (ω : Ω) :
    truncatedReward r t ω ≤ lowerHistoryEnvelope history (totalReward r) t ω := by
  apply le_iInf
  intro η
  apply le_iInf
  intro he
  have hsum : truncatedReward r t ω = truncatedReward r t η := by
    apply Finset.sum_congr rfl
    intro n hn
    exact hr n t (Finset.mem_range.mp hn) ω η he.symm
  rw [hsum]
  exact ENNReal.sum_le_tsum (Finset.range t)

/-- **Proposition A6.8(a)**. Nonnegative adapted rewards have lower-convergent total utility. -/
theorem positive_rewards_lower_envelope (history : ℕ → Ω → H) (r : ℕ → Ω → ℝ≥0∞)
    (hr : RewardAdapted history r) (ω : Ω) :
    (⨆ t, lowerHistoryEnvelope history (totalReward r) t ω) = totalReward r ω := by
  apply le_antisymm
  · exact iSup_le fun t => lowerHistoryEnvelope_le_utility history (totalReward r) t ω
  · rw [totalReward_eq_iSup]
    exact iSup_mono fun t => truncatedReward_le_lowerEnvelope history r hr t ω

/-- The envelope converges in the extended-real topology, including at positive infinity. -/
theorem positive_rewards_lower_convergence (history : ℕ → Ω → H)
    (hh : HistoryRefines history) (r : ℕ → Ω → ℝ≥0∞) (hr : RewardAdapted history r)
    (ω : Ω) : Tendsto (fun t => lowerHistoryEnvelope history (totalReward r) t ω) atTop
      (𝓝 (totalReward r ω)) := by
  rw [← positive_rewards_lower_envelope history r hr ω]
  exact tendsto_atTop_iSup (lowerHistoryEnvelope_monotone history hh (totalReward r) ω)

end Kreps.DynamicChoice
