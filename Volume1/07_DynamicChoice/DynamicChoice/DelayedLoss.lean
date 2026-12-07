/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# Delayed loss and failure of optimal-value iteration

Kreps I, Appendix 6, p. 520. Choosing a positive countdown length delays an unavoidable
loss of one. Every fixed strategy's finite-horizon value converges to minus one, but
each finite-horizon optimum is zero. The initial action `n` encodes countdown `n + 1`.
-/

namespace Kreps.DynamicChoice

open Filter
open scoped Topology

/-- No payment occurs except the loss when the countdown reaches zero. -/
def delayedLossReward (n t : ℕ) : ℝ := if t = n + 1 then -1 else 0

/-- Total reward up to the exclusive time bound `T`. -/
def delayedLossTruncation (n T : ℕ) : ℝ := ∑ t ∈ Finset.range T, delayedLossReward n t

/-- The infinite undiscounted value of a fixed countdown. -/
noncomputable def delayedLossTotal (n : ℕ) : ℝ := ∑' t, delayedLossReward n t

/-- The truncated value is minus one exactly when the loss falls inside the horizon. -/
theorem delayedLossTruncation_eq (n T : ℕ) :
    delayedLossTruncation n T = if n + 1 < T then -1 else 0 := by
  simp [delayedLossTruncation, delayedLossReward, Finset.mem_range]

/-- Every fixed countdown gives the undiscounted infinite-horizon payoff minus one. -/
theorem delayedLossTotal_eq (n : ℕ) : delayedLossTotal n = -1 := by
  simp [delayedLossTotal, delayedLossReward]

/-- Every fixed strategy's truncated payoff converges to its infinite-horizon payoff. -/
theorem delayedLoss_strategy_converges (n : ℕ) :
    Tendsto (delayedLossTruncation n) atTop (𝓝 (delayedLossTotal n)) := by
  rw [delayedLossTotal_eq]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (n + 2)] with T hT
  simp [delayedLossTruncation_eq, show n + 1 < T by omega]

/-- A sufficiently long countdown places the loss after any specified finite horizon. -/
theorem delayedLoss_avoids_finite_horizon (T : ℕ) : delayedLossTruncation T T = 0 := by
  simp [delayedLossTruncation_eq]

/-- Every finite-horizon optimum is exactly zero and is attained. -/
theorem delayedLoss_finite_optimum (T : ℕ) :
    IsGreatest (Set.range (fun n => delayedLossTruncation n T)) 0 := by
  refine ⟨⟨T, delayedLoss_avoids_finite_horizon T⟩, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  rw [delayedLossTruncation_eq]
  split_ifs <;> norm_num

/-- The infinite-horizon optimum is minus one, also attained by every strategy. -/
theorem delayedLoss_infinite_optimum : IsGreatest (Set.range delayedLossTotal) (-1) := by
  refine ⟨⟨0, delayedLossTotal_eq 0⟩, ?_⟩
  rintro _ ⟨n, rfl⟩
  simp [delayedLossTotal_eq]

/-- The suprema of the finite-horizon problems converge to zero. -/
theorem delayedLoss_optima_converge_zero :
    Tendsto (fun T => sSup (Set.range (fun n => delayedLossTruncation n T))) atTop (𝓝 0) := by
  have he : (fun T => sSup (Set.range (fun n => delayedLossTruncation n T))) =
      (fun _ : ℕ => (0 : ℝ)) := funext fun T => (delayedLoss_finite_optimum T).csSup_eq
  rw [he]
  exact tendsto_const_nhds

/-- The limiting finite-horizon optimum differs from the true infinite-horizon optimum. -/
theorem delayedLoss_value_iteration_fails :
    ¬ Tendsto (fun T => sSup (Set.range (fun n => delayedLossTruncation n T))) atTop
      (𝓝 (sSup (Set.range delayedLossTotal))) := by
  intro h
  have he := tendsto_nhds_unique delayedLoss_optima_converge_zero h
  rw [delayedLoss_infinite_optimum.csSup_eq] at he
  norm_num at he

end Kreps.DynamicChoice
