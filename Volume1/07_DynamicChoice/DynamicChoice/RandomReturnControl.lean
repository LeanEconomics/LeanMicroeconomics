/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.BinaryControlPaths

/-!
# Two-state control with random return

Kreps I, Appendix 6, Problem 9, pp. 530–531. State X permits a choice between
reward one with certain continuation at X and reward two followed by Y. State Y
pays zero and returns to X with probability 0.9. At discount 0.8, choosing the
second action at every visit to X is optimal over all history-dependent policies.
-/

namespace Kreps.DynamicChoice.RandomReturnControl

open BinaryControl MeasureTheory
open scoped ENNReal

/-- False denotes X; true denotes Y. The empty initial history starts at X. -/
def state : List Bool → Bool
  | [] => false
  | s :: _ => s

/-- A policy may use all previously observed states to choose alpha (false) or beta (true). -/
abbrev Policy := List Bool → Bool

/-- Current reward: one for alpha, two for beta, and zero when in Y. -/
def reward (σ : Policy) (h : List Bool) : ℝ :=
  if state h then 0 else if σ h then 2 else 1

/-- Conditional probability of next state X, retaining the forced transition from Y. -/
noncomputable def probability (σ : Policy) (h : List Bool) : Set.Icc (0 : ℝ) 1 :=
  if state h then ⟨9 / 10, by constructor <;> norm_num⟩
  else if σ h then ⟨0, by constructor <;> norm_num⟩ else ⟨1, by constructor <;> norm_num⟩

/-- The newly observed state is retained alongside the complete preceding history. -/
def step (h : List Bool) (b : Bool) : List Bool := b :: h

/-- Exact optimal values of X and Y. -/
noncomputable def value (s : Bool) : ℝ := if s then 180 / 43 else 230 / 43

/-- Candidate values are nonnegative and uniformly bounded. -/
theorem value_bounds (s : Bool) : 0 ≤ value s ∧ value s ≤ 6 := by
  cases s <;> norm_num [value]

/-- Every policy's period rewards are nonnegative. -/
theorem reward_nonneg (σ : Policy) (h : List Bool) : 0 ≤ reward σ h := by
  cases hs : state h <;> cases ha : σ h <;> norm_num [reward, hs, ha]

/-- The exact Bellman inequality allows every full-history action prescription. -/
theorem bellman_bound (σ : Policy) (h : List Bool) :
    reward σ h + (4 / 5 : ℝ) *
      ((probability σ h : ℝ) * value (state (step h false)) +
        (1 - (probability σ h : ℝ)) * value (state (step h true))) ≤ value (state h) := by
  cases hs : state h <;> cases ha : σ h <;>
    simp only [reward, probability, hs, ha] <;> norm_num [state, step, value]

/-- Beta attains the Bellman bound at X; the transition at Y has no decision. -/
theorem bellman_equality (h : List Bool) :
    reward (fun _ => true) h + (4 / 5 : ℝ) *
      ((probability (fun _ => true) h : ℝ) * value (state (step h false)) +
        (1 - (probability (fun _ => true) h : ℝ)) * value (state (step h true))) =
      value (state h) := by
  cases hs : state h <;> simp only [reward, probability, hs] <;>
    norm_num [state, step, value]

/-- The competing alpha action is strictly suboptimal at X by exactly 3/43. -/
theorem alpha_gap : value false - (1 + (4 / 5 : ℝ) * value false) = 3 / 43 := by
  norm_num [value]

/-- Infinite discounted expectation series for an arbitrary history-dependent policy. -/
noncomputable def total (σ : Policy) (h : List Bool) : ℝ :=
  ∑' n, (4 / 5 : ℝ) ^ n * expectation (fun k => probability σ k) step n (reward σ) h

/-- Bellman verification bounds every history-dependent policy's infinite expected payoff. -/
theorem total_le (σ : Policy) (h : List Bool) : total σ h ≤ value (state h) :=
  BinaryControl.total_le _ _ (fun k => (probability σ k).property) (by norm_num)
    _ _ (reward_nonneg σ) (fun k => (value_bounds _).1) (bellman_bound σ) h

/-- The stationary beta policy attains the exact infinite values. -/
theorem beta_total (h : List Bool) : total (fun _ => true) h = value (state h) :=
  BinaryControl.total_eq _ _ (fun k => (probability (fun _ => true) k).property)
    (by norm_num) (by norm_num) _ _ (reward_nonneg _) (fun k => (value_bounds _).1)
    (fun k => (value_bounds _).2) bellman_equality h

/-- The payment observed on arriving at a new state was chosen from the preceding history. -/
def realizedReward (σ : Policy) : List Bool → ℝ
  | [] => 0
  | _ :: h => reward σ h

/-- Every realized payment is nonnegative. -/
theorem realizedReward_nonneg (σ : Policy) (h : List Bool) : 0 ≤ realizedReward σ h := by
  cases h with
  | nil => simp [realizedReward]
  | cons b h => exact reward_nonneg σ h

/-- The signal-independent immediate reward agrees with its conditional expected realization. -/
theorem mean_reward (σ : Policy) (h : List Bool) :
    (probability σ h : ℝ) * realizedReward σ (step h false) +
      (1 - (probability σ h : ℝ)) * realizedReward σ (step h true) = reward σ h := by
  simp only [realizedReward, step]
  ring

variable [MeasurableSpace (List Bool)] [MeasurableSingletonClass (List Bool)]

/-- Actual expected discounted reward under the controlled infinite path law. -/
noncomputable def expectedPayoff (σ : Policy) (h : List Bool) : ℝ≥0∞ :=
  ∫⁻ ω, pathPayoff (4 / 5) (realizedReward σ) ω ∂pathLaw (probability σ) step h

/-- The constructed path expectation equals the convergent finite-date calculation. -/
theorem expectedPayoff_eq (σ : Policy) (h : List Bool) :
    expectedPayoff σ h = ENNReal.ofReal (total σ h) := by
  have hs := rewards_summable _ _ (fun k => (probability σ k).property)
    (by norm_num : (0 : ℝ) ≤ 4 / 5) _ _ (reward_nonneg σ)
    (fun k => (value_bounds _).1) (bellman_bound σ) h
  have hm : (fun k => (probability σ k : ℝ) * realizedReward σ (step k false) +
      (1 - (probability σ k : ℝ)) * realizedReward σ (step k true)) = reward σ :=
    funext (mean_reward σ)
  have he := pathPayoff_expectation (probability σ) step (by norm_num : (0 : ℝ) ≤ 4 / 5)
    (realizedReward σ) (realizedReward_nonneg σ) h (by simpa only [hm] using hs)
  simpa only [hm, expectedPayoff, total] using he

/-- Problem 9: always choosing beta at X is optimal after every observed history. -/
theorem problem_9 (σ : Policy) (h : List Bool) :
    expectedPayoff σ h ≤ expectedPayoff (fun _ => true) h := by
  rw [expectedPayoff_eq, expectedPayoff_eq, beta_total]
  exact ENNReal.ofReal_le_ofReal (total_le σ h)

/-- The exact conditional optimal values are 230/43 at X and 180/43 at Y. -/
theorem problem_9_values (h : List Bool) :
    expectedPayoff (fun _ => true) (false :: h) = ENNReal.ofReal (230 / 43) ∧
    expectedPayoff (fun _ => true) (true :: h) = ENNReal.ofReal (180 / 43) := by
  simp [expectedPayoff_eq, beta_total, state, value]

end Kreps.DynamicChoice.RandomReturnControl
