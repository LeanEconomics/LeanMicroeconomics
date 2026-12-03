/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.DiscreteExpectation

/-!
# The principle of optimality for contingent strategies

Kreps I, Appendix 6, pp. 491–497. The interface below isolates the conditional
expectation recursion and contingent pasting needed in the book's proof of Bellman's
equation. Histories and strategy spaces can be infinite. Values may be positive infinity.
The Bellman equation is derived from these primitive consistency and pasting laws.

This module covers discrete transition laws and nonnegative extended utility. Constructing
these laws from path measures, and the negative-utility case, are separate obligations.
-/

namespace Kreps.DynamicChoice

open scoped ENNReal

variable {H P : Type*}

/-- Strategy values, next-history probabilities, the tower law and contingent strategy pasting. -/
structure DiscreteDecisionProblem (H P : Type*) where
  value : P → ℕ → H → ℝ≥0∞
  transition : P → ℕ → H → H → ℝ≥0∞
  probability : ∀ σ t h, ∑' k, transition σ t h k = 1
  tower : ∀ σ t h, value σ t h =
    discreteExpectation (transition σ t h) (value σ (t + 1))
  paste : ∀ π t h (continuation : H → P), ∃ σ,
    value σ t h = discreteExpectation (transition π t h)
      (fun k => value (continuation k) (t + 1) k)

/-- The supremum over all feasible strategies, whether or not it is attained. -/
noncomputable def optimalValue (D : DiscreteDecisionProblem H P) (t : ℕ) (h : H) : ℝ≥0∞ :=
  ⨆ σ, D.value σ t h

/-- One round of conditional expectation using a specified strategy's action. -/
noncomputable def oneStep (D : DiscreteDecisionProblem H P) (σ : P) (t : ℕ)
    (f : H → ℝ≥0∞) (h : H) : ℝ≥0∞ := discreteExpectation (D.transition σ t h) f

/-- Every strategy's value is bounded by the supremum over strategies. -/
theorem value_le_optimal (D : DiscreteDecisionProblem H P) (σ : P) (t : ℕ) (h : H) :
    D.value σ t h ≤ optimalValue D t h := le_iSup (fun π => D.value π t h) σ

/-- **Proposition A6.1**, nonnegative discrete form, allowing unattained suprema. -/
theorem bellman_nonnegative [Nonempty P] (D : DiscreteDecisionProblem H P) (t : ℕ) (h : H) :
    optimalValue D t h = ⨆ σ, oneStep D σ t (optimalValue D (t + 1)) h := by
  apply le_antisymm
  · apply iSup_le
    intro σ
    rw [D.tower σ t h]
    exact le_iSup_of_le σ (discreteExpectation_mono _ fun k => value_le_optimal D σ _ k)
  · apply iSup_le
    intro π
    unfold oneStep optimalValue
    rw [contingent_expectation_sup]
    apply iSup_le
    intro c
    obtain ⟨σ, hσ⟩ := D.paste π t h c
    rw [← hσ]
    exact le_iSup (fun π => D.value π t h) σ

/-- A strategy is optimal from every history and every date. -/
def EverywhereOptimal (D : DiscreteDecisionProblem H P) (σ : P) : Prop :=
  ∀ t h, D.value σ t h = optimalValue D t h

/-- **Definition A6.2**. A conserving strategy preserves the optimal continuation value. -/
def Conserving (D : DiscreteDecisionProblem H P) (σ : P) : Prop :=
  ∀ t h, optimalValue D t h = oneStep D σ t (optimalValue D (t + 1)) h

/-- **Definition A6.3**. The strategy's own value solves the Bellman maximization. -/
def Unimprovable (D : DiscreteDecisionProblem H P) (σ : P) : Prop :=
  ∀ t h, D.value σ t h = ⨆ π, oneStep D π t (D.value σ (t + 1)) h

/-- **Proposition A6.4**. Everywhere-optimal strategies are conserving and unimprovable. -/
theorem optimal_conserving_unimprovable [Nonempty P] (D : DiscreteDecisionProblem H P)
    {σ : P} (hσ : EverywhereOptimal D σ) : Conserving D σ ∧ Unimprovable D σ := by
  have he : ∀ t, D.value σ t = optimalValue D t := fun t => funext (hσ t)
  constructor
  · intro t h
    rw [← hσ t h, D.tower, he]
    rfl
  · intro t h
    rw [he, he, bellman_nonnegative]

/-- Unimprovability is precisely the absence of a profitable one-period deviation. -/
theorem unimprovable_iff_oneStep (D : DiscreteDecisionProblem H P) (σ : P) :
    Unimprovable D σ ↔ ∀ π t h, oneStep D π t (D.value σ (t + 1)) h ≤ D.value σ t h := by
  constructor
  · intro h π t hst
    rw [h t hst]
    exact le_iSup (fun τ => oneStep D τ t (D.value σ (t + 1)) hst) π
  · intro h t hst
    apply le_antisymm
    · rw [D.tower σ t hst]
      exact le_iSup (fun τ => oneStep D τ t (D.value σ (t + 1)) hst) σ
    · exact iSup_le fun π => h π t hst

/-- Iterating the transition law for a finite number of rounds. -/
noncomputable def transitionIterate (D : DiscreteDecisionProblem H P) (σ : P) :
    ℕ → ℕ → (H → ℝ≥0∞) → H → ℝ≥0∞
  | 0, _, f => f
  | n + 1, t, f => oneStep D σ t (transitionIterate D σ n (t + 1) f)

/-- Finite transition iteration preserves inequalities. -/
theorem transitionIterate_mono (D : DiscreteDecisionProblem H P) (σ : P) (n t : ℕ)
    {f g : H → ℝ≥0∞} (h : f ≤ g) :
    transitionIterate D σ n t f ≤ transitionIterate D σ n t g := by
  induction n generalizing t with
  | zero => exact h
  | succ n ih => exact fun _ => discreteExpectation_mono _ (ih _)

/-- The tower law iterates for any finite horizon. -/
theorem value_transitionIterate (D : DiscreteDecisionProblem H P) (σ : P) (n t : ℕ) :
    D.value σ t = transitionIterate D σ n t (D.value σ (t + n)) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
      funext h
      rw [D.tower σ t h, ih (t + 1)]
      simp [transitionIterate, oneStep, Nat.add_comm, Nat.add_left_comm]

/-- Equation A6.3. Conserving preserves optimal value through every finite number of rounds. -/
theorem conserving_transitionIterate (D : DiscreteDecisionProblem H P) {σ : P}
    (hσ : Conserving D σ) (n t : ℕ) :
    optimalValue D t = transitionIterate D σ n t (optimalValue D (t + n)) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
      funext h
      rw [hσ t h, ih (t + 1)]
      simp [transitionIterate, Nat.add_comm, Nat.add_left_comm]

/-- Equation A6.4. No finite block of deviations improves an unimprovable strategy. -/
theorem unimprovable_transitionIterate (D : DiscreteDecisionProblem H P) {σ : P}
    (hσ : Unimprovable D σ) (π : P) (n t : ℕ) :
    transitionIterate D π n t (D.value σ (t + n)) ≤ D.value σ t := by
  induction n generalizing t with
  | zero => exact le_rfl
  | succ n ih =>
      intro h
      have hnext : transitionIterate D π n (t + 1) (D.value σ (t + (n + 1))) ≤
          D.value σ (t + 1) := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (t + 1)
      exact (discreteExpectation_mono _ hnext).trans
        ((unimprovable_iff_oneStep D σ).mp hσ π t h)

/-- **Proposition A6.5**, conserving direction with a common terminal payoff. -/
theorem conserving_optimal_finite (D : DiscreteDecisionProblem H P) {σ : P}
    (hσ : Conserving D σ) (T : ℕ) (terminal : H → ℝ≥0∞)
    (hT : ∀ π, D.value π T = terminal) {t : ℕ} (ht : t ≤ T) :
    D.value σ t = optimalValue D t := by
  let : Nonempty P := ⟨σ⟩
  have hopt : optimalValue D T = terminal := by
    funext h
    simp [optimalValue, hT]
  rw [value_transitionIterate D σ (T - t) t,
    conserving_transitionIterate D hσ (T - t) t, Nat.add_sub_of_le ht, hT, hopt]

/-- **Proposition A6.5**, unimprovable direction with a common terminal payoff. -/
theorem unimprovable_optimal_finite (D : DiscreteDecisionProblem H P) {σ : P}
    (hσ : Unimprovable D σ) (T : ℕ) (terminal : H → ℝ≥0∞)
    (hT : ∀ π, D.value π T = terminal) {t : ℕ} (ht : t ≤ T) :
    D.value σ t = optimalValue D t := by
  funext h
  apply le_antisymm (value_le_optimal D σ t h)
  apply iSup_le
  intro π
  have he := unimprovable_transitionIterate D hσ π (T - t) t h
  rw [Nat.add_sub_of_le ht, hT σ] at he
  have hp := congrFun (value_transitionIterate D π (T - t) t) h
  rw [Nat.add_sub_of_le ht, hT π] at hp
  exact hp.trans_le he

end Kreps.DynamicChoice
