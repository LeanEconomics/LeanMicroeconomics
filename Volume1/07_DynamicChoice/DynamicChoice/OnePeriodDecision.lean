/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.PrincipleOfOptimality

/-!
# A concrete instance of the contingent-strategy interface

A decision maker chooses an outcome at time zero and then remains in the terminal
history. This verifies the probability, tower and pasting requirements directly.
It also connects the abstract Bellman supremum to ordinary maximization over outcomes.
-/

namespace Kreps.DynamicChoice

open scoped ENNReal

variable {H : Type*}

/-- Choose an outcome at date zero, then receive its fixed terminal utility forever. -/
noncomputable def onePeriodProblem (u : H → ℝ≥0∞) : DiscreteDecisionProblem H (H → H) := by
  classical
  exact {
    value := fun σ t h => if t = 0 then u (σ h) else u h
    transition := fun σ t h k => if k = (if t = 0 then σ h else h) then 1 else 0
    probability := by
      intro σ t h
      simp
    tower := by
      intro σ t h
      rw [discreteExpectation_point]
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]
      split_ifs <;> rfl
    paste := by
      intro π t h c
      refine ⟨π, ?_⟩
      rw [discreteExpectation_point]
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]
      split_ifs <;> rfl
  }

/-- The time-zero Bellman value is precisely the supremum of outcome utilities. -/
theorem onePeriod_initial_value (u : H → ℝ≥0∞) (h : H) :
    optimalValue (onePeriodProblem u) 0 h = ⨆ x, u x := by
  change (⨆ σ : H → H, u (σ h)) = ⨆ x, u x
  apply le_antisymm
  · exact iSup_le fun σ => le_iSup u (σ h)
  · exact iSup_le fun x => le_iSup_of_le (fun _ => x) le_rfl

/-- Every strategy has the same value after the initial decision. -/
theorem onePeriod_terminal_value (u : H → ℝ≥0∞) {t : ℕ} (ht : t ≠ 0) (h : H) :
    optimalValue (onePeriodProblem u) t h = u h := by
  let : Nonempty (H → H) := ⟨id⟩
  simp [optimalValue, onePeriodProblem, ht]

/-- An outcome maximizing utility induces an everywhere-optimal complete strategy. -/
theorem onePeriod_optimal (u : H → ℝ≥0∞) (x : H) (hx : ∀ y, u y ≤ u x) :
    EverywhereOptimal (onePeriodProblem u) (fun _ => x) := by
  intro t h
  by_cases ht : t = 0
  · subst t
    rw [onePeriod_initial_value]
    change u x = ⨆ y, u y
    exact le_antisymm (le_iSup u x) (iSup_le hx)
  · rw [onePeriod_terminal_value u ht]
    simp [onePeriodProblem, ht]

/-- The nontrivial two-outcome model realizes optimal, conserving and unimprovable behavior. -/
theorem binary_onePeriod_example :
    EverywhereOptimal (onePeriodProblem (fun b : Bool => if b then 1 else 0))
        (fun _ => true) ∧
      Conserving (onePeriodProblem (fun b : Bool => if b then 1 else 0)) (fun _ => true) ∧
      Unimprovable (onePeriodProblem (fun b : Bool => if b then 1 else 0)) (fun _ => true) := by
  have ho := onePeriod_optimal (fun b : Bool => if b then (1 : ℝ≥0∞) else 0) true
    (by intro b; cases b <;> simp)
  exact ⟨ho, optimal_conserving_unimprovable _ ho⟩

end Kreps.DynamicChoice
