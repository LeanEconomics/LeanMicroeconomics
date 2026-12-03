/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.InformationTree
import TimeAndUncertainty.Viability

/-!
# Subjective expected utility on the information tree

Kreps I, Problem 16.3, p. 433. Utility evaluates each realized time path and sums
against finite subjective probabilities. A contingency's probability is the total
probability of its information cell. Updating one contingent bundle updates exactly
one date in the paths of states in that cell, and changes no other state path.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {Ω K : Type*} {T : ℕ}

/-- The date-tagged information contingency reached by a state at a given date. -/
def stateContingency (I : InformationStructure Ω T) (ω : Ω) (t : Fin (T + 1)) :
    Contingency I := ⟨t, Quotient.mk _ ω⟩

/-- A state belongs to a contingency precisely when its date-tagged cell is that contingency. -/
def InCell (I : InformationStructure Ω T) (n : Contingency I) (ω : Ω) : Prop :=
  stateContingency I ω n.1 = n

/-- Realized consumption through time in one state of nature. -/
def statePath (I : InformationStructure Ω T) (x : Contingency I → K → ℝ) (ω : Ω) :
    Fin (T + 1) → K → ℝ := fun t => x (stateContingency I ω t)

/-- A noncontingent time path, consumed identically in all states of nature. -/
def commonHistory (I : InformationStructure Ω T) (b : Fin (T + 1) → K → ℝ) :
    Contingency I → K → ℝ := fun n => b n.1

/-- Every state realizes the given common time path. -/
theorem statePath_commonHistory (I : InformationStructure Ω T)
    (b : Fin (T + 1) → K → ℝ) (ω : Ω) : statePath I (commonHistory I b) ω = b := rfl

open Classical in
/-- Replace consumption at one date-tagged information contingency. -/
noncomputable def replaceContingency (I : InformationStructure Ω T)
    (x : Contingency I → K → ℝ) (n : Contingency I) (v : K → ℝ) :
    Contingency I → K → ℝ := Function.update x n v

open Classical in
/-- A replacement changes the corresponding date in precisely its information cell's states. -/
theorem statePath_replaceContingency (I : InformationStructure Ω T)
    (x : Contingency I → K → ℝ) (n : Contingency I) (v : K → ℝ) (ω : Ω) :
    statePath I (replaceContingency I x n v) ω =
      if InCell I n ω then Function.update (statePath I x ω) n.1 v else statePath I x ω := by
  classical
  funext t
  by_cases ht : t = n.1
  · subst t
    by_cases hc : InCell I n ω
    · simp only [hc, ite_true, Function.update_self]
      change Function.update x n v (stateContingency I ω n.1) = v
      rw [show stateContingency I ω n.1 = n from hc]
      simp
    · simp only [hc, ite_false]
      exact Function.update_of_ne hc v x
  · have hn : stateContingency I ω t ≠ n := by
      intro he
      exact ht (congrArg Sigma.fst he)
    by_cases hc : InCell I n ω <;>
      simp [statePath, replaceContingency, hc, hn, ht]

/-- Agreement away from a contingency identifies a plan as that contingency's replacement. -/
theorem eq_replaceContingency (I : InformationStructure Ω T)
    {x z : Contingency I → K → ℝ} {n : Contingency I}
    (hs : ∀ m, m ≠ n → z m = x m) : z = replaceContingency I x n (z n) := by
  classical
  funext m
  by_cases hm : m = n
  · subst m
    simp [replaceContingency]
  · simp [replaceContingency, hm, hs m hm]

variable [Fintype Ω]

/-- The source's subjective expected utility of a full contingent-consumption plan. -/
def expectedUtility (I : InformationStructure Ω T) (p : Ω → ℝ)
    (U : (Fin (T + 1) → K → ℝ) → ℝ) (x : Contingency I → K → ℝ) : ℝ :=
  ∑ ω, p ω * U (statePath I x ω)

open Classical in
/-- Total subjective probability of the information cell at this contingency. -/
noncomputable def cellProbability (I : InformationStructure Ω T) (p : Ω → ℝ)
    (n : Contingency I) : ℝ := ∑ ω, if InCell I n ω then p ω else 0

/-- Nonnegative state probabilities give nonnegative contingency probabilities. -/
theorem cellProbability_nonnegative (I : InformationStructure Ω T) {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (n : Contingency I) : 0 ≤ cellProbability I p n := by
  classical
  apply Finset.sum_nonneg
  intro ω _
  split_ifs
  · exact hp ω
  · exact le_rfl

/-- A positive cell probability supplies a state in that cell with strictly positive probability. -/
theorem positive_state_in_cell (I : InformationStructure Ω T) {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) {n : Contingency I} (hn : 0 < cellProbability I p n) :
    ∃ ω, InCell I n ω ∧ 0 < p ω := by
  classical
  by_contra he
  push Not at he
  have hz : cellProbability I p n = 0 := by
    apply Finset.sum_eq_zero
    intro ω _
    by_cases hc : InCell I n ω
    · have hpz : p ω = 0 := le_antisymm (he ω hc) (hp ω)
      simp [hc, hpz]
    · simp [hc]
  linarith

open Classical in
/-- For a common baseline path, the gain from one contingent replacement is its
cell probability times the gain in the corresponding time path. -/
theorem expectedUtility_common_replacement (I : InformationStructure Ω T) (p : Ω → ℝ)
    (U : (Fin (T + 1) → K → ℝ) → ℝ) (b : Fin (T + 1) → K → ℝ)
    (n : Contingency I) (v : K → ℝ) :
    expectedUtility I p U (replaceContingency I (commonHistory I b) n v) -
      expectedUtility I p U (commonHistory I b) =
      cellProbability I p n * (U (Function.update b n.1 v) - U b) := by
  classical
  simp only [expectedUtility, statePath_replaceContingency, statePath_commonHistory,
    cellProbability, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hc : InCell I n ω <;> simp [hc, mul_sub]

end Kreps.TimeAndUncertainty
