/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Priors on a finite state space

Several examples of Chapters 4, 6 and 12 have finitely many states. A `Prior` is a probability on a
finite set given by its weights; `prob` is the probability of an event, and `condProb` is Bayes'
rule. The facts proved here are the ones the examples use, including the statement of
Section 12.1.2 that updating never turns a zero probability into a positive one.
-/

namespace Gilboa.StatesEvidence

/-- A probability on a finite set of states, given by the weight of each state. -/
structure Prior (S : Type*) [Fintype S] where
  weight : S → ℝ
  weight_nonneg : ∀ s, 0 ≤ weight s
  weight_sum : ∑ s, weight s = 1

namespace Prior

variable {S : Type*} [Fintype S]

/-- The probability of an event: the sum of the weights of its states. -/
def prob (P : Prior S) (A : S → Prop) [DecidablePred A] : ℝ := ∑ s with A s, P.weight s

/-- The probability of `A` given `B` (Bayes' rule); it is `0` when `B` has probability zero. -/
noncomputable def condProb (P : Prior S) (A B : S → Prop) [DecidablePred A] [DecidablePred B] :
    ℝ := P.prob (fun s ↦ A s ∧ B s) / P.prob B

/-- The expected value of a payoff that depends on the state. -/
def expect (P : Prior S) (u : S → ℝ) : ℝ := ∑ s, P.weight s * u s

theorem prior_prob_eq_sum_ite (P : Prior S) (A : S → Prop) [DecidablePred A] :
    P.prob A = ∑ s, if A s then P.weight s else 0 := by
  rw [prob, Finset.sum_filter]

theorem prior_prob_nonneg (P : Prior S) (A : S → Prop) [DecidablePred A] : 0 ≤ P.prob A :=
  Finset.sum_nonneg fun s _ ↦ P.weight_nonneg s

theorem prior_prob_mono (P : Prior S) {A B : S → Prop} [DecidablePred A] [DecidablePred B]
    (h : ∀ s, A s → B s) : P.prob A ≤ P.prob B := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun s _ _ ↦ P.weight_nonneg s
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  exact h s hs

theorem prior_prob_true (P : Prior S) : P.prob (fun _ ↦ True) = 1 := by
  simp [prob, P.weight_sum]

theorem prior_prob_le_one (P : Prior S) (A : S → Prop) [DecidablePred A] : P.prob A ≤ 1 :=
  (P.prior_prob_mono fun _ _ ↦ trivial).trans_eq P.prior_prob_true

theorem prior_prob_congr (P : Prior S) {A B : S → Prop} [DecidablePred A] [DecidablePred B]
    (h : ∀ s, A s ↔ B s) : P.prob A = P.prob B :=
  le_antisymm (P.prior_prob_mono fun s ↦ (h s).1) (P.prior_prob_mono fun s ↦ (h s).2)

/-- Splitting an event by a second one. -/
theorem prior_prob_split (P : Prior S) (A B : S → Prop) [DecidablePred A] [DecidablePred B] :
    P.prob A = P.prob (fun s ↦ A s ∧ B s) + P.prob (fun s ↦ A s ∧ ¬ B s) := by
  simp only [prior_prob_eq_sum_ite, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hA : A s <;> by_cases hB : B s <;> simp [hA, hB]

theorem prior_prob_not (P : Prior S) (A : S → Prop) [DecidablePred A] :
    P.prob (fun s ↦ ¬ A s) = 1 - P.prob A := by
  have h := P.prior_prob_split (fun _ ↦ True) A
  rw [P.prior_prob_true, P.prior_prob_congr (B := A) (by simp),
    P.prior_prob_congr (A := fun s ↦ True ∧ ¬ A s) (B := fun s ↦ ¬ A s) (by simp)] at h
  linarith

theorem prior_condProb_nonneg (P : Prior S) (A B : S → Prop) [DecidablePred A]
    [DecidablePred B] : 0 ≤ P.condProb A B :=
  div_nonneg (P.prior_prob_nonneg _) (P.prior_prob_nonneg _)

/-- **No learning from a zero prior** (Gilboa, p. 163). An event of prior probability zero has
posterior probability zero, whatever is observed. -/
theorem claim_12_1_2_zero_stays_zero (P : Prior S) (A B : S → Prop) [DecidablePred A]
    [DecidablePred B] (hA : P.prob A = 0) : P.condProb A B = 0 := by
  have h : P.prob (fun s ↦ A s ∧ B s) = 0 :=
    le_antisymm ((P.prior_prob_mono fun s hs ↦ hs.1).trans_eq hA) (P.prior_prob_nonneg _)
  rw [condProb, h, zero_div]

end Prior

end Gilboa.StatesEvidence
