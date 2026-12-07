/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.SignedOptimality

/-!
# The literal deterministic stopping history model

Kreps I, Appendix 6, pp. 497–499. There is one live history at each date. A pure
strategy specifies take or wait at every live history; after taking there are no
choices. Complete histories are the first decision index at which take occurs,
or never. Decision index n produces the book's take in period n + 1. Conditional
path laws, one-step transitions and their consistency are constructed explicitly.
-/

namespace Kreps.DynamicChoice

open MeasureTheory ProbabilityTheory

/-- The first live decision at or after t at which the strategy takes, if there is one. -/
noncomputable def firstTake (σ : ℕ → Bool) (t : ℕ) : Option ℕ := by
  classical
  exact if h : ∃ n, t ≤ n ∧ σ n = true then some (Nat.find h) else none

/-- A realized first-take index is no earlier than the current decision. -/
theorem firstTake_ge (σ : ℕ → Bool) (t n : ℕ) (h : firstTake σ t = some n) : t ≤ n := by
  classical
  unfold firstTake at h
  split_ifs at h with he
  · have hn := Option.some.inj h
    subst n
    exact (Nat.find_spec he).1

/-- Choosing take now makes the current date the first-take index. -/
theorem firstTake_now (σ : ℕ → Bool) (t : ℕ) (hσ : σ t = true) :
    firstTake σ t = some t := by
  classical
  have he : ∃ n, t ≤ n ∧ σ n = true := ⟨t, le_rfl, hσ⟩
  rw [firstTake, dite_eq_left he]
  congr 1
  exact le_antisymm (Nat.find_min' he ⟨le_rfl, hσ⟩) (Nat.find_spec he).1

/-- Waiting now leaves exactly the first-take outcome of the next decision. -/
theorem firstTake_wait (σ : ℕ → Bool) (t : ℕ) (hσ : σ t = false) :
    firstTake σ t = firstTake σ (t + 1) := by
  classical
  have he : (∃ n, t ≤ n ∧ σ n = true) ↔ ∃ n, t + 1 ≤ n ∧ σ n = true := by
    constructor
    · rintro ⟨n, hn, hs⟩
      refine ⟨n, ?_, hs⟩
      have hne : t ≠ n := by intro h; subst n; simp [hσ] at hs
      omega
    · rintro ⟨n, hn, hs⟩
      exact ⟨n, by omega, hs⟩
  by_cases h : ∃ n, t ≤ n ∧ σ n = true
  · have h' := he.mp h
    rw [firstTake, dite_eq_left h, firstTake, dite_eq_left h']
    congr 1
    apply le_antisymm
    · exact Nat.find_min' h ⟨by have := (Nat.find_spec h').1; omega, (Nat.find_spec h').2⟩
    · apply Nat.find_min' h'
      refine ⟨?_, (Nat.find_spec h).2⟩
      have hn := (Nat.find_spec h).1
      have hs := (Nat.find_spec h).2
      have hne : t ≠ Nat.find h := by intro hh; rw [← hh, hσ] at hs; contradiction
      omega
  · have h' : ¬ ∃ n, t + 1 ≤ n ∧ σ n = true := fun hh => h (he.mpr hh)
    rw [firstTake, dite_eq_right h, firstTake, dite_eq_right h']

/-- The never-take strategy has the never-take complete history at every live date. -/
theorem firstTake_never (t : ℕ) : firstTake (fun _ => false) t = none := by
  classical
  simp [firstTake]

/-- Taking at a prescribed future decision realizes that exact complete history. -/
theorem firstTake_prescribed (t n : ℕ) (hn : t ≤ n) :
    firstTake (fun k => decide (k = n)) t = some n := by
  classical
  have he : ∃ k, t ≤ k ∧ decide (k = n) = true := ⟨n, hn, by simp⟩
  rw [firstTake, dite_eq_left he]
  congr 1
  simpa only [decide_eq_true_eq] using (Nat.find_spec he).2

/-- Before date t the observation is either still waiting or an earlier take index. -/
def stopObservation (t : ℕ) : Option ℕ → Option (Fin t)
  | none => none
  | some n => if h : n < t then some ⟨n, h⟩ else none

/-- An outcome chosen from a live history preserves that history's earlier waits. -/
theorem stopObservation_firstTake (σ : ℕ → Bool) (t : ℕ) :
    stopObservation t (firstTake σ t) = none := by
  cases he : firstTake σ t with
  | none => rfl
  | some n =>
      have hn := firstTake_ge σ t n he
      simp [stopObservation, Nat.not_lt.mpr hn]

/-- The conditional complete history after a live or previously stopped observation. -/
noncomputable def stoppingOutcome (σ : ℕ → Bool) (t : ℕ) : Option (Fin t) → Option ℕ
  | none => firstTake σ t
  | some n => some n.val

/-- Conditional complete histories agree with the current observation. -/
theorem stoppingOutcome_support (σ : ℕ → Bool) (t : ℕ) (h : Option (Fin t)) :
    stopObservation t (stoppingOutcome σ t h) = h := by
  cases h with
  | none => exact stopObservation_firstTake σ t
  | some n => simp [stoppingOutcome, stopObservation, n.isLt]

/-- Taking now records the current take index at the next date. -/
theorem stopObservation_next_take (σ : ℕ → Bool) (t : ℕ) (hσ : σ t = true) :
    stopObservation (t + 1) (firstTake σ t) = some ⟨t, by omega⟩ := by
  rw [firstTake_now σ t hσ]
  simp [stopObservation]

/-- Waiting now leaves the next observation live. -/
theorem stopObservation_next_wait (σ : ℕ → Bool) (t : ℕ) (hσ : σ t = false) :
    stopObservation (t + 1) (firstTake σ t) = none := by
  rw [firstTake_wait σ t hσ]
  exact stopObservation_firstTake σ (t + 1)

/-- Recomputing a strategy's path after one realized transition gives the same complete history. -/
theorem stoppingOutcome_consistent (σ : ℕ → Bool) (t : ℕ) (h : Option (Fin t)) :
    stoppingOutcome σ (t + 1) (stopObservation (t + 1) (stoppingOutcome σ t h)) =
      stoppingOutcome σ t h := by
  cases h with
  | none =>
      change stoppingOutcome σ (t + 1) (stopObservation (t + 1) (firstTake σ t)) = _
      cases hs : σ t with
      | false => rw [stopObservation_next_wait σ t hs]; exact (firstTake_wait σ t hs).symm
      | true =>
          rw [stopObservation_next_take σ t hs]
          exact (firstTake_now σ t hs).symm
  | some n =>
      simp only [stoppingOutcome]
      simp [stopObservation, show n.val < t + 1 by omega]

variable [MeasurableSpace (Option ℕ)] [MeasurableSingletonClass (Option ℕ)]
  [∀ t, MeasurableSpace (Option (Fin t))]
  [∀ t, MeasurableSingletonClass (Option (Fin t))]

/-- The stopping problem's actual deterministic path and transition probability kernels. -/
noncomputable def stoppingProblem :
    SignedPathProblem (Option ℕ) (fun t => Option (Fin t)) (ℕ → Bool) where
  path := fun σ t => Kernel.deterministic (stoppingOutcome σ t) (measurable_of_countable _)
  next := fun σ t => Kernel.deterministic
    (fun h => stopObservation (t + 1) (stoppingOutcome σ t h)) (measurable_of_countable _)
  path_probability := fun _ _ => inferInstance
  next_probability := fun _ _ => inferInstance
  history := stopObservation
  history_measurable := fun _ => measurable_of_countable _
  support := fun σ t h => by
    rw [Kernel.deterministic_apply]
    exact (ae_eq_dirac (a := stoppingOutcome σ t h) (stopObservation t)).mono
      fun _ he => he.trans (stoppingOutcome_support σ t h)
  tower := fun σ t => by
    rw [Kernel.deterministic_comp_deterministic]
    congr 1
    funext h
    exact stoppingOutcome_consistent σ t h

omit [MeasurableSpace (Option ℕ)] [MeasurableSingletonClass (Option ℕ)]
  [∀ t, MeasurableSpace (Option (Fin t))]
  [∀ t, MeasurableSingletonClass (Option (Fin t))] in
/-- A Dirac law evaluates every extended payoff exactly, including infinite endpoints. -/
theorem extendedExpectation_dirac {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (u : Ω → EReal) (ω : Ω) :
    extendedExpectation (Measure.dirac ω) u = u ω := by
  calc
    _ = extendedExpectation (Measure.dirac ω) (fun _ => u ω) :=
      extendedExpectation_congr_ae _ (ae_eq_dirac (a := ω) u)
    _ = _ := extendedExpectation_const_ereal _ _

/-- The conditional stopping value is the utility of its explicitly constructed complete history. -/
theorem stoppingProblem_value (u : Option ℕ → EReal) (σ : ℕ → Bool) (t : ℕ)
    (h : Option (Fin t)) :
    signedPathValue stoppingProblem u σ t h = u (stoppingOutcome σ t h) := by
  unfold signedPathValue stoppingProblem
  rw [Kernel.deterministic_apply, extendedExpectation_dirac]

/-- One-step expected continuation values are evaluated at the actual next history. -/
theorem stoppingProblem_next (t : ℕ) (v : Option (Fin (t + 1)) → EReal)
    (σ : ℕ → Bool) (h : Option (Fin t)) :
    extendedExpectation (stoppingProblem.next σ t h) v =
      v (stopObservation (t + 1) (stoppingOutcome σ t h)) := by
  change extendedExpectation (Measure.dirac _) v = _
  exact extendedExpectation_dirac v _

end Kreps.DynamicChoice
