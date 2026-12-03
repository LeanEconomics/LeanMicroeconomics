/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.MartingalePricing
import TimeAndUncertainty.InformationStateClaims

/-!
# Martingale probabilities on the original information structure

Kreps I, Problem 16.11, pp. 435–436. The terminal-state equivalence from
InformationStateClaims transports probabilities back to the original states of
nature. Subtree mass is proved equal to cellProbability, and immediate successors
are proved to occur at exactly the next date. The conditional expectation is the
finite sum of next-cell values weighted by their conditional probabilities.
The final theorems use the original information partitions and market definitions.
-/

namespace Kreps.TimeAndUncertainty

variable {N S : Type*} [Fintype N] [Fintype S]

omit [Fintype N] [Fintype S] in
/-- An original state belongs to a contingency exactly when that contingency is ancestral to its
terminal node. -/
theorem information_ancestry_iff_cell {Ω : Type*} {t : ℕ}
    (I : InformationStructure Ω t) (ω₀ ω : Ω) (n : Contingency I) :
    n ∈ ancestry (informationEventTree I ω₀) (stateContingency I ω (Fin.last t)) ↔
      InCell I n ω := by
  constructor
  · exact inCell_of_state_ancestor I ω₀ ω
  · intro hn
    have h := stateContingency_ancestor I ω₀ ω (Fin.le_last n.1)
    rw [show stateContingency I ω n.1 = n from hn] at h
    exact h

omit [Fintype N] [Fintype S] in
open Classical in
/-- The abstract tree mass is exactly the original information-cell probability. -/
theorem terminalSum_information_cell {Ω : Type*} [Fintype Ω] {t : ℕ}
    (I : InformationStructure Ω t) (ω₀ : Ω) (p : Ω → ℝ) (n : Contingency I) :
    terminalSum (informationEventTree I ω₀) (fun s => p (terminalStateEquiv I ω₀ s)) n =
      cellProbability I p n := by
  classical
  unfold terminalSum cellProbability
  rw [← (terminalStateEquiv I ω₀).symm.sum_comp]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Equiv.apply_symm_apply]
  change (if n ∈ ancestry _ (stateContingency I s (Fin.last t)) then p s else 0) = _
  simp only [information_ancestry_iff_cell]

omit [Fintype N] [Fintype S] in
/-- An immediate successor in the information tree occurs at exactly the next date. -/
theorem information_successor_date {Ω : Type*} {t : ℕ}
    (I : InformationStructure Ω t) (ω₀ : Ω) (n : Contingency I)
    (q : ImmediateSuccessor (informationEventTree I ω₀) n) : q.val.1.val = n.1.val + 1 := by
  have h := q.property
  change informationPredecessor I q.val = some n at h
  unfold informationPredecessor at h
  split_ifs at h with hp
  have he := congrArg (fun c : Contingency I => c.1.val) (Option.some.inj h)
  change q.val.1.val - 1 = n.1.val at he
  omega

open Classical in
/-- The book's conditional-mean equations on original states and next-date information cells,
with full support. -/
def StateMartingaleDistribution {Ω : Type*} [Fintype Ω] {t : ℕ}
    (I : InformationStructure Ω t) (ω₀ : Ω) (A : Securities (Contingency I) S)
    (p : Ω → ℝ) : Prop :=
  (∀ ω, 0 < p ω) ∧ (∑ ω, p ω) = 1 ∧
    ∀ n : Contingency I, n.1 ≠ Fin.last t → ∀ s,
      securityProcess (informationEventTree I ω₀) A s n =
        (∑ q : ImmediateSuccessor (informationEventTree I ω₀) n,
          cellProbability I p q.val * securityProcess (informationEventTree I ω₀) A s q.val) /
            cellProbability I p n

omit [Fintype N] [Fintype S] in
open Classical in
/-- Relabeling original states as terminal contingencies preserves the full martingale
characterization. -/
theorem stateMartingaleDistribution_iff {Ω : Type*} [Fintype Ω] {t : ℕ}
    (I : InformationStructure Ω t) (ω₀ : Ω) (A : Securities (Contingency I) S) (p : Ω → ℝ) :
    StateMartingaleDistribution I ω₀ A p ↔
      MartingaleDistribution (informationEventTree I ω₀) A
        (fun s => p (terminalStateEquiv I ω₀ s)) := by
  classical
  have hpos : (∀ s, 0 < p (terminalStateEquiv I ω₀ s)) ↔ ∀ ω, 0 < p ω := by
    constructor
    · intro h ω
      simpa only [Equiv.apply_symm_apply] using h ((terminalStateEquiv I ω₀).symm ω)
    · intro h s
      exact h _
  simp only [StateMartingaleDistribution, MartingaleDistribution, hpos,
    (terminalStateEquiv I ω₀).sum_comp, terminalSum_information_cell, information_terminal_iff]
  congr! 8
  ext
  simp

omit [Fintype N] in
open Classical in
/-- The viability characterization on the book's primitive states and refining information
partitions. -/
theorem problem_16_11_states_viability {Ω : Type*} [Fintype Ω] {t : ℕ}
    (I : InformationStructure Ω t) (ω₀ : Ω) (A : Securities (Contingency I) S) {bond : S}
    (hA : UnitBondMarket (informationEventTree I ω₀) A bond) :
    Viable A ↔ ∃ p : Ω → ℝ, StateMartingaleDistribution I ω₀ A p := by
  rw [problem_16_11_viability (informationEventTree I ω₀) A hA]
  constructor
  · rintro ⟨μ, hμ⟩
    refine ⟨fun ω => μ ((terminalStateEquiv I ω₀).symm ω), ?_⟩
    apply (stateMartingaleDistribution_iff I ω₀ A _).mpr
    simpa only [Equiv.symm_apply_apply] using hμ
  · rintro ⟨p, hp⟩
    exact ⟨_, (stateMartingaleDistribution_iff I ω₀ A p).mp hp⟩

omit [Fintype N] in
open Classical in
/-- The uniqueness/completeness equivalence on original states of nature, preserving the
original transfer dimension. -/
theorem problem_16_11_states_completeness {Ω : Type*} [Fintype Ω] {t : ℕ}
    (I : InformationStructure Ω t) (ω₀ : Ω) (A : Securities (Contingency I) S) {bond : S}
    (hA : UnitBondMarket (informationEventTree I ω₀) A bond) (hv : Viable A) :
    Module.finrank ℝ (transferSpace A) = Fintype.card (Contingency I) - 1 ↔
      ∃! p : Ω → ℝ, StateMartingaleDistribution I ω₀ A p := by
  constructor
  · intro hd
    obtain ⟨p, hp⟩ := (problem_16_11_states_viability I ω₀ A hA).mp hv
    refine ⟨p, hp, ?_⟩
    intro q hq
    have he := complete_martingaleDistribution_unique _ A hA hd
      ((stateMartingaleDistribution_iff I ω₀ A q).mp hq)
      ((stateMartingaleDistribution_iff I ω₀ A p).mp hp)
    funext ω
    simpa only [Equiv.apply_symm_apply] using congrFun he ((terminalStateEquiv I ω₀).symm ω)
  · rintro ⟨p, hp, hu⟩
    apply unique_martingaleDistribution_complete (informationEventTree I ω₀) A hA
    refine ⟨_, (stateMartingaleDistribution_iff I ω₀ A p).mp hp, ?_⟩
    intro μ hμ
    have hq : StateMartingaleDistribution I ω₀ A
        (fun ω => μ ((terminalStateEquiv I ω₀).symm ω)) := by
      apply (stateMartingaleDistribution_iff I ω₀ A _).mpr
      simpa only [Equiv.symm_apply_apply] using hμ
    have he := hu _ hq
    funext s
    simpa only [Equiv.symm_apply_apply] using congrFun he (terminalStateEquiv I ω₀ s)

end Kreps.TimeAndUncertainty
