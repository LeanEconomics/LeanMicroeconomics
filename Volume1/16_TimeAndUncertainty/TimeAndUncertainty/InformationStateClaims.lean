/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.StateClaims
import TimeAndUncertainty.ExpectedUtility

/-!
# State-based claims on the primitive information partitions

Kreps I, p. 413 and Problem 16.6. Terminal nodes are exactly the final-date
singleton information cells. The terminal-state indexing of `stateClaims` is
therefore equivalent to the original states of nature, and its trading predicate
means exactly that the contingency contains the state and precedes the final date.
-/

namespace Kreps.TimeAndUncertainty

variable {Ω : Type*} {T : ℕ}

/-- Every earlier realized information cell lies on the state's ancestral path. -/
theorem stateContingency_ancestor (I : InformationStructure Ω T) (ω₀ ω : Ω)
    {s t : Fin (T + 1)} (hst : s ≤ t) :
    stateContingency I ω s ∈ ancestry (informationEventTree I ω₀)
      (stateContingency I ω t) := by
  induction t using (measure Fin.val).wf.induction with
  | h t ih =>
    by_cases he : s = t
    · subst s
      exact self_mem_ancestry _ _
    have hp : 0 < t.val := by
      have hs := s.isLt
      have hne : s.val ≠ t.val := fun h => he (Fin.ext h)
      change s.val ≤ t.val at hst
      omega
    have hpred : (informationEventTree I ω₀).predecessor (stateContingency I ω t) =
        some (stateContingency I ω (precedingDate t)) := by
      simp [informationEventTree, informationPredecessor, stateContingency, hp, ancestor_mk]
    rw [ancestry_step _ hpred]
    apply List.mem_cons_of_mem
    apply ih (precedingDate t) (precedingDate_lt hp)
    change s.val ≤ t.val - 1
    have hne : s.val ≠ t.val := fun h => he (Fin.ext h)
    change s.val ≤ t.val at hst
    omega

/-- Every contingency on a realized ancestral path contains its realized state. -/
theorem inCell_of_state_ancestor (I : InformationStructure Ω T) (ω₀ ω : Ω)
    {n : Contingency I} {t : Fin (T + 1)}
    (hn : n ∈ ancestry (informationEventTree I ω₀) (stateContingency I ω t)) :
    InCell I n ω := by
  induction t using (measure Fin.val).wf.induction with
  | h t ih =>
    by_cases hp : 0 < t.val
    · have hpred : (informationEventTree I ω₀).predecessor (stateContingency I ω t) =
          some (stateContingency I ω (precedingDate t)) := by
        simp [informationEventTree, informationPredecessor, stateContingency, hp, ancestor_mk]
      rw [ancestry_step _ hpred, List.mem_cons] at hn
      rcases hn with rfl | hn
      · rfl
      · exact ih (precedingDate t) (precedingDate_lt hp) hn
    · have hpred : (informationEventTree I ω₀).predecessor (stateContingency I ω t) =
          none := by simp [informationEventTree, informationPredecessor, stateContingency, hp]
      have hr := (informationEventTree I ω₀).root_unique _ hpred
      rw [hr, ancestry_root, List.mem_singleton] at hn
      have he : n = stateContingency I ω t := hn.trans hr.symm
      rw [he]
      rfl

/-- Final-date contingencies, and only those, are terminal nodes of the information tree. -/
theorem information_terminal_iff (I : InformationStructure Ω T) (ω₀ : Ω)
    (n : Contingency I) : Terminal (informationEventTree I ω₀) n ↔ n.1 = Fin.last T := by
  constructor
  · intro hn
    obtain ⟨ω, hω⟩ := Quotient.exists_rep n.2
    have he : stateContingency I ω n.1 = n := by
      cases n
      simpa [stateContingency] using congrArg (Sigma.mk _) hω
    by_contra ht
    have hmem := stateContingency_ancestor I ω₀ ω (Fin.le_last n.1)
    rw [he] at hmem
    apply hn (stateContingency I ω (Fin.last T))
    exact ⟨hmem, fun h => ht (congrArg Sigma.fst h)⟩
  · intro ht m hm
    have hd := strictDescendant_date_lt (informationEventTree I ω₀) hm
    change n.1.val < m.1.val at hd
    rw [ht] at hd
    have := m.1.isLt
    simp only [Fin.val_last] at hd
    omega

/-- The state-based securities are indexed by exactly the original states of nature. -/
noncomputable def terminalStateEquiv (I : InformationStructure Ω T) (ω₀ : Ω) :
    TerminalState (informationEventTree I ω₀) ≃ Ω where
  toFun := fun n => terminalEquiv I
    ((information_terminal_iff I ω₀ n.val).mp n.property ▸ n.val.2)
  invFun := fun ω => ⟨stateContingency I ω (Fin.last T),
    (information_terminal_iff I ω₀ _).mpr rfl⟩
  left_inv := by
    intro n
    apply Subtype.ext
    rcases n with ⟨⟨t, q⟩, hn⟩
    have ht := (information_terminal_iff I ω₀ ⟨t, q⟩).mp hn
    dsimp at ht
    subst t
    change (⟨Fin.last T, (terminalEquiv I).symm (terminalEquiv I q)⟩ : Contingency I) = _
    rw [Equiv.symm_apply_apply]
  right_inv := by intro ω; rfl

/-- Literal trading condition: the state belongs to the current cell, before the final date. -/
theorem stateClaims_information_trades (I : InformationStructure Ω T) (ω₀ ω : Ω)
    (q : Contingency I → TerminalState (informationEventTree I ω₀) → ℝ)
    (n : Contingency I) :
    (stateClaims (informationEventTree I ω₀) q).trades n
      ((terminalStateEquiv I ω₀).symm ω) ↔ n.1 < Fin.last T ∧ InCell I n ω := by
  change StrictDescendant (informationEventTree I ω₀) n
    (stateContingency I ω (Fin.last T)) ↔ _
  constructor
  · intro hn
    exact ⟨strictDescendant_date_lt _ hn, inCell_of_state_ancestor I ω₀ ω hn.1⟩
  · rintro ⟨ht, hn⟩
    have hmem := stateContingency_ancestor I ω₀ ω ht.le
    rw [show stateContingency I ω n.1 = n from hn] at hmem
    exact ⟨hmem, fun he => (ne_of_lt ht) (congrArg Sigma.fst he)⟩

open Classical in
/-- The state-based claim pays exactly one in its state's final contingency. -/
theorem stateClaims_information_dividend (I : InformationStructure Ω T) (ω₀ ω : Ω)
    (q : Contingency I → TerminalState (informationEventTree I ω₀) → ℝ)
    (n : Contingency I) :
    (stateClaims (informationEventTree I ω₀) q).dividend n
      ((terminalStateEquiv I ω₀).symm ω) =
      if n = stateContingency I ω (Fin.last T) then 1 else 0 := by
  have he : ((terminalStateEquiv I ω₀).symm ω).val =
      stateContingency I ω (Fin.last T) := rfl
  simp only [stateClaims, he]

open Classical in
/-- The literal state-based claims on any finite information structure are complete when viable. -/
theorem problem_16_6_information [Fintype Ω] (I : InformationStructure Ω T) (ω₀ : Ω)
    (q : Contingency I → TerminalState (informationEventTree I ω₀) → ℝ)
    (hv : Viable (stateClaims (informationEventTree I ω₀) q)) :
    Module.finrank ℝ (transferSpace (stateClaims (informationEventTree I ω₀) q)) =
      Fintype.card (Contingency I) - 1 :=
  problem_16_6_state _ q hv

/-- The book's positive-horizon state-based family obeys all primitive security restrictions. -/
theorem information_stateClaims_bookSecurities (I : InformationStructure Ω T) (ω₀ : Ω)
    (q : Contingency I → TerminalState (informationEventTree I ω₀) → ℝ) (hT : 0 < T) :
    BookSecurities (informationEventTree I ω₀) (stateClaims (informationEventTree I ω₀) q) := by
  apply stateClaims_bookSecurities
  intro ht
  have he := (information_terminal_iff I ω₀ _).mp ht
  have hv := congrArg Fin.val he
  change 0 = T at hv
  omega

end Kreps.TimeAndUncertainty
