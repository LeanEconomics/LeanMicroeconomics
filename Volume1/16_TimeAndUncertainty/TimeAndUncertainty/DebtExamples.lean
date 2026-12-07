/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.InformationStateClaims

/-!
# Fixed-date debt examples

Kreps I, p. 404. A date-to-date debt pays one in every maturity-date contingency.
It can trade only at issue, or throughout the intervening dates. A third variant
opens in one particular contingency and trades only in its subtree before maturity.
Each literal construction is checked against every clause of Assumption 16.5.
-/

namespace Kreps.TimeAndUncertainty

variable {Ω : Type*} {T : ℕ}

/-- Every information contingency contains a state, without a representative as extra data. -/
theorem contingency_has_state (I : InformationStructure Ω T) (n : Contingency I) :
    ∃ ω, stateContingency I ω n.1 = n := by
  rcases n with ⟨t, q⟩
  induction q using Quotient.inductionOn with
  | _ ω => exact ⟨ω, rfl⟩

open Classical in
/-- A debt paying one at maturity, trading only on its issue date or throughout its life. -/
noncomputable def datedDebt (I : InformationStructure Ω T) (ω₀ : Ω)
    (issue maturity : Fin (T + 1)) (retrade : Bool) (q : Contingency I → Unit → ℝ) :
    Securities (Contingency I) Unit where
  predecessor := (informationEventTree I ω₀).predecessor
  trades := fun n _ => if retrade then issue ≤ n.1 ∧ n.1 < maturity else n.1 = issue
  price := q
  dividend := fun n _ => if n.1 = maturity then 1 else 0

/-- Fixed-date debt, with either printed trading convention, satisfies Assumption 16.5. -/
theorem datedDebt_bookSecurities (I : InformationStructure Ω T) (ω₀ : Ω)
    {issue maturity : Fin (T + 1)} (him : issue < maturity) (retrade : Bool)
    (q : Contingency I → Unit → ℝ) :
    BookSecurities (informationEventTree I ω₀) (datedDebt I ω₀ issue maturity retrade q) := by
  classical
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro n s
    simp only [datedDebt]
    split_ifs <;> norm_num
  · intro n s hn
    have ht : n.1 < maturity := by
      cases retrade <;> simp only [datedDebt, Bool.false_eq_true, ite_false,
        ite_true] at hn
      · exact hn ▸ him
      · exact hn.2
    have hnt : ¬ Terminal (informationEventTree I ω₀) n := by
      intro h
      have he := (information_terminal_iff I ω₀ n).mp h
      rw [he] at ht
      exact (not_lt_of_ge (Fin.le_last maturity)) ht
    unfold Terminal at hnt
    push Not at hnt
    exact hnt
  · intro n s hn
    have hm : n.1 = maturity := by
      by_contra hm
      simp [datedDebt, hm] at hn
    obtain ⟨ω, hω⟩ := contingency_has_state I n
    have ht : issue < n.1 := hm ▸ him
    have hmem := stateContingency_ancestor I ω₀ ω ht.le
    rw [hω] at hmem
    refine ⟨stateContingency I ω issue, ⟨hmem, ?_⟩, ?_⟩
    · intro he
      exact (ne_of_lt ht) (congrArg Sigma.fst he)
    · cases retrade <;> simp [datedDebt, stateContingency, him]

open Classical in
/-- A debt issued in one information cell, traded in its subtree and paid at the maturity date. -/
noncomputable def subtreeDebt (I : InformationStructure Ω T) (ω₀ : Ω)
    (issue : Contingency I) (maturity : Fin (T + 1)) (q : Contingency I → Unit → ℝ) :
    Securities (Contingency I) Unit where
  predecessor := (informationEventTree I ω₀).predecessor
  trades := fun n _ => issue ∈ ancestry (informationEventTree I ω₀) n ∧ n.1 < maturity
  price := q
  dividend := fun n _ =>
    if issue ∈ ancestry (informationEventTree I ω₀) n ∧ n.1 = maturity then 1 else 0

/-- The debt confined to its issuing contingency's subtree satisfies Assumption 16.5. -/
theorem subtreeDebt_bookSecurities (I : InformationStructure Ω T) (ω₀ : Ω)
    (issue : Contingency I) {maturity : Fin (T + 1)} (him : issue.1 < maturity)
    (q : Contingency I → Unit → ℝ) :
    BookSecurities (informationEventTree I ω₀) (subtreeDebt I ω₀ issue maturity q) := by
  classical
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro n s
    simp only [subtreeDebt]
    split_ifs <;> norm_num
  · intro n s hn
    have ht : n.1 < maturity := hn.2
    have hnt : ¬ Terminal (informationEventTree I ω₀) n := by
      intro h
      rw [(information_terminal_iff I ω₀ n).mp h] at ht
      exact (not_lt_of_ge (Fin.le_last maturity)) ht
    unfold Terminal at hnt
    push Not at hnt
    exact hnt
  · intro n s hn
    have hm : issue ∈ ancestry (informationEventTree I ω₀) n ∧ n.1 = maturity := by
      by_contra hm
      simp [subtreeDebt, hm] at hn
    refine ⟨issue, ⟨hm.1, ?_⟩, self_mem_ancestry _ _, him⟩
    intro he
    have hd := congrArg Sigma.fst he
    rw [hd, hm.2] at him
    exact lt_irrefl _ him

end Kreps.TimeAndUncertainty
