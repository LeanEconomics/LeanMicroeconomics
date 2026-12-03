/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.Flexibility

/-!
# Closure of a finite menu under valueless additions

Kreps I, Problem 7.4, p. 165. For the additive representation, menus are extended
to include the empty set and assigned natural-number preference ranks. Irrelevance
makes the operation of adding every individually valueless outcome a closure operator.
Closed menus will index the additive subjective states.
-/

namespace Kreps.DynamicChoice

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Numerical monotonicity and irrelevance, extended to all finite subsets. -/
def FinsetFlexibility (rank : Finset X → ℕ) : Prop :=
  (∀ A B, A ⊆ B → rank A ≤ rank B) ∧
    (∀ A B, A ⊆ B → rank A = rank B → ∀ C, rank (A ∪ C) = rank (B ∪ C))

/-- All outcomes that individually add no value to the menu. -/
noncomputable def menuRankClosure (rank : Finset X → ℕ) (A : Finset X) : Finset X :=
  Finset.univ.filter (fun x => rank (insert x A) = rank A)

/-- A menu is closed if every outside outcome strictly increases its rank. -/
def RankClosed (rank : Finset X → ℕ) (A : Finset X) : Prop :=
  ∀ x, rank (insert x A) = rank A → x ∈ A

/-- Every original alternative belongs to its menu's closure. -/
theorem subset_menuRankClosure (rank : Finset X → ℕ) (A : Finset X) :
    A ⊆ menuRankClosure rank A := by
  intro x hx
  simp [menuRankClosure, Finset.insert_eq_of_mem hx]

omit [Fintype X] in
/-- Repeated valueless additions remain valueless by the irrelevance axiom. -/
theorem rank_union_of_no_gain {rank : Finset X → ℕ} (hr : FinsetFlexibility rank)
    (A B : Finset X) (hB : ∀ x ∈ B, rank (insert x A) = rank A) :
    rank (A ∪ B) = rank A := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert x B hx ih =>
      have hB' := ih (fun y hy => hB y (Finset.mem_insert_of_mem hy))
      have hx' := hB x (Finset.mem_insert_self _ _)
      have he := hr.2 A (insert x A) (Finset.subset_insert _ _) hx'.symm B
      simpa only [Finset.insert_union, Finset.union_insert] using he.symm.trans hB'

/-- Closing a menu preserves its preference rank exactly. -/
theorem menuRankClosure_rank {rank : Finset X → ℕ} (hr : FinsetFlexibility rank)
    (A : Finset X) : rank (menuRankClosure rank A) = rank A := by
  have he := rank_union_of_no_gain hr A (menuRankClosure rank A)
    (fun x hx => (Finset.mem_filter.mp hx).2)
  simpa only [Finset.union_eq_right.mpr (subset_menuRankClosure rank A)] using he

/-- Irrelevance makes closure monotone with respect to menu inclusion. -/
theorem menuRankClosure_mono {rank : Finset X → ℕ} (hr : FinsetFlexibility rank)
    {A B : Finset X} (hAB : A ⊆ B) : menuRankClosure rank A ⊆ menuRankClosure rank B := by
  intro x hx
  have hx' := (Finset.mem_filter.mp hx).2
  have he := hr.2 A (insert x A) (Finset.subset_insert _ _) hx'.symm B
  have hb : A ∪ B = B := Finset.union_eq_right.mpr hAB
  simp only [Finset.insert_union, hb] at he
  simpa [menuRankClosure] using he.symm

/-- A menu equals its closure precisely when no outside outcome is valueless. -/
theorem rankClosed_iff_closure_eq (rank : Finset X → ℕ) (A : Finset X) :
    RankClosed rank A ↔ menuRankClosure rank A = A := by
  constructor
  · intro h
    exact Finset.Subset.antisymm (fun x hx => h x (Finset.mem_filter.mp hx).2)
      (subset_menuRankClosure rank A)
  · intro h x hx
    rw [← h]
    simp [menuRankClosure, hx]

/-- Closing a menu yields a closed menu. -/
theorem menuRankClosure_closed {rank : Finset X → ℕ} (hr : FinsetFlexibility rank)
    (A : Finset X) : RankClosed rank (menuRankClosure rank A) := by
  intro x hx
  have hle : rank (insert x A) ≤ rank (insert x (menuRankClosure rank A)) :=
    hr.1 _ _ (Finset.insert_subset_insert x (subset_menuRankClosure rank A))
  rw [hx, menuRankClosure_rank hr] at hle
  have he : rank (insert x A) = rank A := le_antisymm hle
    (hr.1 _ _ (Finset.subset_insert _ _))
  simp [menuRankClosure, he]

/-- Closed supersets contain a menu exactly when they contain its closure. -/
theorem closed_superset_iff {rank : Finset X → ℕ} (hr : FinsetFlexibility rank)
    (A B : Finset X) (hB : RankClosed rank B) :
    A ⊆ B ↔ menuRankClosure rank A ⊆ B := by
  constructor
  · intro h
    have he := (rankClosed_iff_closure_eq rank B).mp hB
    exact (menuRankClosure_mono hr h).trans he.subset
  · exact (subset_menuRankClosure rank A).trans

omit [Fintype X] in
/-- Every strict superset of a closed menu has strictly higher preference rank. -/
theorem rank_lt_of_closed_ssubset {rank : Finset X → ℕ} (hr : FinsetFlexibility rank)
    {A B : Finset X} (hA : RankClosed rank A) (hAB : A ⊂ B) : rank A < rank B := by
  apply lt_of_le_of_ne (hr.1 _ _ hAB.subset)
  intro he
  obtain ⟨x, hxB, hxA⟩ := Finset.exists_of_ssubset hAB
  have hx : rank (insert x A) = rank A := le_antisymm
    ((hr.1 _ _ (Finset.insert_subset hxB hAB.subset)).trans_eq he.symm)
    (hr.1 _ _ (Finset.subset_insert _ _))
  exact hxA (hA x hx)

end Kreps.DynamicChoice
