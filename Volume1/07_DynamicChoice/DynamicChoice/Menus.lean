/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.FiniteUtility
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Menus and the standard strategic model

Kreps I, §§7.1–7.3, pp. 148–155. A menu is a finite nonempty set. The value of a
menu is the utility of its best outcome. Proposition 7.1 is proved in both directions
from complete, transitive menu preference, using Chapter 1's finite representation.
-/

namespace Kreps.DynamicChoice

variable {X : Type*}

/-- Nonempty finite menus, including every menu when the outcome space is finite. -/
abbrev Menu (X : Type*) := {s : Finset X // s.Nonempty}

/-- A singleton menu commits the decision maker to its sole outcome. -/
def singletonMenu (x : X) : Menu X := ⟨{x}, Finset.singleton_nonempty x⟩

/-- The menu that allows any outcome available in either constituent menu. -/
noncomputable def menuUnion (s t : Menu X) : Menu X := by
  classical
  exact ⟨s.1 ∪ t.1, s.2.mono Finset.subset_union_left⟩

/-- The standard model evaluates a menu by the maximum utility of its outcomes. -/
noncomputable def menuValue (u : X → ℝ) (s : Menu X) : ℝ := s.1.sup' s.2 u

/-- A commitment menu has exactly the utility of its sole outcome. -/
@[simp] theorem menuValue_singleton (u : X → ℝ) (x : X) :
    menuValue u (singletonMenu x) = u x := by
  simp [menuValue, singletonMenu]

/-- The union's value is the larger of the two menu values. -/
theorem menuValue_union (u : X → ℝ) (s t : Menu X) :
    menuValue u (menuUnion s t) = max (menuValue u s) (menuValue u t) := by
  classical
  exact Finset.sup'_union s.2 t.2 u

/-- Every finite nonempty menu contains an outcome attaining its value. -/
theorem menuValue_attained (u : X → ℝ) (s : Menu X) :
    ∃ x ∈ s.1, menuValue u s = u x :=
  Finset.exists_mem_eq_sup' s.2 u

/-- Enlarging the available menu weakly increases standard-model value. -/
theorem menuValue_mono (u : X → ℝ) {s t : Menu X} (hst : s.1 ⊆ t.1) :
    menuValue u s ≤ menuValue u t := by
  exact Finset.sup'_le s.2 u fun x hx => Finset.le_sup' u (hst hx)

/-- Outcome preferences restricted to singleton menus recover the original utility ranking. -/
theorem singleton_ranking (u : X → ℝ) (x y : X) :
    UtilityPref (menuValue u) (singletonMenu x) (singletonMenu y) ↔ UtilityPref u x y := by
  simp [UtilityPref]

/-- Kreps's additional union-indifference condition in Proposition 7.1. -/
def StandardMenuAxiom (r : Menu X → Menu X → Prop) : Prop :=
  ∀ s t, r s t → Indifferent r s (menuUnion s t)

/-- The standard strategic model of first-stage menu preference. -/
def StandardMenuModel (r : Menu X → Menu X → Prop) : Prop :=
  ∃ u : X → ℝ, Represents (menuValue u) r

/-- Any standard-model representation implies the union-indifference condition. -/
theorem standardModel_axiom {r : Menu X → Menu X → Prop} (h : StandardMenuModel r) :
    StandardMenuAxiom r := by
  obtain ⟨u, hu⟩ := h
  intro s t hst
  have heq : menuValue u (menuUnion s t) = menuValue u s := by
    rw [menuValue_union, max_eq_left ((hu s t).mp hst)]
  exact ⟨(hu _ _).mpr (le_of_eq heq), (hu _ _).mpr (le_of_eq heq.symm)⟩

/-- A numerical menu valuation respecting binary maxima is determined by singleton menus. -/
theorem menuValue_of_union_max (U : Menu X → ℝ)
    (hU : ∀ s t, U (menuUnion s t) = max (U s) (U t)) (s : Menu X) :
    U s = menuValue (fun x => U (singletonMenu x)) s := by
  classical
  obtain ⟨s, hs⟩ := s
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | @insert x s hx ih =>
      by_cases h : s.Nonempty
      · have heq : (⟨insert x s, hs⟩ : Menu X) = menuUnion (singletonMenu x) ⟨s, h⟩ := by
          apply Subtype.ext
          simp [menuUnion, singletonMenu]
        rw [heq, hU, menuValue_union, menuValue_singleton, ih h]
      · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
        subst s
        simp [menuValue, singletonMenu]

/-- **Proposition 7.1**, p. 154. The union axiom characterizes the standard model. -/
theorem proposition_7_1 [Finite X] {r : Menu X → Menu X → Prop} (hr : Rational r) :
    StandardMenuModel r ↔ StandardMenuAxiom r := by
  classical
  constructor
  · exact standardModel_axiom
  · intro h
    let U := FiniteUtility r
    have hU : Represents U r := proposition_1_8 hr
    have hmax : ∀ s t, U (menuUnion s t) = max (U s) (U t) := by
      intro s t
      rcases le_total (U t) (U s) with hst | hts
      · have hi := h s t ((hU _ _).mpr hst)
        rw [max_eq_left hst]
        exact le_antisymm ((hU _ _).mp hi.1) ((hU _ _).mp hi.2)
      · have hi := h t s ((hU _ _).mpr hts)
        have he : menuUnion t s = menuUnion s t := by
          apply Subtype.ext
          exact Finset.union_comm _ _
        rw [he] at hi
        rw [max_eq_right hts]
        exact le_antisymm ((hU _ _).mp hi.1) ((hU _ _).mp hi.2)
    refine ⟨fun x => U (singletonMenu x), ?_⟩
    intro s t
    rw [← menuValue_of_union_max U hmax s, ← menuValue_of_union_max U hmax t]
    exact hU s t

/-- If reward is strictly increasing, paying to restrict a menu strictly lowers total value. -/
theorem costly_restriction (u : X → ℝ) (reward : ℝ → ℝ) (hr : StrictMono reward)
    {s t : Menu X} (hst : s.1 ⊆ t.1) {r ε : ℝ} (hε : 0 < ε) :
    menuValue u s + reward (r - ε) < menuValue u t + reward r := by
  exact add_lt_add_of_le_of_lt (menuValue_mono u hst) (hr (sub_lt_self r hε))

end Kreps.DynamicChoice
