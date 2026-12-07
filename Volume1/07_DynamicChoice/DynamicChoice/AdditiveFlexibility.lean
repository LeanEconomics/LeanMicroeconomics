/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.AdditiveWeights

/-!
# Additive representation of preference for flexibility

Kreps I, Problem 7.4, p. 165, final paragraph. Rational preference and the two
printed flexibility axioms yield a finite additive subjective-state representation.
Natural-number ranks extend the original menus by a strictly inferior empty set;
the closed-menu construction supplies nonnegative masses while preserving every tie.
-/

namespace Kreps.DynamicChoice

open scoped BigOperators

universe u

variable {X : Type u}

/-- Finite preference rank, with the empty set strictly below every nonempty menu. -/
noncomputable def extendedMenuRank (r : Menu X → Menu X → Prop) (A : Finset X) : ℕ :=
  if h : A.Nonempty then (NoBetterThan r ⟨A, h⟩).ncard + 1 else 0

/-- On genuine menus the rank is exactly the lower-contour cardinality plus one. -/
theorem extendedMenuRank_menu (r : Menu X → Menu X → Prop) (A : Menu X) :
    extendedMenuRank r A.val = (NoBetterThan r A).ncard + 1 := by
  simp [extendedMenuRank, A.property]

/-- The extended natural-number rank represents the original rational menu preference. -/
theorem extendedMenuRank_represents [Finite X] (r : Menu X → Menu X → Prop)
    (hr : Rational r) (A B : Menu X) :
    r A B ↔ extendedMenuRank r B.val ≤ extendedMenuRank r A.val := by
  rw [extendedMenuRank_menu, extendedMenuRank_menu, Nat.add_le_add_iff_right]
  have he := proposition_1_8 hr A B
  unfold FiniteUtility at he
  exact_mod_cast he

/-- The source's primitive menu axioms extend to the rank on all finite subsets. -/
theorem extendedMenuRank_flexibility [Finite X] [DecidableEq X]
    (r : Menu X → Menu X → Prop) (hr : Rational r) (hmenu : MenuFlexibility r) :
    FinsetFlexibility (extendedMenuRank r) := by
  constructor
  · intro A B hAB
    by_cases hA : A.Nonempty
    · have hB := hA.mono hAB
      exact (extendedMenuRank_represents r hr ⟨B, hB⟩ ⟨A, hA⟩).mp
        (hmenu.1 ⟨A, hA⟩ ⟨B, hB⟩ hAB)
    · simp [extendedMenuRank, hA]
  · intro A B hAB he C
    by_cases hA : A.Nonempty
    · have hB := hA.mono hAB
      have hi : Indifferent r (⟨B, hB⟩ : Menu X) ⟨A, hA⟩ :=
        ⟨(extendedMenuRank_represents r hr ⟨B, hB⟩ ⟨A, hA⟩).mpr he.le,
          (extendedMenuRank_represents r hr ⟨A, hA⟩ ⟨B, hB⟩).mpr he.ge⟩
      by_cases hC : C.Nonempty
      · have hv := hmenu.2 ⟨A, hA⟩ ⟨B, hB⟩ hAB hi ⟨C, hC⟩
        have hAC : (menuUnion ⟨A, hA⟩ ⟨C, hC⟩).val = A ∪ C := by
          ext x
          simp [menuUnion]
        have hBC : (menuUnion ⟨B, hB⟩ ⟨C, hC⟩).val = B ∪ C := by
          ext x
          simp [menuUnion]
        have hv' := le_antisymm ((extendedMenuRank_represents r hr _ _).mp hv.2)
          ((extendedMenuRank_represents r hr _ _).mp hv.1)
        rwa [hAC, hBC] at hv'
      · have hc : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
        simpa [hc] using he
    · have hB : ¬ B.Nonempty := by
        intro hB
        simp [extendedMenuRank, hA, hB] at he
      have ha := Finset.not_nonempty_iff_eq_empty.mp hA
      have hb := Finset.not_nonempty_iff_eq_empty.mp hB
      simp [ha, hb]

/-- **Problem 7.4**, additive form: the primitive axioms give a sum of statewise maxima. -/
theorem problem_7_4_additive [Finite X] (r : Menu X → Menu X → Prop)
    (hr : Rational r) (hmenu : MenuFlexibility r) :
    ∃ (S : Type u) (_ : Fintype S) (u : X → S → ℝ),
      Represents (fun A => ∑ s, menuValue (fun x => u x s) A) r := by
  classical
  let : Fintype X := Fintype.ofFinite X
  have hRank := extendedMenuRank_flexibility r hr hmenu
  refine ⟨Finset X, inferInstance, additiveRankUtility (extendedMenuRank r), ?_⟩
  intro A B
  rw [additiveRankUtility_order hRank]
  exact extendedMenuRank_represents r hr A B

/-- A finite sum is strictly increasing whenever its vector argument strictly increases. -/
theorem finite_sum_strictMono {S : Type*} [Fintype S] :
    StrictMono (fun v : S → ℝ => ∑ s, v s) := by
  intro v w h
  obtain ⟨s, hs⟩ := Function.ne_iff.mp h.ne
  exact Finset.sum_lt_sum (fun i _ => h.le i)
    ⟨s, Finset.mem_univ _, lt_of_le_of_ne (h.le s) hs⟩

/-- **Problem 7.4**, additive form in both directions, including finite empty outcome spaces. -/
theorem problem_7_4_additive_iff [Finite X] (r : Menu X → Menu X → Prop)
    (hr : Rational r) :
    MenuFlexibility r ↔ ∃ (S : Type u) (_ : Fintype S) (u : X → S → ℝ),
      Represents (fun A => ∑ s, menuValue (fun x => u x s) A) r := by
  constructor
  · exact problem_7_4_additive r hr
  · rintro ⟨S, hS, w, hrep⟩
    exact (problem_7_4 r hr).mpr ⟨S, inferInstance, w, (fun v => ∑ s, v s),
      hrep, finite_sum_strictMono.strictMonoOn _⟩

end Kreps.DynamicChoice
