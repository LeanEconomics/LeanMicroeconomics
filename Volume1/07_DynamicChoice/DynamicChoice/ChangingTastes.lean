/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.Menus

/-!
# Changing tastes and revealed second-stage preference

Kreps I, Problem 7.3, pp. 164–165. A menu valuation whose value on a union equals
one of its two values selects a unique outcome if distinct singleton menus are
never indifferent. The resulting choice is consistent on all submenus containing
the selected outcome. This supplies the two complete, transitive, antisymmetric
preferences requested in the problem.
-/

namespace Kreps.DynamicChoice

variable {X : Type*}

/-- The first-stage value of a union equals the value of one constituent menu. -/
def UnionEither (U : Menu X → ℝ) : Prop :=
  ∀ s t, U (menuUnion s t) = U s ∨ U (menuUnion s t) = U t

/-- Every menu is indifferent to one of its singleton submenus. -/
theorem unionEither_representative {U : Menu X → ℝ} (hU : UnionEither U) (s : Menu X) :
    ∃ x ∈ s.1, U (singletonMenu x) = U s := by
  classical
  obtain ⟨s, hs⟩ := s
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | @insert x s hx ih =>
      by_cases h : s.Nonempty
      · have heq : (⟨insert x s, hs⟩ : Menu X) = menuUnion (singletonMenu x) ⟨s, h⟩ := by
          apply Subtype.ext
          simp [menuUnion, singletonMenu]
        rcases hU (singletonMenu x) ⟨s, h⟩ with hu | hu
        · exact ⟨x, Finset.mem_insert_self _ _, (heq ▸ hu).symm⟩
        · obtain ⟨y, hy, hv⟩ := ih h
          exact ⟨y, Finset.mem_insert_of_mem hy, hv.trans (heq ▸ hu).symm⟩
      · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
        subst s
        exact ⟨x, by simp, rfl⟩

/-- The uniquely determined second-stage outcome selected by the menu valuation. -/
noncomputable def selectedOutcome (U : Menu X → ℝ) (hU : UnionEither U) (s : Menu X) : X :=
  Classical.choose (unionEither_representative hU s)

/-- The selected outcome belongs to its menu. -/
theorem selectedOutcome_mem (U : Menu X → ℝ) (hU : UnionEither U) (s : Menu X) :
    selectedOutcome U hU s ∈ s.1 :=
  (Classical.choose_spec (unionEither_representative hU s)).1

/-- The first-stage menu valuation is the first-stage valuation of the outcome eventually chosen. -/
theorem selectedOutcome_value (U : Menu X → ℝ) (hU : UnionEither U) (s : Menu X) :
    U (singletonMenu (selectedOutcome U hU s)) = U s :=
  (Classical.choose_spec (unionEither_representative hU s)).2

/-- A singleton menu selects its only outcome. -/
@[simp] theorem selectedOutcome_singleton (U : Menu X → ℝ) (hU : UnionEither U) (x : X) :
    selectedOutcome U hU (singletonMenu x) = x := by
  simpa [singletonMenu] using selectedOutcome_mem U hU (singletonMenu x)

/-- The union selects one of the two outcomes selected separately. -/
theorem selectedOutcome_union (U : Menu X → ℝ) (hU : UnionEither U)
    (hi : Function.Injective (fun x => U (singletonMenu x))) (s t : Menu X) :
    selectedOutcome U hU (menuUnion s t) = selectedOutcome U hU s ∨
      selectedOutcome U hU (menuUnion s t) = selectedOutcome U hU t := by
  rcases hU s t with h | h
  · exact Or.inl (hi ((selectedOutcome_value U hU _).trans
      (h.trans (selectedOutcome_value U hU _).symm)))
  · exact Or.inr (hi ((selectedOutcome_value U hU _).trans
      (h.trans (selectedOutcome_value U hU _).symm)))

/-- Removing unselected alternatives preserves the selected outcome. -/
theorem selectedOutcome_contraction (U : Menu X → ℝ) (hU : UnionEither U)
    (hi : Function.Injective (fun x => U (singletonMenu x))) {s t : Menu X}
    (hst : t.1 ⊆ s.1) (hx : selectedOutcome U hU s ∈ t.1) :
    selectedOutcome U hU t = selectedOutcome U hU s := by
  classical
  by_cases hd : (s.1 \ t.1).Nonempty
  · let d : Menu X := ⟨s.1 \ t.1, hd⟩
    have he : menuUnion t d = s := by
      apply Subtype.ext
      exact Finset.union_sdiff_of_subset hst
    rcases selectedOutcome_union U hU hi t d with ht | hdt
    · rw [he] at ht
      exact ht.symm
    · rw [he] at hdt
      have hm := selectedOutcome_mem U hU d
      rw [← hdt] at hm
      exact False.elim ((Finset.mem_sdiff.mp hm).2 hx)
  · have he : t = s := by
      apply Subtype.ext
      exact Finset.Subset.antisymm hst
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hd))
    rw [he]

/-- A pair menu, also valid when both outcomes coincide. -/
noncomputable def pairMenu (x y : X) : Menu X := menuUnion (singletonMenu x) (singletonMenu y)

/-- Second-stage revealed preference from pair menus in Problem 7.3. -/
def LaterPreference (U : Menu X → ℝ) (x y : X) : Prop :=
  U (singletonMenu x) = U (pairMenu x y)

/-- The revealed preference criterion is exactly selection from the pair. -/
theorem laterPreference_iff_selected (U : Menu X → ℝ) (hU : UnionEither U)
    (hi : Function.Injective (fun x => U (singletonMenu x))) (x y : X) :
    LaterPreference U x y ↔ selectedOutcome U hU (pairMenu x y) = x := by
  constructor
  · intro h
    exact hi ((selectedOutcome_value U hU _).trans h.symm)
  · intro h
    rw [LaterPreference, ← selectedOutcome_value U hU (pairMenu x y), h]

/-- The pair-revealed preference is complete. -/
theorem laterPreference_complete (U : Menu X → ℝ) (hU : UnionEither U) :
    Complete (LaterPreference U) := by
  classical
  intro x y
  rcases hU (singletonMenu x) (singletonMenu y) with h | h
  · exact Or.inl h.symm
  · right
    have he : pairMenu y x = pairMenu x y := by
      apply Subtype.ext
      exact Finset.union_comm _ _
    exact (h.symm.trans (congrArg U he).symm)

/-- Singleton antisymmetry makes the pair-revealed preference antisymmetric. -/
theorem laterPreference_antisymmetric (U : Menu X → ℝ)
    (hi : Function.Injective (fun x => U (singletonMenu x))) {x y : X}
    (hxy : LaterPreference U x y) (hyx : LaterPreference U y x) : x = y := by
  classical
  have he : pairMenu y x = pairMenu x y := by
    apply Subtype.ext
    exact Finset.union_comm _ _
  exact hi (hxy.trans ((congrArg U he).symm.trans hyx.symm))

/-- Every selected outcome is preferred at stage two to every alternative in its menu. -/
theorem selectedOutcome_best (U : Menu X → ℝ) (hU : UnionEither U)
    (hi : Function.Injective (fun x => U (singletonMenu x))) (s : Menu X) {y : X}
    (hy : y ∈ s.1) : LaterPreference U (selectedOutcome U hU s) y := by
  classical
  rw [laterPreference_iff_selected U hU hi]
  apply selectedOutcome_contraction U hU hi
  · simpa [pairMenu, menuUnion, singletonMenu] using
      (show {selectedOutcome U hU s, y} ⊆ s.1 from by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact selectedOutcome_mem U hU s
        · have hz' : z = y := Finset.mem_singleton.mp hz
          simpa [hz'] using hy)
  · simp [pairMenu, menuUnion, singletonMenu]

/-- The pair-revealed preference is transitive. -/
theorem laterPreference_transitive (U : Menu X → ℝ) (hU : UnionEither U)
    (hi : Function.Injective (fun x => U (singletonMenu x))) :
    TransitivePref (LaterPreference U) := by
  classical
  intro x y z hxy hyz
  let s := menuUnion (pairMenu x y) (singletonMenu z)
  let a := selectedOutcome U hU s
  have ha : a = x ∨ a = y ∨ a = z := by
    have hm := selectedOutcome_mem U hU s
    simpa [s, a, pairMenu, menuUnion, singletonMenu] using hm
  have hx : x ∈ s.1 := by simp [s, pairMenu, menuUnion, singletonMenu]
  have hy : y ∈ s.1 := by simp [s, pairMenu, menuUnion, singletonMenu]
  have hz : z ∈ s.1 := by simp [s, pairMenu, menuUnion, singletonMenu]
  rcases ha with ha | ha | ha
  · have h := selectedOutcome_best U hU hi s hz
    simpa [← ha] using h
  · have h := selectedOutcome_best U hU hi s hx
    have hyx : LaterPreference U y x := by simpa [← ha] using h
    have he := laterPreference_antisymmetric U hi hxy hyx
    simpa [he] using hyz
  · have h := selectedOutcome_best U hU hi s hy
    have hzy : LaterPreference U z y := by simpa [← ha] using h
    have he := laterPreference_antisymmetric U hi hyz hzy
    simpa [he] using hxy

/-- Problem 7.3's numerical construction yields both preference orders and their composition. -/
theorem changing_tastes_representation (U : Menu X → ℝ) (hU : UnionEither U)
    (hi : Function.Injective (fun x => U (singletonMenu x))) :
    Rational (UtilityPref (fun x => U (singletonMenu x))) ∧
      Rational (LaterPreference U) ∧
      (∀ s : Menu X, ∃! x, x ∈ s.1 ∧ ∀ y ∈ s.1, LaterPreference U x y) ∧
      (∀ s t : Menu X, U t ≤ U s ↔
        U (singletonMenu (selectedOutcome U hU t)) ≤
          U (singletonMenu (selectedOutcome U hU s))) := by
  refine ⟨proposition_1_3a _,
    ⟨laterPreference_complete U hU, laterPreference_transitive U hU hi⟩, ?_, ?_⟩
  · intro s
    refine ⟨selectedOutcome U hU s,
      ⟨selectedOutcome_mem U hU s, fun _ hy => selectedOutcome_best U hU hi s hy⟩, ?_⟩
    intro y hy
    exact laterPreference_antisymmetric U hi
      (hy.2 _ (selectedOutcome_mem U hU s)) (selectedOutcome_best U hU hi s hy.1)
  · intro s t
    rw [selectedOutcome_value U hU t, selectedOutcome_value U hU s]

/-- The first preference constructed from commitment menus in Problem 7.3. -/
def CommitmentPreference (r : Menu X → Menu X → Prop) (x y : X) : Prop :=
  r (singletonMenu x) (singletonMenu y)

/-- The second preference constructed from singleton and pair indifference in Problem 7.3. -/
def RevealedLaterPreference (r : Menu X → Menu X → Prop) (x y : X) : Prop :=
  Indifferent r (singletonMenu x) (pairMenu x y)

/-- **Problem 7.3**, pp. 164–165. Both orders, unique later choices and their composition. -/
theorem problem_7_3 [Finite X] (r : Menu X → Menu X → Prop) (hr : Rational r)
    (hu : ∀ s t, Indifferent r (menuUnion s t) s ∨ Indifferent r (menuUnion s t) t)
    (ha : ∀ x y, Indifferent r (singletonMenu x) (singletonMenu y) → x = y) :
    Rational (CommitmentPreference r) ∧ Rational (RevealedLaterPreference r) ∧
      (∀ x y, CommitmentPreference r x y → CommitmentPreference r y x → x = y) ∧
      (∀ x y, RevealedLaterPreference r x y → RevealedLaterPreference r y x → x = y) ∧
      ∃ c : Menu X → X,
        (∀ s, c s ∈ s.1 ∧ ∀ y ∈ s.1, RevealedLaterPreference r (c s) y) ∧
        (∀ s y, y ∈ s.1 → (∀ z ∈ s.1, RevealedLaterPreference r y z) → y = c s) ∧
        (∀ s t, r s t ↔ CommitmentPreference r (c s) (c t)) := by
  classical
  let U := FiniteUtility r
  have hrep : Represents U r := proposition_1_8 hr
  have hind : ∀ s t, Indifferent r s t ↔ U s = U t := by
    intro s t
    exact ⟨fun h => le_antisymm ((hrep t s).mp h.2) ((hrep s t).mp h.1),
      fun h => ⟨(hrep s t).mpr h.ge, (hrep t s).mpr h.le⟩⟩
  have hU : UnionEither U := by
    intro s t
    exact (hu s t).imp ((hind _ _).mp) ((hind _ _).mp)
  have hi : Function.Injective (fun x => U (singletonMenu x)) := by
    intro x y he
    exact ha x y ((hind _ _).mpr he)
  have hr2 : ∀ x y, RevealedLaterPreference r x y ↔ LaterPreference U x y := by
    intro x y
    exact hind _ _
  have hlat := laterPreference_transitive U hU hi
  have hat : ∀ x y, RevealedLaterPreference r x y →
      RevealedLaterPreference r y x → x = y := by
    intro x y hxy hyx
    exact laterPreference_antisymmetric U hi ((hr2 _ _).mp hxy) ((hr2 _ _).mp hyx)
  refine ⟨⟨fun x y => hr.1 _ _, fun x y z => hr.2 _ _ _⟩,
    ⟨?_, ?_⟩, fun x y hxy hyx => ha x y ⟨hxy, hyx⟩, hat,
    selectedOutcome U hU, ?_, ?_, ?_⟩
  · intro x y
    exact (laterPreference_complete U hU x y).imp ((hr2 _ _).mpr) ((hr2 _ _).mpr)
  · intro x y z hxy hyz
    exact (hr2 _ _).mpr (hlat x y z ((hr2 _ _).mp hxy) ((hr2 _ _).mp hyz))
  · intro s
    exact ⟨selectedOutcome_mem U hU s,
      fun _ hy => (hr2 _ _).mpr (selectedOutcome_best U hU hi s hy)⟩
  · intro s y hy hbest
    exact hat y _ (hbest _ (selectedOutcome_mem U hU s))
      ((hr2 _ _).mpr (selectedOutcome_best U hU hi s hy))
  · intro s t
    change r s t ↔ r (singletonMenu (selectedOutcome U hU s))
      (singletonMenu (selectedOutcome U hU t))
    rw [hrep, hrep, selectedOutcome_value U hU s, selectedOutcome_value U hU t]

end Kreps.DynamicChoice
