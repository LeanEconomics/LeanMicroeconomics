/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.Menus

/-!
# Subjective states and preference for flexibility

Kreps I, Problem 7.4, p. 165. Monotonicity and irrelevance of extra options generate
a finite subjective state space. Its binary state utilities record whether adding a
particular outcome improves a reference menu. The statewise maximum representation
has an aggregator strictly increasing on its actual range.
-/

namespace Kreps.DynamicChoice

universe u

variable {X : Type u}

/-- Increasing numerical preference for flexibility and irrelevance of valueless extra options. -/
def FlexibilityAxioms (U : Menu X → ℝ) : Prop :=
  (∀ s t, s.1 ⊆ t.1 → U s ≤ U t) ∧
    (∀ s t, s.1 ⊆ t.1 → U s = U t → ∀ v, U (menuUnion s v) = U (menuUnion t v))

/-- Union of menus is commutative. -/
theorem menuUnion_comm (s t : Menu X) : menuUnion s t = menuUnion t s := by
  classical
  apply Subtype.ext
  exact Finset.union_comm _ _

/-- Union of menus is associative. -/
theorem menuUnion_assoc (s t v : Menu X) :
    menuUnion (menuUnion s t) v = menuUnion s (menuUnion t v) := by
  classical
  apply Subtype.ext
  exact Finset.union_assoc _ _ _

/-- Joining a menu to itself adds no alternatives. -/
@[simp] theorem menuUnion_self (s : Menu X) : menuUnion s s = s := by
  classical
  apply Subtype.ext
  exact Finset.union_self _

/-- The first constituent is contained in the union. -/
theorem menu_subset_union_left (s t : Menu X) : s.1 ⊆ (menuUnion s t).1 := by
  classical
  exact Finset.subset_union_left

/-- The second constituent is contained in the union. -/
theorem menu_subset_union_right (s t : Menu X) : t.1 ⊆ (menuUnion s t).1 := by
  classical
  exact Finset.subset_union_right

/-- A collection adds no value exactly when none of its members individually adds value. -/
theorem union_no_gain_iff {U : Menu X → ℝ} (hU : FlexibilityAxioms U) (s t : Menu X) :
    U (menuUnion s t) = U t ↔
      ∀ x ∈ s.1, U (menuUnion (singletonMenu x) t) = U t := by
  classical
  constructor
  · intro h x hx
    apply le_antisymm
    · calc
        U (menuUnion (singletonMenu x) t) ≤ U (menuUnion s t) := hU.1 _ _ (by
          simpa [menuUnion, singletonMenu] using
            Finset.union_subset_union (Finset.singleton_subset_iff.mpr hx) (Finset.Subset.refl _))
        _ = U t := h
    · exact hU.1 _ _ (menu_subset_union_right _ _)
  · obtain ⟨s, hs⟩ := s
    induction s using Finset.induction_on with
    | empty => exact False.elim (Finset.not_nonempty_empty hs)
    | @insert x s hx ih =>
        intro h
        by_cases hn : s.Nonempty
        · let v : Menu X := ⟨s, hn⟩
          have hv : U (menuUnion v t) = U t :=
            ih hn (fun y hy => h y (Finset.mem_insert_of_mem hy))
          have hxv := h x (Finset.mem_insert_self _ _)
          have he := hU.2 t (menuUnion v t) (menu_subset_union_right _ _) hv.symm
            (singletonMenu x)
          have hs' : (⟨insert x s, hs⟩ : Menu X) = menuUnion (singletonMenu x) v := by
            apply Subtype.ext
            simp [menuUnion, singletonMenu, v]
          rw [hs']
          calc
            U (menuUnion (menuUnion (singletonMenu x) v) t) =
                U (menuUnion (menuUnion v t) (singletonMenu x)) := by
              congr 1
              apply Subtype.ext
              simp [menuUnion, Finset.union_assoc, Finset.union_comm]
            _ = U (menuUnion t (singletonMenu x)) := he.symm
            _ = U t := by rw [menuUnion_comm]; exact hxv
        · have hs' : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
          subst s
          exact h x (by simp)

/-- At state `t`, an outcome has utility one precisely when it improves reference menu `t`. -/
noncomputable def flexibilitySignal (U : Menu X → ℝ) (x : X) (t : Menu X) : ℝ :=
  if U (menuUnion (singletonMenu x) t) = U t then 0 else 1

/-- The vector of statewise best utilities produced by a menu. -/
noncomputable def flexibilityVector (U : Menu X → ℝ) (s : Menu X) : Menu X → ℝ :=
  fun t => menuValue (fun x => flexibilitySignal U x t) s

/-- All state coordinates are nonnegative. -/
theorem flexibilityVector_nonneg (U : Menu X → ℝ) (s t : Menu X) :
    0 ≤ flexibilityVector U s t := by
  obtain ⟨x, hx⟩ := s.2
  exact le_trans (by unfold flexibilitySignal; split_ifs <;> norm_num)
    (Finset.le_sup' (fun y => flexibilitySignal U y t) hx)

/-- All state coordinates are bounded above by one. -/
theorem flexibilityVector_le_one (U : Menu X → ℝ) (s t : Menu X) :
    flexibilityVector U s t ≤ 1 := by
  apply Finset.sup'_le s.2
  intro x hx
  unfold flexibilitySignal
  split_ifs <;> norm_num

/-- A zero coordinate means that joining the menu to the reference menu adds no value. -/
theorem flexibilityVector_eq_zero_iff {U : Menu X → ℝ} (hU : FlexibilityAxioms U)
    (s t : Menu X) : flexibilityVector U s t = 0 ↔ U (menuUnion s t) = U t := by
  rw [union_no_gain_iff hU]
  constructor
  · intro h x hx
    have hle := Finset.le_sup' (fun y => flexibilitySignal U y t) hx
    change flexibilitySignal U x t ≤ flexibilityVector U s t at hle
    rw [h] at hle
    by_contra hn
    norm_num [flexibilitySignal, hn] at hle
  · intro h
    apply le_antisymm _ (flexibilityVector_nonneg U s t)
    apply Finset.sup'_le s.2
    intro x hx
    simp [flexibilitySignal, h x hx]

/-- The coordinate corresponding to the menu itself is zero. -/
@[simp] theorem flexibilityVector_self {U : Menu X → ℝ} (hU : FlexibilityAxioms U)
    (s : Menu X) : flexibilityVector U s s = 0 := by
  rw [flexibilityVector_eq_zero_iff hU, menuUnion_self]

/-- Coordinatewise vector dominance implies the corresponding menu ranking. -/
theorem flexibilityVector_order {U : Menu X → ℝ} (hU : FlexibilityAxioms U)
    {s t : Menu X} (h : flexibilityVector U s ≤ flexibilityVector U t) : U s ≤ U t := by
  have hz : flexibilityVector U s t = 0 :=
    le_antisymm ((h t).trans_eq (flexibilityVector_self hU t))
      (flexibilityVector_nonneg U s t)
  calc
    U s ≤ U (menuUnion s t) := hU.1 _ _ (menu_subset_union_left _ _)
    _ = U t := (flexibilityVector_eq_zero_iff hU s t).mp hz

/-- Tied menus with comparable vectors have identical statewise vectors. -/
theorem flexibilityVector_eq_of_comparable_tie {U : Menu X → ℝ}
    (hU : FlexibilityAxioms U) {s t : Menu X}
    (h : flexibilityVector U s ≤ flexibilityVector U t) (he : U s = U t) :
    flexibilityVector U s = flexibilityVector U t := by
  have hz : flexibilityVector U s t = 0 :=
    le_antisymm ((h t).trans_eq (flexibilityVector_self hU t))
      (flexibilityVector_nonneg U s t)
  have hst := (flexibilityVector_eq_zero_iff hU s t).mp hz
  have hs := hU.2 s (menuUnion s t) (menu_subset_union_left _ _) (he.trans hst.symm)
  have ht := hU.2 t (menuUnion s t) (menu_subset_union_right _ _) hst.symm
  funext v
  have huv : U (menuUnion s v) = U (menuUnion t v) := (hs v).trans (ht v).symm
  obtain ⟨x, hx, hxs⟩ := menuValue_attained (fun x => flexibilitySignal U x v) s
  obtain ⟨y, hy, hyt⟩ := menuValue_attained (fun x => flexibilitySignal U x v) t
  have hs0 := flexibilityVector_eq_zero_iff hU s v
  have ht0 := flexibilityVector_eq_zero_iff hU t v
  change flexibilityVector U s v = flexibilitySignal U x v at hxs
  change flexibilityVector U t v = flexibilitySignal U y v at hyt
  by_cases hx0 : U (menuUnion (singletonMenu x) v) = U v
  · have hsval : flexibilityVector U s v = 0 := by simp [hxs, flexibilitySignal, hx0]
    have htval := ht0.mpr (huv ▸ hs0.mp hsval)
    exact hsval.trans htval.symm
  · have hsval : flexibilityVector U s v = 1 := by simp [hxs, flexibilitySignal, hx0]
    have hy0 : U (menuUnion (singletonMenu y) v) ≠ U v := by
      intro hy0
      have htval : flexibilityVector U t v = 0 := by simp [hyt, flexibilitySignal, hy0]
      have hsval0 := hs0.mpr (huv.symm ▸ ht0.mp htval)
      linarith
    simp [hsval, hyt, flexibilitySignal, hy0]

/-- Strict vector dominance forces strict preference for the menu. -/
theorem flexibilityVector_strict {U : Menu X → ℝ} (hU : FlexibilityAxioms U)
    {s t : Menu X} (h : flexibilityVector U s < flexibilityVector U t) : U s < U t := by
  apply lt_of_le_of_ne (flexibilityVector_order hU h.le)
  intro he
  exact h.ne (flexibilityVector_eq_of_comparable_tie hU h.le he)

/-- A numerical aggregator on all vectors, selected from representatives on the actual range. -/
noncomputable def flexibilityAggregator (U : Menu X → ℝ) (v : Menu X → ℝ) : ℝ := by
  classical
  exact if h : ∃ s, flexibilityVector U s = v then U h.choose else 0

/-- The aggregator recovers the original menu valuation exactly. -/
theorem flexibilityAggregator_value {U : Menu X → ℝ} (hU : FlexibilityAxioms U)
    (s : Menu X) : flexibilityAggregator U (flexibilityVector U s) = U s := by
  classical
  unfold flexibilityAggregator
  split_ifs with h
  · have he := h.choose_spec
    exact le_antisymm (flexibilityVector_order hU he.le)
      (flexibilityVector_order hU he.ge)
  · exact False.elim (h ⟨s, rfl⟩)

/-- The aggregator is strictly increasing on the attainable vectors of statewise maxima. -/
theorem flexibilityAggregator_strictMonoOn {U : Menu X → ℝ} (hU : FlexibilityAxioms U) :
    StrictMonoOn (flexibilityAggregator U) (Set.range (flexibilityVector U)) := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ h
  rw [flexibilityAggregator_value hU, flexibilityAggregator_value hU]
  exact flexibilityVector_strict hU h

/-- Increasing statewise maximum representations satisfy both preference-for-flexibility axioms. -/
theorem statewise_representation_flexibility {S : Type*} (w : X → S → ℝ)
    (a : (S → ℝ) → ℝ)
    (ha : StrictMonoOn a (Set.range (fun s : Menu X => fun k => menuValue (fun x => w x k) s))) :
    FlexibilityAxioms (fun s => a (fun k => menuValue (fun x => w x k) s)) := by
  let v : Menu X → S → ℝ := fun s k => menuValue (fun x => w x k) s
  have hmono : ∀ s t : Menu X, s.1 ⊆ t.1 → v s ≤ v t := by
    intro s t hst k
    exact menuValue_mono _ hst
  constructor
  · intro s t hst
    rcases lt_or_eq_of_le (hmono s t hst) with h | h
    · exact (ha ⟨s, rfl⟩ ⟨t, rfl⟩ h).le
    · exact (congrArg a h).le
  · intro s t hst he q
    have hveq : v s = v t := by
      rcases lt_or_eq_of_le (hmono s t hst) with h | h
      · exact False.elim ((ha ⟨s, rfl⟩ ⟨t, rfl⟩ h).ne he)
      · exact h
    apply congrArg a
    funext k
    rw [menuValue_union, menuValue_union]
    exact congrArg (fun z => max z (menuValue (fun x => w x k) q)) (congrFun hveq k)

/-- The numerical version of Problem 7.4, with a finite state space and exact recovery of values. -/
theorem flexibility_representation [Finite X] (U : Menu X → ℝ) :
    FlexibilityAxioms U ↔
      ∃ (S : Type u) (_ : Finite S) (w : X → S → ℝ) (a : (S → ℝ) → ℝ),
        (∀ s, a (fun k => menuValue (fun x => w x k) s) = U s) ∧
        StrictMonoOn a (Set.range (fun s : Menu X => fun k => menuValue (fun x => w x k) s)) := by
  constructor
  · intro h
    exact ⟨Menu X, inferInstance, flexibilitySignal U, flexibilityAggregator U,
      flexibilityAggregator_value h, flexibilityAggregator_strictMonoOn h⟩
  · rintro ⟨S, _, w, a, hval, ha⟩
    have he : (fun s => a (fun k => menuValue (fun x => w x k) s)) = U := funext hval
    exact he ▸ statewise_representation_flexibility w a ha

/-- The two preference axioms printed in Problem 7.4. -/
def MenuFlexibility (r : Menu X → Menu X → Prop) : Prop :=
  (∀ s t, s.1 ⊆ t.1 → r t s) ∧
    (∀ s t, s.1 ⊆ t.1 → Indifferent r t s →
      ∀ v, Indifferent r (menuUnion s v) (menuUnion t v))

/-- **Problem 7.4**, p. 165. Rational preference has the finite subjective-state representation. -/
theorem problem_7_4 [Finite X] (r : Menu X → Menu X → Prop) (hr : Rational r) :
    MenuFlexibility r ↔
      ∃ (S : Type u) (_ : Finite S) (w : X → S → ℝ) (a : (S → ℝ) → ℝ),
        Represents (fun s => a (fun k => menuValue (fun x => w x k) s)) r ∧
        StrictMonoOn a (Set.range (fun s : Menu X => fun k => menuValue (fun x => w x k) s)) := by
  constructor
  · intro h
    let U := FiniteUtility r
    have hrep : Represents U r := proposition_1_8 hr
    have hU : FlexibilityAxioms U := by
      constructor
      · intro s t hst
        exact (hrep t s).mp (h.1 s t hst)
      · intro s t hst he v
        have hi : Indifferent r t s :=
          ⟨(hrep t s).mpr he.le, (hrep s t).mpr he.ge⟩
        have hu := h.2 s t hst hi v
        exact le_antisymm ((hrep _ _).mp hu.2) ((hrep _ _).mp hu.1)
    obtain ⟨S, hS, w, a, hval, hmono⟩ := (flexibility_representation U).mp hU
    refine ⟨S, hS, w, a, ?_, hmono⟩
    intro s t
    dsimp only
    rw [hval, hval]
    exact hrep s t
  · rintro ⟨S, _, w, a, hrep, hmono⟩
    have hU := statewise_representation_flexibility w a hmono
    constructor
    · intro s t hst
      exact (hrep t s).mpr (hU.1 s t hst)
    · intro s t hst hi v
      have he := le_antisymm ((hrep t s).mp hi.1) ((hrep s t).mp hi.2)
      have hv := hU.2 s t hst he v
      exact ⟨(hrep _ _).mpr hv.ge, (hrep _ _).mpr hv.le⟩

end Kreps.DynamicChoice
