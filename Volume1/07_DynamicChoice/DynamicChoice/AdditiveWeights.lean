/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.MenuClosure

/-!
# Nonnegative weights on closed menus

Kreps I, Problem 7.4, p. 165, additive-representation remark. Weights are constructed
backwards through strict supersets. A sufficiently rapidly decreasing positive rank
transform ensures every weight is nonnegative. The construction permits tied menus
with different closures; it does not impose an arbitrary tie-breaking order.
-/

namespace Kreps.DynamicChoice

open scoped BigOperators

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Residual mass assigned to a closed menu after the masses of its strict closed supersets. -/
noncomputable def closedMenuWeight (rank : Finset X → ℕ) (f : Finset X → ℝ)
    (A : Finset X) : ℝ := by
  classical
  exact if RankClosed rank A then f A -
    ∑ B : {B : Finset X // A ⊂ B ∧ RankClosed rank B}, closedMenuWeight rank f B.val else 0
termination_by Fintype.card X - A.card
decreasing_by
  have hl := Finset.card_lt_card B.property.1
  have hb := Finset.card_le_univ B.val
  omega

/-- Rapid decay along strict closed supersets makes every recursively constructed mass positive. -/
theorem closedMenuWeight_bounds (rank : Finset X → ℕ) (f : Finset X → ℝ)
    (hf : ∀ A, 0 < f A)
    (hd : ∀ A B, RankClosed rank A → A ⊂ B →
      f B ≤ f A / ((Fintype.card (Finset X) : ℝ) + 1)) (A : Finset X) :
    0 ≤ closedMenuWeight rank f A ∧ closedMenuWeight rank f A ≤ f A := by
  classical
  induction A using (measure (fun A : Finset X => Fintype.card X - A.card)).wf.induction with
  | h A ih =>
      have hB (B : {B : Finset X // A ⊂ B ∧ RankClosed rank B}) :
          0 ≤ closedMenuWeight rank f B.val ∧ closedMenuWeight rank f B.val ≤ f B.val := by
        apply ih B.val
        change Fintype.card X - B.val.card < Fintype.card X - A.card
        have hl := Finset.card_lt_card B.property.1
        have hb := Finset.card_le_univ B.val
        omega
      by_cases hA : RankClosed rank A
      · rw [closedMenuWeight, ite_eq_left hA]
        have hsum0 : 0 ≤ ∑ B : {B : Finset X // A ⊂ B ∧ RankClosed rank B},
            closedMenuWeight rank f B.val := Finset.sum_nonneg fun B _ => (hB B).1
        have hsum : (∑ B : {B : Finset X // A ⊂ B ∧ RankClosed rank B},
            closedMenuWeight rank f B.val) ≤
            (Fintype.card (Finset X) : ℝ) * (f A / ((Fintype.card (Finset X) : ℝ) + 1)) := by
          calc
            _ ≤ ∑ _B : {B : Finset X // A ⊂ B ∧ RankClosed rank B},
                f A / ((Fintype.card (Finset X) : ℝ) + 1) := by
              apply Finset.sum_le_sum
              intro B hB'
              exact (hB B).2.trans (hd A B.val hA B.property.1)
            _ = (Fintype.card {B : Finset X // A ⊂ B ∧ RankClosed rank B} : ℝ) *
                (f A / ((Fintype.card (Finset X) : ℝ) + 1)) := by simp
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (by exact_mod_cast (Fintype.card_subtype_le
                (fun B : Finset X => A ⊂ B ∧ RankClosed rank B)))
              (div_nonneg (hf A).le (by positivity))
        have hstrict : (Fintype.card (Finset X) : ℝ) *
            (f A / ((Fintype.card (Finset X) : ℝ) + 1)) < f A := by
          have hn : (0 : ℝ) ≤ Fintype.card (Finset X) := Nat.cast_nonneg _
          have hp := hf A
          rw [← mul_div_assoc]
          apply (div_lt_iff₀ (by positivity : 0 < (Fintype.card (Finset X) : ℝ) + 1)).mpr
          nlinarith
        constructor <;> linarith
      · rw [closedMenuWeight, ite_eq_right hA]
        exact ⟨le_rfl, (hf A).le⟩

/-- Menus that are not closed receive no state mass. -/
theorem closedMenuWeight_zero (rank : Finset X → ℕ) (f : Finset X → ℝ)
    (A : Finset X) (hA : ¬ RankClosed rank A) : closedMenuWeight rank f A = 0 := by
  rw [closedMenuWeight, ite_eq_right hA]

/-- At a closed menu, the accumulated mass of all supersets equals its transformed value. -/
theorem closedMenuWeight_sum_closed (rank : Finset X → ℕ) (f : Finset X → ℝ)
    (A : Finset X) (hA : RankClosed rank A) :
    (∑ B : Finset X, if A ⊆ B then closedMenuWeight rank f B else 0) = f A := by
  classical
  have he B : (if A ⊆ B then closedMenuWeight rank f B else 0) =
      (if B = A then closedMenuWeight rank f A else 0) +
        (if A ⊂ B ∧ RankClosed rank B then closedMenuWeight rank f B else 0) := by
    by_cases hBA : B = A
    · subst B
      simp
    · by_cases hB : RankClosed rank B
      · simp [hBA, hB, Finset.ssubset_iff_subset_ne, Ne.symm hBA]
      · simp [closedMenuWeight_zero rank f B hB, hBA, hB]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hs : (∑ B : Finset X,
      if A ⊂ B ∧ RankClosed rank B then closedMenuWeight rank f B else 0) =
      ∑ B : {B : Finset X // A ⊂ B ∧ RankClosed rank B}, closedMenuWeight rank f B.val := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  rw [hs]
  nth_rw 1 [closedMenuWeight]
  rw [ite_eq_left hA]
  ring

/-- Rank-preserving closure extends the mass identity from closed to arbitrary menus. -/
theorem closedMenuWeight_sum {rank : Finset X → ℕ} (hr : FinsetFlexibility rank)
    (f : Finset X → ℝ) (hf : ∀ A, f (menuRankClosure rank A) = f A) (A : Finset X) :
    (∑ B : Finset X, if A ⊆ B then closedMenuWeight rank f B else 0) = f A := by
  classical
  have he B : (if A ⊆ B then closedMenuWeight rank f B else 0) =
      if menuRankClosure rank A ⊆ B then closedMenuWeight rank f B else 0 := by
    by_cases hB : RankClosed rank B
    · simp only [closed_superset_iff hr A B hB]
    · simp [closedMenuWeight_zero rank f B hB]
  simp_rw [he]
  rw [closedMenuWeight_sum_closed rank f _ (menuRankClosure_closed hr A), hf]

/-- A state pays its mass exactly for outcomes outside its associated closed menu. -/
noncomputable def closedStateUtility (w : Finset X → ℝ) (x : X) (C : Finset X) : ℝ :=
  if x ∈ C then 0 else w C

omit [Fintype X] in
/-- The best outcome in a state earns its mass exactly when the menu escapes the state set. -/
theorem closedStateUtility_max (w : Finset X → ℝ) (hw : ∀ C, 0 ≤ w C)
    (A : Menu X) (C : Finset X) :
    menuValue (fun x => closedStateUtility w x C) A = if A.val ⊆ C then 0 else w C := by
  classical
  by_cases hAC : A.val ⊆ C
  · rw [ite_eq_left hAC]
    obtain ⟨x, hx, he⟩ := menuValue_attained (fun x => closedStateUtility w x C) A
    rw [he]
    simp [closedStateUtility, hAC hx]
  · rw [ite_eq_right hAC]
    apply le_antisymm
    · apply Finset.sup'_le A.property
      intro x hx
      unfold closedStateUtility
      split_ifs <;> first | exact hw C | exact le_rfl
    · obtain ⟨x, hx, hxC⟩ := Finset.not_subset.mp hAC
      have he := Finset.le_sup' (fun x => closedStateUtility w x C) hx
      change closedStateUtility w x C ≤ menuValue (fun x => closedStateUtility w x C) A at he
      simpa only [closedStateUtility, ite_eq_right hxC] using he

/-- Nonnegative closed-menu masses give an additive sum of statewise maximum utilities. -/
theorem closedStateUtility_representation {rank : Finset X → ℕ} (hr : FinsetFlexibility rank)
    (f : Finset X → ℝ) (hf : ∀ A, f (menuRankClosure rank A) = f A)
    (hw : ∀ C, 0 ≤ closedMenuWeight rank f C) (A : Menu X) :
    (∑ C : Finset X, menuValue (fun x => closedStateUtility (closedMenuWeight rank f) x C) A) =
      f ∅ - f A.val := by
  classical
  simp_rw [closedStateUtility_max _ hw]
  have he C : (if A.val ⊆ C then 0 else closedMenuWeight rank f C) =
      closedMenuWeight rank f C - (if A.val ⊆ C then closedMenuWeight rank f C else 0) := by
    split_ifs <;> ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib, closedMenuWeight_sum hr f hf A.val]
  have htotal := closedMenuWeight_sum hr f hf ∅
  simpa only [Finset.empty_subset, ite_true] using congrArg (fun z => z - f A.val) htotal

/-- A decay factor smaller than the reciprocal of the number of potential subjective states. -/
noncomputable def rankDecayFactor (X : Type*) [Fintype X] : ℝ :=
  1 / ((Fintype.card (Finset X) : ℝ) + 1)

omit [DecidableEq X] in
/-- The finite state space makes the rank decay factor strictly between zero and one. -/
theorem rankDecayFactor_bounds : 0 < rankDecayFactor X ∧ rankDecayFactor X < 1 := by
  have hn : (0 : ℝ) < Fintype.card (Finset X) := by
    exact_mod_cast Fintype.card_pos
  unfold rankDecayFactor
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity)).mpr
    linarith

/-- Exponentially transformed ranks decay fast enough along strict closed supersets. -/
theorem rankDecay_superset {rank : Finset X → ℕ} (hr : FinsetFlexibility rank)
    (A B : Finset X) (hA : RankClosed rank A) (hAB : A ⊂ B) :
    rankDecayFactor X ^ rank B ≤
      rankDecayFactor X ^ rank A / ((Fintype.card (Finset X) : ℝ) + 1) := by
  have h := pow_le_pow_of_le_one (rankDecayFactor_bounds (X := X)).1.le
    (rankDecayFactor_bounds (X := X)).2.le
    (Nat.succ_le_of_lt (rank_lt_of_closed_ssubset hr hA hAB))
  simpa only [pow_succ, rankDecayFactor, mul_one_div] using h

/-- The explicit exponentially transformed ranks produce nonnegative state masses. -/
theorem rankDecay_weights_nonneg {rank : Finset X → ℕ} (hr : FinsetFlexibility rank)
    (A : Finset X) : 0 ≤ closedMenuWeight rank (fun B => rankDecayFactor X ^ rank B) A :=
  (closedMenuWeight_bounds rank _ (fun B => pow_pos (rankDecayFactor_bounds (X := X)).1 (rank B))
    (rankDecay_superset hr) A).1

/-- Explicit additive subjective-state utilities for a finite preference rank. -/
noncomputable def additiveRankUtility (rank : Finset X → ℕ) (x : X) (C : Finset X) : ℝ :=
  closedStateUtility (closedMenuWeight rank (fun B => rankDecayFactor X ^ rank B)) x C

/-- The sum of subjective-state maxima is an exact increasing transform of the menu rank. -/
theorem additiveRankUtility_value {rank : Finset X → ℕ} (hr : FinsetFlexibility rank)
    (A : Menu X) :
    (∑ C : Finset X, menuValue (fun x => additiveRankUtility rank x C) A) =
      rankDecayFactor X ^ rank ∅ - rankDecayFactor X ^ rank A.val := by
  exact closedStateUtility_representation hr _
    (fun B => congrArg (fun n => rankDecayFactor X ^ n) (menuRankClosure_rank hr B))
    (rankDecay_weights_nonneg hr) A

/-- The additive maximum representation preserves every strict ranking and every indifference. -/
theorem additiveRankUtility_order {rank : Finset X → ℕ} (hr : FinsetFlexibility rank)
    (A B : Menu X) :
    (∑ C : Finset X, menuValue (fun x => additiveRankUtility rank x C) A) ≤
      (∑ C : Finset X, menuValue (fun x => additiveRankUtility rank x C) B) ↔
        rank A.val ≤ rank B.val := by
  rw [additiveRankUtility_value hr, additiveRankUtility_value hr, sub_le_sub_iff_left]
  exact pow_le_pow_iff_right_of_lt_one₀ (rankDecayFactor_bounds (X := X)).1
    (rankDecayFactor_bounds (X := X)).2

end Kreps.DynamicChoice
