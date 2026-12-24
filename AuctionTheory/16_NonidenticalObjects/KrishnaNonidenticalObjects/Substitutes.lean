/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaNonidenticalObjects.Packages

/-!
# Substitutes and complements

Krishna, *Auction Theory*, §16.3, pp. 230-231, and Problem 16.3, p. 237.

* `IsSubstitutes` is (16.6), decreasing marginal values, and `IsSubmodular` is (16.7);
  `equation_16_7` (`problem_16_3`) shows that they are equivalent.
* `IsComplements` is (16.8) and `IsSupermodular` is (16.9); `equation_16_9` shows that they are
  equivalent.
* Submodular values are subadditive, supermodular values are superadditive, and values that are
  both are additive.
* `claim_16_identical`: for identical units, (16.6) is the decreasing marginal values of the earlier
  chapters.

Monotonicity of the values is not used anywhere. `x(∅) = 0` is used only for the additivity results.
-/

namespace Krishna.NonidenticalObjects

variable {K : Type*} [DecidableEq K]

/-- **(16.6)** (Krishna, p. 230): the objects are substitutes for a buyer with values `x`: the
marginal value of an object `a` is smaller if the set of objects already in hand is larger. -/
def IsSubstitutes (x : PackageValue K) : Prop :=
  ∀ (a : K) (S T : Finset K), a ∉ S → a ∉ T → S ⊂ T →
    x (insert a T) - x T ≤ x (insert a S) - x S

/-- **(16.7)** (Krishna, p. 230): submodular values. -/
def IsSubmodular (x : PackageValue K) : Prop :=
  ∀ S T : Finset K, x (S ∪ T) + x (S ∩ T) ≤ x S + x T

/-- **(16.8)** (Krishna, p. 231): the objects are complements for a buyer with values `x`: the
marginal value of an object `a` is larger if the set of objects already in hand is larger. -/
def IsComplements (x : PackageValue K) : Prop :=
  ∀ (a : K) (S T : Finset K), a ∉ S → a ∉ T → S ⊂ T →
    x (insert a S) - x S ≤ x (insert a T) - x T

/-- **(16.9)** (Krishna, p. 231): supermodular values. By footnote 2 these are the convex
characteristic functions of the theory of cooperative games. -/
def IsSupermodular (x : PackageValue K) : Prop :=
  ∀ S T : Finset K, x S + x T ≤ x (S ∪ T) + x (S ∩ T)

/-- Krishna, p. 231: subadditive values. -/
def IsSubadditive (x : PackageValue K) : Prop :=
  ∀ S T : Finset K, Disjoint S T → x (S ∪ T) ≤ x S + x T

/-- Krishna, p. 231: superadditive values. -/
def IsSuperadditive (x : PackageValue K) : Prop :=
  ∀ S T : Finset K, Disjoint S T → x S + x T ≤ x (S ∪ T)

/-- Krishna, p. 231: additive values: the value of a package is the sum of the values of its
objects. -/
def IsAdditive (x : PackageValue K) : Prop := ∀ S : Finset K, x S = ∑ a ∈ S, x {a}

/-- Under (16.6) the marginal value of a whole set `D` of objects is smaller if the set of objects
already in hand is larger. -/
theorem IsSubstitutes.marginal_le {x : PackageValue K} (h : IsSubstitutes x) {A B : Finset K}
    (hAB : A ⊆ B) (D : Finset K) (hD : Disjoint B D) :
    x (B ∪ D) - x B ≤ x (A ∪ D) - x A := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert a D haD ih =>
    rw [Finset.disjoint_insert_right] at hD
    have h1 := ih hD.2
    have haB : a ∉ B ∪ D := by simp [hD.1, haD]
    have haA : a ∉ A ∪ D := by
      simp only [Finset.mem_union, not_or]; exact ⟨fun h => hD.1 (hAB h), haD⟩
    have h2 : x (insert a (B ∪ D)) - x (B ∪ D) ≤ x (insert a (A ∪ D)) - x (A ∪ D) := by
      rcases (Finset.union_subset_union_left (t := D) hAB).eq_or_ssubset with he | hs
      · rw [he]
      · exact h a _ _ haA haB hs
    rw [Finset.union_insert, Finset.union_insert]
    linarith

/-- **Claim** (Krishna, p. 230): (16.6) and (16.7) are equivalent. No monotonicity is needed. -/
theorem equation_16_7 (x : PackageValue K) : IsSubstitutes x ↔ IsSubmodular x := by
  constructor
  · intro h S T
    have h1 := h.marginal_le (Finset.inter_subset_right (s₁ := S) (s₂ := T)) (S \ T)
      Finset.disjoint_sdiff
    have h2 : S ∩ T ∪ S \ T = S := by
      rw [Finset.union_comm]; exact Finset.sdiff_union_inter S T
    rw [Finset.union_sdiff_self_eq_union, Finset.union_comm T S, h2] at h1
    linarith
  · intro h a S T haS haT hST
    have h1 := h (insert a S) T
    have h2 : insert a S ∪ T = insert a T := by
      rw [Finset.insert_union, Finset.union_eq_right.2 hST.subset]
    have h3 : insert a S ∩ T = S := by
      rw [Finset.insert_inter_of_notMem haT, Finset.inter_eq_left.2 hST.subset]
    rw [h2, h3] at h1
    linarith

/-- **Problem 16.3** (Krishna, p. 237): the conditions (16.6) and (16.7) are equivalent. -/
theorem problem_16_3 (x : PackageValue K) :
    (∀ (a : K) (S T : Finset K), a ∉ S → a ∉ T → S ⊂ T →
      x (T ∪ {a}) - x T ≤ x (S ∪ {a}) - x S) ↔
    ∀ S T : Finset K, x (S ∪ T) + x (S ∩ T) ≤ x S + x T := by
  simp only [Finset.union_singleton]
  exact equation_16_7 x

/-- Complements are substitutes for the negative of the values. -/
theorem isComplements_iff_neg (x : PackageValue K) :
    IsComplements x ↔ IsSubstitutes (-x) := by
  refine forall_congr' fun a => forall_congr' fun S => forall_congr' fun T =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_
  simp only [Pi.neg_apply]
  constructor <;> intro h <;> linarith

/-- **Claim** (Krishna, p. 231): (16.8) and (16.9) are equivalent. No monotonicity is needed. -/
theorem equation_16_9 (x : PackageValue K) : IsComplements x ↔ IsSupermodular x := by
  rw [isComplements_iff_neg, equation_16_7]
  refine forall_congr' fun S => forall_congr' fun T => ?_
  simp only [Pi.neg_apply]
  constructor <;> intro h <;> linarith

/-- **Claim** (Krishna, pp. 230-231): if the objects are substitutes, then `x(·)` is subadditive. -/
theorem claim_16_subadditive {x : PackageValue K} (h0 : x ∅ = 0) (h : IsSubstitutes x) :
    IsSubadditive x := fun S T hST => by
  have := (equation_16_7 x).1 h S T
  rwa [Finset.disjoint_iff_inter_eq_empty.1 hST, h0, add_zero] at this

/-- **Claim** (Krishna, p. 231): if the objects are complements, then `x(·)` is superadditive. -/
theorem claim_16_superadditive {x : PackageValue K} (h0 : x ∅ = 0) (h : IsComplements x) :
    IsSuperadditive x := fun S T hST => by
  have := (equation_16_9 x).1 h S T
  rwa [Finset.disjoint_iff_inter_eq_empty.1 hST, h0, add_zero] at this

/-- **Claim** (Krishna, p. 231): the values are additive iff `x(∅) = 0` and both (16.6) and (16.8)
hold. -/
theorem claim_16_additive (x : PackageValue K) :
    IsAdditive x ↔ x ∅ = 0 ∧ IsSubstitutes x ∧ IsComplements x := by
  constructor
  · intro h
    have hm : ∀ (a : K) (S : Finset K), a ∉ S → x (insert a S) - x S = x {a} := fun a S ha => by
      rw [h (insert a S), Finset.sum_insert ha, h S]; ring
    exact ⟨by rw [h ∅]; simp, fun a S T hS hT _ => by rw [hm a S hS, hm a T hT],
      fun a S T hS hT _ => by rw [hm a S hS, hm a T hT]⟩
  · rintro ⟨h0, h1, h2⟩ S
    induction S using Finset.induction_on with
    | empty => simp [h0]
    | insert a S ha ih =>
      have hd : Disjoint {a} S := Finset.disjoint_singleton_left.2 ha
      have h3 := claim_16_subadditive h0 h1 {a} S hd
      have h4 := claim_16_superadditive h0 h2 {a} S hd
      rw [Finset.sum_insert ha, ← ih, Finset.insert_eq]
      linarith

/-- **Claim** (Krishna, p. 231): with additive values the marginal value of an object `a` does not
depend on the other objects obtained. -/
theorem claim_16_unrelated {x : PackageValue K} (h : IsAdditive x) {a : K} {S : Finset K}
    (ha : a ∉ S) : x (insert a S) - x S = x {a} := by
  rw [h (insert a S), Finset.sum_insert ha, h S]; ring

/-- **Claim** (Krishna, p. 230): for identical units, where the value `f(|S|)` of a package depends
only on the number of units, (16.6) says that the marginal values of additional units decline. -/
theorem claim_16_identical [Fintype K] (f : ℕ → ℝ) :
    IsSubstitutes (fun S : Finset K => f S.card) ↔
      ∀ k, k + 2 ≤ Fintype.card K → f (k + 2) - f (k + 1) ≤ f (k + 1) - f k := by
  constructor
  · intro h k hk
    obtain ⟨U, -, hU⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset K)) (n := k + 2)
      (by rwa [Finset.card_univ])
    obtain ⟨a, T, haT, rfl, hT⟩ := Finset.card_eq_succ.1 hU
    obtain ⟨b, S, hbS, rfl, hS⟩ := Finset.card_eq_succ.1 hT
    have haS : a ∉ S := fun hs => haT (Finset.mem_insert_of_mem hs)
    have h1 := h a S (insert b S) haS haT (Finset.ssubset_insert hbS)
    simp only [Finset.card_insert_of_notMem haT, Finset.card_insert_of_notMem haS,
      Finset.card_insert_of_notMem hbS, hS] at h1
    exact h1
  · intro h a S T haS haT hST
    simp only [Finset.card_insert_of_notMem haS, Finset.card_insert_of_notMem haT]
    have hT : T.card + 1 ≤ Fintype.card K := by
      rw [← Finset.card_insert_of_notMem haT]; exact Finset.card_le_univ _
    have key : ∀ n, S.card ≤ n → n + 1 ≤ Fintype.card K →
        f (n + 1) - f n ≤ f (S.card + 1) - f S.card := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ n _ ih => intro hc; exact (h n hc).trans (ih (by omega))
    exact key _ (Finset.card_le_card hST.subset) hT

end Krishna.NonidenticalObjects
