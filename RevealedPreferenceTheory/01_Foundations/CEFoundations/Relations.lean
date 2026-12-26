/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Order.Zorn
import Mathlib.Order.Extension.Linear
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases

/-!
# Binary relations

Chambers and Echenique, *Revealed Preference Theory*, §1.1.1-1.1.2 and §1.2, pp. 1-3.

A binary relation on `X` is `R : X → X → Prop`. The module fixes the vocabulary of the whole book:
strict part, indifference part, extension, strict extension, complete, transitive, quasitransitive,
weak order (preference relation), linear order (strict preference), partial order. It proves the
small facts of the text, and Zorn's lemma in the form in which the book states it.
All properties are plain propositions about `R`, never type-class assumptions.
-/

namespace CE.Foundations

variable {X : Type*}

/-- The strict (asymmetric) part `P_R` of a relation, p. 1. -/
def StrictPart (R : X → X → Prop) (x y : X) : Prop := R x y ∧ ¬ R y x

/-- The indifference (symmetric) part `I_R` of a relation, p. 1. -/
def IndiffPart (R : X → X → Prop) (x y : X) : Prop := R x y ∧ R y x

/-- `x` and `y` are unordered by `R`, p. 1. -/
def Unordered (R : X → X → Prop) (x y : X) : Prop := ¬ R x y ∧ ¬ R y x

/-- `B` is an extension of `R`: `R ⊆ B` and `P_R ⊆ P_B`, p. 1. -/
def IsExtension (B R : X → X → Prop) : Prop :=
  (∀ x y, R x y → B x y) ∧ ∀ x y, StrictPart R x y → StrictPart B x y

/-- `B` is a strict extension of `R`: an extension ordering some pair that `R` leaves unordered. -/
def IsStrictExtension (B R : X → X → Prop) : Prop :=
  IsExtension B R ∧ ∃ x y, Unordered R x y ∧ ¬ Unordered B x y

/-- `R` is complete, p. 1. -/
def CompleteRel (R : X → X → Prop) : Prop := ∀ x y, R x y ∨ R y x

/-- `R` is transitive, p. 1. -/
def TransitiveRel (R : X → X → Prop) : Prop := ∀ x y z, R x y → R y z → R x z

/-- `R` is quasitransitive: its strict part is transitive, p. 1. -/
def Quasitransitive (R : X → X → Prop) : Prop := TransitiveRel (StrictPart R)

/-- `R` is reflexive, p. 1. -/
def ReflexiveRel (R : X → X → Prop) : Prop := ∀ x, R x x

/-- `R` is irreflexive, p. 1. -/
def IrreflexiveRel (R : X → X → Prop) : Prop := ∀ x, ¬ R x x

/-- `R` is symmetric, p. 1. -/
def SymmetricRel (R : X → X → Prop) : Prop := ∀ x y, R x y → R y x

/-- `R` is antisymmetric, p. 1. -/
def AntisymmetricRel (R : X → X → Prop) : Prop := ∀ x y, x ≠ y → R x y → ¬ R y x

/-- `R` is asymmetric: `x R y` excludes `y R x`. -/
def AsymmetricRel (R : X → X → Prop) : Prop := ∀ x y, R x y → ¬ R y x

/-- Weak order, that is, (rational) preference relation: complete and transitive, pp. 2-3. -/
structure IsPreference (R : X → X → Prop) : Prop where
  complete : CompleteRel R
  trans : TransitiveRel R

/-- Linear order, that is, strict preference relation, pp. 2-3. -/
structure IsStrictPreference (R : X → X → Prop) : Prop where
  complete : CompleteRel R
  trans : TransitiveRel R
  antisymm : AntisymmetricRel R

/-- Equivalence relation, p. 2. -/
structure IsEquivalenceRel (R : X → X → Prop) : Prop where
  refl : ReflexiveRel R
  symm : SymmetricRel R
  trans : TransitiveRel R

/-- Partial order, p. 2. -/
structure IsPartialOrderRel (R : X → X → Prop) : Prop where
  refl : ReflexiveRel R
  trans : TransitiveRel R
  antisymm : AntisymmetricRel R

variable {R B : X → X → Prop}

theorem StrictPart.weak {x y : X} (h : StrictPart R x y) : R x y := h.1

/-- Completeness means that no pair is left unordered, p. 1. -/
theorem claim_1_1_complete_iff_not_unordered : CompleteRel R ↔ ∀ x y, ¬ Unordered R x y := by
  unfold CompleteRel Unordered
  exact forall_congr' fun x => forall_congr' fun y => by tauto

/-- A complete relation is reflexive, p. 1. -/
theorem claim_1_1_complete_reflexive (h : CompleteRel R) : ReflexiveRel R :=
  fun x => (h x x).elim id id

/-- The strict part of any relation is asymmetric. -/
theorem strictPart_asymm : AsymmetricRel (StrictPart R) := fun _ _ h h' => h.2 h'.1

/-- The strict part of any relation is irreflexive. -/
theorem strictPart_irrefl : IrreflexiveRel (StrictPart R) := fun _ h => h.2 h.1

/-- For a complete relation, `¬ y R x` already gives `x` strictly above `y`. -/
theorem CompleteRel.strictPart_iff (h : CompleteRel R) {x y : X} :
    StrictPart R x y ↔ ¬ R y x :=
  ⟨fun hs => hs.2, fun hn => ⟨(h x y).resolve_right hn, hn⟩⟩

/-- For a complete relation, `x R y` is the negation of `y` strictly above `x`. -/
theorem CompleteRel.not_strictPart_iff (h : CompleteRel R) {x y : X} :
    ¬ StrictPart R y x ↔ R x y := by
  rw [h.strictPart_iff, not_not]

/-- A weak comparison followed by a strict one is strict. -/
theorem TransitiveRel.weak_strict (h : TransitiveRel R) {x y z : X} (hxy : R x y)
    (hyz : StrictPart R y z) : StrictPart R x z :=
  ⟨h _ _ _ hxy hyz.1, fun hzx => hyz.2 (h _ _ _ hzx hxy)⟩

/-- A strict comparison followed by a weak one is strict. -/
theorem TransitiveRel.strict_weak (h : TransitiveRel R) {x y z : X} (hxy : StrictPart R x y)
    (hyz : R y z) : StrictPart R x z :=
  ⟨h _ _ _ hxy.1 hyz, fun hzx => hxy.2 (h _ _ _ hyz hzx)⟩

/-- A transitive relation is quasitransitive. -/
theorem TransitiveRel.quasitransitive (h : TransitiveRel R) : Quasitransitive R :=
  fun _ _ _ hxy hyz => h.weak_strict hxy.1 hyz

theorem IsPreference.refl (h : IsPreference R) : ReflexiveRel R :=
  claim_1_1_complete_reflexive h.complete

/-- The strict part of a preference relation is asymmetric and transitive, p. 3. -/
theorem claim_1_2_strictPart (h : IsPreference R) :
    AsymmetricRel (StrictPart R) ∧ TransitiveRel (StrictPart R) :=
  ⟨strictPart_asymm, h.trans.quasitransitive⟩

/-- The indifference part of a preference relation is an equivalence relation, p. 3. -/
theorem claim_1_2_indiffPart (h : IsPreference R) : IsEquivalenceRel (IndiffPart R) :=
  ⟨fun x => ⟨h.refl x, h.refl x⟩, fun _ _ hxy => ⟨hxy.2, hxy.1⟩,
    fun _ _ _ hxy hyz => ⟨h.trans _ _ _ hxy.1 hyz.1, h.trans _ _ _ hyz.2 hxy.2⟩⟩

/-- Exactly the relations that are preferences and antisymmetric are strict preferences, p. 3. -/
theorem claim_1_2_strictPreference_iff :
    IsStrictPreference R ↔ IsPreference R ∧ AntisymmetricRel R :=
  ⟨fun h => ⟨⟨h.complete, h.trans⟩, h.antisymm⟩, fun h => ⟨h.1.complete, h.1.trans, h.2⟩⟩

/-- In a strict preference, distinct alternatives are strictly ranked. -/
theorem IsStrictPreference.strict_of_ne (h : IsStrictPreference R) {x y : X} (hne : x ≠ y)
    (hxy : R x y) : StrictPart R x y := ⟨hxy, h.antisymm x y hne hxy⟩

theorem IsStrictPreference.isPreference (h : IsStrictPreference R) : IsPreference R :=
  ⟨h.complete, h.trans⟩

/-- A linear order is a partial order. -/
theorem IsStrictPreference.isPartialOrderRel (h : IsStrictPreference R) : IsPartialOrderRel R :=
  ⟨claim_1_1_complete_reflexive h.complete, h.trans, h.antisymm⟩

/-- An antisymmetric relation containing `R` is an extension of `R` in the sense of p. 1. -/
theorem isExtension_of_antisymm (hB : AntisymmetricRel B) (h : ∀ x y, R x y → B x y) :
    IsExtension B R := by
  refine ⟨h, fun x y hxy => ⟨h x y hxy.1, hB x y ?_ (h x y hxy.1)⟩⟩
  rintro rfl
  exact hxy.2 hxy.1

/-- An extension of an incomplete relation to a complete one is a strict extension, p. 1. -/
theorem isStrictExtension_of_complete (h : IsExtension B R) (hB : CompleteRel B)
    (hR : ¬ CompleteRel R) : IsStrictExtension B R := by
  rw [claim_1_1_complete_iff_not_unordered] at hB hR
  push Not at hR
  obtain ⟨x, y, hxy⟩ := hR
  exact ⟨h, x, y, hxy, hB x y⟩

/-! ### Links with Mathlib's order classes -/

/-- The order `≥` of a partially ordered type is a partial order in the sense of p. 2. -/
theorem isPartialOrderRel_ge (α : Type*) [PartialOrder α] :
    IsPartialOrderRel (fun x y : α => y ≤ x) :=
  ⟨fun _ => le_rfl, fun _ _ _ hxy hyz => hyz.trans hxy, fun _ _ hne hxy hyx =>
    hne (le_antisymm hyx hxy)⟩

/-- The order `≥` of a linearly ordered type is a linear order in the sense of p. 2. In particular
`≥` on the real line is one, p. 3. -/
theorem claim_1_1_ge_linear (α : Type*) [LinearOrder α] :
    IsStrictPreference (fun x y : α => y ≤ x) :=
  ⟨fun x y => le_total y x, (isPartialOrderRel_ge α).trans, (isPartialOrderRel_ge α).antisymm⟩

/-- The strict part of `≥` is `>`. -/
theorem strictPart_ge {α : Type*} [Preorder α] (x y : α) :
    StrictPart (fun x y : α => y ≤ x) x y ↔ y < x := lt_iff_le_not_ge.symm

/-- The constant relation is a preference relation: every type carries one. -/
theorem isPreference_true (X : Type*) : IsPreference (fun _ _ : X => True) :=
  ⟨fun _ _ => Or.inl trivial, fun _ _ _ _ _ => trivial⟩

/-- Indifference between two of three alternatives: a preference that is not a strict one. -/
theorem claim_1_2_preference_not_strict :
    ∃ R : Fin 3 → Fin 3 → Prop, IsPreference R ∧ ¬ IsStrictPreference R ∧
      StrictPart R 2 0 ∧ IndiffPart R 0 1 := by
  refine ⟨fun x y => y.val / 2 ≤ x.val / 2, ⟨fun x y => le_total _ _,
    fun _ _ _ h h' => h'.trans h⟩, fun h => ?_, ⟨by decide, by decide⟩, by decide, by decide⟩
  exact h.antisymm 0 1 (by decide) (by decide) (by decide)

/-- **Zorn's lemma** (p. 2), for a partial order given as a relation `ge x y`, read `x ≥ y`. The
empty chain is a chain, so `X` is nonempty under the hypothesis. -/
theorem zorn_lemma (ge : X → X → Prop) (h : IsPartialOrderRel ge)
    (hc : ∀ Y : Set X, (∀ x ∈ Y, ∀ y ∈ Y, ge x y ∨ ge y x) → ∃ b, ∀ y ∈ Y, ge b y) :
    ∃ m, ∀ x, ge x m → x = m := by
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded (r := fun x y => ge y x)
    (fun c hchain => hc c fun x hx y hy => by
      rcases eq_or_ne x y with rfl | hne
      · exact Or.inl (h.refl x)
      · exact (hchain hx hy hne).symm)
    (fun hab hbc => h.trans _ _ _ hbc hab)
  refine ⟨m, fun x hx => ?_⟩
  by_contra hne
  exact h.antisymm x m hne hx (hm x hx)

/-! ### The orders on Euclidean space -/

/-- On the real line `x > y` iff `x = y + z²` for some `z ≠ 0`, p. 2. -/
theorem claim_1_1_real_gt_iff (x y : ℝ) : x > y ↔ ∃ z : ℝ, z ≠ 0 ∧ x = y + z ^ 2 := by
  constructor
  · intro h
    refine ⟨√(x - y), (Real.sqrt_pos.2 (sub_pos.2 h)).ne', ?_⟩
    rw [Real.sq_sqrt (sub_pos.2 h).le]
    ring
  · rintro ⟨z, hz, rfl⟩
    have : 0 < z ^ 2 := by positivity
    linarith

variable {ι : Type*}

/-- `x > y` on Euclidean space means `x ≥ y` and `x ≠ y`, p. 3. -/
theorem claim_1_1_gt_iff (x y : ι → ℝ) : y < x ↔ (∀ i, y i ≤ x i) ∧ x ≠ y := by
  rw [lt_iff_le_and_ne]
  exact and_congr Iff.rfl ne_comm

/-- The three orders: `x ≫ y` (Mathlib's `StrongLT y x`) implies `x > y` when there is at least
one coordinate. -/
theorem gt_of_strongLT [Nonempty ι] {x y : ι → ℝ} (h : StrongLT y x) : y < x :=
  lt_of_strongLT h

/-- With at least two coordinates `>` is weaker than `≫`. -/
theorem claim_1_1_gt_not_strongLT :
    ∃ x y : Fin 2 → ℝ, y < x ∧ ¬ StrongLT y x := by
  refine ⟨![1, 0], 0, (claim_1_1_gt_iff _ _).2 ⟨fun i => ?_, fun h => ?_⟩, fun h => ?_⟩
  · fin_cases i <;> simp
  · simpa using congrFun h 0
  · simpa using h 1

/-- `≥` on Euclidean space is a partial order, p. 3. -/
theorem claim_1_1_euclidean_partialOrder (ι : Type*) :
    IsPartialOrderRel (fun x y : ι → ℝ => y ≤ x) := isPartialOrderRel_ge _

/-- With at least two coordinates `≥` is not complete on Euclidean space. -/
theorem claim_1_1_euclidean_not_complete :
    ¬ CompleteRel (fun x y : Fin 2 → ℝ => y ≤ x) := by
  intro h
  rcases h ![1, 0] ![0, 1] with h | h
  · have := h 1
    norm_num at this
  · have := h 0
    norm_num at this

/-- Euclidean space with `≥` is a lattice: the coordinatewise maximum is the least upper bound of
`{x, y}` and the coordinatewise minimum the greatest lower bound, p. 3. -/
theorem claim_1_1_euclidean_lattice (x y : ι → ℝ) :
    IsLUB {x, y} (fun i => max (x i) (y i)) ∧ IsGLB {x, y} (fun i => min (x i) (y i)) :=
  ⟨isLUB_pair, isGLB_pair⟩

end CE.Foundations
