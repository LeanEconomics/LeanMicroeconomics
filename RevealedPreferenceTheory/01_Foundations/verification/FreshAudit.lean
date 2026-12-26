import Mathlib.Order.Zorn
import Mathlib.Order.Extension.Linear
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Order.Preorder.Chain
import Mathlib.Data.Fin.VecNotation
import ChoicePreferenceUtility.CountableUtility
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.EReal.Operations
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.TFAE
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Order pairs, acyclicity and extension theorems

Chambers and Echenique, *Revealed Preference Theory*, §1.3, pp. 5-9: Observation 1.2, Lemma 1.3
(extension lemma), Theorem 1.4 (Szpilrajn), Theorem 1.5 (an order pair is acyclic iff some
preference relation extends it), Corollary 1.6, Lemmas 1.7 and 1.8. The set of alternatives is
arbitrary.

An order pair is given by two relations `R`, `P` with `IsOrderPair R P`, that is `P ⊆ R`. Acyclicity
is defined through the reflexive transitive closure of `R`, and `claim_1_3_acyclic_iff_no_cycle`
proves that this is the book's definition by finite sequences.

Departures. Sequences in the definitions of the transitive closure and of quasi-acyclicity have at
least two members: `claim_1_3_transClosure_printed_false` and `lemma_1_7_printed_false` show what
goes wrong with sequences of one member.
-/

namespace CE.Foundations

open Relation

variable {X : Type*}

/-- `⟨R, P⟩` is an order pair: `P ⊆ R`, p. 5. -/
def IsOrderPair (R P : X → X → Prop) : Prop := ∀ x y, P x y → R x y

/-- `⟨R', P'⟩` is an order pair extension of `⟨R, P⟩`, p. 5. -/
def OrderPairExtends (R' P' R P : X → X → Prop) : Prop :=
  (∀ x y, R x y → R' x y) ∧ ∀ x y, P x y → P' x y

/-- The sequence `x 0, …, x (L - 1)` is a cycle of length `L` of `⟨R, P⟩`: consecutive members are
related by `R` and the last is related to the first by `P`, p. 5. -/
def IsCycle (R P : X → X → Prop) (L : ℕ) (x : ℕ → X) : Prop :=
  1 ≤ L ∧ (∀ i, i + 1 < L → R (x i) (x (i + 1))) ∧ P (x (L - 1)) (x 0)

/-- `⟨R, P⟩` is acyclic, p. 5: no chain of `R`-comparisons is closed by a `P`-comparison. -/
def AcyclicPair (R P : X → X → Prop) : Prop := ∀ x y, ReflTransGen R x y → ¬ P y x

/-- A single relation `R` is acyclic when `⟨R, R⟩` is, p. 5. -/
def AcyclicRel (R : X → X → Prop) : Prop := AcyclicPair R R

/-- `⟨R, P⟩` is quasi-acyclic, p. 8: no chain of one or more `P`-comparisons is closed by an
`R`-comparison. -/
def QuasiAcyclicPair (R P : X → X → Prop) : Prop := ∀ x y, TransGen P x y → ¬ R y x

/-- `⟨R, P⟩` is asymmetric, p. 9. -/
def AsymmetricPair (R P : X → X → Prop) : Prop := ∀ x y, P x y → ¬ R y x

/-- `R ∪ {(a, b)}`. -/
def AddPair (R : X → X → Prop) (a b : X) (x y : X) : Prop := R x y ∨ (x = a ∧ y = b)

variable {R P R' P' B : X → X → Prop}

/-- `⟨R, P_R⟩` is an order pair, p. 5. -/
theorem claim_1_3_strictPart_isOrderPair (R : X → X → Prop) : IsOrderPair R (StrictPart R) :=
  fun _ _ h => h.1

/-- `B` extends `R` iff `⟨B, P_B⟩` is an order pair extension of `⟨R, P_R⟩`, p. 5. The book prints
the two pairs in the opposite order. -/
theorem claim_1_3_extension_iff :
    IsExtension B R ↔ OrderPairExtends B (StrictPart B) R (StrictPart R) := Iff.rfl

/-- The parenthesis on p. 5, read literally, makes `⟨R, P_R⟩` the larger pair: false. -/
theorem claim_1_3_extension_printed_false :
    ∃ B R : Bool → Bool → Prop, IsExtension B R ∧
      ¬ OrderPairExtends R (StrictPart R) B (StrictPart B) :=
  ⟨fun _ _ => True, fun _ _ => False, ⟨fun _ _ h => h.elim, fun _ _ h => h.1.elim⟩,
    fun h => h.1 true true trivial⟩

theorem OrderPairExtends.trans {R'' P'' : X → X → Prop} (h : OrderPairExtends R'' P'' R' P')
    (h' : OrderPairExtends R' P' R P) : OrderPairExtends R'' P'' R P :=
  ⟨fun x y hxy => h.1 x y (h'.1 x y hxy), fun x y hxy => h.2 x y (h'.2 x y hxy)⟩

/-! ### Sequences and closures -/

/-- The reflexive transitive closure through finite sequences `x 0, …, x n`. -/
theorem reflTransGen_iff_seq {x y : X} : ReflTransGen R x y ↔
    ∃ (n : ℕ) (s : ℕ → X), s 0 = x ∧ s n = y ∧ ∀ i, i < n → R (s i) (s (i + 1)) := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, fun _ => x, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | @tail b c _ hbc ih =>
      obtain ⟨n, s, h0, hn, hs⟩ := ih
      refine ⟨n + 1, fun i => if i ≤ n then s i else c, by simp [h0], by simp, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
      · have h1 : i + 1 ≤ n := hlt
        simpa [hlt.le, h1] using hs i hlt
      · simpa [hn] using hbc
  · rintro ⟨n, s, rfl, rfl, hs⟩
    induction n with
    | zero => exact ReflTransGen.refl
    | succ n ih =>
      exact (ih fun i hi => hs i (hi.trans n.lt_succ_self)).tail (hs n n.lt_succ_self)

/-- The transitive closure through finite sequences with at least two members, pp. 5-6. -/
theorem claim_1_3_transGen_iff_seq {x y : X} : TransGen R x y ↔
    ∃ (n : ℕ) (s : ℕ → X), 1 ≤ n ∧ s 0 = x ∧ s n = y ∧ ∀ i, i < n → R (s i) (s (i + 1)) := by
  rw [TransGen.head'_iff]
  constructor
  · rintro ⟨b, hxb, hby⟩
    obtain ⟨n, s, h0, hn, hs⟩ := reflTransGen_iff_seq.1 hby
    refine ⟨n + 1, fun i => if i = 0 then x else s (i - 1), by lia, by simp, by simp [hn], ?_⟩
    rintro (_ | i) hi
    · simpa [h0] using hxb
    · simpa using hs i (by lia)
  · rintro ⟨n, s, hn, rfl, rfl, hs⟩
    refine ⟨s 1, hs 0 (by lia), reflTransGen_iff_seq.2 ⟨n - 1, fun i => s (i + 1), rfl, ?_, ?_⟩⟩
    · simp only
      congr 1
      lia
    · exact fun i hi => hs (i + 1) (by lia)

/-- The transitive closure is the smallest transitive relation containing `R`: the intersection of
all of them, p. 6. -/
theorem claim_1_3_transGen_eq_inter {x y : X} : TransGen R x y ↔
    ∀ Q : X → X → Prop, TransitiveRel Q → (∀ a b, R a b → Q a b) → Q x y := by
  constructor
  · intro h Q hQ hRQ
    induction h with
    | single h => exact hRQ _ _ h
    | tail _ h ih => exact hQ _ _ _ ih (hRQ _ _ h)
  · exact fun h => h _ (fun _ _ _ => TransGen.trans) (fun _ _ => TransGen.single)

theorem claim_1_3_transGen_transitive (R : X → X → Prop) : TransitiveRel (TransGen R) :=
  fun _ _ _ => TransGen.trans

/-- If sequences with a single member were allowed in the definition on p. 5, every `x` would be
related to itself, and the closure would not be the smallest transitive relation containing `R`. -/
theorem claim_1_3_transClosure_printed_false :
    ∃ (R : Bool → Bool → Prop) (x : Bool),
      (∃ (n : ℕ) (s : ℕ → Bool), s 0 = x ∧ s n = x ∧ ∀ i, i < n → R (s i) (s (i + 1))) ∧
      ¬ ∀ Q : Bool → Bool → Prop, TransitiveRel Q → (∀ a b, R a b → Q a b) → Q x x :=
  ⟨fun _ _ => False, true, ⟨0, fun _ => true, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩,
    fun h => h (fun _ _ => False) (fun _ _ _ h _ => h) fun _ _ h => h⟩

/-! ### Acyclic pairs -/

/-- The definition of acyclicity on p. 5: there is no cycle of any length. -/
theorem claim_1_3_acyclic_iff_no_cycle : AcyclicPair R P ↔ ¬ ∃ L x, IsCycle R P L x := by
  constructor
  · rintro h ⟨L, x, hL, hR, hP⟩
    exact h _ _ (reflTransGen_iff_seq.2 ⟨L - 1, x, rfl, rfl, fun i hi => hR i (by lia)⟩) hP
  · intro h x y hxy hP
    obtain ⟨n, s, rfl, rfl, hs⟩ := reflTransGen_iff_seq.1 hxy
    exact h ⟨n + 1, s, by lia, fun i hi => hs i (by lia), by simpa using hP⟩

/-- An order pair is acyclic iff no `x`, `y` satisfy `x R^T y` and `y P x`, p. 6. -/
theorem claim_1_3_acyclic_iff_transGen (hRP : IsOrderPair R P) :
    AcyclicPair R P ↔ ¬ ∃ x y, TransGen R x y ∧ P y x := by
  constructor
  · rintro h ⟨x, y, hxy, hP⟩
    exact h x y hxy.to_reflTransGen hP
  · intro h x y hxy hP
    rcases reflTransGen_iff_eq_or_transGen.1 hxy with rfl | hT
    · exact h ⟨y, y, TransGen.single (hRP _ _ hP), hP⟩
    · exact h ⟨x, y, hT, hP⟩

/-- `⟨R, P⟩` is acyclic iff `⟨R^T, P⟩` is, p. 6. -/
theorem claim_1_3_acyclic_transGen_iff : AcyclicPair (TransGen R) P ↔ AcyclicPair R P := by
  constructor
  · exact fun h x y hxy => h x y (ReflTransGen.mono (fun _ _ => TransGen.single) _ _ hxy)
  · intro h x y hxy
    refine h x y ?_
    induction hxy with
    | refl => exact ReflTransGen.refl
    | tail _ h ih => exact ih.trans h.to_reflTransGen

/-- A pair with an acyclic extension is acyclic. -/
theorem AcyclicPair.of_extends (h : AcyclicPair R' P') (he : OrderPairExtends R' P' R P) :
    AcyclicPair R P :=
  fun x y hxy hP => h x y (ReflTransGen.mono (fun a b => he.1 a b) _ _ hxy) (he.2 _ _ hP)

/-- A reflexive transitive relation equals its closure. -/
theorem reflTransGen_eq_of_refl_trans (hr : ReflexiveRel R) (ht : TransitiveRel R) {x y : X}
    (h : ReflTransGen R x y) : R x y := by
  induction h with
  | refl => exact hr x
  | tail _ h ih => exact ht _ _ _ ih h

/-- A transitive relation with its strict part is an acyclic pair. -/
theorem TransitiveRel.acyclicPair (h : TransitiveRel R) : AcyclicPair R (StrictPart R) := by
  intro x y hxy hP
  rcases reflTransGen_iff_eq_or_transGen.1 hxy with rfl | hT
  · exact hP.2 hP.1
  · exact hP.2 (claim_1_3_transGen_eq_inter.1 hT R h fun _ _ => id)

/-- A complete relation is transitive, hence a preference relation, iff it forms an acyclic pair
with its strict part, p. 6. -/
theorem claim_1_3_complete_transitive_iff (h : CompleteRel R) :
    TransitiveRel R ↔ AcyclicPair R (StrictPart R) := by
  refine ⟨TransitiveRel.acyclicPair, fun ha x y z hxy hyz => ?_⟩
  by_contra hxz
  exact ha x z ((ReflTransGen.single hxy).tail hyz) (h.strictPart_iff.2 hxz)

/-- The same remark, stated for preference relations. -/
theorem claim_1_3_complete_preference_iff (h : CompleteRel R) :
    IsPreference R ↔ AcyclicPair R (StrictPart R) :=
  ⟨fun hp => (claim_1_3_complete_transitive_iff h).1 hp.trans,
    fun ha => ⟨h, (claim_1_3_complete_transitive_iff h).2 ha⟩⟩

/-- Acyclic pairs are quasi-acyclic. -/
theorem AcyclicPair.quasiAcyclicPair (hRP : IsOrderPair R P) (h : AcyclicPair R P) :
    QuasiAcyclicPair R P := by
  intro x y hxy hyx
  obtain ⟨b, hxb, hby⟩ := TransGen.tail'_iff.1 hxy
  exact h y b (ReflTransGen.head hyx (ReflTransGen.mono (fun a b => hRP a b) _ _ hxb)) hby

/-- Quasi-acyclic pairs are asymmetric. -/
theorem QuasiAcyclicPair.asymmetricPair (h : QuasiAcyclicPair R P) : AsymmetricPair R P :=
  fun x y hxy => h x y (TransGen.single hxy)

/-! ### Observation 1.2 and Lemma 1.3 -/

/-- **Observation 1.2** (Chambers-Echenique, p. 5), first sentence. -/
theorem observation_1_2 (h : AcyclicPair R P) (a : X) : AcyclicPair (AddPair R a a) P := by
  intro x y hxy
  refine h x y ?_
  induction hxy with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih =>
    rcases hbc with hbc | ⟨rfl, rfl⟩
    · exact ih.tail hbc
    · exact ih

/-- **Observation 1.2** (Chambers-Echenique, p. 5), second sentence: an acyclic order pair has an
acyclic order pair extension whose first relation is reflexive. -/
theorem observation_1_2_reflexive (hRP : IsOrderPair R P) (h : AcyclicPair R P) :
    ∃ R' P' : X → X → Prop, IsOrderPair R' P' ∧ OrderPairExtends R' P' R P ∧
      AcyclicPair R' P' ∧ ReflexiveRel R' := by
  refine ⟨ReflTransGen R, P, fun x y hxy => ReflTransGen.single (hRP x y hxy),
    ⟨fun _ _ => ReflTransGen.single, fun _ _ => id⟩, fun x y hxy => h x y ?_,
    fun _ => ReflTransGen.refl⟩
  rwa [reflTransGen_eq_self] at hxy

/-- A chain in `R ∪ {(a, b)}` is a chain in `R` or passes from `a` to `b`. -/
theorem reflTransGen_addPair {a b x y : X} (h : ReflTransGen (AddPair R a b) x y) :
    ReflTransGen R x y ∨ (ReflTransGen R x a ∧ ReflTransGen R b y) := by
  induction h with
  | refl => exact Or.inl ReflTransGen.refl
  | tail _ hbc ih =>
    rcases hbc with hbc | ⟨rfl, rfl⟩
    · exact ih.imp (fun h => h.tail hbc) fun h => ⟨h.1, h.2.tail hbc⟩
    · exact Or.inr ⟨ih.elim id fun h => h.1, ReflTransGen.refl⟩

/-- Adding a strict comparison `(a, b)` keeps an order pair acyclic when no `R`-chain leads from `b`
to `a`. -/
theorem AcyclicPair.addPair (hRP : IsOrderPair R P) (h : AcyclicPair R P) {a b : X}
    (hba : ¬ ReflTransGen R b a) : AcyclicPair (AddPair R a b) (AddPair P a b) := by
  intro x y hxy hyx
  rcases reflTransGen_addPair hxy with hc | ⟨hxa, hby⟩ <;> rcases hyx with hyx | ⟨rfl, rfl⟩
  · exact h x y hc hyx
  · exact hba hc
  · exact hba ((hby.tail (hRP _ _ hyx)).trans hxa)
  · exact hba hxa

/-- **Lemma 1.3**, the extension lemma (Chambers-Echenique, p. 6). One can add `x` above `y`
strictly, or `y` above `x` strictly, or make them indifferent, and stay acyclic. The book asks that
`x` and `y` be distinct and unordered by `R`; the statement holds without either. -/
theorem lemma_1_3 (hRP : IsOrderPair R P) (h : AcyclicPair R P) (x y : X) :
    AcyclicPair (AddPair R x y) (AddPair P x y) ∨
      AcyclicPair (AddPair R y x) (AddPair P y x) ∨
      AcyclicPair (AddPair (AddPair R x y) y x) P := by
  by_cases h1 : ReflTransGen R y x
  · by_cases h2 : ReflTransGen R x y
    · refine Or.inr (Or.inr fun a b hab => h a b ?_)
      induction hab with
      | refl => exact ReflTransGen.refl
      | tail _ hbc ih =>
        rcases hbc with (hbc | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
        · exact ih.tail hbc
        · exact ih.trans h2
        · exact ih.trans h1
    · exact Or.inr (Or.inl (h.addPair hRP h2))
  · exact Or.inl (h.addPair hRP h1)

/-- In an antisymmetric relation that is acyclic with its strict part, distinct elements are not
connected both ways. -/
theorem AcyclicPair.not_both_of_antisymm (hR : AntisymmetricRel R)
    (h : AcyclicPair R (StrictPart R)) {x y : X} (hne : x ≠ y) (hxy : ReflTransGen R x y) :
    ¬ ReflTransGen R y x := by
  intro hyx
  have key : ∀ z, ReflTransGen R x z → z = x ∨
      ∃ a b, ReflTransGen R x a ∧ StrictPart R a b ∧ ReflTransGen R b z := by
    intro z hz
    induction hz with
    | refl => exact Or.inl rfl
    | @tail b c hxb hbc ih =>
      by_cases hbc' : b = c
      · exact hbc' ▸ ih
      · exact Or.inr ⟨b, c, hxb, ⟨hbc, hR b c hbc' hbc⟩, ReflTransGen.refl⟩
  rcases key y hxy with hy | ⟨a, b, hxa, hab, hby⟩
  · exact hne hy.symm
  · exact h b a ((hby.trans hyx).trans hxa) hab

/-- The claim in the proof of Theorem 1.4 (p. 7): for an antisymmetric relation and its strict part,
case (I) or case (II) of Lemma 1.3 holds. -/
theorem claim_1_3_antisymmetric_cases (hR : AntisymmetricRel R)
    (h : AcyclicPair R (StrictPart R)) {x y : X} (hne : x ≠ y) :
    AcyclicPair (AddPair R x y) (AddPair (StrictPart R) x y) ∨
      AcyclicPair (AddPair R y x) (AddPair (StrictPart R) y x) := by
  by_cases h1 : ReflTransGen R x y
  · exact Or.inl (h.addPair (claim_1_3_strictPart_isOrderPair R) (h.not_both_of_antisymm hR hne h1))
  · exact Or.inr (h.addPair (claim_1_3_strictPart_isOrderPair R) h1)

/-! ### Theorems 1.4 and 1.5 -/

/-- **Theorem 1.4** (Szpilrajn; Chambers-Echenique, p. 7), for an arbitrary set: a partial order has
an extension, in the sense of p. 1, that is a linear order. -/
theorem theorem_1_4 (h : IsPartialOrderRel R) :
    ∃ B : X → X → Prop, IsStrictPreference B ∧ IsExtension B R := by
  have hR : IsPartialOrder X R :=
    { refl := h.refl
      trans := h.trans
      antisymm := fun x y hxy hyx => by
        by_contra hne
        exact h.antisymm x y hne hxy hyx }
  obtain ⟨B, hB, hRB⟩ := extend_partialOrder R
  have hanti : AntisymmetricRel B := fun x y hne hxy hyx => hne (hB.antisymm x y hxy hyx)
  exact ⟨B, ⟨fun x y => hB.total x y, fun x y z => hB.trans x y z, hanti⟩,
    isExtension_of_antisymm hanti hRB⟩

/-- **Theorem 1.5** (Chambers-Echenique, p. 7), for an arbitrary set: an order pair `⟨R, P⟩` has an
order pair extension `⟨≽, ≻⟩` with `≽` a preference relation iff it is acyclic. -/
theorem theorem_1_5 (hRP : IsOrderPair R P) :
    (∃ B : X → X → Prop, IsPreference B ∧ OrderPairExtends B (StrictPart B) R P) ↔
      AcyclicPair R P := by
  constructor
  · rintro ⟨B, hB, he⟩
    exact hB.trans.acyclicPair.of_extends he
  · intro h
    let _ : Preorder X :=
      { le := fun x y => ReflTransGen R y x
        le_refl := fun _ => ReflTransGen.refl
        le_trans := fun _ _ _ hxy hyz => hyz.trans hxy }
    let f : X → LinearExtension (Antisymmetrization X (· ≤ ·)) :=
      fun x => toLinearExtension (toAntisymmetrization (· ≤ ·) x)
    have hmono : ∀ x y : X, ReflTransGen R y x → f x ≤ f y := fun x y hxy =>
      toLinearExtension.monotone (toAntisymmetrization_le_toAntisymmetrization_iff.2 hxy)
    have hinj : ∀ x y : X, f x = f y → ReflTransGen R y x := fun x y hxy =>
      toAntisymmetrization_le_toAntisymmetrization_iff.1
        (le_of_eq (show toAntisymmetrization (· ≤ ·) x = toAntisymmetrization (· ≤ ·) y from hxy))
    refine ⟨fun x y => f y ≤ f x, ⟨fun x y => le_total _ _, fun _ _ _ hxy hyz => hyz.trans hxy⟩,
      fun x y hxy => hmono y x (ReflTransGen.single hxy), fun x y hxy => ?_⟩
    refine (strictPart_ge (f x) (f y)).2 (lt_of_le_of_ne ?_ fun he => ?_)
    · exact hmono y x (ReflTransGen.single (hRP x y hxy))
    · exact h y x (hinj x y he.symm) hxy

/-- Without `P ⊆ R` acyclicity is not enough in Theorem 1.5: the order pair assumption is used. -/
theorem theorem_1_5_needs_order_pair :
    ∃ R P : Bool → Bool → Prop, AcyclicPair R P ∧
      ¬ ∃ B : Bool → Bool → Prop, IsPreference B ∧ OrderPairExtends B (StrictPart B) R P := by
  refine ⟨fun _ _ => False, fun x y => x ≠ y, fun x y hxy hP => ?_, ?_⟩
  · rcases ReflTransGen.cases_head hxy with rfl | ⟨_, h, _⟩
    · exact hP rfl
    · exact h
  · rintro ⟨B, -, he⟩
    exact (he.2 true false (by decide)).2 (he.2 false true (by decide)).1

/-- A transitive relation has an extension that is a preference relation. -/
theorem exists_preference_extension (h : TransitiveRel R) :
    ∃ B : X → X → Prop, IsPreference B ∧ IsExtension B R :=
  (theorem_1_5 (claim_1_3_strictPart_isOrderPair R)).2 h.acyclicPair

/-- An acyclic single relation is contained in a strict preference relation. If `x R y` then `x` is
strictly preferred to `y`. -/
theorem exists_strictPreference_of_acyclicRel (h : AcyclicRel R) :
    ∃ B : X → X → Prop, IsStrictPreference B ∧ ∀ x y, R x y → StrictPart B x y := by
  have hne : ∀ x y, R x y → x ≠ y := by
    rintro x _ hxy rfl
    exact h x x ReflTransGen.refl hxy
  have hpo : IsPartialOrderRel (ReflTransGen R) := by
    refine ⟨fun _ => ReflTransGen.refl, fun _ _ _ => ReflTransGen.trans, fun x y hxy' hxy hyx => ?_⟩
    rcases ReflTransGen.cases_tail hyx with rfl | ⟨c, hyc, hcx⟩
    · exact hxy' rfl
    · exact h x c (hxy.trans hyc) hcx
  obtain ⟨B, hB, he⟩ := theorem_1_4 hpo
  exact ⟨B, hB, fun x y hxy =>
    hB.strict_of_ne (hne x y hxy) (he.1 x y (ReflTransGen.single hxy))⟩

/-- **Corollary 1.6** (Chambers-Echenique, p. 8): one preference relation extends every order pair
of a family iff the pair of unions is an acyclic order pair. The index set is arbitrary. -/
theorem corollary_1_6 {Λ : Type*} (R P : Λ → X → X → Prop) (hRP : ∀ l, IsOrderPair (R l) (P l)) :
    (∃ B : X → X → Prop, IsPreference B ∧ ∀ l, OrderPairExtends B (StrictPart B) (R l) (P l)) ↔
      IsOrderPair (fun x y => ∃ l, R l x y) (fun x y => ∃ l, P l x y) ∧
        AcyclicPair (fun x y => ∃ l, R l x y) (fun x y => ∃ l, P l x y) := by
  have hU : IsOrderPair (fun x y => ∃ l, R l x y) (fun x y => ∃ l, P l x y) :=
    fun x y ⟨l, hl⟩ => ⟨l, hRP l x y hl⟩
  rw [and_iff_right hU, ← theorem_1_5 hU]
  constructor
  · rintro ⟨B, hB, he⟩
    exact ⟨B, hB, fun x y ⟨l, hl⟩ => (he l).1 x y hl, fun x y ⟨l, hl⟩ => (he l).2 x y hl⟩
  · rintro ⟨B, hB, he⟩
    exact ⟨B, hB, fun l => ⟨fun x y hl => he.1 x y ⟨l, hl⟩, fun x y hl => he.2 x y ⟨l, hl⟩⟩⟩

/-! ### Quasi-acyclic and asymmetric pairs -/

/-- The definition of quasi-acyclicity on p. 8, with sequences of at least two members. -/
theorem claim_1_3_quasiAcyclic_iff_no_seq : QuasiAcyclicPair R P ↔
    ¬ ∃ (L : ℕ) (x : ℕ → X), 2 ≤ L ∧ (∀ i, i + 1 < L → P (x i) (x (i + 1))) ∧
      R (x (L - 1)) (x 0) := by
  constructor
  · rintro h ⟨L, x, hL, hP, hR⟩
    exact h _ _ (claim_1_3_transGen_iff_seq.2
      ⟨L - 1, x, by lia, rfl, rfl, fun i hi => hP i (by lia)⟩) hR
  · intro h x y hxy hR
    obtain ⟨n, s, hn, rfl, rfl, hs⟩ := claim_1_3_transGen_iff_seq.1 hxy
    exact h ⟨n + 1, s, by lia, fun i hi => hs i (by lia), by simpa using hR⟩

/-- **Lemma 1.7** (Chambers-Echenique, p. 8): an order pair has an order pair extension `⟨≽, ≻⟩`
with `≽` complete and quasitransitive iff it is quasi-acyclic. -/
theorem lemma_1_7 (hRP : IsOrderPair R P) :
    (∃ B : X → X → Prop, CompleteRel B ∧ Quasitransitive B ∧
      OrderPairExtends B (StrictPart B) R P) ↔ QuasiAcyclicPair R P := by
  constructor
  · rintro ⟨B, -, hq, he⟩ x y hxy hyx
    have : StrictPart B x y := claim_1_3_transGen_eq_inter.1 hxy _ hq he.2
    exact this.2 (he.1 y x hyx)
  · intro h
    have hirr : ∀ x y, TransGen P x y → ¬ TransGen P y x := by
      intro x y hxy hyx
      obtain ⟨b, hxb, hbx⟩ := TransGen.tail'_iff.1 (hxy.trans hyx)
      rcases reflTransGen_iff_eq_or_transGen.1 hxb with rfl | hT
      · exact h _ _ (TransGen.single hbx) (hRP _ _ hbx)
      · exact h _ _ hT (hRP _ _ hbx)
    have hstrict : ∀ x y, StrictPart (fun x y => ¬ TransGen P y x) x y ↔ TransGen P x y :=
      fun x y => ⟨fun hs => not_not.1 hs.2, fun hT => ⟨hirr x y hT, not_not.2 hT⟩⟩
    refine ⟨fun x y => ¬ TransGen P y x, fun x y => ?_, fun x y z hxy hyz => ?_,
      fun x y hxy hT => h y x hT hxy, fun x y hxy => (hstrict x y).2 (TransGen.single hxy)⟩
    · by_contra hn
      rw [not_or, not_not, not_not] at hn
      exact hirr y x hn.1 hn.2
    · exact (hstrict x z).2 (((hstrict x y).1 hxy).trans ((hstrict y z).1 hyz))

/-- Read with sequences of a single member, the definition of quasi-acyclicity on p. 8 forbids
`x R x`, and Lemma 1.7 fails: a preference relation is an extension of itself. -/
theorem lemma_1_7_printed_false :
    ∃ R P : Bool → Bool → Prop, IsOrderPair R P ∧
      (∃ B : Bool → Bool → Prop, CompleteRel B ∧ Quasitransitive B ∧
        OrderPairExtends B (StrictPart B) R P) ∧
      ∃ (L : ℕ) (x : ℕ → Bool), 1 ≤ L ∧ (∀ i, i + 1 < L → P (x i) (x (i + 1))) ∧
        R (x (L - 1)) (x 0) := by
  have hp := isPreference_true Bool
  exact ⟨fun _ _ => True, StrictPart fun _ _ => True, claim_1_3_strictPart_isOrderPair _,
    ⟨fun _ _ => True, hp.complete, hp.trans.quasitransitive, fun _ _ => id, fun _ _ => id⟩,
    1, fun _ => true, le_rfl, fun i hi => by lia, trivial⟩

/-- **Lemma 1.8** (Chambers-Echenique, p. 9): an order pair has an order pair extension `⟨≽, ≻⟩`
with `≽` complete iff it is asymmetric. -/
theorem lemma_1_8 (hRP : IsOrderPair R P) :
    (∃ B : X → X → Prop, CompleteRel B ∧ OrderPairExtends B (StrictPart B) R P) ↔
      AsymmetricPair R P := by
  constructor
  · rintro ⟨B, -, he⟩ x y hxy hyx
    exact (he.2 x y hxy).2 (he.1 y x hyx)
  · intro h
    refine ⟨fun x y => ¬ P y x, fun x y => ?_, fun x y hxy hyx => h y x hyx hxy,
      fun x y hxy => ⟨fun hyx => h x y hxy (hRP y x hyx), not_not.2 hxy⟩⟩
    by_contra hn
    rw [not_or, not_not, not_not] at hn
    exact h y x hn.1 (hRP x y hn.2)

/-- An asymmetric order pair has no cycle of length two (nor one), p. 9. -/
theorem claim_1_3_asymmetric_no_short_cycle (hRP : IsOrderPair R P) (h : AsymmetricPair R P)
    {L : ℕ} (hL : L ≤ 2) (x : ℕ → X) : ¬ IsCycle R P L x := by
  rintro ⟨h1, hR, hP⟩
  obtain rfl | rfl : L = 1 ∨ L = 2 := by lia
  · exact h _ _ hP (hRP _ _ hP)
  · exact h _ _ hP (hR 0 (by lia))

/-- An asymmetric order pair may have cycles, p. 9: a cycle of length three. The pair is not even
quasi-acyclic. -/
theorem claim_1_3_asymmetric_with_cycle :
    ∃ R : Fin 3 → Fin 3 → Prop, IsOrderPair R R ∧ AsymmetricPair R R ∧
      ¬ QuasiAcyclicPair R R ∧ ∃ x, IsCycle R R 3 x := by
  refine ⟨fun a b => b = a + 1, fun _ _ => id, by unfold AsymmetricPair; decide, fun h => ?_,
    fun i => Fin.ofNat 3 i, by lia, fun i hi => ?_, by decide⟩
  · exact h 0 2 ((TransGen.single (b := 1) (by decide)).tail (by decide)) (by decide)
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by lia
    · decide
    · decide

/-- A quasi-acyclic order pair that is not acyclic: `a` strictly above `b`, both indifferent to a
third alternative. -/
theorem claim_1_3_quasiAcyclic_not_acyclic :
    ∃ R P : Fin 3 → Fin 3 → Prop, IsOrderPair R P ∧ QuasiAcyclicPair R P ∧ ¬ AcyclicPair R P := by
  have hc : CompleteRel fun a b : Fin 3 => ¬ (b = 0 ∧ a = 1) := by unfold CompleteRel; decide
  have hq : Quasitransitive fun a b : Fin 3 => ¬ (b = 0 ∧ a = 1) := by
    unfold Quasitransitive TransitiveRel StrictPart
    decide
  have hp := claim_1_3_strictPart_isOrderPair fun a b : Fin 3 => ¬ (b = 0 ∧ a = 1)
  refine ⟨_, _, hp, (lemma_1_7 hp).1 ⟨_, hc, hq, fun _ _ => id, fun _ _ => id⟩, fun h => ?_⟩
  exact h 1 0 ((ReflTransGen.single (b := 2) (by decide)).tail (by decide))
    (by unfold StrictPart; decide)

/-- An acyclic order pair that is neither complete nor transitive, and whose second relation is not
the strict part of the first. -/
theorem claim_1_3_acyclic_instance :
    ∃ R P : Fin 3 → Fin 3 → Prop, IsOrderPair R P ∧ AcyclicPair R P ∧ ¬ CompleteRel R ∧
      ¬ TransitiveRel R ∧ ∃ x y, StrictPart R x y ∧ ¬ P x y := by
  refine ⟨fun a b => (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2), fun a b => a = 0 ∧ b = 1,
    fun _ _ => Or.inl, ?_, ?_, ?_, 1, 2, ?_, by decide⟩
  · refine AcyclicPair.of_extends (R' := fun a b : Fin 3 => a ≤ b)
      (P' := StrictPart fun a b : Fin 3 => a ≤ b)
      (TransitiveRel.acyclicPair fun _ _ _ => le_trans) ⟨by decide, ?_⟩
    unfold StrictPart
    decide
  · unfold CompleteRel
    decide
  · unfold TransitiveRel
    decide
  · unfold StrictPart
    decide

end CE.Foundations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Preferences on Euclidean space and utility representation

Chambers and Echenique, *Revealed Preference Theory*, §1.2, pp. 3-5: the properties of preferences
on a set `X ⊆ ℝⁿ` (locally nonsatiated, monotonic, strictly monotonic, continuous, convex, strictly
convex), the matching properties of a representing utility, and Theorem 1.1: a preference relation
has a utility iff there is a countable order-dense set.

Euclidean space is `ι → ℝ` with `ι` finite, `y ≤ x`, `y < x` and `StrongLT y x` are the book's
`x ≥ y`, `x > y` and `x ≫ y`, and a preference on `X` is a relation on the subtype `X`. Distances
are Mathlib's supremum distances; `claim_1_2_locallyNonsatiated_euclidean` shows that the Euclidean
norm of the book gives the same notion of local nonsatiation.

Theorem 1.1 reuses the weighted sums of Kreps, Proposition 1.12, from this repository.
-/

namespace CE.Foundations

variable {X : Type*} {R : X → X → Prop}

/-! ### Utility -/

/-- `u` represents `R`: `x R y` iff `u x ≥ u y`, p. 4. -/
def Represents (u : X → ℝ) (R : X → X → Prop) : Prop := ∀ x y, R x y ↔ u y ≤ u x

/-- The upper contour set of `R` at `x`, p. 4. -/
def UpperContour (R : X → X → Prop) (x : X) : Set X := {z | R z x}

/-- The strict upper contour set of `R` at `x`, p. 4. -/
def StrictUpperContour (R : X → X → Prop) (x : X) : Set X := {z | StrictPart R z x}

/-- The lower contour set of `R` at `x`, p. 4. -/
def LowerContour (R : X → X → Prop) (x : X) : Set X := {z | R x z}

/-- Every function is a utility for the relation that compares its values. -/
theorem represents_self (u : X → ℝ) : Represents u (fun x y => u y ≤ u x) :=
  fun _ _ => Iff.rfl

/-- A relation with a utility is a preference relation. -/
theorem Represents.isPreference {u : X → ℝ} (h : Represents u R) : IsPreference R :=
  ⟨fun x y => (le_total (u y) (u x)).imp (h x y).2 (h y x).2,
    fun x y z hxy hyz => (h x z).2 (((h y z).1 hyz).trans ((h x y).1 hxy))⟩

/-- A utility ranks strictly preferred alternatives strictly higher. -/
theorem Represents.strict_iff {u : X → ℝ} (h : Represents u R) {x y : X} :
    StrictPart R x y ↔ u y < u x := by
  rw [h.isPreference.complete.strictPart_iff, h y x, not_le]

/-- A utility gives indifferent alternatives equal value. -/
theorem Represents.indiff_iff {u : X → ℝ} (h : Represents u R) {x y : X} :
    IndiffPart R x y ↔ u x = u y :=
  ⟨fun hi => le_antisymm ((h y x).1 hi.2) ((h x y).1 hi.1),
    fun he => ⟨(h x y).2 he.ge, (h y x).2 he.le⟩⟩

/-- The converse description: `u` represents a complete `R` iff it is weakly increasing along `R`
and strictly increasing along its strict part. -/
theorem represents_iff_of_complete {u : X → ℝ} (hc : CompleteRel R) :
    Represents u R ↔ (∀ x y, R x y → u y ≤ u x) ∧ ∀ x y, StrictPart R x y → u y < u x := by
  refine ⟨fun h => ⟨fun x y => (h x y).1, fun x y => h.strict_iff.1⟩, fun h x y => ⟨h.1 x y, ?_⟩⟩
  intro hu
  by_contra hn
  exact absurd (h.2 y x (hc.strictPart_iff.2 hn)) (not_lt.2 hu)

/-- `Z` meets every strict comparison: if `x ≻ y` then `x ≽ z ≽ y` for some `z ∈ Z`; the property
in Theorem 1.1, p. 4. -/
def OrderDense (R : X → X → Prop) (Z : Set X) : Prop :=
  ∀ x y, StrictPart R x y → ∃ z ∈ Z, R x z ∧ R z y

/-- **Theorem 1.1** (Chambers-Echenique, p. 4): a preference relation has a utility function iff
there is an at most countable `Z ⊆ X` such that `x ≻ y` implies `x ≽ z ≽ y` for some `z ∈ Z`. The
set `X` is arbitrary. -/
theorem theorem_1_1 (h : IsPreference R) :
    (∃ u : X → ℝ, Represents u R) ↔ ∃ Z : Set X, Z.Countable ∧ OrderDense R Z := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨D, hD, hsep⟩ :=
      Kreps.ChoicePreferenceUtility.countable_separating_of_represents (r := R) (u := u) hu
    refine ⟨D, hD, fun x y hxy => ?_⟩
    obtain ⟨z, hz, hxz, hzy⟩ := hsep x y hxy
    exact ⟨z, hz, hxz, hzy.1⟩
  · rintro ⟨Z, hZ, hd⟩
    have := hZ.to_subtype
    obtain ⟨w, hw, hs⟩ := Kreps.ChoicePreferenceUtility.exists_positive_summable Z
    let up : X → ℝ := Kreps.ChoicePreferenceUtility.WeightedUtility R Z w
    let dn : X → ℝ := Kreps.ChoicePreferenceUtility.WeightedUtility (fun x y => R y x) Z w
    have hup : ∀ x y, R x y → up y ≤ up x := fun x y hxy =>
      Kreps.ChoicePreferenceUtility.weightedUtility_mono hw hs h.trans hxy
    have hdn : ∀ x y, R x y → dn x ≤ dn y := fun x y hxy =>
      Kreps.ChoicePreferenceUtility.weightedUtility_mono (r := fun x y => R y x) hw hs
        (fun a b c hab hbc => h.trans c b a hbc hab) hxy
    refine ⟨fun x => up x - dn x, (represents_iff_of_complete h.complete).2
      ⟨fun x y hxy => sub_le_sub (hup x y hxy) (hdn x y hxy), fun x y hxy => ?_⟩⟩
    obtain ⟨z, hz, hxz, hzy⟩ := hd x y hxy
    by_cases hyz : R y z
    · have hlt : dn x < dn y := by
        refine Summable.tsum_lt_tsum (i := (⟨z, hz⟩ : Z))
          (Kreps.ChoicePreferenceUtility.weightedTerm_le (r := fun x y => R y x) hw
            (fun a b c hab hbc => h.trans c b a hbc hab) hxy.1) ?_ (hs.indicator _)
            (hs.indicator _)
        have hzx : ¬ R z x := fun hzx => hxy.2 (h.trans _ _ _ hyz hzx)
        simpa [Set.indicator, hzx, hzy] using hw ⟨z, hz⟩
      have := hup x y hxy.1
      change up y - dn y < up x - dn x
      linarith
    · have hlt : up y < up x := by
        refine Summable.tsum_lt_tsum (i := (⟨z, hz⟩ : Z))
          (Kreps.ChoicePreferenceUtility.weightedTerm_le hw h.trans hxy.1) ?_ (hs.indicator _)
            (hs.indicator _)
        simpa [Set.indicator, hyz, hxz] using hw ⟨z, hz⟩
      have := hdn x y hxy.1
      change up y - dn y < up x - dn x
      linarith

/-- On an at most countable set every preference relation has a utility. -/
theorem theorem_1_1_countable [Countable X] (h : IsPreference R) :
    ∃ u : X → ℝ, Represents u R :=
  (theorem_1_1 h).2 ⟨Set.univ, Set.to_countable _, fun x _ hxy =>
    ⟨x, Set.mem_univ x, h.refl x, hxy.1⟩⟩

/-- Theorems 1.1 and 1.5 together: on an at most countable set an order pair `⟨R, P⟩` is acyclic iff
some real function increases weakly along `R` and strictly along `P`. -/
theorem acyclicPair_iff_exists_utility [Countable X] {P : X → X → Prop} (hRP : IsOrderPair R P) :
    AcyclicPair R P ↔
      ∃ u : X → ℝ, (∀ x y, R x y → u y ≤ u x) ∧ ∀ x y, P x y → u y < u x := by
  constructor
  · intro h
    obtain ⟨B, hB, he⟩ := (theorem_1_5 hRP).2 h
    obtain ⟨u, hu⟩ := theorem_1_1_countable hB
    exact ⟨u, fun x y hxy => (hu x y).1 (he.1 x y hxy),
      fun x y hxy => hu.strict_iff.1 (he.2 x y hxy)⟩
  · rintro ⟨u, hR, hP⟩
    have hu := represents_self u
    exact (theorem_1_5 hRP).1 ⟨_, hu.isPreference, hR, fun x y hxy => hu.strict_iff.2 (hP x y hxy)⟩

/-! ### Properties of preferences on subsets of Euclidean space -/

/-- `R` is continuous: upper and lower contour sets are closed (relative to `X`), p. 3. -/
def ContinuousPref [TopologicalSpace X] (R : X → X → Prop) : Prop :=
  ∀ x, IsClosed (UpperContour R x) ∧ IsClosed (LowerContour R x)

variable {ι : Type*} {S : Set (ι → ℝ)}

/-- `R` is locally nonsatiated on `S`, p. 3. -/
def LocallyNonsatiated [Fintype ι] (R : S → S → Prop) : Prop :=
  ∀ x : S, ∀ ε > 0, ∃ y : S, dist (x : ι → ℝ) y < ε ∧ StrictPart R y x

/-- `R` is monotonic on `S`: `x ≫ y` implies `x ≻ y`, p. 3. -/
def MonotonicPref (R : S → S → Prop) : Prop :=
  ∀ x y : S, StrongLT (y : ι → ℝ) x → StrictPart R x y

/-- `R` is strictly monotonic on `S`: `x > y` implies `x ≻ y`, p. 3. -/
def StrictlyMonotonicPref (R : S → S → Prop) : Prop :=
  ∀ x y : S, (y : ι → ℝ) < x → StrictPart R x y

/-- `R` is convex on `S`, p. 4. The mixture is quantified as an element of `S`, so that no convexity
of `S` is needed to state the property. -/
def ConvexPref (R : S → S → Prop) : Prop :=
  ∀ x y z w : S, ∀ t : ℝ, 0 < t → t < 1 → R y x → R z x →
    (w : ι → ℝ) = t • (y : ι → ℝ) + (1 - t) • (z : ι → ℝ) → R w x

/-- `R` is strictly convex on `S`, p. 4. -/
def StrictlyConvexPref (R : S → S → Prop) : Prop :=
  ∀ x y z w : S, ∀ t : ℝ, 0 < t → t < 1 → R y x → R z x → y ≠ z →
    (w : ι → ℝ) = t • (y : ι → ℝ) + (1 - t) • (z : ι → ℝ) → StrictPart R w x

/-- Local nonsatiation with the Euclidean norm `√(∑ (xᵢ - yᵢ)²)`, as on p. 3. -/
theorem claim_1_2_locallyNonsatiated_euclidean [Fintype ι] (R : S → S → Prop) :
    LocallyNonsatiated R ↔ ∀ x : S, ∀ ε > 0, ∃ y : S,
      √(∑ i, ((x : ι → ℝ) i - (y : ι → ℝ) i) ^ 2) < ε ∧ StrictPart R y x := by
  constructor
  · intro h x ε hε
    have hc : 0 < √((Fintype.card ι : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    obtain ⟨y, hy, hs⟩ := h x (ε / √((Fintype.card ι : ℝ) + 1)) (div_pos hε hc)
    refine ⟨y, ?_, hs⟩
    set d := dist (x : ι → ℝ) y with hd
    have hsum : ∑ i, ((x : ι → ℝ) i - (y : ι → ℝ) i) ^ 2 ≤ ((Fintype.card ι : ℝ) + 1) * d ^ 2 := by
      calc ∑ i, ((x : ι → ℝ) i - (y : ι → ℝ) i) ^ 2 ≤ ∑ _i : ι, d ^ 2 :=
            Finset.sum_le_sum fun i _ => by
              have h1 := dist_le_pi_dist (x : ι → ℝ) y i
              rw [Real.dist_eq] at h1
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = (Fintype.card ι : ℝ) * d ^ 2 := by simp
        _ ≤ _ := by nlinarith [sq_nonneg d]
    calc √(∑ i, ((x : ι → ℝ) i - (y : ι → ℝ) i) ^ 2)
        ≤ √(((Fintype.card ι : ℝ) + 1) * d ^ 2) := Real.sqrt_le_sqrt hsum
      _ = √((Fintype.card ι : ℝ) + 1) * d := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq dist_nonneg]
      _ < ε := by rwa [lt_div_iff₀' hc] at hy
  · intro h x ε hε
    obtain ⟨y, hy, hs⟩ := h x ε hε
    refine ⟨y, (dist_pi_lt_iff hε).2 fun i => lt_of_le_of_lt ?_ hy, hs⟩
    rw [Real.dist_eq]
    refine Real.abs_le_sqrt ?_
    exact Finset.single_le_sum (f := fun i => ((x : ι → ℝ) i - (y : ι → ℝ) i) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- A preference relation is convex iff all its upper contour sets are convex sets, p. 4. -/
theorem claim_1_2_convex_iff_upperContour (hS : Convex ℝ S) (R : S → S → Prop) :
    ConvexPref R ↔ ∀ x, Convex ℝ (Subtype.val '' UpperContour R x) := by
  constructor
  · rintro h x _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    have hw := hS y.2 z.2 ha hb hab
    rcases ha.eq_or_lt with rfl | ha
    · exact ⟨z, hz, by simp⟩
    rcases hb.eq_or_lt with hb | hb
    · obtain rfl : a = 1 := by linarith
      exact ⟨y, hy, by simp⟩
    exact ⟨⟨_, hw⟩, h x y z ⟨_, hw⟩ a ha (by linarith) hy hz rfl, rfl⟩
  · intro h x y z w t h0 h1 hy hz hw
    obtain ⟨w', hw', he⟩ := h x ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩ h0.le (sub_pos.2 h1).le (by ring)
    obtain rfl : w' = w := Subtype.ext (he.trans hw.symm)
    exact hw'

/-- A strictly convex relation is convex: the case `y = z` of convexity is trivial. -/
theorem StrictlyConvexPref.convexPref {R : S → S → Prop} (h : StrictlyConvexPref R) :
    ConvexPref R := by
  intro x y z w t h0 h1 hy hz hw
  by_cases hyz : y = z
  · subst hyz
    have : w = y := Subtype.ext (hw.trans (by rw [← add_smul]; simp))
    exact this ▸ hy
  · exact (h x y z w t h0 h1 hy hz hyz hw).1

/-- Strictly monotonic preferences are monotonic when there is at least one good. -/
theorem StrictlyMonotonicPref.monotonicPref [Nonempty ι] {R : S → S → Prop}
    (h : StrictlyMonotonicPref R) : MonotonicPref R :=
  fun x y hxy => h x y (lt_of_strongLT hxy)

/-- Monotonic preferences are locally nonsatiated on a set that contains, with each point, all
larger ones: for example on all of `ℝⁿ`, on `ℝⁿ₊` and on `ℝⁿ₊₊`. -/
theorem MonotonicPref.locallyNonsatiated [Fintype ι] {R : S → S → Prop}
    (h : MonotonicPref R) (hS : IsUpperSet S) : LocallyNonsatiated R := by
  intro x ε hε
  have hle : (x : ι → ℝ) ≤ fun i => (x : ι → ℝ) i + ε / 2 := fun i => by
    simp only
    linarith
  refine ⟨⟨_, hS hle x.2⟩, (dist_pi_lt_iff hε).2 fun i => ?_, h _ _ fun i => ?_⟩
  · rw [Real.dist_eq, abs_lt]
    constructor <;> simp only <;> linarith
  · simp only
    linarith

/-! ### Properties of utilities -/

/-- A real function is strictly quasiconcave on a convex set: proper mixtures of distinct points are
better than the worse of the two. -/
def StrictQuasiconcaveOn (S : Set (ι → ℝ)) (u : (ι → ℝ) → ℝ) : Prop :=
  Convex ℝ S ∧ ∀ y ∈ S, ∀ z ∈ S, y ≠ z → ∀ t : ℝ, 0 < t → t < 1 →
    min (u y) (u z) < u (t • y + (1 - t) • z)

/-- A utility is locally nonsatiated, as a property of the preference it represents (p. 4), iff
every neighbourhood of every point has a point of higher utility. -/
theorem claim_1_2_utility_locallyNonsatiated [Fintype ι] {R : S → S → Prop} {u : S → ℝ}
    (hu : Represents u R) : LocallyNonsatiated R ↔
      ∀ x : S, ∀ ε > 0, ∃ y : S, dist (x : ι → ℝ) y < ε ∧ u x < u y := by
  simp only [LocallyNonsatiated, hu.strict_iff]

/-- A utility is monotonic iff `x ≫ y` implies `u x > u y`. -/
theorem claim_1_2_utility_monotonic {R : S → S → Prop} {u : S → ℝ} (hu : Represents u R) :
    MonotonicPref R ↔ ∀ x y : S, StrongLT (y : ι → ℝ) x → u y < u x := by
  simp only [MonotonicPref, hu.strict_iff]

/-- A utility is strictly monotonic iff it is strictly increasing for `>`. -/
theorem claim_1_2_utility_strictlyMonotonic {R : S → S → Prop} {u : S → ℝ}
    (hu : Represents u R) : StrictlyMonotonicPref R ↔ StrictMono u := by
  simp only [StrictlyMonotonicPref, hu.strict_iff]
  exact ⟨fun h x y hxy => h y x hxy, fun h x y hxy => h hxy⟩

/-- The preference represented by `u` is convex iff `u` is quasiconcave in the usual sense, p. 4. -/
theorem claim_1_2_utility_quasiconcave (hS : Convex ℝ S) {R : S → S → Prop} {u : (ι → ℝ) → ℝ}
    (hu : Represents (fun x : S => u x) R) : ConvexPref R ↔ QuasiconcaveOn ℝ S u := by
  rw [quasiconcaveOn_iff_min_le, and_iff_right hS]
  constructor
  · intro h y hy z hz a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    have hw := hS hy hz ha hb hab
    rcases ha.eq_or_lt with rfl | ha
    · simp
    rcases hb.eq_or_lt with hb | hb
    · obtain rfl : a = 1 := by linarith
      simp
    rcases le_total (u y) (u z) with hyz | hzy
    · rw [min_eq_left hyz]
      exact (hu ⟨_, hw⟩ ⟨y, hy⟩).1 (h ⟨y, hy⟩ ⟨y, hy⟩ ⟨z, hz⟩ ⟨_, hw⟩ a ha (by linarith)
        ((hu _ _).2 le_rfl) ((hu _ _).2 hyz) rfl)
    · rw [min_eq_right hzy]
      exact (hu ⟨_, hw⟩ ⟨z, hz⟩).1 (h ⟨z, hz⟩ ⟨y, hy⟩ ⟨z, hz⟩ ⟨_, hw⟩ a ha (by linarith)
        ((hu _ _).2 hzy) ((hu _ _).2 le_rfl) rfl)
  · intro h x y z w t h0 h1 hy hz hw
    refine (hu w x).2 (le_trans (le_min ((hu y x).1 hy) ((hu z x).1 hz)) ?_)
    simp only [hw]
    exact h y.2 z.2 h0.le (sub_pos.2 h1).le (by ring)

/-- The preference represented by `u` is strictly convex iff `u` is strictly quasiconcave, p. 4. -/
theorem claim_1_2_utility_strictQuasiconcave (hS : Convex ℝ S) {R : S → S → Prop}
    {u : (ι → ℝ) → ℝ} (hu : Represents (fun x : S => u x) R) :
    StrictlyConvexPref R ↔ StrictQuasiconcaveOn S u := by
  constructor
  · refine fun h => ⟨hS, fun y hy z hz hyz t h0 h1 => ?_⟩
    have hw := hS hy hz h0.le (sub_pos.2 h1).le (by ring)
    have hne : (⟨y, hy⟩ : S) ≠ ⟨z, hz⟩ := fun he => hyz (congrArg Subtype.val he)
    rcases le_total (u y) (u z) with hle | hle
    · rw [min_eq_left hle]
      exact hu.strict_iff.1 (h ⟨y, hy⟩ ⟨y, hy⟩ ⟨z, hz⟩ ⟨_, hw⟩ t h0 h1
        ((hu _ _).2 le_rfl) ((hu _ _).2 hle) hne rfl)
    · rw [min_eq_right hle]
      exact hu.strict_iff.1 (h ⟨z, hz⟩ ⟨y, hy⟩ ⟨z, hz⟩ ⟨_, hw⟩ t h0 h1
        ((hu _ _).2 hle) ((hu _ _).2 le_rfl) hne rfl)
  · intro h x y z w t h0 h1 hy hz hyz hw
    refine hu.strict_iff.2 (lt_of_le_of_lt (le_min ((hu y x).1 hy) ((hu z x).1 hz)) ?_)
    simp only [hw]
    exact h.2 y y.2 z z.2 (fun he => hyz (Subtype.ext he)) t h0 h1

/-- A concave utility represents a convex preference. -/
theorem convexPref_of_concaveOn {R : S → S → Prop} {u : (ι → ℝ) → ℝ}
    (hu : Represents (fun x : S => u x) R) (hc : ConcaveOn ℝ S u) : ConvexPref R :=
  (claim_1_2_utility_quasiconcave hc.1 hu).2 hc.quasiconcaveOn

/-- A strictly concave utility represents a strictly convex preference. -/
theorem strictlyConvexPref_of_strictConcaveOn {R : S → S → Prop} {u : (ι → ℝ) → ℝ}
    (hu : Represents (fun x : S => u x) R) (hc : StrictConcaveOn ℝ S u) :
    StrictlyConvexPref R := by
  refine (claim_1_2_utility_strictQuasiconcave hc.1 hu).2 ⟨hc.1, fun y hy z hz hyz t h0 h1 => ?_⟩
  refine lt_of_le_of_lt ?_ (hc.2 hy hz hyz h0 (sub_pos.2 h1) (by ring))
  simp only [smul_eq_mul]
  nlinarith [min_le_left (u y) (u z), min_le_right (u y) (u z)]

/-- A continuous utility represents a continuous preference. -/
theorem claim_1_2_utility_continuous [TopologicalSpace X] {u : X → ℝ} (hu : Represents u R)
    (hc : Continuous u) : ContinuousPref R := by
  intro x
  have h1 : UpperContour R x = {z | u x ≤ u z} := Set.ext fun z => hu z x
  have h2 : LowerContour R x = {z | u z ≤ u x} := Set.ext fun z => hu x z
  rw [h1, h2]
  exact ⟨isClosed_le continuous_const hc, isClosed_le hc continuous_const⟩

/-- A preference on `ℝ²₊` with every property of §1.2.1: the one with utility `√x₁ + √x₂`. -/
theorem claim_1_2_properties_instance :
    ∃ R : {x : Fin 2 → ℝ | 0 ≤ x} → {x : Fin 2 → ℝ | 0 ≤ x} → Prop,
      IsPreference R ∧ ContinuousPref R ∧ LocallyNonsatiated R ∧ MonotonicPref R ∧
        StrictlyMonotonicPref R ∧ ConvexPref R ∧ StrictlyConvexPref R := by
  let u : (Fin 2 → ℝ) → ℝ := fun x => √(x 0) + √(x 1)
  let R : {x : Fin 2 → ℝ | 0 ≤ x} → {x : Fin 2 → ℝ | 0 ≤ x} → Prop := fun x y => u y ≤ u x
  have hu : Represents (fun x : {x : Fin 2 → ℝ | 0 ≤ x} => u x) R := fun _ _ => Iff.rfl
  have hS : Convex ℝ {x : Fin 2 → ℝ | 0 ≤ x} := convex_Ici 0
  have hsm : StrictlyMonotonicPref R := by
    refine (claim_1_2_utility_strictlyMonotonic hu).2 fun x y hxy => ?_
    have hle : ∀ i, (x : Fin 2 → ℝ) i ≤ (y : Fin 2 → ℝ) i := hxy.le
    obtain ⟨i, hi⟩ := (Pi.lt_def.1 (show (x : Fin 2 → ℝ) < y from hxy)).2
    have h0 := Real.sqrt_le_sqrt (hle 0)
    have h1 := Real.sqrt_le_sqrt (hle 1)
    have hlt := Real.sqrt_lt_sqrt (x.2 i) hi
    change √((x : Fin 2 → ℝ) 0) + √((x : Fin 2 → ℝ) 1)
      < √((y : Fin 2 → ℝ) 0) + √((y : Fin 2 → ℝ) 1)
    fin_cases i
    · exact add_lt_add_of_lt_of_le hlt h1
    · exact add_lt_add_of_le_of_lt h0 hlt
  have hconc : StrictConcaveOn ℝ {x : Fin 2 → ℝ | 0 ≤ x} u := by
    refine ⟨hS, fun x hx y hy hxy a b ha hb hab => ?_⟩
    have hw : ∀ i, a * √(x i) + b * √(y i) ≤ √(a * x i + b * y i) := fun i =>
      Real.strictConcaveOn_sqrt.concaveOn.2 (hx i) (hy i) ha.le hb.le hab
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
    have hs : a * √(x i) + b * √(y i) < √(a * x i + b * y i) :=
      Real.strictConcaveOn_sqrt.2 (hx i) (hy i) hi ha hb hab
    have h0 := hw 0
    have h1 := hw 1
    change a * (√(x 0) + √(x 1)) + b * (√(y 0) + √(y 1))
      < √(a * x 0 + b * y 0) + √(a * x 1 + b * y 1)
    fin_cases i
    · simp only [Fin.zero_eta] at hs
      linarith
    · simp only [Fin.mk_one] at hs
      linarith
  have hsc := strictlyConvexPref_of_strictConcaveOn hu hconc
  refine ⟨R, hu.isPreference, claim_1_2_utility_continuous hu ?_, ?_, hsm.monotonicPref, hsm,
    hsc.convexPref, hsc⟩
  · fun_prop
  · exact hsm.monotonicPref.locallyNonsatiated fun x y hxy hx => le_trans hx hxy

end CE.Foundations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Theorems of the alternative over ordered fields

Chambers and Echenique, *Revealed Preference Theory*, §1.5, pp. 12-13: Lemma 1.12 and Lemma 1.14.

Everything is proved for an arbitrary linearly ordered field `K`, so for the real and for the
rational numbers at once, and by algebra alone. The core is Farkas' lemma for finitely many linear
functionals on a vector space of any dimension, by induction on the number of functionals. It gives
the alternative for finite systems with strict, weak and equality constraints, homogeneous
(`motzkin_functional`, `motzkin_alternative`) and with constants on the right-hand side
(`motzkin_functional_affine`, `motzkin_affine`). The printed lemmas and the classical forms of
Farkas, Gordan and Stiemke follow.
-/

namespace CE.Foundations

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-! ### Linear functionals -/

/-- Farkas' lemma for functionals indexed by `Fin n`. -/
theorem farkas_functional_fin (n : ℕ) : ∀ (a : Fin n → V →ₗ[K] K) (b : V →ₗ[K] K),
    (∀ x, (∀ i, 0 ≤ a i x) → 0 ≤ b x) →
      ∃ η : Fin n → K, (∀ i, 0 ≤ η i) ∧ ∀ x, b x = ∑ i, η i * a i x := by
  induction n with
  | zero =>
    intro a b h
    refine ⟨fun _ => 0, fun _ => le_rfl, fun x => ?_⟩
    have h1 := h x fun i => i.elim0
    have h2 := h (-x) fun i => i.elim0
    rw [map_neg] at h2
    simpa using le_antisymm (by linarith) h1
  | succ n ih =>
    intro a b h
    by_cases hc : ∀ x, (∀ i : Fin n, 0 ≤ a i.succ x) → 0 ≤ b x
    · obtain ⟨η, hη, hb⟩ := ih (fun i => a i.succ) b hc
      refine ⟨Fin.cons 0 η, fun i => ?_, fun x => ?_⟩
      · refine Fin.cases ?_ (fun i => ?_) i
        · simp
        · simpa using hη i
      · simp [Fin.sum_univ_succ, hb x]
    · push Not at hc
      obtain ⟨x₀, hx₀, hbx₀⟩ := hc
      have ha₀ : a 0 x₀ < 0 := by
        by_contra hn
        refine absurd (h x₀ fun i => ?_) (not_le.2 hbx₀)
        exact Fin.cases (not_lt.1 hn) hx₀ i
      obtain ⟨e, he0, hes, heb⟩ : ∃ e, a 0 e = 1 ∧ (∀ i : Fin n, a i.succ e ≤ 0) ∧ 0 < b e := by
        refine ⟨(a 0 x₀)⁻¹ • x₀, ?_, fun i => ?_, ?_⟩
        · simp [ha₀.ne]
        · rw [map_smul, smul_eq_mul]
          exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 ha₀.le) (hx₀ i)
        · rw [map_smul, smul_eq_mul]
          exact mul_pos_of_neg_of_neg (inv_lt_zero.2 ha₀) hbx₀
      obtain ⟨η, hη, hb⟩ := ih (fun i => a i.succ - (a i.succ e) • a 0) (b - (b e) • a 0) (by
        intro x hx
        have := h (x - (a 0 x) • e) fun i => by
          refine Fin.cases ?_ (fun i => ?_) i
          · simp [he0]
          · have := hx i
            simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at this
            simp only [map_sub, map_smul, smul_eq_mul]
            linarith [mul_comm (a i.succ e) (a 0 x)]
        simp only [map_sub, map_smul, smul_eq_mul] at this
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        linarith [mul_comm (b e) (a 0 x)])
      refine ⟨Fin.cons (b e - ∑ i, η i * a i.succ e) η, fun i => ?_, fun x => ?_⟩
      · refine Fin.cases ?_ (fun i => ?_) i
        · have : ∑ i, η i * a i.succ e ≤ 0 :=
            Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hη i) (hes i)
          simp only [Fin.cons_zero]
          linarith
        · simpa using hη i
      · have hx := hb x
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, mul_sub,
          Finset.sum_sub_distrib] at hx
        have hs : ∑ i, η i * (a i.succ e * a 0 x) = (∑ i, η i * a i.succ e) * a 0 x := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        rw [hs] at hx
        linear_combination hx

/-- **Farkas' lemma** for finitely many linear functionals on a vector space of any dimension over
an ordered field: `b` is nonnegative wherever all `a i` are iff it is a nonnegative combination of
them. -/
theorem farkas_functional {ι : Type*} [Fintype ι] (a : ι → V →ₗ[K] K) (b : V →ₗ[K] K) :
    (∀ x, (∀ i, 0 ≤ a i x) → 0 ≤ b x) ↔
      ∃ η : ι → K, (∀ i, 0 ≤ η i) ∧ ∀ x, b x = ∑ i, η i * a i x := by
  constructor
  · intro h
    let e := Fintype.equivFin ι
    obtain ⟨η, hη, hb⟩ := farkas_functional_fin _ (fun i => a (e.symm i)) b fun x hx =>
      h x fun i => by simpa using hx (e i)
    refine ⟨fun i => η (e i), fun i => hη _, fun x => ?_⟩
    rw [hb x, ← e.sum_comp]
    simp
  · rintro ⟨η, hη, hb⟩ x hx
    rw [hb x]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hη i) (hx i)

variable {ι ι' ι'' : Type*} [Fintype ι] [Fintype ι'] [Fintype ι'']

/-- Alternative for strict and weak homogeneous constraints on linear functionals. The certificate
is normalised: the multipliers of the strict constraints add up to one. -/
theorem motzkin_functional_strict_weak (a : ι → V →ₗ[K] K) (b : ι' → V →ₗ[K] K)
    (h : ¬ ∃ x, (∀ i, 0 < a i x) ∧ ∀ j, 0 ≤ b j x) :
    ∃ (η : ι → K) (μ : ι' → K), (∀ i, 0 ≤ η i) ∧ (∀ j, 0 ≤ μ j) ∧ ∑ i, η i = 1 ∧
      ∀ x, ∑ i, η i * a i x + ∑ j, μ j * b j x = 0 := by
  obtain ⟨η, hη, hb⟩ := (farkas_functional (K := K) (V := V × K)
    (Sum.elim (fun i => a i ∘ₗ LinearMap.fst K V K - LinearMap.snd K V K)
      fun j => b j ∘ₗ LinearMap.fst K V K) (-LinearMap.snd K V K)).1 (by
    rintro ⟨x, t⟩ hx
    simp only [LinearMap.neg_apply, LinearMap.snd_apply, Left.nonneg_neg_iff]
    by_contra ht
    refine h ⟨x, fun i => ?_, fun j => by simpa using hx (Sum.inr j)⟩
    have := hx (Sum.inl i)
    simp only [Sum.elim_inl, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply] at this
    linarith [not_le.1 ht])
  refine ⟨fun i => η (Sum.inl i), fun j => η (Sum.inr j), fun i => hη _, fun j => hη _, ?_,
    fun x => ?_⟩
  · have := hb (0, 1)
    simp only [LinearMap.neg_apply, LinearMap.snd_apply, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply, map_zero,
      mul_zero, Finset.sum_const_zero, add_zero, zero_sub, mul_neg, mul_one,
      Finset.sum_neg_distrib, neg_inj] at this
    exact this.symm
  · have := hb (x, 0)
    simpa [Fintype.sum_sum_type] using this.symm

/-- The two alternatives exclude each other. -/
theorem motzkin_functional_exclusive {a : ι → V →ₗ[K] K} {b : ι' → V →ₗ[K] K}
    {c : ι'' → V →ₗ[K] K} {x : V} (ha : ∀ i, 0 < a i x) (hb : ∀ j, 0 ≤ b j x)
    (hc : ∀ l, c l x = 0) {η : ι → K} {μ : ι' → K} {ν : ι'' → K} (hη : ∀ i, 0 ≤ η i)
    (hμ : ∀ j, 0 ≤ μ j) (hne : ∃ i, 0 < η i) :
    ∑ i, η i * a i x + ∑ j, μ j * b j x + ∑ l, ν l * c l x ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ := hne
  have h1 : 0 < ∑ i, η i * a i x := Finset.sum_pos' (fun i _ => mul_nonneg (hη i) (ha i).le)
    ⟨i₀, Finset.mem_univ _, mul_pos hi₀ (ha i₀)⟩
  have h2 : 0 ≤ ∑ j, μ j * b j x := Finset.sum_nonneg fun j _ => mul_nonneg (hμ j) (hb j)
  have h3 : ∑ l, ν l * c l x = 0 := Finset.sum_eq_zero fun l _ => by rw [hc l, mul_zero]
  rw [h3, add_zero]
  exact (add_pos_of_pos_of_nonneg h1 h2).ne'

/-- **Motzkin's alternative** for finitely many linear functionals on a vector space of any
dimension over an ordered field, with strict, weak and equality constraints. -/
theorem motzkin_functional (a : ι → V →ₗ[K] K) (b : ι' → V →ₗ[K] K) (c : ι'' → V →ₗ[K] K) :
    (∃ x, (∀ i, 0 < a i x) ∧ (∀ j, 0 ≤ b j x) ∧ ∀ l, c l x = 0) ↔
      ¬ ∃ (η : ι → K) (μ : ι' → K) (ν : ι'' → K), (∀ i, 0 ≤ η i) ∧ (∀ j, 0 ≤ μ j) ∧
        (∃ i, 0 < η i) ∧
        ∀ x, ∑ i, η i * a i x + ∑ j, μ j * b j x + ∑ l, ν l * c l x = 0 := by
  constructor
  · rintro ⟨x, ha, hb, hc⟩ ⟨η, μ, ν, hη, hμ, hne, h0⟩
    exact motzkin_functional_exclusive ha hb hc hη hμ hne (h0 x)
  · intro h
    by_contra hn
    obtain ⟨η, μ, hη, hμ, h1, h0⟩ := motzkin_functional_strict_weak a
      (Sum.elim b (Sum.elim c fun l => -c l)) (by
        rintro ⟨x, ha, hb⟩
        refine hn ⟨x, ha, fun j => by simpa using hb (Sum.inl j), fun l => le_antisymm ?_ ?_⟩
        · simpa using hb (Sum.inr (Sum.inr l))
        · simpa using hb (Sum.inr (Sum.inl l)))
    refine h ⟨η, fun j => μ (Sum.inl j), fun l => μ (Sum.inr (Sum.inl l)) - μ (Sum.inr (Sum.inr l)),
      hη, fun j => hμ _, ?_, fun x => ?_⟩
    · by_contra hz
      push Not at hz
      have : ∑ i, η i ≤ 0 := Finset.sum_nonpos fun i _ => hz i
      rw [h1] at this
      exact absurd this (not_le.2 one_pos)
    · have := h0 x
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, LinearMap.neg_apply, mul_neg,
        Finset.sum_neg_distrib] at this
      simp only [sub_mul, Finset.sum_sub_distrib]
      linear_combination this

/-- The alternative for finitely many linear functionals with constants on the right-hand side. The
certificate combines the left-hand sides to zero and the right-hand sides to something positive, or
to something nonnegative while using a strict constraint. -/
theorem motzkin_functional_affine (a : ι → V →ₗ[K] K) (b : ι' → V →ₗ[K] K)
    (c : ι'' → V →ₗ[K] K) (a₀ : ι → K) (b₀ : ι' → K) (c₀ : ι'' → K) :
    (∃ x, (∀ i, a₀ i < a i x) ∧ (∀ j, b₀ j ≤ b j x) ∧ ∀ l, c l x = c₀ l) ↔
      ¬ ∃ (η : ι → K) (μ : ι' → K) (ν : ι'' → K), (∀ i, 0 ≤ η i) ∧ (∀ j, 0 ≤ μ j) ∧
        (∀ x, ∑ i, η i * a i x + ∑ j, μ j * b j x + ∑ l, ν l * c l x = 0) ∧
        (0 < ∑ i, η i * a₀ i + ∑ j, μ j * b₀ j + ∑ l, ν l * c₀ l ∨
          (∃ i, 0 < η i) ∧ 0 ≤ ∑ i, η i * a₀ i + ∑ j, μ j * b₀ j + ∑ l, ν l * c₀ l) := by
  constructor
  · rintro ⟨x, ha, hb, hc⟩ ⟨η, μ, ν, hη, hμ, h0, hs⟩
    have h1 : ∑ i, η i * a₀ i ≤ ∑ i, η i * a i x :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i).le (hη i)
    have h2 : ∑ j, μ j * b₀ j ≤ ∑ j, μ j * b j x :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hb j) (hμ j)
    have h3 : ∑ l, ν l * c l x = ∑ l, ν l * c₀ l :=
      Finset.sum_congr rfl fun l _ => by rw [hc l]
    have h0x := h0 x
    rcases hs with hs | ⟨⟨i₀, hi₀⟩, hs⟩
    · linarith
    · have : ∑ i, η i * a₀ i < ∑ i, η i * a i x :=
        Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (ha i).le (hη i))
          ⟨i₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (ha i₀) hi₀⟩
      linarith
  · intro h
    by_contra hn
    have key := (motzkin_functional (K := K) (V := V × K)
      (fun o : Option ι => o.elim (LinearMap.snd K V K)
        fun i => a i ∘ₗ LinearMap.fst K V K - a₀ i • LinearMap.snd K V K)
      (fun j => b j ∘ₗ LinearMap.fst K V K - b₀ j • LinearMap.snd K V K)
      (fun l => c l ∘ₗ LinearMap.fst K V K - c₀ l • LinearMap.snd K V K)).not.1 (by
        rintro ⟨⟨x, t⟩, ha, hb, hc⟩
        have ht : 0 < t := by simpa using ha none
        refine hn ⟨t⁻¹ • x, fun i => ?_, fun j => ?_, fun l => ?_⟩
        · have := ha (some i)
          simp only [Option.elim_some, LinearMap.sub_apply, LinearMap.comp_apply,
            LinearMap.fst_apply, LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul,
            sub_pos] at this
          rw [map_smul, smul_eq_mul, inv_mul_eq_div, lt_div_iff₀ ht]
          exact this
        · have := hb j
          simp only [LinearMap.sub_apply, LinearMap.comp_apply,
            LinearMap.fst_apply, LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul,
            sub_nonneg] at this
          rw [map_smul, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ ht]
          exact this
        · have := hc l
          simp only [LinearMap.sub_apply, LinearMap.comp_apply,
            LinearMap.fst_apply, LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul,
            sub_eq_zero] at this
          rw [map_smul, smul_eq_mul, inv_mul_eq_div, div_eq_iff ht.ne']
          exact this)
    rw [not_not] at key
    obtain ⟨η, μ, ν, hη, hμ, ⟨o, ho⟩, h0⟩ := key
    have hval : η none = ∑ i, η (some i) * a₀ i + ∑ j, μ j * b₀ j + ∑ l, ν l * c₀ l := by
      have := h0 (0, 1)
      simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, LinearMap.sub_apply,
        LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.smul_apply, LinearMap.snd_apply,
        smul_eq_mul, map_zero, zero_sub, mul_one, mul_neg, Finset.sum_neg_distrib] at this
      linear_combination this
    refine h ⟨fun i => η (some i), μ, ν, fun i => hη _, hμ, fun x => ?_, ?_⟩
    · have := h0 (x, 0)
      simpa [Fintype.sum_option] using this
    · rw [← hval]
      rcases o with _ | i
      · exact Or.inl ho
      · exact Or.inr ⟨⟨i, ho⟩, hη none⟩

/-! ### Systems of linear inequalities in coordinates -/

variable {κ : Type*} [Fintype κ]

/-- The linear functional `θ ↦ v · θ`. -/
def rowFunctional (v : κ → K) : (κ → K) →ₗ[K] K where
  toFun θ := v ⬝ᵥ θ
  map_add' := dotProduct_add v
  map_smul' r θ := by simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem rowFunctional_apply (v θ : κ → K) : rowFunctional v θ = v ⬝ᵥ θ := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A weighted sum of values `B i · θ` is the value of the weighted sum of the rows. -/
theorem sum_mul_dotProduct (η : ι → K) (B : ι → κ → K) (θ : κ → K) :
    ∑ i, η i * (B i ⬝ᵥ θ) = ∑ k, (∑ i, η i * B i k) * θ k := by
  simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A combination of rows vanishes as a functional iff it vanishes in each coordinate. -/
theorem combination_eq_zero_iff (A : ι → κ → K) (B : ι' → κ → K) (C : ι'' → κ → K)
    (η : ι → K) (μ : ι' → K) (ν : ι'' → K) :
    (∀ θ : κ → K, ∑ i, η i * (A i ⬝ᵥ θ) + ∑ j, μ j * (B j ⬝ᵥ θ) + ∑ l, ν l * (C l ⬝ᵥ θ) = 0) ↔
      ∀ k, ∑ i, η i * A i k + ∑ j, μ j * B j k + ∑ l, ν l * C l k = 0 := by
  classical
  constructor
  · intro h k
    simpa using h (Pi.single k 1)
  · intro h θ
    rw [sum_mul_dotProduct, sum_mul_dotProduct, sum_mul_dotProduct, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← add_mul, ← add_mul, h k, zero_mul]

/-- **Motzkin's alternative**, homogeneous form, over any ordered field: `A θ ≫ 0`, `B θ ≥ 0`,
`C θ = 0` has a solution iff no `η ≥ 0`, `μ ≥ 0`, `ν` with `η ≠ 0` satisfy `η A + μ B + ν C = 0`. -/
theorem motzkin_alternative (A : ι → κ → K) (B : ι' → κ → K) (C : ι'' → κ → K) :
    (∃ θ : κ → K, (∀ i, 0 < A i ⬝ᵥ θ) ∧ (∀ j, 0 ≤ B j ⬝ᵥ θ) ∧ ∀ l, C l ⬝ᵥ θ = 0) ↔
      ¬ ∃ (η : ι → K) (μ : ι' → K) (ν : ι'' → K), (∀ i, 0 ≤ η i) ∧ (∀ j, 0 ≤ μ j) ∧
        (∃ i, 0 < η i) ∧
        ∀ k, ∑ i, η i * A i k + ∑ j, μ j * B j k + ∑ l, ν l * C l k = 0 := by
  have h := motzkin_functional (fun i => rowFunctional (A i)) (fun j => rowFunctional (B j))
    fun l => rowFunctional (C l)
  simp only [rowFunctional_apply, combination_eq_zero_iff] at h
  exact h

/-- The alternative with constants on the right-hand side, over any ordered field: `A θ ≫ a`,
`B θ ≥ b`, `C θ = c`. -/
theorem motzkin_affine (A : ι → κ → K) (B : ι' → κ → K) (C : ι'' → κ → K) (a : ι → K)
    (b : ι' → K) (c : ι'' → K) :
    (∃ θ : κ → K, (∀ i, a i < A i ⬝ᵥ θ) ∧ (∀ j, b j ≤ B j ⬝ᵥ θ) ∧ ∀ l, C l ⬝ᵥ θ = c l) ↔
      ¬ ∃ (η : ι → K) (μ : ι' → K) (ν : ι'' → K), (∀ i, 0 ≤ η i) ∧ (∀ j, 0 ≤ μ j) ∧
        (∀ k, ∑ i, η i * A i k + ∑ j, μ j * B j k + ∑ l, ν l * C l k = 0) ∧
        (0 < ∑ i, η i * a i + ∑ j, μ j * b j + ∑ l, ν l * c l ∨
          (∃ i, 0 < η i) ∧ 0 ≤ ∑ i, η i * a i + ∑ j, μ j * b j + ∑ l, ν l * c l) := by
  have h := motzkin_functional_affine (fun i => rowFunctional (A i))
    (fun j => rowFunctional (B j)) (fun l => rowFunctional (C l)) a b c
  simp only [rowFunctional_apply, combination_eq_zero_iff] at h
  exact h

/-- The alternative without equality constraints: `A θ ≫ 0`, `B θ ≥ 0`. -/
theorem motzkin_strict_weak (A : ι → κ → K) (B : ι' → κ → K) :
    (∃ θ : κ → K, (∀ i, 0 < A i ⬝ᵥ θ) ∧ ∀ j, 0 ≤ B j ⬝ᵥ θ) ↔
      ¬ ∃ (η : ι → K) (μ : ι' → K), (∀ i, 0 ≤ η i) ∧ (∀ j, 0 ≤ μ j) ∧ (∃ i, 0 < η i) ∧
        ∀ k, ∑ i, η i * A i k + ∑ j, μ j * B j k = 0 := by
  have h := motzkin_alternative A B fun (l : Empty) => l.elim
  simp only [IsEmpty.forall_iff, and_true, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h
  rw [h]
  exact not_congr ⟨fun ⟨η, μ, _, h⟩ => ⟨η, μ, h⟩, fun ⟨η, μ, h⟩ => ⟨η, μ, fun l => l.elim, h⟩⟩

/-- The same alternative for one family of rows, the strict ones being marked by a predicate. -/
theorem motzkin_marked (B : ι → κ → K) (s : ι → Prop) :
    (∃ θ : κ → K, (∀ i, ¬ s i → 0 ≤ B i ⬝ᵥ θ) ∧ ∀ i, s i → 0 < B i ⬝ᵥ θ) ↔
      ¬ ∃ η : ι → K, (∀ i, 0 ≤ η i) ∧ (∀ k, ∑ i, η i * B i k = 0) ∧ ∃ i, s i ∧ 0 < η i := by
  classical
  constructor
  · rintro ⟨θ, hw, hs⟩ ⟨η, hη, h0, i₀, hsi, hi₀⟩
    have hnn : ∀ i, 0 ≤ B i ⬝ᵥ θ := fun i =>
      if h : s i then (hs i h).le else hw i h
    have hpos : 0 < ∑ i, η i * (B i ⬝ᵥ θ) :=
      Finset.sum_pos' (fun i _ => mul_nonneg (hη i) (hnn i))
        ⟨i₀, Finset.mem_univ _, mul_pos hi₀ (hs i₀ hsi)⟩
    rw [sum_mul_dotProduct] at hpos
    simp [h0] at hpos
  · intro h
    by_contra hn
    have key := (motzkin_strict_weak (fun i : {i // s i} => B i) B).not.1 (by
      rintro ⟨θ, h1, h2⟩
      exact hn ⟨θ, fun i _ => h2 i, fun i hi => h1 ⟨i, hi⟩⟩)
    rw [not_not] at key
    obtain ⟨η, μ, hη, hμ, ⟨i₀, hi₀⟩, h0⟩ := key
    refine h ⟨fun i => (if hi : s i then η ⟨i, hi⟩ else 0) + μ i, fun i => ?_, fun k => ?_,
      i₀, i₀.2, ?_⟩
    · refine add_nonneg ?_ (hμ i)
      split_ifs with hi
      · exact hη _
      · exact le_rfl
    · refine Eq.trans ?_ (h0 k)
      simp only [add_mul, Finset.sum_add_distrib]
      congr 1
      rw [← Fintype.sum_subtype_add_sum_subtype s, Finset.sum_eq_zero (s := Finset.univ)
        (f := fun i : {i // ¬ s i} => (if hi : s i then η ⟨i, hi⟩ else 0) * B i k)
        fun i _ => by simp [i.2], add_zero]
      exact Finset.sum_congr rfl fun i _ => by simp [i.2]
    · simp only [i₀.2, ↓reduceDIte, Subtype.coe_eta]
      exact add_pos_of_pos_of_nonneg hi₀ (hμ _)

/-- The alternative for nonnegative unknowns: `A θ ≫ 0`, `B θ ≥ 0`, `θ ≥ 0` has a solution iff no
`η ≥ 0`, `μ ≥ 0` with `η ≠ 0` satisfy `η A + μ B ≤ 0`. -/
theorem motzkin_nonneg (A : ι → κ → K) (B : ι' → κ → K) :
    (∃ θ : κ → K, (∀ k, 0 ≤ θ k) ∧ (∀ i, 0 < A i ⬝ᵥ θ) ∧ ∀ j, 0 ≤ B j ⬝ᵥ θ) ↔
      ¬ ∃ (η : ι → K) (μ : ι' → K), (∀ i, 0 ≤ η i) ∧ (∀ j, 0 ≤ μ j) ∧ (∃ i, 0 < η i) ∧
        ∀ k, ∑ i, η i * A i k + ∑ j, μ j * B j k ≤ 0 := by
  classical
  have h := motzkin_strict_weak A (Sum.elim B fun k : κ => Pi.single k (1 : K))
  constructor
  · rintro ⟨θ, h0, hA, hB⟩ ⟨η, μ, hη, hμ, hne, hle⟩
    refine h.1 ⟨θ, hA, fun j => ?_⟩ ⟨η, Sum.elim μ fun k =>
      -(∑ i, η i * A i k + ∑ j, μ j * B j k), hη, fun j => ?_, hne, fun k => ?_⟩
    · rcases j with j | k
      · exact hB j
      · simpa using h0 k
    · rcases j with j | k
      · exact hμ j
      · exact neg_nonneg.2 (hle k)
    · simp [Fintype.sum_sum_type, Pi.single_apply]
  · intro hn
    obtain ⟨θ, hA, hB⟩ := h.2 (by
      rintro ⟨η, μ, hη, hμ, hne, h0⟩
      refine hn ⟨η, fun j => μ (Sum.inl j), hη, fun j => hμ _, hne, fun k => ?_⟩
      have h1 := h0 k
      have h2 := hμ (Sum.inr k)
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h1
      linarith)
    exact ⟨θ, fun k => by simpa using hB (Sum.inr k), hA, fun j => hB (Sum.inl j)⟩

/-! ### The printed lemmas -/

/-- **Lemma 1.12** (Chambers-Echenique, p. 12), over any ordered field `F`, in particular `ℝ` and
`ℚ`. The first `M₁` rows are weak constraints and the last `M₂` strict ones. System S1 has a
solution iff S2 has no solution with `η i > 0` for some strict row `i`. -/
theorem lemma_1_12 {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {M₁ M₂ n : ℕ}
    (B : Fin (M₁ + M₂) → Fin n → F) :
    (∃ θ : Fin n → F, (∀ i, i.val < M₁ → 0 ≤ B i ⬝ᵥ θ) ∧ ∀ i, M₁ ≤ i.val → 0 < B i ⬝ᵥ θ) ↔
      ¬ ∃ η : Fin (M₁ + M₂) → F, (∀ k, ∑ i, η i * B i k = 0) ∧ (∀ i, 0 ≤ η i) ∧
        ∃ i, M₁ ≤ i.val ∧ 0 < η i := by
  have h := motzkin_marked B fun i => M₁ ≤ i.val
  simp only [not_le] at h
  rw [h]
  exact not_congr ⟨fun ⟨η, h1, h2, h3⟩ => ⟨η, h2, h1, h3⟩, fun ⟨η, h1, h2, h3⟩ => ⟨η, h2, h1, h3⟩⟩

/-- **Lemma 1.14** for any ordered field and finite index types: `B θ ≥ γ` has a solution iff no
`η ≥ 0` satisfies `η B = 0` and `η · γ > 0`. -/
theorem lemma_1_14_field (B : ι → κ → K) (γ : ι → K) :
    (∃ θ : κ → K, ∀ i, γ i ≤ B i ⬝ᵥ θ) ↔
      ¬ ∃ η : ι → K, (∀ k, ∑ i, η i * B i k = 0) ∧ (∀ i, 0 ≤ η i) ∧ 0 < ∑ i, η i * γ i := by
  have h := motzkin_affine (fun l : Empty => l.elim) B (fun l : Empty => l.elim)
    (fun l => l.elim) γ (fun l => l.elim)
  simp only [IsEmpty.forall_iff, and_true, true_and, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero, zero_add, IsEmpty.exists_iff, false_and, or_false] at h
  rw [h]
  exact not_congr ⟨fun ⟨_, η, _, h1, h2, h3⟩ => ⟨η, h2, h1, h3⟩,
    fun ⟨η, h1, h2, h3⟩ => ⟨fun l => l.elim, η, fun l => l.elim, h2, h1, h3⟩⟩

/-- **Lemma 1.14** (Chambers-Echenique, p. 13), as printed, for real matrices. -/
theorem lemma_1_14 {M n : ℕ} (B : Fin M → Fin n → ℝ) (γ : Fin M → ℝ) :
    (∃ θ : Fin n → ℝ, ∀ i, γ i ≤ B i ⬝ᵥ θ) ↔
      ¬ ∃ η : Fin M → ℝ, (∀ k, ∑ i, η i * B i k = 0) ∧ (∀ i, 0 ≤ η i) ∧
        0 < ∑ i, η i * γ i := lemma_1_14_field B γ

/-! ### Classical forms -/

/-- **Farkas' lemma** over any ordered field: `B i · θ ≥ 0` for all `i` implies `b · θ ≥ 0` iff `b`
is a nonnegative combination of the rows. -/
theorem farkas_rows (B : ι → κ → K) (b : κ → K) :
    (∀ θ : κ → K, (∀ i, 0 ≤ B i ⬝ᵥ θ) → 0 ≤ b ⬝ᵥ θ) ↔
      ∃ η : ι → K, (∀ i, 0 ≤ η i) ∧ ∀ k, b k = ∑ i, η i * B i k := by
  classical
  have h := farkas_functional (fun i => rowFunctional (B i)) (rowFunctional b)
  simp only [rowFunctional_apply] at h
  rw [h]
  refine exists_congr fun η => and_congr_right fun _ => ⟨fun h k => ?_, fun h θ => ?_⟩
  · simpa using h (Pi.single k 1)
  · rw [sum_mul_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun k _ => by rw [h k]

/-- **Farkas' lemma** for nonnegative solutions of equations: `∑ k, B i k * x k = b i` with `x ≥ 0`
is solvable iff every `y` with `y B ≥ 0` has `y · b ≥ 0`. -/
theorem farkas_equations (B : ι → κ → K) (b : ι → K) :
    (∃ x : κ → K, (∀ k, 0 ≤ x k) ∧ ∀ i, B i ⬝ᵥ x = b i) ↔
      ∀ y : ι → K, (∀ k, 0 ≤ ∑ i, y i * B i k) → 0 ≤ ∑ i, y i * b i := by
  have h := farkas_rows (fun k i => B i k) b
  have e1 : ∀ (y : ι → K) k, (fun i => B i k) ⬝ᵥ y = ∑ i, y i * B i k := fun y k =>
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  have e2 : ∀ y : ι → K, b ⬝ᵥ y = ∑ i, y i * b i := fun y =>
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp only [e1, e2] at h
  rw [h]
  refine exists_congr fun x => and_congr_right fun _ => forall_congr' fun i => ?_
  rw [eq_comm, dotProduct]
  exact Eq.congr_right (Finset.sum_congr rfl fun k _ => mul_comm _ _)

/-- **Gordan's alternative** over any ordered field: `A θ ≫ 0` is solvable iff the zero vector is no
convex combination of the rows. -/
theorem gordan_alternative (A : ι → κ → K) :
    (∃ θ : κ → K, ∀ i, 0 < A i ⬝ᵥ θ) ↔
      ¬ ∃ η : ι → K, (∀ i, 0 ≤ η i) ∧ ∑ i, η i = 1 ∧ ∀ k, ∑ i, η i * A i k = 0 := by
  constructor
  · rintro ⟨θ, hθ⟩ ⟨η, hη, h1, h0⟩
    refine (motzkin_strict_weak A fun l : Empty => l.elim).1 ⟨θ, hθ, fun l => l.elim⟩
      ⟨η, fun l => l.elim, hη, fun l => l.elim, ?_, fun k => by simpa using h0 k⟩
    by_contra hn
    push Not at hn
    have : ∑ i, η i ≤ 0 := Finset.sum_nonpos fun i _ => hn i
    rw [h1] at this
    exact absurd this (not_le.2 one_pos)
  · intro h
    by_contra hn
    classical
    obtain ⟨η, _, hη, _, h1, h0⟩ := motzkin_functional_strict_weak
      (fun i => rowFunctional (A i)) (fun l : Empty => l.elim) (by
        rintro ⟨θ, hθ, -⟩
        exact hn ⟨θ, hθ⟩)
    refine h ⟨η, hη, h1, fun k => ?_⟩
    simpa using h0 (Pi.single k 1)

/-- **Stiemke's alternative** over any ordered field: `B θ > 0` (weakly positive, not zero) is
solvable iff no strictly positive `η` has `η B = 0`. -/
theorem stiemke_alternative (B : ι → κ → K) :
    (∃ θ : κ → K, (∀ i, 0 ≤ B i ⬝ᵥ θ) ∧ ∃ i, 0 < B i ⬝ᵥ θ) ↔
      ¬ ∃ η : ι → K, (∀ i, 0 < η i) ∧ ∀ k, ∑ i, η i * B i k = 0 := by
  constructor
  · rintro ⟨θ, h1, i₀, h2⟩ ⟨η, hη, h0⟩
    have hpos : 0 < ∑ i, η i * (B i ⬝ᵥ θ) :=
      Finset.sum_pos' (fun i _ => mul_nonneg (hη i).le (h1 i))
        ⟨i₀, Finset.mem_univ _, mul_pos (hη i₀) h2⟩
    rw [sum_mul_dotProduct] at hpos
    simp [h0] at hpos
  · intro h
    by_contra hn
    have key : ∀ i₀, ∃ η : ι → K, (∀ i, 0 ≤ η i) ∧ (∀ k, ∑ i, η i * B i k = 0) ∧ 0 < η i₀ := by
      intro i₀
      have := (motzkin_marked B fun i => i = i₀).not.1 (by
        rintro ⟨θ, h1, h2⟩
        refine hn ⟨θ, fun i => ?_, i₀, h2 i₀ rfl⟩
        by_cases hi : i = i₀
        · exact (h2 i hi).le
        · exact h1 i hi)
      rw [not_not] at this
      obtain ⟨η, h1, h2, i, rfl, h3⟩ := this
      exact ⟨η, h1, h2, h3⟩
    choose η h1 h2 h3 using key
    refine h ⟨fun i => ∑ j, η j i, fun i => Finset.sum_pos' (fun j _ => h1 j i)
      ⟨i, Finset.mem_univ _, h3 i⟩, fun k => ?_⟩
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => h2 j k

/-- Both sides of the alternative occur: over any ordered field the system `x > 0, y - x ≥ 0` is
solvable and the system `x > 0, -x ≥ 0` is not. -/
theorem motzkin_instance :
    (∃ θ : Fin 2 → K, (∀ i : Fin 1, 0 < ![![(1 : K), 0]] i ⬝ᵥ θ) ∧
      ∀ j : Fin 1, 0 ≤ ![![(-1 : K), 1]] j ⬝ᵥ θ) ∧
    ¬ ∃ θ : Fin 1 → K, (∀ i : Fin 1, 0 < ![![(1 : K)]] i ⬝ᵥ θ) ∧
      ∀ j : Fin 1, 0 ≤ ![![(-1 : K)]] j ⬝ᵥ θ := by
  constructor
  · exact ⟨![1, 1], by simp [dotProduct], by simp [dotProduct]⟩
  · rw [motzkin_strict_weak, not_not]
    exact ⟨fun _ => 1, fun _ => 1, by simp, by simp, ⟨0, by simp⟩, by simp⟩

end CE.Foundations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Theorems of the alternative with rational data and integer certificates

Chambers and Echenique, *Revealed Preference Theory*, §1.5, pp. 12-13: Lemma 1.13 (Integer-Real
Farkas).

The data are rational and the unknowns lie in an ordered field `K`, for instance `ℝ`. A system is
then solvable in `K` iff no certificate with natural-number multipliers for the inequalities and
integer multipliers for the equations exists. The certificate does not mention `K`, so solvability
over `ℝ` and over `ℚ` are the same thing (`rational_solution_iff`, `rational_solution_affine_iff`).
-/

namespace CE.Foundations

variable {ι ι' ι'' κ τ : Type*} [Fintype ι] [Fintype ι'] [Fintype ι''] [Fintype κ] [Fintype τ]
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [Fintype τ] in
/-- Finitely many rational numbers have a common denominator. -/
theorem exists_int_scaling [Finite τ] (z : τ → ℚ) :
    ∃ (N : ℕ) (m : τ → ℤ), 0 < N ∧ ∀ t, (m t : ℚ) = N * z t := by
  classical
  cases nonempty_fintype τ
  refine ⟨∏ t, (z t).den, fun t => (z t).num * ∏ s ∈ Finset.univ.erase t, ((z s).den : ℤ),
    Finset.prod_pos fun t _ => (z t).den_pos, fun t => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun t => (z t).den) (Finset.mem_univ t)]
  push_cast
  rw [← Rat.mul_den_eq_num (z t)]
  ring

omit [Fintype ι] [Fintype ι'] [Fintype ι''] in
/-- Scaling by a common denominator, for a certificate with two families of nonnegative multipliers
and one of unrestricted ones. -/
theorem exists_int_certificate [Finite ι] [Finite ι'] [Finite ι''] {η : ι → ℚ} {μ : ι' → ℚ}
    (ν : ι'' → ℚ) (hη : ∀ i, 0 ≤ η i) (hμ : ∀ j, 0 ≤ μ j) :
    ∃ (N : ℕ) (η' : ι → ℕ) (μ' : ι' → ℕ) (ν' : ι'' → ℤ), 0 < N ∧ (∀ i, (η' i : ℚ) = N * η i) ∧
      (∀ j, (μ' j : ℚ) = N * μ j) ∧ ∀ l, (ν' l : ℚ) = N * ν l := by
  obtain ⟨N, m, hN, hm⟩ := exists_int_scaling (Sum.elim η (Sum.elim μ ν))
  have key : ∀ (t : ι ⊕ ι' ⊕ ι'') (q : ℚ), 0 ≤ q → (m t : ℚ) = N * q →
      (((m t).toNat : ℕ) : ℚ) = N * q := by
    intro t q hq h
    have h0 : 0 ≤ m t := by
      have : (0 : ℚ) ≤ m t := h ▸ mul_nonneg (Nat.cast_nonneg N) hq
      exact_mod_cast this
    rw [← h]
    exact_mod_cast Int.toNat_of_nonneg h0
  exact ⟨N, fun i => (m (Sum.inl i)).toNat, fun j => (m (Sum.inr (Sum.inl j))).toNat,
    fun l => m (Sum.inr (Sum.inr l)), hN, fun i => key _ _ (hη i) (hm (Sum.inl i)),
    fun j => key _ _ (hμ j) (hm (Sum.inr (Sum.inl j))), fun l => hm (Sum.inr (Sum.inr l))⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Inner products of rational vectors are preserved by the embedding of `ℚ` into `K`. -/
theorem cast_dotProduct [CharZero K] (v θ : κ → ℚ) :
    (fun k => (v k : K)) ⬝ᵥ (fun k => (θ k : K)) = ((v ⬝ᵥ θ : ℚ) : K) := by
  simp [dotProduct]

/-- **Alternative with rational data and integer certificates**, homogeneous form: `A θ ≫ 0`,
`B θ ≥ 0`, `C θ = 0` with rational rows has a solution in the ordered field `K` iff there are no
natural `η ≠ 0`, `μ` and integers `ν` with `η A + μ B + ν C = 0`. -/
theorem integer_alternative (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : ι → κ → ℚ) (B : ι' → κ → ℚ) (C : ι'' → κ → ℚ) :
    (∃ θ : κ → K, (∀ i, 0 < (fun k => (A i k : K)) ⬝ᵥ θ) ∧
      (∀ j, 0 ≤ (fun k => (B j k : K)) ⬝ᵥ θ) ∧ ∀ l, (fun k => (C l k : K)) ⬝ᵥ θ = 0) ↔
      ¬ ∃ (η : ι → ℕ) (μ : ι' → ℕ) (ν : ι'' → ℤ), (∃ i, 0 < η i) ∧
        ∀ k, ∑ i, (η i : ℚ) * A i k + ∑ j, (μ j : ℚ) * B j k + ∑ l, (ν l : ℚ) * C l k = 0 := by
  constructor
  · rintro h ⟨η, μ, ν, ⟨i, hi⟩, h0⟩
    refine (motzkin_alternative _ _ _).1 h ⟨fun i => (η i : K), fun j => (μ j : K),
      fun l => (ν l : K), fun i => Nat.cast_nonneg _, fun j => Nat.cast_nonneg _,
      ⟨i, Nat.cast_pos.2 hi⟩, fun k => ?_⟩
    have := congrArg (Rat.cast : ℚ → K) (h0 k)
    push_cast at this
    exact this
  · intro h
    by_contra hn
    have key := (motzkin_alternative A B C).not.1 (by
      rintro ⟨θ, hA, hB, hC⟩
      refine hn ⟨fun k => (θ k : K), fun i => ?_, fun j => ?_, fun l => ?_⟩
      · rw [cast_dotProduct]
        exact_mod_cast hA i
      · rw [cast_dotProduct]
        exact_mod_cast hB j
      · rw [cast_dotProduct]
        exact_mod_cast hC l)
    rw [not_not] at key
    obtain ⟨η, μ, ν, hη, hμ, ⟨i, hi⟩, h0⟩ := key
    obtain ⟨N, η', μ', ν', hN, h1, h2, h3⟩ := exists_int_certificate ν hη hμ
    have hN' : (0 : ℚ) < N := Nat.cast_pos.2 hN
    refine h ⟨η', μ', ν', ⟨i, ?_⟩, fun k => ?_⟩
    · have : (0 : ℚ) < η' i := h1 i ▸ mul_pos hN' hi
      exact_mod_cast this
    · simp only [h1, h2, h3, mul_assoc, ← Finset.mul_sum, ← mul_add, h0 k, mul_zero]

/-- **Alternative with rational data and integer certificates**, with constants on the right-hand
side: `A θ ≫ a`, `B θ ≥ b`, `C θ = c`. -/
theorem integer_affine (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : ι → κ → ℚ) (B : ι' → κ → ℚ) (C : ι'' → κ → ℚ) (a : ι → ℚ) (b : ι' → ℚ) (c : ι'' → ℚ) :
    (∃ θ : κ → K, (∀ i, (a i : K) < (fun k => (A i k : K)) ⬝ᵥ θ) ∧
      (∀ j, (b j : K) ≤ (fun k => (B j k : K)) ⬝ᵥ θ) ∧
        ∀ l, (fun k => (C l k : K)) ⬝ᵥ θ = (c l : K)) ↔
      ¬ ∃ (η : ι → ℕ) (μ : ι' → ℕ) (ν : ι'' → ℤ),
        (∀ k, ∑ i, (η i : ℚ) * A i k + ∑ j, (μ j : ℚ) * B j k + ∑ l, (ν l : ℚ) * C l k = 0) ∧
        (0 < ∑ i, (η i : ℚ) * a i + ∑ j, (μ j : ℚ) * b j + ∑ l, (ν l : ℚ) * c l ∨
          (∃ i, 0 < η i) ∧
            0 ≤ ∑ i, (η i : ℚ) * a i + ∑ j, (μ j : ℚ) * b j + ∑ l, (ν l : ℚ) * c l) := by
  constructor
  · rintro h ⟨η, μ, ν, h0, hs⟩
    refine (motzkin_affine _ _ _ _ _ _).1 h ⟨fun i => (η i : K), fun j => (μ j : K),
      fun l => (ν l : K), fun i => Nat.cast_nonneg _, fun j => Nat.cast_nonneg _,
      fun k => ?_, ?_⟩
    · have := congrArg (Rat.cast : ℚ → K) (h0 k)
      push_cast at this
      exact this
    · rcases hs with hs | ⟨⟨i, hi⟩, hs⟩
      · have := (Rat.cast_pos (K := K)).2 hs
        push_cast at this
        exact Or.inl this
      · have := (Rat.cast_nonneg (K := K)).2 hs
        push_cast at this
        exact Or.inr ⟨⟨i, Nat.cast_pos.2 hi⟩, this⟩
  · intro h
    by_contra hn
    have key := (motzkin_affine A B C a b c).not.1 (by
      rintro ⟨θ, hA, hB, hC⟩
      refine hn ⟨fun k => (θ k : K), fun i => ?_, fun j => ?_, fun l => ?_⟩
      · rw [cast_dotProduct]
        exact_mod_cast hA i
      · rw [cast_dotProduct]
        exact_mod_cast hB j
      · rw [cast_dotProduct]
        exact_mod_cast hC l)
    rw [not_not] at key
    obtain ⟨η, μ, ν, hη, hμ, h0, hs⟩ := key
    obtain ⟨N, η', μ', ν', hN, h1, h2, h3⟩ := exists_int_certificate ν hη hμ
    have hN' : (0 : ℚ) < N := Nat.cast_pos.2 hN
    refine h ⟨η', μ', ν', fun k => ?_, ?_⟩
    · simp only [h1, h2, h3, mul_assoc, ← Finset.mul_sum, ← mul_add, h0 k, mul_zero]
    · simp only [h1, h2, h3, mul_assoc, ← Finset.mul_sum, ← mul_add]
      rcases hs with hs | ⟨⟨i, hi⟩, hs⟩
      · exact Or.inl (mul_pos hN' hs)
      · refine Or.inr ⟨⟨i, ?_⟩, mul_nonneg hN'.le hs⟩
        have : (0 : ℚ) < η' i := h1 i ▸ mul_pos hN' hi
        exact_mod_cast this

omit [Fintype ι] [Fintype ι'] [Fintype ι''] in
/-- A homogeneous system with rational coefficients is solvable over `K`, for instance over `ℝ`, iff
it is solvable over `ℚ`. -/
theorem rational_solution_iff [Finite ι] [Finite ι'] [Finite ι'']
    (A : ι → κ → ℚ) (B : ι' → κ → ℚ) (C : ι'' → κ → ℚ) :
    (∃ θ : κ → K, (∀ i, 0 < (fun k => (A i k : K)) ⬝ᵥ θ) ∧
      (∀ j, 0 ≤ (fun k => (B j k : K)) ⬝ᵥ θ) ∧ ∀ l, (fun k => (C l k : K)) ⬝ᵥ θ = 0) ↔
      ∃ θ : κ → ℚ, (∀ i, 0 < A i ⬝ᵥ θ) ∧ (∀ j, 0 ≤ B j ⬝ᵥ θ) ∧ ∀ l, C l ⬝ᵥ θ = 0 := by
  cases nonempty_fintype ι
  cases nonempty_fintype ι'
  cases nonempty_fintype ι''
  rw [integer_alternative K A B C, ← integer_alternative ℚ A B C]
  simp only [Rat.cast_id]

omit [Fintype ι] [Fintype ι'] [Fintype ι''] in
/-- A system with rational coefficients and constants is solvable over `K`, for instance over `ℝ`,
iff it is solvable over `ℚ`. -/
theorem rational_solution_affine_iff [Finite ι] [Finite ι'] [Finite ι'']
    (A : ι → κ → ℚ) (B : ι' → κ → ℚ) (C : ι'' → κ → ℚ)
    (a : ι → ℚ) (b : ι' → ℚ) (c : ι'' → ℚ) :
    (∃ θ : κ → K, (∀ i, (a i : K) < (fun k => (A i k : K)) ⬝ᵥ θ) ∧
      (∀ j, (b j : K) ≤ (fun k => (B j k : K)) ⬝ᵥ θ) ∧
        ∀ l, (fun k => (C l k : K)) ⬝ᵥ θ = (c l : K)) ↔
      ∃ θ : κ → ℚ, (∀ i, a i < A i ⬝ᵥ θ) ∧ (∀ j, b j ≤ B j ⬝ᵥ θ) ∧ ∀ l, C l ⬝ᵥ θ = c l := by
  cases nonempty_fintype ι
  cases nonempty_fintype ι'
  cases nonempty_fintype ι''
  rw [integer_affine K A B C a b c, ← integer_affine ℚ A B C a b c]
  simp only [Rat.cast_id]

omit [Fintype ι] [Fintype ι'] [Fintype ι''] in
/-- A homogeneous system with rational coefficients that is solvable over `K` has a solution in
integers. -/
theorem integer_solution_iff [Finite ι] [Finite ι'] [Finite ι'']
    (A : ι → κ → ℚ) (B : ι' → κ → ℚ) (C : ι'' → κ → ℚ) :
    (∃ θ : κ → K, (∀ i, 0 < (fun k => (A i k : K)) ⬝ᵥ θ) ∧
      (∀ j, 0 ≤ (fun k => (B j k : K)) ⬝ᵥ θ) ∧ ∀ l, (fun k => (C l k : K)) ⬝ᵥ θ = 0) ↔
      ∃ θ : κ → ℤ, (∀ i, 0 < A i ⬝ᵥ fun k => (θ k : ℚ)) ∧ (∀ j, 0 ≤ B j ⬝ᵥ fun k => (θ k : ℚ)) ∧
        ∀ l, C l ⬝ᵥ (fun k => (θ k : ℚ)) = 0 := by
  rw [rational_solution_iff]
  constructor
  · rintro ⟨θ, hA, hB, hC⟩
    obtain ⟨N, m, hN, hm⟩ := exists_int_scaling θ
    have hN' : (0 : ℚ) < N := Nat.cast_pos.2 hN
    have he : (fun k => (m k : ℚ)) = (N : ℚ) • θ := funext fun k => by simp [hm k]
    refine ⟨m, fun i => ?_, fun j => ?_, fun l => ?_⟩
    · rw [he, dotProduct_smul, smul_eq_mul]
      exact mul_pos hN' (hA i)
    · rw [he, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg hN'.le (hB j)
    · rw [he, dotProduct_smul, hC l, smul_zero]
  · rintro ⟨θ, h⟩
    exact ⟨fun k => (θ k : ℚ), h⟩

/-- **Integer-Real Farkas** for one family of rational rows, the strict ones being marked by a
predicate. -/
theorem integer_marked (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (B : ι → κ → ℚ) (s : ι → Prop) :
    (∃ θ : κ → K, (∀ i, ¬ s i → 0 ≤ (fun k => (B i k : K)) ⬝ᵥ θ) ∧
      ∀ i, s i → 0 < (fun k => (B i k : K)) ⬝ᵥ θ) ↔
      ¬ ∃ z : ι → ℕ, (∀ k, ∑ i, (z i : ℚ) * B i k = 0) ∧ ∃ i, s i ∧ 0 < z i := by
  constructor
  · rintro h ⟨z, h0, i, hsi, hi⟩
    refine (motzkin_marked _ s).1 h ⟨fun i => (z i : K), fun i => Nat.cast_nonneg _, fun k => ?_,
      i, hsi, Nat.cast_pos.2 hi⟩
    have := congrArg (Rat.cast : ℚ → K) (h0 k)
    push_cast at this
    exact this
  · intro h
    by_contra hn
    have key := (motzkin_marked B s).not.1 (by
      rintro ⟨θ, h1, h2⟩
      refine hn ⟨fun k => (θ k : K), fun i hi => ?_, fun i hi => ?_⟩
      · rw [cast_dotProduct]
        exact_mod_cast h1 i hi
      · rw [cast_dotProduct]
        exact_mod_cast h2 i hi)
    rw [not_not] at key
    obtain ⟨η, hη, h0, i, hsi, hi⟩ := key
    obtain ⟨N, z, _, _, hN, h1, -, -⟩ := exists_int_certificate (ι' := Empty) (ι'' := Empty)
      (μ := fun l => l.elim) (fun l => l.elim) hη fun l => l.elim
    have hN' : (0 : ℚ) < N := Nat.cast_pos.2 hN
    refine h ⟨z, fun k => ?_, i, hsi, ?_⟩
    · simp only [h1, mul_assoc, ← Finset.mul_sum, h0 k, mul_zero]
    · have : (0 : ℚ) < z i := h1 i ▸ mul_pos hN' hi
      exact_mod_cast this

/-- **Lemma 1.13**, Integer-Real Farkas (Chambers-Echenique, p. 12). For rational vectors
`A 1, …, A M`, exactly one of the following holds: (I) some real `y` has `A i · y ≥ 0` for `i ≤ L`
and `A i · y > 0` for `i > L`; (II) some integer `z ≥ 0` has `∑ z i A i = 0` and
`∑_{i > L} z i > 0`. -/
theorem lemma_1_13 {M n : ℕ} (L : ℕ) (A : Fin M → Fin n → ℚ) :
    Xor (∃ y : Fin n → ℝ, (∀ i, i.val < L → 0 ≤ (fun k => (A i k : ℝ)) ⬝ᵥ y) ∧
        ∀ i, L ≤ i.val → 0 < (fun k => (A i k : ℝ)) ⬝ᵥ y)
      (∃ z : Fin M → ℤ, (∀ i, 0 ≤ z i) ∧ (∀ k, ∑ i, (z i : ℚ) * A i k = 0) ∧
        0 < ∑ i with L ≤ i.val, z i) := by
  have h := integer_marked ℝ A fun i => L ≤ i.val
  simp only [not_le] at h
  rw [xor_iff_iff_not, h]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨z, h0, i, hi, hz⟩
    refine ⟨fun i => (z i : ℤ), fun i => Int.natCast_nonneg _, fun k => by simpa using h0 k, ?_⟩
    exact Finset.sum_pos' (fun i _ => Int.natCast_nonneg _)
      ⟨i, by simpa using hi, by exact_mod_cast hz⟩
  · rintro ⟨z, hz, h0, hs⟩
    obtain ⟨i, hi, hzi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ.filter fun i => L ≤ i.val)
      (f := fun _ : Fin M => (0 : ℤ)) (g := z) (by simpa using hs)
    have hc : ∀ i, (((z i).toNat : ℕ) : ℚ) = z i := fun i => by
      exact_mod_cast Int.toNat_of_nonneg (hz i)
    refine ⟨fun i => (z i).toNat, fun k => ?_, i, by simpa using hi, by simpa using hzi⟩
    simp only [hc]
    exact h0 k

omit [Fintype κ] in
/-- The remark in the proof of Lemma 1.13 (pp. 12-13): condition (II) holds for some nonnegative
rational vector iff it holds for some nonnegative integer vector. -/
theorem claim_1_5_rational_iff_integer [Finite κ] (B : ι → κ → ℚ) (s : ι → Prop) :
    (∃ η : ι → ℚ, (∀ i, 0 ≤ η i) ∧ (∀ k, ∑ i, η i * B i k = 0) ∧ ∃ i, s i ∧ 0 < η i) ↔
      ∃ z : ι → ℕ, (∀ k, ∑ i, (z i : ℚ) * B i k = 0) ∧ ∃ i, s i ∧ 0 < z i := by
  cases nonempty_fintype κ
  have h1 := motzkin_marked B s
  have h2 := integer_marked ℚ B s
  simp only [Rat.cast_id] at h2
  exact not_iff_not.1 (h1.symm.trans h2)

/-- Lemma 1.13 at work: `x / 2 - y / 3 > 0` and `y - 3 x / 2 ≥ 0` have no real solution, and
`3 · (1/2, -1/3) + (-3/2, 1) = 0` is an integer certificate. -/
theorem integer_marked_instance (B : Fin 2 → Fin 2 → ℚ)
    (hB : B = ![![1 / 2, -1 / 3], ![-3 / 2, 1]]) :
    ¬ ∃ θ : Fin 2 → ℝ, (∀ i, i ≠ 0 → 0 ≤ (fun k => (B i k : ℝ)) ⬝ᵥ θ) ∧
      ∀ i, i = 0 → 0 < (fun k => (B i k : ℝ)) ⬝ᵥ θ := by
  subst hB
  rw [integer_marked ℝ, not_not]
  refine ⟨![3, 1], fun k => ?_, 0, rfl, by simp⟩
  fin_cases k <;> norm_num [Fin.sum_univ_two]

end CE.Foundations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Cyclic monotonicity

Chambers and Echenique, *Revealed Preference Theory*, §1.4, pp. 9-11: cyclically monotone
correspondences, Theorem 1.9 and Corollary 1.10 (Rockafellar), and the remarks on monotone
correspondences and on dropping the hypotheses.

A correspondence `ρ : X ⇉ ℝⁿ` on `X ⊆ ℝⁿ` is a function `ρ` into sets together with the set `X`;
only its values on `X` matter. In the same way a function `u : X → ℝ` is a function on the whole
space of which only the values on `X` matter. Infima are stated as greatest lower bounds
(`IsGLB`), so that they are genuine.

In the second hypothesis of Theorem 1.9 the finiteness of `⋃ ρ(x)` alone is enough
(`theorem_1_9_finite_values`).
-/

namespace CE.Foundations

variable {κ : Type*} [Fintype κ]

/-- `ρ` is cyclically monotone on `X`, p. 9. The cycle is `x 0, …, x n` with `x n = x 0`; the book
writes `x 1, …, x L` with `L = n + 1`. -/
def CyclicallyMonotone (X : Set (κ → ℝ)) (ρ : (κ → ℝ) → Set (κ → ℝ)) : Prop :=
  ∀ (n : ℕ) (x z : ℕ → κ → ℝ), (∀ i < n, x i ∈ X) → (∀ i < n, z i ∈ ρ (x i)) → x n = x 0 →
    0 ≤ ∑ i ∈ Finset.range n, z i ⬝ᵥ (x (i + 1) - x i)

/-- `ρ` is monotone on `X`, p. 9. -/
def MonotoneCorrespondence (X : Set (κ → ℝ)) (ρ : (κ → ℝ) → Set (κ → ℝ)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ zx ∈ ρ x, ∀ zy ∈ ρ y, 0 ≤ zx ⬝ᵥ (y - x) + zy ⬝ᵥ (x - y)

/-- The values `u x + z · (y - x)`, for `x ∈ X` and `z ∈ ρ x`, whose infimum is the potential in
Theorem 1.9 (III). -/
def affineValues (X : Set (κ → ℝ)) (ρ : (κ → ℝ) → Set (κ → ℝ)) (u : (κ → ℝ) → ℝ) (y : κ → ℝ) :
    Set ℝ := {r | ∃ x ∈ X, ∃ z ∈ ρ x, r = u x + z ⬝ᵥ (y - x)}

/-- The values of the paths from `x₀` to `y`: the sums in the definition of `u` on p. 10. -/
def pathValues (X : Set (κ → ℝ)) (ρ : (κ → ℝ) → Set (κ → ℝ)) (x₀ y : κ → ℝ) : Set ℝ :=
  {r | ∃ (n : ℕ) (x z : ℕ → κ → ℝ), (∀ i < n, x i ∈ X) ∧ (∀ i < n, z i ∈ ρ (x i)) ∧ x 0 = x₀ ∧
    x n = y ∧ r = ∑ i ∈ Finset.range n, z i ⬝ᵥ (x (i + 1) - x i)}

variable {X : Set (κ → ℝ)} {ρ : (κ → ℝ) → Set (κ → ℝ)}

theorem zero_mem_pathValues (x₀ : κ → ℝ) : (0 : ℝ) ∈ pathValues X ρ x₀ x₀ :=
  ⟨0, fun _ => x₀, fun _ => 0, by simp, by simp, rfl, rfl, by simp⟩

/-- Extending a path by one step. -/
theorem pathValues_snoc {x₀ x y z : κ → ℝ} {r : ℝ} (hr : r ∈ pathValues X ρ x₀ x) (hx : x ∈ X)
    (hz : z ∈ ρ x) : r + z ⬝ᵥ (y - x) ∈ pathValues X ρ x₀ y := by
  obtain ⟨n, p, q, hp, hq, h0, hn, rfl⟩ := hr
  refine ⟨n + 1, fun i => if i ≤ n then p i else y, fun i => if i < n then q i else z,
    fun i hi => ?_, fun i hi => ?_, by simpa using h0, by simp, ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · simpa [h.le] using hp i h
    · simpa [hn] using hx
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · simpa [h.le, h] using hq i h
    · simpa [hn] using hz
  · rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have h := Finset.mem_range.1 hi
      have h' : i + 1 ≤ n := h
      simp [h, h.le, h']
    · simp [hn]

/-- A path is trivial or has a last step. -/
theorem pathValues_cases {x₀ y : κ → ℝ} {r : ℝ} (hr : r ∈ pathValues X ρ x₀ y) :
    (y = x₀ ∧ r = 0) ∨ ∃ x ∈ X, ∃ z ∈ ρ x, ∃ s ∈ pathValues X ρ x₀ x, r = s + z ⬝ᵥ (y - x) := by
  obtain ⟨n, p, q, hp, hq, h0, hn, rfl⟩ := hr
  rcases n with _ | n
  · exact Or.inl ⟨hn.symm.trans h0, by simp⟩
  · refine Or.inr ⟨p n, hp n n.lt_succ_self, q n, hq n n.lt_succ_self, _,
      ⟨n, p, q, fun i hi => hp i (hi.trans n.lt_succ_self),
        fun i hi => hq i (hi.trans n.lt_succ_self), h0, rfl, rfl⟩, ?_⟩
    rw [Finset.sum_range_succ, hn]

/-- Closed paths of a cyclically monotone correspondence have nonnegative value. -/
theorem CyclicallyMonotone.closed_path (h : CyclicallyMonotone X ρ) {x₀ : κ → ℝ} {r : ℝ}
    (hr : r ∈ pathValues X ρ x₀ x₀) : 0 ≤ r := by
  obtain ⟨n, p, q, hp, hq, h0, hn, rfl⟩ := hr
  exact h n p q hp hq (hn.trans h0.symm)

/-- The lower bound of p. 10: a path from `x₀` to `x` costs at least `z · (x - x₀)`, `z ∈ ρ x`. -/
theorem CyclicallyMonotone.path_lower (h : CyclicallyMonotone X ρ) {x₀ x z : κ → ℝ} {r : ℝ}
    (hr : r ∈ pathValues X ρ x₀ x) (hx : x ∈ X) (hz : z ∈ ρ x) : z ⬝ᵥ (x - x₀) ≤ r := by
  have := h.closed_path (pathValues_snoc (y := x₀) hr hx hz)
  have hs : z ⬝ᵥ (x₀ - x) = -(z ⬝ᵥ (x - x₀)) := by rw [← dotProduct_neg, neg_sub]
  linarith

/-- The potential of p. 10: if the values of the paths from `x₀` to each point are bounded below,
the infimum over paths satisfies (III) of Theorem 1.9. -/
theorem exists_potential_of_bddBelow {x₀ z₀ : κ → ℝ} (hx₀ : x₀ ∈ X) (hz₀ : z₀ ∈ ρ x₀)
    (hB : ∀ y ∈ X, BddBelow (pathValues X ρ x₀ y)) :
    ∃ u : (κ → ℝ) → ℝ, ∀ y ∈ X, IsGLB (affineValues X ρ u y) (u y) := by
  refine ⟨fun y => sInf (pathValues X ρ x₀ y), fun y hy => ⟨?_, fun b hb => ?_⟩⟩
  · rintro _ ⟨x, hx, z, hz, rfl⟩
    have hne : (pathValues X ρ x₀ x).Nonempty :=
      ⟨_, pathValues_snoc (zero_mem_pathValues x₀) hx₀ hz₀⟩
    have : sInf (pathValues X ρ x₀ y) - z ⬝ᵥ (y - x) ≤ sInf (pathValues X ρ x₀ x) :=
      le_csInf hne fun r hr => by
        have := csInf_le (hB y hy) (pathValues_snoc (y := y) hr hx hz)
        linarith
    linarith
  · refine le_csInf ⟨_, pathValues_snoc (zero_mem_pathValues x₀) hx₀ hz₀⟩ fun r hr => ?_
    rcases pathValues_cases hr with ⟨rfl, rfl⟩ | ⟨x, hx, z, hz, s, hs, rfl⟩
    · have h1 := hb ⟨y, hx₀, z₀, hz₀, rfl⟩
      have h2 := csInf_le (hB y hy) (zero_mem_pathValues y)
      simp only [sub_self, dotProduct_zero, add_zero] at h1
      exact h1.trans h2
    · have h1 := hb ⟨x, hx, z, hz, rfl⟩
      have h2 := csInf_le (hB x hx) hs
      simp only at h1
      linarith

/-- (III) implies (II) in Theorem 1.9, without hypotheses. -/
theorem supergradient_of_isGLB {u : (κ → ℝ) → ℝ}
    (h : ∀ y ∈ X, IsGLB (affineValues X ρ u y) (u y)) :
    ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ ρ x, u y - u x ≤ z ⬝ᵥ (y - x) := fun x hx y hy z hz => by
  have := (h y hy).1 ⟨x, hx, z, hz, rfl⟩
  linarith

/-- (II) implies (I) in Theorem 1.9, without hypotheses. -/
theorem cyclicallyMonotone_of_supergradient {u : (κ → ℝ) → ℝ}
    (h : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ ρ x, u y - u x ≤ z ⬝ᵥ (y - x)) : CyclicallyMonotone X ρ := by
  intro n x z hx hz hn
  have hx' : ∀ i < n, x (i + 1) ∈ X := by
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi) with h1 | h1
    · exact hx _ h1
    · have h2 : i + 1 = n := h1
      rw [h2, hn]
      exact hx 0 (by lia)
  calc (0 : ℝ) = ∑ i ∈ Finset.range n, (u (x (i + 1)) - u (x i)) := by
        rw [Finset.sum_range_sub (fun i => u (x i)), hn, sub_self]
    _ ≤ _ := Finset.sum_le_sum fun i hi => by
        have hi := Finset.mem_range.1 hi
        exact h _ (hx i hi) _ (hx' i hi) _ (hz i hi)

/-- (I) implies (III) in Theorem 1.9. The second alternative is weaker than the second hypothesis of
the book: only the set of all values of `ρ` has to be finite. -/
theorem CyclicallyMonotone.exists_potential (h : CyclicallyMonotone X ρ) (hX : X.Nonempty)
    (hyp : (∀ x ∈ X, (ρ x).Nonempty) ∨ (⋃ x ∈ X, ρ x).Nonempty ∧ (⋃ x ∈ X, ρ x).Finite) :
    ∃ u : (κ → ℝ) → ℝ, ∀ y ∈ X, IsGLB (affineValues X ρ u y) (u y) := by
  rcases hyp with hne | ⟨hne, hfin⟩
  · obtain ⟨x₀, hx₀⟩ := hX
    obtain ⟨z₀, hz₀⟩ := hne x₀ hx₀
    refine exists_potential_of_bddBelow hx₀ hz₀ fun y hy => ?_
    obtain ⟨z, hz⟩ := hne y hy
    exact ⟨_, fun r hr => h.path_lower hr hy hz⟩
  · obtain ⟨z₀, hz₀⟩ := hne
    simp only [Set.mem_iUnion, exists_prop] at hz₀
    obtain ⟨x₀, hx₀, hz₀⟩ := hz₀
    refine exists_potential_of_bddBelow hx₀ hz₀ fun y _ => ?_
    obtain ⟨b, hb⟩ := (hfin.image fun z => z ⬝ᵥ (y - x₀)).bddBelow
    refine ⟨min b 0, fun r hr => ?_⟩
    rcases pathValues_cases hr with ⟨-, rfl⟩ | ⟨x, hx, z, hz, s, hs, rfl⟩
    · exact min_le_right _ _
    · have h1 := h.path_lower hs hx hz
      have h2 : b ≤ z ⬝ᵥ (y - x₀) := hb ⟨z, by
        simp only [Set.mem_iUnion, exists_prop]
        exact ⟨x, hx, hz⟩, rfl⟩
      have h3 : z ⬝ᵥ (y - x₀) = z ⬝ᵥ (x - x₀) + z ⬝ᵥ (y - x) := by
        rw [← dotProduct_add]
        congr 1
        abel
      exact (min_le_left _ _).trans (by linarith)

/-- Theorem 1.9 under the first hypothesis of the book or when `ρ` has finitely many values in
total, at least one. -/
theorem theorem_1_9_finite_values (hX : X.Nonempty)
    (hyp : (∀ x ∈ X, (ρ x).Nonempty) ∨ (⋃ x ∈ X, ρ x).Nonempty ∧ (⋃ x ∈ X, ρ x).Finite) :
    [CyclicallyMonotone X ρ,
      ∃ u : (κ → ℝ) → ℝ, ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ ρ x, u y - u x ≤ z ⬝ᵥ (y - x),
      ∃ u : (κ → ℝ) → ℝ, ∀ y ∈ X, IsGLB (affineValues X ρ u y) (u y)].TFAE := by
  tfae_have 1 → 3 := fun h => h.exists_potential hX hyp
  tfae_have 3 → 2 := fun ⟨u, hu⟩ => ⟨u, supergradient_of_isGLB hu⟩
  tfae_have 2 → 1 := fun ⟨_, hu⟩ => cyclicallyMonotone_of_supergradient hu
  tfae_finish

/-- **Theorem 1.9** (Chambers-Echenique, pp. 9-10). Suppose that `ρ x ≠ ∅` for all `x ∈ X`, or that
`ρ x ≠ ∅` for finitely many `x ∈ X` only and `⋃ ρ x` is finite and nonempty. Then the following are
equivalent: (I) `ρ` is cyclically monotone; (II) some `u` has `u y - u x ≤ z · (y - x)` for all
`x, y ∈ X` and `z ∈ ρ x`; (III) some `u` has `u y = inf {u x + z · (y - x) : x ∈ X, z ∈ ρ x}` for
all `y ∈ X`. -/
theorem theorem_1_9 (hX : X.Nonempty)
    (hyp : (∀ x ∈ X, (ρ x).Nonempty) ∨
      {x ∈ X | (ρ x).Nonempty}.Finite ∧ (⋃ x ∈ X, ρ x).Nonempty ∧ (⋃ x ∈ X, ρ x).Finite) :
    [CyclicallyMonotone X ρ,
      ∃ u : (κ → ℝ) → ℝ, ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ ρ x, u y - u x ≤ z ⬝ᵥ (y - x),
      ∃ u : (κ → ℝ) → ℝ, ∀ y ∈ X, IsGLB (affineValues X ρ u y) (u y)].TFAE :=
  theorem_1_9_finite_values hX (hyp.imp id And.right)

/-- A function of the form (III) is concave on a convex set, being a lower envelope of affine
functions, p. 11. -/
theorem concaveOn_of_isGLB (hX : Convex ℝ X) {u : (κ → ℝ) → ℝ}
    (h : ∀ y ∈ X, IsGLB (affineValues X ρ u y) (u y)) : ConcaveOn ℝ X u := by
  refine ⟨hX, fun x hx y hy a b ha hb hab => (h _ (hX hx hy ha hb hab)).2 ?_⟩
  rintro _ ⟨p, hp, z, hz, rfl⟩
  have h1 := mul_le_mul_of_nonneg_left ((h x hx).1 ⟨p, hp, z, hz, rfl⟩) ha
  have h2 := mul_le_mul_of_nonneg_left ((h y hy).1 ⟨p, hp, z, hz, rfl⟩) hb
  simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul] at h1 h2 ⊢
  have e : u p - z ⬝ᵥ p = a * (u p - z ⬝ᵥ p) + b * (u p - z ⬝ᵥ p) := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- **Corollary 1.10** (Chambers-Echenique, p. 11): on a convex set, under either hypothesis of
Theorem 1.9, the function in (II) and in (III) can be taken concave. -/
theorem corollary_1_10 (hX : X.Nonempty) (hconv : Convex ℝ X)
    (hyp : (∀ x ∈ X, (ρ x).Nonempty) ∨
      {x ∈ X | (ρ x).Nonempty}.Finite ∧ (⋃ x ∈ X, ρ x).Nonempty ∧ (⋃ x ∈ X, ρ x).Finite) :
    [CyclicallyMonotone X ρ,
      ∃ u : (κ → ℝ) → ℝ, ConcaveOn ℝ X u ∧
        ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ ρ x, u y - u x ≤ z ⬝ᵥ (y - x),
      ∃ u : (κ → ℝ) → ℝ, ConcaveOn ℝ X u ∧
        ∀ y ∈ X, IsGLB (affineValues X ρ u y) (u y)].TFAE := by
  tfae_have 1 → 3 := fun h => by
    obtain ⟨u, hu⟩ := h.exists_potential hX (hyp.imp id And.right)
    exact ⟨u, concaveOn_of_isGLB hconv hu, hu⟩
  tfae_have 3 → 2 := fun ⟨u, hc, hu⟩ => ⟨u, hc, supergradient_of_isGLB hu⟩
  tfae_have 2 → 1 := fun ⟨_, _, hu⟩ => cyclicallyMonotone_of_supergradient hu
  tfae_finish

/-! ### Monotone correspondences and permutations -/

/-- Cyclic monotonicity only concerns the points where `ρ` is nonempty. -/
theorem cyclicallyMonotone_domain_iff :
    CyclicallyMonotone {x ∈ X | (ρ x).Nonempty} ρ ↔ CyclicallyMonotone X ρ :=
  ⟨fun h n x z hx hz => h n x z (fun i hi => ⟨hx i hi, _, hz i hi⟩) hz,
    fun h n x z hx hz => h n x z (fun i hi => (hx i hi).1) hz⟩

/-- A cyclically monotone correspondence is monotone: take cycles of length two, p. 9. -/
theorem claim_1_4_cyclicallyMonotone_monotone (h : CyclicallyMonotone X ρ) :
    MonotoneCorrespondence X ρ := by
  intro x hx y hy zx hzx zy hzy
  have := h 2 (fun i => if i = 1 then y else x) (fun i => if i = 1 then zy else zx)
    (fun i _ => by split_ifs <;> assumption)
    (fun i _ => by split_ifs <;> assumption) (by simp)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, zero_ne_one,
    ↓reduceIte, Nat.reduceAdd, OfNat.ofNat_ne_one] at this
  exact this

/-- For real functions of one real variable the condition `0 ≤ (y - x)(ρ x - ρ y)`, which equals
`ρ x (y - x) + ρ y (x - y)`, says that `ρ` is monotone decreasing, p. 9. -/
theorem claim_1_4_monotone_decreasing (S : Set ℝ) (f : ℝ → ℝ) :
    (AntitoneOn f S ↔ ∀ x ∈ S, ∀ y ∈ S, 0 ≤ (y - x) * (f x - f y)) ∧
      ∀ x y, (y - x) * (f x - f y) = f x * (y - x) + f y * (x - y) := by
  refine ⟨⟨fun h x hx y hy => ?_, fun h x hx y hy hxy => ?_⟩, fun x y => by ring⟩
  · rcases le_total x y with hxy | hxy
    · exact mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 (h hx hy hxy))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hxy) (sub_nonpos.2 (h hy hx hxy))
  · rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact sub_nonneg.1 (nonneg_of_mul_nonneg_right (h x hx y hy) (sub_pos.2 hlt))

/-- Cyclic monotonicity through permutations: matching each `z i ∈ ρ (x i)` with its own point is
cheapest among all permutations of finitely many points. -/
theorem cyclicallyMonotone_iff_perm : CyclicallyMonotone X ρ ↔
    ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (x z : Fin n → κ → ℝ), (∀ i, x i ∈ X) →
      (∀ i, z i ∈ ρ (x i)) → 0 ≤ ∑ i, z i ⬝ᵥ (x (σ i) - x i) := by
  constructor
  · intro h n σ x z hx hz
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    obtain ⟨u, hu⟩ := (cyclicallyMonotone_domain_iff.2 h).exists_potential
      ⟨x ⟨0, hn⟩, hx _, _, hz _⟩ (Or.inl fun x hx => hx.2)
    have hu := supergradient_of_isGLB hu
    calc (0 : ℝ) = ∑ i, (u (x (σ i)) - u (x i)) := by
          rw [Finset.sum_sub_distrib, Equiv.sum_comp σ fun i => u (x i), sub_self]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hu _ ⟨hx i, _, hz i⟩ _ ⟨hx _, _, hz _⟩ _ (hz i)
  · intro h n x z hx hz hn
    rcases n with _ | n
    · simp
    have := h (n + 1) (finRotate (n + 1)) (fun i => x i) (fun i => z i) (fun i => hx i i.2)
      fun i => hz i i.2
    rw [Finset.sum_range]
    refine this.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    have key : x (finRotate (n + 1) i : Fin (n + 1)) = x (i + 1) := by
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · congr 1
        simp
      · simp [hn]
    rw [key]

/-- In one dimension monotone correspondences are cyclically monotone (Rockafellar; pp. 9 and 13).
The set `X` is an arbitrary subset of the line. -/
theorem claim_1_4_one_dimension [Unique κ] :
    CyclicallyMonotone X ρ ↔ MonotoneCorrespondence X ρ := by
  refine ⟨claim_1_4_cyclicallyMonotone_monotone, fun h => cyclicallyMonotone_iff_perm.2 ?_⟩
  intro n σ x z hx hz
  have hanti : Antivary (fun i => z i default) fun i => x i default := by
    intro i j hij
    have := h _ (hx i) _ (hx j) _ (hz i) _ (hz j)
    simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply] at this
    have h1 : 0 < x j default - x i default := sub_pos.2 hij
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right
      (show 0 ≤ (x j default - x i default) * (z i default - z j default) by linarith) h1)
  have := hanti.sum_mul_le_sum_mul_comp_perm (σ := σ)
  simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply, mul_sub,
    Finset.sum_sub_distrib]
  linarith

/-! ### Dropping the hypotheses of Theorem 1.9 -/

/-- Without either hypothesis cyclic monotonicity is still equivalent to (III) for an extended
real-valued `u` that is finite wherever `ρ` is nonempty, p. 11. -/
theorem claim_1_4_extended_real : CyclicallyMonotone X ρ ↔
    ∃ v : (κ → ℝ) → EReal, (∀ x ∈ X, (ρ x).Nonempty → v x ≠ ⊥ ∧ v x ≠ ⊤) ∧
      ∀ y ∈ X, v y = ⨅ (x ∈ X) (z ∈ ρ x), v x + ((z ⬝ᵥ (y - x) : ℝ) : EReal) := by
  constructor
  · intro h
    by_cases hD : {x ∈ X | (ρ x).Nonempty}.Nonempty
    · obtain ⟨u, hu⟩ := (cyclicallyMonotone_domain_iff.2 h).exists_potential hD
        (Or.inl fun x hx => hx.2)
      have hv : ∀ y ∈ X, (ρ y).Nonempty →
          (⨅ (x ∈ X) (z ∈ ρ x), ((u x + z ⬝ᵥ (y - x) : ℝ) : EReal)) = (u y : EReal) := by
        intro y hy hne
        refine le_antisymm ?_ ?_
        · by_contra hlt
          obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 (not_le.1 hlt)
          refine absurd ((hu y ⟨hy, hne⟩).2 ?_) (not_le.2 (EReal.coe_lt_coe_iff.1 hr1))
          rintro _ ⟨x, hx, z, hz, rfl⟩
          exact EReal.coe_le_coe_iff.1 (hr2.le.trans
            ((iInf₂_le x hx.1).trans (iInf₂_le z hz)))
        · refine le_iInf₂ fun x hx => le_iInf₂ fun z hz => EReal.coe_le_coe_iff.2 ?_
          exact (hu y ⟨hy, hne⟩).1 ⟨x, ⟨hx, z, hz⟩, z, hz, rfl⟩
      refine ⟨fun y => ⨅ (x ∈ X) (z ∈ ρ x), ((u x + z ⬝ᵥ (y - x) : ℝ) : EReal),
        fun x hx hne => ?_, fun y _ => ?_⟩
      · simp only [hv x hx hne]
        exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
      · refine iInf_congr fun x => iInf_congr fun hx => iInf_congr fun z => iInf_congr fun hz => ?_
        simp only [hv x hx ⟨z, hz⟩]
        exact EReal.coe_add _ _
    · have hD' : ∀ x ∈ X, ρ x = ∅ := fun x hx => Set.not_nonempty_iff_eq_empty.1
        fun hne => hD ⟨x, hx, hne⟩
      refine ⟨fun _ => ⊤, fun x hx hne => absurd (hD' x hx) hne.ne_empty, fun y _ => ?_⟩
      refine (iInf₂_eq_top.2 fun x hx => iInf₂_eq_top.2 fun z hz => ?_).symm
      simp [hD' x hx] at hz
  · rintro ⟨v, hfin, hv⟩
    refine cyclicallyMonotone_domain_iff.1
      (cyclicallyMonotone_of_supergradient (u := fun x => (v x).toReal) ?_)
    rintro x ⟨hx, hnx⟩ y ⟨hy, hny⟩ z hz
    have hle : v y ≤ v x + ((z ⬝ᵥ (y - x) : ℝ) : EReal) :=
      (hv y hy).trans_le ((iInf₂_le x hx).trans (iInf₂_le z hz))
    have ex := EReal.coe_toReal (hfin x hx hnx).2 (hfin x hx hnx).1
    have ey := EReal.coe_toReal (hfin y hy hny).2 (hfin y hy hny).1
    rw [← ex, ← ey, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    linarith

/-- The hypotheses of Theorem 1.9 cannot be dropped with a real-valued `u`, p. 11: on `[0, 1]` the
derivative `-1/(1-x)²` of the concave function `-1/(1-x)`, with no value at `1`, is cyclically
monotone, but a potential would have to be `-∞` at `1`. -/
theorem claim_1_4_hypotheses_needed :
    ∃ (X : Set (Fin 1 → ℝ)) (ρ : (Fin 1 → ℝ) → Set (Fin 1 → ℝ)), Convex ℝ X ∧ X.Nonempty ∧
      CyclicallyMonotone X ρ ∧ (⋃ x ∈ X, ρ x).Nonempty ∧
      ¬ ∃ u : (Fin 1 → ℝ) → ℝ, ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ ρ x, u y - u x ≤ z ⬝ᵥ (y - x) := by
  let X : Set (Fin 1 → ℝ) := Set.Icc 0 1
  let ρ : (Fin 1 → ℝ) → Set (Fin 1 → ℝ) := fun x => {z | x 0 < 1 ∧ z = fun _ => -((1 - x 0)⁻¹) ^ 2}
  have h0 : (0 : Fin 1 → ℝ) ∈ X := ⟨le_rfl, zero_le_one⟩
  have hρ0 : (fun _ => -((1 - (0 : ℝ))⁻¹) ^ 2) ∈ ρ 0 := ⟨by simp, rfl⟩
  refine ⟨X, ρ, convex_Icc 0 1, ⟨0, h0⟩, ?_, ⟨_, Set.mem_biUnion h0 hρ0⟩, ?_⟩
  · refine cyclicallyMonotone_domain_iff.1
      (cyclicallyMonotone_of_supergradient (u := fun x => -(1 - x 0)⁻¹) ?_)
    rintro x ⟨-, _, hx, -⟩ y ⟨-, _, hy, -⟩ z ⟨-, rfl⟩
    have ha : 0 < 1 - x 0 := sub_pos.2 hx
    have hb : 0 < 1 - y 0 := sub_pos.2 hy
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Pi.sub_apply]
    have e : y 0 - x 0 = (1 - x 0) - (1 - y 0) := by ring
    rw [e]
    generalize 1 - x 0 = a at ha ⊢
    generalize 1 - y 0 = b at hb ⊢
    have key : -(a⁻¹) ^ 2 * (a - b) - (-b⁻¹ - -a⁻¹) = (a - b) ^ 2 / (a ^ 2 * b) := by
      field_simp
      ring
    have : 0 ≤ (a - b) ^ 2 / (a ^ 2 * b) := by positivity
    linarith
  · rintro ⟨u, hu⟩
    have h1 : (1 : Fin 1 → ℝ) ∈ X := ⟨zero_le_one, le_rfl⟩
    obtain ⟨t, ht1, ht⟩ : ∃ t : ℝ, 1 ≤ t ∧ u 0 - u 1 < t :=
      ⟨max 1 (u 0 - u 1 + 1), le_max_left _ _, lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩
    have ht0 : 0 < t := by linarith
    have hinv : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
    have hinv0 : 0 < t⁻¹ := inv_pos.2 ht0
    have hx : (fun _ => 1 - t⁻¹ : Fin 1 → ℝ) ∈ X :=
      ⟨fun _ => sub_nonneg.2 hinv, fun _ => by simpa using hinv0.le⟩
    have hz : (fun _ => -((1 - (1 - t⁻¹))⁻¹) ^ 2 : Fin 1 → ℝ) ∈ ρ fun _ => 1 - t⁻¹ :=
      ⟨by simpa using ht0, rfl⟩
    have g1 := hu _ h0 _ hx _ hρ0
    have g2 := hu _ hx _ h1 _ hz
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Pi.sub_apply, Pi.zero_apply, Pi.one_apply, sub_zero, inv_one, sub_sub_cancel, inv_inv]
      at g1 g2
    have e : -t ^ 2 * t⁻¹ = -t := by field_simp
    rw [e] at g2
    linarith

/-- An instance of both hypotheses of Theorem 1.9: on the four corners of a square, the gradient
`-x` of `-‖x‖²/2` is a cyclically monotone correspondence with nonempty finite values. -/
theorem theorem_1_9_instance :
    ∃ (X : Set (Fin 2 → ℝ)) (ρ : (Fin 2 → ℝ) → Set (Fin 2 → ℝ)), X.Nonempty ∧
      (∀ x ∈ X, (ρ x).Nonempty) ∧ {x ∈ X | (ρ x).Nonempty}.Finite ∧ (⋃ x ∈ X, ρ x).Nonempty ∧
        (⋃ x ∈ X, ρ x).Finite ∧ CyclicallyMonotone X ρ := by
  have hfin : ({![0, 0], ![0, 1], ![1, 0], ![1, 1]} : Set (Fin 2 → ℝ)).Finite := by simp
  refine ⟨{![0, 0], ![0, 1], ![1, 0], ![1, 1]}, fun x => {-x}, ⟨![0, 0], by simp⟩,
    fun x _ => ⟨-x, rfl⟩, hfin.subset fun x hx => hx.1, ⟨-![0, 0], ?_⟩,
    hfin.biUnion fun x _ => Set.finite_singleton _, ?_⟩
  · exact Set.mem_biUnion (x := ![0, 0]) (by simp) rfl
  · refine cyclicallyMonotone_of_supergradient (u := fun x => -(x 0 ^ 2 + x 1 ^ 2) / 2) ?_
    rintro x - y - _ rfl
    simp only [dotProduct, Fin.sum_univ_two, Pi.neg_apply, Pi.sub_apply]
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]

end CE.Foundations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Cyclic monotonicity of a given order

Chambers and Echenique, *Revealed Preference Theory*, §1.6, p. 13. In one dimension monotonicity
implies cyclic monotonicity. The book quotes from Asplund (1970) that in the plane cycles of a fixed
length do not suffice: the rotation of the plane by `π / n` is cyclically monotone of order `n`
but not of order `n + 1`. The module proves this.

Departure. With the sign convention of p. 9, where monotone means decreasing, the example is *minus*
the rotation (`claim_1_6_asplund`). The rotation itself fails for every `n ≥ 3`
(`claim_1_6_asplund_printed_false`).
-/

namespace CE.Foundations

variable {κ : Type*} [Fintype κ] {X : Set (κ → ℝ)} {ρ : (κ → ℝ) → Set (κ → ℝ)}

/-- `ρ` is cyclically monotone of order `n` on `X`: the condition of p. 9 for cycles of `n` steps.
Repetitions are allowed, so shorter cycles are covered. -/
def CyclicallyMonotoneOfOrder (n : ℕ) (X : Set (κ → ℝ)) (ρ : (κ → ℝ) → Set (κ → ℝ)) : Prop :=
  ∀ x z : ℕ → κ → ℝ, (∀ i < n, x i ∈ X) → (∀ i < n, z i ∈ ρ (x i)) → x n = x 0 →
    0 ≤ ∑ i ∈ Finset.range n, z i ⬝ᵥ (x (i + 1) - x i)

/-- Cyclic monotonicity is cyclic monotonicity of every order. -/
theorem cyclicallyMonotone_iff_order :
    CyclicallyMonotone X ρ ↔ ∀ n, CyclicallyMonotoneOfOrder n X ρ := Iff.rfl

/-- Cyclic monotonicity of order `n` covers all shorter cycles. -/
theorem CyclicallyMonotoneOfOrder.mono {m n : ℕ} (h : CyclicallyMonotoneOfOrder n X ρ)
    (hm : 1 ≤ m) (hmn : m ≤ n) : CyclicallyMonotoneOfOrder m X ρ := by
  intro x z hx hz hc
  have key := h (fun i => if i < m then x i else x 0) (fun i => if i < m then z i else z 0)
    (fun i _ => by
      split_ifs with hi
      · exact hx i hi
      · exact hx 0 hm)
    (fun i _ => by
      split_ifs with hi
      · exact hz i hi
      · exact hz 0 hm) (by
      have h1 : ¬ n < m := not_lt.2 hmn
      simp [h1])
  refine key.trans_eq ?_
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono hmn) (fun i hi => ?_) fun i hi => ?_
  · have h1 : ¬ i < m := by simpa using (Finset.mem_sdiff.1 hi).2
    have h2 : ¬ i + 1 < m := fun h => h1 (by lia)
    simp [h1, h2]
  · have h1 := Finset.mem_range.1 hi
    have h2 : x (i + 1) = if i + 1 < m then x (i + 1) else x 0 := by
      split_ifs with h
      · rfl
      · have : i + 1 = m := by lia
        rw [this, hc]
    simp only [h1, ↓reduceIte, ← h2]

/-- Rotation of the plane by the angle `t`. -/
noncomputable def planeRotation (t : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Real.cos t * x 0 - Real.sin t * x 1, Real.sin t * x 0 + Real.cos t * x 1]

/-- One step of the minimisation over chains: the algebraic identity completing the square. -/
theorem chain_step {c s C S p q r : ℝ} (h1 : c ^ 2 + s ^ 2 = 1) (h2 : C ^ 2 + S ^ 2 = 1)
    (hS : 0 < S) (hS' : 0 < S * c + C * s) :
    c * p ^ 2 / 2 - c * r ^ 2 / 2
        + s / (2 * (S * c + C * s)) * ((p ^ 2 + r ^ 2) * (C * c - S * s) - 2 * p * r) ≤
      c * p ^ 2 / 2 - c * q ^ 2 / 2 + s / (2 * S) * ((p ^ 2 + q ^ 2) * C - 2 * p * q)
        + (c * q ^ 2 - q * r) := by
  obtain ⟨T, hT⟩ : ∃ T, T = S * c + C * s := ⟨_, rfl⟩
  rw [← hT] at hS' ⊢
  have key : (c * p ^ 2 / 2 - c * q ^ 2 / 2 + s / (2 * S) * ((p ^ 2 + q ^ 2) * C - 2 * p * q)
        + (c * q ^ 2 - q * r)) - (c * p ^ 2 / 2 - c * r ^ 2 / 2
        + s / (2 * T) * ((p ^ 2 + r ^ 2) * (C * c - S * s) - 2 * p * r))
      = (q * T - r * S - p * s) ^ 2 / (2 * S * T) := by
    have e1 : (c * p ^ 2 / 2 - c * q ^ 2 / 2 + s / (2 * S) * ((p ^ 2 + q ^ 2) * C - 2 * p * q)
        + (c * q ^ 2 - q * r)) - (c * p ^ 2 / 2 - c * r ^ 2 / 2
        + s / (2 * T) * ((p ^ 2 + r ^ 2) * (C * c - S * s) - 2 * p * r))
      = (c * q ^ 2 * S * T + s * T * ((p ^ 2 + q ^ 2) * C - 2 * p * q) - 2 * q * r * S * T
        + c * r ^ 2 * S * T - s * S * ((p ^ 2 + r ^ 2) * (C * c - S * s) - 2 * p * r))
          / (2 * S * T) := by
      field_simp
      ring
    rw [e1]
    congr 1
    rw [hT]
    linear_combination r ^ 2 * S ^ 2 * h1 + p ^ 2 * s ^ 2 * h2
  have : 0 ≤ (q * T - r * S - p * s) ^ 2 / (2 * S * T) := by positivity
  linarith

/-- Lower bound for chains of real numbers with fixed ends, as long as the angles stay below `π`. -/
theorem chain_lower (t : ℝ) (y : ℕ → ℝ) (j : ℕ)
    (hs : ∀ i, 1 ≤ i → i ≤ j + 1 → 0 < Real.sin (i * t)) :
    Real.cos t * y 0 ^ 2 / 2 - Real.cos t * y (j + 1) ^ 2 / 2
        + Real.sin t / (2 * Real.sin ((j + 1 : ℕ) * t)) *
          ((y 0 ^ 2 + y (j + 1) ^ 2) * Real.cos ((j + 1 : ℕ) * t) - 2 * y 0 * y (j + 1)) ≤
      ∑ i ∈ Finset.range (j + 1), (Real.cos t * y i ^ 2 - y i * y (i + 1)) := by
  induction j with
  | zero =>
    have h1 : 0 < Real.sin t := by simpa using hs 1 le_rfl le_rfl
    refine le_of_eq ?_
    simp only [zero_add, Nat.cast_one, one_mul, Finset.range_one, Finset.sum_singleton]
    field_simp
    ring
  | succ j ih =>
    rw [Finset.sum_range_succ]
    refine le_trans ?_ (add_le_add (ih fun i h1 h2 => hs i h1 (by lia)) le_rfl)
    have e : ((j + 1 + 1 : ℕ) : ℝ) * t = (j + 1 : ℕ) * t + t := by
      push_cast
      ring
    have h2 := hs (j + 1 + 1) (by lia) le_rfl
    rw [e, Real.sin_add] at h2
    rw [e, Real.sin_add, Real.cos_add]
    exact chain_step (Real.cos_sq_add_sin_sq t) (Real.cos_sq_add_sin_sq _)
      (hs (j + 1) (by lia) (by lia)) h2

/-- The antiperiodic inequality: `∑ y i * y (i + 1) ≤ cos (π / n) ∑ y i ^ 2` when `y n = -y 0`. -/
theorem antiperiodic_inequality {n : ℕ} (hn : 1 ≤ n) (y : ℕ → ℝ) (hy : y n = -y 0) :
    0 ≤ ∑ i ∈ Finset.range n, (Real.cos (Real.pi / n) * y i ^ 2 - y i * y (i + 1)) := by
  obtain rfl | ⟨m, rfl⟩ : n = 1 ∨ ∃ m, n = m + 1 + 1 := by
    rcases n with _ | _ | m
    · lia
    · exact Or.inl rfl
    · exact Or.inr ⟨m, rfl⟩
  · refine le_of_eq ?_
    simp [hy]
    ring
  · set t := Real.pi / (m + 1 + 1 : ℕ) with ht
    have hpos : (0 : ℝ) < (m + 1 + 1 : ℕ) := by positivity
    have hnt : ((m + 1 + 1 : ℕ) : ℝ) * t = Real.pi := mul_div_cancel₀ _ hpos.ne'
    have ht0 : 0 < t := div_pos Real.pi_pos hpos
    have hs : ∀ i, 1 ≤ i → i ≤ m + 1 → 0 < Real.sin (i * t) := by
      intro i h1 h2
      refine Real.sin_pos_of_pos_of_lt_pi (mul_pos (Nat.cast_pos.2 h1) ht0) ?_
      rw [← hnt]
      exact mul_lt_mul_of_pos_right (Nat.cast_lt.2 (by lia)) ht0
    have hlow := chain_lower t y m hs
    have e : ((m + 1 : ℕ) : ℝ) * t = Real.pi - t := by
      rw [← hnt]
      push_cast
      ring
    have hs1 : 0 < Real.sin t := by simpa using hs 1 le_rfl (by lia)
    rw [e, Real.sin_pi_sub, Real.cos_pi_sub] at hlow
    rw [Finset.sum_range_succ, hy]
    refine le_trans (le_of_eq ?_) (add_le_add hlow le_rfl)
    field_simp
    ring

/-- **Asplund's example**, quoted on p. 13, with the sign convention of p. 9: for `n ≥ 1`, minus the
rotation of the plane by `π / n` is cyclically monotone of order `n` but not of order `n + 1`. -/
theorem claim_1_6_asplund {n : ℕ} (hn : 1 ≤ n) :
    CyclicallyMonotoneOfOrder n Set.univ (fun x => {-planeRotation (Real.pi / n) x}) ∧
      ¬ CyclicallyMonotoneOfOrder (n + 1) Set.univ
        (fun x => {-planeRotation (Real.pi / n) x}) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set t := Real.pi / n with ht
  have hnt : (n : ℝ) * t = Real.pi := mul_div_cancel₀ _ hn0.ne'
  constructor
  · intro x z _ hz hc
    have hz' : ∀ i < n, z i = -planeRotation t (x i) := fun i hi => hz i hi
    let a : ℕ → ℝ := fun i => Real.cos (i * t) * x i 0 + Real.sin (i * t) * x i 1
    let b : ℕ → ℝ := fun i => -Real.sin (i * t) * x i 0 + Real.cos (i * t) * x i 1
    have ha := antiperiodic_inequality hn a (by simp [a, hnt, hc])
    have hb := antiperiodic_inequality hn b (by simp [b, hnt, hc])
    refine (add_nonneg ha hb).trans_eq ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hz' i (Finset.mem_range.1 hi)]
    have e : ((i + 1 : ℕ) : ℝ) * t = i * t + t := by
      push_cast
      ring
    have h1 := Real.cos_sq_add_sin_sq (i * t)
    simp only [a, b, e, Real.cos_add, Real.sin_add, planeRotation, dotProduct, Fin.sum_univ_two,
      Pi.neg_apply, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ← ht]
    generalize Real.cos (i * t) = C at h1 ⊢
    generalize Real.sin (i * t) = S at h1 ⊢
    generalize Real.cos t = c
    generalize Real.sin t = s
    linear_combination (c * (x i 0 ^ 2 + x i 1 ^ 2) - c * (x i 0 * x (i + 1) 0
      + x i 1 * x (i + 1) 1) + s * (x i 1 * x (i + 1) 0 - x i 0 * x (i + 1) 1)) * h1
  · intro h
    have hN : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    let f : ℝ := 2 * Real.pi / (n + 1 : ℕ)
    have hNf : ((n + 1 : ℕ) : ℝ) * f = 2 * Real.pi := mul_div_cancel₀ _ hN.ne'
    let x : ℕ → Fin 2 → ℝ := fun i => ![Real.cos (i * f), Real.sin (i * f)]
    have key := h x (fun i => -planeRotation t (x i)) (fun _ _ => Set.mem_univ _) (fun _ _ => rfl)
      (by simp only [x, hNf]; simp)
    have hterm : ∀ i ∈ Finset.range (n + 1), (-planeRotation t (x i)) ⬝ᵥ (x (i + 1) - x i)
        = Real.cos t - Real.cos (f - t) := by
      intro i _
      have e : ((i + 1 : ℕ) : ℝ) * f = i * f + f := by
        push_cast
        ring
      have h1 := Real.cos_sq_add_sin_sq (i * f)
      simp only [x, e, Real.cos_add, Real.sin_add, Real.cos_sub, planeRotation, dotProduct,
        Fin.sum_univ_two, Pi.neg_apply, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (Real.cos t - Real.cos f * Real.cos t - Real.sin f * Real.sin t) * h1
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at key
    have hlt : Real.cos t < Real.cos (f - t) := by
      have h1 : t ≤ f := by
        rw [ht, div_le_div_iff₀ hn0 hN]
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        push_cast
        nlinarith [Real.pi_pos]
      have h2 : f < 2 * t := by
        have : (2 * t : ℝ) = 2 * Real.pi / n := by rw [ht]; ring
        rw [this]
        exact div_lt_div_of_pos_left (by positivity) hn0 (by push_cast; linarith)
      have h3 : t ≤ Real.pi := div_le_self Real.pi_pos.le (by exact_mod_cast hn)
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) h3 (by linarith)
    exact absurd key (not_le.2 (mul_neg_of_pos_of_neg hN (sub_neg.2 hlt)))

/-- With the definition of p. 9 the rotation itself, as printed on p. 13, is not cyclically monotone
of order `n` when `n ≥ 3`; it is not even monotone. -/
theorem claim_1_6_asplund_printed_false {n : ℕ} (hn : 3 ≤ n) :
    ¬ CyclicallyMonotoneOfOrder n Set.univ (fun x => {planeRotation (Real.pi / n) x}) := by
  intro h
  have key := (h.mono (m := 2) (by lia) (by lia)) (fun i => if i = 1 then 0 else ![1, 0])
    (fun i => planeRotation (Real.pi / n) (if i = 1 then 0 else ![1, 0]))
    (fun _ _ => Set.mem_univ _) (fun _ _ => rfl) (by simp)
  have hcos : 0 < Real.cos (Real.pi / n) := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have : 0 < Real.pi / n := div_pos Real.pi_pos (by linarith)
      linarith [Real.pi_pos]
    · exact div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, planeRotation, dotProduct,
    Fin.sum_univ_two] at key
  simp at key
  linarith

/-- No fixed length of cycles is enough in the plane, p. 13: for every `n` there is a correspondence
on `ℝ²` that is cyclically monotone of order `n` but not cyclically monotone. For `n = 3` this
refutes the conjecture that cycles of length `n` are enough in `n - 1` dimensions. -/
theorem claim_1_6_no_fixed_order (n : ℕ) :
    ∃ ρ : (Fin 2 → ℝ) → Set (Fin 2 → ℝ), CyclicallyMonotoneOfOrder n Set.univ ρ ∧
      ¬ CyclicallyMonotone Set.univ ρ := by
  obtain ⟨h1, h2⟩ := claim_1_6_asplund (n := n + 1) (by lia)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨_, fun x z _ _ _ => by simp, fun h => h2 (cyclicallyMonotone_iff_order.1 h _)⟩
  · exact ⟨_, h1.mono hn n.le_succ, fun h => h2 (cyclicallyMonotone_iff_order.1 h _)⟩

end CE.Foundations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Supergradients of concave functions

Chambers and Echenique, *Revealed Preference Theory*, §1.4, pp. 11-12: supergradients and the
superdifferential, Proposition 1.11 (a concave function has a supergradient at every interior point
of its domain; the book omits the proof), and the superdifferential of a concave function at a point
of differentiability. Supplements used later: a function with supergradients everywhere is concave,
and supergradients of monotone functions are nonnegative.

A function `u : X → ℝ` is a function on the whole space of which only the values on `X` matter.
-/

namespace CE.Foundations

variable {κ : Type*} [Fintype κ]

/-- `p` is a supergradient of `u : X → ℝ` at `x`, p. 11. -/
def IsSupergradient (X : Set (κ → ℝ)) (u : (κ → ℝ) → ℝ) (x p : κ → ℝ) : Prop :=
  ∀ y ∈ X, u y ≤ u x + p ⬝ᵥ (y - x)

/-- The superdifferential of `u : X → ℝ` at `x`: the set of its supergradients, p. 12. -/
def superdifferential (X : Set (κ → ℝ)) (u : (κ → ℝ) → ℝ) (x : κ → ℝ) : Set (κ → ℝ) :=
  {p | IsSupergradient X u x p}

variable {X : Set (κ → ℝ)} {u : (κ → ℝ) → ℝ}

/-- A linear functional on Euclidean space is the inner product with the vector of its values at the
unit vectors. -/
theorem linear_eq_dotProduct [DecidableEq κ] (f : (κ → ℝ) →ₗ[ℝ] ℝ) (v : κ → ℝ) :
    f v = (fun i => f (Pi.single i 1)) ⬝ᵥ v := by
  rw [LinearMap.pi_apply_eq_sum_univ f v]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
    ext j
    simp [Pi.single_apply, eq_comm]
  rw [this, smul_eq_mul, mul_comm]

/-- **Proposition 1.11** (Chambers-Echenique, p. 11): a concave function on a convex `X ⊆ ℝⁿ` has a
supergradient at every interior point of `X`. -/
theorem proposition_1_11 (hu : ConcaveOn ℝ X u) {x : κ → ℝ} (hx : x ∈ interior X) :
    ∃ p : κ → ℝ, ∀ y ∈ X, u y ≤ u x + p ⬝ᵥ (y - x) := by
  classical
  have hcont : ContinuousOn u (interior X) := hu.continuousOn_interior
  have hint : ConcaveOn ℝ (interior X) u := hu.subset interior_subset hu.1.interior
  let H : Set ((κ → ℝ) × ℝ) := {q | q.1 ∈ interior X ∧ q.2 < u q.1}
  have hHc : Convex ℝ H := hint.convex_strict_hypograph
  have hHo : IsOpen H := by
    have h1 : ContinuousOn (fun q : (κ → ℝ) × ℝ => u q.1 - q.2) (interior X ×ˢ Set.univ) :=
      (hcont.comp continuousOn_fst fun q hq => hq.1).sub continuousOn_snd
    have h2 := h1.isOpen_inter_preimage (isOpen_interior.prod isOpen_univ)
      (isOpen_Ioi (a := (0 : ℝ)))
    convert h2 using 1
    ext q
    simp [H]
  have hnot : (x, u x) ∉ H := fun h => lt_irrefl _ h.2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hHc hHo hnot
  let g : (κ → ℝ) →ₗ[ℝ] ℝ := f.toLinearMap ∘ₗ LinearMap.inl ℝ (κ → ℝ) ℝ
  let c : ℝ := f (0, 1)
  have hsplit : ∀ (y : κ → ℝ) (t : ℝ), f (y, t) = g y + c * t := by
    intro y t
    have : (y, t) = (y, (0 : ℝ)) + t • ((0 : κ → ℝ), (1 : ℝ)) := by simp
    rw [this, map_add, map_smul, smul_eq_mul, mul_comm]
    rfl
  have hc : 0 < c := by
    have := hf (x, u x - 1) ⟨hx, by simp⟩
    rw [hsplit, hsplit] at this
    linarith
  have hin : ∀ y ∈ interior X, c * u y ≤ c * u x - g (y - x) := by
    intro y hy
    rw [map_sub]
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have := hf (y, u y - ε / c) ⟨hy, by simp [div_pos hε hc]⟩
    rw [hsplit, hsplit, mul_sub, mul_div_cancel₀ _ hc.ne'] at this
    linarith
  have hall : ∀ y ∈ X, c * u y ≤ c * u x - g (y - x) := by
    intro y hy
    have hm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ interior X :=
      hu.1.combo_interior_self_mem_interior hx hy (by norm_num) (by norm_num) (by norm_num)
    have h1 := hin _ hm
    have h2 := hu.2 (interior_subset hx) hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h3 : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y - x = (1 / 2 : ℝ) • (y - x) := by module
    rw [h3, map_smul] at h1
    simp only [smul_eq_mul] at h1 h2
    have h4 := mul_le_mul_of_nonneg_left h2 hc.le
    linarith
  refine ⟨fun i => -(c⁻¹ * g (Pi.single i 1)), fun y hy => ?_⟩
  have h1 := hall y hy
  have h2 : (fun i => -(c⁻¹ * g (Pi.single i 1))) ⬝ᵥ (y - x) = -(c⁻¹ * g (y - x)) := by
    rw [linear_eq_dotProduct g (y - x)]
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2]
  have h3 := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hc).le
  rw [mul_sub, inv_mul_cancel_left₀ hc.ne', inv_mul_cancel_left₀ hc.ne'] at h3
  linarith

/-- Proposition 1.11 in terms of the superdifferential, p. 12. -/
theorem superdifferential_nonempty (hu : ConcaveOn ℝ X u) {x : κ → ℝ} (hx : x ∈ interior X) :
    (superdifferential X u x).Nonempty := proposition_1_11 hu hx

/-- At an interior point where `u` is differentiable, a supergradient can only be the gradient. -/
theorem supergradient_eq_gradient [DecidableEq κ] {x p : κ → ℝ} (hx : x ∈ interior X)
    (hd : DifferentiableAt ℝ u x) (hp : IsSupergradient X u x p) :
    p = fun i => fderiv ℝ u x (Pi.single i 1) := by
  let l : (κ → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (rowFunctional p)
  have hl : ∀ v, l v = p ⬝ᵥ v := fun v => rfl
  have hmax : IsLocalMax (fun y => u y - l y) x := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hx] with y hy
    have := hp y hy
    rw [dotProduct_sub] at this
    rw [hl, hl]
    linarith
  have h0 := hmax.hasFDerivAt_eq_zero (hd.hasFDerivAt.sub l.hasFDerivAt)
  funext i
  have := congrArg (fun f : (κ → ℝ) →L[ℝ] ℝ => f (Pi.single i 1)) h0
  simp only [sub_apply, zero_apply, hl] at this
  rw [sub_eq_zero.1 this]
  simp

/-- When a concave `u` is differentiable at an interior point `x`, its superdifferential at `x` is
`{∇u(x)}`, p. 12. The gradient is the vector of partial derivatives. -/
theorem claim_1_4_superdifferential_differentiable [DecidableEq κ] (hu : ConcaveOn ℝ X u)
    {x : κ → ℝ} (hx : x ∈ interior X) (hd : DifferentiableAt ℝ u x) :
    superdifferential X u x = {fun i => fderiv ℝ u x (Pi.single i 1)} := by
  obtain ⟨p, hp⟩ := superdifferential_nonempty hu hx
  refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun q hq => supergradient_eq_gradient hx hd hq⟩
  rw [← supergradient_eq_gradient hx hd hp]
  exact hp

/-- The interior assumption is needed: at the end point `0` of `[0, ∞)` the zero function has the
gradient `0`, but also the supergradient `1`. -/
theorem claim_1_4_superdifferential_boundary :
    ∃ (X : Set (Fin 1 → ℝ)) (u : (Fin 1 → ℝ) → ℝ), ConcaveOn ℝ X u ∧ (0 : Fin 1 → ℝ) ∈ X ∧
      DifferentiableAt ℝ u 0 ∧ (0 : Fin 1 → ℝ) ∈ superdifferential X u 0 ∧
        (1 : Fin 1 → ℝ) ∈ superdifferential X u 0 := by
  refine ⟨Set.Ici 0, fun _ => 0, concaveOn_const 0 (convex_Ici 0), Set.self_mem_Ici,
    differentiableAt_const 0, fun y _ => by simp, fun y hy => ?_⟩
  have := hy 0
  simpa [dotProduct] using this

/-- The superdifferential correspondence is cyclically monotone; with Corollary 1.10 this is
Rockafellar's characterisation quoted on p. 13. -/
theorem claim_1_4_superdifferential_cyclicallyMonotone (X : Set (κ → ℝ)) (u : (κ → ℝ) → ℝ) :
    CyclicallyMonotone X (superdifferential X u) :=
  cyclicallyMonotone_of_supergradient (u := u) fun x _ y hy z hz => by
    have := hz y hy
    linarith

/-- Rockafellar's characterisation (p. 13) on a convex set: a correspondence with nonempty values is
cyclically monotone iff its values are supergradients of one concave function. -/
theorem claim_1_4_rockafellar {ρ : (κ → ℝ) → Set (κ → ℝ)} (hX : X.Nonempty) (hconv : Convex ℝ X)
    (hne : ∀ x ∈ X, (ρ x).Nonempty) : CyclicallyMonotone X ρ ↔
      ∃ u : (κ → ℝ) → ℝ, ConcaveOn ℝ X u ∧ ∀ x ∈ X, ρ x ⊆ superdifferential X u x := by
  refine ((corollary_1_10 hX hconv (Or.inl hne)).out 1 2 rfl rfl).trans ?_
  refine exists_congr fun u => and_congr_right fun _ => ⟨fun h x hx z hz y hy => ?_,
    fun h x hx y hy z hz => ?_⟩
  · have := h x hx y hy z hz
    linarith
  · have := h x hx hz y hy
    linarith

/-- A function on a convex set with a supergradient at every point is concave. -/
theorem concaveOn_of_supergradients (hX : Convex ℝ X)
    (h : ∀ x ∈ X, ∃ p, IsSupergradient X u x p) : ConcaveOn ℝ X u := by
  refine ⟨hX, fun x hx y hy a b ha hb hab => ?_⟩
  obtain ⟨p, hp⟩ := h _ (hX hx hy ha hb hab)
  have h1 := mul_le_mul_of_nonneg_left (hp x hx) ha
  have h2 := mul_le_mul_of_nonneg_left (hp y hy) hb
  simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul] at h1 h2 ⊢
  generalize u (a • x + b • y) = w at h1 h2 ⊢
  generalize p ⬝ᵥ x = s at h1 h2
  generalize p ⬝ᵥ y = t at h1 h2
  obtain rfl : b = 1 - a := by linarith
  linarith

/-- On an open convex set, concavity is the same as having a supergradient at every point. -/
theorem concaveOn_iff_supergradients (hX : Convex ℝ X) (ho : IsOpen X) :
    ConcaveOn ℝ X u ↔ ∀ x ∈ X, ∃ p, IsSupergradient X u x p :=
  ⟨fun hu x hx => proposition_1_11 hu (by rwa [ho.interior_eq]), concaveOn_of_supergradients hX⟩

/-- Supergradients of a weakly increasing function on an upward closed set are nonnegative. -/
theorem supergradient_nonneg (hX : IsUpperSet X) {x p : κ → ℝ} (hx : x ∈ X)
    (hu : ∀ y ∈ X, x ≤ y → u x ≤ u y) (hp : IsSupergradient X u x p) (i : κ) : 0 ≤ p i := by
  classical
  have hle : x ≤ x + Pi.single i 1 := le_add_of_nonneg_right (Pi.single_nonneg.2 zero_le_one)
  have h1 := hu _ (hX hle hx) hle
  have h2 := hp _ (hX hle hx)
  simp only [add_sub_cancel_left, dotProduct_single, mul_one] at h2
  linarith

/-- Supergradients of a strictly increasing function on an upward closed set are positive. -/
theorem supergradient_pos (hX : IsUpperSet X) {x p : κ → ℝ} (hx : x ∈ X)
    (hu : ∀ y ∈ X, x < y → u x < u y) (hp : IsSupergradient X u x p) (i : κ) : 0 < p i := by
  classical
  have hlt : x < x + Pi.single i 1 := lt_add_of_pos_right _ (Pi.single_pos.2 zero_lt_one)
  have h1 := hu _ (hX hlt.le hx) hlt
  have h2 := hp _ (hX hlt.le hx)
  simp only [add_sub_cancel_left, dotProduct_single, mul_one] at h2
  linarith

end CE.Foundations

set_option linter.style.longLine false
#print axioms CE.Foundations.StrictPart
#print axioms CE.Foundations.IndiffPart
#print axioms CE.Foundations.Unordered
#print axioms CE.Foundations.IsExtension
#print axioms CE.Foundations.IsStrictExtension
#print axioms CE.Foundations.CompleteRel
#print axioms CE.Foundations.TransitiveRel
#print axioms CE.Foundations.Quasitransitive
#print axioms CE.Foundations.ReflexiveRel
#print axioms CE.Foundations.IrreflexiveRel
#print axioms CE.Foundations.SymmetricRel
#print axioms CE.Foundations.AntisymmetricRel
#print axioms CE.Foundations.AsymmetricRel
#print axioms CE.Foundations.IsPreference
#print axioms CE.Foundations.IsPreference.mk
#print axioms CE.Foundations.IsPreference.complete
#print axioms CE.Foundations.IsPreference.trans
#print axioms CE.Foundations.IsStrictPreference
#print axioms CE.Foundations.IsStrictPreference.mk
#print axioms CE.Foundations.IsStrictPreference.complete
#print axioms CE.Foundations.IsStrictPreference.trans
#print axioms CE.Foundations.IsStrictPreference.antisymm
#print axioms CE.Foundations.IsEquivalenceRel
#print axioms CE.Foundations.IsEquivalenceRel.mk
#print axioms CE.Foundations.IsEquivalenceRel.refl
#print axioms CE.Foundations.IsEquivalenceRel.symm
#print axioms CE.Foundations.IsEquivalenceRel.trans
#print axioms CE.Foundations.IsPartialOrderRel
#print axioms CE.Foundations.IsPartialOrderRel.mk
#print axioms CE.Foundations.IsPartialOrderRel.refl
#print axioms CE.Foundations.IsPartialOrderRel.trans
#print axioms CE.Foundations.IsPartialOrderRel.antisymm
#print axioms CE.Foundations.StrictPart.weak
#print axioms CE.Foundations.claim_1_1_complete_iff_not_unordered
#print axioms CE.Foundations.claim_1_1_complete_reflexive
#print axioms CE.Foundations.strictPart_asymm
#print axioms CE.Foundations.strictPart_irrefl
#print axioms CE.Foundations.CompleteRel.strictPart_iff
#print axioms CE.Foundations.CompleteRel.not_strictPart_iff
#print axioms CE.Foundations.TransitiveRel.weak_strict
#print axioms CE.Foundations.TransitiveRel.strict_weak
#print axioms CE.Foundations.TransitiveRel.quasitransitive
#print axioms CE.Foundations.IsPreference.refl
#print axioms CE.Foundations.claim_1_2_strictPart
#print axioms CE.Foundations.claim_1_2_indiffPart
#print axioms CE.Foundations.claim_1_2_strictPreference_iff
#print axioms CE.Foundations.IsStrictPreference.strict_of_ne
#print axioms CE.Foundations.IsStrictPreference.isPreference
#print axioms CE.Foundations.IsStrictPreference.isPartialOrderRel
#print axioms CE.Foundations.isExtension_of_antisymm
#print axioms CE.Foundations.isStrictExtension_of_complete
#print axioms CE.Foundations.isPartialOrderRel_ge
#print axioms CE.Foundations.claim_1_1_ge_linear
#print axioms CE.Foundations.strictPart_ge
#print axioms CE.Foundations.isPreference_true
#print axioms CE.Foundations.claim_1_2_preference_not_strict
#print axioms CE.Foundations.zorn_lemma
#print axioms CE.Foundations.claim_1_1_real_gt_iff
#print axioms CE.Foundations.claim_1_1_gt_iff
#print axioms CE.Foundations.gt_of_strongLT
#print axioms CE.Foundations.claim_1_1_gt_not_strongLT
#print axioms CE.Foundations.claim_1_1_euclidean_partialOrder
#print axioms CE.Foundations.claim_1_1_euclidean_not_complete
#print axioms CE.Foundations.claim_1_1_euclidean_lattice
#print axioms CE.Foundations.IsOrderPair
#print axioms CE.Foundations.OrderPairExtends
#print axioms CE.Foundations.IsCycle
#print axioms CE.Foundations.AcyclicPair
#print axioms CE.Foundations.AcyclicRel
#print axioms CE.Foundations.QuasiAcyclicPair
#print axioms CE.Foundations.AsymmetricPair
#print axioms CE.Foundations.AddPair
#print axioms CE.Foundations.claim_1_3_strictPart_isOrderPair
#print axioms CE.Foundations.claim_1_3_extension_iff
#print axioms CE.Foundations.claim_1_3_extension_printed_false
#print axioms CE.Foundations.OrderPairExtends.trans
#print axioms CE.Foundations.reflTransGen_iff_seq
#print axioms CE.Foundations.claim_1_3_transGen_iff_seq
#print axioms CE.Foundations.claim_1_3_transGen_eq_inter
#print axioms CE.Foundations.claim_1_3_transGen_transitive
#print axioms CE.Foundations.claim_1_3_transClosure_printed_false
#print axioms CE.Foundations.claim_1_3_acyclic_iff_no_cycle
#print axioms CE.Foundations.claim_1_3_acyclic_iff_transGen
#print axioms CE.Foundations.claim_1_3_acyclic_transGen_iff
#print axioms CE.Foundations.AcyclicPair.of_extends
#print axioms CE.Foundations.reflTransGen_eq_of_refl_trans
#print axioms CE.Foundations.TransitiveRel.acyclicPair
#print axioms CE.Foundations.claim_1_3_complete_transitive_iff
#print axioms CE.Foundations.claim_1_3_complete_preference_iff
#print axioms CE.Foundations.AcyclicPair.quasiAcyclicPair
#print axioms CE.Foundations.QuasiAcyclicPair.asymmetricPair
#print axioms CE.Foundations.observation_1_2
#print axioms CE.Foundations.observation_1_2_reflexive
#print axioms CE.Foundations.reflTransGen_addPair
#print axioms CE.Foundations.AcyclicPair.addPair
#print axioms CE.Foundations.lemma_1_3
#print axioms CE.Foundations.AcyclicPair.not_both_of_antisymm
#print axioms CE.Foundations.claim_1_3_antisymmetric_cases
#print axioms CE.Foundations.theorem_1_4
#print axioms CE.Foundations.theorem_1_5
#print axioms CE.Foundations.theorem_1_5_needs_order_pair
#print axioms CE.Foundations.exists_preference_extension
#print axioms CE.Foundations.exists_strictPreference_of_acyclicRel
#print axioms CE.Foundations.corollary_1_6
#print axioms CE.Foundations.claim_1_3_quasiAcyclic_iff_no_seq
#print axioms CE.Foundations.lemma_1_7
#print axioms CE.Foundations.lemma_1_7_printed_false
#print axioms CE.Foundations.lemma_1_8
#print axioms CE.Foundations.claim_1_3_asymmetric_no_short_cycle
#print axioms CE.Foundations.claim_1_3_asymmetric_with_cycle
#print axioms CE.Foundations.claim_1_3_quasiAcyclic_not_acyclic
#print axioms CE.Foundations.claim_1_3_acyclic_instance
#print axioms CE.Foundations.Represents
#print axioms CE.Foundations.UpperContour
#print axioms CE.Foundations.StrictUpperContour
#print axioms CE.Foundations.LowerContour
#print axioms CE.Foundations.represents_self
#print axioms CE.Foundations.Represents.isPreference
#print axioms CE.Foundations.Represents.strict_iff
#print axioms CE.Foundations.Represents.indiff_iff
#print axioms CE.Foundations.represents_iff_of_complete
#print axioms CE.Foundations.OrderDense
#print axioms CE.Foundations.theorem_1_1
#print axioms CE.Foundations.theorem_1_1_countable
#print axioms CE.Foundations.acyclicPair_iff_exists_utility
#print axioms CE.Foundations.ContinuousPref
#print axioms CE.Foundations.LocallyNonsatiated
#print axioms CE.Foundations.MonotonicPref
#print axioms CE.Foundations.StrictlyMonotonicPref
#print axioms CE.Foundations.ConvexPref
#print axioms CE.Foundations.StrictlyConvexPref
#print axioms CE.Foundations.claim_1_2_locallyNonsatiated_euclidean
#print axioms CE.Foundations.claim_1_2_convex_iff_upperContour
#print axioms CE.Foundations.StrictlyConvexPref.convexPref
#print axioms CE.Foundations.StrictlyMonotonicPref.monotonicPref
#print axioms CE.Foundations.MonotonicPref.locallyNonsatiated
#print axioms CE.Foundations.StrictQuasiconcaveOn
#print axioms CE.Foundations.claim_1_2_utility_locallyNonsatiated
#print axioms CE.Foundations.claim_1_2_utility_monotonic
#print axioms CE.Foundations.claim_1_2_utility_strictlyMonotonic
#print axioms CE.Foundations.claim_1_2_utility_quasiconcave
#print axioms CE.Foundations.claim_1_2_utility_strictQuasiconcave
#print axioms CE.Foundations.convexPref_of_concaveOn
#print axioms CE.Foundations.strictlyConvexPref_of_strictConcaveOn
#print axioms CE.Foundations.claim_1_2_utility_continuous
#print axioms CE.Foundations.claim_1_2_properties_instance
#print axioms CE.Foundations.farkas_functional_fin
#print axioms CE.Foundations.farkas_functional
#print axioms CE.Foundations.motzkin_functional_strict_weak
#print axioms CE.Foundations.motzkin_functional_exclusive
#print axioms CE.Foundations.motzkin_functional
#print axioms CE.Foundations.motzkin_functional_affine
#print axioms CE.Foundations.rowFunctional
#print axioms CE.Foundations.rowFunctional_apply
#print axioms CE.Foundations.sum_mul_dotProduct
#print axioms CE.Foundations.combination_eq_zero_iff
#print axioms CE.Foundations.motzkin_alternative
#print axioms CE.Foundations.motzkin_affine
#print axioms CE.Foundations.motzkin_strict_weak
#print axioms CE.Foundations.motzkin_marked
#print axioms CE.Foundations.motzkin_nonneg
#print axioms CE.Foundations.lemma_1_12
#print axioms CE.Foundations.lemma_1_14_field
#print axioms CE.Foundations.lemma_1_14
#print axioms CE.Foundations.farkas_rows
#print axioms CE.Foundations.farkas_equations
#print axioms CE.Foundations.gordan_alternative
#print axioms CE.Foundations.stiemke_alternative
#print axioms CE.Foundations.motzkin_instance
#print axioms CE.Foundations.exists_int_scaling
#print axioms CE.Foundations.exists_int_certificate
#print axioms CE.Foundations.cast_dotProduct
#print axioms CE.Foundations.integer_alternative
#print axioms CE.Foundations.integer_affine
#print axioms CE.Foundations.rational_solution_iff
#print axioms CE.Foundations.rational_solution_affine_iff
#print axioms CE.Foundations.integer_solution_iff
#print axioms CE.Foundations.integer_marked
#print axioms CE.Foundations.lemma_1_13
#print axioms CE.Foundations.claim_1_5_rational_iff_integer
#print axioms CE.Foundations.integer_marked_instance
#print axioms CE.Foundations.CyclicallyMonotone
#print axioms CE.Foundations.MonotoneCorrespondence
#print axioms CE.Foundations.affineValues
#print axioms CE.Foundations.pathValues
#print axioms CE.Foundations.zero_mem_pathValues
#print axioms CE.Foundations.pathValues_snoc
#print axioms CE.Foundations.pathValues_cases
#print axioms CE.Foundations.CyclicallyMonotone.closed_path
#print axioms CE.Foundations.CyclicallyMonotone.path_lower
#print axioms CE.Foundations.exists_potential_of_bddBelow
#print axioms CE.Foundations.supergradient_of_isGLB
#print axioms CE.Foundations.cyclicallyMonotone_of_supergradient
#print axioms CE.Foundations.CyclicallyMonotone.exists_potential
#print axioms CE.Foundations.theorem_1_9_finite_values
#print axioms CE.Foundations.theorem_1_9
#print axioms CE.Foundations.concaveOn_of_isGLB
#print axioms CE.Foundations.corollary_1_10
#print axioms CE.Foundations.cyclicallyMonotone_domain_iff
#print axioms CE.Foundations.claim_1_4_cyclicallyMonotone_monotone
#print axioms CE.Foundations.claim_1_4_monotone_decreasing
#print axioms CE.Foundations.cyclicallyMonotone_iff_perm
#print axioms CE.Foundations.claim_1_4_one_dimension
#print axioms CE.Foundations.claim_1_4_extended_real
#print axioms CE.Foundations.claim_1_4_hypotheses_needed
#print axioms CE.Foundations.theorem_1_9_instance
#print axioms CE.Foundations.CyclicallyMonotoneOfOrder
#print axioms CE.Foundations.cyclicallyMonotone_iff_order
#print axioms CE.Foundations.CyclicallyMonotoneOfOrder.mono
#print axioms CE.Foundations.planeRotation
#print axioms CE.Foundations.chain_step
#print axioms CE.Foundations.chain_lower
#print axioms CE.Foundations.antiperiodic_inequality
#print axioms CE.Foundations.claim_1_6_asplund
#print axioms CE.Foundations.claim_1_6_asplund_printed_false
#print axioms CE.Foundations.claim_1_6_no_fixed_order
#print axioms CE.Foundations.IsSupergradient
#print axioms CE.Foundations.superdifferential
#print axioms CE.Foundations.linear_eq_dotProduct
#print axioms CE.Foundations.proposition_1_11
#print axioms CE.Foundations.superdifferential_nonempty
#print axioms CE.Foundations.supergradient_eq_gradient
#print axioms CE.Foundations.claim_1_4_superdifferential_differentiable
#print axioms CE.Foundations.claim_1_4_superdifferential_boundary
#print axioms CE.Foundations.claim_1_4_superdifferential_cyclicallyMonotone
#print axioms CE.Foundations.claim_1_4_rockafellar
#print axioms CE.Foundations.concaveOn_of_supergradients
#print axioms CE.Foundations.concaveOn_iff_supergradients
#print axioms CE.Foundations.supergradient_nonneg
#print axioms CE.Foundations.supergradient_pos
