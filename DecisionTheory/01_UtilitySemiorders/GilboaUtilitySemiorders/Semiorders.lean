/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ChoicePreferenceUtility.PartialPreference
import Mathlib.Logic.Relation

/-!
# Semi-orders and indirectly revealed preference

Gilboa, *Theory of Decision under Uncertainty* (draft of 22 July 2008), section 7.4.1, pp. 96-98.
A strict preference `P` with the absence of preference `I` is a semi-order when it satisfies
Luce's axioms L1-L3. This file has the definitions, the necessity of the axioms for a
representation with a constant just noticeable difference, the relations among L2, L3 and L4,
the examples that separate the axioms, and the weak order `Q` revealed indirectly by `P`.

The relation `I` is `Kreps.ChoicePreferenceUtility.IndifferenceFromStrict P`, and the
concatenation of relations is Mathlib's `Relation.Comp`.
-/

namespace Gilboa.UtilitySemiorders

open Kreps.ChoicePreferenceUtility

variable {X : Type*} {P : X → X → Prop}

/-- The absence of preference in either direction, `I = (P ∪ P⁻¹)ᶜ` (Gilboa, p. 96). -/
abbrev Indiff (P : X → X → Prop) : X → X → Prop := IndifferenceFromStrict P

/-- **Axiom L1** (Gilboa, p. 96): strict preference is irreflexive. -/
def AxiomL1 (P : X → X → Prop) : Prop := ∀ x, ¬ P x x

/-- **Axiom L2** (Gilboa, p. 97): `P I P ⊆ P`. -/
def AxiomL2 (P : X → X → Prop) : Prop :=
  ∀ x y, Relation.Comp (Relation.Comp P (Indiff P)) P x y → P x y

/-- **Axiom L3** (Gilboa, p. 97): `P P I ⊆ P`. -/
def AxiomL3 (P : X → X → Prop) : Prop :=
  ∀ x y, Relation.Comp (Relation.Comp P P) (Indiff P) x y → P x y

/-- **Condition L4** (Gilboa, p. 97): `I P P ⊆ P`. -/
def AxiomL4 (P : X → X → Prop) : Prop :=
  ∀ x y, Relation.Comp (Relation.Comp (Indiff P) P) P x y → P x y

/-- A **semi-order** (Gilboa, pp. 96-97): a relation satisfying L1, L2 and L3. -/
structure IsSemiorder (P : X → X → Prop) : Prop where
  l1 : AxiomL1 P
  l2 : AxiomL2 P
  l3 : AxiomL3 P

/-- An **interval relation** (Gilboa, p. 98): a relation satisfying L1 and L2. -/
structure IsIntervalOrder (P : X → X → Prop) : Prop where
  l1 : AxiomL1 P
  l2 : AxiomL2 P

/-- `u` represents `P` with the constant just noticeable difference `d`: strict preference means
that utility is larger by more than `d`. -/
def JndRepresents (u : X → ℝ) (d : ℝ) (P : X → X → Prop) : Prop :=
  ∀ x y, P x y ↔ d < u x - u y

/-- **Formula (13)** (Gilboa, p. 96): `u` L-represents `P`, that is, it represents `P` with the
just noticeable difference one. -/
def LRepresents (u : X → ℝ) (P : X → X → Prop) : Prop := ∀ x y, P x y ↔ 1 < u x - u y

/-- An L-representation is a representation with just noticeable difference one. -/
theorem lRepresents_iff_jnd (u : X → ℝ) (P : X → X → Prop) :
    LRepresents u P ↔ JndRepresents u 1 P := Iff.rfl

/-- An L-representation is the threshold model of Kreps, Problem 1.17. -/
theorem lRepresents_iff_threshold (u : X → ℝ) (P : X → X → Prop) :
    LRepresents u P ↔ ∀ x y, P x y ↔ ThresholdPreference u x y := by
  simp only [LRepresents, ThresholdPreference, lt_sub_iff_add_lt, add_comm]

/-- A positive just noticeable difference can be normalized to one (Gilboa, p. 98). -/
theorem claim_7_4_jnd_normalized {u : X → ℝ} {d : ℝ} (hd : 0 < d) :
    JndRepresents u d P ↔ LRepresents (fun x => u x / d) P := by
  have h : ∀ x y, 1 < u x / d - u y / d ↔ d < u x - u y := fun x y => by
    rw [← sub_div, one_lt_div hd]
  simp only [JndRepresents, LRepresents, h]

/-- L2 in terms of its four alternatives (Gilboa, p. 97). -/
theorem claim_7_4_L2_meaning (P : X → X → Prop) :
    AxiomL2 P ↔ ∀ x z w y, P x z → Indiff P z w → P w y → P x y :=
  ⟨fun h x z w y h1 h2 h3 => h x y ⟨w, ⟨z, h1, h2⟩, h3⟩,
    fun h x y ⟨w, ⟨z, h1, h2⟩, h3⟩ => h x z w y h1 h2 h3⟩

/-- L3 in terms of its four alternatives (Gilboa, p. 97). -/
theorem claim_7_4_L3_meaning (P : X → X → Prop) :
    AxiomL3 P ↔ ∀ x z w y, P x z → P z w → Indiff P w y → P x y :=
  ⟨fun h x z w y h1 h2 h3 => h x y ⟨w, ⟨z, h1, h2⟩, h3⟩,
    fun h x y ⟨w, ⟨z, h1, h2⟩, h3⟩ => h x z w y h1 h2 h3⟩

/-- L4 in terms of its four alternatives (Gilboa, p. 97). -/
theorem claim_7_4_L4_meaning (P : X → X → Prop) :
    AxiomL4 P ↔ ∀ x z w y, Indiff P x z → P z w → P w y → P x y :=
  ⟨fun h x z w y h1 h2 h3 => h x y ⟨w, ⟨z, h1, h2⟩, h3⟩,
    fun h x y ⟨w, ⟨z, h1, h2⟩, h3⟩ => h x z w y h1 h2 h3⟩

/-- `I` is reflexive when `P` is irreflexive (Gilboa, p. 97). -/
theorem claim_7_4_I_refl (h : AxiomL1 P) (x : X) : Indiff P x x := ⟨h x, h x⟩

/-- `I` is always symmetric. -/
theorem indiff_symm {x y : X} (h : Indiff P x y) : Indiff P y x := ⟨h.2, h.1⟩

/-- L2 implies transitivity of an irreflexive `P` (Gilboa, p. 97). -/
theorem claim_7_4_trans_of_L2 (h1 : AxiomL1 P) (h2 : AxiomL2 P) : TransitivePref P :=
  fun _ y _ hxy hyz => h2 _ _ ⟨y, ⟨y, hxy, claim_7_4_I_refl h1 y⟩, hyz⟩

/-- L3 implies transitivity of an irreflexive `P` (Gilboa, p. 97). -/
theorem claim_7_4_trans_of_L3 (h1 : AxiomL1 P) (h3 : AxiomL3 P) : TransitivePref P :=
  fun _ y z hxy hyz => h3 _ _ ⟨z, ⟨y, hxy, hyz⟩, claim_7_4_I_refl h1 z⟩

/-- L4 implies transitivity of an irreflexive `P`. -/
theorem trans_of_L4 (h1 : AxiomL1 P) (h4 : AxiomL4 P) : TransitivePref P :=
  fun x y _ hxy hyz => h4 _ _ ⟨y, ⟨x, claim_7_4_I_refl h1 x, hxy⟩, hyz⟩

/-- **L3 and L4 are equivalent** for every irreflexive relation. The book says that each follows
from the other together with L2 (Gilboa, pp. 97-98); L2 is not needed. -/
theorem claim_7_4_L3_iff_L4 (h1 : AxiomL1 P) : AxiomL3 P ↔ AxiomL4 P := by
  constructor
  · intro h3
    have ht := claim_7_4_trans_of_L3 h1 h3
    rintro x y ⟨w, ⟨z, hxz, hzw⟩, hwy⟩
    by_contra hxy
    by_cases hyx : P y x
    · exact hxz.2 (ht _ _ _ hzw (ht _ _ _ hwy hyx))
    · exact hxz.2 (h3 _ _ ⟨y, ⟨w, hzw, hwy⟩, hyx, hxy⟩)
  · intro h4
    have ht := trans_of_L4 h1 h4
    rintro x y ⟨w, ⟨z, hxz, hzw⟩, hwy⟩
    by_contra hxy
    by_cases hyx : P y x
    · exact hwy.2 (ht _ _ _ hyx (ht _ _ _ hxz hzw))
    · exact hwy.2 (h4 _ _ ⟨z, ⟨x, ⟨hyx, hxy⟩, hxz⟩, hzw⟩)

/-- The two implications as the book states them (Gilboa, pp. 97-98). -/
theorem claim_7_4_L4_redundant (h1 : AxiomL1 P) :
    (AxiomL2 P ∧ AxiomL3 P → AxiomL4 P) ∧ (AxiomL2 P ∧ AxiomL4 P → AxiomL3 P) :=
  ⟨fun h => (claim_7_4_L3_iff_L4 h1).mp h.2, fun h => (claim_7_4_L3_iff_L4 h1).mpr h.2⟩

/-- **Necessity of the axioms** (Gilboa, pp. 96-97), on any set: a relation represented with a
nonnegative constant just noticeable difference is a semi-order. -/
theorem semiorder_of_jnd {u : X → ℝ} {d : ℝ} (hd : 0 ≤ d) (hu : JndRepresents u d P) :
    IsSemiorder P := by
  have hI : ∀ {x y}, Indiff P x y → u x - u y ≤ d ∧ u y - u x ≤ d := fun h =>
    ⟨not_lt.mp fun h' => h.1 ((hu _ _).mpr h'), not_lt.mp fun h' => h.2 ((hu _ _).mpr h')⟩
  refine ⟨fun x h => ?_, ?_, ?_⟩
  · have := (hu x x).mp h
    linarith
  · rintro x y ⟨w, ⟨z, h1, h2⟩, h3⟩
    have h1 := (hu _ _).mp h1
    have h3 := (hu _ _).mp h3
    exact (hu _ _).mpr (by linarith [(hI h2).2])
  · rintro x y ⟨w, ⟨z, h1, h2⟩, h3⟩
    have h1 := (hu _ _).mp h1
    have h2 := (hu _ _).mp h2
    exact (hu _ _).mpr (by linarith [(hI h3).2])

/-- The axioms L1, L2 and L3 are necessary for an L-representation (Gilboa, pp. 96-97). The set
of alternatives need not be finite. -/
theorem claim_7_4_axioms_necessary {u : X → ℝ} (hu : LRepresents u P) :
    AxiomL1 P ∧ AxiomL2 P ∧ AxiomL3 P :=
  have h := semiorder_of_jnd zero_le_one hu
  ⟨h.l1, h.l2, h.l3⟩

/-- The threshold relation on the real line is a semi-order whose indifference is not transitive:
`0 I 1` and `1 I 2`, but `2 P 0`. -/
theorem claim_7_4_I_not_transitive :
    IsSemiorder (fun x y : ℝ => 1 < x - y) ∧
      ¬ TransitivePref (Indiff fun x y : ℝ => 1 < x - y) := by
  refine ⟨semiorder_of_jnd (u := id) zero_le_one fun _ _ => Iff.rfl, fun h => ?_⟩
  have := (h 0 1 2 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩).2
  norm_num at this

/-- **Pareto domination** in the plane (Gilboa, p. 97) is transitive but satisfies neither L2 nor
L3. In Mathlib's product order `y < x` says that `x` is at least as large in both coordinates and
differs from `y`. -/
theorem claim_7_4_pareto :
    AxiomL1 (fun x y : ℝ × ℝ => y < x) ∧ TransitivePref (fun x y : ℝ × ℝ => y < x) ∧
      ¬ AxiomL2 (fun x y : ℝ × ℝ => y < x) ∧ ¬ AxiomL3 (fun x y : ℝ × ℝ => y < x) := by
  refine ⟨fun x => lt_irrefl x, fun _ _ _ h1 h2 => h2.trans h1, fun h => ?_, fun h => ?_⟩
  · have := h (1, 0) (-1, 4) ⟨(-1, 5), ⟨(0, 0), ?_, ?_, ?_⟩, ?_⟩
    all_goals norm_num [Prod.lt_iff] at *
  · have := h (2, 0) (-1, 5) ⟨(0, 0), ⟨(1, 0), ?_, ?_⟩, ?_, ?_⟩
    all_goals norm_num [Prod.lt_iff] at *

/-- The same holds when domination is strict in both coordinates. -/
theorem claim_7_4_pareto_strict :
    TransitivePref (fun x y : ℝ × ℝ => y.1 < x.1 ∧ y.2 < x.2) ∧
      ¬ AxiomL2 (fun x y : ℝ × ℝ => y.1 < x.1 ∧ y.2 < x.2) ∧
      ¬ AxiomL3 (fun x y : ℝ × ℝ => y.1 < x.1 ∧ y.2 < x.2) := by
  refine ⟨fun _ _ _ h1 h2 => ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩, fun h => ?_, fun h => ?_⟩
  · have := h (1, 1) (-2, 4) ⟨(-1, 5), ⟨(0, 0), ?_, ?_, ?_⟩, ?_⟩
    all_goals norm_num at *
  · have := h (2, 2) (-1, 5) ⟨(0, 0), ⟨(1, 1), ?_, ?_⟩, ?_, ?_⟩
    all_goals norm_num at *

/-- L2 does not follow from L1 and L3: two unrelated pairs. -/
theorem claim_7_4_L2_independent :
    AxiomL1 TwoPlusTwo ∧ AxiomL3 TwoPlusTwo ∧ ¬ AxiomL2 TwoPlusTwo := by
  rw [claim_7_4_L2_meaning, claim_7_4_L3_meaning]
  unfold AxiomL1 Indiff IndifferenceFromStrict TwoPlusTwo
  refine ⟨by decide, ?_, fun h => ?_⟩
  · rintro _ _ w y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (h | h) <;> exact absurd h.1 (by decide)
  exact absurd (h 0 1 2 3) (by decide)

/-- The chain `2 P 1 P 0` with a fourth alternative unrelated to it. -/
def ThreePlusOne (x y : Fin 4) : Prop := y < x ∧ x ≠ 3

/-- L3 does not follow from L1 and L2: dropping it gives a strictly larger family, the interval
relations (Gilboa, p. 98). -/
theorem claim_7_4_L3_independent :
    IsIntervalOrder ThreePlusOne ∧ ¬ AxiomL3 ThreePlusOne := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold AxiomL1 ThreePlusOne
    decide
  · rw [claim_7_4_L2_meaning]
    unfold Indiff IndifferenceFromStrict ThreePlusOne
    decide
  · rw [claim_7_4_L3_meaning]
    unfold Indiff IndifferenceFromStrict ThreePlusOne
    exact fun h => absurd (h 2 1 0 3) (by decide)

/-- Every semi-order is an interval relation. -/
theorem IsSemiorder.toIntervalOrder (h : IsSemiorder P) : IsIntervalOrder P := ⟨h.l1, h.l2⟩

/-- **Indirectly revealed preference**, `Q = P I ∪ I P` (Gilboa, p. 98). -/
def IndirectPref (P : X → X → Prop) (x y : X) : Prop :=
  Relation.Comp P (Indiff P) x y ∨ Relation.Comp (Indiff P) P x y

/-- `Q` in terms of a third alternative (Gilboa, p. 98). -/
theorem claim_7_4_Q_meaning (P : X → X → Prop) (x y : X) :
    IndirectPref P x y ↔ ∃ z, (P x z ∧ Indiff P z y) ∨ (Indiff P x z ∧ P z y) := by
  unfold IndirectPref Relation.Comp
  rw [exists_or]

/-- Direct preference is contained in indirect preference. -/
theorem indirectPref_of_pref (h1 : AxiomL1 P) {x y : X} (h : P x y) : IndirectPref P x y :=
  Or.inl ⟨y, h, claim_7_4_I_refl h1 y⟩

/-- For an irreflexive and transitive `P`, indirect preference holds exactly when some third
alternative is strictly below `x` but not `y`, or strictly above `y` but not `x`. -/
theorem indirectPref_iff_trace (h1 : AxiomL1 P) (ht : TransitivePref P) (x y : X) :
    IndirectPref P x y ↔ (∃ z, P x z ∧ ¬ P y z) ∨ ∃ z, P z y ∧ ¬ P z x := by
  constructor
  · rintro (⟨z, h, hI⟩ | ⟨z, hI, h⟩)
    · exact Or.inl ⟨z, h, hI.2⟩
    · exact Or.inr ⟨z, h, hI.2⟩
  · rintro (⟨z, h, hn⟩ | ⟨z, h, hn⟩)
    · by_cases hzy : P z y
      · exact indirectPref_of_pref h1 (ht _ _ _ h hzy)
      · exact Or.inl ⟨z, h, hzy, hn⟩
    · by_cases hxz : P x z
      · exact indirectPref_of_pref h1 (ht _ _ _ hxz h)
      · exact Or.inr ⟨z, ⟨hxz, hn⟩, h⟩

/-- The absence of a reversed indirect preference compares the alternatives below and above: this
is the weak order associated with a semi-order. -/
theorem not_indirectPref_iff (h1 : AxiomL1 P) (ht : TransitivePref P) (x y : X) :
    WeakFromStrict (IndirectPref P) x y ↔ (∀ z, P y z → P x z) ∧ ∀ z, P z x → P z y := by
  unfold WeakFromStrict
  rw [indirectPref_iff_trace h1 ht]
  push Not
  rfl

/-- The sets of alternatives below two given ones are nested in an interval relation. -/
theorem IsIntervalOrder.nested (h : IsIntervalOrder P) {x y a b : X} (hxa : P x a)
    (hya : ¬ P y a) (hyb : P y b) : P x b := by
  have ht := claim_7_4_trans_of_L2 h.l1 h.l2
  by_cases hay : P a y
  · exact ht _ _ _ hxa (ht _ _ _ hay hyb)
  · exact h.l2 _ _ ⟨y, ⟨a, hxa, hay, hya⟩, hyb⟩

/-- Indirect preference is asymmetric for a semi-order. -/
theorem IsSemiorder.indirect_asymm (h : IsSemiorder P) : AsymmetricPref (IndirectPref P) := by
  have ht := claim_7_4_trans_of_L2 h.l1 h.l2
  have hi := h.toIntervalOrder
  have key : ∀ {x y a b : X}, P x a → ¬ P y a → P b x → P b y := by
    intro x y a b hxa hya hbx
    by_cases hay : P a y
    · exact ht _ _ _ hbx (ht _ _ _ hxa hay)
    · exact h.l3 _ _ ⟨a, ⟨x, hbx, hxa⟩, hay, hya⟩
  have key' : ∀ {x y a b : X}, P b y → ¬ P b x → P a x → P a y := by
    intro x y a b hby hbx hax
    by_cases hay : P a y
    · exact hay
    · exact absurd (hi.nested hby hay hax) hbx
  intro x y hxy hyx
  rw [indirectPref_iff_trace h.l1 ht] at hxy hyx
  rcases hxy with ⟨a, hxa, hya⟩ | ⟨a, hay, hax⟩ <;> rcases hyx with ⟨b, hyb, hxb⟩ | ⟨b, hbx, hby⟩
  · exact hxb (hi.nested hxa hya hyb)
  · exact hby (key hxa hya hbx)
  · exact hax (key hyb hxb hay)
  · exact hby (key' hay hax hbx)

/-- **`Q` is the strict part of a weak order** when `P` is a semi-order (Gilboa, p. 98). The weak
order is the denial of the reversed `Q`; it is complete and transitive, its strict part is `Q`,
and its indifference is the absence of `Q` in both directions. The set need not be finite. -/
theorem claim_7_4_Q_weak_order (h : IsSemiorder P) :
    Rational (WeakFromStrict (IndirectPref P)) ∧
      Strict (WeakFromStrict (IndirectPref P)) = IndirectPref P ∧
      Indifferent (WeakFromStrict (IndirectPref P)) = Indiff (IndirectPref P) := by
  have ht := claim_7_4_trans_of_L2 h.l1 h.l2
  refine proposition_1_10 h.indirect_asymm fun x y z hxy => ?_
  by_contra hno
  push Not at hno
  have h1 := (not_indirectPref_iff h.l1 ht y z).mp hno.1
  have h2 := (not_indirectPref_iff h.l1 ht z x).mp hno.2
  exact (not_indirectPref_iff h.l1 ht y x).mpr
    ⟨fun t hh => h1.1 t (h2.1 t hh), fun t hh => h2.2 t (h1.2 t hh)⟩ hxy

/-- Indirect preference can hold where direct preference is absent (Gilboa, p. 98): on the real
line with threshold one, `1 I 0`, but `1 P (-1/2)` and `(-1/2) I 0`, so that `1 Q 0`. -/
theorem claim_7_4_Q_example :
    Indiff (fun x y : ℝ => 1 < x - y) 1 0 ∧ IndirectPref (fun x y : ℝ => 1 < x - y) 1 0 :=
  ⟨⟨by norm_num, by norm_num⟩, Or.inl ⟨-1 / 2, by norm_num, by norm_num, by norm_num⟩⟩

/-- For an interval relation that is not a semi-order `Q` need not be asymmetric, so L3 cannot be
dropped from the claim on p. 98. -/
theorem claim_7_4_Q_needs_L3 :
    IsIntervalOrder ThreePlusOne ∧ IndirectPref ThreePlusOne 1 3 ∧
      IndirectPref ThreePlusOne 3 1 := by
  refine ⟨claim_7_4_L3_independent.1, Or.inl ⟨0, ?_, ?_⟩, Or.inr ⟨2, ?_, ?_⟩⟩ <;>
  · unfold ThreePlusOne
    try unfold Indiff IndifferenceFromStrict
    decide

end Gilboa.UtilitySemiorders
