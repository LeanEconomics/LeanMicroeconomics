/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CESocialChoice.TransitiveOrientation
import CESocialChoice.UnanimityRationalization

/-!
# Two agents and odd cycles of indifference

Chambers and Echenique, *Revealed Preference Theory*, §11.1, pp. 161-162: Theorem 11.4, due to
Ghouila-Houri and to Gilmore and Hoffman.

The book defines an odd `∼₀` cycle as `x₁, …, x_k` with `k` odd and `x_i ∼₀ x_{i+1}` modulo `k`,
vertices possibly repeated, and calls it triangulated when `x_i ∼₀ x_{i+2}` for some `i`. As `∼₀` is
reflexive, a cycle that turns back, `x_{i+2} = x_i`, counts as triangulated. With this definition
the condition of Theorem 11.4 is necessary (`theorem_11_4_necessity`) but not sufficient
(`theorem_11_4_printed_false`): the crown over three pairs, the standard partial order of dimension
three, satisfies it and needs three agents.

The theorem is true when consecutive members of a cycle are distinct and the chord joins distinct
alternatives (`theorem_11_4`). Repetitions, in particular turning back, must stay allowed. The set
of alternatives is arbitrary. For the sufficiency, which the book omits, see the module
`TransitiveOrientation`.
-/

namespace CE.SocialChoice

open CE.Foundations

variable {X : Type*}

/-- An odd `∼₀` cycle as defined on p. 161: indices are modulo `k`, repetitions are allowed. -/
def IsOddIndiffCycle (R : X → X → Prop) (k : ℕ) (x : ZMod k → X) : Prop :=
  Odd k ∧ ∀ i, IndiffPart R (x i) (x (i + 1))

/-- The cycle is triangulated as defined on p. 161. -/
def IsTriangulated (R : X → X → Prop) (k : ℕ) (x : ZMod k → X) : Prop :=
  ∃ i, IndiffPart R (x i) (x (i + 2))

/-- The cycle is triangulated by a chord with two different ends: the corrected definition. -/
def IsProperlyTriangulated (R : X → X → Prop) (k : ℕ) (x : ZMod k → X) : Prop :=
  ∃ i, x i ≠ x (i + 2) ∧ IndiffPart R (x i) (x (i + 2))

/-- The indifference graph: distinct alternatives joined when `x ∼₀ y`. -/
def indiffGraph (R : X → X → Prop) : SimpleGraph X where
  Adj x y := x ≠ y ∧ IndiffPart R x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem indiffGraph_adj {R : X → X → Prop} {x y : X} :
    (indiffGraph R).Adj x y ↔ x ≠ y ∧ IndiffPart R x y := Iff.rfl

/-- The condition of Theorem 11.3 says that the indifference graph has a transitive orientation. -/
theorem partialOrder_iff_orientation {R : X → X → Prop} (hR : CompleteRel R) :
    (∃ Q : X → X → Prop, IsPartialOrderRel Q ∧ ∀ x y, IndiffPart R x y ↔ Q x y ∨ Q y x) ↔
      ∃ F, IsTransitiveOrientation (indiffGraph R) F := by
  constructor
  · rintro ⟨Q, hQ, h⟩
    refine ⟨fun x y => x ≠ y ∧ Q x y, fun x y => ?_, fun x y h1 h2 =>
      hQ.antisymm x y h1.1 h1.2 h2.2, fun x y z h1 h2 => ⟨?_, hQ.trans _ _ _ h1.2 h2.2⟩⟩
    · rw [indiffGraph_adj, h, ne_comm (a := y)]
      tauto
    · rintro rfl
      exact hQ.antisymm x y h1.1 h1.2 h2.2
  · rintro ⟨F, hF⟩
    refine ⟨fun x y => x = y ∨ F x y, ⟨fun _ => Or.inl rfl, ?_, ?_⟩, fun x y => ?_⟩
    · rintro x y z (rfl | h1) (rfl | h2)
      · exact Or.inl rfl
      · exact Or.inr h2
      · exact Or.inr h1
      · exact Or.inr (hF.trans _ _ _ h1 h2)
    · rintro x y hne (h1 | h1) (h2 | h2)
      · exact hne h1
      · exact hne h1
      · exact hne h2.symm
      · exact hF.asymm _ _ h1 h2
    · rcases eq_or_ne x y with rfl | hne
      · have := claim_1_1_complete_reflexive hR x
        exact ⟨fun _ => Or.inl (Or.inl rfl), fun _ => ⟨this, this⟩⟩
      · have := hF.adj_iff x y
        rw [indiffGraph_adj, and_iff_right hne] at this
        rw [this]
        simp only [hne, hne.symm, false_or]

/-- **Theorem 11.4** (Ghouila-Houri; Gilmore and Hoffman; Chambers-Echenique, p. 161), corrected. A
complete relation, on any set, is unanimity rationalizable by two agents iff it is quasitransitive
and every odd `∼₀` cycle whose consecutive members are distinct has a chord `x_i ∼₀ x_{i+2}` with
`x_i ≠ x_{i+2}`. -/
theorem theorem_11_4 {R : X → X → Prop} (hR : CompleteRel R) :
    NUnanimityRationalizable 2 R ↔ Quasitransitive R ∧
      ∀ (k : ℕ) (x : ZMod k → X), IsOddIndiffCycle R k x → (∀ i, x i ≠ x (i + 1)) →
        IsProperlyTriangulated R k x := by
  rw [theorem_11_3 hR, partialOrder_iff_orientation hR, orientation_iff_oddCycles]
  refine and_congr_right fun _ => ⟨fun h k x hx hne => ?_, fun h k x hk hx => ?_⟩
  · exact h k x hx.1 fun i => ⟨hne i, hx.2 i⟩
  · exact h k x ⟨hk, fun i => (hx i).2⟩ fun i => (hx i).1

/-- Theorem 11.4, corrected, inspecting only cycles that use no ordered pair `(x_i, x_{i+1})` twice.
On a finite set these are finitely many (`edgeSimple_card_le`), so the condition can be checked in
finitely many steps. -/
theorem theorem_11_4_simple {R : X → X → Prop} (hR : CompleteRel R) :
    NUnanimityRationalizable 2 R ↔ Quasitransitive R ∧
      ∀ (k : ℕ) (x : ZMod k → X), IsOddIndiffCycle R k x → (∀ i, x i ≠ x (i + 1)) →
        EdgeSimple k x → IsProperlyTriangulated R k x := by
  rw [theorem_11_3 hR, partialOrder_iff_orientation hR, orientation_iff_oddCycles_simple]
  refine and_congr_right fun _ => ⟨fun h k x hx hne => ?_, fun h k x hk hx => ?_⟩
  · exact h k x hx.1 fun i => ⟨hne i, hx.2 i⟩
  · exact h k x ⟨hk, fun i => (hx i).2⟩ fun i => (hx i).1

/-- The half of **Theorem 11.4** that the book proves, p. 162, with the printed definitions: if two
agents rationalize `≽₀` then it is quasitransitive and every odd `∼₀` cycle is triangulated. -/
theorem theorem_11_4_necessity {R : X → X → Prop} (hR : CompleteRel R)
    (h : NUnanimityRationalizable 2 R) : Quasitransitive R ∧
      ∀ (k : ℕ) (x : ZMod k → X), IsOddIndiffCycle R k x → IsTriangulated R k x := by
  obtain ⟨hq, hc⟩ := (theorem_11_4 hR).1 h
  refine ⟨hq, fun k x hx => ?_⟩
  by_cases hne : ∀ i, x i ≠ x (i + 1)
  · obtain ⟨i, -, hi⟩ := hc k x hx hne
    exact ⟨i, hi⟩
  · push Not at hne
    obtain ⟨i, hi⟩ := hne
    refine ⟨i, ?_⟩
    have := hx.2 (i + 1)
    rwa [← hi, add_assoc, one_add_one_eq_two] at this

/-- In a crown every odd `∼₀` cycle is triangulated in the printed sense: otherwise ties within a
side and ties across the sides would alternate around a cycle of odd length. -/
theorem crownRel_isTriangulated {I : Type*} {k : ℕ} {x : ZMod k → I ⊕ I}
    (hx : IsOddIndiffCycle crownRel k x) : IsTriangulated crownRel k x := by
  by_contra hc
  have hside : ∀ i, (x i).isLeft ≠ (x (i + 2)).isLeft := by
    intro i h
    refine hc ⟨i, ?_⟩
    rcases hu : x i with a | a <;> rcases hv : x (i + 2) with b | b <;>
      simp only [hu, hv, Sum.isLeft_inl, Sum.isLeft_inr, Bool.true_eq_false,
        Bool.false_eq_true] at h
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
  refine orientation_no_odd_alternation (k := k)
    (f := fun n => (x (n : ZMod k)).isLeft = (x ((n : ZMod k) + 1)).isLeft) hx.1
    (fun n => ?_) (by simp)
  have h := hside n
  push_cast
  rw [add_assoc, one_add_one_eq_two]
  revert h
  cases (x (n : ZMod k)).isLeft <;> cases (x ((n : ZMod k) + 1)).isLeft <;>
    cases (x ((n : ZMod k) + 2)).isLeft <;> decide

/-- **Theorem 11.4 is false as printed**, p. 161. On six alternatives the crown over three pairs is
complete and quasitransitive, every odd `∼₀` cycle is triangulated in the sense of the book, and no
two agents rationalize it. (Some larger group does.) -/
theorem theorem_11_4_printed_false :
    ∃ R : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 → Prop, CompleteRel R ∧ Quasitransitive R ∧
      (∀ (k : ℕ) (x : ZMod k → Fin 3 ⊕ Fin 3), IsOddIndiffCycle R k x → IsTriangulated R k x) ∧
      ¬ NUnanimityRationalizable 2 R ∧ UnanimityRationalizable R :=
  ⟨crownRel, crownRel_complete, crownRel_quasitransitive, fun _ _ => crownRel_isTriangulated,
    claim_11_3_restriction.2, claim_11_3_restriction.1⟩

/-- An odd cycle in that crown that is not properly triangulated. It has nine steps and turns back
at both ends of each tie across the sides. -/
theorem crownRel_cycle_instance :
    ∃ x : ZMod 9 → Fin 3 ⊕ Fin 3, IsOddIndiffCycle crownRel 9 x ∧ (∀ i, x i ≠ x (i + 1)) ∧
      ¬ IsProperlyTriangulated crownRel 9 x := by
  let x : Fin 9 → Fin 3 ⊕ Fin 3 := ![Sum.inl 0, Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inr 1,
    Sum.inl 1, Sum.inl 2, Sum.inr 2, Sum.inl 2]
  have hdec : ∀ u v : Fin 3 ⊕ Fin 3, IndiffPart crownRel u v ↔
      (u.isLeft = v.isLeft ∨ Sum.elim id id u = Sum.elim id id v) := by
    rintro (i | i) (j | j)
    · simp [IndiffPart, crownRel]
    · simp [IndiffPart, crownRel]
    · simp [IndiffPart, crownRel, eq_comm]
    · simp [IndiffPart, crownRel]
  have h1 : ∀ i, (x i).isLeft = (x (i + 1)).isLeft ∨
      Sum.elim id id (x i) = Sum.elim id id (x (i + 1)) := by decide
  have h2 : ∀ i, x i ≠ x (i + 1) := by decide
  have h3 : ∀ i, x i ≠ x (i + 2) → ¬ ((x i).isLeft = (x (i + 2)).isLeft ∨
      Sum.elim id id (x i) = Sum.elim id id (x (i + 2))) := by decide
  exact ⟨x, ⟨by decide, fun i => (hdec _ _).2 (h1 i)⟩, h2,
    fun ⟨i, hi, hi'⟩ => h3 i hi ((hdec _ _).1 hi')⟩

/-- The distinctness of consecutive members cannot be dropped in the corrected statement: a constant
sequence is an odd `∼₀` cycle without a chord between distinct alternatives, for every complete
relation. -/
theorem theorem_11_4_needs_distinct {R : X → X → Prop} (hR : CompleteRel R) (a : X) :
    IsOddIndiffCycle R 3 (fun _ => a) ∧ ¬ IsProperlyTriangulated R 3 (fun _ => a) :=
  have h := claim_1_1_complete_reflexive hR a
  ⟨⟨by decide, fun _ => ⟨h, h⟩⟩, fun ⟨_, hi, _⟩ => hi rfl⟩

end CE.SocialChoice
