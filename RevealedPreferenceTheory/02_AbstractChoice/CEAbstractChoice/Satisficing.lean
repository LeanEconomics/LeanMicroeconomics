/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEAbstractChoice.MaximalQuasitransitive

/-!
# Satisficing

Chambers and Echenique, *Revealed Preference Theory*, Section 2.2, pp. 23-24: satisficing
rationalization, Theorems 2.16 and 2.17, the weakened weak axiom, and the example that Theorem 2.9
has no counterpart. The set of alternatives and the family of budgets are arbitrary.

The last claim of p. 24, that no transitive relation satisficing rationalizes the example, is false:
equality does. It holds for complete transitive relations, that is, for preference relations.
-/

namespace CE.AbstractChoice

open CE.Foundations Relation

variable {X : Type*} {c : ChoiceFunction X} {R : X → X → Prop}

/-- `R` **satisficing rationalizes** `c` (p. 23): with a chosen element, every element of the budget
that is at least as good is chosen too. -/
def ChoiceFunction.SatisficingRationalizes (R : X → X → Prop) (c : ChoiceFunction X) : Prop :=
  ∀ B ∈ c.budgets, ∀ x ∈ B, ∀ y ∈ B, x ∈ c.choice B → R y x → y ∈ c.choice B

/-- The **weakened weak axiom of revealed preference** (p. 24): `≻ᶜ` is asymmetric. -/
def ChoiceFunction.WeakenedWeakAxiom (c : ChoiceFunction X) : Prop :=
  AsymmetricRel c.StrictlyRevealed

/-- `R` satisficing rationalizes `c` iff it never reverses a comparison `x ≻ᶜ y`. -/
theorem satisficing_iff_not_reversed : c.SatisficingRationalizes R ↔
    ∀ x y, c.StrictlyRevealed x y → ¬ R y x := by
  constructor
  · rintro h x y ⟨B, hB, hx, hy, hc, hn⟩ hyx
    exact hn (h B hB x hx y hy hc hyx)
  · intro h B hB x hx y hy hc hyx
    by_contra hn
    exact h x y ⟨B, hB, hx, hy, hc, hn⟩ hyx

/-- For complete relations, satisficing rationalization is the extension problem in which only
`≻ᶜ ⊆ ≻` is required (p. 23). -/
theorem claim_2_2_satisficing_iff_extends (hR : CompleteRel R) : c.SatisficingRationalizes R ↔
    ∀ x y, c.StrictlyRevealed x y → StrictPart R x y := by
  rw [satisficing_iff_not_reversed]
  exact forall_congr' fun x => forall_congr' fun y => imp_congr_right fun _ =>
    hR.strictPart_iff.symm

/-- Without completeness the notion is empty: equality, a partial order, satisficing rationalizes
every choice function. -/
theorem claim_2_2_equality_satisficing (c : ChoiceFunction X) :
    c.SatisficingRationalizes fun x y => x = y := by
  rintro B _ x _ y _ hx rfl
  exact hx

/-- A relation that strongly rationalizes `c` and is transitive also satisficing rationalizes it. -/
theorem claim_2_2_strong_satisficing (hR : TransitiveRel R) (h : c.StronglyRationalizes R) :
    c.SatisficingRationalizes R := by
  intro B hB x _ y hy hx hyx
  rw [h B hB] at hx ⊢
  exact ⟨hy, fun z hz => hR y x z hyx (hx.2 z hz)⟩

/-- **Theorem 2.16** (Chambers-Echenique, p. 23): satisficing rationalizability by (I) a strict
preference relation, (II) a preference relation, and (III) acyclicity of `≻ᶜ` are equivalent. -/
theorem theorem_2_16 (c : ChoiceFunction X) :
    List.TFAE [∃ R, IsStrictPreference R ∧ c.SatisficingRationalizes R,
      ∃ R, IsPreference R ∧ c.SatisficingRationalizes R,
      AcyclicRel c.StrictlyRevealed] := by
  tfae_have 1 → 2 := fun ⟨R, hR, h⟩ => ⟨R, hR.isPreference, h⟩
  tfae_have 2 → 3 := by
    rintro ⟨R, hR, h⟩
    have he := (claim_2_2_satisficing_iff_extends hR.complete).1 h
    exact AcyclicPair.of_extends (quasitransitive_acyclicRel hR.trans.quasitransitive) ⟨he, he⟩
  tfae_have 3 → 1 := by
    intro h
    obtain ⟨R, hR, he⟩ := exists_strictPreference_of_acyclicRel h
    exact ⟨R, hR, (claim_2_2_satisficing_iff_extends hR.complete).2 he⟩
  tfae_finish

/-- Theorem 2.16, equivalence of (II) and (III). -/
theorem theorem_2_16_preference_iff (c : ChoiceFunction X) :
    (∃ R, IsPreference R ∧ c.SatisficingRationalizes R) ↔ AcyclicRel c.StrictlyRevealed :=
  (theorem_2_16 c).out 2 3

/-- **Theorem 2.17** (Chambers-Echenique, p. 24): a complete relation satisficing rationalizes `c`
iff the weakened weak axiom holds. -/
theorem theorem_2_17 (c : ChoiceFunction X) :
    (∃ R, CompleteRel R ∧ c.SatisficingRationalizes R) ↔ c.WeakenedWeakAxiom := by
  constructor
  · rintro ⟨R, hR, h⟩ x y hxy hyx
    have he := (claim_2_2_satisficing_iff_extends hR).1 h
    exact strictPart_asymm _ _ (he x y hxy) (he y x hyx)
  · intro h
    refine ⟨fun x y => ¬ c.StrictlyRevealed y x, fun x y => ?_,
      satisficing_iff_not_reversed.2 fun x y hxy hn => hn hxy⟩
    by_cases hxy : c.StrictlyRevealed y x
    · exact Or.inr (h y x hxy)
    · exact Or.inl hxy

/-- The parallel of Theorems 2.6 and 2.16, and of 2.8 and 2.17 (p. 24): the axioms for satisficing
are implied by those for strong rationalization. -/
theorem claim_2_2_axioms_weaker : (c.Congruent → AcyclicRel c.StrictlyRevealed) ∧
    (c.WeakAxiom → c.WeakenedWeakAxiom) :=
  ⟨fun h => AcyclicPair.of_extends h ⟨c.revealed_isOrderPair, fun _ _ => id⟩,
    fun h x y hxy hyx => h x y (c.revealed_isOrderPair x y hxy) hyx⟩

/-- The implications are strict: in Example 2.15 `≻ᶜ` is acyclic, so that a preference relation
satisficing rationalizes the choice function, but the weak axiom fails. -/
theorem claim_2_2_axioms_strictly_weaker : ∃ c : ChoiceFunction (Fin 3),
    AcyclicRel c.StrictlyRevealed ∧ c.WeakenedWeakAxiom ∧ ¬ c.WeakAxiom ∧ ¬ c.Congruent := by
  have hw : ¬ (ofTable _ exampleTable215_valid).WeakAxiom := by
    rw [ofTable_weakAxiom]
    decide
  have hR : IsPreference fun a b : Fin 3 => a ≤ b := ⟨le_total, fun _ _ _ => le_trans⟩
  have hs : (ofTable _ exampleTable215_valid).SatisficingRationalizes fun a b => a ≤ b := by
    rw [satisficing_iff_not_reversed]
    simp only [ofTable_strictlyRevealed]
    decide
  exact ⟨_, (theorem_2_16_preference_iff _).1 ⟨_, hR, hs⟩,
    (theorem_2_17 _).1 ⟨_, hR.complete, hs⟩, hw, fun h => hw (claim_2_1_congruent_weakAxiom h)⟩

/-! ### No counterpart of Theorem 2.9 -/

/-- The example of p. 24; `x, y, z` are `0, 1, 2`. -/
abbrev satisficingTable : List (Row (Fin 3)) :=
  [⟨{0}, {0}⟩, ⟨{1}, {1}⟩, ⟨{2}, {2}⟩, ⟨{0, 1}, {0}⟩, ⟨{1, 2}, {1}⟩, ⟨{0, 2}, {2}⟩,
    ⟨{0, 1, 2}, {0, 1, 2}⟩]

theorem satisficingTable_valid : ValidTable satisficingTable := by decide

/-- The example of p. 24, repaired: every nonempty set of three alternatives is a budget and the
weakened weak axiom holds, but no *preference* relation satisficing rationalizes the choice
function. Hence Theorem 2.9 has no counterpart for satisficing. -/
theorem claim_2_2_no_counterpart :
    (∀ B : Set (Fin 3), B.Nonempty → B ∈ (ofTable _ satisficingTable_valid).budgets) ∧
      (ofTable _ satisficingTable_valid).ContainsSmallSets ∧
      (ofTable _ satisficingTable_valid).WeakenedWeakAxiom ∧
      ¬ ∃ R, IsPreference R ∧ (ofTable _ satisficingTable_valid).SatisficingRationalizes R := by
  have hall := ofTable_all_budgets satisficingTable_valid (by decide)
  refine ⟨hall, fun B hB _ => hall B hB, ?_, fun h => ?_⟩
  · unfold ChoiceFunction.WeakenedWeakAxiom AsymmetricRel
    simp only [ofTable_strictlyRevealed]
    decide
  · refine (theorem_2_16_preference_iff _).1 h 0 2 ((ReflTransGen.single (b := 1) ?_).tail ?_) ?_
    all_goals
      rw [ofTable_strictlyRevealed]
      decide

/-- As printed (p. 24) the example claims that no transitive relation satisficing rationalizes the
choice function. This is false: equality is transitive, even a partial order, and does. -/
theorem claim_2_2_no_counterpart_printed_false :
    ∃ R : Fin 3 → Fin 3 → Prop, TransitiveRel R ∧ IsPartialOrderRel R ∧
      (ofTable _ satisficingTable_valid).SatisficingRationalizes R := by
  have ht : TransitiveRel fun x y : Fin 3 => x = y := fun _ _ _ => Eq.trans
  exact ⟨_, ht, ⟨fun _ => rfl, ht, fun _ _ hne h => absurd h hne⟩,
    claim_2_2_equality_satisficing _⟩

end CE.AbstractChoice
