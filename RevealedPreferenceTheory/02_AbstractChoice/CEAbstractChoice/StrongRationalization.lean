/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEAbstractChoice.FiniteTables
import Mathlib.Data.List.TFAE
import Mathlib.Order.WellFounded
import Mathlib.Data.Fintype.EquivFin

/-!
# Strong rationalization

Chambers and Echenique, *Revealed Preference Theory*, introduction of Chapter 2 and Section 2.1,
pp. 15-19: Example 2.1, Proposition 2.2, the V-axiom, Theorems 2.3-2.6, Proposition 2.7, and the
remarks on the revealed preference pair.

The set of alternatives and the family of budgets are arbitrary. Budgets are finite only in
Proposition 2.7, where this is needed (`proposition_2_7_finite_needed`).
-/

namespace CE.AbstractChoice

open CE.Foundations Relation

variable {X : Type*} {c : ChoiceFunction X} {R : X → X → Prop}

/-! ### Weak rationalization without constraints, pp. 15-16 -/

/-- A **utility function weakly rationalizes** `c` (p. 16) when the relation it represents does. -/
def ChoiceFunction.UtilityWeaklyRationalizes (u : X → ℝ) (c : ChoiceFunction X) : Prop :=
  c.WeaklyRationalizes fun x y => u y ≤ u x

/-- Total indifference weakly rationalizes every choice function (p. 16). -/
theorem claim_2_0_indifference_weakly (c : ChoiceFunction X) :
    c.WeaklyRationalizes fun _ _ => True :=
  fun B hB _ hx => ⟨c.choice_subset B hB hx, fun _ _ => trivial⟩

/-- In terms of utility: a constant function weakly rationalizes every choice function. -/
theorem claim_2_0_constant_utility (c : ChoiceFunction X) (a : ℝ) :
    c.UtilityWeaklyRationalizes fun _ => a :=
  fun B hB _ hx => ⟨c.choice_subset B hB hx, fun _ _ => le_rfl⟩

/-- A strong rationalization is a weak one (pp. 15-16). -/
theorem ChoiceFunction.StronglyRationalizes.weakly (h : c.StronglyRationalizes R) :
    c.WeaklyRationalizes R := fun B hB => (h B hB).subset

/-! ### The revealed preference pair, p. 16 -/

/-- If a relation strongly rationalizes `c`, it contains the revealed preference relation. -/
theorem ChoiceFunction.StronglyRationalizes.of_revealed (h : c.StronglyRationalizes R) {x y : X}
    (hxy : c.Revealed x y) : R x y := by
  obtain ⟨B, hB, -, hy, hc⟩ := hxy
  rw [h B hB] at hc
  exact hc.2 y hy

/-- The strict part of the revealed preference relation is always contained in `≻ᶜ`. -/
theorem claim_2_1_strictPart_subset {x y : X} (h : StrictPart c.Revealed x y) :
    c.StrictlyRevealed x y := by
  obtain ⟨⟨B, hB, hx, hy, hc⟩, hn⟩ := h
  exact ⟨B, hB, hx, hy, hc, fun hy' => hn ⟨B, hB, hy, hx, hy'⟩⟩

/-- `≻ᶜ` is the strict part of `≽ᶜ` exactly when the weak axiom (p. 19) holds. -/
theorem claim_2_1_strictPart_iff_weakAxiom :
    (∀ x y, c.StrictlyRevealed x y ↔ StrictPart c.Revealed x y) ↔ c.WeakAxiom := by
  constructor
  · exact fun h x y hxy hyx => ((h y x).1 hyx).2 hxy
  · exact fun h x y => ⟨fun hxy => ⟨c.revealed_isOrderPair x y hxy, fun hyx => h y x hyx hxy⟩,
      claim_2_1_strictPart_subset⟩

/-- Two overlapping budgets with opposite choices between `0` and `1`. -/
abbrev conflictTable : List (Row (Fin 4)) :=
  [⟨{0, 1, 2}, {0}⟩, ⟨{0, 1, 3}, {1}⟩]

theorem conflictTable_valid : ValidTable conflictTable := by decide

/-- In general `≻ᶜ` is not asymmetric, and it is not the strict part of `≽ᶜ` (pp. 16, 17). -/
theorem claim_2_1_strict_not_asymmetric : ∃ c : ChoiceFunction (Fin 4),
    ¬ AsymmetricRel c.StrictlyRevealed ∧
      ∃ x y, c.StrictlyRevealed x y ∧ ¬ StrictPart c.Revealed x y := by
  refine ⟨ofTable _ conflictTable_valid, fun h => ?_, 0, 1, ?_, fun h => h.2 ?_⟩
  · refine h 0 1 ?_ ?_ <;> rw [ofTable_strictlyRevealed] <;> decide
  · rw [ofTable_strictlyRevealed]
    decide
  · rw [ofTable_revealed]
    decide

/-- Some choice functions are not strongly rationalizable (p. 16). -/
theorem claim_2_0_not_strongly_rationalizable :
    ∃ c : ChoiceFunction (Fin 3), ¬ c.StronglyRationalizable := by
  refine ⟨ofTable [⟨{0, 1}, {0}⟩, ⟨{0, 1, 2}, {0, 1}⟩] (by decide), ?_⟩
  rintro ⟨R, hR⟩
  have h1 : R 1 0 := hR.of_revealed ((ofTable_revealed _ _ _).2 (by decide))
  have h2 : R 1 1 := hR.of_revealed ((ofTable_revealed _ _ _).2 (by decide))
  rw [ofTable_stronglyRationalizes] at hR
  have := (hR ⟨{0, 1}, {0}⟩ (by simp) 1).2 ⟨by decide, by simp [h1, h2]⟩
  revert this
  decide

/-- Two restrictions on a revealed preference pair beyond `≻ᶜ ⊆ ≽ᶜ`: an element that is chosen is
related to itself, and a comparison that is not strict holds in both directions. -/
theorem claim_2_1_revealed_pair_restrictions {x y : X} (h : c.Revealed x y) :
    c.Revealed x x ∧ (c.StrictlyRevealed x y ∨ c.Revealed y x) := by
  obtain ⟨B, hB, hx, hy, hc⟩ := h
  refine ⟨⟨B, hB, hx, hx, hc⟩, ?_⟩
  by_cases hy' : y ∈ c.choice B
  · exact Or.inr ⟨B, hB, hy, hx, hy'⟩
  · exact Or.inl ⟨B, hB, hx, hy, hc, hy'⟩

/-- So not every order pair is the revealed preference pair of a choice function, not even every
reflexive one. (The book says on p. 16 that order pairs are meant to capture these pairs.) -/
theorem claim_2_1_orderPair_not_revealed : ∃ R P : Bool → Bool → Prop, IsOrderPair R P ∧
    ReflexiveRel R ∧ ¬ ∃ c : ChoiceFunction Bool, c.Revealed = R ∧ c.StrictlyRevealed = P := by
  refine ⟨fun x y => x = y ∨ x = true, fun _ _ => False, fun _ _ h => h.elim, fun _ => Or.inl rfl,
    ?_⟩
  rintro ⟨c, hR, hP⟩
  have h : c.Revealed true false := by rw [hR]; exact Or.inr rfl
  rcases (claim_2_1_revealed_pair_restrictions h).2 with h | h
  · rw [hP] at h
    exact h
  · rw [hR] at h
    revert h
    decide

/-! ### Example 2.1 -/

/-- The first choice function of Example 2.1; `x, y, z, w` are `0, 1, 2, 3`. -/
abbrev exampleTable21 : List (Row (Fin 4)) :=
  [⟨{0, 1, 2, 3}, {0, 1}⟩, ⟨{1, 2, 3}, {1, 2}⟩]

/-- The second choice function of Example 2.1. -/
abbrev exampleTable21' : List (Row (Fin 4)) :=
  [⟨{0, 1}, {0, 1}⟩, ⟨{1, 2}, {1}⟩, ⟨{0, 2}, {0}⟩, ⟨{0, 3}, {0}⟩, ⟨{1, 2, 3}, {1, 2}⟩]

theorem exampleTable21_valid : ValidTable exampleTable21 := by decide

theorem exampleTable21'_valid : ValidTable exampleTable21' := by decide

/-- The relation of Example 2.1: `x ∼ y`, `x ≻ z`, `y ∼ z`, and `x, y, z` above `w`. -/
abbrev exampleRel21 (a b : Fin 4) : Prop := ¬ (a = 2 ∧ b = 0) ∧ ¬ (a = 3 ∧ b ≠ 3)

/-- The relation of Example 2.1 ranks the alternatives as printed, and is reflexive, complete and
quasitransitive, but not transitive. -/
theorem example_2_1_relation :
    (IndiffPart exampleRel21 0 1 ∧ StrictPart exampleRel21 0 2 ∧ IndiffPart exampleRel21 1 2 ∧
      StrictPart exampleRel21 0 3 ∧ StrictPart exampleRel21 1 3 ∧ StrictPart exampleRel21 2 3) ∧
    ReflexiveRel exampleRel21 ∧ CompleteRel exampleRel21 ∧ Quasitransitive exampleRel21 ∧
      ¬ TransitiveRel exampleRel21 := by
  unfold ReflexiveRel CompleteRel Quasitransitive TransitiveRel IndiffPart StrictPart
  exact ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
    by decide, by decide, by decide, by decide⟩

/-- **Example 2.1** (Chambers-Echenique, p. 17), first part: the relation strongly rationalizes
the first choice function. -/
theorem example_2_1_first :
    (ofTable _ exampleTable21_valid).StronglyRationalizes exampleRel21 := by
  rw [ofTable_stronglyRationalizes]
  decide

/-- **Example 2.1**, second part: both choice functions have the same revealed preference pair. -/
theorem example_2_1_same_pair :
    (ofTable _ exampleTable21_valid).Revealed = (ofTable _ exampleTable21'_valid).Revealed ∧
      (ofTable _ exampleTable21_valid).StrictlyRevealed =
        (ofTable _ exampleTable21'_valid).StrictlyRevealed := by
  constructor <;> funext x y <;> apply propext
  · rw [ofTable_revealed, ofTable_revealed]
    revert x y
    decide
  · rw [ofTable_strictlyRevealed, ofTable_strictlyRevealed]
    revert x y
    decide

/-- **Example 2.1**, third part: no relation strongly rationalizes the second choice function. -/
theorem example_2_1_second : ¬ (ofTable _ exampleTable21'_valid).StronglyRationalizable := by
  rintro ⟨R, hR⟩
  have h1 : R 2 1 := hR.of_revealed ((ofTable_revealed _ _ _).2 (by decide))
  have h2 : R 2 2 := hR.of_revealed ((ofTable_revealed _ _ _).2 (by decide))
  rw [ofTable_stronglyRationalizes] at hR
  have := (hR ⟨{1, 2}, {1}⟩ (by simp) 2).2 ⟨by decide, by simp [h1, h2]⟩
  revert this
  decide

/-- The revealed preference pair does not contain all relevant information (p. 16): no property of
the pair alone characterizes strong rationalizability, nor strong rationalizability by a complete
and quasitransitive relation (compare the remark before Proposition 2.14, p. 22). -/
theorem claim_2_1_pair_not_sufficient :
    (¬ ∃ F : (Fin 4 → Fin 4 → Prop) → (Fin 4 → Fin 4 → Prop) → Prop, ∀ c : ChoiceFunction (Fin 4),
      c.StronglyRationalizable ↔ F c.Revealed c.StrictlyRevealed) ∧
    ¬ ∃ F : (Fin 4 → Fin 4 → Prop) → (Fin 4 → Fin 4 → Prop) → Prop, ∀ c : ChoiceFunction (Fin 4),
      (∃ R, CompleteRel R ∧ Quasitransitive R ∧ c.StronglyRationalizes R) ↔
        F c.Revealed c.StrictlyRevealed := by
  obtain ⟨-, -, hc, hq, -⟩ := example_2_1_relation
  constructor
  · rintro ⟨F, hF⟩
    have h := (hF _).1 ⟨_, example_2_1_first⟩
    rw [example_2_1_same_pair.1, example_2_1_same_pair.2] at h
    exact example_2_1_second ((hF _).2 h)
  · rintro ⟨F, hF⟩
    have h := (hF _).1 ⟨_, hc, hq, example_2_1_first⟩
    rw [example_2_1_same_pair.1, example_2_1_same_pair.2] at h
    obtain ⟨R, -, -, hR⟩ := (hF _).2 h
    exact example_2_1_second ⟨R, hR⟩

/-! ### Characterizations, pp. 17-18 -/

/-- **Proposition 2.2** (Chambers-Echenique, p. 17): `c` is strongly rationalizable iff its own
revealed preference relation strongly rationalizes it. -/
theorem proposition_2_2 (c : ChoiceFunction X) :
    c.StronglyRationalizable ↔ c.StronglyRationalizes c.Revealed := by
  refine ⟨?_, fun h => ⟨_, h⟩⟩
  rintro ⟨R, hR⟩ B hB
  ext x
  constructor
  · exact fun hx => ⟨c.choice_subset B hB hx, fun y hy => ⟨B, hB, c.choice_subset B hB hx, hy, hx⟩⟩
  · rintro ⟨hx, h⟩
    rw [hR B hB]
    exact ⟨hx, fun y hy => hR.of_revealed (h y hy)⟩

/-- The **V-axiom** (p. 17): an element of a budget that is revealed at least as good as every
element of the budget is chosen from it. -/
def ChoiceFunction.VAxiom (c : ChoiceFunction X) : Prop :=
  ∀ B ∈ c.budgets, ∀ x ∈ B, (∀ y ∈ B, c.Revealed x y) → x ∈ c.choice B

/-- **Theorem 2.3** (Chambers-Echenique, p. 17): strong rationalizability is the V-axiom. -/
theorem theorem_2_3 (c : ChoiceFunction X) : c.StronglyRationalizable ↔ c.VAxiom := by
  rw [proposition_2_2]
  constructor
  · intro h B hB x hx hxy
    rw [h B hB]
    exact ⟨hx, hxy⟩
  · intro h B hB
    ext x
    exact ⟨fun hx => ⟨c.choice_subset B hB hx,
      fun y hy => ⟨B, hB, c.choice_subset B hB hx, hy, hx⟩⟩, fun hx => h B hB x hx.1 hx.2⟩

/-- **Theorem 2.4** (Chambers-Echenique, p. 17): a relation that, with its strict part, extends the
revealed preference pair strongly rationalizes the choice function. -/
theorem theorem_2_4 (h : OrderPairExtends R (StrictPart R) c.Revealed c.StrictlyRevealed) :
    c.StronglyRationalizes R := by
  intro B hB
  ext x
  constructor
  · exact fun hx => ⟨c.choice_subset B hB hx,
      fun y hy => h.1 x y ⟨B, hB, c.choice_subset B hB hx, hy, hx⟩⟩
  · rintro ⟨hx, hxy⟩
    by_contra hn
    obtain ⟨y, hy⟩ := c.choice_nonempty B hB
    have hyB := c.choice_subset B hB hy
    exact (h.2 y x ⟨B, hB, hyB, hx, hy, hn⟩).2 (hxy y hyB)

/-- **Theorem 2.5** (Chambers-Echenique, p. 18): a preference relation strongly rationalizes `c`
iff, with its strict part, it extends the revealed preference pair. -/
theorem theorem_2_5 (hR : IsPreference R) : c.StronglyRationalizes R ↔
    OrderPairExtends R (StrictPart R) c.Revealed c.StrictlyRevealed := by
  refine ⟨fun h => ⟨fun x y => h.of_revealed, ?_⟩, theorem_2_4⟩
  rintro x y ⟨B, hB, hx, hy, hc, hn⟩
  rw [h B hB] at hc hn
  have : ∃ z ∈ B, ¬ R y z := by
    by_contra hall
    push Not at hall
    exact hn ⟨hy, hall⟩
  obtain ⟨z, hz, hyz⟩ := this
  exact hR.trans.weak_strict (hc.2 z hz) (hR.complete.strictPart_iff.2 hyz)

/-- Theorem 2.5 fails for relations that are not preferences, so Theorem 2.4 has no general
converse (p. 18): in Example 2.1 a complete and quasitransitive relation strongly rationalizes a
choice function without extending its revealed preference pair. -/
theorem claim_2_1_theorem_2_4_converse_false :
    ∃ (c : ChoiceFunction (Fin 4)) (R : Fin 4 → Fin 4 → Prop), CompleteRel R ∧ Quasitransitive R ∧
      c.StronglyRationalizes R ∧
        ¬ OrderPairExtends R (StrictPart R) c.Revealed c.StrictlyRevealed := by
  obtain ⟨⟨-, -, h12, -⟩, -, hc, hq, -⟩ := example_2_1_relation
  exact ⟨_, _, hc, hq, example_2_1_first, fun h =>
    (h.2 1 2 ((ofTable_strictlyRevealed _ _ _).2 (by decide))).2 h12.2⟩

/-- **Theorem 2.6** (Richter; Chambers-Echenique, p. 18): a choice function is strongly
rationalizable by a preference relation iff it is congruent. -/
theorem theorem_2_6 (c : ChoiceFunction X) :
    (∃ R, IsPreference R ∧ c.StronglyRationalizes R) ↔ c.Congruent := by
  unfold ChoiceFunction.Congruent
  rw [← theorem_1_5 c.revealed_isOrderPair]
  exact exists_congr fun R => and_congr_right fun hR => theorem_2_5 hR

/-! ### Undominated elements of finite sets -/

/-- For an acyclic relation, every element `y` of a finite set is reached from an element that
nothing in the set dominates. -/
theorem finite_exists_undominated {P : X → X → Prop} (hP : AcyclicRel P) {B : Set X}
    (hB : B.Finite) {y : X} (hy : y ∈ B) :
    ∃ x ∈ B, ReflTransGen P x y ∧ ∀ z ∈ B, ¬ P z x := by
  have := hB.to_subtype
  let r : B → B → Prop := fun a b => TransGen P a b
  have h1 : IsTrans B r := ⟨fun _ _ _ => TransGen.trans⟩
  have h2 : Std.Irrefl r := ⟨fun a h => by
    obtain ⟨b, hab, hba⟩ := TransGen.tail'_iff.1 h
    exact hP _ _ hab hba⟩
  have hw : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  obtain ⟨x, hx, hmin⟩ := hw.has_min {x : B | ReflTransGen P x y} ⟨⟨y, hy⟩, ReflTransGen.refl⟩
  exact ⟨x, x.2, hx, fun z hz hzx =>
    hmin ⟨z, hz⟩ (ReflTransGen.head hzx hx) (TransGen.single hzx)⟩

/-- Chains of a transitive relation. -/
theorem transitiveRel_of_transGen {P : X → X → Prop} (hP : TransitiveRel P) {x y : X}
    (h : TransGen P x y) : P x y := claim_1_3_transGen_eq_inter.1 h P hP fun _ _ => id

/-- The strict part of a quasitransitive relation is acyclic (p. 19). -/
theorem quasitransitive_acyclicRel (h : Quasitransitive R) : AcyclicRel (StrictPart R) := by
  intro x y hxy hyx
  rcases reflTransGen_iff_eq_or_transGen.1 hxy with rfl | hT
  · exact strictPart_irrefl _ hyx
  · exact strictPart_asymm _ _ (transitiveRel_of_transGen h hT) hyx

/-- For a quasitransitive relation, an element of a finite set is itself undominated or is strictly
below an undominated element. -/
theorem quasitransitive_exists_undominated (h : Quasitransitive R) {B : Set X} (hB : B.Finite)
    {y : X} (hy : y ∈ B) :
    ∃ x ∈ B, (x = y ∨ StrictPart R x y) ∧ ∀ z ∈ B, ¬ StrictPart R z x := by
  obtain ⟨x, hx, hxy, hz⟩ := finite_exists_undominated (quasitransitive_acyclicRel h) hB hy
  refine ⟨x, hx, ?_, hz⟩
  rcases reflTransGen_iff_eq_or_transGen.1 hxy with h' | hT
  · exact Or.inl h'.symm
  · exact Or.inr (transitiveRel_of_transGen h hT)

/-! ### Proposition 2.7 -/

/-- For single-valued choice, a revealed comparison is strict or trivial (p. 18). -/
theorem claim_2_1_singleValued_revealed (hs : c.SingleValued) (x y : X) :
    c.Revealed x y ↔ c.StrictlyRevealed x y ∨ (x = y ∧ ∃ B ∈ c.budgets, x ∈ c.choice B) := by
  constructor
  · rintro ⟨B, hB, hx, hy, hc⟩
    by_cases hxy : x = y
    · exact Or.inr ⟨hxy, B, hB, hc⟩
    · refine Or.inl ⟨B, hB, hx, hy, hc, fun hy' => hxy ?_⟩
      obtain ⟨z, hz⟩ := hs B hB
      rw [hz] at hc hy'
      exact hc.trans hy'.symm
  · rintro (h | ⟨rfl, B, hB, hc⟩)
    · exact c.revealed_isOrderPair x y h
    · exact ⟨B, hB, c.choice_subset B hB hc, c.choice_subset B hB hc, hc⟩

/-- The proof of Proposition 2.7 (pp. 18, 19) says that `≽ᶜ` is the union of `≻ᶜ` and equality when
choice is single-valued. This is false for an alternative that is never chosen. -/
theorem claim_2_1_singleValued_revealed_printed_false : ∃ c : ChoiceFunction (Fin 2),
    c.SingleValued ∧ ¬ ∀ x y, c.Revealed x y ↔ c.StrictlyRevealed x y ∨ x = y := by
  refine ⟨ofTable [⟨{0, 1}, {0}⟩] (by decide), ofTable_singleValued _ (by decide), fun h => ?_⟩
  have := (ofTable_revealed _ _ _).1 ((h 1 1).2 (Or.inr rfl))
  revert this
  decide

/-- If `≻ᶜ` is acyclic and choice is single-valued, a strict preference relation strongly
rationalizes `c`, whatever the size of the budgets. -/
theorem exists_strictPreference_of_acyclic (hs : c.SingleValued)
    (h : AcyclicRel c.StrictlyRevealed) :
    ∃ R, IsStrictPreference R ∧ c.StronglyRationalizes R := by
  obtain ⟨R, hR, he⟩ := exists_strictPreference_of_acyclicRel h
  refine ⟨R, hR, theorem_2_4 ⟨fun x y hxy => ?_, he⟩⟩
  rcases (claim_2_1_singleValued_revealed hs x y).1 hxy with hxy | ⟨rfl, -⟩
  · exact (he x y hxy).1
  · exact hR.isPreference.refl x

/-- **Proposition 2.7** (Chambers-Echenique, p. 18): for finite budgets and single-valued choice,
strong rationalizability by (I) a complete and quasitransitive relation, (II) a preference relation,
(III) a strict preference relation, and (IV) acyclicity of `≻ᶜ` are equivalent. -/
theorem proposition_2_7 (hf : ∀ B ∈ c.budgets, B.Finite) (hs : c.SingleValued) :
    List.TFAE [∃ R, (CompleteRel R ∧ Quasitransitive R) ∧ c.StronglyRationalizes R,
      ∃ R, IsPreference R ∧ c.StronglyRationalizes R,
      ∃ R, IsStrictPreference R ∧ c.StronglyRationalizes R,
      AcyclicRel c.StrictlyRevealed] := by
  tfae_have 3 → 2 := fun ⟨R, hR, h⟩ => ⟨R, hR.isPreference, h⟩
  tfae_have 2 → 1 := fun ⟨R, hR, h⟩ => ⟨R, ⟨hR.complete, hR.trans.quasitransitive⟩, h⟩
  tfae_have 4 → 3 := exists_strictPreference_of_acyclic hs
  tfae_have 1 → 4 := by
    rintro ⟨R, ⟨hc, hq⟩, h⟩
    have key : ∀ x y, c.StrictlyRevealed x y → StrictPart R x y := by
      rintro x y ⟨B, hB, hx, hy, hxc, hyc⟩
      obtain ⟨z, hz, hzy, hmax⟩ := quasitransitive_exists_undominated hq (hf B hB) hy
      have hzc : z ∈ c.choice B := by
        rw [h B hB]
        exact ⟨hz, fun w hw => hc.not_strictPart_iff.1 (hmax w hw)⟩
      obtain ⟨a, ha⟩ := hs B hB
      have hzx : z = x := by
        rw [ha] at hzc hxc
        exact hzc.trans hxc.symm
      rcases hzy with rfl | hzy
      · exact absurd hzc hyc
      · exact hzx ▸ hzy
    exact AcyclicPair.of_extends (quasitransitive_acyclicRel hq) ⟨key, key⟩
  tfae_finish

/-- The two ascending chains used for infinite budgets: elements of different chains are
indifferent, within a chain the larger number is better. -/
def twoChains (p q : Bool × ℕ) : Prop := p.1 ≠ q.1 ∨ q.2 ≤ p.2

/-- One whole chain together with the first element of the other. -/
def chainBudget (s : Bool) : Set (Bool × ℕ) := {p | p.1 = s ∨ p = (!s, 0)}

theorem twoChains_best (s : Bool) :
    {x | x ∈ chainBudget s ∧ ∀ y ∈ chainBudget s, twoChains x y} = {(!s, 0)} := by
  ext ⟨t, n⟩
  constructor
  · rintro ⟨h | h, hb⟩
    · rcases hb (s, n + 1) (Or.inl rfl) with h' | h'
      · exact absurd h h'
      · exact absurd h' (by simp)
    · exact h
  · rintro ⟨⟩
    refine ⟨Or.inr rfl, ?_⟩
    rintro ⟨u, m⟩ (h | h)
    · refine Or.inl ?_
      have h' : u = s := h
      subst h'
      exact Bool.not_ne_self u
    · rw [h]
      exact Or.inr le_rfl

/-- The choice function that takes the best elements for `twoChains` from two infinite budgets. -/
def chainChoice : ChoiceFunction (Bool × ℕ) where
  budgets := Set.range chainBudget
  choice B := {x | x ∈ B ∧ ∀ y ∈ B, twoChains x y}
  budget_nonempty := by
    rintro _ ⟨s, rfl⟩
    exact ⟨(s, 0), Or.inl rfl⟩
  choice_nonempty := by
    rintro _ ⟨s, rfl⟩
    rw [twoChains_best]
    exact Set.singleton_nonempty _
  choice_subset := fun _ _ _ hx => hx.1

/-- Proposition 2.7 needs finite budgets: with infinite budgets and single-valued choice, a complete
and quasitransitive relation can strongly rationalize a choice function for which `≻ᶜ` has a cycle,
so that no preference relation does. -/
theorem proposition_2_7_finite_needed : ∃ c : ChoiceFunction (Bool × ℕ), c.SingleValued ∧
    (∃ R, (CompleteRel R ∧ Quasitransitive R) ∧ c.StronglyRationalizes R) ∧
      ¬ AcyclicRel c.StrictlyRevealed ∧ ¬ ∃ R, IsPreference R ∧ c.StronglyRationalizes R := by
  have hsv : chainChoice.SingleValued := by
    rintro _ ⟨s, rfl⟩
    exact ⟨_, twoChains_best s⟩
  have hP : ∀ s : Bool, chainChoice.StrictlyRevealed (!s, 0) (s, 0) := by
    intro s
    have h1 : chainChoice.choice (chainBudget s) = {(!s, 0)} := twoChains_best s
    refine ⟨chainBudget s, ⟨s, rfl⟩, Or.inr rfl, Or.inl rfl, ?_, ?_⟩
    · rw [h1]
      rfl
    · rw [h1]
      intro h
      have : s = !s := congrArg Prod.fst h
      cases s <;> simp at this
  have hn : ¬ AcyclicRel chainChoice.StrictlyRevealed := fun h =>
    h _ _ (ReflTransGen.single (hP true)) (hP false)
  refine ⟨chainChoice, hsv, ⟨twoChains, ⟨fun p q => ?_, ?_⟩, fun _ _ => rfl⟩, hn, ?_⟩
  · rcases le_total q.2 p.2 with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  · have hiff : ∀ p q, StrictPart twoChains p q ↔ p.1 = q.1 ∧ q.2 < p.2 := by
      intro p q
      unfold StrictPart twoChains
      constructor
      · rintro ⟨-, h⟩
        push Not at h
        exact ⟨h.1.symm, h.2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inr h2.le, by push Not; exact ⟨h1.symm, h2⟩⟩
    intro p q r hpq hqr
    rw [hiff] at *
    exact ⟨hpq.1.trans hqr.1, hqr.2.trans hpq.2⟩
  · rintro ⟨R, hR, h⟩
    have he := (theorem_2_5 hR).1 h
    exact strictPart_asymm _ _ (he.2 _ _ (hP true)) (he.2 _ _ (hP false))

/-- A concrete case of Proposition 2.7: three alternatives, two budgets, single-valued choice. -/
theorem proposition_2_7_instance : ∃ c : ChoiceFunction (Fin 3),
    (∀ B ∈ c.budgets, B.Finite) ∧ c.SingleValued ∧ AcyclicRel c.StrictlyRevealed ∧
      c.StrictlyRevealed 0 1 ∧ c.StrictlyRevealed 1 2 := by
  have hv : ValidTable (X := Fin 3) [⟨{0, 1}, {0}⟩, ⟨{1, 2}, {1}⟩] := by
    decide
  have hs : (ofTable _ hv).SingleValued := ofTable_singleValued _ (by decide)
  have hf : ∀ B ∈ (ofTable _ hv).budgets, B.Finite := fun B _ => Set.toFinite B
  have hR : IsStrictPreference fun a b : Fin 3 => a ≤ b :=
    ⟨le_total, fun _ _ _ => le_trans, fun _ _ hne hab hba => hne (le_antisymm hab hba)⟩
  have h34 := (proposition_2_7 hf hs).out 3 4
  refine ⟨_, hf, hs, h34.1 ⟨_, hR, ?_⟩, ?_, ?_⟩
  · rw [ofTable_stronglyRationalizes]
    decide
  · rw [ofTable_strictlyRevealed]
    decide
  · rw [ofTable_strictlyRevealed]
    decide

end CE.AbstractChoice
