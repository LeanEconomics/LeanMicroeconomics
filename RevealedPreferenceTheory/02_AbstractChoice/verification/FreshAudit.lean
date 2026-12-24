import CEFoundations.OrderPairs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.TFAE
import Mathlib.Order.WellFounded
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.TFAE
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.Zorn
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Choice functions and their revealed preference pairs

Chambers and Echenique, *Revealed Preference Theory*, Chapter 2 (pp. 15-28): definitions.

A choice function is defined on a family of nonempty budget sets and chooses a nonempty subset of
each. In Lean `c.choice` is defined on all sets, but only its values on `c.budgets` matter: every
notion below refers to budgets only.
-/

namespace CE.AbstractChoice

open CE.Foundations

/-- A **choice function** on a family of nonempty budget sets (Chambers-Echenique, p. 15). -/
structure ChoiceFunction (X : Type*) where
  /-- the family of budget sets -/
  budgets : Set (Set X)
  /-- the chosen elements -/
  choice : Set X → Set X
  budget_nonempty : ∀ B ∈ budgets, B.Nonempty
  choice_nonempty : ∀ B ∈ budgets, (choice B).Nonempty
  choice_subset : ∀ B ∈ budgets, choice B ⊆ B

namespace ChoiceFunction

variable {X : Type*}

/-- `R` **strongly rationalizes** `c` (p. 15): `c(B)` is the set of all best elements of `B`. -/
def StronglyRationalizes (R : X → X → Prop) (c : ChoiceFunction X) : Prop :=
  ∀ B ∈ c.budgets, c.choice B = {x | x ∈ B ∧ ∀ y ∈ B, R x y}

/-- `c` is **strongly rationalizable** (p. 15). -/
def StronglyRationalizable (c : ChoiceFunction X) : Prop :=
  ∃ R : X → X → Prop, StronglyRationalizes R c

/-- `R` **weakly rationalizes** `c` (p. 16): chosen elements are best elements. -/
def WeaklyRationalizes (R : X → X → Prop) (c : ChoiceFunction X) : Prop :=
  ∀ B ∈ c.budgets, c.choice B ⊆ {x | x ∈ B ∧ ∀ y ∈ B, R x y}

/-- `x ≽ᶜ y` (p. 16): `x` is chosen from a budget that contains `y`. -/
def Revealed (c : ChoiceFunction X) (x y : X) : Prop :=
  ∃ B ∈ c.budgets, x ∈ B ∧ y ∈ B ∧ x ∈ c.choice B

/-- `x ≻ᶜ y` (p. 16): `x` is chosen from a budget that contains `y`, and `y` is not. -/
def StrictlyRevealed (c : ChoiceFunction X) (x y : X) : Prop :=
  ∃ B ∈ c.budgets, x ∈ B ∧ y ∈ B ∧ x ∈ c.choice B ∧ y ∉ c.choice B

/-- `c` is **congruent** (p. 18): its revealed preference pair is acyclic. -/
def Congruent (c : ChoiceFunction X) : Prop :=
  AcyclicPair c.Revealed c.StrictlyRevealed

/-- The **weak axiom of revealed preference** (p. 19). -/
def WeakAxiom (c : ChoiceFunction X) : Prop :=
  ∀ x y, c.Revealed x y → ¬ c.StrictlyRevealed y x

/-- The choice function is **single-valued** (p. 18). -/
def SingleValued (c : ChoiceFunction X) : Prop :=
  ∀ B ∈ c.budgets, ∃ x, c.choice B = {x}

/-- The revealed preference pair is an order pair (p. 16). -/
theorem revealed_isOrderPair (c : ChoiceFunction X) :
    IsOrderPair c.Revealed c.StrictlyRevealed :=
  fun _ _ ⟨B, hB, hx, hy, hc, _⟩ => ⟨B, hB, hx, hy, hc⟩

end ChoiceFunction

/-- `R` is **monotonic** with respect to an order pair (p. 25): `R` with its strict part extends
the pair. -/
def MonotonicWrt {X : Type*} (R ge gt : X → X → Prop) : Prop :=
  OrderPairExtends R (StrictPart R) ge gt

/-- `B` is **comprehensive** (p. 25): it contains everything below its elements. -/
def Comprehensive {X : Type*} (ge : X → X → Prop) (B : Set X) : Prop :=
  ∀ x ∈ B, ∀ y, ge x y → y ∈ B

end CE.AbstractChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Choice functions given by a finite table

Chambers and Echenique, *Revealed Preference Theory*, Chapter 2. The examples of the chapter list
finitely many budgets with the set chosen from each. `ofTable` turns such a list of pairs
(budget, chosen set) into a choice function, and the lemmas express the revealed preference pair
and the axioms as statements about the list, which can be decided by computation.
-/

namespace CE.AbstractChoice

open CE.Foundations

variable {X : Type*}

/-- A row of a table: a budget and the set chosen from it. -/
structure Row (X : Type*) where
  /-- the budget -/
  budget : Finset X
  /-- the chosen set -/
  chosen : Finset X

/-- A list of pairs (budget, chosen set) is a **valid table**: chosen sets are nonempty subsets of
their budgets, and a budget is listed with one chosen set only. -/
abbrev ValidTable (L : List (Row X)) : Prop :=
  (∀ p ∈ L, p.chosen.Nonempty ∧ p.chosen ⊆ p.budget) ∧
    ∀ p ∈ L, ∀ q ∈ L, p.budget = q.budget → p.chosen = q.chosen

/-- The choice function of a valid table. -/
def ofTable (L : List (Row X)) (h : ValidTable L) : ChoiceFunction X where
  budgets := {S | ∃ p ∈ L, (p.budget : Set X) = S}
  choice S := {x | ∃ p ∈ L, (p.budget : Set X) = S ∧ x ∈ p.chosen}
  budget_nonempty := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨x, hx⟩ := (h.1 p hp).1
    exact ⟨x, (h.1 p hp).2 hx⟩
  choice_nonempty := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨x, hx⟩ := (h.1 p hp).1
    exact ⟨x, p, hp, rfl, hx⟩
  choice_subset := by
    rintro _ ⟨p, hp, rfl⟩ x ⟨q, hq, hqp, hx⟩
    have := (h.1 q hq).2 hx
    rwa [Finset.coe_injective hqp] at this

variable {L : List (Row X)} (h : ValidTable L)

theorem ofTable_mem_budgets {p : Row X} (hp : p ∈ L) :
    (p.budget : Set X) ∈ (ofTable L h).budgets := ⟨p, hp, rfl⟩

theorem ofTable_mem_choice {p : Row X} (hp : p ∈ L) (x : X) :
    x ∈ (ofTable L h).choice p.budget ↔ x ∈ p.chosen := by
  constructor
  · rintro ⟨q, hq, hqp, hx⟩
    rwa [h.2 q hq p hp (Finset.coe_injective hqp)] at hx
  · exact fun hx => ⟨p, hp, rfl, hx⟩

theorem ofTable_choice {p : Row X} (hp : p ∈ L) :
    (ofTable L h).choice p.budget = p.chosen := Set.ext fun x => ofTable_mem_choice h hp x

theorem ofTable_revealed (x y : X) :
    (ofTable L h).Revealed x y ↔ ∃ p ∈ L, x ∈ p.budget ∧ y ∈ p.budget ∧ x ∈ p.chosen := by
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hx, hy, hc⟩
    exact ⟨p, hp, hx, hy, (ofTable_mem_choice h hp x).1 hc⟩
  · rintro ⟨p, hp, hx, hy, hc⟩
    exact ⟨_, ⟨p, hp, rfl⟩, hx, hy, (ofTable_mem_choice h hp x).2 hc⟩

theorem ofTable_strictlyRevealed (x y : X) : (ofTable L h).StrictlyRevealed x y ↔
    ∃ p ∈ L, x ∈ p.budget ∧ y ∈ p.budget ∧ x ∈ p.chosen ∧ y ∉ p.chosen := by
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hx, hy, hc, hn⟩
    exact ⟨p, hp, hx, hy, (ofTable_mem_choice h hp x).1 hc,
      fun hy' => hn ((ofTable_mem_choice h hp y).2 hy')⟩
  · rintro ⟨p, hp, hx, hy, hc, hn⟩
    exact ⟨_, ⟨p, hp, rfl⟩, hx, hy, (ofTable_mem_choice h hp x).2 hc,
      fun hy' => hn ((ofTable_mem_choice h hp y).1 hy')⟩

theorem ofTable_stronglyRationalizes (R : X → X → Prop) :
    (ofTable L h).StronglyRationalizes R ↔
      ∀ p ∈ L, ∀ x, x ∈ p.chosen ↔ x ∈ p.budget ∧ ∀ y ∈ p.budget, R x y := by
  constructor
  · intro hR p hp x
    rw [← ofTable_mem_choice h hp x, hR _ ⟨p, hp, rfl⟩]
    rfl
  · rintro hR _ ⟨p, hp, rfl⟩
    ext x
    rw [ofTable_mem_choice h hp x, hR p hp x]
    rfl

theorem ofTable_weakAxiom : (ofTable L h).WeakAxiom ↔
    ∀ x y, (∃ p ∈ L, x ∈ p.budget ∧ y ∈ p.budget ∧ x ∈ p.chosen) →
      ¬ ∃ p ∈ L, y ∈ p.budget ∧ x ∈ p.budget ∧ y ∈ p.chosen ∧ x ∉ p.chosen := by
  simp only [ChoiceFunction.WeakAxiom, ofTable_revealed, ofTable_strictlyRevealed]

theorem ofTable_singleValued (hL : ∀ p ∈ L, ∃ x, p.chosen = {x}) : (ofTable L h).SingleValued := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨x, hx⟩ := hL p hp
  exact ⟨x, by rw [ofTable_choice h hp, hx, Finset.coe_singleton]⟩

/-- A table that lists every nonempty finite set has every nonempty set of a finite type as a
budget. -/
theorem ofTable_all_budgets [Finite X] (hL : ∀ F : Finset X, F.Nonempty → ∃ p ∈ L, p.budget = F)
    (B : Set X) (hB : B.Nonempty) : B ∈ (ofTable L h).budgets := by
  obtain ⟨p, hp, hpB⟩ := hL (Set.toFinite B).toFinset (by simpa using hB)
  exact ⟨p, hp, by rw [hpB, Set.Finite.coe_toFinset]⟩

end CE.AbstractChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The weak axiom of revealed preference

Chambers and Echenique, *Revealed Preference Theory*, Section 2.1.1, pp. 19-21: Theorems 2.8-2.10
and 2.12, Corollary 2.11, footnote 1, conditions alpha and beta, and the remarks between them.

The book asks in Theorem 2.9 and Corollary 2.11 that the family of budgets contain all sets with at
most three elements. Budgets are nonempty, so this means all *nonempty* such sets
(`ContainsSmallSets`); budgets of any size may be present as well.
-/

namespace CE.AbstractChoice

open CE.Foundations Relation

variable {X : Type*} {c : ChoiceFunction X} {R : X → X → Prop}

/-! ### The weak axiom and congruence -/

/-- Congruence implies the weak axiom (pp. 19, 20). -/
theorem claim_2_1_congruent_weakAxiom (h : c.Congruent) : c.WeakAxiom :=
  fun x y hxy => h x y (ReflTransGen.single hxy)

/-- The weak axiom excludes exactly the cycles with at most two members (p. 19). -/
theorem claim_2_1_weakAxiom_iff_no_short_cycle : c.WeakAxiom ↔
    ∀ (L : ℕ) (x : ℕ → X), L ≤ 2 → ¬ IsCycle c.Revealed c.StrictlyRevealed L x := by
  constructor
  · exact fun h L x hL => claim_1_3_asymmetric_no_short_cycle c.revealed_isOrderPair
      (fun a b hab hba => h b a hba hab) hL x
  · intro h x y hxy hyx
    refine h 2 (fun i => if i = 0 then x else y) le_rfl ⟨by lia, fun i hi => ?_, by simpa using hyx⟩
    obtain rfl : i = 0 := by lia
    simpa using hxy

/-- Choices from all sets with one or two of three alternatives, forming a cycle. -/
abbrev cycleTable : List (Row (Fin 3)) :=
  [⟨{0}, {0}⟩, ⟨{1}, {1}⟩, ⟨{2}, {2}⟩, ⟨{0, 1}, {0}⟩, ⟨{1, 2}, {1}⟩, ⟨{0, 2}, {2}⟩]

theorem cycleTable_valid : ValidTable cycleTable := by decide

/-- The **weak axiom is weaker than congruence** (p. 19): a cycle of three alternatives. Every set
with at most two elements is a budget, so Theorem 2.9 needs the sets with three elements. -/
theorem claim_2_1_weakAxiom_not_congruent : ∃ c : ChoiceFunction (Fin 3),
    (∀ x y, ({x, y} : Set (Fin 3)) ∈ c.budgets) ∧ c.WeakAxiom ∧ ¬ c.Congruent ∧
      ¬ ∃ R, IsPreference R ∧ c.StronglyRationalizes R := by
  have hn : ¬ (ofTable _ cycleTable_valid).Congruent := by
    intro h
    refine h 0 2 ((ReflTransGen.single (b := 1) ?_).tail ?_) ?_
    · rw [ofTable_revealed]
      decide
    · rw [ofTable_revealed]
      decide
    · rw [ofTable_strictlyRevealed]
      decide
  refine ⟨ofTable _ cycleTable_valid, fun x y => ?_, ?_, hn, fun h => hn ((theorem_2_6 _).1 h)⟩
  · have : ∀ x y : Fin 3, ∃ p ∈ cycleTable, p.budget = {x, y} := by decide
    obtain ⟨p, hp, hxy⟩ := this x y
    exact ⟨p, hp, by rw [hxy, Finset.coe_pair]⟩
  · rw [ofTable_weakAxiom]
    decide

/-- The larger the family of budgets, the more restrictive is the weak axiom (p. 19). -/
theorem claim_2_1_weakAxiom_mono {c c' : ChoiceFunction X} (hb : c.budgets ⊆ c'.budgets)
    (hc : ∀ B ∈ c.budgets, c.choice B = c'.choice B) (h : c'.WeakAxiom) : c.WeakAxiom := by
  rintro x y ⟨B, hB, hx, hy, hxc⟩ ⟨A, hA, hy', hx', hyc, hxn⟩
  rw [hc B hB] at hxc
  rw [hc A hA] at hyc hxn
  exact h x y ⟨B, hb hB, hx, hy, hxc⟩ ⟨A, hb hA, hy', hx', hyc, hxn⟩

/-- Footnote 1, first sentence (p. 19): the weak axiom is asymmetry of the revealed preference pair
in the sense of Chapter 1. -/
theorem claim_2_1_footnote_1_asymmetric :
    c.WeakAxiom ↔ AsymmetricPair c.Revealed c.StrictlyRevealed :=
  ⟨fun h x y hxy hyx => h y x hyx hxy, fun h x y hxy hyx => h y x hyx hxy⟩

/-- Footnote 1, second sentence (p. 19): the weak axiom is necessary and sufficient for a complete
relation that, with its strict part, extends the revealed preference pair. -/
theorem claim_2_1_footnote_1 : c.WeakAxiom ↔ ∃ R : X → X → Prop, CompleteRel R ∧
    OrderPairExtends R (StrictPart R) c.Revealed c.StrictlyRevealed :=
  claim_2_1_footnote_1_asymmetric.trans (lemma_1_8 c.revealed_isOrderPair).symm

/-- **Theorem 2.8** (Chambers-Echenique, p. 19): the weak axiom holds iff some complete relation
whose strict part contains `≻ᶜ` strongly rationalizes the choice function. -/
theorem theorem_2_8 (c : ChoiceFunction X) : c.WeakAxiom ↔ ∃ R : X → X → Prop,
    CompleteRel R ∧ c.StronglyRationalizes R ∧
      ∀ x y, c.StrictlyRevealed x y → StrictPart R x y := by
  rw [claim_2_1_footnote_1]
  exact exists_congr fun R => and_congr_right fun _ =>
    ⟨fun h => ⟨theorem_2_4 h, h.2⟩, fun h => ⟨fun _ _ => h.1.of_revealed, h.2⟩⟩

/-- In Theorem 2.8 the condition on the strict part cannot be dropped: a complete relation strongly
rationalizes the first choice function of Example 2.1, which violates the weak axiom. -/
theorem theorem_2_8_extension_needed : ∃ (c : ChoiceFunction (Fin 4)) (R : Fin 4 → Fin 4 → Prop),
    CompleteRel R ∧ c.StronglyRationalizes R ∧ ¬ c.WeakAxiom := by
  refine ⟨_, _, example_2_1_relation.2.2.1, example_2_1_first, ?_⟩
  rw [ofTable_weakAxiom]
  decide

/-! ### Rich families of budgets -/

/-- Every nonempty set with at most three elements is a budget (Theorem 2.9, p. 20). -/
def ChoiceFunction.ContainsSmallSets (c : ChoiceFunction X) : Prop :=
  ∀ B : Set X, B.Nonempty → B.encard ≤ 3 → B ∈ c.budgets

/-- Condition (II) of Theorem 2.10: every `{x, y}`, including `{x, x} = {x}`, is a budget. -/
def ChoiceFunction.ContainsPairs (c : ChoiceFunction X) : Prop :=
  ∀ x y : X, ({x, y} : Set X) ∈ c.budgets

/-- Condition (I) of Theorem 2.10: nonempty intersections of two budgets are budgets. -/
def ChoiceFunction.IntersectionClosed (c : ChoiceFunction X) : Prop :=
  ∀ B ∈ c.budgets, ∀ B' ∈ c.budgets, (B ∩ B').Nonempty → B ∩ B' ∈ c.budgets

/-- Read literally, with the empty set included, the domain condition of Theorem 2.9 and Corollary
2.11 is never satisfied, because budgets are nonempty (p. 15). -/
theorem claim_2_1_small_sets_nonempty (c : ChoiceFunction X) :
    ¬ ∀ B : Set X, B.encard ≤ 3 → B ∈ c.budgets := fun h =>
  Set.not_nonempty_empty (c.budget_nonempty ∅ (h ∅ (by simp)))

theorem ChoiceFunction.ContainsSmallSets.triple (h : c.ContainsSmallSets) (x y z : X) :
    ({x, y, z} : Set X) ∈ c.budgets := by
  refine h _ ⟨x, by simp⟩ ((Set.encard_insert_le _ _).trans ?_)
  refine (add_le_add_left (Set.encard_insert_le _ _) 1).trans ?_
  rw [Set.encard_singleton]
  norm_num

theorem ChoiceFunction.ContainsSmallSets.pairs (h : c.ContainsSmallSets) : c.ContainsPairs := by
  intro x y
  have := h.triple x x y
  rwa [Set.insert_eq_of_mem (Set.mem_insert x _)] at this

/-- If every `{x, y}` is a budget, the revealed preference relation is complete: any two
alternatives are ordered by it (p. 20). -/
theorem claim_2_1_revealed_complete (h : c.ContainsPairs) : CompleteRel c.Revealed := by
  intro x y
  obtain ⟨z, hz⟩ := c.choice_nonempty _ (h x y)
  rcases c.choice_subset _ (h x y) hz with rfl | rfl
  · exact Or.inl ⟨_, h z y, by simp, by simp, hz⟩
  · exact Or.inr ⟨_, h x z, by simp, by simp, hz⟩

/-- In the proof of Theorem 2.9 (p. 20): on such a domain the weak axiom makes the revealed
preference relation transitive. -/
theorem claim_2_1_revealed_transitive (h : c.ContainsSmallSets) (hw : c.WeakAxiom) :
    TransitiveRel c.Revealed := by
  intro x y z hxy hyz
  have hB := h.triple x y z
  suffices hx : x ∈ c.choice {x, y, z} from ⟨_, hB, by simp, by simp, hx⟩
  by_contra hx
  have hy : y ∉ c.choice {x, y, z} := fun hy =>
    hw x y hxy ⟨_, hB, by simp, by simp, hy, hx⟩
  have hz : z ∉ c.choice {x, y, z} := fun hz =>
    hw y z hyz ⟨_, hB, by simp, by simp, hz, hy⟩
  obtain ⟨a, ha⟩ := c.choice_nonempty _ hB
  rcases c.choice_subset _ hB ha with rfl | rfl | rfl
  · exact hx ha
  · exact hy ha
  · exact hz ha

/-- **Theorem 2.9** (Chambers-Echenique, p. 20): if every nonempty set with at most three elements
is a budget, the weak axiom is equivalent to strong rationalizability by a preference relation. -/
theorem theorem_2_9 (h : c.ContainsSmallSets) :
    (∃ R, IsPreference R ∧ c.StronglyRationalizes R) ↔ c.WeakAxiom := by
  refine ⟨fun hR => claim_2_1_congruent_weakAxiom ((theorem_2_6 c).1 hR), fun hw => ?_⟩
  exact ⟨c.Revealed, ⟨claim_2_1_revealed_complete h.pairs, claim_2_1_revealed_transitive h hw⟩,
    theorem_2_4 ⟨fun _ _ => id, fun x y => (claim_2_1_strictPart_iff_weakAxiom.2 hw x y).1⟩⟩

/-- After Theorem 2.9 (p. 20): under its hypotheses the revealed preference relation is itself a
preference relation that strongly rationalizes the choice function. -/
theorem claim_2_1_revealed_rationalizes (h : c.ContainsSmallSets) (hw : c.WeakAxiom) :
    IsPreference c.Revealed ∧ c.StronglyRationalizes c.Revealed := by
  obtain ⟨R, -, hR⟩ := (theorem_2_9 h).2 hw
  exact ⟨⟨claim_2_1_revealed_complete h.pairs, claim_2_1_revealed_transitive h hw⟩,
    (proposition_2_2 c).1 ⟨R, hR⟩⟩

/-- After Theorem 2.9 (p. 20): choices from the sets `{x, y}` identify the rationalizing relation.
Uniqueness holds among all relations, not only among preferences. -/
theorem claim_2_1_unique_rationalization (h : c.ContainsPairs) (hR : c.StronglyRationalizes R) :
    R = c.Revealed := by
  funext x y
  refine propext ⟨fun hxy => ?_, hR.of_revealed⟩
  have hx : R x x := by
    rcases claim_2_1_revealed_complete h x x with h' | h' <;> exact hR.of_revealed h'
  refine ⟨_, h x y, by simp, by simp, ?_⟩
  rw [hR _ (h x y)]
  refine ⟨by simp, ?_⟩
  rintro z (rfl | rfl)
  · exact hx
  · exact hxy

/-- All nonempty subsets of three alternatives, with `2` best and `0`, `1` indifferent. -/
abbrev fullTable : List (Row (Fin 3)) :=
  [⟨{0}, {0}⟩, ⟨{1}, {1}⟩, ⟨{2}, {2}⟩, ⟨{0, 1}, {0, 1}⟩, ⟨{1, 2}, {2}⟩, ⟨{0, 2}, {2}⟩,
    ⟨{0, 1, 2}, {2}⟩]

theorem fullTable_valid : ValidTable fullTable := by decide

/-- A concrete case of Theorem 2.9: the domain condition and the weak axiom hold together, with a
choice that is not single-valued. -/
theorem theorem_2_9_instance : ∃ c : ChoiceFunction (Fin 3), c.ContainsSmallSets ∧
    c.IntersectionClosed ∧ c.WeakAxiom ∧ ¬ c.SingleValued := by
  have hall := ofTable_all_budgets fullTable_valid (by decide)
  refine ⟨ofTable _ fullTable_valid, fun B hB _ => hall B hB, fun B _ B' _ hBB => hall _ hBB, ?_,
    fun h => ?_⟩
  · rw [ofTable_weakAxiom]
    decide
  · have hp : (⟨{0, 1}, {0, 1}⟩ : Row (Fin 3)) ∈ fullTable := by simp
    obtain ⟨x, hx⟩ := h _ (ofTable_mem_budgets fullTable_valid hp)
    rw [ofTable_choice fullTable_valid hp] at hx
    have h0 : (0 : Fin 3) = x := by
      rw [← Set.mem_singleton_iff, ← hx]
      simp
    have h1 : (1 : Fin 3) = x := by
      rw [← Set.mem_singleton_iff, ← hx]
      simp
    exact absurd (h0.trans h1.symm) (by decide)

/-! ### Conditions alpha and beta -/

/-- **Condition alpha** (Sen; p. 20): what is chosen from a larger budget is chosen from a smaller
one that contains it. -/
def ChoiceFunction.ConditionAlpha (c : ChoiceFunction X) : Prop :=
  ∀ B ∈ c.budgets, ∀ B' ∈ c.budgets, B ⊆ B' → c.choice B' ∩ B ⊆ c.choice B

/-- **Condition beta** (Sen; p. 20): two elements chosen from the smaller budget are both chosen
from the larger one, or neither is. -/
def ChoiceFunction.ConditionBeta (c : ChoiceFunction X) : Prop :=
  ∀ B ∈ c.budgets, ∀ B' ∈ c.budgets, B ⊆ B' → ∀ x y, ({x, y} : Set X) ⊆ c.choice B →
    (x ∈ c.choice B' ↔ y ∈ c.choice B')

/-- **Theorem 2.10** (Chambers-Echenique, p. 21), first part: the weak axiom implies conditions
alpha and beta, on every domain. -/
theorem theorem_2_10_necessity (h : c.WeakAxiom) : c.ConditionAlpha ∧ c.ConditionBeta := by
  have key : ∀ B ∈ c.budgets, ∀ B' ∈ c.budgets, B ⊆ B' → ∀ x y, x ∈ c.choice B →
      y ∈ c.choice B → x ∈ c.choice B' → y ∈ c.choice B' := by
    intro B hB B' hB' hBB x y hx hy hx'
    have hxB := c.choice_subset B hB hx
    have hyB := c.choice_subset B hB hy
    by_contra hn
    exact h y x ⟨B, hB, hyB, hxB, hy⟩ ⟨B', hB', hBB hxB, hBB hyB, hx', hn⟩
  constructor
  · rintro B hB B' hB' hBB x ⟨hx, hxB⟩
    by_contra hn
    obtain ⟨z, hz⟩ := c.choice_nonempty B hB
    have hzB := c.choice_subset B hB hz
    exact h x z ⟨B', hB', hBB hxB, hBB hzB, hx⟩ ⟨B, hB, hzB, hxB, hz, hn⟩
  · intro B hB B' hB' hBB x y hxy
    have hx := hxy (Set.mem_insert x _)
    have hy := hxy (Set.mem_insert_of_mem x rfl)
    exact ⟨key B hB B' hB' hBB x y hx hy, key B hB B' hB' hBB y x hy hx⟩

/-- **Theorem 2.10** (Chambers-Echenique, p. 21), converse part: if (I) nonempty intersections of
budgets are budgets, or (II) every `{x, y}` is a budget, then conditions alpha and beta together
imply the weak axiom. -/
theorem theorem_2_10_sufficiency (hd : c.IntersectionClosed ∨ c.ContainsPairs)
    (ha : c.ConditionAlpha) (hb : c.ConditionBeta) : c.WeakAxiom := by
  rintro x y ⟨A, hA, hxA, hyA, hx⟩ ⟨A', hA', hyA', hxA', hy, hn⟩
  obtain ⟨B, hB, hBA, hBA', hxB, hyB⟩ : ∃ B ∈ c.budgets, B ⊆ A ∧ B ⊆ A' ∧ x ∈ B ∧ y ∈ B := by
    rcases hd with hd | hd
    · exact ⟨A ∩ A', hd A hA A' hA' ⟨x, hxA, hxA'⟩, Set.inter_subset_left, Set.inter_subset_right,
        ⟨hxA, hxA'⟩, hyA, hyA'⟩
    · exact ⟨{x, y}, hd x y, Set.pair_subset hxA hyA, Set.pair_subset hxA' hyA', by simp, by simp⟩
  have hxc := ha B hB A hA hBA ⟨hx, hxB⟩
  have hyc := ha B hB A' hA' hBA' ⟨hy, hyB⟩
  exact hn ((hb B hB A' hA' hBA' x y (Set.pair_subset hxc hyc)).2 hy)

/-- **Theorem 2.10** (Chambers-Echenique, p. 21), as an equivalence on the domains (I) and (II). -/
theorem theorem_2_10 (hd : c.IntersectionClosed ∨ c.ContainsPairs) :
    c.WeakAxiom ↔ c.ConditionAlpha ∧ c.ConditionBeta :=
  ⟨theorem_2_10_necessity, fun h => theorem_2_10_sufficiency hd h.1 h.2⟩

/-- **Corollary 2.11** (Chambers-Echenique, p. 21): if every nonempty set with at most three
elements is a budget, strong rationalizability by a preference relation is equivalent to conditions
alpha and beta. -/
theorem corollary_2_11 (h : c.ContainsSmallSets) :
    (∃ R, IsPreference R ∧ c.StronglyRationalizes R) ↔ c.ConditionAlpha ∧ c.ConditionBeta :=
  (theorem_2_9 h).trans (theorem_2_10 (Or.inr h.pairs))

/-- For single-valued choice condition beta always holds (p. 21). -/
theorem claim_2_1_singleValued_beta (h : c.SingleValued) : c.ConditionBeta := by
  intro B hB B' _ _ x y hxy
  obtain ⟨a, ha⟩ := h B hB
  rw [ha] at hxy
  have hx : x = a := hxy (Set.mem_insert x _)
  have hy : y = a := hxy (Set.mem_insert_of_mem x rfl)
  rw [hx, hy]

/-- **Theorem 2.12** (Chambers-Echenique, p. 21): if nonempty intersections of budgets are budgets
and choice is single-valued, the weak axiom is condition alpha. -/
theorem theorem_2_12 (hd : c.IntersectionClosed) (hs : c.SingleValued) :
    c.WeakAxiom ↔ c.ConditionAlpha := by
  rw [theorem_2_10 (Or.inl hd), and_iff_left (claim_2_1_singleValued_beta hs)]

theorem ofTable_alpha {L : List (Row X)} (h : ValidTable L) :
    (ofTable L h).ConditionAlpha ↔
      ∀ p ∈ L, ∀ q ∈ L, p.budget ⊆ q.budget → ∀ x ∈ q.chosen, x ∈ p.budget → x ∈ p.chosen := by
  constructor
  · intro ha p hp q hq hpq x hx hxp
    exact (ofTable_mem_choice h hp x).1 (ha _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      (Finset.coe_subset.2 hpq) ⟨(ofTable_mem_choice h hq x).2 hx, hxp⟩)
  · rintro ha _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq x ⟨hx, hxp⟩
    exact (ofTable_mem_choice h hp x).2 (ha p hp q hq (Finset.coe_subset.1 hpq) x
      ((ofTable_mem_choice h hq x).1 hx) hxp)

theorem ofTable_beta {L : List (Row X)} (h : ValidTable L) :
    (ofTable L h).ConditionBeta ↔
      ∀ p ∈ L, ∀ q ∈ L, p.budget ⊆ q.budget → ∀ x ∈ p.chosen, ∀ y ∈ p.chosen,
        (x ∈ q.chosen ↔ y ∈ q.chosen) := by
  constructor
  · intro hb p hp q hq hpq x hx y hy
    rw [← ofTable_mem_choice h hq x, ← ofTable_mem_choice h hq y]
    exact hb _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ (Finset.coe_subset.2 hpq) x y (Set.pair_subset
      ((ofTable_mem_choice h hp x).2 hx) ((ofTable_mem_choice h hp y).2 hy))
  · rintro hb _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq x y hxy
    rw [ofTable_mem_choice h hq x, ofTable_mem_choice h hq y]
    exact hb p hp q hq (Finset.coe_subset.1 hpq)
      x ((ofTable_mem_choice h hp x).1 (hxy (Set.mem_insert x _)))
      y ((ofTable_mem_choice h hp y).1 (hxy (Set.mem_insert_of_mem x rfl)))

/-- The converse part of Theorem 2.10, and Theorem 2.12, need their domain conditions: a
single-valued choice function on two budgets satisfies alpha and beta but not the weak axiom. -/
theorem theorem_2_10_domain_needed : ∃ c : ChoiceFunction (Fin 4),
    c.SingleValued ∧ c.ConditionAlpha ∧ c.ConditionBeta ∧ ¬ c.WeakAxiom := by
  have hs : (ofTable _ conflictTable_valid).SingleValued := ofTable_singleValued _ (by decide)
  refine ⟨_, hs, ?_, claim_2_1_singleValued_beta hs, ?_⟩
  · rw [ofTable_alpha]
    decide
  · rw [ofTable_weakAxiom]
    decide

/-- Neither of the conditions alpha and beta implies the other, even when every nonempty subset of
three alternatives is a budget: both parts of the decomposition (p. 20) are needed. -/
theorem claim_2_1_alpha_beta_independent :
    (∃ c : ChoiceFunction (Fin 3), c.ContainsSmallSets ∧ c.ConditionAlpha ∧ ¬ c.ConditionBeta) ∧
      ∃ c : ChoiceFunction (Fin 3), c.ContainsSmallSets ∧ c.ConditionBeta ∧
        ¬ c.ConditionAlpha := by
  constructor
  · have hv : ValidTable (X := Fin 3) [⟨{0}, {0}⟩, ⟨{1}, {1}⟩, ⟨{2}, {2}⟩,
        ⟨{0, 1}, {0, 1}⟩, ⟨{1, 2}, {1, 2}⟩, ⟨{0, 2}, {0}⟩, ⟨{0, 1, 2}, {0, 1}⟩] := by decide
    refine ⟨ofTable _ hv, fun B hB _ => ofTable_all_budgets hv (by decide) B hB, ?_, ?_⟩
    · rw [ofTable_alpha]
      decide
    · rw [ofTable_beta]
      decide
  · have hv : ValidTable (X := Fin 3) [⟨{0}, {0}⟩, ⟨{1}, {1}⟩, ⟨{2}, {2}⟩,
        ⟨{0, 1}, {0}⟩, ⟨{1, 2}, {1}⟩, ⟨{0, 2}, {0}⟩, ⟨{0, 1, 2}, {1}⟩] := by decide
    refine ⟨ofTable _ hv, fun B hB _ => ofTable_all_budgets hv (by decide) B hB, ?_, ?_⟩
    · rw [ofTable_beta]
      decide
    · rw [ofTable_alpha]
      decide

/-- A concrete case of Theorem 2.12: all nonempty subsets of three alternatives, with the smallest
one chosen. -/
theorem theorem_2_12_instance : ∃ c : ChoiceFunction (Fin 3),
    c.IntersectionClosed ∧ c.SingleValued ∧ c.ConditionAlpha := by
  have hv : ValidTable (X := Fin 3) [⟨{0}, {0}⟩, ⟨{1}, {1}⟩, ⟨{2}, {2}⟩,
      ⟨{0, 1}, {0}⟩, ⟨{1, 2}, {1}⟩, ⟨{0, 2}, {0}⟩, ⟨{0, 1, 2}, {0}⟩] := by decide
  refine ⟨ofTable _ hv, fun B _ B' _ hBB => ofTable_all_budgets hv (by decide) _ hBB,
    ofTable_singleValued _ (by decide), ?_⟩
  rw [ofTable_alpha]
  decide

end CE.AbstractChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Maximal rationalizability and quasitransitivity

Chambers and Echenique, *Revealed Preference Theory*, Sections 2.1.2 and 2.1.3, pp. 22-23: Examples
2.13 and 2.15, Proposition 2.14, the canonical conjugate, and the two statements of p. 23 that
recognise transitive and quasitransitive relations by the choices they generate. The book states
these two for a finite set of alternatives; here the set is arbitrary and the budgets are finite.
-/

namespace CE.AbstractChoice

open CE.Foundations Relation

variable {X : Type*} {c : ChoiceFunction X} {R : X → X → Prop}

/-! ### Maximal rationalizability -/

/-- `R` **maximally rationalizes** `c` (p. 22): `c(B)` is the set of undominated elements of `B`. -/
def ChoiceFunction.MaximallyRationalizes (R : X → X → Prop) (c : ChoiceFunction X) : Prop :=
  ∀ B ∈ c.budgets, c.choice B = {x | x ∈ B ∧ ¬ ∃ y ∈ B, StrictPart R y x}

/-- The **canonical conjugate** of a strict relation (p. 22, footnote 2): `x` is related to `y`
unless `y` is strictly above `x`. -/
def canonicalConjugate (P : X → X → Prop) (x y : X) : Prop := ¬ P y x

/-- The canonical conjugate of the strict part of any relation is complete. -/
theorem canonicalConjugate_complete (R : X → X → Prop) :
    CompleteRel (canonicalConjugate (StrictPart R)) := by
  intro x y
  by_cases h : StrictPart R y x
  · exact Or.inr (strictPart_asymm _ _ h)
  · exact Or.inl h

/-- A relation maximally rationalizes `c` iff the canonical conjugate of its strict part strongly
rationalizes `c` (p. 22; the book states one direction). -/
theorem claim_2_1_maximal_iff_conjugate : c.MaximallyRationalizes R ↔
    c.StronglyRationalizes (canonicalConjugate (StrictPart R)) := by
  refine forall_congr' fun B => forall_congr' fun _ => ?_
  have : {x | x ∈ B ∧ ¬ ∃ y ∈ B, StrictPart R y x} =
      {x | x ∈ B ∧ ∀ y ∈ B, canonicalConjugate (StrictPart R) x y} := by
    ext x
    refine and_congr_right fun _ => ?_
    push Not
    rfl
  rw [this]

/-- The canonical conjugate of the strict part of a complete relation is the relation itself
(p. 22). -/
theorem claim_2_1_conjugate_of_complete (h : CompleteRel R) :
    canonicalConjugate (StrictPart R) = R := by
  funext x y
  exact propext h.not_strictPart_iff

/-- For a complete relation, maximal and strong rationalization coincide (p. 22). -/
theorem claim_2_1_maximal_iff_strong (h : CompleteRel R) :
    c.MaximallyRationalizes R ↔ c.StronglyRationalizes R := by
  rw [claim_2_1_maximal_iff_conjugate, claim_2_1_conjugate_of_complete h]

/-- Maximal rationalizability is strong rationalizability by a complete relation. -/
theorem claim_2_1_maximal_iff_complete :
    (∃ R, c.MaximallyRationalizes R) ↔ ∃ R, CompleteRel R ∧ c.StronglyRationalizes R :=
  ⟨fun ⟨R, hR⟩ => ⟨_, canonicalConjugate_complete R, claim_2_1_maximal_iff_conjugate.1 hR⟩,
    fun ⟨R, hc, hR⟩ => ⟨R, (claim_2_1_maximal_iff_strong hc).2 hR⟩⟩

/-- The table of Example 2.13; `x, y, z` are `0, 1, 2`. -/
abbrev exampleTable213 : List (Row (Fin 3)) :=
  [⟨{0, 1}, {0, 1}⟩, ⟨{0, 2}, {0, 2}⟩, ⟨{0, 1, 2}, {0}⟩]

theorem exampleTable213_valid : ValidTable exampleTable213 := by decide

/-- The relation of Example 2.13: every pair except `y, z` is indifferent, and `y, z` are
unordered. -/
abbrev exampleRel213 (a b : Fin 3) : Prop := a = b ∨ a = 0 ∨ b = 0

/-- **Example 2.13** (Chambers-Echenique, p. 22): a choice function that is strongly rationalized by
a relation that is not complete, and that no relation maximally rationalizes. -/
theorem example_2_13 :
    (ofTable _ exampleTable213_valid).StronglyRationalizes exampleRel213 ∧
      ¬ CompleteRel exampleRel213 ∧
        ¬ ∃ R, (ofTable _ exampleTable213_valid).MaximallyRationalizes R := by
  refine ⟨?_, by unfold CompleteRel; decide, ?_⟩
  · rw [ofTable_stronglyRationalizes]
    decide
  · rw [claim_2_1_maximal_iff_complete]
    rintro ⟨R, hc, hR⟩
    have h10 : R 1 0 := hR.of_revealed ((ofTable_revealed _ _ _).2 (by decide))
    have h20 : R 2 0 := hR.of_revealed ((ofTable_revealed _ _ _).2 (by decide))
    have hr : ∀ a, R a a := claim_1_1_complete_reflexive hc
    rw [ofTable_stronglyRationalizes] at hR
    rcases hc 1 2 with h | h
    · have := (hR ⟨{0, 1, 2}, {0}⟩ (by simp) 1).2 ⟨by decide, by simp [h10, h, hr]⟩
      revert this
      decide
    · have := (hR ⟨{0, 1, 2}, {0}⟩ (by simp) 2).2 ⟨by decide, by simp [h20, h, hr]⟩
      revert this
      decide

/-! ### Quasitransitive rationalization -/

/-- **Proposition 2.14** (Chambers-Echenique, p. 22): if the revealed preference pair is
quasi-acyclic, a complete and quasitransitive relation strongly rationalizes the choice function. -/
theorem proposition_2_14 (h : QuasiAcyclicPair c.Revealed c.StrictlyRevealed) :
    ∃ R, CompleteRel R ∧ Quasitransitive R ∧ c.StronglyRationalizes R := by
  obtain ⟨R, hc, hq, he⟩ := (lemma_1_7 c.revealed_isOrderPair).2 h
  exact ⟨R, hc, hq, theorem_2_4 he⟩

/-- The table of Example 2.15; `x, y, z` are `0, 1, 2`. -/
abbrev exampleTable215 : List (Row (Fin 3)) :=
  [⟨{0, 1}, {0, 1}⟩, ⟨{1, 2}, {1, 2}⟩, ⟨{0, 2}, {0}⟩, ⟨{0, 1, 2}, {0, 1}⟩]

theorem exampleTable215_valid : ValidTable exampleTable215 := by decide

/-- The relation of Example 2.15: every pair except `(z, x)`. -/
abbrev exampleRel215 (a b : Fin 3) : Prop := ¬ (a = 2 ∧ b = 0)

/-- **Example 2.15** (Chambers-Echenique, p. 23): the relation is complete and quasitransitive and
strongly rationalizes the choice function, but `z ≽ᶜ y` and `y ≻ᶜ z`, so the revealed preference
pair is not quasi-acyclic. The converse of Proposition 2.14 is false. -/
theorem example_2_15 :
    (ofTable _ exampleTable215_valid).StronglyRationalizes exampleRel215 ∧
      CompleteRel exampleRel215 ∧ Quasitransitive exampleRel215 ∧
      (ofTable _ exampleTable215_valid).Revealed 2 1 ∧
      (ofTable _ exampleTable215_valid).StrictlyRevealed 1 2 ∧
      ¬ QuasiAcyclicPair (ofTable _ exampleTable215_valid).Revealed
        (ofTable _ exampleTable215_valid).StrictlyRevealed := by
  have h1 : (ofTable _ exampleTable215_valid).Revealed 2 1 :=
    (ofTable_revealed _ _ _).2 (by decide)
  have h2 : (ofTable _ exampleTable215_valid).StrictlyRevealed 1 2 :=
    (ofTable_strictlyRevealed _ _ _).2 (by decide)
  refine ⟨?_, ?_, ?_, h1, h2, fun h => h 1 2 (TransGen.single h2) h1⟩
  · rw [ofTable_stronglyRationalizes]
    decide
  · unfold CompleteRel
    decide
  · unfold Quasitransitive TransitiveRel StrictPart
    decide

/-- If a preference relation strongly rationalizes `c`, every chosen element is strictly better than
every rejected element of the budget (p. 23). -/
theorem claim_2_1_preference_strict (hR : IsPreference R) (h : c.StronglyRationalizes R)
    {B : Set X} (hB : B ∈ c.budgets) {x y : X} (hx : x ∈ c.choice B) (hy : y ∈ B)
    (hn : y ∉ c.choice B) : StrictPart R x y :=
  ((theorem_2_5 hR).1 h).2 x y ⟨B, hB, c.choice_subset B hB hx, hy, hx, hn⟩

/-- This fails for quasitransitive relations (p. 23): in Example 2.15 `y` is chosen and `z` rejected
from `{x, y, z}`, but `y ∼ z`. -/
theorem claim_2_1_quasitransitive_not_strict :
    ∃ (c : ChoiceFunction (Fin 3)) (R : Fin 3 → Fin 3 → Prop), CompleteRel R ∧ Quasitransitive R ∧
      c.StronglyRationalizes R ∧ ∃ B ∈ c.budgets, ∃ x ∈ c.choice B, ∃ y ∈ B, y ∉ c.choice B ∧
        ¬ StrictPart R x y := by
  obtain ⟨hs, hc, hq, -, ⟨B, hB, -, hy, hxc, hn⟩, -⟩ := example_2_15
  exact ⟨_, _, hc, hq, hs, B, hB, 1, hxc, 2, hy, hn, fun h => h.2 (by decide)⟩

/-! ### Relations recovered from the choices they generate, p. 23 -/

/-- The best elements of `B` for `R`: the choice that `R` generates. A relation strongly
rationalizes `c` iff `c(B)` is this set for every budget. -/
def bestElements (R : X → X → Prop) (B : Set X) : Set X := {x | x ∈ B ∧ ∀ y ∈ B, R x y}

theorem stronglyRationalizes_iff_best :
    c.StronglyRationalizes R ↔ ∀ B ∈ c.budgets, c.choice B = bestElements R B := Iff.rfl

/-- For a complete relation whose strict part is acyclic, every nonempty finite set has a best
element. -/
theorem bestElements_nonempty (hc : CompleteRel R) (ha : AcyclicRel (StrictPart R)) {B : Set X}
    (hf : B.Finite) (hB : B.Nonempty) : (bestElements R B).Nonempty := by
  obtain ⟨y, hy⟩ := hB
  obtain ⟨x, hx, -, hmax⟩ := finite_exists_undominated ha hf hy
  exact ⟨x, hx, fun z hz => hc.not_strictPart_iff.1 (hmax z hz)⟩

/-- A complete relation generates a choice function on the nonempty finite sets iff its strict part
is acyclic. This is why the book assumes acyclicity on p. 23. -/
theorem claim_2_1_choice_exists_iff_acyclic (hc : CompleteRel R) :
    (∃ c : ChoiceFunction X, c.budgets = {B | B.Finite ∧ B.Nonempty} ∧
      c.StronglyRationalizes R) ↔ AcyclicRel (StrictPart R) := by
  constructor
  · rintro ⟨c, hb, hR⟩ x y hxy hyx
    obtain ⟨n, s, rfl, rfl, hs⟩ := reflTransGen_iff_seq.1 hxy
    have hB : s '' Set.Iic n ∈ c.budgets := by
      rw [hb]
      exact ⟨(Set.finite_Iic n).image s, s 0, 0, Nat.zero_le n, rfl⟩
    obtain ⟨z, hz⟩ := c.choice_nonempty _ hB
    rw [hR _ hB] at hz
    obtain ⟨⟨i, hi, rfl⟩, hbest⟩ := hz
    rcases i with _ | i
    · exact hyx.2 (hbest _ ⟨n, Set.mem_Iic.2 le_rfl, rfl⟩)
    · have hi' : i + 1 ≤ n := hi
      exact (hs i hi').2 (hbest _ ⟨i, Set.mem_Iic.2 ((Nat.le_succ i).trans hi'), rfl⟩)
  · intro ha
    exact ⟨⟨{B | B.Finite ∧ B.Nonempty}, bestElements R, fun _ h => h.2,
      fun _ h => bestElements_nonempty hc ha h.1 h.2, fun _ _ _ h => h.1⟩, rfl, fun _ _ => rfl⟩

/-- The first statement of p. 23: a complete relation with acyclic strict part is a preference
relation iff in every finite set *all* best elements are strictly better than every element that is
not best. -/
theorem claim_2_1_transitive_iff (hc : CompleteRel R) (ha : AcyclicRel (StrictPart R)) :
    IsPreference R ↔ ∀ B : Set X, B.Finite → ∀ y ∈ B, y ∉ bestElements R B →
      ∀ x ∈ bestElements R B, StrictPart R x y := by
  constructor
  · intro hR B _ y hy hn x hx
    have : ∃ z ∈ B, ¬ R y z := by
      by_contra hall
      push Not at hall
      exact hn ⟨hy, hall⟩
    obtain ⟨z, hz, hyz⟩ := this
    exact hR.trans.weak_strict (hx.2 z hz) (hc.strictPart_iff.2 hyz)
  · refine fun h => ⟨hc, fun x y z hxy hyz => ?_⟩
    by_contra hxz
    have hf : ({x, y, z} : Set X).Finite := Set.toFinite _
    have hx : x ∉ bestElements R {x, y, z} := fun hx => hxz (hx.2 z (by simp))
    have hy : y ∉ bestElements R {x, y, z} := fun hy => (h _ hf x (by simp) hx y hy).2 hxy
    have hz : z ∉ bestElements R {x, y, z} := fun hz => (h _ hf y (by simp) hy z hz).2 hyz
    obtain ⟨a, haB⟩ := bestElements_nonempty hc ha hf ⟨x, by simp⟩
    rcases haB.1 with rfl | rfl | rfl
    · exact hx haB
    · exact hy haB
    · exact hz haB

/-- Acyclicity cannot be dropped from the first statement of p. 23: a cycle of three alternatives
satisfies the condition on best elements, because the whole set has no best element. -/
theorem claim_2_1_transitive_iff_acyclic_needed : ∃ R : Fin 3 → Fin 3 → Prop, CompleteRel R ∧
    (∀ B : Set (Fin 3), B.Finite → ∀ y ∈ B, y ∉ bestElements R B →
      ∀ x ∈ bestElements R B, StrictPart R x y) ∧ ¬ IsPreference R := by
  refine ⟨fun a b => b = a ∨ b = a + 1, by unfold CompleteRel; decide, ?_, fun h => ?_⟩
  · rintro B - y hy hn x hx
    have hxy : x ≠ y := by
      rintro rfl
      exact hn hx
    have key : ∀ x y : Fin 3, x ≠ y → (y = x ∨ y = x + 1) →
        StrictPart (fun a b : Fin 3 => b = a ∨ b = a + 1) x y := by
      unfold StrictPart
      decide
    exact key x y hxy (hx.2 y hy)
  · have := h.trans 0 1 2 (by decide) (by decide)
    revert this
    decide

/-- The second statement of p. 23: a complete relation is quasitransitive iff in every finite set
every element that is not best is strictly worse than *some* best element. The book assumes the
strict part acyclic; this is not needed here. -/
theorem claim_2_1_quasitransitive_iff (hc : CompleteRel R) :
    Quasitransitive R ↔ ∀ B : Set X, B.Finite → ∀ y ∈ B, y ∉ bestElements R B →
      ∃ x ∈ bestElements R B, StrictPart R x y := by
  constructor
  · intro hq B hf y hy hn
    obtain ⟨x, hx, hxy, hmax⟩ := quasitransitive_exists_undominated hq hf hy
    have hxb : x ∈ bestElements R B := ⟨hx, fun z hz => hc.not_strictPart_iff.1 (hmax z hz)⟩
    rcases hxy with rfl | hxy
    · exact absurd hxb hn
    · exact ⟨x, hxb, hxy⟩
  · intro h x y z hxy hyz
    have hy : y ∉ bestElements R {x, y, z} := fun hy => hxy.2 (hy.2 x (by simp))
    have hz : z ∉ bestElements R {x, y, z} := fun hz => hyz.2 (hz.2 y (by simp))
    obtain ⟨a, ha, haz⟩ := h {x, y, z} (Set.toFinite _) z (by simp) hz
    rcases ha.1 with rfl | rfl | rfl
    · exact haz
    · exact absurd ha hy
    · exact absurd ha hz

end CE.AbstractChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Weak rationalization

Chambers and Echenique, *Revealed Preference Theory*, §2.3, pp. 24-28: Theorem 2.18, the revealed
preference pair `⟨≽ᴿ, ≻ᴿ⟩` relative to an order pair `⟨≥, >⟩`, the generalized axiom of revealed
preference, Theorem 2.19 with its utility representation, footnote 3, Proposition 2.20,
Theorem 2.21 and the remarks after it. The set of alternatives and the family of budgets are
arbitrary: infinitely many observations are allowed.

`⟨≥, >⟩` is given by two relations `ge` and `gt`; the first member `≽ᴿ` of the revealed pair is
`c.Revealed`, the second is `c.StrictlyRevealedWrt gt`.

Departures. Each theorem carries only the hypotheses it uses. In Theorem 2.19 "rationalization
implies the axiom" holds for every pair `⟨≥, >⟩` and all budgets. Proposition 2.20 and
Theorem 2.21 hold without the condition `x > y ≥ z → x > z` except for quasitransitivity, and
Theorem 2.21 does not need comprehensive budgets.
-/

namespace CE.AbstractChoice

open CE.Foundations Relation

variable {X : Type*} {c : ChoiceFunction X} {R ge gt : X → X → Prop}

/-- `x ≻ᴿ y` relative to `>` (p. 25): `x` is chosen from a budget that contains `y` and some
`z > y`. -/
def ChoiceFunction.StrictlyRevealedWrt (c : ChoiceFunction X) (gt : X → X → Prop) (x y : X) :
    Prop :=
  ∃ B ∈ c.budgets, x ∈ B ∧ y ∈ B ∧ x ∈ c.choice B ∧ ∃ z ∈ B, gt z y

/-- The **generalized axiom of revealed preference** relative to `>` (p. 25): the pair `⟨≽ᴿ, ≻ᴿ⟩`
is acyclic. -/
def ChoiceFunction.GeneralizedAxiom (c : ChoiceFunction X) (gt : X → X → Prop) : Prop :=
  AcyclicPair c.Revealed (c.StrictlyRevealedWrt gt)

/-- `x > y ≥ z` implies `x > z`: the condition on `⟨≥, >⟩` in Theorem 2.19 (p. 26). -/
def StrictWeakTrans (ge gt : X → X → Prop) : Prop := ∀ x y z, gt x y → ge y z → gt x z

/-- The relation `>⁻¹` of p. 27: `x` is related to `y` when `y > x` is false. -/
def NotBelow (gt : X → X → Prop) (x y : X) : Prop := ¬ gt y x

/-- `⟨≽ᴿ, ≻ᴿ⟩` is an order pair (p. 25). -/
theorem claim_2_3_revealed_isOrderPair (c : ChoiceFunction X) (gt : X → X → Prop) :
    IsOrderPair c.Revealed (c.StrictlyRevealedWrt gt) :=
  fun _ _ ⟨B, hB, hx, hy, hc, _⟩ => ⟨B, hB, hx, hy, hc⟩

/-- Complete indifference weakly rationalizes every choice function (p. 25). -/
theorem claim_2_3_indifference_rationalizes (c : ChoiceFunction X) :
    ChoiceFunction.WeaklyRationalizes (fun _ _ => True) c :=
  fun B hB _ hx => ⟨c.choice_subset B hB hx, fun _ _ => trivial⟩

/-- **Theorem 2.18** (Chambers-Echenique, p. 25): a binary relation weakly rationalizes `c` iff it
contains the revealed preference relation. -/
theorem theorem_2_18 (R : X → X → Prop) (c : ChoiceFunction X) :
    ChoiceFunction.WeaklyRationalizes R c ↔ ∀ x y, c.Revealed x y → R x y :=
  ⟨fun h _ y ⟨B, hB, _, hy, hc⟩ => (h B hB hc).2 y hy, fun h B hB x hx =>
    ⟨c.choice_subset B hB hx, fun y hy => h x y ⟨B, hB, c.choice_subset B hB hx, hy, hx⟩⟩⟩

/-! ### The three observations in the proof of Theorem 2.19 -/

/-- First observation (p. 26): `x ≽ᴿ y ≥ z` implies `x ≽ᴿ z`. -/
theorem claim_2_3_observation_a (hB : ∀ B ∈ c.budgets, Comprehensive ge B) {x y z : X}
    (hxy : c.Revealed x y) (hyz : ge y z) : c.Revealed x z := by
  obtain ⟨B, hBc, hx, hy, hc⟩ := hxy
  exact ⟨B, hBc, hx, hB B hBc y hy z hyz, hc⟩

/-- Second observation (p. 26): `x ≽ᴿ y > z` implies `x ≻ᴿ z`. -/
theorem claim_2_3_observation_b (hp : IsOrderPair ge gt)
    (hB : ∀ B ∈ c.budgets, Comprehensive ge B) {x y z : X}
    (hxy : c.Revealed x y) (hyz : gt y z) : c.StrictlyRevealedWrt gt x z := by
  obtain ⟨B, hBc, hx, hy, hc⟩ := hxy
  exact ⟨B, hBc, hx, hB B hBc y hy z (hp y z hyz), hc, y, hy, hyz⟩

/-- Third observation (p. 26): `x ≻ᴿ y ≥ z` implies `x ≻ᴿ z`. -/
theorem claim_2_3_observation_c (ht : StrictWeakTrans ge gt)
    (hB : ∀ B ∈ c.budgets, Comprehensive ge B) {x y z : X}
    (hxy : c.StrictlyRevealedWrt gt x y) (hyz : ge y z) : c.StrictlyRevealedWrt gt x z := by
  obtain ⟨B, hBc, hx, hy, hc, w, hw, hwy⟩ := hxy
  exact ⟨B, hBc, hx, hB B hBc y hy z hyz, hc, w, hw, ht w y z hwy hyz⟩

/-- The normal form (2.1) on p. 26: a chain of comparisons `≽ᴿ` or `≥` is a chain of `≥`, or a
chain of `≥` followed by a nonempty chain of `≽ᴿ`. -/
theorem claim_2_3_normal_form (hB : ∀ B ∈ c.budgets, Comprehensive ge B) {x y : X}
    (h : ReflTransGen (fun a b => c.Revealed a b ∨ ge a b) x y) :
    ReflTransGen ge x y ∨
      ∃ a b, ReflTransGen ge x a ∧ ReflTransGen c.Revealed a b ∧ c.Revealed b y := by
  induction h with
  | refl => exact Or.inl ReflTransGen.refl
  | @tail y z _ hyz ih =>
    rcases ih with ih | ⟨a, b, hxa, hab, hby⟩ <;> rcases hyz with hyz | hyz
    · exact Or.inr ⟨y, y, ih, ReflTransGen.refl, hyz⟩
    · exact Or.inl (ih.tail hyz)
    · exact Or.inr ⟨a, y, hxa, hab.tail hby, hyz⟩
    · exact Or.inr ⟨a, b, hxa, hab, claim_2_3_observation_a hB hby hyz⟩

/-- The main step in the proof of Theorem 2.19 (p. 26): `⟨≽ᴿ ∪ ≥, >⟩` is an acyclic order pair. -/
theorem claim_2_3_union_acyclic (hp : IsOrderPair ge gt) (ha : AcyclicPair ge gt)
    (ht : StrictWeakTrans ge gt) (hB : ∀ B ∈ c.budgets, Comprehensive ge B)
    (hg : c.GeneralizedAxiom gt) :
    IsOrderPair (fun x y => c.Revealed x y ∨ ge x y) gt ∧
      AcyclicPair (fun x y => c.Revealed x y ∨ ge x y) gt := by
  refine ⟨fun x y h => Or.inr (hp x y h), fun x y hxy hyx => ?_⟩
  rcases claim_2_3_normal_form hB hxy with h | ⟨a, b, hxa, hab, hby⟩
  · exact ha x y h hyx
  · refine hg a b hab ?_
    have hbx := claim_2_3_observation_b hp hB hby hyx
    clear hxy hab
    induction hxa with
    | refl => exact hbx
    | tail _ hst ih =>
      exact claim_2_3_observation_c ht hB ih hst

/-- Footnote 3 (p. 26): `⟨≽ᴿ ∪ ≥, ≻ᴿ ∪ >⟩` is an acyclic order pair too. -/
theorem claim_2_3_footnote_3 (hp : IsOrderPair ge gt) (ha : AcyclicPair ge gt)
    (ht : StrictWeakTrans ge gt) (hB : ∀ B ∈ c.budgets, Comprehensive ge B)
    (hg : c.GeneralizedAxiom gt) :
    IsOrderPair (fun x y => c.Revealed x y ∨ ge x y)
        (fun x y => c.StrictlyRevealedWrt gt x y ∨ gt x y) ∧
      AcyclicPair (fun x y => c.Revealed x y ∨ ge x y)
        (fun x y => c.StrictlyRevealedWrt gt x y ∨ gt x y) := by
  have hU := (claim_2_3_union_acyclic hp ha ht hB hg).2
  refine ⟨fun x y h => h.imp (claim_2_3_revealed_isOrderPair c gt x y) (hp x y),
    fun x y hxy hyx => ?_⟩
  rcases hyx with ⟨B, hBc, hy, _, hc, z, hz, hzx⟩ | hyx
  · exact hU x z (hxy.tail (Or.inl ⟨B, hBc, hy, hz, hc⟩)) hzx
  · exact hU x y hxy hyx

/-! ### Theorem 2.19 -/

/-- Theorem 2.19, necessity (p. 26), for every pair `⟨≥, >⟩` and every family of budgets: weak
rationalization by a transitive monotonic relation implies the generalized axiom. -/
theorem theorem_2_19_necessity (hR : TransitiveRel R) (hm : MonotonicWrt R ge gt)
    (hw : ChoiceFunction.WeaklyRationalizes R c) : c.GeneralizedAxiom gt := by
  refine hR.acyclicPair.of_extends ⟨(theorem_2_18 R c).1 hw, ?_⟩
  rintro x y ⟨B, hBc, _, _, hc, z, hz, hzy⟩
  exact hR.weak_strict ((hw B hBc hc).2 z hz) (hm.2 z y hzy)

/-- **Theorem 2.19** (Chambers-Echenique, p. 26). Let `⟨≥, >⟩` be an acyclic order pair such that
`x > y ≥ z` implies `x > z`, and let all budgets be comprehensive. A preference relation that is
monotonic with respect to `⟨≥, >⟩` and weakly rationalizes `c` exists iff `c` satisfies the
generalized axiom of revealed preference. -/
theorem theorem_2_19 (hp : IsOrderPair ge gt) (ha : AcyclicPair ge gt)
    (ht : StrictWeakTrans ge gt) (hB : ∀ B ∈ c.budgets, Comprehensive ge B) :
    (∃ R : X → X → Prop, IsPreference R ∧ MonotonicWrt R ge gt ∧
      ChoiceFunction.WeaklyRationalizes R c) ↔ c.GeneralizedAxiom gt := by
  constructor
  · rintro ⟨R, hR, hm, hw⟩
    exact theorem_2_19_necessity hR.trans hm hw
  · intro hg
    obtain ⟨hpU, haU⟩ := claim_2_3_union_acyclic hp ha ht hB hg
    obtain ⟨R, hR, he⟩ := (theorem_1_5 hpU).2 haU
    exact ⟨R, hR, ⟨fun x y h => he.1 x y (Or.inr h), he.2⟩,
      (theorem_2_18 R c).2 fun x y h => he.1 x y (Or.inl h)⟩

/-- The relation `x ≽ y ↔ u(x) ≥ u(y)` of a utility function is a preference relation. -/
theorem weak_utility_isPreference (u : X → ℝ) : IsPreference fun x y => u y ≤ u x :=
  ⟨fun _ _ => le_total _ _, fun _ _ _ h h' => h'.trans h⟩

/-- The relation `U` of p. 27: chains of `S`-comparisons, one of which at least is a
`T`-comparison. -/
def ChainThrough (S T : X → X → Prop) (x y : X) : Prop :=
  ∃ a b, ReflTransGen S x a ∧ T a b ∧ ReflTransGen S b y

/-- `U` is transitive when `T ⊆ S` (p. 27). -/
theorem claim_2_3_chainThrough_transitive {S T : X → X → Prop} (h : IsOrderPair S T) :
    TransitiveRel (ChainThrough S T) := by
  rintro x y z ⟨a, b, hxa, hab, hby⟩ ⟨a', b', hya, hab', hbz⟩
  exact ⟨a', b', ((hxa.tail (h a b hab)).trans hby).trans hya, hab', hbz⟩

/-- The utility `u(x) = ∑ {2⁻ᵏ : x U yₖ}` of p. 27, for a relation `U` and a sequence `y`. -/
noncomputable def seriesUtility (U : X → X → Prop) (y : ℕ → X) (x : X) : ℝ :=
  ∑' k, Set.indicator {k | U x (y k)} (fun k => (1 / 2 : ℝ) ^ k) k

theorem weak_series_summable (s : Set ℕ) :
    Summable (Set.indicator s fun k => (1 / 2 : ℝ) ^ k) :=
  summable_geometric_two.indicator s

/-- The utility `u` increases with the set of `yₖ` below `x`. -/
theorem weak_seriesUtility_le {U : X → X → Prop} {y : ℕ → X} {a b : X}
    (h : ∀ k, U b (y k) → U a (y k)) : seriesUtility U y b ≤ seriesUtility U y a :=
  (weak_series_summable _).tsum_le_tsum
    (Set.indicator_le_indicator_of_subset h fun _ => by positivity) (weak_series_summable _)

/-- The utility `u` increases strictly when some `yₖ` is added. -/
theorem weak_seriesUtility_lt {U : X → X → Prop} {y : ℕ → X} {a b : X}
    (h : ∀ k, U b (y k) → U a (y k)) {k : ℕ} (ha : U a (y k)) (hb : ¬ U b (y k)) :
    seriesUtility U y b < seriesUtility U y a := by
  refine Summable.tsum_lt_tsum (i := k)
    (Set.indicator_le_indicator_of_subset h fun _ => by positivity) ?_
    (weak_series_summable _) (weak_series_summable _)
  rw [Set.indicator_of_notMem (show k ∉ {k | U b (y k)} from hb),
    Set.indicator_of_mem (show k ∈ {k | U a (y k)} from ha)]
  positivity

/-- An acyclic order pair `⟨S, T⟩` has a utility function when a countable set separates the pairs
of a relation `gt ⊆ T`: `u` is weakly increasing along `S` and strictly increasing along `gt`. This
is the construction on p. 27, for arbitrary pairs. -/
theorem weak_exists_utility {S T gt : X → X → Prop} (hST : IsOrderPair S T)
    (ha : AcyclicPair S T) (hgt : ∀ x y, gt x y → T x y) {Y : Set X} (hY : Y.Countable)
    (hd : ∀ x z, gt x z → ∃ y ∈ Y, gt x y ∧ gt y z) :
    ∃ u : X → ℝ, (∀ x y, S x y → u y ≤ u x) ∧ ∀ x y, gt x y → u y < u x := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨fun _ => 0, fun x => (hX.false x).elim, fun x => (hX.false x).elim⟩
  obtain ⟨y, hy⟩ := Set.countable_iff_exists_subset_range.1 hY
  have hmono : ∀ a b, S a b → ∀ k, ChainThrough S T b (y k) → ChainThrough S T a (y k) :=
    fun a b hab k ⟨p, q, hbp, hpq, hq⟩ => ⟨p, q, ReflTransGen.head hab hbp, hpq, hq⟩
  refine ⟨seriesUtility (ChainThrough S T) y, fun a b hab => weak_seriesUtility_le (hmono a b hab),
    fun a b hab => ?_⟩
  obtain ⟨w, hw, haw, hwb⟩ := hd a b hab
  obtain ⟨k, rfl⟩ := hy hw
  refine weak_seriesUtility_lt (hmono a b (hST _ _ (hgt _ _ hab))) (k := k)
    ⟨a, y k, ReflTransGen.refl, hgt _ _ haw, ReflTransGen.refl⟩ ?_
  rintro ⟨p, q, hbp, hpq, hq⟩
  exact ha q p ((hq.tail (hST _ _ (hgt _ _ hwb))).trans hbp) hpq

/-- **Theorem 2.19** (Chambers-Echenique, p. 26), utility representation. If moreover there is a
countable set `Y` such that `x > z` implies `x > y > z` for some `y ∈ Y`, the generalized axiom is
equivalent to weak rationalization by a utility function `u` whose preference relation is monotonic
with respect to `⟨≥, >⟩`. -/
theorem theorem_2_19_utility (hp : IsOrderPair ge gt) (ha : AcyclicPair ge gt)
    (ht : StrictWeakTrans ge gt) (hB : ∀ B ∈ c.budgets, Comprehensive ge B) {Y : Set X}
    (hY : Y.Countable) (hd : ∀ x z, gt x z → ∃ y ∈ Y, gt x y ∧ gt y z) :
    (∃ u : X → ℝ, MonotonicWrt (fun x y => u y ≤ u x) ge gt ∧
      ChoiceFunction.WeaklyRationalizes (fun x y => u y ≤ u x) c) ↔ c.GeneralizedAxiom gt := by
  constructor
  · rintro ⟨u, hm, hw⟩
    exact theorem_2_19_necessity (weak_utility_isPreference u).trans hm hw
  · intro hg
    obtain ⟨hpU, haU⟩ := claim_2_3_footnote_3 hp ha ht hB hg
    obtain ⟨u, hu, hlt⟩ := weak_exists_utility hpU haU (fun _ _ => Or.inr) hY hd
    exact ⟨u, ⟨fun x y h => hu x y (Or.inr h), fun x y h => ⟨(hlt x y h).le, (hlt x y h).not_ge⟩⟩,
      (theorem_2_18 _ c).2 fun x y h => hu x y (Or.inl h)⟩

/-! ### Proposition 2.20 and Theorem 2.21 -/

/-- The strict part of `>⁻¹` is `>` when `⟨≥, >⟩` is an acyclic order pair. -/
theorem weak_strictPart_notBelow (hp : IsOrderPair ge gt) (ha : AcyclicPair ge gt) (x y : X) :
    StrictPart (NotBelow gt) x y ↔ gt x y :=
  ⟨fun h => not_not.1 h.2, fun h => ⟨ha x y (ReflTransGen.single (hp x y h)), not_not.2 h⟩⟩

/-- `>⁻¹` is complete (Proposition 2.20, p. 27). -/
theorem proposition_2_20_complete (hp : IsOrderPair ge gt) (ha : AcyclicPair ge gt) :
    CompleteRel (NotBelow gt) := by
  intro x y
  by_contra h
  rw [not_or] at h
  exact ha y x (ReflTransGen.single (hp y x (not_not.1 h.1))) (not_not.1 h.2)

/-- `>⁻¹` is monotonic with respect to `⟨≥, >⟩` (Proposition 2.20, p. 27). -/
theorem proposition_2_20_monotonic (hp : IsOrderPair ge gt) (ha : AcyclicPair ge gt) :
    MonotonicWrt (NotBelow gt) ge gt :=
  ⟨fun x y h => ha x y (ReflTransGen.single h), fun x y => (weak_strictPart_notBelow hp ha x y).2⟩

/-- **Proposition 2.20** (Chambers-Echenique, p. 27): for an acyclic order pair such that
`x > y ≥ z` implies `x > z`, the relation `>⁻¹` is complete, quasitransitive and monotonic with
respect to `⟨≥, >⟩`. -/
theorem proposition_2_20 (hp : IsOrderPair ge gt) (ha : AcyclicPair ge gt)
    (ht : StrictWeakTrans ge gt) :
    CompleteRel (NotBelow gt) ∧ Quasitransitive (NotBelow gt) ∧
      MonotonicWrt (NotBelow gt) ge gt := by
  refine ⟨proposition_2_20_complete hp ha, fun x y z hxy hyz => ?_,
    proposition_2_20_monotonic hp ha⟩
  rw [weak_strictPart_notBelow hp ha] at hxy hyz ⊢
  exact ht x y z hxy (hp y z hyz)

/-- **Theorem 2.21** (Chambers-Echenique, p. 27): for an acyclic order pair `⟨≥, >⟩`, weak
rationalization by some complete monotonic relation, irreflexivity of `≻ᴿ`, and weak
rationalization by `>⁻¹` are equivalent. The two further assumptions of the book (`x > y ≥ z`
implies `x > z`, comprehensive budgets) are not needed. -/
theorem theorem_2_21 (hp : IsOrderPair ge gt) (ha : AcyclicPair ge gt) (c : ChoiceFunction X) :
    List.TFAE [
      ∃ R : X → X → Prop, CompleteRel R ∧ MonotonicWrt R ge gt ∧
        ChoiceFunction.WeaklyRationalizes R c,
      ∀ x, ¬ c.StrictlyRevealedWrt gt x x,
      ChoiceFunction.WeaklyRationalizes (NotBelow gt) c] := by
  tfae_have 1 → 2 := by
    rintro ⟨R, -, hm, hw⟩ x ⟨B, hB, _, _, hc, y, hy, hyx⟩
    exact (hm.2 y x hyx).2 ((hw B hB hc).2 y hy)
  tfae_have 2 → 3 := fun h B hB x hx =>
    have hxB := c.choice_subset B hB hx
    ⟨hxB, fun y hy hyx => h x ⟨B, hB, hxB, hxB, hx, y, hy, hyx⟩⟩
  tfae_have 3 → 1 := fun h =>
    ⟨_, proposition_2_20_complete hp ha, proposition_2_20_monotonic hp ha, h⟩
  tfae_finish

/-- The remark after Theorem 2.21 (p. 28): the empirical content of condition (II) is that chosen
elements lie on the boundary of the budget, that is, nothing in the budget is `>` them. -/
theorem claim_2_3_boundary (c : ChoiceFunction X) (gt : X → X → Prop) :
    (∀ x, ¬ c.StrictlyRevealedWrt gt x x) ↔
      ∀ B ∈ c.budgets, ∀ x ∈ c.choice B, ¬ ∃ y ∈ B, gt y x :=
  ⟨fun h B hB x hx hy => h x ⟨B, hB, c.choice_subset B hB hx, c.choice_subset B hB hx, hx, hy⟩,
    fun h x ⟨B, hB, _, _, hx, hy⟩ => h B hB x hx hy⟩

/-- The remark after Theorem 2.21 (p. 28): among complete monotonic relations, quasitransitivity
adds no empirical content to weak rationalization. -/
theorem claim_2_3_quasitransitivity_no_content (hp : IsOrderPair ge gt) (ha : AcyclicPair ge gt)
    (ht : StrictWeakTrans ge gt) (c : ChoiceFunction X) :
    (∃ R : X → X → Prop, CompleteRel R ∧ MonotonicWrt R ge gt ∧
      ChoiceFunction.WeaklyRationalizes R c) ↔
    ∃ R : X → X → Prop, CompleteRel R ∧ Quasitransitive R ∧ MonotonicWrt R ge gt ∧
      ChoiceFunction.WeaklyRationalizes R c := by
  constructor
  · intro h
    have hw := ((theorem_2_21 hp ha c).out 1 3).1 h
    obtain ⟨h1, h2, h3⟩ := proposition_2_20 hp ha ht
    exact ⟨_, h1, h2, h3, hw⟩
  · rintro ⟨R, h1, -, h3, h4⟩
    exact ⟨R, h1, h3, h4⟩

/-- The generalized axiom implies condition (II) of Theorem 2.21. The converse fails:
`claim_2_3_preference_has_content`. -/
theorem claim_2_3_axiom_implies_boundary (h : c.GeneralizedAxiom gt) (x : X) :
    ¬ c.StrictlyRevealedWrt gt x x := h x x ReflTransGen.refl

end CE.AbstractChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Weak rationalization of families of observations

Chambers and Echenique, *Revealed Preference Theory*, §2.3, pp. 25-27, in the form used for demand
data (p. 36): a family of observations `(x k, B k)`, with an arbitrary index set, is a choice
function, and Theorem 2.19 is restated for it. The module also identifies which orders on Euclidean
space satisfy the hypotheses of Theorem 2.19: both `⟨≥, >⟩` and `⟨≥, ≫⟩` are acyclic order pairs
with `x > y ≥ z → x > z`; the countable order-dense set of the utility representation exists for
`⟨≥, ≫⟩` but not for `⟨≥, >⟩` when there are two goods.
-/

namespace CE.AbstractChoice

open CE.Foundations Relation

variable {X K : Type*}

/-- The choice function of a family of observations `x k ∈ B k` (p. 36): the budgets are the sets
`B k`, and `c(S)` consists of the `x k` with `B k = S`. -/
def ChoiceFunction.ofObservations (x : K → X) (B : K → Set X) (h : ∀ k, x k ∈ B k) :
    ChoiceFunction X where
  budgets := Set.range B
  choice S := {a | ∃ k, B k = S ∧ x k = a}
  budget_nonempty := by
    rintro _ ⟨k, rfl⟩
    exact ⟨x k, h k⟩
  choice_nonempty := by
    rintro _ ⟨k, rfl⟩
    exact ⟨x k, k, rfl, rfl⟩
  choice_subset := by
    rintro _ ⟨k, rfl⟩ _ ⟨l, hl, rfl⟩
    exact hl ▸ h l

variable {x : K → X} {B : K → Set X} {h : ∀ k, x k ∈ B k} {R ge gt : X → X → Prop}

/-- `a ≽ᴿ b` for a family of observations: `a = x k` and `b ∈ B k` for some `k`. -/
theorem weak_revealed_ofObservations {a b : X} :
    (ChoiceFunction.ofObservations x B h).Revealed a b ↔ ∃ k, x k = a ∧ b ∈ B k := by
  constructor
  · rintro ⟨_, _, _, hb, k, rfl, hk⟩
    exact ⟨k, hk, hb⟩
  · rintro ⟨k, rfl, hb⟩
    exact ⟨B k, ⟨k, rfl⟩, h k, hb, k, rfl, rfl⟩

/-- `a ≻ᴿ b` for a family of observations: `a = x k`, `b ∈ B k` and some `z ∈ B k` is `> b`. -/
theorem weak_strictlyRevealed_ofObservations {a b : X} :
    (ChoiceFunction.ofObservations x B h).StrictlyRevealedWrt gt a b ↔
      ∃ k, x k = a ∧ b ∈ B k ∧ ∃ z ∈ B k, gt z b := by
  constructor
  · rintro ⟨_, _, _, hb, ⟨k, rfl, hk⟩, hz⟩
    exact ⟨k, hk, hb, hz⟩
  · rintro ⟨k, rfl, hb, hz⟩
    exact ⟨B k, ⟨k, rfl⟩, h k, hb, ⟨k, rfl, rfl⟩, hz⟩

/-- Weak rationalization of a family of observations: every `x k` is a best element of `B k`. -/
theorem weak_rationalizes_ofObservations :
    ChoiceFunction.WeaklyRationalizes R (ChoiceFunction.ofObservations x B h) ↔
      ∀ k, ∀ y ∈ B k, R (x k) y := by
  constructor
  · exact fun hw k y hy => (hw (B k) ⟨k, rfl⟩ ⟨k, rfl, rfl⟩).2 y hy
  · rintro hw _ ⟨k, rfl⟩ _ ⟨l, hl, rfl⟩
    exact ⟨hl ▸ h l, fun y hy => hw l y (hl ▸ hy)⟩

/-- The strict part of the relation of a utility function. -/
theorem weak_strictPart_utility (u : X → ℝ) (a b : X) :
    StrictPart (fun x y => u y ≤ u x) a b ↔ u b < u a := lt_iff_le_not_ge.symm

/-- Theorem 2.19 (p. 26) for a family of observations with an arbitrary index set. -/
theorem theorem_2_19_observations (h : ∀ k, x k ∈ B k) (hp : IsOrderPair ge gt)
    (ha : AcyclicPair ge gt) (ht : StrictWeakTrans ge gt) (hB : ∀ k, Comprehensive ge (B k)) :
    (∃ R : X → X → Prop, IsPreference R ∧ MonotonicWrt R ge gt ∧ ∀ k, ∀ y ∈ B k, R (x k) y) ↔
      AcyclicPair (fun a b => ∃ k, x k = a ∧ b ∈ B k)
        (fun a b => ∃ k, x k = a ∧ b ∈ B k ∧ ∃ z ∈ B k, gt z b) := by
  have h1 := theorem_2_19 (c := ChoiceFunction.ofObservations x B h) hp ha ht
    (by rintro _ ⟨k, rfl⟩; exact hB k)
  simpa only [weak_rationalizes_ofObservations, ChoiceFunction.GeneralizedAxiom, AcyclicPair,
    weak_strictlyRevealed_ofObservations, funext₂ fun a b =>
      propext (weak_revealed_ofObservations (x := x) (B := B) (h := h) (a := a) (b := b))] using h1

/-- Theorem 2.19 (p. 26) for a family of observations, utility representation. -/
theorem theorem_2_19_observations_utility (h : ∀ k, x k ∈ B k) (hp : IsOrderPair ge gt)
    (ha : AcyclicPair ge gt) (ht : StrictWeakTrans ge gt) (hB : ∀ k, Comprehensive ge (B k))
    {Y : Set X} (hY : Y.Countable) (hd : ∀ x z, gt x z → ∃ y ∈ Y, gt x y ∧ gt y z) :
    (∃ u : X → ℝ, (∀ a b, ge a b → u b ≤ u a) ∧ (∀ a b, gt a b → u b < u a) ∧
        ∀ k, ∀ y ∈ B k, u y ≤ u (x k)) ↔
      AcyclicPair (fun a b => ∃ k, x k = a ∧ b ∈ B k)
        (fun a b => ∃ k, x k = a ∧ b ∈ B k ∧ ∃ z ∈ B k, gt z b) := by
  have h1 := theorem_2_19_utility (c := ChoiceFunction.ofObservations x B h) hp ha ht
    (by rintro _ ⟨k, rfl⟩; exact hB k) hY hd
  simpa only [weak_rationalizes_ofObservations, ChoiceFunction.GeneralizedAxiom, AcyclicPair,
    weak_strictlyRevealed_ofObservations, MonotonicWrt, OrderPairExtends, weak_strictPart_utility,
    and_assoc, funext₂ fun a b =>
      propext (weak_revealed_ofObservations (x := x) (B := B) (h := h) (a := a) (b := b))] using h1

/-! ### Orders that satisfy the hypotheses -/

/-- On a preordered type, `≥` with any relation contained in `>` is an acyclic order pair. -/
theorem weak_preorder_pair [Preorder X] (hgt : ∀ a b : X, gt a b → b < a) :
    IsOrderPair (fun a b : X => b ≤ a) gt ∧ AcyclicPair (fun a b : X => b ≤ a) gt := by
  refine ⟨fun a b hab => (hgt a b hab).le, fun a b hab hba => ?_⟩
  have := reflTransGen_eq_of_refl_trans (R := fun a b : X => b ≤ a) (fun _ => le_rfl)
    (fun _ _ _ h1 h2 => h2.trans h1) hab
  exact (hgt b a hba).not_ge this

/-- `⟨≥, >⟩` on a preordered type satisfies the hypotheses of Theorem 2.19. In particular this holds
for every set of consumption bundles. -/
theorem claim_2_3_ge_gt [Preorder X] :
    IsOrderPair (fun a b : X => b ≤ a) (fun a b => b < a) ∧
      AcyclicPair (fun a b : X => b ≤ a) (fun a b => b < a) ∧
      StrictWeakTrans (fun a b : X => b ≤ a) (fun a b => b < a) :=
  ⟨(weak_preorder_pair fun _ _ => id).1, (weak_preorder_pair fun _ _ => id).2,
    fun _ _ _ h1 h2 => h2.trans_lt h1⟩

/-- `⟨≥, ≫⟩` on a set `S` of consumption bundles satisfies the hypotheses of Theorem 2.19. -/
theorem claim_2_3_ge_strong {ι : Type*} [Nonempty ι] (S : Set (ι → ℝ)) :
    IsOrderPair (fun a b : S => b ≤ a) (fun a b => StrongLT b.1 a.1) ∧
      AcyclicPair (fun a b : S => b ≤ a) (fun a b => StrongLT b.1 a.1) ∧
      StrictWeakTrans (fun a b : S => b ≤ a) (fun a b => StrongLT b.1 a.1) := by
  have := weak_preorder_pair (X := S) (gt := fun a b => StrongLT b.1 a.1)
    fun _ _ h1 => lt_of_strongLT h1
  exact ⟨this.1, this.2, fun _ _ _ h1 h2 i => (h2 i).trans_lt (h1 i)⟩

/-- On an upward closed set of consumption bundles with finitely many goods, for instance all of
Euclidean space or its nonnegative orthant, a countable set lies `≫`-between any two bundles
`x ≫ z`: the countability hypothesis of Theorem 2.19 holds for `⟨≥, ≫⟩`. -/
theorem claim_2_3_countable_dense_strong {ι : Type*} [Finite ι] {S : Set (ι → ℝ)}
    (hS : IsUpperSet S) :
    ∃ Y : Set S, Y.Countable ∧ ∀ a b : S, StrongLT b.1 a.1 →
      ∃ y ∈ Y, StrongLT y.1 a.1 ∧ StrongLT b.1 y.1 := by
  refine ⟨Subtype.val ⁻¹' Set.range fun (q : ι → ℚ) i => (q i : ℝ),
    (Set.countable_range _).preimage Subtype.val_injective, fun a b hab => ?_⟩
  choose q hq using fun i => exists_rat_btwn (hab i)
  exact ⟨⟨fun i => (q i : ℝ), hS (fun i => (hq i).1.le) b.2⟩, ⟨q, rfl⟩, fun i => (hq i).2,
    fun i => (hq i).1⟩

/-- Theorem 2.19 (p. 26) for demand data, with any number of observations. Let `S` be an upward
closed set of consumption bundles with finitely many goods, and let each `x k` be chosen from a
comprehensive budget `B k ⊆ S`. Some utility function that is weakly increasing in `≥` and strictly
increasing in `≫` makes every `x k` a best element of `B k` iff the revealed preference pair for
`⟨≥, ≫⟩` is acyclic. No continuity of the utility is claimed. -/
theorem theorem_2_19_euclidean {ι : Type*} [Finite ι] [Nonempty ι] {S : Set (ι → ℝ)}
    (hS : IsUpperSet S) (x : K → S) (B : K → Set S) (h : ∀ k, x k ∈ B k)
    (hB : ∀ k, Comprehensive (fun a b : S => b ≤ a) (B k)) :
    (∃ u : S → ℝ, Monotone u ∧ (∀ a b : S, StrongLT b.1 a.1 → u b < u a) ∧
        ∀ k, ∀ y ∈ B k, u y ≤ u (x k)) ↔
      AcyclicPair (fun a b => ∃ k, x k = a ∧ b ∈ B k)
        (fun a b => ∃ k, x k = a ∧ b ∈ B k ∧ ∃ z ∈ B k, StrongLT b.1 z.1) := by
  obtain ⟨hp, ha, ht⟩ := claim_2_3_ge_strong S
  obtain ⟨Y, hY, hd⟩ := claim_2_3_countable_dense_strong hS
  rw [← theorem_2_19_observations_utility h hp ha ht hB hY hd]
  exact exists_congr fun u => and_congr_left fun _ => ⟨fun hu a b hab => hu hab,
    fun hu a b hab => hu b a hab⟩

/-- For `⟨≥, >⟩` on the plane there is no such countable set: `(t, 1) > y > (t, 0)` forces
`y₁ = t`. The utility statement of Theorem 2.19 applies to `≫` only. -/
theorem claim_2_3_no_countable_dense_gt :
    ¬ ∃ Y : Set (Fin 2 → ℝ), Y.Countable ∧ ∀ a b : Fin 2 → ℝ, b < a →
      ∃ y ∈ Y, y < a ∧ b < y := by
  rintro ⟨Y, hY, hd⟩
  refine Cardinal.not_countable_real ((hY.image fun y => y 0).mono fun t _ => ?_)
  have hlt : (![t, 0] : Fin 2 → ℝ) < ![t, 1] := by
    refine Pi.lt_def.2 ⟨fun i => ?_, 1, by simp⟩
    fin_cases i <;> simp
  obtain ⟨y, hy, h1, h2⟩ := hd _ _ hlt
  exact ⟨y, hy, le_antisymm (by simpa using h1.le 0) (by simpa using h2.le 0)⟩

end CE.AbstractChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Weak rationalization: instances and counterexamples

Chambers and Echenique, *Revealed Preference Theory*, §2.3, pp. 25-28. Concrete choice functions
that satisfy the hypotheses of Theorems 2.19 and 2.21 (one of them with uncountably many budgets),
the contrast between complete relations and preference relations announced after Theorem 2.21, and
examples showing that neither comprehensive budgets nor the condition `x > y ≥ z → x > z` can be
dropped from Theorem 2.19.
-/

namespace CE.AbstractChoice

open CE.Foundations Relation

/-- An instance with uncountably many budgets: on the real line, choose the largest element `t` of
each budget `(-∞, t]`. Theorem 2.19 applies with a countable order-dense set, and yields a strictly
increasing utility. -/
theorem claim_2_3_instance_real :
    ∃ c : ChoiceFunction ℝ, ¬ c.budgets.Countable ∧
      (∀ B ∈ c.budgets, Comprehensive (fun a b : ℝ => b ≤ a) B) ∧
      (∃ Y : Set ℝ, Y.Countable ∧ ∀ a b : ℝ, b < a → ∃ y ∈ Y, y < a ∧ b < y) ∧
      c.GeneralizedAxiom (fun a b => b < a) ∧
      ∃ u : ℝ → ℝ, StrictMono u ∧
        ChoiceFunction.WeaklyRationalizes (fun x y => u y ≤ u x) c := by
  have hw : ChoiceFunction.WeaklyRationalizes (fun x y : ℝ => id y ≤ id x)
      (ChoiceFunction.ofObservations (id : ℝ → ℝ) Set.Iic fun _ => Set.self_mem_Iic) :=
    weak_rationalizes_ofObservations.2 fun _ _ hy => hy
  refine ⟨ChoiceFunction.ofObservations id Set.Iic fun _ => Set.self_mem_Iic,
    fun hc => ?_, ?_, ?_, ?_, id, strictMono_id, hw⟩
  · have huniv : (Set.univ : Set ℝ) ⊆ Set.Iic ⁻¹' Set.range (Set.Iic : ℝ → Set ℝ) :=
      fun t _ => ⟨t, rfl⟩
    exact Cardinal.not_countable_real ((hc.preimage Set.Iic_injective).mono huniv)
  · rintro _ ⟨t, rfl⟩ a ha b hb
    exact hb.trans ha
  · refine ⟨Set.range fun q : ℚ => (q : ℝ), Set.countable_range _, fun a b hab => ?_⟩
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn hab
    exact ⟨q, ⟨q, rfl⟩, h2, h1⟩
  · exact theorem_2_19_necessity (weak_utility_isPreference id).trans
      ⟨fun _ _ hab => hab, fun a b hab => (strictPart_ge a b).2 hab⟩ hw

/-- The generalized axiom can fail: choosing `0` from the budget `(-∞, 1]`. Weak rationalization by
monotonic preferences is a testable hypothesis. -/
theorem claim_2_3_axiom_testable :
    ∃ c : ChoiceFunction ℝ, (∀ B ∈ c.budgets, Comprehensive (fun a b : ℝ => b ≤ a) B) ∧
      ¬ c.GeneralizedAxiom (fun a b => b < a) := by
  refine ⟨ChoiceFunction.ofObservations (fun _ : Unit => (0 : ℝ)) (fun _ => Set.Iic 1)
    fun _ => Set.mem_Iic.2 zero_le_one, ?_, fun hg => ?_⟩
  · rintro _ ⟨_, rfl⟩ a ha b hb
    exact hb.trans ha
  · exact hg 0 0 ReflTransGen.refl (weak_strictlyRevealed_ofObservations.2
      ⟨(), rfl, Set.mem_Iic.2 zero_le_one, 1, Set.self_mem_Iic, zero_lt_one⟩)

/-- The contrast announced on p. 28: a choice function with comprehensive budgets that is weakly
rationalizable by a complete, quasitransitive, monotonic relation but by no monotonic preference
relation. The order pair has `1 > 0` and `3 > 2`; `0` is chosen from `{0, 2, 3}` and `2` from
`{0, 1, 2}`. -/
theorem claim_2_3_preference_has_content :
    ∃ (ge gt : Fin 4 → Fin 4 → Prop) (c : ChoiceFunction (Fin 4)),
      IsOrderPair ge gt ∧ AcyclicPair ge gt ∧ StrictWeakTrans ge gt ∧
      (∀ B ∈ c.budgets, Comprehensive ge B) ∧
      (∃ R : Fin 4 → Fin 4 → Prop, CompleteRel R ∧ Quasitransitive R ∧ MonotonicWrt R ge gt ∧
        ChoiceFunction.WeaklyRationalizes R c) ∧
      ¬ ∃ R : Fin 4 → Fin 4 → Prop, IsPreference R ∧ MonotonicWrt R ge gt ∧
        ChoiceFunction.WeaklyRationalizes R c := by
  let ge : Fin 4 → Fin 4 → Prop := fun a b => a = b ∨ (a = 1 ∧ b = 0) ∨ (a = 3 ∧ b = 2)
  let gt : Fin 4 → Fin 4 → Prop := fun a b => (a = 1 ∧ b = 0) ∨ (a = 3 ∧ b = 2)
  let x : Bool → Fin 4 := fun k => bif k then 0 else 2
  let B : Bool → Set (Fin 4) := fun k => {a | a ≠ bif k then 1 else 3}
  have hx : ∀ k, x k ∈ B k := by
    change ∀ k, x k ≠ bif k then 1 else 3
    decide
  have hp : IsOrderPair ge gt := fun _ _ => Or.inr
  have ha : AcyclicPair ge gt := by
    refine AcyclicPair.of_extends (R' := fun a b : Fin 4 => b ≤ a)
      (P' := StrictPart fun a b : Fin 4 => b ≤ a)
      (TransitiveRel.acyclicPair fun _ _ _ h1 h2 => h2.trans h1) ⟨?_, ?_⟩
    · decide
    · unfold StrictPart
      decide
  have ht : StrictWeakTrans ge gt := by
    unfold StrictWeakTrans
    decide
  refine ⟨ge, gt, ChoiceFunction.ofObservations x B hx, hp, ha, ht, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    change ∀ a, (a ≠ bif k then 1 else 3) → ∀ b, ge a b → b ≠ bif k then 1 else 3
    revert k
    decide
  · obtain ⟨h1, h2, h3⟩ := proposition_2_20 hp ha ht
    refine ⟨_, h1, h2, h3, weak_rationalizes_ofObservations.2 ?_⟩
    change ∀ k, ∀ y, (y ≠ bif k then 1 else 3) → ¬ gt y (x k)
    decide
  · rintro ⟨R, hR, hm, hw⟩
    have hw' := weak_rationalizes_ofObservations.1 hw
    have h1 : R 0 3 := hw' true 3 (by change (3 : Fin 4) ≠ 1; decide)
    have h2 : R 2 1 := hw' false 1 (by change (1 : Fin 4) ≠ 3; decide)
    have h3 := hm.2 1 0 (Or.inl ⟨rfl, rfl⟩)
    have h4 := hm.2 3 2 (Or.inr ⟨rfl, rfl⟩)
    exact (hR.trans.weak_strict h1 h4).2 (hR.trans.weak_strict h2 h3).1

/-- Comprehensive budgets are needed in Theorem 2.19. Here `1 > 2`, `0` is chosen from `{0, 1}` and
`2` from `{0, 2}`: the generalized axiom holds, but `0 ≽ 1 ≻ 2 ≽ 0` for every monotonic preference
relation that weakly rationalizes the choices. -/
theorem theorem_2_19_needs_comprehensive :
    ∃ (ge gt : Fin 3 → Fin 3 → Prop) (c : ChoiceFunction (Fin 3)),
      IsOrderPair ge gt ∧ AcyclicPair ge gt ∧ StrictWeakTrans ge gt ∧ c.GeneralizedAxiom gt ∧
      ¬ ∃ R : Fin 3 → Fin 3 → Prop, IsPreference R ∧ MonotonicWrt R ge gt ∧
        ChoiceFunction.WeaklyRationalizes R c := by
  let gt : Fin 3 → Fin 3 → Prop := fun a b => a = 1 ∧ b = 2
  let x : Bool → Fin 3 := fun k => bif k then 0 else 2
  let B : Bool → Set (Fin 3) := fun k => {a | a ≠ bif k then 2 else 1}
  have hx : ∀ k, x k ∈ B k := by
    change ∀ k, x k ≠ bif k then 2 else 1
    decide
  refine ⟨gt, gt, ChoiceFunction.ofObservations x B hx, fun _ _ => id, ?_, ?_, ?_, ?_⟩
  · refine AcyclicPair.of_extends (R' := fun a b : Fin 3 => a ≤ b)
      (P' := StrictPart fun a b : Fin 3 => a ≤ b)
      (TransitiveRel.acyclicPair fun _ _ _ h1 h2 => h1.trans h2) ⟨?_, ?_⟩
    · decide
    · unfold StrictPart
      decide
  · unfold StrictWeakTrans
    decide
  · intro a b hab hba
    clear hab
    obtain ⟨k, _, ha, z, hz, hza⟩ := weak_strictlyRevealed_ofObservations.1 hba
    change a ≠ bif k then 2 else 1 at ha
    change z ≠ bif k then 2 else 1 at hz
    clear hba
    revert b k a z
    decide
  · rintro ⟨R, hR, hm, hw⟩
    have hw' := weak_rationalizes_ofObservations.1 hw
    have h1 : R 0 1 := hw' true 1 (by change (1 : Fin 3) ≠ 2; decide)
    have h2 : R 2 0 := hw' false 0 (by change (0 : Fin 3) ≠ 1; decide)
    exact (hR.trans.weak_strict h1 (hm.2 1 2 ⟨rfl, rfl⟩)).2 h2

/-- The condition `x > y ≥ z → x > z` is needed in Theorem 2.19. Here `1 > 2 ≥ 3` but not `1 > 3`,
`0` is chosen from `{0, 1, 2, 3}` and `3` from `{0, 3}`. -/
theorem theorem_2_19_needs_strictWeakTrans :
    ∃ (ge gt : Fin 4 → Fin 4 → Prop) (c : ChoiceFunction (Fin 4)),
      IsOrderPair ge gt ∧ AcyclicPair ge gt ∧ (∀ B ∈ c.budgets, Comprehensive ge B) ∧
      c.GeneralizedAxiom gt ∧
      ¬ ∃ R : Fin 4 → Fin 4 → Prop, IsPreference R ∧ MonotonicWrt R ge gt ∧
        ChoiceFunction.WeaklyRationalizes R c := by
  let ge : Fin 4 → Fin 4 → Prop := fun a b => (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3)
  let gt : Fin 4 → Fin 4 → Prop := fun a b => a = 1 ∧ b = 2
  let x : Bool → Fin 4 := fun k => bif k then 0 else 3
  let B : Bool → Set (Fin 4) := fun k => {a | k = true ∨ a = 0 ∨ a = 3}
  have hx : ∀ k, x k ∈ B k := by
    change ∀ k, k = true ∨ x k = 0 ∨ x k = 3
    decide
  refine ⟨ge, gt, ChoiceFunction.ofObservations x B hx, fun _ _ => Or.inl, ?_, ?_, ?_, ?_⟩
  · refine AcyclicPair.of_extends (R' := fun a b : Fin 4 => a ≤ b)
      (P' := StrictPart fun a b : Fin 4 => a ≤ b)
      (TransitiveRel.acyclicPair fun _ _ _ h1 h2 => h1.trans h2) ⟨?_, ?_⟩
    · decide
    · unfold StrictPart
      decide
  · rintro _ ⟨k, rfl⟩
    change ∀ a, (k = true ∨ a = 0 ∨ a = 3) → ∀ b, ge a b → (k = true ∨ b = 0 ∨ b = 3)
    revert k
    decide
  · intro a b hab hba
    obtain ⟨k, hk, -, z, -, hza⟩ := weak_strictlyRevealed_ofObservations.1 hba
    obtain rfl : a = 2 := hza.2
    rcases ReflTransGen.cases_head hab with rfl | ⟨d, h2d, _⟩
    · revert k
      decide
    · obtain ⟨l, hl, -⟩ := weak_revealed_ofObservations.1 h2d
      revert l
      decide
  · rintro ⟨R, hR, hm, hw⟩
    have hw' := weak_rationalizes_ofObservations.1 hw
    have h1 : R 0 1 := hw' true 1 (Or.inl rfl)
    have h2 : R 3 0 := hw' false 0 (Or.inr (Or.inl rfl))
    exact (hR.trans.weak_strict h1 (hm.2 1 2 ⟨rfl, rfl⟩)).2
      (hR.trans _ _ _ (hm.1 2 3 (Or.inr ⟨rfl, rfl⟩)) h2)

end CE.AbstractChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Subrationalizability and partial congruence

Chambers and Echenique, *Revealed Preference Theory*, §2.4, pp. 28-31: subrationalizability, the
operator `𝒞(Σ')`, partial congruence, Proposition 2.22 and Theorem 2.23 (Fishburn), for arbitrary
sets of alternatives and arbitrary families of budgets with finite `c(B)`. The step from partial
congruence to a strict preference relation follows the book's argument with Zorn's lemma.

Also proved: partial congruence is strictly weaker than congruence; Theorem 2.23 fails when `c(B)`
may be infinite; and a precise form of the remark on falsifiability.

Departures. In Theorem 2.23 finiteness of `c(B)` is used only to pass from partial congruence to
subrationalizability. In the book's proof the family `ℰ` has to consist of nonempty finite
subfamilies, since `𝒞(∅)` is empty.
-/

namespace CE.AbstractChoice

open CE.Foundations Relation

variable {X : Type*} {c : ChoiceFunction X} {R : X → X → Prop}

/-- `c` is **subrationalizable** by `R` (p. 28): every budget has `R`-best elements, and all of them
are chosen. -/
def ChoiceFunction.Subrationalizes (R : X → X → Prop) (c : ChoiceFunction X) : Prop :=
  ∀ B ∈ c.budgets, {x | x ∈ B ∧ ∀ y ∈ B, R x y}.Nonempty ∧
    {x | x ∈ B ∧ ∀ y ∈ B, R x y} ⊆ c.choice B

/-- `𝒞(Σ')` (p. 28): the alternatives available in some budget of `S` and chosen from each budget of
`S` in which they are available. -/
def ChoiceFunction.alwaysChosen (c : ChoiceFunction X) (S : Set (Set X)) : Set X :=
  {x | (∃ B ∈ S, x ∈ B) ∧ ∀ B ∈ S, x ∈ B → x ∈ c.choice B}

/-- **Partial congruence** (p. 28): `𝒞(Σ')` is nonempty for every nonempty finite family `Σ'` of
budgets. -/
def ChoiceFunction.PartiallyCongruent (c : ChoiceFunction X) : Prop :=
  ∀ S ⊆ c.budgets, S.Finite → S.Nonempty → (c.alwaysChosen S).Nonempty

/-- Strong rationalization is weak rationalization together with its dual, subrationalization
(p. 28). -/
theorem claim_2_4_dual (R : X → X → Prop) (c : ChoiceFunction X) :
    ChoiceFunction.StronglyRationalizes R c ↔
      ChoiceFunction.WeaklyRationalizes R c ∧ ChoiceFunction.Subrationalizes R c := by
  constructor
  · exact fun h => ⟨fun B hB => (h B hB).subset,
      fun B hB => ⟨h B hB ▸ c.choice_nonempty B hB, (h B hB).superset⟩⟩
  · exact fun h B hB => (h.1 B hB).antisymm (h.2 B hB).2

/-- For a single budget, `𝒞({B}) = c(B)` (p. 30). -/
theorem claim_2_4_alwaysChosen_singleton {B : Set X} (hB : B ∈ c.budgets) :
    c.alwaysChosen {B} = c.choice B := by
  ext x
  constructor
  · rintro ⟨⟨_, rfl, hx⟩, h⟩
    exact h _ rfl hx
  · intro hx
    refine ⟨⟨B, rfl, c.choice_subset B hB hx⟩, ?_⟩
    rintro _ rfl _
    exact hx

/-- `𝒞(Σ')` is finite when `Σ'` is and every `c(B)` is (p. 30). -/
theorem claim_2_4_alwaysChosen_finite {S : Set (Set X)} (hS : S.Finite)
    (h : ∀ B ∈ S, (c.choice B).Finite) : (c.alwaysChosen S).Finite :=
  (hS.biUnion h).subset fun _ ⟨⟨B, hB, hx⟩, hc⟩ => Set.mem_biUnion hB (hc B hB hx)

/-- Finitely many alternatives, at least one, have a best one for a preference relation. -/
theorem subrational_exists_best (hR : IsPreference R) {ι : Type*} {S : Set ι} (hS : S.Finite)
    (hne : S.Nonempty) (f : ι → X) : ∃ i ∈ S, ∀ j ∈ S, R (f i) (f j) := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact (Set.not_nonempty_empty hne).elim
  | @insert a s _ _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · refine ⟨a, Set.mem_insert _ _, fun j hj => ?_⟩
      rcases hj with rfl | hj
      · exact hR.refl _
      · exact hj.elim
    obtain ⟨i, hi, hb⟩ := ih hs
    rcases hR.complete (f a) (f i) with h | h
    · refine ⟨a, Set.mem_insert _ _, fun j hj => ?_⟩
      rcases hj with rfl | hj
      · exact hR.refl _
      · exact hR.trans _ _ _ h (hb j hj)
    · refine ⟨i, Set.mem_insert_of_mem _ hi, fun j hj => ?_⟩
      rcases hj with rfl | hj
      · exact h
      · exact hb j hj

/-- **Proposition 2.22** (Chambers-Echenique, p. 28): congruence implies partial congruence. -/
theorem proposition_2_22 (h : c.Congruent) : c.PartiallyCongruent := by
  intro S hS hfin hne
  obtain ⟨R, hR, he⟩ := (theorem_1_5 c.revealed_isOrderPair).2 h
  have hch : ∀ B : S, ∃ x, x ∈ c.choice B := fun B => c.choice_nonempty B (hS B.2)
  choose f hf using hch
  have : Finite S := hfin
  have : Nonempty S := hne.to_subtype
  obtain ⟨B, -, hB⟩ := subrational_exists_best hR Set.finite_univ Set.univ_nonempty f
  refine ⟨f B, ⟨B, B.2, c.choice_subset B (hS B.2) (hf B)⟩, fun D hD hx => ?_⟩
  by_contra hn
  exact (he.2 (f ⟨D, hD⟩) (f B) ⟨D, hS hD, c.choice_subset D (hS hD) (hf ⟨D, hD⟩), hx,
    hf ⟨D, hD⟩, hn⟩).2 (hB ⟨D, hD⟩ trivial)

/-- Partial congruence is strictly weaker than congruence (p. 28): `c({0, 1}) = {0}` and
`c({0, 1, 2}) = {0, 1}`. -/
theorem claim_2_4_partial_not_congruent :
    ∃ c : ChoiceFunction (Fin 3), c.PartiallyCongruent ∧ ¬ c.Congruent := by
  classical
  let c : ChoiceFunction (Fin 3) :=
    { budgets := {{0, 1}, Set.univ}
      choice := fun B => if (2 : Fin 3) ∈ B then {0, 1} else {0}
      budget_nonempty := by rintro _ (rfl | rfl) <;> exact ⟨0, by simp⟩
      choice_nonempty := fun B _ => ⟨0, by split_ifs <;> simp⟩
      choice_subset := by rintro _ (rfl | rfl) <;> simp }
  have h0 : ∀ B, (0 : Fin 3) ∈ c.choice B := fun B => by
    change (0 : Fin 3) ∈ (if (2 : Fin 3) ∈ B then ({0, 1} : Set (Fin 3)) else {0})
    split_ifs <;> simp
  refine ⟨c, fun S hS _ ⟨B, hB⟩ => ⟨0, ⟨B, hB, c.choice_subset B (hS hB) (h0 B)⟩,
    fun D _ _ => h0 D⟩, fun hc => ?_⟩
  refine hc 1 0 (ReflTransGen.single ⟨Set.univ, Or.inr rfl, trivial, trivial, ?_⟩)
    ⟨{0, 1}, Or.inl rfl, by simp, by simp, h0 _, ?_⟩
  · simp [c]
  · simp [c]

/-! ### Theorem 2.23: the easier implications -/

/-- Footnote 4 (p. 29): every set has a well-ordering, that is a strict preference relation for
which every nonempty subset has a minimal element. -/
theorem claim_2_4_exists_wellOrdering (X : Type*) :
    ∃ W : X → X → Prop, IsStrictPreference W ∧
      ∀ A : Set X, A.Nonempty → ∃ m ∈ A, ∀ x ∈ A, W x m := by
  obtain ⟨_, hw⟩ := exists_wellFoundedLT X
  have hw' : WellFounded ((· < ·) : X → X → Prop) := hw
  exact ⟨fun x y => y ≤ x, claim_1_1_ge_linear X, fun A hA =>
    ⟨hw'.min A hA, hw'.min_mem A hA, fun x hx => not_lt.1 (hw'.not_lt_min A hx)⟩⟩

/-- Theorem 2.23, (I) implies (II), p. 29, without finiteness: ties are broken by a
well-ordering. -/
theorem theorem_2_23_break_ties (hR : IsPreference R) (h : ChoiceFunction.Subrationalizes R c) :
    ∃ Q : X → X → Prop, IsStrictPreference Q ∧ ChoiceFunction.Subrationalizes Q c := by
  obtain ⟨W, hW, hmin⟩ := claim_2_4_exists_wellOrdering X
  have hle : ∀ x y, (StrictPart R x y ∨ IndiffPart R x y ∧ W y x) → R x y :=
    fun x y hxy => hxy.elim (fun h => h.1) fun h => h.1.1
  refine ⟨fun x y => StrictPart R x y ∨ IndiffPart R x y ∧ W y x, ⟨fun x y => ?_,
    fun x y z hxy hyz => ?_, fun x y hne hxy hyx => ?_⟩, fun B hB => ⟨?_, ?_⟩⟩
  · by_cases h1 : R x y <;> by_cases h2 : R y x
    · exact (hW.complete y x).imp (fun hw => Or.inr ⟨⟨h1, h2⟩, hw⟩)
        fun hw => Or.inr ⟨⟨h2, h1⟩, hw⟩
    · exact Or.inl (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact ((hR.complete x y).elim h1 h2).elim
  · rcases hxy with hxy | ⟨hxy, hw⟩
    · exact Or.inl (hR.trans.strict_weak hxy (hle y z hyz))
    · rcases hyz with hyz | ⟨hyz, hw'⟩
      · exact Or.inl (hR.trans.weak_strict hxy.1 hyz)
      · exact Or.inr ⟨⟨hR.trans _ _ _ hxy.1 hyz.1, hR.trans _ _ _ hyz.2 hxy.2⟩,
          hW.trans _ _ _ hw' hw⟩
  · rcases hxy with hxy | ⟨hI, hw⟩
    · exact hxy.2 (hle y x hyx)
    · rcases hyx with hyx | ⟨_, hw'⟩
      · exact hyx.2 hI.1
      · exact hW.antisymm x y hne hw' hw
  · obtain ⟨m, ⟨hmB, hm⟩, hmW⟩ := hmin _ (h B hB).1
    refine ⟨m, hmB, fun y hy => ?_⟩
    by_cases hym : R y m
    · exact Or.inr ⟨⟨hm y hy, hym⟩, hmW y ⟨hy, fun z hz => hR.trans _ _ _ hym (hm z hz)⟩⟩
    · exact Or.inl ⟨hm y hy, hym⟩
  · exact fun x hx => (h B hB).2 ⟨hx.1, fun y hy => hle x y (hx.2 y hy)⟩

/-- Theorem 2.23, (I) or (II) implies (III), p. 29, without finiteness. -/
theorem theorem_2_23_necessity (hR : IsPreference R) (h : ChoiceFunction.Subrationalizes R c) :
    c.PartiallyCongruent := by
  intro S hS hfin hne
  have hch : ∀ B : S, ∃ x, x ∈ B.1 ∧ ∀ y ∈ B.1, R x y := fun B => (h B (hS B.2)).1
  choose f hfB hf using hch
  have : Finite S := hfin
  have : Nonempty S := hne.to_subtype
  obtain ⟨B, -, hB⟩ := subrational_exists_best hR Set.finite_univ Set.univ_nonempty f
  exact ⟨f B, ⟨B, B.2, hfB B⟩, fun D hD hx => (h D (hS hD)).2
    ⟨hx, fun y hy => hR.trans _ _ _ (hB ⟨D, hD⟩ trivial) (hf ⟨D, hD⟩ y hy)⟩⟩

/-! ### Theorem 2.23: the argument with Zorn's lemma -/

/-- `x ∈ 𝒞(Σ', ≽)` for a partial order `≽` (p. 30): `x` is available in `Σ'` and nothing available
in `Σ'` is strictly above it. -/
def MaximalIn (R : X → X → Prop) (S : Set (Set X)) (x : X) : Prop :=
  (∃ B ∈ S, x ∈ B) ∧ ∀ B ∈ S, ∀ y ∈ B, R y x → y = x

/-- The collection `ℛ` of p. 30: partial orders `≽` with `𝒞(Σ', ≽) ∩ 𝒞(Σ')` nonempty for every
nonempty finite family `Σ'` of budgets. -/
def ChoiceFunction.Admissible (c : ChoiceFunction X) (R : X → X → Prop) : Prop :=
  IsPartialOrderRel R ∧
    ∀ S ⊆ c.budgets, S.Finite → S.Nonempty → ∃ x ∈ c.alwaysChosen S, MaximalIn R S x

/-- Equality belongs to `ℛ` (p. 30). -/
theorem claim_2_4_eq_admissible (h : c.PartiallyCongruent) : c.Admissible Eq := by
  refine ⟨⟨fun _ => rfl, fun _ _ _ => Eq.trans, fun _ _ hne h _ => hne h⟩, fun S hS hf hne => ?_⟩
  obtain ⟨x, hx⟩ := h S hS hf hne
  exact ⟨x, hx, hx.1, fun _ _ _ _ hyx => hyx⟩

/-- On a finite set, finitely many facts each witnessed in a chain of relations are witnessed by one
member of the chain. -/
theorem subrational_chain_finite {K : Set (X → X → Prop)} (hK : IsChain (· ≤ ·) K)
    (hne : K.Nonempty) {T : Set X} (hT : T.Finite) (f : X → X)
    (h : ∀ x ∈ T, ∃ R ∈ K, R (f x) x) : ∃ R ∈ K, ∀ x ∈ T, R (f x) x := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact hne.imp fun R hR => ⟨hR, fun x hx => hx.elim⟩
  | @insert a s _ _ ih =>
    obtain ⟨R, hR, hs⟩ := ih fun x hx => h x (Set.mem_insert_of_mem _ hx)
    obtain ⟨Q, hQ, ha⟩ := h a (Set.mem_insert _ _)
    rcases hK.total hR hQ with hle | hle
    · refine ⟨Q, hQ, fun x hx => ?_⟩
      rcases hx with rfl | hx
      · exact ha
      · exact hle _ _ (hs x hx)
    · refine ⟨R, hR, fun x hx => ?_⟩
      rcases hx with rfl | hx
      · exact hle _ _ ha
      · exact hs x hx

/-- The union of a nonempty chain in `ℛ` belongs to `ℛ` (p. 30). This is where finiteness of the
sets `c(B)` is used. -/
theorem claim_2_4_chain_admissible (hc : ∀ B ∈ c.budgets, (c.choice B).Finite)
    {K : Set (X → X → Prop)} (hK : IsChain (· ≤ ·) K) (hne : K.Nonempty)
    (h : ∀ R ∈ K, c.Admissible R) : c.Admissible fun x y => ∃ R ∈ K, R x y := by
  refine ⟨⟨fun x => ?_, ?_, ?_⟩, fun S hS hf hSne => ?_⟩
  · obtain ⟨R, hR⟩ := hne
    exact ⟨R, hR, (h R hR).1.refl x⟩
  · rintro x y z ⟨R, hR, hxy⟩ ⟨Q, hQ, hyz⟩
    rcases hK.total hR hQ with hle | hle
    · exact ⟨Q, hQ, (h Q hQ).1.trans _ _ _ (hle _ _ hxy) hyz⟩
    · exact ⟨R, hR, (h R hR).1.trans _ _ _ hxy (hle _ _ hyz)⟩
  · rintro x y hne ⟨R, hR, hxy⟩ ⟨Q, hQ, hyx⟩
    rcases hK.total hR hQ with hle | hle
    · exact (h Q hQ).1.antisymm x y hne (hle _ _ hxy) hyx
    · exact (h R hR).1.antisymm x y hne hxy (hle _ _ hyx)
  · by_contra hcon
    have hbad : ∀ x ∈ c.alwaysChosen S, ∃ y, (∃ B ∈ S, y ∈ B) ∧ y ≠ x ∧ ∃ R ∈ K, R y x := by
      intro x hx
      by_contra hn
      refine hcon ⟨x, hx, hx.1, fun B hB y hy hyx => ?_⟩
      by_contra hyne
      exact hn ⟨y, ⟨B, hB, hy⟩, hyne, hyx⟩
    choose! f hfS hfne hfR using hbad
    obtain ⟨R, hR, hall⟩ := subrational_chain_finite hK hne
      (claim_2_4_alwaysChosen_finite hf fun B hB => hc B (hS hB)) f hfR
    obtain ⟨x, hx, hm⟩ := (h R hR).2 S hS hf hSne
    obtain ⟨B, hB, hfB⟩ := hfS x hx
    exact hfne x hx (hm.2 B hB (f x) hfB (hall x hx))

/-- The extension of `≽` that ranks `p` above `q` (p. 30). -/
def RankAbove (R : X → X → Prop) (p q x y : X) : Prop := R x y ∨ R x p ∧ R q y

/-- The formula for `≽¹` on p. 30: it is the transitive closure of `≽ ∪ {(p, q)}`. -/
theorem claim_2_4_rankAbove_eq_transGen (hR : IsPartialOrderRel R) (p q x y : X) :
    TransGen (AddPair R p q) x y ↔ RankAbove R p q x y := by
  constructor
  · intro h
    induction h with
    | single h =>
      rcases h with h | ⟨rfl, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨hR.refl _, hR.refl _⟩
    | tail _ h ih =>
      rcases h with h | ⟨rfl, rfl⟩
      · exact ih.imp (fun h' => hR.trans _ _ _ h' h) fun h' => ⟨h'.1, hR.trans _ _ _ h'.2 h⟩
      · exact Or.inr ⟨ih.elim id fun h' => h'.1, hR.refl _⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact TransGen.single (Or.inl h)
    · have hpq : AddPair R p q p q := Or.inr ⟨rfl, rfl⟩
      exact TransGen.head (Or.inl h1) (TransGen.head hpq (TransGen.single (Or.inl h2)))

/-- `≽¹` is a partial order when `q ≽ p` fails (p. 30). -/
theorem claim_2_4_rankAbove_partialOrder (hR : IsPartialOrderRel R) {p q : X} (hqp : ¬ R q p) :
    IsPartialOrderRel (RankAbove R p q) := by
  refine ⟨fun x => Or.inl (hR.refl x), ?_, ?_⟩
  · rintro x y z (hxy | ⟨hxp, hqy⟩) (hyz | ⟨hyp, hqz⟩)
    · exact Or.inl (hR.trans _ _ _ hxy hyz)
    · exact Or.inr ⟨hR.trans _ _ _ hxy hyp, hqz⟩
    · exact Or.inr ⟨hxp, hR.trans _ _ _ hqy hyz⟩
    · exact Or.inr ⟨hxp, hqz⟩
  · rintro x y hne (hxy | ⟨hxp, hqy⟩) (hyx | ⟨hyp, hqx⟩)
    · exact hR.antisymm x y hne hxy hyx
    · exact hqp (hR.trans _ _ _ hqx (hR.trans _ _ _ hxy hyp))
    · exact hqp (hR.trans _ _ _ hqy (hR.trans _ _ _ hyx hxp))
    · exact hqp (hR.trans _ _ _ hqy hyp)

/-- Displays (2.2) and (2.3), p. 30: when `≽` is maximal in `ℛ` and `q ≽ p` and `p ≽ q` fail, there
is a finite family `S` such that every `w ∈ 𝒞(S) ∩ 𝒞(S, ≽)` satisfies `q ≽ w` and `x ≽ p` for some
`x` available in `S`. -/
theorem claim_2_4_display_2_2 (hR : Maximal c.Admissible R) {p q : X} (hqp : ¬ R q p)
    (hpq : ¬ R p q) : ∃ S ⊆ c.budgets, S.Finite ∧ S.Nonempty ∧
      ∀ w ∈ c.alwaysChosen S, MaximalIn R S w → R q w ∧ ∃ B ∈ S, ∃ x ∈ B, R x p := by
  have hpo := hR.prop.1
  have hnot : ¬ c.Admissible (RankAbove R p q) := fun h =>
    hpq (hR.le_of_ge h (fun _ _ => Or.inl) p q (Or.inr ⟨hpo.refl p, hpo.refl q⟩))
  by_contra hcon
  refine hnot ⟨claim_2_4_rankAbove_partialOrder hpo hqp, fun S hS hf hne => ?_⟩
  by_contra hS'
  refine hcon ⟨S, hS, hf, hne, fun w hw hm => ?_⟩
  by_contra hn
  refine hS' ⟨w, hw, hw.1, fun B hB y hy hyw => ?_⟩
  rcases hyw with hyw | ⟨hyp, hqw⟩
  · exact hm.2 B hB y hy hyw
  · exact (hn ⟨hqw, B, hB, y, hy, hyp⟩).elim

/-- A maximal member of `ℛ` is complete when all sets `{x, y}` are budgets (pp. 30-31). -/
theorem claim_2_4_maximal_complete (hpairs : ∀ x y : X, ({x, y} : Set X) ∈ c.budgets)
    (hR : Maximal c.Admissible R) : CompleteRel R := by
  intro p q
  by_contra hn
  rw [not_or] at hn
  obtain ⟨S₁, hS₁, hf₁, hne₁, h₁⟩ := claim_2_4_display_2_2 hR hn.2 hn.1
  obtain ⟨S₂, hS₂, hf₂, hne₂, h₂⟩ := claim_2_4_display_2_2 hR hn.1 hn.2
  have hpo := hR.prop.1
  have hsub : insert {p, q} (S₁ ∪ S₂) ⊆ c.budgets := by
    rintro B (rfl | hB | hB)
    · exact hpairs p q
    · exact hS₁ hB
    · exact hS₂ hB
  obtain ⟨b, hb, hm⟩ := hR.prop.2 _ hsub ((hf₁.union hf₂).insert _) (Set.insert_nonempty _ _)
  have hpS : ({p, q} : Set X) ∈ insert {p, q} (S₁ ∪ S₂) := Or.inl rfl
  -- an alternative available in `S₁` is maximal there, hence equal to `q`; dually for `S₂`
  have k₁ : (∃ B ∈ S₁, b ∈ B) → q = b := fun hB =>
    hm.2 _ hpS q (Or.inr rfl) (h₁ b ⟨hB, fun D hD => hb.2 D (Or.inr (Or.inl hD))⟩
      ⟨hB, fun D hD => hm.2 D (Or.inr (Or.inl hD))⟩).1
  have k₂ : (∃ B ∈ S₂, b ∈ B) → p = b := fun hB =>
    hm.2 _ hpS p (Or.inl rfl) (h₂ b ⟨hB, fun D hD => hb.2 D (Or.inr (Or.inr hD))⟩
      ⟨hB, fun D hD => hm.2 D (Or.inr (Or.inr hD))⟩).1
  have hne : p ≠ q := fun h => hn.1 (h ▸ hpo.refl p)
  have e₁ : b ≠ p := by
    rintro rfl
    obtain ⟨w, hw, hwm⟩ := hR.prop.2 S₁ hS₁ hf₁ hne₁
    obtain ⟨B, hB, x, hx, hxp⟩ := (h₁ w hw hwm).2
    obtain rfl := hm.2 B (Or.inr (Or.inl hB)) x hx hxp
    exact hne (k₁ ⟨B, hB, hx⟩).symm
  have e₂ : b ≠ q := by
    rintro rfl
    obtain ⟨w, hw, hwm⟩ := hR.prop.2 S₂ hS₂ hf₂ hne₂
    obtain ⟨B, hB, x, hx, hxp⟩ := (h₂ w hw hwm).2
    obtain rfl := hm.2 B (Or.inr (Or.inr hB)) x hx hxp
    exact hne (k₂ ⟨B, hB, hx⟩)
  obtain ⟨B, hB, hbB⟩ := hb.1
  rcases hB with rfl | hB | hB
  · exact hbB.elim e₁ e₂
  · exact e₂ (k₁ ⟨B, hB, hbB⟩).symm
  · exact e₁ (k₂ ⟨B, hB, hbB⟩).symm

/-- Theorem 2.23, (III) implies (II), when all sets `{x, y}` are budgets (pp. 30-31). -/
theorem theorem_2_23_of_pairs (hpairs : ∀ x y : X, ({x, y} : Set X) ∈ c.budgets)
    (hc : ∀ B ∈ c.budgets, (c.choice B).Finite) (h : c.PartiallyCongruent) :
    ∃ R : X → X → Prop, IsStrictPreference R ∧ ChoiceFunction.Subrationalizes R c := by
  obtain ⟨R, -, hR⟩ := zorn_le_nonempty₀ {R | c.Admissible R}
    (fun K hK hchain Q hQ => ⟨fun x y => ∃ R ∈ K, R x y,
      claim_2_4_chain_admissible hc hchain ⟨Q, hQ⟩ fun R hR => hK hR,
      fun R hR _ _ hxy => ⟨R, hR, hxy⟩⟩) Eq (claim_2_4_eq_admissible h)
  have hcomp := claim_2_4_maximal_complete hpairs hR
  have hpo := hR.prop.1
  refine ⟨R, ⟨hcomp, hpo.trans, hpo.antisymm⟩, fun B hB => ?_⟩
  obtain ⟨x, hx, hm⟩ := hR.prop.2 {B} (Set.singleton_subset_iff.2 hB) (Set.finite_singleton B)
    (Set.singleton_nonempty B)
  rw [claim_2_4_alwaysChosen_singleton hB] at hx
  have hxB := c.choice_subset B hB hx
  have hbest : ∀ y ∈ B, R x y := fun y hy => (hcomp x y).elim id fun hyx =>
    hm.2 B rfl y hy hyx ▸ hpo.refl _
  refine ⟨⟨x, hxB, hbest⟩, fun z hz => ?_⟩
  exact hm.2 B rfl z hz.1 (hz.2 x hxB) ▸ hx

open Classical in
/-- The extension of `c` on p. 29: all sets `{x, y}` that are not budgets are added, and everything
is chosen from them. -/
noncomputable def ChoiceFunction.addPairs (c : ChoiceFunction X) : ChoiceFunction X where
  budgets := c.budgets ∪ Set.range fun p : X × X => {p.1, p.2}
  choice B := if B ∈ c.budgets then c.choice B else B
  budget_nonempty := by
    rintro B (hB | ⟨p, rfl⟩)
    · exact c.budget_nonempty B hB
    · exact ⟨p.1, Or.inl rfl⟩
  choice_nonempty := by
    intro B hB
    split_ifs with h
    · exact c.choice_nonempty B h
    · obtain ⟨p, rfl⟩ := hB.resolve_left h
      exact ⟨p.1, Or.inl rfl⟩
  choice_subset := by
    intro B hB
    split_ifs with h
    · exact c.choice_subset B h
    · exact subset_rfl

theorem subrational_addPairs_of_mem {B : Set X} (hB : B ∈ c.budgets) :
    c.addPairs.choice B = c.choice B := by
  simp [ChoiceFunction.addPairs, hB]

theorem subrational_addPairs_of_notMem {B : Set X} (hB : B ∉ c.budgets) :
    c.addPairs.choice B = B := by
  simp [ChoiceFunction.addPairs, hB]

/-- The extended choice function is partially congruent when `c` is (p. 29). -/
theorem claim_2_4_addPairs_partiallyCongruent (h : c.PartiallyCongruent) :
    c.addPairs.PartiallyCongruent := by
  intro S hS hf hne
  rcases (S ∩ c.budgets).eq_empty_or_nonempty with he | hne'
  · obtain ⟨B, hB⟩ := hne
    obtain ⟨x, hx⟩ := c.addPairs.budget_nonempty B (hS hB)
    refine ⟨x, ⟨B, hB, hx⟩, fun D hD hxD => ?_⟩
    rwa [subrational_addPairs_of_notMem fun hD' => he.subset ⟨hD, hD'⟩]
  · obtain ⟨x, ⟨B, hB, hx⟩, hall⟩ := h _ Set.inter_subset_right (hf.inter_of_left _) hne'
    refine ⟨x, ⟨B, hB.1, hx⟩, fun D hD hxD => ?_⟩
    by_cases hD' : D ∈ c.budgets
    · rw [subrational_addPairs_of_mem hD']
      exact hall D ⟨hD, hD'⟩ hxD
    · rwa [subrational_addPairs_of_notMem hD']

/-- Theorem 2.23, (III) implies (II) (pp. 29-31). -/
theorem theorem_2_23_sufficiency (hc : ∀ B ∈ c.budgets, (c.choice B).Finite)
    (h : c.PartiallyCongruent) :
    ∃ R : X → X → Prop, IsStrictPreference R ∧ ChoiceFunction.Subrationalizes R c := by
  have hfin : ∀ B ∈ c.addPairs.budgets, (c.addPairs.choice B).Finite := by
    intro B hB
    by_cases hB' : B ∈ c.budgets
    · rw [subrational_addPairs_of_mem hB']
      exact hc B hB'
    · obtain ⟨p, rfl⟩ := hB.resolve_left hB'
      rw [subrational_addPairs_of_notMem hB']
      exact (Set.finite_singleton _).insert _
  obtain ⟨R, hR, hs⟩ := theorem_2_23_of_pairs (c := c.addPairs)
    (fun x y => Or.inr ⟨(x, y), rfl⟩) hfin (claim_2_4_addPairs_partiallyCongruent h)
  refine ⟨R, hR, fun B hB => ?_⟩
  rw [← subrational_addPairs_of_mem hB]
  exact hs B (Or.inl hB)

/-- **Theorem 2.23** (Fishburn; Chambers-Echenique, p. 29). Let every `c(B)` be finite. Then
subrationalizability by a preference relation, subrationalizability by a strict preference relation
and partial congruence are equivalent. The sets of alternatives and of budgets are arbitrary. -/
theorem theorem_2_23 (c : ChoiceFunction X) (hc : ∀ B ∈ c.budgets, (c.choice B).Finite) :
    List.TFAE [
      ∃ R : X → X → Prop, IsPreference R ∧ ChoiceFunction.Subrationalizes R c,
      ∃ R : X → X → Prop, IsStrictPreference R ∧ ChoiceFunction.Subrationalizes R c,
      c.PartiallyCongruent] := by
  tfae_have 1 → 2 := fun ⟨_, hR, hs⟩ => theorem_2_23_break_ties hR hs
  tfae_have 2 → 3 := fun ⟨_, hR, hs⟩ => theorem_2_23_necessity hR.isPreference hs
  tfae_have 3 → 2 := theorem_2_23_sufficiency hc
  tfae_have 2 → 1 := fun ⟨R, hR, hs⟩ => ⟨R, hR.isPreference, hs⟩
  tfae_finish

/-! ### Instances and limits of the theorem -/

/-- An instance of Theorem 2.23 with infinitely many infinite budgets: from every nonempty set of
natural numbers the least element and its successor, if available, are chosen. The choice function
is partially congruent and not congruent. -/
theorem claim_2_4_instance :
    ∃ c : ChoiceFunction ℕ, (∀ B ∈ c.budgets, (c.choice B).Finite) ∧ c.budgets.Infinite ∧
      (∀ B ∈ c.budgets, B.Infinite) ∧ c.PartiallyCongruent ∧ ¬ c.Congruent := by
  let c : ChoiceFunction ℕ :=
    { budgets := {B | B.Infinite}
      choice := fun B => {x | x ∈ B ∧ ∀ y ∈ B, x ≤ y + 1}
      budget_nonempty := fun B hB => Set.Infinite.nonempty hB
      choice_nonempty := fun B hB => by
        have hne := Set.Infinite.nonempty hB
        exact ⟨sInf B, Nat.sInf_mem hne, fun y hy => (Nat.sInf_le hy).trans y.le_succ⟩
      choice_subset := fun B _ x hx => hx.1 }
  have hR : IsPreference fun x y : ℕ => x ≤ y :=
    ⟨fun x y => le_total x y, fun _ _ _ h1 h2 => h1.trans h2⟩
  refine ⟨c, fun B hB => ?_, ?_, fun _ => id, theorem_2_23_necessity hR fun B hB => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨m, hm⟩ := Set.Infinite.nonempty hB
    exact (Set.finite_Iic (m + 1)).subset fun x hx => hx.2 m hm
  · exact Set.infinite_of_injective_forall_mem (f := Set.Ici) Set.Ici_injective
      fun n => Set.Ici_infinite n
  · have hne := Set.Infinite.nonempty hB
    exact ⟨sInf B, Nat.sInf_mem hne, fun y hy => Nat.sInf_le hy⟩
  · exact fun x hx => ⟨hx.1, fun y hy => (hx.2 y hy).trans y.le_succ⟩
  · intro h
    have h0 : (0 : ℕ) ∈ ({1}ᶜ : Set ℕ) := by simp
    have hinf : ({1}ᶜ : Set ℕ).Infinite := (Set.finite_singleton 1).infinite_compl
    -- `1 ≽ᶜ 0` from all of `ℕ`, `2 ≽ᶜ 1` from `{1, 2, …}`, but `0 ≻ᶜ 2` from `ℕ ∖ {1}`
    refine h 2 0 ((ReflTransGen.single (b := 1) ?_).tail ?_) ?_
    · exact ⟨Set.Ici 1, Set.Ici_infinite 1, by simp, by simp, by simp,
        fun y hy => Nat.succ_le_succ hy⟩
    · exact ⟨Set.univ, Set.infinite_univ, trivial, trivial, trivial, fun y _ => by lia⟩
    · exact ⟨{1}ᶜ, hinf, h0, by simp, ⟨h0, fun y _ => Nat.zero_le _⟩,
        fun h2 => absurd (h2.2 0 h0) (by lia)⟩

/-- Finiteness of the sets `c(B)` cannot be dropped from Theorem 2.23 (p. 29): on the natural
numbers let the budgets be the tails `{n, n + 1, …}` and let everything but the least element be
chosen. This is partially congruent but not subrationalizable by any preference relation. -/
theorem theorem_2_23_needs_finite_choice :
    ∃ c : ChoiceFunction ℕ, c.PartiallyCongruent ∧
      ¬ ∃ R : ℕ → ℕ → Prop, IsPreference R ∧ ChoiceFunction.Subrationalizes R c := by
  let c : ChoiceFunction ℕ :=
    { budgets := Set.range Set.Ici
      choice := fun B => {x | x ∈ B ∧ ∃ y ∈ B, y < x}
      budget_nonempty := by
        rintro _ ⟨n, rfl⟩
        exact ⟨n, Set.self_mem_Ici⟩
      choice_nonempty := by
        rintro _ ⟨n, rfl⟩
        exact ⟨n + 1, n.le_succ, n, Set.self_mem_Ici, n.lt_succ_self⟩
      choice_subset := fun B _ x hx => hx.1 }
  refine ⟨c, fun S hS hf hne => ?_, ?_⟩
  · have hch : ∀ B : S, ∃ n, Set.Ici n = B.1 := fun B => hS B.2
    choose f hfB using hch
    have : Finite S := hf
    obtain ⟨M, hM⟩ := (Set.finite_range f).bddAbove
    have hlt : ∀ B : S, f B < M + 1 := fun B => Nat.lt_succ_of_le (hM ⟨B, rfl⟩)
    obtain ⟨B, hB⟩ := hne
    refine ⟨M + 1, ⟨B, hB, (hfB ⟨B, hB⟩).subset (hlt ⟨B, hB⟩).le⟩, fun D hD hx =>
      ⟨hx, f ⟨D, hD⟩, (hfB ⟨D, hD⟩).subset Set.self_mem_Ici, hlt ⟨D, hD⟩⟩⟩
  · rintro ⟨R, -, hs⟩
    obtain ⟨⟨x, _, hx⟩, -⟩ := hs (Set.Ici 0) ⟨0, rfl⟩
    obtain ⟨y, hy, hyx⟩ := ((hs (Set.Ici x) ⟨x, rfl⟩).2
      ⟨Set.self_mem_Ici, fun y _ => hx y (Nat.zero_le y)⟩).2
    exact absurd hyx (not_lt.2 hy)

/-- The remark on falsifiability (p. 29), made precise. Let infinitely many alternatives be
available in the family `S`, and suppose that only choices concerning a finite set `F` of
alternatives have been observed. Whatever `c` is, some choice function with the same budgets agrees
with these observations and has `𝒞(S)` nonempty: finite data never refute that `𝒞(S)` is
nonempty. -/
theorem claim_2_4_not_falsifiable (c : ChoiceFunction X) {S : Set (Set X)}
    (hinf : {x | ∃ B ∈ S, x ∈ B}.Infinite) {F : Set X} (hF : F.Finite) :
    ∃ c' : ChoiceFunction X, c'.budgets = c.budgets ∧
      (∀ B, ∀ x ∈ F, x ∈ c'.choice B ↔ x ∈ c.choice B) ∧ (c'.alwaysChosen S).Nonempty := by
  obtain ⟨z, hz, hzF⟩ := hinf.exists_notMem_finite hF
  refine ⟨⟨c.budgets, fun B => c.choice B ∪ {x | x = z ∧ x ∈ B}, c.budget_nonempty,
    fun B hB => (c.choice_nonempty B hB).inl,
    fun B hB => Set.union_subset (c.choice_subset B hB) fun x hx => hx.2⟩, rfl, fun B x hx => ?_,
    z, hz, fun B _ hzB => Or.inr ⟨rfl, hzB⟩⟩
  exact ⟨fun h => h.elim id fun h => (hzF (h.1 ▸ hx)).elim, Or.inl⟩

/-- In contrast, when the family `S` makes only finitely many alternatives available, observing the
choices concerning these decides whether `𝒞(S)` is nonempty. -/
theorem claim_2_4_falsifiable_finite (c c' : ChoiceFunction X) {S : Set (Set X)}
    (h : ∀ B ∈ S, ∀ x, (∃ D ∈ S, x ∈ D) → (x ∈ c'.choice B ↔ x ∈ c.choice B)) :
    c'.alwaysChosen S = c.alwaysChosen S := by
  ext x
  exact and_congr_right fun hx => forall₂_congr fun B hB => imp_congr_right fun _ => h B hB x hx

end CE.AbstractChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Random decision selection

Chambers and Echenique, *Revealed Preference Theory*, §2.5, pp. 31-32. A subject announces a
single-valued choice function `c`; each budget `B` is associated with a state `ω_B`, and the subject
is paid the element of `c(B)` in state `ω_B`. The payoff is an act, an element of `X^Ω`. The module
defines monotonicity of a relation over acts with respect to a relation over alternatives, and
determines when announcing `c` is optimal.

Correction. The book says that `c` dominates all elements of `X^Ω` iff `c` announces a best element
of every budget. Elements of `X^Ω` that are not available in the budgets make this false
(`claim_2_5_dominance_printed_false`). The statement holds with "all acts that come from
single-valued choice functions" (`claim_2_5_dominance`).

Departures. Different budgets must have different states, otherwise the act of `c` need not exist
(`claim_2_5_shared_state`). If some states belong to no budget, the payoff there must not depend on
the announcement: `claim_2_5_unassociated_state`. The set of states, the family of budgets and the
set of alternatives are arbitrary, and the relation over acts is only assumed monotonic.
-/

namespace CE.AbstractChoice

open CE.Foundations

variable {X Ω : Type*} {c : ChoiceFunction X} {R : X → X → Prop} {Q : (Ω → X) → (Ω → X) → Prop}
  {ω : Set X → Ω} {f : Ω → X}

/-- A relation `Q` over acts is **monotonic** with respect to `R` (p. 32): an act that is weakly
better in every state is weakly better, and strictly better if moreover it is strictly better in
some state. -/
def MonotonicOverActs (Q : (Ω → X) → (Ω → X) → Prop) (R : X → X → Prop) : Prop :=
  ∀ f g : Ω → X, (∀ s, R (f s) (g s)) →
    Q f g ∧ ((∃ s, StrictPart R (f s) (g s)) → StrictPart Q f g)

/-- `f` is the act paid by the random decision selection mechanism to a subject who announces `c`
(p. 31): in state `ω_B` it pays the single element of `c(B)`. -/
def ChoiceFunction.PaysAct (c : ChoiceFunction X) (ω : Set X → Ω) (f : Ω → X) : Prop :=
  ∀ B ∈ c.budgets, c.choice B = {f (ω B)}

/-- When different budgets have different states, a single-valued choice function has exactly one
act with given payoffs `d` in the states that belong to no budget (p. 31). -/
theorem claim_2_5_act_exists_unique (hc : c.SingleValued) (hω : Set.InjOn ω c.budgets)
    (d : Ω → X) : ∃! f : Ω → X, c.PaysAct ω f ∧ ∀ s ∉ ω '' c.budgets, f s = d s := by
  classical
  choose e he using hc
  let g : Ω → X := fun s =>
    if h : s ∈ ω '' c.budgets then e h.choose h.choose_spec.1 else d s
  have hcongr : ∀ D B (hD : D ∈ c.budgets) (hB : B ∈ c.budgets), D = B → e D hD = e B hB := by
    rintro D _ hD hB rfl
    rfl
  have hg : ∀ B (hB : B ∈ c.budgets), g (ω B) = e B hB := by
    intro B hB
    have h : ω B ∈ ω '' c.budgets := ⟨B, hB, rfl⟩
    simp only [g, h, ↓reduceDIte]
    exact hcongr _ _ _ _ (hω h.choose_spec.1 hB h.choose_spec.2)
  refine ⟨g, ⟨fun B hB => by rw [he B hB, hg B hB], fun s hs => by simp only [g, hs, ↓reduceDIte]⟩,
    fun f hf => ?_⟩
  funext s
  by_cases hs : s ∈ ω '' c.budgets
  · obtain ⟨B, hB, rfl⟩ := hs
    rw [hg B hB]
    exact Set.singleton_injective ((hf.1 B hB).symm.trans (he B hB))
  · rw [hf.2 s hs]
    simp only [g, hs, ↓reduceDIte]

/-- The acts of single-valued choice functions on the given budgets are the acts that pay in each
state `ω_B` an element of `B`. -/
theorem claim_2_5_acts_iff (c : ChoiceFunction X) (ω : Set X → Ω) (g : Ω → X) :
    (∀ B ∈ c.budgets, g (ω B) ∈ B) ↔
      ∃ c' : ChoiceFunction X, c'.budgets = c.budgets ∧ c'.PaysAct ω g := by
  constructor
  · intro h
    exact ⟨⟨c.budgets, fun B => {g (ω B)}, c.budget_nonempty,
      fun B _ => Set.singleton_nonempty _, fun B hB => Set.singleton_subset_iff.2 (h B hB)⟩, rfl,
      fun _ _ => rfl⟩
  · rintro ⟨c', hb, h⟩ B hB
    rw [← hb] at hB
    exact c'.choice_subset B hB (h B hB ▸ rfl)

/-- The general principle: among the acts `g` with `g s ∈ K s` in every state `s`, the act `f` is
`Q`-best iff `f s` is `R`-best in `K s` for every `s`. The only properties used are completeness of
`R` and monotonicity of `Q`. -/
theorem elicitation_best_iff (hR : CompleteRel R) (hQ : MonotonicOverActs Q R) {K : Ω → Set X}
    (hf : ∀ s, f s ∈ K s) :
    (∀ g : Ω → X, (∀ s, g s ∈ K s) → Q f g) ↔ ∀ s, ∀ x ∈ K s, R (f s) x := by
  classical
  constructor
  · intro h s x hx
    by_contra hn
    have hs : StrictPart R x (f s) := hR.strictPart_iff.2 hn
    have hQs := (hQ (Function.update f s x) f fun t => ?_).2 ⟨s, by simpa using hs⟩
    · refine hQs.2 (h _ fun t => ?_)
      rcases eq_or_ne t s with rfl | ht
      · simpa using hx
      · simpa [ht] using hf t
    · rcases eq_or_ne t s with rfl | ht
      · simpa using hs.1
      · simpa [ht] using claim_1_1_complete_reflexive hR (f t)
  · exact fun h g hg => (hQ f g fun s => h s (g s) (hg s)).1

/-- **The claim on p. 32**, corrected. Let `≽` be a preference relation over alternatives, `≽*` a
relation over acts that is monotonic with respect to it, and let different budgets have different
states. The act of `c` is `≽*`-better than the act of every single-valued choice function on the
same budgets, given equal payoffs in the states that belong to no budget, iff `c(B) = {y}` implies
`y ≽ x` for all `x ∈ B`. -/
theorem claim_2_5_dominance (hR : IsPreference R) (hQ : MonotonicOverActs Q R)
    (hω : Set.InjOn ω c.budgets) (hf : c.PaysAct ω f) :
    (∀ (c' : ChoiceFunction X) (g : Ω → X), c'.budgets = c.budgets → c'.PaysAct ω g →
        (∀ s ∉ ω '' c.budgets, g s = f s) → Q f g) ↔
      ∀ B ∈ c.budgets, ∀ y, c.choice B = {y} → ∀ x ∈ B, R y x := by
  have hfB := (claim_2_5_acts_iff c ω f).2 ⟨c, rfl, hf⟩
  let K : Ω → Set X := fun s => {x | (∀ B ∈ c.budgets, ω B = s → x ∈ B) ∧
    (s ∉ ω '' c.budgets → x = f s)}
  have hK := elicitation_best_iff (f := f) (K := K) hR.complete hQ
    fun s => ⟨fun B hB hs => hs ▸ hfB B hB, fun _ => rfl⟩
  have h1 : (∀ (c' : ChoiceFunction X) (g : Ω → X), c'.budgets = c.budgets → c'.PaysAct ω g →
      (∀ s ∉ ω '' c.budgets, g s = f s) → Q f g) ↔ ∀ g : Ω → X, (∀ s, g s ∈ K s) → Q f g := by
    constructor
    · intro h g hg
      obtain ⟨c', hb, hc'⟩ := (claim_2_5_acts_iff c ω g).1 fun B hB => (hg (ω B)).1 B hB rfl
      exact h c' g hb hc' fun s => (hg s).2
    · intro h c' g hb hc' hs
      refine h g fun s => ⟨?_, hs s⟩
      rintro B hB rfl
      exact (claim_2_5_acts_iff c ω g).2 ⟨c', hb, hc'⟩ B hB
  rw [h1, hK]
  constructor
  · intro h B hB y hy x hx
    obtain rfl : f (ω B) = y := Set.singleton_injective ((hf B hB).symm.trans hy)
    refine h (ω B) x ⟨fun D hD hDB => hω hD hB hDB ▸ hx, fun hn => (hn ⟨B, hB, rfl⟩).elim⟩
  · intro h s x hx
    by_cases hs : s ∈ ω '' c.budgets
    · obtain ⟨B, hB, rfl⟩ := hs
      exact h B hB _ (hf B hB) x (hx.1 B hB rfl)
    · exact hx.2 hs ▸ hR.refl x

/-- The corrected claim when every state belongs to a budget: the act of `c` dominates all acts that
pay an element of `B` in state `ω_B`. -/
theorem claim_2_5_dominance_all_states (hR : IsPreference R) (hQ : MonotonicOverActs Q R)
    (hω : Set.InjOn ω c.budgets) (hs : ∀ s, s ∈ ω '' c.budgets) (hf : c.PaysAct ω f) :
    (∀ g : Ω → X, (∀ B ∈ c.budgets, g (ω B) ∈ B) → Q f g) ↔
      ∀ B ∈ c.budgets, ∀ y, c.choice B = {y} → ∀ x ∈ B, R y x := by
  rw [← claim_2_5_dominance hR hQ hω hf]
  constructor
  · exact fun h c' g hb hg _ => h g ((claim_2_5_acts_iff c ω g).2 ⟨c', hb, hg⟩)
  · intro h g hg
    obtain ⟨c', hb, hc'⟩ := (claim_2_5_acts_iff c ω g).1 hg
    exact h c' g hb hc' fun s hn => (hn (hs s)).elim

/-- What domination of all of `X^Ω` means: `f` pays an `≽`-best element of the whole of `X` in every
state. -/
theorem claim_2_5_dominates_everything (hR : IsPreference R) (hQ : MonotonicOverActs Q R)
    (f : Ω → X) : (∀ g : Ω → X, Q f g) ↔ ∀ s x, R (f s) x := by
  simpa using elicitation_best_iff (f := f) (K := fun _ => Set.univ) hR.complete hQ
    fun _ => trivial

/-- The half of the printed claim that is true (p. 32): if the act of `c` dominates all of `X^Ω`,
then `c` announces best elements. -/
theorem claim_2_5_dominance_printed_only_if (hR : IsPreference R) (hQ : MonotonicOverActs Q R)
    (hf : c.PaysAct ω f) (h : ∀ g : Ω → X, Q f g) :
    ∀ B ∈ c.budgets, ∀ y, c.choice B = {y} → ∀ x ∈ B, R y x := by
  intro B hB y hy x _
  obtain rfl : f (ω B) = y := Set.singleton_injective ((hf B hB).symm.trans hy)
  exact (claim_2_5_dominates_everything hR hQ f).1 h (ω B) x

/-- The statewise relation `f s ≽ g s` for all `s` is monotonic. -/
theorem elicitation_statewise_monotonic (R : X → X → Prop) :
    MonotonicOverActs (fun f g : Ω → X => ∀ s, R (f s) (g s)) R :=
  fun _ _ h => ⟨h, fun ⟨s, hs⟩ => ⟨h, fun h' => hs.2 (h' s)⟩⟩

/-- **The claim on p. 32 as printed is false**: with the single budget `{0}` in the set of
alternatives `{0, 1}`, `1` better than `0`, and one state, the only choice function announces the
best element of its budget, but the act that pays `1` is strictly better. All preferences here are
complete and transitive, and every state belongs to a budget. -/
theorem claim_2_5_dominance_printed_false :
    ∃ (R : Bool → Bool → Prop) (Q : (Unit → Bool) → (Unit → Bool) → Prop)
      (c : ChoiceFunction Bool) (ω : Set Bool → Unit) (f : Unit → Bool),
      IsPreference R ∧ IsPreference Q ∧ MonotonicOverActs Q R ∧ c.SingleValued ∧
      Set.InjOn ω c.budgets ∧ (∀ s, s ∈ ω '' c.budgets) ∧ c.PaysAct ω f ∧
      (∀ B ∈ c.budgets, ∀ y, c.choice B = {y} → ∀ x ∈ B, R y x) ∧ ¬ ∀ g : Unit → Bool, Q f g := by
  refine ⟨fun a b => b ≤ a, fun f g => g () ≤ f (), ⟨{{false}}, fun _ => {false}, ?_, ?_, ?_⟩,
    fun _ => (), fun _ => false, (claim_1_1_ge_linear Bool).isPreference,
    ⟨fun _ _ => le_total _ _, fun _ _ _ h1 h2 => h2.trans h1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ rfl
    exact Set.singleton_nonempty _
  · exact fun _ _ => Set.singleton_nonempty _
  · rintro _ rfl
    exact subset_rfl
  · exact fun f g h => ⟨h (), fun ⟨_, hs⟩ => hs⟩
  · exact fun _ _ => ⟨false, rfl⟩
  · rintro _ rfl _ rfl _
    rfl
  · exact fun _ => ⟨{false}, rfl, rfl⟩
  · exact fun _ _ => rfl
  · rintro _ rfl y hy x rfl
    exact Bool.false_le y
  · exact fun h => absurd (h fun _ => true) (by decide)

/-- A state that belongs to no budget matters if payoffs there may vary with the announcement: `c`
announces the best element of its only budget, all alternatives are available there, and still some
act that respects the budget is strictly better, because it pays more in the other state. -/
theorem claim_2_5_unassociated_state :
    ∃ (R : Bool → Bool → Prop) (Q : (Bool → Bool) → (Bool → Bool) → Prop)
      (c : ChoiceFunction Bool) (ω : Set Bool → Bool) (f g : Bool → Bool),
      IsPreference R ∧ MonotonicOverActs Q R ∧ Set.InjOn ω c.budgets ∧ c.PaysAct ω f ∧
      (∀ B ∈ c.budgets, ∀ y, c.choice B = {y} → ∀ x ∈ B, R y x) ∧
      (∀ B ∈ c.budgets, g (ω B) ∈ B) ∧ StrictPart Q g f := by
  have hQ := elicitation_statewise_monotonic (Ω := Bool) fun a b : Bool => b ≤ a
  refine ⟨fun a b => b ≤ a, fun f g => ∀ s, g s ≤ f s, ⟨{Set.univ}, fun _ => {true}, ?_, ?_, ?_⟩,
    fun _ => true, id, fun _ => true, (claim_1_1_ge_linear Bool).isPreference, hQ, ?_, ?_, ?_, ?_,
    (hQ _ _ fun s => Bool.le_true _).2 ⟨false, by unfold StrictPart; decide⟩⟩
  · rintro _ rfl
    exact Set.univ_nonempty
  · exact fun _ _ => Set.singleton_nonempty _
  · rintro _ rfl
    exact Set.subset_univ _
  · rintro _ rfl _ rfl _
    rfl
  · exact fun _ _ => rfl
  · intro B _ y hy x _
    obtain rfl : true = y := Set.singleton_injective hy
    exact Bool.le_true x
  · rintro _ rfl
    trivial

/-- If two budgets share a state, a single-valued choice function may have no act. -/
theorem claim_2_5_shared_state :
    ∃ c : ChoiceFunction Bool, c.SingleValued ∧ ¬ ∃ f : Unit → Bool, c.PaysAct (fun _ => ()) f := by
  refine ⟨⟨{{false}, {true}}, id, ?_, ?_, fun _ _ => subset_rfl⟩, ?_, ?_⟩
  · rintro _ (rfl | rfl) <;> exact Set.singleton_nonempty _
  · rintro _ (rfl | rfl) <;> exact Set.singleton_nonempty _
  · rintro _ (rfl | rfl)
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  · rintro ⟨f, hf⟩
    have h1 : false = f () := Set.singleton_injective (hf {false} (Or.inl rfl))
    have h2 : true = f () := Set.singleton_injective (hf {true} (Or.inr rfl))
    exact absurd (h1.trans h2.symm) (by decide)

/-- An instance of the corrected claim with two overlapping budgets, `{0, 1}` and `{1, 2}`, two
states and a complete preference over acts (the sum of the payoffs): announcing the larger element
of each budget is optimal. -/
theorem claim_2_5_dominance_instance :
    ∃ (Q : (Bool → Fin 3) → (Bool → Fin 3) → Prop) (c : ChoiceFunction (Fin 3))
      (ω : Set (Fin 3) → Bool) (f : Bool → Fin 3),
      IsPreference Q ∧ MonotonicOverActs Q (fun a b => b ≤ a) ∧ Set.InjOn ω c.budgets ∧
      (∀ s, s ∈ ω '' c.budgets) ∧ c.PaysAct ω f ∧ f false = 1 ∧ f true = 2 ∧
      ∀ g : Bool → Fin 3, (∀ B ∈ c.budgets, g (ω B) ∈ B) → Q f g := by
  classical
  let ω : Set (Fin 3) → Bool := fun B => decide ((2 : Fin 3) ∈ B)
  let f : Bool → Fin 3 := fun s => bif s then 2 else 1
  have hω₁ : ω {0, 1} = false := by simp [ω]
  have hω₂ : ω {1, 2} = true := by simp [ω]
  let c : ChoiceFunction (Fin 3) :=
    { budgets := {{0, 1}, {1, 2}}
      choice := fun B => {f (ω B)}
      budget_nonempty := by rintro _ (rfl | rfl) <;> exact ⟨1, by simp⟩
      choice_nonempty := fun _ _ => Set.singleton_nonempty _
      choice_subset := by
        rintro _ (rfl | rfl)
        · simp [hω₁, f]
        · simp [hω₂, f] }
  have hQ : MonotonicOverActs (fun f g : Bool → Fin 3 =>
      (g false).val + (g true).val ≤ (f false).val + (f true).val) (fun a b => b ≤ a) := by
    unfold MonotonicOverActs StrictPart
    decide
  have hinj : Set.InjOn ω c.budgets := by
    rintro _ (rfl | rfl) _ (rfl | rfl) h
    · rfl
    · exact absurd (hω₁.symm.trans (h.trans hω₂)) (by decide)
    · exact absurd (hω₂.symm.trans (h.trans hω₁)) (by decide)
    · rfl
  have hall : ∀ s, s ∈ ω '' c.budgets := fun s => by
    cases s
    · exact ⟨_, Or.inl rfl, hω₁⟩
    · exact ⟨_, Or.inr rfl, hω₂⟩
  have hpref : IsPreference fun f g : Bool → Fin 3 =>
      (g false).val + (g true).val ≤ (f false).val + (f true).val :=
    ⟨fun _ _ => le_total _ _, fun _ _ _ h1 h2 => h2.trans h1⟩
  refine ⟨_, c, ω, f, hpref, hQ, hinj, hall,
    fun _ _ => rfl, rfl, rfl, (claim_2_5_dominance_all_states
      (claim_1_1_ge_linear (Fin 3)).isPreference hQ hinj hall fun _ _ => rfl).2 ?_⟩
  rintro B hB y hy x hx
  obtain rfl : f (ω B) = y := Set.singleton_injective hy
  rcases hB with rfl | rfl
  · rw [hω₁]
    rcases hx with rfl | rfl <;> decide
  · rw [hω₂]
    rcases hx with rfl | rfl <;> decide

/-- The hats and shoes of p. 31. Goods are `0` (hat), `1` (left shoe), `2` (jacket), `3` (right
shoe). There is a utility over bundles for which the hat is better than the left shoe and the jacket
better than the right shoe when one item is received, but the pair of shoes is the best combination
when both budgets are offered at once. -/
theorem claim_2_5_complementarity :
    ∃ u : Finset (Fin 4) → ℕ, u {1} < u {0} ∧ u {3} < u {2} ∧
      ∀ a ∈ ({0, 1} : Finset (Fin 4)), ∀ b ∈ ({2, 3} : Finset (Fin 4)),
        ¬ (a = 1 ∧ b = 3) → u {a, b} < u {1, 3} :=
  ⟨fun S => if S = {1, 3} then 3 else (S ∩ {0, 2}).card, by decide, by decide, by decide⟩

/-- Monotonicity requires no separability (p. 32): a preference relation over acts with three states
and payoffs `0` or `1` that is monotonic with respect to `≥`, violates Savage's sure-thing principle
(P2), and is therefore not represented by any sum of statewise utilities; in particular it is not an
expected utility preference. -/
theorem claim_2_5_no_separability :
    ∃ Q : (Fin 3 → Bool) → (Fin 3 → Bool) → Prop, IsPreference Q ∧
      MonotonicOverActs Q (fun a b : Bool => b ≤ a) ∧
      (∃ f g f' g' : Fin 3 → Bool, (∀ s ≠ 2, f s = f' s ∧ g s = g' s) ∧ f 2 = g 2 ∧ f' 2 = g' 2 ∧
        StrictPart Q f g ∧ StrictPart Q g' f') ∧
      ¬ ∃ v : Fin 3 → Bool → ℝ, ∀ f g, Q f g ↔ ∑ s, v s (g s) ≤ ∑ s, v s (f s) := by
  let U : (Fin 3 → Bool) → ℕ := fun f =>
    2 * (f 0).toNat + (f 1).toNat + (f 2).toNat + 2 * ((f 1).toNat * (f 2).toNat)
  refine ⟨fun f g => U g ≤ U f, ⟨fun _ _ => le_total _ _, fun _ _ _ h1 h2 => h2.trans h1⟩, ?_,
    ⟨![true, false, false], ![false, true, false], ![true, false, true], ![false, true, true],
      by decide, rfl, rfl, by unfold StrictPart; decide, by unfold StrictPart; decide⟩, ?_⟩
  · unfold MonotonicOverActs StrictPart
    decide
  · rintro ⟨v, hv⟩
    have h1 := (hv ![false, true, false] ![true, false, false]).not.1 (by decide)
    have h2 := (hv ![true, false, true] ![false, true, true]).not.1 (by decide)
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, not_le] at h1 h2
    linarith

end CE.AbstractChoice

set_option linter.style.longLine false
#print axioms CE.AbstractChoice.ChoiceFunction
#print axioms CE.AbstractChoice.ChoiceFunction.mk
#print axioms CE.AbstractChoice.ChoiceFunction.budgets
#print axioms CE.AbstractChoice.ChoiceFunction.choice
#print axioms CE.AbstractChoice.ChoiceFunction.budget_nonempty
#print axioms CE.AbstractChoice.ChoiceFunction.choice_nonempty
#print axioms CE.AbstractChoice.ChoiceFunction.choice_subset
#print axioms CE.AbstractChoice.ChoiceFunction.StronglyRationalizes
#print axioms CE.AbstractChoice.ChoiceFunction.StronglyRationalizable
#print axioms CE.AbstractChoice.ChoiceFunction.WeaklyRationalizes
#print axioms CE.AbstractChoice.ChoiceFunction.Revealed
#print axioms CE.AbstractChoice.ChoiceFunction.StrictlyRevealed
#print axioms CE.AbstractChoice.ChoiceFunction.Congruent
#print axioms CE.AbstractChoice.ChoiceFunction.WeakAxiom
#print axioms CE.AbstractChoice.ChoiceFunction.SingleValued
#print axioms CE.AbstractChoice.ChoiceFunction.revealed_isOrderPair
#print axioms CE.AbstractChoice.MonotonicWrt
#print axioms CE.AbstractChoice.Comprehensive
#print axioms CE.AbstractChoice.Row
#print axioms CE.AbstractChoice.Row.mk
#print axioms CE.AbstractChoice.Row.budget
#print axioms CE.AbstractChoice.Row.chosen
#print axioms CE.AbstractChoice.ValidTable
#print axioms CE.AbstractChoice.ofTable
#print axioms CE.AbstractChoice.ofTable_mem_budgets
#print axioms CE.AbstractChoice.ofTable_mem_choice
#print axioms CE.AbstractChoice.ofTable_choice
#print axioms CE.AbstractChoice.ofTable_revealed
#print axioms CE.AbstractChoice.ofTable_strictlyRevealed
#print axioms CE.AbstractChoice.ofTable_stronglyRationalizes
#print axioms CE.AbstractChoice.ofTable_weakAxiom
#print axioms CE.AbstractChoice.ofTable_singleValued
#print axioms CE.AbstractChoice.ofTable_all_budgets
#print axioms CE.AbstractChoice.ChoiceFunction.UtilityWeaklyRationalizes
#print axioms CE.AbstractChoice.claim_2_0_indifference_weakly
#print axioms CE.AbstractChoice.claim_2_0_constant_utility
#print axioms CE.AbstractChoice.ChoiceFunction.StronglyRationalizes.weakly
#print axioms CE.AbstractChoice.ChoiceFunction.StronglyRationalizes.of_revealed
#print axioms CE.AbstractChoice.claim_2_1_strictPart_subset
#print axioms CE.AbstractChoice.claim_2_1_strictPart_iff_weakAxiom
#print axioms CE.AbstractChoice.conflictTable
#print axioms CE.AbstractChoice.conflictTable_valid
#print axioms CE.AbstractChoice.claim_2_1_strict_not_asymmetric
#print axioms CE.AbstractChoice.claim_2_0_not_strongly_rationalizable
#print axioms CE.AbstractChoice.claim_2_1_revealed_pair_restrictions
#print axioms CE.AbstractChoice.claim_2_1_orderPair_not_revealed
#print axioms CE.AbstractChoice.exampleTable21
#print axioms CE.AbstractChoice.exampleTable21'
#print axioms CE.AbstractChoice.exampleTable21_valid
#print axioms CE.AbstractChoice.exampleTable21'_valid
#print axioms CE.AbstractChoice.exampleRel21
#print axioms CE.AbstractChoice.example_2_1_relation
#print axioms CE.AbstractChoice.example_2_1_first
#print axioms CE.AbstractChoice.example_2_1_same_pair
#print axioms CE.AbstractChoice.example_2_1_second
#print axioms CE.AbstractChoice.claim_2_1_pair_not_sufficient
#print axioms CE.AbstractChoice.proposition_2_2
#print axioms CE.AbstractChoice.ChoiceFunction.VAxiom
#print axioms CE.AbstractChoice.theorem_2_3
#print axioms CE.AbstractChoice.theorem_2_4
#print axioms CE.AbstractChoice.theorem_2_5
#print axioms CE.AbstractChoice.claim_2_1_theorem_2_4_converse_false
#print axioms CE.AbstractChoice.theorem_2_6
#print axioms CE.AbstractChoice.finite_exists_undominated
#print axioms CE.AbstractChoice.transitiveRel_of_transGen
#print axioms CE.AbstractChoice.quasitransitive_acyclicRel
#print axioms CE.AbstractChoice.quasitransitive_exists_undominated
#print axioms CE.AbstractChoice.claim_2_1_singleValued_revealed
#print axioms CE.AbstractChoice.claim_2_1_singleValued_revealed_printed_false
#print axioms CE.AbstractChoice.exists_strictPreference_of_acyclic
#print axioms CE.AbstractChoice.proposition_2_7
#print axioms CE.AbstractChoice.twoChains
#print axioms CE.AbstractChoice.chainBudget
#print axioms CE.AbstractChoice.twoChains_best
#print axioms CE.AbstractChoice.chainChoice
#print axioms CE.AbstractChoice.proposition_2_7_finite_needed
#print axioms CE.AbstractChoice.proposition_2_7_instance
#print axioms CE.AbstractChoice.claim_2_1_congruent_weakAxiom
#print axioms CE.AbstractChoice.claim_2_1_weakAxiom_iff_no_short_cycle
#print axioms CE.AbstractChoice.cycleTable
#print axioms CE.AbstractChoice.cycleTable_valid
#print axioms CE.AbstractChoice.claim_2_1_weakAxiom_not_congruent
#print axioms CE.AbstractChoice.claim_2_1_weakAxiom_mono
#print axioms CE.AbstractChoice.claim_2_1_footnote_1_asymmetric
#print axioms CE.AbstractChoice.claim_2_1_footnote_1
#print axioms CE.AbstractChoice.theorem_2_8
#print axioms CE.AbstractChoice.theorem_2_8_extension_needed
#print axioms CE.AbstractChoice.ChoiceFunction.ContainsSmallSets
#print axioms CE.AbstractChoice.ChoiceFunction.ContainsPairs
#print axioms CE.AbstractChoice.ChoiceFunction.IntersectionClosed
#print axioms CE.AbstractChoice.claim_2_1_small_sets_nonempty
#print axioms CE.AbstractChoice.ChoiceFunction.ContainsSmallSets.triple
#print axioms CE.AbstractChoice.ChoiceFunction.ContainsSmallSets.pairs
#print axioms CE.AbstractChoice.claim_2_1_revealed_complete
#print axioms CE.AbstractChoice.claim_2_1_revealed_transitive
#print axioms CE.AbstractChoice.theorem_2_9
#print axioms CE.AbstractChoice.claim_2_1_revealed_rationalizes
#print axioms CE.AbstractChoice.claim_2_1_unique_rationalization
#print axioms CE.AbstractChoice.fullTable
#print axioms CE.AbstractChoice.fullTable_valid
#print axioms CE.AbstractChoice.theorem_2_9_instance
#print axioms CE.AbstractChoice.ChoiceFunction.ConditionAlpha
#print axioms CE.AbstractChoice.ChoiceFunction.ConditionBeta
#print axioms CE.AbstractChoice.theorem_2_10_necessity
#print axioms CE.AbstractChoice.theorem_2_10_sufficiency
#print axioms CE.AbstractChoice.theorem_2_10
#print axioms CE.AbstractChoice.corollary_2_11
#print axioms CE.AbstractChoice.claim_2_1_singleValued_beta
#print axioms CE.AbstractChoice.theorem_2_12
#print axioms CE.AbstractChoice.ofTable_alpha
#print axioms CE.AbstractChoice.ofTable_beta
#print axioms CE.AbstractChoice.theorem_2_10_domain_needed
#print axioms CE.AbstractChoice.claim_2_1_alpha_beta_independent
#print axioms CE.AbstractChoice.theorem_2_12_instance
#print axioms CE.AbstractChoice.ChoiceFunction.MaximallyRationalizes
#print axioms CE.AbstractChoice.canonicalConjugate
#print axioms CE.AbstractChoice.canonicalConjugate_complete
#print axioms CE.AbstractChoice.claim_2_1_maximal_iff_conjugate
#print axioms CE.AbstractChoice.claim_2_1_conjugate_of_complete
#print axioms CE.AbstractChoice.claim_2_1_maximal_iff_strong
#print axioms CE.AbstractChoice.claim_2_1_maximal_iff_complete
#print axioms CE.AbstractChoice.exampleTable213
#print axioms CE.AbstractChoice.exampleTable213_valid
#print axioms CE.AbstractChoice.exampleRel213
#print axioms CE.AbstractChoice.example_2_13
#print axioms CE.AbstractChoice.proposition_2_14
#print axioms CE.AbstractChoice.exampleTable215
#print axioms CE.AbstractChoice.exampleTable215_valid
#print axioms CE.AbstractChoice.exampleRel215
#print axioms CE.AbstractChoice.example_2_15
#print axioms CE.AbstractChoice.claim_2_1_preference_strict
#print axioms CE.AbstractChoice.claim_2_1_quasitransitive_not_strict
#print axioms CE.AbstractChoice.bestElements
#print axioms CE.AbstractChoice.stronglyRationalizes_iff_best
#print axioms CE.AbstractChoice.bestElements_nonempty
#print axioms CE.AbstractChoice.claim_2_1_choice_exists_iff_acyclic
#print axioms CE.AbstractChoice.claim_2_1_transitive_iff
#print axioms CE.AbstractChoice.claim_2_1_transitive_iff_acyclic_needed
#print axioms CE.AbstractChoice.claim_2_1_quasitransitive_iff
#print axioms CE.AbstractChoice.ChoiceFunction.SatisficingRationalizes
#print axioms CE.AbstractChoice.ChoiceFunction.WeakenedWeakAxiom
#print axioms CE.AbstractChoice.satisficing_iff_not_reversed
#print axioms CE.AbstractChoice.claim_2_2_satisficing_iff_extends
#print axioms CE.AbstractChoice.claim_2_2_equality_satisficing
#print axioms CE.AbstractChoice.claim_2_2_strong_satisficing
#print axioms CE.AbstractChoice.theorem_2_16
#print axioms CE.AbstractChoice.theorem_2_16_preference_iff
#print axioms CE.AbstractChoice.theorem_2_17
#print axioms CE.AbstractChoice.claim_2_2_axioms_weaker
#print axioms CE.AbstractChoice.claim_2_2_axioms_strictly_weaker
#print axioms CE.AbstractChoice.satisficingTable
#print axioms CE.AbstractChoice.satisficingTable_valid
#print axioms CE.AbstractChoice.claim_2_2_no_counterpart
#print axioms CE.AbstractChoice.claim_2_2_no_counterpart_printed_false
#print axioms CE.AbstractChoice.ChoiceFunction.StrictlyRevealedWrt
#print axioms CE.AbstractChoice.ChoiceFunction.GeneralizedAxiom
#print axioms CE.AbstractChoice.StrictWeakTrans
#print axioms CE.AbstractChoice.NotBelow
#print axioms CE.AbstractChoice.claim_2_3_revealed_isOrderPair
#print axioms CE.AbstractChoice.claim_2_3_indifference_rationalizes
#print axioms CE.AbstractChoice.theorem_2_18
#print axioms CE.AbstractChoice.claim_2_3_observation_a
#print axioms CE.AbstractChoice.claim_2_3_observation_b
#print axioms CE.AbstractChoice.claim_2_3_observation_c
#print axioms CE.AbstractChoice.claim_2_3_normal_form
#print axioms CE.AbstractChoice.claim_2_3_union_acyclic
#print axioms CE.AbstractChoice.claim_2_3_footnote_3
#print axioms CE.AbstractChoice.theorem_2_19_necessity
#print axioms CE.AbstractChoice.theorem_2_19
#print axioms CE.AbstractChoice.weak_utility_isPreference
#print axioms CE.AbstractChoice.ChainThrough
#print axioms CE.AbstractChoice.claim_2_3_chainThrough_transitive
#print axioms CE.AbstractChoice.seriesUtility
#print axioms CE.AbstractChoice.weak_series_summable
#print axioms CE.AbstractChoice.weak_seriesUtility_le
#print axioms CE.AbstractChoice.weak_seriesUtility_lt
#print axioms CE.AbstractChoice.weak_exists_utility
#print axioms CE.AbstractChoice.theorem_2_19_utility
#print axioms CE.AbstractChoice.weak_strictPart_notBelow
#print axioms CE.AbstractChoice.proposition_2_20_complete
#print axioms CE.AbstractChoice.proposition_2_20_monotonic
#print axioms CE.AbstractChoice.proposition_2_20
#print axioms CE.AbstractChoice.theorem_2_21
#print axioms CE.AbstractChoice.claim_2_3_boundary
#print axioms CE.AbstractChoice.claim_2_3_quasitransitivity_no_content
#print axioms CE.AbstractChoice.claim_2_3_axiom_implies_boundary
#print axioms CE.AbstractChoice.ChoiceFunction.ofObservations
#print axioms CE.AbstractChoice.weak_revealed_ofObservations
#print axioms CE.AbstractChoice.weak_strictlyRevealed_ofObservations
#print axioms CE.AbstractChoice.weak_rationalizes_ofObservations
#print axioms CE.AbstractChoice.weak_strictPart_utility
#print axioms CE.AbstractChoice.theorem_2_19_observations
#print axioms CE.AbstractChoice.theorem_2_19_observations_utility
#print axioms CE.AbstractChoice.weak_preorder_pair
#print axioms CE.AbstractChoice.claim_2_3_ge_gt
#print axioms CE.AbstractChoice.claim_2_3_ge_strong
#print axioms CE.AbstractChoice.claim_2_3_countable_dense_strong
#print axioms CE.AbstractChoice.theorem_2_19_euclidean
#print axioms CE.AbstractChoice.claim_2_3_no_countable_dense_gt
#print axioms CE.AbstractChoice.claim_2_3_instance_real
#print axioms CE.AbstractChoice.claim_2_3_axiom_testable
#print axioms CE.AbstractChoice.claim_2_3_preference_has_content
#print axioms CE.AbstractChoice.theorem_2_19_needs_comprehensive
#print axioms CE.AbstractChoice.theorem_2_19_needs_strictWeakTrans
#print axioms CE.AbstractChoice.ChoiceFunction.Subrationalizes
#print axioms CE.AbstractChoice.ChoiceFunction.alwaysChosen
#print axioms CE.AbstractChoice.ChoiceFunction.PartiallyCongruent
#print axioms CE.AbstractChoice.claim_2_4_dual
#print axioms CE.AbstractChoice.claim_2_4_alwaysChosen_singleton
#print axioms CE.AbstractChoice.claim_2_4_alwaysChosen_finite
#print axioms CE.AbstractChoice.subrational_exists_best
#print axioms CE.AbstractChoice.proposition_2_22
#print axioms CE.AbstractChoice.claim_2_4_partial_not_congruent
#print axioms CE.AbstractChoice.claim_2_4_exists_wellOrdering
#print axioms CE.AbstractChoice.theorem_2_23_break_ties
#print axioms CE.AbstractChoice.theorem_2_23_necessity
#print axioms CE.AbstractChoice.MaximalIn
#print axioms CE.AbstractChoice.ChoiceFunction.Admissible
#print axioms CE.AbstractChoice.claim_2_4_eq_admissible
#print axioms CE.AbstractChoice.subrational_chain_finite
#print axioms CE.AbstractChoice.claim_2_4_chain_admissible
#print axioms CE.AbstractChoice.RankAbove
#print axioms CE.AbstractChoice.claim_2_4_rankAbove_eq_transGen
#print axioms CE.AbstractChoice.claim_2_4_rankAbove_partialOrder
#print axioms CE.AbstractChoice.claim_2_4_display_2_2
#print axioms CE.AbstractChoice.claim_2_4_maximal_complete
#print axioms CE.AbstractChoice.theorem_2_23_of_pairs
#print axioms CE.AbstractChoice.ChoiceFunction.addPairs
#print axioms CE.AbstractChoice.subrational_addPairs_of_mem
#print axioms CE.AbstractChoice.subrational_addPairs_of_notMem
#print axioms CE.AbstractChoice.claim_2_4_addPairs_partiallyCongruent
#print axioms CE.AbstractChoice.theorem_2_23_sufficiency
#print axioms CE.AbstractChoice.theorem_2_23
#print axioms CE.AbstractChoice.claim_2_4_instance
#print axioms CE.AbstractChoice.theorem_2_23_needs_finite_choice
#print axioms CE.AbstractChoice.claim_2_4_not_falsifiable
#print axioms CE.AbstractChoice.claim_2_4_falsifiable_finite
#print axioms CE.AbstractChoice.MonotonicOverActs
#print axioms CE.AbstractChoice.ChoiceFunction.PaysAct
#print axioms CE.AbstractChoice.claim_2_5_act_exists_unique
#print axioms CE.AbstractChoice.claim_2_5_acts_iff
#print axioms CE.AbstractChoice.elicitation_best_iff
#print axioms CE.AbstractChoice.claim_2_5_dominance
#print axioms CE.AbstractChoice.claim_2_5_dominance_all_states
#print axioms CE.AbstractChoice.claim_2_5_dominates_everything
#print axioms CE.AbstractChoice.claim_2_5_dominance_printed_only_if
#print axioms CE.AbstractChoice.elicitation_statewise_monotonic
#print axioms CE.AbstractChoice.claim_2_5_dominance_printed_false
#print axioms CE.AbstractChoice.claim_2_5_unassociated_state
#print axioms CE.AbstractChoice.claim_2_5_shared_state
#print axioms CE.AbstractChoice.claim_2_5_dominance_instance
#print axioms CE.AbstractChoice.claim_2_5_complementarity
#print axioms CE.AbstractChoice.claim_2_5_no_separability
