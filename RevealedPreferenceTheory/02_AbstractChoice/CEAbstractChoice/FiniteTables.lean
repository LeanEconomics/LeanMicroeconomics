/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEAbstractChoice.Definitions
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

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
