/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEAbstractChoice.WeakAxiomTheorems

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
