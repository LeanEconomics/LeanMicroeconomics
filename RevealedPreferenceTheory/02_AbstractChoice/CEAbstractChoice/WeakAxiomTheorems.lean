/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEAbstractChoice.StrongRationalization
import Mathlib.Data.Set.Card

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
