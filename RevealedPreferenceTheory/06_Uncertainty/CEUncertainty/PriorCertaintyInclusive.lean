/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEUncertainty.PriorDependent
import CEAbstractChoice.StrongRationalization

/-!
# Choice functions on certainty inclusive domains

Chambers and Echenique, *Revealed Preference Theory*, Section 8.4, pp. 126-127: Theorem 8.10.

A choice function is defined on an arbitrary family of budgets, each a nonempty set of acts. The
family is certainty inclusive if it contains `{x, y}` for all payoffs `x, y`, identified with
constant acts; for `x = y` this is the budget `{x}`. The rationalizing preference is defined on all
acts, and uniform monotonicity refers to that preference. The sets of states and payoffs are
arbitrary: finiteness is not needed, except to pass to act-dependent priors by Proposition 8.9.

The budgets `{x}` are not needed (`theorem_8_10_distinct`), the budgets `{x, y}` are
(`theorem_8_10_needs_certainty`).
-/

namespace CE.Uncertainty

open CE.Foundations CE.AbstractChoice Relation

variable {Ω X : Type*}

/-- The budgets are **certainty inclusive** (p. 126): the choice from every pair of constant acts is
observed. -/
def CertaintyInclusive (c : ChoiceFunction (Ω → X)) : Prop :=
  ∀ x y : X, ({constAct Ω x, constAct Ω y} : Set (Ω → X)) ∈ c.budgets

/-- The relation `f ⊵ g` of p. 126 (there `≽'`): every payoff of `f` is revealed at least as good as
every payoff of `g`, as constant acts. -/
def UniformlyRevealed (c : ChoiceFunction (Ω → X)) (f g : Ω → X) : Prop :=
  ∀ ω ω', c.Revealed (constAct Ω (f ω)) (constAct Ω (g ω'))

/-- The relation `≽ᶜ ∪ ⊵` of Theorem 8.10. -/
def UniformUnion (c : ChoiceFunction (Ω → X)) (f g : Ω → X) : Prop :=
  c.Revealed f g ∨ UniformlyRevealed c f g

variable {c : ChoiceFunction (Ω → X)} {R : (Ω → X) → (Ω → X) → Prop}

theorem uniformUnion_isOrderPair (c : ChoiceFunction (Ω → X)) :
    IsOrderPair (UniformUnion c) c.StrictlyRevealed :=
  fun f g h => Or.inl (c.revealed_isOrderPair f g h)

/-- If the pair `{x, y}` of constant acts is a budget, then `x` is revealed at least as good as `y`,
or `y` is strictly revealed preferred to `x`. -/
theorem revealed_or_strict_of_pair {x y : X}
    (h : ({constAct Ω x, constAct Ω y} : Set (Ω → X)) ∈ c.budgets) :
    c.Revealed (constAct Ω x) (constAct Ω y) ∨
      c.StrictlyRevealed (constAct Ω y) (constAct Ω x) := by
  by_cases hx : constAct Ω x ∈ c.choice {constAct Ω x, constAct Ω y}
  · exact Or.inl ⟨_, h, Or.inl rfl, Or.inr rfl, hx⟩
  · obtain ⟨z, hz⟩ := c.choice_nonempty _ h
    rcases c.choice_subset _ h hz with rfl | hzy
    · exact absurd hz hx
    · have hzy' : z = constAct Ω y := hzy
      exact Or.inr ⟨_, h, Or.inr rfl, Or.inl rfl, hzy' ▸ hz, hx⟩

/-- On a certainty inclusive domain the revealed ranking of constant acts is complete; in
particular every constant act is revealed at least as good as itself, by the budget `{x}`. -/
theorem claim_8_4_constants_complete (hc : CertaintyInclusive c) :
    CompleteRel fun x y => c.Revealed (constAct Ω x) (constAct Ω y) := fun x y =>
  (revealed_or_strict_of_pair (hc x y)).imp id fun h => c.revealed_isOrderPair _ _ h

/-- Necessity in Theorem 8.10, on any domain. -/
theorem theorem_8_10_necessary (hR : IsPreference R) (hm : UniformlyMonotone R)
    (h : c.StronglyRationalizes R) : AcyclicPair (UniformUnion c) c.StrictlyRevealed := by
  have he := (theorem_2_5 hR).1 h
  refine (theorem_1_5 (uniformUnion_isOrderPair c)).1 ⟨R, hR, ?_, he.2⟩
  rintro f g (hfg | hfg)
  · exact he.1 f g hfg
  · exact hm f g fun ω ω' => he.1 _ _ (hfg ω ω')

/-- `≽ᶜ ∪ ⊵` enlarged by treating equal payoffs as comparable, whether or not `{x}` is a budget. -/
def UniformUnionRefl (c : ChoiceFunction (Ω → X)) (f g : Ω → X) : Prop :=
  c.Revealed f g ∨ ∀ ω ω', f ω = g ω' ∨ c.Revealed (constAct Ω (f ω)) (constAct Ω (g ω'))

/-- The enlargement adds only comparisons with a constant act that is never chosen. -/
theorem uniformUnionRefl_cases {f g : Ω → X} (h : UniformUnionRefl c f g) :
    UniformUnion c f g ∨ ∃ x, g = constAct Ω x ∧ ∀ k, ¬ c.Revealed (constAct Ω x) k := by
  rcases h with h | h
  · exact Or.inl (Or.inl h)
  · by_cases hu : UniformlyRevealed c f g
    · exact Or.inl (Or.inr hu)
    · unfold UniformlyRevealed at hu
      push Not at hu
      obtain ⟨ω, ω', hn⟩ := hu
      have he : f ω = g ω' := (h ω ω').resolve_right hn
      have hdead : ∀ k, ¬ c.Revealed (constAct Ω (f ω)) k := by
        intro k hk
        exact hn (he ▸ (claim_2_1_revealed_pair_restrictions hk).1)
      refine Or.inr ⟨f ω, funext fun ω'' => ?_, hdead⟩
      exact ((h ω ω'').resolve_right (hdead _)).symm

theorem uniformUnionRefl_acyclic (h : AcyclicPair (UniformUnion c) c.StrictlyRevealed) :
    AcyclicPair (UniformUnionRefl c) c.StrictlyRevealed := by
  have key : ∀ f g, ReflTransGen (UniformUnionRefl c) f g → ReflTransGen (UniformUnion c) f g ∨
      ∃ x, g = constAct Ω x ∧ ∀ k, ¬ c.Revealed (constAct Ω x) k := by
    intro f g hfg
    induction hfg with
    | refl => exact Or.inl ReflTransGen.refl
    | tail _ hbd ih =>
      rcases ih with ih | ⟨x, rfl, hx⟩
      · exact (uniformUnionRefl_cases hbd).imp ih.tail id
      · refine Or.inr ⟨x, funext fun ω => ?_, hx⟩
        rcases hbd with hbd | hbd
        · exact absurd hbd (hx _)
        · exact ((hbd ω ω).resolve_right (hx _)).symm
  intro f g hfg hgf
  rcases key f g hfg with h1 | ⟨x, rfl, hx⟩
  · exact h f g h1 hgf
  · exact hx _ (c.revealed_isOrderPair _ _ hgf)

/-- Theorem 8.10 when only pairs of *distinct* constant acts are known to be budgets. -/
theorem theorem_8_10_distinct
    (hc : ∀ x y : X, x ≠ y → ({constAct Ω x, constAct Ω y} : Set (Ω → X)) ∈ c.budgets) :
    (∃ R, IsPreference R ∧ UniformlyMonotone R ∧ c.StronglyRationalizes R) ↔
      AcyclicPair (UniformUnion c) c.StrictlyRevealed := by
  refine ⟨fun ⟨R, hR, hm, h⟩ => theorem_8_10_necessary hR hm h, fun h => ?_⟩
  have hop : IsOrderPair (UniformUnionRefl c) c.StrictlyRevealed :=
    fun f g hfg => Or.inl (c.revealed_isOrderPair f g hfg)
  obtain ⟨R, hR, h1, h2⟩ := (theorem_1_5 hop).2 (uniformUnionRefl_acyclic h)
  refine ⟨R, hR, fun f g hfg => h1 f g (Or.inr fun ω ω' => ?_),
    theorem_2_4 ⟨fun f g hfg => h1 f g (Or.inl hfg), h2⟩⟩
  by_cases he : f ω = g ω'
  · exact Or.inl he
  · refine Or.inr ((revealed_or_strict_of_pair (hc _ _ he)).resolve_right fun hs => ?_)
    exact (h2 _ _ hs).2 (hfg ω ω')

/-- **Theorem 8.10** (Bossert and Suzumura; Chambers-Echenique, p. 127). A choice function on a
certainty inclusive domain is strongly rationalized by a uniformly monotone preference relation iff
`⟨≽ᶜ ∪ ⊵, ≻ᶜ⟩` is acyclic. -/
theorem theorem_8_10 (hc : CertaintyInclusive c) :
    (∃ R, IsPreference R ∧ UniformlyMonotone R ∧ c.StronglyRationalizes R) ↔
      AcyclicPair (UniformUnion c) c.StrictlyRevealed :=
  theorem_8_10_distinct fun x y _ => hc x y

/-- Theorem 8.10 and Proposition 8.9 together: the testable implications of an act-dependent prior
when there are finitely many acts. -/
theorem claim_8_4_act_dependent_test [Fintype Ω] [Nonempty Ω] [Finite (Ω → X)]
    (hc : CertaintyInclusive c) :
    (∃ R, IsActDependent R ∧ c.StronglyRationalizes R) ↔
      AcyclicPair (UniformUnion c) c.StrictlyRevealed := by
  rw [← theorem_8_10 hc]
  constructor
  · exact fun ⟨R, hA, h⟩ => ⟨R, hA.isPreference, hA.uniformlyMonotone, h⟩
  · exact fun ⟨R, hR, hm, h⟩ => ⟨R, (proposition_8_9 hR).2 hm, h⟩

/-! ### Concrete choice functions: two states, two payoffs -/

/-- Budgets of constant acts, and two budgets with the act `(1, 0)`. The bet `(1, 0)` is as good as
the constant `0`. -/
abbrev certaintyTable : List (Row (Bool → Bool)) :=
  [⟨{fun _ => true}, {fun _ => true}⟩, ⟨{fun _ => false}, {fun _ => false}⟩,
    ⟨{fun _ => true, fun _ => false}, {fun _ => true}⟩,
    ⟨{fun b => b, fun _ => false}, {fun b => b, fun _ => false}⟩,
    ⟨{fun _ => true, fun b => b}, {fun _ => true}⟩]

/-- As before, but the constant `0` is chosen over the act `(1, 0)`. -/
abbrev certaintyTableBad : List (Row (Bool → Bool)) :=
  [⟨{fun _ => true}, {fun _ => true}⟩, ⟨{fun _ => false}, {fun _ => false}⟩,
    ⟨{fun _ => true, fun _ => false}, {fun _ => true}⟩,
    ⟨{fun b => b, fun _ => false}, {fun _ => false}⟩]

/-- One budget with both constant acts and `(1, 0)`, from which `(1, 0)` is chosen. -/
abbrev uncertainTable : List (Row (Bool → Bool)) :=
  [⟨{fun b => b, fun _ => true, fun _ => false}, {fun b => b}⟩]

theorem certaintyTable_valid : ValidTable certaintyTable := by decide

theorem certaintyTableBad_valid : ValidTable certaintyTableBad := by decide

theorem uncertainTable_valid : ValidTable uncertainTable := by decide

theorem certaintyInclusive_ofTable {L : List (Row (Bool → Bool))} (hL : ValidTable L)
    (h : ∀ x y : Bool, ∃ p ∈ L, p.budget = {constAct Bool x, constAct Bool y}) :
    CertaintyInclusive (ofTable L hL) := by
  intro x y
  obtain ⟨p, hp, hpb⟩ := h x y
  exact ⟨p, hp, by rw [hpb]; simp⟩

/-- A concrete case of Theorem 8.10 in which the test is passed. -/
theorem theorem_8_10_instance : ∃ c : ChoiceFunction (Bool → Bool), CertaintyInclusive c ∧
    AcyclicPair (UniformUnion c) c.StrictlyRevealed ∧
      c.StrictlyRevealed (constAct Bool true) fun b => b := by
  have hc : CertaintyInclusive (ofTable _ certaintyTable_valid) :=
    certaintyInclusive_ofTable _ (by decide)
  obtain ⟨-, hA, hm, -, -⟩ := claim_8_4_maxmin_example
  refine ⟨_, hc, (theorem_8_10 hc).1 ⟨_, hA.isPreference, hm, ?_⟩, ?_⟩
  · rw [ofTable_stronglyRationalizes]
    decide
  · rw [ofTable_strictlyRevealed]
    decide

/-- A certainty inclusive choice function that satisfies congruence, so that a preference relation
strongly rationalizes it, but fails the test of Theorem 8.10: `1 ≻ᶜ 0`, but `0 ≻ᶜ (1, 0)`. -/
theorem theorem_8_10_violation : ∃ c : ChoiceFunction (Bool → Bool), CertaintyInclusive c ∧
    c.Congruent ∧ ¬ AcyclicPair (UniformUnion c) c.StrictlyRevealed := by
  refine ⟨ofTable _ certaintyTableBad_valid, certaintyInclusive_ofTable _ (by decide), ?_, ?_⟩
  · rw [← theorem_2_6]
    refine ⟨fun f g => (if g false then 2 else if g true then 0 else 1 : ℕ) ≤
      if f false then 2 else if f true then 0 else 1,
      ⟨fun _ _ => le_total _ _, fun _ _ _ h h' => le_trans h' h⟩, ?_⟩
    rw [ofTable_stronglyRationalizes]
    decide
  · intro h
    refine h (fun b => b) (fun _ => false) (ReflTransGen.single (Or.inr fun ω ω' => ?_)) ?_
    · rw [ofTable_revealed]
      revert ω ω'
      decide
    · rw [ofTable_strictlyRevealed]
      decide

/-- Theorem 8.10 fails without a certainty inclusive domain: if the act `(1, 0)` is chosen from the
set of `(1, 0)` and the two constant acts, then the pair is acyclic, but no uniformly monotone
preference relation strongly rationalizes the choice. -/
theorem theorem_8_10_needs_certainty : ∃ c : ChoiceFunction (Bool → Bool),
    AcyclicPair (UniformUnion c) c.StrictlyRevealed ∧
      ¬ ∃ R, IsPreference R ∧ UniformlyMonotone R ∧ c.StronglyRationalizes R := by
  have hr : ∀ f g, (ofTable _ uncertainTable_valid).Revealed f g → f = fun b => b := by
    intro f g h
    rw [ofTable_revealed] at h
    revert f g
    decide
  have hs : ∀ f, ¬ (ofTable _ uncertainTable_valid).StrictlyRevealed f fun b => b := by
    intro f h
    rw [ofTable_strictlyRevealed] at h
    revert f
    decide
  refine ⟨ofTable _ uncertainTable_valid, ?_, ?_⟩
  · intro f g hfg hgf
    have hf : f = fun b => b := by
      rcases ReflTransGen.cases_head hfg with rfl | ⟨k, h | h, -⟩
      · exact hr _ _ ((ofTable _ uncertainTable_valid).revealed_isOrderPair _ _ hgf)
      · exact hr _ _ h
      · exact absurd (hr _ _ (h true true)) fun h' =>
          absurd ((congrFun h' true).symm.trans (congrFun h' false)) (by decide)
    exact hs g (hf ▸ hgf)
  · rintro ⟨R, hR, hm, h⟩
    have he := (theorem_2_5 hR).1 h
    refine claim_8_4_uniform_violation hm hR true false (fun b => b)
      (fun ω => by cases ω <;> simp) ⟨he.2 _ _ ?_, he.2 _ _ ?_⟩ <;>
    · rw [ofTable_strictlyRevealed]
      decide

end CE.Uncertainty
