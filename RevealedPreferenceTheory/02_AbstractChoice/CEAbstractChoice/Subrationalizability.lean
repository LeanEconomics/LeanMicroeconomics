/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEAbstractChoice.Definitions
import Mathlib.Order.Zorn
import Mathlib.Order.WellFounded
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.TFAE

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
