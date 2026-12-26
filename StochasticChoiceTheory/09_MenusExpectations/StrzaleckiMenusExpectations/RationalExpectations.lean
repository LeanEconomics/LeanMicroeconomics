/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiMenusExpectations.FiniteRandomUtility

/-!
# Rational expectations and Sophistication

Strzalecki, *Stochastic Choice Theory*, Section 8.3 (pp. 117-118): Ahn-Sarver pairs
(Definition 8.12), Rational Expectations (Definition 8.13), Sophistication (Axiom 8.14) and the
theorem of Ahn and Sarver (Theorem 8.15). The book states the axiom and the theorem roughly. Our
precise form:

* The random expected utility of period 2 may have ties (`REUTieRep`), because Definition 4.12
  has no instance with finitely many realizations (`definition_8_12_printed_vacuous`).
* A menu is *without ties* (`WithoutTies`) if in every representation of `ρ` with finitely many
  realizations the best element of the menu is unique with probability one. This is a property of
  `ρ`; for a given representation it is enough to check that one (`withoutTies_iff`).
* In Sophistication (`Sophistication`) the menu `A` is nonempty and `p ∉ A`.
* The pair has Rational Expectations if *some* representation of it has the same distribution of the
  utility under both probabilities (`HasRationalExpectations`).
* `theorem_8_15`: an Ahn-Sarver pair has Rational Expectations iff it satisfies Sophistication.
* `theorem_8_15_printed_false`: Definition 8.13 refers to the representation at hand. With this
  reading the theorem is false: the scale of the utility can compensate for wrong beliefs.
* `claim_8_3_unforeseen` and `claim_8_3_unused`: the two directions of Sophistication (p. 118) are
  equivalent to the two inclusions between the sets of preferences that are possible in the eyes of
  the agent and those that occur.
-/

namespace Strzalecki.MenusExpectations

open StochasticRisk RandomUtility MeasureTheory CE.Foundations

universe u v w

variable {Z : Type u} [Fintype Z] {Ω : Type v} [MeasurableSpace Ω] {P₁ P₂ : Measure Ω}
  {U : Ω → Lottery Z → ℝ} {R : LotteryMenu Z → LotteryMenu Z → Prop} {ρ : SCF (Lottery Z)}

/-! ### Definitions -/

variable (P₁ P₂ U R ρ) in
/-- A **representation of an Ahn-Sarver pair** (Definition 8.12; Strzalecki, p. 117): the random
utility `U` with finitely many realizations gives a DLR representation of the preference over menus
`R` under the belief `P₁`, and a random expected utility representation of the stochastic choice
function `ρ` (with some tie-breaking rule) under the data generating process `P₂`. -/
structure AhnSarverRep : Prop where
  dlr : DLRRep P₁ U R
  reu : REUTieRep P₂ U ρ
  finite : (Set.range U).Finite

/-- **Definition 8.12** (Strzalecki, p. 117): `(R, ρ)` is an **Ahn-Sarver pair**. -/
def IsAhnSarverPair (R : LotteryMenu Z → LotteryMenu Z → Prop) (ρ : SCF (Lottery Z)) : Prop :=
  ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (P₁ P₂ : Measure Ω) (U : Ω → Lottery Z → ℝ),
    AhnSarverRep P₁ P₂ U R ρ

/-- **Definition 8.13** (Strzalecki, p. 117): the pair `(R, ρ)` has **Rational Expectations** if it
has a representation in which the distribution of the utility under the belief is the same as under
the data generating process. -/
def HasRationalExpectations (R : LotteryMenu Z → LotteryMenu Z → Prop) (ρ : SCF (Lottery Z)) :
    Prop :=
  ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (P₁ P₂ : Measure Ω) (U : Ω → Lottery Z → ℝ),
    AhnSarverRep P₁ P₂ U R ρ ∧ P₁.map U = P₂.map U

/-- With probability one the menu `B` has a unique best element. -/
def UniqueBest (P : Measure Ω) (U : Ω → Lottery Z → ℝ) (B : Finset (Lottery Z)) : Prop :=
  ∀ᵐ ω ∂P, ∃ p ∈ B, ω ∈ bestEvent U B p

/-- **Menus without ties** (our definition, for Axiom 8.14 of Strzalecki, p. 117): in every
representation of `ρ` by a distribution over Bernoulli utilities with finite support, the best
element of the menu is unique with probability one. -/
def WithoutTies (ρ : SCF (Lottery Z)) (B : Finset (Lottery Z)) : Prop :=
  ∀ μ : Measure (Z → ℝ), REUTieRep μ (fun u => EU u) ρ →
    FiniteRealizations μ (fun u : Z → ℝ => EU u) → UniqueBest μ (fun u => EU u) B

open Classical in
/-- **Axiom 8.14 (Sophistication)** (Strzalecki, p. 117): for every menu `A ∪ {p}` without ties, the
agent strictly prefers `A ∪ {p}` to `A` iff `p` is chosen from `A ∪ {p}` with positive
probability. -/
def Sophistication (R : LotteryMenu Z → LotteryMenu Z → Prop) (ρ : SCF (Lottery Z)) : Prop :=
  ∀ (A : Finset (Lottery Z)) (hA : A.Nonempty) (p : Lottery Z), p ∉ A →
    WithoutTies ρ (insert p A) →
      (StrictPart R (finLM (insert p A) (Finset.insert_nonempty p A)) (finLM A hA) ↔
        0 < ρ.P (insert p A) p)

open Classical in
/-- One direction of Sophistication (Strzalecki, p. 118): the agent wants to add an option only if
it is chosen with positive probability. -/
def SophisticationOnlyIf (R : LotteryMenu Z → LotteryMenu Z → Prop) (ρ : SCF (Lottery Z)) : Prop :=
  ∀ (A : Finset (Lottery Z)) (hA : A.Nonempty) (p : Lottery Z), p ∉ A →
    WithoutTies ρ (insert p A) →
      StrictPart R (finLM (insert p A) (Finset.insert_nonempty p A)) (finLM A hA) →
        0 < ρ.P (insert p A) p

open Classical in
/-- The other direction of Sophistication (Strzalecki, p. 118): the agent wants to add an option if
it is chosen with positive probability. -/
def SophisticationIf (R : LotteryMenu Z → LotteryMenu Z → Prop) (ρ : SCF (Lottery Z)) : Prop :=
  ∀ (A : Finset (Lottery Z)) (hA : A.Nonempty) (p : Lottery Z), p ∉ A →
    WithoutTies ρ (insert p A) → 0 < ρ.P (insert p A) p →
      StrictPart R (finLM (insert p A) (Finset.insert_nonempty p A)) (finLM A hA)

/-- **A common state space is no restriction** (Strzalecki, p. 117, footnote 6): a DLR
representation and a random expected utility representation on different spaces, both with finitely
many realizations, give a representation of the pair on one space with one utility function. -/
theorem claim_8_3_common_space {Ω₁ : Type v} {Ω₂ : Type w} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {Q₁ : Measure Ω₁} {Q₂ : Measure Ω₂} {V₁ : Ω₁ → Lottery Z → ℝ}
    {V₂ : Ω₂ → Lottery Z → ℝ} (h₁ : DLRRep Q₁ V₁ R) (h₂ : REUTieRep Q₂ V₂ ρ)
    (hf₁ : (Set.range V₁).Finite) (hf₂ : (Set.range V₂).Finite) :
    AhnSarverRep (Q₁.map Sum.inl) (Q₂.map Sum.inr) (Sum.elim V₁ V₂) R ρ := by
  have hV : Measurable (Sum.elim V₁ V₂) := h₁.measurable.sumElim h₂.measurable
  have := h₁.isProb
  have := h₂.isProb
  have i₁ : MeasurableEmbedding (Sum.inl : Ω₁ → Ω₁ ⊕ Ω₂) :=
    ⟨Sum.inl_injective, measurable_inl, fun _ => measurableSet_inl_image.2⟩
  have i₂ : MeasurableEmbedding (Sum.inr : Ω₂ → Ω₁ ⊕ Ω₂) :=
    ⟨Sum.inr_injective, measurable_inr, fun _ => measurableSet_inr_image.2⟩
  refine ⟨⟨inferInstance, hV, i₁.ae_map_iff.2 h₁.eu, fun A => i₁.integrable_map_iff.2
    (h₁.integrable A), fun A B => ?_⟩, ⟨inferInstance, hV, i₂.ae_map_iff.2 h₂.eu,
      i₂.ae_map_iff.2 h₂.nonconst, fun A p hp => ?_, fun A p hp => ?_⟩, ?_⟩
  · rw [i₁.integral_map, i₁.integral_map]
    exact h₁.represents A B
  · rw [measureReal_def, i₂.map_apply]
    exact h₂.lower A p hp
  · rw [measureReal_def, i₂.map_apply]
    exact h₂.upper A p hp
  · rw [Set.Sum.elim_range]
    exact hf₁.union hf₂

/-! ### Menus without ties -/


variable [Nonempty Z]

/-- The normalized utilities for which `p` is the unique best element of `B`. -/
def bestStates (B : Finset (Lottery Z)) (p : Lottery Z) : Set (Z → ℝ) :=
  {n | ∀ q ∈ B, q ≠ p → EU n q < EU n p}

omit [MeasurableSpace Ω] in
/-- For a nonconstant utility the unique best element depends only on the normalization. -/
theorem mem_bestEvent_iff {ω : Ω} (h : U ω = EU (bernoulliOf U ω))
    (h0 : 0 < spread (bernoulliOf U ω)) (B : Finset (Lottery Z)) (p : Lottery Z) :
    ω ∈ bestEvent U B p ↔ normalState (bernoulliOf U ω) ∈ bestStates B p := by
  refine forall₃_congr fun q _ _ => ?_
  rw [h, EU_lt_iff_normal h0]

omit [MeasurableSpace Ω] in
/-- If the menu has another element, then `p` is not the unique best element for a constant
utility. -/
theorem spread_pos_of_best {ω : Ω} (h : U ω = EU (bernoulliOf U ω))
    {B : Finset (Lottery Z)} {p q : Lottery Z} (hq : q ∈ B) (hqp : q ≠ p)
    (hω : ω ∈ bestEvent U B p) : 0 < spread (bernoulliOf U ω) := by
  have h1 := hω q hq hqp
  rw [h] at h1
  exact (not_trivial_iff _).1 ⟨q, p, not_le.2 h1⟩

/-- A menu has a unique best element with probability one iff every normalized utility with positive
probability has a unique best element. -/
theorem uniqueBest_iff (h : REUTieRep P₂ U ρ) (hf : FiniteRealizations P₂ U)
    (B : Finset (Lottery Z)) :
    UniqueBest P₂ U B ↔ ∀ n, P₂ (classEvent U n) ≠ 0 → ∃ p ∈ B, n ∈ bestStates B p := by
  have h1 := measure_states_eq_zero_iff hf {n | ¬ ∃ p ∈ B, n ∈ bestStates B p}
  have h2 : (∀ n, P₂ (classEvent U n) ≠ 0 → ∃ p ∈ B, n ∈ bestStates B p) ↔
      ∀ n ∈ {n | ¬ ∃ p ∈ B, n ∈ bestStates B p}, P₂ (classEvent U n) = 0 :=
    forall_congr' fun n => not_imp_comm
  rw [h2, ← h1, measure_eq_zero_iff_ae_notMem]
  refine Filter.eventually_congr ?_
  filter_upwards [ae_eq_EU h.eu, ae_spread_pos h.eu h.nonconst] with ω h3 h4
  rw [and_iff_right h4, not_not]
  exact exists_congr fun p => and_congr_right fun _ => mem_bestEvent_iff h3 h4 B p

omit [Fintype Z] [Nonempty Z] in
theorem bernoulliOf_EU : bernoulliOf (fun u : Z → ℝ => EU u) = id := by
  funext u z
  exact EU_pointMass u z

omit [Fintype Z] [Nonempty Z] in
/-- The distribution of the Bernoulli utility is a representation, too. -/
theorem REUTieRep.map_bernoulli [Finite Z] (h : REUTieRep P₂ U ρ) :
    REUTieRep (P₂.map (bernoulliOf U)) (fun u => EU u) ρ := by
  let _ := Fintype.ofFinite Z
  have hm := measurable_bernoulliOf h.measurable
  have hE : Measurable fun u : Z → ℝ => EU u := measurable_EU measurable_id
  have := h.isProb
  refine ⟨inferInstance, hE,
    Filter.Eventually.of_forall fun u => ⟨u, rfl⟩, ?_, fun A p hp => ?_, fun A p hp => ?_⟩
  · have h1 : MeasurableSet {u : Z → ℝ | ∃ p q, EU u p ≠ EU u q} := by
      have h2 : {u : Z → ℝ | ∃ p q, EU u p ≠ EU u q} = ⋃ x, ⋃ y, {u : Z → ℝ | u x ≠ u y} := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · rintro ⟨p, q, hpq⟩
          by_contra hne
          push Not at hne
          obtain ⟨x⟩ : Nonempty Z := by
            by_contra he
            rw [not_nonempty_iff] at he
            exact hpq (by simp [EU_eq_probVec])
          have h3 : u = fun _ => u x := funext fun y => hne y x
          rw [h3, EU_const, EU_const] at hpq
          exact hpq rfl
        · rintro ⟨x, y, hxy⟩
          exact ⟨pointMass x, pointMass y, by rwa [EU_pointMass, EU_pointMass]⟩
      rw [h2]
      exact .iUnion fun x => .iUnion fun y =>
        (measurableSet_eq_fun (measurable_pi_apply x) (measurable_pi_apply y)).compl
    rw [ae_map_iff hm.aemeasurable h1]
    filter_upwards [ae_eq_EU h.eu, h.nonconst] with ω h3 h4
    rwa [h3] at h4
  · refine le_trans (le_of_eq ?_) (h.lower A p hp)
    rw [map_measureReal_apply hm (measurableSet_bestEvent hE A p)]
    refine measureReal_congr ?_
    filter_upwards [ae_eq_EU h.eu] with ω h3
    refine propext ?_
    change (∀ q ∈ A, q ≠ p → EU (bernoulliOf U ω) q < EU (bernoulliOf U ω) p) ↔
      ∀ q ∈ A, q ≠ p → U ω q < U ω p
    rw [← h3]
  · refine (h.upper A p hp).trans (le_of_eq ?_)
    rw [map_measureReal_apply hm (measurableSet_argmaxEvent hE A p)]
    refine measureReal_congr ?_
    filter_upwards [ae_eq_EU h.eu] with ω h3
    refine propext ?_
    change (∀ q ∈ A, U ω q ≤ U ω p) ↔
      ∀ q ∈ A, EU (bernoulliOf U ω) q ≤ EU (bernoulliOf U ω) p
    rw [← h3]

omit [Fintype Z] [Nonempty Z] in
theorem FiniteRealizations.map_bernoulli [Finite Z] (hU : Measurable U)
    (h : FiniteRealizations P₂ U) :
    FiniteRealizations (P₂.map (bernoulliOf U)) (fun u : Z → ℝ => EU u) := by
  obtain ⟨F, hF, h⟩ := h
  let G : Set (Z → ℝ) := (fun V z => V (pointMass z)) '' F
  have hG : G.Finite := hF.image _
  refine ⟨(fun u => EU u) '' G, hG.image _, ?_⟩
  have h1 : ∀ᵐ u ∂(P₂.map (bernoulliOf U)), u ∈ G :=
    (ae_map_iff (measurable_bernoulliOf hU).aemeasurable hG.measurableSet).2
      (h.mono fun ω hω => ⟨U ω, hω, rfl⟩)
  exact h1.mono fun u hu => ⟨u, hu, rfl⟩

omit [Fintype Z] in
/-- **Menus without ties**: it is enough to check one representation with finitely many
realizations. -/
theorem withoutTies_iff [Finite Z] (h : REUTieRep P₂ U ρ) (hf : FiniteRealizations P₂ U)
    (B : Finset (Lottery Z)) : WithoutTies ρ B ↔ UniqueBest P₂ U B := by
  let _ := Fintype.ofFinite Z
  have key : ∀ {μ : Measure (Z → ℝ)}, REUTieRep μ (fun u => EU u) ρ →
      FiniteRealizations μ (fun u : Z → ℝ => EU u) →
        (UniqueBest μ (fun u => EU u) B ↔ UniqueBest P₂ U B) := by
    intro μ h1 h2
    have := h.isProb
    have := h1.isProb
    rw [uniqueBest_iff h hf, uniqueBest_iff h1 h2]
    refine forall_congr' fun n => ?_
    have h3 := h.classProb_eq hf h1 h2 n
    rw [measureReal_def, measureReal_def, ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (measure_ne_top _ _)] at h3
    rw [h3]
  exact ⟨fun h1 => (key h.map_bernoulli (hf.map_bernoulli h.measurable)).1
    (h1 _ h.map_bernoulli (hf.map_bernoulli h.measurable)), fun h1 μ h2 h3 => (key h2 h3).2 h1⟩

/-! ### The two sides of Sophistication -/

theorem measure_best_eq_zero_iff {P : Measure Ω} (heu : ∀ᵐ ω ∂P, IsEUFunction (U ω))
    (hf : FiniteRealizations P U) {B : Finset (Lottery Z)} {p q : Lottery Z} (hq : q ∈ B)
    (hqp : q ≠ p) :
    P (bestEvent U B p) = 0 ↔ ∀ n ∈ bestStates B p, P (classEvent U n) = 0 := by
  rw [← measure_states_eq_zero_iff hf]
  refine Eq.congr_left (measure_congr ?_)
  filter_upwards [ae_eq_EU heu] with ω h1
  refine propext ?_
  constructor
  · intro h2
    have h3 := spread_pos_of_best h1 hq hqp h2
    exact ⟨h3, (mem_bestEvent_iff h1 h3 B p).1 h2⟩
  · exact fun h2 => (mem_bestEvent_iff h1 h2.1 B p).2 h2.2

open Classical in
/-- The agent strictly prefers `A ∪ {p}` to `A` iff there is a normalized utility with positive
subjective probability for which `p` is better than all elements of `A`. -/
theorem DLRRep.strict_insert_iff (h : DLRRep P₁ U R) (hf : FiniteRealizations P₁ U)
    {A : Finset (Lottery Z)} (hA : A.Nonempty) {p : Lottery Z} (hp : p ∉ A) :
    StrictPart R (finLM (insert p A) (Finset.insert_nonempty p A)) (finLM A hA) ↔
      ∃ n ∈ bestStates (insert p A) p, P₁ (classEvent U n) ≠ 0 := by
  have h1 := h.integrable (finLM A hA)
  have h2 := h.integrable (finLM (insert p A) (Finset.insert_nonempty p A))
  have h3 : ∀ u : Z → ℝ, menuMax (EU u) (finLM A hA) ≤
      menuMax (EU u) (finLM (insert p A) (Finset.insert_nonempty p A)) := fun u =>
    menuMax_mono u fun q hq => Finset.mem_insert_of_mem hq
  have hmono := h.value_mono h3
  have hle : ∀ᵐ ω ∂P₁, menuMax (U ω) (finLM A hA) ≤
      menuMax (U ω) (finLM (insert p A) (Finset.insert_nonempty p A)) := by
    filter_upwards [ae_eq_EU h.eu] with ω h4
    rw [h4]
    exact h3 _
  obtain ⟨q, hq⟩ := hA
  rw [h.strict_iff, hmono.lt_iff_ne, Ne, integral_eq_iff_of_ae_le h1 h2 hle]
  have h5 := measure_best_eq_zero_iff (B := insert p A) (p := p) h.eu hf
    (Finset.mem_insert_of_mem hq) fun h => hp (h ▸ hq)
  have h6 : (∃ n ∈ bestStates (insert p A) p, P₁ (classEvent U n) ≠ 0) ↔
      ¬ ∀ n ∈ bestStates (insert p A) p, P₁ (classEvent U n) = 0 := by
    push Not
    rfl
  rw [h6, ← h5, measure_eq_zero_iff_ae_notMem]
  refine not_congr (Filter.eventually_congr ?_)
  filter_upwards [ae_eq_EU h.eu] with ω h4
  have h7 : ω ∈ bestEvent U (insert p A) p ↔ menuMax (U ω) (finLM A ⟨q, hq⟩) < U ω p := by
    rw [h4]
    obtain ⟨r, hr, hr'⟩ := exists_menuMax (bernoulliOf U ω) (finLM A ⟨q, hq⟩)
    rw [← hr', ← h4]
    constructor
    · exact fun h8 => h8 r (Finset.mem_insert_of_mem hr) fun h => hp (h ▸ hr)
    · intro h8 s hs hsp
      refine lt_of_le_of_lt ?_ h8
      rw [h4, hr']
      exact le_menuMax _ ((Finset.mem_insert.1 hs).resolve_left hsp)
  rw [h7, not_lt]
  constructor
  · intro h8
    rw [h8, h4]
    exact le_menuMax _ (Finset.mem_insert_self p A)
  · intro h8
    refine le_antisymm (by rw [h4]; exact h3 _) ?_
    rw [h4] at h8 ⊢
    refine menuMax_le_iff.2 fun r hr => ?_
    rcases Finset.mem_insert.1 hr with rfl | hr
    · exact h8
    · exact le_menuMax _ hr

omit [Fintype Z] [Nonempty Z] in
/-- In a menu without ties, the choice frequency is the probability of being the unique best
element. -/
theorem REUTieRep.prob_of_uniqueBest (h : REUTieRep P₂ U ρ) {B : Finset (Lottery Z)}
    (hB : UniqueBest P₂ U B) {p : Lottery Z} (hp : p ∈ B) :
    ρ.P B p = P₂.real (bestEvent U B p) := by
  have := h.isProb
  refine le_antisymm ((h.upper B p hp).trans (le_of_eq (measureReal_congr ?_))) (h.lower B p hp)
  filter_upwards [hB] with ω ⟨q, hq, h1⟩
  refine propext ⟨fun h2 => ?_, fun h2 r hr => ?_⟩
  · by_cases hqp : p = q
    · rw [hqp]
      exact h1
    · exact absurd (h1 p hp hqp) (not_lt.2 (h2 q hq))
  · by_cases hrp : r = p
    · rw [hrp]
    · exact (h2 r hr hrp).le

/-- In a menu without ties an alternative is chosen with positive probability iff it is the unique
best element for some normalized utility with positive probability. -/
theorem REUTieRep.prob_pos_iff (h : REUTieRep P₂ U ρ) (hf : FiniteRealizations P₂ U)
    {B : Finset (Lottery Z)} (hB : WithoutTies ρ B) {p q : Lottery Z} (hp : p ∈ B) (hq : q ∈ B)
    (hqp : q ≠ p) : 0 < ρ.P B p ↔ ∃ n ∈ bestStates B p, P₂ (classEvent U n) ≠ 0 := by
  have := h.isProb
  rw [h.prob_of_uniqueBest ((withoutTies_iff h hf B).1 hB) hp, measureReal_def,
    ENNReal.toReal_pos_iff, and_iff_left (measure_lt_top _ _), pos_iff_ne_zero, Ne,
    measure_best_eq_zero_iff h.eu hf hq hqp]
  push Not
  rfl

/-- Two different normalized utilities exist as soon as there is one. -/
theorem exists_ne_normalState {n : Z → ℝ} (hn : n ∈ normalStates Z) :
    ∃ m ∈ normalStates Z, m ≠ n := by
  have h1 : 0 < spread n := (spread_of_mem hn).symm ▸ one_pos
  obtain ⟨x, y, hxy⟩ := spread_pos_iff.1 h1
  have h2 : 0 < spread fun z => -n z := spread_pos_iff.2 ⟨x, y, fun h => hxy (neg_injective h)⟩
  refine ⟨normalState fun z => -n z, normalState_mem h2, fun h => hxy ?_⟩
  have h3 := eq_normalState fun z => -n z
  rw [h] at h3
  have h4 := congrFun h3 x
  have h5 := congrFun h3 y
  have h6 : (n x - n y) * (1 + spread fun z => -n z) = 0 := by linear_combination -h4 + h5
  rcases mul_eq_zero.1 h6 with h7 | h7
  · linarith
  · linarith

open Classical in
/-- **Separating menus for Sophistication**: for every normalized utility `n` there are a nonempty
menu `A` and a lottery `p ∉ A` such that `A ∪ {p}` is without ties and `n` is the only one among
the normalized utilities with positive probability, under `P₁` or `P₂`, for which `p` is the unique
best element. -/
theorem AhnSarverRep.exists_menu (h : AhnSarverRep P₁ P₂ U R ρ) {n : Z → ℝ}
    (hn : n ∈ normalStates Z) : ∃ (A : Finset (Lottery Z)) (_ : A.Nonempty) (p : Lottery Z),
      p ∉ A ∧ WithoutTies ρ (insert p A) ∧ n ∈ bestStates (insert p A) p ∧
        ∀ m ∈ bestStates (insert p A) p, (classEvent U m).Nonempty → m = n := by
  obtain ⟨m, hm, hmn⟩ := exists_ne_normalState hn
  have hf : FiniteRealizations P₂ U := finiteRealizations_of_range h.finite
  let W : Set (Z → ℝ) := insert n (insert m
    ((fun V => normalState fun z => V (pointMass z)) '' Set.range U ∩ normalStates Z))
  have hW : W.Finite := (((h.finite.image _).inter_of_left _).insert m).insert n
  have hWU : ∀ k, (classEvent U k).Nonempty → k ∈ W := by
    rintro k ⟨ω, hω⟩
    exact Or.inr (Or.inr ⟨⟨U ω, ⟨ω, rfl⟩, hω.2⟩, mem_normalStates_of_mem_classEvent hω⟩)
  obtain ⟨p, hp⟩ := exists_separating hW
    (Set.insert_subset hn (Set.insert_subset hm Set.inter_subset_right))
  have := hW.fintype
  let i : W := ⟨n, Or.inl rfl⟩
  have hinj : ∀ j : W, p j = p i → j = i := by
    intro j hj
    by_contra hne
    have h1 := hp i j hne
    rw [hj] at h1
    exact lt_irrefl _ h1
  let A : Finset (Lottery Z) := (Finset.univ.erase i).image p
  have hB : ∀ q, q ∈ insert (p i) A ↔ ∃ j, p j = q := by
    intro q
    simp only [A, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (rfl | ⟨j, -, rfl⟩)
      exacts [⟨i, rfl⟩, ⟨j, rfl⟩]
    · rintro ⟨j, rfl⟩
      by_cases hj : j = i
      · exact Or.inl (by rw [hj])
      · exact Or.inr ⟨j, hj, rfl⟩
  have hbest : ∀ j : W, j.1 ∈ bestStates (insert (p i) A) (p j) := by
    intro j q hq hqj
    obtain ⟨k, rfl⟩ := (hB q).1 hq
    exact hp j k fun e => hqj (by rw [e])
  refine ⟨A, ⟨p ⟨m, Or.inr (Or.inl rfl)⟩, Finset.mem_image_of_mem p (Finset.mem_erase.2
    ⟨fun e => hmn (congrArg Subtype.val e), Finset.mem_univ _⟩)⟩, p i, ?_, ?_, hbest i, ?_⟩
  · intro h1
    obtain ⟨j, hj, h2⟩ := Finset.mem_image.1 h1
    exact (Finset.mem_erase.1 hj).1 (hinj j h2)
  · rw [withoutTies_iff h.reu hf, uniqueBest_iff h.reu hf]
    intro k hk
    exact ⟨p ⟨k, hWU k (nonempty_of_measure_ne_zero hk)⟩, (hB _).2 ⟨_, rfl⟩, hbest ⟨k, _⟩⟩
  · intro k hk hk'
    by_contra hne
    let j : W := ⟨k, hWU k hk'⟩
    have hji : j ≠ i := fun e => hne (congrArg Subtype.val e)
    exact lt_asymm (hp j i hji.symm) (hk (p j) ((hB _).2 ⟨j, rfl⟩) fun e => hji (hinj j e))

/-! ### One-directional Sophistication -/

/-- **Unforeseen contingencies** (Strzalecki, p. 118): the direction
`A ∪ {p} ≻ A ⟹ ρ(p, A ∪ {p}) > 0` of Sophistication holds iff every nontrivial preference that the
agent considers possible does occur. The converse inclusion can fail: there may be preferences that
the agent does not foresee. -/
theorem claim_8_3_unforeseen (h : AhnSarverRep P₁ P₂ U R ρ) :
    SophisticationOnlyIf R ρ ↔
      ∀ n, P₁ (classEvent U n) ≠ 0 → P₂ (classEvent U n) ≠ 0 := by
  have hf₁ : FiniteRealizations P₁ U := finiteRealizations_of_range h.finite
  have hf₂ : FiniteRealizations P₂ U := finiteRealizations_of_range h.finite
  classical
  constructor
  · intro h1 n hn
    obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero hn
    obtain ⟨A, hA, p, hp, hB, h2, h3⟩ :=
      h.exists_menu (mem_normalStates_of_mem_classEvent hω)
    have h4 := h1 A hA p hp hB ((h.dlr.strict_insert_iff hf₁ hA hp).2 ⟨n, h2, hn⟩)
    obtain ⟨q, hq⟩ := hA
    obtain ⟨m, hm, h5⟩ := (h.reu.prob_pos_iff hf₂ hB (Finset.mem_insert_self p A)
      (Finset.mem_insert_of_mem hq) fun e => hp (e ▸ hq)).1 h4
    rwa [← h3 m hm (nonempty_of_measure_ne_zero h5)]
  · intro h1 A hA p hp hB h2
    obtain ⟨n, hn, h3⟩ := (h.dlr.strict_insert_iff hf₁ hA hp).1 h2
    obtain ⟨q, hq⟩ := hA
    exact (h.reu.prob_pos_iff hf₂ hB (Finset.mem_insert_self p A)
      (Finset.mem_insert_of_mem hq) fun e => hp (e ▸ hq)).2 ⟨n, hn, h1 n h3⟩

/-- **Unused options** (Strzalecki, p. 118): the direction `ρ(p, A ∪ {p}) > 0 ⟹ A ∪ {p} ≻ A` of
Sophistication holds iff the agent considers every nontrivial preference possible that does occur.
The converse inclusion can fail: the agent may imagine preferences that never occur. -/
theorem claim_8_3_unused (h : AhnSarverRep P₁ P₂ U R ρ) :
    SophisticationIf R ρ ↔
      ∀ n, P₂ (classEvent U n) ≠ 0 → P₁ (classEvent U n) ≠ 0 := by
  have hf₁ : FiniteRealizations P₁ U := finiteRealizations_of_range h.finite
  have hf₂ : FiniteRealizations P₂ U := finiteRealizations_of_range h.finite
  classical
  constructor
  · intro h1 n hn
    obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero hn
    obtain ⟨A, hA, p, hp, hB, h2, h3⟩ :=
      h.exists_menu (mem_normalStates_of_mem_classEvent hω)
    obtain ⟨q, hq⟩ := id hA
    have h4 := h1 A hA p hp hB ((h.reu.prob_pos_iff hf₂ hB (Finset.mem_insert_self p A)
      (Finset.mem_insert_of_mem hq) fun e => hp (e ▸ hq)).2 ⟨n, h2, hn⟩)
    obtain ⟨m, hm, h5⟩ := (h.dlr.strict_insert_iff hf₁ hA hp).1 h4
    rwa [← h3 m hm (nonempty_of_measure_ne_zero h5)]
  · intro h1 A hA p hp hB h2
    obtain ⟨q, hq⟩ := id hA
    obtain ⟨n, hn, h3⟩ := (h.reu.prob_pos_iff hf₂ hB (Finset.mem_insert_self p A)
      (Finset.mem_insert_of_mem hq) fun e => hp (e ▸ hq)).1 h2
    exact (h.dlr.strict_insert_iff hf₁ hA hp).2 ⟨n, hn, h1 n h3⟩

/-- Sophistication holds iff the agent considers exactly those nontrivial preferences possible that
do occur. -/
theorem sophistication_iff (h : AhnSarverRep P₁ P₂ U R ρ) :
    Sophistication R ρ ↔ ∀ n, P₁ (classEvent U n) ≠ 0 ↔ P₂ (classEvent U n) ≠ 0 := by
  constructor
  · exact fun h1 n => ⟨(claim_8_3_unforeseen h).1
      (fun A hA p hp hB => (h1 A hA p hp hB).1) n, (claim_8_3_unused h).1
        (fun A hA p hp hB => (h1 A hA p hp hB).2) n⟩
  · exact fun h1 A hA p hp hB => ⟨(claim_8_3_unforeseen h).2 (fun n => (h1 n).1) A hA p hp hB,
      (claim_8_3_unused h).2 (fun n => (h1 n).2) A hA p hp hB⟩

/-! ### Theorem 8.15 -/

/-- Rational expectations in a representation: the normalized utilities have the same probability
under both measures. -/
theorem classProb_of_map_eq (hU : Measurable U) (h : P₁.map U = P₂.map U) (n : Z → ℝ) :
    P₁ (classEvent U n) = P₂ (classEvent U n) := by
  have h1 : MeasurableSet (classEvent (id : (Lottery Z → ℝ) → Lottery Z → ℝ) n) :=
    measurableSet_classEvent measurable_id n
  have h2 : classEvent U n = U ⁻¹' classEvent id n := rfl
  rw [h2, ← Measure.map_apply hU h1, ← Measure.map_apply hU h1, h]

/-- A function of a measurable map with finitely many values is measurable. -/
theorem measurable_comp_of_finite {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSingletonClass β] {f : α → β} (hf : Measurable f)
    (h : (Set.range f).Finite) (g : β → γ) : Measurable fun a => g (f a) := by
  intro S _
  have h1 : (fun a => g (f a)) ⁻¹' S = ⋃ b ∈ Set.range f ∩ g ⁻¹' S, f ⁻¹' {b} := by
    ext a
    simp
  rw [h1]
  exact (h.inter_of_left _).measurableSet_biUnion fun b _ => hf (measurableSet_singleton b)

/-- The utility with a new scale `a n` that depends on the normalized utility `n`. -/
noncomputable def rescaledUtility (a : (Z → ℝ) → ℝ) (U : Ω → Lottery Z → ℝ) :
    Ω → Lottery Z → ℝ := fun ω => EU fun z =>
  a (normalState (bernoulliOf U ω)) * normalState (bernoulliOf U ω) z + 0

omit [MeasurableSpace Ω] in
theorem finite_range_normal (h : (Set.range U).Finite) :
    (Set.range fun ω => normalState (bernoulliOf U ω)).Finite := by
  refine (h.image fun V => normalState fun z => V (pointMass z)).subset ?_
  rintro _ ⟨ω, rfl⟩
  exact ⟨U ω, ⟨ω, rfl⟩, rfl⟩

omit [MeasurableSpace Ω] in
theorem finite_range_rescaled (h : (Set.range U).Finite) (a : (Z → ℝ) → ℝ) :
    (Set.range (rescaledUtility a U)).Finite := by
  refine ((finite_range_normal h).image fun n => EU fun z => a n * n z + 0).subset ?_
  rintro _ ⟨ω, rfl⟩
  exact ⟨_, ⟨ω, rfl⟩, rfl⟩

/-- Positive rescaling does not change the choices. -/
theorem REUTieRep.rescaled (h : REUTieRep P₂ U ρ) (hf : (Set.range U).Finite)
    {a : (Z → ℝ) → ℝ} (ha : ∀ n, 0 < a n) : REUTieRep P₂ (rescaledUtility a U) ρ := by
  have hcmp : ∀ᵐ ω ∂P₂, ∀ p q, rescaledUtility a U ω p < rescaledUtility a U ω q ↔
      U ω p < U ω q := by
    filter_upwards [ae_eq_EU h.eu, ae_spread_pos h.eu h.nonconst] with ω h1 h2 p q
    conv_rhs => rw [h1, EU_lt_iff_normal h2]
    rw [rescaledUtility, EU_affine, EU_affine, add_lt_add_iff_right, mul_lt_mul_iff_right₀ (ha _)]
  refine ⟨h.isProb, measurable_comp_of_finite (measurable_normal_bernoulli h.measurable)
    (finite_range_normal hf) fun n => EU fun z => a n * n z + 0,
    Filter.Eventually.of_forall fun ω => ⟨_, rfl⟩, ?_, fun A p hp => ?_, fun A p hp => ?_⟩
  · filter_upwards [hcmp, h.nonconst] with ω h1 ⟨p, q, h2⟩
    rcases lt_or_gt_of_ne h2 with h3 | h3
    · exact ⟨p, q, ((h1 p q).2 h3).ne⟩
    · exact ⟨p, q, ((h1 q p).2 h3).ne'⟩
  · refine le_trans (le_of_eq (measureReal_congr ?_)) (h.lower A p hp)
    filter_upwards [hcmp] with ω h1
    exact propext (forall₃_congr fun q _ _ => h1 q p)
  · refine (h.upper A p hp).trans (le_of_eq (measureReal_congr ?_))
    filter_upwards [hcmp] with ω h1
    exact propext (forall₂_congr fun q _ => not_lt.symm.trans ((not_congr (h1 p q).symm).trans
      not_lt))

theorem setIntegral_spread_pos (h : DLRRep P₁ U R) {n : Z → ℝ} (hn : P₁ (classEvent U n) ≠ 0) :
    0 < ∫ ω in classEvent U n, spread (bernoulliOf U ω) ∂P₁ := by
  have hm := measurableSet_classEvent h.measurable n
  refine lt_of_le_of_ne (integral_nonneg fun ω => spread_nonneg _) fun h0 => hn ?_
  have h1 := (setIntegral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun ω =>
    spread_nonneg (bernoulliOf U ω)) h.integrable_spread.integrableOn).1 h0.symm
  rw [Filter.EventuallyEq, ae_restrict_iff' hm] at h1
  refine measure_eq_zero_iff_ae_notMem.2 (h1.mono fun ω h2 h3 => ?_)
  exact h3.1.ne' (h2 h3)

open Classical in
/-- The scale that makes the belief correct: the expected scale of the utility under the belief, on
the event that the normalized utility is `n`, divided by the true probability of this event. -/
noncomputable def matchedScale (P₁ P₂ : Measure Ω) (U : Ω → Lottery Z → ℝ) (n : Z → ℝ) : ℝ :=
  if P₂ (classEvent U n) = 0 then 1
  else (∫ ω in classEvent U n, spread (bernoulliOf U ω) ∂P₁) / P₂.real (classEvent U n)

/-- The utility with the scale that makes the belief correct. -/
noncomputable def matchedUtility (P₁ P₂ : Measure Ω) (U : Ω → Lottery Z → ℝ) :
    Ω → Lottery Z → ℝ := rescaledUtility (matchedScale P₁ P₂ U) U

theorem matchedScale_pos (h : AhnSarverRep P₁ P₂ U R ρ) {n : Z → ℝ}
    (hn : P₂ (classEvent U n) ≠ 0 → P₁ (classEvent U n) ≠ 0) : 0 < matchedScale P₁ P₂ U n := by
  have := h.reu.isProb
  rw [matchedScale]
  split_ifs with h0
  · exact one_pos
  · exact div_pos (setIntegral_spread_pos h.dlr (hn h0))
      (ENNReal.toReal_pos h0 (measure_ne_top _ _))

/-- **The key step of Theorem 8.15**: if the agent considers exactly those nontrivial preferences
possible that do occur, then `matchedUtility` represents the pair with correct beliefs. -/
theorem AhnSarverRep.matched (h : AhnSarverRep P₁ P₂ U R ρ)
    (hs : ∀ n, P₁ (classEvent U n) ≠ 0 ↔ P₂ (classEvent U n) ≠ 0) :
    AhnSarverRep P₂ P₂ (matchedUtility P₁ P₂ U) R ρ := by
  have hP₂ := h.reu.isProb
  have hU := h.dlr.measurable
  have hpos : ∀ n, 0 < matchedScale P₁ P₂ U n := fun n => matchedScale_pos h (hs n).2
  have hfin := finite_range_normal h.finite
  have h' := h.reu.rescaled h.finite hpos
  -- the value of a menu under both representations
  let W : Finset (Z → ℝ) := hfin.toFinset
  have hW : ∀ ω, normalState (bernoulliOf U ω) ∈ W := fun ω => hfin.mem_toFinset.2 ⟨ω, rfl⟩
  have h0 : ∀ᵐ ω ∂P₂, spread (bernoulliOf U ω) = 0 → (1 : ℝ) = 0 := by
    filter_upwards [ae_spread_pos h.reu.eu h.reu.nonconst] with ω h1 h2
    exact absurd h2 h1.ne'
  have hval : ∀ A ω, menuMax (matchedUtility P₁ P₂ U ω) A = 1 * (fun n =>
      matchedScale P₁ P₂ U n * menuMax (EU n) A) (normalState (bernoulliOf U ω)) := by
    intro A ω
    rw [one_mul, matchedUtility, rescaledUtility, menuMax_affine _ (hpos _).le, add_zero]
  have hint : ∀ A : LotteryMenu Z,
      Integrable (fun ω => menuMax (matchedUtility P₁ P₂ U ω) A) P₂ := fun A => by
    simp only [hval]
    exact integrable_states hU (Filter.Eventually.of_forall fun ω _ => hW ω)
      (integrable_const 1) h0 fun n => matchedScale P₁ P₂ U n * menuMax (EU n) A
  have hV : ∀ A : LotteryMenu Z, ∫ ω, menuMax (matchedUtility P₁ P₂ U ω) A ∂P₂ =
      ∫ ω, menuMax (U ω) A ∂P₁ - ∫ ω, EU (bernoulliOf U ω) (uniformLottery Z) ∂P₁ := by
    intro A
    have h1 : ∫ ω, menuMax (U ω) A ∂P₁ = ∫ ω, (spread (bernoulliOf U ω) *
        (fun n => menuMax (EU n) A) (normalState (bernoulliOf U ω)) +
          EU (bernoulliOf U ω) (uniformLottery Z)) ∂P₁ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_eq_EU h.dlr.eu] with ω h1
      conv_lhs => rw [h1]
      exact menuMax_decomp _ A
    have h2 := integrable_states hU (Filter.Eventually.of_forall fun ω _ => hW ω)
      h.dlr.integrable_spread (Filter.Eventually.of_forall fun _ h => h) fun n => menuMax (EU n) A
    have h3 := integral_states hU (Filter.Eventually.of_forall fun ω _ => hW ω)
      h.dlr.integrable_spread (Filter.Eventually.of_forall fun _ h => h) fun n => menuMax (EU n) A
    have h4 := integral_states hU (Filter.Eventually.of_forall fun ω _ => hW ω)
      (integrable_const 1) h0 fun n => matchedScale P₁ P₂ U n * menuMax (EU n) A
    rw [h1, integral_add h2 (h.dlr.integrable_EU _), add_sub_cancel_right, h3]
    simp only [hval]
    rw [h4]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [setIntegral_const, smul_eq_mul, mul_one, ← mul_assoc]
    congr 1
    rw [matchedScale]
    split_ifs with h2
    · have h3 : P₁ (classEvent U n) = 0 := by
        by_contra h3
        exact (hs n).1 h3 h2
      rw [measureReal_def, h2, ENNReal.toReal_zero, zero_mul, Measure.restrict_eq_zero.2 h3,
        integral_zero_measure]
    · exact mul_div_cancel₀ _ (ENNReal.toReal_pos h2 (measure_ne_top _ _)).ne'
  refine ⟨⟨hP₂, h'.measurable, h'.eu, hint, fun A B => ?_⟩, h', finite_range_rescaled h.finite _⟩
  rw [hV, hV, h.dlr.represents, sub_le_sub_iff_right]

/-- **Theorem 8.15, necessity** (Strzalecki, p. 118; Ahn and Sarver, 2013): Rational Expectations
implies Sophistication. -/
theorem theorem_8_15_necessity (h : HasRationalExpectations.{u, w} R ρ) : Sophistication R ρ := by
  obtain ⟨Ω, _, P₁, P₂, U, h1, h2⟩ := h
  exact (sophistication_iff h1).2 fun n => by rw [classProb_of_map_eq h1.dlr.measurable h2 n]

/-- **Theorem 8.15** (Strzalecki, p. 118; Ahn and Sarver, 2013): an Ahn-Sarver pair has Rational
Expectations if and only if it satisfies Sophistication. -/
theorem theorem_8_15 (h : IsAhnSarverPair.{u, v} R ρ) :
    HasRationalExpectations.{u, v} R ρ ↔ Sophistication R ρ := by
  refine ⟨theorem_8_15_necessity, fun hs => ?_⟩
  obtain ⟨Ω, _, P₁, P₂, U, h1⟩ := h
  exact ⟨Ω, _, P₂, P₂, _, h1.matched ((sophistication_iff h1).1 hs), rfl⟩

/-! ### Examples -/

omit [Nonempty Z] in
/-- Ahn-Sarver pairs with a finite state space: nonconstant Bernoulli utilities `v s` and arbitrary
probabilities `c₁` and `c₂`. Ties are broken uniformly. -/
theorem exists_ahnSarverRep [Nonempty Z] {S : Type v} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (v : S → Z → ℝ) (hv : ∀ s, ∃ x y, v s x ≠ v s y) {c₁ c₂ : S → ℝ}
    (h₁ : ∀ s, 0 ≤ c₁ s) (h₁' : ∑ s, c₁ s = 1) (h₂ : ∀ s, 0 ≤ c₂ s) (h₂' : ∑ s, c₂ s = 1) :
    ∃ (R : LotteryMenu Z → LotteryMenu Z → Prop) (ρ : SCF (Lottery Z)),
      AhnSarverRep (finMeasure c₁) (finMeasure c₂) (fun s => EU (v s)) R ρ := by
  have := isProbabilityMeasure_finMeasure h₁ h₁'
  have := isProbabilityMeasure_finMeasure h₂ h₂'
  have h3 := dlrRep_finite (finMeasure c₁) v
  obtain ⟨ρ, hρ⟩ := claim_1_6_uniform_well_defined (finMeasure c₂) h3.measurable
  refine ⟨_, ρ, h3, reuTieRep_of_uniform hρ (Filter.Eventually.of_forall fun s => ⟨_, rfl⟩)
    (Filter.Eventually.of_forall fun s => ?_), Set.finite_range _⟩
  obtain ⟨x, y, hxy⟩ := hv s
  exact ⟨pointMass x, pointMass y, by rwa [EU_pointMass, EU_pointMass]⟩

theorem finMeasure_ne_zero_iff {S : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {c : S → ℝ} (T : Set S) :
    finMeasure c T ≠ 0 ↔ ∃ s ∈ T, 0 < c s := by
  classical
  rw [finMeasure_apply, Ne, Finset.sum_eq_zero_iff]
  push Not
  simp [ENNReal.ofReal_eq_zero]

/-- The utility over two prizes in which prize `s` is the better one. -/
def twoPrizes (s : Bool) : Bool → ℝ := fun z => if z = s then 1 else 0

theorem classEvent_twoPrizes (s : Bool) :
    classEvent (fun s => EU (twoPrizes s)) (normalState (twoPrizes s)) = {s} := by
  have h0 : ∀ s, 0 < spread (twoPrizes s) := fun s =>
    spread_pos_iff.2 ⟨s, !s, by cases s <;> simp [twoPrizes]⟩
  have hb : ∀ s, bernoulliOf (fun s => EU (twoPrizes s)) s = twoPrizes s := fun s => by
    funext z
    exact EU_pointMass _ z
  ext t
  change (0 < spread (bernoulliOf _ t) ∧ normalState (bernoulliOf _ t) = _) ↔ t = s
  rw [hb, and_iff_right (h0 t)]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  obtain ⟨c, hc, d, h1⟩ := prefOf_eq_iff_affine.1 (prefOf_eq_iff.2 (Or.inr ⟨h0 t, h0 s, h⟩))
  have h2 := h1 true
  have h3 := h1 false
  cases s <;> cases t <;> simp only [twoPrizes] at h2 h3 ⊢ <;> norm_num at h2 h3 <;> linarith

/-- **Theorem 8.15 fails for a given representation** (Strzalecki, pp. 117-118). If Definition 8.13
is read as a property of the representation at hand, Sophistication does not imply Rational
Expectations: with two prizes, the utilities `(1, 0)` and `(0, 1)`, the belief `(1 / 3, 2 / 3)` and
the true probabilities `(1 / 2, 1 / 2)`, Sophistication holds, but the distributions of the utility
are different. The pair has Rational Expectations with another representation. -/
theorem theorem_8_15_printed_false : ∃ (P₁ P₂ : Measure Bool) (U : Bool → Lottery Bool → ℝ)
    (R : LotteryMenu Bool → LotteryMenu Bool → Prop) (ρ : SCF (Lottery Bool)),
      AhnSarverRep P₁ P₂ U R ρ ∧ Sophistication R ρ ∧ P₁.map U ≠ P₂.map U ∧
        HasRationalExpectations.{0, 0} R ρ := by
  let c₁ : Bool → ℝ := fun s => if s then 1 / 3 else 2 / 3
  have hc₁ : ∀ s, 0 < c₁ s := fun s => by cases s <;> norm_num [c₁]
  obtain ⟨R, ρ, h⟩ := exists_ahnSarverRep twoPrizes
    (fun s => ⟨s, !s, by cases s <;> simp [twoPrizes]⟩) (c₁ := c₁) (c₂ := fun _ => 1 / 2)
    (fun s => (hc₁ s).le) (by norm_num [c₁]) (fun _ => by norm_num) (by norm_num)
  have hs : Sophistication R ρ := (sophistication_iff h).2 fun n => by
    rw [finMeasure_ne_zero_iff, finMeasure_ne_zero_iff]
    exact exists_congr fun s => and_congr_right fun _ => ⟨fun _ => by norm_num, fun _ => hc₁ s⟩
  refine ⟨_, _, _, R, ρ, h, hs, fun he => ?_, (theorem_8_15 ⟨_, _, _, _, _, h⟩).2 hs⟩
  have h1 := classProb_of_map_eq h.dlr.measurable he (normalState (twoPrizes true))
  rw [classEvent_twoPrizes, finMeasure_singleton, finMeasure_singleton,
    ENNReal.ofReal_eq_ofReal_iff (hc₁ _).le (by norm_num)] at h1
  norm_num [c₁] at h1

/-- **Each direction of Sophistication can fail alone** (Strzalecki, p. 118): an agent who does not
foresee the second utility satisfies only the first direction, and an agent who imagines a second
utility that never occurs satisfies only the second direction. -/
theorem claim_8_3_one_direction :
    (∃ (R : LotteryMenu Bool → LotteryMenu Bool → Prop) (ρ : SCF (Lottery Bool)),
      IsAhnSarverPair.{0, 0} R ρ ∧ SophisticationOnlyIf R ρ ∧ ¬ SophisticationIf R ρ) ∧
    ∃ (R : LotteryMenu Bool → LotteryMenu Bool → Prop) (ρ : SCF (Lottery Bool)),
      IsAhnSarverPair.{0, 0} R ρ ∧ SophisticationIf R ρ ∧ ¬ SophisticationOnlyIf R ρ := by
  let c : Bool → ℝ := fun s => if s then 1 else 0
  have hc : ∀ s, 0 ≤ c s := fun s => by cases s <;> norm_num [c]
  have hc' : ∑ s, c s = 1 := by norm_num [c]
  have hv : ∀ s : Bool, ∃ x y, twoPrizes s x ≠ twoPrizes s y := fun s =>
    ⟨s, !s, by cases s <;> simp [twoPrizes]⟩
  have hd : ∀ _s : Bool, (0 : ℝ) ≤ 1 / 2 := fun _ => by norm_num
  have hno : ¬ finMeasure c (classEvent (fun s => EU (twoPrizes s))
      (normalState (twoPrizes false))) ≠ 0 := by
    rw [classEvent_twoPrizes, finMeasure_ne_zero_iff]
    simp [c]
  have hyes : finMeasure (fun _ : Bool => (1 : ℝ) / 2) (classEvent (fun s => EU (twoPrizes s))
      (normalState (twoPrizes false))) ≠ 0 := by
    rw [classEvent_twoPrizes, finMeasure_ne_zero_iff]
    exact ⟨false, rfl, by norm_num⟩
  constructor
  · obtain ⟨R, ρ, h⟩ := exists_ahnSarverRep twoPrizes hv hc hc' hd (by norm_num)
    refine ⟨R, ρ, ⟨_, _, _, _, _, h⟩, (claim_8_3_unforeseen h).2 fun n hn => ?_, fun h1 =>
      hno ((claim_8_3_unused h).1 h1 _ hyes)⟩
    rw [finMeasure_ne_zero_iff] at hn ⊢
    obtain ⟨s, hs, -⟩ := hn
    exact ⟨s, hs, by norm_num⟩
  · obtain ⟨R, ρ, h⟩ := exists_ahnSarverRep twoPrizes hv hd (by norm_num) hc hc'
    refine ⟨R, ρ, ⟨_, _, _, _, _, h⟩, (claim_8_3_unused h).2 fun n hn => ?_, fun h1 =>
      hno ((claim_8_3_unforeseen h).1 h1 _ hyes)⟩
    rw [finMeasure_ne_zero_iff] at hn ⊢
    obtain ⟨s, hs, -⟩ := hn
    exact ⟨s, hs, by norm_num⟩

end Strzalecki.MenusExpectations
