/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobustDesign.FiniteTypes
import Mathlib.Tactic.FieldSimp

/-!
# Common prior type spaces

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.3.3 (pp. 173-176) and the
remarks on common priors in Section 10.4 (p. 177).

* `proposition_10_1`: conditional on the belief types of all agents, the payoff types are
  independent. The proof shows more (`types_independent`): the *types* are independent conditional
  on the belief types, and full support is not needed, only that the vector of belief types has
  positive probability.
* `equation_10_6`: the first step of the book's proof, for every agent.
* `equation_10_8`: the conditional distribution of `θ₋ᵢ` given the type `τᵢ` depends only on the
  belief type of `τᵢ`. The book writes the condition with the vector `τ` in place of `τ₁`; with this
  condition the claim is false (`equation_10_8_printed_false`).
* `claim_10_3_independent`, `claim_10_3_one_belief`: independent types are the case of one belief
  type per agent (p. 175).
* `claim_10_3_deterministic`, `claim_10_3_different`: under the Crémer-McLean condition the payoff
  types are deterministic conditional on the belief types, and different for different belief types
  if types are identical to payoff types (pp. 175-176).
* `claim_10_4_no_common_prior`: the space of finite types has no common prior (p. 177), not even an
  improper one, if there are two agents and one of them has two payoff types.
* `commonKnowledgeSpace`: a common prior type space with a large variety of certainties (p. 177).
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

variable {ι : Type*} {Θ T : ι → Type*}

/-! ## Conditional probabilities -/

/-- The conditional probability of the event `E` given the event `F`. -/
noncomputable def condProb {X : Type*} (μ : Lottery X) (E F : Set X) : ℝ :=
  prob μ (E ∩ F) / prob μ F

/-- The probability of an event as a sum over a finite set. -/
theorem prob_eq_sum {X : Type*} [Fintype X] (μ : Lottery X) (E : Set X) [DecidablePred (· ∈ E)] :
    prob μ E = ∑ x with x ∈ E, μ.weights x := by
  rw [prob, expect_eq_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ E <;> simp [h]

theorem prob_singleton {X : Type*} (μ : Lottery X) (x : X) : prob μ {x} = μ.weights x := by
  classical
  rw [← expect_single μ x]
  exact expect_congr fun y _ => by by_cases h : y = x <;> simp [h]

theorem prob_univ {X : Type*} (μ : Lottery X) : prob μ Set.univ = 1 :=
  prob_eq_one_iff.2 fun _ _ => trivial

theorem prob_congr {X : Type*} {μ : Lottery X} {E F : Set X}
    (h : ∀ x ∈ μ.weights.support, x ∈ E ↔ x ∈ F) : prob μ E = prob μ F :=
  expect_congr fun x hx => by
    by_cases hE : x ∈ E
    · simp [hE, (h x hx).1 hE]
    · have hF : x ∉ F := fun hF => hE ((h x hx).2 hF)
      simp [hE, hF]

/-- Conditional on one point of positive probability an event has probability one or zero. -/
theorem condProb_singleton {X : Type*} {μ : Lottery X} {x : X} (hx : 0 < μ.weights x) (E : Set X)
    [Decidable (x ∈ E)] : condProb μ E {x} = if x ∈ E then 1 else 0 := by
  unfold condProb
  split_ifs with h
  · rw [Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.2 h), prob_singleton,
      div_self hx.ne']
  · rw [Set.inter_singleton_eq_empty.2 h]
    simp [prob]

/-- The uniform distribution on a nonempty finite set. -/
noncomputable def uniform (X : Type*) [Fintype X] [Nonempty X] : Lottery X :=
  lotteryOf (fun _ => (Fintype.card X : ℝ)⁻¹) (fun _ => by positivity) (by simp)

namespace TypeSpace

variable {𝒯 : TypeSpace Θ T} {μ : Lottery ((i : ι) → T i)}

/-- The probability of a type vector is the probability of the type of `i` times the probability
which this type attaches to the types of the others. -/
theorem IsCommonPrior.weights_eq (h : 𝒯.IsCommonPrior μ) (i : ι) (τ : (i : ι) → T i) :
    μ.weights τ = marginal μ i (τ i) * (𝒯.belief i (τ i)).weights (others i τ) := by
  rw [h.2, mul_div_cancel₀ _ (h.1 i _).ne']

/-- The event that the belief types are `b`. -/
def beliefEvent (𝒯 : TypeSpace Θ T) (b : (i : ι) → Lottery (Others T i)) : Set ((i : ι) → T i) :=
  {τ | ∀ i, 𝒯.belief i (τ i) = b i}

/-- The event that the payoff types are `θ`. -/
def payoffEvent (𝒯 : TypeSpace Θ T) (θ : (i : ι) → Θ i) : Set ((i : ι) → T i) :=
  {τ | 𝒯.payoffTypes τ = θ}

/-- The event that the payoff type of agent `i` is `x`. -/
def payoffEventAt (𝒯 : TypeSpace Θ T) (i : ι) (x : Θ i) : Set ((i : ι) → T i) :=
  {τ | 𝒯.payoffType i (τ i) = x}

/-- The event that the payoff types of the agents other than `i` are `η`. -/
def payoffEventOthers (𝒯 : TypeSpace Θ T) (i : ι) (η : Others Θ i) : Set ((i : ι) → T i) :=
  {τ | 𝒯.payoffTypesOthers i (others i τ) = η}

/-! ## Proposition 10.1 -/

/-- Replacing the type of one agent by a type with the same belief changes the prior probability in
proportion to the probabilities of the two types. -/
theorem IsCommonPrior.update_eq [DecidableEq ι] (h : 𝒯.IsCommonPrior μ) (τ : (i : ι) → T i)
    {i : ι} {x : T i} (hx : 𝒯.belief i x = 𝒯.belief i (τ i)) :
    μ.weights (Function.update τ i x) * marginal μ i (τ i) = μ.weights τ * marginal μ i x := by
  rw [h.weights_eq i τ, h.weights_eq i (Function.update τ i x), Function.update_self,
    others_update, hx]
  ring

variable [Fintype ι]

/-- For two type vectors with the same belief types the prior probabilities are in proportion to the
products of the probabilities of the types. -/
theorem IsCommonPrior.product_form (h : 𝒯.IsCommonPrior μ) {σ τ : (i : ι) → T i}
    (hb : ∀ i, 𝒯.belief i (τ i) = 𝒯.belief i (σ i)) :
    μ.weights τ * ∏ i, marginal μ i (σ i) = μ.weights σ * ∏ i, marginal μ i (τ i) := by
  classical
  have key : ∀ s : Finset ι, μ.weights (s.piecewise τ σ) * ∏ i ∈ s, marginal μ i (σ i) =
      μ.weights σ * ∏ i ∈ s, marginal μ i (τ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      have h1 : s.piecewise τ σ j = σ j := by simp [hj]
      have h2 := h.update_eq (s.piecewise τ σ) (i := j) (x := τ j) (by rw [h1, hb])
      rw [h1] at h2
      rw [Finset.piecewise_insert, Finset.prod_insert hj, Finset.prod_insert hj, ← mul_assoc, h2]
      linear_combination marginal μ j (τ j) * ih
  simpa using key Finset.univ

/-- **Proposition 10.1**, the stronger statement which the proof gives. Conditional on belief types
`b` of positive probability the *types* of the agents are independent: the conditional probability
of `∏ᵢ Aᵢ` is the product of the conditional probabilities of the sets `Aᵢ`. -/
theorem types_independent [∀ i, Finite (T i)] (h : 𝒯.IsCommonPrior μ)
    {b : (i : ι) → Lottery (Others T i)} (hb : 0 < prob μ (𝒯.beliefEvent b))
    (A : (i : ι) → Set (T i)) :
    condProb μ {τ | ∀ i, τ i ∈ A i} (𝒯.beliefEvent b) =
      ∏ i, condProb μ {τ | τ i ∈ A i} (𝒯.beliefEvent b) := by
  classical
  have := fun i => Fintype.ofFinite (T i)
  obtain ⟨σ, hσ, hσb⟩ := prob_pos_iff.1 hb
  set m : (i : ι) → T i → ℝ := fun i => marginal μ i with hm
  have hmpos : 0 < ∏ i, m i (σ i) := Finset.prod_pos fun i _ => h.1 i _
  set c := μ.weights σ / ∏ i, m i (σ i) with hc
  -- the prior is a product on the event `b`
  have hprod : ∀ τ ∈ 𝒯.beliefEvent b, μ.weights τ = c * ∏ i, m i (τ i) := by
    intro τ hτ
    have := h.product_form (σ := σ) (τ := τ) fun i => (hτ i).trans (hσb i).symm
    rw [hc, div_mul_eq_mul_div, eq_div_iff hmpos.ne']
    exact this
  let Q : ((i : ι) → Set (T i)) → ι → ℝ :=
    fun B i => ∑ x with x ∈ B i ∧ 𝒯.belief i x = b i, m i x
  have hsum : ∀ B : (i : ι) → Set (T i),
      prob μ ({τ | ∀ i, τ i ∈ B i} ∩ 𝒯.beliefEvent b) = c * ∏ i, Q B i := by
    intro B
    rw [prob_eq_sum, Finset.prod_univ_sum, Finset.mul_sum]
    refine Finset.sum_congr ?_ fun τ hτ => hprod τ fun i => ?_
    · ext τ
      simp [beliefEvent, Fintype.mem_piFinset, forall_and]
    · exact (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hτ i)).2.2
  have huniv : prob μ (𝒯.beliefEvent b) = c * ∏ i, Q (fun _ => Set.univ) i := by
    rw [← hsum]
    congr 1
    ext τ
    simp
  have hQ : c * ∏ i, Q (fun _ => Set.univ) i ≠ 0 := huniv ▸ hb.ne'
  have hc0 : c ≠ 0 := left_ne_zero_of_mul hQ
  have hQ0 : ∀ i, Q (fun _ => Set.univ) i ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hQ) i (Finset.mem_univ i)
  have hone : ∀ i, condProb μ {τ | τ i ∈ A i} (𝒯.beliefEvent b) =
      Q A i / Q (fun _ => Set.univ) i := by
    intro i
    have h1 : ({τ | τ i ∈ A i} : Set ((i : ι) → T i)) =
        {τ | ∀ j, τ j ∈ Function.update (fun _ => Set.univ) i (A i) j} := by
      ext τ
      constructor
      · intro hτ j
        by_cases hj : j = i
        · subst hj; simpa using hτ
        · simp [Function.update_of_ne hj]
      · intro hτ
        simpa using hτ i
    have h2 : ∏ j, Q (Function.update (fun _ => Set.univ) i (A i)) j =
        Q A i * ∏ j ∈ Finset.univ.erase i, Q (fun _ => Set.univ) j := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      congr 1
      · simp [Q]
      · refine Finset.prod_congr rfl fun j hj => ?_
        simp [Q, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have h3 : ∏ j ∈ Finset.univ.erase i, Q (fun _ => Set.univ) j ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => hQ0 j
    rw [condProb, h1, hsum, huniv, h2, ← Finset.mul_prod_erase _ (Q fun _ => Set.univ)
      (Finset.mem_univ i)]
    have := hQ0 i
    field_simp
  rw [condProb, hsum, huniv, mul_div_mul_left _ _ hc0, ← Finset.prod_div_distrib]
  exact (Finset.prod_congr rfl fun i _ => hone i).symm

/-- Proposition 10.1 without the assumption of full support: the vector `b` of belief types only
needs to have positive probability. -/
theorem proposition_10_1_general [∀ i, Finite (T i)] (h : 𝒯.IsCommonPrior μ)
    {b : (i : ι) → Lottery (Others T i)} (hb : 0 < prob μ (𝒯.beliefEvent b))
    (θ : (i : ι) → Θ i) :
    condProb μ (𝒯.payoffEvent θ) (𝒯.beliefEvent b) =
      ∏ i, condProb μ (𝒯.payoffEventAt i (θ i)) (𝒯.beliefEvent b) := by
  have h1 := types_independent h hb fun i => {x | 𝒯.payoffType i x = θ i}
  have h2 : 𝒯.payoffEvent θ = {τ | ∀ i, τ i ∈ {x | 𝒯.payoffType i x = θ i}} :=
    Set.ext fun τ => funext_iff
  rw [h2]
  exact h1

omit [Fintype ι] in
/-- If the prior has full support, every vector of belief types has positive probability. -/
theorem beliefEvent_pos (hfull : ∀ τ, 0 < μ.weights τ) {b : (i : ι) → Lottery (Others T i)}
    (hb : ∀ i, b i ∈ Set.range (𝒯.belief i)) : 0 < prob μ (𝒯.beliefEvent b) := by
  choose τ hτ using hb
  exact prob_pos_iff.2 ⟨τ, weights_pos_iff.1 (hfull τ), hτ⟩

/-- **Proposition 10.1** (Börgers, p. 174). Let the type space be finite, with beliefs derived from
a common prior `μ` with full support. Then for every vector `b` of belief types the payoff types are
independent conditional on `b`: `μ(θ | b) = ∏ᵢ μ(θᵢ | b)`. -/
theorem proposition_10_1 [∀ i, Finite (T i)] (h : 𝒯.IsCommonPrior μ)
    (hfull : ∀ τ, 0 < μ.weights τ) {b : (i : ι) → Lottery (Others T i)}
    (hb : ∀ i, b i ∈ Set.range (𝒯.belief i)) (θ : (i : ι) → Θ i) :
    condProb μ (𝒯.payoffEvent θ) (𝒯.beliefEvent b) =
      ∏ i, condProb μ (𝒯.payoffEventAt i (θ i)) (𝒯.beliefEvent b) :=
  proposition_10_1_general h (beliefEvent_pos hfull hb) θ

omit [Fintype ι] in
/-- **Display (10.6)** (Börgers, p. 174), for every agent `i`: conditional on the belief types the
payoff type of `i` is independent of the payoff types of the others. -/
theorem equation_10_6 [Finite ι] [∀ i, Finite (T i)] (h : 𝒯.IsCommonPrior μ)
    {b : (i : ι) → Lottery (Others T i)} (hb : 0 < prob μ (𝒯.beliefEvent b)) (i : ι)
    (θ : (i : ι) → Θ i) :
    condProb μ (𝒯.payoffEvent θ) (𝒯.beliefEvent b) =
      condProb μ (𝒯.payoffEventAt i (θ i)) (𝒯.beliefEvent b) *
        condProb μ (𝒯.payoffEventOthers i (others i θ)) (𝒯.beliefEvent b) := by
  classical
  have := Fintype.ofFinite ι
  let A : (j : ι) → Set (T j) := fun j => {x | j ≠ i → 𝒯.payoffType j x = θ j}
  have h1 := types_independent h hb A
  have h2 : 𝒯.payoffEventOthers i (others i θ) = {τ | ∀ j, τ j ∈ A j} := by
    ext τ
    exact ⟨fun hτ j hj => congrFun hτ ⟨j, hj⟩, fun hτ => funext fun j => hτ j j.2⟩
  have h3 : condProb μ {τ | τ i ∈ A i} (𝒯.beliefEvent b) = 1 := by
    have : ({τ | τ i ∈ A i} : Set ((i : ι) → T i)) = Set.univ :=
      Set.eq_univ_of_forall fun τ hi => absurd rfl hi
    rw [condProb, this, Set.univ_inter, div_self hb.ne']
  rw [proposition_10_1_general h hb, h2, h1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => condProb μ {τ | τ j ∈ A j} _)
      (Finset.mem_univ i), h3, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have h4 : 𝒯.payoffEventAt j (θ j) = {τ | τ j ∈ A j} :=
    Set.ext fun τ => ⟨fun hτ _ => hτ, fun hτ => hτ (Finset.ne_of_mem_erase hj)⟩
  rw [h4]

omit [Fintype ι] in
/-- The conditional distribution of the types of the others given the type `x` of agent `i` is the
belief of `x`, as Definition 10.4 says, for all events. -/
theorem IsCommonPrior.condProb_type (h : 𝒯.IsCommonPrior μ) (i : ι) (x : T i)
    (E : Set (Others T i)) :
    condProb μ {τ | others i τ ∈ E} {τ | τ i = x} = prob (𝒯.belief i x) E := by
  classical
  have h1 : prob μ ({τ | others i τ ∈ E} ∩ {τ | τ i = x}) =
      marginal μ i x * prob (𝒯.belief i x) E := by
    unfold prob
    rw [← expect_const_mul, expect_eq_support]
    set S := μ.weights.support ∪
      (𝒯.belief i x).weights.support.image (combine i x) with hS
    rw [← expect_eq_support, expect_eq_sum_of_subset _ _ (Finset.subset_union_left :
      μ.weights.support ⊆ S), expect_eq_support]
    symm
    refine Finset.sum_of_injOn (combine i x) ?_ ?_ ?_ ?_
    · intro η _ η' _ hh
      simpa using congrArg (others i) hh
    · intro η hη
      exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hη))
    · intro τ _ hτ
      by_cases hx : τ i = x
      · subst hx
        have h0 : (𝒯.belief i (τ i)).weights (others i τ) = 0 := by
          by_contra hne
          exact hτ ⟨others i τ, Finset.mem_coe.2 (Finsupp.mem_support_iff.2 hne),
            combine_self i τ⟩
        rw [h.weights_eq i τ, h0]
        simp
      · simp [hx]
    · intro η _
      have h2 := h.weights_eq i (combine i x η)
      rw [combine_same, others_combine] at h2
      rw [h2]
      by_cases hη : η ∈ E <;> simp [hη]
      ring
  rw [condProb, h1]
  exact mul_div_cancel_left₀ _ (h.1 i x).ne'

omit [Fintype ι] in
/-- **Display (10.8)** (Börgers, p. 175), corrected: two types of agent `i` with the same belief
type give the same conditional distribution of the payoff types of the others. -/
theorem equation_10_8 (h : 𝒯.IsCommonPrior μ) {i : ι} {x x' : T i}
    (hx : 𝒯.belief i x = 𝒯.belief i x') (η : Others Θ i) :
    condProb μ (𝒯.payoffEventOthers i η) {τ | τ i = x} =
      condProb μ (𝒯.payoffEventOthers i η) {τ | τ i = x'} := by
  have h1 := h.condProb_type i x {ζ | 𝒯.payoffTypesOthers i ζ = η}
  have h2 := h.condProb_type i x' {ζ | 𝒯.payoffTypesOthers i ζ = η}
  rw [hx] at h1
  exact h1.trans h2.symm

/-! ## Independent types -/

/-- The type space in which types are payoff types, drawn independently from the lotteries `m i`
(the model of most earlier chapters of the book). -/
noncomputable def independentSpace [DecidableEq ι] (m : (i : ι) → Lottery (Θ i)) :
    TypeSpace Θ Θ where
  nonempty i := (m i).nonempty
  payoffType _ x := x
  belief i _ := independent (others i m)

/-- The probability of the type `x` when types are drawn independently. -/
theorem marginal_independent [DecidableEq ι] (m : (i : ι) → Lottery (T i)) (i : ι) (x : T i) :
    marginal (independent m) i x = (m i).weights x := by
  classical
  unfold marginal prob
  rw [← combine_self i m, expect_independent_combine, combine_same, ← expect_single (m i) x]
  refine congrArg _ (funext fun y => ?_)
  by_cases h : y = x <;> simp [h]

theorem independent_weights_eq [DecidableEq ι] (m : (i : ι) → Lottery (T i)) (i : ι)
    (τ : (i : ι) → T i) : (independent m).weights τ =
      (m i).weights (τ i) * (independent (others i m)).weights (others i τ) := by
  rw [independent_weights, Fintype.prod_eq_mul_prod_subtype_ne _ i]; rfl

/-- If the types are drawn independently, with positive probabilities, then beliefs come from this
common prior exactly if the belief of every type of `i` is the distribution of the types of the
others. So every agent has only one belief type (Börgers, p. 175). -/
theorem claim_10_3_independent [DecidableEq ι] {m : (i : ι) → Lottery (T i)}
    (hm : ∀ i x, 0 < (m i).weights x) :
    𝒯.IsCommonPrior (independent m) ↔ ∀ i x, 𝒯.belief i x = independent (others i m) := by
  constructor
  · intro h i x
    refine Convexity.StdSimplex.ext (Finsupp.ext fun η => ?_)
    have h1 := h.weights_eq i (combine i x η)
    rw [independent_weights_eq m i, marginal_independent, combine_same, others_combine] at h1
    exact (mul_left_cancel₀ (hm i x).ne' h1).symm
  · intro h
    refine ⟨fun i x => (marginal_independent m i x).symm ▸ hm i x, fun i τ => ?_⟩
    rw [h, marginal_independent, independent_weights_eq m i,
      mul_div_cancel_left₀ _ (hm i _).ne']

theorem independentSpace_isCommonPrior [DecidableEq ι] {m : (i : ι) → Lottery (Θ i)}
    (hm : ∀ i x, 0 < (m i).weights x) : (independentSpace m).IsCommonPrior (independent m) :=
  (claim_10_3_independent hm).2 fun _ _ => rfl

/-- Conversely, if every agent has only one belief type, then the types are independent under the
common prior (Börgers, p. 175; a case of Proposition 10.1). -/
theorem claim_10_3_one_belief [∀ i, Finite (T i)] (h : 𝒯.IsCommonPrior μ)
    (hb : ∀ i x y, 𝒯.belief i x = 𝒯.belief i y) (τ : (i : ι) → T i) :
    μ.weights τ = ∏ i, marginal μ i (τ i) := by
  have huniv : 𝒯.beliefEvent (fun i => 𝒯.belief i (τ i)) = Set.univ :=
    Set.eq_univ_of_forall fun σ i => hb i _ _
  have h1 := types_independent (b := fun i => 𝒯.belief i (τ i)) h
    (by rw [huniv, prob_univ]; exact one_pos) fun i => {τ i}
  rw [huniv] at h1
  simp only [condProb, Set.inter_univ, prob_univ, div_one, Set.mem_singleton_iff] at h1
  rw [← prob_singleton]
  refine Eq.trans (congrArg (prob μ) (Set.ext fun σ => ?_)) h1
  exact funext_iff

/-! ## The conditions of Crémer and McLean -/

omit [Fintype ι] in
/-- The Crémer-McLean condition (Definition 6.7, p. 120): the belief of no type is a convex
combination of the beliefs of the other types of the same agent. -/
def CremerMcLean (𝒯 : TypeSpace Θ T) : Prop :=
  ∀ i x, ¬ ∃ w : Lottery (T i), x ∉ w.weights.support ∧ 𝒯.belief i x = bind w (𝒯.belief i)

omit [Fintype ι] in
/-- Condition (i) of Proposition 10.6 (p. 183): in the set of the beliefs which agent `i` may hold
no element is a convex combination of the other elements. -/
def BeliefsConvexlyIndependent (𝒯 : TypeSpace Θ T) : Prop :=
  ∀ i x, ¬ ∃ w : Lottery (T i), (∀ y ∈ w.weights.support, 𝒯.belief i y ≠ 𝒯.belief i x) ∧
    𝒯.belief i x = bind w (𝒯.belief i)

omit [Fintype ι] in
/-- Under the Crémer-McLean condition no two types of an agent have the same belief (Börgers,
pp. 183-184). -/
theorem CremerMcLean.injective (h : 𝒯.CremerMcLean) (i : ι) :
    Function.Injective (𝒯.belief i) := by
  intro x y hxy
  by_contra hne
  exact h i x ⟨dirac y, fun hx => hne (mem_support_dirac.1 hx), by rw [dirac_bind, hxy]⟩

omit [Fintype ι] in
/-- The Crémer-McLean condition is condition (i) of Proposition 10.6 together with the requirement
that no two types have the same belief (Börgers, pp. 183-184). -/
theorem claim_10_7_cremer_mclean_iff : 𝒯.CremerMcLean ↔
    𝒯.BeliefsConvexlyIndependent ∧ ∀ i, Function.Injective (𝒯.belief i) := by
  constructor
  · refine fun h => ⟨fun i x hw => ?_, h.injective⟩
    obtain ⟨w, hw, hb⟩ := hw
    exact h i x ⟨w, fun hx => hw x hx rfl, hb⟩
  · rintro ⟨h, hinj⟩ i x ⟨w, hw, hb⟩
    exact h i x ⟨w, fun y hy hyx => hw (hinj i hyx ▸ hy), hb⟩

omit [Fintype ι] in
/-- If no two types have the same belief, in particular under the Crémer-McLean condition, the
payoff types are deterministic conditional on the belief types (Börgers, pp. 175-176). -/
theorem claim_10_3_deterministic (hinj : ∀ i, Function.Injective (𝒯.belief i))
    (τ : (i : ι) → T i) (hτ : 0 < μ.weights τ) :
    condProb μ (𝒯.payoffEvent (𝒯.payoffTypes τ)) (𝒯.beliefEvent fun i => 𝒯.belief i (τ i)) = 1 := by
  classical
  have h1 : 𝒯.beliefEvent (fun i => 𝒯.belief i (τ i)) = {τ} :=
    Set.ext fun σ => ⟨fun h => funext fun i => hinj i (h i), fun h i => by rw [h]⟩
  rw [h1, condProb_singleton hτ]
  simp [payoffEvent]

omit [Fintype ι] in
/-- If, in addition, types are identified by their payoff types, then different belief types have
different conditional distributions of payoff types (Börgers, p. 175). -/
theorem claim_10_3_different (hinj : ∀ i, Function.Injective (𝒯.belief i))
    (hpay : ∀ i, Function.Injective (𝒯.payoffType i)) {τ σ : (i : ι) → T i}
    (hτ : 0 < μ.weights τ) (hσ : 0 < μ.weights σ) (hne : τ ≠ σ) :
    condProb μ (𝒯.payoffEvent (𝒯.payoffTypes τ)) (𝒯.beliefEvent fun i => 𝒯.belief i (τ i)) ≠
      condProb μ (𝒯.payoffEvent (𝒯.payoffTypes τ)) (𝒯.beliefEvent fun i => 𝒯.belief i (σ i)) := by
  classical
  have h1 : 𝒯.beliefEvent (fun i => 𝒯.belief i (σ i)) = {σ} :=
    Set.ext fun σ' => ⟨fun h => funext fun i => hinj i (h i), fun h i => by rw [h]⟩
  rw [claim_10_3_deterministic hinj τ hτ, h1, condProb_singleton hσ]
  have h2 : σ ∉ 𝒯.payoffEvent (𝒯.payoffTypes τ) := fun h =>
    hne (funext fun i => (hpay i (congrFun h i)).symm)
  simp [h2]

/-! ## Common priors and large type spaces -/

omit [Fintype ι] in
/-- In a type space in which every belief is combined with every payoff type there is no common
prior, if there are two agents and one of them has two payoff types (Börgers, p. 177, for the
universal type space and the space of finite types). This holds for arbitrary weights `μ` with
positive weights `m i x` of the types, also if they are not finitely supported or have no finite
sum. -/
theorem claim_10_4_no_common_prior (h : 𝒯.IsBeliefComplete) {i j : ι} (hij : i ≠ j)
    {x x' : Θ i} (hx : x ≠ x') : ¬ ∃ (μ : ((i : ι) → T i) → ℝ) (m : (i : ι) → T i → ℝ),
      (∀ i y, 0 < m i y) ∧
        ∀ i τ, μ τ = m i (τ i) * (𝒯.belief i (τ i)).weights (others i τ) := by
  classical
  rintro ⟨μ, m, hm, hμ⟩
  obtain ⟨a₀, ha₀, -⟩ := h i x (𝒯.nonempty_lottery i).some
  let a : (k : ι) → T k := Function.update (fun k => (𝒯.nonempty k).some) i a₀
  -- `y` is certain that `i` has the type `a i`, whose payoff type is `x`
  obtain ⟨y, -, hy⟩ := h j (𝒯.payoffType j (a j)) (dirac (others j a))
  -- `z` has payoff type `x'` and is certain that `j` has the type `y`
  obtain ⟨z, hz, hzb⟩ := h i x' (dirac (others i (Function.update a j y)))
  set τ := Function.update (Function.update a j y) i z with hτ
  have h1 := hμ i τ
  have h2 := hμ j τ
  have hτi : τ i = z := by simp [hτ]
  have hτj : τ j = y := by simp [hτ, Function.update_of_ne hij.symm]
  rw [hτi, hzb, hτ, others_update, Convexity.StdSimplex.weights_single, Finsupp.single_eq_same,
    mul_one] at h1
  have h3 : others j τ ≠ others j a := by
    intro he
    have h4 := congrFun he ⟨i, hij⟩
    rw [others_apply, others_apply] at h4
    have h5 : a i = a₀ := by simp [a]
    dsimp only at h4
    rw [hτi, h5] at h4
    exact hx (by rw [← ha₀, ← hz, h4])
  rw [hτj, hy, Convexity.StdSimplex.weights_single, Finsupp.single_eq_of_ne h3, mul_zero] at h2
  have := hm i z
  rw [← hτ] at h1
  linarith

omit [Fintype ι] in
/-- The space of finite types has no common prior (Börgers, p. 177). -/
theorem claim_10_4_finite_types [Finite ι] {hΘ : ∀ i, Nonempty (Θ i)} {i j : ι} (hij : i ≠ j)
    {x x' : Θ i} (hx : x ≠ x') : ¬ (finiteTypes hΘ).HasCommonPrior := by
  classical
  rintro ⟨μ, hμ⟩
  exact claim_10_4_no_common_prior finiteTypes_isBeliefComplete hij hx
    ⟨_, _, hμ.1, hμ.weights_eq⟩

end TypeSpace

/-- **Display (10.8)** (Börgers, p. 175) as printed, with the vector `τ` of all types in the
condition, is false: with two agents whose types are independent and uniform, two type vectors can
have the same belief types and different distributions of `θ₋₁` given the type vector. -/
theorem equation_10_8_printed_false :
    ∃ (𝒯 : TypeSpace (fun _ : Fin 2 => Bool) fun _ => Bool) (μ : Lottery (Fin 2 → Bool)),
      𝒯.IsCommonPrior μ ∧ (∀ τ, 0 < μ.weights τ) ∧ ∃ (τ τ' : Fin 2 → Bool) (η : Others _ 0),
        (∀ i, 𝒯.belief i (τ i) = 𝒯.belief i (τ' i)) ∧
        condProb μ (𝒯.payoffEventOthers 0 η) {τ} ≠ condProb μ (𝒯.payoffEventOthers 0 η) {τ'} := by
  classical
  have hm : ∀ x : Bool, 0 < (uniform Bool).weights x := fun x => by simp [uniform]
  have hfull : ∀ τ : Fin 2 → Bool, 0 < (independent fun _ : Fin 2 => uniform Bool).weights τ :=
    fun τ => by
      rw [independent_weights]
      exact Finset.prod_pos fun i _ => hm _
  refine ⟨TypeSpace.independentSpace fun _ => uniform Bool, independent fun _ => uniform Bool,
    TypeSpace.independentSpace_isCommonPrior fun _ => hm, hfull,
    fun _ => true, fun _ => false, fun _ => true, fun _ => rfl, ?_⟩
  rw [condProb_singleton (hfull _), condProb_singleton (hfull _)]
  have h1 : (fun _ => true : Fin 2 → Bool) ∈ (TypeSpace.independentSpace (Θ := fun _ => Bool)
      fun _ : Fin 2 => uniform Bool).payoffEventOthers 0 fun _ => true := rfl
  have h2 : (fun _ => false : Fin 2 → Bool) ∉ (TypeSpace.independentSpace (Θ := fun _ => Bool)
      fun _ : Fin 2 => uniform Bool).payoffEventOthers 0 fun _ => true := fun h =>
    Bool.false_ne_true (congrFun h ⟨1, by decide⟩)
  simp [h1, h2]

/-- The type space in which the payoff types of all agents are common knowledge (Börgers, p. 177):
the type of every agent is the vector of all payoff types, and he is certain that the others have
the same type. -/
noncomputable def commonKnowledgeSpace (hΘ : ∀ i, Nonempty (Θ i)) :
    TypeSpace Θ fun _ => (i : ι) → Θ i where
  nonempty _ := ⟨fun i => (hΘ i).some⟩
  payoffType i θ := θ i
  belief _ θ := dirac fun _ => θ

/-- With common knowledge of the payoff types there is a large variety of certainties (Börgers,
p. 177). -/
theorem commonKnowledgeSpace_largeVariety {hΘ : ∀ i, Nonempty (Θ i)} :
    (commonKnowledgeSpace hΘ).LargeVarietyOfCertainties := by
  classical
  intro i x η
  refine ⟨combine i x η, combine_same i x η, prob_eq_one_iff.2 fun ζ hζ => ?_⟩
  rw [show (commonKnowledgeSpace hΘ).belief i (combine i x η) = dirac fun _ => combine i x η
    from rfl, mem_support_dirac] at hζ
  subst hζ
  exact funext fun j => combine_ne i x η j.2

/-- The type space with common knowledge of the payoff types has a common prior: payoff types are
uniformly distributed (Börgers, p. 177). So common prior type spaces can have a large variety of
certainties. -/
theorem claim_10_4_common_knowledge {hΘ : ∀ i, Nonempty (Θ i)} [Finite ι] [Nonempty ι]
    [∀ i, Finite (Θ i)] : (commonKnowledgeSpace hΘ).HasCommonPrior := by
  classical
  have := Fintype.ofFinite ι
  have := fun i => Fintype.ofFinite (Θ i)
  have : Nonempty ((i : ι) → Θ i) := ⟨fun i => (hΘ i).some⟩
  set X := (i : ι) → Θ i
  let d : X → ι → X := fun θ _ => θ
  have hd : Function.Injective d := fun θ θ' h => congrFun h (Classical.arbitrary ι)
  have hw : ∀ θ, ((uniform X).map d).weights (d θ) = (Fintype.card X : ℝ)⁻¹ := fun θ => by
    rw [Convexity.StdSimplex.weights_map]
    exact Finsupp.mapDomain_apply_of_injective hd (uniform X).weights θ
  have hw0 : ∀ τ, τ ∉ Set.range d → ((uniform X).map d).weights τ = 0 := fun τ hτ => by
    rw [Convexity.StdSimplex.weights_map]
    exact Finsupp.mapDomain_of_notMem_range _ _ hτ
  have hm : ∀ i θ, TypeSpace.marginal ((uniform X).map d) i θ = (Fintype.card X : ℝ)⁻¹ := by
    intro i θ
    rw [← show (uniform X).weights θ = (Fintype.card X : ℝ)⁻¹ from rfl, ← prob_singleton]
    unfold TypeSpace.marginal prob
    rw [expect_map]
    refine expect_congr fun θ' _ => ?_
    by_cases h : θ' = θ <;> simp [d, h]
  have hpos : 0 < (Fintype.card X : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast Fintype.card_pos)
  refine ⟨(uniform X).map d, fun i θ => (hm i θ).symm ▸ hpos, fun i τ => ?_⟩
  rw [hm]
  by_cases hτ : τ ∈ Set.range d
  · obtain ⟨θ, rfl⟩ := hτ
    rw [hw, div_self hpos.ne']
    exact Finsupp.single_eq_same
  · rw [hw0 τ hτ, zero_div]
    refine Finsupp.single_eq_of_ne fun h => hτ ⟨τ i, funext fun j => ?_⟩
    by_cases hj : j = i
    · subst hj; rfl
    · exact (congrFun h ⟨j, hj⟩).symm

end Borgers.RobustDesign
