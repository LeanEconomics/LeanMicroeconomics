/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobustDesign.EquilibriumExistence
import BorgersRobustDesign.BeliefRevelation
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Further claims about type spaces

Börgers, *An Introduction to the Theory of Mechanism Design*, claims in the text of Sections 10.3.3
and 10.4 (pp. 175-176) and note 9 of Chapter 10 (p. 237).

* `claim_10_3_stochastic`: if an agent has two types with the same belief and different payoff
  types, his payoff type is random conditional on the belief types, also when this holds for several
  agents (p. 175).
* `claim_10_3_payoff_irrelevant`: if agents have information about payoff-irrelevant variables
  which are independent of the payoff types, there can be many belief types, but the conditional
  distribution of the payoff types is the same for all of them (p. 175);
  `claim_10_3_payoff_irrelevant_instance` is an example.
* `claim_10_3_of_prior`: every distribution with positive marginal probabilities is the common prior
  of the type space `TypeSpace.ofPrior` (p. 173).
* `claim_10_4_infinite`: the space of finite types is infinite (p. 176).
* `claim_10_12_linear_independence`, `claim_10_12_converse_false`: linearly independent beliefs
  satisfy condition (i) of Proposition 10.6, but not conversely (p. 202 and note 9).
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

variable {ι : Type*} {Θ T : ι → Type*} {𝒯 : TypeSpace Θ T}

/-! ## Random payoff types -/

/-- If the type `τ i` and another type of agent `i` have the same belief and different payoff types,
then conditional on the belief types of `τ` the payoff type of `i` is not certain (Börgers, p. 175).
By Proposition 10.1 the payoff types of several such agents are independent. -/
theorem claim_10_3_stochastic {μ : Lottery ((i : ι) → T i)} (hfull : ∀ τ, 0 < μ.weights τ)
    (τ : (i : ι) → T i) {i : ι} {x : T i} (hb : 𝒯.belief i x = 𝒯.belief i (τ i))
    (hp : 𝒯.payoffType i x ≠ 𝒯.payoffType i (τ i)) :
    0 < condProb μ (𝒯.payoffEventAt i (𝒯.payoffType i (τ i)))
        (𝒯.beliefEvent fun j => 𝒯.belief j (τ j)) ∧
      condProb μ (𝒯.payoffEventAt i (𝒯.payoffType i (τ i)))
        (𝒯.beliefEvent fun j => 𝒯.belief j (τ j)) < 1 := by
  classical
  set F := 𝒯.beliefEvent fun j => 𝒯.belief j (τ j) with hF
  set E := 𝒯.payoffEventAt i (𝒯.payoffType i (τ i)) with hE
  have hτF : τ ∈ F := fun _ => rfl
  have hτE : τ ∈ E := rfl
  have hsupp : ∀ σ, σ ∈ μ.weights.support := fun σ => weights_pos_iff.1 (hfull σ)
  have h1 : 0 < prob μ (E ∩ F) := prob_pos_iff.2 ⟨τ, hsupp τ, hτE, hτF⟩
  have h2 : 0 < prob μ F := prob_pos_iff.2 ⟨τ, hsupp τ, hτF⟩
  refine ⟨div_pos h1 h2, (div_lt_one h2).2 ?_⟩
  have hσF : Function.update τ i x ∈ F := by
    intro j
    by_cases hj : j = i
    · subst hj; simpa using hb
    · rw [Function.update_of_ne hj]
  have hσE : Function.update τ i x ∉ E := fun h => hp (by
    have h' : 𝒯.payoffType i (Function.update τ i x i) = 𝒯.payoffType i (τ i) := h
    rwa [Function.update_self] at h')
  refine expect_lt (fun σ _ => ?_) (hsupp (Function.update τ i x)) ?_
  · exact Set.indicator_le_indicator_of_subset Set.inter_subset_right (fun _ => zero_le_one) σ
  · rw [Set.indicator_of_notMem fun h => hσE h.1, Set.indicator_of_mem hσF]
    exact zero_lt_one

/-! ## Payoff-irrelevant information -/

theorem lottery_ext_prob {X : Type*} {μ ν : Lottery X} (h : ∀ E, prob μ E = prob ν E) : μ = ν :=
  Convexity.StdSimplex.ext (Finsupp.ext fun x => by
    rw [← prob_singleton μ, ← prob_singleton ν, h])

/-- The distribution of the types `(θᵢ, zᵢ)` if the payoff types are drawn independently from the
lotteries `p i` and the payoff-irrelevant information `z` independently of them from `ρ`. -/
noncomputable def irrelevantPrior [Fintype ι] [DecidableEq ι] {Z : ι → Type*}
    (p : (i : ι) → Lottery (Θ i)) (ρ : Lottery ((i : ι) → Z i)) :
    Lottery ((i : ι) → Θ i × Z i) :=
  bind (independent p) fun θ => ρ.map fun z i => (θ i, z i)

theorem expect_irrelevantPrior [Fintype ι] [DecidableEq ι] {Z : ι → Type*}
    (p : (i : ι) → Lottery (Θ i)) (ρ : Lottery ((i : ι) → Z i))
    (f : ((i : ι) → Θ i × Z i) → ℝ) : expect (irrelevantPrior p ρ) f =
      expect (independent p) fun θ => expect ρ fun z => f fun i => (θ i, z i) := by
  simp only [irrelevantPrior, expect_bind, expect_map]

/-- **Payoff-irrelevant information** (Börgers, p. 175). Let types be pairs of a payoff type and
some payoff-irrelevant information, with a common prior under which the payoff types are independent
of each other and of the information. Then the belief of an agent depends only on his information,
so there may be many belief types; but for every vector of belief types which occurs the
conditional distribution of the payoff types is the same, namely `∏ᵢ pᵢ(θᵢ)`. -/
theorem claim_10_3_payoff_irrelevant [Fintype ι] [DecidableEq ι] {Z : ι → Type*}
    {p : (i : ι) → Lottery (Θ i)} {ρ : Lottery ((i : ι) → Z i)}
    {𝒯 : TypeSpace Θ fun i => Θ i × Z i} (hpay : ∀ i x, 𝒯.payoffType i x = x.1)
    (h : 𝒯.IsCommonPrior (irrelevantPrior p ρ)) :
    (∀ i x x' z, 𝒯.belief i (x, z) = 𝒯.belief i (x', z)) ∧
      ∀ b, 0 < prob (irrelevantPrior p ρ) (𝒯.beliefEvent b) → ∀ θ : (i : ι) → Θ i,
        condProb (irrelevantPrior p ρ) (𝒯.payoffEvent θ) (𝒯.beliefEvent b) =
          ∏ i, (p i).weights (θ i) := by
  classical
  have hbel : ∀ i x x' z, 𝒯.belief i (x, z) = 𝒯.belief i (x', z) := by
    intro i x x' z
    refine lottery_ext_prob fun E => ?_
    -- the part of the probabilities which does not depend on the own payoff type
    let H : Set (Others (fun i => Θ i × Z i) i) → ℝ := fun E =>
      expect (independent (others i p)) fun η => expect ρ fun ζ =>
        if (fun j : {j // j ≠ i} => (η j, ζ j)) ∈ E ∧ ζ i = z then 1 else 0
    have key : ∀ (y : Θ i) (E : Set (Others (fun i => Θ i × Z i) i)),
        prob (irrelevantPrior p ρ) ({τ | others i τ ∈ E} ∩ {τ | τ i = (y, z)}) =
          (p i).weights y * H E := by
      intro y E
      rw [prob, expect_irrelevantPrior, ← combine_self i p, expect_independent_combine,
        combine_same, ← expect_single, mul_comm, ← expect_const_mul]
      refine congrArg _ (funext fun y' => ?_)
      by_cases hy : y' = y
      · subst hy
        simp only [↓reduceIte, mul_one, H]
        refine congrArg _ (funext fun η => congrArg _ (funext fun ζ => ?_))
        have h1 : others i (fun j => (combine i y' η j, ζ j)) =
            fun j : {j // j ≠ i} => ((η j, ζ j) : Θ j × Z j) :=
          funext fun j => by rw [others_apply, combine_ne _ _ _ j.2]
        simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_ofPred_eq, h1, combine_same,
          Prod.mk.injEq, true_and]
      · simp only [hy, ↓reduceIte, mul_zero]
        rw [← expect_const (independent (others i p)) 0]
        refine congrArg _ (funext fun η => ?_)
        rw [← expect_const ρ 0]
        refine congrArg _ (funext fun ζ => ?_)
        simp [hy]
    have hall : ∀ y, TypeSpace.marginal (irrelevantPrior p ρ) i (y, z) =
        (p i).weights y * H Set.univ := by
      intro y
      have hset : {τ : (i : ι) → Θ i × Z i | τ i = (y, z)} =
          {τ | others i τ ∈ (Set.univ : Set (Others (fun i => Θ i × Z i) i))} ∩
            {τ | τ i = (y, z)} := by
        ext τ
        simp
      rw [← key y Set.univ, ← hset]
      rfl
    have hE : ∀ y, prob (𝒯.belief i (y, z)) E = H E / H Set.univ := by
      intro y
      rw [← h.condProb_type i (y, z) E]
      have h1 := h.1 i (y, z)
      rw [hall y] at h1
      change prob _ _ /
        TypeSpace.marginal (T := fun i => Θ i × Z i) (irrelevantPrior p ρ) i (y, z) = _
      rw [key, hall, mul_div_mul_left _ _ (left_ne_zero_of_mul h1.ne')]
    rw [hE, hE]
  refine ⟨hbel, fun b hb θ => ?_⟩
  obtain ⟨σ, -, -⟩ := prob_pos_iff.1 hb
  -- whether the belief types are `b` depends only on the information
  let φ : ((i : ι) → Z i) → ℝ := fun z =>
    if ∀ i, 𝒯.belief i ((σ i).1, z i) = b i then 1 else 0
  have hφ : ∀ (θ' : (i : ι) → Θ i) (z : (i : ι) → Z i),
      (fun i => (θ' i, z i)) ∈ 𝒯.beliefEvent b ↔ ∀ i, 𝒯.belief i ((σ i).1, z i) = b i :=
    fun θ' z => forall_congr' fun i => by rw [hbel i (θ' i) (σ i).1]
  have h1 : prob (irrelevantPrior p ρ) (𝒯.beliefEvent b) = expect ρ φ := by
    rw [prob, expect_irrelevantPrior, ← expect_const (independent p) (expect ρ φ)]
    refine congrArg _ (funext fun θ' => congrArg _ (funext fun z => ?_))
    simp only [Set.indicator_apply, hφ, φ]
  have h2 : prob (irrelevantPrior p ρ) (𝒯.payoffEvent θ ∩ 𝒯.beliefEvent b) =
      (∏ i, (p i).weights (θ i)) * expect ρ φ := by
    rw [prob, expect_irrelevantPrior, ← independent_weights, ← expect_single, mul_comm,
      ← expect_const_mul]
    refine congrArg _ (funext fun θ' => ?_)
    have h3 : ∀ z : (i : ι) → Z i, (fun i => (θ' i, z i)) ∈ 𝒯.payoffEvent θ ↔ θ' = θ := fun z => by
      simp only [TypeSpace.payoffEvent, Set.mem_ofPred_eq, funext_iff,
        TypeSpace.payoffTypes_apply, hpay]
    by_cases hθ : θ' = θ
    · subst hθ
      simp only [Set.indicator_apply, Set.mem_inter_iff, h3, hφ, true_and, ↓reduceIte,
        mul_one, φ]
    · simp only [Set.indicator_apply, Set.mem_inter_iff, h3, hθ, false_and, ↓reduceIte, mul_zero,
        expect_const]
  rw [condProb, h2, h1, mul_div_assoc, div_self (h1 ▸ hb).ne', mul_one]

/-! ## Type spaces from a prior -/

theorem marginal_eq_sum [Fintype ι] [DecidableEq ι] [∀ i, Fintype (T i)]
    (μ : Lottery ((i : ι) → T i)) (i : ι) (x : T i) :
    TypeSpace.marginal μ i x = ∑ η : Others T i, μ.weights (combine i x η) := by
  classical
  unfold TypeSpace.marginal prob
  rw [expect_eq_sum, ← (Equiv.piSplitAt i T).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl fun η _ => ?_
    change μ.weights (combine i x η) * _ = _
    rw [Set.indicator_of_mem, mul_one]
    exact combine_same i x η
  · intro y _ hy
    refine Finset.sum_eq_zero fun η _ => ?_
    rw [Set.indicator_of_notMem, mul_zero]
    exact fun h => hy ((combine_same i y η).symm.trans h)
  · exact fun h => absurd (Finset.mem_univ x) h

/-- The type space in which the beliefs are the conditional distributions of the prior `μ`, given
that every type of every agent has positive probability. -/
noncomputable def TypeSpace.ofPrior [Fintype ι] [DecidableEq ι] [∀ i, Fintype (T i)]
    (hne : ∀ i, Nonempty (T i)) (pay : ∀ i, T i → Θ i) (μ : Lottery ((i : ι) → T i))
    (hμ : ∀ i x, 0 < TypeSpace.marginal μ i x) : TypeSpace Θ T where
  nonempty := hne
  payoffType := pay
  belief i x := lotteryOf (fun η => μ.weights (combine i x η) / TypeSpace.marginal μ i x)
    (fun _ => div_nonneg (Convexity.StdSimplex.weights_nonneg _) (hμ i x).le)
    (by rw [← Finset.sum_div, ← marginal_eq_sum, div_self (hμ i x).ne'])

/-- Every distribution of the types in which all types have positive probability is the common prior
of a type space (Börgers, p. 173). -/
theorem claim_10_3_of_prior [Fintype ι] [DecidableEq ι] [∀ i, Fintype (T i)]
    (hne : ∀ i, Nonempty (T i)) (pay : ∀ i, T i → Θ i) (μ : Lottery ((i : ι) → T i))
    (hμ : ∀ i x, 0 < TypeSpace.marginal μ i x) :
    (TypeSpace.ofPrior hne pay μ hμ).IsCommonPrior μ := by
  refine ⟨hμ, fun i τ => ?_⟩
  change μ.weights (combine i (τ i) (others i τ)) / _ = _
  rw [combine_self]

/-- An instance of `claim_10_3_payoff_irrelevant`: two agents with two payoff types each observe the
same payoff-irrelevant signal. Each agent then has two different beliefs, and for each belief two
different payoff types. -/
theorem claim_10_3_payoff_irrelevant_instance :
    ∃ (p : Fin 2 → Lottery (Fin 2)) (ρ : Lottery (Fin 2 → Fin 2))
      (𝒯 : TypeSpace (fun _ : Fin 2 => Fin 2) fun _ => Fin 2 × Fin 2),
      (∀ i x, 𝒯.payoffType i x = x.1) ∧ 𝒯.IsCommonPrior (irrelevantPrior p ρ) ∧
        ∀ i x x', 𝒯.belief i (x, 0) ≠ 𝒯.belief i (x', 1) := by
  classical
  let p : Fin 2 → Lottery (Fin 2) := fun _ => uniform (Fin 2)
  let ρ : Lottery (Fin 2 → Fin 2) := (uniform (Fin 2)).map fun z _ => z
  have hu : ∀ x : Fin 2, x ∈ (uniform (Fin 2)).weights.support := fun x =>
    weights_pos_iff.1 (by norm_num [uniform])
  have hsupp : ∀ τ : Fin 2 → Fin 2 × Fin 2,
      τ ∈ (irrelevantPrior p ρ).weights.support ↔ (τ 0).2 = (τ 1).2 := by
    intro τ
    unfold irrelevantPrior
    simp only [mem_support_bind, mem_support_map, mem_support_independent, ρ, p]
    constructor
    · rintro ⟨θ, -, ζ, ⟨z, -, rfl⟩, rfl⟩
      rfl
    · intro h
      refine ⟨fun i => (τ i).1, fun i => hu _, fun _ => (τ 0).2, ⟨(τ 0).2, hu _, rfl⟩, ?_⟩
      funext i
      match i with
      | 0 => rfl
      | 1 => exact Prod.ext rfl h
  have hμ : ∀ (i : Fin 2) (x : Fin 2 × Fin 2),
      0 < TypeSpace.marginal (T := fun _ => Fin 2 × Fin 2) (irrelevantPrior p ρ) i x :=
    fun i x => prob_pos_iff.2 ⟨fun _ => x, (hsupp _).2 rfl, rfl⟩
  have hprior := claim_10_3_of_prior (Θ := fun _ : Fin 2 => Fin 2) (fun _ => ⟨(0, 0)⟩)
    (fun _ x => x.1) (irrelevantPrior p ρ) hμ
  refine ⟨p, ρ, _, fun _ _ => rfl, hprior, fun i x x' h => ?_⟩
  -- the signal 0 of the other agent is possible after the signal 0, but not after the signal 1
  let τ : Fin 2 → Fin 2 × Fin 2 := fun _ => (x, 0)
  have h1 := weights_pos_iff.2 ((hsupp τ).2 rfl)
  have h2 := hprior.weights_eq i τ
  have h3 := hprior.weights_eq i (Function.update τ i (x', 1))
  rw [others_update, Function.update_self, ← h] at h3
  have h4 : 0 < (irrelevantPrior p ρ).weights (Function.update τ i (x', 1)) := by
    rw [h3]
    rw [h2] at h1
    exact mul_pos (hμ i _) (pos_of_mul_pos_right h1 (hμ i _).le)
  have h5 := (hsupp _).1 (weights_pos_iff.1 h4)
  revert h5
  fin_cases i <;> simp [τ]

/-! ## The number of types -/

/-- There are infinitely many lotteries on a set with at least two elements. -/
theorem infinite_lottery {X : Type*} [Nontrivial X] : Infinite (Lottery X) := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  let f : ℕ → Lottery X := fun n => Convexity.StdSimplex.duple x y
    (s := 1 / ((n : ℝ) + 1)) (t := 1 - 1 / ((n : ℝ) + 1)) (by positivity)
    (sub_nonneg.2 ((div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])))
    (by ring)
  refine Infinite.of_injective f fun n m h => ?_
  have h1 := congrArg (fun μ : Lottery X => μ.weights x) h
  simp only [f, Convexity.StdSimplex.weights_duple, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hxy, add_zero, one_div, inv_inj, add_left_inj, Nat.cast_inj] at h1
  exact h1

/-- A belief-complete type space is infinite if there are two agents and some agent has two payoff
types. -/
theorem infinite_of_beliefComplete [Nontrivial ι] (h : 𝒯.IsBeliefComplete) {k : ι}
    (hk : Nontrivial (Θ k)) (i : ι) : Infinite (T i) := by
  classical
  have step : ∀ (i j : ι), j ≠ i → Nontrivial (T j) → Infinite (T i) := by
    intro i j hji hj
    obtain ⟨y, y', hy⟩ := hj
    have : Nontrivial (Others T i) := by
      let η : Others T i := fun l => (𝒯.nonempty l).some
      refine ⟨Function.update η ⟨j, hji⟩ y, Function.update η ⟨j, hji⟩ y', fun he => hy ?_⟩
      simpa using congrFun he ⟨j, hji⟩
    have := infinite_lottery (X := Others T i)
    choose g hg using fun β => h i (𝒯.payoffType i (𝒯.nonempty i).some) β
    exact Infinite.of_injective g fun β β' he => by rw [← (hg β).2, ← (hg β').2, he]
  have hTk : Nontrivial (T k) := by
    obtain ⟨x, x', hx⟩ := hk
    obtain ⟨y, hy⟩ := h.everyPayoffType k x
    obtain ⟨y', hy'⟩ := h.everyPayoffType k x'
    exact ⟨y, y', fun he => hx (by rw [← hy, ← hy', he])⟩
  by_cases hik : k = i
  · subst hik
    obtain ⟨j, hj⟩ := exists_ne k
    have := step j k hj.symm hTk
    exact step k j hj inferInstance
  · exact step i k hik hTk

/-- The space of finite types is infinite (Börgers, p. 176), if there are at least two agents and
some agent has at least two payoff types. (If every agent has only one payoff type, there is only
one hierarchy of beliefs.) -/
theorem claim_10_4_infinite [Finite ι] [Nontrivial ι] {hΘ : ∀ i, Nonempty (Θ i)} {k : ι}
    (hk : Nontrivial (Θ k)) (i : ι) : Infinite (FiniteType Θ i) :=
  infinite_of_beliefComplete (finiteTypes_isBeliefComplete (hΘ := hΘ)) hk i

/-! ## Linear independence of beliefs -/

/-- Linear independence of the set of the beliefs which each agent may hold implies condition (i) of
Proposition 10.6 (Börgers, p. 202 and note 9). -/
theorem claim_10_12_linear_independence
    (h : ∀ i, LinearIndepOn ℝ id (Set.range fun x => (𝒯.belief i x).weights)) :
    𝒯.BeliefsConvexlyIndependent := by
  classical
  rintro i x ⟨w, hw, hb⟩
  have h1 := (h i).notMem_span (i := (𝒯.belief i x).weights) ⟨x, rfl⟩
  rw [Set.image_id] at h1
  refine h1 ?_
  have h2 : (𝒯.belief i x).weights =
      ∑ y ∈ w.weights.support, w.weights y • (𝒯.belief i y).weights := by
    ext o
    rw [hb, bind_weights, expect_eq_support, Finsupp.finsetSum_apply]
    rfl
  have h3 : ∑ y ∈ w.weights.support, w.weights y • (𝒯.belief i y).weights ∈
      Submodule.span ℝ ((Set.range fun x => (𝒯.belief i x).weights) \ {(𝒯.belief i x).weights}) :=
    Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨y, rfl⟩, fun he => hw y hy (Convexity.StdSimplex.ext he)⟩)
  rwa [← h2] at h3

/-- If for every belief of every agent there are payments with expected value zero under this belief
and positive expected value under his other beliefs, condition (i) of Proposition 10.6 holds: the
converse of `exists_scoring`. -/
theorem beliefsConvexlyIndependent_of_scoring (h : ∀ i x, ∃ z : Others T i → ℝ,
    expect (𝒯.belief i x) z = 0 ∧
      ∀ y, 𝒯.belief i y ≠ 𝒯.belief i x → 0 < expect (𝒯.belief i y) z) :
    𝒯.BeliefsConvexlyIndependent := by
  rintro i x ⟨w, hw, hb⟩
  obtain ⟨z, h0, hz⟩ := h i x
  obtain ⟨y, hy⟩ := w.support_weights_nonempty
  have h1 := expect_lt (μ := w) (f := fun _ => 0) (g := fun y => expect (𝒯.belief i y) z)
    (fun y hy => (hz y (hw y hy)).le) hy (hz y (hw y hy))
  rw [expect_const, ← expect_bind, ← hb, h0] at h1
  exact lt_irrefl _ h1

/-- Four beliefs about three states, the corners of a parallelogram. (The fourth state has the
probability zero.) -/
noncomputable def cornerWeights : Fin 4 → Fin 4 → ℝ :=
  ![![3 / 5, 1 / 5, 1 / 5, 0], ![1 / 5, 3 / 5, 1 / 5, 0], ![1 / 10, 1 / 2, 2 / 5, 0],
    ![1 / 2, 1 / 10, 2 / 5, 0]]

/-- The lotteries with the weights `cornerWeights`. -/
noncomputable def cornerBelief (x : Fin 4) : Lottery (Fin 4) :=
  lotteryOf (cornerWeights x)
    (by intro y; fin_cases x <;> fin_cases y <;> norm_num [cornerWeights])
    (by fin_cases x <;> norm_num [Fin.sum_univ_succ, cornerWeights])

/-- A type space for two agents in which the first agent has the four beliefs `cornerWeights` about
the type of the second one, and the second agent has only one belief. -/
noncomputable def cornerSpace : TypeSpace (fun _ : Fin 2 => Unit) fun _ => Fin 4 where
  nonempty _ := ⟨0⟩
  payoffType _ _ := ()
  belief i x := if i = 0 then (cornerBelief x).map fun y _ => y else dirac fun _ => 0

/-- Condition (i) of Proposition 10.6 is weaker than linear independence of the beliefs (Börgers,
p. 202 and note 9): the four beliefs in `cornerSpace` satisfy the condition, but they are linearly
dependent. -/
theorem claim_10_12_converse_false : cornerSpace.BeliefsConvexlyIndependent ∧
    ¬ ∀ i, LinearIndepOn ℝ id (Set.range fun x => (cornerSpace.belief i x).weights) := by
  classical
  have hbel : ∀ x, cornerSpace.belief 0 x = (cornerBelief x).map fun y _ => y :=
    fun x => by simp [cornerSpace]
  have hw : ∀ x y : Fin 4, (cornerSpace.belief 0 x).weights (fun _ => y) = cornerWeights x y := by
    intro x y
    have hinj : Function.Injective fun (y : Fin 4) =>
        (fun _ => y : Others (fun _ : Fin 2 => Fin 4) 0) :=
      fun y y' h => congrFun h ⟨(1 : Fin 2), by decide⟩
    rw [hbel, Convexity.StdSimplex.weights_map]
    exact Finsupp.mapDomain_apply_of_injective hinj (cornerBelief x).weights y
  have he : ∀ (x : Fin 4) (z : Fin 4 → ℝ), expect (cornerSpace.belief 0 x)
      (fun η => z (η ⟨1, by decide⟩)) = ∑ y, cornerWeights x y * z y := by
    intro x z
    rw [hbel, expect_map]
    exact expect_lotteryOf _ _ _ _
  constructor
  · refine beliefsConvexlyIndependent_of_scoring fun i x => ?_
    by_cases hi : i = 0
    · subst hi
      let z : Fin 4 → Fin 4 → ℝ := ![![-2, 0, 6, 0], ![0, -2, 6, 0], ![3, 1, -2, 0], ![1, 3, -2, 0]]
      refine ⟨fun η => z x (η ⟨1, by decide⟩), ?_, fun y hy => ?_⟩
      · rw [he]
        fin_cases x <;> norm_num [Fin.sum_univ_succ, cornerWeights, z]
      · have hne : y ≠ x := fun h => hy (by rw [h])
        rw [he]
        revert hne
        clear hy
        fin_cases x <;> fin_cases y <;> norm_num [Fin.sum_univ_succ, cornerWeights, z]
    · refine ⟨fun _ => 0, expect_const _ _, fun y hy => absurd ?_ hy⟩
      simp [cornerSpace, hi]
  · intro h
    have hinj : Function.Injective fun x => (cornerSpace.belief 0 x).weights := by
      intro x y hxy
      have h0 := hw x 0
      have h1 := hw x 1
      dsimp only at hxy
      rw [hxy, hw] at h0 h1
      revert h0 h1
      fin_cases x <;> fin_cases y <;> norm_num [cornerWeights]
    have h1 := (linearIndepOn_range_iff hinj id).1 (h 0)
    rw [Fintype.linearIndependent_iff] at h1
    have h2 := h1 ![1, -1, 1, -1] (by
      ext η
      have hη : η = fun _ => η ⟨1, by decide⟩ := funext fun j => by
        have hj : j = ⟨1, by decide⟩ := Subtype.ext (Fin.eq_one_of_ne_zero _ j.2)
        rw [hj]
      rw [hη, Finsupp.finsetSum_apply]
      generalize η ⟨1, by decide⟩ = y
      simp only [Function.comp_apply, id_eq, Finsupp.smul_apply, hw]
      fin_cases y <;> norm_num [Fin.sum_univ_succ, cornerWeights]) 0
    norm_num at h2

end Borgers.RobustDesign
