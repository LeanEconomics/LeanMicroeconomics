/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobustDesign.SideBets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# When agents can bet

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.7.2 (pp. 185-187): when do
the conditions of Proposition 10.7 hold?

* `claim_10_7_independent_beliefs`: they hold if both agents think that the types of the others are
  independent of `τᵢ` and `τⱼ`, but have different beliefs about them.
* `claim_10_7_no_bet_common_prior`: with a common prior no bet between two agents gives any type a
  positive expected gain, if all types that accept the bet expect no loss given that the other agent
  accepts too. This is the theorem of Milgrom and Stokey for two risk-neutral agents (p. 185).
  `claim_10_7_common_prior_no_event`: so the conditions of Proposition 10.7 cannot hold.
* `claim_10_7_belief_complete_no_event`: nor can they hold for all types of a type space in which
  every belief occurs, such as the space of all finite types.
* `betExample`: a type space with three agents in which they hold (`betExample_event`).
* `proposition_10_7_printed_false`: with the signs which are printed in part (v) of Proposition 10.7
  the new mechanism need not be incentive-compatible.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

variable {ι : Type*} [DecidableEq ι] {Θ T : ι → Type*}

/-! ## Independent beliefs -/

theorem prob_compl {X : Type*} (μ : Lottery X) (E : Set X) : prob μ Eᶜ = 1 - prob μ E := by
  unfold prob
  rw [← expect_const μ 1, ← expect_sub]
  refine expect_congr fun x _ => ?_
  by_cases h : x ∈ E <;> simp [h]

theorem beliefProb_univ (𝒯 : TypeSpace Θ T) (i : ι) (x : T i) (j : ι) :
    𝒯.beliefProb i x (typeEvent j Set.univ) = 1 :=
  prob_eq_one_iff.2 fun _ _ => trivial

/-- Different lotteries give different probabilities to some event. -/
theorem exists_prob_lt {X : Type*} {μ ν : Lottery X} (h : μ ≠ ν) : ∃ E, prob μ E < prob ν E := by
  by_contra! hc
  refine h (Convexity.StdSimplex.ext (Finsupp.ext fun x => ?_))
  have h1 := hc {x}
  have h2 := hc {x}ᶜ
  rw [prob_compl, prob_compl] at h2
  rw [← prob_singleton, ← prob_singleton]
  linarith

/-- Text on p. 187 (Börgers): the conditions of Proposition 10.7 hold if agents `i` and `j` regard
the types of the other agents as independent of the vector `(τᵢ, τⱼ)` of their own types, but hold
different beliefs `νᵢ ≠ νⱼ` about them. Then all types of `i` and `j` bet, and `p`, `ε` can be
chosen such that there are odds `c` as in the proposition. -/
theorem claim_10_7_independent_beliefs {𝒯 : TypeSpace Θ T} {i j : ι}
    {νi νj : Lottery (OthersTwo T i j)} (hν : νi ≠ νj)
    (hi : ∀ x F E, 𝒯.beliefProb i x (othersEvent i j E ∩ typeEvent j F) =
      prob νi E * 𝒯.beliefProb i x (typeEvent j F))
    (hj : ∀ y F E, 𝒯.beliefProb j y (othersEvent i j E ∩ typeEvent i F) =
      prob νj E * 𝒯.beliefProb j y (typeEvent i F)) :
    ∃ (E : Set (OthersTwo T i j)) (p ε c : ℝ), E ≠ Set.univ ∧ 0 < p ∧ p < 1 ∧ 0 < ε ∧ ε < 1 ∧
      𝒯.IsBettingEvent i j Set.univ Set.univ E p ε ∧
      (p - ε) / (1 - (p - ε)) < c ∧ c < (p + ε) / (1 - (p + ε)) := by
  obtain ⟨E, hE⟩ := exists_prob_lt hν
  have h0 := prob_nonneg νi E
  have h1 := prob_le_one νj E
  set a := prob νi E
  set b := prob νj E
  have hci : ∀ x, 𝒯.beliefCond i x (othersEvent i j E) (typeEvent j Set.univ) = a := fun x => by
    rw [beliefCond_eq, hi, beliefProb_univ, mul_one, div_one]
  have hcj : ∀ y, 𝒯.beliefCond j y (othersEvent i j E) (typeEvent i Set.univ) = b := fun y => by
    rw [beliefCond_eq, hj, beliefProb_univ, mul_one, div_one]
  have hlt : ((a + b) / 2 - (b - a) / 4) / (1 - ((a + b) / 2 - (b - a) / 4)) <
      ((a + b) / 2 + (b - a) / 4) / (1 - ((a + b) / 2 + (b - a) / 4)) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith
  obtain ⟨c, hc1, hc2⟩ := exists_between hlt
  refine ⟨E, (a + b) / 2, (b - a) / 4, c, ?_, by linarith, by linarith, by linarith, by linarith,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hc1, hc2⟩
  · intro hu
    have h2 : a = 1 := prob_eq_one_iff.2 fun x _ => hu ▸ trivial
    linarith
  · intro x; rw [beliefProb_univ]; exact one_pos
  · intro x; rw [beliefProb_univ]; exact one_pos
  · intro x _; rw [hci]; linarith
  · exact fun x hx => absurd trivial hx
  · intro y _; rw [hcj]; linarith
  · exact fun x hx => absurd trivial hx

/-! ## No bets with a common prior -/

/-- Bayes' rule for a common prior: the expected value in the belief of the type `x`, multiplied by
the prior probability of `x`. -/
theorem commonPrior_expect {𝒯 : TypeSpace Θ T} {μ : Lottery ((i : ι) → T i)}
    (hμ : 𝒯.IsCommonPrior μ) (i : ι) (x : T i) (g : ((i : ι) → T i) → ℝ) :
    TypeSpace.marginal μ i x * expect (𝒯.belief i x) (fun η => g (combine i x η)) =
      expect μ ({τ | τ i = x}.indicator g) := by
  classical
  have hw : ∀ η, TypeSpace.marginal μ i x * (𝒯.belief i x).weights η =
      μ.weights (combine i x η) := by
    intro η
    have h := hμ.2 i (combine i x η)
    rw [combine_same, others_combine] at h
    rw [h, mul_div_cancel₀ _ (hμ.1 i x).ne']
  rw [expect_eq_support, expect_eq_support, Finset.mul_sum]
  refine Finset.sum_bij_ne_zero (fun η _ _ => combine i x η) ?_ ?_ ?_ ?_
  · intro η _ h
    rw [← mul_assoc, hw] at h
    exact Finsupp.mem_support_iff.2 (left_ne_zero_of_mul h)
  · intro η _ _ ζ _ _ h
    rw [← others_combine i x η, h, others_combine]
  · intro τ hτ h
    have hx : τ i = x := by
      by_contra hx
      exact h (by simp [hx])
    subst hx
    have h1 := hw (others i τ)
    rw [combine_self] at h1
    have h2 := Finsupp.mem_support_iff.1 hτ
    refine ⟨others i τ, Finsupp.mem_support_iff.2 fun h3 => h2 ?_, ?_, combine_self i τ⟩
    · rw [← h1, h3, mul_zero]
    · rw [← mul_assoc, h1, combine_self]
      simpa using h
  · intro η _ _
    rw [← mul_assoc, hw]
    simp

/-- The expected value under a common prior on the event `τᵢ ∈ C`: the sum over the types in `C`. -/
theorem commonPrior_sum {𝒯 : TypeSpace Θ T} {μ : Lottery ((i : ι) → T i)}
    (hμ : 𝒯.IsCommonPrior μ) (i : ι) (C : Set (T i)) (g : ((i : ι) → T i) → ℝ) :
    ∃ s : Finset (T i), (∀ x, x ∈ s ↔ x ∈ C) ∧ expect μ ({τ | τ i ∈ C}.indicator g) =
      ∑ x ∈ s, TypeSpace.marginal μ i x *
        expect (𝒯.belief i x) (fun η => g (combine i x η)) := by
  classical
  have hs : ∀ x, x ∈ μ.weights.support.image (fun τ => τ i) := by
    intro x
    obtain ⟨τ, hτ, hx⟩ := prob_pos_iff.1 (hμ.1 i x)
    exact Finset.mem_image.2 ⟨τ, hτ, hx⟩
  refine ⟨(μ.weights.support.image fun τ => τ i).filter (· ∈ C), fun x => by simp [hs], ?_⟩
  simp only [commonPrior_expect hμ]
  rw [← expect_sum]
  refine expect_congr fun τ _ => ?_
  simp only [Set.indicator_apply]
  by_cases h : τ i ∈ C
  · rw [Finset.sum_eq_single (τ i)]
    · simp [h]
    · intro x _ hx
      simp [hx.symm]
    · exact fun h' => absurd (Finset.mem_filter.2 ⟨hs _, h⟩) h'
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro x hx
      have : τ i ≠ x := fun e => h (e ▸ (Finset.mem_filter.1 hx).2)
      simp [this]

/-- Text on p. 185 (Börgers), the theorem of Milgrom and Stokey for two risk-neutral agents. The
beliefs come from a common prior. If the types in `Cᵢ` and `Cⱼ` accept a bet, then `j` pays `b τ` to
`i`. If no type that accepts expects a loss, given that the other agent accepts too, then no type
that accepts expects a gain. The payment `b τ` may depend on the types of all agents. -/
theorem claim_10_7_no_bet_common_prior {𝒯 : TypeSpace Θ T} (h𝒯 : 𝒯.HasCommonPrior) {i j : ι}
    {Ci : Set (T i)} {Cj : Set (T j)} (b : ((k : ι) → T k) → ℝ)
    (hi : ∀ x ∈ Ci, 0 ≤ expect (𝒯.belief i x) fun η =>
      (typeEvent j Cj).indicator b (combine i x η))
    (hj : ∀ y ∈ Cj, expect (𝒯.belief j y) (fun η =>
      (typeEvent i Ci).indicator b (combine j y η)) ≤ 0) :
    (∀ x ∈ Ci, expect (𝒯.belief i x) (fun η =>
      (typeEvent j Cj).indicator b (combine i x η)) = 0) ∧
    ∀ y ∈ Cj, expect (𝒯.belief j y) (fun η =>
      (typeEvent i Ci).indicator b (combine j y η)) = 0 := by
  obtain ⟨μ, hμ⟩ := h𝒯
  obtain ⟨s, hs, h1⟩ := commonPrior_sum hμ i Ci ((typeEvent j Cj).indicator b)
  obtain ⟨r, hr, h2⟩ := commonPrior_sum hμ j Cj ((typeEvent i Ci).indicator b)
  have h3 : expect μ ({τ | τ i ∈ Ci}.indicator ((typeEvent j Cj).indicator b)) =
      expect μ ({τ | τ j ∈ Cj}.indicator ((typeEvent i Ci).indicator b)) := by
    change expect μ ((typeEvent i Ci).indicator ((typeEvent j Cj).indicator b)) =
      expect μ ((typeEvent j Cj).indicator ((typeEvent i Ci).indicator b))
    rw [Set.indicator_indicator, Set.indicator_indicator, Set.inter_comm]
  have p1 : ∀ x ∈ s, 0 ≤ TypeSpace.marginal μ i x * expect (𝒯.belief i x) fun η =>
      (typeEvent j Cj).indicator b (combine i x η) :=
    fun x hx => mul_nonneg (hμ.1 i x).le (hi x ((hs x).1 hx))
  have p2 : ∀ y ∈ r, TypeSpace.marginal μ j y * expect (𝒯.belief j y) (fun η =>
      (typeEvent i Ci).indicator b (combine j y η)) ≤ 0 :=
    fun y hy => mul_nonpos_of_nonneg_of_nonpos (hμ.1 j y).le (hj y ((hr y).1 hy))
  have s1 := Finset.sum_nonneg p1
  have s2 := Finset.sum_nonpos p2
  rw [← h1] at s1
  rw [← h2, ← h3] at s2
  have h0 := le_antisymm s2 s1
  constructor
  · intro x hx
    have := (Finset.sum_eq_zero_iff_of_nonneg p1).1 (h1 ▸ h0) x ((hs x).2 hx)
    exact (mul_eq_zero.1 this).resolve_left (hμ.1 i x).ne'
  · intro y hy
    have := (Finset.sum_eq_zero_iff_of_nonpos p2).1 (h2 ▸ h3 ▸ h0) y ((hr y).2 hy)
    exact (mul_eq_zero.1 this).resolve_left (hμ.1 j y).ne'

/-- Text on pp. 185-187 (Börgers): with a common prior the conditions of Proposition 10.7 cannot
hold; they need inconsistent beliefs. -/
theorem claim_10_7_common_prior_no_event {𝒯 : TypeSpace Θ T} (h𝒯 : 𝒯.HasCommonPrior) {i j : ι}
    (hij : i ≠ j) {Ci : Set (T i)} {Cj : Set (T j)} {E : Set (OthersTwo T i j)} {p ε : ℝ}
    (hε : 0 < ε) : ¬ 𝒯.IsBettingEvent i j Ci Cj E p ε := by
  intro h
  have hb := h.bounds
  have hp : 0 < 1 - p := by linarith
  have h1 : p - ε < p / (1 - p) * (1 - (p - ε)) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hp]; linarith
  have h2 : p / (1 - p) * (1 - (p + ε)) < p + ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hp]; linarith
  have hl : ∀ x ∈ Ci, _ := fun x hx => (h.payment_left hij hε h1 h2 one_pos hx).1 hx
  have hr : ∀ y ∈ Cj, _ := fun y hy => (h.payment_right hij hε h1 h2 one_pos hy).1 hy
  set b : ((k : ι) → T k) → ℝ := fun τ => -sideBet i j Ci Cj E (p / (1 - p)) 1 i τ with hbdef
  have ei : ∀ x, expect (𝒯.belief i x) (fun η =>
      (typeEvent j Cj).indicator b (combine i x η)) =
      -interimPayment 𝒯 (sideBet i j Ci Cj E (p / (1 - p)) 1) i x x := by
    intro x
    rw [interimPayment, ← expect_neg]
    refine expect_congr fun η _ => ?_
    by_cases hη : combine i x η j ∈ Cj <;> simp [hη, hbdef, sideBet]
  have ej : ∀ y, expect (𝒯.belief j y) (fun η =>
      (typeEvent i Ci).indicator b (combine j y η)) =
      interimPayment 𝒯 (sideBet i j Ci Cj E (p / (1 - p)) 1) j y y := by
    intro y
    refine expect_congr fun η _ => ?_
    by_cases hη : combine j y η i ∈ Ci <;>
      simp [hη, hbdef, sideBet, hij.symm]
    split_ifs <;> simp
  have key := (claim_10_7_no_bet_common_prior ⟨h𝒯.choose, h𝒯.choose_spec⟩ b
    (fun x hx => by rw [ei]; linarith [hl x hx]) fun y hy => by rw [ej]; exact (hr y hy).le).1
  obtain ⟨y₀⟩ := 𝒯.nonempty j
  obtain ⟨η, _, hx⟩ := prob_pos_iff.1 (h.pos_right y₀)
  have h3 := key _ hx
  rw [ei] at h3
  linarith [hl _ hx]

/-! ## Large type spaces -/

omit [DecidableEq ι] in
theorem prob_dirac {X : Type*} (x : X) (E : Set X) [Decidable (x ∈ E)] :
    prob (dirac x) E = if x ∈ E then 1 else 0 := by
  rw [prob, expect_dirac]
  by_cases h : x ∈ E <;> simp [h]

/-- On a type space in which every belief (of finite support) occurs, the conditions of Proposition
10.7 cannot hold for all types. By condition (i) no type of `i` is certain that `τⱼ` is not in `Cⱼ`,
so `Cⱼ` contains all types, and in the same way `Cᵢ`. But types of `i` and `j` which are certain of
the same types of the other agents do not disagree. So the remark on p. 194 (Börgers) that on the
space of all finite types Proposition 10.7 can be applied needs an extra step: the bet must be made
on a part of the type space, and the choices of all other types have to be found.
See the module `DominanceBets`. -/
theorem claim_10_7_belief_complete_no_event {𝒯 : TypeSpace Θ T} (hc : 𝒯.IsBeliefComplete)
    {i j : ι} (hij : i ≠ j) {Ci : Set (T i)} {Cj : Set (T j)} {E : Set (OthersTwo T i j)} {p ε : ℝ}
    (hε : 0 < ε) : ¬ 𝒯.IsBettingEvent i j Ci Cj E p ε := by
  classical
  intro h
  let τ : (k : ι) → T k := fun k => (𝒯.nonempty k).some
  have hbel : ∀ k, ∃ x : T k, 𝒯.belief k x = dirac (others k τ) := fun k =>
    (hc k (𝒯.payoffType k (τ k)) (dirac (others k τ))).imp fun _ h => h.2
  have hprob : ∀ k (x : T k), 𝒯.belief k x = dirac (others k τ) → ∀ F : Set ((k : ι) → T k),
      𝒯.beliefProb k x F = if Function.update τ k x ∈ F then 1 else 0 := by
    intro k x hx F
    rw [TypeSpace.beliefProb, hx, prob_dirac]
    simp only [Set.mem_ofPred_eq, combine_others]
  obtain ⟨x, hx⟩ := hbel i
  obtain ⟨y, hy⟩ := hbel j
  -- `x` thinks it possible that the type of `j` is in `Cj`, and `y` that the type of `i` is in `Ci`
  have hall : ∀ z, z ∈ Ci := by
    intro z
    obtain ⟨y', -, hy'⟩ := hc j (𝒯.payoffType j (τ j)) (dirac (others j (Function.update τ i z)))
    obtain ⟨η, hη, hz⟩ := prob_pos_iff.1 (h.pos_right y')
    rw [hy', mem_support_dirac] at hη
    rw [hη] at hz
    have hz' : combine j y' (others j (Function.update τ i z)) i ∈ Ci := hz
    rwa [combine_ne _ _ _ hij, others_apply, Function.update_self] at hz'
  have hall' : ∀ z, z ∈ Cj := by
    intro z
    obtain ⟨x', -, hx'⟩ := hc i (𝒯.payoffType i (τ i)) (dirac (others i (Function.update τ j z)))
    obtain ⟨η, hη, hz⟩ := prob_pos_iff.1 (h.pos_left x')
    rw [hx', mem_support_dirac] at hη
    rw [hη] at hz
    have hz' : combine i x' (others i (Function.update τ j z)) j ∈ Cj := hz
    rwa [combine_ne _ _ _ hij.symm, others_apply, Function.update_self] at hz'
  have e1 : othersTwo i j (Function.update τ i x) = othersTwo i j τ :=
    funext fun k => Function.update_of_ne k.2.1 _ _
  have e2 : othersTwo i j (Function.update τ j y) = othersTwo i j τ :=
    funext fun k => Function.update_of_ne k.2.2 _ _
  have h1 := h.left_mem x (hall x)
  have h2 := h.right_mem y (hall' y)
  rw [beliefCond_eq, hprob i x hx, hprob i x hx] at h1
  rw [beliefCond_eq, hprob j y hy, hprob j y hy] at h2
  simp only [Set.mem_inter_iff, mem_othersEvent, mem_typeEvent, e1, e2, hall, hall', and_true,
    ↓reduceIte, div_one] at h1 h2
  linarith

/-! ## An example with three agents -/

/-- The lottery on `Bool` which gives `true` with probability `p`. -/
noncomputable def coin (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : Lottery Bool :=
  lotteryOf (fun b => if b then p else 1 - p) (fun b => by cases b <;> simp [h0, h1]) (by simp)

theorem expect_coin {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : Bool → ℝ) :
    expect (coin p h0 h1) f = p * f true + (1 - p) * f false := by
  simp [coin, expect_lotteryOf]

/-- The probability with which the type `x` of agent `i` expects the type `true` of agent 3 (index
`2`): `1/4` for the type `true` of agent 1 and the type `false` of agent 2, `3/4` for the others. -/
noncomputable def betExampleProb (i : Fin 3) (x : Bool) : ℝ :=
  if (i = 0 ↔ x = true) then 1 / 4 else 3 / 4

theorem betExampleProb_mem (i : Fin 3) (x : Bool) :
    0 ≤ betExampleProb i x ∧ betExampleProb i x ≤ 1 := by
  unfold betExampleProb; split_ifs <;> norm_num

/-- A type space with three agents and two types of each agent. All agents are sure that agents 1
and 2 have the type `true`; they have different beliefs about the type of agent 3. -/
noncomputable def betExample : TypeSpace (fun _ : Fin 3 => Bool) (fun _ => Bool) where
  nonempty _ := ⟨true⟩
  payoffType _ := id
  belief i x := (coin (betExampleProb i x) (betExampleProb_mem i x).1
    (betExampleProb_mem i x).2).map fun b => others i fun k => if k = 2 then b else true

theorem expect_betExample (i : Fin 3) (x : Bool) (f : Others (fun _ : Fin 3 => Bool) i → ℝ) :
    expect (betExample.belief i x) f =
      betExampleProb i x * f (others i fun _ => true) +
        (1 - betExampleProb i x) * f (others i fun k => if k = 2 then false else true) := by
  simp only [betExample, expect_map, expect_coin]
  simp

/-- The conditions of Proposition 10.7 hold in the example, with `p = 1/2` and `ε = 1/4`. The types
`true` of agents 1 and 2 bet on the event that agent 3 has the type `true`. -/
theorem betExample_event : betExample.IsBettingEvent 0 1 {true} {true}
    {ρ | ρ ⟨2, by decide⟩ = true} (1 / 2) (1 / 4) := by
  have hb : ∀ i x E, betExample.beliefProb i x E =
      betExampleProb i x * E.indicator (fun _ => 1) (Function.update (fun _ => true) i x) +
      (1 - betExampleProb i x) * E.indicator (fun _ => 1)
        (Function.update (fun k => if k = 2 then false else true) i x) := by
    intro i x E
    rw [TypeSpace.beliefProb, prob, expect_betExample, ← combine_others, ← combine_others]
    rfl
  have h1 : ∀ x, betExample.beliefProb 0 x (typeEvent 1 {true}) = 1 := fun x => by
    rw [hb]; simp
  have h2 : ∀ x, betExample.beliefProb 1 x (typeEvent 0 {true}) = 1 := fun x => by
    rw [hb]; simp
  have h3 : ∀ x, betExample.beliefCond 0 x (othersEvent 0 1 {ρ | ρ ⟨2, by decide⟩ = true})
      (typeEvent 1 {true}) = betExampleProb 0 x := fun x => by
    rw [beliefCond_eq, h1, hb]; simp [othersTwo]
  have h4 : ∀ x, betExample.beliefCond 1 x (othersEvent 0 1 {ρ | ρ ⟨2, by decide⟩ = true})
      (typeEvent 0 {true}) = betExampleProb 1 x := fun x => by
    rw [beliefCond_eq, h2, hb]; simp [othersTwo]
  refine ⟨fun x => ?_, fun x => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [h1]; exact one_pos
  · rw [h2]; exact one_pos
  · obtain rfl : x = true := hx
    rw [h3]; norm_num [betExampleProb]
  · obtain rfl : x = false := by simpa using hx
    rw [h3]; norm_num [betExampleProb]
  · obtain rfl : x = true := hx
    rw [h4]; norm_num [betExampleProb]
  · obtain rfl : x = false := by simpa using hx
    rw [h4]; norm_num [betExampleProb]

/-- With the signs of part (v) of **Proposition 10.7** as printed (Börgers, p. 187) the statement is
false: agent `i` receives a dollar if the types of the others are in `T̂₋ᵢⱼ`, which the types in
`T̂ᵢ` think unlikely. In the example all assumptions hold, with `p = 1/2`, `ε = 1/4`, `cᵢ = 1`, a
constant alternative and no transfers in the given mechanism, but the new mechanism is not Bayesian
incentive-compatible. -/
theorem proposition_10_7_printed_false : ¬ ∀ (u : Fin 3 → Unit → (Fin 3 → Bool) → ℝ)
    (𝒯 : TypeSpace (fun _ : Fin 3 => Bool) (fun _ => Bool)) (q : (Fin 3 → Bool) → Unit)
    (t t' : Fin 3 → (Fin 3 → Bool) → ℝ), IsBayesianIC u 𝒯 q t →
    ∀ (i j : Fin 3), i ≠ j → ∀ (Ci Cj : Set Bool) (E : Set (OthersTwo (fun _ => Bool) i j))
    (p ε c : ℝ), 0 < p → p < 1 → 0 < ε → ε < 1 → E ≠ Set.univ → 𝒯.IsBettingEvent i j Ci Cj E p ε →
    (p - ε) / (1 - (p - ε)) < c → c < (p + ε) / (1 - (p + ε)) →
    (∀ k, k ≠ i → k ≠ j → t' k = t k) →
    (∀ τ, τ i ∈ Ci → τ j ∈ Cj →
      (othersTwo i j τ ∈ E → t' i τ = t i τ - 1 ∧ t' j τ = t j τ + 1) ∧
      (othersTwo i j τ ∉ E → t' i τ = t i τ + c ∧ t' j τ = t j τ - c)) →
    (∀ τ, τ i ∉ Ci ∨ τ j ∉ Cj → t' i τ = t i τ ∧ t' j τ = t j τ) →
    IsBayesianIC u 𝒯 q t' := by
  intro h
  have h1 := h (fun _ _ _ => 0) betExample (fun _ => ()) (fun _ _ => 0)
    (fun k τ => -sideBet (T := fun _ => Bool) 0 1 {true} {true}
      {ρ | ρ ⟨2, by decide⟩ = true} 1 1 k τ)
    (fun i x y => by simp [reportUtility]) 0 1 (by decide) {true} {true} _ (1 / 2) (1 / 4) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ betExample_event (by norm_num)
    (by norm_num) (fun k h0 h1 => by funext τ; simp [sideBet, h0, h1])
    (fun τ h0 h1 => ?_) (fun τ h0 => ?_)
  · have h2 := h1 0 true false
    clear h h1
    simp only [reportUtility, expect_betExample, combine_others] at h2
    simp [sideBet, betExampleProb, othersTwo] at h2
    norm_num at h2
  · intro hu
    have : (fun _ => false) ∈ {ρ : OthersTwo (fun _ : Fin 3 => Bool) 0 1 |
      ρ ⟨2, by decide⟩ = true} := hu ▸ trivial
    simp at this
  · clear h
    simp only [Set.mem_singleton_iff] at h0 h1
    constructor <;> intro hE <;> simp_all [sideBet]
  · simp only [sideBet, not_and_or.2 h0, ↓reduceIte, neg_zero, and_self]

end Borgers.RobustDesign
