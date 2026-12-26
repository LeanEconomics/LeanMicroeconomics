/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersIncentiveCompatibility.CyclicalMonotonicity
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Ex post incentive compatibility and Groves transfers with interdependent values

Sections 9.3 and 9.4 of Börgers, *An Introduction to the Theory of Mechanism Design*
(pp. 158-159 and 162-163), for arbitrary sets of types and arbitrary utility functions
`u i o θ - t` which may depend on the types `θ` of all agents.

* `IsExPostIC`: for every profile of types truth-telling is optimal for each agent if the others are
  truthful. `claim_9_4_beliefs`: this holds if and only if truth-telling is a Bayesian equilibrium
  for every belief about the types of the others, also beliefs with dependent types.
* `claim_9_4_private_values`: with private values ex post incentive compatibility and dominant
  strategy incentive compatibility are the same; `claim_9_4_dominant_expost` and
  `claim_9_4_expost_not_dominant` show that with interdependent values only one direction is true.
* `claim_9_4_expost_implementable`: the characterisations of Chapter 5 apply to every agent and
  every profile of types of the other agents.
* The Groves (VCG) transfers (9.3) and (9.5): `equation_9_4`, `equation_9_6`,
  `claim_9_3_vcg_private`, `claim_9_3_vcg_misaligned` and `claim_9_3_vcg_fails`.
-/

namespace Borgers.VotingInterdependence

variable {I O : Type*} [DecidableEq I] {Θ : I → Type*}

/-- The payoff of agent `i` in the direct mechanism `(q, t)` when the types are `θ` and the reports
are `r`. With interdependent values the utility `u i o θ` depends on all types. -/
def expostPayoff (u : I → O → (∀ j, Θ j) → ℝ) (q : (∀ j, Θ j) → O) (t : I → (∀ j, Θ j) → ℝ)
    (i : I) (θ r : ∀ j, Θ j) : ℝ := u i (q r) θ - t i r

/-- **Ex post incentive compatibility** (Börgers, p. 162): for every realization of all types each
agent finds it in his interest to report truthfully if the others are truthful. -/
def IsExPostIC (u : I → O → (∀ j, Θ j) → ℝ) (q : (∀ j, Θ j) → O) (t : I → (∀ j, Θ j) → ℝ) :
    Prop :=
  ∀ (i : I) (θ : ∀ j, Θ j) (y : Θ i),
    expostPayoff u q t i θ (Function.update θ i y) ≤ expostPayoff u q t i θ θ

/-- Truth-telling is a dominant strategy: it is optimal for all types `θ` and for all reports `r` of
the other agents, true or false. -/
def IsExPostDominant (u : I → O → (∀ j, Θ j) → ℝ) (q : (∀ j, Θ j) → O)
    (t : I → (∀ j, Θ j) → ℝ) : Prop :=
  ∀ (i : I) (θ r : ∀ j, Θ j),
    expostPayoff u q t i θ r ≤ expostPayoff u q t i θ (Function.update r i (θ i))

omit [DecidableEq I] in
/-- Private values: the utility of an agent depends on his own type only (Börgers, p. 155). -/
def IsExPostPrivate (u : I → O → (∀ j, Θ j) → ℝ) : Prop :=
  ∀ (i : I) (o : O) (θ θ' : ∀ j, Θ j), θ i = θ' i → u i o θ = u i o θ'

/-- Dominant strategy incentive compatibility implies ex post incentive compatibility, with
interdependent values as well (Börgers, p. 162). -/
theorem claim_9_4_dominant_expost {u : I → O → (∀ j, Θ j) → ℝ} {q : (∀ j, Θ j) → O}
    {t : I → (∀ j, Θ j) → ℝ} (h : IsExPostDominant u q t) : IsExPostIC u q t := by
  intro i θ y
  have h1 := h i θ (Function.update θ i y)
  rwa [Function.update_idem, Function.update_eq_self] at h1

/-- Section 9.4 (Börgers, p. 162): with private values truth-telling is an ex post equilibrium if
and only if it is a dominant strategy. -/
theorem claim_9_4_private_values {u : I → O → (∀ j, Θ j) → ℝ} (hu : IsExPostPrivate u)
    (q : (∀ j, Θ j) → O) (t : I → (∀ j, Θ j) → ℝ) :
    IsExPostIC u q t ↔ IsExPostDominant u q t := by
  refine ⟨fun h i θ r => ?_, claim_9_4_dominant_expost⟩
  have h1 := h i (Function.update r i (θ i)) (r i)
  rw [Function.update_idem, Function.update_eq_self] at h1
  unfold expostPayoff at h1 ⊢
  rwa [hu i (q r) θ (Function.update r i (θ i)) (by rw [Function.update_self]),
    hu i (q (Function.update r i (θ i))) θ (Function.update r i (θ i))
      (by rw [Function.update_self])]

/-- With interdependent values ex post incentive compatibility does not imply that truth-telling is
a dominant strategy (Börgers, p. 162): two agents, types in `Bool`, the decision is the exclusive
or of the two reports, and both agents want the decision to agree with the true value. -/
theorem claim_9_4_expost_not_dominant :
    ∃ (u : Fin 2 → Bool → (Fin 2 → Bool) → ℝ) (q : (Fin 2 → Bool) → Bool)
      (t : Fin 2 → (Fin 2 → Bool) → ℝ),
      IsExPostIC (Θ := fun _ => Bool) u q t ∧ ¬ IsExPostDominant (Θ := fun _ => Bool) u q t := by
  refine ⟨fun _ o θ => if o = xor (θ 0) (θ 1) then 1 else 0, fun θ => xor (θ 0) (θ 1),
    fun _ _ => 0, fun i θ y => ?_, fun h => ?_⟩
  · simp only [expostPayoff, ↓reduceIte, sub_zero]
    split_ifs <;> norm_num
  · have h1 := h 0 (fun _ => false) ![true, true]
    simp [expostPayoff] at h1
    norm_num at h1

/-- Section 9.4 (Börgers, p. 162): ex post incentive compatibility means that truth-telling is a
Bayesian equilibrium for every belief about the types of the other agents, including beliefs that
are not product measures. The belief `ν` of agent `i` is a probability measure on the profiles of
types; only the types of the others enter, since the own type is replaced by the true type `x`. -/
theorem claim_9_4_beliefs [∀ j, MeasurableSpace (Θ j)] [MeasurableSingletonClass (∀ j, Θ j)]
    (u : I → O → (∀ j, Θ j) → ℝ) (q : (∀ j, Θ j) → O) (t : I → (∀ j, Θ j) → ℝ) :
    IsExPostIC u q t ↔ ∀ (i : I) (ν : MeasureTheory.Measure (∀ j, Θ j))
      [MeasureTheory.IsProbabilityMeasure ν] (x y : Θ i),
      MeasureTheory.Integrable (fun θ => expostPayoff u q t i (Function.update θ i x)
        (Function.update θ i y)) ν →
      MeasureTheory.Integrable (fun θ => expostPayoff u q t i (Function.update θ i x)
        (Function.update θ i x)) ν →
      ∫ θ, expostPayoff u q t i (Function.update θ i x) (Function.update θ i y) ∂ν ≤
        ∫ θ, expostPayoff u q t i (Function.update θ i x) (Function.update θ i x) ∂ν := by
  constructor
  · intro h i ν _ x y h1 h2
    refine MeasureTheory.integral_mono h1 h2 fun θ => ?_
    have h3 := h i (Function.update θ i x) y
    rwa [Function.update_idem] at h3
  · intro h i θ y
    have h1 := h i (MeasureTheory.Measure.dirac θ) (θ i) y
      (MeasureTheory.integrable_dirac (by simp)) (MeasureTheory.integrable_dirac (by simp))
    rwa [MeasureTheory.integral_dirac, MeasureTheory.integral_dirac, Function.update_eq_self] at h1

/-- Ex post incentive compatibility is incentive compatibility in the sense of Chapter 5 for every
agent and every profile of types of the others (Börgers, p. 162). -/
theorem claim_9_4_expost_sections (u : I → O → (∀ j, Θ j) → ℝ) (q : (∀ j, Θ j) → O)
    (t : I → (∀ j, Θ j) → ℝ) :
    IsExPostIC u q t ↔ ∀ (i : I) (θ : ∀ j, Θ j), IncentiveCompatibility.IsIncentiveCompatible
      (fun o x => u i o (Function.update θ i x)) (fun x => q (Function.update θ i x))
      (fun x => t i (Function.update θ i x)) := by
  constructor
  · intro h i θ x y
    have h1 := h i (Function.update θ i x) y
    rwa [Function.update_idem] at h1
  · intro h i θ y
    have h1 := h i θ (θ i) y
    beta_reduce at h1
    rwa [Function.update_eq_self] at h1

/-- Section 9.4 (Börgers, p. 162): the characterisation of implementable decision rules by cyclical
monotonicity carries over. A rule is part of an ex post incentive-compatible mechanism if and only
if it is cyclically monotone in the type of each agent for every profile of types of the others. -/
theorem claim_9_4_expost_implementable (u : I → O → (∀ j, Θ j) → ℝ) (q : (∀ j, Θ j) → O) :
    (∃ t, IsExPostIC u q t) ↔ ∀ (i : I) (θ : ∀ j, Θ j), IncentiveCompatibility.CyclicallyMonotone
      (fun o x => u i o (Function.update θ i x)) (fun x => q (Function.update θ i x)) := by
  constructor
  · rintro ⟨t, ht⟩ i θ
    exact (IncentiveCompatibility.proposition_5_2 _ _).1
      ⟨_, (claim_9_4_expost_sections u q t).1 ht i θ⟩
  · intro h
    -- the transfers of agent `i` are chosen for each profile of types of the others, represented by
    -- the class of profiles which differ from it at most in the component `i`
    let r : I → (∀ j, Θ j) → (∀ j, Θ j) → Prop := fun i θ θ' => ∀ j, j ≠ i → θ j = θ' j
    let S : ∀ i, Setoid (∀ j, Θ j) := fun i =>
      ⟨r i, fun _ _ _ => rfl, fun h j hj => (h j hj).symm,
        fun h h' j hj => (h j hj).trans (h' j hj)⟩
    let ρ : I → (∀ j, Θ j) → (∀ j, Θ j) := fun i θ => (Quotient.mk (S i) θ).out
    have hρ : ∀ i θ x, Function.update (ρ i θ) i x = Function.update θ i x := by
      intro i θ x
      funext j
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        exact (Quotient.exact (Quotient.out_eq (Quotient.mk (S i) θ)) : r i _ _) j hj
    have hρ' : ∀ i θ x, ρ i (Function.update θ i x) = ρ i θ := by
      intro i θ x
      refine congrArg Quotient.out (Quotient.sound ?_)
      exact fun j hj => Function.update_of_ne hj _ _
    choose T hT using fun i θ => (IncentiveCompatibility.proposition_5_2 _ _).2 (h i θ)
    refine ⟨fun i θ => T i (ρ i θ) (θ i), (claim_9_4_expost_sections _ _ _).2 fun i θ x y => ?_⟩
    have h1 := hT i (ρ i θ) x y
    simpa only [hρ, hρ', Function.update_self] using h1

variable [Fintype I]

/-- The transfers (9.5) (Börgers, p. 159): agent `i` pays `τ i r` minus the utilities of the other
agents, evaluated at the reports. With private values this is the transfer rule (9.3). -/
def expostGroves (u : I → O → (∀ j, Θ j) → ℝ) (q : (∀ j, Θ j) → O) (τ : I → (∀ j, Θ j) → ℝ)
    (i : I) (r : ∀ j, Θ j) : ℝ := -∑ j ∈ Finset.univ.erase i, u j (q r) r + τ i r

/-- The rule `q` is first best: it maximizes the sum of the utilities for every profile of types
(Börgers, p. 158). -/
def IsExPostEfficient (u : I → O → (∀ j, Θ j) → ℝ) (q : (∀ j, Θ j) → O) : Prop :=
  ∀ θ o, ∑ j, u j o θ ≤ ∑ j, u j (q θ) θ

/-- **Display (9.6)** (Börgers, p. 159): the utility of agent `i` with the transfers (9.5) when the
types are `θ` and he reports `y`. -/
theorem equation_9_6 (u : I → O → (∀ j, Θ j) → ℝ) (q : (∀ j, Θ j) → O)
    {τ : I → (∀ j, Θ j) → ℝ} (hτ : ∀ i θ y, τ i (Function.update θ i y) = τ i θ) (i : I)
    (θ : ∀ j, Θ j) (y : Θ i) :
    expostPayoff u q (expostGroves u q τ) i θ (Function.update θ i y) =
      u i (q (Function.update θ i y)) θ +
        ∑ j ∈ Finset.univ.erase i, u j (q (Function.update θ i y)) (Function.update θ i y) -
        τ i θ := by
  unfold expostPayoff expostGroves
  rw [hτ]
  ring

/-- Text after (9.6) (Börgers, p. 159): the utility of agent `i` is true welfare at the decision
that follows his report, plus the difference between the perceived and the true utilities of the
other agents, minus a term he cannot influence. The second term is the reason why his utility is no
longer aligned with true welfare. -/
theorem claim_9_3_vcg_misaligned (u : I → O → (∀ j, Θ j) → ℝ) (q : (∀ j, Θ j) → O)
    {τ : I → (∀ j, Θ j) → ℝ} (hτ : ∀ i θ y, τ i (Function.update θ i y) = τ i θ) (i : I)
    (θ : ∀ j, Θ j) (y : Θ i) :
    expostPayoff u q (expostGroves u q τ) i θ (Function.update θ i y) =
      ∑ j, u j (q (Function.update θ i y)) θ +
        ∑ j ∈ Finset.univ.erase i, (u j (q (Function.update θ i y)) (Function.update θ i y) -
          u j (q (Function.update θ i y)) θ) - τ i θ := by
  rw [equation_9_6 u q hτ, Finset.sum_sub_distrib,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  ring

/-- **Display (9.4)** (Börgers, p. 159): with private values the utility of agent `i` with the
transfers (9.3) is true welfare at the decision that follows his report, minus a term he cannot
influence. -/
theorem equation_9_4 {u : I → O → (∀ j, Θ j) → ℝ} (hu : IsExPostPrivate u) (q : (∀ j, Θ j) → O)
    {τ : I → (∀ j, Θ j) → ℝ} (hτ : ∀ i θ y, τ i (Function.update θ i y) = τ i θ) (i : I)
    (θ : ∀ j, Θ j) (y : Θ i) :
    expostPayoff u q (expostGroves u q τ) i θ (Function.update θ i y) =
      ∑ j, u j (q (Function.update θ i y)) θ - τ i θ := by
  rw [claim_9_3_vcg_misaligned u q hτ, add_eq_left.2]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [hu j _ (Function.update θ i y) θ (Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _),
    sub_self]

/-- Text after (9.4) (Börgers, p. 159): with private values and a first best rule the VCG mechanism
is ex post incentive-compatible, and hence truth-telling is a dominant strategy. -/
theorem claim_9_3_vcg_private {u : I → O → (∀ j, Θ j) → ℝ} (hu : IsExPostPrivate u)
    {q : (∀ j, Θ j) → O} (hq : IsExPostEfficient u q) {τ : I → (∀ j, Θ j) → ℝ}
    (hτ : ∀ i θ y, τ i (Function.update θ i y) = τ i θ) :
    IsExPostIC u q (expostGroves u q τ) ∧ IsExPostDominant u q (expostGroves u q τ) := by
  have h : IsExPostIC u q (expostGroves u q τ) := by
    intro i θ y
    have h1 := equation_9_4 hu q hτ i θ y
    have h2 := equation_9_4 hu q hτ i θ (θ i)
    rw [Function.update_eq_self] at h2
    rw [h1, h2]
    exact sub_le_sub_right (hq θ _) _
  exact ⟨h, (claim_9_4_private_values hu _ _).1 h⟩

/-- The utilities of the example of Section 9.2 (Börgers, p. 156) as a model with two agents: the
type of agent 1 (index `0`) is `(θ₁, θ₂)`, the type of agent 2 plays no role, `true` is the
alternative `a`. -/
noncomputable def expostExampleUtility (i : Fin 2) (o : Bool) (θ : Fin 2 → ℝ × ℝ) : ℝ :=
  if o then (if i = 0 then (θ 0).1 else (θ 0).2) else 1 / 2

omit [DecidableEq I] [Fintype I] in
/-- Text after (9.6) (Börgers, p. 159): the generalized VCG transfers (9.5) need not make a first
best rule incentive-compatible. In the example of Section 9.2 they do so for no first best rule and
no functions `τ`: with the signal `(3/10, 1/10)` agent 1 gains by the report `(3/10, 1)`. -/
theorem claim_9_3_vcg_fails {q : (Fin 2 → ℝ × ℝ) → Bool}
    (hq : IsExPostEfficient (Θ := fun _ => ℝ × ℝ) expostExampleUtility q)
    {τ : Fin 2 → (Fin 2 → ℝ × ℝ) → ℝ} (hτ : ∀ i θ y, τ i (Function.update θ i y) = τ i θ) :
    expostPayoff (Θ := fun _ => ℝ × ℝ) expostExampleUtility q
        (expostGroves expostExampleUtility q τ) 0 (fun _ => (3 / 10, 1 / 10))
        (fun _ => (3 / 10, 1 / 10)) <
      expostPayoff (Θ := fun _ => ℝ × ℝ) expostExampleUtility q
        (expostGroves expostExampleUtility q τ) 0 (fun _ => (3 / 10, 1 / 10))
        (Function.update (fun _ => (3 / 10, 1 / 10)) 0 (3 / 10, 1)) := by
  have h1 : q (fun _ => (3 / 10, 1 / 10)) = false := by
    by_contra h
    have h2 := hq (fun _ => (3 / 10, 1 / 10)) false
    rw [Bool.eq_true_of_not_eq_false h] at h2
    norm_num [Fin.sum_univ_two, expostExampleUtility] at h2
  have h2 : q (Function.update (fun _ => (3 / 10, 1 / 10)) 0 (3 / 10, 1)) = true := by
    by_contra h
    have h2 := hq (Function.update (fun _ => (3 / 10, 1 / 10)) 0 (3 / 10, 1)) true
    rw [Bool.eq_false_iff.2 h] at h2
    norm_num [Fin.sum_univ_two, expostExampleUtility] at h2
  have e : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  unfold expostPayoff expostGroves
  rw [hτ, h1, h2, e]
  norm_num [expostExampleUtility]
  linarith

end Borgers.VotingInterdependence
