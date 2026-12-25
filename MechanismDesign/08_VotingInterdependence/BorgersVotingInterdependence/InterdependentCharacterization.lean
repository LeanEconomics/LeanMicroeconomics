/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersIncentiveCompatibility.RevenueEquivalence
import BorgersVotingInterdependence.InterdependentInstances

/-!
# All Bayesian incentive-compatible mechanisms with interdependent values

Section 9.4 of Börgers, *An Introduction to the Theory of Mechanism Design* (p. 162), and the two
extensions of the example mentioned on p. 157. The model is that of Section 9.3, with independent
signals and utility linear in the own signal, so that the results of Chapter 5 apply to every agent
at the interim stage.

* `claim_9_4_convex`: interim expected utilities are convex functions of the type.
* `claim_9_4_determined`: they are determined by the decision rule up to a constant, and so are the
  interim expected transfers.
* `claim_9_4_implementable`: a decision rule is part of a Bayesian incentive-compatible mechanism if
  and only if for every agent the interim probabilities, multiplied by the weights of his own
  signals, are a subgradient of a convex function.
* `claim_9_2_irrelevant_component`: the impossibility result for an agent who observes a signal
  about `b` which matters for the others but not for himself, and a signal about `a` which matters
  for himself.
* `claim_9_2_no_own_relevance`: if no signal of an agent matters for his own utility, then transfers
  can make every agent indifferent between all reports, and every decision rule, also a first best
  one, is Bayesian incentive-compatible. The first extension on p. 157 is therefore false for
  agents of this kind; some part of the signal has to matter for the agent himself.
-/

namespace Borgers.VotingInterdependence

open Function MeasureTheory

variable {I A : Type*} [Fintype A] [Fintype I] [DecidableEq I] {μ : I → Measure (A → ℝ)}
  [∀ i, IsProbabilityMeasure (μ i)]

/-- **Interim expected utilities are convex** (Börgers, p. 162). -/
theorem claim_9_4_convex (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ interdependentCube A) {α : I → A → I → ℝ}
    {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q) {t : I → (I → A → ℝ) → ℝ}
    (ht : IsInterdependentTransfer μ t) (h : IsInterdependentBIC μ α q t) (i : I) :
    ConvexOn ℝ (interdependentCube A) fun x => interdependentInterim μ α q t i x x := by
  have h1 := (interdependentTruthful_iff _ _ _).1 ((interdependentBIC_iff hμ hq ht).1 h i)
  exact IncentiveCompatibility.claim_5_5_utility_convex interdependentCube_convex h1 _
    fun θ => interdependentInterim_eq hμ hq ht i θ.1 θ.2

/-- **Interim expected utilities are determined by the decision rule up to a constant** (Börgers,
p. 162): if two transfer rules make the same decision rule Bayesian incentive-compatible, then for
every agent the interim expected transfers differ by a constant, and the interim expected utilities
differ by the same constant. -/
theorem claim_9_4_determined (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ interdependentCube A) {α : I → A → I → ℝ}
    {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q) {t t' : I → (I → A → ℝ) → ℝ}
    (ht : IsInterdependentTransfer μ t) (ht' : IsInterdependentTransfer μ t')
    (h : IsInterdependentBIC μ α q t) (h' : IsInterdependentBIC μ α q t') (i : I) :
    ∃ τ : ℝ, ∀ x ∈ interdependentCube A,
      ∫ θ, t' i (update θ i x) ∂Measure.pi μ = ∫ θ, t i (update θ i x) ∂Measure.pi μ + τ ∧
        interdependentInterim μ α q t' i x x = interdependentInterim μ α q t i x x - τ := by
  have h1 := (interdependentTruthful_iff _ _ _).1 ((interdependentBIC_iff hμ hq ht).1 h i)
  have h2 := (interdependentTruthful_iff _ _ _).1 ((interdependentBIC_iff hμ hq ht').1 h' i)
  have hconv : ∀ p : A → ℝ, ConvexOn ℝ (interdependentCube A) fun z => ∑ k, p k * z k := by
    refine fun p => ⟨interdependentCube_convex, fun x _ y _ a b _ _ _ => le_of_eq ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hcont : ∀ p : A → ℝ, ContinuousOn (fun z : A → ℝ => ∑ k, p k * z k)
      (interdependentCube A) := fun p =>
    (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k)).continuousOn
  obtain ⟨τ, hτ⟩ := (IncentiveCompatibility.proposition_5_8 interdependentCube_convex
    (u := fun (p : A → ℝ) z => ∑ k, p k * z k) hconv hcont h1 _).1 h2
  refine ⟨τ, fun x hx => ?_⟩
  have h3 := hτ ⟨x, hx⟩
  simp only [interdependentPayment] at h3
  constructor
  · linarith
  · rw [interdependentInterim_eq hμ hq ht i x hx, interdependentInterim_eq hμ hq ht' i x hx]
    simp only [interdependentPayment]
    linarith

/-- **Characterization of the implementable decision rules** (Börgers, p. 162): a decision rule is
part of a Bayesian incentive-compatible mechanism if and only if at the interim level it generates
for every agent a subgradient of a convex function. The subgradient at the type `x` is the vector of
the interim probabilities multiplied by the weights of the own signals. -/
theorem claim_9_4_implementable (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ interdependentCube A)
    {α : I → A → I → ℝ} {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q) :
    (∃ t, IsInterdependentTransfer μ t ∧ IsInterdependentBIC μ α q t) ↔
      ∀ i, ∃ U : (A → ℝ) → ℝ, ConvexOn ℝ (interdependentCube A) U ∧
        ∀ x ∈ interdependentCube A, IncentiveCompatibility.IsSubgradientOn U (interdependentCube A)
          (fun k => α i k i * interdependentProb μ q i x k) x := by
  constructor
  · rintro ⟨t, ht, h⟩ i
    have h1 := (interdependentTruthful_iff _ _ _).1 ((interdependentBIC_iff hμ hq ht).1 h i)
    refine ⟨fun x => interdependentInterim μ α q t i x x, claim_9_4_convex hμ hq ht h i, ?_⟩
    exact fun x hx => (IncentiveCompatibility.equation_5_19 _ _ _
      fun θ => interdependentInterim_eq hμ hq ht i θ.1 θ.2).1 h1 ⟨x, hx⟩
  · intro h
    choose U _ hU using h
    -- the transfer of agent `i` depends on his own report only
    let T : I → (A → ℝ) → ℝ := fun i y => ∑ k, α i k i * interdependentProb μ q i y k * y k - U i y
    let t : I → (I → A → ℝ) → ℝ := fun i θ => T i (θ i) +
      ∑ k, ∫ θ', q (update θ' i (θ i)) k * interdependentOthers α i k θ' ∂Measure.pi μ
    have ht : IsInterdependentTransfer μ t := by
      intro i y _
      simp only [t, update_self]
      exact integrable_const _
    have hpay : ∀ i y, interdependentPayment μ α q t i y = T i y := by
      intro i y
      simp only [interdependentPayment, t, update_self]
      simp
    refine ⟨t, ht, (interdependentBIC_iff hμ hq ht).2 fun i => ?_⟩
    refine (interdependentTruthful_iff _ _ _).2 ?_
    simp only [hpay]
    exact IncentiveCompatibility.proposition_5_3_transfer
      (Θ := interdependentCube A) (fun x k => α i k i * interdependentProb μ q i x k) (U i)
      fun θ => hU i θ.1 θ.2

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- Text of p. 157 (Börgers), first extension of the example: agent `i` observes a signal about `b`
which does not matter for his own utility but matters for welfare, and his signal about `a` matters
for himself. If `a` and `b` are both optimal at some interior profile at which all other
alternatives are worse, then no first best mechanism is Bayesian incentive-compatible. -/
theorem claim_9_2_irrelevant_component (hμ : IsInterdependentPrior μ) {α : I → A → I → ℝ}
    {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q) (hf : IsInterdependentFirstBest α q)
    {i : I} {a b : A} (ha : α i a i ≠ 0) (hb : α i b i = 0)
    (hsb : interdependentWeight α i b ≠ 0) {ω : I → A → ℝ}
    (hω : ∀ j k, ω j k ∈ Set.Ioo (0 : ℝ) 1)
    (htie : interdependentWelfare α a ω = interdependentWelfare α b ω)
    (htop : ∀ k, k ≠ a → k ≠ b → interdependentWelfare α k ω < interdependentWelfare α a ω)
    (hgen : ∀ k, k ≠ a → k ≠ b →
      (∃ j, j ≠ i ∧ (interdependentWeight α j a ≠ 0 ∨ interdependentWeight α j k ≠ 0)) ∧
      ∃ j, j ≠ i ∧ (interdependentWeight α j b ≠ 0 ∨ interdependentWeight α j k ≠ 0))
    {t : I → (I → A → ℝ) → ℝ} (ht : IsInterdependentTransfer μ t) :
    ¬ IsInterdependentBIC μ α q t := by
  refine proposition_9_1_primitive hμ hq hf ?_ hω htie htop hgen ht
  rw [hb, zero_mul]
  exact mul_ne_zero ha hsb

/-- Text of p. 157 (Börgers), a limit of the first extension of the example: if the signals of every
agent matter for the utilities of the other agents only, then every decision rule, and in particular
a first best one, is part of a Bayesian incentive-compatible mechanism. The transfers make every
agent indifferent between all reports. -/
theorem claim_9_2_no_own_relevance (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ interdependentCube A)
    {α : I → A → I → ℝ} (hα : ∀ i k, α i k i = 0) {q : (I → A → ℝ) → A → ℝ}
    (hq : IsInterdependentRule q) :
    ∃ t, IsInterdependentTransfer μ t ∧ IsInterdependentBIC μ α q t := by
  refine (claim_9_4_implementable hμ hq).2 fun i =>
    ⟨fun _ => 0, convexOn_const 0 interdependentCube_convex, fun x _ z _ => ?_⟩
  simp [hα]

/-- The weights of an instance of `claim_9_2_no_own_relevance` and of
`claim_9_2_irrelevant_component`: two agents and two alternatives. If `c` is the weight of the
signal of agent 1 about the first alternative in his own utility, all other weights of own signals
are zero and all weights of signals for the other agent are one. -/
def interdependentWeightsForeign (c : ℝ) (j : Fin 2) (k : Fin 2) (i : Fin 2) : ℝ :=
  if j = i then (if j = 0 ∧ k = 0 then c else 0) else 1

/-- An instance for p. 157 (Börgers) with uniformly distributed signals. If no signal matters for
the agent who observes it, some first best rule is part of a Bayesian incentive-compatible
mechanism. If the signal of agent 1 about the first alternative has the weight 1 in his own utility,
no first best rule is. -/
theorem claim_9_2_extension_instance :
    (∃ q t, IsInterdependentRule q ∧
      IsInterdependentFirstBest (interdependentWeightsForeign 0) q ∧
      IsInterdependentTransfer (fun _ : Fin 2 => interdependentUniform (Fin 2)) t ∧
      IsInterdependentBIC (fun _ : Fin 2 => interdependentUniform (Fin 2))
        (interdependentWeightsForeign 0) q t) ∧
    ∀ q t, IsInterdependentRule q →
      IsInterdependentFirstBest (interdependentWeightsForeign 1) q →
      IsInterdependentTransfer (fun _ : Fin 2 => interdependentUniform (Fin 2)) t →
      ¬ IsInterdependentBIC (fun _ : Fin 2 => interdependentUniform (Fin 2))
        (interdependentWeightsForeign 1) q t := by
  have hμ := interdependentUniform_prior (Fin 2) (Fin 2)
  have := interdependentUniform_prob (Fin 2)
  constructor
  · obtain ⟨q, hq, hf, -⟩ := exists_interdependentFirstBest (interdependentWeightsForeign 0)
    obtain ⟨t, ht, h⟩ := claim_9_2_no_own_relevance hμ.ae_mem
      (α := interdependentWeightsForeign 0) (fun i k => by simp [interdependentWeightsForeign]) hq
    exact ⟨q, t, hq, hf, ht, h⟩
  · intro q t hq hf ht
    have e : ∀ j k, interdependentWeight (interdependentWeightsForeign 1) j k =
        if j = 0 ∧ k = 0 then 2 else 1 := by
      intro j k
      fin_cases j <;> fin_cases k <;>
        norm_num [interdependentWeight, interdependentWeightsForeign, Fin.sum_univ_two]
    refine claim_9_2_irrelevant_component hμ hq hf (i := 0) (a := 0) (b := 1)
      (by norm_num [interdependentWeightsForeign]) (by norm_num [interdependentWeightsForeign])
      (by rw [e]; norm_num) (ω := fun _ k => if k = 0 then 1 / 3 else 1 / 2) ?_ ?_ ?_ ?_ ht
    · intro _ k
      split_ifs <;> constructor <;> norm_num
    · rw [interdependentWelfare_eq, interdependentWelfare_eq]
      norm_num [Fin.sum_univ_two, e]
    · intro k h0 h1
      fin_cases k
      · exact absurd rfl h0
      · exact absurd rfl h1
    · intro k h0 h1
      fin_cases k
      · exact absurd rfl h0
      · exact absurd rfl h1

end Borgers.VotingInterdependence
