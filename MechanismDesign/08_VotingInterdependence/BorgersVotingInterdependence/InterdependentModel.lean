/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersVotingInterdependence.InterdependentGradients
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The model with interdependent values

Section 9.3 of Börgers, *An Introduction to the Theory of Mechanism Design* (pp. 158-159): finitely
many agents `i : I` and alternatives `k : A`. Agent `j` observes the signal `θ j` in `[0, 1]^A`, and
the signals of different agents are independent with distributions `μ j`. The utility of agent `i`
from the alternative `k` is `∑ j, α j k i * θ j k`, where `α j k i` is the book's weight of the
signal of agent `j` in the utility of agent `i` (display (9.2)).

* The definitions: `interdependentValue`, `IsInterdependentRule`, `IsInterdependentTransfer`, the
  interim probabilities `interdependentProb`, the interim utility `interdependentInterim`, Bayesian
  incentive compatibility `IsInterdependentBIC` and `IsInterdependentFirstBest`.
* `interdependentInterim_eq` and `interdependentBIC_iff`: at the interim stage every agent `i` has
  linear utility with the weights `α i k i` of his own signal.
* `interdependentFirstBest_truthful`: a first best rule, without transfers, is incentive-compatible
  for an agent whose utility is social welfare. This is the second half of the proof of
  Proposition 9.1 (p. 161).
* `exists_interdependentFirstBest`: a deterministic measurable first best rule exists.

**Conventions.** Mechanisms are functions on all of `(I → A → ℝ)`; only their values at profiles in
the cube matter. The book does not mention measurability: decision rules are measurable, and
transfers have interim expected values.
-/

namespace Borgers.VotingInterdependence

open Function MeasureTheory

variable {I A : Type*}

/-- **Display (9.2)** (Börgers, p. 158): the utility of agent `i` from the alternative `k`, before
transfers, if the signals are `θ`. The number `α j k i` is the weight of component `k` of the signal
of agent `j`. -/
def interdependentValue [Fintype I] (α : I → A → I → ℝ) (i : I) (k : A) (θ : I → A → ℝ) : ℝ :=
  ∑ j, α j k i * θ j k

/-- The weight of component `k` of the signal of agent `i` in the social welfare function
(Börgers, p. 160). -/
def interdependentWeight [Fintype I] (α : I → A → I → ℝ) (i : I) (k : A) : ℝ := ∑ j, α i k j

/-- Social welfare, the sum of all utilities, from the alternative `k` (Börgers, p. 158). -/
def interdependentWelfare [Fintype I] (α : I → A → I → ℝ) (k : A) (θ : I → A → ℝ) : ℝ :=
  ∑ i, interdependentValue α i k θ

theorem interdependentWelfare_eq [Fintype I] (α : I → A → I → ℝ) (k : A) (θ : I → A → ℝ) :
    interdependentWelfare α k θ = ∑ j, interdependentWeight α j k * θ j k := by
  unfold interdependentWelfare interdependentValue interdependentWeight
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]

/-- A profile of signals in the cube `[0, 1]^{NK}`. The book prints `[0, 1]^{IK}`, although `I` is
the set of agents. -/
def IsInterdependentProfile (θ : I → A → ℝ) : Prop := ∀ i, θ i ∈ interdependentCube A

theorem interdependentProfile_update [DecidableEq I] {θ : I → A → ℝ}
    (hθ : IsInterdependentProfile θ) (i : I) {y : A → ℝ} (hy : y ∈ interdependentCube A) :
    IsInterdependentProfile (update θ i y) := by
  intro j
  rcases eq_or_ne j i with rfl | h
  · rwa [update_self]
  · rw [update_of_ne h]
    exact hθ j

/-- A decision rule (Börgers, p. 158) is a measurable function which assigns a probability
distribution over the alternatives to every profile of signals. -/
structure IsInterdependentRule [Fintype A] (q : (I → A → ℝ) → A → ℝ) : Prop where
  measurable : Measurable q
  nonneg : ∀ θ, IsInterdependentProfile θ → ∀ k, 0 ≤ q θ k
  sum_one : ∀ θ, IsInterdependentProfile θ → ∑ k, q θ k = 1

theorem IsInterdependentRule.le_one [Fintype A] {q : (I → A → ℝ) → A → ℝ}
    (hq : IsInterdependentRule q) {θ : I → A → ℝ} (hθ : IsInterdependentProfile θ) (k : A) :
    q θ k ≤ 1 :=
  (Finset.single_le_sum (fun l _ => hq.nonneg θ hθ l) (Finset.mem_univ k)).trans_eq
    (hq.sum_one θ hθ)

/-- A decision rule is **first best** (Börgers, p. 158) if for every profile of signals it gives
positive probability only to alternatives that maximize the sum of the utilities. -/
def IsInterdependentFirstBest [Fintype I] (α : I → A → I → ℝ) (q : (I → A → ℝ) → A → ℝ) : Prop :=
  ∀ θ, IsInterdependentProfile θ → ∀ k, 0 < q θ k →
    ∀ l, interdependentWelfare α l θ ≤ interdependentWelfare α k θ

variable [Fintype I] [DecidableEq I]

/-- The interim probability `Q^i_k` (Börgers, p. 159): the probability of the alternative `k` if
agent `i` reports `y` and the others are truthful. -/
noncomputable def interdependentProb (μ : I → Measure (A → ℝ)) (q : (I → A → ℝ) → A → ℝ) (i : I)
    (y : A → ℝ) (k : A) : ℝ := ∫ θ, q (update θ i y) k ∂Measure.pi μ

/-- The transfers have interim expected values `T^i` (Börgers, p. 159), for every report. -/
def IsInterdependentTransfer (μ : I → Measure (A → ℝ)) (t : I → (I → A → ℝ) → ℝ) : Prop :=
  ∀ i, ∀ y ∈ interdependentCube A, Integrable (fun θ => t i (update θ i y)) (Measure.pi μ)

variable [Fintype A]

/-- The interim expected utility of agent `i` if his signal is `x`, he reports `y`, and the others
are truthful (Börgers, p. 159). -/
noncomputable def interdependentInterim (μ : I → Measure (A → ℝ)) (α : I → A → I → ℝ)
    (q : (I → A → ℝ) → A → ℝ) (t : I → (I → A → ℝ) → ℝ) (i : I) (x y : A → ℝ) : ℝ :=
  ∫ θ, (∑ k, q (update θ i y) k * interdependentValue α i k (update θ i x) -
    t i (update θ i y)) ∂Measure.pi μ

/-- **Bayesian incentive compatibility** (Börgers, p. 159): no agent `i` with a signal `x` gains in
expectation by reporting another signal `y`. -/
def IsInterdependentBIC (μ : I → Measure (A → ℝ)) (α : I → A → I → ℝ)
    (q : (I → A → ℝ) → A → ℝ) (t : I → (I → A → ℝ) → ℝ) : Prop :=
  ∀ i, ∀ x ∈ interdependentCube A, ∀ y ∈ interdependentCube A,
    interdependentInterim μ α q t i x y ≤ interdependentInterim μ α q t i x x

/-- The part of the utility of agent `i` from the alternative `k` which comes from the signals of
the other agents. -/
def interdependentOthers (α : I → A → I → ℝ) (i : I) (k : A) (θ : I → A → ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, α j k i * θ j k

omit [Fintype A] in
theorem interdependentValue_update (α : I → A → I → ℝ) (i : I) (k : A) (θ : I → A → ℝ)
    (x : A → ℝ) : interdependentValue α i k (update θ i x) =
      α i k i * x k + interdependentOthers α i k θ := by
  unfold interdependentValue interdependentOthers
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), update_self]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The effective payment of agent `i` for the report `y`: the interim expected transfer minus the
expected utility from the signals of the others. -/
noncomputable def interdependentPayment (μ : I → Measure (A → ℝ)) (α : I → A → I → ℝ)
    (q : (I → A → ℝ) → A → ℝ) (t : I → (I → A → ℝ) → ℝ) (i : I) (y : A → ℝ) : ℝ :=
  ∫ θ, t i (update θ i y) ∂Measure.pi μ -
    ∑ k, ∫ θ, q (update θ i y) k * interdependentOthers α i k θ ∂Measure.pi μ

variable {μ : I → Measure (A → ℝ)} [∀ i, IsProbabilityMeasure (μ i)]

omit [DecidableEq I] [Fintype A] in
/-- Almost every profile lies in the cube if almost every signal of every agent does. -/
theorem interdependentProfile_ae (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ interdependentCube A) :
    ∀ᵐ θ ∂Measure.pi μ, IsInterdependentProfile θ :=
  ae_all_iff.2 fun i => (Measure.tendsto_eval_ae_ae (μ := μ) (i := i)).eventually (hμ i)

omit [Fintype I] [DecidableEq I] [Fintype A] [∀ i, IsProbabilityMeasure (μ i)] in
theorem interdependentSignal_measurable (j : I) (k : A) :
    Measurable fun θ : I → A → ℝ => θ j k :=
  (measurable_pi_apply k).comp (measurable_pi_apply j)

omit [Fintype I] [∀ i, IsProbabilityMeasure (μ i)] in
theorem interdependentRule_measurable {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q)
    (i : I) (y : A → ℝ) (k : A) : Measurable fun θ : I → A → ℝ => q (update θ i y) k :=
  (measurable_pi_iff.1 hq.measurable k).comp (measurable_pi_iff.2 fun j => by
    rcases eq_or_ne j i with rfl | h
    · simp only [update_self]
      exact measurable_const
    · simp only [update_of_ne h]
      exact measurable_pi_apply j)

theorem interdependentProb_integrable (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ interdependentCube A)
    {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q) (i : I) {y : A → ℝ}
    (hy : y ∈ interdependentCube A) (k : A) :
    Integrable (fun θ => q (update θ i y) k) (Measure.pi μ) := by
  refine Integrable.of_bound (interdependentRule_measurable hq i y k).aestronglyMeasurable 1 ?_
  filter_upwards [interdependentProfile_ae hμ] with θ hθ
  have hθ' := interdependentProfile_update hθ i hy
  rw [Real.norm_eq_abs, abs_of_nonneg (hq.nonneg _ hθ' k)]
  exact hq.le_one hθ' k

omit [Fintype A] [∀ i, IsProbabilityMeasure (μ i)] in
theorem interdependentOthers_measurable (α : I → A → I → ℝ) (i : I) (k : A) :
    Measurable (interdependentOthers α i k) :=
  Finset.measurable_sum _ fun j _ =>
    (interdependentSignal_measurable j k).const_mul _

omit [Fintype A] [∀ i, IsProbabilityMeasure (μ i)] in
theorem interdependentOthers_abs_le (α : I → A → I → ℝ) (i : I) (k : A) {θ : I → A → ℝ}
    (hθ : IsInterdependentProfile θ) :
    |interdependentOthers α i k θ| ≤ ∑ j ∈ Finset.univ.erase i, |α j k i| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (hθ j k).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (hθ j k).2

theorem interdependentOthers_integrable (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ interdependentCube A)
    {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q) (α : I → A → I → ℝ) (i : I)
    {y : A → ℝ} (hy : y ∈ interdependentCube A) (k : A) :
    Integrable (fun θ => q (update θ i y) k * interdependentOthers α i k θ) (Measure.pi μ) := by
  refine Integrable.of_bound ((interdependentRule_measurable hq i y k).mul
    (interdependentOthers_measurable α i k)).aestronglyMeasurable
    (∑ j ∈ Finset.univ.erase i, |α j k i|) ?_
  filter_upwards [interdependentProfile_ae hμ] with θ hθ
  have hθ' := interdependentProfile_update hθ i hy
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq.nonneg _ hθ' k)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hq.le_one hθ' k)).trans
    (interdependentOthers_abs_le α i k hθ)

/-- The interim expected utility is linear in the own signal, with the slopes
`α i k i * Q^i_k y` (Börgers, p. 160, before (9.7), and p. 162). -/
theorem interdependentInterim_eq (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ interdependentCube A)
    {α : I → A → I → ℝ} {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q)
    {t : I → (I → A → ℝ) → ℝ} (ht : IsInterdependentTransfer μ t) (i : I) (x : A → ℝ)
    {y : A → ℝ} (hy : y ∈ interdependentCube A) :
    interdependentInterim μ α q t i x y =
      ∑ k, α i k i * interdependentProb μ q i y k * x k - interdependentPayment μ α q t i y := by
  have h1 : ∀ k, Integrable (fun θ => α i k i * x k * q (update θ i y) k) (Measure.pi μ) :=
    fun k => (interdependentProb_integrable hμ hq i hy k).const_mul _
  have h2 := interdependentOthers_integrable hμ hq α i hy
  have e : ∀ θ : I → A → ℝ, ∑ k, q (update θ i y) k * interdependentValue α i k (update θ i x) -
      t i (update θ i y) = (∑ k, α i k i * x k * q (update θ i y) k +
        ∑ k, q (update θ i y) k * interdependentOthers α i k θ) - t i (update θ i y) := by
    intro θ
    rw [← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [interdependentValue_update]
    ring
  have hF : Integrable (fun θ => ∑ k, α i k i * x k * q (update θ i y) k) (Measure.pi μ) :=
    integrable_finsetSum _ fun k _ => h1 k
  have hG : Integrable (fun θ => ∑ k, q (update θ i y) k * interdependentOthers α i k θ)
      (Measure.pi μ) := integrable_finsetSum _ fun k _ => h2 k
  have hFG : Integrable (fun θ => ∑ k, α i k i * x k * q (update θ i y) k +
      ∑ k, q (update θ i y) k * interdependentOthers α i k θ) (Measure.pi μ) := hF.add hG
  unfold interdependentInterim interdependentPayment
  simp only [e]
  rw [integral_sub hFG (ht i y hy), integral_add hF hG,
    integral_finsetSum _ fun k _ => h1 k, integral_finsetSum _ fun k _ => h2 k]
  have e2 : ∑ k, ∫ θ, α i k i * x k * q (update θ i y) k ∂Measure.pi μ =
      ∑ k, α i k i * interdependentProb μ q i y k * x k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
    unfold interdependentProb
    ring
  rw [e2]
  ring

/-- Bayesian incentive compatibility is truthfulness of every agent `i` as an agent with the linear
utility given by the weights `α i k i` and the interim probabilities. -/
theorem interdependentBIC_iff (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ interdependentCube A)
    {α : I → A → I → ℝ} {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q)
    {t : I → (I → A → ℝ) → ℝ} (ht : IsInterdependentTransfer μ t) :
    IsInterdependentBIC μ α q t ↔ ∀ i, IsInterdependentTruthful (fun k => α i k i)
      (interdependentProb μ q i) (interdependentPayment μ α q t i) := by
  refine forall_congr' fun i => forall₂_congr fun x hx => forall₂_congr fun y hy => ?_
  rw [interdependentInterim_eq hμ hq ht i x hy, interdependentInterim_eq hμ hq ht i x hx]
  exact Iff.rfl

omit [DecidableEq I] in
/-- A first best rule gives at least the welfare of every lottery over the alternatives. -/
theorem interdependentFirstBest_le {α : I → A → I → ℝ} {q : (I → A → ℝ) → A → ℝ}
    (hq : IsInterdependentRule q) (hf : IsInterdependentFirstBest α q) {θ : I → A → ℝ}
    (hθ : IsInterdependentProfile θ) {p : A → ℝ} (hp : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) :
    ∑ k, p k * interdependentWelfare α k θ ≤ ∑ k, q θ k * interdependentWelfare α k θ := by
  obtain ⟨k₀, hk₀⟩ : ∃ k, 0 < q θ k := by
    by_contra h
    have h1 : ∑ k, q θ k ≤ 0 := Finset.sum_nonpos fun k _ => not_lt.1 fun hk => h ⟨k, hk⟩
    linarith [hq.sum_one θ hθ]
  have h1 : ∑ k, p k * interdependentWelfare α k θ ≤ interdependentWelfare α k₀ θ := by
    calc ∑ k, p k * interdependentWelfare α k θ
        ≤ ∑ k, p k * interdependentWelfare α k₀ θ := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hf θ hθ k₀ hk₀ k) (hp k)
      _ = interdependentWelfare α k₀ θ := by rw [← Finset.sum_mul, hp1, one_mul]
  have h2 : ∑ k, q θ k * interdependentWelfare α k θ = interdependentWelfare α k₀ θ := by
    calc ∑ k, q θ k * interdependentWelfare α k θ
        = ∑ k, q θ k * interdependentWelfare α k₀ θ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rcases (hq.nonneg θ hθ k).eq_or_lt with h | h
          · rw [← h, zero_mul, zero_mul]
          · rw [le_antisymm (hf θ hθ k₀ hk₀ k) (hf θ hθ k h k₀)]
      _ = interdependentWelfare α k₀ θ := by rw [← Finset.sum_mul, hq.sum_one θ hθ, one_mul]
  rw [h2]
  exact h1

/-- Proof of Proposition 9.1 (Börgers, p. 161): if the utility of an agent were social welfare, a
first best rule without transfers would be incentive-compatible for him. Hence the interim
probabilities of a first best rule are truthful for the weights of the welfare function. -/
theorem interdependentFirstBest_truthful (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ interdependentCube A)
    {α : I → A → I → ℝ} {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q)
    (hf : IsInterdependentFirstBest α q) (i : I) :
    ∃ T, IsInterdependentTruthful (interdependentWeight α i) (interdependentProb μ q i) T := by
  let α' : I → A → I → ℝ := fun j k _ => interdependentWeight α j k
  have hval : ∀ i k θ, interdependentValue α' i k θ = interdependentWelfare α k θ :=
    fun i k θ => (interdependentWelfare_eq α k θ).symm
  have ht : IsInterdependentTransfer μ (fun (_ : I) (_ : I → A → ℝ) => (0 : ℝ)) :=
    fun i y _ => integrable_zero _ _ _
  have hBIC : IsInterdependentBIC μ α' q (fun _ _ => 0) := by
    intro j x hx y hy
    have hint' : ∀ y ∈ interdependentCube A, Integrable (fun θ =>
        ∑ k, q (update θ j y) k * interdependentValue α' j k (update θ j x) - 0)
          (Measure.pi μ) := by
      intro y hy
      have e : ∀ θ : I → A → ℝ,
          ∑ k, q (update θ j y) k * interdependentValue α' j k (update θ j x) - 0 =
            ∑ k, (α' j k j * x k * q (update θ j y) k +
              q (update θ j y) k * interdependentOthers α' j k θ) := by
        intro θ
        rw [sub_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [interdependentValue_update]
        ring
      simp only [e]
      exact integrable_finsetSum _ fun k _ =>
        ((interdependentProb_integrable hμ hq j hy k).const_mul _).add
          (interdependentOthers_integrable hμ hq α' j hy k)
    refine integral_mono_ae (hint' y hy) (hint' x hx) ?_
    filter_upwards [interdependentProfile_ae hμ] with θ hθ
    have hy' := interdependentProfile_update hθ j hy
    simp only [hval, sub_zero]
    exact interdependentFirstBest_le hq hf (interdependentProfile_update hθ j hx)
      (hq.nonneg _ hy') (hq.sum_one _ hy')
  exact ⟨_, (interdependentBIC_iff hμ hq ht).1 hBIC i⟩

omit [Fintype A] [DecidableEq I] in
theorem interdependentWelfare_measurable (α : I → A → I → ℝ) (k : A) :
    Measurable (interdependentWelfare α k) :=
  Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun j _ =>
    (interdependentSignal_measurable j k).const_mul _

omit [DecidableEq I] in
/-- There is a measurable first best rule which is deterministic: a maximizer of social welfare is
chosen, the first one in some enumeration of the alternatives. -/
theorem exists_interdependentFirstBest [Nonempty A] (α : I → A → I → ℝ) :
    ∃ q : (I → A → ℝ) → A → ℝ, IsInterdependentRule q ∧ IsInterdependentFirstBest α q ∧
      ∀ θ k, q θ k = 0 ∨ q θ k = 1 := by
  classical
  let e := Fintype.equivFin A
  let W := interdependentWelfare α
  let P : A → Set (I → A → ℝ) := fun k =>
    (⋂ l, {θ | W l θ ≤ W k θ}) ∩ ⋂ l, ⋂ _ : e l < e k, {θ | W l θ < W k θ}
  have hPk : ∀ k θ, θ ∈ P k ↔ (∀ l, W l θ ≤ W k θ) ∧ ∀ l, e l < e k → W l θ < W k θ := by
    intro k θ
    simp only [P, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  have hP : ∀ k, MeasurableSet (P k) := fun k =>
    (MeasurableSet.iInter fun l => measurableSet_le (interdependentWelfare_measurable α l)
      (interdependentWelfare_measurable α k)).inter (MeasurableSet.iInter fun l =>
        MeasurableSet.iInter fun _ => measurableSet_lt (interdependentWelfare_measurable α l)
          (interdependentWelfare_measurable α k))
  have huniq : ∀ θ, ∃! k, θ ∈ P k := by
    intro θ
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun k => W k θ) Finset.univ_nonempty
    let S := Finset.univ.filter fun k => ∀ l, W l θ ≤ W k θ
    have hS : S.Nonempty := ⟨m, by simpa [S] using fun l => hm l (Finset.mem_univ l)⟩
    obtain ⟨k, hk, hk'⟩ := Finset.exists_min_image S e hS
    have hk1 : ∀ l, W l θ ≤ W k θ := by simpa [S] using hk
    refine ⟨k, (hPk k θ).2 ⟨hk1, fun l hl => ?_⟩, fun k' hk3 => ?_⟩
    · refine lt_of_le_of_ne (hk1 l) fun h => ?_
      have : l ∈ S := by simpa [S] using fun l' => (hk1 l').trans_eq h.symm
      exact absurd (hk' l this) (not_le.2 hl)
    · have hk2 := (hPk k' θ).1 hk3
      have hk'S : k' ∈ S := by simpa [S] using hk2.1
      rcases (hk' k' hk'S).eq_or_lt with h | h
      · exact (e.injective h).symm
      · exact absurd (hk2.2 k h) (not_lt.2 (hk1 k'))
  refine ⟨fun θ k => (P k).indicator (fun _ => 1) θ, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact measurable_pi_iff.2 fun k => measurable_const.indicator (hP k)
  · exact fun θ _ k => Set.indicator_nonneg (fun _ _ => zero_le_one) θ
  · intro θ _
    obtain ⟨k, hk, hk'⟩ := huniq θ
    rw [Finset.sum_eq_single k (fun l _ hl => Set.indicator_of_notMem (fun h => hl (hk' l h)) _)
      (fun h => absurd (Finset.mem_univ k) h), Set.indicator_of_mem hk]
  · intro θ _ k hk l
    by_cases h : θ ∈ P k
    · exact ((hPk k θ).1 h).1 l
    · change 0 < (P k).indicator (fun _ => (1 : ℝ)) θ at hk
      rw [Set.indicator_of_notMem h] at hk
      exact absurd hk (lt_irrefl _)
  · intro θ k
    by_cases h : θ ∈ P k
    · exact Or.inr (Set.indicator_of_mem h _)
    · exact Or.inl (Set.indicator_of_notMem h _)

end Borgers.VotingInterdependence
