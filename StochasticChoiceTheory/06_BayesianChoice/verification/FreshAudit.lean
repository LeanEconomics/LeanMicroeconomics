import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Finsupp.SMul
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice
import CEFoundations.LinearAlternative
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.Posterior
import StrzaleckiRandomUtility.TieBreaking
import StrzaleckiRandomUtility.AxiomsBlockMarschak
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Composition.ParallelComp
import StrzaleckiRandomUtility.ComparativeJudgment
import CEFoundations.OrderPairs
import StrzaleckiRandomUtility.Regularity
import CEFoundations.UtilityRepresentation
import Mathlib.Probability.Independence.InfinitePi
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Experiments, posteriors and the value of information: finite sets

Strzalecki, *Stochastic Choice Theory*, Sections 5.1.1 and 5.1.3 (pp. 62-66), for a finite set `S`
of states and finite sets `M` of messages. These definitions are used again for Blackwell's theorem
and in Chapter 6.

* A belief is an element of `beliefSet S`, an experiment a map `β : S → M → ℝ` with every `β s` in
  `beliefSet M` (`IsExperiment`); the book writes `β(m|s)` for `β s m`.
* `posterior p β m` is Bayes' rule (5.1). The book leaves it undefined for messages of probability
  zero; here it is then the prior, so that it is always a belief.
* A distribution over posteriors with finite support is a finitely supported function on `S → ℝ`
  with `IsBeliefLaw`; `inducedLaw p β` is the law of the posterior, `p ⊕ β` in Chapter 6 and in
  Appendix A.6. Integrals with respect to it are `lawIntegral`.
* `menuValue v A hA q` is the expected utility of the best element of the menu `A` at the belief
  `q`, `experimentValue` its expected value under an experiment, and `lawValue` its expected value
  under a distribution over posteriors.

General state and message spaces are treated in `BayesModel`.
-/

namespace Strzalecki.BayesianChoice

variable {S M X : Type*} [Fintype S]

/-! ### Experiments and posteriors -/

/-- The set `Δ(S)` of **beliefs** over a finite set `S` (Strzalecki, p. 62): nonnegative weights
with sum one. -/
def beliefSet (S : Type*) [Fintype S] : Set (S → ℝ) := {q | (∀ s, 0 ≤ q s) ∧ ∑ s, q s = 1}

theorem convex_beliefSet (S : Type*) [Fintype S] : Convex ℝ (beliefSet S) := by
  intro q hq r hr a b ha hb hab
  refine ⟨fun s => add_nonneg (mul_nonneg ha (hq.1 s)) (mul_nonneg hb (hr.1 s)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq.2, hr.2, mul_one, mul_one, hab]

/-- No belief gives a state a probability above one. -/
theorem beliefSet_le_one {q : S → ℝ} (hq : q ∈ beliefSet S) (s : S) : q s ≤ 1 := by
  rw [← hq.2]
  exact Finset.single_le_sum (fun s _ => hq.1 s) (Finset.mem_univ s)

open Classical in
/-- The belief that is certain of the state `s`. -/
noncomputable def certainty (s : S) : S → ℝ := fun s' => if s' = s then 1 else 0

theorem certainty_mem (s : S) : certainty s ∈ beliefSet S := by
  classical
  refine ⟨fun s' => ?_, ?_⟩
  · rw [certainty]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  · simp only [certainty]
    rw [Finset.sum_ite_eq' Finset.univ s, ite_eq_left (Finset.mem_univ s)]

/-- The uniform belief has full support. -/
theorem uniform_mem (S : Type*) [Fintype S] [Nonempty S] :
    (fun _ : S => (Fintype.card S : ℝ)⁻¹) ∈ beliefSet S ∧ 0 < (Fintype.card S : ℝ)⁻¹ := by
  have h : 0 < (Fintype.card S : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨⟨fun _ => (inv_pos.2 h).le, ?_⟩, inv_pos.2 h⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ h.ne']

/-- An **experiment** (Strzalecki, p. 63) with finitely many messages: for every state `s` a
probability distribution `β s` over messages. -/
abbrev IsExperiment [Fintype M] (β : S → M → ℝ) : Prop := ∀ s, β s ∈ beliefSet M

/-- The probability of the message `m` for an agent with prior `p`, the denominator of (5.1). -/
def messageProb (p : S → ℝ) (β : S → M → ℝ) (m : M) : ℝ := ∑ s, p s * β s m

open Classical in
/-- **Bayes' rule, equation (5.1)** (Strzalecki, p. 63): the posterior after the message `m`. After
a message of probability zero it is the prior, by convention. -/
noncomputable def posterior (p : S → ℝ) (β : S → M → ℝ) (m : M) (s : S) : ℝ :=
  if messageProb p β m = 0 then p s else p s * β s m / messageProb p β m

/-- Equation (5.1) as printed, "as long as the denominator is positive". -/
theorem equation_5_1 {p : S → ℝ} {β : S → M → ℝ} {m : M} (h : 0 < messageProb p β m) (s : S) :
    posterior p β m s = β s m * p s / ∑ s', β s' m * p s' := by
  rw [posterior, ite_eq_right h.ne', messageProb, mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem posterior_of_eq_zero {p : S → ℝ} {β : S → M → ℝ} {m : M} (h : messageProb p β m = 0) :
    posterior p β m = p := funext fun _ => ite_eq_left h

theorem messageProb_nonneg {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) {β : S → M → ℝ} {m : M}
    (hβ : ∀ s, 0 ≤ β s m) : 0 ≤ messageProb p β m :=
  Finset.sum_nonneg fun s _ => mul_nonneg (hp s) (hβ s)

theorem sum_messageProb [Fintype M] {p : S → ℝ} (hp : p ∈ beliefSet S) {β : S → M → ℝ}
    (hβ : IsExperiment β) : ∑ m, messageProb p β m = 1 := by
  simp only [messageProb]
  rw [Finset.sum_comm, ← hp.2]
  exact Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum, (hβ s).2, mul_one]

/-- The joint probability of the message `m` and the state `s`, computed in both ways:
`P(m) q(s|m) = p(s) β(m|s)`. This is true also for messages of probability zero. -/
theorem messageProb_mul_posterior {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) {β : S → M → ℝ} {m : M}
    (hβ : ∀ s, 0 ≤ β s m) (s : S) : messageProb p β m * posterior p β m s = p s * β s m := by
  by_cases h : messageProb p β m = 0
  · rw [h, zero_mul]
    exact ((Finset.sum_eq_zero_iff_of_nonneg fun s _ => mul_nonneg (hp s) (hβ s)).1 h s
      (Finset.mem_univ s)).symm
  · rw [posterior, ite_eq_right h, mul_div_cancel₀ _ h]

/-- The posterior is a belief. -/
theorem posterior_mem {p : S → ℝ} (hp : p ∈ beliefSet S) {β : S → M → ℝ} {m : M}
    (hβ : ∀ s, 0 ≤ β s m) : posterior p β m ∈ beliefSet S := by
  by_cases h : messageProb p β m = 0
  · rwa [posterior_of_eq_zero h]
  · refine ⟨fun s => ?_, ?_⟩
    · rw [posterior, ite_eq_right h]
      exact div_nonneg (mul_nonneg (hp.1 s) (hβ s)) (messageProb_nonneg hp.1 hβ)
    · have h1 : ∀ s, posterior p β m s = p s * β s m / messageProb p β m := fun s =>
        ite_eq_right h
      simp only [h1]
      rw [← Finset.sum_div]
      exact div_self h

/-- **An experiment that does not depend on the state is uninformative** (Strzalecki, p. 64): every
posterior is equal to the prior. -/
theorem claim_5_1_uninformative {p : S → ℝ} (hp : p ∈ beliefSet S) (b : M → ℝ) (m : M) :
    posterior p (fun _ => b) m = p := by
  have h : messageProb p (fun _ => b) m = b m := by
    rw [messageProb, ← Finset.sum_mul, hp.2, one_mul]
  by_cases h0 : b m = 0
  · exact posterior_of_eq_zero (h.trans h0)
  · funext s
    rw [posterior, h, ite_eq_right h0, mul_div_assoc, div_self h0, mul_one]

/-! ### Distributions over posteriors with finite support -/

/-- A finitely supported function `μ` on `S → ℝ` is a **distribution over posteriors** with finite
support (Strzalecki, p. 65): nonnegative weights with sum one on beliefs. -/
structure IsBeliefLaw (μ : (S → ℝ) →₀ ℝ) : Prop where
  nonneg : ∀ q, 0 ≤ μ q
  sum_eq_one : ∑ q ∈ μ.support, μ q = 1
  mem : ∀ q ∈ μ.support, q ∈ beliefSet S

/-- The integral `∫ φ(q) μ(dq)` with respect to a finitely supported law. -/
def lawIntegral (μ : (S → ℝ) →₀ ℝ) (φ : (S → ℝ) → ℝ) : ℝ := μ.sum fun q w => w * φ q

/-- The mean `∫ q μ(dq)` of a distribution over posteriors. -/
def lawMean (μ : (S → ℝ) →₀ ℝ) (s : S) : ℝ := lawIntegral μ fun q => q s

omit [Fintype S] in
theorem lawIntegral_eq_sum (μ : (S → ℝ) →₀ ℝ) (φ : (S → ℝ) → ℝ) :
    lawIntegral μ φ = ∑ q ∈ μ.support, μ q * φ q := rfl

omit [Fintype S] in
/-- The integral with respect to a sum of point masses. -/
theorem lawIntegral_sum_single {ι : Type*} (T : Finset ι) (q : ι → S → ℝ) (w : ι → ℝ)
    (φ : (S → ℝ) → ℝ) : lawIntegral (∑ i ∈ T, Finsupp.single (q i) (w i)) φ =
      ∑ i ∈ T, w i * φ (q i) := by
  rw [lawIntegral, ← Finsupp.sum_finsetSum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
  exact Finset.sum_congr rfl fun i _ => Finsupp.sum_single_index (zero_mul _)

/-- A sum of point masses at beliefs with nonnegative weights and sum one is a distribution over
posteriors. -/
theorem isBeliefLaw_sum_single {ι : Type*} {T : Finset ι} {q : ι → S → ℝ} {w : ι → ℝ}
    (hw : ∀ i ∈ T, 0 ≤ w i) (h1 : ∑ i ∈ T, w i = 1) (hq : ∀ i ∈ T, q i ∈ beliefSet S) :
    IsBeliefLaw (∑ i ∈ T, Finsupp.single (q i) (w i)) := by
  classical
  refine ⟨fun r => ?_, ?_, fun r hr => ?_⟩
  · rw [Finsupp.finsetSum_apply]
    refine Finset.sum_nonneg fun i hi => ?_
    rw [Finsupp.single_apply]
    split_ifs
    · exact hw i hi
    · exact le_rfl
  · have h2 := lawIntegral_sum_single T q w fun _ => 1
    simp only [mul_one, h1] at h2
    rw [lawIntegral_eq_sum] at h2
    simpa only [mul_one] using h2
  · by_contra hn
    refine Finsupp.mem_support_iff.1 hr ?_
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    have h3 : q i ≠ r := fun h => hn (h ▸ hq i hi)
    rw [Finsupp.single_apply, ite_eq_right h3]

/-- The mean of a distribution over posteriors is a belief. -/
theorem IsBeliefLaw.lawMean_mem {μ : (S → ℝ) →₀ ℝ} (h : IsBeliefLaw μ) :
    lawMean μ ∈ beliefSet S := by
  refine ⟨fun s => Finset.sum_nonneg fun q hq => mul_nonneg (h.nonneg q) ((h.mem q hq).1 s), ?_⟩
  simp only [lawMean, lawIntegral_eq_sum]
  rw [Finset.sum_comm, ← h.sum_eq_one]
  exact Finset.sum_congr rfl fun q hq => by rw [← Finset.mul_sum, (h.mem q hq).2, mul_one]

variable [Fintype M]

/-- The **distribution over posteriors** induced by the prior `p` and the experiment `β`
(Strzalecki, p. 65), written `p ⊕ β` in Chapter 6: the law of the posterior for an agent who does
not know the state. -/
noncomputable def inducedLaw (p : S → ℝ) (β : S → M → ℝ) : (S → ℝ) →₀ ℝ :=
  ∑ m, Finsupp.single (posterior p β m) (messageProb p β m)

/-- The distribution over posteriors **in state `s`** (Strzalecki, p. 65), the one that an observer
who knows the state would expect. -/
noncomputable def stateLaw (p : S → ℝ) (β : S → M → ℝ) (s : S) : (S → ℝ) →₀ ℝ :=
  ∑ m, Finsupp.single (posterior p β m) (β s m)

theorem lawIntegral_inducedLaw (p : S → ℝ) (β : S → M → ℝ) (φ : (S → ℝ) → ℝ) :
    lawIntegral (inducedLaw p β) φ = ∑ m, messageProb p β m * φ (posterior p β m) :=
  lawIntegral_sum_single _ _ _ φ

theorem lawIntegral_stateLaw (p : S → ℝ) (β : S → M → ℝ) (s : S) (φ : (S → ℝ) → ℝ) :
    lawIntegral (stateLaw p β s) φ = ∑ m, β s m * φ (posterior p β m) :=
  lawIntegral_sum_single _ _ _ φ

theorem isBeliefLaw_inducedLaw {p : S → ℝ} (hp : p ∈ beliefSet S) {β : S → M → ℝ}
    (hβ : IsExperiment β) : IsBeliefLaw (inducedLaw p β) :=
  isBeliefLaw_sum_single (fun m _ => messageProb_nonneg hp.1 fun s => (hβ s).1 m)
    (sum_messageProb hp hβ) fun m _ => posterior_mem hp fun s => (hβ s).1 m

theorem isBeliefLaw_stateLaw {p : S → ℝ} (hp : p ∈ beliefSet S) {β : S → M → ℝ}
    (hβ : IsExperiment β) (s : S) : IsBeliefLaw (stateLaw p β s) :=
  isBeliefLaw_sum_single (fun m _ => (hβ s).1 m) (hβ s).2
    fun m _ => posterior_mem hp fun s => (hβ s).1 m

/-- **The distribution over posteriors is the average of the state-dependent ones** according to
the prior (Strzalecki, p. 65). -/
theorem claim_5_1_average_law (p : S → ℝ) (β : S → M → ℝ) :
    inducedLaw p β = ∑ s, p s • stateLaw p β s := by
  simp only [inducedLaw, stateLaw, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [messageProb, Finsupp.single_finsetSum]
  exact Finset.sum_congr rfl fun s _ => by rw [Finsupp.smul_single, smul_eq_mul]

/-- **The martingale property of beliefs, or Bayes plausibility** (Strzalecki, p. 65):
`∫ q μ(dq) = p`. -/
theorem claim_5_1_martingale {p : S → ℝ} (hp : p ∈ beliefSet S) {β : S → M → ℝ}
    (hβ : IsExperiment β) : lawMean (inducedLaw p β) = p := by
  funext s
  rw [lawMean, lawIntegral_inducedLaw]
  have h : ∀ m, messageProb p β m * posterior p β m s = p s * β s m := fun m =>
    messageProb_mul_posterior hp.1 (fun s => (hβ s).1 m) s
  simp only [h]
  rw [← Finset.mul_sum, (hβ s).2, mul_one]

/-- The martingale property in the form of the double sum on p. 65:
`∑_{s'} ∑_m q(s|m) β(m|s') p(s') = p(s)`. -/
theorem claim_5_1_martingale_sum {p : S → ℝ} (hp : p ∈ beliefSet S) {β : S → M → ℝ}
    (hβ : IsExperiment β) (s : S) :
    ∑ s', ∑ m, posterior p β m s * β s' m * p s' = p s := by
  have h := congrFun (claim_5_1_martingale hp hβ) s
  rw [lawMean, lawIntegral_inducedLaw] at h
  rw [← h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [messageProb, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s' _ => by ring

/-- **Information brings the agent closer to the truth** (Strzalecki, p. 66): in state `s` the
average posterior probability of `s` is at least the prior probability of `s`. -/
theorem claim_5_1_closer {p : S → ℝ} (hp : p ∈ beliefSet S) {β : S → M → ℝ}
    (hβ : IsExperiment β) (s : S) : p s ≤ lawMean (stateLaw p β s) s := by
  rw [lawMean, lawIntegral_stateLaw]
  have h : ∀ m, p s * (2 * β s m - messageProb p β m) ≤ β s m * posterior p β m s := by
    intro m
    have hb := fun s => (hβ s).1 m
    have h0 := messageProb_nonneg hp.1 hb
    have h1 := messageProb_mul_posterior hp.1 hb s
    rcases h0.eq_or_lt with h2 | h2
    · rw [← h2, zero_mul] at h1
      rw [posterior_of_eq_zero h2.symm, ← h2, mul_comm (β s m), ← h1]
      linarith
    · refine le_of_mul_le_mul_left ?_ h2
      have h3 : messageProb p β m * (β s m * posterior p β m s) = p s * β s m * β s m := by
        rw [← h1]
        ring
      rw [h3]
      nlinarith [mul_nonneg (hp.1 s) (sq_nonneg (β s m - messageProb p β m))]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun m _ => h m)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, (hβ s).2, sum_messageProb hp hβ]
  ring

end Strzalecki.BayesianChoice

namespace Strzalecki.BayesianChoice

variable {S M X : Type*} [Fintype S]

/-- **Every distribution over posteriors comes from an experiment** (Strzalecki, p. 66), here for
finite support: `μ` is induced by its mean and by an experiment whose messages are the posteriors
themselves. That the prior is unique is `claim_5_1_martingale`. -/
theorem claim_5_1_every_law {μ : (S → ℝ) →₀ ℝ} (hμ : IsBeliefLaw μ) :
    ∃ β : S → μ.support → ℝ, IsExperiment β ∧ inducedLaw (lawMean μ) β = μ ∧
      ∀ q : μ.support, posterior (lawMean μ) β q = q := by
  classical
  set p := lawMean μ with hp
  have hpm : p ∈ beliefSet S := hμ.lawMean_mem
  have hsum : ∀ s, ∑ q : μ.support, μ q * (q : S → ℝ) s = p s := fun s =>
    Finset.sum_coe_sort μ.support fun q => μ q * q s
  have hone : ∑ q : μ.support, μ q = 1 :=
    (Finset.sum_coe_sort μ.support fun q => μ q).trans hμ.sum_eq_one
  let β : S → μ.support → ℝ := fun s q => if p s = 0 then μ q else μ q * (q : S → ℝ) s / p s
  have hnn : ∀ (q : μ.support) s, 0 ≤ μ q * (q : S → ℝ) s := fun q s =>
    mul_nonneg (hμ.nonneg q) ((hμ.mem q q.2).1 s)
  have hβ : IsExperiment β := by
    intro s
    by_cases h : p s = 0
    · refine ⟨fun q => ?_, ?_⟩
      · simp only [β, ite_eq_left h]
        exact hμ.nonneg q
      · simp only [β, ite_eq_left h]
        exact hone
    · refine ⟨fun q => ?_, ?_⟩
      · simp only [β, ite_eq_right h]
        exact div_nonneg (hnn q s) (hpm.1 s)
      · simp only [β, ite_eq_right h]
        rw [← Finset.sum_div, hsum, div_self h]
  have h1 : ∀ s q, p s * β s q = μ q * (q : S → ℝ) s := by
    intro s q
    by_cases h : p s = 0
    · rw [h, zero_mul]
      have h2 := hsum s
      rw [h] at h2
      exact ((Finset.sum_eq_zero_iff_of_nonneg fun q _ => hnn q s).1 h2 q (Finset.mem_univ q)).symm
    · simp only [β, ite_eq_right h]
      exact mul_div_cancel₀ _ h
  have h2 : ∀ q, messageProb p β q = μ q := by
    intro q
    rw [messageProb]
    simp only [h1]
    rw [← Finset.mul_sum, (hμ.mem q q.2).2, mul_one]
  have h3 : ∀ q : μ.support, posterior p β q = q := by
    intro q
    have h4 : μ q ≠ 0 := Finsupp.mem_support_iff.1 q.2
    funext s
    rw [posterior, h2, ite_eq_right h4, h1, mul_div_cancel_left₀ _ h4]
  refine ⟨β, hβ, ?_, h3⟩
  rw [inducedLaw]
  simp only [h2, h3]
  exact (Finset.sum_coe_sort μ.support fun q => Finsupp.single q (μ q)).trans μ.sum_single

/-- **The prior is given uniquely by Bayes plausibility** (Strzalecki, p. 66). -/
theorem claim_5_1_prior_unique [Fintype M] {μ : (S → ℝ) →₀ ℝ} {p : S → ℝ}
    (hp : p ∈ beliefSet S) {β : S → M → ℝ} (hβ : IsExperiment β) (h : inducedLaw p β = μ) :
    p = lawMean μ := by
  rw [← h, claim_5_1_martingale hp hβ]

/-! ### Expected utility and the value of information -/

/-- The **expected utility** `E_q v(x)` of the alternative `x` at the belief `q` (Strzalecki,
p. 63). -/
def expectedUtility (v : X → S → ℝ) (q : S → ℝ) (x : X) : ℝ := ∑ s, q s * v x s

/-- The value `max_{x ∈ A} E_q v(x)` of the menu `A` at the belief `q`. -/
def menuValue (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty) (q : S → ℝ) : ℝ :=
  A.sup' hA (expectedUtility v q)

/-- The ex ante value `V^A_p(β)` of the menu `A` with the experiment `β`. -/
noncomputable def experimentValue [Fintype M] (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty)
    (p : S → ℝ) (β : S → M → ℝ) : ℝ :=
  ∑ m, messageProb p β m * menuValue v A hA (posterior p β m)

/-- The value `V^A(μ)` of the menu `A` with the distribution over posteriors `μ`. -/
def lawValue (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty) (μ : (S → ℝ) →₀ ℝ) : ℝ :=
  lawIntegral μ (menuValue v A hA)

/-- The **value of information** of the experiment `β`: the gain over a choice at the prior. -/
noncomputable def informationValue [Fintype M] (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty)
    (p : S → ℝ) (β : S → M → ℝ) : ℝ := experimentValue v A hA p β - menuValue v A hA p

/-- The value of an experiment is the value of the distribution over posteriors that it induces. -/
theorem experimentValue_eq_lawValue [Fintype M] (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty)
    (p : S → ℝ) (β : S → M → ℝ) :
    experimentValue v A hA p β = lawValue v A hA (inducedLaw p β) :=
  (lawIntegral_inducedLaw p β _).symm

theorem expectedUtility_le_menuValue (v : X → S → ℝ) {A : Finset X} {x : X} (hx : x ∈ A)
    (q : S → ℝ) : expectedUtility v q x ≤ menuValue v A ⟨x, hx⟩ q :=
  Finset.le_sup' (expectedUtility v q) hx

/-- The value of a menu is attained. -/
theorem exists_menuValue_eq (v : X → S → ℝ) {A : Finset X} (hA : A.Nonempty) (q : S → ℝ) :
    ∃ x ∈ A, menuValue v A hA q = expectedUtility v q x ∧
      ∀ y ∈ A, expectedUtility v q y ≤ expectedUtility v q x := by
  obtain ⟨x, hx, h⟩ := A.exists_max_image (expectedUtility v q) hA
  exact ⟨x, hx, le_antisymm (Finset.sup'_le _ _ h) (Finset.le_sup' _ hx), h⟩

/-- `x` is a best alternative iff its expected utility is the value of the menu. -/
theorem expectedUtility_eq_menuValue_iff (v : X → S → ℝ) {A : Finset X} {x : X} (hx : x ∈ A)
    (q : S → ℝ) : expectedUtility v q x = menuValue v A ⟨x, hx⟩ q ↔
      ∀ y ∈ A, expectedUtility v q y ≤ expectedUtility v q x := by
  constructor
  · intro h y hy
    rw [h]
    exact Finset.le_sup' _ hy
  · intro h
    exact le_antisymm (Finset.le_sup' _ hx) (Finset.sup'_le _ _ h)

theorem expectedUtility_combination (v : X → S → ℝ) (q r : S → ℝ) (a b : ℝ) (x : X) :
    expectedUtility v (a • q + b • r) x =
      a * expectedUtility v q x + b * expectedUtility v r x := by
  simp only [expectedUtility, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- The contribution of the message `m` to the value of an experiment, without dividing by the
probability of the message. -/
theorem messageProb_mul_menuValue {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) {β : S → M → ℝ} {m : M}
    (hβ : ∀ s, 0 ≤ β s m) (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty) :
    messageProb p β m * menuValue v A hA (posterior p β m) =
      A.sup' hA fun x => ∑ s, p s * β s m * v x s := by
  have h : ∀ x, messageProb p β m * expectedUtility v (posterior p β m) x =
      ∑ s, p s * β s m * v x s := by
    intro x
    rw [expectedUtility, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by
      rw [← mul_assoc, messageProb_mul_posterior hp hβ]
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun x hx => ?_)
  · obtain ⟨x, hx, h1, -⟩ := exists_menuValue_eq v hA (posterior p β m)
    rw [h1, h]
    exact Finset.le_sup' (fun x => ∑ s, p s * β s m * v x s) hx
  · rw [← h]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' _ hx) (messageProb_nonneg hp hβ)

/-- The value of a menu is a convex function of the belief. -/
theorem convexOn_menuValue (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty) {K : Set (S → ℝ)}
    (hK : Convex ℝ K) : ConvexOn ℝ K (menuValue v A hA) := by
  refine ⟨hK, fun q _ r _ a b ha hb _ => Finset.sup'_le _ _ fun x hx => ?_⟩
  rw [expectedUtility_combination]
  exact add_le_add (mul_le_mul_of_nonneg_left (Finset.le_sup' _ hx) ha)
    (mul_le_mul_of_nonneg_left (Finset.le_sup' _ hx) hb)

/-- The value of a menu is a continuous function of the belief. -/
theorem continuous_menuValue (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty) :
    Continuous (menuValue v A hA) := by
  have h : ∀ x ∈ A, Continuous fun q : S → ℝ => expectedUtility v q x := fun x _ =>
    continuous_finsetSum _ fun s _ => (continuous_apply s).mul continuous_const
  exact Continuous.finset_sup'_apply hA h

/-- The expected utility of an alternative does not change on average. -/
theorem sum_messageProb_mul_expectedUtility [Fintype M] (v : X → S → ℝ) {p : S → ℝ}
    (hp : p ∈ beliefSet S) {β : S → M → ℝ} (hβ : IsExperiment β) (x : X) :
    ∑ m, messageProb p β m * expectedUtility v (posterior p β m) x = expectedUtility v p x := by
  simp only [expectedUtility, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : ∀ m, messageProb p β m * (posterior p β m s * v x s) = p s * β s m * v x s := fun m => by
    rw [← mul_assoc, messageProb_mul_posterior hp.1 fun s => (hβ s).1 m]
  simp only [h]
  rw [← Finset.sum_mul, ← Finset.mul_sum, (hβ s).2, mul_one]

/-- **Information is never harmful** for a Bayesian agent. -/
theorem informationValue_nonneg [Fintype M] (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty)
    {p : S → ℝ} (hp : p ∈ beliefSet S) {β : S → M → ℝ} (hβ : IsExperiment β) :
    0 ≤ informationValue v A hA p β := by
  refine sub_nonneg.2 (Finset.sup'_le _ _ fun x hx => ?_)
  rw [← sum_messageProb_mul_expectedUtility v hp hβ x]
  exact Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (Finset.le_sup' _ hx)
    (messageProb_nonneg hp.1 fun s => (hβ s).1 m)

/-- An uninformative experiment has no value. -/
theorem informationValue_const [Fintype M] (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty)
    {p : S → ℝ} (hp : p ∈ beliefSet S) {b : M → ℝ} (hb : b ∈ beliefSet M) :
    informationValue v A hA p (fun _ => b) = 0 := by
  rw [informationValue, experimentValue]
  simp only [claim_5_1_uninformative hp]
  rw [← Finset.sum_mul, sum_messageProb hp fun _ => hb, one_mul, sub_self]

end Strzalecki.BayesianChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Blackwell's theorem for finite signal spaces

Strzalecki, *Stochastic Choice Theory*, Appendix A.6.2 (pp. 171-173): garblings, dilations,
achievable payoff profiles and Theorem A.6.4. The set `S` of states is finite, as in the book. The
sets of messages are finite and distributions over posteriors have finite support; this is our
restriction, the book allows all Borel measures.

* Everything is reduced to one linear problem, `exists_stochastic_matrix`, which is solved with
  Farkas' lemma from `CEFoundations`: a garbling and the inverse of a dilation are both stochastic
  matrices with prescribed images.
* Decision problems have finite nonempty menus `A` in an arbitrary type `X : Type`, and arbitrary
  payoffs `v`.
* No information is the point mass at the prior and full information splits the prior into the
  vertices of the simplex; these are the least and the greatest element (p. 173).
-/

namespace Strzalecki.BayesianChoice

variable {S M M' X : Type*}

/-! ### Definitions -/

/-- **Definition A.6.1** (Strzalecki, p. 172): `β'` is a **garbling** of `β` if it is obtained from
`β` by a kernel `G` that does not depend on the state, `β'(m'|s) = ∑_m G(m'|m) β(m|s)`. -/
def IsGarbling [Fintype M] [Fintype M'] (β' : S → M' → ℝ) (β : S → M → ℝ) : Prop :=
  ∃ G : M → M' → ℝ, IsExperiment G ∧ ∀ s m', β' s m' = ∑ m, G m m' * β s m

/-- **Definition A.6.2** (Strzalecki, p. 172): `μ'` is a **dilation** of `μ` if there is a kernel
`D` from beliefs to distributions over posteriors such that `D q` has the mean `q` and
`μ'(r) = ∫ D(r|q) μ(dq)`. -/
def IsDilation [Fintype S] (μ' μ : (S → ℝ) →₀ ℝ) : Prop :=
  ∃ D : (S → ℝ) → (S → ℝ) →₀ ℝ, (∀ q ∈ beliefSet S, IsBeliefLaw (D q) ∧ lawMean (D q) = q) ∧
    ∀ r, μ' r = lawIntegral μ fun q => D q r

/-- A **behavioral strategy** (Definition A.6.3, p. 172): a mixed action in the menu `A` for every
message. -/
def IsStrategy (A : Finset X) (σ : M → X → ℝ) : Prop :=
  ∀ m, (∀ x ∈ A, 0 ≤ σ m x) ∧ ∑ x ∈ A, σ m x = 1

/-- The expected payoff of the strategy `σ` in the state `s` (Definition A.6.3, p. 172). -/
def strategyPayoff [Fintype M] (v : X → S → ℝ) (A : Finset X) (β : S → M → ℝ) (σ : M → X → ℝ)
    (s : S) : ℝ := ∑ m, (∑ x ∈ A, v x s * σ m x) * β s m

/-- **Definition A.6.3** (Strzalecki, p. 172): the set `AEP(β)` of **achievable expected payoff
profiles** in the decision problem `A`, `v`. -/
def achievablePayoffs [Fintype M] (v : X → S → ℝ) (A : Finset X) (β : S → M → ℝ) : Set (S → ℝ) :=
  {u | ∃ σ : M → X → ℝ, IsStrategy A σ ∧ u = strategyPayoff v A β σ}

/-- **The set of behavioral strategies is convex** (Strzalecki, p. 172). -/
theorem claim_A_6_strategies_convex (A : Finset X) :
    Convex ℝ {σ : M → X → ℝ | IsStrategy A σ} := by
  intro σ hσ τ hτ a b ha hb hab m
  refine ⟨fun x hx => add_nonneg (mul_nonneg ha ((hσ m).1 x hx)) (mul_nonneg hb ((hτ m).1 x hx)),
    ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (hσ m).2, (hτ m).2, mul_one,
    mul_one, hab]

/-- The set of achievable payoff profiles is convex. -/
theorem convex_achievablePayoffs [Fintype M] (v : X → S → ℝ) (A : Finset X) (β : S → M → ℝ) :
    Convex ℝ (achievablePayoffs v A β) := by
  rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩ a b ha hb hab
  refine ⟨a • σ + b • τ, claim_A_6_strategies_convex A hσ hτ ha hb hab, ?_⟩
  funext s
  simp only [strategyPayoff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-! ### The linear problem -/

/-- **The linear core of Blackwell's theorem.** The vectors `c j`, `j ∈ J`, are obtained from the
vectors `a i`, `i ∈ I`, by a stochastic matrix `G` iff no system of payoffs `w` gives more under `c`
than the best use of `a`; here the direction that needs Farkas' lemma. -/
theorem exists_stochastic_matrix {I J : Type*} [Fintype S] [Fintype I] [Fintype J] [Nonempty J]
    (a : I → S → ℝ) (c : J → S → ℝ) (h : ∀ w : J → S → ℝ, ∑ j, ∑ s, c j s * w j s ≤
      ∑ i, Finset.univ.sup' Finset.univ_nonempty fun j => ∑ s, a i s * w j s) :
    ∃ G : I → J → ℝ, IsExperiment G ∧ ∀ j s, c j s = ∑ i, G i j * a i s := by
  classical
  let B : I ⊕ J × S → I × J → ℝ := fun e k => Sum.elim (fun i => if k.1 = i then 1 else 0)
    (fun l => if k.2 = l.1 then a k.1 l.2 else 0) e
  let b : I ⊕ J × S → ℝ := Sum.elim (fun _ => 1) fun l => c l.1 l.2
  obtain ⟨x, hx, hB⟩ := (CE.Foundations.farkas_equations B b).2 fun y hy => by
    have h1 : ∀ i j, 0 ≤ y (Sum.inl i) + ∑ s, y (Sum.inr (j, s)) * a i s := by
      intro i j
      have h2 := hy (i, j)
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at h2
      simp only [B, Sum.elim_inl, Sum.elim_inr, mul_ite, mul_one, mul_zero] at h2
      rw [Finset.sum_ite_eq Finset.univ i, ite_eq_left (Finset.mem_univ i)] at h2
      rw [Finset.sum_comm] at h2
      simpa only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using h2
    have h3 := h fun j s => -y (Sum.inr (j, s))
    have h4 : ∑ i, Finset.univ.sup' Finset.univ_nonempty
        (fun j => ∑ s, a i s * -y (Sum.inr (j, s))) ≤ ∑ i, y (Sum.inl i) := by
      refine Finset.sum_le_sum fun i _ => Finset.sup'_le _ _ fun j _ => ?_
      have h5 := h1 i j
      have h6 : ∑ s, a i s * -y (Sum.inr (j, s)) = -∑ s, y (Sum.inr (j, s)) * a i s := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [h6]
      linarith
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [b, Sum.elim_inl, Sum.elim_inr, mul_one]
    have h7 : ∑ j, ∑ s, c j s * -y (Sum.inr (j, s)) = -∑ j, ∑ s, y (Sum.inr (j, s)) * c j s := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [h7] at h3
    linarith
  refine ⟨fun i j => x (i, j), fun i => ⟨fun j => hx _, ?_⟩, fun j s => ?_⟩
  · have h1 := hB (Sum.inl i)
    rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm] at h1
    simpa [B, b] using h1
  · have h1 := hB (Sum.inr (j, s))
    rw [dotProduct, Fintype.sum_prod_type] at h1
    simp only [B, b, Sum.elim_inr, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-! ### Values -/

variable [Fintype S]

/-- Payoffs indexed by any finite type can be turned into a decision problem in `Type`. -/
theorem menuValue_equiv {J : Type*} [Fintype J] [Nonempty J] {n : ℕ} (e : J ≃ Fin n)
    (hn : (Finset.univ : Finset (Fin n)).Nonempty) (w : J → S → ℝ) (q : S → ℝ) :
    menuValue (fun i => w (e.symm i)) Finset.univ hn q =
      Finset.univ.sup' Finset.univ_nonempty fun j => ∑ s, q s * w j s := by
  refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_) (Finset.sup'_le _ _ fun j _ => ?_)
  · exact Finset.le_sup' (fun j => ∑ s, q s * w j s) (Finset.mem_univ (e.symm i))
  · have h := Finset.le_sup' (expectedUtility (fun i => w (e.symm i)) q) (Finset.mem_univ (e j))
    simp only [expectedUtility, Equiv.symm_apply_apply] at h
    exact h

/-- **The value of an experiment is the maximum of the prior expectation over the achievable payoff
profiles**; mixed actions are not better than pure ones. -/
theorem isGreatest_experimentValue [Fintype M] {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) {β : S → M → ℝ}
    (hβ : ∀ s m, 0 ≤ β s m) (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty) :
    IsGreatest ((fun u : S → ℝ => ∑ s, p s * u s) '' achievablePayoffs v A β)
      (experimentValue v A hA p β) := by
  classical
  have key : ∀ σ : M → X → ℝ, ∑ s, p s * strategyPayoff v A β σ s =
      ∑ m, ∑ x ∈ A, σ m x * ∑ s, p s * β s m * v x s := by
    intro σ
    simp only [strategyPayoff, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun s _ => by ring
  have hval : experimentValue v A hA p β =
      ∑ m, A.sup' hA fun x => ∑ s, p s * β s m * v x s :=
    Finset.sum_congr rfl fun m _ => messageProb_mul_menuValue hp (fun s => hβ s m) v A hA
  constructor
  · choose t ht h1 using fun m => A.exists_max_image (fun x => ∑ s, p s * β s m * v x s) hA
    let σ : M → X → ℝ := fun m x => if x = t m then 1 else 0
    refine ⟨_, ⟨σ, fun m => ⟨fun x _ => ?_, ?_⟩, rfl⟩, ?_⟩
    · simp only [σ]
      split_ifs
      · exact zero_le_one
      · exact le_rfl
    · simp only [σ]
      rw [Finset.sum_ite_eq' A, ite_eq_left (ht m)]
    · simp only
      rw [key, hval]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [σ, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' A, ite_eq_left (ht m)]
      exact le_antisymm (Finset.le_sup' (fun x => ∑ s, p s * β s m * v x s) (ht m))
        (Finset.sup'_le _ _ (h1 m))
  · rintro _ ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    simp only
    rw [key, hval]
    refine Finset.sum_le_sum fun m _ => ?_
    calc ∑ x ∈ A, σ m x * ∑ s, p s * β s m * v x s
        ≤ ∑ x ∈ A, σ m x * A.sup' hA fun x => ∑ s, p s * β s m * v x s :=
          Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun x => ∑ s, p s * β s m * v x s) hx) ((hσ m).1 x hx)
      _ = _ := by rw [← Finset.sum_mul, (hσ m).2, one_mul]

/-! ### Theorem A.6.4 (2): distributions over posteriors -/

/-- A dilation raises the integral of every convex function (Jensen's inequality). -/
theorem IsDilation.lawIntegral_le {μ μ' : (S → ℝ) →₀ ℝ} (hμ' : IsBeliefLaw μ')
    (h : IsDilation μ μ') {φ : (S → ℝ) → ℝ} (hφ : ConvexOn ℝ (beliefSet S) φ) :
    lawIntegral μ' φ ≤ lawIntegral μ φ := by
  classical
  obtain ⟨D, hD, hμ⟩ := h
  have h1 : ∀ q ∈ μ'.support, φ q ≤ lawIntegral (D q) φ := by
    intro q hq
    obtain ⟨h2, h3⟩ := hD q (hμ'.mem q hq)
    have h4 := hφ.map_sum_le (t := (D q).support) (w := D q) (p := id) (fun r _ => h2.nonneg r)
      h2.sum_eq_one fun r hr => h2.mem r hr
    have h5 : ∑ r ∈ (D q).support, D q r • id r = q := by
      conv_rhs => rw [← h3]
      funext s
      rw [Finset.sum_apply]
      rfl
    rw [h5] at h4
    exact h4
  have h2 : lawIntegral μ φ = ∑ q ∈ μ'.support, μ' q * lawIntegral (D q) φ := by
    have h3 : μ = ∑ q ∈ μ'.support, μ' q • D q := by
      ext r
      rw [hμ, lawIntegral_eq_sum, Finsupp.finsetSum_apply]
      rfl
    rw [lawIntegral]
    conv_lhs => rw [h3]
    rw [← Finsupp.sum_finsetSum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finsupp.sum_smul_index fun _ => zero_mul _, lawIntegral, Finsupp.mul_sum]
    exact Finset.sum_congr rfl fun r _ => mul_assoc _ _ _
  rw [h2, lawIntegral_eq_sum]
  exact Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (h1 q hq) (hμ'.nonneg q)

/-- A distribution over posteriors that is better in every decision problem is a dilation. -/
theorem isDilation_of_lawValue_le {μ μ' : (S → ℝ) →₀ ℝ} (hμ : IsBeliefLaw μ)
    (hμ' : IsBeliefLaw μ') (h : ∀ (X : Type) (A : Finset X) (hA : A.Nonempty) (v : X → S → ℝ),
      lawValue v A hA μ' ≤ lawValue v A hA μ) : IsDilation μ μ' := by
  classical
  have hne : Nonempty μ'.support := by
    by_contra hn
    rw [nonempty_subtype, not_exists] at hn
    have h1 := hμ'.sum_eq_one
    rw [Finset.sum_eq_zero fun q hq => absurd hq (hn q)] at h1
    exact zero_ne_one h1
  obtain ⟨G, hG, hc⟩ := exists_stochastic_matrix
    (fun (q : μ.support) s => μ q * (q : S → ℝ) s)
    (fun (q : μ'.support) s => μ' q * (q : S → ℝ) s) fun w => by
      let e := Fintype.equivFin μ'.support
      have hn : (Finset.univ : Finset (Fin (Fintype.card μ'.support))).Nonempty :=
        ⟨e hne.some, Finset.mem_univ _⟩
      have h1 := h _ Finset.univ hn fun i => w (e.symm i)
      rw [lawValue, lawValue, lawIntegral_eq_sum, lawIntegral_eq_sum] at h1
      simp only [menuValue_equiv e hn w] at h1
      rw [← Finset.sum_coe_sort μ'.support, ← Finset.sum_coe_sort μ.support] at h1
      refine le_trans (Finset.sum_le_sum fun q _ => ?_) (h1.trans (Finset.sum_le_sum fun q _ => ?_))
      · simp only [mul_assoc]
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j : μ'.support =>
          ∑ s, (q : S → ℝ) s * w j s) (Finset.mem_univ q)) (hμ'.nonneg q)
      · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := μ'.support))
          fun j => ∑ s, (q : S → ℝ) s * w j s
        rw [hj, Finset.mul_sum]
        simp only [← mul_assoc]
        exact Finset.le_sup' (fun j : μ'.support => ∑ s, μ q * (q : S → ℝ) s * w j s)
          (Finset.mem_univ j)
  have hmass : ∀ q' : μ'.support, ∑ q, G q q' * μ q = μ' q' := by
    intro q'
    have h1 : ∑ s, μ' q' * (q' : S → ℝ) s = ∑ s, ∑ q, G q q' * (μ q * (q : S → ℝ) s) :=
      Finset.sum_congr rfl fun s _ => hc q' s
    rw [← Finset.mul_sum, (hμ'.mem q' q'.2).2, mul_one, Finset.sum_comm] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [← mul_assoc]
    rw [← Finset.mul_sum, (hμ.mem q q.2).2, mul_one]
  have hpos : ∀ q' : μ'.support, 0 < μ' q' := fun q' =>
    lt_of_le_of_ne (hμ'.nonneg _) (Finsupp.mem_support_iff.1 q'.2).symm
  let D : (S → ℝ) → (S → ℝ) →₀ ℝ := fun q' => if h : q' ∈ μ'.support then
    ∑ q : μ.support, Finsupp.single (q : S → ℝ) (G q ⟨q', h⟩ * μ q / μ' q') else
      Finsupp.single q' 1
  refine ⟨D, fun q' hq' => ?_, fun r => ?_⟩
  · by_cases hs : q' ∈ μ'.support
    · simp only [D, dite_eq_left hs]
      refine ⟨isBeliefLaw_sum_single (fun q _ => ?_) ?_ fun q _ => hμ.mem q q.2, ?_⟩
      · exact div_nonneg (mul_nonneg ((hG q).1 _) (hμ.nonneg _)) (hμ'.nonneg _)
      · rw [← Finset.sum_div, hmass ⟨q', hs⟩]
        exact div_self (hpos ⟨q', hs⟩).ne'
      · funext s
        rw [lawMean, lawIntegral_sum_single]
        have h1 := hc ⟨q', hs⟩ s
        have h2 : ∀ q : μ.support, G q ⟨q', hs⟩ * μ q / μ' q' * (q : S → ℝ) s =
            G q ⟨q', hs⟩ * (μ q * (q : S → ℝ) s) / μ' q' := fun q => by ring
        simp only [h2]
        rw [← Finset.sum_div, ← h1]
        exact mul_div_cancel_left₀ _ (hpos ⟨q', hs⟩).ne'
    · simp only [D, dite_eq_right hs]
      have h1 := isBeliefLaw_sum_single (T := {()}) (q := fun _ => q') (w := fun _ => (1 : ℝ))
        (fun _ _ => zero_le_one) (Finset.sum_singleton _ _) fun _ _ => hq'
      rw [Finset.sum_singleton] at h1
      refine ⟨h1, funext fun s => ?_⟩
      rw [lawMean, lawIntegral, Finsupp.sum_single_index (zero_mul _), one_mul]
  · rw [lawIntegral_eq_sum, ← Finset.sum_coe_sort]
    have h1 : ∀ q' : μ'.support, μ' q' * D q' r =
        ∑ q : μ.support, G q q' * Finsupp.single (q : S → ℝ) (μ q) r := by
      intro q'
      simp only [D, dite_eq_left q'.2]
      rw [Finsupp.finsetSum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finsupp.single_apply, Finsupp.single_apply]
      split_ifs
      · exact mul_div_cancel₀ _ (hpos q').ne'
      · rw [mul_zero, mul_zero]
    simp only [h1]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, (hG _).2, one_mul]
    rw [Finset.sum_coe_sort μ.support fun q => Finsupp.single q (μ q) r, ← Finsupp.finsetSum_apply]
    exact (DFunLike.congr_fun μ.sum_single r).symm

/-- **Theorem A.6.4 (2), Blackwell** (Strzalecki, p. 173), for finite support. For two
distributions over posteriors the following are equivalent: (i) `μ` is a dilation of `μ'`; (ii)
`V^A(μ) ≥ V^A(μ')` for every decision problem `A`, `v`; (iii) `∫ φ dμ ≥ ∫ φ dμ'` for every convex
and continuous function `φ` on the set of beliefs. -/
theorem theorem_A_6_4_2 {μ μ' : (S → ℝ) →₀ ℝ} (hμ : IsBeliefLaw μ) (hμ' : IsBeliefLaw μ') :
    List.TFAE [IsDilation μ μ',
      ∀ (X : Type) (A : Finset X) (hA : A.Nonempty) (v : X → S → ℝ),
        lawValue v A hA μ' ≤ lawValue v A hA μ,
      ∀ φ : (S → ℝ) → ℝ, ConvexOn ℝ (beliefSet S) φ → ContinuousOn φ (beliefSet S) →
        lawIntegral μ' φ ≤ lawIntegral μ φ] := by
  tfae_have 1 → 3 := fun h φ hφ _ => h.lawIntegral_le hμ' hφ
  tfae_have 3 → 2 := fun h X A hA v =>
    h _ (convexOn_menuValue v A hA (convex_beliefSet S)) (continuous_menuValue v A hA).continuousOn
  tfae_have 2 → 1 := isDilation_of_lawValue_le hμ hμ'
  tfae_finish

/-! ### Theorem A.6.4 (1) and (3): experiments -/

variable [Fintype M] [Fintype M']

omit [Fintype S] in
/-- Every payoff profile that is achievable with a garbling of `β` is achievable with `β`. -/
theorem IsGarbling.achievablePayoffs_subset {β : S → M → ℝ} {β' : S → M' → ℝ}
    (h : IsGarbling β' β) (v : X → S → ℝ) (A : Finset X) :
    achievablePayoffs v A β' ⊆ achievablePayoffs v A β := by
  obtain ⟨G, hG, hβ⟩ := h
  rintro _ ⟨σ, hσ, rfl⟩
  refine ⟨fun m x => ∑ m', G m m' * σ m' x, fun m => ⟨fun x hx => Finset.sum_nonneg fun m' _ =>
    mul_nonneg ((hG m).1 m') ((hσ m').1 x hx), ?_⟩, funext fun s => ?_⟩
  · rw [Finset.sum_comm, ← (hG m).2]
    exact Finset.sum_congr rfl fun m' _ => by rw [← Finset.mul_sum, (hσ m').2, mul_one]
  · simp only [strategyPayoff, hβ, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m' _ => by ring

/-- An experiment that is better in every decision problem for one prior with full support is more
informative. -/
theorem isGarbling_of_experimentValue_le {p : S → ℝ} (hp : p ∈ beliefSet S) (hp0 : ∀ s, 0 < p s)
    {β : S → M → ℝ} {β' : S → M' → ℝ} (hβ : IsExperiment β) (hβ' : IsExperiment β')
    (h : ∀ (X : Type) (A : Finset X) (hA : A.Nonempty) (v : X → S → ℝ),
      experimentValue v A hA p β' ≤ experimentValue v A hA p β) : IsGarbling β' β := by
  classical
  have hS : Nonempty S := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have h1 := hp.2
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have hne : Nonempty M' := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have h1 := (hβ' hS.some).2
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨G, hG, hc⟩ := exists_stochastic_matrix (fun m s => p s * β s m)
    (fun m' s => p s * β' s m') fun w => by
      let e := Fintype.equivFin M'
      have hn : (Finset.univ : Finset (Fin (Fintype.card M'))).Nonempty :=
        ⟨e hne.some, Finset.mem_univ _⟩
      have h1 := h _ Finset.univ hn fun i => w (e.symm i)
      rw [experimentValue, experimentValue] at h1
      simp only [messageProb_mul_menuValue hp.1 fun s => (hβ s).1 _,
        messageProb_mul_menuValue hp.1 fun s => (hβ' s).1 _] at h1
      refine le_trans (Finset.sum_le_sum fun m' _ => ?_)
        (h1.trans (Finset.sum_le_sum fun m _ => Finset.sup'_le _ _ fun i _ => ?_))
      · have h2 := Finset.le_sup' (fun i => ∑ s, p s * β' s m' * w (e.symm i) s)
          (Finset.mem_univ (e m'))
        simpa only [Equiv.symm_apply_apply] using h2
      · exact Finset.le_sup' (fun j => ∑ s, p s * β s m * w j s) (Finset.mem_univ (e.symm i))
  refine ⟨G, hG, fun s m' => mul_left_cancel₀ (hp0 s).ne' ?_⟩
  rw [hc m' s, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- A garbling is worth less in every decision problem, for every prior. -/
theorem IsGarbling.experimentValue_le {β : S → M → ℝ} {β' : S → M' → ℝ} (h : IsGarbling β' β)
    (hβ : IsExperiment β) (hβ' : IsExperiment β') {p : S → ℝ} (hp : ∀ s, 0 ≤ p s)
    (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty) :
    experimentValue v A hA p β' ≤ experimentValue v A hA p β := by
  obtain ⟨u, hu, he⟩ := (isGreatest_experimentValue hp (fun s => (hβ' s).1) v A hA).1
  rw [← he]
  exact (isGreatest_experimentValue hp (fun s => (hβ s).1) v A hA).2
    ⟨u, h.achievablePayoffs_subset v A hu, rfl⟩

/-- For every prior, the distribution over posteriors of an experiment is a dilation of the one of
each garbling. -/
theorem IsGarbling.isDilation {β : S → M → ℝ} {β' : S → M' → ℝ} (h : IsGarbling β' β)
    (hβ : IsExperiment β) (hβ' : IsExperiment β') {p : S → ℝ} (hp : p ∈ beliefSet S) :
    IsDilation (inducedLaw p β) (inducedLaw p β') :=
  isDilation_of_lawValue_le (isBeliefLaw_inducedLaw hp hβ) (isBeliefLaw_inducedLaw hp hβ')
    fun X A hA v => by
      rw [← experimentValue_eq_lawValue, ← experimentValue_eq_lawValue]
      exact h.experimentValue_le hβ hβ' hp.1 v A hA

/-- The integral in condition (1)(iv) is an integral with respect to the induced distribution over
posteriors. -/
theorem sum_state_message (p : S → ℝ) (β : S → M → ℝ) (φ : (S → ℝ) → ℝ) :
    ∑ s, ∑ m, φ (posterior p β m) * β s m * p s = lawIntegral (inducedLaw p β) φ := by
  rw [lawIntegral_inducedLaw, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [messageProb, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- **Theorem A.6.4 (1), Blackwell** (Strzalecki, pp. 172-173), for finite sets of messages. For two
experiments the following are equivalent definitions of `β ≥ β'`: (i) `β'` is a garbling of `β`;
(ii) `V^A_p(β) ≥ V^A_p(β')` for every decision problem `A`, `v`, `p`; (iii)
`AEP(β) ⊇ AEP(β')` for every decision problem; (iv)
`∑_s ∑_m φ(q_m) β(m|s) p(s) ≥ ∑_s ∑_m φ(q_m) β'(m|s) p(s)` for every convex and continuous `φ` and
every prior `p`. -/
theorem theorem_A_6_4_1 [Nonempty S] {β : S → M → ℝ} {β' : S → M' → ℝ} (hβ : IsExperiment β)
    (hβ' : IsExperiment β') :
    List.TFAE [IsGarbling β' β,
      ∀ (X : Type) (A : Finset X) (hA : A.Nonempty) (v : X → S → ℝ), ∀ p ∈ beliefSet S,
        experimentValue v A hA p β' ≤ experimentValue v A hA p β,
      ∀ (X : Type) (A : Finset X) (v : X → S → ℝ),
        achievablePayoffs v A β' ⊆ achievablePayoffs v A β,
      ∀ φ : (S → ℝ) → ℝ, ConvexOn ℝ (beliefSet S) φ → ContinuousOn φ (beliefSet S) →
        ∀ p ∈ beliefSet S, ∑ s, ∑ m, φ (posterior p β' m) * β' s m * p s ≤
          ∑ s, ∑ m, φ (posterior p β m) * β s m * p s] := by
  tfae_have 1 → 3 := fun h X A v => h.achievablePayoffs_subset v A
  tfae_have 3 → 2 := by
    intro h X A hA v p hp
    obtain ⟨u, hu, he⟩ := (isGreatest_experimentValue hp.1 (fun s => (hβ' s).1) v A hA).1
    rw [← he]
    exact (isGreatest_experimentValue hp.1 (fun s => (hβ s).1) v A hA).2 ⟨u, h X A v hu, rfl⟩
  tfae_have 2 → 1 := fun h => isGarbling_of_experimentValue_le (uniform_mem S).1
    (fun _ => (uniform_mem S).2) hβ hβ' fun X A hA v => h X A hA v _ (uniform_mem S).1
  tfae_have 1 → 4 := by
    intro h φ hφ _ p hp
    rw [sum_state_message, sum_state_message]
    exact (h.isDilation hβ hβ' hp).lawIntegral_le (isBeliefLaw_inducedLaw hp hβ') hφ
  tfae_have 4 → 2 := by
    intro h X A hA v p hp
    rw [experimentValue_eq_lawValue, experimentValue_eq_lawValue, lawValue, lawValue,
      ← sum_state_message, ← sum_state_message]
    exact h _ (convexOn_menuValue v A hA (convex_beliefSet S))
      (continuous_menuValue v A hA).continuousOn p hp
  tfae_finish

/-- **Theorem A.6.4 (3), Blackwell** (Strzalecki, p. 173), for finite sets of messages. The
following are equivalent: (i) `β ≥ β'`; (ii) `p ⊕ β ≥ p ⊕ β'` for some prior `p` with full support;
(iii) `p ⊕ β ≥ p ⊕ β'` for all priors with full support. -/
theorem theorem_A_6_4_3 [Nonempty S] {β : S → M → ℝ} {β' : S → M' → ℝ} (hβ : IsExperiment β)
    (hβ' : IsExperiment β') :
    List.TFAE [IsGarbling β' β,
      ∃ p ∈ beliefSet S, (∀ s, 0 < p s) ∧ IsDilation (inducedLaw p β) (inducedLaw p β'),
      ∀ p ∈ beliefSet S, (∀ s, 0 < p s) → IsDilation (inducedLaw p β) (inducedLaw p β')] := by
  tfae_have 1 → 3 := fun h p hp _ => h.isDilation hβ hβ' hp
  tfae_have 3 → 2 := fun h => ⟨_, (uniform_mem S).1, fun _ => (uniform_mem S).2,
    h _ (uniform_mem S).1 fun _ => (uniform_mem S).2⟩
  tfae_have 2 → 1 := by
    rintro ⟨p, hp, hp0, h⟩
    refine isGarbling_of_experimentValue_le hp hp0 hβ hβ' fun X A hA v => ?_
    rw [experimentValue_eq_lawValue, experimentValue_eq_lawValue]
    exact h.lawIntegral_le (isBeliefLaw_inducedLaw hp hβ')
      (convexOn_menuValue v A hA (convex_beliefSet S))
  tfae_finish

/-! ### The least and the greatest element -/

/-- **No information is a point mass at the prior** (Strzalecki, p. 173). -/
theorem claim_A_6_no_information {p : S → ℝ} (hp : p ∈ beliefSet S) {b : M → ℝ}
    (hb : b ∈ beliefSet M) : inducedLaw p (fun _ => b) = Finsupp.single p 1 := by
  rw [inducedLaw]
  simp only [claim_5_1_uninformative hp]
  rw [← Finsupp.single_finsetSum, sum_messageProb hp fun _ => hb]

omit [Fintype M] [Fintype M'] in
/-- Every distribution over posteriors is a dilation of the point mass at its mean: adding
information splits this mass (Strzalecki, p. 173). -/
theorem claim_A_6_least {μ : (S → ℝ) →₀ ℝ} (hμ : IsBeliefLaw μ) :
    IsDilation μ (Finsupp.single (lawMean μ) 1) := by
  classical
  refine ⟨fun q => if q = lawMean μ then μ else Finsupp.single q 1, fun q hq => ?_, fun r => ?_⟩
  · by_cases h : q = lawMean μ
    · simp only [ite_eq_left h]
      exact ⟨hμ, h.symm⟩
    · simp only [ite_eq_right h]
      have h1 := isBeliefLaw_sum_single (T := {()}) (q := fun _ => q) (w := fun _ => (1 : ℝ))
        (fun _ _ => zero_le_one) (Finset.sum_singleton _ _) fun _ _ => hq
      rw [Finset.sum_singleton] at h1
      refine ⟨h1, funext fun s => ?_⟩
      rw [lawMean, lawIntegral, Finsupp.sum_single_index (zero_mul _), one_mul]
  · rw [lawIntegral, Finsupp.sum_single_index (zero_mul _), one_mul]
    simp only [↓reduceIte]

/-- **A perfectly informative experiment splits the prior into the vertices of the simplex**
(Strzalecki, p. 173). -/
theorem claim_A_6_full_information (p : S → ℝ) :
    inducedLaw p (fun s => certainty s) = ∑ s, Finsupp.single (certainty s) (p s) := by
  classical
  have h1 : ∀ s, messageProb p (fun s => certainty s) s = p s := by
    intro s
    simp [messageProb, certainty]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [h1]
  by_cases h : p s = 0
  · rw [h, Finsupp.single_zero, Finsupp.single_zero]
  · congr 1
    funext s'
    rw [posterior, h1, ite_eq_right h, certainty, certainty]
    by_cases h2 : s' = s
    · rw [ite_eq_left h2.symm, ite_eq_left h2, h2, mul_one, div_self h]
    · rw [ite_eq_right (Ne.symm h2), ite_eq_right h2, mul_zero, zero_div]

omit [Fintype M] [Fintype M'] in
/-- Full information is a dilation of every distribution over posteriors with the same mean. -/
theorem claim_A_6_greatest (μ : (S → ℝ) →₀ ℝ) :
    IsDilation (∑ s, Finsupp.single (certainty s) (lawMean μ s)) μ := by
  classical
  refine ⟨fun q => ∑ s, Finsupp.single (certainty s) (q s), fun q hq => ⟨?_, ?_⟩, fun r => ?_⟩
  · exact isBeliefLaw_sum_single (fun s _ => hq.1 s) hq.2 fun s _ => certainty_mem s
  · funext s
    rw [lawMean, lawIntegral_sum_single]
    simp [certainty]
  · simp only [Finsupp.finsetSum_apply, lawIntegral_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Finsupp.single_apply, lawMean, lawIntegral_eq_sum]
    split_ifs
    · rfl
    · simp

omit [Fintype S] [Fintype M'] in
/-- Every experiment is a garbling of the perfectly informative one, and every uninformative
experiment is a garbling of every experiment. -/
theorem claim_A_6_extremes [Fintype S] {β : S → M → ℝ} (hβ : IsExperiment β) {b : M' → ℝ}
    [Fintype M'] (hb : b ∈ beliefSet M') :
    IsGarbling β (fun s => certainty s) ∧ IsGarbling (fun _ => b) β := by
  classical
  refine ⟨⟨β, hβ, fun s m => ?_⟩, ⟨fun _ => b, fun _ => hb, fun s m' => ?_⟩⟩
  · simp [certainty]
  · rw [← Finset.mul_sum, (hβ s).2, mul_one]

end Strzalecki.BayesianChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The Bayesian model for general states and messages

Strzalecki, *Stochastic Choice Theory*, Sections 5.1.1, 5.1.3 and 5.1.4 (pp. 62-66): posteriors for
arbitrary measurable spaces of states and messages, state-dependent stochastic choice functions
with a Bayes representation (Definition 5.1), distributions over posteriors (Definition 5.2) and
average Bayes representations (Definition 5.3).

* As in footnote 2, an experiment is a Markov kernel `β` from states to messages, and the posterior
  a Markov kernel `q` from messages to states: `IsPosterior p β q` says that prior and experiment
  give the same joint distribution as the law of the message and the posterior. Such a `q` exists
  for every standard Borel space of states and is unique up to a set of messages of probability
  zero. `claim_5_1_bayes_rule` and `isPosterior_of_density` are Bayes' rule for finite sets and
  for densities.
* Definition 5.1 does not say whether the tie-breaker may depend on the state. It may here; with a
  common tie-breaker see `claim_5_1_unconditional`.
* Two conditions are added that the book does not mention: `v(x, ·)` is integrable with respect to
  the prior, and in Definition 5.3 the choice probabilities are measurable functions of the state.
-/

namespace Strzalecki.BayesianChoice

open MeasureTheory ProbabilityTheory RandomUtility

universe u

variable {S M : Type*} [MeasurableSpace S] [MeasurableSpace M]

/-! ### Posteriors -/

/-- `q` is a **posterior** for the prior `p` and the experiment `β` (Strzalecki, p. 63, footnote 2):
a regular conditional probability of the state given the message. -/
def IsPosterior (p : Measure S) (β : Kernel S M) (q : Kernel M S) : Prop :=
  (β ∘ₘ p) ⊗ₘ q = (p ⊗ₘ β).map Prod.swap

/-- **Posteriors exist** if the set of states is a standard Borel space (footnote 2, p. 63). -/
theorem exists_isPosterior [StandardBorelSpace S] [Nonempty S] (p : Measure S) [IsFiniteMeasure p]
    (β : Kernel S M) [IsFiniteKernel β] : ∃ q : Kernel M S, IsMarkovKernel q ∧ IsPosterior p β q :=
  ⟨ProbabilityTheory.posterior β p, inferInstance, compProd_posterior_eq_map_swap⟩

/-- **The posterior is unique** up to a set of messages of probability zero. -/
theorem IsPosterior.ae_eq [StandardBorelSpace S] [Nonempty S] {p : Measure S} [IsFiniteMeasure p]
    {β : Kernel S M} [IsFiniteKernel β] {q q' : Kernel M S} [IsFiniteKernel q] [IsFiniteKernel q']
    (h : IsPosterior p β q) (h' : IsPosterior p β q') : ∀ᵐ m ∂(β ∘ₘ p), q m = q' m :=
  (ae_eq_posterior_of_compProd_eq h).trans (ae_eq_posterior_of_compProd_eq h').symm

variable {p : Measure S} [IsProbabilityMeasure p] {β : Kernel S M} [IsMarkovKernel β]
  {q : Kernel M S} [IsMarkovKernel q]

/-- The defining property of a posterior on rectangles: both sides are the probability that the
state is in `E` and the message in `F`. -/
theorem isPosterior_iff : IsPosterior p β q ↔ ∀ (E : Set S) (F : Set M), MeasurableSet E →
    MeasurableSet F → ∫⁻ m in F, q m E ∂(β ∘ₘ p) = ∫⁻ s in E, β s F ∂p := by
  have h : ∀ (E : Set S) (F : Set M), MeasurableSet E → MeasurableSet F →
      ((β ∘ₘ p) ⊗ₘ q) (F ×ˢ E) = ∫⁻ m in F, q m E ∂(β ∘ₘ p) ∧
        ((p ⊗ₘ β).map Prod.swap) (F ×ˢ E) = ∫⁻ s in E, β s F ∂p := by
    intro E F hE hF
    refine ⟨Measure.compProd_apply_prod hF hE, ?_⟩
    rw [Measure.map_apply measurable_swap (hF.prod hE), Set.preimage_swap_prod,
      Measure.compProd_apply_prod hE hF]
  constructor
  · intro hq E F hE hF
    rw [← (h E F hE hF).1, ← (h E F hE hF).2, hq]
  · intro hq
    exact Measure.ext_prod fun {F E} hF hE => by
      rw [(h E F hE hF).1, (h E F hE hF).2, hq E F hE hF]

/-- Expectations may be computed by drawing first the state and then the message, or first the
message and then the state from the posterior. -/
theorem IsPosterior.integral_eq (h : IsPosterior p β q) {f : S → M → ℝ}
    (hf : Integrable (Function.uncurry f) (p ⊗ₘ β)) :
    ∫ s, ∫ m, f s m ∂β s ∂p = ∫ m, ∫ s, f s m ∂q m ∂(β ∘ₘ p) := by
  have h1 : Integrable (fun z : M × S => f z.2 z.1) ((β ∘ₘ p) ⊗ₘ q) := by
    rw [h]
    exact (integrable_map_equiv MeasurableEquiv.prodComm _).2 hf
  have h2 := Measure.integral_compProd h1
  rw [h] at h2
  rw [← h2]
  refine (Measure.integral_compProd hf).symm.trans ?_
  exact (integral_map_equiv MeasurableEquiv.prodComm fun z : M × S => f z.2 z.1).symm

omit [IsProbabilityMeasure p] [IsMarkovKernel q] in
/-- The message has the law `β ∘ₘ p`, and the joint law of state and message has this marginal. -/
theorem integrable_uncurry_snd [IsProbabilityMeasure p] {f : M → ℝ}
    (hf : Integrable f (β ∘ₘ p)) : Integrable (Function.uncurry fun _ : S => f) (p ⊗ₘ β) := by
  have h := (Measure.integrable_compProd_snd_iff (μ := p) (κ := β) hf.1).2 hf
  exact h

omit [IsMarkovKernel q] in
/-- A function of the state is integrable for the joint law. -/
theorem integrable_uncurry_fst {f : S → ℝ} (hf : Integrable f p) :
    Integrable (Function.uncurry fun s (_ : M) => f s) (p ⊗ₘ β) := by
  have h : (p ⊗ₘ β).map Prod.fst = p := Measure.fst_compProd p β
  rw [← h] at hf
  exact hf.comp_measurable measurable_fst

/-- An integrable function of the state is integrable for almost every posterior. -/
theorem IsPosterior.ae_integrable (h : IsPosterior p β q) {f : S → ℝ} (hf : Integrable f p) :
    ∀ᵐ m ∂(β ∘ₘ p), Integrable f (q m) := by
  have h1 : Integrable (fun z : M × S => f z.2) ((β ∘ₘ p) ⊗ₘ q) := by
    rw [h]
    exact (integrable_map_equiv MeasurableEquiv.prodComm _).2 (integrable_uncurry_fst hf)
  exact ((Measure.integrable_compProd_iff h1.1).1 h1).1

/-- The posterior expectation of an integrable function of the state is an integrable function of
the message. -/
theorem IsPosterior.integrable_expectation (h : IsPosterior p β q) {f : S → ℝ} (hm : Measurable f)
    (hf : Integrable f p) : Integrable (fun m => ∫ s, f s ∂q m) (β ∘ₘ p) := by
  have h1 : Integrable (fun z : M × S => f z.2) ((β ∘ₘ p) ⊗ₘ q) := by
    rw [h]
    exact (integrable_map_equiv MeasurableEquiv.prodComm _).2 (integrable_uncurry_fst hf)
  exact ((Measure.integrable_compProd_iff h1.1).1 h1).2.mono'
    (hm.stronglyMeasurable.integral_kernel (κ := q)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun m => norm_integral_le_integral_norm _)

/-- **The martingale property of beliefs, or Bayes plausibility** (Strzalecki, p. 65): the average
posterior is the prior, for arbitrary states and messages. -/
theorem IsPosterior.martingale (h : IsPosterior p β q) : q ∘ₘ (β ∘ₘ p) = p := by
  rw [← Measure.snd_compProd, h, Measure.snd_map_swap, Measure.fst_compProd]

/-- **The martingale property for a function of the state**: on average the posterior expectation
is the prior expectation, `∫ E_{q_m} f P(dm) = E_p f`. With an indicator function this is
`∫ q(E) μ(dq) = p(E)`. -/
theorem claim_5_1_martingale_integral (h : IsPosterior p β q) {f : S → ℝ} (hf : Integrable f p) :
    ∫ m, ∫ s, f s ∂q m ∂(β ∘ₘ p) = ∫ s, f s ∂p := by
  rw [← h.integral_eq (f := fun s _ => f s) (integrable_uncurry_fst hf)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp

/-- **Bayes' rule for densities** (Strzalecki, p. 63): if the experiment has the density `b(m|s)`
with respect to a σ-finite measure `ν` on messages, then the posterior has the density
`b(m|s) / ∫ b(m|s') p(ds')` with respect to the prior. If the prior has itself a density, this is
the formula of the book. Where the denominator is zero or infinite the posterior is arbitrary. -/
theorem isPosterior_of_density {ν : Measure M} [SFinite ν] {b : S → M → ENNReal}
    (hb : Measurable (Function.uncurry b)) (hβ : ∀ s, β s = ν.withDensity (b s))
    (hq : ∀ m, ∫⁻ s, b s m ∂p ≠ 0 → ∫⁻ s, b s m ∂p ≠ ⊤ →
      q m = (∫⁻ s, b s m ∂p)⁻¹ • p.withDensity fun s => b s m) : IsPosterior p β q := by
  have he : Measurable fun m => ∫⁻ s, b s m ∂p := hb.lintegral_prod_left'
  have hswap : ∀ (E : Set S) (F : Set M),
      ∫⁻ s in E, ∫⁻ m in F, b s m ∂ν ∂p = ∫⁻ m in F, ∫⁻ s in E, b s m ∂p ∂ν := fun E F =>
    lintegral_lintegral_swap hb.aemeasurable
  have h1 : ∀ (E : Set S) (F : Set M), MeasurableSet F →
      ∫⁻ s in E, β s F ∂p = ∫⁻ m in F, ∫⁻ s in E, b s m ∂p ∂ν := by
    intro E F hF
    rw [← hswap]
    exact lintegral_congr fun s => by rw [hβ, withDensity_apply _ hF]
  have h2 : β ∘ₘ p = ν.withDensity fun m => ∫⁻ s, b s m ∂p := by
    ext F hF
    rw [Measure.bind_apply hF β.aemeasurable, withDensity_apply _ hF]
    have h3 := h1 Set.univ F hF
    simpa only [Measure.restrict_univ] using h3
  have h4 : ∀ᵐ m ∂ν, ∫⁻ s, b s m ∂p < ⊤ := by
    refine ae_lt_top he ?_
    have h5 := congrArg (fun κ : Measure M => κ Set.univ) h2
    simp only [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h5
    rw [← h5]
    exact ENNReal.one_ne_top
  refine isPosterior_iff.2 fun E F hE hF => ?_
  rw [h1 E F hF, h2, setLIntegral_withDensity_eq_setLIntegral_mul ν he (q.measurable_coe hE) hF]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [h4] with m hm
  rw [Pi.mul_apply]
  by_cases h0 : ∫⁻ s, b s m ∂p = 0
  · rw [h0, zero_mul]
    exact (le_antisymm ((setLIntegral_le_lintegral E _).trans h0.le) zero_le).symm
  · rw [hq m h0 hm.ne, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hE, ← mul_assoc,
      ENNReal.mul_inv_cancel h0 hm.ne, one_mul]

omit [IsProbabilityMeasure p] in
/-- **Perfect information**: if the message is the state, then the posterior is certain of it. -/
theorem isPosterior_id [IsProbabilityMeasure p] :
    IsPosterior p (Kernel.id : Kernel S S) (Kernel.id : Kernel S S) := by
  refine isPosterior_iff.2 fun E F hE hF => ?_
  rw [Measure.id_comp]
  simp only [Kernel.id_apply, Measure.dirac_apply' _ hE, Measure.dirac_apply' _ hF]
  rw [lintegral_indicator_one hE, lintegral_indicator_one hF, Measure.restrict_apply hE,
    Measure.restrict_apply hF, Set.inter_comm]

/-- **No information**: if the message has the same law in all states, then the posterior is the
prior. -/
theorem isPosterior_const (ν : Measure M) [IsProbabilityMeasure ν] :
    IsPosterior p (Kernel.const S ν) (Kernel.const M p) := by
  refine isPosterior_iff.2 fun E F _ hF => ?_
  simp only [Kernel.const_apply, setLIntegral_const]
  rw [Measure.bind_apply hF (Kernel.aemeasurable _)]
  simp [mul_comm]

/-! ### Finite sets of states and messages -/

/-- **Bayes' rule for finite sets, equation (5.1)** (Strzalecki, p. 63): a kernel `q` is a
posterior iff `q(s|m) = β(m|s) p(s) / ∑_{s'} β(m|s') p(s')` for every message `m` of positive
probability. -/
theorem claim_5_1_bayes_rule [Fintype S] [MeasurableSingletonClass S] [Finite M]
    [MeasurableSingletonClass M] : IsPosterior p β q ↔
      ∀ m, 0 < ∑ s, (β s).real {m} * p.real {s} → ∀ s, (q m).real {s} =
        (β s).real {m} * p.real {s} / ∑ s', (β s').real {m} * p.real {s'} := by
  have hP : ∀ m, (β ∘ₘ p).real {m} = ∑ s, (β s).real {m} * p.real {s} := by
    intro m
    rw [measureReal_def, Measure.bind_apply (measurableSet_singleton m) β.aemeasurable,
      lintegral_fintype, ENNReal.toReal_sum fun s _ => ENNReal.mul_ne_top (measure_ne_top _ _)
        (measure_ne_top _ _)]
    exact Finset.sum_congr rfl fun s _ => ENNReal.toReal_mul
  have h1 : IsPosterior p β q ↔ ∀ m s, (β ∘ₘ p).real {m} * (q m).real {s} =
      (β s).real {m} * p.real {s} := by
    have h2 : ∀ m s, ((β ∘ₘ p) ⊗ₘ q).real {(m, s)} = (β ∘ₘ p).real {m} * (q m).real {s} := by
      intro m s
      rw [← Set.singleton_prod_singleton, measureReal_def,
        Measure.compProd_apply_prod (measurableSet_singleton m) (measurableSet_singleton s),
        lintegral_singleton, ENNReal.toReal_mul, mul_comm]
      rfl
    have h3 : ∀ m s, ((p ⊗ₘ β).map Prod.swap).real {(m, s)} = (β s).real {m} * p.real {s} := by
      intro m s
      rw [measureReal_def, Measure.map_apply measurable_swap (measurableSet_singleton _),
        ← Set.singleton_prod_singleton, Set.preimage_swap_prod,
        Measure.compProd_apply_prod (measurableSet_singleton s) (measurableSet_singleton m),
        lintegral_singleton, ENNReal.toReal_mul]
      rfl
    constructor
    · intro h m s
      rw [← h2, ← h3, h]
    · intro h
      refine Measure.ext_of_singleton fun z => ?_
      have h4 := h z.1 z.2
      rw [← h2, ← h3] at h4
      exact (measureReal_eq_measureReal_iff).1 h4
  rw [h1]
  refine forall_congr' fun m => ?_
  rw [hP]
  have h0 : ∀ s, 0 ≤ (β s).real {m} * p.real {s} := fun s =>
    mul_nonneg measureReal_nonneg measureReal_nonneg
  constructor
  · intro h hm s
    rw [← h s, mul_div_cancel_left₀ _ hm.ne']
  · intro h s
    rcases (Finset.sum_nonneg fun s _ => h0 s).eq_or_lt with hm | hm
    · rw [← hm, zero_mul]
      exact ((Finset.sum_eq_zero_iff_of_nonneg fun s _ => h0 s).1 hm.symm s
        (Finset.mem_univ s)).symm
    · rw [h hm s, mul_div_cancel₀ _ hm.ne']

/-- The kernel of an experiment `b` between finite sets. -/
noncomputable def experimentKernel {S M : Type*} [MeasurableSpace S] [MeasurableSpace M]
    [Countable S] [MeasurableSingletonClass S] [Fintype M] (b : S → M → ℝ) : Kernel S M :=
  Kernel.ofFunOfCountable fun s => finiteLaw (b s)

theorem experimentKernel_apply [Countable S] [MeasurableSingletonClass S] [Fintype M]
    (b : S → M → ℝ) (s : S) : experimentKernel b s = finiteLaw (b s) := rfl

theorem isMarkovKernel_experimentKernel [Countable S] [MeasurableSingletonClass S] [Fintype M]
    {b : S → M → ℝ} (hb : IsExperiment b) : IsMarkovKernel (experimentKernel b) :=
  ⟨fun s => isProbabilityMeasure_finiteLaw (hb s).1 (hb s).2⟩

theorem finiteLaw_real_singleton [Fintype M] [MeasurableSingletonClass M] {w : M → ℝ}
    (hw : ∀ m, 0 ≤ w m) (m : M) : (finiteLaw w).real {m} = w m := by
  classical
  rw [finiteLaw_real hw, Finset.sum_filter]
  simp

/-- An integral with respect to a law on a finite set is a sum. -/
theorem integral_finiteLaw [Fintype M] [MeasurableSingletonClass M] {w : M → ℝ}
    (hw : w ∈ beliefSet M) (f : M → ℝ) : ∫ m, f m ∂finiteLaw w = ∑ m, w m * f m := by
  have := isProbabilityMeasure_finiteLaw hw.1 hw.2
  rw [integral_fintype (Integrable.of_finite)]
  exact Finset.sum_congr rfl fun m _ => by rw [finiteLaw_real_singleton hw.1, smul_eq_mul]

omit [IsProbabilityMeasure p] [IsMarkovKernel β] [IsMarkovKernel q] in
/-- **The finite model is a special case of the general one**: the posteriors of `Experiments` are
posteriors in the sense of this module. -/
theorem isPosterior_finite [Fintype S] [MeasurableSingletonClass S] [Fintype M]
    [MeasurableSingletonClass M] {p₀ : S → ℝ} (hp : p₀ ∈ beliefSet S) {b : S → M → ℝ}
    (hb : IsExperiment b) : IsPosterior (finiteLaw p₀) (experimentKernel b)
      (experimentKernel (BayesianChoice.posterior p₀ b)) := by
  have h1 := isProbabilityMeasure_finiteLaw hp.1 hp.2
  have h2 := isMarkovKernel_experimentKernel hb
  have h3 : IsMarkovKernel (experimentKernel (BayesianChoice.posterior p₀ b)) :=
    isMarkovKernel_experimentKernel fun m => posterior_mem hp fun s => (hb s).1 m
  refine claim_5_1_bayes_rule.2 fun m hm s => ?_
  simp only [experimentKernel_apply, finiteLaw_real_singleton hp.1,
    finiteLaw_real_singleton (hb _).1] at hm ⊢
  rw [finiteLaw_real_singleton (posterior_mem hp fun s => (hb s).1 m).1]
  refine equation_5_1 ?_ s
  rw [messageProb]
  exact hm.trans_eq (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

/-! ### Distributions over posteriors -/

/-- The set `Δ(S)` as a space of beliefs, with the kernel that draws a state from a belief. -/
def beliefKernel (S : Type*) [MeasurableSpace S] : Kernel (ProbabilityMeasure S) S :=
  ⟨fun q => q, measurable_subtype_coe⟩

theorem isMarkovKernel_beliefKernel (S : Type*) [MeasurableSpace S] :
    IsMarkovKernel (beliefKernel S) := ⟨fun q => q.2⟩

/-- The posterior as a random belief. -/
def posteriorBelief (q : Kernel M S) [IsMarkovKernel q] (m : M) : ProbabilityMeasure S :=
  ⟨q m, inferInstance⟩

omit [IsProbabilityMeasure p] [IsMarkovKernel β] in
theorem measurable_posteriorBelief : Measurable (posteriorBelief q) := q.measurable.subtype_mk

/-- **Every distribution over posteriors comes from a prior and an experiment** (Strzalecki,
p. 66), for a finite set `S` of states and an arbitrary probability measure `μ` on `Δ(S)`: the prior
is the mean `p_μ = ∫ q μ(dq)`, the message is the posterior itself, and it has the law `μ`. The
prior is unique by `IsPosterior.martingale`. -/
theorem claim_5_1_every_measure [Finite S] [MeasurableSingletonClass S]
    (μ : Measure (ProbabilityMeasure S)) [IsProbabilityMeasure μ] :
    ∃ β : Kernel S (ProbabilityMeasure S), IsMarkovKernel β ∧
      β ∘ₘ (beliefKernel S ∘ₘ μ) = μ ∧
        IsPosterior (beliefKernel S ∘ₘ μ) β (beliefKernel S) := by
  classical
  have := Fintype.ofFinite S
  have hK := isMarkovKernel_beliefKernel S
  set p := beliefKernel S ∘ₘ μ with hp
  have hpr : IsProbabilityMeasure p := by
    rw [hp]
    infer_instance
  have hm : ∀ s, Measurable fun q : ProbabilityMeasure S => (q : Measure S) {s} := fun s =>
    (beliefKernel S).measurable_coe (measurableSet_singleton s)
  have hps : ∀ s, p {s} = ∫⁻ q : ProbabilityMeasure S, (q : Measure S) {s} ∂μ := fun s =>
    Measure.bind_apply (measurableSet_singleton s) (beliefKernel S).aemeasurable
  let β : Kernel S (ProbabilityMeasure S) := Kernel.ofFunOfCountable fun s =>
    if p {s} = 0 then μ else (p {s})⁻¹ • μ.withDensity fun q => (q : Measure S) {s}
  have h1 : ∀ s F, MeasurableSet F →
      p {s} * β s F = ∫⁻ q in F, (q : Measure S) {s} ∂μ := by
    intro s F hF
    by_cases h : p {s} = 0
    · rw [h, zero_mul]
      rw [hps] at h
      exact (le_antisymm ((setLIntegral_le_lintegral F _).trans h.le) zero_le).symm
    · have h2 : β s = (p {s})⁻¹ • μ.withDensity fun q => (q : Measure S) {s} := ite_eq_right h
      rw [h2, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hF, ← mul_assoc,
        ENNReal.mul_inv_cancel h (measure_ne_top _ _), one_mul]
  have hβ : IsMarkovKernel β := by
    refine ⟨fun s => ⟨?_⟩⟩
    by_cases h : p {s} = 0
    · have h2 : β s = μ := ite_eq_left h
      rw [h2, measure_univ]
    · have h2 := h1 s Set.univ MeasurableSet.univ
      rw [Measure.restrict_univ, ← hps] at h2
      exact (ENNReal.mul_right_inj h (measure_ne_top _ _)).1 (h2.trans (mul_one _).symm)
  have h3 : ∀ (E : Set S) (F : Set (ProbabilityMeasure S)), MeasurableSet F →
      ∫⁻ s in E, β s F ∂p = ∫⁻ q in F, (q : Measure S) E ∂μ := by
    intro E F hF
    have hE : MeasurableSet E := E.toFinite.measurableSet
    have h4 : ∀ q : ProbabilityMeasure S, (q : Measure S) E =
        ∑ s, E.indicator (fun s => (q : Measure S) {s}) s := by
      intro q
      rw [← lintegral_indicator_one hE, lintegral_fintype]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : s ∈ E
      · simp [hs]
      · simp [hs]
    rw [← lintegral_indicator hE, lintegral_fintype]
    simp only [h4]
    rw [lintegral_finsetSum _ fun s _ => ?_]
    · refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : s ∈ E
      · simp only [Set.indicator_of_mem hs]
        rw [mul_comm, h1 s F hF]
      · simp only [Set.indicator_of_notMem hs, zero_mul, lintegral_zero]
    · by_cases hs : s ∈ E
      · simp only [Set.indicator_of_mem hs]
        exact hm s
      · simp only [Set.indicator_of_notMem hs]
        exact measurable_const
  have h5 : β ∘ₘ p = μ := by
    ext F hF
    rw [Measure.bind_apply hF β.aemeasurable, ← Measure.restrict_univ (μ := p),
      h3 Set.univ F hF]
    simp
  refine ⟨β, hβ, h5, isPosterior_iff.2 fun E F _ hF => ?_⟩
  rw [h3 E F hF, h5]
  rfl

/-! ### Representations -/

variable {X : Type u}

variable (p : Measure S) (β : Kernel S M) (q : Kernel M S) (v : X → S → ℝ)
    (ρ : S → SCF X) in
/-- **Definition 5.1** (Strzalecki, p. 64): the state-dependent stochastic choice function
`(ρ^s)_{s ∈ S}` has a **Bayes representation** with prior `p`, experiment `β` and utility
`v : X × S → ℝ`. For every state `s` the agent maximizes `E_{q_m} v(x)` for the random message `m`
with law `β s`, and ties are broken as in Section 1.6; the tie-breaker may depend on `s`. The
kernel `q` is the posterior. -/
structure BayesRep : Prop where
  prior : IsProbabilityMeasure p
  experiment : IsMarkovKernel β
  markov : IsMarkovKernel q
  posterior : IsPosterior p β q
  measurable : ∀ x, Measurable (v x)
  integrable : ∀ x, Integrable (v x) p
  choice : ∀ s, ∃ (Ψ : Type u) (_ : MeasurableSpace Ψ) (Q : Measure Ψ) (W : Ψ → X → ℝ),
    TieBreakerRep (β s) Q (fun m x => ∫ s', v x s' ∂q m) W (ρ s)

/-- `(ρ^s) ∼ Bayes` (Definition 5.1, p. 64) for a given space of states. -/
def HasBayesRep (ρ : S → SCF X) : Prop := ∃ (M : Type u) (_ : MeasurableSpace M) (p : Measure S)
  (β : Kernel S M) (q : Kernel M S) (v : X → S → ℝ), BayesRep p β q v ρ

variable (μ : Measure (ProbabilityMeasure S)) (v : X → S → ℝ) (ρ : SCF X) in
/-- **Definition 5.2** (Strzalecki, p. 66): `ρ` is represented by the **distribution over
posteriors** `μ` on `Δ(S)`: the agent maximizes `E_q v(x)` for a random belief `q` with law `μ`, and
ties are broken with a tie-breaker. -/
structure PosteriorRep : Prop where
  measurable : ∀ x, Measurable (v x)
  integrable : ∀ x, ∀ᵐ (q : ProbabilityMeasure S) ∂μ, Integrable (v x) (q : Measure S)
  choice : ∃ (Ψ : Type u) (_ : MeasurableSpace Ψ) (Q : Measure Ψ) (W : Ψ → X → ℝ),
    TieBreakerRep μ Q (fun q x => ∫ s, v x s ∂(q : Measure S)) W ρ

/-- `ρ ∼` distribution over posteriors (Definition 5.2, p. 66), for some space of states. -/
def HasPosteriorRep (ρ : SCF X) : Prop := ∃ (S : Type u) (_ : MeasurableSpace S)
  (μ : Measure (ProbabilityMeasure S)) (v : X → S → ℝ), PosteriorRep μ v ρ

/-- `ρ` is the average of the state-dependent `ρ^s` according to the distribution `μ` of states. The
choice probabilities are assumed to be measurable in `s`, so that the average is defined. -/
structure IsAverage (μ : Measure S) (ρs : S → SCF X) (ρ : SCF X) : Prop where
  isProb : IsProbabilityMeasure μ
  measurable : ∀ A x, Measurable fun s => (ρs s).P A x
  prob_eq : ∀ A : Finset X, ∀ x ∈ A, ρ.P A x = ∫ s, (ρs s).P A x ∂μ

/-- **Definition 5.3** (Strzalecki, p. 66): `ρ ∼` **average Bayes**: `ρ` is the average of some
`(ρ^s)` with a Bayes representation, according to a true distribution of states `μ` (the book's
`π`) that is absolutely continuous with respect to the prior. -/
def HasAverageBayesRep (ρ : SCF X) : Prop :=
  ∃ (S M : Type u) (_ : MeasurableSpace S) (_ : MeasurableSpace M) (p : Measure S) (β : Kernel S M)
    (q : Kernel M S) (v : X → S → ℝ) (ρs : S → SCF X) (μ : Measure S),
      BayesRep p β q v ρs ∧ μ ≪ p ∧ IsAverage μ ρs ρ

/-- **Definition 5.3, rational expectations** (Strzalecki, p. 66): average Bayes where the prior is
the true distribution of the states. -/
def HasRationalExpectationsRep (ρ : SCF X) : Prop :=
  ∃ (S M : Type u) (_ : MeasurableSpace S) (_ : MeasurableSpace M) (p : Measure S) (β : Kernel S M)
    (q : Kernel M S) (v : X → S → ℝ) (ρs : S → SCF X),
      BayesRep p β q v ρs ∧ IsAverage p ρs ρ

/-- Rational expectations are a special case of average Bayes. -/
theorem HasRationalExpectationsRep.hasAverageBayesRep {ρ : SCF X}
    (h : HasRationalExpectationsRep ρ) : HasAverageBayesRep ρ := by
  obtain ⟨S, M, mS, mM, p, β, q, v, ρs, h, ha⟩ := h
  exact ⟨S, M, mS, mM, p, β, q, v, ρs, p, h, Measure.AbsolutelyContinuous.rfl, ha⟩

/-! ### Formulas without ties, and the average over the states -/

/-- If a random utility has no ties, then a tie-breaker has no effect. -/
theorem tieBreakerRep_ruRep {Ω Ψ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ] {P : Measure Ω}
    {Q : Measure Ψ} {U : Ω → X → ℝ} {W : Ψ → X → ℝ} {ρ : SCF X} (h : TieBreakerRep P Q U W ρ)
    (hP : IsProper P U) : RURep P U ρ := by
  have := h.isProb
  have := h.isProb_tie
  refine ⟨h.isProb, h.measurable, fun A x hx => ?_⟩
  rw [h.prob_eq A x hx, real_tieEvent h.measurable h.measurable_tie,
    ← integral_indicator_one (measurableSet_argmaxEvent h.measurable A x)]
  refine integral_congr_ae ?_
  filter_upwards [hP A ⟨x, hx⟩] with ω hω
  obtain ⟨z, hz, hu⟩ := hω
  by_cases hm : ω ∈ argmaxEvent U A x
  · have h1 : {ψ | (ω, ψ) ∈ tieEvent U W A x} = Set.univ := by
      refine Set.eq_univ_of_forall fun ψ => ⟨mem_maximizers.2 ⟨hx, hm⟩, fun y hy => ?_⟩
      rw [hu y (mem_maximizers.1 hy), hu x ⟨hx, hm⟩]
    rw [Set.indicator_of_mem hm, h1, probReal_univ]
    rfl
  · have h1 : {ψ | (ω, ψ) ∈ tieEvent U W A x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ψ hψ => hm (mem_maximizers.1 hψ.1).2
    rw [Set.indicator_of_notMem hm, h1, measureReal_empty]

omit [IsProbabilityMeasure p] [IsMarkovKernel β] [IsMarkovKernel q] in
/-- **The interim choice probabilities** (Strzalecki, p. 63): without ties
`ρ^s(x, A) = β_s({m : E_{q_m} v(x) = max_{y ∈ A} E_{q_m} v(y)})`. -/
theorem claim_5_1_interim {v : X → S → ℝ} {ρ : S → SCF X} (h : BayesRep p β q v ρ) {s : S}
    (hs : IsProper (β s) fun m x => ∫ s', v x s' ∂q m) {A : Finset X} {x : X} (hx : x ∈ A) :
    (ρ s).P A x =
      (β s).real {m | ∫ s', v x s' ∂q m = A.sup' ⟨x, hx⟩ fun y => ∫ s', v y s' ∂q m} := by
  obtain ⟨Ψ, mΨ, Q, W, h1⟩ := h.choice s
  rw [(tieBreakerRep_ruRep h1 hs).prob_eq A x hx]
  congr 1
  ext m
  constructor
  · intro hm
    exact le_antisymm (Finset.le_sup' (fun y => ∫ s', v y s' ∂q m) hx) (Finset.sup'_le _ _ hm)
  · intro hm y hy
    exact (Finset.le_sup' (fun y => ∫ s', v y s' ∂q m) hy).trans (le_of_eq hm.symm)

/-- The integral of a bounded function of the message, computed state by state. -/
theorem integral_message {μ : Measure S} [IsProbabilityMeasure μ] {f : M → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ m, |f m| ≤ C) : ∫ s, ∫ m, f m ∂β s ∂μ = ∫ m, f m ∂(β ∘ₘ μ) := by
  have h1 : Integrable f (β ∘ₘ μ) := Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall hC)
  have h2 := Measure.integral_compProd (integrable_uncurry_snd (β := β) h1)
  simp only [Function.uncurry_apply_pair] at h2
  rw [← h2, ← Measure.snd_compProd, Measure.snd,
    integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
  rfl

/-- **The unconditional choice probabilities** (Strzalecki, p. 66, and the step (ii) to (iv) of
Proposition 5.4): if all states have the same tie-breaker, then the average of the `ρ^s` according
to `μ` is represented by the average distribution over posteriors, with the same tie-breaker. For
tie-breakers that depend on the state see `proposition_5_4_step_printed_false`. -/
theorem claim_5_1_unconditional {v : X → S → ℝ} (hv : ∀ x, Measurable (v x)) {μ : Measure S}
    {ρs : S → SCF X} {ρ : SCF X} (ha : IsAverage μ ρs ρ) {Ψ : Type*} [MeasurableSpace Ψ]
    {Q : Measure Ψ} {W : Ψ → X → ℝ}
    (h : ∀ s, TieBreakerRep (β s) Q (fun m x => ∫ s', v x s' ∂q m) W (ρs s)) :
    TieBreakerRep ((β ∘ₘ μ).map (posteriorBelief q)) Q
      (fun q x => ∫ s, v x s ∂(q : Measure S)) W ρ := by
  have := ha.isProb
  have hne : Nonempty S := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have h1 : μ Set.univ = 0 := by
      rw [Set.univ_eq_empty_iff.2 hn, measure_empty]
    rw [measure_univ] at h1
    exact one_ne_zero h1
  have h0 := h hne.some
  have := h0.isProb_tie
  have := isMarkovKernel_beliefKernel S
  have hm := measurable_posteriorBelief (q := q)
  have hU : Measurable fun (q : ProbabilityMeasure S) x => ∫ s, v x s ∂(q : Measure S) :=
    measurable_pi_iff.2 fun x =>
      ((hv x).stronglyMeasurable.integral_kernel (κ := beliefKernel S)).measurable
  refine ⟨inferInstance, h0.isProb_tie, hU,
    h0.measurable_tie, h0.proper, fun A x hx => ?_⟩
  let g : ProbabilityMeasure S → ℝ := fun r => Q.real {ψ | (r, ψ) ∈ tieEvent
    (fun (q : ProbabilityMeasure S) x => ∫ s, v x s ∂(q : Measure S)) W A x}
  have hg : Measurable g := (measurable_measure_prodMk_left
    (measurableSet_tieEvent hU h0.measurable_tie A x)).ennreal_toReal
  have hgm : Measurable fun m => g (posteriorBelief q m) := hg.comp hm
  rw [real_tieEvent hU h0.measurable_tie, integral_map hm.aemeasurable hg.aestronglyMeasurable,
    ha.prob_eq A x hx, ← integral_message (β := β) hgm (C := 1) fun m => by
      rw [abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  exact ((h s).prob_eq A x hx).trans (real_tieEvent (h s).measurable h0.measurable_tie A x)

end Strzalecki.BayesianChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Random utility and average Bayesian learning are equivalent

Strzalecki, *Stochastic Choice Theory*, Section 5.1.4 (pp. 66-68): Proposition 5.4.

* The proof goes from (ii) to (i) directly: the Block-Marschak polynomials are linear in the choice
  probabilities, so they stay nonnegative if one averages over the states. This allows a different
  tie-breaker in every state.
* The book goes from (ii) to (iv) with the average distribution over posteriors and an average of
  the tie-breakers. This works if the tie-breakers do not depend on the state
  (`claim_5_1_unconditional`), but not in general: `proposition_5_4_step_printed_false`.
-/

namespace Strzalecki.BayesianChoice

open MeasureTheory ProbabilityTheory RandomUtility

universe u

variable {X : Type u}

/-- Each `ρ^s` in a Bayes representation is a random utility model, for a finite set `X`. -/
theorem BayesRep.hasRU [Finite X] {S M : Type*} [MeasurableSpace S] [MeasurableSpace M]
    {p : Measure S} {β : Kernel S M} {q : Kernel M S} {v : X → S → ℝ} {ρ : S → SCF X}
    (h : BayesRep p β q v ρ) (s : S) : HasRU (ρ s) := by
  obtain ⟨_, _, _, _, h1⟩ := h.choice s
  exact h1.hasRU

/-- **Averages of random utility models are random utility models**, for a finite set `X` and an
arbitrary distribution of states. -/
theorem hasRU_average [Finite X] {S : Type*} [MeasurableSpace S] {μ : Measure S} {ρs : S → SCF X}
    {ρ : SCF X} (ha : IsAverage μ ρs ρ) (h : ∀ s, HasRU (ρs s)) : HasRU ρ := by
  classical
  have := Fintype.ofFinite X
  have := ha.isProb
  refine (blockMarschakAxiom_iff_hasRU ρ).1 fun A x hx => ?_
  have hint : ∀ B : Finset X, Integrable (fun s => (ρs s).P B x) μ := fun B =>
    Integrable.of_bound (ha.measurable B x).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg ((ρs s).nonneg B x)]
        exact (ρs s).le_one B x)
  have h1 : bmPolynomial ρ.P x A = ∫ s, bmPolynomial (ρs s).P x A ∂μ := by
    simp only [bmPolynomial]
    rw [integral_finsetSum _ fun B _ => (hint B).const_mul _]
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [integral_const_mul, ha.prob_eq B x ((Finset.mem_filter.1 hB).2 hx)]
  rw [h1]
  exact integral_nonneg fun s => theorem_2_9 (h s) A x hx

/-- **Proposition 5.4, (ii) implies (i)** (Strzalecki, p. 67), for spaces of states and messages in
any universe. -/
theorem proposition_5_4_ii_i [Finite X] {S M : Type*} [MeasurableSpace S] [MeasurableSpace M]
    {p : Measure S} {β : Kernel S M} {q : Kernel M S} {v : X → S → ℝ} {ρs : S → SCF X}
    (h : BayesRep p β q v ρs) {μ : Measure S} {ρ : SCF X} (ha : IsAverage μ ρs ρ) : HasRU ρ :=
  hasRU_average ha fun s => h.hasRU s

/-- **Proposition 5.4, (iv) implies (i)** (Strzalecki, p. 67). -/
theorem proposition_5_4_iv_i [Finite X] {S : Type*} [MeasurableSpace S]
    {μ : Measure (ProbabilityMeasure S)} {v : X → S → ℝ} {ρ : SCF X} (h : PosteriorRep μ v ρ) :
    HasRU ρ := by
  obtain ⟨_, _, _, _, h1⟩ := h.choice
  exact h1.hasRU

/-- A tie-breaker that is never used: a random utility representation is one with any proper
tie-breaker. -/
theorem ruRep_tieBreakerRep [Finite X] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → X → ℝ} {ρ : SCF X} (h : RURep P U ρ) :
    ∃ (Ψ : Type u) (_ : MeasurableSpace Ψ) (Q : Measure Ψ) (W : Ψ → X → ℝ),
      TieBreakerRep P Q U W ρ := h.uniformTieRep.exists_tieBreaker

/-- **Proposition 5.4, (i) implies (iii)** (Strzalecki, p. 67): the state is the utility of the
agent, who learns it perfectly. -/
theorem proposition_5_4_i_iii [Finite X] {ρ : SCF X} (h : HasRU ρ) :
    HasRationalExpectationsRep ρ := by
  classical
  have := Fintype.ofFinite X
  obtain ⟨w, ⟨h0, h1⟩, hρ⟩ := (hasPreferenceRep_iff_hasRU ρ).2 h
  let S := CE.StochasticChoice.StrictUtility X
  let _ : MeasurableSpace S := ⊤
  have : MeasurableSingletonClass S := ⟨fun _ => trivial⟩
  let v : X → S → ℝ := fun x o => ((o x : ℕ) : ℝ)
  have hp := isProbabilityMeasure_finiteLaw h0 h1
  have hinj : ∀ (o : S) x y, v x o = v y o → x = y := fun o x y he =>
    o.injective (Fin.ext (Nat.cast_injective he))
  -- the choice of the agent in state `o`
  have hprop : ∀ o : S, IsProper (Measure.dirac o) fun (o' : S) x => v x o' := fun o =>
    isProper_iff.2 fun x y hxy => Filter.Eventually.of_forall fun o' he => hxy (hinj o' x y he)
  have hr := fun o : S => ruRep_scfOfProper (Measure.dirac o) (fun (o' : S) x => v x o')
    measurable_from_top (hprop o)
  refine ⟨S, S, ⊤, ⊤, finiteLaw w, Kernel.id, Kernel.id, v,
    fun o => scfOfProper (Measure.dirac o) _ measurable_from_top (hprop o),
    ⟨hp, inferInstance, inferInstance, ?_, fun _ => measurable_from_top,
      fun _ => Integrable.of_finite, fun o => ?_⟩, hp, fun _ _ => measurable_from_top,
    fun A x hx => ?_⟩
  · exact isPosterior_id
  · have h2 : (fun (m : S) x => ∫ s', v x s' ∂(Kernel.id : Kernel S S) m) = fun m x => v x m := by
      funext m x
      rw [Kernel.id_apply, integral_dirac]
    rw [h2, Kernel.id_apply]
    exact ruRep_tieBreakerRep (hr o)
  · rw [hρ A trivial x hx, integral_finiteLaw ⟨h0, h1⟩, Finset.sum_filter]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [(hr o).prob_eq A x hx, measureReal_def,
      Measure.dirac_apply' _ (measurableSet_argmaxEvent measurable_from_top A x)]
    have h3 : o ∈ argmaxEvent (fun (o' : S) x => v x o') A x ↔ ∀ y ∈ A, o y ≤ o x :=
      forall₂_congr fun y _ => Nat.cast_le (α := ℝ)
    by_cases h4 : ∀ y ∈ A, o y ≤ o x
    · rw [ite_eq_left h4, Set.indicator_of_mem (h3.2 h4)]
      simp
    · rw [ite_eq_right h4, Set.indicator_of_notMem fun h => h4 (h3.1 h)]
      simp

/-- **Proposition 5.4, (i) implies (iv)** (Strzalecki, p. 67): the posterior is certain of the
utility. -/
theorem proposition_5_4_i_iv [Finite X] {ρ : SCF X} (h : HasRU ρ) : HasPosteriorRep ρ := by
  obtain ⟨Ω, m, P, U, h⟩ := h
  have := h.isProb
  let d : Ω → ProbabilityMeasure Ω := fun ω => ⟨Measure.dirac ω, inferInstance⟩
  have hd : Measurable d := Measure.measurable_dirac.subtype_mk
  have hUx : ∀ x, Measurable fun ω => U ω x := measurable_pi_iff.1 h.measurable
  have hK := isMarkovKernel_beliefKernel Ω
  have hV : Measurable fun (q : ProbabilityMeasure Ω) x => ∫ ω, U ω x ∂(q : Measure Ω) :=
    measurable_pi_iff.2 fun x =>
      ((hUx x).stronglyMeasurable.integral_kernel (κ := beliefKernel Ω)).measurable
  have hdU : ∀ ω x, ∫ ω', U ω' x ∂(d ω : Measure Ω) = U ω x := fun ω x =>
    integral_dirac' _ _ (hUx x).stronglyMeasurable
  refine ⟨Ω, m, P.map d, fun x ω => U ω x, hUx, fun x => ?_, ruRep_tieBreakerRep
    ⟨inferInstance, hV, fun A x hx => ?_⟩⟩
  · have h1 : MeasurableSet {q : ProbabilityMeasure Ω |
        Integrable (fun ω => U ω x) (q : Measure Ω)} :=
      ProbabilityTheory.measurableSet_integrable (κ := beliefKernel Ω)
        (hUx x).stronglyMeasurable
    refine (ae_map_iff hd.aemeasurable h1).2 (Filter.Eventually.of_forall fun ω => ?_)
    exact (integrable_const (U ω x)).congr (by
      refine (ae_eq_dirac' (hUx x)).symm.trans ?_
      exact Filter.EventuallyEq.rfl)
  · rw [map_measureReal_apply hd (measurableSet_argmaxEvent hV A x), h.prob_eq A x hx]
    congr 1
    ext ω
    simp only [argmaxEvent, Set.mem_ofPred_eq, Set.mem_preimage, hdU]

/-- **Proposition 5.4** (Strzalecki, p. 67): for a finite set `X` the following are equivalent:
(i) `ρ` has a random utility representation; (ii) `ρ ∼` average Bayes; (iii) `ρ ∼` average Bayes
with rational expectations; (iv) `ρ ∼` distribution over posteriors. -/
theorem proposition_5_4 [Finite X] (ρ : SCF X) :
    List.TFAE [HasRU ρ, HasAverageBayesRep ρ, HasRationalExpectationsRep ρ,
      HasPosteriorRep ρ] := by
  tfae_have 1 → 3 := proposition_5_4_i_iii
  tfae_have 3 → 2 := HasRationalExpectationsRep.hasAverageBayesRep
  tfae_have 2 → 1 := fun ⟨_, _, _, _, _, _, _, _, _, _, h, _, ha⟩ => proposition_5_4_ii_i h ha
  tfae_have 1 → 4 := proposition_5_4_i_iv
  tfae_have 4 → 1 := fun ⟨_, _, _, _, h⟩ => proposition_5_4_iv_i h
  tfae_finish

/-! ### Tie-breakers that depend on the state -/

/-- The utilities of the example `proposition_5_4_step_printed_false`: in state `0` the alternatives
`0` and `1` are equally good and better than `2`, in state `1` they are equally good and worse. -/
def stateTieUtility (x : Fin 3) (s : Fin 2) : ℝ :=
  if s = 0 then (if x = 2 then 0 else 1) else (if x = 2 then 1 else 0)

/-- The strict tie-breaking orders of the example: `0` over `1` in state `0`, and `1` over `0` in
state `1`. -/
def stateTieBreaker (s : Fin 2) (x : Fin 3) : ℝ :=
  if s = 0 then (if x = 0 then 1 else if x = 1 then 0 else -1)
    else (if x = 0 then 0 else if x = 1 then 1 else -1)

/-- **The step from (ii) to (iv) in the proof of Proposition 5.4 is false if the tie-breakers
depend on the state** (Strzalecki, p. 67). There is a Bayes representation with rational
expectations such that the average choice probabilities are not obtained from the average
distribution over posteriors `μ`, whatever tie-breaker is used, in particular not with an average
of the tie-breakers of the states. The proposition itself is true. -/
theorem proposition_5_4_step_printed_false :
    ∃ (p : Measure (Fin 2)) (β q : Kernel (Fin 2) (Fin 2)) (_ : IsMarkovKernel q)
      (ρs : Fin 2 → SCF (Fin 3)) (ρ : SCF (Fin 3)), BayesRep p β q stateTieUtility ρs ∧
        IsAverage p ρs ρ ∧ ¬ PosteriorRep ((β ∘ₘ p).map (posteriorBelief q)) stateTieUtility ρ := by
  classical
  let w : Fin 2 → ℝ := fun _ => 1 / 2
  have hw : w ∈ beliefSet (Fin 2) := ⟨fun _ => by norm_num [w], by norm_num [w]⟩
  have hp := isProbabilityMeasure_finiteLaw hw.1 hw.2
  have hWinj : ∀ s x y, stateTieBreaker s x = stateTieBreaker s y → x = y := by
    intro s x y
    fin_cases s <;> fin_cases x <;> fin_cases y <;> norm_num [stateTieBreaker]
  have hprop : ∀ s, IsProper (Measure.dirac PUnit.unit) fun (_ : PUnit.{1}) => stateTieBreaker s :=
    fun s => isProper_iff.2 fun x y hxy =>
      Filter.Eventually.of_forall fun _ he => hxy (hWinj s x y he)
  have hUm : Measurable fun (m : Fin 2) x => stateTieUtility x m := measurable_of_finite _
  choose ρs hρs using fun s => claim_1_6_gp_well_defined (Measure.dirac s)
    (Measure.dirac PUnit.unit) hUm (measurable_const (a := stateTieBreaker s)) (hprop s)
  have hid : (fun (m : Fin 2) x => ∫ s', stateTieUtility x s' ∂(Kernel.id : Kernel _ _) m) =
      fun m x => stateTieUtility x m := by
    funext m x
    rw [Kernel.id_apply, integral_dirac]
  have hval : ∀ s A x, x ∈ A → (ρs s).P A x =
      if x ∈ maximizers (fun x => stateTieUtility x s) A ∧
        ∀ y ∈ maximizers (fun x => stateTieUtility x s) A, stateTieBreaker s y ≤ stateTieBreaker s x
      then 1 else 0 := by
    intro s A x hx
    rw [(hρs s).prob_eq A x hx, real_tieEvent hUm measurable_const, integral_dirac]
    split_ifs with h
    · have h1 : {ψ : PUnit.{1} | (s, ψ) ∈ tieEvent (fun (m : Fin 2) x => stateTieUtility x m)
          (fun _ => stateTieBreaker s) A x} = Set.univ := Set.eq_univ_of_forall fun _ => h
      rw [h1, probReal_univ]
    · have h1 : {ψ : PUnit.{1} | (s, ψ) ∈ tieEvent (fun (m : Fin 2) x => stateTieUtility x m)
          (fun _ => stateTieBreaker s) A x} = ∅ := Set.eq_empty_of_forall_notMem fun _ => h
      rw [h1, measureReal_empty]
  let ρ : SCF (Fin 3) := SCF.mk' (fun A x => ∫ s, (ρs s).P A x ∂finiteLaw w)
    (fun A x _ => integral_nonneg fun s => (ρs s).nonneg A x) fun A hA => by
      rw [← integral_finsetSum _ fun x _ => Integrable.of_finite]
      simp only [(ρs _).sum_eq_one A hA, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hρ : ∀ A x, x ∈ A → ρ.P A x = 1 / 2 * (ρs 0).P A x + 1 / 2 * (ρs 1).P A x := by
    intro A x hx
    rw [SCF.mk'_apply hx, integral_finiteLaw hw, Fin.sum_univ_two]
  refine ⟨finiteLaw w, Kernel.id, Kernel.id, inferInstance, ρs, ρ, ⟨hp, inferInstance,
    inferInstance, ?_, fun _ => measurable_of_finite _, fun _ => Integrable.of_finite, fun s => ?_⟩,
    ⟨hp, fun _ _ => measurable_of_finite _, fun A x hx => SCF.mk'_apply hx⟩, ?_⟩
  · exact isPosterior_id
  · rw [hid, Kernel.id_apply]
    exact ⟨_, _, _, _, hρs s⟩
  · rintro ⟨-, -, Ψ, mΨ, Q, W, h⟩
    have := h.isProb_tie
    have hm := measurable_posteriorBelief (q := (Kernel.id : Kernel (Fin 2) (Fin 2)))
    -- the choice probabilities are averages over the two messages
    have hc : ∀ A x, x ∈ A → ρ.P A x =
        1 / 2 * Q.real {ψ | x ∈ maximizers (fun x => stateTieUtility x 0) A ∧
          ∀ y ∈ maximizers (fun x => stateTieUtility x 0) A, W ψ y ≤ W ψ x} +
        1 / 2 * Q.real {ψ | x ∈ maximizers (fun x => stateTieUtility x 1) A ∧
          ∀ y ∈ maximizers (fun x => stateTieUtility x 1) A, W ψ y ≤ W ψ x} := by
      intro A x hx
      have hg : Measurable fun r : ProbabilityMeasure (Fin 2) => Q.real {ψ | (r, ψ) ∈ tieEvent
          (fun (q : ProbabilityMeasure (Fin 2)) x => ∫ s, stateTieUtility x s ∂(q : Measure _))
            W A x} := (measurable_measure_prodMk_left
        (measurableSet_tieEvent h.measurable h.measurable_tie A x)).ennreal_toReal
      rw [h.prob_eq A x hx, real_tieEvent h.measurable h.measurable_tie,
        integral_map hm.aemeasurable hg.aestronglyMeasurable, Measure.id_comp,
        integral_finiteLaw hw, Fin.sum_univ_two]
      have h1 : ∀ m : Fin 2, (fun x => ∫ s, stateTieUtility x s ∂(posteriorBelief
          (Kernel.id : Kernel (Fin 2) (Fin 2)) m : Measure (Fin 2))) =
            fun x => stateTieUtility x m := fun m => congrFun hid m
      simp only [tieEvent, Set.mem_ofPred_eq, h1, w]
    have m0 : maximizers (fun x => stateTieUtility x 0) {0, 1} = {0, 1} := by
      ext x
      rw [mem_maximizers]
      fin_cases x <;> simp [stateTieUtility]
    have m1 : maximizers (fun x => stateTieUtility x 1) {0, 1} = {0, 1} := by
      ext x
      rw [mem_maximizers]
      fin_cases x <;> simp [stateTieUtility]
    have m2 : maximizers (fun x => stateTieUtility x 0) {0, 1, 2} = {0, 1} := by
      ext x
      rw [mem_maximizers]
      fin_cases x <;> simp [stateTieUtility]
    have m3 : maximizers (fun x => stateTieUtility x 1) {0, 1, 2} = {2} := by
      ext x
      rw [mem_maximizers]
      fin_cases x <;> simp [stateTieUtility]
    have h1 := hρ {0, 1} 0 (by simp)
    have h2 := hρ {0, 1, 2} 0 (by simp)
    rw [hc _ _ (by simp), hval 0 _ _ (by simp), hval 1 _ _ (by simp), m0, m1] at h1
    rw [hc _ _ (by simp), hval 0 _ _ (by simp), hval 1 _ _ (by simp), m2, m3] at h2
    norm_num [stateTieBreaker] at h1 h2
    linarith

end Strzalecki.BayesianChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Action recommendations and Obedience

Strzalecki, *Stochastic Choice Theory*, Section 5.1.5 and Appendix A.5.1 (pp. 68-69, 170-171): the
revealed posterior, Condition 5.5 (Obedience) and Proposition 5.6, for one fixed menu `A`.

* `r s x` are the choice probabilities `ρ^s(x, A)`; as an experiment with messages `x` they have the
  posterior `posterior p r x`, the revealed posterior of the book.
* As the book says, ties have to be broken depending on the message. In `BayesMenuRep` the agent
  uses a behavioral strategy `σ` that puts weight only on optimal actions, with probability one in
  every state. The strategy cannot depend on the state, which the agent does not know: with
  tie-breakers that depend on the state Obedience can fail (`proposition_5_6_state_ties`).
* Proposition 5.6 needs a prior with full support (`proposition_5_6_printed_false`), or equality of
  the choice probabilities only in states of positive probability (`proposition_5_6_support`).
* The messages in a Bayes representation are arbitrary; the set of states is finite, as in the book.
-/

namespace Strzalecki.BayesianChoice

open MeasureTheory ProbabilityTheory RandomUtility

universe u

variable {X : Type u}

/-! ### Obedience -/

/-- **Condition 5.5, Obedience** (Strzalecki, p. 68), for the choice probabilities
`r s x = ρ^s(x, A)`: if `x` is chosen with positive probability, then it is optimal in `A` at the
revealed posterior. Also called no improving action switches. -/
def Obedience {S : Type*} [Fintype S] (p : S → ℝ) (v : X → S → ℝ) (A : Finset X)
    (r : S → X → ℝ) : Prop :=
  ∀ x ∈ A, 0 < messageProb p r x → ∀ y ∈ A,
    expectedUtility v (posterior p r x) y ≤ expectedUtility v (posterior p r x) x

/-- Condition 5.5 with a maximum, as printed: `E_{q̂} v(x) = max_{y ∈ A} E_{q̂} v(y)`. -/
theorem obedience_iff_max {S : Type*} [Fintype S] (p : S → ℝ) (v : X → S → ℝ) (A : Finset X)
    (r : S → X → ℝ) : Obedience p v A r ↔ ∀ x, ∀ hx : x ∈ A, 0 < messageProb p r x →
      expectedUtility v (posterior p r x) x = menuValue v A ⟨x, hx⟩ (posterior p r x) :=
  forall₂_congr fun _ hx => imp_congr_right fun _ =>
    (expectedUtility_eq_menuValue_iff v hx _).symm

/-- Obedience in terms of the joint distribution of states and actions, without division. -/
theorem obedience_iff_joint {S : Type*} [Fintype S] {p : S → ℝ} (hp : ∀ s, 0 ≤ p s)
    (v : X → S → ℝ) {A : Finset X} {r : S → X → ℝ} (hr : ∀ s, ∀ x ∈ A, 0 ≤ r s x) :
    Obedience p v A r ↔ ∀ x ∈ A, ∀ y ∈ A,
      ∑ s, p s * r s x * v y s ≤ ∑ s, p s * r s x * v x s := by
  refine forall₂_congr fun x hx => ?_
  have h0 : ∀ s, 0 ≤ r s x := fun s => hr s x hx
  have h : ∀ y, messageProb p r x * expectedUtility v (posterior p r x) y =
      ∑ s, p s * r s x * v y s := by
    intro y
    rw [expectedUtility, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [← mul_assoc, messageProb_mul_posterior hp h0]
  constructor
  · intro h1 y hy
    rw [← h, ← h]
    rcases (messageProb_nonneg hp h0).eq_or_lt with h2 | h2
    · rw [← h2, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (h1 h2 y hy) h2.le
  · intro h1 h2 y hy
    have h3 := h1 y hy
    rw [← h, ← h] at h3
    exact le_of_mul_le_mul_left h3 h2

/-! ### Bayes representations on one menu -/

variable {S M : Type*} [MeasurableSpace S] [MeasurableSpace M] (p : Measure S)
    (β : Kernel S M) (q : Kernel M S) (v : X → S → ℝ) (A : Finset X) (σ : M → X → ℝ)
    (r : S → X → ℝ) in
/-- **A Bayes representation on the fixed menu `A`** with message-dependent tie-breaking
(Strzalecki, pp. 68-69): after the message `m` the agent chooses `x` with probability `σ m x`, and
in every state it has probability one that only optimal alternatives are chosen. The numbers
`r s x`, `x ∈ A`, are the choice probabilities in the state `s`. -/
structure BayesMenuRep : Prop where
  prior : IsProbabilityMeasure p
  experiment : IsMarkovKernel β
  markov : IsMarkovKernel q
  posterior : IsPosterior p β q
  measurable : ∀ x ∈ A, Measurable (v x)
  integrable : ∀ x ∈ A, Integrable (v x) p
  measurable_strategy : ∀ x ∈ A, Measurable fun m => σ m x
  nonneg : ∀ m, ∀ x ∈ A, 0 ≤ σ m x
  sum_eq_one : ∀ m, ∑ x ∈ A, σ m x = 1
  optimal : ∀ s, ∀ x ∈ A, ∀ y ∈ A, ∀ᵐ m ∂β s, 0 < σ m x →
    ∫ s', v y s' ∂q m ≤ ∫ s', v x s' ∂q m
  choice : ∀ s, ∀ x ∈ A, r s x = ∫ m, σ m x ∂β s

/-- The choice probabilities `r` on the menu `A` have a Bayes representation with the given prior
and the given utility (Proposition 5.6), for some space of messages. -/
def HasBayesMenuRep {S : Type*} [MeasurableSpace S] (p : Measure S) (v : X → S → ℝ) (A : Finset X)
    (r : S → X → ℝ) : Prop := ∃ (M : Type u) (_ : MeasurableSpace M) (β : Kernel S M)
  (q : Kernel M S) (σ : M → X → ℝ), BayesMenuRep p β q v A σ r

/-- **A tie-breaker that is the same in all states gives a representation on every menu**: a Bayes
representation in the sense of Definition 5.1 with a common tie-breaker is one in the sense of this
module. -/
theorem bayesMenuRep_of_common {S M : Type*} [MeasurableSpace S] [MeasurableSpace M]
    {p : Measure S} {β : Kernel S M} {q : Kernel M S} {v : X → S → ℝ} {ρ : S → SCF X}
    (h : BayesRep p β q v ρ) {Ψ : Type*} [MeasurableSpace Ψ] {Q : Measure Ψ} {W : Ψ → X → ℝ}
    (hc : ∀ s, TieBreakerRep (β s) Q (fun m x => ∫ s', v x s' ∂q m) W (ρ s)) {A : Finset X}
    (hA : A.Nonempty) : BayesMenuRep p β q v A
      (fun m x => Q.real {ψ | (m, ψ) ∈ tieEvent (fun m x => ∫ s', v x s' ∂q m) W A x})
      fun s x => (ρ s).P A x := by
  classical
  have := h.prior
  have := h.experiment
  have hne : Nonempty S := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have h1 : p Set.univ = 0 := by
      rw [Set.univ_eq_empty_iff.2 hn, measure_empty]
    rw [measure_univ] at h1
    exact one_ne_zero h1
  have h0 := hc hne.some
  have := h0.isProb_tie
  refine ⟨h.prior, h.experiment, h.markov, h.posterior, fun x _ => h.measurable x,
    fun x _ => h.integrable x, fun x _ => ?_, fun _ _ _ => measureReal_nonneg, fun m => ?_,
    fun s x _ y hy => Filter.Eventually.of_forall fun m hm => ?_, fun s x hx => ?_⟩
  · exact (measurable_measure_prodMk_left
      (measurableSet_tieEvent h0.measurable h0.measurable_tie A x)).ennreal_toReal
  · set u : X → ℝ := fun x => ∫ s', v x s' ∂q m with hu
    have hsub : maximizers u A ⊆ A := fun x hx => (mem_maximizers.1 hx).1
    rw [← h0.proper.sum_real_argmaxEvent h0.measurable_tie (maximizers_nonempty u hA),
      ← Finset.sum_subset hsub fun x _ hx => ?_]
    · refine Finset.sum_congr rfl fun x hx => ?_
      congr 1
      ext ψ
      exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
    · have h2 : {ψ | (m, ψ) ∈ tieEvent (fun m x => ∫ s', v x s' ∂q m) W A x} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ψ hψ => hx hψ.1
      rw [h2, measureReal_empty]
  · by_contra hn
    have h2 : {ψ | (m, ψ) ∈ tieEvent (fun m x => ∫ s', v x s' ∂q m) W A x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ψ hψ => hn ((mem_maximizers.1 hψ.1).2 y hy)
    rw [h2, measureReal_empty] at hm
    exact lt_irrefl _ hm
  · exact ((hc s).prob_eq A x hx).trans (real_tieEvent (hc s).measurable h0.measurable_tie A x)

variable {S M : Type*} [MeasurableSpace S] [MeasurableSpace M] {p : Measure S} {β : Kernel S M}
  {q : Kernel M S} {v : X → S → ℝ} {A : Finset X} {σ : M → X → ℝ} {r : S → X → ℝ}

/-- Mixed actions are probabilities. -/
theorem BayesMenuRep.strategy_le_one (h : BayesMenuRep p β q v A σ r) (m : M) {x : X}
    (hx : x ∈ A) : σ m x ≤ 1 := by
  rw [← h.sum_eq_one m]
  exact Finset.single_le_sum (fun y hy => h.nonneg m y hy) hx

/-- The expected payoff on the event that `x` is chosen: computed with the state-dependent choice
probabilities, or with the posteriors of the agent. -/
theorem BayesMenuRep.integral_choice (h : BayesMenuRep p β q v A σ r) {x : X} (hx : x ∈ A)
    {f : S → ℝ} (hf : Integrable f p) :
    ∫ s, r s x * f s ∂p = ∫ m, σ m x * ∫ s, f s ∂q m ∂(β ∘ₘ p) := by
  have := h.prior
  have := h.experiment
  have := h.markov
  have h1 : Integrable (Function.uncurry fun s m => σ m x * f s) (p ⊗ₘ β) :=
    (integrable_uncurry_fst (β := β) hf).bdd_mul
      ((h.measurable_strategy x hx).comp measurable_snd).aestronglyMeasurable (c := 1)
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg _ x hx)]
        exact h.strategy_le_one _ hx)
  have h2 := h.posterior.integral_eq h1
  simp only [integral_const_mul, integral_mul_const] at h2
  rw [← h2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s => by
    dsimp only
    rw [h.choice s x hx])

/-- With probability one only optimal alternatives are chosen. -/
theorem BayesMenuRep.ae_optimal (h : BayesMenuRep p β q v A σ r) {x y : X} (hx : x ∈ A)
    (hy : y ∈ A) : ∀ᵐ m ∂(β ∘ₘ p), 0 < σ m x → ∫ s, v y s ∂q m ≤ ∫ s, v x s ∂q m := by
  have hm : ∀ z ∈ A, Measurable fun m => ∫ s, v z s ∂q m := fun z hz =>
    ((h.measurable z hz).stronglyMeasurable.integral_kernel (κ := q)).measurable
  refine Measure.ae_comp_of_ae_ae ?_ (Filter.Eventually.of_forall fun s => h.optimal s x hx y hy)
  have h1 : {m | 0 < σ m x → ∫ s, v y s ∂q m ≤ ∫ s, v x s ∂q m} =
      {m | 0 < σ m x}ᶜ ∪ {m | ∫ s, v y s ∂q m ≤ ∫ s, v x s ∂q m} := by
    ext m
    exact imp_iff_not_or
  rw [h1]
  exact (measurableSet_lt measurable_const (h.measurable_strategy x hx)).compl.union
    (measurableSet_le (hm y hy) (hm x hx))

/-- **Bayes implies Obedience** (Appendix A.5.1, p. 170), for arbitrary states and messages: on the
event that `x` is chosen, no other alternative gives a higher expected payoff. -/
theorem BayesMenuRep.obedience_integral (h : BayesMenuRep p β q v A σ r) {x y : X} (hx : x ∈ A)
    (hy : y ∈ A) : ∫ s, r s x * v y s ∂p ≤ ∫ s, r s x * v x s ∂p := by
  have := h.prior
  have := h.experiment
  have := h.markov
  have hint : ∀ z ∈ A, Integrable (fun m => σ m x * ∫ s, v z s ∂q m) (β ∘ₘ p) := by
    intro z hz
    refine (h.posterior.integrable_expectation (h.measurable z hz) (h.integrable z hz)).bdd_mul
      (h.measurable_strategy x hx).aestronglyMeasurable (c := 1)
      (Filter.Eventually.of_forall fun m => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg _ x hx)]
    exact h.strategy_le_one _ hx
  rw [h.integral_choice hx (h.integrable y hy), h.integral_choice hx (h.integrable x hx)]
  refine integral_mono_ae (hint y hy) (hint x hx) ?_
  filter_upwards [h.ae_optimal hx hy] with m hm
  rcases (h.nonneg m x hx).eq_or_lt with h1 | h1
  · rw [← h1, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (hm h1) h1.le

/-! ### Proposition 5.6 -/

/-- Almost every point of a law on a finite set has positive weight. -/
theorem ae_finiteLaw {T : Type*} [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
    {w : T → ℝ} (hw : w ∈ beliefSet T) {P : T → Prop} (h : ∀ t, 0 < w t → P t) :
    ∀ᵐ t ∂finiteLaw w, P t := by
  classical
  have := isProbabilityMeasure_finiteLaw hw.1 hw.2
  refine measure_mono_null (t := {t | w t = 0}) (fun t ht => ?_) ?_
  · by_contra hn
    exact ht (h t (lt_of_le_of_ne (hw.1 t) (Ne.symm hn)))
  · refine (measureReal_eq_zero_iff).1 ?_
    rw [finiteLaw_real hw.1]
    exact Finset.sum_eq_zero fun t ht => (Finset.mem_filter.1 ht).2

variable [Fintype S] [MeasurableSingletonClass S] {p₀ : S → ℝ}

/-- **Obedience implies Bayes** (Appendix A.5.1, p. 171): the messages are the actions of the menu,
the experiment is the stochastic choice function itself, and the agent follows the recommendation.
It is enough that every action that is chosen in some state is chosen with positive probability
ex ante. -/
theorem hasBayesMenuRep_of_obedience (hp : p₀ ∈ beliefSet S) (hr : ∀ s, ∀ x ∈ A, 0 ≤ r s x)
    (h1 : ∀ s, ∑ x ∈ A, r s x = 1) (hpos : ∀ s, ∀ x ∈ A, 0 < r s x → 0 < messageProb p₀ r x)
    (h : Obedience p₀ v A r) : HasBayesMenuRep (finiteLaw p₀) v A r := by
  classical
  let _ : MeasurableSpace A := ⊤
  have : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  let b : S → A → ℝ := fun s x => r s x
  have hb : IsExperiment b := fun s => ⟨fun x => hr s x x.2, by
    rw [← h1 s]
    exact Finset.sum_coe_sort A (r s)⟩
  have hq : ∀ x : A, posterior p₀ b x ∈ beliefSet S := fun x =>
    posterior_mem hp fun s => (hb s).1 x
  have hpr := isProbabilityMeasure_finiteLaw hp.1 hp.2
  have hE : ∀ (x : A) y, ∫ s, v y s ∂experimentKernel (posterior p₀ b) x =
      expectedUtility v (posterior p₀ r x) y := fun x y => integral_finiteLaw (hq x) _
  refine ⟨A, ⊤, experimentKernel b, experimentKernel (posterior p₀ b),
    fun m x => if x = m then 1 else 0, hpr, isMarkovKernel_experimentKernel hb,
    isMarkovKernel_experimentKernel hq, isPosterior_finite hp hb, fun _ _ => measurable_of_finite _,
    fun _ _ => Integrable.of_finite, fun _ _ => measurable_from_top, fun m x _ => ?_, fun m => ?_,
    fun s x _ y hy => ae_finiteLaw (hb s) fun m hm hx => ?_, fun s x hx => ?_⟩
  · split_ifs
    · exact zero_le_one
    · exact le_rfl
  · rw [Finset.sum_ite_eq' A, ite_eq_left m.2]
  · have h2 : x = m := by
      by_contra hn
      rw [ite_eq_right hn] at hx
      exact lt_irrefl _ hx
    rw [hE, hE, h2]
    exact h m m.2 (hpos s m m.2 hm) y hy
  · rw [experimentKernel_apply, integral_finiteLaw (hb s)]
    simp only [b]
    rw [Finset.sum_coe_sort A fun m => r s m * if x = m then 1 else 0]
    simp [hx]

/-- **Bayes implies Obedience** (Appendix A.5.1, p. 170), for a finite set of states and every prior
and every space of messages. -/
theorem BayesMenuRep.obedience (hp : p₀ ∈ beliefSet S)
    (h : BayesMenuRep (finiteLaw p₀) β q v A σ r) : Obedience p₀ v A r := by
  have hr : ∀ s, ∀ x ∈ A, 0 ≤ r s x := fun s x hx => by
    rw [h.choice s x hx]
    exact integral_nonneg fun m => h.nonneg m x hx
  refine (obedience_iff_joint hp.1 v hr).2 fun x hx y hy => ?_
  have h1 := h.obedience_integral hx hy
  rw [integral_finiteLaw hp, integral_finiteLaw hp] at h1
  simpa only [mul_assoc] using h1

/-- **Proposition 5.6** (Strzalecki, p. 69): let `S` be finite and let the prior `p`, with full
support, and the utility `v` be given. For a fixed menu `A` the choice probabilities `ρ^s(·, A)`
have a Bayes representation, with message-dependent tie-breaking, if and only if Obedience holds. -/
theorem proposition_5_6 (hp : p₀ ∈ beliefSet S) (hp0 : ∀ s, 0 < p₀ s)
    (hr : ∀ s, ∀ x ∈ A, 0 ≤ r s x) (h1 : ∀ s, ∑ x ∈ A, r s x = 1) :
    HasBayesMenuRep (finiteLaw p₀) v A r ↔ Obedience p₀ v A r := by
  refine ⟨fun ⟨_, _, _, _, _, h⟩ => h.obedience hp, hasBayesMenuRep_of_obedience hp hr h1 ?_⟩
  intro s x hx h
  exact Finset.sum_pos' (fun s _ => mul_nonneg (hp.1 s) (hr s x hx))
    ⟨s, Finset.mem_univ s, mul_pos (hp0 s) h⟩

/-- **Proposition 5.6 for an arbitrary prior**: Obedience holds if and only if some choice
probabilities with a Bayes representation agree with `r` in all states of positive probability. -/
theorem proposition_5_6_support (hp : p₀ ∈ beliefSet S) (hr : ∀ s, ∀ x ∈ A, 0 ≤ r s x)
    (h1 : ∀ s, ∑ x ∈ A, r s x = 1) : Obedience p₀ v A r ↔
      ∃ r' : S → X → ℝ, (∀ s, 0 < p₀ s → ∀ x ∈ A, r' s x = r s x) ∧
        HasBayesMenuRep (finiteLaw p₀) v A r' := by
  classical
  have key : ∀ r' : S → X → ℝ, (∀ s, 0 < p₀ s → ∀ x ∈ A, r' s x = r s x) →
      ∀ x ∈ A, ∀ s, p₀ s * r' s x = p₀ s * r s x := by
    intro r' h x hx s
    rcases (hp.1 s).eq_or_lt with h2 | h2
    · rw [← h2, zero_mul, zero_mul]
    · rw [h s h2 x hx]
  constructor
  · intro h
    obtain ⟨s₀, hs₀⟩ : ∃ s, 0 < p₀ s := by
      by_contra hn
      push Not at hn
      have h2 : ∑ s, p₀ s ≤ 0 := Finset.sum_nonpos fun s _ => hn s
      rw [hp.2] at h2
      exact absurd h2 (not_le.2 zero_lt_one)
    let r' : S → X → ℝ := fun s => if 0 < p₀ s then r s else r s₀
    have h2 : ∀ s, ∃ s', 0 < p₀ s' ∧ r' s = r s' := by
      intro s
      by_cases hs : 0 < p₀ s
      · exact ⟨s, hs, ite_eq_left hs⟩
      · exact ⟨s₀, hs₀, ite_eq_right hs⟩
    have h3 : ∀ s, 0 < p₀ s → ∀ x ∈ A, r' s x = r s x := fun s hs x _ =>
      congrFun (ite_eq_left hs) x
    have hr' : ∀ s, ∀ x ∈ A, 0 ≤ r' s x := by
      intro s x hx
      obtain ⟨s', -, h4⟩ := h2 s
      rw [h4]
      exact hr s' x hx
    refine ⟨r', h3, hasBayesMenuRep_of_obedience hp hr' (fun s => ?_) (fun s x hx hs => ?_) ?_⟩
    · obtain ⟨s', -, h4⟩ := h2 s
      rw [h4]
      exact h1 s'
    · obtain ⟨s', h5, h4⟩ := h2 s
      refine Finset.sum_pos' (fun s _ => mul_nonneg (hp.1 s) (hr' s x hx))
        ⟨s', Finset.mem_univ s', mul_pos h5 ?_⟩
      rw [h3 s' h5 x hx, ← h4]
      exact hs
    · refine (obedience_iff_joint hp.1 v hr').2 fun x hx y hy => ?_
      simp only [key r' h3 x hx]
      exact (obedience_iff_joint hp.1 v hr).1 h x hx y hy
  · rintro ⟨r', h3, _, _, _, _, _, h⟩
    have hr' : ∀ s, ∀ x ∈ A, 0 ≤ r' s x := fun s x hx => by
      rw [h.choice s x hx]
      exact integral_nonneg fun m => h.nonneg m x hx
    refine (obedience_iff_joint hp.1 v hr).2 fun x hx y hy => ?_
    simp only [← key r' h3 x hx]
    exact (obedience_iff_joint hp.1 v hr').1 (h.obedience hp) x hx y hy

/-! ### Gluing messages together -/

/-- **The posterior after a recommendation is the average of the posteriors of the messages that
lead to it** (Strzalecki, p. 68 and p. 171), with weights proportional to `σ(x|m) P(dm)`. -/
theorem claim_5_1_glued_posterior (hp : p₀ ∈ beliefSet S)
    (h : BayesMenuRep (finiteLaw p₀) β q v A σ r) {x : X} (hx : x ∈ A)
    (hpos : 0 < messageProb p₀ r x) (s : S) : posterior p₀ r x s =
      (∫ m, σ m x * (q m).real {s} ∂(β ∘ₘ finiteLaw p₀)) /
        ∫ m, σ m x ∂(β ∘ₘ finiteLaw p₀) := by
  classical
  have := h.prior
  have := h.markov
  have h1 : ∫ m, σ m x * (q m).real {s} ∂(β ∘ₘ finiteLaw p₀) = p₀ s * r s x := by
    have h2 := h.integral_choice hx (f := Set.indicator {s} 1) Integrable.of_finite
    simp only [integral_indicator_one (measurableSet_singleton s)] at h2
    rw [← h2, integral_finiteLaw hp, Finset.sum_eq_single s]
    · simp
    · intro s' _ hs
      simp [hs]
    · exact fun hs => absurd (Finset.mem_univ s) hs
  have h2 : ∫ m, σ m x ∂(β ∘ₘ finiteLaw p₀) = messageProb p₀ r x := by
    have h3 := h.integral_choice hx (f := fun _ => 1) Integrable.of_finite
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h3
    rw [← h3, integral_finiteLaw hp, messageProb]
  rw [h1, h2, posterior, ite_eq_right hpos.ne']

/-- **Gluing messages does not change the expected utility** (Strzalecki, p. 68): the agent gets
with the action recommendations the same expected utility as with the original experiment. That
the choice frequencies are the same is `hasBayesMenuRep_of_obedience`. -/
theorem claim_5_1_glued_utility (hp : p₀ ∈ beliefSet S)
    (h : BayesMenuRep (finiteLaw p₀) β q v A σ r) (hA : A.Nonempty) :
    ∫ m, A.sup' hA (fun x => ∫ s, v x s ∂q m) ∂(β ∘ₘ finiteLaw p₀) =
      experimentValue v A hA p₀ fun s (x : A) => r s x := by
  classical
  have := h.prior
  have := h.experiment
  have := h.markov
  have hr : ∀ s, ∀ x ∈ A, 0 ≤ r s x := fun s x hx => by
    rw [h.choice s x hx]
    exact integral_nonneg fun m => h.nonneg m x hx
  have h1 : ∀ᵐ m ∂(β ∘ₘ finiteLaw p₀), ∀ x ∈ A, ∀ y ∈ A, 0 < σ m x →
      ∫ s, v y s ∂q m ≤ ∫ s, v x s ∂q m :=
    (Filter.eventually_all_finset A).2 fun x hx =>
      (Filter.eventually_all_finset A).2 fun y hy => h.ae_optimal hx hy
  have h2 : ∀ᵐ m ∂(β ∘ₘ finiteLaw p₀), A.sup' hA (fun x => ∫ s, v x s ∂q m) =
      ∑ x ∈ A, σ m x * ∫ s, v x s ∂q m := by
    filter_upwards [h1] with m hm
    rw [← one_mul (A.sup' hA _), ← h.sum_eq_one m, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rcases (h.nonneg m x hx).eq_or_lt with h3 | h3
    · rw [← h3, zero_mul, zero_mul]
    · congr 1
      exact le_antisymm (Finset.sup'_le _ _ fun y hy => hm x hx y hy h3)
        (Finset.le_sup' (fun x => ∫ s, v x s ∂q m) hx)
  have hint : ∀ x ∈ A, Integrable (fun m => σ m x * ∫ s, v x s ∂q m) (β ∘ₘ finiteLaw p₀) := by
    intro x hx
    refine (h.posterior.integrable_expectation (h.measurable x hx) (h.integrable x hx)).bdd_mul
      (h.measurable_strategy x hx).aestronglyMeasurable (c := 1)
      (Filter.Eventually.of_forall fun m => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg _ x hx)]
    exact h.strategy_le_one _ hx
  rw [integral_congr_ae h2, integral_finsetSum _ hint, experimentValue]
  have h3 : ∀ x : A, messageProb p₀ (fun s (x : A) => r s x) x *
      menuValue v A hA (posterior p₀ (fun s (x : A) => r s x) x) = ∑ s, p₀ s * r s x * v x s := by
    intro x
    refine (messageProb_mul_menuValue (β := fun s (x : A) => r s x) hp.1 (fun s => hr s x x.2)
      v A hA).trans ?_
    exact le_antisymm (Finset.sup'_le _ _ fun y hy =>
      (obedience_iff_joint hp.1 v hr).1 (h.obedience hp) x x.2 y hy)
      (Finset.le_sup' (fun y => ∑ s, p₀ s * r s x * v y s) x.2)
  simp only [h3]
  rw [Finset.sum_coe_sort A fun x => ∑ s, p₀ s * r s x * v x s]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← h.integral_choice hx (h.integrable x hx), integral_finiteLaw hp]
  exact Finset.sum_congr rfl fun s _ => (mul_assoc _ _ _).symm

/-! ### What Proposition 5.6 needs -/

omit [MeasurableSpace S] [MeasurableSpace M] [Fintype S] [MeasurableSingletonClass S] in
/-- **Proposition 5.6 is false without full support** (Strzalecki, p. 69): in a state of prior
probability zero Obedience does not restrict the choices, but a Bayesian agent never takes a
strictly dominated action. Here `0` is always worth one and `1` nothing. -/
theorem proposition_5_6_printed_false : ∃ (p : Fin 2 → ℝ) (v : Fin 2 → Fin 2 → ℝ)
    (r : Fin 2 → Fin 2 → ℝ), p ∈ beliefSet (Fin 2) ∧ IsExperiment r ∧
      Obedience p v Finset.univ r ∧ ¬ HasBayesMenuRep (finiteLaw p) v Finset.univ r := by
  refine ⟨fun s => if s = 0 then 1 else 0, fun x _ => if x = 0 then 1 else 0,
    fun s x => if x = s then 1 else 0, ⟨fun s => ?_, by simp⟩, fun s => ⟨fun x => ?_, by simp⟩,
    ?_, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · dsimp only
    split_ifs <;> norm_num
  · refine (obedience_iff_joint (fun s => ?_) _ fun s x _ => ?_).2 fun x _ y _ => ?_
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num
    · fin_cases x <;> fin_cases y <;> simp
  · rintro ⟨M, mM, β, q, σ, h⟩
    have := h.experiment
    have := h.markov
    have h1 := h.optimal 1 1 (Finset.mem_univ _) 0 (Finset.mem_univ _)
    have h2 : ∀ᵐ m ∂β 1, σ m 1 = 0 := by
      filter_upwards [h1] with m hm
      by_contra hn
      have h3 := hm (lt_of_le_of_ne (h.nonneg m 1 (Finset.mem_univ _)) (Ne.symm hn))
      simp at h3
      norm_num at h3
    have h3 := h.choice 1 1 (Finset.mem_univ _)
    rw [integral_congr_ae h2] at h3
    simp at h3

omit [MeasurableSpace S] [MeasurableSpace M] [Fintype S] [MeasurableSingletonClass S] in
/-- **The tie-breakers have to depend on the message** (Strzalecki, p. 68, "we need to allow the tie
breakers to be message-dependent"): if all alternatives are always tied, then every choice
probabilities satisfy Obedience, but with one tie-breaker for all messages and states the choice
probabilities are the same in all states. -/
theorem claim_5_1_message_ties : ∃ (p : Fin 2 → ℝ) (v : Fin 2 → Fin 2 → ℝ)
    (r : Fin 2 → Fin 2 → ℝ), p ∈ beliefSet (Fin 2) ∧ (∀ s, 0 < p s) ∧ IsExperiment r ∧
      Obedience p v Finset.univ r ∧
      ∀ (ρ : Fin 2 → SCF (Fin 2)), (∀ s x, (ρ s).P Finset.univ x = r s x) →
        ∀ (M Ψ : Type) (_ : MeasurableSpace M) (_ : MeasurableSpace Ψ) (β : Kernel (Fin 2) M)
          (q : Kernel M (Fin 2)) (Q : Measure Ψ) (W : Ψ → Fin 2 → ℝ),
            ¬ ∀ s, TieBreakerRep (β s) Q (fun m x => ∫ s', v x s' ∂q m) W (ρ s) := by
  refine ⟨fun _ => 1 / 2, fun _ _ => 0, fun s x => if x = s then 1 else 0,
    ⟨fun _ => by norm_num, by norm_num⟩, fun _ => by norm_num, fun s => ⟨fun x => ?_, by simp⟩,
    fun x _ _ y _ => by simp [expectedUtility], ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · intro ρ hρ M Ψ mM mΨ β q Q W h
    have h1 : ∀ s, (ρ s).P Finset.univ 0 = Q.real (argmaxEvent W Finset.univ 0) := by
      intro s
      have := (h s).isProb
      have := (h s).isProb_tie
      rw [(h s).prob_eq _ _ (Finset.mem_univ _),
        real_tieEvent (h s).measurable (h s).measurable_tie]
      have h2 : ∀ m : M, {ψ | (m, ψ) ∈ tieEvent (fun m (_ : Fin 2) => ∫ _, (0 : ℝ) ∂q m) W
          Finset.univ 0} = argmaxEvent W Finset.univ 0 := by
        intro m
        ext ψ
        simp [tieEvent, argmaxEvent, mem_maximizers]
      simp only [h2]
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have h2 := (h1 0).trans (h1 1).symm
    rw [hρ, hρ] at h2
    simp at h2

omit [MeasurableSpace S] [MeasurableSpace M] [Fintype S] [MeasurableSingletonClass S] in
/-- **The tie-breakers must not depend on the state**: there is a Bayes representation in the sense
of Definition 5.1, with a different tie-breaker in each of two equally likely states, whose choice
probabilities violate Obedience. The agent has no information, is indifferent, and always happens to
choose the alternative that is wrong in the true state. -/
theorem proposition_5_6_state_ties : ∃ (p : Fin 2 → ℝ) (β : Kernel (Fin 2) Unit)
    (q : Kernel Unit (Fin 2)) (v : Fin 2 → Fin 2 → ℝ) (ρ : Fin 2 → SCF (Fin 2)),
      p ∈ beliefSet (Fin 2) ∧ (∀ s, 0 < p s) ∧ BayesRep (finiteLaw p) β q v ρ ∧
        ¬ Obedience p v Finset.univ fun s x => (ρ s).P Finset.univ x := by
  classical
  let p : Fin 2 → ℝ := fun _ => 1 / 2
  have hp : p ∈ beliefSet (Fin 2) := ⟨fun _ => by norm_num [p], by norm_num [p]⟩
  have hpr := isProbabilityMeasure_finiteLaw hp.1 hp.2
  let v : Fin 2 → Fin 2 → ℝ := fun x s => if x = s then 1 else 0
  let T : Fin 2 → Fin 2 → ℝ := fun s x => if x = s then 0 else 1
  have hT : ∀ s x y, T s x = T s y → x = y := by
    intro s x y
    fin_cases s <;> fin_cases x <;> fin_cases y <;> simp [T]
  have hprop : ∀ s, IsProper (Measure.dirac PUnit.unit) fun (_ : PUnit.{1}) => T s := fun s =>
    isProper_iff.2 fun x y hxy => Filter.Eventually.of_forall fun _ he => hxy (hT s x y he)
  let β : Kernel (Fin 2) Unit := Kernel.const _ (Measure.dirac ())
  let q : Kernel Unit (Fin 2) := Kernel.const _ (finiteLaw p)
  have hU : ∀ (m : Unit) x, ∫ s', v x s' ∂q m = 1 / 2 := by
    intro m x
    rw [Kernel.const_apply, integral_finiteLaw hp, Fin.sum_univ_two]
    fin_cases x <;> norm_num [v, p]
  choose ρ hρ using fun s => claim_1_6_gp_well_defined (β s) (Measure.dirac PUnit.unit)
    (U := fun (m : Unit) x => ∫ s', v x s' ∂q m) measurable_from_top
      (measurable_const (a := T s)) (hprop s)
  have hval : ∀ s x, (ρ s).P Finset.univ x = if x = s then 0 else 1 := by
    intro s x
    rw [(hρ s).prob_eq _ _ (Finset.mem_univ x), real_tieEvent measurable_from_top measurable_const,
      Kernel.const_apply, integral_dirac]
    have h1 : ∀ ψ : PUnit.{1}, ((), ψ) ∈ tieEvent (fun (m : Unit) x => ∫ s', v x s' ∂q m)
        (fun _ => T s) Finset.univ x ↔ x ≠ s := by
      intro ψ
      simp only [tieEvent, Set.mem_ofPred_eq, mem_maximizers, hU, Finset.mem_univ, true_and,
        le_refl, implies_true, forall_const, T]
      fin_cases s <;> fin_cases x <;> simp
    by_cases hx : x = s
    · have h2 : {ψ : PUnit.{1} | ((), ψ) ∈ tieEvent (fun (m : Unit) x => ∫ s', v x s' ∂q m)
          (fun _ => T s) Finset.univ x} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ψ hψ => (h1 ψ).1 hψ hx
      rw [h2, measureReal_empty, ite_eq_left hx]
    · have h2 : {ψ : PUnit.{1} | ((), ψ) ∈ tieEvent (fun (m : Unit) x => ∫ s', v x s' ∂q m)
          (fun _ => T s) Finset.univ x} = Set.univ :=
        Set.eq_univ_of_forall fun ψ => (h1 ψ).2 hx
      rw [h2, probReal_univ, ite_eq_right hx]
  refine ⟨p, β, q, v, ρ, hp, fun _ => by norm_num [p], ⟨hpr, inferInstance, inferInstance, ?_,
    fun _ => measurable_of_finite _, fun _ => Integrable.of_finite, fun s =>
      ⟨_, _, _, _, hρ s⟩⟩, fun h => ?_⟩
  · exact isPosterior_const _
  · have h1 := (obedience_iff_joint hp.1 v fun s x _ => (ρ s).nonneg _ x).1 h 0
      (Finset.mem_univ _) 1 (Finset.mem_univ _)
    simp only [hval, Fin.sum_univ_two] at h1
    norm_num [v, p] at h1

end Strzalecki.BayesianChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The hiring example

Strzalecki, *Stochastic Choice Theory*, Section 5.1.2 and the example in Section 5.1.3 (pp. 64-65).
The state is the qualification of the applicant, `0` low and `1` high; the message is `0` for a flop
and `1` if the interview goes well; the action is `0` for no hire and `1` for a hire. The experiment
is symmetric with precision `b`.

* `footnote_3`: precision `b` is Blackwell-more informative than `b'` iff `b` is farther away from
  `1/2`. So the Blackwell order agrees with the order of the numbers `b` on `[1/2, 1]`. The book
  says `[0, 1/2]`, where the order is reversed (`footnote_3_printed_false`).
-/

namespace Strzalecki.BayesianChoice

open MeasureTheory ProbabilityTheory RandomUtility

/-- The prior with probability `p` of a qualified applicant (Strzalecki, p. 64). -/
def hrPrior (p : ℝ) (s : Fin 2) : ℝ := if s = 1 then p else 1 - p

/-- The symmetric experiment with precision `b` (Strzalecki, p. 64). -/
def hrExperiment (b : ℝ) (s m : Fin 2) : ℝ := if m = s then b else 1 - b

/-- The utility of the recruiter (Strzalecki, pp. 64-65): a qualified applicant is worth `1`, an
unqualified one `-1`, and not hiring zero. -/
def hrUtility (x s : Fin 2) : ℝ := if x = 1 then (if s = 1 then 1 else -1) else 0

theorem hrPrior_mem {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : hrPrior p ∈ beliefSet (Fin 2) := by
  refine ⟨fun s => ?_, ?_⟩
  · rw [hrPrior]
    split_ifs
    · exact hp.1
    · linarith [hp.2]
  · simp [hrPrior, Fin.sum_univ_two]

theorem isExperiment_hrExperiment {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IsExperiment (hrExperiment b) := by
  intro s
  refine ⟨fun m => ?_, ?_⟩
  · rw [hrExperiment]
    split_ifs
    · exact hb.1
    · linarith [hb.2]
  · fin_cases s <;> simp [hrExperiment, Fin.sum_univ_two]

/-- The probabilities of the two messages (Strzalecki, p. 65). -/
theorem claim_5_1_hr_message (p b : ℝ) :
    messageProb (hrPrior p) (hrExperiment b) 1 = b * p + (1 - b) * (1 - p) ∧
      messageProb (hrPrior p) (hrExperiment b) 0 = (1 - b) * p + b * (1 - p) := by
  constructor
  · simp [messageProb, hrPrior, hrExperiment, Fin.sum_univ_two]
    ring
  · simp [messageProb, hrPrior, hrExperiment, Fin.sum_univ_two]
    ring

/-- **The posterior after a good interview** (Strzalecki, p. 64). -/
theorem claim_5_1_hr_posterior_good {p b : ℝ} (h : b * p + (1 - b) * (1 - p) ≠ 0) :
    posterior (hrPrior p) (hrExperiment b) 1 1 = b * p / (b * p + (1 - b) * (1 - p)) ∧
      posterior (hrPrior p) (hrExperiment b) 1 0 =
        (1 - b) * (1 - p) / (b * p + (1 - b) * (1 - p)) := by
  have h1 := (claim_5_1_hr_message p b).1
  constructor <;> rw [posterior, h1, ite_eq_right h]
  · simp [hrPrior, hrExperiment, mul_comm]
  · simp [hrPrior, hrExperiment, mul_comm]

/-- **The posterior after a flop** (Strzalecki, p. 64). -/
theorem claim_5_1_hr_posterior_flop {p b : ℝ} (h : (1 - b) * p + b * (1 - p) ≠ 0) :
    posterior (hrPrior p) (hrExperiment b) 0 1 = (1 - b) * p / ((1 - b) * p + b * (1 - p)) ∧
      posterior (hrPrior p) (hrExperiment b) 0 0 =
        b * (1 - p) / ((1 - b) * p + b * (1 - p)) := by
  have h1 := (claim_5_1_hr_message p b).2
  constructor <;> rw [posterior, h1, ite_eq_right h]
  · simp [hrPrior, hrExperiment, mul_comm]
  · simp [hrPrior, hrExperiment, mul_comm]

/-- **Precision `1/2` is uninformative** (Strzalecki, p. 64): `q_m = p` for all `m`. -/
theorem claim_5_1_hr_uninformative {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (m : Fin 2) :
    posterior (hrPrior p) (hrExperiment (1 / 2)) m = hrPrior p := by
  have h : hrExperiment (1 / 2) = fun _ _ => 1 / 2 := by
    funext s m
    rw [hrExperiment]
    split_ifs <;> norm_num
  rw [h]
  exact claim_5_1_uninformative (hrPrior_mem hp) _ m

/-- **Precision `1` reveals the state** (Strzalecki, p. 64): the posterior is a point mass. -/
theorem claim_5_1_hr_perfect {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (m : Fin 2) :
    posterior (hrPrior p) (hrExperiment 1) m = certainty m := by
  have h0 : p ≠ 0 := hp.1.ne'
  have h1 : 1 - p ≠ 0 := (sub_pos.2 hp.2).ne'
  funext s
  fin_cases m <;> fin_cases s <;>
    simp [posterior, messageProb, hrPrior, hrExperiment, certainty, h0, h1]

/-- **Precision `0` also reveals the state** (Strzalecki, p. 64): messages are only labels, and the
agent inverts them. -/
theorem claim_5_1_hr_inverted {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (m : Fin 2) :
    posterior (hrPrior p) (hrExperiment 0) m = certainty (1 - m) := by
  have h0 : p ≠ 0 := hp.1.ne'
  have h1 : 1 - p ≠ 0 := (sub_pos.2 hp.2).ne'
  funext s
  fin_cases m <;> fin_cases s <;>
    simp [posterior, messageProb, hrPrior, hrExperiment, certainty, h0, h1]

/-- **The recruiter hires iff a qualified applicant is more likely than not** (Strzalecki,
p. 65). -/
theorem claim_5_1_hr_threshold {q : Fin 2 → ℝ} (hq : q ∈ beliefSet (Fin 2)) :
    (expectedUtility hrUtility q 0 < expectedUtility hrUtility q 1 ↔ 1 / 2 < q 1) ∧
      (expectedUtility hrUtility q 1 < expectedUtility hrUtility q 0 ↔ q 1 < 1 / 2) := by
  have h := hq.2
  rw [Fin.sum_univ_two] at h
  simp only [expectedUtility, hrUtility, Fin.sum_univ_two]
  norm_num
  constructor <;> constructor <;> intro h1 <;> linarith

/-- **The choices of the recruiter** (Strzalecki, p. 65): if it is optimal to hire after a good
interview and not after a flop, then a qualified applicant is hired with probability `b` and an
unqualified one with probability `1 - b`. The precision is then above `1/2`, so qualified
applicants are hired more often. -/
theorem claim_5_1_hr_choice {p b : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (h1 : (1 - b) * (1 - p) < b * p) (h0 : (1 - b) * p < b * (1 - p)) {σ r : Fin 2 → Fin 2 → ℝ}
    (h : BayesMenuRep (finiteLaw (hrPrior p)) (experimentKernel (hrExperiment b))
      (experimentKernel (posterior (hrPrior p) (hrExperiment b))) hrUtility Finset.univ σ r) :
    r 1 1 = b ∧ r 0 1 = 1 - b ∧ r 0 1 < r 1 1 := by
  have hP := hrPrior_mem hp
  have hE := isExperiment_hrExperiment hb
  have hq : ∀ m, posterior (hrPrior p) (hrExperiment b) m ∈ beliefSet (Fin 2) := fun m =>
    posterior_mem hP fun s => (hE s).1 m
  have hEU : ∀ m x, ∫ s, hrUtility x s
      ∂experimentKernel (posterior (hrPrior p) (hrExperiment b)) m =
        expectedUtility hrUtility (posterior (hrPrior p) (hrExperiment b) m) x := fun m x =>
    integral_finiteLaw (hq m) _
  have n0 : 0 ≤ (1 - b) * (1 - p) := mul_nonneg (by linarith [hb.2]) (by linarith [hp.2])
  have n1 : 0 ≤ (1 - b) * p := mul_nonneg (by linarith [hb.2]) hp.1
  -- the optimal action after each message
  have hgood : 1 / 2 < posterior (hrPrior p) (hrExperiment b) 1 1 := by
    rw [(claim_5_1_hr_posterior_good (by linarith)).1, lt_div_iff₀ (by linarith)]
    linarith
  have hflop : posterior (hrPrior p) (hrExperiment b) 0 1 < 1 / 2 := by
    rw [(claim_5_1_hr_posterior_flop (by linarith)).1, div_lt_iff₀ (by linarith)]
    linarith
  -- with positive probability only the optimal action is taken
  have key : ∀ s m, hrExperiment b s m * σ m 1 = hrExperiment b s m * if m = 1 then 1 else 0 := by
    intro s m
    rcases ((hE s).1 m).eq_or_lt with h2 | h2
    · rw [← h2, zero_mul, zero_mul]
    have h3 : ∀ x y, 0 < σ m x → expectedUtility hrUtility
        (posterior (hrPrior p) (hrExperiment b) m) y ≤ expectedUtility hrUtility
          (posterior (hrPrior p) (hrExperiment b) m) x := by
      intro x y hx
      have h4 := h.optimal s x (Finset.mem_univ _) y (Finset.mem_univ _)
      by_contra hn
      have h5 : ∀ᵐ m' ∂experimentKernel (hrExperiment b) s, m' ≠ m := by
        filter_upwards [h4] with m' hm' he
        subst he
        rw [hEU, hEU] at hm'
        exact hn (hm' hx)
      have h6 : (finiteLaw (hrExperiment b s)).real {m} = 0 := by
        have h7 : finiteLaw (hrExperiment b s) {m} = 0 :=
          measure_mono_null (t := {x | ¬ x ≠ m}) (fun x hx h => h hx) h5
        rw [measureReal_def, h7, ENNReal.toReal_zero]
      rw [finiteLaw_real_singleton (hE s).1] at h6
      exact h2.ne' h6
    have h7 := h.sum_eq_one m
    rw [Fin.sum_univ_two] at h7
    have hn : ∀ x, 0 ≤ σ m x := fun x => h.nonneg m x (Finset.mem_univ _)
    congr 1
    fin_cases m
    · have h8 : ¬ 0 < σ 0 1 := fun hσ => not_lt.2 (h3 1 0 hσ)
        ((claim_5_1_hr_threshold (hq 0)).2.2 hflop)
      simpa using le_antisymm (not_lt.1 h8) (hn 1)
    · have h8 : ¬ 0 < σ 1 0 := fun hσ => not_lt.2 (h3 0 1 hσ)
        ((claim_5_1_hr_threshold (hq 1)).1.2 hgood)
      have h9 : σ 1 0 = 0 := le_antisymm (not_lt.1 h8) (hn 0)
      simp only [Fin.mk_one, Fin.isValue, ↓reduceIte] at h7 ⊢
      linarith
  have hr : ∀ s, r s 1 = hrExperiment b s 1 := by
    intro s
    rw [h.choice s 1 (Finset.mem_univ _), experimentKernel_apply, integral_finiteLaw (hE s),
      Fin.sum_univ_two, key, key]
    simp
  rw [hr, hr]
  simp only [hrExperiment, ↓reduceIte, Fin.isValue, one_ne_zero, true_and]
  linarith

/-! ### Distributions over posteriors -/

/-- **The distributions over posteriors in the two states** (Strzalecki, p. 65): in state `1` weight
`b` on `q_{m₁}` and `1 - b` on `q_{m₀}`, in state `0` the other way round. -/
theorem claim_5_1_hr_state_law (p b : ℝ) :
    stateLaw (hrPrior p) (hrExperiment b) 1 =
        Finsupp.single (posterior (hrPrior p) (hrExperiment b) 1) b +
          Finsupp.single (posterior (hrPrior p) (hrExperiment b) 0) (1 - b) ∧
      stateLaw (hrPrior p) (hrExperiment b) 0 =
        Finsupp.single (posterior (hrPrior p) (hrExperiment b) 1) (1 - b) +
          Finsupp.single (posterior (hrPrior p) (hrExperiment b) 0) b := by
  constructor <;> rw [stateLaw, Fin.sum_univ_two, add_comm] <;> rfl

/-- **The average distribution over posteriors** (Strzalecki, p. 65): weight
`p b + (1 - p) (1 - b)` on `q_{m₁}` and `p (1 - b) + (1 - p) b` on `q_{m₀}`. -/
theorem claim_5_1_hr_law (p b : ℝ) : inducedLaw (hrPrior p) (hrExperiment b) =
    Finsupp.single (posterior (hrPrior p) (hrExperiment b) 1) (p * b + (1 - p) * (1 - b)) +
      Finsupp.single (posterior (hrPrior p) (hrExperiment b) 0) (p * (1 - b) + (1 - p) * b) := by
  rw [inducedLaw, Fin.sum_univ_two, add_comm, (claim_5_1_hr_message p b).1,
    (claim_5_1_hr_message p b).2]
  congr 2 <;> ring

/-- **Different experiments may induce the same distribution over posteriors** (Strzalecki, p. 66,
footnote 5): relabelling the messages changes `b` into `1 - b`, and not the distribution over
posteriors. -/
theorem footnote_5 (p : ℝ) {b : ℝ} (hb : b ≠ 1 / 2) :
    inducedLaw (hrPrior p) (hrExperiment (1 - b)) = inducedLaw (hrPrior p) (hrExperiment b) ∧
      hrExperiment (1 - b) ≠ hrExperiment b := by
  have h : ∀ s, hrExperiment (1 - b) s 0 = hrExperiment b s 1 ∧
      hrExperiment (1 - b) s 1 = hrExperiment b s 0 := by
    intro s
    fin_cases s <;> simp [hrExperiment]
  have h1 : messageProb (hrPrior p) (hrExperiment (1 - b)) 0 =
      messageProb (hrPrior p) (hrExperiment b) 1 :=
    Finset.sum_congr rfl fun s _ => by rw [(h s).1]
  have h2 : messageProb (hrPrior p) (hrExperiment (1 - b)) 1 =
      messageProb (hrPrior p) (hrExperiment b) 0 :=
    Finset.sum_congr rfl fun s _ => by rw [(h s).2]
  constructor
  · have h3 : posterior (hrPrior p) (hrExperiment (1 - b)) 0 =
        posterior (hrPrior p) (hrExperiment b) 1 := by
      funext s
      rw [posterior, posterior, h1, (h s).1]
    have h4 : posterior (hrPrior p) (hrExperiment (1 - b)) 1 =
        posterior (hrPrior p) (hrExperiment b) 0 := by
      funext s
      rw [posterior, posterior, h2, (h s).2]
    rw [inducedLaw, inducedLaw, Fin.sum_univ_two, Fin.sum_univ_two, h1, h2, h3, h4, add_comm]
  · intro he
    have h5 := congrFun (congrFun he 0) 0
    simp only [hrExperiment, ↓reduceIte] at h5
    exact hb (by linarith)

/-! ### Blackwell's order in the example -/

/-- **Blackwell's order in the hiring example** (corrects Strzalecki, p. 64, footnote 3): the
experiment with precision `b` is more informative than the one with precision `b'` if and only if
`b` is at least as far from `1/2` as `b'`. -/
theorem footnote_3 {b b' : ℝ} :
    IsGarbling (hrExperiment b') (hrExperiment b) ↔ |b' - 1 / 2| ≤ |b - 1 / 2| := by
  constructor
  · rintro ⟨G, hG, h⟩
    have h1 := h 1 1
    have h0 := h 0 1
    simp only [hrExperiment, Fin.sum_univ_two, ↓reduceIte, Fin.isValue, zero_ne_one,
      one_ne_zero] at h0 h1
    have e : b' - 1 / 2 = (G 1 1 - G 0 1) * (b - 1 / 2) := by linarith
    have g1 := beliefSet_le_one (hG 1) 1
    have g0 := beliefSet_le_one (hG 0) 1
    have g2 := (hG 1).1 1
    have g3 := (hG 0).1 1
    rw [e, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
  · intro h
    set c := (b' - 1 / 2) / (b - 1 / 2) with hc
    have e : b' - 1 / 2 = c * (b - 1 / 2) := by
      by_cases h0 : b - 1 / 2 = 0
      · rw [h0, abs_zero] at h
        rw [h0, mul_zero]
        exact abs_eq_zero.1 (le_antisymm h (abs_nonneg _))
      · rw [hc, div_mul_cancel₀ _ h0]
    have hc1 : |c| ≤ 1 := by
      rw [hc, abs_div]
      exact div_le_one_of_le₀ h (abs_nonneg _)
    obtain ⟨c0, c1⟩ := abs_le.1 hc1
    refine ⟨hrExperiment ((1 + c) / 2), isExperiment_hrExperiment
      ⟨by linarith, by linarith⟩, fun s m' => ?_⟩
    have e' : b' = 1 / 2 + c * (b - 1 / 2) := by linarith
    have e'' : ∀ s m', hrExperiment b' s m' = hrExperiment (1 / 2 + c * (b - 1 / 2)) s m' := by
      rw [← e']
      exact fun _ _ => rfl
    rw [e'']
    fin_cases s <;> fin_cases m' <;> norm_num [hrExperiment, Fin.sum_univ_two] <;> ring

/-- **Blackwell's order is the order of the numbers `b` on `[1/2, 1]`** (corrects Strzalecki, p. 64,
footnote 3), and the opposite order on `[0, 1/2]`. -/
theorem footnote_3_intervals {b b' : ℝ} :
    (b ∈ Set.Icc (1 / 2 : ℝ) 1 → b' ∈ Set.Icc (1 / 2 : ℝ) 1 →
        (IsGarbling (hrExperiment b') (hrExperiment b) ↔ b' ≤ b)) ∧
      (b ∈ Set.Icc (0 : ℝ) (1 / 2) → b' ∈ Set.Icc (0 : ℝ) (1 / 2) →
        (IsGarbling (hrExperiment b') (hrExperiment b) ↔ b ≤ b')) := by
  constructor
  · intro hb hb'
    rw [footnote_3, abs_of_nonneg (by linarith [hb'.1]),
      abs_of_nonneg (by linarith [hb.1])]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  · intro hb hb'
    rw [footnote_3, abs_of_nonpos (by linarith [hb'.2]),
      abs_of_nonpos (by linarith [hb.2])]
    exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- **Footnote 3 is false as printed** (Strzalecki, p. 64): on `[0, 1/2]` Blackwell's order is not
the order of the numbers `b`. Precision `0` is less than `1/2` but reveals the state, while
precision `1/2` is uninformative. -/
theorem footnote_3_printed_false : ¬ ∀ b ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ b' ∈ Set.Icc (0 : ℝ) (1 / 2),
    (IsGarbling (hrExperiment b') (hrExperiment b) ↔ b' ≤ b) := by
  intro h
  have h1 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have h2 := (footnote_3_intervals.2 h1 h0).1 ((h _ h1 _ h0).2 (by norm_num))
  norm_num at h2

end Strzalecki.BayesianChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Accurate choice

Strzalecki, *Stochastic Choice Theory*, Section 5.2.1 (pp. 69-71): Axioms 5.7 and 5.8, the
inequalities (5.2) and (5.3), and Proposition 5.9 (Rambachan). States and actions are `0` and `1`,
and `r s x = ρ(x|s)`.

* Condition (5.2) allows the utility zero, for which every choice is optimal, so that the
  representation has no content (`proposition_5_9_printed_false`). We also ask that the agent is not
  indifferent in both states (`MatchesState`).
* The strict inequality in (5.3) needs that ties are broken in favor of the action `1`
  (`equation_5_3_strict`); in general both inequalities are weak (`equation_5_3`,
  `equation_5_3_printed_false`).
* The conditional probabilities in Axiom 5.8 are only used where the action has positive
  probability. For finitely many values of `ξ` and actions that are always taken with positive
  probability this is the printed condition with a minimum and a maximum (`axiom_5_8_min_max`).
-/

namespace Strzalecki.BayesianChoice

open MeasureTheory ProbabilityTheory RandomUtility

/-- **Axiom 5.7** (Strzalecki, p. 69): accuracy. The action `1` is at least as likely in the state
`1` as in the state `0`. -/
def Accurate (r : Fin 2 → Fin 2 → ℝ) : Prop := r 0 1 ≤ r 1 1

/-- **An equivalent form of accuracy** (Strzalecki, p. 69): `P(s = 1|x = 1) ≥ P(s = 1|x = 0)`, for a
prior with full support and if both actions are taken with positive probability. The conditional
probability of the state `1` is also the conditional expectation of the state. -/
theorem claim_5_2_accurate_iff {p : Fin 2 → ℝ} {r : Fin 2 → Fin 2 → ℝ}
    (hp0 : ∀ s, 0 < p s) (hr : IsExperiment r) (h1 : 0 < messageProb p r 1)
    (h0 : 0 < messageProb p r 0) :
    Accurate r ↔ posterior p r 0 1 ≤ posterior p r 1 1 := by
  have e0 := (hr 0).2
  have e1 := (hr 1).2
  rw [posterior, posterior, ite_eq_right h1.ne', ite_eq_right h0.ne', div_le_div_iff₀ h0 h1]
  rw [Fin.sum_univ_two] at e0 e1
  simp only [messageProb, Fin.sum_univ_two, Accurate]
  have h2 : r 0 0 = 1 - r 0 1 := by linarith
  have h3 : r 1 0 = 1 - r 1 1 := by linarith
  rw [h2, h3]
  have h4 : 0 < p 1 * p 0 := mul_pos (hp0 1) (hp0 0)
  have h5 : p 1 * r 1 1 * (p 0 * (1 - r 0 1) + p 1 * (1 - r 1 1)) -
      p 1 * (1 - r 1 1) * (p 0 * r 0 1 + p 1 * r 1 1) = p 1 * p 0 * (r 1 1 - r 0 1) := by ring
  constructor
  · intro h
    have := mul_nonneg h4.le (sub_nonneg.2 h)
    linarith
  · intro h
    have h6 : 0 ≤ p 1 * p 0 * (r 1 1 - r 0 1) := by linarith
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h6 h4)

/-! ### Utilities that want to match the state -/

/-- **Condition (5.2)** as printed (Strzalecki, p. 70). -/
def WeaklyMatchesState (v : Fin 2 → Fin 2 → ℝ) : Prop := v 0 1 ≤ v 1 1 ∧ v 1 0 ≤ v 0 0

/-- **Condition (5.2)**, corrected (Strzalecki, p. 70): the agent wants to match the state with the
action, and is not indifferent in both states. -/
def MatchesState (v : Fin 2 → Fin 2 → ℝ) : Prop :=
  WeaklyMatchesState v ∧ (v 0 1 < v 1 1 ∨ v 1 0 < v 0 0)

/-- The threshold of a utility that wants to match the state. -/
noncomputable def matchThreshold (v : Fin 2 → Fin 2 → ℝ) : ℝ :=
  (v 0 0 - v 1 0) / ((v 0 0 - v 1 0) + (v 1 1 - v 0 1))

theorem MatchesState.pos {v : Fin 2 → Fin 2 → ℝ} (h : MatchesState v) :
    0 < (v 0 0 - v 1 0) + (v 1 1 - v 0 1) := by
  obtain ⟨⟨h1, h2⟩, h3 | h3⟩ := h <;> linarith

/-- **There is a threshold `t` in `[0, 1]`** (Strzalecki, p. 70): action `1` is optimal if and only
if the probability of the state `1` is at least `t`, and action `0` if and only if it is at
most `t`. -/
theorem claim_5_2_threshold {v : Fin 2 → Fin 2 → ℝ} (h : MatchesState v) :
    matchThreshold v ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ q ∈ beliefSet (Fin 2),
      (expectedUtility v q 0 ≤ expectedUtility v q 1 ↔ matchThreshold v ≤ q 1) ∧
        (expectedUtility v q 1 ≤ expectedUtility v q 0 ↔ q 1 ≤ matchThreshold v) := by
  have hD := h.pos
  obtain ⟨⟨h1, h2⟩, -⟩ := h
  refine ⟨⟨div_nonneg (by linarith) hD.le, (div_le_one hD).2 (by linarith)⟩, fun q hq => ?_⟩
  have h3 := hq.2
  rw [Fin.sum_univ_two] at h3
  have h4 : expectedUtility v q 1 - expectedUtility v q 0 =
      q 1 * ((v 0 0 - v 1 0) + (v 1 1 - v 0 1)) - (v 0 0 - v 1 0) := by
    simp only [expectedUtility, Fin.sum_univ_two]
    have h5 : q 0 = 1 - q 1 := by linarith
    rw [h5]
    ring
  rw [matchThreshold, div_le_iff₀ hD, le_div_iff₀ hD]
  constructor <;> constructor <;> intro h6 <;> linarith

/-- The utility with threshold `t` that is used for the sufficiency part. -/
def thresholdUtility (t : ℝ) (x s : Fin 2) : ℝ := if x = 1 then (if s = 1 then 1 - t else -t) else 0

theorem matchesState_thresholdUtility {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    MatchesState (thresholdUtility t) ∧ matchThreshold (thresholdUtility t) = t := by
  have h1 := ht.1
  have h2 := ht.2
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simpa [thresholdUtility] using h2
  · simpa [thresholdUtility] using h1
  · rcases h1.eq_or_lt with h | h
    · left
      simp [thresholdUtility, ← h]
    · right
      simpa [thresholdUtility] using h
  · simp [matchThreshold, thresholdUtility]

/-- **Obedience is a threshold condition** (Strzalecki, p. 70): for a utility that wants to match
the state it says that `P(s = 1|x = 1) ≥ t ≥ P(s = 1|x = 0)`, wherever these are defined. -/
theorem claim_5_2_obedience_iff {p : Fin 2 → ℝ} (hp : p ∈ beliefSet (Fin 2))
    {r : Fin 2 → Fin 2 → ℝ} (hr : IsExperiment r) {v : Fin 2 → Fin 2 → ℝ} (hv : MatchesState v) :
    Obedience p v Finset.univ r ↔
      (0 < messageProb p r 1 → matchThreshold v ≤ posterior p r 1 1) ∧
        (0 < messageProb p r 0 → posterior p r 0 1 ≤ matchThreshold v) := by
  have hq : ∀ x, posterior p r x ∈ beliefSet (Fin 2) := fun x =>
    posterior_mem hp fun s => (hr s).1 x
  constructor
  · intro h
    exact ⟨fun h1 => ((claim_5_2_threshold hv).2 _ (hq 1)).1.1
        (h 1 (Finset.mem_univ _) h1 0 (Finset.mem_univ _)),
      fun h1 => ((claim_5_2_threshold hv).2 _ (hq 0)).2.1
        (h 0 (Finset.mem_univ _) h1 1 (Finset.mem_univ _))⟩
  · rintro ⟨h1, h0⟩
    refine fun x _ => (Fin.forall_fin_two (p := fun x => 0 < messageProb p r x →
      ∀ y ∈ Finset.univ, expectedUtility v (posterior p r x) y ≤
        expectedUtility v (posterior p r x) x)).2 ⟨fun h2 y _ => ?_, fun h2 y _ => ?_⟩ x
    · have h3 := ((claim_5_2_threshold hv).2 _ (hq 0)).2.2 (h0 h2)
      fin_cases y
      · exact le_rfl
      · exact h3
    · have h3 := ((claim_5_2_threshold hv).2 _ (hq 1)).1.2 (h1 h2)
      fin_cases y
      · exact h3
      · exact le_rfl

/-! ### The inequalities (5.3) -/

/-- **Inequality (5.3)**, corrected (Strzalecki, p. 70): in every Bayes representation with a
utility that wants to match the state, `P(s = 1|x = 1) ≥ t ≥ P(s = 1|x = 0)`. The messages
are arbitrary. -/
theorem equation_5_3 {M : Type*} [MeasurableSpace M] {p : Fin 2 → ℝ} (hp : p ∈ beliefSet (Fin 2))
    {β : Kernel (Fin 2) M} {q : Kernel M (Fin 2)} {v : Fin 2 → Fin 2 → ℝ} (hv : MatchesState v)
    {σ : M → Fin 2 → ℝ} {r : Fin 2 → Fin 2 → ℝ} (hr : IsExperiment r)
    (h : BayesMenuRep (finiteLaw p) β q v Finset.univ σ r) :
    (0 < messageProb p r 1 → matchThreshold v ≤ posterior p r 1 1) ∧
      (0 < messageProb p r 0 → posterior p r 0 1 ≤ matchThreshold v) :=
  (claim_5_2_obedience_iff hp hr hv).1 (h.obedience hp)

/-- **Inequality (5.3) with the strict inequality** (Strzalecki, p. 70): it holds if the agent takes
the action `0` only when it is strictly better, so that ties go to the action `1`. -/
theorem equation_5_3_strict {M : Type*} [MeasurableSpace M] {p : Fin 2 → ℝ}
    (hp : p ∈ beliefSet (Fin 2)) {β : Kernel (Fin 2) M} {q : Kernel M (Fin 2)}
    {v : Fin 2 → Fin 2 → ℝ} (hv : MatchesState v) {σ : M → Fin 2 → ℝ} {r : Fin 2 → Fin 2 → ℝ}
    (hr : IsExperiment r) (h : BayesMenuRep (finiteLaw p) β q v Finset.univ σ r)
    (hties : ∀ᵐ m ∂(β ∘ₘ finiteLaw p), 0 < σ m 0 → ∫ s, v 1 s ∂q m < ∫ s, v 0 s ∂q m)
    (h1 : 0 < messageProb p r 1) (h0 : 0 < messageProb p r 0) :
    matchThreshold v ≤ posterior p r 1 1 ∧ posterior p r 0 1 < matchThreshold v := by
  have := h.prior
  have := h.experiment
  have := h.markov
  obtain ⟨h2, h3⟩ := equation_5_3 hp hv hr h
  refine ⟨h2 h1, lt_of_le_of_ne (h3 h0) fun he => ?_⟩
  have hq : posterior p r 0 ∈ beliefSet (Fin 2) := posterior_mem hp fun s => (hr s).1 0
  have ht := (claim_5_2_threshold hv).2 _ hq
  have h4 : expectedUtility v (posterior p r 0) 0 = expectedUtility v (posterior p r 0) 1 :=
    le_antisymm (ht.1.2 he.ge) (ht.2.2 he.le)
  have hmem : ∀ x : Fin 2, x ∈ (Finset.univ : Finset (Fin 2)) := Finset.mem_univ
  -- the expected payoffs of the two actions on the event that `0` is taken are equal
  have h5 : ∀ y, ∫ m, σ m 0 * ∫ s, v y s ∂q m ∂(β ∘ₘ finiteLaw p) =
      messageProb p r 0 * expectedUtility v (posterior p r 0) y := by
    intro y
    rw [← h.integral_choice (hmem 0) (h.integrable y (hmem y)), integral_finiteLaw hp,
      expectedUtility, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_assoc, ← mul_assoc, messageProb_mul_posterior hp.1 fun s => (hr s).1 0]
  have hint : ∀ y, Integrable (fun m => σ m 0 * ∫ s, v y s ∂q m) (β ∘ₘ finiteLaw p) := by
    intro y
    refine (h.posterior.integrable_expectation (h.measurable y (hmem y))
      (h.integrable y (hmem y))).bdd_mul (h.measurable_strategy 0 (hmem 0)).aestronglyMeasurable
        (c := 1) (Filter.Eventually.of_forall fun m => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg _ 0 (hmem 0))]
    exact h.strategy_le_one _ (hmem 0)
  have h6 : ∫ m, (σ m 0 * ∫ s, v 0 s ∂q m) - σ m 0 * ∫ s, v 1 s ∂q m ∂(β ∘ₘ finiteLaw p) = 0 := by
    rw [integral_sub (hint 0) (hint 1), h5, h5, h4, sub_self]
  have h7 : 0 ≤ᵐ[β ∘ₘ finiteLaw p] fun m =>
      (σ m 0 * ∫ s, v 0 s ∂q m) - σ m 0 * ∫ s, v 1 s ∂q m := by
    filter_upwards [hties] with m hm
    rcases (h.nonneg m 0 (hmem 0)).eq_or_lt with h8 | h8
    · simp [← h8]
    · exact sub_nonneg.2 (mul_le_mul_of_nonneg_left (hm h8).le h8.le)
  have h8 := (integral_eq_zero_iff_of_nonneg_ae h7 ((hint 0).sub (hint 1))).1 h6
  have h9 : ∀ᵐ m ∂(β ∘ₘ finiteLaw p), σ m 0 = 0 := by
    filter_upwards [h8, hties] with m hm hm'
    by_contra hn
    have h10 : 0 < σ m 0 := lt_of_le_of_ne (h.nonneg m 0 (hmem 0)) (Ne.symm hn)
    have h11 := mul_lt_mul_of_pos_left (hm' h10) h10
    exact absurd (sub_eq_zero.1 hm) h11.ne'
  have h10 : messageProb p r 0 = 0 := by
    have h11 := h.integral_choice (hmem 0) (f := fun _ => 1) Integrable.of_finite
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h11
    rw [integral_congr_ae h9, integral_zero, integral_finiteLaw hp] at h11
    exact h11
  exact h0.ne' h10

/-- The uniform random choice of an agent without information. -/
theorem uniform_choice_bayes : IsExperiment (fun _ _ : Fin 2 => (1 / 2 : ℝ)) ∧
    MatchesState (thresholdUtility (1 / 2)) ∧ HasBayesMenuRep (finiteLaw fun _ : Fin 2 => (1 / 2))
      (thresholdUtility (1 / 2)) Finset.univ fun _ _ => (1 / 2 : ℝ) := by
  have hr : IsExperiment (fun _ _ : Fin 2 => (1 / 2 : ℝ)) := fun _ =>
    ⟨fun _ => by norm_num, by norm_num⟩
  have hp : (fun _ : Fin 2 => (1 / 2 : ℝ)) ∈ beliefSet (Fin 2) := hr 0
  refine ⟨hr, (matchesState_thresholdUtility ⟨by norm_num, by norm_num⟩).1,
    (proposition_5_6 hp (fun _ => by norm_num) (fun _ _ _ => by norm_num) fun _ => (hr 0).2).2 ?_⟩
  refine (obedience_iff_joint hp.1 _ fun _ _ _ => by norm_num).2 fun x _ y _ => ?_
  fin_cases x <;> fin_cases y <;> norm_num [thresholdUtility, Fin.sum_univ_two]

/-- **Inequality (5.3) is false as printed** (Strzalecki, p. 70): an agent without information who
wants to match the state and is indifferent may choose at random. Then
`P(s = 1|x = 1) = P(s = 1|x = 0)`, so no number `t` satisfies `P(s = 1|x = 1) ≥ t > P(s = 1|x = 0)`.
The same example shows that Axiom 5.7 does not imply (5.3) for some `t`. -/
theorem equation_5_3_printed_false : ∃ (p : Fin 2 → ℝ) (v r : Fin 2 → Fin 2 → ℝ),
    p ∈ beliefSet (Fin 2) ∧ (∀ s, 0 < p s) ∧ IsExperiment r ∧ (∀ x, 0 < messageProb p r x) ∧
      Accurate r ∧ MatchesState v ∧ HasBayesMenuRep (finiteLaw p) v Finset.univ r ∧
        ¬ ∃ t, t ≤ posterior p r 1 1 ∧ posterior p r 0 1 < t := by
  obtain ⟨hr, hv, h⟩ := uniform_choice_bayes
  refine ⟨_, _, _, hr 0, fun _ => by norm_num, hr, fun x => ?_, le_rfl, hv, h, ?_⟩
  · norm_num [messageProb]
  · rintro ⟨t, h1, h2⟩
    exact absurd (h2.trans_le h1) (lt_irrefl _)

/-! ### Accuracy and Bayes representations -/

/-- **Axiom 5.7 is necessary and sufficient** (Strzalecki, pp. 69-70) for a Bayes representation
with a utility that wants to match the state, for every prior with full support. Neither the two
cases of the book nor positive probability of both actions are needed: the prior probability of
the state `1` is always a possible threshold. -/
theorem claim_5_2_accurate_iff_bayes {p : Fin 2 → ℝ} (hp : p ∈ beliefSet (Fin 2))
    (hp0 : ∀ s, 0 < p s) {r : Fin 2 → Fin 2 → ℝ} (hr : IsExperiment r) :
    Accurate r ↔ ∃ v, MatchesState v ∧ HasBayesMenuRep (finiteLaw p) v Finset.univ r := by
  have e0 := (hr 0).2
  have e1 := (hr 1).2
  have e := hp.2
  rw [Fin.sum_univ_two] at e0 e1 e
  have n := fun s x => (hr s).1 x
  simp only [proposition_5_6 hp hp0 (fun s x _ => n s x) fun s => (hr s).2]
  constructor
  · intro h
    have h1 : r 0 1 ≤ r 1 1 := h
    refine ⟨thresholdUtility (p 1), (matchesState_thresholdUtility
      ⟨hp.1 1, beliefSet_le_one hp 1⟩).1, ?_⟩
    refine (obedience_iff_joint hp.1 _ fun s x _ => n s x).2 fun x _ y _ => ?_
    have h2 : 1 - p 1 = p 0 := by linarith
    have h3 := mul_nonneg (mul_pos (hp0 0) (hp0 1)).le (sub_nonneg.2 h1)
    have h4 : r 0 0 = 1 - r 0 1 := by linarith
    have h5 : r 1 0 = 1 - r 1 1 := by linarith
    fin_cases x <;> fin_cases y <;> simp only [thresholdUtility, Fin.sum_univ_two, h2] <;>
      norm_num <;> (try rw [h4, h5]) <;> linarith
  · rintro ⟨v, hv, h⟩
    by_contra hn
    have h1 : r 1 1 < r 0 1 := not_le.1 hn
    have p1 : 0 < messageProb p r 1 := by
      rw [messageProb, Fin.sum_univ_two]
      exact add_pos_of_pos_of_nonneg (mul_pos (hp0 0) ((n 1 1).trans_lt h1))
        (mul_nonneg (hp.1 1) (n 1 1))
    have p0 : 0 < messageProb p r 0 := by
      rw [messageProb, Fin.sum_univ_two]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (hp.1 0) (n 0 0))
        (mul_pos (hp0 1) (by linarith [n 0 0]))
    obtain ⟨h2, h3⟩ := (claim_5_2_obedience_iff hp hr hv).1 h
    exact hn ((claim_5_2_accurate_iff hp0 hr p1 p0).2 ((h3 p0).trans (h2 p1)))

/-! ### Proposition 5.9 -/

/-- **Axiom 5.8** (Strzalecki, p. 70): strong accuracy, for priors `p ξ` and choice probabilities
`r ξ` that depend on the value of the regressor `ξ`. The conditional probabilities
`P(s = 1|x = 1, ξ)` are at least all the `P(s = 1|x = 0, ξ')`, wherever they are defined. -/
def StronglyAccurate {Ξ : Type*} (p : Ξ → Fin 2 → ℝ) (r : Ξ → Fin 2 → Fin 2 → ℝ) : Prop :=
  ∀ ξ ξ', 0 < messageProb (p ξ) (r ξ) 1 → 0 < messageProb (p ξ') (r ξ') 0 →
    posterior (p ξ') (r ξ') 0 1 ≤ posterior (p ξ) (r ξ) 1 1

/-- Axiom 5.8 with a minimum and a maximum, as printed, for finitely many values of `ξ`. -/
theorem axiom_5_8_min_max {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ] {p : Ξ → Fin 2 → ℝ}
    {r : Ξ → Fin 2 → Fin 2 → ℝ} (h : ∀ ξ x, 0 < messageProb (p ξ) (r ξ) x) :
    StronglyAccurate p r ↔
      Finset.univ.sup' Finset.univ_nonempty (fun ξ => posterior (p ξ) (r ξ) 0 1) ≤
        Finset.univ.inf' Finset.univ_nonempty fun ξ => posterior (p ξ) (r ξ) 1 1 := by
  rw [Finset.sup'_le_iff]
  simp only [Finset.le_inf'_iff]
  exact ⟨fun h1 ξ' _ ξ _ => h1 ξ ξ' (h ξ 1) (h ξ' 0),
    fun h1 ξ ξ' _ _ => h1 ξ' (Finset.mem_univ _) ξ (Finset.mem_univ _)⟩

/-- **Proposition 5.9** (Rambachan; Strzalecki, p. 70), corrected: let the priors `p ξ` have full
support. The choice probabilities are strongly accurate if and only if they have Bayes
representations with one utility function, independent of `ξ`, that wants to match the state and is
not indifferent in both states. The set of values of `ξ` is arbitrary. -/
theorem proposition_5_9 {Ξ : Type*} {p : Ξ → Fin 2 → ℝ} (hp : ∀ ξ, p ξ ∈ beliefSet (Fin 2))
    (hp0 : ∀ ξ s, 0 < p ξ s) {r : Ξ → Fin 2 → Fin 2 → ℝ} (hr : ∀ ξ, IsExperiment (r ξ)) :
    StronglyAccurate p r ↔
      ∃ v, MatchesState v ∧ ∀ ξ, HasBayesMenuRep (finiteLaw (p ξ)) v Finset.univ (r ξ) := by
  have key : ∀ v ξ, HasBayesMenuRep (finiteLaw (p ξ)) v Finset.univ (r ξ) ↔
      Obedience (p ξ) v Finset.univ (r ξ) := fun v ξ =>
    proposition_5_6 (hp ξ) (hp0 ξ) (fun s x _ => (hr ξ s).1 x) fun s => (hr ξ s).2
  simp only [key]
  constructor
  · intro h
    have hq : ∀ ξ x, posterior (p ξ) (r ξ) x ∈ beliefSet (Fin 2) := fun ξ x =>
      posterior_mem (hp ξ) fun s => (hr ξ s).1 x
    -- the threshold is the supremum of the lower conditional probabilities
    let T : Set ℝ := insert 0
      {t | ∃ ξ, 0 < messageProb (p ξ) (r ξ) 0 ∧ t = posterior (p ξ) (r ξ) 0 1}
    have hT1 : ∀ t ∈ T, t ≤ 1 := by
      rintro t (rfl | ⟨ξ, -, rfl⟩)
      · exact zero_le_one
      · exact beliefSet_le_one (hq ξ 0) 1
    have hbdd : BddAbove T := ⟨1, hT1⟩
    have hne : T.Nonempty := ⟨0, Set.mem_insert _ _⟩
    have ht : sSup T ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_csSup hbdd (Set.mem_insert _ _), csSup_le hne hT1⟩
    obtain ⟨h1, h2⟩ := matchesState_thresholdUtility ht
    refine ⟨_, h1, fun ξ => (claim_5_2_obedience_iff (hp ξ) (hr ξ) h1).2 ?_⟩
    rw [h2]
    refine ⟨fun h3 => csSup_le hne ?_, fun h3 => le_csSup hbdd (Or.inr ⟨ξ, h3, rfl⟩)⟩
    rintro t (rfl | ⟨ξ', h4, rfl⟩)
    · exact (hq ξ 1).1 1
    · exact h ξ ξ' h3 h4
  · rintro ⟨v, hv, h⟩ ξ ξ' h1 h0
    exact (((claim_5_2_obedience_iff (hp ξ') (hr ξ') hv).1 (h ξ')).2 h0).trans
      (((claim_5_2_obedience_iff (hp ξ) (hr ξ) hv).1 (h ξ)).1 h1)

/-- **Proposition 5.9 is false as printed** (Strzalecki, p. 70): the utility zero satisfies (5.2),
and with it all choice probabilities have a Bayes representation, also the ones of an agent who
always takes the wrong action. -/
theorem proposition_5_9_printed_false :
    WeaklyMatchesState (fun _ _ => 0) ∧ ∃ (p : Fin 2 → ℝ) (r : Fin 2 → Fin 2 → ℝ),
      p ∈ beliefSet (Fin 2) ∧ (∀ s, 0 < p s) ∧ IsExperiment r ∧
        HasBayesMenuRep (finiteLaw p) (fun _ _ => 0) Finset.univ r ∧ ¬ Accurate r ∧
          ¬ StronglyAccurate (fun _ : Unit => p) fun _ => r := by
  have hp : (fun _ : Fin 2 => (1 / 2 : ℝ)) ∈ beliefSet (Fin 2) :=
    ⟨fun _ => by norm_num, by norm_num⟩
  have hr : IsExperiment (fun s x : Fin 2 => if x = s then (0 : ℝ) else 1) := by
    intro s
    refine ⟨fun x => ?_, ?_⟩
    · dsimp only
      split_ifs <;> norm_num
    · fin_cases s <;> simp [Fin.sum_univ_two]
  have hn : ¬ Accurate (fun s x : Fin 2 => if x = s then (0 : ℝ) else 1) := by
    norm_num [Accurate]
  refine ⟨⟨le_rfl, le_rfl⟩, _, _, hp, fun _ => by norm_num, hr,
    (proposition_5_6 hp (fun _ => by norm_num) (fun s x _ => (hr s).1 x) fun s => (hr s).2).2
      fun x _ _ y _ => ?_, hn, fun h => ?_⟩
  · simp [expectedUtility]
  · have h1 : ∀ x : Fin 2, 0 < messageProb (fun _ : Fin 2 => (1 / 2 : ℝ))
        (fun s x : Fin 2 => if x = s then (0 : ℝ) else 1) x := by
      intro x
      fin_cases x <;> norm_num [messageProb, Fin.sum_univ_two]
    exact hn ((claim_5_2_accurate_iff (fun _ => by norm_num) hr (h1 1) (h1 0)).2
      (h () () (h1 1) (h1 0)))

end Strzalecki.BayesianChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Character recognition

Strzalecki, *Stochastic Choice Theory*, Section 5.2.2 (pp. 71-72). The subject sees one of two
characters and names it; the state and the action are `1` for `c` and `0` for `e`. The experiment
has densities `b s` with respect to a measure `ν` on an arbitrary space of messages (in the book the
real line).

* `density_posterior`: Bayes' rule for densities, for finitely many states, for every version of the
  posterior; `claim_5_2_odds` is the formula of the book for the posterior odds.
* `claim_5_2_choice_bounds`: the subject says `c` if the likelihood ratio is above `(1 - p) / p`,
  and only if it is at least that high. At equality the subject is indifferent.
* `claim_5_2_frequency`: the probability of `c` is an increasing function of the prior probability
  of `c`, in every state and whatever the tie-breakers are. Increasing is meant in the weak sense.
-/

namespace Strzalecki.BayesianChoice

open MeasureTheory ProbabilityTheory RandomUtility

/-- The utility of naming a character (Strzalecki, p. 71): one if correct, zero otherwise. -/
def recognitionUtility (x s : Fin 2) : ℝ := if x = s then 1 else 0

/-- **Bayes' rule with densities** for a finite set of states: every posterior `q` satisfies
`q(s|m) ∑_{s'} p(s') b(m|s') = p(s) b(m|s)` for almost all messages. -/
theorem density_posterior {S M : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace M] {p : S → ℝ} (hp : p ∈ beliefSet S)
    {ν : Measure M} {b : S → M → ℝ} (hb : ∀ s, Measurable (b s)) (hb0 : ∀ s m, 0 ≤ b s m)
    {β : Kernel S M} [IsMarkovKernel β]
    (hβ : ∀ s, β s = ν.withDensity fun m => ENNReal.ofReal (b s m)) {q : Kernel M S}
    [IsMarkovKernel q] (h : IsPosterior (finiteLaw p) β q) :
    ∀ᵐ m ∂ν, ∀ s, (q m).real {s} * ∑ s', p s' * b s' m = p s * b s m := by
  classical
  have hpr := isProbabilityMeasure_finiteLaw hp.1 hp.2
  have hps : ∀ s, finiteLaw p {s} = ENNReal.ofReal (p s) := fun s => by
    rw [← finiteLaw_real_singleton hp.1 s, ofReal_measureReal]
  let D : M → ENNReal := fun m => ∑ s, ENNReal.ofReal (b s m) * ENNReal.ofReal (p s)
  have hD : Measurable D := Finset.measurable_fun_sum _ fun s _ =>
    ((hb s).ennreal_ofReal).mul_const _
  have h1 : β ∘ₘ finiteLaw p = ν.withDensity D := by
    ext F hF
    rw [Measure.bind_apply hF β.aemeasurable, lintegral_fintype, withDensity_apply _ hF,
      lintegral_finsetSum _ fun s _ => ((hb s).ennreal_ofReal).mul_const _]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [lintegral_mul_const _ (hb s).ennreal_ofReal, hβ, withDensity_apply _ hF, hps]
  refine ae_all_iff.2 fun s => ?_
  have hq : Measurable fun m => q m {s} := q.measurable_coe (measurableSet_singleton s)
  have h2 : ν.withDensity (fun m => D m * q m {s}) =
      ν.withDensity fun m => ENNReal.ofReal (b s m) * ENNReal.ofReal (p s) := by
    ext F hF
    have h3 := isPosterior_iff.1 h {s} F (measurableSet_singleton s) hF
    rw [lintegral_singleton, hps, h1, setLIntegral_withDensity_eq_setLIntegral_mul ν hD hq hF]
      at h3
    rw [withDensity_apply _ hF, withDensity_apply _ hF, lintegral_mul_const _
      (hb s).ennreal_ofReal, ← withDensity_apply (fun m => ENNReal.ofReal (b s m)) hF, ← hβ, ← h3]
    rfl
  have hfin : ∫⁻ m, D m * q m {s} ∂ν ≠ ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, h2,
      withDensity_apply _ MeasurableSet.univ, lintegral_mul_const _ (hb s).ennreal_ofReal,
      ← withDensity_apply _ MeasurableSet.univ, ← hβ]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top
  have h4 := (withDensity_eq_iff (hD.mul hq).aemeasurable
    (((hb s).ennreal_ofReal).mul_const _).aemeasurable hfin).1 h2
  filter_upwards [h4] with m hm
  have h5 : (D m * q m {s}).toReal = (ENNReal.ofReal (b s m) * ENNReal.ofReal (p s)).toReal :=
    congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hb0 s m),
    ENNReal.toReal_ofReal (hp.1 s), ENNReal.toReal_sum fun s _ =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top] at h5
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hb0 _ m), ENNReal.toReal_ofReal (hp.1 _)]
    at h5
  rw [mul_comm (p s), ← h5, mul_comm, measureReal_def]
  congr 1
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

variable {M : Type*} [MeasurableSpace M] {ν : Measure M} {b : Fin 2 → M → ℝ}
  {β : Kernel (Fin 2) M}

/-- The two equations of Bayes' rule in the example. -/
theorem recognition_posterior {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ s, Measurable (b s))
    (hb0 : ∀ s m, 0 ≤ b s m) [IsMarkovKernel β]
    (hβ : ∀ s, β s = ν.withDensity fun m => ENNReal.ofReal (b s m)) {q : Kernel M (Fin 2)}
    [IsMarkovKernel q] (h : IsPosterior (finiteLaw (hrPrior p)) β q) :
    ∀ᵐ m ∂ν, (q m).real {1} * ((1 - p) * b 0 m + p * b 1 m) = p * b 1 m ∧
      (q m).real {0} * ((1 - p) * b 0 m + p * b 1 m) = (1 - p) * b 0 m := by
  filter_upwards [density_posterior (hrPrior_mem hp) hb hb0 hβ h] with m hm
  have h1 := hm 1
  have h0 := hm 0
  simp only [Fin.sum_univ_two, hrPrior, zero_ne_one, ↓reduceIte] at h0 h1
  exact ⟨h1, h0⟩

/-- **The posterior odds** (Strzalecki, p. 71): the posterior odds are the likelihood ratio times
the prior odds, for almost all messages for which the likelihood ratio is defined. -/
theorem claim_5_2_odds {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hb : ∀ s, Measurable (b s))
    (hb0 : ∀ s m, 0 ≤ b s m) [IsMarkovKernel β]
    (hβ : ∀ s, β s = ν.withDensity fun m => ENNReal.ofReal (b s m)) {q : Kernel M (Fin 2)}
    [IsMarkovKernel q] (h : IsPosterior (finiteLaw (hrPrior p)) β q) :
    ∀ᵐ m ∂ν, 0 < b 0 m →
      (q m).real {1} / (q m).real {0} = b 1 m / b 0 m * (p / (1 - p)) := by
  filter_upwards [recognition_posterior ⟨hp.1.le, hp.2.le⟩ hb hb0 hβ h] with m hm hpos
  have h1 : 0 < 1 - p := sub_pos.2 hp.2
  have hD : 0 < (1 - p) * b 0 m + p * b 1 m :=
    add_pos_of_pos_of_nonneg (mul_pos h1 hpos) (mul_nonneg hp.1.le (hb0 1 m))
  rw [← mul_div_mul_right _ _ hD.ne', hm.1, hm.2, div_mul_div_comm, mul_comm p, mul_comm (1 - p)]

/-- **The subject says `c` if `c` is more likely than `e`** (Strzalecki, p. 71), in terms of the
densities: for almost every message in every state. -/
theorem claim_5_2_rule {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hb : ∀ s, Measurable (b s))
    (hb0 : ∀ s m, 0 ≤ b s m) [IsMarkovKernel β]
    (hβ : ∀ s, β s = ν.withDensity fun m => ENNReal.ofReal (b s m)) {q : Kernel M (Fin 2)}
    [IsMarkovKernel q] (h : IsPosterior (finiteLaw (hrPrior p)) β q) (s : Fin 2) :
    ∀ᵐ m ∂β s, (∫ s', recognitionUtility 0 s' ∂q m < ∫ s', recognitionUtility 1 s' ∂q m ↔
        (1 - p) * b 0 m < p * b 1 m) ∧
      (∫ s', recognitionUtility 1 s' ∂q m < ∫ s', recognitionUtility 0 s' ∂q m ↔
        p * b 1 m < (1 - p) * b 0 m) := by
  have h1 : 0 < 1 - p := sub_pos.2 hp.2
  have hac : β s ≪ ν := by
    rw [hβ]
    exact withDensity_absolutelyContinuous _ _
  have hpos : ∀ᵐ m ∂β s, 0 < b s m := by
    rw [hβ, ae_withDensity_iff (hb s).ennreal_ofReal]
    exact Filter.Eventually.of_forall fun m hm =>
      ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hm)
  filter_upwards [hac.ae_le (recognition_posterior ⟨hp.1.le, hp.2.le⟩ hb hb0 hβ h), hpos]
    with m hm hs
  have hD : 0 < (1 - p) * b 0 m + p * b 1 m := by
    have h2 := mul_nonneg h1.le (hb0 0 m)
    have h3 := mul_nonneg hp.1.le (hb0 1 m)
    fin_cases s
    · exact add_pos_of_pos_of_nonneg (mul_pos h1 hs) h3
    · exact add_pos_of_nonneg_of_pos h2 (mul_pos hp.1 hs)
  have hU : ∀ x, ∫ s', recognitionUtility x s' ∂q m = (q m).real {x} := by
    intro x
    rw [← integral_indicator_one (measurableSet_singleton x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s' => ?_)
    by_cases hx : x = s'
    · simp [recognitionUtility, hx]
    · simp [recognitionUtility, hx, Ne.symm hx]
  rw [hU, hU, ← mul_lt_mul_iff_left₀ hD, ← mul_lt_mul_iff_left₀ hD (b := (q m).real {1}), hm.1,
    hm.2]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- **The choice probabilities and the likelihood ratio** (Strzalecki, p. 71): in every Bayes
representation the probability of naming `c` is at least the probability that the likelihood ratio
`b(m|c) / b(m|e)` is above `(1 - p) / p`, and at most the probability that it is at least that
high. The conditions are written without division. -/
theorem claim_5_2_choice_bounds {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hb : ∀ s, Measurable (b s))
    (hb0 : ∀ s m, 0 ≤ b s m)
    (hβ : ∀ s, β s = ν.withDensity fun m => ENNReal.ofReal (b s m)) {q : Kernel M (Fin 2)}
    {ρ : Fin 2 → SCF (Fin 2)} (h : BayesRep (finiteLaw (hrPrior p)) β q recognitionUtility ρ)
    (s : Fin 2) :
    (β s).real {m | (1 - p) * b 0 m < p * b 1 m} ≤ (ρ s).P Finset.univ 1 ∧
      (ρ s).P Finset.univ 1 ≤ (β s).real {m | (1 - p) * b 0 m ≤ p * b 1 m} := by
  have := h.experiment
  have := h.markov
  obtain ⟨Ψ, mΨ, Q, W, h1⟩ := h.choice s
  have := h1.isProb_tie
  have hr := claim_5_2_rule hp hb hb0 hβ h.posterior s
  have m1 : MeasurableSet {m | (1 - p) * b 0 m < p * b 1 m} :=
    measurableSet_lt ((hb 0).const_mul _) ((hb 1).const_mul _)
  have m2 : MeasurableSet {m | (1 - p) * b 0 m ≤ p * b 1 m} :=
    measurableSet_le ((hb 0).const_mul _) ((hb 1).const_mul _)
  have hg : Measurable fun m => Q.real {ψ | (m, ψ) ∈
      tieEvent (fun m x => ∫ s', recognitionUtility x s' ∂q m) W Finset.univ 1} :=
    (measurable_measure_prodMk_left
      (measurableSet_tieEvent h1.measurable h1.measurable_tie Finset.univ 1)).ennreal_toReal
  have hint : Integrable (fun m => Q.real {ψ | (m, ψ) ∈
      tieEvent (fun m x => ∫ s', recognitionUtility x s' ∂q m) W Finset.univ 1}) (β s) :=
    Integrable.of_bound hg.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun m => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
  rw [h1.prob_eq _ _ (Finset.mem_univ _), real_tieEvent h1.measurable h1.measurable_tie,
    ← integral_indicator_one m1, ← integral_indicator_one m2]
  constructor
  · refine integral_mono_ae ((integrable_const 1).indicator m1) hint ?_
    filter_upwards [hr] with m hm
    by_cases hc : (1 - p) * b 0 m < p * b 1 m
    · have h2 := hm.1.2 hc
      have h3 : {ψ | (m, ψ) ∈ tieEvent (fun m x => ∫ s', recognitionUtility x s' ∂q m) W
          Finset.univ 1} = Set.univ := by
        refine Set.eq_univ_of_forall fun ψ => ⟨mem_maximizers.2 ⟨Finset.mem_univ _, fun y _ => ?_⟩,
          fun y hy => ?_⟩
        · fin_cases y
          · exact h2.le
          · exact le_rfl
        · fin_cases y
          · exact absurd ((mem_maximizers.1 hy).2 1 (Finset.mem_univ _)) (not_le.2 h2)
          · exact le_rfl
      rw [h3, probReal_univ]
      exact Set.indicator_le_self' (fun _ _ => zero_le_one) m
    · rw [Set.indicator_of_notMem (show m ∉ {m | (1 - p) * b 0 m < p * b 1 m} from hc)]
      exact measureReal_nonneg
  · refine integral_mono_ae hint ((integrable_const 1).indicator m2) ?_
    filter_upwards [hr] with m hm
    by_cases hc : (1 - p) * b 0 m ≤ p * b 1 m
    · rw [Set.indicator_of_mem (show m ∈ {m | (1 - p) * b 0 m ≤ p * b 1 m} from hc)]
      exact measureReal_le_one
    · have h2 := hm.2.2 (not_le.1 hc)
      have h3 : {ψ | (m, ψ) ∈ tieEvent (fun m x => ∫ s', recognitionUtility x s' ∂q m) W
          Finset.univ 1} = ∅ := Set.eq_empty_of_forall_notMem fun ψ hψ =>
        absurd ((mem_maximizers.1 hψ.1).2 0 (Finset.mem_univ _)) (not_le.2 h2)
      rw [h3, measureReal_empty]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) m

/-- **The formula of the book** (Strzalecki, p. 71): if the likelihood ratio has no atom at
`(1 - p) / p`, then `ρ^{p,s}(c) = β(L((1 - p) / p)|s)`, for positive densities. -/
theorem claim_5_2_choice {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hb : ∀ s, Measurable (b s))
    (hb0 : ∀ s m, 0 < b s m)
    (hβ : ∀ s, β s = ν.withDensity fun m => ENNReal.ofReal (b s m)) {q : Kernel M (Fin 2)}
    {ρ : Fin 2 → SCF (Fin 2)} (h : BayesRep (finiteLaw (hrPrior p)) β q recognitionUtility ρ)
    (s : Fin 2) (hs : ∀ᵐ m ∂β s, b 1 m / b 0 m ≠ (1 - p) / p) :
    (ρ s).P Finset.univ 1 = (β s).real {m | (1 - p) / p < b 1 m / b 0 m} := by
  obtain ⟨h1, h2⟩ := claim_5_2_choice_bounds hp hb (fun s m => (hb0 s m).le) hβ h s
  have e1 : {m | (1 - p) / p < b 1 m / b 0 m} = {m | (1 - p) * b 0 m < p * b 1 m} := by
    ext m
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, div_lt_div_iff₀ hp.1 (hb0 0 m), mul_comm (b 1 m)]
  have e2 : (β s).real {m | (1 - p) * b 0 m ≤ p * b 1 m} =
      (β s).real {m | (1 - p) * b 0 m < p * b 1 m} := by
    refine measureReal_congr ?_
    filter_upwards [hs] with m hm
    refine propext ⟨fun h3 => lt_of_le_of_ne h3 fun h4 => hm ?_, fun h3 => le_of_lt h3⟩
    rw [div_eq_div_iff (hb0 0 m).ne' hp.1.ne', mul_comm (b 1 m)]
    exact h4.symm
  rw [e1]
  exact le_antisymm (h2.trans e2.le) h1

omit [MeasurableSpace M] in
/-- The sets `L(k)` where the likelihood ratio exceeds `k` decrease in `k` (Strzalecki, p. 71). -/
theorem claim_5_2_nested (l : M → ℝ) : Antitone fun k => {m | k < l m} :=
  fun _ _ hk _ hm => lt_of_le_of_lt hk hm

/-- **Frequency-dependence** (Strzalecki, p. 71): in every state the probability that the subject
names `c` increases in the prior probability of `c`, for a fixed experiment. The posteriors and
the tie-breakers may be different for the two priors. -/
theorem claim_5_2_frequency {p p' : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hp' : p' ∈ Set.Ioo (0 : ℝ) 1)
    (hpp : p < p') (hb : ∀ s, Measurable (b s)) (hb0 : ∀ s m, 0 ≤ b s m)
    (hβ : ∀ s, β s = ν.withDensity fun m => ENNReal.ofReal (b s m)) {q q' : Kernel M (Fin 2)}
    {ρ ρ' : Fin 2 → SCF (Fin 2)}
    (h : BayesRep (finiteLaw (hrPrior p)) β q recognitionUtility ρ)
    (h' : BayesRep (finiteLaw (hrPrior p')) β q' recognitionUtility ρ') (s : Fin 2) :
    (ρ s).P Finset.univ 1 ≤ (ρ' s).P Finset.univ 1 := by
  have := h.experiment
  refine (claim_5_2_choice_bounds hp hb hb0 hβ h s).2.trans
    (le_trans ?_ (claim_5_2_choice_bounds hp' hb hb0 hβ h' s).1)
  have hpos : ∀ᵐ m ∂β s, 0 < b s m := by
    rw [hβ, ae_withDensity_iff (hb s).ennreal_ofReal]
    exact Filter.Eventually.of_forall fun m hm =>
      ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hm)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hpos] with m hm h1
  have h2 : (1 - p) * b 0 m ≤ p * b 1 m := h1
  change (1 - p') * b 0 m < p' * b 1 m
  have h4 := mul_nonneg (sub_nonneg.2 hpp.le) (hb0 0 m)
  have h5 := mul_nonneg (sub_nonneg.2 hpp.le) (hb0 1 m)
  fin_cases s
  · have h6 : 0 < (p' - p) * b 0 m := mul_pos (sub_pos.2 hpp) hm
    linarith
  · have h6 : 0 < (p' - p) * b 1 m := mul_pos (sub_pos.2 hpp) hm
    linarith

/-- **The ROC curve is above the diagonal** (Strzalecki, Figure 5.2, p. 72): for every cutoff `k` of
the likelihood ratio, naming `c` is at least as likely if the character is `c` as if it is `e`. -/
theorem figure_5_2 {k : ℝ} (hb : ∀ s, Measurable (b s)) (hb0 : ∀ s m, 0 ≤ b s m)
    [IsMarkovKernel β] (hβ : ∀ s, β s = ν.withDensity fun m => ENNReal.ofReal (b s m)) :
    (β 0).real {m | k * b 0 m < b 1 m} ≤ (β 1).real {m | k * b 0 m < b 1 m} := by
  have hm : MeasurableSet {m | k * b 0 m < b 1 m} :=
    measurableSet_lt ((hb 0).const_mul _) (hb 1)
  have key : ∀ (s s' : Fin 2) (E : Set M), MeasurableSet E → (∀ m ∈ E, b s m ≤ b s' m) →
      (β s).real E ≤ (β s').real E := by
    intro s s' E hE h
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    rw [hβ, hβ, withDensity_apply _ hE, withDensity_apply _ hE]
    exact setLIntegral_mono (hb s').ennreal_ofReal fun m hm => ENNReal.ofReal_le_ofReal (h m hm)
  rcases le_total 1 k with hk | hk
  · refine key 0 1 _ hm fun m h => ?_
    have h1 : k * b 0 m < b 1 m := h
    linarith [mul_nonneg (sub_nonneg.2 hk) (hb0 0 m)]
  · have h1 := key 1 0 _ hm.compl fun m h => by
      have h2 : b 1 m ≤ k * b 0 m := not_lt.1 h
      linarith [mul_nonneg (sub_nonneg.2 hk) (hb0 0 m)]
    rw [probReal_compl_eq_one_sub hm, probReal_compl_eq_one_sub hm] at h1
    linarith

end Strzalecki.BayesianChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Normal updating

Strzalecki, *Stochastic Choice Theory*, Section 5.2.3 (pp. 72-73): Bayes' rule for a normal prior
`N(m₀, v₀)` and a message equal to the state plus independent noise `N(0, v)`.

* `claim_5_2_normal_posterior`: the posterior is `N(μ₁(m), σ₁²)`; `claim_5_2_normal_message_law` and
  `claim_5_2_normal_mean_law`: the message has the law `N(m₀, v₀ + v)` and the posterior mean the
  law `N(m₀, v₀ - σ₁²)`.
* `claim_5_2_noise_to_zero`, `claim_5_2_noise_to_infinity`: the two limits.
* `isPosterior_normalPair`: the same for two independent components.

All variances are positive numbers `v₀`, `v` in `ℝ≥0`; in the book `v₀ = σ₀²` and `v = σ_ε²`.
-/

namespace Strzalecki.BayesianChoice

open MeasureTheory ProbabilityTheory RandomUtility
open scoped NNReal

/-- The posterior variance `σ₁² = (1 / σ₀² + 1 / σ_ε²)⁻¹` (Strzalecki, p. 73). -/
noncomputable def posteriorVar (v₀ v : ℝ≥0) : ℝ≥0 := (v₀⁻¹ + v⁻¹)⁻¹

/-- The posterior mean `μ₁(m) = σ₁² (μ₀ / σ₀² + m / σ_ε²)` (Strzalecki, p. 73). -/
noncomputable def posteriorMean (m₀ : ℝ) (v₀ v : ℝ≥0) (m : ℝ) : ℝ :=
  posteriorVar v₀ v * (m₀ / v₀ + m / v)

theorem posteriorVar_eq {v₀ v : ℝ≥0} (h₀ : v₀ ≠ 0) (h : v ≠ 0) :
    posteriorVar v₀ v = v₀ * v / (v₀ + v) := by
  rw [posteriorVar, inv_add_inv h₀ h, inv_div]

theorem posteriorVar_ne_zero {v₀ v : ℝ≥0} (h₀ : v₀ ≠ 0) : posteriorVar v₀ v ≠ 0 := by
  rw [posteriorVar]
  exact inv_ne_zero fun h => inv_ne_zero h₀ (add_eq_zero.1 h).1

/-- **The posterior mean is a weighted average** of the prior mean and the message (Strzalecki,
p. 73): the weight on the message is `σ₀² / (σ₀² + σ_ε²)`. -/
theorem claim_5_2_weighted_average {v₀ v : ℝ≥0} (h₀ : v₀ ≠ 0) (h : v ≠ 0) (m₀ m : ℝ) :
    posteriorMean m₀ v₀ v m = (v / (v₀ + v) : ℝ) * m₀ + (v₀ / (v₀ + v) : ℝ) * m := by
  have h1 : (0 : ℝ) < v₀ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₀)
  have h2 : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h)
  rw [posteriorMean, posteriorVar_eq h₀ h]
  push_cast
  field_simp

/-- **A noisy message gets no weight** (Strzalecki, p. 73): the posterior mean converges to the
prior mean if the variance of the noise goes to infinity. -/
theorem claim_5_2_noise_to_infinity {v₀ : ℝ≥0} (h₀ : v₀ ≠ 0) (m₀ m : ℝ) :
    Filter.Tendsto (fun v => posteriorMean m₀ v₀ v m) Filter.atTop (nhds m₀) := by
  have h1 : (0 : ℝ) < v₀ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₀)
  have h2 : Filter.Tendsto (fun v : ℝ≥0 => (v : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.2 Filter.tendsto_id)
  have h3 : Filter.Tendsto (fun v : ℝ≥0 => ((v₀ : ℝ)⁻¹ + (v : ℝ)⁻¹)⁻¹ * (m₀ / v₀ + m * (v : ℝ)⁻¹))
      Filter.atTop (nhds (((v₀ : ℝ)⁻¹ + 0)⁻¹ * (m₀ / v₀ + m * 0))) :=
    ((h2.const_add _).inv₀ (by simpa using h1.ne')).mul ((h2.const_mul m).const_add _)
  have h4 : ((v₀ : ℝ)⁻¹ + 0)⁻¹ * (m₀ / v₀ + m * 0) = m₀ := by
    field_simp
    ring
  rw [h4] at h3
  refine h3.congr fun v => ?_
  rw [posteriorMean, posteriorVar, div_eq_mul_inv m]
  push_cast
  rfl

/-- **A precise message gets all the weight** (Strzalecki, p. 73): the posterior mean converges to
the message if the variance of the noise goes to zero. -/
theorem claim_5_2_noise_to_zero {v₀ : ℝ≥0} (h₀ : v₀ ≠ 0) (m₀ m : ℝ) :
    Filter.Tendsto (fun v => posteriorMean m₀ v₀ v m) (nhdsWithin 0 {0}ᶜ) (nhds m) := by
  have h1 : (0 : ℝ) < v₀ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₀)
  have h2 : Filter.Tendsto (fun v : ℝ≥0 => (v : ℝ)) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    (NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds
  have h5 : (v₀ : ℝ) + 0 ≠ 0 := by simpa using h1.ne'
  have h3 := ((h2.div (h2.const_add (v₀ : ℝ)) h5).mul_const m₀).add
    (((tendsto_const_nhds (x := (v₀ : ℝ))).div (h2.const_add (v₀ : ℝ)) h5).mul_const m)
  have h4 : (0 : ℝ) / (v₀ + 0) * m₀ + v₀ / (v₀ + 0) * m = m := by
    field_simp
    ring
  rw [h4] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact (claim_5_2_weighted_average h₀ hv m₀ m).symm

/-! ### The posterior is normal -/

/-- The experiment that adds independent noise with law `N(0, v)` to the state. -/
noncomputable def noiseKernel (v : ℝ≥0) : Kernel ℝ ℝ :=
  ⟨fun θ => gaussianReal θ v, measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)⟩

theorem noiseKernel_apply (v : ℝ≥0) (θ : ℝ) : noiseKernel v θ = gaussianReal θ v := rfl

/-- The message is the state plus noise: `N(θ, v)` is the law of `θ + ε` with `ε ∼ N(0, v)`. -/
theorem noiseKernel_eq_map (v : ℝ≥0) (θ : ℝ) :
    noiseKernel v θ = (gaussianReal 0 v).map fun e => θ + e := by
  rw [gaussianReal_map_const_add, zero_add, noiseKernel_apply]

theorem isMarkovKernel_noiseKernel (v : ℝ≥0) : IsMarkovKernel (noiseKernel v) :=
  ⟨fun θ => by
    rw [noiseKernel_apply]
    infer_instance⟩

theorem measurable_posteriorMean (m₀ : ℝ) (v₀ v : ℝ≥0) : Measurable (posteriorMean m₀ v₀ v) := by
  unfold posteriorMean
  fun_prop

/-- The kernel `m ↦ N(μ₁(m), σ₁²)`. -/
noncomputable def normalPosterior (m₀ : ℝ) (v₀ v : ℝ≥0) : Kernel ℝ ℝ :=
  ⟨fun m => gaussianReal (posteriorMean m₀ v₀ v m) (posteriorVar v₀ v),
    measurable_gaussianReal.comp ((measurable_posteriorMean m₀ v₀ v).prodMk measurable_const)⟩

theorem normalPosterior_apply (m₀ : ℝ) (v₀ v : ℝ≥0) (m : ℝ) : normalPosterior m₀ v₀ v m =
    gaussianReal (posteriorMean m₀ v₀ v m) (posteriorVar v₀ v) := rfl

theorem isMarkovKernel_normalPosterior (m₀ : ℝ) (v₀ v : ℝ≥0) :
    IsMarkovKernel (normalPosterior m₀ v₀ v) :=
  ⟨fun m => by
    rw [normalPosterior_apply]
    infer_instance⟩

/-- **The joint density of state and message factors in two ways**: prior times likelihood is the
density of the message times the posterior density. -/
theorem gaussianPDF_mul {v₀ v : ℝ≥0} (h₀ : v₀ ≠ 0) (h : v ≠ 0) (m₀ θ m : ℝ) :
    gaussianPDF m₀ v₀ θ * gaussianPDF θ v m = gaussianPDF m₀ (v₀ + v) m *
      gaussianPDF (posteriorMean m₀ v₀ v m) (posteriorVar v₀ v) θ := by
  have h1 : (0 : ℝ) < v₀ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₀)
  have h2 : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h)
  have h3 : (0 : ℝ) < v₀ + v := by linarith
  have hpi := Real.pi_pos
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (√(2 * Real.pi * (v₀ + v : ℝ≥0)))⁻¹,
    ← Real.exp_add, ← Real.exp_add, ← mul_inv, ← mul_inv,
    ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
    claim_5_2_weighted_average h₀ h, posteriorVar_eq h₀ h]
  push_cast
  congr 1
  · congr 2
    field_simp
  · congr 1
    field_simp
    ring

/-- **The law of the message** is `N(m₀, v₀ + v)`. -/
theorem claim_5_2_normal_message_law {v₀ v : ℝ≥0} (h₀ : v₀ ≠ 0) (h : v ≠ 0) (m₀ : ℝ) :
    noiseKernel v ∘ₘ gaussianReal m₀ v₀ = gaussianReal m₀ (v₀ + v) := by
  have h2 : v₀ + v ≠ 0 := fun hn => h₀ (add_eq_zero.1 hn).1
  have hm : Measurable (Function.uncurry fun θ m : ℝ =>
      gaussianPDF m₀ v₀ θ * gaussianPDF θ v m) :=
    ((measurable_gaussianPDF m₀ v₀).comp measurable_fst).mul
      (measurable_uncurry_gaussianPDF.comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  ext F hF
  rw [Measure.bind_apply hF (noiseKernel v).aemeasurable, gaussianReal_of_var_ne_zero _ h₀,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)
      ((noiseKernel v).measurable_coe hF), gaussianReal_apply _ h2]
  have h3 : ∀ θ, (gaussianPDF m₀ v₀ * fun θ => noiseKernel v θ F) θ =
      ∫⁻ m in F, gaussianPDF m₀ v₀ θ * gaussianPDF θ v m := by
    intro θ
    rw [lintegral_const_mul _ (measurable_gaussianPDF _ _), ← gaussianReal_apply _ h]
    rfl
  simp only [h3]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun m => ?_
  rw [lintegral_congr fun θ => gaussianPDF_mul h₀ h m₀ θ m,
    lintegral_const_mul _ (measurable_gaussianPDF _ _),
    lintegral_gaussianPDF_eq_one _ (posteriorVar_ne_zero h₀), mul_one]

/-- **Bayes' rule for normal distributions** (Strzalecki, p. 73): with prior `N(m₀, v₀)` and a
message with law `N(θ, v)` in state `θ`, the posterior is normal with mean `μ₁(m)` and with the
variance `σ₁²`, which does not depend on the message. -/
theorem claim_5_2_normal_posterior {v₀ v : ℝ≥0} (h₀ : v₀ ≠ 0) (h : v ≠ 0) (m₀ : ℝ) :
    IsPosterior (gaussianReal m₀ v₀) (noiseKernel v) (normalPosterior m₀ v₀ v) := by
  have i1 := isMarkovKernel_noiseKernel v
  have i2 := isMarkovKernel_normalPosterior m₀ v₀ v
  have hb : Measurable (Function.uncurry fun θ m : ℝ => gaussianPDF θ v m) :=
    measurable_uncurry_gaussianPDF.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hbm : ∀ m, Measurable fun θ => gaussianPDF θ v m := fun m =>
    hb.of_uncurry_right
  have h1 : ∀ m, ∫⁻ θ, gaussianPDF θ v m ∂gaussianReal m₀ v₀ = gaussianPDF m₀ (v₀ + v) m := by
    intro m
    rw [gaussianReal_of_var_ne_zero _ h₀,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (hbm m),
      lintegral_congr fun θ => (Pi.mul_apply _ _ θ).trans (gaussianPDF_mul h₀ h m₀ θ m),
      lintegral_const_mul _ (measurable_gaussianPDF _ _),
      lintegral_gaussianPDF_eq_one _ (posteriorVar_ne_zero h₀), mul_one]
  refine isPosterior_of_density (ν := volume) hb (fun θ => ?_) fun m hm hm' => ?_
  · rw [noiseKernel_apply, gaussianReal_of_var_ne_zero _ h]
  · rw [h1] at hm hm' ⊢
    rw [normalPosterior_apply, gaussianReal_of_var_ne_zero _ (posteriorVar_ne_zero h₀),
      gaussianReal_of_var_ne_zero _ h₀, ← withDensity_mul _ (measurable_gaussianPDF _ _) (hbm m)]
    have h2 : (gaussianPDF m₀ v₀ * fun θ => gaussianPDF θ v m) = gaussianPDF m₀ (v₀ + v) m •
        gaussianPDF (posteriorMean m₀ v₀ v m) (posteriorVar v₀ v) :=
      funext fun θ => by rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, gaussianPDF_mul h₀ h]
    rw [h2, withDensity_smul _ (measurable_gaussianPDF _ _), smul_smul,
      ENNReal.inv_mul_cancel hm hm', one_smul]

/-- **Every distribution over posteriors in this model is concentrated on normal distributions with
the variance `σ₁²`** (Strzalecki, p. 73): this holds for every version of the posterior. -/
theorem claim_5_2_normal_ae {v₀ v : ℝ≥0} (h₀ : v₀ ≠ 0) (h : v ≠ 0) (m₀ : ℝ) {q : Kernel ℝ ℝ}
    [IsMarkovKernel q] (hq : IsPosterior (gaussianReal m₀ v₀) (noiseKernel v) q) :
    ∀ᵐ m ∂(noiseKernel v ∘ₘ gaussianReal m₀ v₀),
      q m = gaussianReal (posteriorMean m₀ v₀ v m) (posteriorVar v₀ v) := by
  have i1 := isMarkovKernel_noiseKernel v
  have i2 := isMarkovKernel_normalPosterior m₀ v₀ v
  filter_upwards [hq.ae_eq (claim_5_2_normal_posterior h₀ h m₀)] with m hm
  rw [hm, normalPosterior_apply]

/-- **The distribution of the posterior mean** is `N(m₀, v₀ - σ₁²)` (Strzalecki, p. 73). -/
theorem claim_5_2_normal_mean_law {v₀ v : ℝ≥0} (h₀ : v₀ ≠ 0) (h : v ≠ 0) (m₀ : ℝ) :
    (noiseKernel v ∘ₘ gaussianReal m₀ v₀).map (posteriorMean m₀ v₀ v) =
      gaussianReal m₀ (v₀ - posteriorVar v₀ v) ∧ posteriorVar v₀ v < v₀ := by
  have h1 : (0 : ℝ) < v₀ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₀)
  have h2 : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h)
  have hlt : posteriorVar v₀ v < v₀ := by
    rw [← NNReal.coe_lt_coe, posteriorVar_eq h₀ h]
    push_cast
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  refine ⟨?_, hlt⟩
  have h3 : posteriorMean m₀ v₀ v = (fun x => (v / (v₀ + v) : ℝ) * m₀ + x) ∘
      fun m => (v₀ / (v₀ + v) : ℝ) * m := funext fun m => claim_5_2_weighted_average h₀ h m₀ m
  rw [claim_5_2_normal_message_law h₀ h, h3, ← Measure.map_map (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, gaussianReal_map_const_add]
  congr 1
  · field_simp
  · rw [← NNReal.coe_inj, NNReal.coe_sub hlt.le, posteriorVar_eq h₀ h]
    push_cast
    field_simp
    ring

/-! ### Two independent components -/

/-- The law of the difference of two independent normal variables, as a probability:
`P(y < x) = Φ((a - b) / √(v + w))` for `x ∼ N(a, v)` and `y ∼ N(b, w)`. -/
theorem normal_compare {v w : ℝ≥0} (hv : v ≠ 0) (a b : ℝ) :
    ((gaussianReal a v).prod (gaussianReal b w)).real {z | z.2 < z.1} =
      normalCDF ((a - b) / √(v + w)) := by
  have hvw : v + w ≠ 0 := fun hn => hv (add_eq_zero.1 hn).1
  have hs : (0 : ℝ) < v + w := by
    exact_mod_cast pos_iff_ne_zero.2 hvw
  have hs' : 0 < √(v + w : ℝ) := Real.sqrt_pos.2 hs
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  -- the law of `y - x`
  have h1 : ((gaussianReal a v).prod (gaussianReal b w)).map (fun z : ℝ × ℝ => -z.1 + z.2) =
      gaussianReal (-a + b) (v + w) := by
    rw [← gaussianReal_conv_gaussianReal, Measure.conv, ← gaussianReal_map_neg]
    have h2 : ((gaussianReal a v).map fun x => -x).prod (gaussianReal b w) =
        ((gaussianReal a v).prod (gaussianReal b w)).map (Prod.map (fun x => -x) id) := by
      rw [← Measure.map_prod_map _ _ measurable_neg measurable_id, Measure.map_id]
    rw [h2, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have h3 : gaussianReal (-a + b) (v + w) =
      (gaussianReal 0 1).map fun x => (-a + b) + √(v + w : ℝ) * x := by
    have h4 : (fun x => (-a + b) + √(v + w : ℝ) * x) =
      (fun x => (-a + b) + x) ∘ fun x => √(v + w : ℝ) * x := rfl
    rw [h4, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    congr 1
    · ring
    · rw [← NNReal.coe_inj]
      push_cast
      rw [mul_one]
      exact (Real.sq_sqrt hs.le).symm
  have h5 : {z : ℝ × ℝ | z.2 < z.1} = (fun z : ℝ × ℝ => -z.1 + z.2) ⁻¹' Set.Iio 0 := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]
    constructor <;> intro h <;> linarith
  rw [h5, ← map_measureReal_apply (by fun_prop) measurableSet_Iio, h1, h3,
    map_measureReal_apply (by fun_prop) measurableSet_Iio, normalCDF]
  have h6 : (fun x => (-a + b) + √(v + w : ℝ) * x) ⁻¹' Set.Iio 0 =
      Set.Iio ((a - b) / √(v + w : ℝ)) := by
    ext x
    rw [Set.mem_preimage, Set.mem_Iio, Set.mem_Iio, lt_div_iff₀ hs']
    constructor <;> intro h <;> linarith
  rw [h6]
  exact measureReal_congr Iio_ae_eq_Iic

/-- The experiment with two independent noisy messages. -/
noncomputable def noisePair (v : ℝ≥0) : Kernel (ℝ × ℝ) (ℝ × ℝ) := noiseKernel v ∥ₖ noiseKernel v

/-- The product of the two normal posteriors. -/
noncomputable def normalPairPosterior (ml mr : ℝ) (v₀ v : ℝ≥0) : Kernel (ℝ × ℝ) (ℝ × ℝ) :=
  normalPosterior ml v₀ v ∥ₖ normalPosterior mr v₀ v

theorem noisePair_apply (v : ℝ≥0) (θ : ℝ × ℝ) :
    noisePair v θ = (gaussianReal θ.1 v).prod (gaussianReal θ.2 v) := by
  have := isMarkovKernel_noiseKernel v
  exact Kernel.parallelComp_apply _ _ _

theorem normalPairPosterior_apply (ml mr : ℝ) (v₀ v : ℝ≥0) (m : ℝ × ℝ) :
    normalPairPosterior ml mr v₀ v m =
      (gaussianReal (posteriorMean ml v₀ v m.1) (posteriorVar v₀ v)).prod
        (gaussianReal (posteriorMean mr v₀ v m.2) (posteriorVar v₀ v)) := by
  have := isMarkovKernel_normalPosterior ml v₀ v
  have := isMarkovKernel_normalPosterior mr v₀ v
  exact Kernel.parallelComp_apply _ _ _

theorem isMarkovKernel_noisePair (v : ℝ≥0) : IsMarkovKernel (noisePair v) :=
  ⟨fun θ => by
    rw [noisePair_apply]
    infer_instance⟩

theorem isMarkovKernel_normalPairPosterior (ml mr : ℝ) (v₀ v : ℝ≥0) :
    IsMarkovKernel (normalPairPosterior ml mr v₀ v) :=
  ⟨fun θ => by
    rw [normalPairPosterior_apply]
    infer_instance⟩

/-- **Bayes' rule for two independent normal components** (Strzalecki, pp. 72-73): the posterior is
the product of the two normal posteriors. The prior means may be different. -/
theorem isPosterior_normalPair {v₀ v : ℝ≥0} (h₀ : v₀ ≠ 0) (h : v ≠ 0) (ml mr : ℝ) :
    IsPosterior ((gaussianReal ml v₀).prod (gaussianReal mr v₀)) (noisePair v)
      (normalPairPosterior ml mr v₀ v) := by
  have i1 := isMarkovKernel_noisePair v
  have i2 := isMarkovKernel_normalPairPosterior ml mr v₀ v
  have hb1 : Measurable (Function.uncurry fun θ m : ℝ => gaussianPDF θ v m) :=
    measurable_uncurry_gaussianPDF.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hb : Measurable (Function.uncurry fun (θ m : ℝ × ℝ) =>
      gaussianPDF θ.1 v m.1 * gaussianPDF θ.2 v m.2) := by
    have c1 : Measurable fun z : (ℝ × ℝ) × ℝ × ℝ => (z.1.1, z.2.1) := by fun_prop
    have c2 : Measurable fun z : (ℝ × ℝ) × ℝ × ℝ => (z.1.2, z.2.2) := by fun_prop
    have d1 : Measurable fun z : (ℝ × ℝ) × ℝ × ℝ => gaussianPDF z.1.1 v z.2.1 := by
      simpa only [Function.comp_def, Function.uncurry] using hb1.comp c1
    have d2 : Measurable fun z : (ℝ × ℝ) × ℝ × ℝ => gaussianPDF z.1.2 v z.2.2 := by
      simpa only [Function.comp_def, Function.uncurry] using hb1.comp c2
    simpa only [Function.uncurry_def, Pi.mul_def] using d1.mul d2
  have hp : (gaussianReal ml v₀).prod (gaussianReal mr v₀) = (volume.prod volume).withDensity
      fun θ : ℝ × ℝ => gaussianPDF ml v₀ θ.1 * gaussianPDF mr v₀ θ.2 := by
    rw [gaussianReal_of_var_ne_zero _ h₀, gaussianReal_of_var_ne_zero _ h₀,
      prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
  have hmp : ∀ (a b : ℝ) (w : ℝ≥0), Measurable fun θ : ℝ × ℝ =>
      gaussianPDF a w θ.1 * gaussianPDF b w θ.2 := fun a b w =>
    ((measurable_gaussianPDF _ _).comp measurable_fst).mul
      ((measurable_gaussianPDF _ _).comp measurable_snd)
  have hbm : ∀ m : ℝ × ℝ, Measurable fun θ : ℝ × ℝ =>
      gaussianPDF θ.1 v m.1 * gaussianPDF θ.2 v m.2 := fun m =>
    hb.of_uncurry_right
  -- the joint density factors
  have key : ∀ m θ : ℝ × ℝ, (gaussianPDF ml v₀ θ.1 * gaussianPDF mr v₀ θ.2) *
      (gaussianPDF θ.1 v m.1 * gaussianPDF θ.2 v m.2) =
        (gaussianPDF ml (v₀ + v) m.1 * gaussianPDF mr (v₀ + v) m.2) *
          (gaussianPDF (posteriorMean ml v₀ v m.1) (posteriorVar v₀ v) θ.1 *
            gaussianPDF (posteriorMean mr v₀ v m.2) (posteriorVar v₀ v) θ.2) := by
    intro m θ
    rw [mul_mul_mul_comm, gaussianPDF_mul h₀ h, gaussianPDF_mul h₀ h, mul_mul_mul_comm]
  have hv := posteriorVar_ne_zero (v := v) h₀
  have h1 : ∀ m : ℝ × ℝ, ∫⁻ θ, gaussianPDF θ.1 v m.1 * gaussianPDF θ.2 v m.2
      ∂(gaussianReal ml v₀).prod (gaussianReal mr v₀) =
        gaussianPDF ml (v₀ + v) m.1 * gaussianPDF mr (v₀ + v) m.2 := by
    intro m
    rw [hp, lintegral_withDensity_eq_lintegral_mul _ (hmp _ _ _) (hbm m),
      lintegral_congr fun θ => (Pi.mul_apply _ _ θ).trans (key m θ),
      lintegral_const_mul _ (hmp _ _ _), lintegral_prod_mul
      (measurable_gaussianPDF _ _).aemeasurable (measurable_gaussianPDF _ _).aemeasurable,
      lintegral_gaussianPDF_eq_one _ hv, lintegral_gaussianPDF_eq_one _ hv, mul_one, mul_one]
  refine isPosterior_of_density (ν := volume.prod volume) hb (fun θ => ?_) fun m hm hm' => ?_
  · rw [noisePair_apply, gaussianReal_of_var_ne_zero _ h, gaussianReal_of_var_ne_zero _ h,
      prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
  · rw [h1] at hm hm' ⊢
    rw [normalPairPosterior_apply, gaussianReal_of_var_ne_zero _ hv,
      gaussianReal_of_var_ne_zero _ hv,
      prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _), hp,
      ← withDensity_mul _ (hmp _ _ _) (hbm m)]
    have h2 : ((fun θ : ℝ × ℝ => gaussianPDF ml v₀ θ.1 * gaussianPDF mr v₀ θ.2) *
        fun θ : ℝ × ℝ => gaussianPDF θ.1 v m.1 * gaussianPDF θ.2 v m.2) =
          (gaussianPDF ml (v₀ + v) m.1 * gaussianPDF mr (v₀ + v) m.2) • fun θ : ℝ × ℝ =>
            gaussianPDF (posteriorMean ml v₀ v m.1) (posteriorVar v₀ v) θ.1 *
              gaussianPDF (posteriorMean mr v₀ v m.2) (posteriorVar v₀ v) θ.2 :=
      funext fun θ => by rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, key]
    rw [h2, withDensity_smul _ (hmp _ _ _), smul_smul, ENNReal.inv_mul_cancel hm hm', one_smul]

end Strzalecki.BayesianChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The law of comparative judgment from Bayes' rule

Strzalecki, *Stochastic Choice Theory*, Section 5.2.3 (pp. 72-73). The agent sees noisy messages
`γ(s(l)) + ε(l)` and `γ(s(r)) + ε(r)` about the weights of two objects and is rewarded for naming
the heavier one. The left object is `0` and the right one is `1`.

* `claim_5_2_choice_rule`: with a symmetric prior the agent chooses the object with the higher
  message, so taking the perception at face value is optimal; `claim_5_2_thurstone`: the choice
  probabilities are the ones of Thurstone's model. They depend neither on the prior nor on the size
  of the reward.
* `claim_5_2_heavier_left`: if the prior mean of the left object is higher, then it is chosen more
  often.
* `claim_5_2_opt_out`: with a sure payment as a third alternative the agent opts out if the
  posterior means are close, with a threshold that increases in the posterior variance.

The weights are in a linearly ordered measurable space `W`, the function `γ` is strictly increasing
and measurable, and only the law of `(γ(s(l)), γ(s(r)))` under the prior is given. The results hold
for every version of the posterior.
-/

namespace Strzalecki.BayesianChoice

open MeasureTheory ProbabilityTheory RandomUtility
open scoped NNReal

/-! ### Posteriors for a transformation of the state -/

/-- If the experiment depends on the state only through `g(s)`, then the law of `g(s)` under a
posterior is a posterior for `g(s)`. -/
theorem IsPosterior.map_state {S T M : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [MeasurableSpace M] {p : Measure S} [IsProbabilityMeasure p] {κ : Kernel T M}
    [IsMarkovKernel κ] {g : S → T} (hg : Measurable g) {q : Kernel M S} [IsMarkovKernel q]
    (h : IsPosterior p (κ.comap g hg) q) :
    κ ∘ₘ (p.map g) = (κ.comap g hg) ∘ₘ p ∧ IsPosterior (p.map g) κ (q.map g) := by
  have i1 : IsProbabilityMeasure (p.map g) := inferInstance
  have i2 : IsMarkovKernel (q.map g) := Kernel.IsMarkovKernel.map q hg
  have h1 : κ ∘ₘ (p.map g) = (κ.comap g hg) ∘ₘ p := by
    ext F hF
    rw [Measure.bind_apply hF κ.aemeasurable, Measure.bind_apply hF (Kernel.aemeasurable _),
      lintegral_map (κ.measurable_coe hF) hg]
    rfl
  refine ⟨h1, isPosterior_iff.2 fun E F hE hF => ?_⟩
  have h2 := isPosterior_iff.1 h (g ⁻¹' E) F (hg hE) hF
  rw [h1, setLIntegral_map hE (κ.measurable_coe hF) hg]
  refine Eq.trans (lintegral_congr fun m => ?_) h2
  rw [Kernel.map_apply' _ hg _ hE]

/-! ### The model -/

variable {W : Type*} [LinearOrder W] [MeasurableSpace W]

/-- The payoff from naming the left object (`0`) or the right object (`1`): the reward `k` if it is
heavier, and nothing otherwise. -/
def heavierUtility (k : ℝ) (x : Fin 2) (s : W × W) : ℝ :=
  if x = 0 then (if s.2 < s.1 then k else 0) else (if s.1 < s.2 then k else 0)

/-- The perceived weights `(γ(s(l)), γ(s(r)))`. -/
def perceived (γ : W → ℝ) (s : W × W) : ℝ × ℝ := (γ s.1, γ s.2)

omit [LinearOrder W] in
theorem measurable_perceived {γ : W → ℝ} (hγ : Measurable γ) : Measurable (perceived γ) :=
  (hγ.comp measurable_fst).prodMk (hγ.comp measurable_snd)

/-- The experiment (Strzalecki, p. 72): the messages are `γ(s(x)) + ε(x)`, `x = l, r`, with
independent `ε(x) ∼ N(0, v)`. -/
noncomputable def perceptionKernel {γ : W → ℝ} (hγ : Measurable γ) (v : ℝ≥0) :
    Kernel (W × W) (ℝ × ℝ) := (noisePair v).comap (perceived γ) (measurable_perceived hγ)

omit [LinearOrder W] in
theorem perceptionKernel_apply {γ : W → ℝ} (hγ : Measurable γ) (v : ℝ≥0) (s : W × W) :
    perceptionKernel hγ v s = (gaussianReal (γ s.1) v).prod (gaussianReal (γ s.2) v) :=
  noisePair_apply v (perceived γ s)

omit [LinearOrder W] in
theorem isMarkovKernel_perceptionKernel {γ : W → ℝ} (hγ : Measurable γ) (v : ℝ≥0) :
    IsMarkovKernel (perceptionKernel hγ v) := by
  have := isMarkovKernel_noisePair v
  exact Kernel.IsMarkovKernel.comap _ _

/-- The expected payoffs are posterior probabilities of the events that an object is heavier. -/
theorem integral_heavierUtility {γ : W → ℝ} (hγ : Measurable γ) (hmono : StrictMono γ) (k : ℝ)
    (q : Measure (W × W)) :
    ∫ s, heavierUtility k 0 s ∂q = k * (q.map (perceived γ)).real {z | z.2 < z.1} ∧
      ∫ s, heavierUtility k 1 s ∂q = k * (q.map (perceived γ)).real {z | z.1 < z.2} := by
  have m1 : MeasurableSet {z : ℝ × ℝ | z.2 < z.1} := measurableSet_lt measurable_snd measurable_fst
  have m2 : MeasurableSet {z : ℝ × ℝ | z.1 < z.2} := measurableSet_lt measurable_fst measurable_snd
  have key : ∀ (E : Set (ℝ × ℝ)), MeasurableSet E → ∀ f : W × W → ℝ,
      (∀ s, f s = (perceived γ ⁻¹' E).indicator (fun _ => k) s) →
        ∫ s, f s ∂q = k * (q.map (perceived γ)).real E := by
    intro E hE f hf
    rw [integral_congr_ae (Filter.Eventually.of_forall hf),
      integral_indicator_const _ (measurable_perceived hγ hE),
      map_measureReal_apply (measurable_perceived hγ) hE, smul_eq_mul, mul_comm]
  constructor
  · refine key _ m1 _ fun s => ?_
    by_cases h : s.2 < s.1
    · rw [Set.indicator_of_mem (show s ∈ perceived γ ⁻¹' {z | z.2 < z.1} from hmono h)]
      simp [heavierUtility, h]
    · rw [Set.indicator_of_notMem (show s ∉ perceived γ ⁻¹' {z | z.2 < z.1} from
        fun h1 => h (hmono.lt_iff_lt.1 h1))]
      simp [heavierUtility, h]
  · refine key _ m2 _ fun s => ?_
    by_cases h : s.1 < s.2
    · rw [Set.indicator_of_mem (show s ∈ perceived γ ⁻¹' {z | z.1 < z.2} from hmono h)]
      simp [heavierUtility, h]
    · rw [Set.indicator_of_notMem (show s ∉ perceived γ ⁻¹' {z | z.1 < z.2} from
        fun h1 => h (hmono.lt_iff_lt.1 h1))]
      simp [heavierUtility, h]

variable {γ : W → ℝ} {hγ : Measurable γ} {v₀ v : ℝ≥0} {ml mr : ℝ} {P : Measure (W × W)}

/-- The normal measures are absolutely continuous with respect to each other, so that a statement
that holds for almost all messages also holds for almost all messages in every state. -/
theorem perception_ae (h : v ≠ 0) {C : ℝ × ℝ → Prop} (hC : ∀ᵐ m ∂(noisePair v ∘ₘ
      ((gaussianReal ml v₀).prod (gaussianReal mr v₀))), C m) (θ : ℝ × ℝ) :
    ∀ᵐ m ∂noisePair v θ, C m := by
  have i1 := isMarkovKernel_noisePair v
  have i3 := isMarkovKernel_noiseKernel v
  -- all the experiments are equivalent to Lebesgue measure
  have hac : ∀ θ θ' : ℝ × ℝ, noisePair v θ ≪ noisePair v θ' := by
    intro θ θ'
    rw [noisePair_apply, noisePair_apply]
    exact ((gaussianReal_absolutelyContinuous _ h).trans
      (gaussianReal_absolutelyContinuous' _ h)).prod
        ((gaussianReal_absolutelyContinuous _ h).trans (gaussianReal_absolutelyContinuous' _ h))
  have h1 := Measure.ae_ae_of_ae_comp hC
  obtain ⟨θ', hθ'⟩ := h1.exists
  exact (hac θ θ').ae_le hθ'

/-- Ties between the messages, also after a shift, have probability zero. -/
theorem perception_no_ties (h : v ≠ 0) (c : ℝ) (θ : ℝ × ℝ) :
    ∀ᵐ m ∂noisePair v θ, m.2 ≠ m.1 + c := by
  have := nullSingletonClass_gaussianReal (μ := θ.2) h
  have hm : MeasurableSet {m : ℝ × ℝ | m.2 = m.1 + c} :=
    measurableSet_eq_fun measurable_snd (measurable_fst.add_const c)
  rw [noisePair_apply]
  have h1 : ((gaussianReal θ.1 v).prod (gaussianReal θ.2 v)) {m | m.2 = m.1 + c} = 0 := by
    refine (Measure.measure_prod_null hm).2 (Filter.Eventually.of_forall fun x => ?_)
    exact measure_singleton (x + c)
  exact measure_mono_null (fun m hm => not_not.1 hm) h1

/-- Comparison of the posterior means of the two objects. -/
theorem posteriorMean_lt_iff (h₀ : v₀ ≠ 0) (h : v ≠ 0) (ml mr a b : ℝ) :
    (posteriorMean mr v₀ v b < posteriorMean ml v₀ v a ↔ b < a + v / v₀ * (ml - mr)) ∧
      (posteriorMean ml v₀ v a < posteriorMean mr v₀ v b ↔ a + v / v₀ * (ml - mr) < b) := by
  have h1 : (0 : ℝ) < v₀ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₀)
  have h2 : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h)
  have h3 : 0 < (v₀ / (v₀ + v) : ℝ) := by positivity
  have h4 : posteriorMean ml v₀ v a - posteriorMean mr v₀ v b =
      (v₀ / (v₀ + v) : ℝ) * (a + v / v₀ * (ml - mr) - b) := by
    rw [claim_5_2_weighted_average h₀ h, claim_5_2_weighted_average h₀ h]
    field_simp
    ring
  constructor
  · rw [← sub_pos, h4, mul_pos_iff_of_pos_left h3, sub_pos]
  · rw [← sub_pos, ← neg_sub, h4, ← mul_neg, mul_pos_iff_of_pos_left h3, neg_sub, sub_pos]

omit [LinearOrder W] in
/-- **The posterior of the perceived weights** (Strzalecki, p. 73): they are independent and normal
with the means `μ₁(m(x))` and the variance `σ₁²`, for almost every message in every state. -/
theorem claim_5_2_perceived_posterior (h₀ : v₀ ≠ 0) (h : v ≠ 0) [IsProbabilityMeasure P]
    (hP : P.map (perceived γ) = (gaussianReal ml v₀).prod (gaussianReal mr v₀))
    {q : Kernel (ℝ × ℝ) (W × W)} [IsMarkovKernel q]
    (hq : IsPosterior P (perceptionKernel hγ v) q) (s : W × W) :
    ∀ᵐ m ∂perceptionKernel hγ v s, (q m).map (perceived γ) =
      (gaussianReal (posteriorMean ml v₀ v m.1) (posteriorVar v₀ v)).prod
        (gaussianReal (posteriorMean mr v₀ v m.2) (posteriorVar v₀ v)) := by
  have hg := measurable_perceived hγ
  have i1 := isMarkovKernel_noisePair v
  have i2 := isMarkovKernel_normalPairPosterior ml mr v₀ v
  have i3 : IsMarkovKernel (q.map (perceived γ)) := Kernel.IsMarkovKernel.map q hg
  have h1 := (IsPosterior.map_state hg hq).2
  rw [hP] at h1
  have h2 := perception_ae h (h1.ae_eq (isPosterior_normalPair h₀ h ml mr)) (perceived γ s)
  change ∀ᵐ m ∂noisePair v (perceived γ s), _
  filter_upwards [h2] with m hm
  rw [← normalPairPosterior_apply, ← hm, Kernel.map_apply _ hg]

/-- **The posterior probability that the left object is heavier** is
`Φ((μ₁(m(l)) - μ₁(m(r))) / √(2 σ₁²))`. -/
theorem claim_5_2_left_probability (h₀ : v₀ ≠ 0) (h : v ≠ 0) (hmono : StrictMono γ)
    [IsProbabilityMeasure P]
    (hP : P.map (perceived γ) = (gaussianReal ml v₀).prod (gaussianReal mr v₀))
    {q : Kernel (ℝ × ℝ) (W × W)} [IsMarkovKernel q]
    (hq : IsPosterior P (perceptionKernel hγ v) q) (k : ℝ) (s : W × W) :
    ∀ᵐ m ∂perceptionKernel hγ v s,
      ∫ s', heavierUtility k 0 s' ∂q m = k * normalCDF ((posteriorMean ml v₀ v m.1 -
          posteriorMean mr v₀ v m.2) / √(posteriorVar v₀ v + posteriorVar v₀ v)) ∧
        ∫ s', heavierUtility k 1 s' ∂q m = k * normalCDF (-((posteriorMean ml v₀ v m.1 -
          posteriorMean mr v₀ v m.2) / √(posteriorVar v₀ v + posteriorVar v₀ v))) := by
  have hv := posteriorVar_ne_zero (v := v) h₀
  filter_upwards [claim_5_2_perceived_posterior h₀ h hP hq s] with m hm
  rw [(integral_heavierUtility hγ hmono k _).1, (integral_heavierUtility hγ hmono k _).2, hm,
    normal_compare hv]
  refine ⟨rfl, ?_⟩
  have h1 : ∀ a b : ℝ, ((gaussianReal a (posteriorVar v₀ v)).prod
      (gaussianReal b (posteriorVar v₀ v))).real {z | z.1 < z.2} =
        ((gaussianReal b (posteriorVar v₀ v)).prod
          (gaussianReal a (posteriorVar v₀ v))).real {z | z.2 < z.1} := by
    intro a b
    rw [← Measure.prod_swap (μ := gaussianReal a _), map_measureReal_apply measurable_swap
      (measurableSet_lt measurable_snd measurable_fst)]
    rfl
  rw [h1, normal_compare hv, ← neg_div, neg_sub]

/-- **The choice rule** (Strzalecki, p. 73): the agent strictly prefers the left object if and only
if its posterior mean is higher. -/
theorem claim_5_2_choice_rule_means (h₀ : v₀ ≠ 0) (h : v ≠ 0) (hmono : StrictMono γ)
    [IsProbabilityMeasure P]
    (hP : P.map (perceived γ) = (gaussianReal ml v₀).prod (gaussianReal mr v₀))
    {q : Kernel (ℝ × ℝ) (W × W)} [IsMarkovKernel q]
    (hq : IsPosterior P (perceptionKernel hγ v) q) {k : ℝ} (hk : 0 < k) (s : W × W) :
    ∀ᵐ m ∂perceptionKernel hγ v s,
      (∫ s', heavierUtility k 1 s' ∂q m < ∫ s', heavierUtility k 0 s' ∂q m ↔
        posteriorMean mr v₀ v m.2 < posteriorMean ml v₀ v m.1) ∧
      (∫ s', heavierUtility k 0 s' ∂q m < ∫ s', heavierUtility k 1 s' ∂q m ↔
        posteriorMean ml v₀ v m.1 < posteriorMean mr v₀ v m.2) := by
  have hs : 0 < √(posteriorVar v₀ v + posteriorVar v₀ v : ℝ) := by
    have h1 : (0 : ℝ) < posteriorVar v₀ v :=
      NNReal.coe_pos.2 (pos_iff_ne_zero.2 (posteriorVar_ne_zero h₀))
    exact Real.sqrt_pos.2 (by linarith)
  filter_upwards [claim_5_2_left_probability h₀ h hmono hP hq k s] with m hm
  rw [hm.1, hm.2, mul_lt_mul_iff_right₀ hk, mul_lt_mul_iff_right₀ hk,
    strictMono_normalCDF.lt_iff_lt, strictMono_normalCDF.lt_iff_lt]
  constructor
  · rw [neg_lt_self_iff, div_pos_iff_of_pos_right hs, sub_pos]
  · rw [lt_neg_self_iff, div_lt_iff₀ hs, zero_mul, sub_neg]

/-- **Taking the perception at face value is optimal** (Strzalecki, pp. 72-73): with a symmetric
prior the agent strictly prefers the left object if and only if its message is higher. -/
theorem claim_5_2_choice_rule {m₀ : ℝ} (h₀ : v₀ ≠ 0) (h : v ≠ 0) (hmono : StrictMono γ)
    [IsProbabilityMeasure P]
    (hP : P.map (perceived γ) = (gaussianReal m₀ v₀).prod (gaussianReal m₀ v₀))
    {q : Kernel (ℝ × ℝ) (W × W)} [IsMarkovKernel q]
    (hq : IsPosterior P (perceptionKernel hγ v) q) {k : ℝ} (hk : 0 < k) (s : W × W) :
    ∀ᵐ m ∂perceptionKernel hγ v s,
      (∫ s', heavierUtility k 1 s' ∂q m < ∫ s', heavierUtility k 0 s' ∂q m ↔ m.2 < m.1) ∧
        (∫ s', heavierUtility k 0 s' ∂q m < ∫ s', heavierUtility k 1 s' ∂q m ↔ m.1 < m.2) := by
  have h3 : ∀ a b, posteriorMean m₀ v₀ v a < posteriorMean m₀ v₀ v b ↔ a < b := by
    intro a b
    rw [(posteriorMean_lt_iff h₀ h m₀ m₀ b a).1, sub_self, mul_zero, add_zero]
  filter_upwards [claim_5_2_choice_rule_means h₀ h hmono hP hq hk s] with m hm
  rwa [h3, h3] at hm

/-! ### Choice probabilities -/

/-- **The choice probabilities for arbitrary prior means** (Strzalecki, p. 73): the left object is
chosen in the state `s` with probability
`Φ((γ(s(l)) - γ(s(r)) + (σ_ε² / σ₀²) (μ_l - μ_r)) / √(2 σ_ε²))`, whatever the tie-breakers. -/
theorem claim_5_2_choice_probability (h₀ : v₀ ≠ 0) (h : v ≠ 0) (hmono : StrictMono γ)
    (hP : P.map (perceived γ) = (gaussianReal ml v₀).prod (gaussianReal mr v₀))
    {q : Kernel (ℝ × ℝ) (W × W)} {k : ℝ} (hk : 0 < k) {ρ : W × W → SCF (Fin 2)}
    (hB : BayesRep P (perceptionKernel hγ v) q (heavierUtility k) ρ) (s : W × W) :
    (ρ s).P Finset.univ 0 =
      normalCDF ((γ s.1 - γ s.2 + v / v₀ * (ml - mr)) / √(v + v)) := by
  have := hB.prior
  have := hB.experiment
  have := hB.markov
  obtain ⟨Ψ, mΨ, Q, T, ht⟩ := hB.choice s
  have hlaw : (perceptionKernel hγ v s).map (fun m => (m.1 + v / v₀ * (ml - mr), m.2)) =
      (gaussianReal (γ s.1 + v / v₀ * (ml - mr)) v).prod (gaussianReal (γ s.2) v) := by
    rw [perceptionKernel_apply, ← gaussianReal_map_add_const]
    have h5 := Measure.map_prod_map (gaussianReal (γ s.1) v) (gaussianReal (γ s.2) v)
      (f := fun x => x + v / v₀ * (ml - mr)) (g := id) (by fun_prop) measurable_id
    rw [Measure.map_id] at h5
    exact h5.symm
  have hf : Measurable fun m : ℝ × ℝ => (m.1 + v / v₀ * (ml - mr), m.2) := by fun_prop
  have hset : MeasurableSet {z : ℝ × ℝ | z.2 < z.1} :=
    measurableSet_lt measurable_snd measurable_fst
  have hval : (perceptionKernel hγ v s).real
      {m | m.2 < m.1 + v / v₀ * (ml - mr)} =
        normalCDF ((γ s.1 - γ s.2 + v / v₀ * (ml - mr)) / √(v + v)) := by
    have h5 := normal_compare (w := v) h (γ s.1 + v / v₀ * (ml - mr)) (γ s.2)
    rw [← hlaw, map_measureReal_apply hf hset] at h5
    rw [show γ s.1 - γ s.2 + v / v₀ * (ml - mr) = γ s.1 + v / v₀ * (ml - mr) - γ s.2 by ring,
      ← h5]
    rfl
  have hnt := perception_no_ties h (v / v₀ * (ml - mr)) (perceived γ s)
  have hrule := claim_5_2_choice_rule_means h₀ h hmono hP hB.posterior hk s
  have hprop : IsProper (perceptionKernel hγ v s)
      fun m x => ∫ s', heavierUtility k x s' ∂q m := by
    have h5 : ∀ᵐ m ∂perceptionKernel hγ v s, ∫ s', heavierUtility k 0 s' ∂q m ≠
        ∫ s', heavierUtility k 1 s' ∂q m := by
      filter_upwards [hrule, hnt] with m hm hm' he
      rw [he, (posteriorMean_lt_iff h₀ h ml mr m.1 m.2).1,
        (posteriorMean_lt_iff h₀ h ml mr m.1 m.2).2] at hm
      rcases lt_or_gt_of_ne hm' with h7 | h7
      · exact lt_irrefl _ (hm.1.2 h7)
      · exact lt_irrefl _ (hm.2.2 h7)
    refine isProper_iff.2 fun x y hxy => ?_
    fin_cases x <;> fin_cases y
    · exact absurd rfl hxy
    · exact h5
    · exact h5.mono fun m hm => hm.symm
    · exact absurd rfl hxy
  rw [(tieBreakerRep_ruRep ht hprop).prob_eq _ 0 (Finset.mem_univ _), ← hval]
  refine measureReal_congr ?_
  filter_upwards [hrule, hnt] with m hm hm'
  rw [(posteriorMean_lt_iff h₀ h ml mr m.1 m.2).1,
    (posteriorMean_lt_iff h₀ h ml mr m.1 m.2).2] at hm
  refine propext ⟨fun hA => ?_, fun hA y _ => ?_⟩
  · have h5 := not_lt.1 (hm.2.not.1 (not_lt.2 (hA 1 (Finset.mem_univ _))))
    exact lt_of_le_of_ne h5 hm'
  · fin_cases y
    · exact le_rfl
    · exact (hm.1.2 hA).le

/-- **Thurstone's model from Bayes' rule** (Strzalecki, p. 73): with a symmetric prior, the
probability of choosing the left object in the state `s` is the probability with which `s(l)` is
chosen over `s(r)` in Thurstone's model with the same `γ` and the same noise. -/
theorem claim_5_2_thurstone {m₀ : ℝ} (h₀ : v₀ ≠ 0) (h : v ≠ 0) (hmono : StrictMono γ)
    (hP : P.map (perceived γ) = (gaussianReal m₀ v₀).prod (gaussianReal m₀ v₀))
    {q : Kernel (ℝ × ℝ) (W × W)} {k : ℝ} (hk : 0 < k) {ρ : W × W → SCF (Fin 2)}
    (hB : BayesRep P (perceptionKernel hγ v) q (heavierUtility k) ρ) {σ : ℝ} (hσ : 0 < σ)
    (hv : (v : ℝ) = σ ^ 2) {ρT : SCF W} (hT : IsThurstone γ σ ρT) (s : W × W) :
    (ρ s).P Finset.univ 0 = ρT.binary s.1 s.2 := by
  rw [claim_5_2_choice_probability h₀ h hmono hP hk hB s, example_1_15 hσ hT, sub_self, mul_zero,
    add_zero, hv, ← mul_two, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]

/-- **No dependence on the prior variance, the prior mean or the reward** (Strzalecki, p. 73): with
symmetric priors the choice probabilities depend neither on `σ₀` and `μ₀` (no frequency-dependence)
nor on the size `k` of the reward (no payoff-monotonicity). -/
theorem claim_5_2_prior_independent {m₀ m₀' : ℝ} {v₀' : ℝ≥0} (h₀ : v₀ ≠ 0) (h₀' : v₀' ≠ 0)
    (h : v ≠ 0) (hmono : StrictMono γ) {P' : Measure (W × W)}
    (hP : P.map (perceived γ) = (gaussianReal m₀ v₀).prod (gaussianReal m₀ v₀))
    (hP' : P'.map (perceived γ) = (gaussianReal m₀' v₀').prod (gaussianReal m₀' v₀'))
    {q q' : Kernel (ℝ × ℝ) (W × W)} {k k' : ℝ} (hk : 0 < k) (hk' : 0 < k')
    {ρ ρ' : W × W → SCF (Fin 2)}
    (hB : BayesRep P (perceptionKernel hγ v) q (heavierUtility k) ρ)
    (hB' : BayesRep P' (perceptionKernel hγ v) q' (heavierUtility k') ρ') (s : W × W) :
    (ρ s).P Finset.univ 0 = (ρ' s).P Finset.univ 0 := by
  rw [claim_5_2_choice_probability h₀ h hmono hP hk hB s,
    claim_5_2_choice_probability h₀' h hmono hP' hk' hB' s, sub_self, sub_self, mul_zero, mul_zero]

/-- **A prior that favors the left object** (Strzalecki, p. 73): if the prior mean of the left
object is higher than the one of the right object, then in every state it is chosen with a strictly
higher probability than in Thurstone's model. -/
theorem claim_5_2_heavier_left (h₀ : v₀ ≠ 0) (h : v ≠ 0) (hmono : StrictMono γ) (hlr : mr < ml)
    (hP : P.map (perceived γ) = (gaussianReal ml v₀).prod (gaussianReal mr v₀))
    {q : Kernel (ℝ × ℝ) (W × W)} {k : ℝ} (hk : 0 < k) {ρ : W × W → SCF (Fin 2)}
    (hB : BayesRep P (perceptionKernel hγ v) q (heavierUtility k) ρ) {σ : ℝ} (hσ : 0 < σ)
    (hv : (v : ℝ) = σ ^ 2) {ρT : SCF W} (hT : IsThurstone γ σ ρT) (s : W × W) :
    ρT.binary s.1 s.2 < (ρ s).P Finset.univ 0 := by
  have h1 : (0 : ℝ) < v₀ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₀)
  have h2 : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h)
  have h3 : √(v + v : ℝ) = σ * √2 := by
    rw [hv, ← mul_two, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  rw [claim_5_2_choice_probability h₀ h hmono hP hk hB s, example_1_15 hσ hT, h3]
  have h4 : 0 < (v / v₀ : ℝ) * (ml - mr) := mul_pos (by positivity) (sub_pos.2 hlr)
  exact strictMono_normalCDF (div_lt_div_of_pos_right (by linarith) (by positivity))

/-! ### Opting out -/

/-- **Opting out** (Strzalecki, p. 73): suppose that the agent may also take a sure payment, equal
to the fraction `c` of the reward with `1/2 < c < 1`. Then there is a strictly increasing function
`t` of the posterior variance such that for almost all messages the sure payment is strictly better
than both objects if and only if `|μ₁(m(l)) - μ₁(m(r))| < t(σ₁²)`. The function `t` depends only
on `c`. -/
theorem claim_5_2_opt_out {c : ℝ} (hc : c ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ∃ t : ℝ≥0 → ℝ, StrictMono t ∧ ∀ (γ : W → ℝ) (hγ : Measurable γ) (v₀ v : ℝ≥0) (ml mr k : ℝ)
      (P : Measure (W × W)) (q : Kernel (ℝ × ℝ) (W × W)), v₀ ≠ 0 → v ≠ 0 → StrictMono γ → 0 < k →
        IsProbabilityMeasure P → IsMarkovKernel q →
          P.map (perceived γ) = (gaussianReal ml v₀).prod (gaussianReal mr v₀) →
            IsPosterior P (perceptionKernel hγ v) q → ∀ s, ∀ᵐ m ∂perceptionKernel hγ v s,
              ((∀ x, ∫ s', heavierUtility k x s' ∂q m < c * k) ↔
                |posteriorMean ml v₀ v m.1 - posteriorMean mr v₀ v m.2| <
                  t (posteriorVar v₀ v)) := by
  obtain ⟨z, hz⟩ := exists_normalCDF_eq (p := c) ⟨by linarith [hc.1], hc.2⟩
  have hz0 : 0 < z := by
    refine strictMono_normalCDF.lt_iff_lt.1 ?_
    rw [normalCDF_zero, hz]
    exact hc.1
  refine ⟨fun w => z * √(w + w : ℝ), fun w w' hw => ?_, ?_⟩
  · have h1 : (w : ℝ) < w' := hw
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (add_nonneg w.2 w.2) (by linarith)) hz0
  · intro γ hγ v₀ v ml mr k P q h₀ h hmono hk iP iq hP hq s
    have hs : 0 < √(posteriorVar v₀ v + posteriorVar v₀ v : ℝ) := by
      have h1 : (0 : ℝ) < posteriorVar v₀ v :=
        NNReal.coe_pos.2 (pos_iff_ne_zero.2 (posteriorVar_ne_zero h₀))
      exact Real.sqrt_pos.2 (by linarith)
    filter_upwards [claim_5_2_left_probability h₀ h hmono hP hq k s] with m hm
    rw [Fin.forall_fin_two, hm.1, hm.2, mul_comm c k, mul_lt_mul_iff_right₀ hk,
      mul_lt_mul_iff_right₀ hk, ← hz, strictMono_normalCDF.lt_iff_lt,
      strictMono_normalCDF.lt_iff_lt, ← neg_div, div_lt_iff₀ hs, div_lt_iff₀ hs, abs_lt]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, by linarith⟩

/-! ### The model exists -/

/-- **The model of Section 5.2.3 exists**: for real weights with `γ = id`, every prior mean, all
positive variances and every reward there are a posterior and choice probabilities. -/
theorem claim_5_2_model_exists (h₀ : v₀ ≠ 0) (h : v ≠ 0) (ml mr k : ℝ) :
    ∃ (P : Measure (ℝ × ℝ)) (q : Kernel (ℝ × ℝ) (ℝ × ℝ)) (ρ : ℝ × ℝ → SCF (Fin 2)),
      StrictMono (id : ℝ → ℝ) ∧
        P.map (perceived id) = (gaussianReal ml v₀).prod (gaussianReal mr v₀) ∧
          BayesRep P (perceptionKernel measurable_id v) q (heavierUtility k) ρ := by
  have i1 := isMarkovKernel_perceptionKernel (W := ℝ) measurable_id v
  have i2 := isMarkovKernel_normalPairPosterior ml mr v₀ v
  have hid : perceived (id : ℝ → ℝ) = id := rfl
  have hker : perceptionKernel (W := ℝ) measurable_id v = noisePair v := by
    ext s : 1
    rfl
  have hm : ∀ x, Measurable (heavierUtility (W := ℝ) k x) := by
    intro x
    unfold heavierUtility
    by_cases hx : x = 0
    · simp only [hx, ↓reduceIte]
      exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
        measurable_const
    · simp only [hx, ↓reduceIte]
      exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd) measurable_const
        measurable_const
  have hb : ∀ x s, |heavierUtility (W := ℝ) k x s| ≤ |k| := by
    intro x s
    unfold heavierUtility
    split_ifs <;> simp
  have hU : Measurable fun (m : ℝ × ℝ) x =>
      ∫ s', heavierUtility (W := ℝ) k x s' ∂normalPairPosterior ml mr v₀ v m :=
    measurable_pi_iff.2 fun x => ((hm x).stronglyMeasurable.integral_kernel).measurable
  let T : Fin 2 → ℝ := fun x => if x = 0 then 0 else 1
  have hT : IsProper (Measure.dirac PUnit.unit) fun (_ : PUnit.{1}) => T := by
    refine isProper_iff.2 fun x y hxy => Filter.Eventually.of_forall fun _ he => hxy ?_
    fin_cases x <;> fin_cases y <;> simp_all [T]
  choose ρ hρ using fun s : ℝ × ℝ => claim_1_6_gp_well_defined
    (perceptionKernel (W := ℝ) measurable_id v s) (Measure.dirac PUnit.unit) hU
      (measurable_const (a := T)) hT
  refine ⟨(gaussianReal ml v₀).prod (gaussianReal mr v₀), normalPairPosterior ml mr v₀ v, ρ,
    strictMono_id, by rw [hid, Measure.map_id], ⟨inferInstance, i1, i2, ?_, hm, fun x => ?_,
      fun s => ⟨_, _, _, _, hρ s⟩⟩⟩
  · rw [hker]
    exact isPosterior_normalPair h₀ h ml mr
  · exact Integrable.of_bound (hm x).aestronglyMeasurable |k|
      (Filter.Eventually.of_forall fun s => hb x s)

/-- A choice function with a distribution over posteriors in the sense of Definition 5.2 that is not
deterministic: the agent of Section 5.2.3 with a symmetric prior, in a state with equal weights,
chooses each object with probability `1/2`. -/
theorem claim_5_1_posteriorRep_example : ∃ ρ : SCF (Fin 2),
    ρ.P Finset.univ 0 = 1 / 2 ∧ HasPosteriorRep ρ := by
  obtain ⟨P, q, ρ, hmono, hP, hB⟩ := claim_5_2_model_exists (v₀ := 1) (v := 1) one_ne_zero
    one_ne_zero 0 0 1
  refine ⟨ρ (0, 0), ?_, proposition_5_4_i_iv (hB.hasRU (0, 0))⟩
  rw [claim_5_2_choice_probability one_ne_zero one_ne_zero hmono hP one_pos hB (0, 0)]
  simp [normalCDF_zero]

end Strzalecki.BayesianChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Menu-dependent information

Strzalecki, *Stochastic Choice Theory*, Section 5.4 (pp. 79-80), and the remark on menus on p. 69:
Example 5.25 (the restaurant), Definition 5.26 and the necessity part of Theorem 5.27 (Safonov).

* The formula in Definition 5.26 omits the prior: the choice probabilities `β^A_s(...)` have to be
  averaged with the weights `p(s)`. As printed the numbers `ρ(x, A)` have sum at least `|S|`, so
  that there can be only one state (`definition_5_26_printed_false`).
* The set of states is an arbitrary measurable space here, and `v(x, ·)` is integrable. As in the
  book there is no tie-breaker, so that ties have probability zero on every menu.
* `theorem_5_27_necessity` needs no assumption on `X`.
-/

namespace Strzalecki.BayesianChoice

open MeasureTheory ProbabilityTheory RandomUtility

universe u

variable {X : Type u}

/-! ### Representation and sure choice -/

variable {S : Type*} [MeasurableSpace S] (p : Measure S) (v : X → S → ℝ)
    (ρ : SCF X) in
/-- **Definition 5.26**, corrected (Strzalecki, p. 80): `ρ` has a **menu-dependent Bayes
representation** with prior `p` and utility `v` if for every menu `A` there are messages, an
experiment `β^A` and its posterior `q^A` such that `ρ(x, A)` is the probability, on average over the
states with the weights `p`, that `x` maximizes `E_{q^A_m} v` on `A`. -/
structure MenuBayesRep : Prop where
  prior : IsProbabilityMeasure p
  measurable : ∀ x, Measurable (v x)
  integrable : ∀ x, Integrable (v x) p
  choice : ∀ A : Finset X, A.Nonempty → ∃ (M : Type u) (_ : MeasurableSpace M) (β : Kernel S M)
    (q : Kernel M S), IsMarkovKernel β ∧ IsMarkovKernel q ∧ IsPosterior p β q ∧
      ∀ x ∈ A, ρ.P A x =
        ∫ s, (β s).real {m | ∀ y ∈ A, ∫ s', v y s' ∂q m ≤ ∫ s', v x s' ∂q m} ∂p

/-- `ρ` has a menu-dependent Bayes representation for some space of states. -/
def HasMenuBayesRep (ρ : SCF X) : Prop :=
  ∃ (S : Type u) (_ : MeasurableSpace S) (p : Measure S) (v : X → S → ℝ), MenuBayesRep p v ρ

/-- The relation `x ≿* y` of Theorem 5.27 (Strzalecki, p. 80) for `x ≠ y`: `x` is chosen for sure
from some menu that contains `y`. -/
def SureOver (ρ : SCF X) (x y : X) : Prop := x ≠ y ∧ ∃ A : Finset X, y ∈ A ∧ ρ.P A x = 1

/-- The average over the states of the probability of an event is its probability under the law of
the message. -/
theorem integral_kernel_real {S M : Type*} [MeasurableSpace S] [MeasurableSpace M] (p : Measure S)
    (β : Kernel S M) [IsMarkovKernel β] {E : Set M} (hE : MeasurableSet E) :
    ∫ s, (β s).real E ∂p = (β ∘ₘ p).real E := by
  rw [measureReal_def, Measure.bind_apply hE β.aemeasurable]
  exact integral_toReal (β.measurable_coe hE).aemeasurable
    (Filter.Eventually.of_forall fun s => measure_lt_top _ _)

/-- The event that `x` maximizes the posterior expected utility on `A` is measurable. -/
theorem measurableSet_optimal {S M : Type*} [MeasurableSpace S] [MeasurableSpace M]
    {v : X → S → ℝ} (hv : ∀ x, Measurable (v x)) (q : Kernel M S) [IsMarkovKernel q]
    (A : Finset X) (x : X) :
    MeasurableSet {m | ∀ y ∈ A, ∫ s', v y s' ∂q m ≤ ∫ s', v x s' ∂q m} := by
  have hm : ∀ z, Measurable fun m => ∫ s, v z s ∂q m := fun z =>
    ((hv z).stronglyMeasurable.integral_kernel (κ := q)).measurable
  have h : {m | ∀ y ∈ A, ∫ s', v y s' ∂q m ≤ ∫ s', v x s' ∂q m} =
      ⋂ y ∈ A, {m | ∫ s', v y s' ∂q m ≤ ∫ s', v x s' ∂q m} := by
    ext m
    simp
  rw [h]
  exact Finset.measurableSet_biInter A fun y _ => measurableSet_le (hm y) (hm x)

/-- **The formula of Definition 5.26 for a finite set of states**, with the weights `p(s)` that are
missing in the book. -/
theorem definition_5_26_finite {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {p : S → ℝ} (hp : p ∈ beliefSet S) {v : X → S → ℝ} {ρ : SCF X} :
    MenuBayesRep (finiteLaw p) v ρ ↔ ∀ A : Finset X, A.Nonempty →
      ∃ (M : Type u) (_ : MeasurableSpace M) (β : Kernel S M) (q : Kernel M S),
        IsMarkovKernel β ∧ IsMarkovKernel q ∧ IsPosterior (finiteLaw p) β q ∧ ∀ x ∈ A, ρ.P A x =
          ∑ s, p s * (β s).real {m | ∀ y ∈ A, ∫ s', v y s' ∂q m ≤ ∫ s', v x s' ∂q m} := by
  have hpr := isProbabilityMeasure_finiteLaw hp.1 hp.2
  constructor
  · intro h
    simpa only [integral_finiteLaw hp] using h.choice
  · intro h
    refine ⟨hpr, fun _ => measurable_of_finite _, fun _ => Integrable.of_finite, ?_⟩
    simpa only [integral_finiteLaw hp] using h

/-- **Definition 5.26 is wrong as printed** (Strzalecki, p. 80): if `ρ(x, A)` is the sum of
`β^A_s({m : x is optimal at q^A_m})` over the states, without the weights `p(s)`, then there is only
one state. This holds for all posterior expected utilities `U`. -/
theorem definition_5_26_printed_false {S M : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSpace M] (β : Kernel S M) [IsMarkovKernel β] {U : M → X → ℝ}
    {ρ : SCF X} {A : Finset X} (hA : A.Nonempty)
    (h : ∀ x ∈ A, ρ.P A x = ∑ s, (β s).real {m | ∀ y ∈ A, U m y ≤ U m x}) :
    Fintype.card S ≤ 1 := by
  have h1 : ∀ s, 1 ≤ ∑ x ∈ A, (β s).real {m | ∀ y ∈ A, U m y ≤ U m x} := by
    intro s
    have h2 : (⋃ x ∈ A, {m | ∀ y ∈ A, U m y ≤ U m x}) = Set.univ := by
      refine Set.eq_univ_of_forall fun m => ?_
      obtain ⟨x, hx, h3⟩ := A.exists_max_image (U m) hA
      exact Set.mem_biUnion hx h3
    rw [← probReal_univ (μ := β s), ← h2]
    exact measureReal_biUnion_finset_le A _
  have h2 : ((Fintype.card S : ℕ) : ℝ) ≤ 1 := by
    rw [← ρ.sum_eq_one A hA, Finset.sum_congr rfl h, Finset.sum_comm]
    calc ((Fintype.card S : ℕ) : ℝ) = ∑ _s : S, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun s _ => h1 s
  exact_mod_cast h2

/-! ### Necessity -/

/-- **Sure choice reveals the ex ante ranking**: if `x` is chosen for sure from a menu that contains
`y`, then `x` has the higher expected utility under the prior. -/
theorem MenuBayesRep.integral_lt {S : Type*} [MeasurableSpace S] {p : Measure S} {v : X → S → ℝ}
    {ρ : SCF X} (h : MenuBayesRep p v ρ) {x y : X} (hxy : SureOver ρ x y) :
    ∫ s, v y s ∂p < ∫ s, v x s ∂p := by
  classical
  have := h.prior
  obtain ⟨hne, A, hy, hx1⟩ := hxy
  have hx : x ∈ A := by
    by_contra hn
    rw [ρ.eq_zero A x hn] at hx1
    exact zero_ne_one hx1
  obtain ⟨M, mM, β, q, hβ, hq, hpost, hc⟩ := h.choice A ⟨x, hx⟩
  have hy0 : ρ.P A y = 0 := by
    have h1 : ρ.P A x + ρ.P A y ≤ ∑ z ∈ A, ρ.P A z := by
      rw [← Finset.sum_pair hne]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy)) fun z _ _ => ρ.nonneg A z
    rw [ρ.sum_eq_one A ⟨x, hx⟩, hx1] at h1
    exact le_antisymm (by linarith) (ρ.nonneg A y)
  have mx := measurableSet_optimal h.measurable q A x
  have my := measurableSet_optimal h.measurable q A y
  rw [hc x hx, integral_kernel_real p β mx] at hx1
  rw [hc y hy, integral_kernel_real p β my] at hy0
  have ax : ∀ᵐ m ∂(β ∘ₘ p), ∀ z ∈ A, ∫ s', v z s' ∂q m ≤ ∫ s', v x s' ∂q m := by
    have h1 := probReal_compl_eq_one_sub (μ := β ∘ₘ p) mx
    rw [hx1, sub_self] at h1
    exact (measureReal_eq_zero_iff).1 h1
  have ay : ∀ᵐ m ∂(β ∘ₘ p), ¬ ∀ z ∈ A, ∫ s', v z s' ∂q m ≤ ∫ s', v y s' ∂q m := by
    refine measure_mono_null (fun m hm => not_not.1 hm) ((measureReal_eq_zero_iff).1 hy0)
  have hlt : ∀ᵐ m ∂(β ∘ₘ p), ∫ s', v y s' ∂q m < ∫ s', v x s' ∂q m := by
    filter_upwards [ax, ay] with m h1 h2
    refine lt_of_le_of_ne (h1 y hy) fun he => h2 fun z hz => ?_
    rw [he]
    exact h1 z hz
  have ix := hpost.integrable_expectation (h.measurable x) (h.integrable x)
  have iy := hpost.integrable_expectation (h.measurable y) (h.integrable y)
  rw [← claim_5_1_martingale_integral hpost (h.integrable x),
    ← claim_5_1_martingale_integral hpost (h.integrable y)]
  refine lt_of_le_of_ne (integral_mono_ae iy ix (hlt.mono fun m hm => hm.le)) fun he => ?_
  have h1 : ∫ m, (∫ s', v x s' ∂q m) - ∫ s', v y s' ∂q m ∂(β ∘ₘ p) = 0 := by
    rw [integral_sub ix iy, he, sub_self]
  have h2 := (integral_eq_zero_iff_of_nonneg_ae
    (hlt.mono fun m hm => (sub_pos.2 hm).le) (ix.sub iy)).1 h1
  obtain ⟨m, h3, h4⟩ := (h2.and hlt).exists
  exact (sub_pos.2 h4).ne' h3

/-- **Theorem 5.27, necessity** (Safonov; Strzalecki, p. 80): if `ρ` has a menu-dependent Bayes
representation, then `≿*` is acyclic. This holds for every set `X` of alternatives. -/
theorem theorem_5_27_necessity {S : Type*} [MeasurableSpace S] {p : Measure S} {v : X → S → ℝ}
    {ρ : SCF X} (h : MenuBayesRep p v ρ) : CE.Foundations.AcyclicRel (SureOver ρ) := by
  have h1 : ∀ x y, Relation.ReflTransGen (SureOver ρ) x y → ∫ s, v y s ∂p ≤ ∫ s, v x s ∂p := by
    intro x y hxy
    induction hxy with
    | refl => exact le_rfl
    | tail _ h2 ih => exact (h.integral_lt h2).le.trans ih
  exact fun x y hxy hyx => absurd (h.integral_lt hyx) (not_lt.2 (h1 x y hxy))

/-! ### Example 5.25 -/

/-- The payoffs in Table 5.2 (Strzalecki, p. 80). The alternatives are `0` steak tartare, `1`
chicken and `2` fish; the state is `0` for a good and `1` for a bad chef. -/
def chefUtility (x : Fin 3) (s : Fin 2) : ℝ :=
  if s = 0 then ![10, 7, 3] x else ![0, 5, 0] x

/-- What the guest orders in Example 5.25: fish on the menu reveals the quality of the chef. Without
fish, or without one of the other dishes, the guest has no information. -/
def chefOrder (s : Fin 2) (A : Finset (Fin 3)) : Fin 3 :=
  if A = Finset.univ then (if s = 0 then 0 else 1) else if 1 ∈ A then 1 else if 0 ∈ A then 0 else 2

theorem chefOrder_mem (s : Fin 2) {A : Finset (Fin 3)} (hA : A.Nonempty) : chefOrder s A ∈ A := by
  revert s A
  decide

/-- The state-dependent choices of the guest in Example 5.25. -/
noncomputable def chefSCF (s : Fin 2) : SCF (Fin 3) :=
  SCF.mk' (fun A x => if x = chefOrder s A then 1 else 0)
    (fun A x _ => by split_ifs <;> norm_num) fun A hA => by
      rw [Finset.sum_ite_eq' A, ite_eq_left (chefOrder_mem s hA)]

/-- The choices of the guest as recorded by an analyst who does not observe the state, for the
uniform prior. -/
noncomputable def chefAverage : SCF (Fin 3) :=
  SCF.mk' (fun A x => 1 / 2 * (chefSCF 0).P A x + 1 / 2 * (chefSCF 1).P A x)
    (fun A x _ => add_nonneg (mul_nonneg (by norm_num) ((chefSCF 0).nonneg A x))
      (mul_nonneg (by norm_num) ((chefSCF 1).nonneg A x))) fun A hA => by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (chefSCF 0).sum_eq_one A hA,
        (chefSCF 1).sum_eq_one A hA]
      norm_num

theorem chefSCF_apply (s : Fin 2) {A : Finset (Fin 3)} {x : Fin 3} (hx : x ∈ A) :
    (chefSCF s).P A x = if x = chefOrder s A then 1 else 0 := SCF.mk'_apply hx

theorem chefAverage_apply {A : Finset (Fin 3)} {x : Fin 3} (hx : x ∈ A) : chefAverage.P A x =
    1 / 2 * (if x = chefOrder 0 A then 1 else 0) + 1 / 2 * if x = chefOrder 1 A then 1 else 0 := by
  rw [chefAverage, SCF.mk'_apply hx, chefSCF_apply 0 hx, chefSCF_apply 1 hx]

/-- The uniform prior in Example 5.25. -/
noncomputable def chefPrior (_ : Fin 2) : ℝ := 1 / 2

theorem chefPrior_mem : chefPrior ∈ beliefSet (Fin 2) :=
  ⟨fun _ => by norm_num [chefPrior], by norm_num [chefPrior]⟩

/-- **Example 5.25** (Strzalecki, pp. 79-80): with fish on the menu the guest learns the quality of
the chef and orders steak tartare or chicken with probability `1/2` each, without fish the guest
orders chicken. These choices have a menu-dependent Bayes representation with the uniform prior and
the payoffs of Table 5.2, but violate Regularity, so that they have no random utility
representation. -/
theorem example_5_25 : MenuBayesRep (finiteLaw chefPrior) chefUtility chefAverage ∧
    chefAverage.P {0, 1, 2} 0 = 1 / 2 ∧ chefAverage.P {0, 1, 2} 1 = 1 / 2 ∧
      chefAverage.P {0, 1, 2} 2 = 0 ∧ chefAverage.P {0, 1} 0 = 0 ∧ chefAverage.P {0, 1} 1 = 1 ∧
        ¬ Regularity chefAverage ∧ ¬ HasRU chefAverage := by
  have hu : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
  have h01 : ({0, 1} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have e1 : chefAverage.P {0, 1, 2} 0 = 1 / 2 := by
    rw [chefAverage_apply (by simp), hu]
    norm_num [chefOrder]
  have e2 : chefAverage.P {0, 1} 0 = 0 := by
    rw [chefAverage_apply (by simp)]
    norm_num [chefOrder, h01]
  have hreg : ¬ Regularity chefAverage := by
    intro h
    have h1 := (regularity_iff _).1 h
    have h2 : chefAverage.P {0, 1, 2} 0 ≤ chefAverage.P {0, 1} 0 := by
      apply h1 <;> decide
    rw [e1, e2] at h2
    norm_num at h2
  refine ⟨(definition_5_26_finite chefPrior_mem).2 fun A hA => ?_, e1, ?_, ?_, e2, ?_, hreg,
    fun h => hreg (proposition_2_2 h)⟩
  · have hpr := isProbabilityMeasure_finiteLaw chefPrior_mem.1 chefPrior_mem.2
    by_cases hAu : A = Finset.univ
    · refine ⟨Fin 2, inferInstance, Kernel.id, Kernel.id, inferInstance, inferInstance,
        isPosterior_id, fun x hx => ?_⟩
      rw [chefAverage_apply hx, Fin.sum_univ_two, hAu]
      have h1 : ∀ s : Fin 2, (Kernel.id s : Measure (Fin 2)).real {m : Fin 2 |
          ∀ y ∈ (Finset.univ : Finset (Fin 3)),
            ∫ s', chefUtility y s' ∂(Kernel.id : Kernel (Fin 2) (Fin 2)) m ≤
            ∫ s', chefUtility x s' ∂(Kernel.id : Kernel (Fin 2) (Fin 2)) m} =
              if x = chefOrder s Finset.univ then 1 else 0 := by
        intro s
        have h2 : (∀ y ∈ (Finset.univ : Finset (Fin 3)), chefUtility y s ≤ chefUtility x s) ↔
            x = chefOrder s Finset.univ := by
          fin_cases s <;> fin_cases x <;>
            simp [Fin.forall_fin_succ, chefUtility, chefOrder] <;> norm_num
        simp only [Kernel.id_apply, integral_dirac, measureReal_def]
        rw [Measure.dirac_apply' _ (Set.toFinite _).measurableSet]
        rw [Set.indicator_apply]
        simp only [Set.mem_ofPred_eq, h2]
        split_ifs <;> simp
      rw [h1, h1]
      rfl
    · refine ⟨Unit, inferInstance, Kernel.const _ (Measure.dirac ()),
        Kernel.const _ (finiteLaw chefPrior), inferInstance, inferInstance, isPosterior_const _,
          fun x hx => ?_⟩
      have h1 : ∀ y, ∫ s', chefUtility y s' ∂finiteLaw chefPrior = ![5, 6, 3 / 2] y := by
        intro y
        rw [integral_finiteLaw chefPrior_mem, Fin.sum_univ_two]
        fin_cases y <;> norm_num [chefPrior, chefUtility]
      have h2 : (∀ y ∈ A, (![5, 6, 3 / 2] : Fin 3 → ℝ) y ≤ ![5, 6, 3 / 2] x) ↔
          x = chefOrder 0 A := by
        constructor
        · intro h3
          have h4 := h3 _ (chefOrder_mem 0 hA)
          rw [chefOrder, ite_eq_right hAu] at h4 ⊢
          split_ifs at h4 ⊢ with h5 h6
          · fin_cases x
            · exact absurd h4 (by norm_num)
            · rfl
            · exact absurd h4 (by norm_num)
          · fin_cases x
            · rfl
            · exact absurd hx h5
            · exact absurd h4 (by norm_num)
          · fin_cases x
            · exact absurd hx h6
            · exact absurd hx h5
            · rfl
        · intro h3 y hy
          rw [h3, chefOrder, ite_eq_right hAu]
          split_ifs with h5 h6
          · fin_cases y <;> norm_num
          · fin_cases y
            · exact le_rfl
            · exact absurd hy h5
            · norm_num
          · fin_cases y
            · exact absurd hy h6
            · exact absurd hy h5
            · exact le_rfl
      have h3 : chefOrder 1 A = chefOrder 0 A := by
        rw [chefOrder, chefOrder, ite_eq_right hAu, ite_eq_right hAu]
      rw [chefAverage_apply hx, h3, Fin.sum_univ_two]
      simp only [Kernel.const_apply, h1, h2]
      by_cases h4 : x = chefOrder 0 A
      · simp [h4, chefPrior]
      · simp [h4]
  · rw [chefAverage_apply (by simp), hu]
    norm_num [chefOrder]
  · rw [chefAverage_apply (by simp), hu]
    norm_num [chefOrder]
  · rw [chefAverage_apply (by simp)]
    norm_num [chefOrder, h01]

/-- **Obedience on every menu does not give a Bayes representation** (Strzalecki, p. 69): the
state-dependent choices of Example 5.25 satisfy Obedience on every menu, for one prior with full
support and one utility function, but there is no Bayes representation with an experiment that is
the same for all menus, for any prior, utility and space of messages. -/
theorem claim_5_1_menus : (∀ A : Finset (Fin 3), A.Nonempty →
      Obedience chefPrior chefUtility A fun s x => (chefSCF s).P A x) ∧
    ∀ (M : Type) (_ : MeasurableSpace M) (p : Measure (Fin 2)) (β : Kernel (Fin 2) M)
      (q : Kernel M (Fin 2)) (v : Fin 3 → Fin 2 → ℝ), ¬ BayesRep p β q v chefSCF := by
  constructor
  · intro A hA
    refine (obedience_iff_joint chefPrior_mem.1 _ fun s x _ => (chefSCF s).nonneg A x).2 ?_
    intro x hx y hy
    simp only [chefSCF_apply _ hx, Fin.sum_univ_two, chefPrior]
    by_cases hAu : A = Finset.univ
    · rw [hAu]
      fin_cases x <;> fin_cases y <;> norm_num [chefOrder, chefUtility]
    · have h3 : ∀ s, chefOrder s A = if 1 ∈ A then 1 else if 0 ∈ A then 0 else 2 := fun s =>
        ite_eq_right hAu
      simp only [h3]
      split_ifs with h5 h6 h7 h8 h9
      · rw [h6]
        fin_cases y <;> norm_num [chefUtility]
      · norm_num
      · rw [h8]
        fin_cases y
        · norm_num
        · exact absurd hy h5
        · norm_num [chefUtility]
      · norm_num
      · rw [h9]
        fin_cases y
        · exact absurd hy h7
        · exact absurd hy h5
        · norm_num
      · norm_num
  · intro M mM p β q v h
    have h1 := (regularity_iff _).1 (proposition_2_2 (h.hasRU 0))
    have h2 : (chefSCF 0).P Finset.univ 0 ≤ (chefSCF 0).P {0, 1} 0 := by
      apply h1 <;> decide
    have h01 : ({0, 1} : Finset (Fin 3)) ≠ Finset.univ := by decide
    rw [chefSCF_apply 0 (by simp), chefSCF_apply 0 (by simp)] at h2
    norm_num [chefOrder, h01] at h2

end Strzalecki.BayesianChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Safonov's theorem on menu-dependent information

Strzalecki, *Stochastic Choice Theory*, Section 5.4 (p. 80): the sufficiency part of Theorem 5.27.

* `theorem_5_27`: for a finite set `X`, `ρ` has a menu-dependent Bayes representation if and only if
  `≿*` is acyclic, and then there is a representation with a finite set of states.
* `theorem_5_27_positivity`: Positivity is sufficient, for every set `X`.
* The construction (`FairCoins.menuBayesRep`): the state is a profile of independent fair coins
  `z_x`, one for every alternative, and `v(x) = u(x) + c(x) z_x`. The message on the menu `A` is the
  recommended alternative; it comes with the frequency `ρ(x, A)` and is slightly good news about
  its own coin and slightly bad news about the coins of the other alternatives that are chosen. The
  weight `c(x)` is large, so that small news matters more than differences in `u`; if `x` is chosen
  for sure there is no news, and `u` decides.
-/

namespace Strzalecki.BayesianChoice

open MeasureTheory ProbabilityTheory RandomUtility

universe u

variable {X : Type u}

/-! ### Fair coins -/

/-- `z x`, `x ∈ X`, are pairwise uncorrelated random variables with values in `[-1, 1]`, mean zero
and variance one. -/
structure FairCoins {S : Type*} [MeasurableSpace S] (p : Measure S) (z : X → S → ℝ) : Prop where
  prob : IsProbabilityMeasure p
  measurable : ∀ x, Measurable (z x)
  abs_le : ∀ x s, |z x s| ≤ 1
  mean : ∀ x, ∫ s, z x s ∂p = 0
  square : ∀ x, ∫ s, z x s * z x s ∂p = 1
  uncorrelated : ∀ x y, x ≠ y → ∫ s, z x s * z y s ∂p = 0

/-- The values `1` and `-1` of a coin. -/
def coinValue (b : Bool) : ℝ := if b then 1 else -1

/-- Independent fair coins exist for every set `X`. The set of states is the set of subsets of `X`,
which is finite if `X` is finite. -/
theorem exists_fairCoins (X : Type u) : ∃ p : Measure (X → Bool),
    FairCoins p fun (x : X) (s : X → Bool) => coinValue (s x) := by
  have hw : (fun _ : Bool => (1 / 2 : ℝ)) ∈ beliefSet Bool :=
    ⟨fun _ => by norm_num, by norm_num⟩
  have h1 := isProbabilityMeasure_finiteLaw hw.1 hw.2
  let p : Measure (X → Bool) := Measure.infinitePi fun _ => finiteLaw fun _ : Bool => (1 / 2 : ℝ)
  have hz : ∀ x : X, Measurable fun s : X → Bool => coinValue (s x) := fun x =>
    (measurable_of_finite coinValue).comp (measurable_pi_apply x)
  have hlaw : ∀ (x : X) (f : Bool → ℝ), ∫ s, f (s x) ∂p = ∑ b, 1 / 2 * f b := by
    intro x f
    have h2 : p.map (fun s => s x) = finiteLaw fun _ : Bool => (1 / 2 : ℝ) :=
      Measure.infinitePi_map_eval _ x
    rw [← integral_finiteLaw hw, ← h2, integral_map (measurable_pi_apply x).aemeasurable
      (measurable_of_finite f).aestronglyMeasurable]
  have hmean : ∀ x : X, ∫ s, coinValue (s x) ∂p = 0 := by
    intro x
    rw [hlaw x coinValue]
    norm_num [coinValue]
  refine ⟨p, ⟨inferInstance, hz, fun x s => ?_, hmean, fun x => ?_, fun x y hxy => ?_⟩⟩
  · unfold coinValue
    split_ifs <;> norm_num
  · rw [hlaw x fun b => coinValue b * coinValue b]
    norm_num [coinValue]
  · have h2 : iIndepFun (fun (x : X) (s : X → Bool) => coinValue (s x)) p :=
      iIndepFun_infinitePi (X := fun _ => coinValue) fun _ => measurable_of_finite _
    have h3 := (h2.indepFun hxy).integral_mul_eq_mul_integral (hz x).aestronglyMeasurable
      (hz y).aestronglyMeasurable
    rw [hmean, zero_mul] at h3
    exact h3

/-! ### The message probabilities -/

open Classical in
/-- The probability of the recommendation `x` in the state `s`, on the menu `A`. -/
noncomputable def signalWeight {S : Type*} (ρ : SCF X) (z : X → S → ℝ) (e : ℝ) (A : Finset X)
    (x : X) (s : S) : ℝ :=
  if 0 < ρ.P A x then
    ρ.P A x + e * (z x s - ρ.P A x * ∑ y ∈ A with 0 < ρ.P A y, z y s) else 0

variable {S : Type*} [MeasurableSpace S] {p : Measure S} {z : X → S → ℝ} {ρ : SCF X} {e : ℝ}
  {A : Finset X}

theorem FairCoins.integrable (h : FairCoins p z) (x : X) : Integrable (z x) p := by
  have := h.prob
  exact Integrable.of_bound (h.measurable x).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun s => h.abs_le x s)

theorem FairCoins.integrable_mul (h : FairCoins p z) (x y : X) :
    Integrable (fun s => z x s * z y s) p :=
  (h.integrable y).bdd_mul (h.measurable x).aestronglyMeasurable (c := 1)
    (Filter.Eventually.of_forall fun s => h.abs_le x s)

omit [MeasurableSpace S] in
theorem signalWeight_nonneg (hz : ∀ x s, |z x s| ≤ 1) (he : 0 ≤ e)
    (hA : ∀ x ∈ A, 0 < ρ.P A x → e * (1 + A.card) ≤ ρ.P A x) {x : X} (hx : x ∈ A) (s : S) :
    0 ≤ signalWeight ρ z e A x s := by
  classical
  rw [signalWeight]
  split_ifs with h
  · have h1 : |∑ y ∈ A with 0 < ρ.P A y, z y s| ≤ A.card := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ 1 fun y _ => hz y s).trans ?_
      rw [nsmul_eq_mul, mul_one]
      exact_mod_cast Finset.card_filter_le _ _
    have h2 : |ρ.P A x * ∑ y ∈ A with 0 < ρ.P A y, z y s| ≤ A.card := by
      rw [abs_mul, abs_of_pos h]
      exact (mul_le_of_le_one_left (abs_nonneg _) (ρ.le_one A x)).trans h1
    have h3 : -(1 + A.card : ℝ) ≤ z x s - ρ.P A x * ∑ y ∈ A with 0 < ρ.P A y, z y s := by
      have h4 := (abs_le.1 (hz x s)).1
      have h5 := (abs_le.1 h2).2
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 he
    have h5 := hA x hx h
    linarith
  · exact le_rfl

omit [MeasurableSpace S] in
theorem sum_signalWeight (hA : A.Nonempty) (s : S) : ∑ x ∈ A, signalWeight ρ z e A x s = 1 := by
  classical
  simp only [signalWeight]
  have h1 : ∑ x ∈ A with 0 < ρ.P A x, ρ.P A x = 1 := by
    rw [← ρ.sum_eq_one A hA]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hn => ?_
    exact le_antisymm (not_lt.1 fun h => hn (Finset.mem_filter.2 ⟨hx, h⟩)) (ρ.nonneg A x)
  rw [← Finset.sum_filter, Finset.sum_add_distrib, h1, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_mul, h1]
  ring

theorem FairCoins.measurable_signalWeight (h : FairCoins p z) (x : X) :
    Measurable (signalWeight ρ z e A x) := by
  classical
  unfold signalWeight
  by_cases hx : 0 < ρ.P A x
  · simp only [hx, ↓reduceIte]
    exact measurable_const.add (((h.measurable x).sub
      ((Finset.measurable_fun_sum _ fun y _ => h.measurable y).const_mul _)).const_mul _)
  · simp only [hx, ↓reduceIte]
    exact measurable_const

/-- The recommendation `x` comes with the probability `ρ(x, A)`. -/
theorem FairCoins.integral_signalWeight (h : FairCoins p z) (x : X) :
    ∫ s, signalWeight ρ z e A x s ∂p = ρ.P A x := by
  classical
  have := h.prob
  by_cases hx : 0 < ρ.P A x
  · simp only [signalWeight, hx, ↓reduceIte]
    have h1 : Integrable (fun s => ρ.P A x * ∑ y ∈ A with 0 < ρ.P A y, z y s) p :=
      (integrable_finsetSum _ fun y _ => h.integrable y).const_mul _
    have h2 : Integrable (fun s => z x s - ρ.P A x * ∑ y ∈ A with 0 < ρ.P A y, z y s) p :=
      (h.integrable x).sub h1
    rw [integral_add (integrable_const _) (h2.const_mul _), integral_const,
      integral_const_mul, integral_sub (h.integrable x) h1, integral_const_mul,
      integral_finsetSum _ fun y _ => h.integrable y, h.mean]
    simp [h.mean]
  · simp only [signalWeight, hx, ↓reduceIte, integral_zero]
    exact le_antisymm (ρ.nonneg A x) (not_lt.1 hx)

open Classical in
/-- The news in the recommendation `x` about the coin of `y`. -/
theorem FairCoins.integral_signalWeight_mul (h : FairCoins p z) {x y : X} (hx : 0 < ρ.P A x)
    (hy : y ∈ A) : ∫ s, signalWeight ρ z e A x s * z y s ∂p =
      e * ((if x = y then 1 else 0) - ρ.P A x * if 0 < ρ.P A y then 1 else 0) := by
  have h0 : ∀ a b, ∫ s, z a s * z b s ∂p = if a = b then 1 else 0 := by
    intro a b
    split_ifs with hab
    · rw [hab, h.square]
    · exact h.uncorrelated a b hab
  have h1 : ∀ s, signalWeight ρ z e A x s * z y s = ρ.P A x * z y s +
      e * (z x s * z y s - ρ.P A x * ∑ t ∈ A with 0 < ρ.P A t, z t s * z y s) := by
    intro s
    rw [signalWeight, ite_eq_left hx, ← Finset.sum_mul]
    ring
  have h2 : Integrable (fun s => ρ.P A x * ∑ t ∈ A with 0 < ρ.P A t, z t s * z y s) p :=
    (integrable_finsetSum _ fun t _ => h.integrable_mul t y).const_mul _
  have h3 : Integrable (fun s => z x s * z y s -
      ρ.P A x * ∑ t ∈ A with 0 < ρ.P A t, z t s * z y s) p := (h.integrable_mul x y).sub h2
  simp only [h1]
  rw [integral_add ((h.integrable y).const_mul _) (h3.const_mul _),
    integral_const_mul, integral_const_mul, integral_sub (h.integrable_mul x y) h2,
    integral_const_mul, integral_finsetSum _ fun t _ => h.integrable_mul t y, h.mean, h0]
  simp only [h0]
  rw [Finset.sum_ite_eq' (Finset.filter _ A), mul_zero, zero_add]
  simp only [Finset.mem_filter, hy, true_and]

/-! ### The representation -/

/-- **The construction for Theorem 5.27**. Let `z` be fair coins, `c > 0` and `e A > 0` small enough
for the probabilities of `A`. If `u(y) < u(x) + c(x) e(A) (1 / ρ(x, A) - 1)` whenever `x` is chosen
from `A` with positive probability and `y ≠ x` is in `A`, then `ρ` has a menu-dependent Bayes
representation with the utility `u(x) + c(x) z_x`. -/
theorem FairCoins.menuBayesRep (h : FairCoins p z) {u c : X → ℝ} {e : Finset X → ℝ}
    (hc : ∀ x, 0 < c x) (he : ∀ A, 0 < e A)
    (hA : ∀ A, ∀ x ∈ A, 0 < ρ.P A x → e A * (1 + A.card) ≤ ρ.P A x)
    (hu : ∀ A, ∀ x ∈ A, ∀ y ∈ A, y ≠ x → 0 < ρ.P A x →
      u y < u x + c x * (e A * (1 / ρ.P A x - 1))) :
    MenuBayesRep p (fun x s => u x + c x * z x s) ρ := by
  classical
  have := h.prob
  have hvi : ∀ x, Integrable (fun s => u x + c x * z x s) p := fun x =>
    (integrable_const _).add ((h.integrable x).const_mul _)
  refine ⟨h.prob, fun x => measurable_const.add ((h.measurable x).const_mul _), hvi,
    fun A hne => ?_⟩
  let _ : MeasurableSpace A := ⊤
  have : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  let r : A → S → ℝ := fun m s => signalWeight ρ z (e A) A m s
  have hr0 : ∀ m s, 0 ≤ r m s := fun m s => signalWeight_nonneg h.abs_le (he A).le (hA A) m.2 s
  have hr1 : ∀ s, ∑ m, r m s = 1 := fun s => by
    rw [← sum_signalWeight (ρ := ρ) (z := z) (e := e A) hne s]
    exact Finset.sum_coe_sort A fun x => signalWeight ρ z (e A) A x s
  have hrm : ∀ m, Measurable (r m) := fun m => h.measurable_signalWeight (m : X)
  have hrle : ∀ m s, r m s ≤ 1 := fun m s => by
    rw [← hr1 s]
    exact Finset.single_le_sum (fun m _ => hr0 m s) (Finset.mem_univ m)
  have hri : ∀ m, Integrable (r m) p := fun m =>
    Integrable.of_bound (hrm m).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hr0 m s)]
      exact hrle m s)
  let b : S → A → ENNReal := fun s m => ENNReal.ofReal (r m s)
  have hbm : ∀ m, Measurable fun s => b s m := fun m => (hrm m).ennreal_ofReal
  have hb : Measurable (Function.uncurry b) := measurable_from_prod_countable_left hbm
  -- the experiment
  let β : Kernel S A := Kernel.withDensity (Kernel.const S Measure.count) b
  have hβ : ∀ s, β s = Measure.count.withDensity (b s) := fun s => by
    rw [Kernel.withDensity_apply _ hb, Kernel.const_apply]
  have hβm : ∀ s m, β s {m} = b s m := fun s m => by
    rw [hβ, withDensity_apply _ (measurableSet_singleton m), Measure.restrict_singleton,
      Measure.count_singleton, one_smul, lintegral_dirac]
  have hβM : IsMarkovKernel β := ⟨fun s => ⟨by
    rw [hβ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
      tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun m _ => hr0 m s, hr1, ENNReal.ofReal_one]⟩⟩
  have hlin : ∀ m : A, ∫⁻ s, b s m ∂p = ENNReal.ofReal (ρ.P A m) := fun m => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hri m)
      (Filter.Eventually.of_forall fun s => hr0 m s)]
    exact congrArg _ (h.integral_signalWeight (m : X))
  -- the posterior
  let q : Kernel A S := ⟨fun m => if 0 < ρ.P A m then
    (ENNReal.ofReal (ρ.P A m))⁻¹ • p.withDensity (fun s => b s m) else p, measurable_from_top⟩
  have hqpos : ∀ m : A, 0 < ρ.P A m → q m = (ENNReal.ofReal (ρ.P A m))⁻¹ •
      p.withDensity fun s => b s m := fun m hm => ite_eq_left hm
  have hqM : IsMarkovKernel q := by
    refine ⟨fun m => ?_⟩
    by_cases hm : 0 < ρ.P A m
    · refine ⟨?_⟩
      rw [hqpos m hm, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ, hlin, smul_eq_mul]
      exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hm).ne' ENNReal.ofReal_ne_top
    · have h1 : q m = p := ite_eq_right hm
      rw [h1]
      exact h.prob
  have hpost : IsPosterior p β q := by
    refine isPosterior_of_density hb hβ fun m h0 _ => ?_
    rw [hlin] at h0 ⊢
    exact hqpos m (ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 h0))
  -- the law of the recommendation
  have hlaw : β ∘ₘ p = finiteLaw fun m : A => ρ.P A m := by
    refine Measure.ext_of_singleton fun m => ?_
    have := isProbabilityMeasure_finiteLaw (p := fun m : A => ρ.P A m)
      (fun m => ρ.nonneg A m) (by
        rw [← ρ.sum_eq_one A hne]
        exact Finset.sum_coe_sort A fun x => ρ.P A x)
    rw [Measure.bind_apply (measurableSet_singleton m) β.aemeasurable, lintegral_congr fun s =>
      hβm s m, hlin, ← finiteLaw_real_singleton (fun m : A => ρ.nonneg A m) m, ofReal_measureReal]
  -- posterior expected utilities
  have hE : ∀ m : A, 0 < ρ.P A m → ∀ y ∈ A, ∫ s, u y + c y * z y s ∂q m = u y + c y * (e A *
      ((if (m : X) = y then 1 / ρ.P A m else 0) - if 0 < ρ.P A y then 1 else 0)) := by
    intro m hm y hy
    have h1 : Integrable (fun s => r m s * z y s) p :=
      (h.integrable y).bdd_mul (hrm m).aestronglyMeasurable (c := 1)
        (Filter.Eventually.of_forall fun s => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hr0 m s)]
          exact hrle m s)
    have h2 : ∀ s, (b s m).toReal • (u y + c y * z y s) = u y * r m s + c y * (r m s * z y s) := by
      intro s
      rw [ENNReal.toReal_ofReal (hr0 m s), smul_eq_mul]
      ring
    rw [hqpos m hm, integral_smul_measure, integral_withDensity_eq_integral_toReal_smul (hbm m)
      (Filter.Eventually.of_forall fun s => ENNReal.ofReal_lt_top)]
    simp only [h2]
    rw [integral_add ((hri m).const_mul _) (h1.const_mul _), integral_const_mul,
      integral_const_mul]
    have h3 : ∫ s, r m s ∂p = ρ.P A m := h.integral_signalWeight (m : X)
    have h4 : ∫ s, r m s * z y s ∂p = e A * ((if (m : X) = y then 1 else 0) -
        ρ.P A m * if 0 < ρ.P A y then 1 else 0) := h.integral_signalWeight_mul hm hy
    rw [h3, h4, ENNReal.toReal_inv, ENNReal.toReal_ofReal hm.le, smul_eq_mul]
    have h5 : ρ.P A m ≠ 0 := hm.ne'
    split_ifs <;> field_simp <;> ring
  -- after the recommendation `m` only `m` is optimal
  have hopt : ∀ m : A, 0 < ρ.P A m → ∀ x ∈ A, (∀ y ∈ A, ∫ s, u y + c y * z y s ∂q m ≤
      ∫ s, u x + c x * z x s ∂q m) ↔ (m : X) = x := by
    intro m hm x hx
    have h1 : ∀ y ∈ A, y ≠ m → ∫ s, u y + c y * z y s ∂q m < ∫ s, u m + c m * z m s ∂q m := by
      intro y hy hne'
      have h2 := hu A m m.2 y hy hne' hm
      rw [hE m hm y hy, hE m hm m m.2, ite_eq_right (Ne.symm hne'), ite_eq_left rfl,
        ite_eq_left hm]
      refine lt_of_le_of_lt ?_ h2
      have h3 : 0 ≤ c y * (e A * if 0 < ρ.P A y then (1 : ℝ) else 0) :=
        mul_nonneg (hc y).le (mul_nonneg (he A).le (by split_ifs <;> norm_num))
      rw [zero_sub, mul_neg, mul_neg]
      linarith
    constructor
    · intro h2
      by_contra hn
      exact absurd (h2 m m.2) (not_le.2 (h1 x hx (Ne.symm hn)))
    · rintro rfl y hy
      by_cases hym : y = m
      · rw [hym]
      · exact (h1 y hy hym).le
  refine ⟨A, ⊤, β, q, hβM, hqM, hpost, fun x hx => ?_⟩
  rw [integral_kernel_real p β trivial, hlaw, finiteLaw_real fun m : A => ρ.nonneg A m,
    Finset.sum_filter]
  rw [Finset.sum_eq_single (⟨x, hx⟩ : A)]
  · by_cases hx0 : 0 < ρ.P A x
    · exact (ite_eq_left ((hopt ⟨x, hx⟩ hx0 x hx).2 rfl)).symm
    · have h1 : ρ.P A x = 0 := le_antisymm (not_lt.1 hx0) (ρ.nonneg A x)
      simp [h1]
  · intro m _ hmx
    by_cases hm : 0 < ρ.P A m
    · exact ite_eq_right fun h1 => hmx (Subtype.ext ((hopt m hm x hx).1 h1))
    · have h1 : ρ.P A m = 0 := le_antisymm (not_lt.1 hm) (ρ.nonneg A m)
      simp [h1]
  · exact fun hn => absurd (Finset.mem_univ _) hn

/-- Small enough numbers `e(A)` exist. -/
theorem exists_small (ρ : SCF X) : ∃ e : Finset X → ℝ, (∀ A, 0 < e A) ∧
    ∀ A, ∀ x ∈ A, 0 < ρ.P A x → e A * (1 + A.card) ≤ ρ.P A x := by
  classical
  have h : ∀ A : Finset X, ∃ d : ℝ, 0 < d ∧ ∀ x ∈ A, 0 < ρ.P A x → d * (1 + A.card) ≤ ρ.P A x := by
    intro A
    have hpos : (0 : ℝ) < 1 + A.card := by positivity
    rcases (A.filter fun x => 0 < ρ.P A x).eq_empty_or_nonempty with h0 | h0
    · refine ⟨1, one_pos, fun x hx h => ?_⟩
      exact absurd (Finset.mem_filter.2 ⟨hx, h⟩) (h0 ▸ Finset.notMem_empty x)
    · obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image _ (ρ.P A) h0
      refine ⟨ρ.P A x₀ / (1 + A.card), div_pos (Finset.mem_filter.1 hx₀).2 hpos, fun x hx h => ?_⟩
      rw [div_mul_cancel₀ _ hpos.ne']
      exact hmin x (Finset.mem_filter.2 ⟨hx, h⟩)
  choose e he using h
  exact ⟨e, fun A => (he A).1, fun A => (he A).2⟩

/-- If `x` is chosen from `A` for sure, then nothing else is chosen; otherwise `ρ(x, A) < 1`. -/
theorem sureOver_or_lt (ρ : SCF X) {A : Finset X} {x y : X} (hy : y ∈ A) (hne : y ≠ x) :
    SureOver ρ x y ∨ ρ.P A x < 1 := by
  rcases (ρ.le_one A x).eq_or_lt with h | h
  · exact Or.inl ⟨Ne.symm hne, A, hy, h⟩
  · exact Or.inr h

/-- **Theorem 5.27, Positivity** (Safonov; Strzalecki, p. 80): if `ρ` satisfies Positivity, then it
has a menu-dependent Bayes representation. The set `X` is arbitrary. -/
theorem theorem_5_27_positivity {ρ : SCF X} (h : Positivity ρ) : HasMenuBayesRep ρ := by
  obtain ⟨p, hp⟩ := exists_fairCoins X
  obtain ⟨e, he, hA⟩ := exists_small ρ
  refine ⟨X → Bool, inferInstance, p, _, hp.menuBayesRep (u := fun _ => 0) (c := fun _ => 1)
    (fun _ => one_pos) he hA fun A x hx y hy hne hpos => ?_⟩
  have h1 : ρ.P A x < 1 := by
    have h2 : ρ.P A x + ρ.P A y ≤ ∑ t ∈ A, ρ.P A t := by
      classical
      rw [← Finset.sum_pair (Ne.symm hne)]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy)) fun t _ _ => ρ.nonneg A t
    rw [ρ.sum_eq_one A ⟨x, hx⟩] at h2
    linarith [h A y hy]
  rw [zero_add, one_mul]
  exact mul_pos (he A) (sub_pos.2 (one_lt_one_div hpos h1))

/-- **Theorem 5.27, sufficiency for a finite set `X`** (Safonov; Strzalecki, p. 80): if `≿*` is
acyclic, then there is a menu-dependent Bayes representation with a finite set of states. -/
theorem theorem_5_27_sufficiency [Finite X] {ρ : SCF X}
    (h : CE.Foundations.AcyclicRel (SureOver ρ)) :
    ∃ (S : Type u) (_ : Finite S) (_ : MeasurableSpace S) (_ : MeasurableSingletonClass S)
      (p : Measure S) (v : X → S → ℝ), MenuBayesRep p v ρ := by
  classical
  have := Fintype.ofFinite X
  obtain ⟨p, hp⟩ := exists_fairCoins X
  obtain ⟨e, he, hA⟩ := exists_small ρ
  obtain ⟨u, -, hu⟩ := (CE.Foundations.acyclicPair_iff_exists_utility
    (R := SureOver ρ) (P := SureOver ρ) fun _ _ h => h).1 h
  -- one constant that is large enough for all menus and pairs of alternatives
  let g : Finset X × X → ℝ := fun a => e a.1 * (1 / ρ.P a.1 a.2 - 1)
  let C : ℝ := 1 + ∑ a : (Finset X × X) × X, |(u a.2 - u a.1.2) / g a.1|
  have hC : ∀ a : (Finset X × X) × X, (u a.2 - u a.1.2) / g a.1 < C := by
    intro a
    have h1 := Finset.single_le_sum (f := fun a : (Finset X × X) × X =>
      |(u a.2 - u a.1.2) / g a.1|) (fun a _ => abs_nonneg _) (Finset.mem_univ a)
    have h2 := le_abs_self ((u a.2 - u a.1.2) / g a.1)
    dsimp only [C]
    linarith
  have hC0 : 0 < C := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun a _ => abs_nonneg _)
  refine ⟨X → Bool, inferInstance, inferInstance, inferInstance, p, _,
    hp.menuBayesRep (u := u) (c := fun _ => C) (fun _ => hC0) he hA
      fun A x hx y hy hne hpos => ?_⟩
  rcases sureOver_or_lt ρ hy hne with h1 | h1
  · refine lt_of_lt_of_le (hu x y h1) (le_add_of_nonneg_right ?_)
    exact mul_nonneg hC0.le (mul_nonneg (he A).le
      (sub_nonneg.2 (one_le_one_div hpos (ρ.le_one A x))))
  · have h2 : 0 < e A * (1 / ρ.P A x - 1) := mul_pos (he A) (sub_pos.2 (one_lt_one_div hpos h1))
    have h3 := (div_lt_iff₀ h2).1 (hC ((A, x), y))
    linarith

/-- **Theorem 5.27** (Safonov 2017; Strzalecki, p. 80), for a finite set `X`: `ρ` has a
menu-dependent Bayes representation if and only if `≿*` is acyclic. -/
theorem theorem_5_27 [Finite X] (ρ : SCF X) :
    HasMenuBayesRep ρ ↔ CE.Foundations.AcyclicRel (SureOver ρ) := by
  constructor
  · rintro ⟨S, mS, p, v, h⟩
    exact theorem_5_27_necessity h
  · intro h
    obtain ⟨S, -, mS, -, p, v, h1⟩ := theorem_5_27_sufficiency h
    exact ⟨S, mS, p, v, h1⟩

end Strzalecki.BayesianChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Safonov's theorem fails for infinitely many alternatives

Strzalecki, *Stochastic Choice Theory*, Section 5.4 (p. 80), Theorem 5.27. The theorem is true for a
finite set `X` and, under Positivity, for every set `X`. Without these assumptions acyclicity of
`≿*` is not sufficient, already for the countable set `X = ℕ` (`theorem_5_27_printed_false`).

In the example `0` is chosen for sure from `{0, 1}`, so that the expected utility of `0` under the
prior is higher. From `{0, 1, n}` the alternative `1` is chosen with probability `1 - 1 / (n + 1)`.
So a Bayesian agent considers `1` at least as good as `0` except on an event whose probability goes
to zero, and by integrability of the utilities `1` is then at least as good ex ante.
-/

namespace Strzalecki.BayesianChoice

open MeasureTheory ProbabilityTheory RandomUtility

universe u

/-- If `y` is chosen from a menu with `x`, then `x` can only be better on the event that `y` is not
chosen: for the conditional probability `f` of this event given the state,
`E_p (v(x) - v(y)) ≤ E_p f (v(x) - v(y))`. -/
theorem MenuBayesRep.exists_bound {X : Type u} {S : Type*} [MeasurableSpace S] {p : Measure S}
    {v : X → S → ℝ} {ρ : SCF X} (h : MenuBayesRep p v ρ) {A : Finset X} {x y : X} (hx : x ∈ A)
    (hy : y ∈ A) : ∃ f : S → ℝ, Measurable f ∧ (∀ s, 0 ≤ f s) ∧ (∀ s, f s ≤ 1) ∧
      ∫ s, f s ∂p = 1 - ρ.P A y ∧
        ∫ s, v x s - v y s ∂p ≤ ∫ s, f s * (v x s - v y s) ∂p := by
  have := h.prior
  obtain ⟨M, mM, β, q, hβ, hq, hpost, hc⟩ := h.choice A ⟨y, hy⟩
  set E : Set M := {m | ∀ z ∈ A, ∫ s', v z s' ∂q m ≤ ∫ s', v y s' ∂q m} with hE
  have mE : MeasurableSet E := measurableSet_optimal h.measurable q A y
  have hm : Measurable fun s => (β s).real E := (β.measurable_coe mE).ennreal_toReal
  have hb : ∀ s, ‖(β s).real E‖ ≤ 1 := fun s => by
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hi : Integrable (fun s => (β s).real E) p :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall hb)
  have hD : Integrable (fun s => v x s - v y s) p := (h.integrable x).sub (h.integrable y)
  have hD' : Integrable (fun s => (β s).real E * (v x s - v y s)) p :=
    hD.bdd_mul hm.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  -- on the event that `y` is optimal, `x` is not better
  have key : ∫ s, (β s).real E * (v x s - v y s) ∂p ≤ 0 := by
    have h1 : Integrable (Function.uncurry fun s m => E.indicator 1 m * (v x s - v y s))
        (p ⊗ₘ β) :=
      (integrable_uncurry_fst (β := β) hD).bdd_mul
        ((measurable_one.indicator mE).comp measurable_snd).aestronglyMeasurable (c := 1)
        (Filter.Eventually.of_forall fun z => by
          by_cases hz : z.2 ∈ E
          · simp [hz]
          · simp [hz])
    have h2 := hpost.integral_eq h1
    simp only [integral_mul_const, integral_const_mul, integral_indicator_one mE] at h2
    rw [h2]
    refine integral_nonpos_of_ae ?_
    filter_upwards [hpost.ae_integrable (h.integrable x), hpost.ae_integrable (h.integrable y)]
      with m ix iy
    by_cases hmE : m ∈ E
    · rw [Set.indicator_of_mem hmE, integral_sub ix iy]
      simpa using hmE x hx
    · simp [hmE]
  refine ⟨fun s => 1 - (β s).real E, measurable_const.sub hm, fun s =>
    sub_nonneg.2 measureReal_le_one, fun s => sub_le_self _ measureReal_nonneg, ?_, ?_⟩
  · rw [integral_sub (integrable_const _) hi, ← hc y hy]
    simp
  · have h1 : ∀ s, (1 - (β s).real E) * (v x s - v y s) =
        (v x s - v y s) - (β s).real E * (v x s - v y s) := fun s => by ring
    simp only [h1]
    rw [integral_sub hD hD']
    linarith

/-- An integrable function `D` has `∫ f D` small if `0 ≤ f ≤ 1` has a small integral. -/
theorem exists_small_integral {S : Type*} [MeasurableSpace S] {p : Measure S}
    [IsProbabilityMeasure p] {D : S → ℝ} (hD : Integrable D p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ f : S → ℝ, Measurable f → (∀ s, 0 ≤ f s) → (∀ s, f s ≤ 1) →
      ∫ s, f s * D s ∂p ≤ K * ∫ s, f s ∂p + δ := by
  have hint : ∀ K : ℕ, Integrable (fun s => max (|D s| - K) 0) p := fun K =>
    ((hD.abs.sub (integrable_const _)).sup (integrable_const 0))
  have hlim : Filter.Tendsto (fun K : ℕ => ∫ s, max (|D s| - K) 0 ∂p) Filter.atTop
      (nhds (∫ _, (0 : ℝ) ∂p)) := by
    refine tendsto_integral_of_dominated_convergence (fun s => |D s|)
      (fun K => (hint K).aestronglyMeasurable) hD.abs
      (fun K => Filter.Eventually.of_forall fun s => ?_)
      (Filter.Eventually.of_forall fun s => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (sub_le_self _ (Nat.cast_nonneg K)) (abs_nonneg _)
    · obtain ⟨N, hN⟩ := exists_nat_ge |D s|
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N] with K hK
      have h1 : (N : ℝ) ≤ K := Nat.cast_le.2 hK
      exact (max_eq_right (by linarith)).symm
  rw [integral_zero] at hlim
  obtain ⟨K, hK⟩ := (hlim.eventually_lt_const hδ).exists
  refine ⟨K, fun f hf h0 h1 => ?_⟩
  have hfi : Integrable f p := Integrable.of_bound hf.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 s)]
      exact h1 s)
  have hfD : Integrable (fun s => f s * D s) p :=
    hD.bdd_mul hf.aestronglyMeasurable (c := 1) (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 s)]
      exact h1 s)
  have h2 : ∀ s, f s * D s ≤ K * f s + max (|D s| - K) 0 := by
    intro s
    have h3 := le_abs_self (D s)
    have h4 := le_max_left (|D s| - K) 0
    have h5 := le_max_right (|D s| - K) 0
    have h6 := mul_le_mul_of_nonneg_left (show D s ≤ K + max (|D s| - K) 0 by linarith) (h0 s)
    have h7 := mul_le_mul_of_nonneg_right (h1 s) h5
    linarith
  calc ∫ s, f s * D s ∂p ≤ ∫ s, K * f s + max (|D s| - K) 0 ∂p :=
        integral_mono hfD ((hfi.const_mul _).add (hint K)) h2
    _ = K * ∫ s, f s ∂p + ∫ s, max (|D s| - K) 0 ∂p := by
        rw [integral_add (hfi.const_mul _) (hint K), integral_const_mul]
    _ ≤ _ := by linarith

/-! ### The example -/

open Classical in
/-- The choice probabilities of the example: from a menu with `0` and `1`, `0` is chosen with
probability one over the sum of the elements of the menu, and otherwise `1`. From the other
menus the choice is uniform. -/
noncomputable def slowSCF : SCF ℕ :=
  SCF.mk' (fun A x => if 0 ∈ A ∧ 1 ∈ A then
      (if x = 0 then (1 / ((∑ y ∈ A, y : ℕ) : ℝ)) else
        if x = 1 then 1 - 1 / ((∑ y ∈ A, y : ℕ) : ℝ) else 0)
      else 1 / (A.card : ℝ))
    (fun A x _ => by
      split_ifs with h
      · positivity
      · have h1 : 1 ≤ ∑ y ∈ A, y := Finset.single_le_sum (f := fun y => y)
          (fun y _ => Nat.zero_le y) h.2
        exact sub_nonneg.2 ((div_le_one (by positivity)).2 (by exact_mod_cast h1))
      · exact le_rfl
      · positivity)
    fun A hA => by
      by_cases h : 0 ∈ A ∧ 1 ∈ A
      · simp only [h, and_self, ↓reduceIte]
        rw [← Finset.sum_subset (s₁ := {0, 1})
          (Finset.insert_subset h.1 (Finset.singleton_subset_iff.2 h.2)) fun x _ hx => ?_]
        · rw [Finset.sum_pair zero_ne_one]
          simp
        · have h0 : x ≠ 0 := fun h => hx (by simp [h])
          have h1 : x ≠ 1 := fun h => hx (by simp [h])
          simp [h0, h1]
      · simp only [h, ↓reduceIte, Finset.sum_const, nsmul_eq_mul]
        exact mul_one_div_cancel (Nat.cast_ne_zero.2 hA.card_pos.ne')

theorem slowSCF_zero {A : Finset ℕ} (h0 : 0 ∈ A) (h1 : 1 ∈ A) :
    slowSCF.P A 0 = 1 / ((∑ y ∈ A, y : ℕ) : ℝ) := by
  rw [slowSCF, SCF.mk'_apply h0, ite_eq_left ⟨h0, h1⟩, ite_eq_left rfl]

theorem slowSCF_one {A : Finset ℕ} (h0 : 0 ∈ A) (h1 : 1 ∈ A) :
    slowSCF.P A 1 = 1 - 1 / ((∑ y ∈ A, y : ℕ) : ℝ) := by
  rw [slowSCF, SCF.mk'_apply h1, ite_eq_left ⟨h0, h1⟩, ite_eq_right one_ne_zero, ite_eq_left rfl]

/-- In the example the only sure choice between different alternatives is `0` over `1`. -/
theorem sureOver_slowSCF {x y : ℕ} (h : SureOver slowSCF x y) : x = 0 ∧ y = 1 := by
  obtain ⟨hne, A, hy, h1⟩ := h
  have hx : x ∈ A := by
    by_contra hn
    rw [slowSCF.eq_zero A x hn] at h1
    exact zero_ne_one h1
  by_cases h : 0 ∈ A ∧ 1 ∈ A
  · have hle : ∀ z ∈ A, z ≠ 1 → 1 + z ≤ ∑ y ∈ A, y := by
      intro z hz hz1
      rw [← Finset.sum_pair (f := fun y => y) (Ne.symm hz1)]
      exact Finset.sum_le_sum_of_subset
        (Finset.insert_subset h.2 (Finset.singleton_subset_iff.2 hz))
    have hS : 1 ≤ ∑ y ∈ A, y := hle 0 h.1 zero_ne_one
    have hS' : (0 : ℝ) < ((∑ y ∈ A, y : ℕ) : ℝ) := by exact_mod_cast hS
    rcases eq_or_ne x 0 with rfl | hx0
    · refine ⟨rfl, ?_⟩
      by_contra hy1
      rw [slowSCF_zero h.1 h.2, div_eq_one_iff_eq hS'.ne'] at h1
      have h2 : 1 = ∑ y ∈ A, y := by exact_mod_cast h1
      have h3 := hle y hy hy1
      omega
    · exfalso
      rcases eq_or_ne x 1 with rfl | hx1
      · rw [slowSCF_one h.1 h.2] at h1
        have h2 := one_div_pos.2 hS'
        linarith
      · rw [slowSCF, SCF.mk'_apply hx, ite_eq_left h, ite_eq_right hx0, ite_eq_right hx1] at h1
        exact zero_ne_one h1
  · exfalso
    rw [slowSCF, SCF.mk'_apply hx, ite_eq_right h] at h1
    have h2 : (A.card : ℝ) = 1 := by
      have h3 : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨x, hx⟩).ne'
      exact ((div_eq_one_iff_eq h3).1 h1).symm
    exact hne (Finset.card_le_one.1 (by exact_mod_cast h2.le) x hx y hy)

/-- **Theorem 5.27 is false for infinite sets of alternatives** (Strzalecki, p. 80): for `X = ℕ`
there is a stochastic choice function with an acyclic relation `≿*`, in fact only `0 ≿* 1` holds
between different alternatives, that has no menu-dependent Bayes representation, for any space of
states, prior and utility function. -/
theorem theorem_5_27_printed_false : CE.Foundations.AcyclicRel (SureOver slowSCF) ∧
    (∀ x y, SureOver slowSCF x y ↔ x = 0 ∧ y = 1) ∧
      ∀ (S : Type u) (_ : MeasurableSpace S) (p : Measure S) (v : ℕ → S → ℝ),
        ¬ MenuBayesRep p v slowSCF := by
  have h01 : SureOver slowSCF 0 1 := by
    refine ⟨zero_ne_one, {0, 1}, by simp, ?_⟩
    rw [slowSCF_zero (by simp) (by simp)]
    simp
  refine ⟨fun x y hxy hyx => ?_, fun x y => ⟨sureOver_slowSCF, ?_⟩, fun S mS p v h => ?_⟩
  · obtain ⟨rfl, rfl⟩ := sureOver_slowSCF hyx
    rcases Relation.ReflTransGen.cases_tail hxy with h | ⟨z, -, h⟩
    · exact zero_ne_one h
    · exact zero_ne_one (sureOver_slowSCF h).2
  · rintro ⟨rfl, rfl⟩
    exact h01
  · have := h.prior
    have hD : Integrable (fun s => v 0 s - v 1 s) p := (h.integrable 0).sub (h.integrable 1)
    have hpos : 0 < ∫ s, v 0 s - v 1 s ∂p := by
      rw [integral_sub (h.integrable 0) (h.integrable 1)]
      exact sub_pos.2 (h.integral_lt h01)
    set d := ∫ s, v 0 s - v 1 s ∂p with hd
    obtain ⟨K, hK⟩ := exists_small_integral hD (half_pos hpos)
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * K / d)
    obtain ⟨f, hf, h0, h1, h2, h3⟩ := h.exists_bound (A := {0, 1, n + 2}) (x := 0) (y := 1)
      (by simp) (by simp)
    have h4 := hK f hf h0 h1
    have h5 : ∑ y ∈ ({0, 1, n + 2} : Finset ℕ), y = n + 3 := by
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
      omega
    rw [h2, slowSCF_one (by simp) (by simp), h5, sub_sub_cancel] at h4
    have h6 : (K : ℝ) * (1 / ((n + 3 : ℕ) : ℝ)) < d / 2 := by
      rw [div_lt_iff₀ hpos] at hn
      rw [mul_one_div, div_lt_iff₀ (by positivity)]
      push_cast
      nlinarith
    linarith

end Strzalecki.BayesianChoice

set_option linter.style.longLine false
#print axioms Strzalecki.BayesianChoice.beliefSet
#print axioms Strzalecki.BayesianChoice.convex_beliefSet
#print axioms Strzalecki.BayesianChoice.beliefSet_le_one
#print axioms Strzalecki.BayesianChoice.certainty
#print axioms Strzalecki.BayesianChoice.certainty_mem
#print axioms Strzalecki.BayesianChoice.uniform_mem
#print axioms Strzalecki.BayesianChoice.IsExperiment
#print axioms Strzalecki.BayesianChoice.messageProb
#print axioms Strzalecki.BayesianChoice.posterior
#print axioms Strzalecki.BayesianChoice.equation_5_1
#print axioms Strzalecki.BayesianChoice.posterior_of_eq_zero
#print axioms Strzalecki.BayesianChoice.messageProb_nonneg
#print axioms Strzalecki.BayesianChoice.sum_messageProb
#print axioms Strzalecki.BayesianChoice.messageProb_mul_posterior
#print axioms Strzalecki.BayesianChoice.posterior_mem
#print axioms Strzalecki.BayesianChoice.claim_5_1_uninformative
#print axioms Strzalecki.BayesianChoice.IsBeliefLaw
#print axioms Strzalecki.BayesianChoice.IsBeliefLaw.mk
#print axioms Strzalecki.BayesianChoice.IsBeliefLaw.nonneg
#print axioms Strzalecki.BayesianChoice.IsBeliefLaw.sum_eq_one
#print axioms Strzalecki.BayesianChoice.IsBeliefLaw.mem
#print axioms Strzalecki.BayesianChoice.lawIntegral
#print axioms Strzalecki.BayesianChoice.lawMean
#print axioms Strzalecki.BayesianChoice.lawIntegral_eq_sum
#print axioms Strzalecki.BayesianChoice.lawIntegral_sum_single
#print axioms Strzalecki.BayesianChoice.isBeliefLaw_sum_single
#print axioms Strzalecki.BayesianChoice.IsBeliefLaw.lawMean_mem
#print axioms Strzalecki.BayesianChoice.inducedLaw
#print axioms Strzalecki.BayesianChoice.stateLaw
#print axioms Strzalecki.BayesianChoice.lawIntegral_inducedLaw
#print axioms Strzalecki.BayesianChoice.lawIntegral_stateLaw
#print axioms Strzalecki.BayesianChoice.isBeliefLaw_inducedLaw
#print axioms Strzalecki.BayesianChoice.isBeliefLaw_stateLaw
#print axioms Strzalecki.BayesianChoice.claim_5_1_average_law
#print axioms Strzalecki.BayesianChoice.claim_5_1_martingale
#print axioms Strzalecki.BayesianChoice.claim_5_1_martingale_sum
#print axioms Strzalecki.BayesianChoice.claim_5_1_closer
#print axioms Strzalecki.BayesianChoice.claim_5_1_every_law
#print axioms Strzalecki.BayesianChoice.claim_5_1_prior_unique
#print axioms Strzalecki.BayesianChoice.expectedUtility
#print axioms Strzalecki.BayesianChoice.menuValue
#print axioms Strzalecki.BayesianChoice.experimentValue
#print axioms Strzalecki.BayesianChoice.lawValue
#print axioms Strzalecki.BayesianChoice.informationValue
#print axioms Strzalecki.BayesianChoice.experimentValue_eq_lawValue
#print axioms Strzalecki.BayesianChoice.expectedUtility_le_menuValue
#print axioms Strzalecki.BayesianChoice.exists_menuValue_eq
#print axioms Strzalecki.BayesianChoice.expectedUtility_eq_menuValue_iff
#print axioms Strzalecki.BayesianChoice.expectedUtility_combination
#print axioms Strzalecki.BayesianChoice.messageProb_mul_menuValue
#print axioms Strzalecki.BayesianChoice.convexOn_menuValue
#print axioms Strzalecki.BayesianChoice.continuous_menuValue
#print axioms Strzalecki.BayesianChoice.sum_messageProb_mul_expectedUtility
#print axioms Strzalecki.BayesianChoice.informationValue_nonneg
#print axioms Strzalecki.BayesianChoice.informationValue_const
#print axioms Strzalecki.BayesianChoice.IsGarbling
#print axioms Strzalecki.BayesianChoice.IsDilation
#print axioms Strzalecki.BayesianChoice.IsStrategy
#print axioms Strzalecki.BayesianChoice.strategyPayoff
#print axioms Strzalecki.BayesianChoice.achievablePayoffs
#print axioms Strzalecki.BayesianChoice.claim_A_6_strategies_convex
#print axioms Strzalecki.BayesianChoice.convex_achievablePayoffs
#print axioms Strzalecki.BayesianChoice.exists_stochastic_matrix
#print axioms Strzalecki.BayesianChoice.menuValue_equiv
#print axioms Strzalecki.BayesianChoice.isGreatest_experimentValue
#print axioms Strzalecki.BayesianChoice.IsDilation.lawIntegral_le
#print axioms Strzalecki.BayesianChoice.isDilation_of_lawValue_le
#print axioms Strzalecki.BayesianChoice.theorem_A_6_4_2
#print axioms Strzalecki.BayesianChoice.IsGarbling.achievablePayoffs_subset
#print axioms Strzalecki.BayesianChoice.isGarbling_of_experimentValue_le
#print axioms Strzalecki.BayesianChoice.IsGarbling.experimentValue_le
#print axioms Strzalecki.BayesianChoice.IsGarbling.isDilation
#print axioms Strzalecki.BayesianChoice.sum_state_message
#print axioms Strzalecki.BayesianChoice.theorem_A_6_4_1
#print axioms Strzalecki.BayesianChoice.theorem_A_6_4_3
#print axioms Strzalecki.BayesianChoice.claim_A_6_no_information
#print axioms Strzalecki.BayesianChoice.claim_A_6_least
#print axioms Strzalecki.BayesianChoice.claim_A_6_full_information
#print axioms Strzalecki.BayesianChoice.claim_A_6_greatest
#print axioms Strzalecki.BayesianChoice.claim_A_6_extremes
#print axioms Strzalecki.BayesianChoice.IsPosterior
#print axioms Strzalecki.BayesianChoice.exists_isPosterior
#print axioms Strzalecki.BayesianChoice.IsPosterior.ae_eq
#print axioms Strzalecki.BayesianChoice.isPosterior_iff
#print axioms Strzalecki.BayesianChoice.IsPosterior.integral_eq
#print axioms Strzalecki.BayesianChoice.integrable_uncurry_snd
#print axioms Strzalecki.BayesianChoice.integrable_uncurry_fst
#print axioms Strzalecki.BayesianChoice.IsPosterior.ae_integrable
#print axioms Strzalecki.BayesianChoice.IsPosterior.integrable_expectation
#print axioms Strzalecki.BayesianChoice.IsPosterior.martingale
#print axioms Strzalecki.BayesianChoice.claim_5_1_martingale_integral
#print axioms Strzalecki.BayesianChoice.isPosterior_of_density
#print axioms Strzalecki.BayesianChoice.isPosterior_id
#print axioms Strzalecki.BayesianChoice.isPosterior_const
#print axioms Strzalecki.BayesianChoice.claim_5_1_bayes_rule
#print axioms Strzalecki.BayesianChoice.experimentKernel
#print axioms Strzalecki.BayesianChoice.experimentKernel_apply
#print axioms Strzalecki.BayesianChoice.isMarkovKernel_experimentKernel
#print axioms Strzalecki.BayesianChoice.finiteLaw_real_singleton
#print axioms Strzalecki.BayesianChoice.integral_finiteLaw
#print axioms Strzalecki.BayesianChoice.isPosterior_finite
#print axioms Strzalecki.BayesianChoice.beliefKernel
#print axioms Strzalecki.BayesianChoice.isMarkovKernel_beliefKernel
#print axioms Strzalecki.BayesianChoice.posteriorBelief
#print axioms Strzalecki.BayesianChoice.measurable_posteriorBelief
#print axioms Strzalecki.BayesianChoice.claim_5_1_every_measure
#print axioms Strzalecki.BayesianChoice.BayesRep
#print axioms Strzalecki.BayesianChoice.BayesRep.mk
#print axioms Strzalecki.BayesianChoice.BayesRep.prior
#print axioms Strzalecki.BayesianChoice.BayesRep.experiment
#print axioms Strzalecki.BayesianChoice.BayesRep.markov
#print axioms Strzalecki.BayesianChoice.BayesRep.posterior
#print axioms Strzalecki.BayesianChoice.BayesRep.measurable
#print axioms Strzalecki.BayesianChoice.BayesRep.integrable
#print axioms Strzalecki.BayesianChoice.BayesRep.choice
#print axioms Strzalecki.BayesianChoice.HasBayesRep
#print axioms Strzalecki.BayesianChoice.PosteriorRep
#print axioms Strzalecki.BayesianChoice.PosteriorRep.mk
#print axioms Strzalecki.BayesianChoice.PosteriorRep.measurable
#print axioms Strzalecki.BayesianChoice.PosteriorRep.integrable
#print axioms Strzalecki.BayesianChoice.PosteriorRep.choice
#print axioms Strzalecki.BayesianChoice.HasPosteriorRep
#print axioms Strzalecki.BayesianChoice.IsAverage
#print axioms Strzalecki.BayesianChoice.IsAverage.mk
#print axioms Strzalecki.BayesianChoice.IsAverage.isProb
#print axioms Strzalecki.BayesianChoice.IsAverage.measurable
#print axioms Strzalecki.BayesianChoice.IsAverage.prob_eq
#print axioms Strzalecki.BayesianChoice.HasAverageBayesRep
#print axioms Strzalecki.BayesianChoice.HasRationalExpectationsRep
#print axioms Strzalecki.BayesianChoice.HasRationalExpectationsRep.hasAverageBayesRep
#print axioms Strzalecki.BayesianChoice.tieBreakerRep_ruRep
#print axioms Strzalecki.BayesianChoice.claim_5_1_interim
#print axioms Strzalecki.BayesianChoice.integral_message
#print axioms Strzalecki.BayesianChoice.claim_5_1_unconditional
#print axioms Strzalecki.BayesianChoice.BayesRep.hasRU
#print axioms Strzalecki.BayesianChoice.hasRU_average
#print axioms Strzalecki.BayesianChoice.proposition_5_4_ii_i
#print axioms Strzalecki.BayesianChoice.proposition_5_4_iv_i
#print axioms Strzalecki.BayesianChoice.ruRep_tieBreakerRep
#print axioms Strzalecki.BayesianChoice.proposition_5_4_i_iii
#print axioms Strzalecki.BayesianChoice.proposition_5_4_i_iv
#print axioms Strzalecki.BayesianChoice.proposition_5_4
#print axioms Strzalecki.BayesianChoice.stateTieUtility
#print axioms Strzalecki.BayesianChoice.stateTieBreaker
#print axioms Strzalecki.BayesianChoice.proposition_5_4_step_printed_false
#print axioms Strzalecki.BayesianChoice.Obedience
#print axioms Strzalecki.BayesianChoice.obedience_iff_max
#print axioms Strzalecki.BayesianChoice.obedience_iff_joint
#print axioms Strzalecki.BayesianChoice.BayesMenuRep
#print axioms Strzalecki.BayesianChoice.BayesMenuRep.mk
#print axioms Strzalecki.BayesianChoice.BayesMenuRep.prior
#print axioms Strzalecki.BayesianChoice.BayesMenuRep.experiment
#print axioms Strzalecki.BayesianChoice.BayesMenuRep.markov
#print axioms Strzalecki.BayesianChoice.BayesMenuRep.posterior
#print axioms Strzalecki.BayesianChoice.BayesMenuRep.measurable
#print axioms Strzalecki.BayesianChoice.BayesMenuRep.integrable
#print axioms Strzalecki.BayesianChoice.BayesMenuRep.measurable_strategy
#print axioms Strzalecki.BayesianChoice.BayesMenuRep.nonneg
#print axioms Strzalecki.BayesianChoice.BayesMenuRep.sum_eq_one
#print axioms Strzalecki.BayesianChoice.BayesMenuRep.optimal
#print axioms Strzalecki.BayesianChoice.BayesMenuRep.choice
#print axioms Strzalecki.BayesianChoice.HasBayesMenuRep
#print axioms Strzalecki.BayesianChoice.bayesMenuRep_of_common
#print axioms Strzalecki.BayesianChoice.BayesMenuRep.strategy_le_one
#print axioms Strzalecki.BayesianChoice.BayesMenuRep.integral_choice
#print axioms Strzalecki.BayesianChoice.BayesMenuRep.ae_optimal
#print axioms Strzalecki.BayesianChoice.BayesMenuRep.obedience_integral
#print axioms Strzalecki.BayesianChoice.ae_finiteLaw
#print axioms Strzalecki.BayesianChoice.hasBayesMenuRep_of_obedience
#print axioms Strzalecki.BayesianChoice.BayesMenuRep.obedience
#print axioms Strzalecki.BayesianChoice.proposition_5_6
#print axioms Strzalecki.BayesianChoice.proposition_5_6_support
#print axioms Strzalecki.BayesianChoice.claim_5_1_glued_posterior
#print axioms Strzalecki.BayesianChoice.claim_5_1_glued_utility
#print axioms Strzalecki.BayesianChoice.proposition_5_6_printed_false
#print axioms Strzalecki.BayesianChoice.claim_5_1_message_ties
#print axioms Strzalecki.BayesianChoice.proposition_5_6_state_ties
#print axioms Strzalecki.BayesianChoice.hrPrior
#print axioms Strzalecki.BayesianChoice.hrExperiment
#print axioms Strzalecki.BayesianChoice.hrUtility
#print axioms Strzalecki.BayesianChoice.hrPrior_mem
#print axioms Strzalecki.BayesianChoice.isExperiment_hrExperiment
#print axioms Strzalecki.BayesianChoice.claim_5_1_hr_message
#print axioms Strzalecki.BayesianChoice.claim_5_1_hr_posterior_good
#print axioms Strzalecki.BayesianChoice.claim_5_1_hr_posterior_flop
#print axioms Strzalecki.BayesianChoice.claim_5_1_hr_uninformative
#print axioms Strzalecki.BayesianChoice.claim_5_1_hr_perfect
#print axioms Strzalecki.BayesianChoice.claim_5_1_hr_inverted
#print axioms Strzalecki.BayesianChoice.claim_5_1_hr_threshold
#print axioms Strzalecki.BayesianChoice.claim_5_1_hr_choice
#print axioms Strzalecki.BayesianChoice.claim_5_1_hr_state_law
#print axioms Strzalecki.BayesianChoice.claim_5_1_hr_law
#print axioms Strzalecki.BayesianChoice.footnote_5
#print axioms Strzalecki.BayesianChoice.footnote_3
#print axioms Strzalecki.BayesianChoice.footnote_3_intervals
#print axioms Strzalecki.BayesianChoice.footnote_3_printed_false
#print axioms Strzalecki.BayesianChoice.Accurate
#print axioms Strzalecki.BayesianChoice.claim_5_2_accurate_iff
#print axioms Strzalecki.BayesianChoice.WeaklyMatchesState
#print axioms Strzalecki.BayesianChoice.MatchesState
#print axioms Strzalecki.BayesianChoice.matchThreshold
#print axioms Strzalecki.BayesianChoice.MatchesState.pos
#print axioms Strzalecki.BayesianChoice.claim_5_2_threshold
#print axioms Strzalecki.BayesianChoice.thresholdUtility
#print axioms Strzalecki.BayesianChoice.matchesState_thresholdUtility
#print axioms Strzalecki.BayesianChoice.claim_5_2_obedience_iff
#print axioms Strzalecki.BayesianChoice.equation_5_3
#print axioms Strzalecki.BayesianChoice.equation_5_3_strict
#print axioms Strzalecki.BayesianChoice.uniform_choice_bayes
#print axioms Strzalecki.BayesianChoice.equation_5_3_printed_false
#print axioms Strzalecki.BayesianChoice.claim_5_2_accurate_iff_bayes
#print axioms Strzalecki.BayesianChoice.StronglyAccurate
#print axioms Strzalecki.BayesianChoice.axiom_5_8_min_max
#print axioms Strzalecki.BayesianChoice.proposition_5_9
#print axioms Strzalecki.BayesianChoice.proposition_5_9_printed_false
#print axioms Strzalecki.BayesianChoice.recognitionUtility
#print axioms Strzalecki.BayesianChoice.density_posterior
#print axioms Strzalecki.BayesianChoice.recognition_posterior
#print axioms Strzalecki.BayesianChoice.claim_5_2_odds
#print axioms Strzalecki.BayesianChoice.claim_5_2_rule
#print axioms Strzalecki.BayesianChoice.claim_5_2_choice_bounds
#print axioms Strzalecki.BayesianChoice.claim_5_2_choice
#print axioms Strzalecki.BayesianChoice.claim_5_2_nested
#print axioms Strzalecki.BayesianChoice.claim_5_2_frequency
#print axioms Strzalecki.BayesianChoice.figure_5_2
#print axioms Strzalecki.BayesianChoice.posteriorVar
#print axioms Strzalecki.BayesianChoice.posteriorMean
#print axioms Strzalecki.BayesianChoice.posteriorVar_eq
#print axioms Strzalecki.BayesianChoice.posteriorVar_ne_zero
#print axioms Strzalecki.BayesianChoice.claim_5_2_weighted_average
#print axioms Strzalecki.BayesianChoice.claim_5_2_noise_to_infinity
#print axioms Strzalecki.BayesianChoice.claim_5_2_noise_to_zero
#print axioms Strzalecki.BayesianChoice.noiseKernel
#print axioms Strzalecki.BayesianChoice.noiseKernel_apply
#print axioms Strzalecki.BayesianChoice.noiseKernel_eq_map
#print axioms Strzalecki.BayesianChoice.isMarkovKernel_noiseKernel
#print axioms Strzalecki.BayesianChoice.measurable_posteriorMean
#print axioms Strzalecki.BayesianChoice.normalPosterior
#print axioms Strzalecki.BayesianChoice.normalPosterior_apply
#print axioms Strzalecki.BayesianChoice.isMarkovKernel_normalPosterior
#print axioms Strzalecki.BayesianChoice.gaussianPDF_mul
#print axioms Strzalecki.BayesianChoice.claim_5_2_normal_message_law
#print axioms Strzalecki.BayesianChoice.claim_5_2_normal_posterior
#print axioms Strzalecki.BayesianChoice.claim_5_2_normal_ae
#print axioms Strzalecki.BayesianChoice.claim_5_2_normal_mean_law
#print axioms Strzalecki.BayesianChoice.normal_compare
#print axioms Strzalecki.BayesianChoice.noisePair
#print axioms Strzalecki.BayesianChoice.normalPairPosterior
#print axioms Strzalecki.BayesianChoice.noisePair_apply
#print axioms Strzalecki.BayesianChoice.normalPairPosterior_apply
#print axioms Strzalecki.BayesianChoice.isMarkovKernel_noisePair
#print axioms Strzalecki.BayesianChoice.isMarkovKernel_normalPairPosterior
#print axioms Strzalecki.BayesianChoice.isPosterior_normalPair
#print axioms Strzalecki.BayesianChoice.IsPosterior.map_state
#print axioms Strzalecki.BayesianChoice.heavierUtility
#print axioms Strzalecki.BayesianChoice.perceived
#print axioms Strzalecki.BayesianChoice.measurable_perceived
#print axioms Strzalecki.BayesianChoice.perceptionKernel
#print axioms Strzalecki.BayesianChoice.perceptionKernel_apply
#print axioms Strzalecki.BayesianChoice.isMarkovKernel_perceptionKernel
#print axioms Strzalecki.BayesianChoice.integral_heavierUtility
#print axioms Strzalecki.BayesianChoice.perception_ae
#print axioms Strzalecki.BayesianChoice.perception_no_ties
#print axioms Strzalecki.BayesianChoice.posteriorMean_lt_iff
#print axioms Strzalecki.BayesianChoice.claim_5_2_perceived_posterior
#print axioms Strzalecki.BayesianChoice.claim_5_2_left_probability
#print axioms Strzalecki.BayesianChoice.claim_5_2_choice_rule_means
#print axioms Strzalecki.BayesianChoice.claim_5_2_choice_rule
#print axioms Strzalecki.BayesianChoice.claim_5_2_choice_probability
#print axioms Strzalecki.BayesianChoice.claim_5_2_thurstone
#print axioms Strzalecki.BayesianChoice.claim_5_2_prior_independent
#print axioms Strzalecki.BayesianChoice.claim_5_2_heavier_left
#print axioms Strzalecki.BayesianChoice.claim_5_2_opt_out
#print axioms Strzalecki.BayesianChoice.claim_5_2_model_exists
#print axioms Strzalecki.BayesianChoice.claim_5_1_posteriorRep_example
#print axioms Strzalecki.BayesianChoice.MenuBayesRep
#print axioms Strzalecki.BayesianChoice.MenuBayesRep.mk
#print axioms Strzalecki.BayesianChoice.MenuBayesRep.prior
#print axioms Strzalecki.BayesianChoice.MenuBayesRep.measurable
#print axioms Strzalecki.BayesianChoice.MenuBayesRep.integrable
#print axioms Strzalecki.BayesianChoice.MenuBayesRep.choice
#print axioms Strzalecki.BayesianChoice.HasMenuBayesRep
#print axioms Strzalecki.BayesianChoice.SureOver
#print axioms Strzalecki.BayesianChoice.integral_kernel_real
#print axioms Strzalecki.BayesianChoice.measurableSet_optimal
#print axioms Strzalecki.BayesianChoice.definition_5_26_finite
#print axioms Strzalecki.BayesianChoice.definition_5_26_printed_false
#print axioms Strzalecki.BayesianChoice.MenuBayesRep.integral_lt
#print axioms Strzalecki.BayesianChoice.theorem_5_27_necessity
#print axioms Strzalecki.BayesianChoice.chefUtility
#print axioms Strzalecki.BayesianChoice.chefOrder
#print axioms Strzalecki.BayesianChoice.chefOrder_mem
#print axioms Strzalecki.BayesianChoice.chefSCF
#print axioms Strzalecki.BayesianChoice.chefAverage
#print axioms Strzalecki.BayesianChoice.chefSCF_apply
#print axioms Strzalecki.BayesianChoice.chefAverage_apply
#print axioms Strzalecki.BayesianChoice.chefPrior
#print axioms Strzalecki.BayesianChoice.chefPrior_mem
#print axioms Strzalecki.BayesianChoice.example_5_25
#print axioms Strzalecki.BayesianChoice.claim_5_1_menus
#print axioms Strzalecki.BayesianChoice.FairCoins
#print axioms Strzalecki.BayesianChoice.FairCoins.mk
#print axioms Strzalecki.BayesianChoice.FairCoins.prob
#print axioms Strzalecki.BayesianChoice.FairCoins.measurable
#print axioms Strzalecki.BayesianChoice.FairCoins.abs_le
#print axioms Strzalecki.BayesianChoice.FairCoins.mean
#print axioms Strzalecki.BayesianChoice.FairCoins.square
#print axioms Strzalecki.BayesianChoice.FairCoins.uncorrelated
#print axioms Strzalecki.BayesianChoice.coinValue
#print axioms Strzalecki.BayesianChoice.exists_fairCoins
#print axioms Strzalecki.BayesianChoice.signalWeight
#print axioms Strzalecki.BayesianChoice.FairCoins.integrable
#print axioms Strzalecki.BayesianChoice.FairCoins.integrable_mul
#print axioms Strzalecki.BayesianChoice.signalWeight_nonneg
#print axioms Strzalecki.BayesianChoice.sum_signalWeight
#print axioms Strzalecki.BayesianChoice.FairCoins.measurable_signalWeight
#print axioms Strzalecki.BayesianChoice.FairCoins.integral_signalWeight
#print axioms Strzalecki.BayesianChoice.FairCoins.integral_signalWeight_mul
#print axioms Strzalecki.BayesianChoice.FairCoins.menuBayesRep
#print axioms Strzalecki.BayesianChoice.exists_small
#print axioms Strzalecki.BayesianChoice.sureOver_or_lt
#print axioms Strzalecki.BayesianChoice.theorem_5_27_positivity
#print axioms Strzalecki.BayesianChoice.theorem_5_27_sufficiency
#print axioms Strzalecki.BayesianChoice.theorem_5_27
#print axioms Strzalecki.BayesianChoice.MenuBayesRep.exists_bound
#print axioms Strzalecki.BayesianChoice.exists_small_integral
#print axioms Strzalecki.BayesianChoice.slowSCF
#print axioms Strzalecki.BayesianChoice.slowSCF_zero
#print axioms Strzalecki.BayesianChoice.slowSCF_one
#print axioms Strzalecki.BayesianChoice.sureOver_slowSCF
#print axioms Strzalecki.BayesianChoice.theorem_5_27_printed_false
