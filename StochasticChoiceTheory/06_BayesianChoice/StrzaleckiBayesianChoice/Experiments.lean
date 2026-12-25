/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Finsupp.SMul
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice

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
