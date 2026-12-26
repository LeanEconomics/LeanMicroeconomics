/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Topology.Semicontinuity.Basic
import StrzaleckiRationalInattention.Costs

/-!
# Posterior-separable costs

Strzalecki, *Stochastic Choice Theory*, Section 6.4 (pp. 90-91): Definitions 6.8 and 6.9 of
uniformly posterior-separable (UPS) and posterior-separable (PS) costs, indifference to sequential
learning and to randomization, and tools for Propositions 6.10-6.12.

* **Signs.** As printed, `c(μ) = ∫ [L(p_μ) - L(q)] μ(dq)` with a convex `L` is never positive, so
  the only cost function of this form is zero (`definition_6_8_printed_false`,
  `definition_6_9_printed_false`). Here `c(μ) = ∫ [L(q) - L(p_μ)] μ(dq)`, the sign that the book
  uses in Appendix A.6.1.
* Two experiments that are run one after the other, or one of which is chosen at random, are again
  one experiment; `claim_6_4_sequential_law` and `claim_6_4_randomized_law` compute its law. The two
  indifference conditions are stated for laws.
-/

namespace Strzalecki.RationalInattention

open MeasureTheory Filter Topology BayesianChoice
open scoped ENNReal

variable {S : Type*} [Fintype S]

/-! ### Definitions 6.8 and 6.9 -/

/-- **Definition 6.8** (Strzalecki, p. 90), with the sign corrected: `c` is **uniformly
posterior-separable** (UPS) if `c(μ) = ∫ [L(q) - L(p_μ)] μ(dq)` for a convex and continuous function
`L` on `Δ(S)`. Its values are finite. -/
def IsUPS (c : CostFunction S) : Prop :=
  ∃ L : (S → ℝ) → ℝ, ConvexOn ℝ (beliefSet S) L ∧ ContinuousOn L (beliefSet S) ∧
    ∀ μ, c μ ≠ ⊤ ∧ (c μ).toReal = expect μ fun q => L q - L (barycenter μ)

/-- **Definition 6.9** (Strzalecki, p. 91), with the sign corrected: `c` is **posterior-separable**
(PS) if `c(μ) = ∫ [D(q, p_μ) - D(p_μ, p_μ)] μ(dq)` where `D` is convex and continuous in the first
variable. -/
def IsPS (c : CostFunction S) : Prop :=
  ∃ D : (S → ℝ) → (S → ℝ) → ℝ, (∀ p ∈ beliefSet S, ConvexOn ℝ (beliefSet S) (fun q => D q p) ∧
    ContinuousOn (fun q => D q p) (beliefSet S)) ∧ ∀ μ, c μ ≠ ⊤ ∧
      (c μ).toReal = expect μ fun q => D q (barycenter μ) - D (barycenter μ) (barycenter μ)

theorem expect_sub_const (μ : Law S) {φ : (S → ℝ) → ℝ} (h : ContinuousOn φ (beliefSet S))
    (a : ℝ) : expect μ (fun q => φ q - a) = expect μ φ - a := by
  rw [expect_sub μ h continuousOn_const, expect_const]

/-- Every UPS cost is PS (Strzalecki, p. 91). -/
theorem IsUPS.isPS {c : CostFunction S} (h : IsUPS c) : IsPS c := by
  obtain ⟨L, h1, h2, h3⟩ := h
  exact ⟨fun q _ => L q, fun _ _ => ⟨h1, h2⟩, h3⟩

/-- **Definition 6.8 as printed has only the zero cost** (Strzalecki, p. 90): if
`c(μ) = ∫ [L(p_μ) - L(q)] μ(dq)` with `L` convex and continuous and `c ≥ 0`, then `c = 0`. -/
theorem definition_6_8_printed_false {c : CostFunction S} {L : (S → ℝ) → ℝ}
    (h1 : ConvexOn ℝ (beliefSet S) L) (h2 : ContinuousOn L (beliefSet S))
    (h : ∀ μ, c μ ≠ ⊤ ∧ (c μ).toReal = expect μ fun q => L (barycenter μ) - L q) (μ : Law S) :
    c μ = 0 := by
  have h3 := (h μ).2
  rw [expect_sub μ continuousOn_const h2, expect_const] at h3
  have h4 := map_barycenter_le μ h1 h2
  have h5 : (c μ).toReal = 0 := le_antisymm (by linarith) ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).1 h5).resolve_right (h μ).1

/-- **Definition 6.9 as printed has only the zero cost** (Strzalecki, p. 91). -/
theorem definition_6_9_printed_false {c : CostFunction S} {D : (S → ℝ) → (S → ℝ) → ℝ}
    (hD : ∀ p ∈ beliefSet S, ConvexOn ℝ (beliefSet S) (fun q => D q p) ∧
      ContinuousOn (fun q => D q p) (beliefSet S))
    (h : ∀ μ, c μ ≠ ⊤ ∧ (c μ).toReal =
      expect μ fun q => D (barycenter μ) (barycenter μ) - D q (barycenter μ)) (μ : Law S) :
    c μ = 0 := by
  obtain ⟨h1, h2⟩ := hD _ (barycenter_mem μ)
  have h3 := (h μ).2
  rw [expect_sub μ continuousOn_const h2, expect_const] at h3
  have h4 := map_barycenter_le μ h1 h2
  have h5 : (c μ).toReal = 0 := le_antisymm (by linarith) ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).1 h5).resolve_right (h μ).1

/-- The UPS cost of the function `L`. -/
noncomputable def upsCost (L : (S → ℝ) → ℝ) : CostFunction S :=
  fun μ => ENNReal.ofReal (expect μ L - L (barycenter μ))

theorem isUPS_upsCost {L : (S → ℝ) → ℝ} (h1 : ConvexOn ℝ (beliefSet S) L)
    (h2 : ContinuousOn L (beliefSet S)) : IsUPS (upsCost L) := by
  refine ⟨L, h1, h2, fun μ => ⟨ENNReal.ofReal_ne_top, ?_⟩⟩
  rw [expect_sub_const μ h2, upsCost, ENNReal.toReal_ofReal]
  exact sub_nonneg.2 (map_barycenter_le μ h1 h2)

/-! ### Properties of cost functions -/

/-- A cost function with **finite** values. -/
def FiniteCost (c : CostFunction S) : Prop := ∀ μ, c μ ≠ ⊤

/-- The cost is **lower semicontinuous for every prior**: on every set of laws with a given mean.
The book assumes lower semicontinuity on p. 87. -/
def LscOnPriors (c : CostFunction S) : Prop :=
  ∀ p : beliefSet S, LowerSemicontinuousOn c {μ | barycenter μ = p}

theorem lscOnPriors_of_lsc {c : CostFunction S} (h : LowerSemicontinuous c) : LscOnPriors c :=
  fun _ => h.lowerSemicontinuousOn _

/-- A PS cost has finite values, is Blackwell-monotone and normalized, and is lower semicontinuous
(even continuous) for every prior. -/
theorem IsPS.properties {c : CostFunction S} (h : IsPS c) :
    FiniteCost c ∧ BlackwellMonotone c ∧ Normalized c ∧ LscOnPriors c := by
  obtain ⟨D, hD, h⟩ := h
  have key : ∀ μ, c μ = ENNReal.ofReal
      (expect μ (fun q => D q (barycenter μ)) - D (barycenter μ) (barycenter μ)) := fun μ => by
    rw [← ENNReal.ofReal_toReal (h μ).1, (h μ).2,
      expect_sub_const μ (hD _ (barycenter_mem μ)).2]
  refine ⟨fun μ => (h μ).1, fun μ ν hμν => ?_, fun p => ?_, fun p => ?_⟩
  · rw [key, key, hμν.barycenter_eq]
    obtain ⟨h1, h2⟩ := hD _ (barycenter_mem ν)
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (hμν _ h1 h2) _)
  · rw [key, barycenter_pointLaw, expect_pointLaw p (hD _ p.2).2, sub_self, ENNReal.ofReal_zero]
  · have h1 : ContinuousOn c {μ | barycenter μ = p} := by
      have h2 : Continuous fun μ : Law S => ENNReal.ofReal
          (expect μ (fun q => D q p) - D p p) :=
        ENNReal.continuous_ofReal.comp ((continuous_expect (hD _ p.2).2).sub continuous_const)
      refine h2.continuousOn.congr fun μ hμ => ?_
      have h3 : barycenter μ = p := hμ
      rw [key, h3]
    exact h1.lowerSemicontinuousOn

/-! ### Randomization and sequential learning -/

/-- The probabilities `a` and `1 - a` of two events. -/
def coinWeight (a : ℝ) (b : Bool) : ℝ := if b then a else 1 - a

theorem coinWeight_mem {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : coinWeight a ∈ beliefSet Bool := by
  refine ⟨fun b => ?_, by simp [coinWeight]⟩
  cases b
  · simpa [coinWeight] using h1
  · simpa [coinWeight] using h0

/-- The **mixture** `a μ + (1 - a) ν` of two laws. -/
noncomputable def mixLaw (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (μ ν : Law S) : Law S :=
  finMix (coinWeight a) (coinWeight_mem h0 h1) fun b => if b then μ else ν

theorem expect_mixLaw {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (μ ν : Law S) {φ : (S → ℝ) → ℝ}
    (h : ContinuousOn φ (beliefSet S)) :
    expect (mixLaw a h0 h1 μ ν) φ = a * expect μ φ + (1 - a) * expect ν φ := by
  rw [mixLaw, expect_finMix _ _ h]
  simp [coinWeight]

theorem barycenter_mixLaw {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) {μ ν : Law S} {p : S → ℝ}
    (hμ : barycenter μ = p) (hν : barycenter ν = p) : barycenter (mixLaw a h0 h1 μ ν) = p := by
  funext s
  have h2 := congrFun hμ s
  have h3 := congrFun hν s
  rw [barycenter] at h2 h3
  rw [barycenter, expect_mixLaw h0 h1 μ ν (continuousOn_coord s), h2, h3]
  ring

/-- `c` is **indifferent to randomization** (Strzalecki, p. 91): for every prior the cost of the
compound experiment that runs one experiment with probability `a` and otherwise another one is the
expected cost. -/
def IndifferentToRandomization (c : CostFunction S) : Prop :=
  ∀ (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (μ ν : Law S), barycenter μ = barycenter ν →
    c (mixLaw a h0 h1 μ ν) = ENNReal.ofReal a * c μ + ENNReal.ofReal (1 - a) * c ν

/-- `c` is **indifferent to sequential learning** (Strzalecki, p. 91): a first experiment gives the
message `i` with probability `w i` and leads to the belief `q i`, then an experiment with the law
`ν i` is run, whose mean is `q i`. The cost of the reduced experiment is the cost of the first one
and the expected cost of the second one. The first experiment has finitely many messages. -/
def IndifferentToSequentialLearning (c : CostFunction S) : Prop :=
  ∀ (I : Type) (_ : Fintype I) (w : I → ℝ) (hw : w ∈ beliefSet I) (q : I → beliefSet S)
    (ν : I → Law S), (∀ i, barycenter (ν i) = q i) →
      c (finMix w hw ν) = c (finiteBeliefLaw w hw q) + ∑ i, ENNReal.ofReal (w i) * c (ν i)

variable {M M' : Type*} [Fintype M] [Fintype M']

/-- The compound experiment that runs `β` with probability `a` and otherwise `β'`, with disjoint
sets of messages (Strzalecki, p. 91). -/
def randomizedExperiment (a : ℝ) (β : S → M → ℝ) (β' : S → M' → ℝ) (s : S) : M ⊕ M' → ℝ :=
  Sum.elim (fun m => a * β s m) fun m => (1 - a) * β' s m

omit [Fintype S] in
theorem isExperiment_randomized {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) {β : S → M → ℝ}
    (hβ : IsExperiment β) {β' : S → M' → ℝ} (hβ' : IsExperiment β') :
    IsExperiment (randomizedExperiment a β β') := by
  refine fun s => ⟨fun m => ?_, ?_⟩
  · rcases m with m | m
    · exact mul_nonneg h0 ((hβ s).1 m)
    · exact mul_nonneg (sub_nonneg.2 h1) ((hβ' s).1 m)
  · rw [Fintype.sum_sum_type]
    simp only [randomizedExperiment, Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.mul_sum, ← Finset.mul_sum, (hβ s).2, (hβ' s).2]
    ring

/-- Bayes' rule does not change if all the likelihoods of a message are multiplied by the same
number: the contribution of the message to an expected value is multiplied by this number. -/
theorem messageProb_smul_posterior {M : Type*} (p : S → ℝ) {β : S → M → ℝ} {m : M}
    {M' : Type*} {β' : S → M' → ℝ} {m' : M'} {a : ℝ} (h : ∀ s, β' s m' = a * β s m)
    (φ : (S → ℝ) → ℝ) : messageProb p β' m' * φ (posterior p β' m') =
      a * (messageProb p β m * φ (posterior p β m)) := by
  have h1 : messageProb p β' m' = a * messageProb p β m := by
    rw [messageProb, messageProb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [h]; ring
  by_cases ha : a = 0
  · rw [h1, ha, zero_mul, zero_mul, zero_mul]
  by_cases h2 : messageProb p β m = 0
  · rw [h1, h2, mul_zero, zero_mul, zero_mul, mul_zero]
  have h3 : posterior p β' m' = posterior p β m := by
    funext s
    rw [posterior, posterior, h1, ite_eq_right (mul_ne_zero ha h2), ite_eq_right h2, h,
      mul_left_comm, mul_div_mul_left _ _ ha]
  rw [h1, h3, mul_assoc]

/-- **The law of a compound experiment is the mixture of the laws** (Strzalecki, p. 91). -/
theorem claim_6_4_randomized_law (p : beliefSet S) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1)
    {β : S → M → ℝ} (hβ : IsExperiment β) {β' : S → M' → ℝ} (hβ' : IsExperiment β') :
    experimentLaw p (randomizedExperiment a β β') (isExperiment_randomized h0 h1 hβ hβ') =
      mixLaw a h0 h1 (experimentLaw p β hβ) (experimentLaw p β' hβ') := by
  refine law_ext fun φ hφ => ?_
  rw [expect_mixLaw h0 h1 _ _ hφ, expect_experimentLaw p _ hφ, expect_experimentLaw p hβ hφ,
    expect_experimentLaw p hβ' hφ, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun m _ => messageProb_smul_posterior _ (fun _ => rfl) φ
  · exact Finset.sum_congr rfl fun m _ => messageProb_smul_posterior _ (fun _ => rfl) φ

/-- The experiment that runs first `β` and then, after the message `m`, the experiment `β' m`; both
messages are observed (Strzalecki, p. 91). -/
def sequentialExperiment (β : S → M → ℝ) (β' : M → S → M' → ℝ) (s : S) (z : M × M') : ℝ :=
  β s z.1 * β' z.1 s z.2

omit [Fintype S] in
theorem isExperiment_sequential {β : S → M → ℝ} (hβ : IsExperiment β) {β' : M → S → M' → ℝ}
    (hβ' : ∀ m, IsExperiment (β' m)) : IsExperiment (sequentialExperiment β β') := by
  refine fun s => ⟨fun z => mul_nonneg ((hβ s).1 _) ((hβ' _ s).1 _), ?_⟩
  rw [Fintype.sum_prod_type, ← (hβ s).2]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [sequentialExperiment]
  rw [← Finset.mul_sum, (hβ' m s).2, mul_one]

/-- **The law of two experiments one after the other** (Strzalecki, p. 91): it is the average of the
laws of the second experiments, each of which starts from the posterior of the first one. -/
theorem claim_6_4_sequential_law (p : beliefSet S) {β : S → M → ℝ} (hβ : IsExperiment β)
    {β' : M → S → M' → ℝ} (hβ' : ∀ m, IsExperiment (β' m)) :
    experimentLaw p (sequentialExperiment β β') (isExperiment_sequential hβ hβ') =
      finMix (messageProb (p : S → ℝ) β) (messageProb_mem p hβ) fun m =>
        experimentLaw (posteriorPoint p hβ m) (β' m) (hβ' m) := by
  refine law_ext fun φ hφ => ?_
  rw [expect_finMix _ _ hφ, expect_experimentLaw p _ hφ, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [expect_experimentLaw _ (hβ' m) hφ, Finset.mul_sum]
  simp only [posteriorPoint]
  refine Finset.sum_congr rfl fun m' _ => ?_
  have h0 := fun s => messageProb_mul_posterior (m := m) p.2.1 (fun s => (hβ s).1 m) s
  have h1 : messageProb (p : S → ℝ) (sequentialExperiment β β') (m, m') =
      messageProb (p : S → ℝ) β m * messageProb (posterior (p : S → ℝ) β m) (β' m) m' := by
    rw [messageProb_eq, messageProb_eq (posterior (p : S → ℝ) β m), Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by
      rw [← mul_assoc, h0, sequentialExperiment, mul_assoc]
  by_cases h2 : messageProb (p : S → ℝ) β m = 0
  · rw [h1, h2, zero_mul, zero_mul, zero_mul]
  by_cases h3 : messageProb (posterior (p : S → ℝ) β m) (β' m) m' = 0
  · rw [h1, h3, mul_zero, zero_mul, zero_mul, mul_zero]
  have h4 : posterior (p : S → ℝ) (sequentialExperiment β β') (m, m') =
      posterior (posterior (p : S → ℝ) β m) (β' m) m' := by
    funext s
    rw [posterior_eq_div (h1.trans_ne (mul_ne_zero h2 h3)), posterior_eq_div h3, h1,
      ← mul_div_mul_left (posterior (p : S → ℝ) β m s * β' m s m') _ h2, ← mul_assoc, h0,
      sequentialExperiment, mul_assoc]
  rw [h1, h4, mul_assoc]

/-- PS costs are indifferent to randomization: the easy direction of Proposition 6.12. -/
theorem IsPS.indifferentToRandomization {c : CostFunction S} (h : IsPS c) :
    IndifferentToRandomization c := by
  intro a h0 h1 μ ν hμν
  have hf := h.properties.1
  obtain ⟨D, hD, h⟩ := h
  have hb := barycenter_mixLaw h0 h1 hμν rfl
  obtain ⟨-, h2⟩ := hD _ (barycenter_mem ν)
  refine (ENNReal.toReal_eq_toReal_iff' (hf _) (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf _),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf _)⟩)).1 ?_
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf _)), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (sub_nonneg.2 h1), (h _).2, (h μ).2, (h ν).2,
    hb, hμν, expect_sub_const _ h2, expect_sub_const _ h2, expect_sub_const _ h2,
    expect_mixLaw h0 h1 μ ν h2]
  ring

theorem toReal_sum_mul {I : Type*} (T : Finset I) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    {x : I → ℝ≥0∞} (hx : ∀ i, x i ≠ ⊤) :
    ∑ i ∈ T, ENNReal.ofReal (w i) * x i ≠ ⊤ ∧
      (∑ i ∈ T, ENNReal.ofReal (w i) * x i).toReal = ∑ i ∈ T, w i * (x i).toReal := by
  have h1 : ∀ i ∈ T, ENNReal.ofReal (w i) * x i ≠ ⊤ := fun i _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hx i)
  refine ⟨ENNReal.sum_ne_top.2 h1, ?_⟩
  rw [ENNReal.toReal_sum h1]
  exact Finset.sum_congr rfl fun i _ => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw i)]

/-- UPS costs are indifferent to sequential learning: the easy direction of Proposition 6.10. -/
theorem IsUPS.indifferentToSequentialLearning {c : CostFunction S} (h : IsUPS c) :
    IndifferentToSequentialLearning c := by
  intro I _ w hw q ν hν
  have hf := h.isPS.properties.1
  obtain ⟨L, -, h2, h⟩ := h
  have hs := toReal_sum_mul Finset.univ w hw.1 fun i => hf (ν i)
  refine (ENNReal.toReal_eq_toReal_iff' (hf _) (ENNReal.add_ne_top.2 ⟨hf _, hs.1⟩)).1 ?_
  have hb : barycenter (finMix w hw ν) = barycenter (finiteBeliefLaw w hw q) := by
    funext s
    rw [finiteBeliefLaw, barycenter_finMix, barycenter_finMix]
    exact Finset.sum_congr rfl fun i _ => by rw [hν, barycenter_pointLaw]
  rw [ENNReal.toReal_add (hf _) hs.1, hs.2, (h _).2, (h _).2, hb, expect_sub_const _ h2,
    expect_sub_const _ h2, expect_finMix hw ν h2, expect_finiteBeliefLaw hw q h2]
  have h3 : ∀ i, w i * (c (ν i)).toReal = w i * expect (ν i) L - w i * L (q i) := fun i => by
    rw [(h _).2, hν, expect_sub_const _ h2]
    ring
  simp only [h3]
  rw [Finset.sum_sub_distrib]
  ring

end Strzalecki.RationalInattention
