/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Joint distributions of choice and response time

Strzalecki, *Stochastic Choice Theory*, Section 9.2 (pp. 122-124). The analyst observes a joint
distribution `ρ` on `A × T`, for a menu `A` and a set `T` of times.

* `timeLaw ρ`, `choiceLaw ρ`: the two marginals;
* `choiceAt ρ`: the conditional choice probabilities `ρ_t`, a regular conditional distribution;
* `IsChoiceGiven ρ κ`: `κ` is a version of `ρ_t`. The book assumes that every `ρ_t` can be computed.
  With continuous time `ρ_t` is determined for almost all `t` only, and `IsChoiceGiven` is the
  exact form of "`ρ_t(x) = κ t x`" (`isChoiceGiven_iff`);
* `accuracy`: Definition 9.4;
* `logitShare`: the logit probability `e^u / (e^u + e^(-u))` of Theorems 9.7 and 9.9.

For a binary menu `{ℓ, r}` the type of options is `Bool`, with `ℓ = true` and `r = false`.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {A T : Type*} [MeasurableSpace A] [MeasurableSpace T]

/-- The marginal distribution of the response time. -/
noncomputable def timeLaw (ρ : Measure (A × T)) : Measure T := ρ.map Prod.snd

/-- The marginal distribution of the choice. -/
noncomputable def choiceLaw (ρ : Measure (A × T)) : Measure A := ρ.map Prod.fst

/-- The conditional choice probabilities `ρ_t` (Strzalecki, p. 122): a regular conditional
distribution of the choice given the time. -/
noncomputable def choiceAt [StandardBorelSpace A] [Nonempty A] (ρ : Measure (A × T))
    [IsFiniteMeasure ρ] : Kernel T A := (ρ.map Prod.swap).condKernel

/-- `κ t x` is a version of the conditional probability `ρ_t(x)`: the probability of choosing `x`
at a time in `S` is the integral of `κ t x` over `S` with respect to the law of the response
time. -/
def IsChoiceGiven (ρ : Measure (A × T)) (κ : T → A → ℝ) : Prop :=
  (∀ x, Measurable fun t => κ t x) ∧ (∀ t x, 0 ≤ κ t x) ∧ ∀ x (S : Set T), MeasurableSet S →
    ρ ({x} ×ˢ S) = ∫⁻ t in S, ENNReal.ofReal (κ t x) ∂timeLaw ρ

/-- The law of the response time of a finite measure is finite. -/
theorem isFiniteMeasure_timeLaw (ρ : Measure (A × T)) [IsFiniteMeasure ρ] :
    IsFiniteMeasure (timeLaw ρ) := by
  unfold timeLaw
  infer_instance

/-- The probability of a set of times. -/
theorem timeLaw_apply (ρ : Measure (A × T)) {S : Set T} (hS : MeasurableSet S) :
    timeLaw ρ S = ρ (Set.univ ×ˢ S) := by
  rw [timeLaw, Measure.map_apply measurable_snd hS, Set.univ_prod]

/-- The probability of a set of options. -/
theorem choiceLaw_apply (ρ : Measure (A × T)) {B : Set A} (hB : MeasurableSet B) :
    choiceLaw ρ B = ρ (B ×ˢ Set.univ) := by
  rw [choiceLaw, Measure.map_apply measurable_fst hB, Set.prod_univ]

/-- The disintegration of `ρ` into the law of the response time and the conditional choice
probabilities `ρ_t`. -/
theorem measure_prod_eq_lintegral_choiceAt [StandardBorelSpace A] [Nonempty A]
    (ρ : Measure (A × T)) [IsFiniteMeasure ρ] {B : Set A} (hB : MeasurableSet B) {S : Set T}
    (hS : MeasurableSet S) : ρ (B ×ˢ S) = ∫⁻ t in S, choiceAt ρ t B ∂timeLaw ρ := by
  have h1 : (ρ.map Prod.swap).fst = timeLaw ρ := by
    rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]
    rfl
  have h2 := (ρ.map Prod.swap).disintegrate (ρ.map Prod.swap).condKernel
  have hf := isFiniteMeasure_timeLaw ρ
  have h3 := congrArg (fun μ : Measure (T × A) => μ (S ×ˢ B)) h2
  beta_reduce at h3
  rw [h1, Measure.compProd_apply_prod hS hB, Measure.map_apply measurable_swap (hS.prod hB),
    Set.preimage_swap_prod] at h3
  exact h3.symm

/-- The conditional choice probabilities `choiceAt ρ` are a version in the sense of
`IsChoiceGiven`. -/
theorem isChoiceGiven_choiceAt [StandardBorelSpace A] [Nonempty A] [MeasurableSingletonClass A]
    (ρ : Measure (A × T)) [IsFiniteMeasure ρ] :
    IsChoiceGiven ρ fun t x => (choiceAt ρ t).real {x} := by
  have hK : IsMarkovKernel (choiceAt ρ) := by unfold choiceAt; infer_instance
  refine ⟨fun x => ((choiceAt ρ).measurable_coe (measurableSet_singleton x)).ennreal_toReal,
    fun _ _ => measureReal_nonneg, fun x S hS => ?_⟩
  rw [measure_prod_eq_lintegral_choiceAt ρ (measurableSet_singleton x) hS]
  refine lintegral_congr fun t => ?_
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

/-- `κ` is a version of the conditional choice probabilities if and only if it is measurable,
nonnegative and equal to `ρ_t` for almost all times `t`. -/
theorem isChoiceGiven_iff [StandardBorelSpace A] [Nonempty A] [MeasurableSingletonClass A]
    [Countable A] (ρ : Measure (A × T)) [IsFiniteMeasure ρ] (κ : T → A → ℝ) :
    IsChoiceGiven ρ κ ↔ (∀ x, Measurable fun t => κ t x) ∧ (∀ t x, 0 ≤ κ t x) ∧
      ∀ᵐ t ∂timeLaw ρ, ∀ x, (choiceAt ρ t).real {x} = κ t x := by
  have hf := isFiniteMeasure_timeLaw ρ
  obtain ⟨h1, h2, h3⟩ := isChoiceGiven_choiceAt ρ
  constructor
  · rintro ⟨k1, k2, k3⟩
    refine ⟨k1, k2, ae_all_iff.2 fun x => ?_⟩
    have h := ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (μ := timeLaw ρ)
      (h1 x).ennreal_ofReal (k1 x).ennreal_ofReal
      fun S hS _ => (h3 x S hS).symm.trans (k3 x S hS)
    filter_upwards [h] with t ht
    exact (ENNReal.ofReal_eq_ofReal_iff (h2 t x) (k2 t x)).1 ht
  · rintro ⟨k1, k2, k3⟩
    refine ⟨k1, k2, fun x S hS => ?_⟩
    rw [h3 x S hS]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [k3] with t ht
    rw [ht x]

/-- If the time `t` has positive probability, `ρ_t(x)` is the elementary conditional
probability. -/
theorem choiceAt_of_timeLaw_ne_zero [StandardBorelSpace A] [Nonempty A]
    [MeasurableSingletonClass A] [MeasurableSingletonClass T] (ρ : Measure (A × T))
    [IsFiniteMeasure ρ] {t : T} (ht : timeLaw ρ {t} ≠ 0) (x : A) :
    choiceAt ρ t {x} = ρ {(x, t)} / timeLaw ρ {t} := by
  have hf := isFiniteMeasure_timeLaw ρ
  have h := measure_prod_eq_lintegral_choiceAt ρ (measurableSet_singleton x)
    (measurableSet_singleton t)
  rw [Set.singleton_prod_singleton, lintegral_singleton] at h
  rw [h, ENNReal.mul_div_cancel_right ht (measure_ne_top _ _)]

/-- **Definition 9.4** (Strzalecki, p. 124). Accuracy in state `s` at time `t`: the conditional
probability `ρ^s_t(x_s)` of the correct option `x_s`, given the state and the response time. -/
noncomputable def accuracy {S : Type*} [StandardBorelSpace A] [Nonempty A]
    (ρ : S → Measure (A × T)) [∀ s, IsFiniteMeasure (ρ s)] (correct : S → A) (s : S) (t : T) : ℝ :=
  (choiceAt (ρ s) t).real {correct s}

/-- If a version of the conditional choice probabilities does not depend on time, the choice and
the time are independent: `ρ` is the product of its marginals, and the constant probabilities are
the marginal choice probabilities. -/
theorem isChoiceGiven_const [MeasurableSingletonClass A] [Countable A] {ρ : Measure (A × T)}
    [IsProbabilityMeasure ρ] {p : A → ℝ} (h : IsChoiceGiven ρ fun _ x => p x) :
    ρ = (choiceLaw ρ).prod (timeLaw ρ) ∧ ∀ x, (choiceLaw ρ).real {x} = p x := by
  have hT : IsProbabilityMeasure (timeLaw ρ) := by
    refine ⟨?_⟩
    rw [timeLaw_apply ρ MeasurableSet.univ, Set.univ_prod_univ, measure_univ]
  have hC : IsProbabilityMeasure (choiceLaw ρ) := by
    refine ⟨?_⟩
    rw [choiceLaw_apply ρ MeasurableSet.univ, Set.univ_prod_univ, measure_univ]
  obtain ⟨-, h2, h3⟩ := h
  have h4 : ∀ x, choiceLaw ρ {x} = ENNReal.ofReal (p x) := fun x => by
    rw [choiceLaw_apply ρ (measurableSet_singleton x), h3 x _ MeasurableSet.univ,
      lintegral_const, Measure.restrict_univ, measure_univ, mul_one]
  constructor
  · refine Measure.ext_prod_iff.2 ?_
    intro B S hB hS
    rw [Measure.prod_prod]
    have e : B ×ˢ S = ⋃ x ∈ B, {x} ×ˢ S := by
      ext ⟨x, t⟩; simp
    have e' : B = ⋃ x ∈ B, {x} := (Set.biUnion_of_singleton B).symm
    rw [e, measure_biUnion B.to_countable (fun x _ y _ hxy => ?_)
      fun x _ => (measurableSet_singleton x).prod hS]
    · conv_rhs => rw [e', measure_biUnion B.to_countable (fun x _ y _ hxy => by simpa using hxy)
        fun x _ => measurableSet_singleton x, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun x => ?_
      rw [h3 _ S hS, h4, setLIntegral_const]
    · rw [Function.onFun, Set.disjoint_left]
      rintro ⟨a, t⟩ ⟨h5, -⟩ ⟨h6, -⟩
      exact hxy (h5.symm.trans h6)
  · intro x
    rw [Measure.real, h4, ENNReal.toReal_ofReal (h2 (Classical.choice (by
      by_contra hn
      rw [not_nonempty_iff] at hn
      have : (Set.univ : Set T) = ∅ := Set.eq_empty_of_isEmpty _
      have h5 := measure_univ (μ := timeLaw ρ)
      rw [this, measure_empty] at h5
      exact zero_ne_one h5)) x)]

/-! ## The logit probability -/

/-- The logit probability `e^u / (e^u + e^(-u))`. -/
noncomputable def logitShare (u : ℝ) : ℝ := Real.exp u / (Real.exp u + Real.exp (-u))

/-- The logit probability is positive. -/
theorem logitShare_pos (u : ℝ) : 0 < logitShare u := by unfold logitShare; positivity

/-- The probabilities of the two options add up to one. -/
theorem logitShare_add_neg (u : ℝ) : logitShare u + logitShare (-u) = 1 := by
  unfold logitShare
  rw [neg_neg, add_comm (Real.exp (-u)), ← add_div, div_self (by positivity)]

/-- The logit probability is below one. -/
theorem logitShare_lt_one (u : ℝ) : logitShare u < 1 := by
  have h1 := logitShare_add_neg u
  have h2 := logitShare_pos (-u)
  linarith

/-- At `u = 0` both options have probability one half. -/
theorem logitShare_zero : logitShare 0 = 1 / 2 := by
  norm_num [logitShare]

/-- The logit probability in the form `1 / (1 + e^(-2u))`. -/
theorem logitShare_eq (u : ℝ) : logitShare u = 1 / (1 + Real.exp (-(2 * u))) := by
  have h : Real.exp (-u) = Real.exp u * Real.exp (-(2 * u)) := by
    rw [← Real.exp_add]; ring_nf
  rw [logitShare, h, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The logit probability is strictly increasing. -/
theorem strictMono_logitShare : StrictMono logitShare := fun u v huv => by
  rw [logitShare_eq, logitShare_eq]
  have : Real.exp (-(2 * v)) < Real.exp (-(2 * u)) := Real.exp_lt_exp.2 (by linarith)
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- The logit probability is a continuous function. -/
theorem continuous_logitShare : Continuous logitShare := by
  unfold logitShare
  exact Real.continuous_exp.div (by fun_prop) fun u => by positivity

/-- The difference of the two logit probabilities is the hyperbolic tangent. -/
theorem logitShare_sub_neg (u : ℝ) : logitShare u - logitShare (-u) = Real.tanh u := by
  unfold logitShare
  rw [neg_neg, add_comm (Real.exp (-u)), ← sub_div, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq,
    Real.cosh_eq]
  field_simp

end Strzalecki.ResponseTimes
