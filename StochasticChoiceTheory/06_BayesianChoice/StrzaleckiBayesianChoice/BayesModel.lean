/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.Posterior
import StrzaleckiBayesianChoice.Experiments
import StrzaleckiRandomUtility.TieBreaking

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
