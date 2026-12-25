/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiBayesianChoice.Obedience
import StrzaleckiRationalInattention.Costs

/-!
# Experiments with arbitrary messages, and action recommendations

Strzalecki, *Stochastic Choice Theory*, Section 6.2.3 (pp. 87-88). The set `S` of states is finite,
the space of messages is any measurable space.

* `messageLaw p β q` is the law `p ⊕ β` of the posterior `q_m`. Choosing an experiment is the same
  as choosing a law with mean `p` (`equation_6_3`).
* `ActiveMenuRep c p v A hA r` is Definition 6.4 for one menu: the choice probabilities `r` come
  from the choice after a message of an optimal experiment. As in Chapter 5, ties may be broken
  depending on the message.
* `claim_6_2_recommendations`: if the cost is Blackwell-monotone, then the agent can restrict
  attention to experiments whose messages are the actions, and
  `claim_6_2_optimal_experiment_is_choice`: the choice probabilities are an optimal experiment.
-/

namespace Strzalecki.RationalInattention

open MeasureTheory ProbabilityTheory Filter BayesianChoice RandomUtility
open scoped ENNReal

universe u

variable {X : Type u} {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {M : Type*} [MeasurableSpace M]

/-! ### The law of the posterior -/

/-- The posterior after the message `m` as a point of `Δ(S)`. -/
noncomputable def kernelBelief (q : Kernel M S) [IsMarkovKernel q] (m : M) : beliefSet S :=
  ⟨fun s => (q m).real {s}, fun _ => measureReal_nonneg, by
    simp⟩

theorem measurable_kernelBelief (q : Kernel M S) [IsMarkovKernel q] :
    Measurable (kernelBelief q) :=
  Measurable.subtype_mk (measurable_pi_iff.2 fun s =>
    (q.measurable_coe (measurableSet_singleton s)).ennreal_toReal)

theorem expectedUtility_kernelBelief (q : Kernel M S) [IsMarkovKernel q] (v : X → S → ℝ) (m : M)
    (x : X) : expectedUtility v (kernelBelief q m) x = ∫ s, v x s ∂q m := by
  rw [integral_fintype Integrable.of_finite]
  rfl

omit [MeasurableSingletonClass S] in
theorem isProbabilityMeasure_prior (p : beliefSet S) :
    IsProbabilityMeasure (finiteLaw (p : S → ℝ)) :=
  isProbabilityMeasure_finiteLaw p.2.1 p.2.2

/-- The law `p ⊕ β` of the posterior for an arbitrary space of messages (Strzalecki, p. 85); `q` is
the posterior of the prior `p` and the experiment `β`. -/
noncomputable def messageLaw (p : beliefSet S) (β : Kernel S M) [IsMarkovKernel β]
    (q : Kernel M S) [IsMarkovKernel q] : Law S :=
  ⟨(β ∘ₘ finiteLaw (p : S → ℝ)).map (kernelBelief q), by
    have := isProbabilityMeasure_prior p
    exact (Measure.isProbabilityMeasure_map_iff (measurable_kernelBelief q).aemeasurable).2
      inferInstance⟩

theorem expect_messageLaw (p : beliefSet S) (β : Kernel S M) [IsMarkovKernel β] (q : Kernel M S)
    [IsMarkovKernel q] {φ : (S → ℝ) → ℝ} (h : ContinuousOn φ (beliefSet S)) :
    expect (messageLaw p β q) φ = ∫ m, φ (kernelBelief q m) ∂(β ∘ₘ finiteLaw (p : S → ℝ)) :=
  integral_map (measurable_kernelBelief q).aemeasurable
    (continuous_restrict h).aestronglyMeasurable

/-- **The martingale property** for arbitrary messages: `p ⊕ β` has the mean `p`. -/
theorem barycenter_messageLaw (p : beliefSet S) (β : Kernel S M) [IsMarkovKernel β]
    (q : Kernel M S) [IsMarkovKernel q] (h : IsPosterior (finiteLaw (p : S → ℝ)) β q) :
    barycenter (messageLaw p β q) = p := by
  classical
  have := isProbabilityMeasure_prior p
  funext s
  have h1 := claim_5_1_martingale_integral h (f := Set.indicator {s} 1) Integrable.of_finite
  simp only [integral_indicator_one (measurableSet_singleton s)] at h1
  rw [barycenter, expect_messageLaw p β q (continuousOn_coord s)]
  exact h1.trans (finiteLaw_real_singleton p.2.1 s)

/-- The value of the information of an experiment, equation (6.1) for arbitrary messages. -/
theorem informedValue_messageLaw (p : beliefSet S) (β : Kernel S M) [IsMarkovKernel β]
    (q : Kernel M S) [IsMarkovKernel q] (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty) :
    informedValue v A hA (messageLaw p β q) =
      ∫ m, A.sup' hA (fun x => ∫ s, v x s ∂q m) ∂(β ∘ₘ finiteLaw (p : S → ℝ)) := by
  rw [informedValue, expect_messageLaw p β q (continuous_menuValue v A hA).continuousOn]
  simp only [menuValue]
  refine integral_congr_ae (Eventually.of_forall fun m => ?_)
  exact Finset.sup'_congr hA rfl fun x _ => expectedUtility_kernelBelief q v m x

/-- For finitely many messages the law is `experimentLaw`. -/
theorem messageLaw_finite {M : Type*} [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
    (p : beliefSet S) {b : S → M → ℝ} (hb : IsExperiment b)
    (h1 : IsMarkovKernel (experimentKernel b))
    (h2 : IsMarkovKernel (experimentKernel (BayesianChoice.posterior (p : S → ℝ) b))) :
    messageLaw p (experimentKernel b) (experimentKernel (BayesianChoice.posterior (p : S → ℝ) b)) =
      experimentLaw p b hb := by
  have := isProbabilityMeasure_prior p
  refine law_ext fun φ hφ => ?_
  have hq : ∀ m, (kernelBelief (experimentKernel (BayesianChoice.posterior (p : S → ℝ) b)) m :
      S → ℝ) = BayesianChoice.posterior (p : S → ℝ) b m := fun m => funext fun s =>
    finiteLaw_real_singleton (posterior_mem p.2 fun s => (hb s).1 m).1 s
  rw [expect_messageLaw p _ _ hφ, expect_experimentLaw p hb hφ]
  simp only [hq]
  obtain ⟨C, hC⟩ := (isCompact_beliefSet S).exists_bound_of_continuousOn hφ
  rw [← integral_message (C := C) (measurable_of_finite _) fun m =>
    hC _ (posterior_mem p.2 fun s => (hb s).1 m), integral_finiteLaw p.2]
  simp only [experimentKernel_apply, integral_finiteLaw (hb _), messageProb_eq, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun s _ => (mul_assoc _ _ _).symm

/-- **Every law with the mean `p` is the law of an experiment for the prior `p`** (Strzalecki,
p. 87): the message is the belief itself. -/
theorem claim_6_2_every_law {S : Type u} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {p : beliefSet S} {μ : Law S} (h : barycenter μ = p) :
    ∃ (M : Type u) (_ : MeasurableSpace M) (β : Kernel S M) (q : Kernel M S)
      (_ : IsMarkovKernel β) (_ : IsMarkovKernel q),
        IsPosterior (finiteLaw (p : S → ℝ)) β q ∧ messageLaw p β q = μ := by
  classical
  have hK := isMarkovKernel_beliefKernel S
  let j : beliefSet S → ProbabilityMeasure S := fun q =>
    ⟨finiteLaw (q : S → ℝ), isProbabilityMeasure_prior q⟩
  have hj : Measurable j := by
    refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun E hE => ?_)
    have h1 : ∀ q : beliefSet S, finiteLaw (q : S → ℝ) E =
        ∑ s, ENNReal.ofReal ((q : S → ℝ) s) * Measure.dirac s E := fun q => by
      simp [finiteLaw]
    simp only [h1]
    exact Finset.measurable_sum _ fun s _ => (ENNReal.measurable_ofReal.comp
      ((measurable_pi_apply s).comp measurable_subtype_coe)).mul_const _
  let μ' : Measure (ProbabilityMeasure S) := (μ : Measure (beliefSet S)).map j
  have hμ' : IsProbabilityMeasure μ' :=
    (Measure.isProbabilityMeasure_map_iff hj.aemeasurable).2 inferInstance
  have hprior : beliefKernel S ∘ₘ μ' = finiteLaw (p : S → ℝ) := by
    have := isProbabilityMeasure_prior p
    refine Measure.ext_of_singleton fun s => ?_
    have h1 : Measurable fun q : ProbabilityMeasure S => (q : Measure S) {s} :=
      (beliefKernel S).measurable_coe (measurableSet_singleton s)
    have h2 : (beliefKernel S ∘ₘ μ') {s} = ∫⁻ q : ProbabilityMeasure S, (q : Measure S) {s} ∂μ' :=
      Measure.bind_apply (measurableSet_singleton s) (beliefKernel S).aemeasurable
    have h3 : ∀ q : beliefSet S, finiteLaw (q : S → ℝ) {s} = ENNReal.ofReal ((q : S → ℝ) s) := by
      intro q
      have := isProbabilityMeasure_prior q
      rw [← finiteLaw_real_singleton q.2.1 s, ofReal_measureReal]
    rw [h2, lintegral_map h1 hj, h3, ← h]
    refine (lintegral_congr fun q => h3 q).trans ?_
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_law μ (continuousOn_coord s))
      (Eventually.of_forall fun q => q.2.1 s)).symm
  obtain ⟨β, hβ, h1, h2⟩ := claim_5_1_every_measure μ'
  rw [hprior] at h1 h2
  refine ⟨ProbabilityMeasure S, inferInstance, β, beliefKernel S, hβ, hK, h2, ?_⟩
  refine law_ext fun φ hφ => ?_
  have h5 : Measurable fun m => φ (kernelBelief (beliefKernel S) m) :=
    (continuous_restrict hφ).measurable.comp (measurable_kernelBelief _)
  rw [expect_messageLaw p _ _ hφ, h1, integral_map hj.aemeasurable h5.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  have h4 : kernelBelief (beliefKernel S) (j q) = q := Subtype.ext (funext fun s =>
    finiteLaw_real_singleton q.2.1 s)
  dsimp only
  rw [h4]

/-- **Equation (6.3)** (Strzalecki, p. 87): choosing an experiment for the prior `p` is the same as
choosing a distribution over posteriors with the mean `p`; the two problems have the same feasible
laws, so the same maximum. -/
theorem equation_6_3 {S : Type u} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (p : beliefSet S) : {μ : Law S | ∃ (M : Type u) (_ : MeasurableSpace M) (β : Kernel S M)
      (q : Kernel M S) (_ : IsMarkovKernel β) (_ : IsMarkovKernel q),
        IsPosterior (finiteLaw (p : S → ℝ)) β q ∧ messageLaw p β q = μ} =
      {μ | barycenter μ = p} := by
  ext μ
  constructor
  · rintro ⟨M, _, β, q, _, _, h, rfl⟩
    exact barycenter_messageLaw p β q h
  · exact fun h => claim_6_2_every_law h

/-! ### Gluing messages together -/

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- **Jensen's inequality with weights**: if the messages are glued together with the weights `σ`,
where `w` is the total weight and `r` the average belief, then a convex function decreases. -/
theorem glue_le {P : Measure M} [IsProbabilityMeasure P] {b : M → beliefSet S} (hb : Measurable b)
    {σ : M → ℝ} (hσ : Measurable σ) (h0 : ∀ m, 0 ≤ σ m) (h1 : ∀ m, σ m ≤ 1) {r : S → ℝ}
    (hr : ∀ s, (∫ m, σ m ∂P) * r s = ∫ m, σ m * (b m : S → ℝ) s ∂P) {φ : (S → ℝ) → ℝ}
    (hφ : ConvexOn ℝ (beliefSet S) φ) (hc : ContinuousOn φ (beliefSet S)) :
    (∫ m, σ m ∂P) * φ r ≤ ∫ m, σ m * φ (b m) ∂P := by
  have hint : Integrable σ P := Integrable.of_bound hσ.aestronglyMeasurable 1
    (Eventually.of_forall fun m => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 m)]; exact h1 m)
  rcases (integral_nonneg h0 : 0 ≤ ∫ m, σ m ∂P).eq_or_lt with hw | hw
  · have h2 : σ =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg h0 hint).1 hw.symm
    have h3 : ∫ m, σ m * φ (b m) ∂P = 0 := integral_eq_zero_of_ae (h2.mono fun m hm => by
      simp only [hm, Pi.zero_apply, zero_mul])
    rw [← hw, zero_mul, h3]
  set ν : Measure M := P.withDensity fun m => ENNReal.ofReal (σ m) with hν
  have hchange : ∀ g : M → ℝ, ∫ m, g m ∂ν = ∫ m, σ m * g m ∂P := by
    intro g
    rw [hν, integral_withDensity_eq_integral_toReal_smul hσ.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (Eventually.of_forall fun m => by
      simp only [ENNReal.toReal_ofReal (h0 m), smul_eq_mul])
  have huniv : ν Set.univ = ENNReal.ofReal (∫ m, σ m ∂P) := by
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall h0)]
  have hfin : IsFiniteMeasure ν := ⟨by rw [huniv]; exact ENNReal.ofReal_lt_top⟩
  have hne : NeZero ν := ⟨fun h => by
    rw [h, Measure.coe_zero, Pi.zero_apply] at huniv
    exact (ENNReal.ofReal_pos.2 hw).ne huniv⟩
  have hreal : ν.real Set.univ = ∫ m, σ m ∂P := by
    rw [measureReal_def, huniv, ENNReal.toReal_ofReal hw.le]
  have hbound : ∀ {ψ : (S → ℝ) → ℝ}, ContinuousOn ψ (beliefSet S) →
      Integrable (fun m => ψ (b m)) ν := by
    intro ψ hψ
    obtain ⟨C, hC⟩ := (isCompact_beliefSet S).exists_bound_of_continuousOn hψ
    exact Integrable.of_bound ((continuous_restrict hψ).measurable.comp hb).aestronglyMeasurable C
      (Eventually.of_forall fun m => hC _ (b m).2)
  have hbi : Integrable (fun m => (b m : S → ℝ)) ν :=
    Integrable.of_eval fun s => hbound (continuousOn_coord s)
  have h2 := hφ.map_average_le (μ := ν) hc (isCompact_beliefSet S).isClosed
    (Eventually.of_forall fun m => (b m).2) hbi (hbound hc)
  have h3 : ⨍ m, (b m : S → ℝ) ∂ν = r := by
    funext s
    rw [average_eq, Pi.smul_apply, eval_integral (fun s => hbound (continuousOn_coord s)) s,
      hchange, ← hr, hreal, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul]
  rw [h3, average_eq, hchange, hreal, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hw, mul_comm] at h2
  exact h2

variable {p : beliefSet S} {β : Kernel S M} {q : Kernel M S} {v : X → S → ℝ} {A : Finset X}
  {σ : M → X → ℝ} {r : S → X → ℝ}

/-- The choice probabilities on the menu `A` as an experiment whose messages are the alternatives:
the **action recommendations** (Strzalecki, p. 88). -/
def recommendation (A : Finset X) (r : S → X → ℝ) (s : S) (x : A) : ℝ := r s x

omit [Fintype S] [MeasurableSingletonClass S] in
theorem isExperiment_of_bayesMenuRep {P : Measure S} (h : BayesMenuRep P β q v A σ r) :
    IsExperiment (recommendation A r) := by
  have := h.experiment
  refine fun s => ⟨fun x => ?_, ?_⟩
  · rw [recommendation, h.choice s x x.2]
    exact integral_nonneg fun m => h.nonneg m x x.2
  · have h1 : ∀ x ∈ A, Integrable (fun m => σ m x) (β s) := fun x hx =>
      Integrable.of_bound (h.measurable_strategy x hx).aestronglyMeasurable 1
        (Eventually.of_forall fun m => by
          rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg m x hx)]
          exact h.strategy_le_one m hx)
    have h2 : ∑ x : A, recommendation A r s x = ∑ x ∈ A, r s x := Finset.sum_coe_sort A (r s)
    rw [h2, Finset.sum_congr rfl fun x hx => h.choice s x hx, ← integral_finsetSum A h1]
    simp [h.sum_eq_one]

/-- **The recommendations are less informative than the original messages** (Strzalecki, p. 88):
"gluing messages together makes it less informative". -/
theorem claim_6_2_glued_less_informative [IsMarkovKernel β] [IsMarkovKernel q]
    (h : BayesMenuRep (finiteLaw (p : S → ℝ)) β q v A σ r) :
    MoreInformative (messageLaw p β q)
      (experimentLaw p (recommendation A r) (isExperiment_of_bayesMenuRep h)) := by
  classical
  have := isProbabilityMeasure_prior p
  have hr := isExperiment_of_bayesMenuRep h
  intro φ hφ hc
  rw [expect_messageLaw p β q hc, expect_experimentLaw p hr hc]
  obtain ⟨C, hC⟩ := (isCompact_beliefSet S).exists_bound_of_continuousOn hc
  have hm : Measurable fun m => φ (kernelBelief q m) :=
    (continuous_restrict hc).measurable.comp (measurable_kernelBelief q)
  have hint : ∀ x ∈ A, Integrable (fun m => σ m x * φ (kernelBelief q m))
      (β ∘ₘ finiteLaw (p : S → ℝ)) := fun x hx =>
    Integrable.of_bound ((h.measurable_strategy x hx).mul hm).aestronglyMeasurable (1 * C)
      (Eventually.of_forall fun m => by
        rw [norm_mul]
        refine mul_le_mul ?_ (hC _ (kernelBelief q m).2) (norm_nonneg _) zero_le_one
        rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg m x hx)]
        exact h.strategy_le_one m hx)
  have h1 : ∫ m, φ (kernelBelief q m) ∂(β ∘ₘ finiteLaw (p : S → ℝ)) =
      ∑ x : A, ∫ m, σ m x * φ (kernelBelief q m) ∂(β ∘ₘ finiteLaw (p : S → ℝ)) := by
    rw [← integral_finsetSum _ fun (x : A) _ => hint x x.2]
    refine integral_congr_ae (Eventually.of_forall fun m => ?_)
    dsimp only
    rw [← Finset.sum_mul, Finset.sum_coe_sort A (σ m), h.sum_eq_one, one_mul]
  rw [h1]
  refine Finset.sum_le_sum fun x _ => ?_
  have h2 : ∫ m, σ m x ∂(β ∘ₘ finiteLaw (p : S → ℝ)) =
      messageProb (p : S → ℝ) (recommendation A r) x := by
    have h3 := h.integral_choice x.2 (f := fun _ => 1) Integrable.of_finite
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h3
    rw [← h3, integral_finiteLaw p.2]
    rfl
  rw [← h2]
  refine glue_le (measurable_kernelBelief q) (h.measurable_strategy x x.2)
    (fun m => h.nonneg m x x.2) (fun m => h.strategy_le_one m x.2) (fun s => ?_) hφ hc
  rw [h2, messageProb_mul_posterior p.2.1 fun s => (hr s).1 x]
  have h3 := h.integral_choice x.2 (f := Set.indicator {s} 1) Integrable.of_finite
  simp only [integral_indicator_one (measurableSet_singleton s)] at h3
  refine Eq.trans ?_ h3
  rw [integral_finiteLaw p.2, Finset.sum_eq_single s]
  · simp [recommendation]
  · intro s' _ hs
    simp [hs]
  · exact fun hs => absurd (Finset.mem_univ s) hs

/-- **The recommendations lead to the same expected utility** (Strzalecki, p. 88). -/
theorem claim_6_2_glued_value [IsMarkovKernel β] [IsMarkovKernel q]
    (h : BayesMenuRep (finiteLaw (p : S → ℝ)) β q v A σ r) (hA : A.Nonempty) :
    informedValue v A hA (experimentLaw p (recommendation A r) (isExperiment_of_bayesMenuRep h)) =
      informedValue v A hA (messageLaw p β q) := by
  rw [informedValue_messageLaw, claim_5_1_glued_utility p.2 h hA, claim_6_2_value_forms]
  rfl

/-- **The agent can restrict attention to action recommendations** (Strzalecki, p. 88): if `c` is
Blackwell-monotone, then for every experiment `β` there is one with messages in `A` that gives at
least the same value minus cost, and it is optimal to follow its recommendations. So
`max_{β ∈ E} V^A_p(β) - c(p ⊕ β) = max_{β ∈ R} V^A_p(β) - c(p ⊕ β)`. -/
theorem claim_6_2_recommendations {c : CostFunction S} (hc : BlackwellMonotone c)
    [IsMarkovKernel β] [IsMarkovKernel q] (hq : IsPosterior (finiteLaw (p : S → ℝ)) β q)
    (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty) :
    ∃ (r : S → X → ℝ) (hr : IsExperiment (recommendation A r)), Obedience (p : S → ℝ) v A r ∧
      netValue (informedValue v A hA (messageLaw p β q)) (c (messageLaw p β q)) ≤
        netValue (informedValue v A hA (experimentLaw p (recommendation A r) hr))
          (c (experimentLaw p (recommendation A r) hr)) := by
  classical
  have := isProbabilityMeasure_prior p
  let U : M → X → ℝ := fun m x => ∫ s, v x s ∂q m
  have hU : Measurable U := measurable_pi_iff.2 fun x =>
    ((measurable_of_finite (v x)).stronglyMeasurable.integral_kernel (κ := q)).measurable
  have h : BayesMenuRep (finiteLaw (p : S → ℝ)) β q v A (fun m => uniformChoice (U m) A)
      fun s x => ∫ m, uniformChoice (U m) A x ∂β s :=
    ⟨this, inferInstance, inferInstance, hq, fun _ _ => measurable_of_finite _,
      fun _ _ => Integrable.of_finite, fun x _ => measurable_uniformChoice hU A x,
      fun m x _ => uniformChoice_nonneg _ _ _, fun m => sum_uniformChoice _ hA,
      fun s x _ y hy => Eventually.of_forall fun m hm => by
        by_contra hn
        have h1 : x ∉ maximizers (U m) A := fun hx => hn ((mem_maximizers.1 hx).2 y hy)
        rw [uniformChoice, ite_eq_right h1] at hm
        exact lt_irrefl _ hm, fun _ _ _ => rfl⟩
  refine ⟨_, isExperiment_of_bayesMenuRep h, h.obedience p.2, ?_⟩
  rw [claim_6_2_glued_value h hA]
  exact netValue_anti (hc _ _ (claim_6_2_glued_less_informative h))

/-! ### Definition 6.4 for one menu -/

/-- **Definition 6.4 for one menu** (Strzalecki, p. 87): the choice probabilities `r s x` on the
menu `A` are those of an agent with the prior `p` and the utility `v` who solves (6.3) for the
cost `c`,
observes the message and chooses optimally. Ties are broken depending on the message. -/
def ActiveMenuRep (c : CostFunction S) (p : beliefSet S) (v : X → S → ℝ) (A : Finset X)
    (hA : A.Nonempty) (r : S → X → ℝ) : Prop :=
  ∃ (M : Type u) (_ : MeasurableSpace M) (β : Kernel S M) (q : Kernel M S)
    (_ : IsMarkovKernel β) (_ : IsMarkovKernel q) (σ : M → X → ℝ),
      BayesMenuRep (finiteLaw (p : S → ℝ)) β q v A σ r ∧
        IsOptimalLaw c v A hA p (messageLaw p β q)

/-- **An optimal experiment is equal to the state-dependent stochastic choice function**
(Strzalecki, p. 88): if `c` is Blackwell-monotone and the choice probabilities `r` have an active
learning representation on `A`, then `r` itself, as an experiment, is optimal, and it satisfies
Obedience. -/
theorem claim_6_2_optimal_experiment_is_choice {c : CostFunction S} (hc : BlackwellMonotone c)
    {hA : A.Nonempty} (h : ActiveMenuRep c p v A hA r) :
    ∃ hr : IsExperiment (recommendation A r), Obedience (p : S → ℝ) v A r ∧
      IsOptimalLaw c v A hA p (experimentLaw p (recommendation A r) hr) := by
  obtain ⟨M, _, β, q, _, _, σ, h1, h2⟩ := h
  refine ⟨isExperiment_of_bayesMenuRep h1, h1.obedience p.2, barycenter_experimentLaw p _,
    fun ν hν => (h2.2 ν hν).trans ?_⟩
  rw [claim_6_2_glued_value h1 hA]
  exact netValue_anti (hc _ _ (claim_6_2_glued_less_informative h1))

/-- Conversely, optimal recommendations that satisfy Obedience are an active learning
representation. As in Proposition 5.6 the prior has full support. -/
theorem activeMenuRep_of_recommendation {c : CostFunction S} (hp : FullSupport p)
    {hA : A.Nonempty} (hr : IsExperiment (recommendation A r)) (ho : Obedience (p : S → ℝ) v A r)
    (h : IsOptimalLaw c v A hA p (experimentLaw p (recommendation A r) hr)) :
    ActiveMenuRep c p v A hA r := by
  classical
  have hpr := isProbabilityMeasure_prior p
  let _ : MeasurableSpace A := ⊤
  have : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  set b := recommendation A r with hb
  have hq : ∀ x : A, BayesianChoice.posterior (p : S → ℝ) b x ∈ beliefSet S := fun x =>
    posterior_mem p.2 fun s => (hr s).1 x
  have h1 := isMarkovKernel_experimentKernel hr
  have h2 := isMarkovKernel_experimentKernel hq
  have hE : ∀ (x : A) y, ∫ s, v y s ∂experimentKernel (BayesianChoice.posterior (p : S → ℝ) b) x =
      expectedUtility v (BayesianChoice.posterior (p : S → ℝ) r x) y := fun x y =>
    integral_finiteLaw (hq x) _
  refine ⟨A, ⊤, experimentKernel b, experimentKernel (BayesianChoice.posterior (p : S → ℝ) b), h1,
    h2, fun m x => if x = m then 1 else 0, ⟨hpr, h1, h2, isPosterior_finite p.2 hr,
      fun _ _ => measurable_of_finite _, fun _ _ => Integrable.of_finite,
      fun _ _ => measurable_from_top, fun m x _ => ?_, fun m => ?_,
      fun s x _ y hy => ae_finiteLaw (hr s) fun m hm hx => ?_, fun s x hx => ?_⟩, ?_⟩
  · split_ifs
    · exact zero_le_one
    · exact le_rfl
  · rw [Finset.sum_ite_eq' A, ite_eq_left m.2]
  · have h3 : x = m := by
      by_contra hn
      rw [ite_eq_right hn] at hx
      exact lt_irrefl _ hx
    rw [hE, hE, h3]
    refine ho m m.2 ?_ y hy
    exact Finset.sum_pos' (fun s _ => mul_nonneg (p.2.1 s) ((hr s).1 m))
      ⟨s, Finset.mem_univ s, mul_pos (hp s) hm⟩
  · rw [experimentKernel_apply, integral_finiteLaw (hr s)]
    simp only [hb, recommendation]
    rw [Finset.sum_coe_sort A fun m => r s m * if x = m then 1 else 0]
    simp [hx]
  · rw [messageLaw_finite p hr h1 h2]
    exact h

end Strzalecki.RationalInattention
