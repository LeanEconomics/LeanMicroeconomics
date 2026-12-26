/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Probability.Distributions.Gaussian.Basic
import StrzaleckiLogitMixtures.MixedLogit
import StrzaleckiDiscreteChoice.Substitution

/-!
# Random coefficients and pure characteristics

Strzalecki, *Stochastic Choice Theory*, Sections 10.6.1-10.6.3 (pp. 146-147).

* Mixed logit with attributes, `U(x, ξ) = v_ω(x, ξ_x) + ε_x`, and the random coefficient model
  `U(x, ξ) = ⟨β, ξ_x⟩ + ε_x` with random `β`, as mixtures over logits.
* If utility is quasilinear in prices, such a model is a simple IARU in the prices, so that all
  goods are gross substitutes (Section 10.6.3).
* Pure characteristics models are the limits of mixed logits as the noise goes to zero. They give
  zero demand to dominated products, while mixed logits give positive demand to every product.
* A probit with independent normal random intercepts is a probit.
-/

namespace Strzalecki.DiscreteChoice

open Filter Topology MeasureTheory ProbabilityTheory Strzalecki.RandomUtility
  Strzalecki.LogitMixtures

universe u

variable {X : Type u} [Fintype X] {E : Type*} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Mixed logit with attributes -/

/-- **Mixed logit with attributes** (Strzalecki, p. 146): `ρ(x, ξ)` is the average over `ω` of the
logit choice probabilities for the utilities `v ω y (ξ_y)`. -/
structure MixedAttributeLogit (P : Measure Ω) (v : Ω → X → E → ℝ) (ρ : AttributeSCF X E) where
  isProb : IsProbabilityMeasure P
  measurable : ∀ x e, Measurable fun ω => v ω x e
  prob_eq : ∀ ξ x, ρ.P ξ x = ∫ ω, softmax (fun y => v ω y (ξ y)) Finset.univ x ∂P

/-- The logit choice probabilities with a random utility are integrable. -/
theorem integrable_softmax [IsFiniteMeasure P] {u : Ω → X → ℝ} (hu : ∀ x, Measurable fun ω => u ω x)
    (x : X) : Integrable (fun ω => softmax (u ω) Finset.univ x) P := by
  refine Integrable.of_bound ((measurable_softmax Finset.univ x).comp
    (measurable_pi_iff.2 hu)).aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (softmax_nonneg _ _ _)]
  exact softmax_le_one _ (Finset.mem_univ x)

/-- The mixed logit with given random utilities. -/
noncomputable def mixedAttributeLogit [Nonempty X] (P : Measure Ω) [IsProbabilityMeasure P]
    (v : Ω → X → E → ℝ) (hv : ∀ x e, Measurable fun ω => v ω x e) : AttributeSCF X E where
  P ξ x := ∫ ω, softmax (fun y => v ω y (ξ y)) Finset.univ x ∂P
  nonneg ξ x := integral_nonneg fun ω => softmax_nonneg _ _ _
  sum_eq_one ξ := by
    rw [← integral_finsetSum _ fun x _ => integrable_softmax (fun y => hv y (ξ y)) x]
    simp [sum_softmax _ (Finset.univ_nonempty (α := X))]

/-- Random utilities define a mixed logit. -/
theorem mixedAttributeLogit_rep [Nonempty X] (P : Measure Ω) [IsProbabilityMeasure P]
    (v : Ω → X → E → ℝ) (hv : ∀ x e, Measurable fun ω => v ω x e) :
    MixedAttributeLogit P v (mixedAttributeLogit P v hv) :=
  ⟨inferInstance, hv, fun _ _ => rfl⟩

/-- A random utility plus independent i.i.d. TIEV shocks gives a mixture of logits. -/
theorem real_gumbel_argmaxEvent [IsProbabilityMeasure P] {u : Ω → X → ℝ}
    (hu : ∀ x, Measurable fun ω => u ω x) (x : X) :
    (P.prod (gumbelNoise X)).real
      (argmaxEvent (fun (s : Ω × (X → ℝ)) y => u s.1 y + s.2 y) Finset.univ x) =
        ∫ ω, softmax (u ω) Finset.univ x ∂P := by
  have := isProbabilityMeasure_gumbelNoise X
  have hm : MeasurableSet (argmaxEvent (fun (s : Ω × (X → ℝ)) y => u s.1 y + s.2 y)
      Finset.univ x) := measurableSet_argmaxEvent (measurable_pi_iff.2 fun y =>
    ((hu y).comp measurable_fst).add ((measurable_pi_apply y).comp measurable_snd)) _ _
  rw [← integral_indicator_one hm, integral_prod _ ((integrable_const 1).indicator hm)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  exact (integral_indicator_one (measurable_prodMk_left hm)).trans
    (shockProb_gumbel (u ω) (Finset.mem_univ x))

/-! ### Random coefficients -/

variable {n : ℕ}

/-- **The random coefficient model** (Strzalecki, p. 146): `ρ` is represented by the random utility
`U(x, ξ) = ⟨β, ξ_x⟩ + ε_x` with a random vector `β` of coefficients and i.i.d. TIEV shocks `ε` that
are independent of `β`. -/
structure RandomCoefficients (P : Measure Ω) (β : Ω → Fin n → ℝ) (ρ : AttributeSCF X _) where
  isProb : IsProbabilityMeasure P
  measurable : Measurable β
  prob_eq : ∀ ξ x, ρ.P ξ x = (P.prod (gumbelNoise X)).real
    (argmaxEvent (fun (s : Ω × (X → ℝ)) y => β s.1 ⬝ᵥ ξ y + s.2 y) Finset.univ x)

/-- **Random coefficients are a mixed logit over linear utility functions** (Strzalecki,
p. 146). -/
theorem claim_10_6_random_coefficients {β : Ω → Fin n → ℝ} (hβ : Measurable β)
    (ρ : AttributeSCF X (Fin n → ℝ)) :
    RandomCoefficients P β ρ ↔ MixedAttributeLogit P (fun ω _ e => β ω ⬝ᵥ e) ρ := by
  have hm : ∀ e : Fin n → ℝ, Measurable fun ω => β ω ⬝ᵥ e := fun e => by
    unfold dotProduct
    exact Finset.measurable_fun_sum _ fun i _ => (measurable_pi_iff.1 hβ i).mul_const _
  constructor
  · intro h
    have := h.isProb
    exact ⟨h.isProb, fun _ e => hm e, fun ξ x => (h.prob_eq ξ x).trans
      (real_gumbel_argmaxEvent (fun y => hm (ξ y)) x)⟩
  · intro h
    have := h.isProb
    exact ⟨h.isProb, hβ, fun ξ x => (h.prob_eq ξ x).trans
      (real_gumbel_argmaxEvent (fun y => hm (ξ y)) x).symm⟩

/-- Every distribution of the coefficients defines a random coefficient model. -/
theorem claim_10_6_random_coefficients_exists [Nonempty X] (P : Measure Ω)
    [IsProbabilityMeasure P] {β : Ω → Fin n → ℝ} (hβ : Measurable β) :
    ∃ ρ : AttributeSCF X (Fin n → ℝ), RandomCoefficients P β ρ := by
  have hm : ∀ (_ : X) (e : Fin n → ℝ), Measurable fun ω => β ω ⬝ᵥ e := fun _ e => by
    unfold dotProduct
    exact Finset.measurable_fun_sum _ fun i _ => (measurable_pi_iff.1 hβ i).mul_const _
  exact ⟨_, (claim_10_6_random_coefficients hβ _).2 (mixedAttributeLogit_rep P _ hm)⟩

/-- **Conditional logit is the case of deterministic coefficients** (Strzalecki, p. 146). -/
theorem claim_10_6_deterministic_coefficients (β : Fin n → ℝ)
    (ρ : AttributeSCF X (Fin n → ℝ)) : RandomCoefficients (Measure.dirac ()) (fun _ => β) ρ ↔
      ∀ ξ x, ρ.P ξ x = softmax (fun y => β ⬝ᵥ ξ y) Finset.univ x := by
  rw [claim_10_6_random_coefficients measurable_const]
  constructor
  · intro h ξ x
    rw [h.prob_eq, integral_dirac]
  · intro h
    refine ⟨inferInstance, fun _ _ => measurable_const, fun ξ x => ?_⟩
    rw [h, integral_dirac]

/-! ### No complementarities -/

/-- **Mixed logits that are quasilinear in prices are simple IARU in the prices** (Strzalecki,
p. 147): for fixed other attributes let `w ω x` be the random utility of `x` without its price. Then
the demand as a function of the prices is the quasilinear demand of a simple IARU, whose shocks
contain the heterogeneity of preferences. -/
theorem claim_10_6_mixed_is_iaru [Nonempty X] [IsProbabilityMeasure P] {w : Ω → X → ℝ}
    (hw : ∀ x, Measurable fun ω => w ω x) : ∃ (P' : Measure ((X → ℝ) × (X → ℝ)))
      (ε : (X → ℝ) × (X → ℝ) → X → ℝ) (ρ₀ : DemandSystem X), SimpleIARURep P' ε ρ₀ ∧
        ∀ p x, (priceDemand ρ₀ 0).P p x = ∫ ω, softmax (w ω - p) Finset.univ x ∂P := by
  have hw' : Measurable w := measurable_pi_iff.2 hw
  have : IsProbabilityMeasure (P.map w) :=
    (Measure.isProbabilityMeasure_map_iff hw'.aemeasurable).2 inferInstance
  have hg := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  have := isProbabilityMeasure_gumbelNoise X
  have hs := mixed_isSmooth (X := X) gumbel_absolutelyContinuous (P.map w)
  have h := simpleDemand_rep _ (measurable_mixedUtility (X := X)) hs
  refine ⟨_, _, _, h, fun p x => ?_⟩
  have hsub : Measurable fun v : X → ℝ => v - p := measurable_id.sub_const p
  have h1 := real_gumbel_argmaxEvent (P := P.map w) (u := fun v : X → ℝ => v - p)
    (measurable_pi_iff.1 hsub) x
  have h0 : ∫ v, softmax (v - p) Finset.univ x ∂(P.map w) =
      ∫ ω, softmax (w ω - p) Finset.univ x ∂P :=
    integral_map hw'.aemeasurable ((measurable_softmax Finset.univ x).comp
      hsub).aestronglyMeasurable
  rw [h0] at h1
  rw [← h1]
  refine (h.prob_eq (0 - p) x).trans (congrArg
    ((P.map w).prod (gumbelNoise X)).real (Set.ext fun s => ?_))
  simp only [argmaxEvent, Set.mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply]
  refine forall₂_congr fun y _ => ?_
  constructor <;> intro h2 <;> linarith

/-- **All goods are gross substitutes in random coefficient models** (Strzalecki, p. 147): a higher
price of `z` does not lower the demand for the other goods. -/
theorem claim_10_6_mixed_substitutes [Nonempty X] [DecidableEq X] [IsProbabilityMeasure P]
    {w : Ω → X → ℝ} (hw : ∀ x, Measurable fun ω => w ω x) (p : X → ℝ) {y z : X} (hyz : y ≠ z) :
    Monotone fun t => ∫ ω, softmax (w ω - Function.update p z t) Finset.univ y ∂P := by
  obtain ⟨P', ε, ρ₀, h, he⟩ := claim_10_6_mixed_is_iaru (P := P) hw
  have h1 := (claim_10_6_substitutes h 0 p z).1 y hyz
  simpa only [he] using h1

/-! ### Convergence of mixed logits -/

/-- If the advantage of `z` over every other good goes to infinity, its logit choice probability
goes to one. -/
theorem tendsto_softmax_one {ι : Type*} {l : Filter ι} {u : ι → X → ℝ} {z : X}
    (h : ∀ y, y ≠ z → Tendsto (fun i => u i z - u i y) l atTop) :
    Tendsto (fun i => softmax (u i) Finset.univ z) l (𝓝 1) := by
  classical
  have h1 : Tendsto (fun i => ∑ y, Real.exp (u i y - u i z)) l
      (𝓝 (∑ y, if y = z then (1 : ℝ) else 0)) := by
    refine tendsto_finsetSum _ fun y _ => ?_
    by_cases hy : y = z
    · simpa [hy] using tendsto_const_nhds
    · simp only [hy, ↓reduceIte]
      refine Real.tendsto_exp_atBot.comp ?_
      exact (tendsto_neg_atTop_atBot.comp (h y hy)).congr fun i => neg_sub _ _
  rw [Finset.sum_ite_eq' Finset.univ z, ite_eq_left (Finset.mem_univ z)] at h1
  simpa only [softmax_eq_inv, inv_one] using h1.inv₀ one_ne_zero

/-- In that case the choice probabilities of the other goods go to zero. -/
theorem tendsto_softmax_other {ι : Type*} {l : Filter ι} {u : ι → X → ℝ} {x z : X} (hxz : x ≠ z)
    (h : ∀ y, y ≠ z → Tendsto (fun i => u i z - u i y) l atTop) :
    Tendsto (fun i => softmax (u i) Finset.univ x) l (𝓝 0) := by
  classical
  have h1 : Tendsto (fun i => 1 - softmax (u i) Finset.univ z) l (𝓝 0) := by
    simpa using (tendsto_softmax_one h).const_sub 1
  refine squeeze_zero (fun i => softmax_nonneg _ _ _) (fun i => ?_) h1
  have h2 := sum_softmax (u i) (⟨z, Finset.mem_univ z⟩ : (Finset.univ : Finset X).Nonempty)
  have h3 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {x, z})
    fun y _ _ => softmax_nonneg (u i) Finset.univ y
  rw [Finset.sum_pair hxz, h2] at h3
  linarith

/-- **Convergence of mixed logits to random utility**: if for almost all `ω` the advantage of one
good goes to infinity, and `B` is the event that this good is `x`, then the mixed logit probability
of `x` goes to `P(B)`. -/
theorem tendsto_mixed_logit [IsProbabilityMeasure P] {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {u : ι → Ω → X → ℝ} (hu : ∀ i x, Measurable fun ω => u i ω x) {x : X}
    {B : Set Ω} (hB : MeasurableSet B) (h : ∀ᵐ ω ∂P, ∃ z, (ω ∈ B ↔ x = z) ∧
      ∀ y, y ≠ z → Tendsto (fun i => u i ω z - u i ω y) l atTop) :
    Tendsto (fun i => ∫ ω, softmax (u i ω) Finset.univ x ∂P) l (𝓝 (P.real B)) := by
  rw [← integral_indicator_one hB]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun i => (integrable_softmax (hu i) x).aestronglyMeasurable)
    (Eventually.of_forall fun i => Eventually.of_forall fun ω => ?_) (integrable_const 1) ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (softmax_nonneg _ _ _)]
    exact softmax_le_one _ (Finset.mem_univ x)
  · filter_upwards [h] with ω ⟨z, hz, h1⟩
    by_cases hx : x = z
    · subst hx
      rw [Set.indicator_of_mem (hz.2 rfl)]
      exact tendsto_softmax_one h1
    · rw [Set.indicator_of_notMem fun hm => hx (hz.1 hm)]
      exact tendsto_softmax_other hx h1

/-! ### Pure characteristics -/

/-- **Random utility with attributes, the pure characteristics model** (Strzalecki, p. 147): a
distribution over deterministic utility functions `U ω`, where the utility of `x` depends on its own
attributes, and ties have probability zero at every profile. -/
structure PureCharacteristics (P : Measure Ω) (U : Ω → X → E → ℝ) (ρ : AttributeSCF X E) where
  isProb : IsProbabilityMeasure P
  measurable : ∀ x e, Measurable fun ω => U ω x e
  noTies : ∀ ξ : X → E, ∀ᵐ ω ∂P, ∀ x y, x ≠ y → U ω x (ξ x) ≠ U ω y (ξ y)
  prob_eq : ∀ ξ x, ρ.P ξ x = P.real (argmaxEvent (fun ω y => U ω y (ξ y)) Finset.univ x)

/-- `ρ` has a random utility representation. -/
def HasAttributeRU (ρ : AttributeSCF X E) : Prop := ∃ (Ω : Type u) (_ : MeasurableSpace Ω)
  (P : Measure Ω) (U : Ω → X → E → ℝ), PureCharacteristics P U ρ

/-- The event that `x` is best is measurable. -/
theorem PureCharacteristics.measurableSet {U : Ω → X → E → ℝ} {ρ : AttributeSCF X E}
    (h : PureCharacteristics P U ρ) (ξ : X → E) (x : X) :
    MeasurableSet (argmaxEvent (fun ω y => U ω y (ξ y)) Finset.univ x) :=
  measurableSet_argmaxEvent (measurable_pi_iff.2 fun y => h.measurable y (ξ y)) _ _

/-- For almost all `ω` there is a unique best good. -/
theorem PureCharacteristics.exists_best {U : Ω → X → E → ℝ} {ρ : AttributeSCF X E}
    (h : PureCharacteristics P U ρ) (ξ : X → E) : ∀ᵐ ω ∂P, ∃ z, (∀ y, y ≠ z →
      U ω y (ξ y) < U ω z (ξ z)) ∧
        ∀ x, ω ∈ argmaxEvent (fun ω y => U ω y (ξ y)) Finset.univ x ↔ x = z := by
  have : Nonempty X := ρ.nonempty ξ
  filter_upwards [h.noTies ξ] with ω hω
  obtain ⟨z, -, hz⟩ := Finset.exists_max_image Finset.univ (fun y => U ω y (ξ y))
    Finset.univ_nonempty
  have h1 : ∀ y, y ≠ z → U ω y (ξ y) < U ω z (ξ z) := fun y hy =>
    lt_of_le_of_ne (hz y (Finset.mem_univ y)) (hω y z hy)
  refine ⟨z, h1, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · by_contra hne
    exact absurd (hx z (Finset.mem_univ z)) (not_le.2 (h1 x hne))
  · rintro rfl
    exact hz

/-- **Pure characteristics as the limit of vanishing noise** (Strzalecki, p. 147): if the shocks are
multiplied by `lam`, the choice probabilities of the mixed logit converge to those of the pure
characteristics model as `lam → 0`. -/
theorem claim_10_6_pure_characteristics_limit {U : Ω → X → E → ℝ} {ρ : AttributeSCF X E}
    (h : PureCharacteristics P U ρ) (ξ : X → E) (x : X) :
    Tendsto (fun lam : ℝ => ∫ ω, softmax (fun y => U ω y (ξ y) / lam) Finset.univ x ∂P) (𝓝[>] 0)
      (𝓝 (ρ.P ξ x)) := by
  have := h.isProb
  rw [h.prob_eq]
  refine tendsto_mixed_logit (u := fun (lam : ℝ) ω y => U ω y (ξ y) / lam)
    (fun lam y => (h.measurable y (ξ y)).div_const lam) (h.measurableSet ξ x) ?_
  filter_upwards [h.exists_best ξ] with ω ⟨z, h1, h2⟩
  refine ⟨z, h2 x, fun y hy => ?_⟩
  have h3 := tendsto_inv_nhdsGT_zero (𝕜 := ℝ).atTop_mul_const (sub_pos.2 (h1 y hy))
  refine h3.congr fun lam => ?_
  rw [← sub_div, div_eq_inv_mul]

/-- **Pure characteristics models give zero demand to dominated products** (Strzalecki, p. 147). -/
theorem claim_10_6_dominated_zero {U : Ω → X → E → ℝ} {ρ : AttributeSCF X E}
    (h : PureCharacteristics P U ρ) {ξ : X → E} {x y : X}
    (hd : ∀ ω, U ω x (ξ x) < U ω y (ξ y)) : ρ.P ξ x = 0 := by
  rw [h.prob_eq, show argmaxEvent (fun ω y => U ω y (ξ y)) Finset.univ x = ∅ from
    Set.eq_empty_of_forall_notMem fun ω hω => absurd (hω y (Finset.mem_univ y)) (not_le.2 (hd ω)),
    measureReal_empty]

/-- **Mixed logits give positive demand to every product**, also to dominated ones (Strzalecki,
p. 147). -/
theorem claim_10_6_dominated_positive {v : Ω → X → E → ℝ} {ρ : AttributeSCF X E}
    (h : MixedAttributeLogit P v ρ) (ξ : X → E) (x : X) : 0 < ρ.P ξ x := by
  have := h.isProb
  rw [h.prob_eq, integral_pos_iff_support_of_nonneg (fun ω => softmax_nonneg _ _ _)
    (integrable_softmax (fun y => h.measurable y (ξ y)) x)]
  have h1 : (Function.support fun ω => softmax (fun y => v ω y (ξ y)) Finset.univ x) = Set.univ :=
    Set.eq_univ_of_forall fun ω => (softmax_pos _ (Finset.mem_univ x)).ne'
  rw [h1, measure_univ]
  exact one_pos

omit [Fintype X] in
/-- **A probit with normal random intercepts is a probit** (Strzalecki, p. 146): if the intercepts
`η` and the shocks `ε` are jointly normal and independent of each other, the shocks `η + ε` of the
resulting additive random utility model are jointly normal. -/
theorem claim_10_6_probit_intercepts [Finite X] {η ε : Ω → X → ℝ} (hη : Measurable η)
    (hε : Measurable ε) (h1 : IsGaussian (P.map η)) (h2 : IsGaussian (P.map ε))
    (h3 : IndepFun η ε P) : IsGaussian (P.map (η + ε)) := by
  have := Fintype.ofFinite X
  rw [h3.map_add_eq_map_conv_map₀' hη.aemeasurable hε.aemeasurable]
  · infer_instance
  · exact IsFiniteMeasure.toSigmaFinite _
  · exact IsFiniteMeasure.toSigmaFinite _

end Strzalecki.DiscreteChoice
