/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiBayesianChoice.BayesEquivalence
import StrzaleckiBayesianChoice.NormalUpdating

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
