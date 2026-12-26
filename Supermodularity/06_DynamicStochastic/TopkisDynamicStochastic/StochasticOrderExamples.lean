/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Probability.Distributions.Exponential
import TopkisDynamicStochastic.StochasticOrderFamilies
import TopkisDynamicStochastic.StochasticOrderLine
import TopkisDynamicStochastic.StochasticOrderSupport

/-!
# Weibull, uniform and Bernoulli distributions (Topkis, Examples 3.9.1 and 3.9.2, p. 162)

* `example_3_9_1_a`, `example_3_9_1_b`, `example_3_9_1_c`: each family is stochastically decreasing
  and stochastically convex. The first two are stated for every family of probability measures with
  the distribution function of the book, and `weibull_exists`, `uniform_exists` show that there are
  such families; the Bernoulli family `bernoulliLaw` is given explicitly.
* `example_3_9_2`: the sum of two independent Bernoulli variables is not stochastically convex, and
  `example_3_9_2_vector`: neither is the vector of the two variables.
* `families_instance`: a stochastically supermodular family from Lemma 3.9.2.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.SupermodularFunctions

/-! ### Example 3.9.1 -/

/-- The Weibull distribution function with shape `α` and parameter `t` (Topkis, p. 162). -/
noncomputable def weibullDistribution (α t w : ℝ) : ℝ :=
  if w ≤ 0 then 0 else 1 - Real.exp (-t * w ^ α)

/-- The distribution function of the uniform distribution on `[α, α + 1/t]` (Topkis, p. 162). -/
noncomputable def uniformDistribution (α t w : ℝ) : ℝ :=
  if w ≤ α then 0 else if w ≤ α + 1 / t then t * (w - α) else 1

/-- The Bernoulli distribution function (Topkis, p. 162): the value `0` has probability `t` and the
value `1` has probability `1 - t`. -/
noncomputable def bernoulliDistribution (t w : ℝ) : ℝ := if w < 0 then 0 else if w < 1 then t else 1

/-- Exponentials of linear functions are convex. -/
theorem stoch_convexOn_exp_mul (c : ℝ) {T : Set ℝ} (hT : Convex ℝ T) :
    ConvexOn ℝ T fun t => Real.exp (-t * c) := by
  have h := (convexOn_exp.comp_linearMap ((-c) • LinearMap.id)).subset (Set.subset_univ T) hT
  refine h.congr fun t _ => ?_
  simp only [Function.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  congr 1
  ring

/-- **Example 3.9.1(a)** (Topkis, p. 162): the Weibull distributions with a fixed shape `α > 0` are
stochastically decreasing and stochastically convex in the parameter `t` on `(0, ∞)`. The proof does
not use `α > 0`, which is needed for these to be distribution functions. -/
theorem example_3_9_1_a (α : ℝ) {μ : ℝ → Measure ℝ}
    (hμ : ∀ t ∈ Set.Ioi (0 : ℝ), IsProbabilityMeasure (μ t))
    (hF : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ w, ProbabilityTheory.cdf (μ t) w = weibullDistribution α t w) :
    StochDecreasingOn μ (Set.Ioi 0) ∧ StochConvexOn μ (Set.Ioi 0) := by
  have key : ∀ w, ∀ t ∈ Set.Ioi (0 : ℝ), 1 - ProbabilityTheory.cdf (μ t) w =
      if w ≤ 0 then 1 else Real.exp (-t * w ^ α) := fun w t ht => by
    rw [hF t ht, weibullDistribution]
    split_ifs <;> ring
  constructor
  · refine (lemma_3_9_1_b_decreasing hμ).2 fun w s hs t ht hst => ?_
    dsimp only
    rw [key w s hs, key w t ht]
    split_ifs with hw
    · exact le_rfl
    · refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hst) ?_)
      exact Real.rpow_nonneg (not_le.1 hw).le _
  · refine (lemma_3_9_1_d (convex_Ioi 0) hμ).2 fun w => ?_
    refine ConvexOn.congr ?_ fun t ht => (key w t ht).symm
    split_ifs with hw
    · exact convexOn_const _ (convex_Ioi 0)
    · exact stoch_convexOn_exp_mul _ (convex_Ioi 0)

/-- There are distributions with the Weibull distribution functions, for each shape `α > 0`. -/
theorem weibull_exists {α : ℝ} (hα : 0 < α) : ∃ μ : ℝ → Measure ℝ, ∀ t ∈ Set.Ioi (0 : ℝ),
    IsProbabilityMeasure (μ t) ∧
      ∀ w, ProbabilityTheory.cdf (μ t) w = weibullDistribution α t w := by
  have h : ∀ t : ℝ, ∃ μ : Measure ℝ, t ∈ Set.Ioi (0 : ℝ) → IsProbabilityMeasure μ ∧
      ∀ w, ProbabilityTheory.cdf μ w = weibullDistribution α t w := by
    intro t
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    swap
    · exact ⟨0, fun h => absurd h ht⟩
    have ht0 : (0 : ℝ) < t := ht
    have heq : ∀ w, weibullDistribution α t w = 1 - Real.exp (-t * (max w 0) ^ α) := by
      intro w
      rw [weibullDistribution]
      split_ifs with hw
      · rw [max_eq_right hw, Real.zero_rpow hα.ne', mul_zero, Real.exp_zero, sub_self]
      · rw [max_eq_left (not_le.1 hw).le]
    refine Exists.elim (stoch_exists_law (F := weibullDistribution α t) ?_ ?_ ?_ ?_)
      fun μ hμ => ⟨μ, fun _ => hμ⟩
    · intro v w hvw
      rw [heq, heq]
      refine sub_le_sub_left (Real.exp_le_exp.2 ?_) _
      refine mul_le_mul_of_nonpos_left ?_ (neg_nonpos.2 ht0.le)
      exact Real.rpow_le_rpow (le_max_right _ _) (max_le_max hvw le_rfl) hα.le
    · rw [funext heq]
      have : Continuous fun w : ℝ => (max w 0) ^ α :=
        (Real.continuous_rpow_const hα.le).comp (continuous_id.max continuous_const)
      fun_prop
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_le_atBot 0] with w hw
      rw [weibullDistribution]
      split_ifs <;> rfl
    · have h3 : Filter.Tendsto (fun w : ℝ => 1 - Real.exp (-(t * w ^ α))) Filter.atTop
          (nhds (1 - 0)) := by
        refine tendsto_const_nhds.sub (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
        exact (tendsto_rpow_atTop hα).const_mul_atTop ht0
      rw [sub_zero] at h3
      refine h3.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 0] with w hw
      rw [heq, max_eq_left hw, neg_mul]
  choose μ hμ using h
  exact ⟨μ, fun t ht => hμ t ht⟩

/-- **Example 3.9.1(a)** (Topkis, p. 162): the exponential distributions are the case `α = 1` of the
Weibull distributions, and so they are stochastically decreasing and stochastically convex. -/
theorem example_3_9_1_a_exponential :
    (∀ t ∈ Set.Ioi (0 : ℝ), ∀ w,
      ProbabilityTheory.cdf (ProbabilityTheory.expMeasure t) w = weibullDistribution 1 t w) ∧
    StochDecreasingOn ProbabilityTheory.expMeasure (Set.Ioi 0) ∧
    StochConvexOn ProbabilityTheory.expMeasure (Set.Ioi 0) := by
  have h : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ w,
      ProbabilityTheory.cdf (ProbabilityTheory.expMeasure t) w = weibullDistribution 1 t w := by
    intro t ht w
    rw [ProbabilityTheory.cdf_expMeasure_eq ht, weibullDistribution, Real.rpow_one, neg_mul]
    rcases lt_trichotomy w 0 with hw | rfl | hw
    · simp [hw.not_ge, hw.le]
    · simp
    · simp [hw.le, hw.not_ge]
  exact ⟨h, example_3_9_1_a 1
    (fun t ht => ProbabilityTheory.isProbabilityMeasure_expMeasure ht) h⟩

/-- **Example 3.9.1(b)** (Topkis, p. 162): the uniform distributions on `[α, α + 1/t]` are
stochastically decreasing and stochastically convex in `t` on `(0, ∞)`. -/
theorem example_3_9_1_b (α : ℝ) {μ : ℝ → Measure ℝ}
    (hμ : ∀ t ∈ Set.Ioi (0 : ℝ), IsProbabilityMeasure (μ t))
    (hF : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ w, ProbabilityTheory.cdf (μ t) w = uniformDistribution α t w) :
    StochDecreasingOn μ (Set.Ioi 0) ∧ StochConvexOn μ (Set.Ioi 0) := by
  have key : ∀ w, ∀ t ∈ Set.Ioi (0 : ℝ), 1 - ProbabilityTheory.cdf (μ t) w =
      if w ≤ α then 1 else max (1 - t * (w - α)) 0 := fun w t ht => by
    have ht0 : (0 : ℝ) < t := ht
    rw [hF t ht, uniformDistribution]
    split_ifs with h1 h2
    · ring
    · rw [max_eq_left]
      have : w - α ≤ 1 / t := by linarith
      rw [le_div_iff₀ ht0] at this
      linarith
    · rw [max_eq_right, sub_self]
      have : 1 / t < w - α := by linarith
      rw [div_lt_iff₀ ht0] at this
      linarith
  constructor
  · refine (lemma_3_9_1_b_decreasing hμ).2 fun w s hs t ht hst => ?_
    dsimp only
    rw [key w s hs, key w t ht]
    split_ifs with hw
    · exact le_rfl
    · refine max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_right hst ?_) _) le_rfl
      linarith
  · refine (lemma_3_9_1_d (convex_Ioi 0) hμ).2 fun w => ?_
    refine ConvexOn.congr ?_ fun t ht => (key w t ht).symm
    split_ifs with hw
    · exact convexOn_const _ (convex_Ioi 0)
    · refine ConvexOn.sup ⟨convex_Ioi 0, fun x _ y _ a b _ _ hab => ?_⟩
        (convexOn_const _ (convex_Ioi 0))
      simp only [smul_eq_mul]
      linear_combination (-hab)

/-- There are distributions with the uniform distribution functions of Example 3.9.1(b). -/
theorem uniform_exists (α : ℝ) : ∃ μ : ℝ → Measure ℝ, ∀ t ∈ Set.Ioi (0 : ℝ),
    IsProbabilityMeasure (μ t) ∧
      ∀ w, ProbabilityTheory.cdf (μ t) w = uniformDistribution α t w := by
  have h : ∀ t : ℝ, ∃ μ : Measure ℝ, t ∈ Set.Ioi (0 : ℝ) → IsProbabilityMeasure μ ∧
      ∀ w, ProbabilityTheory.cdf μ w = uniformDistribution α t w := by
    intro t
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    swap
    · exact ⟨0, fun h => absurd h ht⟩
    have ht0 : (0 : ℝ) < t := ht
    have heq : ∀ w, uniformDistribution α t w = max 0 (min 1 (t * (w - α))) := by
      intro w
      rw [uniformDistribution]
      split_ifs with h1 h2
      · have : t * (w - α) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0.le (by linarith)
        rw [max_eq_left ((min_le_right _ _).trans this)]
      · have h3 : w - α ≤ 1 / t := by linarith
        rw [le_div_iff₀ ht0] at h3
        have h4 : 0 ≤ t * (w - α) := mul_nonneg ht0.le (by linarith)
        rw [min_eq_right (by linarith), max_eq_right h4]
      · have h3 : 1 / t < w - α := by linarith
        rw [div_lt_iff₀ ht0] at h3
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    refine Exists.elim (stoch_exists_law (F := uniformDistribution α t) ?_ ?_ ?_ ?_)
      fun μ hμ => ⟨μ, fun _ => hμ⟩
    · intro v w hvw
      rw [heq, heq]
      exact max_le_max le_rfl (min_le_min le_rfl
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hvw _) ht0.le))
    · rw [funext heq]
      fun_prop
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_le_atBot α] with w hw
      rw [uniformDistribution]
      split_ifs <;> rfl
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (α + 1 / t)] with w hw
      have : 0 < 1 / t := one_div_pos.2 ht0
      rw [uniformDistribution]
      split_ifs with h1 h2
      · linarith
      · linarith
      · rfl
  choose μ hμ using h
  exact ⟨μ, fun t ht => hμ t ht⟩

/-- The Bernoulli distribution of the book: the value `0` with probability `t`, the value `1` with
probability `1 - t`. -/
noncomputable def bernoulliLaw (t : ℝ) : Measure ℝ :=
  ENNReal.ofReal t • Measure.dirac 0 + ENNReal.ofReal (1 - t) • Measure.dirac 1

/-- For `t ∈ [0, 1]` the Bernoulli distribution is a probability measure. -/
theorem bernoulliLaw_isProbabilityMeasure {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bernoulliLaw t) := by
  refine ⟨?_⟩
  rw [bernoulliLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ,
    measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add ht.1 (sub_nonneg.2 ht.2), add_sub_cancel, ENNReal.ofReal_one]

/-- Expectation for a Bernoulli distribution. -/
theorem bernoulliLaw_integral {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (h : ℝ → ℝ) :
    ∫ w, h w ∂bernoulliLaw t = t * h 0 + (1 - t) * h 1 := by
  have h1 : ∀ x : ℝ, Integrable h (Measure.dirac x) := fun x => integrable_dirac (by simp)
  rw [bernoulliLaw, integral_add_measure ((h1 0).smul_measure ENNReal.ofReal_ne_top)
    ((h1 1).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal ht.1,
    ENNReal.toReal_ofReal (sub_nonneg.2 ht.2), smul_eq_mul, smul_eq_mul]

/-- Probability of a set for a Bernoulli distribution. -/
theorem bernoulliLaw_real {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {S : Set ℝ} (hS : MeasurableSet S) :
    (bernoulliLaw t).real S = t * S.indicator 1 0 + (1 - t) * S.indicator 1 1 := by
  rw [← integral_indicator_one hS, bernoulliLaw_integral ht]

/-- The distribution function of the Bernoulli distribution. -/
theorem bernoulliLaw_cdf {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (w : ℝ) :
    ProbabilityTheory.cdf (bernoulliLaw t) w = bernoulliDistribution t w := by
  have := bernoulliLaw_isProbabilityMeasure ht
  rw [ProbabilityTheory.cdf_eq_real, bernoulliLaw_real ht measurableSet_Iic, bernoulliDistribution]
  simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
  split_ifs <;> linarith

/-- **Example 3.9.1(c)** (Topkis, p. 162): the Bernoulli distributions are stochastically decreasing
and stochastically convex in `t` on `[0, 1]`. -/
theorem example_3_9_1_c :
    StochDecreasingOn bernoulliLaw (Set.Icc 0 1) ∧ StochConvexOn bernoulliLaw (Set.Icc 0 1) := by
  have key : ∀ S : Set ℝ, IsUpperSet S → (S.indicator 1 0 : ℝ) ≤ S.indicator 1 1 := by
    intro S hS
    by_cases h : (0 : ℝ) ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hS zero_le_one h)]
      rfl
    · rw [Set.indicator_of_notMem h]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  constructor
  · intro S hS hSm s hs t ht hst
    dsimp only
    rw [bernoulliLaw_real hs hSm, bernoulliLaw_real ht hSm]
    have := mul_le_mul_of_nonneg_left (key S hS) (sub_nonneg.2 hst)
    linarith
  · intro S _ hSm
    refine ConvexOn.congr ?_ fun t ht => (bernoulliLaw_real ht hSm).symm
    refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => ?_⟩
    simp only [smul_eq_mul]
    linear_combination (-(S.indicator 1 1 : ℝ)) * hab

/-- **Example 3.9.1(c)** (Topkis, p. 162) for any family with the Bernoulli distribution functions:
such a family consists of the measures `bernoulliLaw t`. -/
theorem example_3_9_1_c_unique {μ : ℝ → Measure ℝ}
    (hμ : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsProbabilityMeasure (μ t))
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w,
      ProbabilityTheory.cdf (μ t) w = bernoulliDistribution t w) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, μ t = bernoulliLaw t := by
  intro t ht
  have := hμ t ht
  have := bernoulliLaw_isProbabilityMeasure ht
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun w => ?_)
  rw [hF t ht, bernoulliLaw_cdf ht]

/-! ### Example 3.9.2 -/

/-- The distribution of the sum of two independent Bernoulli variables with parameter `t`. -/
noncomputable def bernoulliSumLaw (t : ℝ) : Measure ℝ :=
  ((bernoulliLaw t).prod (bernoulliLaw t)).map fun p => p.1 + p.2

/-- The distribution function `G_t` of Example 3.9.2 (Topkis, p. 162). -/
theorem example_3_9_2_cdf {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (w : ℝ) :
    ProbabilityTheory.cdf (bernoulliSumLaw t) w =
      if w < 0 then 0 else if w < 1 then t ^ 2 else if w < 2 then 2 * t - t ^ 2 else 1 := by
  have := bernoulliLaw_isProbabilityMeasure ht
  have hm : Measurable fun p : ℝ × ℝ => p.1 + p.2 := by fun_prop
  have : IsProbabilityMeasure (bernoulliSumLaw t) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hsec : ∀ x : ℝ, MeasurableSet (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Set.Iic w)) :=
    fun x => measurable_prodMk_left (hm measurableSet_Iic)
  rw [ProbabilityTheory.cdf_eq_real, bernoulliSumLaw, map_measureReal_apply hm measurableSet_Iic,
    stoch_prod_real _ _ (hm measurableSet_Iic), bernoulliLaw_integral ht,
    bernoulliLaw_real ht (hsec 0), bernoulliLaw_real ht (hsec 1)]
  classical
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_Iic, Pi.one_apply]
  norm_num
  split_ifs <;> linarith

/-- **Example 3.9.2** (Topkis, p. 162): the sum of two independent Bernoulli variables, each
stochastically decreasing and stochastically convex in `t`, is not stochastically convex, because
`1 - G_t(w) = 1 - t²` for `0 ≤ w < 1`. -/
theorem example_3_9_2 : ¬ StochConvexOn bernoulliSumLaw (Set.Icc 0 1) := by
  intro h
  have hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsProbabilityMeasure (bernoulliSumLaw t) := fun t ht => by
    have := bernoulliLaw_isProbabilityMeasure ht
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have h1 := ((lemma_3_9_1_d (convex_Icc 0 1) hp).1 h 0).2 (Set.left_mem_Icc.2 zero_le_one)
    (Set.right_mem_Icc.2 zero_le_one) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  dsimp only at h1
  rw [example_3_9_2_cdf (by norm_num), example_3_9_2_cdf (by norm_num),
    example_3_9_2_cdf (by norm_num)] at h1
  norm_num at h1

/-- **Example 3.9.2**, for the random vector (Topkis, p. 162): the vector of two independent
stochastically convex variables need not be stochastically convex. -/
theorem example_3_9_2_vector :
    ¬ StochConvexOn (fun t => (bernoulliLaw t).prod (bernoulliLaw t)) (Set.Icc 0 1) := fun h =>
  example_3_9_2 (h.map (φ := fun p : ℝ × ℝ => p.1 + p.2)
    (fun _ _ hab => add_le_add hab.1 hab.2) (by fun_prop))

/-! ### Instance of Lemma 3.9.2 -/

/-- An instance of Lemma 3.9.2: the exponential distributions with parameter `max (z₁, z₂)`, for
positive `z₁` and `z₂`, are stochastically supermodular in `(z₁, z₂)`. -/
theorem families_instance : StochSupermodularOn
    (fun z : ℝ × ℝ => ProbabilityTheory.expMeasure (max z.1 z.2)) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  obtain ⟨-, h1, h2⟩ := example_3_9_1_a_exponential
  have hZ : IsSublattice (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
    constructor
    · rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨c, d⟩ ⟨hc, hd⟩
      exact ⟨lt_max_of_lt_left (b := a) (c := c) ha, lt_max_of_lt_left (b := b) (c := d) hb⟩
    · rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨c, d⟩ ⟨hc, hd⟩
      exact ⟨lt_min (b := a) (c := c) ha hc, lt_min (b := b) (c := d) hb hd⟩
  refine lemma_3_9_2 h1 h2 hZ (t := fun z => max z.1 z.2) (fun z hz => ?_) (fun z _ w _ hzw => ?_)
    (submodularOn_iff.2 ?_)
  · exact lt_max_of_lt_left (b := z.1) (c := z.2) hz.1
  · exact max_le_max hzw.1 hzw.2
  · rintro ⟨a, b⟩ - ⟨c, d⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    rcases le_total a b with h | h <;> rcases le_total c d with h' | h' <;>
      rcases le_total a c with h'' | h'' <;> rcases le_total b d with h''' | h''' <;>
      rcases le_total b c with h4 | h4 <;> rcases le_total a d with h5 | h5 <;>
      simp [*] <;> linarith

end Topkis.DynamicStochastic
