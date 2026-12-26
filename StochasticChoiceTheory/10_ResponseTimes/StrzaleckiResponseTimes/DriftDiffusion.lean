/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiResponseTimes.TimeDependentDDM
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# The drift-diffusion model

Strzalecki, *Stochastic Choice Theory*, Section 9.4 (pp. 126-128).

* `IsDDM`: **Definition 9.6**, the drift-diffusion model with a constant boundary;
* `theorem_9_7`: the gambler's ruin theorem: parameters unique up to a common positive multiple,
  `ρ` a product measure, logit choice probabilities, and `E τ = (b / δ) tanh (b δ / σ²)`;
* `isDDM_exists`: every `δ`, `σ > 0`, `b > 0` has exactly one `ρ`;
* the claims on pp. 127-128: the link with the Wald model, the vacuity of the definition for a
  general process, the chronometric and the psychometric function, and choice tasks.

**Departure.** The formula for `E τ` is `0 / 0` at `δ = 0`. There the mean time is `b² / σ²`,
which is also the limit of the formula (`claim_9_4_mean_time_limit`).
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- **Definition 9.6** (Strzalecki, p. 126). The probability distribution `ρ` on `{ℓ, r} × [0, ∞)`
has a drift-diffusion representation, `ρ ∼ DDM(δ, σ, b)`: `σ, b > 0`, and `ρ` is induced by the
constant boundary `b` and the signal `M t = t δ + σ B t`. -/
def IsDDM (ρ : Measure (Bool × ℝ≥0)) (δ σ b : ℝ) : Prop :=
  0 < σ ∧ 0 < b ∧ IsDDMPlus ρ δ σ fun _ => b

/-! ## The function `tanh x / x` -/

/-- The function `tanh x / x`, with its limit `1` at `x = 0`. -/
noncomputable def tanhRatio (x : ℝ) : ℝ := if x = 0 then 1 else Real.tanh x / x

/-- The function `tanh x / x` is positive. -/
theorem tanhRatio_pos (x : ℝ) : 0 < tanhRatio x := by
  unfold tanhRatio
  split_ifs with h
  · exact one_pos
  · rcases lt_or_gt_of_ne h with h1 | h1
    · refine div_pos_of_neg_of_neg ?_ h1
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_neg_of_neg_of_pos (Real.sinh_neg_iff.2 h1) (Real.cosh_pos x)
    · refine div_pos ?_ h1
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.2 h1) (Real.cosh_pos x)

/-- The function `tanh x / x` depends on `|x|` only. -/
theorem tanhRatio_abs (x : ℝ) : tanhRatio |x| = tanhRatio x := by
  rcases abs_choice x with h | h
  · rw [h]
  · rw [h]
    simp only [tanhRatio, neg_eq_zero, Real.tanh_neg, neg_div_neg_eq]

/-- The derivative of the hyperbolic tangent. -/
theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have e : Real.sinh / Real.cosh = Real.tanh := by
    funext y; rw [Pi.div_apply, Real.tanh_eq_sinh_div_cosh]
  rw [e] at h
  convert! h using 1
  rw [← Real.cosh_sq_sub_sinh_sq x]
  ring

/-- The function `tanh x / x` tends to `1` at zero. -/
theorem tendsto_tanh_div : Tendsto (fun x => Real.tanh x / x) (𝓝[≠] 0) (𝓝 1) := by
  have h := hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_tanh 0)
  simp only [zero_add, Real.tanh_zero, sub_zero, smul_eq_mul, Real.cosh_zero] at h
  norm_num at h
  exact h.congr fun x => by ring

/-- The function `tanhRatio` is continuous at zero. -/
theorem continuousAt_tanhRatio_zero : ContinuousAt tanhRatio 0 := by
  rw [continuousAt_iff_punctured_nhds]
  have e : tanhRatio 0 = 1 := by simp [tanhRatio]
  rw [e]
  refine tendsto_tanh_div.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (ite_eq_right hx).symm

/-- The function `tanh x / x` is strictly decreasing for `x ≥ 0`. -/
theorem strictAntiOn_tanhRatio : StrictAntiOn tanhRatio (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) ?_ ?_
  · intro x hx
    rcases eq_or_lt_of_le (Set.mem_Ici.1 hx) with rfl | h
    · exact continuousAt_tanhRatio_zero.continuousWithinAt
    · refine ContinuousAt.continuousWithinAt ?_
      have h1 : ContinuousAt (fun x => Real.tanh x / x) x :=
        (hasDerivAt_tanh x).continuousAt.div continuousAt_id h.ne'
      refine h1.congr ?_
      filter_upwards [lt_mem_nhds h] with y hy
      exact (ite_eq_right hy.ne').symm
  · intro x hx
    rw [interior_Ici] at hx
    have h : 0 < x := hx
    have h1 := (hasDerivAt_tanh x).div (hasDerivAt_id x) h.ne'
    have h2 : HasDerivAt tanhRatio ((1 / Real.cosh x ^ 2 * x - Real.tanh x * 1) / x ^ 2) x := by
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds h] with y hy
      exact ite_eq_right hy.ne'
    rw [h2.deriv]
    refine div_neg_of_neg_of_pos ?_ (by positivity)
    have h3 := Real.cosh_pos x
    have h4 : x < Real.sinh x * Real.cosh x := by
      have h5 : 2 * x < Real.sinh (2 * x) := Real.self_lt_sinh_iff.2 (by linarith)
      rw [Real.sinh_two_mul] at h5
      linarith
    rw [Real.tanh_eq_sinh_div_cosh, mul_one, sub_neg, one_div_mul_eq_div,
      div_lt_div_iff₀ (by positivity) h3]
    nlinarith [mul_lt_mul_of_pos_right h4 h3]

/-- The function `tanh x / x` is strictly decreasing in `|x|`. -/
theorem tanhRatio_lt {x y : ℝ} (h : |x| < |y|) : tanhRatio y < tanhRatio x := by
  rw [← tanhRatio_abs x, ← tanhRatio_abs y]
  exact strictAntiOn_tanhRatio (abs_nonneg x) (abs_nonneg y) h

/-- The mean hitting time in terms of `tanh x / x`. -/
theorem meanHit_eq (θ a : ℝ) : meanHit θ a = a ^ 2 * tanhRatio (θ * a) := by
  unfold meanHit tanhRatio
  by_cases hθ : θ = 0
  · simp [hθ]
  · by_cases ha : a = 0
    · simp [ha]
    · rw [ite_eq_right hθ, ite_eq_right (mul_ne_zero hθ ha)]
      field_simp

/-! ## The four parts of Theorem 9.7 -/

/-- The mean response time of `DDM(δ, σ, b)`: `(b / δ) tanh (b δ / σ²)`, and `b² / σ²` if
`δ = 0`. -/
noncomputable def ddmMeanTime (δ σ b : ℝ) : ℝ :=
  if δ = 0 then b ^ 2 / σ ^ 2 else b / δ * Real.tanh (b * δ / σ ^ 2)

/-- The mean response time in terms of `tanh x / x`. -/
theorem ddmMeanTime_eq {σ : ℝ} (hσ : 0 < σ) (δ b : ℝ) :
    ddmMeanTime δ σ b = (b / σ) ^ 2 * tanhRatio (δ * b / σ ^ 2) := by
  have e : δ / σ * (b / σ) = δ * b / σ ^ 2 := by field_simp
  rw [← e, ← meanHit_eq]
  unfold ddmMeanTime meanHit
  by_cases hδ : δ = 0
  · simp [hδ, div_pow]
  · rw [ite_eq_right hδ, ite_eq_right (div_ne_zero hδ hσ.ne'), e, mul_comm b δ]
    congr 1
    field_simp

variable {ρ : Measure (Bool × ℝ≥0)} {δ σ b : ℝ}

/-- **Theorem 9.7, choice probabilities** (Strzalecki, p. 127). The conditional choice
probabilities are logit in `δ b / σ²`, whatever the response time. -/
theorem theorem_9_7_choice (h : IsDDM ρ δ σ b) :
    IsChoiceGiven ρ fun _ x => ddmChoice δ σ (fun _ => b) 0 x :=
  theorem_9_9 h.1 continuous_const h.2.1 (fun _ => h.2.1.le) h.2.2

/-- **Theorem 9.7, product measure** (Strzalecki, p. 127). Choice and response time are
independent, and the probability of `ℓ` is `e^(δ b / σ²) / (e^(δ b / σ²) + e^(-δ b / σ²))`. -/
theorem theorem_9_7_product (h : IsDDM ρ δ σ b) :
    ρ = (choiceLaw ρ).prod (timeLaw ρ) ∧
      (choiceLaw ρ).real {true} = logitShare (δ * b / σ ^ 2) ∧
      (choiceLaw ρ).real {false} = logitShare (-(δ * b / σ ^ 2)) := by
  have hρ := h.2.2.1
  obtain ⟨h1, h2⟩ := isChoiceGiven_const (theorem_9_7_choice h)
  exact ⟨h1, by simpa [ddmChoice] using h2 true, by simpa [ddmChoice] using h2 false⟩

/-- **Theorem 9.7, mean time** (Strzalecki, p. 127). The response time is integrable, with mean
`(b / δ) tanh (b δ / σ²)`, or `b² / σ²` if `δ = 0`. -/
theorem theorem_9_7_mean (h : IsDDM ρ δ σ b) :
    Integrable (fun t : ℝ≥0 => (t : ℝ)) (timeLaw ρ) ∧
      ∫ t : ℝ≥0, (t : ℝ) ∂timeLaw ρ = ddmMeanTime δ σ b := by
  obtain ⟨hσ, hb, h⟩ := h
  have hT := isDDMPlus_timeLaw hσ continuous_const hb (fun _ => hb.le) h
  have hm : Measurable fun w : PathSpace => hitTime (fun _ => b / σ) (driftPath (δ / σ) w).1 :=
    (measurable_hitTime continuous_const).comp (measurable_driftPath _)
  have hc : AEStronglyMeasurable (fun t : ℝ≥0 => (t : ℝ))
      (wienerMeasure.map fun w => hitTime (fun _ => b / σ) (driftPath (δ / σ) w).1) :=
    NNReal.continuous_coe.aestronglyMeasurable
  obtain ⟨h1, h2⟩ := integral_hitTime_const (div_pos hb hσ) (δ / σ)
  rw [hT]
  refine ⟨(integrable_map_measure hc hm.aemeasurable).2 h1, ?_⟩
  rw [integral_map hm.aemeasurable hc, h2, meanHit_eq, ddmMeanTime_eq hσ]
  congr 2
  field_simp

/-- **Theorem 9.7, uniqueness** (Strzalecki, p. 127). Two triples of parameters represent the same
distribution if and only if they are equal up to a common positive multiple. -/
theorem theorem_9_7_unique (h : IsDDM ρ δ σ b) (δ' σ' b' : ℝ) :
    IsDDM ρ δ' σ' b' ↔ ∃ c : ℝ, 0 < c ∧ δ' = c * δ ∧ σ' = c * σ ∧ b' = c * b := by
  constructor
  · intro h'
    have h1 := (theorem_9_7_product h).2.1.symm.trans (theorem_9_7_product h').2.1
    have hx := strictMono_logitShare.injective h1
    have h2 := (theorem_9_7_mean h).2.symm.trans (theorem_9_7_mean h').2
    obtain ⟨hσ, hb, -⟩ := h
    obtain ⟨hσ', hb', -⟩ := h'
    rw [ddmMeanTime_eq hσ, ddmMeanTime_eq hσ', hx] at h2
    have h3 := mul_right_cancel₀ (tanhRatio_pos _).ne' h2
    have h4 : b / σ = b' / σ' :=
      (pow_left_inj₀ (div_pos hb hσ).le (div_pos hb' hσ').le two_ne_zero).1 h3
    refine ⟨σ' / σ, div_pos hσ' hσ, ?_, by field_simp, ?_⟩
    · have h5 : δ / σ * (b / σ) = δ' / σ' * (b' / σ') := by
        field_simp
        field_simp at hx
        exact hx
      rw [← h4] at h5
      have h6 := mul_right_cancel₀ (div_pos hb hσ).ne' h5
      field_simp at h6 ⊢
      linarith
    · field_simp at h4 ⊢
      linarith
  · rintro ⟨c, hc, rfl, rfl, rfl⟩
    exact ⟨mul_pos hc h.1, mul_pos hc h.2.1, isDDMPlus_scale hc h.2.2⟩

/-- **Theorem 9.7** (Gambler's Ruin Problem; Strzalecki, p. 127). If `ρ ∼ DDM(δ, σ, b)`, then the
parameters are unique up to a common positive multiple, `ρ` is a product measure, at almost every
`t` the conditional probability of `ℓ` is `e^(δ b / σ²) / (e^(δ b / σ²) + e^(-δ b / σ²))`, and
`E τ = (b / δ) tanh (b δ / σ²)`, read as `b² / σ²` if `δ = 0`. -/
theorem theorem_9_7 [IsFiniteMeasure ρ] (h : IsDDM ρ δ σ b) :
    (∀ δ' σ' b', IsDDM ρ δ' σ' b' ↔ ∃ c : ℝ, 0 < c ∧ δ' = c * δ ∧ σ' = c * σ ∧ b' = c * b) ∧
    ρ = (choiceLaw ρ).prod (timeLaw ρ) ∧
    (∀ᵐ t ∂timeLaw ρ, (choiceAt ρ t).real {true} = Real.exp (δ * b / σ ^ 2)
      / (Real.exp (δ * b / σ ^ 2) + Real.exp (-(δ * b / σ ^ 2)))) ∧
    Integrable (fun t : ℝ≥0 => (t : ℝ)) (timeLaw ρ) ∧
    (δ ≠ 0 → ∫ t : ℝ≥0, (t : ℝ) ∂timeLaw ρ = b / δ * Real.tanh (b * δ / σ ^ 2)) ∧
    (δ = 0 → ∫ t : ℝ≥0, (t : ℝ) ∂timeLaw ρ = b ^ 2 / σ ^ 2) := by
  obtain ⟨h1, h2⟩ := theorem_9_7_mean h
  refine ⟨theorem_9_7_unique h, (theorem_9_7_product h).1,
    theorem_9_9_conditional h.1 continuous_const h.2.1 (fun _ => h.2.1.le) h.2.2, h1,
    fun hδ => ?_, fun hδ => ?_⟩
  · rw [h2, ddmMeanTime, ite_eq_right hδ]
  · rw [h2, ddmMeanTime, ite_eq_left hδ]

/-- **Existence and uniqueness of the distribution.** All parameters `δ`, `σ > 0`, `b > 0` have
exactly one distribution `ρ ∼ DDM(δ, σ, b)`. -/
theorem isDDM_exists (δ : ℝ) {σ b : ℝ} (hσ : 0 < σ) (hb : 0 < b) : ∃! ρ, IsDDM ρ δ σ b := by
  obtain ⟨ρ, hρ⟩ := isDDMPlus_exists δ hσ (b := fun _ => b) continuous_const hb (fun _ => hb.le)
    (K := b) fun _ => le_rfl
  exact ⟨ρ, ⟨hσ, hb, hρ⟩, fun ρ' h' =>
    isDDMPlus_unique hσ continuous_const hb (fun _ => hb.le) h'.2.2 hρ⟩

/-! ## The claims of Section 9.4 -/

/-- The mean time at `δ = 0` is the limit of the printed formula. -/
theorem claim_9_4_mean_time_limit {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    Tendsto (fun δ => b / δ * Real.tanh (b * δ / σ ^ 2)) (𝓝[≠] 0) (𝓝 (b ^ 2 / σ ^ 2)) := by
  have h1 : Tendsto (fun δ => (b / σ) ^ 2 * tanhRatio (δ * b / σ ^ 2)) (𝓝 0)
      (𝓝 ((b / σ) ^ 2 * 1)) := by
    refine Tendsto.const_mul _ ?_
    have h2 : Tendsto (fun δ : ℝ => δ * b / σ ^ 2) (𝓝 0) (𝓝 0) := by
      have h3 : Continuous fun δ : ℝ => δ * b / σ ^ 2 := by fun_prop
      simpa using h3.tendsto 0
    have h4 := continuousAt_tanhRatio_zero.tendsto.comp h2
    have e : tanhRatio 0 = 1 := by simp [tanhRatio]
    rwa [e] at h4
  rw [mul_one, div_pow] at h1
  refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : ¬δ = 0)
  rw [← div_pow, ← ddmMeanTime_eq hσ, ddmMeanTime, ite_eq_right hδ]

/-- **The Wald model** (Strzalecki, p. 127): in the two states the drifts are `η` and `-η`. The
distribution in the second state is that of the first with the options exchanged, so the
probability of a correct choice is the same in both. -/
theorem claim_9_4_wald_link {ρ' : Measure (Bool × ℝ≥0)} {η : ℝ} (h : IsDDM ρ η σ b)
    (h' : IsDDM ρ' (-η) σ b) : ρ' = ρ.map (Prod.map not id) ∧
      (choiceLaw ρ').real {false} = (choiceLaw ρ).real {true} ∧ timeLaw ρ' = timeLaw ρ := by
  have h1 : ρ' = ρ.map (Prod.map not id) := isDDMPlus_unique h.1 continuous_const h.2.1
    (fun _ => h.2.1.le) h'.2.2 (isDDMPlus_swap continuous_const h.2.2)
  refine ⟨h1, ?_, ?_⟩
  · rw [(theorem_9_7_product h').2.2, (theorem_9_7_product h).2.1]
    congr 1
    ring
  · have hm : Measurable (Prod.map not id : Bool × ℝ≥0 → Bool × ℝ≥0) :=
      (measurable_of_countable not).prodMap measurable_id
    rw [h1, timeLaw, timeLaw, Measure.map_map measurable_snd hm]
    rfl

/-- **Constant accuracy** (Strzalecki, p. 127): the accuracy of Definition 9.4 does not depend on
the response time. In the state with drift `η > 0`, in which `ℓ` is correct, it is the logit
probability, above one half. -/
theorem claim_9_4_constant_accuracy {ρ : Bool → Measure (Bool × ℝ≥0)}
    [∀ s, IsFiniteMeasure (ρ s)] {η σ b : ℝ} (h1 : IsDDM (ρ true) η σ b)
    (h2 : IsDDM (ρ false) (-η) σ b) (s : Bool) :
    (∀ᵐ t ∂timeLaw (ρ s), accuracy ρ id s t = logitShare (η * b / σ ^ 2)) ∧
      (0 < η → 1 / 2 < logitShare (η * b / σ ^ 2)) := by
  constructor
  · cases s
    · have h3 := ((isChoiceGiven_iff _ _).1 (theorem_9_7_choice h2)).2.2
      filter_upwards [h3] with t ht
      refine (ht false).trans ?_
      simp only [ddmChoice, Bool.false_eq_true, ↓reduceIte]
      congr 1
      ring
    · have h3 := ((isChoiceGiven_iff _ _).1 (theorem_9_7_choice h1)).2.2
      filter_upwards [h3] with t ht
      refine (ht true).trans ?_
      simp only [ddmChoice, ↓reduceIte]
  · intro hη
    rw [← logitShare_zero]
    have := h1.1
    have := h1.2.1
    exact strictMono_logitShare (by positivity)

/-- **The chronometric function is decreasing in `|δ|`** (Strzalecki, p. 127): the mean response
time is strictly larger for the more difficult trial, that is, for the smaller `|δ|`. -/
theorem claim_9_4_chronometric {ρ' : Measure (Bool × ℝ≥0)} {δ' : ℝ} (h : IsDDM ρ δ σ b)
    (h' : IsDDM ρ' δ' σ b) (hδ : |δ| < |δ'|) :
    ∫ t : ℝ≥0, (t : ℝ) ∂timeLaw ρ' < ∫ t : ℝ≥0, (t : ℝ) ∂timeLaw ρ := by
  have hσ := h.1
  have hb := h.2.1
  rw [(theorem_9_7_mean h).2, (theorem_9_7_mean h').2, ddmMeanTime_eq hσ, ddmMeanTime_eq hσ]
  refine mul_lt_mul_of_pos_left (tanhRatio_lt ?_) (by positivity)
  rw [abs_div, abs_mul, abs_div, abs_mul]
  have h1 : 0 < |b| := abs_pos.2 hb.ne'
  have h2 : 0 < |σ ^ 2| := abs_pos.2 (by positivity)
  gcongr

/-- **The psychometric and the chronometric function far from zero** (Figure 9.2; Strzalecki,
pp. 127-128): as `δ → ∞` the probability of `ℓ` tends to one and the mean time to zero. Both are
flat there, so the remark that one is flat where the other is steep, "and vice versa", describes
the region around `δ = 0` only. -/
theorem claim_9_4_large_drift {σ b : ℝ} (hσ : 0 < σ) (hb : 0 < b) :
    Tendsto (fun δ => logitShare (δ * b / σ ^ 2)) atTop (𝓝 1) ∧
      Tendsto (fun δ => ddmMeanTime δ σ b) atTop (𝓝 0) := by
  constructor
  · have h1 : Tendsto (fun δ : ℝ => 2 * (δ * b / σ ^ 2)) atTop atTop := by
      have h2 : (0 : ℝ) < 2 * (b / σ ^ 2) := by positivity
      exact (tendsto_id.const_mul_atTop h2).congr fun δ => by simp only [id]; ring
    have h3 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    have h4 := (tendsto_const_nhds (x := (1 : ℝ))).div (h3.const_add 1) (by norm_num)
    simp only [add_zero, div_one] at h4
    exact h4.congr fun δ => (logitShare_eq _).symm
  · refine squeeze_zero' (g := fun δ => b / δ) ?_ ?_ (tendsto_const_nhds.div_atTop tendsto_id)
    · refine Eventually.of_forall fun δ => ?_
      rw [ddmMeanTime_eq hσ]
      exact mul_nonneg (sq_nonneg _) (tanhRatio_pos _).le
    · filter_upwards [eventually_gt_atTop 0] with δ hδ
      rw [ddmMeanTime, ite_eq_right hδ.ne']
      exact mul_le_of_le_one_right (by positivity) (Real.tanh_lt_one _).le

/-- **For a general process the definition is vacuous** (Strzalecki, p. 127). Every probability
distribution `ρ` on `{ℓ, r} × [0, ∞)` and every `b > 0`: some process with continuous paths
induces `ρ` with the constant boundary `b`. -/
theorem claim_9_4_vacuous (ρ : Measure (Bool × ℝ≥0)) {b : ℝ} (hb : 0 < b) :
    ∃ M : ℝ≥0 → Bool × ℝ≥0 → ℝ, (∀ t, Measurable (M t)) ∧ (∀ ω, Continuous fun t => M t ω) ∧
      InducedBy ρ (fun _ => b) ρ M := by
  classical
  set s : Bool → ℝ := fun x => if x then b else -b with hs
  have hsa : ∀ x, |s x| = b := fun x => by
    cases x <;> simp [hs, abs_of_pos hb]
  set M : ℝ≥0 → Bool × ℝ≥0 → ℝ := fun t ω =>
    if ω.2 = 0 then s ω.1 else s ω.1 * (t / ω.2) with hM
  have habs : ∀ t ω, |M t ω| = if ω.2 = 0 then b else b * (t / ω.2) := fun t ω => by
    simp only [hM]
    split_ifs
    · exact hsa _
    · rw [abs_mul, hsa, abs_of_nonneg (by positivity)]
  have hself : ∀ ω, M ω.2 ω = s ω.1 := fun ω => by
    simp only [hM]
    split_ifs with h
    · rfl
    · rw [div_self (by exact_mod_cast h), mul_one]
  have hle : ∀ t ω, b ≤ |M t ω| ↔ ω.2 ≤ t := fun t ω => by
    rw [habs]
    split_ifs with h
    · simp [h]
    · have h1 : (0 : ℝ) < ω.2 := by exact_mod_cast pos_iff_ne_zero.2 h
      rw [le_mul_iff_one_le_right hb, one_le_div h1]
      exact NNReal.coe_le_coe
  have hτ : ∀ ω, hitTime (fun _ => b) (M · ω) = ω.2 := fun ω => by
    simp only [hitTime, hle]
    exact csInf_Ici
  have hsm : Measurable s := measurable_of_countable s
  refine ⟨M, fun t => ?_, fun ω => ?_, Prod.fst, measurable_fst.aemeasurable, ?_, ?_, ?_, ?_⟩
  · have h1 : Measurable fun ω : Bool × ℝ≥0 => s ω.1 := hsm.comp measurable_fst
    have h2 : Measurable fun ω : Bool × ℝ≥0 => (ω.2 : ℝ) := measurable_snd.coe_nnreal_real
    exact Measurable.ite (measurable_snd (measurableSet_singleton 0)) h1
      (h1.mul (h2.const_div _))
  · by_cases h : ω.2 = 0
    · simp only [hM, h, ↓reduceIte]
      exact continuous_const
    · simp only [hM, h, ↓reduceIte]
      fun_prop
  · exact Eventually.of_forall fun ω => ⟨ω.2, (hle _ _).2 le_rfl⟩
  · refine Eventually.of_forall fun ω h => ?_
    rw [hτ, hself] at h
    rcases ω with ⟨x, t⟩
    cases x
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
      linarith
    · rfl
  · refine Eventually.of_forall fun ω h => ?_
    rw [hτ, hself] at h
    rcases ω with ⟨x, t⟩
    cases x
    · rfl
    · simp only [hs, ↓reduceIte] at h
      linarith
  · simp only [hτ]
    exact Measure.map_id.symm

/-- **Choice tasks** (Strzalecki, p. 128). If the drift in the menu `{x, y}` is the utility
difference `v x - v y`, the choice probabilities are Luce with the utility `2 b v / σ²`, and the
mean time depends on the utility difference only, being larger for closer utilities. -/
theorem claim_9_4_choice_tasks {X : Type*} {v : X → ℝ} {σ b : ℝ}
    {ρ : X → X → Measure (Bool × ℝ≥0)} (h : ∀ x y, IsDDM (ρ x y) (v x - v y) σ b) :
    (∀ x y, (choiceLaw (ρ x y)).real {true} = Real.exp (2 * b / σ ^ 2 * v x)
      / (Real.exp (2 * b / σ ^ 2 * v x) + Real.exp (2 * b / σ ^ 2 * v y))) ∧
    ∀ x y x' y', |v x - v y| < |v x' - v y'| →
      ∫ t : ℝ≥0, (t : ℝ) ∂timeLaw (ρ x' y') < ∫ t : ℝ≥0, (t : ℝ) ∂timeLaw (ρ x y) := by
  refine ⟨fun x y => ?_, fun x y x' y' hxy => claim_9_4_chronometric (h x y) (h x' y') hxy⟩
  rw [(theorem_9_7_product (h x y)).2.1, logitShare_eq]
  have e : Real.exp (2 * b / σ ^ 2 * v y)
      = Real.exp (2 * b / σ ^ 2 * v x) * Real.exp (-(2 * ((v x - v y) * b / σ ^ 2))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e, div_eq_div_iff (by positivity) (by positivity)]
  ring

end Strzalecki.ResponseTimes
