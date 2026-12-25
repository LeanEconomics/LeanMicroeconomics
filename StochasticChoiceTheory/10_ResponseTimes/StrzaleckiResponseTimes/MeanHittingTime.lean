/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiResponseTimes.BoundaryLaw
import StrzaleckiResponseTimes.ChoiceTime

/-!
# The mean time to reach a constant boundary

The second half of Strzalecki, *Stochastic Choice Theory*, Theorem 9.7 (p. 127), on path space.
A Brownian motion with drift `θ` reaches the levels `±a`, `a > 0`, with probability one
(`ae_hits_const`), it leaves through the upper one with the logit probability `logitShare (θ a)`
(`upper_const`), and the mean time is `(a / θ) tanh (θ a)`, or `a²` if `θ = 0`
(`integral_hitTime_const`). The means come from the martingales `W t` and `W t ^ 2 - t`, stopped at
the hitting time.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- The path with drift is known at time `t` up to time `t`. -/
theorem measurable_driftPath_apply (θ : ℝ) (t : ℝ≥0) :
    Measurable[pathFiltration t] fun w : PathSpace => (driftPath θ w).1 t :=
  (stronglyAdapted_bmFiltration measurable_coordinate t).measurable.add_const _

/-- Whether the capped hitting time of the path with drift is at most `s` is known at time
`s`. -/
theorem measurableSet_drift_cappedHit {a : ℝ≥0 → ℝ} (ha : Continuous a) (θ : ℝ) (t s : ℝ≥0) :
    MeasurableSet[pathFiltration s] {w : PathSpace | cappedHit a (driftPath θ w).1 t ≤ s} :=
  measurableSet_cappedHit_le (X := fun t (w : PathSpace) => (driftPath θ w).1 t)
    (fun w => isClosed_hitSet ha (driftPath θ w).2)
    (measurableSet_exists_hit (measurable_driftPath_apply θ) (fun w => (driftPath θ w).2) ha) t s

/-- The capped hitting time of the path with drift is a random variable. -/
theorem measurable_drift_cappedHit {a : ℝ≥0 → ℝ} (ha : Continuous a) (θ : ℝ) (t : ℝ≥0) :
    Measurable fun w : PathSpace => cappedHit a (driftPath θ w).1 t :=
  measurable_of_Iic fun s => pathFiltration.le s _ (measurableSet_drift_cappedHit ha θ t s)

/-- The square of Brownian motion at a fixed time is square integrable. -/
theorem memLp_sq_sub {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal W P) (t : ℝ≥0) : MemLp (fun ω => W t ω ^ 2 - (t : ℝ)) 2 P := by
  have hP : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hm := hB.aemeasurable t
  have h4 : MemLp (W t) 4 P :=
    (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp (by norm_num)
  have h2 : MemLp (fun ω => W t ω ^ 2) 2 P := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    have h5 := h4.integrable_norm_pow (by norm_num)
    refine h5.congr (Eventually.of_forall fun ω => ?_)
    simp only [Real.norm_eq_abs]
    rw [Even.pow_abs (by decide), ← pow_mul]
  exact h2.sub (memLp_const _)

/-- Brownian motion stopped at the capped hitting time has mean zero. -/
theorem integral_stopped_coordinate {a : ℝ≥0 → ℝ} (ha : Continuous a) (θ : ℝ) (t : ℝ≥0) :
    Integrable (fun w : PathSpace => w.1 (cappedHit a (driftPath θ w).1 t)) wienerMeasure ∧
      ∫ w : PathSpace, w.1 (cappedHit a (driftPath θ w).1 t) ∂wienerMeasure = 0 := by
  have hP := isProbabilityMeasure_wienerMeasure
  have hB := isPreBrownianReal_coordinate
  obtain ⟨h1, h2⟩ := optional_sampling_upto (martingale_bm hB measurable_coordinate) (T := t)
    (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two (fun w => w.2)
    (τ := fun w => cappedHit a (driftPath θ w).1 t) (E := Set.univ)
    (fun s => by rw [Set.univ_inter]; exact measurableSet_drift_cappedHit ha θ t s)
    (fun w _ => cappedHit_le _ _ _)
  rw [Measure.restrict_univ] at h1 h2
  exact ⟨h1.integrable one_le_two, h2.trans (hB.integral_eval t)⟩

/-- The mean of the square of Brownian motion stopped at the capped hitting time is the mean of
that time. -/
theorem integral_stopped_coordinate_sq {a : ℝ≥0 → ℝ} (ha : Continuous a) (θ : ℝ) (t : ℝ≥0) :
    ∫ w : PathSpace, (w.1 (cappedHit a (driftPath θ w).1 t) ^ 2
      - (cappedHit a (driftPath θ w).1 t : ℝ)) ∂wienerMeasure = 0 := by
  have hP := isProbabilityMeasure_wienerMeasure
  have hB := isPreBrownianReal_coordinate
  have h2 := (optional_sampling_upto (martingale_bm_sq_sub hB measurable_coordinate) (T := t)
    (memLp_sq_sub hB t) (fun w => (w.2.pow 2).sub NNReal.continuous_coe)
    (τ := fun w => cappedHit a (driftPath θ w).1 t) (E := Set.univ)
    (fun s => by rw [Set.univ_inter]; exact measurableSet_drift_cappedHit ha θ t s)
    (fun w _ => cappedHit_le _ _ _)).2
  rw [Measure.restrict_univ] at h2
  rw [h2, integral_sub (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two.integrable_sq
    (integrable_const _)]
  have h3 := integral_increment_sq hB 0 t
  have h4 : ∀ᵐ w ∂wienerMeasure, w.1 0 = 0 := hB.eval_zero_ae_eq_zero
  have h5 : ∫ w : PathSpace, w.1 t ^ 2 ∂wienerMeasure = t := by
    rw [NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg] at h3
    rw [← h3]
    refine integral_congr_ae ?_
    filter_upwards [h4] with w hw
    rw [hw, sub_zero]
  rw [h5]
  simp

/-- The capped hitting time is an integrable random variable. -/
theorem integrable_drift_cappedHit {a : ℝ≥0 → ℝ} (ha : Continuous a) (θ : ℝ) (t : ℝ≥0) :
    Integrable (fun w : PathSpace => (cappedHit a (driftPath θ w).1 t : ℝ)) wienerMeasure := by
  have hP := isProbabilityMeasure_wienerMeasure
  refine Integrable.of_bound
    (measurable_drift_cappedHit ha θ t).coe_nnreal_real.aestronglyMeasurable (t : ℝ)
    (Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
  exact NNReal.coe_le_coe.2 (cappedHit_le _ _ _)

/-- Almost every path with drift starts at zero. -/
theorem ae_driftPath_zero (θ : ℝ) : ∀ᵐ w ∂wienerMeasure, (driftPath θ w).1 0 = 0 := by
  filter_upwards [isPreBrownianReal_coordinate.eval_zero_ae_eq_zero] with w hw
  simp only [driftPath, NNReal.coe_zero, mul_zero, add_zero]
  exact hw

/-- The drift times the mean capped hitting time is the mean of the stopped process. -/
theorem drift_mul_integral_cappedHit {a : ℝ≥0 → ℝ} (ha : Continuous a) (θ : ℝ) (t : ℝ≥0) :
    θ * ∫ w : PathSpace, (cappedHit a (driftPath θ w).1 t : ℝ) ∂wienerMeasure
      = ∫ w : PathSpace, (driftPath θ w).1 (cappedHit a (driftPath θ w).1 t) ∂wienerMeasure := by
  obtain ⟨h1, h2⟩ := integral_stopped_coordinate ha θ t
  have h3 := integral_add h1 ((integrable_drift_cappedHit ha θ t).const_mul θ)
  rw [h2, zero_add, integral_const_mul] at h3
  exact h3.symm

/-- The mean capped hitting time of the levels `±a` is bounded, uniformly in the cap. -/
theorem exists_bound_cappedHit {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    ∃ C : ℝ, ∀ t, ∫ w : PathSpace, (cappedHit (fun _ => a) (driftPath θ w).1 t : ℝ)
      ∂wienerMeasure ≤ C := by
  have hP := isProbabilityMeasure_wienerMeasure
  have hb : ∀ t, ∀ᵐ w ∂wienerMeasure,
      |(driftPath θ w).1 (cappedHit (fun _ => a) (driftPath θ w).1 t)| ≤ a := fun t => by
    filter_upwards [ae_driftPath_zero θ] with w hw
    exact abs_cappedHit_le continuous_const (driftPath θ w).2 (by rw [hw, abs_zero]; exact ha.le) t
  rcases eq_or_ne θ 0 with rfl | hθ
  · refine ⟨a ^ 2, fun t => ?_⟩
    have h1 := integral_stopped_coordinate_sq (a := fun _ => a) continuous_const 0 t
    have e : ∀ w : PathSpace, (driftPath 0 w).1 = w.1 := fun w => by
      funext s; simp [driftPath]
    simp only [e] at h1 hb ⊢
    have hi := integrable_drift_cappedHit (a := fun _ => a) continuous_const 0 t
    simp only [e] at hi
    by_cases hsq : Integrable
        (fun w : PathSpace => w.1 (cappedHit (fun _ => a) w.1 t) ^ 2) wienerMeasure
    · rw [integral_sub hsq hi, sub_eq_zero] at h1
      rw [← h1]
      calc ∫ w : PathSpace, w.1 (cappedHit (fun _ => a) w.1 t) ^ 2 ∂wienerMeasure
          ≤ ∫ _w : PathSpace, a ^ 2 ∂wienerMeasure := by
            refine integral_mono_ae hsq (integrable_const _) ?_
            filter_upwards [hb t] with w hw
            exact sq_le_sq' (abs_le.1 hw).1 (abs_le.1 hw).2
        _ = a ^ 2 := by simp
    · refine absurd ?_ hsq
      refine Integrable.of_bound (C := a ^ 2) ?_ ?_
      · have h5 := (integral_stopped_coordinate (a := fun _ => a) continuous_const 0 t).1
        simp only [e] at h5
        exact h5.aestronglyMeasurable.pow 2
      · filter_upwards [hb t] with w hw
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (abs_le.1 hw).1 (abs_le.1 hw).2
  · refine ⟨a / |θ|, fun t => ?_⟩
    have h1 := drift_mul_integral_cappedHit (a := fun _ => a) continuous_const θ t
    have h2 : |∫ w : PathSpace, (driftPath θ w).1 (cappedHit (fun _ => a) (driftPath θ w).1 t)
        ∂wienerMeasure| ≤ a := by
      have h3 : ∀ᵐ w ∂wienerMeasure,
          ‖(driftPath θ w).1 (cappedHit (fun _ => a) (driftPath θ w).1 t)‖ ≤ a := hb t
      simpa using norm_integral_le_of_norm_le_const h3
    rw [← h1, abs_mul] at h2
    rw [le_div_iff₀ (abs_pos.2 hθ), mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)).trans h2

/-- **A constant boundary is reached with probability one**, whatever the drift. -/
theorem ae_hits_const {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    ∀ᵐ w ∂wienerMeasure, Hits (fun _ => a) (driftPath θ w).1 := by
  have hP := isProbabilityMeasure_wienerMeasure
  obtain ⟨C, hC⟩ := exists_bound_cappedHit ha θ
  set N : Set PathSpace := {w | ¬ Hits (fun _ => a) (driftPath θ w).1} with hN
  have hNm : MeasurableSet N :=
    (measurable_driftPath θ (measurableSet_hits continuous_const)).compl
  have h1 : ∀ n : ℕ, (n : ℝ) * wienerMeasure.real N ≤ C := fun n => by
    refine le_trans ?_ (hC n)
    calc (n : ℝ) * wienerMeasure.real N = ∫ w, N.indicator (fun _ => (n : ℝ)) w ∂wienerMeasure := by
          rw [integral_indicator_const _ hNm, smul_eq_mul, mul_comm]
      _ ≤ _ := by
          refine integral_mono ((integrable_const _).indicator hNm)
            (integrable_drift_cappedHit continuous_const θ n) fun w => ?_
          by_cases hw : w ∈ N
          · rw [Set.indicator_of_mem hw]
            simp only
            rw [cappedHit_of_not_hits hw]
            simp
          · rw [Set.indicator_of_notMem hw]
            exact NNReal.coe_nonneg _
  have h2 : wienerMeasure.real N = 0 := by
    by_contra hne
    have hpos : 0 < wienerMeasure.real N := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    obtain ⟨n, hn⟩ := exists_nat_gt (C / wienerMeasure.real N)
    rw [div_lt_iff₀ hpos] at hn
    exact absurd (h1 n) (not_le.2 hn)
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h2

/-- The path with drift leaves through the upper or the lower level. -/
theorem ae_upper_or_lower {a : ℝ} (ha : 0 < a) (θ : ℝ) : ∀ᵐ w ∂wienerMeasure,
    driftPath θ w ∈ upperHit (fun _ => a) ∨ driftPath θ w ∈ lowerHit fun _ => a := by
  filter_upwards [ae_hits_const ha θ, ae_driftPath_zero θ] with w hw h0
  have h1 := abs_eq_boundary continuous_const (driftPath θ w).2
    (by rw [h0, abs_zero]; exact ha.le) hw
  rcases abs_choice ((driftPath θ w).1 (hitTime (fun _ => a) (driftPath θ w).1)) with h | h
  · exact Or.inl ⟨hw, h.symm.trans h1⟩
  · exact Or.inr ⟨hw, by change _ = -a; linarith⟩

/-- **Gambler's ruin**: with drift `θ` the upper level `a` is reached before `-a` with the logit
probability `e^(θ a) / (e^(θ a) + e^(-θ a))`, and the lower one with the complementary
probability. -/
theorem upper_const {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    wienerMeasure.real {w | driftPath θ w ∈ upperHit fun _ => a} = logitShare (θ * a) ∧
      wienerMeasure.real {w | driftPath θ w ∈ lowerHit fun _ => a} = logitShare (-(θ * a)) := by
  have hP := isProbabilityMeasure_wienerMeasure
  have hc : Continuous fun _ : ℝ≥0 => a := continuous_const
  have hu := drift_upper_law hc θ MeasurableSet.univ
  have hl := drift_lower_law hc θ MeasurableSet.univ
  simp only [Set.mem_univ, and_true, Measure.restrict_univ] at hu hl
  set I : ℝ≥0∞ := ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ ^ 2 * t / 2)))
    ∂hitMeasure fun _ => a with hI
  have hfac : ∀ c : ℝ, c ^ 2 = θ ^ 2 →
      ∫⁻ t, ENNReal.ofReal (hitDensity (fun _ => a) c t) ∂hitMeasure (fun _ => a)
        = ENNReal.ofReal (Real.exp (c * a)) * I := fun c hc => by
    rw [hI, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun t => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hitDensity, hc]
    ring_nf
  rw [hfac θ rfl] at hu
  rw [hfac (-θ) (by ring)] at hl
  have hmu : MeasurableSet {w | driftPath θ w ∈ upperHit fun _ => a} :=
    measurable_driftPath θ (measurableSet_upperHit_self hc)
  have hml : MeasurableSet {w | driftPath θ w ∈ lowerHit fun _ => a} :=
    measurable_driftPath θ (measurableSet_lowerHit_self hc)
  have hdis : Disjoint {w | driftPath θ w ∈ upperHit fun _ => a}
      {w | driftPath θ w ∈ lowerHit fun _ => a} := by
    rw [Set.disjoint_left]
    rintro w ⟨-, h1⟩ ⟨-, h2⟩
    have := h1.symm.trans h2
    linarith
  have hsum : wienerMeasure.real {w | driftPath θ w ∈ upperHit fun _ => a}
      + wienerMeasure.real {w | driftPath θ w ∈ lowerHit fun _ => a} = 1 := by
    rw [← measureReal_union hdis hml]
    have h1 : {w | driftPath θ w ∈ upperHit fun _ => a} ∪ {w | driftPath θ w ∈ lowerHit fun _ => a}
        =ᵐ[wienerMeasure] Set.univ := by
      rw [ae_eq_univ, ← mem_ae_iff]
      exact ae_upper_or_lower ha θ
    rw [measureReal_congr h1]
    simp
  have hu' : wienerMeasure.real {w | driftPath θ w ∈ upperHit fun _ => a}
      = Real.exp (θ * a) * I.toReal := by
    rw [Measure.real, hu, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hl' : wienerMeasure.real {w | driftPath θ w ∈ lowerHit fun _ => a}
      = Real.exp (-(θ * a)) * I.toReal := by
    rw [Measure.real, hl, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, neg_mul]
  rw [hu', hl'] at hsum ⊢
  have h1 : I.toReal = 1 / (Real.exp (θ * a) + Real.exp (-(θ * a))) := by
    rw [eq_div_iff (by positivity)]
    linarith
  rw [h1]
  unfold logitShare
  rw [neg_neg, add_comm (Real.exp (-(θ * a))) (Real.exp (θ * a))]
  exact ⟨mul_one_div _ _, mul_one_div _ _⟩

/-- The mean time to reach `±a` with drift `θ`: `(a / θ) tanh (θ a)`, and its limit `a²` for
`θ = 0`. -/
noncomputable def meanHit (θ a : ℝ) : ℝ := if θ = 0 then a ^ 2 else a / θ * Real.tanh (θ * a)

/-- **The mean time to reach the levels `±a`** is finite and equal to `meanHit θ a`. -/
theorem integral_hitTime_const {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    Integrable (fun w : PathSpace => (hitTime (fun _ => a) (driftPath θ w).1 : ℝ)) wienerMeasure ∧
      ∫ w : PathSpace, (hitTime (fun _ => a) (driftPath θ w).1 : ℝ) ∂wienerMeasure
        = meanHit θ a := by
  have hP := isProbabilityMeasure_wienerMeasure
  have hc : Continuous fun _ : ℝ≥0 => a := continuous_const
  obtain ⟨C, hC⟩ := exists_bound_cappedHit ha θ
  set τ : PathSpace → ℝ≥0 := fun w => hitTime (fun _ => a) (driftPath θ w).1 with hτ
  set g : ℕ → PathSpace → ℝ≥0 := fun n w => cappedHit (fun _ => a) (driftPath θ w).1 n with hg
  have hτm : Measurable τ := (measurable_hitTime hc).comp (measurable_driftPath θ)
  have hgm : ∀ n, Measurable (g n) := fun n => measurable_drift_cappedHit hc θ n
  have hgi : ∀ n, Integrable (fun w => (g n w : ℝ)) wienerMeasure := fun n =>
    integrable_drift_cappedHit hc θ n
  have heq : ∀ᵐ w ∂wienerMeasure, ∀ᶠ n : ℕ in atTop, g n w = τ w := by
    filter_upwards [ae_hits_const ha θ] with w hw
    obtain ⟨N, hN⟩ := exists_nat_ge (τ w)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact cappedHit_eq (isClosed_hitSet hc (driftPath θ w).2) hw
      (hN.trans (by exact_mod_cast hn))
  have hle : ∀ n, ∀ᵐ w ∂wienerMeasure, g n w ≤ τ w := fun n => by
    filter_upwards [ae_hits_const ha θ] with w hw
    exact cappedHit_le_hitTime (isClosed_hitSet hc (driftPath θ w).2) hw _
  have hτi : Integrable (fun w => (τ w : ℝ)) wienerMeasure := by
    refine ⟨hτm.coe_nnreal_real.aestronglyMeasurable, ?_⟩
    have h1 : ∫⁻ w, ‖(τ w : ℝ)‖ₑ ∂wienerMeasure
        ≤ liminf (fun n => ∫⁻ w, ‖(g n w : ℝ)‖ₑ ∂wienerMeasure) atTop := by
      refine le_trans (le_of_eq ?_) (lintegral_liminf_le fun n => (hgm n).coe_nnreal_real.enorm)
      refine lintegral_congr_ae ?_
      filter_upwards [heq] with w hw
      refine (Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)).symm
      filter_upwards [hw] with n hn
      rw [hn]
    refine lt_of_le_of_lt (h1.trans (liminf_le_of_le (by isBoundedDefault) (a := ENNReal.ofReal C)
      fun b hb => ?_)) ENNReal.ofReal_lt_top
    obtain ⟨n, hn⟩ := hb.exists
    refine hn.trans ?_
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hgi n)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [NNReal.norm_eq]
    exact hC n
  refine ⟨hτi, ?_⟩
  have hlim1 : Tendsto (fun n => ∫ w, (g n w : ℝ) ∂wienerMeasure) atTop
      (𝓝 (∫ w, (τ w : ℝ) ∂wienerMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun w => (τ w : ℝ))
      (fun n => (hgi n).aestronglyMeasurable) hτi (fun n => ?_) ?_
    · filter_upwards [hle n] with w hw
      rw [NNReal.norm_eq]
      exact NNReal.coe_le_coe.2 hw
    · filter_upwards [heq] with w hw
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hw] with n hn
      rw [hn]
  have hXm : ∀ n, AEStronglyMeasurable (fun w => (driftPath θ w).1 (g n w)) wienerMeasure :=
    fun n => ((integral_stopped_coordinate hc θ n).1.add
      ((hgi n).const_mul θ)).aestronglyMeasurable
  have hb : ∀ n, ∀ᵐ w ∂wienerMeasure, |(driftPath θ w).1 (g n w)| ≤ a := fun n => by
    filter_upwards [ae_driftPath_zero θ] with w hw
    exact abs_cappedHit_le hc (driftPath θ w).2 (by rw [hw, abs_zero]; exact ha.le) _
  have hlimX : ∀ᵐ w ∂wienerMeasure, Tendsto (fun n => (driftPath θ w).1 (g n w)) atTop
      (𝓝 ((driftPath θ w).1 (τ w))) := by
    filter_upwards [heq] with w hw
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hw] with n hn
    rw [hn]
  have habs : ∀ᵐ w ∂wienerMeasure, |(driftPath θ w).1 (τ w)| = a := by
    filter_upwards [ae_hits_const ha θ, ae_driftPath_zero θ] with w hw h0
    exact abs_eq_boundary hc (driftPath θ w).2 (by rw [h0, abs_zero]; exact ha.le) hw
  unfold meanHit
  split_ifs with hθ
  · subst hθ
    have e : ∀ w : PathSpace, (driftPath 0 w).1 = w.1 := fun w => by
      funext s; simp [driftPath]
    have h1 : ∀ n : ℕ, ∫ w : PathSpace, ((driftPath 0 w).1 (g n w)) ^ 2 ∂wienerMeasure
        = ∫ w, (g n w : ℝ) ∂wienerMeasure := fun n => by
      have h2 := integral_stopped_coordinate_sq hc 0 n
      have hsq : Integrable (fun w => ((driftPath 0 w).1 (g n w)) ^ 2) wienerMeasure := by
        refine Integrable.of_bound (C := a ^ 2) ((hXm n).pow 2) ?_
        filter_upwards [hb n] with w hw
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (abs_le.1 hw).1 (abs_le.1 hw).2
      have h3 := integral_sub hsq (hgi n)
      have h4 : ∫ w : PathSpace, (((driftPath 0 w).1 (g n w)) ^ 2 - (g n w : ℝ))
          ∂wienerMeasure = 0 := by
        refine Eq.trans ?_ h2
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        simp only [e, hg]
      linarith
    have hlim2 : Tendsto (fun n => ∫ w, ((driftPath 0 w).1 (g n w)) ^ 2 ∂wienerMeasure) atTop
        (𝓝 (∫ w, ((driftPath 0 w).1 (τ w)) ^ 2 ∂wienerMeasure)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => a ^ 2)
        (fun n => (hXm n).pow 2) (integrable_const _) (fun n => ?_) ?_
      · filter_upwards [hb n] with w hw
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (abs_le.1 hw).1 (abs_le.1 hw).2
      · filter_upwards [hlimX] with w hw
        exact hw.pow 2
    simp only [h1] at hlim2
    rw [tendsto_nhds_unique hlim1 hlim2]
    have h3 : (fun w => ((driftPath 0 w).1 (τ w)) ^ 2) =ᵐ[wienerMeasure] fun _ => a ^ 2 := by
      filter_upwards [habs] with w hw
      rw [← sq_abs, hw]
    rw [integral_congr_ae h3]
    simp
  · have hlim2 : Tendsto (fun n => ∫ w, (driftPath θ w).1 (g n w) ∂wienerMeasure) atTop
        (𝓝 (∫ w, (driftPath θ w).1 (τ w) ∂wienerMeasure)) :=
      tendsto_integral_of_dominated_convergence (fun _ => a) hXm (integrable_const _)
        (fun n => by filter_upwards [hb n] with w hw; exact hw) hlimX
    have h1 : ∀ n : ℕ, ∫ w, (driftPath θ w).1 (g n w) ∂wienerMeasure
        = θ * ∫ w, (g n w : ℝ) ∂wienerMeasure := fun n =>
      (drift_mul_integral_cappedHit hc θ n).symm
    simp only [h1] at hlim2
    have h2 := tendsto_nhds_unique (hlim1.const_mul θ) hlim2
    obtain ⟨hu, hl⟩ := upper_const ha θ
    have hmu : MeasurableSet {w | driftPath θ w ∈ upperHit fun _ => a} :=
      measurable_driftPath θ (measurableSet_upperHit_self hc)
    have hml : MeasurableSet {w | driftPath θ w ∈ lowerHit fun _ => a} :=
      measurable_driftPath θ (measurableSet_lowerHit_self hc)
    have h3 : (fun w => (driftPath θ w).1 (τ w)) =ᵐ[wienerMeasure] fun w =>
        {w | driftPath θ w ∈ upperHit fun _ => a}.indicator (fun _ => a) w
          - {w | driftPath θ w ∈ lowerHit fun _ => a}.indicator (fun _ => a) w := by
      filter_upwards [ae_upper_or_lower ha θ] with w hw
      rcases hw with hw | hw
      · have h4 : w ∉ {w | driftPath θ w ∈ lowerHit fun _ => a} := fun h => by
          have := hw.2.symm.trans h.2
          linarith
        rw [Set.indicator_of_mem (by exact hw), Set.indicator_of_notMem h4, sub_zero]
        exact hw.2
      · have h4 : w ∉ {w | driftPath θ w ∈ upperHit fun _ => a} := fun h => by
          have := h.2.symm.trans hw.2
          linarith
        rw [Set.indicator_of_notMem h4, Set.indicator_of_mem (by exact hw), zero_sub]
        exact hw.2
    rw [integral_congr_ae h3, integral_sub ((integrable_const _).indicator hmu)
      ((integrable_const _).indicator hml), integral_indicator_const _ hmu,
      integral_indicator_const _ hml, hu, hl, smul_eq_mul, smul_eq_mul, ← sub_mul,
      logitShare_sub_neg] at h2
    rw [div_mul_eq_mul_div, eq_div_iff hθ]
    linarith

end Strzalecki.ResponseTimes
