/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiResponseTimes.GridComparison
import StrzaleckiResponseTimes.TimeDependentDDM
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# The chronometric function of the time-dependent model is decreasing in `|δ|`

Strzalecki, *Stochastic Choice Theory*, p. 129: "Similarly to DDM, here the chronometric function
is decreasing in `|δ|`". The book gives no proof. The result here is stronger: for `|δ| ≤ |δ'|` the
response time with drift `δ` is larger in the sense of first-order stochastic dominance
(`claim_9_5_time_dominance`), so its mean is larger (`claim_9_5_chronometric`). The mean may be
infinite, so it is an integral with values in `[0, ∞]`; the monotonicity is weak.

The probability of no hit up to time `t` is the limit of the probabilities on dyadic grids, and
these are decreasing in `|δ|` by `GridComparison`.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- The paths that satisfy `|w ((k + i) h)| ≤ b i` for the levels `b 1, b 2, …` of the list. -/
def gridEvent (h : ℝ≥0) : List ℝ → ℕ → Set PathSpace
  | [], _ => Set.univ
  | b :: bs, k => {w | |w.1 (((k + 1 : ℕ) : ℝ≥0) * h)| ≤ b} ∩ gridEvent h bs (k + 1)

/-- Membership in a grid event, level by level. -/
theorem mem_gridEvent {h : ℝ≥0} {bs : List ℝ} {k : ℕ} {w : PathSpace} : w ∈ gridEvent h bs k ↔
    ∀ (i : ℕ) (hi : i < bs.length), |w.1 (((k + i + 1 : ℕ) : ℝ≥0) * h)| ≤ bs[i] := by
  induction bs generalizing k with
  | nil => simp [gridEvent]
  | cons b bs ih =>
    simp only [gridEvent, Set.mem_inter_iff, Set.mem_ofPred_eq, ih, List.length_cons]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases i with _ | i
      · exact h1
      · have := h2 i (by omega)
        rw [show k + 1 + i + 1 = k + (i + 1) + 1 by omega] at this
        exact this
    · intro h1
      refine ⟨h1 0 (by omega), fun i hi => ?_⟩
      have := h1 (i + 1) (by omega)
      rw [show k + (i + 1) + 1 = k + 1 + i + 1 by omega] at this
      exact this

/-- A grid event is known at the last grid time. -/
theorem measurableSet_gridEvent (h : ℝ≥0) (bs : List ℝ) (k : ℕ) :
    MeasurableSet[pathFiltration (((k + bs.length : ℕ) : ℝ≥0) * h)] (gridEvent h bs k) := by
  induction bs generalizing k with
  | nil => exact MeasurableSet.univ
  | cons b bs ih =>
    have e : k + (b :: bs).length = k + 1 + bs.length := by simp only [List.length_cons]; omega
    rw [e]
    refine MeasurableSet.inter ?_ (ih (k + 1))
    have hle : ((k + 1 : ℕ) : ℝ≥0) * h ≤ ((k + 1 + bs.length : ℕ) : ℝ≥0) * h :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) zero_le
    refine pathFiltration.mono hle _ ?_
    have h1 := (stronglyAdapted_bmFiltration measurable_coordinate
      (((k + 1 : ℕ) : ℝ≥0) * h)).measurable
    exact measurableSet_le (continuous_abs.measurable.comp h1) measurable_const

/-- **The backward computation of the weighted survival probability.** -/
theorem lintegral_gridEvent {h : ℝ≥0} (hh : h ≠ 0) (θ : ℝ) (bs : List ℝ) :
    ∀ (k : ℕ) (A : Set PathSpace), MeasurableSet[pathFiltration ((k : ℝ≥0) * h)] A →
      ∫⁻ w in A ∩ gridEvent h bs k, ENNReal.ofReal
          (Real.exp (-(θ ^ 2 * (((k + bs.length : ℕ) : ℝ≥0) * h : ℝ≥0) / 2))
            * Real.cosh (θ * w.1 (((k + bs.length : ℕ) : ℝ≥0) * h))) ∂wienerMeasure
        = ∫⁻ w in A, ENNReal.ofReal (Real.exp (-(θ ^ 2 * ((k : ℝ≥0) * h : ℝ≥0) / 2))
            * (Real.cosh (θ * w.1 ((k : ℝ≥0) * h)) * gridSurvival h θ bs (w.1 ((k : ℝ≥0) * h))))
            ∂wienerMeasure := by
  have hP := isProbabilityMeasure_wienerMeasure
  have hB := isPreBrownianReal_coordinate
  have hcm := Real.measurable_cosh
  induction bs with
  | nil =>
    intro k A hA
    simp [gridEvent, gridSurvival]
  | cons b bs ih =>
    intro k A hA
    set s : ℝ≥0 := (k : ℝ≥0) * h with hs
    set t : ℝ≥0 := ((k + 1 : ℕ) : ℝ≥0) * h with ht
    have hts : t = s + h := by rw [ht, hs]; push_cast; ring
    have hst : s ≤ t := by rw [hts]; exact le_self_add
    have hAm : MeasurableSet A := pathFiltration.le s _ hA
    have hSm := gridSurvival_mem h θ bs
    set C : Set PathSpace := {w | |w.1 t| ≤ b} with hC
    have hCt : MeasurableSet[pathFiltration t] C :=
      measurableSet_le (continuous_abs.measurable.comp
        (stronglyAdapted_bmFiltration measurable_coordinate t).measurable) measurable_const
    have hCm : MeasurableSet C := pathFiltration.le t _ hCt
    have e : k + (b :: bs).length = k + 1 + bs.length := by simp only [List.length_cons]; omega
    have h1 := ih (k + 1) (A ∩ C) ((pathFiltration.mono hst _ hA).inter hCt)
    rw [e]
    change ∫⁻ w in A ∩ (C ∩ gridEvent h bs (k + 1)), _ ∂wienerMeasure = _
    rw [← Set.inter_assoc, h1]
    set f : ℝ → ℝ := fun y => if |y| ≤ b then gridSurvival h θ bs y else 0 with hf
    have hfm : Measurable f :=
      Measurable.ite (measurableSet_le (by fun_prop) measurable_const) hSm.1 measurable_const
    have f0 : ∀ y, 0 ≤ f y := fun y => by
      simp only [hf]; split_ifs
      · exact (hSm.2 y).1
      · exact le_rfl
    have f1 : ∀ y, f y ≤ 1 := fun y => by
      simp only [hf]; split_ifs
      · exact (hSm.2 y).2
      · exact zero_le_one
    have heven : ∀ y, f (-y) = f y := fun y => by
      simp only [hf, abs_neg]
      congr 1
      exact le_antisymm (gridSurvival_le hh bs θ θ y (-y) le_rfl (abs_neg y).ge)
        (gridSurvival_le hh bs θ θ (-y) y le_rfl (abs_neg y).le)
    set G : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (-(θ ^ 2 * (s + h : ℝ) / 2))
      * (Real.cosh (θ * y) * f y)) with hG
    have hGm : Measurable G := by fun_prop
    have h2 : ∫⁻ w in A ∩ C, ENNReal.ofReal (Real.exp (-(θ ^ 2 * (t : ℝ) / 2))
          * (Real.cosh (θ * w.1 t) * gridSurvival h θ bs (w.1 t))) ∂wienerMeasure
        = ∫⁻ w, A.indicator 1 w * G (w.1 s + (w.1 t - w.1 s)) ∂wienerMeasure := by
      rw [← lintegral_indicator (hAm.inter hCm)]
      refine lintegral_congr fun w => ?_
      rw [add_sub_cancel, hG]
      by_cases hwA : w ∈ A
      · by_cases hwC : w ∈ C
        · have h3 : f (w.1 t) = gridSurvival h θ bs (w.1 t) := ite_eq_left hwC
          rw [Set.indicator_of_mem (Set.mem_inter hwA hwC), Set.indicator_of_mem hwA]
          simp only [Pi.one_apply, one_mul, ← h3]
          rw [← NNReal.coe_add, ← hts]
        · have h3 : f (w.1 t) = 0 := ite_eq_right hwC
          rw [Set.indicator_of_notMem fun h => hwC h.2]
          simp [h3]
      · rw [Set.indicator_of_notMem fun h => hwA h.1, Set.indicator_of_notMem hwA, zero_mul]
    have hAi : Measurable (A.indicator (1 : PathSpace → ℝ≥0∞)) := measurable_one.indicator hAm
    have hZ : Measurable fun w : PathSpace => (A.indicator (1 : PathSpace → ℝ≥0∞) w, w.1 s) :=
      hAi.prodMk (measurable_coordinate s)
    have hξ : Measurable fun w : PathSpace => w.1 t - w.1 s :=
      (measurable_coordinate t).sub (measurable_coordinate s)
    have hind : IndepFun (fun w : PathSpace => w.1 t - w.1 s)
        (fun w : PathSpace => (A.indicator (1 : PathSpace → ℝ≥0∞) w, w.1 s)) wienerMeasure := by
      rw [IndepFun_iff_Indep]
      refine indep_of_indep_of_le_right (indep_increment_bmFiltration hB measurable_coordinate hst)
        (measurable_iff_comap_le.1 ?_)
      have h5 : Measurable[pathFiltration s] (A.indicator (1 : PathSpace → ℝ≥0∞)) :=
        Measurable.indicator (m := pathFiltration s) measurable_const hA
      exact h5.prodMk
        (stronglyAdapted_bmFiltration measurable_coordinate s).measurable
    have h3 := lintegral_indep_step (P := wienerMeasure) hξ hZ hind
      (Φ := fun p => p.2.1 * G (p.2.2 + p.1)) (by fun_prop)
    have hlaw : wienerMeasure.map (fun w : PathSpace => w.1 t - w.1 s) = gaussianReal 0 h := by
      have h4 := (hB.hasLaw_sub t s).map_eq
      have h5 : nndist t.1 s.1 = h := by
        rw [← NNReal.coe_inj, coe_nndist_val, hts, NNReal.coe_add, add_sub_cancel_left,
          abs_of_nonneg h.coe_nonneg]
      rw [h5] at h4
      exact h4
    beta_reduce at h3
    rw [h2, h3, hlaw, ← lintegral_indicator hAm]
    refine lintegral_congr fun w => ?_
    rw [lintegral_const_mul _ (by fun_prop)]
    have h6 := lintegral_gridStep hh θ (w.1 s) s hfm f0 f1 heven
    by_cases hwA : w ∈ A
    · rw [Set.indicator_of_mem hwA, Set.indicator_of_mem hwA, Pi.one_apply, one_mul]
      exact h6
    · rw [Set.indicator_of_notMem hwA, Set.indicator_of_notMem hwA, zero_mul]

/-- A grid event does not depend on the sign of the path. -/
theorem negPath_mem_gridEvent {h : ℝ≥0} {bs : List ℝ} {k : ℕ} {w : PathSpace} :
    negPath w ∈ gridEvent h bs k ↔ w ∈ gridEvent h bs k := by
  simp only [mem_gridEvent, negPath, abs_neg]

/-- **The probability of a grid event under a drift** is the survival probability computed
backwards. -/
theorem measure_gridEvent {h : ℝ≥0} (hh : h ≠ 0) (θ : ℝ) (bs : List ℝ) :
    wienerMeasure {w | driftPath θ w ∈ gridEvent h bs 0}
      = ENNReal.ofReal (gridSurvival h θ bs 0) := by
  have hP := isProbabilityMeasure_wienerMeasure
  have hB := isPreBrownianReal_coordinate
  have hcm := Real.measurable_cosh
  set T : ℝ≥0 := ((0 + bs.length : ℕ) : ℝ≥0) * h with hT
  set E := gridEvent h bs 0 with hE
  have hEm : MeasurableSet E := pathFiltration.le T _ (measurableSet_gridEvent h bs 0)
  have h1 := drift_law_eq_tilt hB measurable_coordinate (fun w => w.2) θ
    (fun w => (driftPath θ w).2) T (measurableSet_gridEvent h bs 0)
  have h1' : wienerMeasure {w | driftPath θ w ∈ E}
      = ∫⁻ w in E, ENNReal.ofReal (Real.exp (θ * w.1 T - θ ^ 2 * T / 2)) ∂wienerMeasure := h1
  have hmT := measurable_coordinate T
  have hm1 : Measurable fun w : PathSpace =>
      ENNReal.ofReal (Real.exp (θ * w.1 T - θ ^ 2 * T / 2)) :=
    ((hmT.const_mul θ).sub_const _).exp.ennreal_ofReal
  have hm2 : Measurable fun w : PathSpace =>
      ENNReal.ofReal (Real.exp (-(θ * w.1 T) - θ ^ 2 * T / 2)) :=
    ((hmT.const_mul θ).neg.sub_const _).exp.ennreal_ofReal
  have h2 : ∫⁻ w in E, ENNReal.ofReal (Real.exp (θ * w.1 T - θ ^ 2 * T / 2)) ∂wienerMeasure
      = ∫⁻ w in E, ENNReal.ofReal (Real.exp (-(θ * w.1 T) - θ ^ 2 * T / 2)) ∂wienerMeasure := by
    conv_lhs => rw [← map_negPath_wienerMeasure]
    rw [setLIntegral_map hEm hm1 measurable_negPath]
    have e : negPath ⁻¹' E = E := Set.ext fun w => negPath_mem_gridEvent
    rw [e]
    refine lintegral_congr fun w => ?_
    simp only [negPath, mul_neg]
  have h3 : ∫⁻ w in E, ENNReal.ofReal (Real.exp (-(θ ^ 2 * (T : ℝ) / 2))
        * Real.cosh (θ * w.1 T)) ∂wienerMeasure
      = ∫⁻ w in E, ENNReal.ofReal (Real.exp (θ * w.1 T - θ ^ 2 * T / 2)) ∂wienerMeasure := by
    have e2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    have h4 : ∀ w : PathSpace, ENNReal.ofReal (Real.exp (-(θ ^ 2 * (T : ℝ) / 2))
          * Real.cosh (θ * w.1 T))
        = 2⁻¹ * (ENNReal.ofReal (Real.exp (θ * w.1 T - θ ^ 2 * T / 2))
          + ENNReal.ofReal (Real.exp (-(θ * w.1 T) - θ ^ 2 * T / 2))) := fun w => by
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, e2,
        ← ENNReal.ofReal_mul (by norm_num), Real.cosh_eq, sub_eq_add_neg, sub_eq_add_neg,
        Real.exp_add, Real.exp_add]
      congr 1
      ring
    simp only [h4]
    have hm3 : Measurable fun w : PathSpace =>
        ENNReal.ofReal (Real.exp (θ * w.1 T - θ ^ 2 * T / 2))
          + ENNReal.ofReal (Real.exp (-(θ * w.1 T) - θ ^ 2 * T / 2)) := hm1.add hm2
    rw [lintegral_const_mul _ hm3, lintegral_add_left hm1, ← h2, ← two_mul,
      ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have h5 := lintegral_gridEvent hh θ bs 0 Set.univ MeasurableSet.univ
  rw [Set.univ_inter, Measure.restrict_univ] at h5
  rw [h1', ← h3, h5]
  have h6 : ∀ᵐ w ∂wienerMeasure, w.1 0 = 0 := hB.eval_zero_ae_eq_zero
  rw [lintegral_congr_ae (g := fun _ => ENNReal.ofReal (gridSurvival h θ bs 0)) ?_, lintegral_const,
    measure_univ, mul_one]
  filter_upwards [h6] with w hw
  simp [hw]

/-! ## From the grid to continuous time -/

/-- The paths that stay weakly below the boundary up to time `t`. -/
def stayBelow (a : ℝ≥0 → ℝ) (t : ℝ≥0) : Set PathSpace := {w | ∀ s ≤ t, |w.1 s| ≤ a s}

/-- The levels of the boundary at the dyadic times `i t / 2ⁿ`, `1 ≤ i ≤ 2ⁿ`. -/
noncomputable def dyadicLevels (a : ℝ≥0 → ℝ) (t : ℝ≥0) (n : ℕ) : List ℝ :=
  (List.range (2 ^ n)).map fun i => a (((i + 1 : ℕ) : ℝ≥0) * (t / 2 ^ n))

/-- Membership in the dyadic grid event. -/
theorem mem_gridEvent_dyadic {a : ℝ≥0 → ℝ} {t : ℝ≥0} {n : ℕ} {w : PathSpace} :
    w ∈ gridEvent (t / 2 ^ n) (dyadicLevels a t n) 0 ↔
      ∀ i < 2 ^ n, |w.1 (((i + 1 : ℕ) : ℝ≥0) * (t / 2 ^ n))|
        ≤ a (((i + 1 : ℕ) : ℝ≥0) * (t / 2 ^ n)) := by
  rw [mem_gridEvent]
  simp [dyadicLevels]

/-- The dyadic grid events shrink to the event of staying below the boundary. -/
theorem stayBelow_eq_iInter {a : ℝ≥0 → ℝ} (ha : Continuous a) {t : ℝ≥0} (ht : t ≠ 0) :
    stayBelow a t = ⋂ n : ℕ, gridEvent (t / 2 ^ n) (dyadicLevels a t n) 0 := by
  ext w
  simp only [Set.mem_iInter, mem_gridEvent_dyadic]
  constructor
  · intro h n i hi
    refine h _ ?_
    have h1 : ((i + 1 : ℕ) : ℝ≥0) ≤ 2 ^ n := by exact_mod_cast hi
    calc ((i + 1 : ℕ) : ℝ≥0) * (t / 2 ^ n) ≤ 2 ^ n * (t / 2 ^ n) := by gcongr
      _ = t := by field_simp
  · intro h
    have hcl : IsClosed {s : ℝ≥0 | |w.1 s| ≤ a s} := isClosed_le w.2.abs ha
    have hpos : ∀ s ≤ t, s ≠ 0 → |w.1 s| ≤ a s := fun s hs hs0 => by
      have h1 : Tendsto (fun n => dyadicUp n (s / t) * t) atTop (𝓝 s) := by
        have h2 := (tendsto_dyadicUp (s / t)).mul_const t
        rwa [div_mul_cancel₀ _ ht] at h2
      refine hcl.mem_of_tendsto h1 (Eventually.of_forall fun n => ?_)
      have h3 : 0 < ⌈s / t * 2 ^ n⌉₊ := Nat.ceil_pos.2 (by positivity)
      have h4 : ⌈s / t * 2 ^ n⌉₊ ≤ 2 ^ n := by
        refine Nat.ceil_le.2 ?_
        push_cast
        exact mul_le_of_le_one_left' (div_le_one_of_le₀ hs zero_le)
      have h5 := h n (⌈s / t * 2 ^ n⌉₊ - 1) (by omega)
      rw [Nat.sub_add_cancel h3] at h5
      have e : dyadicUp n (s / t) * t = (⌈s / t * 2 ^ n⌉₊ : ℝ≥0) * (t / 2 ^ n) := by
        rw [dyadicUp]; ring
      rw [Set.mem_ofPred_eq, e]
      exact h5
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0
      have h1 : Tendsto (fun n : ℕ => t * (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 0) := by
        have h2 := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 2) (by
          rw [← NNReal.coe_lt_coe]; norm_num)).const_mul t
        rwa [mul_zero] at h2
      refine hcl.mem_of_tendsto h1 (Eventually.of_forall fun n => hpos _ ?_ (by positivity))
      exact mul_le_of_le_one_right' (pow_le_one₀ zero_le (by
        rw [← NNReal.coe_le_coe]; norm_num))
    · exact hpos s hs hs0

/-- **Staying below the boundary up to time `t` is less likely for a larger drift.** -/
theorem measure_stayBelow_le {a : ℝ≥0 → ℝ} (ha : Continuous a) {θ θ' : ℝ} (hθ : |θ| ≤ |θ'|)
    (t : ℝ≥0) : wienerMeasure {w | driftPath θ' w ∈ stayBelow a t}
      ≤ wienerMeasure {w | driftPath θ w ∈ stayBelow a t} := by
  have hP := isProbabilityMeasure_wienerMeasure
  by_cases ht : t = 0
  · subst ht
    refine measure_mono fun w hw s hs => ?_
    have h1 := hw s hs
    rw [nonpos_iff_eq_zero.1 hs] at h1 ⊢
    simpa [driftPath] using h1
  · have hstep : ∀ n : ℕ, t / 2 ^ n ≠ 0 := fun n => by positivity
    have hlim : ∀ θ, Tendsto (fun n => wienerMeasure
        {w | driftPath θ w ∈ gridEvent (t / 2 ^ n) (dyadicLevels a t n) 0}) atTop
        (𝓝 (wienerMeasure {w | driftPath θ w ∈ stayBelow a t})) := fun θ => by
      have h1 := tendsto_measure_iInter_atTop (μ := wienerMeasure)
        (s := fun n => {w | driftPath θ w ∈ gridEvent (t / 2 ^ n) (dyadicLevels a t n) 0})
        (fun n => (measurable_driftPath θ (pathFiltration.le _ _
          (measurableSet_gridEvent _ _ _))).nullMeasurableSet)
        (antitone_nat_of_succ_le fun n w hw => ?_) ⟨0, measure_ne_top _ _⟩
      · have e : {w | driftPath θ w ∈ stayBelow a t}
            = ⋂ n : ℕ, {w | driftPath θ w ∈ gridEvent (t / 2 ^ n) (dyadicLevels a t n) 0} := by
          rw [stayBelow_eq_iInter ha ht]
          ext w
          simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        rw [e]
        exact h1
      · have hw' := mem_gridEvent_dyadic.1 hw
        refine mem_gridEvent_dyadic.2 fun i hi => ?_
        have h2 := hw' (2 * i + 1) (by rw [pow_succ]; omega)
        have e : ((2 * i + 1 + 1 : ℕ) : ℝ≥0) * (t / 2 ^ (n + 1))
            = ((i + 1 : ℕ) : ℝ≥0) * (t / 2 ^ n) := by
          push_cast
          field_simp
          ring
        rwa [e] at h2
    refine le_of_tendsto_of_tendsto' (hlim θ') (hlim θ) fun n => ?_
    rw [measure_gridEvent (hstep n), measure_gridEvent (hstep n)]
    exact ENNReal.ofReal_le_ofReal (gridSurvival_le (hstep n) _ θ θ' 0 0 hθ le_rfl)

/-- **Not reaching the boundary by time `t` is less likely for a larger drift.** -/
theorem measure_no_hit_le {a : ℝ≥0 → ℝ} (ha : Continuous a) {θ θ' : ℝ} (hθ : |θ| ≤ |θ'|)
    (t : ℝ≥0) : wienerMeasure {w | ¬∃ s ≤ t, a s ≤ |(driftPath θ' w).1 s|}
      ≤ wienerMeasure {w | ¬∃ s ≤ t, a s ≤ |(driftPath θ w).1 s|} := by
  have e : ∀ θ, {w : PathSpace | ¬∃ s ≤ t, a s ≤ |(driftPath θ w).1 s|}
      = ⋃ n : ℕ, {w | driftPath θ w ∈ stayBelow (fun s => a s - 1 / ((n : ℝ) + 1)) t} := fun θ => by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, stayBelow, not_exists, not_and, not_le]
    constructor
    · intro h
      obtain ⟨s, hs, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMinOn
        ⟨0, le_rfl, zero_le⟩ (f := fun s => a s - |(driftPath θ w).1 s|)
        (ha.sub (driftPath θ w).2.abs).continuousOn
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (h s hs.2))
      refine ⟨n, fun r hr => ?_⟩
      have h1 : a s - |(driftPath θ w).1 s| ≤ a r - |(driftPath θ w).1 r| := hmin ⟨zero_le, hr⟩
      linarith
    · rintro ⟨n, h⟩ s hs
      have h1 := h s hs
      have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hmono : ∀ θ, Monotone fun n : ℕ =>
      {w | driftPath θ w ∈ stayBelow (fun s => a s - 1 / ((n : ℝ) + 1)) t} := by
    intro θ n m hnm w hw s hs
    have h1 := hw s hs
    have h2 : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by gcongr
    beta_reduce at h1 ⊢
    linarith
  rw [e, e, (hmono θ').measure_iUnion, (hmono θ).measure_iUnion]
  exact iSup_mono fun n => measure_stayBelow_le (ha.sub continuous_const) hθ t

/-! ## The response time -/

variable {ρ ρ' : Measure (Bool × ℝ≥0)} {δ δ' σ : ℝ} {b : ℝ≥0 → ℝ}

/-- **Easier trials are faster, in distribution** (Strzalecki, p. 129): in the time-dependent
model, if `|δ| ≤ |δ'|`, the probability of a response time above `t` is at least as large with
drift `δ` as with drift `δ'`. -/
theorem claim_9_5_time_dominance (hσ : 0 < σ) (hb : Continuous b) (h0 : 0 < b 0)
    (hn : ∀ t, 0 ≤ b t) (h : IsDDMPlus ρ δ σ b) (h' : IsDDMPlus ρ' δ' σ b) (hδ : |δ| ≤ |δ'|)
    (t : ℝ≥0) : timeLaw ρ' (Set.Ioi t) ≤ timeLaw ρ (Set.Ioi t) := by
  have hac : Continuous fun t => b t / σ := hb.div_const σ
  have key : ∀ {ρ δ}, IsDDMPlus ρ δ σ b → timeLaw ρ (Set.Ioi t)
      = wienerMeasure {w | ¬∃ s ≤ t, b s / σ ≤ |(driftPath (δ / σ) w).1 s|} := fun {ρ δ} h => by
    have hm : Measurable fun w => hitTime (fun t => b t / σ) (driftPath (δ / σ) w).1 :=
      (measurable_hitTime hac).comp (measurable_driftPath _)
    rw [isDDMPlus_timeLaw hσ hb h0 hn h, Measure.map_apply hm measurableSet_Ioi]
    refine measure_congr ?_
    filter_upwards [(isDDMPlus_path_law hσ hb h0 hn h).1] with w hw
    refine propext ?_
    change t < _ ↔ ¬ _
    rw [← hits_and_hitTime_le_iff (isClosed_hitSet hac (driftPath (δ / σ) w).2) t, not_and, not_le]
    exact ⟨fun h _ => h, fun h => h hw⟩
  rw [key h, key h']
  refine measure_no_hit_le hac ?_ t
  rw [abs_div, abs_div]
  gcongr

/-- **The chronometric function is decreasing in `|δ|`** (Strzalecki, p. 129): in the
time-dependent model the mean response time is at least as large for the smaller `|δ|`. The means
are taken in `[0, ∞]`. -/
theorem claim_9_5_chronometric (hσ : 0 < σ) (hb : Continuous b) (h0 : 0 < b 0)
    (hn : ∀ t, 0 ≤ b t) (h : IsDDMPlus ρ δ σ b) (h' : IsDDMPlus ρ' δ' σ b) (hδ : |δ| ≤ |δ'|) :
    ∫⁻ t : ℝ≥0, (t : ℝ≥0∞) ∂timeLaw ρ' ≤ ∫⁻ t : ℝ≥0, (t : ℝ≥0∞) ∂timeLaw ρ := by
  have key : ∀ μ : Measure ℝ≥0, ∫⁻ t : ℝ≥0, (t : ℝ≥0∞) ∂μ
      = ∫⁻ s in Set.Ioi (0 : ℝ), μ {t : ℝ≥0 | s < (t : ℝ)} := fun μ => by
    rw [← lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall fun t => t.coe_nonneg)
      NNReal.continuous_coe.aemeasurable]
    simp only [ENNReal.ofReal_coe_nnreal]
  rw [key, key]
  refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
  have e : {t : ℝ≥0 | s < (t : ℝ)} = Set.Ioi (⟨s, le_of_lt hs⟩ : ℝ≥0) := rfl
  rw [e]
  exact claim_9_5_time_dominance hσ hb h0 hn h h' hδ _

end Strzalecki.ResponseTimes
