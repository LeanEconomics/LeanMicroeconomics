/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiResponseTimes.PathLaw
import StrzaleckiResponseTimes.HittingTime
import StrzaleckiResponseTimes.OptionalSampling

/-!
# Where and when a Brownian motion with drift reaches a symmetric boundary

The probabilistic core of Strzalecki, *Stochastic Choice Theory*, Theorems 9.7 and 9.9
(pp. 127-129). On path space with the law of Brownian motion (`wienerMeasure`) let `a` be a
continuous boundary. `hitMeasure a` is the law of the hitting time on the event that the
driftless motion leaves through the upper boundary. By the symmetry of Brownian motion it is also
the law on the event of leaving through the lower one. The change of measure
`exp (θ W - θ² t / 2)`, evaluated at the hitting time by optional sampling, shows that with
drift `θ` the two laws have densities `exp (θ a t - θ² t / 2)` and `exp (-θ a t - θ² t / 2)` with
respect to `hitMeasure a` (`drift_upper_law`, `drift_lower_law`). The logit formulas of the
chapter are the ratio of these densities.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-! ## The exponential martingale -/

/-- The process `exp (c W t - c² t / 2)` is a martingale for the natural filtration of `W`. -/
theorem martingale_exp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t)) (c : ℝ) :
    Martingale (fun (t : ℝ≥0) ω => Real.exp (c * W t ω - c ^ 2 * t / 2)) (bmFiltration W hW) P := by
  have hP : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hAd := stronglyAdapted_bmFiltration hW
  have hsm : ∀ t : ℝ≥0, StronglyMeasurable[bmFiltration W hW t]
      fun ω => Real.exp (c * W t ω - c ^ 2 * t / 2) := fun t =>
    (Real.continuous_exp.measurable.comp
      (((hAd t).measurable.const_mul c).sub_const _)).stronglyMeasurable
  have hint : ∀ t : ℝ≥0, Integrable (fun ω => Real.exp (c * W t ω - c ^ 2 * t / 2)) P := fun t => by
    simp_rw [Real.exp_sub]
    exact (integrable_exp_of_gaussian (hB.isGaussianProcess.hasGaussianLaw_eval t) c).div_const _
  refine ⟨hsm, fun s t hst => ?_⟩
  set D : Ω → ℝ := fun ω => Real.exp (c * (W t ω - W s ω) - c ^ 2 * ((t : ℝ) - s) / 2) with hD
  have e : (fun ω => Real.exp (c * W t ω - c ^ 2 * t / 2))
      = (fun ω => Real.exp (c * W s ω - c ^ 2 * s / 2)) * D := by
    funext ω
    rw [Pi.mul_apply, hD, ← Real.exp_add]
    ring_nf
  have hDi : Integrable D P := by
    by_contra hn
    have := integral_exp_increment hB hst c
    rw [integral_undef hn] at this
    exact zero_ne_one this
  have h1 := condExp_mul_of_stronglyMeasurable_left (μ := P) (hsm s) (e ▸ hint t) hDi
  rw [← e] at h1
  filter_upwards [h1, condExp_exp_increment hB hW hst c] with ω h2 h3
  rw [h2, Pi.mul_apply, h3, mul_one]

/-- The exponential martingale is square integrable. -/
theorem memLp_exp_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal W P) (c : ℝ) (t : ℝ≥0) :
    MemLp (fun ω => Real.exp (c * W t ω - c ^ 2 * t / 2)) 2 P := by
  have hm := hB.aemeasurable t
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have h := (integrable_exp_of_gaussian (hB.isGaussianProcess.hasGaussianLaw_eval t)
    (2 * c)).mul_const (Real.exp (-(c ^ 2 * t)))
  refine h.congr (Eventually.of_forall fun ω => ?_)
  simp only [← Real.exp_add, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-! ## The law of Brownian motion on path space -/

/-- The law of Brownian motion on path space. -/
noncomputable def wienerMeasure : Measure PathSpace :=
  gaussSeq.map (pathOf bmPath continuous_bmPath)

/-- The law of Brownian motion is a probability measure. -/
theorem isProbabilityMeasure_wienerMeasure : IsProbabilityMeasure wienerMeasure := by
  have := isProbabilityMeasure_gaussSeq
  have hm := measurable_pathOf measurable_bmPath continuous_bmPath
  refine ⟨?_⟩
  rw [wienerMeasure, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- The coordinate process is a Brownian motion under `wienerMeasure`. -/
theorem isPreBrownianReal_coordinate :
    IsPreBrownianReal (fun t (w : PathSpace) => w.1 t) wienerMeasure := by
  have hm : ∀ I : Finset ℝ≥0, Measurable fun w : PathSpace => I.restrict (w.1 ·) := fun I =>
    Measurable.of_eval fun i => measurable_coordinate i.1
  refine ⟨fun I => ⟨(hm I).aemeasurable, ?_⟩⟩
  rw [wienerMeasure, Measure.map_map (hm I) (measurable_pathOf measurable_bmPath _)]
  exact (isPreBrownianReal_bmPath.hasLaw I).map_eq

/-- Every Brownian motion with continuous paths has the law `wienerMeasure` on path space. -/
theorem map_pathOf_eq_wienerMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hc : ∀ ω, Continuous fun t => W t ω) : P.map (pathOf W hc) = wienerMeasure :=
  brownian_path_law_unique hB isPreBrownianReal_bmPath hW measurable_bmPath hc continuous_bmPath

/-- The path with the opposite sign. -/
def negPath (w : PathSpace) : PathSpace := ⟨fun t => -w.1 t, w.2.neg⟩

/-- The path with a linear drift added. -/
def driftPath (θ : ℝ) (w : PathSpace) : PathSpace :=
  ⟨fun t => w.1 t + θ * t, w.2.add (continuous_const.mul NNReal.continuous_coe)⟩

/-- Changing the sign of a path is measurable. -/
theorem measurable_negPath : Measurable negPath :=
  (Measurable.of_eval fun t => (measurable_coordinate t).neg).subtype_mk

/-- Adding a drift to a path is measurable. -/
theorem measurable_driftPath (θ : ℝ) : Measurable (driftPath θ) :=
  (Measurable.of_eval fun t => (measurable_coordinate t).add_const _).subtype_mk

/-- **Symmetry**: the law of Brownian motion does not change when the sign of the path is
changed. -/
theorem map_negPath_wienerMeasure : wienerMeasure.map negPath = wienerMeasure :=
  map_pathOf_eq_wienerMeasure (W := fun t (w : PathSpace) => -w.1 t)
    isPreBrownianReal_coordinate.neg (fun t => (measurable_coordinate t).neg) fun w => w.2.neg

/-! ## Leaving through the upper or the lower boundary -/

/-- The paths that reach the boundary, and are on the upper one at that time. -/
def upperHit (a : ℝ≥0 → ℝ) : Set PathSpace :=
  {w | Hits a w.1 ∧ w.1 (hitTime a w.1) = a (hitTime a w.1)}

/-- The paths that reach the boundary, and are on the lower one at that time. -/
def lowerHit (a : ℝ≥0 → ℝ) : Set PathSpace :=
  {w | Hits a w.1 ∧ w.1 (hitTime a w.1) = -a (hitTime a w.1)}

/-- A path and its mirror image reach the boundary together. -/
theorem hits_neg (a m : ℝ≥0 → ℝ) : Hits a (fun t => -m t) ↔ Hits a m := by simp [Hits]

/-- A path and its mirror image reach the boundary at the same time. -/
theorem hitTime_neg (a m : ℝ≥0 → ℝ) : hitTime a (fun t => -m t) = hitTime a m := by simp [hitTime]

/-- The mirror image leaves through the upper boundary if and only if the path leaves through the
lower one. -/
theorem negPath_mem_upperHit {a : ℝ≥0 → ℝ} {w : PathSpace} :
    negPath w ∈ upperHit a ↔ w ∈ lowerHit a := by
  simp only [upperHit, lowerHit, negPath, Set.mem_ofPred_eq, hits_neg, hitTime_neg,
    neg_eq_iff_eq_neg]

/-- Events about the hitting time and the value at that time are known when the boundary is
reached. -/
theorem measurableSet_path_hit_event {a : ℝ≥0 → ℝ} (ha : Continuous a) {B : Set (ℝ≥0 × ℝ)}
    (hB : MeasurableSet B) (t : ℝ≥0) :
    MeasurableSet[pathFiltration t] ({w : PathSpace | Hits a w.1 ∧
      (hitTime a w.1, w.1 (hitTime a w.1)) ∈ B} ∩ {w | hitTime a w.1 ≤ t}) :=
  measurableSet_hit_event (F := pathFiltration) (X := fun t (w : PathSpace) => w.1 t)
    (fun t => (stronglyAdapted_bmFiltration measurable_coordinate t).measurable) (fun w => w.2)
    (fun w => isClosed_hitSet ha w.2)
    (measurableSet_exists_hit
      (fun t => (stronglyAdapted_bmFiltration measurable_coordinate t).measurable)
      (fun w => w.2) ha) hB t

/-- Events about the hitting time and the value at that time are measurable. -/
theorem measurableSet_path_hit {a : ℝ≥0 → ℝ} (ha : Continuous a) {B : Set (ℝ≥0 × ℝ)}
    (hB : MeasurableSet B) : MeasurableSet {w : PathSpace | Hits a w.1 ∧
      (hitTime a w.1, w.1 (hitTime a w.1)) ∈ B} :=
  measurableSet_of_forall_inter_le (measurableSet_path_hit_event ha hB)

/-- The paths that reach the boundary form an event. -/
theorem measurableSet_hits {a : ℝ≥0 → ℝ} (ha : Continuous a) :
    MeasurableSet {w : PathSpace | Hits a w.1} := by
  simpa using measurableSet_path_hit ha MeasurableSet.univ

/-- The hitting time is a random variable on path space. -/
theorem measurable_hitTime {a : ℝ≥0 → ℝ} (ha : Continuous a) :
    Measurable fun w : PathSpace => hitTime a w.1 := by
  intro S hS
  have e : (fun w : PathSpace => hitTime a w.1) ⁻¹' S
      = {w : PathSpace | Hits a w.1 ∧ (hitTime a w.1, w.1 (hitTime a w.1)) ∈ Prod.fst ⁻¹' S} ∪
        ({w : PathSpace | Hits a w.1}ᶜ ∩ {_w | (0 : ℝ≥0) ∈ S}) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_compl_iff]
    by_cases h : Hits a w.1
    · simp [h]
    · have h0 : hitTime a w.1 = 0 := by
        have : {t | a t ≤ |w.1 t|} = ∅ := Set.eq_empty_of_forall_notMem fun t ht => h ⟨t, ht⟩
        rw [hitTime, this, NNReal.sInf_empty]
      simp [h, h0]
  rw [e]
  exact (measurableSet_path_hit ha (measurable_fst hS)).union
    ((measurableSet_hits ha).compl.inter (MeasurableSet.const _))

/-- Leaving through the upper boundary at a time in `S`, by time `t`, is known at time `t`. -/
theorem measurableSet_upperHit_event {a : ℝ≥0 → ℝ} (ha : Continuous a) {S : Set ℝ≥0}
    (hS : MeasurableSet S) (t : ℝ≥0) :
    MeasurableSet[pathFiltration t]
      ({w | w ∈ upperHit a ∧ hitTime a w.1 ∈ S} ∩ {w | hitTime a w.1 ≤ t}) := by
  have hB : MeasurableSet {p : ℝ≥0 × ℝ | p.2 = a p.1 ∧ p.1 ∈ S} :=
    (measurableSet_eq_fun measurable_snd (ha.measurable.comp measurable_fst)).inter
      (measurable_fst hS)
  convert! measurableSet_path_hit_event ha hB t using 3
  simp only [upperHit, Set.mem_ofPred_eq, and_assoc]

/-- Leaving through the upper boundary at a time in `S` is an event. -/
theorem measurableSet_upperHit {a : ℝ≥0 → ℝ} (ha : Continuous a) {S : Set ℝ≥0}
    (hS : MeasurableSet S) : MeasurableSet {w | w ∈ upperHit a ∧ hitTime a w.1 ∈ S} :=
  measurableSet_of_forall_inter_le (measurableSet_upperHit_event ha hS)

/-- Leaving through the lower boundary at a time in `S` is an event. -/
theorem measurableSet_lowerHit {a : ℝ≥0 → ℝ} (ha : Continuous a) {S : Set ℝ≥0}
    (hS : MeasurableSet S) : MeasurableSet {w | w ∈ lowerHit a ∧ hitTime a w.1 ∈ S} := by
  have h := measurable_negPath (measurableSet_upperHit ha hS)
  convert! h using 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, negPath_mem_upperHit]
  rw [show hitTime a (negPath w).1 = hitTime a w.1 from hitTime_neg a w.1]

/-- Leaving through the upper boundary is an event. -/
theorem measurableSet_upperHit_self {a : ℝ≥0 → ℝ} (ha : Continuous a) :
    MeasurableSet (upperHit a) := by
  have h := measurableSet_upperHit ha MeasurableSet.univ
  simp only [Set.mem_univ, and_true] at h
  exact h

/-- Leaving through the lower boundary is an event. -/
theorem measurableSet_lowerHit_self {a : ℝ≥0 → ℝ} (ha : Continuous a) :
    MeasurableSet (lowerHit a) := by
  have h := measurableSet_lowerHit ha MeasurableSet.univ
  simp only [Set.mem_univ, and_true] at h
  exact h

/-- The law of the hitting time of the driftless Brownian motion on the event of leaving through
the upper boundary. -/
noncomputable def hitMeasure (a : ℝ≥0 → ℝ) : Measure ℝ≥0 :=
  (wienerMeasure.restrict (upperHit a)).map fun w => hitTime a w.1

/-- `hitMeasure a` is a finite measure. -/
theorem isFiniteMeasure_hitMeasure (a : ℝ≥0 → ℝ) : IsFiniteMeasure (hitMeasure a) := by
  have := isProbabilityMeasure_wienerMeasure
  unfold hitMeasure
  infer_instance

/-- The density of the law of the hitting time with drift `θ` on the event of leaving through the
upper boundary, with respect to `hitMeasure a`. -/
noncomputable def hitDensity (a : ℝ≥0 → ℝ) (θ : ℝ) (t : ℝ≥0) : ℝ :=
  Real.exp (θ * a t - θ ^ 2 * t / 2)

/-- The density is measurable. -/
theorem measurable_hitDensity {a : ℝ≥0 → ℝ} (ha : Continuous a) (θ : ℝ) :
    Measurable (hitDensity a θ) := by
  have := ha.measurable
  unfold hitDensity
  fun_prop

/-- **Leaving through the upper boundary, with drift.** The Brownian motion with drift `θ` leaves
through the upper boundary at a time in `S` with probability
`∫_S exp (θ a t - θ² t / 2) d(hitMeasure a)`. -/
theorem drift_upper_law {a : ℝ≥0 → ℝ} (ha : Continuous a) (θ : ℝ) {S : Set ℝ≥0}
    (hS : MeasurableSet S) :
    wienerMeasure {w | driftPath θ w ∈ upperHit a ∧ hitTime a (driftPath θ w).1 ∈ S}
      = ∫⁻ t in S, ENNReal.ofReal (hitDensity a θ t) ∂hitMeasure a := by
  have hP := isProbabilityMeasure_wienerMeasure
  have hB := isPreBrownianReal_coordinate
  have hdm := (measurable_hitDensity ha θ).ennreal_ofReal
  have key : ∀ n : ℕ,
      wienerMeasure {w | driftPath θ w ∈ upperHit a ∧
          hitTime a (driftPath θ w).1 ∈ S ∩ Set.Iic (n : ℝ≥0)}
        = ∫⁻ t in S ∩ Set.Iic (n : ℝ≥0), ENNReal.ofReal (hitDensity a θ t) ∂hitMeasure a := by
    intro n
    set E : Set PathSpace :=
      {w | w ∈ upperHit a ∧ hitTime a w.1 ∈ S} ∩ {w | hitTime a w.1 ≤ (n : ℝ≥0)} with hE
    have hEF : MeasurableSet[pathFiltration (n : ℝ≥0)] E := measurableSet_upperHit_event ha hS _
    have hEm : MeasurableSet E := pathFiltration.le _ _ hEF
    have h1 := drift_law_eq_tilt hB measurable_coordinate (fun w => w.2) θ
      (fun w => (driftPath θ w).2) (n : ℝ≥0) hEF
    have e1 : {w | driftPath θ w ∈ upperHit a ∧
          hitTime a (driftPath θ w).1 ∈ S ∩ Set.Iic (n : ℝ≥0)}
        = {w | pathOf (fun t (w : PathSpace) => w.1 t + θ * t)
            (fun w => (driftPath θ w).2) w ∈ E} := by
      ext w
      simp only [hE, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Iic, and_assoc]
      rfl
    rw [e1, h1]
    change ∫⁻ w in E, _ ∂wienerMeasure = _
    have hEt : ∀ t : ℝ≥0, MeasurableSet[pathFiltration t] (E ∩ {w | hitTime a w.1 ≤ t}) := by
      intro t
      have e2 : E ∩ {w | hitTime a w.1 ≤ t} = {w | w ∈ upperHit a ∧ hitTime a w.1 ∈ S} ∩
          {w | hitTime a w.1 ≤ min (n : ℝ≥0) t} := by
        ext w
        simp only [hE, Set.mem_inter_iff, Set.mem_ofPred_eq, le_min_iff, and_assoc]
      rw [e2]
      exact pathFiltration.mono (min_le_right _ _) _ (measurableSet_upperHit_event ha hS _)
    obtain ⟨h2, h3⟩ := optional_sampling_upto (martingale_exp hB measurable_coordinate θ)
      (memLp_exp_martingale hB θ (n : ℝ≥0)) (fun w => by have := w.2; fun_prop)
      (τ := fun w => hitTime a w.1) hEt (fun w hw => hw.2)
    have h4 : ∫⁻ w in E, ENNReal.ofReal
        (Real.exp (θ * w.1 (n : ℝ≥0) - θ ^ 2 * ((n : ℝ≥0) : ℝ) / 2)) ∂wienerMeasure
        = ∫⁻ w in E, ENNReal.ofReal (hitDensity a θ (hitTime a w.1)) ∂wienerMeasure := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((memLp_exp_martingale hB θ (n : ℝ≥0)).integrable one_le_two).integrableOn
        (Eventually.of_forall fun w => (Real.exp_pos _).le), ← h3,
        ofReal_integral_eq_lintegral_ofReal (h2.integrable one_le_two)
          (Eventually.of_forall fun w => (Real.exp_pos _).le)]
      refine setLIntegral_congr_fun hEm fun w hw => ?_
      simp only [hitDensity]
      rw [hw.1.1.2]
    rw [h4, hitMeasure, Measure.restrict_map (measurable_hitTime ha) (hS.inter measurableSet_Iic),
      lintegral_map hdm (measurable_hitTime ha), Measure.restrict_restrict
        (measurable_hitTime ha (hS.inter measurableSet_Iic))]
    congr 2
    ext w
    simp only [hE, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Iic, Set.mem_preimage]
    tauto
  have hU : ⋃ n : ℕ, S ∩ Set.Iic (n : ℝ≥0) = S := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Iic, exists_and_left]
    exact ⟨fun h => h.1, fun h => ⟨h, exists_nat_ge t⟩⟩
  have hmono : Monotone fun n : ℕ => S ∩ Set.Iic (n : ℝ≥0) := fun m n hmn =>
    Set.inter_subset_inter_right _ (Set.Iic_subset_Iic.2 (by exact_mod_cast hmn))
  have hL : {w | driftPath θ w ∈ upperHit a ∧ hitTime a (driftPath θ w).1 ∈ S}
      = ⋃ n : ℕ, {w | driftPath θ w ∈ upperHit a ∧
          hitTime a (driftPath θ w).1 ∈ S ∩ Set.Iic (n : ℝ≥0)} := by
    ext w
    have hw := Set.ext_iff.1 hU (hitTime a (driftPath θ w).1)
    simp only [Set.mem_iUnion] at hw
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_and_left, hw]
  have hmono' : Monotone fun n : ℕ => {w | driftPath θ w ∈ upperHit a ∧
      hitTime a (driftPath θ w).1 ∈ S ∩ Set.Iic (n : ℝ≥0)} := fun m n hmn w hw =>
    ⟨hw.1, hmono hmn hw.2⟩
  rw [hL, hmono'.measure_iUnion]
  have hR : ∫⁻ t in S, ENNReal.ofReal (hitDensity a θ t) ∂hitMeasure a
      = ⨆ n : ℕ, ∫⁻ t in S ∩ Set.Iic (n : ℝ≥0),
          ENNReal.ofReal (hitDensity a θ t) ∂hitMeasure a := by
    have h5 := hmono.measure_iUnion
      (μ := (hitMeasure a).withDensity fun t => ENNReal.ofReal (hitDensity a θ t))
    rw [hU, withDensity_apply _ hS] at h5
    rw [h5]
    exact iSup_congr fun n => withDensity_apply _ (hS.inter measurableSet_Iic)
  rw [hR]
  exact iSup_congr key

/-- **Leaving through the lower boundary, with drift.** By symmetry the density is that of the
upper boundary with the drift `-θ`. -/
theorem drift_lower_law {a : ℝ≥0 → ℝ} (ha : Continuous a) (θ : ℝ) {S : Set ℝ≥0}
    (hS : MeasurableSet S) :
    wienerMeasure {w | driftPath θ w ∈ lowerHit a ∧ hitTime a (driftPath θ w).1 ∈ S}
      = ∫⁻ t in S, ENNReal.ofReal (hitDensity a (-θ) t) ∂hitMeasure a := by
  rw [← drift_upper_law ha (-θ) hS]
  have hm : MeasurableSet
      {w | driftPath (-θ) w ∈ upperHit a ∧ hitTime a (driftPath (-θ) w).1 ∈ S} :=
    measurable_driftPath (-θ) (measurableSet_upperHit ha hS)
  conv_rhs => rw [← map_negPath_wienerMeasure, Measure.map_apply measurable_negPath hm]
  congr 1
  ext w
  have e : driftPath (-θ) (negPath w) = negPath (driftPath θ w) := by
    refine Subtype.ext (funext fun t => ?_)
    simp only [driftPath, negPath]
    ring
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, e, negPath_mem_upperHit]
  rw [show hitTime a (negPath (driftPath θ w)).1 = hitTime a (driftPath θ w).1 from hitTime_neg a _]

end Strzalecki.ResponseTimes
