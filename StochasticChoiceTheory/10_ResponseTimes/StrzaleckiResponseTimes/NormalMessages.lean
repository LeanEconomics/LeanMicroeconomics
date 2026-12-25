/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiResponseTimes.WaldStopping
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.CDF

/-!
# Normal messages

Strzalecki, *Stochastic Choice Theory*, Section 9.3 (p. 125): the messages of the Wald model. In the
state `ℓ` they are i.i.d. Normal with mean `η` and variance `σ²`, in the state `r` the mean is `-η`.
The two laws have densities with respect to the Normal law with mean zero, so the Wald model is a
case of the two-state model with i.i.d. messages. The module also has the law of the running sum
and the facts about the standard Normal distribution function that the chapter uses.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- The variance `σ²` as a nonnegative number. -/
def varOf (σ : ℝ) : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩

theorem varOf_ne_zero {σ : ℝ} (hσ : 0 < σ) : varOf σ ≠ 0 := by
  intro h
  have : ((varOf σ : ℝ≥0) : ℝ) = 0 := by rw [h]; rfl
  exact (pow_pos hσ 2).ne' this

/-- The density of the Normal law with mean `d` with respect to that with mean zero. -/
noncomputable def shiftDensity (d σ : ℝ) (m : ℝ) : ℝ :=
  Real.exp (d * m / σ ^ 2 - d ^ 2 / (2 * σ ^ 2))

theorem shiftDensity_pos (d σ m : ℝ) : 0 < shiftDensity d σ m := Real.exp_pos _

theorem measurable_shiftDensity (d σ : ℝ) : Measurable (shiftDensity d σ) := by
  unfold shiftDensity
  fun_prop

theorem gaussianReal_eq_withDensity (d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    gaussianReal d (varOf σ) = (gaussianReal 0 (varOf σ)).withDensity
      fun m => ENNReal.ofReal (shiftDensity d σ m) := by
  have hv := varOf_ne_zero hσ
  rw [gaussianReal_of_var_ne_zero d hv, gaussianReal_of_var_ne_zero 0 hv,
    ← withDensity_mul _ (measurable_gaussianPDF 0 (varOf σ))
      (measurable_shiftDensity d σ).ennreal_ofReal]
  congr 1
  funext m
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  unfold gaussianPDFReal shiftDensity
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 2
  change -(m - d) ^ 2 / (2 * σ ^ 2) = -(m - 0) ^ 2 / (2 * σ ^ 2) +
    (d * m / σ ^ 2 - d ^ 2 / (2 * σ ^ 2))
  field_simp
  ring

theorem lintegral_shiftDensity (d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫⁻ m, ENNReal.ofReal (shiftDensity d σ m) ∂(gaussianReal 0 (varOf σ)) = 1 := by
  have h := measure_univ (μ := gaussianReal d (varOf σ))
  rwa [gaussianReal_eq_withDensity d hσ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h

theorem integrable_shiftDensity (d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (shiftDensity d σ) (gaussianReal 0 (varOf σ)) := by
  refine ⟨(measurable_shiftDensity d σ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun m => (shiftDensity_pos d σ m).le),
    lintegral_shiftDensity d hσ]
  exact ENNReal.one_lt_top

theorem integral_shiftDensity (d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ m, shiftDensity d σ m ∂(gaussianReal 0 (varOf σ)) = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun m => (shiftDensity_pos d σ m).le)
    (measurable_shiftDensity d σ).aestronglyMeasurable, lintegral_shiftDensity d hσ,
    ENNReal.toReal_one]

/-- The messages of the Wald model (Strzalecki, p. 125). -/
noncomputable def normalPair (η : ℝ) {σ : ℝ} (hσ : 0 < σ) : SignalPair ℝ where
  ref := gaussianReal 0 (varOf σ)
  prob := inferInstance
  dl := shiftDensity η σ
  dr := shiftDensity (-η) σ
  dl_meas := measurable_shiftDensity _ _
  dr_meas := measurable_shiftDensity _ _
  dl_nonneg m := (shiftDensity_pos _ _ m).le
  dr_nonneg m := (shiftDensity_pos _ _ m).le
  dl_int := integrable_shiftDensity _ hσ
  dr_int := integrable_shiftDensity _ hσ
  dl_one := integral_shiftDensity _ hσ
  dr_one := integral_shiftDensity _ hσ

/-- The drift `δ(s)` in the state `s` (Strzalecki, p. 125). -/
def driftOf (η : ℝ) (s : Bool) : ℝ := bif s then η else -η

/-- In the state `s` a message is Normal with mean `δ(s)` and variance `σ²`. -/
theorem messageLaw_normalPair (η : ℝ) {σ : ℝ} (hσ : 0 < σ) (s : Bool) :
    messageLaw (normalPair η hσ) s = gaussianReal (driftOf η s) (varOf σ) := by
  rw [gaussianReal_eq_withDensity _ hσ]
  cases s <;> rfl

/-- The reflection `m ↦ -m` exchanges the two message laws. -/
theorem isSymmetricPair_normalPair (η : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IsSymmetricPair (normalPair η hσ) := by
  refine ⟨MeasurableEquiv.neg ℝ, ⟨measurable_neg, ?_⟩, fun m => ?_, fun m => ?_⟩
  · change (gaussianReal 0 (varOf σ)).map (fun x => -x) = gaussianReal 0 (varOf σ)
    rw [gaussianReal_map_neg, neg_zero]
  · change shiftDensity η σ (-m) = shiftDensity (-η) σ m
    unfold shiftDensity
    congr 1
    ring
  · change shiftDensity (-η) σ (-m) = shiftDensity η σ m
    unfold shiftDensity
    congr 1
    ring

/-- The sum of the first `t` of a sequence of i.i.d. Normal messages is Normal. -/
theorem map_sum_gaussian (d : ℝ) (v : ℝ≥0) (t : ℕ) :
    (Measure.infinitePi fun _ : ℕ => gaussianReal d v).map
      (fun m => ∑ i ∈ Finset.range t, m i) = gaussianReal (t * d) (t * v) := by
  have hind : iIndepFun (fun (i : ℕ) (m : ℕ → ℝ) => m i)
      (Measure.infinitePi fun _ : ℕ => gaussianReal d v) :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  induction t with
  | zero => simp
  | succ t ih =>
    have hs : HasLaw (fun m : ℕ → ℝ => ∑ i ∈ Finset.range t, m i)
        (gaussianReal (t * d) (t * v)) (Measure.infinitePi fun _ : ℕ => gaussianReal d v) :=
      ⟨(Finset.measurable_sum _ fun i _ => measurable_pi_apply i).aemeasurable, ih⟩
    have h1 : HasLaw (fun m : ℕ → ℝ => m t) (gaussianReal d v)
        (Measure.infinitePi fun _ : ℕ => gaussianReal d v) :=
      ⟨(measurable_pi_apply t).aemeasurable, Measure.infinitePi_map_eval _ t⟩
    have h2 := hind.indepFun_finsetSum_of_notMem (fun i => measurable_pi_apply i)
      (s := Finset.range t) (i := t) (by simp)
    have h3 : (∑ i ∈ Finset.range t, fun m : ℕ → ℝ => m i) =
        fun m : ℕ → ℝ => ∑ i ∈ Finset.range t, m i := by
      funext m; simp
    rw [h3] at h2
    have h4 := gaussianReal_add_gaussianReal_of_indepFun h2 hs h1
    have h5 : ((fun m : ℕ → ℝ => ∑ i ∈ Finset.range t, m i) + fun m => m t) =
        fun m => ∑ i ∈ Finset.range (t + 1), m i := by
      funext m; simp [Finset.sum_range_succ]
    rw [h5] at h4
    rw [h4]
    congr 1
    · push_cast; ring
    · push_cast; ring

/-- The distribution function `Φ` of the standard Normal distribution. -/
noncomputable def normalCdf (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

theorem normalCdf_strictMono : StrictMono normalCdf := by
  intro a b hab
  have hd : Disjoint (Set.Iic a) (Set.Ioc a b) :=
    Set.disjoint_left.2 fun x h1 h2 => not_lt.2 h1 h2.1
  unfold normalCdf
  rw [cdf_eq_real, cdf_eq_real, ← Set.Iic_union_Ioc_eq_Iic hab.le,
    measureReal_union hd measurableSet_Ioc]
  have h : 0 < (gaussianReal 0 1).real (Set.Ioc a b) := by
    refine ENNReal.toReal_pos (fun h0 => ?_) (measure_ne_top _ _)
    have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at this
    linarith
  linarith

theorem normalCdf_neg (x : ℝ) : normalCdf (-x) = 1 - normalCdf x := by
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  unfold normalCdf
  rw [cdf_eq_real, cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic]
  have h : (gaussianReal 0 1).map (fun y => -y) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  conv_lhs => rw [← h]
  rw [map_measureReal_apply measurable_neg measurableSet_Iic]
  have e : (fun y : ℝ => -y) ⁻¹' Set.Iic (-x) = Set.Ici x := by
    ext y; simp
  rw [e]
  exact (measureReal_congr Ioi_ae_eq_Ici).symm

theorem normalCdf_zero : normalCdf 0 = 1 / 2 := by
  have := normalCdf_neg 0
  rw [neg_zero] at this
  linarith

theorem normalCdf_tendsto_atTop : Tendsto normalCdf atTop (𝓝 1) := tendsto_cdf_atTop _

/-- The upper tail of a Normal law in terms of `Φ`. -/
theorem gaussianReal_Ioi (d w : ℝ) {v : ℝ≥0} {s : ℝ} (hs : 0 < s) (hv : (v : ℝ) = s ^ 2) :
    (gaussianReal d v).real (Set.Ioi w) = 1 - normalCdf ((w - d) / s) := by
  have h : gaussianReal d v = (gaussianReal 0 1).map fun x => d + s * x := by
    have h1 : (fun x : ℝ => d + s * x) = (fun x => d + x) ∘ fun x => s * x := rfl
    rw [h1, ← Measure.map_map (measurable_const_add d) (measurable_const_mul s),
      gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · ring
    · rw [mul_one]
      exact NNReal.eq hv
  rw [h, map_measureReal_apply (by fun_prop) measurableSet_Ioi, normalCdf, cdf_eq_real,
    ← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_Ioi]
  rw [div_lt_iff₀ hs]
  constructor <;> intro h <;> linarith

/-- The probability of a correct guess from one message, in terms of the densities. -/
theorem integral_max_density {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) :
    ∫ m, max ((normalPair η hσ).dl m) ((normalPair η hσ).dr m) ∂(normalPair η hσ).ref =
      2 * normalCdf (η / σ) := by
  change ∫ m, max (shiftDensity η σ m) (shiftDensity (-η) σ m) ∂(gaussianReal 0 (varOf σ)) = _
  have hle : ∀ m : ℝ, shiftDensity (-η) σ m ≤ shiftDensity η σ m ↔ 0 ≤ m := by
    intro m
    unfold shiftDensity
    rw [Real.exp_le_exp]
    have h1 : η * m / σ ^ 2 - η ^ 2 / (2 * σ ^ 2) - (-η * m / σ ^ 2 - (-η) ^ 2 / (2 * σ ^ 2)) =
      2 * η / σ ^ 2 * m := by ring
    have h2 : 0 < 2 * η / σ ^ 2 := by positivity
    rw [← sub_nonneg, h1]
    exact mul_nonneg_iff_of_pos_left h2
  have hset : ∀ (d : ℝ) {A : Set ℝ}, MeasurableSet A →
      ∫ m in A, shiftDensity d σ m ∂(gaussianReal 0 (varOf σ)) =
        (gaussianReal d (varOf σ)).real A := by
    intro d A hA
    rw [Measure.real, gaussianReal_eq_withDensity d hσ, withDensity_apply _ hA,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun m => (shiftDensity_pos d σ m).le)
      (measurable_shiftDensity d σ).aestronglyMeasurable]
  have hv : ((varOf σ : ℝ≥0) : ℝ) = σ ^ 2 := rfl
  have hi : Integrable (fun m => max (shiftDensity η σ m) (shiftDensity (-η) σ m))
      (gaussianReal 0 (varOf σ)) :=
    (integrable_shiftDensity η hσ).sup (integrable_shiftDensity (-η) hσ)
  rw [← integral_add_compl (s := Set.Ioi 0) measurableSet_Ioi hi,
    setIntegral_congr_fun (g := shiftDensity η σ) measurableSet_Ioi
      fun m hm => max_eq_left ((hle m).2 (le_of_lt hm)),
    setIntegral_congr_fun (g := shiftDensity (-η) σ) measurableSet_Ioi.compl fun m hm => ?_,
    hset _ measurableSet_Ioi, hset _ measurableSet_Ioi.compl,
    probReal_compl_eq_one_sub measurableSet_Ioi, gaussianReal_Ioi η 0 hσ hv,
    gaussianReal_Ioi (-η) 0 hσ hv]
  · have e1 : (0 - η) / σ = -(η / σ) := by ring
    have e2 : (0 - -η) / σ = η / σ := by ring
    rw [e1, e2, normalCdf_neg]
    ring
  · have hm' : m ≤ 0 := not_lt.1 hm
    refine max_eq_right ?_
    rcases hm'.eq_or_lt with rfl | h
    · unfold shiftDensity; simp
    · exact (not_le.1 fun h2 => absurd ((hle m).1 h2) (not_le.2 h)).le

end Strzalecki.ResponseTimes
