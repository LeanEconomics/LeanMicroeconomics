/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import StrzaleckiRandomUtility.AdditiveUtility

/-!
# The law of comparative judgment

Strzalecki, *Stochastic Choice Theory*, Example 1.15 and footnote 13 (p. 17), with the stylized
facts of Example 1.5 (pp. 8-9). Thurstone's model: the perception of `x` is `γ(x) + ε(x)`, with `γ`
strictly increasing and `ε(x)` independent and normal with mean zero and standard deviation `σ`.

* `example_1_15`: `ρ(x, y) = Φ((γ(x) - γ(y)) / (σ √2))`, where `Φ` is the standard normal
  distribution function.
* S-shape means convex below some point and concave above it. It holds for `γ` affine and for
  `γ = log`, but not for every strictly increasing `γ` (`example_1_15_s_shape_printed_false`).
* With `γ = log` sensitivity is diminishing, also in the sense of footnote 8: the interquartile
  range is proportional to `y`.
* Neither the frequency of the menus nor the payoffs have an effect.
* "Probit in payoffs" gives a step function (footnote 13).
-/

namespace Strzalecki.RandomUtility

open MeasureTheory ProbabilityTheory

universe u

variable {X : Type u}

/-! ### The standard normal distribution function -/

/-- The standard normal distribution function `Φ`. -/
noncomputable def normalCDF (t : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Iic t)

theorem normalCDF_eq_cdf (t : ℝ) : normalCDF t = cdf (gaussianReal 0 1) t :=
  (cdf_eq_real _ t).symm

/-- The density of the standard normal distribution is the derivative of `Φ`. -/
theorem hasDerivAt_normalCDF (t : ℝ) :
    HasDerivAt normalCDF ((√(2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)) t := by
  have h0 : ∀ x, gaussianPDFReal 0 1 x = (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
    intro x
    simp [gaussianPDFReal]
  have hc : Continuous (gaussianPDFReal 0 1) := by
    rw [funext h0]
    fun_prop
  have hint : ∀ s, IntegrableOn (gaussianPDFReal 0 1) (Set.Iic s) := fun s =>
    (integrable_gaussianPDFReal 0 1).integrableOn
  have h1 : ∀ s, normalCDF s = ∫ x in Set.Iic s, gaussianPDFReal 0 1 x := by
    intro s
    rw [normalCDF, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg 0 1 x)]
  have h2 : normalCDF = fun s => normalCDF 0 + ∫ x in (0 : ℝ)..s, gaussianPDFReal 0 1 x := by
    funext s
    rw [← intervalIntegral.integral_Iic_sub_Iic (hint 0) (hint s), h1, h1]
    ring
  rw [h2, ← h0]
  exact (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _

theorem continuous_normalCDF : Continuous normalCDF :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_normalCDF t).continuousAt

theorem strictMono_normalCDF : StrictMono normalCDF := by
  refine strictMono_of_deriv_pos fun t => ?_
  rw [(hasDerivAt_normalCDF t).deriv]
  positivity

/-- `Φ(-t) = 1 - Φ(t)`. -/
theorem normalCDF_neg (t : ℝ) : normalCDF (-t) = 1 - normalCDF t := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h1 : gaussianReal 0 1 = (gaussianReal 0 1).map fun x => -x := by
    rw [gaussianReal_map_neg, neg_zero]
  have h2 : (gaussianReal 0 1).real (Set.Iic (-t)) = (gaussianReal 0 1).real (Set.Ici t) := by
    conv_lhs => rw [h1, map_measureReal_apply measurable_neg measurableSet_Iic]
    congr 1
    ext x
    exact neg_le_neg_iff (a := x) (b := t)
  rw [normalCDF, h2, normalCDF, ← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic]
  exact measureReal_congr Ioi_ae_eq_Ici.symm

/-- `Φ(0) = 1/2`. -/
theorem normalCDF_zero : normalCDF 0 = 1 / 2 := by
  have h := normalCDF_neg 0
  rw [neg_zero] at h
  linarith

theorem normalCDF_mem_Ioo (t : ℝ) : normalCDF t ∈ Set.Ioo 0 1 := by
  have h0 : ∀ s, 0 ≤ normalCDF s := fun s => measureReal_nonneg
  have h1 : ∀ s, normalCDF s ≤ 1 := fun s => measureReal_le_one
  exact ⟨(h0 (t - 1)).trans_lt (strictMono_normalCDF (by linarith)),
    (strictMono_normalCDF (by linarith : t < t + 1)).trans_le (h1 _)⟩

/-- `Φ` takes every value between zero and one. -/
theorem exists_normalCDF_eq {p : ℝ} (hp : p ∈ Set.Ioo 0 1) : ∃ q, normalCDF q = p := by
  have h1 : Filter.Tendsto normalCDF Filter.atBot (nhds 0) := by
    rw [funext normalCDF_eq_cdf]
    exact tendsto_cdf_atBot _
  have h2 : Filter.Tendsto normalCDF Filter.atTop (nhds 1) := by
    rw [funext normalCDF_eq_cdf]
    exact tendsto_cdf_atTop _
  obtain ⟨a, ha⟩ := (h1.eventually_lt_const hp.1).exists
  obtain ⟨b, hb⟩ := (h2.eventually_const_lt hp.2).exists
  exact mem_range_of_exists_le_of_exists_ge continuous_normalCDF ⟨a, ha.le⟩ ⟨b, hb.le⟩

/-! ### Thurstone's model -/

/-- **Thurstone's model** (Strzalecki, Example 1.15, p. 17): an additive random utility with
representative utility `γ` and shocks `ε(x)` that are independent and normal with mean zero and
standard deviation `σ`. -/
def IsThurstone (γ : X → ℝ) (σ : ℝ) (ρ : SCF X) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (ε : Ω → X → ℝ), ARURep P γ ε ρ ∧
    iIndepFun (fun x ω => ε ω x) P ∧
      ∀ x, P.map (fun ω => ε ω x) = gaussianReal 0 (σ ^ 2).toNNReal

/-- **Thurstone's model exists** for every `γ` and every `σ > 0`, on every set `X`. -/
theorem example_1_15_exists (γ : X → ℝ) {σ : ℝ} (hσ : 0 < σ) : ∃ ρ : SCF X, IsThurstone γ σ ρ := by
  have hv : (σ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  obtain ⟨hind, hlaw⟩ :=
    CE.StochasticChoice.canonical_shocks (X := X) (gaussianReal 0 (σ ^ 2).toNNReal)
  obtain ⟨ρ, hρ⟩ := exists_aruRep _ (ε := fun (e : X → ℝ) => e) measurable_id
    (isSmooth_of_independent hind (fun x => measurable_pi_apply x) fun x => by
      rw [hlaw x]
      exact gaussianReal_absolutelyContinuous 0 hv) γ
  exact ⟨ρ, X → ℝ, inferInstance, _, _, hρ, hind, hlaw⟩

/-- **Thurstone's model is a probit model** (Strzalecki, p. 17). -/
theorem example_1_15_probit {γ : X → ℝ} {σ : ℝ} {ρ : SCF X} (h : IsThurstone γ σ ρ) :
    HasProbitRep ρ := by
  obtain ⟨Ω, m, P, ε, h, hind, hlaw⟩ := h
  refine ⟨Ω, m, P, γ, ε, h, fun A => ?_⟩
  have hε : ∀ x, Measurable fun ω => ε ω x := measurable_pi_iff.1 h.measurable
  have h1 : ∀ x : A, HasGaussianLaw (fun ω => ε ω x) P := fun x => ⟨(hε x).aemeasurable, by
    rw [hlaw x]
    infer_instance⟩
  exact (iIndepFun.hasGaussianLaw h1 (hind.precomp Subtype.val_injective)).isGaussian_map

/-- **The difference of two independent normal shocks**: `P(ε(y) - ε(x) ≤ c) = Φ(c / (σ √2))`. -/
theorem normal_difference {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ε : Ω → X → ℝ} {σ : ℝ}
    (hσ : 0 < σ) (hind : iIndepFun (fun x ω => ε ω x) P) (hε : ∀ x, Measurable fun ω => ε ω x)
    (hlaw : ∀ x, P.map (fun ω => ε ω x) = gaussianReal 0 (σ ^ 2).toNNReal) {x y : X} (hxy : x ≠ y)
    (c : ℝ) : P.real {ω | ε ω y - ε ω x ≤ c} = normalCDF (c / (σ * √2)) := by
  have hs : 0 < σ * √2 := by positivity
  have h1 : IndepFun (fun ω => ε ω y) (fun ω => -ε ω x) P :=
    (hind.indepFun hxy.symm).comp measurable_id measurable_neg
  have h2 : HasLaw (fun ω => -ε ω x) (gaussianReal 0 (σ ^ 2).toNNReal) P := by
    refine ⟨(hε x).neg.aemeasurable, ?_⟩
    have h3 : P.map (fun ω => -ε ω x) = (P.map fun ω => ε ω x).map fun t => -t :=
      (Measure.map_map measurable_neg (hε x)).symm
    rw [h3, hlaw, gaussianReal_map_neg, neg_zero]
  have h3 := gaussianReal_add_gaussianReal_of_indepFun h1 ⟨(hε y).aemeasurable, hlaw y⟩ h2
  have hm : Measurable ((fun ω => ε ω y) + fun ω => -ε ω x) := (hε y).add (hε x).neg
  have h4 : (P.map ((fun ω => ε ω y) + fun ω => -ε ω x)).map (fun t => t / (σ * √2)) =
      gaussianReal 0 1 := by
    rw [h3, gaussianReal_map_div_const]
    congr 1
    · simp
    · refine NNReal.eq ?_
      have h5 : ((σ ^ 2).toNNReal : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (by positivity)
      rw [NNReal.coe_div, NNReal.coe_add, h5]
      change (σ ^ 2 + σ ^ 2) / (σ * √2) ^ 2 = 1
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      field_simp
      norm_num
  rw [normalCDF, ← h4, map_measureReal_apply (by fun_prop) measurableSet_Iic,
    map_measureReal_apply hm (measurableSet_Iic.preimage (by fun_prop))]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, Pi.add_apply]
  rw [div_le_div_iff_of_pos_right hs, ← sub_eq_add_neg]

/-- **Example 1.15, the law of comparative judgment** (Strzalecki, p. 17): in Thurstone's model
`ρ(x, y) = Φ((γ(x) - γ(y)) / (σ √2))`; with the convention `ρ(x, x) = 1/2` this is true also for
`x = y`. The function `γ` is arbitrary here. -/
theorem example_1_15 {γ : X → ℝ} {σ : ℝ} (hσ : 0 < σ) {ρ : SCF X} (h : IsThurstone γ σ ρ)
    (x y : X) : ρ.binary x y = normalCDF ((γ x - γ y) / (σ * √2)) := by
  classical
  by_cases hxy : x = y
  · rw [hxy, ρ.binary_self, sub_self, zero_div, normalCDF_zero]
  obtain ⟨Ω, m, P, ε, h, hind, hlaw⟩ := h
  rw [ρ.binary_of_ne hxy, h.ru.prob_eq _ x (by simp),
    ← normal_difference hσ hind (measurable_pi_iff.1 h.measurable) hlaw hxy]
  congr 1
  ext ω
  simp only [argmaxEvent, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq, le_refl, true_and]
  constructor <;> intro h <;> linarith

/-! ### Shape of the psychometric functions -/

/-- **The heavier object is chosen more often than not** and the psychometric function `ρ(·, y)` is
strictly increasing, for every strictly increasing `γ` (Strzalecki, pp. 8, 17). -/
theorem example_1_15_monotone [LinearOrder X] {γ : X → ℝ} (hγ : StrictMono γ) {σ : ℝ} (hσ : 0 < σ)
    {ρ : SCF X} (h : IsThurstone γ σ ρ) (y : X) :
    StrictMono (fun x => ρ.binary x y) ∧ ∀ x, y < x → 1 / 2 < ρ.binary x y := by
  have hs : 0 < σ * √2 := by positivity
  have h1 : StrictMono fun x => ρ.binary x y := by
    intro x x' hx
    simp only [example_1_15 hσ h]
    exact strictMono_normalCDF (div_lt_div_of_pos_right (by linarith [hγ hx]) hs)
  exact ⟨h1, fun x hx => ρ.binary_self y ▸ h1 hx⟩

/-- **S-shape with a linear perception** (Strzalecki, p. 17): if `γ(x) = a x + b` with `a > 0`, then
`ρ(·, y)` is convex below `y` and concave above `y`. -/
theorem example_1_15_s_shape_linear {a b σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) {ρ : SCF ℝ}
    (h : IsThurstone (fun x => a * x + b) σ ρ) (y : ℝ) :
    ConvexOn ℝ (Set.Iic y) (fun x => ρ.binary x y) ∧
      ConcaveOn ℝ (Set.Ici y) (fun x => ρ.binary x y) := by
  have hs : 0 < σ * √2 := by positivity
  set k := a / (σ * √2) with hk
  have hk0 : 0 < k := div_pos ha hs
  have h1 : (fun x => ρ.binary x y) = fun x => normalCDF (k * (x - y)) := by
    funext x
    rw [example_1_15 hσ h, hk]
    congr 1
    ring
  have h2 : ∀ x, HasDerivAt (fun x => normalCDF (k * (x - y)))
      ((√(2 * Real.pi))⁻¹ * Real.exp (-(k * (x - y)) ^ 2 / 2) * k) x := by
    intro x
    have h3 : HasDerivAt (fun x => k * (x - y)) k x := by
      simpa using ((hasDerivAt_id x).sub_const y).const_mul k
    exact (hasDerivAt_normalCDF _).comp x h3
  have hd : Differentiable ℝ fun x => normalCDF (k * (x - y)) := fun x =>
    (h2 x).differentiableAt
  have hder : deriv (fun x => normalCDF (k * (x - y))) = fun x =>
      (√(2 * Real.pi))⁻¹ * Real.exp (-(k * (x - y)) ^ 2 / 2) * k := funext fun x => (h2 x).deriv
  have hle : ∀ x x' : ℝ, (k * (x' - y)) ^ 2 ≤ (k * (x - y)) ^ 2 →
      (√(2 * Real.pi))⁻¹ * Real.exp (-(k * (x - y)) ^ 2 / 2) * k ≤
        (√(2 * Real.pi))⁻¹ * Real.exp (-(k * (x' - y)) ^ 2 / 2) * k := by
    intro x x' hx
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hk0.le
    exact Real.exp_le_exp.2 (by linarith)
  rw [h1]
  constructor
  · refine MonotoneOn.convexOn_of_deriv (convex_Iic y) hd.continuous.continuousOn
      hd.differentiableOn ?_
    rw [interior_Iic, hder]
    intro x hx x' hx' hxx
    refine hle x x' ?_
    rw [mul_pow, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Set.mem_Iio] at hx hx'
    nlinarith
  · refine AntitoneOn.concaveOn_of_deriv (convex_Ici y) hd.continuous.continuousOn
      hd.differentiableOn ?_
    rw [interior_Ici, hder]
    intro x hx x' hx' hxx
    refine hle x' x ?_
    rw [mul_pow, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Set.mem_Ioi] at hx hx'
    nlinarith

/-- The formula for `γ = log`: `ρ(x, y) = Φ(log(x / y) / (σ √2))`. -/
theorem example_1_15_log {σ : ℝ} (hσ : 0 < σ) {ρ : SCF (Set.Ioi (0 : ℝ))}
    (h : IsThurstone (fun x : Set.Ioi (0 : ℝ) => Real.log x) σ ρ) (x y : Set.Ioi (0 : ℝ)) :
    ρ.binary x y = normalCDF (Real.log (x / y) / (σ * √2)) := by
  rw [example_1_15 hσ h, Real.log_div (ne_of_gt x.2) (ne_of_gt y.2)]

/-- **S-shape with a logarithmic perception** (Strzalecki, p. 17): if `γ = log`, then `ρ(·, y)`, as
the function `x ↦ Φ(log(x / y) / (σ √2))` of the weight `x > 0`, is convex below `y e^{-2σ²}` and
concave above that point. The point of inflection is to the left of `y`. -/
theorem example_1_15_s_shape_log {σ : ℝ} (hσ : 0 < σ) {y : ℝ} (hy : 0 < y) :
    ConvexOn ℝ (Set.Ioc 0 (y * Real.exp (-(2 * σ ^ 2))))
        (fun x => normalCDF (Real.log (x / y) / (σ * √2))) ∧
      ConcaveOn ℝ (Set.Ici (y * Real.exp (-(2 * σ ^ 2))))
        (fun x => normalCDF (Real.log (x / y) / (σ * √2))) := by
  have hs : 0 < σ * √2 := by positivity
  have hs2 : (σ * √2) ^ 2 = 2 * σ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  rw [← hs2]
  set s := σ * √2 with hsdef
  set m := y * Real.exp (-s ^ 2) with hm
  have hm0 : 0 < m := by positivity
  set C := (√(2 * Real.pi))⁻¹ * Real.exp (s ^ 2 / 2) / (s * y) with hC
  have hC0 : 0 < C := by positivity
  let u : ℝ → ℝ := fun x => Real.log (x / y) / s
  have hu : ∀ x x', 0 < x → x ≤ x' → u x ≤ u x' := fun x x' hx hxx =>
    div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right hxx hy.le)) hs.le
  have hum : u m = -s := by
    have h1 : m / y = Real.exp (-s ^ 2) := by
      rw [hm]
      field_simp
    simp only [u, h1, Real.log_exp]
    field_simp
  have h2 : ∀ x, 0 < x → HasDerivAt (fun x => normalCDF (Real.log (x / y) / s))
      (C * Real.exp (-(u x + s) ^ 2 / 2)) x := by
    intro x hx
    have h3 : HasDerivAt (fun x => Real.log (x / y) / s) (1 / y / (x / y) / s) x :=
      (((hasDerivAt_id x).div_const y).log (by positivity : x / y ≠ 0)).div_const s
    have h4 := (hasDerivAt_normalCDF (Real.log (x / y) / s)).comp x h3
    refine h4.congr_deriv ?_
    have h5 : Real.exp (-(u x + s) ^ 2 / 2) =
        Real.exp (-u x ^ 2 / 2) * Real.exp (-(s ^ 2 / 2)) * (y / x) := by
      have h6 : y / x = Real.exp (-(s * u x)) := by
        have h7 : s * u x = Real.log (x / y) := by
          simp only [u]
          field_simp
        rw [h7, Real.exp_neg, Real.exp_log (by positivity), inv_div]
      rw [h6, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [h5, hC, Real.exp_neg]
    simp only [u]
    field_simp
  have hcont : ∀ D : Set ℝ, D ⊆ Set.Ioi 0 →
      ContinuousOn (fun x => normalCDF (Real.log (x / y) / s)) D := fun D hD x hx =>
    (h2 x (hD hx)).continuousAt.continuousWithinAt
  have hdiff : ∀ D : Set ℝ, D ⊆ Set.Ioi 0 →
      DifferentiableOn ℝ (fun x => normalCDF (Real.log (x / y) / s)) D := fun D hD x hx =>
    (h2 x (hD hx)).differentiableAt.differentiableWithinAt
  constructor
  · have hsub : Set.Ioc 0 m ⊆ Set.Ioi 0 := fun x hx => hx.1
    refine MonotoneOn.convexOn_of_deriv (convex_Ioc 0 m) (hcont _ hsub)
      (hdiff _ (interior_subset.trans hsub)) ?_
    rw [interior_Ioc]
    intro x hx x' hx' hxx
    rw [(h2 x hx.1).deriv, (h2 x' hx'.1).deriv]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0.le
    have h3 := hu x x' hx.1 hxx
    have h4 := hu x' m hx'.1 hx'.2.le
    rw [hum] at h4
    nlinarith
  · have hsub : Set.Ici m ⊆ Set.Ioi 0 := fun x hx => hm0.trans_le hx
    refine AntitoneOn.concaveOn_of_deriv (convex_Ici m) (hcont _ hsub)
      (hdiff _ (interior_subset.trans hsub)) ?_
    rw [interior_Ici]
    intro x hx x' hx' hxx
    rw [Set.mem_Ioi] at hx hx'
    rw [(h2 x (hm0.trans hx)).deriv, (h2 x' (hm0.trans hx')).deriv]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0.le
    have h3 := hu x x' (hm0.trans hx) hxx
    have h4 := hu m x hm0 hx.le
    rw [hum] at h4
    nlinarith

/-- A strictly increasing perception with jumps at `1` and at `2`. -/
noncomputable def jumpPerception (x : ℝ) : ℝ :=
  x + (if 1 ≤ x then 1 else 0) + (if 2 ≤ x then 1 else 0)

/-- **The psychometric functions are not S-shaped for every strictly increasing `γ`** (Strzalecki,
p. 17): with the perception `jumpPerception` there is no point below which `ρ(·, y)` is convex and
above which it is concave, for any `y`. -/
theorem example_1_15_s_shape_printed_false {σ : ℝ} (hσ : 0 < σ) {ρ : SCF ℝ}
    (h : IsThurstone jumpPerception σ ρ) (y : ℝ) : StrictMono jumpPerception ∧
      ¬ ∃ c, ConvexOn ℝ (Set.Iic c) (fun x => ρ.binary x y) ∧
        ConcaveOn ℝ (Set.Ici c) (fun x => ρ.binary x y) := by
  have hs : 0 < σ * √2 := by positivity
  have hjump : ∀ a B : ℝ, B < jumpPerception a → (∀ x < a, jumpPerception x ≤ B) →
      ¬ ContinuousAt (fun x => ρ.binary x y) a := by
    intro a B hB hx hc
    simp only [example_1_15 hσ h] at hc
    have h1 := le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio a)))
      (eventually_nhdsWithin_of_forall fun x hxa => strictMono_normalCDF.monotone
        (div_le_div_of_nonneg_right (sub_le_sub_right (hx x hxa) (jumpPerception y)) hs.le))
    exact absurd h1 (not_le.2 (strictMono_normalCDF
      (div_lt_div_of_pos_right (sub_lt_sub_right hB _) hs)))
  constructor
  · intro x x' hx
    unfold jumpPerception
    split_ifs <;> linarith
  · rintro ⟨c, h1, h2⟩
    by_cases hc : 1 < c
    · refine hjump 1 1 (by norm_num [jumpPerception]) (fun x hx => ?_)
        ((h1.subset Set.Iio_subset_Iic_self (convex_Iio c)).continuousOn isOpen_Iio
          |>.continuousAt (Iio_mem_nhds hc))
      unfold jumpPerception
      split_ifs <;> linarith
    · refine hjump 2 3 (by norm_num [jumpPerception]) (fun x hx => ?_)
        ((h2.subset Set.Ioi_subset_Ici_self (convex_Ioi c)).continuousOn isOpen_Ioi
          |>.continuousAt (Ioi_mem_nhds (by linarith)))
      unfold jumpPerception
      split_ifs <;> linarith

/-! ### Diminishing sensitivity -/

/-- **Diminishing sensitivity with `γ = log`** (Strzalecki, pp. 8, 17): a given difference `d > 0`
of the weights is noticed less often if both weights are larger. -/
theorem example_1_15_diminishing {σ : ℝ} (hσ : 0 < σ) {ρ : SCF (Set.Ioi (0 : ℝ))}
    (h : IsThurstone (fun x : Set.Ioi (0 : ℝ) => Real.log x) σ ρ) {d : ℝ} (hd : 0 < d)
    {y y' : Set.Ioi (0 : ℝ)} (hy : y < y') :
    ρ.binary ⟨y' + d, add_pos y'.2 hd⟩ y' < ρ.binary ⟨y + d, add_pos y.2 hd⟩ y := by
  have hs : 0 < σ * √2 := by positivity
  have h0 : 0 < (y : ℝ) := y.2
  have h0' : 0 < (y' : ℝ) := y'.2
  have hyy : (y : ℝ) < y' := hy
  rw [example_1_15_log hσ h, example_1_15_log hσ h]
  refine strictMono_normalCDF (div_lt_div_of_pos_right (Real.log_lt_log (by positivity) ?_) hs)
  rw [div_lt_div_iff₀ h0' h0]
  nlinarith

/-- **The interquartile range with `γ = log` is proportional to the reference weight** (Strzalecki,
footnote 8, p. 8, and p. 17): for `0 < p < p' < 1` there is a constant `c > 0` such that for all
`y > 0` there are unique weights `x`, `x'` with `ρ(x, y) = p`, `ρ(x', y) = p'`, and
`x' - x = c y`. The interquartile range is the case `p = 1/4`, `p' = 3/4`. -/
theorem example_1_15_interquartile {σ : ℝ} (hσ : 0 < σ) {ρ : SCF (Set.Ioi (0 : ℝ))}
    (h : IsThurstone (fun x : Set.Ioi (0 : ℝ) => Real.log x) σ ρ) {p p' : ℝ} (hp : 0 < p)
    (hpp : p < p') (hp' : p' < 1) : ∃ c > 0, ∀ y : Set.Ioi (0 : ℝ), ∃ x x' : Set.Ioi (0 : ℝ),
      (∀ z, ρ.binary z y = p ↔ z = x) ∧ (∀ z, ρ.binary z y = p' ↔ z = x') ∧
        (x' : ℝ) - x = c * y := by
  have hs : 0 < σ * √2 := by positivity
  obtain ⟨q, hq⟩ := exists_normalCDF_eq ⟨hp, hpp.trans hp'⟩
  obtain ⟨q', hq'⟩ := exists_normalCDF_eq ⟨hp.trans hpp, hp'⟩
  have hqq : q < q' := strictMono_normalCDF.lt_iff_lt.1 (by rw [hq, hq']; exact hpp)
  have key : ∀ (r : ℝ) (y z : Set.Ioi (0 : ℝ)), ρ.binary z y = normalCDF r ↔
      z = ⟨y * Real.exp (r * (σ * √2)), mul_pos y.2 (Real.exp_pos _)⟩ := by
    intro r y z
    have hy0 : 0 < (y : ℝ) := y.2
    have hz0 : 0 < (z : ℝ) := z.2
    rw [example_1_15_log hσ h, strictMono_normalCDF.injective.eq_iff, div_eq_iff hs.ne',
      Subtype.ext_iff]
    change _ ↔ (z : ℝ) = y * Real.exp (r * (σ * √2))
    constructor
    · intro h1
      rw [← h1, Real.exp_log (by positivity)]
      field_simp
    · intro h1
      rw [h1, mul_div_cancel_left₀ _ hy0.ne', Real.log_exp]
  refine ⟨Real.exp (q' * (σ * √2)) - Real.exp (q * (σ * √2)),
    sub_pos.2 (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right hqq hs)), fun y =>
      ⟨_, _, fun z => hq ▸ key q y z, fun z => hq' ▸ key q' y z, ?_⟩⟩
  ring

/-! ### No frequency-dependence and no payoff-monotonicity -/

/-- **Thurstone's model is determined by `γ` and `σ`**: there is only one stochastic choice function
for each pair, on all menus. -/
theorem example_1_15_unique {γ : X → ℝ} {σ : ℝ} {ρ τ : SCF X} (hρ : IsThurstone γ σ ρ)
    (hτ : IsThurstone γ σ τ) : ρ = τ := by
  have key : ∀ {ρ : SCF X}, IsThurstone γ σ ρ → ∀ A : Finset X, ∀ x (hx : x ∈ A), ρ.P A x =
      (Measure.pi fun _ : A => gaussianReal 0 (σ ^ 2).toNNReal).real
        {e | ∀ y : A, γ y + e y ≤ γ x + e ⟨x, hx⟩} := by
    rintro ρ ⟨Ω, m, P, ε, h, hind, hlaw⟩ A x hx
    have hε : ∀ x, Measurable fun ω => ε ω x := measurable_pi_iff.1 h.measurable
    have hm : MeasurableSet {e : A → ℝ | ∀ y : A, γ y + e y ≤ γ x + e ⟨x, hx⟩} := by
      have h1 : {e : A → ℝ | ∀ y : A, γ y + e y ≤ γ x + e ⟨x, hx⟩} =
          ⋂ y : A, {e | γ y + e y ≤ γ x + e ⟨x, hx⟩} := by
        ext e
        simp
      rw [h1]
      exact MeasurableSet.iInter fun y => measurableSet_le (by fun_prop) (by fun_prop)
    have h2 := map_restrict_independent hind hε A
    simp only [hlaw] at h2
    rw [← h2, map_measureReal_apply (measurable_pi_iff.2 fun y : A => hε y) hm,
      h.ru.prob_eq A x hx]
    congr 1
    ext ω
    exact ⟨fun h y => h y.1 y.2, fun h y hy => h ⟨y, hy⟩⟩
  exact SCF.ext_of_mem fun A x hx => (key hρ A x hx).trans (key hτ A x hx).symm

/-- **Thurstone's model explains neither frequency-dependence nor payoff-monotonicity** (Strzalecki,
p. 17). Let `t` be any feature of the experiment, such as the distribution of the menus or the
payoff for a correct answer. If the choices are described for every `t` by Thurstone's model with
the same `γ` and `σ`, then they do not depend on `t`. -/
theorem example_1_15_no_dependence {T : Type*} {γ : X → ℝ} {σ : ℝ} {ρ : T → SCF X}
    (h : ∀ t, IsThurstone γ σ (ρ t)) (t t' : T) : ρ t = ρ t' :=
  example_1_15_unique (h t) (h t')

/-- **No frequency-dependence, with random menus** (Strzalecki, p. 17): if the menu `{x, y}` is
drawn at random, independently of the shocks, then the probability of choosing `x`, given that the
menu is `{x, y}`, is `Φ((γ(x) - γ(y)) / (σ √2))`, whatever the distribution of the menus is. -/
theorem example_1_15_random_menu {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ε : Ω → X → ℝ}
    {γ : X → ℝ} {σ : ℝ} (hσ : 0 < σ) (hind : iIndepFun (fun x ω => ε ω x) P)
    (hε : ∀ x, Measurable fun ω => ε ω x)
    (hlaw : ∀ x, P.map (fun ω => ε ω x) = gaussianReal 0 (σ ^ 2).toNNReal)
    [MeasurableSpace X] [MeasurableSingletonClass X] {M : Ω → X × X} (hM : Measurable M)
    (hMε : IndepFun M ε P) {x y : X} (hxy : x ≠ y) (hpos : P {ω | M ω = (x, y)} ≠ 0) :
    (cond P {ω | M ω = (x, y)}).real
        {ω | γ (M ω).2 + ε ω (M ω).2 ≤ γ (M ω).1 + ε ω (M ω).1} =
      normalCDF ((γ x - γ y) / (σ * √2)) := by
  have := hind.isProbabilityMeasure
  have hE : MeasurableSet {ω | M ω = (x, y)} := hM (measurableSet_singleton (x, y))
  have hS : MeasurableSet {e : X → ℝ | e y - e x ≤ γ x - γ y} :=
    measurableSet_le (by fun_prop) measurable_const
  have h1 := hMε.measure_inter_preimage_eq_mul {(x, y)} _ (measurableSet_singleton (x, y)) hS
  rw [← normal_difference hσ hind hε hlaw hxy, measureReal_def, cond_apply hE, measureReal_def]
  have h2 : {ω | M ω = (x, y)} ∩ {ω | γ (M ω).2 + ε ω (M ω).2 ≤ γ (M ω).1 + ε ω (M ω).1} =
      M ⁻¹' {(x, y)} ∩ ε ⁻¹' {e | e y - e x ≤ γ x - γ y} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    refine and_congr_right fun hω => ?_
    rw [hω]
    constructor <;> intro h <;> linarith
  rw [h2, h1, ← mul_assoc]
  have h3 : (P {ω | M ω = (x, y)})⁻¹ * P (M ⁻¹' {(x, y)}) = 1 :=
    ENNReal.inv_mul_cancel hpos (measure_ne_top P _)
  rw [h3, one_mul]
  rfl

/-! ### Probit in payoffs (footnote 13) -/

/-- The payoff in the menu `{x, y}` of choosing `z`: the reward `r` for the heavier object, zero for
the other one. -/
noncomputable def weighingPayoff [LinearOrder X] (r : ℝ) (x y z : X) : ℝ :=
  if z = max x y then r else 0

/-- **Probit in payoffs** (Strzalecki, footnote 13, p. 17). The agent chooses the object with the
larger value of payoff plus normal shock. For `x > y` the object `x` is chosen with probability
`Φ(r / (σ √2))`, for `x < y` with probability `1 - Φ(r / (σ √2))`: as a function of `x` this is a
step function with its only jump at `y`. -/
theorem claim_1_7_probit_in_payoffs [LinearOrder X] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → X → ℝ} {σ : ℝ} (hσ : 0 < σ) (hind : iIndepFun (fun x ω => ε ω x) P)
    (hε : ∀ x, Measurable fun ω => ε ω x)
    (hlaw : ∀ x, P.map (fun ω => ε ω x) = gaussianReal 0 (σ ^ 2).toNNReal) (r : ℝ) {x y : X}
    (hxy : x ≠ y) :
    P.real {ω | weighingPayoff r x y y + ε ω y ≤ weighingPayoff r x y x + ε ω x} =
      if y < x then normalCDF (r / (σ * √2)) else 1 - normalCDF (r / (σ * √2)) := by
  have h1 : P.real {ω | weighingPayoff r x y y + ε ω y ≤ weighingPayoff r x y x + ε ω x} =
      normalCDF ((weighingPayoff r x y x - weighingPayoff r x y y) / (σ * √2)) := by
    rw [← normal_difference hσ hind hε hlaw hxy]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [h1, weighingPayoff, weighingPayoff]
  by_cases h : y < x
  · rw [max_eq_left h.le, ite_eq_left rfl, ite_eq_right hxy.symm, ite_eq_left h, sub_zero]
  · have h' : x < y := lt_of_le_of_ne (not_lt.1 h) hxy
    rw [max_eq_right h'.le, ite_eq_left rfl, ite_eq_right hxy, ite_eq_right h, ← normalCDF_neg,
      zero_sub, neg_div]

/-- **Probit in payoffs is payoff-monotone** (Strzalecki, footnote 13, p. 17): the probability
`Φ(r / (σ √2))` of a correct answer is strictly increasing in the reward `r`, and larger than `1/2`
if `r > 0`, so that the step is not trivial. -/
theorem claim_1_7_probit_in_payoffs_monotone {σ : ℝ} (hσ : 0 < σ) :
    StrictMono (fun r => normalCDF (r / (σ * √2))) ∧
      ∀ r, 0 < r → 1 / 2 < normalCDF (r / (σ * √2)) := by
  have hs : 0 < σ * √2 := by positivity
  have h1 : StrictMono fun r => normalCDF (r / (σ * √2)) := fun r r' h =>
    strictMono_normalCDF (div_lt_div_of_pos_right h hs)
  refine ⟨h1, fun r hr => ?_⟩
  have h2 := h1 hr
  simp only [zero_div, normalCDF_zero] at h2
  exact h2

end Strzalecki.RandomUtility
