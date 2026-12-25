/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiResponseTimes.BoundaryLaw
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The probability of staying inside a symmetric boundary falls with the size of the drift

Strzalecki, *Stochastic Choice Theory*, p. 129, claims that in the time-dependent drift-diffusion
model the mean response time is decreasing in `|δ|`. This file has the probabilistic part: for
arbitrary levels `b₁, b₂, …` on a grid with step `h`, the probability that a Brownian motion with
drift `θ` satisfies `|X (i h)| ≤ b i` for all `i` is decreasing in `|θ|` (`gridSurvival_le` with
`measure_gridEvent`).

The proof does not use Anderson's inequality. By symmetry the drift may be replaced by the
weight `cosh (θ X)`. The survival probabilities `gridSurvival`, computed backwards, are decreasing
in `|x|` and in `|θ|`, because a weight `cosh (θ y) cosh (x y / h)` with larger `|θ|` or `|x|`
gives more mass to large `|y|` (`lintegral_mul_comparison`, a form of Chebyshev's inequality).
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-! ## Weights that favour large values -/

/-- For larger arguments the hyperbolic cosines satisfy the monotone likelihood ratio
property. -/
theorem cosh_ratio {α β y z : ℝ} (hαβ : |β| ≤ |α|) (hyz : |z| ≤ |y|) :
    Real.cosh (α * z) * Real.cosh (β * y) ≤ Real.cosh (α * y) * Real.cosh (β * z) := by
  have e : ∀ p q : ℝ, Real.cosh p * Real.cosh q
      = (Real.cosh (p + q) + Real.cosh (p - q)) / 2 := fun p q => by
    rw [Real.cosh_add, Real.cosh_sub]; ring
  have h1 : ∀ p q : ℝ, Real.cosh (p * q) = Real.cosh (|p| * |q|) := fun p q => by
    rw [← abs_mul, Real.cosh_abs]
  rw [h1 α z, h1 β y, h1 α y, h1 β z]
  set A := |α|
  set B := |β|
  set Y := |y|
  set Z := |z|
  have hB : 0 ≤ B := abs_nonneg _
  have hZ : 0 ≤ Z := abs_nonneg _
  have p1 : 0 ≤ (A - B) * (Y - Z) := mul_nonneg (sub_nonneg.2 hαβ) (sub_nonneg.2 hyz)
  have p2 : 0 ≤ (A + B) * (Y - Z) := mul_nonneg (by linarith) (sub_nonneg.2 hyz)
  have p3 : 0 ≤ (A - B) * (Y + Z) := mul_nonneg (sub_nonneg.2 hαβ) (by linarith)
  have p4 : 0 ≤ A * Z + B * Y := by
    have := mul_nonneg (hB.trans hαβ) hZ
    have := mul_nonneg hB (hZ.trans hyz)
    linarith
  have h2 : Real.cosh (A * Z + B * Y) ≤ Real.cosh (A * Y + B * Z) := by
    refine Real.cosh_le_cosh.2 ?_
    rw [abs_of_nonneg p4, abs_of_nonneg (by nlinarith)]
    nlinarith
  have h3 : Real.cosh (A * Z - B * Y) ≤ Real.cosh (A * Y - B * Z) := by
    refine Real.cosh_le_cosh.2 ?_
    rw [abs_of_nonneg (by nlinarith : 0 ≤ A * Y - B * Z), abs_le]
    constructor <;> nlinarith
  rw [e, e]
  linarith

/-- **A comparison of weighted averages.** If `v / u` is increasing in `|y|` and `f` is decreasing
in `|y|`, the average of `f` with weights `v` is at most the average with weights `u`. -/
theorem lintegral_mul_comparison {γ : Measure ℝ} [SFinite γ] {f u v : ℝ → ℝ} (hf : Measurable f)
    (hu : Measurable u) (hv : Measurable v) (f0 : ∀ y, 0 ≤ f y) (u0 : ∀ y, 0 ≤ u y)
    (v0 : ∀ y, 0 ≤ v y) (hfa : ∀ y z, |z| ≤ |y| → f y ≤ f z)
    (huv : ∀ y z, |z| ≤ |y| → v z * u y ≤ v y * u z) :
    (∫⁻ y, ENNReal.ofReal (f y * v y) ∂γ) * ∫⁻ y, ENNReal.ofReal (u y) ∂γ
      ≤ (∫⁻ y, ENNReal.ofReal (f y * u y) ∂γ) * ∫⁻ y, ENNReal.ofReal (v y) ∂γ := by
  have key : ∀ y z, f y * v y * u z + f z * v z * u y ≤ f y * u y * v z + f z * u z * v y := by
    have h1 : ∀ y z, |z| ≤ |y| →
        f y * v y * u z + f z * v z * u y ≤ f y * u y * v z + f z * u z * v y := fun y z h => by
      nlinarith [mul_nonneg (sub_nonneg.2 (hfa y z h)) (sub_nonneg.2 (huv y z h))]
    intro y z
    rcases le_total |z| |y| with h | h
    · exact h1 y z h
    · have := h1 z y h
      linarith
  have hpr : ∀ a b : ℝ → ℝ, Measurable a → Measurable b → (∀ y, 0 ≤ a y) →
      (∫⁻ y, ENNReal.ofReal (a y) ∂γ) * ∫⁻ z, ENNReal.ofReal (b z) ∂γ
        = ∫⁻ p, ENNReal.ofReal (a p.1 * b p.2) ∂(γ.prod γ) := fun a b ha hb a0 => by
    rw [← lintegral_prod_mul (by fun_prop) (by fun_prop)]
    exact lintegral_congr fun p => (ENNReal.ofReal_mul (a0 _)).symm
  have hsw : ∀ a b : ℝ → ℝ, Measurable a → Measurable b →
      ∫⁻ p, ENNReal.ofReal (a p.1 * b p.2) ∂(γ.prod γ)
        = ∫⁻ p, ENNReal.ofReal (a p.2 * b p.1) ∂(γ.prod γ) := fun a b ha hb => by
    rw [← lintegral_prod_swap]
    rfl
  have hfv := hf.mul hv
  have hfu := hf.mul hu
  have h2 : ∀ a b c d : ℝ → ℝ, Measurable a → Measurable b → Measurable c → Measurable d →
      (∀ y, 0 ≤ a y) → (∀ y, 0 ≤ b y) → (∀ y, 0 ≤ c y) → (∀ y, 0 ≤ d y) →
      ∫⁻ p, ENNReal.ofReal (a p.1 * b p.2 + a p.2 * b p.1) ∂(γ.prod γ)
        = 2 * ((∫⁻ y, ENNReal.ofReal (a y) ∂γ) * ∫⁻ z, ENNReal.ofReal (b z) ∂γ) :=
    fun a b _ _ ha hb _ _ a0 b0 _ _ => by
      have h3 : ∀ p : ℝ × ℝ, ENNReal.ofReal (a p.1 * b p.2 + a p.2 * b p.1)
          = ENNReal.ofReal (a p.1 * b p.2) + ENNReal.ofReal (a p.2 * b p.1) := fun p =>
        ENNReal.ofReal_add (mul_nonneg (a0 _) (b0 _)) (mul_nonneg (a0 _) (b0 _))
      simp only [h3]
      rw [lintegral_add_left (by fun_prop), ← hsw a b ha hb, hpr a b ha hb a0, two_mul]
  have h4 := h2 (fun y => f y * v y) u u u hfv hu hu hu (fun y => mul_nonneg (f0 y) (v0 y)) u0 u0 u0
  have h5 := h2 (fun y => f y * u y) v u u hfu hv hu hu (fun y => mul_nonneg (f0 y) (u0 y)) v0 u0 u0
  have h6 : 2 * ((∫⁻ y, ENNReal.ofReal (f y * v y) ∂γ) * ∫⁻ y, ENNReal.ofReal (u y) ∂γ)
      ≤ 2 * ((∫⁻ y, ENNReal.ofReal (f y * u y) ∂γ) * ∫⁻ y, ENNReal.ofReal (v y) ∂γ) := by
    rw [← h4, ← h5]
    exact lintegral_mono fun p => ENNReal.ofReal_le_ofReal (key p.1 p.2)
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h6

/-! ## One step of the grid -/

/-- The weight `cosh (θ y) cosh (x y / h)`. -/
noncomputable def coshWeight (h θ x y : ℝ) : ℝ := Real.cosh (θ * y) * Real.cosh (x / h * y)

/-- The weight is positive. -/
theorem coshWeight_pos (h θ x y : ℝ) : 0 < coshWeight h θ x y :=
  mul_pos (Real.cosh_pos _) (Real.cosh_pos _)

/-- The weight is measurable. -/
theorem measurable_coshWeight (h θ : ℝ) :
    Measurable fun p : ℝ × ℝ => coshWeight h θ p.1 p.2 := by
  unfold coshWeight
  have := Real.measurable_cosh
  fun_prop

/-- **Completing the square**: for an even function `g`, the average of `g` over a Gaussian
centred at `x` is a weighted average over the centred Gaussian. -/
theorem lintegral_gaussian_shift {h : ℝ≥0} (hh : h ≠ 0) (x : ℝ) {g : ℝ → ℝ} (hg : Measurable g)
    (g0 : ∀ y, 0 ≤ g y) (heven : ∀ y, g (-y) = g y) :
    ∫⁻ y, ENNReal.ofReal (g (x + y)) ∂gaussianReal 0 h
      = ENNReal.ofReal (Real.exp (-(x ^ 2 / (2 * h))))
        * ∫⁻ y, ENNReal.ofReal (g y * Real.cosh (x / h * y)) ∂gaussianReal 0 h := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast pos_iff_ne_zero.2 hh
  have hcm := Real.measurable_cosh
  have h1 : ∫⁻ y, ENNReal.ofReal (g (x + y)) ∂gaussianReal 0 h
      = ∫⁻ y, ENNReal.ofReal (g y) ∂gaussianReal x h := by
    have h2 : (gaussianReal 0 h).map (fun y => x + y) = gaussianReal x h := by
      rw [gaussianReal_map_const_add, zero_add]
    rw [← h2, lintegral_map (by fun_prop) (by fun_prop)]
  have hd : ∀ (m : ℝ) (φ : ℝ → ℝ), Measurable φ → ∫⁻ y, ENNReal.ofReal (φ y) ∂gaussianReal m h
      = ∫⁻ y, ENNReal.ofReal (gaussianPDFReal m h y * φ y) := fun m φ hφ => by
    rw [gaussianReal_of_var_ne_zero _ hh,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
    refine lintegral_congr fun y => ?_
    rw [Pi.mul_apply, gaussianPDF, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  have hpdf : ∀ y, gaussianPDFReal x h y
      = Real.exp (-(x ^ 2 / (2 * h))) * (gaussianPDFReal 0 h y * Real.exp (x / h * y)) :=
      fun y => by
    simp only [gaussianPDFReal]
    have e : Real.exp (-(y - x) ^ 2 / (2 * h)) = Real.exp (-(x ^ 2 / (2 * h)))
        * (Real.exp (-(y - 0) ^ 2 / (2 * h)) * Real.exp (x / h * y)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [e]
    ring
  have hodd : ∀ c : ℝ, ∫⁻ y, ENNReal.ofReal (g y * Real.exp (c * y)) ∂gaussianReal 0 h
      = ∫⁻ y, ENNReal.ofReal (g y * Real.exp (-(c * y))) ∂gaussianReal 0 h := fun c => by
    have h2 : (gaussianReal 0 h).map (fun y => -y) = gaussianReal 0 h := by
      rw [gaussianReal_map_neg, neg_zero]
    conv_lhs => rw [← h2]
    rw [lintegral_map (by fun_prop) (by fun_prop)]
    refine lintegral_congr fun y => ?_
    rw [heven, mul_neg]
  have hcosh : ∫⁻ y, ENNReal.ofReal (g y * Real.cosh (x / h * y)) ∂gaussianReal 0 h
      = ∫⁻ y, ENNReal.ofReal (g y * Real.exp (x / h * y)) ∂gaussianReal 0 h := by
    have h3 : ∀ y, ENNReal.ofReal (g y * Real.cosh (x / h * y))
        = 2⁻¹ * (ENNReal.ofReal (g y * Real.exp (x / h * y))
          + ENNReal.ofReal (g y * Real.exp (-(x / h * y)))) := fun y => by
      rw [← ENNReal.ofReal_add (mul_nonneg (g0 _) (Real.exp_pos _).le)
        (mul_nonneg (g0 _) (Real.exp_pos _).le), Real.cosh_eq]
      have e2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      rw [e2, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    simp only [h3]
    rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop), ← hodd, ← two_mul,
      ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  rw [h1, hd x g hg, hcosh, hd 0 _ (by fun_prop), ← lintegral_const_mul _ (by
    have := measurable_gaussianPDFReal 0 h
    fun_prop)]
  refine lintegral_congr fun y => ?_
  rw [hpdf, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  ring

/-- The total weight in closed form. -/
theorem lintegral_coshWeight {h : ℝ≥0} (hh : h ≠ 0) (θ x : ℝ) :
    ∫⁻ y, ENNReal.ofReal (coshWeight h θ x y) ∂gaussianReal 0 h
      = ENNReal.ofReal (Real.exp (x ^ 2 / (2 * h)) * (Real.exp (θ ^ 2 * h / 2)
        * Real.cosh (θ * x))) := by
  have hcm := Real.measurable_cosh
  have h1 := lintegral_gaussian_shift hh x (g := fun y => Real.cosh (θ * y)) (by fun_prop)
    (fun y => (Real.cosh_pos _).le) (fun y => by rw [mul_neg, Real.cosh_neg])
  have hE : ∀ c : ℝ, Integrable (fun y => Real.exp (c * y)) (gaussianReal 0 h) := fun c =>
    integrable_exp_mul_gaussianReal c
  have hI : ∀ c : ℝ, ∫ y, Real.exp (c * y) ∂gaussianReal 0 h = Real.exp (h * c ^ 2 / 2) :=
    fun c => by
      have := mgf_id_gaussianReal (μ := 0) (v := h)
      have h3 := congrFun this c
      simpa [mgf] using h3
  have h2 : ∫⁻ y, ENNReal.ofReal (Real.cosh (θ * (x + y))) ∂gaussianReal 0 h
      = ENNReal.ofReal (Real.exp (θ ^ 2 * h / 2) * Real.cosh (θ * x)) := by
    have e : ∀ y, Real.cosh (θ * (x + y)) = Real.exp (θ * x) / 2 * Real.exp (θ * y)
        + Real.exp (-(θ * x)) / 2 * Real.exp (-θ * y) := fun y => by
      rw [Real.cosh_eq, mul_add, neg_add, Real.exp_add, Real.exp_add, neg_mul]
      ring
    have hi := ((hE θ).const_mul (Real.exp (θ * x) / 2)).add
      ((hE (-θ)).const_mul (Real.exp (-(θ * x)) / 2))
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.congr (Eventually.of_forall fun y => (e y).symm))
      (Eventually.of_forall fun y => (Real.cosh_pos _).le)]
    congr 1
    simp only [e]
    rw [integral_add ((hE θ).const_mul _) ((hE (-θ)).const_mul _), integral_const_mul,
      integral_const_mul, hI, hI, Real.cosh_eq, neg_sq, mul_comm (θ ^ 2)]
    ring
  rw [h2] at h1
  have h3 : ∫⁻ y, ENNReal.ofReal (coshWeight h θ x y) ∂gaussianReal 0 h
      = ENNReal.ofReal (Real.exp (x ^ 2 / (2 * h)))
        * (ENNReal.ofReal (Real.exp (-(x ^ 2 / (2 * h))))
          * ∫⁻ y, ENNReal.ofReal (coshWeight h θ x y) ∂gaussianReal 0 h) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, ENNReal.ofReal_one, one_mul]
  rw [h3, ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  exact h1.symm

/-- One step backwards on the grid: the average of `f` with weights `cosh (θ y) cosh (x y / h)`. -/
noncomputable def gridStep (h : ℝ≥0) (θ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((∫⁻ y, ENNReal.ofReal (f y * coshWeight h θ x y) ∂gaussianReal 0 h)
    / ∫⁻ y, ENNReal.ofReal (coshWeight h θ x y) ∂gaussianReal 0 h).toReal

/-- The total weight is positive and finite. -/
theorem lintegral_coshWeight_ne {h : ℝ≥0} (hh : h ≠ 0) (θ x : ℝ) :
    ∫⁻ y, ENNReal.ofReal (coshWeight h θ x y) ∂gaussianReal 0 h ≠ 0 ∧
      ∫⁻ y, ENNReal.ofReal (coshWeight h θ x y) ∂gaussianReal 0 h ≠ ∞ := by
  rw [lintegral_coshWeight hh]
  refine ⟨?_, ENNReal.ofReal_ne_top⟩
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]
  have := Real.cosh_pos (θ * x)
  positivity

/-- For `f ≤ 1` the weighted integral of `f` is at most the total weight. -/
theorem lintegral_mul_coshWeight_le (h : ℝ≥0) (θ x : ℝ) {f : ℝ → ℝ} (f1 : ∀ y, f y ≤ 1) :
    ∫⁻ y, ENNReal.ofReal (f y * coshWeight h θ x y) ∂gaussianReal 0 h
      ≤ ∫⁻ y, ENNReal.ofReal (coshWeight h θ x y) ∂gaussianReal 0 h :=
  lintegral_mono fun y => ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_left (coshWeight_pos _ _ _ _).le (f1 y))

/-- The step gives values between zero and one. -/
theorem gridStep_mem {h : ℝ≥0} (θ : ℝ) {f : ℝ → ℝ} (f1 : ∀ y, f y ≤ 1) (x : ℝ) :
    0 ≤ gridStep h θ f x ∧ gridStep h θ f x ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  rw [gridStep, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top
    (ENNReal.div_le_of_le_mul (by rw [one_mul]; exact lintegral_mul_coshWeight_le h θ x f1))

/-- The step gives a measurable function. -/
theorem measurable_gridStep (h : ℝ≥0) (θ : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (gridStep h θ f) := by
  have hw := measurable_coshWeight h θ
  have h1 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (f p.2 * coshWeight h θ p.1 p.2) :=
    ((hf.comp measurable_snd).mul hw).ennreal_ofReal
  exact (h1.lintegral_prod_right'.div hw.ennreal_ofReal.lintegral_prod_right').ennreal_toReal

/-- **Monotonicity of the step** in the function, in the drift and in the starting point. -/
theorem gridStep_le {h : ℝ≥0} (hh : h ≠ 0) {θ θ' x x' : ℝ} {f f' : ℝ → ℝ} (hf : Measurable f)
    (f0 : ∀ y, 0 ≤ f y) (f1 : ∀ y, f y ≤ 1) (hff : ∀ y, f' y ≤ f y)
    (hfa : ∀ y z, |z| ≤ |y| → f y ≤ f z) (hθ : |θ| ≤ |θ'|) (hx : |x| ≤ |x'|) :
    gridStep h θ' f' x' ≤ gridStep h θ f x := by
  have hhr : (0 : ℝ) < h := by exact_mod_cast pos_iff_ne_zero.2 hh
  obtain ⟨z0, zt⟩ := lintegral_coshWeight_ne hh θ x
  obtain ⟨z0', zt'⟩ := lintegral_coshWeight_ne hh θ' x'
  have hm : ∀ θ x : ℝ, Measurable (coshWeight h θ x) := fun θ x =>
    (measurable_coshWeight h θ).comp (measurable_const.prodMk measurable_id)
  have h1 : ∫⁻ y, ENNReal.ofReal (f' y * coshWeight h θ' x' y) ∂gaussianReal 0 h
      ≤ ∫⁻ y, ENNReal.ofReal (f y * coshWeight h θ' x' y) ∂gaussianReal 0 h :=
    lintegral_mono fun y => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hff y) (coshWeight_pos _ _ _ _).le)
  have h2 := lintegral_mul_comparison (γ := gaussianReal 0 h) hf (hm θ x) (hm θ' x') f0
    (fun y => (coshWeight_pos _ _ _ _).le) (fun y => (coshWeight_pos _ _ _ _).le) hfa
    fun y z hyz => by
      have k1 := cosh_ratio hθ hyz
      have k2 := cosh_ratio (α := x' / h) (β := x / h)
        (by rw [abs_div, abs_div]; gcongr) hyz
      have c1 := Real.cosh_pos (θ' * z)
      have c2 := Real.cosh_pos (θ * y)
      have c3 := Real.cosh_pos (x' / h * z)
      have c4 := Real.cosh_pos (x / h * y)
      have k3 := mul_le_mul k1 k2 (by positivity) (le_trans (by positivity) k1)
      unfold coshWeight
      calc _ = Real.cosh (θ' * z) * Real.cosh (θ * y)
            * (Real.cosh (x' / h * z) * Real.cosh (x / h * y)) := by ring
        _ ≤ _ := k3
        _ = _ := by ring
  refine ENNReal.toReal_mono ?_ ?_
  · exact ENNReal.div_ne_top (ne_top_of_le_ne_top zt (lintegral_mul_coshWeight_le h θ x f1)) z0
  · rw [ENNReal.div_le_iff z0' zt']
    refine h1.trans ?_
    rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl z0) (Or.inl zt)]
    exact h2

/-- **The step is the transition of the weighted process**: for an even `f` with values in
`[0, 1]`, the average of `e^(-θ² (s + h) / 2) cosh (θ X) f(X)` over `X = x + N(0, h)` is
`e^(-θ² s / 2) cosh (θ x)` times the step. -/
theorem lintegral_gridStep {h : ℝ≥0} (hh : h ≠ 0) (θ x s : ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    (f0 : ∀ y, 0 ≤ f y) (f1 : ∀ y, f y ≤ 1) (heven : ∀ y, f (-y) = f y) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (-(θ ^ 2 * (s + h) / 2))
        * (Real.cosh (θ * (x + y)) * f (x + y))) ∂gaussianReal 0 h
      = ENNReal.ofReal (Real.exp (-(θ ^ 2 * s / 2)) * (Real.cosh (θ * x)
        * gridStep h θ f x)) := by
  have hcm := Real.measurable_cosh
  obtain ⟨z0, zt⟩ := lintegral_coshWeight_ne hh θ x
  have h1 := lintegral_gaussian_shift hh x (g := fun y => Real.cosh (θ * y) * f y) (by fun_prop)
    (fun y => mul_nonneg (Real.cosh_pos _).le (f0 y))
    (fun y => by rw [mul_neg, Real.cosh_neg, heven])
  have hN : ∫⁻ y, ENNReal.ofReal (Real.cosh (θ * y) * f y * Real.cosh (x / h * y))
        ∂gaussianReal 0 h
      = ENNReal.ofReal (gridStep h θ f x)
        * ∫⁻ y, ENNReal.ofReal (coshWeight h θ x y) ∂gaussianReal 0 h := by
    rw [gridStep, ENNReal.ofReal_toReal (ENNReal.div_ne_top
      (ne_top_of_le_ne_top zt (lintegral_mul_coshWeight_le h θ x f1)) z0),
      ENNReal.div_mul_cancel z0 zt]
    refine lintegral_congr fun y => ?_
    unfold coshWeight
    congr 1
    ring
  have hg0 := (gridStep_mem (h := h) θ f1 x).1
  have hm : Measurable fun y => ENNReal.ofReal (Real.cosh (θ * (x + y)) * f (x + y)) := by
    fun_prop
  simp only [ENNReal.ofReal_mul (Real.exp_pos (-(θ ^ 2 * (s + h) / 2))).le]
  rw [lintegral_const_mul _ hm, h1, hN, lintegral_coshWeight hh,
    ← ENNReal.ofReal_mul hg0, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  have e1 : Real.exp (-(θ ^ 2 * (s + h) / 2)) * Real.exp (θ ^ 2 * h / 2)
      = Real.exp (-(θ ^ 2 * s / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-(x ^ 2 / (2 * h))) * Real.exp (x ^ 2 / (2 * h)) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc _ = Real.exp (-(θ ^ 2 * (s + h) / 2)) * Real.exp (θ ^ 2 * h / 2)
        * (Real.exp (-(x ^ 2 / (2 * h))) * Real.exp (x ^ 2 / (2 * h)))
        * (Real.cosh (θ * x) * gridStep h θ f x) := by ring
    _ = _ := by rw [e1, e2, mul_one]

/-! ## Survival on a grid -/

/-- The probability that the process stays below the levels in the list at the next grid times,
as a function of the current value. -/
noncomputable def gridSurvival (h : ℝ≥0) (θ : ℝ) : List ℝ → ℝ → ℝ
  | [] => fun _ => 1
  | b :: bs => gridStep h θ fun y => if |y| ≤ b then gridSurvival h θ bs y else 0

/-- The survival probabilities are measurable and lie between zero and one. -/
theorem gridSurvival_mem (h : ℝ≥0) (θ : ℝ) (bs : List ℝ) : Measurable (gridSurvival h θ bs) ∧
    ∀ x, 0 ≤ gridSurvival h θ bs x ∧ gridSurvival h θ bs x ≤ 1 := by
  induction bs with
  | nil => exact ⟨measurable_const, fun x => ⟨zero_le_one, le_rfl⟩⟩
  | cons b bs ih =>
    refine ⟨measurable_gridStep h θ (Measurable.ite (measurableSet_le (by fun_prop)
      measurable_const) ih.1 measurable_const), gridStep_mem θ fun y => ?_⟩
    split_ifs
    · exact (ih.2 y).2
    · exact zero_le_one

/-- **The survival probability on the grid is decreasing in the size of the drift** and in the
distance of the current value from zero. -/
theorem gridSurvival_le {h : ℝ≥0} (hh : h ≠ 0) (bs : List ℝ) : ∀ θ θ' x x' : ℝ, |θ| ≤ |θ'| →
    |x| ≤ |x'| → gridSurvival h θ' bs x' ≤ gridSurvival h θ bs x := by
  induction bs with
  | nil => exact fun _ _ _ _ _ _ => le_rfl
  | cons b bs ih =>
    intro θ θ' x x' hθ hx
    have hm := gridSurvival_mem h θ bs
    refine gridStep_le hh (Measurable.ite (measurableSet_le (by fun_prop) measurable_const) hm.1
      measurable_const) (fun y => ?_) (fun y => ?_) (fun y => ?_) (fun y z hyz => ?_) hθ hx
    · split_ifs
      · exact (hm.2 y).1
      · exact le_rfl
    · split_ifs
      · exact (hm.2 y).2
      · exact zero_le_one
    · split_ifs
      · exact ih θ θ' y y hθ le_rfl
      · exact le_rfl
    · split_ifs with h1 h2 h2
      · exact ih θ θ z y le_rfl hyz
      · exact absurd (hyz.trans h1) h2
      · exact (hm.2 z).1
      · exact le_rfl

end Strzalecki.ResponseTimes
