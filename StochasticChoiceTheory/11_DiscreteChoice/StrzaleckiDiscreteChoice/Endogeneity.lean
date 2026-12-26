/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Covariance
import StrzaleckiLogitMixtures.MixedLogit

/-!
# Endogenous prices and instrumental variables

Strzalecki, *Stochastic Choice Theory*, Section 10.7 (pp. 148-149).

* The inversion (10.2) of the logit market shares, with an outside good `o`.
* The naive regression. If prices are `p = π + η` and mean utilities `δ = b - π`, the text says that
  the regression of `δ` on `p` gives a zero price effect. The slope is
  `-Var π / (Var π + Var η)`, which is not zero if `Var π > 0`. It lies between the true value `-1`
  and zero, so the price effect is underestimated. The shock `π` is written `m` in the code.
* Instrumental variables, in the population version: validity `E[η | z] = 0` gives a zero
  covariance, and the coefficients are identified by the zero covariances if and only if the
  covariance matrix of regressors and instruments has a trivial kernel. With one price this is
  relevance.
-/

namespace Strzalecki.DiscreteChoice

open MeasureTheory ProbabilityTheory Strzalecki.LogitMixtures

/-! ### Inversion of the logit shares -/

variable {X : Type*} [Fintype X]

/-- **The inversion of the logit** (Strzalecki, (10.2), p. 148): if the mean utility of the outside
good `o` is normalised to zero, the mean utilities are the log ratios of the market shares. -/
theorem claim_10_7_logit_inversion {δ s : X → ℝ} {o : X} (h0 : δ o = 0)
    (hs : ∀ x, s x = softmax δ Finset.univ x) (x : X) :
    δ x = Real.log (s x) - Real.log (s o) := by
  have hd := (softmax_den_pos δ ⟨x, Finset.mem_univ x⟩).ne'
  rw [hs, hs, softmax, softmax, Real.log_div (Real.exp_pos _).ne' hd,
    Real.log_div (Real.exp_pos _).ne' hd, Real.log_exp, Real.log_exp, h0]
  ring

/-- **All positive market shares can be inverted**: the log ratios of positive shares generate these
shares in the logit model. -/
theorem claim_10_7_logit_inversion_onto {s : X → ℝ} (hs : ∀ x, 0 < s x) (h1 : ∑ x, s x = 1)
    (o x : X) : softmax (fun y => Real.log (s y) - Real.log (s o)) Finset.univ x = s x := by
  have h2 : ∀ y, Real.exp (Real.log (s y) - Real.log (s o)) = s y / s o := fun y => by
    rw [Real.exp_sub, Real.exp_log (hs y), Real.exp_log (hs o)]
  simp only [softmax, h2]
  rw [← Finset.sum_div, h1, div_div_div_cancel_right₀ (hs o).ne', div_one]

/-! ### The naive regression -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The population coefficient of the regression of `d` on `p` and a constant. -/
noncomputable def regressionSlope (P : Measure Ω) (d p : Ω → ℝ) : ℝ := cov[d, p; P] / Var[p; P]

/-- The variance of the residual for the coefficient `b`. -/
theorem variance_residual [IsProbabilityMeasure P] {d p : Ω → ℝ} (hd : MemLp d 2 P)
    (hp : MemLp p 2 P) (b : ℝ) :
    Var[d - b • p; P] = Var[d; P] - 2 * b * cov[d, p; P] + b ^ 2 * Var[p; P] := by
  rw [variance_sub hd (hp.const_smul b), covariance_smul_right, variance_smul]
  ring

/-- **The regression coefficient minimises the variance of the residual**. -/
theorem regressionSlope_optimal [IsProbabilityMeasure P] {d p : Ω → ℝ} (hd : MemLp d 2 P)
    (hp : MemLp p 2 P) (hv : 0 < Var[p; P]) (b : ℝ) :
    Var[d - regressionSlope P d p • p; P] ≤ Var[d - b • p; P] := by
  rw [variance_residual hd hp, variance_residual hd hp]
  have h1 : regressionSlope P d p * Var[p; P] = cov[d, p; P] := div_mul_cancel₀ _ hv.ne'
  rw [← h1]
  nlinarith [mul_nonneg hv.le (sq_nonneg (b - regressionSlope P d p))]

/-- **The naive regression of the inverted shares on prices** (Strzalecki, p. 148, corrected): if
firms raise prices by the full demand shock, `p = m + η` and `δ = b - m` with a constant `b` and
independent `m` and `η`, the coefficient of the price is `-Var m / (Var m + Var η)`. -/
theorem claim_10_7_naive_regression [IsProbabilityMeasure P] {m η : Ω → ℝ} (hm : MemLp m 2 P)
    (hη : MemLp η 2 P) (hi : IndepFun m η P) (b : ℝ) :
    regressionSlope P (fun ω => b - m ω) (m + η) = -Var[m; P] / (Var[m; P] + Var[η; P]) := by
  have hc := hi.covariance_eq_zero hm hη
  have h1 : cov[fun ω => b - m ω, m + η; P] = -Var[m; P] := by
    rw [covariance_const_sub_left (hm.integrable (by norm_num)), covariance_add_right hm hm hη, hc,
      covariance_self hm.aemeasurable, add_zero]
  rw [regressionSlope, h1, variance_add hm hη, hc, mul_zero, add_zero]

/-- **The price effect is underestimated but not zero**: the coefficient lies strictly between the
true value `-1` and zero. -/
theorem claim_10_7_naive_regression_bias [IsProbabilityMeasure P] {m η : Ω → ℝ} (hm : MemLp m 2 P)
    (hη : MemLp η 2 P) (hi : IndepFun m η P) (b : ℝ) (h1 : 0 < Var[m; P]) (h2 : 0 < Var[η; P]) :
    -1 < regressionSlope P (fun ω => b - m ω) (m + η) ∧
      regressionSlope P (fun ω => b - m ω) (m + η) < 0 := by
  rw [claim_10_7_naive_regression hm hη hi]
  have h3 := add_pos h1 h2
  exact ⟨by rw [lt_div_iff₀ h3]; linarith, div_neg_of_neg_of_pos (neg_neg_of_pos h1) h3⟩

/-- **The naive regression does not give a zero price effect** (Strzalecki, p. 148): with
independent standard normal `m` and `η` the coefficient of the price is `-1/2`. -/
theorem claim_10_7_naive_regression_printed_false : ∃ (P : Measure (ℝ × ℝ)) (m η : ℝ × ℝ → ℝ),
    IsProbabilityMeasure P ∧ MemLp m 2 P ∧ MemLp η 2 P ∧ IndepFun m η P ∧
      ∀ b : ℝ, regressionSlope P (fun ω => b - m ω) (m + η) = -1 / 2 := by
  have h1 : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving measurePreserving_fst
  have h2 : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving measurePreserving_snd
  have h3 : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := indepFun_prod measurable_id measurable_id
  have h4 : Var[(Prod.fst : ℝ × ℝ → ℝ); (gaussianReal 0 1).prod (gaussianReal 0 1)] = 1 := by
    have h := variance_map (μ := (gaussianReal 0 1).prod (gaussianReal 0 1)) (X := id)
      (Y := Prod.fst) aemeasurable_id measurable_fst.aemeasurable
    rw [measurePreserving_fst.map_eq, variance_id_gaussianReal] at h
    simpa using h.symm
  have h5 : Var[(Prod.snd : ℝ × ℝ → ℝ); (gaussianReal 0 1).prod (gaussianReal 0 1)] = 1 := by
    have h := variance_map (μ := (gaussianReal 0 1).prod (gaussianReal 0 1)) (X := id)
      (Y := Prod.snd) aemeasurable_id measurable_snd.aemeasurable
    rw [measurePreserving_snd.map_eq, variance_id_gaussianReal] at h
    simpa using h.symm
  refine ⟨_, Prod.fst, Prod.snd, inferInstance, h1, h2, h3, fun b => ?_⟩
  rw [claim_10_7_naive_regression h1 h2 h3, h4, h5]
  norm_num

/-! ### Instrumental variables -/

/-- **A valid instrument is uncorrelated with the demand shock** (Strzalecki, p. 149):
`E[η | z] = 0` gives `cov(η, z) = 0`. -/
theorem claim_10_7_valid_instrument [IsProbabilityMeasure P] {η z : Ω → ℝ} (hη : MemLp η 2 P)
    (hz : MemLp z 2 P) (hzm : Measurable z)
    (h : P[η | MeasurableSpace.comap z inferInstance] =ᵐ[P] 0) : cov[η, z; P] = 0 := by
  have hle : MeasurableSpace.comap z inferInstance ≤ ‹MeasurableSpace Ω› := hzm.comap_le
  have h1 : ∫ ω, η ω ∂P = 0 := by
    rw [← integral_condExp hle, integral_congr_ae h]
    simp
  have h2 : ∫ ω, (z * η) ω ∂P = 0 := by
    rw [← integral_condExp hle]
    have h3 := condExp_mul_of_stronglyMeasurable_left
      (comap_measurable (m := inferInstance) z).stronglyMeasurable (hz.integrable_mul hη)
      (hη.integrable (by norm_num))
    rw [integral_congr_ae h3]
    have h4 : (z * P[η | MeasurableSpace.comap z inferInstance]) =ᵐ[P] 0 := by
      filter_upwards [h] with ω hω
      rw [Pi.mul_apply, hω, Pi.zero_apply, mul_zero]
    rw [integral_congr_ae h4]
    simp
  rw [covariance_comm, covariance_eq_sub hz hη, h1, h2, mul_zero, sub_zero]

/-- **Instrumental variables identify the coefficients** (Strzalecki, p. 149): let
`δ = ∑ i, θ i * w i + η`, where the regressors `w` contain the price and the other attributes, and
let the instruments `z` be uncorrelated with `η`. Then `θ` is the only vector of coefficients for
which the imputed shocks are uncorrelated with the instruments if and only if the covariance matrix
of the regressors and the instruments has a trivial kernel. -/
theorem claim_10_7_instrumental_variables [IsProbabilityMeasure P] {I J : Type*} [Fintype I]
    {w : I → Ω → ℝ} {z : J → Ω → ℝ} {η : Ω → ℝ} (θ : I → ℝ) (hw : ∀ i, MemLp (w i) 2 P)
    (hz : ∀ j, MemLp (z j) 2 P) (hη : MemLp η 2 P) (hv : ∀ j, cov[η, z j; P] = 0) :
    (∀ θ' : I → ℝ, (∀ j, cov[(∑ i, θ i • w i + η) - ∑ i, θ' i • w i, z j; P] = 0) → θ' = θ) ↔
      ∀ c : I → ℝ, (∀ j, ∑ i, c i * cov[w i, z j; P] = 0) → c = 0 := by
  have hs : ∀ c : I → ℝ, MemLp (∑ i, c i • w i) 2 P := fun c =>
    memLp_finsetSum' _ fun i _ => (hw i).const_smul (c i)
  have hc : ∀ (c : I → ℝ) j, cov[∑ i, c i • w i, z j; P] = ∑ i, c i * cov[w i, z j; P] :=
    fun c j => by
      rw [covariance_sum_left (fun i => (hw i).const_smul (c i)) (hz j)]
      exact Finset.sum_congr rfl fun i _ => covariance_smul_left _
  have hd : ∀ (θ' : I → ℝ) j, cov[(∑ i, θ i • w i + η) - ∑ i, θ' i • w i, z j; P] =
      ∑ i, (θ i - θ' i) * cov[w i, z j; P] := fun θ' j => by
    rw [covariance_sub_left ((hs θ).add hη) (hs θ') (hz j), covariance_add_left (hs θ) hη (hz j),
      hv, add_zero, hc, hc, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [hd]
  constructor
  · intro h c h1
    have h2 := h (θ - c) fun j => by simpa using h1 j
    simpa using h2
  · intro h θ' h1
    exact (sub_eq_zero.1 (h (θ - θ') h1)).symm

/-- **One price and one instrument** (Strzalecki, p. 149): with `δ = -a * p + η` and a valid
instrument the coefficient is identified if and only if the instrument is correlated with the price.
It is then the ratio of the covariances. -/
theorem claim_10_7_instrument_relevance [IsProbabilityMeasure P] {p z η : Ω → ℝ} (a : ℝ)
    (hp : MemLp p 2 P) (hz : MemLp z 2 P) (hη : MemLp η 2 P) (hv : cov[η, z; P] = 0) :
    ((∀ a' : ℝ, cov[((-a) • p + η) - (-a') • p, z; P] = 0 → a' = a) ↔ cov[p, z; P] ≠ 0) ∧
      (cov[p, z; P] ≠ 0 → a = -(cov[(-a) • p + η, z; P] / cov[p, z; P])) := by
  have h1 : cov[(-a) • p + η, z; P] = -a * cov[p, z; P] := by
    rw [covariance_add_left (hp.const_smul _) hη hz, hv, add_zero, covariance_smul_left]
  have h2 : ∀ a' : ℝ, cov[((-a) • p + η) - (-a') • p, z; P] = (a' - a) * cov[p, z; P] :=
    fun a' => by
    rw [covariance_sub_left ((hp.const_smul _).add hη) (hp.const_smul _) hz, h1,
      covariance_smul_left]
    ring
  refine ⟨⟨fun h h0 => ?_, fun h a' h3 => ?_⟩, fun h => ?_⟩
  · have h4 := h (a + 1) (by rw [h2, h0, mul_zero])
    linarith
  · rw [h2] at h3
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right h)
  · rw [h1, mul_div_cancel_right₀ _ h, neg_neg]

/-- **A cost shock is a valid and relevant instrument** (Strzalecki, p. 149): if the price is
`p = z + η` with a cost shock `z` that is independent of the demand shock `η`, the coefficient of
the price is identified although the price is correlated with `η`. -/
theorem claim_10_7_cost_shock [IsProbabilityMeasure P] {z η : Ω → ℝ} (a : ℝ) (hz : MemLp z 2 P)
    (hη : MemLp η 2 P) (hi : IndepFun η z P) (h0 : 0 < Var[z; P]) (a' : ℝ)
    (h : cov[((-a) • (z + η) + η) - (-a') • (z + η), z; P] = 0) : a' = a := by
  have hv := hi.covariance_eq_zero hη hz
  refine ((claim_10_7_instrument_relevance a (hz.add hη) hz hη hv).1.2 ?_) a' h
  rw [covariance_add_left hz hη hz, hv, add_zero, covariance_self hz.aemeasurable]
  exact h0.ne'

end Strzalecki.DiscreteChoice
