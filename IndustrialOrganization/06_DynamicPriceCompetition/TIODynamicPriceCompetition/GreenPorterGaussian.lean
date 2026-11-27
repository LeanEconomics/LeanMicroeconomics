/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIODynamicPriceCompetition.GreenPorterLimit
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Green-Porter quantity collusion with Gaussian noise (Tirole, Exercise 6.9 (iii), p. 264)

`GreenPorterLimit` refutes both claims of Exercise 6.9 (iii) for uniform noise, whose density
does not vanish at the bottom of the support. Here the noise has full support:
`θ = 1 + εη`, `η ∼ N(0, 1)` (`gpGauss`, c.d.f. `Φ((y − 1)/ε)`, `gpGauss_cdf`; mean `1`,
`gpGauss_mean`), with `P(Q) = 1 − Q`, `c = 0` (`q^m = 1/4`, `q^c = 1/3`). There is no bottom of
the price support, every trigger gives a differentiable war probability (`gpGauss_dwar`), and
the program of Exercise 6.9 (ii) (`GpFeasible`, `IsGpOptimal`) is the right object.

**The constraint.** For `1/6 < q < 1/3`, with `y = p⁺/(1 − 2q)`, `z = (y − 1)/ε`,
`s = δ(1 − δ^T)`, `D = 1 − δ + Φ(z)s`, feasibility is `3εD(1 − 2q) = 2sφ(z)y(q − 1/6)`
(`gp_gauss_feasible`, `gp_gauss_foc`). At `q^m` it reads `sφ(z)(1 + εz) = 9εD(z)` and is solved
by the intermediate value theorem (`gp_gauss_ivt`, `gp_gauss_qm_point`). For any `k` and small
`ε` a solution has `z ≤ −k`, so the war probability is at most `Φ(−k)` (`gp_gauss_witness`):
the trigger sits in the thin lower tail, where `φ(z)/ε` stays bounded.

**Claim (a) holds.** For `ε ≤ δφ(0)/18` every optimum has `q⁺ > q^m`
(`exercise_6_9_iii_gauss_gt`). Below `q^m` a feasible point at `q^m` with fewer wars does
better. At `q^m` the feasible locus parametrised by the trigger has `Π` flat and the war
probability strictly increasing, so a lower trigger does better (`gp_gauss_locus`).

**Claim (b) holds.** As `ε → 0`, every sequence within `η → 0` of the supremum has
`V⁺ → Π(q^m)/(1 − δ)` and `q⁺ → q^m` (`exercise_6_9_iii_gauss_limit`); for optima also
`q⁺ > q^m` eventually (`exercise_6_9_iii_gauss_limit_optimal`). `gp_gauss_vplus_le`:
`V⁺ ≤ max(Π(q⁺), Π(q^c))/(1 − δ)`.
-/

namespace TIO.DynamicPriceCompetition

open MeasureTheory Set Filter Topology ProbabilityTheory

/-- The law of `θ = 1 + εη` with `η` standard normal (full support). -/
noncomputable def gpGauss (ε : ℝ) : Measure ℝ :=
  (gaussianReal 0 1).map (fun η => 1 + ε * η)

/-- `Φ`, the standard normal c.d.f. -/
noncomputable def gpPhi (z : ℝ) : ℝ := cdf (gaussianReal 0 1) z

/-- `Φ(z) = ∫_{(−∞, z]} φ`, `φ` the standard normal density. -/
theorem gpPhi_eq_integral (z : ℝ) : gpPhi z = ∫ x in Iic z, gaussianPDFReal 0 1 x := by
  rw [gpPhi, cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic
      (fun x _ => gaussianPDFReal_nonneg 0 1 x))]

/-- The standard normal density is continuous. -/
theorem gp_phi_continuous : Continuous (gaussianPDFReal 0 1) := by
  rw [gaussianPDFReal_def]; fun_prop

/-- `Φ' = φ`. -/
theorem gpPhi_hasDerivAt (z : ℝ) : HasDerivAt gpPhi (gaussianPDFReal 0 1 z) z := by
  have hI : ∀ a : ℝ, IntegrableOn (gaussianPDFReal 0 1) (Iic a) :=
    fun a => (integrable_gaussianPDFReal 0 1).integrableOn
  have h : gpPhi = fun u => gpPhi 0 + ∫ x in (0 : ℝ)..u, gaussianPDFReal 0 1 x := by
    funext u
    rw [← intervalIntegral.integral_Iic_sub_Iic (hI 0) (hI u), gpPhi_eq_integral,
      gpPhi_eq_integral]
    ring
  rw [h]
  exact ((gp_phi_continuous.integral_hasStrictDerivAt 0 z).hasDerivAt).const_add _

/-- `φ(−k) = φ(k)`. -/
theorem gp_phi_neg (k : ℝ) : gaussianPDFReal 0 1 (-k) = gaussianPDFReal 0 1 k := by
  simp [gaussianPDFReal_def]

/-- `θ = 1 + εη` is a probability law. -/
theorem gpGauss_isProb (ε : ℝ) : IsProbabilityMeasure (gpGauss ε) :=
  by unfold gpGauss; infer_instance

/-- The c.d.f. of `θ = 1 + εη`: `F_ε(y) = Φ((y − 1)/ε)`. -/
theorem gpGauss_cdf {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    cdf (gpGauss ε) y = gpPhi ((y - 1) / ε) := by
  have := gpGauss_isProb ε
  rw [cdf_eq_real, gpPhi, cdf_eq_real, measureReal_def, measureReal_def, gpGauss,
    Measure.map_apply (by fun_prop) measurableSet_Iic]
  congr 2
  ext x
  simp only [mem_preimage, mem_Iic]
  rw [le_div_iff₀ hε]
  constructor <;> intro h <;> linarith

/-- `θ` is integrable under `1 + εη`. -/
theorem gpGauss_integrable (ε : ℝ) : Integrable (fun θ : ℝ => θ) (gpGauss ε) := by
  rw [gpGauss, integrable_map_measure (by fun_prop) (by fun_prop)]
  have h1 : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  exact (integrable_const 1).add (h1.const_mul ε)

/-- `E[θ] = 1`. -/
theorem gpGauss_mean (ε : ℝ) : ∫ θ, θ ∂(gpGauss ε) = 1 := by
  rw [gpGauss, integral_map (by fun_prop) (by fun_prop)]
  have h1 : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  rw [integral_add (integrable_const 1) (h1.const_mul ε), integral_const_mul,
    integral_id_gaussianReal]
  simp

/-- Profits under Gaussian noise, `P(Q) = 1 − Q`, `c = 0`: `Πⁱ(qᵢ, qⱼ) = (1 − qᵢ − qⱼ)qᵢ`. -/
theorem gpGauss_profit (ε qi qj : ℝ) :
    spQProfit (gpGauss ε) (fun Q => 1 - Q) 0 qi qj = (1 - (qi + qj)) * qi := by
  have := gpGauss_isProb ε
  rw [spQProfit_eq _ (gpGauss_integrable ε), gpGauss_mean ε]
  ring

/-- `Π(q) = (1 − 2q)q` under Gaussian noise. -/
theorem gpGauss_sym (ε q : ℝ) :
    spQSym (gpGauss ε) (fun Q => 1 - Q) 0 q = (1 - (q + q)) * q :=
  gpGauss_profit ε q q

/-- The war probability under Gaussian noise: `α(qᵢ, qⱼ) = Φ((p⁺/(1 − qᵢ − qⱼ) − 1)/ε)`. -/
theorem gpGauss_war {ε : ℝ} (hε : 0 < ε) (pplus qi qj : ℝ) :
    spQWar (gpGauss ε) (fun Q => 1 - Q) pplus qi qj =
      gpPhi ((pplus / (1 - (qi + qj)) - 1) / ε) := by
  unfold spQWar
  rw [gpGauss_cdf hε]

/-- The marginal war probability under Gaussian noise (`2q < 1`):
`∂α/∂qᵢ(q, q) = φ(z) · (p⁺/(1 − 2q)²)/ε`, `z = (p⁺/(1 − 2q) − 1)/ε`. -/
theorem gpGauss_dwar {ε : ℝ} (hε : 0 < ε) (pplus q : ℝ) (hq : q + q < 1) :
    HasDerivAt (fun x => spQWar (gpGauss ε) (fun Q => 1 - Q) pplus x q)
      (gaussianPDFReal 0 1 ((pplus / (1 - (q + q)) - 1) / ε) *
        (pplus / (1 - (q + q)) ^ 2 / ε)) q := by
  simp only [gpGauss_war hε]
  have h := ((gp_ratio_deriv pplus q hq).sub_const 1).div_const ε
  exact (gpPhi_hasDerivAt _).comp q h

/-- The own marginal profit `1 − 3q` under Gaussian noise. -/
theorem gpGauss_dprof (ε q : ℝ) :
    HasDerivAt (fun x => spQProfit (gpGauss ε) (fun Q => 1 - Q) 0 x q) (1 - 3 * q) q := by
  have h : (fun x => spQProfit (gpGauss ε) (fun Q => 1 - Q) 0 x q) =
      fun x => (1 - (x + q)) * x := funext fun x => gpGauss_profit ε x q
  rw [h]
  have h1 : HasDerivAt (fun x : ℝ => 1 - (x + q)) (-1) q := by
    simpa using ((hasDerivAt_id q).add_const q).const_sub 1
  convert h1.mul (hasDerivAt_id' q) using 1
  ring

/-- **The incentive constraint under Gaussian noise, sufficiency.** For `1/6 < q < 1/3`, a
trigger ratio `y` (`p⁺ = y(1 − 2q)`, standardised trigger `z = (y − 1)/ε`), `T`, and
`s = δ(1 − δ^T)`, `D = 1 − δ + Φ(z)s`: if `3εD(1 − 2q) = 2sφ(z)y(q − 1/6)` then
`(q, p⁺, T)` is feasible for the program of Exercise 6.9 (ii). -/
theorem gp_gauss_feasible {ε δ q y : ℝ} {T : ℕ∞} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hq6 : 1 / 6 < q) (hq3 : q < 1 / 3)
    (hfoc : 3 * ε * (1 - δ + gpPhi ((y - 1) / ε) * (δ * (1 - spPow δ T))) * (1 - (q + q)) =
      2 * (δ * (1 - spPow δ T)) * gaussianPDFReal 0 1 ((y - 1) / ε) * y * (q - 1 / 6)) :
    GpFeasible (gpGauss ε) (fun Q => 1 - Q) 0 (1 / 3) δ q (y * (1 - (q + q))) T := by
  have hden : 0 < 1 - (q + q) := by linarith
  have hy : y * (1 - (q + q)) / (1 - (q + q)) = y := by
    rw [mul_div_assoc, div_self hden.ne', mul_one]
  have hW := gpGauss_dwar hε (y * (1 - (q + q))) q (by linarith)
  rw [hy] at hW
  refine ⟨1 - 3 * q, _, gpGauss_dprof ε q, hW, ?_⟩
  rw [gpGauss_sym, gpGauss_sym, gpGauss_war hε, hy,
    show (1 - (1 / 3 + 1 / 3)) * (1 / 3 : ℝ) = 1 / 9 by norm_num]
  set Φz := gpPhi ((y - 1) / ε)
  set φz := gaussianPDFReal 0 1 ((y - 1) / ε)
  set sp := spPow δ T
  have hD : 1 - Φz * (δ * sp) - (1 - Φz) * δ = 1 - δ + Φz * (δ * (1 - sp)) := by ring
  rw [hD]
  have hΦ0 : 0 ≤ Φz := cdf_nonneg _ _
  have hΦ1 : Φz ≤ 1 := cdf_le_one _ _
  obtain ⟨hD0, -⟩ := gp_den_bounds hδ0 hδ1 hΦ0 hΦ1 T
  have hDpos : 0 < 1 - δ + Φz * (δ * (1 - sp)) := by linarith
  set D := 1 - δ + Φz * (δ * (1 - sp))
  have e : y * (1 - (q + q)) / (1 - (q + q)) ^ 2 = y / (1 - (q + q)) := by
    field_simp
  rw [e]
  symm
  calc δ * (φz * (y / (1 - (q + q)) / ε)) * (((1 - (q + q)) * q - 1 / 9) / D) * (1 - sp)
      = (1 / 3 - q) * (2 * (δ * (1 - sp)) * φz * y * (q - 1 / 6)) /
          (ε * (1 - (q + q)) * D) := by field_simp; ring
    _ = (1 / 3 - q) * (3 * ε * D * (1 - (q + q))) / (ε * (1 - (q + q)) * D) := by rw [← hfoc]
    _ = (1 / 3 - q) * 3 * ((ε * (1 - (q + q)) * D) / (ε * (1 - (q + q)) * D)) := by ring
    _ = 1 - 3 * q := by rw [div_self (mul_pos (mul_pos hε hden) hDpos).ne']; ring

/-- **The incentive constraint under Gaussian noise, necessity.** If `(q, p⁺, T)` is feasible
and `1/6 < q < 1/3`, then with `y = p⁺/(1 − 2q)`, `z = (y − 1)/ε`:
`3εD(1 − 2q) = 2sφ(z)y(q − 1/6)`. -/
theorem gp_gauss_foc {ε δ q pplus : ℝ} {T : ℕ∞} (hε : 0 < ε) (hq6 : 1 / 6 < q)
    (hq3 : q < 1 / 3) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hf : GpFeasible (gpGauss ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T) :
    3 * ε * (1 - δ + gpPhi ((pplus / (1 - (q + q)) - 1) / ε) * (δ * (1 - spPow δ T))) *
        (1 - (q + q)) =
      2 * (δ * (1 - spPow δ T)) * gaussianPDFReal 0 1 ((pplus / (1 - (q + q)) - 1) / ε) *
        (pplus / (1 - (q + q))) * (q - 1 / 6) := by
  obtain ⟨dProf, dWar, hP, hW, hfoc⟩ := hf
  have hden : 0 < 1 - (q + q) := by linarith
  have hdp : dProf = 1 - 3 * q := hP.unique (gpGauss_dprof ε q)
  have hdw := hW.unique (gpGauss_dwar hε pplus q (by linarith))
  rw [hdp, hdw, gpGauss_sym, gpGauss_sym, gpGauss_war hε,
    show (1 - (1 / 3 + 1 / 3)) * (1 / 3 : ℝ) = 1 / 9 by norm_num] at hfoc
  set Φz := gpPhi ((pplus / (1 - (q + q)) - 1) / ε)
  set φz := gaussianPDFReal 0 1 ((pplus / (1 - (q + q)) - 1) / ε)
  set sp := spPow δ T
  have hΦ0 : 0 ≤ Φz := cdf_nonneg _ _
  have hΦ1 : Φz ≤ 1 := cdf_le_one _ _
  obtain ⟨hD0, -⟩ := gp_den_bounds hδ0 hδ1 hΦ0 hΦ1 T
  have hD : 1 - Φz * (δ * sp) - (1 - Φz) * δ = 1 - δ + Φz * (δ * (1 - sp)) := by ring
  rw [hD] at hfoc
  have hDpos : 0 < 1 - δ + Φz * (δ * (1 - sp)) := by linarith
  have e : pplus / (1 - (q + q)) ^ 2 = pplus / (1 - (q + q)) / (1 - (q + q)) := by
    field_simp
  rw [e] at hfoc
  set y := pplus / (1 - (q + q))
  set D := 1 - δ + Φz * (δ * (1 - sp))
  have key : (1 - 3 * q) * (ε * (1 - (q + q)) * D) =
      δ * (1 - sp) * φz * y * ((1 - (q + q)) * q - 1 / 9) := by
    have hw : 1 - (q + q) ≠ 0 := hden.ne'
    have hD' : D ≠ 0 := hDpos.ne'
    have hε' : ε ≠ 0 := hε.ne'
    clear_value y D φz Φz sp
    generalize 1 - (q + q) = w at hfoc hw ⊢
    rw [hfoc]
    field_simp
  have h3 : (1 / 3 - q) * (3 * ε * D * (1 - (q + q))) =
      (1 / 3 - q) * (2 * (δ * (1 - sp)) * φz * y * (q - 1 / 6)) := by
    linear_combination key
  exact mul_left_cancel₀ (by linarith) h3

/-- `Φ` is monotone. -/
theorem gpPhi_mono {a b : ℝ} (h : a ≤ b) : gpPhi a ≤ gpPhi b := monotone_cdf _ h

/-- **The incentive constraint at `q^m = 1/4`, existence by the intermediate value theorem.**
With `s = δ(1 − δ^T)`, `D(w) = 1 − δ + Φ(w)s`, the constraint at `q^m` reads
`sφ(w)(1 + εw) = 9εD(w)`. If at some `z ≥ −1/ε` the left side is at least the right side, a
solution `w ∈ [−1/ε, z]` exists (at `w = −1/ε` the trigger price is `0` and the left side
vanishes). -/
theorem gp_gauss_ivt {ε δ z : ℝ} {T : ℕ∞} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hz : -1 / ε ≤ z)
    (hpos : 9 * ε * (1 - δ + gpPhi z * (δ * (1 - spPow δ T))) ≤
      δ * (1 - spPow δ T) * gaussianPDFReal 0 1 z * (1 + ε * z)) :
    ∃ w ∈ Icc (-1 / ε) z, δ * (1 - spPow δ T) * gaussianPDFReal 0 1 w * (1 + ε * w) =
      9 * ε * (1 - δ + gpPhi w * (δ * (1 - spPow δ T))) := by
  set s := δ * (1 - spPow δ T)
  set H : ℝ → ℝ := fun w => s * gaussianPDFReal 0 1 w * (1 + ε * w) -
    9 * ε * (1 - δ + gpPhi w * s) with hH
  have hc : Continuous H := by
    have h1 : Continuous gpPhi :=
      continuous_iff_continuousAt.2 fun x => (gpPhi_hasDerivAt x).continuousAt
    have h2 := gp_phi_continuous
    rw [hH]; fun_prop
  have hlo : H (-1 / ε) ≤ 0 := by
    have hΦ0 : 0 ≤ gpPhi (-1 / ε) := cdf_nonneg _ _
    have hΦ1 : gpPhi (-1 / ε) ≤ 1 := cdf_le_one _ _
    obtain ⟨hD0, -⟩ := gp_den_bounds hδ0 hδ1 hΦ0 hΦ1 T
    have e : 1 + ε * (-1 / ε) = 0 := by field_simp; ring
    simp only [hH, e, mul_zero, zero_sub]
    have : 0 ≤ 9 * ε * (1 - δ + gpPhi (-1 / ε) * s) := by
      apply mul_nonneg (by positivity); linarith
    linarith
  have hhi : 0 ≤ H z := by simp only [hH]; linarith
  obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc hz hc.continuousOn ⟨hlo, hhi⟩
  refine ⟨w, hw, ?_⟩
  simp only [hH] at hw0
  linarith

/-- **The monopoly-output point.** If `sφ(w)(1 + εw) = 9εD(w)`, then `q⁺ = q^m = 1/4` with
trigger price `p⁺ = (1 + εw)/2` (standardised trigger `w`) and punishment `T` is feasible for
the program of Exercise 6.9 (ii), with `V⁺ = Π(q^c)/(1 − δ) + (1/72)/(1 − δ + Φ(w)s)`. -/
theorem gp_gauss_qm_point {ε δ w : ℝ} {T : ℕ∞} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hw : δ * (1 - spPow δ T) * gaussianPDFReal 0 1 w * (1 + ε * w) =
      9 * ε * (1 - δ + gpPhi w * (δ * (1 - spPow δ T)))) :
    GpFeasible (gpGauss ε) (fun Q => 1 - Q) 0 (1 / 3) δ (1 / 4)
        ((1 + ε * w) * (1 - (1 / 4 + 1 / 4))) T ∧
      gpV (gpGauss ε) (fun Q => 1 - Q) 0 (1 / 3) δ (1 / 4) ((1 + ε * w) * (1 - (1 / 4 + 1 / 4))) T
        = 1 / 9 / (1 - δ) + 1 / 72 / (1 - δ + gpPhi w * (δ * (1 - spPow δ T))) := by
  have hz : (1 + ε * w - 1) / ε = w := by field_simp; ring
  constructor
  · apply gp_gauss_feasible hε hδ0 hδ1 (by norm_num) (by norm_num)
    rw [hz]
    linear_combination (-1 / 6) * hw
  · rw [gpV_eq _ _ _ _ _ _ hδ0 hδ1, gpValue, gpGauss_sym, gpGauss_sym, gpGauss_war hε]
    have hy : (1 + ε * w) * (1 - (1 / 4 + 1 / 4)) / (1 - (1 / 4 + 1 / 4)) = 1 + ε * w := by
      field_simp
    rw [hy, hz]
    norm_num

/-- **A feasible monopoly-output point with few wars.** For `εk ≤ 1/2` and
`ε ≤ δφ(k)/18`, there is a trigger price `p⁺` such that `(q^m, p⁺, ∞)` is feasible and
`V⁺ ≥ Π(q^c)/(1 − δ) + (1/72)/(1 − δ + Φ(−k)δ)`: the war probability on path is at most
`Φ(−k)`. -/
theorem gp_gauss_witness {ε δ k : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hεk : ε * k ≤ 1 / 2) (hsmall : ε ≤ δ * gaussianPDFReal 0 1 k / 18) :
    ∃ pplus, GpFeasible (gpGauss ε) (fun Q => 1 - Q) 0 (1 / 3) δ (1 / 4) pplus ⊤ ∧
      1 / 9 / (1 - δ) + 1 / 72 / (1 - δ + gpPhi (-k) * δ) ≤
        gpV (gpGauss ε) (fun Q => 1 - Q) 0 (1 / 3) δ (1 / 4) pplus ⊤ := by
  have hs : δ * (1 - spPow δ ⊤) = δ := by simp
  have hφ := gaussianPDFReal_pos 0 1 k one_ne_zero
  have hΦ0 : 0 ≤ gpPhi (-k) := cdf_nonneg _ _
  have hΦ1 : gpPhi (-k) ≤ 1 := cdf_le_one _ _
  have hzk : -1 / ε ≤ -k := by
    rw [div_le_iff₀ hε]; nlinarith
  obtain ⟨w, hw, hw0⟩ := gp_gauss_ivt (T := ⊤) hε hδ0.le hδ1 hzk (by
    rw [hs, gp_phi_neg]
    have h1 : 1 - δ + gpPhi (-k) * δ ≤ 1 := by nlinarith
    have h2 : δ * gaussianPDFReal 0 1 k * (1 / 2) ≤ δ * gaussianPDFReal 0 1 k * (1 + ε * -k) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith)
  obtain ⟨hf, hV⟩ := gp_gauss_qm_point hε hδ0.le hδ1 hw0
  refine ⟨_, hf, ?_⟩
  rw [hV, hs]
  have hΦw : gpPhi w ≤ gpPhi (-k) := gpPhi_mono hw.2
  have hΦw0 : 0 ≤ gpPhi w := cdf_nonneg _ _
  have hd : 0 < 1 - δ + gpPhi w * δ := by nlinarith
  have : 1 / 72 / (1 - δ + gpPhi (-k) * δ) ≤ 1 / 72 / (1 - δ + gpPhi w * δ) :=
    div_le_div_of_nonneg_left (by norm_num) hd (by nlinarith)
  linarith

/-- `V⁺ ≤ max(Π(q⁺), Π(q^c))/(1 − δ)` for every `(q⁺, p⁺, T)` under Gaussian noise. -/
theorem gp_gauss_vplus_le {ε δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (q pplus : ℝ)
    (T : ℕ∞) : gpV (gpGauss ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T ≤
      max ((1 - (q + q)) * q) (1 / 9) / (1 - δ) := by
  rw [gpV_eq _ _ _ _ _ _ hδ0 hδ1, gpValue, gpGauss_sym, gpGauss_sym,
    show (1 - (1 / 3 + 1 / 3)) * (1 / 3 : ℝ) = 1 / 9 by norm_num]
  have hα0 := cdf_nonneg (gpGauss ε) (pplus / (1 - (q + q)))
  have hα1 := cdf_le_one (gpGauss ε) (pplus / (1 - (q + q)))
  obtain ⟨hD0, -⟩ := gp_den_bounds hδ0 hδ1 hα0 hα1 T
  unfold spQWar
  set D := 1 - δ + cdf (gpGauss ε) (pplus / (1 - (q + q))) * (δ * (1 - spPow δ T))
  have hd : 0 < 1 - δ := by linarith
  have hDpos : 0 < D := by linarith
  rcases le_or_gt ((1 - (q + q)) * q) (1 / 9) with h | h
  · rw [max_eq_right h]
    have := div_nonpos_of_nonpos_of_nonneg (by linarith : (1 - (q + q)) * q - 1 / 9 ≤ 0)
      hDpos.le
    linarith
  · rw [max_eq_left h.le]
    have h1 : ((1 - (q + q)) * q - 1 / 9) / D ≤ ((1 - (q + q)) * q - 1 / 9) / (1 - δ) :=
      div_le_div_of_nonneg_left (by linarith) hd hD0
    have h2 : 1 / 9 / (1 - δ) + ((1 - (q + q)) * q - 1 / 9) / (1 - δ) =
        (1 - (q + q)) * q / (1 - δ) := by field_simp; ring
    linarith

/-- **The feasible locus through a monopoly-output point.** If `(q^m, p⁺, T)` is feasible with
standardised trigger `z` (`sφ(z)(1 + εz) = 9εD(z)`, `s = δ(1 − δ^T) > 0`), then some
feasible `(q', p', T)` has a strictly higher `V⁺`. Along the locus
`q(w) = (9 + v(w))/(6(3 + v(w)))`, `v(w) = sφ(w)(1 + εw)/(εD(w))`, the profit `Π(q(w))` is
flat at `w = z` (`Π'(q^m) = 0`) while the war probability `Φ(w)` has slope `φ(z) > 0`, so a
trigger slightly below `z` is better (`exercise_6_9_iii_local_left`). -/
theorem gp_gauss_locus {ε δ z : ℝ} {T : ℕ∞} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hspos : 0 < δ * (1 - spPow δ T))
    (h9 : δ * (1 - spPow δ T) * gaussianPDFReal 0 1 z * (1 + ε * z) =
      9 * ε * (1 - δ + gpPhi z * (δ * (1 - spPow δ T)))) :
    ∃ q' p', GpFeasible (gpGauss ε) (fun Q => 1 - Q) 0 (1 / 3) δ q' p' T ∧
      gpValue δ (1 / 9) (1 / 8) (gpPhi z) (δ * (1 - spPow δ T)) <
        gpV (gpGauss ε) (fun Q => 1 - Q) 0 (1 / 3) δ q' p' T := by
  set s := δ * (1 - spPow δ T) with hs
  have hφz := gaussianPDFReal_pos 0 1 z one_ne_zero
  set D : ℝ → ℝ := fun w => 1 - δ + gpPhi w * s with hDdef
  have hDp : ∀ w, 0 < D w := by
    intro w
    have h0 : 0 ≤ gpPhi w := cdf_nonneg _ _
    simp only [hDdef]; linarith [mul_nonneg h0 hspos.le]
  set v : ℝ → ℝ := fun w => s * gaussianPDFReal 0 1 w * (1 + ε * w) / (ε * D w) with hvdef
  have hvz : v z = 9 := by
    simp only [hvdef]
    rw [h9, div_eq_iff (mul_pos hε (hDp z)).ne']
    simp only [hDdef]; ring
  set Qf : ℝ → ℝ := fun w => (9 + v w) / (6 * (3 + v w)) with hQdef
  have hQz : Qf z = 1 / 4 := by simp only [hQdef]; rw [hvz]; norm_num
  have hφd : Differentiable ℝ (gaussianPDFReal 0 1) := by
    rw [gaussianPDFReal_def]; fun_prop
  have hΦd : Differentiable ℝ gpPhi := fun x => (gpPhi_hasDerivAt x).differentiableAt
  have hvd : DifferentiableAt ℝ v z := by
    have hn : DifferentiableAt ℝ (fun w => s * gaussianPDFReal 0 1 w * (1 + ε * w)) z := by
      have := hφd z; fun_prop
    have hdn : DifferentiableAt ℝ (fun w => ε * D w) z := by
      have := hΦd z; simp only [hDdef]; fun_prop
    exact hn.div hdn (mul_pos hε (hDp z)).ne'
  have hQd : DifferentiableAt ℝ Qf z := by
    have h3 : 6 * (3 + v z) ≠ 0 := by rw [hvz]; norm_num
    exact ((differentiableAt_const _).add hvd).div
      (((differentiableAt_const _).add hvd).const_mul 6) h3
  have hQ := hQd.hasDerivAt
  have hPi : HasDerivAt (fun w => (1 - (Qf w + Qf w)) * Qf w) 0 z := by
    have h := ((hQ.add hQ).const_sub 1).mul hQ
    convert h using 1
    simp only [Pi.add_apply, hQz]; ring
  have hgain : (1 : ℝ) / 9 < (1 - (Qf z + Qf z)) * Qf z := by rw [hQz]; norm_num
  have hloc := exercise_6_9_iii_local_left (b := 1 / 9) (δ := δ) hPi (gpPhi_hasDerivAt z)
    hφz hspos hgain (hDp z)
  have hv3 : ∀ᶠ w in 𝓝[<] z, 3 < v w :=
    nhdsWithin_le_nhds (hvd.continuousAt.eventually (lt_mem_nhds (by rw [hvz]; norm_num)))
  obtain ⟨w, hlt, hv3w⟩ := (hloc.and hv3).exists
  have hVd : v w * (ε * D w) = s * gaussianPDFReal 0 1 w * (1 + ε * w) := by
    simp only [hvdef]
    exact div_mul_cancel₀ _ (mul_pos hε (hDp w)).ne'
  have hqw' : Qf w = (9 + v w) / (6 * (3 + v w)) := rfl
  have hDw : D w = 1 - δ + gpPhi w * s := rfl
  rw [hQz] at hlt
  clear_value Qf v D
  set V := v w
  set qw := Qf w
  have h3V : 0 < 3 + V := by linarith
  have hq6w : 1 / 6 < qw := by rw [hqw', lt_div_iff₀ (by positivity)]; linarith
  have hq3w : qw < 1 / 3 := by rw [hqw', div_lt_iff₀ (by positivity)]; linarith
  have hzw : (1 + ε * w - 1) / ε = w := by field_simp; ring
  refine ⟨qw, (1 + ε * w) * (1 - (qw + qw)), ?_, ?_⟩
  · apply gp_gauss_feasible hε hδ0 hδ1 hq6w hq3w
    rw [hzw, ← hs, ← hDw]
    have e : 2 * s * gaussianPDFReal 0 1 w * (1 + ε * w) * (qw - 1 / 6) =
        2 * (V * (ε * D w)) * (qw - 1 / 6) := by rw [hVd]; ring
    rw [e, hqw']
    have hV3 : (3 + V) ≠ 0 := h3V.ne'
    field_simp
    ring
  · have hden' : 0 < 1 - (qw + qw) := by linarith
    have hyw : (1 + ε * w) * (1 - (qw + qw)) / (1 - (qw + qw)) = 1 + ε * w := by
      rw [mul_div_assoc, div_self hden'.ne', mul_one]
    rw [gpV_eq _ _ _ _ _ _ hδ0 hδ1, gpGauss_sym, gpGauss_sym, gpGauss_war hε, hyw, hzw, ← hs,
      show (1 - (1 / 3 + 1 / 3)) * (1 / 3 : ℝ) = 1 / 9 by norm_num]
    convert hlt using 2
    norm_num

/-- **Exercise 6.9 (iii), "`q⁺ > q^m`" (Tirole, p. 264), holds under Gaussian noise.** With
`θ = 1 + εη`, `η ∼ N(0, 1)`, `P(Q) = 1 − Q`, `c = 0` (`q^m = 1/4`), `0 < δ < 1` and
`ε ≤ δφ(0)/18`, every solution `(q⁺, p⁺, T)` of the program of Exercise 6.9 (ii) has
`q⁺ > q^m`. Proof: an optimum beats Cournot (`gp_gauss_witness`), so `1/6 < q⁺ < 1/3`.
Below `q^m` the required marginal war probability is larger, and the
intermediate-value theorem gives a feasible `(q^m, p', T)` with fewer wars and higher `V⁺`.
At `q^m` the feasible locus parametrised by the standardised trigger `w`,
`q(w) = (9 + v(w))/(6(3 + v(w)))` with `v = sφ(w)(1 + εw)/(εD(w))`, has `Π(q(w))` flat at
`q^m` while the war probability `Φ(w)` has slope `φ > 0`, so lowering `w` slightly is a strict
improvement (`exercise_6_9_iii_local_left`). The existence of an optimum is not claimed. -/
theorem exercise_6_9_iii_gauss_gt {ε δ q pplus : ℝ} {T : ℕ∞} (hε : 0 < ε) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hsmall : ε ≤ δ * gaussianPDFReal 0 1 0 / 18)
    (hopt : IsGpOptimal (gpGauss ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T) : 1 / 4 < q := by
  obtain ⟨hf, hbest⟩ := hopt
  have h19 : (1 - (1 / 3 + 1 / 3)) * (1 / 3 : ℝ) = 1 / 9 := by norm_num
  -- an optimum beats the Cournot value
  obtain ⟨pw, hfw, hVw⟩ := gp_gauss_witness (k := 0) hε hδ0 hδ1 (by simp) hsmall
  have hL : 1 / 9 / (1 - δ) < 1 / 9 / (1 - δ) + 1 / 72 / (1 - δ + gpPhi (-0) * δ) := by
    have h0 : 0 ≤ gpPhi (-0) := cdf_nonneg _ _
    have : 0 < 1 - δ + gpPhi (-0) * δ := by linarith [mul_nonneg h0 hδ0.le]
    linarith [div_pos (by norm_num : (0 : ℝ) < 1 / 72) this]
  have hV : 1 / 9 / (1 - δ) < gpV (gpGauss ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T :=
    lt_of_lt_of_le hL (hVw.trans (hbest _ _ _ hfw))
  have hmax := gp_gauss_vplus_le (ε := ε) hδ0.le hδ1 q pplus T
  have hd : 0 < 1 - δ := by linarith
  have hPq : 1 / 9 < (1 - (q + q)) * q := by
    by_contra h
    rw [max_eq_right (not_lt.1 h)] at hmax
    linarith
  have hprod : 0 < (1 / 3 - q) * (q - 1 / 6) := by
    have : (1 - (q + q)) * q - 1 / 9 = 2 * ((1 / 3 - q) * (q - 1 / 6)) := by ring
    linarith
  have hq6 : 1 / 6 < q := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hq3 : q < 1 / 3 := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hfoc := gp_gauss_foc hε hq6 hq3 hδ0.le hδ1 hf
  have hden : 0 < 1 - (q + q) := by linarith
  set y := pplus / (1 - (q + q)) with hy
  set z := (y - 1) / ε with hz
  set s := δ * (1 - spPow δ T) with hs
  have hs0 : 0 ≤ s := mul_nonneg hδ0.le (by linarith [spPow_le_one hδ0.le hδ1.le T])
  have hφz := gaussianPDFReal_pos 0 1 z one_ne_zero
  have hΦz0 : 0 ≤ gpPhi z := cdf_nonneg _ _
  have hΦz1 : gpPhi z ≤ 1 := cdf_le_one _ _
  obtain ⟨hDz, -⟩ := gp_den_bounds hδ0.le hδ1 hΦz0 hΦz1 T
  rw [← hs] at hDz
  have hDpos : 0 < 1 - δ + gpPhi z * s := by linarith
  have hwar : spQWar (gpGauss ε) (fun Q => 1 - Q) pplus q q = gpPhi z := gpGauss_war hε _ _ _
  have hVopt : gpV (gpGauss ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T =
      gpValue δ (1 / 9) ((1 - (q + q)) * q) (gpPhi z) s := by
    rw [gpV_eq _ _ _ _ _ _ hδ0.le hδ1, gpGauss_sym, gpGauss_sym, h19, hwar]
  have h1εz : 1 + ε * z = y := by rw [hz]; field_simp; ring
  rcases lt_trichotomy q (1 / 4) with hlt | heq | hgt
  · -- below `q^m`: move to `q^m` with no more wars
    exfalso
    have hrhs : 0 < 2 * s * gaussianPDFReal 0 1 z * y * (q - 1 / 6) := by
      rw [← hfoc]; positivity
    have hsφy : 0 < s * gaussianPDFReal 0 1 z * y := by
      have e : 2 * s * gaussianPDFReal 0 1 z * y * (q - 1 / 6) =
          (s * gaussianPDFReal 0 1 z * y) * (2 * (q - 1 / 6)) := by ring
      rw [e] at hrhs
      exact (pos_iff_pos_of_mul_pos hrhs).2 (by linarith)
    have hypos : 0 < y := by
      by_contra h
      have : s * gaussianPDFReal 0 1 z * y ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs0 hφz.le) (not_lt.1 h)
      linarith
    have hzlo : -1 / ε ≤ z := by
      rw [hz]; exact div_le_div_of_nonneg_right (by linarith) hε.le
    have hneed : 9 * ε * (1 - δ + gpPhi z * s) ≤ s * gaussianPDFReal 0 1 z * (1 + ε * z) := by
      rw [h1εz]
      have hk : 0 < q - 1 / 6 := by linarith
      have h1 : 9 * ε * (1 - δ + gpPhi z * s) * (2 * (q - 1 / 6)) ≤
          3 * ε * (1 - δ + gpPhi z * s) * (1 - (q + q)) := by
        have : 0 ≤ ε * (1 - δ + gpPhi z * s) := by positivity
        nlinarith
      have h2 : 3 * ε * (1 - δ + gpPhi z * s) * (1 - (q + q)) =
          (s * gaussianPDFReal 0 1 z * y) * (2 * (q - 1 / 6)) := by rw [hfoc]; ring
      rw [h2] at h1
      exact le_of_mul_le_mul_right h1 (by linarith)
    obtain ⟨w, hw, hw0⟩ := gp_gauss_ivt hε hδ0.le hδ1 hzlo hneed
    obtain ⟨hf', hV'⟩ := gp_gauss_qm_point hε hδ0.le hδ1 hw0
    have hle := hbest _ _ _ hf'
    rw [hV', hVopt, gpValue, ← hs] at hle
    have hΦw : gpPhi w ≤ gpPhi z := gpPhi_mono hw.2
    have hΦw0 : 0 ≤ gpPhi w := cdf_nonneg _ _
    have hDw : 0 < 1 - δ + gpPhi w * s := by linarith [mul_nonneg hΦw0 hs0]
    have hDle : 1 - δ + gpPhi w * s ≤ 1 - δ + gpPhi z * s := by
      linarith [mul_le_mul_of_nonneg_right hΦw hs0]
    have hgap : (1 - (q + q)) * q - 1 / 9 < 1 / 72 := by
      have h1 := sq_pos_of_pos (sub_pos.2 hlt)
      have h2 : (1 / 8 : ℝ) - (1 - (q + q)) * q = 2 * (1 / 4 - q) ^ 2 := by ring
      linarith
    have k1 : ((1 - (q + q)) * q - 1 / 9) / (1 - δ + gpPhi z * s) <
        1 / 72 / (1 - δ + gpPhi z * s) := div_lt_div_of_pos_right hgap hDpos
    have k2 : 1 / 72 / (1 - δ + gpPhi z * s) ≤ 1 / 72 / (1 - δ + gpPhi w * s) :=
      div_le_div_of_nonneg_left (by norm_num) hDw hDle
    linarith
  · -- at `q^m`: move along the feasible locus in the trigger
    exfalso
    have h9 : s * gaussianPDFReal 0 1 z * (1 + ε * z) = 9 * ε * (1 - δ + gpPhi z * s) := by
      rw [h1εz]; rw [heq] at hfoc; linear_combination (-6) * hfoc
    have hspos : 0 < s := by
      rcases hs0.lt_or_eq with h | h
      · exact h
      · exfalso
        have hp : 0 < 9 * ε * (1 - δ + gpPhi z * s) := mul_pos (mul_pos (by norm_num) hε) hDpos
        rw [← h9, ← h] at hp
        simp at hp
    obtain ⟨q', p', hf', hlt⟩ := gp_gauss_locus hε hδ0.le hδ1 (hs ▸ hspos) (hs ▸ h9)
    have hle := hbest _ _ _ hf'
    rw [hVopt, heq] at hle
    rw [← hs] at hlt
    norm_num at hle hlt
    linarith
  · exact hgt

/-- **Exercise 6.9 (iii), "`q⁺ → q^m` as the noise vanishes" (Tirole, p. 264), holds under
Gaussian noise.** Let `ε → 0` along any filter, and let `(q⁺, p⁺, T)` come within `η → 0` of
the supremum of the program of Exercise 6.9 (ii) at noise `ε` (every feasible point gives at
most `V⁺ + η`). Then `V⁺ → Π(q^m)/(1 − δ) = 1/(8(1 − δ))` (full monopoly profit, no wars in
the limit) and `q⁺ → q^m = 1/4`. The trigger can sit far in the lower tail
(`Φ(z) ≤ Φ(−k)` for any fixed `k` once `ε` is small, `gp_gauss_witness`), where the density,
unlike the uniform density, is small. -/
theorem exercise_6_9_iii_gauss_limit {ι : Type*} {l : Filter ι} {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (ε q pplus η : ι → ℝ) (T : ι → ℕ∞) (hε : ∀ᶠ i in l, 0 < ε i)
    (hlim : Tendsto ε l (𝓝 0)) (hη : Tendsto η l (𝓝 0))
    (hnear : ∀ᶠ i in l, ∀ q' p' T',
      GpFeasible (gpGauss (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ q' p' T' →
      gpV (gpGauss (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ q' p' T' ≤
        gpV (gpGauss (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i) + η i) :
    Tendsto (fun i => gpV (gpGauss (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i)) l
        (𝓝 (1 / 8 / (1 - δ))) ∧ Tendsto q l (𝓝 (1 / 4)) := by
  set Vf := fun i => gpV (gpGauss (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i)
    with hVf
  have hd : 0 < 1 - δ := by linarith
  have hmax : ∀ i, Vf i ≤ max ((1 - (q i + q i)) * q i) (1 / 9) / (1 - δ) := fun i =>
    gp_gauss_vplus_le hδ0.le hδ1 (q i) (pplus i) (T i)
  have hup : ∀ i, Vf i ≤ 1 / 8 / (1 - δ) := by
    intro i
    have h1 : max ((1 - (q i + q i)) * q i) (1 / 9) ≤ 1 / 8 :=
      max_le (by nlinarith [sq_nonneg (q i - 1 / 4)]) (by norm_num)
    exact (hmax i).trans (div_le_div_of_nonneg_right h1 hd.le)
  have hLk : Tendsto (fun k : ℝ => 1 / 9 / (1 - δ) + 1 / 72 / (1 - δ + gpPhi (-k) * δ)) atTop
      (𝓝 (1 / 8 / (1 - δ))) := by
    have h1 : Tendsto (fun k : ℝ => gpPhi (-k)) atTop (𝓝 0) :=
      (ProbabilityTheory.tendsto_cdf_atBot (μ := gaussianReal 0 1)).comp
        tendsto_neg_atTop_atBot
    have h2 : Tendsto (fun k : ℝ => 1 - δ + gpPhi (-k) * δ) atTop (𝓝 (1 - δ + 0 * δ)) :=
      tendsto_const_nhds.add (h1.mul_const δ)
    have h3 := (tendsto_const_nhds (x := (1 / 72 : ℝ))).div h2 (by simp; linarith)
    have h4 := h3.const_add (1 / 9 / (1 - δ))
    convert h4 using 2
    field_simp; ring
  have hlow : ∀ a < 1 / 8 / (1 - δ), ∀ᶠ i in l, a < Vf i := by
    intro a ha
    obtain ⟨k, hk⟩ := (hLk.eventually (lt_mem_nhds ha)).exists
    have hφk := gaussianPDFReal_pos 0 1 k one_ne_zero
    have hgap : 0 < 1 / 9 / (1 - δ) + 1 / 72 / (1 - δ + gpPhi (-k) * δ) - a := by linarith
    have e1 : ∀ᶠ i in l, ε i * k < 1 / 2 := by
      have := hlim.mul_const k
      rw [zero_mul] at this
      exact this.eventually (gt_mem_nhds (by norm_num))
    have e2 : ∀ᶠ i in l, ε i < δ * gaussianPDFReal 0 1 k / 18 :=
      hlim.eventually (gt_mem_nhds (by positivity))
    have e3 := hη.eventually (gt_mem_nhds hgap)
    filter_upwards [hε, e1, e2, e3, hnear] with i h1 h2 h3 h4 h5
    obtain ⟨pw, hfw, hVw⟩ := gp_gauss_witness h1 hδ0 hδ1 h2.le h3.le
    have := h5 _ _ _ hfw
    simp only [hVf]
    linarith
  have hV : Tendsto Vf l (𝓝 (1 / 8 / (1 - δ))) :=
    tendsto_order.2 ⟨hlow, fun b hb => Eventually.of_forall fun i => lt_of_le_of_lt (hup i) hb⟩
  refine ⟨hV, ?_⟩
  -- `Π(q⁺) ≥ (1 − δ)V⁺ → Π(q^m)`, and `Π(q^m) − Π(q) = 2(q − q^m)²`
  have h98 : 1 / 9 / (1 - δ) < 1 / 8 / (1 - δ) := div_lt_div_of_pos_right (by norm_num) hd
  have hbig := hlow _ h98
  set g := fun i => (1 / 8 - (1 - δ) * Vf i) / 2 with hg
  have hgt : Tendsto g l (𝓝 0) := by
    have := ((tendsto_const_nhds (x := (1 / 8 : ℝ))).sub (hV.const_mul (1 - δ))).div_const 2
    convert this using 2
    field_simp; ring
  have hsq : ∀ᶠ i in l, (q i - 1 / 4) ^ 2 ≤ g i := by
    filter_upwards [hbig] with i hi
    have hPq2 : (1 - δ) * Vf i ≤ (1 - (q i + q i)) * q i := by
      rcases le_or_gt ((1 - (q i + q i)) * q i) (1 / 9) with h | h
      · have := hmax i
        rw [max_eq_right h] at this
        linarith
      · have := hmax i
        rw [max_eq_left h.le, le_div_iff₀ hd] at this
        linarith
    simp only [hg]
    nlinarith
  have habs : Tendsto (fun i => |q i - 1 / 4|) l (𝓝 0) := by
    have hs : Tendsto (fun i => Real.sqrt (g i)) l (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hgt
      rw [Real.sqrt_zero] at this
      exact this
    refine squeeze_zero' (Eventually.of_forall fun i => abs_nonneg _) ?_ hs
    filter_upwards [hsq] with i hi
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hi
  have h0 : Tendsto (fun i => q i - 1 / 4) l (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).2 habs
  have := h0.add_const (1 / 4)
  simpa using this

/-- **Exercise 6.9 (iii), the vanishing-noise limit of the optimum (Gaussian noise).** If
`(q⁺(ε), p⁺(ε), T(ε))` solves the program of Exercise 6.9 (ii) at noise `ε` and `ε → 0`, then
`V⁺(ε) → Π(q^m)/(1 − δ)` and `q⁺(ε) → q^m = 1/4`, with `q⁺(ε) > q^m` once
`ε ≤ δφ(0)/18` (`exercise_6_9_iii_gauss_gt`): Tirole's claims hold in this family. -/
theorem exercise_6_9_iii_gauss_limit_optimal {ι : Type*} {l : Filter ι} {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (ε q pplus : ι → ℝ) (T : ι → ℕ∞) (hε : ∀ᶠ i in l, 0 < ε i)
    (hlim : Tendsto ε l (𝓝 0))
    (hopt : ∀ᶠ i in l, IsGpOptimal (gpGauss (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i)
      (T i)) :
    Tendsto (fun i => gpV (gpGauss (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i)) l
        (𝓝 (1 / 8 / (1 - δ))) ∧ Tendsto q l (𝓝 (1 / 4)) ∧ ∀ᶠ i in l, 1 / 4 < q i := by
  have hnear : ∀ᶠ i in l, ∀ q' p' T', GpFeasible (gpGauss (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ
      q' p' T' → gpV (gpGauss (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ q' p' T' ≤
        gpV (gpGauss (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i) + 0 := by
    filter_upwards [hopt] with i hi q' p' T' hf
    rw [add_zero]; exact hi.2 _ _ _ hf
  obtain ⟨h1, h2⟩ := exercise_6_9_iii_gauss_limit hδ0 hδ1 ε q pplus (fun _ => 0) T hε hlim
    tendsto_const_nhds hnear
  refine ⟨h1, h2, ?_⟩
  have hφ := gaussianPDFReal_pos 0 1 0 one_ne_zero
  filter_upwards [hε, hopt, hlim.eventually (gt_mem_nhds (by positivity :
    (0 : ℝ) < δ * gaussianPDFReal 0 1 0 / 18))] with i h1 h2 h3
  exact exercise_6_9_iii_gauss_gt h1 hδ0 hδ1 h3.le h2

end TIO.DynamicPriceCompetition
