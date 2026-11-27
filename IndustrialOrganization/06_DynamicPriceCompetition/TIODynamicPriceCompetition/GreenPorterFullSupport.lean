/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIODynamicPriceCompetition.GreenPorterGaussian

/-!
# Green-Porter quantity collusion with full-support noise: the general class, existence of an
optimum (Tirole, Exercise 6.9 (iii), p. 264)

The proofs of `GreenPorterGaussian` use only the following properties of the noise `η`, which
define the class `IsGpNoise ν φ`: `ν` is a probability law with finite mean `0`; its c.d.f.
`F_η` has derivative `φ` everywhere; `φ` is differentiable and positive everywhere. The law of
`θ = 1 + εη` is `gpNoise ν ε`, with c.d.f. `F_η((y − 1)/ε)` and mean `1`. `P(Q) = 1 − Q`,
`c = 0`, so `q^m = 1/4` and `q^c = 1/3`.

**Claims (a) and (b) in the class.** For `ε ≤ δφ(0)/18` every optimum of the program of
Exercise 6.9 (ii) has `q⁺ > q^m` (`exercise_6_9_iii_fullsupport_gt`). As `ε → 0`, every
near-optimal sequence has `V⁺ → Π(q^m)/(1 − δ)` and `q⁺ → q^m`
(`exercise_6_9_iii_fullsupport_limit`, `_limit_optimal`). The building blocks are the
constraint (`gp_noise_feasible`, `gp_noise_foc`), the intermediate value theorem at `q^m`
(`gp_noise_ivt`, `gp_noise_qm_point`, `gp_noise_witness`), the bound
`V⁺ ≤ max(Π, Π(q^c))/(1 − δ)` (`gp_noise_vplus_le`) and the feasible locus (`gp_noise_locus`).

**Existence.** With the extra tail condition `zφ(z) → 0` as `z → ∞`, an optimum exists
(`exercise_6_9_iii_fullsupport_exists`, with `_exists_gt`). Every collusive feasible point is a
point `(s, z)` of the locus, `s = δ(1 − δ^T)`, `u(s, z) > 3` (`gpU`), with
`V⁺ = Π(q^c)/(1 − δ) + W(s, z)` (`gpW`, `gp_noise_on_locus`, `gp_noise_locus_point`). The set
of values of `s` is compact. The tail condition confines `u > 3` to a compact range of
triggers, so the continuous `W` attains its maximum.

**Instances.** The standard normal is in the class (`gp_gauss_isGpNoise`) and satisfies the tail
condition (`gp_gauss_tail`), so the Gaussian program has an optimum and every optimum has
`q⁺ > q^m` (`exercise_6_9_iii_gauss_exists`); `gpGauss_eq` identifies the two constructions.
Uniform noise is not in the class (`gp_unif_not_fullsupport`): its c.d.f. vanishes at the
bottom of the support, where its density jumps from `0` to `1/(2ε)`.
-/

namespace TIO.DynamicPriceCompetition

open MeasureTheory Set Filter Topology ProbabilityTheory

/-- The class of full-support noises `η` used for Exercise 6.9 (iii): a probability law `ν` on
`ℝ` with finite mean `0`, whose c.d.f. has derivative `φ` everywhere (a density), with `φ`
differentiable and positive everywhere. -/
structure IsGpNoise (ν : Measure ℝ) (φ : ℝ → ℝ) : Prop where
  /-- `ν` is a probability law. -/
  prob : IsProbabilityMeasure ν
  /-- `η` is integrable. -/
  integrable : Integrable (fun x : ℝ => x) ν
  /-- `E[η] = 0`. -/
  mean : ∫ x, x ∂ν = 0
  /-- The c.d.f. has derivative `φ` everywhere. -/
  deriv : ∀ z, HasDerivAt (cdf ν) (φ z) z
  /-- The density is differentiable. -/
  diff : Differentiable ℝ φ
  /-- The density is positive everywhere (full support). -/
  pos : ∀ z, 0 < φ z

/-- The law of `θ = 1 + εη`, `η ∼ ν`. -/
noncomputable def gpNoise (ν : Measure ℝ) (ε : ℝ) : Measure ℝ :=
  ν.map (fun η => 1 + ε * η)

/-- `θ = 1 + εη` is a probability law. -/
theorem gpNoise_isProb {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ) (ε : ℝ) :
    IsProbabilityMeasure (gpNoise ν ε) := by
  have := hν.prob
  unfold gpNoise; infer_instance

/-- The c.d.f. of `θ = 1 + εη`: `F_ε(y) = F_η((y − 1)/ε)`. -/
theorem gpNoise_cdf {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ) {ε : ℝ} (hε : 0 < ε)
    (y : ℝ) : cdf (gpNoise ν ε) y = cdf ν ((y - 1) / ε) := by
  have := gpNoise_isProb hν ε
  have := hν.prob
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def, gpNoise,
    Measure.map_apply (by fun_prop) measurableSet_Iic]
  congr 2
  ext x
  simp only [mem_preimage, mem_Iic]
  rw [le_div_iff₀ hε]
  constructor <;> intro h <;> linarith

/-- `θ` is integrable. -/
theorem gpNoise_integrable {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ) (ε : ℝ) :
    Integrable (fun θ : ℝ => θ) (gpNoise ν ε) := by
  have := hν.prob
  rw [gpNoise, integrable_map_measure (by fun_prop) (by fun_prop)]
  exact (integrable_const 1).add (hν.integrable.const_mul ε)

/-- `E[θ] = 1`. -/
theorem gpNoise_mean {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ) (ε : ℝ) :
    ∫ θ, θ ∂(gpNoise ν ε) = 1 := by
  have := hν.prob
  rw [gpNoise, integral_map (by fun_prop) (by fun_prop),
    integral_add (integrable_const 1) (hν.integrable.const_mul ε), integral_const_mul,
    hν.mean]
  simp

/-- Profits under full-support noise, `P(Q) = 1 − Q`, `c = 0`: `Πⁱ(qᵢ, qⱼ) = (1 − qᵢ − qⱼ)qᵢ`. -/
theorem gpNoise_profit {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    (ε qi qj : ℝ) :
    spQProfit (gpNoise ν ε) (fun Q => 1 - Q) 0 qi qj = (1 - (qi + qj)) * qi := by
  have := gpNoise_isProb hν ε
  rw [spQProfit_eq _ (gpNoise_integrable hν ε), gpNoise_mean hν ε]
  ring

/-- `Π(q) = (1 − 2q)q` under full-support noise. -/
theorem gpNoise_sym {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    (ε q : ℝ) :
    spQSym (gpNoise ν ε) (fun Q => 1 - Q) 0 q = (1 - (q + q)) * q :=
  gpNoise_profit hν ε q q

/-- The war probability under full-support noise: `α(qᵢ, qⱼ) = Φ((p⁺/(1 − qᵢ − qⱼ) − 1)/ε)`. -/
theorem gpNoise_war {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    {ε : ℝ} (hε : 0 < ε) (pplus qi qj : ℝ) :
    spQWar (gpNoise ν ε) (fun Q => 1 - Q) pplus qi qj =
      cdf ν ((pplus / (1 - (qi + qj)) - 1) / ε) := by
  unfold spQWar
  rw [gpNoise_cdf hν hε]

/-- The marginal war probability under full-support noise (`2q < 1`):
`∂α/∂qᵢ(q, q) = φ(z) · (p⁺/(1 − 2q)²)/ε`, `z = (p⁺/(1 − 2q) − 1)/ε`. -/
theorem gpNoise_dwar {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    {ε : ℝ} (hε : 0 < ε) (pplus q : ℝ) (hq : q + q < 1) :
    HasDerivAt (fun x => spQWar (gpNoise ν ε) (fun Q => 1 - Q) pplus x q)
      (φ ((pplus / (1 - (q + q)) - 1) / ε) *
        (pplus / (1 - (q + q)) ^ 2 / ε)) q := by
  simp only [gpNoise_war hν hε]
  have h := ((gp_ratio_deriv pplus q hq).sub_const 1).div_const ε
  exact (hν.deriv _).comp q h

/-- The own marginal profit `1 − 3q` under full-support noise. -/
theorem gpNoise_dprof {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    (ε q : ℝ) :
    HasDerivAt (fun x => spQProfit (gpNoise ν ε) (fun Q => 1 - Q) 0 x q) (1 - 3 * q) q := by
  have h : (fun x => spQProfit (gpNoise ν ε) (fun Q => 1 - Q) 0 x q) =
      fun x => (1 - (x + q)) * x := funext fun x => gpNoise_profit hν ε x q
  rw [h]
  have h1 : HasDerivAt (fun x : ℝ => 1 - (x + q)) (-1) q := by
    simpa using ((hasDerivAt_id q).add_const q).const_sub 1
  convert h1.mul (hasDerivAt_id' q) using 1
  ring

/-- **The incentive constraint under full-support noise, sufficiency.** For `1/6 < q < 1/3`, a
trigger ratio `y` (`p⁺ = y(1 − 2q)`, standardised trigger `z = (y − 1)/ε`), `T`, and
`s = δ(1 − δ^T)`, `D = 1 − δ + Φ(z)s`: if `3εD(1 − 2q) = 2sφ(z)y(q − 1/6)` then
`(q, p⁺, T)` is feasible for the program of Exercise 6.9 (ii). -/
theorem gp_noise_feasible {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    {ε δ q y : ℝ} {T : ℕ∞} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hq6 : 1 / 6 < q) (hq3 : q < 1 / 3)
    (hfoc : 3 * ε * (1 - δ + cdf ν ((y - 1) / ε) * (δ * (1 - spPow δ T))) * (1 - (q + q)) =
      2 * (δ * (1 - spPow δ T)) * φ ((y - 1) / ε) * y * (q - 1 / 6)) :
    GpFeasible (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ q (y * (1 - (q + q))) T := by
  have hden : 0 < 1 - (q + q) := by linarith
  have hy : y * (1 - (q + q)) / (1 - (q + q)) = y := by
    rw [mul_div_assoc, div_self hden.ne', mul_one]
  have hW := gpNoise_dwar hν hε (y * (1 - (q + q))) q (by linarith)
  rw [hy] at hW
  refine ⟨1 - 3 * q, _, gpNoise_dprof hν ε q, hW, ?_⟩
  rw [gpNoise_sym hν, gpNoise_sym hν, gpNoise_war hν hε, hy,
    show (1 - (1 / 3 + 1 / 3)) * (1 / 3 : ℝ) = 1 / 9 by norm_num]
  set Φz := cdf ν ((y - 1) / ε)
  set φz := φ ((y - 1) / ε)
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

/-- **The incentive constraint under full-support noise, necessity.** If `(q, p⁺, T)` is feasible
and `1/6 < q < 1/3`, then with `y = p⁺/(1 − 2q)`, `z = (y − 1)/ε`:
`3εD(1 − 2q) = 2sφ(z)y(q − 1/6)`. -/
theorem gp_noise_foc {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    {ε δ q pplus : ℝ} {T : ℕ∞} (hε : 0 < ε) (hq6 : 1 / 6 < q)
    (hq3 : q < 1 / 3) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hf : GpFeasible (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T) :
    3 * ε * (1 - δ + cdf ν ((pplus / (1 - (q + q)) - 1) / ε) * (δ * (1 - spPow δ T))) *
        (1 - (q + q)) =
      2 * (δ * (1 - spPow δ T)) * φ ((pplus / (1 - (q + q)) - 1) / ε) *
        (pplus / (1 - (q + q))) * (q - 1 / 6) := by
  obtain ⟨dProf, dWar, hP, hW, hfoc⟩ := hf
  have hden : 0 < 1 - (q + q) := by linarith
  have hdp : dProf = 1 - 3 * q := hP.unique (gpNoise_dprof hν ε q)
  have hdw := hW.unique (gpNoise_dwar hν hε pplus q (by linarith))
  rw [hdp, hdw, gpNoise_sym hν, gpNoise_sym hν, gpNoise_war hν hε,
    show (1 - (1 / 3 + 1 / 3)) * (1 / 3 : ℝ) = 1 / 9 by norm_num] at hfoc
  set Φz := cdf ν ((pplus / (1 - (q + q)) - 1) / ε)
  set φz := φ ((pplus / (1 - (q + q)) - 1) / ε)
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

/-- **The incentive constraint at `q^m = 1/4`, existence by the intermediate value theorem.**
With `s = δ(1 − δ^T)`, `D(w) = 1 − δ + Φ(w)s`, the constraint at `q^m` reads
`sφ(w)(1 + εw) = 9εD(w)`. If at some `z ≥ −1/ε` the left side is at least the right side, a
solution `w ∈ [−1/ε, z]` exists (at `w = −1/ε` the trigger price is `0` and the left side
vanishes). -/
theorem gp_noise_ivt {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    {ε δ z : ℝ} {T : ℕ∞} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hz : -1 / ε ≤ z)
    (hpos : 9 * ε * (1 - δ + cdf ν z * (δ * (1 - spPow δ T))) ≤
      δ * (1 - spPow δ T) * φ z * (1 + ε * z)) :
    ∃ w ∈ Icc (-1 / ε) z, δ * (1 - spPow δ T) * φ w * (1 + ε * w) =
      9 * ε * (1 - δ + cdf ν w * (δ * (1 - spPow δ T))) := by
  set s := δ * (1 - spPow δ T)
  set H : ℝ → ℝ := fun w => s * φ w * (1 + ε * w) -
    9 * ε * (1 - δ + cdf ν w * s) with hH
  have hc : Continuous H := by
    have h1 : Continuous (fun x => cdf ν x) :=
      continuous_iff_continuousAt.2 fun x => (hν.deriv x).continuousAt
    have h2 : Continuous φ := hν.diff.continuous
    rw [hH]; fun_prop
  have hlo : H (-1 / ε) ≤ 0 := by
    have hΦ0 : 0 ≤ cdf ν (-1 / ε) := cdf_nonneg _ _
    have hΦ1 : cdf ν (-1 / ε) ≤ 1 := cdf_le_one _ _
    obtain ⟨hD0, -⟩ := gp_den_bounds hδ0 hδ1 hΦ0 hΦ1 T
    have e : 1 + ε * (-1 / ε) = 0 := by field_simp; ring
    simp only [hH, e, mul_zero, zero_sub]
    have : 0 ≤ 9 * ε * (1 - δ + cdf ν (-1 / ε) * s) := by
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
theorem gp_noise_qm_point {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    {ε δ w : ℝ} {T : ℕ∞} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hw : δ * (1 - spPow δ T) * φ w * (1 + ε * w) =
      9 * ε * (1 - δ + cdf ν w * (δ * (1 - spPow δ T)))) :
    GpFeasible (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ (1 / 4)
        ((1 + ε * w) * (1 - (1 / 4 + 1 / 4))) T ∧
      gpV (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ (1 / 4) ((1 + ε * w) * (1 - (1 / 4 + 1 / 4))) T
        = 1 / 9 / (1 - δ) + 1 / 72 / (1 - δ + cdf ν w * (δ * (1 - spPow δ T))) := by
  have hz : (1 + ε * w - 1) / ε = w := by field_simp; ring
  constructor
  · apply gp_noise_feasible hν hε hδ0 hδ1 (by norm_num) (by norm_num)
    rw [hz]
    linear_combination (-1 / 6) * hw
  · rw [gpV_eq _ _ _ _ _ _ hδ0 hδ1, gpValue, gpNoise_sym hν, gpNoise_sym hν, gpNoise_war hν hε]
    have hy : (1 + ε * w) * (1 - (1 / 4 + 1 / 4)) / (1 - (1 / 4 + 1 / 4)) = 1 + ε * w := by
      field_simp
    rw [hy, hz]
    norm_num

/-- **A feasible monopoly-output point with few wars.** For `εk ≤ 1/2` and
`ε ≤ δφ(k)/18`, there is a trigger price `p⁺` such that `(q^m, p⁺, ∞)` is feasible and
`V⁺ ≥ Π(q^c)/(1 − δ) + (1/72)/(1 − δ + Φ(−k)δ)`: the war probability on path is at most
`Φ(−k)`. -/
theorem gp_noise_witness {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    {ε δ k : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hεk : ε * k ≤ 1 / 2) (hsmall : ε ≤ δ * φ (-k) / 18) :
    ∃ pplus, GpFeasible (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ (1 / 4) pplus ⊤ ∧
      1 / 9 / (1 - δ) + 1 / 72 / (1 - δ + cdf ν (-k) * δ) ≤
        gpV (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ (1 / 4) pplus ⊤ := by
  have hs : δ * (1 - spPow δ ⊤) = δ := by simp
  have hφ := hν.pos (-k)
  have hΦ0 : 0 ≤ cdf ν (-k) := cdf_nonneg _ _
  have hΦ1 : cdf ν (-k) ≤ 1 := cdf_le_one _ _
  have hzk : -1 / ε ≤ -k := by
    rw [div_le_iff₀ hε]; nlinarith
  obtain ⟨w, hw, hw0⟩ := gp_noise_ivt hν (T := ⊤) hε hδ0.le hδ1 hzk (by
    rw [hs]
    have h1 : 1 - δ + cdf ν (-k) * δ ≤ 1 := by nlinarith
    have h2 : δ * φ (-k) * (1 / 2) ≤
        δ * φ (-k) * (1 + ε * -k) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith)
  obtain ⟨hf, hV⟩ := gp_noise_qm_point hν hε hδ0.le hδ1 hw0
  refine ⟨_, hf, ?_⟩
  rw [hV, hs]
  have hΦw : cdf ν w ≤ cdf ν (-k) := monotone_cdf ν hw.2
  have hΦw0 : 0 ≤ cdf ν w := cdf_nonneg _ _
  have hd : 0 < 1 - δ + cdf ν w * δ := by nlinarith
  have : 1 / 72 / (1 - δ + cdf ν (-k) * δ) ≤ 1 / 72 / (1 - δ + cdf ν w * δ) :=
    div_le_div_of_nonneg_left (by norm_num) hd (by nlinarith)
  linarith

/-- `V⁺ ≤ max(Π(q⁺), Π(q^c))/(1 − δ)` for every `(q⁺, p⁺, T)` under full-support noise. -/
theorem gp_noise_vplus_le {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    {ε δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (q pplus : ℝ)
    (T : ℕ∞) : gpV (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T ≤
      max ((1 - (q + q)) * q) (1 / 9) / (1 - δ) := by
  rw [gpV_eq _ _ _ _ _ _ hδ0 hδ1, gpValue, gpNoise_sym hν, gpNoise_sym hν,
    show (1 - (1 / 3 + 1 / 3)) * (1 / 3 : ℝ) = 1 / 9 by norm_num]
  have hα0 := cdf_nonneg (gpNoise ν ε) (pplus / (1 - (q + q)))
  have hα1 := cdf_le_one (gpNoise ν ε) (pplus / (1 - (q + q)))
  obtain ⟨hD0, -⟩ := gp_den_bounds hδ0 hδ1 hα0 hα1 T
  unfold spQWar
  set D := 1 - δ + cdf (gpNoise ν ε) (pplus / (1 - (q + q))) * (δ * (1 - spPow δ T))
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
theorem gp_noise_locus {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    {ε δ z : ℝ} {T : ℕ∞} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hspos : 0 < δ * (1 - spPow δ T))
    (h9 : δ * (1 - spPow δ T) * φ z * (1 + ε * z) =
      9 * ε * (1 - δ + cdf ν z * (δ * (1 - spPow δ T)))) :
    ∃ q' p', GpFeasible (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ q' p' T ∧
      gpValue δ (1 / 9) (1 / 8) (cdf ν z) (δ * (1 - spPow δ T)) <
        gpV (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ q' p' T := by
  set s := δ * (1 - spPow δ T) with hs
  have hφz := hν.pos z
  set D : ℝ → ℝ := fun w => 1 - δ + cdf ν w * s with hDdef
  have hDp : ∀ w, 0 < D w := by
    intro w
    have h0 : 0 ≤ cdf ν w := cdf_nonneg _ _
    simp only [hDdef]; linarith [mul_nonneg h0 hspos.le]
  set v : ℝ → ℝ := fun w => s * φ w * (1 + ε * w) / (ε * D w) with hvdef
  have hvz : v z = 9 := by
    simp only [hvdef]
    rw [h9, div_eq_iff (mul_pos hε (hDp z)).ne']
    simp only [hDdef]; ring
  set Qf : ℝ → ℝ := fun w => (9 + v w) / (6 * (3 + v w)) with hQdef
  have hQz : Qf z = 1 / 4 := by simp only [hQdef]; rw [hvz]; norm_num
  have hφd : Differentiable ℝ φ := hν.diff
  have hΦd : Differentiable ℝ (fun x => cdf ν x) := fun x => (hν.deriv x).differentiableAt
  have hvd : DifferentiableAt ℝ v z := by
    have hn : DifferentiableAt ℝ (fun w => s * φ w * (1 + ε * w)) z := by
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
  have hloc := exercise_6_9_iii_local_left (b := 1 / 9) (δ := δ) hPi (hν.deriv z)
    hφz hspos hgain (hDp z)
  have hv3 : ∀ᶠ w in 𝓝[<] z, 3 < v w :=
    nhdsWithin_le_nhds (hvd.continuousAt.eventually (lt_mem_nhds (by rw [hvz]; norm_num)))
  obtain ⟨w, hlt, hv3w⟩ := (hloc.and hv3).exists
  have hVd : v w * (ε * D w) = s * φ w * (1 + ε * w) := by
    simp only [hvdef]
    exact div_mul_cancel₀ _ (mul_pos hε (hDp w)).ne'
  have hqw' : Qf w = (9 + v w) / (6 * (3 + v w)) := rfl
  have hDw : D w = 1 - δ + cdf ν w * s := rfl
  rw [hQz] at hlt
  clear_value Qf v D
  set V := v w
  set qw := Qf w
  have h3V : 0 < 3 + V := by linarith
  have hq6w : 1 / 6 < qw := by rw [hqw', lt_div_iff₀ (by positivity)]; linarith
  have hq3w : qw < 1 / 3 := by rw [hqw', div_lt_iff₀ (by positivity)]; linarith
  have hzw : (1 + ε * w - 1) / ε = w := by field_simp; ring
  refine ⟨qw, (1 + ε * w) * (1 - (qw + qw)), ?_, ?_⟩
  · apply gp_noise_feasible hν hε hδ0 hδ1 hq6w hq3w
    rw [hzw, ← hs, ← hDw]
    have e : 2 * s * φ w * (1 + ε * w) * (qw - 1 / 6) =
        2 * (V * (ε * D w)) * (qw - 1 / 6) := by rw [hVd]; ring
    rw [e, hqw']
    have hV3 : (3 + V) ≠ 0 := h3V.ne'
    field_simp
    ring
  · have hden' : 0 < 1 - (qw + qw) := by linarith
    have hyw : (1 + ε * w) * (1 - (qw + qw)) / (1 - (qw + qw)) = 1 + ε * w := by
      rw [mul_div_assoc, div_self hden'.ne', mul_one]
    rw [gpV_eq _ _ _ _ _ _ hδ0 hδ1, gpNoise_sym hν, gpNoise_sym hν, gpNoise_war hν hε, hyw, hzw,
      ← hs,
      show (1 - (1 / 3 + 1 / 3)) * (1 / 3 : ℝ) = 1 / 9 by norm_num]
    convert hlt using 2
    norm_num

/-- **Exercise 6.9 (iii), "`q⁺ > q^m`" (Tirole, p. 264), holds under full-support noise.** With
`θ = 1 + εη`, `η ∼ ν` (`IsGpNoise`), `P(Q) = 1 − Q`, `c = 0` (`q^m = 1/4`), `0 < δ < 1` and
`ε ≤ δφ(0)/18`, every solution `(q⁺, p⁺, T)` of the program of Exercise 6.9 (ii) has
`q⁺ > q^m`. Proof: an optimum beats Cournot (`gp_noise_witness hν`), so `1/6 < q⁺ < 1/3`.
Below `q^m` the required marginal war probability is larger, and the
intermediate-value theorem gives a feasible `(q^m, p', T)` with fewer wars and higher `V⁺`.
At `q^m` the feasible locus parametrised by the standardised trigger `w`,
`q(w) = (9 + v(w))/(6(3 + v(w)))` with `v = sφ(w)(1 + εw)/(εD(w))`, has `Π(q(w))` flat at
`q^m` while the war probability `Φ(w)` has slope `φ > 0`, so lowering `w` slightly is a strict
improvement (`exercise_6_9_iii_local_left`). The existence of an optimum is not claimed. -/
theorem exercise_6_9_iii_fullsupport_gt {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    {ε δ q pplus : ℝ} {T : ℕ∞} (hε : 0 < ε) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hsmall : ε ≤ δ * φ 0 / 18)
    (hopt : IsGpOptimal (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T) : 1 / 4 < q := by
  obtain ⟨hf, hbest⟩ := hopt
  have h19 : (1 - (1 / 3 + 1 / 3)) * (1 / 3 : ℝ) = 1 / 9 := by norm_num
  -- an optimum beats the Cournot value
  obtain ⟨pw, hfw, hVw⟩ := gp_noise_witness hν (k := 0) hε hδ0 hδ1 (by simp) (by rwa [neg_zero])
  have hL : 1 / 9 / (1 - δ) < 1 / 9 / (1 - δ) + 1 / 72 / (1 - δ + cdf ν (-0) * δ) := by
    have h0 : 0 ≤ cdf ν (-0) := cdf_nonneg _ _
    have : 0 < 1 - δ + cdf ν (-0) * δ := by linarith [mul_nonneg h0 hδ0.le]
    linarith [div_pos (by norm_num : (0 : ℝ) < 1 / 72) this]
  have hV : 1 / 9 / (1 - δ) < gpV (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T :=
    lt_of_lt_of_le hL (hVw.trans (hbest _ _ _ hfw))
  have hmax := gp_noise_vplus_le hν (ε := ε) hδ0.le hδ1 q pplus T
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
  have hfoc := gp_noise_foc hν hε hq6 hq3 hδ0.le hδ1 hf
  have hden : 0 < 1 - (q + q) := by linarith
  set y := pplus / (1 - (q + q)) with hy
  set z := (y - 1) / ε with hz
  set s := δ * (1 - spPow δ T) with hs
  have hs0 : 0 ≤ s := mul_nonneg hδ0.le (by linarith [spPow_le_one hδ0.le hδ1.le T])
  have hφz := hν.pos z
  have hΦz0 : 0 ≤ cdf ν z := cdf_nonneg _ _
  have hΦz1 : cdf ν z ≤ 1 := cdf_le_one _ _
  obtain ⟨hDz, -⟩ := gp_den_bounds hδ0.le hδ1 hΦz0 hΦz1 T
  rw [← hs] at hDz
  have hDpos : 0 < 1 - δ + cdf ν z * s := by linarith
  have hwar : spQWar (gpNoise ν ε) (fun Q => 1 - Q) pplus q q = cdf ν z := gpNoise_war hν hε _ _ _
  have hVopt : gpV (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T =
      gpValue δ (1 / 9) ((1 - (q + q)) * q) (cdf ν z) s := by
    rw [gpV_eq _ _ _ _ _ _ hδ0.le hδ1, gpNoise_sym hν, gpNoise_sym hν, h19, hwar]
  have h1εz : 1 + ε * z = y := by rw [hz]; field_simp; ring
  rcases lt_trichotomy q (1 / 4) with hlt | heq | hgt
  · -- below `q^m`: move to `q^m` with no more wars
    exfalso
    have hrhs : 0 < 2 * s * φ z * y * (q - 1 / 6) := by
      rw [← hfoc]; positivity
    have hsφy : 0 < s * φ z * y := by
      have e : 2 * s * φ z * y * (q - 1 / 6) =
          (s * φ z * y) * (2 * (q - 1 / 6)) := by ring
      rw [e] at hrhs
      exact (pos_iff_pos_of_mul_pos hrhs).2 (by linarith)
    have hypos : 0 < y := by
      by_contra h
      have : s * φ z * y ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs0 hφz.le) (not_lt.1 h)
      linarith
    have hzlo : -1 / ε ≤ z := by
      rw [hz]; exact div_le_div_of_nonneg_right (by linarith) hε.le
    have hneed : 9 * ε * (1 - δ + cdf ν z * s) ≤ s * φ z * (1 + ε * z) := by
      rw [h1εz]
      have hk : 0 < q - 1 / 6 := by linarith
      have h1 : 9 * ε * (1 - δ + cdf ν z * s) * (2 * (q - 1 / 6)) ≤
          3 * ε * (1 - δ + cdf ν z * s) * (1 - (q + q)) := by
        have : 0 ≤ ε * (1 - δ + cdf ν z * s) := by positivity
        nlinarith
      have h2 : 3 * ε * (1 - δ + cdf ν z * s) * (1 - (q + q)) =
          (s * φ z * y) * (2 * (q - 1 / 6)) := by rw [hfoc]; ring
      rw [h2] at h1
      exact le_of_mul_le_mul_right h1 (by linarith)
    obtain ⟨w, hw, hw0⟩ := gp_noise_ivt hν hε hδ0.le hδ1 hzlo hneed
    obtain ⟨hf', hV'⟩ := gp_noise_qm_point hν hε hδ0.le hδ1 hw0
    have hle := hbest _ _ _ hf'
    rw [hV', hVopt, gpValue, ← hs] at hle
    have hΦw : cdf ν w ≤ cdf ν z := monotone_cdf ν hw.2
    have hΦw0 : 0 ≤ cdf ν w := cdf_nonneg _ _
    have hDw : 0 < 1 - δ + cdf ν w * s := by linarith [mul_nonneg hΦw0 hs0]
    have hDle : 1 - δ + cdf ν w * s ≤ 1 - δ + cdf ν z * s := by
      linarith [mul_le_mul_of_nonneg_right hΦw hs0]
    have hgap : (1 - (q + q)) * q - 1 / 9 < 1 / 72 := by
      have h1 := sq_pos_of_pos (sub_pos.2 hlt)
      have h2 : (1 / 8 : ℝ) - (1 - (q + q)) * q = 2 * (1 / 4 - q) ^ 2 := by ring
      linarith
    have k1 : ((1 - (q + q)) * q - 1 / 9) / (1 - δ + cdf ν z * s) <
        1 / 72 / (1 - δ + cdf ν z * s) := div_lt_div_of_pos_right hgap hDpos
    have k2 : 1 / 72 / (1 - δ + cdf ν z * s) ≤ 1 / 72 / (1 - δ + cdf ν w * s) :=
      div_le_div_of_nonneg_left (by norm_num) hDw hDle
    linarith
  · -- at `q^m`: move along the feasible locus in the trigger
    exfalso
    have h9 : s * φ z * (1 + ε * z) = 9 * ε * (1 - δ + cdf ν z * s) := by
      rw [h1εz]; rw [heq] at hfoc; linear_combination (-6) * hfoc
    have hspos : 0 < s := by
      rcases hs0.lt_or_eq with h | h
      · exact h
      · exfalso
        have hp : 0 < 9 * ε * (1 - δ + cdf ν z * s) := mul_pos (mul_pos (by norm_num) hε) hDpos
        rw [← h9, ← h] at hp
        simp at hp
    obtain ⟨q', p', hf', hlt⟩ := gp_noise_locus hν hε hδ0.le hδ1 (hs ▸ hspos) (hs ▸ h9)
    have hle := hbest _ _ _ hf'
    rw [hVopt, heq] at hle
    rw [← hs] at hlt
    norm_num at hle hlt
    linarith
  · exact hgt

/-- **Exercise 6.9 (iii), "`q⁺ → q^m` as the noise vanishes" (Tirole, p. 264), holds under
full-support noise.** Let `ε → 0` along any filter, and let `(q⁺, p⁺, T)` come within `η → 0` of
the supremum of the program of Exercise 6.9 (ii) at noise `ε` (every feasible point gives at
most `V⁺ + η`). Then `V⁺ → Π(q^m)/(1 − δ) = 1/(8(1 − δ))` (full monopoly profit, no wars in
the limit) and `q⁺ → q^m = 1/4`. The trigger can sit far in the lower tail
(`Φ(z) ≤ Φ(−k)` for any fixed `k` once `ε` is small, `gp_noise_witness hν`), where the density,
unlike the uniform density, is small. -/
theorem exercise_6_9_iii_fullsupport_limit {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    {ι : Type*} {l : Filter ι} {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (ε q pplus η : ι → ℝ) (T : ι → ℕ∞) (hε : ∀ᶠ i in l, 0 < ε i)
    (hlim : Tendsto ε l (𝓝 0)) (hη : Tendsto η l (𝓝 0))
    (hnear : ∀ᶠ i in l, ∀ q' p' T',
      GpFeasible (gpNoise ν (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ q' p' T' →
      gpV (gpNoise ν (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ q' p' T' ≤
        gpV (gpNoise ν (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i) + η i) :
    Tendsto (fun i => gpV (gpNoise ν (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i)) l
        (𝓝 (1 / 8 / (1 - δ))) ∧ Tendsto q l (𝓝 (1 / 4)) := by
  set Vf := fun i => gpV (gpNoise ν (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i)
    with hVf
  have hd : 0 < 1 - δ := by linarith
  have hmax : ∀ i, Vf i ≤ max ((1 - (q i + q i)) * q i) (1 / 9) / (1 - δ) := fun i =>
    gp_noise_vplus_le hν hδ0.le hδ1 (q i) (pplus i) (T i)
  have hup : ∀ i, Vf i ≤ 1 / 8 / (1 - δ) := by
    intro i
    have h1 : max ((1 - (q i + q i)) * q i) (1 / 9) ≤ 1 / 8 :=
      max_le (by nlinarith [sq_nonneg (q i - 1 / 4)]) (by norm_num)
    exact (hmax i).trans (div_le_div_of_nonneg_right h1 hd.le)
  have hLk : Tendsto (fun k : ℝ => 1 / 9 / (1 - δ) + 1 / 72 / (1 - δ + cdf ν (-k) * δ)) atTop
      (𝓝 (1 / 8 / (1 - δ))) := by
    have h1 : Tendsto (fun k : ℝ => cdf ν (-k)) atTop (𝓝 0) :=
      (ProbabilityTheory.tendsto_cdf_atBot (μ := ν)).comp
        tendsto_neg_atTop_atBot
    have h2 : Tendsto (fun k : ℝ => 1 - δ + cdf ν (-k) * δ) atTop (𝓝 (1 - δ + 0 * δ)) :=
      tendsto_const_nhds.add (h1.mul_const δ)
    have h3 := (tendsto_const_nhds (x := (1 / 72 : ℝ))).div h2 (by simp; linarith)
    have h4 := h3.const_add (1 / 9 / (1 - δ))
    convert h4 using 2
    field_simp; ring
  have hlow : ∀ a < 1 / 8 / (1 - δ), ∀ᶠ i in l, a < Vf i := by
    intro a ha
    obtain ⟨k, hk⟩ := (hLk.eventually (lt_mem_nhds ha)).exists
    have hφk := hν.pos (-k)
    have hgap : 0 < 1 / 9 / (1 - δ) + 1 / 72 / (1 - δ + cdf ν (-k) * δ) - a := by linarith
    have e1 : ∀ᶠ i in l, ε i * k < 1 / 2 := by
      have := hlim.mul_const k
      rw [zero_mul] at this
      exact this.eventually (gt_mem_nhds (by norm_num))
    have e2 : ∀ᶠ i in l, ε i < δ * φ (-k) / 18 :=
      hlim.eventually (gt_mem_nhds (by positivity))
    have e3 := hη.eventually (gt_mem_nhds hgap)
    filter_upwards [hε, e1, e2, e3, hnear] with i h1 h2 h3 h4 h5
    obtain ⟨pw, hfw, hVw⟩ := gp_noise_witness hν h1 hδ0 hδ1 h2.le h3.le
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

/-- **Exercise 6.9 (iii), the vanishing-noise limit of the optimum (full-support noise).** If
`(q⁺(ε), p⁺(ε), T(ε))` solves the program of Exercise 6.9 (ii) at noise `ε` and `ε → 0`, then
`V⁺(ε) → Π(q^m)/(1 − δ)` and `q⁺(ε) → q^m = 1/4`, with `q⁺(ε) > q^m` once
`ε ≤ δφ(0)/18` (`exercise_6_9_iii_fullsupport_gt hν`): Tirole's claims hold in this family. -/
theorem exercise_6_9_iii_fullsupport_limit_optimal {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    {ι : Type*} {l : Filter ι} {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (ε q pplus : ι → ℝ) (T : ι → ℕ∞) (hε : ∀ᶠ i in l, 0 < ε i)
    (hlim : Tendsto ε l (𝓝 0))
    (hopt : ∀ᶠ i in l, IsGpOptimal (gpNoise ν (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i)
      (T i)) :
    Tendsto (fun i => gpV (gpNoise ν (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i)) l
        (𝓝 (1 / 8 / (1 - δ))) ∧ Tendsto q l (𝓝 (1 / 4)) ∧ ∀ᶠ i in l, 1 / 4 < q i := by
  have hnear : ∀ᶠ i in l, ∀ q' p' T', GpFeasible (gpNoise ν (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ
      q' p' T' → gpV (gpNoise ν (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ q' p' T' ≤
        gpV (gpNoise ν (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i) + 0 := by
    filter_upwards [hopt] with i hi q' p' T' hf
    rw [add_zero]; exact hi.2 _ _ _ hf
  obtain ⟨h1, h2⟩ := exercise_6_9_iii_fullsupport_limit hν hδ0 hδ1 ε q pplus (fun _ => 0) T hε hlim
    tendsto_const_nhds hnear
  refine ⟨h1, h2, ?_⟩
  have hφ := hν.pos 0
  filter_upwards [hε, hopt, hlim.eventually (gt_mem_nhds (by positivity :
    (0 : ℝ) < δ * φ 0 / 18))] with i h1 h2 h3
  exact exercise_6_9_iii_fullsupport_gt hν h1 hδ0 hδ1 h3.le h2

/-! ### Existence of an optimum -/

/-- The required-hazard index of a trigger `z` given `s = δ(1 − δ^T)`:
`u(s, z) = sφ(z)(1 + εz)/(εD)`, `D = 1 − δ + F_η(z)s`. A feasible collusive output is
`q = (9 + u)/(6(3 + u))`. -/
noncomputable def gpU (ν : Measure ℝ) (φ : ℝ → ℝ) (ε δ s z : ℝ) : ℝ :=
  s * φ z * (1 + ε * z) / (ε * (1 - δ + cdf ν z * s))

/-- The collusive gain over Cournot along the feasible locus:
`W(s, z) = (u − 3)/(3(3 + u)²D)`, so `V⁺ = Π(q^c)/(1 − δ) + W`. -/
noncomputable def gpW (ν : Measure ℝ) (φ : ℝ → ℝ) (ε δ s z : ℝ) : ℝ :=
  (gpU ν φ ε δ s z - 3) / (3 * (3 + gpU ν φ ε δ s z) ^ 2 * (1 - δ + cdf ν z * s))

/-- **Every collusive feasible point lies on the locus.** If `(q, p⁺, T)` is feasible and
`1/6 < q < 1/3`, then with `s = δ(1 − δ^T)` and `z = (p⁺/(1 − 2q) − 1)/ε`: `u(s, z) > 3`,
`z > −1/ε` and `V⁺ = Π(q^c)/(1 − δ) + W(s, z)`. -/
theorem gp_noise_on_locus {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    {ε δ q pplus : ℝ} {T : ℕ∞} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hq6 : 1 / 6 < q)
    (hq3 : q < 1 / 3) (hf : GpFeasible (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T) :
    3 < gpU ν φ ε δ (δ * (1 - spPow δ T)) ((pplus / (1 - (q + q)) - 1) / ε) ∧
      -1 / ε < (pplus / (1 - (q + q)) - 1) / ε ∧
      gpV (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T =
        1 / 9 / (1 - δ) + gpW ν φ ε δ (δ * (1 - spPow δ T)) ((pplus / (1 - (q + q)) - 1) / ε) := by
  have hfoc := gp_noise_foc hν hε hq6 hq3 hδ0 hδ1 hf
  have hV := gpV_eq (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) q pplus hδ0 hδ1 T
  rw [gpNoise_sym hν, gpNoise_sym hν, gpNoise_war hν hε,
    show (1 - (1 / 3 + 1 / 3)) * (1 / 3 : ℝ) = 1 / 9 by norm_num] at hV
  rw [hV]
  unfold gpW gpU gpValue
  set y := pplus / (1 - (q + q))
  set z := (y - 1) / ε with hz
  set s := δ * (1 - spPow δ T) with hs
  have hs0 : 0 ≤ s := mul_nonneg hδ0 (by linarith [spPow_le_one hδ0 hδ1.le T])
  have hΦ0 : 0 ≤ cdf ν z := cdf_nonneg _ _
  have hΦ1 : cdf ν z ≤ 1 := cdf_le_one _ _
  obtain ⟨hD0, -⟩ := gp_den_bounds hδ0 hδ1 hΦ0 hΦ1 T
  rw [← hs] at hD0
  set D := 1 - δ + cdf ν z * s with hD
  have hDpos : 0 < D := by linarith
  have h1εz : 1 + ε * z = y := by rw [hz]; field_simp; ring
  rw [h1εz]
  set u := s * φ z * y / (ε * D) with hu
  have hue : u * (ε * D) = s * φ z * y := div_mul_cancel₀ _ (mul_pos hε hDpos).ne'
  -- `3(1 − 2q) = 2u(q − 1/6)`
  have hrel : 3 * (1 - (q + q)) = 2 * u * (q - 1 / 6) := by
    have h : (ε * D) * (3 * (1 - (q + q))) = (ε * D) * (2 * u * (q - 1 / 6)) := by
      linear_combination hfoc + (-2 * (q - 1 / 6)) * hue
    exact mul_left_cancel₀ (mul_pos hε hDpos).ne' h
  have hu3 : 3 < u := by
    by_contra h
    have : 2 * u * (q - 1 / 6) ≤ 2 * 3 * (q - 1 / 6) :=
      mul_le_mul_of_nonneg_right (by linarith [not_lt.1 h]) (by linarith)
    linarith
  have hφz := hν.pos z
  have hy : 0 < y := by
    by_contra h
    have h1 : s * φ z * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs0 hφz.le)
      (not_lt.1 h)
    have h2 : 0 < u * (ε * D) := mul_pos (by linarith) (mul_pos hε hDpos)
    linarith
  have hzlo : -1 / ε < z := by
    rw [hz]; exact div_lt_div_of_pos_right (by linarith) hε
  refine ⟨hu3, hzlo, ?_⟩
  have hq : q = (9 + u) / (6 * (3 + u)) := by
    rw [eq_div_iff (by positivity)]; linarith
  congr 1
  rw [← div_div, hq]
  congr 1
  have h3u : (3 + u) ≠ 0 := by positivity
  field_simp
  ring

/-- **Every point of the locus is feasible.** If `u(s, z) > 3` for `s = δ(1 − δ^T)`, then
`q = (9 + u)/(6(3 + u))`, `p⁺ = (1 + εz)(1 − 2q)` and `T` form a feasible point with
`V⁺ = Π(q^c)/(1 − δ) + W(s, z)`. -/
theorem gp_noise_locus_point {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    {ε δ z : ℝ} {T : ℕ∞} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hu : 3 < gpU ν φ ε δ (δ * (1 - spPow δ T)) z) :
    ∃ q pplus, GpFeasible (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T ∧
      gpV (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T =
        1 / 9 / (1 - δ) + gpW ν φ ε δ (δ * (1 - spPow δ T)) z := by
  set s := δ * (1 - spPow δ T) with hs
  have hs0 : 0 ≤ s := mul_nonneg hδ0 (by linarith [spPow_le_one hδ0 hδ1.le T])
  have hΦ0 : 0 ≤ cdf ν z := cdf_nonneg _ _
  have hΦ1 : cdf ν z ≤ 1 := cdf_le_one _ _
  obtain ⟨hD0, -⟩ := gp_den_bounds hδ0 hδ1 hΦ0 hΦ1 T
  rw [← hs] at hD0
  have hDpos : 0 < 1 - δ + cdf ν z * s := by linarith
  set V := gpU ν φ ε δ s z with hV
  have hVd : V * (ε * (1 - δ + cdf ν z * s)) = s * φ z * (1 + ε * z) := by
    rw [hV, gpU]; exact div_mul_cancel₀ _ (mul_pos hε hDpos).ne'
  set q := (9 + V) / (6 * (3 + V)) with hq
  have h3V : 0 < 3 + V := by linarith
  have hq6 : 1 / 6 < q := by rw [hq, lt_div_iff₀ (by positivity)]; linarith
  have hq3 : q < 1 / 3 := by rw [hq, div_lt_iff₀ (by positivity)]; linarith
  have hzw : (1 + ε * z - 1) / ε = z := by field_simp; ring
  have hf : GpFeasible (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ q
      ((1 + ε * z) * (1 - (q + q))) T := by
    apply gp_noise_feasible hν hε hδ0 hδ1 hq6 hq3
    rw [hzw, ← hs]
    have e : 2 * s * φ z * (1 + ε * z) * (q - 1 / 6) =
        2 * (V * (ε * (1 - δ + cdf ν z * s))) * (q - 1 / 6) := by rw [hVd]; ring
    rw [e, hq]
    have hV3 : (3 + V) ≠ 0 := h3V.ne'
    field_simp
    ring
  refine ⟨q, _, hf, ?_⟩
  obtain ⟨-, -, hval⟩ := gp_noise_on_locus hν hε hδ0 hδ1 hq6 hq3 hf
  have hden : 0 < 1 - (q + q) := by linarith
  have hyw : (1 + ε * z) * (1 - (q + q)) / (1 - (q + q)) = 1 + ε * z := by
    rw [mul_div_assoc, div_self hden.ne', mul_one]
  rw [hval, hyw, hzw]

/-- **Existence of an optimum of the program of Exercise 6.9 (ii) under full-support noise.**
Assume in addition the tail condition `zφ(z) → 0` as `z → ∞`. For `0 < δ < 1` and
`ε ≤ δφ(0)/18` the program has a solution `(q⁺, p⁺, T)`. Proof: collusive feasible points
are exactly the points `(s, z)` of the locus with `u(s, z) > 3` (`gp_noise_on_locus`,
`gp_noise_locus_point`), with `V⁺ = Π(q^c)/(1 − δ) + W(s, z)`. The values
`s = δ(1 − δ^T)`, `T ∈ ℕ ∪ {∞}`, form a compact set (a sequence with its limit `δ`). The tail
condition puts every point with `u > 3` in `z ∈ [−1/ε, Z]`, and `W` is continuous there. So `W`
attains its maximum on a compact set. That maximum is positive (`gp_noise_witness`), so it is a
collusive feasible point, and it beats every feasible point (non-collusive ones give at most
the Cournot value, `gp_noise_vplus_le`). -/
theorem exercise_6_9_iii_fullsupport_exists {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    (htail : Tendsto (fun z => z * φ z) atTop (𝓝 0)) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hsmall : ε ≤ δ * φ 0 / 18) :
    ∃ q pplus T, IsGpOptimal (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T := by
  have hd : 0 < 1 - δ := by linarith
  -- the compact set of values of `s = δ(1 − δ^T)`
  set S : Set ℝ := insert δ (range fun n : ℕ => δ * (1 - δ ^ n)) with hS
  have hSc : IsCompact S := by
    have h : Tendsto (fun n : ℕ => δ * (1 - δ ^ n)) atTop (𝓝 δ) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hδ0.le hδ1).const_sub 1).const_mul δ
      simpa using this
    exact h.isCompact_insert_range
  have hSmem : ∀ T : ℕ∞, δ * (1 - spPow δ T) ∈ S := by
    intro T
    induction T using ENat.recTopCoe with
    | top => simp [hS]
    | coe n => exact Or.inr ⟨n, by simp⟩
  have hSinv : ∀ s ∈ S, ∃ T : ℕ∞, s = δ * (1 - spPow δ T) := by
    rintro s (rfl | ⟨n, rfl⟩)
    · exact ⟨⊤, by simp⟩
    · exact ⟨n, by simp⟩
  have hSbd : ∀ s ∈ S, 0 ≤ s ∧ s ≤ δ := by
    intro s hs
    obtain ⟨T, rfl⟩ := hSinv s hs
    have h0 := spPow_nonneg hδ0.le T
    have h1 := spPow_le_one hδ0.le hδ1.le T
    constructor <;> nlinarith
  -- the tail bound: large triggers cannot satisfy the constraint
  have hφ0 : Tendsto φ atTop (𝓝 0) := by
    have h1 : Tendsto (fun z : ℝ => z * φ z * z⁻¹) atTop (𝓝 (0 * 0)) :=
      htail.mul tendsto_inv_atTop_zero
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with z hz
    field_simp
  have htail2 : Tendsto (fun z => δ * (φ z * (1 + ε * z))) atTop (𝓝 0) := by
    have := (hφ0.add (htail.const_mul ε)).const_mul δ
    rw [mul_zero, add_zero, mul_zero] at this
    refine this.congr' (Eventually.of_forall fun z => ?_)
    ring
  obtain ⟨Z0, hZ0⟩ := eventually_atTop.1
    (htail2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 3 * ε * (1 - δ))))
  have hDp : ∀ s ∈ S, ∀ z, 1 - δ ≤ 1 - δ + cdf ν z * s := fun s hs z => by
    linarith [mul_nonneg (cdf_nonneg ν z) (hSbd s hs).1]
  have hZb : ∀ s ∈ S, ∀ z, Z0 ≤ z → gpU ν φ ε δ s z ≤ 3 := by
    intro s hs z hz
    obtain ⟨hs0, hs1⟩ := hSbd s hs
    have hD := hDp s hs z
    unfold gpU
    rw [div_le_iff₀ (mul_pos hε (by linarith))]
    rcases le_or_gt (1 + ε * z) 0 with h | h
    · have h1 : s * φ z * (1 + ε * z) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs0 (hν.pos z).le) h
      have h2 : 0 ≤ 3 * (ε * (1 - δ + cdf ν z * s)) := by
        have : 0 < ε * (1 - δ + cdf ν z * s) := mul_pos hε (by linarith)
        linarith
      linarith
    · have h1 : s * φ z * (1 + ε * z) ≤ δ * (φ z * (1 + ε * z)) := by
        have := mul_le_mul_of_nonneg_right hs1 (mul_pos (hν.pos z) h).le
        linarith
      have h2 := hZ0 z hz
      have h3 : 3 * ε * (1 - δ) ≤ 3 * (ε * (1 - δ + cdf ν z * s)) := by
        have := mul_le_mul_of_nonneg_left hD hε.le
        linarith
      linarith
  -- the compact domain and the continuous gain
  set Z := max Z0 (-1 / ε) with hZ
  set K : Set (ℝ × ℝ) := S ×ˢ Icc (-1 / ε) Z with hK
  have hKc : IsCompact K := hSc.prod isCompact_Icc
  have hKne : K.Nonempty := ⟨(δ, -1 / ε), mem_insert _ _, le_rfl, le_max_right _ _⟩
  have hKD : ∀ x ∈ K, 0 < 1 - δ + cdf ν x.2 * x.1 := fun x hx => by
    linarith [hDp x.1 hx.1 x.2]
  have hKy : ∀ x ∈ K, 0 ≤ 1 + ε * x.2 := fun x hx => by
    have h := hx.2.1
    rw [div_le_iff₀ hε] at h
    linarith
  have hΦc : Continuous (fun x => cdf ν x) :=
    continuous_iff_continuousAt.2 fun x => (hν.deriv x).continuousAt
  have hφc : Continuous φ := hν.diff.continuous
  have hDc : Continuous (fun x : ℝ × ℝ => 1 - δ + cdf ν x.2 * x.1) := by fun_prop
  have hKu0 : ∀ x ∈ K, 0 ≤ gpU ν φ ε δ x.1 x.2 := fun x hx => by
    unfold gpU
    exact div_nonneg (mul_nonneg (mul_nonneg (hSbd x.1 hx.1).1 (hν.pos _).le) (hKy x hx))
      (mul_pos hε (hKD x hx)).le
  have huc : ContinuousOn (fun x : ℝ × ℝ => gpU ν φ ε δ x.1 x.2) K := by
    unfold gpU
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    exact (mul_pos hε (hKD x hx)).ne'
  set F : ℝ × ℝ → ℝ := fun x => gpW ν φ ε δ x.1 x.2 with hF
  have hFc : ContinuousOn F K := by
    simp only [hF, gpW]
    apply ContinuousOn.div (huc.sub continuousOn_const)
      ((continuousOn_const.mul ((continuousOn_const.add huc).pow 2)).mul hDc.continuousOn)
    intro x hx
    have h1 := hKu0 x hx
    have h2 := hKD x hx
    have h3 : 0 < 3 + gpU ν φ ε δ x.1 x.2 := by linarith
    exact (mul_pos (mul_pos (by norm_num) (pow_pos h3 2)) h2).ne'
  obtain ⟨xs, hxs, hmax⟩ := hKc.exists_isMaxOn hKne hFc
  -- membership in `K` of every collusive feasible point
  have hinK : ∀ T : ℕ∞, ∀ z, -1 / ε < z → 3 < gpU ν φ ε δ (δ * (1 - spPow δ T)) z →
      (δ * (1 - spPow δ T), z) ∈ K := by
    intro T z hz hu
    refine ⟨hSmem T, hz.le, ?_⟩
    by_contra h
    have h' : Z0 ≤ z := le_trans (le_max_left _ _) (not_le.1 h).le
    linarith [hZb _ (hSmem T) z h']
  -- the maximum is positive
  obtain ⟨pw, hfw, hVw⟩ := gp_noise_witness hν (k := 0) hε hδ0 hδ1 (by simp)
    (by rwa [neg_zero])
  have hL : 1 / 9 / (1 - δ) < 1 / 9 / (1 - δ) + 1 / 72 / (1 - δ + cdf ν (-0) * δ) := by
    have h0 : 0 ≤ cdf ν (-0) := cdf_nonneg _ _
    have : 0 < 1 - δ + cdf ν (-0) * δ := by linarith [mul_nonneg h0 hδ0.le]
    linarith [div_pos (by norm_num : (0 : ℝ) < 1 / 72) this]
  obtain ⟨huw, hzw, hvalw⟩ := gp_noise_on_locus hν hε hδ0.le hδ1 (by norm_num) (by norm_num) hfw
  have hFw : F (δ * (1 - spPow δ ⊤), (pw / (1 - (1 / 4 + 1 / 4)) - 1) / ε) ≤ F xs :=
    hmax (hinK _ _ hzw huw)
  have hFpos : 0 < F xs := by
    simp only [hF] at hFw ⊢
    linarith
  have hus : 3 < gpU ν φ ε δ xs.1 xs.2 := by
    by_contra h
    have h1 := hKD xs hxs
    have : F xs ≤ 0 := by
      simp only [hF, gpW]
      apply div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 h])
      positivity
    linarith
  obtain ⟨Ts, hTs⟩ := hSinv xs.1 hxs.1
  rw [hTs] at hus
  obtain ⟨qs, ps, hfs, hVs⟩ := gp_noise_locus_point hν hε hδ0.le hδ1 hus
  refine ⟨qs, ps, Ts, hfs, fun q' p' T' hf' => ?_⟩
  rw [hVs, ← hTs]
  have hFs : gpW ν φ ε δ xs.1 xs.2 = F xs := rfl
  rw [hFs]
  have hmax' := gp_noise_vplus_le hν (ε := ε) hδ0.le hδ1 q' p' T'
  rcases le_or_gt ((1 - (q' + q')) * q') (1 / 9) with h | h
  · rw [max_eq_right h] at hmax'
    linarith
  · have hprod : 0 < (1 / 3 - q') * (q' - 1 / 6) := by
      have : (1 - (q' + q')) * q' - 1 / 9 = 2 * ((1 / 3 - q') * (q' - 1 / 6)) := by ring
      linarith
    have hq6 : 1 / 6 < q' := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    have hq3 : q' < 1 / 3 := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    obtain ⟨hu', hz', hval'⟩ := gp_noise_on_locus hν hε hδ0.le hδ1 hq6 hq3 hf'
    rw [hval']
    have : F (δ * (1 - spPow δ T'), (p' / (1 - (q' + q')) - 1) / ε) ≤ F xs :=
      hmax (hinK _ _ hz' hu')
    simp only [hF] at this
    linarith

/-! ### The Gaussian instance, and why uniform noise is outside the class -/

/-- `θ = 1 + εη` with `η ∼ N(0, 1)` is the instance `ν = N(0, 1)` of `gpNoise`. -/
theorem gpGauss_eq (ε : ℝ) : gpGauss ε = gpNoise (gaussianReal 0 1) ε := rfl

/-- The standard normal law is a full-support noise in the sense of `IsGpNoise`. -/
theorem gp_gauss_isGpNoise : IsGpNoise (gaussianReal 0 1) (gaussianPDFReal 0 1) :=
  ⟨inferInstance, (memLp_id_gaussianReal 1).integrable le_rfl, integral_id_gaussianReal,
    fun z => gpPhi_hasDerivAt z, by rw [gaussianPDFReal_def]; fun_prop,
    fun z => gaussianPDFReal_pos 0 1 z one_ne_zero⟩

/-- The Gaussian tail condition `zφ(z) → 0` as `z → ∞`. -/
theorem gp_gauss_tail : Tendsto (fun z => z * gaussianPDFReal 0 1 z) atTop (𝓝 0) := by
  have h1 : Tendsto (fun z : ℝ => z * Real.exp (-z)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 := h1.const_mul (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹
  rw [mul_zero] at h2
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [eventually_ge_atTop 0] with z hz
    exact mul_nonneg hz (gaussianPDFReal_nonneg 0 1 z)
  · filter_upwards [eventually_ge_atTop 2] with z hz
    rw [gaussianPDFReal_def]
    have he : Real.exp (-(z - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ Real.exp (-z) := by
      apply Real.exp_le_exp.2
      simp only [sub_zero, NNReal.coe_one, mul_one]
      nlinarith
    have hc : 0 ≤ (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ := by positivity
    calc z * ((√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ *
          Real.exp (-(z - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))))
        = (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ *
            (z * Real.exp (-(z - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)))) := by ring
      _ ≤ (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ * (z * Real.exp (-z)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by linarith)) hc

/-- **Existence of an optimum under Gaussian noise.** For `0 < δ < 1` and `ε ≤ δφ(0)/18`, the
program of Exercise 6.9 (ii) with `θ = 1 + εη`, `η ∼ N(0, 1)`, has a solution, and every
solution has `q⁺ > q^m` (`exercise_6_9_iii_gauss_gt`), so that theorem is not vacuous. -/
theorem exercise_6_9_iii_gauss_exists {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hsmall : ε ≤ δ * gaussianPDFReal 0 1 0 / 18) :
    ∃ q pplus T, IsGpOptimal (gpGauss ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T ∧ 1 / 4 < q := by
  obtain ⟨q, pplus, T, h⟩ :=
    exercise_6_9_iii_fullsupport_exists gp_gauss_isGpNoise gp_gauss_tail hε hδ0 hδ1 hsmall
  exact ⟨q, pplus, T, h, exercise_6_9_iii_gauss_gt hε hδ0 hδ1 hsmall h⟩

/-- **Existence and `q⁺ > q^m` together under full-support noise:** with the tail condition,
for `ε ≤ δφ(0)/18` an optimum exists and every optimum has `q⁺ > q^m`. -/
theorem exercise_6_9_iii_fullsupport_exists_gt {ν : Measure ℝ} {φ : ℝ → ℝ}
    (hν : IsGpNoise ν φ) (htail : Tendsto (fun z => z * φ z) atTop (𝓝 0)) {ε δ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hsmall : ε ≤ δ * φ 0 / 18) :
    ∃ q pplus T, IsGpOptimal (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T ∧
      1 / 4 < q := by
  obtain ⟨q, pplus, T, h⟩ := exercise_6_9_iii_fullsupport_exists hν htail hε hδ0 hδ1 hsmall
  exact ⟨q, pplus, T, h, exercise_6_9_iii_fullsupport_gt hν hε hδ0 hδ1 hsmall h⟩

/-- **Uniform noise is outside the class.** For `ε > 0`, the uniform law of `GreenPorterLimit`
is not `1 + εη` for any full-support noise `η`. With full support every price level has
positive war probability (`F_η` is strictly increasing). Under uniform noise there is none at or
below `1 − ε`: the density jumps from `0` to `1/(2ε)` at the bottom of the support, so the
positivity and continuity of the density, which `gp_noise_ivt` uses, fail exactly there. -/
theorem gp_unif_not_fullsupport {ε : ℝ} (hε : 0 < ε) {ν : Measure ℝ} {φ : ℝ → ℝ}
    (hν : IsGpNoise ν φ) : gpUnif ε ≠ gpNoise ν ε := by
  intro h
  have hmono : StrictMono (fun x => cdf ν x) :=
    strictMono_of_deriv_pos fun x => by rw [(hν.deriv x).deriv]; exact hν.pos x
  have h1 : 0 < cdf ν ((1 - ε - 1) / ε) :=
    lt_of_le_of_lt (cdf_nonneg ν ((1 - ε - 1) / ε - 1)) (hmono (by linarith))
  have h2 := gpUnif_cdf hε (1 - ε)
  rw [h, gpNoise_cdf hν hε] at h2
  have h3 : max 0 (min (1 - ε) (1 + ε) - (1 - ε)) / (2 * ε) = 0 := gpCdf_zero le_rfl
  linarith

end TIO.DynamicPriceCompetition
