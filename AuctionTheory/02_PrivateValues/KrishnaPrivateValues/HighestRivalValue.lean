/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.Distributions
import KrishnaFoundations.OrderStatisticsDensities

/-!
# The highest value of the rivals and its conditional mean

Krishna, *Auction Theory*, §2.2-§2.3 (pp. 13-16). `Y₁` is the highest of `m = N - 1` independent
draws from `F`. Its distribution function is `G = F^m`.

* `highestDist D m`: the distribution of `Y₁` as a `ValueDist`, with the support `[0, ω]` of `F` and
  the density `g = m F^{m-1} f`. All results on `ValueDist` apply to it.
* The conditional mean `E[X | X < x]` of any value distribution is strictly increasing on `[0, ω]`,
  continuous, below `x`, and at most `E[X]`, which is its limit at `ω`.
* `firstPriceBid D N x = E[Y₁ | Y₁ < x]`, the strategy (2.4), and its properties.
-/

namespace Krishna.PrivateValues

open MeasureTheory Filter Topology Krishna.Foundations Krishna.Foundations.ValueDist

/-! ### Conditional means of a value distribution -/

/-- `F(x) E[X | X < x] = x F(x) - ∫₀ˣ F` also at `x = 0`. -/
theorem condMean_F_mul (D : ValueDist) {x : ℝ} (hx : 0 ≤ x) :
    D.F x * D.condMeanBelow x = x * D.F x - ∫ t in (0 : ℝ)..x, D.F t := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]; simp [D.F_zero]
  · exact (D.equation_A_2 h).2

/-- The conditional mean is `0` at `x ≤ 0`, where the condition has probability zero. -/
theorem condMean_of_nonpos (D : ValueDist) {x : ℝ} (hx : x ≤ 0) : D.condMeanBelow x = 0 := by
  rw [condMeanBelow, D.F_eq_zero hx, div_zero, zero_mul]

theorem condMean_nonneg (D : ValueDist) (x : ℝ) : 0 ≤ D.condMeanBelow x := by
  rcases le_or_gt x 0 with h | h
  · rw [condMean_of_nonpos D h]
  · exact (D.condMeanBelow_mem_Ioo h).1.le

/-- `x (F(y) - F(x)) ≤ F(y) E[X | X < y] - F(x) E[X | X < x]` for `0 ≤ x ≤ y`. -/
theorem condMean_increment (D : ValueDist) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x * (D.F y - D.F x) ≤ D.F y * D.condMeanBelow y - D.F x * D.condMeanBelow x := by
  have hi : ∀ a b, IntervalIntegrable D.F volume a b :=
    fun a b => D.F_continuous.intervalIntegrable a b
  have h1 : ∫ t in x..y, D.F t ≤ ∫ _ in x..y, D.F y :=
    intervalIntegral.integral_mono_on hxy (hi x y) intervalIntegrable_const
      fun t ht => D.F_mono ht.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x y)
  rw [condMean_F_mul D (hx.trans hxy), condMean_F_mul D hx]
  nlinarith

/-- `E[X | X < x]` is nondecreasing on the whole real line. -/
theorem condMean_monotone (D : ValueDist) : Monotone D.condMeanBelow := by
  intro x y hxy
  rcases le_or_gt x 0 with hx | hx
  · rw [condMean_of_nonpos D hx]; exact condMean_nonneg D y
  · have h1 := condMean_increment D hx.le hxy
    have h2 := (D.condMeanBelow_mem_Ioo hx).2
    have hy := D.F_pos (hx.trans_le hxy)
    have h3 := D.F_mono hxy
    refine le_of_mul_le_mul_left ?_ hy
    nlinarith

/-- `E[X | X < x]` is strictly increasing on the support `[0, ω]`. -/
theorem condMean_strictMonoOn (D : ValueDist) :
    StrictMonoOn D.condMeanBelow (closedSupport D.ω) := by
  intro x hx y hy hxy
  rcases hx.1.eq_or_lt with h | h
  · rw [condMean_of_nonpos D h.symm.le]
    exact (D.condMeanBelow_mem_Ioo (hx.1.trans_lt hxy)).1
  · have h1 := condMean_increment D hx.1 hxy.le
    have h2 := (D.condMeanBelow_mem_Ioo h).2
    have hF := D.F_pos (h.trans hxy)
    have h3 := D.F_strictMonoOn hx hy hxy
    refine lt_of_mul_lt_mul_left ?_ hF.le
    nlinarith

/-- `E[X | X < x]` is continuous on the whole real line. -/
theorem condMean_continuous (D : ValueDist) : Continuous D.condMeanBelow := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases lt_trichotomy x 0 with hx | hx | hx
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds hx] with y hy using (condMean_of_nonpos D (le_of_lt hy)).symm
  · subst hx
    rw [ContinuousAt, condMean_of_nonpos D le_rfl]
    refine squeeze_zero (condMean_nonneg D) (g := fun y => |y|) (fun y => ?_) ?_
    · rcases le_or_gt y 0 with h | h
      · rw [condMean_of_nonpos D h]; exact abs_nonneg y
      · exact (D.condMeanBelow_mem_Ioo h).2.le.trans (le_abs_self y)
    · simpa using (continuous_abs.tendsto (0 : ℝ))
  · have hc : ContinuousAt (fun y => 1 / D.F y * ∫ t in (0 : ℝ)..y, t * D.f t) x :=
      (continuousAt_const.div D.F_continuous.continuousAt (D.F_pos hx).ne').mul
        (intervalIntegral.continuous_primitive (D.intervalIntegrable_id_mul_f) 0).continuousAt
    exact hc

/-- `E[X | X < x]` as an integral over the event `X < x`. -/
theorem condMean_mul_eq_setIntegral (D : ValueDist) {x : ℝ} (hx : 0 < x) :
    D.F x * D.condMeanBelow x = ∫ t in Set.Iio x, t ∂D.law := by
  rw [D.F_mul_condMeanBelow hx, D.setIntegral_law_Iio (fun t => t) hx.le]

/-- **p. 17** (Krishna): `E[X | X < x] ≤ E[X]`, strictly if `x < ω`. -/
theorem condMean_lt_mean (D : ValueDist) (hD : Integrable (fun x => x) D.law) {x : ℝ}
    (hx : (x : EReal) < D.ω) : D.condMeanBelow x < D.mean := by
  have := D.isProbabilityMeasure_law
  have hmean : 0 < D.mean := by
    refine (integral_pos_iff_support_of_nonneg_ae
      (D.ae_mem_openSupport.mono fun y hy => hy.1.le) hD).2 ?_
    refine lt_of_lt_of_le ?_ (measure_mono (μ := D.law)
      (show openSupport D.ω ⊆ Function.support fun y : ℝ => y from fun y hy => hy.1.ne'))
    rw [(prob_compl_eq_zero_iff (measurableSet_openSupport D.ω)).1 D.ae_mem_openSupport]
    exact one_pos
  rcases le_or_gt x 0 with h | h
  · rwa [condMean_of_nonpos D h]
  · have h1 := condMean_mul_eq_setIntegral D h
    have h2 : D.mean = (∫ t in Set.Iio x, t ∂D.law) + ∫ t in (Set.Iio x)ᶜ, t ∂D.law :=
      (integral_add_compl measurableSet_Iio hD).symm
    have h3 : x * (1 - D.F x) ≤ ∫ t in (Set.Iio x)ᶜ, t ∂D.law := by
      have h4 : ∫ _ in (Set.Iio x)ᶜ, x ∂D.law ≤ ∫ t in (Set.Iio x)ᶜ, t ∂D.law :=
        setIntegral_mono_on (integrable_const x).integrableOn hD.integrableOn
          measurableSet_Iio.compl fun t ht => not_lt.1 ht
      rwa [setIntegral_const, Set.compl_Iio, law_real_Ici, smul_eq_mul, mul_comm,
        ← Set.compl_Iio] at h4
    have h5 := (D.condMeanBelow_mem_Ioo h).2
    have h6 := D.one_sub_F_pos hx
    nlinarith

/-- `E[X | X < x] ≤ E[X]` for all `x`. -/
theorem condMean_le_mean (D : ValueDist) (hD : Integrable (fun x => x) D.law) (x : ℝ) :
    D.condMeanBelow x ≤ D.mean := by
  rcases lt_or_ge (x : EReal) D.ω with h | h
  · exact (condMean_lt_mean D hD h).le
  · have hx : 0 < x := by exact_mod_cast D.ω_pos.trans_le h
    have h1 := condMean_mul_eq_setIntegral D hx
    rw [D.F_eq_one h, one_mul] at h1
    rw [h1, mean]
    refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).le
    filter_upwards [D.ae_mem_openSupport] with t ht hn
    exact absurd (EReal.coe_lt_coe_iff.1 (ht.2.trans_le h)) hn

/-- `E[X | X < x] → E[X]` as `x → ∞`. -/
theorem condMean_tendsto_mean (D : ValueDist) (hD : Integrable (fun x => x) D.law) :
    Tendsto D.condMeanBelow atTop (𝓝 D.mean) := by
  have h1 : Tendsto (fun x : ℝ => ∫ t in Set.Iio x, t ∂D.law) atTop (𝓝 D.mean) :=
    (aecover_Iio tendsto_id).integral_tendsto_of_countably_generated hD
  have h2 := h1.div D.F_tendsto_atTop one_ne_zero
  rw [div_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Pi.div_apply, ← condMean_mul_eq_setIntegral D hx, mul_div_cancel_left₀ _ (D.F_pos hx).ne']

/-! ### The distribution of the highest of `m` draws -/

theorem highestPDF_integrable (D : ValueDist) {m : ℕ} (hm : 1 ≤ m) :
    Integrable (highestPDF D m) ∧ ∫ y, highestPDF D m y = 1 := by
  have := D.isProbabilityMeasure_law
  have hp := isProbabilityMeasure_orderStatLaw D.law m 1
  have h1 : ∫⁻ y, ENNReal.ofReal (highestPDF D m y) = 1 := by
    have := hp.measure_univ
    rwa [claim_C_c D hm, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have hae : 0 ≤ᵐ[volume] highestPDF D m := Eventually.of_forall (highestPDF_nonneg D m)
  have hmeas := (measurable_highestPDF D m).aestronglyMeasurable (μ := volume)
  refine ⟨⟨hmeas, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hae, h1]; exact ENNReal.one_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hae hmeas, h1, ENNReal.toReal_one]

/-- **p. 13** (Krishna): the distribution of `Y₁^{(m)}`, the highest of `m ≥ 1` independent draws
from `F`. It has the same support `[0, ω]`, and the density `g = m F^{m-1} f`. -/
noncomputable def highestDist (D : ValueDist) (m : ℕ) (hm : 1 ≤ m) : ValueDist where
  ω := D.ω
  f := highestPDF D m
  ω_pos := D.ω_pos
  f_nonneg := highestPDF_nonneg D m
  f_pos x h0 h1 := mul_pos (mul_pos (by exact_mod_cast hm) (pow_pos (D.F_pos h0) _))
    (D.f_pos x h0 h1)
  f_zero x hx := by rw [highestPDF, D.f_zero x hx, mul_zero]
  f_cont := (continuousOn_const.mul (D.F_continuous.continuousOn.pow _)).mul D.f_cont
  f_int := (highestPDF_integrable D hm).1
  f_one := (highestPDF_integrable D hm).2

/-- The law of `Y₁^{(m)}`. -/
theorem highestDist_law (D : ValueDist) {m : ℕ} (hm : 1 ≤ m) :
    (highestDist D m hm).law = orderStatLaw D.law m 1 := (claim_C_c D hm).symm

/-- **p. 13** (Krishna): the distribution function of `Y₁^{(m)}` is `G(y) = F(y)^m`. -/
theorem highestDist_F (D : ValueDist) {m : ℕ} (hm : 1 ≤ m) (y : ℝ) :
    (highestDist D m hm).F y = D.F y ^ m := by
  have := D.isProbabilityMeasure_law
  rw [F_eq_measureReal, highestDist_law, D.F_eq_measureReal, ← orderStatCDF_one D.law hm,
    orderStatCDF]

/-- If `E[X] < ∞` then `E[Y₁] < ∞`. -/
theorem highestDist_integrable (D : ValueDist) (hD : Integrable (fun x => x) D.law) {m : ℕ}
    (hm : 1 ≤ m) : Integrable (fun x => x) (highestDist D m hm).law := by
  have := D.isProbabilityMeasure_law
  rw [highestDist_law, orderStatLaw]
  exact (integrable_map_measure measurable_id.aestronglyMeasurable
    (measurable_orderStat 1).aemeasurable).2 (integrable_orderStat hD 1)

/-- The highest of one draw is that draw. -/
theorem highestDist_one_law (D : ValueDist) : (highestDist D 1 le_rfl).law = D.law := by
  refine law_eq_of_F_eq (funext fun y => ?_)
  rw [highestDist_F, pow_one]

/-! ### The strategy (2.4) -/

/-- **(2.4)** (Krishna, p. 15): `β^I(x) = E[Y₁ | Y₁ < x]`, where `Y₁` is the highest of `N - 1`
independently drawn values. The conditional expectation is the integral against the conditional
law; it is `0` if `x ≤ 0`, where the condition has probability zero. -/
noncomputable def firstPriceBid (D : ValueDist) (N : ℕ) (x : ℝ) : ℝ :=
  ∫ y, y ∂(ProbabilityTheory.cond (orderStatLaw D.law (N - 1) 1) (Set.Iio x))

theorem firstPriceBid_eq_condMean (D : ValueDist) {N : ℕ} (hN : 1 ≤ N - 1) (x : ℝ) :
    firstPriceBid D N x = (highestDist D (N - 1) hN).condMeanBelow x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [condMeanBelow_eq_cond _ hx, highestDist_law]; rfl
  · have h : (highestDist D (N - 1) hN).law (Set.Iio x) = 0 :=
      measure_mono_null Set.Iio_subset_Iic_self (by
        rw [law_Iic, F_eq_zero _ hx.le, ENNReal.ofReal_zero])
    rw [condMean_of_nonpos _ hx.le, firstPriceBid, ← highestDist_law D hN,
      ProbabilityTheory.cond_eq_zero_of_meas_eq_zero h, integral_zero_measure]

/-- **p. 15** (Krishna): `β(x) = (1/G(x)) ∫₀ˣ y g(y) dy`. -/
theorem firstPriceBid_eq_integral (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    firstPriceBid D N x =
      1 / D.F x ^ (N - 1) * ∫ y in (0 : ℝ)..x, y * highestPDF D (N - 1) y := by
  rw [firstPriceBid_eq_condMean D (by omega), condMeanBelow, highestDist_F]; rfl

/-- **p. 16** (Krishna): the equilibrium bid can be written `β(x) = x - ∫₀ˣ G(y)/G(x) dy` for
`x > 0`, where `G = F^{N-1}`. -/
theorem firstPriceBid_eq_sub (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 < x) :
    firstPriceBid D N x = x - ∫ y in (0 : ℝ)..x, D.F y ^ (N - 1) / D.F x ^ (N - 1) := by
  rw [firstPriceBid_eq_condMean D (by omega), condMeanBelow_eq _ hx]
  simp only [highestDist_F]

/-- `G(x) β(x) = x G(x) - ∫₀ˣ G(y) dy`, the integration by parts on p. 15. -/
theorem firstPriceBid_F_mul (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    D.F x ^ (N - 1) * firstPriceBid D N x =
      x * D.F x ^ (N - 1) - ∫ y in (0 : ℝ)..x, D.F y ^ (N - 1) := by
  have hm : 1 ≤ N - 1 := by omega
  have h := condMean_F_mul (highestDist D (N - 1) hm) hx
  simp only [highestDist_F] at h
  rw [firstPriceBid_eq_condMean D hm, h]

/-- **p. 14** (Krishna): `β(0) = 0`. -/
theorem firstPriceBid_of_nonpos (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : x ≤ 0) :
    firstPriceBid D N x = 0 := by
  rw [firstPriceBid_eq_condMean D (by omega), condMean_of_nonpos _ hx]

theorem firstPriceBid_nonneg (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    0 ≤ firstPriceBid D N x := by
  rw [firstPriceBid_eq_condMean D (by omega)]; exact condMean_nonneg _ x

/-- **p. 16** (Krishna): the bid is positive and less than the value. -/
theorem firstPriceBid_mem_Ioo (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 < x) :
    firstPriceBid D N x ∈ Set.Ioo 0 x := by
  rw [firstPriceBid_eq_condMean D (by omega)]; exact condMeanBelow_mem_Ioo _ hx

/-- **p. 15** (Krishna): `β` is increasing on `[0, ω]`. -/
theorem firstPriceBid_strictMonoOn (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) :
    StrictMonoOn (firstPriceBid D N) (closedSupport D.ω) := by
  have h : firstPriceBid D N = (highestDist D (N - 1) (by omega)).condMeanBelow :=
    funext fun x => firstPriceBid_eq_condMean D (by omega) x
  rw [h]
  exact condMean_strictMonoOn (highestDist D (N - 1) (by omega))

theorem firstPriceBid_monotone (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) :
    Monotone (firstPriceBid D N) := by
  have h : firstPriceBid D N = (highestDist D (N - 1) (by omega)).condMeanBelow :=
    funext fun x => firstPriceBid_eq_condMean D (by omega) x
  rw [h]
  exact condMean_monotone _

/-- **p. 15** (Krishna): `β` is continuous. -/
theorem firstPriceBid_continuous (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) :
    Continuous (firstPriceBid D N) := by
  have h : firstPriceBid D N = (highestDist D (N - 1) (by omega)).condMeanBelow :=
    funext fun x => firstPriceBid_eq_condMean D (by omega) x
  rw [h]
  exact condMean_continuous _

/-- `E[Y₁]` as the mean of `highestDist`. -/
theorem highestDist_mean (D : ValueDist) {m : ℕ} (hm : 1 ≤ m) :
    (highestDist D m hm).mean = ∫ y, y ∂(orderStatLaw D.law m 1) := by
  rw [mean, highestDist_law]

/-- **p. 17** (Krishna): `β(x) = E[Y₁ | Y₁ < x] ≤ E[Y₁]` for all `x`, and the inequality is strict
if `x < ω`. The mean of `X` is assumed to be finite, as in §2.1. -/
theorem claim_2_i (D : ValueDist) (hD : Integrable (fun x => x) D.law) {N : ℕ} (hN : 2 ≤ N)
    (x : ℝ) :
    firstPriceBid D N x ≤ ∫ y, y ∂(orderStatLaw D.law (N - 1) 1) ∧
      ((x : EReal) < D.ω → firstPriceBid D N x < ∫ y, y ∂(orderStatLaw D.law (N - 1) 1)) := by
  have hm : 1 ≤ N - 1 := by omega
  rw [firstPriceBid_eq_condMean D hm, ← highestDist_mean D hm]
  exact ⟨condMean_le_mean _ (highestDist_integrable D hD hm) x,
    fun h => condMean_lt_mean _ (highestDist_integrable D hD hm) h⟩

/-- **p. 17** (Krishna): with two bidders `E[Y₁] = E[X]`. -/
theorem claim_2_j (D : ValueDist) : ∫ y, y ∂(orderStatLaw D.law (2 - 1) 1) = D.mean := by
  rw [← highestDist_law D (m := 2 - 1) le_rfl, highestDist_one_law, mean]

/-- As the value tends to infinity (when `ω = ∞`), or for a value of `ω` or more, the bid tends to
the unconditional expectation `E[Y₁]`. -/
theorem firstPriceBid_tendsto (D : ValueDist) (hD : Integrable (fun x => x) D.law) {N : ℕ}
    (hN : 2 ≤ N) :
    Tendsto (firstPriceBid D N) atTop (𝓝 (∫ y, y ∂(orderStatLaw D.law (N - 1) 1))) := by
  have hm : 1 ≤ N - 1 := by omega
  have h : firstPriceBid D N = (highestDist D (N - 1) hm).condMeanBelow :=
    funext fun x => firstPriceBid_eq_condMean D hm x
  rw [h, ← highestDist_mean D hm]
  exact condMean_tendsto_mean _ (highestDist_integrable D hD hm)

end Krishna.PrivateValues
