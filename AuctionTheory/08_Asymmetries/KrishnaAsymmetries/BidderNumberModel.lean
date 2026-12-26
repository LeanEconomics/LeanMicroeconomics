/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaAsymmetries.MixtureValues
import KrishnaAsymmetries.ReservePriceBids

/-!
# The model of Problem 8.2

Krishna, *Auction Theory*, p. 125. `Z` is `1/10` or `2`, each with probability `1/2`. Given `Z = z`
the private values are independent draws from `F(x | z) = exp(z (1 - 1/x))` on `(0, 1]`.

* `expDist`: the distribution `F(· | z)`.
* `numberModel k`: the symmetric model with `k + 2` bidders. Its values are affiliated
  (`problem_8_2_affiliated`), and it is regular (`numberModel_regular`).
* `numberModel_lossCdf`: a closed form, `L(y | x) = (S(y) / S(x))^{(n-1)/n}` for `n` bidders, where
  `S(t) = (1/10) F(t | 1/10)^n + 2 F(t | 2)^n`.
* `numberBid`, `problem_8_2_equilibrium`: the strategy `β⁽ⁿ⁾(x, r)` of (8.4) for `r = 1/2` is a
  symmetric equilibrium.
-/

namespace Krishna.Asymmetries

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-! ### The distributions -/

theorem hasDerivAt_expCdf (z : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun x : ℝ => Real.exp (z * (1 - 1 / x))) (z / x ^ 2 * Real.exp (z * (1 - 1 / x)))
      x := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - 1 / x) (1 / x ^ 2) x := by
    have h := (hasDerivAt_inv hx).const_sub 1
    simp only [← one_div] at h
    exact h.congr_deriv (by ring)
  exact (h1.const_mul z).exp.congr_deriv (by ring)

theorem tendsto_expCdf_zero {z : ℝ} (hz : 0 < z) :
    Tendsto (fun x : ℝ => Real.exp (z * (1 - 1 / x))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  refine Tendsto.const_mul_atBot hz ?_
  have h : Tendsto (fun x : ℝ => 1 / x) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simp only [one_div]; exact tendsto_inv_nhdsGT_zero
  simp only [sub_eq_add_neg]
  exact tendsto_atBot_add_const_left _ 1 (tendsto_neg_atTop_atBot.comp h)

theorem mem_unit_openSupport {x : ℝ} : x ∈ openSupport ((1 : ℝ) : EReal) ↔ 0 < x ∧ x < 1 := by
  rw [openSupport_coe]; exact Iff.rfl

/-- **`F(x | z) = exp(z (1 - 1/x))`** on `(0, 1]` (Krishna, p. 125). -/
noncomputable def expDist (z : ℝ) (hz : 0 < z) : ValueDist :=
  ValueDist.ofCDF ((1 : ℝ) : EReal) (by exact_mod_cast one_pos)
    (fun x => Real.exp (z * (1 - 1 / x))) (fun x => z / x ^ 2 * Real.exp (z * (1 - 1 / x)))
    (fun _ hx => hasDerivAt_expCdf z hx.1.ne')
    (fun x hx => mul_pos (div_pos hz (pow_pos hx.1 2)) (Real.exp_pos _))
    (fun x hx => by
      have hx0 : x ≠ 0 := hx.1.ne'
      have h1 : ContinuousAt (fun x : ℝ => z / x ^ 2 * Real.exp (z * (1 - 1 / x))) x := by
        have : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
        fun_prop (disch := assumption)
      exact h1.continuousWithinAt)
    (tendsto_expCdf_zero hz)
    (by
      rw [upperEnd_coe]
      have h1 : ContinuousAt (fun x : ℝ => Real.exp (z * (1 - 1 / x))) 1 :=
        (hasDerivAt_expCdf z one_ne_zero).continuousAt
      have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
      simpa using h2)

theorem expDist_f {z : ℝ} (hz : 0 < z) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    (expDist z hz).f x = z / x ^ 2 * Real.exp (z * (1 - 1 / x)) :=
  ValueDist.ofCDF_f _ _ _ _ _ (mem_unit_openSupport.2 ⟨h0, h1⟩)

theorem expDist_f_out {z : ℝ} (hz : 0 < z) {x : ℝ} (h : ¬ (0 < x ∧ x < 1)) :
    (expDist z hz).f x = 0 := by
  change (openSupport ((1 : ℝ) : EReal)).indicator
    (fun x => z / x ^ 2 * Real.exp (z * (1 - 1 / x))) x = 0
  exact Set.indicator_of_notMem (fun hc => h (mem_unit_openSupport.1 hc)) _

theorem expDist_F {z : ℝ} (hz : 0 < z) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    (expDist z hz).F x = Real.exp (z * (1 - 1 / x)) :=
  ValueDist.ofCDF_F _ _ _ _ _ (mem_unit_openSupport.2 ⟨h0, h1⟩)

/-- The distribution for `Z = 1/10`. -/
noncomputable def lowDist : ValueDist := expDist (1 / 10) (by norm_num)

/-- The distribution for `Z = 2`. -/
noncomputable def highDist : ValueDist := expDist 2 (by norm_num)

/-- The likelihood ratio of the two distributions, extended to the real line. -/
noncomputable def likelihood (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else 20 * Real.exp (19 / 10 * (1 - 1 / t))

theorem highDist_f (t : ℝ) : highDist.f t = lowDist.f t * likelihood t := by
  by_cases h : 0 < t ∧ t < 1
  · have h0 := h.1
    rw [highDist, lowDist, expDist_f _ h.1 h.2, expDist_f _ h.1 h.2, likelihood,
      ite_eq_right (not_le.2 h.1)]
    have e : Real.exp (2 * (1 - 1 / t)) =
        Real.exp (1 / 10 * (1 - 1 / t)) * Real.exp (19 / 10 * (1 - 1 / t)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    ring
  · rw [highDist, lowDist, expDist_f_out _ h, expDist_f_out _ h, zero_mul]

/-- **The values are affiliated** (Krishna, pp. 125, 127), for every number of bidders. -/
theorem problem_8_2_affiliated (n : ℕ) : Affiliated (mixtureDens lowDist highDist n) := by
  have h0 : ∀ t, 0 ≤ likelihood t := fun t => by
    unfold likelihood
    split_ifs
    · exact le_rfl
    · positivity
  have hl : Monotone likelihood := fun a b hab => by
    rcases le_or_gt a 0 with ha | ha
    · have e : likelihood a = 0 := by simp only [likelihood, ha, ↓reduceIte]
      rw [e]; exact h0 b
    · have hb := ha.trans_le hab
      simp only [likelihood, not_le.2 ha, not_le.2 hb, ↓reduceIte]
      have := one_div_le_one_div_of_le ha hab
      gcongr
  have h := affiliated_mixture (n := n) lowDist.f_nonneg hl h0
  simp only [← highDist_f] at h
  exact h

theorem numberMixture (k : ℕ) : IsMixture lowDist highDist k where
  same := rfl
  bounded := EReal.coe_lt_top 1
  aff := problem_8_2_affiliated (k + 2)

/-- **The model of Problem 8.2** with `k + 2` bidders. -/
noncomputable def numberModel (k : ℕ) : SymmetricModel k := mixtureModel (numberMixture k)

/-! ### The closed form of `L` -/

/-- `S(t) = (1/10) F(t | 1/10)^n + 2 F(t | 2)^n`. -/
noncomputable def sumExp (n t : ℝ) : ℝ :=
  1 / 10 * Real.exp (n / 10 * (1 - 1 / t)) + 2 * Real.exp (2 * n * (1 - 1 / t))

theorem sumExp_pos (n t : ℝ) : 0 < sumExp n t := by unfold sumExp; positivity

/-- `S(t)^{(n-1)/n}`. -/
noncomputable def lossWeight (n t : ℝ) : ℝ := Real.exp ((1 - 1 / n) * Real.log (sumExp n t))

theorem lossWeight_pos (n t : ℝ) : 0 < lossWeight n t := Real.exp_pos _

theorem hasDerivAt_sumExp (n : ℝ) {t : ℝ} (ht : t ≠ 0) : HasDerivAt (sumExp n)
    (n / t ^ 2 * (1 / 100 * Real.exp (n / 10 * (1 - 1 / t)) +
      4 * Real.exp (2 * n * (1 - 1 / t)))) t :=
  (((hasDerivAt_expCdf (n / 10) ht).const_mul (1 / 10)).add
    ((hasDerivAt_expCdf (2 * n) ht).const_mul 2)).congr_deriv (by ring)

theorem continuousAt_lossWeight (n : ℝ) {t : ℝ} (ht : t ≠ 0) : ContinuousAt (lossWeight n) t :=
  (((hasDerivAt_sumExp n ht).continuousAt.log (sumExp_pos n t).ne').const_mul _).rexp

/-- The rate `g(t | t) / G(t | t)` is `(n - 1)/n` times the logarithmic derivative of `S`. -/
theorem numberModel_hazard (k : ℕ) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    (numberModel k).hazard t = (1 - 1 / ((k + 2 : ℕ) : ℝ)) * (((k + 2 : ℕ) : ℝ) / t ^ 2 *
      (1 / 100 * Real.exp (((k + 2 : ℕ) : ℝ) / 10 * (1 - 1 / t)) +
        4 * Real.exp (2 * ((k + 2 : ℕ) : ℝ) * (1 - 1 / t))) / sumExp ((k + 2 : ℕ) : ℝ) t) := by
  have hs := sumExp_pos ((k + 2 : ℕ) : ℝ) t
  have e1 : Real.exp (((k + 2 : ℕ) : ℝ) / 10 * (1 - 1 / t)) =
      Real.exp (1 / 10 * (1 - 1 / t)) ^ (k + 2) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have e2 : Real.exp (2 * ((k + 2 : ℕ) : ℝ) * (1 - 1 / t)) =
      Real.exp (2 * (1 - 1 / t)) ^ (k + 2) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [numberModel, mixture_hazard (numberMixture k) (mem_unit_openSupport.2 ⟨h0, h1⟩), lowDist,
    highDist, expDist_f _ h0 h1, expDist_f _ h0 h1, expDist_F _ h0 h1, expDist_F _ h0 h1]
  rw [sumExp, e1, e2] at hs ⊢
  have p1 := Real.exp_pos (1 / 10 * (1 - 1 / t))
  have p2 := Real.exp_pos (2 * (1 - 1 / t))
  set a := Real.exp (1 / 10 * (1 - 1 / t))
  set b := Real.exp (2 * (1 - 1 / t))
  have hk : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
  rw [hk]
  have hk0 : (k : ℝ) + 2 ≠ 0 := by positivity
  have d1 : (1 / 10 / t ^ 2 * a * a ^ (k + 1) + 2 / t ^ 2 * b * b ^ (k + 1)) =
      1 / t ^ 2 * (1 / 10 * a ^ (k + 2) + 2 * b ^ (k + 2)) := by ring
  have d2 : (1 / 10 / t ^ 2 * a) ^ 2 * a ^ k + (2 / t ^ 2 * b) ^ 2 * b ^ k =
      1 / t ^ 4 * (1 / 100 * a ^ (k + 2) + 4 * b ^ (k + 2)) := by ring
  rw [d1, d2]
  have h2 : 1 / t ^ 2 * (1 / 10 * a ^ (k + 2) + 2 * b ^ (k + 2)) ≠ 0 := by positivity
  rw [div_eq_iff h2]
  field_simp
  ring

theorem continuousAt_hazard (k : ℕ) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ContinuousAt (numberModel k).hazard t := by
  have hs := (sumExp_pos ((k + 2 : ℕ) : ℝ) t).ne'
  have hc := (hasDerivAt_sumExp ((k + 2 : ℕ) : ℝ) h0.ne').continuousAt
  have h2 : t ^ 2 ≠ 0 := pow_ne_zero 2 h0.ne'
  have ht := h0.ne'
  refine ContinuousAt.congr_of_eventuallyEq (f := fun t => (1 - 1 / ((k + 2 : ℕ) : ℝ)) *
    (((k + 2 : ℕ) : ℝ) / t ^ 2 * (1 / 100 * Real.exp (((k + 2 : ℕ) : ℝ) / 10 * (1 - 1 / t)) +
      4 * Real.exp (2 * ((k + 2 : ℕ) : ℝ) * (1 - 1 / t))) / sumExp ((k + 2 : ℕ) : ℝ) t)) ?_ ?_
  · refine continuousAt_const.mul (ContinuousAt.div ?_ hc hs)
    fun_prop (disch := assumption)
  · filter_upwards [Ioo_mem_nhds h0 h1] with s hs
    exact numberModel_hazard k hs.1 hs.2

theorem numberModel_types {k : ℕ} {t : ℝ} (ht : t ∈ (numberModel k).types) : 0 < t ∧ t < 1 := by
  by_contra hc
  have h1 : (numberModel k).marg t = 0 := by
    rw [numberModel, mixture_marg, lowDist, highDist, expDist_f_out _ hc, expDist_f_out _ hc]
    ring
  exact absurd ht (by rw [SymmetricModel.mem_types, h1]; exact lt_irrefl _)

theorem numberModel_hazard_int (k : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    IntervalIntegrable (numberModel k).hazard volume a b := by
  refine ContinuousOn.intervalIntegrable fun t ht => ?_
  rw [Set.uIcc_of_le hab] at ht
  exact (continuousAt_hazard k (ha.trans_le ht.1) (ht.2.trans_lt hb)).continuousWithinAt

/-- **The regularity conditions hold.** -/
theorem numberModel_regular (k : ℕ) : (numberModel k).FirstPriceRegular where
  types _ ht := mixture_types (numberMixture k) ht
  cdf_pos _ ht := mixture_cdf_pos (numberMixture k) ht
  finite t _ := mixture_finiteAt (numberMixture k) t t
  hazard_int _ _ ha hab hb := numberModel_hazard_int k ha hab (numberModel_types hb).2

/-- **The closed form** `L(y | x) = (S(y) / S(x))^{(n-1)/n}` for `n = k + 2` bidders and
`0 < y ≤ x < 1`. -/
theorem numberModel_lossCdf (k : ℕ) {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) (hx : x < 1) :
    (numberModel k).lossCdf y x =
      lossWeight ((k + 2 : ℕ) : ℝ) y / lossWeight ((k + 2 : ℕ) : ℝ) x := by
  set n := ((k + 2 : ℕ) : ℝ) with hn
  have h1 : ∫ t in y..x, (numberModel k).hazard t =
      (1 - 1 / n) * Real.log (sumExp n x) - (1 - 1 / n) * Real.log (sumExp n y) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => (1 - 1 / n) * Real.log (sumExp n t)) (fun t ht => ?_)
      (numberModel_hazard_int k hy hyx hx)
    rw [Set.uIcc_of_le hyx] at ht
    have ht0 := hy.trans_le ht.1
    rw [numberModel_hazard k ht0 (ht.2.trans_lt hx)]
    exact ((hasDerivAt_sumExp n ht0.ne').log (sumExp_pos n t).ne').const_mul _
  rw [SymmetricModel.equation_6_7 hy hyx]
  change Real.exp (-∫ t in y..x, (numberModel k).hazard t) = _
  rw [h1, neg_sub, Real.exp_sub]
  rfl

/-! ### The equilibrium -/

/-- **`β⁽ⁿ⁾(x, r)`** for `n = k + 2` bidders and the reserve price `r = 1/2` (Krishna, p. 125). -/
noncomputable def numberBid (k : ℕ) (x : ℝ) : ℝ := reserveStrategy (numberModel k) (1 / 2) x

/-- The strategy is a symmetric equilibrium of the first-price auction, by Problem 8.1. -/
theorem problem_8_2_equilibrium (k : ℕ) :
    (numberModel k).IsSymmetricEq (firstPrice _ (1 / 2)) (numberBid k) := by
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have h2 : (1 / 2 : ℝ) ∈ closedSupport (numberModel k).ω := ⟨h0.le, EReal.coe_le_coe_iff.2 h1⟩
  exact (problem_8_1 (mixture_private (numberMixture k)) (numberModel_regular k) h0 h2).1

/-- The formula (8.4) in this example. -/
theorem numberBid_eq (k : ℕ) {x : ℝ} (hx : 1 / 2 ≤ x) (hx1 : x < 1) :
    numberBid k x = x - ∫ y in (1 / 2 : ℝ)..x, (numberModel k).lossCdf y x ∧
      numberBid k x = x - (∫ y in (1 / 2 : ℝ)..x, lossWeight ((k + 2 : ℕ) : ℝ) y) /
        lossWeight ((k + 2 : ℕ) : ℝ) x := by
  have hx0 : 0 < x := by linarith
  have h1 := (equation_8_4 (numberModel_regular k) (by norm_num : (0 : ℝ) < 1 / 2) hx
    (SymmetricModel.mem_bidDomain_of_types (numberModel_regular k)
      (mixture_types (numberMixture k) (mem_unit_openSupport.2 ⟨hx0, hx1⟩)))).1
  refine ⟨h1, h1.trans ?_⟩
  congr 1
  rw [← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [Set.uIcc_of_le hx] at hy
  exact numberModel_lossCdf k (by linarith [hy.1]) hy.2 hx1

end Krishna.Asymmetries
