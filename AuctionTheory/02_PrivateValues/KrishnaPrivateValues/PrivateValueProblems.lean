/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.StochasticOrders
import KrishnaPrivateValues.FirstPriceExamples
import KrishnaPrivateValues.RevenueComparison

/-!
# Problems 2.1-2.4

Krishna, *Auction Theory*, p. 25. Problem 2.5 is in `ResaleProblem`.

* `problem_2_1`: the power distribution. `problem_2_2`, `problem_2_2_revenue`: a Pareto
  distribution, with the expected revenues of both auctions computed directly.
* `problem_2_3_a`: reverse hazard rate dominance implies higher bids. `problem_2_3_b`: first-order
  stochastic dominance does not; in the example of the book the bids are lower for all values.
* `problem_2_4`: the mixture of a first-price and a second-price auction.
-/

namespace Krishna.PrivateValues

open MeasureTheory Filter Topology Krishna.Foundations Krishna.Foundations.ValueDist

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Problem 2.1 -/

/-- **Problem 2.1** (Krishna, p. 25): two bidders with values distributed as `F(x) = x^a` on
`[0, 1]`. The symmetric equilibrium of the first-price auction is `β(x) = a x / (1 + a)`, and it is
the only one in strictly increasing strategies with nonnegative bids. -/
theorem problem_2_1 (h2 : Fintype.card ι = 2) {a : ℝ} (ha : 0 < a) :
    (firstPrice ι 0).IsSymmetricEq (powerDist a ha) (fun x => a / (1 + a) * x) ∧
      ∀ β : ℝ → ℝ, StrictMonoOn β (Set.Icc 0 1) → (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ β x) →
        (firstPrice ι 0).IsSymmetricEq (powerDist a ha) β →
          ∀ x ∈ Set.Icc (0 : ℝ) 1, β x = a / (1 + a) * x := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hS : closedSupport (powerDist a ha).ω = Set.Icc 0 1 := closedSupport_coe 1
  have h1 : (firstPrice ι 0).IsSymmetricEq (powerDist a ha) (fun x => a / (1 + a) * x) := by
    have h := example_2_1_power (ι := ι) ha
    rw [h2] at h
    convert h using 3
    norm_num
    ring
  refine ⟨h1, fun β hβ h0 heq x hx => ?_⟩
  have hc : 0 < a / (1 + a) := by positivity
  rw [← hS] at hβ h0 hx
  rw [proposition_2_2_unique hβ h0 heq hx, ← proposition_2_2_unique (β := fun x => a / (1 + a) * x)
    (fun x _ y _ hxy => mul_lt_mul_of_pos_left hxy hc)
    (fun x hx => mul_nonneg hc.le hx.1) h1 hx]

/-! ### Problem 2.2 -/

theorem pareto_hasDerivAt (x : ℝ) (hx : x ∈ openSupport ⊤) :
    HasDerivAt (fun x : ℝ => 1 - 1 / (x + 1) ^ 2) (2 / (x + 1) ^ 3) x := by
  have h0 : x + 1 ≠ 0 := by linarith [hx.1]
  have h1 := ((hasDerivAt_const x (1 : ℝ)).fun_div (((hasDerivAt_id' x).add_const 1).fun_pow 2)
    (pow_ne_zero 2 h0)).const_sub 1
  refine h1.congr_deriv ?_
  field_simp
  ring

/-- The Pareto distribution `F(x) = 1 - (x + 1)^{-2}` on `[0, ∞)` of Problem 2.2. -/
noncomputable def paretoDist : ValueDist :=
  ofCDF ⊤ (by simp) (fun x => 1 - 1 / (x + 1) ^ 2) (fun x => 2 / (x + 1) ^ 3) pareto_hasDerivAt
    (fun x hx => by have := hx.1; positivity)
    (continuousOn_const.div (by fun_prop) fun x hx => by have := hx.1; positivity)
    (by
      have h : ContinuousAt (fun x : ℝ => 1 - 1 / (x + 1) ^ 2) 0 :=
        continuousAt_const.sub (continuousAt_const.div (by fun_prop) (by norm_num))
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds)
    (by
      rw [upperEnd_top]
      have h : Tendsto (fun x : ℝ => 1 / (x + 1) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp
          (tendsto_atTop_add_const_right _ _ tendsto_id))
      simpa using h.const_sub 1)

theorem paretoDist_ω : paretoDist.ω = ⊤ := rfl

theorem paretoDist_F {x : ℝ} (hx : 0 ≤ x) : paretoDist.F x = 1 - 1 / (x + 1) ^ 2 := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, paretoDist.F_zero]; norm_num
  · exact ofCDF_F _ _ _ _ _ ⟨h, EReal.coe_lt_top x⟩

theorem paretoDist_f {x : ℝ} (hx : 0 < x) : paretoDist.f x = 2 / (x + 1) ^ 3 :=
  ofCDF_f _ _ _ _ _ ⟨hx, EReal.coe_lt_top x⟩

theorem paretoDist_bid {x : ℝ} (hx : 0 ≤ x) : firstPriceBid paretoDist 2 x = x / (x + 2) := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, firstPriceBid_of_nonpos _ le_rfl le_rfl, zero_div]
  have h1 : ∫ t in (0 : ℝ)..x, paretoDist.F t = x + 1 / (x + 1) - 1 := by
    have h2 : ∀ t ∈ Set.uIcc 0 x, HasDerivAt (fun t : ℝ => t + 1 / (t + 1)) (paretoDist.F t) t := by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      have h0 : t + 1 ≠ 0 := by linarith [ht.1]
      refine ((hasDerivAt_id' t).fun_add ((hasDerivAt_const t (1 : ℝ)).fun_div
        ((hasDerivAt_id' t).add_const 1) h0)).congr_deriv ?_
      rw [paretoDist_F ht.1]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h2
      (paretoDist.F_continuous.intervalIntegrable _ _)]
    norm_num
  have h3 := firstPriceBid_F_mul paretoDist (N := 2) le_rfl hx
  simp only [show 2 - 1 = 1 from rfl, pow_one] at h3
  rw [h1] at h3
  have hF := paretoDist.F_pos h
  refine mul_left_cancel₀ hF.ne' ?_
  rw [h3, paretoDist_F hx]
  field_simp
  ring

/-- **Problem 2.2** (Krishna, p. 25), the equilibrium: with two bidders and the Pareto distribution
`F(x) = 1 - (x + 1)^{-2}` on `[0, ∞)`, the symmetric equilibrium of the first-price auction is
`β(x) = x / (x + 2)`. -/
theorem problem_2_2 (h2 : Fintype.card ι = 2) :
    (firstPrice ι 0).IsSymmetricEq paretoDist fun x => x / (x + 2) := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hN : 2 ≤ Fintype.card ι := h2.ge
  refine (proposition_2_2 (ι := ι) paretoDist).congr (firstPrice_isMeasurable 0)
    (firstPriceBid_monotone _ hN).measurable.aemeasurable fun x hx => ?_
  rw [h2]
  exact paretoDist_bid hx.1

/-- The integrals in Problem 2.2: both have the value `1/3`. -/
theorem pareto_integrals :
    ∫ y in Set.Ioi (0 : ℝ), 4 * y ^ 2 / (y + 1) ^ 5 = 1 / 3 ∧
      ∫ y in Set.Ioi (0 : ℝ), 4 * y / (y + 1) ^ 5 = 1 / 3 := by
  have hinv : ∀ n : ℕ, n ≠ 0 → Tendsto (fun y : ℝ => 1 / (y + 1) ^ n) atTop (𝓝 0) := fun n hn =>
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hn).comp
      (tendsto_atTop_add_const_right _ _ tendsto_id))
  have hd : ∀ n : ℕ, ∀ y : ℝ, 0 ≤ y →
      HasDerivAt (fun y : ℝ => 1 / (y + 1) ^ n) (-(n : ℝ) / (y + 1) ^ (n + 1)) y := by
    intro n y hy
    have h0 : y + 1 ≠ 0 := by linarith
    refine ((hasDerivAt_const y (1 : ℝ)).fun_div (((hasDerivAt_id' y).add_const 1).fun_pow n)
      (pow_ne_zero n h0)).congr_deriv ?_
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]
      field_simp
      ring
  constructor
  · have h1 : ∀ y ∈ Set.Ici (0 : ℝ), HasDerivAt (fun y : ℝ => -2 * (1 / (y + 1) ^ 2) +
        8 / 3 * (1 / (y + 1) ^ 3) - 1 * (1 / (y + 1) ^ 4)) (4 * y ^ 2 / (y + 1) ^ 5) y := by
      intro y hy
      have hy' : (0 : ℝ) ≤ y := hy
      have h0 : y + 1 ≠ 0 := by linarith
      refine ((((hd 2 y hy).const_mul (-2)).fun_add ((hd 3 y hy).const_mul (8 / 3))).fun_sub
        ((hd 4 y hy).const_mul 1)).congr_deriv ?_
      norm_num
      field_simp
      ring
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' h1 (l := -2 * 0 + 8 / 3 * 0 - 1 * 0)
      (fun y hy => by have : (0 : ℝ) < y := hy; positivity)
      ((((hinv 2 (by norm_num)).const_mul (-2)).add ((hinv 3 (by norm_num)).const_mul (8 / 3))).sub
        ((hinv 4 (by norm_num)).const_mul 1))]
    norm_num
  · have h1 : ∀ y ∈ Set.Ici (0 : ℝ), HasDerivAt (fun y : ℝ => -(4 / 3) * (1 / (y + 1) ^ 3) +
        1 * (1 / (y + 1) ^ 4)) (4 * y / (y + 1) ^ 5) y := by
      intro y hy
      have hy' : (0 : ℝ) ≤ y := hy
      have h0 : y + 1 ≠ 0 := by linarith
      refine (((hd 3 y hy).const_mul (-(4 / 3))).fun_add
        ((hd 4 y hy).const_mul 1)).congr_deriv ?_
      norm_num
      field_simp
      ring
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' h1 (l := -(4 / 3) * 0 + 1 * 0)
      (fun y hy => by have : (0 : ℝ) < y := hy; positivity)
      (((hinv 3 (by norm_num)).const_mul (-(4 / 3))).add
        ((hinv 4 (by norm_num)).const_mul 1))]
    norm_num

/-- **Problem 2.2** (Krishna, p. 25), "by direct computation": the expected revenue of the
first-price auction is `∫ β(y) f₁(y) dy = ∫ 4y²/(1 + y)⁵ dy`, that of the second-price auction is
`∫ y f₂(y) dy = ∫ 4y/(1 + y)⁵ dy`, and both are `1/3`. -/
theorem problem_2_2_revenue (h2 : Fintype.card ι = 2) :
    ((firstPrice ι 0).expRevenue (fun _ => paretoDist.law) (fun _ x => x / (x + 2)) =
        ∫ y in Set.Ioi (0 : ℝ), 4 * y ^ 2 / (y + 1) ^ 5 ∧
      (firstPrice ι 0).expRevenue (fun _ => paretoDist.law) (fun _ x => x / (x + 2)) = 1 / 3) ∧
    ((secondPrice ι 0).expRevenue (fun _ => paretoDist.law) (fun _ y => y) =
        ∫ y in Set.Ioi (0 : ℝ), 4 * y / (y + 1) ^ 5 ∧
      (secondPrice ι 0).expRevenue (fun _ => paretoDist.law) (fun _ y => y) = 1 / 3) := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hN : 2 ≤ Fintype.card ι := h2.ge
  have := paretoDist.isProbabilityMeasure_law
  have hSet : openSupport paretoDist.ω = Set.Ioi 0 := by
    rw [paretoDist_ω]
    ext x
    exact ⟨fun h => h.1, fun h => ⟨h, EReal.coe_lt_top x⟩⟩
  have h1 : (firstPrice ι 0).expRevenue (fun _ => paretoDist.law) (fun _ x => x / (x + 2)) =
      ∫ y in Set.Ioi (0 : ℝ), 4 * y ^ 2 / (y + 1) ^ 5 := by
    have h3 : (firstPrice ι 0).expRevenue (fun _ => paretoDist.law) (fun _ x => x / (x + 2)) =
        ∫ y, firstPriceBid paretoDist 2 (orderStat 1 y)
          ∂(Measure.pi fun _ : ι => paretoDist.law) := by
      refine integral_congr_ae ((ae_values_mem paretoDist).mono fun y hy => ?_)
      have h4 := (revenue_at_values paretoDist hy).1
      rw [h2] at h4
      beta_reduce
      rw [← h4]
      simp only [fun j => paretoDist_bid (hy j).1.le]
    have h5 := integral_map (μ := Measure.pi fun _ : ι => paretoDist.law)
      (measurable_orderStat 1).aemeasurable
      (firstPriceBid_continuous paretoDist (N := 2) le_rfl).measurable.aestronglyMeasurable
    rw [h3, ← h5, map_orderStat_pi paretoDist.law rfl 1, h2,
      ← highestDist_law paretoDist (show 1 ≤ 2 by norm_num), integral_law_openSupport]
    change ∫ x in openSupport paretoDist.ω, _ * highestPDF paretoDist 2 x = _
    rw [hSet]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : (0 : ℝ) < y := hy
    simp only [highestPDF, paretoDist_bid hy0.le, paretoDist_F hy0.le, paretoDist_f hy0]
    norm_num
    field_simp
    ring
  have h6 : (secondPrice ι 0).expRevenue (fun _ => paretoDist.law) (fun _ y => y) =
      ∫ y in Set.Ioi (0 : ℝ), 4 * y / (y + 1) ^ 5 := by
    have hD : HasFiniteRevenue paretoDist (Fintype.card ι) := by
      rw [h2]
      refine paretoDist.f_int.mono' (((measurable_id.mul (measurable_const.sub
        paretoDist.F_continuous.measurable)).mul (measurable_highestPDF _ _)).aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      have h1 : highestPDF paretoDist (2 - 1) y = paretoDist.f y := by simp [highestPDF]
      change ‖y * (1 - paretoDist.F y) * highestPDF paretoDist (2 - 1) y‖ ≤ paretoDist.f y
      rw [h1, norm_mul, Real.norm_eq_abs (paretoDist.f y), abs_of_nonneg (paretoDist.f_nonneg y)]
      rcases le_or_gt 0 y with h | h
      · refine mul_le_of_le_one_left (paretoDist.f_nonneg y) ?_
        have h3 : y * (1 - paretoDist.F y) = y / (y + 1) ^ 2 := by rw [paretoDist_F h]; ring
        rw [h3, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by positivity)]
        nlinarith
      · rw [paretoDist.f_zero y (Or.inl h), mul_zero]
    obtain ⟨-, h7, -, h8⟩ := equation_2_7 (ι := ι) hD
    rw [h7, h8, h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : (0 : ℝ) < y := hy
    simp only [equation_C_5 paretoDist (show 2 ≤ 2 from le_rfl), highestPDF,
      paretoDist_F hy0.le, paretoDist_f hy0]
    norm_num
    field_simp
    ring
  exact ⟨⟨h1, h1.trans pareto_integrals.1⟩, h6, h6.trans pareto_integrals.2⟩

/-! ### Problem 2.3 -/

/-- If the reverse hazard rate of `F*` is higher than that of `F`, the ratio `F*/F` increases. -/
theorem ratio_monotone {D E : ValueDist} {x : ℝ} (hx : x ∈ closedSupport D.ω)
    (hx' : x ∈ closedSupport E.ω) :
    ((∀ z ∈ Set.Ioo 0 x, D.reverseHazardRate z ≤ E.reverseHazardRate z) →
        ∀ y ∈ Set.Ioc 0 x, E.F y * D.F x ≤ D.F y * E.F x) ∧
      ((∀ z ∈ Set.Ioo 0 x, D.reverseHazardRate z < E.reverseHazardRate z) →
        ∀ y ∈ Set.Ioo 0 x, E.F y * D.F x < D.F y * E.F x) := by
  have hc : ContinuousOn (fun t => E.F t / D.F t) (Set.Ioc 0 x) :=
    E.F_continuous.continuousOn.div D.F_continuous.continuousOn fun t ht => (D.F_pos ht.1).ne'
  have hd : ∀ z ∈ Set.Ioo 0 x, HasDerivAt (fun t => E.F t / D.F t)
      (E.F z / D.F z * (E.reverseHazardRate z - D.reverseHazardRate z)) z := by
    intro z hz
    have h1 : z ∈ openSupport D.ω := ⟨hz.1, (EReal.coe_lt_coe_iff.2 hz.2).trans_le hx.2⟩
    have h2 : z ∈ openSupport E.ω := ⟨hz.1, (EReal.coe_lt_coe_iff.2 hz.2).trans_le hx'.2⟩
    have h3 := D.F_pos hz.1
    have h4 := E.F_pos hz.1
    refine ((E.hasDerivAt_F h2).fun_div (D.hasDerivAt_F h1) h3.ne').congr_deriv ?_
    rw [reverseHazardRate, reverseHazardRate]
    field_simp
  constructor
  · intro h y hy
    have h1 : MonotoneOn (fun t => E.F t / D.F t) (Set.Ioc 0 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 x) hc (fun z hz => ?_) fun z hz => ?_
      · rw [interior_Ioc] at hz
        exact (hd z hz).differentiableAt.differentiableWithinAt
      · rw [interior_Ioc] at hz
        rw [(hd z hz).deriv]
        exact mul_nonneg (div_nonneg (E.F_nonneg z) (D.F_nonneg z)) (sub_nonneg.2 (h z hz))
    have h2 := h1 hy ⟨hy.1.trans_le hy.2, le_rfl⟩ hy.2
    rw [div_le_div_iff₀ (D.F_pos hy.1) (D.F_pos (hy.1.trans_le hy.2))] at h2
    linarith
  · intro h y hy
    have h1 : StrictMonoOn (fun t => E.F t / D.F t) (Set.Ioc 0 x) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioc 0 x) hc fun z hz => ?_
      rw [interior_Ioc] at hz
      rw [(hd z hz).deriv]
      exact mul_pos (div_pos (E.F_pos hz.1) (D.F_pos hz.1)) (sub_pos.2 (h z hz))
    have h2 := h1 ⟨hy.1, hy.2.le⟩ ⟨hy.1.trans hy.2, le_rfl⟩ hy.2
    rw [div_lt_div_iff₀ (D.F_pos hy.1) (D.F_pos (hy.1.trans hy.2))] at h2
    linarith

/-- The comparison of equilibrium bids behind Problem 2.3, in weak and in strict form. -/
theorem firstPriceBid_le_of_reverseHazardRate {D E : ValueDist} {N : ℕ} (hN : 2 ≤ N) {x : ℝ}
    (hx : x ∈ closedSupport D.ω) (hx' : x ∈ closedSupport E.ω) :
    ((∀ z ∈ Set.Ioo 0 x, D.reverseHazardRate z ≤ E.reverseHazardRate z) →
        firstPriceBid D N x ≤ firstPriceBid E N x) ∧
      (0 < x → (∀ z ∈ Set.Ioo 0 x, D.reverseHazardRate z < E.reverseHazardRate z) →
        firstPriceBid D N x < firstPriceBid E N x) := by
  have hm : N - 1 ≠ 0 := by omega
  have hc : ∀ G : ValueDist, Continuous fun y => G.F y ^ (N - 1) / G.F x ^ (N - 1) := fun G =>
    (G.F_continuous.pow _).div_const _
  have hle : (∀ z ∈ Set.Ioo 0 x, D.reverseHazardRate z ≤ E.reverseHazardRate z) →
      0 < x → ∀ y ∈ Set.Icc 0 x,
      E.F y ^ (N - 1) / E.F x ^ (N - 1) ≤ D.F y ^ (N - 1) / D.F x ^ (N - 1) := by
    intro h hx0 y hy
    have h3 := D.F_pos hx0
    have h4 := E.F_pos hx0
    rcases hy.1.eq_or_lt with h0 | h0
    · rw [← h0, E.F_zero, D.F_zero, zero_pow hm, zero_div, zero_div]
    · rw [div_le_div_iff₀ (pow_pos h4 _) (pow_pos h3 _), ← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (E.F_nonneg y) h3.le)
        ((ratio_monotone hx hx').1 h y ⟨h0, hy.2⟩) _
  constructor
  · intro h
    rcases hx.1.eq_or_lt with h0 | h0
    · rw [← h0, firstPriceBid_of_nonpos D hN le_rfl, firstPriceBid_of_nonpos E hN le_rfl]
    · rw [firstPriceBid_eq_sub D hN h0, firstPriceBid_eq_sub E hN h0]
      exact sub_le_sub_left (intervalIntegral.integral_mono_on h0.le
        ((hc E).intervalIntegrable _ _) ((hc D).intervalIntegrable _ _) (hle h h0)) x
  · intro h0 h
    rw [firstPriceBid_eq_sub D hN h0, firstPriceBid_eq_sub E hN h0]
    refine sub_lt_sub_left (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      h0 (hc E).continuousOn (hc D).continuousOn
      (fun y hy => hle (fun z hz => (h z hz).le) h0 y ⟨hy.1.le, hy.2⟩)
      ⟨x / 2, ⟨by linarith, by linarith⟩, ?_⟩) x
    have h3 := D.F_pos h0
    have h4 := E.F_pos h0
    rw [div_lt_div_iff₀ (pow_pos h4 _) (pow_pos h3 _), ← mul_pow, ← mul_pow]
    exact pow_lt_pow_left₀ ((ratio_monotone hx hx').2 h (x / 2) ⟨by linarith, by linarith⟩)
      (mul_nonneg (E.F_nonneg _) h3.le) hm

/-- **Problem 2.3a** (Krishna, p. 25): if `F*` dominates `F` in terms of the reverse hazard rate,
then `β*(x) ≥ β(x)` for all `x ∈ [0, ω]`. The supports satisfy `ω ≤ ω*`, which the comparison of the
rates on all of `(0, ω)` implies (`problem_2_3_a_support`). -/
theorem problem_2_3_a {D Dstar : ValueDist} (hω : D.ω ≤ Dstar.ω)
    (h : Dstar.ReverseHazardRateDominates D) {N : ℕ} (hN : 2 ≤ N) :
    ∀ x ∈ closedSupport D.ω, firstPriceBid D N x ≤ firstPriceBid Dstar N x := fun _ hx =>
  (firstPriceBid_le_of_reverseHazardRate hN hx ⟨hx.1, hx.2.trans hω⟩).1 fun z hz =>
    h z ⟨hz.1, (EReal.coe_lt_coe_iff.2 hz.2).trans_le (hx.2.trans hω)⟩

/-- If the reverse hazard rate of `F*` is at least that of `F` at all interior points of the
support of `F`, then `ω ≤ ω*`. -/
theorem problem_2_3_a_support {D Dstar : ValueDist}
    (h : ∀ z ∈ openSupport D.ω, D.reverseHazardRate z ≤ Dstar.reverseHazardRate z) :
    D.ω ≤ Dstar.ω := by
  by_contra hlt
  push Not at hlt
  obtain ⟨z, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  have h0 : 0 < z := by
    have := Dstar.ω_pos.trans h1
    exact_mod_cast this
  have h3 := h z ⟨h0, h2⟩
  have h4 : Dstar.reverseHazardRate z = 0 := by
    rw [reverseHazardRate, Dstar.f_zero z (Or.inr h1), zero_div]
  linarith [D.reverseHazardRate_pos ⟨h0, h2⟩]

/-- The quadratic distribution functions `F(x) = 3x - c x²` of Problem 2.3b, on `[0, w]` where
`F(w) = 1`. -/
noncomputable def quadraticDist (c w : ℝ) (hw : 0 < w) (hc : 0 < c) (h1 : 3 * w - c * w ^ 2 = 1)
    (h2 : 2 * c * w < 3) : ValueDist :=
  ofCDF (w : EReal) (by exact_mod_cast hw) (fun x => 3 * x - c * x ^ 2) (fun x => 3 - 2 * c * x)
    (fun x _ => (((hasDerivAt_id' x).const_mul 3).fun_sub
      (((hasDerivAt_id' x).fun_pow 2).const_mul c)).congr_deriv (by norm_num; ring))
    (fun x hx => by
      rw [openSupport_coe] at hx
      nlinarith [hx.2])
    (by fun_prop)
    (by
      have h : Continuous fun x : ℝ => 3 * x - c * x ^ 2 := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds)
    (by
      have h : Continuous fun x : ℝ => 3 * x - c * x ^ 2 := by fun_prop
      rw [upperEnd_coe]
      simpa [h1] using (h.tendsto w).mono_left nhdsWithin_le_nhds)

theorem quadraticDist_facts {c w : ℝ} (hw : 0 < w) (hc : 0 < c) (h1 : 3 * w - c * w ^ 2 = 1)
    (h2 : 2 * c * w < 3) :
    (quadraticDist c w hw hc h1 h2).ω = w ∧
      (∀ x ∈ Set.Icc 0 w, (quadraticDist c w hw hc h1 h2).F x = 3 * x - c * x ^ 2) ∧
      (∀ x ∈ Set.Ioo 0 w, (quadraticDist c w hw hc h1 h2).reverseHazardRate x =
        (3 - 2 * c * x) / (3 * x - c * x ^ 2)) ∧
      ∀ x ∈ Set.Ioc 0 w, firstPriceBid (quadraticDist c w hw hc h1 h2) 2 x =
        x * (9 - 4 * c * x) / (6 * (3 - c * x)) := by
  have hF : ∀ x ∈ Set.Icc 0 w, (quadraticDist c w hw hc h1 h2).F x = 3 * x - c * x ^ 2 := by
    intro x hx
    rcases hx.1.eq_or_lt with h | h
    · rw [← h, F_zero]; ring
    rcases hx.2.eq_or_lt with h' | h'
    · rw [h', h1]; exact F_eq_one _ le_rfl
    · exact ofCDF_F _ _ _ _ _ ⟨h, EReal.coe_lt_coe_iff.2 h'⟩
  refine ⟨rfl, hF, fun x hx => ?_, fun x hx => ?_⟩
  · rw [reverseHazardRate, hF x ⟨hx.1.le, hx.2.le⟩]
    congr 1
    exact ofCDF_f _ _ _ _ _ ⟨hx.1, EReal.coe_lt_coe_iff.2 hx.2⟩
  · have h3 : ∫ t in (0 : ℝ)..x, (quadraticDist c w hw hc h1 h2).F t =
        3 / 2 * x ^ 2 - c / 3 * x ^ 3 := by
      have h4 : ∀ t ∈ Set.uIcc 0 x, HasDerivAt (fun t : ℝ => 3 / 2 * t ^ 2 - c / 3 * t ^ 3)
          ((quadraticDist c w hw hc h1 h2).F t) t := by
        intro t ht
        rw [Set.uIcc_of_le hx.1.le] at ht
        rw [hF t ⟨ht.1, ht.2.trans hx.2⟩]
        exact (((hasDerivAt_id' t).fun_pow 2 |>.const_mul (3 / 2)).fun_sub
          (((hasDerivAt_id' t).fun_pow 3).const_mul (c / 3))).congr_deriv (by norm_num; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h4
        ((quadraticDist c w hw hc h1 h2).F_continuous.intervalIntegrable _ _)]
      ring
    have h5 := firstPriceBid_F_mul (quadraticDist c w hw hc h1 h2) (N := 2) le_rfl hx.1.le
    simp only [show 2 - 1 = 1 from rfl, pow_one] at h5
    have hpos := (quadraticDist c w hw hc h1 h2).F_pos hx.1
    rw [h3] at h5
    rw [hF x ⟨hx.1.le, hx.2⟩] at h5 hpos
    refine mul_left_cancel₀ hpos.ne' (h5.trans ?_)
    have h6 : 0 < 3 - c * x := by
      have h7 : 3 * x - c * x ^ 2 = x * (3 - c * x) := by ring
      rw [h7] at hpos
      exact (mul_pos_iff_of_pos_left hx.1).1 hpos
    rw [mul_div_assoc', eq_div_iff (mul_ne_zero (by norm_num) h6.ne')]
    ring

/-- **Problem 2.3b** (Krishna, p. 25): first-order stochastic dominance is not sufficient for higher
bids. Let `F(x) = 3x - x²` on `[0, (3 - √5)/2]` and `F*(x) = 3x - 2x²` on `[0, 1/2]`. Both are
distribution functions and `F*` first-order stochastically dominates `F`, but `β*(x) < β(x)` for all
`x ∈ (0, ω]`, whatever the number of bidders. For two bidders `β(x) = x (9 - 4x) / (6 (3 - x))` and
`β*(x) = x (9 - 8x) / (6 (3 - 2x))`. -/
theorem problem_2_3_b : ∃ D Dstar : ValueDist,
    D.ω = (((3 - √5) / 2 : ℝ) : EReal) ∧ Dstar.ω = ((1 / 2 : ℝ) : EReal) ∧
      (∀ x ∈ Set.Icc 0 ((3 - √5) / 2), D.F x = 3 * x - x ^ 2) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), Dstar.F x = 3 * x - 2 * x ^ 2) ∧
      Dstar.FirstOrderDominates D ∧
      (∀ N, 2 ≤ N → ∀ x ∈ Set.Ioc 0 ((3 - √5) / 2),
        firstPriceBid Dstar N x < firstPriceBid D N x) ∧
      ∀ x ∈ Set.Ioc 0 ((3 - √5) / 2),
        firstPriceBid D 2 x = x * (9 - 4 * x) / (6 * (3 - x)) ∧
        firstPriceBid Dstar 2 x = x * (9 - 8 * x) / (6 * (3 - 2 * x)) := by
  have hs : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs2 : 2 < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs3 : √5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
  set w := (3 - √5) / 2 with hwdef
  have hw : 0 < w := by linarith
  have hw2 : w < 1 / 2 := by linarith
  have e1 : 3 * w - 1 * w ^ 2 = 1 := by rw [hwdef]; nlinarith
  have e2 : 2 * 1 * w < 3 := by linarith
  have e3 : (3 : ℝ) * (1 / 2) - 2 * (1 / 2) ^ 2 = 1 := by norm_num
  have e4 : (2 : ℝ) * 2 * (1 / 2) < 3 := by norm_num
  obtain ⟨a1, a2, a3, a4⟩ := quadraticDist_facts hw one_pos e1 e2
  obtain ⟨b1, b2, b3, b4⟩ := quadraticDist_facts (by norm_num : (0 : ℝ) < 1 / 2) two_pos e3 e4
  refine ⟨quadraticDist 1 w hw one_pos e1 e2,
    quadraticDist 2 (1 / 2) (by norm_num) two_pos e3 e4, a1, b1,
    fun x hx => by rw [a2 x hx, one_mul], b2, fun z => ?_, fun N hN x hx => ?_, fun x hx => ?_⟩
  · rcases le_or_gt z 0 with h | h
    · rw [F_eq_zero _ h]; exact F_nonneg _ _
    rcases le_or_gt z w with h' | h'
    · rw [a2 z ⟨h.le, h'⟩, b2 z ⟨h.le, h'.trans hw2.le⟩]
      nlinarith [sq_nonneg z]
    · rw [(quadraticDist 1 w hw one_pos e1 e2).F_eq_one (EReal.coe_le_coe_iff.2 h'.le)]
      exact F_le_one _ _
  · refine (firstPriceBid_le_of_reverseHazardRate hN ⟨hx.1.le, ?_⟩ ⟨hx.1.le, ?_⟩).2 hx.1
      fun z hz => ?_
    · exact EReal.coe_le_coe_iff.2 (hx.2.trans hw2.le)
    · exact EReal.coe_le_coe_iff.2 hx.2
    · have hz1 : z < w := hz.2.trans_le hx.2
      rw [a3 z ⟨hz.1, hz1⟩, b3 z ⟨hz.1, hz1.trans hw2⟩]
      have h3 : 0 < 3 * z - 2 * z ^ 2 := by nlinarith [hz.1]
      have h4 : 0 < 3 * z - 1 * z ^ 2 := by nlinarith [hz.1]
      rw [div_lt_div_iff₀ h3 h4]
      nlinarith [hz.1, mul_pos hz.1 hz.1]
  · rw [a4 x hx, b4 x ⟨hx.1, hx.2.trans hw2.le⟩]
    constructor <;> ring

/-! ### Problem 2.4 -/

/-- The distribution with the distribution function `F(x)^k` for a real `k > 0`. -/
theorem exists_powerCDF (D : ValueDist) {k : ℝ} (hk : 0 < k) : ∃ E : ValueDist, E.ω = D.ω ∧
    (∀ x, 0 ≤ x → E.F x = D.F x ^ k) ∧
    ∀ x ∈ openSupport D.ω, E.f x = k * D.F x ^ (k - 1) * D.f x := by
  have hd : ∀ x ∈ openSupport D.ω, HasDerivAt (fun x => D.F x ^ k)
      (k * D.F x ^ (k - 1) * D.f x) x := fun x hx =>
    ((D.hasDerivAt_F hx).rpow_const (Or.inl (D.F_pos hx.1).ne')).congr_deriv (by ring)
  have hpos : ∀ x ∈ openSupport D.ω, 0 < k * D.F x ^ (k - 1) * D.f x := fun x hx =>
    mul_pos (mul_pos hk (Real.rpow_pos_of_pos (D.F_pos hx.1) _)) (D.f_pos_of_mem hx)
  have hcont : ContinuousOn (fun x => k * D.F x ^ (k - 1) * D.f x) (openSupport D.ω) :=
    (continuousOn_const.mul (D.F_continuous.continuousOn.rpow_const fun x hx =>
      Or.inl (D.F_pos hx.1).ne')).mul D.f_continuousOn
  have h0 : Tendsto (fun x => D.F x ^ k) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuous_rpow_const hk.le).tendsto 0).comp D.F_tendsto_zero
    rwa [Real.zero_rpow hk.ne'] at h
  have h1 : Tendsto (fun x => D.F x ^ k) (upperEnd D.ω) (𝓝 1) := by
    have h := ((Real.continuous_rpow_const hk.le).tendsto 1).comp D.F_tendsto_upperEnd
    rwa [Real.one_rpow] at h
  refine ⟨ofCDF D.ω D.ω_pos _ _ hd hpos hcont h0 h1, rfl, fun x hx => ?_,
    fun x hx => ofCDF_f hd hpos hcont h0 h1 hx⟩
  rcases hx.eq_or_lt with h | h
  · rw [← h, F_zero, D.F_zero, Real.zero_rpow hk.ne']
  rcases lt_or_ge (x : EReal) D.ω with h' | h'
  · exact ofCDF_F hd hpos hcont h0 h1 ⟨h, h'⟩
  · rw [F_eq_one _ (show (ofCDF D.ω D.ω_pos _ _ hd hpos hcont h0 h1).ω ≤ x from h'),
      D.F_eq_one h', Real.one_rpow]

variable (ι) in
/-- The auction of **Problem 2.4** (Krishna, p. 25): the highest bidder wins and pays
`α b_i + (1 - α) max_{j ≠ i} b_j`. A negative bid means staying out, so negative rival bids do not
reduce the payment. -/
noncomputable def mixedAuction (α : ℝ) : Format ι where
  reserve := 0
  payWin b i := α * b i + (1 - α) * max 0 (highestRival b i)
  payLose _ _ := 0

/-- The equilibrium strategy of Problem 2.4: `β(x) = x - ∫₀ˣ (F(y)/F(x))^{(N-1)/α} dy`. -/
noncomputable def mixedBid (D : ValueDist) (N : ℕ) (α x : ℝ) : ℝ :=
  x - ∫ y in (0 : ℝ)..x, (D.F y / D.F x) ^ (((N : ℝ) - 1) / α)

/-- The strategy is a conditional expectation: `β(x) = E[Z | Z < x]`, where `Z` has the distribution
function `F^{(N-1)/α}`. -/
theorem mixedBid_eq (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα : 0 < α) :
    ∃ E : ValueDist, E.ω = D.ω ∧ (∀ x, 0 ≤ x → E.F x = D.F x ^ (((N : ℝ) - 1) / α)) ∧
      (∀ x ∈ openSupport D.ω, E.f x =
        ((N : ℝ) - 1) / α * D.F x ^ (((N : ℝ) - 1) / α - 1) * D.f x) ∧
      ∀ x, 0 ≤ x → mixedBid D N α x = firstPriceBid E 2 x := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hk : 0 < ((N : ℝ) - 1) / α := div_pos (by linarith) hα
  obtain ⟨E, h1, h2, h3⟩ := exists_powerCDF D hk
  refine ⟨E, h1, h2, h3, fun x hx => ?_⟩
  rcases hx.eq_or_lt with h | h
  · rw [← h, firstPriceBid_of_nonpos _ le_rfl le_rfl]; simp [mixedBid]
  · rw [firstPriceBid_eq_sub E le_rfl h, mixedBid]
    congr 1
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hx] at hy
    simp only [show 2 - 1 = 1 from rfl, pow_one]
    rw [h2 y hy.1, h2 x hx, Real.div_rpow (D.F_nonneg y) (D.F_nonneg x)]

/-- The expected payment: `α G(z) β(z) + (1 - α) ∫₀ᶻ β(y) g(y) dy = ∫₀ᶻ y g(y) dy`. -/
theorem mixedBid_payment (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα : 0 < α) {z : ℝ}
    (hz : z ∈ closedSupport D.ω) :
    α * (D.F z ^ (N - 1) * mixedBid D N α z) +
        (1 - α) * ∫ y in (0 : ℝ)..z, mixedBid D N α y * highestPDF D (N - 1) y =
      ∫ y in (0 : ℝ)..z, y * highestPDF D (N - 1) y := by
  obtain ⟨E, hω, hF, hf, hb⟩ := mixedBid_eq D hN hα
  have hβc := firstPriceBid_continuous E (N := 2) le_rfl
  have hgi : Integrable (highestPDF D (N - 1)) := (highestPDF_integrable D (by omega)).1
  have hcongr : ∫ y in (0 : ℝ)..z, mixedBid D N α y * highestPDF D (N - 1) y =
      ∫ y in (0 : ℝ)..z, firstPriceBid E 2 y * highestPDF D (N - 1) y := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hz.1] at hy
    simp only [hb y hy.1]
  rw [hcongr, hb z hz.1]
  have i1 : ∀ a b, IntervalIntegrable (fun y => firstPriceBid E 2 y * highestPDF D (N - 1) y)
      volume a b := fun a b => (hgi.intervalIntegrable).continuousOn_mul hβc.continuousOn
  have i2 := intervalIntegrable_id_mul_highestPDF D hN
  set φ : ℝ → ℝ := fun t => α * (D.F t ^ (N - 1) * firstPriceBid E 2 t) +
    (1 - α) * (∫ y in (0 : ℝ)..t, firstPriceBid E 2 y * highestPDF D (N - 1) y) -
      ∫ y in (0 : ℝ)..t, y * highestPDF D (N - 1) y with hφ
  have hφc : Continuous φ :=
    ((continuous_const.mul ((D.F_continuous.pow _).mul hβc)).add (continuous_const.mul
      (intervalIntegral.continuous_primitive i1 0))).sub
        (intervalIntegral.continuous_primitive i2 0)
  have hd : ∀ t ∈ Set.Ioo 0 z, HasDerivAt φ 0 t := by
    intro t ht
    have htS : t ∈ openSupport D.ω := ⟨ht.1, (EReal.coe_lt_coe_iff.2 ht.2).trans_le hz.2⟩
    have hgc : ContinuousAt (highestPDF D (N - 1)) t :=
      (continuousAt_const.mul (D.F_continuous.continuousAt.pow _)).mul
        (D.f_continuousOn.continuousAt ((isOpen_openSupport D.ω).mem_nhds htS))
    have h1 := (firstPriceBid_hasDerivAt E (N := 2) le_rfl (x := t) (by rw [hω]; exact htS)).1
    have h2 := hasDerivAt_F_pow D (N - 1) htS
    have h3 := intervalIntegral.integral_hasDerivAt_right (i1 0 t)
      ((hβc.measurable.mul (measurable_highestPDF D _)).aestronglyMeasurable
        |>.stronglyMeasurableAtFilter) (hβc.continuousAt.mul hgc)
    have h4 := intervalIntegral.integral_hasDerivAt_right (i2 0 t)
      ((measurable_id.mul (measurable_highestPDF D _)).aestronglyMeasurable
        |>.stronglyMeasurableAtFilter) (continuousAt_id.mul hgc)
    refine ((((h2.fun_mul h1).const_mul α).fun_add (h3.const_mul (1 - α))).fun_sub
      h4).congr_deriv ?_
    have hFt := D.F_pos ht.1
    have hFk : 0 < D.F t ^ (((N : ℝ) - 1) / α) := Real.rpow_pos_of_pos hFt _
    have h5 : highestPDF E (2 - 1) t / E.F t ^ (2 - 1) =
        ((N : ℝ) - 1) / α * D.f t / D.F t := by
      simp only [highestPDF, show 2 - 1 = 1 from rfl, pow_one, Nat.sub_self, pow_zero, Nat.cast_one]
      rw [hf t htS, hF t ht.1.le, Real.rpow_sub_one hFt.ne']
      field_simp
    have h6 : highestPDF E (2 - 1) t * (t - firstPriceBid E 2 t) / E.F t ^ (2 - 1) =
        ((N : ℝ) - 1) / α * D.f t / D.F t * (t - firstPriceBid E 2 t) := by
      rw [← h5]; ring
    have h7 : highestPDF D (N - 1) t = ((N : ℝ) - 1) * D.F t ^ (N - 1) / D.F t * D.f t := by
      have h8 : D.F t ^ (N - 1) = D.F t ^ (N - 1 - 1) * D.F t := by
        rw [← pow_succ]; congr 1; omega
      rw [highestPDF, h8, Nat.cast_sub (by omega)]
      field_simp
      norm_num [mul_comm]
    rw [h6, h7]
    field_simp
    ring
  have h0 : φ 0 = 0 := by
    simp [hφ, firstPriceBid_of_nonpos E (N := 2) le_rfl (le_refl (0 : ℝ))]
  have h1 : MonotoneOn φ (Set.Icc 0 z) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 z) hφc.continuousOn
      (fun t ht => by
        rw [interior_Icc] at ht
        exact (hd t ht).differentiableAt.differentiableWithinAt)
      fun t ht => by rw [interior_Icc] at ht; rw [(hd t ht).deriv]
  have h2 : AntitoneOn φ (Set.Icc 0 z) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 z) hφc.continuousOn
      (fun t ht => by
        rw [interior_Icc] at ht
        exact (hd t ht).differentiableAt.differentiableWithinAt)
      fun t ht => by rw [interior_Icc] at ht; rw [(hd t ht).deriv]
  have h3 : φ z = 0 := le_antisymm
    ((h2 ⟨le_rfl, hz.1⟩ ⟨hz.1, le_rfl⟩ hz.1).trans h0.le)
    (h0.ge.trans (h1 ⟨le_rfl, hz.1⟩ ⟨hz.1, le_rfl⟩ hz.1))
  simp only [hφ] at h3
  linarith

/-- **Problem 2.4** (Krishna, p. 25): the strategy `β(x) = x - ∫₀ˣ (F(y)/F(x))^{(N-1)/α} dy` is a
symmetric equilibrium of the mixture of a first-price and a second-price auction with weight
`α ∈ (0, 1]`. It is strictly increasing, `0 < β(x) < x` for `x > 0`, and for `α = 1` it is the
strategy (2.4) of the first-price auction. The expected payments are the same as in the first-price
and in the second-price auction. -/
theorem problem_2_4 [Nontrivial ι] (D : ValueDist) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    (mixedAuction ι α).IsSymmetricEq D (mixedBid D (Fintype.card ι) α) ∧
      StrictMonoOn (mixedBid D (Fintype.card ι) α) (closedSupport D.ω) ∧
      (∀ x, 0 < x → mixedBid D (Fintype.card ι) α x ∈ Set.Ioo 0 x) ∧
      (∀ x, 0 < x → mixedBid D (Fintype.card ι) 1 x = firstPriceBid D (Fintype.card ι) x) ∧
      ∀ i, ∀ x ∈ closedSupport D.ω, (mixedAuction ι α).interimPayment (fun _ => D.law)
        (fun _ => mixedBid D (Fintype.card ι) α) i (mixedBid D (Fintype.card ι) α x) =
          (secondPrice ι 0).interimPayment (fun _ => D.law) (fun _ y => y) i x := by
  have := D.isProbabilityMeasure_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  obtain ⟨E, hω, -, -, hb⟩ := mixedBid_eq D hN hα
  set β := mixedBid D (Fintype.card ι) α with hβdef
  have hβ : StrictMonoOn β (closedSupport D.ω) := by
    have h := firstPriceBid_strictMonoOn E (N := 2) le_rfl
    rw [hω] at h
    intro x hx y hy hxy
    rw [hb x hx.1, hb y hy.1]
    exact h hx hy hxy
  have hβ0 : ∀ x, 0 ≤ x → 0 ≤ β x := fun x hx => by
    rw [hb x hx]; exact firstPriceBid_nonneg E le_rfl x
  have hβm := aemeasurable_of_monotoneOn hβ.monotoneOn
  have hA : (mixedAuction ι α).IsMeasurable :=
    ⟨fun i => by
      have h : Measurable fun b : ι → ℝ => highestRival b i := measurable_highestRival i
      change Measurable fun b : ι → ℝ => α * b i + (1 - α) * max 0 (highestRival b i)
      fun_prop,
      fun _ => measurable_const⟩
  have hpayment : ∀ (b : ι → ℝ) i, (mixedAuction ι α).payment b i =
      winProb 0 b i * (α * b i + (1 - α) * max 0 (highestRival b i)) := fun b i => by
    simp only [Format.payment, mixedAuction, mul_zero, add_zero]
  have hbound : ∀ (b : ι → ℝ) i, 0 ≤ (mixedAuction ι α).payment b i ∧
      (mixedAuction ι α).payment b i ≤ |b i| := by
    intro b i
    rw [hpayment]
    by_cases h : i ∈ winners 0 b
    · have h1 := highestRival_le_of_mem_winners h
      have h3 := reserve_le_of_mem_winners h
      have hm : 0 ≤ max 0 (highestRival b i) := le_max_left _ _
      have hm' : max 0 (highestRival b i) ≤ b i := max_le h3 h1
      have h4 : 0 ≤ α * b i + (1 - α) * max 0 (highestRival b i) :=
        add_nonneg (mul_nonneg hα.le h3) (mul_nonneg (by linarith) hm)
      refine ⟨mul_nonneg (winProb_nonneg _ _ _) h4, ?_⟩
      rw [abs_of_nonneg h3]
      exact (mul_le_of_le_one_left h4 (winProb_le_one _ _ _)).trans (by nlinarith)
    · rw [winProb_of_notMem h, zero_mul]
      exact ⟨le_rfl, abs_nonneg _⟩
  have hint : ∀ i b, Integrable (fun y : ι → ℝ => (mixedAuction ι α).payment
      (Function.update (fun j => β (y j)) i b) i) (Measure.pi fun _ : ι => D.law) := fun i b =>
    Format.integrable_payment hA (fun _ => hβm) i b (C := |b|) fun a ha => by
      rw [abs_of_nonneg (hbound a i).1, ← ha]; exact (hbound a i).2
  have hpay : ∀ i, ∀ z ∈ closedSupport D.ω, (mixedAuction ι α).interimPayment (fun _ => D.law)
      (fun _ => β) i (β z) = thresholdPayment D (Fintype.card ι) 0 z := by
    intro i z hz
    obtain ⟨E', hω', -, -, hb'⟩ := mixedBid_eq D hN hα
    have hψm : Measurable fun t => α * β z + (1 - α) * max 0 (firstPriceBid E 2 t) :=
      measurable_const.add ((measurable_const.max
        (firstPriceBid_continuous E le_rfl).measurable).const_mul (1 - α))
    have h := integral_winProb_mul (ρ := 0) (D := D) hβ i hz (hβ0 z hz.1) hψm
    have h1 : (mixedAuction ι α).interimPayment (fun _ => D.law) (fun _ => β) i (β z) =
        ∫ y, winProb 0 (Function.update (fun j => β (y j)) i (β z)) i *
          (α * β z + (1 - α) * max 0 (firstPriceBid E 2 (highestRival y i)))
            ∂(Measure.pi fun _ : ι => D.law) := by
      refine integral_congr_ae ((ae_values_mem D).mono fun y hy => ?_)
      beta_reduce
      rw [hpayment, highestRival_update, Function.update_self,
        highestRival_comp hβ.monotoneOn (fun j => openSupport_subset_closedSupport _ (hy j)) i]
      obtain ⟨j, -, hj⟩ := exists_highestRival_eq y i
      rw [hb (highestRival y i) (by rw [hj]; exact (hy j).1.le)]
    have hgi : Integrable (highestPDF D (Fintype.card ι - 1)) :=
      (highestPDF_integrable D (by omega)).1
    have h2 : ∫ y in (0 : ℝ)..z, (α * β z + (1 - α) * max 0 (firstPriceBid E 2 y)) *
        highestPDF D (Fintype.card ι - 1) y =
        ∫ y in (0 : ℝ)..z, (α * β z * highestPDF D (Fintype.card ι - 1) y +
          (1 - α) * (β y * highestPDF D (Fintype.card ι - 1) y)) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le hz.1] at hy
      rw [max_eq_right (firstPriceBid_nonneg E le_rfl y), hb y hy.1]
      ring
    have i1 : IntervalIntegrable (fun y => β y * highestPDF D (Fintype.card ι - 1) y)
        volume 0 z := by
      refine ((hgi.intervalIntegrable (a := 0) (b := z)).continuousOn_mul
        (firstPriceBid_continuous E (N := 2) le_rfl).continuousOn).congr_uIoo fun y hy => ?_
      rw [Set.uIoo_of_le hz.1] at hy
      beta_reduce
      rw [hb y hy.1.le]
    have h3 : ∫ y in (0 : ℝ)..z, highestPDF D (Fintype.card ι - 1) y =
        D.F z ^ (Fintype.card ι - 1) := by
      have h4 := (highestDist D (Fintype.card ι - 1) (by omega)).F_eq_integral z
      rw [highestDist_F] at h4
      exact h4.symm
    rw [h1, h, h2, intervalIntegral.integral_add (hgi.intervalIntegrable.const_mul _)
      (i1.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      h3, thresholdPayment, zero_mul, zero_add, ← mixedBid_payment D hN hα hz]
    ring
  refine ⟨isSymmetricEq_of_threshold hA le_rfl hβ (fun i x b => ?_) (fun i b hb' => ?_)
    (fun i a b ha hab => ?_) (fun i b _ => ?_) (fun z hz h => absurd h (not_lt.2 hz.1))
    (fun z hz _ => ⟨hβ0 z hz.1, fun i => hpay i z hz⟩)
    fun h => Or.inr ⟨hβ0 0 le_rfl, fun i => hpay i 0 h⟩, hβ, fun x hx => ?_, fun x hx => ?_,
    fun i x hx => ?_⟩
  · exact Format.interimPayoff_eq (fun _ => hβm) (hint i b) x
  · have h : ∀ y : ι → ℝ, (mixedAuction ι α).payment
        (Function.update (fun j => β (y j)) i b) i = 0 := fun y => by
      rw [hpayment, winProb_of_lt_reserve (by rwa [Function.update_self]), zero_mul]
    unfold Format.interimPayment
    simp only [h, integral_zero]
  · have ha' : (0 : ℝ) ≤ a := ha
    refine integral_mono (hint i a) (hint i b) fun y => ?_
    beta_reduce
    rw [hpayment, hpayment, highestRival_update, highestRival_update, Function.update_self,
      Function.update_self]
    have hm : 0 ≤ (1 - α) * max 0 (highestRival (fun j => β (y j)) i) :=
      mul_nonneg (by linarith) (le_max_left _ _)
    exact mul_le_mul (winProb_mono_own 0 _ i hab)
      (add_le_add (mul_le_mul_of_nonneg_left hab hα.le) le_rfl)
      (add_nonneg (mul_nonneg hα.le ha') hm) (winProb_nonneg _ _ _)
  · rw [zero_mul]; exact integral_nonneg fun y => (hbound _ i).1
  · rw [hb x hx.le]; exact firstPriceBid_mem_Ioo E le_rfl hx
  · rw [firstPriceBid_eq_sub D hN hx, mixedBid]
    congr 1
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [← div_pow, ← Real.rpow_natCast, Nat.cast_sub (by omega), Nat.cast_one, div_one]
  · rw [hpay i x hx]
    exact ((equation_2_9 D i le_rfl hx).1 hx.1).symm

end Krishna.PrivateValues
