/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaLinkagePrinciple.BilinearSignals

/-!
# Examples for the linkage principle

Two bidders with the bilinear densities of `BilinearSignals` show that the hypotheses of the results
of Chapter 7 of Krishna, *Auction Theory*, can be satisfied, and that a strict inequality printed on
p. 111 is false if the signals are independent.

* `proposition_7_1_example`: the hypotheses of Proposition 7.1 hold for the second-price and the
  first-price auction, for every member of the family.
* `proposition_7_2_example`: the hypotheses of Proposition 7.2 hold for the all-pay and the
  first-price auction, for every member of the family.
* `claim_7_allPay_strict_example`: signals that are not independent, for which `β^AP` is an
  equilibrium of the all-pay auction, and its revenue is higher than that of the first-price
  auction.
* `claim_7_allPay_strict_printed_false`: with independent signals `M₂^I(x, x) = 0` and the two
  revenues are equal.
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

variable {c₀ c₁ c₂ : ℝ} (h : IsBilinear c₀ c₁ c₂)

omit h in
theorem bilinear_near {x : ℝ} (hx : 0 < x ∧ x < 1) :
    ∀ᶠ p : ℝ × ℝ in nhds (x, x), (0 < p.1 ∧ p.1 < 1) ∧ 0 < p.2 ∧ p.2 < 1 := by
  have h1 : ∀ᶠ y : ℝ in nhds x, 0 < y ∧ y < 1 :=
    (lt_mem_nhds hx.1).and (gt_mem_nhds hx.2)
  exact h1.prod_nhds h1

theorem differentiable_bilinearMass :
    Differentiable ℝ fun p : ℝ × ℝ => bilinearMass c₀ c₁ c₂ p.2 p.1 := by
  unfold bilinearMass; fun_prop

theorem differentiable_bilinearMass_one :
    Differentiable ℝ fun p : ℝ × ℝ => bilinearMass c₀ c₁ c₂ p.2 1 := by
  unfold bilinearMass; fun_prop

/-- `G(z | x)` is differentiable in `(z, x)`. -/
theorem bilinear_cdf_differentiable {x : ℝ} (hx : 0 < x ∧ x < 1) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => (bilinearModel h).highestCdf p.2 p.1) (x, x) := by
  have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ =>
      bilinearMass c₀ c₁ c₂ p.2 p.1 / bilinearMass c₀ c₁ c₂ p.2 1) (x, x) := by
    have hn : (fun p : ℝ × ℝ => bilinearMass c₀ c₁ c₂ p.2 1) (x, x) ≠ 0 :=
      (h.mass_pos hx.1 hx.2.le one_pos le_rfl).ne'
    have h2 : DifferentiableAt ℝ (fun p : ℝ × ℝ => bilinearMass c₀ c₁ c₂ p.2 p.1) (x, x) :=
      differentiable_bilinearMass _
    have h3 : DifferentiableAt ℝ (fun p : ℝ × ℝ => bilinearMass c₀ c₁ c₂ p.2 1) (x, x) :=
      differentiable_bilinearMass_one _
    simp only [div_eq_mul_inv]
    exact h2.mul (h3.fun_inv hn)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [bilinear_near hx] with p hp
  exact bilinear_highestCdf h hp.2.1 hp.2.2.le ⟨hp.1.1.le, hp.1.2.le⟩

theorem bilinear_density_continuousAt {x : ℝ} (hx : 0 < x ∧ x < 1) :
    ContinuousAt ((bilinearModel h).highestDensity x) x := by
  have h1 : ContinuousAt (fun s => (c₀ + c₁ * (x + s) + c₂ * (x * s)) /
      bilinearMass c₀ c₁ c₂ x 1) x := by fun_prop
  refine h1.congr ?_
  filter_upwards [lt_mem_nhds hx.1, gt_mem_nhds hx.2] with s h2 h3
  exact (bilinear_highestDensity h ⟨hx.1.le, hx.2.le⟩ ⟨h2.le, h3.le⟩).symm

/-- `β^I` is differentiable. -/
theorem bilinear_bid_differentiable {x : ℝ} (hx : 0 < x ∧ x < 1) :
    DifferentiableAt ℝ ((bilinearModel h).firstPriceBid fun x _ => x) x := by
  obtain ⟨hR, hr⟩ := bilinear_regular h
  refine ((SymmetricModel.equation_6_6 (bilinear_value h) hR).2 ?_ continuousOn_id x
    ((bilinear_open h).2 hx)).differentiableAt
  refine ((continuousOn_bilinearRate h).mono fun y hy => ?_).congr fun y hy => ?_
  · obtain ⟨h1, h2⟩ := (bilinear_open h).1 hy
    exact ⟨h1, h2.le⟩
  · obtain ⟨h1, h2⟩ := (bilinear_open h).1 hy
    exact hr y h1 h2

theorem bilinear_cdf_pos {t z : ℝ} (ht : 0 < t ∧ t < 1) (hz : 0 < z ∧ z < 1) :
    0 < (bilinearModel h).highestCdf t z := by
  rw [bilinear_highestCdf h ht.1 ht.2.le ⟨hz.1.le, hz.2.le⟩]
  exact div_pos (h.mass_pos ht.1 ht.2.le hz.1 hz.2.le) (h.mass_pos ht.1 ht.2.le one_pos le_rfl)

/-- **The expected price `W^II(z, x)` of the second-price auction** in a bilinear example. -/
theorem bilinear_secondPrice_eq (i : Fin 2) {z x : ℝ} (hz : 0 < z ∧ z < 1) (hx : 0 < x ∧ x < 1) :
    winPrice (bilinearModel h) (secondPrice _ 0) (fun x => x) i z x =
      ((c₀ + c₁ * x) * (z ^ 2 / 2) + (c₁ + c₂ * x) * (z ^ 3 / 3)) / bilinearMass c₀ c₁ c₂ x 1 /
        (bilinearModel h).highestCdf x z := by
  have ht := bilinear_types h hx.1 hx.2.le
  rw [winPrice_secondPrice (fun _ _ _ _ h => h) (fun s hs => ((bilinear_closed h).1 hs).1) i z ht]
  congr 1
  rw [setIntegral_congr_set (Iio_ae_eq_Iic'
    ((bilinearModel h).highestLaw_absolutelyContinuous x (measure_singleton z))),
    SymmetricModel.setIntegral_highestLaw ht measurableSet_Iic]
  have e1 : ∀ s, s * (bilinearModel h).highestDensity x s =
      s * bilinear c₀ c₁ c₂ (x, s) / bilinearMass c₀ c₁ c₂ x 1 := fun s => by
    rw [← integral_bilinear_total ⟨hx.1.le, hx.2.le⟩, mul_div_assoc]
    exact congrArg (s * ·) (pairModel_highestDensity h.pairData x s)
  simp only [e1]
  rw [integral_div, setIntegral_bilinear ⟨hx.1.le, hx.2.le⟩ ⟨hz.1.le, hz.2.le⟩]
  congr 1
  have hd : ∀ s ∈ Set.uIcc 0 z, HasDerivAt (fun z => (c₀ + c₁ * x) * (z ^ 2 / 2) +
      (c₁ + c₂ * x) * (z ^ 3 / 3)) (s * (c₀ + c₁ * (x + s) + c₂ * (x * s))) s :=
    fun s _ => by
      refine ((((hasDerivAt_pow 2 s).div_const 2).const_mul (c₀ + c₁ * x)).add
        (((hasDerivAt_pow 3 s).div_const 3).const_mul (c₁ + c₂ * x))).congr_deriv ?_
      norm_num
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

theorem bilinear_secondPrice_nonneg (i : Fin 2) {x : ℝ} (hx : 0 < x ∧ x < 1) :
    0 ≤ winPrice (bilinearModel h) (secondPrice _ 0) (fun x => x) i x x := by
  have n0 := h.nonneg₀
  have n1 := h.nonneg₁
  have n2 := h.nonneg₂
  have hx0 := hx.1
  rw [bilinear_secondPrice_eq h i hx hx]
  exact div_nonneg (div_nonneg (by positivity) (h.mass_pos hx.1 hx.2.le one_pos le_rfl).le)
    (bilinear_cdf_pos h hx hx).le

/-- `W^II(z, x)` is differentiable in `(z, x)`. -/
theorem bilinear_secondPrice_differentiable (i : Fin 2) {x : ℝ} (hx : 0 < x ∧ x < 1) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => winPrice (bilinearModel h) (secondPrice _ 0)
      (fun x => x) i p.1 p.2) (x, x) := by
  have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => ((c₀ + c₁ * p.2) * (p.1 ^ 2 / 2) +
      (c₁ + c₂ * p.2) * (p.1 ^ 3 / 3)) / bilinearMass c₀ c₁ c₂ p.2 1 /
        (bilinearModel h).highestCdf p.2 p.1) (x, x) := by
    have h0 : DifferentiableAt ℝ (fun p : ℝ × ℝ => (c₀ + c₁ * p.2) * (p.1 ^ 2 / 2) +
        (c₁ + c₂ * p.2) * (p.1 ^ 3 / 3)) (x, x) := by fun_prop
    have hn : (fun p : ℝ × ℝ => bilinearMass c₀ c₁ c₂ p.2 1) (x, x) ≠ 0 :=
      (h.mass_pos hx.1 hx.2.le one_pos le_rfl).ne'
    have hG : (fun p : ℝ × ℝ => (bilinearModel h).highestCdf p.2 p.1) (x, x) ≠ 0 :=
      (bilinear_cdf_pos h hx hx).ne'
    have h3 : DifferentiableAt ℝ (fun p : ℝ × ℝ => bilinearMass c₀ c₁ c₂ p.2 1) (x, x) :=
      differentiable_bilinearMass_one _
    simp only [div_eq_mul_inv]
    simp only [div_eq_mul_inv] at h0
    exact (h0.mul (h3.fun_inv hn)).mul ((bilinear_cdf_differentiable h hx).fun_inv hG)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [bilinear_near hx] with p hp
  exact bilinear_secondPrice_eq h i hp.1 hp.2

/-- A function that is nondecreasing near `x` has a nonnegative derivative. -/
theorem deriv_nonneg_of_local_mono {g : ℝ → ℝ} {x a b : ℝ} (hx : x ∈ Set.Ioo a b)
    (hg : MonotoneOn g (Set.Ioo a b)) : 0 ≤ deriv g x := by
  rw [← derivWithin_of_isOpen isOpen_Ioo hx]
  exact hg.derivWithin_nonneg

/-- **The hypotheses of Proposition 7.1 hold for the second-price and the first-price auction** in
all bilinear examples, including signals that are not independent; the proposition gives
Proposition 6.5 again (Krishna, p. 107). -/
theorem proposition_7_1_example : (bilinearModel h).expRevenue (firstPrice _ 0)
      ((bilinearModel h).firstPriceBid fun x _ => x) ≤
        (bilinearModel h).expRevenue (secondPrice _ 0) (fun x => x) ∧
    ∀ i, ∀ x ∈ openSupport (bilinearModel h).ω,
      winPrice (bilinearModel h) (firstPrice _ 0) ((bilinearModel h).firstPriceBid fun x _ => x)
          i x x ≤ winPrice (bilinearModel h) (secondPrice _ 0) (fun x => x) i x x := by
  have hR := (bilinear_regular h).1
  have hv := bilinear_value h
  have hd := bilinear_value_strict h
  have hB := firstPrice_isIncreasingEq hv hR hd
  have hA := secondPrice_isIncreasingEq hv hd
  have hP := SymmetricModel.firstPriceBid_properties hv hR
  have hoc := openSupport_subset_closedSupport (bilinearModel h).ω
  have hv0 : Tendsto (fun x : ℝ => x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine proposition_7_1 hA hB (fun _ _ => rfl) (fun _ _ => rfl) hv hR.types hR.cdf_pos
    (fun x hx => bilinear_density_continuousAt h ((bilinear_open h).1 hx))
    (fun _ _ => continuousAt_const)
    (fun i x hx => bilinear_secondPrice_differentiable h i ((bilinear_open h).1 hx))
    (fun i x hx => ?_) (fun i x hx => ?_)
    (fun i => winPrice_tendsto_zero (fun _ _ => rfl) hA hv i hR.types hR.cdf_pos
      (fun x hx => ?_) hv0)
    (fun i => winPrice_tendsto_zero (fun _ _ => rfl) hB hv i hR.types hR.cdf_pos
      (fun x hx => ?_) hv0)
  · have hx' := (bilinear_open h).1 hx
    have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ =>
        (bilinearModel h).firstPriceBid (fun x _ => x) p.1) (x, x) :=
      DifferentiableAt.comp (x, x) (g := (bilinearModel h).firstPriceBid fun x _ => x)
        (bilinear_bid_differentiable h hx') differentiableAt_fst
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [bilinear_near hx'] with p hp
    exact winPrice_firstPrice 0 _ i (bilinear_types h hp.2.1 hp.2.2.le)
      (bilinear_cdf_pos h hp.2 hp.1)
  · have hx' := (bilinear_open h).1 hx
    have e1 : (fun y => winPrice (bilinearModel h) (firstPrice _ 0)
        ((bilinearModel h).firstPriceBid fun x _ => x) i x y) =ᶠ[nhds x]
        fun _ => (bilinearModel h).firstPriceBid (fun x _ => x) x := by
      filter_upwards [lt_mem_nhds hx'.1, gt_mem_nhds hx'.2] with y h2 h3
      exact winPrice_firstPrice 0 _ i (bilinear_types h h2 h3.le)
        (bilinear_cdf_pos h ⟨h2, h3⟩ hx')
    rw [e1.deriv_eq, deriv_const]
    refine deriv_nonneg_of_local_mono (a := 0) (b := 1) hx' fun y hy y' hy' hyy => ?_
    exact secondPrice_linkage hv hd i (bilinear_types h hy.1 hy.2.le)
      (bilinear_types h hy'.1 hy'.2.le) hyy (hoc hx) (bilinear_cdf_pos h hy hx')
      (bilinear_cdf_pos h hy' hx')
  · exact bilinear_secondPrice_nonneg h i ((bilinear_open h).1 hx)
  · rw [winPrice_firstPrice 0 _ i (hR.types x hx) (hR.cdf_pos x hx)]
    exact (hP.2.1 x (hoc hx)).1

/-- `β^AP` is differentiable. -/
theorem bilinear_allPay_differentiable {x : ℝ} (hx : 0 < x ∧ x < 1) :
    DifferentiableAt ℝ (allPayBid (bilinearModel h) fun x _ => x) x := by
  set e : ℝ → ℝ := fun y => y * ((c₀ + c₁ * (y + y) + c₂ * (y * y)) /
    bilinearMass c₀ c₁ c₂ y 1) with he
  have hec : ContinuousOn e (Set.Ioo 0 1) := by
    refine continuousOn_id.mul (ContinuousOn.div (by fun_prop) (by unfold bilinearMass; fun_prop)
      fun y hy => (h.mass_pos hy.1 hy.2.le one_pos le_rfl).ne')
  have hee : ∀ y ∈ Set.Ioo (0 : ℝ) 1, y * (bilinearModel h).highestDensity y y = e y :=
    fun y hy => by
      rw [bilinear_highestDensity h ⟨hy.1.le, hy.2.le⟩ ⟨hy.1.le, hy.2.le⟩]
  have hi := integrableOn_allPay (bilinear_value h) (bilinear_allPayRegular h)
    ((bilinear_closed h).2 ⟨hx.1.le, hx.2.le⟩)
  have hii : IntervalIntegrable (fun y => y * (bilinearModel h).highestDensity y y) volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le).2 hi
  have hc : ContinuousAt (fun y => y * (bilinearModel h).highestDensity y y) x := by
    refine (hec.continuousAt (Ioo_mem_nhds hx.1 hx.2)).congr ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using (hee y hy).symm
  have hsm : StronglyMeasurableAtFilter (fun y => y * (bilinearModel h).highestDensity y y)
      (nhds x) := (measurable_id.mul (measurable_density_diag _)).stronglyMeasurable
        |>.stronglyMeasurableAtFilter
  have h1 := intervalIntegral.integral_hasDerivAt_right hii hsm hc
  refine h1.differentiableAt.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx.1] with y hy
  rw [allPayBid, intervalIntegral.integral_of_le hy.le]

theorem allPay_example_tendsto : Tendsto (allPayBid (bilinearModel h) fun x _ => x)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨h0, -, -, hc⟩ := allPayBid_properties (bilinear_value h) (bilinear_allPayRegular h)
    (bilinear_value_strict h)
  have h1 := hc 1 ((bilinear_closed h).2 ⟨zero_le_one, le_rfl⟩) 0 ⟨le_rfl, zero_le_one⟩
  rw [ContinuousWithinAt, h0] at h1
  refine h1.mono_left ?_
  rw [← nhdsWithin_Ioc_eq_nhdsGT (zero_lt_one' ℝ)]
  exact nhdsWithin_mono _ Set.Ioc_subset_Icc_self

theorem firstPrice_example_tendsto (i : Fin 2) : Tendsto (fun x => mimicPay (bilinearModel h)
    (firstPrice _ 0) ((bilinearModel h).firstPriceBid fun x _ => x) i x x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hR := (bilinear_regular h).1
  have hv := bilinear_value h
  have hB := firstPrice_isIncreasingEq hv hR (bilinear_value_strict h)
  have hP := SymmetricModel.firstPriceBid_properties hv hR
  have hev : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < x ∧ x < 1 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx using hx
  refine squeeze_zero' (g := fun x : ℝ => x) ?_ ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
  all_goals
    filter_upwards [hev] with x hx
    have hxt := bilinear_types h hx.1 hx.2.le
    have hxc := (bilinearModel h).types_subset hxt
    have hb := hP.2.1 x hxc
    rw [mimicPay_firstPrice hB i hxt hxc]
  · exact mul_nonneg (SymmetricModel.highestCdf_nonneg _ _) hb.1
  · have := (bilinearModel h).isProbabilityMeasure_highestLaw hxt
    exact (mul_le_of_le_one_left hb.1 measureReal_le_one).trans hb.2

/-- **The hypotheses of Proposition 7.2 hold for the all-pay and the first-price auction** in all
bilinear examples (Krishna, pp. 110-111). -/
theorem proposition_7_2_example : (bilinearModel h).expRevenue (firstPrice _ 0)
      ((bilinearModel h).firstPriceBid fun x _ => x) ≤
        (bilinearModel h).expRevenue (allPay _) (allPayBid (bilinearModel h) fun x _ => x) ∧
    ∀ i, ∀ x ∈ openSupport (bilinearModel h).ω,
      mimicPay (bilinearModel h) (firstPrice _ 0) ((bilinearModel h).firstPriceBid fun x _ => x)
          i x x ≤
        mimicPay (bilinearModel h) (allPay _) (allPayBid (bilinearModel h) fun x _ => x) i x x := by
  have hR := (bilinear_regular h).1
  have hv := bilinear_value h
  have hd := bilinear_value_strict h
  have hB := firstPrice_isIncreasingEq hv hR hd
  have hA := (claim_7_allPay_equilibrium hv (bilinear_allPayRegular h) hd).2
  have hAP := allPayBid_properties hv (bilinear_allPayRegular h) hd
  have hoc := openSupport_subset_closedSupport (bilinearModel h).ω
  refine proposition_7_2 hA hB hv hR.types
    (fun x hx => continuousAt_const.mul
      (bilinear_density_continuousAt h ((bilinear_open h).1 hx)))
    (fun i x hx => ?_) (fun i x hx => ?_) (fun i x hx => ?_) (fun i => ?_)
    (fun i => firstPrice_example_tendsto h i)
  · have hx' := (bilinear_open h).1 hx
    have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ =>
        allPayBid (bilinearModel h) (fun x _ => x) p.1) (x, x) :=
      DifferentiableAt.comp (x, x) (g := allPayBid (bilinearModel h) fun x _ => x)
        (bilinear_allPay_differentiable h hx') differentiableAt_fst
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [bilinear_near hx'] with p hp
    exact mimicPay_allPay i (hAP.2.2.1 _ (hoc ((bilinear_open h).2 hp.1)))
  · have hx' := (bilinear_open h).1 hx
    have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ =>
        (bilinearModel h).firstPriceBid (fun x _ => x) p.1) (x, x) :=
      DifferentiableAt.comp (x, x) (g := (bilinearModel h).firstPriceBid fun x _ => x)
        (bilinear_bid_differentiable h hx') differentiableAt_fst
    refine ((bilinear_cdf_differentiable h hx').mul h1).congr_of_eventuallyEq ?_
    filter_upwards [bilinear_near hx'] with p hp
    exact mimicPay_firstPrice hB i (bilinear_types h hp.2.1 hp.2.2.le)
      (hoc ((bilinear_open h).2 hp.1))
  · have e1 : (fun y => mimicPay (bilinearModel h) (allPay _)
        (allPayBid (bilinearModel h) fun x _ => x) i x y) =
        fun _ => allPayBid (bilinearModel h) (fun x _ => x) x :=
      funext fun y => mimicPay_allPay i (hAP.2.2.1 _ (hoc hx))
    rw [e1, deriv_const]
    exact (claim_7_payment_linkage_firstPrice hB i hR.types).2 x hx
  · refine (allPay_example_tendsto h).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
    exact (mimicPay_allPay i (hAP.2.2.1 _ (hoc ((bilinear_open h).2 hx)))).symm

/-! ### The strict ranking of the all-pay and the first-price auction -/

/-- The density `(1 + x + y + 4 x y) / 3`. The signals are independent and have the density
`1 - s + 2 s x` given a third variable `S = s`, which is uniform on `[0, 1]`. -/
theorem isBilinear_mixed : IsBilinear (1 / 3) (1 / 3) (4 / 3) := by constructor <;> norm_num

/-- The uniform density: independent signals. -/
theorem isBilinear_uniform : IsBilinear 1 0 0 := by constructor <;> norm_num

/-- **Signals that are not independent with an equilibrium of the all-pay auction** (Krishna,
p. 111). For the density `(1 + x + y + 4 x y) / 3` the function `v(·, y) g(y | ·)` is nondecreasing,
`β^AP` is an equilibrium, `G(z | ·)` is decreasing, and the expected revenue of the all-pay auction
is higher than that of the first-price auction. -/
theorem claim_7_allPay_strict_example :
    (bilinearModel isBilinear_mixed).IsSymmetricEq (allPay _)
      (allPayBid (bilinearModel isBilinear_mixed) fun x _ => x) ∧
    (∀ z ∈ Set.Ioo (0 : ℝ) 1, StrictAntiOn
      (fun x => (bilinearModel isBilinear_mixed).highestCdf x z) (Set.Ioo 0 1)) ∧
    (bilinearModel isBilinear_mixed).expRevenue (firstPrice _ 0)
        ((bilinearModel isBilinear_mixed).firstPriceBid fun x _ => x) <
      (bilinearModel isBilinear_mixed).expRevenue (allPay _)
        (allPayBid (bilinearModel isBilinear_mixed) fun x _ => x) := by
  set h := isBilinear_mixed
  have hv := bilinear_value h
  have hd := bilinear_value_strict h
  obtain ⟨h1, h2⟩ := claim_7_allPay_equilibrium hv (bilinear_allPayRegular h) hd
  have hG : ∀ z ∈ Set.Ioo (0 : ℝ) 1, StrictAntiOn
      (fun x => (bilinearModel h).highestCdf x z) (Set.Ioo 0 1) := by
    intro z hz x hx y hy hxy
    change (bilinearModel h).highestCdf y z < (bilinearModel h).highestCdf x z
    rw [bilinear_highestCdf h hx.1 hx.2.le ⟨hz.1.le, hz.2.le⟩,
      bilinear_highestCdf h hy.1 hy.2.le ⟨hz.1.le, hz.2.le⟩,
      div_lt_div_iff₀ (h.mass_pos hy.1 hy.2.le one_pos le_rfl)
        (h.mass_pos hx.1 hx.2.le one_pos le_rfl)]
    unfold bilinearMass
    nlinarith [mul_pos (mul_pos hz.1 (sub_pos.2 hz.2)) (sub_pos.2 hxy)]
  refine ⟨h1, hG, claim_7_allPay_firstPrice_strict h2 hv (bilinear_regular h).1 hd
    fun x hx y hy => ?_⟩
  obtain ⟨hx0, hx1⟩ := (bilinear_open h).1 hx
  exact hG x ⟨hx0, hx1⟩ ⟨hy.1, hy.2.trans hx1⟩ ⟨hx0, hx1⟩ hy.2

/-- **The strict inequalities `M₂^AP(x, x) > M₂^I(x, x)` and "the expected revenue of an all-pay
auction is greater" are false for independent signals** (Krishna, p. 111, printed for affiliated
signals, which include independent ones). For two bidders with independent uniform signals and
private values the hypotheses hold, `M₂^I(x, x) = M₂^AP(x, x) = 0`, and the revenues are equal. The
weak inequalities are `claim_7_payment_linkage_firstPrice` and `claim_7_allPay_firstPrice`; the
strict one holds if `G(x | ·)` is decreasing (`claim_7_allPay_firstPrice_strict`). -/
theorem claim_7_allPay_strict_printed_false :
    AllPayRegular (bilinearModel isBilinear_uniform) (fun x _ => x) ∧
    IsIncreasingEq (bilinearModel isBilinear_uniform) (allPay _)
      (allPayBid (bilinearModel isBilinear_uniform) fun x _ => x) ∧
    IsIncreasingEq (bilinearModel isBilinear_uniform) (firstPrice _ 0)
      ((bilinearModel isBilinear_uniform).firstPriceBid fun x _ => x) ∧
    (∀ i, ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv (fun y => mimicPay (bilinearModel isBilinear_uniform)
      (firstPrice _ 0) ((bilinearModel isBilinear_uniform).firstPriceBid fun x _ => x) i x y) x =
        0 ∧ deriv (fun y => mimicPay (bilinearModel isBilinear_uniform) (allPay _)
          (allPayBid (bilinearModel isBilinear_uniform) fun x _ => x) i x y) x = 0) ∧
    (bilinearModel isBilinear_uniform).expRevenue (firstPrice _ 0)
        ((bilinearModel isBilinear_uniform).firstPriceBid fun x _ => x) =
      (bilinearModel isBilinear_uniform).expRevenue (allPay _)
        (allPayBid (bilinearModel isBilinear_uniform) fun x _ => x) := by
  set h := isBilinear_uniform
  have hv := bilinear_value h
  have hd := bilinear_value_strict h
  have hR := (bilinear_regular h).1
  have hA := (claim_7_allPay_equilibrium hv (bilinear_allPayRegular h) hd).2
  have hB := firstPrice_isIncreasingEq hv hR hd
  have hoc := openSupport_subset_closedSupport (bilinearModel h).ω
  have hf : ∀ x, (bilinearModel h).f x =
      ∏ i, (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (x i) := fun x => by
    change bilinear 1 0 0 (x 0, x 1) = _
    rw [Fin.prod_univ_two]
    by_cases h0 : x 0 ∈ Set.Icc (0 : ℝ) 1
    · by_cases h1 : x 1 ∈ Set.Icc (0 : ℝ) 1
      · rw [bilinear_of_mem h0 h1, Set.indicator_of_mem h0, Set.indicator_of_mem h1]; ring
      · rw [bilinear_of_notMem (Or.inr h1), Set.indicator_of_notMem h1, mul_zero]
    · rw [bilinear_of_notMem (Or.inl h0), Set.indicator_of_notMem h0, zero_mul]
  refine ⟨bilinear_allPayRegular h, hA, hB, fun i x hx => ?_, ?_⟩
  · have key : ∀ (A : Format (Fin 2)) (β : ℝ → ℝ),
        deriv (fun y => mimicPay (bilinearModel h) A β i x y) x = 0 := fun A β => by
      have e : (fun y => mimicPay (bilinearModel h) A β i x y) =ᶠ[nhds x]
          fun _ => mimicPay (bilinearModel h) A β i x x := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        exact mimicPay_independent hf A β i x (bilinear_types h hy.1 hy.2.le)
          (bilinear_types h hx.1 hx.2.le)
      rw [e.deriv_eq, deriv_const]
    exact ⟨key _ _, key _ _⟩
  · refine (claim_7_revenue_equivalence hf hB hA hv hR.types
      (fun i => firstPrice_example_tendsto h i) fun i => ?_).1
    refine (allPay_example_tendsto h).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
    exact (mimicPay_allPay i (hA.sold _ (hoc ((bilinear_open h).2 hx)))).symm

end Krishna.LinkagePrinciple
