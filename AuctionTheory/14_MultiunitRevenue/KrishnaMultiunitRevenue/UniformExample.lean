/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitRevenue.DiscriminatoryEquilibrium

/-!
# Example 14.1

Krishna, *Auction Theory*, pp. 207-211: three units, two bidders, and values `(X_1, X_2)` that are
the higher and the lower one of two independent uniform draws from `[0, 1]`.

* `claim_14_same_revenue`: for every distribution of the values, the expected revenues of the three
  auctions are the same, namely `2 E[∫₀^{X_2} y f_2(y) dy]`.
* `example_14_1_uniformBid`, `example_14_1_uniform`: `β^U(z) = z²`.
* `example_14_1_discriminatoryBid`: `β^D(z) = (z² - (2/3) z³) / (1 + 2 z - z²)`.
* `example_14_1_payment`: `m(x) = x_2² - (2/3) x_2³` in all three auctions.
* `example_14_1_revenue`: the expected payment of each bidder is `1/10` and all three expected
  revenues are `1/5`.
* `example_14_1_lowest`, `example_14_1_vickrey_revenue`, `example_14_1_uniform_revenue`: the
  revenues are `E[Y]` and `3 E[Y²]`, where `Y` is the lowest of four independent uniform draws.
* `equation_14_10_printed_false`, `example_14_1_exAnte_printed_false`: two slips in the text.
-/

namespace Krishna.MultiunitRevenue

open MeasureTheory Krishna.Foundations Krishna.MultiunitPrivate

/-! ### Expected revenues for general distributions -/

variable {ω : ℝ} {μ : Measure (valueSet ω 2)} {D : ValueDist}

theorem measurable_extraUnit_pair : Measurable fun z : ℝ × ℝ => extraUnit z.1 z.2 :=
  Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
    (Measurable.ite (measurableSet_eq_fun measurable_snd measurable_fst) measurable_const
      measurable_const)

/-- The payments are measurable functions of all bids. -/
theorem measurable_pays {β : valueSet ω 2 → BidVec 2} (hβ : Measurable β) :
    (Measurable fun z : valueSet ω 2 × ℝ => vickreyPay (β z.1) z.2) ∧
      (Measurable fun z : valueSet ω 2 × ℝ => uniformPay (β z.1) z.2) ∧
        Measurable fun z : valueSet ω 2 × ℝ => discriminatoryPay (β z.1) z.2 := by
  have hb : ∀ k, Measurable fun z : valueSet ω 2 × ℝ => (β z.1).1 k := fun k =>
    (measurable_pi_apply k).comp (measurable_subtype_coe.comp (hβ.comp measurable_fst))
  have he : Measurable fun z : valueSet ω 2 × ℝ => extraUnit ((β z.1).1 1) z.2 :=
    measurable_extraUnit_pair.comp ((hb 1).prodMk measurable_snd)
  exact ⟨he.mul measurable_snd, (he.const_add 1).mul ((hb 1).min measurable_snd),
    (hb 0).add (he.mul (hb 1))⟩

/-- If the expected payment of every type is `∫₀^{x_2} y f_2(y) dy`, the expected revenue is twice
the mean of this. -/
theorem revenue_of_payment [IsProbabilityMeasure μ] {p : BidVec 2 → ℝ → ℝ} (hp : IsPricing p)
    {β : valueSet ω 2 → BidVec 2} (hβ : Measurable β) {C : ℝ} (hC : ∀ t, (β t).1 0 ≤ C)
    (hpm : Measurable fun z : valueSet ω 2 × ℝ => p (β z.1) z.2)
    (hpay : ∀ t, (twoBidForm p).expPay (fun _ => μ) (fun _ => β) 0 (β t) = lowMean D (t.1 1)) :
    expRevenue (twoBidForm p) (fun _ => μ) (fun _ => β) = 2 * ∫ t, lowMean D (t.1 1) ∂μ := by
  rw [twoBid_revenue hp hβ hC hpm]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun t =>
    (twoBid_expPay hp hβ 0 (β t)).symm.trans (hpay t))

/-- **pp. 207-210** (Krishna): the equilibria of the three auctions have the same expected revenue,
twice the ex ante mean of (14.6). No distributional assumption is used except that `X_2` has a
density that is positive on `(0, ω)`. -/
theorem claim_14_same_revenue [IsProbabilityMeasure μ] (h : IsSecondUnitLaw μ D) :
    expRevenue (twoBidForm vickreyPay) (fun _ => μ) (fun _ => valueBid) =
        2 * ∫ t, lowMean D (t.1 1) ∂μ ∧
      expRevenue (twoBidForm uniformPay) (fun _ => μ) (fun _ => uniformStrategy h.top) =
        2 * ∫ t, lowMean D (t.1 1) ∂μ ∧
      expRevenue (twoBidForm discriminatoryPay) (fun _ => μ) (fun _ => discriminatoryStrategy D) =
        2 * ∫ t, lowMean D (t.1 1) ∂μ := by
  have hu := measurable_uniformStrategy (ω := ω) h.top
  have hd := measurable_discriminatoryStrategy (ω := ω) D
  have hv := measurable_valueBid (ω := ω) (K := 2)
  refine ⟨revenue_of_payment isPricing_vickrey hv (C := ω) (fun t => (t.2.2 0).2)
      (measurable_pays hv).1 fun t => equation_14_6 h 0 t,
    revenue_of_payment isPricing_uniform hu (C := ω) (fun t => (t.2.2 0).2)
      (measurable_pays hu).2.1 fun t => equation_14_7 h hu (uniformBid_strictMonoOn h.top)
        (fun _ => rfl) (claim_14_uniform_equilibrium h) 0 t,
    revenue_of_payment isPricing_discriminatory hd (C := ω) (fun t => ?_)
      (measurable_pays hd).2.2 fun t => equation_14_11 h hd (discriminatoryBid_strictMonoOn h.top)
        (fun _ => rfl) (claim_14_discriminatory_equilibrium h) 0 t⟩
  have h1 := (discriminatoryBid_mem D (t.2.2 1).1).2.2
  have h2 := t.2.2 1
  change discriminatoryBid D (t.1 1) ≤ ω
  linarith

/-! ### The equilibrium bids -/

/-- Integrals against the density `f_2(y) = 2 (1 - y)`. -/
theorem lowerUniform_integral (g : ℝ → ℝ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y in (0 : ℝ)..z, g y * lowerUniform.f y = ∫ y in (0 : ℝ)..z, g y * (2 * (1 - y)) := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (1 : ℝ)] with y hy1 hy
  rw [Set.uIoc_of_le hz.1] at hy
  rw [lowerUniform_f ⟨hy.1, lt_of_le_of_ne (hy.2.trans hz.2) hy1⟩]

/-- **Example 14.1** (Krishna, p. 209): "it may be verified that `β(z) = z²`". -/
theorem example_14_1_uniformBid {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    uniformBid lowerUniform z = z ^ 2 := by
  rcases hz.2.eq_or_lt with h | h
  · rw [h, uniformBid_of_ge lowerUniform_top le_rfl, one_pow]
  · refine (equation_14_9_unique lowerUniform_top (γ := fun z => z ^ 2) (by norm_num)
      (by fun_prop) (fun y hy => ?_) ⟨hz.1, h⟩).symm
    refine (hasDerivAt_pow 2 y).congr_deriv ?_
    have h1 : (1 - y) ≠ 0 := (sub_pos.2 hy.2).ne'
    rw [ValueDist.hazardRate, lowerUniform_f hy, lowerUniform_F ⟨hy.1.le, hy.2.le⟩,
      show 1 - (2 * y - y ^ 2) = (1 - y) ^ 2 by ring]
    field_simp
    norm_num
    ring

/-- **Example 14.1** (Krishna, p. 209): bidding `(x_1, x_2²)` is a symmetric equilibrium of the
uniform-price auction, for all types and against all bids. -/
theorem example_14_1_uniform :
    haveI : IsProbabilityMeasure (uniformValues 2) := (uniformValues_isValueLaw 2).2
    (twoBidGame uniformPay (uniformValues 2)).IsBNE
        (fun _ => uniformStrategy lowerUniform_top) ∧
      ∀ t : valueSet 1 2, (uniformStrategy lowerUniform_top t).1 = ![t.1 0, t.1 1 ^ 2] :=
  have := (uniformValues_isValueLaw 2).2
  ⟨claim_14_uniform_equilibrium lowerUniform_isSecondUnitLaw, fun t => by
    rw [← example_14_1_uniformBid (t.2.2 1)]
    rfl⟩

/-- **Example 14.1** (Krishna, p. 210): the expected payment is `m(x) = x_2² - (2/3) x_2³`. -/
theorem example_14_1_payment {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    lowMean lowerUniform z = z ^ 2 - 2 / 3 * z ^ 3 := by
  rw [lowMean, lowerUniform_integral (fun y => y) hz]
  have h1 : (fun y : ℝ => y * (2 * (1 - y))) = fun y => 2 * y - 2 * y ^ 2 := funext fun y => by ring
  rw [h1, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
    integral_pow]
  norm_num
  ring

/-- **Example 14.1** (Krishna, p. 210): `β^D(z) = (z² - (2/3) z³) / (1 + 2 z - z²)`. -/
theorem example_14_1_discriminatoryBid {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    discriminatoryBid lowerUniform z = (z ^ 2 - 2 / 3 * z ^ 3) / (1 + 2 * z - z ^ 2) := by
  rw [discriminatoryBid, example_14_1_payment hz, lowerUniform_F hz,
    show 1 + (2 * z - z ^ 2) = 1 + 2 * z - z ^ 2 by ring]
  ring

/-- **Example 14.1** (Krishna, p. 210): bidding `(β^D(x_2), β^D(x_2))` is a symmetric equilibrium
of the discriminatory auction, for all types and against all bids. -/
theorem example_14_1_discriminatory :
    haveI : IsProbabilityMeasure (uniformValues 2) := (uniformValues_isValueLaw 2).2
    (twoBidGame discriminatoryPay (uniformValues 2)).IsBNE
        (fun _ => discriminatoryStrategy lowerUniform) ∧
      ∀ (t : valueSet 1 2) (k : Fin 2), (discriminatoryStrategy lowerUniform t).1 k =
        (t.1 1 ^ 2 - 2 / 3 * t.1 1 ^ 3) / (1 + 2 * t.1 1 - t.1 1 ^ 2) :=
  have := (uniformValues_isValueLaw 2).2
  ⟨claim_14_discriminatory_equilibrium lowerUniform_isSecondUnitLaw, fun t _ =>
    example_14_1_discriminatoryBid (t.2.2 1)⟩

/-- **Example 14.1** (Krishna, pp. 207-210): the expected payment of a type `x` is
`x_2² - (2/3) x_2³` in all three auctions. -/
theorem example_14_1_payments (i : Fin 2) (t : valueSet 1 2) :
    (twoBidForm vickreyPay).expPay (fun _ => uniformValues 2) (fun _ => valueBid) i (valueBid t) =
        t.1 1 ^ 2 - 2 / 3 * t.1 1 ^ 3 ∧
      (twoBidForm uniformPay).expPay (fun _ => uniformValues 2)
          (fun _ => uniformStrategy lowerUniform_top) i (uniformStrategy lowerUniform_top t) =
        t.1 1 ^ 2 - 2 / 3 * t.1 1 ^ 3 ∧
      (twoBidForm discriminatoryPay).expPay (fun _ => uniformValues 2)
          (fun _ => discriminatoryStrategy lowerUniform) i (discriminatoryStrategy lowerUniform t) =
        t.1 1 ^ 2 - 2 / 3 * t.1 1 ^ 3 := by
  have := (uniformValues_isValueLaw 2).2
  have h := lowerUniform_isSecondUnitLaw
  rw [← example_14_1_payment (t.2.2 1)]
  exact ⟨equation_14_6 h i t,
    equation_14_7 h (measurable_uniformStrategy h.top) (uniformBid_strictMonoOn h.top)
      (fun _ => rfl) (claim_14_uniform_equilibrium h) i t,
    equation_14_11 h (measurable_discriminatoryStrategy _) (discriminatoryBid_strictMonoOn h.top)
      (fun _ => rfl) (claim_14_discriminatory_equilibrium h) i t⟩

/-! ### The expected revenues -/

/-- **Example 14.1** (Krishna, p. 211): the ex ante expected payment of a bidder is `1/10`. The
mean is taken with the density `f_2(x_2) = 2 (1 - x_2)`. -/
theorem example_14_1_exAnte :
    ∫ t : valueSet 1 2, lowMean lowerUniform (t.1 1) ∂(uniformValues 2) = 1 / 10 := by
  have h := lowerUniform_isSecondUnitLaw
  have h1 : ∀ᵐ t : valueSet 1 2 ∂(uniformValues 2), lowMean lowerUniform (t.1 1) =
      if t.1 1 < 1 then lowMean lowerUniform (t.1 1) else 0 := by
    filter_upwards [h.ae_mem 0] with t ht
    rw [ite_eq_left ht.1.2]
  rw [integral_congr_ae h1, secondUnit_integral h (z := 1) ⟨zero_le_one, le_rfl⟩
    (g := lowMean lowerUniform) (C := 1) (lowMean_continuous _).aestronglyMeasurable
      (fun y hy => ?_), mul_zero, add_zero, lowerUniform_integral _ ⟨zero_le_one, le_rfl⟩]
  · have h2 : ∫ y in (0 : ℝ)..1, lowMean lowerUniform y * (2 * (1 - y)) =
        ∫ y in (0 : ℝ)..1, (2 * y ^ 2 - 10 / 3 * y ^ 3 + 4 / 3 * y ^ 4) :=
      intervalIntegral.integral_congr fun y hy => by
        rw [Set.uIcc_of_le zero_le_one] at hy
        rw [example_14_1_payment hy]
        ring
    rw [h2, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
    norm_num
  · have h3 := lowMean_nonneg lowerUniform hy.1
    have h4 := lowMean_le lowerUniform hy.1
    have h5 := mul_le_mul hy.2 (lowerUniform.F_le_one y) (lowerUniform.F_nonneg y) zero_le_one
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Example 14.1** (Krishna, pp. 207-211): the expected revenue is `1/5` in the Vickrey, the
uniform-price and the discriminatory auction. -/
theorem example_14_1_revenue :
    expRevenue (twoBidForm vickreyPay) (fun _ => uniformValues 2) (fun _ => valueBid) = 1 / 5 ∧
      expRevenue (twoBidForm uniformPay) (fun _ => uniformValues 2)
        (fun _ => uniformStrategy lowerUniform_top) = 1 / 5 ∧
      expRevenue (twoBidForm discriminatoryPay) (fun _ => uniformValues 2)
        (fun _ => discriminatoryStrategy lowerUniform) = 1 / 5 := by
  have := (uniformValues_isValueLaw 2).2
  obtain ⟨h1, h2, h3⟩ := claim_14_same_revenue lowerUniform_isSecondUnitLaw
  rw [h1, h2, h3, example_14_1_exAnte]
  norm_num

/-- The lower one of the two values for a second unit is distributed as the lowest of four
independent uniform draws. -/
theorem example_14_1_lowest :
    (Measure.pi fun _ : Fin 2 => uniformValues 2).map
        (fun x : Fin 2 → valueSet 1 2 => min ((x 0).1 1) ((x 1).1 1)) =
      orderStatLaw (ValueDist.uniformDist 1 one_pos).law 4 4 := by
  have := (uniformValues_isValueLaw 2).2
  set U := ValueDist.uniformDist 1 one_pos with hU
  have := U.isProbabilityMeasure_law
  have := isProbabilityMeasure_orderStatLaw U.law 4 4
  have hm : Measurable fun x : Fin 2 → valueSet 1 2 => min ((x 0).1 1) ((x 1).1 1) :=
    (measurable_secondValue.comp (measurable_pi_apply 0)).min
      (measurable_secondValue.comp (measurable_pi_apply 1))
  have hp := (Measure.isProbabilityMeasure_map_iff (μ := Measure.pi fun _ : Fin 2 =>
    uniformValues 2) hm.aemeasurable).2 inferInstance
  have hF : ∀ y, lowerUniform.F y = 2 * U.F y - U.F y ^ 2 := fun y => by
    rcases le_or_gt y 0 with h | h
    · rw [ValueDist.F_eq_zero _ h, ValueDist.F_eq_zero _ h]
      norm_num
    rcases le_or_gt y 1 with h1 | h1
    · rw [lowerUniform_F ⟨h.le, h1⟩, ValueDist.uniformDist_F one_pos ⟨h.le, h1⟩, div_one]
    · rw [ValueDist.F_eq_one _ (by rw [lowerUniform_top]; exact_mod_cast h1.le),
        ValueDist.F_eq_one U (by rw [hU, ValueDist.uniformDist_ω]; exact_mod_cast h1.le)]
      norm_num
  refine Measure.ext_of_Iic _ _ fun y => ?_
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
  have h1 : (orderStatLaw U.law 4 4 (Set.Iic y)).toReal = 1 - (1 - U.F y) ^ 4 := by
    refine (orderStatCDF_eq_sum U.law (n := 4) (k := 4) (by norm_num) le_rfl y).trans ?_
    rw [orderStat_law_real_Iic]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  rw [h1, Measure.map_apply hm measurableSet_Iic]
  have h2 : (fun x : Fin 2 → valueSet 1 2 => min ((x 0).1 1) ((x 1).1 1)) ⁻¹' Set.Iic y =
      (Set.univ.pi fun _ : Fin 2 => {t : valueSet 1 2 | t.1 1 ≤ y}ᶜ)ᶜ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, min_le_iff, Set.mem_compl_iff, Set.mem_univ_pi,
      Fin.forall_fin_two, Set.mem_ofPred_eq]
    tauto
  have hs : MeasurableSet {t : valueSet 1 2 | t.1 1 ≤ y} :=
    measurableSet_le measurable_secondValue measurable_const
  change (Measure.pi fun _ : Fin 2 => uniformValues 2).real _ = _
  rw [h2, probReal_compl_eq_one_sub (MeasurableSet.univ_pi fun _ => hs.compl), measureReal_def,
    Measure.pi_pi, Fin.prod_univ_two, ENNReal.toReal_mul]
  change 1 - (uniformValues 2).real _ * (uniformValues 2).real _ = _
  rw [probReal_compl_eq_one_sub hs, lowerUniform_isSecondUnitLaw.cdf, hF]
  ring

/-- **Example 14.1** (Krishna, p. 207): the expected revenue of the Vickrey auction is `E[Y] = 1/5`,
where `Y` is the lowest of four independent draws from the uniform distribution on `[0, 1]`. -/
theorem example_14_1_vickrey_revenue :
    expRevenue (twoBidForm vickreyPay) (fun _ => uniformValues 2) (fun _ => valueBid) =
        ∫ y, y ∂(orderStatLaw (ValueDist.uniformDist 1 one_pos).law 4 4) ∧
      ∫ y, y ∂(orderStatLaw (ValueDist.uniformDist 1 one_pos).law 4 4) = 1 / 5 := by
  have hm : Measurable fun x : Fin 2 → valueSet 1 2 => min ((x 0).1 1) ((x 1).1 1) :=
    (measurable_secondValue.comp (measurable_pi_apply 0)).min
      (measurable_secondValue.comp (measurable_pi_apply 1))
  have h1 : expRevenue (twoBidForm vickreyPay) (fun _ => uniformValues 2) (fun _ => valueBid) =
      ∫ y, y ∂(orderStatLaw (ValueDist.uniformDist 1 one_pos).law 4 4) := by
    rw [← example_14_1_lowest, integral_map (f := fun y => y) hm.aemeasurable
      (by fun_prop)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change ∑ i : Fin 2, vickreyPay (valueBid (x i)) ((x (i + 1)).1 1) = _
    rw [Fin.sum_univ_two]
    change extraUnit ((x 0).1 1) ((x 1).1 1) * (x 1).1 1 +
      extraUnit ((x 1).1 1) ((x 0).1 1) * (x 0).1 1 = min ((x 0).1 1) ((x 1).1 1)
    unfold extraUnit
    rcases lt_trichotomy ((x 0).1 1) ((x 1).1 1) with h | h | h
    · simp [h, h.ne', not_lt.2 h.le, h.le]
    · simp [h]
      ring
    · simp [h, h.ne', not_lt.2 h.le, h.le]
  exact ⟨h1, h1.symm.trans example_14_1_revenue.1⟩

/-- **Example 14.1** (Krishna, p. 209): "the selling price is the lowest of the four bids", so the
expected revenue of the uniform-price auction is `3 E[β(Y)] = 3 E[Y²] = 1/5`, where `Y` is the
lowest of four independent draws from the uniform distribution on `[0, 1]`. -/
theorem example_14_1_uniform_revenue :
    expRevenue (twoBidForm uniformPay) (fun _ => uniformValues 2)
          (fun _ => uniformStrategy lowerUniform_top) =
        3 * ∫ y, y ^ 2 ∂(orderStatLaw (ValueDist.uniformDist 1 one_pos).law 4 4) ∧
      3 * ∫ y, y ^ 2 ∂(orderStatLaw (ValueDist.uniformDist 1 one_pos).law 4 4) = 1 / 5 := by
  have hm : Measurable fun x : Fin 2 → valueSet 1 2 => min ((x 0).1 1) ((x 1).1 1) :=
    (measurable_secondValue.comp (measurable_pi_apply 0)).min
      (measurable_secondValue.comp (measurable_pi_apply 1))
  have h1 : expRevenue (twoBidForm uniformPay) (fun _ => uniformValues 2)
      (fun _ => uniformStrategy lowerUniform_top) =
        3 * ∫ y, y ^ 2 ∂(orderStatLaw (ValueDist.uniformDist 1 one_pos).law 4 4) := by
    rw [← example_14_1_lowest, integral_map hm.aemeasurable (by fun_prop), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change ∑ i : Fin 2, uniformPay (uniformStrategy lowerUniform_top (x i))
      (uniformBid lowerUniform ((x (i + 1)).1 1)) = 3 * min ((x 0).1 1) ((x 1).1 1) ^ 2
    rw [Fin.sum_univ_two]
    change (1 + extraUnit (uniformBid lowerUniform ((x 0).1 1))
        (uniformBid lowerUniform ((x 1).1 1))) * min (uniformBid lowerUniform ((x 0).1 1))
          (uniformBid lowerUniform ((x 1).1 1)) +
      (1 + extraUnit (uniformBid lowerUniform ((x 1).1 1))
        (uniformBid lowerUniform ((x 0).1 1))) * min (uniformBid lowerUniform ((x 1).1 1))
          (uniformBid lowerUniform ((x 0).1 1)) = _
    have h0 := (x 0).2.2 1
    have h1 := (x 1).2.2 1
    rw [example_14_1_uniformBid h0, example_14_1_uniformBid h1]
    have h2 : min ((x 0).1 1 ^ 2) ((x 1).1 1 ^ 2) = min ((x 0).1 1) ((x 1).1 1) ^ 2 := by
      rcases le_total ((x 0).1 1) ((x 1).1 1) with h | h
      · rw [min_eq_left h, min_eq_left (pow_le_pow_left₀ h0.1 h 2)]
      · rw [min_eq_right h, min_eq_right (pow_le_pow_left₀ h1.1 h 2)]
    rw [min_comm ((x 1).1 1 ^ 2), h2]
    linear_combination (min ((x 0).1 1) ((x 1).1 1) ^ 2) *
      extraUnit_add ((x 0).1 1 ^ 2) ((x 1).1 1 ^ 2)
  exact ⟨h1, h1.symm.trans example_14_1_revenue.2.1⟩

/-! ### Two slips in the text -/

/-- **Equation (14.10)** (Krishna, p. 208) as printed: `∫₀ᶻ y λ_2(y) dL(y|z)`. As a function of `y`,
`L(y|z)` has the derivative `λ_2(y) L(y|z)`, so the printed formula has the factor `λ_2(y)` twice.
In Example 14.1 it gives `5/6` for `z = 1/2`, and not `β(1/2) = 1/4`. Without the first `λ_2(y)` the
formula is right, see `equation_14_10`. -/
theorem equation_14_10_printed_false :
    ∫ y in (0 : ℝ)..1 / 2, y * lowerUniform.hazardRate y * (lowerUniform.hazardRate y *
        Real.exp (-∫ t in y..1 / 2, lowerUniform.hazardRate t)) = 5 / 6 ∧
      uniformBid lowerUniform (1 / 2) = 1 / 4 := by
  refine ⟨?_, by rw [example_14_1_uniformBid ⟨by norm_num, by norm_num⟩]; norm_num⟩
  obtain ⟨h1, -⟩ := claim_14_integrating_factor lowerUniform_top (z := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  have h2 : ∫ y in (0 : ℝ)..1 / 2, y * lowerUniform.hazardRate y * (lowerUniform.hazardRate y *
      Real.exp (-∫ t in y..1 / 2, lowerUniform.hazardRate t)) =
        ∫ y in (0 : ℝ)..1 / 2, y * ((1 - y) ^ 4)⁻¹ := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hy => ?_)
    rw [Set.uIoc_of_le (by norm_num)] at hy
    have hy1 : y < 1 := hy.2.trans_lt (by norm_num)
    have h3 : (1 - y) ≠ 0 := (sub_pos.2 hy1).ne'
    rw [h1 y ⟨hy.1.le, hy.2⟩, ValueDist.hazardRate, lowerUniform_f ⟨hy.1, hy1⟩,
      lowerUniform_F ⟨hy.1.le, hy1.le⟩, lowerUniform_F ⟨by norm_num, by norm_num⟩,
      show 1 - (2 * y - y ^ 2) = (1 - y) ^ 2 by ring]
    field_simp
    norm_num
  have hne : ∀ y ∈ Set.uIcc (0 : ℝ) (1 / 2), (1 - y) ≠ 0 := fun y hy => by
    rw [Set.uIcc_of_le (by norm_num)] at hy
    have := hy.2
    intro h
    linarith
  have h5 : ∀ y ∈ Set.uIcc (0 : ℝ) (1 / 2), HasDerivAt
      (fun y : ℝ => 1 / 3 * ((1 - y) ^ 3)⁻¹ - 1 / 2 * ((1 - y) ^ 2)⁻¹)
        (y * ((1 - y) ^ 4)⁻¹) y := fun y hy => by
    have h3 := hne y hy
    have h4 : HasDerivAt (fun y : ℝ => 1 - y) (-1) y := (hasDerivAt_id y).const_sub 1
    refine ((((h4.fun_pow 3).fun_inv (pow_ne_zero 3 h3)).const_mul (1 / 3)).sub
      (((h4.fun_pow 2).fun_inv (pow_ne_zero 2 h3)).const_mul (1 / 2))).congr_deriv ?_
    field_simp
    push_cast
    ring
  have h6 : ContinuousOn (fun y : ℝ => y * ((1 - y) ^ 4)⁻¹) (Set.uIcc 0 (1 / 2)) :=
    continuousOn_id.mul (ContinuousOn.inv₀ (by fun_prop) fun y hy => pow_ne_zero 4 (hne y hy))
  rw [h2, intervalIntegral.integral_eq_sub_of_hasDerivAt h5 h6.intervalIntegrable]
  norm_num

/-- **Example 14.1** (Krishna, p. 211) as printed: "`m^D = ∫₀¹ m^D(x) dx_2 = 1/10`". Without the
density `f_2(x_2) = 2 (1 - x_2)` the integral is `1/6`. With it, it is `1/10`: see
`example_14_1_exAnte`. -/
theorem example_14_1_exAnte_printed_false :
    ∫ z in (0 : ℝ)..1, lowMean lowerUniform z = 1 / 6 := by
  have h2 : ∫ y in (0 : ℝ)..1, lowMean lowerUniform y =
      ∫ y in (0 : ℝ)..1, (y ^ 2 - 2 / 3 * y ^ 3) :=
    intervalIntegral.integral_congr fun y hy => by
      rw [Set.uIcc_of_le zero_le_one] at hy
      exact example_14_1_payment hy
  rw [h2, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  norm_num

end Krishna.MultiunitRevenue
