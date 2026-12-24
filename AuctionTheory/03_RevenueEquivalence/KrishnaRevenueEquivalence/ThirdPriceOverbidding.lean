/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaRevenueEquivalence.ThirdPriceEquilibrium

/-!
# Why bidders overbid in a third-price auction

Krishna, *Auction Theory*, p. 32. A bidder with value `x` considers a bid `b > x` against rivals who
follow an increasing strategy `β`. He gains, compared with the bid `x`, if `β(Y₂) < x < β(Y₁) < b`,
and loses if `x < β(Y₂)` and `β(Y₁) < b`.

* `claim_3_g_identity`: the difference of the two expected payoffs is `overbidGain - overbidLoss`.
* `overbidGain_eq`, `overbidLoss_eq`: the two terms as integrals.
* `claim_3_g`: a small overbid is profitable, for every increasing `β` that is continuous where it
  equals `x`.
* `overbidGain_order`, `overbidLoss_order`: with `ε = b - x`, the gain is of order `ε` exactly, and
  the loss is `O(ε³)`.
* `claim_3_g_printed_false`: the book says that the gain is of order `ε²`. In the uniform example
  with three bidders the gain is `ε x² / 4` and the loss is `ε³ / 12`. The conclusion of the
  argument is not affected.
-/

namespace Krishna.RevenueEquivalence

open MeasureTheory Filter Topology Asymptotics Krishna.Foundations Krishna.Foundations.ValueDist
  Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The expected gain from the bid `b` instead of `x`, for a bidder with value `x`: on the event
`β(Y₂) < x < β(Y₁) < b` he wins and earns `x - β(Y₂)`. -/
noncomputable def overbidGain (D : ValueDist) (β : ℝ → ℝ) (i : ι) (x b : ℝ) : ℝ :=
  ∫ y, {y : ι → ℝ | secondRival (fun j => β (y j)) i < x ∧ x < highestRival (fun j => β (y j)) i ∧
    highestRival (fun j => β (y j)) i < b}.indicator
      (fun y => x - secondRival (fun j => β (y j)) i) y ∂(Measure.pi fun _ : ι => D.law)

/-- The expected loss from the bid `b` instead of `x`, for a bidder with value `x`: on the event
`x < β(Y₂) ≤ β(Y₁) < b` he wins and loses `β(Y₂) - x`. -/
noncomputable def overbidLoss (D : ValueDist) (β : ℝ → ℝ) (i : ι) (x b : ℝ) : ℝ :=
  ∫ y, {y : ι → ℝ | x < secondRival (fun j => β (y j)) i ∧
    highestRival (fun j => β (y j)) i < b}.indicator
      (fun y => secondRival (fun j => β (y j)) i - x) y ∂(Measure.pi fun _ : ι => D.law)

/-! ### Integrability -/

theorem rivalSecond_integrable (D : ValueDist) (h3 : 3 ≤ Fintype.card ι) (i : ι) {ψ : ℝ → ℝ}
    (hψ : AEMeasurable ψ D.law) {C : ℝ} (hC : ∀ t ∈ openSupport D.ω, |ψ t| ≤ C) (c : ℝ) :
    Integrable (fun y : ι → ℝ => (Set.Iio c).indicator (fun _ => ψ (secondRival y i))
      (highestRival y i)) (Measure.pi fun _ => D.law) := by
  have := D.isProbabilityMeasure_law
  have hcard : Fintype.card {j // j ≠ i} = Fintype.card ι - 1 := by simp
  have hr : MeasurePreserving (fun y : ι → ℝ => fun j : {j // j ≠ i} => y j)
      (Measure.pi fun _ => D.law) (Measure.pi fun _ => D.law) :=
    ⟨measurable_pi_iff.2 fun j => measurable_pi_apply j.1, map_rivals D i⟩
  have hm : AEMeasurable (fun y : ι → ℝ => ψ (secondRival y i)) (Measure.pi fun _ => D.law) :=
    hψ.comp_quasiMeasurePreserving ((orderStat_quasiMeasurePreserving D (by norm_num)
      (by omega)).comp hr.quasiMeasurePreserving)
  have hs : MeasurableSet {y : ι → ℝ | highestRival y i < c} :=
    measurable_highestRival i measurableSet_Iio
  refine Integrable.of_bound (hm.indicator hs).aestronglyMeasurable C ?_
  filter_upwards [ae_values_mem D] with y hy
  have h1 := hC _ (rival_values_mem h3 i hy).2
  by_cases h : highestRival y i < c
  · rw [Set.indicator_of_mem (show highestRival y i ∈ Set.Iio c from h)]
    exact h1
  · rw [Set.indicator_of_notMem (show highestRival y i ∉ Set.Iio c from h), norm_zero]
    exact (abs_nonneg _).trans h1

theorem bid_mul_highestPDF_integrable (D : ValueDist) {β : ℝ → ℝ}
    (hβ : MonotoneOn β (halfSupport D.ω)) {m : ℕ} (hm : 1 ≤ m) {z : ℝ} (hz : z ∈ halfSupport D.ω) :
    IntervalIntegrable (fun y => β y * highestPDF D m y) volume 0 z := by
  have hsub : ∀ y ∈ Set.Ioc 0 z, y ∈ halfSupport D.ω := fun y hy => half_of_le hz hy.1.le hy.2
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hz.1]
  refine Integrable.bdd_mul (c := |β 0| + |β z|)
    (highestPDF_integrable D hm).1.integrableOn
    (aemeasurable_restrict_of_monotoneOn measurableSet_Ioc (hβ.mono hsub)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  have h1 := hβ (zero_mem_half D.ω_pos) (hsub y hy) hy.1.le
  have h2 := hβ (hsub y hy) hz hy.2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [neg_abs_le (β 0), le_abs_self (β z), abs_nonneg (β 0),
    abs_nonneg (β z)]

theorem profit_mul_integrable (D : ValueDist) {β : ℝ → ℝ} (hβ : MonotoneOn β (halfSupport D.ω))
    {n : ℕ} (hn : 2 ≤ n) {z : ℝ} (hz : z ∈ halfSupport D.ω) (x c : ℝ) :
    IntervalIntegrable (fun y => (x - β y) * secondBelowPDF D n c y) volume 0 z := by
  have hc : Continuous fun y => (n : ℝ) * (D.F c - D.F y) :=
    continuous_const.mul (continuous_const.sub D.F_continuous)
  have h1 := (((highestPDF_integrable D (by omega : 1 ≤ n - 1)).1.intervalIntegrable
    (a := 0) (b := z)).const_mul x).sub
    (bid_mul_highestPDF_integrable D hβ (m := n - 1) (by omega) hz)
  refine (h1.continuousOn_mul hc.continuousOn).congr (fun y _ => ?_)
  simp only [secondBelowPDF]
  ring

/-- `∫₀ᶻ n (F(z) - F(y)) f₁^{(n-1)}(y) dy = F(z)ⁿ`: the total mass of the density of `Y₂` on the
event `Y₁ < z`. -/
theorem secondBelowPDF_total (D : ValueDist) {n : ℕ} (hn : 2 ≤ n) {z : ℝ} (hz : 0 ≤ z) :
    ∫ y in (0 : ℝ)..z, secondBelowPDF D n z y = D.F z ^ n := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have h := rivalSecond_integral D (κ := Fin n) (Fintype.card_fin n) hn
    (ψ := fun _ => 1) aemeasurable_const hz
  simp only [one_mul] at h
  rw [← h, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  have h1 := orderStatLaw_one_Iio D.law (m := n) (by omega) z
  rw [orderStatLaw, Measure.map_apply (measurable_orderStat 1) measurableSet_Iio, D.law_Iic,
    ← ENNReal.ofReal_pow (D.F_nonneg z)] at h1
  rw [show {x : Fin n → ℝ | orderStat 1 x < z} = orderStat 1 ⁻¹' Set.Iio z from rfl, h1,
    ENNReal.toReal_ofReal (pow_nonneg (D.F_nonneg z) _)]

/-! ### The gain and the loss -/

/-- The expected payoff from the bid `β(z)`: `∫₀ᶻ (x - β(y)) (N-1) (F(z) - F(y)) f₁^{(N-2)}(y) dy`.
-/
theorem thirdPrice_interimPayoff (h3 : 3 ≤ Fintype.card ι) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) (h0 : 0 ≤ β 0) (i : ι) (x : ℝ) {z : ℝ}
    (hz : z ∈ halfSupport D.ω) :
    (thirdPrice ι 0).interimPayoff (fun _ => D.law) (fun _ => β) i x (β z) =
      ∫ y in (0 : ℝ)..z, (x - β y) * secondBelowPDF D (Fintype.card ι - 1) z y := by
  have := D.isProbabilityMeasure_law
  have hm := half_aemeasurable hβ.monotoneOn
  have hz0 : 0 ≤ β z := h0.trans (hβ.monotoneOn (zero_mem_half D.ω_pos) hz hz.1)
  have hi := profit_mul_integrable D hβ.monotoneOn (n := Fintype.card ι - 1) (by omega) hz
  rw [Format.interimPayoff_eq (fun _ => hm) ((thirdPrice_paysAtMostBid h3).integrable
    (thirdPrice_isMeasurable 0) hm i _), half_winChance (r := (thirdPrice ι 0).reserve) hβ i hz hz0,
    thirdPrice_interimPayment h3 hβ h0 i hz0 hz.1
      fun _ hy => hβ.lt_iff_lt (openSupport_subset_half _ hy) hz,
    ← secondBelowPDF_total D (by omega) hz.1, ← intervalIntegral.integral_mul_const]
  have h1 := hi 0 z
  have h2 := (hi 1 z).sub h1
  rw [← intervalIntegral.integral_sub]
  · exact intervalIntegral.integral_congr fun y _ => by ring
  · exact ((h2.mul_const x)).congr fun y _ => by ring
  · exact h1.neg.congr fun y _ => by rw [Pi.neg_apply]; ring

/-- The gain from the bid `b = β(z₁)` instead of `x = β(z₀)` is
`(N-1) (F(z₁) - F(z₀)) ∫₀^{z₀} (x - β(y)) f₁^{(N-2)}(y) dy`. -/
theorem overbidGain_eq (h3 : 3 ≤ Fintype.card ι) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) (i : ι) {z₀ z₁ : ℝ}
    (hz₀ : z₀ ∈ halfSupport D.ω) (hz₁ : z₁ ∈ halfSupport D.ω) (h01 : z₀ ≤ z₁) :
    overbidGain D β i (β z₀) (β z₁) =
      ((Fintype.card ι - 1 : ℕ) : ℝ) * (D.F z₁ - D.F z₀) *
        ∫ y in (0 : ℝ)..z₀, (β z₀ - β y) * highestPDF D (Fintype.card ι - 2) y := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have hne : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hN1 : Fintype.card ι - 1 - 1 = Fintype.card ι - 2 := by omega
  set ψ : ℝ → ℝ := (Set.Iio z₀).indicator fun t => β z₀ - β t with hψ
  have hψm : AEMeasurable ψ D.law :=
    (aemeasurable_const.sub (half_aemeasurable hβ.monotoneOn)).indicator measurableSet_Iio
  have hz := zero_mem_half D.ω_pos
  have hψb : ∀ t ∈ openSupport D.ω, |ψ t| ≤ β z₀ - β 0 := by
    intro t ht
    have ht' := openSupport_subset_half _ ht
    have h1 := hβ.monotoneOn hz ht' ht'.1
    by_cases h : t < z₀
    · have h2 := hβ ht' hz₀ h
      rw [hψ, Set.indicator_of_mem (show t ∈ Set.Iio z₀ from h), abs_of_nonneg (by linarith)]
      linarith
    · rw [hψ, Set.indicator_of_notMem (show t ∉ Set.Iio z₀ from h), abs_zero, sub_nonneg]
      exact hβ.monotoneOn hz hz₀ hz₀.1
  have hae : ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law), ∀ j, y j ≠ z₀ :=
    ae_all_iff.2 fun j => ae_pi_of_ae (μ := fun _ => D.law) (Measure.ae_ne D.law z₀)
  have h1 : overbidGain D β i (β z₀) (β z₁) =
      ∫ y : ι → ℝ, ((Set.Iio z₁).indicator (fun _ => ψ (secondRival y i)) (highestRival y i) -
        (Set.Iio z₀).indicator (fun _ => ψ (secondRival y i)) (highestRival y i))
          ∂(Measure.pi fun _ => D.law) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_values_mem D, hae] with y hy hyne
    obtain ⟨e1, e2⟩ := rival_bids h3 hβ.monotoneOn i hy
    obtain ⟨m1, m2⟩ := rival_values_mem h3 i hy
    have m1' := openSupport_subset_half _ m1
    have m2' := openSupport_subset_half _ m2
    obtain ⟨j, -, hj⟩ := exists_highestRival_eq y i
    have hne1 : highestRival y i ≠ z₀ := hj ▸ hyne j
    have hle := secondRival_le h3 y i
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Iio, hψ, e1, e2,
      hβ.lt_iff_lt m2' hz₀, hβ.lt_iff_lt hz₀ m1', hβ.lt_iff_lt m1' hz₁]
    by_cases a : secondRival y i < z₀
    · rcases lt_or_gt_of_ne hne1 with b | b
      · simp [a, b, b.not_gt, b.trans_le h01]
      · simp [a, b, b.not_gt]
    · have b : ¬ highestRival y i < z₀ := fun h => a (hle.trans_lt h)
      simp [a, b]
  have hsplit : ∀ c, ∀ z ∈ Set.Icc z₀ z₁, ∫ t in (0 : ℝ)..z,
      ψ t * secondBelowPDF D (Fintype.card ι - 1) c t =
        ∫ t in (0 : ℝ)..z₀, (β z₀ - β t) * secondBelowPDF D (Fintype.card ι - 1) c t := by
    intro c z hz'
    have g1 : Set.EqOn (fun t => ψ t * secondBelowPDF D (Fintype.card ι - 1) c t)
        (fun t => (β z₀ - β t) * secondBelowPDF D (Fintype.card ι - 1) c t) (Set.uIcc 0 z₀) := by
      intro t ht
      rw [Set.uIcc_of_le hz₀.1] at ht
      rcases ht.2.eq_or_lt with h | h
      · simp [hψ, h]
      · simp [hψ, h]
    have g2 : Set.EqOn (fun t => ψ t * secondBelowPDF D (Fintype.card ι - 1) c t)
        (fun _ => 0) (Set.uIcc z₀ z) := by
      intro t ht
      rw [Set.uIcc_of_le hz'.1] at ht
      simp [hψ, ht.1]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := z₀)
      ((profit_mul_integrable D hβ.monotoneOn (by omega) hz₀ _ c).congr fun t ht =>
        (g1 (Set.uIoc_subset_uIcc ht)).symm)
      (intervalIntegrable_const.congr fun t ht => (g2 (Set.uIoc_subset_uIcc ht)).symm),
      intervalIntegral.integral_congr g1, intervalIntegral.integral_congr g2]
    simp
  rw [h1, integral_sub (rivalSecond_integrable D h3 i hψm hψb _)
    (rivalSecond_integrable D h3 i hψm hψb _), secondRival_integral D h3 i hψm hz₁.1,
    secondRival_integral D h3 i hψm hz₀.1, hsplit _ _ ⟨h01, le_rfl⟩, hsplit _ _ ⟨le_rfl, h01⟩,
    ← intervalIntegral.integral_sub
      (profit_mul_integrable D hβ.monotoneOn (by omega) hz₀ _ _)
      (profit_mul_integrable D hβ.monotoneOn (by omega) hz₀ _ _),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [secondBelowPDF, hN1]
  ring

/-- The loss from the bid `b = β(z₁)` instead of `x = β(z₀)` is
`∫_{z₀}^{z₁} (β(y) - x) (N-1) (F(z₁) - F(y)) f₁^{(N-2)}(y) dy`. -/
theorem overbidLoss_eq (h3 : 3 ≤ Fintype.card ι) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) (i : ι) {z₀ z₁ : ℝ}
    (hz₀ : z₀ ∈ halfSupport D.ω) (hz₁ : z₁ ∈ halfSupport D.ω) (h01 : z₀ ≤ z₁) :
    overbidLoss D β i (β z₀) (β z₁) =
      ∫ y in z₀..z₁, (β y - β z₀) * secondBelowPDF D (Fintype.card ι - 1) z₁ y := by
  have := D.isProbabilityMeasure_law
  set ψ : ℝ → ℝ := (Set.Ioi z₀).indicator fun t => β t - β z₀ with hψ
  have hψm : AEMeasurable ψ D.law :=
    ((half_aemeasurable hβ.monotoneOn).sub aemeasurable_const).indicator measurableSet_Ioi
  have h1 : overbidLoss D β i (β z₀) (β z₁) =
      ∫ y : ι → ℝ, (Set.Iio z₁).indicator (fun _ => ψ (secondRival y i)) (highestRival y i)
          ∂(Measure.pi fun _ => D.law) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_values_mem D] with y hy
    obtain ⟨e1, e2⟩ := rival_bids h3 hβ.monotoneOn i hy
    obtain ⟨m1, m2⟩ := rival_values_mem h3 i hy
    have m1' := openSupport_subset_half _ m1
    have m2' := openSupport_subset_half _ m2
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Iio, Set.mem_Ioi, hψ, e1, e2,
      hβ.lt_iff_lt hz₀ m2', hβ.lt_iff_lt m1' hz₁]
    by_cases a : z₀ < secondRival y i <;> by_cases b : highestRival y i < z₁ <;> simp [a, b]
  have g1 : Set.EqOn (fun t => ψ t * secondBelowPDF D (Fintype.card ι - 1) z₁ t)
      (fun _ => 0) (Set.uIcc 0 z₀) := by
    intro t ht
    rw [Set.uIcc_of_le hz₀.1] at ht
    simp [hψ, ht.2]
  have g2 : Set.EqOn (fun t => ψ t * secondBelowPDF D (Fintype.card ι - 1) z₁ t)
      (fun t => (β t - β z₀) * secondBelowPDF D (Fintype.card ι - 1) z₁ t) (Set.uIcc z₀ z₁) := by
    intro t ht
    rw [Set.uIcc_of_le h01] at ht
    rcases ht.1.eq_or_lt with h | h
    · simp [hψ, ← h]
    · simp [hψ, h]
  have hi : IntervalIntegrable (fun t => (β t - β z₀) *
      secondBelowPDF D (Fintype.card ι - 1) z₁ t) volume z₀ z₁ := by
    refine ((profit_mul_integrable D hβ.monotoneOn (n := Fintype.card ι - 1) (by omega) hz₁
      (β z₀) z₁).neg.mono_set ?_).congr fun t _ => by simp only [Pi.neg_apply]; ring
    rw [Set.uIcc_of_le h01, Set.uIcc_of_le hz₁.1]
    exact Set.Icc_subset_Icc_left hz₀.1
  rw [h1, secondRival_integral D h3 i hψm hz₁.1,
    ← intervalIntegral.integral_add_adjacent_intervals (b := z₀)
      (intervalIntegrable_const.congr fun t ht => (g1 (Set.uIoc_subset_uIcc ht)).symm)
      (hi.congr fun t ht => (g2 (Set.uIoc_subset_uIcc ht)).symm),
    intervalIntegral.integral_congr g1, intervalIntegral.integral_congr g2]
  simp

/-- **p. 32** (Krishna): for a bidder with value `x = β(z₀)`, the bid `b = β(z₁) > x` differs from
the bid `x` by the gain on `β(Y₂) < x < β(Y₁) < b` minus the loss on `x < β(Y₂) ≤ β(Y₁) < b`. -/
theorem claim_3_g_identity (h3 : 3 ≤ Fintype.card ι) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) (h0 : 0 ≤ β 0) (i : ι) {z₀ z₁ : ℝ}
    (hz₀ : z₀ ∈ halfSupport D.ω) (hz₁ : z₁ ∈ halfSupport D.ω) (h01 : z₀ ≤ z₁) :
    (thirdPrice ι 0).interimPayoff (fun _ => D.law) (fun _ => β) i (β z₀) (β z₁) -
        (thirdPrice ι 0).interimPayoff (fun _ => D.law) (fun _ => β) i (β z₀) (β z₀) =
      overbidGain D β i (β z₀) (β z₁) - overbidLoss D β i (β z₀) (β z₁) := by
  have hN1 : Fintype.card ι - 1 - 1 = Fintype.card ι - 2 := by omega
  have hi := profit_mul_integrable D hβ.monotoneOn (n := Fintype.card ι - 1) (by omega) hz₁
    (β z₀) z₁
  have hi0 : ∀ c, IntervalIntegrable (fun y => (β z₀ - β y) *
      secondBelowPDF D (Fintype.card ι - 1) c y) volume 0 z₀ := fun c =>
    profit_mul_integrable D hβ.monotoneOn (by omega) hz₀ _ c
  have hi1 := hi.mono_set (c := z₀) (d := z₁) (by
    rw [Set.uIcc_of_le h01, Set.uIcc_of_le hz₁.1]
    exact Set.Icc_subset_Icc_left hz₀.1)
  rw [thirdPrice_interimPayoff h3 hβ h0 i _ hz₁, thirdPrice_interimPayoff h3 hβ h0 i _ hz₀,
    overbidGain_eq h3 hβ i hz₀ hz₁ h01, overbidLoss_eq h3 hβ i hz₀ hz₁ h01,
    ← intervalIntegral.integral_add_adjacent_intervals (hi0 z₁) hi1]
  have e1 : ∫ y in z₀..z₁, (β y - β z₀) * secondBelowPDF D (Fintype.card ι - 1) z₁ y =
      -∫ y in z₀..z₁, (β z₀ - β y) * secondBelowPDF D (Fintype.card ι - 1) z₁ y := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun y _ => by ring
  have e2 : (∫ y in (0 : ℝ)..z₀, (β z₀ - β y) * secondBelowPDF D (Fintype.card ι - 1) z₁ y) -
      ∫ y in (0 : ℝ)..z₀, (β z₀ - β y) * secondBelowPDF D (Fintype.card ι - 1) z₀ y =
      ((Fintype.card ι - 1 : ℕ) : ℝ) * (D.F z₁ - D.F z₀) *
        ∫ y in (0 : ℝ)..z₀, (β z₀ - β y) * highestPDF D (Fintype.card ι - 2) y := by
    rw [← intervalIntegral.integral_sub (hi0 _) (hi0 _), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [secondBelowPDF, hN1]
    ring
  linarith

/-- The constant in the gain is positive. -/
theorem overbid_const_pos (D : ValueDist) {β : ℝ → ℝ} (hβ : StrictMonoOn β (halfSupport D.ω))
    {m : ℕ} (hm : 1 ≤ m) {z₀ : ℝ} (hz₀ : z₀ ∈ openSupport D.ω) :
    0 < ∫ y in (0 : ℝ)..z₀, (β z₀ - β y) * highestPDF D m y := by
  have hz := openSupport_subset_half _ hz₀
  have hi : IntervalIntegrable (fun y => (β z₀ - β y) * highestPDF D m y) volume 0 z₀ :=
    (((highestPDF_integrable D hm).1.intervalIntegrable.const_mul (β z₀)).sub
      (bid_mul_highestPDF_integrable D hβ.monotoneOn hm hz)).congr fun y _ => by ring
  refine intervalIntegral.intervalIntegral_pos_of_pos_on hi (fun y hy => ?_) hz₀.1
  have hy' : y ∈ openSupport D.ω := ⟨hy.1, (EReal.coe_lt_coe_iff.2 hy.2).trans hz₀.2⟩
  exact mul_pos (sub_pos.2 (hβ (openSupport_subset_half _ hy') hz hy.2))
    (mul_pos (mul_pos (by exact_mod_cast hm) (pow_pos (D.F_pos hy.1) _)) (D.f_pos_of_mem hy'))

/-- The loss is at most `(N-1) (b - x) (F(z₁) - F(z₀)) (F(z₁)^{N-2} - F(z₀)^{N-2})`. -/
theorem overbidLoss_le (h3 : 3 ≤ Fintype.card ι) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) (i : ι) {z₀ z₁ : ℝ}
    (hz₀ : z₀ ∈ halfSupport D.ω) (hz₁ : z₁ ∈ halfSupport D.ω) (h01 : z₀ ≤ z₁) :
    0 ≤ overbidLoss D β i (β z₀) (β z₁) ∧
      overbidLoss D β i (β z₀) (β z₁) ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * (β z₁ - β z₀) *
        (D.F z₁ - D.F z₀) * (D.F z₁ ^ (Fintype.card ι - 2) - D.F z₀ ^ (Fintype.card ι - 2)) := by
  have hN1 : Fintype.card ι - 1 - 1 = Fintype.card ι - 2 := by omega
  have hmem : ∀ y ∈ Set.Icc z₀ z₁, y ∈ halfSupport D.ω := fun y hy =>
    half_of_le hz₁ (hz₀.1.trans hy.1) hy.2
  have hh : ∀ a b, IntervalIntegrable (highestPDF D (Fintype.card ι - 2)) volume a b :=
    fun a b => (highestPDF_integrable D (by omega)).1.intervalIntegrable
  rw [overbidLoss_eq h3 hβ i hz₀ hz₁ h01]
  constructor
  · refine intervalIntegral.integral_nonneg h01 fun y hy => mul_nonneg
      (sub_nonneg.2 (hβ.monotoneOn hz₀ (hmem y hy) hy.1)) (secondBelowPDF_nonneg D _ hy.2)
  · have hint : ∫ y in z₀..z₁, highestPDF D (Fintype.card ι - 2) y =
        D.F z₁ ^ (Fintype.card ι - 2) - D.F z₀ ^ (Fintype.card ι - 2) := by
      have e : ∀ z, ∫ y in (0 : ℝ)..z, highestPDF D (Fintype.card ι - 2) y =
          D.F z ^ (Fintype.card ι - 2) := fun z => by
        have := (highestDist D (Fintype.card ι - 2) (by omega)).F_eq_integral z
        rw [highestDist_F] at this
        exact this.symm
      rw [← e z₁, ← e z₀, intervalIntegral.integral_interval_sub_left (hh _ _) (hh _ _)]
    rw [← hint, ← intervalIntegral.integral_const_mul]
    have hi : IntervalIntegrable (fun t => (β t - β z₀) *
        secondBelowPDF D (Fintype.card ι - 1) z₁ t) volume z₀ z₁ := by
      refine ((profit_mul_integrable D hβ.monotoneOn (n := Fintype.card ι - 1) (by omega) hz₁
        (β z₀) z₁).neg.mono_set ?_).congr fun t _ => by simp only [Pi.neg_apply]; ring
      rw [Set.uIcc_of_le h01, Set.uIcc_of_le hz₁.1]
      exact Set.Icc_subset_Icc_left hz₀.1
    refine intervalIntegral.integral_mono_on h01 hi ((hh _ _).const_mul _) fun y hy => ?_
    have h1 : 0 ≤ β y - β z₀ := sub_nonneg.2 (hβ.monotoneOn hz₀ (hmem y hy) hy.1)
    have h2 : β y - β z₀ ≤ β z₁ - β z₀ := by
      linarith [hβ.monotoneOn (hmem y hy) hz₁ hy.2]
    have h3' : 0 ≤ D.F z₁ - D.F y := sub_nonneg.2 (D.F_mono hy.2)
    have h4 : D.F z₁ - D.F y ≤ D.F z₁ - D.F z₀ := by linarith [D.F_mono hy.1]
    have h5 : 0 ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * highestPDF D (Fintype.card ι - 2) y :=
      mul_nonneg (Nat.cast_nonneg _) (highestPDF_nonneg D _ y)
    have h6 := mul_le_mul_of_nonneg_right (mul_le_mul h2 h4 h3' (h1.trans h2)) h5
    simp only [secondBelowPDF, hN1]
    linarith

/-- **p. 32** (Krishna): "it is optimal to bid higher than one's value in a third-price auction". If
the rivals follow a strictly increasing strategy `β` with nonnegative bids, and `β` is continuous at
the point `z₀` where it equals `x`, every bid slightly above the value `x` is strictly better than
the bid `x`. -/
theorem claim_3_g (h3 : 3 ≤ Fintype.card ι) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) (h0 : 0 ≤ β 0) (i : ι) {z₀ : ℝ}
    (hz₀ : z₀ ∈ openSupport D.ω) (hc : ContinuousAt β z₀) :
    ∀ᶠ z in 𝓝[>] z₀, β z₀ < β z ∧
      (thirdPrice ι 0).interimPayoff (fun _ => D.law) (fun _ => β) i (β z₀) (β z₀) <
        (thirdPrice ι 0).interimPayoff (fun _ => D.law) (fun _ => β) i (β z₀) (β z) := by
  have hz := openSupport_subset_half _ hz₀
  have hC := overbid_const_pos D hβ (m := Fintype.card ι - 2) (by omega) hz₀
  set C := ∫ y in (0 : ℝ)..z₀, (β z₀ - β y) * highestPDF D (Fintype.card ι - 2) y with hCdef
  have hlim : ∀ᶠ z in 𝓝[>] z₀, β z < β z₀ + C :=
    (hc.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by linarith))
  filter_upwards [hlim, self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((isOpen_openSupport D.ω).mem_nhds hz₀)] with z h1 h2 h3'
  have hz1 := openSupport_subset_half _ h3'
  have h2' : z₀ < z := h2
  have hF : 0 < D.F z - D.F z₀ := sub_pos.2 (D.F_strictMonoOn (halfSupport_subset_closed _ hz)
    (halfSupport_subset_closed _ hz1) h2')
  have hN : (0 : ℝ) < ((Fintype.card ι - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card ι - 1)
  have hb := hβ hz hz1 h2'
  refine ⟨hb, ?_⟩
  have e := claim_3_g_identity h3 hβ h0 i hz hz1 h2'.le
  have hl := (overbidLoss_le h3 hβ i hz hz1 h2'.le).2
  rw [overbidGain_eq h3 hβ i hz hz1 h2'.le, ← hCdef] at e
  have hle : D.F z ^ (Fintype.card ι - 2) - D.F z₀ ^ (Fintype.card ι - 2) ≤ 1 := by
    have a1 := pow_le_one₀ (n := Fintype.card ι - 2) (D.F_nonneg z) (D.F_le_one z)
    have a2 := pow_nonneg (D.F_nonneg z₀) (Fintype.card ι - 2)
    linarith
  have hp : 0 ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * (β z - β z₀) * (D.F z - D.F z₀) :=
    mul_nonneg (mul_nonneg hN.le (sub_pos.2 hb).le) hF.le
  have h5 := mul_le_mul_of_nonneg_left hle hp
  have h6 : 0 < ((Fintype.card ι - 1 : ℕ) : ℝ) * (D.F z - D.F z₀) * (C - (β z - β z₀)) :=
    mul_pos (mul_pos hN hF) (by linarith)
  linarith

/-- **p. 32** (Krishna), corrected: the gain is of order `ε = b - x` exactly. If `β` has a positive
derivative `d` at `z₀`, where `β(z₀) = x`, the ratio of the gain to `b - x` has a positive limit as
`b = β(z)` decreases to `x`. -/
theorem overbidGain_order (h3 : 3 ≤ Fintype.card ι) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) (i : ι) {z₀ : ℝ} (hz₀ : z₀ ∈ openSupport D.ω) {d : ℝ}
    (hd : HasDerivAt β d z₀) (hd0 : 0 < d) :
    ∃ L, 0 < L ∧ Tendsto (fun z => overbidGain D β i (β z₀) (β z) / (β z - β z₀)) (𝓝[>] z₀)
      (𝓝 L) := by
  have hz := openSupport_subset_half _ hz₀
  have hC := overbid_const_pos D hβ (m := Fintype.card ι - 2) (by omega) hz₀
  set C := ∫ y in (0 : ℝ)..z₀, (β z₀ - β y) * highestPDF D (Fintype.card ι - 2) y with hCdef
  have hN : (0 : ℝ) < ((Fintype.card ι - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card ι - 1)
  refine ⟨((Fintype.card ι - 1 : ℕ) : ℝ) * C * (D.f z₀ / d),
    mul_pos (mul_pos hN hC) (div_pos (D.f_pos_of_mem hz₀) hd0), ?_⟩
  have hs : 𝓝[>] z₀ ≤ 𝓝[≠] z₀ := nhdsWithin_mono _ fun z (hz : z₀ < z) => hz.ne'
  have h1 := (hasDerivAt_iff_tendsto_slope.1 (D.hasDerivAt_F hz₀)).mono_left hs
  have h2 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left hs
  refine ((h1.div h2 hd0.ne').const_mul (((Fintype.card ι - 1 : ℕ) : ℝ) * C)).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((isOpen_openSupport D.ω).mem_nhds hz₀)] with z h4 h5
  have h4' : 0 < z - z₀ := sub_pos.2 h4
  have hz1 := openSupport_subset_half _ h5
  have h6 : 0 < β z - β z₀ := sub_pos.2 (hβ hz hz1 h4)
  rw [overbidGain_eq h3 hβ i hz hz1 (le_of_lt h4), ← hCdef, Pi.div_apply, slope_def_field,
    slope_def_field]
  field_simp

/-- **p. 32** (Krishna): the loss is of order `ε³`, where `ε = b - x`. -/
theorem overbidLoss_order (h3 : 3 ≤ Fintype.card ι) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) (i : ι) {z₀ : ℝ} (hz₀ : z₀ ∈ openSupport D.ω) {d : ℝ}
    (hd : HasDerivAt β d z₀) (hd0 : 0 < d) :
    (fun z => overbidLoss D β i (β z₀) (β z)) =O[𝓝[>] z₀] fun z => (β z - β z₀) ^ 3 := by
  have hz := openSupport_subset_half _ hz₀
  have hN : (0 : ℝ) < ((Fintype.card ι - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card ι - 1)
  have hinv : (fun z => z - z₀) =O[𝓝[>] z₀] fun z => β z - β z₀ :=
    ((HasDerivAtFilter.isTheta_sub hd hd0.ne').isBigO_symm.comp_tendsto
      (tendsto_id.prodMk (tendsto_const_pure (b := z₀)))).mono nhdsWithin_le_nhds
  have h1 : (fun z => D.F z - D.F z₀) =O[𝓝[>] z₀] fun z => β z - β z₀ :=
    ((D.hasDerivAt_F hz₀).isBigO_sub.mono nhdsWithin_le_nhds).trans hinv
  have h2 : (fun z => D.F z ^ (Fintype.card ι - 2) - D.F z₀ ^ (Fintype.card ι - 2)) =O[𝓝[>] z₀]
      fun z => β z - β z₀ :=
    ((hasDerivAt_F_pow D (Fintype.card ι - 2) hz₀).isBigO_sub.mono nhdsWithin_le_nhds).trans hinv
  have h4 := ((((isBigO_refl (fun z => β z - β z₀) (𝓝[>] z₀)).const_mul_left
    ((Fintype.card ι - 1 : ℕ) : ℝ)).mul h1).mul h2)
  refine IsBigO.trans (IsBigO.of_bound 1 ?_) (h4.congr_right fun z => by ring)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((isOpen_openSupport D.ω).mem_nhds hz₀)] with z h5 h6
  obtain ⟨a, b⟩ := overbidLoss_le h3 hβ i hz (openSupport_subset_half _ h6) (le_of_lt h5)
  rw [one_mul, Real.norm_of_nonneg a]
  exact b.trans (Real.le_norm_self _)

/-- **p. 32** (Krishna), the uniform example with three bidders, `β(y) = 2 y`: with value `x` and
bid `b`, the gain is `(b - x) x² / 4` and the loss is `(b - x)³ / 12`. -/
theorem overbid_uniform (h3 : Fintype.card ι = 3) (i : ι) {x b : ℝ} (hx : 0 ≤ x) (hxb : x ≤ b)
    (hb : b < 2) :
    overbidGain (uniformDist 1 one_pos) (fun y => 2 * y) i x b = (b - x) * x ^ 2 / 4 ∧
      overbidLoss (uniformDist 1 one_pos) (fun y => 2 * y) i x b = (b - x) ^ 3 / 12 := by
  have hβ : StrictMonoOn (fun y : ℝ => 2 * y) (halfSupport (uniformDist 1 one_pos).ω) :=
    fun a _ b _ hab => by simp only; linarith
  have hm : ∀ z : ℝ, 0 ≤ z → z < 1 → z ∈ halfSupport (uniformDist 1 one_pos).ω := fun z h1 h2 => by
    rw [uniformDist_ω, halfSupport_coe]; exact ⟨h1, h2⟩
  have hF : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → (uniformDist 1 one_pos).F z = z := fun z h1 h2 => by
    rw [uniformDist_F one_pos ⟨h1, h2⟩, div_one]
  have hh : ∀ z ∈ Set.Ioo (0 : ℝ) 1, highestPDF (uniformDist 1 one_pos) 1 z = 1 := fun z hz => by
    rw [highestPDF, uniformDist_f one_pos hz]; norm_num
  have hz0 := hm (x / 2) (by linarith) (by linarith)
  have hz1 := hm (b / 2) (by linarith) (by linarith)
  have e1 := overbidGain_eq (by omega) hβ i hz0 hz1 (by linarith)
  have e2 := overbidLoss_eq (by omega) hβ i hz0 hz1 (by linarith)
  simp only [mul_div_cancel₀ _ (two_ne_zero' ℝ), h3, Nat.add_one_sub_one,
    show 3 - 2 = 1 from rfl] at e1 e2
  constructor
  · rw [e1, hF _ (by linarith) (by linarith), hF _ (by linarith) (by linarith)]
    have : ∫ y in (0 : ℝ)..(x / 2), (x - 2 * y) * highestPDF (uniformDist 1 one_pos) 1 y =
        ∫ y in (0 : ℝ)..(x / 2), (x - 2 * y) := by
      refine intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun y hy => ?_
      simp only [hh y ⟨hy.1, by linarith [hy.2]⟩, mul_one]
    have hc : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 (x / 2) :=
      fun f hf => hf.intervalIntegrable _ _
    rw [this, intervalIntegral.integral_sub (hc _ (by fun_prop)) (hc _ (by fun_prop)),
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    push_cast
    ring
  · rw [e2]
    have : ∫ y in (x / 2)..(b / 2), (2 * y - x) * secondBelowPDF (uniformDist 1 one_pos) 2 (b / 2) y
        = ∫ y in (x / 2)..(b / 2), (2 * (b + x) * y - 4 * y ^ 2 - x * b) := by
      refine intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun y hy => ?_
      have h1 : 0 < y := by linarith [hy.1]
      have h2 : y < 1 := by linarith [hy.2]
      simp only [secondBelowPDF, hF (b / 2) (by linarith) (by linarith), hF y h1.le h2.le,
        hh y ⟨h1, h2⟩]
      push_cast
      ring
    have hc : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume (x / 2) (b / 2) :=
      fun f hf => hf.intervalIntegrable _ _
    rw [this, intervalIntegral.integral_sub (hc _ (by fun_prop)) (hc _ (by fun_prop)),
      intervalIntegral.integral_sub (hc _ (by fun_prop)) (hc _ (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
      integral_pow, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    push_cast
    ring

/-- **p. 32** (Krishna), as printed: "when `b - x ≡ ε` is small, the gain in the first case is of
order `ε²`". This is false: in the equilibrium for three bidders with uniform values, the gain is
`ε x² / 4`, which is not bounded by any multiple of `ε²`. The gain is larger than the book says, so
its conclusion holds all the more. -/
theorem claim_3_g_printed_false (h3 : Fintype.card ι = 3) (i : ι) {x : ℝ} (hx : 0 < x)
    (hx2 : x < 2) : ¬ (fun b => overbidGain (uniformDist 1 one_pos) (fun y => 2 * y) i x b)
      =O[𝓝[>] x] fun b => (b - x) ^ 2 := by
  intro h
  obtain ⟨C, hC⟩ := h.bound
  have hlim : Tendsto (fun b : ℝ => C * (b - x)) (𝓝[>] x) (𝓝 0) := by
    have : Tendsto (fun b : ℝ => C * (b - x)) (𝓝 x) (𝓝 (C * (x - x))) :=
      (continuous_const.mul (continuous_id.sub continuous_const)).tendsto x
    rw [sub_self, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < x ^ 2 / 4 by positivity))
  have hx' : ∀ᶠ b in 𝓝[>] x, x < b := self_mem_nhdsWithin
  have hb2 : ∀ᶠ b in 𝓝[>] x, b < 2 := nhdsWithin_le_nhds (gt_mem_nhds hx2)
  obtain ⟨b, h1, h2, h4, h5⟩ := (hC.and (hev.and (hx'.and hb2))).exists
  have h4' : 0 < b - x := sub_pos.2 h4
  rw [(overbid_uniform h3 i hx.le (le_of_lt h4) h5).1, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at h1
  have := mul_lt_mul_of_pos_right h2 h4'
  linarith

end Krishna.RevenueEquivalence
