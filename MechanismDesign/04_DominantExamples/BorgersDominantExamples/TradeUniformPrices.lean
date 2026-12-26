/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDominantExamples.TradeRandomPrices

/-!
# The welfare of fixed prices for uniform types

A complement to Börgers, *An Introduction to the Theory of Mechanism Design*, p. 93, where the fixed
price mechanisms are called restrictive. The numbers in this module are not in the book. The types
are uniform on `[0, 1]`, as in Example 3.4 (p. 73).

* `claim_4_4_uniform_fixed_price`: at the price `p` there is trade with probability `p (1 - p)`, and
  the expected gains from trade are `p (1 - p) / 2`; the best price is `1/2`, with the gains `1/8`.
* `claim_4_4_uniform_comparison`: the gains are `1/8` for the best fixed price, `9/64` for the
  Bayesian second best of Proposition 3.15, and `1/6` for the first best.
* `claim_4_4_uniform_dominant_bound`: no deterministic mechanism that is dominant strategy
  incentive-compatible, ex post individually rational and never has a deficit has larger gains than
  `1/8`, or a higher welfare than the best fixed price. `claim_4_4_uniform_random_bound`: the same
  for the random rules of `claim_4_4_random_prices` with an exactly balanced budget.
-/

namespace Borgers.DominantExamples

open MeasureTheory Filter
open Borgers.BayesianExamples (TradeMechanism prior IsProfile uniformTrade tradePostedPrice
  tradeGain interimMean efficientTrade)
open MWG.MechanismDesign (uniform01 clamp01)

variable {M : TradeMechanism}

theorem tradePostedPrice_isTradeRule (p : ℝ) :
    BayesianExamples.IsTradeRule uniformTrade (tradePostedPrice p).q :=
  (BayesianExamples.tradePostedPrice_spec uniformTrade p).1.rule

/-- At the price `p` a buyer trades iff his type is at least `p` and the seller's is at most `p`. -/
theorem uniform_fixed_price_buyer {p z : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    interimMean uniformTrade 1 (tradePostedPrice p).q z = if p ≤ z then p else 0 := by
  rw [BayesianExamples.interimMean_one _ (tradePostedPrice_isTradeRule p).measurable]
  change ∫ x, (tradePostedPrice p).q ![x, z] ∂uniform01.measure = _
  rw [MWG.MechanismDesign.uniform01_integral]
  have e : ∀ x : ℝ, (tradePostedPrice p).q ![x, z] =
      if x ≤ p then (if p ≤ z then (1 : ℝ) else 0) else 0 := fun x => by
    rw [BayesianExamples.tradePrices_q]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ite_and]
  simp only [e]
  rw [MWG.MechanismDesign.au_int_le p fun _ => if p ≤ z then (1 : ℝ) else 0,
    MWG.MechanismDesign.clamp01_of_mem hp]
  split_ifs <;> simp

theorem uniform_fixed_price_seller {p z : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    interimMean uniformTrade 0 (tradePostedPrice p).q z = if z ≤ p then 1 - p else 0 := by
  rw [BayesianExamples.interimMean_zero _ (tradePostedPrice_isTradeRule p).measurable]
  change ∫ x, (tradePostedPrice p).q ![z, x] ∂uniform01.measure = _
  rw [MWG.MechanismDesign.uniform01_integral]
  have e : ∀ x : ℝ, (tradePostedPrice p).q ![z, x] =
      (if z ≤ p then (1 : ℝ) else 0) - if x < p then (if z ≤ p then (1 : ℝ) else 0) else 0 :=
    fun x => by
      rw [BayesianExamples.tradePrices_q]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rcases le_or_gt p x with h | h
      · simp [h, h.not_gt]
      · simp [h, h.not_ge]
  simp only [e]
  have hi : IntervalIntegrable (fun x : ℝ => if x < p then (if z ≤ p then (1 : ℝ) else 0) else 0)
      volume 0 1 := by
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
      (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    simp only
    split_ifs <;> simp
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
    MWG.MechanismDesign.au_int_lt p fun _ => if z ≤ p then (1 : ℝ) else 0,
    MWG.MechanismDesign.clamp01_of_mem hp]
  split_ifs <;> simp

/-- **Fixed prices for uniform types.** At the price `p ∈ [0, 1]` the probability of trade is
`p (1 - p)` and the expected gains from trade are `p (1 - p) / 2`. -/
theorem claim_4_4_uniform_fixed_price {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ θ, (tradePostedPrice p).q θ ∂prior uniformTrade = p * (1 - p) ∧
      ∫ θ, (tradePostedPrice p).q θ * tradeGain θ ∂prior uniformTrade = p * (1 - p) / 2 := by
  have hg := tradePostedPrice_isTradeRule p
  have hid := BayesianExamples.integrable_id_measure uniform01
  have := (uniformTrade 0).isProbabilityMeasure
  have hS : ∀ a b : ℝ, ∫ θ, (tradePostedPrice p).q θ * (a + b * θ 0) ∂prior uniformTrade =
      (1 - p) * (a * p + b * (p ^ 2 / 2)) := fun a b => by
    have hi : Integrable (fun z => a + b * z) (uniformTrade 0).measure :=
      (integrable_const a).add (hid.const_mul b)
    rw [hg.integral_mul_eq 0 (f := fun z => a + b * z) hi]
    change ∫ z, (a + b * z) * _ ∂uniform01.measure = _
    simp only [uniform_fixed_price_seller hp, mul_ite, mul_zero]
    rw [MWG.MechanismDesign.uniform01_integral,
      MWG.MechanismDesign.au_int_le p fun z => (a + b * z) * (1 - p),
      MWG.MechanismDesign.clamp01_of_mem hp, intervalIntegral.integral_mul_const,
      MWG.MechanismDesign.au_int_affine]
    ring
  have hB : ∫ θ, (tradePostedPrice p).q θ * θ 1 ∂prior uniformTrade =
      p * ((1 - p ^ 2) / 2) := by
    rw [hg.integral_mul_eq 1 (f := fun z => z) hid]
    change ∫ z, z * _ ∂uniform01.measure = _
    simp only [uniform_fixed_price_buyer hp]
    rw [MWG.MechanismDesign.uniform01_integral]
    have e : ∀ z : ℝ, z * (if p ≤ z then p else 0) = z * p - if z < p then z * p else 0 :=
      fun z => by
        rcases le_or_gt p z with h | h
        · simp [h, h.not_gt]
        · simp [h, h.not_ge]
    have h1 : IntervalIntegrable (fun z : ℝ => z * p) volume 0 1 :=
      (by fun_prop : Continuous fun z : ℝ => z * p).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun z : ℝ => if z < p then z * p else 0) volume 0 1 := by
      refine h1.mono_fun (Measurable.ite measurableSet_Iio (by fun_prop)
        measurable_const).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      simp only
      split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _
    simp only [e]
    rw [intervalIntegral.integral_sub h1 h2, MWG.MechanismDesign.au_int_lt p fun z => z * p,
      MWG.MechanismDesign.clamp01_of_mem hp, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, integral_id, integral_id]
    ring
  constructor
  · have := hS 1 0
    simp only [zero_mul, add_zero, mul_one, one_mul] at this
    rw [this]; ring
  · have h1 := hg.integrable_mul (BayesianExamples.integrable_type uniformTrade 1)
    have h2 := hg.integrable_mul (BayesianExamples.integrable_type uniformTrade 0)
    have h3 := hS 0 1
    simp only [one_mul, zero_add, zero_mul] at h3
    simp only [tradeGain, mul_sub]
    rw [integral_sub h1 h2, hB, h3]
    ring

/-- Every fixed price has expected gains of at most `1/8` for uniform types; prices outside `[0, 1]`
have none. Only the price `1/2` attains `1/8`. -/
theorem uniform_fixed_price_le (p : ℝ) :
    ∫ θ, (tradePostedPrice p).q θ * tradeGain θ ∂prior uniformTrade ≤ 1 / 8 ∧
      (∫ θ, (tradePostedPrice p).q θ * tradeGain θ ∂prior uniformTrade = 1 / 8 ↔ p = 1 / 2) := by
  by_cases hp : p ∈ Set.Icc (0 : ℝ) 1
  · rw [(claim_4_4_uniform_fixed_price hp).2]
    refine ⟨by linarith [sq_nonneg (p - 1 / 2)], fun h => ?_, fun h => by rw [h]; norm_num⟩
    have : (p - 1 / 2) ^ 2 = 0 := by linarith
    linarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]
  · have h0 : ∫ θ, (tradePostedPrice p).q θ * tradeGain θ ∂prior uniformTrade = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [BayesianExamples.ae_isProfile uniformTrade] with θ hθ
      obtain ⟨a1, a2⟩ := BayesianExamples.isProfile_uniformTrade.1 hθ
      have : ¬(θ 0 ≤ p ∧ p ≤ θ 1) := fun h => hp ⟨a1.1.trans h.1, h.2.trans a2.2⟩
      rw [BayesianExamples.tradePrices_q]
      simp [this]
    rw [h0]
    refine ⟨by norm_num, fun h => by norm_num at h, fun h => absurd ?_ hp⟩
    rw [h]; norm_num

/-- **Comparison of fixed prices with the Bayesian mechanisms of Chapter 3.** For uniform types the
expected gains from trade are `1/8` with the best fixed price, `9/64` in every second-best mechanism
of Section 3.4, and `1/6` in the first best. So dominant strategies, ex post participation and exact
budget balance together cost `1/64`, compared with the Bayesian conditions. -/
theorem claim_4_4_uniform_comparison :
    ∫ θ, (tradePostedPrice (1 / 2)).q θ * tradeGain θ ∂prior uniformTrade = 1 / 8 ∧
      (∀ M : TradeMechanism, M.IsSecondBest uniformTrade →
        ∫ θ, M.q θ * tradeGain θ ∂prior uniformTrade = 9 / 64) ∧
      ∫ θ, efficientTrade θ * tradeGain θ ∂prior uniformTrade = 1 / 6 ∧
      (1 / 8 : ℝ) < 9 / 64 ∧ (9 / 64 : ℝ) < 1 / 6 := by
  obtain ⟨-, -, -, h1, h2, -⟩ := BayesianExamples.example_3_4_values
  refine ⟨(uniform_fixed_price_le _).2.2 rfl, fun M hM => ?_, h1, by norm_num, by norm_num⟩
  have h3 := ((TradeMechanism.proposition_3_15 hM.1.admissible hM.1.isIC).1 hM).1
  rw [← h2]
  exact integral_congr_ae (h3.mono fun θ hθ => by simp only [hθ])

/-- **No dominant strategy mechanism without deficit is better than the best fixed price.** Let the
types be uniform on `[0, 1]` and let a deterministic mechanism be dominant strategy
incentive-compatible and ex post individually rational, with `t_S ≤ t_B` at every type vector. Then
its expected gains from trade are at most `1/8`, and its expected welfare is at most the welfare of
the posted price `1/2`. In particular it is not a second best in the sense of Section 3.4. -/
theorem claim_4_4_uniform_dominant_bound (hM : M.IsAdmissible uniformTrade)
    (hq : IsDeterministicTrade (fun _ => 0) (fun _ => 1) M)
    (hIC : IsDSIC (fun _ => 0) (fun _ => 1) M.toDirect)
    (hIR : IsExPostIR (fun _ => 0) (fun _ => 1) M.toDirect)
    (hB : ∀ θ, IsTypeProfile (fun _ => 0) (fun _ => 1) θ → M.tS θ ≤ M.tB θ) :
    ∫ θ, M.q θ * tradeGain θ ∂prior uniformTrade ≤ 1 / 8 ∧
      M.welfare uniformTrade ≤ (tradePostedPrice (1 / 2)).welfare uniformTrade ∧
      ¬M.IsSecondBest uniformTrade := by
  obtain ⟨p, hp⟩ := claim_4_4_weak_balance hq hIC hIR hB
  have h1 : ∫ θ, M.q θ * tradeGain θ ∂prior uniformTrade ≤ 1 / 8 := by
    refine le_trans (integral_mono_ae
      (hM.rule.integrable_mul (BayesianExamples.integrable_tradeGain _))
      ((tradePostedPrice_isTradeRule p).integrable_mul (BayesianExamples.integrable_tradeGain _))
      ?_) (uniform_fixed_price_le p).1
    filter_upwards [BayesianExamples.ae_isProfile uniformTrade] with θ hθ
    exact (hp θ (trade_isTypeProfile.2 (BayesianExamples.isProfile_uniformTrade.1 hθ))).2.1
  have h2 : 0 ≤ M.surplus uniformTrade := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [BayesianExamples.ae_isProfile uniformTrade] with θ hθ
    refine sub_nonneg.2 (hB θ ?_)
    exact trade_isTypeProfile.2 (BayesianExamples.isProfile_uniformTrade.1 hθ)
  obtain ⟨a1, -, -, -, -, -, a2⟩ := BayesianExamples.tradePostedPrice_spec uniformTrade (1 / 2)
  refine ⟨h1, ?_, fun h3 => ?_⟩
  · rw [TradeMechanism.welfare_eq hM, TradeMechanism.welfare_eq a1,
      (TradeMechanism.isExAnteBalanced_iff a1).1 a2.exAnte, claim_4_4_uniform_comparison.1]
    linarith
  · have := claim_4_4_uniform_comparison.2.1 M h3
    linarith

/-- The bound for random trading rules. With an exactly balanced budget and an upper semicontinuous
probability of trade the mechanism offers a random price, and its expected gains from trade are an
average of those of fixed prices. So they are at most `1/8` for uniform types. -/
theorem claim_4_4_uniform_random_bound (h : IsBalancedTrade (fun _ => 0) (fun _ => 1) M)
    (hu : UpperSemicontinuousOn M.q {θ | IsTypeProfile (fun _ => 0) (fun _ => 1) θ}) :
    ∫ θ, M.q θ * tradeGain θ ∂prior uniformTrade ≤ 1 / 8 := by
  obtain ⟨μ, hμ, hmass, h1⟩ := (claim_4_4_random_prices (fun _ => zero_le_one) hu).1 h
  have := BayesianExamples.isProbabilityMeasure_prior uniformTrade
  have e1 : ∫ θ, M.q θ * tradeGain θ ∂prior uniformTrade =
      ∫ θ, ∫ p, (tradePostedPrice p).q θ * tradeGain θ ∂μ ∂prior uniformTrade := by
    refine integral_congr_ae ?_
    filter_upwards [BayesianExamples.ae_isProfile uniformTrade] with θ hθ
    rw [(h1 θ (trade_isTypeProfile.2 (BayesianExamples.isProfile_uniformTrade.1 hθ))).1,
      (priceMixture_average μ θ).1, integral_mul_const]
  have hset : MeasurableSet {x : (Fin 2 → ℝ) × ℝ | x.1 0 ≤ x.2 ∧ x.2 ≤ x.1 1} :=
    (measurableSet_le ((measurable_pi_apply 0).comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd ((measurable_pi_apply 1).comp measurable_fst))
  have hint : Integrable (fun x : (Fin 2 → ℝ) × ℝ => (tradePostedPrice x.2).q x.1 * tradeGain x.1)
      ((prior uniformTrade).prod μ) := by
    refine (((BayesianExamples.integrable_tradeGain uniformTrade).comp_fst μ).indicator
      hset).congr (Eventually.of_forall fun x => ?_)
    simp only [BayesianExamples.tradePrices_q, Set.indicator_apply, Set.mem_ofPred_eq, ite_mul,
      one_mul, zero_mul]
  rw [e1, integral_integral_swap hint]
  have h2 : ∫ p, ∫ θ, (tradePostedPrice p).q θ * tradeGain θ ∂prior uniformTrade ∂μ ≤
      ∫ _, (1 / 8 : ℝ) ∂μ :=
    integral_mono hint.integral_prod_right (integrable_const _) fun p =>
      (uniform_fixed_price_le p).1
  refine h2.trans ?_
  rw [integral_const, smul_eq_mul]
  have h3 : μ.real Set.univ ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hmass
    rwa [ENNReal.toReal_one] at this
  linarith

end Borgers.DominantExamples
