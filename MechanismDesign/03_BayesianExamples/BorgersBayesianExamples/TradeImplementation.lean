/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianExamples.TradeUniform

/-!
# Payment rules and simple institutions for trade with uniform types

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 3.6 (p. 75), the parts of
Problems (c) and (d) about Example 3.4: both types are uniform on `[0, 1]`.

* `threshold_tight`: the interim transfers of Propositions 3.13 and 3.14 for a threshold rule.
* `problem_3_c_trade`: trade iff `θ_B - θ_S > 1/4`, at the price `(θ_S + θ_B)/3 + 1/6`. This
  mechanism is second best, balances the budget at every type vector, and no trader regrets
  participation at any type vector.
* `equation_3_64_printed_false`: the monotonicities in (3.64) are printed the wrong way round.
* `problem_3_d_trade_double_auction`: it is the outcome of an equilibrium in linear bids of the
  double auction in which trade takes place at the average of the two bids (Chatterjee and
  Samuelson; the equilibrium is Exercise 23.B.4 of the project on MWG, Chapter 23).
* `problem_3_d_trade_commission`: the profit-maximising mechanism is the outcome of the following
  institution. The seller posts a price, the buyer accepts or rejects, and the designer keeps half
  of the price as a commission. The seller's optimal price is `θ_S + 1/2`.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity uniform01 clamp01)

theorem integral_posPart_right {c z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ c) :
    ∫ s in (0 : ℝ)..z, (if c < s then s - c else 0) = if c < z then (z - c) ^ 2 / 2 else 0 := by
  have e : ∀ s : ℝ, (if c < s then s - c else 0) = max (s - c) 0 := fun s => by
    split_ifs with h
    · rw [max_eq_left (by linarith)]
    · rw [max_eq_right (by linarith)]
  have hcont : Continuous fun s : ℝ => if c < s then s - c else 0 := by
    simp only [e]; fun_prop
  split_ifs with h
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 c)
      (hcont.intervalIntegrable c z),
      intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (a := 0) (b := c) fun s hs => by
        rw [Set.uIcc_of_le hc] at hs
        simp only [e]
        exact max_eq_right (by linarith [hs.2]),
      intervalIntegral.integral_congr (g := fun s => -c + 1 * s + 0 * s ^ 2) (a := c) (b := z)
        fun s hs => by
          rw [Set.uIcc_of_le h.le] at hs
          simp only [e]
          rw [max_eq_left (by linarith [hs.1])]
          ring,
      trade_integral_quadratic]
    simp
    ring
  · rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => by
      rw [Set.uIcc_of_le hz.1] at hs
      simp only [e]
      exact max_eq_right (by linarith [hs.2])]
    simp

theorem integral_posPart_left {c z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (hc : c ≤ 1) :
    ∫ s in z..1, (if s < c then c - s else 0) = if z < c then (c - z) ^ 2 / 2 else 0 := by
  have e : ∀ s : ℝ, (if s < c then c - s else 0) = max (c - s) 0 := fun s => by
    split_ifs with h
    · rw [max_eq_left (by linarith)]
    · rw [max_eq_right (by linarith)]
  have hcont : Continuous fun s : ℝ => if s < c then c - s else 0 := by
    simp only [e]; fun_prop
  split_ifs with h
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable z c)
      (hcont.intervalIntegrable c 1),
      intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (a := c) (b := 1) fun s hs => by
        rw [Set.uIcc_of_le hc] at hs
        simp only [e]
        exact max_eq_right (by linarith [hs.1]),
      intervalIntegral.integral_congr (g := fun s => c + (-1) * s + 0 * s ^ 2) (a := z) (b := c)
        fun s hs => by
          rw [Set.uIcc_of_le h.le] at hs
          simp only [e]
          rw [max_eq_left (by linarith [hs.2])]
          ring,
      trade_integral_quadratic]
    simp
    ring
  · rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => by
      rw [Set.uIcc_of_le hz.2] at hs
      simp only [e]
      exact max_eq_right (by linarith [hs.1])]
    simp

/-- For a threshold rule the payment formulas are `T_B(z) = (z² - s²)/2` for `z > s`,
`T_S(z) = ((1 - s)² - z²)/2` for `z < 1 - s`, and zero otherwise. -/
theorem threshold_tight {M : TradeMechanism} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hq : M.q = thresholdTrade s)
    (hB : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      M.TB uniformTrade z = if s < z then (z ^ 2 - s ^ 2) / 2 else 0)
    (hS : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      M.TS uniformTrade z = if z < 1 - s then ((1 - s) ^ 2 - z ^ 2) / 2 else 0) :
    M.HasTightPayments uniformTrade := by
  have qB : ∀ z ∈ Set.Icc (0 : ℝ) 1, M.QB uniformTrade z = if s < z then z - s else 0 :=
    fun z hz => by rw [TradeMechanism.QB, hq, thresholdTrade_buyer hs hz]
  have qS : ∀ z ∈ Set.Icc (0 : ℝ) 1, M.QS uniformTrade z = if z < 1 - s then 1 - s - z else 0 :=
    fun z hz => by rw [TradeMechanism.QS, hq, thresholdTrade_seller hs hz]
  constructor
  · intro z hz
    have hz' : z ∈ Set.Icc (0 : ℝ) 1 := hz
    have e : ∫ x in (uniformTrade 1).lo..z, M.QB uniformTrade x =
        ∫ x in (0 : ℝ)..z, if s < x then x - s else 0 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      change x ∈ Set.uIcc (0 : ℝ) z at hx
      rw [Set.uIcc_of_le hz'.1] at hx
      exact qB x ⟨hx.1, hx.2.trans hz'.2⟩
    rw [e, integral_posPart_right hz' hs.1, hB z hz', qB z hz']
    split_ifs <;> ring
  · intro z hz
    have hz' : z ∈ Set.Icc (0 : ℝ) 1 := hz
    have hc : Continuous fun x : ℝ => if x < 1 - s then 1 - s - x else 0 := by
      have : (fun x : ℝ => if x < 1 - s then 1 - s - x else 0) = fun x => max (1 - s - x) 0 := by
        funext x
        split_ifs with h
        · rw [max_eq_left (by linarith)]
        · rw [max_eq_right (by linarith)]
      rw [this]; fun_prop
    have e : ∫ x in z..(uniformTrade 0).hi, (1 - M.QS uniformTrade x) =
        ∫ x in z..(1 : ℝ), (1 - if x < 1 - s then 1 - s - x else 0) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      change x ∈ Set.uIcc z 1 at hx
      rw [Set.uIcc_of_le hz'.2] at hx
      simp only [qS x ⟨hz'.1.trans hx.1, hx.2⟩]
    rw [e, intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
      integral_posPart_left hz' (by linarith [hs.1]), hS z hz', qS z hz', uniformTrade_hi]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    split_ifs <;> ring

/-- The interim transfer of the buyer when he pays `a + b θ_S + c θ_B` in the case of trade. -/
theorem interim_affine_buyer {s z : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (a b c : ℝ) :
    interimMean uniformTrade 1 (fun θ => (a + b * θ 0 + c * θ 1) * thresholdTrade s θ) z =
      if s < z then (a + c * z) * (z - s) + b * ((z - s) ^ 2 / 2) else 0 := by
  have hm : Measurable fun θ : Fin 2 → ℝ => (a + b * θ 0 + c * θ 1) * thresholdTrade s θ :=
    (((measurable_pi_apply 0).const_mul b).const_add a |>.add
      ((measurable_pi_apply 1).const_mul c)).mul (measurable_thresholdTrade s)
  rw [interimMean_one _ hm]
  change ∫ x, (a + b * (![x, z] : Fin 2 → ℝ) 0 + c * (![x, z] : Fin 2 → ℝ) 1) *
    thresholdTrade s ![x, z] ∂uniform01.measure = _
  rw [MWG.MechanismDesign.uniform01_integral]
  have e : ∀ x : ℝ, (a + b * (![x, z] : Fin 2 → ℝ) 0 + c * (![x, z] : Fin 2 → ℝ) 1) *
      thresholdTrade s ![x, z] = if x < z - s then (a + c * z) + b * x else 0 := fun x => by
    rw [thresholdTrade_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    by_cases h : x < z - s
    · have h' : s < z - x := by linarith
      simp only [h, h', ↓reduceIte]; ring
    · have h' : ¬s < z - x := fun h' => h (by linarith)
      simp only [h, h', ↓reduceIte, mul_zero]
  simp only [e]
  rw [MWG.MechanismDesign.au_int_lt, MWG.MechanismDesign.au_int_affine]
  split_ifs with h
  · rw [MWG.MechanismDesign.clamp01_of_mem ⟨by linarith, by linarith [hz.2, hs.1]⟩]; ring
  · rw [MWG.MechanismDesign.clamp01_of_nonpos (by linarith)]; ring

/-- The interim transfer of the seller when she receives `a + b θ_S + c θ_B` in the case of
trade. -/
theorem interim_affine_seller {s z : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (a b c : ℝ) :
    interimMean uniformTrade 0 (fun θ => (a + b * θ 0 + c * θ 1) * thresholdTrade s θ) z =
      if z < 1 - s then (a + b * z) * (1 - s - z) + c * ((1 - (z + s) ^ 2) / 2) else 0 := by
  have hm : Measurable fun θ : Fin 2 → ℝ => (a + b * θ 0 + c * θ 1) * thresholdTrade s θ :=
    (((measurable_pi_apply 0).const_mul b).const_add a |>.add
      ((measurable_pi_apply 1).const_mul c)).mul (measurable_thresholdTrade s)
  rw [interimMean_zero _ hm]
  change ∫ x, (a + b * (![z, x] : Fin 2 → ℝ) 0 + c * (![z, x] : Fin 2 → ℝ) 1) *
    thresholdTrade s ![z, x] ∂uniform01.measure = _
  rw [MWG.MechanismDesign.uniform01_integral]
  have e : ∀ x : ℝ, (a + b * (![z, x] : Fin 2 → ℝ) 0 + c * (![z, x] : Fin 2 → ℝ) 1) *
      thresholdTrade s ![z, x] = if z + s < x then (a + b * z) + c * x else 0 := fun x => by
    rw [thresholdTrade_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    by_cases h : z + s < x
    · have h' : s < x - z := by linarith
      simp only [h, h', ↓reduceIte]; ring
    · have h' : ¬s < x - z := fun h' => h (by linarith)
      simp only [h, h', ↓reduceIte, mul_zero]
  simp only [e]
  rw [MWG.MechanismDesign.au_int_gt, MWG.MechanismDesign.au_int_affine]
  split_ifs with h
  · rw [MWG.MechanismDesign.clamp01_of_mem ⟨by linarith [hz.1, hs.1], by linarith⟩]; ring
  · rw [MWG.MechanismDesign.clamp01_of_one_le (by linarith)]; ring

/-- The mechanism with a threshold rule and transfers that are affine in the types in the case of
trade is admissible. -/
theorem affine_isAdmissible (s a b c a' b' c' : ℝ) :
    (⟨thresholdTrade s, fun θ => (a + b * θ 0 + c * θ 1) * thresholdTrade s θ,
      fun θ => (a' + b' * θ 0 + c' * θ 1) * thresholdTrade s θ⟩ : TradeMechanism).IsAdmissible
        uniformTrade := by
  have hm : ∀ a b c : ℝ,
      Measurable fun θ : Fin 2 → ℝ => (a + b * θ 0 + c * θ 1) * thresholdTrade s θ :=
    fun a b c => (((measurable_pi_apply 0).const_mul b).const_add a |>.add
      ((measurable_pi_apply 1).const_mul c)).mul (measurable_thresholdTrade s)
  have key : ∀ a b c : ℝ, ∀ θ, IsProfile uniformTrade θ →
      |(a + b * θ 0 + c * θ 1) * thresholdTrade s θ| ≤ |a| + |b| + |c| := by
    intro a b c θ hθ
    obtain ⟨h0, h1⟩ := isProfile_uniformTrade.1 hθ
    have hq := (thresholdTrade_isTradeRule uniformTrade s).1.mem_Icc θ hθ
    rw [abs_mul, abs_of_nonneg hq.1]
    refine (mul_le_of_le_one_right (abs_nonneg _) hq.2).trans ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) ?_))
    · rw [abs_mul, abs_of_nonneg h0.1]
      exact mul_le_of_le_one_right (abs_nonneg _) h0.2
    · rw [abs_mul, abs_of_nonneg h1.1]
      exact mul_le_of_le_one_right (abs_nonneg _) h1.2
  refine TradeMechanism.isAdmissible_of_bdd (thresholdTrade_isTradeRule uniformTrade s).1
    (hm a b c) (hm a' b' c') (B := (|a| + |b| + |c|) + (|a'| + |b'| + |c'|)) fun θ hθ =>
      ⟨(key a b c θ hθ).trans (le_add_of_nonneg_right (by positivity)),
        (key a' b' c' θ hθ).trans (le_add_of_nonneg_left (by positivity))⟩

/-- A mechanism with a threshold rule and tight payments is incentive compatible. -/
theorem threshold_isIC {M : TradeMechanism} {s : ℝ} (hq : M.q = thresholdTrade s)
    (hT : M.HasTightPayments uniformTrade) : M.IsIC uniformTrade := by
  have h := monotone_trade_set (D := uniformTrade)
    (measurableSet_lt (measurable_const (a := s)) measurable_tradeGain)
    fun x _ x' _ b _ b' _ h1 h2 h3 => by
      have h3' : s < b - x := by simpa [tradeGain] using h3
      have : s < b' - x' := by linarith
      simpa [tradeGain] using this
  refine hT.isIC ?_ ?_
  · rw [TradeMechanism.QS, hq]; exact h.1
  · rw [TradeMechanism.QB, hq]; exact h.2

/-! ### Problem (c) -/

/-- Trade iff `θ_B - θ_S > 1/4`, at the price `(θ_S + θ_B)/3 + 1/6`. -/
noncomputable def linearPriceTrade : TradeMechanism where
  q := thresholdTrade (1 / 4)
  tS θ := (1 / 6 + 1 / 3 * θ 0 + 1 / 3 * θ 1) * thresholdTrade (1 / 4) θ
  tB θ := (1 / 6 + 1 / 3 * θ 0 + 1 / 3 * θ 1) * thresholdTrade (1 / 4) θ

/-- **Problem (c)** of Section 3.6 for Proposition 3.15 (Börgers, p. 75). With uniform types, trade
iff `θ_B - θ_S > 1/4` at the price `(θ_S + θ_B)/3 + 1/6` is incentive compatible, individually
rational (at every type vector) and ex post budget balanced, and it is a second-best mechanism. -/
theorem problem_3_c_trade : linearPriceTrade.IsIC uniformTrade ∧
    linearPriceTrade.IsIR uniformTrade ∧ linearPriceTrade.IsBalanced uniformTrade ∧
    linearPriceTrade.IsExPostIR uniformTrade ∧ linearPriceTrade.IsSecondBest uniformTrade := by
  have hs : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hA : linearPriceTrade.IsAdmissible uniformTrade := affine_isAdmissible _ _ _ _ _ _ _
  have hT : linearPriceTrade.HasTightPayments uniformTrade := by
    refine threshold_tight hs rfl (fun z hz => ?_) fun z hz => ?_
    · refine (interim_affine_buyer hs hz (1 / 6) (1 / 3) (1 / 3)).trans ?_
      split_ifs <;> ring
    · refine (interim_affine_seller hs hz (1 / 6) (1 / 3) (1 / 3)).trans ?_
      split_ifs <;> ring
  have hIC := threshold_isIC (s := 1 / 4) rfl hT
  have hSB := (TradeMechanism.proposition_3_15 hA hIC).2 ⟨EventuallyEq.rfl, hT⟩
  refine ⟨hIC, hSB.1.isIR, fun _ _ => rfl, fun θ hθ => ?_, hSB⟩
  obtain ⟨h0, h1⟩ := isProfile_uniformTrade.1 hθ
  simp only [linearPriceTrade, thresholdTrade_apply]
  split_ifs with h
  · exact ⟨by linarith [h1.2], by linarith [h0.1]⟩
  · simp

/-- **(3.64) is false** as printed (Börgers, p. 69), where `Q_S` has to be increasing and `Q_B`
decreasing. In the incentive compatible mechanism `linearPriceTrade` the seller's probability of
trade falls from `3/4` at the type `0` to `0` at the type `1`, and the buyer's rises from `0` to
`3/4`. The correct condition is part of `claim_3_4_seller_isIC` and `claim_3_4_buyer_isIC`. -/
theorem equation_3_64_printed_false : linearPriceTrade.IsIC uniformTrade ∧
    ¬MonotoneOn (linearPriceTrade.QS uniformTrade) (Set.Icc 0 1) ∧
    ¬AntitoneOn (linearPriceTrade.QB uniformTrade) (Set.Icc 0 1) := by
  have hs : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨problem_3_c_trade.1, fun h => ?_, fun h => ?_⟩
  · have h1 : interimMean uniformTrade 0 (thresholdTrade (1 / 4)) 0 ≤
        interimMean uniformTrade 0 (thresholdTrade (1 / 4)) 1 := h m0 m1 zero_le_one
    rw [thresholdTrade_seller hs m0, thresholdTrade_seller hs m1] at h1
    norm_num at h1
  · have h1 : interimMean uniformTrade 1 (thresholdTrade (1 / 4)) 1 ≤
        interimMean uniformTrade 1 (thresholdTrade (1 / 4)) 0 := h m0 m1 zero_le_one
    rw [thresholdTrade_buyer hs m0, thresholdTrade_buyer hs m1] at h1
    norm_num at h1

/-! ### Problem (d) -/

/-- **Problem (d)** of Section 3.6 for the welfare-maximising trade mechanism (Börgers, p. 75). With
uniform types, both traders submit a bid; trade takes place iff the buyer's bid exceeds the seller's
bid, at the average of the two bids. The bids `2 θ_S / 3 + 1/4` and `2 θ_B / 3 + 1/12` form a
Bayesian Nash equilibrium, and its outcome (who has the good, and the net transfers) at every type
vector is that of the second-best mechanism `linearPriceTrade`. -/
theorem problem_3_d_trade_double_auction :
    MWG.MechanismDesign.IsBNEOn
        (MWG.MechanismDesign.indepBeliefs MWG.MechanismDesign.unif2)
        (MWG.MechanismDesign.linU MWG.MechanismDesign.allocV) MWG.MechanismDesign.daMech
        MWG.MechanismDesign.daStrat (fun _ => Set.Icc 0 1) (fun _ => Set.Ici 0) ∧
      MWG.MechanismDesign.unif2 = prior uniformTrade ∧
      (∀ x, MWG.MechanismDesign.daStrat 0 x = 2 / 3 * x + 1 / 4 ∧
        MWG.MechanismDesign.daStrat 1 x = 2 / 3 * x + 1 / 12) ∧
      (∀ θ : Fin 2 → ℝ, MWG.MechanismDesign.daMech.outcome
          (MWG.MechanismDesign.play MWG.MechanismDesign.daStrat θ) =
        (![1 - linearPriceTrade.q θ, linearPriceTrade.q θ],
          ![linearPriceTrade.tS θ, -linearPriceTrade.tB θ])) ∧
      linearPriceTrade.IsSecondBest uniformTrade := by
  refine ⟨MWG.MechanismDesign.exercise_23_B_4a, rfl, fun x => ?_, fun θ => ?_,
    problem_3_c_trade.2.2.2.2⟩
  · simp [MWG.MechanismDesign.daStrat]
  · rw [MWG.MechanismDesign.exercise_23_B_4a_outcome]
    simp only [linearPriceTrade, thresholdTrade_apply]
    by_cases h : θ 0 + 1 / 4 < θ 1
    · have h1 : 1 / 4 < θ 1 - θ 0 := by linarith
      have h2 : ¬θ 1 ≤ θ 0 + 1 / 4 := not_le.2 h
      simp only [h, h1, h2, ↓reduceIte, sub_self, mul_one]
      congr 2
      · ring
      · congr 1; ring
    · have h1 : ¬1 / 4 < θ 1 - θ 0 := fun h1 => h (by linarith)
      have h2 : θ 1 ≤ θ 0 + 1 / 4 := not_lt.1 h
      simp only [h, h1, h2, ↓reduceIte, sub_zero, mul_zero]

/-- The outcome of trade through a broker with a commission of one half: the buyer pays the posted
price `θ_S + 1/2` if his value exceeds it, and the seller receives half of the price. -/
noncomputable def commissionTrade : TradeMechanism where
  q := thresholdTrade (1 / 2)
  tS θ := (1 / 4 + 1 / 2 * θ 0 + 0 * θ 1) * thresholdTrade (1 / 2) θ
  tB θ := (1 / 2 + 1 * θ 0 + 0 * θ 1) * thresholdTrade (1 / 2) θ

/-- The expected utility of a seller of type `x` who posts the price `P`, when the buyer accepts a
price below his value and the seller has to give up half of the price: she gets `P/2` from a sale,
and keeps the good otherwise. -/
noncomputable def commissionPayoff (x P : ℝ) : ℝ :=
  ∫ b, (if P < b then P / 2 else x) ∂uniform01.measure

theorem commissionPayoff_eq (x P : ℝ) :
    commissionPayoff x P = x + (P / 2 - x) * (1 - clamp01 P) := by
  rw [commissionPayoff, MWG.MechanismDesign.uniform01_integral]
  have e : ∀ b : ℝ, (if P < b then P / 2 else x) = x + if P < b then (P / 2 - x) + 0 * b else 0 :=
    fun b => by split_ifs <;> ring
  simp only [e]
  rw [intervalIntegral.integral_add intervalIntegrable_const (MWG.MechanismDesign.au_ii_gt _ _ _),
    MWG.MechanismDesign.au_int_gt, MWG.MechanismDesign.au_int_affine]
  simp

/-- **Problem (d)** of Section 3.6 for the profit-maximising trade mechanism (Börgers, p. 75). With
uniform types, let the seller post a price that the buyer can accept or reject, and let the designer
keep half of the price. (1) The price `θ_S + 1/2` is optimal for the seller among all prices.
(2) The buyer does best by accepting exactly the prices below his value. (3) The outcome at every
type vector is `commissionTrade`: trade iff `θ_B > θ_S + 1/2`, the buyer pays `θ_S + 1/2`, the
seller gets half of it. (4) This mechanism maximises the designer's expected profit among all
incentive compatible and individually rational mechanisms. -/
theorem problem_3_d_trade_commission :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ P : ℝ, commissionPayoff x P ≤ commissionPayoff x (x + 1 / 2)) ∧
      (∀ b P : ℝ, ∀ a ∈ Set.Icc (0 : ℝ) 1, a * (b - P) ≤ (if P < b then 1 else 0) * (b - P)) ∧
      (∀ θ : Fin 2 → ℝ, commissionTrade.q θ = (if θ 0 + 1 / 2 < θ 1 then 1 else 0) ∧
        commissionTrade.tB θ = (if θ 0 + 1 / 2 < θ 1 then θ 0 + 1 / 2 else 0) ∧
        commissionTrade.tS θ = commissionTrade.tB θ / 2) ∧
      commissionTrade.IsProfitMax uniformTrade := by
  refine ⟨fun x hx P => ?_, fun b P a ha => ?_, fun θ => ?_, ?_⟩
  · rw [commissionPayoff_eq, commissionPayoff_eq]
    have hc := MWG.MechanismDesign.clamp01_mem P
    -- the best price yields at least the value of the good
    have hbest : (P / 2 - x) * (1 - clamp01 P) ≤
        ((x + 1 / 2) / 2 - x) * (1 - clamp01 (x + 1 / 2)) := by
      rcases le_or_gt x (1 / 2) with h | h
      · rw [MWG.MechanismDesign.clamp01_of_mem (τ := x + 1 / 2) ⟨by linarith [hx.1], by linarith⟩]
        rcases le_or_gt P 0 with h1 | h1
        · rw [MWG.MechanismDesign.clamp01_of_nonpos h1]
          nlinarith [hx.1, sq_nonneg (1 / 2 - x)]
        rcases le_or_gt P 1 with h2 | h2
        · rw [MWG.MechanismDesign.clamp01_of_mem ⟨h1.le, h2⟩]
          nlinarith [sq_nonneg (P - (x + 1 / 2))]
        · rw [MWG.MechanismDesign.clamp01_of_one_le h2.le]
          nlinarith [sq_nonneg (1 / 2 - x)]
      · rw [MWG.MechanismDesign.clamp01_of_one_le (τ := x + 1 / 2) (by linarith)]
        rcases le_or_gt P 1 with h2 | h2
        · have := mul_nonpos_of_nonpos_of_nonneg (by linarith : P / 2 - x ≤ 0)
            (sub_nonneg.2 hc.2)
          linarith
        · rw [MWG.MechanismDesign.clamp01_of_one_le h2.le]
          linarith
    linarith
  · split_ifs with h
    · exact mul_le_mul_of_nonneg_right ha.2 (by linarith)
    · rw [zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos ha.1 (by linarith)
  · simp only [commissionTrade, thresholdTrade_apply]
    by_cases h : θ 0 + 1 / 2 < θ 1
    · have h1 : 1 / 2 < θ 1 - θ 0 := by linarith
      simp only [h, h1, ↓reduceIte]
      exact ⟨trivial, by ring, by ring⟩
    · have h1 : ¬1 / 2 < θ 1 - θ 0 := fun h1 => h (by linarith)
      simp only [h, h1, ↓reduceIte]
      exact ⟨trivial, by ring, by ring⟩
  · have hs : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hA : commissionTrade.IsAdmissible uniformTrade := affine_isAdmissible _ _ _ _ _ _ _
    have hT : commissionTrade.HasTightPayments uniformTrade := by
      refine threshold_tight hs rfl (fun z hz => ?_) fun z hz => ?_
      · refine (interim_affine_buyer hs hz (1 / 2) 1 0).trans ?_
        split_ifs <;> ring
      · refine (interim_affine_seller hs hz (1 / 4) (1 / 2) 0).trans ?_
        split_ifs <;> ring
    exact (TradeMechanism.proposition_3_16 hA (threshold_isIC (s := 1 / 2) rfl hT)).2
      ⟨EventuallyEq.rfl, hT⟩

end Borgers.BayesianExamples
