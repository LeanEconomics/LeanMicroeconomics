/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianExamples.TradeProfit

/-!
# Regular distributions with ties of positive probability

A counterexample to the necessity claim of Proposition 3.14 in Börgers, *An Introduction to the
Theory of Mechanism Design* (p. 72). Assumption 3.3 (p. 70) requires `ψ_S` and `ψ_B` to be
increasing, but not strictly.

* The buyer's type lies in `[3, 4]`, with `F_B(x) = 1 - 1/(x - 2)` on `[3, 7/2]` and a uniform
  distribution of the rest of the mass on `[7/2, 4]` (`tiedBuyer`). The seller's type is the mirror
  image on `[0, 1]` (`tiedSeller`). Then `ψ_B = 2` on `[3, 7/2]` and `ψ_S = 2` on `(1/2, 1]`.
* `proposition_3_14_ties_printed_false`: two deterministic mechanisms maximise expected profit, and
  their rules differ with probability `1/9`. The first has the rule (i) of the proposition; in the
  second, trade always takes place, the buyer pays `3` and the seller receives `1`.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)

/-- The buyer's density: `1/(x - 2)^2` on `[3, 7/2]`, `4/3` on `(7/2, 4]`. -/
noncomputable def tiedBuyerDens : ℝ → ℝ :=
  (Set.Icc 3 4).indicator fun x => if x ≤ 7 / 2 then ((x - 2) ^ 2)⁻¹ else 4 / 3

/-- The seller's density: `4/3` on `[0, 1/2]`, `1/(2 - x)^2` on `(1/2, 1]`. -/
noncomputable def tiedSellerDens : ℝ → ℝ :=
  (Set.Icc 0 1).indicator fun x => if x ≤ 1 / 2 then 4 / 3 else ((2 - x) ^ 2)⁻¹

theorem tiedBuyerDens_facts : Measurable tiedBuyerDens ∧ (∀ x, |tiedBuyerDens x| ≤ 4 / 3) ∧
    ∀ x ∈ Set.Icc (3 : ℝ) 4, 0 < tiedBuyerDens x := by
  have hpos : ∀ x ∈ Set.Icc (3 : ℝ) 4, 0 < tiedBuyerDens x ∧ tiedBuyerDens x ≤ 4 / 3 := by
    intro x hx
    have h1 : (1 : ℝ) ≤ (x - 2) ^ 2 := by nlinarith [hx.1]
    rw [tiedBuyerDens, Set.indicator_of_mem hx]
    split_ifs
    · exact ⟨inv_pos.2 (by linarith), (inv_le_one_of_one_le₀ h1).trans (by norm_num)⟩
    · norm_num
  refine ⟨?_, fun x => ?_, fun x hx => (hpos x hx).1⟩
  · exact (Measurable.ite measurableSet_Iic (by fun_prop) measurable_const).indicator
      measurableSet_Icc
  · by_cases hx : x ∈ Set.Icc (3 : ℝ) 4
    · rw [abs_of_pos (hpos x hx).1]; exact (hpos x hx).2
    · rw [tiedBuyerDens, Set.indicator_of_notMem hx, abs_zero]; norm_num

theorem tiedSellerDens_facts : Measurable tiedSellerDens ∧ (∀ x, |tiedSellerDens x| ≤ 4 / 3) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < tiedSellerDens x := by
  have hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < tiedSellerDens x ∧ tiedSellerDens x ≤ 4 / 3 := by
    intro x hx
    have h1 : (1 : ℝ) ≤ (2 - x) ^ 2 := by nlinarith [hx.2]
    rw [tiedSellerDens, Set.indicator_of_mem hx]
    split_ifs
    · norm_num
    · exact ⟨inv_pos.2 (by linarith), (inv_le_one_of_one_le₀ h1).trans (by norm_num)⟩
  refine ⟨?_, fun x => ?_, fun x hx => (hpos x hx).1⟩
  · exact (Measurable.ite measurableSet_Iic measurable_const (by fun_prop)).indicator
      measurableSet_Icc
  · by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [abs_of_pos (hpos x hx).1]; exact (hpos x hx).2
    · rw [tiedSellerDens, Set.indicator_of_notMem hx, abs_zero]; norm_num

theorem intervalIntegrable_of_bounded {f : ℝ → ℝ} {C : ℝ} (hf : Measurable f)
    (hC : ∀ x, |f x| ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  have : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Set.uIoc]; exact measure_Ioc_lt_top⟩
  exact Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)

theorem tiedBuyerDens_integral {x : ℝ} (hx : x ∈ Set.Icc (3 : ℝ) 4) :
    ∫ s in (3 : ℝ)..x, tiedBuyerDens s =
      if x ≤ 7 / 2 then 1 - (x - 2)⁻¹ else 1 - 4 / 3 * (4 - x) := by
  have key : ∀ y ∈ Set.Icc (3 : ℝ) (7 / 2), ∫ s in (3 : ℝ)..y, tiedBuyerDens s =
      1 - (y - 2)⁻¹ := by
    intro y hy
    have e : ∫ s in (3 : ℝ)..y, tiedBuyerDens s = ∫ s in (3 : ℝ)..y, ((s - 2) ^ 2)⁻¹ := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hy.1] at hs
      have h1 : s ≤ 7 / 2 := hs.2.trans hy.2
      simp only [tiedBuyerDens]
      rw [Set.indicator_of_mem (Set.mem_Icc.2 ⟨hs.1, by linarith⟩)]
      simp only [h1, ↓reduceIte]
    have hd : ∀ s ∈ Set.uIcc 3 y, HasDerivAt (fun s : ℝ => -(s - 2)⁻¹) ((s - 2) ^ 2)⁻¹ s := by
      intro s hs
      rw [Set.uIcc_of_le hy.1] at hs
      have h2 : s - 2 ≠ 0 := by linarith [hs.1]
      refine (((hasDerivAt_id' s).sub_const 2).inv h2).neg.congr_deriv ?_
      field_simp
    have hc : ContinuousOn (fun s : ℝ => ((s - 2) ^ 2)⁻¹) (Set.uIcc 3 y) := by
      refine ContinuousOn.inv₀ (by fun_prop) fun s hs => ?_
      rw [Set.uIcc_of_le hy.1] at hs
      have : 0 < s - 2 := by linarith [hs.1]
      positivity
    rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
    norm_num
    ring
  obtain ⟨hm, hb, -⟩ := tiedBuyerDens_facts
  split_ifs with h
  · exact key x ⟨hx.1, h⟩
  · have h1 := not_le.1 h
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 7 / 2)
      (intervalIntegrable_of_bounded hm hb _ _) (intervalIntegrable_of_bounded hm hb _ _),
      key _ ⟨by norm_num, le_rfl⟩]
    have e : ∫ s in (7 / 2 : ℝ)..x, tiedBuyerDens s = ∫ _ in (7 / 2 : ℝ)..x, (4 / 3 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => ?_)
      rw [Set.uIoc_of_le h1.le] at hs
      have h2 : ¬s ≤ 7 / 2 := not_le.2 hs.1
      simp only [tiedBuyerDens]
      rw [Set.indicator_of_mem (Set.mem_Icc.2 ⟨by linarith [hs.1], hs.2.trans hx.2⟩)]
      simp only [h2, ↓reduceIte]
    rw [e, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
    ring

theorem tiedSellerDens_integral {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..x, tiedSellerDens s = if x ≤ 1 / 2 then 4 / 3 * x else (2 - x)⁻¹ := by
  have key : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 2), ∫ s in (0 : ℝ)..y, tiedSellerDens s = 4 / 3 * y := by
    intro y hy
    have e : ∫ s in (0 : ℝ)..y, tiedSellerDens s = ∫ _ in (0 : ℝ)..y, (4 / 3 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hy.1] at hs
      have h1 : s ≤ 1 / 2 := hs.2.trans hy.2
      simp only [tiedSellerDens]
      rw [Set.indicator_of_mem (Set.mem_Icc.2 ⟨hs.1, by linarith⟩)]
      simp only [h1, ↓reduceIte]
    rw [e, intervalIntegral.integral_const, smul_eq_mul]
    ring
  obtain ⟨hm, hb, -⟩ := tiedSellerDens_facts
  split_ifs with h
  · exact key x ⟨hx.1, h⟩
  · have h1 := not_le.1 h
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
      (intervalIntegrable_of_bounded hm hb _ _) (intervalIntegrable_of_bounded hm hb _ _),
      key _ ⟨by norm_num, le_rfl⟩]
    have e : ∫ s in (1 / 2 : ℝ)..x, tiedSellerDens s =
        ∫ s in (1 / 2 : ℝ)..x, ((2 - s) ^ 2)⁻¹ := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => ?_)
      rw [Set.uIoc_of_le h1.le] at hs
      have h2 : ¬s ≤ 1 / 2 := not_le.2 hs.1
      simp only [tiedSellerDens]
      rw [Set.indicator_of_mem (Set.mem_Icc.2 ⟨by linarith [hs.1], hs.2.trans hx.2⟩)]
      simp only [h2, ↓reduceIte]
    have hd : ∀ s ∈ Set.uIcc (1 / 2) x,
        HasDerivAt (fun s : ℝ => (2 - s)⁻¹) ((2 - s) ^ 2)⁻¹ s := by
      intro s hs
      rw [Set.uIcc_of_le h1.le] at hs
      have h2 : 2 - s ≠ 0 := by linarith [hs.2, hx.2]
      refine (((hasDerivAt_id' s).const_sub 2).inv h2).congr_deriv ?_
      field_simp
    have hc : ContinuousOn (fun s : ℝ => ((2 - s) ^ 2)⁻¹) (Set.uIcc (1 / 2) x) := by
      refine ContinuousOn.inv₀ (by fun_prop) fun s hs => ?_
      rw [Set.uIcc_of_le h1.le] at hs
      have : 0 < 2 - s := by linarith [hs.2, hx.2]
      positivity
    rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
    norm_num

/-- The buyer of the example. -/
noncomputable def tiedBuyer : TypeDensity where
  lo := 3
  hi := 4
  lo_lt_hi := by norm_num
  dens := tiedBuyerDens
  measurable_dens := tiedBuyerDens_facts.1
  dens_pos := tiedBuyerDens_facts.2.2
  dens_eq_zero := fun _ hx => Set.indicator_of_notMem hx _
  integral_dens := by
    rw [tiedBuyerDens_integral ⟨by norm_num, le_rfl⟩]; norm_num

/-- The seller of the example. -/
noncomputable def tiedSeller : TypeDensity where
  lo := 0
  hi := 1
  lo_lt_hi := by norm_num
  dens := tiedSellerDens
  measurable_dens := tiedSellerDens_facts.1
  dens_pos := tiedSellerDens_facts.2.2
  dens_eq_zero := fun _ hx => Set.indicator_of_notMem hx _
  integral_dens := by
    rw [tiedSellerDens_integral ⟨by norm_num, le_rfl⟩]; norm_num

theorem tiedBuyer_virtual {x : ℝ} (hx : x ∈ Set.Icc (3 : ℝ) 4) :
    tiedBuyer.virtualValue x = if x ≤ 7 / 2 then 2 else 2 * x - 4 := by
  have h1 : tiedBuyer.cdf x = _ := tiedBuyerDens_integral hx
  have h2 : tiedBuyer.dens x = if x ≤ 7 / 2 then ((x - 2) ^ 2)⁻¹ else 4 / 3 := by
    change tiedBuyerDens x = _
    rw [tiedBuyerDens, Set.indicator_of_mem hx]
  have h3 : x - 2 ≠ 0 := by linarith [hx.1]
  rw [TypeDensity.virtualValue, h1, h2]
  split_ifs
  · field_simp
    ring
  · ring

theorem tiedSeller_virtual {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    tiedSeller.virtualCost x = if x ≤ 1 / 2 then 2 * x else 2 := by
  have h1 : tiedSeller.cdf x = _ := tiedSellerDens_integral hx
  have h2 : tiedSeller.dens x = if x ≤ 1 / 2 then 4 / 3 else ((2 - x) ^ 2)⁻¹ := by
    change tiedSellerDens x = _
    rw [tiedSellerDens, Set.indicator_of_mem hx]
  have h3 : 2 - x ≠ 0 := by linarith [hx.2]
  rw [TypeDensity.virtualCost, h1, h2]
  split_ifs
  · ring
  · field_simp
    ring

/-- The two traders of the example. -/
noncomputable def tiedTrade : Fin 2 → TypeDensity := ![tiedSeller, tiedBuyer]

/-- Both distributions of the example are regular in the sense of Assumption 3.3. -/
theorem tiedTrade_assumption : Assumption33 tiedTrade := by
  refine ⟨fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩
  · change tiedSeller.virtualCost x ≤ tiedSeller.virtualCost y
    rw [tiedSeller_virtual hx, tiedSeller_virtual hy]
    split_ifs <;> linarith
  · change tiedBuyer.virtualValue x ≤ tiedBuyer.virtualValue y
    rw [tiedBuyer_virtual hx, tiedBuyer_virtual hy]
    split_ifs <;> linarith

theorem tiedTrade_gain {θ : Fin 2 → ℝ} (hθ : IsProfile tiedTrade θ) :
    0 ≤ virtualGain tiedTrade θ ∧
      (virtualGain tiedTrade θ = 0 ↔ 1 / 2 < θ 0 ∧ θ 1 ≤ 7 / 2) := by
  have h0 : θ 0 ∈ Set.Icc (0 : ℝ) 1 := hθ 0
  have h1 : θ 1 ∈ Set.Icc (3 : ℝ) 4 := hθ 1
  change 0 ≤ tiedBuyer.virtualValue (θ 1) - tiedSeller.virtualCost (θ 0) ∧
    (tiedBuyer.virtualValue (θ 1) - tiedSeller.virtualCost (θ 0) = 0 ↔ _)
  rw [tiedBuyer_virtual h1, tiedSeller_virtual h0]
  split_ifs with h2 h3 h3
  · exact ⟨by linarith, fun h => by linarith, fun h => by linarith [h.1]⟩
  · exact ⟨by linarith, fun _ => ⟨not_le.1 h3, h2⟩, fun _ => by ring⟩
  · exact ⟨by linarith, fun h => by linarith, fun h => absurd h.2 h2⟩
  · exact ⟨by linarith, fun h => by linarith, fun h => absurd h.2 h2⟩

/-- The probability of a tie `ψ_B(θ_B) = ψ_S(θ_S)` in the example is `1/9`. -/
theorem tiedTrade_probability :
    (prior tiedTrade).real {θ | 1 / 2 < θ 0 ∧ θ 1 ≤ 7 / 2} = 1 / 9 := by
  have := fun j => (tiedTrade j).isProbabilityMeasure
  have e : {θ : Fin 2 → ℝ | 1 / 2 < θ 0 ∧ θ 1 ≤ 7 / 2} =
      Set.univ.pi ![Set.Ioi (1 / 2), Set.Iic (7 / 2)] := by
    ext θ
    simp [Set.mem_pi, Fin.forall_fin_two]
  have h0 : tiedSeller.measure.real (Set.Ioi (1 / 2)) = 1 / 3 := by
    have := tiedSeller.isProbabilityMeasure
    have h1 := tiedSeller.measureReal_Iic (s := 1 / 2) ⟨by norm_num [tiedSeller],
      by norm_num [tiedSeller]⟩
    have h2 : tiedSeller.cdf (1 / 2) = _ :=
      tiedSellerDens_integral (x := 1 / 2) ⟨by norm_num, by norm_num⟩
    rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, h1, h2]
    norm_num
  have h1 : tiedBuyer.measure.real (Set.Iic (7 / 2)) = 1 / 3 := by
    have h2 : tiedBuyer.cdf (7 / 2) = _ :=
      tiedBuyerDens_integral (x := 7 / 2) ⟨by norm_num, by norm_num⟩
    rw [tiedBuyer.measureReal_Iic ⟨by norm_num [tiedBuyer], by norm_num [tiedBuyer]⟩, h2]
    norm_num
  rw [e, measureReal_def, prior, Measure.pi_pi, Fin.prod_univ_two, ENNReal.toReal_mul]
  change tiedSeller.measure.real (Set.Ioi (1 / 2)) * tiedBuyer.measure.real (Set.Iic (7 / 2)) = _
  rw [h0, h1]
  norm_num

/-- Trade at the prices `p` and `r` satisfies the payment formulas if `p` is the highest type of the
seller and `r` the lowest type of the buyer. -/
theorem tradePrices_tight (D : Fin 2 → TypeDensity) :
    (tradePrices (D 0).hi (D 1).lo).HasTightPayments D := by
  obtain ⟨-, -, -, -, hIC, -⟩ := tradePrices_spec D (D 0).hi (D 1).lo
  refine (TradeMechanism.hasTightPayments_iff hIC).2 ⟨?_, ?_⟩
  · have e : (tradePrices (D 0).hi (D 1).lo).TS D (D 0).hi =
        (D 0).hi * (tradePrices (D 0).hi (D 1).lo).QS D (D 0).hi := integral_const_mul _ _
    rw [TradeMechanism.US, e]
    ring
  · have e : (tradePrices (D 0).hi (D 1).lo).TB D (D 1).lo =
        (D 1).lo * (tradePrices (D 0).hi (D 1).lo).QB D (D 1).lo := integral_const_mul _ _
    rw [TradeMechanism.UB, e]
    ring

/-- **Proposition 3.14, "necessary", fails with positive probability** (Börgers, p. 72). In the
example `tiedTrade`, which satisfies Assumption 3.3, two deterministic mechanisms maximise expected
profit. The first has the rule (i) of the proposition. In the second, trade takes place at every
type vector, the seller receives `1` and the buyer pays `3`. The rules differ with probability
`1/9`. -/
theorem proposition_3_14_ties_printed_false : Assumption33 tiedTrade ∧
    ∃ M M' : TradeMechanism, M.IsProfitMax tiedTrade ∧ M'.IsProfitMax tiedTrade ∧
      IsYesNo tiedTrade M.q ∧ IsYesNo tiedTrade M'.q ∧
      (∀ θ, IsProfile tiedTrade θ → M.q θ = profitTrade tiedTrade θ) ∧
      (∀ θ, IsProfile tiedTrade θ → M'.q θ = 1 ∧ M'.tS θ = 1 ∧ M'.tB θ = 3) ∧
      M'.surplus tiedTrade = 2 ∧ (prior tiedTrade).real {θ | M.q θ ≠ M'.q θ} = 1 / 9 := by
  have hp := isProbabilityMeasure_prior tiedTrade
  have hD := tiedTrade_assumption
  obtain ⟨M, hM, hq, -⟩ := TradeMechanism.proposition_3_14_exists hD
  obtain ⟨a1, a2, -, -, a3, -⟩ := tradePrices_spec tiedTrade 1 3
  have hT : (tradePrices 1 3).HasTightPayments tiedTrade := tradePrices_tight tiedTrade
  have h1 : ∀ θ, IsProfile tiedTrade θ → (tradePrices 1 3).q θ = 1 ∧
      (tradePrices 1 3).tS θ = 1 ∧ (tradePrices 1 3).tB θ = 3 := fun θ hθ => by
    have h0 : θ 0 ≤ 1 := (hθ 0).2
    have h1 : 3 ≤ θ 1 := (hθ 1).1
    rw [tradePrices_q, (tradePrices_t 1 3 θ).1, (tradePrices_t 1 3 θ).2]
    simp [h0, h1]
  have h2 : ∀ θ, IsProfile tiedTrade θ →
      (profitTrade tiedTrade θ = 0 ↔ 1 / 2 < θ 0 ∧ θ 1 ≤ 7 / 2) := fun θ hθ => by
    obtain ⟨b1, b2⟩ := tiedTrade_gain hθ
    rw [← b2]
    constructor
    · intro h
      by_contra h'
      rw [profitTrade_of_pos (lt_of_le_of_ne b1 (Ne.symm h'))] at h
      exact one_ne_zero h
    · exact fun h => profitTrade_of_nonpos h.le
  have hM' : (tradePrices 1 3).IsProfitMax tiedTrade := by
    refine (TradeMechanism.proposition_3_14 hD a1 a3).2 ⟨?_, hT⟩
    filter_upwards [ae_isProfile tiedTrade] with θ hθ h
    have h3 : virtualGain tiedTrade θ ≠ 0 := sub_ne_zero.2 h
    rw [(h1 θ hθ).1, profitTrade_of_pos (lt_of_le_of_ne (tiedTrade_gain hθ).1 h3.symm)]
  refine ⟨hD, M, tradePrices 1 3, hM, hM', ?_, a2, fun θ _ => by rw [hq], h1, ?_, ?_⟩
  · rw [hq]; exact (profitTrade_isTradeRule tiedTrade).2
  · have e : ∫ θ, ((tradePrices 1 3).tB θ - (tradePrices 1 3).tS θ) ∂prior tiedTrade =
        ∫ _, (2 : ℝ) ∂prior tiedTrade :=
      integral_congr_ae ((ae_isProfile tiedTrade).mono fun θ hθ => by
        simp only [(h1 θ hθ).2.1, (h1 θ hθ).2.2]; norm_num)
    rw [TradeMechanism.surplus, e]
    simp
  · rw [← tiedTrade_probability]
    refine measureReal_congr ?_
    filter_upwards [ae_isProfile tiedTrade] with θ hθ
    refine propext ?_
    rw [(h1 θ hθ).1, hq, ← h2 θ hθ]
    rcases (profitTrade_isTradeRule tiedTrade).2 θ hθ with h | h <;> simp [h]

end Borgers.BayesianExamples
