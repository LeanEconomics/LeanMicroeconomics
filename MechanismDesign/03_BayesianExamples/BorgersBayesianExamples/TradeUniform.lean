/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianExamples.TradeProfit
import MWGMechanismDesign.Auctions23B

/-!
# Bilateral trade with uniform types

Börgers, *An Introduction to the Theory of Mechanism Design*, Example 3.4 and Propositions 3.15 and
3.16 (pp. 73-74). Both types are uniform on `[0, 1]`.

* `uniformTrade`, `uniformTrade_assumption` (Assumption 3.3, here with strict monotonicity).
* `thresholdTrade s`: trade iff `θ_B - θ_S > s`; `equation_3_76`: the rule (3.70) is of this form
  with `s = l / (1 + 2 l)`.
* `equation_3_77`, `equation_3_78`: the expected transfers; `equation_3_80`: the budget
  balances iff `s = 1/4` or `s = 1`.
* `proposition_3_15`, `proposition_3_16`: the optimal mechanisms have the thresholds `1/4` and
  `1/2`, outside a set of probability zero.
* `example_3_4_values`: probabilities of trade `1/2`, `9/32`, `1/8` and gains from trade `1/6`,
  `9/64`, `1/12` in the first-best, the second-best and the profit-maximising mechanism, and the
  profit `1/24`. These numbers are not in the book.
* `claim_3_4_extreme_types_printed_false`: the sentence on p. 67 about the types whose constraints
  bind in the pivot mechanism names the wrong types.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity uniform01 clamp01)

/-- Example 3.4 (Börgers, p. 73): both types are uniform on `[0, 1]`. -/
noncomputable def uniformTrade : Fin 2 → TypeDensity := fun _ => uniform01

theorem uniformTrade_lo (i : Fin 2) : (uniformTrade i).lo = 0 := rfl

theorem uniformTrade_hi (i : Fin 2) : (uniformTrade i).hi = 1 := rfl

theorem isProfile_uniformTrade {θ : Fin 2 → ℝ} : IsProfile uniformTrade θ ↔
    θ 0 ∈ Set.Icc (0 : ℝ) 1 ∧ θ 1 ∈ Set.Icc (0 : ℝ) 1 := isProfile_two

theorem uniformTrade_virtual (i : Fin 2) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (uniformTrade i).virtualValue x = 2 * x - 1 ∧ (uniformTrade i).virtualCost x = 2 * x := by
  have h1 : uniform01.dens x = 1 := by
    change (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 - 0 : ℝ)⁻¹) x = 1
    rw [Set.indicator_of_mem hx]; norm_num
  have h2 := MWG.MechanismDesign.uniform01_cdf hx
  simp only [uniformTrade, TypeDensity.virtualValue, TypeDensity.virtualCost, h1, h2]
  constructor <;> ring

/-- "Note that this satisfies the regularity condition" (Börgers, p. 73); both functions are
strictly increasing. -/
theorem uniformTrade_assumption : Assumption33 uniformTrade ∧
    StrictMonoOn (uniformTrade 0).virtualCost
      (Set.Icc (uniformTrade 0).lo (uniformTrade 0).hi) ∧
    StrictMonoOn (uniformTrade 1).virtualValue
      (Set.Icc (uniformTrade 1).lo (uniformTrade 1).hi) := by
  have h0 : StrictMonoOn (uniformTrade 0).virtualCost
      (Set.Icc (uniformTrade 0).lo (uniformTrade 0).hi) := fun x hx y hy hxy => by
    rw [(uniformTrade_virtual 0 hx).2, (uniformTrade_virtual 0 hy).2]; linarith
  have h1 : StrictMonoOn (uniformTrade 1).virtualValue
      (Set.Icc (uniformTrade 1).lo (uniformTrade 1).hi) := fun x hx y hy hxy => by
    rw [(uniformTrade_virtual 1 hx).1, (uniformTrade_virtual 1 hy).1]; linarith
  exact ⟨⟨h0.monotoneOn, h1.monotoneOn⟩, h0, h1⟩

theorem uniformTrade_overlap : (uniformTrade 1).lo < (uniformTrade 0).hi ∧
    (uniformTrade 0).lo < (uniformTrade 1).hi := ⟨zero_lt_one, zero_lt_one⟩

/-! ### Threshold rules -/

/-- Trade iff the buyer's value exceeds the seller's value by more than `s`. -/
noncomputable def thresholdTrade (s : ℝ) : (Fin 2 → ℝ) → ℝ :=
  {θ | s < θ 1 - θ 0}.indicator 1

theorem thresholdTrade_apply (s : ℝ) (θ : Fin 2 → ℝ) :
    thresholdTrade s θ = if s < θ 1 - θ 0 then 1 else 0 := by
  simp [thresholdTrade, Set.indicator_apply]

theorem measurable_thresholdTrade (s : ℝ) : Measurable (thresholdTrade s) :=
  measurable_one.indicator (measurableSet_lt measurable_const measurable_tradeGain)

theorem thresholdTrade_isTradeRule (D : Fin 2 → TypeDensity) (s : ℝ) :
    IsTradeRule D (thresholdTrade s) ∧ IsYesNo D (thresholdTrade s) :=
  isTradeRule_indicator (measurableSet_lt measurable_const measurable_tradeGain)

theorem uniform_virtualGain {θ : Fin 2 → ℝ} (hθ : IsProfile uniformTrade θ) :
    virtualGain uniformTrade θ = 2 * (θ 1 - θ 0) - 1 := by
  rw [virtualGain, (uniformTrade_virtual 1 (hθ 1)).1, (uniformTrade_virtual 0 (hθ 0)).2]
  ring

/-- **(3.74)-(3.76)** (Börgers, p. 73): for `l > 0` trade takes place under the welfare-maximising
rule iff `θ_B - θ_S > l / (1 + 2 l)`. -/
theorem equation_3_76 {l : ℝ} (hl : 0 < l) {θ : Fin 2 → ℝ} (hθ : IsProfile uniformTrade θ) :
    (θ 0 + l / (1 + l) * ((uniformTrade 0).cdf (θ 0) / (uniformTrade 0).dens (θ 0)) <
        θ 1 - l / (1 + l) * ((1 - (uniformTrade 1).cdf (θ 1)) / (uniformTrade 1).dens (θ 1)) ↔
      θ 0 + l / (1 + l) * θ 0 < θ 1 - l / (1 + l) * (1 - θ 1)) ∧
    (θ 0 + l / (1 + l) * θ 0 < θ 1 - l / (1 + l) * (1 - θ 1) ↔
      l / (1 + 2 * l) < θ 1 - θ 0) := by
  have h0 := (uniformTrade_virtual 0 (hθ 0)).2
  have h1 := (uniformTrade_virtual 1 (hθ 1)).1
  rw [TypeDensity.virtualCost] at h0
  rw [TypeDensity.virtualValue] at h1
  have e0 : (uniformTrade 0).cdf (θ 0) / (uniformTrade 0).dens (θ 0) = θ 0 := by linarith
  have e1 : (1 - (uniformTrade 1).cdf (θ 1)) / (uniformTrade 1).dens (θ 1) = 1 - θ 1 := by
    linarith
  rw [e0, e1]
  refine ⟨Iff.rfl, ?_⟩
  have hp : 0 < 1 + l := by linarith
  have hr : 0 < 1 + 2 * l := by linarith
  have e : (θ 1 - l / (1 + l) * (1 - θ 1)) - (θ 0 + l / (1 + l) * θ 0) =
      ((θ 1 - θ 0) * (1 + 2 * l) - l) / (1 + l) := by field_simp; ring
  rw [← sub_pos, e, div_pos_iff_of_pos_right hp, sub_pos, div_lt_iff₀ hr]

theorem discountedTrade_uniform {l : ℝ} (hl : 0 < l) :
    discountedTrade uniformTrade l =ᵐ[prior uniformTrade] thresholdTrade (l / (1 + 2 * l)) := by
  have hr : 0 < 1 + 2 * l := by linarith
  filter_upwards [ae_isProfile uniformTrade, uniformTrade_assumption.1.ties_multiplier hl]
    with θ hθ h
  have e : tradeGain θ + l * virtualGain uniformTrade θ = (θ 1 - θ 0) * (1 + 2 * l) - l := by
    rw [uniform_virtualGain hθ, tradeGain]; ring
  rw [e] at h
  rw [thresholdTrade_apply]
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [discountedTrade_of_neg hl (by rw [e]; exact h1)]
    have h2 : ¬l / (1 + 2 * l) < θ 1 - θ 0 := by rw [div_lt_iff₀ hr]; linarith
    simp only [h2, ↓reduceIte]
  · rw [discountedTrade_of_nonneg hl (by rw [e]; exact h1.le)]
    have h2 : l / (1 + 2 * l) < θ 1 - θ 0 := by rw [div_lt_iff₀ hr]; linarith
    simp only [h2, ↓reduceIte]

/-! ### Interim probabilities and expected values -/

/-- Under a threshold rule the buyer of type `z` trades with probability `max(z - s, 0)`. -/
theorem thresholdTrade_buyer {s z : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    interimMean uniformTrade 1 (thresholdTrade s) z = if s < z then z - s else 0 := by
  rw [interimMean_one _ (measurable_thresholdTrade s)]
  change ∫ x, thresholdTrade s ![x, z] ∂uniform01.measure = _
  rw [MWG.MechanismDesign.uniform01_integral]
  have e : ∀ x : ℝ, thresholdTrade s ![x, z] = if x < z - s then (1 : ℝ) else 0 := fun x => by
    rw [thresholdTrade_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    congr 1
    exact propext ⟨fun h => by linarith, fun h => by linarith⟩
  simp only [e]
  rw [MWG.MechanismDesign.au_int_lt (z - s) fun _ => 1]
  split_ifs with h
  · rw [MWG.MechanismDesign.clamp01_of_mem ⟨by linarith, by linarith [hz.2, hs.1]⟩]; simp
  · rw [MWG.MechanismDesign.clamp01_of_nonpos (by linarith)]; simp

/-- Under a threshold rule the seller of type `z` trades with probability `max(1 - s - z, 0)`. -/
theorem thresholdTrade_seller {s z : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    interimMean uniformTrade 0 (thresholdTrade s) z = if z < 1 - s then 1 - s - z else 0 := by
  rw [interimMean_zero _ (measurable_thresholdTrade s)]
  change ∫ x, thresholdTrade s ![z, x] ∂uniform01.measure = _
  rw [MWG.MechanismDesign.uniform01_integral]
  have e : ∀ x : ℝ, thresholdTrade s ![z, x] = if z + s < x then (1 : ℝ) else 0 := fun x => by
    rw [thresholdTrade_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    congr 1
    exact propext ⟨fun h => by linarith, fun h => by linarith⟩
  simp only [e]
  rw [MWG.MechanismDesign.au_int_gt (z + s) fun _ => 1]
  split_ifs with h
  · rw [MWG.MechanismDesign.clamp01_of_mem ⟨by linarith [hz.1, hs.1], by linarith⟩]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  · rw [MWG.MechanismDesign.clamp01_of_one_le (by linarith)]; simp

theorem trade_integral_quadratic (a b c u v : ℝ) : ∫ x in u..v, (a + b * x + c * x ^ 2) =
    a * (v - u) + b * (v ^ 2 - u ^ 2) / 2 + c * (v ^ 3 - u ^ 3) / 3 := by
  have h : ∀ x ∈ Set.uIcc u v, HasDerivAt
      (fun x : ℝ => a * x + b * x ^ 2 / 2 + c * x ^ 3 / 3) (a + b * x + c * x ^ 2) x := by
    intro x _
    have h1 := (((hasDerivAt_id x).const_mul a).add (((hasDerivAt_pow 2 x).const_mul b).div_const
      2)).add (((hasDerivAt_pow 3 x).const_mul c).div_const 3)
    refine (h1.congr_deriv ?_)
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((by fun_prop : Continuous fun x : ℝ => a + b * x + c * x ^ 2).intervalIntegrable _ _)]
  ring

/-- `E[q (a + b θ_B)]` for a threshold rule. -/
theorem thresholdTrade_integral_buyer {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (a b : ℝ) :
    ∫ θ, thresholdTrade s θ * (a + b * θ 1) ∂prior uniformTrade =
      a * ((1 - s) ^ 2 / 2) + b * ((1 - s ^ 3) / 3 - s * (1 - s ^ 2) / 2) := by
  have := (uniformTrade 1).isProbabilityMeasure
  have hi : Integrable (fun z => a + b * z) (uniformTrade 1).measure :=
    (integrable_const a).add ((integrable_id_measure uniform01).const_mul b)
  rw [(thresholdTrade_isTradeRule uniformTrade s).1.integral_mul_eq 1 (f := fun z => a + b * z) hi]
  change ∫ z, (a + b * z) * _ ∂uniform01.measure = _
  rw [MWG.MechanismDesign.uniform01_integral,
    intervalIntegral.integral_congr (g := fun z => if s < z then
      (-(a * s)) + (a - b * s) * z + b * z ^ 2 else 0) fun z hz => by
        rw [Set.uIcc_of_le zero_le_one] at hz
        simp only [thresholdTrade_buyer hs hz]
        split_ifs <;> ring,
    MWG.MechanismDesign.au_int_gt, MWG.MechanismDesign.clamp01_of_mem hs, trade_integral_quadratic]
  ring

/-- `E[q (a + b θ_S)]` for a threshold rule. -/
theorem thresholdTrade_integral_seller {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (a b : ℝ) :
    ∫ θ, thresholdTrade s θ * (a + b * θ 0) ∂prior uniformTrade =
      a * ((1 - s) ^ 2 / 2) + b * ((1 - s) ^ 3 / 6) := by
  have := (uniformTrade 0).isProbabilityMeasure
  have hi : Integrable (fun z => a + b * z) (uniformTrade 0).measure :=
    (integrable_const a).add ((integrable_id_measure uniform01).const_mul b)
  rw [(thresholdTrade_isTradeRule uniformTrade s).1.integral_mul_eq 0 (f := fun z => a + b * z) hi]
  change ∫ z, (a + b * z) * _ ∂uniform01.measure = _
  rw [MWG.MechanismDesign.uniform01_integral,
    intervalIntegral.integral_congr (g := fun z => if z < 1 - s then
      (a * (1 - s)) + (b * (1 - s) - a) * z + (-b) * z ^ 2 else 0) fun z hz => by
        rw [Set.uIcc_of_le zero_le_one] at hz
        simp only [thresholdTrade_seller hs hz]
        split_ifs <;> ring,
    MWG.MechanismDesign.au_int_lt,
    MWG.MechanismDesign.clamp01_of_mem ⟨by linarith [hs.2], by linarith [hs.1]⟩,
    trade_integral_quadratic]
  ring

/-- **(3.77)** (Börgers, p. 73): the buyer's expected payment under a threshold rule, with the
payments of Proposition 3.13. -/
theorem equation_3_77 {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∫ θ, thresholdTrade s θ * (uniformTrade 1).virtualValue (θ 1) ∂prior uniformTrade =
      1 / 3 * s ^ 3 - 1 / 2 * s ^ 2 + 1 / 6 := by
  have e : ∫ θ, thresholdTrade s θ * (uniformTrade 1).virtualValue (θ 1) ∂prior uniformTrade =
      ∫ θ, thresholdTrade s θ * (-1 + 2 * θ 1) ∂prior uniformTrade :=
    integral_congr_ae ((ae_isProfile uniformTrade).mono fun θ hθ => by
      simp only [(uniformTrade_virtual 1 (hθ 1)).1]; ring)
  rw [e, thresholdTrade_integral_buyer hs]
  ring

/-- **(3.78)** (Börgers, p. 73): the seller's expected receipt under a threshold rule, with the
payments of Proposition 3.13. -/
theorem equation_3_78 {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (uniformTrade 0).hi - ∫ θ, (1 - thresholdTrade s θ) * (uniformTrade 0).virtualCost (θ 0)
        ∂prior uniformTrade = 1 / 3 * (1 - s) ^ 3 ∧
      ∫ θ, thresholdTrade s θ * (uniformTrade 0).virtualCost (θ 0) ∂prior uniformTrade =
        1 / 3 * (1 - s) ^ 3 := by
  have hc := integrable_cost uniformTrade
  have hq := (thresholdTrade_isTradeRule uniformTrade s).1
  have e : ∫ θ, thresholdTrade s θ * (uniformTrade 0).virtualCost (θ 0) ∂prior uniformTrade =
      ∫ θ, thresholdTrade s θ * (0 + 2 * θ 0) ∂prior uniformTrade :=
    integral_congr_ae ((ae_isProfile uniformTrade).mono fun θ hθ => by
      simp only [(uniformTrade_virtual 0 (hθ 0)).2]; ring)
  have h2 : ∫ θ, thresholdTrade s θ * (uniformTrade 0).virtualCost (θ 0) ∂prior uniformTrade =
      1 / 3 * (1 - s) ^ 3 := by
    rw [e, thresholdTrade_integral_seller hs]; ring
  refine ⟨?_, h2⟩
  have e3 : ∫ θ, (1 - thresholdTrade s θ) * (uniformTrade 0).virtualCost (θ 0)
      ∂prior uniformTrade = ∫ θ, (uniformTrade 0).virtualCost (θ 0) ∂prior uniformTrade -
        ∫ θ, thresholdTrade s θ * (uniformTrade 0).virtualCost (θ 0) ∂prior uniformTrade := by
    rw [← integral_sub hc (hq.integrable_mul hc)]
    exact integral_congr_ae (Eventually.of_forall fun θ => by ring)
  rw [e3, h2, integral_cost]
  ring

/-- The designer's expected surplus under a threshold rule: (3.77) minus (3.78). -/
theorem thresholdTrade_surplus {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∫ θ, thresholdTrade s θ * virtualGain uniformTrade θ ∂prior uniformTrade =
      (1 - s) ^ 2 * (4 * s - 1) / 6 := by
  have hq := (thresholdTrade_isTradeRule uniformTrade s).1
  have e : ∫ θ, thresholdTrade s θ * virtualGain uniformTrade θ ∂prior uniformTrade =
      ∫ θ, thresholdTrade s θ * (uniformTrade 1).virtualValue (θ 1) ∂prior uniformTrade -
        ∫ θ, thresholdTrade s θ * (uniformTrade 0).virtualCost (θ 0) ∂prior uniformTrade := by
    rw [← integral_sub (hq.integrable_mul (integrable_value uniformTrade))
      (hq.integrable_mul (integrable_cost uniformTrade))]
    exact integral_congr_ae (Eventually.of_forall fun θ => by simp only [virtualGain]; ring)
  rw [e, equation_3_77 hs, (equation_3_78 hs).2]
  ring

/-- **(3.79), (3.80)** (Börgers, pp. 73-74): the budget balances iff `s = 1/4` or `s = 1`. -/
theorem equation_3_80 (s : ℝ) :
    1 / 3 * s ^ 3 - 1 / 2 * s ^ 2 + 1 / 6 = 1 / 3 * (1 - s) ^ 3 ↔ s = 1 / 4 ∨ s = 1 := by
  have e : 1 / 3 * s ^ 3 - 1 / 2 * s ^ 2 + 1 / 6 - 1 / 3 * (1 - s) ^ 3 =
      2 / 3 * ((s - 1 / 4) * (s - 1) ^ 2) := by ring
  rw [← sub_eq_zero, e]
  simp [sub_eq_zero]

/-- Börgers, p. 74: the solution `s = 1/4` is of the form `l / (1 + 2 l)` with `l > 0`, namely for
`l = 1/2` only; the solution `s = 1` is not of this form. -/
theorem claim_3_4_threshold_multiplier {l : ℝ} (hl : 0 < l) :
    (l / (1 + 2 * l) = 1 / 4 ↔ l = 1 / 2) ∧ l / (1 + 2 * l) ≠ 1 := by
  have hr : 0 < 1 + 2 * l := by linarith
  refine ⟨?_, ?_⟩
  · rw [div_eq_iff hr.ne']
    constructor <;> intro h <;> linarith
  · rw [Ne, div_eq_iff hr.ne']
    intro h
    linarith

/-! ### Propositions 3.15 and 3.16 -/

namespace TradeMechanism

variable {M : TradeMechanism}

/-- **Proposition 3.15** (Börgers, p. 74), with all optimal mechanisms. Let both types be uniform on
`[0, 1]`. An incentive compatible mechanism is individually rational and budget balanced and
maximises expected welfare among all such mechanisms iff trade takes place, outside a set of
probability zero, exactly when `θ_B - θ_S > 1/4`, and the payment formulas of Proposition 3.13
hold. -/
theorem proposition_3_15 (hM : M.IsAdmissible uniformTrade) (hIC : M.IsIC uniformTrade) :
    M.IsSecondBest uniformTrade ↔
      M.q =ᵐ[prior uniformTrade] thresholdTrade (1 / 4) ∧ M.HasTightPayments uniformTrade := by
  have hq4 : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [proposition_3_13 uniformTrade_overlap.1 uniformTrade_overlap.2 uniformTrade_assumption.1 hM
    hIC, claim_3_4_K_zero]
  have hval : ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → M.q =ᵐ[prior uniformTrade] thresholdTrade s →
      ∫ θ, M.q θ * virtualGain uniformTrade θ ∂prior uniformTrade =
        (1 - s) ^ 2 * (4 * s - 1) / 6 := fun hs h => by
    rw [← thresholdTrade_surplus hs]
    exact integral_congr_ae (h.mono fun θ hθ => by simp only [hθ])
  constructor
  · rintro ⟨⟨l, hl, h⟩, hb, hT⟩
    have h1 := h.trans (discountedTrade_uniform hl)
    have hr : 0 < 1 + 2 * l := by linarith
    have hs : l / (1 + 2 * l) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(div_pos hl hr).le, (div_le_one hr).2 (by linarith)⟩
    rw [hval hs h1] at hb
    have h2 : l / (1 + 2 * l) = 1 / 4 := by
      have h3 : (1 - l / (1 + 2 * l)) ≠ 0 := fun h3 =>
        (claim_3_4_threshold_multiplier hl).2 (by linarith)
      have h4 : (1 - l / (1 + 2 * l)) ^ 2 * (4 * (l / (1 + 2 * l)) - 1) = 0 := by linarith
      have := (mul_eq_zero.1 h4).resolve_left (pow_ne_zero 2 h3)
      linarith
    rw [h2] at h1
    exact ⟨h1, hT⟩
  · rintro ⟨h, hT⟩
    have hl : (0 : ℝ) < 1 / 2 := by norm_num
    have h1 := discountedTrade_uniform hl
    rw [(claim_3_4_threshold_multiplier hl).1.2 rfl] at h1
    refine ⟨⟨1 / 2, hl, h.trans h1.symm⟩, ?_, hT⟩
    rw [hval hq4 h]
    norm_num

/-- **Proposition 3.16** (Börgers, p. 74), with all optimal mechanisms. Let both types be uniform on
`[0, 1]`. An incentive compatible mechanism is individually rational and maximises expected profit
among all such mechanisms iff trade takes place, outside a set of probability zero, exactly when
`θ_B - θ_S > 1/2`, and the payment formulas of Proposition 3.14 hold. -/
theorem proposition_3_16 (hM : M.IsAdmissible uniformTrade) (hIC : M.IsIC uniformTrade) :
    M.IsProfitMax uniformTrade ↔
      M.q =ᵐ[prior uniformTrade] thresholdTrade (1 / 2) ∧ M.HasTightPayments uniformTrade := by
  rw [proposition_3_14_strict uniformTrade_assumption.1 (Or.inl uniformTrade_assumption.2.1) hM hIC]
  have h : profitTrade uniformTrade =ᵐ[prior uniformTrade] thresholdTrade (1 / 2) := by
    filter_upwards [ae_isProfile uniformTrade] with θ hθ
    rw [thresholdTrade_apply]
    have e := uniform_virtualGain hθ
    split_ifs with h
    · exact profitTrade_of_pos (by rw [e]; linarith)
    · exact profitTrade_of_nonpos (by rw [e]; linarith)
  exact and_congr_left fun _ => ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩

end TradeMechanism

/-- With uniform types the first-best rule is the threshold rule with `s = 0`, almost surely. -/
theorem efficientTrade_uniform : efficientTrade =ᵐ[prior uniformTrade] thresholdTrade 0 := by
  filter_upwards [ae_values_ne uniformTrade] with θ hθ
  rw [thresholdTrade_apply]
  rcases lt_or_gt_of_ne hθ with h | h
  · rw [efficientTrade_of_lt h]
    simp [not_lt.2 h.le]
  · rw [efficientTrade_of_le h.le]
    simp [h]

/-- The probability of trade and the expected gains from trade under a threshold rule. -/
theorem thresholdTrade_values {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∫ θ, thresholdTrade s θ ∂prior uniformTrade = (1 - s) ^ 2 / 2 ∧
      ∫ θ, thresholdTrade s θ * tradeGain θ ∂prior uniformTrade =
        1 / 6 - s ^ 2 / 2 + s ^ 3 / 3 := by
  have hq := (thresholdTrade_isTradeRule uniformTrade s).1
  constructor
  · have h := thresholdTrade_integral_seller hs 1 0
    simp only [zero_mul, add_zero, mul_one, one_mul] at h
    exact h
  · have h1 := thresholdTrade_integral_buyer hs 0 1
    have h0 := thresholdTrade_integral_seller hs 0 1
    simp only [zero_add, one_mul, zero_mul] at h1 h0
    have e : ∫ θ, thresholdTrade s θ * tradeGain θ ∂prior uniformTrade =
        ∫ θ, thresholdTrade s θ * θ 1 ∂prior uniformTrade -
          ∫ θ, thresholdTrade s θ * θ 0 ∂prior uniformTrade := by
      rw [← integral_sub (hq.integrable_mul (integrable_type uniformTrade 1))
        (hq.integrable_mul (integrable_type uniformTrade 0))]
      exact integral_congr_ae (Eventually.of_forall fun θ => by simp only [tradeGain]; ring)
    rw [e, h1, h0]
    ring

/-- "In both mechanisms, trade takes place less frequently than in the first best, but an expected
profit-maximising mechanism designer arranges for less trade than an expected welfare-maximising
mechanism designer" (Börgers, p. 74), in numbers: the probabilities of trade are `1/2`, `9/32` and
`1/8`, the expected gains from trade `1/6`, `9/64` and `1/12`, and the largest profit is `1/24`. -/
theorem example_3_4_values :
    ∫ θ, efficientTrade θ ∂prior uniformTrade = 1 / 2 ∧
      ∫ θ, thresholdTrade (1 / 4) θ ∂prior uniformTrade = 9 / 32 ∧
      ∫ θ, thresholdTrade (1 / 2) θ ∂prior uniformTrade = 1 / 8 ∧
      ∫ θ, efficientTrade θ * tradeGain θ ∂prior uniformTrade = 1 / 6 ∧
      ∫ θ, thresholdTrade (1 / 4) θ * tradeGain θ ∂prior uniformTrade = 9 / 64 ∧
      ∫ θ, thresholdTrade (1 / 2) θ * tradeGain θ ∂prior uniformTrade = 1 / 12 ∧
      ∀ M : TradeMechanism, M.IsProfitMax uniformTrade → M.surplus uniformTrade = 1 / 24 := by
  have h0 := thresholdTrade_values (s := 0) ⟨le_rfl, zero_le_one⟩
  have h4 := thresholdTrade_values (s := 1 / 4) ⟨by norm_num, by norm_num⟩
  have h2 := thresholdTrade_values (s := 1 / 2) ⟨by norm_num, by norm_num⟩
  have e1 : ∫ θ, efficientTrade θ ∂prior uniformTrade =
      ∫ θ, thresholdTrade 0 θ ∂prior uniformTrade := integral_congr_ae efficientTrade_uniform
  have e2 : ∫ θ, efficientTrade θ * tradeGain θ ∂prior uniformTrade =
      ∫ θ, thresholdTrade 0 θ * tradeGain θ ∂prior uniformTrade :=
    integral_congr_ae (efficientTrade_uniform.mono fun θ hθ => by simp only [hθ])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun M hM => ?_⟩
  · rw [e1, h0.1]; norm_num
  · rw [h4.1]; norm_num
  · rw [h2.1]; norm_num
  · rw [e2, h0.2]; norm_num
  · rw [h4.2]; norm_num
  · rw [h2.2]; norm_num
  · obtain ⟨hq, hT⟩ := (TradeMechanism.proposition_3_16 hM.1.1 hM.1.2.1).1 hM
    rw [TradeMechanism.equation_3_73 hM.1.1 hM.1.2.1 hT]
    have e : ∫ θ, M.q θ * virtualGain uniformTrade θ ∂prior uniformTrade =
        ∫ θ, thresholdTrade (1 / 2) θ * virtualGain uniformTrade θ ∂prior uniformTrade :=
      integral_congr_ae (hq.mono fun θ hθ => by simp only [hθ])
    rw [e, thresholdTrade_surplus ⟨by norm_num, by norm_num⟩]
    norm_num

/-- **The sentence on p. 67** (Börgers) that in the pivot mechanism the constraints of "the lowest
type of the seller and the highest type of the buyer" hold with equality **is false** as printed:
with uniform types the lowest type of the seller, `0`, has the expected utility `1/2`, and so has
the highest type of the buyer. The correct types are in `tradePivot_binds`. -/
theorem claim_3_4_extreme_types_printed_false :
    (tradePivot uniformTrade).US uniformTrade (uniformTrade 0).lo = 1 / 2 ∧
      (tradePivot uniformTrade).UB uniformTrade (uniformTrade 1).hi = 1 / 2 := by
  have hA := tradePivot_isAdmissible uniformTrade
  have hp := isProbabilityMeasure_prior uniformTrade
  have hE : ∀ i : Fin 2, ∫ y : Fin 2 → ℝ, y i ∂prior uniformTrade = 1 / 2 := fun i => by
    have h1 := integral_map (μ := prior uniformTrade) (measurable_pi_apply i).aemeasurable
      (f := fun x : ℝ => x) continuous_id.aestronglyMeasurable
    rw [(measurePreserving_type uniformTrade i).map_eq] at h1
    rw [← h1]
    change ∫ x, x ∂uniform01.measure = _
    rw [MWG.MechanismDesign.uniform01_integral]
    simp
  constructor
  · have h := (TradeMechanism.seller_utility hA (uniformTrade 0).lo (lo_mem (uniformTrade 0))).2
    rw [TradeMechanism.US, add_comm, mul_comm, ← h, ← hE 1]
    refine integral_congr_ae ?_
    filter_upwards [ae_isProfile uniformTrade] with y hy
    obtain ⟨h1, h2⟩ := (isProfile_uniformTrade.1 hy).2
    simp only [tradePivot, uniformTrade_lo, uniformTrade_hi, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [efficientTrade_of_le (θ := ![0, y 1]) (by simpa using h1)]
    rcases h2.eq_or_lt with h3 | h3
    · rw [h3]; ring
    · rw [efficientTrade_of_lt (θ := ![1, y 1]) (by simpa using h3)]; ring
  · have h := (TradeMechanism.buyer_utility hA (uniformTrade 1).hi (hi_mem (uniformTrade 1))).2
    rw [TradeMechanism.UB, mul_comm, ← h]
    have h4 : ∫ y : Fin 2 → ℝ, (1 - y 0) ∂prior uniformTrade = 1 / 2 := by
      rw [integral_sub (integrable_const _) (integrable_type uniformTrade 0), hE]
      simp
      norm_num
    rw [← h4]
    refine integral_congr_ae ?_
    filter_upwards [ae_isProfile uniformTrade] with y hy
    obtain ⟨h1, h2⟩ := (isProfile_uniformTrade.1 hy).1
    simp only [tradePivot, uniformTrade_lo, uniformTrade_hi, Matrix.cons_val_zero]
    rw [efficientTrade_of_le (θ := ![y 0, 1]) (by simpa using h2)]
    rcases h1.eq_or_lt with h3 | h3
    · rw [← h3]; ring
    · rw [efficientTrade_of_lt (θ := ![y 0, 0]) (by simpa using h3)]; ring

end Borgers.BayesianExamples
