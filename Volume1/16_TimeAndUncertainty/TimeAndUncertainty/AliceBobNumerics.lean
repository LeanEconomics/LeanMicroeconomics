/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.AliceBobWelfare
import TimeAndUncertainty.LogarithmBounds

/-!
# Certified numerical entries of Table 16.2

Kreps I, p. 429. Exact rational prices, portfolios and consumptions are compared
with the printed decimal entries. Utility enclosures use the rigorous logarithm
series remainder and exact finite rational arithmetic, after binary range reduction.
The decimal tolerance is stated explicitly rather than treating rounded values as exact.
-/

namespace Kreps.TimeAndUncertainty

/-- A rational enclosure of the logarithm used in the `eleven` table entry. -/
theorem tableLog_eleven :
    (23978952727 : ℝ) / 10 ^ 10 ≤ Real.log ((11 : ℝ) / 1) ∧
      Real.log ((11 : ℝ) / 1) ≤ (23978952728 : ℝ) / 10 ^ 10 := by
  have hy : (318453731118 : ℝ) / 10 ^ 12 ≤ Real.log ((11 : ℝ) / 8) ∧
      Real.log ((11 : ℝ) / 8) ≤ (318453731119 : ℝ) / 10 ^ 12 := by
    apply logarithm_series_bounds ((3 : ℝ) / 19) ((11 : ℝ) / 8) _ _ 9 <;>
      norm_num [Finset.sum_range_succ]
  have he := log_binary_reduction ((11 : ℝ) / 8) (by norm_num) 3
  norm_num at he
  have htwo := log_two_rational_bounds
  constructor <;> linarith [hy.1, hy.2, htwo.1, htwo.2]

/-- A rational enclosure of the logarithm used in the `twentyOne` table entry. -/
theorem tableLog_twentyOne :
    (30445224377 : ℝ) / 10 ^ 10 ≤ Real.log ((21 : ℝ) / 1) ∧
      Real.log ((21 : ℝ) / 1) ≤ (30445224378 : ℝ) / 10 ^ 10 := by
  have hy : (271933715483 : ℝ) / 10 ^ 12 ≤ Real.log ((21 : ℝ) / 16) ∧
      Real.log ((21 : ℝ) / 16) ≤ (271933715484 : ℝ) / 10 ^ 12 := by
    apply logarithm_series_bounds ((5 : ℝ) / 37) ((21 : ℝ) / 16) _ _ 9 <;>
      norm_num [Finset.sum_range_succ]
  have he := log_binary_reduction ((21 : ℝ) / 16) (by norm_num) 4
  norm_num at he
  have htwo := log_two_rational_bounds
  constructor <;> linarith [hy.1, hy.2, htwo.1, htwo.2]

/-- A rational enclosure of the logarithm used in the `aliceRoot` table entry. -/
theorem tableLog_aliceRoot :
    (23979986202 : ℝ) / 10 ^ 10 ≤ Real.log ((48383 : ℝ) / 4398) ∧
      Real.log ((48383 : ℝ) / 4398) ≤ (23979986203 : ℝ) / 10 ^ 10 := by
  have hy : (318557078541 : ℝ) / 10 ^ 12 ≤ Real.log ((48383 : ℝ) / 35184) ∧
      Real.log ((48383 : ℝ) / 35184) ≤ (318557078542 : ℝ) / 10 ^ 12 := by
    apply logarithm_series_bounds ((13199 : ℝ) / 83567) ((48383 : ℝ) / 35184) _ _ 9 <;>
      norm_num [Finset.sum_range_succ]
  have he := log_binary_reduction ((48383 : ℝ) / 35184) (by norm_num) 3
  norm_num at he
  have htwo := log_two_rational_bounds
  constructor <;> linarith [hy.1, hy.2, htwo.1, htwo.2]

/-- A rational enclosure of the logarithm used in the `aliceState` table entry. -/
theorem tableLog_aliceState :
    (23975439714 : ℝ) / 10 ^ 10 ≤ Real.log ((48383 : ℝ) / 4400) ∧
      Real.log ((48383 : ℝ) / 4400) ≤ (23975439715 : ℝ) / 10 ^ 10 := by
  have hy : (318102429750 : ℝ) / 10 ^ 12 ≤ Real.log ((48383 : ℝ) / 35200) ∧
      Real.log ((48383 : ℝ) / 35200) ≤ (318102429751 : ℝ) / 10 ^ 12 := by
    apply logarithm_series_bounds ((13183 : ℝ) / 83583) ((48383 : ℝ) / 35200) _ _ 9 <;>
      norm_num [Finset.sum_range_succ]
  have he := log_binary_reduction ((48383 : ℝ) / 35200) (by norm_num) 3
  norm_num at he
  have htwo := log_two_rational_bounds
  constructor <;> linarith [hy.1, hy.2, htwo.1, htwo.2]

/-- A rational enclosure of the logarithm used in the `bobRoot` table entry. -/
theorem tableLog_bobRoot :
    (23977919146 : ℝ) / 10 ^ 10 ≤ Real.log ((48373 : ℝ) / 4398) ∧
      Real.log ((48373 : ℝ) / 4398) ≤ (23977919147 : ℝ) / 10 ^ 10 := by
  have hy : (318350373013 : ℝ) / 10 ^ 12 ≤ Real.log ((48373 : ℝ) / 35184) ∧
      Real.log ((48373 : ℝ) / 35184) ≤ (318350373014 : ℝ) / 10 ^ 12 := by
    apply logarithm_series_bounds ((13189 : ℝ) / 83557) ((48373 : ℝ) / 35184) _ _ 9 <;>
      norm_num [Finset.sum_range_succ]
  have he := log_binary_reduction ((48373 : ℝ) / 35184) (by norm_num) 3
  norm_num at he
  have htwo := log_two_rational_bounds
  constructor <;> linarith [hy.1, hy.2, htwo.1, htwo.2]

/-- A rational enclosure of the logarithm used in the `bobState` table entry. -/
theorem tableLog_bobState :
    (23973372658 : ℝ) / 10 ^ 10 ≤ Real.log ((48373 : ℝ) / 4400) ∧
      Real.log ((48373 : ℝ) / 4400) ≤ (23973372660 : ℝ) / 10 ^ 10 := by
  have hy : (317895724221 : ℝ) / 10 ^ 12 ≤ Real.log ((48373 : ℝ) / 35200) ∧
      Real.log ((48373 : ℝ) / 35200) ≤ (317895724222 : ℝ) / 10 ^ 12 := by
    apply logarithm_series_bounds ((13173 : ℝ) / 83573) ((48373 : ℝ) / 35200) _ _ 9 <;>
      norm_num [Finset.sum_range_succ]
  have he := log_binary_reduction ((48373 : ℝ) / 35200) (by norm_num) 3
  norm_num at he
  have htwo := log_two_rational_bounds
  constructor <;> linarith [hy.1, hy.2, htwo.1, htwo.2]

/-- The printed no-trade utility is accurate within one hundred-millionth. -/
theorem table_noTrade_utility : ∀ h,
    |aliceBobUtility (aliceBobEndowment h) - 3.92015649| ≤ 1 / 10 ^ 8 := by
  intro h
  rw [aliceBob_noTradeUtility]
  have h1 := tableLog_eleven
  have h2 := tableLog_twentyOne
  norm_num at h1 h2
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The printed complete-market utility is accurate within one hundred-millionth. -/
theorem table_complete_utility :
    |aliceBobUtility (fun _ => 10) - 4.79579055| ≤ 1 / 10 ^ 8 := by
  rw [aliceBob_completeUtility]
  have h := tableLog_eleven
  norm_num at h
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

/-- Alice's printed destructive-equilibrium utility is accurate within one hundred-millionth. -/
theorem table_alice_utility :
    |aliceBobUtility (destructionConsumption 0) - 4.79576992| ≤ 1 / 10 ^ 8 := by
  rw [aliceBobUtility_formula, destructionConsumption_formula]
  norm_num
  have h1 := tableLog_aliceRoot
  have h2 := tableLog_aliceState
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Bob's printed destructive-equilibrium utility is accurate within one hundred-millionth. -/
theorem table_bob_utility :
    |aliceBobUtility (destructionConsumption 1) - 4.7953565| ≤ 1 / 10 ^ 8 := by
  rw [aliceBobUtility_formula, destructionConsumption_formula]
  norm_num
  have h1 := tableLog_bobRoot
  have h2 := tableLog_bobState
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- All six prices/portfolios printed in the table have the stated uniform decimal accuracy. -/
theorem table_security_numbers :
    |destructionSavingsPrice - 1.000227376| ≤ 1 / 10 ^ 8 ∧
    |destructionEquityPrice - (-0.005002274)| ≤ 1 / 10 ^ 8 ∧
    |destructionSavings 0 - 10.00113688| ≤ 1 / 10 ^ 8 ∧
    |destructionSavings 1 - (-10.00113688)| ≤ 1 / 10 ^ 8 ∧
    |destructionEquity 0 - 2000.500052| ≤ 1 / 10 ^ 6 ∧
    |destructionEquity 1 - (-1999.500052)| ≤ 1 / 10 ^ 6 := by
  norm_num [destructionSavingsPrice, destructionEquityPrice, destructionSavings, destructionEquity]

/-- All six printed consumption quantities agree with the exact equilibrium within `10⁻⁸`. -/
theorem table_consumption_numbers :
    ∀ h n, |destructionConsumption h n -
      (![![10.00113688, 9.99613636, 10.00113688],
         ![9.998863121, 9.99386364, 9.998863121]] : Fin 2 → Fin 3 → ℝ) h n| ≤ 1 / 10 ^ 8 := by
  rw [destructionConsumption_formula]
  intro h n
  fin_cases h <;> fin_cases n <;> norm_num

/-- The shutdown savings price printed on p. 428 has the stated decimal accuracy. -/
theorem shutdown_price_approximation : |(121 : ℝ) / 21 - 5.76190476| ≤ 1 / 10 ^ 8 := by
  norm_num

/-- The destructive outcome falls less than one thousandth below the complete-market utility. -/
theorem destruction_complete_utility_gap (h : Fin 2) :
    0 < aliceBobUtility (fun _ => 10) - aliceBobUtility (destructionConsumption h) ∧
      aliceBobUtility (fun _ => 10) - aliceBobUtility (destructionConsumption h) < 1 / 1000 := by
  have hc := table_complete_utility
  have ha := table_alice_utility
  have hb := table_bob_utility
  rw [abs_le] at hc ha hb
  fin_cases h <;> norm_num at * <;>
    constructor <;> linarith [hc.1, hc.2, ha.1, ha.2, hb.1, hb.2]

/-- Alice's destruction-equilibrium utility is slightly larger than Bob's, as stated on p. 430. -/
theorem destruction_alice_ahead :
    aliceBobUtility (destructionConsumption 1) < aliceBobUtility (destructionConsumption 0) := by
  have ha := table_alice_utility
  have hb := table_bob_utility
  rw [abs_le] at ha hb
  linarith [ha.1, hb.2]

end Kreps.TimeAndUncertainty
