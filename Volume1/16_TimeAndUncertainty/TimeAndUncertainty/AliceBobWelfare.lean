/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.AliceBob

/-!
# Welfare and shareholder incentives in the Alice–Bob example

Kreps I, pp. 428–430. Both original shareholders strictly prefer the destructive
plan's equilibrium to shutdown, despite negative equity value. After trade, Alice
prefers cancellation of the levy at her fixed position. Bob's resulting negative
state-one resources are checked, so this is not misrepresented as a second feasible
equilibrium without breach.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

/-- The shutdown/no-trade utility is the same for Alice and Bob. -/
theorem aliceBob_noTradeUtility (h : Fin 2) :
    aliceBobUtility (aliceBobEndowment h) = Real.log 11 + Real.log 21 / 2 := by
  rw [aliceBobUtility_formula]
  fin_cases h <;> norm_num [aliceBobEndowment]

/-- The complete-market consumption bundle gives exactly twice the logarithm of eleven. -/
theorem aliceBob_completeUtility : aliceBobUtility (fun _ => 10) = 2 * Real.log 11 := by
  rw [aliceBobUtility_formula]
  norm_num
  ring

/-- Nine in all three contingencies already improves strictly on the no-trade outcome. -/
theorem aliceBob_nine_improves (h : Fin 2) :
    aliceBobUtility (aliceBobEndowment h) < aliceBobUtility (fun _ => 9) := by
  have hl := Real.log_lt_log (by norm_num : (0 : ℝ) < 11 ^ 2 * 21)
    (by norm_num : (11 : ℝ) ^ 2 * 21 < 10 ^ 4)
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at hl
  rw [aliceBob_noTradeUtility, aliceBobUtility_formula]
  norm_num at hl ⊢
  linarith

/-- Both original shareholders strictly prefer the destructive-plan equilibrium to shutdown. -/
theorem aliceBob_destruction_unanimous (h : Fin 2) :
    aliceBobUtility (aliceBobEndowment h) < aliceBobUtility (destructionConsumption h) := by
  have hx := destructionConsumption_above_nine h
  have hu := shiftedLogUtility_strict aliceBobWeights_positive (by norm_num : (0 : ℝ) < 1)
    (x := fun _ : Fin 3 => (9 : ℝ)) (y := destructionConsumption h)
    (fun _ => by norm_num) (fun n => (hx n).le) (hx 0)
  exact (aliceBob_nine_improves h).trans hu

/-- At fixed post-trade holdings, cancelling the levy gives Alice strictly more in state one. -/
theorem alice_postTrade_cancellation :
    aliceBobUtility (destructionConsumption 0) <
      aliceBobUtility (equityConsumption (aliceBobEndowment 0) 0
        destructionSavingsPrice destructionEquityPrice (destructionSavings 0)
          (destructionEquity 0)) := by
  apply shiftedLogUtility_strict aliceBobWeights_positive (by norm_num : (0 : ℝ) < 1)
    (j := 1)
  · intro n
    exact (destructionConsumption_above_nine 0 n).le.trans' (by norm_num)
  · intro n
    fin_cases n <;>
      norm_num [destructionConsumption, equityConsumption, aliceBobEndowment, destructionDividend,
        destructionSavingsPrice, destructionEquityPrice, destructionSavings, destructionEquity]
  · norm_num [destructionConsumption, equityConsumption, aliceBobEndowment, destructionDividend,
      destructionSavingsPrice, destructionEquityPrice, destructionSavings, destructionEquity]

/-- Cancelling the levy at unchanged portfolios leaves Bob unable to deliver his state-one debt. -/
theorem bob_postTrade_cancellation_infeasible :
    equityConsumption (aliceBobEndowment 1) 0 destructionSavingsPrice destructionEquityPrice
      (destructionSavings 1) (destructionEquity 1) 1 < 0 := by
  norm_num [equityConsumption, aliceBobEndowment, destructionSavings]

/-- Negative equity value is nevertheless strictly preferred ex ante by both original owners. -/
theorem aliceBob_negative_value_preferred :
    destructionEquityPrice < 0 ∧
      ∀ h, aliceBobUtility (aliceBobEndowment h) < aliceBobUtility (destructionConsumption h) :=
  ⟨destruction_price_signs.1, aliceBob_destruction_unanimous⟩

/-- The all-markets-at-once benchmark has prices `(1,1/2,1/2)` and consumption ten each. -/
theorem aliceBob_complete_equilibrium :
    WalrasianExchange (fun _ : Fin 2 => fun x : Fin 3 → Unit → ℝ =>
      aliceBobUtility (fun n => x n ())) (fun h n _ => aliceBobEndowment h n)
      (fun n _ => (![1, 1 / 2, 1 / 2] : Fin 3 → ℝ) n) (fun _ _ _ => 10) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n _
    fin_cases n <;> norm_num
  · intro _ _ _
    norm_num
  · intro h
    fin_cases h <;> norm_num [contingentValue, dotProduct, Fin.sum_univ_succ, aliceBobEndowment]
  · intro h z hz hb
    apply shiftedLogUtility_optimal (fun n => (aliceBobWeights_positive n).le)
      (fun n => by linarith [hz n ()]) (fun _ => by norm_num)
    fin_cases h <;>
      norm_num [contingentValue, dotProduct, Fin.sum_univ_succ, aliceBobEndowment] at hb <;>
      norm_num [shiftedLogGradient, aliceBobWeights, dotProduct, Fin.sum_univ_succ] <;> linarith
  · intro n _
    fin_cases n <;> norm_num [Fin.sum_univ_succ, aliceBobEndowment]

end Kreps.TimeAndUncertainty
