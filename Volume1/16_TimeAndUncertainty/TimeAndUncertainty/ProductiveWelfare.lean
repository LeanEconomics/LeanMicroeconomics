/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.ProductiveAliceBob
import TimeAndUncertainty.AliceBobWelfare
import TimeAndUncertainty.GeneralEquilibrium.Basic

/-!
# Welfare, production and later incentives without levies

Kreps I, Problem 16.16, p. 436, rewriting the example on pp. 427–430.
Both initial owners strictly prefer disposal despite lower equity value. The
literal productive technology and full private-ownership economy use the existing
Chapter 14 definitions; the complete-market benchmark is proved a Walrasian
equilibrium. Exact log tangent inequalities bound both utility gaps by 0.001.

The firm clears its books without initial or terminal shareholder levies. Bob's
short equity still carries ordinary delivery obligations. At fixed portfolios,
Alice prefers cancelling disposal and Bob then cannot fulfill his promises;
this counterfactual is not asserted to be another feasible equilibrium.
The general firms meta-proposition and Problem 16.15 remain separate obligations.
-/

namespace Kreps.TimeAndUncertainty

/-- The no-disposal equilibrium gives both consumers log(11)+log(40)/2. -/
theorem productive_baseline_utility (h : Fin 2) :
    aliceBobUtility (productiveBaselineConsumption h) = Real.log 11 + Real.log 40 / 2 := by
  rw [aliceBobUtility_formula]
  have hl : Real.log 40 = Real.log 20 + Real.log 2 := by
    rw [← Real.log_mul (by norm_num : (20 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  fin_cases h <;> norm_num [productiveBaselineConsumption] <;> linarith

/-- Nine units at every contingency already improve strictly on the no-disposal outcome. -/
theorem productive_nine_improves (h : Fin 2) :
    aliceBobUtility (productiveBaselineConsumption h) < aliceBobUtility (fun _ => 9) := by
  have hl := Real.log_lt_log (by norm_num : (0 : ℝ) < 11 ^ 2 * 40)
    (by norm_num : (11 : ℝ) ^ 2 * 40 < 10 ^ 4)
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at hl
  rw [productive_baseline_utility, aliceBobUtility_formula]
  norm_num at hl ⊢
  linarith

/-- Every destructive-equilibrium consumption coordinate exceeds nine. -/
theorem productive_destruction_above_nine : ∀ h n, 9 < productiveDestructionConsumption h n := by
  rw [productiveDestructionConsumption_formula]
  intro h n
  fin_cases h <;> fin_cases n <;> norm_num

/-- Both initial shareholders strictly prefer the destructive-plan equilibrium. -/
theorem productive_destruction_unanimous (h : Fin 2) :
    aliceBobUtility (productiveBaselineConsumption h) <
      aliceBobUtility (productiveDestructionConsumption h) := by
  apply (productive_nine_improves h).trans
  exact shiftedLogUtility_strict aliceBobWeights_positive (by norm_num : (0 : ℝ) < 1)
    (x := fun _ => 9) (y := productiveDestructionConsumption h)
    (fun _ => by norm_num) (fun n => (productive_destruction_above_nine h n).le)
    (productive_destruction_above_nine h 0)

/-- Both initial owners prefer the outcome with a strictly lower, still positive, equity price. -/
theorem productive_lower_equity_preferred :
    (2189 : ℝ) / 2199 < 101 / 20 ∧ ∀ h,
      aliceBobUtility (productiveBaselineConsumption h) <
        aliceBobUtility (productiveDestructionConsumption h) :=
  ⟨by norm_num, productive_destruction_unanimous⟩

/-- After trade Alice strictly prefers cancellation of disposal at fixed prices, debt and
portfolios. -/
theorem productive_alice_cancellation :
    aliceBobUtility (productiveDestructionConsumption 0) <
      aliceBobUtility (equityConsumption (productiveEndowment 0)
        (financedDividend (fun _ => 2) 1 (4399 / 4398)) (4399 / 4398) (2189 / 2199)
        (productiveFinancedSavings 0) (productiveDestructionEquity 0)) := by
  apply shiftedLogUtility_strict aliceBobWeights_positive (by norm_num : (0 : ℝ) < 1) (j := 1)
  · intro n
    exact (by norm_num : (0 : ℝ) ≤ 9).trans (productive_destruction_above_nine 0 n).le
  · intro n
    rw [productiveDestructionConsumption_formula]
    fin_cases n <;>
      norm_num [equityConsumption, productiveEndowment, financedDividend,
        productiveFinancedSavings, productiveDestructionSavings, productiveDestructionEquity]
  · rw [productiveDestructionConsumption_formula]
    norm_num [equityConsumption, productiveEndowment, financedDividend,
      productiveFinancedSavings, productiveDestructionSavings, productiveDestructionEquity]

/-- At unchanged portfolios cancelling disposal leaves Bob unable to deliver his first-state
promises. -/
theorem productive_bob_cancellation_infeasible :
    equityConsumption (productiveEndowment 1) (financedDividend (fun _ => 2) 1 (4399 / 4398))
      (4399 / 4398) (2189 / 2199) (productiveFinancedSavings 1)
        (productiveDestructionEquity 1) 1 < 0 := by
  norm_num [equityConsumption, productiveEndowment, financedDividend,
    productiveFinancedSavings, productiveDestructionSavings, productiveDestructionEquity]

/-- The footnote's technology: invest at most one at date zero, obtain twice the investment in
each state, with free disposal. -/
def productiveTechnology : Set (Fin 3 → ℝ) :=
  {z | ∃ k : ℝ, 0 ≤ k ∧ k ≤ 1 ∧ z 0 ≤ -k ∧ z 1 ≤ 2 * k ∧ z 2 ≤ 2 * k}

/-- Both full-output and proposed destructive production plans belong to the literal technology. -/
theorem productive_plans_feasible :
    (![-1, 2, 2] : Fin 3 → ℝ) ∈ productiveTechnology ∧
      (![-1, 199 / 100, 2] : Fin 3 → ℝ) ∈ productiveTechnology := by
  constructor
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩

/-- At nonnegative prices with a nonnegative investment return, unit investment without disposal
maximizes profit globally. -/
theorem productive_profit_maximum (p : Fin 3 → ℝ) (hp : ∀ n, 0 ≤ p n)
    (hret : p 0 ≤ 2 * p 1 + 2 * p 2) {z : Fin 3 → ℝ} (hz : z ∈ productiveTechnology) :
    p ⬝ᵥ z ≤ p ⬝ᵥ ![-1, 2, 2] := by
  obtain ⟨k, _, hk, h0, h1, h2⟩ := hz
  have h0' := mul_le_mul_of_nonneg_left h0 (hp 0)
  have h1' := mul_le_mul_of_nonneg_left h1 (hp 1)
  have h2' := mul_le_mul_of_nonneg_left h2 (hp 2)
  have hb := mul_le_mul_of_nonneg_right hk (show 0 ≤ -p 0 + 2 * p 1 + 2 * p 2 by linarith)
  simp [dotProduct, Fin.sum_univ_succ]
  nlinarith

/-- Positive first-state prices make the destructive plan strictly worse for discounted profit. -/
theorem productive_disposal_profit_loss (p : Fin 3 → ℝ) (hp : 0 < p 1) :
    p ⬝ᵥ (![-1, 199 / 100, 2] : Fin 3 → ℝ) < p ⬝ᵥ ![-1, 2, 2] := by
  simp [dotProduct, Fin.sum_univ_succ]
  linarith

/-- The full Chapter 14 private-ownership economy with literal endowments, half shares, log
utilities and productive technology. -/
noncomputable def productiveEconomy : GeneralEquilibrium.Economy (Fin 2) Unit 3 where
  consumption := fun _ => {x | ∀ n, 0 ≤ x n}
  utility := fun _ => aliceBobUtility
  endowment := productiveEndowment
  endowment_mem := by
    intro h n
    fin_cases h <;> fin_cases n <;> norm_num [productiveEndowment]
  production := fun _ => productiveTechnology
  production_nonempty := fun _ => ⟨_, productive_plans_feasible.1⟩
  share := fun _ _ => 1 / 2
  share_nonneg := by intros; norm_num
  share_sum := by intro f; norm_num [Fin.sum_univ_two]

/-- The all-markets-at-once benchmark is an actual Walrasian equilibrium: consumption ten each
and production (−1,2,2). -/
theorem productive_complete_equilibrium :
    GeneralEquilibrium.WalrasianEquilibrium productiveEconomy ![1, 1 / 2, 1 / 2]
      (fun _ _ => 10) (fun _ => ![-1, 2, 2]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h n
    norm_num
  · intro h
    fin_cases h <;> norm_num [GeneralEquilibrium.wealth, productiveEconomy,
      productiveEndowment, dotProduct, Fin.sum_univ_succ]
  · intro h y hy hb
    change (∀ n, 0 ≤ y n) at hy
    change aliceBobUtility y ≤ aliceBobUtility (fun _ => 10)
    apply shiftedLogUtility_optimal (fun n => (aliceBobWeights_positive n).le)
      (fun n => by linarith [hy n]) (fun _ => by norm_num)
    fin_cases h <;>
      norm_num [GeneralEquilibrium.wealth, productiveEconomy, productiveEndowment,
        dotProduct, Fin.sum_univ_succ] at hb <;>
      norm_num [shiftedLogGradient, aliceBobWeights, dotProduct, Fin.sum_univ_succ] <;> linarith
  · intro f
    exact productive_plans_feasible.1
  · intro f z hz
    apply productive_profit_maximum _ ?_ (by norm_num) hz
    intro n
    fin_cases n <;> norm_num
  · intro n
    fin_cases n <;> norm_num [productiveEconomy, productiveEndowment, Fin.sum_univ_two]

/-- Every destructive consumption coordinate is within one hundredth of the complete-market
benchmark. -/
theorem productive_consumption_close : ∀ h n,
    |productiveDestructionConsumption h n - 10| < 1 / 100 := by
  rw [productiveDestructionConsumption_formula]
  intro h n
  fin_cases h <;> fin_cases n <;> norm_num

/-- Alice has slightly higher utility than Bob in the destructive equilibrium. -/
theorem productive_alice_ahead :
    aliceBobUtility (productiveDestructionConsumption 1) <
      aliceBobUtility (productiveDestructionConsumption 0) := by
  apply shiftedLogUtility_strict aliceBobWeights_positive (by norm_num : (0 : ℝ) < 1) (j := 0)
  · intro n
    exact (by norm_num : (0 : ℝ) ≤ 9).trans (productive_destruction_above_nine 1 n).le
  · rw [productiveDestructionConsumption_formula]
    intro n
    fin_cases n <;> norm_num
  · rw [productiveDestructionConsumption_formula]
    norm_num

/-- Identical no-disposal dividends cannot equalize either consumer's terminal consumption. -/
theorem productive_baseline_cannot_equalize (h : Fin 2) (a b : ℝ) :
    equityConsumption (productiveEndowment h) (financedDividend (fun _ => 2) 1 (121 / 40))
      (121 / 40) (101 / 20) a b 1 ≠
        equityConsumption (productiveEndowment h) (financedDividend (fun _ => 2) 1 (121 / 40))
          (121 / 40) (101 / 20) a b 2 := by
  fin_cases h <;> norm_num [equityConsumption, productiveEndowment, financedDividend]

/-- Distinct positive net dividends replicate every terminal transfer with savings and equity. -/
theorem productive_destructive_spanning : ∀ v : Fin 2 → ℝ, ∃ a b : ℝ, ∀ j,
    a + b * financedDividend productiveDestructionDividend 1 (4399 / 4398) j = v j := by
  intro v
  apply terminal_equity_replication _ ?_ v
  norm_num [financedDividend, productiveDestructionDividend]

/-- Each consumer's utility loss from the complete-market benchmark is strictly between zero and
one thousandth, by exact tangent bounds. -/
theorem productive_complete_utility_gap (h : Fin 2) :
    0 < aliceBobUtility (fun _ => 10) - aliceBobUtility (productiveDestructionConsumption h) ∧
      aliceBobUtility (fun _ => 10) - aliceBobUtility (productiveDestructionConsumption h) <
        1 / 1000 := by
  have hx : ∀ n, 0 < productiveDestructionConsumption h n + 1 := by
    intro n
    linarith [productive_destruction_above_nine h n]
  have hβ : ∀ n, 0 ≤ aliceBobWeights n := fun n => (aliceBobWeights_positive n).le
  have h1 := shiftedLogUtility_tangent hβ hx
    (fun _ => by norm_num : ∀ _ : Fin 3, 0 < (10 : ℝ) + 1)
  have h2 := shiftedLogUtility_tangent hβ
    (fun _ => by norm_num : ∀ _ : Fin 3, 0 < (10 : ℝ) + 1) hx
  have hneg : shiftedLogGradient aliceBobWeights 1 (fun _ => 10) ⬝ᵥ
      (productiveDestructionConsumption h - (fun _ => 10)) < 0 := by
    rw [productiveDestructionConsumption_formula]
    fin_cases h <;> norm_num [shiftedLogGradient, aliceBobWeights, dotProduct, Fin.sum_univ_succ]
  have hsmall : shiftedLogGradient aliceBobWeights 1 (productiveDestructionConsumption h) ⬝ᵥ
      ((fun _ => 10) - productiveDestructionConsumption h) < 1 / 1000 := by
    rw [productiveDestructionConsumption_formula]
    fin_cases h <;> norm_num [shiftedLogGradient, aliceBobWeights, dotProduct, Fin.sum_univ_succ]
  change aliceBobUtility (productiveDestructionConsumption h) - aliceBobUtility (fun _ => 10) ≤
    _ at h1
  change aliceBobUtility (fun _ => 10) - aliceBobUtility (productiveDestructionConsumption h) ≤
    _ at h2
  exact ⟨by linarith, h2.trans_lt hsmall⟩

/-- Firm borrowing pays the unit input exactly; gross output repays debt and pays the residual
dividend in each state. -/
theorem productive_financing_accounts :
    (121 : ℝ) / 40 * (40 / 121) = 1 ∧
      (4399 : ℝ) / 4398 * (4398 / 4399) = 1 ∧
      (∀ j, (2 : ℝ) - 40 / 121 - financedDividend (fun _ => 2) 1 (121 / 40) j = 0) ∧
      (∀ j, productiveDestructionDividend j - 4398 / 4399 -
        financedDividend productiveDestructionDividend 1 (4399 / 4398) j = 0) := by
  norm_num [financedDividend]

/-- At either equilibrium's savings price, every compatible nonnegative state-price vector makes
unit investment without disposal profit-maximizing. -/
theorem productive_profit_price_systems (p : Fin 3 → ℝ) (hp : ∀ n, 0 ≤ p n)
    (h0 : p 0 = 1) (hq : p 1 + p 2 = 121 / 40 ∨ p 1 + p 2 = 4399 / 4398) :
    ∀ z ∈ productiveTechnology, p ⬝ᵥ z ≤ p ⬝ᵥ ![-1, 2, 2] := by
  intro z hz
  apply productive_profit_maximum p hp ?_ hz
  rcases hq with hq | hq <;> linarith

/-- Exact actual savings portfolios and strictly positive residual dividends for the destructive
plan. -/
theorem productive_financed_values :
    productiveFinancedSavings = ![-23098899123 / 12897868, 23111794059 / 12897868] ∧
      financedDividend productiveDestructionDividend 1 (4399 / 4398) =
        ![435601 / 439900, 4400 / 4399] := by
  constructor
  · funext h
    fin_cases h <;>
      norm_num [productiveFinancedSavings, productiveDestructionSavings,
        productiveDestructionEquity]
  · funext j
    fin_cases j <;> norm_num [financedDividend, productiveDestructionDividend]

/-- Problem 16.16 (p. 436): both fully financed equilibria have positive equity prices and
dividends, while both initial owners prefer disposal. -/
theorem problem_16_16 :
    FinancedEquityEquilibrium productiveEndowment (fun _ => 2) 1 (121 / 40) (101 / 20)
      productiveBaselineConsumption (fun _ => 20 / 121) (fun _ => 1 / 2) ∧
    FinancedEquityEquilibrium productiveEndowment productiveDestructionDividend
      1 (4399 / 4398) (2189 / 2199) productiveDestructionConsumption
        productiveFinancedSavings productiveDestructionEquity ∧
    (0 : ℝ) < 101 / 20 ∧ (0 : ℝ) < 2189 / 2199 ∧
    (∀ j, 0 < financedDividend (fun _ => 2) 1 (121 / 40) j) ∧
    (∀ j, 0 < financedDividend productiveDestructionDividend 1 (4399 / 4398) j) ∧
    ∀ h, aliceBobUtility (productiveBaselineConsumption h) <
      aliceBobUtility (productiveDestructionConsumption h) :=
  ⟨productive_baseline_equilibrium, productive_destruction_equilibrium,
    productive_positive_equity_dividends.1, productive_positive_equity_dividends.2.1,
    productive_positive_equity_dividends.2.2.1, productive_positive_equity_dividends.2.2.2,
    productive_destruction_unanimous⟩

end Kreps.TimeAndUncertainty
