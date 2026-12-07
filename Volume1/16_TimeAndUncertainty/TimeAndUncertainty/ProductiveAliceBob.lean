/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.FinancedEquity

/-!
# Productive Alice–Bob equilibria with no shareholder levies

Kreps I, footnotes 11–12 on pp. 428, 430 and Problem 16.16, p. 436.
The requested endowments are (10.5,18,0) and (10.5,0,18). Unit investment
produces two in each terminal state; the alternative plan discards 0.01 only
in state one. The firm borrows its unit input and pays debt before dividends.

The unlevered calculations are intermediate certificates. FinancedEquity
transports all budgets, feasible alternatives and global utility maximization
to the actual financed equilibria. Savings clear including the firm's debt;
equity has supply one with initial half ownership. Exact rational prices and
portfolios are used throughout. Both equity prices and every net dividend are
strictly positive. These are equilibria conditional on the firm's announced plan,
as in the source; disposal is not claimed to maximize profit.
-/

namespace Kreps.TimeAndUncertainty

/-- The exact Problem 16.16 endowments: Alice (10.5,18,0), Bob (10.5,0,18). -/
noncomputable def productiveEndowment : Fin 2 → Fin 3 → ℝ :=
  ![![21 / 2, 18, 0], ![21 / 2, 0, 18]]

/-- Equivalent unlevered endowments after each initial half-owner contributes half of the unit
investment. -/
noncomputable def productiveAdjusted : Fin 2 → Fin 3 → ℝ :=
  fun h => capitalAdjustedEndowment (productiveEndowment h) 1

/-- The adjusted date-zero endowment is exactly ten for both consumers. -/
theorem productiveAdjusted_formula : productiveAdjusted = ![![10, 18, 0], ![10, 0, 18]] := by
  funext h n
  fin_cases h <;> fin_cases n <;>
    norm_num [productiveAdjusted, productiveEndowment, capitalAdjustedEndowment]

/-- Without disposal the two consumers consume (10,19,1) and (10,1,19). -/
noncomputable def productiveBaselineConsumption : Fin 2 → Fin 3 → ℝ :=
  ![![10, 19, 1], ![10, 1, 19]]

/-- Full consumer optimality and clearing in the equivalent unlevered no-disposal market. -/
theorem productive_baseline_exchange :
    EquityExchangeEquilibrium productiveAdjusted (fun _ => 2) (121 / 40) (121 / 20)
      productiveBaselineConsumption 0 (fun _ => 1 / 2) := by
  have he : ∀ h, equityConsumption (productiveAdjusted h) (fun _ => 2)
      (121 / 40) (121 / 20) 0 (1 / 2) = productiveBaselineConsumption h := by
    rw [productiveAdjusted_formula]
    intro h
    funext n
    fin_cases h <;> fin_cases n <;> norm_num [equityConsumption, productiveBaselineConsumption]
  have hx : ∀ h n, 0 ≤ productiveBaselineConsumption h n := by
    intro h n
    fin_cases h <;> fin_cases n <;> norm_num [productiveBaselineConsumption]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact ⟨hx h, (he h).symm.le⟩
  · intro h z a b hz
    rw [← he h]
    apply equityConsumption_optimal _ _ _ _ _ _ ?_ ?_ ?_ z a b hz
    · rw [he]
      exact hx h
    · rw [he]
      fin_cases h <;> norm_num [shiftedLogGradient, aliceBobWeights, productiveBaselineConsumption]
    · rw [he]
      fin_cases h <;> norm_num [shiftedLogGradient, aliceBobWeights, productiveBaselineConsumption]
  · rw [productiveAdjusted_formula]
    intro n
    fin_cases n <;> norm_num [Fin.sum_univ_two, productiveBaselineConsumption]
  · simp
  · norm_num [Fin.sum_univ_two]

/-- The literal no-disposal equilibrium with debt-financed investment, equity price 101/20 and
positive firm dividends. -/
theorem productive_baseline_equilibrium :
    FinancedEquityEquilibrium productiveEndowment (fun _ => 2) 1 (121 / 40) (101 / 20)
      productiveBaselineConsumption (fun _ => 20 / 121) (fun _ => 1 / 2) := by
  convert financedEquityEquilibrium_of_exchange productiveEndowment (fun _ => 2)
    1 (121 / 40) (121 / 20) productiveBaselineConsumption 0 (fun _ => 1 / 2)
    (by norm_num) productive_baseline_exchange using 1 <;> norm_num

/-- The firm discards 0.01 of its first-state output, leaving gross outputs (1.99,2). -/
noncomputable def productiveDestructionDividend : Fin 2 → ℝ := ![199 / 100, 2]

/-- Exact unlevered savings positions, before transporting the investment financing. -/
noncomputable def productiveDestructionSavings : Fin 2 → ℝ :=
  ![-57908451 / 16126, 57908451 / 16126]

/-- Exact equity positions; they sum to one and include a large short position for Bob. -/
noncomputable def productiveDestructionEquity : Fin 2 → ℝ :=
  ![116139455 / 64504, -116074951 / 64504]

/-- Exact consumption supported by the destructive plan, computed from portfolios and budgets. -/
noncomputable def productiveDestructionConsumption (h : Fin 2) : Fin 3 → ℝ :=
  equityConsumption (productiveAdjusted h) productiveDestructionDividend
    (4399 / 4398) (4388 / 2199) (productiveDestructionSavings h) (productiveDestructionEquity h)

/-- All six consumption coordinates are exact rational numbers. -/
theorem productiveDestructionConsumption_formula : productiveDestructionConsumption =
    ![![29323 / 2932, 17593 / 1760, 29323 / 2932],
      ![29317 / 2932, 87947 / 8800, 29317 / 2932]] := by
  funext h n
  fin_cases h <;> fin_cases n <;>
    norm_num [productiveDestructionConsumption, equityConsumption, productiveAdjusted_formula,
      productiveDestructionDividend, productiveDestructionSavings, productiveDestructionEquity]

/-- The unlevered destructive equilibrium, including global optimality over all feasible
portfolios. -/
theorem productive_destruction_exchange :
    EquityExchangeEquilibrium productiveAdjusted productiveDestructionDividend
      (4399 / 4398) (4388 / 2199) productiveDestructionConsumption
        productiveDestructionSavings productiveDestructionEquity := by
  have hx : ∀ h n, 0 ≤ productiveDestructionConsumption h n := by
    rw [productiveDestructionConsumption_formula]
    intro h n
    fin_cases h <;> fin_cases n <;> norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact ⟨hx h, le_rfl⟩
  · intro h z a b hz
    apply equityConsumption_optimal _ _ _ _ _ _ (hx h) ?_ ?_ z a b hz
    · fin_cases h <;>
        norm_num [shiftedLogGradient, aliceBobWeights, equityConsumption,
          productiveAdjusted_formula, productiveDestructionDividend,
          productiveDestructionSavings, productiveDestructionEquity]
    · fin_cases h <;>
        norm_num [shiftedLogGradient, aliceBobWeights, equityConsumption,
          productiveAdjusted_formula, productiveDestructionDividend,
          productiveDestructionSavings, productiveDestructionEquity]
  · rw [productiveDestructionConsumption_formula, productiveAdjusted_formula]
    intro n
    fin_cases n <;> norm_num [Fin.sum_univ_two, productiveDestructionDividend]
  · norm_num [Fin.sum_univ_two, productiveDestructionSavings]
  · norm_num [Fin.sum_univ_two, productiveDestructionEquity]

/-- Actual household savings after the firm borrows to fund its investment. -/
noncomputable def productiveFinancedSavings : Fin 2 → ℝ :=
  fun h => productiveDestructionSavings h + productiveDestructionEquity h * (4398 / 4399)

/-- The literal destructive equilibrium with positive equity price 2189/2199 and no shareholder
levy. -/
theorem productive_destruction_equilibrium :
    FinancedEquityEquilibrium productiveEndowment productiveDestructionDividend
      1 (4399 / 4398) (2189 / 2199) productiveDestructionConsumption
        productiveFinancedSavings productiveDestructionEquity := by
  convert financedEquityEquilibrium_of_exchange productiveEndowment productiveDestructionDividend
    1 (4399 / 4398) (4388 / 2199) productiveDestructionConsumption productiveDestructionSavings
    productiveDestructionEquity (by norm_num) productive_destruction_exchange using 1 <;>
    norm_num [productiveFinancedSavings]
  rfl

/-- Both equilibria have strictly positive equity prices and strictly positive net dividends in
each state. -/
theorem productive_positive_equity_dividends :
    (0 : ℝ) < 101 / 20 ∧ (0 : ℝ) < 2189 / 2199 ∧
      (∀ j, 0 < financedDividend (fun _ => 2) 1 (121 / 40) j) ∧
      (∀ j, 0 < financedDividend productiveDestructionDividend 1 (4399 / 4398) j) := by
  norm_num [financedDividend, productiveDestructionDividend, Fin.forall_fin_two]

end Kreps.TimeAndUncertainty
