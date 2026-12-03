/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.FirmFinancing
import TimeAndUncertainty.InitialEquity
import TimeAndUncertainty.MartingaleExamples

/-!
# Two exact financing and equity plans for one productive firm

Kreps I, pp. 426–427 and Problem 16.15, p. 436. A concrete witness uses the
already verified two-state bond/Arrow market with state prices (1,1/2,1/2).
The operating cash flow is (-1,2,2). Borrowing one bond produces dividends
(0,1,1); borrowing two bonds and buying two Arrow claims instead produces
(0,2,0). Both plans are legitimate and clear all firm books, have nonnegative
dividends and present value one. Both corresponding equities have fair initial
quote one, and adjoining either preserves the original market's completeness.
This verifies the financing/accounting foundations, not a full production EPPPE.
-/

namespace Kreps.TimeAndUncertainty

/-- Borrow one unit in the existing complete bond/Arrow market to finance input one and output
two in each terminal state; shareholders receive one in each state. -/
theorem borrowing_finances_production :
    FirmBooksClear (twoStateBondArrow (1 / 2)) ![-1, 2, 2] ![0, 1, 1]
      (fun _ => ![-1, 0]) := by
  refine ⟨twoStateBondArrow_constant_legitimate _ _, ?_, ?_⟩
  · intro n
    fin_cases n <;> norm_num
  · intro n
    rw [twoStateBondArrow_transfer]
    fin_cases n <;> norm_num

/-- Borrow two bonds and buy two Arrow claims for the same production; shareholders instead
receive two only in the first terminal state. -/
theorem state_debt_finances_production :
    FirmBooksClear (twoStateBondArrow (1 / 2)) ![-1, 2, 2] ![0, 2, 0]
      (fun _ => ![-2, 2]) := by
  refine ⟨twoStateBondArrow_constant_legitimate _ _, ?_, ?_⟩
  · intro n
    fin_cases n <;> norm_num
  · intro n
    rw [twoStateBondArrow_transfer]
    fin_cases n <;> norm_num

/-- Actual firm equity trades initially, is quoted at one, and pays the specified terminal
dividends. -/
def financedExampleEquity (d : Fin 3 → ℝ) : Securities (Fin 3) Unit where
  predecessor := twoTerminalTree.predecessor
  trades n _ := n = 0
  price n _ := if n = 0 then 1 else 0
  dividend n _ := d n

/-- Either example dividend pattern is priced at one by the same positive state-price vector
(1,1/2,1/2). -/
theorem financedExampleEquity_pricing (d : Fin 3 → ℝ) (hd : d 1 + d 2 = 2) :
    ![1, (1 / 2 : ℝ), 1 / 2] ∈ PricingVectors (transferSpace (financedExampleEquity d)) := by
  apply presentValue_pricing twoTerminalTree _ rfl (by
    intro n
    fin_cases n <;> norm_num)
  intro n s hn
  change n = 0 at hn
  subst n
  have hr (m : Fin 3) : 0 ∈ ancestry twoTerminalTree m := root_mem_ancestry _ _
  norm_num [financedExampleEquity, presentValuePrice, futureDividendValue,
    StrictDescendant, hr, Fin.sum_univ_succ]
  linarith

/-- Adding either endogenous equity payout to the existing complete exogenous market preserves
transfer dimension two. -/
theorem financedExampleEquity_complete (d : Fin 3 → ℝ) (hd : d 1 + d 2 = 2) :
    Module.finrank ℝ (transferSpace
      (adjoinSecurities (twoStateBondArrow (1 / 2)) (financedExampleEquity d))) = 2 := by
  have hA : ![1, (1 / 2 : ℝ), 1 / 2] ∈ PricingVectors
      (transferSpace (twoStateBondArrow (1 / 2))) := by
    convert twoStateBondArrow_pricing (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) using 1
    norm_num
  have hc := twoStateBondArrow_complete (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  rw [adjoinSecurities_complete (twoStateBondArrow (1 / 2)) (financedExampleEquity d)
    rfl hA (financedExampleEquity_pricing d hd) hc]
  simpa using hc

/-- Both explicit financing plans and the common operating cash flow have exact present value
one. -/
theorem financedExample_dividend_values :
    ![1, (1 / 2 : ℝ), 1 / 2] ⬝ᵥ ![-1, 2, 2] = 1 ∧
    ![1, (1 / 2 : ℝ), 1 / 2] ⬝ᵥ ![0, 1, 1] = 1 ∧
    ![1, (1 / 2 : ℝ), 1 / 2] ⬝ᵥ ![0, 2, 0] = 1 := by
  norm_num [dotProduct, Fin.sum_univ_succ]

end Kreps.TimeAndUncertainty
