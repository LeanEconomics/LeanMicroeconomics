/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.EquityCompleteness

/-!
# Investment financed through the savings market

Kreps I, footnotes 11–12 on pp. 428, 430 and Problem 16.16, p. 436.
The firm borrows k/q savings units to buy investment k at date zero. At each
terminal node it repays k/q and pays its remaining output to shareholders.
No initial or terminal shareholder levy is imposed. Consumer portfolios are
transported from the equivalent unlevered formulation by adding b*k/q to savings
for an equity holding b; equity loses the investment cost k in present value.
The proof preserves arbitrary feasible alternatives, not only the optimum.
-/

namespace Kreps.TimeAndUncertainty

/-- Deduct each initial half-owner's share of investment for the equivalent unlevered budget. -/
noncomputable def capitalAdjustedEndowment (e : Fin 3 → ℝ) (k : ℝ) : Fin 3 → ℝ :=
  ![e 0 - k / 2, e 1, e 2]

/-- Output remaining after repayment of the firm's savings debt. -/
noncomputable def financedDividend (d : Fin 2 → ℝ) (k q : ℝ) : Fin 2 → ℝ :=
  fun j => d j - k / q

/-- Borrowing the investment and adjusting each shareholder's savings replicates the unlevered
consumption exactly. -/
theorem equityConsumption_financing (e : Fin 3 → ℝ) (d : Fin 2 → ℝ)
    (k q Q a b : ℝ) (hq : q ≠ 0) :
    equityConsumption e (financedDividend d k q) q (Q - k) (a + b * (k / q)) b =
      equityConsumption (capitalAdjustedEndowment e k) d q Q a b := by
  funext n
  fin_cases n <;> simp [equityConsumption, capitalAdjustedEndowment, financedDividend]
  · field_simp
    ring
  · ring
  · ring

variable (e : Fin 2 → Fin 3 → ℝ) (d : Fin 2 → ℝ) (k q Q : ℝ)
  (x : Fin 2 → Fin 3 → ℝ) (saving equity : Fin 2 → ℝ)

/-- Conditional equilibrium with the firm financing investment by borrowing: savings clear
including the firm, equity supply is one, and goods include actual input and output. -/
structure FinancedEquityEquilibrium : Prop where
  feasible : ∀ h, EquityFeasible (e h) (financedDividend d k q) q Q (x h) (saving h) (equity h)
  optimal : ∀ h z a b, EquityFeasible (e h) (financedDividend d k q) q Q z a b →
    aliceBobUtility z ≤ aliceBobUtility (x h)
  goods_clearing : ∀ n, (∑ h, x h n) = (∑ h, e h n) + (![-k, d 0, d 1] : Fin 3 → ℝ) n
  savings_clearing : (∑ h, saving h) - k / q = 0
  equity_clearing : ∑ h, equity h = 1

/-- Transport full consumer optimality and market clearing to debt financing using the explicit
portfolio correspondence. -/
theorem financedEquityEquilibrium_of_exchange (e : Fin 2 → Fin 3 → ℝ) (d : Fin 2 → ℝ)
    (k q Q : ℝ) (x : Fin 2 → Fin 3 → ℝ) (saving equity : Fin 2 → ℝ) (hq : q ≠ 0)
    (hE : EquityExchangeEquilibrium (fun h => capitalAdjustedEndowment (e h) k)
      d q Q x saving equity) :
    FinancedEquityEquilibrium e d k q (Q - k) x
      (fun h => saving h + equity h * (k / q)) equity := by
  refine ⟨?_, ?_, ?_, ?_, hE.equity_clearing⟩
  · intro h
    have hf := hE.feasible h
    change (∀ n, 0 ≤ x h n) ∧ x h ≤ _
    rw [equityConsumption_financing _ _ _ _ _ _ _ hq]
    exact hf
  · intro h z a b hz
    apply hE.optimal h z (a - b * (k / q)) b
    have he := equityConsumption_financing (e h) d k q Q (a - b * (k / q)) b hq
    rw [sub_add_cancel] at he
    change (∀ n, 0 ≤ z n) ∧ z ≤ _ at hz ⊢
    rw [he] at hz
    exact hz
  · intro n
    have hc := hE.goods_clearing n
    fin_cases n <;> simp [Fin.sum_univ_two, capitalAdjustedEndowment] at hc ⊢ <;> linarith
  · rw [Finset.sum_add_distrib, ← Finset.sum_mul, hE.savings_clearing, hE.equity_clearing]
    ring

/-- Debt proceeds pay the exact initial input; output repays debt and the remainder is paid as
dividends. -/
theorem financed_firm_clears_books (d : Fin 2 → ℝ) (k q : ℝ) (hq : q ≠ 0) :
    q * (k / q) = k ∧ ∀ j, d j - k / q - financedDividend d k q j = 0 := by
  constructor
  · exact mul_div_cancel₀ k hq
  · intro j
    simp [financedDividend]

end Kreps.TimeAndUncertainty
