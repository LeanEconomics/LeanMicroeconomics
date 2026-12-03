/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.ShiftedLogUtility

/-!
# The two-date savings and equity market

Kreps I, Alice–Bob example, pp. 428–429. The sole firm's prescribed output equals
its terminal dividend, possibly a shareholder levy. Consumers initially own half
a share each. Savings have zero total supply; equity has total supply one. These
are conditional equilibria for the specified firm plan, as in the example, not
an assumption that the destructive plan maximizes profit.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

/-- The common log weights in the literal Alice–Bob economy. -/
noncomputable def aliceBobWeights : Fin 3 → ℝ := ![1, 1 / 2, 1 / 2]

/-- The exact common utility, well-defined and continuous at zero consumption. -/
noncomputable def aliceBobUtility : (Fin 3 → ℝ) → ℝ := shiftedLogUtility aliceBobWeights 1

/-- Holdings purchase at date zero and pay the savings dividend and equity dividend at date one. -/
noncomputable def equityConsumption (e : Fin 3 → ℝ) (d : Fin 2 → ℝ)
    (q equityPrice saving equity : ℝ) : Fin 3 → ℝ :=
  ![e 0 - saving * q - (equity - 1 / 2) * equityPrice,
    e 1 + saving + equity * d 0, e 2 + saving + equity * d 1]

/-- Literal consumer feasibility permits disposal as well as unrestricted long/short positions. -/
def EquityFeasible (e : Fin 3 → ℝ) (d : Fin 2 → ℝ) (q equityPrice : ℝ)
    (x : Fin 3 → ℝ) (saving equity : ℝ) : Prop :=
  (∀ n, 0 ≤ x n) ∧ x ≤ equityConsumption e d q equityPrice saving equity

variable (e : Fin 2 → Fin 3 → ℝ) (d : Fin 2 → ℝ) (q equityPrice : ℝ)
  (x : Fin 2 → Fin 3 → ℝ) (saving equity : Fin 2 → ℝ)

/-- Conditional EPPPE for the firm's specified output/dividend plan and unit spot prices. -/
structure EquityExchangeEquilibrium : Prop where
  feasible : ∀ h, EquityFeasible (e h) d q equityPrice (x h) (saving h) (equity h)
  optimal : ∀ h z a b, EquityFeasible (e h) d q equityPrice z a b →
    aliceBobUtility z ≤ aliceBobUtility (x h)
  goods_clearing : ∀ n, (∑ h, x h n) = (∑ h, e h n) + (![0, d 0, d 1] : Fin 3 → ℝ) n
  savings_clearing : ∑ h, saving h = 0
  equity_clearing : ∑ h, equity h = 1

end Kreps.TimeAndUncertainty

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

/-- The exact printed utility formula follows from its finite weighted-sum implementation. -/
theorem aliceBobUtility_formula (x : Fin 3 → ℝ) :
    aliceBobUtility x = Real.log (x 0 + 1) + Real.log (x 1 + 1) / 2 +
      Real.log (x 2 + 1) / 2 := by
  simp [aliceBobUtility, shiftedLogUtility, aliceBobWeights, Fin.sum_univ_succ]
  ring

/-- Both consumers' three utility weights are strictly positive. -/
theorem aliceBobWeights_positive : ∀ n, 0 < aliceBobWeights n := by
  intro n
  fin_cases n <;> norm_num [aliceBobWeights]

/-- Discounted value of a portfolio includes the half share owned before date-zero trade. -/
theorem equityConsumption_value (p e : Fin 3 → ℝ) (d : Fin 2 → ℝ)
    (q equityPrice saving equity : ℝ)
    (hq : p 0 * q = p 1 + p 2)
    (he : p 0 * equityPrice = p 1 * d 0 + p 2 * d 1) :
    p ⬝ᵥ equityConsumption e d q equityPrice saving equity =
      p ⬝ᵥ e + p 0 * equityPrice / 2 := by
  simp only [dotProduct, Fin.sum_univ_succ]
  simp [equityConsumption]
  linear_combination -saving * hq - equity * he

/-- Exact supporting-price identities certify global utility maximization for a portfolio. -/
theorem equityConsumption_optimal (e : Fin 3 → ℝ) (d : Fin 2 → ℝ)
    (q equityPrice saving equity : ℝ)
    (hx : ∀ n, 0 ≤ equityConsumption e d q equityPrice saving equity n)
    (hq : shiftedLogGradient aliceBobWeights 1
      (equityConsumption e d q equityPrice saving equity) 0 * q =
      shiftedLogGradient aliceBobWeights 1 (equityConsumption e d q equityPrice saving equity) 1 +
        shiftedLogGradient aliceBobWeights 1 (equityConsumption e d q equityPrice saving equity) 2)
    (he : shiftedLogGradient aliceBobWeights 1
      (equityConsumption e d q equityPrice saving equity) 0 * equityPrice =
      shiftedLogGradient aliceBobWeights 1 (equityConsumption e d q equityPrice saving equity) 1 *
        d 0 + shiftedLogGradient aliceBobWeights 1
          (equityConsumption e d q equityPrice saving equity) 2 * d 1)
    (z : Fin 3 → ℝ) (a b : ℝ) (hz : EquityFeasible e d q equityPrice z a b) :
    aliceBobUtility z ≤ aliceBobUtility (equityConsumption e d q equityPrice saving equity) := by
  let p := shiftedLogGradient aliceBobWeights 1 (equityConsumption e d q equityPrice saving equity)
  have hp : ∀ n, 0 < p n :=
    shiftedLogGradient_positive aliceBobWeights_positive (fun n => by linarith [hx n])
  apply shiftedLogUtility_optimal (fun n => (aliceBobWeights_positive n).le)
    (fun n => by linarith [hz.1 n]) (fun n => by linarith [hx n])
  change p ⬝ᵥ z ≤ p ⬝ᵥ equityConsumption e d q equityPrice saving equity
  calc
    p ⬝ᵥ z ≤ p ⬝ᵥ equityConsumption e d q equityPrice a b := by
      apply Finset.sum_le_sum
      intro n _
      exact mul_le_mul_of_nonneg_left (hz.2 n) (hp n).le
    _ = p ⬝ᵥ e + p 0 * equityPrice / 2 :=
      equityConsumption_value p e d q equityPrice a b hq he
    _ = p ⬝ᵥ equityConsumption e d q equityPrice saving equity :=
      (equityConsumption_value p e d q equityPrice saving equity hq he).symm

end Kreps.TimeAndUncertainty
