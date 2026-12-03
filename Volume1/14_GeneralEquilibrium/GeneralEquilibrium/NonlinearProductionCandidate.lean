/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.NonlinearProductionCharacterization

/-!
# Explicit equilibrium candidate for the nonlinear production economy

Kreps I, Problem 14.5, p. 356. The first output price is the square of the first
input's cube root; the second output price is the second input's square root.
The input price is normalized to one here solely to display a representative.
-/

namespace Kreps.GeneralEquilibrium

/-- Representative prices for the nonlinear exercise. -/
noncomputable def nonlinearExamplePrice (reverse : Bool) : Fin 3 → ℝ :=
  ![nonlinearFirstRoot reverse ^ 2, nonlinearSecondRoot reverse, 1]

/-- The two uniquely determined frontier production plans. -/
noncomputable def nonlinearExampleProduction (reverse : Bool) : Fin 2 → Fin 3 → ℝ :=
  ![cubeRootPlan (nonlinearFirstRoot reverse), squareRootPlan (nonlinearSecondRoot reverse)]

/-- Explicit consumer allocations, including the requested reversal of ownership. -/
noncomputable def nonlinearExampleAllocation (reverse : Bool) : Fin 2 → Fin 3 → ℝ :=
  let r := nonlinearFirstRoot reverse
  let s := nonlinearSecondRoot reverse
  if reverse then ![![(22 / 17) * r, (33 / 31) * s, 0], ![(29 / 17) * r, (29 / 31) * s, 0]]
  else ![![(26 / 19) * r, (39 / 35) * s, 0], ![(31 / 19) * r, (31 / 35) * s, 0]]

/-- Representative prices are strictly positive. -/
theorem nonlinearExamplePrice_positive (reverse : Bool) :
    ∀ i, 0 < nonlinearExamplePrice reverse i := by
  have hr := nonlinear_roots reverse
  intro i
  fin_cases i
  · exact sq_pos_of_pos hr.1
  · exact hr.2.1
  · exact zero_lt_one

/-- The representative production plans belong to the exact nonlinear technologies. -/
theorem nonlinearExampleProduction_feasible (reverse : Bool) (f : Fin 2) :
    nonlinearExampleProduction reverse f ∈ nonlinearExampleTechnology f := by
  have hr := nonlinear_roots reverse
  fin_cases f
  · exact cubeRootPlan_mem hr.1.le
  · exact squareRootPlan_mem hr.2.1.le

/-- The displayed plans globally maximize both firms' profits. -/
theorem nonlinearExampleProduction_optimal (reverse : Bool) (f : Fin 2) {y : Fin 3 → ℝ}
    (hy : y ∈ nonlinearExampleTechnology f) :
    nonlinearExamplePrice reverse ⬝ᵥ y ≤
      nonlinearExamplePrice reverse ⬝ᵥ nonlinearExampleProduction reverse f := by
  have hr := nonlinear_roots reverse
  fin_cases f
  · exact cubeRootPlan_optimal zero_lt_one hr.1 (by simp [nonlinearExamplePrice]) hy
  · exact squareRootPlan_optimal zero_lt_one hr.2.1 (by simp [nonlinearExamplePrice]) hy

/-- Representative profits equal twice the first input and once the second input. -/
theorem nonlinearExampleProduction_profits (reverse : Bool) :
    nonlinearExamplePrice reverse ⬝ᵥ nonlinearExampleProduction reverse 0 =
      2 * nonlinearFirstInput reverse ∧
    nonlinearExamplePrice reverse ⬝ᵥ nonlinearExampleProduction reverse 1 =
      nonlinearSecondInput reverse := by
  have hr := nonlinear_roots reverse
  constructor
  · change nonlinearExamplePrice reverse ⬝ᵥ cubeRootPlan (nonlinearFirstRoot reverse) = _
    rw [cubeRootPlan_profit (by simp [nonlinearExamplePrice]), hr.2.2.1]
    simp [nonlinearExamplePrice]
  · change nonlinearExamplePrice reverse ⬝ᵥ squareRootPlan (nonlinearSecondRoot reverse) = _
    rw [squareRootPlan_profit (by simp [nonlinearExamplePrice]), hr.2.2.2]
    simp [nonlinearExamplePrice]

/-- The representative wealth levels depend on who owns each of the positive firm profits. -/
theorem nonlinearExample_representative_wealth (reverse : Bool) :
    wealth (nonlinearExampleEconomy reverse) (nonlinearExamplePrice reverse)
        (nonlinearExampleProduction reverse) 0 =
      5 + (if reverse then nonlinearSecondInput reverse else 2 * nonlinearFirstInput reverse) ∧
    wealth (nonlinearExampleEconomy reverse) (nonlinearExamplePrice reverse)
        (nonlinearExampleProduction reverse) 1 =
      5 + (if reverse then 2 * nonlinearFirstInput reverse else nonlinearSecondInput reverse) := by
  have hh := nonlinearExample_wealth reverse (nonlinearExamplePrice reverse)
    (nonlinearExampleProduction reverse)
  rw [(nonlinearExampleProduction_profits reverse).1,
    (nonlinearExampleProduction_profits reverse).2] at hh
  simpa [nonlinearExamplePrice] using hh

/-- Every displayed household has positive wealth. -/
theorem nonlinearExample_representative_wealth_positive (reverse : Bool) (h : Fin 2) :
    0 < wealth (nonlinearExampleEconomy reverse) (nonlinearExamplePrice reverse)
      (nonlinearExampleProduction reverse) h := by
  have hh := nonlinearExample_representative_wealth reverse
  fin_cases h
  · change 0 < wealth (nonlinearExampleEconomy reverse) (nonlinearExamplePrice reverse)
      (nonlinearExampleProduction reverse) 0
    rw [hh.1]
    cases reverse <;> norm_num [nonlinearFirstInput, nonlinearSecondInput]
  · change 0 < wealth (nonlinearExampleEconomy reverse) (nonlinearExamplePrice reverse)
      (nonlinearExampleProduction reverse) 1
    rw [hh.2]
    cases reverse <;> norm_num [nonlinearFirstInput, nonlinearSecondInput]

/-- The displayed quantities equal the global share demands at their actual endogenous wealth. -/
theorem nonlinearExample_representative_demand (reverse : Bool) (h : Fin 2) :
    nonlinearExampleAllocation reverse h = twoOutputDemand (productionUtilityWeight h)
      (nonlinearExamplePrice reverse)
      (wealth (nonlinearExampleEconomy reverse) (nonlinearExamplePrice reverse)
        (nonlinearExampleProduction reverse) h) := by
  have hr := nonlinear_roots reverse
  have hwealth := nonlinearExample_representative_wealth reverse
  have hr0 := hr.1.ne'
  have hs0 := hr.2.1.ne'
  funext i
  fin_cases h
  · change nonlinearExampleAllocation reverse 0 i =
      twoOutputDemand (productionUtilityWeight 0) (nonlinearExamplePrice reverse)
        (wealth (nonlinearExampleEconomy reverse) (nonlinearExamplePrice reverse)
          (nonlinearExampleProduction reverse) 0) i
    rw [hwealth.1]
    fin_cases i <;> cases reverse <;>
      norm_num [nonlinearExampleAllocation, twoOutputDemand, nonlinearExamplePrice,
        productionUtilityWeight, nonlinearFirstInput, nonlinearSecondInput] at *
    all_goals field_simp
    all_goals nlinarith [hr.2.2.1, hr.2.2.2]
  · change nonlinearExampleAllocation reverse 1 i =
      twoOutputDemand (productionUtilityWeight 1) (nonlinearExamplePrice reverse)
        (wealth (nonlinearExampleEconomy reverse) (nonlinearExamplePrice reverse)
          (nonlinearExampleProduction reverse) 1) i
    rw [hwealth.2]
    fin_cases i <;> cases reverse <;>
      norm_num [nonlinearExampleAllocation, twoOutputDemand, nonlinearExamplePrice,
        productionUtilityWeight, nonlinearFirstInput, nonlinearSecondInput] at *
    all_goals field_simp
    all_goals nlinarith [hr.2.2.1, hr.2.2.2]

/-- The displayed quantities exactly exhaust aggregate endowments and production. -/
theorem nonlinearExample_representative_clearing (reverse : Bool) (i : Fin 3) :
    nonlinearExampleAllocation reverse 0 i + nonlinearExampleAllocation reverse 1 i =
      2 * linearExampleEndowment 0 0 i + nonlinearExampleProduction reverse 0 i +
        nonlinearExampleProduction reverse 1 i := by
  have hr := nonlinear_roots reverse
  fin_cases i
  · cases reverse <;> norm_num [nonlinearExampleAllocation, linearExampleEndowment,
      nonlinearExampleProduction, cubeRootPlan, squareRootPlan] <;> ring
  · cases reverse <;> norm_num [nonlinearExampleAllocation, linearExampleEndowment,
      nonlinearExampleProduction, cubeRootPlan, squareRootPlan] <;> ring
  · cases reverse <;> norm_num [nonlinearExampleAllocation, linearExampleEndowment,
      nonlinearExampleProduction, cubeRootPlan, squareRootPlan, nonlinearFirstInput,
      nonlinearSecondInput] at hr ⊢ <;> linarith [hr.2.2.1, hr.2.2.2]

end Kreps.GeneralEquilibrium
