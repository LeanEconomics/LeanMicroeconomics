/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.NonlinearProductionEconomy

/-!
# Unique quantities in the nonlinear production economy

Kreps I, Problem 14.5, p. 356. Exact market clearing and the derived expenditure
shares determine the input split: `95/27,175/27` under original ownership, and
`85/24,155/24` after reversal. No price normalization is assumed in this derivation.
-/

namespace Kreps.GeneralEquilibrium

/-- Input used by the first firm, with the original or reversed ownership. -/
noncomputable def nonlinearFirstInput (reverse : Bool) : ℝ :=
  if reverse then 85 / 24 else 95 / 27

/-- Input used by the second firm, with the original or reversed ownership. -/
noncomputable def nonlinearSecondInput (reverse : Bool) : ℝ :=
  if reverse then 155 / 24 else 175 / 27

/-- Both derived inputs are positive and exactly exhaust the ten available units. -/
theorem nonlinear_inputs (reverse : Bool) :
    0 < nonlinearFirstInput reverse ∧ 0 < nonlinearSecondInput reverse ∧
      nonlinearFirstInput reverse + nonlinearSecondInput reverse = 10 := by
  cases reverse <;> norm_num [nonlinearFirstInput, nonlinearSecondInput]

/-- The first firm's cube-root input parameter. -/
noncomputable def nonlinearFirstRoot (reverse : Bool) : ℝ :=
  nonlinearFirstInput reverse ^ (1 / 3 : ℝ)

/-- The second firm's square-root input parameter. -/
noncomputable def nonlinearSecondRoot (reverse : Bool) : ℝ :=
  Real.sqrt (nonlinearSecondInput reverse)

/-- The root parameters are positive and have precisely the stated powers. -/
theorem nonlinear_roots (reverse : Bool) :
    0 < nonlinearFirstRoot reverse ∧ 0 < nonlinearSecondRoot reverse ∧
      nonlinearFirstRoot reverse ^ 3 = nonlinearFirstInput reverse ∧
      nonlinearSecondRoot reverse ^ 2 = nonlinearSecondInput reverse := by
  have hi := nonlinear_inputs reverse
  exact ⟨Real.rpow_pos_of_pos hi.1 _, Real.sqrt_pos.mpr hi.2.1,
    nonnegative_cube_root_cubed hi.1.le, Real.sq_sqrt hi.2.1.le⟩

/-- Resource exhaustion determines the sum of input powers for any equilibrium. -/
theorem nonlinearExample_input_sum {reverse : Bool} {p x z} {r s : ℝ}
    (hw : WalrasianEquilibrium (nonlinearExampleEconomy reverse) p x z)
    (hz0 : z 0 = cubeRootPlan r) (hz1 : z 1 = squareRootPlan s) :
    r ^ 3 + s ^ 2 = 10 := by
  have hx0 : x 0 2 = 0 := by
    rw [nonlinearExample_consumer_demand hw]
    rfl
  have hx1 : x 1 2 = 0 := by
    rw [nonlinearExample_consumer_demand hw]
    rfl
  have hh := nonlinearExample_exact_clearing hw 2
  rw [hx0, hx1, hz0, hz1] at hh
  norm_num [linearExampleEndowment, cubeRootPlan, squareRootPlan] at hh
  linarith

/-- Alice and Bob spend their literal utility shares on the first output. -/
theorem nonlinearExample_first_expenditures {reverse : Bool} {p x z}
    (hw : WalrasianEquilibrium (nonlinearExampleEconomy reverse) p x z) :
    p 0 * x 0 0 = (2 / 5) * wealth (nonlinearExampleEconomy reverse) p z 0 ∧
    p 0 * x 1 0 = (1 / 2) * wealth (nonlinearExampleEconomy reverse) p z 1 := by
  have hp := nonlinearExample_prices hw
  constructor
  · rw [nonlinearExample_consumer_demand hw]
    norm_num [twoOutputDemand, productionUtilityWeight]
    field_simp [(hp 0).ne']
  · rw [nonlinearExample_consumer_demand hw]
    norm_num [twoOutputDemand, productionUtilityWeight]
    field_simp [(hp 0).ne']

/-- The equilibrium input split follows from aggregate supply and actual profit ownership. -/
theorem nonlinearExample_inputs_unique {reverse : Bool} {p x z} {r s : ℝ}
    (hw : WalrasianEquilibrium (nonlinearExampleEconomy reverse) p x z)
    (hp0 : p 0 = p 2 * r ^ 2) (hp1 : p 1 = p 2 * s)
    (hz0 : z 0 = cubeRootPlan r) (hz1 : z 1 = squareRootPlan s) :
    r ^ 3 = nonlinearFirstInput reverse ∧ s ^ 2 = nonlinearSecondInput reverse := by
  have hp := nonlinearExample_prices hw
  have hsum := nonlinearExample_input_sum hw hz0 hz1
  have hw0 := (nonlinearExample_wealth reverse p z).1
  have hw1 := (nonlinearExample_wealth reverse p z).2
  rw [hz0, hz1, cubeRootPlan_profit hp0, squareRootPlan_profit hp1] at hw0 hw1
  have hex := nonlinearExample_first_expenditures hw
  rw [hw0, hw1] at hex
  have hclear := nonlinearExample_exact_clearing hw 0
  rw [hz0, hz1] at hclear
  norm_num [linearExampleEndowment, cubeRootPlan, squareRootPlan] at hclear
  have hvalue := congrArg (fun v : ℝ => p 0 * v) hclear
  have hresource := congrArg (fun v : ℝ => p 2 * v) hsum
  have ha : p 2 * r ^ 3 = p 2 * nonlinearFirstInput reverse := by
    rw [mul_add, hex.1, hex.2, hp0] at hvalue
    cases reverse
    · norm_num at hvalue
      change p 2 * r ^ 3 = p 2 * (95 / 27)
      linear_combination -(10 / 27 : ℝ) * hvalue + (5 / 27 : ℝ) * hresource
    · norm_num at hvalue
      change p 2 * r ^ 3 = p 2 * (85 / 24)
      linear_combination -(5 / 12 : ℝ) * hvalue + (1 / 6 : ℝ) * hresource
  have ha' := mul_left_cancel₀ (hp 2).ne' ha
  refine ⟨ha', ?_⟩
  have hi := (nonlinear_inputs reverse).2.2
  linarith

/-- The uniquely determined positive input roots equal the explicit real roots. -/
theorem nonlinearExample_roots_unique {reverse : Bool} {p x z} {r s : ℝ}
    (hw : WalrasianEquilibrium (nonlinearExampleEconomy reverse) p x z)
    (hr : 0 < r) (hs : 0 < s) (hp0 : p 0 = p 2 * r ^ 2) (hp1 : p 1 = p 2 * s)
    (hz0 : z 0 = cubeRootPlan r) (hz1 : z 1 = squareRootPlan s) :
    r = nonlinearFirstRoot reverse ∧ s = nonlinearSecondRoot reverse := by
  have hi := nonlinearExample_inputs_unique hw hp0 hp1 hz0 hz1
  constructor
  · change r = nonlinearFirstInput reverse ^ (1 / 3 : ℝ)
    rw [← hi.1, nonnegative_cube_root_cube hr.le]
  · change s = Real.sqrt (nonlinearSecondInput reverse)
    rw [← hi.2, Real.sqrt_sq hs.le]

end Kreps.GeneralEquilibrium
