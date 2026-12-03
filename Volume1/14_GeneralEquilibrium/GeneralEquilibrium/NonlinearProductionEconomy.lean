/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.RootProfitBounds
import GeneralEquilibrium.LinearProductionPrimitives

/-!
# Equilibrium identities for the nonlinear production exercise

Kreps I, Problem 14.5, p. 356. All households start with five input units and no
outputs. Firm ownership may be reversed. Prices, profit-maximizing plans, wealth,
consumer demands and exact resource exhaustion are derived from equilibrium.
-/

namespace Kreps.GeneralEquilibrium

/-- Original ownership assigns firm one to Alice; reversal exchanges the two firms. -/
def nonlinearExampleOwner (reverse : Bool) (f : Fin 2) : Fin 2 :=
  if reverse then 1 - f else f

/-- The literal nonlinear economy with either of the requested ownership assignments. -/
noncomputable def nonlinearExampleEconomy (reverse : Bool) : Economy (Fin 2) (Fin 2) 3 :=
  twoFirmEconomy nonlinearExampleTechnology nonlinearExample_zero (linearExampleEndowment 0)
    (linearExampleEndowment_nonnegative (by norm_num)) (nonlinearExampleOwner reverse)

/-- Equilibrium implies strict positivity of all three prices, including the input price. -/
theorem nonlinearExample_prices {reverse : Bool} {p x z}
    (hw : WalrasianEquilibrium (nonlinearExampleEconomy reverse) p x z) : ∀ i, 0 < p i :=
  twoFirm_prices_positive hw nonlinearExample_productive_first nonlinearExample_productive_second
    (by norm_num [linearExampleEndowment])

/-- Both consumers have strictly positive wealth because their input endowments have value. -/
theorem nonlinearExample_wealth_positive {reverse : Bool} {p x z}
    (hw : WalrasianEquilibrium (nonlinearExampleEconomy reverse) p x z) (h : Fin 2) :
    0 < wealth (nonlinearExampleEconomy reverse) p z h :=
  twoFirm_wealth_positive hw (nonlinearExample_prices hw 2)
    (by norm_num [linearExampleEndowment])

/-- The two profit-maximizing plans are uniquely determined by the relative output prices. -/
theorem nonlinearExample_production {reverse : Bool} {p x z}
    (hw : WalrasianEquilibrium (nonlinearExampleEconomy reverse) p x z) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ p 0 = p 2 * r ^ 2 ∧ p 1 = p 2 * s ∧
      z 0 = cubeRootPlan r ∧ z 1 = squareRootPlan s := by
  have hp := nonlinearExample_prices hw
  let r := Real.sqrt (p 0 / p 2)
  let s := p 1 / p 2
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos (hp 0) (hp 2))
  have hs : 0 < s := div_pos (hp 1) (hp 2)
  have hp0 : p 0 = p 2 * r ^ 2 := by
    rw [show r ^ 2 = p 0 / p 2 from Real.sq_sqrt (div_pos (hp 0) (hp 2)).le]
    field_simp [(hp 2).ne']
  have hp1 : p 1 = p 2 * s := by dsimp [s]; field_simp [(hp 2).ne']
  refine ⟨r, s, hr, hs, hp0, hp1, ?_, ?_⟩
  · exact cubeRootPlan_unique (hp 2) hr hp0 (hw.production_mem 0)
      (hw.firm_optimal 0 _ (cubeRootPlan_mem hr.le))
  · exact squareRootPlan_unique (hp 2) hs hp1 (hw.production_mem 1)
      (hw.firm_optimal 1 _ (squareRootPlan_mem hs.le))

/-- The two households' wealth formulas include exactly their respective firm profits. -/
theorem nonlinearExample_wealth (reverse : Bool) (p : Fin 3 → ℝ)
    (z : Fin 2 → Fin 3 → ℝ) :
    wealth (nonlinearExampleEconomy reverse) p z 0 =
      5 * p 2 + (if reverse then p ⬝ᵥ z 1 else p ⬝ᵥ z 0) ∧
    wealth (nonlinearExampleEconomy reverse) p z 1 =
      5 * p 2 + (if reverse then p ⬝ᵥ z 0 else p ⬝ᵥ z 1) := by
  cases reverse <;>
    norm_num [wealth, nonlinearExampleEconomy, twoFirmEconomy, nonlinearExampleOwner,
      linearExampleEndowment, dotProduct, Fin.sum_univ_succ] <;> ring_nf

/-- Global utility maximization fixes expenditure shares and zero consumption of the input. -/
theorem nonlinearExample_consumer_demand {reverse : Bool} {p x z}
    (hw : WalrasianEquilibrium (nonlinearExampleEconomy reverse) p x z) (h : Fin 2) :
    x h = twoOutputDemand (productionUtilityWeight h) p
      (wealth (nonlinearExampleEconomy reverse) p z h) :=
  twoFirm_equilibrium_demand hw (nonlinearExample_prices hw)
    (by norm_num [linearExampleEndowment])

/-- Every market clears exactly, because the derived demands exhaust wealth at positive prices. -/
theorem nonlinearExample_exact_clearing {reverse : Bool} {p x z}
    (hw : WalrasianEquilibrium (nonlinearExampleEconomy reverse) p x z) (i : Fin 3) :
    x 0 i + x 1 i = 2 * linearExampleEndowment 0 0 i + z 0 i + z 1 i := by
  have hh := exact_clearing_of_exhaustion hw (nonlinearExample_prices hw) (fun h => by
    rw [nonlinearExample_consumer_demand hw, twoOutputDemand_budget (nonlinearExample_prices hw)]) i
  simpa [nonlinearExampleEconomy, twoFirmEconomy, Fin.sum_univ_two, linearExampleEndowment,
    two_mul, add_assoc] using hh

end Kreps.GeneralEquilibrium
