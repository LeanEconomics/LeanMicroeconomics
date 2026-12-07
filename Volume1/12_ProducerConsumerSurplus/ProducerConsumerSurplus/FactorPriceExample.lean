/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ProducerConsumerSurplus.SupplyGeometry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Fixed versus changing factor prices

Kreps I, the warning on pp. 295–296. Output `q` requires `q` units of one factor
and `q²/2` units of a numeraire input. Conditional profit is `(p-r)q-q²/2`.
At fixed factor price `r=1`, notional supply is `p-1`. With an upstream factor
market clearing at `r=q`, empirical supply is `p/2`. Their areas differ, and
the joint-price profit change is a third quantity. This makes the warning's
"all other prices fixed" proviso explicit instead of equating different experiments.

The final theorem gives elementary signed-area values for the schematic Figure 12.1;
its numerical linear curves are illustrative, not numbers printed in the figure.
-/

namespace Kreps.ProducerConsumerSurplus

open ClassicalDemand ConsumerChoice MeasureTheory

/-- One output, a variable-price factor, and a quadratic numeraire input requirement. -/
def FactorTechnology : Set (Fin 3 → ℝ) :=
  {z | 0 ≤ z 0 ∧ z 1 = -z 0 ∧ z 2 = -(z 0 ^ 2 / 2)}

/-- The production plan for output `q`. -/
noncomputable def FactorPlan (q : ℝ) : Fin 3 → ℝ := ![q, -q, -(q ^ 2 / 2)]

/-- The literal factor-market technology satisfies the source production assumptions. -/
theorem factorTechnology_assumptions : ProductionAssumptions FactorTechnology := by
  refine ⟨?_, ⟨FactorPlan 0, by norm_num [FactorPlan, FactorTechnology]⟩,
    Production.recession_of_finitePositiveProfit ?_⟩
  · exact (isClosed_le continuous_const (continuous_apply 0)).inter
      ((isClosed_eq (continuous_apply 1) (by fun_prop)).inter
        (isClosed_eq (continuous_apply 2) (by fun_prop)))
  · intro p hp
    let c := (p 0 - p 1) / p 2
    have hc : p 2 * c = p 0 - p 1 := mul_div_cancel₀ _ (hp 2).ne'
    refine ⟨p 2 * c ^ 2 / 2, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have heq : p ⬝ᵥ z = (p 0 - p 1) * z 0 - p 2 * z 0 ^ 2 / 2 := by
      simp [dotProduct, Fin.sum_univ_succ, hz.2.1, hz.2.2]
      ring
    change p ⬝ᵥ z ≤ _
    rw [heq, ← hc]
    nlinarith [mul_nonneg (hp 2).le (sq_nonneg (z 0 - c))]

/-- Profit at output `q`, with output/factor prices `p,r` and numeraire price one. -/
theorem factor_plan_profit (p r q : ℝ) :
    (![p, r, 1] : Fin 3 → ℝ) ⬝ᵥ FactorPlan q = (p - r) * q - q ^ 2 / 2 := by
  simp [dotProduct, Fin.sum_univ_succ, FactorPlan]
  ring

/-- Every feasible netput has its scalar output's revenue-minus-cost value. -/
theorem factor_technology_profit {z : Fin 3 → ℝ} (hz : z ∈ FactorTechnology) (p r : ℝ) :
    (![p, r, 1] : Fin 3 → ℝ) ⬝ᵥ z = (p - r) * z 0 - z 0 ^ 2 / 2 := by
  simp [dotProduct, Fin.sum_univ_succ, hz.2.1, hz.2.2]
  ring

/-- Conditional profit maximization gives `q=p-r` on the nonnegative-output branch. -/
theorem factor_plan_optimal {p r : ℝ} (hpr : r ≤ p) :
    FactorPlan (p - r) ∈ ProfitSupply FactorTechnology ![p, r, 1] := by
  refine ⟨⟨sub_nonneg.mpr hpr, rfl, rfl⟩, ?_⟩
  intro z hz
  rw [factor_technology_profit hz, factor_plan_profit]
  nlinarith [sq_nonneg (z 0 - (p - r))]

/-- The actual optimized conditional profit, derived from feasible maximization. -/
theorem factor_profit_formula {p r : ℝ} (hpr : r ≤ p) :
    Production.profit FactorTechnology ![p, r, 1] = (p - r) ^ 2 / 2 := by
  rw [Production.profit_eq_of_mem_supply (factor_plan_optimal hpr), factor_plan_profit]
  ring

/-- Conditional optimal output and upstream market clearing imply the empirical supply curve. -/
theorem empirical_factor_market (p r q : ℝ) :
    q = p - r ∧ r = q ↔ q = p / 2 ∧ r = p / 2 := by
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- Every point on the positive empirical curve is a feasible profit-maximizing plan. -/
theorem empirical_factor_market_optimal {p : ℝ} (hp : 0 < p) :
    FactorPlan (p / 2) ∈ ProfitSupply FactorTechnology ![p, p / 2, 1] := by
  have h := factor_plan_optimal (show p / 2 ≤ p by linarith)
  convert h using 1
  congr 1
  ring

/-- The fixed-factor-price supply path is conditional profit-maximizing. -/
theorem notional_factor_market_optimal {p : ℝ} (hp : 1 ≤ p) :
    FactorPlan (p - 1) ∈ ProfitSupply FactorTechnology ![p, 1, 1] :=
  factor_plan_optimal hp

/-- The area under empirical supply from output price two to four. -/
theorem empirical_supply_area : ProducerSurplusChange (fun p => p / 2) 2 4 = 3 := by
  change (∫ p in (2 : ℝ)..4, p / 2) = 3
  rw [intervalIntegral.integral_div, integral_id]
  norm_num

/-- The area under notional supply with the factor price fixed at one. -/
theorem notional_supply_area : ProducerSurplusChange (fun p => p - 1) 2 4 = 4 := by
  change (∫ p in (2 : ℝ)..4, id p - 1) = 4
  rw [intervalIntegral.integral_sub (continuous_id.intervalIntegrable _ _)
    intervalIntegrable_const]
  simp only [id_eq, integral_id, intervalIntegral.integral_const]
  norm_num

/-- **Warning, pp. 295–296:** the three experiments are distinct. Notional area equals
fixed-factor-price profit change; empirical area does not equal joint-price profit change. -/
theorem factor_price_warning :
    ProducerSurplusChange (fun p => p - 1) 2 4 =
        Production.profit FactorTechnology ![4, 1, 1] -
          Production.profit FactorTechnology ![2, 1, 1] ∧
      ProducerSurplusChange (fun p => p / 2) 2 4 = 3 ∧
      Production.profit FactorTechnology ![4, 2, 1] -
        Production.profit FactorTechnology ![2, 1, 1] = 3 / 2 ∧
      ProducerSurplusChange (fun p => p / 2) 2 4 ≠
        Production.profit FactorTechnology ![4, 2, 1] -
          Production.profit FactorTechnology ![2, 1, 1] := by
  rw [notional_supply_area, empirical_supply_area,
    factor_profit_formula (by norm_num : (1 : ℝ) ≤ 4),
    factor_profit_formula (by norm_num : (1 : ℝ) ≤ 2),
    factor_profit_formula (by norm_num : (2 : ℝ) ≤ 4)]
  norm_num

/-- **Figure 12.1:** illustrative linear curves give the two level areas at market price two.
The producer area starts at zero price; demand's reservation price is four. These are geometric
areas, not an assertion that an unnormalized utility level has a dollar value. -/
theorem figure_12_1_level_areas :
    (∫ p in (0 : ℝ)..2, p) = 2 ∧ (∫ p in (2 : ℝ)..4, 4 - id p) = 2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (continuous_id.intervalIntegrable _ _)]
  simp only [id_eq, integral_id, intervalIntegral.integral_const]
  norm_num

/-- **Figure 12.1:** for illustrative linear curves, an increase in price gives positive
producer area and negative consumer area, with the book's signed integration convention. -/
theorem figure_12_1_signed_areas :
    ProducerSurplusChange (fun p => p) 1 2 = 3 / 2 ∧
      ConsumerSurplusChange (fun p => 4 - p) 1 2 = -(5 / 2) := by
  change (∫ p in (1 : ℝ)..2, p) = 3 / 2 ∧
    (∫ p in (2 : ℝ)..1, 4 - id p) = -(5 / 2)
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (continuous_id.intervalIntegrable _ _)]
  simp only [id_eq, integral_id, intervalIntegral.integral_const]
  norm_num

end Kreps.ProducerConsumerSurplus
