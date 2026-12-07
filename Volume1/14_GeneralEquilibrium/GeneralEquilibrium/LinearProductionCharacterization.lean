/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.LinearProductionPrimitives

/-!
# Necessity in the linear-production equilibrium calculations

Kreps I, Problems 14.3--14.4, pp. 355--356. A common endowment `(b,b,5)` with
`0 ≤ b ≤ 5` covers both exercises. Primitive optimality forces both firms active,
the relative prices `(4,3,12)`, and the displayed unique consumption and production
allocations. No activity or unit-cost equality is assumed.
-/

namespace Kreps.GeneralEquilibrium

/-- The unique consumption allocation in the common linear-production family. -/
noncomputable def linearExampleAllocation (b : ℝ) (h : Fin 2) : Fin 3 → ℝ :=
  if h = 0 then ![(7 * b + 60) / 10, (7 * b + 60) / 5, 0]
  else ![(7 * b + 60) / 8, (7 * b + 60) / 6, 0]

/-- The unique firm netput plans in the common linear-production family. -/
noncomputable def linearExampleProduction (b : ℝ) (f : Fin 2) : Fin 3 → ℝ :=
  if f = 0 then ![(540 - 17 * b) / 40, 0, -(540 - 17 * b) / 120]
  else ![0, (660 + 17 * b) / 30, -(660 + 17 * b) / 120]

/-- The four expenditure identities following from the two literal utility coefficients. -/
theorem linearExample_expenditures {b : ℝ} {hb : 0 ≤ b} {owner : Fin 2 → Fin 2} {p x z}
    (hw : WalrasianEquilibrium (linearExampleEconomy b hb owner) p x z) :
    p 0 * x 0 0 = (2 / 5) * (b * p 0 + b * p 1 + 5 * p 2) ∧
    p 1 * x 0 1 = (3 / 5) * (b * p 0 + b * p 1 + 5 * p 2) ∧
    p 0 * x 1 0 = (1 / 2) * (b * p 0 + b * p 1 + 5 * p 2) ∧
    p 1 * x 1 1 = (1 / 2) * (b * p 0 + b * p 1 + 5 * p 2) := by
  have hp := linearExample_prices hw
  rw [linearExample_consumer_demand hw 0, linearExample_consumer_demand hw 1]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals norm_num [twoOutputDemand, productionUtilityWeight]
  all_goals field_simp [(hp 0).ne', (hp 1).ne']

/-- The initial endowments are too small to support consumer demands with either firm inactive. -/
theorem linearExample_firms_active {b : ℝ} {hb : 0 ≤ b} (hb5 : b ≤ 5)
    {owner : Fin 2 → Fin 2} {p x z}
    (hw : WalrasianEquilibrium (linearExampleEconomy b hb owner) p x z) :
    z 0 2 < 0 ∧ z 1 2 < 0 := by
  have hp := linearExample_prices hw
  have hv := linearExample_expenditures hw
  have hcost := linearExample_unit_costs hw
  have hz0 := hw.production_mem 0
  have hz1 := hw.production_mem 1
  change z 0 1 = 0 ∧ z 0 2 ≤ 0 ∧ z 0 0 ≤ -3 * z 0 2 at hz0
  change z 1 0 = 0 ∧ z 1 2 ≤ 0 ∧ z 1 1 ≤ -4 * z 1 2 at hz1
  have hc0 := linearExample_exact_clearing hw 0
  have hc1 := linearExample_exact_clearing hw 1
  change x 0 0 + x 1 0 = 2 * b + z 0 0 + z 1 0 at hc0
  change x 0 1 + x 1 1 = 2 * b + z 0 1 + z 1 1 at hc1
  constructor
  · by_contra hn
    have hzero : z 0 2 = 0 := le_antisymm hz0.2.1 (le_of_not_gt hn)
    rw [hzero] at hz0
    have hs : x 0 0 + x 1 0 ≤ 2 * b := by linarith [hz0.2.2, hz1.1]
    have hm := mul_le_mul_of_nonneg_left hs (hp 0).le
    have hbp := mul_le_mul_of_nonneg_right hb5 (hp 0).le
    have hbn := mul_nonneg hb (hp 1).le
    nlinarith [hp 0, hv.1, hv.2.2.1, hcost.1]
  · by_contra hn
    have hzero : z 1 2 = 0 := le_antisymm hz1.2.1 (le_of_not_gt hn)
    rw [hzero] at hz1
    have hs : x 0 1 + x 1 1 ≤ 2 * b := by linarith [hz0.1, hz1.2.2]
    have hm := mul_le_mul_of_nonneg_left hs (hp 1).le
    have hbp := mul_le_mul_of_nonneg_right hb5 (hp 1).le
    have hbn := mul_nonneg hb (hp 0).le
    nlinarith [hp 1, hv.2.1, hv.2.2.2, hcost.2]

/-- Active linear firms force equality of input cost and output revenue per input unit. -/
theorem linearExample_price_equalities {b : ℝ} {hb : 0 ≤ b} (hb5 : b ≤ 5)
    {owner : Fin 2 → Fin 2} {p x z}
    (hw : WalrasianEquilibrium (linearExampleEconomy b hb owner) p x z) :
    p 2 = 3 * p 0 ∧ p 2 = 4 * p 1 := by
  have hp := linearExample_prices hw
  have hactive := linearExample_firms_active hb5 hw
  have hcost := linearExample_unit_costs hw
  have hz0 := hw.production_mem 0
  have hz1 := hw.production_mem 1
  change z 0 1 = 0 ∧ z 0 2 ≤ 0 ∧ z 0 0 ≤ -3 * z 0 2 at hz0
  change z 1 0 = 0 ∧ z 1 2 ≤ 0 ∧ z 1 1 ≤ -4 * z 1 2 at hz1
  have hpr0 := linearExample_profits hw 0
  have hpr1 := linearExample_profits hw 1
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.isValue, add_zero, hz0.1, hz1.1, mul_zero, zero_add] at hpr0 hpr1
  constructor
  · apply le_antisymm _ hcost.1
    by_contra hn
    have hm := mul_neg_of_pos_of_neg (sub_pos.mpr (lt_of_not_ge hn)) hactive.1
    have hs := mul_le_mul_of_nonneg_left hz0.2.2 (hp 0).le
    nlinarith
  · apply le_antisymm _ hcost.2
    by_contra hn
    have hm := mul_neg_of_pos_of_neg (sub_pos.mpr (lt_of_not_ge hn)) hactive.2
    have hs := mul_le_mul_of_nonneg_left hz1.2.2 (hp 1).le
    nlinarith

/-- Every equilibrium price is a positive rescaling of `(4,3,12)`. -/
theorem linearExample_price_ray {b : ℝ} {hb : 0 ≤ b} (hb5 : b ≤ 5)
    {owner : Fin 2 → Fin 2} {p x z}
    (hw : WalrasianEquilibrium (linearExampleEconomy b hb owner) p x z) :
    ∃ t : ℝ, 0 < t ∧ p = ![4 * t, 3 * t, 12 * t] := by
  have hp := linearExample_prices hw
  have he := linearExample_price_equalities hb5 hw
  refine ⟨p 2 / 12, div_pos (hp 2) (by norm_num), ?_⟩
  funext i
  fin_cases i
  · change p 0 = 4 * (p 2 / 12)
    linarith [he.1]
  · change p 1 = 3 * (p 2 / 12)
    linarith [he.2]
  · change p 2 = 12 * (p 2 / 12)
    ring

/-- Substituting the derived relative prices uniquely fixes both consumers' bundles. -/
theorem linearExample_allocation_unique {b : ℝ} {hb : 0 ≤ b} (hb5 : b ≤ 5)
    {owner : Fin 2 → Fin 2} {p x z}
    (hw : WalrasianEquilibrium (linearExampleEconomy b hb owner) p x z) :
    x = linearExampleAllocation b := by
  obtain ⟨t, ht, he⟩ := linearExample_price_ray hb5 hw
  funext h i
  rw [linearExample_consumer_demand hw, he]
  fin_cases h <;> fin_cases i <;>
    norm_num [twoOutputDemand, productionUtilityWeight, linearExampleAllocation]
  all_goals field_simp [ht.ne']
  all_goals ring

/-- Exact clearing and zero profits uniquely fix the two production plans. -/
theorem linearExample_production_unique {b : ℝ} {hb : 0 ≤ b} (hb5 : b ≤ 5)
    {owner : Fin 2 → Fin 2} {p x z}
    (hw : WalrasianEquilibrium (linearExampleEconomy b hb owner) p x z) :
    z = linearExampleProduction b := by
  have hp := linearExample_prices hw
  have hprice := linearExample_price_equalities hb5 hw
  have hx := linearExample_allocation_unique hb5 hw
  have hz0 := hw.production_mem 0
  have hz1 := hw.production_mem 1
  change z 0 1 = 0 ∧ z 0 2 ≤ 0 ∧ z 0 0 ≤ -3 * z 0 2 at hz0
  change z 1 0 = 0 ∧ z 1 2 ≤ 0 ∧ z 1 1 ≤ -4 * z 1 2 at hz1
  have hc0 := linearExample_exact_clearing hw 0
  have hc1 := linearExample_exact_clearing hw 1
  rw [hx] at hc0 hc1
  norm_num [linearExampleAllocation, linearExampleEndowment, hz0.1, hz1.1] at hc0 hc1
  have hout0 : z 0 0 = (540 - 17 * b) / 40 := by linarith
  have hout1 : z 1 1 = (660 + 17 * b) / 30 := by linarith
  have hpr0 := linearExample_profits hw 0
  have hpr1 := linearExample_profits hw 1
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.isValue, add_zero, hz0.1, hz1.1, mul_zero, zero_add] at hpr0 hpr1
  have hin0 : z 0 2 = -(540 - 17 * b) / 120 := by
    apply mul_left_cancel₀ (hp 0).ne'
    rw [hprice.1, hout0] at hpr0
    nlinarith
  have hin1 : z 1 2 = -(660 + 17 * b) / 120 := by
    apply mul_left_cancel₀ (hp 1).ne'
    rw [hprice.2, hout1] at hpr1
    nlinarith
  funext f i
  fin_cases f <;> fin_cases i
  · exact hout0
  · exact hz0.1
  · exact hin0
  · exact hz1.1
  · exact hout1
  · exact hin1

end Kreps.GeneralEquilibrium
