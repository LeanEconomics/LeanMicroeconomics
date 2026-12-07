/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.TwoFirmEconomy
import GeneralEquilibrium.ProductionBounds

/-!
# Literal linear technologies and equilibrium identities

Kreps I, Problems 14.3--14.4, pp. 355--356. One firm turns the third good into
three units of good one; the other turns it into four units of good two. The
native technologies permit discarding their own output and keep the other output
unchanged. Optimality yields zero profits and the unit-cost inequalities.
-/

namespace Kreps.GeneralEquilibrium

/-- The two literal linear technologies, with the input represented as a negative netput. -/
def linearExampleTechnology (f : Fin 2) : Set (Fin 3 → ℝ) :=
  if f = 0 then {z | z 1 = 0 ∧ z 2 ≤ 0 ∧ z 0 ≤ -3 * z 2}
  else {z | z 0 = 0 ∧ z 2 ≤ 0 ∧ z 1 ≤ -4 * z 2}

/-- Inactivity is feasible for both literal firms. -/
theorem linearExample_zero (f : Fin 2) : 0 ∈ linearExampleTechnology f := by
  fin_cases f <;> norm_num [linearExampleTechnology]

/-- Both literal technologies are closed sets. -/
theorem linearExample_closed (f : Fin 2) : IsClosed (linearExampleTechnology f) := by
  fin_cases f
  · exact (isClosed_eq (continuous_apply 1) continuous_const).inter
      ((isClosed_le (continuous_apply 2) continuous_const).inter
        (isClosed_le (continuous_apply 0) (by fun_prop)))
  · exact (isClosed_eq (continuous_apply 0) continuous_const).inter
      ((isClosed_le (continuous_apply 2) continuous_const).inter
        (isClosed_le (continuous_apply 1) (by fun_prop)))

/-- Every nonnegative rescaling of a feasible production plan remains feasible. -/
theorem linearExample_constantReturns (f : Fin 2) {y : Fin 3 → ℝ}
    (hy : y ∈ linearExampleTechnology f) {t : ℝ} (ht : 0 ≤ t) :
    t • y ∈ linearExampleTechnology f := by
  fin_cases f
  · change y 1 = 0 ∧ y 2 ≤ 0 ∧ y 0 ≤ -3 * y 2 at hy
    change t * y 1 = 0 ∧ t * y 2 ≤ 0 ∧ t * y 0 ≤ -3 * (t * y 2)
    refine ⟨by rw [hy.1, mul_zero], mul_nonpos_of_nonneg_of_nonpos ht hy.2.1, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hy.2.2 ht]
  · change y 0 = 0 ∧ y 2 ≤ 0 ∧ y 1 ≤ -4 * y 2 at hy
    change t * y 0 = 0 ∧ t * y 2 ≤ 0 ∧ t * y 1 ≤ -4 * (t * y 2)
    refine ⟨by rw [hy.1, mul_zero], mul_nonpos_of_nonneg_of_nonpos ht hy.2.1, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hy.2.2 ht]

/-- An extra input unit always raises the first firm's feasible output by three units. -/
theorem linearExample_productive_first : ProductiveInputFor (linearExampleTechnology 0) 0 := by
  intro y hy
  change y 1 = 0 ∧ y 2 ≤ 0 ∧ y 0 ≤ -3 * y 2 at hy
  refine ⟨![y 0 + 3, y 1, y 2 - 1], ?_, by norm_num, by norm_num, ?_⟩
  · change y 1 = 0 ∧ y 2 - 1 ≤ 0 ∧ y 0 + 3 ≤ -3 * (y 2 - 1)
    exact ⟨hy.1, by linarith [hy.2.1], by linarith [hy.2.2]⟩
  · intro l hl0 hl2
    fin_cases l <;> simp_all

/-- An extra input unit always raises the second firm's feasible output by four units. -/
theorem linearExample_productive_second : ProductiveInputFor (linearExampleTechnology 1) 1 := by
  intro y hy
  change y 0 = 0 ∧ y 2 ≤ 0 ∧ y 1 ≤ -4 * y 2 at hy
  refine ⟨![y 0, y 1 + 4, y 2 - 1], ?_, by norm_num, by norm_num, ?_⟩
  · change y 0 = 0 ∧ y 2 - 1 ≤ 0 ∧ y 1 + 4 ≤ -4 * (y 2 - 1)
    exact ⟨hy.1, by linarith [hy.2.1], by linarith [hy.2.2]⟩
  · intro l hl1 hl2
    fin_cases l <;> simp_all

/-- Identical endowments interpolate the two literal linear-production exercises. -/
def linearExampleEndowment (b : ℝ) (_h : Fin 2) : Fin 3 → ℝ := ![b, b, 5]

/-- Nonnegative initial output holdings give admissible endowments. -/
theorem linearExampleEndowment_nonnegative {b : ℝ} (hb : 0 ≤ b) (h : Fin 2) :
    0 ≤ linearExampleEndowment b h := by
  intro i
  fin_cases i
  · exact hb
  · exact hb
  · norm_num [linearExampleEndowment]

/-- The common primitive economy for Problems 14.3 and 14.4; ownership may be arbitrary. -/
noncomputable def linearExampleEconomy (b : ℝ) (hb : 0 ≤ b) (owner : Fin 2 → Fin 2) :
    Economy (Fin 2) (Fin 2) 3 :=
  twoFirmEconomy linearExampleTechnology linearExample_zero (linearExampleEndowment b)
    (linearExampleEndowment_nonnegative hb) owner

/-- All three prices are derived strictly positive in every equilibrium of this family. -/
theorem linearExample_prices {b : ℝ} {hb : 0 ≤ b} {owner : Fin 2 → Fin 2} {p x z}
    (hw : WalrasianEquilibrium (linearExampleEconomy b hb owner) p x z) : ∀ i, 0 < p i :=
  twoFirm_prices_positive hw linearExample_productive_first linearExample_productive_second
    (by norm_num [linearExampleEndowment])

/-- Constant returns make every equilibrium firm profit zero, regardless of ownership. -/
theorem linearExample_profits {b : ℝ} {hb : 0 ≤ b} {owner : Fin 2 → Fin 2} {p x z}
    (hw : WalrasianEquilibrium (linearExampleEconomy b hb owner) p x z) (f : Fin 2) :
    p ⬝ᵥ z f = 0 :=
  constantReturns_equilibrium_profit_zero hw f
    (fun _ hy _ ht => linearExample_constantReturns f hy ht)

/-- Zero profits reduce both consumers' wealth to their common endowment value. -/
theorem linearExample_wealth {b : ℝ} {hb : 0 ≤ b} {owner : Fin 2 → Fin 2} {p x z}
    (hw : WalrasianEquilibrium (linearExampleEconomy b hb owner) p x z) (h : Fin 2) :
    wealth (linearExampleEconomy b hb owner) p z h = b * p 0 + b * p 1 + 5 * p 2 := by
  simp only [wealth, linearExample_profits hw, mul_zero, Finset.sum_const_zero, add_zero]
  change p ⬝ᵥ ![b, b, 5] = _
  simp [dotProduct, Fin.sum_univ_succ]
  ring

/-- Profit optimality supplies both unit-cost inequalities. -/
theorem linearExample_unit_costs {b : ℝ} {hb : 0 ≤ b} {owner : Fin 2 → Fin 2} {p x z}
    (hw : WalrasianEquilibrium (linearExampleEconomy b hb owner) p x z) :
    3 * p 0 ≤ p 2 ∧ 4 * p 1 ≤ p 2 := by
  have h0 := hw.firm_optimal 0 ![3, 0, -1] (by norm_num [linearExampleEconomy,
    twoFirmEconomy, linearExampleTechnology])
  have h1 := hw.firm_optimal 1 ![0, 4, -1] (by norm_num [linearExampleEconomy,
    twoFirmEconomy, linearExampleTechnology])
  rw [linearExample_profits hw] at h0 h1
  norm_num [dotProduct, Fin.sum_univ_succ] at h0 h1
  constructor <;> linarith

/-- Consumers' primitive optimality gives the share demands at their common wealth. -/
theorem linearExample_consumer_demand {b : ℝ} {hb : 0 ≤ b} {owner : Fin 2 → Fin 2} {p x z}
    (hw : WalrasianEquilibrium (linearExampleEconomy b hb owner) p x z) (h : Fin 2) :
    x h = twoOutputDemand (productionUtilityWeight h) p (b * p 0 + b * p 1 + 5 * p 2) := by
  have hh := twoFirm_equilibrium_demand hw (linearExample_prices hw)
    (h := h) (by norm_num [linearExampleEndowment])
  change x h = twoOutputDemand (productionUtilityWeight h) p
    (wealth (linearExampleEconomy b hb owner) p z h) at hh
  rwa [linearExample_wealth hw] at hh

/-- Exact expenditure exhaustion implies exact clearing at positive prices.
This elementary version requires no separate local-insatiability hypothesis. -/
theorem exact_clearing_of_exhaustion {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}
    {E : Economy H F k} {p x z} (hw : WalrasianEquilibrium E p x z)
    (hp : ∀ i, 0 < p i) (hs : ∀ h, p ⬝ᵥ x h = wealth E p z h) (i : Fin k) :
    (∑ h, x h i) = (∑ h, E.endowment h i) + ∑ f, z f i := by
  have hval : p ⬝ᵥ excessSupply E x z = 0 := by
    rw [value_excessSupply]
    simp only [hs]
    rw [aggregate_wealth]
    ring
  have hz : p i * excessSupply E x z i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (hp j).le (excessSupply_nonneg hw j))).mp hval i (Finset.mem_univ _)
  have hh := (mul_eq_zero.mp hz).resolve_left (hp i).ne'
  exact (sub_eq_zero.mp hh).symm

/-- The linear examples' share demands exhaust wealth and therefore clear every good exactly. -/
theorem linearExample_exact_clearing {b : ℝ} {hb : 0 ≤ b} {owner : Fin 2 → Fin 2} {p x z}
    (hw : WalrasianEquilibrium (linearExampleEconomy b hb owner) p x z) (i : Fin 3) :
    x 0 i + x 1 i = 2 * linearExampleEndowment b 0 i + z 0 i + z 1 i := by
  have hh := exact_clearing_of_exhaustion hw (linearExample_prices hw) (fun h => by
    rw [linearExample_consumer_demand hw, twoOutputDemand_budget (linearExample_prices hw),
      linearExample_wealth hw]) i
  simpa [linearExampleEconomy, twoFirmEconomy, Fin.sum_univ_two, linearExampleEndowment,
    two_mul, add_assoc] using hh

end Kreps.GeneralEquilibrium
