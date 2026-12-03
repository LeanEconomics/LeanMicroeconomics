/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.LinearProductionCharacterization

/-!
# Complete answers to the literal linear-production exercises

Kreps I, Problems 14.3--14.4, pp. 355--356. Every equilibrium and its positive
price rescalings are characterized. The result holds for every whole-firm owner
assignment, and therefore includes the requested reversal of shareholdings.
-/

namespace Kreps.GeneralEquilibrium

/-- The displayed production plans satisfy the two literal technologies. -/
theorem linearExampleProduction_feasible {b : ℝ} (hb : 0 ≤ b) (hb5 : b ≤ 5) (f : Fin 2) :
    linearExampleProduction b f ∈ linearExampleTechnology f := by
  fin_cases f <;> norm_num [linearExampleProduction, linearExampleTechnology]
  all_goals constructor <;> linarith

/-- At the representative prices both displayed firms earn exactly zero profit. -/
theorem linearExampleProduction_profit (b : ℝ) (f : Fin 2) :
    (![4, 3, 12] : Fin 3 → ℝ) ⬝ᵥ linearExampleProduction b f = 0 := by
  fin_cases f <;> norm_num [linearExampleProduction, dotProduct, Fin.sum_univ_succ] <;> ring

/-- Every feasible production plan has nonpositive profit at the representative prices. -/
theorem linearExampleProduction_optimal (f : Fin 2) {y : Fin 3 → ℝ}
    (hy : y ∈ linearExampleTechnology f) : (![4, 3, 12] : Fin 3 → ℝ) ⬝ᵥ y ≤ 0 := by
  fin_cases f
  · change y 1 = 0 ∧ y 2 ≤ 0 ∧ y 0 ≤ -3 * y 2 at hy
    norm_num [dotProduct, Fin.sum_univ_succ, hy.1]
    linarith [hy.2.2]
  · change y 0 = 0 ∧ y 2 ≤ 0 ∧ y 1 ≤ -4 * y 2 at hy
    norm_num [dotProduct, Fin.sum_univ_succ, hy.1]
    linarith [hy.2.2]

/-- Wealth at the displayed production plans equals the common endowment value. -/
theorem linearExample_representative_wealth {b : ℝ} (hb : 0 ≤ b)
    (owner : Fin 2 → Fin 2) (h : Fin 2) :
    wealth (linearExampleEconomy b hb owner) ![4, 3, 12] (linearExampleProduction b) h =
      7 * b + 60 := by
  simp only [wealth, linearExampleProduction_profit, mul_zero, Finset.sum_const_zero, add_zero]
  change (![4, 3, 12] : Fin 3 → ℝ) ⬝ᵥ ![b, b, 5] = _
  norm_num [dotProduct, Fin.sum_univ_succ]
  ring

/-- At representative prices the displayed allocation is exactly the global consumer demand. -/
theorem linearExample_representative_demand (b : ℝ) (h : Fin 2) :
    linearExampleAllocation b h =
      twoOutputDemand (productionUtilityWeight h) ![4, 3, 12] (7 * b + 60) := by
  funext i
  fin_cases h <;> fin_cases i <;>
    norm_num [linearExampleAllocation, twoOutputDemand, productionUtilityWeight] <;> ring

/-- The displayed consumption and production quantities exactly exhaust aggregate resources. -/
theorem linearExample_representative_clearing (b : ℝ) (i : Fin 3) :
    linearExampleAllocation b 0 i + linearExampleAllocation b 1 i =
      2 * linearExampleEndowment b 0 i +
        linearExampleProduction b 0 i + linearExampleProduction b 1 i := by
  fin_cases i <;> norm_num [linearExampleAllocation, linearExampleEndowment,
    linearExampleProduction] <;> ring

/-- The representative equilibrium satisfies all consumer and firm optimization clauses. -/
theorem linearExample_representative_equilibrium {b : ℝ} (hb : 0 ≤ b) (hb5 : b ≤ 5)
    (owner : Fin 2 → Fin 2) :
    WalrasianEquilibrium (linearExampleEconomy b hb owner) ![4, 3, 12]
      (linearExampleAllocation b) (linearExampleProduction b) := by
  have hp : ∀ i : Fin 3, 0 < (![4, 3, 12] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  have hw : 0 < 7 * b + 60 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [linearExample_representative_demand]
    have ha := productionUtilityWeight_bounds h
    exact (twoOutputDemand_feasible ha.1 ha.2 hp hw).1
  · intro h
    rw [linearExample_representative_demand, twoOutputDemand_budget hp,
      linearExample_representative_wealth]
  · intro h y hy hb'
    have ha := productionUtilityWeight_bounds h
    rw [linearExample_representative_wealth] at hb'
    change twoOutputUtility (productionUtilityWeight h) y ≤
      twoOutputUtility (productionUtilityWeight h) (linearExampleAllocation b h)
    rw [linearExample_representative_demand]
    exact twoOutputDemand_optimal ha.1 ha.2 hp hw hy hb'
  · exact linearExampleProduction_feasible hb hb5
  · intro f y hy
    rw [linearExampleProduction_profit]
    exact linearExampleProduction_optimal f hy
  · intro i
    have hh := linearExample_representative_clearing b i
    change (∑ h, linearExampleAllocation b h i) ≤
      (∑ h, linearExampleEndowment b h i) + ∑ f, linearExampleProduction b f i
    simpa [Fin.sum_univ_two, linearExampleEndowment, two_mul, add_assoc] using hh.le

/-- Every equilibrium in the family, with existence and all positive price scales included. -/
theorem linearExample_equilibrium_iff {b : ℝ} (hb : 0 ≤ b) (hb5 : b ≤ 5)
    (owner : Fin 2 → Fin 2) (p : Fin 3 → ℝ) (x z : Fin 2 → Fin 3 → ℝ) :
    WalrasianEquilibrium (linearExampleEconomy b hb owner) p x z ↔
      ∃ t : ℝ, 0 < t ∧ p = ![4 * t, 3 * t, 12 * t] ∧
        x = linearExampleAllocation b ∧ z = linearExampleProduction b := by
  constructor
  · intro hw
    obtain ⟨t, ht, hp⟩ := linearExample_price_ray hb5 hw
    exact ⟨t, ht, hp, linearExample_allocation_unique hb5 hw,
      linearExample_production_unique hb5 hw⟩
  · rintro ⟨t, ht, rfl, rfl, rfl⟩
    have hh := proposition_14_4a (linearExample_representative_equilibrium hb hb5 owner) ht
    convert hh using 1
    funext i
    fin_cases i <;> simp <;> ring

/-- Zero profits make every whole-firm ownership assignment give exactly the same equilibria. -/
theorem linearExample_ownership_invariant {b : ℝ} (hb : 0 ≤ b) (hb5 : b ≤ 5)
    (owner owner' : Fin 2 → Fin 2) (p : Fin 3 → ℝ) (x z : Fin 2 → Fin 3 → ℝ) :
    WalrasianEquilibrium (linearExampleEconomy b hb owner) p x z ↔
      WalrasianEquilibrium (linearExampleEconomy b hb owner') p x z := by
  rw [linearExample_equilibrium_iff hb hb5, linearExample_equilibrium_iff hb hb5]

/-- **Problem 14.3:** all equilibria for `(0,0,5)` endowments and either ownership assignment. -/
theorem problem_14_3 (owner : Fin 2 → Fin 2) (p : Fin 3 → ℝ)
    (x z : Fin 2 → Fin 3 → ℝ) :
    WalrasianEquilibrium (linearExampleEconomy 0 (by norm_num) owner) p x z ↔
      ∃ t : ℝ, 0 < t ∧ p = ![4 * t, 3 * t, 12 * t] ∧
        x = ![![6, 12, 0], ![15 / 2, 10, 0]] ∧
        z = ![![27 / 2, 0, -9 / 2], ![0, 22, -11 / 2]] := by
  have hx : linearExampleAllocation 0 = ![![6, 12, 0], ![15 / 2, 10, 0]] := by
    funext h i
    fin_cases h <;> fin_cases i <;> norm_num [linearExampleAllocation]
  have hz : linearExampleProduction 0 = ![![27 / 2, 0, -9 / 2], ![0, 22, -11 / 2]] := by
    funext f i
    fin_cases f <;> fin_cases i <;> norm_num [linearExampleProduction]
  simpa only [hx, hz] using linearExample_equilibrium_iff
    (b := 0) (by norm_num) (by norm_num) owner p x z

/-- **Problem 14.4:** all equilibria after both endowments change to `(5,5,5)`. -/
theorem problem_14_4 (owner : Fin 2 → Fin 2) (p : Fin 3 → ℝ)
    (x z : Fin 2 → Fin 3 → ℝ) :
    WalrasianEquilibrium (linearExampleEconomy 5 (by norm_num) owner) p x z ↔
      ∃ t : ℝ, 0 < t ∧ p = ![4 * t, 3 * t, 12 * t] ∧
        x = ![![19 / 2, 19, 0], ![95 / 8, 95 / 6, 0]] ∧
        z = ![![91 / 8, 0, -91 / 24], ![0, 149 / 6, -149 / 24]] := by
  have hx : linearExampleAllocation 5 = ![![19 / 2, 19, 0], ![95 / 8, 95 / 6, 0]] := by
    funext h i
    fin_cases h <;> fin_cases i <;> norm_num [linearExampleAllocation]
  have hz : linearExampleProduction 5 = ![![91 / 8, 0, -91 / 24], ![0, 149 / 6, -149 / 24]] := by
    funext f i
    fin_cases f <;> fin_cases i <;> norm_num [linearExampleProduction]
  simpa only [hx, hz] using linearExample_equilibrium_iff
    (b := 5) (by norm_num) (by norm_num) owner p x z

end Kreps.GeneralEquilibrium
