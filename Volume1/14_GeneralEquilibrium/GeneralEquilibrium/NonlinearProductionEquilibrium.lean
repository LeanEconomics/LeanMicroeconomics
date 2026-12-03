/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.NonlinearProductionCandidate

/-!
# Complete answer to the nonlinear production exercise

Kreps I, Problem 14.5, p. 356. The explicit allocation and production plans form
an equilibrium; every equilibrium has those quantities and a positive rescaling
of the representative prices. Unlike the preceding constant-returns exercises,
reversing ownership changes production because the firms earn positive profits.
-/

namespace Kreps.GeneralEquilibrium

/-- The nonlinear representative satisfies every primitive equilibrium condition. -/
theorem nonlinearExample_representative_equilibrium (reverse : Bool) :
    WalrasianEquilibrium (nonlinearExampleEconomy reverse) (nonlinearExamplePrice reverse)
      (nonlinearExampleAllocation reverse) (nonlinearExampleProduction reverse) := by
  have hp := nonlinearExamplePrice_positive reverse
  have hw := nonlinearExample_representative_wealth_positive reverse
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [nonlinearExample_representative_demand]
    have ha := productionUtilityWeight_bounds h
    exact (twoOutputDemand_feasible ha.1 ha.2 hp (hw h)).1
  · intro h
    rw [nonlinearExample_representative_demand, twoOutputDemand_budget hp]
  · intro h y hy hb
    have ha := productionUtilityWeight_bounds h
    change twoOutputUtility (productionUtilityWeight h) y ≤
      twoOutputUtility (productionUtilityWeight h) (nonlinearExampleAllocation reverse h)
    rw [nonlinearExample_representative_demand]
    exact twoOutputDemand_optimal ha.1 ha.2 hp (hw h) hy hb
  · exact nonlinearExampleProduction_feasible reverse
  · exact fun f _ hy => nonlinearExampleProduction_optimal reverse f hy
  · intro i
    have hh := nonlinearExample_representative_clearing reverse i
    change (∑ h, nonlinearExampleAllocation reverse h i) ≤
      (∑ h, linearExampleEndowment 0 h i) + ∑ f, nonlinearExampleProduction reverse f i
    simpa [Fin.sum_univ_two, linearExampleEndowment, two_mul, add_assoc] using hh.le

/-- Every equilibrium has the displayed production plans and the derived positive price ray. -/
theorem nonlinearExample_price_production_unique {reverse : Bool} {p x z}
    (hw : WalrasianEquilibrium (nonlinearExampleEconomy reverse) p x z) :
    p = p 2 • nonlinearExamplePrice reverse ∧ z = nonlinearExampleProduction reverse := by
  obtain ⟨r, s, hr, hs, hp0, hp1, hz0, hz1⟩ := nonlinearExample_production hw
  obtain ⟨rfl, rfl⟩ := nonlinearExample_roots_unique hw hr hs hp0 hp1 hz0 hz1
  constructor
  · funext i
    fin_cases i
    · exact hp0
    · exact hp1
    · simp [nonlinearExamplePrice]
  · funext f
    fin_cases f
    · exact hz0
    · exact hz1

/-- Equilibrium consumption is unique even before prices have been normalized. -/
theorem nonlinearExample_allocation_unique {reverse : Bool} {p x z}
    (hw : WalrasianEquilibrium (nonlinearExampleEconomy reverse) p x z) :
    x = nonlinearExampleAllocation reverse := by
  have hp2 := nonlinearExample_prices hw 2
  obtain ⟨hp, hz⟩ := nonlinearExample_price_production_unique hw
  have hn := proposition_14_4a hw (inv_pos.mpr hp2)
  have hnprice : (p 2)⁻¹ • p = nonlinearExamplePrice reverse := by
    calc
      (p 2)⁻¹ • p = (p 2)⁻¹ • (p 2 • nonlinearExamplePrice reverse) := congrArg _ hp
      _ = nonlinearExamplePrice reverse := by rw [smul_smul, inv_mul_cancel₀ hp2.ne', one_smul]
  rw [hnprice, hz] at hn
  funext h
  rw [nonlinearExample_consumer_demand hn, nonlinearExample_representative_demand]

/-- All equilibria of the nonlinear economy, including every positive price rescaling. -/
theorem nonlinearExample_equilibrium_iff (reverse : Bool) (p : Fin 3 → ℝ)
    (x z : Fin 2 → Fin 3 → ℝ) :
    WalrasianEquilibrium (nonlinearExampleEconomy reverse) p x z ↔
      ∃ t : ℝ, 0 < t ∧ p = t • nonlinearExamplePrice reverse ∧
        x = nonlinearExampleAllocation reverse ∧ z = nonlinearExampleProduction reverse := by
  constructor
  · intro hw
    have hh := nonlinearExample_price_production_unique hw
    exact ⟨p 2, nonlinearExample_prices hw 2, hh.1,
      nonlinearExample_allocation_unique hw, hh.2⟩
  · rintro ⟨t, ht, rfl, rfl, rfl⟩
    exact proposition_14_4a (nonlinearExample_representative_equilibrium reverse) ht

/-- **Problem 14.5:** exact global equilibria for the original and the reversed ownership.
The definitions display all quantities; their input powers are respectively
`95/27,175/27` and `85/24,155/24`, with actual cube and square roots. -/
theorem problem_14_5 (reverse : Bool) (p : Fin 3 → ℝ) (x z : Fin 2 → Fin 3 → ℝ) :
    WalrasianEquilibrium (nonlinearExampleEconomy reverse) p x z ↔
      ∃ t : ℝ, 0 < t ∧ p = t • nonlinearExamplePrice reverse ∧
        x = nonlinearExampleAllocation reverse ∧ z = nonlinearExampleProduction reverse :=
  nonlinearExample_equilibrium_iff reverse p x z

/-- Reversing ownership changes equilibrium production in the nonlinear exercise. -/
theorem nonlinearExample_ownership_changes_production :
    nonlinearExampleProduction true ≠ nonlinearExampleProduction false := by
  intro he
  have hh := congrFun (congrFun he 0) 2
  change -nonlinearFirstRoot true ^ 3 = -nonlinearFirstRoot false ^ 3 at hh
  rw [(nonlinear_roots true).2.2.1, (nonlinear_roots false).2.2.1] at hh
  norm_num [nonlinearFirstInput] at hh

end Kreps.GeneralEquilibrium
