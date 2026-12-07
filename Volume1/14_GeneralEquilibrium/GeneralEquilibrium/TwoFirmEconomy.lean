/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.TwoOutputDemand

/-!
# Common primitives of the literal production exercises

Kreps I, Problems 14.3--14.5, pp. 355--356. Two consumers own two firms, with
continuous Cobb-Douglas representations of the source's logarithmic preferences.
Price positivity and output interiority are derived from primitive technology,
endowments and optimality, rather than imposed on an equilibrium definition.
-/

namespace Kreps.GeneralEquilibrium

/-- Alice's first-good weight is `0.4`; Bob's is `0.5`. -/
noncomputable def productionUtilityWeight (h : Fin 2) : ℝ := if h = 0 then 2 / 5 else 1 / 2

/-- Both output weights are strictly between zero and one. -/
theorem productionUtilityWeight_bounds (h : Fin 2) :
    0 < productionUtilityWeight h ∧ productionUtilityWeight h < 1 := by
  fin_cases h <;> norm_num [productionUtilityWeight]

/-- The native economy for two technologies, endowments and a whole-firm owner assignment. -/
noncomputable def twoFirmEconomy (Z : Fin 2 → Set (Fin 3 → ℝ))
    (hZ : ∀ f, 0 ∈ Z f) (e : Fin 2 → Fin 3 → ℝ) (he : ∀ h, 0 ≤ e h)
    (owner : Fin 2 → Fin 2) : Economy (Fin 2) (Fin 2) 3 where
  consumption := fun _ => Set.Ici 0
  utility := fun h => twoOutputUtility (productionUtilityWeight h)
  endowment := e
  endowment_mem := he
  production := Z
  production_nonempty := fun f => ⟨0, hZ f⟩
  share := fun h f => if h = owner f then 1 else 0
  share_nonneg := fun h f => by split_ifs <;> norm_num
  share_sum := fun f => by simp

/-- A production input can be increased to raise one specified output while fixing the rest. -/
def ProductiveInputFor (Z : Set (Fin 3 → ℝ)) (j : Fin 3) : Prop :=
  ∀ y ∈ Z, ∃ y' ∈ Z, 0 < y' j - y j ∧ y' 2 - y 2 < 0 ∧
    ∀ l, l ≠ j → l ≠ 2 → y' l = y l

variable {Z : Fin 2 → Set (Fin 3 → ℝ)} {hZ : ∀ f, 0 ∈ Z f}
  {e : Fin 2 → Fin 3 → ℝ} {he : ∀ h, 0 ≤ e h} {owner : Fin 2 → Fin 2}

/-- Every equilibrium price in the production examples is nonnegative. -/
theorem twoFirm_prices_nonnegative {p x z}
    (hw : WalrasianEquilibrium (twoFirmEconomy Z hZ e he owner) p x z) : ∀ i, 0 ≤ p i := by
  have ha := productionUtilityWeight_bounds 0
  exact proposition_14_4d_consumer hw (h := 0) rfl
    (twoOutputUtility_insatiable ha.1 ha.2) (twoOutputUtility_monotone ha.1 ha.2)

/-- Global insatiability excludes the identically zero equilibrium price. -/
theorem twoFirm_prices_nonzero {p x z}
    (hw : WalrasianEquilibrium (twoFirmEconomy Z hZ e he owner) p x z) : p ≠ 0 := by
  have ha := productionUtilityWeight_bounds 0
  exact proposition_14_4c hw (h := 0) (twoOutputUtility_insatiable ha.1 ha.2)

/-- The productive input has a positive equilibrium price, even before output-price positivity. -/
theorem twoFirm_input_price_positive {p x z}
    (hw : WalrasianEquilibrium (twoFirmEconomy Z hZ e he owner) p x z)
    (h0 : ProductiveInputFor (Z 0) 0) (h1 : ProductiveInputFor (Z 1) 1) : 0 < p 2 := by
  have hp := twoFirm_prices_nonnegative hw
  by_cases hp0 : 0 < p 0
  · exact proposition_14_5_part2 hw (f := 0) (by decide) hp0 h0
  by_cases hp1 : 0 < p 1
  · exact proposition_14_5_part2 hw (f := 1) (by decide) hp1 h1
  by_contra hp2
  apply twoFirm_prices_nonzero hw
  funext i
  fin_cases i
  · exact le_antisymm (le_of_not_gt hp0) (hp 0)
  · exact le_antisymm (le_of_not_gt hp1) (hp 1)
  · exact le_antisymm (le_of_not_gt hp2) (hp 2)

/-- Positive input endowment gives positive equilibrium wealth when the input price is positive. -/
theorem twoFirm_wealth_positive {p x z}
    (hw : WalrasianEquilibrium (twoFirmEconomy Z hZ e he owner) p x z)
    (hp2 : 0 < p 2) {h : Fin 2} (he2 : 0 < e h 2) :
    0 < wealth (twoFirmEconomy Z hZ e he owner) p z h := by
  have hp := twoFirm_prices_nonnegative hw
  have hpart : p 2 * e h 2 ≤ p ⬝ᵥ e h := Finset.single_le_sum
    (fun i _ => mul_nonneg (hp i) (he h i)) (Finset.mem_univ _)
  have hb := endowment_affordable hw hZ h
  exact (mul_pos hp2 he2).trans_le (hpart.trans hb)

/-- Positive wealth excludes zero consumption of either output at every equilibrium. -/
theorem twoFirm_outputs_positive {p x z}
    (hw : WalrasianEquilibrium (twoFirmEconomy Z hZ e he owner) p x z)
    (hp2 : 0 < p 2) {h : Fin 2} (he2 : 0 < e h 2) : 0 < x h 0 ∧ 0 < x h 1 := by
  have ha := productionUtilityWeight_bounds h
  have hp := twoFirm_prices_nonnegative hw
  exact twoOutput_optimizer_positive ha.1 ha.2 (hp 0) (hp 1)
    (twoFirm_wealth_positive hw hp2 he2) (hw.consumption_mem h) (hw.consumer_optimal h)

/-- A positive output bundle makes a nonpositively priced output incompatible with optimality. -/
theorem twoFirm_output_prices_positive {p x z}
    (hw : WalrasianEquilibrium (twoFirmEconomy Z hZ e he owner) p x z)
    (hp2 : 0 < p 2) (he2 : 0 < e 0 2) : 0 < p 0 ∧ 0 < p 1 := by
  have ha := productionUtilityWeight_bounds 0
  have hx := hw.consumption_mem 0
  have hxpos := twoFirm_outputs_positive hw hp2 he2
  have hmem (j : Fin 3) : x 0 + Pi.single j 1 ∈
      (twoFirmEconomy Z hZ e he owner).consumption 0 := by
    intro i
    change 0 ≤ x 0 i + (Pi.single j (1 : ℝ) : Fin 3 → ℝ) i
    exact add_nonneg (hx i) (by by_cases hi : i = j <;> simp [hi])
  have hbudget (j : Fin 3) (hj : p j ≤ 0) :
      p ⬝ᵥ (x 0 + Pi.single j 1) ≤ wealth (twoFirmEconomy Z hZ e he owner) p z 0 := by
    rw [dotProduct_add, dotProduct_single, mul_one]
    exact (add_le_of_nonpos_right hj).trans (hw.budget 0)
  constructor
  · by_contra hn
    have hh := hw.consumer_optimal 0 _ (hmem 0) (hbudget 0 (le_of_not_gt hn))
    exact not_lt_of_ge hh (twoOutputUtility_raise_first ha.1 hxpos.1.le hxpos.2 zero_lt_one)
  · by_contra hn
    have hh := hw.consumer_optimal 0 _ (hmem 1) (hbudget 1 (le_of_not_gt hn))
    exact not_lt_of_ge hh (twoOutputUtility_raise_second ha.2 hxpos.1 hxpos.2.le zero_lt_one)

/-- Primitive input productivity and a positive input endowment force all three prices positive. -/
theorem twoFirm_prices_positive {p x z}
    (hw : WalrasianEquilibrium (twoFirmEconomy Z hZ e he owner) p x z)
    (h0 : ProductiveInputFor (Z 0) 0) (h1 : ProductiveInputFor (Z 1) 1)
    (he2 : 0 < e 0 2) : ∀ i, 0 < p i := by
  have hp2 := twoFirm_input_price_positive hw h0 h1
  have hpp := twoFirm_output_prices_positive hw hp2 he2
  intro i
  fin_cases i
  · exact hpp.1
  · exact hpp.2
  · exact hp2

/-- Once prices are derived positive, primitive consumer optimization gives the unique demands. -/
theorem twoFirm_equilibrium_demand {p x z}
    (hw : WalrasianEquilibrium (twoFirmEconomy Z hZ e he owner) p x z)
    (hp : ∀ i, 0 < p i) {h : Fin 2} (he2 : 0 < e h 2) :
    x h = twoOutputDemand (productionUtilityWeight h) p
      (wealth (twoFirmEconomy Z hZ e he owner) p z h) := by
  have ha := productionUtilityWeight_bounds h
  exact twoOutputDemand_unique ha.1 ha.2 hp (twoFirm_wealth_positive hw (hp 2) he2)
    (hw.consumption_mem h) (hw.budget h) (hw.consumer_optimal h)

end Kreps.GeneralEquilibrium
