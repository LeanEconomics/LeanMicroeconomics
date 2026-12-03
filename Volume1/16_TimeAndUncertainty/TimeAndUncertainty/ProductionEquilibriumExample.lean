/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.ProductionEquilibriumCorrespondence
import TimeAndUncertainty.FirmFinancingExample

/-!
# Two financed production equilibria

Kreps I, §16.7, pp. 425–427, and Problem 16.15, p. 436. A concrete witness
extends the existing firm-financing examples to full production equilibria.
The same firm output (-1,2,2) and consumption (1,4,4) are supported by both
financing/dividend plans. This exercises the reverse equilibrium construction,
joint clearing, initial ownership, and retention of specified firm portfolios.
-/

namespace Kreps.TimeAndUncertainty
open Kreps.TimeAndUncertainty.GeneralEquilibrium

/-- State-price-weighted spot prices (1,1/2,1/2), in the existing stamped-commodity enumeration. -/
noncomputable def financingExamplePrice : Fin (Fintype.card (Fin 3 × Unit)) → ℝ :=
  relabelConsumption (fun n (_ : Unit) => ![1, (1 / 2 : ℝ), 1 / 2] n)

/-- The productive plan uses one unit initially and delivers two units in each terminal state. -/
noncomputable def financingExampleOutput : Fin (Fintype.card (Fin 3 × Unit)) → ℝ :=
  relabelConsumption (fun n (_ : Unit) => ![-1, (2 : ℝ), 2] n)

/-- One consumer owns one firm, has endowment two at each node, linear strictly increasing
utility, and technology consisting of inactivity or the specified productive plan. -/
noncomputable def financingExampleEconomy : Economy Unit Unit (Fintype.card (Fin 3 × Unit)) where
  consumption _ := Set.Ici 0
  utility _ v := financingExamplePrice ⬝ᵥ v
  endowment _ _ := 2
  endowment_mem _ := by intro i; norm_num
  production _ := {0, financingExampleOutput}
  production_nonempty _ := ⟨0, by simp⟩
  share _ _ := 1
  share_nonneg _ _ := by norm_num
  share_sum _ := by simp

/-- The productive plan earns present-value profit one. -/
theorem financingExample_profit : financingExamplePrice ⬝ᵥ financingExampleOutput = 1 := by
  rw [financingExamplePrice, financingExampleOutput, contingentValue_relabel]
  norm_num [contingentValue, dotProduct, Fin.sum_univ_succ]

/-- The original Chapter 14 equilibrium has production (-1,2,2), consumption (1,4,4), and prices
(1,1/2,1/2). -/
theorem financingExample_walrasian : WalrasianEquilibrium financingExampleEconomy
    financingExamplePrice (fun _ => (fun _ => 2) + financingExampleOutput)
    (fun _ => financingExampleOutput) := by
  have hw : wealth financingExampleEconomy financingExamplePrice
      (fun _ => financingExampleOutput) () =
        financingExamplePrice ⬝ᵥ ((fun _ => 2) + financingExampleOutput) := by
    simp [wealth, financingExampleEconomy, dotProduct_add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h i
    change 0 ≤ 2 + ![-1, (2 : ℝ), 2] (((stampedCommodity (Fin 3) Unit).symm i).1)
    generalize ((stampedCommodity (Fin 3) Unit).symm i).1 = n
    fin_cases n <;> norm_num
  · intro h
    cases h
    exact hw.ge
  · intro h v _ hb
    cases h
    change financingExamplePrice ⬝ᵥ v ≤ _
    rw [hw] at hb
    exact hb
  · intro f
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  · intro f v hv
    change v ∈ ({0, financingExampleOutput} : Set _) at hv
    rcases hv with rfl | hv
    · simpa only [dotProduct_zero, financingExample_profit] using (by norm_num : (0 : ℝ) ≤ 1)
    · exact le_of_eq (congrArg (fun w => financingExamplePrice ⬝ᵥ w)
        (Set.mem_singleton_iff.mp hv))
  · intro i
    simp [financingExampleEconomy]

/-- The example satisfies local insatiability on the full nonnegative consumption orthant. -/
theorem financingExample_lns (h : Unit) :
    LocallyInsatiableOn (financingExampleEconomy.consumption h)
      (financingExampleEconomy.utility h) := by
  intro v hv ε hε
  let w := v + (fun _ => ε / 2)
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i
    exact add_nonneg (hv i) (by positivity)
  · rw [dist_eq_norm]
    have he : w - v = fun _ => ε / 2 := by ext; simp [w]
    rw [he, pi_norm_const, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  · change financingExamplePrice ⬝ᵥ v < financingExamplePrice ⬝ᵥ w
    rw [show w = v + (fun _ => ε / 2) from rfl, dotProduct_add]
    apply lt_add_of_pos_right
    have hp : ∀ i, 0 < financingExamplePrice i := by
      intro i
      change 0 < ![1, (1 / 2 : ℝ), 1 / 2] (((stampedCommodity (Fin 3) Unit).symm i).1)
      generalize ((stampedCommodity (Fin 3) Unit).symm i).1 = n
      fin_cases n <;> norm_num
    exact Finset.sum_pos (fun i _ => mul_pos (hp i) (by positivity)) Finset.univ_nonempty

/-- Every specified book-clearing financing plan for the productive cash flow supports an actual
production EPPPE, with jointly clearing household portfolios and equity supply one. -/
theorem financingExample_equilibrium (d : Fin 3 → ℝ) (finance : Fin 3 → Fin 2 → ℝ)
    (hf : FirmBooksClear (twoStateBondArrow (1 / 2)) ![-1, 2, 2] d finance) :
    ∃ cons, ProductionEPPPE financingExampleEconomy twoTerminalTree
      (twoStateBondArrow (1 / 2)) (firmEquityMarket twoTerminalTree ![1, 1 / 2, 1 / 2]
        (fun (_ : Unit) => d)) ![1, 1 / 2, 1 / 2] (fun _ (_ : Unit) => 1)
      (fun _ => (fun _ => 2) + financingExampleOutput) (fun _ => financingExampleOutput)
      (fun _ => finance) cons (fun _ _ _ => 1) := by
  have hA : ![1, (1 / 2 : ℝ), 1 / 2] ∈ PricingVectors
      (transferSpace (twoStateBondArrow (1 / 2))) := by
    convert twoStateBondArrow_pricing (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) using 1
    norm_num
  have hcash : firmOperatingCash (fun _ (_ : Unit) => (1 : ℝ))
      (relabelConsumption.symm financingExampleOutput) = ![-1, 2, 2] := by
    funext n
    simp [financingExampleOutput, firmOperatingCash, dotProduct]
  have he : WalrasianEquilibrium financingExampleEconomy
      (relabelConsumption (fun n (_ : Unit) => ![1, (1 / 2 : ℝ), 1 / 2] n * 1))
      (fun _ => (fun _ => 2) + financingExampleOutput) (fun _ => financingExampleOutput) := by
    simpa only [mul_one, financingExamplePrice] using financingExample_walrasian
  obtain ⟨fin, cons, hnew⟩ := walrasian_to_productionEPPPE financingExampleEconomy
    twoTerminalTree (twoStateBondArrow (1 / 2)) ![1, 1 / 2, 1 / 2] (fun _ (_ : Unit) => 1)
    _ _ rfl hA (twoStateBondArrow_complete (by norm_num) (by norm_num))
    (by intros; norm_num) (fun _ => rfl) financingExample_lns he (fun _ => d)
    (fun _ => hf.2.1) (fun _ => by rw [hcash]; exact firmBooksClear_value hA hf)
  exact productionEPPPE_replace_finance financingExampleEconomy twoTerminalTree
    (twoStateBondArrow (1 / 2)) _ _ _ _ _ fin cons _ hnew (fun _ => finance)
    (fun _ => by rw [hcash]; exact hf)

/-- Both literal financing witnesses support the same production and consumption allocation:
borrowing one bond pays dividends (0,1,1), while borrowing two bonds and buying two Arrow
claims pays (0,2,0). -/
theorem financingExample_two_equilibria :
    (∃ cons, ProductionEPPPE financingExampleEconomy twoTerminalTree
      (twoStateBondArrow (1 / 2)) (firmEquityMarket twoTerminalTree ![1, 1 / 2, 1 / 2]
        (fun (_ : Unit) => ![0, 1, 1])) ![1, 1 / 2, 1 / 2] (fun _ (_ : Unit) => 1)
      (fun _ => (fun _ => 2) + financingExampleOutput) (fun _ => financingExampleOutput)
      (fun _ _ => ![-1, 0]) cons (fun _ _ _ => 1)) ∧
    (∃ cons, ProductionEPPPE financingExampleEconomy twoTerminalTree
      (twoStateBondArrow (1 / 2)) (firmEquityMarket twoTerminalTree ![1, 1 / 2, 1 / 2]
        (fun (_ : Unit) => ![0, 2, 0])) ![1, 1 / 2, 1 / 2] (fun _ (_ : Unit) => 1)
      (fun _ => (fun _ => 2) + financingExampleOutput) (fun _ => financingExampleOutput)
      (fun _ _ => ![-2, 2]) cons (fun _ _ _ => 1)) :=
  ⟨financingExample_equilibrium _ _ borrowing_finances_production,
    financingExample_equilibrium _ _ state_debt_finances_production⟩

end Kreps.TimeAndUncertainty
