/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import MWGMechanismDesign.GibbardSatterthwaite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# The fixed-price rule for bilateral trade

Börgers, *An Introduction to the Theory of Mechanism Design*, p. 151: on the domain of quasi-linear
preferences there are simple rules that are dominant strategy incentive-compatible and not
dictatorial, such as the fixed-price rule for bilateral trade.

An alternative is `none` (no trade) or `some t` (trade at the price `t`). The seller (agent 0) and
the buyer (agent 1) have values `θ 0` and `θ 1` for the good, and utility is linear in money.
-/

namespace Borgers.VotingInterdependence

/-- Utility from no trade or from trade at a price, for the seller (agent 0) and the buyer (agent
1) with value `v`. -/
def tradeUtility (i : Fin 2) (x : Option ℝ) (v : ℝ) : ℝ :=
  x.elim 0 fun t => if i = 0 then t - v else v - t

/-- Trade takes place at the price `p` if both agents want it. -/
noncomputable def fixedPriceRule (p : ℝ) (θ : Fin 2 → ℝ) : Option ℝ :=
  if θ 0 ≤ p ∧ p ≤ θ 1 then some p else none

/-- **The fixed-price rule** (Börgers, p. 151) is dominant strategy incentive-compatible and not
dictatorial: no agent always gets his or her best alternative among those that can occur, `none`
and `some p`. In particular the rule is not dictatorial in the sense of Definition 8.3. -/
theorem claim_8_3_fixed_price (p : ℝ) :
    MWG.MechanismDesign.StrategyProof (Θ := fun _ : Fin 2 => ℝ) tradeUtility (fixedPriceRule p) ∧
      Set.range (fixedPriceRule p) = {none, some p} ∧
      (¬ ∃ i : Fin 2, ∀ θ : Fin 2 → ℝ, ∀ y ∈ Set.range (fixedPriceRule p),
        tradeUtility i y (θ i) ≤ tradeUtility i (fixedPriceRule p θ) (θ i)) ∧
      ¬ MWG.MechanismDesign.Dictatorial (Θ := fun _ : Fin 2 => ℝ) tradeUtility
        (fixedPriceRule p) := by
  have hno : fixedPriceRule p ![p + 1, p + 1] = none := by simp [fixedPriceRule]
  have hno' : fixedPriceRule p ![p - 1, p - 1] = none := by simp [fixedPriceRule]
  have hyes : fixedPriceRule p ![p, p] = some p := by simp [fixedPriceRule]
  have hdict : ¬ ∃ i : Fin 2, ∀ θ : Fin 2 → ℝ, ∀ y ∈ Set.range (fixedPriceRule p),
      tradeUtility i y (θ i) ≤ tradeUtility i (fixedPriceRule p θ) (θ i) := by
    rintro ⟨i, hi⟩
    fin_cases i
    · have := hi ![p - 1, p - 1] (some p) ⟨_, hyes⟩
      rw [hno'] at this
      simp [tradeUtility] at this
      linarith
    · have := hi ![p + 1, p + 1] (some p) ⟨_, hyes⟩
      rw [hno] at this
      simp [tradeUtility] at this
      linarith
  refine ⟨fun i θ v => ?_, ?_, hdict, fun ⟨i, hi⟩ => hdict ⟨i, fun θ y _ => hi θ y⟩⟩
  · fin_cases i <;>
      simp only [fixedPriceRule, tradeUtility, Fin.zero_eta, Fin.mk_one, Function.update_self,
        ne_eq, one_ne_zero, zero_ne_one, not_false_eq_true, Function.update_of_ne, ↓reduceIte] <;>
      split_ifs with h1 h2 h2 <;> simp only [Option.elim_some, Option.elim_none, le_refl] <;>
      by_contra hc <;> push Not at hc
    · exact h2 ⟨by linarith, h1.2⟩
    · linarith [h2.1]
    · exact h2 ⟨h1.1, by linarith⟩
    · linarith [h2.2]
  · ext x
    constructor
    · rintro ⟨θ, rfl⟩
      unfold fixedPriceRule
      split_ifs <;> simp
    · rintro (rfl | rfl)
      · exact ⟨_, hno⟩
      · exact ⟨_, hyes⟩

end Borgers.VotingInterdependence
