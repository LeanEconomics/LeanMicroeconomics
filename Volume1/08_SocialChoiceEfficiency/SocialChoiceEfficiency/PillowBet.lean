/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.Syndicates
import Mathlib.Tactic.FinCases

/-!
# The literal pillow bet as an ex ante Pareto improvement

Kreps I, pp. 193–194. State 0 is natural down and state 1 artificial filler;
household 0 is Bob and household 1 Joe. The two subjective assessments make
both people strictly prefer the bet, while each realized state destroys 50 dollars.
-/

namespace Kreps.SocialChoiceEfficiency

/-- The state-contingent net monetary gains after paying for the destroyed pillow. -/
def PillowBet : SyndicateAllocation (Fin 2) (Fin 2) := ![![-100, 50], ![150, -200]]

/-- Bob assigns probability 1/5 to natural down, whereas Joe assigns 9/10. -/
noncomputable def PillowBeliefs (h s : Fin 2) : ℝ := ![![1 / 5, 4 / 5], ![9 / 10, 1 / 10]] h s

/-- The literal subjective assessments are strictly positive probability distributions. -/
theorem pillow_probabilities : (∀ h s, 0 < PillowBeliefs h s) ∧
    ∀ h, (∑ s, PillowBeliefs h s) = 1 := by
  constructor
  · intro h s
    fin_cases h <;> fin_cases s <;> norm_num [PillowBeliefs]
  · intro h
    fin_cases h <;> norm_num [PillowBeliefs, Fin.sum_univ_two]

/-- Under risk-neutral subjective utility, the bet strictly Pareto dominates doing nothing. -/
theorem pillow_ex_ante_pareto :
    StrictlyParetoDominates
      (fun h => UtilityPref (SyndicateUtility (fun _ x => x) PillowBeliefs h)) PillowBet 0 := by
  intro h
  fin_cases h <;> norm_num [Strict, UtilityPref, SyndicateUtility, Fin.sum_univ_two,
    PillowBet, PillowBeliefs]

/-- Both available actions satisfy the zero-resource bound; the bet wastes resources. -/
theorem pillow_feasible_and_cost :
    PillowBet ∈ SyndicateResources (fun _ => 0) ∧
      (0 : SyndicateAllocation (Fin 2) (Fin 2)) ∈ SyndicateResources (fun _ => 0) ∧
      ∀ s, (∑ h, PillowBet s h) = -50 := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    fin_cases s <;> norm_num [PillowBet, Fin.sum_univ_two]
  · intro s
    simp
  · intro s
    fin_cases s <;> norm_num [PillowBet, Fin.sum_univ_two]

end Kreps.SocialChoiceEfficiency
