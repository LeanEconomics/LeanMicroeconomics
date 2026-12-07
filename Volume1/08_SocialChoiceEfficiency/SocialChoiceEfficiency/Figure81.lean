/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.Pareto
import SocialChoiceEfficiency.Aggregation
import Mathlib.Tactic.FinCases

/-!
# Figure 8.1 and sequential selection

Kreps I, pp. 176–177. The figure supplies ordinal comparisons rather than numerical
coordinates. The coordinates here preserve every comparison and equality in the
six-state picture; indices `0,...,5` represent printed states `x₁,...,x₆`.
The whole dominance relation, frontier and both sequential orders are checked.
-/

namespace Kreps.SocialChoiceEfficiency

/-- An ordinally faithful numerical realization of all six plotted utility imputations. -/
def Figure81Utility (x : Fin 6) (h : Fin 2) : ℝ :=
  ![![1, 2], ![2, 4], ![4, 4], ![3, 0], ![5, 3], ![6, 1]] x h

/-- The two represented household rankings in Figure 8.1. -/
def Figure81Pref (h : Fin 2) : Fin 6 → Fin 6 → Prop :=
  UtilityPref (fun x => Figure81Utility x h)

/-- The exact seven dominance pairs described by the plotted six-state configuration. -/
theorem figure_8_1_dominance (x y : Fin 6) : ParetoDominates Figure81Pref x y ↔
    (y = 0 ∧ (x = 1 ∨ x = 2 ∨ x = 4)) ∨ (y = 1 ∧ x = 2) ∨
      (y = 3 ∧ (x = 2 ∨ x = 4 ∨ x = 5)) := by
  fin_cases x <;> fin_cases y <;>
    norm_num [ParetoDominates, Figure81Pref, Figure81Utility, UtilityPref, Strict,
      Fin.forall_fin_succ, Fin.exists_fin_succ]

/-- Exactly printed states `x₃`, `x₅` and `x₆` form the frontier. -/
theorem figure_8_1_frontier (x : Fin 6) : ParetoEfficient Figure81Pref Set.univ x ↔
    x = 2 ∨ x = 4 ∨ x = 5 := by
  simp only [ParetoEfficient, Set.mem_univ, true_and, figure_8_1_dominance]
  fin_cases x <;> simp [Fin.forall_fin_succ]

/-- Prioritizing household 1 then 2 selects printed `x₆`. -/
theorem figure_8_1_order12 :
    PrefChoice (Figure81Pref 1) (PrefChoice (Figure81Pref 0) Set.univ) = {5} := by
  ext x
  fin_cases x <;> norm_num [PrefChoice, Figure81Pref, Figure81Utility, UtilityPref,
    Fin.forall_fin_succ]

/-- Prioritizing household 2 then 1 selects printed `x₃`. -/
theorem figure_8_1_order21 :
    PrefChoice (Figure81Pref 0) (PrefChoice (Figure81Pref 1) Set.univ) = {2} := by
  ext x
  fin_cases x <;> norm_num [PrefChoice, Figure81Pref, Figure81Utility, UtilityPref,
    Fin.forall_fin_succ]

/-- The two possible priority orders both miss the efficient printed state `x₅`. -/
theorem figure_8_1_selection_misses : ParetoEfficient Figure81Pref Set.univ 4 ∧
    (4 : Fin 6) ∉ PrefChoice (Figure81Pref 1) (PrefChoice (Figure81Pref 0) Set.univ) ∪
      PrefChoice (Figure81Pref 0) (PrefChoice (Figure81Pref 1) Set.univ) := by
  rw [figure_8_1_frontier, figure_8_1_order12, figure_8_1_order21]
  norm_num

/-- Efficiency alone does not make an outcome preferable to an inefficient one for everyone. -/
theorem efficiency_does_not_rank_policies :
    ParetoEfficient Figure81Pref Set.univ 5 ∧ ¬ParetoEfficient Figure81Pref Set.univ 0 ∧
      Strict (Figure81Pref 0) 5 0 ∧ Strict (Figure81Pref 1) 0 5 := by
  rw [figure_8_1_frontier, figure_8_1_frontier]
  norm_num [Strict, Figure81Pref, Figure81Utility, UtilityPref]

/-- Pareto dominance and strict Pareto dominance are generally incomplete. -/
theorem pareto_not_complete_example :
    ¬ParetoDominates Figure81Pref 2 4 ∧ ¬ParetoDominates Figure81Pref 4 2 ∧
      ¬StrictlyParetoDominates Figure81Pref 2 4 ∧
      ¬StrictlyParetoDominates Figure81Pref 4 2 := by
  norm_num [figure_8_1_dominance, StrictlyParetoDominates, Strict, Figure81Pref,
    Figure81Utility, UtilityPref, Fin.forall_fin_succ]

end Kreps.SocialChoiceEfficiency
