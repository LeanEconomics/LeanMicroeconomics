/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.LogSupport

/-!
# The literal logarithmic externality economy

Kreps I, Problem 15.11, p. 385. Alice owns `(4,0)`, Bob owns `(0,4)`, and Bob receives
the additional utility `0.5 log(1 + Alice's first-good consumption)`.
-/

namespace Kreps.EfficiencyAndCore.ExternalityExample

open Kreps.EfficiencyAndCore.GeneralEquilibrium Kreps.EfficiencyAndCore.ConsumerChoice

/-- Own-consumption logarithmic utility, common to Alice and Bob. -/
noncomputable def ownUtility (x : Fin 2 → ℝ) : ℝ :=
  Real.log (x 0 + 1) + Real.log (x 1 + 1)

/-- The exchange primitives; the external term is specified separately on full activity plans. -/
noncomputable def economy : Economy (Fin 2) Empty 2 where
  consumption := fun _ => nonnegOrthant 2
  utility := fun _ => ownUtility
  endowment := ![![4, 0], ![0, 4]]
  endowment_mem := by intro h i; fin_cases h <;> fin_cases i <;> norm_num
  production := Empty.elim
  production_nonempty := fun f => nomatch f
  share := fun _ => Empty.elim
  share_nonneg := fun _ f => nomatch f
  share_sum := fun f => nomatch f

/-- The exact full-allocation utility functions in the exercise. -/
noncomputable def utility (h : Fin 2) (x : Fin 2 → Fin 2 → ℝ) : ℝ :=
  ownUtility (x h) + if h = 1 then (1 / 2) * Real.log (x 0 0 + 1) else 0

/-- Full activity-plan utility, in the chapter's Lindahl interface. -/
noncomputable def planUtility (h : Fin 2) (v : ActivityPlan (Fin 2) Empty 2) : ℝ :=
  utility h v.1

/-- The only economically relevant consumer transfer: Alice pays Bob `r` per unit of good 1. -/
def transfers (r : ℝ) (h j : Fin 2) : Fin 2 → ℝ :=
  if h = 0 ∧ j = 1 then ![r, 0] else 0

/-- Alice's literal Lindahl budget, with the first ordinary price normalized to one. -/
theorem alice_balance (p r : ℝ) (v : ActivityPlan (Fin 2) Empty 2) :
    lindahlBalance economy ![1, p] Empty.elim (transfers r) 0 v =
      (1 + r) * v.1 0 0 + p * v.1 0 1 - 4 := by
  simp [lindahlBalance, economy, transfers, dotProduct, Fin.sum_univ_two]
  ring

/-- Bob's literal Lindahl budget; the transfer is evaluated at his proposed Alice consumption. -/
theorem bob_balance (p r : ℝ) (v : ActivityPlan (Fin 2) Empty 2) :
    lindahlBalance economy ![1, p] Empty.elim (transfers r) 1 v =
      v.1 1 0 + p * v.1 1 1 - 4 * p - r * v.1 0 0 := by
  simp [lindahlBalance, economy, transfers, dotProduct, Fin.sum_univ_two]
  ring

/-- An allocation with no disposal is specified by Alice's two coordinates. -/
def splitAllocation (a b : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![a, b], ![4 - a, 4 - b]]

/-- The split allocation is feasible exactly on the Edgeworth box `[0,4]²`. -/
theorem split_feasible {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 4)
    (hb : b ∈ Set.Icc (0 : ℝ) 4) :
    FeasiblePlan economy (splitAllocation a b, Empty.elim) := by
  refine ⟨⟨?_, fun f => nomatch f⟩, ?_⟩
  · intro h i
    fin_cases h <;> fin_cases i <;> simp [splitAllocation] <;> linarith [ha.1, ha.2, hb.1, hb.2]
  · intro i
    fin_cases i <;> simp [economy, splitAllocation, Fin.sum_univ_two]

/-- Taking the other consumer's bundle as fixed cancels Bob's external utility term. -/
theorem own_choice_comparison (h : Fin 2) (x : Fin 2 → Fin 2 → ℝ) (y : Fin 2 → ℝ) :
    utility h (Function.update x h y) ≤ utility h x ↔ ownUtility y ≤ ownUtility (x h) := by
  fin_cases h <;> simp [utility]

end Kreps.EfficiencyAndCore.ExternalityExample
