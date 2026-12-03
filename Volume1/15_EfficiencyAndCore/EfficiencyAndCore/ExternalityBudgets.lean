/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.LogBudgetKKT
import EfficiencyAndCore.ExternalityBoundary

/-!
# Arbitrary transfer prices in the literal Lindahl economy

Kreps I, Problem 15.11(c). Both consumers choose all four consumption coordinates.
No sign restrictions or zero irrelevant transfers are assumed in these budget reductions.
-/

namespace Kreps.EfficiencyAndCore.ExternalityExample

/-- Put the full allocation in the order Alice good 1, Alice good 2, Bob good 1, Bob good 2. -/
def flatten (x : Fin 2 → Fin 2 → ℝ) : Fin 4 → ℝ := ![x 0 0, x 0 1, x 1 0, x 1 1]

/-- Reconstruct the full allocation from its four consumption coordinates. -/
def unflatten (y : Fin 4 → ℝ) : Fin 2 → Fin 2 → ℝ := ![![y 0, y 1], ![y 2, y 3]]

/-- Alice ignores both coordinates of Bob's bundle. -/
def aliceWeights : Fin 4 → ℝ := ![1, 1, 0, 0]

/-- Bob's additional half-weight falls on Alice's first good only. -/
noncomputable def bobWeights : Fin 4 → ℝ := ![1 / 2, 0, 1, 1]

/-- Alice's four effective prices at normalized ordinary prices `(1,p)`. -/
def alicePrices (p : ℝ) (r : Fin 2 → Fin 2 → Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![1 + r 0 1 0, p + r 0 1 1, -r 1 0 0, -r 1 0 1]

/-- Bob's effective prices include his proposed transfers from Alice. -/
def bobPrices (p : ℝ) (r : Fin 2 → Fin 2 → Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![-r 0 1 0, -r 0 1 1, 1 + r 1 0 0, p + r 1 0 1]

/-- Flattening and then reconstructing a plan changes nothing. -/
theorem unflatten_flatten (x : Fin 2 → Fin 2 → ℝ) : unflatten (flatten x) = x := by
  funext h i
  fin_cases h <;> fin_cases i <;> rfl

/-- The inverse coordinate conversion preserves all four entries. -/
theorem flatten_unflatten (y : Fin 4 → ℝ) : flatten (unflatten y) = y := by
  funext i
  fin_cases i <;> rfl

/-- Alice's literal utility is the four-coordinate logarithmic objective with zero Bob weights. -/
theorem alice_weightedLog (x : Fin 2 → Fin 2 → ℝ) :
    weightedLog aliceWeights (flatten x) = utility 0 x := by
  simp [weightedLog, aliceWeights, flatten, utility, ownUtility, Fin.sum_univ_succ]

/-- Bob's literal utility is the same objective with the printed externality half-weight. -/
theorem bob_weightedLog (x : Fin 2 → Fin 2 → ℝ) :
    weightedLog bobWeights (flatten x) = utility 1 x := by
  simp [weightedLog, bobWeights, flatten, utility, ownUtility, Fin.sum_univ_succ]
  ring

/-- Alice's full printed budget with arbitrary bilateral transfer prices. -/
theorem alice_general_balance (p r) (v : ActivityPlan (Fin 2) Empty 2) :
    lindahlBalance economy ![1, p] Empty.elim r 0 v = alicePrices p r ⬝ᵥ flatten v.1 - 4 := by
  simp [lindahlBalance, economy, alicePrices, flatten, dotProduct, Fin.sum_univ_succ]
  ring

/-- Bob's full printed budget with arbitrary bilateral transfer prices. -/
theorem bob_general_balance (p r) (v : ActivityPlan (Fin 2) Empty 2) :
    lindahlBalance economy ![1, p] Empty.elim r 1 v = bobPrices p r ⬝ᵥ flatten v.1 - 4 * p := by
  simp [lindahlBalance, economy, bobPrices, flatten, dotProduct, Fin.sum_univ_succ]
  ring

/-- Every nonnegative vector corresponds to an individually admissible full activity plan. -/
theorem unflatten_admissible {y : Fin 4 → ℝ} (hy : ∀ i, 0 ≤ y i) :
    (unflatten y, Empty.elim) ∈ AdmissiblePlan economy := by
  refine ⟨?_, fun f => nomatch f⟩
  intro h i
  fin_cases h <;> fin_cases i <;> exact hy _

/-- Equilibrium full-plan optimality gives two genuine four-coordinate logarithmic problems. -/
theorem lindahl_log_optimization {p r x}
    (he : LindahlEquilibrium economy planUtility ![1, p] Empty.elim r (x, Empty.elim)) :
    (∀ i, 0 ≤ flatten x i) ∧
      (alicePrices p r ⬝ᵥ flatten x ≤ 4) ∧
      (bobPrices p r ⬝ᵥ flatten x ≤ 4 * p) ∧
      (∀ y, (∀ i, 0 ≤ y i) → alicePrices p r ⬝ᵥ y ≤ 4 →
        weightedLog aliceWeights y ≤ weightedLog aliceWeights (flatten x)) ∧
      (∀ y, (∀ i, 0 ≤ y i) → bobPrices p r ⬝ᵥ y ≤ 4 * p →
        weightedLog bobWeights y ≤ weightedLog bobWeights (flatten x)) := by
  have hA := he.budget 0
  have hB := he.budget 1
  rw [alice_general_balance] at hA
  rw [bob_general_balance] at hB
  refine ⟨?_, by linarith, by linarith, ?_, ?_⟩
  · intro i; fin_cases i <;> exact he.feasible.1.1 _ _
  · intro y hy hb
    have hh := he.optimal 0 (unflatten y, Empty.elim) (unflatten_admissible hy)
      (by rw [alice_general_balance, flatten_unflatten]; linarith)
    change utility 0 (unflatten y) ≤ utility 0 x at hh
    rw [← alice_weightedLog, ← alice_weightedLog, flatten_unflatten] at hh
    exact hh
  · intro y hy hb
    have hh := he.optimal 1 (unflatten y, Empty.elim) (unflatten_admissible hy)
      (by rw [bob_general_balance, flatten_unflatten]; linarith)
    change utility 1 (unflatten y) ≤ utility 1 x at hh
    rw [← bob_weightedLog, ← bob_weightedLog, flatten_unflatten] at hh
    exact hh

end Kreps.EfficiencyAndCore.ExternalityExample
