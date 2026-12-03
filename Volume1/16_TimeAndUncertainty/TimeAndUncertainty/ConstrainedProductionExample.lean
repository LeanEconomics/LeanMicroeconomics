/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.ConstrainedProduction

/-!
# A productive equilibrium in a proper commodity subspace

Kreps I, Problem 16.13, p. 436. A concrete witness verifies that the production
extension applies beyond exchange economies or complete commodity markets.
There are two goods, one consumer and one firm. Only the first good trades.
The firm produces one unit, the consumer owns the firm and consumes (2,1) from
endowment (1,1). The market subspace is nonzero and proper. Equilibrium,
nonnegative prices and constrained local insatiability are proved explicitly.
-/

namespace Kreps.TimeAndUncertainty

open Kreps.TimeAndUncertainty.GeneralEquilibrium

/-- A nonzero proper market subspace: only the first of two commodities can be traded or
produced. -/
def constrainedExampleSubspace : Submodule ℝ (Fin 2 → ℝ) where
  carrier := {v | v 1 = 0}
  zero_mem' := rfl
  add_mem' hv hw := by simp_all
  smul_mem' a v hv := by simp_all

/-- One consumer, one firm, endowment (1,1), increasing linear utility, full ownership, and
production up to one unit of the first good. -/
def constrainedExampleEconomy : Economy Unit Unit 2 where
  consumption _ := {x | ∀ i, 0 ≤ x i}
  utility _ x := x 0 + x 1
  endowment _ := ![1, 1]
  endowment_mem _ i := by fin_cases i <;> norm_num
  production _ := {v | 0 ≤ v 0 ∧ v 0 ≤ 1 ∧ v 1 = 0}
  production_nonempty _ := ⟨0, by norm_num⟩
  share _ _ := 1
  share_nonneg _ _ := zero_le_one
  share_sum _ := by simp

/-- The equilibrium net trade and production plan (1,0) in the restricted market. -/
def constrainedExamplePlan : constrainedExampleSubspace := ⟨![1, 0], rfl⟩

/-- The example has genuinely incomplete nontrivial markets: its subspace is neither full nor
zero. -/
theorem constrainedExampleSubspace_proper :
    constrainedExampleSubspace ≠ ⊤ ∧ constrainedExampleSubspace ≠ ⊥ := by
  constructor
  · intro he
    have h : (![0, 1] : Fin 2 → ℝ) ∈ constrainedExampleSubspace := by rw [he]; trivial
    change (1 : ℝ) = 0 at h
    exact one_ne_zero h
  · intro he
    have h := constrainedExamplePlan.property
    change (![1, 0] : Fin 2 → ℝ) ∈ constrainedExampleSubspace at h
    rw [he, Submodule.mem_bot] at h
    have h0 := congrFun h 0
    norm_num [constrainedExamplePlan] at h0

/-- Exact constrained equilibrium with production (1,0), consumption (2,1), profit one and
original ownership income one. -/
theorem constrainedExample_equilibrium :
    ConstrainedProductionEquilibrium constrainedExampleEconomy constrainedExampleSubspace
      (commoditySubspacePrice constrainedExampleSubspace ![1, 0])
      (fun _ => constrainedExamplePlan) (fun _ => constrainedExamplePlan) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h i
    fin_cases i <;> norm_num [constrainedConsumptionSet, constrainedExampleEconomy,
      constrainedExamplePlan]
  · intro h
    norm_num [commoditySubspacePrice, constrainedExamplePlan, constrainedProfitIncome,
      constrainedExampleEconomy, dotProduct, Fin.sum_univ_two]
  · intro h v _ hb
    have hv : (v : Fin 2 → ℝ) 1 = 0 := v.property
    norm_num [commoditySubspacePrice, constrainedExamplePlan, constrainedProfitIncome,
      constrainedExampleEconomy, dotProduct, Fin.sum_univ_two] at hb
    norm_num [constrainedNetUtility, constrainedExampleEconomy, constrainedExamplePlan, hv]
    change 1 + (v : Fin 2 → ℝ) 0 + (1 + (v : Fin 2 → ℝ) 1) ≤ 3
    rw [hv]
    linarith
  · intro f
    norm_num [constrainedExampleEconomy, constrainedExamplePlan]
  · intro f v hv
    change 0 ≤ (v : Fin 2 → ℝ) 0 ∧ (v : Fin 2 → ℝ) 0 ≤ 1 ∧ _ at hv
    simpa [commoditySubspacePrice, constrainedExamplePlan, dotProduct, Fin.sum_univ_two]
      using hv.2.1
  · intro i
    simp

/-- At every feasible net trade, an arbitrarily small purchase of the traded good strictly
improves utility while respecting the subspace. -/
theorem constrainedExample_lns (h : Unit) :
    ConstrainedLNS
      (constrainedConsumptionSet constrainedExampleEconomy constrainedExampleSubspace h)
      (constrainedNetUtility constrainedExampleEconomy constrainedExampleSubspace h) := by
  intro v hv ε hε
  let w := v + (ε / 2) • constrainedExamplePlan
  have hw0 : (w : Fin 2 → ℝ) 0 = (v : Fin 2 → ℝ) 0 + ε / 2 := by
    simp [w, constrainedExamplePlan]
  have hw1 : (w : Fin 2 → ℝ) 1 = (v : Fin 2 → ℝ) 1 := by
    simp [w, constrainedExamplePlan]
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i
    have hi := hv i
    fin_cases i
    · change 0 ≤ 1 + (w : Fin 2 → ℝ) 0
      change 0 ≤ 1 + (v : Fin 2 → ℝ) 0 at hi
      rw [hw0]
      linarith
    · change 0 ≤ 1 + (w : Fin 2 → ℝ) 1
      rw [hw1]
      exact hi
  · have hn : ‖(w : Fin 2 → ℝ) - (v : Fin 2 → ℝ)‖ ≤ ε / 2 := by
      apply (pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr
      intro i
      fin_cases i
      · change |(w : Fin 2 → ℝ) 0 - (v : Fin 2 → ℝ) 0| ≤ ε / 2
        rw [hw0, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      · change |(w : Fin 2 → ℝ) 1 - (v : Fin 2 → ℝ) 1| ≤ ε / 2
        rw [hw1, sub_self, abs_zero]
        exact (half_pos hε).le
    change ‖(w : Fin 2 → ℝ) - (v : Fin 2 → ℝ)‖ < ε
    exact hn.trans_lt (by linarith)
  · change 1 + (v : Fin 2 → ℝ) 0 + (1 + (v : Fin 2 → ℝ) 1) <
      1 + (w : Fin 2 → ℝ) 0 + (1 + (w : Fin 2 → ℝ) 1)
    rw [hw0, hw1]
    linarith

/-- A complete witness for the production welfare hypotheses: equilibrium, nonnegative prices,
constrained local insatiability and a nonzero proper market subspace. -/
theorem constrainedExample_certificate :
    ConstrainedProductionEquilibrium constrainedExampleEconomy constrainedExampleSubspace
      (commoditySubspacePrice constrainedExampleSubspace ![1, 0])
      (fun _ => constrainedExamplePlan) (fun _ => constrainedExamplePlan) ∧
    NonnegativePrice (commoditySubspacePrice constrainedExampleSubspace ![1, 0]) ∧
    (∀ h, ConstrainedLNS
      (constrainedConsumptionSet constrainedExampleEconomy constrainedExampleSubspace h)
      (constrainedNetUtility constrainedExampleEconomy constrainedExampleSubspace h)) ∧
    constrainedExampleSubspace ≠ ⊤ ∧ constrainedExampleSubspace ≠ ⊥ := by
  refine ⟨constrainedExample_equilibrium, ?_, constrainedExample_lns,
    constrainedExampleSubspace_proper⟩
  apply commoditySubspacePrice_nonnegative
  intro i
  fin_cases i <;> norm_num

end Kreps.TimeAndUncertainty
