/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CompetitiveFirms.ProductionDuality

/-!
# Literal netput and three-plan examples

Kreps, pp. 198, 203 and Problem 9.1, pp. 229–230. The three-plan example shows
that subgradients may be absent from the original technology while belonging to
its closed convex free-disposal hull.
-/

namespace Kreps.CompetitiveFirms

open ClassicalDemand ConsumerChoice

/-- The five-coordinate netput of p. 198, with its net and gross input interpretations. -/
theorem five_commodity_netput :
    (![0, 0, 3, 0, 2] : Fin 5 → ℝ) - ![2, 0, 0, 1, 0] = ![-2, 0, 3, -1, 2] ∧
      (![1, 0, 3, 0, 2] : Fin 5 → ℝ) - ![3, 0, 0, 1, 0] = ![-2, 0, 3, -1, 2] := by
  constructor <;> ext i <;> fin_cases i <;> norm_num

/-- The exact three feasible netputs in the p. 203 example. -/
def ThreePlanTechnology : Set (Fin 2 → ℝ) := {![-1, 1], ![-3, 2], 0}

/-- Problem 9.1a: the exact profit formula, valid even for prices of either sign. -/
theorem threePlan_profit (p : Fin 2 → ℝ) :
    profitFn ThreePlanTechnology p = (max 0 (max (-p 0 + p 1) (-3 * p 0 + 2 * p 1)) : ℝ) := by
  let a := -p 0 + p 1
  let b := -3 * p 0 + 2 * p 1
  have ha : p ⬝ᵥ ![-1, 1] = a := by simp [a, dotProduct, Fin.sum_univ_two]
  have hb : p ⬝ᵥ ![-3, 2] = b := by simp [b, dotProduct, Fin.sum_univ_two]; ring
  have h0 : ((0 : ℝ) : EReal) ≤ profitFn ThreePlanTechnology p := by
    simpa using le_profitFn (p := p) (show (0 : Fin 2 → ℝ) ∈ ThreePlanTechnology by simp
      [ThreePlanTechnology])
  have ha' : (a : EReal) ≤ profitFn ThreePlanTechnology p := by
    rw [← ha]
    exact le_profitFn (by simp [ThreePlanTechnology])
  have hb' : (b : EReal) ≤ profitFn ThreePlanTechnology p := by
    rw [← hb]
    exact le_profitFn (by simp [ThreePlanTechnology])
  apply le_antisymm
  · apply profitFn_le
    intro z hz
    simp only [ThreePlanTechnology, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · rw [ha]
      exact EReal.coe_le_coe_iff.mpr ((le_max_left a b).trans (le_max_right 0 (max a b)))
    · rw [hb]
      exact EReal.coe_le_coe_iff.mpr ((le_max_right a b).trans (le_max_right 0 (max a b)))
    · simpa only [dotProduct_zero] using EReal.coe_le_coe_iff.mpr (le_max_left 0 (max a b))
  · change ((max 0 (max a b) : ℝ) : EReal) ≤ _
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]
      rcases le_total 0 b with h | h
      · rwa [max_eq_right h]
      · rwa [max_eq_left h]
    · rw [max_eq_left hba]
      rcases le_total 0 a with h | h
      · rwa [max_eq_right h]
      · rwa [max_eq_left h]

/-- All ties and all price regions in the three-plan example are captured by this formula. -/
theorem threePlan_supply (p z : Fin 2 → ℝ) :
    z ∈ supply ThreePlanTechnology p ↔ z ∈ ThreePlanTechnology ∧
      p ⬝ᵥ z = max 0 (max (-p 0 + p 1) (-3 * p 0 + 2 * p 1)) := by
  rw [mem_supply_iff, threePlan_profit]
  simp only [EReal.coe_eq_coe_iff]

/-- At equal positive prices, a midpoint is a subgradient but is not a feasible netput. -/
theorem threePlan_extra_subgradient :
    (![-(1 / 2), 1 / 2] : Fin 2 → ℝ) ∉ ThreePlanTechnology ∧
      ProfitSubgradient ThreePlanTechnology ![1, 1] ![-(1 / 2), 1 / 2] := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [ThreePlanTechnology, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have he := congrFun h 0 <;> norm_num at he
  · rw [threePlan_profit]
    norm_num [dotProduct, Fin.sum_univ_two]
  · intro q _
    rw [threePlan_profit]
    apply EReal.coe_le_coe_iff.mpr
    have h0 := le_max_left 0 (max (-q 0 + q 1) (-3 * q 0 + 2 * q 1))
    have h1 := (le_max_left (-q 0 + q 1) (-3 * q 0 + 2 * q 1)).trans
      (le_max_right 0 (max (-q 0 + q 1) (-3 * q 0 + 2 * q 1)))
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

/-- The missing midpoint is in the convex hull, hence in the recovered disposal hull. -/
theorem threePlan_extra_in_hull :
    (![-(1 / 2), 1 / 2] : Fin 2 → ℝ) ∈ ClosedFreeDisposalHull ThreePlanTechnology := by
  apply subset_closure
  refine ⟨![-(1 / 2), 1 / 2], ?_, le_rfl⟩
  have ha : (![-1, 1] : Fin 2 → ℝ) ∈ convexHull ℝ ThreePlanTechnology :=
    subset_convexHull ℝ _ (by simp [ThreePlanTechnology])
  have h0 : (0 : Fin 2 → ℝ) ∈ convexHull ℝ ThreePlanTechnology :=
    subset_convexHull ℝ _ (by simp [ThreePlanTechnology])
  have h := (convex_convexHull ℝ ThreePlanTechnology) ha h0
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  ext i
  fin_cases i <;> norm_num

/-- Problem 9.2: for closed convex disposal technology, nonnegative profits identify shutdown. -/
theorem shutdown_iff_nonnegative_profit {k : ℕ} {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    (hc : Convex ℝ Z) (hfd : FreeDisposal Z) (hfin : FinitePositiveProfit Z) :
    (0 : Fin k → ℝ) ∈ Z ↔ ∀ p : Fin k → ℝ, StrictlyPositive p → 0 ≤ profitFn Z p := by
  conv_lhs => rw [corollary_9_18_recovery hcl hc hfd hfin]
  simp only [Set.mem_ofPred_eq, dotProduct_zero, EReal.coe_zero]

end Kreps.CompetitiveFirms
