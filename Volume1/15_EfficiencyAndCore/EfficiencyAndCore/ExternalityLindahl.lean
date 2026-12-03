/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.ExternalityBasic
import EfficiencyAndCore.ExternalityFrontier

/-!
# Exact Lindahl prices for the logarithmic example

Kreps I, Problem 15.11(c), p. 385. The normalization is `p₁ = 1`; the only nonzero
externality transfer is Alice to Bob for Alice's first good. All constants are exact.
-/

namespace Kreps.EfficiencyAndCore.ExternalityExample

/-- The positive root of the equilibrium budget equation `12α² - 10α - 7 = 0`. -/
noncomputable def lindahlWeight : ℝ := (5 + Real.sqrt 109) / 12

/-- Alice's first-good allocation in the interior planner family. -/
noncomputable def plannerA (α : ℝ) : ℝ := (10 * α + 3) / (2 * α + 3)

/-- Alice's second-good allocation in the interior planner family. -/
noncomputable def plannerB (α : ℝ) : ℝ := (5 * α - 1) / (α + 1)

/-- The relative ordinary price of good two. -/
noncomputable def relativePrice (α : ℝ) : ℝ := 2 * (α + 1) / (2 * α + 3)

/-- The subsidy paid by Bob to Alice per unit of Alice's first good. -/
noncomputable def subsidy (α : ℝ) : ℝ := -1 / (2 * α + 1)

/-- Exact root and bounds, placing the equilibrium strictly inside all consumption boundaries. -/
theorem lindahlWeight_facts :
    1 < lindahlWeight ∧ lindahlWeight < 4 / 3 ∧
      12 * lindahlWeight ^ 2 - 10 * lindahlWeight - 7 = 0 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 109 by norm_num)
  have hp := Real.sqrt_nonneg (109 : ℝ)
  dsimp [lindahlWeight]
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- The interior formulas lie in the two-good Edgeworth box at the equilibrium weight. -/
theorem lindahl_allocation_bounds :
    plannerA lindahlWeight ∈ Set.Ioo (0 : ℝ) 4 ∧
      plannerB lindahlWeight ∈ Set.Ioo (0 : ℝ) 4 := by
  obtain ⟨hl, hh, _⟩ := lindahlWeight_facts
  have hD : 0 < 2 * lindahlWeight + 3 := by linarith
  have hE : 0 < lindahlWeight + 1 := by linarith
  refine ⟨⟨div_pos (by linarith) hD, ?_⟩, ⟨div_pos (by linarith) hE, ?_⟩⟩
  · change (10 * lindahlWeight + 3) / (2 * lindahlWeight + 3) < 4
    rw [div_lt_iff₀ hD]
    linarith
  · change (5 * lindahlWeight - 1) / (lindahlWeight + 1) < 4
    rw [div_lt_iff₀ hE]
    linarith

/-- Rational identities for both consumers' marginal utilities at an interior planner point. -/
theorem marginal_identities {α : ℝ} (hα : 0 < α) :
    (1 / (plannerA α + 1) = ((2 * α + 3) / (12 * α)) * (1 + subsidy α)) ∧
    (1 / (plannerB α + 1) = ((2 * α + 3) / (12 * α)) * relativePrice α) ∧
    (1 / (5 - plannerA α) = (2 * α + 3) / 12) ∧
    (1 / (5 - plannerB α) = ((2 * α + 3) / 12) * relativePrice α) ∧
    ((1 / 2) / (plannerA α + 1) = ((2 * α + 3) / 12) * (-subsidy α)) := by
  have h1 : α + 1 ≠ 0 := by positivity
  have h2 : 2 * α + 1 ≠ 0 := by positivity
  have h3 : 2 * α + 3 ≠ 0 := by positivity
  dsimp [plannerA, plannerB, relativePrice, subsidy]
  constructor
  · field_simp [hα.ne']; ring
  constructor
  · field_simp [hα.ne']
    field_simp
    have he : α * 5 - 1 + (α + 1) = α * 6 := by ring
    rw [he]
    field_simp
    norm_num
  constructor
  · field_simp [hα.ne']; ring
  constructor <;> field_simp [hα.ne'] <;> ring

/-- At the exact algebraic weight both consumers' Lindahl budgets bind. -/
theorem lindahl_budgets :
    (1 + subsidy lindahlWeight) * plannerA lindahlWeight +
      relativePrice lindahlWeight * plannerB lindahlWeight = 4 := by
  obtain ⟨hl, _, he⟩ := lindahlWeight_facts
  have h2 : 2 * lindahlWeight + 1 ≠ 0 := by positivity
  have h3 : 2 * lindahlWeight + 3 ≠ 0 := by positivity
  have h1 : lindahlWeight + 1 ≠ 0 := by positivity
  dsimp [subsidy, plannerA, plannerB, relativePrice]
  field_simp
  nlinarith

/-- **Problem 15.11(c):** an exact full-plan Lindahl equilibrium for the literal economy. -/
theorem problem_15_11c_lindahl :
    LindahlEquilibrium economy planUtility ![1, relativePrice lindahlWeight] Empty.elim
      (transfers (subsidy lindahlWeight))
      (splitAllocation (plannerA lindahlWeight) (plannerB lindahlWeight), Empty.elim) := by
  let α := lindahlWeight
  let a := plannerA α
  let b := plannerB α
  let p := relativePrice α
  let r := subsidy α
  have hα : 0 < α := lt_trans zero_lt_one lindahlWeight_facts.1
  have ha := lindahl_allocation_bounds.1
  have hb := lindahl_allocation_bounds.2
  have ha0 : 0 < a := ha.1
  have ha4 : a < 4 := ha.2
  have hb0 : 0 < b := hb.1
  have hb4 : b < 4 := hb.2
  have hbudget : (1 + r) * a + p * b = 4 := lindahl_budgets
  obtain ⟨hA0, hA1, hB0, hB1, hBA⟩ := marginal_identities hα
  have hLamA : 0 < (2 * α + 3) / (12 * α) := div_pos (by positivity) (by positivity)
  have hLamB : 0 < (2 * α + 3) / 12 := div_pos (by positivity) (by norm_num)
  refine ⟨split_feasible ⟨ha.1.le, ha.2.le⟩ ⟨hb.1.le, hb.2.le⟩, ?_, ?_,
    fun f => nomatch f⟩
  · intro h
    fin_cases h
    · change lindahlBalance economy ![1, p] Empty.elim (transfers r) 0
        (splitAllocation a b, Empty.elim) ≤ 0
      rw [alice_balance]
      change (1 + r) * a + p * b - 4 ≤ 0
      linarith
    · change lindahlBalance economy ![1, p] Empty.elim (transfers r) 1
        (splitAllocation a b, Empty.elim) ≤ 0
      rw [bob_balance]
      change (4 - a) + p * (4 - b) - 4 * p - r * a ≤ 0
      nlinarith
  · intro h w hw hwbudget
    have hwm : ∀ h i, 0 ≤ w.1 h i := hw.1
    fin_cases h
    · change lindahlBalance economy ![1, p] Empty.elim (transfers r) 0 w ≤ 0 at hwbudget
      rw [alice_balance] at hwbudget
      have hlin : (1 / (a + 1)) * ((w.1 0 0 + 1) - (a + 1)) +
          (1 / (b + 1)) * ((w.1 0 1 + 1) - (b + 1)) ≤ 0 := by
        rw [hA0, hA1]
        have hh := mul_nonpos_of_nonneg_of_nonpos hLamA.le hwbudget
        have hbc := congrArg (fun z : ℝ => ((2 * α + 3) / (12 * α)) * z) hbudget
        change ((2 * α + 3) / (12 * α)) * (1 + r) * _ +
          ((2 * α + 3) / (12 * α)) * p * _ ≤ 0
        nlinarith
      have hs := weighted_log_support (I := Fin 2) ![1, 1] ![a + 1, b + 1]
        ![w.1 0 0 + 1, w.1 0 1 + 1]
        (by intro i; fin_cases i <;> norm_num)
        (by intro i; fin_cases i <;> simp
            <;> linarith [ha0, hb0])
        (by intro i; fin_cases i <;> simp
            <;> linarith [hwm 0 0, hwm 0 1])
        (by simpa [Fin.sum_univ_two] using hlin)
      simpa [planUtility, utility, ownUtility, splitAllocation, Fin.sum_univ_two, a, b, α] using hs
    · change lindahlBalance economy ![1, p] Empty.elim (transfers r) 1 w ≤ 0 at hwbudget
      rw [bob_balance] at hwbudget
      have hlin : (1 / (5 - a)) * ((w.1 1 0 + 1) - (5 - a)) +
          (1 / (5 - b)) * ((w.1 1 1 + 1) - (5 - b)) +
          ((1 / 2) / (a + 1)) * ((w.1 0 0 + 1) - (a + 1)) ≤ 0 := by
        rw [hB0, hB1, hBA]
        have hh := mul_nonpos_of_nonneg_of_nonpos hLamB.le hwbudget
        have hbc := congrArg (fun z : ℝ => ((2 * α + 3) / 12) * z) hbudget
        change ((2 * α + 3) / 12) * _ + ((2 * α + 3) / 12) * p * _ +
          ((2 * α + 3) / 12) * (-r) * _ ≤ 0
        nlinarith
      have hs := weighted_log_support (I := Fin 3) ![1, 1, 1 / 2]
        ![5 - a, 5 - b, a + 1] ![w.1 1 0 + 1, w.1 1 1 + 1, w.1 0 0 + 1]
        (by intro i; fin_cases i <;> norm_num)
        (by intro i; fin_cases i <;> simp <;> linarith [ha0, ha4, hb4])
        (by intro i; fin_cases i <;> simp <;> linarith [hwm 0 0, hwm 1 0, hwm 1 1])
        (by simpa [Fin.sum_univ_three] using hlin)
      have he1 : 4 - a + 1 = 5 - a := by ring
      have he2 : 4 - b + 1 = 5 - b := by ring
      simpa [planUtility, utility, ownUtility, splitAllocation, Fin.sum_univ_three,
        ← he1, ← he2, a, b, α] using hs

/-- The exact Lindahl allocation is a member of the complete efficient planner family. -/
theorem lindahl_planner :
    splitAllocation (plannerA lindahlWeight) (plannerB lindahlWeight) =
      plannerAllocation lindahlWeight 1 := by
  have ha := lindahl_allocation_bounds.1
  have hb := lindahl_allocation_bounds.2
  have hα : 0 < lindahlWeight := lt_trans zero_lt_one lindahlWeight_facts.1
  have h1 : lindahlWeight + 1 ≠ 0 := by positivity
  have h2 : 2 * lindahlWeight + 3 ≠ 0 := by positivity
  have h3 : lindahlWeight + 1 / 2 + 1 ≠ 0 := by positivity
  have he : (5 * (lindahlWeight + 1 / 2) - 1) / (lindahlWeight + 1 / 2 + 1) =
      plannerA lindahlWeight := by
    unfold plannerA
    field_simp
    ring
  unfold plannerAllocation logPlanner
  rw [he, min_eq_right ha.2.le, max_eq_right ha.1.le]
  change splitAllocation _ (plannerB lindahlWeight) =
    splitAllocation _ (max 0 (min 4 (plannerB lindahlWeight)))
  rw [min_eq_right hb.2.le, max_eq_right hb.1.le]

/-- **Problem 15.11(c):** the exact Lindahl allocation is Pareto efficient. -/
theorem problem_15_11c_efficient :
    Efficient (splitAllocation (plannerA lindahlWeight) (plannerB lindahlWeight)) := by
  rw [lindahl_planner]
  exact planner_efficient (le_trans zero_le_one lindahlWeight_facts.1.le) zero_le_one
    (by linarith [lindahlWeight_facts.1])

end Kreps.EfficiencyAndCore.ExternalityExample
