/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.SubsequentOwners
import TimeAndUncertainty.MartingaleExamples

/-!
# Why the subsequent-owner qualification is needed

Kreps I, p. 426 and Problem 16.15, p. 436; Student’s Guide SG-16.18.
This supplementary finite example proves that a globally optimal production plan
can lose continuation optimality when technology couples unrealized branches.
Both candidate plans preserve the realized past and need no financial borrowing.

Source: https://pup-assets.s3.amazonaws.com/public/resources/9780691155838/
microeconomic-foundations-1-chap16guide.pdf
-/

namespace Kreps.TimeAndUncertainty

variable {S : Type*} [Fintype S]

/-- The initially preferred plan produces zero initially and outputs one and two in the two
terminal states. -/
def coupledOutput : Fin 3 → Unit → ℝ := fun n _ => ![0, 1, 2] n

/-- A revision preserves initial production and shifts output toward the first terminal state. -/
def coupledRevision : Fin 3 → Unit → ℝ := fun n _ => ![0, 2, 0] n

/-- A finite closed technology containing inactivity and the two coupled production plans. -/
def coupledTechnology : Set (Fin 3 → Unit → ℝ) := {0, coupledOutput, coupledRevision}

/-- The original plan maximizes total operating value at unit contingent prices. -/
theorem coupledTechnology_maximum : ∀ w ∈ coupledTechnology,
    contingentValue (fun (_ : Fin 3) (_ : Unit) => 1) w ≤
      contingentValue (fun (_ : Fin 3) (_ : Unit) => 1) coupledOutput := by
  intro w hw
  rcases hw with rfl | hw
  · norm_num [contingentValue, dotProduct, coupledOutput, Fin.sum_univ_succ]
  · rcases hw with rfl | hw
    · exact le_refl _
    · rw [Set.mem_singleton_iff.mp hw]
      norm_num [contingentValue, dotProduct, coupledOutput, coupledRevision, Fin.sum_univ_succ]

/-- At the first terminal state, both plans have exactly the same realized production past. -/
theorem coupledTechnology_same_past :
    SameProductionPast twoTerminalTree 1 coupledOutput coupledRevision := by
  intro m hm
  have hd := strictDescendant_date_lt twoTerminalTree hm
  fin_cases m
  · rfl
  · norm_num [twoTerminalTree] at hd
  · norm_num [twoTerminalTree] at hd

/-- After the first state is realized, the alternative doubles current output despite its lower
total value. -/
theorem coupledTechnology_improvement :
    subtreeValue twoTerminalTree (fun _ => 1)
      (firmOperatingCash (fun _ (_ : Unit) => 1) coupledOutput) 1 = 1 ∧
    subtreeValue twoTerminalTree (fun _ => 1)
      (firmOperatingCash (fun _ (_ : Unit) => 1) coupledRevision) 1 = 2 := by
  have hn (m : Fin 3) : 1 ∈ ancestry twoTerminalTree m ↔ m = 1 := by
    constructor
    · intro hm
      by_contra hne
      exact (twoTerminalTree_terminal 1).mpr (by decide) m ⟨hm, Ne.symm hne⟩
    · rintro rfl
      exact self_mem_ancestry _ _
  simp [subtreeValue, hn, firmOperatingCash, dotProduct, coupledOutput, coupledRevision]

/-- The coupled technology violates the explicit state-separability condition; omitting it would
make continuation optimality false. -/
theorem coupledTechnology_not_stateSeparable :
    ¬ StateSeparableTechnology twoTerminalTree coupledTechnology := by
  intro hZ
  have h := stateSeparable_continuation_optimal twoTerminalTree hZ (fun _ => 1)
    (fun _ (_ : Unit) => 1) (by simp [coupledTechnology] : coupledOutput ∈ coupledTechnology)
    (by simpa only [one_mul] using coupledTechnology_maximum) 1
    (by simp [coupledTechnology] : coupledRevision ∈ coupledTechnology)
    coupledTechnology_same_past
  have hv := coupledTechnology_improvement
  rw [hv.1, hv.2] at h
  norm_num at h



/-- Both plans can pay their nonnegative operating cash as dividends with zero financing, so the
comparison does not rely on negative payouts or changing past debt. -/
theorem coupledTechnology_books (A : Securities (Fin 3) S) :
    FirmBooksClear A ![0, 1, 2] ![0, 1, 2] 0 ∧
      FirmBooksClear A ![0, 2, 0] ![0, 2, 0] 0 := by
  have hz : transfer A 0 = 0 := (transferLinear A).map_zero
  constructor
  · refine ⟨(tradingSpace A).zero_mem, ?_, ?_⟩
    · intro n
      fin_cases n <;> norm_num
    · intro n
      rw [hz, Pi.zero_apply, add_zero]
  · refine ⟨(tradingSpace A).zero_mem, ?_, ?_⟩
    · intro n
      fin_cases n <;> norm_num
    · intro n
      rw [hz, Pi.zero_apply, add_zero]

end Kreps.TimeAndUncertainty
