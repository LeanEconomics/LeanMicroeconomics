/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.FuturesEquilibria

/-!
# The strict distinction between the two insatiability assumptions

Kreps I, Problem 16.2(a), p. 432. A consumer who values corn at every contingency
and ignores wheat satisfies Assumption 16.1' but not Assumption 16.1. Continuity,
monotonicity, local insatiability and all contingency improvements are proved here.
The converse implication was proved in `wheatRegularConsumers_regular`.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N : Type*} [Fintype N]

/-- Utility counts corn (commodity one) and ignores wheat (commodity zero). -/
def cornUtility (x : N → Fin 2 → ℝ) : ℝ := ∑ n, x n 1

/-- The corn-only utility is continuous, including at the boundary of the orthant. -/
theorem cornUtility_continuous : Continuous (cornUtility (N := N)) := by
  exact continuous_finsetSum _ fun _ _ =>
    (continuous_apply 1).comp (continuous_apply _)

/-- Ignoring wheat still gives nondecreasing preferences over all commodities. -/
theorem cornUtility_monotone : Monotone (cornUtility (N := N)) := by
  intro x z hxz
  exact Finset.sum_le_sum fun n _ => hxz n 1

/-- Arbitrarily small positive additions of corn strictly improve the bundle. -/
theorem cornUtility_lns [Nonempty N] : BundleLNS (cornUtility (N := N)) := by
  intro x hx ε hε
  let z : N → Fin 2 → ℝ := fun n k => x n k + ε / 2
  refine ⟨z, fun n k => add_nonneg (hx n k) (half_pos hε).le, ?_, ?_⟩
  · apply (dist_pi_lt_iff hε).mpr
    intro n
    apply (dist_pi_lt_iff hε).mpr
    intro k
    simp only [z, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    linarith
  · apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro n _
    dsimp [z]
    linarith

/-- An extra unit of corn at one contingency witnesses its global insatiability. -/
theorem cornUtility_contingency (n : N) : ContingencyInsatiable cornUtility n := by
  classical
  intro x hx
  let z : N → Fin 2 → ℝ := fun m k => x m k + if m = n then 1 else 0
  refine ⟨z, fun m k => ?_, fun m hm => ?_, ?_⟩
  · dsimp [z]
    split_ifs <;> linarith [hx m k]
  · funext k
    simp [z, hm]
  · have he : cornUtility z = cornUtility x + 1 := by
      simp [cornUtility, z, Finset.sum_add_distrib]
    rw [he]
    linarith

/-- **Problem 16.2(a), counterexample:** Assumption 16.1' does not imply 16.1,
even for one consumer and two commodities on any finite contingency set with a root. -/
theorem problem_16_2a_counterexample :
    RegularConsumers (fun _ : Fin 1 => cornUtility (N := Option N)) ∧
      ¬ WheatRegularConsumers 0 (fun _ : Fin 1 => cornUtility (N := Option N)) := by
  refine ⟨⟨fun _ => ⟨cornUtility_continuous.continuousOn,
    cornUtility_monotone.monotoneOn _, cornUtility_lns⟩,
    fun n => ⟨0, cornUtility_contingency n⟩⟩, ?_⟩
  intro hw
  obtain ⟨h, hh⟩ := hw.2 none
  obtain ⟨z, _, hs, hc, hu⟩ := hh 0 (fun _ _ => le_rfl)
  have hz : cornUtility z = cornUtility (0 : Option N → Fin 2 → ℝ) := by
    apply Finset.sum_congr rfl
    intro n _
    cases n with
    | none => exact hc 1 (by decide)
    | some n => exact congrFun (hs (some n) (by simp)) 1
  exact (ne_of_gt hu) hz

end Kreps.TimeAndUncertainty
