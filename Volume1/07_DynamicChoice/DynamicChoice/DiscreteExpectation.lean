/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic

/-!
# Discrete expectations and contingent optimization

Kreps I, Appendix 6, pp. 491–495. The expectation of a nonnegative extended-valued
continuation is a weighted infinite sum. Pointwise selection of continuations commutes
with the supremum and this expectation. No boundedness, finite state space, finite
action space, attainment or discount factor is imposed.
-/

namespace Kreps.DynamicChoice

open scoped ENNReal

variable {H I : Type*}

/-- Expectation with discrete masses, including infinite nonnegative expectations. -/
noncomputable def discreteExpectation (p : H → ℝ≥0∞) (f : H → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' h, p h * f h

/-- Discrete expectation preserves pointwise inequalities. -/
theorem discreteExpectation_mono (p : H → ℝ≥0∞) {f g : H → ℝ≥0∞} (h : f ≤ g) :
    discreteExpectation p f ≤ discreteExpectation p g :=
  ENNReal.tsum_le_tsum fun i => mul_le_mul' le_rfl (h i)

/-- A probability mass function assigns expectation one to the constant one. -/
theorem discreteExpectation_one (p : H → ℝ≥0∞) (hp : ∑' h, p h = 1) :
    discreteExpectation p (fun _ => 1) = 1 := by
  simpa [discreteExpectation] using hp

/-- A deterministic transition evaluates the continuation at its unique successor. -/
theorem discreteExpectation_point [DecidableEq H] (h : H) (f : H → ℝ≥0∞) :
    discreteExpectation (fun k => if k = h then 1 else 0) f = f h := by
  classical
  simp [discreteExpectation, ite_mul]

/-- Directed suprema commute with nonnegative infinite sums. -/
theorem tsum_iSup_directed (f : H → I → ℝ≥0∞)
    (hf : ∀ i j, ∃ k, ∀ h, f h i ≤ f h k ∧ f h j ≤ f h k) :
    (∑' h, ⨆ i, f h i) = ⨆ i, ∑' h, f h i := by
  simp_rw [ENNReal.tsum_eq_iSup_sum, ENNReal.finsetSum_iSup hf]
  exact iSup_comm

/-- Contingent selection allows a different continuation at each realized next history. -/
theorem contingent_expectation_sup [Nonempty I] (p : H → ℝ≥0∞)
    (f : I → H → ℝ≥0∞) :
    discreteExpectation p (fun h => ⨆ i, f i h) =
      ⨆ c : H → I, discreteExpectation p (fun h => f (c h) h) := by
  classical
  have hpoint : ∀ h, (⨆ c : H → I, f (c h) h) = ⨆ i, f i h := by
    intro h
    apply le_antisymm
    · exact iSup_le fun c => le_iSup (fun i => f i h) (c h)
    · exact iSup_le fun i => le_iSup_of_le (fun _ => i) le_rfl
  have hdir : ∀ c d : H → I, ∃ e : H → I, ∀ h,
      p h * f (c h) h ≤ p h * f (e h) h ∧ p h * f (d h) h ≤ p h * f (e h) h := by
    intro c d
    refine ⟨fun h => if f (c h) h ≤ f (d h) h then d h else c h, ?_⟩
    intro h
    dsimp
    split_ifs with hc
    · exact ⟨mul_le_mul' le_rfl hc, le_rfl⟩
    · exact ⟨le_rfl, mul_le_mul' le_rfl (le_of_not_ge hc)⟩
  unfold discreteExpectation
  rw [← tsum_iSup_directed _ hdir]
  congr 1
  funext h
  rw [← ENNReal.mul_iSup, hpoint]

/-- Increasing sequences commute with discrete nonnegative expectation. -/
theorem discreteExpectation_iSup (p : H → ℝ≥0∞) (f : ℕ → H → ℝ≥0∞)
    (hf : Monotone f) :
    discreteExpectation p (fun h => ⨆ n, f n h) =
      ⨆ n, discreteExpectation p (f n) := by
  unfold discreteExpectation
  simp_rw [ENNReal.mul_iSup]
  apply tsum_iSup_directed
  intro i j
  refine ⟨max i j, fun h => ?_⟩
  exact ⟨mul_le_mul' le_rfl (hf (le_max_left _ _) h),
    mul_le_mul' le_rfl (hf (le_max_right _ _) h)⟩

end Kreps.DynamicChoice
