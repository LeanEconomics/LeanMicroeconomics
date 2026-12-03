/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CompetitiveFirms.VaryingOutputCosts

/-!
# The literal jumping-cost example

Kreps, p. 227: `V(y) = [y,∞)` for `0 ≤ y ≤ 1` and `[y+1,∞)` for `y > 1`.
The graph is closed, requirements nest, and cost jumps at output one.
The second branch condition is `y > 1`, correcting the printed `r > 1` typo.
-/

namespace Kreps.CompetitiveFirms

open ClassicalDemand ConsumerChoice Consumer Filter Topology

/-- The input threshold in the literal p. 227 example. -/
noncomputable def JumpThreshold (y : ℝ) : ℝ := if y ≤ 1 then y else y + 1

/-- One output and one input, with no feasible negative output target. -/
def JumpRequirements (y : Fin 1 → ℝ) : Set (Fin 1 → ℝ) :=
  {x | 0 ≤ y 0 ∧ JumpThreshold (y 0) ≤ x 0}

/-- Both branches meet in a closed graph despite the upward jump in the threshold. -/
theorem jumpRequirements_closed : IsClosed (InputGraph JumpRequirements) := by
  have heq : InputGraph JumpRequirements =
      {z : (Fin 1 → ℝ) × (Fin 1 → ℝ) | 0 ≤ z.1 0 ∧ z.1 0 ≤ 1 ∧ z.1 0 ≤ z.2 0} ∪
      {z | 1 ≤ z.1 0 ∧ z.1 0 + 1 ≤ z.2 0} := by
    ext z
    simp only [InputGraph, JumpRequirements, Set.mem_ofPred_eq, Set.mem_union, JumpThreshold]
    by_cases h : z.1 0 ≤ 1
    · rw [ite_eq_left h]
      constructor
      · intro hz
        exact Or.inl ⟨hz.1, h, hz.2⟩
      · rintro (hz | hz)
        · exact ⟨hz.1, hz.2.2⟩
        · exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    · rw [ite_eq_right h]
      constructor
      · intro hz
        exact Or.inr ⟨(not_le.mp h).le, hz.2⟩
      · rintro (hz | hz)
        · exact (h hz.2.1).elim
        · exact ⟨by linarith [hz.1], hz.2⟩
  rw [heq]
  have hy : Continuous (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) => z.1 0) := by fun_prop
  have hx : Continuous (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) => z.2 0) := by fun_prop
  exact ((isClosed_le continuous_const hy).inter
    ((isClosed_le hy continuous_const).inter (isClosed_le hy hx))).union
    ((isClosed_le continuous_const hy).inter (isClosed_le (hy.add_const 1) hx))

/-- The example satisfies weak nesting on the nonnegative output domain. -/
theorem jumpRequirements_nesting {y y' : Fin 1 → ℝ} (hy' : 0 ≤ y' 0) (hle : y' ≤ y) :
    JumpRequirements y ⊆ JumpRequirements y' := by
  intro x hx
  refine ⟨hy', ?_⟩
  have hy : y' 0 ≤ y 0 := hle 0
  have hthreshold : JumpThreshold (y' 0) ≤ JumpThreshold (y 0) := by
    unfold JumpThreshold
    split_ifs with h1 h2 h2
    · exact hy
    · linarith
    · exact (h1 (hy.trans h2)).elim
    · linarith
  exact hthreshold.trans hx.2

/-- The literal cost formula at every nonnegative output and positive input price. -/
theorem jumpRequirements_cost {y : Fin 1 → ℝ} (hy : 0 ≤ y 0) {r : Fin 1 → ℝ}
    (hr : StrictlyPositive r) :
    supportFn (JumpRequirements y) r = r 0 * JumpThreshold (y 0) := by
  let x : Fin 1 → ℝ := fun _ => JumpThreshold (y 0)
  have hx : x ∈ supportArgmin (JumpRequirements y) r := by
    refine ⟨⟨hy, le_rfl⟩, fun z hz => ?_⟩
    simp only [dotProduct, Fin.sum_univ_one]
    exact mul_le_mul_of_nonneg_left hz.2 (hr 0).le
  rw [supportFn_eq_of_mem_argmin hx]
  simp [dotProduct, x]

/-- Closed input-requirement graphs do not imply continuous cost in output. -/
theorem jumpRequirements_cost_discontinuous {r : Fin 1 → ℝ} (hr : StrictlyPositive r) :
    ¬ ContinuousAt (fun y : ℝ => supportFn (JumpRequirements (fun _ => y)) r) 1 := by
  intro hc
  let y : ℕ → ℝ := fun j => 1 + 1 / ((j : ℝ) + 1)
  have hy : Tendsto y atTop (𝓝 1) := by
    simpa [y] using (tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun j : ℕ => (1 : ℝ) / (j + 1)) atTop (𝓝 0)))
  have ht := hc.tendsto.comp hy
  have hval : ∀ j, supportFn (JumpRequirements (fun _ => y j)) r =
      r 0 * (2 + 1 / ((j : ℝ) + 1)) := by
    intro j
    have hj : 0 < (1 : ℝ) / (j + 1) := by positivity
    rw [jumpRequirements_cost (by dsimp [y]; positivity) hr]
    simp only [JumpThreshold, y, ite_eq_right (by linarith : ¬ 1 + 1 / ((j : ℝ) + 1) ≤ 1)]
    ring
  have ht2 : Tendsto (fun j => supportFn (JumpRequirements (fun _ => y j)) r)
      atTop (𝓝 (r 0 * 2)) := by
    simp_rw [hval]
    simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun j : ℕ => (1 : ℝ) / (j + 1)) atTop (𝓝 0))))
  have heq := tendsto_nhds_unique ht ht2
  rw [jumpRequirements_cost (by norm_num) hr] at heq
  norm_num [JumpThreshold] at heq
  linarith [hr 0]

end Kreps.CompetitiveFirms
