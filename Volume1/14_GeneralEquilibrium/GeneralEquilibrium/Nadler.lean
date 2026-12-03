/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Nadler's fixed-point theorem

Kreps I, Definition A8.7 and Proposition A8.8, p. 538. This is the compact-valued version
on an arbitrary nonempty complete metric space. The proof follows the requested nearest-point
iteration, whose successive distances decrease geometrically. Uniqueness is not asserted.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology Metric

/-- Definition A8.7: a correspondence is contractive in the Hausdorff metric. Nonempty
compact values are supplied separately, ensuring Hausdorff distances are finite. -/
def ContractiveCorrespondence {X : Type*} [MetricSpace X] (F : X → Set X) : Prop :=
  ∃ a : ℝ, a < 1 ∧ ∀ x y, hausdorffDist (F x) (F y) ≤ a * dist x y

/-- Proposition A8.8: every nonempty compact-valued Hausdorff contraction on a nonempty
complete metric space has a fixed point. -/
theorem proposition_A8_8 {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {F : X → Set X} (hne : ∀ x, (F x).Nonempty) (hc : ∀ x, IsCompact (F x))
    (hcontract : ContractiveCorrespondence F) : ∃ x, x ∈ F x := by
  classical
  obtain ⟨r, hr, hdist⟩ := hcontract
  let a := max 0 r
  have ha0 : 0 ≤ a := le_max_left _ _
  have ha1 : a < 1 := max_lt zero_lt_one hr
  have ha : ∀ x y, hausdorffDist (F x) (F y) ≤ a * dist x y := fun x y =>
    (hdist x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  choose next hnext hdnext using fun x => (hc x).exists_infDist_eq_dist (hne x) x
  let x₀ : X := Classical.choice inferInstance
  let xs : ℕ → X := fun n => next^[n] x₀
  have hsucc : ∀ n, xs (n + 1) = next (xs n) := fun n => Function.iterate_succ_apply' ..
  have hmem : ∀ n, xs (n + 1) ∈ F (xs n) := fun n => hsucc n ▸ hnext (xs n)
  have hfinite : ∀ x y, hausdorffEDist (F x) (F y) ≠ ⊤ := fun x y =>
    hausdorffEDist_ne_top_of_nonempty_of_bounded (hne x) (hne y)
      (hc x).isBounded (hc y).isBounded
  have hstep : ∀ n, dist (xs (n + 1)) (xs (n + 2)) ≤ a * dist (xs n) (xs (n + 1)) := by
    intro n
    calc dist (xs (n + 1)) (xs (n + 2)) = infDist (xs (n + 1)) (F (xs (n + 1))) := by
          rw [hsucc (n + 1), hdnext]
      _ ≤ hausdorffDist (F (xs n)) (F (xs (n + 1))) :=
          infDist_le_hausdorffDist_of_mem (hmem n) (hfinite _ _)
      _ ≤ a * dist (xs n) (xs (n + 1)) := ha _ _
  have hgeom : ∀ n, dist (xs n) (xs (n + 1)) ≤ dist (xs 0) (xs 1) * a ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc dist (xs (n + 1)) (xs (n + 1 + 1)) ≤ a * dist (xs n) (xs (n + 1)) := hstep n
        _ ≤ a * (dist (xs 0) (xs 1) * a ^ n) := mul_le_mul_of_nonneg_left ih ha0
        _ = dist (xs 0) (xs 1) * a ^ (n + 1) := by rw [pow_succ]; ring
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric a (dist (xs 0) (xs 1)) ha1 hgeom)
  have hxsucc : Tendsto (fun n => xs (n + 1)) atTop (𝓝 x) :=
    (tendsto_add_atTop_iff_nat 1).2 hx
  have hbound : ∀ n, infDist (xs (n + 1)) (F x) ≤ a * dist (xs n) x := fun n =>
    (infDist_le_hausdorffDist_of_mem (hmem n) (hfinite _ _)).trans (ha _ _)
  have hleft := (continuous_infDist_pt (F x)).continuousAt.tendsto.comp hxsucc
  have hright : Tendsto (fun n => a * dist (xs n) x) atTop (𝓝 (0 : ℝ)) := by
    have hd : Tendsto (fun n => dist (xs n) x) atTop (𝓝 (dist x x)) :=
      hx.dist tendsto_const_nhds
    simpa only [dist_self, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => a) atTop (𝓝 a)).mul hd
  have hzero : infDist x (F x) = 0 := le_antisymm
    (le_of_tendsto_of_tendsto hleft hright (Eventually.of_forall hbound)) infDist_nonneg
  exact ⟨x, ((hc x).isClosed.mem_iff_infDist_zero (hne x)).mpr hzero⟩

/-- The nonuniqueness observation on p. 538: a constant correspondence taking the entire
space fixes every point. If the space is compact, all hypotheses of Nadler are met. -/
theorem nadler_all_points_fixed {X : Type*} [MetricSpace X] :
    ContractiveCorrespondence (fun _ : X => (Set.univ : Set X)) ∧
      ∀ x : X, x ∈ (Set.univ : Set X) := by
  refine ⟨⟨0, zero_lt_one, fun _ _ => ?_⟩, fun x => Set.mem_univ x⟩
  simp

end Kreps.GeneralEquilibrium
