/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ExpenditureMinimization.Semicontinuity

/-!
# Failures when regularity hypotheses are removed

Kreps I, Problem 10.4, p. 256. A lower semicontinuous normalized unbounded utility
has zero unattained expenditure for a positive target. A continuous normalized
unbounded utility with a flat initial region has discontinuous expenditure at zero.
Together with DiscontinuousUtility, these examples distinguish the roles of upper
semicontinuity, lower semicontinuity and local insatiability.
-/

namespace Kreps.ExpenditureMinimization
open ClassicalDemand ConsumerChoice Filter Topology

/-- A lower semicontinuous normalized utility with a downward exceptional value at zero. -/
noncomputable def LowerJumpUtility (x : Fin 1 → ℝ) : ℝ := x 0 + if 0 < x 0 then 1 else 0

/-- The lower-jump example is lower semicontinuous on the whole consumption domain. -/
theorem lowerJump_lowerSemicontinuous :
    LowerSemicontinuousOn LowerJumpUtility (nonnegOrthant 1) := by
  apply (lowerSemicontinuousOn_iff_isClosed_epigraph (exp_isClosed_nonnegOrthant 1)).mpr
  have heq : {z : (Fin 1 → ℝ) × ℝ | z.1 ∈ nonnegOrthant 1 ∧ LowerJumpUtility z.1 ≤ z.2} =
      {z | z.1 0 = 0 ∧ 0 ≤ z.2} ∪ {z | 0 ≤ z.1 0 ∧ z.1 0 + 1 ≤ z.2} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union, nonnegOrthant, Fin.forall_fin_one,
      LowerJumpUtility]
    split_ifs with h
    · constructor
      · intro hz
        exact Or.inr hz
      · intro hz
        rcases hz with hz | hz
        · exact False.elim (by linarith [hz.1])
        · exact hz
    · constructor
      · intro hz
        exact Or.inl ⟨by linarith [hz.1], by linarith [hz.2]⟩
      · intro hz
        rcases hz with hz | hz
        · constructor <;> linarith [hz.1, hz.2]
        · constructor <;> linarith [hz.1, hz.2]
  rw [heq]
  have hc : Continuous (fun z : (Fin 1 → ℝ) × ℝ => z.1 0) := by fun_prop
  exact ((isClosed_eq hc continuous_const).inter
    (isClosed_le continuous_const continuous_snd)).union
    ((isClosed_le continuous_const hc).inter (isClosed_le (hc.add_const 1) continuous_snd))

/-- The lower-jump utility is normalized and unbounded. -/
theorem lowerJump_normalized_unbounded : LowerJumpUtility 0 = 0 ∧
    ∀ v : ℝ, ∃ x ∈ nonnegOrthant 1, v < LowerJumpUtility x := by
  refine ⟨by norm_num [LowerJumpUtility], fun v => ?_⟩
  let t := max v 0 + 1
  have ht : 0 < t := by dsimp [t]; linarith [le_max_right v 0]
  refine ⟨fun _ => t, fun _ => ht.le, ?_⟩
  simp only [LowerJumpUtility, ite_eq_left ht]
  dsimp [t]
  linarith [le_max_left v 0]

/-- Target one-half has zero expenditure, despite being strictly above zero-bundle utility. -/
theorem lowerJump_expenditure_zero : expenditure LowerJumpUtility (fun _ => 1) (1 / 2) = 0 := by
  have hp : StrictlyPositive (fun _ : Fin 1 => (1 : ℝ)) := fun _ => one_pos
  apply le_antisymm ?_ (expenditure_nonneg _ hp _)
  by_contra hn
  let e := expenditure LowerJumpUtility (fun _ => 1) (1 / 2)
  have he : 0 < e := lt_of_not_ge hn
  have hx : (fun _ : Fin 1 => e / 2) ∈ empConstraintSet LowerJumpUtility (1 / 2) := by
    refine ⟨fun _ => (half_pos he).le, ?_⟩
    simp only [LowerJumpUtility, ite_eq_left (half_pos he)]
    linarith
  have h := supportFn_le (exp_bddBelow (u := LowerJumpUtility) hp (1 / 2)) hx
  change e ≤ (fun _ => (1 : ℝ)) ⬝ᵥ (fun _ : Fin 1 => e / 2) at h
  simp only [dotProduct, Fin.sum_univ_one, one_mul] at h
  linarith

/-- **Problem 10.4:** lower semicontinuity alone does not give expenditure attainment. -/
theorem lowerJump_no_minimizer : HicksianDemand LowerJumpUtility (fun _ => 1) (1 / 2) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have he := expenditure_eq_of_mem hx
  rw [lowerJump_expenditure_zero] at he
  have hx0 : x 0 = 0 := by simpa [dotProduct] using he.symm
  have hu := hx.1.2
  norm_num [LowerJumpUtility, hx0] at hu

/-- A continuous utility with an initial flat region, used to isolate local insatiability. -/
noncomputable def FlatUtility (x : Fin 1 → ℝ) : ℝ := max (x 0 - 1) 0

/-- The flat-region example is continuous, normalized and globally unbounded. -/
theorem flatUtility_regular : Continuous FlatUtility ∧ FlatUtility 0 = 0 ∧
    ∀ v : ℝ, ∃ x ∈ nonnegOrthant 1, v < FlatUtility x := by
  refine ⟨by unfold FlatUtility; fun_prop, by norm_num [FlatUtility], fun v => ?_⟩
  let t := max v 0 + 2
  refine ⟨fun _ => t, fun _ => by dsimp [t]; linarith [le_max_right v 0], ?_⟩
  apply lt_of_lt_of_le ?_ (le_max_left _ _)
  dsimp [t]
  linarith [le_max_left v 0]

/-- The initial flat region violates local insatiability. -/
theorem flatUtility_not_locallyNonsatiated :
    ¬LocallyNonsatiated (nonnegOrthant 1) (utilityPref FlatUtility) := by
  intro h
  obtain ⟨y, hy, hd, hu⟩ := h 0 (fun _ => le_rfl) (1 / 2) (by norm_num)
  have hy0 := hy 0
  have hsmall : y 0 ≤ 1 / 2 := by
    simpa [euclidDist, Real.sqrt_sq_eq_abs, abs_of_nonneg hy0] using hd
  have hpos : 0 < FlatUtility y := by
    have hlt : FlatUtility 0 < FlatUtility y := lt_of_not_ge hu.2
    simpa only [flatUtility_regular.2.1] using hlt
  unfold FlatUtility at hpos
  rw [max_eq_right (by linarith)] at hpos
  exact lt_irrefl _ hpos

/-- Every strictly positive target costs one plus that target in the flat-region example. -/
theorem flatUtility_expenditure {v : ℝ} (hv : 0 < v) :
    expenditure FlatUtility (fun _ => 1) v = 1 + v := by
  have hx : (fun _ : Fin 1 => 1 + v) ∈ HicksianDemand FlatUtility (fun _ => 1) v := by
    refine ⟨⟨fun _ => by linarith, ?_⟩, fun y hy => ?_⟩
    · simp [FlatUtility, hv.le]
    · have h := hy.2
      change v ≤ max (y 0 - 1) 0 at h
      rcases le_max_iff.mp h with h | h
      · simp only [dotProduct, Fin.sum_univ_one, one_mul]
        linarith
      · exact False.elim ((not_le_of_gt hv) h)
  simpa [dotProduct] using expenditure_eq_of_mem hx

/-- **Problem 10.4:** continuity of utility alone does not imply joint expenditure
continuity at the lower target endpoint when local insatiability is absent. -/
theorem flatUtility_expenditure_not_continuous :
    ¬ContinuousWithinAt (fun v => expenditure FlatUtility (fun _ => 1) v) (Set.Ici 0) 0 := by
  intro h
  have he0 : expenditure FlatUtility (fun _ => 1) 0 = 0 := by
    simpa only [flatUtility_regular.2.1] using
      proposition_10_4b_zero FlatUtility (p := fun _ => 1) (fun _ => one_pos)
  have ht : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝[Set.Ici 0] 0) :=
    tendsto_id.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  have hv := h.tendsto.comp ht
  rw [he0] at hv
  have he := hv.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  have hI : ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v := self_mem_nhdsWithin
  obtain ⟨v, hv, hcost⟩ := (hI.and he).exists
  change expenditure FlatUtility (fun _ => 1) v < 1 / 2 at hcost
  rw [flatUtility_expenditure hv] at hcost
  linarith

end Kreps.ExpenditureMinimization
