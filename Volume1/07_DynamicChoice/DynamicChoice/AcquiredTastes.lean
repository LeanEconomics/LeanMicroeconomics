/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.SophisticatedVegetables
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Acquired tastes with stable preferences

Kreps I, Problem 7.1(c), pp. 162–163. The stable acquired-taste objective differs
from both naive and sophisticated changing tastes. Conditional allocation reduces
the problem to a strictly concave one-variable objective.
-/

namespace Kreps.DynamicChoice

open Set

/-- The reduced acquired-taste value, with its constant `2 log 25` omitted. -/
noncomputable def acquiredTasteValue (a : ℝ) : ℝ :=
  Real.log a + (75 + a) / 25 * Real.log (100 - a) +
    (25 + a) / 25 * Real.log (25 + a) - (75 + a) / 25 * Real.log (75 + a)

/-- The marginal value of initial asparagus after optimizing all remaining consumption. -/
noncomputable def acquiredTasteMarginal (a : ℝ) : ℝ :=
  1 / a + (Real.log (100 - a) + Real.log (25 + a) - Real.log (75 + a)) / 25 -
    (75 + a) / (25 * (100 - a))

/-- Derivative of the reduced objective on its entire interior domain. -/
theorem acquiredTasteValue_hasDerivAt {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 100) :
    HasDerivAt acquiredTasteValue (acquiredTasteMarginal a) a := by
  have h0 := ha.1.ne'
  have h100 : 100 - a ≠ 0 := by linarith [ha.2]
  have h25 : 25 + a ≠ 0 := by linarith [ha.1]
  have h75 : 75 + a ≠ 0 := by linarith [ha.1]
  have hd := ((Real.hasDerivAt_log h0).add
    ((((hasDerivAt_id a).const_add 75).div_const 25).mul
      (((hasDerivAt_id a).const_sub 100).log h100))).add
    ((((hasDerivAt_id a).const_add 25).div_const 25).mul
      (((hasDerivAt_id a).const_add 25).log h25))
  convert hd.sub ((((hasDerivAt_id a).const_add 75).div_const 25).mul
    (((hasDerivAt_id a).const_add 75).log h75)) using 1
  · rfl
  · dsimp [acquiredTasteMarginal]
    field_simp
    ring

/-- The second derivative is strictly negative even near either consumption boundary. -/
theorem acquiredTasteMarginal_hasDerivAt {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 100) :
    HasDerivAt acquiredTasteMarginal
      (-(1 / a ^ 2) + 2 / ((25 + a) * (75 + a)) -
        1 / (25 * (100 - a)) - 7 / (100 - a) ^ 2) a := by
  have h0 := ha.1.ne'
  have h100 : 100 - a ≠ 0 := by linarith [ha.2]
  have h25 : 25 + a ≠ 0 := by linarith [ha.1]
  have h75 : 75 + a ≠ 0 := by linarith [ha.1]
  have hd := ((hasDerivAt_const a (1 : ℝ)).div (hasDerivAt_id a) h0).add
    ((((((hasDerivAt_id a).const_sub 100).log h100).add
      (((hasDerivAt_id a).const_add 25).log h25)).sub
      (((hasDerivAt_id a).const_add 75).log h75)).div_const 25)
  convert hd.sub (((hasDerivAt_id a).const_add 75).div
    (((hasDerivAt_id a).const_sub 100).const_mul 25) (mul_ne_zero (by norm_num) h100))
    using 1
  · rfl
  · dsimp
    field_simp
    ring

/-- A useful reciprocal bound controls the sole positive term in the second derivative. -/
theorem acquiredTaste_reciprocal_bound {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 100) :
    2 / ((25 + a) * (75 + a)) < 1 / a ^ 2 := by
  apply (div_lt_div_iff₀ (by nlinarith [ha.1] : 0 < (25 + a) * (75 + a))
    (sq_pos_of_pos ha.1)).mpr
  nlinarith [mul_pos ha.1 (sub_pos.mpr ha.2)]

/-- Strictly decreasing marginal value gives a unique interior optimum. -/
theorem acquiredTasteMarginal_strictAnti :
    StrictAntiOn acquiredTasteMarginal (Ioo (0 : ℝ) 100) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioo _ _)
    (f' := fun a => -(1 / a ^ 2) + 2 / ((25 + a) * (75 + a)) -
      1 / (25 * (100 - a)) - 7 / (100 - a) ^ 2) ?_ ?_ ?_
  · intro a ha
    exact (acquiredTasteMarginal_hasDerivAt ha).continuousAt.continuousWithinAt
  · intro a ha
    exact (acquiredTasteMarginal_hasDerivAt (interior_subset ha)).hasDerivWithinAt
  · intro a ha
    have ham := interior_subset ha
    have h := acquiredTaste_reciprocal_bound ham
    have h1 : 0 < 1 / (25 * (100 - a)) := by
      have := ham.2
      positivity
    have h2 : 0 ≤ 7 / (100 - a) ^ 2 := by positivity
    linarith

/-- The logarithmic term can be written as the log of optimal future asparagus. -/
theorem acquiredTasteMarginal_log_form {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 100) :
    acquiredTasteMarginal a =
      1 / a + Real.log ((25 + a) * (100 - a) / (75 + a)) / 25 -
        (75 + a) / (25 * (100 - a)) := by
  have h100 : 100 - a ≠ 0 := by linarith [ha.2]
  have h25 : 25 + a ≠ 0 := by linarith [ha.1]
  have h75 : 75 + a ≠ 0 := by linarith [ha.1]
  rw [Real.log_div (mul_ne_zero h25 h100) h75, Real.log_mul h25 h100]
  unfold acquiredTasteMarginal
  ring

/-- The marginal value is positive at 25; the proof uses a certified logarithm lower bound. -/
theorem acquiredTasteMarginal_at_25 : 0 < acquiredTasteMarginal 25 := by
  rw [acquiredTasteMarginal_log_form (by norm_num)]
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 75 / 2)
  norm_num at h ⊢
  linarith

/-- The marginal value is negative at 90; the proof uses a certified logarithm upper bound. -/
theorem acquiredTasteMarginal_at_90 : acquiredTasteMarginal 90 < 0 := by
  rw [acquiredTasteMarginal_log_form (by norm_num)]
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 230 / 33)
  norm_num at h ⊢
  linarith

/-- An exact interior root exists, without assuming first-order conditions are solvable. -/
theorem acquiredTaste_root_exists : ∃ a ∈ Icc (25 : ℝ) 90, acquiredTasteMarginal a = 0 := by
  have hc : ContinuousOn acquiredTasteMarginal (Icc (25 : ℝ) 90) := by
    intro a ha
    exact (acquiredTasteMarginal_hasDerivAt
      ⟨by linarith [ha.1], by linarith [ha.2]⟩).continuousAt.continuousWithinAt
  exact intermediate_value_Icc' (by norm_num : (25 : ℝ) ≤ 90) hc
    ⟨acquiredTasteMarginal_at_90.le, acquiredTasteMarginal_at_25.le⟩

/-- Exact initial asparagus in the acquired-taste optimum. -/
noncomputable def acquiredAsparagus : ℝ := Classical.choose acquiredTaste_root_exists

/-- The optimal initial asparagus satisfies the root equation and certified bounds. -/
theorem acquiredAsparagus_spec : acquiredAsparagus ∈ Icc (25 : ℝ) 90 ∧
    acquiredTasteMarginal acquiredAsparagus = 0 :=
  Classical.choose_spec acquiredTaste_root_exists

/-- The reduced acquired-taste objective is globally maximized by the constructed root. -/
theorem acquiredTasteValue_optimal {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 100) :
    acquiredTasteValue x ≤ acquiredTasteValue acquiredAsparagus := by
  obtain ⟨ha0, ha1⟩ := acquiredAsparagus_spec.1
  have ha : acquiredAsparagus ∈ Ioo (0 : ℝ) 100 := ⟨by linarith, by linarith⟩
  have hz := acquiredAsparagus_spec.2
  have hanti := acquiredTasteMarginal_strictAnti.antitoneOn
  rcases le_total x acquiredAsparagus with h | h
  · have hsub : Icc x acquiredAsparagus ⊆ Ioo (0 : ℝ) 100 := by
      intro a ha'
      exact ⟨hx.1.trans_le ha'.1, ha'.2.trans_lt ha.2⟩
    have hm : MonotoneOn acquiredTasteValue (Icc x acquiredAsparagus) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (f' := acquiredTasteMarginal) ?_ ?_ ?_
      · intro a ha'
        exact (acquiredTasteValue_hasDerivAt (hsub ha')).continuousAt.continuousWithinAt
      · intro a ha'
        exact (acquiredTasteValue_hasDerivAt (hsub (interior_subset ha'))).hasDerivWithinAt
      · intro a ha'
        have hi := interior_subset ha'
        simpa [hz] using hanti (hsub hi) ha hi.2
    exact hm ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
  · have hsub : Icc acquiredAsparagus x ⊆ Ioo (0 : ℝ) 100 := by
      intro a ha'
      exact ⟨ha.1.trans_le ha'.1, ha'.2.trans_lt hx.2⟩
    have hm : AntitoneOn acquiredTasteValue (Icc acquiredAsparagus x) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (f' := acquiredTasteMarginal) ?_ ?_ ?_
      · intro a ha'
        exact (acquiredTasteValue_hasDerivAt (hsub ha')).continuousAt.continuousWithinAt
      · intro a ha'
        exact (acquiredTasteValue_hasDerivAt (hsub (interior_subset ha'))).hasDerivWithinAt
      · intro a ha'
        have hi := interior_subset ha'
        simpa [hz] using hanti ha (hsub hi) hi.1
    exact hm ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h

/-- Conditional taste weights on future asparagus, current broccoli and future broccoli. -/
noncomputable def acquiredTailWeights (a : ℝ) : Fin 3 → ℝ := ![1 + a / 25, 1, 1]

/-- Optimal remaining purchases after fixing initial asparagus. -/
noncomputable def acquiredTail (a : ℝ) : Fin 3 → ℝ :=
  ![(25 + a) * (100 - a) / (75 + a),
    25 * (100 - a) / (75 + a), 25 * (100 - a) / (75 + a)]

/-- Conditional allocation is strictly positive on the whole economically relevant interior. -/
theorem acquiredTail_pos {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 100) :
    ∀ i, 0 < acquiredTail a i := by
  have h0 := ha.1
  have h100 : 0 < 100 - a := sub_pos.mpr ha.2
  intro i
  fin_cases i
  · change 0 < (25 + a) * (100 - a) / (75 + a)
    positivity
  · change 0 < 25 * (100 - a) / (75 + a)
    positivity
  · change 0 < 25 * (100 - a) / (75 + a)
    positivity

/-- Conditional purchases exhaust the remaining wealth. -/
theorem acquiredTail_budget {a : ℝ} (ha : 0 ≤ a) :
    (∑ i, acquiredTail a i) = 100 - a := by
  have hn : 75 + a ≠ 0 := by linarith
  simp [acquiredTail, Fin.sum_univ_succ]
  field_simp
  ring

/-- The conditional allocation is a global logarithmic optimum. -/
theorem acquiredTail_optimal {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 100)
    (x : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hbudget : (∑ i, x i) ≤ 100 - a) :
    logAllocationUtility (acquiredTailWeights a) x ≤
      logAllocationUtility (acquiredTailWeights a) (acquiredTail a) := by
  have h0 := ha.1
  have h100 : 0 < 100 - a := sub_pos.mpr ha.2
  have hn : 75 + a ≠ 0 := by linarith
  refine logAllocation_optimal _ _ ?_ (acquiredTail_pos ha)
    (k := (75 + a) / (25 * (100 - a))) (by positivity) ?_ x hx ?_
  · intro i
    fin_cases i
    · change 0 ≤ 1 + a / 25
      positivity
    · norm_num [acquiredTailWeights]
    · norm_num [acquiredTailWeights]
  · intro i
    fin_cases i <;> simp [acquiredTailWeights, acquiredTail] <;> field_simp
  · simpa [acquiredTail_budget ha.1.le] using hbudget

/-- The full plan at a given initial asparagus quantity. -/
noncomputable def acquiredPlan (a : ℝ) : Fin 4 → ℝ :=
  ![a, acquiredTail a 0, acquiredTail a 1, acquiredTail a 2]

/-- The acquired-taste utility weights of a full consumption vector. -/
noncomputable def acquiredWeights (a : ℝ) : Fin 4 → ℝ := ![1, 1 + a / 25, 1, 1]

/-- The acquired-taste utility extends to the boundary by negative infinity. -/
noncomputable def acquiredVegetableUtility (x : Fin 4 → ℝ) : EReal :=
  extendedLogUtility (acquiredWeights (x 0)) x

/-- The reduced objective exactly equals optimized full-plan utility, up to its stated constant. -/
theorem acquiredPlan_value {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 100) :
    logAllocationUtility (acquiredWeights a) (acquiredPlan a) =
      acquiredTasteValue a + 2 * Real.log 25 := by
  have h100 : 100 - a ≠ 0 := by linarith [ha.2]
  have h25 : 25 + a ≠ 0 := by linarith [ha.1]
  have h75 : 75 + a ≠ 0 := by linarith [ha.1]
  simp [logAllocationUtility, acquiredWeights, acquiredPlan, acquiredTail,
    Fin.sum_univ_succ, Real.log_div (mul_ne_zero h25 h100) h75,
    Real.log_div (mul_ne_zero (by norm_num : (25 : ℝ) ≠ 0) h100) h75,
    Real.log_mul h25 h100, Real.log_mul (by norm_num : (25 : ℝ) ≠ 0) h100,
    acquiredTasteValue]
  ring

/-- The exact acquired-taste optimum consumes the chosen root initially. -/
noncomputable def acquiredVegetables : Fin 4 → ℝ := acquiredPlan acquiredAsparagus

/-- The full acquired-taste optimum has no zero-consumption coordinates. -/
theorem acquiredVegetables_pos : ∀ i, 0 < acquiredVegetables i := by
  obtain ⟨ha0, ha1⟩ := acquiredAsparagus_spec.1
  have ha : acquiredAsparagus ∈ Ioo (0 : ℝ) 100 := ⟨by linarith, by linarith⟩
  have ht := acquiredTail_pos ha
  intro i
  fin_cases i
  · exact ha.1
  · exact ht 0
  · exact ht 1
  · exact ht 2

/-- Commitment and sequential consumption use exactly the original budget. -/
theorem acquiredVegetables_budget : (∑ i, acquiredVegetables i) = 100 := by
  have ht := acquiredTail_budget (a := acquiredAsparagus)
    (by linarith [acquiredAsparagus_spec.1.1])
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at ht
  change acquiredTail acquiredAsparagus 0 +
    (acquiredTail acquiredAsparagus 1 + acquiredTail acquiredAsparagus 2) =
      100 - acquiredAsparagus at ht
  simp [acquiredVegetables, acquiredPlan, Fin.sum_univ_succ]
  linarith

/-- Global commitment optimality for every feasible full consumption vector. -/
theorem acquiredVegetables_optimal (x : Fin 4 → ℝ) (hbudget : (∑ i, x i) ≤ 100) :
    acquiredVegetableUtility x ≤ acquiredVegetableUtility acquiredVegetables := by
  classical
  by_cases hx : ∀ i, 0 < x i
  · have hsum : x 0 + (x 1 + (x 2 + x 3)) ≤ 100 := by
      simpa [Fin.sum_univ_succ] using hbudget
    have ha : x 0 ∈ Ioo (0 : ℝ) 100 :=
      ⟨hx 0, by linarith [hx 1, hx 2, hx 3]⟩
    have ht := acquiredTail_optimal ha (![x 1, x 2, x 3])
      (by
        intro i
        fin_cases i
        · exact hx 1
        · exact hx 2
        · exact hx 3)
      (by simpa [Fin.sum_univ_succ] using (show x 1 + (x 2 + x 3) ≤ 100 - x 0 by
        linarith))
    have hc : logAllocationUtility (acquiredWeights (x 0)) x ≤
        logAllocationUtility (acquiredWeights (x 0)) (acquiredPlan (x 0)) := by
      simp [logAllocationUtility, acquiredTailWeights, Fin.sum_univ_succ] at ht
      simp [logAllocationUtility, acquiredWeights, acquiredPlan, Fin.sum_univ_succ]
      linarith
    have har : acquiredAsparagus ∈ Ioo (0 : ℝ) 100 :=
      ⟨by linarith [acquiredAsparagus_spec.1.1], by linarith [acquiredAsparagus_spec.1.2]⟩
    have hv : logAllocationUtility (acquiredWeights (x 0)) (acquiredPlan (x 0)) ≤
        logAllocationUtility (acquiredWeights acquiredAsparagus)
          (acquiredPlan acquiredAsparagus) := by
      rw [acquiredPlan_value ha, acquiredPlan_value har]
      linarith [acquiredTasteValue_optimal ha]
    have hpos : ∀ i, 0 < acquiredPlan acquiredAsparagus i := acquiredVegetables_pos
    change extendedLogUtility (acquiredWeights (x 0)) x ≤
      extendedLogUtility (acquiredWeights acquiredAsparagus) (acquiredPlan acquiredAsparagus)
    simpa [extendedLogUtility, hx, hpos] using EReal.coe_le_coe (hc.trans hv)
  · simp [acquiredVegetableUtility, extendedLogUtility, hx]

/-- The commitment optimum prescribes exactly the later self's optimum from its savings. -/
theorem acquiredVegetables_sequential :
    futureVegetables (acquiredVegetables 0)
      (acquiredVegetables 1 + acquiredVegetables 3) =
        ![acquiredVegetables 1, acquiredVegetables 3] := by
  have h50 : 50 + acquiredAsparagus ≠ 0 := by
    linarith [acquiredAsparagus_spec.1.1]
  have h75 : 75 + acquiredAsparagus ≠ 0 := by
    linarith [acquiredAsparagus_spec.1.1]
  funext i
  fin_cases i <;>
    simp [futureVegetables, acquiredVegetables, acquiredPlan, acquiredTail] <;> field_simp
  all_goals ring

/-- Problem 7.1(c): stable acquired tastes yield a globally optimal, dynamically consistent plan. -/
theorem problem_7_1c :
    (∀ x : Fin 4 → ℝ, (∑ i, x i) ≤ 100 →
      acquiredVegetableUtility x ≤ acquiredVegetableUtility acquiredVegetables) ∧
    (∑ i, acquiredVegetables i) = 100 ∧
    futureVegetables (acquiredVegetables 0)
      (acquiredVegetables 1 + acquiredVegetables 3) =
        ![acquiredVegetables 1, acquiredVegetables 3] :=
  ⟨acquiredVegetables_optimal, acquiredVegetables_budget, acquiredVegetables_sequential⟩

end Kreps.DynamicChoice
