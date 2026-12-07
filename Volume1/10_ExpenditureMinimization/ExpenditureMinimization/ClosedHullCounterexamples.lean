/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ExpenditureMinimization.ComprehensiveHull
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Closedness counterexamples

Kreps I, Problem 10.2, p. 255. A closed hyperbola outside the nonnegative
orthant has a nonclosed comprehensive convex hull. Even inside the orthant,
a closed hyperbola together with the origin can have a nonclosed convex hull.
-/

namespace Kreps.ExpenditureMinimization

open Filter Topology

/-- A closed hyperbola in the second quadrant. -/
def NegativeHyperbola : Set (Fin 2 → ℝ) :=
  {x | x 0 ≤ 0 ∧ x 0 * x 1 = -1}

/-- The hyperbola's polynomial description makes it closed. -/
theorem negativeHyperbola_closed : IsClosed NegativeHyperbola :=
  (isClosed_le (continuous_apply 0) continuous_const).inter
    (isClosed_eq ((continuous_apply 0).mul (continuous_apply 1)) continuous_const)

/-- Every convex mixture on the negative hyperbola has strictly positive second coordinate. -/
theorem negativeHyperbola_hull_positive {x : Fin 2 → ℝ}
    (hx : x ∈ convexHull ℝ NegativeHyperbola) : 0 < x 1 := by
  apply convexHull_min (t := {x : Fin 2 → ℝ | 0 < x 1}) ?_ ?_ hx
  · intro y hy
    by_contra hn
    have hh := mul_nonneg_of_nonpos_of_nonpos hy.1 (le_of_not_gt hn)
    linarith [hy.2]
  · intro a ha b hb α β hα hβ hab
    change 0 < α * a 1 + β * b 1
    rcases hα.eq_or_lt with h | h
    · have hβ1 : β = 1 := by linarith
      simpa only [← h, zero_mul, zero_add, hβ1, one_mul] using (show 0 < b 1 from hb)
    · exact add_pos_of_pos_of_nonneg (mul_pos h ha) (mul_nonneg hβ hb.le)

/-- The origin is a limit point missing from the comprehensive convex hull. -/
theorem negativeHyperbola_hull_not_closed :
    ¬ IsClosed (ComprehensiveConvexHull NegativeHyperbola) := by
  intro hc
  let z : ℕ → Fin 2 → ℝ := fun n => ![0, 1 / ((n : ℝ) + 1)]
  have hz : ∀ n, z n ∈ ComprehensiveConvexHull NegativeHyperbola := by
    intro n
    have hn : (n : ℝ) + 1 > 0 := by positivity
    refine ⟨![-((n : ℝ) + 1), 1 / ((n : ℝ) + 1)], subset_convexHull ℝ _ ?_, ?_⟩
    · constructor
      · change -((n : ℝ) + 1) ≤ 0
        linarith
      · dsimp
        field_simp
    · intro i
      fin_cases i
      · change -((n : ℝ) + 1) ≤ 0
        linarith
      · exact le_rfl
  have ht : Tendsto z atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · simp [z]
    · simpa [z] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨x, hx, hx0⟩ := hc.mem_of_tendsto ht (Eventually.of_forall hz)
  exact (not_le_of_gt (negativeHyperbola_hull_positive hx)) (hx0 1)

/-- The nonnegative hyperbola with the origin adjoined is closed. -/
def PositiveHyperbolaWithOrigin : Set (Fin 2 → ℝ) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 * x 1 = 1} ∪ {0}

/-- Both the positive hyperbola and the singleton origin are closed. -/
theorem positiveHyperbolaWithOrigin_closed : IsClosed PositiveHyperbolaWithOrigin :=
  ((isClosed_le continuous_const (continuous_apply 0)).inter
    ((isClosed_le continuous_const (continuous_apply 1)).inter
      (isClosed_eq ((continuous_apply 0).mul (continuous_apply 1)) continuous_const))).union
        isClosed_singleton

/-- All points of the second example are in the nonnegative orthant. -/
theorem positiveHyperbolaWithOrigin_nonnegative :
    PositiveHyperbolaWithOrigin ⊆ {x : Fin 2 → ℝ | 0 ≤ x} := by
  rintro x (hx | hx)
  · intro i
    fin_cases i
    · exact hx.1
    · exact hx.2.1
  · rcases hx with rfl
    exact fun _ => le_rfl

/-- A convex mixture is either the origin or has positive second coordinate. -/
theorem positiveHyperbola_hull_positive_or_zero {x : Fin 2 → ℝ}
    (hx : x ∈ convexHull ℝ PositiveHyperbolaWithOrigin) : 0 < x 1 ∨ x = 0 := by
  apply convexHull_min (t := {x : Fin 2 → ℝ | 0 < x 1 ∨ x = 0}) ?_ ?_ hx
  · rintro y (hy | hy)
    · left
      by_contra hn
      have hy0 : y 1 = 0 := le_antisymm (le_of_not_gt hn) hy.2.1
      simp [hy0] at hy
    · exact Or.inr hy
  · intro a ha b hb α β hα hβ hab
    rcases ha with ha | rfl <;> rcases hb with hb | rfl
    · left
      change 0 < α * a 1 + β * b 1
      rcases hα.eq_or_lt with h | h
      · have hβ1 : β = 1 := by linarith
        simpa only [← h, zero_mul, zero_add, hβ1, one_mul] using hb
      · exact add_pos_of_pos_of_nonneg (mul_pos h ha) (mul_nonneg hβ hb.le)
    · rcases hα.eq_or_lt with h | h
      · right; simp [← h]
      · left; simpa using mul_pos h ha
    · rcases hβ.eq_or_lt with h | h
      · right; simp [← h]
      · left; simpa using mul_pos h hb
    · right; simp

/-- **Problem 10.2:** convex hull need not preserve closedness, even in the orthant. -/
theorem positiveHyperbola_hull_not_closed :
    ¬ IsClosed (convexHull ℝ PositiveHyperbolaWithOrigin) := by
  intro hc
  let z : ℕ → Fin 2 → ℝ := fun n => ![1, (1 / ((n : ℝ) + 1)) ^ 2]
  have hz : ∀ n, z n ∈ convexHull ℝ PositiveHyperbolaWithOrigin := by
    intro n
    let a : ℝ := 1 / ((n : ℝ) + 1)
    have hn : (n : ℝ) + 1 > 0 := by positivity
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have ha1 : a ≤ 1 := by dsimp [a]; apply (div_le_one hn).mpr; linarith
    have hx : ![(n : ℝ) + 1, a] ∈ PositiveHyperbolaWithOrigin := by
      left
      refine ⟨hn.le, ha, ?_⟩
      dsimp [a]
      field_simp
    have hzero : (0 : Fin 2 → ℝ) ∈ PositiveHyperbolaWithOrigin := Or.inr rfl
    have hm := convex_convexHull ℝ PositiveHyperbolaWithOrigin
      (subset_convexHull ℝ _ hx) (subset_convexHull ℝ _ hzero)
      ha (sub_nonneg.mpr ha1) (show a + (1 - a) = 1 by ring)
    convert hm using 1
    ext i
    fin_cases i
    · simp [z, a, hn.ne']
    · simp [z, a, pow_two]
  have ht : Tendsto z atTop (𝓝 ![1, 0]) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · simp [z]
    · simpa [z] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
  have hm := positiveHyperbola_hull_positive_or_zero
    (hc.mem_of_tendsto ht (Eventually.of_forall hz))
  rcases hm with hm | hm
  · norm_num at hm
  · have h := congrFun hm 0
    norm_num at h

/-- **Problem 10.2:** explicit witnesses for both false closedness assertions. -/
theorem problem_10_2 :
    (∃ X : Set (Fin 2 → ℝ), IsClosed X ∧ ¬ IsClosed (ComprehensiveConvexHull X)) ∧
    (∃ X : Set (Fin 2 → ℝ), IsClosed X ∧ (∀ x ∈ X, 0 ≤ x) ∧
      ¬ IsClosed (convexHull ℝ X)) :=
  ⟨⟨NegativeHyperbola, negativeHyperbola_closed, negativeHyperbola_hull_not_closed⟩,
    ⟨PositiveHyperbolaWithOrigin, positiveHyperbolaWithOrigin_closed,
      fun _ hx => positiveHyperbolaWithOrigin_nonnegative hx, positiveHyperbola_hull_not_closed⟩⟩

end Kreps.ExpenditureMinimization
