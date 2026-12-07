/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.WelfareGeometry
import SocialChoiceEfficiency.SharingCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Necessary zero weights and inefficient tied maxima

Kreps I, Figure 8.3, pp. 182–183. The flat-left, curved-right utility frontier
`(t, -(max t 0)^2)` realizes the geometric mechanism in the figure. Selecting
the efficient junction requires zero weight on the first person's utility;
that weighting also selects inefficient points to the left.
-/

namespace Kreps.SocialChoiceEfficiency

/-- The horizontal-left and smoothly descending-right utility curve of Figure 8.3. -/
def FlatFrontierUtility (h : Fin 2) (t : ℝ) : ℝ := ![t, -(max t 0) ^ 2] h

/-- The curve arises from concave utilities on a convex domain. -/
theorem flat_frontier_concave : ∀ h, ConcaveOn ℝ Set.univ (FlatFrontierUtility h) := by
  intro h
  fin_cases h
  · exact concaveOn_id convex_univ
  · have hc : ConvexOn ℝ Set.univ (fun t : ℝ => max t 0) :=
      (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)
    exact (hc.pow (fun t _ => le_max_right t 0) 2).neg

/-- Its downward utility possibility set has exactly the convexity required by Proposition 8.10. -/
theorem flat_frontier_downward_convex :
    Convex ℝ (DownwardUtilities Set.univ FlatFrontierUtility) :=
  proposition_8_10_convex convex_univ flat_frontier_concave

/-- The junction at zero is efficient. -/
theorem flat_frontier_zero_efficient :
    ParetoEfficient (fun h => UtilityPref (FlatFrontierUtility h)) Set.univ 0 := by
  refine ⟨Set.mem_univ _, ?_⟩
  intro t _ hdom
  rw [paretoDominates_utility_iff] at hdom
  have ht := hdom.1 0
  have hv := hdom.1 1
  norm_num [FlatFrontierUtility] at ht hv
  have hz : t = 0 := le_antisymm hv ht
  subst t
  obtain ⟨i, hi⟩ := hdom.2
  exact lt_irrefl _ hi

/-- A weighting selecting the efficient junction must give household 1 zero weight. -/
theorem flat_frontier_requires_zero_weight (a : Fin 2 → ℝ) (ha : ∀ h, 0 ≤ a h)
    (hm : ∀ t : ℝ, (∑ h, a h * FlatFrontierUtility h t) ≤
      ∑ h, a h * FlatFrontierUtility h 0) : a 0 = 0 := by
  have hd : HasDerivAt (fun t : ℝ => a 0 * t - a 1 * t ^ 2) (a 0) 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).const_mul (a 0)).sub
      (((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul (a 1)) using 1
    simp
  have he := right_maximum_derivative_nonpos (by norm_num : (0 : ℝ) < 1) hd
    (fun t ht => by
      have hh := hm t
      norm_num [FlatFrontierUtility, Fin.sum_univ_two, max_eq_left ht.1] at hh ⊢
      linarith)
  exact le_antisymm he (ha 0)

/-- Giving only household 2 weight selects both the efficient junction and the inefficient left. -/
theorem flat_frontier_inefficient_tied_maximum :
    (∀ t : ℝ, (∑ h : Fin 2, (![0, 1] h) * FlatFrontierUtility h t) ≤ 0) ∧
      (∑ h : Fin 2, (![0, 1] h) * FlatFrontierUtility h 0) = 0 ∧
      (∑ h : Fin 2, (![0, 1] h) * FlatFrontierUtility h (-1)) = 0 ∧
      ¬ParetoEfficient (fun h => UtilityPref (FlatFrontierUtility h)) Set.univ (-1) := by
  refine ⟨?_, by norm_num [Fin.sum_univ_two, FlatFrontierUtility],
    by norm_num [Fin.sum_univ_two, FlatFrontierUtility], ?_⟩
  · intro t
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, one_mul, zero_add, FlatFrontierUtility]
    nlinarith [sq_nonneg (max t 0)]
  · intro he
    apply he.2 0 (Set.mem_univ _)
    rw [paretoDominates_utility_iff]
    norm_num [FlatFrontierUtility, Fin.forall_fin_succ, Fin.exists_fin_succ]

end Kreps.SocialChoiceEfficiency
