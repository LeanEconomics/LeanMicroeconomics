/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.UtilityPossibilities
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.FinCases

/-!
# Nonconvex utility images and unsupported efficient points

Kreps I, Figure 8.2, pp. 180–182, and Problem 8.6, p. 195. Concave utilities
on a convex feasible domain need not have a convex image. Separately, a finite
nonconvex utility set can have an efficient point selected by no nonzero
nonnegative linear weighting.
-/

namespace Kreps.SocialChoiceEfficiency

/-- A linear utility and a concave quadratic utility on the real line. -/
def ParabolaUtilities (h : Fin 2) (x : ℝ) : ℝ := ![x, -(x ^ 2)] h

/-- Both utilities are concave on the convex real-line domain. -/
theorem parabola_utilities_concave : ∀ h, ConcaveOn ℝ Set.univ (ParabolaUtilities h) := by
  intro h
  fin_cases h
  · exact concaveOn_id convex_univ
  · exact (Even.convexOn_pow (𝕜 := ℝ) (by decide : Even 2)).neg

/-- **Problem 8.6**, the feasible utility image fails convexity. -/
theorem problem_8_6 :
    ¬Convex ℝ (Set.range (fun x : ℝ => UtilityImputation ParabolaUtilities x)) := by
  intro hc
  have hmid := hc (show UtilityImputation ParabolaUtilities (-1) ∈
      Set.range (fun x : ℝ => UtilityImputation ParabolaUtilities x) from ⟨-1, rfl⟩)
    (show UtilityImputation ParabolaUtilities 1 ∈
      Set.range (fun x : ℝ => UtilityImputation ParabolaUtilities x) from ⟨1, rfl⟩)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  obtain ⟨z, hz⟩ := hmid
  have h₀ := congrFun hz 0
  have h₁ := congrFun hz 1
  norm_num [UtilityImputation, ParabolaUtilities] at h₀ h₁
  rcases h₁ with h₁ | h₁ <;> linarith

/-- Adding all lower utility vectors restores convexity in this example. -/
theorem parabola_downward_convex :
    Convex ℝ (DownwardUtilities Set.univ ParabolaUtilities) :=
  proposition_8_10_convex convex_univ parabola_utilities_concave

/-- A three-point feasible utility image with an unsupported middle frontier point. -/
def UnsupportedUtilities (h : Fin 2) (x : Fin 3) : ℝ :=
  ![![2, 0], ![0, 2], ![1, 1]] x h

/-- Shrink the middle point to expose the failure of supporting positive linear functionals. -/
noncomputable def UnsupportedExample (h : Fin 2) (x : Fin 3) : ℝ :=
  if x = 2 then 1 / 2 else UnsupportedUtilities h x

/-- The middle point is Pareto efficient despite its position below the chord. -/
theorem unsupported_middle_efficient :
    ParetoEfficient (fun h => UtilityPref (UnsupportedExample h)) Set.univ 2 := by
  refine ⟨Set.mem_univ _, ?_⟩
  intro y _ hdom
  rw [paretoDominates_utility_iff] at hdom
  fin_cases y <;>
    norm_num [UnsupportedExample, UnsupportedUtilities, Fin.forall_fin_succ,
      Fin.exists_fin_succ] at hdom

/-- No nonzero nonnegative weighting selects the efficient middle point. -/
theorem unsupported_middle_no_weights (a : Fin 2 → ℝ) (ha : ∀ h, 0 ≤ a h) (hne : a ≠ 0) :
    ¬∀ y : Fin 3, (∑ h, a h * UnsupportedExample h y) ≤
      ∑ h, a h * UnsupportedExample h 2 := by
  intro hm
  have h₀ := hm 0
  have h₁ := hm 1
  norm_num [UnsupportedExample, UnsupportedUtilities, Fin.sum_univ_two] at h₀ h₁
  have hz₀ : a 0 = 0 := by linarith [ha 0, ha 1]
  have hz₁ : a 1 = 0 := by linarith [ha 0, ha 1]
  apply hne
  funext h
  fin_cases h <;> assumption

/-- The example violates the convexity hypothesis of Proposition 8.10. -/
theorem unsupported_downward_not_convex :
    ¬Convex ℝ (DownwardUtilities Set.univ UnsupportedExample) := by
  intro hc
  obtain ⟨a, ha, hne, hm⟩ := proposition_8_10_weights hc unsupported_middle_efficient
  exact unsupported_middle_no_weights a ha hne (fun y => hm y (Set.mem_univ _))

end Kreps.SocialChoiceEfficiency
