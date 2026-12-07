/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.ParetoSeparation

/-!
# Utility possibilities and Bergsonian welfare functionals

Kreps I, Proposition 8.10, pp. 178–180. The feasible set is arbitrary in the
supporting-weights theorem. Convex feasible states and concave utilities supply a
separate sufficient condition for convexity of the downward utility possibility set.
-/

namespace Kreps.SocialChoiceEfficiency

variable {H X : Type*}

/-- All utility vectors weakly below the utility imputation of some feasible state. -/
def DownwardUtilities (A : Set X) (u : H → X → ℝ) : Set (H → ℝ) :=
  {v | ∃ x ∈ A, ∀ h, v h ≤ u h x}

/-- The feasible utility set includes every downward adjustment of a feasible vector. -/
theorem downwardUtilities_down {A : Set X} {u : H → X → ℝ}
    {v w : H → ℝ} (hv : v ∈ DownwardUtilities A u) (hw : w ≤ v) :
    w ∈ DownwardUtilities A u := by
  obtain ⟨x, hx, hux⟩ := hv
  exact ⟨x, hx, fun h => (hw h).trans (hux h)⟩

/-- Efficiency of a state is equivalent to efficiency of its utility imputation. -/
theorem efficient_iff_utility_frontier {A : Set X} {u : H → X → ℝ} {x : X} (hx : x ∈ A) :
    ParetoEfficient (fun h => UtilityPref (u h)) A x ↔
      UtilityImputation u x ∈ paretoFrontier (DownwardUtilities A u) := by
  constructor
  · intro h
    refine ⟨⟨x, hx, fun _ => le_rfl⟩, ?_⟩
    rintro ⟨v, ⟨y, hy, hv⟩, hle, i, hi⟩
    apply h.2 y hy
    exact (paretoDominates_utility_iff u y x).mpr
      ⟨fun j => (hle j).trans (hv j), i, hi.trans_le (hv i)⟩
  · intro h
    refine ⟨hx, fun y hy hdom => ?_⟩
    obtain ⟨hle, i, hi⟩ := (paretoDominates_utility_iff u y x).mp hdom
    exact h.2 ⟨UtilityImputation u y, ⟨y, hy, fun _ => le_rfl⟩, hle, i, hi⟩

/-- **Proposition 8.10**, each efficient state maximizes a nonzero nonnegative weighted sum. -/
theorem proposition_8_10_weights [Fintype H] [Nonempty H]
    {A : Set X} {u : H → X → ℝ} (hc : Convex ℝ (DownwardUtilities A u))
    {x : X} (hx : ParetoEfficient (fun h => UtilityPref (u h)) A x) :
    ∃ a : H → ℝ, (∀ h, 0 ≤ a h) ∧ a ≠ 0 ∧
      ∀ y ∈ A, ∑ h, a h * u h y ≤ ∑ h, a h * u h x := by
  obtain ⟨a, ha, hne, hmax⟩ := proposition_16_E_2_ii hc
    (fun _ hv _ hw => downwardUtilities_down hv hw)
    ((efficient_iff_utility_frontier hx.1).mp hx)
  exact ⟨a, ha, hne, fun y hy => hmax _ ⟨y, hy, fun _ => le_rfl⟩⟩

/-- **Proposition 8.10**, concave utilities on a convex domain have convex possibilities. -/
theorem proposition_8_10_convex [AddCommGroup X] [Module ℝ X]
    {A : Set X} {u : H → X → ℝ} (hA : Convex ℝ A)
    (hu : ∀ h, ConcaveOn ℝ A (u h)) : Convex ℝ (DownwardUtilities A u) := by
  rintro v ⟨x, hx, hv⟩ w ⟨y, hy, hw⟩ a b ha hb hab
  refine ⟨a • x + b • y, hA hx hy ha hb hab, fun i => ?_⟩
  have hconc := (hu i).2 hx hy ha hb hab
  change a * v i + b * w i ≤ u i (a • x + b • y)
  exact (add_le_add (mul_le_mul_of_nonneg_left (hv i) ha)
    (mul_le_mul_of_nonneg_left (hw i) hb)).trans hconc

/-- Strictly positive weights give efficient maximizers, with no convexity requirement. -/
theorem positive_weights_efficient [Fintype H] {A : Set X} {u : H → X → ℝ}
    {a : H → ℝ} (ha : ∀ h, 0 < a h) {x : X} (hx : x ∈ A)
    (hmax : ∀ y ∈ A, ∑ h, a h * u h y ≤ ∑ h, a h * u h x) :
    ParetoEfficient (fun h => UtilityPref (u h)) A x :=
  proposition_8_9 (positive_weighted_sum_strictMono ha) hx hmax

end Kreps.SocialChoiceEfficiency
