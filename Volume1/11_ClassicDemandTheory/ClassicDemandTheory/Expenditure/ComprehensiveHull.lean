/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.Expenditure.Basic
import Mathlib.Analysis.Convex.Combination

/-!
Attributed local copy of
  Volume1/10_ExpenditureMinimization/ExpenditureMinimization/ComprehensiveHull.lean
at commit 5fcb2da. Only namespaces, imports, documentation and layout are adapted.

# Comprehensive convex hulls

Kreps I, Definition 10.7 and Propositions 10.8 and 10.10, pp. 240–242.
The hull consists of vectors above a convex combination of the original set.
This definition works in the whole commodity space. Nonnegativity is required
separately where the book uses it, in particular in the later closedness result.
-/

namespace Kreps.ClassicDemandTheory.Expenditure

open ClassicalDemand ConsumerChoice

variable {k : ℕ}

/-- **Definition 10.7:** upward closure of the convex hull of a set. -/
def ComprehensiveConvexHull (X : Set (Fin k → ℝ)) : Set (Fin k → ℝ) :=
  {x | ∃ y ∈ convexHull ℝ X, y ≤ x}

/-- Every original point belongs to its comprehensive convex hull. -/
theorem subset_comprehensiveConvexHull (X : Set (Fin k → ℝ)) :
    X ⊆ ComprehensiveConvexHull X := fun x hx =>
  ⟨x, subset_convexHull ℝ X hx, le_rfl⟩

/-- The comprehensive convex hull is comprehensive upward. -/
theorem comprehensiveConvexHull_upward {X : Set (Fin k → ℝ)} {x y : Fin k → ℝ}
    (hx : x ∈ ComprehensiveConvexHull X) (hxy : x ≤ y) :
    y ∈ ComprehensiveConvexHull X := by
  obtain ⟨z, hz, hzx⟩ := hx
  exact ⟨z, hz, hzx.trans hxy⟩

/-- The comprehensive convex hull is convex. -/
theorem comprehensiveConvexHull_convex (X : Set (Fin k → ℝ)) :
    Convex ℝ (ComprehensiveConvexHull X) := by
  rintro x ⟨x', hx', hxx⟩ y ⟨y', hy', hyy⟩ a b ha hb hab
  refine ⟨a • x' + b • y', (convex_convexHull ℝ X) hx' hy' ha hb hab, ?_⟩
  intro i
  exact add_le_add (mul_le_mul_of_nonneg_left (hxx i) ha)
    (mul_le_mul_of_nonneg_left (hyy i) hb)

/-- **Definition 10.7:** this hull is contained in every convex comprehensive superset. -/
theorem comprehensiveConvexHull_minimal {X Y : Set (Fin k → ℝ)} (hXY : X ⊆ Y)
    (hY : Convex ℝ Y) (hup : ∀ x ∈ Y, ∀ y, x ≤ y → y ∈ Y) :
    ComprehensiveConvexHull X ⊆ Y := by
  rintro x ⟨y, hy, hyx⟩
  exact hup y (convexHull_min hXY hY hy) x hyx

/-- A set equals its comprehensive convex hull precisely when convex and comprehensive. -/
theorem comprehensiveConvexHull_eq_iff (X : Set (Fin k → ℝ)) :
    ComprehensiveConvexHull X = X ↔
      Convex ℝ X ∧ ∀ x ∈ X, ∀ y, x ≤ y → y ∈ X := by
  constructor
  · intro h
    refine ⟨h ▸ comprehensiveConvexHull_convex X, ?_⟩
    intro x hx y hxy
    rw [← h] at hx ⊢
    exact comprehensiveConvexHull_upward hx hxy
  · rintro ⟨hc, hup⟩
    exact Set.Subset.antisymm (comprehensiveConvexHull_minimal Set.Subset.rfl hc hup)
      (subset_comprehensiveConvexHull X)

/-- **Proposition 10.8:** finite convex combinations followed by an upward increase. -/
theorem proposition_10_8 {X : Set (Fin k → ℝ)} {x : Fin k → ℝ} :
    x ∈ ComprehensiveConvexHull X ↔
      ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (z : ι → (Fin k → ℝ)),
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, z i ∈ X) ∧ (∑ i, w i • z i) ≤ x := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨ι, fi, w, z, hw, hsum, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hy
    exact ⟨ι, fi, w, z, hw, hsum, hz, hyx⟩
  · rintro ⟨ι, fi, w, z, hw, hsum, hz, hle⟩
    exact ⟨_, mem_convexHull_of_exists_fintype w z hw hsum hz rfl, hle⟩

/-- **Proposition 10.10:** monotone quasiconcave utility has exactly comprehensive convex
upper contour sets, with no continuity assumption. -/
theorem proposition_10_10 (u : (Fin k → ℝ) → ℝ) :
    (QuasiconcaveOn ℝ (nonnegOrthant k) u ∧ MonotoneOn u (nonnegOrthant k)) ↔
      ∀ v, ComprehensiveConvexHull (empConstraintSet u v) = empConstraintSet u v := by
  constructor
  · rintro ⟨hq, hm⟩ v
    apply (comprehensiveConvexHull_eq_iff _).mpr
    refine ⟨hq v, ?_⟩
    intro x hx y hxy
    have hy : y ∈ nonnegOrthant k := fun i => (hx.1 i).trans (hxy i)
    exact ⟨hy, hx.2.trans (hm hx.1 hy hxy)⟩
  · intro h
    refine ⟨fun v => ((comprehensiveConvexHull_eq_iff _).mp (h v)).1, ?_⟩
    intro x hx y _ hxy
    exact (((comprehensiveConvexHull_eq_iff _).mp (h (u x))).2 x ⟨hx, le_rfl⟩ y hxy).2

end Kreps.ClassicDemandTheory.Expenditure
