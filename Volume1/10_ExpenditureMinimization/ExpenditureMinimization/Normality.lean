/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ExpenditureMinimization.ConsumerDuality

/-!
# Normal and Hicks-normal commodities

Kreps I, Problem 10.7, p. 256. Both definitions compare every pair of selected
bundles from the full correspondences. Income zero and utility equal to the
zero-bundle utility are included. Normality implies Hicks-normality under
continuity alone; local insatiability supplies the converse.
-/

namespace Kreps.ExpenditureMinimization

open ClassicalDemand ConsumerChoice

variable {k : ℕ}

/-- **Problem 10.7:** every larger-income optimum consumes weakly more of this good. -/
def NormalGood (u : (Fin k → ℝ) → ℝ) (i : Fin k) : Prop :=
  ∀ p, StrictlyPositive p → ∀ y y', 0 ≤ y' → y' < y →
    ∀ x ∈ walrasianDemand u p y, ∀ x' ∈ walrasianDemand u p y', x' i ≤ x i

/-- **Problem 10.7:** every larger-utility expenditure minimizer consumes weakly more. -/
def HicksNormalGood (u : (Fin k → ℝ) → ℝ) (i : Fin k) : Prop :=
  ∀ p, StrictlyPositive p → ∀ v v', u 0 ≤ v' → v' < v →
    ∀ x ∈ HicksianDemand u p v, ∀ x' ∈ HicksianDemand u p v', x' i ≤ x i

/-- Normality implies Hicks-normality under continuous utility, without local insatiability. -/
theorem normalGood_hicksNormalGood {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {i : Fin k} (hn : NormalGood u i) :
    HicksNormalGood u i := by
  intro p hp v v' hv' hv x hx x' hx'
  have hux := proposition_10_2d hu hp (hv'.trans hv.le) hx
  have hux' := proposition_10_2d hu hp hv' hx'
  have hm : x ∈ walrasianDemand u p (p ⬝ᵥ x) :=
    modified_expenditure_implies_consumer hu hp hx.1.1 (by rwa [hux])
  have hm' : x' ∈ walrasianDemand u p (p ⬝ᵥ x') :=
    modified_expenditure_implies_consumer hu hp hx'.1.1 (by rwa [hux'])
  have hcost : p ⬝ᵥ x' < p ⬝ᵥ x := by
    by_contra h
    have hc := hm'.2 x ⟨hx.1.1, le_of_not_gt h⟩
    rw [hux, hux'] at hc
    exact (not_le_of_gt hv) hc
  exact hn p hp _ _ (Finset.sum_nonneg fun j _ => mul_nonneg (hp j).le (hx'.1.1 j))
    hcost x hm x' hm'

/-- Under continuity and local insatiability, Hicks-normality implies normality. -/
theorem hicksNormalGood_normalGood {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {i : Fin k} (hn : HicksNormalGood u i) : NormalGood u i := by
  intro p hp y y' hy' hy x hx x' hx'
  have hr := representsOn_utilityPref (nonnegOrthant k) u
  have hux' : u 0 ≤ u x' := hx'.2 0 (zero_mem_budgetSet p hy')
  have hv : u x' < u x := by
    have h := proposition_3_D_3_ii_wealth hr hu hl hp hy' hy
    rwa [indirectUtility_eq_of_mem hx, indirectUtility_eq_of_mem hx'] at h
  exact hn p hp _ _ hux' hv x (proposition_3_E_1_i hr hl hx).1
    x' (proposition_3_E_1_i hr hl hx').1

/-- **Problem 10.7:** the two correspondence notions coincide under the chapter's
continuous, locally insatiable utility assumptions. -/
theorem problem_10_7 {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) (i : Fin k) :
    NormalGood u i ↔ HicksNormalGood u i :=
  ⟨normalGood_hicksNormalGood hu, hicksNormalGood_normalGood hu hl⟩

end Kreps.ExpenditureMinimization
