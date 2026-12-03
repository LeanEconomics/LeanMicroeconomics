/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.Expenditure.ComprehensiveHull
import ClassicDemandTheory.Expenditure.CostSupport

/-!
Attributed local copy of Volume1/10_ExpenditureMinimization/ExpenditureMinimization/Recovery.lean
at commit 5fcb2da. Only namespaces, imports, documentation and layout are adapted.

# Expenditure equivalence and recovery of regular utility

Kreps I, Sections 10.5–10.6, pp. 242–248. Comprehensive convexification preserves
expenditure. For continuous, nondecreasing, quasiconcave utility, the full family
of expenditures recovers every upper contour and the utility itself. Extended-real
expenditure records infeasible targets as infinity, including targets above a bounded
utility's supremum. The general construction from nonconvex utility is completed
in `HullUtility` and `UtilityRecovery`.
-/

namespace Kreps.ClassicDemandTheory.Expenditure

open ClassicalDemand ConsumerChoice

variable {k : ℕ}

/-- Comprehensive convexification preserves the nonnegative consumption domain. -/
theorem comprehensiveConvexHull_nonnegative {X : Set (Fin k → ℝ)}
    (hX : X ⊆ nonnegOrthant k) : ComprehensiveConvexHull X ⊆ nonnegOrthant k := by
  rintro x ⟨y, hy, hyx⟩
  have hy0 := convexHull_min hX (convex_nonnegOrthant k) hy
  exact fun i => (hy0 i).trans (hyx i)

/-- The first direction of Proposition 10.11: taking the comprehensive convex hull
preserves expenditure on a nonempty nonnegative set. -/
theorem comprehensiveConvexHull_expenditure {X : Set (Fin k → ℝ)}
    (hX : X ⊆ nonnegOrthant k) (hne : X.Nonempty) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) : supportFn (ComprehensiveConvexHull X) p = supportFn X p := by
  have hbounded := bddBelow_of_subset_nonneg hX (fun i => (hp i).le)
  have hboundedHull := bddBelow_of_subset_nonneg (comprehensiveConvexHull_nonnegative hX)
    (fun i => (hp i).le)
  apply le_antisymm
  · exact csInf_le_csInf hboundedHull (hne.image _) (Set.image_mono
      (subset_comprehensiveConvexHull X))
  · apply le_supportFn (hne.mono (subset_comprehensiveConvexHull X))
    rintro x ⟨y, hy, hyx⟩
    have hhalf : X ⊆ halfSpace p (supportFn X p) := fun z hz => supportFn_le hbounded hz
    have hlow : supportFn X p ≤ p ⬝ᵥ y :=
      convexHull_min hhalf (convex_halfSpace p _) hy
    exact hlow.trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hyx i) (hp i).le)

/-- Extended-real expenditure handles empty upper contours by returning infinity. -/
noncomputable def ExtendedExpenditure (u : (Fin k → ℝ) → ℝ) (p : Fin k → ℝ) (v : ℝ) :
    EReal := supportFnE (empConstraintSet u v) p

/-- Comprehensive convexification preserves extended expenditure, including empty sets. -/
theorem comprehensiveConvexHull_extendedExpenditure {X : Set (Fin k → ℝ)}
    (hX : X ⊆ nonnegOrthant k) {p : Fin k → ℝ} (hp : StrictlyPositive p) :
    supportFnE (ComprehensiveConvexHull X) p = supportFnE X p := by
  rcases X.eq_empty_or_nonempty with h | hne
  · rw [h]
    simp [ComprehensiveConvexHull, supportFnE]
  · rw [supportFnE_eq_coe (hne.mono (subset_comprehensiveConvexHull X))
      (bddBelow_of_subset_nonneg (comprehensiveConvexHull_nonnegative hX) (fun i => (hp i).le)),
      supportFnE_eq_coe hne (bddBelow_of_subset_nonneg hX (fun i => (hp i).le)),
      comprehensiveConvexHull_expenditure hX hne hp]

/-- **Proposition 10.11, forward direction:** equality of comprehensive convex contours
gives equality of expenditure at every strictly positive price, without continuity. -/
theorem proposition_10_11_forward {u w : (Fin k → ℝ) → ℝ} {v : ℝ}
    (h : ComprehensiveConvexHull (empConstraintSet u v) =
      ComprehensiveConvexHull (empConstraintSet w v)) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) : ExtendedExpenditure u p v = ExtendedExpenditure w p v := by
  unfold ExtendedExpenditure
  rw [← comprehensiveConvexHull_extendedExpenditure (X := empConstraintSet u v)
      (fun _ hx => hx.1) hp,
      ← comprehensiveConvexHull_extendedExpenditure (X := empConstraintSet w v)
      (fun _ hx => hx.1) hp, h]

/-- **Equation (10.3)** for a continuous, monotone, quasiconcave utility itself.
This applies to the recovered utility once its construction in 10.13 has been established. -/
theorem regular_utility_contour_recovery {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hq : QuasiconcaveOn ℝ (nonnegOrthant k) u) (hm : MonotoneOn u (nonnegOrthant k))
    (v : ℝ) (x : Fin k → ℝ) :
    x ∈ empConstraintSet u v ↔
      ∀ p, StrictlyPositive p → ExtendedExpenditure u p v ≤ ((p ⬝ᵥ x : ℝ) : EReal) := by
  apply vcost_iii (isClosed_empConstraintSet hu v) (hq v)
  · intro y hy z hyz
    have hz : z ∈ nonnegOrthant k := fun i => (hy.1 i).trans (hyz i)
    exact ⟨hz, hy.2.trans (hm hy.1 hz hyz)⟩
  · exact fun _ hx => hx.1

/-- **Equation (10.4)** recovers a regular utility as an attained maximum over target levels. -/
theorem regular_utility_recovered_maximum {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hq : QuasiconcaveOn ℝ (nonnegOrthant k) u) (hm : MonotoneOn u (nonnegOrthant k))
    {x : Fin k → ℝ} (hx : x ∈ nonnegOrthant k) :
    IsGreatest {v | ∀ p, StrictlyPositive p →
      ExtendedExpenditure u p v ≤ ((p ⬝ᵥ x : ℝ) : EReal)} (u x) := by
  refine ⟨(regular_utility_contour_recovery hu hq hm (u x) x).mp ⟨hx, le_rfl⟩, ?_⟩
  intro v hv
  exact ((regular_utility_contour_recovery hu hq hm v x).mpr hv).2

/-- Continuous monotone quasiconcave utilities with the same expenditures agree on every
consumption bundle (the uniqueness conclusion discussed on p. 244). -/
theorem regular_utility_unique {u w : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) (hw : ContinuousOn w (nonnegOrthant k))
    (hqu : QuasiconcaveOn ℝ (nonnegOrthant k) u) (hqw : QuasiconcaveOn ℝ (nonnegOrthant k) w)
    (hmu : MonotoneOn u (nonnegOrthant k)) (hmw : MonotoneOn w (nonnegOrthant k))
    (he : ∀ p, StrictlyPositive p → ∀ v, ExtendedExpenditure u p v = ExtendedExpenditure w p v)
    {x : Fin k → ℝ} (hx : x ∈ nonnegOrthant k) : u x = w x := by
  have hux := (regular_utility_recovered_maximum hu hqu hmu hx).1
  have hwx := (regular_utility_recovered_maximum hw hqw hmw hx).1
  apply le_antisymm
  · apply (regular_utility_recovered_maximum hw hqw hmw hx).2
    intro p hp
    rw [← he p hp]
    exact hux p hp
  · apply (regular_utility_recovered_maximum hu hqu hmu hx).2
    intro p hp
    rw [he p hp]
    exact hwx p hp

end Kreps.ClassicDemandTheory.Expenditure
