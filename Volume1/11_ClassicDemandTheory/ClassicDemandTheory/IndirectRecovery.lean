/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.IndirectProperties
import ClassicDemandTheory.Expenditure.UtilityRecovery

/-!
# Duality of utility and indirect utility

Kreps I, Propositions 11.5–11.7, pp. 270–271. The proofs use the actual comprehensive
convex hull construction from Chapter 10. Empty upper contours are handled by extended
expenditure; no nonsatiation assumption is added to the printed continuity hypotheses.
-/

namespace Kreps.ClassicDemandTheory

open ClassicalDemand ConsumerChoice Expenditure

variable {k : ℕ}

/-- A target is attainable in a budget iff its extended expenditure does not exceed income. -/
theorem indirectUtility_ge_iff_extendedExpenditure_le {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {y : ℝ} (hy : 0 ≤ y) (v : ℝ) :
    v ≤ indirectUtility u p y ↔ ExtendedExpenditure u p v ≤ (y : EReal) := by
  constructor
  · intro hv
    obtain ⟨x, hx⟩ := proposition_3_D_1 hu hp hy
    rw [indirectUtility_eq_of_mem hx] at hv
    exact (iInf₂_le x (show x ∈ empConstraintSet u v from ⟨hx.1.1, hv⟩)).trans
      (EReal.coe_le_coe_iff.mpr hx.1.2)
  · intro he
    by_cases hne : (empConstraintSet u v).Nonempty
    · obtain ⟨x, hx⟩ := exercise_3_E_3 hu hp hne
      have hcost : ((p ⬝ᵥ x : ℝ) : EReal) = ExtendedExpenditure u p v :=
        (eq_supportFnE_iff hx.1).mpr hx
      have hbudget : p ⬝ᵥ x ≤ y := EReal.coe_le_coe_iff.mp (hcost.trans_le he)
      exact hx.1.2.trans (le_indirectUtility hu hp ⟨hx.1.1, hbudget⟩)
    · have hset := Set.not_nonempty_iff_eq_empty.mp hne
      simp [ExtendedExpenditure, supportFnE, hset] at he

/-- All positive-price indirect-utility inequalities recover a convexified upper contour. -/
theorem hull_mem_iff_indirectUtility {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) (v : ℝ) {x : Fin k → ℝ}
    (hx : x ∈ nonnegOrthant k) :
    x ∈ ComprehensiveConvexHull (empConstraintSet u v) ↔
      ∀ p, StrictlyPositive p → v ≤ indirectUtility u p (p ⬝ᵥ x) := by
  rw [comprehensiveConvexHull_recovered (isClosed_empConstraintSet hu v) (fun _ hz => hz.1)]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  exact (indirectUtility_ge_iff_extendedExpenditure_le hu hp
    (Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hx i)) v).symm

/-- Inclusion of all convexified contours orders indirect utility at every budget. -/
theorem indirectUtility_le_of_hulls_subset {u w : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) (hw : ContinuousOn w (nonnegOrthant k))
    (hh : ∀ v, ComprehensiveConvexHull (empConstraintSet u v) ⊆
      ComprehensiveConvexHull (empConstraintSet w v))
    {p : Fin k → ℝ} (hp : StrictlyPositive p) {y : ℝ} (hy : 0 ≤ y) :
    indirectUtility u p y ≤ indirectUtility w p y := by
  obtain ⟨x, hx⟩ := proposition_3_D_1 hu hp hy
  rw [indirectUtility_eq_of_mem hx]
  have hxu : x ∈ ComprehensiveConvexHull (empConstraintSet u (u x)) :=
    subset_comprehensiveConvexHull _ ⟨hx.1.1, le_rfl⟩
  have h := (hull_mem_iff_indirectUtility hw (u x) hx.1.1).mp (hh (u x) hxu) p hp
  exact h.trans (indirectUtility_monotone_income hw hp
    (Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hx.1.1 i)) hx.1.2)

/-- **Proposition 11.5:** indirect utilities agree iff every comprehensive convex contour agrees. -/
theorem proposition_11_5 {u w : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) (hw : ContinuousOn w (nonnegOrthant k)) :
    (∀ p, StrictlyPositive p → ∀ y, 0 ≤ y → indirectUtility u p y = indirectUtility w p y) ↔
      ∀ v, ComprehensiveConvexHull (empConstraintSet u v) =
        ComprehensiveConvexHull (empConstraintSet w v) := by
  constructor
  · intro hv v
    ext x
    by_cases hx : x ∈ nonnegOrthant k
    · rw [hull_mem_iff_indirectUtility hu v hx, hull_mem_iff_indirectUtility hw v hx]
      exact forall_congr' fun p => forall_congr' fun hp => by
        rw [hv p hp (p ⬝ᵥ x) (Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hx i))]
    · have hxu : x ∉ ComprehensiveConvexHull (empConstraintSet u v) :=
        fun h => hx (comprehensiveConvexHull_nonnegative (fun _ hz => hz.1) h)
      have hxw : x ∉ ComprehensiveConvexHull (empConstraintSet w v) :=
        fun h => hx (comprehensiveConvexHull_nonnegative (fun _ hz => hz.1) h)
      exact iff_of_false hxu hxw
  · intro hh p hp y hy
    exact le_antisymm
      (indirectUtility_le_of_hulls_subset hu hw (fun v => (hh v).le) hp hy)
      (indirectUtility_le_of_hulls_subset hw hu (fun v => (hh v).ge) hp hy)

/-- **Corollary 11.6:** the actual Chapter 10 hull utility preserves indirect utility and
has the asserted continuity, monotonicity, quasiconcavity and conditional nonsatiation. -/
theorem corollary_11_6 {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) :
    ContinuousOn (HullUtility u) (nonnegOrthant k) ∧
      MonotoneOn (HullUtility u) (nonnegOrthant k) ∧
      QuasiconcaveOn ℝ (nonnegOrthant k) (HullUtility u) ∧
      (∀ p, StrictlyPositive p → ∀ y, 0 ≤ y →
        indirectUtility (HullUtility u) p y = indirectUtility u p y) ∧
      (LocallyNonsatiated (nonnegOrthant k) (utilityPref u) →
        LocallyNonsatiated (nonnegOrthant k) (utilityPref (HullUtility u))) := by
  refine ⟨hullUtility_continuous hu, hullUtility_monotone hu, hullUtility_quasiconcave hu,
    ?_, hullUtility_locallyNonsatiated hu⟩
  apply (proposition_11_5 (hullUtility_continuous hu) hu).mpr
  intro v
  rw [(proposition_10_10 _).mp ⟨hullUtility_quasiconcave hu, hullUtility_monotone hu⟩ v]
  exact (hullUtility_upperContour hu v).symm

/-- **Proposition 11.7, equation (11.4):** the original regular utility is an attained maximum. -/
theorem proposition_11_7 {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) (hm : MonotoneOn u (nonnegOrthant k))
    (hq : QuasiconcaveOn ℝ (nonnegOrthant k) u) {x : Fin k → ℝ}
    (hx : x ∈ nonnegOrthant k) :
    IsGreatest {v | ∀ p, StrictlyPositive p → v ≤ indirectUtility u p (p ⬝ᵥ x)} (u x) := by
  have heq : {v | ∀ p, StrictlyPositive p → v ≤ indirectUtility u p (p ⬝ᵥ x)} =
      {v | ∀ p, StrictlyPositive p →
        ExtendedExpenditure u p v ≤ ((p ⬝ᵥ x : ℝ) : EReal)} := by
    ext v
    exact forall_congr' fun p => forall_congr' fun hp =>
      indirectUtility_ge_iff_extendedExpenditure_le hu hp
        (Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hx i)) v
  rw [heq]
  exact regular_utility_recovered_maximum hu hq hm hx

end Kreps.ClassicDemandTheory
