/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.Expenditure.ClosedHull

/-!
Attributed local copy of
  Volume1/10_ExpenditureMinimization/ExpenditureMinimization/UtilityRecovery.lean
at commit 5fcb2da. Only namespaces, imports, documentation and layout are adapted.

# The complete construction and recovery of equivalent utility

Kreps I, Propositions 10.13–10.14, pp. 245–248. The parameterized closed-graph theorem
gives supremum attainment and exact upper contours. The constructed utility is continuous,
monotone and quasiconcave, retains local insatiability, has the original expenditure,
and is uniquely recovered by all positive-price inequalities. Infeasible targets use
extended-real expenditure so that all real target levels are included.
-/

namespace Kreps.ClassicDemandTheory.Expenditure

open ClassicalDemand ConsumerChoice Filter Topology
variable {k : ℕ}

/-- Continuity of utility makes its joint target/bundle upper-contour graph closed. -/
theorem utility_contour_graph_closed {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) :
    IsClosed {q : ℝ × (Fin k → ℝ) | q.2 ∈ empConstraintSet u q.1} := by
  apply isSeqClosed_iff_isClosed.mp
  intro q q₀ hq ht
  have hr := continuous_fst.tendsto q₀ |>.comp ht
  have hx := continuous_snd.tendsto q₀ |>.comp ht
  have hx₀ : q₀.2 ∈ nonnegOrthant k := (exp_isClosed_nonnegOrthant k).mem_of_tendsto hx
    (Eventually.of_forall fun n => (hq n).1)
  have hulim := (hu q₀.2 hx₀).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hx, Eventually.of_forall fun n => (hq n).1⟩)
  exact ⟨hx₀, le_of_tendsto_of_tendsto hr hulim (Eventually.of_forall fun n => (hq n).2)⟩

/-- **Proposition 10.13:** the supremum defining hull utility is attained. -/
theorem hullUtility_attained {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {x : Fin k → ℝ}
    (hx : x ∈ nonnegOrthant k) : HullUtility u x ∈ HullUtilityValues u x := by
  have hclosed := comprehensiveConvexHull_closed_graph (utility_contour_graph_closed hu)
    (fun _ _ hz => hz.1)
  have hc : IsClosed (HullUtilityValues u x) :=
    hclosed.preimage (by fun_prop : Continuous (fun v : ℝ => (v, x)))
  exact hc.csSup_mem (hullUtilityValues_nonempty u hx) (hullUtilityValues_bddAbove hu hx)

/-- **Equation (10.2):** the hull's upper contours are exactly the convexified original contours. -/
theorem hullUtility_upperContour {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) (v : ℝ) :
    ComprehensiveConvexHull (empConstraintSet u v) = empConstraintSet (HullUtility u) v := by
  ext x
  constructor
  · intro hx
    have hx₀ := comprehensiveConvexHull_nonnegative (fun _ hz => hz.1) hx
    exact ⟨hx₀, le_csSup (hullUtilityValues_bddAbove hu hx₀) hx⟩
  · intro hx
    exact comprehensiveConvexHull_mono (X := empConstraintSet u (HullUtility u x))
      (Y := empConstraintSet u v) (fun _ hz => ⟨hz.1, hx.2.trans hz.2⟩)
      (hullUtility_attained hu hx.1)

/-- Hull utility is upper semicontinuous on the whole consumption domain. -/
theorem hullUtility_upperSemicontinuous {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) :
    UpperSemicontinuous (fun x : nonnegOrthant k => HullUtility u x.val) := by
  intro x r hr
  have hclosed : IsClosed {y : nonnegOrthant k | r ≤ HullUtility u y.val} := by
    have hc := (proposition_10_9 (isClosed_empConstraintSet hu r) (fun _ hz => hz.1)).preimage
      (continuous_subtype_val : Continuous (fun y : nonnegOrthant k => y.val))
    rw [hullUtility_upperContour hu r] at hc
    simpa only [empConstraintSet, Set.preimage_ofPred_eq,
      Subtype.coe_prop, true_and] using hc
  have hn := hclosed.isOpen_compl.mem_nhds (not_le_of_gt hr)
  filter_upwards [hn] with y hy
  exact lt_of_not_ge hy

/-- **Proposition 10.13, continuity:** convexification preserves continuous utility,
including boundary consumption bundles. -/
theorem hullUtility_continuous {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) : ContinuousOn (HullUtility u) (nonnegOrthant k) :=
  continuousOn_iff_continuous_domRestrict.mpr
    (continuous_iff_lower_upperSemicontinuous.mpr
      ⟨hullUtility_lowerSemicontinuous hu, hullUtility_upperSemicontinuous hu⟩)

/-- **Proposition 10.13:** the constructed utility has exactly the original expenditure. -/
theorem hullUtility_expenditure {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p) (v : ℝ) :
    ExtendedExpenditure (HullUtility u) p v = ExtendedExpenditure u p v := by
  unfold ExtendedExpenditure
  rw [← hullUtility_upperContour hu v]
  exact comprehensiveConvexHull_extendedExpenditure (fun _ hz => hz.1) hp

/-- **Proposition 10.14, equation (10.3):** all positive prices recover the constructed contours. -/
theorem proposition_10_14_contours {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) (v : ℝ) (x : Fin k → ℝ) :
    x ∈ empConstraintSet (HullUtility u) v ↔
      ∀ p, StrictlyPositive p → ExtendedExpenditure u p v ≤ ((p ⬝ᵥ x : ℝ) : EReal) := by
  rw [← hullUtility_upperContour hu v]
  exact comprehensiveConvexHull_recovered (isClosed_empConstraintSet hu v) (fun _ hz => hz.1) x

/-- **Proposition 10.14, equation (10.4):** the recovered utility is an attained maximum. -/
theorem proposition_10_14_maximum {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {x : Fin k → ℝ} (hx : x ∈ nonnegOrthant k) :
    IsGreatest {v | ∀ p, StrictlyPositive p →
      ExtendedExpenditure u p v ≤ ((p ⬝ᵥ x : ℝ) : EReal)} (HullUtility u x) := by
  refine ⟨(proposition_10_14_contours hu _ x).mp ⟨hx, le_rfl⟩, ?_⟩
  intro v hv
  exact ((proposition_10_14_contours hu v x).mpr hv).2

/-- **Proposition 10.13:** comprehensive convexification preserves local insatiability. -/
theorem hullUtility_locallyNonsatiated {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) :
    LocallyNonsatiated (nonnegOrthant k) (utilityPref (HullUtility u)) := by
  classical
  intro x hx ε hε
  obtain ⟨ι, _, w, z, hw, hw1, hz, hzx⟩ := proposition_10_8.mp (hullUtility_attained hu hx)
  have hne : Nonempty ι := by
    by_contra hn
    have : IsEmpty ι := not_nonempty_iff.mp hn
    simp at hw1
  let := hne
  let F : (ι → Fin k → ℝ) → Fin k → ℝ :=
    fun y => x + ((∑ i, w i • y i) - ∑ i, w i • z i)
  have hF : Continuous (fun y => euclidDist (F y) x) := by
    unfold euclidDist F
    fun_prop
  have hFx : euclidDist (F z) x < ε := by simpa [F, euclidDist] using hε
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hF continuous_const) z hFx
  choose y hy hd hyu using fun i => hl (z i) (hz i).1 (δ / 2) (half_pos hδ)
  have hyd : dist y z < δ := by
    apply (dist_pi_lt_iff hδ).mpr
    intro i
    exact (dist_le_euclidDist (y i) (z i)).trans_lt ((hd i).trans_lt (half_lt_self hδ))
  have hbetter (i : ι) : HullUtility u x < u (y i) :=
    (hz i).2.trans_lt (lt_of_not_ge (hyu i).2)
  obtain ⟨i₀, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun i => u (y i))
    Finset.univ_nonempty
  have hsum : ∑ i, w i • y i ≤ F y := by
    intro j
    have h := hzx j
    change (∑ i, w i • y i) j ≤ x j + ((∑ i, w i • y i) j - (∑ i, w i • z i) j)
    linarith
  have hFy : F y ∈ nonnegOrthant k := by
    intro j
    apply le_trans ?_ (hsum j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hy i j)
  have hval : u (y i₀) ≤ HullUtility u (F y) := by
    apply le_csSup (hullUtilityValues_bddAbove hu hFy)
    exact proposition_10_8.mpr ⟨ι, inferInstance, w, y, hw, hw1,
      fun i => ⟨hy i, hmin i (Finset.mem_univ i)⟩, hsum⟩
  have hstrict := (hbetter i₀).trans_le hval
  exact ⟨F y, hFy, (hball hyd).le, hstrict.le, not_le_of_gt hstrict⟩

/-- **Proposition 10.13:** the recovered utility is unique among continuous monotone
quasiconcave utilities with the original expenditures. -/
theorem hullUtility_unique {u w : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) (hw : ContinuousOn w (nonnegOrthant k))
    (hqw : QuasiconcaveOn ℝ (nonnegOrthant k) w) (hmw : MonotoneOn w (nonnegOrthant k))
    (he : ∀ p, StrictlyPositive p → ∀ v, ExtendedExpenditure u p v = ExtendedExpenditure w p v)
    {x : Fin k → ℝ} (hx : x ∈ nonnegOrthant k) : HullUtility u x = w x :=
  regular_utility_unique (hullUtility_continuous hu) hw (hullUtility_quasiconcave hu) hqw
    (hullUtility_monotone hu) hmw
    (fun p hp v => (hullUtility_expenditure hu hp v).trans (he p hp v)) hx

/-- **Proposition 10.13:** the explicit construction has all stated regularity properties,
the exact upper contours, and preserves local insatiability when present. -/
theorem proposition_10_13 {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) :
    ContinuousOn (HullUtility u) (nonnegOrthant k) ∧
      QuasiconcaveOn ℝ (nonnegOrthant k) (HullUtility u) ∧
      MonotoneOn (HullUtility u) (nonnegOrthant k) ∧
      (∀ v, ComprehensiveConvexHull (empConstraintSet u v) = empConstraintSet (HullUtility u) v) ∧
      (LocallyNonsatiated (nonnegOrthant k) (utilityPref u) →
        LocallyNonsatiated (nonnegOrthant k) (utilityPref (HullUtility u))) :=
  ⟨hullUtility_continuous hu, hullUtility_quasiconcave hu, hullUtility_monotone hu,
    hullUtility_upperContour hu, hullUtility_locallyNonsatiated hu⟩

end Kreps.ClassicDemandTheory.Expenditure
