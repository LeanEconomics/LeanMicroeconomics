/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.Expenditure.Recovery
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
Attributed local copy of Volume1/10_ExpenditureMinimization/ExpenditureMinimization/HullUtility.lean
at commit 5fcb2da. Only namespaces, imports, documentation and layout are adapted.

# The utility induced by comprehensive convexification

Kreps I, Proposition 10.13, pp. 245–247. Carathéodory's dimension bound puts at least
one original bundle in a compact box. This proves finiteness of the numerical
construction. Further results prove monotonicity, quasiconcavity and lower
semicontinuity, including boundary bundles. Supremum attainment, upper
semicontinuity and the exact upper-contour identity are separate remaining obligations.
-/

namespace Kreps.ClassicDemandTheory.Expenditure

variable {k : ℕ}

/-- A hull witness contains an original bundle bounded by dimension plus one times the target. -/
theorem comprehensiveConvexHull_bounded_witness {X : Set (Fin k → ℝ)}
    (hX : ∀ z ∈ X, 0 ≤ z) {x : Fin k → ℝ} (hx : x ∈ ComprehensiveConvexHull X) :
    ∃ z ∈ X, z ≤ (k + 1 : ℝ) • x := by
  classical
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨ι, _, z, w, hz, hai, hw, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hy
  have hc : Fintype.card ι ≤ k + 1 := by
    have hc := hai.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le (vectorSpan ℝ (Set.range z))) 1)
    simpa using hc
  have hne : Nonempty ι := by
    by_contra hn
    have : IsEmpty ι := not_nonempty_iff.mp hn
    simp at hw1
  let := hne
  have hi : ∃ i, 1 ≤ (k + 1 : ℝ) * w i := by
    by_contra h
    push Not at h
    have hs := Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
      Finset.univ_nonempty (fun i _ => h i)
    simp only [← Finset.mul_sum, hw1, mul_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one] at hs
    have hc' : (Fintype.card ι : ℝ) ≤ k + 1 := by exact_mod_cast hc
    linarith
  obtain ⟨i, hi⟩ := hi
  refine ⟨z i, hz ⟨i, rfl⟩, fun j => ?_⟩
  have hz0 := hX (z i) (hz ⟨i, rfl⟩) j
  have hterm : w i * z i j ≤ y j := by
    have hs := Finset.single_le_sum (f := fun t => w t * z t j)
      (fun t _ => mul_nonneg (hw t).le (hX (z t) (hz ⟨t, rfl⟩) j))
      (Finset.mem_univ i)
    have he := congrFun hwz j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
    rwa [he] at hs
  change z i j ≤ (k + 1 : ℝ) * x j
  have hmul := mul_le_mul_of_nonneg_left (hterm.trans (hyx j))
    (show (0 : ℝ) ≤ k + 1 by positivity)
  have hlo := mul_le_mul_of_nonneg_right hi hz0
  nlinarith

open ClassicalDemand ConsumerChoice

/-- Targets attainable by a comprehensive convex mixture below the reference bundle. -/
def HullUtilityValues (u : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) : Set ℝ :=
  {v | x ∈ ComprehensiveConvexHull (empConstraintSet u v)}

/-- The original utility level is always one of the hull's attainable values. -/
theorem hullUtilityValues_nonempty (u : (Fin k → ℝ) → ℝ) {x : Fin k → ℝ}
    (hx : x ∈ nonnegOrthant k) : (HullUtilityValues u x).Nonempty :=
  ⟨u x, subset_comprehensiveConvexHull _ ⟨hx, le_rfl⟩⟩

/-- **Proposition 10.13, finiteness:** continuity bounds hull utility by a compact-box maximum.
No global or local insatiability assumption is needed. -/
theorem hullUtilityValues_bddAbove {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {x : Fin k → ℝ}
    (hx : x ∈ nonnegOrthant k) : BddAbove (HullUtilityValues u x) := by
  let K := Set.Icc (0 : Fin k → ℝ) ((k + 1 : ℝ) • x)
  have hK0 : (0 : Fin k → ℝ) ∈ K :=
    ⟨le_rfl, fun i => mul_nonneg (by positivity) (hx i)⟩
  have hK : IsCompact K := isCompact_Icc
  have hsub : K ⊆ nonnegOrthant k := fun _ hz => hz.1
  obtain ⟨z, _, hm⟩ := hK.exists_isMaxOn ⟨0, hK0⟩ (hu.mono hsub)
  refine ⟨u z, ?_⟩
  intro v hv
  obtain ⟨w, hw, hbound⟩ := comprehensiveConvexHull_bounded_witness
    (fun _ hz => hz.1) hv
  exact hw.2.trans (hm ⟨hw.1, hbound⟩)

/-- The numerical hull utility in equation (10.1). -/
noncomputable def HullUtility (u : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) : ℝ :=
  sSup (HullUtilityValues u x)

/-- The hull construction weakly increases utility. -/
theorem utility_le_hullUtility {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {x : Fin k → ℝ}
    (hx : x ∈ nonnegOrthant k) : u x ≤ HullUtility u x :=
  le_csSup (hullUtilityValues_bddAbove hu hx)
    (subset_comprehensiveConvexHull _ ⟨hx, le_rfl⟩)

/-- Hull utility is nondecreasing on the orthant. -/
theorem hullUtility_monotone {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) : MonotoneOn (HullUtility u) (nonnegOrthant k) := by
  intro x hx y hy hxy
  apply csSup_le (hullUtilityValues_nonempty u hx)
  intro v hv
  exact le_csSup (hullUtilityValues_bddAbove hu hy) (comprehensiveConvexHull_upward hv hxy)

/-- Comprehensive convexification respects inclusion. -/
theorem comprehensiveConvexHull_mono {X Y : Set (Fin k → ℝ)} (hXY : X ⊆ Y) :
    ComprehensiveConvexHull X ⊆ ComprehensiveConvexHull Y := by
  rintro x ⟨z, hz, hzx⟩
  exact ⟨z, convexHull_mono hXY hz, hzx⟩

/-- **Proposition 10.13, shape:** the finite hull utility is quasiconcave. -/
theorem hullUtility_quasiconcave {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) :
    QuasiconcaveOn ℝ (nonnegOrthant k) (HullUtility u) := by
  intro v x hx y hy a b ha hb hab
  have hz := convex_nonnegOrthant k hx.1 hy.1 ha hb hab
  refine ⟨hz, ?_⟩
  apply le_of_forall_lt_imp_le_of_dense
  intro r hrv
  obtain ⟨vx, hvx, hrvx⟩ := exists_lt_of_lt_csSup (hullUtilityValues_nonempty u hx.1)
    (hrv.trans_le hx.2)
  obtain ⟨vy, hvy, hrvy⟩ := exists_lt_of_lt_csSup (hullUtilityValues_nonempty u hy.1)
    (hrv.trans_le hy.2)
  have hxr : x ∈ ComprehensiveConvexHull (empConstraintSet u r) :=
    comprehensiveConvexHull_mono (X := empConstraintSet u vx) (Y := empConstraintSet u r)
      (fun _ hz => ⟨hz.1, hrvx.le.trans hz.2⟩) hvx
  have hyr : y ∈ ComprehensiveConvexHull (empConstraintSet u r) :=
    comprehensiveConvexHull_mono (X := empConstraintSet u vy) (Y := empConstraintSet u r)
      (fun _ hz => ⟨hz.1, hrvy.le.trans hz.2⟩) hvy
  exact le_csSup (hullUtilityValues_bddAbove hu hz)
    (comprehensiveConvexHull_convex _ hxr hyr ha hb hab)

open Filter Topology

/-- A finite family of strict utility improvements survives a common small contraction. -/
theorem finite_scale_down {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {ι : Type*} [Finite ι]
    (z : ι → Fin k → ℝ) (hz : ∀ i, z i ∈ nonnegOrthant k) {r : ℝ}
    (hr : ∀ i, r < u (z i)) : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ i, r < u (a • z i) := by
  have hlim : ∀ᶠ a : ℝ in 𝓝[<] 1, ∀ i, r < u (a • z i) := by
    rw [eventually_all]
    intro i
    have hpath : Tendsto (fun a : ℝ => a • z i) (𝓝[<] 1) (𝓝[nonnegOrthant k] z i) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have h : Tendsto (fun a : ℝ => a • z i) (𝓝 1) (𝓝 ((1 : ℝ) • z i)) :=
          (continuous_id.smul continuous_const).tendsto 1
        rw [one_smul] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with a ha j
        exact mul_nonneg ha.1.le (hz i j)
    exact ((hu (z i) (hz i)).tendsto.comp hpath).eventually (lt_mem_nhds (hr i))
  have hI : ∀ᶠ a : ℝ in 𝓝[<] 1, a ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨a, ha, hau⟩ := (hI.and hlim).exists
  exact ⟨a, ha.1, ha.2, hau⟩

/-- **Proposition 10.13, lower continuity:** hull utility is lower semicontinuous,
including points on the boundary of the nonnegative orthant. -/
theorem hullUtility_lowerSemicontinuous {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) :
    LowerSemicontinuous (fun x : nonnegOrthant k => HullUtility u x.val) := by
  intro x r hr
  obtain ⟨v, hv, hrv⟩ := exists_lt_of_lt_csSup (hullUtilityValues_nonempty u x.property) hr
  obtain ⟨q, hrq, hqv⟩ := exists_between hrv
  obtain ⟨ι, _, w, z, hw, hw1, hz, hzx⟩ := proposition_10_8.mp hv
  obtain ⟨a, ha0, ha1, hau⟩ := finite_scale_down hu z (fun i => (hz i).1)
    (fun i => hqv.trans_le (hz i).2)
  have hnear : ∀ᶠ y : nonnegOrthant k in 𝓝 x, a • x.val ≤ y.val := by
    have hc : ∀ i, Continuous (fun y : nonnegOrthant k => y.val i) :=
      fun i => (continuous_apply i).comp continuous_subtype_val
    change ∀ᶠ y : nonnegOrthant k in 𝓝 x, ∀ i, a * x.val i ≤ y.val i
    rw [eventually_all]
    intro i
    by_cases hz : x.val i = 0
    · exact Eventually.of_forall fun y => by simpa [hz] using y.property i
    · have hxi : 0 < x.val i := lt_of_le_of_ne (x.property i) (Ne.symm hz)
      have hax : a * x.val i < x.val i := by nlinarith
      exact ((hc i).continuousAt.eventually (eventually_gt_nhds hax)).mono fun _ h => h.le
  filter_upwards [hnear] with y hy
  apply hrq.trans_le
  apply le_csSup (hullUtilityValues_bddAbove hu y.property)
  apply proposition_10_8.mpr
  refine ⟨ι, inferInstance, w, fun i => a • z i, hw, hw1, ?_, ?_⟩
  · intro i
    exact ⟨fun j => mul_nonneg ha0.le ((hz i).1 j), (hau i).le⟩
  · have he : (∑ i, w i • (a • z i)) = a • (∑ i, w i • z i) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact smul_comm _ _ _
    rw [he]
    exact fun j => (mul_le_mul_of_nonneg_left (hzx j) ha0.le).trans (hy j)

end Kreps.ClassicDemandTheory.Expenditure
