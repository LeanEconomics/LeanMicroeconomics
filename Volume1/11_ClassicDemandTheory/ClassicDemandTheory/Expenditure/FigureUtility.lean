/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.Expenditure.FigureExpenditure

/-!
Attributed whole-file copy of
Volume1/10_ExpenditureMinimization/ExpenditureMinimization/FigureUtility.lean
at repository commit `4a61aad692da2decc5d152311cadac5ecca7b898`.

# The exact discontinuous-utility mechanism in Figure 10.2

Kreps I, pp. 251–252, Figure 10.2. Positive prices recover the exact parabolic contours.
The utility is upper semicontinuous, strictly increasing and quasiconcave, yet jumps
from the left-hand axis limit two to value four at (1,0). Every expenditure minimizer
avoids this point; assigning it any value in [2,4] preserves expenditure. Reconstruction
restores four. Horizontal tangents and the translated outer curve families are explicit.
The book specifies a qualitative curve family, not a formula; these parabolas realize
all of its mathematical features with the same marked utility levels.
-/

namespace Kreps.ClassicDemandTheory.Expenditure
open ClassicalDemand ConsumerChoice Filter Topology

/-- Positive prices recover each parabolic contour exactly; an explicit tangent price
strictly separates every nonnegative point lying below the parabola. -/
theorem quadratic_recovered_contour {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    RecoveredContour (fun p => expenditure (QuadraticContourUtility a c) p 0) =
      empConstraintSet (QuadraticContourUtility a c) 0 := by
  ext x
  constructor
  · intro hx
    refine ⟨hx.1, ?_⟩
    by_contra hn
    have hbelow : x 1 < c * (max (a - x 0) 0) ^ 2 := by
      change ¬0 ≤ x 1 - c * (max (a - x 0) 0) ^ 2 at hn
      linarith
    have hxa : x 0 < a := by
      by_contra h
      rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt h))] at hbelow
      nlinarith [hx.1 1]
    let p : Fin 2 → ℝ := ![2 * c * (a - x 0), 1]
    have hp : StrictlyPositive p := by
      intro i
      fin_cases i
      · change 0 < 2 * c * (a - x 0)
        positivity
      · exact one_pos
    have hz : QuadraticInput a (p 0) (c * p 1) = x 0 := by
      have he : a - p 0 / (2 * (c * p 1)) = x 0 := by
        dsimp [p]
        field_simp
        ring
      simp only [QuadraticInput, he, max_eq_right (hx.1 0)]
    have he := quadratic_expenditure_formula ha hc hp
    rw [hz] at he
    have hcost := hx.2 p hp
    change expenditure (QuadraticContourUtility a c) p 0 ≤ p ⬝ᵥ x at hcost
    rw [he] at hcost
    simp only [dotProduct, Fin.sum_univ_two, p, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul] at hcost
    rw [max_eq_left (sub_pos.mpr hxa).le] at hbelow
    linarith
  · intro hx
    exact ⟨hx.1, fun p hp => supportFn_le (exp_bddBelow hp 0) hx⟩

/-- The upper-semicontinuous utility reconstructed from Figure 10.2 expenditure. -/
noncomputable def FigureUtility : (Fin 2 → ℝ) → ℝ :=
  CandidateUtility FigureExpenditure (Set.Ici 0)

/-- The reconstructed utility has the exact parabolic upper contours in the figure. -/
theorem figure_utility_contour {v : ℝ} (hv : 0 ≤ v) :
    empConstraintSet FigureUtility v =
      empConstraintSet (QuadraticContourUtility (FigureIntercept v) (FigureCurvature v)) 0 := by
  rw [FigureUtility, candidateUtility_contour figure_candidateSystem hv]
  exact quadratic_recovered_contour (figure_intercept_nonneg hv)
    (zero_lt_one.trans_le (figure_curvature_ge_one v))

/-- Along the horizontal axis, the intercept is the exact upper-contour threshold. -/
theorem figure_axis_contour {t v : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v) :
    v ≤ FigureUtility ![t, 0] ↔ FigureIntercept v ≤ t := by
  have hx : (![t, 0] : Fin 2 → ℝ) ∈ nonnegOrthant 2 := by
    intro i
    fin_cases i
    · exact ht
    · exact le_rfl
  have hm := Set.ext_iff.mp (figure_utility_contour hv) (![t, 0] : Fin 2 → ℝ)
  simp only [empConstraintSet, Set.mem_ofPred_eq, hx, true_and, QuadraticContourUtility,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, neg_nonneg] at hm
  rw [hm]
  constructor
  · intro h
    by_contra hn
    have hpos : 0 < FigureIntercept v - t := sub_pos.mpr (lt_of_not_ge hn)
    rw [max_eq_left hpos.le] at h
    exact (not_le_of_gt (mul_pos (zero_lt_one.trans_le (figure_curvature_ge_one v))
      (sq_pos_of_pos hpos))) h
  · intro h
    rw [max_eq_right (sub_nonpos.mpr h)]
    simp

/-- The upper-semicontinuous reconstruction assigns utility four to the meeting point. -/
theorem figure_utility_meeting_point : FigureUtility ![1, 0] = 4 := by
  have hx : (![1, 0] : Fin 2 → ℝ) ∈ nonnegOrthant 2 := by
    intro i
    fin_cases i <;> norm_num
  have hu := (candidateUtility_greatest figure_candidateSystem hx).1
  have hu0 : 0 ≤ FigureUtility ![1, 0] := hu.1
  have ha := (figure_axis_contour zero_le_one hu0).mp le_rfl
  apply le_antisymm
  · by_contra hn
    have h := figure_intercept_high (le_of_not_ge hn)
    rw [h] at ha
    linarith
  · apply (figure_axis_contour zero_le_one (by norm_num)).mpr
    norm_num [FigureIntercept]

/-- Immediately to the left of the meeting point the horizontal-axis utility approaches two. -/
theorem figure_utility_axis_left {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    FigureUtility ![t, 0] = 2 * t := by
  have hx : (![t, 0] : Fin 2 → ℝ) ∈ nonnegOrthant 2 := by
    intro i
    fin_cases i
    · exact ht
    · exact le_rfl
  have hu := (candidateUtility_greatest figure_candidateSystem hx).1
  have hu0 : 0 ≤ FigureUtility ![t, 0] := hu.1
  have ha := (figure_axis_contour ht hu0).mp le_rfl
  have hmin : min (FigureUtility ![t, 0] / 2) 1 ≤ t :=
    (le_add_of_nonneg_right (le_max_right _ _)).trans ha
  apply le_antisymm
  · rcases le_total (FigureUtility ![t, 0] / 2) 1 with h | h
    · rw [min_eq_left h] at hmin
      linarith
    · rw [min_eq_right h] at hmin
      linarith
  · apply (figure_axis_contour ht (by linarith)).mpr
    unfold FigureIntercept
    rw [show 2 * t / 2 = t by ring, min_eq_left ht1.le,
      max_eq_right (by linarith : t - 2 ≤ 0)]
    simp

/-- Figure 10.2 fails Jackson's condition exactly at the meeting of levels two through four. -/
theorem figure_not_jackson : ¬JacksonCondition FigureExpenditure (Set.Ici 0) := by
  intro hJ
  have hx : (![1, 0] : Fin 2 → ℝ) ∈ nonnegOrthant 2 := by
    intro i
    fin_cases i <;> norm_num
  have h4 : (![1, 0] : Fin 2 → ℝ) ∈ RecoveredContour (fun p => FigureExpenditure p 4) := by
    rw [← candidateUtility_contour figure_candidateSystem (show 4 ∈ Set.Ici (0 : ℝ) by simp)]
    exact ⟨hx, figure_utility_meeting_point.ge⟩
  obtain ⟨a, ha0, ha1, ha⟩ := hJ _ hx 3 (by simp) (by norm_num) 4 (by simp) (by norm_num) h4
  rw [← candidateUtility_contour figure_candidateSystem (show 3 ∈ Set.Ici (0 : ℝ) by simp)] at ha
  have he : a • (![1, 0] : Fin 2 → ℝ) = ![a, 0] := by ext i; fin_cases i <;> simp
  rw [he] at ha
  have hval : CandidateUtility FigureExpenditure (Set.Ici 0) ![a, 0] = 2 * a :=
    figure_utility_axis_left ha0.le ha1
  have hle := ha.2
  rw [hval] at hle
  linarith

/-- The figure's expenditure is fully regular but its reconstructed utility is discontinuous. -/
theorem figure_utility_not_continuous : ¬ContinuousOn FigureUtility (nonnegOrthant 2) := by
  intro h
  exact figure_not_jackson ((candidateUtility_continuous_iff_jackson figure_candidateSystem).mp h)

/-- The literal counterexample has all the utility properties asserted in Figure 10.2. -/
theorem figure_utility_properties :
    UpperSemicontinuous (fun x : nonnegOrthant 2 => FigureUtility x.val) ∧
      MonotoneOn FigureUtility (nonnegOrthant 2) ∧
      QuasiconcaveOn ℝ (nonnegOrthant 2) FigureUtility ∧
      LocallyNonsatiated (nonnegOrthant 2) (utilityPref FigureUtility) ∧
      FigureUtility 0 = 0 ∧ FigureUtility '' nonnegOrthant 2 = Set.Ici 0 :=
  ⟨candidateUtility_upperSemicontinuous figure_candidateSystem,
    candidateUtility_monotone figure_candidateSystem,
    candidateUtility_quasiconcave figure_candidateSystem,
    candidateUtility_locallyNonsatiated figure_candidateSystem,
    candidateUtility_zero figure_candidateSystem, candidateUtility_range figure_candidateSystem⟩

/-- Positive increases in every coordinate strictly increase the figure's utility. -/
theorem figure_utility_strict_increase {x y : Fin 2 → ℝ} (hx : x ∈ nonnegOrthant 2)
    (hxy : ∀ i, x i < y i) : FigureUtility x < FigureUtility y := by
  have ho : IsOpen {z : Fin 2 → ℝ | ∀ i, z i < y i} := by
    have he : {z : Fin 2 → ℝ | ∀ i, z i < y i} = ⋂ i, {z | z i < y i} := by ext z; simp
    rw [he]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const
  obtain ⟨z, hz, hzu⟩ := (mem_closure_iff_nhds.mp
    (candidateUtility_mem_closure_better figure_candidateSystem hx)) _ (ho.mem_nhds hxy)
  have hy : y ∈ nonnegOrthant 2 := fun i => (hx i).trans (hxy i).le
  exact hzu.2.trans_le (candidateUtility_monotone figure_candidateSystem hzu.1 hy
    (fun i => (hz i).le))

/-- The discontinuity occurs at exactly the meeting point highlighted in the figure. -/
theorem figure_not_continuousAt_meeting :
    ¬ContinuousWithinAt FigureUtility (nonnegOrthant 2) ![1, 0] := by
  intro hu
  have hpath : Tendsto (fun t : ℝ => (![t, 0] : Fin 2 → ℝ)) (𝓝[<] 1)
      (𝓝[nonnegOrthant 2] ![1, 0]) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hcont : Continuous (fun t : ℝ => (![t, 0] : Fin 2 → ℝ)) := by fun_prop
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht i
      fin_cases i
      · exact ht.1.le
      · exact le_rfl
  have hlim := hu.tendsto.comp hpath
  rw [figure_utility_meeting_point] at hlim
  have hev := hlim.eventually (eventually_gt_nhds (show (3 : ℝ) < 4 by norm_num))
  have hI : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨t, ht, htu⟩ := (hI.and hev).exists
  change 3 < FigureUtility ![t, 0] at htu
  rw [figure_utility_axis_left ht.1.le ht.2] at htu
  linarith [ht.2]

/-- All parabolic indifference curves have horizontal tangent at their horizontal intercept. -/
theorem figure_horizontal_tangent (a c : ℝ) :
    HasDerivAt (fun t : ℝ => c * (a - t) ^ 2) 0 a := by
  have h := (((hasDerivAt_const a a).sub (hasDerivAt_id a)).pow 2).const_mul c
  simpa using h

/-- An explicit expenditure minimizer for the figure's reconstructed utility. -/
theorem figure_hicksian_minimizer {v : ℝ} (hv : 0 ≤ v) {p : Fin 2 → ℝ}
    (hp : StrictlyPositive p) :
    QuadraticBundle (FigureIntercept v) (FigureCurvature v) p ∈
      HicksianDemand FigureUtility p v := by
  change _ ∈ supportArgmin (empConstraintSet FigureUtility v) p
  rw [figure_utility_contour hv]
  exact quadraticBundle_minimizes (figure_intercept_nonneg hv)
    (zero_lt_one.trans_le (figure_curvature_ge_one v)) hp

/-- The explicit minimizer avoids the meeting point at every positive price and target. -/
theorem figure_minimizer_avoids_meeting {v : ℝ} (hv : 0 ≤ v) {p : Fin 2 → ℝ}
    (hp : StrictlyPositive p) :
    QuadraticBundle (FigureIntercept v) (FigureCurvature v) p ≠ (![1, 0] : Fin 2 → ℝ) := by
  have hc : 0 < FigureCurvature v := zero_lt_one.trans_le (figure_curvature_ge_one v)
  rcases hv.eq_or_lt with he | hpos
  · subst v
    have ha : FigureIntercept 0 = 0 := by norm_num [FigureIntercept]
    have hzero := (quadraticInput_bounds (a := 0) le_rfl (hp 0)
      (mul_pos hc (hp 1))).2
    intro h
    have h0 := congrFun h 0
    simp only [QuadraticBundle, Matrix.cons_val_zero, ha] at h0
    rw [h0] at hzero
    norm_num at hzero
  · have hb := quadraticInput_lt_intercept (figure_intercept_pos hpos) (hp 0)
      (mul_pos hc (hp 1))
    have hy : 0 < (QuadraticBundle (FigureIntercept v) (FigureCurvature v) p) 1 :=
      mul_pos hc (sq_pos_of_pos (sub_pos.mpr hb))
    intro h
    rw [h] at hy
    norm_num at hy

/-- Any value from two to four may be assigned at the meeting point without changing expense. -/
noncomputable def FigureUtilityWithValue (r : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  if x = ![1, 0] then r else FigureUtility x

/-- Lowering utility at the meeting point preserves all nonnegative-target expenditures,
because a minimizing bundle avoiding that point is available at every positive price. -/
theorem figure_override_expenditure {r v : ℝ} (hr : r ≤ 4) (hv : 0 ≤ v)
    {p : Fin 2 → ℝ} (hp : StrictlyPositive p) :
    expenditure (FigureUtilityWithValue r) p v = FigureExpenditure p v := by
  let z := QuadraticBundle (FigureIntercept v) (FigureCurvature v) p
  have hz := figure_hicksian_minimizer hv hp
  have hne := figure_minimizer_avoids_meeting hv hp
  have hlu : ∀ x, FigureUtilityWithValue r x ≤ FigureUtility x := by
    intro x
    unfold FigureUtilityWithValue
    split_ifs with h
    · simpa only [h, figure_utility_meeting_point] using hr
    · exact le_rfl
  have hz' : z ∈ HicksianDemand (FigureUtilityWithValue r) p v := by
    refine ⟨⟨hz.1.1, ?_⟩, fun x hx => hz.2 x ⟨hx.1, hx.2.trans (hlu x)⟩⟩
    simpa only [z, FigureUtilityWithValue, ite_eq_right hne] using hz.1.2
  rw [expenditure_eq_of_mem hz', ← expenditure_eq_of_mem hz]
  exact candidateUtility_expenditure figure_candidateSystem hv hp

/-- Reconstructing the unchanged expenditure always restores the upper-semicontinuous value four. -/
theorem figure_override_reconstruction {r : ℝ} (hr : r ≤ 4) {p : Fin 2 → ℝ}
    (hp : StrictlyPositive p) (v : ℝ) (hv : 0 ≤ v) :
    expenditure (FigureUtilityWithValue r) p v = expenditure FigureUtility p v ∧
      FigureUtility ![1, 0] = 4 :=
  ⟨(figure_override_expenditure hr hv hp).trans
      (candidateUtility_expenditure figure_candidateSystem hv hp).symm,
    figure_utility_meeting_point⟩

/-- Above the meeting point the horizontal-axis utility is again affine, shifted by two. -/
theorem figure_utility_axis_right {t : ℝ} (ht : 1 ≤ t) :
    FigureUtility ![t, 0] = 2 * (t + 1) := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hx : (![t, 0] : Fin 2 → ℝ) ∈ nonnegOrthant 2 := by
    intro i
    fin_cases i
    · exact ht0
    · exact le_rfl
  have hu0 : 0 ≤ FigureUtility ![t, 0] := (candidateUtility_greatest figure_candidateSystem hx).1.1
  have ha := (figure_axis_contour ht0 hu0).mp le_rfl
  apply le_antisymm
  · by_cases h : FigureUtility ![t, 0] ≤ 4
    · linarith
    · rw [figure_intercept_high (le_of_not_ge h)] at ha
      linarith
  · apply (figure_axis_contour ht0 (by linarith)).mpr
    rw [figure_intercept_high (by linarith)]
    linarith

/-- Horizontal-axis utility is strictly increasing across the discontinuity as well. -/
theorem figure_axis_strict {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    FigureUtility ![s, 0] < FigureUtility ![t, 0] := by
  by_cases hs1 : s < 1
  · rw [figure_utility_axis_left hs hs1]
    by_cases ht1 : t < 1
    · rw [figure_utility_axis_left (hs.trans hst.le) ht1]
      linarith
    · rw [figure_utility_axis_right (le_of_not_gt ht1)]
      linarith
  · rw [figure_utility_axis_right (le_of_not_gt hs1),
      figure_utility_axis_right ((le_of_not_gt hs1).trans hst.le)]
    linarith

/-- Strict feasibility for one parabolic contour permits a strictly higher nearby target. -/
theorem figure_slack_improvement {x : Fin 2 → ℝ} (hx : x ∈ nonnegOrthant 2)
    {v : ℝ} (hv : 0 ≤ v)
    (hslack : 0 < QuadraticContourUtility (FigureIntercept v) (FigureCurvature v) x) :
    v < FigureUtility x := by
  have hc : Continuous (fun w : ℝ =>
      QuadraticContourUtility (FigureIntercept w) (FigureCurvature w) x) := by
    unfold QuadraticContourUtility FigureIntercept FigureCurvature
    fun_prop
  have he : ∀ᶠ w : ℝ in 𝓝[>] v,
      0 < QuadraticContourUtility (FigureIntercept w) (FigureCurvature w) x :=
    (hc.continuousAt.eventually (eventually_gt_nhds hslack)).filter_mono nhdsWithin_le_nhds
  have hI : ∀ᶠ w : ℝ in 𝓝[>] v, v < w := self_mem_nhdsWithin
  obtain ⟨w, hw, hwu⟩ := (hI.and he).exists
  have hxw : x ∈ empConstraintSet FigureUtility w := by
    rw [figure_utility_contour (hv.trans hw.le)]
    exact ⟨hx, hwu.le⟩
  exact hw.trans_le hxw.2

/-- The parabolic constraint binds at every bundle's recovered utility. -/
theorem figure_constraint_binding {x : Fin 2 → ℝ} (hx : x ∈ nonnegOrthant 2) :
    QuadraticContourUtility (FigureIntercept (FigureUtility x))
      (FigureCurvature (FigureUtility x)) x = 0 := by
  have hv : 0 ≤ FigureUtility x := (candidateUtility_greatest figure_candidateSystem hx).1.1
  have hmem : x ∈ empConstraintSet FigureUtility (FigureUtility x) := ⟨hx, le_rfl⟩
  rw [figure_utility_contour hv] at hmem
  apply le_antisymm ?_ hmem.2
  by_contra hn
  exact (lt_irrefl _) (figure_slack_improvement hx hv (lt_of_not_ge hn))

/-- The figure's utility is strictly increasing for every nonzero nonnegative bundle increase. -/
theorem figure_utility_strictlyMonotone {x y : Fin 2 → ℝ}
    (hx : x ∈ nonnegOrthant 2) (hxy : x ≤ y) (hne : x ≠ y) :
    FigureUtility x < FigureUtility y := by
  have hy : y ∈ nonnegOrthant 2 := fun i => (hx i).trans (hxy i)
  let v := FigureUtility x
  let a := FigureIntercept v
  let c := FigureCurvature v
  have hv : 0 ≤ v := (candidateUtility_greatest figure_candidateSystem hx).1.1
  have hc : 0 < c := zero_lt_one.trans_le (figure_curvature_ge_one v)
  have hbind := figure_constraint_binding hx
  change x 1 - c * (max (a - x 0) 0) ^ 2 = 0 at hbind
  have hm : max (a - y 0) 0 ≤ max (a - x 0) 0 :=
    max_le_max (by linarith [hxy 0]) le_rfl
  have hs : (max (a - y 0) 0) ^ 2 ≤ (max (a - x 0) 0) ^ 2 :=
    (sq_le_sq₀ (le_max_right _ _) (le_max_right _ _)).mpr hm
  rcases (hxy 1).eq_or_lt with he | hlt
  · by_cases hx1 : x 1 = 0
    · have hxe : x = ![x 0, 0] := by ext i; fin_cases i <;> simp [hx1]
      have hye : y = ![y 0, 0] := by ext i; fin_cases i <;> simp [← he, hx1]
      have h0 : x 0 < y 0 := lt_of_le_of_ne (hxy 0) (by
        intro he0
        apply hne
        ext i
        fin_cases i
        · exact he0
        · exact he)
      rw [hxe, hye]
      exact figure_axis_strict (hx 0) h0
    · have hxpos : 0 < x 1 := lt_of_le_of_ne (hx 1) (Ne.symm hx1)
      have ham : 0 < max (a - x 0) 0 := by
        by_contra hn
        have hz : max (a - x 0) 0 = 0 := le_antisymm (le_of_not_gt hn) (le_max_right _ _)
        rw [hz] at hbind
        nlinarith
      have hax : x 0 < a := by
        rcases lt_max_iff.mp ham with h | h
        · linarith
        · exact False.elim (lt_irrefl _ h)
      have h0 : x 0 < y 0 := lt_of_le_of_ne (hxy 0) (by
        intro he0
        apply hne
        ext i
        fin_cases i
        · exact he0
        · exact he)
      have hm' : max (a - y 0) 0 < max (a - x 0) 0 := by
        rw [max_eq_left (sub_pos.mpr hax).le]
        exact max_lt_iff.mpr ⟨by linarith, by linarith⟩
      have hs' := (sq_lt_sq₀ (le_max_right (a - y 0) 0)
        (le_max_right (a - x 0) 0)).mpr hm'
      apply figure_slack_improvement hy hv
      change 0 < y 1 - c * (max (a - y 0) 0) ^ 2
      nlinarith [mul_lt_mul_of_pos_left hs' hc]
  · apply figure_slack_improvement hy hv
    change 0 < y 1 - c * (max (a - y 0) 0) ^ 2
    nlinarith [mul_le_mul_of_nonneg_left hs hc.le]

/-- Below level two the contours are horizontal translates of the lower heavy curve. -/
theorem figure_parameters_low {v : ℝ} (hv : v ≤ 2) :
    FigureIntercept v = v / 2 ∧ FigureCurvature v = 1 := by
  constructor
  · unfold FigureIntercept
    rw [min_eq_left (by linarith), max_eq_right (by linarith), add_zero]
  · unfold FigureCurvature
    rw [min_eq_left (by linarith), max_eq_left (by linarith)]

/-- Between levels two and four the contours meet at the same horizontal intercept. -/
theorem figure_parameters_middle {v : ℝ} (hv : 2 ≤ v) (hv4 : v ≤ 4) :
    FigureIntercept v = 1 ∧ FigureCurvature v = v / 2 := by
  constructor
  · unfold FigureIntercept
    rw [min_eq_right (by linarith), max_eq_right (by linarith), add_zero]
  · unfold FigureCurvature
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]

/-- Above level four the contours are horizontal translates of the upper heavy curve. -/
theorem figure_parameters_high {v : ℝ} (hv : 4 ≤ v) :
    FigureIntercept v = v / 2 - 1 ∧ FigureCurvature v = 2 := by
  refine ⟨figure_intercept_high hv, ?_⟩
  unfold FigureCurvature
  rw [min_eq_right (by linarith)]
  norm_num

/-- At utility four, the horizontal tangent makes the meeting point strictly more
expensive than an available bundle at every strictly positive price. -/
theorem figure_cost_below_meeting {p : Fin 2 → ℝ} (hp : StrictlyPositive p) :
    FigureExpenditure p 4 < p 0 := by
  have hp₁ : 0 < p 1 := hp 1
  let ε := min (1 / 2 : ℝ) (p 0 / (4 * p 1))
  have hε : 0 < ε := lt_min (by norm_num) (div_pos (hp 0) (by positivity))
  have hεh : ε ≤ 1 / 2 := min_le_left _ _
  have hεp : ε ≤ p 0 / (4 * p 1) := min_le_right _ _
  have hprod : ε * (4 * p 1) ≤ p 0 :=
    (le_div_iff₀ (by positivity : 0 < 4 * p 1)).mp hεp
  have hstrict : 2 * p 1 * ε < p 0 := by nlinarith [hp 0]
  have hquad := mul_lt_mul_of_pos_right hstrict hε
  have h := quadratic_expenditure_le_graph (a := 1) (c := 2) (t := 1 - ε)
    (by norm_num) (by linarith) hp
  rw [show 1 - (1 - ε) = ε by ring, max_eq_left hε.le] at h
  have ha : FigureIntercept 4 = 1 := by norm_num [FigureIntercept]
  have hc : FigureCurvature 4 = 2 := by norm_num [FigureCurvature]
  unfold FigureExpenditure
  rw [ha, hc]
  exact h.trans_lt (by nlinarith)

/-- Every expenditure minimizer stays away from the discontinuity, not only the explicit one. -/
theorem figure_meeting_not_minimizer {v : ℝ} (hv : 0 ≤ v) {p : Fin 2 → ℝ}
    (hp : StrictlyPositive p) :
    (![1, 0] : Fin 2 → ℝ) ∉ HicksianDemand FigureUtility p v := by
  intro hx
  have hv4 : v ≤ 4 := by simpa only [figure_utility_meeting_point] using hx.1.2
  have hmono := (figure_expenditure_strictMono hp).monotoneOn hv
    (show (4 : ℝ) ∈ Set.Ici 0 by simp) hv4
  have hlt : FigureExpenditure p v < p 0 := hmono.trans_lt (figure_cost_below_meeting hp)
  have he := expenditure_eq_of_mem hx
  have he' : FigureExpenditure p v = p 0 := by
    rw [← candidateUtility_expenditure figure_candidateSystem hv hp]
    simpa [FigureUtility, dotProduct, Fin.sum_univ_two] using he
  rw [he'] at hlt
  exact lt_irrefl _ hlt

end Kreps.ClassicDemandTheory.Expenditure
