/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.Expenditure.ParabolicContours

/-!
Attributed whole-file copy of
Volume1/10_ExpenditureMinimization/ExpenditureMinimization/FigureExpenditure.lean
at repository commit `4a61aad692da2decc5d152311cadac5ecca7b898`.

# An explicit regular expenditure function for Figure 10.2

Kreps I, pp. 251–252. Parabolic contours have a common horizontal intercept at one for
utility levels two through four, with curvature changing continuously between them.
Outside this band the curves are horizontal translates. Exact minimization proves
joint continuity, strict target increase, unboundedness and all price-section properties.
Thus this is a concrete realization of the figure satisfying all Proposition 10.15 hypotheses.
-/

namespace Kreps.ClassicDemandTheory.Expenditure
open ClassicalDemand ConsumerChoice Filter Topology

/-- The horizontal intercept is constant for utility levels two through four. -/
noncomputable def FigureIntercept (v : ℝ) : ℝ := min (v / 2) 1 + max (v / 2 - 2) 0

/-- Curvature increases from one to two between the two heavy curves in Figure 10.2. -/
noncomputable def FigureCurvature (v : ℝ) : ℝ := max 1 (min (v / 2) 2)

/-- Intercept plus curvature encodes the target level exactly. -/
theorem figure_parameter_sum (v : ℝ) : FigureIntercept v + FigureCurvature v = v / 2 + 1 := by
  unfold FigureIntercept FigureCurvature
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- Both parabolic parameters are nondecreasing. -/
theorem figure_parameters_monotone : Monotone FigureIntercept ∧ Monotone FigureCurvature := by
  constructor
  · intro v w hvw
    have hd : v / 2 ≤ w / 2 := by linarith
    exact add_le_add (min_le_min hd le_rfl) (max_le_max (by linarith) le_rfl)
  · intro v w hvw
    exact max_le_max le_rfl (min_le_min (by linarith) le_rfl)

/-- The intercept is nonnegative on the target domain. -/
theorem figure_intercept_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ FigureIntercept v :=
  add_nonneg (le_min (by linarith) zero_le_one) (le_max_right _ _)

/-- The intercept is strictly positive above the zero target. -/
theorem figure_intercept_pos {v : ℝ} (hv : 0 < v) : 0 < FigureIntercept v :=
  add_pos_of_pos_of_nonneg (lt_min (by linarith) zero_lt_one) (le_max_right _ _)

/-- Curvature stays strictly positive. -/
theorem figure_curvature_ge_one (v : ℝ) : 1 ≤ FigureCurvature v := le_max_left _ _

/-- Above level four the curves are horizontal translates of one fixed parabola. -/
theorem figure_intercept_high {v : ℝ} (hv : 4 ≤ v) : FigureIntercept v = v / 2 - 1 := by
  unfold FigureIntercept
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  ring

/-- Expenditure on the explicit parabolic family. -/
noncomputable def FigureExpenditure (p : Fin 2 → ℝ) (v : ℝ) : ℝ :=
  expenditure (QuadraticContourUtility (FigureIntercept v) (FigureCurvature v)) p 0

/-- Any nonnegative horizontal coordinate gives a feasible point on the parabolic graph. -/
theorem quadratic_expenditure_le_graph {a c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    {p : Fin 2 → ℝ} (hp : StrictlyPositive p) :
    expenditure (QuadraticContourUtility a c) p 0 ≤
      p 0 * t + p 1 * c * (max (a - t) 0) ^ 2 := by
  have hx : (![t, c * (max (a - t) 0) ^ 2] : Fin 2 → ℝ) ∈
      empConstraintSet (QuadraticContourUtility a c) 0 := by
    constructor
    · intro i
      fin_cases i
      · exact ht
      · exact mul_nonneg hc (sq_nonneg _)
    · simp [QuadraticContourUtility]
  have h := supportFn_le (exp_bddBelow (u := QuadraticContourUtility a c) hp 0) hx
  simpa only [expenditure, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_assoc] using h

/-- Increasing intercept and curvature weakly raises expenditure. -/
theorem quadratic_expenditure_monotone {a b c d : ℝ}
    (hab : a ≤ b) (hb : 0 ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) (hd : 0 < d)
    {p : Fin 2 → ℝ} (hp : StrictlyPositive p) :
    expenditure (QuadraticContourUtility a c) p 0 ≤
      expenditure (QuadraticContourUtility b d) p 0 := by
  let z := QuadraticInput b (p 0) (d * p 1)
  obtain ⟨hz0, hzb⟩ := quadraticInput_bounds hb (hp 0) (mul_pos hd (hp 1))
  have ht : max (a - z) 0 ≤ b - z := max_le (by linarith) (sub_nonneg.mpr hzb)
  have hsq : (max (a - z) 0) ^ 2 ≤ (b - z) ^ 2 :=
    sq_le_sq₀ (le_max_right _ _) (sub_nonneg.mpr hzb) |>.mpr ht
  have hmul := (mul_le_mul_of_nonneg_left hsq hc).trans
    (mul_le_mul_of_nonneg_right hcd (sq_nonneg _))
  have h := quadratic_expenditure_le_graph (a := a) hc hz0 hp
  rw [quadratic_expenditure_formula hb hd hp]
  exact h.trans (by dsimp [z] at hmul ⊢; nlinarith [mul_le_mul_of_nonneg_left hmul (hp 1).le])

/-- Strict increase in the intercept strictly raises expenditure at positive prices. -/
theorem quadratic_expenditure_strict_intercept {a b c : ℝ}
    (hab : a < b) (hb : 0 < b) (hc : 0 < c) {p : Fin 2 → ℝ}
    (hp : StrictlyPositive p) :
    expenditure (QuadraticContourUtility a c) p 0 <
      expenditure (QuadraticContourUtility b c) p 0 := by
  let z := QuadraticInput b (p 0) (c * p 1)
  have hz0 : 0 ≤ z := le_max_left _ _
  have hzb := quadraticInput_lt_intercept hb (hp 0) (mul_pos hc (hp 1))
  have ht : max (a - z) 0 < b - z := max_lt_iff.mpr ⟨by linarith, by linarith⟩
  have hsq : (max (a - z) 0) ^ 2 < (b - z) ^ 2 :=
    sq_lt_sq₀ (le_max_right _ _) (by linarith) |>.mpr ht
  have hmul := mul_lt_mul_of_pos_left hsq (mul_pos (hp 1) hc)
  have h := quadratic_expenditure_le_graph (a := a) hc.le hz0 hp
  rw [quadratic_expenditure_formula hb.le hc hp]
  exact h.trans_lt (by dsimp [z] at hmul ⊢; linarith)

/-- Strict increase in curvature strictly raises expenditure when the intercept is positive. -/
theorem quadratic_expenditure_strict_curvature {a c d : ℝ}
    (ha : 0 < a) (hc : 0 ≤ c) (hcd : c < d) {p : Fin 2 → ℝ}
    (hp : StrictlyPositive p) :
    expenditure (QuadraticContourUtility a c) p 0 <
      expenditure (QuadraticContourUtility a d) p 0 := by
  have hd : 0 < d := hc.trans_lt hcd
  let z := QuadraticInput a (p 0) (d * p 1)
  have hz0 : 0 ≤ z := le_max_left _ _
  have hza := quadraticInput_lt_intercept ha (hp 0) (mul_pos hd (hp 1))
  have hsq : 0 < (a - z) ^ 2 := sq_pos_of_pos (by linarith)
  have hmul := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hcd hsq) (hp 1)
  have h := quadratic_expenditure_le_graph (a := a) hc hz0 hp
  rw [max_eq_left (show 0 ≤ a - z by linarith)] at h
  rw [quadratic_expenditure_formula ha.le hd hp]
  exact h.trans_lt (by dsimp [z] at hmul ⊢; nlinarith)

/-- The Figure 10.2 expenditure is strictly increasing at every positive price. -/
theorem figure_expenditure_strictMono {p : Fin 2 → ℝ} (hp : StrictlyPositive p) :
    StrictMonoOn (FigureExpenditure p) (Set.Ici 0) := by
  intro v hv w hw hvw
  have ha := figure_parameters_monotone.1 hvw.le
  have hc := figure_parameters_monotone.2 hvw.le
  have hc₀ : 0 < FigureCurvature v := zero_lt_one.trans_le (figure_curvature_ge_one v)
  have hc₁ : 0 < FigureCurvature w := zero_lt_one.trans_le (figure_curvature_ge_one w)
  have haw := figure_intercept_pos (lt_of_le_of_lt hv hvw)
  change expenditure (QuadraticContourUtility _ _) p 0 < expenditure _ p 0
  rcases ha.eq_or_lt with he | hlt
  · have hcw : FigureCurvature v < FigureCurvature w := by
      have hsumv := figure_parameter_sum v
      have hsumw := figure_parameter_sum w
      linarith
    rw [he]
    exact quadratic_expenditure_strict_curvature haw hc₀.le hcw hp
  · exact (quadratic_expenditure_strict_intercept hlt haw hc₀ hp).trans_le
      (quadratic_expenditure_monotone le_rfl haw.le hc₀.le hc hc₁ hp)

/-- Expenditure on the parabolic family is jointly continuous in positive prices and targets. -/
theorem figure_expenditure_continuous :
    ContinuousOn (fun z : (Fin 2 → ℝ) × ℝ => FigureExpenditure z.1 z.2)
      {z | StrictlyPositive z.1 ∧ 0 ≤ z.2} := by
  let F : ((Fin 2 → ℝ) × ℝ) → ℝ := fun q =>
    q.1 0 * QuadraticInput (FigureIntercept q.2) (q.1 0) (FigureCurvature q.2 * q.1 1) +
      q.1 1 * FigureCurvature q.2 *
        (FigureIntercept q.2 -
          QuadraticInput (FigureIntercept q.2) (q.1 0) (FigureCurvature q.2 * q.1 1)) ^ 2
  have hF : ContinuousOn F {z | StrictlyPositive z.1 ∧ 0 ≤ z.2} := by
    intro q hq
    have hc : 0 < FigureCurvature q.2 := zero_lt_one.trans_le (figure_curvature_ge_one q.2)
    have hp : 0 < q.1 1 := hq.1 1
    have hd : 2 * (FigureCurvature q.2 * q.1 1) ≠ 0 := by positivity
    have ha : Continuous FigureIntercept := by unfold FigureIntercept; fun_prop
    have hb : Continuous FigureCurvature := by unfold FigureCurvature; fun_prop
    apply ContinuousAt.continuousWithinAt
    unfold F QuadraticInput
    fun_prop
  apply hF.congr
  intro q hq
  exact quadratic_expenditure_formula (figure_intercept_nonneg hq.2)
    (zero_lt_one.trans_le (figure_curvature_ge_one q.2)) hq.1

/-- The zero target costs zero at every positive price. -/
theorem figure_expenditure_zero {p : Fin 2 → ℝ} (hp : StrictlyPositive p) :
    FigureExpenditure p 0 = 0 := by
  have ha : FigureIntercept 0 = 0 := by norm_num [FigureIntercept]
  have hc : FigureCurvature 0 = 1 := by norm_num [FigureCurvature]
  have hu : QuadraticContourUtility 0 1 0 = 0 := by norm_num [QuadraticContourUtility]
  unfold FigureExpenditure
  rw [ha, hc]
  simpa only [hu] using proposition_10_4b_zero (QuadraticContourUtility 0 1) hp

/-- A lower bound for parabolic cost obtained by unconstrained square completion. -/
theorem quadratic_expenditure_lower_bound {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    {p : Fin 2 → ℝ} (hp : StrictlyPositive p) :
    p 0 * a - (p 0) ^ 2 / (4 * (c * p 1)) ≤
      expenditure (QuadraticContourUtility a c) p 0 := by
  rw [quadratic_expenditure_formula ha hc hp]
  let z := QuadraticInput a (p 0) (c * p 1)
  let d := c * p 1
  have hd : 0 < d := mul_pos hc (hp 1)
  have h : p 0 * a - (p 0 * z + d * (a - z) ^ 2) ≤ (p 0) ^ 2 / (4 * d) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * d)).mpr
    nlinarith [sq_nonneg (2 * d * (a - z) - p 0)]
  dsimp [d, z] at h
  nlinarith

/-- The candidate expenditure is unbounded on its nonnegative target interval. -/
theorem figure_expenditure_unbounded {p : Fin 2 → ℝ} (hp : StrictlyPositive p) (K : ℝ) :
    ∃ v ∈ Set.Ici 0, K < FigureExpenditure p v := by
  let C := (p 0) ^ 2 / (4 * p 1)
  let a := max ((K + C) / p 0 + 1) 2
  let v := 2 * (a + 1)
  have ha : 2 ≤ a := le_max_right _ _
  have hv : 4 ≤ v := by dsimp [v]; linarith
  have hav : FigureIntercept v = a := by rw [figure_intercept_high hv]; dsimp [v]; ring
  have hC : p 0 * a - C ≤ FigureExpenditure p v := by
    have hc := figure_curvature_ge_one v
    have h₀ := quadratic_expenditure_lower_bound (a := a) (c := 1) (by linarith)
      zero_lt_one hp
    have h₁ := quadratic_expenditure_monotone (a := a) (b := a) (c := 1)
      le_rfl (by linarith) zero_le_one hc (zero_lt_one.trans_le hc) hp
    change p 0 * a - C ≤ expenditure (QuadraticContourUtility _ _) p 0
    rw [hav]
    have h₀' : p 0 * a - C ≤ expenditure (QuadraticContourUtility a 1) p 0 := by
      simpa only [one_mul, C] using h₀
    exact h₀'.trans h₁
  refine ⟨v, show 0 ≤ v by dsimp [v]; linarith, lt_of_lt_of_le ?_ hC⟩
  have hl := le_max_left ((K + C) / p 0 + 1) 2
  have he : (K + C) / p 0 * p 0 = K + C := div_mul_cancel₀ _ (hp 0).ne'
  have hm := mul_le_mul_of_nonneg_left hl (hp 0).le
  dsimp [a]
  nlinarith [hp 0]

/-- Figure 10.2 satisfies every primitive candidate-expenditure assumption. -/
theorem figure_candidateSystem : CandidateSystem FigureExpenditure (Set.Ici 0) := by
  refine ⟨by simp, fun _ hv => hv, fun _ _ _ hv => hv.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact ⟨v + 1, show 0 ≤ v + 1 by have h : 0 ≤ v := hv; linarith, by linarith⟩
  · intro v _
    exact ⟨proposition_10_3a_value _ 0, proposition_10_4d _ 0,
      fun p _ _ ha => proposition_10_4a _ p 0 ha,
      fun _ _ hp hpq => proposition_10_4c_prices _ hp hpq 0⟩
  · intro p hp
    have hc := figure_expenditure_continuous.comp (s := Set.Ici 0)
      (f := fun v : ℝ => (p, v)) (continuous_const.prodMk continuous_id).continuousOn
      (fun v hv => ⟨hp, hv⟩)
    exact hc
  · exact fun _ hp => figure_expenditure_strictMono hp
  · exact fun _ hp => figure_expenditure_zero hp
  · exact fun _ hp => figure_expenditure_unbounded hp

end Kreps.ClassicDemandTheory.Expenditure
