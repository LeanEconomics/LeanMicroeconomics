/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazardConstraints.PrincipalEffort
import IncentivesMoralHazardConstraints.ContinuousEffort

/-!
# The first-order approach: a solved model, non-existence and the noise model

Laffont and Martimort, Section 5.2.3 (pp. 192-195).

* `linearModel`: output in `[0, 1]` with density `1 + (e/2)(2 q - 1)`; MLRP and CCDF hold.
* `linearModel_solution`: with `h(v) = v + v²/2` the relaxed problem has a solution with a
  positive effort and interior payments, so that `EffortModel.proposition_5_3` applies;
  `proposition_5_3_instance`.
* `equation_5_29_printed_false`: at this solution (5.29) fails as printed.
* `claim_5_no_optimum`: Mirrlees' observation (p. 192) that an optimal contract need not exist.
* `claim_5_noise_ccdf`, `claim_5_noise_impossible`: Remark 2, p. 195.
-/

namespace Incentives.MoralHazardConstraints

open Incentives.MoralHazard MeasureTheory

/-- An integral over `[0, 1]` from an antiderivative. -/
theorem integral_unit {g G : ℝ → ℝ} (hg : Continuous g) (hG : ∀ q, HasDerivAt G (g q) q) :
    ∫ q in Set.Icc (0 : ℝ) 1, g q = G 1 - G 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => hG q) (hg.intervalIntegrable _ _)

/-- A model with MLRP and CCDF: output in `[0, 1]`, density `1 + (e/2)(2 q - 1)` for efforts
`e ∈ [0, 1]`, and disutility `1 - √(1 - e²)`. -/
noncomputable def linearModel : EffortModel where
  a := 0
  b := 1
  top := 1
  f := fun e q => 1 + e / 2 * (2 * q - 1)
  fe := fun _ q => (2 * q - 1) / 2
  psi := circleCost.psi
  dpsi := circleCost.d1
  a_lt := one_pos
  top_pos := one_pos
  f_meas := fun e => by fun_prop
  fe_meas := fun e => by fun_prop
  f_cont := by fun_prop
  fe_cont := by fun_prop
  f_pos := fun e he q hq => by nlinarith [he.1, he.2, hq.1, hq.2, mul_nonneg he.1 hq.1]
  f_mass := fun e _ => by
    rw [integral_unit (G := fun q => q + e / 2 * (q ^ 2 - q)) (by fun_prop) fun q => ?_]
    · norm_num
    · refine ((hasDerivAt_id' q).add ((((hasDerivAt_id' q).pow 2).sub
        (hasDerivAt_id' q)).const_mul (e / 2))).congr_deriv ?_
      norm_num
  f_deriv := fun e _ q _ => by
    refine (((((hasDerivAt_id' e).div_const 2).mul_const (2 * q - 1)).const_add 1).congr_deriv
      ?_).hasDerivWithinAt
    ring
  psi_zero := circleCost.psi_zero
  psi_cont := circleCost.psi_cont
  psi_convex := circleCost.psi_strictConvex.convexOn
  psi_deriv := circleCost.hasDeriv1
  dpsi_zero := circleCost.d1_zero
  dpsi_pos := fun _ he => circleCost.d1_pos he
  dpsi_top := circleCost.d1_top

theorem linearModel_f_bounds {e q : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    1 / 2 ≤ linearModel.f e q ∧ linearModel.f e q ≤ 3 / 2 := by
  change 1 / 2 ≤ 1 + e / 2 * (2 * q - 1) ∧ 1 + e / 2 * (2 * q - 1) ≤ 3 / 2
  have h1 := mul_nonneg he.1 hq.1
  have h2 := mul_le_mul he.2 hq.2 hq.1 zero_le_one
  have h3 := mul_nonneg he.1 (sub_nonneg.2 hq.2)
  constructor <;> nlinarith [he.1, he.2]

theorem linearModel_mlrp {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1) : linearModel.MLRP e := by
  intro q hq q' hq' hlt
  have h1 := (linearModel_f_bounds he hq).1
  have h2 := (linearModel_f_bounds he hq').1
  change (2 * q - 1) / 2 / linearModel.f e q < (2 * q' - 1) / 2 / linearModel.f e q'
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  change (2 * q - 1) / 2 * (1 + e / 2 * (2 * q' - 1)) < (2 * q' - 1) / 2 * (1 + e / 2 * (2 * q - 1))
  linarith

theorem linearModel_ccdf : linearModel.CCDF := by
  intro q hq
  have h : ∀ e, linearModel.cdf e q = q + e * ((q ^ 2 - q) / 2) := by
    intro e
    have hq0 : 0 ≤ q := hq.1
    change ∫ x in Set.Icc 0 q, (1 + e / 2 * (2 * x - 1)) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hq0,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun q => q + e / 2 * (q ^ 2 - q))
        (fun x _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · ring
    · refine ((hasDerivAt_id' x).add ((((hasDerivAt_id' x).pow 2).sub
        (hasDerivAt_id' x)).const_mul (e / 2))).congr_deriv ?_
      norm_num
  refine ⟨convex_Icc _ _, fun x _ y _ s r _ _ hsr => ?_⟩
  simp only [h, smul_eq_mul]
  refine le_of_eq ?_
  linear_combination (-q) * hsr

/-- The likelihood ratio `f_e / f` of the model. -/
noncomputable def linRho (e q : ℝ) : ℝ := linearModel.fe e q / linearModel.f e q

theorem linRho_meas (e : ℝ) : Measurable (linRho e) :=
  (linearModel.fe_meas e).div (linearModel.f_meas e)

theorem linRho_bound {e q : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    |linRho e q| ≤ 1 := by
  have h1 := (linearModel_f_bounds he hq).1
  have h0 : 0 < linearModel.f e q := by linarith
  rw [linRho, abs_div, abs_of_pos h0, div_le_one h0]
  refine le_trans ?_ h1
  change |(2 * q - 1) / 2| ≤ 1 / 2
  rw [abs_le]; constructor <;> linarith [hq.1, hq.2]

theorem linRho_int {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1) : Integrable (linRho e) linearModel.m := by
  simpa using EffortModel.int_mul (EffortModel.const_int (M := linearModel) 1) (linRho_meas e)
    fun q hq => linRho_bound he hq

/-- The information of output about effort, `∫ f_e² / f`. -/
noncomputable def linInfo (e : ℝ) : ℝ := linearModel.dev (linRho e) e

theorem linInfo_ge {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1) : 1 / 18 ≤ linInfo e := by
  have h1 : ∫ q in Set.Icc (0 : ℝ) 1, (2 * q - 1) ^ 2 / 6 = 1 / 18 := by
    rw [integral_unit (G := fun q => (2 * q - 1) ^ 3 / 36) (by fun_prop) fun q => ?_]
    · norm_num
    · refine (((((hasDerivAt_id' q).const_mul 2).sub_const 1).pow 3).div_const 36).congr_deriv ?_
      norm_num; ring
  rw [← h1]
  refine integral_mono_ae (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
    (EffortModel.int_fe (linRho_int he) he) (EffortModel.ae_of (M := linearModel) fun q hq => ?_)
  obtain ⟨h2, h3⟩ := linearModel_f_bounds he hq
  have h0 : 0 < linearModel.f e q := by linarith
  change (2 * q - 1) ^ 2 / 6 ≤ (2 * q - 1) / 2 / linearModel.f e q * ((2 * q - 1) / 2)
  rw [div_mul_eq_mul_div, le_div_iff₀ h0]
  have := mul_le_mul_of_nonneg_left h3 (sq_nonneg (2 * q - 1))
  nlinarith

theorem linInfo_cont : ContinuousOn linInfo (Set.Icc 0 1) := by
  refine continuousOn_of_dominated (μ := linearModel.m) (bound := fun _ => 1)
    (F := fun e q => linRho e q * linearModel.fe e q)
    (fun e _ => ((linRho_meas e).mul (linearModel.fe_meas e)).aestronglyMeasurable)
    (fun e he => EffortModel.ae_of fun q hq => ?_) (EffortModel.const_int 1)
    (EffortModel.ae_of fun q hq => ?_)
  · rw [Real.norm_eq_abs, abs_mul]
    have h2 : |linearModel.fe e q| ≤ 1 := by
      change |(2 * q - 1) / 2| ≤ 1
      have h3 : 0 ≤ q := hq.1
      have h4 : q ≤ 1 := hq.2
      rw [abs_le]; constructor <;> linarith
    have := mul_le_mul (linRho_bound he hq) h2 (abs_nonneg _) zero_le_one
    rwa [mul_one] at this
  · refine ContinuousOn.mul (ContinuousOn.div ?_ ?_ fun e he => ?_) ?_
    · exact continuousOn_const
    · change ContinuousOn (fun e => 1 + e / 2 * (2 * q - 1)) _; fun_prop
    · have := (linearModel_f_bounds he hq).1
      exact (by linarith : (0 : ℝ) < linearModel.f e q).ne'
    · exact continuousOn_const

theorem linRho_ev {e : ℝ} (he : e ∈ Set.Ioo (0 : ℝ) 1) : linearModel.ev (linRho e) e = 0 := by
  rw [← EffortModel.fe_mass (M := linearModel) he]
  refine integral_congr_ae (EffortModel.ae_of fun q hq => ?_)
  have := (linearModel_f_bounds (Set.Ioo_subset_Icc_self he) hq).1
  exact div_mul_cancel₀ _ (by linarith : (0 : ℝ) < linearModel.f e q).ne'

/-- The candidate profile `ψ(e) + (ψ'(e) / I(e)) f_e / f`. -/
noncomputable def linProfile (e q : ℝ) : ℝ :=
  circleCost.psi e + circleCost.d1 e / linInfo e * linRho e q

/-- The least cost of the effort `e` in the relaxed problem. -/
noncomputable def linCost (e : ℝ) : ℝ :=
  circleCost.psi e + circleCost.psi e ^ 2 / 2 + circleCost.d1 e ^ 2 / (2 * linInfo e)

theorem linProfile_meas (e : ℝ) : Measurable (linProfile e) :=
  ((linRho_meas e).const_mul _).const_add _

theorem linRho_mul_ev {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1) (w : ℝ → ℝ) :
    linearModel.ev (fun q => linRho e q * w q) e = linearModel.dev w e := by
  refine integral_congr_ae (EffortModel.ae_of fun q hq => ?_)
  have := (linearModel_f_bounds he hq).1
  have h0 : linearModel.f e q ≠ 0 := (by linarith : (0 : ℝ) < linearModel.f e q).ne'
  simp only [linRho]; field_simp

theorem linRho_mul_int {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1) {w : ℝ → ℝ}
    (hw : Integrable w linearModel.m) : Integrable (fun q => linRho e q * w q) linearModel.m := by
  have := EffortModel.int_mul hw (linRho_meas e) fun q hq => linRho_bound he hq
  exact this.congr (Filter.Eventually.of_forall fun q => mul_comm _ _)

/-- The candidate satisfies both relaxed constraints with equality, at the cost `linCost e`. -/
theorem linProfile_facts {e : ℝ} (he : e ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (linProfile e) linearModel.m ∧
      Integrable (fun q => linProfile e q ^ 2) linearModel.m ∧
      linearModel.ev (linProfile e) e = circleCost.psi e ∧
      linearModel.dev (linProfile e) e = circleCost.d1 e ∧
      linearModel.ev (fun q => linProfile e q ^ 2) e =
        circleCost.psi e ^ 2 + circleCost.d1 e ^ 2 / linInfo e := by
  have heI := Set.Ioo_subset_Icc_self he
  have hI : linInfo e ≠ 0 := (lt_of_lt_of_le (by norm_num) (linInfo_ge heI)).ne'
  have ir := linRho_int heI
  have ic := EffortModel.const_int (M := linearModel) (circleCost.psi e)
  have i1 : Integrable (fun q => circleCost.d1 e / linInfo e * linRho e q) linearModel.m :=
    ir.const_mul _
  have iy : Integrable (linProfile e) linearModel.m := ic.add i1
  have e1 : linearModel.ev (linProfile e) e = circleCost.psi e := by
    unfold linProfile
    rw [EffortModel.ev_add ic i1 heI, EffortModel.ev_mul, linRho_ev he,
      EffortModel.ev_const _ heI, mul_zero, add_zero]
  have e2 : linearModel.dev (linProfile e) e = circleCost.d1 e := by
    unfold linProfile
    rw [EffortModel.dev_add ic i1 heI, EffortModel.dev_mul, EffortModel.dev_const _ he, zero_add]
    exact div_mul_cancel₀ _ hI
  have e3 : (fun q => linProfile e q ^ 2) = fun q => circleCost.psi e * linProfile e q +
      circleCost.d1 e / linInfo e * (linRho e q * linProfile e q) := by
    funext q; simp only [linProfile]; ring
  have j1 := iy.const_mul (circleCost.psi e)
  have j2 := (linRho_mul_int heI iy).const_mul (circleCost.d1 e / linInfo e)
  refine ⟨iy, by rw [e3]; exact j1.add j2, e1, e2, ?_⟩
  rw [e3, EffortModel.ev_add j1 j2 heI, EffortModel.ev_mul, EffortModel.ev_mul,
    linRho_mul_ev heI, e1, e2]
  ring

/-- `linCost e` bounds from below the cost of every profile that satisfies the relaxed
constraints at the effort `e`, and it is the cost of the candidate. -/
theorem linCost_le {e : ℝ} (he : e ∈ Set.Ioo (0 : ℝ) 1) :
    linearModel.ev (fun q => (quadUtility 1 one_pos).h (linProfile e q)) e = linCost e ∧
    ∀ w, linearModel.Profile (quadUtility 1 one_pos) w → linearModel.Local 0 e w →
      linCost e ≤ linearModel.ev (fun q => (quadUtility 1 one_pos).h (w q)) e := by
  have heI := Set.Ioo_subset_Icc_self he
  obtain ⟨iy, iy2, e1, e2, e3⟩ := linProfile_facts he
  constructor
  · have e4 : (fun q => (quadUtility 1 one_pos).h (linProfile e q)) =
        fun q => linProfile e q + 1 / 2 * linProfile e q ^ 2 := by
      funext q; simp only [quadUtility]; ring
    rw [e4, EffortModel.ev_add iy (iy2.const_mul _) heI, EffortModel.ev_mul, e1, e3, linCost]
    ring
  · intro w hw hl
    have iw := hw.2.2.1
    set c := circleCost.d1 e / linInfo e with hc
    have j1 := iw.const_mul (1 + circleCost.psi e)
    have j2 := (linRho_mul_int heI iw).const_mul c
    have j3 := iy2.const_mul (-(1 / 2))
    have j12 : Integrable (fun q => (1 + circleCost.psi e) * w q + c * (linRho e q * w q))
        linearModel.m := j1.add j2
    have hle := EffortModel.ev_mono (x := fun q => (1 + circleCost.psi e) * w q +
        c * (linRho e q * w q) + -(1 / 2) * linProfile e q ^ 2) (j12.add j3) hw.2.2.2
      (Filter.Eventually.of_forall fun q => by
        have h1 := sq_nonneg (w q - linProfile e q)
        have h2 : linProfile e q = circleCost.psi e + c * linRho e q := rfl
        have h5 : (1 + circleCost.psi e) * w q + c * (linRho e q * w q) =
          (1 + linProfile e q) * w q := by rw [h2]; ring
        simp only [quadUtility]
        rw [h5]
        linarith) heI
    rw [EffortModel.ev_add j12 j3 heI, EffortModel.ev_add j1 j2 heI, EffortModel.ev_mul,
      EffortModel.ev_mul, EffortModel.ev_mul, linRho_mul_ev heI, hl.2.1, e3] at hle
    have h6 : 0 ≤ linearModel.ev w e - circleCost.psi e := hl.2.2
    have h7 : 0 ≤ circleCost.psi e := EffortModel.psi_nonneg (M := linearModel) heI
    have h8 := mul_nonneg h7 h6
    have h9 : c * linearModel.dpsi e = circleCost.d1 e ^ 2 / linInfo e := by
      change circleCost.d1 e / linInfo e * circleCost.d1 e = _; ring
    rw [h9] at hle
    have h10 : circleCost.d1 e ^ 2 / (2 * linInfo e) = circleCost.d1 e ^ 2 / linInfo e / 2 := by
      rw [div_div, mul_comm]
    rw [linCost, h10]
    linarith

/-- The return used in the example. -/
noncomputable def linReturn (q : ℝ) : ℝ := (2 * q - 1) / 24

theorem linReturn_int : Integrable linReturn linearModel.m :=
  (Continuous.continuousOn (by unfold linReturn; fun_prop)).integrableOn_Icc

theorem linReturn_ev (e : ℝ) : linearModel.ev linReturn e = e / 144 := by
  change ∫ q in Set.Icc (0 : ℝ) 1, (2 * q - 1) / 24 * (1 + e / 2 * (2 * q - 1)) = _
  rw [integral_unit (G := fun q => (q ^ 2 - q) / 24 + e / 288 * (2 * q - 1) ^ 3) (by fun_prop)
    fun q => ?_]
  · norm_num; ring
  · refine (((((hasDerivAt_id' q).pow 2).sub (hasDerivAt_id' q)).div_const 24).add
      ((((hasDerivAt_id' q).const_mul 2).sub_const 1 |>.pow 3).const_mul (e / 288))).congr_deriv ?_
    norm_num; ring

theorem circle_bounds {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1) :
    e ^ 2 / 2 ≤ circleCost.psi e ∧ circleCost.psi e ≤ e ^ 2 ∧
      (e ≤ 1 / 2 → circleCost.d1 e ≤ 2 * e) := by
  have h0 : 0 ≤ 1 - e ^ 2 := by nlinarith [he.1, he.2]
  have h1 : Real.sqrt (1 - e ^ 2) ≤ 1 - e ^ 2 / 2 := by
    rw [Real.sqrt_le_left (by nlinarith [he.1, he.2])]; nlinarith [sq_nonneg (e ^ 2)]
  have h2 : 1 - e ^ 2 ≤ Real.sqrt (1 - e ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg e]
  refine ⟨?_, ?_, fun h => ?_⟩
  · change _ ≤ 1 - Real.sqrt (1 - e ^ 2); linarith
  · change 1 - Real.sqrt (1 - e ^ 2) ≤ _; linarith
  · change e / Real.sqrt (1 - e ^ 2) ≤ _
    have h3 : (1 : ℝ) / 2 ≤ Real.sqrt (1 - e ^ 2) := by nlinarith [he.1]
    rw [div_le_iff₀ (by linarith)]
    nlinarith [he.1]

/-- **A solved example of the relaxed problem.** With `h(v) = v + v²/2` and the return
`(2 q - 1)/24`, there is a solution with a positive effort, and all its payments are interior. The
profile of utilities is `ψ(e) + (ψ'(e)/I(e)) f_e/f`. -/
theorem linearModel_solution : ∃ e ∈ Set.Ioo (0 : ℝ) 1,
    linearModel.IsLevelRelaxedBest (quadUtility 1 one_pos) 0 linReturn (linProfile e) e ∧
      (∀ q ∈ Set.Icc (0 : ℝ) 1, linProfile e q ∈ interior (quadUtility 1 one_pos).levels) ∧
      circleCost.d1 e / linInfo e ≤ 1 / 2 := by
  set J : ℝ → ℝ := fun e => e / 144 - linCost e with hJ
  have hInz : ∀ e ∈ Set.Icc (0 : ℝ) 1, 0 < linInfo e := fun e he =>
    lt_of_lt_of_le (by norm_num) (linInfo_ge he)
  have hcont : ContinuousOn J (Set.Icc 0 (1 / 72)) := by
    have s1 : Set.Icc (0 : ℝ) (1 / 72) ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_right (by norm_num)
    have s2 : Set.Icc (0 : ℝ) (1 / 72) ⊆ Set.Ico 0 1 := fun x hx =>
      ⟨hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩
    have c1 := circleCost.psi_cont.mono s1
    have c2 := circleCost.d1_cont.mono s2
    have c3 := linInfo_cont.mono s1
    refine (Continuous.continuousOn (by fun_prop)).sub ((c1.add ((c1.pow 2).div_const 2)).add
      ((c2.pow 2).div (c3.const_mul 2) fun x hx => ?_))
    have := hInz x (s1 hx); positivity
  have hlow : ∀ e ∈ Set.Icc (0 : ℝ) 1, circleCost.psi e ≤ linCost e := fun e he => by
    have h1 := hInz e he
    have h2 : 0 ≤ circleCost.psi e ^ 2 / 2 := by positivity
    have h3 : 0 ≤ circleCost.d1 e ^ 2 / (2 * linInfo e) := by positivity
    unfold linCost; linarith
  have hJ0 : J 0 = 0 := by
    simp only [hJ, linCost, circleCost.psi_zero, circleCost.d1_zero]; norm_num
  obtain ⟨e, heI, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, by norm_num⟩ hcont
  have hall : ∀ x ∈ Set.Icc (0 : ℝ) 1, J x ≤ J e := by
    intro x hx
    rcases le_or_gt x (1 / 72) with h | h
    · exact hmax ⟨hx.1, h⟩
    · refine le_trans ?_ (hJ0 ▸ hmax ⟨le_rfl, by norm_num⟩ : (0 : ℝ) ≤ J e)
      have h1 := hlow x hx
      have h2 := (circle_bounds hx).1
      simp only [hJ]; nlinarith
  have hepos : 0 < e := by
    refine lt_of_le_of_ne heI.1 ?_
    rintro rfl
    have hm : (1 / 10000 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
    have h1 := hall _ hm
    rw [hJ0] at h1
    obtain ⟨b1, b2, b3⟩ := circle_bounds hm
    have b3 := b3 (by norm_num)
    have b4 := linInfo_ge hm
    have b5 : 0 ≤ circleCost.d1 (1 / 10000) := (circleCost.d1_pos (by constructor <;> norm_num)).le
    have h2 : circleCost.d1 (1 / 10000) ^ 2 / (2 * linInfo (1 / 10000)) ≤
        9 * (2 * (1 / 10000)) ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have h3 := pow_le_pow_left₀ b5 b3 2
      nlinarith
    have h4 : 0 ≤ circleCost.psi (1 / 10000) := le_trans (by norm_num) b1
    have h5 := pow_le_pow_left₀ h4 b2 2
    simp only [hJ, linCost] at h1
    norm_num at h1 h2 h5 b2
    linarith
  have he1 : e < 1 := lt_of_le_of_lt heI.2 (by norm_num)
  have he : e ∈ Set.Ioo (0 : ℝ) 1 := ⟨hepos, he1⟩
  have heII := Set.Ioo_subset_Icc_self he
  obtain ⟨iy, iy2, e1, e2, e3⟩ := linProfile_facts he
  obtain ⟨f1, f2⟩ := linCost_le he
  have hc0 : 0 ≤ circleCost.d1 e / linInfo e := (div_pos (circleCost.d1_pos he) (hInz e heII)).le
  have hc : circleCost.d1 e / linInfo e ≤ 1 / 2 := by
    rw [div_le_iff₀ (hInz e heII)]
    have := (circle_bounds heII).2.2 (heI.2.trans (by norm_num))
    have := linInfo_ge heII
    linarith [heI.2]
  have hint : ∀ q ∈ Set.Icc (0 : ℝ) 1,
      linProfile e q ∈ interior (quadUtility 1 one_pos).levels := by
    intro q hq
    have hlev : interior (quadUtility 1 one_pos).levels = Set.Ioi (-(1 / 1)) := interior_Ici
    rw [hlev, Set.mem_Ioi]
    have h1 := abs_le.1 (linRho_bound heII hq)
    have h2 : 0 ≤ circleCost.psi e := EffortModel.psi_nonneg (M := linearModel) heII
    have h3 := mul_le_mul_of_nonneg_left h1.1 hc0
    unfold linProfile; linarith
  have hcostint : Integrable (fun q => (quadUtility 1 one_pos).h (linProfile e q)) linearModel.m :=
    (iy.add (iy2.const_mul (1 / 2))).congr (Filter.Eventually.of_forall fun q => by
      simp only [quadUtility, Pi.add_apply]; ring)
  have hprof : linearModel.Profile (quadUtility 1 one_pos) (linProfile e) :=
    ⟨linProfile_meas e, EffortModel.ae_of fun q hq => interior_subset (hint q hq), iy, hcostint⟩
  refine ⟨e, he, ⟨⟨hprof, ⟨⟨hepos.le, he1⟩, e2, ?_⟩⟩, fun w e' hw hl => ?_⟩, hint, hc⟩
  · change (0 : ℝ) ≤ linearModel.ev (linProfile e) e - circleCost.psi e
    rw [e1, sub_self]
  · have he' := Set.Ico_subset_Icc_self hl.1
    rw [EffortModel.profit_eq linReturn_int hw.2.2.2 he',
      EffortModel.profit_eq linReturn_int hcostint heII, linReturn_ev, linReturn_ev, f1]
    refine le_trans ?_ (hall e' he')
    simp only [hJ]
    rcases hl.1.1.eq_or_lt with h | h
    · subst h
      obtain ⟨j1, j2, -⟩ := EffortModel.jensen hw he'
      have h1 : 0 ≤ linearModel.ev w 0 := by
        have := hl.2.2
        change (0 : ℝ) ≤ linearModel.ev w 0 - circleCost.psi 0 at this
        rwa [circleCost.psi_zero, sub_zero] at this
      have h2 : 0 ≤ (quadUtility 1 one_pos).h (linearModel.ev w 0) := by
        simp only [quadUtility]; positivity
      have h3 : linCost 0 = 0 := by
        have := hJ0; simp only [hJ] at this; linarith
      rw [h3]; linarith
    · have := (linCost_le ⟨h, hl.1.2⟩).2 w hw hl
      linarith

/-- **An instance of Proposition 5.3.** In the solved example the original problem `(P)`, with all
the incentive constraints (5.18), has a solution with a positive effort; it is the solution of the
relaxed problem, and it is increasing in output. -/
theorem proposition_5_3_instance : ∃ e ∈ Set.Ioo (0 : ℝ) 1, ∃ t : ℝ → ℝ,
    linearModel.IsRelaxedBest (quadUtility 1 one_pos) 0 linReturn t e ∧
      linearModel.IsSecondBest (quadUtility 1 one_pos) 0 linReturn t e ∧
      ∃ N, linearModel.m N = 0 ∧ ∀ q ∉ N, ∀ q' ∉ N, q < q' → t q < t q' := by
  obtain ⟨e, he, hbest, hint, -⟩ := linearModel_solution
  obtain ⟨t, ht, s1, -⟩ := hbest.1.1.contract
  have hr := (EffortModel.levels_iff (S := linReturn) (e := e) (U0 := 0) ht hbest.1.1 s1).2.2 hbest
  have hi : ∀ᵐ q ∂linearModel.m,
      (quadUtility 1 one_pos).u (t q) ∈ interior (quadUtility 1 one_pos).levels := by
    filter_upwards [s1, EffortModel.ae_of (M := linearModel) hint] with q j1 j2
    rw [← j1]; exact j2
  have hm := linearModel_mlrp (Set.Ioo_subset_Icc_self he)
  obtain ⟨N, hN, h1, -⟩ := EffortModel.proposition_5_2 (quadUtility_riskAverse one_pos)
    (quadUtility_marginal one_pos) linReturn_int hr he.1 hi hm
  exact ⟨e, he, t, hr, (EffortModel.proposition_5_3 (quadUtility_riskAverse one_pos)
    (quadUtility_marginal one_pos) linearModel_ccdf linReturn_int hr he.1 hm hi).1.2, N, hN, h1⟩

/-- **Equation (5.29) is false as printed.** In the solved example the multipliers of (5.22) are
determined, the condition with the multiplier `λ` of the incentive constraint holds, and the printed
condition, with the multiplier `μ` of the participation constraint, does not (here `f_ee = 0`). -/
theorem equation_5_29_printed_false : ∃ e ∈ Set.Ioo (0 : ℝ) 1, ∃ v : ℝ → ℝ,
    let U := quadUtility 1 one_pos
    let A := linearModel.dev (fun q => linReturn q - U.h (v q)) e
    linearModel.IsLevelRelaxedBest U 0 linReturn v e ∧
      ∃ lam mu : ℝ, 0 < lam ∧ 0 < mu ∧
        (∀ᵐ q ∂linearModel.m, 1 / (1 / Real.sqrt (1 + 2 * 1 * U.h (v q))) =
          mu + lam * (linearModel.fe e q / linearModel.f e q)) ∧
        A + lam * (∫ q, v q * 0 ∂linearModel.m - circleCost.d2 e) = 0 ∧
        A + mu * (∫ q, v q * 0 ∂linearModel.m - circleCost.d2 e) ≠ 0 := by
  obtain ⟨e, he, hbest, hint, hc⟩ := linearModel_solution
  have heI := Set.Ioo_subset_Icc_self he
  refine ⟨e, he, linProfile e, hbest, ?_⟩
  obtain ⟨lam, mu, l1, l2, l3, l4⟩ := EffortModel.equation_5_29 (quadUtility_riskAverse one_pos)
    (quadUtility_marginal one_pos) linReturn_int hbest he.1 (EffortModel.ae_of hint)
    (fee := fun _ _ => 0) (C2 := 0) (d2 := circleCost.d2 e)
    (fun x _ q _ => hasDerivAt_const x ((2 * q - 1) / 2)) (fun _ _ _ _ => by simp)
    measurable_const (circleCost.hasDeriv2 e he)
  refine ⟨lam, mu, l1, l2, l3, l4, fun hcon => ?_⟩
  -- the multipliers are `1 + ψ` and `ψ' / I`
  have h1 : ∀ᵐ q ∂linearModel.m, 1 + linProfile e q = mu + lam * linRho e q := by
    filter_upwards [l3, EffortModel.ae_of (M := linearModel) hint] with q j1 j2
    have hlev : interior (quadUtility 1 one_pos).levels = Set.Ioi (-(1 / 1)) := interior_Ici
    rw [hlev, Set.mem_Ioi] at j2
    have e4 : 1 + 2 * 1 * (quadUtility 1 one_pos).h (linProfile e q) =
        (1 + linProfile e q) ^ 2 := by
      simp only [quadUtility]; ring
    rw [one_div_one_div, e4, Real.sqrt_sq (by linarith)] at j1
    exact j1
  obtain ⟨iy, -, e1, e2, -⟩ := linProfile_facts he
  have ir := linRho_int heI
  have h2 := EffortModel.ev_congr h1 e
  rw [EffortModel.ev_add (EffortModel.const_int 1) iy heI,
    EffortModel.ev_add (EffortModel.const_int mu) (ir.const_mul lam) heI, EffortModel.ev_mul,
    linRho_ev he, EffortModel.ev_const _ heI, EffortModel.ev_const _ heI, e1] at h2
  have h3 := EffortModel.dev_congr h1 e
  rw [EffortModel.dev_add (EffortModel.const_int 1) iy heI,
    EffortModel.dev_add (EffortModel.const_int mu) (ir.const_mul lam) heI, EffortModel.dev_mul,
    EffortModel.dev_const _ he, EffortModel.dev_const _ he, e2] at h3
  have hI : 0 < linInfo e := lt_of_lt_of_le (by norm_num) (linInfo_ge heI)
  have h4 : circleCost.d1 e = lam * linInfo e := by
    have : linearModel.dev (linRho e) e = linInfo e := rfl
    rw [this] at h3; linarith
  rw [h4, mul_div_cancel_right₀ _ hI.ne'] at hc
  have h5 : 0 ≤ circleCost.psi e := EffortModel.psi_nonneg (M := linearModel) heI
  rcases (EffortModel.equation_5_29_printed_iff l4).1 hcon with h6 | h6
  · linarith
  · have := circleCost.d2_pos e he
    simp only [mul_zero, integral_zero] at h6
    linarith

/-! ### An optimal contract need not exist -/

/-- Output on `[0, 1]` with density `2 q` with effort and uniform without: a very low output is
almost conclusive evidence of shirking, as the likelihood ratio is unbounded. -/
noncomputable def mirrleesExample : Densities ℝ where
  m := volume.restrict (Set.Icc 0 1)
  f0 := fun _ => 1
  f1 := fun q => 2 * q
  f0_meas := by fun_prop
  f1_meas := by fun_prop
  f0_nonneg := Filter.Eventually.of_forall fun _ => zero_le_one
  f1_pos := by
    have h1 : ∀ᵐ q ∂volume.restrict (Set.Icc (0 : ℝ) 1), q ∈ Set.Icc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Icc
    have h2 : ∀ᵐ q ∂volume.restrict (Set.Icc (0 : ℝ) 1), q ≠ 0 :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (by simp : volume {(0 : ℝ)} = 0))
    filter_upwards [h1, h2] with q j1 j2
    have := lt_of_le_of_ne j1.1 (Ne.symm j2)
    positivity
  f0_mass := by simp
  f1_mass := by
    rw [integral_unit (G := fun q => q ^ 2) (by fun_prop) fun q => ?_]
    · norm_num
    · simpa using hasDerivAt_pow 2 q

/-- **Page 192** (Mirrlees): the problem of the principal may have no solution in the class of all
contracts, here in the model of Appendix 4.2 with logarithmic utility. For every `ε > 0` a contract
that punishes very low outputs costs less than the first-best cost plus `ε`; the first-best cost
itself is not attained. -/
theorem claim_5_no_optimum {psi : ℝ} (hpsi : 0 < psi) :
    (∀ ε > 0, ∃ v, mirrleesExample.LevelFeasible logUtility 0 psi v ∧
      ∫ q, logUtility.h (v q) * mirrleesExample.f1 q ∂mirrleesExample.m < logUtility.h psi + ε) ∧
    (∀ v, mirrleesExample.LevelFeasible logUtility 0 psi v →
      logUtility.h psi < ∫ q, logUtility.h (v q) * mirrleesExample.f1 q ∂mirrleesExample.m) ∧
    ¬ ∃ v, mirrleesExample.IsLevelMin logUtility 0 psi v := by
  have hlow : ∀ v, mirrleesExample.LevelFeasible logUtility 0 psi v →
      logUtility.h psi < ∫ q, logUtility.h (v q) * mirrleesExample.f1 q ∂mirrleesExample.m := by
    intro v hv
    obtain ⟨-, -, -, i1, ih, -, hpc⟩ := id hv
    -- the gap between `h` and its tangent at `ψ`
    set g : ℝ → ℝ := fun q => (Real.exp (v q) - Real.exp psi * (1 + (v q - psi))) *
      mirrleesExample.f1 q with hg
    have e1 : g = fun q => logUtility.h (v q) * mirrleesExample.f1 q -
        (Real.exp psi * (v q * mirrleesExample.f1 q) +
          (Real.exp psi * (1 - psi) - 1) * mirrleesExample.f1 q) := by
      funext q; simp only [hg, logUtility]; ring
    have i2 : Integrable (fun q => Real.exp psi * (v q * mirrleesExample.f1 q) +
        (Real.exp psi * (1 - psi) - 1) * mirrleesExample.f1 q) mirrleesExample.m :=
      (i1.const_mul _).add (mirrleesExample.f1_int.const_mul _)
    have hpt : ∀ x : ℝ, x ≠ psi → 0 < Real.exp x - Real.exp psi * (1 + (x - psi)) := fun x hx => by
      have h1 := Real.add_one_lt_exp (sub_ne_zero.2 hx)
      have h2 : Real.exp x = Real.exp psi * Real.exp (x - psi) := by rw [← Real.exp_add]; ring_nf
      have h3 := mul_lt_mul_of_pos_left h1 (Real.exp_pos psi)
      linarith
    have hpos : 0 < ∫ q, g q ∂mirrleesExample.m := by
      refine Densities.integral_pos_of_nonneg_ne ?_ (by rw [e1]; exact ih.sub i2) fun h => ?_
      · filter_upwards [mirrleesExample.f1_pos] with q hq
        by_cases h : v q = psi
        · simp only [hg, h]; simp
        · exact mul_nonneg (hpt _ h).le hq.le
      · refine Densities.LevelFeasible.not_ae_const hpsi hv psi ?_
        filter_upwards [h, mirrleesExample.f1_pos] with q j1 j2
        by_contra hne
        exact (mul_pos (hpt _ hne) j2).ne' j1
    rw [e1, integral_sub ih i2, integral_add (i1.const_mul _) (mirrleesExample.f1_int.const_mul _),
      integral_const_mul, integral_const_mul, mirrleesExample.f1_mass] at hpos
    have h4 := mul_le_mul_of_nonneg_left hpc (Real.exp_pos psi).le
    have h5 : logUtility.h psi = Real.exp psi - 1 := rfl
    rw [h5]; linarith
  have hup : ∀ ε > 0, ∃ v, mirrleesExample.LevelFeasible logUtility 0 psi v ∧
      ∫ q, logUtility.h (v q) * mirrleesExample.f1 q ∂mirrleesExample.m <
        logUtility.h psi + ε := by
    intro ε hε
    -- a small punishment region `[0, d]`
    have hcont : Filter.Tendsto (fun d : ℝ => Real.exp (psi + psi * d / (1 - d))) (nhds 0)
        (nhds (Real.exp (psi + psi * 0 / (1 - 0)))) := by
      refine ContinuousAt.tendsto (Real.continuous_exp.continuousAt.comp ?_)
      refine continuousAt_const.add (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
    simp only [mul_zero, zero_div, add_zero] at hcont
    have h1 := hcont.eventually (gt_mem_nhds (by linarith : Real.exp psi < Real.exp psi + ε))
    have h2 : ∀ᶠ d in nhdsWithin (0 : ℝ) (Set.Ioi 0), d ∈ Set.Ioo (0 : ℝ) 1 :=
      Ioo_mem_nhdsGT one_pos
    obtain ⟨d, hd, hdε⟩ := (h2.and (h1.filter_mono nhdsWithin_le_nhds)).exists
    have hd1 : 0 < 1 - d := by linarith [hd.2]
    have hd0 := hd.1
    set K := psi / (d * (1 - d)) with hK
    have hK0 : 0 < K := by positivity
    set a := psi + psi * d / (1 - d) with ha
    set v : ℝ → ℝ := fun q => a - K * (Set.Icc 0 d).indicator (fun _ => (1 : ℝ)) q with hv
    have hvm : Measurable v :=
      measurable_const.sub ((measurable_const.indicator measurableSet_Icc).const_mul K)
    have hle : ∀ q, v q ≤ a := fun q => by
      have : 0 ≤ (Set.Icc 0 d).indicator (fun _ => (1 : ℝ)) q :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) _
      have := mul_nonneg hK0.le this
      simp only [hv]; linarith
    have hge : ∀ q, a - K ≤ v q := fun q => by
      have : (Set.Icc 0 d).indicator (fun _ => (1 : ℝ)) q ≤ 1 :=
        Set.indicator_le_self' (fun _ _ => zero_le_one) _
      have := mul_le_mul_of_nonneg_left this hK0.le
      simp only [hv]; linarith
    have hb : ∀ q, |v q| ≤ |a - K| + |a| := fun q => by
      rw [abs_le]
      constructor
      · linarith [hge q, neg_abs_le (a - K), abs_nonneg a]
      · linarith [hle q, le_abs_self a, abs_nonneg (a - K)]
    have hbh : ∀ q, |logUtility.h (v q)| ≤ Real.exp a + 1 := fun q => by
      change |Real.exp (v q) - 1| ≤ _
      have h3 := Real.exp_le_exp.2 (hle q)
      have h4 := Real.exp_pos (v q)
      rw [abs_le]; constructor <;> linarith
    have hhm : Measurable fun q => logUtility.h (v q) := (Real.measurable_exp.comp hvm).sub_const 1
    have i0 := Densities.bounded_mul_int hvm hb mirrleesExample.f0_int
    have i1 := Densities.bounded_mul_int hvm hb mirrleesExample.f1_int
    have ih := Densities.bounded_mul_int hhm hbh mirrleesExample.f1_int
    have hind : ∀ f : ℝ → ℝ, Integrable f mirrleesExample.m →
        ∫ q, v q * f q ∂mirrleesExample.m = a * ∫ q, f q ∂mirrleesExample.m -
          K * ∫ q in Set.Icc 0 d, f q := by
      intro f hf
      have e1 : (fun q => v q * f q) = fun q => a * f q - K * (Set.Icc 0 d).indicator f q := by
        funext q
        by_cases h : q ∈ Set.Icc 0 d <;> simp [hv, h]; ring
      have e2 : ∫ q, (Set.Icc 0 d).indicator f q ∂mirrleesExample.m = ∫ q in Set.Icc 0 d, f q := by
        change ∫ q in Set.Icc 0 1, (Set.Icc 0 d).indicator f q = _
        rw [setIntegral_indicator measurableSet_Icc,
          Set.inter_eq_self_of_subset_right (Set.Icc_subset_Icc_right hd.2.le)]
      rw [e1, integral_sub (hf.const_mul a) ((hf.indicator measurableSet_Icc).const_mul K),
        integral_const_mul, integral_const_mul, e2]
    have p0 : ∫ q in Set.Icc 0 d, mirrleesExample.f0 q = d := by
      change ∫ q in Set.Icc 0 d, (1 : ℝ) = d
      simp [hd0.le]
    have p1 : ∫ q in Set.Icc 0 d, mirrleesExample.f1 q = d ^ 2 := by
      change ∫ q in Set.Icc 0 d, 2 * q = d ^ 2
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hd0.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun q => q ^ 2)
          (fun q _ => by simpa using hasDerivAt_pow 2 q)
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
      ring
    have m0 := hind _ mirrleesExample.f0_int
    have m1 := hind _ mirrleesExample.f1_int
    rw [mirrleesExample.f0_mass, p0] at m0
    rw [mirrleesExample.f1_mass, p1] at m1
    have k1 : a * 1 - K * d ^ 2 = psi := by
      rw [ha, hK]; field_simp; ring
    have k2 : K * d - K * d ^ 2 = psi := by rw [hK]; field_simp
    refine ⟨v, ⟨hvm, Filter.Eventually.of_forall fun _ => Set.mem_univ _, i0, i1, ih, ?_, ?_⟩, ?_⟩
    · rw [m0, m1]; linarith
    · rw [m1, k1, sub_self]
    · have h3 : ∫ q, logUtility.h (v q) * mirrleesExample.f1 q ∂mirrleesExample.m ≤
          ∫ q, logUtility.h a * mirrleesExample.f1 q ∂mirrleesExample.m := by
        refine integral_mono_ae ih (mirrleesExample.f1_int.const_mul _) ?_
        filter_upwards [mirrleesExample.f1_pos] with q hq
        refine mul_le_mul_of_nonneg_right ?_ hq.le
        change Real.exp (v q) - 1 ≤ Real.exp a - 1
        linarith [Real.exp_le_exp.2 (hle q)]
      rw [integral_const_mul, mirrleesExample.f1_mass, mul_one] at h3
      refine lt_of_le_of_lt h3 ?_
      change Real.exp a - 1 < Real.exp psi - 1 + ε
      linarith
  refine ⟨hup, hlow, ?_⟩
  rintro ⟨v, hv, hopt⟩
  obtain ⟨w, hw, hlt⟩ := hup _ (sub_pos.2 (hlow v hv))
  have := hopt w hw
  linarith

/-! ### Remark 2: output equal to effort plus noise -/

/-- **Remark 2** (Laffont-Martimort, p. 195). If output is `e + ε` and `ε` has the distribution
function `G` with density `g`, then `F(q|e) = G(q - e)`, and convexity in effort on `[0, ē]` at
every output makes the density `g` nondecreasing. -/
theorem claim_5_noise_ccdf {G g : ℝ → ℝ} (hG : ∀ x, HasDerivAt G (g x) x) {top : ℝ}
    (htop : 0 < top) (hF : ∀ q, ConvexOn ℝ (Set.Icc 0 top) fun e => G (q - e)) : Monotone g := by
  -- on every interval shorter than `ē`
  have hstep : ∀ x y : ℝ, x ≤ y → y - x < top / 2 → g x ≤ g y := by
    intro x y hxy hlt
    have hd : ∀ e, HasDerivAt (fun e => G (y + top / 4 - e)) (-g (y + top / 4 - e)) e := fun e => by
      have h1 : HasDerivAt (fun e : ℝ => y + top / 4 - e) (-1) e := by
        simpa using (hasDerivAt_id' e).const_sub (y + top / 4)
      exact ((hG (y + top / 4 - e)).comp e h1).congr_deriv (by ring)
    have hmono := (hF (y + top / 4)).monotoneOn_deriv fun e _ => (hd e).differentiableAt
    have h2 := hmono (a := top / 4) (b := y + top / 4 - x) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)
    rw [(hd _).deriv, (hd _).deriv] at h2
    have e1 : y + top / 4 - top / 4 = y := by ring
    have e2 : y + top / 4 - (y + top / 4 - x) = x := by ring
    rw [e1, e2] at h2; linarith
  intro x y hxy
  obtain ⟨n, hn⟩ := exists_nat_gt ((y - x) / (top / 2))
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by have := sub_nonneg.2 hxy; positivity) hn
  rw [div_lt_iff₀ (by linarith)] at hn
  have hd0 : 0 ≤ (y - x) / n := div_nonneg (sub_nonneg.2 hxy) hn0.le
  have hdlt : (y - x) / n < top / 2 := by rw [div_lt_iff₀ hn0]; linarith
  have hk : ∀ k : ℕ, g x ≤ g (x + k * ((y - x) / n)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans (hstep _ _ ?_ ?_) <;> push_cast <;> linarith
  have := hk n
  rwa [mul_div_cancel₀ _ hn0.ne', add_sub_cancel] at this

/-- **Remark 2, continued.** No noise distribution on the whole line satisfies CCDF: if `G` is
nondecreasing, bounded above and not constant, `F(q|e) = G(q - e)` is not convex in effort on
`[0, ē]` at every output. The assumption that the remark calls stringent cannot be met. -/
theorem claim_5_noise_impossible {G : ℝ → ℝ} (hG : Monotone G) {B : ℝ} (hB : ∀ x, G x ≤ B)
    (hne : ∃ x y, G x ≠ G y) {top : ℝ} (htop : 0 < top) :
    ¬ ∀ q, ConvexOn ℝ (Set.Icc 0 top) fun e => G (q - e) := by
  intro hF
  set d := top / 2 with hd
  have hd0 : 0 < d := half_pos htop
  have hinc : ∀ q, G q - G (q - d) ≤ G (q + d) - G q := by
    intro q
    have h := (hF (q + d)).2 (x := 0) (y := top) ⟨le_rfl, htop.le⟩ ⟨htop.le, le_rfl⟩
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    have e1 : q + d - (1 / 2 * 0 + 1 / 2 * top) = q := by rw [hd]; ring
    have e2 : q + d - 0 = q + d := by ring
    have e3 : q + d - top = q - d := by rw [hd]; ring
    rw [e1, e2, e3] at h; linarith
  -- some increment is positive
  obtain ⟨q, hq⟩ : ∃ q, G (q - d) < G q := by
    by_contra hcon
    push Not at hcon
    have hper : ∀ (n : ℕ) q, G q ≤ G (q - n * d) := by
      intro n
      induction n with
      | zero => intro q; simp
      | succ n ih =>
        intro q
        refine (ih q).trans ((hcon _).trans (le_of_eq (congrArg G ?_)))
        push_cast; ring
    obtain ⟨x, y, hxy⟩ := hne
    have hall : ∀ x y, G y ≤ G x := fun x y => by
      obtain ⟨n, hn⟩ := exists_nat_ge ((y - x) / d)
      rw [div_le_iff₀ hd0] at hn
      exact (hper n y).trans (hG (by linarith))
    exact hxy (le_antisymm (hall _ _) (hall _ _))
  have hgrow : ∀ n : ℕ, G q - G (q - d) ≤ G (q + (n + 1 : ℕ) * d) - G (q + n * d) ∧
      G q + n * (G q - G (q - d)) ≤ G (q + n * d) := by
    intro n
    induction n with
    | zero => refine ⟨?_, by simp⟩; simpa using hinc q
    | succ n ih =>
      have h1 := hinc (q + (n + 1 : ℕ) * d)
      have e1 : q + (n + 1 : ℕ) * d - d = q + n * d := by push_cast; ring
      have e2 : q + (n + 1 : ℕ) * d + d = q + (n + 1 + 1 : ℕ) * d := by push_cast; ring
      rw [e1, e2] at h1
      refine ⟨ih.1.trans h1, ?_⟩
      have := ih.2
      have := ih.1
      push_cast at *; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((B - G q) / (G q - G (q - d)))
  rw [div_lt_iff₀ (sub_pos.2 hq)] at hn
  linarith [(hgrow n).2, hB (q + n * d)]

end Incentives.MoralHazardConstraints
