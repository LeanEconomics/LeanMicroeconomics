/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Exercise 1.7: learning by doing in continuous time

Tirole, Exercise 1.7, p. 72, and the Answers, p. 89.

The unit cost is `c(ω(t))`, decreasing in experience `ω`, with `dω/dt = q(t)`. Write
`U(s) = c(ω(s))` for the unit cost along the path, so `U'(s) = c'(ω(s))q(s) ≤ 0`, and
`A(t) = ∫_t^∞ U(s) r e^{−r(s−t)} ds`, the average discounted future unit cost.

* `exercise_1_7_i`: the optimality condition of the Answers,
  `MR(q(t)) = c(ω(t)) + ∫_t^∞ c'(ω(s))q(s)e^{−r(s−t)} ds`, is the condition `MR(q(t)) = A(t)`
  ("integrate by parts, remembering that `dω/ds = q(s)`"): `learning_ibp` proves
  `U(t) + ∫_t^∞ U'(s)e^{−r(s−t)} ds = A(t)`.
* `exercise_1_7_ii`: `dA/dt = r[A(t) − c(ω(t))] < 0`, so with `R'' < 0` output increases over
  time.

The derivation of the marginal condition from the optimality of the path itself (Tirole refers
to Pontryagin's theory of optimal control) is in `TIOMonopoly.LearningVariational`, by a direct
first-variation argument.
-/

namespace TIO.Monopoly

open Set Filter Topology MeasureTheory

/-- The average discounted future unit cost `A(t) = ∫_t^∞ U(s) r e^{−r(s−t)} ds` (Tirole,
Exercise 1.7 (i), p. 72). -/
noncomputable def futureCost (r : ℝ) (U : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioi t, U s * r * Real.exp (-(r * (s - t)))

variable {r : ℝ} {U U' : ℝ → ℝ}

theorem learning_U_bounds (hU : ∀ s, HasDerivAt U (U' s) s) (hneg : ∀ s, U' s ≤ 0)
    (hlow : ∀ s, 0 ≤ U s) {a s : ℝ} (has : a ≤ s) : 0 ≤ U s ∧ U s ≤ U a :=
  ⟨hlow s, antitone_of_hasDerivAt_nonpos hU (fun x => hneg x) has⟩

theorem integrableOn_discount (hr : 0 < r) (a t : ℝ) :
    IntegrableOn (fun s => Real.exp (-(r * (s - t)))) (Ioi a) := by
  have h := (exp_neg_integrableOn_Ioi a hr).const_mul (Real.exp (r * t))
  refine IntegrableOn.congr_fun h (fun s _ => ?_) measurableSet_Ioi
  rw [← Real.exp_add]; congr 1; ring

theorem integrableOn_U_discount (hr : 0 < r) (hU : ∀ s, HasDerivAt U (U' s) s)
    (hneg : ∀ s, U' s ≤ 0) (hlow : ∀ s, 0 ≤ U s) (a t : ℝ) :
    IntegrableOn (fun s => U s * Real.exp (-(r * (s - t)))) (Ioi a) := by
  have hcont : Continuous U := continuous_iff_continuousAt.2 (fun s => (hU s).continuousAt)
  refine (integrableOn_discount hr a t).bdd_mul hcont.aestronglyMeasurable (c := U a) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (fun s hs => ?_))
  obtain ⟨h0, h1⟩ := learning_U_bounds hU hneg hlow (le_of_lt hs)
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h1

/-- Integration by parts (Tirole, Answers to Exercise 1.7, p. 89): for a unit-cost path
`U = c ∘ ω` with `U' ≤ 0` and `U ≥ 0`,
`U(t) + ∫_t^∞ U'(s)e^{−r(s−t)} ds = ∫_t^∞ U(s) r e^{−r(s−t)} ds = A(t)`. -/
theorem learning_ibp (hr : 0 < r) (hU : ∀ s, HasDerivAt U (U' s) s) (hneg : ∀ s, U' s ≤ 0)
    (hlow : ∀ s, 0 ≤ U s) (t : ℝ) :
    U t + ∫ s in Ioi t, U' s * Real.exp (-(r * (s - t))) = futureCost r U t := by
  have hcont : Continuous U := continuous_iff_continuousAt.2 (fun s => (hU s).continuousAt)
  have hanti : Antitone U := antitone_of_hasDerivAt_nonpos hU (fun x => hneg x)
  have hbdd : BddBelow (range U) := ⟨0, by rintro _ ⟨s, rfl⟩; exact hlow s⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  set v : ℝ → ℝ := fun s => Real.exp (-(r * (s - t))) with hvdef
  have hv : ∀ x, HasDerivAt v (-r * v x) x := by
    intro x
    have h1 : HasDerivAt (fun s => -(r * (s - t))) (-r) x := by
      exact ((((hasDerivAt_id' x).sub_const t).const_mul r).neg).congr_deriv (by ring)
    refine h1.exp.congr_deriv ?_
    simp only [hvdef]
    ring
  have hU'int : IntegrableOn U' (Ioi t) :=
    integrableOn_Ioi_deriv_of_nonpos' (fun x _ => hU x) (fun x _ => hneg x) hlim
  have hvb : ∀ᵐ x ∂(volume.restrict (Ioi t)), ‖v x‖ ≤ 1 := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (fun s hs => ?_))
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have : 0 < s - t := sub_pos.2 hs
    nlinarith
  have hvmeas : AEStronglyMeasurable v (volume.restrict (Ioi t)) :=
    (Real.continuous_exp.comp ((continuous_const.mul
      (continuous_id.sub continuous_const)).neg)).aestronglyMeasurable
  have hu'v : IntegrableOn (U' * v) (Ioi t) := hU'int.mul_bdd hvmeas hvb
  have huv : IntegrableOn (fun s => U s * v s) (Ioi t) :=
    integrableOn_U_discount hr hU hneg hlow t t
  have huv' : IntegrableOn (U * fun x => -r * v x) (Ioi t) := by
    have := huv.const_mul (-r)
    refine IntegrableOn.congr_fun this (fun s _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply]
    ring
  have hzero : Tendsto (U * v) (𝓝[>] t) (𝓝 (U t * 1)) := by
    have hc : ContinuousAt (U * v) t := (hcont.continuousAt).mul (hv t).continuousAt
    have hvt : v t = 1 := by simp [hvdef]
    have := hc.tendsto
    rw [Pi.mul_apply, hvt] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hinf : Tendsto (U * v) atTop (𝓝 0) := by
    have hv0 : Tendsto v atTop (𝓝 0) := by
      apply Real.tendsto_exp_atBot.comp
      apply tendsto_neg_atTop_atBot.comp
      exact (tendsto_atTop_add_const_right _ (-t) tendsto_id).const_mul_atTop hr |>.congr
        (fun s => by simp only [id]; ring)
    have := hlim.mul hv0
    rw [mul_zero] at this
    exact this
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul (fun x _ => hU x) (fun x _ => hv x) huv'
    hu'v hzero hinf
  have hleft : ∫ x in Ioi t, U x * (-r * v x) = -futureCost r U t := by
    unfold futureCost
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
    simp only [hvdef]
    ring
  rw [hleft] at hibp
  linarith

/-- **Exercise 1.7 (i)** (Tirole, p. 72; Answers, p. 89). Along an experience path `ω` with
`ω' = q ≥ 0`, unit cost `c` with `c' < 0` and `c > 0`, marginal revenue equals current cost minus
discounted future cost savings,
`MR(q(t)) = c(ω(t)) + ∫_t^∞ c'(ω(s))q(s)e^{−r(s−t)} ds`, iff it equals the average discounted
future unit cost `A(t) = ∫_t^∞ c(ω(s)) r e^{−r(s−t)} ds`. -/
theorem exercise_1_7_i {c c' ω q : ℝ → ℝ} {MR : ℝ} (hr : 0 < r) (t : ℝ)
    (hω : ∀ s, HasDerivAt ω (q s) s) (hc : ∀ x, HasDerivAt c (c' x) x) (hq : ∀ s, 0 ≤ q s)
    (hc' : ∀ x, c' x < 0) (hcpos : ∀ x, 0 < c x) :
    (MR = c (ω t) + ∫ s in Ioi t, c' (ω s) * q s * Real.exp (-(r * (s - t)))) ↔
      MR = futureCost r (fun s => c (ω s)) t := by
  have hU : ∀ s, HasDerivAt (fun s => c (ω s)) (c' (ω s) * q s) s :=
    fun s => (hc (ω s)).comp s (hω s)
  have h := learning_ibp hr hU (fun s => mul_nonpos_of_nonpos_of_nonneg (hc' _).le (hq s))
    (fun s => (hcpos _).le) t
  rw [← h]

/-- The average future cost along a path with positive output: `A(t) < c(ω(t))`,
`dA/dt = r[A(t) − c(ω(t))]`, and `A` is strictly decreasing (Tirole, Answers to Exercise 1.7,
p. 89). -/
theorem futureCost_strictAnti {c c' ω q : ℝ → ℝ} (hr : 0 < r)
    (hω : ∀ s, HasDerivAt ω (q s) s) (hc : ∀ x, HasDerivAt c (c' x) x) (hq : ∀ s, 0 < q s)
    (hc' : ∀ x, c' x < 0) (hcpos : ∀ x, 0 < c x) :
    (∀ t, futureCost r (fun s => c (ω s)) t < c (ω t)) ∧
      (∀ t, HasDerivAt (futureCost r (fun s => c (ω s)))
        (r * (futureCost r (fun s => c (ω s)) t - c (ω t))) t) ∧
      StrictAnti (futureCost r (fun s => c (ω s))) := by
  set U : ℝ → ℝ := fun s => c (ω s) with hUdef
  have hU : ∀ s, HasDerivAt U (c' (ω s) * q s) s := fun s => (hc (ω s)).comp s (hω s)
  have hneg : ∀ s, c' (ω s) * q s < 0 := fun s => mul_neg_of_neg_of_pos (hc' _) (hq s)
  have hlow : ∀ s, 0 ≤ U s := fun s => (hcpos _).le
  have hcont : Continuous U := continuous_iff_continuousAt.2 (fun s => (hU s).continuousAt)
  -- A(t) < U(t)
  have hlt : ∀ t, futureCost r U t < U t := by
    intro t
    have hibp := learning_ibp hr hU (fun s => (hneg s).le) hlow t
    set f : ℝ → ℝ := fun s => -(c' (ω s) * q s * Real.exp (-(r * (s - t)))) with hf
    have hanti : Antitone U := antitone_of_hasDerivAt_nonpos hU (fun x => (hneg x).le)
    have hbdd : BddBelow (range U) := ⟨0, by rintro _ ⟨s, rfl⟩; exact hlow s⟩
    have hU'int : IntegrableOn (fun s => c' (ω s) * q s) (Ioi t) :=
      integrableOn_Ioi_deriv_of_nonpos' (fun x _ => hU x) (fun x _ => (hneg x).le)
        (tendsto_atTop_ciInf hanti hbdd)
    have hvb : ∀ᵐ x ∂(volume.restrict (Ioi t)), ‖Real.exp (-(r * (x - t)))‖ ≤ 1 := by
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (fun s hs => ?_))
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have : 0 < s - t := sub_pos.2 hs
      nlinarith
    have hint : IntegrableOn (fun s => c' (ω s) * q s * Real.exp (-(r * (s - t)))) (Ioi t) :=
      hU'int.mul_bdd (Real.continuous_exp.comp ((continuous_const.mul
        (continuous_id.sub continuous_const)).neg)).aestronglyMeasurable hvb
    have hpos : 0 < ∫ s in Ioi t, f s := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · have : Function.support f ∩ Ioi t = Ioi t := by
          apply inter_eq_right.2
          intro s _
          rw [Function.mem_support, hf]
          exact (neg_pos.2 (mul_neg_of_neg_of_pos (hneg s) (Real.exp_pos _))).ne'
        rw [this, Real.volume_Ioi]
        simp
      · exact Eventually.of_forall (fun s => (neg_pos.2 (mul_neg_of_neg_of_pos (hneg s)
          (Real.exp_pos _))).le)
      · exact hint.neg
    have : ∫ s in Ioi t, f s = -∫ s in Ioi t, c' (ω s) * q s * Real.exp (-(r * (s - t))) :=
      integral_neg _
    linarith
  -- the derivative of A
  have hderiv : ∀ t, HasDerivAt (futureCost r U) (r * (futureCost r U t - U t)) t := by
    intro t
    set g : ℝ → ℝ := fun s => U s * Real.exp (-(r * s)) with hg
    have hgint : ∀ a, IntegrableOn g (Ioi a) := by
      intro a
      have := integrableOn_U_discount hr hU (fun s => (hneg s).le) hlow a 0
      refine IntegrableOn.congr_fun this (fun s _ => ?_) measurableSet_Ioi
      simp only [hg, sub_zero]
    set J : ℝ → ℝ := fun x => ∫ s in Ioi x, g s with hJ
    have hA : ∀ x, futureCost r U x = r * Real.exp (r * x) * J x := by
      intro x
      unfold futureCost
      rw [hJ, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
      simp only [hg]
      rw [show -(r * (s - x)) = r * x + -(r * s) by ring, Real.exp_add]
      ring
    have hgc : Continuous g := hcont.mul (Real.continuous_exp.comp (continuous_const.mul
      continuous_id).neg)
    have hJd : HasDerivAt J (-g t) t := by
      set a := t - 1
      have hloc : ∀ x, a < x → J x = J a - ∫ s in a..x, g s := by
        intro x hx
        have := intervalIntegral.integral_Ioi_sub_Ioi (hgint a) hx.le
        simp only [hJ]
        linarith
      have hFTC := intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable a t)
        hgc.aestronglyMeasurable.stronglyMeasurableAtFilter hgc.continuousAt
      have := (hFTC.const_sub (J a))
      refine this.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (show a < t by simp [a])] with x hx
      exact hloc x hx
    have hE : HasDerivAt (fun x => r * Real.exp (r * x)) (r * (r * Real.exp (r * t))) t := by
      have := ((hasDerivAt_id' t).const_mul r).exp.const_mul r
      refine this.congr_deriv ?_
      ring
    have h := (hE.mul hJd)
    have hfun : futureCost r U = fun x => r * Real.exp (r * x) * J x := funext hA
    rw [hfun]
    refine h.congr_deriv ?_
    have hee : Real.exp (r * t) * Real.exp (-(r * t)) = 1 := by rw [← Real.exp_add]; simp
    change _ = r * (r * Real.exp (r * t) * J t - U t)
    simp only [hg]
    linear_combination (-(r * U t)) * hee
  exact ⟨hlt, hderiv, strictAnti_of_hasDerivAt_neg hderiv
    (fun t => mul_neg_of_pos_of_neg hr (by linarith [hlt t]))⟩

/-- **Exercise 1.7 (ii)** (Tirole, p. 72; Answers, p. 89). If output is positive (`q > 0`, so
experience grows and the unit cost falls, `c' < 0`), then `A(t) < c(ω(t))` and
`dA/dt = r[A(t) − c(ω(t))] < 0`; so if marginal revenue `R'` is strictly decreasing on
`(0, ∞)` (`R'' < 0`) and `R'(q(t)) = A(t)` for all `t`, output strictly increases over time. -/
theorem exercise_1_7_ii {c c' ω q R' : ℝ → ℝ} (hr : 0 < r)
    (hω : ∀ s, HasDerivAt ω (q s) s) (hc : ∀ x, HasDerivAt c (c' x) x) (hq : ∀ s, 0 < q s)
    (hc' : ∀ x, c' x < 0) (hcpos : ∀ x, 0 < c x) (hR : StrictAntiOn R' (Ioi 0))
    (hMR : ∀ t, R' (q t) = futureCost r (fun s => c (ω s)) t) :
    (∀ t, futureCost r (fun s => c (ω s)) t < c (ω t)) ∧
      (∀ t, HasDerivAt (futureCost r (fun s => c (ω s)))
        (r * (futureCost r (fun s => c (ω s)) t - c (ω t))) t) ∧ StrictMono q := by
  obtain ⟨hlt, hderiv, hAanti⟩ := futureCost_strictAnti hr hω hc hq hc' hcpos
  refine ⟨hlt, hderiv, fun t₁ t₂ h => ?_⟩
  by_contra hle
  push Not at hle
  have h1 := hR.antitoneOn (mem_Ioi.2 (hq t₂)) (mem_Ioi.2 (hq t₁)) hle
  rw [hMR, hMR] at h1
  linarith [hAanti h]

/-- An instance of the hypotheses of `exercise_1_7_ii`: `r = 1`, unit cost `c(x) = 1 + e^{−x}`,
experience `ω(t) = eᵗ` with output `q(t) = eᵗ`, and the marginal revenue
`R'(y) = A(log y)` (strictly decreasing on `(0, ∞)` because `A` is). -/
theorem exercise_1_7_ii_instance :
    ∃ R' : ℝ → ℝ, StrictAntiOn R' (Ioi 0) ∧
      ∀ t, R' (Real.exp t) = futureCost 1 (fun s => 1 + Real.exp (-Real.exp s)) t := by
  have hc : ∀ x, HasDerivAt (fun x => 1 + Real.exp (-x)) (-Real.exp (-x)) x := by
    intro x
    have := ((hasDerivAt_neg' x).exp).const_add 1
    exact this.congr_deriv (by ring)
  obtain ⟨_, _, hA⟩ := futureCost_strictAnti (c := fun x => 1 + Real.exp (-x))
    (c' := fun x => -Real.exp (-x)) (ω := Real.exp) (q := Real.exp) one_pos
    Real.hasDerivAt_exp hc Real.exp_pos (fun x => neg_neg_of_pos (Real.exp_pos _))
    (fun x => by positivity)
  refine ⟨fun y => futureCost 1 (fun s => 1 + Real.exp (-Real.exp s)) (Real.log y), ?_, ?_⟩
  · intro y₁ h₁ y₂ h₂ h
    exact hA (Real.log_lt_log h₁ h)
  · intro t
    simp only [Real.log_exp]

end TIO.Monopoly
