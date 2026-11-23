/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOMonopoly.Pricing
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exercises 1.1-1.4 (single-product monopoly)

Tirole, §1.1.1, pp. 67-69, with the Answers and Hints, pp. 88-89.

* Exercise 1.1, constant elasticity `D(p) = p^{-ε}`, `ε > 1`, constant marginal cost `c`:
  `exercise_1_1_i` (`Wᶜ = c^{1-ε}/(ε − 1)`, attained by marginal-cost pricing),
  `exercise_1_1_ii` (the monopoly price `cε/(ε − 1)` and the welfare loss
  `WL = Wᶜ[1 − K(ε)] > 0`), `exercise_1_1_iii_ratio` (`WL/Wᶜ` strictly increasing),
  `exercise_1_1_iii_profit` (`Πᵐ/Wᶜ = ((ε − 1)/ε)^ε` strictly increasing),
  `exercise_1_1_iii_nonmonotone` (with `c = 3/5`, `WL` is neither increasing nor decreasing in
  `ε`; correction 2).
* Exercise 1.2, identical unit demands: `exercise_1_2`.
* Exercise 1.3 (i), the pass-through `dpᵐ/dc̃` for three inverse demands: `exercise_1_3_i_a`
  (`1/(1 − 1/ε)`), `exercise_1_3_i_b` (`1/(1 + δ)`), `exercise_1_3_i_c` (`1`).
* Exercise 1.4, quasi-concavity of the profit for constant elasticity `ε > 1` and convex cost:
  `exercise_1_4`; with `ε < 1` no monopoly price exists: `answer_1_4`.
-/

namespace TIO.Monopoly

open Set Real

/-! ### Two inequalities for real powers -/

/-- Tangent-line inequality for a negative exponent: `1 + a(t − 1) ≤ t^a` for `a < 0`, `t > 0`
(weighted AM-GM). -/
theorem one_add_mul_sub_le_rpow_of_neg {a t : ℝ} (ha : a < 0) (ht : 0 < t) :
    1 + a * (t - 1) ≤ t ^ a := by
  have h1a : 0 < 1 - a := by linarith
  have hw₁ : 0 ≤ -a / (1 - a) := div_nonneg (by linarith) h1a.le
  have hw₂ : 0 ≤ 1 / (1 - a) := div_nonneg zero_le_one h1a.le
  have hw : -a / (1 - a) + 1 / (1 - a) = 1 := by field_simp; ring
  have hta : 0 ≤ t ^ a := (rpow_pos_of_pos ht a).le
  have h := geom_mean_le_arith_mean2_weighted hw₁ hw₂ ht.le hta hw
  have hprod : t ^ (-a / (1 - a)) * (t ^ a) ^ (1 / (1 - a)) = 1 := by
    rw [← rpow_mul ht.le, ← rpow_add ht]
    have : -a / (1 - a) + a * (1 / (1 - a)) = 0 := by field_simp; ring
    rw [this, rpow_zero]
  rw [hprod] at h
  have h2 : 1 - a ≤ -a * t + t ^ a := by
    have := mul_le_mul_of_nonneg_left h h1a.le
    have e : (1 - a) * (-a / (1 - a) * t + 1 / (1 - a) * t ^ a) = -a * t + t ^ a := by
      field_simp
    linarith
  linarith

/-! ### Exercise 1.1 -/

/-- Consumer surplus at price `p` for the demand `p^{-ε}`: `∫_p^∞ x^{-ε} dx`. -/
noncomputable def ceCS (ε p : ℝ) : ℝ := ∫ x in Ioi p, x ^ (-ε)

/-- Total welfare at price `p` with constant marginal cost `c`: consumer surplus plus profit
(Tirole, Answers, p. 88). -/
noncomputable def ceWelfare (ε c p : ℝ) : ℝ := ceCS ε p + (p - c) * p ^ (-ε)

/-- The monopoly price `c/(1 − 1/ε) = cε/(ε − 1)` (Tirole, Answers, p. 88). -/
noncomputable def cePm (ε c : ℝ) : ℝ := c * ε / (ε - 1)

/-- The factor `K(ε) = ((2ε − 1)/(ε − 1)) (ε/(ε − 1))^{-ε}` (Tirole, Answers, p. 88). -/
noncomputable def ceK (ε : ℝ) : ℝ := (2 * ε - 1) / (ε - 1) * (ε / (ε - 1)) ^ (-ε)

/-- The welfare loss `WL = Wᶜ − Wᵐ`. -/
noncomputable def ceWL (ε c : ℝ) : ℝ := ceWelfare ε c c - ceWelfare ε c (cePm ε c)

theorem ceCS_eq {ε p : ℝ} (hε : 1 < ε) (hp : 0 < p) : ceCS ε p = p ^ (1 - ε) / (ε - 1) := by
  unfold ceCS
  rw [integral_Ioi_rpow_of_lt (by linarith) hp]
  have : -ε + 1 = 1 - ε := by ring
  rw [this]
  have h1 : (1 - ε) ≠ 0 := by linarith
  have h2 : (ε - 1) ≠ 0 := by linarith
  field_simp
  ring

/-- **Exercise 1.1 (i)** (Tirole, p. 67; Answers, p. 88). Marginal-cost pricing maximises
total welfare, and `Wᶜ = c^{1-ε}/(ε − 1)` for `ε > 1`. -/
theorem exercise_1_1_i {ε c : ℝ} (hε : 1 < ε) (hc : 0 < c) :
    (∀ p, 0 < p → ceWelfare ε c p ≤ ceWelfare ε c c) ∧
      ceWelfare ε c c = c ^ (1 - ε) / (ε - 1) := by
  have hWc : ceWelfare ε c c = c ^ (1 - ε) / (ε - 1) := by
    unfold ceWelfare
    rw [ceCS_eq hε hc]
    ring
  refine ⟨fun p hp => ?_, hWc⟩
  rw [hWc]
  unfold ceWelfare
  rw [ceCS_eq hε hp]
  set t := c / p with ht
  have htpos : 0 < t := div_pos hc hp
  have hct : c = p * t := by rw [ht]; field_simp
  have hA : 0 < p ^ (1 - ε) := rpow_pos_of_pos hp _
  have hpe : p ^ (-ε) = p ^ (1 - ε) / p := by
    rw [show (1 - ε) = -ε + 1 by ring, rpow_add_one hp.ne']
    field_simp
  have hcA : c ^ (1 - ε) = p ^ (1 - ε) * t ^ (1 - ε) := by
    rw [hct, mul_rpow hp.le htpos.le]
  have key := one_add_mul_sub_le_rpow_of_neg (show 1 - ε < 0 by linarith) htpos
  rw [hpe, hcA]
  have hε1 : 0 < ε - 1 := by linarith
  rw [div_add' _ _ _ hε1.ne', div_le_div_iff_of_pos_right hε1]
  have e : p ^ (1 - ε) + (p - c) * (p ^ (1 - ε) / p) * (ε - 1) =
      p ^ (1 - ε) * (1 + (1 - ε) * (t - 1)) := by
    rw [hct]; field_simp; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left key hA.le

/-- The monopoly price `cε/(ε − 1)` maximises the profit `(p − c)p^{-ε}` (Tirole, Answers,
p. 88). -/
theorem cePm_isMonopolyPrice {ε c : ℝ} (hε : 1 < ε) (hc : 0 < c) :
    0 < cePm ε c ∧ ∀ p, 0 < p → (p - c) * p ^ (-ε) ≤ (cePm ε c - c) * cePm ε c ^ (-ε) := by
  have hε1 : 0 < ε - 1 := by linarith
  have hpm : 0 < cePm ε c := div_pos (mul_pos hc (by linarith)) hε1
  refine ⟨hpm, fun p hp => ?_⟩
  set pm := cePm ε c with hpmdef
  set t := p / pm with ht
  have htpos : 0 < t := div_pos hp hpm
  have hpt : p = pm * t := by rw [ht]; field_simp
  have hcpm : c = pm * (ε - 1) / ε := by
    rw [hpmdef]; unfold cePm; field_simp
  have bern := one_add_mul_self_le_rpow_one_add (show -1 ≤ t - 1 by linarith) hε.le
  rw [show 1 + (t - 1) = t by ring] at bern
  have hX : 0 < pm ^ (-ε) := rpow_pos_of_pos hpm _
  have hpe : p ^ (-ε) = pm ^ (-ε) * t ^ (-ε) := by rw [hpt, mul_rpow hpm.le htpos.le]
  have htt : t ^ ε * t ^ (-ε) = 1 := by
    rw [← rpow_add htpos]; simp
  have hT : 0 < t ^ (-ε) := rpow_pos_of_pos htpos _
  rw [hpe]
  have hlhs : (p - c) = pm / ε * (1 + ε * (t - 1)) := by
    rw [hpt, hcpm]; field_simp; ring
  have hrhs : (pm - c) = pm / ε := by rw [hcpm]; field_simp; ring
  rw [hlhs, hrhs]
  have hpe0 : 0 ≤ pm / ε := (div_pos hpm (by linarith)).le
  calc pm / ε * (1 + ε * (t - 1)) * (pm ^ (-ε) * t ^ (-ε))
      ≤ pm / ε * t ^ ε * (pm ^ (-ε) * t ^ (-ε)) := by
        apply mul_le_mul_of_nonneg_right _ (mul_pos hX hT).le
        exact mul_le_mul_of_nonneg_left bern hpe0
    _ = pm / ε * pm ^ (-ε) := by
        rw [show pm / ε * t ^ ε * (pm ^ (-ε) * t ^ (-ε)) =
          pm / ε * pm ^ (-ε) * (t ^ ε * t ^ (-ε)) by ring, htt, mul_one]

/-- `K(ε) < 1` for `ε > 1` (strict Bernoulli). -/
theorem ceK_lt_one {ε : ℝ} (hε : 1 < ε) : ceK ε < 1 := by
  have hε1 : 0 < ε - 1 := by linarith
  have hs : (0 : ℝ) < 1 / (ε - 1) := by positivity
  have bern := one_add_mul_self_lt_rpow_one_add (show -1 ≤ 1 / (ε - 1) by linarith) hs.ne' hε
  have hr : 1 + 1 / (ε - 1) = ε / (ε - 1) := by field_simp; ring
  rw [hr] at bern
  have hrpos : 0 < ε / (ε - 1) := div_pos (by linarith) hε1
  have hpow : 0 < (ε / (ε - 1)) ^ ε := rpow_pos_of_pos hrpos _
  unfold ceK
  rw [rpow_neg hrpos.le, ← div_eq_mul_inv, div_div, div_lt_one (mul_pos hε1 hpow)]
  have : 1 + ε * (1 / (ε - 1)) = (2 * ε - 1) / (ε - 1) := by field_simp; ring
  rw [this] at bern
  rw [div_lt_iff₀ hε1] at bern
  linarith

/-- **Exercise 1.1 (ii)** (Tirole, p. 67; Answers, p. 88). The welfare loss under monopoly is
`WL = (c^{1-ε}/(ε − 1)) [1 − ((2ε − 1)/(ε − 1)) (ε/(ε − 1))^{-ε}] > 0`. -/
theorem exercise_1_1_ii {ε c : ℝ} (hε : 1 < ε) (hc : 0 < c) :
    ceWL ε c = c ^ (1 - ε) / (ε - 1) * (1 - ceK ε) ∧ 0 < ceWL ε c := by
  have hε1 : 0 < ε - 1 := by linarith
  have hr : 0 < ε / (ε - 1) := div_pos (by linarith) hε1
  have hpm := (cePm_isMonopolyPrice hε hc).1
  have hWm : ceWelfare ε c (cePm ε c) = c ^ (1 - ε) / (ε - 1) * ceK ε := by
    unfold ceWelfare ceK
    rw [ceCS_eq hε hpm]
    have hpmr : cePm ε c = c * (ε / (ε - 1)) := by unfold cePm; ring
    rw [hpmr, mul_rpow hc.le hr.le, mul_rpow hc.le hr.le,
      show (1 - ε) = 1 + -ε by ring, rpow_add hc, rpow_add hr, rpow_one, rpow_one]
    field_simp
    ring
  have heq : ceWL ε c = c ^ (1 - ε) / (ε - 1) * (1 - ceK ε) := by
    unfold ceWL
    rw [hWm, (exercise_1_1_i hε hc).2]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have := ceK_lt_one hε
  have : 0 < c ^ (1 - ε) / (ε - 1) := div_pos (rpow_pos_of_pos hc _) hε1
  nlinarith

/-- The logarithm of `K`: `ln(2ε − 1) − ln(ε − 1) − ε(ln ε − ln(ε − 1))` (Tirole, p. 88). -/
noncomputable def ceLogK (ε : ℝ) : ℝ := log (2 * ε - 1) - log (ε - 1) - ε * (log ε - log (ε - 1))

theorem ceK_eq_exp {ε : ℝ} (hε : 1 < ε) : ceK ε = exp (ceLogK ε) := by
  have hε1 : 0 < ε - 1 := by linarith
  have hr : 0 < ε / (ε - 1) := div_pos (by linarith) hε1
  have e1 : (2 * ε - 1) / (ε - 1) = exp (log (2 * ε - 1) - log (ε - 1)) := by
    rw [← log_div (by linarith) hε1.ne', exp_log (div_pos (by linarith) hε1)]
  unfold ceK ceLogK
  rw [rpow_def_of_pos hr, e1, ← exp_add, log_div (by linarith) hε1.ne']
  ring_nf

/-- `ln(ε/(ε − 1)) > 2/(2ε − 1)` for `ε > 1`, from the series of `ln((1 + u)/(1 − u))`. -/
theorem log_ratio_gt {ε : ℝ} (hε : 1 < ε) : 2 / (2 * ε - 1) < log ε - log (ε - 1) := by
  have hε1 : 0 < ε - 1 := by linarith
  set u := 1 / (2 * ε - 1) with hu
  have hupos : 0 < u := by rw [hu]; apply div_pos one_pos; linarith
  have hu1 : u < 1 := by rw [hu, div_lt_one (by linarith)]; linarith
  have habs : |u| < 1 := by rw [abs_of_pos hupos]; exact hu1
  have hs := hasSum_log_sub_log_of_abs_lt_one habs
  have hle := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity) hs
  have h2e : (2 * ε - 1) ≠ 0 := by linarith
  have hlog : log (1 + u) - log (1 - u) = log ε - log (ε - 1) := by
    rw [← log_div (by linarith) (by linarith), ← log_div (by linarith) hε1.ne']
    congr 1
    have e1 : 1 + u = 2 * ε / (2 * ε - 1) := by rw [hu]; field_simp; ring
    have e2 : 1 - u = 2 * (ε - 1) / (2 * ε - 1) := by rw [hu]; field_simp; ring
    rw [e1, e2]
    field_simp
  rw [hlog] at hle
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hle
  have : 2 / (2 * ε - 1) = 2 * u := by rw [hu]; ring
  rw [this]
  have h3 : 0 < u ^ 3 := by positivity
  norm_num at hle
  nlinarith

/-- The derivative of `ln K`: `2/(2ε − 1) − (ln ε − ln(ε − 1))` (Tirole, p. 88). -/
theorem hasDerivAt_ceLogK {ε : ℝ} (hε : 1 < ε) :
    HasDerivAt ceLogK (2 / (2 * ε - 1) - (log ε - log (ε - 1))) ε := by
  have hε1 : (ε - 1) ≠ 0 := by linarith
  have h2 : (2 * ε - 1) ≠ 0 := by linarith
  have hε0 : ε ≠ 0 := by linarith
  have d1 : HasDerivAt (fun x => log (2 * x - 1)) (2 / (2 * ε - 1)) ε := by
    have := (((hasDerivAt_id ε).const_mul 2).sub_const 1).log h2
    simpa using this
  have d2 : HasDerivAt (fun x => log (x - 1)) (1 / (ε - 1)) ε := by
    have := ((hasDerivAt_id ε).sub_const 1).log hε1
    simpa using this
  have d3 : HasDerivAt (fun x => log x) (1 / ε) ε := by
    simpa using hasDerivAt_log hε0
  have h := (d1.sub d2).sub ((hasDerivAt_id ε).mul (d3.sub d2))
  unfold ceLogK
  refine h.congr_deriv ?_
  simp only [Pi.sub_apply, id]
  field_simp
  ring

/-- **Exercise 1.1 (iii)**, first part (Tirole, p. 67; Answers, p. 88). The relative
dead-weight loss `WL/Wᶜ = 1 − K(ε)` increases strictly with `ε` on `(1, ∞)`. -/
theorem exercise_1_1_iii_ratio {c : ℝ} (hc : 0 < c) :
    (∀ ε, 1 < ε → ceWL ε c / ceWelfare ε c c = 1 - ceK ε) ∧
      StrictMonoOn (fun ε => 1 - ceK ε) (Ioi 1) := by
  refine ⟨fun ε hε => ?_, ?_⟩
  · rw [(exercise_1_1_ii hε hc).1, (exercise_1_1_i hε hc).2]
    have : 0 < c ^ (1 - ε) / (ε - 1) := div_pos (rpow_pos_of_pos hc _) (by linarith)
    exact mul_div_cancel_left₀ _ this.ne'
  · have hanti : StrictAntiOn ceLogK (Ioi 1) := by
      apply strictAntiOn_of_deriv_neg (convex_Ioi 1)
      · intro x hx
        exact (hasDerivAt_ceLogK hx).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ioi] at hx
        rw [(hasDerivAt_ceLogK hx).deriv]
        linarith [log_ratio_gt hx]
    intro a ha b hb hab
    simp only
    rw [ceK_eq_exp (mem_Ioi.1 ha), ceK_eq_exp (mem_Ioi.1 hb)]
    have := hanti ha hb hab
    linarith [exp_lt_exp.2 this]

/-- The monopoly profit `Πᵐ = (pᵐ − c)(pᵐ)^{-ε}`. -/
noncomputable def ceProfit (ε c : ℝ) : ℝ := (cePm ε c - c) * cePm ε c ^ (-ε)

/-- **Exercise 1.1 (iii)**, last part (Tirole, p. 67; Answers, p. 88). The fraction of the
potential surplus captured by the monopolist is `Πᵐ/Wᶜ = ε^{-ε}/(ε − 1)^{-ε} = ((ε − 1)/ε)^ε`,
strictly increasing in `ε` on `(1, ∞)`. -/
theorem exercise_1_1_iii_profit {c : ℝ} (hc : 0 < c) :
    (∀ ε, 1 < ε → ceProfit ε c / ceWelfare ε c c = ε ^ (-ε) / (ε - 1) ^ (-ε) ∧
      ε ^ (-ε) / (ε - 1) ^ (-ε) = ((ε - 1) / ε) ^ ε) ∧
      StrictMonoOn (fun ε : ℝ => ((ε - 1) / ε) ^ ε) (Ioi 1) := by
  refine ⟨fun ε hε => ?_, ?_⟩
  · have hε1 : 0 < ε - 1 := by linarith
    have hε0 : 0 < ε := by linarith
    have hr : 0 < ε / (ε - 1) := div_pos hε0 hε1
    have h2 : ε ^ (-ε) / (ε - 1) ^ (-ε) = ((ε - 1) / ε) ^ ε := by
      rw [rpow_neg hε0.le, rpow_neg hε1.le, div_rpow hε1.le hε0.le]
      field_simp
    refine ⟨?_, h2⟩
    unfold ceProfit
    rw [(exercise_1_1_i hε hc).2, ← div_rpow hε0.le hε1.le]
    have hpmr : cePm ε c = c * (ε / (ε - 1)) := by unfold cePm; ring
    rw [hpmr, mul_rpow hc.le hr.le, show (1 - ε) = 1 + -ε by ring, rpow_add hc, rpow_one]
    have : 0 < c ^ (-ε) := rpow_pos_of_pos hc _
    have : 0 < (ε / (ε - 1)) ^ (-ε) := rpow_pos_of_pos hr _
    field_simp
    ring
  · have hf : ∀ x, 1 < x → ((x - 1) / x) ^ x = exp (x * (log (x - 1) - log x)) := by
      intro x hx
      rw [rpow_def_of_pos (div_pos (by linarith) (by linarith)),
        log_div (by linarith) (by linarith)]
      ring_nf
    have hd : ∀ x, 1 < x → HasDerivAt (fun y => y * (log (y - 1) - log y))
        ((log (x - 1) - log x) + 1 / (x - 1)) x := by
      intro x hx
      have hx1 : (x - 1) ≠ 0 := by linarith
      have hx0 : x ≠ 0 := by linarith
      have d2 : HasDerivAt (fun y => log (y - 1)) (1 / (x - 1)) x := by
        simpa using ((hasDerivAt_id x).sub_const 1).log hx1
      have d3 : HasDerivAt (fun y => log y) (1 / x) x := by simpa using hasDerivAt_log hx0
      have h := (hasDerivAt_id x).mul (d2.sub d3)
      refine h.congr_deriv ?_
      simp only [Pi.sub_apply, id]
      field_simp
      ring
    have hmono : StrictMonoOn (fun y => y * (log (y - 1) - log y)) (Ioi 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioi 1)
      · intro x hx
        exact (hd x hx).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ioi] at hx
        rw [(hd x hx).deriv]
        have hx1 : 0 < x - 1 := by linarith [mem_Ioi.1 hx]
        have hlt := log_lt_sub_one_of_pos (div_pos (by linarith) hx1)
          (show x / (x - 1) ≠ 1 by
            intro h; rw [div_eq_one_iff_eq hx1.ne'] at h; linarith)
        rw [log_div (by linarith) hx1.ne'] at hlt
        have : x / (x - 1) - 1 = 1 / (x - 1) := by field_simp; ring
        linarith
    intro a ha b hb hab
    simp only
    rw [hf a (mem_Ioi.1 ha), hf b (mem_Ioi.1 hb)]
    exact exp_lt_exp.2 (hmono ha hb hab)

theorem rpow_neg_nat {x : ℝ} (hx : 0 < x) (n : ℕ) : x ^ (-(n : ℝ)) = (x ^ n)⁻¹ := by
  rw [rpow_neg hx.le, rpow_natCast]

/-- **Exercise 1.1 (iii)**, middle part (Tirole, p. 67; Answers, p. 88: "WL is nonmonotonic
in ε"). The claim depends on `c`; with `c = 3/5`, `WL(2) = 5/12`, `WL(3) = 175/486` and
`WL(4) = 8375/20736`, so `WL` is neither increasing nor decreasing in `ε` (correction 2). -/
theorem exercise_1_1_iii_nonmonotone :
    ceWL 2 (3 / 5) = 5 / 12 ∧ ceWL 3 (3 / 5) = 175 / 486 ∧ ceWL 4 (3 / 5) = 8375 / 20736 ∧
      ¬ MonotoneOn (fun ε => ceWL ε (3 / 5)) (Ioi 1) ∧
      ¬ AntitoneOn (fun ε => ceWL ε (3 / 5)) (Ioi 1) := by
  have hc : (0 : ℝ) < 3 / 5 := by norm_num
  have e2 : ceWL 2 (3 / 5) = 5 / 12 := by
    rw [(exercise_1_1_ii (by norm_num) hc).1]
    unfold ceK
    rw [show (1 : ℝ) - 2 = -((1 : ℕ) : ℝ) by norm_num, show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      rpow_neg_nat hc, rpow_neg_nat (by norm_num)]
    norm_num
  have e3 : ceWL 3 (3 / 5) = 175 / 486 := by
    rw [(exercise_1_1_ii (by norm_num) hc).1]
    unfold ceK
    rw [show (1 : ℝ) - 3 = -((2 : ℕ) : ℝ) by norm_num, show -(3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      rpow_neg_nat hc, rpow_neg_nat (by norm_num)]
    norm_num
  have e4 : ceWL 4 (3 / 5) = 8375 / 20736 := by
    rw [(exercise_1_1_ii (by norm_num) hc).1]
    unfold ceK
    rw [show (1 : ℝ) - 4 = -((3 : ℕ) : ℝ) by norm_num, show -(4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num,
      rpow_neg_nat hc, rpow_neg_nat (by norm_num)]
    norm_num
  refine ⟨e2, e3, e4, fun h => ?_, fun h => ?_⟩
  · have := h (show (2 : ℝ) ∈ Ioi 1 by norm_num) (show (3 : ℝ) ∈ Ioi 1 by norm_num)
      (by norm_num)
    simp only [e2, e3] at this
    norm_num at this
  · have := h (show (3 : ℝ) ∈ Ioi 1 by norm_num) (show (4 : ℝ) ∈ Ioi 1 by norm_num)
      (by norm_num)
    simp only [e3, e4] at this
    norm_num at this

/-! ### Exercise 1.2 -/

/-- Unit demands: `N` identical consumers each buy one unit if the price is at most their
valuation `s̄` (Tirole, Exercise 1.2, p. 67). -/
noncomputable def unitDemand (N sbar p : ℝ) : ℝ := if p ≤ sbar then N else 0

/-- Total surplus at price `p` with unit cost `c`: each buyer contributes `s̄ − c`. -/
noncomputable def unitWelfare (N sbar c p : ℝ) : ℝ := if p ≤ sbar then N * (sbar - c) else 0

/-- **Exercise 1.2** (Tirole, p. 67; Answers, p. 88). With `N > 0` identical consumers of
valuation `s̄` and constant unit cost `c ≤ s̄`, the monopoly price is `s̄`; the quantity sold
is the number of consumers, the same as under marginal-cost pricing, so total surplus is
maximal and there is no welfare loss; monopoly pricing transfers `s̄ − c` per consumer from
the consumers to the firm. -/
theorem exercise_1_2 {N sbar c : ℝ} (hN : 0 < N) (hs : 0 < sbar) (hc : c ≤ sbar) :
    IsMonopolyPrice (unitDemand N sbar) (fun q => c * q) sbar ∧
      unitDemand N sbar sbar = unitDemand N sbar c ∧
      (∀ p, unitWelfare N sbar c p ≤ unitWelfare N sbar c sbar) ∧
      unitWelfare N sbar c sbar = unitWelfare N sbar c c ∧
      priceProfit (unitDemand N sbar) (fun q => c * q) sbar = N * (sbar - c) := by
  have hprof : priceProfit (unitDemand N sbar) (fun q => c * q) sbar = N * (sbar - c) := by
    unfold priceProfit unitDemand
    simp only [le_refl, ↓reduceIte]
    ring
  refine ⟨⟨hs, fun p _ => ?_⟩, ?_, fun p => ?_, ?_, hprof⟩
  · rw [hprof]
    unfold priceProfit unitDemand
    split_ifs with h
    · nlinarith
    · nlinarith
  · unfold unitDemand
    simp [hc]
  · unfold unitWelfare
    split_ifs <;> nlinarith
  · unfold unitWelfare
    simp [hc]

/-! ### Exercise 1.3 (i) -/

/-- The monopolist's profit in quantities with constant marginal cost `c̃`. -/
def quantityProfit (P : ℝ → ℝ) (ct q : ℝ) : ℝ := P q * q - ct * q

/-- **Exercise 1.3 (i)**, first demand (Tirole, p. 68; Answers, p. 88). For `p = q^{-1/ε}`
(`ε > 1`) and marginal cost `c̃ > 0`, the output `qᵐ = (c̃ε/(ε − 1))^{-ε}` maximises profit, the
monopoly price is `pᵐ(c̃) = c̃/(1 − 1/ε)`, and `dpᵐ/dc̃ = 1/(1 − 1/ε)`. -/
theorem exercise_1_3_i_a {ε ct : ℝ} (hε : 1 < ε) (hct : 0 < ct) :
    (∀ q, 0 < q → quantityProfit (fun x => x ^ (-1 / ε)) ct q ≤
      quantityProfit (fun x => x ^ (-1 / ε)) ct (cePm ε ct ^ (-ε))) ∧
      (cePm ε ct ^ (-ε)) ^ (-1 / ε) = ct / (1 - 1 / ε) ∧
      HasDerivAt (fun x => x / (1 - 1 / ε)) (1 / (1 - 1 / ε)) ct := by
  have hε0 : 0 < ε := by linarith
  obtain ⟨hpm, hmax⟩ := cePm_isMonopolyPrice hε hct
  have hinv : ∀ p : ℝ, 0 < p → (p ^ (-ε)) ^ (-1 / ε) = p := by
    intro p hp
    rw [← rpow_mul hp.le]
    have : -ε * (-1 / ε) = 1 := by field_simp
    rw [this, rpow_one]
  have hprof : ∀ p : ℝ, 0 < p → quantityProfit (fun x => x ^ (-1 / ε)) ct (p ^ (-ε)) =
      (p - ct) * p ^ (-ε) := by
    intro p hp
    unfold quantityProfit
    simp only
    rw [hinv p hp]
    ring
  refine ⟨fun q hq => ?_, ?_, ?_⟩
  · set p := q ^ (-1 / ε) with hp
    have hppos : 0 < p := rpow_pos_of_pos hq _
    have hq' : q = p ^ (-ε) := by
      rw [hp, ← rpow_mul hq.le]
      have : -1 / ε * -ε = 1 := by field_simp
      rw [this, rpow_one]
    rw [hq', hprof p hppos, hprof _ hpm]
    exact hmax p hppos
  · rw [hinv _ hpm]
    unfold cePm
    field_simp
  · simpa using (hasDerivAt_id ct).div_const (1 - 1 / ε)

/-- **Exercise 1.3 (i)**, second demand (Tirole, p. 68; Answers, p. 88). For `p = α − βq^δ`
(`β, δ > 0`, `α > c̃`), the output with `βqᵐ^δ = (α − c̃)/(1 + δ)` maximises profit, the price
is `pᵐ(c̃) = (αδ + c̃)/(1 + δ)`, and `dpᵐ/dc̃ = 1/(1 + δ)`. -/
theorem exercise_1_3_i_b {α β δ ct : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (hα : ct < α) :
    (∀ q, 0 < q → quantityProfit (fun x => α - β * x ^ δ) ct q ≤
      quantityProfit (fun x => α - β * x ^ δ) ct (((α - ct) / (β * (1 + δ))) ^ (1 / δ))) ∧
      α - β * (((α - ct) / (β * (1 + δ))) ^ (1 / δ)) ^ δ = (α * δ + ct) / (1 + δ) ∧
      HasDerivAt (fun x => (α * δ + x) / (1 + δ)) (1 / (1 + δ)) ct := by
  set A := (α - ct) / (β * (1 + δ)) with hA
  have hApos : 0 < A := div_pos (by linarith) (by positivity)
  set qm := A ^ (1 / δ) with hqm
  have hqmpos : 0 < qm := rpow_pos_of_pos hApos _
  have hqmδ : qm ^ δ = A := by
    rw [hqm, ← rpow_mul hApos.le]
    have : 1 / δ * δ = 1 := by field_simp
    rw [this, rpow_one]
  refine ⟨fun q hq => ?_, ?_, ?_⟩
  · unfold quantityProfit
    simp only
    set t := q / qm with ht
    have htpos : 0 < t := div_pos hq hqmpos
    have hqt : q = qm * t := by rw [ht]; field_simp
    have bern := one_add_mul_self_le_rpow_one_add (show -1 ≤ t - 1 by linarith)
      (show 1 ≤ 1 + δ by linarith)
    rw [show 1 + (t - 1) = t by ring] at bern
    have hq1 : q ^ δ * q = qm ^ δ * qm * t ^ (1 + δ) := by
      rw [hqt, mul_rpow hqmpos.le htpos.le, rpow_add htpos, rpow_one]
      ring
    have hqm1 : qm ^ δ * qm * β * (1 + δ) = (α - ct) * qm := by
      rw [hqmδ, hA]; field_simp
    have key : (α - β * q ^ δ) * q - ct * q ≤ (α - β * qm ^ δ) * qm - ct * qm := by
      have e1 : (α - β * q ^ δ) * q - ct * q = (α - ct) * q - β * (q ^ δ * q) := by ring
      rw [e1, hq1]
      have hX : 0 < qm ^ δ * qm := mul_pos (rpow_pos_of_pos hqmpos _) hqmpos
      have := mul_le_mul_of_nonneg_left bern (mul_pos hβ hX).le
      have e3 : (α - β * qm ^ δ) * qm - ct * qm = (α - ct) * qm - β * (qm ^ δ * qm) := by ring
      rw [e3]
      have hq2 : (α - ct) * q = (α - ct) * qm * t := by rw [hqt]; ring
      rw [hq2]
      nlinarith
    exact key
  · rw [hqmδ, hA]
    field_simp
    ring
  · simpa using ((hasDerivAt_id ct).const_add (α * δ)).div_const (1 + δ)

/-- **Exercise 1.3 (i)**, third demand (Tirole, p. 68; Answers, p. 88). For `p = a − b ln q`
(`b > 0`), the output `qᵐ = exp((a − c̃ − b)/b)` maximises profit, the price is
`pᵐ(c̃) = c̃ + b`, and `dpᵐ/dc̃ = 1`. -/
theorem exercise_1_3_i_c {a b ct : ℝ} (hb : 0 < b) :
    (∀ q, 0 < q → quantityProfit (fun x => a - b * log x) ct q ≤
      quantityProfit (fun x => a - b * log x) ct (exp ((a - ct - b) / b))) ∧
      a - b * log (exp ((a - ct - b) / b)) = ct + b ∧
      HasDerivAt (fun x => x + b) 1 ct := by
  set qm := exp ((a - ct - b) / b) with hqm
  have hqmpos : 0 < qm := exp_pos _
  have hlog : log qm = (a - ct - b) / b := by rw [hqm, log_exp]
  refine ⟨fun q hq => ?_, ?_, ?_⟩
  · unfold quantityProfit
    simp only
    have hl := one_sub_inv_le_log_of_pos (div_pos hq hqmpos)
    rw [log_div hq.ne' hqmpos.ne', inv_div] at hl
    have hmul := mul_le_mul_of_nonneg_left hl hq.le
    have e : q * (1 - qm / q) = q - qm := by field_simp
    rw [e] at hmul
    have hlb : b * log qm = a - ct - b := by rw [hlog]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left hmul hb.le]
  · rw [hlog]; field_simp; ring
  · simpa using (hasDerivAt_id ct).add_const b

/-! ### Exercise 1.4 -/

/-- **Exercise 1.4** (Tirole, p. 69; Answers, p. 89). With constant-elasticity demand
`D(p) = p^{-ε}`, `ε > 1`, and a cost function convex on `[0, ∞)`, the monopolist's profit
`p D(p) − C(D(p))` is quasi-concave in the price on `(0, ∞)`. (Proof: in the quantity
`q = p^{-ε}` the profit is `q^{1-1/ε} − C(q)`, concave; `p ↦ p^{-ε}` is monotone, so the
upper level sets in `p` are intervals.) -/
theorem exercise_1_4 {ε : ℝ} {C : ℝ → ℝ} (hε : 1 < ε) (hC : ConvexOn ℝ (Ici 0) C) :
    QuasiconcaveOn ℝ (Ioi 0) (priceProfit (fun p => p ^ (-ε)) C) := by
  have hε0 : 0 < ε := by linarith
  have hb0 : 0 ≤ 1 - 1 / ε := by
    rw [sub_nonneg, div_le_one hε0]; exact hε.le
  have hb1 : 1 - 1 / ε ≤ 1 := by
    have : 0 < 1 / ε := by positivity
    linarith
  set g : ℝ → ℝ := fun q => q ^ (1 - 1 / ε) - C q with hg
  have hgc : ConcaveOn ℝ (Ici 0) g := (concaveOn_rpow hb0 hb1).sub hC
  have hgq : QuasiconcaveOn ℝ (Ici 0) g := hgc.quasiconcaveOn
  have hcomp : ∀ p, 0 < p → priceProfit (fun p => p ^ (-ε)) C p = g (p ^ (-ε)) := by
    intro p hp
    unfold priceProfit
    simp only [hg]
    rw [← rpow_mul hp.le]
    have : -ε * (1 - 1 / ε) = -ε + 1 := by field_simp; ring
    rw [this, rpow_add_one hp.ne']
    ring
  intro r
  rw [convex_iff_ordConnected]
  refine ⟨fun x hx y hy z hz => ?_⟩
  have hx0 : 0 < x := hx.1
  have hz0 : 0 < z := lt_of_lt_of_le hx0 hz.1
  refine ⟨hz0, ?_⟩
  have hxr := hx.2
  have hyr := hy.2
  rw [hcomp x hx0] at hxr
  rw [hcomp y hy.1] at hyr
  rw [hcomp z hz0]
  have hset := hgq r
  rw [convex_iff_ordConnected] at hset
  have hmx : y ^ (-ε) ≤ z ^ (-ε) := rpow_le_rpow_of_nonpos hz0 hz.2 (by linarith)
  have hmz : z ^ (-ε) ≤ x ^ (-ε) := rpow_le_rpow_of_nonpos hx0 hz.1 (by linarith)
  have hmem := hset.out ⟨(rpow_pos_of_pos hy.1 _).le, hyr⟩ ⟨(rpow_pos_of_pos hx0 _).le, hxr⟩
    ⟨hmx, hmz⟩
  exact hmem.2

/-- **Claim** (Tirole, Answers to Exercise 1.4, p. 89). If `ε < 1` the profit is unbounded
(for a cost convex on `[0, ∞)`), so the first-order condition has no solution and no monopoly
price exists. -/
theorem answer_1_4 {ε : ℝ} {C : ℝ → ℝ} (hε0 : 0 < ε) (hε : ε < 1)
    (hC : ConvexOn ℝ (Ici 0) C) :
    (∀ M, ∃ p, 0 < p ∧ M < priceProfit (fun p => p ^ (-ε)) C p) ∧
      ¬ ∃ pm, IsMonopolyPrice (fun p => p ^ (-ε)) C pm := by
  have hbound : ∀ p, 1 ≤ p → C (p ^ (-ε)) ≤ max (C 0) (C 1) := by
    intro p hp
    have h0 : 0 ≤ p ^ (-ε) := (rpow_pos_of_pos (by linarith) _).le
    have h1 : p ^ (-ε) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hp (by linarith)
    exact hC.le_max_of_mem_Icc (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) ⟨h0, h1⟩
  have hunb : ∀ M, ∃ p, 0 < p ∧ M < priceProfit (fun p => p ^ (-ε)) C p := by
    intro M
    have ht := tendsto_rpow_atTop (show 0 < 1 - ε by linarith)
    have hev := (ht.eventually_gt_atTop (M + max (C 0) (C 1))).and
      (Filter.eventually_ge_atTop 1)
    obtain ⟨p, hp1, hp2⟩ := hev.exists
    refine ⟨p, by linarith, ?_⟩
    unfold priceProfit
    simp only
    have hpp : p * p ^ (-ε) = p ^ (1 - ε) := by
      rw [show 1 - ε = -ε + 1 by ring, rpow_add_one (by linarith)]
      ring
    rw [hpp]
    linarith [hbound p hp2]
  refine ⟨hunb, fun ⟨pm, hpm⟩ => ?_⟩
  obtain ⟨p, hp, hlt⟩ := hunb (priceProfit (fun p => p ^ (-ε)) C pm)
  linarith [hpm.2 p hp]

end TIO.Monopoly
