/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOProductDifferentiation.LinearCity
import TIOShortRunPriceCompetition.CournotOligopoly
import MWGMarketPower.BertrandCosts
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Product proliferation, preemption and the persistence of monopoly

Tirole, §8.6.2, pp. 346–352 (§8.6.2.1 Product Proliferation, §8.6.2.2 Is Spatial Preemption
Credible?, §8.6.2.3 Do Monopolies Persist?), with Exercise 8.10 (p. 350) and its Answer (p. 355).

* The preemption game in the linear city (pp. 347–349): present values `pvFlow`, `pvTail` as
  integrals with closed forms (`pvFlow_eq`, `pvTail_eq`); the leader/follower payoffs `ppL₁`,
  `ppF₁`, `ppL₂`, `ppF₂` (Tirole's `L_i(t₁)`, `F_i(t₁)`, defined by his integrals for `t₁ < T`
  and "in a similar way" for `t₁ ≥ T`) with closed forms; the indifference date `ppT₂`.
  `claim_8_6_q` (unit demands: `Π₀ᵐ = s̄ − t`, `Π₁ᵐ = s̄ − t/2` as global optima of the
  monopoly problems, `Πᵈ = t/2` from Ch 7), `claim_8_6_r` (`L₂` maximal at `T`),
  `claim_8_6_T2` (existence of `T₂` under the correct hypothesis) and the counterexample
  `claim_8_6_T2_printed_false`, `claim_8_6_s`, `claim_8_6_t`, `footnote_8_89`, `figure_8_20`,
  `claim_8_6_u` (the preemption "spiral" as inequalities), `claim_8_6_v` (efficiency effect,
  replication), `claim_8_6_w` and `footnote_8_91` (rent dissipation, social waste).
* §8.6.2.2: the multiproduct price game `mpProfit₁`, `mpProfit₂` (right-end Bertrand, left-store
  residual demand), the stay/exit game `exitPay₁`, `exitPay₂` with MWG's weak dominance;
  `claim_8_6_x`, `footnote_8_92`, `claim_8_6_y`.
* §8.6.2.3: `footnote_8_93` (Cournot example with `P = 10 − Q`), `claim_8_6_z` and
  `footnote_8_95` (simultaneous entry: two pure and one mixed equilibrium), `claim_8_6_aa`
  (incomplete information: the incumbent may let a low-cost entrant in).
* Exercise 8.10: `exercise_8_10_i` to `exercise_8_10_iv` (bridged to Ch 7's quadratic city).

Departures (see the corrections file): `T₂` exists only if `f > Πᵈ(1 + e^{−rT})/r`, which the
printed `2Πᵈ/r > f > Πᵈ/r` does not imply; the continuous-time equilibrium (fn 90) is OPEN and
the preemption result is stated through the leader/follower inequalities; Exercise 8.10(iv)'s
"entry cost ≤ t/2" compares a stock with a flow and is pinned down as `E ≤ t/(2r)`; the
incomplete-information and simultaneous-entry remarks are formalised in simple versions.
-/

namespace TIO.EntryAccommodationExit

/-! ## Present values -/

/-- Present value at date `0` of the flow `P` received on `[a, b]` at interest rate `r`:
`∫ₐᵇ P e^{−rt} dt` (Tirole, §8.6.2.1, p. 347). -/
noncomputable def pvFlow (r a b P : ℝ) : ℝ := ∫ t in a..b, P * Real.exp (-r * t)

/-- Present value at date `0` of the flow `P` received on `(a, ∞)`: `∫ₐ^∞ P e^{−rt} dt`. -/
noncomputable def pvTail (r a P : ℝ) : ℝ := ∫ t in Set.Ioi a, P * Real.exp (-r * t)

theorem pvFlow_eq {r : ℝ} (hr : r ≠ 0) (a b P : ℝ) :
    pvFlow r a b P = P * (Real.exp (-r * a) - Real.exp (-r * b)) / r := by
  unfold pvFlow
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t => -(P * Real.exp (-r * t)) / r)
      (P * Real.exp (-r * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t => -r * t) (-r) x := by
      simpa using (hasDerivAt_id x).const_mul (-r)
    have h2 := ((h1.exp).const_mul P).neg.div_const r
    convert h2 using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t => P * Real.exp (-r * t)).intervalIntegrable a b)]
  ring

theorem pvTail_eq {r : ℝ} (hr : 0 < r) (a P : ℝ) :
    pvTail r a P = P * Real.exp (-r * a) / r := by
  unfold pvTail
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith : -r < 0) a]
  field_simp

theorem pp_exp_lt {r a b : ℝ} (hr : 0 < r) (h : a < b) :
    Real.exp (-r * b) < Real.exp (-r * a) :=
  Real.exp_lt_exp.2 (by nlinarith)

theorem pp_exp_lt_iff {r a b : ℝ} (hr : 0 < r) :
    Real.exp (-r * b) < Real.exp (-r * a) ↔ a < b := by
  rw [Real.exp_lt_exp]
  constructor <;> intro h <;> nlinarith

/-! ## The preemption game (pp. 347–348) -/

/-- **Firm 1's leader payoff** `L₁(t₁)` (Tirole, §8.6.2.1, p. 347): firm 1 builds the right-end
store at `t₁`; flow `Π₀ᵐ` (`P0`) before, `Π₁ᵐ` (`P1`) after, doubled after `T`; building cost
`f`. For `t₁ < T` this is Tirole's displayed integral; for `t₁ ≥ T` the analogue he leaves to
the reader. -/
noncomputable def ppL₁ (r T f P0 P1 t₁ : ℝ) : ℝ :=
  if t₁ < T then
    pvFlow r 0 t₁ P0 + pvFlow r t₁ T P1 + pvTail r T (2 * P1) - f * Real.exp (-r * t₁)
  else pvFlow r 0 T P0 + pvFlow r T t₁ (2 * P0) + pvTail r t₁ (2 * P1) - f * Real.exp (-r * t₁)

/-- **Firm 1's follower payoff** `F₁(t₁)` (Tirole, p. 347): firm 2 builds at `t₁`; firm 1 earns
`Π₀ᵐ` before and the duopoly flow `Πᵈ` (`Pd`) after, doubled after `T`. -/
noncomputable def ppF₁ (r T P0 Pd t₁ : ℝ) : ℝ :=
  if t₁ < T then pvFlow r 0 t₁ P0 + pvFlow r t₁ T Pd + pvTail r T (2 * Pd)
  else pvFlow r 0 T P0 + pvFlow r T t₁ (2 * P0) + pvTail r t₁ (2 * Pd)

/-- **Firm 2's leader payoff** `L₂(t₁)` (Tirole, p. 347): duopoly flow `Πᵈ` from `t₁` on,
doubled after `T`, minus the building cost. -/
noncomputable def ppL₂ (r T f Pd t₁ : ℝ) : ℝ :=
  if t₁ < T then pvFlow r t₁ T Pd + pvTail r T (2 * Pd) - f * Real.exp (-r * t₁)
  else pvTail r t₁ (2 * Pd) - f * Real.exp (-r * t₁)

/-- **Firm 2's follower payoff** `F₂(t₁) = 0` (Tirole, p. 347). -/
def ppF₂ : ℝ → ℝ := fun _ => 0

/-- **The date `T₂`** (Tirole, p. 348) at which firm 2 is indifferent, `L₂(T₂) = F₂(T₂) = 0`:
`e^{−rT₂} = Πᵈe^{−rT}/(rf − Πᵈ)`. -/
noncomputable def ppT₂ (r T f Pd : ℝ) : ℝ :=
  -(1 / r) * Real.log (Pd * Real.exp (-r * T) / (r * f - Pd))

theorem ppL₂_of_le {r T f Pd t₁ : ℝ} (hr : 0 < r) (h : t₁ ≤ T) :
    ppL₂ r T f Pd t₁ = Real.exp (-r * t₁) * (Pd / r - f) + Pd * Real.exp (-r * T) / r := by
  rcases h.lt_or_eq with h | h
  · simp only [ppL₂, h, ↓reduceIte]
    rw [pvFlow_eq hr.ne', pvTail_eq hr]
    field_simp
    ring
  · subst h
    simp only [ppL₂, lt_irrefl, ↓reduceIte]
    rw [pvTail_eq hr]
    field_simp
    ring

theorem ppL₂_of_ge {r T f Pd t₁ : ℝ} (hr : 0 < r) (h : T ≤ t₁) :
    ppL₂ r T f Pd t₁ = Real.exp (-r * t₁) * (2 * Pd / r - f) := by
  simp only [ppL₂, not_lt.2 h, ↓reduceIte]
  rw [pvTail_eq hr]
  ring

theorem ppL₁_of_le {r T f P0 P1 t₁ : ℝ} (hr : 0 < r) (h : t₁ ≤ T) :
    ppL₁ r T f P0 P1 t₁ = (P0 + (P1 - P0) * Real.exp (-r * t₁) + P1 * Real.exp (-r * T)) / r -
      f * Real.exp (-r * t₁) := by
  rcases h.lt_or_eq with h | h
  · simp only [ppL₁, h, ↓reduceIte]
    rw [pvFlow_eq hr.ne', pvFlow_eq hr.ne', pvTail_eq hr, mul_zero, Real.exp_zero]
    field_simp
    ring
  · subst h
    simp only [ppL₁, lt_irrefl, ↓reduceIte]
    rw [pvFlow_eq hr.ne', pvFlow_eq hr.ne', pvTail_eq hr, mul_zero, Real.exp_zero]
    field_simp
    ring

theorem ppL₁_of_ge {r T f P0 P1 t₁ : ℝ} (hr : 0 < r) (h : T ≤ t₁) :
    ppL₁ r T f P0 P1 t₁ = (P0 + P0 * Real.exp (-r * T) + 2 * (P1 - P0) * Real.exp (-r * t₁)) / r -
      f * Real.exp (-r * t₁) := by
  simp only [ppL₁, not_lt.2 h, ↓reduceIte]
  rw [pvFlow_eq hr.ne', pvFlow_eq hr.ne', pvTail_eq hr, mul_zero, Real.exp_zero]
  field_simp
  ring

theorem ppF₁_of_le {r T P0 Pd t₁ : ℝ} (hr : 0 < r) (h : t₁ ≤ T) :
    ppF₁ r T P0 Pd t₁ = (P0 + (Pd - P0) * Real.exp (-r * t₁) + Pd * Real.exp (-r * T)) / r := by
  rcases h.lt_or_eq with h | h
  · simp only [ppF₁, h, ↓reduceIte]
    rw [pvFlow_eq hr.ne', pvFlow_eq hr.ne', pvTail_eq hr, mul_zero, Real.exp_zero]
    field_simp
    ring
  · subst h
    simp only [ppF₁, lt_irrefl, ↓reduceIte]
    rw [pvFlow_eq hr.ne', pvFlow_eq hr.ne', pvTail_eq hr, mul_zero, Real.exp_zero]
    field_simp
    ring

theorem ppF₁_of_ge {r T P0 Pd t₁ : ℝ} (hr : 0 < r) (h : T ≤ t₁) :
    ppF₁ r T P0 Pd t₁ =
      (P0 + P0 * Real.exp (-r * T) + 2 * (Pd - P0) * Real.exp (-r * t₁)) / r := by
  simp only [ppF₁, not_lt.2 h, ↓reduceIte]
  rw [pvFlow_eq hr.ne', pvFlow_eq hr.ne', pvTail_eq hr, mul_zero, Real.exp_zero]
  field_simp
  ring


theorem pp_rf {r f Pd : ℝ} (hr : 0 < r) (h : Pd / r < f) : Pd < r * f := by
  rw [div_lt_iff₀ hr] at h; linarith

theorem pp_rf2 {r f Pd : ℝ} (hr : 0 < r) (h : f < 2 * Pd / r) : r * f < 2 * Pd := by
  rw [lt_div_iff₀ hr] at h; linarith

theorem pp_rf0 {r T f Pd : ℝ} (hr : 0 < r) (h : Pd * (1 + Real.exp (-r * T)) / r < f) :
    Pd * (1 + Real.exp (-r * T)) < r * f := by
  rw [div_lt_iff₀ hr] at h; linarith

theorem ppT₂_spec {r T f Pd : ℝ} (hr : 0 < r) (hPd : 0 < Pd) (hf : Pd < r * f) :
    Real.exp (-r * ppT₂ r T f Pd) = Pd * Real.exp (-r * T) / (r * f - Pd) := by
  unfold ppT₂
  have hpos : 0 < Pd * Real.exp (-r * T) / (r * f - Pd) :=
    div_pos (mul_pos hPd (Real.exp_pos _)) (by linarith)
  rw [show -r * (-(1 / r) * Real.log (Pd * Real.exp (-r * T) / (r * f - Pd))) =
    Real.log (Pd * Real.exp (-r * T) / (r * f - Pd)) by field_simp, Real.exp_log hpos]

/-- Before `T`, `L₂(t₁) = (rf − Πᵈ)(e^{−rT₂} − e^{−rt₁})/r`. -/
theorem ppL₂_eq_T₂ {r T f Pd t₁ : ℝ} (hr : 0 < r) (hPd : 0 < Pd) (hf : Pd < r * f)
    (h : t₁ ≤ T) :
    ppL₂ r T f Pd t₁ =
      (r * f - Pd) * (Real.exp (-r * ppT₂ r T f Pd) - Real.exp (-r * t₁)) / r := by
  rw [ppL₂_of_le hr h, ppT₂_spec hr hPd hf]
  have : r * f - Pd ≠ 0 := by linarith
  field_simp
  ring

theorem ppT₂_lt {r T f Pd : ℝ} (hr : 0 < r) (hPd : 0 < Pd) (hf : Pd < r * f)
    (hf2 : r * f < 2 * Pd) : ppT₂ r T f Pd < T := by
  rw [← pp_exp_lt_iff hr, ppT₂_spec hr hPd hf, lt_div_iff₀ (by linarith)]
  nlinarith [Real.exp_pos (-r * T)]

theorem ppT₂_pos {r T f Pd : ℝ} (hr : 0 < r) (hPd : 0 < Pd)
    (hf0 : Pd * (1 + Real.exp (-r * T)) < r * f) : 0 < ppT₂ r T f Pd := by
  have hf : Pd < r * f := by nlinarith [Real.exp_pos (-r * T)]
  rw [← pp_exp_lt_iff hr, ppT₂_spec hr hPd hf, mul_zero, Real.exp_zero,
    div_lt_one (by linarith)]
  linarith

/-- **Claim** (Tirole, §8.6.2.1, p. 348). Under `2Πᵈ/r > f > Πᵈ/r`, absent a preemptive threat
firm 2 wishes to invest exactly at `T`: `L₂` is strictly increasing up to `T` (duopoly profit
does not cover the interest `rf`) and strictly decreasing after (`L₂ = e^{−rt₁}(2Πᵈ/r − f)`), so
`T` is its unique maximiser. -/
theorem claim_8_6_r {r T f Pd : ℝ} (hr : 0 < r) (hf1 : Pd / r < f) (hf2 : f < 2 * Pd / r) :
    StrictMonoOn (ppL₂ r T f Pd) (Set.Iic T) ∧ StrictAntiOn (ppL₂ r T f Pd) (Set.Ici T) ∧
      ∀ t₁, t₁ ≠ T → ppL₂ r T f Pd t₁ < ppL₂ r T f Pd T := by
  have hk : Pd / r - f < 0 := by linarith
  have hk' : 0 < 2 * Pd / r - f := by linarith
  have hmono : StrictMonoOn (ppL₂ r T f Pd) (Set.Iic T) := by
    intro a ha b hb hab
    rw [ppL₂_of_le hr ha, ppL₂_of_le hr hb]
    have := mul_lt_mul_of_neg_right (pp_exp_lt hr hab) hk
    linarith
  have hanti : StrictAntiOn (ppL₂ r T f Pd) (Set.Ici T) := by
    intro a ha b hb hab
    rw [ppL₂_of_ge hr ha, ppL₂_of_ge hr hb]
    exact mul_lt_mul_of_pos_right (pp_exp_lt hr hab) hk'
  refine ⟨hmono, hanti, fun t₁ ht => ?_⟩
  rcases lt_or_gt_of_ne ht with h | h
  · exact hmono (Set.mem_Iic.2 h.le) (Set.mem_Iic.2 le_rfl) h
  · exact hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h.le) h

/-- `L₂ > 0` after `T` (entry after the doubling is profitable). -/
theorem ppL₂_pos_of_ge {r T f Pd t₁ : ℝ} (hr : 0 < r) (hf2 : f < 2 * Pd / r) (h : T ≤ t₁) :
    0 < ppL₂ r T f Pd t₁ := by
  rw [ppL₂_of_ge hr h]
  exact mul_pos (Real.exp_pos _) (by linarith)

/-- **Definition of `T₂`** (Tirole, §8.6.2.1, p. 348), corrected. If
`f > Πᵈ(1 + e^{−rT})/r` (and `f < 2Πᵈ/r`), there is a unique date `T₂` with
`L₂(T₂) = F₂(T₂) = 0`, and `0 < T₂ < T`. -/
theorem claim_8_6_T2 {r T f Pd : ℝ} (hr : 0 < r) (hPd : 0 < Pd) (hf2 : f < 2 * Pd / r)
    (hf0 : Pd * (1 + Real.exp (-r * T)) / r < f) :
    0 < ppT₂ r T f Pd ∧ ppT₂ r T f Pd < T ∧ ppL₂ r T f Pd (ppT₂ r T f Pd) = 0 ∧
      ppF₂ (ppT₂ r T f Pd) = 0 ∧ ∀ t, ppL₂ r T f Pd t = 0 → t = ppT₂ r T f Pd := by
  have h0 := pp_rf0 hr hf0
  have hf : Pd < r * f := by nlinarith [Real.exp_pos (-r * T)]
  have hlt := ppT₂_lt (T := T) hr hPd hf (pp_rf2 hr hf2)
  refine ⟨ppT₂_pos hr hPd h0, hlt, ?_, rfl, fun t ht => ?_⟩
  · rw [ppL₂_eq_T₂ hr hPd hf hlt.le]; simp
  · rcases le_or_gt t T with h | h
    · rw [ppL₂_eq_T₂ hr hPd hf h] at ht
      have hne : r * f - Pd ≠ 0 := by linarith
      have he : Real.exp (-r * ppT₂ r T f Pd) = Real.exp (-r * t) := by
        rcases mul_eq_zero.1 ((div_eq_zero_iff.1 ht).resolve_right hr.ne') with h' | h'
        · exact absurd h' hne
        · linarith
      have := Real.exp_injective he
      have hr' : r ≠ 0 := hr.ne'
      have : -r * (ppT₂ r T f Pd - t) = 0 := by linarith
      rcases mul_eq_zero.1 this with h'' | h''
      · exact absurd (neg_eq_zero.1 h'') hr'
      · linarith
    · exact absurd ht (ppL₂_pos_of_ge hr hf2 h.le).ne'

/-- **The hypothesis behind `T₂` is necessary** (Tirole, p. 348): if `Πᵈ/r < f < 2Πᵈ/r` and
`L₂(T₂) = 0` for some date `T₂ ≥ 0`, then `f ≥ Πᵈ(1 + e^{−rT})/r` (i.e. `L₂(0) ≤ 0`). -/
theorem claim_8_6_T2_necessary {r T f Pd T₂ : ℝ} (hr : 0 < r) (hf1 : Pd / r < f)
    (hf2 : f < 2 * Pd / r) (h0 : 0 ≤ T₂) (hz : ppL₂ r T f Pd T₂ = 0) :
    Pd * (1 + Real.exp (-r * T)) / r ≤ f := by
  have hT₂ : T₂ < T := by
    by_contra h
    exact (ppL₂_pos_of_ge hr hf2 (not_lt.1 h)).ne' hz
  have hmono := (claim_8_6_r (T := T) hr hf1 hf2).1
  have hle : ppL₂ r T f Pd 0 ≤ ppL₂ r T f Pd T₂ :=
    hmono.monotoneOn (Set.mem_Iic.2 (by linarith)) (Set.mem_Iic.2 hT₂.le) h0
  rw [hz, ppL₂_of_le hr (by linarith), mul_zero, Real.exp_zero] at hle
  have : Pd * (1 + Real.exp (-r * T)) / r = 1 * (Pd / r - f) + Pd * Real.exp (-r * T) / r + f := by
    field_simp; ring
  linarith

/-- **Counterexample** to the printed sufficiency (Tirole, p. 348): `r = 1`, `T = log 2`,
`Πᵈ = 1`, `f = 6/5` satisfy `2Πᵈ/r > f > Πᵈ/r`, yet `L₂(t₁) > 0` at every date `t₁ ≥ 0`, so no
`T₂ ≥ 0` with `L₂(T₂) = 0` exists (`L₂(0) = 3/2 − 6/5 > 0`). -/
theorem claim_8_6_T2_printed_false :
    (2 : ℝ) * 1 / 1 > 6 / 5 ∧ (6 : ℝ) / 5 > 1 / 1 ∧
      ∀ t₁, 0 ≤ t₁ → 0 < ppL₂ 1 (Real.log 2) (6 / 5) 1 t₁ := by
  refine ⟨by norm_num, by norm_num, fun t₁ ht => ?_⟩
  rcases le_or_gt t₁ (Real.log 2) with h | h
  · rw [ppL₂_of_le one_pos h]
    have h2 : Real.exp (-1 * Real.log 2) = 1 / 2 := by
      rw [neg_one_mul, Real.exp_neg, Real.exp_log two_pos]; norm_num
    have h1 : Real.exp (-1 * t₁) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [h2]
    nlinarith
  · exact ppL₂_pos_of_ge one_pos (by norm_num) h.le

/-- The efficiency effect in present values: `L₁(t₁) − F₁(t₁) > L₂(t₁)` at every date when
`Π₁ᵐ > 2Πᵈ` (Tirole, p. 348, "using `Π₁ᵐ − Πᵈ > Πᵈ`"). -/
theorem pp_L₂_lt_L₁_sub_F₁ {r T f P0 P1 Pd : ℝ} (hr : 0 < r) (hP : 2 * Pd < P1) (t₁ : ℝ) :
    ppL₂ r T f Pd t₁ < ppL₁ r T f P0 P1 t₁ - ppF₁ r T P0 Pd t₁ := by
  have hE := Real.exp_pos (-r * t₁)
  have hET := Real.exp_pos (-r * T)
  rcases le_total t₁ T with h | h
  · rw [ppL₂_of_le hr h, ppL₁_of_le hr h, ppF₁_of_le hr h]
    have : (P0 + (P1 - P0) * Real.exp (-r * t₁) + P1 * Real.exp (-r * T)) / r -
        f * Real.exp (-r * t₁) -
        (P0 + (Pd - P0) * Real.exp (-r * t₁) + Pd * Real.exp (-r * T)) / r -
        (Real.exp (-r * t₁) * (Pd / r - f) + Pd * Real.exp (-r * T) / r) =
        (P1 - 2 * Pd) * (Real.exp (-r * t₁) + Real.exp (-r * T)) / r := by
      field_simp; ring
    have : 0 < (P1 - 2 * Pd) * (Real.exp (-r * t₁) + Real.exp (-r * T)) / r :=
      div_pos (mul_pos (by linarith) (by linarith)) hr
    linarith
  · rw [ppL₂_of_ge hr h, ppL₁_of_ge hr h, ppF₁_of_ge hr h]
    have : (P0 + P0 * Real.exp (-r * T) + 2 * (P1 - P0) * Real.exp (-r * t₁)) / r -
        f * Real.exp (-r * t₁) -
        (P0 + P0 * Real.exp (-r * T) + 2 * (Pd - P0) * Real.exp (-r * t₁)) / r -
        Real.exp (-r * t₁) * (2 * Pd / r - f) =
        2 * (P1 - 2 * Pd) * Real.exp (-r * t₁) / r := by
      field_simp; ring
    have : 0 < 2 * (P1 - 2 * Pd) * Real.exp (-r * t₁) / r :=
      div_pos (mul_pos (by linarith) hE) hr
    linarith

/-- **Claim** (Tirole, §8.6.2.1, p. 348). With `T₂` as above: `L₂(t₁) > F₂(t₁)` iff `t₁ > T₂`,
and (using `Π₁ᵐ − Πᵈ > Πᵈ`) `L₁(t₁) > F₁(t₁)` for every `t₁ ≥ T₂`. -/
theorem claim_8_6_s {r T f P0 P1 Pd : ℝ} (hr : 0 < r) (hPd : 0 < Pd) (hf2 : f < 2 * Pd / r)
    (hf0 : Pd * (1 + Real.exp (-r * T)) / r < f) (hP : 2 * Pd < P1) :
    (∀ t₁, ppF₂ t₁ < ppL₂ r T f Pd t₁ ↔ ppT₂ r T f Pd < t₁) ∧
      ∀ t₁, ppT₂ r T f Pd ≤ t₁ → ppF₁ r T P0 Pd t₁ < ppL₁ r T f P0 P1 t₁ := by
  have h0 := pp_rf0 hr hf0
  have hf : Pd < r * f := by nlinarith [Real.exp_pos (-r * T)]
  have hlt := ppT₂_lt (T := T) hr hPd hf (pp_rf2 hr hf2)
  have key : ∀ t₁, 0 < ppL₂ r T f Pd t₁ ↔ ppT₂ r T f Pd < t₁ := fun t₁ => by
    rcases le_or_gt t₁ T with h | h
    · rw [ppL₂_eq_T₂ hr hPd hf h, ← pp_exp_lt_iff hr (a := ppT₂ r T f Pd) (b := t₁)]
      constructor
      · intro hp
        have := (div_pos_iff_of_pos_right hr).1 hp
        nlinarith
      · intro hp
        exact div_pos (mul_pos (by linarith) (by linarith)) hr
    · exact ⟨fun _ => by linarith, fun _ => ppL₂_pos_of_ge hr hf2 h.le⟩
  refine ⟨key, fun t₁ ht => ?_⟩
  have hL2 : 0 ≤ ppL₂ r T f Pd t₁ := by
    rcases ht.lt_or_eq with h | h
    · exact ((key t₁).2 h).le
    · rw [← h, ppL₂_eq_T₂ hr hPd hf hlt.le]; simp
  have := pp_L₂_lt_L₁_sub_F₁ (T := T) (f := f) (P0 := P0) hr hP t₁
  linarith

/-- **Claim** (Tirole, §8.6.2.1, p. 348). If `Π₁ᵐ − Π₀ᵐ < rf`, then absent a threat of entry
the established firm does not invest before `T`: `L₁` is strictly increasing up to `T`. -/
theorem claim_8_6_t {r T f P0 P1 : ℝ} (hr : 0 < r) (h : P1 - P0 < r * f) :
    StrictMonoOn (ppL₁ r T f P0 P1) (Set.Iic T) ∧
      ∀ t₁, t₁ < T → ppL₁ r T f P0 P1 t₁ < ppL₁ r T f P0 P1 T := by
  have hk : (P1 - P0) / r - f < 0 := by
    have : (P1 - P0) / r < f := by rw [div_lt_iff₀ hr]; linarith
    linarith
  have e : ∀ x, x ≤ T → ppL₁ r T f P0 P1 x =
      P0 / r + P1 * Real.exp (-r * T) / r + Real.exp (-r * x) * ((P1 - P0) / r - f) :=
    fun x hx => by rw [ppL₁_of_le hr hx]; field_simp; ring
  have hmono : StrictMonoOn (ppL₁ r T f P0 P1) (Set.Iic T) := by
    intro a ha b hb hab
    rw [e a ha, e b hb]
    have := mul_lt_mul_of_neg_right (pp_exp_lt hr hab) hk
    linarith
  exact ⟨hmono, fun t₁ ht => hmono (Set.mem_Iic.2 ht.le) (Set.mem_Iic.2 le_rfl) ht⟩

/-- **Footnote 89** (Tirole, p. 348). In the unit-demand example `Π₁ᵐ − Π₀ᵐ = t/2 = Πᵈ < rf`. -/
theorem footnote_8_89 {sbar t r f : ℝ} (hr : 0 < r) (hf1 : t / 2 / r < f) :
    (sbar - t / 2) - (sbar - t) = t / 2 ∧ (sbar - t / 2) - (sbar - t) < r * f := by
  refine ⟨by ring, ?_⟩
  have := pp_rf hr hf1
  linarith

/-- **Figure 8.20** (Tirole, p. 348): `L₂` rises to its peak at `T` and falls after, crosses
`F₂ ≡ 0` at `T₂`; `L₁` rises up to `T`, and lies above `F₁` from `T₂` on. -/
theorem figure_8_20 {r T f P0 P1 Pd : ℝ} (hr : 0 < r) (hPd : 0 < Pd) (hf2 : f < 2 * Pd / r)
    (hf0 : Pd * (1 + Real.exp (-r * T)) / r < f) (hP : 2 * Pd < P1)
    (hP10 : P1 - P0 < r * f) :
    StrictMonoOn (ppL₂ r T f Pd) (Set.Iic T) ∧ StrictAntiOn (ppL₂ r T f Pd) (Set.Ici T) ∧
      (∀ t₁, ppF₂ t₁ = 0) ∧ ppL₂ r T f Pd (ppT₂ r T f Pd) = 0 ∧
      StrictMonoOn (ppL₁ r T f P0 P1) (Set.Iic T) ∧
      ∀ t₁, ppT₂ r T f Pd ≤ t₁ → ppF₁ r T P0 Pd t₁ < ppL₁ r T f P0 P1 t₁ := by
  have hf : Pd < r * f := by nlinarith [Real.exp_pos (-r * T), pp_rf0 hr hf0]
  have hf1 : Pd / r < f := by rw [div_lt_iff₀ hr]; linarith
  obtain ⟨h1, h2, -⟩ := claim_8_6_r (T := T) hr hf1 hf2
  exact ⟨h1, h2, fun _ => rfl, (claim_8_6_T2 hr hPd hf2 hf0).2.2.1, (claim_8_6_t hr hP10).1,
    (claim_8_6_s hr hPd hf2 hf0 hP).2⟩

/-- **Claim** (Tirole, §8.6.2.1, p. 348), the preemption "spiral" stated through the
leader/follower payoffs (the continuous-time equilibrium itself is footnote 90, OPEN). Firm 2
prefers preempting to being preempted at every date in `(T₂, T]` and after, and not before
`T₂`; firm 1 prefers preempting to being preempted at every date from `T₂` on, and (as `L₁`
rises) any earlier investment date is worse than `T₂`; and `0 < T₂ < T`: preemption occurs
before the population increase, at the first date the entrant would be willing to enter. -/
theorem claim_8_6_u {r T f P0 P1 Pd : ℝ} (hr : 0 < r) (hPd : 0 < Pd) (hf2 : f < 2 * Pd / r)
    (hf0 : Pd * (1 + Real.exp (-r * T)) / r < f) (hP : 2 * Pd < P1)
    (hP10 : P1 - P0 < r * f) :
    0 < ppT₂ r T f Pd ∧ ppT₂ r T f Pd < T ∧
      (∀ t₁, ppT₂ r T f Pd < t₁ → ppF₂ t₁ < ppL₂ r T f Pd t₁) ∧
      (∀ t₁, t₁ < ppT₂ r T f Pd → ppL₂ r T f Pd t₁ < ppF₂ t₁) ∧
      (∀ t₁, ppT₂ r T f Pd ≤ t₁ → ppF₁ r T P0 Pd t₁ < ppL₁ r T f P0 P1 t₁) ∧
      ∀ t₁, t₁ < ppT₂ r T f Pd → ppL₁ r T f P0 P1 t₁ < ppL₁ r T f P0 P1 (ppT₂ r T f Pd) := by
  obtain ⟨hpos, hlt, hz, -, -⟩ := claim_8_6_T2 hr hPd hf2 hf0
  obtain ⟨hs1, hs2⟩ := claim_8_6_s (P0 := P0) hr hPd hf2 hf0 hP
  have hf : Pd < r * f := by nlinarith [Real.exp_pos (-r * T), pp_rf0 hr hf0]
  have hf1 : Pd / r < f := by rw [div_lt_iff₀ hr]; linarith
  have hmono := (claim_8_6_r (T := T) hr hf1 hf2).1
  refine ⟨hpos, hlt, fun t₁ h => (hs1 t₁).2 h, fun t₁ h => ?_, hs2, fun t₁ h => ?_⟩
  · have := hmono (Set.mem_Iic.2 (by linarith)) (Set.mem_Iic.2 hlt.le) h
    rw [hz] at this
    exact this
  · exact (claim_8_6_t hr hP10).1 (Set.mem_Iic.2 (by linarith)) (Set.mem_Iic.2 hlt.le) h

/-! ## The unit-demand example (p. 347) -/

open MeasureTheory TIO.ProductDifferentiation in
/-- Monopoly profit with one store at the left end, price `p`, unit demands with valuation
`s̄`, linear transport cost `t`, `c = 0` (Tirole, p. 347): consumers with `p + tx ≤ s̄` buy. -/
noncomputable def mono1Profit (sbar t p : ℝ) : ℝ :=
  p * volume.real {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ linCost t p 0 x ≤ sbar}

open MeasureTheory TIO.ProductDifferentiation in
/-- Demand of the right-end store at prices `pL` (left) and `pR` (right): consumers strictly
preferring the right store and willing to buy (ties go to the left store). -/
noncomputable def mono2Right (sbar t pL pR : ℝ) : ℝ :=
  volume.real {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ linCost t pR 1 x < linCost t pL 0 x ∧
    linCost t pR 1 x ≤ sbar}

open TIO.ProductDifferentiation in
/-- Profit of the left store at prices `pL`, `pR` (Ch 7's `cityDemand`, `c = 0`). -/
noncomputable def duoProfitL (sbar t pL pR : ℝ) : ℝ :=
  pL * cityDemand sbar (linCost t pL 0) (linCost t pR 1)

/-- Profit of the right store at prices `pR`, `pL` (`c = 0`). -/
noncomputable def duoProfitR (sbar t pR pL : ℝ) : ℝ := pR * mono2Right sbar t pL pR

/-- Monopoly profit with stores at both ends, prices `pL`, `pR` (Tirole, p. 347, `c = 0`). -/
noncomputable def mono2Profit (sbar t pL pR : ℝ) : ℝ :=
  duoProfitL sbar t pL pR + duoProfitR sbar t pR pL

open MeasureTheory TIO.ProductDifferentiation in
theorem mono1_demand {sbar t p : ℝ} (ht : 0 < t) :
    volume.real {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ linCost t p 0 x ≤ sbar} =
      clamp01 ((sbar - p) / t) := by
  rw [lc_set_congr (Q := fun x => x ≤ (sbar - p) / t), lc_vol_le]
  intro x hx
  rw [linCost, sub_zero, abs_of_nonneg hx.1, le_div_iff₀ ht]
  constructor <;> intro h <;> linarith

open MeasureTheory in
theorem pp_vol_le_of_sub {S : Set ℝ} {a b : ℝ} (h : S ⊆ Set.Icc a b) :
    volume.real S ≤ max (b - a) 0 := by
  rw [← Real.volume_real_Icc]
  exact measureReal_mono h measure_Icc_lt_top.ne

open MeasureTheory TIO.ProductDifferentiation in
/-- The two-store bound: with shares `sL`, `sR`, `pL sL + pR sR ≤ s̄ − t/2` when `s̄ > 2t`. -/
theorem mono2_bound {sbar t : ℝ} (ht : 0 < t) (hs : 2 * t < sbar) (pL pR : ℝ) :
    mono2Profit sbar t pL pR ≤ sbar - t / 2 := by
  set m := (pR - pL + t) / (2 * t) with hm
  set sL := cityDemand sbar (linCost t pL 0) (linCost t pR 1) with hsL
  set sR := mono2Right sbar t pL pR with hsR
  have h2t : 0 < 2 * t := by linarith
  have hL1 : sL ≤ max ((sbar - pL) / t - 0) 0 := by
    apply pp_vol_le_of_sub
    rintro x ⟨hx, -, h2⟩
    rw [linCost, sub_zero, abs_of_nonneg hx.1] at h2
    exact ⟨hx.1, by rw [le_div_iff₀ ht]; linarith⟩
  have hL2 : sL ≤ max (min m 1 - 0) 0 := by
    apply pp_vol_le_of_sub
    rintro x ⟨hx, h1, -⟩
    rw [linCost, linCost, sub_zero, abs_of_nonneg hx.1, abs_of_nonpos (by linarith [hx.2])]
      at h1
    exact ⟨hx.1, le_min (by rw [hm, le_div_iff₀ h2t]; linarith) hx.2⟩
  have hR1 : sR ≤ max (1 - (1 - (sbar - pR) / t)) 0 := by
    apply pp_vol_le_of_sub
    rintro x ⟨hx, -, h2⟩
    rw [linCost, abs_of_nonpos (by linarith [hx.2])] at h2
    refine ⟨?_, hx.2⟩
    have : (sbar - pR) / t ≥ 1 - x := by rw [ge_iff_le, le_div_iff₀ ht]; linarith
    linarith
  have hR2 : sR ≤ max (1 - max m 0) 0 := by
    apply pp_vol_le_of_sub
    rintro x ⟨hx, h1, -⟩
    rw [linCost, linCost, sub_zero, abs_of_nonneg hx.1, abs_of_nonpos (by linarith [hx.2])]
      at h1
    exact ⟨max_le (by rw [hm, div_le_iff₀ h2t]; linarith) hx.1, hx.2⟩
  rw [sub_zero] at hL1 hL2
  have hL0 : 0 ≤ sL := measureReal_nonneg
  have hR0 : 0 ≤ sR := measureReal_nonneg
  have hsum : sL + sR ≤ 1 := by
    rcases le_total m 0 with h | h
    · rw [min_eq_left (by linarith), max_eq_right h] at hL2
      rw [max_eq_right h] at hR2
      have : sR ≤ 1 := by
        rcases le_max_iff.1 hR2 with h' | h' <;> linarith
      linarith
    rcases le_total m 1 with h' | h'
    · rw [min_eq_left h'] at hL2
      rw [max_eq_left h] at hR2
      have : sL ≤ m := by
        rcases le_max_iff.1 hL2 with h'' | h'' <;> linarith
      have : sR ≤ 1 - m := by
        rcases le_max_iff.1 hR2 with h'' | h'' <;> linarith
      linarith
    · rw [min_eq_right h'] at hL2
      rw [max_eq_left h] at hR2
      have : sL ≤ 1 := by
        rcases le_max_iff.1 hL2 with h'' | h'' <;> linarith
      have : sR ≤ 0 := by
        rcases le_max_iff.1 hR2 with h'' | h'' <;> linarith
      linarith
  have hpL : pL * sL ≤ (sbar - t * sL) * sL := by
    rcases hL0.lt_or_eq with h | h
    · have : sL ≤ (sbar - pL) / t := by
        rcases le_max_iff.1 hL1 with h' | h' <;> linarith
      rw [le_div_iff₀ ht] at this
      exact mul_le_mul_of_nonneg_right (by linarith) hL0
    · rw [← h]; simp
  have hpR : pR * sR ≤ (sbar - t * sR) * sR := by
    rcases hR0.lt_or_eq with h | h
    · have : sR ≤ (sbar - pR) / t := by
        rcases le_max_iff.1 hR1 with h' | h' <;> linarith
      rw [le_div_iff₀ ht] at this
      exact mul_le_mul_of_nonneg_right (by linarith) hR0
    · rw [← h]; simp
  have hfin : (sbar - t * sL) * sL + (sbar - t * sR) * sR ≤ sbar - t / 2 := by
    nlinarith [sq_nonneg (sL - sR), mul_nonneg (by linarith : 0 ≤ 1 - (sL + sR))
      (by nlinarith : 0 ≤ sbar - t * (1 + (sL + sR)) / 2)]
  have e : mono2Profit sbar t pL pR = pL * sL + pR * sR := rfl
  linarith

open MeasureTheory TIO.ProductDifferentiation in
/-- **Claim** (Tirole, §8.6.2.1, p. 347). Unit demands, `s̄ > 2t`, `c = 0`: the one-store
monopoly profit is `Π₀ᵐ = s̄ − t` (global optimum, at `p = s̄ − t`), the two-store monopoly
profit is `Π₁ᵐ = s̄ − t/2` (global optimum over both prices, at `p = s̄ − t/2`), and the duopoly
profit is `Πᵈ = t/2` (Ch 7's (7.1)–(7.2), whose prices `t` cover the market since `s̄ > 3t/2`);
hence `Π₁ᵐ > Π₀ᵐ` and `Π₁ᵐ > 2Πᵈ`. -/
theorem claim_8_6_q {sbar t : ℝ} (ht : 0 < t) (hs : 2 * t < sbar) :
    (∀ p, mono1Profit sbar t p ≤ sbar - t) ∧ mono1Profit sbar t (sbar - t) = sbar - t ∧
      (∀ pL pR, mono2Profit sbar t pL pR ≤ sbar - t / 2) ∧
      mono2Profit sbar t (sbar - t / 2) (sbar - t / 2) = sbar - t / 2 ∧
      ShortRunPriceCompetition.IsNashPair (linProfit₁ t 0) (linProfit₂ t 0) t t ∧
      linProfit₁ t 0 t t = t / 2 ∧ linProfit₂ t 0 t t = t / 2 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, min (linCost t t 0 x) (linCost t t 1 x) ≤ sbar) ∧
      sbar - t < sbar - t / 2 ∧ 2 * (t / 2) < sbar - t / 2 := by
  refine ⟨fun p => ?_, ?_, mono2_bound ht hs, ?_, ?_, ?_, ?_, fun x hx => ?_, by linarith,
    by linarith⟩
  · rw [mono1Profit, mono1_demand ht]
    set m := (sbar - p) / t with hm
    have hp : p = sbar - t * m := by rw [hm]; field_simp; ring
    rcases le_total m 0 with h | h
    · rw [clamp01_of_nonpos h]; linarith
    rcases le_total m 1 with h' | h'
    · rw [clamp01_of_mem h h', hp]
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - m) (by nlinarith : 0 ≤ sbar - t * (m + 1))]
    · rw [clamp01_of_one_le h', hp]; nlinarith
  · rw [mono1Profit, mono1_demand ht, show (sbar - (sbar - t)) / t = 1 by field_simp; ring,
      clamp01_of_one_le le_rfl, mul_one]
  · have hL : cityDemand sbar (linCost t (sbar - t / 2) 0) (linCost t (sbar - t / 2) 1) =
        1 / 2 := by
      unfold cityDemand
      rw [lc_set_congr (Q := fun x => x ≤ 1 / 2), lc_vol_le,
        clamp01_of_mem (by norm_num) (by norm_num)]
      intro x hx
      rw [linCost, linCost, sub_zero, abs_of_nonneg hx.1, abs_of_nonpos (by linarith [hx.2])]
      constructor
      · rintro ⟨h1, -⟩; nlinarith
      · intro h; constructor <;> nlinarith
    have hR : mono2Right sbar t (sbar - t / 2) (sbar - t / 2) = 1 / 2 := by
      unfold mono2Right
      have hset : {x | x ∈ Set.Icc (0 : ℝ) 1 ∧
          linCost t (sbar - t / 2) 1 x < linCost t (sbar - t / 2) 0 x ∧
          linCost t (sbar - t / 2) 1 x ≤ sbar} = Set.Ioc (1 / 2) 1 := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioc, linCost]
        constructor
        · rintro ⟨⟨h0, h1⟩, h2, -⟩
          rw [sub_zero, abs_of_nonneg h0, abs_of_nonpos (by linarith)] at h2
          exact ⟨by nlinarith, h1⟩
        · rintro ⟨h0, h1⟩
          rw [sub_zero, abs_of_nonneg (a := x) (by linarith),
            abs_of_nonpos (a := x - 1) (by linarith)]
          exact ⟨⟨by linarith, h1⟩, by nlinarith, by nlinarith⟩
      rw [hset, Real.volume_real_Ioc_of_le (by norm_num)]
      norm_num
    rw [mono2Profit, duoProfitL, duoProfitR, hL, hR]
    ring
  · have := (eq_7_1 (c := 0) ht).2.1
    rwa [zero_add] at this
  · have := (eq_7_2 (c := 0) ht).2.2.1
    rwa [zero_add] at this
  · have := (eq_7_2 (c := 0) ht).2.2.2
    rwa [zero_add] at this
  · rcases le_total x (1 / 2) with h | h
    · refine (min_le_left _ _).trans ?_
      rw [linCost, sub_zero, abs_of_nonneg hx.1]; nlinarith
    · refine (min_le_right _ _).trans ?_
      rw [linCost, abs_of_nonpos (by linarith [hx.2])]; nlinarith

/-- **Claim** (Tirole, §8.6.2.1, pp. 348–349), the efficiency effect. A monopolist with both
stores can replicate the competing firms' prices and earns the duopolists' joint profit
(`mono2Profit = duoProfitL + duoProfitR`), so their joint profit at any prices is at most
`Π₁ᵐ = s̄ − t/2`; here `Π₁ᵐ − Πᵈ > Πᵈ`, and in present values the incumbent's loss from entry
exceeds the entrant's gain at every date: `L₁ − F₁ > L₂`. -/
theorem claim_8_6_v {sbar t r T f P0 : ℝ} (ht : 0 < t) (hs : 2 * t < sbar) (hr : 0 < r) :
    (∀ pL pR, mono2Profit sbar t pL pR = duoProfitL sbar t pL pR + duoProfitR sbar t pR pL) ∧
      (∀ pL pR, duoProfitL sbar t pL pR + duoProfitR sbar t pR pL ≤ sbar - t / 2) ∧
      t / 2 < (sbar - t / 2) - t / 2 ∧
      ∀ t₁, ppL₂ r T f (t / 2) t₁ <
        ppL₁ r T f P0 (sbar - t / 2) t₁ - ppF₁ r T P0 (t / 2) t₁ :=
  ⟨fun _ _ => rfl, fun pL pR => mono2_bound ht hs pL pR, by linarith,
    pp_L₂_lt_L₁_sub_F₁ hr (by linarith)⟩

/-! ## Rent dissipation and social waste (p. 349, fn 91) -/

/-- **Footnote 91** (Tirole, p. 349). With the market covered, the average transport cost is
`∫₀¹ tx dx = t/2` with one store and `∫₀¹ t·min(x, 1 − x) dx = t/4` with two, so the flow
welfare gain of the right-end store before `T` is `t/4`, below the flow cost `rf > Πᵈ = t/2`. -/
theorem footnote_8_91 {t r f : ℝ} (ht : 0 < t) (hr : 0 < r) (hf1 : t / 2 / r < f) :
    (∫ x in (0 : ℝ)..1, t * x) = t / 2 ∧ (∫ x in (0 : ℝ)..1, t * min x (1 - x)) = t / 4 ∧
      t / 2 - t / 4 = t / 4 ∧ t / 4 < t / 2 ∧ t / 2 < r * f := by
  refine ⟨?_, ?_, by ring, by linarith, pp_rf hr hf1⟩
  · rw [intervalIntegral.integral_const_mul, integral_id]; ring
  · have hc : Continuous fun x : ℝ => t * min x (1 - x) :=
      continuous_const.mul (continuous_id.min (continuous_const.sub continuous_id))
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have h1 : ∫ x in (0 : ℝ)..(1 / 2), t * min x (1 - x) = ∫ x in (0 : ℝ)..(1 / 2), t * x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rw [min_eq_left (by linarith [hx.2])]
    have h2 : ∫ x in (1 / 2 : ℝ)..1, t * min x (1 - x) = ∫ x in (1 / 2 : ℝ)..1, (t - t * x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rw [min_eq_right (by linarith [hx.1])]
      ring
    rw [h1, h2, intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun x : ℝ => t * x).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring

/-- Social value at date `0` of building the right-end store at `s ≤ T` (Tirole, p. 349, fn 91):
the transport saving `t/4` per unit of time until `T`, `2·t/4` after, minus the building cost. -/
noncomputable def ppWelfare (r T f t s : ℝ) : ℝ :=
  pvFlow r s T (t / 4) + pvTail r T (t / 2) - f * Real.exp (-r * s)

/-- **Claim** (Tirole, §8.6.2.1, p. 349). In the unit-demand example (`Πᵈ = t/2`), the
monopolist's rent is dissipated by preempting at `T₂` rather than investing at `T`
(`L₁(T₂) < L₁(T)`), although not fully (`L₁(T₂) > F₁(T₂)`), and the dissipation is socially
wasteful: the social value of the store rises with its date up to `T`, so building at `T₂` is
worse than at `T` (a planner would eliminate the threat of entry). -/
theorem claim_8_6_w {r T f t P0 P1 : ℝ} (hr : 0 < r) (ht : 0 < t) (hf2 : f < 2 * (t / 2) / r)
    (hf0 : t / 2 * (1 + Real.exp (-r * T)) / r < f) (hP : 2 * (t / 2) < P1)
    (hP10 : P1 - P0 < r * f) :
    ppL₁ r T f P0 P1 (ppT₂ r T f (t / 2)) < ppL₁ r T f P0 P1 T ∧
      ppF₁ r T P0 (t / 2) (ppT₂ r T f (t / 2)) < ppL₁ r T f P0 P1 (ppT₂ r T f (t / 2)) ∧
      StrictMonoOn (ppWelfare r T f t) (Set.Iic T) ∧
      ppWelfare r T f t (ppT₂ r T f (t / 2)) < ppWelfare r T f t T := by
  have hPd : 0 < t / 2 := by linarith
  obtain ⟨-, hlt, -, -, -⟩ := claim_8_6_T2 hr hPd hf2 hf0
  have hf : t / 2 < r * f := by nlinarith [Real.exp_pos (-r * T), pp_rf0 hr hf0]
  have hk : t / 4 / r - f < 0 := by
    have : t / 4 / r < f := by rw [div_lt_iff₀ hr]; linarith
    linarith
  have e : ∀ s, ppWelfare r T f t s =
      t / 4 * Real.exp (-r * T) / r + Real.exp (-r * s) * (t / 4 / r - f) := fun s => by
    rw [ppWelfare, pvFlow_eq hr.ne', pvTail_eq hr]; field_simp; ring
  have hmono : StrictMonoOn (ppWelfare r T f t) (Set.Iic T) := by
    intro a _ b _ hab
    rw [e a, e b]
    have := mul_lt_mul_of_neg_right (pp_exp_lt hr hab) hk
    linarith
  exact ⟨(claim_8_6_t hr hP10).2 _ hlt, (claim_8_6_s hr hPd hf2 hf0 hP).2 _ le_rfl, hmono,
    hmono (Set.mem_Iic.2 hlt.le) (Set.mem_Iic.2 le_rfl) hlt⟩

/-! ## Is spatial preemption credible? (§8.6.2.2, pp. 349–350) -/

/-- Share of the right-end demand won by a seller charging `o` against a rival at the same
location charging `o'` (homogeneous Bertrand): all of it if cheaper, half on a tie. -/
noncomputable def mpShare (o o' : ℝ) : ℝ := if o < o' then 1 else if o = o' then 1 / 2 else 0

open TIO.ProductDifferentiation in
/-- Demand of the left store (apples in Exercise 8.10) at price `p` against the lowest
right-end price `q`, covered market: `clamp((q − p + t)/2t)` (Ch 7, `mpLeft_eq`). -/
noncomputable def mpLeft (t p q : ℝ) : ℝ := clamp01 ((q - p + t) / (2 * t))

/-- Firm 1's flow profit with stores at both ends (prices `a = (p, o₁)`), firm 2 at the right
end charging `o₂` (Tirole, p. 349; Exercise 8.10(iii)), unit cost `c`. -/
noncomputable def mpProfit₁ (t c : ℝ) (a : ℝ × ℝ) (o₂ : ℝ) : ℝ :=
  (a.1 - c) * mpLeft t a.1 (min a.2 o₂) +
    (a.2 - c) * mpShare a.2 o₂ * (1 - mpLeft t a.1 (min a.2 o₂))

/-- Firm 2's flow profit at the right end, charging `o₂` against firm 1's prices `a`. -/
noncomputable def mpProfit₂ (t c o₂ : ℝ) (a : ℝ × ℝ) : ℝ :=
  (o₂ - c) * mpShare o₂ a.2 * (1 - mpLeft t a.1 (min a.2 o₂))

open TIO.ProductDifferentiation in
/-- Bridge to Ch 7: the left-store demand is the covered-market demand of the linear city
with stores at the extremes, for quadratic and for linear transport costs. -/
theorem mpLeft_eq {t : ℝ} (ht : 0 < t) (p q : ℝ) :
    mpLeft t p q = coveredDemand (quadCost t p 0) (quadCost t q 1) ∧
      mpLeft t p q = coveredDemand (linCost t p 0) (linCost t q 1) := by
  have h := lc_demand₁ ht (show (0 : ℝ) + 0 < 1 by norm_num) p q
  rw [sub_zero, lc_xq_zero ht] at h
  rw [(claim_7_1_a_remark t p q).1, h]
  exact ⟨rfl, rfl⟩

theorem mp_share_term {c o X : ℝ} (hX : 0 ≤ X) : (o - c) * mpShare o c * X ≤ 0 := by
  unfold mpShare
  split_ifs with h1 h2
  · nlinarith
  · rw [h2]; simp
  · simp

open TIO.ProductDifferentiation in
/-- The right-end Bertrand game with firm 1 present at both ends: `(p₁, o₁) = (c + t/2, c)`,
`o₂ = c` is a Nash equilibrium (global best responses); firm 1 earns `t/8` (at its left store
only), firm 2 earns `0`. -/
theorem mp_nash {t c : ℝ} (ht : 0 < t) :
    ShortRunPriceCompetition.IsNashPair (mpProfit₁ t c) (mpProfit₂ t c) (c + t / 2, c) c ∧
      mpProfit₁ t c (c + t / 2, c) c = t / 8 ∧ mpProfit₂ t c c (c + t / 2, c) = 0 := by
  have hL : mpLeft t (c + t / 2) c = 1 / 4 := by
    rw [mpLeft, show (c - (c + t / 2) + t) / (2 * t) = 1 / 4 by field_simp; ring]
    exact clamp01_of_mem (by norm_num) (by norm_num)
  have hv : mpProfit₁ t c (c + t / 2, c) c = t / 8 := by
    simp only [mpProfit₁, min_self, hL, sub_self, zero_mul]
    ring
  have hv2 : mpProfit₂ t c c (c + t / 2, c) = 0 := by simp [mpProfit₂]
  refine ⟨⟨fun b => ?_, fun o => ?_⟩, hv, hv2⟩
  · obtain ⟨p, o⟩ := b
    rw [hv]
    have hX : 0 ≤ 1 - mpLeft t p (min o c) := by
      have := clamp01_le_one ((min o c - p + t) / (2 * t)); unfold mpLeft; linarith
    have h1 := mp_share_term (c := c) (o := o) hX
    have h2 : (p - c) * mpLeft t p (min o c) ≤ t / 8 := by
      rcases le_or_gt p c with hp | hp
      · have := clamp01_nonneg ((min o c - p + t) / (2 * t))
        unfold mpLeft
        nlinarith
      · have hmono : mpLeft t p (min o c) ≤ mpLeft t p c := by
          unfold mpLeft clamp01
          gcongr
          exact min_le_right _ _
        have hbr := (lcg_br_interior (K := t) (c := c) (q := c) ht (by linarith)
          (by linarith)).2.1 p
        have he : lcgProfit t t c p c = (p - c) * mpLeft t p c := by
          rw [lcgProfit, mpLeft, show c + t - p = c - p + t by ring]
        rw [he, (lcg_br_interior (K := t) (c := c) (q := c) ht (by linarith)
          (by linarith)).1, show (c + t - c) ^ 2 / (8 * t) = t / 8 by field_simp; ring] at hbr
        nlinarith
    change (p - c) * mpLeft t p (min o c) + (o - c) * mpShare o c * (1 - mpLeft t p (min o c))
      ≤ t / 8
    linarith
  · rw [hv2]
    have hX : 0 ≤ 1 - mpLeft t (c + t / 2) (min c o) := by
      have := clamp01_le_one ((min c o - (c + t / 2) + t) / (2 * t)); unfold mpLeft; linarith
    exact mp_share_term hX

/-- Firm 1's payoff in the stay/exit game for the right-end location (`true` = stay; Tirole,
p. 349): `a` if both stay, `d` if it exits and firm 2 stays, `M` if it stays alone, `M₀` if
both exit; an exit recoups `ρ` (`ρ = 0` in the text, `ρ > 0` in fn 92). -/
def exitPay₁ (a d M M₀ ρ : ℝ) (s₁ s₂ : Bool) : ℝ :=
  if s₁ then (if s₂ then a else M) else (if s₂ then d else M₀) + ρ

/-- Firm 2's payoff: `0` if both stay, `d₂` if it stays alone, `ρ` if it exits. -/
def exitPay₂ (d₂ ρ : ℝ) (s₂ s₁ : Bool) : ℝ := if s₂ then (if s₁ then 0 else d₂) else ρ

open MWG.SimultaneousMoveGames MWG.MarketPower in
/-- The stay/exit game without recoup: exiting is weakly dominated for firm 2, and the unique
Nash equilibrium in which firm 2 does not play a weakly dominated strategy has firm 1 exit and
firm 2 stay (when `a < d` and `d₂ > 0`, whatever `M`, `M₀`). -/
theorem exit_game {a d M M₀ d₂ : ℝ} (had : a < d) (hd₂ : 0 < d₂) :
    WeaklyDominated (bcGame Bool (exitPay₁ a d M M₀ 0) (exitPay₂ d₂ 0)) 1 false ∧
      ∀ s₁ s₂, (ShortRunPriceCompetition.IsNashPair (exitPay₁ a d M M₀ 0) (exitPay₂ d₂ 0) s₁ s₂ ∧
        ¬ WeaklyDominated (bcGame Bool (exitPay₁ a d M M₀ 0) (exitPay₂ d₂ 0)) 1 s₂) ↔
        s₁ = false ∧ s₂ = true := by
  have hWD : WeaklyDominated (bcGame Bool (exitPay₁ a d M M₀ 0) (exitPay₂ d₂ 0)) 1 false := by
    rw [bcGame_weaklyDominated_one]
    refine ⟨true, fun r => ?_, false, ?_⟩
    · cases r <;> simp [exitPay₂, hd₂.le]
    · simp [exitPay₂, hd₂]
  have hND : ¬ WeaklyDominated (bcGame Bool (exitPay₁ a d M M₀ 0) (exitPay₂ d₂ 0)) 1 true := by
    rw [bcGame_weaklyDominated_one]
    rintro ⟨s', hall, r, hr⟩
    cases s'
    · have := hall false; simp [exitPay₂] at this; linarith
    · exact lt_irrefl _ hr
  refine ⟨hWD, fun s₁ s₂ => ⟨fun ⟨hN, hW⟩ => ?_, ?_⟩⟩
  · cases s₂
    · exact absurd hWD hW
    · cases s₁
      · exact ⟨rfl, rfl⟩
      · have := hN.1 false; simp [exitPay₁] at this; linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨fun b => ?_, fun b => ?_⟩, hND⟩
    · cases b <;> simp [exitPay₁, had.le]
    · cases b <;> simp [exitPay₂, hd₂.le]

open MWG.SimultaneousMoveGames MWG.MarketPower TIO.ProductDifferentiation in
/-- **Claim** (Tirole, §8.6.2.2, pp. 349–350), linear transport costs. With firm 1 at both
ends and firm 2 at the right end, Bertrand competition at the right end drives its price to
`c`; firm 1 earns only its left-store profit `t/8 > 0` (firm 2 earns `0`). If firm 1 exits the
right end the duopoly prices are `c + t` and it earns `t/2`, a gain of `3t/8`, while firm 2
gains nothing by exiting. In the stay/exit game exiting is weakly dominated for firm 2, and
the unique equilibrium in undominated strategies has firm 1 exit and firm 2 stay: a duopoly.
(`M`, `M₀`: firm 1's payoffs if firm 2 exits, irrelevant to the conclusion.) -/
theorem claim_8_6_x {t c M M₀ : ℝ} (ht : 0 < t) :
    (∀ p q, mpLeft t p q = coveredDemand (linCost t p 0) (linCost t q 1)) ∧
      ShortRunPriceCompetition.IsNashPair (mpProfit₁ t c) (mpProfit₂ t c) (c + t / 2, c) c ∧
      mpProfit₁ t c (c + t / 2, c) c = t / 8 ∧ 0 < t / 8 ∧ mpProfit₂ t c c (c + t / 2, c) = 0 ∧
      ShortRunPriceCompetition.IsNashPair (linProfit₁ t c) (linProfit₂ t c) (c + t) (c + t) ∧
      linProfit₁ t c (c + t) (c + t) = t / 2 ∧ linProfit₂ t c (c + t) (c + t) = t / 2 ∧
      t / 2 - t / 8 = 3 * t / 8 ∧
      WeaklyDominated (bcGame Bool (exitPay₁ (t / 8) (t / 2) M M₀ 0) (exitPay₂ (t / 2) 0)) 1
        false ∧
      ∀ s₁ s₂, (ShortRunPriceCompetition.IsNashPair (exitPay₁ (t / 8) (t / 2) M M₀ 0)
        (exitPay₂ (t / 2) 0) s₁ s₂ ∧ ¬ WeaklyDominated (bcGame Bool
          (exitPay₁ (t / 8) (t / 2) M M₀ 0) (exitPay₂ (t / 2) 0)) 1 s₂) ↔
        s₁ = false ∧ s₂ = true := by
  obtain ⟨hN, h1, h2⟩ := mp_nash (c := c) ht
  obtain ⟨hWD, hU⟩ := exit_game (M := M) (M₀ := M₀) (by linarith : t / 8 < t / 2)
    (by linarith : 0 < t / 2)
  exact ⟨fun p q => (mpLeft_eq ht p q).2, hN, h1, by positivity, h2, (eq_7_1 ht).2.1,
    (eq_7_2 ht).2.2.1, (eq_7_2 ht).2.2.2, by ring, hWD, hU⟩

open MWG.SimultaneousMoveGames MWG.MarketPower in
/-- **Footnote 92** (Tirole, p. 350). Firm 2 guarantees itself zero by charging `c`, whatever
firm 1 does. If an exit recoups part `ρ > 0` of the building cost, exiting is no longer weakly
dominated for firm 2, but firm 1 still gains more by exiting than firm 2 (`t/2 + ρ − t/8 > ρ`).
(The mixed-strategy war of attrition that results is OPEN.) -/
theorem footnote_8_92 {t c M M₀ ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) :
    (∀ a, mpProfit₂ t c c a = 0) ∧
      ¬ WeaklyDominated (bcGame Bool (exitPay₁ (t / 8) (t / 2) M M₀ ρ) (exitPay₂ (t / 2) ρ)) 1
        false ∧
      exitPay₂ (t / 2) ρ false true - exitPay₂ (t / 2) ρ true true <
        exitPay₁ (t / 8) (t / 2) M M₀ ρ false true - exitPay₁ (t / 8) (t / 2) M M₀ ρ true true := by
  refine ⟨fun a => by simp [mpProfit₂], ?_, ?_⟩
  · rw [bcGame_weaklyDominated_one]
    rintro ⟨s', hall, r, hr⟩
    cases s'
    · exact lt_irrefl _ hr
    · have := hall true; simp [exitPay₂] at this; linarith
  · simp [exitPay₁, exitPay₂]; linarith

/-- Firm 1's payoff if it builds the right-end store at `t₁ < T`, firm 2 enters there at `T`
and firm 1 then exits immediately (Tirole, p. 350): monopoly flows `Π₀ᵐ`, then `Π₁ᵐ` until `T`,
then the duopoly flow `2Πᵈ` from its left store. -/
noncomputable def ppBuildExit (r T f P0 P1 Pd t₁ : ℝ) : ℝ :=
  pvFlow r 0 t₁ P0 + pvFlow r t₁ T P1 + pvTail r T (2 * Pd) - f * Real.exp (-r * t₁)

/-- **Claim** (Tirole, §8.6.2.2, p. 350). Since firm 2 kicks firm 1 out of the right end
immediately if both are there, firm 1 never builds there: building at any `t₁ < T` and being
entered (and exiting) at `T` is worse than never building (`F₁(T)`), when `Π₁ᵐ − Π₀ᵐ < rf`;
and firm 2's best entry date is `T` (`claim_8_6_r`). No preemption occurs. -/
theorem claim_8_6_y {r T f P0 P1 Pd : ℝ} (hr : 0 < r) (hP : P0 < P1) (hP10 : P1 - P0 < r * f)
    (hf1 : Pd / r < f) (hf2 : f < 2 * Pd / r) :
    (∀ t₁, t₁ < T → ppBuildExit r T f P0 P1 Pd t₁ < ppF₁ r T P0 Pd T) ∧
      ∀ t₁, t₁ ≠ T → ppL₂ r T f Pd t₁ < ppL₂ r T f Pd T := by
  refine ⟨fun t₁ ht => ?_, (claim_8_6_r hr hf1 hf2).2.2⟩
  have hE := Real.exp_pos (-r * t₁)
  have hET := Real.exp_pos (-r * T)
  have key : ppBuildExit r T f P0 P1 Pd t₁ - ppF₁ r T P0 Pd T =
      ((P1 - P0) * (Real.exp (-r * t₁) - Real.exp (-r * T)) - r * f * Real.exp (-r * t₁)) / r := by
    rw [ppBuildExit, ppF₁_of_ge hr le_rfl, pvFlow_eq hr.ne', pvFlow_eq hr.ne', pvTail_eq hr,
      mul_zero, Real.exp_zero]
    field_simp
    ring
  have : (P1 - P0) * (Real.exp (-r * t₁) - Real.exp (-r * T)) - r * f * Real.exp (-r * t₁) < 0 := by
    nlinarith [mul_pos (sub_pos.2 hP) hET, mul_lt_mul_of_pos_right hP10 hE]
  have := div_neg_of_neg_of_pos this hr
  linarith

/-! ## Exercise 8.10 (p. 350; Answer p. 355) -/

open TIO.ProductDifferentiation in
/-- **Exercise 8.10 (i)** (Tirole, p. 350), via Ch 7's `claim_7_1_a`. A consumer at `x` prefers
the apple (`s̄ − tx² − p₁`) to the orange (`s̄ − t(1 − x)² − p₂`) iff `p₁ + tx² ≤ p₂ + t(1 − x)²`;
the indifferent consumer is `x = (p₂ − p₁ + t)/2t`, and for `|p₂ − p₁| ≤ t` the (covered-market)
demands are `D₁ = (p₂ − p₁ + t)/2t`, `D₂ = (p₁ − p₂ + t)/2t`. -/
theorem exercise_8_10_i {t p₁ p₂ : ℝ} (ht : 0 < t) :
    (∀ x, p₁ + t * x ^ 2 = p₂ + t * (1 - x) ^ 2 ↔ x = (p₂ - p₁ + t) / (2 * t)) ∧
      (p₂ - p₁ ≤ t → p₁ - p₂ ≤ t →
        coveredDemand (quadCost t p₁ 0) (quadCost t p₂ 1) = (p₂ - p₁ + t) / (2 * t) ∧
          coveredDemand (quadCost t p₂ 1) (quadCost t p₁ 0) = (p₁ - p₂ + t) / (2 * t)) :=
  claim_7_1_a ht

open TIO.ProductDifferentiation in
/-- **Exercise 8.10 (ii)** (Tirole, p. 350), via Ch 7's (7.1)–(7.2): the unique Bertrand
equilibrium is `p₁ = p₂ = c + t`, with profits `t/2` each. -/
theorem exercise_8_10_ii {t c : ℝ} (ht : 0 < t) :
    ShortRunPriceCompetition.IsNashPair (quadProfit₁ t c 0 0) (quadProfit₂ t c 0 0)
        (c + t) (c + t) ∧
      (∀ p₁ p₂, ShortRunPriceCompetition.IsNashPair (quadProfit₁ t c 0 0) (quadProfit₂ t c 0 0)
        p₁ p₂ → p₁ = c + t ∧ p₂ = c + t) ∧
      quadProfit₁ t c 0 0 (c + t) (c + t) = t / 2 ∧ quadProfit₂ t c 0 0 (c + t) (c + t) = t / 2 :=
  ⟨(eq_7_1 ht).1, fun p₁ p₂ h => (eq_7_1 ht).2.2 p₁ p₂ (Or.inl h), (eq_7_2 ht).1,
    (eq_7_2 ht).2.1⟩

open TIO.ProductDifferentiation in
/-- **Exercise 8.10 (iii)** (Tirole, p. 350; Answer p. 355). Firm 1 sells apples and oranges,
firm 2 oranges. In the Bertrand equilibrium the orange price is `c`, the apple price
`p₁ = c + t/2` (global best response to the residual demand `(c + t − p₁)/2t`), and firm 1's
profit is `Π¹ = t/8`, a quarter of the `t/2` of (ii): competition in oranges drives their price
down to cost, which lowers the residual demand for apples. -/
theorem exercise_8_10_iii {t c : ℝ} (ht : 0 < t) :
    (∀ p q, mpLeft t p q = coveredDemand (quadCost t p 0) (quadCost t q 1)) ∧
      ShortRunPriceCompetition.IsNashPair (mpProfit₁ t c) (mpProfit₂ t c) (c + t / 2, c) c ∧
      mpProfit₁ t c (c + t / 2, c) c = t / 8 ∧ mpProfit₂ t c c (c + t / 2, c) = 0 ∧
      quadProfit₁ t c 0 0 (c + t) (c + t) = 4 * mpProfit₁ t c (c + t / 2, c) c := by
  obtain ⟨hN, h1, h2⟩ := mp_nash (c := c) ht
  refine ⟨fun p q => (mpLeft_eq ht p q).1, hN, h1, h2, ?_⟩
  rw [(eq_7_2 ht).1, h1]; ring

open MWG.SimultaneousMoveGames MWG.MarketPower in
/-- **Exercise 8.10 (iv)** (Tirole, p. 350; Answer p. 355), present values at rate `r`. With
firm 1 in both markets and firm 2 in oranges, firm 1 gains `t/2 − t/8 = 3t/8` per unit of
time (`3t/8r` in present value) by exiting the orange market, firm 2 gains nothing by exiting;
exiting is weakly dominated for firm 2 and in the undominated equilibrium firm 1 exits.
Anticipating this, firm 2 enters the orange market even if firm 1 is in both markets as long
as its (sunk) entry cost `E` does not exceed the present value `t/2r` of its duopoly profit. -/
theorem exercise_8_10_iv {t r M M₀ : ℝ} (ht : 0 < t) (hr : 0 < r) :
    t / 2 - t / 8 = 3 * t / 8 ∧ pvTail r 0 (3 * t / 8) = 3 * t / (8 * r) ∧
      exitPay₂ (t / 2) 0 false true - exitPay₂ (t / 2) 0 true true = 0 ∧
      WeaklyDominated (bcGame Bool (exitPay₁ (t / 8) (t / 2) M M₀ 0) (exitPay₂ (t / 2) 0)) 1
        false ∧
      (∀ s₁ s₂, (ShortRunPriceCompetition.IsNashPair (exitPay₁ (t / 8) (t / 2) M M₀ 0)
        (exitPay₂ (t / 2) 0) s₁ s₂ ∧ ¬ WeaklyDominated (bcGame Bool
          (exitPay₁ (t / 8) (t / 2) M M₀ 0) (exitPay₂ (t / 2) 0)) 1 s₂) ↔
        s₁ = false ∧ s₂ = true) ∧
      ∀ E, 0 ≤ pvTail r 0 (t / 2) - E ↔ E ≤ t / (2 * r) := by
  obtain ⟨hWD, hU⟩ := exit_game (M := M) (M₀ := M₀) (by linarith : t / 8 < t / 2)
    (by linarith : 0 < t / 2)
  have hpv : ∀ P, pvTail r 0 P = P / r := fun P => by
    rw [pvTail_eq hr, mul_zero, Real.exp_zero, mul_one]
  refine ⟨by ring, by rw [hpv]; field_simp, by simp [exitPay₂], hWD, hU, fun E => ?_⟩
  rw [hpv, show t / 2 / r = t / (2 * r) by field_simp]
  constructor <;> intro h <;> linarith

/-- **Exercise 8.10 (iv), printed answer** (Tirole, p. 355): "as long as the entry cost does not
exceed `t/2`" compares the sunk (stock) entry cost with a flow profit. Read literally it is
wrong: with `r = 2`, `t = 1` an entry cost `E = 2/5 ≤ t/2` exceeds the present value `1/4` of
the entrant's duopoly profit. -/
theorem exercise_8_10_iv_printed_false :
    (2 : ℝ) / 5 ≤ 1 / 2 ∧ pvTail 2 0 (1 / 2) - 2 / 5 < 0 := by
  rw [pvTail_eq two_pos, mul_zero, Real.exp_zero]
  norm_num

/-! ## Do monopolies persist? (§8.6.2.3, pp. 350–352) -/

open TIO.ShortRunPriceCompetition in
/-- Linear Cournot duopoly `P = a − Q`, constant unit costs: the equilibrium
`qᵢ = (a − 2cᵢ + cⱼ)/3` (global best responses) with profits `qᵢ²`. -/
theorem pp_cournot_lin {a c₁ c₂ : ℝ} (h1 : 0 ≤ a - 2 * c₁ + c₂) (h2 : 0 ≤ a - 2 * c₂ + c₁) :
    IsCourEqm (fun Q => a - Q) (fun q => c₁ * q) (fun q => c₂ * q)
        ((a - 2 * c₁ + c₂) / 3) ((a - 2 * c₂ + c₁) / 3) ∧
      courProfit (fun Q => a - Q) (fun q => c₁ * q) ((a - 2 * c₁ + c₂) / 3)
        ((a - 2 * c₂ + c₁) / 3) = ((a - 2 * c₁ + c₂) / 3) ^ 2 ∧
      courProfit (fun Q => a - Q) (fun q => c₂ * q) ((a - 2 * c₂ + c₁) / 3)
        ((a - 2 * c₁ + c₂) / 3) = ((a - 2 * c₂ + c₁) / 3) ^ 2 := by
  refine ⟨⟨⟨by linarith, fun y _ => ?_⟩, ⟨by linarith, fun y _ => ?_⟩⟩, ?_, ?_⟩ <;>
    simp only [courProfit]
  · nlinarith [sq_nonneg (y - (a - 2 * c₁ + c₂) / 3)]
  · nlinarith [sq_nonneg (y - (a - 2 * c₂ + c₁) / 3)]
  · ring
  · ring

open TIO.ShortRunPriceCompetition in
/-- **Footnote 93** (Tirole, p. 350), with the demand `P = 10 − Q` (our choice; the book gives
none). Initial Cournot duopoly with unit costs `1` (big firm) and `3` (small firm); a
technology with unit cost `2` would be used only by firm 2. Firm 1's stake in keeping it from
firm 2 (`(11/3)² − (10/3)² = 7/3`) is smaller than firm 2's gain from acquiring it
(`(7/3)² − (5/3)² = 8/3`): the big firm need not preempt. If instead firm 2 starts with a large
cost (`6`: it is inactive, firm 1 is an unconstrained monopolist earning `81/4`), firm 1's stake
`81/4 − 100/9` exceeds firm 2's gain `49/9`, as the monopoly profit exceeds the duopoly
industry profit (efficiency effect). -/
theorem footnote_8_93 :
    IsCourEqm (fun Q => 10 - Q) (fun q => q) (fun q => 3 * q) (11 / 3) (5 / 3) ∧
      IsCourEqm (fun Q => 10 - Q) (fun q => q) (fun q => 2 * q) (10 / 3) (7 / 3) ∧
      min (1 : ℝ) 2 = 1 ∧
      courProfit (fun Q => 10 - Q) (fun q => q) (11 / 3) (5 / 3) -
          courProfit (fun Q => 10 - Q) (fun q => q) (10 / 3) (7 / 3) = 7 / 3 ∧
      courProfit (fun Q => 10 - Q) (fun q => 2 * q) (7 / 3) (10 / 3) -
          courProfit (fun Q => 10 - Q) (fun q => 3 * q) (5 / 3) (11 / 3) = 8 / 3 ∧
      (7 : ℝ) / 3 < 8 / 3 ∧
      IsCourEqm (fun Q => 10 - Q) (fun q => q) (fun q => 6 * q) (9 / 2) 0 ∧
      courProfit (fun Q => 10 - Q) (fun q => q) (9 / 2) 0 = 81 / 4 ∧
      courProfit (fun Q => 10 - Q) (fun q => 2 * q) (7 / 3) (10 / 3) <
        courProfit (fun Q => 10 - Q) (fun q => q) (9 / 2) 0 -
          courProfit (fun Q => 10 - Q) (fun q => q) (10 / 3) (7 / 3) ∧
      courProfit (fun Q => 10 - Q) (fun q => q) (10 / 3) (7 / 3) +
          courProfit (fun Q => 10 - Q) (fun q => 2 * q) (7 / 3) (10 / 3) <
        courProfit (fun Q => 10 - Q) (fun q => q) (9 / 2) 0 := by
  have hA := pp_cournot_lin (a := 10) (c₁ := 1) (c₂ := 3) (by norm_num) (by norm_num)
  have hB := pp_cournot_lin (a := 10) (c₁ := 1) (c₂ := 2) (by norm_num) (by norm_num)
  norm_num at hA hB
  refine ⟨hA.1, hB.1, by norm_num, ?_, ?_, by norm_num, ⟨⟨by norm_num, fun y _ => ?_⟩,
    ⟨le_rfl, fun y hy => ?_⟩⟩, ?_, ?_, ?_⟩ <;> simp only [courProfit] <;> norm_num
  · nlinarith [sq_nonneg (y - 9 / 2)]
  · nlinarith

/-- Payoff in a simultaneous entry game (`true` = enter): `A` if entering alone, `B` if
neither enters, `C` if both enter, `D` if only the rival enters. -/
def entryPay (A B C D : ℝ) (e eo : Bool) : ℝ :=
  if e then (if eo then C else A) else (if eo then D else B)

/-- Expected payoff when the firm enters with probability `x` and its rival with
probability `y`. -/
def mixPay (u : Bool → Bool → ℝ) (x y : ℝ) : ℝ :=
  x * y * u true true + x * (1 - y) * u true false + (1 - x) * y * u false true +
    (1 - x) * (1 - y) * u false false

/-- A natural-monopoly entry game (each firm wants to enter iff the rival does not:
`Bᵢ < Aᵢ`, `Cᵢ < Dᵢ`) has exactly two pure-strategy Nash equilibria, one firm entering. -/
theorem entry_pure {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : ℝ} (h1 : B₁ < A₁) (h1' : C₁ < D₁) (h2 : B₂ < A₂)
    (h2' : C₂ < D₂) (e₁ e₂ : Bool) :
    ShortRunPriceCompetition.IsNashPair (entryPay A₁ B₁ C₁ D₁) (entryPay A₂ B₂ C₂ D₂) e₁ e₂ ↔
      (e₁ = true ∧ e₂ = false) ∨ (e₁ = false ∧ e₂ = true) := by
  constructor
  · rintro ⟨hn1, hn2⟩
    cases e₁ <;> cases e₂
    · have := hn1 true; simp [entryPay] at this; linarith
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · have := hn1 false; simp [entryPay] at this; linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨fun b => by cases b <;> simp [entryPay, h1.le],
        fun b => by cases b <;> simp [entryPay, h2'.le]⟩
    · exact ⟨fun b => by cases b <;> simp [entryPay, h1'.le],
        fun b => by cases b <;> simp [entryPay, h2.le]⟩

/-- In the same game the mixed strategies `x₁ = (A₂ − B₂)/((A₂ − B₂) + (D₂ − C₂))`,
`x₂ = (A₁ − B₁)/((A₁ − B₁) + (D₁ − C₁))` (entry probabilities in `(0, 1)`) form a Nash
equilibrium: each firm is indifferent between entering and not. -/
theorem entry_mixed {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : ℝ} (h1 : B₁ < A₁) (h1' : C₁ < D₁)
    (h2 : B₂ < A₂) (h2' : C₂ < D₂) :
    0 < (A₂ - B₂) / ((A₂ - B₂) + (D₂ - C₂)) ∧ (A₂ - B₂) / ((A₂ - B₂) + (D₂ - C₂)) < 1 ∧
      0 < (A₁ - B₁) / ((A₁ - B₁) + (D₁ - C₁)) ∧ (A₁ - B₁) / ((A₁ - B₁) + (D₁ - C₁)) < 1 ∧
      (∀ y, mixPay (entryPay A₁ B₁ C₁ D₁) y ((A₁ - B₁) / ((A₁ - B₁) + (D₁ - C₁))) =
        mixPay (entryPay A₁ B₁ C₁ D₁) ((A₂ - B₂) / ((A₂ - B₂) + (D₂ - C₂)))
          ((A₁ - B₁) / ((A₁ - B₁) + (D₁ - C₁)))) ∧
      ∀ y, mixPay (entryPay A₂ B₂ C₂ D₂) y ((A₂ - B₂) / ((A₂ - B₂) + (D₂ - C₂))) =
        mixPay (entryPay A₂ B₂ C₂ D₂) ((A₁ - B₁) / ((A₁ - B₁) + (D₁ - C₁)))
          ((A₂ - B₂) / ((A₂ - B₂) + (D₂ - C₂))) := by
  have k : ∀ A B C D : ℝ, B < A → C < D → ∀ y y',
      mixPay (entryPay A B C D) y ((A - B) / ((A - B) + (D - C))) =
        mixPay (entryPay A B C D) y' ((A - B) / ((A - B) + (D - C))) := by
    intro A B C D h h' y y'
    have hne : (A - B) + (D - C) ≠ 0 := by linarith
    simp only [mixPay, entryPay]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    field_simp
    ring
  have u : ∀ a b : ℝ, 0 < a → 0 < b → 0 < a / (a + b) ∧ a / (a + b) < 1 := fun a b ha hb =>
    ⟨div_pos ha (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  obtain ⟨u1, u2⟩ := u (A₂ - B₂) (D₂ - C₂) (by linarith) (by linarith)
  obtain ⟨u3, u4⟩ := u (A₁ - B₁) (D₁ - C₁) (by linarith) (by linarith)
  exact ⟨u1, u2, u3, u4, fun y => k _ _ _ _ h1 h1' y _, fun y => k _ _ _ _ h2 h2' y _⟩

/-- **Claim** (Tirole, §8.6.2.3, p. 351), simultaneous entry into the right end of the linear
city (one-shot, stationary flows after the doubling, present values at rate `r`): firm 1 earns
`2Π₁ᵐ/r − f` entering alone, `2Π₀ᵐ/r` if nobody enters, `2(t/8)/r − f` if both enter (Bertrand
at the right end) and `2Πᵈ/r` if only firm 2 enters; firm 2 earns `2Πᵈ/r − f`, `0`, `−f`, `0`.
With `Π₁ᵐ − Π₀ᵐ = Πᵈ = t/2` and `0 < f < 2Πᵈ/r` there are exactly two pure-strategy
equilibria: the incumbent alone builds (monopoly persists), or the entrant alone builds. -/
theorem claim_8_6_z {sbar t r f : ℝ} (hr : 0 < r) (hf : 0 < f) (hf2 : f < 2 * (t / 2) / r)
    (e₁ e₂ : Bool) :
    ShortRunPriceCompetition.IsNashPair
      (entryPay (2 * (sbar - t / 2) / r - f) (2 * (sbar - t) / r) (2 * (t / 8) / r - f)
        (2 * (t / 2) / r))
      (entryPay (2 * (t / 2) / r - f) 0 (-f) 0) e₁ e₂ ↔
      (e₁ = true ∧ e₂ = false) ∨ (e₁ = false ∧ e₂ = true) := by
  have ht : 0 < t := by
    by_contra h
    have : 2 * (t / 2) / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le
    linarith
  apply entry_pure
  · have : 2 * (sbar - t / 2) / r - 2 * (sbar - t) / r = 2 * (t / 2) / r := by field_simp; ring
    linarith
  · have : 2 * (t / 8) / r < 2 * (t / 2) / r := div_lt_div_of_pos_right (by linarith) hr
    linarith
  · linarith
  · linarith

/-- **Footnote 95** (Tirole, p. 351). In the same simultaneous-entry game there is a third,
mixed-strategy equilibrium in which both firms are indifferent between entering and not. -/
theorem footnote_8_95 {sbar t r f : ℝ} (hr : 0 < r) (hf : 0 < f) (hf2 : f < 2 * (t / 2) / r) :
    ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < 1 ∧ 0 < x₂ ∧ x₂ < 1 ∧
      (∀ y, mixPay (entryPay (2 * (sbar - t / 2) / r - f) (2 * (sbar - t) / r)
        (2 * (t / 8) / r - f) (2 * (t / 2) / r)) y x₂ =
        mixPay (entryPay (2 * (sbar - t / 2) / r - f) (2 * (sbar - t) / r)
          (2 * (t / 8) / r - f) (2 * (t / 2) / r)) x₁ x₂) ∧
      ∀ y, mixPay (entryPay (2 * (t / 2) / r - f) 0 (-f) 0) y x₁ =
        mixPay (entryPay (2 * (t / 2) / r - f) 0 (-f) 0) x₂ x₁ := by
  have ht : 0 < t := by
    by_contra h
    have : 2 * (t / 2) / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le
    linarith
  have h1 : 2 * (sbar - t) / r < 2 * (sbar - t / 2) / r - f := by
    have : 2 * (sbar - t / 2) / r - 2 * (sbar - t) / r = 2 * (t / 2) / r := by field_simp; ring
    linarith
  have h1' : 2 * (t / 8) / r - f < 2 * (t / 2) / r := by
    have : 2 * (t / 8) / r < 2 * (t / 2) / r := div_lt_div_of_pos_right (by linarith) hr
    linarith
  obtain ⟨a, b, c, d, e, g⟩ := entry_mixed h1 h1' (by linarith : (0 : ℝ) < 2 * (t / 2) / r - f)
    (by linarith : -f < 0)
  exact ⟨_, _, a, b, c, d, e, g⟩

/-- **Claim** (Tirole, §8.6.2.3, p. 352), incomplete information, in a two-type version. The
entrant's building cost is `f_L` or `f_H > f_L` (its private information); its indifference
dates satisfy `T₂(f_L) < T₂(f_H) < T`. The incumbent (cost `f`, `Π₁ᵐ − Π₀ᵐ < rf`) either
preempts at `T₂(f_L)` for sure, or waits until `T₂(f_H)`, being preempted at `T₂(f_L)` by a
low-cost entrant (probability `1 − q`). If the probability `q` of a high cost is close enough to
`1` (but below `1`), waiting is strictly better: the monopoly does not persist with
probability `1 − q > 0`. -/
theorem claim_8_6_aa {r T f P0 P1 Pd fL fH : ℝ} (hr : 0 < r) (hPd : 0 < Pd)
    (hfL0 : Pd * (1 + Real.exp (-r * T)) / r < fL) (hLH : fL < fH) (hfH2 : fH < 2 * Pd / r)
    (hP10 : P1 - P0 < r * f) :
    0 < ppT₂ r T fL Pd ∧ ppT₂ r T fL Pd < ppT₂ r T fH Pd ∧ ppT₂ r T fH Pd < T ∧
      ∃ qbar < 1, ∀ q, qbar < q → q ≤ 1 →
        ppL₁ r T f P0 P1 (ppT₂ r T fL Pd) <
          q * ppL₁ r T f P0 P1 (ppT₂ r T fH Pd) +
            (1 - q) * ppF₁ r T P0 Pd (ppT₂ r T fL Pd) := by
  have h0 := pp_rf0 hr hfL0
  have hfL : Pd < r * fL := by nlinarith [Real.exp_pos (-r * T)]
  have hfH : Pd < r * fH := by nlinarith
  have hpos := ppT₂_pos hr hPd h0
  have hHT := ppT₂_lt (T := T) hr hPd hfH (pp_rf2 hr hfH2)
  have hLH' : ppT₂ r T fL Pd < ppT₂ r T fH Pd := by
    rw [← pp_exp_lt_iff hr, ppT₂_spec hr hPd hfH, ppT₂_spec hr hPd hfL]
    exact div_lt_div_of_pos_left (mul_pos hPd (Real.exp_pos _)) (by linarith) (by nlinarith)
  refine ⟨hpos, hLH', hHT, ?_⟩
  set a := ppL₁ r T f P0 P1 (ppT₂ r T fL Pd)
  set b := ppL₁ r T f P0 P1 (ppT₂ r T fH Pd)
  set c := ppF₁ r T P0 Pd (ppT₂ r T fL Pd)
  have hab : a < b := (claim_8_6_t hr hP10).1 (Set.mem_Iic.2 (by linarith))
    (Set.mem_Iic.2 hHT.le) hLH'
  have hden : 0 < |b - c| + 1 := by positivity
  refine ⟨1 - (b - a) / (|b - c| + 1), by linarith [div_pos (by linarith : 0 < b - a) hden],
    fun q hq hq1 => ?_⟩
  set δ := 1 - q
  have hδ0 : 0 ≤ δ := by linarith
  have hδ : δ * (|b - c| + 1) < b - a := by
    have : δ < (b - a) / (|b - c| + 1) := by linarith
    rwa [lt_div_iff₀ hden] at this
  have h1 : δ * (b - c) ≤ δ * |b - c| := mul_le_mul_of_nonneg_left (le_abs_self _) hδ0
  have h2 : q * b + (1 - q) * c = b - δ * (b - c) := by ring
  rw [h2]
  nlinarith

/-- The hypotheses of `claim_8_6_u` (and `claim_8_6_w`) hold together in the unit-demand
example: `s̄ = 3`, `t = 1` (`Π₀ᵐ = 2`, `Π₁ᵐ = 5/2`, `Πᵈ = 1/2`), `r = 1`, `T = log 2`,
`f = 9/10`. -/
theorem claim_8_6_u_instance :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (9 : ℝ) / 10 < 2 * (1 / 2) / 1 ∧
      1 / 2 * (1 + Real.exp (-1 * Real.log 2)) / 1 < (9 : ℝ) / 10 ∧
      2 * (1 / 2 : ℝ) < 3 - 1 / 2 ∧ (3 - 1 / 2) - (3 - 1 : ℝ) < 1 * (9 / 10) := by
  have h2 : Real.exp (-1 * Real.log 2) = 1 / 2 := by
    rw [neg_one_mul, Real.exp_neg, Real.exp_log two_pos]; norm_num
  rw [h2]
  norm_num

end TIO.EntryAccommodationExit
