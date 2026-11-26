/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOEntryAccommodationExit.Preemption
import TIOShortRunPriceCompetition.BertrandParadox
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The value of innovation

Tirole, Chapter 10 introduction and §10.1 (pp. 389-394), equation (10.1), footnotes 1-7,
Exercises 10.1-10.4 and their Answers (pp. 415-416), Figure 10.3.

A process innovation lowers the constant unit cost from `c̄` (`ch`) to `c̲ < c̄` (`cl`); demand is
`D(p)`, the interest rate `r > 0`, and flows are discounted as `∫₀^∞ e^{−rt}(·) dt`
(Ch 8's `pvTail`).

* **Social planner** (§10.1.1). Marginal-cost pricing maximises total surplus, the flow gain
  is `vˢ = ∫_{c̲}^{c̄} D` and `Vˢ = vˢ/r` (`claim_10_1_a`, `claim_10_1_b`).
* **Monopoly** (§10.1.2). A monopoly price function `pᵐ` (`IsMonoPriceFn`, bridged to Ch 1's
  `IsMonopolyPrice`), the envelope theorem `dΠᵐ/dc = −D(pᵐ(c))` in Tirole's chain-rule form
  (`claim_10_1_c`) and in Danskin form without differentiability of `pᵐ`
  (`claim_10_1_c_danskin`), `Vᵐ = (1/r)∫ D(pᵐ(c)) dc` (`claim_10_1_d`), `Vᵐ < Vˢ`
  (`claim_10_1_e`).
* **Competition** (§10.1.3). Drastic and nondrastic innovations, footnote 5 (limit pricing at
  `c̄` under strict concavity; bridged to Ch 5's Bertrand openness problem), `Vᶜ`
  (`claim_10_1_f`), `Vᵐ < Vᶜ < Vˢ` (`claim_10_1_g`, `claim_10_1_h`, `exercise_10_1`,
  `claim_10_1_i`).
* **Exercises 10.2-10.4.** Welfare gains `Wᵐ`, `Wᶜ`; the linear-demand comparison with the
  exact threshold `x = 2A/(3b)`; Cournot with `n` firms; Nordhaus's optimal patent length.
* **Monopoly threatened by entry** (§10.1.4). (10.1) as a Prop (`EfficiencyEffect`), with
  instances for homogeneous Bertrand and linear Cournot and bridges to Ch 8's efficiency
  effect; `Vᵐ ≥ Vᶜ` (`claim_10_1_l`) and the Gilbert-Newbery auction; patent shelving.

Departures (see the corrections file): strict comparisons need strictly decreasing demand on
the relevant ranges (and `Πᵐ(c̄) > 0` for Exercise 10.1); `pᵐ(c̲) < pᵐ(c̄)` is derived from the
first-order condition; the Answer to Exercise 10.2's "this implies `Wᵐ > Wᶜ`" is replaced by the
level comparison with its exact region; the drastic case of p. 393 holds for `pᵐ(c̲) ≤ c̄`.
-/

namespace TIO.ResearchDevelopment

open TIO.EntryAccommodationExit

/-! ### Discounting (p. 391, footnote 4) -/

/-- The present value `∫₀^∞ e^{−rt} v dt` of a constant flow `v` is `v/r`. -/
theorem vi_pvTail_zero {r : ℝ} (hr : 0 < r) (v : ℝ) : pvTail r 0 v = v / r := by
  rw [pvTail_eq hr, mul_zero, Real.exp_zero, mul_one]

/-- **Footnote 4** (Tirole, p. 390). A patent of limited duration `T` (or an innovation that
becomes obsolete at `T`) is "treated similarly": the present value of a flow `v` received on
`[0, T]` is `(1 − e^{−rT}) v / r`, a common positive multiple of `v` for `T > 0`, so every
comparison between flows (hence between the values `Vˢ`, `Vᵐ`, `Vᶜ`) is unchanged. -/
theorem footnote_10_4 {r T : ℝ} (hr : 0 < r) (hT : 0 < T) :
    (∀ v, pvFlow r 0 T v = (1 - Real.exp (-r * T)) * v / r) ∧ 0 < (1 - Real.exp (-r * T)) / r ∧
      ∀ v w, (pvFlow r 0 T v < pvFlow r 0 T w ↔ v < w) := by
  have hE : Real.exp (-r * T) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hform : ∀ v, pvFlow r 0 T v = (1 - Real.exp (-r * T)) * v / r := fun v => by
    rw [pvFlow_eq hr.ne', mul_zero, Real.exp_zero]; ring
  have hk : 0 < (1 - Real.exp (-r * T)) / r := div_pos (by linarith) hr
  refine ⟨hform, hk, fun v w => ?_⟩
  rw [hform, hform, mul_div_right_comm, mul_div_right_comm (1 - _) w]
  exact mul_lt_mul_iff_of_pos_left hk

/-! ### §10.1.1 The social planner (p. 391) -/

/-- Constants are interval integrable for Lebesgue measure. -/
theorem vi_iic (a b k : ℝ) : IntervalIntegrable (fun _ => k) MeasureTheory.volume a b :=
  intervalIntegrable_const

/-- The planner's flow gain `vˢ = ∫_{c̲}^{c̄} D(c) dc` (Tirole, p. 391). -/
noncomputable def viSocialFlow (D : ℝ → ℝ) (cl ch : ℝ) : ℝ := ∫ c in cl..ch, D c

/-- The social value of the innovation `Vˢ = vˢ/r` (Tirole, p. 391). -/
noncomputable def viValueSocial (r : ℝ) (D : ℝ → ℝ) (cl ch : ℝ) : ℝ := viSocialFlow D cl ch / r

/-- The rectangle below a strictly decreasing curve: `(b − a) D(b) < ∫ₐᵇ D` for `a < b`. -/
theorem vi_rect_lt_integral {D : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hD : StrictAntiOn D (Set.Icc a b)) : (b - a) * D b < ∫ x in a..b, D x := by
  set m := (a + b) / 2 with hm
  have ham : a < m := by rw [hm]; linarith
  have hmb : m < b := by rw [hm]; linarith
  have hanti : AntitoneOn D (Set.Icc a b) := hD.antitoneOn
  have hint : ∀ u v, a ≤ u → u ≤ v → v ≤ b → IntervalIntegrable D MeasureTheory.volume u v :=
    fun u v hu huv hv => by
      apply AntitoneOn.intervalIntegrable
      rw [Set.uIcc_of_le huv]
      exact hanti.mono (Set.Icc_subset_Icc hu hv)
  have h1 : (m - a) * D m ≤ ∫ x in a..m, D x := by
    have := intervalIntegral.integral_mono_on ham.le (vi_iic _ _ _)
      (hint a m le_rfl ham.le hmb.le) (fun x hx =>
        hanti ⟨hx.1, by linarith [hx.2]⟩ ⟨ham.le, hmb.le⟩ hx.2)
    rwa [intervalIntegral.integral_const, smul_eq_mul] at this
  have h2 : (b - m) * D b ≤ ∫ x in m..b, D x := by
    have := intervalIntegral.integral_mono_on hmb.le (vi_iic _ _ _)
      (hint m b ham.le hmb.le le_rfl) (fun x hx =>
        hanti ⟨by linarith [hx.1], hx.2⟩ ⟨hab.le, le_rfl⟩ hx.2)
    rwa [intervalIntegral.integral_const, smul_eq_mul] at this
  have h3 : D b < D m := hD ⟨ham.le, hmb.le⟩ ⟨hab.le, le_rfl⟩ hmb
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint a m le_rfl ham.le hmb.le)
    (hint m b ham.le hmb.le le_rfl)]
  nlinarith

/-- Under nonincreasing demand, `(p − c) D(p) ≤ ∫_c^p D` for every price `p` (both orders). -/
theorem vi_rect_le_integral {D : ℝ → ℝ} (hD : Antitone D) (c p : ℝ) :
    (p - c) * D p ≤ ∫ x in c..p, D x := by
  rcases le_total c p with h | h
  · have := intervalIntegral.integral_mono_on h (vi_iic _ _ _)
      (hD.intervalIntegrable (a := c) (b := p)) (fun x hx => hD hx.2)
    rwa [intervalIntegral.integral_const, smul_eq_mul] at this
  · have := intervalIntegral.integral_mono_on h (hD.intervalIntegrable (a := p) (b := c))
      (vi_iic _ _ _) (fun x hx => hD hx.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    rw [intervalIntegral.integral_symm]
    linarith

/-- **Claim** (Tirole, §10.1.1, p. 391). (i) The planner prices at marginal cost: with
nonincreasing demand, the total surplus `∫_p^P D + (p − c) D(p)` at price `p` (consumer surplus
up to a reference price `P` plus profit) is maximal at `p = c`. (ii) The flow gain from lowering
the price from `c̄` to `c̲` is the consumer-surplus difference `vˢ = ∫_{c̲}^{c̄} D(c) dc`. -/
theorem claim_10_1_a {D : ℝ → ℝ} (hD : Antitone D) (P : ℝ) :
    (∀ c p, (∫ x in p..P, D x) + (p - c) * D p ≤ ∫ x in c..P, D x) ∧
      ∀ cl ch, (∫ x in cl..P, D x) - (∫ x in ch..P, D x) = viSocialFlow D cl ch := by
  have hi : ∀ u v, IntervalIntegrable D MeasureTheory.volume u v := fun u v =>
    hD.intervalIntegrable
  refine ⟨fun c p => ?_, fun cl ch => ?_⟩
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hi c p) (hi p P)]
    linarith [vi_rect_le_integral hD c p]
  · rw [viSocialFlow, ← intervalIntegral.integral_add_adjacent_intervals (hi cl ch) (hi ch P)]
    ring

/-- **Claim** (Tirole, §10.1.1, p. 391): `Vˢ = ∫₀^∞ e^{−rt} vˢ dt = (1/r)∫_{c̲}^{c̄} D(c) dc`. -/
theorem claim_10_1_b {r : ℝ} (hr : 0 < r) (D : ℝ → ℝ) (cl ch : ℝ) :
    pvTail r 0 (viSocialFlow D cl ch) = viValueSocial r D cl ch ∧
      viValueSocial r D cl ch = (1 / r) * ∫ c in cl..ch, D c := by
  refine ⟨vi_pvTail_zero hr _, ?_⟩
  rw [viValueSocial, viSocialFlow]; ring

/-! ### §10.1.2 Monopoly (p. 391) -/

/-- `pᵐ` is a monopoly price function: for every unit cost `c`, `pᵐ(c)` maximises
`(p − c) D(p)` over all prices (Tirole, §10.1.2, p. 391). -/
def IsMonoPriceFn (D pm : ℝ → ℝ) : Prop :=
  ∀ c p, (p - c) * D p ≤ (pm c - c) * D (pm c)

/-- The monopoly profit per unit of time `Πᵐ(c) = (pᵐ(c) − c) D(pᵐ(c))`. -/
def viMonoProfit (D pm : ℝ → ℝ) (c : ℝ) : ℝ := (pm c - c) * D (pm c)

/-- The monopolist's incentive to innovate `Vᵐ = [Πᵐ(c̲) − Πᵐ(c̄)]/r` (Tirole, p. 391). -/
noncomputable def viValueMonopoly (r : ℝ) (D pm : ℝ → ℝ) (cl ch : ℝ) : ℝ :=
  (viMonoProfit D pm cl - viMonoProfit D pm ch) / r

open TIO.Monopoly in
/-- Bridge to Ch 1: for a unit cost `c > 0` and nonnegative demand, Ch 1's monopoly price for the
cost `C(q) = cq` (optimal among positive prices) maximises `(p − c) D(p)` over all prices. -/
theorem vi_isMonopolyPrice_iff {D : ℝ → ℝ} (hnn : ∀ p, 0 ≤ D p) {c pm : ℝ} (hc : 0 < c) :
    IsMonopolyPrice D (fun q => c * q) pm ↔ 0 < pm ∧ ∀ p, (p - c) * D p ≤ (pm - c) * D pm := by
  have he : ∀ p, priceProfit D (fun q => c * q) p = (p - c) * D p := fun p => by
    unfold priceProfit; ring
  constructor
  · rintro ⟨hpm, h⟩
    refine ⟨hpm, fun p => ?_⟩
    rcases le_or_gt p 0 with hp | hp
    · have h1 := h c hc
      rw [he, he, sub_self, zero_mul] at h1
      have : (p - c) * D p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (hnn p)
      linarith
    · have := h p hp
      rwa [he, he] at this
  · rintro ⟨hpm, h⟩
    exact ⟨hpm, fun p _ => by rw [he, he]; exact h p⟩

/-- The linear demand `D(p) = a − bp` (Tirole's hint to Exercise 10.2 and Exercise 10.3). -/
def viLinD (a b : ℝ) (p : ℝ) : ℝ := a - b * p

/-- The linear monopoly price `pᵐ(c) = (a + bc)/(2b)` (Tirole, p. 415). -/
noncomputable def viLinPm (a b : ℝ) (c : ℝ) : ℝ := (a + b * c) / (2 * b)

/-- With `D(p) = a − bp`, `b > 0`, the monopoly price is `(a + bc)/(2b)` and the monopoly profit
is `(a − bc)²/(4b)`. -/
theorem vi_lin_isMonoPriceFn {a b : ℝ} (hb : 0 < b) :
    IsMonoPriceFn (viLinD a b) (viLinPm a b) ∧
      ∀ c, viMonoProfit (viLinD a b) (viLinPm a b) c = (a - b * c) ^ 2 / (4 * b) := by
  have hprof : ∀ c, viMonoProfit (viLinD a b) (viLinPm a b) c = (a - b * c) ^ 2 / (4 * b) :=
    fun c => by unfold viMonoProfit viLinD viLinPm; field_simp; ring
  refine ⟨fun c p => ?_, hprof⟩
  have := hprof c
  unfold viMonoProfit at this
  rw [this]
  unfold viLinD
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2 * b * p - a - b * c)]

/-- Revealed preference: `c ↦ D(pᵐ(c))` is nonincreasing (Tirole, Ch 1, (1.2)-(1.4)). -/
theorem vi_demand_pm_antitone {D pm : ℝ → ℝ} (hm : IsMonoPriceFn D pm) :
    Antitone fun c => D (pm c) := by
  intro c c' hcc
  have h1 := hm c (pm c')
  have h2 := hm c' (pm c)
  rcases hcc.lt_or_eq with h | rfl
  · nlinarith
  · exact le_rfl

/-- Danskin inequality: `Πᵐ(c') ≥ Πᵐ(c) − (c' − c) D(pᵐ(c))` (charge `pᵐ(c)` at cost `c'`). -/
theorem vi_danskin {D pm : ℝ → ℝ} (hm : IsMonoPriceFn D pm) (c c' : ℝ) :
    viMonoProfit D pm c - (c' - c) * D (pm c) ≤ viMonoProfit D pm c' := by
  have := hm c' (pm c)
  unfold viMonoProfit
  linarith

/-- The monopoly profit is nonincreasing in the unit cost when `D(pᵐ(c)) ≥ 0`. -/
theorem vi_monoProfit_anti {D pm : ℝ → ℝ} (hm : IsMonoPriceFn D pm) {c c' : ℝ} (h : c ≤ c')
    (hnn : 0 ≤ D (pm c')) : viMonoProfit D pm c' ≤ viMonoProfit D pm c := by
  have := vi_danskin hm c' c
  nlinarith

/-- First-order condition at a monopoly price: `D(pᵐ) + (pᵐ − c) D'(pᵐ) = 0`. -/
theorem vi_foc {D pm : ℝ → ℝ} (hm : IsMonoPriceFn D pm) {c D' : ℝ}
    (hD : HasDerivAt D D' (pm c)) : D (pm c) + (pm c - c) * D' = 0 := by
  have hmax : IsLocalMax (fun p => (p - c) * D p) (pm c) :=
    Filter.Eventually.of_forall fun p => hm c p
  have hd : HasDerivAt (fun p => (p - c) * D p) (1 * D (pm c) + (pm c - c) * D') (pm c) :=
    ((hasDerivAt_id (pm c)).sub_const c).mul hD
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-- **Claim** (Tirole, §10.1.2, p. 391), the envelope theorem in Tirole's form:
`dΠᵐ/dc = (∂Πᵐ/∂p)(dpᵐ/dc) + ∂Πᵐ/∂c = ∂Πᵐ/∂c = −D(pᵐ(c))`, for `pᵐ` differentiable at `c`,
`D` differentiable at `pᵐ(c)`, and the first-order condition `∂Πᵐ/∂p = 0` (which holds at any
monopoly price, `vi_foc`). -/
theorem claim_10_1_c {D pm : ℝ → ℝ} {c pm' D' : ℝ} (hpm : HasDerivAt pm pm' c)
    (hD : HasDerivAt D D' (pm c)) (hfoc : D (pm c) + (pm c - c) * D' = 0) :
    HasDerivAt (viMonoProfit D pm) (-D (pm c)) c := by
  have h2 : HasDerivAt (fun x => D (pm x)) (D' * pm') c := hD.comp c hpm
  have h1 : HasDerivAt (fun x => pm x - x) (pm' - 1) c := hpm.sub (hasDerivAt_id' c)
  have h := h1.mul h2
  exact h.congr_deriv (by linear_combination pm' * hfoc)

/-- **Claim** (Tirole, §10.1.2, p. 391), the envelope theorem without differentiability of `pᵐ`
(Danskin form): if `c ↦ D(pᵐ(c))` is continuous at `c`, then `dΠᵐ/dc = −D(pᵐ(c))`. -/
theorem claim_10_1_c_danskin {D pm : ℝ → ℝ} (hm : IsMonoPriceFn D pm) {c : ℝ}
    (hc : ContinuousAt (fun c => D (pm c)) c) :
    HasDerivAt (viMonoProfit D pm) (-D (pm c)) c := by
  rw [hasDerivAt_iff_tendsto_slope]
  rw [← tendsto_sub_nhds_zero_iff]
  have hg : Filter.Tendsto (fun x => |D (pm x) - D (pm c)|) (nhdsWithin c {c}ᶜ) (nhds 0) := by
    have := ((hc.tendsto.sub_const (D (pm c))).abs)
    rw [sub_self, abs_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hg
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : x - c ≠ 0 := sub_ne_zero.2 hx
  have e1 := vi_danskin hm c x
  have e2 := vi_danskin hm x c
  set e := viMonoProfit D pm x - viMonoProfit D pm c + (x - c) * D (pm c) with he
  have he0 : 0 ≤ e := by rw [he]; linarith
  have he1 : e ≤ (x - c) * (D (pm c) - D (pm x)) := by rw [he]; linarith
  have hslope : slope (viMonoProfit D pm) c x - -D (pm c) = e / (x - c) := by
    rw [slope_def_field, he]; field_simp; ring
  rw [hslope, Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.2 hx'), abs_of_nonneg he0,
    ← abs_mul]
  calc e ≤ (x - c) * (D (pm c) - D (pm x)) := he1
    _ ≤ |(x - c) * (D (pm c) - D (pm x))| := le_abs_self _
    _ = |(D (pm x) - D (pm c)) * (x - c)| := by rw [← abs_neg]; ring_nf

/-- **Claim** (Tirole, §10.1.2, p. 391): `Vᵐ = (1/r)[Πᵐ(c̲) − Πᵐ(c̄)] = (1/r)∫_{c̲}^{c̄}(−dΠᵐ/dc)dc
= (1/r)∫_{c̲}^{c̄} D(pᵐ(c)) dc`, also as the present value of the flow `Πᵐ(c̲) − Πᵐ(c̄)`, when
`c ↦ D(pᵐ(c))` is continuous on `[c̲, c̄]`. -/
theorem claim_10_1_d {r : ℝ} (hr : 0 < r) {D pm : ℝ → ℝ} (hm : IsMonoPriceFn D pm) {cl ch : ℝ}
    (hcont : ∀ c ∈ Set.uIcc cl ch, ContinuousAt (fun c => D (pm c)) c) :
    pvTail r 0 (viMonoProfit D pm cl - viMonoProfit D pm ch) = viValueMonopoly r D pm cl ch ∧
      viValueMonopoly r D pm cl ch = (1 / r) * ∫ c in cl..ch, D (pm c) := by
  refine ⟨vi_pvTail_zero hr _, ?_⟩
  have hint : IntervalIntegrable (fun c => -D (pm c)) MeasureTheory.volume cl ch :=
    (vi_demand_pm_antitone hm).intervalIntegrable.neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => claim_10_1_c_danskin hm (hcont x hx)) hint
  rw [intervalIntegral.integral_neg] at hftc
  rw [viValueMonopoly]
  field_simp
  linarith

/-- **Claim** (Tirole, §10.1.2, p. 391): since `pᵐ(c) > c`, `Vᵐ < Vˢ` (underproduction). The
precise version: `c̲ < c̄`, demand strictly decreasing on `[c̲, ∞)`, `pᵐ(c) > c` on `(c̲, c̄)`, and
`c ↦ D(pᵐ(c))` continuous on `[c̲, c̄]`. -/
theorem claim_10_1_e {r : ℝ} (hr : 0 < r) {D pm : ℝ → ℝ} (hm : IsMonoPriceFn D pm) {cl ch : ℝ}
    (hlt : cl < ch) (hD : StrictAntiOn D (Set.Ici cl))
    (hpm : ∀ c ∈ Set.Ioo cl ch, c < pm c)
    (hcont : ∀ c ∈ Set.uIcc cl ch, ContinuousAt (fun c => D (pm c)) c) :
    viValueMonopoly r D pm cl ch < viValueSocial r D cl ch := by
  rw [(claim_10_1_d hr hm hcont).2, viValueSocial, viSocialFlow, one_div_mul_eq_div]
  apply div_lt_div_of_pos_right _ hr
  have hDi : IntervalIntegrable D MeasureTheory.volume cl ch := by
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le hlt.le]
    exact hD.antitoneOn.mono Set.Icc_subset_Ici_self
  have hPi : IntervalIntegrable (fun c => D (pm c)) MeasureTheory.volume cl ch :=
    (vi_demand_pm_antitone hm).intervalIntegrable
  have := intervalIntegral.intervalIntegral_pos_of_pos_on (hDi.sub hPi) (fun x hx => by
    have h1 : cl ≤ x := hx.1.le
    have h2 := hpm x hx
    simp only [sub_pos]
    exact hD (Set.mem_Ici.2 h1) (Set.mem_Ici.2 (by linarith)) h2) hlt
  rw [intervalIntegral.integral_sub hDi hPi] at this
  linarith

/-- **Claim** (Tirole, §10.1.2, p. 391), the weak form: with demand only nonincreasing and
`pᵐ(c) ≥ c`, `Vᵐ ≤ Vˢ`. -/
theorem claim_10_1_e_weak {r : ℝ} (hr : 0 < r) {D pm : ℝ → ℝ} (hm : IsMonoPriceFn D pm)
    {cl ch : ℝ} (hle : cl ≤ ch) (hD : Antitone D) (hpm : ∀ c ∈ Set.Icc cl ch, c ≤ pm c)
    (hcont : ∀ c ∈ Set.uIcc cl ch, ContinuousAt (fun c => D (pm c)) c) :
    viValueMonopoly r D pm cl ch ≤ viValueSocial r D cl ch := by
  rw [(claim_10_1_d hr hm hcont).2, viValueSocial, viSocialFlow, one_div_mul_eq_div]
  apply div_le_div_of_nonneg_right _ hr.le
  exact intervalIntegral.integral_mono_on hle (vi_demand_pm_antitone hm).intervalIntegrable
    hD.intervalIntegrable (fun x hx => hD (hpm x hx))

/-- A monopoly price exceeds the unit cost when the monopoly profit is positive and
`D(pᵐ(c)) ≥ 0` (the premise "`pᵐ(c) > c` for any `c`" of p. 391). -/
theorem vi_pm_gt_cost {D pm : ℝ → ℝ} {c : ℝ} (hnn : 0 ≤ D (pm c))
    (hpos : 0 < viMonoProfit D pm c) : c < pm c := by
  by_contra h
  push Not at h
  have : (pm c - c) * D (pm c) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hnn
  unfold viMonoProfit at hpos
  linarith

/-! ### §10.1.3 Competition (pp. 391-392) -/

/-- The innovator's price after a patented innovation in a Bertrand industry with unit cost
`c̄`: `min(c̄, pᵐ(c̲))` (Tirole, p. 391): `pᵐ(c̲)` if drastic, `c̄` if nondrastic. -/
noncomputable def viCompPrice (pm : ℝ → ℝ) (cl ch : ℝ) : ℝ := min ch (pm cl)

/-- The innovator's profit per unit of time under competition. -/
noncomputable def viCompProfit (D pm : ℝ → ℝ) (cl ch : ℝ) : ℝ :=
  (viCompPrice pm cl ch - cl) * D (viCompPrice pm cl ch)

/-- The competitive firm's incentive to innovate `Vᶜ = Πᶜ/r`. -/
noncomputable def viValueComp (r : ℝ) (D pm : ℝ → ℝ) (cl ch : ℝ) : ℝ :=
  viCompProfit D pm cl ch / r

/-- The innovation is drastic (major) if `pᵐ(c̲) ≤ c̄` (Tirole, p. 391). -/
def IsDrastic (pm : ℝ → ℝ) (cl ch : ℝ) : Prop := pm cl ≤ ch

/-- **Footnote 5** (Tirole, p. 391). If the innovator's objective `(p − c̲)D(p)` is strictly
concave on `[c̲, pᵐ]` with maximiser `pᵐ > c̄ > c̲`, every price below `c̄` earns strictly less
than `c̄` itself, so it wants to be as close as possible to its unconstrained optimum. Against
a rival pricing at `c̄` (Ch 5's tie rule (5.1)), it then has no best response, gets within any
`ε` of `(c̄ − c̲)D(c̄)` by charging `c̄ − ε`, and never more (Ch 5's openness problem). -/
theorem footnote_10_5 {D : ℝ → ℝ} (hT : TIO.ShortRunPriceCompetition.IsTiroleDemand D)
    {cl ch pm : ℝ} (hlt : cl < ch) (hpm : ch < pm)
    (hmax : ∀ p, (p - cl) * D p ≤ (pm - cl) * D pm)
    (hconc : StrictConcaveOn ℝ (Set.Icc cl pm) fun p => (p - cl) * D p) (hD : 0 < D ch) :
    (∀ p, p < ch → (p - cl) * D p < (ch - cl) * D ch) ∧
      (∀ p₁, MWG.MarketPower.mbProfit D cl p₁ ch < (ch - cl) * D ch) ∧
      (∀ ε, 0 < ε → ∃ p₁, (ch - cl) * D ch - ε < MWG.MarketPower.mbProfit D cl p₁ ch) ∧
      ∀ p₁, ¬ TIO.ShortRunPriceCompetition.IsBestResp (MWG.MarketPower.mbProfit D cl) ch p₁ := by
  have hstrict : ∀ p, p < ch → (p - cl) * D p < (ch - cl) * D ch := by
    intro p hp
    rcases le_or_gt cl p with h1 | h1
    · -- `ch` is a strict convex combination of `p` and `pm`
      set θ := (pm - ch) / (pm - p) with hθ
      have hp' : p < pm := by linarith
      have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
      have hθ1 : 0 < 1 - θ := by
        rw [hθ, one_sub_div (by linarith)]; exact div_pos (by linarith) (by linarith)
      have hcomb : θ • p + (1 - θ) • pm = ch := by
        rw [smul_eq_mul, smul_eq_mul, hθ]; field_simp [(sub_pos.2 hp').ne']; ring
      have := hconc.2 ⟨h1, hp'.le⟩ ⟨by linarith, le_rfl⟩ hp'.ne hθ0 hθ1 (by ring)
      rw [hcomb, smul_eq_mul, smul_eq_mul] at this
      have hm := hmax p
      nlinarith
    · have : (p - cl) * D p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (hT.nonneg p)
      have : 0 < (ch - cl) * D ch := mul_pos (by linarith) hD
      linarith
  obtain ⟨a1, a2, a3⟩ := TIO.ShortRunPriceCompetition.exercise_5_1_answer_c hT hlt hD hstrict
  exact ⟨hstrict, a1, a2, a3⟩

/-- **Claim** (Tirole, §10.1.3, p. 392). For a nondrastic innovation (`pᵐ(c̲) > c̄`) the
innovator charges `c̄`, earns `Πᶜ = (c̄ − c̲)D(c̄)` per unit of time, and
`Vᶜ = (1/r)(c̄ − c̲)D(c̄)` (also as a present value). The Bertrand foundation (Ch 5): against
rivals at `c̄`, the innovator gets within any `ε` of `(c̄ − c̲)D(c̄)` and, when `(p − c̲)D(p)` is
maximal at `c̄` among prices `≤ c̄`, never more whenever the market price is at most `c̄`. -/
theorem claim_10_1_f {r : ℝ} (hr : 0 < r) {D pm : ℝ → ℝ}
    (hT : TIO.ShortRunPriceCompetition.IsTiroleDemand D) {cl ch : ℝ} (hlt : cl < ch)
    (hnd : ch < pm cl) :
    viCompProfit D pm cl ch = (ch - cl) * D ch ∧
      viValueComp r D pm cl ch = (1 / r) * ((ch - cl) * D ch) ∧
      pvTail r 0 (viCompProfit D pm cl ch) = viValueComp r D pm cl ch ∧
      (∀ ε, 0 < ε → ∃ p₁, p₁ < ch ∧ (ch - cl) * D ch - ε < (p₁ - cl) * D p₁ ∧
        ∀ p₂, ch ≤ p₂ → MWG.MarketPower.mbProfit D cl p₁ p₂ = (p₁ - cl) * D p₁) ∧
      ((∀ p, p ≤ ch → (p - cl) * D p ≤ (ch - cl) * D ch) →
        ∀ p₁ p₂, min p₁ p₂ ≤ ch → MWG.MarketPower.mbProfit D cl p₁ p₂ ≤ (ch - cl) * D ch) := by
  have hc : viCompProfit D pm cl ch = (ch - cl) * D ch := by
    rw [viCompProfit, viCompPrice, min_eq_left hnd.le]
  obtain ⟨b1, b2⟩ := TIO.ShortRunPriceCompetition.exercise_5_1_answer_b hT hlt
  refine ⟨hc, by rw [viValueComp, hc]; ring, vi_pvTail_zero hr _, fun ε hε => ?_, b2⟩
  obtain ⟨p₁, -, h2, h3, h4⟩ := b1 ε hε 1 one_pos
  exact ⟨p₁, h2, h3, h4⟩

/-- **Claim** (Tirole, §10.1.3, p. 392). Nondrastic innovation: `c̄ < pᵐ(c̲) ≤ pᵐ(c)` gives
`D(c̄) > D(pᵐ(c))` for `c ≥ c̲`, hence `Vᵐ = (1/r)∫ D(pᵐ(c))dc < (1/r)∫ D(c̄)dc = Vᶜ`. Precise
version: `c̲ < c̄ < pᵐ(c̲)` and `D(pᵐ(c̲)) < D(c̄)` (demand strictly decreasing between `c̄` and
`pᵐ(c̲)`); the monotonicity in `c` comes from revealed preference. Both the profit-difference
form of `Vᵐ` and the integral form are below `Vᶜ`. -/
theorem claim_10_1_g {r : ℝ} (hr : 0 < r) {D pm : ℝ → ℝ} (hm : IsMonoPriceFn D pm) {cl ch : ℝ}
    (hlt : cl < ch) (hnd : ch < pm cl) (hD : StrictAntiOn D (Set.Icc ch (pm cl))) :
    viValueMonopoly r D pm cl ch < viValueComp r D pm cl ch ∧
      (1 / r) * (∫ c in cl..ch, D (pm c)) < viValueComp r D pm cl ch := by
  have hlow : D (pm cl) < D ch := hD ⟨le_rfl, hnd.le⟩ ⟨hnd.le, le_rfl⟩ hnd
  have hc : viCompProfit D pm cl ch = (ch - cl) * D ch := by
    rw [viCompProfit, viCompPrice, min_eq_left hnd.le]
  have hdan := vi_danskin hm cl ch
  refine ⟨?_, ?_⟩
  · rw [viValueMonopoly, viValueComp, hc]
    apply div_lt_div_of_pos_right _ hr
    nlinarith
  · rw [viValueComp, hc, one_div_mul_eq_div]
    apply div_lt_div_of_pos_right _ hr
    have := intervalIntegral.integral_mono_on hlt.le
      (vi_demand_pm_antitone hm).intervalIntegrable (vi_iic _ _ _)
      (fun x hx => vi_demand_pm_antitone hm hx.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    nlinarith

/-- **Claim** (Tirole, §10.1.3, p. 392): `D(c̄) < D(c)` for `c < c̄`, hence `Vᶜ < Vˢ`
(nondrastic case; demand strictly decreasing on `[c̲, c̄]`). -/
theorem claim_10_1_h {r : ℝ} (hr : 0 < r) {D pm : ℝ → ℝ} {cl ch : ℝ} (hlt : cl < ch)
    (hnd : ch < pm cl) (hD : StrictAntiOn D (Set.Icc cl ch)) :
    viValueComp r D pm cl ch < viValueSocial r D cl ch := by
  rw [viValueComp, viValueSocial, viCompProfit, viCompPrice, min_eq_left hnd.le, viSocialFlow]
  exact div_lt_div_of_pos_right (vi_rect_lt_integral hlt hD) hr

/-- In the drastic case the competitive innovator earns the monopoly profit `Πᵐ(c̲)`, and its
value is below the social value: the rectangle `(pᵐ(c̲) − c̲) D(pᵐ(c̲))` lies strictly inside the
area under demand between `c̲` and `c̄` (demand strictly decreasing and nonnegative there). -/
theorem vi_drastic_comp_lt_social {r : ℝ} (hr : 0 < r) {D pm : ℝ → ℝ} {cl ch : ℝ}
    (hdr : IsDrastic pm cl ch) (hcl : cl < pm cl) (hD : StrictAntiOn D (Set.Icc cl ch))
    (hnn : ∀ x ∈ Set.Icc cl ch, 0 ≤ D x) :
    viCompProfit D pm cl ch = viMonoProfit D pm cl ∧
      viValueComp r D pm cl ch < viValueSocial r D cl ch := by
  have hc : viCompProfit D pm cl ch = viMonoProfit D pm cl := by
    rw [viCompProfit, viCompPrice, min_eq_right hdr, viMonoProfit]
  refine ⟨hc, ?_⟩
  rw [viValueComp, viValueSocial, hc, viSocialFlow]
  apply div_lt_div_of_pos_right _ hr
  have hanti := hD.antitoneOn
  have hint : ∀ u v, cl ≤ u → u ≤ v → v ≤ ch → IntervalIntegrable D MeasureTheory.volume u v :=
    fun u v hu huv hv => by
      apply AntitoneOn.intervalIntegrable
      rw [Set.uIcc_of_le huv]
      exact hanti.mono (Set.Icc_subset_Icc hu hv)
  have h1 := vi_rect_lt_integral hcl (hD.mono (Set.Icc_subset_Icc le_rfl hdr))
  have h2 : 0 ≤ ∫ x in pm cl..ch, D x :=
    intervalIntegral.integral_nonneg hdr fun x hx => hnn x ⟨by linarith [hx.1], hx.2⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint cl (pm cl) le_rfl hcl.le hdr)
    (hint (pm cl) ch hcl.le hdr le_rfl), viMonoProfit]
  linarith

/-- **Exercise 10.1** (Tirole, p. 392; Answer p. 415). For a drastic innovation
(`pᵐ(c̲) ≤ c̄`) the competitive firm's value `Vᶜ = Πᵐ(c̲)/r` exceeds the monopolist's
`Vᵐ = [Πᵐ(c̲) − Πᵐ(c̄)]/r` by `Πᵐ(c̄)/r > 0`, and is below the social value `Vˢ`. Hypotheses:
`Πᵐ(c̄) > 0`, demand strictly decreasing and nonnegative on `[c̲, c̄]`, `pᵐ(c̲) > c̲`. -/
theorem exercise_10_1 {r : ℝ} (hr : 0 < r) {D pm : ℝ → ℝ} {cl ch : ℝ}
    (hdr : IsDrastic pm cl ch) (hcl : cl < pm cl) (hD : StrictAntiOn D (Set.Icc cl ch))
    (hnn : ∀ x ∈ Set.Icc cl ch, 0 ≤ D x) (hpos : 0 < viMonoProfit D pm ch) :
    viValueComp r D pm cl ch = viMonoProfit D pm cl / r ∧
      viValueComp r D pm cl ch - viValueMonopoly r D pm cl ch = viMonoProfit D pm ch / r ∧
      viValueMonopoly r D pm cl ch < viValueComp r D pm cl ch ∧
      viValueComp r D pm cl ch < viValueSocial r D cl ch := by
  obtain ⟨hc, hlt⟩ := vi_drastic_comp_lt_social hr hdr hcl hD hnn
  have h1 : viValueComp r D pm cl ch = viMonoProfit D pm cl / r := by rw [viValueComp, hc]
  have h2 : viValueComp r D pm cl ch - viValueMonopoly r D pm cl ch =
      viMonoProfit D pm ch / r := by
    rw [h1, viValueMonopoly]; ring
  refine ⟨h1, h2, ?_, hlt⟩
  have : 0 < viMonoProfit D pm ch / r := div_pos hpos hr
  linarith

/-- **Claim** (Tirole, §10.1.3, p. 392): "in both cases" `Vᵐ < Vᶜ < Vˢ` (the replacement
effect, Arrow). Hypotheses covering the drastic and the nondrastic case: demand strictly
decreasing on `[c̲, ∞)` and nonnegative on `[c̲, c̄]`, `pᵐ(c̲) > c̲`, `Πᵐ(c̄) > 0`. -/
theorem claim_10_1_i {r : ℝ} (hr : 0 < r) {D pm : ℝ → ℝ} (hm : IsMonoPriceFn D pm) {cl ch : ℝ}
    (hlt : cl < ch) (hD : StrictAntiOn D (Set.Ici cl)) (hnn : ∀ x ∈ Set.Icc cl ch, 0 ≤ D x)
    (hcl : cl < pm cl) (hpos : 0 < viMonoProfit D pm ch) :
    viValueMonopoly r D pm cl ch < viValueComp r D pm cl ch ∧
      viValueComp r D pm cl ch < viValueSocial r D cl ch := by
  have hD' : StrictAntiOn D (Set.Icc cl ch) := hD.mono Set.Icc_subset_Ici_self
  rcases le_or_gt (pm cl) ch with hdr | hnd
  · obtain ⟨-, -, h3, h4⟩ := exercise_10_1 hr hdr hcl hD' hnn hpos
    exact ⟨h3, h4⟩
  · exact ⟨(claim_10_1_g hr hm hlt hnd
      (hD.mono fun x hx => Set.mem_Ici.2 (by linarith [hx.1]))).1, claim_10_1_h hr hlt hnd hD'⟩

/-- An instance of `claim_10_1_i`: linear demand `a − bp`, `b > 0`, `c̲ < c̄`, `a > bc̄`. -/
theorem claim_10_1_i_linear {r a b cl ch : ℝ} (hr : 0 < r) (hb : 0 < b) (hlt : cl < ch)
    (ha : b * ch < a) :
    viValueMonopoly r (viLinD a b) (viLinPm a b) cl ch <
        viValueComp r (viLinD a b) (viLinPm a b) cl ch ∧
      viValueComp r (viLinD a b) (viLinPm a b) cl ch < viValueSocial r (viLinD a b) cl ch := by
  obtain ⟨hm, hprof⟩ := vi_lin_isMonoPriceFn (a := a) hb
  have hbc : b * cl < b * ch := mul_lt_mul_of_pos_left hlt hb
  apply claim_10_1_i (D := viLinD a b) (pm := viLinPm a b) hr hm hlt
  · intro x _ y _ hxy
    unfold viLinD
    nlinarith
  · intro x hx
    unfold viLinD
    nlinarith [hx.2]
  · unfold viLinPm
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [hprof]
    have : 0 < a - b * ch := by linarith
    positivity

/-- **Figure 10.3** (Tirole, p. 415). Linear demand `q = a − bp` and a drastic innovation
(`pᵐ(c̲) = (a + bc̲)/(2b) ≤ c̄ ≤ a/b`): the rectangle
`Vᶜ·r = (pᵐ(c̲) − c̲)D(pᵐ(c̲)) = (a − bc̲)²/(4b)` (horizontal hatching) lies strictly inside the
area `Vˢ·r = ∫_{c̲}^{c̄} D` (vertical hatching). -/
theorem figure_10_3 {a b cl ch : ℝ} (hb : 0 < b) (hlt : cl < ch)
    (hdr : IsDrastic (viLinPm a b) cl ch) (hch : b * ch ≤ a) :
    viCompProfit (viLinD a b) (viLinPm a b) cl ch = (a - b * cl) ^ 2 / (4 * b) ∧
      viCompProfit (viLinD a b) (viLinPm a b) cl ch < ∫ c in cl..ch, viLinD a b c := by
  have hbc : b * cl < b * ch := mul_lt_mul_of_pos_left hlt hb
  have hcl : cl < viLinPm a b cl := by
    unfold viLinPm
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨hc, hlt'⟩ := vi_drastic_comp_lt_social (D := viLinD a b) one_pos hdr hcl
    (fun x _ y _ hxy => by unfold viLinD; nlinarith)
    (fun x hx => by unfold viLinD; nlinarith [hx.2])
  rw [viValueComp, viValueSocial, viSocialFlow, div_one, div_one] at hlt'
  exact ⟨by rw [hc, (vi_lin_isMonoPriceFn hb).2], hlt'⟩

/-! ### Exercise 10.2 (p. 392; Answer p. 415) -/

/-- `Wᵐ`: the increase in welfare when the innovation is exploited by the monopolist, `Vᵐ` plus
the change in consumer surplus `(1/r)∫_{pᵐ(c̲)}^{pᵐ(c̄)} D` (Tirole, p. 392). -/
noncomputable def viWelfareMono (r : ℝ) (D pm : ℝ → ℝ) (cl ch : ℝ) : ℝ :=
  viValueMonopoly r D pm cl ch + (∫ p in pm cl..pm ch, D p) / r

/-- `Wᶜ`: `Vᶜ` plus the change in consumer surplus `(1/r)∫_{min(c̄, pᵐ(c̲))}^{c̄} D`. -/
noncomputable def viWelfareComp (r : ℝ) (D pm : ℝ → ℝ) (cl ch : ℝ) : ℝ :=
  viValueComp r D pm cl ch + (∫ p in viCompPrice pm cl ch..ch, D p) / r

/-- The monopoly price strictly increases with the unit cost (the premise "when the unit cost
decreases, the monopoly lowers its price" of the Answer, p. 415): weakly by revealed preference
when demand is strictly decreasing, strictly by the first-order conditions when demand is
differentiable at the monopoly prices and `D(pᵐ(c̲)) > 0`. -/
theorem vi_pm_strictMono {D pm : ℝ → ℝ} (hm : IsMonoPriceFn D pm) {cl ch d1 d2 : ℝ}
    {S : Set ℝ} (hD : StrictAntiOn D S) (h1 : pm cl ∈ S) (h2 : pm ch ∈ S) (hlt : cl < ch)
    (hd1 : HasDerivAt D d1 (pm cl)) (hd2 : HasDerivAt D d2 (pm ch)) (hpos : 0 < D (pm cl)) :
    pm cl < pm ch := by
  have hrp : D (pm ch) ≤ D (pm cl) := vi_demand_pm_antitone hm hlt.le
  rcases lt_trichotomy (pm cl) (pm ch) with h | h | h
  · exact h
  · exfalso
    have f1 := vi_foc hm hd1
    have f2 := vi_foc hm hd2
    rw [← h] at hd2 f2
    have hu := hd1.unique hd2
    subst hu
    have : (ch - cl) * d1 = 0 := by linear_combination f1 - f2
    have hd0 : d1 = 0 := by
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 (by linarith)
      · exact h0
    rw [hd0, mul_zero, add_zero] at f1
    linarith
  · exact absurd (hD h2 h1 h) (by linarith)

/-- **Exercise 10.2(i)** (Tirole, p. 392; Answer p. 415). `Wᵐ > Vᵐ` (the monopoly lowers its
price, so consumer surplus rises), given `pᵐ(c̲) < pᵐ(c̄)` (`vi_pm_strictMono`) and positive,
nonincreasing demand between the two prices; `Wᶜ ≥ Vᶜ` given nonnegative demand on
`[min(c̄, pᵐ(c̲)), c̄]`, with `Wᶜ = Vᶜ` for a nondrastic innovation (consumer surplus unchanged,
the innovation is entirely devoted to cost savings). -/
theorem exercise_10_2_i {r : ℝ} (hr : 0 < r) {D pm : ℝ → ℝ} {cl ch : ℝ} :
    (pm cl < pm ch → AntitoneOn D (Set.Icc (pm cl) (pm ch)) →
      (∀ p ∈ Set.Ioo (pm cl) (pm ch), 0 < D p) →
        viValueMonopoly r D pm cl ch < viWelfareMono r D pm cl ch) ∧
      ((∀ p ∈ Set.Icc (viCompPrice pm cl ch) ch, 0 ≤ D p) →
        viValueComp r D pm cl ch ≤ viWelfareComp r D pm cl ch) ∧
      (ch < pm cl → viWelfareComp r D pm cl ch = viValueComp r D pm cl ch) := by
  refine ⟨fun hlt hanti hpos => ?_, fun hnn => ?_, fun hnd => ?_⟩
  · have hint : IntervalIntegrable D MeasureTheory.volume (pm cl) (pm ch) := by
      apply AntitoneOn.intervalIntegrable
      rwa [Set.uIcc_of_le hlt.le]
    have := intervalIntegral.intervalIntegral_pos_of_pos_on hint hpos hlt
    rw [viWelfareMono]
    have : 0 < (∫ p in pm cl..pm ch, D p) / r := div_pos this hr
    linarith
  · rw [viWelfareComp]
    have : 0 ≤ ∫ p in viCompPrice pm cl ch..ch, D p :=
      intervalIntegral.integral_nonneg (min_le_left _ _) hnn
    have : 0 ≤ (∫ p in viCompPrice pm cl ch..ch, D p) / r := div_nonneg this hr.le
    linarith
  · rw [viWelfareComp, viCompPrice, min_eq_left hnd.le, intervalIntegral.integral_same,
      zero_div, add_zero]

/-- **Exercise 10.2(ii), drastic case** (Tirole, p. 392; Answer p. 415). For a drastic
innovation `Wᵐ > Wᶜ`: ex post welfare is the same, ex ante welfare is higher under competition.
Precisely `r(Wᵐ − Wᶜ) = ∫_{c̄}^{pᵐ(c̄)} D − (pᵐ(c̄) − c̄)D(pᵐ(c̄))`, the dead-weight loss of the
monopoly at cost `c̄`, which is positive when `c̄ < pᵐ(c̄)` and demand is strictly decreasing
on `[pᵐ(c̲), pᵐ(c̄)]`. -/
theorem exercise_10_2_ii {r : ℝ} (hr : 0 < r) {D pm : ℝ → ℝ} {cl ch : ℝ}
    (hdr : IsDrastic pm cl ch) (hch : ch < pm ch) (hD : StrictAntiOn D (Set.Icc (pm cl) (pm ch))) :
    r * (viWelfareMono r D pm cl ch - viWelfareComp r D pm cl ch) =
        (∫ p in ch..pm ch, D p) - viMonoProfit D pm ch ∧
      viWelfareComp r D pm cl ch < viWelfareMono r D pm cl ch := by
  have hanti := hD.antitoneOn
  have hint : ∀ u v, pm cl ≤ u → u ≤ v → v ≤ pm ch →
      IntervalIntegrable D MeasureTheory.volume u v := fun u v hu huv hv => by
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le huv]
    exact hanti.mono (Set.Icc_subset_Icc hu hv)
  have hid : r * (viWelfareMono r D pm cl ch - viWelfareComp r D pm cl ch) =
      (∫ p in ch..pm ch, D p) - viMonoProfit D pm ch := by
    rw [viWelfareMono, viWelfareComp, viValueMonopoly, viValueComp, viCompProfit, viCompPrice,
      min_eq_right hdr, ← intervalIntegral.integral_add_adjacent_intervals
        (hint (pm cl) ch le_rfl hdr hch.le) (hint ch (pm ch) hdr hch.le le_rfl), viMonoProfit]
    field_simp
    ring
  refine ⟨hid, ?_⟩
  have hrect := vi_rect_lt_integral hch (hD.mono (Set.Icc_subset_Icc hdr le_rfl))
  rw [viMonoProfit] at hid
  have : 0 < r * (viWelfareMono r D pm cl ch - viWelfareComp r D pm cl ch) := by
    rw [hid]; linarith
  have := (mul_pos_iff_of_pos_left hr).1 this
  linarith

/-- The integral of the linear demand: `∫ᵤᵛ (a − bp) dp = a(v − u) − b(v² − u²)/2`. -/
theorem vi_lin_integral (a b u v : ℝ) :
    ∫ p in u..v, viLinD a b p = a * (v - u) - b * (v ^ 2 - u ^ 2) / 2 := by
  have hd : ∀ x ∈ Set.uIcc u v, HasDerivAt (fun p => a * p - b * p ^ 2 / 2) (viLinD a b x) x := by
    intro x _
    have := ((hasDerivAt_id x).const_mul a).sub (((hasDerivAt_pow 2 x).const_mul b).div_const 2)
    convert this using 1
    · ext p; simp
    · unfold viLinD; simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by unfold viLinD; fun_prop : Continuous (viLinD a b)).intervalIntegrable u v)]
  ring

/-- A concrete drastic innovation for `figure_10_3`: `D(p) = 4 − p`, `c̲ = 0`, `c̄ = 3`
(`pᵐ(0) = 2 ≤ 3 ≤ 4`); the rectangle `4` lies inside the area `15/2`. -/
theorem figure_10_3_instance :
    IsDrastic (viLinPm 4 1) 0 3 ∧ viCompProfit (viLinD 4 1) (viLinPm 4 1) 0 3 = 4 ∧
      (∫ c in (0 : ℝ)..3, viLinD 4 1 c) = 15 / 2 := by
  have hd : IsDrastic (viLinPm 4 1) 0 3 := by unfold IsDrastic viLinPm; norm_num
  refine ⟨hd, ?_, ?_⟩
  · rw [(figure_10_3 one_pos (by norm_num : (0 : ℝ) < 3) hd (by norm_num)).1]; norm_num
  · rw [vi_lin_integral]; norm_num

/-- **Exercise 10.2(ii), nondrastic case, linear demand** (Tirole, p. 392; Answer p. 415).
With `D(p) = a − bp`, `A = a − bc̄ > 0` and `x = c̄ − c̲`, the innovation is nondrastic iff
`x < A/b`; then, per unit of time, `rWᶜ = Ax` and `rWᵐ = (3/4)Ax + (3/8)bx²`, so
`Wᵐ < Wᶜ` iff `x < 2A/(3b)` (small innovations) and `Wᵐ > Wᶜ` iff `x > 2A/(3b)` (bigger
nondrastic ones); the threshold lies in `(0, A/b)`. -/
theorem exercise_10_2_ii_linear {r a b cl ch : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hA : 0 < a - b * ch) (hx : 0 < ch - cl) :
    (ch < viLinPm a b cl ↔ ch - cl < (a - b * ch) / b) ∧
      (ch < viLinPm a b cl →
        r * viWelfareComp r (viLinD a b) (viLinPm a b) cl ch = (a - b * ch) * (ch - cl) ∧
        r * viWelfareMono r (viLinD a b) (viLinPm a b) cl ch =
          3 / 4 * (a - b * ch) * (ch - cl) + 3 / 8 * b * (ch - cl) ^ 2 ∧
        (viWelfareMono r (viLinD a b) (viLinPm a b) cl ch <
            viWelfareComp r (viLinD a b) (viLinPm a b) cl ch ↔
          ch - cl < 2 * (a - b * ch) / (3 * b)) ∧
        (viWelfareComp r (viLinD a b) (viLinPm a b) cl ch <
            viWelfareMono r (viLinD a b) (viLinPm a b) cl ch ↔
          2 * (a - b * ch) / (3 * b) < ch - cl)) ∧
      0 < 2 * (a - b * ch) / (3 * b) ∧ 2 * (a - b * ch) / (3 * b) < (a - b * ch) / b := by
  set A := a - b * ch with hAdef
  set x := ch - cl with hxdef
  have hpm : viLinPm a b cl = (a + b * cl) / (2 * b) := rfl
  have hprof := (vi_lin_isMonoPriceFn (a := a) hb).2
  refine ⟨?_, fun hnd => ?_, by positivity, ?_⟩
  · rw [hpm, lt_div_iff₀ (by positivity), lt_div_iff₀ hb]
    constructor <;> intro h <;> nlinarith
  · have hWc : r * viWelfareComp r (viLinD a b) (viLinPm a b) cl ch = A * x := by
      rw [viWelfareComp, viValueComp, viCompProfit, viCompPrice, min_eq_left hnd.le,
        intervalIntegral.integral_same]
      unfold viLinD
      field_simp
      ring
    have hWm : r * viWelfareMono r (viLinD a b) (viLinPm a b) cl ch =
        3 / 4 * A * x + 3 / 8 * b * x ^ 2 := by
      rw [viWelfareMono, viValueMonopoly, hprof, hprof, vi_lin_integral]
      unfold viLinPm
      rw [hAdef, hxdef]
      field_simp
      ring
    have hiff : ∀ u v : ℝ, (u < v ↔ r * u < r * v) := fun u v =>
      (mul_lt_mul_iff_of_pos_left hr).symm
    refine ⟨hWc, hWm, ?_, ?_⟩
    · rw [hiff, hWc, hWm, lt_div_iff₀ (by positivity)]
      constructor <;> intro h <;> nlinarith
    · rw [hiff, hWc, hWm, div_lt_iff₀ (by positivity)]
      constructor <;> intro h <;> nlinarith
  · rw [div_lt_div_iff₀ (by positivity) hb]
    nlinarith

/-- **Answer to Exercise 10.2(ii)** (Tirole, p. 415), the derivatives. For a general demand
with antiderivative `F` (`F' = D`), `pᵐ` differentiable at `c̲` and the first-order condition,
`dWᵐ/dc̲ = −D(pᵐ(c̲))(1 + dpᵐ/dc̲)` (per unit of time, `rWᵐ`); for a nondrastic innovation
(`pᵐ` continuous at `c̲`, `pᵐ(c̲) > c̄`) `dWᶜ/dc̲ = −D(c̄)`. For linear demand `a − bp`:
`dWᵐ/dc̲ = −(3/4)(a − bc̲)`, `dWᶜ/dc̲ = −(a − bc̄)`; at the drastic boundary
`(a + bc̲)/(2b) = c̄`, `dWᵐ/dc̲ = −(3/2)(a − bc̄)`. -/
theorem answer_10_2_deriv {r : ℝ} (hr : 0 < r) {D pm F : ℝ → ℝ} {c ch pm' D' : ℝ}
    (hF : ∀ x, HasDerivAt F (D x) x) (hpm : HasDerivAt pm pm' c) (hD : HasDerivAt D D' (pm c))
    (hfoc : D (pm c) + (pm c - c) * D' = 0) :
    HasDerivAt (fun c' => viMonoProfit D pm c' - viMonoProfit D pm ch + (F (pm ch) - F (pm c')))
      (-D (pm c) * (1 + pm')) c ∧
    (ContinuousAt pm c → ch < pm c →
      HasDerivAt (fun c' => r * viWelfareComp r D pm c' ch) (-D ch) c) := by
  constructor
  · have h1 := claim_10_1_c hpm hD hfoc
    have h2 : HasDerivAt (fun c' => F (pm c')) (D (pm c) * pm') c := (hF (pm c)).comp c hpm
    have := ((h1.sub_const (viMonoProfit D pm ch)).add (h2.const_sub (F (pm ch))))
    convert this using 1
    ring
  · intro hcont hnd
    have hev : ∀ᶠ c' in nhds c, ch < pm c' := hcont.eventually (lt_mem_nhds hnd)
    have hlin : HasDerivAt (fun c' => (ch - c') * D ch) (-D ch) c := by
      have := ((hasDerivAt_id c).const_sub ch).mul_const (D ch)
      convert this using 1 <;> simp
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [hev] with c' hc'
    rw [viWelfareComp, viValueComp, viCompProfit, viCompPrice, min_eq_left hc'.le,
      intervalIntegral.integral_same, zero_div, add_zero]
    field_simp

/-- **Answer to Exercise 10.2(ii)**, linear demand (Tirole, p. 415): `pᵐ(c̲) = (a + bc̲)/(2b)`,
`dWᵐ/dc̲ = −(3/4)(a − bc̲) = −D(pᵐ(c̲))(1 + dpᵐ/dc̲)`, `dWᶜ/dc̲ = −(a − bc̄)` (nondrastic), and at
the drastic boundary `dWᵐ/dc̲ = −(3/2)(a − bc̄)`; the levels at the boundary: `rWᵐ = (9/8)A²/b`
exceeds `rWᶜ = A²/b` (`A = a − bc̄ > 0`). -/
theorem answer_10_2_linear {r a b ch : ℝ} (hr : 0 < r) (hb : 0 < b) (hA : 0 < a - b * ch) :
    (∀ c, HasDerivAt (fun c' => viMonoProfit (viLinD a b) (viLinPm a b) c' -
        viMonoProfit (viLinD a b) (viLinPm a b) ch +
        ((∫ p in viLinPm a b c'..viLinPm a b ch, viLinD a b p)))
      (-(3 / 4) * (a - b * c)) c ∧
      -(3 / 4) * (a - b * c) = -viLinD a b (viLinPm a b c) * (1 + 1 / 2)) ∧
    (∀ c, ch < viLinPm a b c →
      HasDerivAt (fun c' => r * viWelfareComp r (viLinD a b) (viLinPm a b) c' ch)
        (-(a - b * ch)) c) ∧
    (∀ c, viLinPm a b c = ch → -(3 / 4) * (a - b * c) = -(3 / 2) * (a - b * ch)) ∧
    (∀ c, viLinPm a b c = ch →
      r * viWelfareMono r (viLinD a b) (viLinPm a b) c ch = 9 / 8 * (a - b * ch) ^ 2 / b ∧
      r * viWelfareComp r (viLinD a b) (viLinPm a b) c ch = (a - b * ch) ^ 2 / b ∧
      viWelfareComp r (viLinD a b) (viLinPm a b) c ch <
        viWelfareMono r (viLinD a b) (viLinPm a b) c ch) := by
  have hprof := (vi_lin_isMonoPriceFn (a := a) hb).2
  have hbd : ∀ c, viLinPm a b c = ch → a - b * c = 2 * (a - b * ch) := fun c h => by
    unfold viLinPm at h
    field_simp at h
    linarith
  have hWm : ∀ c, r * viWelfareMono r (viLinD a b) (viLinPm a b) c ch =
      3 * ((a - b * c) ^ 2 - (a - b * ch) ^ 2) / (8 * b) := fun c => by
    rw [viWelfareMono, viValueMonopoly, hprof, hprof, vi_lin_integral]
    unfold viLinPm
    field_simp
    ring
  refine ⟨fun c => ⟨?_, ?_⟩, fun c hnd => ?_, fun c h => ?_, fun c h => ?_⟩
  · have hfun : (fun c' => viMonoProfit (viLinD a b) (viLinPm a b) c' -
        viMonoProfit (viLinD a b) (viLinPm a b) ch +
        ((∫ p in viLinPm a b c'..viLinPm a b ch, viLinD a b p))) =
        fun c' => 3 * ((a - b * c') ^ 2 - (a - b * ch) ^ 2) / (8 * b) := by
      ext c'
      have := hWm c'
      rw [viWelfareMono, viValueMonopoly] at this
      field_simp at this ⊢
      linarith
    rw [hfun]
    have h1 : HasDerivAt (fun c' => a - b * c') (-b) c := by
      simpa using ((hasDerivAt_id c).const_mul b).const_sub a
    have := (((h1.pow 2).sub_const ((a - b * ch) ^ 2)).const_mul 3).div_const (8 * b)
    convert this using 1
    field_simp
    ring
  · unfold viLinD viLinPm
    field_simp
    ring
  · have hcont : ContinuousAt (viLinPm a b) c := by unfold viLinPm; fun_prop
    have := (answer_10_2_deriv (F := fun p => a * p - b * p ^ 2 / 2) (pm' := b / (2 * b))
      (D' := -b) hr (D := viLinD a b) (pm := viLinPm a b) (c := c) (ch := ch) ?_ ?_ ?_ ?_).2
      hcont hnd
    · simpa [viLinD] using this
    · intro x
      have := ((hasDerivAt_id x).const_mul a).sub (((hasDerivAt_pow 2 x).const_mul b).div_const 2)
      convert this using 1
      · ext p; simp
      · unfold viLinD; simp; ring
    · have h := (((hasDerivAt_id c).const_mul b).const_add a).div_const (2 * b)
      exact h.congr_deriv (by field_simp)
    · unfold viLinD
      simpa using ((hasDerivAt_id (viLinPm a b c)).const_mul b).const_sub a
    · unfold viLinD viLinPm
      field_simp
      ring
  · rw [hbd c h]; ring
  · have hb2 := hbd c h
    have h1 : r * viWelfareMono r (viLinD a b) (viLinPm a b) c ch =
        9 / 8 * (a - b * ch) ^ 2 / b := by
      rw [hWm, hb2]; field_simp; ring
    have h2 : r * viWelfareComp r (viLinD a b) (viLinPm a b) c ch = (a - b * ch) ^ 2 / b := by
      rw [viWelfareComp, viValueComp, viCompProfit, viCompPrice, h, min_self,
        intervalIntegral.integral_same]
      unfold viLinD
      have hcc : ch - c = (a - b * ch) / b := by
        field_simp; linarith
      rw [hcc]
      field_simp
      ring
    refine ⟨h1, h2, ?_⟩
    have : r * viWelfareComp r (viLinD a b) (viLinPm a b) c ch <
        r * viWelfareMono r (viLinD a b) (viLinPm a b) c ch := by
      rw [h1, h2, div_lt_div_iff_of_pos_right hb]
      nlinarith [sq_pos_of_pos hA]
    exact (mul_lt_mul_iff_of_pos_left hr).1 this

/-! ### Exercise 10.3 (p. 392; Answer p. 415) -/

/-- The inverse demand `P(Q) = (a − Q)/b` of the linear demand `q = a − bp`. -/
noncomputable def viCourP (a b : ℝ) (Q : ℝ) : ℝ := (a - Q) / b

open TIO.ShortRunPriceCompetition in
/-- Cournot best response for the linear inverse demand `(a − Q)/b` and unit cost `c`: if
`a − bc − R = 2q ≥ 0` (`R` the rivals' total output), `q` is a global best response to `R`
and earns `q²/b`. -/
theorem vi_cour_br {a b c R q : ℝ} (hb : 0 < b) (hq : 0 ≤ q) (h : a - b * c - R = 2 * q) :
    IsCourBR (viCourP a b) (fun x => c * x) R q ∧
      courProfit (viCourP a b) (fun x => c * x) q R = q ^ 2 / b := by
  have ha : a = 2 * q + R + b * c := by linarith
  have hp : ∀ y, courProfit (viCourP a b) (fun x => c * x) y R = y * (2 * q - y) / b := by
    intro y
    unfold courProfit viCourP
    rw [ha]
    field_simp
    ring
  refine ⟨⟨hq, fun y _ => ?_⟩, by rw [hp]; ring_nf⟩
  rw [hp, hp]
  apply div_le_div_of_nonneg_right _ hb.le
  nlinarith [sq_nonneg (y - q)]

open TIO.ShortRunPriceCompetition in
/-- If `a − bc − R ≤ 0`, producing nothing is a best response to the rivals' total `R`. -/
theorem vi_cour_zero {a b c R : ℝ} (hb : 0 < b) (h : a - b * c - R ≤ 0) :
    IsCourBR (viCourP a b) (fun x => c * x) R 0 ∧
      courProfit (viCourP a b) (fun x => c * x) 0 R = 0 := by
  have h0 : courProfit (viCourP a b) (fun x => c * x) 0 R = 0 := by
    unfold courProfit; ring
  refine ⟨⟨le_rfl, fun y hy => ?_⟩, h0⟩
  rw [h0]
  unfold courProfit viCourP
  have : y * ((a - (y + R)) / b) - c * y = y * (a - b * c - R - y) / b := by
    field_simp; ring
  rw [this]
  apply div_nonpos_of_nonpos_of_nonneg _ hb.le
  nlinarith

/-- The private value (per unit of time) of a drastic innovation under Cournot with `n` firms:
`(a − bc̲)²/(4b) − (a − bc̄)²/(b(n + 1)²)` (Tirole, p. 415). -/
noncomputable def viCournotValue (a b cl ch : ℝ) (n : ℕ) : ℝ :=
  (a - b * cl) ^ 2 / (4 * b) - (a - b * ch) ^ 2 / (b * ((n : ℝ) + 1) ^ 2)

open TIO.ShortRunPriceCompetition in
/-- **Exercise 10.3** (Tirole, p. 392; Answer p. 415). `n ≥ 1` firms, linear demand
`q = a − bp`, symmetric cost `c̄` with `a ≥ bc̄`. Before the innovation the symmetric Cournot
equilibrium has outputs `q* = (a − bc̄)/(n + 1)` (each a global best response to the others'
total `(n − 1)q*`) and profits `(a − bc̄)²/(b(n + 1)²)`. After a drastic innovation
(`pᵐ(c̲) = (a + bc̲)/(2b) ≤ c̄`) the innovator produces the monopoly output `(a − bc̲)/2` and
earns `(a − bc̲)²/(4b)`, while the other firms' best response is to produce nothing. The private
value per unit of time is `viCournotValue`; it strictly increases with `n` when `a > bc̄`. -/
theorem exercise_10_3 {a b cl ch : ℝ} (n : ℕ) (hn : 1 ≤ n) (hb : 0 < b) (hA : b * ch ≤ a)
    (hdr : (a + b * cl) / (2 * b) ≤ ch) :
    IsCourBR (viCourP a b) (fun x => ch * x) (((n : ℝ) - 1) * ((a - b * ch) / ((n : ℝ) + 1)))
        ((a - b * ch) / ((n : ℝ) + 1)) ∧
      courProfit (viCourP a b) (fun x => ch * x) ((a - b * ch) / ((n : ℝ) + 1))
          (((n : ℝ) - 1) * ((a - b * ch) / ((n : ℝ) + 1))) =
        (a - b * ch) ^ 2 / (b * ((n : ℝ) + 1) ^ 2) ∧
      IsCourBR (viCourP a b) (fun x => cl * x) 0 ((a - b * cl) / 2) ∧
      courProfit (viCourP a b) (fun x => cl * x) ((a - b * cl) / 2) 0 = (a - b * cl) ^ 2 / (4 * b) ∧
      IsCourBR (viCourP a b) (fun x => ch * x) ((a - b * cl) / 2) 0 ∧
      courProfit (viCourP a b) (fun x => cl * x) ((a - b * cl) / 2) 0 -
          courProfit (viCourP a b) (fun x => ch * x) ((a - b * ch) / ((n : ℝ) + 1))
            (((n : ℝ) - 1) * ((a - b * ch) / ((n : ℝ) + 1))) = viCournotValue a b cl ch n ∧
      (b * ch < a → ∀ m : ℕ, n < m → viCournotValue a b cl ch n < viCournotValue a b cl ch m) := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hdr' : a + b * cl ≤ 2 * b * ch := by
    rw [div_le_iff₀ (by positivity)] at hdr; linarith
  have hcl : b * cl ≤ a := by nlinarith
  obtain ⟨br1, pr1⟩ := vi_cour_br (a := a) (c := ch)
    (R := ((n : ℝ) - 1) * ((a - b * ch) / ((n : ℝ) + 1))) (q := (a - b * ch) / ((n : ℝ) + 1)) hb
    (div_nonneg (by linarith) hN1.le) (by field_simp; ring)
  obtain ⟨br2, pr2⟩ := vi_cour_br (a := a) (c := cl) (R := 0) (q := (a - b * cl) / 2) hb
    (by linarith) (by ring)
  obtain ⟨br3, -⟩ := vi_cour_zero (a := a) (c := ch) (R := (a - b * cl) / 2) hb (by linarith)
  have hp1 : courProfit (viCourP a b) (fun x => ch * x) ((a - b * ch) / ((n : ℝ) + 1))
      (((n : ℝ) - 1) * ((a - b * ch) / ((n : ℝ) + 1))) =
      (a - b * ch) ^ 2 / (b * ((n : ℝ) + 1) ^ 2) := by
    rw [pr1]; field_simp
  have hp2 : courProfit (viCourP a b) (fun x => cl * x) ((a - b * cl) / 2) 0 =
      (a - b * cl) ^ 2 / (4 * b) := by
    rw [pr2]; field_simp; ring
  refine ⟨br1, hp1, br2, hp2, br3, by rw [hp1, hp2, viCournotValue], fun hlt m hm => ?_⟩
  have hM : (n : ℝ) + 1 < (m : ℝ) + 1 := by
    have : (n : ℝ) < m := by exact_mod_cast hm
    linarith
  unfold viCournotValue
  have hAp : 0 < a - b * ch := by linarith
  have hpos : 0 < (a - b * ch) ^ 2 := by positivity
  have : (a - b * ch) ^ 2 / (b * ((m : ℝ) + 1) ^ 2) <
      (a - b * ch) ^ 2 / (b * ((n : ℝ) + 1) ^ 2) := by
    apply div_lt_div_of_pos_left hpos (by positivity)
    apply mul_lt_mul_of_pos_left _ hb
    nlinarith
  linarith

/-! ### Exercise 10.4 (p. 392; Answer p. 416): Nordhaus's optimal patent length -/

/-- The cost reduction chosen by the innovator, `Δ(ζ) = ζD/(rK)` (Answer, p. 416). -/
noncomputable def nordDelta (r K D ζ : ℝ) : ℝ := ζ * D / (r * K)

/-- The innovator's payoff from a cost reduction `Δ`: `(ζ/r)ΔD − KΔ²/2`, where
`ζ = 1 − e^{−rT}` and `D = 1 − bc̄` (Answer, p. 416). -/
noncomputable def nordPayoff (r K D ζ Δ : ℝ) : ℝ := ζ / r * Δ * D - K * Δ ^ 2 / 2

/-- Welfare `W(ζ) = V(ζ) + ((1 − ζ)/r)(DΔ(ζ) + (b/2)Δ(ζ)²)` (Answer, p. 416). -/
noncomputable def nordWelfare (r K b D ζ : ℝ) : ℝ :=
  nordPayoff r K D ζ (nordDelta r K D ζ) +
    (1 - ζ) / r * (D * nordDelta r K D ζ + b / 2 * nordDelta r K D ζ ^ 2)

/-- The normalised welfare `G(ζ) = 2κζ − κζ² + b(ζ² − ζ³)`, `κ = rK`. -/
def nordG (b κ ζ : ℝ) : ℝ := 2 * κ * ζ - κ * (ζ * ζ) + b * (ζ * ζ - ζ * ζ * ζ)

/-- The quadratic of the Answer, `(3/2)bζ² + (rK − b)ζ − rK`, with `κ = rK`. -/
noncomputable def nordQ (b κ ζ : ℝ) : ℝ := 3 / 2 * b * (ζ * ζ) + (κ - b) * ζ - κ

/-- Its positive root `ζ* = (b − κ + √((κ − b)² + 6bκ))/(3b)`. -/
noncomputable def nordZeta (b κ : ℝ) : ℝ := (b - κ + Real.sqrt ((κ - b) ^ 2 + 6 * b * κ)) / (3 * b)

/-- The optimal patent length `T* = −ln(1 − ζ*)/r`. -/
noncomputable def nordT (r K b : ℝ) : ℝ := -Real.log (1 - nordZeta b (r * K)) / r

/-- **Exercise 10.4, the innovator** (Tirole, p. 392; Answer p. 416). The innovator's payoff is
globally and uniquely maximised at `Δ(ζ) = ζD/(rK)`, its value is `V(ζ) = ζ²D²/(2r²K)`, the
envelope theorem gives `∂V/∂ζ = Δ(ζ)D/r`, and a longer patent (higher `ζ`) gives a larger cost
reduction. -/
theorem exercise_10_4_innovator {r K D : ℝ} (hr : 0 < r) (hK : 0 < K) (ζ : ℝ) :
    (∀ Δ, Δ ≠ nordDelta r K D ζ → nordPayoff r K D ζ Δ < nordPayoff r K D ζ (nordDelta r K D ζ)) ∧
      nordPayoff r K D ζ (nordDelta r K D ζ) = ζ ^ 2 * D ^ 2 / (2 * r ^ 2 * K) ∧
      HasDerivAt (fun z => nordPayoff r K D z (nordDelta r K D z))
        (nordDelta r K D ζ * D / r) ζ ∧
      (0 < D → StrictMono (nordDelta r K D)) := by
  refine ⟨fun Δ hΔ => ?_, ?_, ?_, fun hD z w hzw => ?_⟩
  · have hid : nordPayoff r K D ζ (nordDelta r K D ζ) - nordPayoff r K D ζ Δ =
        K / 2 * (Δ - nordDelta r K D ζ) ^ 2 := by
      unfold nordPayoff nordDelta; field_simp; ring
    have : 0 < (Δ - nordDelta r K D ζ) ^ 2 := by
      have : Δ - nordDelta r K D ζ ≠ 0 := sub_ne_zero.2 hΔ
      positivity
    have : 0 < K / 2 * (Δ - nordDelta r K D ζ) ^ 2 := by positivity
    linarith
  · unfold nordPayoff nordDelta; field_simp; ring
  · have hfun : (fun z => nordPayoff r K D z (nordDelta r K D z)) =
        fun z => D ^ 2 / (2 * r ^ 2 * K) * (z * z) := by
      ext z; unfold nordPayoff nordDelta; field_simp; ring
    rw [hfun]
    have := ((hasDerivAt_id' ζ).mul (hasDerivAt_id' ζ)).const_mul (D ^ 2 / (2 * r ^ 2 * K))
    refine this.congr_deriv ?_
    unfold nordDelta; field_simp; ring
  · unfold nordDelta
    apply div_lt_div_of_pos_right _ (by positivity)
    exact mul_lt_mul_of_pos_right hzw hD

/-- **Exercise 10.4, the model** (Tirole, p. 392). The discount weights: with
`ζ = 1 − e^{−rT}`, `ζ/r = ∫₀ᵀ e^{−rt} dt` (the patent period) and `(1 − ζ)/r = ∫_T^∞ e^{−rt} dt`.
With demand `q = 1 − bp`, `D = 1 − bc̄`: the consumer-surplus gain once the technology
`c = c̄ − Δ` is free is `∫_{c̄−Δ}^{c̄} (1 − bp) dp = DΔ + bΔ²/2`; during the patent the
innovation is nondrastic when `bΔ < D` and the innovator then earns `ΔD` per unit of time
(`claim_10_1_f`); `K > b/r` guarantees nondrastic for every patent length. -/
theorem exercise_10_4_model {r T b ch Δ K : ℝ} (hr : 0 < r) (hb : 0 < b) :
    (1 - Real.exp (-r * T)) / r = pvFlow r 0 T 1 ∧
      (1 - (1 - Real.exp (-r * T))) / r = pvTail r T 1 ∧
      (∫ p in ch - Δ..ch, viLinD 1 b p) = (1 - b * ch) * Δ + b / 2 * Δ ^ 2 ∧
      (b * Δ < 1 - b * ch → ch < viLinPm 1 b (ch - Δ) ∧
        viCompProfit (viLinD 1 b) (viLinPm 1 b) (ch - Δ) ch = Δ * (1 - b * ch)) ∧
      (b < r * K → 0 < 1 - b * ch → ∀ ζ ∈ Set.Icc (0 : ℝ) 1,
        b * nordDelta r K (1 - b * ch) ζ < 1 - b * ch) := by
  refine ⟨?_, ?_, ?_, fun hnd => ?_, fun hK hD ζ hζ => ?_⟩
  · rw [pvFlow_eq hr.ne', mul_zero, Real.exp_zero]; ring
  · rw [pvTail_eq hr]; ring
  · rw [vi_lin_integral]; ring
  · have hlt : ch < viLinPm 1 b (ch - Δ) := by
      unfold viLinPm
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    refine ⟨hlt, ?_⟩
    rw [viCompProfit, viCompPrice, min_eq_left hlt.le]
    unfold viLinD; ring
  · have hrK : 0 < r * K := by linarith
    unfold nordDelta
    rw [← mul_div_assoc, div_lt_iff₀ hrK]
    nlinarith [hζ.1, hζ.2, mul_le_mul_of_nonneg_right hζ.2 hD.le]

/-- **Exercise 10.4, welfare** (Tirole, Answer p. 416). `W(ζ) = D² G(ζ)/(2r³K²)`, and
`dW/dζ` is the Answer's expression
`ζD²/(r²K) + ((1 − ζ)/r)(D²/(rK) + bζD²/(r²K²)) − (1/r)(ζD²/(rK) + (b/2)ζ²D²/(r²K²))`, which
equals `−D² q(ζ)/(r³K²)` with `q(ζ) = (3/2)bζ² + (rK − b)ζ − rK`: the first-order condition is
the Answer's quadratic. -/
theorem exercise_10_4_welfare {r K b D : ℝ} (hr : 0 < r) (hK : 0 < K) (ζ : ℝ) :
    nordWelfare r K b D ζ = D ^ 2 * nordG b (r * K) ζ / (2 * r ^ 3 * K ^ 2) ∧
      HasDerivAt (nordWelfare r K b D)
        (ζ * D ^ 2 / (r ^ 2 * K) + (1 - ζ) / r * (D ^ 2 / (r * K) + b * ζ * D ^ 2 / (r ^ 2 * K ^ 2))
          - 1 / r * (ζ * D ^ 2 / (r * K) + b / 2 * ζ ^ 2 * D ^ 2 / (r ^ 2 * K ^ 2))) ζ ∧
      ζ * D ^ 2 / (r ^ 2 * K) + (1 - ζ) / r * (D ^ 2 / (r * K) + b * ζ * D ^ 2 / (r ^ 2 * K ^ 2))
          - 1 / r * (ζ * D ^ 2 / (r * K) + b / 2 * ζ ^ 2 * D ^ 2 / (r ^ 2 * K ^ 2)) =
        -(D ^ 2 * nordQ b (r * K) ζ) / (r ^ 3 * K ^ 2) := by
  have hW : ∀ z, nordWelfare r K b D z = D ^ 2 * nordG b (r * K) z / (2 * r ^ 3 * K ^ 2) := by
    intro z; unfold nordWelfare nordPayoff nordDelta nordG; field_simp; ring
  have heq : ζ * D ^ 2 / (r ^ 2 * K) +
      (1 - ζ) / r * (D ^ 2 / (r * K) + b * ζ * D ^ 2 / (r ^ 2 * K ^ 2)) -
      1 / r * (ζ * D ^ 2 / (r * K) + b / 2 * ζ ^ 2 * D ^ 2 / (r ^ 2 * K ^ 2)) =
      -(D ^ 2 * nordQ b (r * K) ζ) / (r ^ 3 * K ^ 2) := by
    unfold nordQ; field_simp; ring
  refine ⟨hW ζ, ?_, heq⟩
  rw [heq, funext hW]
  have hx := hasDerivAt_id' ζ
  have hxx : HasDerivAt (fun x : ℝ => x * x) (1 * ζ + ζ * 1) ζ := hx.mul hx
  have hxxx : HasDerivAt (fun x : ℝ => x * x * x) ((1 * ζ + ζ * 1) * ζ + ζ * ζ * 1) ζ :=
    hxx.mul hx
  have hG : HasDerivAt (fun x => nordG b (r * K) x) (2 * (r * K) * 1 - r * K * (1 * ζ + ζ * 1)
      + b * ((1 * ζ + ζ * 1) - ((1 * ζ + ζ * 1) * ζ + ζ * ζ * 1))) ζ :=
    ((hx.const_mul (2 * (r * K))).sub (hxx.const_mul (r * K))).add ((hxx.sub hxxx).const_mul b)
  have := (hG.const_mul (D ^ 2)).div_const (2 * r ^ 3 * K ^ 2)
  refine this.congr_deriv ?_
  unfold nordQ; field_simp; ring

/-- The root `ζ*` of the Answer's quadratic: `q(ζ*) = 0`, `2/3 < ζ* < 1`, and for `ζ ≥ 0`,
`q(ζ) < 0` iff `ζ < ζ*` and `q(ζ) > 0` iff `ζ > ζ*` (`b, κ > 0`). -/
theorem nord_zeta_spec {b κ : ℝ} (hb : 0 < b) (hκ : 0 < κ) :
    nordQ b κ (nordZeta b κ) = 0 ∧ 2 / 3 < nordZeta b κ ∧ nordZeta b κ < 1 ∧
      ∀ ζ, 0 ≤ ζ → (nordQ b κ ζ < 0 ↔ ζ < nordZeta b κ) ∧ (0 < nordQ b κ ζ ↔ nordZeta b κ < ζ) := by
  set s := Real.sqrt ((κ - b) ^ 2 + 6 * b * κ) with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = (κ - b) ^ 2 + 6 * b * κ := Real.sq_sqrt (by positivity)
  have hz : nordZeta b κ = (b - κ + s) / (3 * b) := rfl
  have hq0 : nordQ b κ (nordZeta b κ) = 0 := by
    have : nordQ b κ (nordZeta b κ) * (6 * b) = s ^ 2 - (κ - b) ^ 2 - 6 * b * κ := by
      rw [hz]; unfold nordQ; field_simp; ring
    rw [hs2] at this
    have h6 : (6 * b) ≠ 0 := by positivity
    have : nordQ b κ (nordZeta b κ) * (6 * b) = 0 := by rw [this]; ring
    exact (mul_eq_zero.1 this).resolve_right h6
  have hlo : 2 / 3 < nordZeta b κ := by
    rw [hz, lt_div_iff₀ (by positivity)]
    nlinarith
  have hhi : nordZeta b κ < 1 := by
    rw [hz, div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨hq0, hlo, hhi, fun ζ hζ => ?_⟩
  have hfac : nordQ b κ ζ = (ζ - nordZeta b κ) *
      (3 / 2 * b * (ζ + nordZeta b κ) + κ - b) := by
    have : nordQ b κ ζ - nordQ b κ (nordZeta b κ) = (ζ - nordZeta b κ) *
        (3 / 2 * b * (ζ + nordZeta b κ) + κ - b) := by unfold nordQ; ring
    rw [hq0, sub_zero] at this
    exact this
  have hpos : 0 < 3 / 2 * b * (ζ + nordZeta b κ) + κ - b := by nlinarith
  rw [hfac]
  constructor
  · constructor
    · intro h
      by_contra h'
      push Not at h'
      have := mul_nonneg (sub_nonneg.2 h') hpos.le
      linarith
    · intro h
      exact mul_neg_of_neg_of_pos (by linarith) hpos
  · constructor
    · intro h
      by_contra h'
      push Not at h'
      have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h') hpos.le
      linarith
    · intro h
      exact mul_pos (by linarith) hpos

/-- **Exercise 10.4, the optimal patent** (Tirole, p. 392; Answer p. 416). With `r, K, b > 0`
and `D = 1 − bc̄ ≠ 0`, `ζ* ∈ (2/3, 1)` uniquely maximises welfare over all `ζ ≥ 0` (in
particular over `[0, 1]`, which covers every patent length, `ζ = 1` being an infinite patent):
`W(ζ*) − W(ζ) = D²(ζ* − ζ)²(b(ζ + 2ζ* − 1) + rK)/(2r³K²)`. The optimal length
`T* = −ln(1 − ζ*)/r` is finite, exceeds `(ln 3)/r`, and uniquely maximises `W(1 − e^{−rT})` over
`T ≥ 0`; it does not depend on `c̄` (only on `b`, `r`, `K`). -/
theorem exercise_10_4 {r K b D : ℝ} (hr : 0 < r) (hK : 0 < K) (hb : 0 < b) (hD : D ≠ 0) :
    nordQ b (r * K) (nordZeta b (r * K)) = 0 ∧
      nordZeta b (r * K) ∈ Set.Ioo (2 / 3 : ℝ) 1 ∧
      (∀ ζ, 0 ≤ ζ → ζ ≠ nordZeta b (r * K) →
        nordWelfare r K b D ζ < nordWelfare r K b D (nordZeta b (r * K))) ∧
      1 - Real.exp (-r * nordT r K b) = nordZeta b (r * K) ∧
      Real.log 3 / r < nordT r K b ∧
      ∀ T, 0 ≤ T → T ≠ nordT r K b →
        nordWelfare r K b D (1 - Real.exp (-r * T)) <
          nordWelfare r K b D (1 - Real.exp (-r * nordT r K b)) := by
  have hκ : 0 < r * K := mul_pos hr hK
  obtain ⟨hq0, hlo, hhi, -⟩ := nord_zeta_spec hb hκ
  set z := nordZeta b (r * K) with hzdef
  have hopt : ∀ ζ, 0 ≤ ζ → ζ ≠ z → nordWelfare r K b D ζ < nordWelfare r K b D z := by
    intro ζ hζ hne
    rw [(exercise_10_4_welfare hr hK ζ).1, (exercise_10_4_welfare hr hK z).1]
    apply div_lt_div_of_pos_right _ (by positivity)
    have hG : nordG b (r * K) z - nordG b (r * K) ζ =
        (z - ζ) ^ 2 * (b * (ζ + 2 * z - 1) + r * K) - 2 * (z - ζ) * nordQ b (r * K) z := by
      unfold nordG nordQ; ring
    rw [hq0, mul_zero, sub_zero] at hG
    have h1 : 0 < (z - ζ) ^ 2 := by
      have : z - ζ ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
      positivity
    have h2 : 0 < b * (ζ + 2 * z - 1) + r * K := by nlinarith
    have h3 : 0 < D ^ 2 := by positivity
    have : 0 < nordG b (r * K) z - nordG b (r * K) ζ := by rw [hG]; positivity
    nlinarith
  have hz1 : 0 < 1 - z := by linarith
  have hTz : 1 - Real.exp (-r * nordT r K b) = z := by
    rw [nordT, ← hzdef]
    have : -r * (-Real.log (1 - z) / r) = Real.log (1 - z) := by field_simp
    rw [this, Real.exp_log hz1]; ring
  refine ⟨hq0, ⟨hlo, hhi⟩, hopt, hTz, ?_, fun T hT hne => ?_⟩
  · rw [nordT, ← hzdef, div_lt_div_iff_of_pos_right hr, lt_neg, ← Real.log_inv]
    apply Real.log_lt_log hz1
    rw [show (3 : ℝ)⁻¹ = 1 / 3 by norm_num]
    linarith
  · rw [hTz]
    apply hopt
    · have : Real.exp (-r * T) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      linarith
    · intro h
      apply hne
      have he : Real.exp (-r * T) = Real.exp (-r * nordT r K b) := by linarith
      have := Real.exp_injective he
      have : r * T = r * nordT r K b := by linarith
      exact mul_left_cancel₀ hr.ne' this

/-- The comparative statics of `ζ*`: strictly decreasing in `b`, strictly increasing in
`κ = rK`. -/
theorem nord_zeta_mono {b₁ b₂ κ₁ κ₂ : ℝ} (hb₁ : 0 < b₁) (hκ₁ : 0 < κ₁) :
    (b₁ < b₂ → nordZeta b₂ κ₁ < nordZeta b₁ κ₁) ∧ (κ₁ < κ₂ → nordZeta b₁ κ₁ < nordZeta b₁ κ₂) := by
  obtain ⟨hq1, hlo1, hhi1, -⟩ := nord_zeta_spec hb₁ hκ₁
  constructor
  · intro hb
    obtain ⟨-, -, -, hs2⟩ := nord_zeta_spec (by linarith : 0 < b₂) hκ₁
    have hz0 : 0 ≤ nordZeta b₁ κ₁ := by linarith
    apply ((hs2 _ hz0).2).1
    have : nordQ b₂ κ₁ (nordZeta b₁ κ₁) = nordQ b₁ κ₁ (nordZeta b₁ κ₁) +
        (b₂ - b₁) * (nordZeta b₁ κ₁ * (3 / 2 * nordZeta b₁ κ₁ - 1)) := by unfold nordQ; ring
    rw [this, hq1, zero_add]
    apply mul_pos (by linarith)
    apply mul_pos (by linarith)
    linarith
  · intro hκ
    obtain ⟨-, -, -, hs2⟩ := nord_zeta_spec hb₁ (by linarith : 0 < κ₂)
    have hz0 : 0 ≤ nordZeta b₁ κ₁ := by linarith
    apply ((hs2 _ hz0).1).1
    have : nordQ b₁ κ₂ (nordZeta b₁ κ₁) = nordQ b₁ κ₁ (nordZeta b₁ κ₁) +
        (κ₂ - κ₁) * (nordZeta b₁ κ₁ - 1) := by unfold nordQ; ring
    rw [this, hq1, zero_add]
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

/-- **Exercise 10.4, comparative statics** (Tirole, p. 392; Answer p. 416). `T*` strictly
decreases with `b` (`dζ/db < 0`: a lower elasticity of demand `bc̄/(1 − bc̄)` at the price `c̄`,
which increases with `b`, calls for a longer patent) and strictly increases with `K` (on which
the Answer is silent). -/
theorem exercise_10_4_statics {r K b₁ b₂ K₁ K₂ ch : ℝ} (hr : 0 < r) (hK : 0 < K) (hb₁ : 0 < b₁)
    (hK₁ : 0 < K₁) :
    (b₁ < b₂ → nordT r K b₂ < nordT r K b₁) ∧ (K₁ < K₂ → nordT r K₁ b₁ < nordT r K₂ b₁) ∧
      (0 < ch → b₁ < b₂ → b₂ * ch < 1 →
        b₁ * ch / (1 - b₁ * ch) < b₂ * ch / (1 - b₂ * ch)) := by
  have hT : ∀ {z₁ z₂ : ℝ}, z₁ < z₂ → z₂ < 1 →
      -Real.log (1 - z₁) / r < -Real.log (1 - z₂) / r := by
    intro z₁ z₂ h h1
    apply div_lt_div_of_pos_right _ hr
    have := Real.log_lt_log (by linarith : 0 < 1 - z₂) (by linarith : 1 - z₂ < 1 - z₁)
    linarith
  refine ⟨fun hb => ?_, fun hk => ?_, fun hc hb hb1 => ?_⟩
  · have hκ : 0 < r * K := mul_pos hr hK
    exact hT ((nord_zeta_mono (κ₂ := r * K) hb₁ hκ).1 hb) (nord_zeta_spec hb₁ hκ).2.2.1
  · have hκ : 0 < r * K₁ := mul_pos hr hK₁
    have hκ₂ : 0 < r * K₂ := mul_pos hr (by linarith)
    exact hT ((nord_zeta_mono (b₂ := b₁) hb₁ hκ).2 (mul_lt_mul_of_pos_left hk hr))
      (nord_zeta_spec hb₁ hκ₂).2.2.1
  · have h1 : b₁ * ch < b₂ * ch := mul_lt_mul_of_pos_right hb hc
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-! ### §10.1.4 Monopoly threatened by entry (pp. 392-394) -/

/-- **Equation (10.1)** (Tirole, p. 393), the efficiency effect: `Πᵐ(c̲) ≥ Πᵈ(c̄, c̲) + Πᵈ(c̲, c̄)`
(a monopolist does not make less profit than two noncolluding duopolists). It is an
assumption "to be verified for each competitive model". -/
def EfficiencyEffect (Pm PdInc PdEnt : ℝ) : Prop := PdInc + PdEnt ≤ Pm

/-- The entrant's value of the innovation `Vᶜ = Πᵈ(c̲, c̄)/r` (Tirole, p. 393). -/
noncomputable def viEntrantValue (r PdEnt : ℝ) : ℝ := PdEnt / r

/-- The incumbent monopolist's value `Vᵐ = [Πᵐ(c̲) − Πᵈ(c̄, c̲)]/r` (Tirole, p. 393). -/
noncomputable def viIncumbentValue (r Pm PdInc : ℝ) : ℝ := (Pm - PdInc) / r

/-- **Claim** (Tirole, §10.1.4, p. 393). The values as present values: the entrant gains the
flow `Πᵈ(c̲, c̄)` from `0`; the incumbent compares `Πᵐ(c̲)` (it adopts) with `Πᵈ(c̄, c̲)` (the
entrant adopts). When only the entrant can acquire the technology and Bertrand competition
prevails (§10.1.3), `Vᶜ` is the entrant's value with `Πᵈ(c̲, c̄) = Πᶜ`. -/
theorem claim_10_1_j {r : ℝ} (hr : 0 < r) (Pm PdInc PdEnt : ℝ) (D pm : ℝ → ℝ) (cl ch : ℝ) :
    pvTail r 0 PdEnt = viEntrantValue r PdEnt ∧
      pvTail r 0 Pm - pvTail r 0 PdInc = viIncumbentValue r Pm PdInc ∧
      viValueComp r D pm cl ch = viEntrantValue r (viCompProfit D pm cl ch) := by
  refine ⟨vi_pvTail_zero hr _, ?_, rfl⟩
  rw [vi_pvTail_zero hr, vi_pvTail_zero hr, viIncumbentValue]; ring

/-- **Equation (10.1), homogeneous Bertrand** (Tirole, p. 393). The entrant with `c̲` against
the incumbent at `c̄`: the incumbent earns `Πᵈ(c̄, c̲) = 0` and the entrant `Πᶜ`, at the price
`min(c̄, pᵐ(c̲))`; (10.1) holds since the monopolist can charge the same price. -/
theorem eq_10_1_bertrand {D pm : ℝ → ℝ} (hm : IsMonoPriceFn D pm) (cl ch : ℝ) :
    EfficiencyEffect (viMonoProfit D pm cl) 0 (viCompProfit D pm cl ch) := by
  unfold EfficiencyEffect viCompProfit viMonoProfit
  rw [zero_add]
  exact hm cl _

open TIO.ShortRunPriceCompetition in
/-- **Equation (10.1), linear Cournot** (Tirole, p. 393). Inverse demand `P = a − Q`, incumbent
cost `c̄`, entrant cost `c̲ ≤ c̄`, `a − 2c̄ + c̲ ≥ 0`: the Cournot equilibrium (Ch 8's
`pp_cournot_lin`) gives `Πᵈ(c̄, c̲) = ((a − 2c̄ + c̲)/3)²` and `Πᵈ(c̲, c̄) = ((a − 2c̲ + c̄)/3)²`;
the monopoly output `(a − c̲)/2` is a global best response to zero output with profit
`((a − c̲)/2)²`, and (10.1) holds. -/
theorem eq_10_1_cournot {a cl ch : ℝ} (hle : cl ≤ ch) (h1 : 0 ≤ a - 2 * ch + cl) :
    IsCourEqm (fun Q => a - Q) (fun q => ch * q) (fun q => cl * q)
        ((a - 2 * ch + cl) / 3) ((a - 2 * cl + ch) / 3) ∧
      IsCourBR (fun Q => a - Q) (fun q => cl * q) 0 ((a - cl) / 2) ∧
      courProfit (fun Q => a - Q) (fun q => cl * q) ((a - cl) / 2) 0 = ((a - cl) / 2) ^ 2 ∧
      EfficiencyEffect (((a - cl) / 2) ^ 2)
        (courProfit (fun Q => a - Q) (fun q => ch * q) ((a - 2 * ch + cl) / 3)
          ((a - 2 * cl + ch) / 3))
        (courProfit (fun Q => a - Q) (fun q => cl * q) ((a - 2 * cl + ch) / 3)
          ((a - 2 * ch + cl) / 3)) := by
  obtain ⟨heq, hp1, hp2⟩ := pp_cournot_lin (a := a) (c₁ := ch) (c₂ := cl) h1 (by linarith)
  have hmon : courProfit (fun Q => a - Q) (fun q => cl * q) ((a - cl) / 2) 0 =
      ((a - cl) / 2) ^ 2 := by unfold courProfit; ring
  refine ⟨heq, ⟨by linarith, fun y _ => ?_⟩, hmon, ?_⟩
  · rw [hmon]
    unfold courProfit
    nlinarith [sq_nonneg (y - (a - cl) / 2)]
  · unfold EfficiencyEffect
    rw [hp1, hp2]
    nlinarith [mul_nonneg h1 (by linarith : (0 : ℝ) ≤ a - cl + 10 * (ch - cl))]

/-- **Footnote 6** (Tirole, p. 393). The efficiency effect was met in the persistence of
monopoly, §8.6.2: in Ch 8's linear city a two-store monopolist earns `s̄ − t/2`, more than the
two duopolists' `t/2 + t/2` (`claim_8_6_v`), and in Ch 8's Cournot example (`footnote_8_93`,
`P = 10 − Q`, costs `1` and `2`) the monopoly profit `81/4` exceeds the duopoly industry profit;
both are instances of (10.1), the first strictly. -/
theorem footnote_10_6 {sbar t r T f P0 : ℝ} (ht : 0 < t) (hs : 2 * t < sbar) (hr : 0 < r) :
    EfficiencyEffect (sbar - t / 2) (t / 2) (t / 2) ∧ t / 2 + t / 2 < sbar - t / 2 ∧
      EfficiencyEffect
        (TIO.ShortRunPriceCompetition.courProfit (fun Q => 10 - Q) (fun q => q) (9 / 2) 0)
        (TIO.ShortRunPriceCompetition.courProfit (fun Q => 10 - Q) (fun q => q) (10 / 3) (7 / 3))
        (TIO.ShortRunPriceCompetition.courProfit (fun Q => 10 - Q) (fun q => 2 * q) (7 / 3)
          (10 / 3)) := by
  have h := (claim_8_6_v (r := r) (T := T) (f := f) (P0 := P0) ht hs hr).2.2.1
  have h93 := footnote_8_93.2.2.2.2.2.2.2.2.2
  exact ⟨by unfold EfficiencyEffect; linarith, by linarith, h93.le⟩

open TIO.ShortRunPriceCompetition MWG.MarketPower in
/-- **Claim** (Tirole, §10.1.4, p. 393). The monopolist does not necessarily do strictly
better: for a drastic innovation the entrant, pricing at `pᵐ(c̲)`, completely eliminates the
monopolist (Ch 5's `exercise_5_1_iv_drastic`: `(pᵐ(c̲), p₂)` is a Bertrand equilibrium for every
`p₂ > pᵐ(c̲)`, `p₂ ≥ c̄`, with profits `Πᵐ(c̲)` and `0`), so `Πᵈ(c̄, c̲) = 0`,
`Πᵈ(c̲, c̄) = Πᵐ(c̲)` and (10.1) holds with equality. Tirole writes `pᵐ(c̲) < c̄`; the statement
holds for the drastic case `pᵐ(c̲) ≤ c̄` of p. 391. -/
theorem claim_10_1_k {D pm : ℝ → ℝ} (hT : IsTiroleDemand D) (hm : IsMonoPriceFn D pm)
    {cl ch : ℝ} (hdr : IsDrastic pm cl ch) :
    (∀ p₂, pm cl < p₂ → ch ≤ p₂ → IsBertrandEqm D cl ch (pm cl) p₂ ∧
      mbProfit D cl (pm cl) p₂ = viMonoProfit D pm cl ∧ mbProfit D ch p₂ (pm cl) = 0) ∧
      viCompProfit D pm cl ch = viMonoProfit D pm cl ∧
      0 + viCompProfit D pm cl ch = viMonoProfit D pm cl := by
  have hc : viCompProfit D pm cl ch = viMonoProfit D pm cl := by
    rw [viCompProfit, viCompPrice, min_eq_right hdr, viMonoProfit]
  refine ⟨fun p₂ h1 h2 => ?_, hc, by rw [zero_add, hc]⟩
  exact (exercise_5_1_iv_drastic hT (hm cl) hdr).1 p₂ h1 h2

/-- The incumbent's payoff in a second-price auction for the patent, ties to the incumbent:
value `v`, bid `bI`, entrant's bid `bE`. -/
noncomputable def gnIncPayoff (v bI bE : ℝ) : ℝ := if bE ≤ bI then v - bE else 0

/-- The entrant's payoff in the same auction (it wins only with a strictly higher bid). -/
noncomputable def gnEntPayoff (v bE bI : ℝ) : ℝ := if bI < bE then v - bI else 0

/-- **Claim** (Tirole, §10.1.4, p. 393). (10.1) implies `Vᵐ ≥ Vᶜ`: the monopolist's incentive
to remain a monopolist exceeds the entrant's incentive to become a duopolist, with equality
when (10.1) holds with equality (the drastic case, `claim_10_1_k`). If both bid for the
innovation (Gilbert-Newbery), in a second-price auction (ties to the incumbent, our choice)
bidding one's value is weakly dominant for each firm, and with truthful bids the monopolist
obtains the property right and pays the entrant's value `Πᵈ(c̲, c̄)/r`, remaining a
monopolist. -/
theorem claim_10_1_l {r Pm PdInc PdEnt : ℝ} (hr : 0 < r) (h : EfficiencyEffect Pm PdInc PdEnt) :
    viEntrantValue r PdEnt ≤ viIncumbentValue r Pm PdInc ∧
      (PdInc + PdEnt = Pm → viEntrantValue r PdEnt = viIncumbentValue r Pm PdInc) ∧
      (∀ v bI bE, gnIncPayoff v bI bE ≤ gnIncPayoff v v bE) ∧
      (∀ v bE bI, gnEntPayoff v bE bI ≤ gnEntPayoff v v bI) ∧
      gnEntPayoff (viEntrantValue r PdEnt) (viEntrantValue r PdEnt)
          (viIncumbentValue r Pm PdInc) = 0 ∧
      gnIncPayoff (viIncumbentValue r Pm PdInc) (viIncumbentValue r Pm PdInc)
          (viEntrantValue r PdEnt) = viIncumbentValue r Pm PdInc - PdEnt / r := by
  have hle : viEntrantValue r PdEnt ≤ viIncumbentValue r Pm PdInc := by
    unfold viEntrantValue viIncumbentValue EfficiencyEffect at *
    apply div_le_div_of_nonneg_right _ hr.le
    linarith
  refine ⟨hle, fun he => ?_, fun v bI bE => ?_, fun v bE bI => ?_, ?_, ?_⟩
  · unfold viEntrantValue viIncumbentValue; rw [← he]; ring
  · unfold gnIncPayoff
    split_ifs <;> linarith
  · unfold gnEntPayoff
    split_ifs <;> linarith
  · unfold gnEntPayoff
    split_ifs with h
    · exact absurd h (not_lt.2 hle)
    · rfl
  · have hle' : PdEnt / r ≤ viIncumbentValue r Pm PdInc := hle
    simp only [gnIncPayoff, viEntrantValue, hle', ↓reduceIte]

/-- **Claim** (Tirole, §10.1.4, pp. 393-394), patent shelving (Gilbert-Newbery). A technology
with cost `c' ≥ c̄` is of no use to the monopolist (`Πᵐ(c') ≤ Πᵐ(c̄)` when `D(pᵐ(c')) ≥ 0`),
but in the hands of an entrant (Bertrand, `c' < pᵐ(c̄)`) it forces the monopolist to the limit
price `c'`, profit `Πᵈ(c̄, c') = (c' − c̄)D(c')`, strictly below `Πᵐ(c̄)` when `pᵐ(c̄)` is the
unique monopoly price; so the monopolist's value of acquiring the patent only to prevent entry,
`[Πᵐ(c̄) − Πᵈ(c̄, c')]/r`, is positive. -/
theorem claim_10_1_m {r : ℝ} (hr : 0 < r) {D pm : ℝ → ℝ} (hm : IsMonoPriceFn D pm)
    {ch c' : ℝ} (hc : ch ≤ c') (hnn : 0 ≤ D (pm c')) (hlim : c' < pm ch)
    (huniq : ∀ p, p ≠ pm ch → (p - ch) * D p < viMonoProfit D pm ch) :
    viMonoProfit D pm c' ≤ viMonoProfit D pm ch ∧
      viCompProfit D pm ch c' = (c' - ch) * D c' ∧
      0 < viIncumbentValue r (viMonoProfit D pm ch) (viCompProfit D pm ch c') := by
  have hcp : viCompProfit D pm ch c' = (c' - ch) * D c' := by
    rw [viCompProfit, viCompPrice, min_eq_left hlim.le]
  refine ⟨vi_monoProfit_anti hm hc hnn, hcp, ?_⟩
  unfold viIncumbentValue
  rw [hcp]
  exact div_pos (by linarith [huniq c' hlim.ne]) hr

end TIO.ResearchDevelopment
