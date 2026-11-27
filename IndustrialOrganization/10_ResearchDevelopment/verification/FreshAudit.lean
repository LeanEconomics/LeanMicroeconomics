import TIOEntryAccommodationExit.Preemption
import TIOShortRunPriceCompetition.BertrandParadox
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import TIOShortRunPriceCompetition.StrategicInteraction
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Patent races: the memoryless model

Tirole, §10.2.1 (pp. 394-396), footnotes 8-13, Exercise 10.5 and its Answer with equations
(10.4) and (10.5) (pp. 416-417).

* **The memoryless race.** Firm `i` discovers at the hazard rate `h(xᵢ)`. The probability that
  nobody has discovered by `t` is `e^{−[h(x₁)+h(x₂)]t}`, the unique solution of the hazard
  equation (`claim_10_2_a`); firm `i` is first with probability `h(xᵢ)/(h(x₁)+h(x₂))`.
* **Values as Lebesgue integrals.** `V₁`, `V₂` are defined as Tirole's integrals over `(0, ∞)`
  and their closed forms are proved (`claim_10_2_b`, `claim_10_2_c`), with the expected-value
  decomposition and the stationarity of the continuation game (`claim_10_2_stationary`).
* **Equilibrium.** Nash equilibrium (`prIsNash`, bridged to Ch 5's `IsNashPair`); at an interior
  point the first-order condition plus concavity of `h` gives a GLOBAL best response
  (`pr_global_br`). The replacement effect (`claim_10_2_f`); Reinganum's result `x₁* < x₂*` in
  the drastic case at every interior equilibrium (`claim_10_2_g`), with a concrete equilibrium
  for `h = √·` (`claim_10_2_g_instance`); the entrant is more likely to win (`claim_10_2_h`);
  footnote 13's linear limit `λh(x/λ) → x h'(0)`. For the concrete `h = √·` and the family
  `λh(x/λ)` (`prSqrtFamily`): above an explicit threshold in `λ`, every interior equilibrium of a
  nondrastic race (strict efficiency effect) has `x₁* > x₂*` and the incumbent wins with
  probability above `1/2` (`claim_10_2_i`, instance `claim_10_2_i_instance`), and the total
  hazard exceeds any given level ("very fast innovation", `footnote_10_13_fast`).
* **Exercise 10.5** (Lee-Wilde). Profit, (10.4), unique best response (strictly quasi-concave
  profit; the Answer's "strictly concave" is false, counterexample), upward-sloping reaction
  curve, (10.5), existence of the symmetric equilibrium, `dx*/dn > 0` and socially excessive
  R&D (per-lab intensity above the planner's).

Departures (see the corrections file): equilibrium strategies are restricted to constant
intensities (Tirole's memorylessness argument); "socially too much R&D" is proved for the
planner choosing a common intensity for the `n` labs; the reaction curve is upward sloping for
`n ≥ 2` (flat for `n = 1`); the large-scale results of p. 396 and footnote 13 are proved for
`h = √·` only, at interior equilibria.
-/

namespace TIO.ResearchDevelopment

/-! ### Discounting a constant flow under a constant hazard -/

/-- `∫₀^∞ e^{−rt} e^{−at} K dt = K/(r + a)` whenever `r + a > 0`. -/
theorem pr_integral {r a : ℝ} (h : 0 < r + a) (K : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-r * t) * Real.exp (-a * t) * K = K / (r + a) := by
  have hf : (fun t : ℝ => Real.exp (-r * t) * Real.exp (-a * t) * K) =
      fun t => K * Real.exp (-(r + a) * t) := by
    funext t
    rw [← Real.exp_add, show -r * t + -a * t = -(r + a) * t by ring, mul_comm]
  have h0 := TIO.EntryAccommodationExit.pvTail_eq h 0 K
  unfold TIO.EntryAccommodationExit.pvTail at h0
  rw [hf, h0, mul_zero, Real.exp_zero, mul_one]

/-- The same integral started at a date `s`, rescaled by `e^{(r+a)s}`. -/
theorem pr_integral_from {r a : ℝ} (h : 0 < r + a) (K s : ℝ) :
    Real.exp ((r + a) * s) *
      ∫ t in Set.Ioi s, Real.exp (-r * t) * Real.exp (-a * t) * K = K / (r + a) := by
  have hf : (fun t : ℝ => Real.exp (-r * t) * Real.exp (-a * t) * K) =
      fun t => K * Real.exp (-(r + a) * t) := by
    funext t
    rw [← Real.exp_add, show -r * t + -a * t = -(r + a) * t by ring, mul_comm]
  have h0 := TIO.EntryAccommodationExit.pvTail_eq h s K
  unfold TIO.EntryAccommodationExit.pvTail at h0
  rw [hf, h0, mul_div_assoc', mul_left_comm, ← Real.exp_add,
    show (r + a) * s + -(r + a) * s = 0 by ring, Real.exp_zero, mul_one]

/-! ### §10.2.1 The memoryless race (p. 395) -/

/-- **Claim** (Tirole, §10.2.1, p. 395). In the Poisson race started at date `0`, firm `i`
discovers at the constant hazard rate `hᵢ = h(xᵢ)`, independently of its rival. (i) The
probability that nobody has discovered by `t` is `e^{−h₁t} e^{−h₂t} = e^{−(h₁+h₂)t}`;
(ii) it is the unique solution `S` of the hazard equation `S' = −(h₁ + h₂)S`, `S(0) = 1`. -/
theorem claim_10_2_a (h₁ h₂ : ℝ) :
    (∀ t, Real.exp (-h₁ * t) * Real.exp (-h₂ * t) = Real.exp (-(h₁ + h₂) * t)) ∧
      ∀ S : ℝ → ℝ, (∀ t, HasDerivAt S (-(h₁ + h₂) * S t) t) → S 0 = 1 →
        ∀ t, S t = Real.exp (-(h₁ + h₂) * t) := by
  refine ⟨fun t => by rw [← Real.exp_add]; ring_nf, fun S hS hS0 t => ?_⟩
  set k := h₁ + h₂
  have hg : ∀ u, HasDerivAt (fun u => S u * Real.exp (k * u)) 0 u := by
    intro u
    have he : HasDerivAt (fun u => Real.exp (k * u)) (Real.exp (k * u) * k) u := by
      simpa using ((hasDerivAt_id u).const_mul k).exp
    convert (hS u).mul he using 1
    ring
  have hc := is_const_of_deriv_eq_zero (fun u => (hg u).differentiableAt)
    (fun u => (hg u).deriv) t 0
  simp only [hS0, mul_zero, Real.exp_zero, mul_one] at hc
  have hpos : Real.exp (k * t) ≠ 0 := (Real.exp_pos _).ne'
  rw [show -k * t = -(k * t) by ring, Real.exp_neg]
  field_simp
  exact hc

/-- Probability that firm `1` is the first to discover: the density of "firm 1 first at `t`" is
`e^{−(h₁+h₂)t} h₁`, and it integrates to `h₁/(h₁ + h₂)`. -/
theorem pr_first_prob {h₁ h₂ : ℝ} (h : 0 < h₁ + h₂) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(h₁ + h₂) * t) * h₁ = h₁ / (h₁ + h₂) := by
  have := pr_integral (r := 0) (a := h₁ + h₂) (by simpa using h) h₁
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, zero_add] at this
  exact this

/-- The monopolist's expected discounted value `V₁(x₁, x₂)` (Tirole, p. 395), defined as the
integral `∫₀^∞ e^{−rt} e^{−[h(x₁)+h(x₂)]t} (Πᵐ(c̄) − x₁ + h(x₁)Πᵐ(c̲)/r + h(x₂)Πᵈ(c̄,c̲)/r) dt`.
Arguments: `Bm = Πᵐ(c̄)`, `Pm = Πᵐ(c̲)`, `Pd1 = Πᵈ(c̄, c̲)`. -/
noncomputable def prV1 (h : ℝ → ℝ) (r Bm Pm Pd1 x₁ x₂ : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-r * t) * Real.exp (-(h x₁ + h x₂) * t) *
    (Bm - x₁ + h x₁ * (Pm / r) + h x₂ * (Pd1 / r))

/-- The entrant's expected discounted value `V₂(x₁, x₂)` (Tirole, p. 395), the integral
`∫₀^∞ e^{−rt} e^{−[h(x₁)+h(x₂)]t} (h(x₂)Πᵈ(c̲,c̄)/r − x₂) dt`; `Pd2 = Πᵈ(c̲, c̄)`. -/
noncomputable def prV2 (h : ℝ → ℝ) (r Pd2 x₁ x₂ : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-r * t) * Real.exp (-(h x₁ + h x₂) * t) *
    (h x₂ * (Pd2 / r) - x₂)

/-- **Claim** (Tirole, §10.2.1, p. 395). The closed form
`V₁ = [Πᵐ(c̄) − x₁ + h(x₁)Πᵐ(c̲)/r + h(x₂)Πᵈ(c̄,c̲)/r] / (r + h(x₁) + h(x₂))`. -/
theorem claim_10_2_b {h : ℝ → ℝ} {r : ℝ} (Bm Pm Pd1 : ℝ) {x₁ x₂ : ℝ}
    (hD : 0 < r + h x₁ + h x₂) :
    prV1 h r Bm Pm Pd1 x₁ x₂ =
      (Bm - x₁ + h x₁ * (Pm / r) + h x₂ * (Pd1 / r)) / (r + h x₁ + h x₂) := by
  unfold prV1
  rw [pr_integral (by linarith), ← add_assoc]

/-- **Claim** (Tirole, §10.2.1, p. 395). The closed form
`V₂ = [h(x₂)Πᵈ(c̲,c̄)/r − x₂] / (r + h(x₁) + h(x₂))`. -/
theorem claim_10_2_c {h : ℝ → ℝ} {r : ℝ} (Pd2 : ℝ) {x₁ x₂ : ℝ} (hD : 0 < r + h x₁ + h x₂) :
    prV2 h r Pd2 x₁ x₂ = (h x₂ * (Pd2 / r) - x₂) / (r + h x₁ + h x₂) := by
  unfold prV2
  rw [pr_integral (by linarith), ← add_assoc]

/-- **Claim** (Tirole, §10.2.1, p. 395), expected-value form of `V₁`. With `h₁ + h₂ > 0` the
discovery date `τ` is exponential with rate `h₁ + h₂`, `E e^{−rτ} = (h₁ + h₂)/(r + h₁ + h₂)`
(an integral against the density), and firm `i` wins with probability `hᵢ/(h₁ + h₂)`:
`V₁ = (Πᵐ(c̄) − x₁)(1 − E e^{−rτ})/r + E e^{−rτ}·[(h₁/(h₁+h₂))Πᵐ(c̲)/r + (h₂/(h₁+h₂))Πᵈ/r]`. -/
theorem claim_10_2_b_expected {h : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (Bm Pm Pd1 : ℝ) {x₁ x₂ : ℝ}
    (hpos : 0 < h x₁ + h x₂) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-r * t) * Real.exp (-(h x₁ + h x₂) * t) *
        (h x₁ + h x₂)) = (h x₁ + h x₂) / (r + (h x₁ + h x₂)) ∧
      prV1 h r Bm Pm Pd1 x₁ x₂ =
        (Bm - x₁) * (1 - (h x₁ + h x₂) / (r + (h x₁ + h x₂))) / r +
          (h x₁ + h x₂) / (r + (h x₁ + h x₂)) *
            (h x₁ / (h x₁ + h x₂) * (Pm / r) + h x₂ / (h x₁ + h x₂) * (Pd1 / r)) := by
  refine ⟨pr_integral (by linarith) _, ?_⟩
  rw [claim_10_2_b Bm Pm Pd1 (by linarith)]
  have h1 : r + (h x₁ + h x₂) ≠ 0 := by linarith
  have h2 : r + h x₁ + h x₂ ≠ 0 := by linarith
  have h3 : h x₁ + h x₂ ≠ 0 := hpos.ne'
  have h4 : r ≠ 0 := hr.ne'
  field_simp
  ring

/-- **Claim** (Tirole, §10.2.1, p. 395: "the game starting at that moment is identical to the
initial game"). With constant intensities, the value at any date `s` conditional on no discovery
before `s` (discounted to `s`, divided by the survival probability `e^{−(h₁+h₂)s}`) equals the
value at date `0`, for every flow `K`. -/
theorem claim_10_2_stationary {r h₁ h₂ : ℝ} (hD : 0 < r + (h₁ + h₂)) (K s : ℝ) :
    Real.exp (r * s) / Real.exp (-(h₁ + h₂) * s) *
        (∫ t in Set.Ioi s, Real.exp (-r * t) * Real.exp (-(h₁ + h₂) * t) * K) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-r * t) * Real.exp (-(h₁ + h₂) * t) * K := by
  rw [pr_integral hD, ← pr_integral_from hD K s, ← Real.exp_sub]
  congr 2
  ring

/-! ### Equilibrium -/

/-- **Claim** (Tirole, §10.2.1, p. 395: definition). A Nash equilibrium of the race in
(constant) research intensities: `xᵢ* ≥ 0` maximises `Vᵢ` over `xᵢ ≥ 0` given `xⱼ*`. -/
def prIsNash (h : ℝ → ℝ) (r Bm Pm Pd1 Pd2 x₁ x₂ : ℝ) : Prop :=
  0 ≤ x₁ ∧ 0 ≤ x₂ ∧ (∀ y, 0 ≤ y → prV1 h r Bm Pm Pd1 y x₂ ≤ prV1 h r Bm Pm Pd1 x₁ x₂) ∧
    ∀ y, 0 ≤ y → prV2 h r Pd2 x₁ y ≤ prV2 h r Pd2 x₁ x₂

/-- **Claim** (Tirole, §10.2.1, p. 395) `claim_10_2_d`: `prIsNash` is Ch 5's Nash equilibrium
(`IsNashPair`, p. 206) of the game with action sets `{x // 0 ≤ x}` and payoffs `V₁`, `V₂`. -/
theorem claim_10_2_d (h : ℝ → ℝ) (r Bm Pm Pd1 Pd2 : ℝ) (x₁ x₂ : {x : ℝ // 0 ≤ x}) :
    prIsNash h r Bm Pm Pd1 Pd2 x₁.1 x₂.1 ↔
      TIO.ShortRunPriceCompetition.IsNashPair
        (fun a b : {x : ℝ // 0 ≤ x} => prV1 h r Bm Pm Pd1 a.1 b.1)
        (fun a b : {x : ℝ // 0 ≤ x} => prV2 h r Pd2 b.1 a.1) x₁ x₂ := by
  constructor
  · rintro ⟨-, -, h1, h2⟩
    exact ⟨fun b => h1 b.1 b.2, fun b => h2 b.1 b.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨x₁.2, x₂.2, fun y hy => h1 ⟨y, hy⟩, fun y hy => h2 ⟨y, hy⟩⟩

/-- The ratio form shared by `V₁`, `V₂` and the profit of Exercise 10.5:
`W(y) = (a − y + m h(y)) / (c + h(y))`. -/
noncomputable def prW (h : ℝ → ℝ) (a m c y : ℝ) : ℝ := (a - y + m * h y) / (c + h y)

/-- The numerator of `W'(y)` when `h'(y) = d`. -/
def prNum (h : ℝ → ℝ) (a m c d y : ℝ) : ℝ :=
  (-1 + m * d) * (c + h y) - (a - y + m * h y) * d

theorem pr_V1_eq_W {h : ℝ → ℝ} {r : ℝ} (Bm Pm Pd1 : ℝ) {x₁ x₂ : ℝ}
    (hD : 0 < r + h x₁ + h x₂) :
    prV1 h r Bm Pm Pd1 x₁ x₂ = prW h (Bm + h x₂ * (Pd1 / r)) (Pm / r) (r + h x₂) x₁ := by
  rw [claim_10_2_b Bm Pm Pd1 hD]
  unfold prW
  congr 1 <;> ring

theorem pr_V2_eq_W {h : ℝ → ℝ} {r : ℝ} (Pd2 : ℝ) {x₁ x₂ : ℝ} (hD : 0 < r + h x₁ + h x₂) :
    prV2 h r Pd2 x₁ x₂ = prW h 0 (Pd2 / r) (r + h x₁) x₂ := by
  rw [claim_10_2_c Pd2 hD]
  unfold prW
  congr 1
  ring

/-- The derivative of `W`: `W'(y) = prNum/(c + h(y))²`. -/
theorem pr_W_hasDerivAt {h : ℝ → ℝ} {a m c d y : ℝ} (hd : HasDerivAt h d y)
    (hD : c + h y ≠ 0) :
    HasDerivAt (prW h a m c) (prNum h a m c d y / (c + h y) ^ 2) y := by
  have hN : HasDerivAt (fun y => a - y + m * h y) (-1 + m * d) y :=
    (((hasDerivAt_const y a).sub (hasDerivAt_id' y)).add (hd.const_mul m)).congr_deriv
      (by ring)
  have hDen : HasDerivAt (fun y => c + h y) d y := hd.const_add c
  have := hN.div hDen hD
  unfold prW prNum
  exact this

/-- The first-order condition `W'(y) = 0` in the form `d (m − W(y)) = 1`. -/
theorem pr_foc_iff {h : ℝ → ℝ} {a m c d y : ℝ} (hD : 0 < c + h y) :
    prNum h a m c d y = 0 ↔ d * (m - prW h a m c y) = 1 := by
  unfold prNum prW
  have hD' := hD.ne'
  constructor
  · intro h0
    field_simp
    linarith
  · intro h1
    field_simp at h1
    linarith

/-- Tangent-line inequality for a concave `h` on `[0, ∞)` differentiable at `x ≥ 0`. -/
theorem pr_tangent {h : ℝ → ℝ} (hc : ConcaveOn ℝ (Set.Ici 0) h) {x d : ℝ} (hx : 0 ≤ x)
    (hd : HasDerivAt h d x) {y : ℝ} (hy : 0 ≤ y) : h y ≤ h x + d * (y - x) := by
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · have h1 := hc.le_slope_of_hasDerivAt (Set.mem_Ici.2 hy) (Set.mem_Ici.2 hx) hlt hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at h1
    nlinarith
  · simp
  · have h1 := hc.slope_le_of_hasDerivAt (Set.mem_Ici.2 hx) (Set.mem_Ici.2 hy) hgt hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at h1
    nlinarith

/-- Strict tangent-line inequality for a strictly concave `h`. -/
theorem pr_tangent_strict {h : ℝ → ℝ} (hc : StrictConcaveOn ℝ (Set.Ici 0) h) {x d : ℝ}
    (hx : 0 ≤ x) (hd : HasDerivAt h d x) {y : ℝ} (hy : 0 ≤ y) (hne : y ≠ x) :
    h y < h x + d * (y - x) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hc.lt_slope_of_hasDerivAt (Set.mem_Ici.2 hy) (Set.mem_Ici.2 hx) hlt hd
    rw [slope_def_field, lt_div_iff₀ (by linarith)] at h1
    nlinarith
  · have h1 := hc.slope_lt_of_hasDerivAt (Set.mem_Ici.2 hx) (Set.mem_Ici.2 hy) hgt hd
    rw [slope_def_field, div_lt_iff₀ (by linarith)] at h1
    nlinarith

/-- **Global best response from the first-order condition.** If `h` satisfies the tangent-line
inequality at `x` (e.g. `h` concave), `h'(x) = d > 0`, the denominators are positive on
`[0, ∞)` and `d (m − W(x)) = 1`, then `x` maximises `W` over `[0, ∞)`. -/
theorem pr_global_br {h : ℝ → ℝ} {a m c x d : ℝ} (hDen : ∀ y, 0 ≤ y → 0 < c + h y)
    (hx : 0 ≤ x) (htan : ∀ y, 0 ≤ y → h y ≤ h x + d * (y - x)) (hd : 0 < d)
    (hfoc : d * (m - prW h a m c x) = 1) : ∀ y, 0 ≤ y → prW h a m c y ≤ prW h a m c x := by
  intro y hy
  set w := prW h a m c x with hw
  have hmw : 0 < m - w := by
    by_contra hle
    have hle' := not_lt.1 hle
    nlinarith
  have hDx := hDen x hx
  have hgx : a - x + m * h x = w * (c + h x) := by
    rw [hw]; unfold prW; field_simp
  have key : a - y + m * h y ≤ w * (c + h y) := by
    have := htan y hy
    nlinarith
  unfold prW
  rw [div_le_iff₀ (hDen y hy)]
  exact key

/-- Strict version: with the strict tangent inequality, `x` is the unique maximiser. -/
theorem pr_global_br_strict {h : ℝ → ℝ} {a m c x d : ℝ} (hDen : ∀ y, 0 ≤ y → 0 < c + h y)
    (hx : 0 ≤ x) (htan : ∀ y, 0 ≤ y → y ≠ x → h y < h x + d * (y - x)) (hd : 0 < d)
    (hfoc : d * (m - prW h a m c x) = 1) :
    ∀ y, 0 ≤ y → y ≠ x → prW h a m c y < prW h a m c x := by
  intro y hy hne
  set w := prW h a m c x with hw
  have hmw : 0 < m - w := by
    by_contra hle
    have hle' := not_lt.1 hle
    nlinarith
  have hDx := hDen x hx
  have hgx : a - x + m * h x = w * (c + h x) := by
    rw [hw]; unfold prW; field_simp
  have key : a - y + m * h y < w * (c + h y) := by
    have := htan y hy hne
    nlinarith
  unfold prW
  rw [div_lt_iff₀ (hDen y hy)]
  exact key

/-- At an interior maximiser the first-order condition holds. -/
theorem pr_foc_of_max {h : ℝ → ℝ} {a m c x d : ℝ} (hx : 0 < x) (hd : HasDerivAt h d x)
    (hDx : 0 < c + h x) (hmax : ∀ y, 0 ≤ y → prW h a m c y ≤ prW h a m c x) :
    d * (m - prW h a m c x) = 1 := by
  have hloc : IsLocalMax (prW h a m c) x :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => hmax y (le_of_lt hy)
  have h0 := hloc.hasDerivAt_eq_zero (pr_W_hasDerivAt (a := a) (m := m) hd hDx.ne')
  have hnum : prNum h a m c d x = 0 := by
    rcases div_eq_zero_iff.1 h0 with h1 | h1
    · exact h1
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1) hDx.ne'
  exact (pr_foc_iff hDx).1 hnum

/-- **Claim** (Tirole, §10.2.1, pp. 395-396), equilibrium characterisation. For `h ≥ 0` concave
on `[0, ∞)` and interior intensities `x₁, x₂ > 0` where `h` is differentiable with positive
derivatives `d₁, d₂`, `(x₁, x₂)` is a Nash equilibrium (global best responses) iff both
first-order conditions `∂V₁/∂x₁ = ∂V₂/∂x₂ = 0` hold, written `dᵢ (mᵢ − Vᵢ) = 1`. -/
theorem claim_10_2_d_foc {h : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici 0) h) (hnn : ∀ x, 0 ≤ h x)
    {r Bm Pm Pd1 Pd2 : ℝ} (hr : 0 < r) {x₁ x₂ d₁ d₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hd₁ : HasDerivAt h d₁ x₁) (hd₂ : HasDerivAt h d₂ x₂) (hp₁ : 0 < d₁) (hp₂ : 0 < d₂) :
    prIsNash h r Bm Pm Pd1 Pd2 x₁ x₂ ↔
      d₁ * (Pm / r - prV1 h r Bm Pm Pd1 x₁ x₂) = 1 ∧
        d₂ * (Pd2 / r - prV2 h r Pd2 x₁ x₂) = 1 := by
  have hD : ∀ y z, 0 < r + h y + h z := fun y z => by linarith [hnn y, hnn z]
  rw [pr_V1_eq_W _ _ _ (hD x₁ x₂), pr_V2_eq_W _ (hD x₁ x₂)]
  constructor
  · rintro ⟨-, -, hN1, hN2⟩
    refine ⟨pr_foc_of_max hx₁ hd₁ (by linarith [hnn x₁, hnn x₂]) fun y hy => ?_,
      pr_foc_of_max hx₂ hd₂ (by linarith [hnn x₁, hnn x₂]) fun y hy => ?_⟩
    · rw [← pr_V1_eq_W _ _ _ (hD y x₂), ← pr_V1_eq_W _ _ _ (hD x₁ x₂)]
      exact hN1 y hy
    · rw [← pr_V2_eq_W _ (hD x₁ y), ← pr_V2_eq_W _ (hD x₁ x₂)]
      exact hN2 y hy
  · rintro ⟨F1, F2⟩
    refine ⟨hx₁.le, hx₂.le, fun y hy => ?_, fun y hy => ?_⟩
    · rw [pr_V1_eq_W _ _ _ (hD y x₂), pr_V1_eq_W _ _ _ (hD x₁ x₂)]
      exact pr_global_br (fun z _ => by linarith [hnn z, hnn x₂]) hx₁.le
        (fun z hz => pr_tangent hconc hx₁.le hd₁ hz) hp₁ F1 y hy
    · rw [pr_V2_eq_W _ (hD x₁ y), pr_V2_eq_W _ (hD x₁ x₂)]
      exact pr_global_br (fun z _ => by linarith [hnn z, hnn x₁]) hx₂.le
        (fun z hz => pr_tangent hconc hx₂.le hd₂ hz) hp₂ F2 y hy

/-! ### The efficiency and replacement effects (p. 395) -/

/-- **Claim** (Tirole, §10.2.1, p. 395). The efficiency effect `(10.1)` is the comparison of the
numerators' gains: the monopolist's net gain from preempting, `Πᵐ(c̲) − Πᵈ(c̄, c̲)`, is at least
the entrant's gain `Πᵈ(c̲, c̄)`. In the drastic case (`Πᵈ(c̄,c̲) = 0`, `Πᵈ(c̲,c̄) = Πᵐ(c̲)`) the
two gains are equal: there is no efficiency effect. -/
theorem claim_10_2_e (Pm Pd1 Pd2 : ℝ) :
    (EfficiencyEffect Pm Pd1 Pd2 ↔ Pd2 ≤ Pm - Pd1) ∧ Pm - 0 = Pm := by
  unfold EfficiencyEffect
  exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, sub_zero Pm⟩

/-- `∂V₁/∂x₁` at `(x₁, x₂)` when `h'(x₁) = d`, as a function of the pre-innovation profit. -/
noncomputable def prV1x (h : ℝ → ℝ) (d r Bm Pm Pd1 x₁ x₂ : ℝ) : ℝ :=
  prNum h (Bm + h x₂ * (Pd1 / r)) (Pm / r) (r + h x₂) d x₁ / (r + h x₂ + h x₁) ^ 2

/-- **Claim** (Tirole, §10.2.1, p. 395, the replacement effect). `prV1x` is `∂V₁/∂x₁`, and
`∂/∂Πᵐ(c̄) (∂V₁/∂x₁) = −h'(x₁)/(r + h(x₁) + h(x₂))² < 0`: the marginal productivity of the
monopolist's R&D decreases with its pre-innovation profit. -/
theorem claim_10_2_f {h : ℝ → ℝ} (hnn : ∀ x, 0 ≤ h x) {r d : ℝ} (hr : 0 < r) (Bm Pm Pd1 : ℝ)
    {x₁ x₂ : ℝ} (hd : HasDerivAt h d x₁) (hdpos : 0 < d) :
    HasDerivAt (fun y => prV1 h r Bm Pm Pd1 y x₂) (prV1x h d r Bm Pm Pd1 x₁ x₂) x₁ ∧
      HasDerivAt (fun B => prV1x h d r B Pm Pd1 x₁ x₂) (-d / (r + h x₂ + h x₁) ^ 2) Bm ∧
        -d / (r + h x₂ + h x₁) ^ 2 < 0 := by
  have hD : ∀ y, 0 < r + h y + h x₂ := fun y => by linarith [hnn y, hnn x₂]
  have hfun : (fun y => prV1 h r Bm Pm Pd1 y x₂) =
      prW h (Bm + h x₂ * (Pd1 / r)) (Pm / r) (r + h x₂) := by
    funext y; exact pr_V1_eq_W Bm Pm Pd1 (hD y)
  have hD1 : 0 < r + h x₂ + h x₁ := by linarith [hnn x₁, hnn x₂]
  refine ⟨?_, ?_, div_neg_of_neg_of_pos (by linarith) (by positivity)⟩
  · rw [hfun]
    exact pr_W_hasDerivAt hd hD1.ne'
  · have hlin : (fun B => prV1x h d r B Pm Pd1 x₁ x₂) =
        fun B => prV1x h d r 0 Pm Pd1 x₁ x₂ + B * (-d / (r + h x₂ + h x₁) ^ 2) := by
      funext B; unfold prV1x prNum; ring
    rw [hlin]
    simpa using ((hasDerivAt_id Bm).mul_const (-d / (r + h x₂ + h x₁) ^ 2)).const_add
      (prV1x h d r 0 Pm Pd1 x₁ x₂)

/-! ### The drastic case (Reinganum 1983, pp. 395-396) -/

/-- **Claim** (Tirole, §10.2.1, pp. 395-396, Reinganum 1983). Drastic innovation
(`Πᵈ(c̄,c̲) = 0`, `Πᵈ(c̲,c̄) = Πᵐ(c̲)`), `Πᵐ(c̄) > 0`, `h ≥ 0` concave on `[0, ∞)`. At every
Nash equilibrium with interior intensities `x₁*, x₂* > 0` (where `h` is differentiable, with
`h'(x₁*) > 0`) the replacement effect dominates: `x₁* < x₂*`. The proof compares the two
first-order conditions `∂V₁/∂x₁ = ∂V₂/∂x₂ = 0` (p. 396). -/
theorem claim_10_2_g {h : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici 0) h) (hnn : ∀ x, 0 ≤ h x)
    {r Bm Pm : ℝ} (hr : 0 < r) (hB : 0 < Bm) {x₁ x₂ d₁ d₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hd₁ : HasDerivAt h d₁ x₁) (hd₂ : HasDerivAt h d₂ x₂) (hpos : 0 < d₁)
    (hN : prIsNash h r Bm Pm 0 Pm x₁ x₂) : x₁ < x₂ := by
  obtain ⟨-, -, hN1, hN2⟩ := hN
  have hD : ∀ y z, 0 < r + h y + h z := fun y z => by linarith [hnn y, hnn z]
  -- first-order conditions
  have F1 : d₁ * (Pm / r - prW h (Bm + h x₂ * (0 / r)) (Pm / r) (r + h x₂) x₁) = 1 := by
    refine pr_foc_of_max hx₁ hd₁ (by linarith [hnn x₁, hnn x₂]) fun y hy => ?_
    rw [← pr_V1_eq_W _ _ _ (hD y x₂), ← pr_V1_eq_W _ _ _ (hD x₁ x₂)]
    exact hN1 y hy
  have F2 : d₂ * (Pm / r - prW h 0 (Pm / r) (r + h x₁) x₂) = 1 := by
    refine pr_foc_of_max hx₂ hd₂ (by linarith [hnn x₁, hnn x₂]) fun y hy => ?_
    rw [← pr_V2_eq_W _ (hD x₁ y), ← pr_V2_eq_W _ (hD x₁ x₂)]
    exact hN2 y hy
  set P := Pm / r
  set h₁ := h x₁
  set h₂ := h x₂
  have hDp : 0 < r + h₂ + h₁ := by linarith [hnn x₁, hnn x₂]
  have hDp' : 0 < r + h₁ + h₂ := by linarith
  -- rearranged FOCs: `dᵢ · Bracketᵢ = r + h₁ + h₂`
  have hW1 : prW h (Bm + h₂ * (0 / r)) P (r + h₂) x₁ * (r + h₂ + h₁) =
      Bm + h₂ * (0 / r) - x₁ + P * h₁ := by
    unfold prW; exact div_mul_cancel₀ _ hDp.ne'
  have hW2 : prW h 0 P (r + h₁) x₂ * (r + h₁ + h₂) = 0 - x₂ + P * h₂ := by
    unfold prW; exact div_mul_cancel₀ _ hDp'.ne'
  have E1 : d₁ * (P * (r + h₂) + x₁ - Bm) = r + h₁ + h₂ := by
    linear_combination (r + h₂ + h₁) * F1 + d₁ * hW1
  have E2 : d₂ * (P * (r + h₁) + x₂) = r + h₁ + h₂ := by
    linear_combination (r + h₁ + h₂) * F2 + d₂ * hW2
  by_contra hcon0
  have hcon := not_lt.1 hcon0
  have T1 := pr_tangent hconc hx₁.le hd₁ hx₂.le
  have T0 := pr_tangent hconc hx₁.le hd₁ le_rfl
  have T2 := pr_tangent hconc hx₂.le hd₂ hx₁.le
  have h00 := hnn 0
  -- `d₁ P > 1`
  have hdP : 1 < d₁ * P := by
    have : (d₁ * P - 1) * (r + h₂) = h₁ - d₁ * x₁ + d₁ * Bm := by linarith
    have hpos' : 0 < (d₁ * P - 1) * (r + h₂) := by
      rw [this]; nlinarith
    have hr2 : 0 < r + h₂ := by linarith [hnn x₂]
    by_contra hle
    have hle' := not_lt.1 hle
    nlinarith
  have hP : 0 < P := by
    by_contra hle; have hle' := not_lt.1 hle; nlinarith
  -- `d₂ ≥ d₁`
  have hd21 : d₁ ≤ d₂ := by
    rcases eq_or_lt_of_le hcon with heq | hlt
    · subst heq; exact (hd₁.unique hd₂).le
    · nlinarith
  have hB1 : 0 < P * (r + h₂) + x₁ - Bm := by
    by_contra hle; have hle' := not_lt.1 hle; nlinarith
  have hgap : P * (r + h₂) + x₁ - Bm + Bm ≤ P * (r + h₁) + x₂ := by
    nlinarith
  nlinarith

/-- **Claim** (Tirole, p. 396) `claim_10_2_h`: in the drastic case there is a tendency toward
"entry": at an interior equilibrium, with `h` strictly increasing, the entrant is the first to
innovate with probability `h(x₂*)/(h(x₁*) + h(x₂*)) > 1/2`. -/
theorem claim_10_2_h {h : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici 0) h) (hnn : ∀ x, 0 ≤ h x)
    (hmono : StrictMonoOn h (Set.Ici 0))
    {r Bm Pm : ℝ} (hr : 0 < r) (hB : 0 < Bm) {x₁ x₂ d₁ d₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hd₁ : HasDerivAt h d₁ x₁) (hd₂ : HasDerivAt h d₂ x₂) (hpos : 0 < d₁)
    (hN : prIsNash h r Bm Pm 0 Pm x₁ x₂) :
    1 / 2 < ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(h x₂ + h x₁) * t) * h x₂ := by
  have hlt := claim_10_2_g hconc hnn hr hB hx₁ hx₂ hd₁ hd₂ hpos hN
  have hh : h x₁ < h x₂ := hmono (Set.mem_Ici.2 hx₁.le) (Set.mem_Ici.2 hx₂.le) hlt
  have h1 := hnn x₁
  rw [pr_first_prob (by linarith), lt_div_iff₀ (by linarith)]
  linarith

/-- The concrete technology `h(x) = √x` is strictly concave on `[0, ∞)` and nonnegative. -/
theorem pr_sqrt_concave : StrictConcaveOn ℝ (Set.Ici 0) Real.sqrt := Real.strictConcaveOn_sqrt

theorem pr_sqrt_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hx.ne'

/-- **Claim** (Tirole, pp. 395-396), instance. With `h = √·`, `r = 1`, `Πᵐ(c̄) = 183/125`,
`Πᵐ(c̲) = 78/25` (drastic), the pair `(x₁*, x₂*) = (1, 36/25)` is a Nash equilibrium (global
best responses), interior, with `x₁* < x₂*` as Reinganum's result predicts. -/
theorem claim_10_2_g_instance :
    prIsNash Real.sqrt 1 (183 / 125) (78 / 25) 0 (78 / 25) 1 (36 / 25) ∧ (1 : ℝ) < 36 / 25 := by
  have hs1 : Real.sqrt 1 = 1 := Real.sqrt_one
  have hs2 : Real.sqrt (36 / 25) = 6 / 5 := by
    rw [show (36 / 25 : ℝ) = (6 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnn : ∀ x, 0 ≤ Real.sqrt x := Real.sqrt_nonneg
  have hD : ∀ y z, 0 < 1 + Real.sqrt y + Real.sqrt z := fun y z => by
    linarith [hnn y, hnn z]
  have hc := pr_sqrt_concave.concaveOn
  refine ⟨⟨by norm_num, by norm_num, fun y hy => ?_, fun y hy => ?_⟩, by norm_num⟩
  · rw [pr_V1_eq_W _ _ _ (hD y _), pr_V1_eq_W _ _ _ (hD 1 _)]
    have hd := pr_sqrt_hasDerivAt (x := 1) one_pos
    rw [hs1] at hd
    refine pr_global_br (d := 1 / (2 * 1)) (fun y _ => by linarith [hnn y]) zero_le_one
      (fun z hz => pr_tangent hc zero_le_one hd hz) (by norm_num) ?_ y hy
    unfold prW
    rw [hs1, hs2]
    norm_num
  · rw [pr_V2_eq_W _ (hD 1 y), pr_V2_eq_W _ (hD 1 _)]
    have hd := pr_sqrt_hasDerivAt (x := 36 / 25) (by norm_num)
    rw [hs2] at hd
    refine pr_global_br (d := 1 / (2 * (6 / 5))) (fun y _ => by linarith [hnn y]) (by norm_num)
      (fun z hz => pr_tangent hc (by norm_num) hd hz) (by norm_num) ?_ y hy
    unfold prW
    rw [hs1, hs2]
    norm_num

/-- **Footnote 13** (Tirole, pp. 396-397). For the family `λh(x/λ)` with `h(0) = 0` and `h`
differentiable at `0`, `λh(x/λ) → x h'(0)` as `λ → ∞`: the discovery rate becomes almost
linear in research intensity. -/
theorem footnote_10_13 {h : ℝ → ℝ} {d : ℝ} (h0 : h 0 = 0) (hd : HasDerivAt h d 0) (x : ℝ) :
    Filter.Tendsto (fun lam : ℝ => lam * h (x / lam)) Filter.atTop (nhds (x * d)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [h0]
  have hs := hasDerivAt_iff_tendsto_slope.1 hd
  have hlim : Filter.Tendsto (fun lam : ℝ => x / lam) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact Filter.Tendsto.div_atTop tendsto_const_nhds Filter.tendsto_id
    · filter_upwards [Filter.eventually_gt_atTop 0] with lam hlam
      exact div_ne_zero hx hlam.ne'
  have hc := (hs.comp hlim).const_mul x
  refine hc.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with lam hlam
  simp only [Function.comp_apply, slope_def_field, h0, sub_zero]
  field_simp

/-! ### Large-scale technologies `λh(x/λ)` with `h = √·` (p. 396 and footnote 13) -/

/-- The large-scale technology `λh(x/λ)` of p. 396 for the concrete `h = √·`. -/
noncomputable def prSqrtFamily (lam : ℝ) : ℝ → ℝ := fun x => lam * Real.sqrt (x / lam)

theorem pr_sqrt_family_nonneg {lam : ℝ} (hlam : 0 < lam) (x : ℝ) : 0 ≤ prSqrtFamily lam x :=
  mul_nonneg hlam.le (Real.sqrt_nonneg _)

theorem pr_sqrt_family_hasDerivAt {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) :
    HasDerivAt (prSqrtFamily lam) (1 / (2 * Real.sqrt (x / lam))) x := by
  have hs : 0 < Real.sqrt (x / lam) := Real.sqrt_pos.2 (div_pos hx hlam)
  have h1 : HasDerivAt (fun y => y / lam) (1 / lam) x := (hasDerivAt_id x).div_const lam
  have h2 := ((Real.hasDerivAt_sqrt (div_pos hx hlam).ne').comp x h1).const_mul lam
  have e : 1 / (2 * Real.sqrt (x / lam)) = lam * (1 / (2 * Real.sqrt (x / lam)) * (1 / lam)) := by
    field_simp
  rw [e]
  exact h2

theorem pr_sqrt_family_tangent {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) {y : ℝ} (hy : 0 ≤ y) :
    prSqrtFamily lam y ≤ prSqrtFamily lam x + 1 / (2 * Real.sqrt (x / lam)) * (y - x) := by
  have ht := pr_tangent pr_sqrt_concave.concaveOn (div_pos hx hlam).le
    (pr_sqrt_hasDerivAt (div_pos hx hlam)) (div_nonneg hy hlam.le)
  unfold prSqrtFamily
  have e : lam * (1 / (2 * Real.sqrt (x / lam)) * (y / lam - x / lam)) =
      1 / (2 * Real.sqrt (x / lam)) * (y - x) := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left ht hlam.le]

/-- The incumbent's first-order condition in the `λ`-race with `h = √·`, at an equilibrium
with `x₁ > 0`, in terms of `sᵢ = √(xᵢ/λ)` (so `λh(xᵢ/λ) = λsᵢ`, `h'` term `1/(2s₁)`):
`(Πᵐ/r)(r + λs₂) + x₁ − Πᵐ(c̄) − λs₂Πᵈ(c̄,c̲)/r = 2s₁(r + λs₁ + λs₂)`. -/
theorem pr_sqrt_family_foc₁ {r Bm Pm Pd1 Pd2 lam x₁ x₂ : ℝ} (hr : 0 < r) (hlam : 0 < lam)
    (hx₁ : 0 < x₁) (hN : prIsNash (prSqrtFamily lam) r Bm Pm Pd1 Pd2 x₁ x₂) :
    Pm / r * (r + lam * Real.sqrt (x₂ / lam)) + x₁ - Bm -
        lam * Real.sqrt (x₂ / lam) * (Pd1 / r) =
      2 * Real.sqrt (x₁ / lam) *
        (r + lam * Real.sqrt (x₁ / lam) + lam * Real.sqrt (x₂ / lam)) := by
  obtain ⟨-, -, hN1, -⟩ := hN
  have hnn := pr_sqrt_family_nonneg hlam
  have hD : ∀ y z, 0 < r + prSqrtFamily lam y + prSqrtFamily lam z := fun y z => by
    linarith [hnn y, hnn z]
  have hs : 0 < Real.sqrt (x₁ / lam) := Real.sqrt_pos.2 (div_pos hx₁ hlam)
  have F1 : 1 / (2 * Real.sqrt (x₁ / lam)) * (Pm / r - prW (prSqrtFamily lam)
      (Bm + prSqrtFamily lam x₂ * (Pd1 / r)) (Pm / r) (r + prSqrtFamily lam x₂) x₁) = 1 := by
    refine pr_foc_of_max hx₁ (pr_sqrt_family_hasDerivAt hlam hx₁)
      (by linarith [hnn x₁, hnn x₂]) fun y hy => ?_
    rw [← pr_V1_eq_W _ _ _ (hD y x₂), ← pr_V1_eq_W _ _ _ (hD x₁ x₂)]
    exact hN1 y hy
  have hW1 : prW (prSqrtFamily lam) (Bm + prSqrtFamily lam x₂ * (Pd1 / r)) (Pm / r)
      (r + prSqrtFamily lam x₂) x₁ * (r + prSqrtFamily lam x₂ + prSqrtFamily lam x₁) =
      Bm + prSqrtFamily lam x₂ * (Pd1 / r) - x₁ + Pm / r * prSqrtFamily lam x₁ := by
    unfold prW; exact div_mul_cancel₀ _ (by linarith [hnn x₁, hnn x₂])
  generalize prW (prSqrtFamily lam) (Bm + prSqrtFamily lam x₂ * (Pd1 / r)) (Pm / r)
    (r + prSqrtFamily lam x₂) x₁ = W at F1 hW1
  have e1 : prSqrtFamily lam x₁ = lam * Real.sqrt (x₁ / lam) := rfl
  have e2 : prSqrtFamily lam x₂ = lam * Real.sqrt (x₂ / lam) := rfl
  rw [e1, e2] at hW1
  generalize Real.sqrt (x₁ / lam) = s₁ at hs F1 hW1 ⊢
  generalize Real.sqrt (x₂ / lam) = s₂ at F1 hW1 ⊢
  have hd : 1 / (2 * s₁) * (2 * s₁) = 1 := by field_simp
  linear_combination (2 * s₁) * (r + lam * s₂ + lam * s₁) * F1 + (2 * s₁) * (1 / (2 * s₁)) * hW1 -
    (Pm / r * (r + lam * s₂) + x₁ - Bm - lam * s₂ * (Pd1 / r)) * hd

/-- The entrant's first-order condition in the `λ`-race with `h = √·`, at an equilibrium with
`x₂ > 0`: `(Πᵈ(c̲,c̄)/r)(r + λs₁) + x₂ = 2s₂(r + λs₁ + λs₂)`, `sᵢ = √(xᵢ/λ)`. -/
theorem pr_sqrt_family_foc₂ {r Bm Pm Pd1 Pd2 lam x₁ x₂ : ℝ} (hr : 0 < r) (hlam : 0 < lam)
    (hx₂ : 0 < x₂) (hN : prIsNash (prSqrtFamily lam) r Bm Pm Pd1 Pd2 x₁ x₂) :
    Pd2 / r * (r + lam * Real.sqrt (x₁ / lam)) + x₂ =
      2 * Real.sqrt (x₂ / lam) *
        (r + lam * Real.sqrt (x₁ / lam) + lam * Real.sqrt (x₂ / lam)) := by
  obtain ⟨-, -, -, hN2⟩ := hN
  have hnn := pr_sqrt_family_nonneg hlam
  have hD : ∀ y z, 0 < r + prSqrtFamily lam y + prSqrtFamily lam z := fun y z => by
    linarith [hnn y, hnn z]
  have hs : 0 < Real.sqrt (x₂ / lam) := Real.sqrt_pos.2 (div_pos hx₂ hlam)
  have F2 : 1 / (2 * Real.sqrt (x₂ / lam)) *
      (Pd2 / r - prW (prSqrtFamily lam) 0 (Pd2 / r) (r + prSqrtFamily lam x₁) x₂) = 1 := by
    refine pr_foc_of_max hx₂ (pr_sqrt_family_hasDerivAt hlam hx₂)
      (by linarith [hnn x₁, hnn x₂]) fun y hy => ?_
    rw [← pr_V2_eq_W _ (hD x₁ y), ← pr_V2_eq_W _ (hD x₁ x₂)]
    exact hN2 y hy
  have hW2 : prW (prSqrtFamily lam) 0 (Pd2 / r) (r + prSqrtFamily lam x₁) x₂ *
      (r + prSqrtFamily lam x₁ + prSqrtFamily lam x₂) =
      0 - x₂ + Pd2 / r * prSqrtFamily lam x₂ := by
    unfold prW; exact div_mul_cancel₀ _ (by linarith [hnn x₁, hnn x₂])
  generalize prW (prSqrtFamily lam) 0 (Pd2 / r) (r + prSqrtFamily lam x₁) x₂ = W at F2 hW2
  have e1 : prSqrtFamily lam x₁ = lam * Real.sqrt (x₁ / lam) := rfl
  have e2 : prSqrtFamily lam x₂ = lam * Real.sqrt (x₂ / lam) := rfl
  rw [e1, e2] at hW2
  generalize Real.sqrt (x₂ / lam) = s₂ at hs F2 hW2 ⊢
  generalize Real.sqrt (x₁ / lam) = s₁ at F2 hW2 ⊢
  have hd : 1 / (2 * s₂) * (2 * s₂) = 1 := by field_simp
  linear_combination (2 * s₂) * (r + lam * s₁ + lam * s₂) * F2 + (2 * s₂) * (1 / (2 * s₂)) * hW2 -
    (Pd2 / r * (r + lam * s₁) + x₂) * hd

/-- **Claim** (Tirole, §10.2.1, p. 396), large-scale technologies, for the concrete `h = √·`:
in the `λ`-race `λh(x/λ)` with a nondrastic innovation in the sense of a strict efficiency
effect (`Πᵈ(c̄,c̲) + Πᵈ(c̲,c̄) < Πᵐ(c̲)`, `Πᵈ(c̲,c̄) > 0`), for every `λ` above the explicit
threshold `[2rβN + 3N²]/(β²Πᵈ(c̲,c̄))` (`β = (Πᵐ(c̲) − Πᵈ(c̄,c̲) − Πᵈ(c̲,c̄))/r`,
`N = Πᵐ(c̄) + Πᵈ(c̲,c̄) − Πᵐ(c̲)`), every Nash equilibrium with interior intensities has
`x₁* > x₂*` ("preemption dominates") and the incumbent obtains the patent with probability
`h(x₁*)/(h(x₁*) + h(x₂*)) > 1/2` ("the monopoly tends to persist"). -/
theorem claim_10_2_i {r Bm Pm Pd1 Pd2 lam : ℝ} (hr : 0 < r) (hQ : 0 < Pd2)
    (heff : Pd1 + Pd2 < Pm) (hlam0 : 0 < lam)
    (hlam : 2 * r * ((Pm - Pd1 - Pd2) / r) * (Bm + Pd2 - Pm) + 3 * (Bm + Pd2 - Pm) ^ 2 <
      lam * ((Pm - Pd1 - Pd2) / r) ^ 2 * Pd2)
    {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hN : prIsNash (prSqrtFamily lam) r Bm Pm Pd1 Pd2 x₁ x₂) :
    x₂ < x₁ ∧ 1 / 2 < ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-(prSqrtFamily lam x₁ + prSqrtFamily lam x₂) * t) * prSqrtFamily lam x₁ := by
  have G1 := pr_sqrt_family_foc₁ hr hlam0 hx₁ hN
  have G2 := pr_sqrt_family_foc₂ hr hlam0 hx₂ hN
  have hs₁p : 0 < Real.sqrt (x₁ / lam) := Real.sqrt_pos.2 (div_pos hx₁ hlam0)
  have hs₂p : 0 < Real.sqrt (x₂ / lam) := Real.sqrt_pos.2 (div_pos hx₂ hlam0)
  have hx1 : x₁ = lam * Real.sqrt (x₁ / lam) ^ 2 := by
    rw [Real.sq_sqrt (div_pos hx₁ hlam0).le]; field_simp
  have hx2 : x₂ = lam * Real.sqrt (x₂ / lam) ^ 2 := by
    rw [Real.sq_sqrt (div_pos hx₂ hlam0).le]; field_simp
  have hlt : x₂ < x₁ := by
    by_contra hle0
    have hle := not_lt.1 hle0
    have hs : Real.sqrt (x₁ / lam) ≤ Real.sqrt (x₂ / lam) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hle hlam0.le)
    generalize Real.sqrt (x₁ / lam) = s₁ at hs₁p hx1 G1 G2 hs
    generalize Real.sqrt (x₂ / lam) = s₂ at hs₂p hx2 G1 G2 hs
    have hQr : Pd2 / r * r = Pd2 := by field_simp
    have hPr : Pm / r * r = Pm := by field_simp
    have hdiff : lam * ((Pm / r - Pd1 / r - Pd2 / r) * s₂) + lam * (Pd2 / r) * (s₂ - s₁) =
        (Bm - Pm / r * r + Pd2 / r * r) + 2 * r * (s₁ - s₂) + lam * (s₁ ^ 2 - s₂ ^ 2) := by
      linear_combination G1 - G2 - hx1 + hx2
    rw [hPr, hQr, show Pm / r - Pd1 / r - Pd2 / r = (Pm - Pd1 - Pd2) / r by ring] at hdiff
    have hβp : 0 < (Pm - Pd1 - Pd2) / r := div_pos (by linarith) hr
    have eq2 : Pd2 + Pd2 / r * (lam * s₁) = 2 * s₂ * r + 2 * (lam * s₁ * s₂) + lam * s₂ ^ 2 := by
      linear_combination G2 - hQr - hx2
    generalize (Pm - Pd1 - Pd2) / r = β at hdiff hlam hβp
    have t1 : 0 ≤ lam * (Pd2 / r) * (s₂ - s₁) :=
      mul_nonneg (mul_nonneg hlam0.le (div_pos hQ hr).le) (by linarith)
    have t2 : 2 * r * (s₁ - s₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have t3 : lam * (s₁ ^ 2 - s₂ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hlam0.le (sub_nonpos.2 (pow_le_pow_left₀ hs₁p.le hs 2))
    have hA : lam * (β * s₂) ≤ Bm + Pd2 - Pm := by linarith
    have t4 : 0 ≤ Pd2 / r * (lam * s₁) := mul_nonneg (div_pos hQ hr).le (mul_pos hlam0 hs₁p).le
    have t5 : lam * s₁ * s₂ ≤ lam * s₂ * s₂ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hlam0.le) hs₂p.le
    have hB : Pd2 ≤ 2 * s₂ * r + 3 * lam * s₂ ^ 2 := by linarith
    have hX0 : 0 < lam * (β * s₂) := mul_pos hlam0 (mul_pos hβp hs₂p)
    have hC : lam * β ^ 2 * Pd2 ≤ 2 * r * β * (lam * (β * s₂)) + 3 * (lam * (β * s₂)) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hB (mul_nonneg hlam0.le (sq_nonneg β))
      have e : lam * β ^ 2 * (2 * s₂ * r + 3 * lam * s₂ ^ 2) =
          2 * r * β * (lam * (β * s₂)) + 3 * (lam * (β * s₂)) ^ 2 := by ring
      linarith
    have hD : 2 * r * β * (lam * (β * s₂)) + 3 * (lam * (β * s₂)) ^ 2 ≤
        2 * r * β * (Bm + Pd2 - Pm) + 3 * (Bm + Pd2 - Pm) ^ 2 := by
      have h1 : (lam * (β * s₂)) ^ 2 ≤ (Bm + Pd2 - Pm) ^ 2 := pow_le_pow_left₀ hX0.le hA 2
      have h2 : 2 * r * β * (lam * (β * s₂)) ≤ 2 * r * β * (Bm + Pd2 - Pm) :=
        mul_le_mul_of_nonneg_left hA (mul_pos (mul_pos two_pos hr) hβp).le
      linarith
    linarith
  refine ⟨hlt, ?_⟩
  have hnn := pr_sqrt_family_nonneg hlam0
  have hh : prSqrtFamily lam x₂ < prSqrtFamily lam x₁ := by
    unfold prSqrtFamily
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (div_pos hx₂ hlam0).le
      (div_lt_div_of_pos_right hlt hlam0)) hlam0
  have h2 := hnn x₂
  rw [pr_first_prob (by linarith), lt_div_iff₀ (by linarith)]
  linarith

/-- **Footnote 13** (Tirole, p. 397), "very fast innovation", for the concrete `h = √·`: in the
`λ`-race with `Πᵈ(c̲,c̄) > 0`, for every level `M` and every `λ > (2rM + 2M²)/Πᵈ(c̲,c̄)`,
at every Nash equilibrium in which the entrant does research (`x₂* > 0`) the total discovery
hazard `λh(x₁*/λ) + λh(x₂*/λ)` exceeds `M`: the hazard tends to infinity with `λ`, and the
expected discovery date `1/(h₁ + h₂)` to zero. Only the entrant's first-order condition is
used, so this holds in the drastic and nondrastic cases alike. -/
theorem footnote_10_13_fast {r Bm Pm Pd1 Pd2 lam M : ℝ} (hr : 0 < r) (hQ : 0 < Pd2)
    (hlam0 : 0 < lam) (hlam : 2 * r * M + 2 * M ^ 2 < lam * Pd2) {x₁ x₂ : ℝ}
    (hx₂ : 0 < x₂) (hN : prIsNash (prSqrtFamily lam) r Bm Pm Pd1 Pd2 x₁ x₂) :
    M < prSqrtFamily lam x₁ + prSqrtFamily lam x₂ := by
  have G2 := pr_sqrt_family_foc₂ hr hlam0 hx₂ hN
  have hs₂p : 0 < Real.sqrt (x₂ / lam) := Real.sqrt_pos.2 (div_pos hx₂ hlam0)
  have hs₁p : 0 ≤ Real.sqrt (x₁ / lam) := Real.sqrt_nonneg _
  have hx2 : x₂ = lam * Real.sqrt (x₂ / lam) ^ 2 := by
    rw [Real.sq_sqrt (div_pos hx₂ hlam0).le]; field_simp
  unfold prSqrtFamily
  generalize Real.sqrt (x₁ / lam) = s₁ at hs₁p G2 ⊢
  generalize Real.sqrt (x₂ / lam) = s₂ at hs₂p hx2 G2 ⊢
  by_contra hle0
  have hle := not_lt.1 hle0
  have hQr : Pd2 / r * r = Pd2 := by field_simp
  have eq2 : Pd2 + Pd2 / r * (lam * s₁) = 2 * s₂ * r + 2 * (lam * s₁ * s₂) + lam * s₂ ^ 2 := by
    linear_combination G2 - hQr - hx2
  have t1 : 0 ≤ Pd2 / r * (lam * s₁) := mul_nonneg (div_pos hQ hr).le (mul_nonneg hlam0.le hs₁p)
  have t2 : 0 ≤ s₁ * r := mul_nonneg hs₁p hr.le
  have t3 : 0 ≤ lam * s₁ ^ 2 := mul_nonneg hlam0.le (sq_nonneg s₁)
  have t4 : 0 ≤ lam * s₁ * s₂ := mul_nonneg (mul_nonneg hlam0.le hs₁p) hs₂p.le
  have t5 : 0 ≤ lam * s₂ ^ 2 := mul_nonneg hlam0.le (sq_nonneg s₂)
  have hB : Pd2 ≤ 2 * (s₁ + s₂) * (r + (lam * s₁ + lam * s₂)) := by linarith
  have hH0 : 0 ≤ lam * s₁ + lam * s₂ :=
    add_nonneg (mul_nonneg hlam0.le hs₁p) (mul_pos hlam0 hs₂p).le
  have hC : lam * Pd2 ≤ 2 * (lam * s₁ + lam * s₂) * (r + (lam * s₁ + lam * s₂)) := by
    have h1 := mul_le_mul_of_nonneg_left hB hlam0.le
    have e : lam * (2 * (s₁ + s₂) * (r + (lam * s₁ + lam * s₂))) =
        2 * (lam * s₁ + lam * s₂) * (r + (lam * s₁ + lam * s₂)) := by ring
    linarith
  have h1 : (lam * s₁ + lam * s₂) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hH0 hle 2
  have h2 : r * (lam * s₁ + lam * s₂) ≤ r * M := mul_le_mul_of_nonneg_left hle hr.le
  nlinarith

/-- **Claim** (Tirole, p. 396) and **footnote 13**, an instance of the `λ`-race with `h = √·`:
`λ = 1/2`, `r = 1`, `Πᵐ(c̄) = 2`, `Πᵐ(c̲) = 7`, `Πᵈ(c̄,c̲) = 1`, `Πᵈ(c̲,c̄) = 9/4` (strict
efficiency effect `1 + 9/4 < 7`): `(x₁*, x₂*) = (2, 1/2)` is a Nash equilibrium (global best
responses), `λ` exceeds the threshold of `claim_10_2_i` and `x₁* > x₂*`. -/
theorem claim_10_2_i_instance :
    prIsNash (prSqrtFamily (1 / 2)) 1 2 7 1 (9 / 4) 2 (1 / 2) ∧ (1 : ℝ) + 9 / 4 < 7 ∧
      2 * 1 * ((7 - 1 - 9 / 4) / 1) * (2 + 9 / 4 - 7) + 3 * (2 + 9 / 4 - 7) ^ 2 <
        (1 / 2 : ℝ) * ((7 - 1 - 9 / 4) / 1) ^ 2 * (9 / 4) ∧ (1 / 2 : ℝ) < 2 := by
  have e1 : prSqrtFamily (1 / 2) 2 = 1 := by
    unfold prSqrtFamily
    rw [show (2 : ℝ) / (1 / 2) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have e2 : prSqrtFamily (1 / 2) (1 / 2) = 1 / 2 := by
    unfold prSqrtFamily
    rw [show (1 / 2 : ℝ) / (1 / 2) = 1 by norm_num, Real.sqrt_one]
    norm_num
  have hl : (0 : ℝ) < 1 / 2 := by norm_num
  have hnn := pr_sqrt_family_nonneg hl
  have hD : ∀ y z, 0 < 1 + prSqrtFamily (1 / 2) y + prSqrtFamily (1 / 2) z := fun y z => by
    linarith [hnn y, hnn z]
  have d1 : 1 / (2 * Real.sqrt (2 / (1 / 2))) = (1 : ℝ) / 4 := by
    rw [show (2 : ℝ) / (1 / 2) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have d2 : 1 / (2 * Real.sqrt ((1 / 2) / (1 / 2))) = (1 : ℝ) / 2 := by
    rw [show (1 / 2 : ℝ) / (1 / 2) = 1 by norm_num, Real.sqrt_one]
    norm_num
  refine ⟨⟨by norm_num, by norm_num, fun y hy => ?_, fun y hy => ?_⟩, by norm_num, by norm_num,
    by norm_num⟩
  · rw [pr_V1_eq_W _ _ _ (hD y _), pr_V1_eq_W _ _ _ (hD 2 _)]
    have htan := fun z (hz : (0 : ℝ) ≤ z) => pr_sqrt_family_tangent hl (x := 2) two_pos hz
    rw [d1] at htan
    refine pr_global_br (d := 1 / 4) (fun y _ => by linarith [hnn y]) zero_le_two
      htan (by norm_num) ?_ y hy
    unfold prW
    rw [e1, e2]
    norm_num
  · rw [pr_V2_eq_W _ (hD 2 y), pr_V2_eq_W _ (hD 2 _)]
    have htan := fun z (hz : (0 : ℝ) ≤ z) => pr_sqrt_family_tangent hl (x := 1 / 2) hl hz
    rw [d2] at htan
    refine pr_global_br (d := 1 / 2) (fun y _ => by linarith [hnn y]) hl.le
      htan (by norm_num) ?_ y hy
    unfold prW
    rw [e1, e2]
    norm_num

/-! ### Exercise 10.5 (p. 396; Answer pp. 416-417, after Lee and Wilde 1980) -/

/-- The R&D technology of Exercise 10.5 (p. 396): `h(0) = 0`, `h' > 0`, `h'' < 0` (recorded as
`h'` strictly decreasing and continuous on `(0, ∞)`), `h'(0) = +∞`, `h'(+∞) = 0`. -/
structure Ex5Tech (h h' : ℝ → ℝ) : Prop where
  zero : h 0 = 0
  cont : ContinuousOn h (Set.Ici 0)
  hasDeriv : ∀ y, 0 < y → HasDerivAt h (h' y) y
  pos : ∀ y, 0 < y → 0 < h' y
  anti : StrictAntiOn h' (Set.Ioi 0)
  dcont : ContinuousOn h' (Set.Ioi 0)
  lim0 : Filter.Tendsto h' (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop
  limTop : Filter.Tendsto h' Filter.atTop (nhds 0)

variable {h h' : ℝ → ℝ}

theorem ex5_concave (T : Ex5Tech h h') : StrictConcaveOn ℝ (Set.Ici 0) h := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) T.cont ?_
  rw [interior_Ici]
  intro a ha b hb hab
  rw [(T.hasDeriv a ha).deriv, (T.hasDeriv b hb).deriv]
  exact T.anti ha hb hab

theorem ex5_tan (T : Ex5Tech h h') {x : ℝ} (hx : 0 < x) {y : ℝ} (hy : 0 ≤ y) (hne : y ≠ x) :
    h y < h x + h' x * (y - x) :=
  pr_tangent_strict (ex5_concave T) hx.le (T.hasDeriv x hx) hy hne

/-- `h(y) > y h'(y)` for `y > 0` (concavity and `h(0) = 0`; Answer, p. 416). -/
theorem ex5_h_gt (T : Ex5Tech h h') {y : ℝ} (hy : 0 < y) : h' y * y < h y := by
  have := ex5_tan T hy le_rfl hy.ne
  rw [T.zero] at this
  linarith

theorem ex5_h_strictMono (T : Ex5Tech h h') : StrictMonoOn h (Set.Ici 0) := by
  intro a ha b hb hab
  have hb' : 0 < b := lt_of_le_of_lt (Set.mem_Ici.1 ha) hab
  have h1 := ex5_tan T hb' (Set.mem_Ici.1 ha) hab.ne
  have h2 := T.pos b hb'
  nlinarith

theorem ex5_h_nonneg (T : Ex5Tech h h') {y : ℝ} (hy : 0 ≤ y) : 0 ≤ h y := by
  rcases eq_or_lt_of_le hy with rfl | hy'
  · rw [T.zero]
  · have := ex5_h_gt T hy'
    have := T.pos y hy'
    nlinarith

/-- The left-hand side of (10.4) with `H(x) + r = c`:
`c [h'(y)V − 1] − h(y) + h'(y) y`. -/
def ex5Phi (h h' : ℝ → ℝ) (V c y : ℝ) : ℝ := c * (h' y * V - 1) - h y + h' y * y

/-- Firm 1's expected intertemporal profit in Exercise 10.5 (p. 396): intensity `y`, each of the
`n − 1` rivals `x`; defined as the integral `∫₀^∞ e^{−rt} e^{−[h(y)+(n−1)h(x)]t}(h(y)V − y) dt`
of the Answer (p. 416). -/
noncomputable def ex5Profit (h : ℝ → ℝ) (n : ℕ) (V r x y : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-r * t) * Real.exp (-(h y + ((n : ℝ) - 1) * h x) * t) *
    (h y * V - y)

/-- **Exercise 10.5 (i)** (Tirole, p. 396; Answer p. 416), first part. Nobody has discovered by
`t` with probability `e^{−h(y)t} (e^{−h(x)t})^{n−1} = e^{−[h(y)+(n−1)h(x)]t}`, and the firm's
expected intertemporal profit is `(h(y)V − y)/(h(y) + (n − 1)h(x) + r)`. -/
theorem exercise_10_5_i_profit (T : Ex5Tech h h') {n : ℕ} (hn : 1 ≤ n) {V r x y : ℝ}
    (hr : 0 < r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∀ t, Real.exp (-h y * t) * Real.exp (-h x * t) ^ (n - 1) =
        Real.exp (-(h y + ((n : ℝ) - 1) * h x) * t)) ∧
      ex5Profit h n V r x y = (h y * V - y) / (h y + ((n : ℝ) - 1) * h x + r) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨fun t => ?_, ?_⟩
  · rw [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub hn, Nat.cast_one]
    ring_nf
  · unfold ex5Profit
    have h1 := ex5_h_nonneg T hx
    have h2 := ex5_h_nonneg T hy
    rw [pr_integral (by nlinarith)]
    congr 1
    ring

theorem ex5_profit_eq_W (T : Ex5Tech h h') {n : ℕ} (hn : 1 ≤ n) {V r x y : ℝ}
    (hr : 0 < r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ex5Profit h n V r x y = prW h 0 V (((n : ℝ) - 1) * h x + r) y := by
  rw [(exercise_10_5_i_profit T hn hr hx hy).2]
  unfold prW
  congr 1 <;> ring

/-- **Equation (10.4)** (Tirole, Answer to Exercise 10.5, p. 416). With `c = H(x) + r`, the
derivative of the profit `W(y) = (h(y)V − y)/(h(y) + c)` is the left-hand side of (10.4) divided
by `(h(y) + c)²`; so the first-order condition `W'(y) = 0` is (10.4):
`[H(x) + r][h'(y)V − 1] − h(y) + h'(y)y = 0`. -/
theorem eq_10_4 (T : Ex5Tech h h') {V c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    HasDerivAt (prW h 0 V c) (ex5Phi h h' V c y / (c + h y) ^ 2) y ∧
      (ex5Phi h h' V c y = 0 ↔ h' y * (V - prW h 0 V c y) = 1) := by
  have hD : 0 < c + h y := by linarith [ex5_h_nonneg T hy.le]
  have hnum : prNum h 0 V c (h' y) y = ex5Phi h h' V c y := by
    unfold prNum ex5Phi; ring
  refine ⟨?_, ?_⟩
  · rw [← hnum]
    exact pr_W_hasDerivAt (T.hasDeriv y hy) hD.ne'
  · rw [← hnum]
    exact pr_foc_iff hD

/-- The left-hand side of (10.4) is strictly decreasing in `y` (Answer, p. 416: what is true in
place of "the objective function is strictly concave"). -/
theorem ex5_phi_anti (T : Ex5Tech h h') {V c : ℝ} (hc : 0 < c) (hV : 0 ≤ V) :
    StrictAntiOn (ex5Phi h h' V c) (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have hy₁' : 0 < y₁ := hy₁
  have hy₂' : 0 < y₂ := hy₂
  have ht := ex5_tan T hy₂' hy₁'.le hlt.ne
  have ha := T.anti hy₁ hy₂ hlt
  have hk : 0 < (h' y₁ - h' y₂) * (c * V + y₁) := mul_pos (by linarith) (by nlinarith)
  unfold ex5Phi
  nlinarith

/-- A root of (10.4) is the unique global maximiser of the profit over `y ≥ 0`. -/
theorem ex5_root_max (T : Ex5Tech h h') {V c y : ℝ} (hc : 0 < c) (hy : 0 < y)
    (h0 : ex5Phi h h' V c y = 0) :
    ∀ z, 0 ≤ z → z ≠ y → prW h 0 V c z < prW h 0 V c y :=
  pr_global_br_strict (fun z hz => by linarith [ex5_h_nonneg T hz]) hy.le
    (fun z hz hne => ex5_tan T hy hz hne) (T.pos y hy) ((eq_10_4 T hc hy).2.1 h0)

/-- `h'` is arbitrarily large near `0` and arbitrarily small near `∞`. -/
theorem ex5_bounds (T : Ex5Tech h h') (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∃ a, 0 < a ∧ a < 1 ∧ M < h' a) ∧ ∃ b, 1 < b ∧ h' b < ε := by
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ha1, ha2⟩ :=
      ((T.lim0.eventually_gt_atTop M).and (Ioo_mem_nhdsGT zero_lt_one)).exists
    exact ⟨a, ha2.1, ha2.2, ha1⟩
  · obtain ⟨b, hb1, hb2⟩ :=
      ((T.limTop.eventually_lt_const hε).and (Filter.eventually_gt_atTop 1)).exists
    exact ⟨b, hb2, hb1⟩

/-- Intermediate value step: a function continuous on `(0, ∞)`, positive at `a` and negative at
`b > a > 0`, has a root in `(0, ∞)`. -/
theorem ex5_ivt {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioi 0)) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hfa : 0 < f a) (hfb : f b < 0) : ∃ y, 0 < y ∧ f y = 0 := by
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun z hz => lt_of_lt_of_le ha hz.1
  obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc' hab (hf.mono hsub) ⟨hfb.le, hfa.le⟩
  exact ⟨y, hsub hy, hfy⟩

theorem ex5_phi_cont (T : Ex5Tech h h') (V : ℝ) {c : ℝ → ℝ}
    (hc : ContinuousOn c (Set.Ioi 0)) :
    ContinuousOn (fun y => ex5Phi h h' V (c y) y) (Set.Ioi 0) := by
  unfold ex5Phi
  have h1 : ContinuousOn h (Set.Ioi 0) := T.cont.mono Set.Ioi_subset_Ici_self
  exact ((hc.mul ((T.dcont.mul continuousOn_const).sub continuousOn_const)).sub h1).add
    (T.dcont.mul continuousOn_id)

/-- Existence of a root of (10.4) for every `c = H(x) + r > 0`. -/
theorem ex5_root_exists (T : Ex5Tech h h') {V c : ℝ} (hc : 0 < c) (hV : 0 < V) :
    ∃ y, 0 < y ∧ ex5Phi h h' V c y = 0 := by
  obtain ⟨⟨a, ha0, ha1, haM⟩, b, hb1, hbε⟩ :=
    ex5_bounds T ((c + h 1) / (c * V)) (ε := 1 / V) (by positivity)
  have hcV : 0 < c * V := mul_pos hc hV
  refine ex5_ivt (b := b) (ex5_phi_cont T V continuousOn_const) ha0 (by linarith) ?_ ?_
  · have hh : h a < h 1 := ex5_h_strictMono T (Set.mem_Ici.2 ha0.le) (Set.mem_Ici.2 zero_le_one) ha1
    have hpa := T.pos a ha0
    rw [div_lt_iff₀ hcV] at haM
    unfold ex5Phi
    nlinarith
  · have hb0 : 0 < b := by linarith
    have hg := ex5_h_gt T hb0
    rw [lt_div_iff₀ hV] at hbε
    unfold ex5Phi
    nlinarith

/-- Two roots of (10.4) for `0 < c₁ < c₂` are ordered: the best response increases with
`H(x) + r` (Answer, p. 416: `dR/dH > 0`). -/
theorem ex5_root_mono (T : Ex5Tech h h') {V c₁ c₂ y₁ y₂ : ℝ} (hV : 0 ≤ V) (hc₁ : 0 < c₁)
    (hc : c₁ < c₂) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (h₁ : ex5Phi h h' V c₁ y₁ = 0)
    (h₂ : ex5Phi h h' V c₂ y₂ = 0) : y₁ < y₂ := by
  have hg := ex5_h_gt T hy₁
  have hpos : 0 < h' y₁ * V - 1 := by
    unfold ex5Phi at h₁
    by_contra hle
    have hle' := not_lt.1 hle
    nlinarith
  have hphi : 0 < ex5Phi h h' V c₂ y₁ := by
    have : ex5Phi h h' V c₂ y₁ = ex5Phi h h' V c₁ y₁ + (c₂ - c₁) * (h' y₁ * V - 1) := by
      unfold ex5Phi; ring
    rw [this, h₁]
    nlinarith
  by_contra hle
  rcases eq_or_lt_of_le (not_lt.1 hle) with heq | hlt
  · rw [heq] at h₂; linarith
  · have := ex5_phi_anti T (by linarith : 0 < c₂) hV (Set.mem_Ioi.2 hy₂) (Set.mem_Ioi.2 hy₁) hlt
    linarith

/-- `y` is a best response, in Exercise 10.5, to rivals' common intensity `x`. -/
def ex5IsBR (h : ℝ → ℝ) (n : ℕ) (V r x y : ℝ) : Prop :=
  0 ≤ y ∧ ∀ z, 0 ≤ z → ex5Profit h n V r x z ≤ ex5Profit h n V r x y

theorem ex5_isBR_iff (T : Ex5Tech h h') {n : ℕ} (hn : 1 ≤ n) {V r x : ℝ} (hV : 0 < V)
    (hr : 0 < r) (hx : 0 ≤ x) (y : ℝ) :
    ex5IsBR h n V r x y ↔ 0 < y ∧ ex5Phi h h' V (((n : ℝ) - 1) * h x + r) y = 0 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set c := ((n : ℝ) - 1) * h x + r with hcdef
  have hc : 0 < c := by nlinarith [ex5_h_nonneg T hx]
  have hW : ∀ z, 0 ≤ z → ex5Profit h n V r x z = prW h 0 V c z :=
    fun z hz => ex5_profit_eq_W T hn hr hx hz
  obtain ⟨y₀, hy₀, hroot⟩ := ex5_root_exists T hc hV
  have hmax := ex5_root_max T hc hy₀ hroot
  constructor
  · rintro ⟨hy, hbr⟩
    by_cases hne : y = y₀
    · rw [hne]; exact ⟨hy₀, hroot⟩
    · have h1 := hmax y hy hne
      have h2 := hbr y₀ hy₀.le
      rw [hW y hy, hW y₀ hy₀.le] at h2
      linarith
  · rintro ⟨hy, hroot'⟩
    refine ⟨hy.le, fun z hz => ?_⟩
    rw [hW z hz, hW y hy.le]
    by_cases hne : z = y
    · rw [hne]
    · exact (ex5_root_max T hc hy hroot' z hz hne).le

/-- **Exercise 10.5 (i)** (Tirole, p. 396; Answer p. 416), the reaction curve. For every rivals'
intensity `x ≥ 0` there is exactly one best response `R(x)`; it is interior and it is the
unique root of (10.4). -/
theorem exercise_10_5_i (T : Ex5Tech h h') {n : ℕ} (hn : 1 ≤ n) {V r x : ℝ} (hV : 0 < V)
    (hr : 0 < r) (hx : 0 ≤ x) :
    (∃! y, ex5IsBR h n V r x y) ∧
      ∀ y, ex5IsBR h n V r x y ↔ 0 < y ∧ ex5Phi h h' V (((n : ℝ) - 1) * h x + r) y = 0 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < ((n : ℝ) - 1) * h x + r := by nlinarith [ex5_h_nonneg T hx]
  have hiff := ex5_isBR_iff T hn hV hr hx
  refine ⟨?_, hiff⟩
  obtain ⟨y₀, hy₀, hroot⟩ := ex5_root_exists T hc hV
  refine ⟨y₀, (hiff y₀).2 ⟨hy₀, hroot⟩, fun y hy => ?_⟩
  obtain ⟨hy', hr'⟩ := (hiff y).1 hy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := ex5_phi_anti T hc hV.le (Set.mem_Ioi.2 hy') (Set.mem_Ioi.2 hy₀) hlt
    linarith
  · have := ex5_phi_anti T hc hV.le (Set.mem_Ioi.2 hy₀) (Set.mem_Ioi.2 hy') hgt
    linarith

/-- **Exercise 10.5 (i)** (Tirole, p. 396), the reaction curve is upward sloping: for `n ≥ 2`
and `0 ≤ x₁ < x₂`, `R(x₁) < R(x₂)`. Interpretation (Answer): when rivals raise their research
intensity (or, `answer_10_5_more_rivals`, become more numerous), the firm speeds up. -/
theorem exercise_10_5_i_slope (T : Ex5Tech h h') {n : ℕ} (hn : 2 ≤ n) {V r x₁ x₂ y₁ y₂ : ℝ}
    (hV : 0 < V) (hr : 0 < r) (hx₁ : 0 ≤ x₁) (hlt : x₁ < x₂) (h₁ : ex5IsBR h n V r x₁ y₁)
    (h₂ : ex5IsBR h n V r x₂ y₂) : y₁ < y₂ := by
  have hn1 : 1 ≤ n := by omega
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hy₁, e₁⟩ := (ex5_isBR_iff T hn1 hV hr hx₁ y₁).1 h₁
  obtain ⟨hy₂, e₂⟩ := (ex5_isBR_iff T hn1 hV hr (by linarith) y₂).1 h₂
  have hh : h x₁ < h x₂ :=
    ex5_h_strictMono T (Set.mem_Ici.2 hx₁) (Set.mem_Ici.2 (by linarith)) hlt
  exact ex5_root_mono T hV.le (by nlinarith [ex5_h_nonneg T hx₁]) (by nlinarith) hy₁ hy₂ e₁ e₂

/-- **Answer to Exercise 10.5 (i)** (p. 416): "when the number of rivals increases ... firm 1
speeds up": for rivals' intensity `x > 0` and `1 ≤ n₁ < n₂`, the best response to `x` with `n₂`
firms strictly exceeds the one with `n₁` firms. -/
theorem answer_10_5_more_rivals (T : Ex5Tech h h') {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn : n₁ < n₂)
    {V r x y₁ y₂ : ℝ} (hV : 0 < V) (hr : 0 < r) (hx : 0 < x) (h₁ : ex5IsBR h n₁ V r x y₁)
    (h₂ : ex5IsBR h n₂ V r x y₂) : y₁ < y₂ := by
  have hn' : (n₁ : ℝ) < n₂ := by exact_mod_cast hn
  have hn1' : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
  obtain ⟨hy₁, e₁⟩ := (ex5_isBR_iff T hn₁ hV hr hx.le y₁).1 h₁
  obtain ⟨hy₂, e₂⟩ := (ex5_isBR_iff T (by omega) hV hr hx.le y₂).1 h₂
  have hhx : 0 < h x := by
    have := ex5_h_gt T hx; have := T.pos x hx; nlinarith
  exact ex5_root_mono T hV.le (by nlinarith) (by nlinarith) hy₁ hy₂ e₁ e₂

/-- **Correction to the Answer to Exercise 10.5** (p. 416), the true part of "(The objective
function is strictly concave.)": the profit is strictly quasi-concave, its derivative being
positive below the best response `R` and negative above it. -/
theorem answer_10_5_quasiconcave (T : Ex5Tech h h') {V c R : ℝ} (hV : 0 ≤ V) (hc : 0 < c)
    (hR : 0 < R) (h0 : ex5Phi h h' V c R = 0) {y : ℝ} (hy : 0 < y) :
    (y < R → 0 < ex5Phi h h' V c y / (c + h y) ^ 2) ∧
      (R < y → ex5Phi h h' V c y / (c + h y) ^ 2 < 0) := by
  have hD : 0 < (c + h y) ^ 2 := by have := ex5_h_nonneg T hy.le; positivity
  refine ⟨fun hlt => div_pos ?_ hD, fun hlt => div_neg_of_neg_of_pos ?_ hD⟩
  · have := ex5_phi_anti T hc hV (Set.mem_Ioi.2 hy) (Set.mem_Ioi.2 hR) hlt; linarith
  · have := ex5_phi_anti T hc hV (Set.mem_Ioi.2 hR) (Set.mem_Ioi.2 hy) hlt; linarith

/-- The square-root technology `h(x) = √x`, `h'(x) = 1/(2√x)` satisfies all the assumptions of
Exercise 10.5. -/
theorem ex5_sqrt_tech : Ex5Tech Real.sqrt (fun y => 1 / (2 * Real.sqrt y)) := by
  refine ⟨Real.sqrt_zero, Real.continuous_sqrt.continuousOn, fun y hy => pr_sqrt_hasDerivAt hy,
    fun y hy => by have := Real.sqrt_pos.2 hy; positivity, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    have h1 : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt (le_of_lt ha) hab
    have h2 := Real.sqrt_pos.2 (show (0 : ℝ) < a from ha)
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  · intro y hy
    have h2 : Real.sqrt y ≠ 0 := (Real.sqrt_pos.2 (show (0 : ℝ) < y from hy)).ne'
    exact (continuousAt_const.div (Real.continuous_sqrt.continuousAt.const_mul 2)
      (by positivity)).continuousWithinAt
  · have h1 : Filter.Tendsto (fun y => 2 * Real.sqrt y) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := ((Real.continuous_sqrt.const_mul 2).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact mul_pos two_pos (Real.sqrt_pos.2 hy)
    exact (tendsto_inv_nhdsGT_zero.comp h1).congr fun y => by simp [one_div]
  · have h1 : Filter.Tendsto (fun y => 2 * Real.sqrt y) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.const_mul_atTop two_pos
    exact (tendsto_inv_atTop_zero.comp h1).congr fun y => by simp [one_div]

/-- **Correction to the Answer to Exercise 10.5** (p. 416): the profit need not be concave.
With `h = √·`, `V = 1`, `n = 2`, `r = 1/2`, rivals at `x = 1/4` (so `H(x) + r = 1`), the
profit `(√y − y)/(√y + 1)` violates concavity at `y = 1, 49` and their midpoint `25`. -/
theorem answer_10_5_not_concave :
    ¬ ConcaveOn ℝ (Set.Ici 0) (fun y => ex5Profit Real.sqrt 2 1 (1 / 2) (1 / 4) y) := by
  intro hconc
  have hs : ∀ a : ℝ, 0 ≤ a → Real.sqrt (a ^ 2) = a := fun a ha => Real.sqrt_sq ha
  have hW : ∀ y, 0 ≤ y → ex5Profit Real.sqrt 2 1 (1 / 2) (1 / 4) y =
      (Real.sqrt y * 1 - y) / (Real.sqrt y + 1) := by
    intro y hy
    rw [(exercise_10_5_i_profit ex5_sqrt_tech (n := 2) (by norm_num) (V := 1) (by norm_num)
      (by norm_num) hy).2]
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, hs _ (by norm_num)]
    congr 1
    norm_num
    ring
  have h := hconc.2 (Set.mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 1))
    (Set.mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 49)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at h
  rw [hW 1 (by norm_num), hW 49 (by norm_num), show (1 / 2 : ℝ) * 1 + 1 / 2 * 49 = 25 by norm_num,
    hW 25 (by norm_num), Real.sqrt_one, show (49 : ℝ) = 7 ^ 2 by norm_num, hs 7 (by norm_num),
    show (25 : ℝ) = 5 ^ 2 by norm_num, hs 5 (by norm_num)] at h
  norm_num at h

/-! #### Exercise 10.5 (ii): the symmetric equilibrium -/

/-- The left-hand side of (10.5): `[(n − 1)h(x) + r][h'(x)V − 1] − h(x) + h'(x)x`. -/
def ex5Psi (h h' : ℝ → ℝ) (n : ℕ) (V r x : ℝ) : ℝ := ex5Phi h h' V (((n : ℝ) - 1) * h x + r) x

/-- **Equation (10.5)** (Tirole, Answer to Exercise 10.5 (ii), p. 416). `x` is a symmetric Nash
equilibrium intensity (`x = R(x)`: a best response when all rivals play `x`) iff `x > 0` and
`[(n − 1)h(x) + r][h'(x)V − 1] − h(x) + h'(x)x = 0`. -/
theorem eq_10_5 (T : Ex5Tech h h') {n : ℕ} (hn : 1 ≤ n) {V r x : ℝ} (hV : 0 < V)
    (hr : 0 < r) (hx : 0 ≤ x) : ex5IsBR h n V r x x ↔ 0 < x ∧ ex5Psi h h' n V r x = 0 :=
  ex5_isBR_iff T hn hV hr hx x

/-- **Exercise 10.5 (ii)** (Tirole, p. 396; Answer p. 416), existence: the left-hand side of
(10.5) is positive near `0` (`h'(0) = +∞`) and negative for large `x` (`h'(∞) = 0`), so a
symmetric Nash equilibrium exists. -/
theorem exercise_10_5_ii_exists (T : Ex5Tech h h') {n : ℕ} (hn : 1 ≤ n) {V r : ℝ}
    (hV : 0 < V) (hr : 0 < r) : ∃ x, 0 < x ∧ ex5IsBR h n V r x x := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hrV : 0 < r * V := mul_pos hr hV
  obtain ⟨⟨a, ha0, ha1, haM⟩, b, hb1, hbε⟩ :=
    ex5_bounds T ((n * h 1 + r) / (r * V)) (ε := 1 / V) (by positivity)
  have hcont : ContinuousOn (fun y => ((n : ℝ) - 1) * h y + r) (Set.Ioi 0) :=
    (continuousOn_const.mul (T.cont.mono Set.Ioi_subset_Ici_self)).add continuousOn_const
  obtain ⟨x, hx, hroot⟩ : ∃ x, 0 < x ∧ ex5Psi h h' n V r x = 0 := by
    refine ex5_ivt (b := b) (ex5_phi_cont T V hcont) ha0 (by linarith) ?_ ?_
    · have hh : h a < h 1 :=
        ex5_h_strictMono T (Set.mem_Ici.2 ha0.le) (Set.mem_Ici.2 zero_le_one) ha1
      have hpa := T.pos a ha0
      have hha := ex5_h_nonneg T ha0.le
      rw [div_lt_iff₀ hrV] at haM
      change 0 < ex5Phi h h' V (((n : ℝ) - 1) * h a + r) a
      unfold ex5Phi
      have h3 : 0 ≤ ((n : ℝ) - 1) * h a * (h' a * V) := by
        have : 0 ≤ (n : ℝ) - 1 := by linarith
        positivity
      nlinarith
    · have hb0 : 0 < b := by linarith
      have hg := ex5_h_gt T hb0
      have hhb := ex5_h_nonneg T hb0.le
      rw [lt_div_iff₀ hV] at hbε
      change ex5Phi h h' V (((n : ℝ) - 1) * h b + r) b < 0
      unfold ex5Phi
      have hc : 0 < ((n : ℝ) - 1) * h b + r := by nlinarith
      nlinarith
  exact ⟨x, hx, (eq_10_5 T hn hV hr hx.le).2 ⟨hx, hroot⟩⟩

/-- **Exercise 10.5 (ii)** (Tirole, Answer p. 416), uniqueness under Lee and Wilde's stability
condition (the left-hand side of (10.5) decreases with `x`). -/
theorem exercise_10_5_ii_unique (T : Ex5Tech h h') {n : ℕ} (hn : 1 ≤ n) {V r : ℝ}
    (hV : 0 < V) (hr : 0 < r) (hstab : StrictAntiOn (ex5Psi h h' n V r) (Set.Ioi 0))
    {x₁ x₂ : ℝ} (h₁ : ex5IsBR h n V r x₁ x₁) (h₂ : ex5IsBR h n V r x₂ x₂) : x₁ = x₂ := by
  obtain ⟨hx₁, e₁⟩ := (eq_10_5 T hn hV hr h₁.1).1 h₁
  obtain ⟨hx₂, e₂⟩ := (eq_10_5 T hn hV hr h₂.1).1 h₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hstab (Set.mem_Ioi.2 hx₁) (Set.mem_Ioi.2 hx₂) hlt; linarith
  · have := hstab (Set.mem_Ioi.2 hx₂) (Set.mem_Ioi.2 hx₁) hgt; linarith

/-- **Exercise 10.5 (ii)** (Tirole, Answer p. 416), `dx*/dn > 0`: with the stability condition
for `n₂`, the symmetric equilibrium intensity strictly increases with the number of firms. -/
theorem exercise_10_5_ii_statics (T : Ex5Tech h h') {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn : n₁ < n₂)
    {V r : ℝ} (hV : 0 < V) (hr : 0 < r) (hstab : StrictAntiOn (ex5Psi h h' n₂ V r) (Set.Ioi 0))
    {x₁ x₂ : ℝ} (h₁ : ex5IsBR h n₁ V r x₁ x₁) (h₂ : ex5IsBR h n₂ V r x₂ x₂) : x₁ < x₂ := by
  have hn' : (n₁ : ℝ) < n₂ := by exact_mod_cast hn
  have hn1' : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
  obtain ⟨hx₁, e₁⟩ := (eq_10_5 T hn₁ hV hr h₁.1).1 h₁
  obtain ⟨hx₂, e₂⟩ := (eq_10_5 T (by omega) hV hr h₂.1).1 h₂
  have hg := ex5_h_gt T hx₁
  have hpx := T.pos x₁ hx₁
  have hhx : 0 < h x₁ := by nlinarith
  unfold ex5Psi ex5Phi at e₁
  have hpos : 0 < h' x₁ * V - 1 := by
    by_contra hle
    have hle' := not_lt.1 hle
    have : 0 < ((n₁ : ℝ) - 1) * h x₁ + r := by nlinarith
    nlinarith
  have hpsi : 0 < ex5Psi h h' n₂ V r x₁ := by
    unfold ex5Psi ex5Phi
    nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < n₂ - n₁) hhx) hpos]
  by_contra hle
  rcases eq_or_lt_of_le (not_lt.1 hle) with heq | hlt
  · rw [heq] at e₂; linarith
  · have := hstab (Set.mem_Ioi.2 hx₂) (Set.mem_Ioi.2 hx₁) hlt; linarith

/-- Expected social surplus when each of the `n` labs spends `x` and the patent is worth `V`
to society: `∫₀^∞ e^{−rt} e^{−nh(x)t}(nh(x)V − nx) dt`. -/
noncomputable def ex5Welfare (h : ℝ → ℝ) (n : ℕ) (V r x : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-r * t) * Real.exp (-((n : ℝ) * h x) * t) *
    ((n : ℝ) * h x * V - n * x)

theorem ex5_welfare_eq (T : Ex5Tech h h') {n : ℕ} (hn : 1 ≤ n) {V r x : ℝ} (hr : 0 < r)
    (hx : 0 ≤ x) : ex5Welfare h n V r x = prW h 0 V (r / n) x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh := ex5_h_nonneg T hx
  unfold ex5Welfare prW
  rw [pr_integral (by positivity)]
  field_simp
  ring

/-- **Exercise 10.5 (ii)** (Tirole, p. 396; Answer p. 416), socially too much R&D. If `V` is
also the social value of the patent and `n ≥ 2`, the planner's per-lab intensity (maximising
the expected social surplus over common intensities `x ≥ 0`) exists and is strictly below the
symmetric equilibrium intensity `x*`. -/
theorem exercise_10_5_ii (T : Ex5Tech h h') {n : ℕ} (hn : 2 ≤ n) {V r : ℝ} (hV : 0 < V)
    (hr : 0 < r) :
    (∃ xs, 0 ≤ xs ∧ ∀ x, 0 ≤ x → ex5Welfare h n V r x ≤ ex5Welfare h n V r xs) ∧
      ∀ xs xe, 0 ≤ xs → (∀ x, 0 ≤ x → ex5Welfare h n V r x ≤ ex5Welfare h n V r xs) →
        ex5IsBR h n V r xe xe → xs < xe := by
  have hn1 : 1 ≤ n := by omega
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < r / n := by positivity
  obtain ⟨y₀, hy₀, hroot⟩ := ex5_root_exists T hc hV
  have hmax := ex5_root_max T hc hy₀ hroot
  refine ⟨⟨y₀, hy₀.le, fun x hx => ?_⟩, fun xs xe hxs hopt he => ?_⟩
  · rw [ex5_welfare_eq T hn1 hr hx, ex5_welfare_eq T hn1 hr hy₀.le]
    by_cases hne : x = y₀
    · rw [hne]
    · exact (hmax x hx hne).le
  · -- the planner's optimum is the root of (10.4) with `c = r/n`
    have hxs_eq : xs = y₀ := by
      by_contra hne
      have h1 := hmax xs hxs hne
      have h2 := hopt y₀ hy₀.le
      rw [ex5_welfare_eq T hn1 hr hxs, ex5_welfare_eq T hn1 hr hy₀.le] at h2
      linarith
    obtain ⟨hxe, e⟩ := (eq_10_5 T hn1 hV hr he.1).1 he
    have hhx := ex5_h_nonneg T hxe.le
    have hlt : r / n < ((n : ℝ) - 1) * h xe + r := by
      have : r / n < r := div_lt_self hr (by linarith)
      nlinarith
    rw [hxs_eq]
    exact ex5_root_mono T hV.le hc hlt hy₀ hxe hroot e

/-- **Answer to Exercise 10.5** (p. 417), the basic externality. At a symmetric equilibrium
`x* > 0`: lowering one's own expenditure has a zero first-order effect on one's own profit
(the derivative of the own profit vanishes), while a rival's expenditure `z` lowers the firm's
profit `(h(x*)V − x*)/(h(x*) + (n − 2)h(x*) + h(z) + r)` to the first order (negative
derivative at `z = x*`). -/
theorem answer_10_5_externality (T : Ex5Tech h h') {n : ℕ} (hn : 2 ≤ n) {V r x : ℝ}
    (hV : 0 < V) (hr : 0 < r) (he : ex5IsBR h n V r x x) :
    HasDerivAt (prW h 0 V (((n : ℝ) - 1) * h x + r)) 0 x ∧
      ∃ dz, dz < 0 ∧ HasDerivAt
        (fun z => (h x * V - x) / (h x + (((n : ℝ) - 2) * h x + h z + r))) dz x := by
  have hn1 : 1 ≤ n := by omega
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hx, e⟩ := (eq_10_5 T hn1 hV hr he.1).1 he
  have hhx := ex5_h_nonneg T hx.le
  set c := ((n : ℝ) - 1) * h x + r with hcdef
  have hc : 0 < c := by nlinarith
  have e' : ex5Phi h h' V c x = 0 := e
  refine ⟨?_, ?_⟩
  · have := (eq_10_4 (V := V) T hc hx).1
    rw [e', zero_div] at this
    exact this
  · -- the equilibrium profit is positive: it beats `y = 0`
    have hprof : 0 < h x * V - x := by
      have h1 := ex5_root_max T hc hx e' 0 le_rfl hx.ne
      unfold prW at h1
      rw [T.zero] at h1
      have hD : 0 < c + h x := by linarith
      rw [show (0 - 0 + V * 0) / (c + 0) = (0 : ℝ) by ring, lt_div_iff₀ hD] at h1
      linarith
    have hK : 0 < h x + (((n : ℝ) - 2) * h x + h x + r) := by nlinarith
    have hd := ((T.hasDeriv x hx).const_add (((n : ℝ) - 2) * h x)).add_const r
    have hd2 := hd.const_add (h x)
    have hq := (hasDerivAt_const x (h x * V - x)).div hd2 (by linarith)
    refine ⟨_, ?_, hq.congr_deriv rfl⟩
    have hp := T.pos x hx
    apply div_neg_of_neg_of_pos
    · nlinarith
    · positivity

/-- The stability condition holds for `h = √·`: for `n ≥ 1`, `V, r > 0` the left-hand side of
(10.5) is strictly decreasing, so the symmetric equilibrium is unique. -/
theorem exercise_10_5_ii_sqrt_stable {n : ℕ} (hn : 1 ≤ n) {V r : ℝ} (hV : 0 < V) (hr : 0 < r) :
    StrictAntiOn (ex5Psi Real.sqrt (fun y => 1 / (2 * Real.sqrt y)) n V r) (Set.Ioi 0) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have key : ∀ x, 0 < x → ex5Psi Real.sqrt (fun y => 1 / (2 * Real.sqrt y)) n V r x =
      ((n : ℝ) - 1) * V / 2 - ((n : ℝ) - 1) * Real.sqrt x + r * V / (2 * Real.sqrt x) - r -
        Real.sqrt x / 2 := by
    intro x hx
    have hu := Real.sqrt_pos.2 hx
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
    unfold ex5Psi ex5Phi
    field_simp
    linear_combination (-1 : ℝ) * hsq
  intro x₁ hx₁ x₂ hx₂ hlt
  have hx₁' : 0 < x₁ := hx₁
  have hx₂' : 0 < x₂ := hx₂
  rw [key x₁ hx₁', key x₂ hx₂']
  have hu₁ := Real.sqrt_pos.2 hx₁'
  have hu : Real.sqrt x₁ < Real.sqrt x₂ := Real.sqrt_lt_sqrt hx₁'.le hlt
  have hinv : r * V / (2 * Real.sqrt x₂) < r * V / (2 * Real.sqrt x₁) :=
    div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
  nlinarith

end TIO.ResearchDevelopment

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Patent races: choice of technology and risk

Tirole, §10.2.2 (pp. 396-399), §10.3 and §10.4 (pp. 399-401), footnotes 14-26, Exercise 10.6
and its Answer (p. 417).

* **The safe/risky example** (Dasgupta-Maskin, Klette-de Meza, p. 397). Discovery dates uniform
  on `[1, 2]` (safe) or `[0, 3]` (risky), payoff `v(4 − t)` to the first discoverer. The four
  race payoffs `4v/3`, `29v/18`, `23v/18`, `3v/2` and the monopolist's `5v/2` are computed as
  integrals; the risky technology is strictly dominant and imposes a negative externality
  (`claim_10_2_k`).
* **Footnote 15.** `t ↦ e^{−rt}` is strictly convex: a mean-preserving spread raises the
  discounted value; the R&D monopolist strictly prefers the risky technology once `r > 0`.
* **Exercise 10.6 (i).** For densities differentiable in `t` with `f − (T − t)f_t ≥ 0`, firm 1's
  payoff is antitone in the rival's risk parameter (integration by parts, the Answer's identity
  in difference form), strictly under strict conditions; a smooth increasing-risk family
  (`exercise_10_6_i_instance`).
* **Exercise 10.6 (ii).** At a symmetric equilibrium both firms gain from a slight symmetric
  reduction of `ρ` (`exercise_10_6_ii_local`); the cooperative choice is at most the competitive
  one, given a STRICT decrease in the rival's `ρ` (`exercise_10_6_ii`), with a concrete
  equilibrium of a smooth family (`exercise_10_6_ii_instance`: `ρ̃ = 14/307 < ρ* = 1/10`) and
  a counterexample with only the weak decrease (`exercise_10_6_ii_weak_fails`).

Departures (see the corrections file): the Answer's derivative identity is proved in difference
form (no differentiation under the integral sign); mean preservation is not needed for (i);
(ii) needs the strict version of (i); the remark "as is the case for the uniform distribution"
is valid only for densities with no upward jump inside `(0, T)` (see the corrections file).
-/

namespace TIO.ResearchDevelopment

/-! ### Polynomial integrals -/

/-- `∫ₐᵇ (c₀ + c₁t + ⋯ + c₆t⁶) dt`. -/
theorem rk_poly_integral (c₀ c₁ c₂ c₃ c₄ c₅ c₆ a b : ℝ) :
    ∫ t in a..b, (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5 + c₆ * t ^ 6) =
      c₀ * (b - a) + c₁ * (b ^ 2 - a ^ 2) / 2 + c₂ * (b ^ 3 - a ^ 3) / 3 +
        c₃ * (b ^ 4 - a ^ 4) / 4 + c₄ * (b ^ 5 - a ^ 5) / 5 + c₅ * (b ^ 6 - a ^ 6) / 6 +
          c₆ * (b ^ 7 - a ^ 7) / 7 := by
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ => c₀ * x + c₁ * x ^ 2 / 2 +
      c₂ * x ^ 3 / 3 + c₃ * x ^ 4 / 4 + c₄ * x ^ 5 / 5 + c₅ * x ^ 6 / 6 + c₆ * x ^ 7 / 7)
      (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4 + c₅ * x ^ 5 + c₆ * x ^ 6) x := by
    intro x _
    have e := ((((((((hasDerivAt_id' x).const_mul c₀).add
      (((hasDerivAt_pow 2 x).const_mul c₁).div_const 2)).add
      (((hasDerivAt_pow 3 x).const_mul c₂).div_const 3)).add
      (((hasDerivAt_pow 4 x).const_mul c₃).div_const 4)).add
      (((hasDerivAt_pow 5 x).const_mul c₄).div_const 5)).add
      (((hasDerivAt_pow 6 x).const_mul c₅).div_const 6)).add
      (((hasDerivAt_pow 7 x).const_mul c₆).div_const 7))
    convert e using 1
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ => c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 +
      c₅ * t ^ 5 + c₆ * t ^ 6).intervalIntegrable a b)]
  ring

/-! ### The safe/risky example (p. 397) -/

/-- The uniform CDF on `[a, b]`: `min 1 ((t − a)/(b − a))` clipped at `0`. -/
noncomputable def rkUCdf (a b t : ℝ) : ℝ := max 0 (min 1 ((t - a) / (b - a)))

theorem rk_ucdf_cont (a b : ℝ) : Continuous (rkUCdf a b) := by
  unfold rkUCdf
  fun_prop

theorem rk_ucdf_lo {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : rkUCdf a b t = 0 := by
  unfold rkUCdf
  have : (t - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [min_eq_right (by linarith), max_eq_left this]

theorem rk_ucdf_mid {a b t : ℝ} (hab : a < b) (ht₁ : a ≤ t) (ht₂ : t ≤ b) :
    rkUCdf a b t = (t - a) / (b - a) := by
  unfold rkUCdf
  have h1 : (t - a) / (b - a) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h0 : 0 ≤ (t - a) / (b - a) := div_nonneg (by linarith) (by linarith)
  rw [min_eq_right h1, max_eq_right h0]

theorem rk_ucdf_hi {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : rkUCdf a b t = 1 := by
  unfold rkUCdf
  have h1 : 1 ≤ (t - a) / (b - a) := by rw [le_div_iff₀ (by linarith)]; linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

/-- Expected payoff, in the example of p. 397, of a firm whose discovery date is uniform on
`[a₁, b₁]` against a rival uniform on `[a₂, b₂]` (independent; the first discoverer gets
`v(4 − t)`, the discovery being superseded at date 4; ties have probability zero):
`∫_{a₁}^{b₁} v(4 − t)/(b₁ − a₁) · (1 − F₂(t)) dt`. -/
noncomputable def rkExPay (v a₁ b₁ a₂ b₂ : ℝ) : ℝ :=
  ∫ t in a₁..b₁, v * (4 - t) / (b₁ - a₁) * (1 - rkUCdf a₂ b₂ t)

/-- The R&D monopolist's expected profit with a uniform discovery date on `[a, b]`. -/
noncomputable def rkExMono (v a b : ℝ) : ℝ := ∫ t in a..b, v * (4 - t) / (b - a)

theorem rk_ex_cont (v a₁ b₁ a₂ b₂ : ℝ) :
    Continuous fun t => v * (4 - t) / (b₁ - a₁) * (1 - rkUCdf a₂ b₂ t) := by
  have := rk_ucdf_cont a₂ b₂
  fun_prop

theorem rk_ex_SS (v : ℝ) : rkExPay v 1 2 1 2 = 4 / 3 * v := by
  unfold rkExPay
  rw [intervalIntegral.integral_congr (g := fun t => 8 * v + (-6 * v) * t + v * t ^ 2 +
    0 * t ^ 3 + 0 * t ^ 4 + 0 * t ^ 5 + 0 * t ^ 6) (fun t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      simp only
      rw [rk_ucdf_mid (by norm_num) ht.1 ht.2]
      ring), rk_poly_integral]
  ring

theorem rk_ex_SR (v : ℝ) : rkExPay v 1 2 0 3 = 23 / 18 * v := by
  unfold rkExPay
  rw [intervalIntegral.integral_congr (g := fun t => 4 * v + (-7 / 3 * v) * t + v / 3 * t ^ 2 +
    0 * t ^ 3 + 0 * t ^ 4 + 0 * t ^ 5 + 0 * t ^ 6) (fun t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      simp only
      rw [rk_ucdf_mid (by norm_num) (by linarith [ht.1]) (by linarith [ht.2])]
      ring), rk_poly_integral]
  ring

theorem rk_ex_RR (v : ℝ) : rkExPay v 0 3 0 3 = 3 / 2 * v := by
  unfold rkExPay
  rw [intervalIntegral.integral_congr (g := fun t => 4 / 3 * v + (-7 / 9 * v) * t +
    v / 9 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 + 0 * t ^ 5 + 0 * t ^ 6) (fun t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      simp only
      rw [rk_ucdf_mid (by norm_num) ht.1 ht.2]
      ring), rk_poly_integral]
  ring

theorem rk_ex_RS (v : ℝ) : rkExPay v 0 3 1 2 = 29 / 18 * v := by
  unfold rkExPay
  have hi := fun a b => (rk_ex_cont v 0 3 1 2).intervalIntegrable (μ := MeasureTheory.volume) a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 3),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 1 2) (hi 2 3)]
  rw [intervalIntegral.integral_congr (a := 0) (b := 1) (g := fun t => 4 / 3 * v +
    (-1 / 3 * v) * t + 0 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 + 0 * t ^ 5 + 0 * t ^ 6) (fun t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      simp only
      rw [rk_ucdf_lo (by norm_num) ht.2]
      ring), rk_poly_integral]
  rw [intervalIntegral.integral_congr (a := 1) (b := 2) (g := fun t => 8 / 3 * v + (-2 * v) * t +
    v / 3 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 + 0 * t ^ 5 + 0 * t ^ 6) (fun t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      simp only
      rw [rk_ucdf_mid (by norm_num) ht.1 ht.2]
      ring), rk_poly_integral]
  rw [intervalIntegral.integral_congr (a := 2) (b := 3) (g := fun _ => (0 : ℝ)) (fun t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      simp only
      rw [rk_ucdf_hi (by norm_num) ht.1]
      ring), intervalIntegral.integral_zero]
  ring

theorem rk_ex_mono (v a b : ℝ) (hab : a < b) : rkExMono v a b = v * (4 - (a + b) / 2) := by
  unfold rkExMono
  rw [intervalIntegral.integral_congr (g := fun t => 4 * v / (b - a) + (-v / (b - a)) * t +
    0 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 + 0 * t ^ 5 + 0 * t ^ 6) (fun t _ => by
      simp only
      ring), rk_poly_integral]
  have : b - a ≠ 0 := by linarith
  field_simp
  ring

/-- **Claim** (Tirole, §10.2.2.1, p. 397; Dasgupta-Maskin, Klette-de Meza). Safe technology:
discovery date uniform on `[1, 2]`; risky: uniform on `[0, 3]`; no discounting, payoff
`v(4 − t)`, `v > 0`. (i) An R&D monopolist is indifferent: expected profit `2.5v` with either.
(ii) In the race the payoffs (row: own technology, column: rival's) are `SS = 4v/3`,
`SR = 23v/18`, `RS = 29v/18`, `RR = 3v/2`, so the risky technology is strictly dominant ("rivals
in a patent race will choose the risky one") and (iii) a switch to the risky technology lowers
the rival's payoff (the negative externality). -/
theorem claim_10_2_k {v : ℝ} (hv : 0 < v) :
    (rkExMono v 1 2 = 5 / 2 * v ∧ rkExMono v 0 3 = 5 / 2 * v) ∧
      (rkExPay v 1 2 1 2 = 4 / 3 * v ∧ rkExPay v 1 2 0 3 = 23 / 18 * v ∧
        rkExPay v 0 3 1 2 = 29 / 18 * v ∧ rkExPay v 0 3 0 3 = 3 / 2 * v) ∧
      (rkExPay v 1 2 1 2 < rkExPay v 0 3 1 2 ∧ rkExPay v 1 2 0 3 < rkExPay v 0 3 0 3) ∧
      (rkExPay v 1 2 0 3 < rkExPay v 1 2 1 2 ∧ rkExPay v 0 3 0 3 < rkExPay v 0 3 1 2) := by
  rw [rk_ex_mono v 1 2 (by norm_num), rk_ex_mono v 0 3 (by norm_num), rk_ex_SS, rk_ex_SR,
    rk_ex_RS, rk_ex_RR]
  refine ⟨⟨by ring, by ring⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩

/-- Remark on the example (Tirole, p. 397): with both firms risky, each earns `3v/2 > 4v/3`, its
payoff with both safe; by itself the example exhibits dominance and the externality, not a
socially excessive choice of risk (that is Exercise 10.6 (ii)). -/
theorem claim_10_2_k_pareto {v : ℝ} (hv : 0 < v) : rkExPay v 1 2 1 2 < rkExPay v 0 3 0 3 := by
  rw [rk_ex_SS, rk_ex_RR]; linarith

/-- **Footnote 15** (Tirole, p. 397). Under discounting at `r ≠ 0` the objective `e^{−rt}` is
strictly convex in the discovery date: (i) every two-point mean-preserving spread strictly
raises its expectation; (ii) with `r > 0`, the R&D monopolist of the example (value
proportional to `e^{−rt}`) strictly prefers the risky uniform `[0, 3]` to the safe `[1, 2]`. -/
theorem footnote_10_15 {r : ℝ} (hr : r ≠ 0) :
    (∀ s t θ : ℝ, s ≠ t → 0 < θ → θ < 1 →
      Real.exp (-r * (θ * s + (1 - θ) * t)) <
        θ * Real.exp (-r * s) + (1 - θ) * Real.exp (-r * t)) ∧
      (0 < r → ∫ t in (1 : ℝ)..2, Real.exp (-r * t) <
        (∫ t in (0 : ℝ)..3, Real.exp (-r * t)) / 3) := by
  refine ⟨fun s t θ hst hθ0 hθ1 => ?_, fun hr0 => ?_⟩
  · have hne : -r * s ≠ -r * t := by
      intro h; apply hst; have := mul_left_cancel₀ (neg_ne_zero.2 hr) h; exact this
    have := strictConvexOn_exp.2 (Set.mem_univ (-r * s)) (Set.mem_univ (-r * t)) hne hθ0
      (by linarith : 0 < 1 - θ) (by ring)
    simp only [smul_eq_mul] at this
    rw [show -r * (θ * s + (1 - θ) * t) = θ * (-r * s) + (1 - θ) * (-r * t) by ring]
    exact this
  · have hf : ∀ a b : ℝ, ∫ t in a..b, Real.exp (-r * t) =
        (Real.exp (-r * a) - Real.exp (-r * b)) / r := by
      intro a b
      have := TIO.EntryAccommodationExit.pvFlow_eq hr a b 1
      unfold TIO.EntryAccommodationExit.pvFlow at this
      simpa using this
    rw [hf, hf]
    set q := Real.exp (-r) with hq
    have hq0 : 0 < q := Real.exp_pos _
    have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have e2 : Real.exp (-r * 2) = q ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    have e3 : Real.exp (-r * 3) = q ^ 3 := by rw [← Real.exp_nat_mul]; ring_nf
    have e1 : Real.exp (-r * 1) = q := by rw [mul_one]
    have e0 : Real.exp (-r * 0) = 1 := by rw [mul_zero, Real.exp_zero]
    rw [e0, e1, e2, e3, div_div, div_lt_div_iff₀ hr0 (by positivity)]
    nlinarith [mul_pos (pow_pos (sub_pos.2 hq1) 3) hr0]

/-! ### §10.2.2.2 Experience in patent races (pp. 398-399) -/

/-- **Model** (Tirole, §10.2.2.2, p. 398). With experience `ω(t)` and hazard `h(ω(t))` (a
continuous function of time `λ(t)`), the probability `S(t)` of no discovery by `t` solves
`S' = −λ S`, `S(0) = 1`; its unique solution is `S(t) = exp(−∫₀ᵗ λ)`. -/
theorem claim_10_2_experience {lam : ℝ → ℝ} (hlam : Continuous lam) (S : ℝ → ℝ)
    (hS : ∀ t, HasDerivAt S (-lam t * S t) t) (hS0 : S 0 = 1) (t : ℝ) :
    S t = Real.exp (-∫ s in (0 : ℝ)..t, lam s) := by
  set Λ := fun u => ∫ s in (0 : ℝ)..u, lam s with hΛ
  have hΛd : ∀ u, HasDerivAt Λ (lam u) u := fun u =>
    (hlam.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hg : ∀ u, HasDerivAt (fun u => S u * Real.exp (Λ u)) 0 u := by
    intro u
    have he : HasDerivAt (fun u => Real.exp (Λ u)) (Real.exp (Λ u) * lam u) u :=
      (hΛd u).exp
    convert (hS u).mul he using 1
    ring
  have hc := is_const_of_deriv_eq_zero (fun u => (hg u).differentiableAt)
    (fun u => (hg u).deriv) t 0
  simp only [hS0, hΛ, intervalIntegral.integral_same, Real.exp_zero, mul_one] at hc
  rw [Real.exp_neg]
  have hpos : Real.exp (∫ s in (0 : ℝ)..t, lam s) ≠ 0 := (Real.exp_pos _).ne'
  field_simp
  exact hc

/-- **Claim** (Tirole, §10.2.2.2, p. 399, Fudenberg et al. 1983). Accumulating 0, 1 or 2 units
of experience per period costs `0`, `c₁`, `c₂` with `c₂ > 2c₁`; absent impatience an R&D
monopolist prefers one unit per period: reaching `2k` units (`k ≥ 1`) at one unit per period
costs `2k c₁ < k c₂`, the cost at two units per period. -/
theorem claim_10_2_n_monopoly_pace {c₁ c₂ : ℝ} (hc : 2 * c₁ < c₂) {k : ℕ} (hk : 1 ≤ k) :
    (2 * k : ℝ) * c₁ < k * c₂ := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

/-- **Footnote 24** (Tirole, p. 400), in a bargaining model of our choice. If licensing splits
the surplus `S` by the symmetric Nash bargaining solution with status-quo (no-licensing) payoffs
`dL` (licensor) and `dl` (licensee), the licensor gets `dL + (S − dL − dl)/2`, which strictly
decreases with the licensee's status-quo payoff: spillovers that raise `dl` reduce the
licensor's payoff even when licensing occurs. -/
theorem footnote_10_24 (S dL : ℝ) : StrictAnti fun dl : ℝ => dL + (S - dL - dl) / 2 := by
  intro a b hab
  simp only
  linarith

/-! ### Exercise 10.6 (p. 397; Answer p. 417) -/

/-- Firm 1's payoff in Exercise 10.6 (Answer, p. 417):
`Π¹(ρ₁, ρ₂) = ∫₀ᵀ v(T − t) f(t, ρ₁)[1 − F(t, ρ₂)] dt − C(ρ₁)`, for a family of discovery-date
distributions `F(t, ρ)` with densities `f(t, ρ)` (zero interest rate, obsolescence at `T`). -/
noncomputable def rkPayoff (T v : ℝ) (f F : ℝ → ℝ → ℝ) (C : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, v * (T - t) * f t ρ₁ * (1 - F t ρ₂)) - C ρ₁

/-- The Answer's integration by parts, in difference form. Let `G(τ) = ∫₀^τ [F(t,ρ₂') −
F(t,ρ₂)] dt`. If `f(·, ρ₁)` has derivative `f_t` on `[0, T]` (continuous there) and each
`F(·, ρ)` is continuous, then
`Π¹(ρ₁, ρ₂') − Π¹(ρ₁, ρ₂) = −∫₀ᵀ v [f − (T − t) f_t] G(t) dt`. -/
theorem rk_ibp {T v : ℝ} (hT : 0 ≤ T) {f F : ℝ → ℝ → ℝ} {C : ℝ → ℝ} {ft : ℝ → ℝ} {ρ₁ : ℝ}
    (hF : ∀ ρ, Continuous fun t => F t ρ)
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun t => f t ρ₁) (ft t) t)
    (hft : ContinuousOn ft (Set.Icc 0 T)) (ρ₂ ρ₂' : ℝ) :
    rkPayoff T v f F C ρ₁ ρ₂' - rkPayoff T v f F C ρ₁ ρ₂ =
      -∫ t in (0 : ℝ)..T, v * (f t ρ₁ - (T - t) * ft t) *
        ∫ s in (0 : ℝ)..t, (F s ρ₂' - F s ρ₂) := by
  have hI : Set.uIcc 0 T = Set.Icc 0 T := Set.uIcc_of_le hT
  have hfc : ContinuousOn (fun t => f t ρ₁) (Set.Icc 0 T) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hΔ : Continuous fun t => F t ρ₂' - F t ρ₂ := (hF ρ₂').sub (hF ρ₂)
  have hu : ∀ t ∈ Set.uIcc 0 T, HasDerivAt (fun t => v * (T - t) * f t ρ₁)
      (v * (-f t ρ₁ + (T - t) * ft t)) t := by
    intro t ht
    rw [hI] at ht
    have := (((hasDerivAt_id' t).const_sub T).const_mul v).mul (hf t ht)
    exact this.congr_deriv (by ring)
  have hG : ∀ t ∈ Set.uIcc 0 T, HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, (F s ρ₂' - F s ρ₂))
      (F t ρ₂' - F t ρ₂) t := fun t _ => (hΔ.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hu' : IntervalIntegrable (fun t => v * (-f t ρ₁ + (T - t) * ft t))
      MeasureTheory.volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [hI]
    exact continuousOn_const.mul ((hfc.neg).add ((continuousOn_const.sub continuousOn_id).mul hft))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hG hu'
    (hΔ.intervalIntegrable 0 T)
  simp only [sub_self, mul_zero, zero_mul, intervalIntegral.integral_same, sub_zero,
    zero_sub] at hibp
  have hA : ∀ ρ, IntervalIntegrable (fun t => v * (T - t) * f t ρ₁ * (1 - F t ρ))
      MeasureTheory.volume 0 T := by
    intro ρ
    apply ContinuousOn.intervalIntegrable
    rw [hI]
    exact ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).mul hfc).mul
      (continuousOn_const.sub (hF ρ).continuousOn)
  unfold rkPayoff
  rw [sub_sub_sub_cancel_right, ← intervalIntegral.integral_sub (hA ρ₂') (hA ρ₂)]
  have hcongr : (∫ t in (0 : ℝ)..T, (v * (T - t) * f t ρ₁ * (1 - F t ρ₂') -
      v * (T - t) * f t ρ₁ * (1 - F t ρ₂))) =
      -∫ t in (0 : ℝ)..T, v * (T - t) * f t ρ₁ * (F t ρ₂' - F t ρ₂) := by
    rw [← intervalIntegral.integral_neg]
    congr 1
    funext t
    ring
  rw [hcongr, hibp, neg_neg, ← intervalIntegral.integral_neg]
  congr 1
  funext t
  ring

/-- `G(τ) = ∫₀^τ [F(t,ρ₂') − F(t,ρ₂)] dt ≥ 0` for `ρ₂ ≤ ρ₂'` when `d/dρ ∫₀^τ F(t,ρ) dt ≥ 0`. -/
theorem rk_G_nonneg {F : ℝ → ℝ → ℝ} {D : ℝ → ℝ → ℝ} (hF : ∀ ρ, Continuous fun t => F t ρ)
    {τ : ℝ} (hRS : ∀ ρ, HasDerivAt (fun ρ => ∫ t in (0 : ℝ)..τ, F t ρ) (D τ ρ) ρ)
    (hD : ∀ ρ, 0 ≤ D τ ρ) {ρ₂ ρ₂' : ℝ} (h : ρ₂ ≤ ρ₂') :
    0 ≤ ∫ s in (0 : ℝ)..τ, (F s ρ₂' - F s ρ₂) := by
  have hmono : Monotone fun ρ => ∫ t in (0 : ℝ)..τ, F t ρ :=
    monotone_of_deriv_nonneg (fun ρ => (hRS ρ).differentiableAt)
      (fun ρ => by rw [(hRS ρ).deriv]; exact hD ρ)
  rw [intervalIntegral.integral_sub ((hF ρ₂').intervalIntegrable 0 τ)
    ((hF ρ₂).intervalIntegrable 0 τ)]
  exact sub_nonneg.2 (hmono h)

/-- **Exercise 10.6 (i)** (Tirole, p. 397; Answer p. 417). Two firms; `F(t, ρ)` continuous in
`t`, `ρ` a parameter of increasing risk: `d/dρ ∫₀^τ F(t, ρ) dt ≥ 0` for all `τ ∈ [0, T]` (mean
preservation is not needed). If firm 1's density `f(·, ρ₁)` is differentiable on `[0, T]` with
continuous derivative `f_t` and `f − (T − t) f_t ≥ 0`, and `v ≥ 0`, then an increase in `ρ₂`
hurts firm 1: `ρ₂ ≤ ρ₂' ⇒ Π¹(ρ₁, ρ₂') ≤ Π¹(ρ₁, ρ₂)`. -/
theorem exercise_10_6_i {T v : ℝ} (hT : 0 ≤ T) (hv : 0 ≤ v) {f F : ℝ → ℝ → ℝ} {C : ℝ → ℝ}
    {D : ℝ → ℝ → ℝ} {ft : ℝ → ℝ} {ρ₁ : ℝ} (hF : ∀ ρ, Continuous fun t => F t ρ)
    (hRS : ∀ τ ∈ Set.Icc 0 T, ∀ ρ, HasDerivAt (fun ρ => ∫ t in (0 : ℝ)..τ, F t ρ) (D τ ρ) ρ)
    (hD : ∀ τ ∈ Set.Icc 0 T, ∀ ρ, 0 ≤ D τ ρ)
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun t => f t ρ₁) (ft t) t)
    (hft : ContinuousOn ft (Set.Icc 0 T))
    (hcond : ∀ t ∈ Set.Icc 0 T, 0 ≤ f t ρ₁ - (T - t) * ft t) {ρ₂ ρ₂' : ℝ} (h : ρ₂ ≤ ρ₂') :
    rkPayoff T v f F C ρ₁ ρ₂' ≤ rkPayoff T v f F C ρ₁ ρ₂ := by
  have := rk_ibp (v := v) (C := C) hT hF hf hft ρ₂ ρ₂'
  have hint : 0 ≤ ∫ t in (0 : ℝ)..T, v * (f t ρ₁ - (T - t) * ft t) *
      ∫ s in (0 : ℝ)..t, (F s ρ₂' - F s ρ₂) := by
    refine intervalIntegral.integral_nonneg hT fun t ht => ?_
    exact mul_nonneg (mul_nonneg hv (hcond t ht))
      (rk_G_nonneg hF (hRS t ht) (hD t ht) h)
  linarith

/-- **Exercise 10.6 (i)**, strict version (needed in (ii)). If moreover `v > 0`,
`f − (T − t)f_t > 0` on `(0, T)` and the rival's increase in risk is strict somewhere
(`∫₀^τ F(t, ρ₂) < ∫₀^τ F(t, ρ₂')` for some `τ ∈ (0, T)`), firm 1 is strictly hurt. -/
theorem exercise_10_6_i_strict {T v : ℝ} (hT : 0 < T) (hv : 0 < v) {f F : ℝ → ℝ → ℝ}
    {C : ℝ → ℝ} {D : ℝ → ℝ → ℝ} {ft : ℝ → ℝ} {ρ₁ : ℝ} (hF : ∀ ρ, Continuous fun t => F t ρ)
    (hRS : ∀ τ ∈ Set.Icc 0 T, ∀ ρ, HasDerivAt (fun ρ => ∫ t in (0 : ℝ)..τ, F t ρ) (D τ ρ) ρ)
    (hD : ∀ τ ∈ Set.Icc 0 T, ∀ ρ, 0 ≤ D τ ρ)
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun t => f t ρ₁) (ft t) t)
    (hft : ContinuousOn ft (Set.Icc 0 T))
    (hcond : ∀ t ∈ Set.Icc 0 T, 0 ≤ f t ρ₁ - (T - t) * ft t)
    (hcond' : ∀ t ∈ Set.Ioo 0 T, 0 < f t ρ₁ - (T - t) * ft t) {ρ₂ ρ₂' : ℝ} (h : ρ₂ ≤ ρ₂')
    (hstrict : ∃ τ ∈ Set.Ioo 0 T, ∫ t in (0 : ℝ)..τ, F t ρ₂ < ∫ t in (0 : ℝ)..τ, F t ρ₂') :
    rkPayoff T v f F C ρ₁ ρ₂' < rkPayoff T v f F C ρ₁ ρ₂ := by
  have := rk_ibp (v := v) (C := C) hT.le hF hf hft ρ₂ ρ₂'
  have hfc : ContinuousOn (fun t => f t ρ₁) (Set.Icc 0 T) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hΔ : Continuous fun t => F t ρ₂' - F t ρ₂ := (hF ρ₂').sub (hF ρ₂)
  have hGc : Continuous fun t => ∫ s in (0 : ℝ)..t, (F s ρ₂' - F s ρ₂) :=
    continuous_iff_continuousAt.2 fun t =>
      (hΔ.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt
  obtain ⟨τ, hτ, hlt⟩ := hstrict
  have hint : 0 < ∫ t in (0 : ℝ)..T, v * (f t ρ₁ - (T - t) * ft t) *
      ∫ s in (0 : ℝ)..t, (F s ρ₂' - F s ρ₂) := by
    refine intervalIntegral.integral_pos hT ?_ (fun t ht => ?_) ⟨τ, Set.Ioo_subset_Icc_self hτ, ?_⟩
    · exact (continuousOn_const.mul (hfc.sub ((continuousOn_const.sub continuousOn_id).mul
        hft))).mul hGc.continuousOn
    · have ht' : t ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self ht
      exact mul_nonneg (mul_nonneg hv.le (hcond t ht'))
        (rk_G_nonneg hF (hRS t ht') (hD t ht') h)
    · have hG : 0 < ∫ s in (0 : ℝ)..τ, (F s ρ₂' - F s ρ₂) := by
        rw [intervalIntegral.integral_sub ((hF ρ₂').intervalIntegrable 0 τ)
          ((hF ρ₂).intervalIntegrable 0 τ)]
        linarith
      exact mul_pos (mul_pos hv (hcond' τ hτ)) hG
  linarith

/-- The smooth increasing-risk family used for the instances: `T = 3`,
`F(t, ρ) = t/3 + ρ g(t)` with `g(t) = t(3 − t)(3/2 − t)`, density `f(t, ρ) = 1/3 + ρ g'(t)`.
For `ρ ∈ [−2/27, 4/27]` these are distributions on `[0, 3]` (`f ≥ 0`, `F(0) = 0`, `F(3) = 1`). -/
noncomputable def rkSmoothF (t ρ : ℝ) : ℝ := t / 3 + ρ * (9 / 2 * t - 9 / 2 * t ^ 2 + t ^ 3)

/-- Density of `rkSmoothF`. -/
noncomputable def rkSmoothf (t ρ : ℝ) : ℝ := 1 / 3 + ρ * (9 / 2 - 9 * t + 3 * t ^ 2)

theorem rk_smooth_intF (τ ρ : ℝ) :
    ∫ t in (0 : ℝ)..τ, rkSmoothF t ρ = τ ^ 2 / 6 + ρ * (τ ^ 2 * (3 - τ) ^ 2 / 4) := by
  unfold rkSmoothF
  rw [intervalIntegral.integral_congr (g := fun t => 0 + (1 / 3 + ρ * (9 / 2)) * t +
    (ρ * (-9 / 2)) * t ^ 2 + ρ * t ^ 3 + 0 * t ^ 4 + 0 * t ^ 5 + 0 * t ^ 6) (fun t _ => by
      simp only
      ring), rk_poly_integral]
  ring

/-- **Exercise 10.6**, instance of the assumptions (Tirole, p. 397). The family `rkSmoothF`
has `F(3, ρ) = 1`, is mean-preserving (`d/dρ ∫₀³ F = 0`) with increasing risk
(`d/dρ ∫₀^τ F = τ²(3 − τ)²/4 ≥ 0`, strictly inside `(0, 3)`), its density is `≥ 0` for
`ρ ∈ [−2/27, 4/27]`, and at `ρ₁ = 0` (uniform on `[0, 3]`, `f − (T − t)f_t = 1/3`) firm 1's
payoff is strictly decreasing in `ρ₂` by `exercise_10_6_i_strict`. -/
theorem exercise_10_6_i_instance (v : ℝ) (hv : 0 < v) (C : ℝ → ℝ) :
    (∀ ρ, rkSmoothF 3 ρ = 1) ∧
      (∀ τ ρ, HasDerivAt (fun ρ => ∫ t in (0 : ℝ)..τ, rkSmoothF t ρ)
        (τ ^ 2 * (3 - τ) ^ 2 / 4) ρ) ∧
      (∀ ρ, -2 / 27 ≤ ρ → ρ ≤ 4 / 27 → ∀ t ∈ Set.Icc (0 : ℝ) 3, 0 ≤ rkSmoothf t ρ) ∧
      StrictAnti fun ρ₂ => rkPayoff 3 v rkSmoothf rkSmoothF C 0 ρ₂ := by
  have hderiv : ∀ τ ρ, HasDerivAt (fun ρ => ∫ t in (0 : ℝ)..τ, rkSmoothF t ρ)
      (τ ^ 2 * (3 - τ) ^ 2 / 4) ρ := by
    intro τ ρ
    simp_rw [rk_smooth_intF]
    simpa using ((hasDerivAt_id' ρ).mul_const (τ ^ 2 * (3 - τ) ^ 2 / 4)).const_add (τ ^ 2 / 6)
  refine ⟨fun ρ => by unfold rkSmoothF; ring, hderiv, fun ρ h1 h2 t ht => ?_, ?_⟩
  · unfold rkSmoothf
    have hg1 : -9 / 4 ≤ 9 / 2 - 9 * t + 3 * t ^ 2 := by nlinarith [sq_nonneg (t - 3 / 2)]
    have hg2 : 9 / 2 - 9 * t + 3 * t ^ 2 ≤ 9 / 2 := by nlinarith [ht.1, ht.2]
    nlinarith
  · intro ρ₂ ρ₂' hlt
    have hF : ∀ ρ, Continuous fun t => rkSmoothF t ρ := fun ρ => by unfold rkSmoothF; fun_prop
    refine exercise_10_6_i_strict (D := fun τ _ => τ ^ 2 * (3 - τ) ^ 2 / 4) (ft := fun _ => 0)
      (by norm_num) hv hF (fun τ _ ρ => hderiv τ ρ) (fun τ _ _ => by positivity)
      (fun t _ => ?_) continuousOn_const (fun t _ => ?_) (fun t _ => ?_) hlt.le
      ⟨3 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    · unfold rkSmoothf
      simpa using hasDerivAt_const t (1 / 3 : ℝ)
    · unfold rkSmoothf; norm_num
    · unfold rkSmoothf; norm_num
    · rw [rk_smooth_intF, rk_smooth_intF]
      nlinarith

/-! #### The uniform remark of Exercise 10.6 (i) -/

/-- The uniform density on `(a, b]`. -/
noncomputable def rkUDens (a b t : ℝ) : ℝ := if a < t ∧ t ≤ b then 1 / (b - a) else 0

/-- Counterexample family: `F(t, ρ) = (1 − ρ) U(t) + ρ W(t)` with `U` uniform on `[1, 3]` and
`W = (1/5) U[0, 1] + (4/5) U[7/4, 3]` (a mean-preserving spread of `U`). -/
noncomputable def rkCeF (t ρ : ℝ) : ℝ :=
  (1 - ρ) * rkUCdf 1 3 t + ρ * (1 / 5 * rkUCdf 0 1 t + 4 / 5 * rkUCdf (7 / 4) 3 t)

/-- Densities of `rkCeF`. -/
noncomputable def rkCef (t ρ : ℝ) : ℝ :=
  (1 - ρ) * rkUDens 1 3 t + ρ * (1 / 5 * rkUDens 0 1 t + 4 / 5 * rkUDens (7 / 4) 3 t)

/-- `G(τ) = d/dρ ∫₀^τ F(t, ρ) dt` for the counterexample family. -/
noncomputable def rkCeG (τ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..τ, ((1 / 5 * rkUCdf 0 1 t + 4 / 5 * rkUCdf (7 / 4) 3 t) - rkUCdf 1 3 t)

theorem rk_udens_in {a b t : ℝ} (h1 : a < t) (h2 : t ≤ b) : rkUDens a b t = 1 / (b - a) := by
  simp [rkUDens, h1, h2]

theorem rk_udens_out {a b t : ℝ} (h : t ≤ a ∨ b < t) : rkUDens a b t = 0 := by
  rcases h with h | h
  · simp [rkUDens, not_lt.2 h]
  · simp [rkUDens, not_le.2 h]

theorem rk_cef_zero (t : ℝ) : rkCef t 0 = rkUDens 1 3 t := by
  unfold rkCef; ring

theorem rk_ucdf_mono {a b : ℝ} (hab : a < b) : Monotone (rkUCdf a b) := by
  intro s t hst
  unfold rkUCdf
  exact max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith)
    (by linarith)))

/-- A piecewise integrand agreeing on `Ι a b` with a continuous `k`. -/
theorem rk_piece {g k : ℝ → ℝ} {a b : ℝ} (hk : Continuous k) (h : Set.EqOn k g (Set.uIoc a b)) :
    IntervalIntegrable g MeasureTheory.volume a b ∧ ∫ t in a..b, g t = ∫ t in a..b, k t :=
  ⟨IntervalIntegrable.congr h (hk.intervalIntegrable a b),
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun _ ht => (h ht).symm)⟩

theorem rk_ceG_nonneg {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 4) : 0 ≤ rkCeG τ ∧ rkCeG 4 = 0 := by
  have hc : Continuous fun t : ℝ => (1 / 5 * rkUCdf 0 1 t + 4 / 5 * rkUCdf (7 / 4) 3 t) -
      rkUCdf 1 3 t := by
    have := rk_ucdf_cont 0 1; have := rk_ucdf_cont (7 / 4) 3; have := rk_ucdf_cont 1 3
    fun_prop
  have hi := fun a b => hc.intervalIntegrable (μ := MeasureTheory.volume) a b
  -- the four pieces, with a variable upper limit
  have P0 : ∀ u, 0 ≤ u → u ≤ 1 → ∫ t in (0 : ℝ)..u, ((1 / 5 * rkUCdf 0 1 t +
      4 / 5 * rkUCdf (7 / 4) 3 t) - rkUCdf 1 3 t) = u ^ 2 / 10 := by
    intro u hu0 hu1
    rw [intervalIntegral.integral_congr (g := fun t => 0 + 1 / 5 * t + 0 * t ^ 2 + 0 * t ^ 3 +
      0 * t ^ 4 + 0 * t ^ 5 + 0 * t ^ 6) (fun t ht => by
        rw [Set.uIcc_of_le hu0] at ht
        simp only
        rw [rk_ucdf_mid (by norm_num) ht.1 (by linarith [ht.2]), rk_ucdf_lo (by norm_num)
          (by linarith [ht.2]), rk_ucdf_lo (by norm_num) (by linarith [ht.2])]
        ring), rk_poly_integral]
    ring
  have P1 : ∀ u, 1 ≤ u → u ≤ 7 / 4 → ∫ t in (1 : ℝ)..u, ((1 / 5 * rkUCdf 0 1 t +
      4 / 5 * rkUCdf (7 / 4) 3 t) - rkUCdf 1 3 t) = 7 / 10 * (u - 1) - (u ^ 2 - 1) / 4 := by
    intro u hu0 hu1
    rw [intervalIntegral.integral_congr (g := fun t => 7 / 10 + (-1 / 2) * t + 0 * t ^ 2 +
      0 * t ^ 3 + 0 * t ^ 4 + 0 * t ^ 5 + 0 * t ^ 6) (fun t ht => by
        rw [Set.uIcc_of_le hu0] at ht
        simp only
        rw [rk_ucdf_hi (by norm_num) ht.1, rk_ucdf_lo (by norm_num) (by linarith [ht.2]),
          rk_ucdf_mid (by norm_num) ht.1 (by linarith [ht.2])]
        ring), rk_poly_integral]
    ring
  have P2 : ∀ u, 7 / 4 ≤ u → u ≤ 3 → ∫ t in (7 / 4 : ℝ)..u, ((1 / 5 * rkUCdf 0 1 t +
      4 / 5 * rkUCdf (7 / 4) 3 t) - rkUCdf 1 3 t) =
        -21 / 50 * (u - 7 / 4) + 7 / 100 * (u ^ 2 - 49 / 16) := by
    intro u hu0 hu1
    rw [intervalIntegral.integral_congr (g := fun t => -21 / 50 + 7 / 50 * t + 0 * t ^ 2 +
      0 * t ^ 3 + 0 * t ^ 4 + 0 * t ^ 5 + 0 * t ^ 6) (fun t ht => by
        rw [Set.uIcc_of_le hu0] at ht
        simp only
        rw [rk_ucdf_hi (by norm_num) (by linarith [ht.1]),
          rk_ucdf_mid (by norm_num) ht.1 (by linarith [ht.2]),
          rk_ucdf_mid (by norm_num) (by linarith [ht.1]) (by linarith [ht.2])]
        ring), rk_poly_integral]
    ring
  have P3 : ∀ u, 3 ≤ u → ∫ t in (3 : ℝ)..u, ((1 / 5 * rkUCdf 0 1 t +
      4 / 5 * rkUCdf (7 / 4) 3 t) - rkUCdf 1 3 t) = 0 := by
    intro u hu0
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun t ht => by
        rw [Set.uIcc_of_le hu0] at ht
        simp only
        rw [rk_ucdf_hi (by norm_num) (by linarith [ht.1]),
          rk_ucdf_hi (by norm_num) (by linarith [ht.1]), rk_ucdf_hi (by norm_num) ht.1]
        ring), intervalIntegral.integral_zero]
  have G4 : rkCeG 4 = 0 := by
    unfold rkCeG
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 4),
      ← intervalIntegral.integral_add_adjacent_intervals (hi 1 (7 / 4)) (hi (7 / 4) 4),
      ← intervalIntegral.integral_add_adjacent_intervals (hi (7 / 4) 3) (hi 3 4),
      P0 1 (by norm_num) le_rfl, P1 (7 / 4) (by norm_num) le_rfl, P2 3 (by norm_num) le_rfl,
      P3 4 (by norm_num)]
    norm_num
  refine ⟨?_, G4⟩
  obtain ⟨h0, h4⟩ := hτ
  unfold rkCeG
  rcases le_total τ 1 with h1 | h1
  · rw [P0 τ h0 h1]; positivity
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 τ),
    P0 1 (by norm_num) le_rfl]
  rcases le_total τ (7 / 4) with h2 | h2
  · rw [P1 τ h1 h2]; nlinarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 1 (7 / 4)) (hi (7 / 4) τ),
    P1 (7 / 4) (by norm_num) le_rfl]
  rcases le_total τ 3 with h3 | h3
  · rw [P2 τ h2 h3]; nlinarith [sq_nonneg (τ - 3)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (7 / 4) 3) (hi 3 τ),
    P2 3 (by norm_num) le_rfl, P3 τ h3]
  norm_num

/-- Firm 1's payoff at `ρ₁ = 0` (uniform on `[1, 3]`) against the counterexample family:
`Π¹(0, ρ₂) = v(7/6 + (19/240)ρ₂) − C(0)`. -/
theorem rk_ce_payoff (v : ℝ) (C : ℝ → ℝ) (ρ : ℝ) :
    rkPayoff 4 v rkCef rkCeF C 0 ρ = v * (7 / 6 + 19 / 240 * ρ) - C 0 := by
  unfold rkPayoff
  congr 1
  set g := fun t : ℝ => v * (4 - t) * rkCef t 0 * (1 - rkCeF t ρ) with hg
  have Q0 := rk_piece (g := g) (a := 0) (b := 1) (continuous_const (y := (0 : ℝ)))
    (fun t ht => by
      rw [Set.uIoc_of_le (by norm_num)] at ht
      simp only [hg]
      rw [rk_cef_zero, rk_udens_out (Or.inl ht.2)]
      ring)
  have Q1 := rk_piece (g := g) (a := 1) (b := 7 / 4)
    (k := fun t => v * ((3 + (-7 / 4) * t + 1 / 4 * t ^ 2) * (1 - ρ) +
      (8 / 5 + (-2 / 5) * t) * ρ)) (by fun_prop)
    (fun t ht => by
      rw [Set.uIoc_of_le (by norm_num)] at ht
      simp only [hg]
      rw [rk_cef_zero, rk_udens_in ht.1 (by linarith [ht.2])]
      unfold rkCeF
      rw [rk_ucdf_mid (by norm_num) ht.1.le (by linarith [ht.2]),
        rk_ucdf_hi (by norm_num) ht.1.le, rk_ucdf_lo (by norm_num) ht.2]
      ring)
  have Q2 := rk_piece (g := g) (a := 7 / 4) (b := 3)
    (k := fun t => v * ((3 + (-7 / 4) * t + 1 / 4 * t ^ 2) * (1 - ρ) +
      (96 / 25 + (-56 / 25) * t + 8 / 25 * t ^ 2) * ρ)) (by fun_prop)
    (fun t ht => by
      rw [Set.uIoc_of_le (by norm_num)] at ht
      simp only [hg]
      rw [rk_cef_zero, rk_udens_in (by linarith [ht.1]) ht.2]
      unfold rkCeF
      rw [rk_ucdf_mid (by norm_num) (by linarith [ht.1]) ht.2,
        rk_ucdf_hi (by norm_num) (by linarith [ht.1]), rk_ucdf_mid (by norm_num) ht.1.le ht.2]
      ring)
  have Q3 := rk_piece (g := g) (a := 3) (b := 4) (continuous_const (y := (0 : ℝ)))
    (fun t ht => by
      rw [Set.uIoc_of_le (by norm_num)] at ht
      simp only [hg]
      rw [rk_cef_zero, rk_udens_out (Or.inr ht.1)]
      ring)
  rw [← intervalIntegral.integral_add_adjacent_intervals Q0.1 (Q1.1.trans (Q2.1.trans Q3.1)),
    ← intervalIntegral.integral_add_adjacent_intervals Q1.1 (Q2.1.trans Q3.1),
    ← intervalIntegral.integral_add_adjacent_intervals Q2.1 Q3.1, Q0.2, Q1.2, Q2.2, Q3.2,
    intervalIntegral.integral_zero, intervalIntegral.integral_zero]
  rw [intervalIntegral.integral_congr (g := fun t => (v * (3 * (1 - ρ) + 8 / 5 * ρ)) +
    (v * (-7 / 4 * (1 - ρ) + (-2 / 5) * ρ)) * t + (v * (1 / 4 * (1 - ρ))) * t ^ 2 + 0 * t ^ 3 +
    0 * t ^ 4 + 0 * t ^ 5 + 0 * t ^ 6) (fun t _ => by simp only; ring), rk_poly_integral,
    intervalIntegral.integral_congr (g := fun t => (v * (3 * (1 - ρ) + 96 / 25 * ρ)) +
    (v * (-7 / 4 * (1 - ρ) + (-56 / 25) * ρ)) * t + (v * (1 / 4 * (1 - ρ) + 8 / 25 * ρ)) * t ^ 2 +
    0 * t ^ 3 + 0 * t ^ 4 + 0 * t ^ 5 + 0 * t ^ 6) (fun t _ => by simp only; ring),
    rk_poly_integral]
  ring

/-- **Correction to Exercise 10.6 (i)** (Tirole, p. 397), "(as is the case for the uniform
distribution)". The family `rkCeF` satisfies all the assumptions of the exercise (`F(0, ρ) = 0`,
`F(4, ρ) = 1`, monotone in `t` for `ρ ∈ [0, 1]`, `d/dρ ∫₀^τ F = G(τ) ≥ 0` on `[0, 4]`,
`G(4) = 0`); firm 1's technology `ρ₁ = 0` is uniform on `[1, 3]`, whose density satisfies
`f − (T − t)f_t ≥ 0` wherever it is differentiable (every `t ∈ (0, 4)` except `1, 3`). Yet an
increase in `ρ₂` strictly HELPS firm 1. The upward jump of the uniform density at its lower
endpoint `1 > 0` breaks the integration by parts. -/
theorem exercise_10_6_i_uniform_fails {v : ℝ} (hv : 0 < v) (C : ℝ → ℝ) :
    (∀ ρ, rkCeF 0 ρ = 0) ∧ (∀ ρ, rkCeF 4 ρ = 1) ∧
      (∀ ρ ∈ Set.Icc (0 : ℝ) 1, Monotone fun t => rkCeF t ρ) ∧
      (∀ τ ρ, HasDerivAt (fun ρ => ∫ t in (0 : ℝ)..τ, rkCeF t ρ) (rkCeG τ) ρ) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 4, 0 ≤ rkCeG τ) ∧ rkCeG 4 = 0 ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 4, t ≠ 1 → t ≠ 3 →
        HasDerivAt (fun t => rkCef t 0) 0 t ∧ 0 ≤ rkCef t 0 - (4 - t) * 0) ∧
      StrictMono fun ρ₂ => rkPayoff 4 v rkCef rkCeF C 0 ρ₂ := by
  have hc := rk_ucdf_cont 0 1; have hc' := rk_ucdf_cont (7 / 4) 3
  have hc'' := rk_ucdf_cont 1 3
  refine ⟨fun ρ => ?_, fun ρ => ?_, fun ρ hρ => ?_, fun τ ρ => ?_,
    fun τ hτ => (rk_ceG_nonneg hτ).1, (rk_ceG_nonneg ⟨by norm_num, le_rfl⟩).2,
    fun t ht h1 h3 => ?_, fun a b hab => ?_⟩
  · unfold rkCeF
    rw [rk_ucdf_lo (by norm_num) (by norm_num), rk_ucdf_lo (by norm_num) (by norm_num),
      rk_ucdf_lo (by norm_num) (by norm_num)]
    ring
  · unfold rkCeF
    rw [rk_ucdf_hi (by norm_num) (by norm_num), rk_ucdf_hi (by norm_num) (by norm_num),
      rk_ucdf_hi (by norm_num) (by norm_num)]
    ring
  · have m1 := rk_ucdf_mono (show (0 : ℝ) < 1 by norm_num)
    have m2 := rk_ucdf_mono (show (7 / 4 : ℝ) < 3 by norm_num)
    have m3 := rk_ucdf_mono (show (1 : ℝ) < 3 by norm_num)
    intro s t hst
    unfold rkCeF
    have := m1 hst; have := m2 hst; have := m3 hst
    nlinarith [hρ.1, hρ.2]
  · have hlin : (fun ρ => ∫ t in (0 : ℝ)..τ, rkCeF t ρ) =
        fun ρ => (∫ t in (0 : ℝ)..τ, rkUCdf 1 3 t) + ρ * rkCeG τ := by
      funext ρ
      unfold rkCeG rkCeF
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hc''.intervalIntegrable 0 τ)
          ((by fun_prop : Continuous fun t => ρ * ((1 / 5 * rkUCdf 0 1 t +
            4 / 5 * rkUCdf (7 / 4) 3 t) - rkUCdf 1 3 t)).intervalIntegrable 0 τ)]
      congr 1
      funext t
      ring
    rw [hlin]
    simpa using ((hasDerivAt_id' ρ).mul_const (rkCeG τ)).const_add
      (∫ t in (0 : ℝ)..τ, rkUCdf 1 3 t)
  · -- away from `1` and `3` the density `f(·, 0)` is locally constant
    have hloc : ∃ c, ∀ᶠ s in nhds t, rkCef s 0 = c := by
      rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
      · refine ⟨0, ?_⟩
        filter_upwards [Iio_mem_nhds hlt1] with s hs
        rw [rk_cef_zero, rk_udens_out (Or.inl (Set.mem_Iio.1 hs).le)]
      rcases lt_or_gt_of_ne h3 with hlt3 | hgt3
      · refine ⟨1 / 2, ?_⟩
        filter_upwards [Ioo_mem_nhds hgt1 hlt3] with s hs
        rw [rk_cef_zero, rk_udens_in hs.1 hs.2.le]
        norm_num
      · refine ⟨0, ?_⟩
        filter_upwards [Ioi_mem_nhds hgt3] with s hs
        rw [rk_cef_zero, rk_udens_out (Or.inr (Set.mem_Ioi.1 hs))]
    obtain ⟨c, hcst⟩ := hloc
    refine ⟨(hasDerivAt_const t c).congr_of_eventuallyEq hcst, ?_⟩
    rw [mul_zero, sub_zero, rk_cef_zero]
    unfold rkUDens
    split_ifs <;> norm_num
  · simp only [rk_ce_payoff]
    nlinarith

/-- **Exercise 10.6 (ii)** (Tirole, p. 397; Answer p. 417), first part. At a symmetric
equilibrium `{ρ*, ρ*}` (so `ρ*` is a local maximum of `Π¹(·, ρ*)`), with `Π¹` differentiable at
`(ρ*, ρ*)` with derivative `L` and `∂Π¹/∂ρ₂ = L(0, 1) < 0` (strict version of (i)), the
diagonal derivative is `d/dρ Π¹(ρ, ρ) = ∂Π¹/∂ρ₂ < 0`, so both firms are strictly better off
if they reduce `ρ` slightly: `Π¹(ρ, ρ) > Π¹(ρ*, ρ*)` for all `ρ < ρ*` close enough. -/
theorem exercise_10_6_ii_local {P : ℝ → ℝ → ℝ} {ρ : ℝ} {L : ℝ × ℝ →L[ℝ] ℝ}
    (hP : HasFDerivAt (fun q : ℝ × ℝ => P q.1 q.2) L (ρ, ρ))
    (hNash : IsLocalMax (fun x => P x ρ) ρ) (h2 : L (0, 1) < 0) :
    HasDerivAt (fun x => P x x) (L (0, 1)) ρ ∧
      ∀ᶠ x in nhdsWithin ρ (Set.Iio ρ), P ρ ρ < P x x := by
  have h1 : HasDerivAt (fun x => P x ρ) (L (1, 0)) ρ := by
    have := hP.comp_hasDerivAt (f := fun x : ℝ => (x, ρ)) ρ
      ((hasDerivAt_id' ρ).prodMk (hasDerivAt_const ρ ρ))
    simpa [Function.comp_def] using this
  have hd : HasDerivAt (fun x => P x x) (L (1, 1)) ρ := by
    have := hP.comp_hasDerivAt (f := fun x : ℝ => (x, x)) ρ
      ((hasDerivAt_id' ρ).prodMk (hasDerivAt_id' ρ))
    simpa [Function.comp_def] using this
  have h10 : L (1, 0) = 0 := hNash.hasDerivAt_eq_zero h1
  have hsplit : L (1, 1) = L (1, 0) + L (0, 1) := by
    rw [← map_add]; simp
  rw [hsplit, h10, zero_add] at hd
  refine ⟨hd, ?_⟩
  have hs := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono ρ (fun x (hx : x ∈ Set.Iio ρ) => (ne_of_lt hx : x ≠ ρ)))
  filter_upwards [hs.eventually_lt_const h2, self_mem_nhdsWithin] with x hx hxlt
  rw [slope_def_field] at hx
  have hneg : x - ρ < 0 := by linarith [Set.mem_Iio.1 hxlt]
  have := (div_neg_iff.1 hx)
  rcases this with ⟨_, h⟩ | ⟨h, _⟩
  · linarith
  · linarith

/-- **Exercise 10.6 (ii)** (Tirole, p. 397; Answer p. 417), second part. On a set `S` of
technologies, let `{ρ*, ρ*}` be a symmetric Nash equilibrium and `{ρ̃, ρ̃}` the symmetric
joint-profit-maximising choice. If `Π¹(ρ̃, ·)` is STRICTLY decreasing on `S` (strict version
of (i)), then `ρ̃ ≤ ρ*`: the cooperative choice of risk is no larger than the competitive one
(the Answer's revealed-preference argument; no concavity is needed). -/
theorem exercise_10_6_ii {T v : ℝ} {f F : ℝ → ℝ → ℝ} {C : ℝ → ℝ} {S : Set ℝ} {ρs ρc : ℝ}
    (hs : ρs ∈ S) (hc : ρc ∈ S)
    (hNash : ∀ ρ ∈ S, rkPayoff T v f F C ρ ρs ≤ rkPayoff T v f F C ρs ρs)
    (hcoop : ∀ ρ ∈ S, rkPayoff T v f F C ρ ρ ≤ rkPayoff T v f F C ρc ρc)
    (hdec : StrictAntiOn (rkPayoff T v f F C ρc) S) : ρc ≤ ρs := by
  by_contra hlt
  have hlt' := not_le.1 hlt
  have h1 := hNash ρc hc
  have h2 := hcoop ρs hs
  have h3 := hdec hs hc hlt'
  linarith

/-- **Correction to the Answer to Exercise 10.6 (ii)** (p. 417): the strict decrease is needed.
With a family that does not depend on `ρ` (so `Π¹` is constant, weakly decreasing in `ρ₂` as in
(i)), `ρ* = 0` is a symmetric Nash equilibrium and `ρ̃ = 1` a symmetric joint maximiser, but
`ρ̃ > ρ*`. -/
theorem exercise_10_6_ii_weak_fails :
    let P := rkPayoff 1 1 (fun _ _ => 1) (fun t _ => t) (fun _ => 0)
    (∀ ρ, P ρ 0 ≤ P 0 0) ∧ (∀ ρ, P ρ ρ ≤ P 1 1) ∧ Antitone (P 1) ∧ (0 : ℝ) < 1 := by
  intro P
  have hc : ∀ a b c d, P a b = P c d := fun _ _ _ _ => rfl
  exact ⟨fun ρ => (hc ρ 0 0 0).le, fun ρ => (hc ρ ρ 1 1).le, fun a b _ => (hc 1 b 1 a).le,
    one_pos⟩

/-- Closed form of firm 1's payoff for the smooth family (`v = 1`, cost `κρ²`):
`Π¹(ρ₁, ρ₂) = 1 + (27/20)ρ₁ − (27/40)ρ₂ − (729/560)ρ₁ρ₂ − κρ₁²`. -/
theorem rk_smooth_payoff (κ ρ₁ ρ₂ : ℝ) :
    rkPayoff 3 1 rkSmoothf rkSmoothF (fun ρ => κ * ρ ^ 2) ρ₁ ρ₂ =
      1 + 27 / 20 * ρ₁ - 27 / 40 * ρ₂ - 729 / 560 * (ρ₁ * ρ₂) - κ * ρ₁ ^ 2 := by
  unfold rkPayoff rkSmoothf rkSmoothF
  rw [intervalIntegral.integral_congr (g := fun t =>
    (1 + ρ₁ * (27 / 2)) + (-2 / 3 + ρ₁ * (-36) + ρ₂ * (-9 / 2) + ρ₁ * ρ₂ * (-243 / 4)) * t +
    (1 / 9 + ρ₁ * (57 / 2) + ρ₂ * 6 + ρ₁ * ρ₂ * (405 / 2)) * t ^ 2 +
    (ρ₁ * (-9) + ρ₂ * (-5 / 2) + ρ₁ * ρ₂ * (-945 / 4)) * t ^ 3 +
    (ρ₁ * 1 + ρ₂ * (1 / 3) + ρ₁ * ρ₂ * 126) * t ^ 4 + (ρ₁ * ρ₂ * (-63 / 2)) * t ^ 5 +
    (ρ₁ * ρ₂ * 3) * t ^ 6) (fun t _ => by simp only; ring), rk_poly_integral]
  ring

/-- **Exercise 10.6 (ii)**, instance. The smooth family `rkSmoothF` on the technology set
`S = [−2/27, 4/27]`, `v = 1`, cost `C(ρ) = κρ²` with `κ = 6831/1120`: `ρ* = 1/10` is a
symmetric Nash equilibrium, `ρ̃ = 14/307` the symmetric joint maximiser, `Π¹(ρ̃, ·)` is
strictly decreasing, and `ρ̃ < ρ*`; both firms gain from a slight symmetric reduction from
`ρ*` (the hypotheses of `exercise_10_6_ii_local` hold with `∂Π¹/∂ρ₂ = −(27/40 + 729/5600)`). -/
theorem exercise_10_6_ii_instance :
    let P := rkPayoff 3 1 rkSmoothf rkSmoothF (fun ρ => 6831 / 1120 * ρ ^ 2)
    let S := Set.Icc (-2 / 27 : ℝ) (4 / 27)
    (1 / 10 : ℝ) ∈ S ∧ (14 / 307 : ℝ) ∈ S ∧ (∀ ρ ∈ S, P ρ (1 / 10) ≤ P (1 / 10) (1 / 10)) ∧
      (∀ ρ ∈ S, P ρ ρ ≤ P (14 / 307) (14 / 307)) ∧ StrictAntiOn (P (14 / 307)) S ∧
      (14 / 307 : ℝ) < 1 / 10 ∧
      ∀ᶠ x in nhdsWithin (1 / 10 : ℝ) (Set.Iio (1 / 10)), P (1 / 10) (1 / 10) < P x x := by
  intro P S
  have hP : ∀ a b, P a b = 1 + 27 / 20 * a - 27 / 40 * b - 729 / 560 * (a * b) -
      6831 / 1120 * a ^ 2 := fun a b => rk_smooth_payoff _ a b
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, fun ρ _ => ?_,
    fun ρ _ => ?_, fun a _ b _ hab => ?_, by norm_num, ?_⟩
  · rw [hP, hP]; nlinarith [sq_nonneg (ρ - 1 / 10)]
  · rw [hP, hP]; nlinarith [sq_nonneg (ρ - 14 / 307)]
  · rw [hP, hP]; nlinarith
  · -- the derivative of `(a, b) ↦ Π¹(a, b)` at `(1/10, 1/10)`
    have hfun : (fun q : ℝ × ℝ => P q.1 q.2) = fun q => 1 + 27 / 20 * q.1 - 27 / 40 * q.2 -
        729 / 560 * (q.1 * q.2) - 6831 / 1120 * (q.1 * q.1) := by
      funext q; rw [hP]; ring
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((1 / 10 : ℝ), (1 / 10 : ℝ))))
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := ((1 / 10 : ℝ), (1 / 10 : ℝ))))
    have e := ((((h1.const_mul (27 / 20)).const_add 1).sub (h2.const_mul (27 / 40))).sub
      ((h1.mul h2).const_mul (729 / 560))).sub ((h1.mul h1).const_mul (6831 / 1120))
    have e' : HasFDerivAt (fun q : ℝ × ℝ => P q.1 q.2) _ ((1 / 10 : ℝ), (1 / 10 : ℝ)) :=
      e.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by
        rw [hfun]
        simp only [Pi.sub_apply, Pi.mul_apply])
    have hloc : IsLocalMax (fun x => P x (1 / 10)) (1 / 10) :=
      Filter.Eventually.of_forall fun x => by
        simp only
        rw [hP, hP]; nlinarith [sq_nonneg (x - 1 / 10)]
    refine (exercise_10_6_ii_local e' hloc ?_).2
    simp
    norm_num

end TIO.ResearchDevelopment

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Strategic adoption of new technologies

Tirole, §10.5 (pp. 401-404): §10.5.1 Imitation-Deterring Innovation: Preemption and Diffusion,
§10.5.2 Quick Imitation and Delayed Joint Adoption, Figure 10.1, footnotes 31-37, Exercises 10.7
and 10.8 and their Answers (pp. 417-418).

* **§10.5.1 (continuous time).** The leader's payoff `L(t) = [V − C(t)]e^{−rt}` (`taLeader`),
  bridged to Ch 8's present values and to §10.1's nondrastic Bertrand innovator
  (`claim_10_5_model`: `V = (c̄ − c̲)D(c̄)/r`; imitation never pays by the Bertrand paradox of
  Ch 5). Existence and uniqueness of the preemption date `t^c` with `V = C(t^c)`
  (`claim_10_5_a`), the shape of Figure 10.1 (`figure_10_1`), vulnerability of any later date to
  preemption and rent equalisation only at `t^c` (`claim_10_5_b`), Posner's two postulates
  (`claim_10_5_c`), the proprietary date `t^m` with the first-order condition
  `r(V − C(t^m)) = |C'(t^m)|` as the unique global maximiser (`claim_10_5_d`), and
  `V > C(t^m)`, `t^m > t^c` (`claim_10_5_e`). Cost hypotheses `TaCost` (`C' < 0`, `C'` strictly
  increasing and continuous) with the instance `C(t) = C₀e^{−at}` (`ta_exp_cost`,
  `figure_10_1_instance`, with closed forms for `t^c` and `t^m`).
* **§10.5.2 (discrete time).** The adoption game with flow `Π` (`P`), leader bonus `a`, follower
  loss `b` (Tirole: `a = b = 1`), discount factor `1/(1 + r)` and payoffs as discounted sums
  (`taPay`); subgame perfection of stationary Markov profiles (`TaSymSPE`). Immediate reaction
  (`claim_10_5_f`), the Pareto-inferior preemptive equilibrium (`claim_10_5_g`), the
  Pareto-superior delayed-adoption equilibrium and the necessity of `C > 1` (`claim_10_5_h`),
  footnote 36 (commitment: adopting at date 0 is strictly dominant and the unique equilibrium),
  and the proprietary benchmark (`claim_10_5_i`).
* **Exercise 10.7.** Vertical quality bonuses in Ch 7's linear city (`taQProfit₁`, `taQProfit₂`,
  bridged to Ch 7's `lcgProfit`), unique Nash equilibria with 0, 1, 2 adopters on the whole
  region `Δs̄/3 < t`, industry profit `t + (Δs̄)²/(9t)` with one adopter (the Answer's
  `(Δs̄)²/3t` is a misprint, `answer_10_7_printed_false`), the exact follower incentive and a
  counterexample to its positivity under the printed assumption, the late-adoption equilibria
  under the precise conditions, and instantaneous proprietary adoption.
* **Exercise 10.8.** (i) the efficiency effect; (ii) the follower dates and the faster second
  (`exercise_10_8_ii`, strict only if `Π₁ᵈ > 0`); (v) an incumbent whose profit does not depend
  on its own adoption never adopts. (iv) Leader/follower payoffs up to `T₂ᶠ` (`ta8L₁`, `ta8F₁`,
  `ta8L₂`, `ta8F₂`) and the decomposition of the gap between the two firms' gains from leading
  (`exercise_10_8_iv_gap`): as printed (iv) is false, the entrant preempts when `Π₁ᵈ > 0` and
  the efficiency effect binds (`exercise_10_8_iv_entrant_first`, `exercise_10_8_iv_printed_false`);
  with `Π₁ᵈ = 0` and a strict efficiency effect the incumbent preempts at the entrant's
  indifference date (`exercise_10_8_iv`, `exercise_10_8_iv_instance`).

Departures (see the corrections file): `V = (c̄ − c̲)/r` normalises `D(c̄) = 1`; the existence of
`t^c` needs `C(T) < V` for some `T`; the continuous-time equilibrium (fn 35) is not formalised;
in §10.5.2 deviations are summarised by adoption dates (against a Markov rival with deterministic
play this is all a pure strategy determines); in Exercise 10.7 the Answer's sum is corrected,
`C < Δs̄(1 + r)/3r` is only a first-order condition for following, and the delayed-adoption
equilibrium needs `C` above the leader's one-period gain; Exercise 10.8 (iv) is corrected as
above (preemption dates as first indifference dates `Lᵢ = Fᵢ` on `[0, T₂ᶠ]`).
-/

namespace TIO.ResearchDevelopment

open TIO.EntryAccommodationExit

/-! ### §10.5.1 The leader's payoff (Figure 10.1, p. 402) -/

/-- The leader's payoff `L(t) = [V − C(t)]e^{−rt}` of Figure 10.1 (Tirole, p. 402): adoption at
`t` at cost `C(t)` of an innovation worth `V` (in date-`t` money) when the rival never imitates. -/
noncomputable def taLeader (r V : ℝ) (C : ℝ → ℝ) (t : ℝ) : ℝ := (V - C t) * Real.exp (-r * t)

/-- `φ(t) = −C'(t) − r(V − C(t))`, so that `L'(t) = φ(t)e^{−rt}` (Tirole, p. 403). -/
def taPhi (r V : ℝ) (C C' : ℝ → ℝ) (t : ℝ) : ℝ := -C' t - r * (V - C t)

/-- Tirole's adoption-cost hypotheses on the dates `t ≥ 0` (p. 402): `C` has derivative `C'`,
`C' < 0`, and `C'' > 0` in the form "`C'` strictly increasing" (with `C'` continuous). -/
structure TaCost (C C' : ℝ → ℝ) : Prop where
  hasDeriv : ∀ t, 0 ≤ t → HasDerivAt C (C' t) t
  neg : ∀ t, 0 ≤ t → C' t < 0
  mono : StrictMonoOn C' (Set.Ici 0)
  cont : ContinuousOn C' (Set.Ici 0)

theorem ta_cost_cont {C C' : ℝ → ℝ} (h : TaCost C C') : ContinuousOn C (Set.Ici 0) :=
  fun t ht => (h.hasDeriv t ht).continuousAt.continuousWithinAt

theorem ta_cost_anti {C C' : ℝ → ℝ} (h : TaCost C C') : StrictAntiOn C (Set.Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 0) (ta_cost_cont h)
  intro x hx
  rw [interior_Ici] at hx
  rw [(h.hasDeriv x (le_of_lt hx)).deriv]
  exact h.neg x (le_of_lt hx)

theorem ta_leader_hasDerivAt {r V : ℝ} {C : ℝ → ℝ} {c' t : ℝ} (h : HasDerivAt C c' t) :
    HasDerivAt (taLeader r V C) ((-c' - r * (V - C t)) * Real.exp (-r * t)) t := by
  have h1 : HasDerivAt (fun s => -r * s) (-r) t := by
    simpa using (hasDerivAt_id t).const_mul (-r)
  have h2 := ((hasDerivAt_const t V).sub h).mul h1.exp
  change HasDerivAt (fun s => (V - C s) * Real.exp (-r * s)) _ t
  convert h2 using 1
  simp only [Pi.sub_apply]
  ring

theorem ta_phi_anti {r V : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') (hr : 0 < r) :
    StrictAntiOn (taPhi r V C C') (Set.Ici 0) := by
  intro x hx y hy hxy
  have h1 := h.mono hx hy hxy
  have h2 := ta_cost_anti h hx hy hxy
  unfold taPhi
  nlinarith

theorem ta_phi_cont {r V : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') :
    ContinuousOn (taPhi r V C C') (Set.Ici 0) := by
  unfold taPhi
  exact h.cont.neg.sub (continuousOn_const.mul (continuousOn_const.sub (ta_cost_cont h)))

/-- A root `t^m ≥ 0` of `φ` is the strict global maximiser of `L` on the dates `t ≥ 0`: `L`
strictly increases on `[0, t^m]` and strictly decreases on `[t^m, ∞)`. -/
theorem ta_max_of_root {r V : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') (hr : 0 < r) {tm : ℝ}
    (htm : 0 ≤ tm) (hroot : taPhi r V C C' tm = 0) :
    ∀ t, 0 ≤ t → t ≠ tm → taLeader r V C t < taLeader r V C tm := by
  have hcont : ContinuousOn (taLeader r V C) (Set.Ici 0) := fun t ht =>
    (ta_leader_hasDerivAt (r := r) (V := V) (h.hasDeriv t ht)).continuousAt.continuousWithinAt
  have hup : StrictMonoOn (taLeader r V C) (Set.Icc 0 tm) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 tm) (hcont.mono Set.Icc_subset_Ici_self)
    intro x hx
    rw [interior_Icc] at hx
    rw [(ta_leader_hasDerivAt (r := r) (V := V) (h.hasDeriv x hx.1.le)).deriv]
    have : 0 < taPhi r V C C' x := by
      rw [← hroot]
      exact ta_phi_anti h hr (Set.mem_Ici.2 hx.1.le) (Set.mem_Ici.2 htm) hx.2
    exact mul_pos this (Real.exp_pos _)
  have hdown : StrictAntiOn (taLeader r V C) (Set.Ici tm) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici tm) (hcont.mono (Set.Ici_subset_Ici.2 htm))
    intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 ≤ x := htm.trans (le_of_lt hx)
    rw [(ta_leader_hasDerivAt (r := r) (V := V) (h.hasDeriv x hx0)).deriv]
    have : taPhi r V C C' x < 0 := by
      rw [← hroot]
      exact ta_phi_anti h hr (Set.mem_Ici.2 htm) (Set.mem_Ici.2 hx0) hx
    exact mul_neg_of_neg_of_pos this (Real.exp_pos _)
  intro t ht hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hup ⟨ht, hlt.le⟩ ⟨htm, le_rfl⟩ hlt
  · exact hdown (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hgt.le) hgt

/-! ### §10.5.1 The model and the preemption date (pp. 402-403) -/

open TIO.ShortRunPriceCompetition in
/-- **Model** (Tirole, §10.5.1, p. 402). Homogeneous-good Bertrand duopoly, unit cost `c̄`;
adoption lowers the adopter's cost to `c̲ < c̄`; the innovation is nondrastic (`c̄ ≤ pᵐ(c̲)`).
The sole adopter charges `c̄` and earns `(c̄ − c̲)D(c̄)` per unit of time (§10.1's `Πᶜ`), so
`V = Vᶜ = (c̄ − c̲)D(c̄)/r` and the leader's payoff from adopting at `t` is the present value of
that flow from `t` on minus the discounted cost, `L(t) = [V − C(t)]e^{−rt}` (Figure 10.1). Imitation
never occurs: once both have adopted, the unique Bertrand equilibrium at the common cost `c̲` is
`p₁ = p₂ = c̲` with zero profit (Ch 5's Bertrand paradox), so imitating at any date at a positive
cost gives a negative payoff, below the follower's `F = 0`. -/
theorem claim_10_5_model {r : ℝ} (hr : 0 < r) {D pm : ℝ → ℝ} (hT : IsTiroleDemand D)
    {cl ch : ℝ} (hnd : ch ≤ pm cl) (hDl : 0 < D cl) (C : ℝ → ℝ) :
    viCompProfit D pm cl ch = (ch - cl) * D ch ∧
      viValueComp r D pm cl ch = (ch - cl) * D ch / r ∧
      (∀ t, pvTail r t (viCompProfit D pm cl ch) - C t * Real.exp (-r * t) =
        taLeader r (viValueComp r D pm cl ch) C t) ∧
      (∀ p₁ p₂, IsBertrandEqm D cl cl p₁ p₂ ↔ p₁ = cl ∧ p₂ = cl) ∧
      MWG.MarketPower.mbProfit D cl cl cl = 0 ∧
      ∀ s, 0 < C s → pvTail r s (MWG.MarketPower.mbProfit D cl cl cl) -
        C s * Real.exp (-r * s) < 0 := by
  have hc : viCompProfit D pm cl ch = (ch - cl) * D ch := by
    rw [viCompProfit, viCompPrice, min_eq_left hnd]
  obtain ⟨b1, b2, b3⟩ := bertrand_paradox hT hDl
  refine ⟨hc, by rw [viValueComp, hc], fun t => ?_, fun p₁ p₂ => ⟨b2 p₁ p₂, ?_⟩, b3,
    fun s hs => ?_⟩
  · rw [pvTail_eq hr, taLeader, viValueComp]
    field_simp
  · rintro ⟨rfl, rfl⟩; exact b1
  · rw [b3, pvTail_eq hr, zero_mul, zero_div, zero_sub, neg_neg_iff_pos]
    exact mul_pos hs (Real.exp_pos _)

/-- **Claim** (Tirole, §10.5.1, p. 402). The equilibrium date of adoption `t^c` is given by
`V = C(t^c)`. Precise version: if `C` is continuous and strictly decreasing on the dates
`t ≥ 0`, `C(0) > V` ("no firm wants to adopt at date 0") and `C(T) < V` at some date `T` (a
hypothesis the text leaves implicit), then `t^c` exists, is positive and is unique. -/
theorem claim_10_5_a {C : ℝ → ℝ} {V : ℝ} (hc : ContinuousOn C (Set.Ici 0))
    (hanti : StrictAntiOn C (Set.Ici 0)) (h0 : V < C 0) {T : ℝ} (hT : 0 ≤ T) (hTV : C T < V) :
    ∃ tc, 0 < tc ∧ C tc = V ∧ ∀ s, 0 ≤ s → C s = V → s = tc := by
  have hmem : V ∈ Set.Ioo (C T) (C 0) := ⟨hTV, h0⟩
  obtain ⟨tc, htc, heq⟩ := intermediate_value_Ioo' hT (hc.mono Set.Icc_subset_Ici_self) hmem
  exact ⟨tc, htc.1, heq, fun s hs hsV =>
    hanti.injOn (Set.mem_Ici.2 hs) (Set.mem_Ici.2 htc.1.le) (hsV.trans heq.symm)⟩

/-- **Figure 10.1** (Tirole, p. 402). With `C` strictly decreasing and nonnegative on `t ≥ 0`
and `C(t^c) = V`: the leader's payoff `L` is negative before `t^c`, zero at `t^c`, positive
after it, and tends to `0` (from above) as `t → ∞`; the follower's payoff is `F = 0`. (The
maximum at `t^m` is `claim_10_5_d`.) -/
theorem figure_10_1 {r V : ℝ} {C : ℝ → ℝ} (hr : 0 < r) (hanti : StrictAntiOn C (Set.Ici 0))
    (hnn : ∀ t, 0 ≤ t → 0 ≤ C t) {tc : ℝ} (htc : 0 ≤ tc) (hV : C tc = V) :
    (∀ t, 0 ≤ t → t < tc → taLeader r V C t < 0) ∧ taLeader r V C tc = 0 ∧
      (∀ t, tc < t → 0 < taLeader r V C t) ∧
      Filter.Tendsto (taLeader r V C) Filter.atTop (nhds 0) := by
  refine ⟨fun t ht hlt => ?_, by rw [taLeader, hV, sub_self, zero_mul], fun t hlt => ?_, ?_⟩
  · have := hanti (Set.mem_Ici.2 ht) (Set.mem_Ici.2 htc) hlt
    exact mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)
  · have := hanti (Set.mem_Ici.2 htc) (Set.mem_Ici.2 (htc.trans hlt.le)) hlt
    exact mul_pos (by linarith) (Real.exp_pos _)
  · have he : Filter.Tendsto (fun t => Real.exp (-r * t)) Filter.atTop (nhds 0) := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.Tendsto.const_mul_atTop hr Filter.tendsto_id)
      refine this.congr (fun t => ?_)
      simp [Function.comp, neg_mul]
    have hK : Filter.Tendsto (fun t => (|V| + C 0) * Real.exp (-r * t)) Filter.atTop
        (nhds 0) := by
      simpa using he.const_mul (|V| + C 0)
    refine squeeze_zero_norm' ?_ hK
    filter_upwards [Filter.eventually_ge_atTop 0] with t ht
    have hC0 : C t ≤ C 0 := hanti.antitoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
    have hCt := hnn t ht
    rw [taLeader, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have : |V - C t| ≤ |V| + C 0 := by
      calc |V - C t| ≤ |V| + |C t| := abs_sub _ _
        _ ≤ |V| + C 0 := by rw [abs_of_nonneg hCt]; linarith
    exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le

/-- **Claim** (Tirole, §10.5.1, pp. 402-403; Dasgupta-Stiglitz). If firm 1 plans to adopt at
`t̄ > t^c`, firm 2 does better adopting slightly earlier: every date `s ∈ (t^c, t̄]` gives it
`L(s) > 0 = F(t̄)`, so any proposed equilibrium date `t̄ > t^c` is vulnerable to preemption. A
date `t̄ < t^c` gives the adopter `L(t̄) < 0`, less than never adopting. Hence `t^c` is the only
date at which the leader's payoff equals the follower's (`L(t) = F(t) = 0` iff `t = t^c`). -/
theorem claim_10_5_b {r V : ℝ} {C : ℝ → ℝ} (hanti : StrictAntiOn C (Set.Ici 0)) {tc : ℝ}
    (htc : 0 ≤ tc) (hV : C tc = V) :
    (∀ tbar, tc < tbar → ∀ s, tc < s → s ≤ tbar → 0 < taLeader r V C s) ∧
      (∀ tbar, 0 ≤ tbar → tbar < tc → taLeader r V C tbar < 0) ∧
      ∀ t, 0 ≤ t → (taLeader r V C t = 0 ↔ t = tc) := by
  refine ⟨fun _ _ s hs _ => ?_, fun t ht hlt => ?_, fun t ht => ⟨fun h0 => ?_, ?_⟩⟩
  · have := hanti (Set.mem_Ici.2 htc) (Set.mem_Ici.2 (htc.trans hs.le)) hs
    exact mul_pos (by linarith) (Real.exp_pos _)
  · have := hanti (Set.mem_Ici.2 ht) (Set.mem_Ici.2 htc) hlt
    exact mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)
  · rw [taLeader] at h0
    have hv : V - C t = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact h
      · exact absurd h (Real.exp_pos _).ne'
    exact hanti.injOn (Set.mem_Ici.2 ht) (Set.mem_Ici.2 htc) (by linarith)
  · rintro rfl; rw [taLeader, hV, sub_self, zero_mul]

/-- **Claim, Posner's postulates** (Tirole, §10.5.1, p. 403). At the preemption date `t^c`
(`C(t^c) = Vᶜ`, nondrastic innovation): (1) the monopoly rent is totally dissipated, the first
adopter's discounted adoption cost equals the discounted subsequent monopoly profit,
`C(t^c)e^{−rt^c} = ∫_{t^c}^∞ Πᶜe^{−rs}ds`, so its net payoff is `L(t^c) = 0`; (2) the dissipation
is socially wasteful: the consumer price stays `c̄`, so consumers gain nothing and the net social
gain of the innovation is the leader's net payoff, `0`. -/
theorem claim_10_5_c {r : ℝ} (hr : 0 < r) {D pm : ℝ → ℝ} {cl ch : ℝ} (hnd : ch ≤ pm cl)
    {C : ℝ → ℝ} {tc : ℝ} (hV : C tc = viValueComp r D pm cl ch) :
    C tc * Real.exp (-r * tc) = pvTail r tc (viCompProfit D pm cl ch) ∧
      taLeader r (viValueComp r D pm cl ch) C tc = 0 ∧ viCompPrice pm cl ch = ch := by
  refine ⟨?_, by rw [taLeader, hV, sub_self, zero_mul], min_eq_left hnd⟩
  rw [pvTail_eq hr, hV, viValueComp]
  ring

/-- **Remark** (Tirole, §10.5.1, p. 403). "The second postulate would not be satisfied if the
innovation were drastic": then the sole adopter's price `pᵐ(c̲)` is below `c̄`, so consumers
gain. -/
theorem claim_10_5_c_drastic {pm : ℝ → ℝ} {cl ch : ℝ} (hd : pm cl < ch) :
    viCompPrice pm cl ch = pm cl ∧ viCompPrice pm cl ch < ch := by
  rw [viCompPrice, min_eq_right hd.le]
  exact ⟨rfl, hd⟩

/-- **Claim** (Tirole, §10.5.1, p. 403). A proprietary technology is adopted at the date `t^m`
maximising `[V − C(t)]e^{−rt}`, characterised by the first-order condition
`r(V − C(t^m)) = |C'(t^m)|`. Precise version: under `TaCost` with `C(0) > V`, and
`|C'(T)| < r(V − C(T))` at some date `T` (the cost eventually low and flat), `t^m > 0` exists, is
the unique root of the first-order condition, and is the strict global maximiser over `t ≥ 0`. -/
theorem claim_10_5_d {r V : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') (hr : 0 < r) (h0 : V < C 0)
    {T : ℝ} (hT : 0 ≤ T) (hTφ : |C' T| < r * (V - C T)) :
    ∃ tm, 0 < tm ∧ r * (V - C tm) = |C' tm| ∧
      (∀ t, 0 ≤ t → t ≠ tm → taLeader r V C t < taLeader r V C tm) ∧
      ∀ s, 0 ≤ s → r * (V - C s) = |C' s| → s = tm := by
  have habs : ∀ s, 0 ≤ s → |C' s| = -C' s := fun s hs => abs_of_neg (h.neg s hs)
  have hφ0 : 0 < taPhi r V C C' 0 := by
    have := h.neg 0 le_rfl
    unfold taPhi; nlinarith
  have hφT : taPhi r V C C' T < 0 := by
    rw [habs T hT] at hTφ; unfold taPhi; linarith
  have hmem : (0 : ℝ) ∈ Set.Ioo (taPhi r V C C' T) (taPhi r V C C' 0) := ⟨hφT, hφ0⟩
  obtain ⟨tm, htm, hroot⟩ :=
    intermediate_value_Ioo' hT ((ta_phi_cont h).mono Set.Icc_subset_Ici_self) hmem
  have hfoc : ∀ s, 0 ≤ s → (r * (V - C s) = |C' s| ↔ taPhi r V C C' s = 0) := by
    intro s hs; rw [habs s hs]; unfold taPhi; constructor <;> intro h <;> linarith
  refine ⟨tm, htm.1, (hfoc tm htm.1.le).2 hroot, ta_max_of_root h hr htm.1.le hroot,
    fun s hs hsf => ?_⟩
  exact (ta_phi_anti h hr).injOn (Set.mem_Ici.2 hs) (Set.mem_Ici.2 htm.1.le)
    (((hfoc s hs).1 hsf).trans hroot.symm)

/-- **Claim** (Tirole, §10.5.1, p. 403). At `t^m`, `V > C(t^m)` (since `|C'(t^m)| > 0`), which
implies `t^m > t^c`: *the innovation is adopted later when it is proprietary.* -/
theorem claim_10_5_e {r V : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') (hr : 0 < r) {tm tc : ℝ}
    (htm : 0 ≤ tm) (hfoc : r * (V - C tm) = |C' tm|) (htc : 0 ≤ tc) (hV : C tc = V) :
    C tm < V ∧ tc < tm := by
  have hpos : 0 < |C' tm| := abs_pos.2 (h.neg tm htm).ne
  have hlt : C tm < V := by
    by_contra hcon
    push Not at hcon
    nlinarith
  refine ⟨hlt, ?_⟩
  by_contra hcon
  push Not at hcon
  have := (ta_cost_anti h).antitoneOn (Set.mem_Ici.2 htm) (Set.mem_Ici.2 htc) hcon
  linarith

/-- The exponential adoption cost `C(t) = C₀e^{−at}` satisfies `TaCost`. -/
theorem ta_exp_cost {C0 a : ℝ} (hC0 : 0 < C0) (ha : 0 < a) :
    TaCost (fun t => C0 * Real.exp (-a * t)) (fun t => -a * C0 * Real.exp (-a * t)) := by
  refine ⟨fun t _ => ?_, fun t _ => ?_, fun x _ y _ hxy => ?_, ?_⟩
  · have h1 : HasDerivAt (fun s => -a * s) (-a) t := by
      simpa using (hasDerivAt_id t).const_mul (-a)
    convert h1.exp.const_mul C0 using 1
    ring
  · have : 0 < a * C0 * Real.exp (-a * t) := by positivity
    linarith
  · have he : Real.exp (-a * y) < Real.exp (-a * x) := Real.exp_lt_exp.2 (by nlinarith)
    have : a * C0 * Real.exp (-a * y) < a * C0 * Real.exp (-a * x) :=
      mul_lt_mul_of_pos_left he (by positivity)
    linarith
  · exact (by fun_prop : Continuous fun t => -a * C0 * Real.exp (-a * t)).continuousOn

/-- **Figure 10.1, an instance** (Tirole, pp. 402-403). With `C(t) = C₀e^{−at}`,
`0 < V < C₀`, `a, r > 0`: `t^c = ln(C₀/V)/a > 0`, `t^m = ln((a + r)C₀/(rV))/a` satisfies the
first-order condition, is the strict global maximiser of `L`, and `t^c < t^m`. -/
theorem figure_10_1_instance {C0 V a r : ℝ} (hV : 0 < V) (hVC : V < C0) (ha : 0 < a)
    (hr : 0 < r) :
    let C : ℝ → ℝ := fun t => C0 * Real.exp (-a * t)
    let C' : ℝ → ℝ := fun t => -a * C0 * Real.exp (-a * t)
    let tc := Real.log (C0 / V) / a
    let tm := Real.log ((a + r) * C0 / (r * V)) / a
    C tc = V ∧ 0 < tc ∧ r * (V - C tm) = |C' tm| ∧ tc < tm ∧
      ∀ t, 0 ≤ t → t ≠ tm → taLeader r V C t < taLeader r V C tm := by
  intro C C' tc tm
  have hC0 : 0 < C0 := hV.trans hVC
  have hcost := ta_exp_cost hC0 ha
  have hX : 0 < (a + r) * C0 / (r * V) := by positivity
  have hexp : ∀ x, 0 < x → Real.exp (-a * (Real.log x / a)) = x⁻¹ := by
    intro x hx
    rw [show -a * (Real.log x / a) = -Real.log x by field_simp, Real.exp_neg, Real.exp_log hx]
  have htcV : C tc = V := by
    change C0 * Real.exp (-a * (Real.log (C0 / V) / a)) = V
    rw [hexp _ (div_pos hC0 hV)]; field_simp
  have htc : 0 < tc := div_pos (Real.log_pos ((one_lt_div hV).2 hVC)) ha
  have htm0 : 0 < tm := by
    refine div_pos (Real.log_pos ?_) ha
    rw [one_lt_div (by positivity)]
    nlinarith
  have hEm : Real.exp (-a * tm) = r * V / ((a + r) * C0) := by
    change Real.exp (-a * (Real.log ((a + r) * C0 / (r * V)) / a)) = _
    rw [hexp _ hX, inv_div]
  have hroot : taPhi r V C C' tm = 0 := by
    change -(-a * C0 * Real.exp (-a * tm)) - r * (V - C0 * Real.exp (-a * tm)) = 0
    rw [hEm]; field_simp; ring
  have hfoc : r * (V - C tm) = |C' tm| := by
    rw [abs_of_neg (hcost.neg tm htm0.le)]
    unfold taPhi at hroot; linarith
  exact ⟨htcV, htc, hfoc, (claim_10_5_e hcost hr htm0.le hfoc htc.le htcV).2,
    ta_max_of_root hcost hr htm0.le hroot⟩

/-! ### §10.5.2 The discrete-time adoption game (pp. 403-404) -/

/-- The discount factor `δ = 1/(1 + r)` for the per-period interest rate `r`. -/
noncomputable def taDelta (r : ℝ) : ℝ := 1 / (1 + r)

/-- Indicator that a firm with adoption date `s` (`none`: never) has adopted by date `k`. -/
noncomputable def taInd (s : Option ℕ) (k : ℕ) : ℝ := s.elim 0 (fun n => if n ≤ k then 1 else 0)

/-- The discount weight `δˢ` of an adoption date `s` (`0` for never). -/
noncomputable def taW (δ : ℝ) (s : Option ℕ) : ℝ := s.elim 0 (fun n => δ ^ n)

/-- Firm `i`'s flow profit at date `k` when it adopts at `sᵢ` and its rival at `sⱼ`: `Π` if
neither or both have adopted, `Π + a` if only `i` has, `Π − b` if only the rival has (Tirole,
p. 403: `a = b = 1`). -/
noncomputable def taFlow (P a b : ℝ) (si sj : Option ℕ) (k : ℕ) : ℝ :=
  P + a * (taInd si k * (1 - taInd sj k)) - b * (taInd sj k * (1 - taInd si k))

/-- Firm `i`'s payoff `∑ₖ δᵏ(flow at k) − Cδ^{sᵢ}`, flows counted from date `0` (so a constant
flow `Π` is worth `((1 + r)/r)Π`) and the adoption cost `C` paid at the adoption date. -/
noncomputable def taPay (δ P a b C : ℝ) (si sj : Option ℕ) : ℝ :=
  ∑' k, δ ^ k * taFlow P a b si sj k - C * taW δ si

theorem ta_delta_pos {r : ℝ} (hr : 0 < r) : 0 < taDelta r := by
  unfold taDelta; positivity

theorem ta_delta_lt_one {r : ℝ} (hr : 0 < r) : taDelta r < 1 := by
  unfold taDelta; rw [div_lt_one (by linarith)]; linarith

theorem ta_div_one_sub {r : ℝ} (hr : 0 < r) (x : ℝ) :
    x / (1 - taDelta r) = x * (1 + r) / r := by
  unfold taDelta
  have h1 : (1 + r) ≠ 0 := by positivity
  rw [one_sub_div h1, add_sub_cancel_left]
  field_simp

theorem taInd_none (k : ℕ) : taInd none k = 0 := rfl

theorem taInd_some (n k : ℕ) : taInd (some n) k = if n ≤ k then 1 else 0 := rfl

theorem taInd_nonneg (s : Option ℕ) (k : ℕ) : 0 ≤ taInd s k := by
  cases s with
  | none => exact le_rfl
  | some n => rw [taInd_some]; split_ifs <;> norm_num

theorem taInd_le_one (s : Option ℕ) (k : ℕ) : taInd s k ≤ 1 := by
  cases s with
  | none => rw [taInd_none]; norm_num
  | some n => rw [taInd_some]; split_ifs <;> norm_num

theorem ta_summable_ind {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (s : Option ℕ) :
    Summable fun k => δ ^ k * taInd s k := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg h0 k) (taInd_nonneg s k))
    (fun k => ?_) (summable_geometric_of_lt_one h0 h1)
  calc δ ^ k * taInd s k ≤ δ ^ k * 1 :=
        mul_le_mul_of_nonneg_left (taInd_le_one s k) (pow_nonneg h0 k)
    _ = δ ^ k := mul_one _

/-- `∑ₖ δᵏ·1[s ≤ k] = δˢ/(1 − δ)`. -/
theorem ta_tsum_ind {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (s : Option ℕ) :
    ∑' k, δ ^ k * taInd s k = taW δ s / (1 - δ) := by
  cases s with
  | none => simp [taInd_none, taW]
  | some n =>
    have hs := ta_summable_ind h0 h1 (some n)
    rw [← hs.sum_add_tsum_nat_add n]
    have hz : ∑ i ∈ Finset.range n, δ ^ i * taInd (some n) i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have : ¬ n ≤ i := by have := Finset.mem_range.1 hi; omega
      simp [taInd_some, this]
    have hsh : ∀ i, δ ^ (i + n) * taInd (some n) (i + n) = δ ^ n * δ ^ i := by
      intro i
      have h : n ≤ i + n := by omega
      simp only [taInd_some, h, ↓reduceIte, pow_add]
      ring
    rw [hz, zero_add, tsum_congr hsh, tsum_mul_left, tsum_geometric_of_lt_one h0 h1]
    simp [taW, div_eq_mul_inv]

theorem ta_tsum_geom {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (x : ℝ) :
    ∑' k : ℕ, x * δ ^ k = x / (1 - δ) := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one h0 h1, div_eq_mul_inv]

theorem taW_some_zero (δ : ℝ) : taW δ (some 0) = 1 := by simp [taW]

/-- `δˢ < 1` for every date other than `0` (including never). -/
theorem taW_lt_one {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) {s : Option ℕ} (hs : s ≠ some 0) :
    taW δ s < 1 := by
  cases s with
  | none => simp [taW]
  | some n =>
    have hn : n ≠ 0 := fun h => hs (by rw [h])
    exact pow_lt_one₀ h0 h1 hn

/-- **Payoff, rival already adopted** (the follower's subgame): adopting at `s` gives
`(Π − b)/(1 − δ) + δˢ(b/(1 − δ) − C)`. -/
theorem ta_pay_follow {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (P a b C : ℝ) (s : Option ℕ) :
    taPay δ P a b C s (some 0) = (P - b) / (1 - δ) + taW δ s * (b / (1 - δ) - C) := by
  have hfl : ∀ k, δ ^ k * taFlow P a b s (some 0) k =
      (P - b) * δ ^ k + b * (δ ^ k * taInd s k) := by
    intro k
    simp only [taFlow, taInd_some, Nat.zero_le, ↓reduceIte]
    ring
  have hA := (summable_geometric_of_lt_one h0 h1).mul_left (P - b)
  have hB := (ta_summable_ind h0 h1 s).mul_left b
  rw [taPay, tsum_congr hfl, hA.tsum_add hB, ta_tsum_geom h0 h1, tsum_mul_left,
    ta_tsum_ind h0 h1]
  ring

/-- **Payoff, rival never adopts** (proprietary benchmark): `Π/(1 − δ) + δˢ(a/(1 − δ) − C)`. -/
theorem ta_pay_sole {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (P a b C : ℝ) (s : Option ℕ) :
    taPay δ P a b C s none = P / (1 - δ) + taW δ s * (a / (1 - δ) - C) := by
  have hfl : ∀ k, δ ^ k * taFlow P a b s none k = P * δ ^ k + a * (δ ^ k * taInd s k) := by
    intro k
    rw [taFlow, taInd_none]
    ring
  have hA := (summable_geometric_of_lt_one h0 h1).mul_left P
  have hB := (ta_summable_ind h0 h1 s).mul_left a
  rw [taPay, tsum_congr hfl, hA.tsum_add hB, ta_tsum_geom h0 h1, tsum_mul_left,
    ta_tsum_ind h0 h1]
  ring

/-- **Payoff, immediate imitation**: adopting at `n` when the rival adopts at `n + 1` gives
`Π/(1 − δ) + δⁿ(a − C)`. -/
theorem ta_pay_imitated {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (P a b C : ℝ) (n : ℕ) :
    taPay δ P a b C (some n) (some (n + 1)) = P / (1 - δ) + δ ^ n * (a - C) := by
  have hfl : ∀ k, δ ^ k * taFlow P a b (some n) (some (n + 1)) k =
      P * δ ^ k + (if k = n then a * δ ^ n else 0) := by
    intro k
    rw [taFlow, taInd_some, taInd_some]
    rcases lt_trichotomy k n with hk | hk | hk
    · have e1 : ¬ n ≤ k := by omega
      have e2 : ¬ n + 1 ≤ k := by omega
      have e3 : k ≠ n := by omega
      simp only [e1, e2, e3, ↓reduceIte]; ring
    · subst hk
      have e2 : ¬ k + 1 ≤ k := by omega
      simp only [le_refl, e2, ↓reduceIte]; ring
    · have e1 : n ≤ k := by omega
      have e2 : n + 1 ≤ k := by omega
      have e3 : k ≠ n := by omega
      simp only [e1, e2, e3, ↓reduceIte]; ring
  have hA := (summable_geometric_of_lt_one h0 h1).mul_left P
  have hB : Summable fun k : ℕ => if k = n then a * δ ^ n else 0 :=
    (hasSum_ite_eq n (a * δ ^ n)).summable
  rw [taPay, tsum_congr hfl, hA.tsum_add hB, ta_tsum_geom h0 h1, tsum_ite_eq]
  simp only [taW, Option.elim]
  ring

/-- **Payoff, nobody adopts**: `Π/(1 − δ)`. -/
theorem ta_pay_never {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (P a b C : ℝ) :
    taPay δ P a b C none none = P / (1 - δ) := by
  rw [ta_pay_sole h0 h1]; simp [taW]

/-- **Payoff, symmetric gains** (`a = b`): `Π/(1 − δ) + a(δ^{sᵢ} − δ^{sⱼ})/(1 − δ) − Cδ^{sᵢ}`. -/
theorem ta_pay_sym {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (P a C : ℝ) (si sj : Option ℕ) :
    taPay δ P a a C si sj =
      P / (1 - δ) + a * (taW δ si - taW δ sj) / (1 - δ) - C * taW δ si := by
  have hfl : ∀ k, δ ^ k * taFlow P a a si sj k =
      P * δ ^ k + a * (δ ^ k * taInd si k) - a * (δ ^ k * taInd sj k) := by
    intro k; rw [taFlow]; ring
  have hA := (summable_geometric_of_lt_one h0 h1).mul_left P
  have hB := (ta_summable_ind h0 h1 si).mul_left a
  have hC := (ta_summable_ind h0 h1 sj).mul_left a
  rw [taPay, tsum_congr hfl, (hA.add hB).tsum_sub hC, hA.tsum_add hB, ta_tsum_geom h0 h1,
    tsum_mul_left, tsum_mul_left, ta_tsum_ind h0 h1, ta_tsum_ind h0 h1]
  ring

/-- In the follower's subgame, adopting at once is the unique optimum iff
`C < b/(1 − δ)`; it is an optimum (weakly) whenever `C ≤ b/(1 − δ)`. -/
theorem ta_follow_opt {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (P a b C : ℝ)
    (hC : C < b / (1 - δ)) (s : Option ℕ) (hs : s ≠ some 0) :
    taPay δ P a b C s (some 0) < taPay δ P a b C (some 0) (some 0) := by
  rw [ta_pay_follow h0 h1, ta_pay_follow h0 h1, taW_some_zero]
  have := taW_lt_one h0 h1 hs
  nlinarith

/-! #### Stationary Markov profiles and subgame perfection -/

/-- The rival's adoption date, in a subgame that starts with neither firm adopted, when it uses
the stationary rule `ρ` (`ρ x = true`: adopt now, given whether the other firm has adopted
before; Tirole p. 403) and firm `i` adopts at `s`: `0` if `ρ false`, else `s + 1` if `ρ true`
(it observes `i`'s adoption one period later), else never. -/
noncomputable def taResp (ρ : Bool → Bool) (s : Option ℕ) : Option ℕ :=
  if ρ false then some 0 else if ρ true then s.map (· + 1) else none

/-- A firm's adoption date under `ρ` in a subgame starting with neither adopted, when both use
`ρ`. -/
noncomputable def taOwn (ρ : Bool → Bool) : Option ℕ := if ρ false then some 0 else none

/-- A firm's adoption date under `ρ` in a subgame where the rival has already adopted. -/
noncomputable def taFollowDate (ρ : Bool → Bool) : Option ℕ := if ρ true then some 0 else none

/-- **Subgame perfection** (Tirole, p. 403, "perfect equilibria") of the symmetric stationary
Markov profile in which both firms use `ρ`. Up to the firms' names there are two kinds of
subgames with a decision left (the others are trivial or symmetric): the rival has already
adopted, or neither has. Against a Markov rival, play is deterministic and depends only on
`i`'s own adoption date, so a deviation by `i` (any pure strategy) is summarised by the date `s`
at which it adopts in the subgame; the profile is subgame perfect iff no date `s` beats the
prescribed one in either kind of subgame. Payoffs are discounted to the start of the subgame. -/
def TaSymSPE (δ P a b C : ℝ) (ρ : Bool → Bool) : Prop :=
  (∀ s, taPay δ P a b C s (some 0) ≤ taPay δ P a b C (taFollowDate ρ) (some 0)) ∧
    ∀ s, taPay δ P a b C s (taResp ρ s) ≤ taPay δ P a b C (taOwn ρ) (taResp ρ (taOwn ρ))

/-- The preemptive rule: adopt at every date (if not yet adopted), whatever the rival did. -/
def taPreempt : Bool → Bool := fun _ => true

/-- The delayed-adoption rule: adopt only if the rival has adopted before. -/
def taDelay : Bool → Bool := fun x => x

/-- The preemptive profile is subgame perfect when `C < b(1 + r)/r`; each firm adopts at date
`0` and earns `((1 + r)/r)Π − C`. -/
theorem ta_preempt_spe {r : ℝ} (hr : 0 < r) (P a b C : ℝ) (hC : C < b * (1 + r) / r) :
    TaSymSPE (taDelta r) P a b C taPreempt ∧ taOwn taPreempt = some 0 ∧
      taPay (taDelta r) P a b C (some 0) (taResp taPreempt (some 0)) =
        (1 + r) / r * P - C := by
  have h0 := (ta_delta_pos hr).le
  have h1 := ta_delta_lt_one hr
  have hC' : C < b / (1 - taDelta r) := by rw [ta_div_one_sub hr]; exact hC
  have hresp : ∀ s, taResp taPreempt s = some 0 := fun s => by simp [taResp, taPreempt]
  have hown : taOwn taPreempt = some 0 := by simp [taOwn, taPreempt]
  have hfd : taFollowDate taPreempt = some 0 := by simp [taFollowDate, taPreempt]
  have hopt : ∀ s, taPay (taDelta r) P a b C s (some 0) ≤
      taPay (taDelta r) P a b C (some 0) (some 0) := fun s => by
    by_cases hs : s = some 0
    · rw [hs]
    · exact (ta_follow_opt h0 h1 P a b C hC' s hs).le
  refine ⟨⟨fun s => by rw [hfd]; exact hopt s, fun s => by rw [hresp, hown, hresp]; exact hopt s⟩,
    hown, ?_⟩
  rw [hresp, ta_pay_follow h0 h1, taW_some_zero, ta_div_one_sub hr, ta_div_one_sub hr]
  field_simp
  ring

/-- The delayed-adoption profile is subgame perfect when `a < C < b(1 + r)/r`; nobody ever
adopts and each firm earns `((1 + r)/r)Π`. -/
theorem ta_delay_spe {r : ℝ} (hr : 0 < r) (P a b C : ℝ) (ha : a < C)
    (hC : C < b * (1 + r) / r) :
    TaSymSPE (taDelta r) P a b C taDelay ∧ taOwn taDelay = none ∧
      taPay (taDelta r) P a b C none (taResp taDelay none) = (1 + r) / r * P := by
  have h0 := (ta_delta_pos hr).le
  have h1 := ta_delta_lt_one hr
  have hC' : C < b / (1 - taDelta r) := by rw [ta_div_one_sub hr]; exact hC
  have hresp : ∀ s, taResp taDelay s = s.map (· + 1) := fun s => by simp [taResp, taDelay]
  have hown : taOwn taDelay = none := by simp [taOwn, taDelay]
  have hfd : taFollowDate taDelay = some 0 := by simp [taFollowDate, taDelay]
  have hnever : taPay (taDelta r) P a b C none none = (1 + r) / r * P := by
    rw [ta_pay_never h0 h1, ta_div_one_sub hr]; ring
  refine ⟨⟨fun s => ?_, fun s => ?_⟩, hown, by rw [hresp]; exact hnever⟩
  · rw [hfd]
    by_cases hs : s = some 0
    · rw [hs]
    · exact (ta_follow_opt h0 h1 P a b C hC' s hs).le
  · rw [hown, hresp, hresp]
    cases s with
    | none => exact le_rfl
    | some n =>
      simp only [Option.map_some, Option.map_none]
      rw [ta_pay_imitated h0 h1, ta_pay_never h0 h1]
      have : 0 ≤ taDelta r ^ n := pow_nonneg h0 n
      nlinarith

/-- The delayed-adoption profile is not subgame perfect when `C < a`: adopting at once pays. -/
theorem ta_delay_not_spe {r : ℝ} (hr : 0 < r) (P a b C : ℝ) (hC : C < a) :
    ¬ TaSymSPE (taDelta r) P a b C taDelay := by
  have h0 := (ta_delta_pos hr).le
  have h1 := ta_delta_lt_one hr
  rintro ⟨-, h2⟩
  have := h2 (some 0)
  simp only [taResp, taOwn, taDelay, Bool.false_eq_true, ↓reduceIte, Option.map_some,
    Option.map_none] at this
  rw [ta_pay_imitated h0 h1, ta_pay_never h0 h1, pow_zero] at this
  linarith

/-- **Claim** (Tirole, §10.5.2, p. 403). Reaction is always immediate: once the rival has
adopted, adopting at the next date is the follower's unique optimum, because the flow profit
from adoption, `1`, exceeds the interest on the adoption cost, `Cr/(1 + r)`, i.e.
`C < (1 + r)/r`. -/
theorem claim_10_5_f {r : ℝ} (hr : 0 < r) (P C : ℝ) :
    (C * r / (1 + r) < 1 ↔ C < (1 + r) / r) ∧
      (C < (1 + r) / r → ∀ s, s ≠ some 0 →
        taPay (taDelta r) P 1 1 C s (some 0) < taPay (taDelta r) P 1 1 C (some 0) (some 0)) := by
  have h1r : 0 < 1 + r := by linarith
  refine ⟨?_, fun hC s hs => ?_⟩
  · rw [div_lt_one h1r, lt_div_iff₀ hr]
  · exact ta_follow_opt (ta_delta_pos hr).le (ta_delta_lt_one hr) P 1 1 C
      (by rw [ta_div_one_sub hr, one_mul]; linarith) s hs

/-- **Claim, the Pareto-inferior (preemptive) equilibrium** (Tirole, §10.5.2, p. 403). With
`1 < C < (1 + r)/r`: each firm adopting at every date (whatever its rival did) is a perfect
equilibrium; each firm adopts at date `0` with payoff `((1 + r)/r)Π − C < ((1 + r)/r)Π`, so the
firms are made worse off by the innovation ("super" rent dissipation). -/
theorem claim_10_5_g {r : ℝ} (hr : 0 < r) (P C : ℝ) (hC1 : 1 < C) (hC : C < (1 + r) / r) :
    TaSymSPE (taDelta r) P 1 1 C taPreempt ∧ taOwn taPreempt = some 0 ∧
      taPay (taDelta r) P 1 1 C (some 0) (taResp taPreempt (some 0)) = (1 + r) / r * P - C ∧
      (1 + r) / r * P - C < (1 + r) / r * P := by
  obtain ⟨h1, h2, h3⟩ := ta_preempt_spe hr P 1 1 C (by rw [one_mul]; exact hC)
  exact ⟨h1, h2, h3, by linarith⟩

/-- **Claim, the Pareto-superior (delayed-adoption) equilibrium** (Tirole, §10.5.2, p. 403).
With `1 < C < (1 + r)/r`: each firm adopting only if its rival adopted before is a perfect
equilibrium; adoption never takes place and each firm earns `((1 + r)/r)Π` (no super rent
dissipation), more than in the preemptive equilibrium. "This is an equilibrium because
`C > 1`": with `C < 1` it is not. -/
theorem claim_10_5_h {r : ℝ} (hr : 0 < r) (P C : ℝ) (hC1 : 1 < C) (hC : C < (1 + r) / r) :
    TaSymSPE (taDelta r) P 1 1 C taDelay ∧ taOwn taDelay = none ∧
      taPay (taDelta r) P 1 1 C none (taResp taDelay none) = (1 + r) / r * P ∧
      taPay (taDelta r) P 1 1 C (some 0) (taResp taPreempt (some 0)) <
        taPay (taDelta r) P 1 1 C none (taResp taDelay none) ∧
      (C < 1 → ¬ TaSymSPE (taDelta r) P 1 1 C taDelay) := by
  obtain ⟨h1, h2, h3⟩ := ta_delay_spe hr P 1 1 C hC1 (by rw [one_mul]; exact hC)
  obtain ⟨-, -, h4⟩ := ta_preempt_spe hr P 1 1 C (by rw [one_mul]; exact hC)
  exact ⟨h1, h2, h3, by rw [h3, h4]; linarith, fun h => ta_delay_not_spe hr P 1 1 C h⟩

open TIO.ShortRunPriceCompetition in
/-- **Footnote 36** (Tirole, pp. 403-404). If the firms committed at date `0` to adoption dates
(or never observed each other's), each firm's payoff depends only on the two dates; with
`C < (1 + r)/r`, adopting at date `0` is a strictly dominant strategy (the extra flow profit
exceeds the interest saved by delaying), so the unique equilibrium is the preemptive outcome. -/
theorem footnote_10_36 {r : ℝ} (hr : 0 < r) (P C : ℝ) (hC : C < (1 + r) / r) :
    (∀ sj si, si ≠ some 0 →
      taPay (taDelta r) P 1 1 C si sj < taPay (taDelta r) P 1 1 C (some 0) sj) ∧
      ∀ si sj, IsNashPair (taPay (taDelta r) P 1 1 C) (taPay (taDelta r) P 1 1 C) si sj ↔
        si = some 0 ∧ sj = some 0 := by
  have h0 := (ta_delta_pos hr).le
  have h1 := ta_delta_lt_one hr
  have hK : 0 < 1 / (1 - taDelta r) - C := by rw [ta_div_one_sub hr, one_mul]; linarith
  have hdom : ∀ sj si, si ≠ some 0 →
      taPay (taDelta r) P 1 1 C si sj < taPay (taDelta r) P 1 1 C (some 0) sj := by
    intro sj si hs
    rw [ta_pay_sym h0 h1, ta_pay_sym h0 h1, taW_some_zero]
    have hw := taW_lt_one h0 h1 hs
    have e : ∀ w, P / (1 - taDelta r) + 1 * (w - taW (taDelta r) sj) / (1 - taDelta r) - C * w =
        P / (1 - taDelta r) - taW (taDelta r) sj / (1 - taDelta r) +
          w * (1 / (1 - taDelta r) - C) := fun w => by ring
    rw [e, e]
    nlinarith
  have hweak : ∀ sj si, taPay (taDelta r) P 1 1 C si sj ≤
      taPay (taDelta r) P 1 1 C (some 0) sj := fun sj si => by
    by_cases hs : si = some 0
    · rw [hs]
    · exact (hdom sj si hs).le
  refine ⟨hdom, fun si sj => ⟨fun ⟨n1, n2⟩ => ⟨?_, ?_⟩, ?_⟩⟩
  · by_contra hs; exact absurd (n1 (some 0)) (not_le.2 (hdom sj si hs))
  · by_contra hs; exact absurd (n2 (some 0)) (not_le.2 (hdom si sj hs))
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun b => hweak _ b, fun b => hweak _ b⟩

/-- **Claim** (Tirole, §10.5.2, p. 404). In the example a proprietary innovation (the rival can
never adopt) is adopted immediately: with `C < (1 + r)/r`, adopting at date `0` is the unique
optimum of the sole adopter. The duopoly, coordinating on the delayed-adoption equilibrium,
never adopts, so it adopts more slowly than a proprietor would. -/
theorem claim_10_5_i {r : ℝ} (hr : 0 < r) (P C : ℝ) (hC : C < (1 + r) / r) :
    (∀ s, s ≠ some 0 →
      taPay (taDelta r) P 1 1 C s none < taPay (taDelta r) P 1 1 C (some 0) none) ∧
      taOwn taDelay = none := by
  have h0 := (ta_delta_pos hr).le
  have h1 := ta_delta_lt_one hr
  refine ⟨fun s hs => ?_, by simp [taOwn, taDelay]⟩
  rw [ta_pay_sole h0 h1, ta_pay_sole h0 h1, taW_some_zero]
  have hK : 0 < 1 / (1 - taDelta r) - C := by rw [ta_div_one_sub hr, one_mul]; linarith
  have := taW_lt_one h0 h1 hs
  nlinarith

/-! ### Exercise 10.7: a product innovation in the linear city (p. 404, Answer pp. 417-418) -/

open TIO.ProductDifferentiation in
/-- In an equilibrium of Ch 7's covered-market price game (`lcgProfit`) in which both firms have
room (`p_b + K_a − c > 0` and `p_a + K_b − c > 0`), firm `a`'s price is its interior best
response `(p_b + K_a + c)/2`. -/
theorem ta_eqm_br {T Ka Kb c pa pb : ℝ} (hT : 0 < T) (hsum : Ka + Kb = 2 * T)
    (hua : 0 < pb + Ka - c) (hub : 0 < pa + Kb - c)
    (ha : ∀ x, lcgProfit T Ka c x pb ≤ lcgProfit T Ka c pa pb)
    (hb : ∀ x, lcgProfit T Kb c x pa ≤ lcgProfit T Kb c pb pa) : pa = (pb + Ka + c) / 2 := by
  have hPb : 0 < lcgProfit T Kb c pb pa := (lcg_pos hT hub).trans_le (hb _)
  have hDb : pb + Ka - 2 * T < pa := by
    by_contra hle
    push Not at hle
    rw [lcg_high hT (by linarith)] at hPb
    exact lt_irrefl _ hPb
  rcases le_or_gt (pb + Ka - c) (4 * T) with h4 | h4
  · by_contra hne
    linarith [(lcg_br_interior hT hua.le h4).2.2 hua pa hne, ha ((pb + Ka + c) / 2)]
  · exact absurd (ha (pb + Ka - 2 * T))
      (not_le.2 ((lcg_br_high hT h4).2 pa (by intro h; linarith)))

open TIO.ProductDifferentiation TIO.ShortRunPriceCompetition in
/-- **The covered-market price game with an asymmetric advantage.** Ch 7's `lcg_nash_iff`
extended from `K₁, K₂ > 0` to `K₁ > 0`, `K₂ > −2T` (`K₁ + K₂ = 2T`): the unique Nash
equilibrium is `p₁ = c + (2K₁ + K₂)/3`, `p₂ = c + (K₁ + 2K₂)/3`. -/
theorem ta_lcg_nash_iff {T K₁ K₂ c : ℝ} (hT : 0 < T) (hK₁ : 0 < K₁) (hK₂ : -(2 * T) < K₂)
    (hsum : K₁ + K₂ = 2 * T) (p₁ p₂ : ℝ) :
    IsNashPair (lcgProfit T K₁ c) (lcgProfit T K₂ c) p₁ p₂ ↔
      p₁ = c + (2 * K₁ + K₂) / 3 ∧ p₂ = c + (K₁ + 2 * K₂) / 3 := by
  constructor
  · rintro ⟨h1, h2⟩
    have hu1 := lcg_eqm_u_pos hT hK₁ hsum h1 h2
    have hu2 : 0 < p₁ + K₂ - c := by
      rcases le_or_gt (p₂ + K₁ - c) (4 * T) with h4 | h4
      · have hp1 : p₁ = (p₂ + K₁ + c) / 2 := by
          by_contra hne
          linarith [(lcg_br_interior hT hu1.le h4).2.2 hu1 p₁ hne, h1 ((p₂ + K₁ + c) / 2)]
        by_contra hle
        push Not at hle
        rw [hp1] at hle
        have hD : 0 < clamp01 ((p₁ + K₂ - p₂) / (2 * T)) :=
          clamp01_pos (div_pos (by rw [hp1]; linarith) (by positivity))
        have hneg : lcgProfit T K₂ c p₂ p₁ < 0 := mul_neg_of_neg_of_pos (by linarith) hD
        have := h2 c
        rw [lcg_at_cost] at this
        linarith
      · have hp1 : p₁ = p₂ + K₁ - 2 * T := by
          by_contra hne
          exact absurd (h1 (p₂ + K₁ - 2 * T)) (not_le.2 ((lcg_br_high hT h4).2 p₁ hne))
        rw [hp1]; linarith
    have e1 := ta_eqm_br hT hsum hu1 hu2 h1 h2
    have e2 := ta_eqm_br hT (by linarith) hu2 hu1 h2 h1
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have h := (lcg_br_interior (K := K₁) (c := c) (q := c + (K₁ + 2 * K₂) / 3) hT
        (by linarith) (by linarith)).2.1 x
      rwa [show (c + (K₁ + 2 * K₂) / 3 + K₁ + c) / 2 = c + (2 * K₁ + K₂) / 3 by ring] at h
    · have h := (lcg_br_interior (K := K₂) (c := c) (q := c + (2 * K₁ + K₂) / 3) hT
        (by linarith) (by linarith)).2.1 x
      rwa [show (c + (2 * K₁ + K₂) / 3 + K₂ + c) / 2 = c + (K₁ + 2 * K₂) / 3 by ring] at h

open TIO.ProductDifferentiation in
/-- Firm 1's profit in Exercise 10.7 (Tirole, p. 404): firms at the two extremes of the city,
linear transport cost `t`, unit cost `c`, covered market, and quality bonuses `q₁`, `q₂` (`Δs̄` for
an adopter, `0` otherwise). A consumer at `x` buys from firm 1 iff
`(s̄ + q₁) − p₁ − tx ≥ (s̄ + q₂) − p₂ − t(1 − x)`, i.e. iff the generalized cost with the
quality-adjusted price `p₁ − q₁` is lowest at firm 1. -/
noncomputable def taQProfit₁ (t c q₁ q₂ p₁ p₂ : ℝ) : ℝ :=
  (p₁ - c) * coveredDemand (linCost t (p₁ - q₁) 0) (linCost t (p₂ - q₂) 1)

open TIO.ProductDifferentiation in
/-- Firm 2's profit in Exercise 10.7 (own price first). -/
noncomputable def taQProfit₂ (t c q₁ q₂ p₂ p₁ : ℝ) : ℝ :=
  (p₂ - c) * coveredDemand (linCost t (p₂ - q₂) 1) (linCost t (p₁ - q₁) 0)

open TIO.ProductDifferentiation in
/-- Linear costs, stores at the extremes: the covered-market demands are
`clamp((Q − P + t)/2t)` and `clamp((P − Q + t)/2t)` (from Ch 7). -/
theorem ta_lin_demand {t : ℝ} (ht : 0 < t) (P Q : ℝ) :
    coveredDemand (linCost t P 0) (linCost t Q 1) = clamp01 ((Q - P + t) / (2 * t)) ∧
      coveredDemand (linCost t Q 1) (linCost t P 0) = clamp01 ((P - Q + t) / (2 * t)) := by
  obtain ⟨e1, e2⟩ := claim_7_1_a_remark t P Q
  have d1 := lc_demand₁ ht (a := 0) (b := 0) (by norm_num) P Q
  have d2 := lc_demand₂ ht (a := 0) (b := 0) (by norm_num) P Q
  rw [sub_zero] at d1 d2
  rw [e1, e2, d1, d2, lc_xq_zero ht]
  refine ⟨rfl, ?_⟩
  congr 1
  field_simp
  ring

open TIO.ProductDifferentiation in
/-- **Answer 10.7, the demands** (Tirole, p. 417): with quality bonuses the profits are Ch 7's
covered-market profits with `K₁ = t + q₁ − q₂`, `K₂ = t + q₂ − q₁`; in particular, with only
firm 1 adopted, `D₁ = (t + Δs̄ + p₂ − p₁)/2t` and `D₂ = (t − Δs̄ + p₁ − p₂)/2t` (clamped). -/
theorem answer_10_7_demand {t : ℝ} (ht : 0 < t) (c q₁ q₂ : ℝ) :
    taQProfit₁ t c q₁ q₂ = lcgProfit t (t + q₁ - q₂) c ∧
      taQProfit₂ t c q₁ q₂ = lcgProfit t (t + q₂ - q₁) c := by
  refine ⟨funext fun p₁ => funext fun p₂ => ?_, funext fun p₂ => funext fun p₁ => ?_⟩
  · rw [taQProfit₁, (ta_lin_demand ht (p₁ - q₁) (p₂ - q₂)).1, lcgProfit]
    congr 2
    ring
  · rw [taQProfit₂, (ta_lin_demand ht (p₁ - q₁) (p₂ - q₂)).2, lcgProfit]
    congr 2
    ring

open TIO.ShortRunPriceCompetition in
/-- **Exercise 10.7, the price equilibria** (Tirole, p. 404; Answer p. 417). On the whole region
`0 ≤ Δs̄`, `Δs̄/3 < t`: with no adopter or two adopters the unique Nash equilibrium is Ch 7's
`p₁ = p₂ = c + t`; with only firm 1 adopted it is `p₁ = c + t + Δs̄/3`, `p₂ = c + t − Δs̄/3`. -/
theorem exercise_10_7_eqm {t c Δ : ℝ} (ht : 0 < t) (hΔ0 : 0 ≤ Δ) (hΔ : Δ / 3 < t) :
    (∀ p₁ p₂, IsNashPair (taQProfit₁ t c 0 0) (taQProfit₂ t c 0 0) p₁ p₂ ↔
      p₁ = c + t ∧ p₂ = c + t) ∧
      (∀ p₁ p₂, IsNashPair (taQProfit₁ t c Δ Δ) (taQProfit₂ t c Δ Δ) p₁ p₂ ↔
        p₁ = c + t ∧ p₂ = c + t) ∧
      ∀ p₁ p₂, IsNashPair (taQProfit₁ t c Δ 0) (taQProfit₂ t c Δ 0) p₁ p₂ ↔
        p₁ = c + t + Δ / 3 ∧ p₂ = c + t - Δ / 3 := by
  refine ⟨fun p₁ p₂ => ?_, fun p₁ p₂ => ?_, fun p₁ p₂ => ?_⟩
  · rw [(answer_10_7_demand ht c 0 0).1, (answer_10_7_demand ht c 0 0).2,
      ta_lcg_nash_iff ht (by linarith) (by linarith) (by ring)]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · rw [(answer_10_7_demand ht c Δ Δ).1, (answer_10_7_demand ht c Δ Δ).2,
      ta_lcg_nash_iff ht (by linarith) (by linarith) (by ring)]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · rw [(answer_10_7_demand ht c Δ 0).1, (answer_10_7_demand ht c Δ 0).2,
      ta_lcg_nash_iff ht (by linarith) (by linarith) (by ring)]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

open TIO.ProductDifferentiation in
/-- **Exercise 10.7, the equilibrium profits** (Tirole, p. 404; Answer p. 417): `t/2` each with
no adopter or two adopters (as in Ch 7); `Π¹ = (t + Δs̄/3)²/2t` and `Π² = (t − Δs̄/3)²/2t`
with only firm 1 adopted. -/
theorem exercise_10_7_profits {t c Δ : ℝ} (ht : 0 < t) (hΔ0 : 0 ≤ Δ) (hΔ : Δ / 3 < t) :
    taQProfit₁ t c 0 0 (c + t) (c + t) = t / 2 ∧ taQProfit₂ t c 0 0 (c + t) (c + t) = t / 2 ∧
      taQProfit₁ t c Δ Δ (c + t) (c + t) = t / 2 ∧ taQProfit₂ t c Δ Δ (c + t) (c + t) = t / 2 ∧
      taQProfit₁ t c Δ 0 (c + t + Δ / 3) (c + t - Δ / 3) = (t + Δ / 3) ^ 2 / (2 * t) ∧
      taQProfit₂ t c Δ 0 (c + t - Δ / 3) (c + t + Δ / 3) = (t - Δ / 3) ^ 2 / (2 * t) := by
  have e00 := answer_10_7_demand ht c 0 0
  have eΔΔ := answer_10_7_demand ht c Δ Δ
  have eΔ0 := answer_10_7_demand ht c Δ 0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e00.1, lcg_mid ht (by linarith) (by linarith)]; field_simp; ring
  · rw [e00.2, lcg_mid ht (by linarith) (by linarith)]; field_simp; ring
  · rw [eΔΔ.1, lcg_mid ht (by linarith) (by linarith)]; field_simp; ring
  · rw [eΔΔ.2, lcg_mid ht (by linarith) (by linarith)]; field_simp; ring
  · rw [eΔ0.1, lcg_mid ht (by linarith) (by linarith)]; field_simp; ring
  · rw [eΔ0.2, lcg_mid ht (by linarith) (by linarith)]; field_simp; ring

/-- **Exercise 10.7, industry profit** (Tirole, p. 404). Industry flow profit is `t` with no
adopter or two adopters and `t + (Δs̄)²/9t` with one: it is independent of the number of
adopters up to a term of second order in `Δs̄`. -/
theorem exercise_10_7 {t c Δ : ℝ} (ht : 0 < t) (hΔ0 : 0 ≤ Δ) (hΔ : Δ / 3 < t) :
    taQProfit₁ t c 0 0 (c + t) (c + t) + taQProfit₂ t c 0 0 (c + t) (c + t) = t ∧
      taQProfit₁ t c Δ Δ (c + t) (c + t) + taQProfit₂ t c Δ Δ (c + t) (c + t) = t ∧
      taQProfit₁ t c Δ 0 (c + t + Δ / 3) (c + t - Δ / 3) +
        taQProfit₂ t c Δ 0 (c + t - Δ / 3) (c + t + Δ / 3) = t + Δ ^ 2 / (9 * t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := exercise_10_7_profits (c := c) ht hΔ0 hΔ
  refine ⟨by rw [h1, h2]; ring, by rw [h3, h4]; ring, ?_⟩
  rw [h5, h6]; field_simp; ring

/-- **Answer 10.7, misprint** (Tirole, p. 417). The Answer prints `Π¹ + Π² = t + (Δs̄)²/3t`; the
true sum is `t + (Δs̄)²/9t` (`exercise_10_7`). At `t = Δs̄ = 1`, `c = 0` the printed value
`4/3` is wrong (the sum is `10/9`). -/
theorem answer_10_7_printed_false :
    taQProfit₁ 1 0 1 0 (0 + 1 + 1 / 3) (0 + 1 - 1 / 3) +
      taQProfit₂ 1 0 1 0 (0 + 1 - 1 / 3) (0 + 1 + 1 / 3) ≠ 1 + 1 ^ 2 / (3 * 1) := by
  rw [(exercise_10_7 (t := 1) (c := 0) (Δ := 1) one_pos zero_le_one (by norm_num)).2.2]
  norm_num

/-- The location model's one-period gain of the sole adopter, `a = Π¹ − t/2`. -/
noncomputable def taGainLead (t Δ : ℝ) : ℝ := Δ / 3 + Δ ^ 2 / (18 * t)

/-- The location model's one-period loss of the preempted firm, `b = t/2 − Π²`. -/
noncomputable def taLossFollow (t Δ : ℝ) : ℝ := Δ / 3 - Δ ^ 2 / (18 * t)

/-- **Exercise 10.7, the flows** (Tirole, p. 404). The location model is §10.5.2's adoption
game with `Π = t/2`, leader gain `a = Δs̄/3 + (Δs̄)²/18t` and follower loss
`b = Δs̄/3 − (Δs̄)²/18t`: the game's flows in each adoption state are the equilibrium profits of
`exercise_10_7_profits`. To first order `a = b = Δs̄/3` (Tirole's "1"); the second-order terms
differ. -/
theorem exercise_10_7_flows {t Δ : ℝ} (ht : 0 < t) (k : ℕ) :
    taFlow (t / 2) (taGainLead t Δ) (taLossFollow t Δ) none none k = t / 2 ∧
      taFlow (t / 2) (taGainLead t Δ) (taLossFollow t Δ) (some 0) (some 0) k = t / 2 ∧
      taFlow (t / 2) (taGainLead t Δ) (taLossFollow t Δ) (some 0) none k =
        (t + Δ / 3) ^ 2 / (2 * t) ∧
      taFlow (t / 2) (taGainLead t Δ) (taLossFollow t Δ) none (some 0) k =
        (t - Δ / 3) ^ 2 / (2 * t) := by
  have h1 : taInd (some 0) k = 1 := by simp [taInd_some]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [taFlow, taInd_none, h1, taGainLead, taLossFollow] <;> field_simp <;> ring

/-- **Answer 10.7, the follower's incentive** (Tirole, p. 417). In the follower's subgame of
the location model, following at once rather than never raises the follower's payoff by exactly
`((1 + r)/r)(t/2 − (t − Δs̄/3)²/2t) − C = ((1 + r)/r)(Δs̄/3 − (Δs̄)²/18t) − C`, which is
`≃ ((1 + r)/r)Δs̄/3 − C` only to first order. -/
theorem answer_10_7_follow {t Δ r : ℝ} (ht : 0 < t) (hr : 0 < r) (C : ℝ) :
    taPay (taDelta r) (t / 2) (taGainLead t Δ) (taLossFollow t Δ) C (some 0) (some 0) -
        taPay (taDelta r) (t / 2) (taGainLead t Δ) (taLossFollow t Δ) C none (some 0) =
        (1 + r) / r * (t / 2 - (t - Δ / 3) ^ 2 / (2 * t)) - C ∧
      (1 + r) / r * (t / 2 - (t - Δ / 3) ^ 2 / (2 * t)) - C =
        (1 + r) / r * (Δ / 3 - Δ ^ 2 / (18 * t)) - C := by
  have h0 := (ta_delta_pos hr).le
  have h1 := ta_delta_lt_one hr
  refine ⟨?_, by field_simp; ring⟩
  rw [ta_pay_follow h0 h1, ta_pay_follow h0 h1, taW_some_zero, ta_div_one_sub hr,
    ta_div_one_sub hr]
  simp only [taW, Option.elim, taLossFollow]
  field_simp
  ring

/-- **Answer 10.7, the printed sufficient condition fails** (Tirole, pp. 404, 417). "On the
assumption made in the exercise [`Δs̄/3 < t`, `C < Δs̄(1 + r)/3r`], this increase is positive"
is true only to first order: at `t = Δs̄ = r = 1`, `C = 3/5` both assumptions hold but the
follower's exact incentive is `5/9 − 3/5 < 0`, so the follower never follows. -/
theorem answer_10_7_follow_printed_false :
    (1 : ℝ) / 3 < 1 ∧ (3 / 5 : ℝ) < 1 * (1 + 1) / (3 * 1) ∧
      (1 + 1) / 1 * (1 / 3 - 1 ^ 2 / (18 * 1)) - 3 / 5 < (0 : ℝ) ∧
      ∀ s, s ≠ some 0 →
        taPay (taDelta 1) (1 / 2) (taGainLead 1 1) (taLossFollow 1 1) (3 / 5) (some 0) (some 0) <
          taPay (taDelta 1) (1 / 2) (taGainLead 1 1) (taLossFollow 1 1) (3 / 5) s (some 0) := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun s hs => ?_⟩
  have h0 := (ta_delta_pos one_pos).le
  have h1 := ta_delta_lt_one one_pos
  rw [ta_pay_follow h0 h1, ta_pay_follow h0 h1, taW_some_zero]
  simp only [ta_div_one_sub one_pos]
  have hw := taW_lt_one h0 h1 hs
  have hK : taLossFollow 1 1 * (1 + 1) / 1 - 3 / 5 < 0 := by norm_num [taLossFollow]
  nlinarith

/-- **Exercise 10.7, the late-adoption paradigm** (Tirole, p. 404), precise version. In the
location model's adoption game, the preemptive profile is subgame perfect when
`C < b(1 + r)/r`; the delayed-joint-adoption profile is subgame perfect when
`a < C < b(1 + r)/r` and is not when `C < a` (`a`, `b` as in `exercise_10_7_flows`). -/
theorem exercise_10_7_paradigm {t Δ r C : ℝ} (hr : 0 < r) :
    (C < taLossFollow t Δ * (1 + r) / r →
      TaSymSPE (taDelta r) (t / 2) (taGainLead t Δ) (taLossFollow t Δ) C taPreempt) ∧
      (taGainLead t Δ < C → C < taLossFollow t Δ * (1 + r) / r →
        TaSymSPE (taDelta r) (t / 2) (taGainLead t Δ) (taLossFollow t Δ) C taDelay) ∧
      (C < taGainLead t Δ →
        ¬ TaSymSPE (taDelta r) (t / 2) (taGainLead t Δ) (taLossFollow t Δ) C taDelay) :=
  ⟨fun h => (ta_preempt_spe hr _ _ _ _ h).1, fun ha h => (ta_delay_spe hr _ _ _ _ ha h).1,
    fun h => ta_delay_not_spe hr _ _ _ _ h⟩

/-- **Exercise 10.7, instances.** At `t = Δs̄ = r = 1` (so `Δs̄/3 < t`): with `C = 1/2` the
exercise's assumption holds and the delayed-adoption profile is subgame perfect; with
`C = 1/10` the exercise's assumption also holds but the delayed-adoption profile is not subgame
perfect (`C` is below the leader's one-period gain `7/18`, a condition the exercise omits). -/
theorem exercise_10_7_paradigm_instance :
    (1 / 2 : ℝ) < 1 * (1 + 1) / (3 * 1) ∧
      TaSymSPE (taDelta 1) (1 / 2) (taGainLead 1 1) (taLossFollow 1 1) (1 / 2) taDelay ∧
      (1 / 10 : ℝ) < 1 * (1 + 1) / (3 * 1) ∧
      ¬ TaSymSPE (taDelta 1) (1 / 2) (taGainLead 1 1) (taLossFollow 1 1) (1 / 10) taDelay := by
  refine ⟨by norm_num, (exercise_10_7_paradigm one_pos).2.1 (by norm_num [taGainLead])
    (by norm_num [taLossFollow]), by norm_num,
    (exercise_10_7_paradigm one_pos).2.2 (by norm_num [taGainLead])⟩

/-- **Exercise 10.7, proprietary innovation** (Tirole, p. 404). If only one firm could adopt,
then under the exercise's assumption `C < Δs̄(1 + r)/3r` (with `Δs̄ > 0`) adopting at date `0` is
the unique optimum: the innovation would be adopted instantaneously. -/
theorem exercise_10_7_proprietary {t Δ r C : ℝ} (ht : 0 < t) (hΔ : 0 < Δ) (hr : 0 < r)
    (hC : C < Δ * (1 + r) / (3 * r)) (s : Option ℕ) (hs : s ≠ some 0) :
    taPay (taDelta r) (t / 2) (taGainLead t Δ) (taLossFollow t Δ) C s none <
      taPay (taDelta r) (t / 2) (taGainLead t Δ) (taLossFollow t Δ) C (some 0) none := by
  have h0 := (ta_delta_pos hr).le
  have h1 := ta_delta_lt_one hr
  rw [ta_pay_sole h0 h1, ta_pay_sole h0 h1, taW_some_zero]
  simp only [ta_div_one_sub hr]
  have hK : 0 < taGainLead t Δ * (1 + r) / r - C := by
    have e : taGainLead t Δ * (1 + r) / r = Δ * (1 + r) / (3 * r) +
        Δ ^ 2 / (18 * t) * (1 + r) / r := by
      unfold taGainLead; field_simp
    have : 0 < Δ ^ 2 / (18 * t) * (1 + r) / r := by positivity
    linarith
  have := taW_lt_one h0 h1 hs
  nlinarith

/-! ### Exercise 10.8: incumbent and entrant (p. 404, Answer p. 418) -/

/-- **Exercise 10.8 (i)** (Tirole, p. 404; Answer p. 418). `Π₁ᵈ + Π₂ᵈ ≤ Π₁ᵐ` is the efficiency
effect (§10.1.4's (10.1), `EfficiencyEffect`): the incumbent's flow gain from adopting first
rather than being preempted, `Π₁ᵐ − Π₁ᵈ`, is at least the entrant's, `Π₂ᵈ − 0`. The other
assumptions say that each firm's follower gain is positive (`Πᵈ − Π₁ᵈ > 0`, `Πᵈ − 0 > 0` when
`Π₁ᵈ ≥ 0`) and that the entrant loses when the incumbent follows (`Πᵈ < Π₂ᵈ`); that the new
technology is superior to the incumbent's initial one is an interpretation (verbal). -/
theorem exercise_10_8_i {Pm1 Pd1 Pd2 Pd : ℝ} (h1 : Pd1 < Pd) (h2 : Pd < Pd2) :
    (EfficiencyEffect Pm1 Pd1 Pd2 ↔ Pd2 - 0 ≤ Pm1 - Pd1) ∧ 0 < Pd - Pd1 ∧
      (0 ≤ Pd1 → 0 < Pd - 0) ∧ Pd - Pd2 < 0 := by
  refine ⟨?_, by linarith, fun h => by linarith, by linarith⟩
  unfold EfficiencyEffect; constructor <;> intro h <;> linarith

/-- The follower's payoff (Tirole, p. 404): after the leader adopts at `t`, a follower earning
`pre` before and `Πᵈ` after its own adoption at `T ≥ t` gets the present value of `pre` from `t`
on plus `L(T) = [(Πᵈ − pre)/r − C(T)]e^{−rT}`, the leader-type payoff of Figure 10.1 with
`V = (Πᵈ − pre)/r`; its optimal following date maximises that `L`. -/
theorem ta_follower_pay {r : ℝ} (hr : 0 < r) (pre Pd : ℝ) (C : ℝ → ℝ) (t T : ℝ) :
    pvFlow r t T pre + pvTail r T Pd - C T * Real.exp (-r * T) =
      pvTail r t pre + taLeader r ((Pd - pre) / r) C T := by
  rw [pvFlow_eq hr.ne', pvTail_eq hr, pvTail_eq hr, taLeader]
  field_simp
  ring

/-- **Exercise 10.8 (ii)** (Tirole, p. 404; Answer p. 418). The optimal following dates solve
`rC(T₁ᶠ) + |C'(T₁ᶠ)| = Πᵈ − Π₁ᵈ` (incumbent) and `rC(T₂ᶠ) + |C'(T₂ᶠ)| = Πᵈ` (entrant); each is the
strict global maximiser of the follower's gain (`ta_follower_pay`). The entrant is a "faster
second": `T₂ᶠ < T₁ᶠ` when `Π₁ᵈ > 0` (the incumbent already makes a profit before adopting), and
`T₂ᶠ ≤ T₁ᶠ` when `Π₁ᵈ ≥ 0`. Existence of the dates is `claim_10_5_d` with `V = (Πᵈ − pre)/r`. -/
theorem exercise_10_8_ii {r : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') (hr : 0 < r)
    {Pd Pd1 T1 T2 : ℝ} (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2)
    (h1 : r * C T1 + |C' T1| = Pd - Pd1) (h2 : r * C T2 + |C' T2| = Pd) :
    (∀ T, 0 ≤ T → T ≠ T1 →
      taLeader r ((Pd - Pd1) / r) C T < taLeader r ((Pd - Pd1) / r) C T1) ∧
      (∀ T, 0 ≤ T → T ≠ T2 → taLeader r ((Pd - 0) / r) C T < taLeader r ((Pd - 0) / r) C T2) ∧
      (0 < Pd1 → T2 < T1) ∧ (0 ≤ Pd1 → T2 ≤ T1) := by
  have habs : ∀ s, 0 ≤ s → |C' s| = -C' s := fun s hs => abs_of_neg (h.neg s hs)
  have hφ : ∀ g T, 0 ≤ T → taPhi r (g / r) C C' T = r * C T + |C' T| - g := by
    intro g T hT
    rw [habs T hT, taPhi]
    field_simp
    ring
  have r1 : taPhi r ((Pd - Pd1) / r) C C' T1 = 0 := by rw [hφ _ _ hT1, h1]; ring
  have r2 : taPhi r ((Pd - 0) / r) C C' T2 = 0 := by rw [hφ _ _ hT2, h2]; ring
  have r21 : taPhi r ((Pd - 0) / r) C C' T1 = -Pd1 := by rw [hφ _ _ hT1, h1]; ring
  have key : ∀ T, 0 ≤ T → taPhi r ((Pd - 0) / r) C C' T ≤ taPhi r ((Pd - 0) / r) C C' T1 →
      T1 ≤ T := by
    intro T hT hle
    by_contra hlt
    push Not at hlt
    have := ta_phi_anti (V := (Pd - 0) / r) h hr (Set.mem_Ici.2 hT) (Set.mem_Ici.2 hT1) hlt
    linarith
  refine ⟨ta_max_of_root h hr hT1 r1, ta_max_of_root h hr hT2 r2, fun hP => ?_, fun hP => ?_⟩
  · rcases lt_or_ge T2 T1 with hlt | hge
    · exact hlt
    · rcases hge.lt_or_eq with hlt | heq
      · have := ta_phi_anti (V := (Pd - 0) / r) h hr (Set.mem_Ici.2 hT1) (Set.mem_Ici.2 hT2) hlt
        linarith
      · rw [heq] at r21; linarith
  · by_contra hlt
    push Not at hlt
    have := ta_phi_anti (V := (Pd - 0) / r) h hr (Set.mem_Ici.2 hT1) (Set.mem_Ici.2 hT2) hlt
    linarith

/-- **Exercise 10.8 (ii), strictness needs `Π₁ᵈ > 0`.** If `Π₁ᵈ = 0` the two following
conditions coincide and the incumbent follows at the same date as the entrant. -/
theorem exercise_10_8_ii_weak {r : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') (hr : 0 < r)
    {Pd T1 T2 : ℝ} (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2)
    (h1 : r * C T1 + |C' T1| = Pd - 0) (h2 : r * C T2 + |C' T2| = Pd) : T1 = T2 := by
  have hle := (exercise_10_8_ii h hr hT1 hT2 h1 h2).2.2.2 le_rfl
  have hge := (exercise_10_8_ii h hr hT2 hT1 (by rw [h2]; ring) (by rw [h1]; ring)).2.2.2 le_rfl
  linarith

/-- **Exercise 10.8 (ii), an instance.** With `C(t) = e^{−t}`, `r = 1`, `Πᵈ = 1`, `Π₁ᵈ = 1/2`
the following conditions hold at `T₁ᶠ = ln 4` and `T₂ᶠ = ln 2 < ln 4`. -/
theorem exercise_10_8_ii_instance :
    TaCost (fun t => 1 * Real.exp (-1 * t)) (fun t => -1 * 1 * Real.exp (-1 * t)) ∧
      1 * (1 * Real.exp (-1 * Real.log 4)) + |-1 * 1 * Real.exp (-1 * Real.log 4)| = 1 - 1 / 2 ∧
      1 * (1 * Real.exp (-1 * Real.log 2)) + |-1 * 1 * Real.exp (-1 * Real.log 2)| = 1 ∧
      Real.log 2 < Real.log 4 := by
  have e : ∀ x : ℝ, 0 < x → Real.exp (-1 * Real.log x) = x⁻¹ := fun x hx => by
    rw [neg_one_mul, Real.exp_neg, Real.exp_log hx]
  refine ⟨ta_exp_cost one_pos one_pos, ?_, ?_, Real.log_lt_log (by norm_num) (by norm_num)⟩
  · rw [e 4 (by norm_num)]; norm_num [abs_of_neg]
  · rw [e 2 (by norm_num)]; norm_num [abs_of_neg]

/-! #### Exercise 10.8 (iv): leader and follower payoffs before `T₂ᶠ` -/

/-- The incumbent's leader payoff (Tirole, Exercise 10.8, p. 404): it earns `Π₀ᵐ` up to its
adoption date `t`, `Π₁ᵐ` until the entrant follows at `T₂ᶠ ≥ t`, and `Πᵈ` thereafter, and pays
`C(t)` at `t` (all discounted to date `0`). -/
noncomputable def ta8L₁ (r P0m P1m Pd : ℝ) (C : ℝ → ℝ) (T2 t : ℝ) : ℝ :=
  pvFlow r 0 t P0m + pvFlow r t T2 P1m + pvTail r T2 Pd - C t * Real.exp (-r * t)

/-- The incumbent's follower payoff when the entrant adopts at `t ≤ T₁ᶠ`: `Π₀ᵐ` up to `t`,
`Π₁ᵈ` until it follows at `T₁ᶠ`, `Πᵈ` thereafter, minus the discounted cost `C(T₁ᶠ)`. -/
noncomputable def ta8F₁ (r P0m Pd1 Pd : ℝ) (C : ℝ → ℝ) (T1 t : ℝ) : ℝ :=
  pvFlow r 0 t P0m + pvFlow r t T1 Pd1 + pvTail r T1 Pd - C T1 * Real.exp (-r * T1)

/-- The entrant's leader payoff: `0` up to `t`, `Π₂ᵈ` until the incumbent follows at `T₁ᶠ`,
`Πᵈ` thereafter, minus `C(t)` at `t`. -/
noncomputable def ta8L₂ (r Pd2 Pd : ℝ) (C : ℝ → ℝ) (T1 t : ℝ) : ℝ :=
  pvFlow r t T1 Pd2 + pvTail r T1 Pd - C t * Real.exp (-r * t)

/-- The entrant's follower payoff when the incumbent adopts at any `t ≤ T₂ᶠ`: `0` up to `T₂ᶠ`,
then `Πᵈ`, minus `C(T₂ᶠ)` (independent of `t`). -/
noncomputable def ta8F₂ (r Pd : ℝ) (C : ℝ → ℝ) (T2 : ℝ) : ℝ :=
  pvTail r T2 Pd - C T2 * Real.exp (-r * T2)

theorem ta8_phi1_eq {r : ℝ} (hr : 0 < r) (P0m P1m Pd1 Pd : ℝ) (C : ℝ → ℝ) (T1 T2 t : ℝ) :
    ta8L₁ r P0m P1m Pd C T2 t - ta8F₁ r P0m Pd1 Pd C T1 t =
      P1m * (Real.exp (-r * t) - Real.exp (-r * T2)) / r + Pd * Real.exp (-r * T2) / r -
        C t * Real.exp (-r * t) - (Pd1 * (Real.exp (-r * t) - Real.exp (-r * T1)) / r +
          Pd * Real.exp (-r * T1) / r - C T1 * Real.exp (-r * T1)) := by
  unfold ta8L₁ ta8F₁
  simp only [pvFlow_eq hr.ne', pvTail_eq hr]
  ring

theorem ta8_phi2_eq {r : ℝ} (hr : 0 < r) (Pd2 Pd : ℝ) (C : ℝ → ℝ) (T1 T2 t : ℝ) :
    ta8L₂ r Pd2 Pd C T1 t - ta8F₂ r Pd C T2 =
      Pd2 * (Real.exp (-r * t) - Real.exp (-r * T1)) / r + Pd * Real.exp (-r * T1) / r -
        C t * Real.exp (-r * t) - (Pd * Real.exp (-r * T2) / r - C T2 * Real.exp (-r * T2)) := by
  unfold ta8L₂ ta8F₂
  rw [pvFlow_eq hr.ne', pvTail_eq hr, pvTail_eq hr]

theorem ta8_phi1_cont {r : ℝ} (hr : 0 < r) {C C' : ℝ → ℝ} (h : TaCost C C')
    (P0m P1m Pd1 Pd T1 T2 : ℝ) :
    ContinuousOn (fun t => ta8L₁ r P0m P1m Pd C T2 t - ta8F₁ r P0m Pd1 Pd C T1 t)
      (Set.Ici 0) := by
  simp only [ta8_phi1_eq hr]
  have he : Continuous fun t : ℝ => Real.exp (-r * t) := by fun_prop
  exact ((((continuousOn_const.mul (he.continuousOn.sub continuousOn_const)).div_const r).add
    continuousOn_const).sub ((ta_cost_cont h).mul he.continuousOn)).sub
    ((((continuousOn_const.mul (he.continuousOn.sub continuousOn_const)).div_const r).add
    continuousOn_const).sub continuousOn_const)

theorem ta8_phi2_cont {r : ℝ} (hr : 0 < r) {C C' : ℝ → ℝ} (h : TaCost C C')
    (Pd2 Pd T1 T2 : ℝ) :
    ContinuousOn (fun t => ta8L₂ r Pd2 Pd C T1 t - ta8F₂ r Pd C T2) (Set.Ici 0) := by
  simp only [ta8_phi2_eq hr]
  have he : Continuous fun t : ℝ => Real.exp (-r * t) := by fun_prop
  exact ((((continuousOn_const.mul (he.continuousOn.sub continuousOn_const)).div_const r).add
    continuousOn_const).sub ((ta_cost_cont h).mul he.continuousOn)).sub continuousOn_const

/-- A function continuous on `t ≥ 0`, negative at `0` and positive at `s > 0` vanishes strictly
between `0` and `s`. -/
theorem ta8_ivt {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) (h0 : f 0 < 0) {s : ℝ}
    (hs : 0 ≤ s) (hfs : 0 < f s) : ∃ t, 0 < t ∧ t < s ∧ f t = 0 := by
  obtain ⟨t, ht, hft⟩ := intermediate_value_Ioo hs (hf.mono Set.Icc_subset_Ici_self)
    (Set.mem_Ioo.2 ⟨h0, hfs⟩)
  exact ⟨t, ht.1, ht.2, hft⟩

/-- **Exercise 10.8 (iv), the decomposition** (Tirole, p. 404; Answer p. 418). Up to `T₂ᶠ`, the
incumbent's gain from leading exceeds the entrant's by
`(Π₁ᵐ − Π₁ᵈ − Π₂ᵈ)(e^{−rt} − e^{−rT₂ᶠ})/r − Δ`, with `Δ = [G₁(T₁ᶠ) − G₁(T₂ᶠ)] +
(Π₂ᵈ − Πᵈ)(e^{−rT₂ᶠ} − e^{−rT₁ᶠ})/r`, where `G₁` is the incumbent's follower gain
(`ta_follower_pay`, maximised at `T₁ᶠ`). The efficiency effect makes the first term `≥ 0`;
`Δ ≥ 0` always, and `Δ > 0` when `Π₁ᵈ > 0` (then `T₂ᶠ < T₁ᶠ`, Exercise 10.8 (ii)). -/
theorem exercise_10_8_iv_gap {r : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') (hr : 0 < r)
    {P0m P1m Pd Pd1 Pd2 T1 T2 : ℝ} (hd2 : Pd < Pd2) (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2)
    (h1 : r * C T1 + |C' T1| = Pd - Pd1) (h2 : r * C T2 + |C' T2| = Pd) :
    (∀ t, (ta8L₁ r P0m P1m Pd C T2 t - ta8F₁ r P0m Pd1 Pd C T1 t) -
        (ta8L₂ r Pd2 Pd C T1 t - ta8F₂ r Pd C T2) =
      (P1m - Pd1 - Pd2) * (Real.exp (-r * t) - Real.exp (-r * T2)) / r -
        ((taLeader r ((Pd - Pd1) / r) C T1 - taLeader r ((Pd - Pd1) / r) C T2) +
          (Pd2 - Pd) * (Real.exp (-r * T2) - Real.exp (-r * T1)) / r)) ∧
      (0 ≤ Pd1 → 0 ≤ (taLeader r ((Pd - Pd1) / r) C T1 - taLeader r ((Pd - Pd1) / r) C T2) +
          (Pd2 - Pd) * (Real.exp (-r * T2) - Real.exp (-r * T1)) / r) ∧
      (0 < Pd1 → 0 < (taLeader r ((Pd - Pd1) / r) C T1 - taLeader r ((Pd - Pd1) / r) C T2) +
          (Pd2 - Pd) * (Real.exp (-r * T2) - Real.exp (-r * T1)) / r) := by
  have hii := exercise_10_8_ii h hr hT1 hT2 h1 h2
  have hG : taLeader r ((Pd - Pd1) / r) C T2 ≤ taLeader r ((Pd - Pd1) / r) C T1 := by
    rcases eq_or_ne T2 T1 with he | hne
    · rw [he]
    · exact (hii.1 T2 hT2 hne).le
  refine ⟨fun t => ?_, fun hP => ?_, fun hP => ?_⟩
  · rw [ta8_phi1_eq hr, ta8_phi2_eq hr, taLeader, taLeader]
    field_simp
    ring
  · have hle := hii.2.2.2 hP
    have : Real.exp (-r * T1) ≤ Real.exp (-r * T2) := Real.exp_le_exp.2 (by nlinarith)
    have : 0 ≤ (Pd2 - Pd) * (Real.exp (-r * T2) - Real.exp (-r * T1)) / r :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hr.le
    linarith
  · have hlt := hii.2.2.1 hP
    have : Real.exp (-r * T1) < Real.exp (-r * T2) := pp_exp_lt hr hlt
    have : 0 < (Pd2 - Pd) * (Real.exp (-r * T2) - Real.exp (-r * T1)) / r :=
      div_pos (mul_pos (by linarith) (by linarith)) hr
    linarith

/-- **Exercise 10.8 (iv) as printed is false** (Tirole, p. 404; Answer p. 418): under the
stated assumptions with `Π₁ᵈ > 0` and the efficiency effect binding (`Π₁ᵈ + Π₂ᵈ = Π₁ᵐ`), the
entrant's gain from leading strictly exceeds the incumbent's at every date (`Δ > 0` in
`exercise_10_8_iv_gap`); at `T₂ᶠ` the entrant strictly gains from leading; and if no firm
wants to adopt at date `0`, then at every date `s ≤ T₂ᶠ` at which the incumbent would be
willing to lead, the entrant has already reached its own indifference date `t ∈ (0, s)`
(`L₂(t) = F₂(t)`): the entrant, not the incumbent, preempts. -/
theorem exercise_10_8_iv_entrant_first {r : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') (hr : 0 < r)
    {P0m P1m Pd Pd1 Pd2 T1 T2 : ℝ} (hd1 : 0 < Pd1) (hd2 : Pd < Pd2) (hbind : Pd1 + Pd2 = P1m)
    (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2)
    (h1 : r * C T1 + |C' T1| = Pd - Pd1) (h2 : r * C T2 + |C' T2| = Pd) :
    (∀ t, ta8L₁ r P0m P1m Pd C T2 t - ta8F₁ r P0m Pd1 Pd C T1 t <
        ta8L₂ r Pd2 Pd C T1 t - ta8F₂ r Pd C T2) ∧
      ta8F₂ r Pd C T2 < ta8L₂ r Pd2 Pd C T1 T2 ∧
      (ta8L₂ r Pd2 Pd C T1 0 < ta8F₂ r Pd C T2 →
        ∀ s, 0 ≤ s → s ≤ T2 → ta8F₁ r P0m Pd1 Pd C T1 s ≤ ta8L₁ r P0m P1m Pd C T2 s →
          ∃ t, 0 < t ∧ t < s ∧ ta8L₂ r Pd2 Pd C T1 t = ta8F₂ r Pd C T2) := by
  obtain ⟨hgap, -, hpos⟩ := exercise_10_8_iv_gap (P0m := P0m) (P1m := P1m) h hr hd2 hT1 hT2 h1 h2
  have hlt : ∀ t, ta8L₁ r P0m P1m Pd C T2 t - ta8F₁ r P0m Pd1 Pd C T1 t <
      ta8L₂ r Pd2 Pd C T1 t - ta8F₂ r Pd C T2 := by
    intro t
    have e := hgap t
    have := hpos hd1
    have hz : P1m - Pd1 - Pd2 = 0 := by linarith
    rw [hz, zero_mul, zero_div] at e
    linarith
  have hT : T2 < T1 := (exercise_10_8_ii h hr hT1 hT2 h1 h2).2.2.1 hd1
  have hF2 : ta8F₂ r Pd C T2 < ta8L₂ r Pd2 Pd C T1 T2 := by
    have e := ta8_phi2_eq hr Pd2 Pd C T1 T2 T2
    have : Real.exp (-r * T1) < Real.exp (-r * T2) := pp_exp_lt hr hT
    have : 0 < (Pd2 - Pd) * (Real.exp (-r * T2) - Real.exp (-r * T1)) / r :=
      div_pos (mul_pos (by linarith) (by linarith)) hr
    have e2 : Pd2 * (Real.exp (-r * T2) - Real.exp (-r * T1)) / r + Pd * Real.exp (-r * T1) / r -
        C T2 * Real.exp (-r * T2) - (Pd * Real.exp (-r * T2) / r - C T2 * Real.exp (-r * T2)) =
        (Pd2 - Pd) * (Real.exp (-r * T2) - Real.exp (-r * T1)) / r := by ring
    linarith
  refine ⟨hlt, hF2, fun h0 s hs _ hws => ?_⟩
  have hs2 := hlt s
  exact ta8_ivt (f := fun t => ta8L₂ r Pd2 Pd C T1 t - ta8F₂ r Pd C T2)
    (ta8_phi2_cont hr h Pd2 Pd T1 T2) (by linarith) hs (by linarith)
    |>.imp fun t ht => ⟨ht.1, ht.2.1, by linarith [ht.2.2]⟩

/-- **Exercise 10.8 (iv), the printed claim fails on an instance.** `r = 1`,
`C(t) = 4e^{−t}` (decreasing, convex, `TaCost`), `Π₀ᵐ = 1 < Π₁ᵐ = 4`, `Π₁ᵈ = 1 < Πᵈ = 2 <
Π₂ᵈ = 3`, `Π₁ᵈ + Π₂ᵈ = Π₁ᵐ` (the efficiency effect holds with equality): the following dates
are `T₁ᶠ = ln 8`, `T₂ᶠ = ln 4`; neither firm wants to adopt at date `0`; and the conclusions of
`exercise_10_8_iv_entrant_first` hold, so the entrant preempts the incumbent. -/
theorem exercise_10_8_iv_printed_false :
    TaCost (fun t => 4 * Real.exp (-1 * t)) (fun t => -1 * 4 * Real.exp (-1 * t)) ∧
      (1 : ℝ) < 4 ∧ (1 : ℝ) + 3 ≤ 4 ∧ (1 : ℝ) < 2 ∧ (2 : ℝ) < 3 ∧
      1 * (4 * Real.exp (-1 * Real.log 8)) + |-1 * 4 * Real.exp (-1 * Real.log 8)| = 2 - 1 ∧
      1 * (4 * Real.exp (-1 * Real.log 4)) + |-1 * 4 * Real.exp (-1 * Real.log 4)| = 2 ∧
      ta8L₁ 1 1 4 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 4) 0 <
        ta8F₁ 1 1 1 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 8) 0 ∧
      ta8L₂ 1 3 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 8) 0 <
        ta8F₂ 1 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 4) ∧
      (∀ t, ta8L₁ 1 1 4 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 4) t -
          ta8F₁ 1 1 1 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 8) t <
        ta8L₂ 1 3 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 8) t -
          ta8F₂ 1 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 4)) ∧
      ∀ s, 0 ≤ s → s ≤ Real.log 4 →
        ta8F₁ 1 1 1 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 8) s ≤
          ta8L₁ 1 1 4 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 4) s →
        ∃ t, 0 < t ∧ t < s ∧ ta8L₂ 1 3 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 8) t =
          ta8F₂ 1 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 4) := by
  have e : ∀ x : ℝ, 0 < x → Real.exp (-1 * Real.log x) = x⁻¹ := fun x hx => by
    rw [neg_one_mul, Real.exp_neg, Real.exp_log hx]
  have hC := ta_exp_cost (C0 := 4) (a := 1) (by norm_num) one_pos
  have h1 : 1 * (4 * Real.exp (-1 * Real.log 8)) + |-1 * 4 * Real.exp (-1 * Real.log 8)| =
      2 - 1 := by rw [e 8 (by norm_num)]; norm_num [abs_of_neg]
  have h2 : 1 * (4 * Real.exp (-1 * Real.log 4)) + |-1 * 4 * Real.exp (-1 * Real.log 4)| = 2 := by
    rw [e 4 (by norm_num)]; norm_num [abs_of_neg]
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hl8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have hm := exercise_10_8_iv_entrant_first (P0m := 1) hC one_pos one_pos
    (by norm_num : (2 : ℝ) < 3) (by norm_num : (1 : ℝ) + 3 = 4) hl8 hl4 h1 h2
  have h0L1 : ta8L₁ 1 1 4 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 4) 0 <
      ta8F₁ 1 1 1 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 8) 0 := by
    have := ta8_phi1_eq one_pos 1 4 1 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 8)
      (Real.log 4) 0
    simp only [neg_mul, one_mul, mul_zero, Real.exp_zero] at this
    rw [← neg_one_mul (Real.log 8), ← neg_one_mul (Real.log 4), e 8 (by norm_num),
      e 4 (by norm_num)] at this
    norm_num at this
    simp only [neg_mul, one_mul]
    linarith
  have h0L2 : ta8L₂ 1 3 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 8) 0 <
      ta8F₂ 1 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 4) := by
    have := ta8_phi2_eq one_pos 3 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 8)
      (Real.log 4) 0
    simp only [neg_mul, one_mul, mul_zero, Real.exp_zero] at this
    rw [← neg_one_mul (Real.log 8), ← neg_one_mul (Real.log 4), e 8 (by norm_num),
      e 4 (by norm_num)] at this
    norm_num at this
    simp only [neg_mul, one_mul]
    linarith
  exact ⟨hC, by norm_num, by norm_num, by norm_num, by norm_num, h1, h2, h0L1, h0L2, hm.1,
    hm.2.2 h0L2⟩

/-- **Exercise 10.8 (iv), corrected** (Tirole, p. 404; Answer p. 418). If the incumbent earns
nothing when preempted (`Π₁ᵈ = 0`, so `T₁ᶠ = T₂ᶠ` by `exercise_10_8_ii_weak`) and the efficiency
effect is strict (`Π₂ᵈ < Π₁ᵐ`), then at every date `t < T₂ᶠ` at which the entrant would be
willing to lead (`L₂(t) ≥ F₂`), the incumbent strictly gains from leading (`L₁(t) > F₁(t)`). In
particular at the entrant's indifference date `t₂ < T₂ᶠ` (`L₂(t₂) = F₂`, the Answer's "`T₂`") the
incumbent strictly prefers to adopt, and if no firm wants to adopt at date `0` the incumbent's
own indifference date `t₁ ∈ (0, t₂)` comes first: the incumbent preempts the entrant. -/
theorem exercise_10_8_iv {r : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') (hr : 0 < r)
    {P0m P1m Pd Pd2 T1 T2 : ℝ} (hd2 : Pd < Pd2) (heff : 0 + Pd2 < P1m)
    (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2)
    (h1 : r * C T1 + |C' T1| = Pd - 0) (h2 : r * C T2 + |C' T2| = Pd) :
    T1 = T2 ∧
      (∀ t, 0 ≤ t → t < T2 → ta8F₂ r Pd C T2 ≤ ta8L₂ r Pd2 Pd C T1 t →
        ta8F₁ r P0m 0 Pd C T1 t < ta8L₁ r P0m P1m Pd C T2 t) ∧
      (ta8L₁ r P0m P1m Pd C T2 0 < ta8F₁ r P0m 0 Pd C T1 0 →
        ∀ t₂, 0 ≤ t₂ → t₂ < T2 → ta8L₂ r Pd2 Pd C T1 t₂ = ta8F₂ r Pd C T2 →
          ∃ t₁, 0 < t₁ ∧ t₁ < t₂ ∧ ta8L₁ r P0m P1m Pd C T2 t₁ = ta8F₁ r P0m 0 Pd C T1 t₁) := by
  have hTT : T1 = T2 := exercise_10_8_ii_weak h hr hT1 hT2 h1 h2
  obtain ⟨hgap, -, -⟩ := exercise_10_8_iv_gap (P0m := P0m) (P1m := P1m) h hr hd2 hT1 hT2 h1 h2
  have hlead : ∀ t, 0 ≤ t → t < T2 → ta8F₂ r Pd C T2 ≤ ta8L₂ r Pd2 Pd C T1 t →
      ta8F₁ r P0m 0 Pd C T1 t < ta8L₁ r P0m P1m Pd C T2 t := by
    intro t _ ht hw
    have e := hgap t
    rw [hTT] at e
    simp only [sub_self, mul_zero, zero_div, add_zero, sub_zero] at e
    have : Real.exp (-r * T2) < Real.exp (-r * t) := pp_exp_lt hr ht
    have : 0 < (P1m - Pd2) * (Real.exp (-r * t) - Real.exp (-r * T2)) / r :=
      div_pos (mul_pos (by linarith) (by linarith)) hr
    rw [hTT] at hw ⊢
    linarith
  refine ⟨hTT, hlead, fun h0 t₂ ht₂ hlt heq => ?_⟩
  have hp := hlead t₂ ht₂ hlt heq.ge
  exact ta8_ivt (f := fun t => ta8L₁ r P0m P1m Pd C T2 t - ta8F₁ r P0m 0 Pd C T1 t)
    (ta8_phi1_cont hr h P0m P1m 0 Pd T1 T2) (by linarith) ht₂
    (by linarith) |>.imp fun t ht => ⟨ht.1, ht.2.1, by linarith [ht.2.2]⟩

/-- **Exercise 10.8 (iv), corrected: an instance.** `r = 1`, `C(t) = 4e^{−t}`, `Π₀ᵐ = 1`,
`Π₁ᵐ = 4`, `Π₁ᵈ = 0 < Πᵈ = 2 < Π₂ᵈ = 3` (strict efficiency effect `0 + 3 < 4`): both following
dates are `ln 4`, neither firm wants to adopt at date `0`, and the hypotheses of
`exercise_10_8_iv` hold. -/
theorem exercise_10_8_iv_instance :
    TaCost (fun t => 4 * Real.exp (-1 * t)) (fun t => -1 * 4 * Real.exp (-1 * t)) ∧
      (2 : ℝ) < 3 ∧ (0 : ℝ) + 3 < 4 ∧ (0 : ℝ) < 2 ∧
      1 * (4 * Real.exp (-1 * Real.log 4)) + |-1 * 4 * Real.exp (-1 * Real.log 4)| = 2 - 0 ∧
      ta8L₁ 1 1 4 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 4) 0 <
        ta8F₁ 1 1 0 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 4) 0 ∧
      ta8L₂ 1 3 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 4) 0 <
        ta8F₂ 1 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 4) := by
  have e : ∀ x : ℝ, 0 < x → Real.exp (-1 * Real.log x) = x⁻¹ := fun x hx => by
    rw [neg_one_mul, Real.exp_neg, Real.exp_log hx]
  refine ⟨ta_exp_cost (by norm_num) one_pos, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [e 4 (by norm_num)]; norm_num [abs_of_neg]
  · have := ta8_phi1_eq one_pos 1 4 0 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 4)
      (Real.log 4) 0
    simp only [neg_mul, one_mul, mul_zero, Real.exp_zero] at this
    rw [← neg_one_mul (Real.log 4), e 4 (by norm_num)] at this
    norm_num at this
    simp only [neg_mul, one_mul]
    linarith
  · have := ta8_phi2_eq one_pos 3 2 (fun t => 4 * Real.exp (-1 * t)) (Real.log 4)
      (Real.log 4) 0
    simp only [neg_mul, one_mul, mul_zero, Real.exp_zero] at this
    rw [← neg_one_mul (Real.log 4), e 4 (by norm_num)] at this
    norm_num at this
    simp only [neg_mul, one_mul]
    linarith

/-- Whether a firm with adoption date `a` (`none`: never) has adopted by date `s`. -/
noncomputable def taAdoptedR (a : Option ℝ) (s : ℝ) : Bool :=
  a.elim false (fun x => decide (x ≤ s))

/-- The incumbent's payoff in continuous time when it adopts at `a` and the entrant at `e`:
`∫₀^∞ fl(adopted?, entrant adopted?)e^{−rs}ds − C(a)e^{−ra}`. -/
noncomputable def taIncPay (r : ℝ) (fl : Bool → Bool → ℝ) (C : ℝ → ℝ) (a e : Option ℝ) : ℝ :=
  (∫ s in Set.Ioi 0, fl (taAdoptedR a s) (taAdoptedR e s) * Real.exp (-r * s)) -
    a.elim 0 (fun x => C x * Real.exp (-r * x))

/-- **Exercise 10.8 (v)** (Tirole, p. 404; Answer p. 418). An alternative specification with
adoption by the entrant first: if the new technology only lets the incumbent produce at its old
cost, the incumbent's flow profit does not depend on its own adoption (`fl true = fl false`),
so adopting at any date `x ≥ 0` strictly lowers its payoff, whatever the entrant does: only the
entrant (whose follower gain is `Πᵈ > 0`) ever adopts. -/
theorem exercise_10_8_v {r : ℝ} {fl : Bool → Bool → ℝ} {C : ℝ → ℝ}
    (hfl : ∀ y, fl true y = fl false y) (hC : ∀ x, 0 ≤ x → 0 < C x) {x : ℝ} (hx : 0 ≤ x)
    (e : Option ℝ) : taIncPay r fl C (some x) e < taIncPay r fl C none e := by
  have hint : ∀ s, fl (taAdoptedR (some x) s) (taAdoptedR e s) =
      fl (taAdoptedR none s) (taAdoptedR e s) := by
    intro s
    change fl (decide (x ≤ s)) _ = fl false _
    rcases Bool.eq_false_or_eq_true (decide (x ≤ s)) with hd | hd <;> rw [hd]
    exact hfl _
  unfold taIncPay
  simp only [hint, Option.elim]
  have := mul_pos (hC x hx) (Real.exp_pos (-r * x))
  linarith

end TIO.ResearchDevelopment

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Network externalities, standardization and compatibility

Tirole, §10.6 (pp. 404-409): §10.6.1 The Demand Side: Users' Coordination of Expectations,
§10.6.2 The Supply Side: Sponsorship and Strategic Behavior, equations (10.2) and (10.3),
Figure 10.2, footnotes 38-50; §10.7 Concluding Remarks (verbal).

* **The coordination game (p. 406).** Two users choose simultaneously between the old and the
  new technology (`neCoordPay`; `true` = adopt the new one), with network utilities `u(q)`,
  `v(q)` and `u(2) > u(1)`, `v(2) > v(1)`, `u(2) > v(1)`, `v(2) > u(1)` (`NeCoordHyp`). The
  pure Nash equilibria (Ch 5's `IsNashPair`) are exactly the two coordinated profiles
  (`claim_10_6_a`). Footnote 43: the mixed equilibrium `σ* = (u(2) − v(1))/((u(2) − v(1)) +
  (v(2) − u(1)))` gives both users strictly less than either pure equilibrium, and the mixed
  equilibria are exactly the two pure ones and `(σ*, σ*)` (`footnote_10_43`,
  `footnote_10_43_all`; mixed strategies bridged to `IsNashPair` on `[0, 1]`). Excess inertia and
  excess momentum as Pareto-dominated equilibria (`claim_10_6_b_inertia`,
  `claim_10_6_b_momentum`, with instances). Footnote 44 in a game with immediate response:
  "do not initiate, follow" is weakly dominant when `u(2) ≥ v(2)` (`footnote_10_44`), and not
  when `v(2) > u(2)` (`footnote_10_44_inertia`).
* **The bandwagon model (pp. 406-407).** Types `θ ∈ [0, 1]` uniform, two dates, irreversible
  switching. Pure strategies are `Option (Bool × Bool)`: `none` switches at date 1, `some (x, y)`
  waits and at date 2 switches iff `x` (the other switched at date 1) or `y` (he did not). The
  realised payoff `neBWReal`, the interim payoff against the cutoff profile `(θ*, θ**)`
  (`neBWPay`, probabilities `θ*`, `θ** − θ*`, `1 − θ**`: `ne_bw_probs`). The solution concept
  (`NeBWPBE`): every type's prescribed strategy is optimal among ALL pure strategies at the
  interim stage, and its date-2 choices are optimal at both date-2 information sets for any
  beliefs. Indifference equations (10.2), (10.3) (`eq_10_2`, `eq_10_3`) and their necessity in
  any interior cutoff equilibrium (`eq_10_2_eqm`, `eq_10_3_eqm`); dominance of the fourth
  strategy (`claim_10_6_c`, plus the unlisted fifth one); the incentive-compatibility
  monotonicity (`claim_10_6_d`); the consequences of (10.3) (`claim_10_6_e`); existence of an
  equilibrium with `0 < θ* < θ** < 1` (`claim_10_6_f`, `figure_10_2`) under `NeBWHyp`, with the
  linear instance `ne_bw_instance`; excess inertia in that equilibrium (`claim_10_6_g`).
* **Katz-Shapiro (pp. 408-409).** Generalised prices and the Cournot profit (`claim_10_6_h`,
  `ne_ks_network_as_cost`); global best responses (`ne_ks_br_iff`), Nash equilibrium given
  expectations (`KsNash`, bridged to `IsNashPair`; `claim_10_6_i_given`, `claim_10_6_i_interior`),
  fulfilled-expectations equilibria for `v(q) = v₀ + βq`: unique when incompatible for
  `0 ≤ β < 1` (`claim_10_6_i_incompat`), unique when compatible for `0 ≤ β < 3/2`
  (`claim_10_6_i_compat`), compatible total output strictly higher for `0 < β < 1`
  (`claim_10_6_i_total`), and multiplicity for `1 ≤ β < 2` (`footnote_10_50`).

Departures (see the corrections file): the bandwagon existence uses two monotonicity hypotheses
not in the text (`v_θ(2) − u_θ(2)` and `v_θ(1) − u_θ(2)` nondecreasing) plus continuity;
"dominated" (fourth strategy) and the incentive-compatibility claim are proved against cutoff
profiles; footnote 44 is read in the excess-momentum case; Katz-Shapiro is proved for linear
`v` only (the general case is OPEN).
-/

namespace TIO.ResearchDevelopment

/-! ### §10.6.1: the simultaneous coordination game (p. 406) -/

/-- **Model** (Tirole, §10.6.1, p. 406). A user's utility when he chooses `own` (`true` = adopt
the new technology) and the other user chooses `other`: `v(2)` or `v(1)` with the new
technology, `u(1)` or `u(2)` with the old one (`q` is the size of the user's network). -/
def neCoordPay (u v : ℕ → ℝ) (own other : Bool) : ℝ :=
  if own then (if other then v 2 else v 1) else (if other then u 1 else u 2)

/-- **Model hypotheses** (Tirole, §10.6.1, p. 406): positive network externalities
`u(2) > u(1)`, `v(2) > v(1)`, and both users prefer to coordinate, `u(2) > v(1)`, `v(2) > u(1)`.
-/
structure NeCoordHyp (u v : ℕ → ℝ) : Prop where
  u_mono : u 1 < u 2
  v_mono : v 1 < v 2
  old_coord : v 1 < u 2
  new_coord : u 1 < v 2

/-- An instance of `NeCoordHyp`: `u(q) = q`, `v(q) = q + 1/2`. -/
theorem ne_coordHyp_instance : NeCoordHyp (fun q => (q : ℝ)) (fun q => (q : ℝ) + 1 / 2) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Claim** (Tirole, §10.6.1, p. 406). With simultaneous choices there are exactly two
pure-strategy Nash equilibria: both stick with the old technology, or both adopt the new one. -/
theorem claim_10_6_a {u v : ℕ → ℝ} (h : NeCoordHyp u v) (a b : Bool) :
    TIO.ShortRunPriceCompetition.IsNashPair (neCoordPay u v) (neCoordPay u v) a b ↔ a = b := by
  have h3 := h.old_coord
  have h4 := h.new_coord
  have pff : neCoordPay u v false false = u 2 := rfl
  have ptf : neCoordPay u v true false = v 1 := rfl
  have pft : neCoordPay u v false true = u 1 := rfl
  have ptt : neCoordPay u v true true = v 2 := rfl
  unfold TIO.ShortRunPriceCompetition.IsNashPair
  rw [Bool.forall_bool, Bool.forall_bool]
  cases a <;> cases b
  · exact iff_of_true ⟨⟨le_rfl, by rw [pff, ptf]; exact h3.le⟩,
      ⟨le_rfl, by rw [pff, ptf]; exact h3.le⟩⟩ rfl
  · refine iff_of_false (fun hN => ?_) (by decide)
    have := hN.1.2
    rw [pft, ptt] at this
    linarith
  · refine iff_of_false (fun hN => ?_) (by decide)
    have := hN.1.1
    rw [pff, ptf] at this
    linarith
  · exact iff_of_true ⟨⟨by rw [pft, ptt]; exact h4.le, le_rfl⟩,
      ⟨by rw [pft, ptt]; exact h4.le, le_rfl⟩⟩ rfl

/-- Expected utility of a user adopting with probability `s` when the other adopts with
probability `t` (mixed strategies of the coordination game). -/
def neMixPay (u v : ℕ → ℝ) (s t : ℝ) : ℝ :=
  s * (t * v 2 + (1 - t) * v 1) + (1 - s) * (t * u 1 + (1 - t) * u 2)

/-- Gain from adopting rather than sticking when the other adopts with probability `t`. -/
def neMixGain (u v : ℕ → ℝ) (t : ℝ) : ℝ :=
  t * (v 2 - u 1) + (1 - t) * (v 1 - u 2)

/-- The mixed-strategy equilibrium probability of adoption (footnote 43). -/
noncomputable def neMixStar (u v : ℕ → ℝ) : ℝ :=
  (u 2 - v 1) / ((u 2 - v 1) + (v 2 - u 1))

/-- A mixed-strategy Nash equilibrium of the coordination game: adoption probabilities in
`[0, 1]` that are mutual best responses among all mixed strategies. -/
def NeMixEqm (u v : ℕ → ℝ) (s t : ℝ) : Prop :=
  s ∈ Set.Icc (0 : ℝ) 1 ∧ t ∈ Set.Icc (0 : ℝ) 1 ∧
    (∀ s' ∈ Set.Icc (0 : ℝ) 1, neMixPay u v s' t ≤ neMixPay u v s t) ∧
    ∀ t' ∈ Set.Icc (0 : ℝ) 1, neMixPay u v t' s ≤ neMixPay u v t s

/-- Bridge: a mixed equilibrium is Ch 5's `IsNashPair` on the strategy set `[0, 1]`. -/
theorem ne_mixEqm_iff_isNashPair (u v : ℕ → ℝ) (s t : Set.Icc (0 : ℝ) 1) :
    NeMixEqm u v s t ↔ TIO.ShortRunPriceCompetition.IsNashPair
      (fun x y : Set.Icc (0 : ℝ) 1 => neMixPay u v x y)
      (fun x y : Set.Icc (0 : ℝ) 1 => neMixPay u v x y) s t := by
  constructor
  · rintro ⟨-, -, h1, h2⟩
    exact ⟨fun b => h1 b b.2, fun b => h2 b b.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨s.2, t.2, fun s' hs' => h1 ⟨s', hs'⟩, fun t' ht' => h2 ⟨t', ht'⟩⟩

/-- Bridge: pure strategies are the degenerate mixed strategies. -/
theorem ne_mixPay_pure (u v : ℕ → ℝ) (a b : Bool) :
    neMixPay u v (if a then 1 else 0) (if b then 1 else 0) = neCoordPay u v a b := by
  cases a <;> cases b <;> simp [neMixPay, neCoordPay]

/-- The expected utility is affine in the own adoption probability, with slope `neMixGain`. -/
theorem ne_mixPay_eq (u v : ℕ → ℝ) (s t : ℝ) :
    neMixPay u v s t = s * neMixGain u v t + (t * u 1 + (1 - t) * u 2) := by
  unfold neMixPay neMixGain; ring

/-- Global best responses in mixed strategies: `s` is optimal against `t` iff it adopts surely
when the gain is positive and sticks surely when the gain is negative. -/
theorem ne_mix_br_iff (u v : ℕ → ℝ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    (∀ s' ∈ Set.Icc (0 : ℝ) 1, neMixPay u v s' t ≤ neMixPay u v s t) ↔
      (0 < neMixGain u v t → s = 1) ∧ (neMixGain u v t < 0 → s = 0) := by
  simp only [ne_mixPay_eq]
  obtain ⟨hs0, hs1⟩ := hs
  constructor
  · intro h
    refine ⟨fun hg => ?_, fun hg => ?_⟩
    · have := h 1 ⟨zero_le_one, le_rfl⟩
      nlinarith
    · have := h 0 ⟨le_rfl, zero_le_one⟩
      nlinarith
  · rintro ⟨hp, hn⟩ s' ⟨hs'0, hs'1⟩
    rcases lt_trichotomy (neMixGain u v t) 0 with hg | hg | hg
    · rw [hn hg]; nlinarith
    · rw [hg]; simp
    · rw [hp hg]; nlinarith

/-- The gain from adopting, as an affine function of `t` with root `σ*`. -/
theorem ne_mixGain_eq {u v : ℕ → ℝ} (h : NeCoordHyp u v) (t : ℝ) :
    neMixGain u v t = ((u 2 - v 1) + (v 2 - u 1)) * (t - neMixStar u v) := by
  have hK : (u 2 - v 1) + (v 2 - u 1) ≠ 0 := by linarith [h.old_coord, h.new_coord]
  unfold neMixGain neMixStar
  field_simp
  ring

/-- `σ* ∈ (0, 1)`. -/
theorem ne_mixStar_mem {u v : ℕ → ℝ} (h : NeCoordHyp u v) :
    0 < neMixStar u v ∧ neMixStar u v < 1 := by
  have h1 : 0 < u 2 - v 1 := by linarith [h.old_coord]
  have h2 : 0 < v 2 - u 1 := by linarith [h.new_coord]
  unfold neMixStar
  constructor
  · positivity
  · rw [div_lt_one (by linarith)]; linarith

/-- **Footnote 43** (Tirole, §10.6.1, p. 406). There is also a mixed-strategy equilibrium
`(σ*, σ*)`, `σ* ∈ (0, 1)`, and it gives both users a strictly lower expected utility than either
pure-strategy equilibrium (`u(2)` and `v(2)`). -/
theorem footnote_10_43 {u v : ℕ → ℝ} (h : NeCoordHyp u v) :
    neMixStar u v ∈ Set.Ioo (0 : ℝ) 1 ∧ NeMixEqm u v (neMixStar u v) (neMixStar u v) ∧
      neMixPay u v (neMixStar u v) (neMixStar u v) < u 2 ∧
      neMixPay u v (neMixStar u v) (neMixStar u v) < v 2 := by
  obtain ⟨h0, h1⟩ := ne_mixStar_mem h
  have hmem : neMixStar u v ∈ Set.Icc (0 : ℝ) 1 := ⟨h0.le, h1.le⟩
  have hg : neMixGain u v (neMixStar u v) = 0 := by rw [ne_mixGain_eq h]; ring
  have hbr := (ne_mix_br_iff u v hmem (neMixStar u v)).2
    ⟨fun hp => absurd hp (by rw [hg]; exact lt_irrefl 0),
     fun hn => absurd hn (by rw [hg]; exact lt_irrefl 0)⟩
  refine ⟨⟨h0, h1⟩, ⟨hmem, hmem, hbr, hbr⟩, ?_, ?_⟩
  · rw [ne_mixPay_eq, hg]
    nlinarith [h.u_mono]
  · have hg' : neMixPay u v (neMixStar u v) (neMixStar u v) =
        neMixStar u v * v 2 + (1 - neMixStar u v) * v 1 := by
      unfold neMixPay
      have : neMixStar u v * (neMixStar u v * v 2 + (1 - neMixStar u v) * v 1) +
          (1 - neMixStar u v) * (neMixStar u v * u 1 + (1 - neMixStar u v) * u 2) =
          neMixStar u v * (neMixStar u v * v 2 + (1 - neMixStar u v) * v 1) +
          (1 - neMixStar u v) * (neMixStar u v * v 2 + (1 - neMixStar u v) * v 1) := by
        have := hg; unfold neMixGain at this
        linear_combination (-(1 - neMixStar u v)) * this
      rw [this]; ring
    rw [hg']
    nlinarith [h.v_mono]

/-- **Footnote 43**, complete list (Tirole, §10.6.1, p. 406): the mixed-strategy equilibria are
exactly the two pure ones and `(σ*, σ*)`. -/
theorem footnote_10_43_all {u v : ℕ → ℝ} (h : NeCoordHyp u v) (s t : ℝ) :
    NeMixEqm u v s t ↔ (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) ∨
      (s = neMixStar u v ∧ t = neMixStar u v) := by
  obtain ⟨h0, h1⟩ := ne_mixStar_mem h
  have hK : 0 < (u 2 - v 1) + (v 2 - u 1) := by linarith [h.old_coord, h.new_coord]
  have hgs : ∀ x, 0 < neMixGain u v x ↔ neMixStar u v < x := fun x => by
    rw [ne_mixGain_eq h]
    constructor
    · intro hx; by_contra hc; have := not_lt.1 hc; nlinarith
    · intro hx; nlinarith
  have hgn : ∀ x, neMixGain u v x < 0 ↔ x < neMixStar u v := fun x => by
    rw [ne_mixGain_eq h]
    constructor
    · intro hx; by_contra hc; have := not_lt.1 hc; nlinarith
    · intro hx; nlinarith
  constructor
  · rintro ⟨hs, ht, h1', h2'⟩
    obtain ⟨hp1, hn1⟩ := (ne_mix_br_iff u v hs t).1 h1'
    obtain ⟨hp2, hn2⟩ := (ne_mix_br_iff u v ht s).1 h2'
    rcases lt_trichotomy t (neMixStar u v) with ht' | ht' | ht'
    · have hs0 := hn1 ((hgn t).2 ht')
      have := hn2 ((hgn s).2 (by rw [hs0]; exact h0))
      exact Or.inl ⟨hs0, this⟩
    · rcases lt_trichotomy s (neMixStar u v) with hs' | hs' | hs'
      · have := hn2 ((hgn s).2 hs'); linarith
      · exact Or.inr (Or.inr ⟨hs', ht'⟩)
      · have := hp2 ((hgs s).2 hs'); linarith
    · have hs1 := hp1 ((hgs t).2 ht')
      have := hp2 ((hgs s).2 (by rw [hs1]; exact h1))
      exact Or.inr (Or.inl ⟨hs1, this⟩)
  · have hm : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        ((0 < neMixGain u v y → x = 1) ∧ (neMixGain u v y < 0 → x = 0)) →
        ((0 < neMixGain u v x → y = 1) ∧ (neMixGain u v x < 0 → y = 0)) → NeMixEqm u v x y :=
      fun x hx y hy hxy hyx =>
        ⟨hx, hy, (ne_mix_br_iff u v hx y).2 hxy, (ne_mix_br_iff u v hy x).2 hyx⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine hm 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩ ⟨fun hp => ?_, fun _ => rfl⟩
        ⟨fun hp => ?_, fun _ => rfl⟩ <;> (have := (hgs 0).1 hp; linarith)
    · refine hm 1 ⟨zero_le_one, le_rfl⟩ 1 ⟨zero_le_one, le_rfl⟩ ⟨fun _ => rfl, fun hn => ?_⟩
        ⟨fun _ => rfl, fun hn => ?_⟩ <;> (have := (hgn 1).1 hn; linarith)
    · have hmem : neMixStar u v ∈ Set.Icc (0 : ℝ) 1 := ⟨h0.le, h1.le⟩
      refine hm _ hmem _ hmem ⟨fun hp => ?_, fun hn => ?_⟩ ⟨fun hp => ?_, fun hn => ?_⟩ <;>
        first | (have := (hgs _).1 hp; linarith) | (have := (hgn _).1 hn; linarith)

/-- **Excess inertia** (Tirole, §10.6.1, p. 406): `v(2) > u(2)` but both users stick with the
old technology in equilibrium. -/
def NeExcessInertia (u v : ℕ → ℝ) : Prop :=
  u 2 < v 2 ∧
    TIO.ShortRunPriceCompetition.IsNashPair (neCoordPay u v) (neCoordPay u v) false false

/-- **Excess momentum** (Tirole, §10.6.1, p. 406): `u(2) > v(2)` but both users switch to the
new technology in equilibrium. -/
def NeExcessMomentum (u v : ℕ → ℝ) : Prop :=
  v 2 < u 2 ∧
    TIO.ShortRunPriceCompetition.IsNashPair (neCoordPay u v) (neCoordPay u v) true true

/-- **Claim** (Tirole, §10.6.1, p. 406): excess inertia. If `v(2) > u(2)`, the profile in which
both stick with the old technology is an equilibrium, and coordinating on the new technology is
Pareto superior (each user strictly gains). -/
theorem claim_10_6_b_inertia {u v : ℕ → ℝ} (h : NeCoordHyp u v) (hv : u 2 < v 2) :
    NeExcessInertia u v ∧ neCoordPay u v false false < neCoordPay u v true true :=
  ⟨⟨hv, (claim_10_6_a h false false).2 rfl⟩, by simpa [neCoordPay] using hv⟩

/-- **Claim** (Tirole, §10.6.1, p. 406): excess momentum. If `u(2) > v(2)`, the profile in which
both switch is an equilibrium, and staying with the old technology is Pareto superior. -/
theorem claim_10_6_b_momentum {u v : ℕ → ℝ} (h : NeCoordHyp u v) (hu : v 2 < u 2) :
    NeExcessMomentum u v ∧ neCoordPay u v true true < neCoordPay u v false false :=
  ⟨⟨hu, (claim_10_6_a h true true).2 rfl⟩, by simpa [neCoordPay] using hu⟩

/-- Instances: excess inertia with `u(q) = q + 1/2`, `v(q) = q + 1`, and excess momentum with
`u(q) = q + 1`, `v(q) = q + 1/2`. -/
theorem ne_excess_instances :
    NeExcessInertia (fun q => (q : ℝ) + 1 / 2) (fun q => (q : ℝ) + 1) ∧
      NeExcessMomentum (fun q => (q : ℝ) + 1) (fun q => (q : ℝ) + 1 / 2) := by
  refine ⟨(claim_10_6_b_inertia ⟨?_, ?_, ?_, ?_⟩ ?_).1,
    (claim_10_6_b_momentum ⟨?_, ?_, ?_, ?_⟩ ?_).1⟩ <;> norm_num

/-- Whether a user ends up switching in the game with immediate response (footnote 44). A
strategy is `(initiate, follow)`: switch at once, or wait and follow immediately iff `follow`
when the other initiates. -/
def neImmSwitch (s s' : Bool × Bool) : Bool :=
  s.1 || (s'.1 && s.2)

/-- Realised utility in the game with immediate response (footnote 44). -/
def neImmPay (u v : ℕ → ℝ) (s s' : Bool × Bool) : ℝ :=
  if neImmSwitch s s' then (if neImmSwitch s' s then v 2 else v 1)
  else (if neImmSwitch s' s then u 1 else u 2)

/-- **Footnote 44** (Tirole, §10.6.1, p. 406). With immediate response to the other user's
switch, and in the excess-momentum case `u(2) > v(2)`, it is a weakly dominant strategy not to
initiate the switching process (and to follow if the other initiates): this strategy does at
least as well as every strategy against every strategy, and strictly better than initiating
against a user who does not initiate. -/
theorem footnote_10_44 {u v : ℕ → ℝ} (h : NeCoordHyp u v) (hm : v 2 < u 2) :
    (∀ s s', neImmPay u v s s' ≤ neImmPay u v (false, true) s') ∧
      ∀ r r', neImmPay u v (true, r) (false, r') < neImmPay u v (false, true) (false, r') := by
  have h1 := h.v_mono
  have h2 := h.new_coord
  refine ⟨fun s s' => ?_, fun r r' => ?_⟩
  · obtain ⟨a, b⟩ := s
    obtain ⟨c, d⟩ := s'
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [neImmPay, neImmSwitch] <;> linarith
  · cases r <;> cases r' <;> simp [neImmPay, neImmSwitch] <;> linarith

/-- **Footnote 44**, scope (Tirole, §10.6.1, p. 406): in the excess-inertia case `v(2) > u(2)`,
not initiating is NOT weakly dominant: against a follower, initiating does strictly better. -/
theorem footnote_10_44_inertia (u v : ℕ → ℝ) (hv : u 2 < v 2) (r : Bool) :
    neImmPay u v (false, r) (false, true) < neImmPay u v (true, r) (false, true) := by
  cases r <;> simpa [neImmPay, neImmSwitch] using hv

/-! ### §10.6.1: the Farrell-Saloner bandwagon model (pp. 406-407) -/

/-- **Strategy 1** (Tirole, p. 407): never switch. -/
def neS1 : Option (Bool × Bool) := some (false, false)

/-- **Strategy 2** (Tirole, p. 407): switch at date 2 iff the other switched at date 1. -/
def neS2 : Option (Bool × Bool) := some (true, false)

/-- **Strategy 3** (Tirole, p. 407): switch at date 1. -/
def neS3 : Option (Bool × Bool) := none

/-- Whether a user playing `s` against `s'` has switched by the end of date 2. A pure strategy
is `none` (switch at date 1) or `some (x, y)`: do not switch at date 1; at date 2 switch iff `x`
when the other switched at date 1 and iff `y` when he did not. -/
def neSwitches (s s' : Option (Bool × Bool)) : Bool :=
  match s with
  | none => true
  | some (x, y) => if s'.isNone then x else y

/-- **Model** (Tirole, §10.6.1, pp. 406-407). Realised payoff (accruing at the end of date 2)
of a user with utilities `u(1), u(2), v(1), v(2)` playing `s` against `s'`. -/
def neBWReal (u1 u2 v1 v2 : ℝ) (s s' : Option (Bool × Bool)) : ℝ :=
  if neSwitches s s' then (if neSwitches s' s then v2 else v1)
  else (if neSwitches s' s then u1 else u2)

/-- The symmetric cutoff profile of Figure 10.2: types below `θ*` never switch, types in
`[θ*, θ**)` jump on the bandwagon at date 2, types from `θ**` on switch at date 1. -/
noncomputable def neBWCut (a b θ : ℝ) : Option (Bool × Bool) :=
  if θ < a then neS1 else if θ < b then neS2 else neS3

/-- **Model** (Tirole, §10.6.1, p. 407). Interim expected payoff of type `θ` playing `s` when
the other user's type is uniform on `[0, 1]` and he plays the cutoff profile `(a, b) = (θ*, θ**)`:
he plays strategies 1, 2, 3 with probabilities `a`, `b − a`, `1 − b` (`ne_bw_probs`). -/
def neBWPay (U1 U2 V1 V2 : ℝ → ℝ) (a b θ : ℝ) (s : Option (Bool × Bool)) : ℝ :=
  a * neBWReal (U1 θ) (U2 θ) (V1 θ) (V2 θ) s neS1 +
    (b - a) * neBWReal (U1 θ) (U2 θ) (V1 θ) (V2 θ) s neS2 +
    (1 - b) * neBWReal (U1 θ) (U2 θ) (V1 θ) (V2 θ) s neS3

/-- Bridge: the probabilities in `neBWPay` are the uniform (Lebesgue) measures of the three type
intervals of the cutoff profile. -/
theorem ne_bw_probs {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    MeasureTheory.volume (Set.Ico (0 : ℝ) a) = ENNReal.ofReal a ∧
      MeasureTheory.volume (Set.Ico a b) = ENNReal.ofReal (b - a) ∧
      MeasureTheory.volume (Set.Icc b 1) = ENNReal.ofReal (1 - b) ∧
      MeasureTheory.volume (Set.Icc (0 : ℝ) 1) = 1 := by
  have := ha; have := hab; have := hb
  simp [Real.volume_Ico, Real.volume_Icc]

/-- Closed form of the interim payoff of a waiting strategy `some (x, y)`. -/
theorem ne_bw_pay_some (U1 U2 V1 V2 : ℝ → ℝ) (a b θ : ℝ) (x y : Bool) :
    neBWPay U1 U2 V1 V2 a b θ (some (x, y)) =
      b * (if y then V1 θ else U2 θ) + (1 - b) * (if x then V2 θ else U1 θ) := by
  cases x <;> cases y <;>
    simp [neBWPay, neBWReal, neSwitches, neS1, neS2, neS3] <;> ring

/-- Closed form of the interim payoff of switching at date 1. -/
theorem ne_bw_pay_none (U1 U2 V1 V2 : ℝ → ℝ) (a b θ : ℝ) :
    neBWPay U1 U2 V1 V2 a b θ none = a * V1 θ + (1 - a) * V2 θ := by
  simp [neBWPay, neBWReal, neSwitches, neS1, neS2, neS3]; ring

/-- **Equilibrium (interim optimality)** (Tirole, §10.6.1, p. 407): with cutoffs
`0 ≤ θ* ≤ θ** ≤ 1`, every type's prescribed strategy maximises its interim expected payoff among
ALL pure strategies (switch at date 1, or any date-2 contingent plan). -/
def NeBWEqm (U1 U2 V1 V2 : ℝ → ℝ) (a b : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ s,
    neBWPay U1 U2 V1 V2 a b θ s ≤ neBWPay U1 U2 V1 V2 a b θ (neBWCut a b θ)

/-- **Date-2 sequential rationality** (Tirole, p. 407). For a type that waits, its date-2 choice
is optimal at both date-2 information sets: after the other switched at date 1, joining gives
`v(2)` and staying `u(1)`; after the other did not switch, the other (who waits too) does not
switch at date 2 since this user did not switch at date 1, so switching gives `v(1)` and staying
`u(2)`, whatever the belief about the other's type. -/
def NeBWDate2 (U1 U2 V1 V2 : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ x y : Bool, neBWCut a b θ = some (x, y) →
    (max (V2 θ) (U1 θ) ≤ if x then V2 θ else U1 θ) ∧
      (max (V1 θ) (U2 θ) ≤ if y then V1 θ else U2 θ)

/-- **Symmetric perfect Bayesian equilibrium** in cutoff strategies (Tirole, p. 407): interim
optimality of every type plus date-2 sequential rationality (beliefs are Bayes: the other's type
is uniform on `[θ**, 1]` after a date-1 switch and on `[0, θ**)` otherwise; date-2 payoffs do
not depend on them). -/
def NeBWPBE (U1 U2 V1 V2 : ℝ → ℝ) (a b : ℝ) : Prop :=
  NeBWEqm U1 U2 V1 V2 a b ∧ NeBWDate2 U1 U2 V1 V2 a b

/-- **Equation (10.2)** (Tirole, §10.6.1, p. 407): against the cutoff profile with `θ** < 1`, a
type is indifferent between strategies 1 and 2 iff `u_θ(1) = v_θ(2)`. -/
theorem eq_10_2 (U1 U2 V1 V2 : ℝ → ℝ) {a b : ℝ} (hb : b < 1) (θ : ℝ) :
    neBWPay U1 U2 V1 V2 a b θ neS1 = neBWPay U1 U2 V1 V2 a b θ neS2 ↔ U1 θ = V2 θ := by
  simp only [neS1, neS2, ne_bw_pay_some]
  simp only [Bool.false_eq_true, ↓reduceIte]
  constructor
  · intro h
    have : (1 - b) * (U1 θ - V2 θ) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h' <;> linarith
  · intro h; rw [h]

/-- **Equation (10.3)** (Tirole, §10.6.1, p. 407): a type is indifferent between strategies 2
and 3 iff `v_θ(2)(1 − θ*) + v_θ(1)θ* = v_θ(2)(1 − θ**) + u_θ(2)θ**`. -/
theorem eq_10_3 (U1 U2 V1 V2 : ℝ → ℝ) (a b θ : ℝ) :
    neBWPay U1 U2 V1 V2 a b θ neS2 = neBWPay U1 U2 V1 V2 a b θ neS3 ↔
      V2 θ * (1 - a) + V1 θ * a = V2 θ * (1 - b) + U2 θ * b := by
  simp only [neS2, neS3, ne_bw_pay_some, ne_bw_pay_none]
  simp only [Bool.false_eq_true, ↓reduceIte]
  constructor <;> intro h <;> linarith

/-- A continuous function that is `≤ 0` on `[l, c)` is `≤ 0` at `c` (for `l < c`). -/
theorem ne_le_of_left {f : ℝ → ℝ} {l c : ℝ} (hlc : l < c) (hf : ContinuousOn f (Set.Icc l c))
    (h : ∀ θ ∈ Set.Ico l c, f θ ≤ 0) : f c ≤ 0 := by
  have hcl : c ∈ closure (Set.Ico l c) := by
    rw [closure_Ico hlc.ne]; exact ⟨hlc.le, le_rfl⟩
  have hw : ContinuousWithinAt f (Set.Ico l c) c :=
    (hf c ⟨hlc.le, le_rfl⟩).mono Set.Ico_subset_Icc_self
  exact ContinuousWithinAt.closure_le hcl hw continuousWithinAt_const h

/-- **Equation (10.2)** in equilibrium (Tirole, p. 407): in any cutoff equilibrium with
`0 < θ* < θ** < 1` and `u_θ(1)`, `v_θ(2)` continuous, `u_{θ*}(1) = v_{θ*}(2)`. -/
theorem eq_10_2_eqm {U1 U2 V1 V2 : ℝ → ℝ} {a b : ℝ} (hU1 : ContinuousOn U1 (Set.Icc 0 1))
    (hV2 : ContinuousOn V2 (Set.Icc 0 1)) (he : NeBWEqm U1 U2 V1 V2 a b) (ha : 0 < a)
    (hab : a < b) (hb : b < 1) : U1 a = V2 a := by
  obtain ⟨-, -, -, hopt⟩ := he
  have key : ∀ θ ∈ Set.Icc (0 : ℝ) 1, neBWPay U1 U2 V1 V2 a b θ neS2 -
      neBWPay U1 U2 V1 V2 a b θ neS1 = (1 - b) * (V2 θ - U1 θ) := fun θ _ => by
    simp only [neS1, neS2, ne_bw_pay_some, Bool.false_eq_true, ↓reduceIte]; ring
  have hle : V2 a - U1 a ≤ 0 := by
    refine ne_le_of_left (f := fun θ => V2 θ - U1 θ) ha
      ((hV2.sub hU1).mono (Set.Icc_subset_Icc le_rfl (by linarith))) fun θ hθ => ?_
    have hθ1 : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ.1, by linarith [hθ.2]⟩
    have h1 := hopt θ hθ1 neS2
    have hc : neBWCut a b θ = neS1 := by simp [neBWCut, hθ.2]
    rw [hc] at h1
    have := key θ hθ1
    nlinarith
  have hge : 0 ≤ V2 a - U1 a := by
    have ha1 : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.le, by linarith⟩
    have h1 := hopt a ha1 neS1
    have hc : neBWCut a b a = neS2 := by simp [neBWCut, hab]
    rw [hc] at h1
    have := key a ha1
    nlinarith
  linarith

/-- The `θ**`-indifference expression `(θ** − θ*)(v_θ(2) − u_θ(2)) + θ*(v_θ(1) − u_θ(2))`, the
gain of strategy 3 over strategy 2. -/
def neBWG (U2 V1 V2 : ℝ → ℝ) (a b θ : ℝ) : ℝ :=
  (b - a) * (V2 θ - U2 θ) + a * (V1 θ - U2 θ)

/-- Strategy 3 minus strategy 2 is `neBWG`. -/
theorem ne_bw_three_two (U1 U2 V1 V2 : ℝ → ℝ) (a b θ : ℝ) :
    neBWPay U1 U2 V1 V2 a b θ neS3 - neBWPay U1 U2 V1 V2 a b θ neS2 = neBWG U2 V1 V2 a b θ := by
  simp only [neS2, neS3, ne_bw_pay_some, ne_bw_pay_none, Bool.false_eq_true, ↓reduceIte, neBWG]
  ring

/-- **Equation (10.3)** in equilibrium (Tirole, p. 407): in any cutoff equilibrium with
`0 < θ* < θ** < 1` and `u_θ(2)`, `v_θ(1)`, `v_θ(2)` continuous, (10.3) holds at `θ**`. -/
theorem eq_10_3_eqm {U1 U2 V1 V2 : ℝ → ℝ} {a b : ℝ} (hU2 : ContinuousOn U2 (Set.Icc 0 1))
    (hV1 : ContinuousOn V1 (Set.Icc 0 1)) (hV2 : ContinuousOn V2 (Set.Icc 0 1))
    (he : NeBWEqm U1 U2 V1 V2 a b) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    V2 b * (1 - a) + V1 b * a = V2 b * (1 - b) + U2 b * b := by
  obtain ⟨-, -, -, hopt⟩ := he
  have hG : ContinuousOn (neBWG U2 V1 V2 a b) (Set.Icc a b) := by
    have hs : Set.Icc a b ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc ha.le hb.le
    unfold neBWG
    exact ((continuousOn_const.mul ((hV2.sub hU2).mono hs)).add
      (continuousOn_const.mul ((hV1.sub hU2).mono hs)))
  have hle : neBWG U2 V1 V2 a b b ≤ 0 := by
    refine ne_le_of_left hab hG fun θ hθ => ?_
    have hθ1 : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have h1 := hopt θ hθ1 neS3
    have hc : neBWCut a b θ = neS2 := by
      simp [neBWCut, hθ.2, not_lt.2 hθ.1]
    rw [hc] at h1
    have := ne_bw_three_two U1 U2 V1 V2 a b θ
    linarith
  have hge : 0 ≤ neBWG U2 V1 V2 a b b := by
    have hb1 : b ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hb.le⟩
    have h1 := hopt b hb1 neS2
    have hc : neBWCut a b b = neS3 := by simp [neBWCut, not_lt.2 hab.le]
    rw [hc] at h1
    have := ne_bw_three_two U1 U2 V1 V2 a b b
    linarith
  have h0 : neBWG U2 V1 V2 a b b = 0 := le_antisymm hle hge
  unfold neBWG at h0
  linarith

/-- **Claim** (Tirole, §10.6.1, p. 407): the fourth strategy (switching at date 2 even if the
other user has not switched) is dominated by switching at date 1: against every cutoff profile
`θ* ≤ θ**` it does no better, and strictly worse when `θ* < θ**` and `v_θ(1) < v_θ(2)` (switching
at date 1 raises the probability that the other switches). -/
theorem claim_10_6_c (U1 U2 V1 V2 : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) (θ : ℝ)
    (hv : V1 θ ≤ V2 θ) :
    neBWPay U1 U2 V1 V2 a b θ (some (true, true)) ≤ neBWPay U1 U2 V1 V2 a b θ neS3 ∧
      (a < b → V1 θ < V2 θ →
        neBWPay U1 U2 V1 V2 a b θ (some (true, true)) < neBWPay U1 U2 V1 V2 a b θ neS3) := by
  simp only [neS3, ne_bw_pay_some, ne_bw_pay_none, ↓reduceIte]
  refine ⟨by nlinarith, fun h1 h2 => by nlinarith⟩

/-- **Claim** (Tirole, p. 407), the unlisted fifth strategy (wait; at date 2 switch iff the other
did NOT switch at date 1): against every cutoff profile it is never better than both strategy 1
and strategy 3, given positive network externalities. -/
theorem claim_10_6_c_fifth (U1 U2 V1 V2 : ℝ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (θ : ℝ)
    (hu : U1 θ < U2 θ) (hv : V1 θ < V2 θ) :
    neBWPay U1 U2 V1 V2 a b θ (some (false, true)) ≤
      max (neBWPay U1 U2 V1 V2 a b θ neS1) (neBWPay U1 U2 V1 V2 a b θ neS3) := by
  simp only [neS1, neS3, ne_bw_pay_some, ne_bw_pay_none, ↓reduceIte, Bool.false_eq_true]
  rcases le_total (V1 θ) (U2 θ) with h | h
  · exact le_max_of_le_left (by nlinarith)
  · exact le_max_of_le_right (by nlinarith)

/-- **Claim** (Tirole, §10.6.1, p. 407): incentive compatibility. Against any cutoff profile
`θ* ≤ θ** ≤ 1`, if `v_θ(2) − u_θ(1)`, `v_θ(2) − u_θ(2)` and `v_θ(1) − u_θ(2)` are nondecreasing,
then the gains of strategy 2 over 1 and of strategy 3 over 2 are nondecreasing in `θ`; hence if
a type weakly prefers the later-numbered strategy, so does every higher type. -/
theorem claim_10_6_d {U1 U2 V1 V2 : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (h12 : MonotoneOn (fun θ => V2 θ - U1 θ) (Set.Icc 0 1))
    (h22 : MonotoneOn (fun θ => V2 θ - U2 θ) (Set.Icc 0 1))
    (h21 : MonotoneOn (fun θ => V1 θ - U2 θ) (Set.Icc 0 1))
    {θ θ' : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hθ' : θ' ∈ Set.Icc (0 : ℝ) 1) (hle : θ ≤ θ') :
    (neBWPay U1 U2 V1 V2 a b θ neS1 ≤ neBWPay U1 U2 V1 V2 a b θ neS2 →
        neBWPay U1 U2 V1 V2 a b θ' neS1 ≤ neBWPay U1 U2 V1 V2 a b θ' neS2) ∧
      (neBWPay U1 U2 V1 V2 a b θ neS2 ≤ neBWPay U1 U2 V1 V2 a b θ neS3 →
        neBWPay U1 U2 V1 V2 a b θ' neS2 ≤ neBWPay U1 U2 V1 V2 a b θ' neS3) := by
  have m1 := h12 hθ hθ' hle
  have m2 := h22 hθ hθ' hle
  have m3 := h21 hθ hθ' hle
  simp only at m1 m2 m3
  simp only [neS1, neS2, neS3, ne_bw_pay_some, ne_bw_pay_none, Bool.false_eq_true, ↓reduceIte]
  constructor
  · intro h
    nlinarith [mul_le_mul_of_nonneg_left m1 (sub_nonneg.2 hb)]
  · intro h
    nlinarith [mul_le_mul_of_nonneg_left m2 (sub_nonneg.2 hab), mul_le_mul_of_nonneg_left m3 ha]

/-- **Claim** (Tirole, §10.6.1, p. 407): (10.3) together with `θ** > θ* > 0` and
`v_{θ**}(2) > v_{θ**}(1)` implies `u_{θ**}(2) > v_{θ**}(1)` (the `θ**` user prefers not to
switch alone) and `v_{θ**}(2) > u_{θ**}(2)`. -/
theorem claim_10_6_e {U2 V1 V2 : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hv : V1 b < V2 b) (h3 : V2 b * (1 - a) + V1 b * a = V2 b * (1 - b) + U2 b * b) :
    V1 b < U2 b ∧ U2 b < V2 b := by
  have hb : 0 < b := ha.trans hab
  have e1 : b * (U2 b - V1 b) = (b - a) * (V2 b - V1 b) := by linear_combination -h3
  have e2 : b * (V2 b - U2 b) = a * (V2 b - V1 b) := by linear_combination h3
  constructor
  · have : 0 < b * (U2 b - V1 b) := by rw [e1]; exact mul_pos (by linarith) (by linarith)
    have := (pos_iff_pos_of_mul_pos this).1 hb
    linarith
  · have : 0 < b * (V2 b - U2 b) := by rw [e2]; exact mul_pos ha (by linarith)
    have := (pos_iff_pos_of_mul_pos this).1 hb
    linarith

/-- **Model hypotheses** of the bandwagon model (Tirole, §10.6.1, pp. 406-407): `u_θ(q)`,
`v_θ(q)` continuous in `θ` on `[0, 1]`; positive network externalities; `v_θ(2) − u_θ(1)`
strictly increasing (Tirole); `v_1(1) > u_1(2)` and `v_0(2) < u_0(1)` (Tirole). Added for
existence (a departure): `v_θ(2) − u_θ(2)` and `v_θ(1) − u_θ(2)` nondecreasing. -/
structure NeBWHyp (U1 U2 V1 V2 : ℝ → ℝ) : Prop where
  cont_U1 : ContinuousOn U1 (Set.Icc 0 1)
  cont_U2 : ContinuousOn U2 (Set.Icc 0 1)
  cont_V1 : ContinuousOn V1 (Set.Icc 0 1)
  cont_V2 : ContinuousOn V2 (Set.Icc 0 1)
  u_mono : ∀ θ ∈ Set.Icc (0 : ℝ) 1, U1 θ < U2 θ
  v_mono : ∀ θ ∈ Set.Icc (0 : ℝ) 1, V1 θ < V2 θ
  join_mono : StrictMonoOn (fun θ => V2 θ - U1 θ) (Set.Icc 0 1)
  top : U2 1 < V1 1
  bottom : V2 0 < U1 0
  gain2_mono : MonotoneOn (fun θ => V2 θ - U2 θ) (Set.Icc 0 1)
  gain1_mono : MonotoneOn (fun θ => V1 θ - U2 θ) (Set.Icc 0 1)

/-- Sufficiency: under `NeBWHyp`, interior cutoffs `0 < θ* < θ** < 1` satisfying (10.2) and
(10.3) form a symmetric perfect Bayesian equilibrium. -/
theorem ne_bw_pbe_of {U1 U2 V1 V2 : ℝ → ℝ} (h : NeBWHyp U1 U2 V1 V2) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hb : b < 1) (h2 : U1 a = V2 a)
    (h3 : V2 b * (1 - a) + V1 b * a = V2 b * (1 - b) + U2 b * b) :
    NeBWPBE U1 U2 V1 V2 a b := by
  have ha1 : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.le, by linarith⟩
  have hb1 : b ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hb.le⟩
  have hE := (claim_10_6_e ha hab (h.v_mono b hb1) h3).1
  -- sign facts
  have hD : ∀ θ ∈ Set.Icc (0 : ℝ) 1, θ < a → V2 θ - U1 θ < 0 := fun θ hθ hl => by
    have := h.join_mono hθ ha1 hl; simp only at this; linarith
  have hD' : ∀ θ ∈ Set.Icc (0 : ℝ) 1, a ≤ θ → 0 ≤ V2 θ - U1 θ := fun θ hθ hl => by
    have := h.join_mono.monotoneOn ha1 hθ hl; linarith
  have hEθ : ∀ θ ∈ Set.Icc (0 : ℝ) 1, θ ≤ b → V1 θ - U2 θ < 0 := fun θ hθ hl => by
    have := h.gain1_mono hθ hb1 hl; simp only at this; linarith
  have hG0 : neBWG U2 V1 V2 a b b = 0 := by unfold neBWG; linear_combination h3
  have hGm : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ θ' ∈ Set.Icc (0 : ℝ) 1, θ ≤ θ' →
      neBWG U2 V1 V2 a b θ ≤ neBWG U2 V1 V2 a b θ' := fun θ hθ θ' hθ' hl => by
    have m2 := h.gain2_mono hθ hθ' hl
    have m3 := h.gain1_mono hθ hθ' hl
    simp only at m2 m3
    unfold neBWG
    nlinarith [mul_le_mul_of_nonneg_left m2 (sub_nonneg.2 hab.le),
      mul_le_mul_of_nonneg_left m3 ha.le]
  refine ⟨⟨ha.le, hab.le, hb.le, fun θ hθ s => ?_⟩, fun θ hθ x y hc => ?_⟩
  · have hv := h.v_mono θ hθ
    have h32 := ne_bw_three_two U1 U2 V1 V2 a b θ
    rcases lt_or_ge θ a with hl | hl
    · have hc : neBWCut a b θ = neS1 := by simp [neBWCut, hl]
      rw [hc]
      have hDθ := hD θ hθ hl
      have hEθ' := hEθ θ hθ (by linarith)
      have hGθ := hGm θ hθ b hb1 (by linarith)
      rw [hG0] at hGθ
      have h21 : neBWPay U1 U2 V1 V2 a b θ neS2 - neBWPay U1 U2 V1 V2 a b θ neS1 =
          (1 - b) * (V2 θ - U1 θ) := by
        simp only [neS1, neS2, ne_bw_pay_some, Bool.false_eq_true, ↓reduceIte]; ring
      rcases s with _ | ⟨x, y⟩
      · have : (1 - b) * (V2 θ - U1 θ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith)
          (by linarith)
        change neBWPay U1 U2 V1 V2 a b θ neS3 ≤ _
        linarith
      · simp only [neS1, ne_bw_pay_some, Bool.false_eq_true, ↓reduceIte]
        cases x <;> cases y <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          nlinarith
    · rcases lt_or_ge θ b with hl' | hl'
      · have hc : neBWCut a b θ = neS2 := by simp [neBWCut, hl', not_lt.2 hl]
        rw [hc]
        have hDθ := hD' θ hθ hl
        have hEθ' := hEθ θ hθ hl'.le
        have hGθ := hGm θ hθ b hb1 hl'.le
        rw [hG0] at hGθ
        rcases s with _ | ⟨x, y⟩
        · change neBWPay U1 U2 V1 V2 a b θ neS3 ≤ _
          linarith
        · simp only [neS2, ne_bw_pay_some, Bool.false_eq_true, ↓reduceIte]
          cases x <;> cases y <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
            nlinarith
      · have hc : neBWCut a b θ = neS3 := by
          simp [neBWCut, not_lt.2 hl', not_lt.2 hl]
        rw [hc]
        have hDθ := hD' θ hθ hl
        have hGθ := hGm b hb1 θ hθ hl'
        rw [hG0] at hGθ
        rcases s with _ | ⟨x, y⟩
        · exact le_rfl
        · have h2' : neBWPay U1 U2 V1 V2 a b θ neS2 = b * U2 θ + (1 - b) * V2 θ := by
            simp only [neS2, ne_bw_pay_some, Bool.false_eq_true, ↓reduceIte]
          have h3' : neBWPay U1 U2 V1 V2 a b θ neS3 = a * V1 θ + (1 - a) * V2 θ :=
            ne_bw_pay_none U1 U2 V1 V2 a b θ
          rw [h3']
          rw [h3', h2'] at h32
          simp only [ne_bw_pay_some]
          cases x <;> cases y <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
            nlinarith
  · rcases lt_or_ge θ a with hl | hl
    · have hc' : neBWCut a b θ = neS1 := by simp [neBWCut, hl]
      rw [hc'] at hc
      simp only [neS1, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      have hDθ := hD θ hθ hl
      have hEθ' := hEθ θ hθ (by linarith)
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨max_le (by linarith) le_rfl, max_le (by linarith) le_rfl⟩
    · rcases lt_or_ge θ b with hl' | hl'
      · have hc' : neBWCut a b θ = neS2 := by simp [neBWCut, hl', not_lt.2 hl]
        rw [hc'] at hc
        simp only [neS2, Option.some.injEq, Prod.mk.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        have hDθ := hD' θ hθ hl
        have hEθ' := hEθ θ hθ hl'.le
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨max_le le_rfl (by linarith), max_le (by linarith) le_rfl⟩
      · have hc' : neBWCut a b θ = neS3 := by
          simp [neBWCut, not_lt.2 hl', not_lt.2 hl]
        rw [hc'] at hc
        simp [neS3] at hc

/-- **Claim** (Tirole, §10.6.1, p. 407): existence of the symmetric perfect Bayesian equilibrium
of Figure 10.2. Under `NeBWHyp` there are cutoffs `0 < θ* < θ** < 1` satisfying (10.2) and
(10.3), and the cutoff profile is an equilibrium (the text asserts this without proof). -/
theorem claim_10_6_f {U1 U2 V1 V2 : ℝ → ℝ} (h : NeBWHyp U1 U2 V1 V2) :
    ∃ a b, 0 < a ∧ a < b ∧ b < 1 ∧ U1 a = V2 a ∧
      V2 b * (1 - a) + V1 b * a = V2 b * (1 - b) + U2 b * b ∧ NeBWPBE U1 U2 V1 V2 a b := by
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- θ* by the intermediate value theorem
  have hDc : ContinuousOn (fun θ => V2 θ - U1 θ) (Set.Icc 0 1) := h.cont_V2.sub h.cont_U1
  have hD0 : V2 0 - U1 0 < 0 := by linarith [h.bottom]
  have hD1 : 0 < V2 1 - U1 1 := by
    linarith [h.top, h.u_mono 1 h11, h.v_mono 1 h11]
  obtain ⟨a, ⟨ha0, ha1⟩, hDa⟩ :=
    intermediate_value_Ioo zero_le_one hDc ⟨hD0, hD1⟩
  simp only at hDa
  have haI : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.le, ha1.le⟩
  -- θ** by the intermediate value theorem on [θ*, 1]
  set H : ℝ → ℝ := fun θ => (θ - a) * V2 θ + a * V1 θ - θ * U2 θ with hH
  have hsub : Set.Icc a 1 ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc ha0.le le_rfl
  have hHc : ContinuousOn H (Set.Icc a 1) := by
    have c1 : ContinuousOn (fun θ : ℝ => θ - a) (Set.Icc a 1) :=
      (continuous_id.sub continuous_const).continuousOn
    exact ((c1.mul (h.cont_V2.mono hsub)).add (continuousOn_const.mul (h.cont_V1.mono hsub))).sub
      (continuousOn_id.mul (h.cont_U2.mono hsub))
  have hHa : H a < 0 := by
    have := h.u_mono a haI
    have := h.v_mono a haI
    simp only [hH, sub_self, zero_mul, zero_add]
    nlinarith
  have hH1 : 0 < H 1 := by
    have := h.top
    have := h.v_mono 1 h11
    simp only [hH, one_mul]
    nlinarith
  obtain ⟨b, ⟨hab, hb1⟩, hHb⟩ := intermediate_value_Ioo ha1.le hHc ⟨hHa, hH1⟩
  have h2 : U1 a = V2 a := by linarith
  have h3 : V2 b * (1 - a) + V1 b * a = V2 b * (1 - b) + U2 b * b := by
    simp only [hH] at hHb; linarith
  exact ⟨a, b, ha0, hab, hb1, h2, h3, ne_bw_pbe_of h ha0 hab hb1 h2 h3⟩

/-- **Figure 10.2** (Tirole, p. 407): a bandwagon situation. Under `NeBWHyp` there is a
symmetric perfect Bayesian equilibrium with `0 < θ* < θ** < 1` in which types in `[0, θ*)` do
not switch, types in `[θ*, θ**)` jump on the bandwagon at date 2 and types in `[θ**, 1]` switch
at date 1. -/
theorem figure_10_2 {U1 U2 V1 V2 : ℝ → ℝ} (h : NeBWHyp U1 U2 V1 V2) :
    ∃ a b, 0 < a ∧ a < b ∧ b < 1 ∧ NeBWPBE U1 U2 V1 V2 a b ∧
      (∀ θ, θ < a → neBWCut a b θ = neS1) ∧ (∀ θ, a ≤ θ → θ < b → neBWCut a b θ = neS2) ∧
      ∀ θ, b ≤ θ → neBWCut a b θ = neS3 := by
  obtain ⟨a, b, ha, hab, hb, -, -, he⟩ := claim_10_6_f h
  refine ⟨a, b, ha, hab, hb, he, fun θ hθ => by simp [neBWCut, hθ],
    fun θ h1 h2 => by simp [neBWCut, h2, not_lt.2 h1], fun θ h1 => ?_⟩
  simp [neBWCut, not_lt.2 h1, not_lt.2 (hab.le.trans h1)]

/-- An instance of `NeBWHyp`: `u_θ(1) = 1 − θ`, `u_θ(2) = 2 − θ`, `v_θ(1) = 2θ − 1/2`,
`v_θ(2) = 2θ + 1/2` (then `θ* = 1/6`). -/
theorem ne_bw_instance :
    NeBWHyp (fun θ => 1 - θ) (fun θ => 2 - θ) (fun θ => 2 * θ - 1 / 2)
      (fun θ => 2 * θ + 1 / 2) where
  cont_U1 := by fun_prop
  cont_U2 := by fun_prop
  cont_V1 := by fun_prop
  cont_V2 := by fun_prop
  u_mono := fun _ _ => by linarith
  v_mono := fun _ _ => by linarith
  join_mono := fun x _ y _ hxy => by simp only; linarith
  top := by norm_num
  bottom := by norm_num
  gain2_mono := fun x _ y _ hxy => by simp only; linarith
  gain1_mono := fun x _ y _ hxy => by simp only; linarith

/-- **Claim** (Tirole, §10.6.1, p. 407): the bandwagon equilibrium exhibits excess inertia. In
any equilibrium of `claim_10_6_f`, there is `ε > 0` such that two users with types just below
`θ**` (in `(θ** − ε, θ**)`) both play strategy 2, so neither switches and each gets `u_θ(2)`,
although each would strictly prefer that both switch (`v_θ(2) > u_θ(2)`). -/
theorem claim_10_6_g {U1 U2 V1 V2 : ℝ → ℝ} (h : NeBWHyp U1 U2 V1 V2) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hb : b < 1) (h3 : V2 b * (1 - a) + V1 b * a = V2 b * (1 - b) + U2 b * b) :
    ∃ ε > 0, ∀ θ₁ θ₂, θ₁ ∈ Set.Ioo (b - ε) b → θ₂ ∈ Set.Ioo (b - ε) b →
      neBWCut a b θ₁ = neS2 ∧ neBWCut a b θ₂ = neS2 ∧
      neBWReal (U1 θ₁) (U2 θ₁) (V1 θ₁) (V2 θ₁) neS2 neS2 = U2 θ₁ ∧
      neBWReal (U1 θ₂) (U2 θ₂) (V1 θ₂) (V2 θ₂) neS2 neS2 = U2 θ₂ ∧
      U2 θ₁ < V2 θ₁ ∧ U2 θ₂ < V2 θ₂ := by
  have hb1 : b ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hb.le⟩
  have hgap := (claim_10_6_e ha hab (h.v_mono b hb1) h3).2
  have hc : ContinuousOn (fun θ => V2 θ - U2 θ) (Set.Icc 0 1) := h.cont_V2.sub h.cont_U2
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousOn_iff.1 hc b hb1 (V2 b - U2 b) (by linarith)
  refine ⟨min δ (b - a), lt_min hδ (by linarith), ?_⟩
  have key : ∀ θ, θ ∈ Set.Ioo (b - min δ (b - a)) b →
      neBWCut a b θ = neS2 ∧ neBWReal (U1 θ) (U2 θ) (V1 θ) (V2 θ) neS2 neS2 = U2 θ ∧
        U2 θ < V2 θ := by
    intro θ ⟨h1, h2⟩
    have hm1 := min_le_left δ (b - a)
    have hm2 := min_le_right δ (b - a)
    have haθ : a < θ := by linarith
    have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine ⟨by simp [neBWCut, h2, not_lt.2 haθ.le], by simp [neBWReal, neSwitches, neS2], ?_⟩
    have hd : dist θ b < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have := hδ' θ hθ hd
    rw [Real.dist_eq, abs_lt] at this
    linarith [this.1]
  intro θ₁ θ₂ h1 h2
  obtain ⟨a1, b1, c1⟩ := key θ₁ h1
  obtain ⟨a2, b2, c2⟩ := key θ₂ h2
  exact ⟨a1, a2, b1, b2, c1, c2⟩

/-! ### §10.6.2: Katz-Shapiro (pp. 408-409) -/

/-- **Model** (Tirole, §10.6.2, p. 408). Firm `i`'s profit `Πⁱ(qᵢ, qⱼ) = qᵢ(1 + v(qᵢᵉ) − c −
q₁ − q₂)` when consumers expect firm `i`'s network to have size `e = qᵢᵉ`. -/
def ksProfit (v : ℝ → ℝ) (c e qi qj : ℝ) : ℝ :=
  qi * (1 + v e - c - qi - qj)

/-- **Claim** (Tirole, §10.6.2, p. 408): when the market clears at the generalised price
`p̃ = pᵢ − v(qᵢᵉ) = 1 − (q₁ + q₂)`, firm `i` charges `pᵢ = v(qᵢᵉ) + 1 − q₁ − q₂`, and with constant
marginal cost `c` its profit `(pᵢ − c)qᵢ` is `Πⁱ(qᵢ, qⱼ)`. -/
theorem claim_10_6_h (v : ℝ → ℝ) {c e qi qj p : ℝ} (hp : p - v e = 1 - (qi + qj)) :
    p = v e + 1 - qi - qj ∧ (p - c) * qi = ksProfit v c e qi qj := by
  constructor
  · linarith
  · unfold ksProfit
    have : p = v e + 1 - qi - qj := by linarith
    rw [this]; ring

/-- **Verbal claim made precise** (Tirole, §10.6.2, p. 409): the network valuation `v(qᵢᵉ)` is
equivalent to an increase in the demand intercept (from `1 − c` to `1 + v(qᵢᵉ) − c`) or to a
reduction of the marginal cost (from `c` to `c − v(qᵢᵉ)`). -/
theorem ne_ks_network_as_cost (v : ℝ → ℝ) (c e qi qj : ℝ) :
    ksProfit v c e qi qj = qi * ((1 + v e - c) - qi - qj) ∧
      ksProfit v c e qi qj = (1 - qi - qj) * qi - (c - v e) * qi := by
  unfold ksProfit; constructor <;> ring

/-- Global best response of a Cournot firm with linear inverse demand: `q ≥ 0` maximises
`x(K − x)` over `x ≥ 0` iff `q = max 0 (K/2)`. -/
theorem ne_ks_br_iff (K q : ℝ) :
    (0 ≤ q ∧ ∀ x, 0 ≤ x → x * (K - x) ≤ q * (K - q)) ↔ q = max 0 (K / 2) := by
  constructor
  · rintro ⟨hq, h⟩
    rcases le_or_gt K 0 with hK | hK
    · rw [max_eq_left (by linarith)]
      have := h 0 le_rfl
      nlinarith
    · rw [max_eq_right (by linarith)]
      have := h (K / 2) (by linarith)
      nlinarith [sq_nonneg (q - K / 2)]
  · intro hq
    rcases le_or_gt K 0 with hK | hK
    · rw [max_eq_left (by linarith)] at hq
      subst hq
      exact ⟨le_rfl, fun x hx => by nlinarith⟩
    · rw [max_eq_right (by linarith)] at hq
      subst hq
      exact ⟨by linarith, fun x _ => by nlinarith [sq_nonneg (x - K / 2)]⟩

/-- **Nash equilibrium in outputs given expectations** (Tirole, §10.6.2, pp. 408-409, fn 49):
the expectations `e₁`, `e₂` are fixed (consumers do not observe outputs, so firms cannot
influence them), and each output `qᵢ ≥ 0` maximises `Πⁱ` over all outputs `x ≥ 0`. -/
def KsNash (v : ℝ → ℝ) (c e₁ e₂ q₁ q₂ : ℝ) : Prop :=
  0 ≤ q₁ ∧ 0 ≤ q₂ ∧ (∀ x, 0 ≤ x → ksProfit v c e₁ x q₂ ≤ ksProfit v c e₁ q₁ q₂) ∧
    ∀ x, 0 ≤ x → ksProfit v c e₂ x q₁ ≤ ksProfit v c e₂ q₂ q₁

/-- Bridge: `KsNash` is Ch 5's `IsNashPair` on the output set `[0, ∞)`. -/
theorem ne_ksNash_iff_isNashPair (v : ℝ → ℝ) (c e₁ e₂ : ℝ) (q₁ q₂ : Set.Ici (0 : ℝ)) :
    KsNash v c e₁ e₂ q₁ q₂ ↔ TIO.ShortRunPriceCompetition.IsNashPair
      (fun x y : Set.Ici (0 : ℝ) => ksProfit v c e₁ x y)
      (fun x y : Set.Ici (0 : ℝ) => ksProfit v c e₂ x y) q₁ q₂ := by
  constructor
  · rintro ⟨-, -, h1, h2⟩
    exact ⟨fun b => h1 b b.2, fun b => h2 b b.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨q₁.2, q₂.2, fun x hx => h1 ⟨x, hx⟩, fun x hx => h2 ⟨x, hx⟩⟩

/-- **Claim** (Tirole, §10.6.2, p. 409): the Nash equilibrium in outputs given expectations is
characterised by the global best responses `qᵢ = max 0 ((1 + v(eᵢ) − c − qⱼ)/2)`. -/
theorem claim_10_6_i_given (v : ℝ → ℝ) (c e₁ e₂ q₁ q₂ : ℝ) :
    KsNash v c e₁ e₂ q₁ q₂ ↔ q₁ = max 0 ((1 + v e₁ - c - q₂) / 2) ∧
      q₂ = max 0 ((1 + v e₂ - c - q₁) / 2) := by
  have e1 : ∀ x, ksProfit v c e₁ x q₂ = x * ((1 + v e₁ - c - q₂) - x) := fun x => by
    unfold ksProfit; ring
  have e2 : ∀ x, ksProfit v c e₂ x q₁ = x * ((1 + v e₂ - c - q₁) - x) := fun x => by
    unfold ksProfit; ring
  rw [← ne_ks_br_iff, ← ne_ks_br_iff]
  simp only [KsNash, e1, e2]
  tauto

/-- **Claim** (Tirole, §10.6.2, p. 409): with intercepts `Aᵢ = 1 + v(eᵢ) − c` satisfying
`2Aᵢ > Aⱼ`, the Nash equilibrium given expectations is unique and interior,
`qᵢ = (2Aᵢ − Aⱼ)/3`. -/
theorem claim_10_6_i_interior (v : ℝ → ℝ) (c e₁ e₂ q₁ q₂ : ℝ)
    (h1 : 1 + v e₂ - c < 2 * (1 + v e₁ - c)) (h2 : 1 + v e₁ - c < 2 * (1 + v e₂ - c)) :
    KsNash v c e₁ e₂ q₁ q₂ ↔ q₁ = (2 * (1 + v e₁ - c) - (1 + v e₂ - c)) / 3 ∧
      q₂ = (2 * (1 + v e₂ - c) - (1 + v e₁ - c)) / 3 := by
  rw [claim_10_6_i_given]
  set A₁ := 1 + v e₁ - c
  set A₂ := 1 + v e₂ - c
  constructor
  · rintro ⟨hq1, hq2⟩
    rcases le_total 0 ((A₁ - q₂) / 2) with r1 | r1 <;>
      rcases le_total 0 ((A₂ - q₁) / 2) with r2 | r2
    · rw [max_eq_right r1] at hq1; rw [max_eq_right r2] at hq2
      constructor <;> linarith
    · rw [max_eq_right r1] at hq1; rw [max_eq_left r2] at hq2
      exfalso; linarith
    · rw [max_eq_left r1] at hq1; rw [max_eq_right r2] at hq2
      exfalso; linarith
    · rw [max_eq_left r1] at hq1; rw [max_eq_left r2] at hq2
      exfalso; linarith
  · rintro ⟨rfl, rfl⟩
    constructor
    · rw [max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith)]; ring

/-- **Fulfilled-expectations equilibrium, incompatible products** (Tirole, §10.6.2, p. 409):
a Nash equilibrium in outputs given expectations with `qᵢᵉ = qᵢ`. -/
def KsFEE (v : ℝ → ℝ) (c q₁ q₂ : ℝ) : Prop :=
  KsNash v c q₁ q₂ q₁ q₂

/-- **Fulfilled-expectations equilibrium, compatible products** (Tirole, §10.6.2, p. 409): each
consumer values the network `v(q₁ᵉ + q₂ᵉ)`, with `qᵢᵉ = qᵢ`. -/
def KsFEECompat (v : ℝ → ℝ) (c q₁ q₂ : ℝ) : Prop :=
  KsNash v c (q₁ + q₂) (q₁ + q₂) q₁ q₂

/-- **Claim** (Tirole, §10.6.2, p. 409, Katz-Shapiro), incompatible case with linear
`v(q) = v₀ + βq`, `0 ≤ β < 1` and `m = 1 + v₀ − c > 0`: the fulfilled-expectations equilibrium
exists and is unique, `q₁ = q₂ = m/(3 − β)`. -/
theorem claim_10_6_i_incompat {v₀ β c : ℝ} (hm : 0 < 1 + v₀ - c) (hβ0 : 0 ≤ β) (hβ : β < 1)
    (q₁ q₂ : ℝ) :
    KsFEE (fun q => v₀ + β * q) c q₁ q₂ ↔
      q₁ = (1 + v₀ - c) / (3 - β) ∧ q₂ = (1 + v₀ - c) / (3 - β) := by
  have := hβ0
  set m := 1 + v₀ - c with hmdef
  set q := m / (3 - β) with hqdef
  have hq : q * (3 - β) = m := div_mul_cancel₀ m (by linarith : (0 : ℝ) < 3 - β).ne'
  have hqpos : 0 < q := by rw [hqdef]; exact div_pos hm (by linarith)
  unfold KsFEE
  rw [claim_10_6_i_given]
  have r1 : 1 + (v₀ + β * q₁) - c - q₂ = m + β * q₁ - q₂ := by rw [hmdef]; ring
  have r2 : 1 + (v₀ + β * q₂) - c - q₁ = m + β * q₂ - q₁ := by rw [hmdef]; ring
  rw [r1, r2]
  constructor
  · rintro ⟨hq1, hq2⟩
    rcases le_total 0 ((m + β * q₁ - q₂) / 2) with s1 | s1 <;>
      rcases le_total 0 ((m + β * q₂ - q₁) / 2) with s2 | s2
    · rw [max_eq_right s1] at hq1; rw [max_eq_right s2] at hq2
      have e : (q₁ - q₂) * (1 - β) = 0 := by linear_combination 2 * hq1 - 2 * hq2
      have hq12 : q₁ = q₂ := by
        rcases mul_eq_zero.1 e with e | e <;> [linarith; (exfalso; linarith)]
      subst hq12
      have e2 : (q₁ - q) * (3 - β) = 0 := by linear_combination 2 * hq1 - hq
      rcases mul_eq_zero.1 e2 with e2 | e2
      · exact ⟨by linarith, by linarith⟩
      · exfalso; linarith
    · rw [max_eq_right s1] at hq1; rw [max_eq_left s2] at hq2
      exfalso
      subst hq2
      nlinarith
    · rw [max_eq_left s1] at hq1; rw [max_eq_right s2] at hq2
      exfalso
      subst hq1
      nlinarith
    · rw [max_eq_left s1] at hq1; rw [max_eq_left s2] at hq2
      exfalso
      subst hq1; subst hq2
      linarith
  · rintro ⟨rfl, rfl⟩
    have e : (m + β * q - q) / 2 = q := by linear_combination (-1 / 2 : ℝ) * hq
    rw [e, max_eq_right hqpos.le]
    exact ⟨rfl, rfl⟩

/-- **Claim** (Tirole, §10.6.2, p. 409, Katz-Shapiro), compatible case with linear
`v(q) = v₀ + βq`, `0 ≤ β < 3/2` and `m = 1 + v₀ − c > 0`: the fulfilled-expectations equilibrium
exists and is unique, `q₁ = q₂ = m/(3 − 2β)`. -/
theorem claim_10_6_i_compat {v₀ β c : ℝ} (hm : 0 < 1 + v₀ - c) (hβ0 : 0 ≤ β) (hβ : β < 3 / 2)
    (q₁ q₂ : ℝ) :
    KsFEECompat (fun q => v₀ + β * q) c q₁ q₂ ↔
      q₁ = (1 + v₀ - c) / (3 - 2 * β) ∧ q₂ = (1 + v₀ - c) / (3 - 2 * β) := by
  have := hβ0
  set m := 1 + v₀ - c with hmdef
  set q := m / (3 - 2 * β) with hqdef
  have hq : q * (3 - 2 * β) = m :=
    div_mul_cancel₀ m (by linarith : (0 : ℝ) < 3 - 2 * β).ne'
  have hqpos : 0 < q := by rw [hqdef]; exact div_pos hm (by linarith)
  unfold KsFEECompat
  rw [claim_10_6_i_given]
  have r1 : 1 + (v₀ + β * (q₁ + q₂)) - c - q₂ = m + β * (q₁ + q₂) - q₂ := by rw [hmdef]; ring
  have r2 : 1 + (v₀ + β * (q₁ + q₂)) - c - q₁ = m + β * (q₁ + q₂) - q₁ := by rw [hmdef]; ring
  rw [r1, r2]
  constructor
  · rintro ⟨hq1, hq2⟩
    rcases le_total 0 ((m + β * (q₁ + q₂) - q₂) / 2) with s1 | s1 <;>
      rcases le_total 0 ((m + β * (q₁ + q₂) - q₁) / 2) with s2 | s2
    · rw [max_eq_right s1] at hq1; rw [max_eq_right s2] at hq2
      have hq12 : q₁ = q₂ := by linarith
      subst hq12
      have e2 : (q₁ - q) * (3 - 2 * β) = 0 := by linear_combination 2 * hq1 - hq
      rcases mul_eq_zero.1 e2 with e2 | e2
      · exact ⟨by linarith, by linarith⟩
      · exfalso; linarith
    · rw [max_eq_right s1] at hq1; rw [max_eq_left s2] at hq2
      exfalso
      subst hq2
      nlinarith
    · rw [max_eq_left s1] at hq1; rw [max_eq_right s2] at hq2
      exfalso
      subst hq1
      nlinarith
    · rw [max_eq_left s1] at hq1; rw [max_eq_left s2] at hq2
      exfalso
      subst hq1; subst hq2
      linarith
  · rintro ⟨rfl, rfl⟩
    have e : (m + β * (q + q) - q) / 2 = q := by linear_combination (-1 / 2 : ℝ) * hq
    rw [e, max_eq_right hqpos.le]
    exact ⟨rfl, rfl⟩

/-- **Claim** (Tirole, §10.6.2, p. 409, Katz-Shapiro): total output is higher in the compatible
case. For linear `v(q) = v₀ + βq` with `0 < β < 1` and `1 + v₀ − c > 0`, the total output of the
(unique) compatible fulfilled-expectations equilibrium strictly exceeds that of the (unique)
incompatible one. -/
theorem claim_10_6_i_total {v₀ β c : ℝ} (hm : 0 < 1 + v₀ - c) (hβ0 : 0 < β) (hβ : β < 1)
    {q₁ q₂ r₁ r₂ : ℝ} (hi : KsFEE (fun q => v₀ + β * q) c q₁ q₂)
    (hc : KsFEECompat (fun q => v₀ + β * q) c r₁ r₂) : q₁ + q₂ < r₁ + r₂ := by
  obtain ⟨h1, h2⟩ := (claim_10_6_i_incompat hm hβ0.le hβ q₁ q₂).1 hi
  obtain ⟨h3, h4⟩ := (claim_10_6_i_compat hm hβ0.le (by linarith) r₁ r₂).1 hc
  rw [h1, h2, h3, h4]
  have : (1 + v₀ - c) / (3 - β) < (1 + v₀ - c) / (3 - 2 * β) :=
    div_lt_div_of_pos_left hm (by linarith) (by linarith)
  linarith

/-- **Footnote 50** (Tirole, §10.6.2, p. 409): multiplicity of expectational equilibria can
arise in Cournot competition. With incompatible products and linear `v(q) = v₀ + βq`,
`1 ≤ β < 2`, `m = 1 + v₀ − c > 0`, both the symmetric profile `(m/(3 − β), m/(3 − β))` and the
monopoly corner `(m/(2 − β), 0)` are fulfilled-expectations equilibria (and they differ). -/
theorem footnote_10_50 {v₀ β c : ℝ} (hm : 0 < 1 + v₀ - c) (hβ1 : 1 ≤ β) (hβ2 : β < 2) :
    KsFEE (fun q => v₀ + β * q) c ((1 + v₀ - c) / (3 - β)) ((1 + v₀ - c) / (3 - β)) ∧
      KsFEE (fun q => v₀ + β * q) c ((1 + v₀ - c) / (2 - β)) 0 ∧
      (1 + v₀ - c) / (3 - β) ≠ (1 + v₀ - c) / (2 - β) := by
  set m := 1 + v₀ - c with hmdef
  have hq : m / (3 - β) * (3 - β) = m := div_mul_cancel₀ m (by linarith : (0 : ℝ) < 3 - β).ne'
  have hp : m / (2 - β) * (2 - β) = m := div_mul_cancel₀ m (by linarith : (0 : ℝ) < 2 - β).ne'
  have hqpos : 0 < m / (3 - β) := div_pos hm (by linarith)
  have hppos : 0 < m / (2 - β) := div_pos hm (by linarith)
  unfold KsFEE
  rw [claim_10_6_i_given, claim_10_6_i_given]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · have e : (1 + (v₀ + β * (m / (3 - β))) - c - m / (3 - β)) / 2 = m / (3 - β) := by
      rw [hmdef] at hq ⊢; linear_combination (-1 / 2 : ℝ) * hq
    rw [e, max_eq_right hqpos.le]
  · have e : (1 + (v₀ + β * (m / (3 - β))) - c - m / (3 - β)) / 2 = m / (3 - β) := by
      rw [hmdef] at hq ⊢; linear_combination (-1 / 2 : ℝ) * hq
    rw [e, max_eq_right hqpos.le]
  · have e : (1 + (v₀ + β * (m / (2 - β))) - c - 0) / 2 = m / (2 - β) := by
      rw [hmdef] at hp ⊢; linear_combination (-1 / 2 : ℝ) * hp
    rw [e, max_eq_right hppos.le]
  · rw [max_eq_left]
    have : m ≤ m / (2 - β) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    rw [hmdef] at this ⊢
    linarith
  · intro he
    have h' : m / (3 - β) < m / (2 - β) := div_lt_div_of_pos_left hm (by linarith) (by linarith)
    linarith

end TIO.ResearchDevelopment

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Patent licensing and research joint ventures

Tirole, §10.8 (Supplementary Section, pp. 410-414), footnotes 51-56, Exercises 10.9 and 10.10
and their Answers (p. 418).

* **Drastic innovation, monopoly manufacturer** (§10.8.2.1). A licensor without production
  capability offers a two-part tariff `A + Rq`; the licensee keeps the old technology, so its
  effective cost is `min(c̲ + R, c̄)`. The contract `{A = Πᵐ(c̲) − Πᵐ(c̄), R = 0}` is globally
  optimal over all `(A, R)` (`claim_10_8_a`); under a unique monopoly price and a strictly
  monotone `pᵐ` every optimal contract has `R = 0` (`exercise_10_9`), with a linear instance.
  Joint profit is maximal at `R = 0` (`claim_10_8_b`); the patent's value is `Vᵐ`
  (`claim_10_8_c`). With several manufacturers industry profit is at most `Πᵐ(c̲)`, attained by
  an exclusive transfer, while licensing two Bertrand competitors dissipates the rent
  (`claim_10_8_d`, via Ch 5's Bertrand equilibrium).
* **Nondrastic innovation, Cournot duopoly** (§10.8.2.2). A royalty `R = c̄ − c̲` leaves the
  Cournot equilibrium unchanged and raises the licensor's payoff by `(c̄ − c̲)q₂`
  (`claim_10_8_e`, Ch 5's `IsCourEqm`). Fixed-fee licensing occurs iff it raises industry
  profit (`claim_10_8_f`); it never does for a drastic innovation; in linear Cournot it does
  iff `c̄ − c̲ < 2(a − c̲)/5`; nor for almost-drastic innovations, by continuity of the profits
  in `c̄` at the drastic boundary (`claim_10_8_f_almost_drastic`, linear instance
  `claim_10_8_f_almost_drastic_linear`). Exercise 10.10 is proved to first order from Fréchet
  differentiability of industry profit at `(c̄, c̄)` and symmetry (`exercise_10_10`), with a
  linear Cournot instance.
* **Welfare** (p. 413). Privately desirable licensing is socially desirable when output does not
  fall (`claim_10_8_g`); the converse fails (`claim_10_8_g_converse`, linear Cournot); footnote
  55's derivative is the left derivative at `c₂ = pᵐ(c₁)` (`footnote_10_55`, with instance).
* **Ex ante licensing** (§10.8.3) in present-value units (`claim_10_8_i`); research joint
  ventures (§10.8.4): the Bertrand ancillary-restraint example (`claim_10_8_k`) and footnote 56
  (`footnote_10_56`).

Departures (see the corrections file): the participation constraint uses the old-technology
option `min(c̲ + R, c̄)`; the auction of §10.8.2.1 is represented by the bidders' common
willingness to pay; "almost-drastic" and Exercise 10.10 are made precise as above; footnote 55
shows that licensing can be socially undesirable, not the converse stated in the text.
-/

namespace TIO.ResearchDevelopment

/-! ### §10.8.2.1 Drastic innovation: two-part tariffs (p. 411) -/

/-- The licensee's effective unit cost under royalty `R`: `min(c̲ + R, c̄)` (it may keep using
the old technology, available to all at `c̄`). -/
noncomputable def licEffCost (cl ch R : ℝ) : ℝ := min (cl + R) ch

/-- The licensee's profit flow net of the fixed fee under the contract `(A, R)`:
`Πᵐ(min(c̲ + R, c̄)) − A`. -/
noncomputable def licLicensee (D pm : ℝ → ℝ) (cl ch A R : ℝ) : ℝ :=
  viMonoProfit D pm (licEffCost cl ch R) - A

/-- The licensor's revenue flow under `(A, R)`: `A + R qᵐ(c̲ + R)` when the licensee uses the
new technology (`c̲ + R ≤ c̄`), `A` otherwise. -/
noncomputable def licLicensor (D pm : ℝ → ℝ) (cl ch A R : ℝ) : ℝ :=
  if cl + R ≤ ch then A + R * D (pm (cl + R)) else A

/-- The licensee accepts `(A, R)`: its profit is at least `Πᵐ(c̄)` (old technology). -/
def LicAccepts (D pm : ℝ → ℝ) (cl ch A R : ℝ) : Prop :=
  viMonoProfit D pm ch ≤ licLicensee D pm cl ch A R

/-- `(A, R)` is an optimal licensing contract: accepted, and no accepted contract gives the
licensor more revenue. -/
def LicOptimal (D pm : ℝ → ℝ) (cl ch A R : ℝ) : Prop :=
  LicAccepts D pm cl ch A R ∧
    ∀ A' R', LicAccepts D pm cl ch A' R' → licLicensor D pm cl ch A' R' ≤ licLicensor D pm cl ch A R

/-- With the new technology in use, the licensor's revenue under an accepted contract is at
most `(pᵐ(c̲ + R) − c̲)D(pᵐ(c̲ + R)) − Πᵐ(c̄)` (the integrated profit at the distorted price). -/
theorem lic_rev_le_new {D pm : ℝ → ℝ} {cl ch A R : ℝ} (h : cl + R ≤ ch)
    (hacc : LicAccepts D pm cl ch A R) :
    licLicensor D pm cl ch A R ≤
      (pm (cl + R) - cl) * D (pm (cl + R)) - viMonoProfit D pm ch := by
  unfold LicAccepts licLicensee licEffCost at hacc
  rw [min_eq_left h] at hacc
  unfold licLicensor viMonoProfit at *
  simp only [h, ↓reduceIte]
  linarith

/-- With the old technology in use, an accepted contract gives the licensor `A ≤ 0`. -/
theorem lic_rev_le_old {D pm : ℝ → ℝ} {cl ch A R : ℝ} (h : ¬ cl + R ≤ ch)
    (hacc : LicAccepts D pm cl ch A R) : licLicensor D pm cl ch A R ≤ 0 := by
  unfold LicAccepts licLicensee licEffCost at hacc
  rw [min_eq_right (le_of_lt (not_le.1 h))] at hacc
  unfold licLicensor
  simp only [h, ↓reduceIte]
  linarith

/-- The licensor's revenue under any accepted contract is at most `Πᵐ(c̲) − Πᵐ(c̄)`. -/
theorem lic_rev_le {D pm : ℝ → ℝ} (hm : IsMonoPriceFn D pm) {cl ch : ℝ} (hle : cl ≤ ch)
    (hnn : 0 ≤ D (pm ch)) {A R : ℝ} (hacc : LicAccepts D pm cl ch A R) :
    licLicensor D pm cl ch A R ≤ viMonoProfit D pm cl - viMonoProfit D pm ch := by
  by_cases h : cl + R ≤ ch
  · have h1 := lic_rev_le_new h hacc
    have h2 := hm cl (pm (cl + R))
    unfold viMonoProfit at *
    linarith
  · have h1 := lic_rev_le_old h hacc
    have h2 := vi_monoProfit_anti hm hle hnn
    linarith

/-- The contract `{A = Πᵐ(c̲) − Πᵐ(c̄), R = 0}` is accepted (with equality) and gives the
licensor `Πᵐ(c̲) − Πᵐ(c̄)`. -/
theorem lic_star {D pm : ℝ → ℝ} {cl ch : ℝ} (hle : cl ≤ ch) :
    licLicensee D pm cl ch (viMonoProfit D pm cl - viMonoProfit D pm ch) 0 =
        viMonoProfit D pm ch ∧
      licLicensor D pm cl ch (viMonoProfit D pm cl - viMonoProfit D pm ch) 0 =
        viMonoProfit D pm cl - viMonoProfit D pm ch := by
  have h : cl + 0 ≤ ch := by linarith
  refine ⟨?_, ?_⟩
  · unfold licLicensee licEffCost
    rw [min_eq_left h, add_zero]
    ring
  · unfold licLicensor
    simp only [zero_mul, add_zero, ite_self]

/-- **Claim** (Tirole, §10.8.2.1, p. 411). A firm specialising in R&D licenses a process
innovation `c̲ ≤ c̄` to a monopoly manufacturer with a two-part tariff `A + Rq`. The optimal
licensing contract is `{A = Πᵐ(c̲) − Πᵐ(c̄), R = 0}`: it is accepted, and it maximises the
licensor's revenue over ALL contracts `(A, R)` satisfying the participation constraint
`Πᵐ(min(c̲ + R, c̄)) − A ≥ Πᵐ(c̄)` (the licensee may keep the old technology). Hypotheses:
`pᵐ` is a monopoly price function and `D(pᵐ(c̄)) ≥ 0`. -/
theorem claim_10_8_a {D pm : ℝ → ℝ} (hm : IsMonoPriceFn D pm) {cl ch : ℝ} (hle : cl ≤ ch)
    (hnn : 0 ≤ D (pm ch)) :
    LicOptimal D pm cl ch (viMonoProfit D pm cl - viMonoProfit D pm ch) 0 ∧
      licLicensor D pm cl ch (viMonoProfit D pm cl - viMonoProfit D pm ch) 0 =
        viMonoProfit D pm cl - viMonoProfit D pm ch := by
  obtain ⟨h1, h2⟩ := lic_star (D := D) (pm := pm) hle
  refine ⟨⟨by unfold LicAccepts; rw [h1], fun A' R' hacc => ?_⟩, h2⟩
  rw [h2]
  exact lic_rev_le hm hle hnn hacc

/-- **Exercise 10.9** (Tirole, p. 411; Answer p. 418). The optimal licensing contract includes
`R = 0`. Precisely: `{A = Πᵐ(c̲) − Πᵐ(c̄), R = 0}` is optimal (`claim_10_8_a`), and if moreover
`pᵐ(c̲)` is the unique maximiser of `(p − c̲)D(p)`, `R ↦ pᵐ(c̲ + R)` takes the value `pᵐ(c̲)` only
at `R = 0`, and the innovation is valuable (`Πᵐ(c̄) < Πᵐ(c̲)`), then EVERY optimal contract has
`R = 0` and `A = Πᵐ(c̲) − Πᵐ(c̄)`. -/
theorem exercise_10_9 {D pm : ℝ → ℝ} (hm : IsMonoPriceFn D pm) {cl ch : ℝ} (hle : cl ≤ ch)
    (hnn : 0 ≤ D (pm ch)) :
    LicOptimal D pm cl ch (viMonoProfit D pm cl - viMonoProfit D pm ch) 0 ∧
      ((∀ p, (p - cl) * D p = viMonoProfit D pm cl → p = pm cl) →
        (∀ R, pm (cl + R) = pm cl → R = 0) →
        viMonoProfit D pm ch < viMonoProfit D pm cl →
        ∀ A R, LicOptimal D pm cl ch A R →
          R = 0 ∧ A = viMonoProfit D pm cl - viMonoProfit D pm ch) := by
  refine ⟨(claim_10_8_a hm hle hnn).1, fun hU hinj hgain A R hopt => ?_⟩
  have hge := hopt.2 _ 0 (claim_10_8_a hm hle hnn).1.1
  rw [(lic_star (D := D) (pm := pm) hle).2] at hge
  by_cases h : cl + R ≤ ch
  · have h1 := lic_rev_le_new h hopt.1
    have h2 := hm cl (pm (cl + R))
    have heq : (pm (cl + R) - cl) * D (pm (cl + R)) = viMonoProfit D pm cl := by
      unfold viMonoProfit at *
      linarith
    have hR : R = 0 := hinj R (hU _ heq)
    subst hR
    refine ⟨rfl, ?_⟩
    have hacc := hopt.1
    unfold LicAccepts licLicensee licEffCost at hacc
    rw [min_eq_left h, add_zero] at hacc
    unfold licLicensor at hge
    simp only [zero_mul, add_zero, ite_self] at hge
    linarith
  · have := lic_rev_le_old h hopt.1
    linarith

/-- Linear instance of the hypotheses of `exercise_10_9`: `D(p) = a − bp`, `b > 0`,
`c̲ < c̄`, `a > bc̄`. -/
theorem exercise_10_9_instance {a b cl ch : ℝ} (hb : 0 < b) (hlt : cl < ch) (hA : b * ch < a) :
    IsMonoPriceFn (viLinD a b) (viLinPm a b) ∧ 0 ≤ viLinD a b (viLinPm a b ch) ∧
      (∀ p, (p - cl) * viLinD a b p = viMonoProfit (viLinD a b) (viLinPm a b) cl →
        p = viLinPm a b cl) ∧
      (∀ R, viLinPm a b (cl + R) = viLinPm a b cl → R = 0) ∧
      viMonoProfit (viLinD a b) (viLinPm a b) ch < viMonoProfit (viLinD a b) (viLinPm a b) cl := by
  obtain ⟨hm, hprof⟩ := vi_lin_isMonoPriceFn (a := a) hb
  refine ⟨hm, ?_, fun p hp => ?_, fun R hR => ?_, ?_⟩
  · unfold viLinD viLinPm
    rw [mul_div_assoc', sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith
  · rw [hprof] at hp
    have key : (p - cl) * viLinD a b p =
        (a - b * cl) ^ 2 / (4 * b) - b * (p - viLinPm a b cl) ^ 2 := by
      unfold viLinD viLinPm; field_simp; ring
    rw [key] at hp
    have h0 : b * (p - viLinPm a b cl) ^ 2 = 0 := by linarith
    have : (p - viLinPm a b cl) ^ 2 = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h hb.ne'
      · exact h
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith
  · unfold viLinPm at hR
    rw [div_left_inj' (by positivity)] at hR
    have : b * R = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hb.ne'
    · exact h
  · rw [hprof, hprof]
    apply div_lt_div_of_pos_right _ (by positivity)
    nlinarith [mul_lt_mul_of_pos_left hlt hb]

/-- **Claim** (Tirole, §10.8.2.1, p. 411), the bilateral-monopoly remark, with the Answer to
Exercise 10.9 (p. 418). For a contract under which the new technology is used
(`c̲ + R ≤ c̄`), the two firms' total profit `licensor + licensee` is
`(pᵐ(c̲ + R) − c̲)D(pᵐ(c̲ + R))`, whatever `A`; it is at most `Πᵐ(c̲)` and equals `Πᵐ(c̲)`, the
vertically integrated profit, at `R = 0`. With `R = 0` every fee
`A ∈ [0, Πᵐ(c̲) − Πᵐ(c̄)]` gives the licensor at least `0` and the licensee at least `Πᵐ(c̄)`:
haggling is over `A`, not `R`. -/
theorem claim_10_8_b {D pm : ℝ → ℝ} (hm : IsMonoPriceFn D pm) {cl ch : ℝ} (hle : cl ≤ ch) :
    (∀ A R, cl + R ≤ ch →
      licLicensor D pm cl ch A R + licLicensee D pm cl ch A R =
          (pm (cl + R) - cl) * D (pm (cl + R)) ∧
        licLicensor D pm cl ch A R + licLicensee D pm cl ch A R ≤ viMonoProfit D pm cl) ∧
      (∀ A, licLicensor D pm cl ch A 0 + licLicensee D pm cl ch A 0 = viMonoProfit D pm cl) ∧
      ∀ A, 0 ≤ A → A ≤ viMonoProfit D pm cl - viMonoProfit D pm ch →
        0 ≤ licLicensor D pm cl ch A 0 ∧ LicAccepts D pm cl ch A 0 := by
  have hsum : ∀ A R, cl + R ≤ ch → licLicensor D pm cl ch A R + licLicensee D pm cl ch A R =
      (pm (cl + R) - cl) * D (pm (cl + R)) := fun A R h => by
    unfold licLicensor licLicensee licEffCost viMonoProfit
    rw [min_eq_left h]
    simp only [h, ↓reduceIte]
    ring
  have h0 : cl + 0 ≤ ch := by linarith
  refine ⟨fun A R h => ⟨hsum A R h, by rw [hsum A R h]; exact hm cl _⟩, fun A => ?_,
    fun A hA0 hA1 => ⟨?_, ?_⟩⟩
  · rw [hsum A 0 h0, add_zero]; rfl
  · unfold licLicensor; simp only [zero_mul, add_zero, ite_self]; exact hA0
  · unfold LicAccepts licLicensee licEffCost
    rw [min_eq_left h0, add_zero]
    linarith

/-- **Claim** (Tirole, §10.8.2.1, p. 412). The value of the patent for the R&D firm is `A` per
unit of time, i.e. `∫₀^∞ e^{−rt}A dt = A/r`. If the licensor appropriates the whole surplus
`A = Πᵐ(c̲) − Πᵐ(c̄)`, this is `Vᵐ`, the incentive of a firm merged with the manufacturer
(§10.1.2); if the manufacturer captures part of it (`A < Πᵐ(c̲) − Πᵐ(c̄)`), the incentive is
strictly smaller. -/
theorem claim_10_8_c {r : ℝ} (hr : 0 < r) (D pm : ℝ → ℝ) (cl ch : ℝ) :
    TIO.EntryAccommodationExit.pvTail r 0 (viMonoProfit D pm cl - viMonoProfit D pm ch) =
        viValueMonopoly r D pm cl ch ∧
      ∀ A, A < viMonoProfit D pm cl - viMonoProfit D pm ch →
        TIO.EntryAccommodationExit.pvTail r 0 A < viValueMonopoly r D pm cl ch := by
  refine ⟨vi_pvTail_zero hr _, fun A hA => ?_⟩
  rw [vi_pvTail_zero hr, viValueMonopoly]
  exact div_lt_div_of_pos_right hA hr

/-! ### §10.8.2.1 Drastic innovation, several manufacturers (p. 412) -/

/-- Industry profit (licensor plus manufacturers, royalties and fees being transfers) when the
market price is `p` and manufacturer `i` produces `qᵢ` at unit cost `cᵢ`:
`p D(p) − Σ cᵢqᵢ` with `Σ qᵢ = D(p)`. -/
noncomputable def licIndustry {ι : Type*} (s : Finset ι) (D : ℝ → ℝ) (p : ℝ) (q c : ι → ℝ) : ℝ :=
  p * D p - ∑ i ∈ s, c i * q i

/-- The upper bound on industry profit (Tirole, p. 412): whatever the licensing configuration,
if every unit is produced at a cost at least `c̲`, industry profit is at most `Πᵐ(c̲)`. -/
theorem lic_industry_le {ι : Type*} (s : Finset ι) {D pm : ℝ → ℝ} (hm : IsMonoPriceFn D pm)
    {cl p : ℝ} {q c : ι → ℝ} (hq : ∀ i ∈ s, 0 ≤ q i) (hc : ∀ i ∈ s, cl ≤ c i)
    (hsum : ∑ i ∈ s, q i = D p) : licIndustry s D p q c ≤ viMonoProfit D pm cl := by
  have h1 : cl * D p ≤ ∑ i ∈ s, c i * q i := by
    rw [← hsum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hc i hi) (hq i hi)
  have h2 := hm cl p
  unfold licIndustry viMonoProfit
  nlinarith

open TIO.ShortRunPriceCompetition MWG.MarketPower in
/-- **Claim** (Tirole, §10.8.2.1, p. 412), a drastic innovation (`pᵐ(c̲) ≤ c̄`) and `n > 1`
manufacturers at `c̄` competing in prices. (i) The specialised firm's profit is bounded by
`Πᵐ(c̲)`: industry profit is at most `Πᵐ(c̲)` in every licensing configuration. (ii) Before
the transfer two Bertrand manufacturers at `c̄` earn `0` (Ch 5's Bertrand paradox). (iii) After an
exclusive transfer at `R = 0` the licensee prices at `pᵐ(c̲)` and earns `Πᵐ(c̲)`, the rival `0`
(a Bertrand equilibrium for every rival price `p₂ > pᵐ(c̲)`, `p₂ ≥ c̄`): each manufacturer's
willingness to pay is `Πᵐ(c̲) − 0`, which an auction among them extracts, so the exclusive
transfer attains the bound. (iv) Licensing two manufacturers at `R = 0` gives the unique
Bertrand equilibrium price `c̲` and zero profit: the rent is dissipated. -/
theorem claim_10_8_d {D pm : ℝ → ℝ} (hT : IsTiroleDemand D) (hm : IsMonoPriceFn D pm)
    {cl ch : ℝ} (hdr : IsDrastic pm cl ch) (hDh : 0 < D ch) (hDl : 0 < D cl) :
    (∀ (s : Finset (Fin 2)) (p : ℝ) (q c : Fin 2 → ℝ), (∀ i ∈ s, 0 ≤ q i) →
        (∀ i ∈ s, cl ≤ c i) → ∑ i ∈ s, q i = D p → licIndustry s D p q c ≤ viMonoProfit D pm cl) ∧
      (IsBertrandEqm D ch ch ch ch ∧ mbProfit D ch ch ch = 0) ∧
      (∀ p₂, pm cl < p₂ → ch ≤ p₂ → IsBertrandEqm D cl ch (pm cl) p₂ ∧
        mbProfit D cl (pm cl) p₂ = viMonoProfit D pm cl ∧ mbProfit D ch p₂ (pm cl) = 0) ∧
      (IsBertrandEqm D cl cl cl cl ∧ (∀ p₁ p₂, IsBertrandEqm D cl cl p₁ p₂ → p₁ = cl ∧ p₂ = cl) ∧
        mbProfit D cl cl cl + mbProfit D cl cl cl = 0) := by
  obtain ⟨e1, -, e2⟩ := claim_5_1_c hT hDh
  obtain ⟨f1, f2, f3⟩ := claim_5_1_c hT hDl
  refine ⟨fun s p q c hq hc hs => lic_industry_le s hm hq hc hs, ⟨e1, e2⟩,
    fun p₂ h1 h2 => (exercise_5_1_iv_drastic hT (hm cl) hdr).1 p₂ h1 h2, f1, f2, by rw [f3]; ring⟩

/-! ### §10.8.2.2 Nondrastic innovation: royalties under Cournot (p. 412) -/

/-- The licensor's payoff in the Cournot duopoly when it licenses at the per-unit royalty `R`:
its own Cournot profit plus the royalty income `R q₂`. -/
def licRoyaltyPay (P C₁ : ℝ → ℝ) (R q₁ q₂ : ℝ) : ℝ :=
  TIO.ShortRunPriceCompetition.courProfit P C₁ q₁ q₂ + R * q₂

open TIO.ShortRunPriceCompetition in
/-- A Cournot equilibrium of the royalty-licensing market: the licensor's output maximises its
payoff including royalties (among nonnegative outputs), and the licensee's output is a Cournot
best response for its cost `C₂`, which includes the royalty. -/
def IsLicRoyaltyEqm (P C₁ C₂ : ℝ → ℝ) (R q₁ q₂ : ℝ) : Prop :=
  (0 ≤ q₁ ∧ ∀ y, 0 ≤ y → licRoyaltyPay P C₁ R y q₂ ≤ licRoyaltyPay P C₁ R q₁ q₂) ∧
    IsCourBR P C₂ q₁ q₂

open TIO.ShortRunPriceCompetition in
/-- **Claim** (Tirole, §10.8.2.2, p. 412). Cournot duopoly, any inverse demand `P`; the patent
holder (firm 1) has unit cost `c̲`, the rival `c̄`. Licensing the technology at the royalty
`R = c̄ − c̲` (no fixed fee) leaves the licensee's marginal cost `c̲ + R = c̄` unchanged; since the
royalty income `R q₂` does not depend on the licensor's own output, the Cournot equilibria with
licensing are exactly those without; the licensee's profit is unchanged and the licensor's rises
by `(c̄ − c̲)q₂`, strictly when `c̲ < c̄` and the licensee produces. So a licensing contract
Pareto-dominates no licensing. -/
theorem claim_10_8_e (P : ℝ → ℝ) (cl ch q₁ q₂ : ℝ) :
    (IsLicRoyaltyEqm P (fun x => cl * x) (fun x => (cl + (ch - cl)) * x) (ch - cl) q₁ q₂ ↔
      IsCourEqm P (fun x => cl * x) (fun x => ch * x) q₁ q₂) ∧
    licRoyaltyPay P (fun x => cl * x) (ch - cl) q₁ q₂ =
      courProfit P (fun x => cl * x) q₁ q₂ + (ch - cl) * q₂ ∧
    courProfit P (fun x => (cl + (ch - cl)) * x) q₂ q₁ = courProfit P (fun x => ch * x) q₂ q₁ ∧
    (cl < ch → 0 < q₂ → courProfit P (fun x => cl * x) q₁ q₂ <
      licRoyaltyPay P (fun x => cl * x) (ch - cl) q₁ q₂) := by
  have hC : (fun x : ℝ => (cl + (ch - cl)) * x) = fun x => ch * x := by funext x; ring
  rw [hC]
  refine ⟨?_, rfl, rfl, fun h1 h2 => ?_⟩
  · unfold IsLicRoyaltyEqm licRoyaltyPay IsCourEqm IsCourBR
    constructor
    · rintro ⟨⟨h0, h⟩, h'⟩
      exact ⟨⟨h0, fun y hy => by linarith [h y hy]⟩, h'⟩
    · rintro ⟨⟨h0, h⟩, h'⟩
      exact ⟨⟨h0, fun y hy => by linarith [h y hy]⟩, h'⟩
  · unfold licRoyaltyPay
    nlinarith [mul_pos (sub_pos.2 h1) h2]

open TIO.ShortRunPriceCompetition in
/-- Linear instance of `claim_10_8_e`: `P = a − Q`, a nondrastic innovation
(`pᵐ(c̲) = (a + c̲)/2 > c̄`, i.e. `a − 2c̄ + c̲ > 0`). The Cournot equilibrium
`((a − 2c̲ + c̄)/3, (a − 2c̄ + c̲)/3)` (Ch 8's `pp_cournot_lin`) is the licensing equilibrium, the
licensee produces a positive amount and the licensor strictly gains. -/
theorem claim_10_8_e_linear {a cl ch : ℝ} (hlt : cl < ch) (hnd : 0 < a - 2 * ch + cl) :
    ¬ IsDrastic (viLinPm a 1) cl ch ∧
    IsLicRoyaltyEqm (fun Q => a - Q) (fun x => cl * x) (fun x => (cl + (ch - cl)) * x) (ch - cl)
        ((a - 2 * cl + ch) / 3) ((a - 2 * ch + cl) / 3) ∧
      0 < (a - 2 * ch + cl) / 3 ∧
      courProfit (fun Q => a - Q) (fun x => cl * x) ((a - 2 * cl + ch) / 3)
          ((a - 2 * ch + cl) / 3) <
        licRoyaltyPay (fun Q => a - Q) (fun x => cl * x) (ch - cl) ((a - 2 * cl + ch) / 3)
          ((a - 2 * ch + cl) / 3) := by
  obtain ⟨heq, -, -⟩ := TIO.EntryAccommodationExit.pp_cournot_lin (a := a) (c₁ := cl) (c₂ := ch)
    (by linarith) hnd.le
  have hq : 0 < (a - 2 * ch + cl) / 3 := by linarith
  have e := claim_10_8_e (fun Q => a - Q) cl ch ((a - 2 * cl + ch) / 3) ((a - 2 * ch + cl) / 3)
  refine ⟨fun h => ?_, e.1.2 heq, hq, e.2.2.2 hlt hq⟩
  unfold IsDrastic viLinPm at h
  rw [div_le_iff₀ (by norm_num)] at h
  linarith

/-! ### §10.8.2.2 Fixed-fee licensing (pp. 412-413) -/

/-- **Claim** (Tirole, §10.8.2.2, p. 412), Katz-Shapiro: with a fixed fee `F` only, licensing
moves the two firms from profits `(Π₁, Π₂)` to `(L₁ + F, L₂ − F)`. A fee making both weakly
better off exists iff industry profit does not fall, and one making both strictly better off
exists iff industry profit rises: franchising occurs iff it raises industry profit. -/
theorem claim_10_8_f {P1 P2 L1 L2 : ℝ} :
    ((∃ F, P1 ≤ L1 + F ∧ P2 ≤ L2 - F) ↔ P1 + P2 ≤ L1 + L2) ∧
      ((∃ F, P1 < L1 + F ∧ P2 < L2 - F) ↔ P1 + P2 < L1 + L2) :=
  ⟨⟨fun ⟨_, h1, h2⟩ => by linarith, fun _ => ⟨P1 - L1, by linarith, by linarith⟩⟩,
    ⟨fun ⟨_, h1, h2⟩ => by linarith,
      fun _ => ⟨(P1 - L1 + L2 - P2) / 2, by linarith, by linarith⟩⟩⟩

/-- **Claim** (Tirole, §10.8.2.2, p. 412), the drastic case: "licensing would reduce industry
profit". A patent-holding manufacturer at `c̲` facing a rival at `c̄ ≥ pᵐ(c̲)` earns `Πᵐ(c̲)`
(the rival `0`, `claim_10_8_d`); after licensing, whatever the market outcome (price `p`, outputs
`qᵢ ≥ 0` at costs `cᵢ ≥ c̲`), the two firms' profits sum to at most `Πᵐ(c̲)`, so no fixed fee makes
both strictly better off: the invention is not licensed. -/
theorem claim_10_8_f_drastic {D pm : ℝ → ℝ} (hm : IsMonoPriceFn D pm) {cl p : ℝ}
    {q c : Fin 2 → ℝ} (hq : ∀ i, 0 ≤ q i) (hc : ∀ i, cl ≤ c i) (hs : ∑ i, q i = D p)
    {L1 L2 : ℝ} (hL : L1 + L2 = licIndustry Finset.univ D p q c) :
    ¬ ∃ F, viMonoProfit D pm cl < L1 + F ∧ 0 < L2 - F := by
  rw [claim_10_8_f.2, add_zero, hL, not_lt]
  exact lic_industry_le Finset.univ hm (fun i _ => hq i) (fun i _ => hc i) hs

open TIO.ShortRunPriceCompetition in
/-- **Claim** (Tirole, §10.8.2.2, p. 412), the drastic case in linear Cournot `P = a − Q`,
`c̲ < a`, `(a + c̲)/2 ≤ c̄`: without licensing the Cournot equilibrium is the monopoly
`((a − c̲)/2, 0)`; licensing at `c̲` gives `((a − c̲)/3, (a − c̲)/3)`, and industry profit falls
strictly, from `((a − c̲)/2)²` to `2((a − c̲)/3)²`. -/
theorem claim_10_8_f_drastic_linear {a cl ch : ℝ} (hcl : cl < a) (hdr : (a + cl) / 2 ≤ ch) :
    IsCourEqm (fun Q => a - Q) (fun x => cl * x) (fun x => ch * x) ((a - cl) / 2) 0 ∧
      IsCourEqm (fun Q => a - Q) (fun x => cl * x) (fun x => cl * x) ((a - cl) / 3)
        ((a - cl) / 3) ∧
      courIndustry (fun Q => a - Q) (fun x => cl * x) (fun x => cl * x) ((a - cl) / 3)
          ((a - cl) / 3) <
        courIndustry (fun Q => a - Q) (fun x => cl * x) (fun x => ch * x) ((a - cl) / 2) 0 := by
  obtain ⟨heq, -, -⟩ := TIO.EntryAccommodationExit.pp_cournot_lin (a := a) (c₁ := cl) (c₂ := cl)
    (by linarith) (by linarith)
  have e2 : (a - 2 * cl + cl) / 3 = (a - cl) / 3 := by ring
  rw [e2] at heq
  refine ⟨⟨⟨by linarith, fun y _ => ?_⟩, ⟨le_rfl, fun y hy => ?_⟩⟩, heq, ?_⟩
  · simp only [courProfit]
    nlinarith [sq_nonneg (y - (a - cl) / 2)]
  · simp only [courProfit]
    nlinarith [mul_nonneg hy (by linarith : (0 : ℝ) ≤ ch - (a + cl) / 2)]
  · simp only [courIndustry, courProfit]
    nlinarith [sq_pos_of_pos (sub_pos.2 hcl)]

open TIO.ShortRunPriceCompetition in
/-- **Claim** (Tirole, §10.8.2.2, pp. 412-413), nondrastic innovations in linear Cournot
`P = a − Q` with `c̲ ≤ c̄` and `a − 2c̄ + c̲ ≥ 0`. Fixed-fee licensing changes industry profit by
`(c̄ − c̲)(2(a − c̲) − 5(c̄ − c̲))/9`: it raises industry profit (licensing occurs, Katz-Shapiro's
"very similar costs") iff `0 < c̄ − c̲ < 2(a − c̲)/5`, and it lowers it for the almost-drastic
innovations `2(a − c̲)/5 < c̄ − c̲ ≤ (a − c̲)/2`. -/
theorem claim_10_8_f_linear {a cl ch : ℝ} (hle : cl ≤ ch) (hnd : 0 ≤ a - 2 * ch + cl) :
    IsCourEqm (fun Q => a - Q) (fun x => cl * x) (fun x => ch * x) ((a - 2 * cl + ch) / 3)
        ((a - 2 * ch + cl) / 3) ∧
      IsCourEqm (fun Q => a - Q) (fun x => cl * x) (fun x => cl * x) ((a - cl) / 3)
        ((a - cl) / 3) ∧
      courIndustry (fun Q => a - Q) (fun x => cl * x) (fun x => cl * x) ((a - cl) / 3)
          ((a - cl) / 3) -
        courIndustry (fun Q => a - Q) (fun x => cl * x) (fun x => ch * x) ((a - 2 * cl + ch) / 3)
          ((a - 2 * ch + cl) / 3) = (ch - cl) * (2 * (a - cl) - 5 * (ch - cl)) / 9 ∧
      (0 < ch - cl → ch - cl < 2 * (a - cl) / 5 →
        courIndustry (fun Q => a - Q) (fun x => cl * x) (fun x => ch * x) ((a - 2 * cl + ch) / 3)
            ((a - 2 * ch + cl) / 3) <
          courIndustry (fun Q => a - Q) (fun x => cl * x) (fun x => cl * x) ((a - cl) / 3)
            ((a - cl) / 3)) ∧
      (2 * (a - cl) / 5 < ch - cl →
        courIndustry (fun Q => a - Q) (fun x => cl * x) (fun x => cl * x) ((a - cl) / 3)
            ((a - cl) / 3) <
          courIndustry (fun Q => a - Q) (fun x => cl * x) (fun x => ch * x) ((a - 2 * cl + ch) / 3)
            ((a - 2 * ch + cl) / 3)) := by
  obtain ⟨heq1, -, -⟩ := TIO.EntryAccommodationExit.pp_cournot_lin (a := a) (c₁ := cl)
    (c₂ := ch) (by linarith) hnd
  obtain ⟨heq2, -, -⟩ := TIO.EntryAccommodationExit.pp_cournot_lin (a := a) (c₁ := cl)
    (c₂ := cl) (by linarith) (by linarith)
  have e2 : (a - 2 * cl + cl) / 3 = (a - cl) / 3 := by ring
  rw [e2] at heq2
  have hdiff : courIndustry (fun Q => a - Q) (fun x => cl * x) (fun x => cl * x) ((a - cl) / 3)
        ((a - cl) / 3) -
      courIndustry (fun Q => a - Q) (fun x => cl * x) (fun x => ch * x) ((a - 2 * cl + ch) / 3)
        ((a - 2 * ch + cl) / 3) = (ch - cl) * (2 * (a - cl) - 5 * (ch - cl)) / 9 := by
    simp only [courIndustry, courProfit]; ring
  refine ⟨heq1, heq2, hdiff, fun h1 h2 => ?_, fun h => ?_⟩
  · have : 0 < (ch - cl) * (2 * (a - cl) - 5 * (ch - cl)) := mul_pos h1 (by linarith)
    linarith
  · have h0 : 0 < ch - cl := by linarith
    have : (ch - cl) * (2 * (a - cl) - 5 * (ch - cl)) < 0 := mul_neg_of_pos_of_neg h0 (by linarith)
    linarith

/-- **Claim** (Tirole, §10.8.2.2, p. 412), "also for almost-drastic innovations": a continuity
version for general demand. Let `Π₁(c̄), Π₂(c̄)` be the two firms' profits without licensing and
`L₁(c̄), L₂(c̄)` with licensing, as functions of the old cost `c̄`, continuous from the
nondrastic side (`c̄ ≤ c̄₀`) at the drastic boundary `c̄₀ = pᵐ(c̲)`, where licensing strictly
lowers industry profit (as in the drastic case, `claim_10_8_f_drastic_linear`). Then for all
`c̄ ≤ c̄₀` close enough to `c̄₀` licensing still strictly lowers industry profit, so no fixed fee
makes both firms even weakly better off: the innovation is not licensed. -/
theorem claim_10_8_f_almost_drastic {P1 P2 L1 L2 : ℝ → ℝ} {c0 : ℝ}
    (hP1 : ContinuousWithinAt P1 (Set.Iic c0) c0) (hP2 : ContinuousWithinAt P2 (Set.Iic c0) c0)
    (hL1 : ContinuousWithinAt L1 (Set.Iic c0) c0) (hL2 : ContinuousWithinAt L2 (Set.Iic c0) c0)
    (hstrict : L1 c0 + L2 c0 < P1 c0 + P2 c0) :
    ∀ᶠ ch in nhdsWithin c0 (Set.Iic c0), L1 ch + L2 ch < P1 ch + P2 ch ∧
      ¬ ∃ F, P1 ch ≤ L1 ch + F ∧ P2 ch ≤ L2 ch - F := by
  have hc : ContinuousWithinAt (fun ch => P1 ch + P2 ch - (L1 ch + L2 ch)) (Set.Iic c0) c0 :=
    (hP1.add hP2).sub (hL1.add hL2)
  have hev := Filter.Tendsto.eventually hc (lt_mem_nhds (sub_pos.2 hstrict))
  filter_upwards [hev] with ch h
  have h' : L1 ch + L2 ch < P1 ch + P2 ch := by linarith
  refine ⟨h', fun hF => ?_⟩
  have := claim_10_8_f.1.1 hF
  linarith

open TIO.ShortRunPriceCompetition in
/-- **Claim** (Tirole, §10.8.2.2, p. 412), almost-drastic innovations in linear Cournot
`P = a − Q`, `c̲ < a`: the hypotheses of `claim_10_8_f_almost_drastic` hold at the drastic
boundary `c̄₀ = (a + c̲)/2` (interior Cournot profits without licensing, `((a − c̲)/3)²` each with
licensing; industry profit `(a − c̲)²/4 > 2(a − c̲)²/9` at `c̄₀`), so licensing does not occur for
`c̄ ≤ c̄₀` near `c̄₀`. In agreement with `claim_10_8_f_linear`, the one-sided neighbourhood
`(c̲ + 2(a − c̲)/5, c̄₀]` qualifies explicitly. -/
theorem claim_10_8_f_almost_drastic_linear {a cl : ℝ} (hcl : cl < a) :
    (∀ᶠ ch in nhdsWithin ((a + cl) / 2) (Set.Iic ((a + cl) / 2)),
      courIndustry (fun Q => a - Q) (fun x => cl * x) (fun x => cl * x) ((a - cl) / 3)
          ((a - cl) / 3) <
        courIndustry (fun Q => a - Q) (fun x => cl * x) (fun x => ch * x)
          ((a - 2 * cl + ch) / 3) ((a - 2 * ch + cl) / 3) ∧
      ¬ ∃ F, courProfit (fun Q => a - Q) (fun x => cl * x) ((a - 2 * cl + ch) / 3)
            ((a - 2 * ch + cl) / 3) ≤
          courProfit (fun Q => a - Q) (fun x => cl * x) ((a - cl) / 3) ((a - cl) / 3) + F ∧
        courProfit (fun Q => a - Q) (fun x => ch * x) ((a - 2 * ch + cl) / 3)
            ((a - 2 * cl + ch) / 3) ≤
          courProfit (fun Q => a - Q) (fun x => cl * x) ((a - cl) / 3) ((a - cl) / 3) - F) ∧
      Set.Ioc (cl + 2 * (a - cl) / 5) ((a + cl) / 2) ∈
        nhdsWithin ((a + cl) / 2) (Set.Iic ((a + cl) / 2)) ∧
      ∀ ch ∈ Set.Ioc (cl + 2 * (a - cl) / 5) ((a + cl) / 2),
        courIndustry (fun Q => a - Q) (fun x => cl * x) (fun x => cl * x) ((a - cl) / 3)
            ((a - cl) / 3) <
          courIndustry (fun Q => a - Q) (fun x => cl * x) (fun x => ch * x)
            ((a - 2 * cl + ch) / 3) ((a - 2 * ch + cl) / 3) := by
  have hcont : ∀ f : ℝ → ℝ, Continuous f →
      ContinuousWithinAt f (Set.Iic ((a + cl) / 2)) ((a + cl) / 2) :=
    fun f hf => hf.continuousWithinAt
  have hm := claim_10_8_f_almost_drastic (c0 := (a + cl) / 2)
    (P1 := fun ch => courProfit (fun Q => a - Q) (fun x => cl * x) ((a - 2 * cl + ch) / 3)
      ((a - 2 * ch + cl) / 3))
    (P2 := fun ch => courProfit (fun Q => a - Q) (fun x => ch * x) ((a - 2 * ch + cl) / 3)
      ((a - 2 * cl + ch) / 3))
    (L1 := fun _ => courProfit (fun Q => a - Q) (fun x => cl * x) ((a - cl) / 3) ((a - cl) / 3))
    (L2 := fun _ => courProfit (fun Q => a - Q) (fun x => cl * x) ((a - cl) / 3) ((a - cl) / 3))
    (hcont _ (by unfold courProfit; fun_prop)) (hcont _ (by unfold courProfit; fun_prop))
    (hcont _ continuous_const) (hcont _ continuous_const) (by
      simp only [courProfit]
      nlinarith [sq_pos_of_pos (sub_pos.2 hcl)])
  refine ⟨hm, Ioc_mem_nhdsLE (by linarith), fun ch hch => ?_⟩
  exact (claim_10_8_f_linear (a := a) (cl := cl) (ch := ch) (by linarith [hch.1])
    (by linarith [hch.2])).2.2.2.2 (by linarith [hch.1])

/-! ### Exercise 10.10 (p. 413; Answer p. 418) -/

/-- The value of a continuous linear map `ℝ × ℝ → ℝ` in terms of its two partial values. -/
theorem lic_clm_apply (L : ℝ × ℝ →L[ℝ] ℝ) (u v : ℝ) :
    L (u, v) = u * L (1, 0) + v * L (0, 1) := by
  have : ((u, v) : ℝ × ℝ) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- **Exercise 10.10** (Tirole, p. 413; Answer p. 418). Symmetric Cournot duopoly: firm `i`'s
equilibrium profit at costs `(c₁, c₂)` is `Πⁱ(c₁, c₂)`, with the symmetry
`Π²(c₁, c₂) = Π¹(c₂, c₁)`; industry profit `Π¹ + Π²` is (Fréchet) differentiable at `(c̄, c̄)`
with derivative `L`, and a small symmetric cost reduction raises industry profit:
`d/dc[Π¹(c, c) + Π²(c, c)] = L(1, 1) < 0`. Then (Answer) `∂/∂c₂[Π¹ + Π²] = L(0, 1) = L(1, 1)/2 < 0`,
and for every small `ε > 0`, after firm 1 innovates at `c̲ = c̄ − ε`, licensing (bringing firm
2's cost to `c̄ − ε`) strictly raises industry profit, so a fixed fee making both firms strictly
better off exists: licensing occurs. -/
theorem exercise_10_10 {prof1 prof2 : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {ch : ℝ}
    (hsym : ∀ x y, prof2 (x, y) = prof1 (y, x))
    (hd : HasFDerivAt (fun z => prof1 z + prof2 z) L (ch, ch)) (hneg : L (1, 1) < 0) :
    L (0, 1) = L (1, 1) / 2 ∧ L (0, 1) < 0 ∧
      ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
        prof1 (ch - ε, ch) + prof2 (ch - ε, ch) < prof1 (ch - ε, ch - ε) + prof2 (ch - ε, ch - ε) ∧
        ∃ F, prof1 (ch - ε, ch) < prof1 (ch - ε, ch - ε) + F ∧
          prof2 (ch - ε, ch) < prof2 (ch - ε, ch - ε) - F := by
  set G : ℝ × ℝ → ℝ := fun z => prof1 z + prof2 z with hG
  have g1 : HasDerivAt (fun t : ℝ => (ch + t, ch)) ((1 : ℝ), (0 : ℝ)) 0 :=
    ((hasDerivAt_id' 0).const_add ch).prodMk (hasDerivAt_const 0 ch)
  have g2 : HasDerivAt (fun t : ℝ => (ch, ch + t)) ((0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const 0 ch).prodMk ((hasDerivAt_id' 0).const_add ch)
  have g3 : HasDerivAt (fun t : ℝ => (ch - t, ch - t)) ((-1 : ℝ), (-1 : ℝ)) 0 :=
    ((hasDerivAt_id' 0).const_sub ch).prodMk ((hasDerivAt_id' 0).const_sub ch)
  have g4 : HasDerivAt (fun t : ℝ => (ch - t, ch)) ((-1 : ℝ), (0 : ℝ)) 0 :=
    ((hasDerivAt_id' 0).const_sub ch).prodMk (hasDerivAt_const 0 ch)
  have d1 := hd.comp_hasDerivAt_of_eq 0 g1 (by simp)
  have d2 := hd.comp_hasDerivAt_of_eq 0 g2 (by simp)
  have d3 := hd.comp_hasDerivAt_of_eq 0 g3 (by simp)
  have d4 := hd.comp_hasDerivAt_of_eq 0 g4 (by simp)
  have hfun : (G ∘ fun t : ℝ => (ch + t, ch)) = G ∘ fun t : ℝ => (ch, ch + t) := by
    funext t
    simp only [Function.comp_apply, hG, hsym]
    ring
  rw [hfun] at d1
  have h10 : L (1, 0) = L (0, 1) := d1.unique d2
  have h11 := lic_clm_apply L 1 1
  have hhalf : L (0, 1) = L (1, 1) / 2 := by linarith
  have hneg01 : L (0, 1) < 0 := by linarith
  refine ⟨hhalf, hneg01, ?_⟩
  have hh := d3.sub d4
  have hpos : 0 < L (-1, -1) - L (-1, 0) := by
    rw [lic_clm_apply L (-1) (-1), lic_clm_apply L (-1) 0]
    linarith
  rw [hasDerivAt_iff_tendsto_slope] at hh
  have hev := hh.eventually (lt_mem_nhds hpos)
  have hsub : Set.Ioi (0 : ℝ) ⊆ {0}ᶜ := fun t ht => by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ne_of_gt ht
  have hev' := nhdsWithin_mono (0 : ℝ) hsub hev
  filter_upwards [hev', self_mem_nhdsWithin] with t ht ht0
  rw [slope_def_field] at ht
  simp only [Pi.sub_apply, Function.comp_apply, hG, sub_zero, sub_self] at ht
  have ht0' : (0 : ℝ) < t := ht0
  have hgt : prof1 (ch - t, ch) + prof2 (ch - t, ch) <
      prof1 (ch - t, ch - t) + prof2 (ch - t, ch - t) := by
    have := (div_pos_iff_of_pos_right ht0').1 ht
    linarith
  exact ⟨hgt, claim_10_8_f.2.2 hgt⟩

/-- Linear Cournot equilibrium profit of firm 1 at costs `z = (c₁, c₂)`, `P = a − Q`, interior
region: `((a − 2c₁ + c₂)/3)²`. -/
noncomputable def licLinProf1 (a : ℝ) (z : ℝ × ℝ) : ℝ := ((a - 2 * z.1 + z.2) / 3) ^ 2

/-- Linear Cournot equilibrium profit of firm 2 at costs `z = (c₁, c₂)`: `((a − 2c₂ + c₁)/3)²`. -/
noncomputable def licLinProf2 (a : ℝ) (z : ℝ × ℝ) : ℝ := ((a - 2 * z.2 + z.1) / 3) ^ 2

open TIO.ShortRunPriceCompetition in
/-- Instance of the hypotheses of `exercise_10_10`: linear Cournot `P = a − Q` with `a > c̄`.
On the region `a − 2cᵢ + cⱼ ≥ 0` the Cournot equilibrium profits are `licLinProf1`,
`licLinProf2` (Ch 8's `pp_cournot_lin`); they satisfy the symmetry, industry profit is
differentiable at `(c̄, c̄)` and `d/dc[Π¹(c, c) + Π²(c, c)] = −4(a − c̄)/9 < 0`. -/
theorem exercise_10_10_instance {a ch : ℝ} (hA : ch < a) :
    (∀ c₁ c₂, 0 ≤ a - 2 * c₁ + c₂ → 0 ≤ a - 2 * c₂ + c₁ →
      IsCourEqm (fun Q => a - Q) (fun q => c₁ * q) (fun q => c₂ * q) ((a - 2 * c₁ + c₂) / 3)
          ((a - 2 * c₂ + c₁) / 3) ∧
        courProfit (fun Q => a - Q) (fun q => c₁ * q) ((a - 2 * c₁ + c₂) / 3)
          ((a - 2 * c₂ + c₁) / 3) = licLinProf1 a (c₁, c₂) ∧
        courProfit (fun Q => a - Q) (fun q => c₂ * q) ((a - 2 * c₂ + c₁) / 3)
          ((a - 2 * c₁ + c₂) / 3) = licLinProf2 a (c₁, c₂)) ∧
      (∀ x y, licLinProf2 a (x, y) = licLinProf1 a (y, x)) ∧
      ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (fun z => licLinProf1 a z + licLinProf2 a z) L (ch, ch) ∧
        L (1, 1) = -4 * (a - ch) / 9 ∧ L (1, 1) < 0 := by
  refine ⟨fun c₁ c₂ h1 h2 => TIO.EntryAccommodationExit.pp_cournot_lin h1 h2,
    fun _ _ => rfl, ?_⟩
  set G : ℝ × ℝ → ℝ := fun z => licLinProf1 a z + licLinProf2 a z with hG
  have hdiff : DifferentiableAt ℝ G (ch, ch) := by
    rw [hG]; unfold licLinProf1 licLinProf2; fun_prop
  have hval : fderiv ℝ G (ch, ch) (1, 1) = -4 * (a - ch) / 9 := by
    have g : HasDerivAt (fun t : ℝ => (ch + t, ch + t)) ((1 : ℝ), (1 : ℝ)) 0 :=
      ((hasDerivAt_id' 0).const_add ch).prodMk ((hasDerivAt_id' 0).const_add ch)
    have d1 := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 g (by simp)
    have hfun : (G ∘ fun t : ℝ => (ch + t, ch + t)) = fun t => 2 * (((a - ch) - t) / 3) ^ 2 := by
      funext t
      simp only [Function.comp_apply, hG, licLinProf1, licLinProf2]
      ring
    rw [hfun] at d1
    have d2 : HasDerivAt (fun t : ℝ => 2 * (((a - ch) - t) / 3) ^ 2)
        (2 * ((2 : ℕ) * (((a - ch) - 0) / 3) ^ (2 - 1) * (-1 / 3))) 0 :=
      ((((hasDerivAt_id' 0).const_sub (a - ch)).div_const 3).pow 2).const_mul 2 |>.congr_deriv
        (by ring)
    rw [d1.unique d2]
    norm_num
    ring
  refine ⟨fderiv ℝ G (ch, ch), hdiff.hasFDerivAt, hval, ?_⟩
  rw [hval]
  linarith

/-- `exercise_10_10` applied to the linear Cournot instance: for small `ε > 0`, licensing the
innovation `c̄ − ε` to the rival strictly raises industry profit and a fixed fee makes both
firms strictly better off. -/
theorem exercise_10_10_linear {a ch : ℝ} (hA : ch < a) :
    ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      licLinProf1 a (ch - ε, ch) + licLinProf2 a (ch - ε, ch) <
          licLinProf1 a (ch - ε, ch - ε) + licLinProf2 a (ch - ε, ch - ε) ∧
        ∃ F, licLinProf1 a (ch - ε, ch) < licLinProf1 a (ch - ε, ch - ε) + F ∧
          licLinProf2 a (ch - ε, ch) < licLinProf2 a (ch - ε, ch - ε) - F := by
  obtain ⟨-, hsym, L, hL, -, hneg⟩ := exercise_10_10_instance hA
  exact (exercise_10_10 hsym hL hneg).2.2

/-! ### Social desirability of licensing (p. 413) -/

/-- Total surplus with outputs `q₁`, `q₂` at unit costs `c₁`, `c₂` and inverse demand `P`:
`∫₀^{q₁+q₂} P(Q) dQ − c₁q₁ − c₂q₂` (fees and royalties are transfers). -/
noncomputable def licWelfare (P : ℝ → ℝ) (q₁ q₂ c₁ c₂ : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..(q₁ + q₂), P x) - c₁ * q₁ - c₂ * q₂

/-- Consumer surplus at total output `Q`: `∫₀^Q P − Q P(Q)`. -/
noncomputable def licCS (P : ℝ → ℝ) (Q : ℝ) : ℝ := (∫ x in (0 : ℝ)..Q, P x) - Q * P Q

open TIO.ShortRunPriceCompetition in
/-- **Claim** (Tirole, §10.8.2.2, p. 413), Katz-Shapiro. (i) Welfare is consumer surplus plus
industry profit. (ii) With a nonincreasing inverse demand, consumer surplus does not fall when
total output grows. (iii) Hence if licensing is privately desirable (industry profit does not
fall, resp. rises) and industry output does not fall, welfare does not fall (resp. rises). -/
theorem claim_10_8_g {P : ℝ → ℝ} (hP : Antitone P) :
    (∀ q₁ q₂ c₁ c₂, licWelfare P q₁ q₂ c₁ c₂ = licCS P (q₁ + q₂) +
        courIndustry P (fun x => c₁ * x) (fun x => c₂ * x) q₁ q₂) ∧
      (∀ Q Q', 0 ≤ Q → Q ≤ Q' → licCS P Q ≤ licCS P Q') ∧
      ∀ q₁ q₂ c₁ c₂ q₁' q₂' c₁' c₂', 0 ≤ q₁ + q₂ → q₁ + q₂ ≤ q₁' + q₂' →
        (courIndustry P (fun x => c₁ * x) (fun x => c₂ * x) q₁ q₂ ≤
            courIndustry P (fun x => c₁' * x) (fun x => c₂' * x) q₁' q₂' →
          licWelfare P q₁ q₂ c₁ c₂ ≤ licWelfare P q₁' q₂' c₁' c₂') ∧
        (courIndustry P (fun x => c₁ * x) (fun x => c₂ * x) q₁ q₂ <
            courIndustry P (fun x => c₁' * x) (fun x => c₂' * x) q₁' q₂' →
          licWelfare P q₁ q₂ c₁ c₂ < licWelfare P q₁' q₂' c₁' c₂') := by
  have hdec : ∀ q₁ q₂ c₁ c₂, licWelfare P q₁ q₂ c₁ c₂ = licCS P (q₁ + q₂) +
      courIndustry P (fun x => c₁ * x) (fun x => c₂ * x) q₁ q₂ := fun q₁ q₂ c₁ c₂ => by
    simp only [licWelfare, licCS, courIndustry, courProfit]
    rw [add_comm q₂ q₁]
    ring
  have hcs : ∀ Q Q', 0 ≤ Q → Q ≤ Q' → licCS P Q ≤ licCS P Q' := fun Q Q' h0 hle => by
    have h1 := intervalIntegral.integral_mono_on hle (vi_iic Q Q' (P Q'))
      (hP.intervalIntegrable (a := Q) (b := Q')) (fun x hx => hP hx.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hP.intervalIntegrable (μ := MeasureTheory.volume) (a := 0) (b := Q))
      (hP.intervalIntegrable (μ := MeasureTheory.volume) (a := Q) (b := Q'))
    have h3 : P Q' ≤ P Q := hP hle
    unfold licCS
    nlinarith
  refine ⟨hdec, hcs, fun q₁ q₂ c₁ c₂ q₁' q₂' c₁' c₂' h0 hQ => ⟨fun hI => ?_, fun hI => ?_⟩⟩
  · rw [hdec, hdec]; linarith [hcs _ _ h0 hQ]
  · rw [hdec, hdec]; linarith [hcs _ _ h0 hQ]

/-- Welfare in linear Cournot `P = a − Q`: `a(q₁ + q₂) − (q₁ + q₂)²/2 − c₁q₁ − c₂q₂`. -/
theorem lic_lin_welfare (a q₁ q₂ c₁ c₂ : ℝ) :
    licWelfare (fun Q => a - Q) q₁ q₂ c₁ c₂ =
      a * (q₁ + q₂) - (q₁ + q₂) ^ 2 / 2 - c₁ * q₁ - c₂ * q₂ := by
  have := vi_lin_integral a 1 0 (q₁ + q₂)
  unfold viLinD at this
  simp only [one_mul] at this
  unfold licWelfare
  rw [this]
  ring

open TIO.ShortRunPriceCompetition in
/-- **Claim** (Tirole, §10.8.2.2, p. 413): "the converse does not hold; socially desirable
licensing may not occur". Linear Cournot `P = a − Q`, almost-drastic innovation
`2(a − c̲)/5 < c̄ − c̲` with `a − 2c̄ + c̲ ≥ 0`: fixed-fee licensing strictly lowers industry
profit (so it does not occur, `claim_10_8_f`), but strictly raises welfare, by
`(c̄ − c̲)(8(a − c̲) − 11(c̄ − c̲))/18`. -/
theorem claim_10_8_g_converse {a cl ch : ℝ} (hd : 2 * (a - cl) / 5 < ch - cl)
    (hnd : 0 ≤ a - 2 * ch + cl) :
    courIndustry (fun Q => a - Q) (fun x => cl * x) (fun x => cl * x) ((a - cl) / 3)
        ((a - cl) / 3) <
      courIndustry (fun Q => a - Q) (fun x => cl * x) (fun x => ch * x) ((a - 2 * cl + ch) / 3)
        ((a - 2 * ch + cl) / 3) ∧
    licWelfare (fun Q => a - Q) ((a - cl) / 3) ((a - cl) / 3) cl cl -
        licWelfare (fun Q => a - Q) ((a - 2 * cl + ch) / 3) ((a - 2 * ch + cl) / 3) cl ch =
      (ch - cl) * (8 * (a - cl) - 11 * (ch - cl)) / 18 ∧
    licWelfare (fun Q => a - Q) ((a - 2 * cl + ch) / 3) ((a - 2 * ch + cl) / 3) cl ch <
      licWelfare (fun Q => a - Q) ((a - cl) / 3) ((a - cl) / 3) cl cl := by
  have hpos : 0 < ch - cl := by linarith
  obtain ⟨-, -, -, -, hlow⟩ := claim_10_8_f_linear (a := a) (cl := cl) (ch := ch) (by linarith) hnd
  have hw : licWelfare (fun Q => a - Q) ((a - cl) / 3) ((a - cl) / 3) cl cl -
      licWelfare (fun Q => a - Q) ((a - 2 * cl + ch) / 3) ((a - 2 * ch + cl) / 3) cl ch =
      (ch - cl) * (8 * (a - cl) - 11 * (ch - cl)) / 18 := by
    rw [lic_lin_welfare, lic_lin_welfare]; ring
  refine ⟨hlow hd, hw, ?_⟩
  have : 0 < (ch - cl) * (8 * (a - cl) - 11 * (ch - cl)) := mul_pos hpos (by linarith)
  linarith

/-- The region of `claim_10_8_g_converse` is nonempty: `a = 10`, `c̲ = 0`, `c̄ = 9/2`. -/
theorem claim_10_8_g_converse_instance :
    2 * ((10 : ℝ) - 0) / 5 < 9 / 2 - 0 ∧ (0 : ℝ) ≤ 10 - 2 * (9 / 2) + 0 := by norm_num

/-- **Footnote 55** (Tirole, p. 413). Firm 1 has cost `c₁`; firm 2's cost `c₂` is lowered by
licensing to just under `pᵐ(c₁)`. Let `q₁(c₂)`, `q₂(c₂)` be the Cournot outputs, with
`q₂(pᵐ(c₁)) = 0` and market price `P(q₁ + q₂) = pᵐ(c₁)` at `c₂ = pᵐ(c₁)`. If `P` is continuous
and `q₁`, `q₂` have left derivatives `q₁'`, `q₂'` at `pᵐ(c₁)`, welfare
`W(c₂) = ∫₀^{q₁+q₂} P − c₁q₁ − c₂q₂` has left derivative `q₁'(pᵐ(c₁) − c₁)` there. Under
`q₁' > 0` and `pᵐ(c₁) > c₁`, welfare is strictly lower for every `c₂` slightly below
`pᵐ(c₁)`: such licensing is not socially desirable. (The derivative is one-sided: for
`c₂ ≥ pᵐ(c₁)`, `q₂ ≡ 0` and welfare is constant.) -/
theorem footnote_10_55 {P q₁ q₂ : ℝ → ℝ} (hP : Continuous P) {c₁ pm1 q₁' q₂' : ℝ}
    (hq₁ : HasDerivWithinAt q₁ q₁' (Set.Iic pm1) pm1)
    (hq₂ : HasDerivWithinAt q₂ q₂' (Set.Iic pm1) pm1) (h0 : q₂ pm1 = 0)
    (hprice : P (q₁ pm1 + q₂ pm1) = pm1) :
    HasDerivWithinAt (fun c₂ => licWelfare P (q₁ c₂) (q₂ c₂) c₁ c₂) (q₁' * (pm1 - c₁))
        (Set.Iic pm1) pm1 ∧
      (0 < q₁' → c₁ < pm1 → ∀ᶠ c₂ in nhdsWithin pm1 (Set.Iio pm1),
        licWelfare P (q₁ c₂) (q₂ c₂) c₁ c₂ < licWelfare P (q₁ pm1) (q₂ pm1) c₁ pm1) := by
  have hI : HasDerivAt (fun u => ∫ x in (0 : ℝ)..u, P x) (P (q₁ pm1 + q₂ pm1))
      (q₁ pm1 + q₂ pm1) := (hP.integral_hasStrictDerivAt 0 _).hasDerivAt
  have H := ((hI.comp_hasDerivWithinAt pm1 (hq₁.add hq₂)).sub (hq₁.const_mul c₁)).sub
    ((hasDerivWithinAt_id (s := Set.Iic pm1) (x := pm1)).mul hq₂)
  have hW : HasDerivWithinAt (fun c₂ => licWelfare P (q₁ c₂) (q₂ c₂) c₁ c₂) (q₁' * (pm1 - c₁))
      (Set.Iic pm1) pm1 := by
    unfold licWelfare
    refine H.congr_deriv ?_
    rw [hprice, h0, id]
    ring
  refine ⟨hW, fun hq hc => ?_⟩
  have hpos : 0 < q₁' * (pm1 - c₁) := mul_pos hq (by linarith)
  have hs := (hasDerivWithinAt_iff_tendsto_slope.1 hW)
  rw [Set.Iic_sdiff_right] at hs
  filter_upwards [hs.eventually (lt_mem_nhds hpos), self_mem_nhdsWithin] with c ht hc2
  rw [slope_def_field] at ht
  have hlt : c - pm1 < 0 := by have : c < pm1 := hc2; linarith
  have e : (licWelfare P (q₁ c) (q₂ c) c₁ c - licWelfare P (q₁ pm1) (q₂ pm1) c₁ pm1) /
      (c - pm1) * (c - pm1) =
      licWelfare P (q₁ c) (q₂ c) c₁ c - licWelfare P (q₁ pm1) (q₂ pm1) c₁ pm1 :=
    div_mul_cancel₀ _ hlt.ne
  have := mul_neg_of_pos_of_neg ht hlt
  linarith

/-- Firm 1's Cournot output in linear Cournot `P = a − Q` as a function of firm 2's cost `c₂`
(firm 1's cost `c₁`): `(a − 2c₁ + c₂)/3` if `c₂ ≤ pᵐ(c₁) = (a + c₁)/2`, else the monopoly
output `(a − c₁)/2`. -/
noncomputable def licQ1 (a c₁ c₂ : ℝ) : ℝ :=
  if c₂ ≤ (a + c₁) / 2 then (a - 2 * c₁ + c₂) / 3 else (a - c₁) / 2

/-- Firm 2's Cournot output: `(a − 2c₂ + c₁)/3` if `c₂ ≤ (a + c₁)/2`, else `0`. -/
noncomputable def licQ2 (a c₁ c₂ : ℝ) : ℝ :=
  if c₂ ≤ (a + c₁) / 2 then (a - 2 * c₂ + c₁) / 3 else 0

open TIO.ShortRunPriceCompetition in
/-- Instance of footnote 55: linear Cournot `P = a − Q`, `c₁ < a`. For every `c₂ ≥ c₁` the
outputs `licQ1`, `licQ2` form the Cournot equilibrium; at `c₂ = pᵐ(c₁) = (a + c₁)/2` (Ch 10's
`viLinPm`), `q₂ = 0`, the price is `pᵐ(c₁)`, and the left derivatives are `q₁' = 1/3 > 0`,
`q₂' = −2/3`. Hence welfare has left derivative `(pᵐ(c₁) − c₁)/3 > 0` and is strictly lower
for `c₂` slightly below `pᵐ(c₁)`. -/
theorem footnote_10_55_instance {a c₁ : ℝ} (hc : c₁ < a) :
    (∀ c₂, c₁ ≤ c₂ → IsCourEqm (fun Q => a - Q) (fun x => c₁ * x) (fun x => c₂ * x)
      (licQ1 a c₁ c₂) (licQ2 a c₁ c₂)) ∧
    viLinPm a 1 c₁ = (a + c₁) / 2 ∧ c₁ < (a + c₁) / 2 ∧
    licQ2 a c₁ ((a + c₁) / 2) = 0 ∧
    a - (licQ1 a c₁ ((a + c₁) / 2) + licQ2 a c₁ ((a + c₁) / 2)) = (a + c₁) / 2 ∧
    HasDerivWithinAt (licQ1 a c₁) (1 / 3) (Set.Iic ((a + c₁) / 2)) ((a + c₁) / 2) ∧
    HasDerivWithinAt (licQ2 a c₁) (-2 / 3) (Set.Iic ((a + c₁) / 2)) ((a + c₁) / 2) ∧
    HasDerivWithinAt (fun c₂ => licWelfare (fun Q => a - Q) (licQ1 a c₁ c₂) (licQ2 a c₁ c₂) c₁ c₂)
      (1 / 3 * ((a + c₁) / 2 - c₁)) (Set.Iic ((a + c₁) / 2)) ((a + c₁) / 2) ∧
    0 < 1 / 3 * ((a + c₁) / 2 - c₁) ∧
    ∀ᶠ c₂ in nhdsWithin ((a + c₁) / 2) (Set.Iio ((a + c₁) / 2)),
      licWelfare (fun Q => a - Q) (licQ1 a c₁ c₂) (licQ2 a c₁ c₂) c₁ c₂ <
        licWelfare (fun Q => a - Q) (licQ1 a c₁ ((a + c₁) / 2)) (licQ2 a c₁ ((a + c₁) / 2)) c₁
          ((a + c₁) / 2) := by
  have hq1 : HasDerivWithinAt (licQ1 a c₁) (1 / 3) (Set.Iic ((a + c₁) / 2)) ((a + c₁) / 2) := by
    have h : HasDerivAt (fun x => (a - 2 * c₁ + x) / 3) (1 / 3) ((a + c₁) / 2) :=
      ((hasDerivAt_id' ((a + c₁) / 2)).const_add (a - 2 * c₁)).div_const 3
    refine h.hasDerivWithinAt.congr (fun y hy => ?_) ?_
    · simp only [licQ1, Set.mem_Iic.1 hy, ↓reduceIte]
    · simp only [licQ1, le_refl, ↓reduceIte]
  have hq2 : HasDerivWithinAt (licQ2 a c₁) (-2 / 3) (Set.Iic ((a + c₁) / 2)) ((a + c₁) / 2) := by
    have h : HasDerivAt (fun x => (a - 2 * x + c₁) / 3) (-2 / 3) ((a + c₁) / 2) := by
      have := ((((hasDerivAt_id' ((a + c₁) / 2)).const_mul 2).const_sub a).add_const c₁).div_const 3
      convert this using 1
      ring
    refine h.hasDerivWithinAt.congr (fun y hy => ?_) ?_
    · simp only [licQ2, Set.mem_Iic.1 hy, ↓reduceIte]
    · simp only [licQ2, le_refl, ↓reduceIte]
  have hz : licQ2 a c₁ ((a + c₁) / 2) = 0 := by
    simp only [licQ2, le_refl, ↓reduceIte]; ring
  have hpr : a - (licQ1 a c₁ ((a + c₁) / 2) + licQ2 a c₁ ((a + c₁) / 2)) = ((a + c₁) / 2) := by
    rw [hz]; simp only [licQ1, le_refl, ↓reduceIte]; ring
  have hcont : Continuous fun Q : ℝ => a - Q := by fun_prop
  obtain ⟨hW, hev⟩ := footnote_10_55 hcont (c₁ := c₁) hq1 hq2 hz hpr
  have hlt : c₁ < ((a + c₁) / 2) := by linarith
  refine ⟨fun c₂ hc₂ => ?_, by unfold viLinPm; ring, hlt, hz, hpr, hq1, hq2, hW,
    mul_pos (by norm_num) (by linarith), hev (by norm_num) hlt⟩
  by_cases h : c₂ ≤ ((a + c₁) / 2)
  · simp only [licQ1, licQ2, h, ↓reduceIte]
    exact (TIO.EntryAccommodationExit.pp_cournot_lin (by linarith)
      (by linarith)).1
  · simp only [licQ1, licQ2, h, ↓reduceIte]
    exact (claim_10_8_f_drastic_linear hc (by linarith)).1

/-! ### §10.8.3 Ex ante licensing (p. 413) -/

/-- **Claim** (Tirole, §10.8.3, p. 413), Gallini, Gallini-Winter. Firm 1 is a monopolist at
`c̲`; firm 2 can spend `K` (at date 0) to invent around the patent and obtain `c̲`; each
duopolist then earns the flow `Πᵈ`, worth `Πᵈ/r` (present-value units; Tirole's "`Πᵈ > K`"
compares `K` with this value). If `Πᵈ/r > K`, (i) firm 2 undertakes the R&D (it earns
`Πᵈ/r − K > 0` rather than `0`); (ii) an ex ante license for a per-period fee `f`, worth `f/r`,
with `0 ≤ f/r ≤ K` makes both firms weakly better off, and strictly when `0 < f/r < K`; joint
profit rises by exactly `K`; (iii) once licensed, firm 2 has no incentive to do the R&D. -/
theorem claim_10_8_i {r pd K f : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hpd : K < TIO.EntryAccommodationExit.pvTail r 0 pd) :
    0 < TIO.EntryAccommodationExit.pvTail r 0 pd - K ∧
      (0 ≤ f / r → f / r ≤ K →
        pd / r ≤ TIO.EntryAccommodationExit.pvTail r 0 pd + f / r ∧
        pd / r - K ≤ TIO.EntryAccommodationExit.pvTail r 0 pd - f / r) ∧
      (0 < f / r → f / r < K →
        pd / r < TIO.EntryAccommodationExit.pvTail r 0 pd + f / r ∧
        pd / r - K < TIO.EntryAccommodationExit.pvTail r 0 pd - f / r) ∧
      (pd / r + f / r) + (pd / r - f / r) - (pd / r + (pd / r - K)) = K ∧
      pd / r - f / r - K < pd / r - f / r := by
  have e := vi_pvTail_zero hr pd
  refine ⟨by linarith, fun h1 h2 => ⟨by linarith, by linarith⟩,
    fun h1 h2 => ⟨by linarith, by linarith⟩, by ring, by linarith⟩

/-! ### §10.8.4 Research joint ventures (pp. 413-414) -/

open TIO.ShortRunPriceCompetition MWG.MarketPower in
/-- **Claim** (Tirole, §10.8.4, p. 414). A process innovation giving `c̲` to two firms that
compete à la Bertrand creates no profit: the unique Bertrand equilibrium is `(c̲, c̲)` with zero
profits, so an RJV with R&D cost `K > 0` does not undertake the R&D. An ancillary restraint,
a royalty `ρ = pᵐ(c̲) − c̲` per unit paid to the venture, raises both marginal costs to `pᵐ(c̲)`:
the unique Bertrand equilibrium price is `pᵐ(c̲)`, the firms' operating profits are `0` and the
venture's royalty income on the total output `D(pᵐ(c̲))` is `Πᵐ(c̲)`, so the RJV undertakes the
R&D whenever `Πᵐ(c̲) > K`. -/
theorem claim_10_8_k {D pm : ℝ → ℝ} (hT : IsTiroleDemand D) {cl K : ℝ}
    (hDl : 0 < D cl) (hDm : 0 < D (pm cl)) :
    (IsBertrandEqm D cl cl cl cl ∧ (∀ p₁ p₂, IsBertrandEqm D cl cl p₁ p₂ → p₁ = cl ∧ p₂ = cl) ∧
      (0 < K → mbProfit D cl cl cl + mbProfit D cl cl cl - K < 0)) ∧
    (IsBertrandEqm D (cl + (pm cl - cl)) (cl + (pm cl - cl)) (pm cl) (pm cl) ∧
      (∀ p₁ p₂, IsBertrandEqm D (cl + (pm cl - cl)) (cl + (pm cl - cl)) p₁ p₂ →
        p₁ = pm cl ∧ p₂ = pm cl) ∧
      mbProfit D (pm cl) (pm cl) (pm cl) = 0 ∧
      (pm cl - cl) * (tieDemand D (pm cl) (pm cl) + tieDemand D (pm cl) (pm cl)) =
        viMonoProfit D pm cl ∧
      (K < viMonoProfit D pm cl →
        0 < mbProfit D (pm cl) (pm cl) (pm cl) + mbProfit D (pm cl) (pm cl) (pm cl) +
          (pm cl - cl) * (tieDemand D (pm cl) (pm cl) + tieDemand D (pm cl) (pm cl)) - K)) := by
  obtain ⟨e1, e2, e3⟩ := claim_5_1_c hT hDl
  have hc : cl + (pm cl - cl) = pm cl := by ring
  rw [hc]
  obtain ⟨f1, f2, f3⟩ := claim_5_1_c hT hDm
  have ht : (pm cl - cl) * (tieDemand D (pm cl) (pm cl) + tieDemand D (pm cl) (pm cl)) =
      viMonoProfit D pm cl := by
    simp only [tieDemand, lt_irrefl, ↓reduceIte, viMonoProfit]
    ring
  refine ⟨⟨e1, e2, fun hK => by rw [e3]; linarith⟩, f1, f2, f3, ht, fun hK => ?_⟩
  rw [f3, ht]
  linarith

/-- The two members' joint payoff in a patent race (footnote 56): R&D spendings `x₁`, `x₂`;
firm 1 wins with probability `ρ₁(x₁, x₂)`, firm 2 with `ρ₂(x₁, x₂)`, nobody otherwise; gross
profits `(W₁, L₂)`, `(L₁, W₂)`, `(N₁, N₂)` in the three outcomes. -/
def licRJVJoint (ρ₁ ρ₂ : ℝ → ℝ → ℝ) (W₁ L₁ W₂ L₂ N₁ N₂ x₁ x₂ : ℝ) : ℝ :=
  ρ₁ x₁ x₂ * (W₁ + L₂) + ρ₂ x₁ x₂ * (L₁ + W₂) + (1 - ρ₁ x₁ x₂ - ρ₂ x₁ x₂) * (N₁ + N₂) - x₁ - x₂

/-- **Footnote 56** (Tirole, p. 414). If the innovation merely redistributes profit (as in
Exercise 10.7, `exercise_10_7`: the innovator's gain equals the rival's loss, so industry
gross profit is the same `G` whoever wins or if nobody does), an RJV maximising the members'
joint profit does no R&D: the joint payoff is `G − x₁ − x₂`, uniquely maximised over
`x₁, x₂ ≥ 0` at `x₁ = x₂ = 0`, whatever the race technology `ρ₁`, `ρ₂`. -/
theorem footnote_10_56 (ρ₁ ρ₂ : ℝ → ℝ → ℝ) {W₁ L₁ W₂ L₂ N₁ N₂ G : ℝ} (h1 : W₁ + L₂ = G)
    (h2 : L₁ + W₂ = G) (h0 : N₁ + N₂ = G) :
    (∀ x₁ x₂, licRJVJoint ρ₁ ρ₂ W₁ L₁ W₂ L₂ N₁ N₂ x₁ x₂ = G - x₁ - x₂) ∧
      (∀ x₁ x₂, 0 ≤ x₁ → 0 ≤ x₂ →
        licRJVJoint ρ₁ ρ₂ W₁ L₁ W₂ L₂ N₁ N₂ x₁ x₂ ≤ licRJVJoint ρ₁ ρ₂ W₁ L₁ W₂ L₂ N₁ N₂ 0 0) ∧
      ∀ x₁ x₂, 0 ≤ x₁ → 0 ≤ x₂ →
        licRJVJoint ρ₁ ρ₂ W₁ L₁ W₂ L₂ N₁ N₂ x₁ x₂ = licRJVJoint ρ₁ ρ₂ W₁ L₁ W₂ L₂ N₁ N₂ 0 0 →
          x₁ = 0 ∧ x₂ = 0 := by
  have hj : ∀ x₁ x₂, licRJVJoint ρ₁ ρ₂ W₁ L₁ W₂ L₂ N₁ N₂ x₁ x₂ = G - x₁ - x₂ := fun x₁ x₂ => by
    unfold licRJVJoint; rw [h1, h2, h0]; ring
  refine ⟨hj, fun x₁ x₂ h₁ h₂ => ?_, fun x₁ x₂ h₁ h₂ he => ?_⟩
  · rw [hj, hj]; linarith
  · rw [hj, hj] at he
    exact ⟨by linarith, by linarith⟩

end TIO.ResearchDevelopment

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exercise 10.8 (v): when does the entrant adopt first?

Tirole, Exercise 10.8 (v), p. 404 (Answer p. 418), open-ended part: other payoff configurations
in which the (nonproprietary) new technology is adopted by the entrant first. Made precise in the
timing game of Exercise 10.8 (iv) (`TechnologyAdoption.lean`): flow profits `Π₀ᵐ`, `Π₁ᵐ`, `Π₁ᵈ`,
`Π₂ᵈ`, `Πᵈ`, an adoption-cost path `C` satisfying `TaCost`, and the optimal following dates
`T₁ᶠ`, `T₂ᶠ` of Exercise 10.8 (ii).

* **Gains from leading.** `ta8G₁ = L₁ − F₁` and `ta8G₂ = L₂ − F₂` on `[0, T₂ᶠ]`; the gap
  `G₁ − G₂ = (Π₁ᵐ − Π₁ᵈ − Π₂ᵈ)(e^{−rt} − e^{−rT₂ᶠ})/r − Δ` with the faster-second handicap `Δ`
  (`ta8Delta`, `exercise_10_8_v_gap`), `Δ = 0` iff the innovation is drastic for the entrant
  (`Π₁ᵈ = 0`), `Δ > 0` otherwise (`exercise_10_8_v_delta`).
* **Who adopts first.** `Ta8First lead other`: the leader's first date of willingness to lead
  (`Gₗ ≥ 0`) comes while the other firm has never been willing to lead (Fudenberg-Tirole
  preemption: the firm whose gain from leading turns nonnegative first adopts first). At most one
  firm is first (`ta8_first_exclusive`).
* **Drastic innovation (`Π₁ᵈ = 0`): an exact flow-profit characterisation.** If no firm wants to
  adopt at date `0`, the entrant adopts first iff the efficiency effect fails,
  `Π₁ᵐ < Π₁ᵈ + Π₂ᵈ`; the incumbent adopts first iff it holds strictly; with equality the two
  gains from leading coincide (`exercise_10_8_v_entrant_first_iff`).
* **Nondrastic innovation (`Π₁ᵈ > 0`).** The entrant's gain from leading exceeds the incumbent's
  at every date up to `T₂ᶠ` iff `(Π₁ᵐ − Π₁ᵈ − Π₂ᵈ)(1 − e^{−rT₂ᶠ})/r < Δ`
  (`exercise_10_8_v_dominance_iff`), and then the entrant adopts first
  (`exercise_10_8_v_nondrastic`); in particular whenever the efficiency effect fails or binds
  (`exercise_10_8_v_no_efficiency`, generalising `exercise_10_8_iv_entrant_first`). Under a strict
  efficiency effect either firm can be first (`exercise_10_8_v_handicap_instance`,
  `exercise_10_8_v_nondrastic_incumbent_instance`): the outcome is not a function of the sign of
  the efficiency effect alone.
* **The Answer's case.** A new technology that only lets the incumbent produce at its old cost
  `c̄` (`exercise_10_8_v`): instance `exercise_10_8_v_cbar_instance`.
-/

namespace TIO.ResearchDevelopment

open TIO.EntryAccommodationExit

/-- The incumbent's gain from leading at date `t ≤ T₂ᶠ` in Exercise 10.8 (Tirole, p. 404):
`G₁(t) = L₁(t) − F₁(t)` (`ta8L₁`, `ta8F₁`). -/
noncomputable def ta8G₁ (r P0m P1m Pd1 Pd : ℝ) (C : ℝ → ℝ) (T1 T2 t : ℝ) : ℝ :=
  ta8L₁ r P0m P1m Pd C T2 t - ta8F₁ r P0m Pd1 Pd C T1 t

/-- The entrant's gain from leading at date `t ≤ T₂ᶠ` in Exercise 10.8 (Tirole, p. 404):
`G₂(t) = L₂(t) − F₂` (`ta8L₂`, `ta8F₂`). -/
noncomputable def ta8G₂ (r Pd2 Pd : ℝ) (C : ℝ → ℝ) (T1 T2 t : ℝ) : ℝ :=
  ta8L₂ r Pd2 Pd C T1 t - ta8F₂ r Pd C T2

/-- The entrant's faster-second handicap `Δ = [G(T₁ᶠ) − G(T₂ᶠ)] + (Π₂ᵈ − Πᵈ)(e^{−rT₂ᶠ} −
e^{−rT₁ᶠ})/r` of `exercise_10_8_iv_gap`, where `G` is the incumbent's follower gain
(`ta_follower_pay`): what the incumbent loses relative to the entrant because it follows later. -/
noncomputable def ta8Delta (r Pd Pd1 Pd2 : ℝ) (C : ℝ → ℝ) (T1 T2 : ℝ) : ℝ :=
  (taLeader r ((Pd - Pd1) / r) C T1 - taLeader r ((Pd - Pd1) / r) C T2) +
    (Pd2 - Pd) * (Real.exp (-r * T2) - Real.exp (-r * T1)) / r

/-- "`lead` adopts first" in a preemption game with gains from leading `lead` and `other`
(modelling choice for Exercise 10.8 (iv)-(v), after Fudenberg-Tirole 1986): there is a date
`t ≥ 0` at which `lead` first becomes willing to lead (`lead t ≥ 0`, `lead < 0` before `t`) and
at which the other firm has never been willing to lead (`other < 0` on `[0, t]`). -/
def Ta8First (lead other : ℝ → ℝ) : Prop :=
  ∃ t, 0 ≤ t ∧ 0 ≤ lead t ∧ (∀ u, 0 ≤ u → u < t → lead u < 0) ∧
    ∀ u, 0 ≤ u → u ≤ t → other u < 0

/-- The first date of willingness. If `f` is continuous on `t ≥ 0` and `f s ≥ 0` at some
`s ≥ 0`, there is a first date `t ≤ s` with `f t ≥ 0`; `f < 0` before it, and `f t = 0` unless
`t = 0`. -/
theorem ta8_first_date {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) {s : ℝ} (hs : 0 ≤ s)
    (hfs : 0 ≤ f s) :
    ∃ t, 0 ≤ t ∧ t ≤ s ∧ 0 ≤ f t ∧ (∀ u, 0 ≤ u → u < t → f u < 0) ∧ (0 < t → f t = 0) := by
  set S := Set.Icc 0 s ∩ f ⁻¹' Set.Ici 0 with hS
  have hfI : ContinuousOn f (Set.Icc 0 s) := hf.mono Set.Icc_subset_Ici_self
  have hcl : IsClosed S := hfI.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hne : S.Nonempty := ⟨s, ⟨⟨hs, le_rfl⟩, hfs⟩⟩
  have hbdd : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
  have hmem : sInf S ∈ S := hcl.csInf_mem hne hbdd
  have hlow : ∀ u, 0 ≤ u → u < sInf S → f u < 0 := by
    intro u hu hlt
    by_contra hcon
    push Not at hcon
    have huS : u ∈ S := ⟨⟨hu, by linarith [hmem.1.2]⟩, hcon⟩
    linarith [csInf_le hbdd huS]
  refine ⟨sInf S, hmem.1.1, hmem.1.2, hmem.2, hlow, fun ht => ?_⟩
  have h0 := hlow 0 le_rfl ht
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hmem.1.1 (hf.mono Set.Icc_subset_Ici_self)
    (show (0 : ℝ) ∈ Set.Icc (f 0) (f (sInf S)) from ⟨h0.le, hmem.2⟩)
  have hcS : c ∈ S := ⟨⟨hc.1, by linarith [hc.2, hmem.1.2]⟩, by
    change (0 : ℝ) ≤ f c
    rw [hfc]⟩
  have := csInf_le hbdd hcS
  have hce : c = sInf S := le_antisymm hc.2 this
  rw [← hce, hfc]

/-- A sufficient condition for adopting first. If `lead` is continuous, strictly exceeds `other`
on `[0, s]`, is nonnegative at `s`, and `other` is negative at date `0`, then `lead` adopts first
(`Ta8First`). -/
theorem ta8_first_of_dom {lead other : ℝ → ℝ} (hl : ContinuousOn lead (Set.Ici 0)) {s : ℝ}
    (hs : 0 ≤ s) (hdom : ∀ u, 0 ≤ u → u ≤ s → other u < lead u) (hls : 0 ≤ lead s)
    (h0 : other 0 < 0) : Ta8First lead other := by
  obtain ⟨t, ht0, hts, hlt, hbefore, hzero⟩ := ta8_first_date hl hs hls
  refine ⟨t, ht0, hlt, hbefore, fun u hu hut => ?_⟩
  rcases hut.lt_or_eq with hut | hut
  · linarith [hdom u hu (by linarith), hbefore u hu hut]
  · rcases ht0.lt_or_eq with htp | htz
    · rw [hut] at hu ⊢
      linarith [hdom t hu hts, hzero htp]
    · rw [hut, ← htz]
      exact h0

/-- At most one firm adopts first: `Ta8First f g` and `Ta8First g f` are incompatible. -/
theorem ta8_first_exclusive {f g : ℝ → ℝ} (h1 : Ta8First f g) (h2 : Ta8First g f) : False := by
  obtain ⟨t, ht, hft, -, hg⟩ := h1
  obtain ⟨t', ht', hgt', -, hf⟩ := h2
  rcases le_total t t' with h | h
  · linarith [hf t ht h]
  · linarith [hg t' ht' h]

/-- **Exercise 10.8 (v), the gap** (Tirole, p. 404). The incumbent's gain from leading minus the
entrant's is `(Π₁ᵐ − Π₁ᵈ − Π₂ᵈ)(e^{−rt} − e^{−rT₂ᶠ})/r − Δ`: the efficiency effect, weighted by
the length of the incumbency before the entrant follows, minus the faster-second handicap `Δ`
(`exercise_10_8_iv_gap`). -/
theorem exercise_10_8_v_gap {r : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') (hr : 0 < r)
    {P0m P1m Pd Pd1 Pd2 T1 T2 : ℝ} (hd2 : Pd < Pd2) (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2)
    (h1 : r * C T1 + |C' T1| = Pd - Pd1) (h2 : r * C T2 + |C' T2| = Pd) (t : ℝ) :
    ta8G₁ r P0m P1m Pd1 Pd C T1 T2 t - ta8G₂ r Pd2 Pd C T1 T2 t =
      (P1m - Pd1 - Pd2) * (Real.exp (-r * t) - Real.exp (-r * T2)) / r -
        ta8Delta r Pd Pd1 Pd2 C T1 T2 :=
  (exercise_10_8_iv_gap (P0m := P0m) (P1m := P1m) h hr hd2 hT1 hT2 h1 h2).1 t

/-- **Exercise 10.8 (v), the handicap** (Tirole, p. 404). `Δ ≥ 0` when `Π₁ᵈ ≥ 0`; `Δ > 0` when the
innovation is nondrastic for the entrant (`Π₁ᵈ > 0`, so `T₂ᶠ < T₁ᶠ`); `Δ = 0` when it is drastic
(`Π₁ᵈ = 0`, so `T₁ᶠ = T₂ᶠ`). -/
theorem exercise_10_8_v_delta {r : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') (hr : 0 < r)
    {Pd Pd1 Pd2 T1 T2 : ℝ} (hd2 : Pd < Pd2) (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2)
    (h1 : r * C T1 + |C' T1| = Pd - Pd1) (h2 : r * C T2 + |C' T2| = Pd) :
    (0 ≤ Pd1 → 0 ≤ ta8Delta r Pd Pd1 Pd2 C T1 T2) ∧
      (0 < Pd1 → 0 < ta8Delta r Pd Pd1 Pd2 C T1 T2) ∧
      (Pd1 = 0 → ta8Delta r Pd Pd1 Pd2 C T1 T2 = 0) := by
  obtain ⟨-, hnn, hpos⟩ := exercise_10_8_iv_gap (P0m := 0) (P1m := 0) h hr hd2 hT1 hT2 h1 h2
  refine ⟨hnn, hpos, fun hz => ?_⟩
  subst hz
  have hTT : T1 = T2 := exercise_10_8_ii_weak h hr hT1 hT2 h1 h2
  unfold ta8Delta
  rw [hTT]
  ring

/-- **Exercise 10.8 (v), uniform dominance** (Tirole, p. 404). With `Π₁ᵈ ≥ 0`, the entrant's
gain from leading strictly exceeds the incumbent's at every date `t ∈ [0, T₂ᶠ]` iff the
innovation is nondrastic (`Π₁ᵈ > 0`) and the efficiency effect over the longest incumbency,
`(Π₁ᵐ − Π₁ᵈ − Π₂ᵈ)(1 − e^{−rT₂ᶠ})/r`, falls short of the handicap `Δ`. -/
theorem exercise_10_8_v_dominance_iff {r : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') (hr : 0 < r)
    {P0m P1m Pd Pd1 Pd2 T1 T2 : ℝ} (hd2 : Pd < Pd2) (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2)
    (h1 : r * C T1 + |C' T1| = Pd - Pd1) (h2 : r * C T2 + |C' T2| = Pd) (hd1 : 0 ≤ Pd1) :
    (∀ t, 0 ≤ t → t ≤ T2 → ta8G₁ r P0m P1m Pd1 Pd C T1 T2 t < ta8G₂ r Pd2 Pd C T1 T2 t) ↔
      0 < Pd1 ∧ (P1m - Pd1 - Pd2) * (1 - Real.exp (-r * T2)) / r <
        ta8Delta r Pd Pd1 Pd2 C T1 T2 := by
  have hgap := exercise_10_8_v_gap (P0m := P0m) (P1m := P1m) h hr hd2 hT1 hT2 h1 h2
  obtain ⟨-, hpos, hzero⟩ := exercise_10_8_v_delta h hr hd2 hT1 hT2 h1 h2
  constructor
  · intro hdom
    have hT := hdom T2 hT2 le_rfl
    have e := hgap T2
    rw [sub_self, mul_zero, zero_div, zero_sub] at e
    have hΔ : 0 < ta8Delta r Pd Pd1 Pd2 C T1 T2 := by linarith
    refine ⟨?_, ?_⟩
    · rcases hd1.lt_or_eq with hp | hp
      · exact hp
      · rw [hzero hp.symm] at hΔ
        exact absurd hΔ (lt_irrefl 0)
    · have h0 := hdom 0 le_rfl hT2
      have e0 := hgap 0
      rw [mul_zero, Real.exp_zero] at e0
      linarith
  · rintro ⟨hp, hlt⟩ t ht0 htT
    have e := hgap t
    have hΔ := hpos hp
    have hexp : Real.exp (-r * T2) ≤ Real.exp (-r * t) := Real.exp_le_exp.2 (by nlinarith)
    have hone : Real.exp (-r * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hk0 : 0 ≤ (Real.exp (-r * t) - Real.exp (-r * T2)) / r :=
      div_nonneg (by linarith) hr.le
    have hkK : (Real.exp (-r * t) - Real.exp (-r * T2)) / r ≤ (1 - Real.exp (-r * T2)) / r :=
      div_le_div_of_nonneg_right (by linarith) hr.le
    rw [mul_div_assoc] at e hlt
    rcases le_or_gt 0 (P1m - Pd1 - Pd2) with hE | hE
    · have := mul_le_mul_of_nonneg_left hkK hE
      linarith
    · have := mul_nonpos_of_nonpos_of_nonneg hE.le hk0
      linarith

/-- The entrant becomes willing to lead strictly before its following date. If `T₂ᶠ > 0` and
`T₂ᶠ ≤ T₁ᶠ`, then `G₂(s) > 0` at some `s ∈ [0, T₂ᶠ)`: `G₂(T₂ᶠ) ≥ 0` and
`G₂'(T₂ᶠ) = (Πᵈ − Π₂ᵈ)e^{−rT₂ᶠ} < 0` by the following condition of Exercise 10.8 (ii). -/
theorem ta8_entrant_gain_pos_before {r : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') (hr : 0 < r)
    {Pd Pd2 T1 T2 : ℝ} (hd2 : Pd < Pd2) (hT2 : 0 < T2) (hTT : T2 ≤ T1)
    (h2 : r * C T2 + |C' T2| = Pd) :
    ∃ s, 0 ≤ s ∧ s < T2 ∧ 0 < ta8G₂ r Pd2 Pd C T1 T2 s := by
  set E1 := Real.exp (-r * T1) with hE1
  set K := Pd * Real.exp (-r * T2) / r - C T2 * Real.exp (-r * T2) with hK
  have hfun : (fun t => ta8G₂ r Pd2 Pd C T1 T2 t) =
      fun t => Pd2 * (Real.exp (-r * t) - E1) / r + Pd * E1 / r -
        C t * Real.exp (-r * t) - K := by
    funext t
    exact ta8_phi2_eq hr Pd2 Pd C T1 T2 t
  have hE : HasDerivAt (fun t => Real.exp (-r * t)) (Real.exp (-r * T2) * (-r)) T2 := by
    have h1 : HasDerivAt (fun s => -r * s) (-r) T2 := by
      simpa using (hasDerivAt_id T2).const_mul (-r)
    exact h1.exp
  have hC := h.hasDeriv T2 hT2.le
  have hC' : C' T2 = r * C T2 - Pd := by
    rw [abs_of_neg (h.neg T2 hT2.le)] at h2
    linarith
  have hd : HasDerivAt (fun t => ta8G₂ r Pd2 Pd C T1 T2 t)
      ((Pd - Pd2) * Real.exp (-r * T2)) T2 := by
    rw [hfun]
    have := ((((hE.sub_const E1).const_mul Pd2).div_const r).add_const (Pd * E1 / r)).sub
      (hC.mul hE) |>.sub_const K
    convert this using 1
    rw [hC']
    field_simp
    ring
  have hneg : (Pd - Pd2) * Real.exp (-r * T2) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)
  have htend := hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE T2)
  have hev := (htend.eventually (gt_mem_nhds hneg)).and (Ioo_mem_nhdsLT hT2)
  obtain ⟨s, hsl, hs⟩ := hev.exists
  rw [slope_def_field] at hsl
  have hG2T : 0 ≤ ta8G₂ r Pd2 Pd C T1 T2 T2 := by
    unfold ta8G₂
    rw [ta8_phi2_eq hr]
    have : Real.exp (-r * T1) ≤ Real.exp (-r * T2) := Real.exp_le_exp.2 (by nlinarith)
    have e : Pd2 * (Real.exp (-r * T2) - Real.exp (-r * T1)) / r + Pd * Real.exp (-r * T1) / r -
        C T2 * Real.exp (-r * T2) - (Pd * Real.exp (-r * T2) / r - C T2 * Real.exp (-r * T2)) =
        (Pd2 - Pd) * (Real.exp (-r * T2) - Real.exp (-r * T1)) / r := by ring
    rw [e]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hr.le
  have hden : s - T2 < 0 := by linarith [hs.2]
  have hdiff : 0 < ta8G₂ r Pd2 Pd C T1 T2 s - ta8G₂ r Pd2 Pd C T1 T2 T2 := by
    by_contra hc
    push Not at hc
    have := div_nonneg_of_nonpos hc hden.le
    linarith
  exact ⟨s, hs.1.le, hs.2, by linarith⟩

/-- **Exercise 10.8 (v), drastic innovation: exactly when the entrant adopts first** (Tirole,
p. 404; Answer p. 418). Suppose the innovation is drastic for the entrant (`Π₁ᵈ = 0`: a
preempted incumbent earns nothing, so `T₁ᶠ = T₂ᶠ`), `Πᵈ < Π₂ᵈ`, `T₂ᶠ > 0`, and no firm wants to
adopt at date `0` (`G₁(0) < 0`, `G₂(0) < 0`). Then:
* the entrant adopts first iff the efficiency effect fails, `Π₁ᵐ < Π₁ᵈ + Π₂ᵈ`;
* the incumbent adopts first iff it holds strictly, `Π₁ᵈ + Π₂ᵈ < Π₁ᵐ`;
* if it binds, the two gains from leading coincide at every date (a tie: neither is first). -/
theorem exercise_10_8_v_entrant_first_iff {r : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') (hr : 0 < r)
    {P0m P1m Pd Pd2 T1 T2 : ℝ} (hd2 : Pd < Pd2) (hT1 : 0 ≤ T1) (hT2 : 0 < T2)
    (h1 : r * C T1 + |C' T1| = Pd - 0) (h2 : r * C T2 + |C' T2| = Pd)
    (h01 : ta8G₁ r P0m P1m 0 Pd C T1 T2 0 < 0) (h02 : ta8G₂ r Pd2 Pd C T1 T2 0 < 0) :
    (Ta8First (ta8G₂ r Pd2 Pd C T1 T2) (ta8G₁ r P0m P1m 0 Pd C T1 T2) ↔
        ¬ EfficiencyEffect P1m 0 Pd2) ∧
      (Ta8First (ta8G₁ r P0m P1m 0 Pd C T1 T2) (ta8G₂ r Pd2 Pd C T1 T2) ↔ 0 + Pd2 < P1m) ∧
      (P1m = 0 + Pd2 → ∀ t, ta8G₁ r P0m P1m 0 Pd C T1 T2 t = ta8G₂ r Pd2 Pd C T1 T2 t) := by
  have hTT : T1 = T2 := exercise_10_8_ii_weak h hr hT1 hT2.le h1 h2
  have hgap : ∀ t, ta8G₁ r P0m P1m 0 Pd C T1 T2 t - ta8G₂ r Pd2 Pd C T1 T2 t =
      (P1m - Pd2) * ((Real.exp (-r * t) - Real.exp (-r * T2)) / r) := by
    intro t
    rw [exercise_10_8_v_gap h hr hd2 hT1 hT2.le h1 h2 t,
      (exercise_10_8_v_delta h hr hd2 hT1 hT2.le h1 h2).2.2 rfl]
    ring
  have hk : ∀ t, t < T2 → 0 < (Real.exp (-r * t) - Real.exp (-r * T2)) / r :=
    fun t ht => div_pos (by linarith [pp_exp_lt hr ht]) hr
  have hk' : ∀ t, t ≤ T2 → 0 ≤ (Real.exp (-r * t) - Real.exp (-r * T2)) / r := by
    intro t ht
    have : Real.exp (-r * T2) ≤ Real.exp (-r * t) := Real.exp_le_exp.2 (by nlinarith)
    exact div_nonneg (by linarith) hr.le
  have hG2T : ta8G₂ r Pd2 Pd C T1 T2 T2 = 0 := by
    unfold ta8G₂
    rw [ta8_phi2_eq hr, hTT]
    ring
  have hG1T : ta8G₁ r P0m P1m 0 Pd C T1 T2 T2 = 0 := by
    have := hgap T2
    rw [sub_self, zero_div, mul_zero] at this
    linarith
  obtain ⟨s, hs0, hsT, hGs⟩ := ta8_entrant_gain_pos_before h hr hd2 hT2 hTT.ge h2
  have hc1 : ContinuousOn (ta8G₁ r P0m P1m 0 Pd C T1 T2) (Set.Ici 0) :=
    ta8_phi1_cont hr h P0m P1m 0 Pd T1 T2
  have hc2 : ContinuousOn (ta8G₂ r Pd2 Pd C T1 T2) (Set.Ici 0) :=
    ta8_phi2_cont hr h Pd2 Pd T1 T2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨t, ht0, hG2t, hbef, hG1⟩ heff
    unfold EfficiencyEffect at heff
    have htT : t ≤ T2 := by
      by_contra hc
      push Not at hc
      linarith [hbef T2 hT2.le hc]
    have e := hgap t
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ P1m - Pd2) (hk' t htT)
    linarith [hG1 t ht0 le_rfl]
  · intro hne
    unfold EfficiencyEffect at hne
    push Not at hne
    refine ta8_first_of_dom hc2 hs0 (fun u hu hus => ?_) hGs.le h01
    have e := hgap u
    have := mul_neg_of_neg_of_pos (by linarith : P1m - Pd2 < 0) (hk u (by linarith))
    linarith
  · rintro ⟨t, ht0, hG1t, hbef, hG2⟩
    have htT : t ≤ T2 := by
      by_contra hc
      push Not at hc
      linarith [hbef T2 hT2.le hc]
    by_contra hc
    push Not at hc
    have e := hgap t
    have := mul_nonpos_of_nonpos_of_nonneg (by linarith : P1m - Pd2 ≤ 0) (hk' t htT)
    linarith [hG2 t ht0 le_rfl]
  · intro hlt
    have hdom : ∀ u, 0 ≤ u → u ≤ s →
        ta8G₂ r Pd2 Pd C T1 T2 u < ta8G₁ r P0m P1m 0 Pd C T1 T2 u := by
      intro u _ hus
      have e := hgap u
      have := mul_pos (by linarith : 0 < P1m - Pd2) (hk u (by linarith))
      linarith
    exact ta8_first_of_dom hc1 hs0 hdom (by linarith [hdom s hs0 le_rfl]) h02
  · intro heq t
    have e := hgap t
    rw [show P1m - Pd2 = 0 by linarith, zero_mul] at e
    linarith

/-- **Exercise 10.8 (v), nondrastic innovation** (Tirole, p. 404). If `Π₁ᵈ > 0`, the efficiency
effect over the longest incumbency falls short of the handicap,
`(Π₁ᵐ − Π₁ᵈ − Π₂ᵈ)(1 − e^{−rT₂ᶠ})/r < Δ`, and the incumbent does not want to adopt at date `0`,
then the entrant's gain from leading exceeds the incumbent's on `[0, T₂ᶠ]` and the entrant adopts
first. -/
theorem exercise_10_8_v_nondrastic {r : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') (hr : 0 < r)
    {P0m P1m Pd Pd1 Pd2 T1 T2 : ℝ} (hd1 : 0 < Pd1) (hd2 : Pd < Pd2) (hT1 : 0 ≤ T1)
    (hT2 : 0 ≤ T2) (h1 : r * C T1 + |C' T1| = Pd - Pd1) (h2 : r * C T2 + |C' T2| = Pd)
    (hth : (P1m - Pd1 - Pd2) * (1 - Real.exp (-r * T2)) / r < ta8Delta r Pd Pd1 Pd2 C T1 T2)
    (h01 : ta8G₁ r P0m P1m Pd1 Pd C T1 T2 0 < 0) :
    (∀ t, 0 ≤ t → t ≤ T2 → ta8G₁ r P0m P1m Pd1 Pd C T1 T2 t < ta8G₂ r Pd2 Pd C T1 T2 t) ∧
      Ta8First (ta8G₂ r Pd2 Pd C T1 T2) (ta8G₁ r P0m P1m Pd1 Pd C T1 T2) := by
  have hdom := (exercise_10_8_v_dominance_iff (P0m := P0m) (P1m := P1m) h hr hd2 hT1 hT2 h1 h2
    hd1.le).2 ⟨hd1, hth⟩
  have hT : T2 < T1 := (exercise_10_8_ii h hr hT1 hT2 h1 h2).2.2.1 hd1
  have hG2 : 0 < ta8G₂ r Pd2 Pd C T1 T2 T2 := by
    unfold ta8G₂
    rw [ta8_phi2_eq hr]
    have : Real.exp (-r * T1) < Real.exp (-r * T2) := pp_exp_lt hr hT
    have e : Pd2 * (Real.exp (-r * T2) - Real.exp (-r * T1)) / r + Pd * Real.exp (-r * T1) / r -
        C T2 * Real.exp (-r * T2) - (Pd * Real.exp (-r * T2) / r - C T2 * Real.exp (-r * T2)) =
        (Pd2 - Pd) * (Real.exp (-r * T2) - Real.exp (-r * T1)) / r := by ring
    rw [e]
    exact div_pos (mul_pos (by linarith) (by linarith)) hr
  exact ⟨hdom, ta8_first_of_dom (ta8_phi2_cont hr h Pd2 Pd T1 T2) hT2 hdom hG2.le h01⟩

/-- **Exercise 10.8 (v), no efficiency effect** (Tirole, p. 404). If the innovation is
nondrastic (`Π₁ᵈ > 0`) and the efficiency effect fails or binds (`Π₁ᵐ ≤ Π₁ᵈ + Π₂ᵈ`), then
whatever the adoption-cost path, the entrant's gain from leading exceeds the incumbent's on
`[0, T₂ᶠ]` and (if the incumbent does not want to adopt at date `0`) the entrant adopts first.
This generalises `exercise_10_8_iv_entrant_first` (binding case). -/
theorem exercise_10_8_v_no_efficiency {r : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') (hr : 0 < r)
    {P0m P1m Pd Pd1 Pd2 T1 T2 : ℝ} (hd1 : 0 < Pd1) (hd2 : Pd < Pd2) (heff : P1m ≤ Pd1 + Pd2)
    (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2) (h1 : r * C T1 + |C' T1| = Pd - Pd1)
    (h2 : r * C T2 + |C' T2| = Pd) (h01 : ta8G₁ r P0m P1m Pd1 Pd C T1 T2 0 < 0) :
    (∀ t, 0 ≤ t → t ≤ T2 → ta8G₁ r P0m P1m Pd1 Pd C T1 T2 t < ta8G₂ r Pd2 Pd C T1 T2 t) ∧
      Ta8First (ta8G₂ r Pd2 Pd C T1 T2) (ta8G₁ r P0m P1m Pd1 Pd C T1 T2) := by
  have hΔ := (exercise_10_8_v_delta h hr hd2 hT1 hT2 h1 h2).2.1 hd1
  have hone : Real.exp (-r * T2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hm : (P1m - Pd1 - Pd2) * (1 - Real.exp (-r * T2)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hd : (P1m - Pd1 - Pd2) * (1 - Real.exp (-r * T2)) / r ≤ 0 := by
    have := div_le_div_of_nonneg_right hm hr.le
    rwa [zero_div] at this
  exact exercise_10_8_v_nondrastic h hr hd1 hd2 hT1 hT2 h1 h2 (by linarith) h01

/-- The gains from leading with `r = 1` and the cost path `C(t) = C₀e^{−t}`, in closed form in
`x = e^{−t}`, `u₁ = e^{−T₁ᶠ}`, `u₂ = e^{−T₂ᶠ}` (used for the instances of Exercise 10.8 (v)). -/
theorem ta8_exp_gains (C0 P0m P1m Pd1 Pd Pd2 T1 T2 t : ℝ) :
    ta8G₁ 1 P0m P1m Pd1 Pd (fun s => C0 * Real.exp (-1 * s)) T1 T2 t =
      P1m * (Real.exp (-1 * t) - Real.exp (-1 * T2)) + Pd * Real.exp (-1 * T2) -
        C0 * Real.exp (-1 * t) ^ 2 - (Pd1 * (Real.exp (-1 * t) - Real.exp (-1 * T1)) +
          Pd * Real.exp (-1 * T1) - C0 * Real.exp (-1 * T1) ^ 2) ∧
    ta8G₂ 1 Pd2 Pd (fun s => C0 * Real.exp (-1 * s)) T1 T2 t =
      Pd2 * (Real.exp (-1 * t) - Real.exp (-1 * T1)) + Pd * Real.exp (-1 * T1) -
        C0 * Real.exp (-1 * t) ^ 2 - (Pd * Real.exp (-1 * T2) - C0 * Real.exp (-1 * T2) ^ 2) := by
  constructor
  · unfold ta8G₁
    rw [ta8_phi1_eq one_pos]
    ring
  · unfold ta8G₂
    rw [ta8_phi2_eq one_pos]
    ring

/-- **Exercise 10.8 (v), the Answer's case: an instance** (Tirole, p. 418). Bertrand flows with
the new technology letting only the entrant undercut: the incumbent earns `1` until the entrant
adopts and `0` afterwards, whether or not it adopts itself; with `C(t) = e^{−t}`, adopting at any
date strictly lowers the incumbent's payoff, whatever the entrant does: only the entrant ever
adopts. -/
theorem exercise_10_8_v_cbar_instance :
    (∀ y, (fun (_ y : Bool) => if y then (0 : ℝ) else 1) true y =
      (fun (_ y : Bool) => if y then (0 : ℝ) else 1) false y) ∧
      ∀ x : ℝ, 0 ≤ x → ∀ e : Option ℝ,
        taIncPay 1 (fun _ y => if y then 0 else 1) (fun t => Real.exp (-1 * t)) (some x) e <
          taIncPay 1 (fun _ y => if y then 0 else 1) (fun t => Real.exp (-1 * t)) none e :=
  ⟨fun _ => rfl, fun _ hx e => exercise_10_8_v (fun _ => rfl) (fun _ _ => Real.exp_pos _) hx e⟩

/-- **Exercise 10.8 (v), drastic innovation without an efficiency effect: an instance.** `r = 1`,
`C(t) = 4e^{−t}`, `Π₀ᵐ = 1`, `Π₁ᵐ = 5/2`, `Π₁ᵈ = 0`, `Πᵈ = 2`, `Π₂ᵈ = 3`: `T₁ᶠ = T₂ᶠ = ln 4`,
no firm wants to adopt at date `0`, the efficiency effect fails (`5/2 < 0 + 3`), and the entrant
adopts first (`exercise_10_8_v_entrant_first_iff`). -/
theorem exercise_10_8_v_drastic_instance :
    ¬ EfficiencyEffect (5 / 2) 0 3 ∧
      ta8G₁ 1 1 (5 / 2) 0 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 4) (Real.log 4) 0 < 0 ∧
      ta8G₂ 1 3 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 4) (Real.log 4) 0 < 0 ∧
      Ta8First (ta8G₂ 1 3 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 4) (Real.log 4))
        (ta8G₁ 1 1 (5 / 2) 0 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 4) (Real.log 4)) := by
  have e : ∀ x : ℝ, 0 < x → Real.exp (-1 * Real.log x) = x⁻¹ := fun x hx => by
    rw [neg_one_mul, Real.exp_neg, Real.exp_log hx]
  have hC := ta_exp_cost (C0 := 4) (a := 1) (by norm_num) one_pos
  have h4 : 1 * (4 * Real.exp (-1 * Real.log 4)) + |-1 * 4 * Real.exp (-1 * Real.log 4)| =
      2 - 0 := by rw [e 4 (by norm_num)]; norm_num [abs_of_neg]
  have hl : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h01 : ta8G₁ 1 1 (5 / 2) 0 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 4)
      (Real.log 4) 0 < 0 := by
    rw [(ta8_exp_gains 4 1 (5 / 2) 0 2 3 _ _ 0).1, mul_zero, Real.exp_zero, e 4 (by norm_num)]
    norm_num
  have h02 : ta8G₂ 1 3 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 4) (Real.log 4) 0 < 0 := by
    rw [(ta8_exp_gains 4 1 (5 / 2) 0 2 3 _ _ 0).2, mul_zero, Real.exp_zero, e 4 (by norm_num)]
    norm_num
  have hne : ¬ EfficiencyEffect (5 / 2) 0 3 := by unfold EfficiencyEffect; norm_num
  exact ⟨hne, h01, h02, ((exercise_10_8_v_entrant_first_iff hC one_pos
    (by norm_num : (2 : ℝ) < 3) hl.le hl h4 (by rw [sub_zero] at h4; exact h4) h01 h02).1).2 hne⟩

/-- **Exercise 10.8 (v), drastic innovation with a strict efficiency effect: an instance.** The
data of `exercise_10_8_iv_instance` (`Π₁ᵐ = 4 > 0 + 3`): the incumbent adopts first
(`exercise_10_8_v_entrant_first_iff`), so the entrant does not (`ta8_first_exclusive`). -/
theorem exercise_10_8_v_drastic_incumbent_instance :
    0 + (3 : ℝ) < 4 ∧
      Ta8First (ta8G₁ 1 1 4 0 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 4) (Real.log 4))
        (ta8G₂ 1 3 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 4) (Real.log 4)) ∧
      ¬ Ta8First (ta8G₂ 1 3 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 4) (Real.log 4))
        (ta8G₁ 1 1 4 0 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 4) (Real.log 4)) := by
  have e : ∀ x : ℝ, 0 < x → Real.exp (-1 * Real.log x) = x⁻¹ := fun x hx => by
    rw [neg_one_mul, Real.exp_neg, Real.exp_log hx]
  have hC := ta_exp_cost (C0 := 4) (a := 1) (by norm_num) one_pos
  have h4 : 1 * (4 * Real.exp (-1 * Real.log 4)) + |-1 * 4 * Real.exp (-1 * Real.log 4)| =
      2 - 0 := by rw [e 4 (by norm_num)]; norm_num [abs_of_neg]
  have hl : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h01 : ta8G₁ 1 1 4 0 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 4) (Real.log 4) 0 < 0 := by
    rw [(ta8_exp_gains 4 1 4 0 2 3 _ _ 0).1, mul_zero, Real.exp_zero, e 4 (by norm_num)]
    norm_num
  have h02 : ta8G₂ 1 3 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 4) (Real.log 4) 0 < 0 := by
    rw [(ta8_exp_gains 4 1 4 0 2 3 _ _ 0).2, mul_zero, Real.exp_zero, e 4 (by norm_num)]
    norm_num
  have hm := exercise_10_8_v_entrant_first_iff hC one_pos (by norm_num : (2 : ℝ) < 3) hl.le hl h4
    (by rw [sub_zero] at h4; exact h4) h01 h02
  have hi := hm.2.1.2 (by norm_num)
  exact ⟨by norm_num, hi, fun he => ta8_first_exclusive he hi⟩

/-- **Exercise 10.8 (v), nondrastic innovation with a strict efficiency effect, entrant first:
an instance (the faster-second handicap wins).** `r = 1`, `C(t) = 2e^{−t}`, `Π₀ᵐ = 1`,
`Π₁ᵐ = 15/4`, `Π₁ᵈ = 1`, `Πᵈ = 2`, `Π₂ᵈ = 5/2`: `T₁ᶠ = ln 4`, `T₂ᶠ = ln 2`; the efficiency effect
holds strictly (`1 + 5/2 < 15/4`), yet `(Π₁ᵐ − Π₁ᵈ − Π₂ᵈ)(1 − e^{−T₂ᶠ}) = 1/8 < Δ = 1/4`, the
incumbent does not want to adopt at date `0`, and the entrant adopts first
(`exercise_10_8_v_nondrastic`). -/
theorem exercise_10_8_v_handicap_instance :
    (1 : ℝ) + 5 / 2 < 15 / 4 ∧ (0 : ℝ) < 1 ∧
      (15 / 4 - 1 - 5 / 2) * (1 - Real.exp (-1 * Real.log 2)) / 1 <
        ta8Delta 1 2 1 (5 / 2) (fun s => 2 * Real.exp (-1 * s)) (Real.log 4) (Real.log 2) ∧
      ta8G₁ 1 1 (15 / 4) 1 2 (fun s => 2 * Real.exp (-1 * s)) (Real.log 4) (Real.log 2) 0 < 0 ∧
      Ta8First (ta8G₂ 1 (5 / 2) 2 (fun s => 2 * Real.exp (-1 * s)) (Real.log 4) (Real.log 2))
        (ta8G₁ 1 1 (15 / 4) 1 2 (fun s => 2 * Real.exp (-1 * s)) (Real.log 4) (Real.log 2)) := by
  have e : ∀ x : ℝ, 0 < x → Real.exp (-1 * Real.log x) = x⁻¹ := fun x hx => by
    rw [neg_one_mul, Real.exp_neg, Real.exp_log hx]
  have hC := ta_exp_cost (C0 := 2) (a := 1) (by norm_num) one_pos
  have h1 : 1 * (2 * Real.exp (-1 * Real.log 4)) + |-1 * 2 * Real.exp (-1 * Real.log 4)| =
      2 - 1 := by rw [e 4 (by norm_num)]; norm_num [abs_of_neg]
  have h2 : 1 * (2 * Real.exp (-1 * Real.log 2)) + |-1 * 2 * Real.exp (-1 * Real.log 2)| = 2 := by
    rw [e 2 (by norm_num)]; norm_num [abs_of_neg]
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hth : (15 / 4 - 1 - 5 / 2) * (1 - Real.exp (-1 * Real.log 2)) / 1 <
      ta8Delta 1 2 1 (5 / 2) (fun s => 2 * Real.exp (-1 * s)) (Real.log 4) (Real.log 2) := by
    unfold ta8Delta taLeader
    beta_reduce
    rw [e 4 (by norm_num), e 2 (by norm_num)]
    norm_num
  have h01 : ta8G₁ 1 1 (15 / 4) 1 2 (fun s => 2 * Real.exp (-1 * s)) (Real.log 4)
      (Real.log 2) 0 < 0 := by
    rw [(ta8_exp_gains 2 1 (15 / 4) 1 2 (5 / 2) _ _ 0).1, mul_zero, Real.exp_zero,
      e 4 (by norm_num), e 2 (by norm_num)]
    norm_num
  exact ⟨by norm_num, one_pos, hth, h01,
    (exercise_10_8_v_nondrastic hC one_pos one_pos (by norm_num : (2 : ℝ) < 5 / 2) hl4 hl2
      h1 h2 hth h01).2⟩

/-- **Exercise 10.8 (v), nondrastic innovation with a strict efficiency effect, incumbent first:
an instance.** `r = 1`, `C(t) = 4e^{−t}`, `Π₀ᵐ = 1`, `Π₁ᵐ = 5`, `Π₁ᵈ = 1`, `Πᵈ = 2`, `Π₂ᵈ = 3`:
`T₁ᶠ = ln 8`, `T₂ᶠ = ln 4`; `G₁ − G₂ = e^{−t} − 7/16 > 0` on `[0, ln 2]`, `G₁(ln 2) = 3/16`, the
entrant does not want to adopt at date `0`, and the incumbent adopts first. Together with
`exercise_10_8_v_handicap_instance`: under a strict efficiency effect with `Π₁ᵈ > 0` either firm
can adopt first. -/
theorem exercise_10_8_v_nondrastic_incumbent_instance :
    (1 : ℝ) + 3 < 5 ∧ (0 : ℝ) < 1 ∧
      Ta8First (ta8G₁ 1 1 5 1 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 8) (Real.log 4))
        (ta8G₂ 1 3 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 8) (Real.log 4)) ∧
      ¬ Ta8First (ta8G₂ 1 3 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 8) (Real.log 4))
        (ta8G₁ 1 1 5 1 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 8) (Real.log 4)) := by
  have e : ∀ x : ℝ, 0 < x → Real.exp (-1 * Real.log x) = x⁻¹ := fun x hx => by
    rw [neg_one_mul, Real.exp_neg, Real.exp_log hx]
  have hC := ta_exp_cost (C0 := 4) (a := 1) (by norm_num) one_pos
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hdom : ∀ u, 0 ≤ u → u ≤ Real.log 2 →
      ta8G₂ 1 3 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 8) (Real.log 4) u <
        ta8G₁ 1 1 5 1 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 8) (Real.log 4) u := by
    intro u _ hu
    rw [(ta8_exp_gains 4 1 5 1 2 3 _ _ u).1, (ta8_exp_gains 4 1 5 1 2 3 _ _ u).2,
      e 4 (by norm_num), e 8 (by norm_num)]
    have hx : Real.exp (-1 * Real.log 2) ≤ Real.exp (-1 * u) := Real.exp_le_exp.2 (by linarith)
    rw [e 2 (by norm_num), neg_one_mul] at hx
    norm_num
    linarith
  have hG1 : 0 ≤ ta8G₁ 1 1 5 1 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 8) (Real.log 4)
      (Real.log 2) := by
    rw [(ta8_exp_gains 4 1 5 1 2 3 _ _ _).1, e 4 (by norm_num), e 8 (by norm_num),
      e 2 (by norm_num)]
    norm_num
  have h02 : ta8G₂ 1 3 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 8) (Real.log 4) 0 < 0 := by
    rw [(ta8_exp_gains 4 1 5 1 2 3 _ _ 0).2, mul_zero, Real.exp_zero, e 4 (by norm_num),
      e 8 (by norm_num)]
    norm_num
  have hi := ta8_first_of_dom (ta8_phi1_cont one_pos hC 1 5 1 2 (Real.log 8) (Real.log 4)) hl2
    hdom hG1 h02
  exact ⟨by norm_num, one_pos, hi, fun he => ta8_first_exclusive he hi⟩

end TIO.ResearchDevelopment

set_option linter.style.longLine false
#print axioms TIO.ResearchDevelopment.vi_pvTail_zero
#print axioms TIO.ResearchDevelopment.footnote_10_4
#print axioms TIO.ResearchDevelopment.vi_iic
#print axioms TIO.ResearchDevelopment.viSocialFlow
#print axioms TIO.ResearchDevelopment.viValueSocial
#print axioms TIO.ResearchDevelopment.vi_rect_lt_integral
#print axioms TIO.ResearchDevelopment.vi_rect_le_integral
#print axioms TIO.ResearchDevelopment.claim_10_1_a
#print axioms TIO.ResearchDevelopment.claim_10_1_b
#print axioms TIO.ResearchDevelopment.IsMonoPriceFn
#print axioms TIO.ResearchDevelopment.viMonoProfit
#print axioms TIO.ResearchDevelopment.viValueMonopoly
#print axioms TIO.ResearchDevelopment.vi_isMonopolyPrice_iff
#print axioms TIO.ResearchDevelopment.viLinD
#print axioms TIO.ResearchDevelopment.viLinPm
#print axioms TIO.ResearchDevelopment.vi_lin_isMonoPriceFn
#print axioms TIO.ResearchDevelopment.vi_demand_pm_antitone
#print axioms TIO.ResearchDevelopment.vi_danskin
#print axioms TIO.ResearchDevelopment.vi_monoProfit_anti
#print axioms TIO.ResearchDevelopment.vi_foc
#print axioms TIO.ResearchDevelopment.claim_10_1_c
#print axioms TIO.ResearchDevelopment.claim_10_1_c_danskin
#print axioms TIO.ResearchDevelopment.claim_10_1_d
#print axioms TIO.ResearchDevelopment.claim_10_1_e
#print axioms TIO.ResearchDevelopment.claim_10_1_e_weak
#print axioms TIO.ResearchDevelopment.vi_pm_gt_cost
#print axioms TIO.ResearchDevelopment.viCompPrice
#print axioms TIO.ResearchDevelopment.viCompProfit
#print axioms TIO.ResearchDevelopment.viValueComp
#print axioms TIO.ResearchDevelopment.IsDrastic
#print axioms TIO.ResearchDevelopment.footnote_10_5
#print axioms TIO.ResearchDevelopment.claim_10_1_f
#print axioms TIO.ResearchDevelopment.claim_10_1_g
#print axioms TIO.ResearchDevelopment.claim_10_1_h
#print axioms TIO.ResearchDevelopment.vi_drastic_comp_lt_social
#print axioms TIO.ResearchDevelopment.exercise_10_1
#print axioms TIO.ResearchDevelopment.claim_10_1_i
#print axioms TIO.ResearchDevelopment.claim_10_1_i_linear
#print axioms TIO.ResearchDevelopment.figure_10_3
#print axioms TIO.ResearchDevelopment.viWelfareMono
#print axioms TIO.ResearchDevelopment.viWelfareComp
#print axioms TIO.ResearchDevelopment.vi_pm_strictMono
#print axioms TIO.ResearchDevelopment.exercise_10_2_i
#print axioms TIO.ResearchDevelopment.exercise_10_2_ii
#print axioms TIO.ResearchDevelopment.vi_lin_integral
#print axioms TIO.ResearchDevelopment.figure_10_3_instance
#print axioms TIO.ResearchDevelopment.exercise_10_2_ii_linear
#print axioms TIO.ResearchDevelopment.answer_10_2_deriv
#print axioms TIO.ResearchDevelopment.answer_10_2_linear
#print axioms TIO.ResearchDevelopment.viCourP
#print axioms TIO.ResearchDevelopment.vi_cour_br
#print axioms TIO.ResearchDevelopment.vi_cour_zero
#print axioms TIO.ResearchDevelopment.viCournotValue
#print axioms TIO.ResearchDevelopment.exercise_10_3
#print axioms TIO.ResearchDevelopment.nordDelta
#print axioms TIO.ResearchDevelopment.nordPayoff
#print axioms TIO.ResearchDevelopment.nordWelfare
#print axioms TIO.ResearchDevelopment.nordG
#print axioms TIO.ResearchDevelopment.nordQ
#print axioms TIO.ResearchDevelopment.nordZeta
#print axioms TIO.ResearchDevelopment.nordT
#print axioms TIO.ResearchDevelopment.exercise_10_4_innovator
#print axioms TIO.ResearchDevelopment.exercise_10_4_model
#print axioms TIO.ResearchDevelopment.exercise_10_4_welfare
#print axioms TIO.ResearchDevelopment.nord_zeta_spec
#print axioms TIO.ResearchDevelopment.exercise_10_4
#print axioms TIO.ResearchDevelopment.nord_zeta_mono
#print axioms TIO.ResearchDevelopment.exercise_10_4_statics
#print axioms TIO.ResearchDevelopment.EfficiencyEffect
#print axioms TIO.ResearchDevelopment.viEntrantValue
#print axioms TIO.ResearchDevelopment.viIncumbentValue
#print axioms TIO.ResearchDevelopment.claim_10_1_j
#print axioms TIO.ResearchDevelopment.eq_10_1_bertrand
#print axioms TIO.ResearchDevelopment.eq_10_1_cournot
#print axioms TIO.ResearchDevelopment.footnote_10_6
#print axioms TIO.ResearchDevelopment.claim_10_1_k
#print axioms TIO.ResearchDevelopment.gnIncPayoff
#print axioms TIO.ResearchDevelopment.gnEntPayoff
#print axioms TIO.ResearchDevelopment.claim_10_1_l
#print axioms TIO.ResearchDevelopment.claim_10_1_m
#print axioms TIO.ResearchDevelopment.pr_integral
#print axioms TIO.ResearchDevelopment.pr_integral_from
#print axioms TIO.ResearchDevelopment.claim_10_2_a
#print axioms TIO.ResearchDevelopment.pr_first_prob
#print axioms TIO.ResearchDevelopment.prV1
#print axioms TIO.ResearchDevelopment.prV2
#print axioms TIO.ResearchDevelopment.claim_10_2_b
#print axioms TIO.ResearchDevelopment.claim_10_2_c
#print axioms TIO.ResearchDevelopment.claim_10_2_b_expected
#print axioms TIO.ResearchDevelopment.claim_10_2_stationary
#print axioms TIO.ResearchDevelopment.prIsNash
#print axioms TIO.ResearchDevelopment.claim_10_2_d
#print axioms TIO.ResearchDevelopment.prW
#print axioms TIO.ResearchDevelopment.prNum
#print axioms TIO.ResearchDevelopment.pr_V1_eq_W
#print axioms TIO.ResearchDevelopment.pr_V2_eq_W
#print axioms TIO.ResearchDevelopment.pr_W_hasDerivAt
#print axioms TIO.ResearchDevelopment.pr_foc_iff
#print axioms TIO.ResearchDevelopment.pr_tangent
#print axioms TIO.ResearchDevelopment.pr_tangent_strict
#print axioms TIO.ResearchDevelopment.pr_global_br
#print axioms TIO.ResearchDevelopment.pr_global_br_strict
#print axioms TIO.ResearchDevelopment.pr_foc_of_max
#print axioms TIO.ResearchDevelopment.claim_10_2_d_foc
#print axioms TIO.ResearchDevelopment.claim_10_2_e
#print axioms TIO.ResearchDevelopment.prV1x
#print axioms TIO.ResearchDevelopment.claim_10_2_f
#print axioms TIO.ResearchDevelopment.claim_10_2_g
#print axioms TIO.ResearchDevelopment.claim_10_2_h
#print axioms TIO.ResearchDevelopment.pr_sqrt_concave
#print axioms TIO.ResearchDevelopment.pr_sqrt_hasDerivAt
#print axioms TIO.ResearchDevelopment.claim_10_2_g_instance
#print axioms TIO.ResearchDevelopment.footnote_10_13
#print axioms TIO.ResearchDevelopment.prSqrtFamily
#print axioms TIO.ResearchDevelopment.pr_sqrt_family_nonneg
#print axioms TIO.ResearchDevelopment.pr_sqrt_family_hasDerivAt
#print axioms TIO.ResearchDevelopment.pr_sqrt_family_tangent
#print axioms TIO.ResearchDevelopment.pr_sqrt_family_foc₁
#print axioms TIO.ResearchDevelopment.pr_sqrt_family_foc₂
#print axioms TIO.ResearchDevelopment.claim_10_2_i
#print axioms TIO.ResearchDevelopment.footnote_10_13_fast
#print axioms TIO.ResearchDevelopment.claim_10_2_i_instance
#print axioms TIO.ResearchDevelopment.Ex5Tech
#print axioms TIO.ResearchDevelopment.Ex5Tech.mk
#print axioms TIO.ResearchDevelopment.Ex5Tech.zero
#print axioms TIO.ResearchDevelopment.Ex5Tech.cont
#print axioms TIO.ResearchDevelopment.Ex5Tech.hasDeriv
#print axioms TIO.ResearchDevelopment.Ex5Tech.pos
#print axioms TIO.ResearchDevelopment.Ex5Tech.anti
#print axioms TIO.ResearchDevelopment.Ex5Tech.dcont
#print axioms TIO.ResearchDevelopment.Ex5Tech.lim0
#print axioms TIO.ResearchDevelopment.Ex5Tech.limTop
#print axioms TIO.ResearchDevelopment.ex5_concave
#print axioms TIO.ResearchDevelopment.ex5_tan
#print axioms TIO.ResearchDevelopment.ex5_h_gt
#print axioms TIO.ResearchDevelopment.ex5_h_strictMono
#print axioms TIO.ResearchDevelopment.ex5_h_nonneg
#print axioms TIO.ResearchDevelopment.ex5Phi
#print axioms TIO.ResearchDevelopment.ex5Profit
#print axioms TIO.ResearchDevelopment.exercise_10_5_i_profit
#print axioms TIO.ResearchDevelopment.ex5_profit_eq_W
#print axioms TIO.ResearchDevelopment.eq_10_4
#print axioms TIO.ResearchDevelopment.ex5_phi_anti
#print axioms TIO.ResearchDevelopment.ex5_root_max
#print axioms TIO.ResearchDevelopment.ex5_bounds
#print axioms TIO.ResearchDevelopment.ex5_ivt
#print axioms TIO.ResearchDevelopment.ex5_phi_cont
#print axioms TIO.ResearchDevelopment.ex5_root_exists
#print axioms TIO.ResearchDevelopment.ex5_root_mono
#print axioms TIO.ResearchDevelopment.ex5IsBR
#print axioms TIO.ResearchDevelopment.ex5_isBR_iff
#print axioms TIO.ResearchDevelopment.exercise_10_5_i
#print axioms TIO.ResearchDevelopment.exercise_10_5_i_slope
#print axioms TIO.ResearchDevelopment.answer_10_5_more_rivals
#print axioms TIO.ResearchDevelopment.answer_10_5_quasiconcave
#print axioms TIO.ResearchDevelopment.ex5_sqrt_tech
#print axioms TIO.ResearchDevelopment.answer_10_5_not_concave
#print axioms TIO.ResearchDevelopment.ex5Psi
#print axioms TIO.ResearchDevelopment.eq_10_5
#print axioms TIO.ResearchDevelopment.exercise_10_5_ii_exists
#print axioms TIO.ResearchDevelopment.exercise_10_5_ii_unique
#print axioms TIO.ResearchDevelopment.exercise_10_5_ii_statics
#print axioms TIO.ResearchDevelopment.ex5Welfare
#print axioms TIO.ResearchDevelopment.ex5_welfare_eq
#print axioms TIO.ResearchDevelopment.exercise_10_5_ii
#print axioms TIO.ResearchDevelopment.answer_10_5_externality
#print axioms TIO.ResearchDevelopment.exercise_10_5_ii_sqrt_stable
#print axioms TIO.ResearchDevelopment.rk_poly_integral
#print axioms TIO.ResearchDevelopment.rkUCdf
#print axioms TIO.ResearchDevelopment.rk_ucdf_cont
#print axioms TIO.ResearchDevelopment.rk_ucdf_lo
#print axioms TIO.ResearchDevelopment.rk_ucdf_mid
#print axioms TIO.ResearchDevelopment.rk_ucdf_hi
#print axioms TIO.ResearchDevelopment.rkExPay
#print axioms TIO.ResearchDevelopment.rkExMono
#print axioms TIO.ResearchDevelopment.rk_ex_cont
#print axioms TIO.ResearchDevelopment.rk_ex_SS
#print axioms TIO.ResearchDevelopment.rk_ex_SR
#print axioms TIO.ResearchDevelopment.rk_ex_RR
#print axioms TIO.ResearchDevelopment.rk_ex_RS
#print axioms TIO.ResearchDevelopment.rk_ex_mono
#print axioms TIO.ResearchDevelopment.claim_10_2_k
#print axioms TIO.ResearchDevelopment.claim_10_2_k_pareto
#print axioms TIO.ResearchDevelopment.footnote_10_15
#print axioms TIO.ResearchDevelopment.claim_10_2_experience
#print axioms TIO.ResearchDevelopment.claim_10_2_n_monopoly_pace
#print axioms TIO.ResearchDevelopment.footnote_10_24
#print axioms TIO.ResearchDevelopment.rkPayoff
#print axioms TIO.ResearchDevelopment.rk_ibp
#print axioms TIO.ResearchDevelopment.rk_G_nonneg
#print axioms TIO.ResearchDevelopment.exercise_10_6_i
#print axioms TIO.ResearchDevelopment.exercise_10_6_i_strict
#print axioms TIO.ResearchDevelopment.rkSmoothF
#print axioms TIO.ResearchDevelopment.rkSmoothf
#print axioms TIO.ResearchDevelopment.rk_smooth_intF
#print axioms TIO.ResearchDevelopment.exercise_10_6_i_instance
#print axioms TIO.ResearchDevelopment.rkUDens
#print axioms TIO.ResearchDevelopment.rkCeF
#print axioms TIO.ResearchDevelopment.rkCef
#print axioms TIO.ResearchDevelopment.rkCeG
#print axioms TIO.ResearchDevelopment.rk_udens_in
#print axioms TIO.ResearchDevelopment.rk_udens_out
#print axioms TIO.ResearchDevelopment.rk_cef_zero
#print axioms TIO.ResearchDevelopment.rk_ucdf_mono
#print axioms TIO.ResearchDevelopment.rk_piece
#print axioms TIO.ResearchDevelopment.rk_ceG_nonneg
#print axioms TIO.ResearchDevelopment.rk_ce_payoff
#print axioms TIO.ResearchDevelopment.exercise_10_6_i_uniform_fails
#print axioms TIO.ResearchDevelopment.exercise_10_6_ii_local
#print axioms TIO.ResearchDevelopment.exercise_10_6_ii
#print axioms TIO.ResearchDevelopment.exercise_10_6_ii_weak_fails
#print axioms TIO.ResearchDevelopment.rk_smooth_payoff
#print axioms TIO.ResearchDevelopment.exercise_10_6_ii_instance
#print axioms TIO.ResearchDevelopment.taLeader
#print axioms TIO.ResearchDevelopment.taPhi
#print axioms TIO.ResearchDevelopment.TaCost
#print axioms TIO.ResearchDevelopment.TaCost.mk
#print axioms TIO.ResearchDevelopment.TaCost.hasDeriv
#print axioms TIO.ResearchDevelopment.TaCost.neg
#print axioms TIO.ResearchDevelopment.TaCost.mono
#print axioms TIO.ResearchDevelopment.TaCost.cont
#print axioms TIO.ResearchDevelopment.ta_cost_cont
#print axioms TIO.ResearchDevelopment.ta_cost_anti
#print axioms TIO.ResearchDevelopment.ta_leader_hasDerivAt
#print axioms TIO.ResearchDevelopment.ta_phi_anti
#print axioms TIO.ResearchDevelopment.ta_phi_cont
#print axioms TIO.ResearchDevelopment.ta_max_of_root
#print axioms TIO.ResearchDevelopment.claim_10_5_model
#print axioms TIO.ResearchDevelopment.claim_10_5_a
#print axioms TIO.ResearchDevelopment.figure_10_1
#print axioms TIO.ResearchDevelopment.claim_10_5_b
#print axioms TIO.ResearchDevelopment.claim_10_5_c
#print axioms TIO.ResearchDevelopment.claim_10_5_c_drastic
#print axioms TIO.ResearchDevelopment.claim_10_5_d
#print axioms TIO.ResearchDevelopment.claim_10_5_e
#print axioms TIO.ResearchDevelopment.ta_exp_cost
#print axioms TIO.ResearchDevelopment.figure_10_1_instance
#print axioms TIO.ResearchDevelopment.taDelta
#print axioms TIO.ResearchDevelopment.taInd
#print axioms TIO.ResearchDevelopment.taW
#print axioms TIO.ResearchDevelopment.taFlow
#print axioms TIO.ResearchDevelopment.taPay
#print axioms TIO.ResearchDevelopment.ta_delta_pos
#print axioms TIO.ResearchDevelopment.ta_delta_lt_one
#print axioms TIO.ResearchDevelopment.ta_div_one_sub
#print axioms TIO.ResearchDevelopment.taInd_none
#print axioms TIO.ResearchDevelopment.taInd_some
#print axioms TIO.ResearchDevelopment.taInd_nonneg
#print axioms TIO.ResearchDevelopment.taInd_le_one
#print axioms TIO.ResearchDevelopment.ta_summable_ind
#print axioms TIO.ResearchDevelopment.ta_tsum_ind
#print axioms TIO.ResearchDevelopment.ta_tsum_geom
#print axioms TIO.ResearchDevelopment.taW_some_zero
#print axioms TIO.ResearchDevelopment.taW_lt_one
#print axioms TIO.ResearchDevelopment.ta_pay_follow
#print axioms TIO.ResearchDevelopment.ta_pay_sole
#print axioms TIO.ResearchDevelopment.ta_pay_imitated
#print axioms TIO.ResearchDevelopment.ta_pay_never
#print axioms TIO.ResearchDevelopment.ta_pay_sym
#print axioms TIO.ResearchDevelopment.ta_follow_opt
#print axioms TIO.ResearchDevelopment.taResp
#print axioms TIO.ResearchDevelopment.taOwn
#print axioms TIO.ResearchDevelopment.taFollowDate
#print axioms TIO.ResearchDevelopment.TaSymSPE
#print axioms TIO.ResearchDevelopment.taPreempt
#print axioms TIO.ResearchDevelopment.taDelay
#print axioms TIO.ResearchDevelopment.ta_preempt_spe
#print axioms TIO.ResearchDevelopment.ta_delay_spe
#print axioms TIO.ResearchDevelopment.ta_delay_not_spe
#print axioms TIO.ResearchDevelopment.claim_10_5_f
#print axioms TIO.ResearchDevelopment.claim_10_5_g
#print axioms TIO.ResearchDevelopment.claim_10_5_h
#print axioms TIO.ResearchDevelopment.footnote_10_36
#print axioms TIO.ResearchDevelopment.claim_10_5_i
#print axioms TIO.ResearchDevelopment.ta_eqm_br
#print axioms TIO.ResearchDevelopment.ta_lcg_nash_iff
#print axioms TIO.ResearchDevelopment.taQProfit₁
#print axioms TIO.ResearchDevelopment.taQProfit₂
#print axioms TIO.ResearchDevelopment.ta_lin_demand
#print axioms TIO.ResearchDevelopment.answer_10_7_demand
#print axioms TIO.ResearchDevelopment.exercise_10_7_eqm
#print axioms TIO.ResearchDevelopment.exercise_10_7_profits
#print axioms TIO.ResearchDevelopment.exercise_10_7
#print axioms TIO.ResearchDevelopment.answer_10_7_printed_false
#print axioms TIO.ResearchDevelopment.taGainLead
#print axioms TIO.ResearchDevelopment.taLossFollow
#print axioms TIO.ResearchDevelopment.exercise_10_7_flows
#print axioms TIO.ResearchDevelopment.answer_10_7_follow
#print axioms TIO.ResearchDevelopment.answer_10_7_follow_printed_false
#print axioms TIO.ResearchDevelopment.exercise_10_7_paradigm
#print axioms TIO.ResearchDevelopment.exercise_10_7_paradigm_instance
#print axioms TIO.ResearchDevelopment.exercise_10_7_proprietary
#print axioms TIO.ResearchDevelopment.exercise_10_8_i
#print axioms TIO.ResearchDevelopment.ta_follower_pay
#print axioms TIO.ResearchDevelopment.exercise_10_8_ii
#print axioms TIO.ResearchDevelopment.exercise_10_8_ii_weak
#print axioms TIO.ResearchDevelopment.exercise_10_8_ii_instance
#print axioms TIO.ResearchDevelopment.ta8L₁
#print axioms TIO.ResearchDevelopment.ta8F₁
#print axioms TIO.ResearchDevelopment.ta8L₂
#print axioms TIO.ResearchDevelopment.ta8F₂
#print axioms TIO.ResearchDevelopment.ta8_phi1_eq
#print axioms TIO.ResearchDevelopment.ta8_phi2_eq
#print axioms TIO.ResearchDevelopment.ta8_phi1_cont
#print axioms TIO.ResearchDevelopment.ta8_phi2_cont
#print axioms TIO.ResearchDevelopment.ta8_ivt
#print axioms TIO.ResearchDevelopment.exercise_10_8_iv_gap
#print axioms TIO.ResearchDevelopment.exercise_10_8_iv_entrant_first
#print axioms TIO.ResearchDevelopment.exercise_10_8_iv_printed_false
#print axioms TIO.ResearchDevelopment.exercise_10_8_iv
#print axioms TIO.ResearchDevelopment.exercise_10_8_iv_instance
#print axioms TIO.ResearchDevelopment.taAdoptedR
#print axioms TIO.ResearchDevelopment.taIncPay
#print axioms TIO.ResearchDevelopment.exercise_10_8_v
#print axioms TIO.ResearchDevelopment.neCoordPay
#print axioms TIO.ResearchDevelopment.NeCoordHyp
#print axioms TIO.ResearchDevelopment.NeCoordHyp.mk
#print axioms TIO.ResearchDevelopment.NeCoordHyp.u_mono
#print axioms TIO.ResearchDevelopment.NeCoordHyp.v_mono
#print axioms TIO.ResearchDevelopment.NeCoordHyp.old_coord
#print axioms TIO.ResearchDevelopment.NeCoordHyp.new_coord
#print axioms TIO.ResearchDevelopment.ne_coordHyp_instance
#print axioms TIO.ResearchDevelopment.claim_10_6_a
#print axioms TIO.ResearchDevelopment.neMixPay
#print axioms TIO.ResearchDevelopment.neMixGain
#print axioms TIO.ResearchDevelopment.neMixStar
#print axioms TIO.ResearchDevelopment.NeMixEqm
#print axioms TIO.ResearchDevelopment.ne_mixEqm_iff_isNashPair
#print axioms TIO.ResearchDevelopment.ne_mixPay_pure
#print axioms TIO.ResearchDevelopment.ne_mixPay_eq
#print axioms TIO.ResearchDevelopment.ne_mix_br_iff
#print axioms TIO.ResearchDevelopment.ne_mixGain_eq
#print axioms TIO.ResearchDevelopment.ne_mixStar_mem
#print axioms TIO.ResearchDevelopment.footnote_10_43
#print axioms TIO.ResearchDevelopment.footnote_10_43_all
#print axioms TIO.ResearchDevelopment.NeExcessInertia
#print axioms TIO.ResearchDevelopment.NeExcessMomentum
#print axioms TIO.ResearchDevelopment.claim_10_6_b_inertia
#print axioms TIO.ResearchDevelopment.claim_10_6_b_momentum
#print axioms TIO.ResearchDevelopment.ne_excess_instances
#print axioms TIO.ResearchDevelopment.neImmSwitch
#print axioms TIO.ResearchDevelopment.neImmPay
#print axioms TIO.ResearchDevelopment.footnote_10_44
#print axioms TIO.ResearchDevelopment.footnote_10_44_inertia
#print axioms TIO.ResearchDevelopment.neS1
#print axioms TIO.ResearchDevelopment.neS2
#print axioms TIO.ResearchDevelopment.neS3
#print axioms TIO.ResearchDevelopment.neSwitches
#print axioms TIO.ResearchDevelopment.neBWReal
#print axioms TIO.ResearchDevelopment.neBWCut
#print axioms TIO.ResearchDevelopment.neBWPay
#print axioms TIO.ResearchDevelopment.ne_bw_probs
#print axioms TIO.ResearchDevelopment.ne_bw_pay_some
#print axioms TIO.ResearchDevelopment.ne_bw_pay_none
#print axioms TIO.ResearchDevelopment.NeBWEqm
#print axioms TIO.ResearchDevelopment.NeBWDate2
#print axioms TIO.ResearchDevelopment.NeBWPBE
#print axioms TIO.ResearchDevelopment.eq_10_2
#print axioms TIO.ResearchDevelopment.eq_10_3
#print axioms TIO.ResearchDevelopment.ne_le_of_left
#print axioms TIO.ResearchDevelopment.eq_10_2_eqm
#print axioms TIO.ResearchDevelopment.neBWG
#print axioms TIO.ResearchDevelopment.ne_bw_three_two
#print axioms TIO.ResearchDevelopment.eq_10_3_eqm
#print axioms TIO.ResearchDevelopment.claim_10_6_c
#print axioms TIO.ResearchDevelopment.claim_10_6_c_fifth
#print axioms TIO.ResearchDevelopment.claim_10_6_d
#print axioms TIO.ResearchDevelopment.claim_10_6_e
#print axioms TIO.ResearchDevelopment.NeBWHyp
#print axioms TIO.ResearchDevelopment.NeBWHyp.mk
#print axioms TIO.ResearchDevelopment.NeBWHyp.cont_U1
#print axioms TIO.ResearchDevelopment.NeBWHyp.cont_U2
#print axioms TIO.ResearchDevelopment.NeBWHyp.cont_V1
#print axioms TIO.ResearchDevelopment.NeBWHyp.cont_V2
#print axioms TIO.ResearchDevelopment.NeBWHyp.u_mono
#print axioms TIO.ResearchDevelopment.NeBWHyp.v_mono
#print axioms TIO.ResearchDevelopment.NeBWHyp.join_mono
#print axioms TIO.ResearchDevelopment.NeBWHyp.top
#print axioms TIO.ResearchDevelopment.NeBWHyp.bottom
#print axioms TIO.ResearchDevelopment.NeBWHyp.gain2_mono
#print axioms TIO.ResearchDevelopment.NeBWHyp.gain1_mono
#print axioms TIO.ResearchDevelopment.ne_bw_pbe_of
#print axioms TIO.ResearchDevelopment.claim_10_6_f
#print axioms TIO.ResearchDevelopment.figure_10_2
#print axioms TIO.ResearchDevelopment.ne_bw_instance
#print axioms TIO.ResearchDevelopment.claim_10_6_g
#print axioms TIO.ResearchDevelopment.ksProfit
#print axioms TIO.ResearchDevelopment.claim_10_6_h
#print axioms TIO.ResearchDevelopment.ne_ks_network_as_cost
#print axioms TIO.ResearchDevelopment.ne_ks_br_iff
#print axioms TIO.ResearchDevelopment.KsNash
#print axioms TIO.ResearchDevelopment.ne_ksNash_iff_isNashPair
#print axioms TIO.ResearchDevelopment.claim_10_6_i_given
#print axioms TIO.ResearchDevelopment.claim_10_6_i_interior
#print axioms TIO.ResearchDevelopment.KsFEE
#print axioms TIO.ResearchDevelopment.KsFEECompat
#print axioms TIO.ResearchDevelopment.claim_10_6_i_incompat
#print axioms TIO.ResearchDevelopment.claim_10_6_i_compat
#print axioms TIO.ResearchDevelopment.claim_10_6_i_total
#print axioms TIO.ResearchDevelopment.footnote_10_50
#print axioms TIO.ResearchDevelopment.licEffCost
#print axioms TIO.ResearchDevelopment.licLicensee
#print axioms TIO.ResearchDevelopment.licLicensor
#print axioms TIO.ResearchDevelopment.LicAccepts
#print axioms TIO.ResearchDevelopment.LicOptimal
#print axioms TIO.ResearchDevelopment.lic_rev_le_new
#print axioms TIO.ResearchDevelopment.lic_rev_le_old
#print axioms TIO.ResearchDevelopment.lic_rev_le
#print axioms TIO.ResearchDevelopment.lic_star
#print axioms TIO.ResearchDevelopment.claim_10_8_a
#print axioms TIO.ResearchDevelopment.exercise_10_9
#print axioms TIO.ResearchDevelopment.exercise_10_9_instance
#print axioms TIO.ResearchDevelopment.claim_10_8_b
#print axioms TIO.ResearchDevelopment.claim_10_8_c
#print axioms TIO.ResearchDevelopment.licIndustry
#print axioms TIO.ResearchDevelopment.lic_industry_le
#print axioms TIO.ResearchDevelopment.claim_10_8_d
#print axioms TIO.ResearchDevelopment.licRoyaltyPay
#print axioms TIO.ResearchDevelopment.IsLicRoyaltyEqm
#print axioms TIO.ResearchDevelopment.claim_10_8_e
#print axioms TIO.ResearchDevelopment.claim_10_8_e_linear
#print axioms TIO.ResearchDevelopment.claim_10_8_f
#print axioms TIO.ResearchDevelopment.claim_10_8_f_drastic
#print axioms TIO.ResearchDevelopment.claim_10_8_f_drastic_linear
#print axioms TIO.ResearchDevelopment.claim_10_8_f_linear
#print axioms TIO.ResearchDevelopment.claim_10_8_f_almost_drastic
#print axioms TIO.ResearchDevelopment.claim_10_8_f_almost_drastic_linear
#print axioms TIO.ResearchDevelopment.lic_clm_apply
#print axioms TIO.ResearchDevelopment.exercise_10_10
#print axioms TIO.ResearchDevelopment.licLinProf1
#print axioms TIO.ResearchDevelopment.licLinProf2
#print axioms TIO.ResearchDevelopment.exercise_10_10_instance
#print axioms TIO.ResearchDevelopment.exercise_10_10_linear
#print axioms TIO.ResearchDevelopment.licWelfare
#print axioms TIO.ResearchDevelopment.licCS
#print axioms TIO.ResearchDevelopment.claim_10_8_g
#print axioms TIO.ResearchDevelopment.lic_lin_welfare
#print axioms TIO.ResearchDevelopment.claim_10_8_g_converse
#print axioms TIO.ResearchDevelopment.claim_10_8_g_converse_instance
#print axioms TIO.ResearchDevelopment.footnote_10_55
#print axioms TIO.ResearchDevelopment.licQ1
#print axioms TIO.ResearchDevelopment.licQ2
#print axioms TIO.ResearchDevelopment.footnote_10_55_instance
#print axioms TIO.ResearchDevelopment.claim_10_8_i
#print axioms TIO.ResearchDevelopment.claim_10_8_k
#print axioms TIO.ResearchDevelopment.licRJVJoint
#print axioms TIO.ResearchDevelopment.footnote_10_56
#print axioms TIO.ResearchDevelopment.ta8G₁
#print axioms TIO.ResearchDevelopment.ta8G₂
#print axioms TIO.ResearchDevelopment.ta8Delta
#print axioms TIO.ResearchDevelopment.Ta8First
#print axioms TIO.ResearchDevelopment.ta8_first_date
#print axioms TIO.ResearchDevelopment.ta8_first_of_dom
#print axioms TIO.ResearchDevelopment.ta8_first_exclusive
#print axioms TIO.ResearchDevelopment.exercise_10_8_v_gap
#print axioms TIO.ResearchDevelopment.exercise_10_8_v_delta
#print axioms TIO.ResearchDevelopment.exercise_10_8_v_dominance_iff
#print axioms TIO.ResearchDevelopment.ta8_entrant_gain_pos_before
#print axioms TIO.ResearchDevelopment.exercise_10_8_v_entrant_first_iff
#print axioms TIO.ResearchDevelopment.exercise_10_8_v_nondrastic
#print axioms TIO.ResearchDevelopment.exercise_10_8_v_no_efficiency
#print axioms TIO.ResearchDevelopment.ta8_exp_gains
#print axioms TIO.ResearchDevelopment.exercise_10_8_v_cbar_instance
#print axioms TIO.ResearchDevelopment.exercise_10_8_v_drastic_instance
#print axioms TIO.ResearchDevelopment.exercise_10_8_v_drastic_incumbent_instance
#print axioms TIO.ResearchDevelopment.exercise_10_8_v_handicap_instance
#print axioms TIO.ResearchDevelopment.exercise_10_8_v_nondrastic_incumbent_instance
