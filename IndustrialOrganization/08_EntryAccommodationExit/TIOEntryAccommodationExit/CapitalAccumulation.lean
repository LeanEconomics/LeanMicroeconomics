/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TIOShortRunPriceCompetition.StrategicInteraction

/-!
# Short-term capital accumulation and contestability

Tirole, §8.6 (Supplementary Section) introduction and §8.6.1.1, pp. 338–341.

* Eaton and Lipsey's wasteful rent dissipation (pp. 338–340): the incumbent's value with units
  installed at `0, H − Δ, 2(H − Δ), …` is (8.1) (`eq_8_1`, with the improper integral and the
  geometric series); the entrant's value from preempting is `V − Π̃ᵐ(1 − e^{−rΔ})/r`
  (`claim_8_6_a`); the deterrence condition (8.2) is equivalent to (8.3) (`eq_8_3`); (8.3) has a
  unique solution `Δ ∈ (0, H)` when `f < Π̃ᵐ` (`elDelta`, `eq_8_2`, `eq_8_2_unique`), and
  `Π̃ᵐ < 2f` gives `Δ < H/2` (`claim_8_6_b`). As `H → 0⁺`: `H/(H − Δ) → Π̃ᵐ/f`
  (`claim_8_6_c`), `Δ/H → 1 − f/Π̃ᵐ` (`eq_8_4`), `Δ/(H − Δ) → (Π̃ᵐ − f)/f` (`claim_8_6_d`) and
  `V → 0` (`eq_8_5`), all as `Filter.Tendsto` statements. Figure 8.15 (`figure_8_15`).
* Footnote 74 (`footnote_8_74`, `footnote_8_74_limit`, `footnote_8_74_sup`): the Poisson
  commitment recursion, its exact solution for each `Δt` and the limit formula.
* Maskin and Tirole's contestability model (pp. 340–341): the entrant's duopoly loss
  (`claim_8_6_e_loss`), the geometric sum behind (8.6) (`eq_8_6`), the limit `δ → 1`
  (`claim_8_6_f`) and a linear-demand instance with `K* → (1 + √(1 − 4f))/2 > Kᵐ`
  (`claim_8_6_f_instance`); the reaction function of Figure 8.16 (`figure_8_16`).
* The dynamics of Cournot competition (pp. 341–343): the Markov perfect equilibrium conditions
  (8.7)–(8.9) (`IsCapMPE`, `eq_8_7` … `eq_8_9`), the revealed-preference inequalities
  (8.10)–(8.12), the double-integral identity behind (8.13) for `C²`-type profits
  (`eq_8_13_identity`, `eq_8_13`) and the monotonicity of Markov reaction curves, both from
  `Π¹₁₂ < 0` (`claim_8_6_g`) and from strictly decreasing differences (`claim_8_6_g_crossDiff`);
  unimprovability implies optimality against every capacity sequence (`capMPE_optimal`). For
  `Πⁱ = Kᵢ(d − Kᵢ − Kⱼ)`: the linear equilibrium `R(K) = a − bK` with `b ∈ (0, 1/2]` the unique
  root of `δ²b⁴ + 2δb² − 2(1 + δ)b + 1 = 0` (`claim_8_6_h`), the myopic case `δ = 0`
  (`claim_8_6_i`), the steady state `a/(1 + b) = d/(3 − δb)`, its stability and its excess over
  the Cournot level (`claim_8_6_j`), its strict increase in `δ` (`claim_8_6_j_mono`), and
  Figure 8.17 (`figure_8_17`).

The equilibrium claims of the Eaton–Lipsey and Maskin–Tirole models (that the described Markov
strategies form the unique symmetric equilibrium, footnote 77's asymmetric equilibria) are cited
by Tirole and recorded as OPEN in the source map. Footnote 79 (finite-horizon reaction functions
and their limit) and the optimality of the quadratic linear equilibrium are proved in
`CapitalAccumulationFiniteHorizon`. Departures: Markov perfect equilibrium is defined by
(8.7)–(8.9) with capacities in `ℝ`;
(8.13) is proved with `Π¹₁₂ = ∂(∂Π¹/∂K₂)/∂K₁` jointly continuous.
-/

namespace TIO.EntryAccommodationExit

open Filter Topology

/-! ## Wasteful rent dissipation (Eaton–Lipsey), pp. 338–340 -/

/-- The discounted cost `∫₀ᴴ f e^{−rt} dt` of one unit of capital, paid at installation
(Tirole, §8.6.1.1, p. 338). -/
noncomputable def elUnitCost (r f H : ℝ) : ℝ := ∫ t in (0 : ℝ)..H, f * Real.exp (-r * t)

/-- The unit cost in closed form, `f(1 − e^{−rH})/r` (Tirole, §8.6.1.1, p. 338). -/
theorem elUnitCost_eq {r : ℝ} (hr : r ≠ 0) (f H : ℝ) :
    elUnitCost r f H = f / r * (1 - Real.exp (-r * H)) := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) H,
      HasDerivAt (fun t => -(f / r) * Real.exp (-r * t)) (f * Real.exp (-r * t)) t := by
    intro t _
    have h := (((hasDerivAt_id' t).const_mul (-r)).exp).const_mul (-(f / r))
    refine h.congr_deriv ?_
    field_simp
  have hc : Continuous fun t => f * Real.exp (-r * t) := by fun_prop
  rw [elUnitCost, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.intervalIntegrable _ _)]
  simp only [mul_zero, Real.exp_zero]
  ring

/-- `∫_c^∞ A e^{−rt} dt = A e^{−rc}/r` for `r > 0`. -/
theorem el_integral_Ioi {r : ℝ} (hr : 0 < r) (A c : ℝ) :
    ∫ t in Set.Ioi c, A * Real.exp (-r * t) = A * Real.exp (-r * c) / r := by
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith) c]
  field_simp

/-- `e^{−r n (H − Δ)} = (e^{−r(H − Δ)})ⁿ` and the geometric series
`1 + e^{−r(H−Δ)} + e^{−2r(H−Δ)} + ⋯ = 1/(1 − e^{−r(H−Δ)})`, for `r > 0`, `Δ < H`. -/
theorem el_tsum {r H Δ : ℝ} (hr : 0 < r) (hΔ : Δ < H) :
    ∑' n : ℕ, Real.exp (-r * (n * (H - Δ))) = (1 - Real.exp (-r * (H - Δ)))⁻¹ := by
  have he : ∀ n : ℕ, Real.exp (-r * (n * (H - Δ))) = Real.exp (-r * (H - Δ)) ^ n := by
    intro n
    rw [← Real.exp_nat_mul]
    ring_nf
  simp_rw [he]
  refine tsum_geometric_of_lt_one (Real.exp_pos _).le ?_
  rw [Real.exp_lt_one_iff]
  nlinarith

/-- The incumbent's present discounted profit (Tirole, §8.6.1.1, p. 339): the monopoly flow
`Π̃ᵐ` forever, minus the unit cost repeated at dates `0, H − Δ, 2(H − Δ), …`. -/
noncomputable def elV (r f H Δ Pm : ℝ) : ℝ :=
  (∫ t in Set.Ioi 0, Pm * Real.exp (-r * t)) -
    elUnitCost r f H * ∑' n : ℕ, Real.exp (-r * (n * (H - Δ)))

/-- **Equation (8.1)** (Tirole, §8.6.1.1, p. 339). For `r > 0` and `Δ < H`,
`V = Π̃ᵐ/r − (f/r)(1 − e^{−rH})/(1 − e^{−r(H−Δ)})`. -/
theorem eq_8_1 {r f H Δ Pm : ℝ} (hr : 0 < r) (hΔ : Δ < H) :
    elV r f H Δ Pm =
      Pm / r - f / r * ((1 - Real.exp (-r * H)) / (1 - Real.exp (-r * (H - Δ)))) := by
  rw [elV, el_tsum hr hΔ, elUnitCost_eq hr.ne', el_integral_Ioi hr]
  simp only [mul_zero, Real.exp_zero, mul_one]
  ring

/-- The entrant's value from entering when the incumbent's unit is `H − Δ` old (Tirole,
§8.6.1.1, p. 339): it bears the same capital schedule as an incumbent from its entry date on, but
earns zero gross profit (Bertrand duopoly) during its first `Δ` years and the monopoly flow
afterwards. -/
noncomputable def elEntrant (r f H Δ Pm : ℝ) : ℝ :=
  (∫ t in Set.Ioi Δ, Pm * Real.exp (-r * t)) -
    elUnitCost r f H * ∑' n : ℕ, Real.exp (-r * (n * (H - Δ)))

/-- **Claim** (Tirole, §8.6.1.1, p. 339). The entrant's value is `V` minus the monopoly profit
forgone during its first `Δ` years: `V − ∫₀^Δ Π̃ᵐe^{−rt}dt = V − Π̃ᵐ(1 − e^{−rΔ})/r`. -/
theorem claim_8_6_a {r f H Δ Pm : ℝ} (hr : 0 < r) :
    elEntrant r f H Δ Pm = elV r f H Δ Pm - ∫ t in (0 : ℝ)..Δ, Pm * Real.exp (-r * t) ∧
      elEntrant r f H Δ Pm = elV r f H Δ Pm - Pm * (1 - Real.exp (-r * Δ)) / r := by
  have h1 : ∫ t in (0 : ℝ)..Δ, Pm * Real.exp (-r * t) = Pm * (1 - Real.exp (-r * Δ)) / r := by
    have := elUnitCost_eq hr.ne' Pm Δ
    rw [elUnitCost] at this
    rw [this]
    ring
  have h2 : elEntrant r f H Δ Pm = elV r f H Δ Pm - Pm * (1 - Real.exp (-r * Δ)) / r := by
    rw [elEntrant, elV, el_integral_Ioi hr, el_integral_Ioi hr]
    simp only [mul_zero, Real.exp_zero, mul_one]
    ring
  exact ⟨h2.trans (by rw [h1]), h2⟩

/-- `e^{−r(H − Δ)} = e^{−rH}/e^{−rΔ}`. -/
theorem el_exp_sub (r H Δ : ℝ) :
    Real.exp (-r * (H - Δ)) = Real.exp (-r * H) / Real.exp (-r * Δ) := by
  rw [← Real.exp_sub]
  ring_nf

/-- **Equation (8.3)** (Tirole, §8.6.1.1, p. 339). For `r, f > 0` and `0 ≤ Δ < H`, the
deterrence condition (8.2), `V − Π̃ᵐ(1 − e^{−rΔ})/r = 0`, is equivalent to
`Π̃ᵐ/f = (1 − e^{−rH})/(e^{−rΔ} − e^{−rH})`. -/
theorem eq_8_3 {r f H Δ Pm : ℝ} (hr : 0 < r) (hf : 0 < f) (hΔ : Δ < H) :
    elV r f H Δ Pm - Pm * (1 - Real.exp (-r * Δ)) / r = 0 ↔
      Pm / f = (1 - Real.exp (-r * H)) / (Real.exp (-r * Δ) - Real.exp (-r * H)) := by
  rw [eq_8_1 hr hΔ, el_exp_sub]
  set x := Real.exp (-r * Δ) with hx
  set h := Real.exp (-r * H) with hh
  have hx0 : 0 < x := Real.exp_pos _
  have hxh : h < x := Real.exp_lt_exp.mpr (by nlinarith)
  have hxh' : x - h ≠ 0 := by linarith
  have hden : 1 - h / x = (x - h) / x := by field_simp
  have key : Pm / r - f / r * ((1 - h) / (1 - h / x)) - Pm * (1 - x) / r =
      x / r * (Pm - f * (1 - h) / (x - h)) := by
    rw [hden]
    field_simp
    ring
  rw [key, mul_eq_zero, sub_eq_zero]
  have hxr : x / r ≠ 0 := div_ne_zero hx0.ne' hr.ne'
  constructor
  · rintro (h0 | h0)
    · exact absurd h0 hxr
    · rw [h0]
      field_simp
  · intro h0
    right
    rw [div_eq_div_iff hf.ne' hxh'] at h0
    field_simp
    linarith

/-- The solution of (8.3): `Δ = −(1/r) log(e^{−rH} + (f/Π̃ᵐ)(1 − e^{−rH}))`
(Tirole, §8.6.1.1, p. 339). -/
noncomputable def elDelta (r f H Pm : ℝ) : ℝ :=
  -(1 / r) * Real.log (Real.exp (-r * H) + f / Pm * (1 - Real.exp (-r * H)))

/-- `e^{−rΔ} = e^{−rH} + (f/Π̃ᵐ)(1 − e^{−rH})` at `Δ = elDelta`. -/
theorem el_exp_delta {r f H Pm : ℝ} (hr : 0 < r) (hf : 0 < f) (hPm : f < Pm) (hH : 0 < H) :
    Real.exp (-r * elDelta r f H Pm) = Real.exp (-r * H) + f / Pm * (1 - Real.exp (-r * H)) := by
  have hpos : 0 < Real.exp (-r * H) + f / Pm * (1 - Real.exp (-r * H)) := by
    have h1 : Real.exp (-r * H) < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
    have : 0 < f / Pm := div_pos hf (by linarith)
    nlinarith [Real.exp_pos (-r * H)]
  rw [elDelta, show -r * (-(1 / r) * Real.log (Real.exp (-r * H) + f / Pm *
      (1 - Real.exp (-r * H)))) = Real.log (Real.exp (-r * H) + f / Pm *
      (1 - Real.exp (-r * H))) by field_simp, Real.exp_log hpos]

/-- **Equation (8.2)** (Tirole, §8.6.1.1, p. 339), existence. For `r, H > 0` and
`0 < f < Π̃ᵐ`, `Δ = elDelta` lies in `(0, H)` and satisfies (8.2) and (8.3). -/
theorem eq_8_2 {r f H Pm : ℝ} (hr : 0 < r) (hf : 0 < f) (hPm : f < Pm) (hH : 0 < H) :
    0 < elDelta r f H Pm ∧ elDelta r f H Pm < H ∧
      elV r f H (elDelta r f H Pm) Pm -
        Pm * (1 - Real.exp (-r * elDelta r f H Pm)) / r = 0 ∧
      Pm / f = (1 - Real.exp (-r * H)) /
        (Real.exp (-r * elDelta r f H Pm) - Real.exp (-r * H)) := by
  have hx := el_exp_delta hr hf hPm hH
  set Δ := elDelta r f H Pm
  set h := Real.exp (-r * H) with hh
  have h1 : h < 1 := by rw [hh, Real.exp_lt_one_iff]; nlinarith
  have hθ : 0 < f / Pm := div_pos hf (by linarith)
  have hθ1 : f / Pm < 1 := (div_lt_one (by linarith)).mpr hPm
  have hlt1 : Real.exp (-r * Δ) < 1 := by rw [hx]; nlinarith
  have hgt : h < Real.exp (-r * Δ) := by rw [hx]; nlinarith
  have hΔ0 : 0 < Δ := by
    rw [Real.exp_lt_one_iff] at hlt1
    nlinarith
  have hΔH : Δ < H := by
    rw [hh, Real.exp_lt_exp] at hgt
    nlinarith
  have h83 : Pm / f = (1 - h) / (Real.exp (-r * Δ) - h) := by
    rw [hx, show h + f / Pm * (1 - h) - h = f / Pm * (1 - h) by ring]
    have : 1 - h ≠ 0 := by linarith
    field_simp
  exact ⟨hΔ0, hΔH, (eq_8_3 hr hf hΔH).mpr h83, h83⟩

/-- **Equation (8.2)** (Tirole, §8.6.1.1, p. 339), uniqueness: any `Δ < H` satisfying (8.2) is
`elDelta`. -/
theorem eq_8_2_unique {r f H Pm Δ : ℝ} (hr : 0 < r) (hf : 0 < f) (hPm : f < Pm) (hH : 0 < H)
    (hΔ : Δ < H) (h82 : elV r f H Δ Pm - Pm * (1 - Real.exp (-r * Δ)) / r = 0) :
    Δ = elDelta r f H Pm := by
  have h83 := (eq_8_3 hr hf hΔ).mp h82
  have hx := el_exp_delta hr hf hPm hH
  have hxh : Real.exp (-r * H) < Real.exp (-r * Δ) := Real.exp_lt_exp.mpr (by nlinarith)
  have h1 : Real.exp (-r * H) < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
  have hPm0 : 0 < Pm := by linarith
  have he : Real.exp (-r * Δ) = Real.exp (-r * elDelta r f H Pm) := by
    rw [hx]
    rw [div_eq_div_iff hf.ne' (by linarith)] at h83
    set x := Real.exp (-r * Δ)
    set h := Real.exp (-r * H)
    have : f / Pm * (1 - h) = x - h := by
      rw [div_mul_eq_mul_div, div_eq_iff hPm0.ne']
      linarith
    linarith
  have := Real.exp_injective he
  nlinarith

/-- **Claim** (Tirole, §8.6.1.1, p. 339). Under `f < Π̃ᵐ < 2f`, any `Δ ∈ [0, H)` satisfying (8.3)
satisfies `0 < Δ < H/2`. (`Π̃ᵐ < 2f` gives `e^{−rΔ} > (1 + e^{−rH})/2 ≥ e^{−rH/2}`.) -/
theorem claim_8_6_b {r f H Δ Pm : ℝ} (hr : 0 < r) (hf : 0 < f) (hPm : f < Pm)
    (hPm2 : Pm < 2 * f) (hH : 0 < H) (hΔ : Δ < H)
    (h83 : Pm / f = (1 - Real.exp (-r * H)) / (Real.exp (-r * Δ) - Real.exp (-r * H))) :
    0 < Δ ∧ Δ < H / 2 := by
  set x := Real.exp (-r * Δ) with hx
  set s := Real.exp (-r * (H / 2)) with hs
  have hss : Real.exp (-r * H) = s * s := by rw [hs, ← Real.exp_add]; ring_nf
  rw [hss] at h83
  have hxh : s * s < x := by rw [← hss]; exact Real.exp_lt_exp.mpr (by nlinarith)
  have hs1 : s < 1 := by rw [hs, Real.exp_lt_one_iff]; nlinarith
  have hs0 : 0 < s := Real.exp_pos _
  rw [div_eq_div_iff hf.ne' (by linarith)] at h83
  have hPm0 : 0 < Pm := by linarith
  constructor
  · have hx1 : x < 1 := by nlinarith
    rw [hx, Real.exp_lt_one_iff] at hx1
    nlinarith
  · have hxs : s < x := by nlinarith [sq_nonneg (1 - s)]
    rw [hx, hs, Real.exp_lt_exp] at hxs
    nlinarith

/-- The derivative at `H = 0` of `H ↦ log(e^{−rH} + θ(1 − e^{−rH}))` is `−r(1 − θ)`. -/
theorem el_hasDerivAt_log (r θ : ℝ) :
    HasDerivAt (fun H => Real.log (Real.exp (-r * H) + θ * (1 - Real.exp (-r * H))))
      (-r * (1 - θ)) 0 := by
  have he : HasDerivAt (fun H => Real.exp (-r * H)) (Real.exp (-r * 0) * -r) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul (-r)).exp).congr_deriv (by simp)
  have hin := he.add ((he.const_sub 1).const_mul θ)
  have hl := hin.log (by simp)
  convert hl using 1
  simp only [mul_zero, Real.exp_zero, Pi.add_apply, sub_self, add_zero, div_one]
  ring

/-- `Δ/H → 1 − f/Π̃ᵐ` as `H → 0⁺` (the content of (8.4)). -/
theorem el_tendsto_ratio {r f Pm : ℝ} (hr : 0 < r) :
    Tendsto (fun H => elDelta r f H Pm / H) (𝓝[>] 0) (𝓝 (1 - f / Pm)) := by
  have h := (el_hasDerivAt_log r (f / Pm)).tendsto_slope_zero_right
  have h2 := h.const_mul (-(1 / r))
  have he : -(1 / r) * (-r * (1 - f / Pm)) = 1 - f / Pm := by field_simp
  rw [he] at h2
  refine h2.congr' (Eventually.of_forall fun H => ?_)
  simp only [zero_add, mul_zero, Real.exp_zero, sub_self, mul_zero, add_zero, Real.log_one,
    sub_zero, smul_eq_mul, elDelta]
  ring

/-- **Equation (8.4)** (Tirole, §8.6.1.1, p. 340). As commitments become short (`H → 0⁺`), the
solution `Δ` of (8.3) satisfies `Δ/H → 1 − f/Π̃ᵐ`. -/
theorem eq_8_4 {r f Pm : ℝ} (hr : 0 < r) :
    Tendsto (fun H => elDelta r f H Pm / H) (𝓝[>] 0) (𝓝 (1 - f / Pm)) :=
  el_tendsto_ratio hr

/-- **Claim** (Tirole, §8.6.1.1, p. 339), the first-order Taylor approximation
`Π̃ᵐ/f ≃ rH/(rH − rΔ) = H/(H − Δ)`, stated as a limit: for `0 < f < Π̃ᵐ`,
`H/(H − Δ) → Π̃ᵐ/f` as `H → 0⁺`, `Δ` the solution of (8.3). -/
theorem claim_8_6_c {r f Pm : ℝ} (hr : 0 < r) (hf : 0 < f) (hPm : f < Pm) :
    Tendsto (fun H => H / (H - elDelta r f H Pm)) (𝓝[>] 0) (𝓝 (Pm / f)) := by
  have h := ((el_tendsto_ratio (f := f) (Pm := Pm) hr).const_sub 1).inv₀
    (by rw [sub_sub_cancel]; exact (div_pos hf (by linarith)).ne')
  rw [sub_sub_cancel, inv_div] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with H (hH : 0 < H)
  field_simp

/-- **Claim** (Tirole, §8.6.1.1, p. 340). The incumbent holds two units during a fraction
`Δ/(H − Δ)` of the time (`figure_8_15`), and `Δ/(H − Δ) → (Π̃ᵐ − f)/f` as `H → 0⁺`. -/
theorem claim_8_6_d {r f Pm : ℝ} (hr : 0 < r) (hf : 0 < f) (hPm : f < Pm) :
    Tendsto (fun H => elDelta r f H Pm / (H - elDelta r f H Pm)) (𝓝[>] 0)
      (𝓝 ((Pm - f) / f)) := by
  have h := (claim_8_6_c hr hf hPm).sub_const 1
  have he : Pm / f - 1 = (Pm - f) / f := by field_simp
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with H (hH : 0 < H)
  have h0 : H - elDelta r f H Pm ≠ 0 := by
    have := (eq_8_2 hr hf hPm hH).2.1
    linarith
  field_simp
  ring

/-- `Δ → 0` as `H → 0⁺`. -/
theorem el_delta_tendsto_zero {r f Pm : ℝ} (hr : 0 < r) :
    Tendsto (fun H => elDelta r f H Pm) (𝓝[>] 0) (𝓝 0) := by
  have h := (el_tendsto_ratio (f := f) (Pm := Pm) hr).mul
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := (𝓝 (0 : ℝ)))))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with H (hH : 0 < H)
  simp only [id]
  field_simp

/-- **Equation (8.5)** (Tirole, §8.6.1.1, p. 340). For `0 < f < Π̃ᵐ`, the incumbent's value at
the solution of (8.2) tends to zero as `H → 0⁺`: `V ≃ 0`, the monopoly rent is dissipated. -/
theorem eq_8_5 {r f Pm : ℝ} (hr : 0 < r) (hf : 0 < f) (hPm : f < Pm) :
    Tendsto (fun H => elV r f H (elDelta r f H Pm) Pm) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous fun Δ : ℝ => Pm * (1 - Real.exp (-r * Δ)) / r := by fun_prop
  have h := (hc.tendsto 0).comp (el_delta_tendsto_zero (f := f) (Pm := Pm) hr)
  simp only [mul_zero, Real.exp_zero, sub_self, zero_div] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with H (hH : 0 < H)
  have := (eq_8_2 hr hf hPm hH).2.2.1
  simp only [Function.comp]
  linarith

/-- **Figure 8.15** (Tirole, §8.6.1.1, p. 339), the incumbent's investment path: unit `n` is
installed at `n(H − Δ)` and lasts `H`. For `0 < Δ < H/2`: at every date `t ≥ 0` some unit is
alive; two alive units are consecutive (at most two units at a time); and units `n`, `n + 1` are
both alive exactly on `[(n + 1)(H − Δ), n(H − Δ) + H)`, an interval of length `Δ` in each cycle
of length `H − Δ`. -/
theorem figure_8_15 {H Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ : Δ < H / 2) :
    (∀ t : ℝ, 0 ≤ t → ∃ n : ℕ, n * (H - Δ) ≤ t ∧ t < n * (H - Δ) + H) ∧
    (∀ (n m : ℕ) (t : ℝ), n * (H - Δ) ≤ t → t < n * (H - Δ) + H →
      m * (H - Δ) ≤ t → t < m * (H - Δ) + H → n ≤ m + 1 ∧ m ≤ n + 1) ∧
    (∀ (n : ℕ) (t : ℝ), ((n * (H - Δ) ≤ t ∧ t < n * (H - Δ) + H) ∧
      ((n + 1 : ℕ) * (H - Δ) ≤ t ∧ t < (n + 1 : ℕ) * (H - Δ) + H)) ↔
        ((n + 1 : ℕ) * (H - Δ) ≤ t ∧ t < n * (H - Δ) + H)) ∧
    ∀ n : ℕ, (n * (H - Δ) + H) - ((n + 1 : ℕ) * (H - Δ)) = Δ := by
  have hc : 0 < H - Δ := by linarith
  refine ⟨fun t ht => ?_, fun n m t h1 h2 h3 h4 => ?_, fun n t => ?_, fun n => by push_cast; ring⟩
  · refine ⟨⌊t / (H - Δ)⌋₊, ?_, ?_⟩
    · have := Nat.floor_le (div_nonneg ht hc.le)
      rwa [le_div_iff₀ hc] at this
    · have := Nat.lt_floor_add_one (t / (H - Δ))
      rw [div_lt_iff₀ hc] at this
      nlinarith
  · constructor
    · by_contra hlt
      have : (m : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : m + 2 ≤ n)
      nlinarith
    · by_contra hlt
      have : (n : ℝ) + 2 ≤ m := by exact_mod_cast (by omega : n + 2 ≤ m)
      nlinarith
  · push_cast
    constructor
    · rintro ⟨⟨_, h2⟩, h3, _⟩
      exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by nlinarith, h2⟩, h1, by nlinarith⟩

/-! ## Footnote 74: Poisson commitments, p. 340 -/

/-- The effective discount rate of footnote 74 over an interval `Δt`:
`D(Δt) = (1 − (1 − λΔt)e^{−rΔt})/Δt`. -/
noncomputable def pcRate (lam r dt : ℝ) : ℝ := (1 - (1 - lam * dt) * Real.exp (-r * dt)) / dt

/-- `D(Δt) > 0` for `λ, r, Δt > 0` and `λΔt ≤ 1`. -/
theorem pcRate_pos {lam r dt : ℝ} (hl : 0 < lam) (hr : 0 < r) (hdt : 0 < dt)
    (hldt : lam * dt ≤ 1) : 0 < pcRate lam r dt := by
  have he : Real.exp (-r * dt) < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
  have he0 := Real.exp_pos (-r * dt)
  have : (1 - lam * dt) * Real.exp (-r * dt) < 1 := by nlinarith
  exact div_pos (by linarith) hdt

/-- **Footnote 74** (Tirole, §8.6.1.1, p. 340), the recursion for each `Δt`. Firm 1, renewing
its capital against `K₂`, chooses `K₁ ∈ X`; its flow profit net of the fixed cost is
`A(K₁) = Π¹(K₁, K₂) − f`; the commitment lapses with probability `λΔt`, after which firm 1 earns
`W¹(K₁)`. (i) The printed recursion
`V = max_{K₁}{A(K₁)Δt + λΔt W¹(K₁)e^{−rΔt}} + (1 − λΔt)V e^{−rΔt}` (its last term does not depend
on `K₁`) holds iff `V = max_{K₁}(A(K₁) + λe^{−rΔt}W¹(K₁))/D(Δt)`. (ii) The value `U(K₁)` of staying
locked at `K₁`, `U = AΔt + λΔt W¹e^{−rΔt} + (1 − λΔt)U e^{−rΔt}`, is
`U(K₁) = (A(K₁) + λe^{−rΔt}W¹(K₁))/D(Δt)`; so the printed recursion's `V` is `max_{K₁} U(K₁)`. -/
theorem footnote_8_74 {X : Type*} (A W : X → ℝ) {lam r dt : ℝ} (hl : 0 < lam) (hr : 0 < r)
    (hdt : 0 < dt) (hldt : lam * dt ≤ 1) (V : ℝ) :
    (((∀ K, A K * dt + lam * dt * W K * Real.exp (-r * dt) +
        (1 - lam * dt) * V * Real.exp (-r * dt) ≤ V) ∧
      ∃ K, A K * dt + lam * dt * W K * Real.exp (-r * dt) +
        (1 - lam * dt) * V * Real.exp (-r * dt) = V) ↔
      IsGreatest (Set.range fun K =>
        (A K + lam * Real.exp (-r * dt) * W K) / pcRate lam r dt) V) ∧
    ∀ K U, (U = A K * dt + lam * dt * W K * Real.exp (-r * dt) +
        (1 - lam * dt) * U * Real.exp (-r * dt) ↔
      U = (A K + lam * Real.exp (-r * dt) * W K) / pcRate lam r dt) := by
  have hD := pcRate_pos hl hr hdt hldt
  set e := Real.exp (-r * dt) with he
  have hDdef : pcRate lam r dt * dt = 1 - (1 - lam * dt) * e := by
    rw [pcRate, div_mul_cancel₀ _ hdt.ne']
  have key : ∀ K U, (A K * dt + lam * dt * W K * e + (1 - lam * dt) * U * e ≤ U ↔
      (A K + lam * e * W K) / pcRate lam r dt ≤ U) ∧
      (A K * dt + lam * dt * W K * e + (1 - lam * dt) * U * e = U ↔
      (A K + lam * e * W K) / pcRate lam r dt = U) := by
    intro K U
    rw [div_le_iff₀ hD, div_eq_iff hD.ne']
    have h' : dt * (U * pcRate lam r dt) = U - (1 - lam * dt) * U * e := by
      linear_combination U * hDdef
    constructor
    · constructor
      · intro h
        refine le_of_mul_le_mul_left ?_ hdt
        rw [h']
        linarith
      · intro h
        have := mul_le_mul_of_nonneg_left h hdt.le
        rw [h'] at this
        linarith
    · constructor
      · intro h
        have : dt * (A K + lam * e * W K) = dt * (U * pcRate lam r dt) := by
          linear_combination h - U * hDdef
        exact mul_left_cancel₀ hdt.ne' this
      · intro h
        linear_combination dt * h + U * hDdef
  refine ⟨⟨fun ⟨h1, K, h2⟩ => ⟨⟨K, ((key K V).2.mp h2)⟩, ?_⟩, fun ⟨⟨K, hK⟩, h2⟩ => ⟨?_, K,
    (key K V).2.mpr hK⟩⟩, fun K U => ?_⟩
  · rintro _ ⟨K', rfl⟩
    exact (key K' V).1.mp (h1 K')
  · intro K'
    exact (key K' V).1.mpr (h2 ⟨K', rfl⟩)
  · rw [eq_comm, (key K U).2, eq_comm]

/-- **Footnote 74** (Tirole, §8.6.1.1, p. 340), the limit `Δt → 0⁺`: `D(Δt) → λ + r`, so the
value of a commitment `K₁` tends to `(Π¹(K₁, K₂) − f)/(λ + r) + (λ/(λ + r))W¹(K₁)`, the
discrete sequential-move form with gross profit `Π̂¹ = Π¹/(λ + r)` and discount factor
`δ = λ/(λ + r)`. -/
theorem footnote_8_74_limit {lam r : ℝ} (hl : 0 < lam) (hr : 0 < r) (P1 f w : ℝ) :
    Tendsto (pcRate lam r) (𝓝[>] 0) (𝓝 (lam + r)) ∧
    Tendsto (fun dt => (P1 - f + lam * Real.exp (-r * dt) * w) / pcRate lam r dt) (𝓝[>] 0)
      (𝓝 ((P1 - f) / (lam + r) + lam / (lam + r) * w)) ∧
    (P1 - f) / (lam + r) + lam / (lam + r) * w =
      P1 / (lam + r) - f / (lam + r) + lam / (lam + r) * w := by
  have hφ : HasDerivAt (fun t => (1 - lam * t) * Real.exp (-r * t)) (-lam - r) 0 := by
    have h1 : HasDerivAt (fun t => 1 - lam * t) (-(lam * 1)) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).const_mul lam).const_sub 1
    have h2 : HasDerivAt (fun t => Real.exp (-r * t)) (Real.exp (-r * 0) * (-r * 1)) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).const_mul (-r)).exp
    refine (h1.mul h2).congr_deriv ?_
    simp only [mul_one, mul_zero, sub_zero, Real.exp_zero, one_mul]
    ring
  have hD : Tendsto (pcRate lam r) (𝓝[>] 0) (𝓝 (lam + r)) := by
    have h := hφ.tendsto_slope_zero_right.neg
    rw [neg_sub', sub_neg_eq_add, neg_neg] at h
    refine h.congr' (Eventually.of_forall fun t => ?_)
    simp only [zero_add, mul_zero, sub_zero, Real.exp_zero, mul_one, smul_eq_mul, pcRate]
    ring
  have hL : lam + r ≠ 0 := by linarith
  have he : Tendsto (fun dt => Real.exp (-r * dt)) (𝓝[>] 0) (𝓝 1) := by
    have := ((by fun_prop : Continuous fun dt : ℝ => Real.exp (-r * dt)).tendsto 0)
    simp only [mul_zero, Real.exp_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  refine ⟨hD, ?_, by ring⟩
  have h := ((tendsto_const_nhds (x := P1 - f)).add
    ((he.const_mul lam).mul_const w)).div hD hL
  convert h using 2
  field_simp

/-- **Footnote 74** (Tirole, §8.6.1.1, p. 340), the maximised value. With `|A|, |W¹| ≤ B` on `X`,
if `V(Δt)` is the supremum over `K₁` of the per-`Δt` values (`footnote_8_74`) and `V₀` the
supremum of the limit values, then `V(Δt) → V₀`:
`V¹(K₂) = max_{K₁}((Π¹(K₁, K₂) − f)/(λ + r) + (λ/(λ + r))W¹(K₁))` in the limit. -/
theorem footnote_8_74_sup {X : Type*} (A W : X → ℝ) {lam r B : ℝ} (hl : 0 < lam) (hr : 0 < r)
    (hA : ∀ K, |A K| ≤ B) (hW : ∀ K, |W K| ≤ B) (V : ℝ → ℝ) (V₀ : ℝ)
    (hV : ∀ dt, 0 < dt → IsLUB (Set.range fun K =>
      (A K + lam * Real.exp (-r * dt) * W K) / pcRate lam r dt) (V dt))
    (hV₀ : IsLUB (Set.range fun K => A K / (lam + r) + lam / (lam + r) * W K) V₀) :
    Tendsto V (𝓝[>] 0) (𝓝 V₀) := by
  set L := lam + r
  have hL : L ≠ 0 := by positivity
  have hD := (footnote_8_74_limit hl hr 0 0 0).1
  have he : Tendsto (fun dt => Real.exp (-r * dt)) (𝓝[>] 0) (𝓝 1) := by
    have := ((by fun_prop : Continuous fun dt : ℝ => Real.exp (-r * dt)).tendsto 0)
    simp only [mul_zero, Real.exp_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  set ε : ℝ → ℝ := fun dt => B * |1 / pcRate lam r dt - 1 / L| +
    lam * B * |Real.exp (-r * dt) / pcRate lam r dt - 1 / L| with hε
  have hε0 : Tendsto ε (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun dt => 1 / pcRate lam r dt) (𝓝[>] 0) (𝓝 (1 / L)) :=
      (tendsto_const_nhds.div hD hL)
    have h2 : Tendsto (fun dt => Real.exp (-r * dt) / pcRate lam r dt) (𝓝[>] 0)
        (𝓝 (1 / L)) := he.div hD hL
    have := (((h1.sub_const (1 / L)).abs).const_mul B).add
      (((h2.sub_const (1 / L)).abs).const_mul (lam * B))
    simp only [sub_self, abs_zero, mul_zero, add_zero] at this
    exact this
  have hbound : ∀ dt K, |(A K + lam * Real.exp (-r * dt) * W K) / pcRate lam r dt -
      (A K / L + lam / L * W K)| ≤ ε dt := by
    intro dt K
    have hid : (A K + lam * Real.exp (-r * dt) * W K) / pcRate lam r dt -
        (A K / L + lam / L * W K) = A K * (1 / pcRate lam r dt - 1 / L) +
          lam * W K * (Real.exp (-r * dt) / pcRate lam r dt - 1 / L) := by ring
    rw [hid]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hA K) (abs_nonneg _)
    · rw [abs_mul, abs_mul, abs_of_pos hl]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hW K)
        (abs_nonneg (Real.exp (-r * dt) / pcRate lam r dt - 1 / L))) hl.le
      linarith
  have hup : ∀ dt, 0 < dt → V dt ≤ V₀ + ε dt := by
    intro dt hdt
    refine (hV dt hdt).2 ?_
    rintro _ ⟨K, rfl⟩
    have h1 := (abs_le.mp (hbound dt K)).2
    have h2 : A K / L + lam / L * W K ≤ V₀ := hV₀.1 ⟨K, rfl⟩
    linarith
  have hlo : ∀ dt, 0 < dt → V₀ - ε dt ≤ V dt := by
    intro dt hdt
    have : V₀ ≤ V dt + ε dt := by
      refine hV₀.2 ?_
      rintro _ ⟨K, rfl⟩
      have h1 := (abs_le.mp (hbound dt K)).1
      have h2 := (hV dt hdt).1 ⟨K, rfl⟩
      simp only at h2
      linarith
    linarith
  have hu : Tendsto (fun dt => V₀ + ε dt) (𝓝[>] 0) (𝓝 V₀) := by
    simpa using hε0.const_add V₀
  have hlw : Tendsto (fun dt => V₀ - ε dt) (𝓝[>] 0) (𝓝 V₀) := by
    simpa using hε0.const_sub V₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlw hu ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with dt (hdt : 0 < dt)
    exact hlo dt hdt
  · filter_upwards [self_mem_nhdsWithin] with dt (hdt : 0 < dt)
    exact hup dt hdt

/-! ## Contestability (Maskin–Tirole), pp. 340–341 -/

/-- Per-period gross profit `Π̃(Kᵢ, Kⱼ) = Kᵢ(P(Kᵢ + Kⱼ) − c − c₀)` of a firm with capacity `Kᵢ`
when its rival has `Kⱼ`, capacities fully used (Tirole, §8.6.1.1, p. 340; `c` the marginal cost
of production, `c₀` of installing capacity). -/
def mtProfit (P : ℝ → ℝ) (c c₀ Ki Kj : ℝ) : ℝ := Ki * (P (Ki + Kj) - c - c₀)

/-- **Claim** (Tirole, §8.6.1.1, p. 341). If `Π̃ᵐ` bounds `K(P(K) − c − c₀)` for every `K` and
`Π̃ᵐ < 2f`, then `2Π̃(K, K) ≤ Π̃ᵐ < 2f` and an entrant facing a rival of equal capacity loses
money: `Π̃(K, K) − f < 0`. -/
theorem claim_8_6_e_loss {P : ℝ → ℝ} {c c₀ f Pm : ℝ}
    (hm : ∀ K, K * (P K - c - c₀) ≤ Pm) (h2 : Pm < 2 * f) (K : ℝ) :
    2 * mtProfit P c c₀ K K ≤ Pm ∧ mtProfit P c c₀ K K - f < 0 := by
  have h := hm (K + K)
  have he : 2 * mtProfit P c c₀ K K = (K + K) * (P (K + K) - c - c₀) := by
    rw [mtProfit]; ring
  exact ⟨he ▸ h, by linarith⟩

/-- The discounted sum `A + δB + δ²B + ⋯ = A + (δ/(1 − δ))B`, for `0 ≤ δ < 1`. -/
theorem mt_tsum {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (A B : ℝ) :
    ∑' s : ℕ, δ ^ s * (if s = 0 then A else B) = A + δ / (1 - δ) * B := by
  have hs : Summable fun s : ℕ => δ ^ (s + 1) * B :=
    ((summable_geometric_of_lt_one h0 h1).mul_left (δ * B)).congr fun s => by ring
  have hs' : Summable fun s : ℕ => δ ^ s * (if s = 0 then A else B) := by
    refine (summable_nat_add_iff 1).mp (hs.congr fun s => ?_)
    simp
  rw [hs'.tsum_eq_zero_add]
  simp only [pow_zero, ↓reduceIte, one_mul, Nat.add_eq_zero_iff, one_ne_zero, and_false]
  have : ∑' s : ℕ, δ ^ (s + 1) * B = δ * B * ∑' s : ℕ, δ ^ s := by
    rw [← tsum_mul_left]
    congr 1
    ext s
    ring
  rw [this, tsum_geometric_of_lt_one h0 h1]
  field_simp

/-- **Equation (8.6)** (Tirole, §8.6.1.1, p. 341). An entrant that matches the incumbent's
capacity `K*` earns `Π̃(K*, K*) − f` in its first period, after which the incumbent exits and the
entrant earns `Π̃(K*, 0) − f` forever: `δ[Π̃(K*, 0) − f] + δ²[Π̃(K*, 0) − f] + ⋯ =
δ[Π̃(K*, 0) − f]/(1 − δ)`; the entrant is indifferent iff
`[Π̃(K*, K*) − f] + (δ/(1 − δ))[Π̃(K*, 0) − f] = 0`. -/
theorem eq_8_6 (Pt : ℝ → ℝ → ℝ) {δ f : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (Kst : ℝ) :
    ∑' s : ℕ, δ ^ (s + 1) * (Pt Kst 0 - f) = δ * (Pt Kst 0 - f) / (1 - δ) ∧
    (∑' s : ℕ, δ ^ s * (if s = 0 then Pt Kst Kst - f else Pt Kst 0 - f) = 0 ↔
      (Pt Kst Kst - f) + δ / (1 - δ) * (Pt Kst 0 - f) = 0) := by
  refine ⟨?_, by rw [mt_tsum h0 h1]⟩
  have : ∑' s : ℕ, δ ^ (s + 1) * (Pt Kst 0 - f) = δ * (Pt Kst 0 - f) * ∑' s : ℕ, δ ^ s := by
    rw [← tsum_mul_left]
    congr 1
    ext s
    ring
  rw [this, tsum_geometric_of_lt_one h0 h1]
  field_simp

/-- **Claim** (Tirole, §8.6.1.1, p. 341). Short commitments (`δ → 1⁻`): if `K*(δ)` satisfies
(8.6) for `δ` near 1 and the first-period duopoly loss `Π̃(K*, K*) − f` stays bounded, the
monopolist's per-period profit `Π̃(K*, 0) − f` tends to 0; it is positive whenever
`Π̃(K*, K*) − f < 0` (`claim_8_6_e_loss`). -/
theorem claim_8_6_f (Pt : ℝ → ℝ → ℝ) (Kst : ℝ → ℝ) {f B δ₀ : ℝ} (hδ₀ : δ₀ < 1)
    (h86 : ∀ δ, δ₀ < δ → δ < 1 → 0 < δ →
      (Pt (Kst δ) (Kst δ) - f) + δ / (1 - δ) * (Pt (Kst δ) 0 - f) = 0)
    (hB : ∀ δ, δ₀ < δ → δ < 1 → |Pt (Kst δ) (Kst δ) - f| ≤ B) :
    Tendsto (fun δ => Pt (Kst δ) 0 - f) (𝓝[<] 1) (𝓝 0) ∧
    ∀ δ, δ₀ < δ → δ < 1 → 0 < δ → Pt (Kst δ) (Kst δ) - f < 0 → 0 < Pt (Kst δ) 0 - f := by
  have hsol : ∀ δ, δ₀ < δ → δ < 1 → 0 < δ →
      Pt (Kst δ) 0 - f = -((1 - δ) / δ) * (Pt (Kst δ) (Kst δ) - f) := by
    intro δ ha hb hc
    have h := h86 δ ha hb hc
    have h1 : 1 - δ ≠ 0 := by linarith
    field_simp at h ⊢
    linarith
  refine ⟨?_, fun δ ha hb hc hneg => ?_⟩
  · refine squeeze_zero_norm' (a := fun δ => (1 - δ) / δ * B) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT (max_lt hδ₀ (by norm_num : (0 : ℝ) < 1))] with δ hδ
      have ha : δ₀ < δ := lt_of_le_of_lt (le_max_left _ _) hδ.1
      have hc : 0 < δ := lt_of_le_of_lt (le_max_right _ _) hδ.1
      rw [hsol δ ha hδ.2 hc, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg (div_nonneg (by linarith [hδ.2]) hc.le)]
      exact mul_le_mul_of_nonneg_left (hB δ ha hδ.2) (div_nonneg (by linarith [hδ.2]) hc.le)
    · have hc : ContinuousAt (fun δ : ℝ => (1 - δ) / δ * B) 1 :=
        ((continuousAt_const.sub continuousAt_id).div continuousAt_id (by norm_num)).mul
          continuousAt_const
      have := hc.tendsto
      simp only [sub_self, zero_div, zero_mul] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
  · rw [hsol δ ha hb hc]
    have : 0 < (1 - δ) / δ := div_pos (by linarith) hc
    nlinarith

/-- The Markov reaction function of Figure 8.16: `R(Kⱼ) = K*` if `Kⱼ < K*` (enter, or stay, at
`K*`), `R(Kⱼ) = 0` if `Kⱼ ≥ K*` (stay out). -/
noncomputable def mtReaction (Kst Kj : ℝ) : ℝ := if Kj < Kst then Kst else 0

/-- **Figure 8.16** (Tirole, §8.6.1.1, p. 341). For `K* ≥ 0` the reaction function `mtReaction`
equals `K*` below `K*` and `0` from `K*` on, so it is nonincreasing: against `K*` a firm stays
out, against `0` it picks `K*` (the dashed level `Kᵐ` is the monopoly capacity). -/
theorem figure_8_16 {Kst : ℝ} (hK : 0 ≤ Kst) :
    (∀ Kj, Kj < Kst → mtReaction Kst Kj = Kst) ∧ (∀ Kj, Kst ≤ Kj → mtReaction Kst Kj = 0) ∧
    Antitone (mtReaction Kst) ∧ (0 < Kst → mtReaction Kst 0 = Kst) ∧
    mtReaction Kst Kst = 0 := by
  have h1 : ∀ Kj, Kj < Kst → mtReaction Kst Kj = Kst := fun Kj h => by
    simp only [mtReaction, h, ↓reduceIte]
  have h2 : ∀ Kj, Kst ≤ Kj → mtReaction Kst Kj = 0 := fun Kj h => by
    simp only [mtReaction, not_lt.mpr h, ↓reduceIte]
  refine ⟨h1, h2, fun x y hxy => ?_, fun h => h1 0 h, h2 Kst le_rfl⟩
  rcases lt_or_ge y Kst with hy | hy
  · rw [h1 y hy, h1 x (lt_of_le_of_lt hxy hy)]
  · rw [h2 y hy]
    rcases lt_or_ge x Kst with hx | hx
    · rw [h1 x hx]; exact hK
    · rw [h2 x hx]

/-- The entry-deterring capacity in the linear instance `P(Q) = 1 − Q`, `c = c₀ = 0`:
`K*(δ) = (1 + √(1 − 4(2 − δ)f))/(2(2 − δ))`. -/
noncomputable def mtKst (f δ : ℝ) : ℝ := (1 + Real.sqrt (1 - 4 * (2 - δ) * f)) / (2 * (2 - δ))

/-- **Claim** (Tirole, §8.6.1.1, p. 341), linear instance `P(Q) = 1 − Q`, `c = c₀ = 0`, so
`Π̃(Kᵢ, Kⱼ) = Kᵢ(1 − Kᵢ − Kⱼ)`, `Π̃ᵐ = 1/4` at `Kᵐ = 1/2`, and `1/8 < f < 1/4` (so
`f < Π̃ᵐ < 2f`). For `δ ∈ [2 − 1/(4f), 1)` (a nonempty interval of positive `δ`) `K*(δ)` solves
(8.6); as `δ → 1⁻`, `K*(δ) → (1 + √(1 − 4f))/2 > Kᵐ` and the monopolist's profit
`Π̃(K*, 0) − f → 0`; and `K*(δ) > Kᵐ` for `δ` near 1. -/
theorem claim_8_6_f_instance {f : ℝ} (hf1 : 1 / 8 < f) (hf2 : f < 1 / 4) :
    (∀ K : ℝ, K * ((1 - K) - 0 - 0) ≤ 1 / 4) ∧ (1 / 2 : ℝ) * ((1 - 1 / 2) - 0 - 0) = 1 / 4 ∧
    0 < 2 - 1 / (4 * f) ∧ 2 - 1 / (4 * f) < 1 ∧
    (∀ δ, 2 - 1 / (4 * f) ≤ δ → δ < 1 →
      (mtProfit (fun Q => 1 - Q) 0 0 (mtKst f δ) (mtKst f δ) - f) +
        δ / (1 - δ) * (mtProfit (fun Q => 1 - Q) 0 0 (mtKst f δ) 0 - f) = 0) ∧
    Tendsto (mtKst f) (𝓝[<] 1) (𝓝 ((1 + Real.sqrt (1 - 4 * f)) / 2)) ∧
    1 / 2 < (1 + Real.sqrt (1 - 4 * f)) / 2 ∧
    Tendsto (fun δ => mtProfit (fun Q => 1 - Q) 0 0 (mtKst f δ) 0 - f) (𝓝[<] 1) (𝓝 0) ∧
    ∀ᶠ δ in 𝓝[<] 1, 1 / 2 < mtKst f δ := by
  have hf0 : 0 < f := by linarith
  have hcont : ContinuousAt (mtKst f) 1 := by
    unfold mtKst
    refine ContinuousAt.div ?_ (by fun_prop) (by norm_num)
    exact continuousAt_const.add (Real.continuous_sqrt.continuousAt.comp (by fun_prop))
  have hlim : Tendsto (mtKst f) (𝓝[<] 1) (𝓝 ((1 + Real.sqrt (1 - 4 * f)) / 2)) := by
    have := hcont.tendsto
    rw [show mtKst f 1 = (1 + Real.sqrt (1 - 4 * f)) / 2 by
      rw [mtKst]; norm_num] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  have hsq : 0 < Real.sqrt (1 - 4 * f) := Real.sqrt_pos.mpr (by linarith)
  have hgt : 1 / 2 < (1 + Real.sqrt (1 - 4 * f)) / 2 := by linarith
  refine ⟨fun K => by nlinarith [sq_nonneg (2 * K - 1)], by norm_num, ?_, ?_, ?_, hlim, hgt,
    ?_, hlim.eventually (lt_mem_nhds hgt)⟩
  · rw [sub_pos, div_lt_iff₀ (by linarith)]
    linarith
  · have : 1 < 1 / (4 * f) := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    linarith
  · intro δ hδ hδ1
    have h2δ : 0 < 2 - δ := by linarith
    have hD : 0 ≤ 1 - 4 * (2 - δ) * f := by
      have : 2 - 1 / (4 * f) ≤ δ := hδ
      have h4 : (2 - δ) * (4 * f) ≤ 1 := by
        have := (sub_le_comm.mp this)
        rw [le_div_iff₀ (by linarith)] at this
        linarith
      linarith
    have hs := Real.mul_self_sqrt hD
    set s := Real.sqrt (1 - 4 * (2 - δ) * f)
    have hK : (2 - δ) * mtKst f δ ^ 2 - mtKst f δ + f = 0 := by
      have hk : mtKst f δ = (1 + s) / (2 * (2 - δ)) := rfl
      rw [hk]
      field_simp
      linear_combination hs
    have h1 : 1 - δ ≠ 0 := by linarith
    rw [mtProfit, mtProfit]
    field_simp
    linear_combination (-1) * hK
  · have hc2 : ContinuousAt (fun δ => mtProfit (fun Q => 1 - Q) 0 0 (mtKst f δ) 0 - f) 1 := by
      unfold mtProfit
      fun_prop
    have := hc2.tendsto
    have hv : mtProfit (fun Q => 1 - Q) 0 0 (mtKst f 1) 0 - f = 0 := by
      have hs := Real.mul_self_sqrt (show (0 : ℝ) ≤ 1 - 4 * f by linarith)
      rw [mtProfit, show mtKst f 1 = (1 + Real.sqrt (1 - 4 * f)) / 2 by rw [mtKst]; norm_num]
      linear_combination (-1 / 4) * hs
    rw [hv] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this

/-! ## No fixed cost: the dynamics of Cournot competition (Maskin–Tirole), pp. 341–343 -/

/-- **Markov perfect equilibrium conditions** (Tirole, §8.6.1.1, p. 342, (8.7)–(8.9) and "similarly
for firm 2"). Firm `i`'s per-period profit is `Pᵢ(own capacity, rival capacity)`; `Vᵢ(Kⱼ)` is its
value when it reacts to the rival's locked capacity `Kⱼ`, `Wᵢ(Kᵢ)` its value when locked into
`Kᵢ` while the rival reacts. The reaction `Rᵢ(Kⱼ)` attains `Vᵢ(Kⱼ) = max_K{Pᵢ(K, Kⱼ) + δWᵢ(K)}`
and `Wᵢ(Kᵢ) = Pᵢ(Kᵢ, Rⱼ(Kᵢ)) + δVᵢ(Rⱼ(Kᵢ))`. -/
def IsCapMPE (P₁ P₂ : ℝ → ℝ → ℝ) (δ : ℝ) (R₁ R₂ V₁ W₁ V₂ W₂ : ℝ → ℝ) : Prop :=
  (∀ K₂, V₁ K₂ = P₁ (R₁ K₂) K₂ + δ * W₁ (R₁ K₂)) ∧ (∀ K₂ K, P₁ K K₂ + δ * W₁ K ≤ V₁ K₂) ∧
  (∀ K₁, W₁ K₁ = P₁ K₁ (R₂ K₁) + δ * V₁ (R₂ K₁)) ∧
  (∀ K₁, V₂ K₁ = P₂ (R₂ K₁) K₁ + δ * W₂ (R₂ K₁)) ∧ (∀ K₁ K, P₂ K K₁ + δ * W₂ K ≤ V₂ K₁) ∧
  (∀ K₂, W₂ K₂ = P₂ K₂ (R₁ K₂) + δ * V₂ (R₁ K₂))

/-- **Equation (8.7)** (Tirole, §8.6.1.1, p. 342). `V¹(K₂) = max_K{Π¹(K, K₂) + δW¹(K)}`. -/
theorem eq_8_7 {P₁ P₂ : ℝ → ℝ → ℝ} {δ : ℝ} {R₁ R₂ V₁ W₁ V₂ W₂ : ℝ → ℝ}
    (h : IsCapMPE P₁ P₂ δ R₁ R₂ V₁ W₁ V₂ W₂) (K₂ : ℝ) :
    IsGreatest (Set.range fun K => P₁ K K₂ + δ * W₁ K) (V₁ K₂) :=
  ⟨⟨R₁ K₂, (h.1 K₂).symm⟩, by rintro _ ⟨K, rfl⟩; exact h.2.1 K₂ K⟩

/-- **Equation (8.8)** (Tirole, §8.6.1.1, p. 342). `R₁(K₂)` maximises `Π¹(K, K₂) + δW¹(K)`. -/
theorem eq_8_8 {P₁ P₂ : ℝ → ℝ → ℝ} {δ : ℝ} {R₁ R₂ V₁ W₁ V₂ W₂ : ℝ → ℝ}
    (h : IsCapMPE P₁ P₂ δ R₁ R₂ V₁ W₁ V₂ W₂) (K₂ K : ℝ) :
    P₁ K K₂ + δ * W₁ K ≤ P₁ (R₁ K₂) K₂ + δ * W₁ (R₁ K₂) :=
  (h.1 K₂) ▸ h.2.1 K₂ K

/-- **Equation (8.9)** (Tirole, §8.6.1.1, p. 342), with firm 2's versions of (8.7)–(8.9):
`W¹(K₁) = Π¹(K₁, R₂(K₁)) + δV¹(R₂(K₁))`. -/
theorem eq_8_9 {P₁ P₂ : ℝ → ℝ → ℝ} {δ : ℝ} {R₁ R₂ V₁ W₁ V₂ W₂ : ℝ → ℝ}
    (h : IsCapMPE P₁ P₂ δ R₁ R₂ V₁ W₁ V₂ W₂) :
    (∀ K₁, W₁ K₁ = P₁ K₁ (R₂ K₁) + δ * V₁ (R₂ K₁)) ∧
    (∀ K₁, IsGreatest (Set.range fun K => P₂ K K₁ + δ * W₂ K) (V₂ K₁)) ∧
    (∀ K₁ K, P₂ K K₁ + δ * W₂ K ≤ P₂ (R₂ K₁) K₁ + δ * W₂ (R₂ K₁)) ∧
    ∀ K₂, W₂ K₂ = P₂ K₂ (R₁ K₂) + δ * V₂ (R₁ K₂) :=
  ⟨h.2.2.1, fun K₁ => ⟨⟨R₂ K₁, (h.2.2.2.1 K₁).symm⟩, by
    rintro _ ⟨K, rfl⟩; exact h.2.2.2.2.1 K₁ K⟩,
    fun K₁ K => (h.2.2.2.1 K₁) ▸ h.2.2.2.2.1 K₁ K, h.2.2.2.2.2⟩

/-- **Equations (8.10) and (8.11)** (Tirole, §8.6.1.1, p. 342). `R₁(K₂)` is a better response to
`K₂` than `R₁(K̃₂)`, and `R₁(K̃₂)` a better response to `K̃₂` than `R₁(K₂)`. -/
theorem eq_8_10 {P₁ P₂ : ℝ → ℝ → ℝ} {δ : ℝ} {R₁ R₂ V₁ W₁ V₂ W₂ : ℝ → ℝ}
    (h : IsCapMPE P₁ P₂ δ R₁ R₂ V₁ W₁ V₂ W₂) (K₂ K₂' : ℝ) :
    P₁ (R₁ K₂') K₂ + δ * W₁ (R₁ K₂') ≤ P₁ (R₁ K₂) K₂ + δ * W₁ (R₁ K₂) :=
  eq_8_8 h K₂ (R₁ K₂')

/-- **Equation (8.11)** (Tirole, §8.6.1.1, p. 342). -/
theorem eq_8_11 {P₁ P₂ : ℝ → ℝ → ℝ} {δ : ℝ} {R₁ R₂ V₁ W₁ V₂ W₂ : ℝ → ℝ}
    (h : IsCapMPE P₁ P₂ δ R₁ R₂ V₁ W₁ V₂ W₂) (K₂ K₂' : ℝ) :
    P₁ (R₁ K₂) K₂' + δ * W₁ (R₁ K₂) ≤ P₁ (R₁ K₂') K₂' + δ * W₁ (R₁ K₂') :=
  eq_8_8 h K₂' (R₁ K₂)

/-- **Equation (8.12)** (Tirole, §8.6.1.1, p. 342). Adding (8.10) and (8.11), the `W¹` terms
cancel: `Π¹(R₁(K₂), K₂) − Π¹(R₁(K̃₂), K₂) + Π¹(R₁(K̃₂), K̃₂) − Π¹(R₁(K₂), K̃₂) ≥ 0`. -/
theorem eq_8_12 {P₁ P₂ : ℝ → ℝ → ℝ} {δ : ℝ} {R₁ R₂ V₁ W₁ V₂ W₂ : ℝ → ℝ}
    (h : IsCapMPE P₁ P₂ δ R₁ R₂ V₁ W₁ V₂ W₂) (K₂ K₂' : ℝ) :
    0 ≤ P₁ (R₁ K₂) K₂ - P₁ (R₁ K₂') K₂ + P₁ (R₁ K₂') K₂' - P₁ (R₁ K₂) K₂' := by
  have h1 := eq_8_10 h K₂ K₂'
  have h2 := eq_8_11 h K₂ K₂'
  linarith

/-- **Equation (8.13)** (Tirole, §8.6.1.1, p. 342), the double-integral identity. If `P` has
partial derivative `P₂` in its second argument, `P₂` has partial derivative `P₁₂` in its first,
and `P₁₂` is jointly continuous, then the cross-difference of (8.12) is
`∫_{b'}^{b} ∫_{a'}^{a} P₁₂(x, y) dx dy`. -/
theorem eq_8_13_identity {P P₂ P₁₂ : ℝ → ℝ → ℝ}
    (hP₂ : ∀ x y, HasDerivAt (fun y => P x y) (P₂ x y) y)
    (hP₁₂ : ∀ x y, HasDerivAt (fun x => P₂ x y) (P₁₂ x y) x)
    (hc : Continuous (Function.uncurry P₁₂)) (a a' b b' : ℝ) :
    P a b - P a' b + P a' b' - P a b' = ∫ y in b'..b, ∫ x in a'..a, P₁₂ x y := by
  have hin : ∀ y, ∫ x in a'..a, P₁₂ x y = P₂ a y - P₂ a' y := by
    intro y
    have hcy : Continuous fun x => P₁₂ x y := hc.comp (continuous_id.prodMk continuous_const)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hP₁₂ x y)
      (hcy.intervalIntegrable _ _)
  have hcont : Continuous fun y => ∫ x in a'..a, P₁₂ x y :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y x => P₁₂ x y) (hc.comp continuous_swap) a' a
  have hd : ∀ y ∈ Set.uIcc b' b, HasDerivAt (fun y => P a y - P a' y)
      (∫ x in a'..a, P₁₂ x y) y := by
    intro y _
    rw [hin y]
    exact (hP₂ a y).sub (hP₂ a' y)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  ring

/-- **Equation (8.13)** (Tirole, §8.6.1.1, p. 342). In a Markov perfect equilibrium, under the
hypotheses of `eq_8_13_identity`,
`∫_{K̃₂}^{K₂} ∫_{R₁(K̃₂)}^{R₁(K₂)} Π¹₁₂(x, y) dx dy ≥ 0`. -/
theorem eq_8_13 {P₁ P₂' : ℝ → ℝ → ℝ} {δ : ℝ} {R₁ R₂ V₁ W₁ V₂ W₂ : ℝ → ℝ}
    (h : IsCapMPE P₁ P₂' δ R₁ R₂ V₁ W₁ V₂ W₂) {P₂ P₁₂ : ℝ → ℝ → ℝ}
    (hP₂ : ∀ x y, HasDerivAt (fun y => P₁ x y) (P₂ x y) y)
    (hP₁₂ : ∀ x y, HasDerivAt (fun x => P₂ x y) (P₁₂ x y) x)
    (hc : Continuous (Function.uncurry P₁₂)) (K₂ K₂' : ℝ) :
    0 ≤ ∫ y in K₂'..K₂, ∫ x in R₁ K₂'..R₁ K₂, P₁₂ x y := by
  rw [← eq_8_13_identity hP₂ hP₁₂ hc]
  exact eq_8_12 h K₂ K₂'

/-- **Claim** (Tirole, §8.6.1.1, p. 342), cross-difference form. If `Π¹` has strictly decreasing
differences (`Π¹(x', y') − Π¹(x, y') < Π¹(x', y) − Π¹(x, y)` for `x < x'`, `y < y'`), every
Markov perfect equilibrium reaction `R₁` is nonincreasing: `K̃₂ < K₂ → R₁(K₂) ≤ R₁(K̃₂)`. -/
theorem claim_8_6_g_crossDiff {P₁ P₂ : ℝ → ℝ → ℝ} {δ : ℝ} {R₁ R₂ V₁ W₁ V₂ W₂ : ℝ → ℝ}
    (h : IsCapMPE P₁ P₂ δ R₁ R₂ V₁ W₁ V₂ W₂)
    (hsub : ∀ x x' y y', x < x' → y < y' → P₁ x' y' - P₁ x y' < P₁ x' y - P₁ x y) :
    Antitone R₁ := by
  intro K₂' K₂ hle
  rcases hle.lt_or_eq with hlt | heq
  · by_contra hc
    push Not at hc
    have h12 := eq_8_12 h K₂ K₂'
    have := hsub (R₁ K₂') (R₁ K₂) K₂' K₂ hc hlt
    linarith
  · rw [heq]

/-- **Claim** (Tirole, §8.6.1.1, p. 342). With `Π¹` as in `eq_8_13_identity` and `Π¹₁₂ < 0`,
the double integral (8.13) over a rectangle with `K₂ > K̃₂` and `R₁(K₂) > R₁(K̃₂)` would be
negative; hence Markov reaction curves are downward sloping: `R₁` is nonincreasing. -/
theorem claim_8_6_g {P₁ P₂' : ℝ → ℝ → ℝ} {δ : ℝ} {R₁ R₂ V₁ W₁ V₂ W₂ : ℝ → ℝ}
    (h : IsCapMPE P₁ P₂' δ R₁ R₂ V₁ W₁ V₂ W₂) {P₂ P₁₂ : ℝ → ℝ → ℝ}
    (hP₂ : ∀ x y, HasDerivAt (fun y => P₁ x y) (P₂ x y) y)
    (hP₁₂ : ∀ x y, HasDerivAt (fun x => P₂ x y) (P₁₂ x y) x)
    (hc : Continuous (Function.uncurry P₁₂)) (hneg : ∀ x y, P₁₂ x y < 0) :
    Antitone R₁ := by
  intro K₂' K₂ hle
  rcases hle.lt_or_eq with hlt | heq
  · by_contra hcon
    push Not at hcon
    have h13 := eq_8_13 h hP₂ hP₁₂ hc K₂ K₂'
    have hin : ∀ y, 0 < -∫ x in R₁ K₂'..R₁ K₂, P₁₂ x y := by
      intro y
      rw [← intervalIntegral.integral_neg]
      have hcy : Continuous fun x => -P₁₂ x y :=
        (hc.comp (continuous_id.prodMk continuous_const)).neg
      exact intervalIntegral.intervalIntegral_pos_of_pos_on (hcy.intervalIntegrable _ _)
        (fun x _ => neg_pos.mpr (hneg x y)) hcon
    have hcont : Continuous fun y => -∫ x in R₁ K₂'..R₁ K₂, P₁₂ x y :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun y x => P₁₂ x y) (hc.comp continuous_swap) _ _).neg
    have hout := intervalIntegral.intervalIntegral_pos_of_pos_on
      (hcont.intervalIntegrable K₂' K₂) (fun y _ => hin y) hlt
    rw [intervalIntegral.integral_neg] at hout
    linarith
  · rw [heq]

/-- The rival's locked capacity when firm 1 makes its `n`-th move (periods `0, 2, 4, …`), if firm 1
plays the capacity sequence `x` and firm 2 the Markov reaction `R₂`: `K₂` initially, then
`R₂(x(n − 1))`. -/
def capRival (R₂ : ℝ → ℝ) (K₂ : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => K₂
  | n + 1 => R₂ (x n)

/-- Firm 1's two-period payoff from its `n`-th move, `Π¹(xₙ, yₙ) + δΠ¹(xₙ, R₂(xₙ))`. -/
def capStage (P₁ : ℝ → ℝ → ℝ) (δ : ℝ) (R₂ : ℝ → ℝ) (K₂ : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  P₁ (x n) (capRival R₂ K₂ x n) + δ * P₁ (x n) (R₂ (x n))

/-- Unimprovability (Tirole, §8.6.1.1, p. 342): in a Markov perfect equilibrium, for every
capacity sequence `x` of firm 1 against `R₂`, `V¹(K₂) ≥ Σ_{n<N} δ^{2n}(stage n) + δ^{2N}V¹(y_N)`,
with equality along `xₙ = R₁(yₙ)`. -/
theorem capMPE_telescope {P₁ P₂ : ℝ → ℝ → ℝ} {δ : ℝ} {R₁ R₂ V₁ W₁ V₂ W₂ : ℝ → ℝ}
    (h : IsCapMPE P₁ P₂ δ R₁ R₂ V₁ W₁ V₂ W₂) (hδ : 0 ≤ δ) (K₂ : ℝ) (x : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, δ ^ (2 * n) * capStage P₁ δ R₂ K₂ x n) +
        δ ^ (2 * N) * V₁ (capRival R₂ K₂ x N) ≤ V₁ K₂ ∧
      ((∀ n, x n = R₁ (capRival R₂ K₂ x n)) →
        (∑ n ∈ Finset.range N, δ ^ (2 * n) * capStage P₁ δ R₂ K₂ x n) +
          δ ^ (2 * N) * V₁ (capRival R₂ K₂ x N) = V₁ K₂) := by
  have step : ∀ n, capStage P₁ δ R₂ K₂ x n + δ ^ 2 * V₁ (capRival R₂ K₂ x (n + 1)) ≤
      V₁ (capRival R₂ K₂ x n) ∧ (x n = R₁ (capRival R₂ K₂ x n) →
      capStage P₁ δ R₂ K₂ x n + δ ^ 2 * V₁ (capRival R₂ K₂ x (n + 1)) =
        V₁ (capRival R₂ K₂ x n)) := by
    intro n
    have hW := h.2.2.1 (x n)
    have e : capStage P₁ δ R₂ K₂ x n + δ ^ 2 * V₁ (capRival R₂ K₂ x (n + 1)) =
        P₁ (x n) (capRival R₂ K₂ x n) + δ * W₁ (x n) := by
      rw [capStage, hW, capRival]
      ring
    refine ⟨e ▸ h.2.1 _ _, fun hx => ?_⟩
    rw [e, hx, h.1]
  induction N with
  | zero => simp [capRival]
  | succ N ih =>
    have hp : 0 ≤ δ ^ (2 * N) := pow_nonneg hδ _
    have e2 : δ ^ (2 * (N + 1)) = δ ^ (2 * N) * δ ^ 2 := by ring
    rw [Finset.sum_range_succ, e2]
    refine ⟨?_, fun hx => ?_⟩
    · have := mul_le_mul_of_nonneg_left (step N).1 hp
      nlinarith [ih.1]
    · have := congrArg (fun z => δ ^ (2 * N) * z) ((step N).2 (hx N))
      linarith [ih.2 hx]

/-- Unimprovability implies optimality (Tirole, §8.6.1.1, p. 342). In a Markov perfect equilibrium
with `0 ≤ δ < 1` and `|V¹| ≤ B`, no capacity sequence of firm 1 against `R₂` whose discounted
payoff converges (to `S`) does better than `V¹(K₂)`, and following `R₁` attains `V¹(K₂)`. -/
theorem capMPE_optimal {P₁ P₂ : ℝ → ℝ → ℝ} {δ B : ℝ} {R₁ R₂ V₁ W₁ V₂ W₂ : ℝ → ℝ}
    (h : IsCapMPE P₁ P₂ δ R₁ R₂ V₁ W₁ V₂ W₂) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hB : ∀ K, |V₁ K| ≤ B) (K₂ : ℝ) (x : ℕ → ℝ) :
    (∀ S, Tendsto (fun N => ∑ n ∈ Finset.range N, δ ^ (2 * n) * capStage P₁ δ R₂ K₂ x n)
      atTop (𝓝 S) → S ≤ V₁ K₂) ∧
    ((∀ n, x n = R₁ (capRival R₂ K₂ x n)) →
      Tendsto (fun N => ∑ n ∈ Finset.range N, δ ^ (2 * n) * capStage P₁ δ R₂ K₂ x n)
        atTop (𝓝 (V₁ K₂))) := by
  have hpow : Tendsto (fun N : ℕ => δ ^ (2 * N)) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hδ 2)
      (pow_lt_one₀ hδ hδ1 (by norm_num))
    simpa [pow_mul] using this
  have hrem : Tendsto (fun N : ℕ => δ ^ (2 * N) * V₁ (capRival R₂ K₂ x N)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N => δ ^ (2 * N) * B) (fun N => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hδ _)]
      exact mul_le_mul_of_nonneg_left (hB _) (pow_nonneg hδ _)
    · simpa using hpow.mul_const B
  refine ⟨fun S hS => ?_, fun hx => ?_⟩
  · have hS' := hS.add hrem
    rw [add_zero] at hS'
    exact le_of_tendsto' hS' fun N => (capMPE_telescope h hδ K₂ x N).1
  · have := (tendsto_const_nhds (x := V₁ K₂)).sub hrem
    rw [sub_zero] at this
    refine this.congr fun N => ?_
    have := (capMPE_telescope h hδ K₂ x N).2 hx
    linarith

/-- An instance of the hypotheses of `capMPE_optimal`: zero profits and value functions. -/
theorem capMPE_zero_instance :
    IsCapMPE (fun _ _ => 0) (fun _ _ => 0) (1 / 2) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) ∧ ∀ K : ℝ, |(fun _ : ℝ => (0 : ℝ)) K| ≤ 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> (intros; norm_num)

/-! ### The quadratic example -/

/-- Quadratic profit `Πⁱ = Kᵢ(d − Kᵢ − Kⱼ)` (Tirole, §8.6.1.1, p. 342). -/
def cqProfit (d Ki Kj : ℝ) : ℝ := Ki * (d - Ki - Kj)

/-- The equation `δ²b⁴ + 2δb² − 2(1 + δ)b + 1 = 0`, equivalently `(1 + δb²)² = 2b(1 + δ)`, for
the slope `−b` of the linear Markov reaction function. -/
def cqQuartic (δ b : ℝ) : ℝ := δ ^ 2 * b ^ 4 + 2 * δ * b ^ 2 - 2 * (1 + δ) * b + 1

/-- The intercept `a = bd(1 + δ)/(1 + δb − δ²b²(1 − b))`. -/
noncomputable def cqA (d δ b : ℝ) : ℝ := b * d * (1 + δ) / (1 + δ * b - δ ^ 2 * b ^ 2 * (1 - b))

/-- Linear coefficient of `W`. -/
def cqW1 (d δ a b : ℝ) : ℝ := d - a + δ * a * b * (1 - b)

/-- Quadratic coefficient of `W`. -/
noncomputable def cqW2 (δ b : ℝ) : ℝ := -(1 - b) + δ * b ^ 3 / 2

/-- `β = 1 − δ·cqW2`, the curvature of `K ↦ Π¹(K, K₂) + δW(K)`. -/
noncomputable def cqBeta (δ b : ℝ) : ℝ := 1 - δ * cqW2 δ b

/-- Constant term of `W`. -/
noncomputable def cqW0 (δ a b : ℝ) : ℝ := δ * a ^ 2 * (cqBeta δ b - 1 + b / 2) / (1 - δ ^ 2)

/-- Constant term of `V`. -/
noncomputable def cqV0 (δ a b : ℝ) : ℝ := cqBeta δ b * a ^ 2 + δ * cqW0 δ a b

/-- `V(K) = V₀ − aK + (b/2)K²`. -/
noncomputable def cqV (δ a b K : ℝ) : ℝ := cqV0 δ a b - a * K + b / 2 * K ^ 2

/-- `W(K) = W₀ + w₁K + w₂K²`. -/
noncomputable def cqW (d δ a b K : ℝ) : ℝ := cqW0 δ a b + cqW1 d δ a b * K + cqW2 δ b * K ^ 2

/-- The linear Markov reaction function `R(K) = a − bK` together with the quadratic value
functions satisfies (8.7)–(8.9) for both firms, whenever `b > 0` solves the quartic, `a` solves
`a(1 + δb − δ²b²(1 − b)) = bd(1 + δ)` and `0 ≤ δ < 1`. -/
theorem cq_isCapMPE {d δ a b : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hb : 0 < b)
    (hq : cqQuartic δ b = 0) (ha : a * (1 + δ * b - δ ^ 2 * b ^ 2 * (1 - b)) = b * d * (1 + δ)) :
    IsCapMPE (cqProfit d) (cqProfit d) δ (fun K => a - b * K) (fun K => a - b * K)
      (cqV δ a b) (cqW d δ a b) (cqV δ a b) (cqW d δ a b) := by
  have hβ : 2 * b * cqBeta δ b = 1 := by
    rw [cqBeta, cqW2]; rw [cqQuartic] at hq; linear_combination -hq
  have hab : b * (d + δ * cqW1 d δ a b) = a := by
    rw [cqW1]; linear_combination (-1) * ha
  have ha' : d + δ * cqW1 d δ a b = 2 * cqBeta δ b * a := by
    linear_combination (-(d + δ * cqW1 d δ a b)) * hβ + 2 * cqBeta δ b * hab
  have hβpos : 0 < cqBeta δ b := by nlinarith
  have hd2 : 1 - δ ^ 2 ≠ 0 := by nlinarith
  have hw0 : cqW0 δ a b = δ * (cqV0 δ a b - a ^ 2 + b * a ^ 2 / 2) := by
    rw [cqV0, cqW0]
    field_simp
    ring
  have hV : ∀ K₂, cqV δ a b K₂ = cqProfit d (a - b * K₂) K₂ + δ * cqW d δ a b (a - b * K₂) := by
    intro K₂
    simp only [cqV, cqProfit, cqW, cqV0]
    have e2 : δ * cqW2 δ b = 1 - cqBeta δ b := by rw [cqBeta]; ring
    linear_combination (b * K₂ ^ 2 / 2) * hβ - (a - b * K₂) * ha' - (a - b * K₂) ^ 2 * e2
  have hmax : ∀ K₂ K, cqProfit d K K₂ + δ * cqW d δ a b K ≤ cqV δ a b K₂ := by
    intro K₂ K
    have e2 : δ * cqW2 δ b = 1 - cqBeta δ b := by rw [cqBeta]; ring
    have key : cqV δ a b K₂ - (cqProfit d K K₂ + δ * cqW d δ a b K) =
        cqBeta δ b * (K - a + b * K₂) ^ 2 := by
      simp only [cqV, cqProfit, cqW, cqV0]
      linear_combination (-(b / 2) * K₂ ^ 2 - K * K₂ + a * K₂) * hβ - K * ha' - K ^ 2 * e2
    nlinarith [sq_nonneg (K - a + b * K₂)]
  have hW : ∀ K₁, cqW d δ a b K₁ = cqProfit d K₁ (a - b * K₁) + δ * cqV δ a b (a - b * K₁) := by
    intro K₁
    simp only [cqV, cqProfit, cqW, cqW1, cqW2]
    linear_combination hw0
  exact ⟨hV, hmax, hW, hV, hmax, hW⟩

/-- The quartic is strictly decreasing on `[0, 1/2]` for `0 ≤ δ < 1`. -/
theorem cqQuartic_strictAnti {δ b₁ b₂ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (h0 : 0 ≤ b₁)
    (h12 : b₁ < b₂) (h2 : b₂ ≤ 1 / 2) : cqQuartic δ b₂ < cqQuartic δ b₁ := by
  have hfac : cqQuartic δ b₁ - cqQuartic δ b₂ = (b₂ - b₁) * (2 * (1 + δ) -
      δ ^ 2 * ((b₁ + b₂) * (b₁ ^ 2 + b₂ ^ 2)) - 2 * δ * (b₁ + b₂)) := by
    unfold cqQuartic; ring
  have hs : b₁ + b₂ ≤ 1 := by linarith
  have hsq : b₁ ^ 2 + b₂ ^ 2 ≤ 1 / 2 := by nlinarith
  have hprod : (b₁ + b₂) * (b₁ ^ 2 + b₂ ^ 2) ≤ 1 / 2 := by
    have := mul_le_mul hs hsq (by positivity) zero_le_one
    linarith
  have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
  have h3 : δ ^ 2 * ((b₁ + b₂) * (b₁ ^ 2 + b₂ ^ 2)) ≤ 1 / 2 := by
    have := mul_le_mul hδ2 hprod (by positivity [h0.trans h12.le]) zero_le_one
    linarith
  have h4 : 2 * δ * (b₁ + b₂) ≤ 2 * δ := by nlinarith
  have : 0 < (b₂ - b₁) * (2 * (1 + δ) - δ ^ 2 * ((b₁ + b₂) * (b₁ ^ 2 + b₂ ^ 2)) -
      2 * δ * (b₁ + b₂)) := mul_pos (by linarith) (by linarith)
  linarith

/-- The slope equation has a unique root `b ∈ (0, 1/2]` for `0 ≤ δ < 1`. -/
theorem cq_root {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ∃! b : ℝ, 0 < b ∧ b ≤ 1 / 2 ∧ cqQuartic δ b = 0 := by
  have hc : ContinuousOn (cqQuartic δ) (Set.Icc 0 (1 / 2)) := by
    unfold cqQuartic; fun_prop
  have h0 : cqQuartic δ 0 = 1 := by unfold cqQuartic; ring
  have hh : cqQuartic δ (1 / 2) ≤ 0 := by unfold cqQuartic; nlinarith
  obtain ⟨b, ⟨hb0, hb1⟩, hb⟩ := intermediate_value_Icc' (by norm_num) hc
    (show (0 : ℝ) ∈ Set.Icc (cqQuartic δ (1 / 2)) (cqQuartic δ 0) by
      rw [h0]; exact ⟨hh, by norm_num⟩)
  have hbpos : 0 < b := by
    rcases hb0.lt_or_eq with h | h
    · exact h
    · rw [← h, h0] at hb; norm_num at hb
  refine ⟨b, ⟨hbpos, hb1, hb⟩, fun b' ⟨hb'0, hb'1, hb'⟩ => ?_⟩
  rcases lt_trichotomy b' b with h | h | h
  · have := cqQuartic_strictAnti hδ0 hδ1 hb'0.le h hb1; linarith
  · exact h
  · have := cqQuartic_strictAnti hδ0 hδ1 hbpos.le h hb'1; linarith

/-- The denominator `1 + δb − δ²b²(1 − b)` is positive for `0 ≤ δ < 1`, `0 < b ≤ 1/2`. -/
theorem cq_den_pos {δ b : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hb : 0 < b) (hb1 : b ≤ 1 / 2) :
    0 < 1 + δ * b - δ ^ 2 * b ^ 2 * (1 - b) := by
  have h1 : δ ^ 2 * b ^ 2 * (1 - b) ≤ 1 / 4 := by
    have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
    have hb2 : b ^ 2 * (1 - b) ≤ 1 / 4 := by nlinarith
    have := mul_le_mul hδ2 hb2 (by nlinarith) zero_le_one
    linarith
  nlinarith

/-- **Claim** (Tirole, §8.6.1.1, p. 342), the linear solution for `Πⁱ = Kᵢ(d − Kᵢ − Kⱼ)`. For
`0 ≤ δ < 1` let `b` be the unique root in `(0, 1/2]` of `δ²b⁴ + 2δb² − 2(1 + δ)b + 1 = 0` and
`a = bd(1 + δ)/(1 + δb − δ²b²(1 − b))`: then `R₁ = R₂ = R`, `R(K) = a − bK`, with the quadratic
value functions `cqV`, `cqW`, is a Markov perfect equilibrium ((8.7)–(8.9)). The slope `−b` lies in
`[−1/2, 0)` and, for `d > 0`, the intercept `a` in `(0, d]` (footnote 79's class). -/
theorem claim_8_6_h {d δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ∃ b : ℝ, (0 < b ∧ b ≤ 1 / 2 ∧ cqQuartic δ b = 0) ∧
      IsCapMPE (cqProfit d) (cqProfit d) δ (fun K => cqA d δ b - b * K)
        (fun K => cqA d δ b - b * K) (cqV δ (cqA d δ b) b) (cqW d δ (cqA d δ b) b)
        (cqV δ (cqA d δ b) b) (cqW d δ (cqA d δ b) b) ∧
      -(1 / 2) ≤ -b ∧ -b < 0 ∧ (0 < d → 0 < cqA d δ b ∧ cqA d δ b ≤ d) := by
  obtain ⟨b, ⟨hb0, hb1, hq⟩, -⟩ := cq_root hδ0 hδ1
  have hD := cq_den_pos hδ0 hδ1 hb0 hb1
  have ha : cqA d δ b * (1 + δ * b - δ ^ 2 * b ^ 2 * (1 - b)) = b * d * (1 + δ) := by
    rw [cqA, div_mul_cancel₀ _ hD.ne']
  refine ⟨b, ⟨hb0, hb1, hq⟩, cq_isCapMPE hδ0 hδ1 hb0 hq ha, by linarith, by linarith,
    fun hd => ⟨div_pos (by positivity) hD, ?_⟩⟩
  rw [cqA, div_le_iff₀ hD]
  have h1 : δ ^ 2 * b ^ 2 * (1 - b) ≤ 1 / 4 := by
    have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
    have hb2 : b ^ 2 * (1 - b) ≤ 1 / 4 := by nlinarith
    have := mul_le_mul hδ2 hb2 (by nlinarith) zero_le_one
    linarith
  nlinarith

/-- Iterating `K ↦ a − bK`: `Rⁿ(K₀) − a/(1 + b) = (−b)ⁿ(K₀ − a/(1 + b))`. -/
theorem cq_iterate {a b : ℝ} (hb : 1 + b ≠ 0) (K₀ : ℝ) (n : ℕ) :
    (fun K => a - b * K)^[n] K₀ - a / (1 + b) = (-b) ^ n * (K₀ - a / (1 + b)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have e : a - b * (fun K => a - b * K)^[n] K₀ - a / (1 + b) =
        -b * ((fun K => a - b * K)^[n] K₀ - a / (1 + b)) := by
      field_simp
      ring
    rw [e, ih]
    ring

/-- Dynamic stability: for `|b| < 1` the capacities `Rⁿ(K₀)` converge to the steady state
`a/(1 + b)` from any initial capacity. -/
theorem cq_stable {a b : ℝ} (hb : |b| < 1) (K₀ : ℝ) :
    Tendsto (fun n => (fun K => a - b * K)^[n] K₀) atTop (𝓝 (a / (1 + b))) := by
  have hb1 : 1 + b ≠ 0 := by
    intro h
    have : b = -1 := by linarith
    rw [this] at hb
    norm_num at hb
  have hp : Tendsto (fun n : ℕ => (-b) ^ n * (K₀ - a / (1 + b))) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := -b) (by rwa [abs_neg])).mul_const
      (K₀ - a / (1 + b))
    simpa using this
  have := hp.const_add (a / (1 + b))
  rw [add_zero] at this
  refine this.congr fun n => ?_
  have := cq_iterate (a := a) hb1 K₀ n
  linarith

/-- **Claim** (Tirole, §8.6.1.1, p. 343), the myopic case `δ = 0`. The slope equation gives
`b = 1/2`, so `a = d/2` and `R(K) = d/2 − K/2`, the static reaction function: it maximises
`K̃(d − K − K̃)` over `K̃` (Ch 5's `IsBestResp`). The tâtonnement `Kₙ₊₁ = R(Kₙ)` converges from
any initial capacity to the steady state `d/3`, the Cournot allocation `C` (a Nash equilibrium,
Ch 5's `IsNashPair`). -/
theorem claim_8_6_i (d : ℝ) :
    (∀ b, cqQuartic 0 b = 0 ↔ b = 1 / 2) ∧ cqA d 0 (1 / 2) = d / 2 ∧
    (∀ K, ShortRunPriceCompetition.IsBestResp (cqProfit d) K (d / 2 - K / 2)) ∧
    (d / 2) / (1 + 1 / 2) = d / 3 ∧
    ShortRunPriceCompetition.IsNashPair (cqProfit d) (cqProfit d) (d / 3) (d / 3) ∧
    ∀ K₀, Tendsto (fun n => (fun K => d / 2 - 1 / 2 * K)^[n] K₀) atTop (𝓝 (d / 3)) := by
  refine ⟨fun b => ⟨fun h => ?_, fun h => ?_⟩, ?_, fun K K' => ?_, by ring, ⟨fun K' => ?_,
    fun K' => ?_⟩, fun K₀ => ?_⟩
  · unfold cqQuartic at h; linarith
  · rw [h]; unfold cqQuartic; ring
  · rw [cqA]; ring
  · unfold cqProfit; nlinarith [sq_nonneg (K' - (d / 2 - K / 2))]
  · unfold cqProfit; nlinarith [sq_nonneg (K' - d / 3)]
  · unfold cqProfit; nlinarith [sq_nonneg (K' - d / 3)]
  · have := cq_stable (a := d / 2) (b := 1 / 2) (by norm_num [abs_of_pos]) K₀
    rwa [show d / 2 / (1 + 1 / 2) = d / 3 by ring] at this

/-- The steady state of the linear equilibrium is `a/(1 + b) = d/(3 − δb)` (using the slope
equation). -/
theorem cq_steady {d δ b : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hb : 0 < b) (hb1 : b ≤ 1 / 2)
    (hq : cqQuartic δ b = 0) : cqA d δ b / (1 + b) = d / (3 - δ * b) := by
  have hD := cq_den_pos hδ0 hδ1 hb hb1
  have h3 : 0 < 3 - δ * b := by nlinarith
  have key : (1 + b) * (1 + δ * b - δ ^ 2 * b ^ 2 * (1 - b)) = b * (1 + δ) * (3 - δ * b) := by
    unfold cqQuartic at hq; linear_combination hq
  have ha : cqA d δ b * (1 + δ * b - δ ^ 2 * b ^ 2 * (1 - b)) = b * d * (1 + δ) := by
    rw [cqA, div_mul_cancel₀ _ hD.ne']
  rw [div_eq_div_iff (by linarith) h3.ne']
  have : b * (1 + δ) ≠ 0 := by positivity
  apply mul_left_cancel₀ this
  linear_combination (1 + b) * ha - cqA d δ b * key

/-- **Claim** (Tirole, §8.6.1.1, p. 343). For the linear Markov perfect equilibrium of
`claim_8_6_h`: the steady state solves `K = a − bK`, i.e. `K = a/(1 + b) = d/(3 − δb)`; the
process is dynamically stable (capacities converge to it from any initial capacity); and for
`d > 0`, `δ > 0` the steady state strictly exceeds the Cournot level `d/3`. -/
theorem claim_8_6_j {d δ b : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hb : 0 < b) (hb1 : b ≤ 1 / 2)
    (hq : cqQuartic δ b = 0) :
    (∀ K, K = cqA d δ b - b * K ↔ K = cqA d δ b / (1 + b)) ∧
    cqA d δ b / (1 + b) = d / (3 - δ * b) ∧
    (∀ K₀, Tendsto (fun n => (fun K => cqA d δ b - b * K)^[n] K₀) atTop
      (𝓝 (cqA d δ b / (1 + b)))) ∧
    (0 < d → 0 < δ → d / 3 < cqA d δ b / (1 + b)) := by
  refine ⟨fun K => ?_, cq_steady hδ0 hδ1 hb hb1 hq,
    fun K₀ => cq_stable (by rw [abs_of_pos hb]; linarith) K₀, fun hd hδ => ?_⟩
  · rw [eq_div_iff (by linarith)]
    constructor <;> intro h <;> linarith
  · rw [cq_steady hδ0 hδ1 hb hb1 hq]
    have : 0 < δ * b := mul_pos hδ hb
    have h3 : 0 < 3 - δ * b := by nlinarith
    rw [div_lt_div_iff₀ (by norm_num) h3]
    nlinarith

/-- **Claim** (Tirole, §8.6.1.1, p. 343, "it can be shown"). As `δ` increases, the steady-state
symmetric capacity `a/(1 + b)` of the linear Markov perfect equilibrium strictly increases (away
from the Cournot level): for `0 ≤ δ₁ < δ₂ < 1` with roots `b₁, b₂ ∈ (0, 1/2]` of the slope
equation, `a₁/(1 + b₁) < a₂/(1 + b₂)` (`d > 0`). The proof writes the slope equation as
`(1 + ub)² = 2(b + u)`, `u = δb`, and shows `u` strictly increases. -/
theorem claim_8_6_j_mono {d δ₁ δ₂ b₁ b₂ : ℝ} (hd : 0 < d) (hδ0 : 0 ≤ δ₁) (h12 : δ₁ < δ₂)
    (hδ1 : δ₂ < 1) (hb₁ : 0 < b₁) (hb₁' : b₁ ≤ 1 / 2) (hq₁ : cqQuartic δ₁ b₁ = 0)
    (hb₂ : 0 < b₂) (hb₂' : b₂ ≤ 1 / 2) (hq₂ : cqQuartic δ₂ b₂ = 0) :
    cqA d δ₁ b₁ / (1 + b₁) < cqA d δ₂ b₂ / (1 + b₂) := by
  rw [cq_steady hδ0 (h12.trans hδ1) hb₁ hb₁' hq₁,
    cq_steady (hδ0.trans h12.le) hδ1 hb₂ hb₂' hq₂]
  have hu : δ₁ * b₁ < δ₂ * b₂ := by
    by_contra hcon
    push Not at hcon
    have hb21 : b₂ < b₁ := by
      by_contra h'
      push Not at h'
      have : δ₁ * b₁ < δ₂ * b₂ := by nlinarith
      linarith
    set u₁ := δ₁ * b₁ with hu₁
    set u₂ := δ₂ * b₂ with hu₂
    have hφ₁ : (1 + u₁ * b₁) ^ 2 - 2 * (b₁ + u₁) = 0 := by
      rw [hu₁]; unfold cqQuartic at hq₁; linear_combination hq₁
    have hφ₂ : (1 + u₂ * b₂) ^ 2 - 2 * (b₂ + u₂) = 0 := by
      rw [hu₂]; unfold cqQuartic at hq₂; linear_combination hq₂
    have hu₁h : u₁ < 1 / 2 := by rw [hu₁]; nlinarith
    have hu₂0 : 0 < u₂ := by rw [hu₂]; nlinarith
    set p := u₁ - u₂
    set m := b₁ - b₂
    have hp : 0 ≤ p := by linarith
    have hm : 0 < m := by linarith
    have hdiff : u₁ * b₁ - u₂ * b₂ = u₁ * m + b₂ * p := by ring
    have hle : u₁ * b₁ - u₂ * b₂ < m / 2 + p / 2 := by
      rw [hdiff]; nlinarith
    have hnn : 0 ≤ u₁ * b₁ - u₂ * b₂ := by rw [hdiff]; positivity
    have hsum : u₁ * b₁ + u₂ * b₂ ≤ 1 / 2 := by nlinarith
    have hprod : (u₁ * b₁ - u₂ * b₂) * (2 + u₂ * b₂ + u₁ * b₁) ≤
        (m / 2 + p / 2) * (5 / 2) := by
      have := mul_le_mul hle.le (show 2 + u₂ * b₂ + u₁ * b₁ ≤ 5 / 2 by linarith)
        (by positivity) (by positivity)
      linarith
    have : (1 + u₂ * b₂) ^ 2 - 2 * (b₂ + u₂) - ((1 + u₁ * b₁) ^ 2 - 2 * (b₁ + u₁)) =
        -((u₁ * b₁ - u₂ * b₂) * (2 + u₂ * b₂ + u₁ * b₁)) + 2 * m + 2 * p := by ring
    nlinarith
  have h1 : 0 < 3 - δ₂ * b₂ := by nlinarith
  rw [div_lt_div_iff₀ (by nlinarith) h1]
  nlinarith

/-- **Figure 8.17** (Tirole, §8.6.1.1, p. 343). For `0 < δ < 1` and `d > 0` the dynamic reaction
function `R(K) = a − bK` is flatter than the static one `Rˢ(K) = d/2 − K/2` (`0 < b < 1/2`), its
steady state `E` (`K = a/(1 + b)`) lies beyond the Cournot point `C` (`K = d/3`), and at `E` the
dynamic reaction exceeds the static one. -/
theorem figure_8_17 {d δ b : ℝ} (hd : 0 < d) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hb : 0 < b)
    (hb1 : b ≤ 1 / 2) (hq : cqQuartic δ b = 0) :
    b < 1 / 2 ∧ d / 3 < cqA d δ b / (1 + b) ∧
    d / 2 - cqA d δ b / (1 + b) / 2 < cqA d δ b - b * (cqA d δ b / (1 + b)) := by
  have hj := claim_8_6_j (d := d) hδ0.le hδ1 hb hb1 hq
  have hlt : d / 3 < cqA d δ b / (1 + b) := hj.2.2.2 hd hδ0
  refine ⟨?_, hlt, ?_⟩
  · rcases hb1.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [h] at hq
      unfold cqQuartic at hq
      nlinarith
  · have hfix := (hj.1 (cqA d δ b / (1 + b))).mpr rfl
    rw [← hfix]
    linarith

end TIO.EntryAccommodationExit
