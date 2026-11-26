/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOEntryAccommodationExit.Contestability
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.CDF

/-!
# The war of attrition

Tirole, §8.1.3, pp. 311–314, with the Answer to Exercise 8.2(iii), pp. 352–353.

* `woaPayoff d m r`: the continuous-time war of attrition with pure strategies "exit at `T`"
  or "never", duopoly flow `d` (Tirole: `−f`), monopoly flow `m = Π̃ᵐ − f`; the closed forms
  are discounted flow integrals (`woaLose_eq_integral`, `woaWin_eq_integral`).
* `woaExpPayoff`, `woaMixedPayoff`: expected payoffs against a rival who exits at constant
  hazard `x`, computed as Lebesgue integrals over `(0, ∞)` (`woaExpPayoff_some`,
  `woaMixedPayoff_eq`). `claim_8_1_m`: exiting at constant hazard `x` is a symmetric
  equilibrium iff `x = r f/(Π̃ᵐ − f)`; at that hazard every strategy is worth `0`
  (`claim_8_1_m_indifferent`, `claim_8_1_m_mixed_deviation`), the marginal form of the
  indifference condition (`claim_8_1_m_marginal`, `claim_8_1_m_indifference`),
  memorylessness, footnote 13 (Mathlib's `expMeasure`).
* `claim_8_1_l` (the survivor stays), `claim_8_1_n` (free reentry), `footnote_8_14`
  (asymmetric equilibria), conclusions (1′)–(3′), `figure_8_2`.
* Welfare: `woaWelfare` and its closed form; rent dissipation (`claim_8_1_o`,
  `footnote_8_15`); welfare above Posner's (`claim_8_1_o_posner`); the comparison with
  contestability holds iff the deadweight loss of contestable pricing is at most `f`
  (`claim_8_1_o_contest`) and fails in general (`claim_8_1_o_contest_counterexample`).
* Whinston's exit biases (`claim_8_1_p`, `claim_8_1_q`, `footnote_8_16`) and tacit collusion
  (`claim_8_1_r`); Ghemawat–Nalebuff (`GNSetting`, `claim_8_1_t`, `footnote_8_18_*`);
  the decreasing static Nash capacity of footnote 20 (`footnote_8_20`).
* `exercise_8_2_iii`: `x = 3r`, `W = (5/28)/r < Wᶜ = (9/32)/r`.

Departures (corrections file): equilibrium is checked against all pure exit dates and all
randomisations (stationarity by memorylessness, not a full continuous-time subgame
formalism); the monopoly flow profit in the first Whinston example is `2v`, not `v`; the
welfare ranking against contestability needs a condition and is false in general;
Ghemawat–Nalebuff is proved as a Nash equilibrium in exit dates.
-/

namespace TIO.EntryAccommodationExit

/-! ## Exponential integrals -/

theorem woa_integrableOn_exp {a : ℝ} (ha : a < 0) (c A : ℝ) :
    MeasureTheory.IntegrableOn (fun t => A * Real.exp (a * t)) (Set.Ioi c) :=
  (integrableOn_exp_mul_Ioi ha c).const_mul A

theorem woa_integrableOn_two_exp {a b : ℝ} (ha : a < 0) (hb : b < 0) (c A B : ℝ) :
    MeasureTheory.IntegrableOn (fun t => A * Real.exp (a * t) + B * Real.exp (b * t))
      (Set.Ioi c) :=
  (woa_integrableOn_exp ha c A).add (woa_integrableOn_exp hb c B)

theorem woa_integral_exp {a : ℝ} (ha : a < 0) (c A : ℝ) :
    ∫ t in Set.Ioi c, A * Real.exp (a * t) = -A * Real.exp (a * c) / a := by
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi ha]
  ring

theorem woa_integral_two_exp {a b : ℝ} (ha : a < 0) (hb : b < 0) (c A B : ℝ) :
    ∫ t in Set.Ioi c, (A * Real.exp (a * t) + B * Real.exp (b * t)) =
      -A * Real.exp (a * c) / a - B * Real.exp (b * c) / b := by
  rw [MeasureTheory.integral_add (woa_integrableOn_exp ha c A) (woa_integrableOn_exp hb c B),
    woa_integral_exp ha, woa_integral_exp hb]
  ring

/-! ## The model -/

/-- Discounted payoff of the firm that exits at date `T` (if it is still in), while the rival
is still in, earning the duopoly flow profit `d` until `T` and nothing after (Tirole, §8.1.3,
p. 311): `∫₀ᵀ d e^{−rt} dt = d(1 − e^{−rT})/r` (`woaLose_eq_integral`). -/
noncomputable def woaLose (d r T : ℝ) : ℝ := d * (1 - Real.exp (-r * T)) / r

/-- Discounted payoff of the firm whose rival exits first, at date `τ`: the duopoly flow `d`
until `τ`, then the monopoly flow `m = Π̃ᵐ − f` forever (Tirole, §8.1.3, pp. 311–312):
`∫₀^τ d e^{−rt} dt + ∫_τ^∞ m e^{−rt} dt` (`woaWin_eq_integral`). -/
noncomputable def woaWin (d m r τ : ℝ) : ℝ :=
  d * (1 - Real.exp (-r * τ)) / r + m * Real.exp (-r * τ) / r

/-- **Model** (Tirole, §8.1.3, p. 311). The war of attrition between two firms with pure
strategies "exit at date `T` if the rival is still in" (`some T`, `T ≥ 0`) or "never exit"
(`none`). While both are in, each earns the duopoly flow profit `d` (Tirole: `d = −f`, Bertrand
pricing at marginal cost with fixed cost `f`); the survivor earns the monopoly flow profit
`m = Π̃ᵐ − f > 0` forever; a firm that drops out earns 0 and never returns; the interest rate
is `r`. `woaPayoff d m r s₁ s₂` is the discounted payoff of the firm playing `s₁` against
`s₂`. On a tie both firms leave. -/
noncomputable def woaPayoff (d m r : ℝ) : Option ℝ → Option ℝ → ℝ
  | some T, some τ => if τ < T then woaWin d m r τ else woaLose d r T
  | some T, none => woaLose d r T
  | none, some τ => woaWin d m r τ
  | none, none => d / r

theorem woaLose_eq_integral {r : ℝ} (hr : 0 < r) (d T : ℝ) :
    woaLose d r T = ∫ t in (0 : ℝ)..T, d * Real.exp (-r * t) := by
  have hderiv : ∀ t ∈ Set.uIcc 0 T,
      HasDerivAt (fun t => -d / r * Real.exp (-r * t)) (d * Real.exp (-r * t)) t := by
    intro t _
    have h := (((hasDerivAt_id' t).const_mul (-r)).exp).const_mul (-d / r)
    convert h using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
  unfold woaLose
  simp only [mul_zero, Real.exp_zero]
  field_simp
  ring

theorem woaWin_eq_integral {r : ℝ} (hr : 0 < r) (d m τ : ℝ) :
    woaWin d m r τ = (∫ t in (0 : ℝ)..τ, d * Real.exp (-r * t)) +
      ∫ t in Set.Ioi τ, m * Real.exp (-r * t) := by
  rw [← woaLose_eq_integral hr, woa_integral_exp (by linarith)]
  unfold woaWin woaLose
  field_simp

theorem woaPayoff_never_never_eq_integral {r : ℝ} (hr : 0 < r) (d m : ℝ) :
    woaPayoff d m r none none = ∫ t in Set.Ioi (0 : ℝ), d * Real.exp (-r * t) := by
  rw [woa_integral_exp (by linarith)]
  simp only [woaPayoff, mul_zero, Real.exp_zero]
  field_simp

/-! ## Payoffs against a rival who exits at a constant hazard rate -/

/-- Expected payoff of the pure strategy `s` against a rival whose exit date is exponentially
distributed with hazard `x` (density `x e^{−xτ}` on `τ > 0`; Tirole, §8.1.3, p. 312 and
footnote 13): `E_x[payoff(s, τ)] = ∫_{τ>0} payoff(s, τ) x e^{−xτ} dτ`. -/
noncomputable def woaExpPayoff (d m r x : ℝ) (s : Option ℝ) : ℝ :=
  ∫ τ in Set.Ioi (0 : ℝ), woaPayoff d m r s (some τ) * (x * Real.exp (-x * τ))

theorem woaWin_density {r : ℝ} (hr : 0 < r) (d m x τ : ℝ) :
    woaWin d m r τ * (x * Real.exp (-x * τ)) =
      x * d / r * Real.exp (-x * τ) + x * (m - d) / r * Real.exp (-(x + r) * τ) := by
  rw [show -(x + r) * τ = -r * τ + -x * τ by ring, Real.exp_add]
  unfold woaWin
  field_simp
  ring

/-- Against an exponential rival, "never exit" is worth `(d + m x/r)/(x + r)`. -/
theorem woaExpPayoff_never {d m r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    woaExpPayoff d m r x none = (d + m * x / r) / (x + r) := by
  unfold woaExpPayoff
  have h : (fun τ => woaPayoff d m r none (some τ) * (x * Real.exp (-x * τ))) =
      fun τ => x * d / r * Real.exp (-x * τ) + x * (m - d) / r * Real.exp (-(x + r) * τ) := by
    funext τ
    exact woaWin_density hr d m x τ
  rw [h, woa_integral_two_exp (by linarith) (by linarith)]
  simp only [mul_zero, Real.exp_zero]
  field_simp
  ring

/-- **Key identity** (Tirole, §8.1.3, p. 312). Against a rival who exits at constant hazard
`x`, the pure strategy "exit at `T ≥ 0`" is worth `(d + m x/r)/(x + r) · (1 − e^{−(x+r)T})`. -/
theorem woaExpPayoff_some {d m r x : ℝ} (hr : 0 < r) (hx : 0 < x) {T : ℝ} (hT : 0 ≤ T) :
    woaExpPayoff d m r x (some T) =
      (d + m * x / r) / (x + r) * (1 - Real.exp (-(x + r) * T)) := by
  unfold woaExpPayoff
  rcases hT.lt_or_eq with hT | hT
  · set F := fun τ => woaPayoff d m r (some T) (some τ) * (x * Real.exp (-x * τ)) with hF
    set G := fun τ => x * d / r * Real.exp (-x * τ) + x * (m - d) / r * Real.exp (-(x + r) * τ)
      with hG
    set H := fun τ => woaLose d r T * x * Real.exp (-x * τ) with hH
    have hFG : Set.EqOn F G (Set.Ioo 0 T) := by
      intro τ hτ
      simp only [hF, hG, woaPayoff, hτ.2, ↓reduceIte]
      exact woaWin_density hr d m x τ
    have hFH : Set.EqOn F H (Set.Ici T) := by
      intro τ hτ
      simp only [hF, hH, woaPayoff, not_lt.mpr (Set.mem_Ici.mp hτ), ↓reduceIte]
      ring
    have hU : Set.Ioo 0 T ∪ Set.Ici T = Set.Ioi 0 := Set.Ioo_union_Ici_eq_Ioi hT
    have hD : Disjoint (Set.Ioo 0 T) (Set.Ici T) :=
      Set.disjoint_left.mpr fun τ h1 h2 => absurd (Set.mem_Ici.mp h2) (not_le.mpr h1.2)
    have hGi : MeasureTheory.IntegrableOn G (Set.Ioi 0) :=
      woa_integrableOn_two_exp (by linarith) (by linarith) 0 _ _
    have hHi : MeasureTheory.IntegrableOn H (Set.Ioi 0) :=
      woa_integrableOn_exp (by linarith) 0 _
    have hsub : Set.Ici T ⊆ Set.Ioi 0 := Set.Ici_subset_Ioi.mpr hT
    have hFi1 : MeasureTheory.IntegrableOn F (Set.Ioo 0 T) :=
      (hGi.mono_set Set.Ioo_subset_Ioi_self).congr_fun hFG.symm measurableSet_Ioo
    have hFi2 : MeasureTheory.IntegrableOn F (Set.Ici T) :=
      (hHi.mono_set hsub).congr_fun hFH.symm measurableSet_Ici
    have hsplitF := MeasureTheory.setIntegral_union hD measurableSet_Ici hFi1 hFi2
    have hsplitG := MeasureTheory.setIntegral_union hD measurableSet_Ici
      (hGi.mono_set Set.Ioo_subset_Ioi_self) (hGi.mono_set hsub)
    rw [hU] at hsplitF hsplitG
    rw [hsplitF, MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hFG,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ici hFH,
      MeasureTheory.integral_Ici_eq_integral_Ioi]
    have hG0 : ∫ τ in Set.Ioi 0, G τ = _ := woa_integral_two_exp (by linarith) (by linarith) 0
      (x * d / r) (x * (m - d) / r)
    have hGT : ∫ τ in Set.Ioi T, G τ = _ := woa_integral_two_exp (by linarith) (by linarith) T
      (x * d / r) (x * (m - d) / r)
    have hHT : ∫ τ in Set.Ioi T, H τ = _ := woa_integral_exp (by linarith) T (woaLose d r T * x)
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi, hGT] at hsplitG
    rw [hHT, show (∫ τ in Set.Ioo 0 T, G τ) = (∫ τ in Set.Ioi 0, G τ) -
      (-(x * d / r) * Real.exp (-x * T) / -x -
        x * (m - d) / r * Real.exp (-(x + r) * T) / -(x + r)) by linarith, hG0]
    simp only [mul_zero, Real.exp_zero]
    rw [show -(x + r) * T = -r * T + -x * T by ring, Real.exp_add]
    unfold woaLose
    field_simp
    ring
  · subst hT
    have h0 : Set.EqOn (fun τ => woaPayoff d m r (some 0) (some τ) * (x * Real.exp (-x * τ)))
        (fun _ => 0) (Set.Ioi 0) := by
      intro τ hτ
      simp only [woaPayoff, not_lt.mpr (le_of_lt (Set.mem_Ioi.mp hτ)), ↓reduceIte, woaLose,
        mul_zero, Real.exp_zero, sub_self, zero_div, zero_mul]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h0]
    simp

/-- The value of the mixed strategy "exit at constant hazard `y`" (exit date `T` with density
`y e^{−yT}`) against a rival who exits at constant hazard `x`, the exit dates being
independent: the iterated expectation `∫_{T>0} E_x[payoff(T, τ)] y e^{−yT} dT`. -/
noncomputable def woaMixedPayoff (d m r x y : ℝ) : ℝ :=
  ∫ T in Set.Ioi (0 : ℝ), woaExpPayoff d m r x (some T) * (y * Real.exp (-y * T))

theorem woaMixedPayoff_eq {d m r x y : ℝ} (hr : 0 < r) (hx : 0 < x) (hy : 0 < y) :
    woaMixedPayoff d m r x y = (d + m * x / r) / (x + y + r) := by
  unfold woaMixedPayoff
  set K := (d + m * x / r) / (x + r) with hK
  have h : Set.EqOn (fun T => woaExpPayoff d m r x (some T) * (y * Real.exp (-y * T)))
      (fun T => K * y * Real.exp (-y * T) + -(K * y) * Real.exp (-(x + y + r) * T))
      (Set.Ioi 0) := by
    intro T hT
    simp only
    rw [woaExpPayoff_some hr hx (le_of_lt (Set.mem_Ioi.mp hT)),
      show -(x + y + r) * T = -(x + r) * T + -y * T by ring, Real.exp_add]
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h,
    woa_integral_two_exp (by linarith) (by linarith)]
  simp only [mul_zero, Real.exp_zero, hK]
  field_simp
  ring

/-- The equilibrium hazard rate `x ≡ −d r/m`; with `d = −f`, `m = Π̃ᵐ − f` it is Tirole's
`x ≡ r f/(Π̃ᵐ − f)` (Tirole, §8.1.3, p. 312). -/
noncomputable def woaHazard (d m r : ℝ) : ℝ := -d * r / m

/-- A symmetric stationary equilibrium of the war of attrition (Tirole, §8.1.3, p. 312): each
firm, while both are in, exits at the constant hazard `x > 0`, and this mixed strategy is a
best reply to itself: no pure strategy (exit at any date `T ≥ 0`, or never) does better.
Mixed deviations are averages of pure ones (`claim_8_1_m_mixed_deviation`). -/
def IsWoaSymmetricEqm (d m r x : ℝ) : Prop :=
  0 < x ∧ (∀ T, 0 ≤ T → woaExpPayoff d m r x (some T) ≤ woaMixedPayoff d m r x x) ∧
    woaExpPayoff d m r x none ≤ woaMixedPayoff d m r x x

/-- The indifference coefficient vanishes exactly at the equilibrium hazard. -/
theorem woa_indiff_iff {d m r x : ℝ} (hm : 0 < m) (hr : 0 < r) :
    d + m * x / r = 0 ↔ x = woaHazard d m r := by
  unfold woaHazard
  constructor
  · intro h
    field_simp
    field_simp at h
    linarith
  · intro h
    rw [h]
    field_simp
    ring

theorem woaHazard_pos {d m r : ℝ} (hd : d < 0) (hm : 0 < m) (hr : 0 < r) :
    0 < woaHazard d m r := by
  unfold woaHazard
  apply div_pos _ hm
  nlinarith

/-- **Claim** (Tirole, §8.1.3, p. 312), the indifference condition
`0 = −f dt + (x dt)[(Π̃ᵐ − f)/r] + 0`: with `d = −f` and `m = Π̃ᵐ − f > 0`, the flow cost of
staying `dt` longer equals the probability `x dt` of winning `m/r` exactly when
`x = r f/(Π̃ᵐ − f)`. -/
theorem claim_8_1_m_indifference {f prm r x : ℝ} (hm : 0 < prm - f) (hr : 0 < r) :
    -f + x * ((prm - f) / r) = 0 ↔ x = r * f / (prm - f) := by
  have h := woa_indiff_iff (d := -f) (x := x) hm hr
  unfold woaHazard at h
  rw [show -f + x * ((prm - f) / r) = -f + (prm - f) * x / r by ring,
    show r * f / (prm - f) = - -f * r / (prm - f) by ring]
  exact h

/-- **Claim** (Tirole, §8.1.3, p. 312), the marginal form of the indifference condition: the
derivative in `T > 0` of the value of "exit at `T`" against a rival exiting at hazard `x` is
`(d + x m/r) e^{−(x+r)T}`: staying `dt` longer costs `d dt` and wins `m/r` with probability
`x dt`, weighted by the survival-and-discount factor `e^{−(x+r)T}`. -/
theorem claim_8_1_m_marginal {d m r x : ℝ} (hr : 0 < r) (hx : 0 < x) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun T => woaExpPayoff d m r x (some T))
      ((d + m * x / r) * Real.exp (-(x + r) * T)) T := by
  have hev : (fun T => woaExpPayoff d m r x (some T)) =ᶠ[nhds T]
      fun T => (d + m * x / r) / (x + r) * (1 - Real.exp (-(x + r) * T)) := by
    filter_upwards [Ioi_mem_nhds hT] with u hu
    exact woaExpPayoff_some hr hx (le_of_lt hu)
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h := ((((hasDerivAt_id' T).const_mul (-(x + r))).exp).const_sub 1).const_mul
    ((d + m * x / r) / (x + r))
  convert h using 1
  have : x + r ≠ 0 := by linarith
  field_simp

/-- **Claim** (Tirole, §8.1.3, p. 312). The symmetric equilibrium of the war of attrition.
With duopoly flow loss `d < 0` and monopoly flow profit `m > 0`, exiting at the constant hazard
`x` is a symmetric equilibrium if and only if `x = −d r/m` (Tirole: `x ≡ r f/(Π̃ᵐ − f)`). At
that hazard each firm is indifferent at every date: every pure strategy, including never
exiting, and the equilibrium strategy itself, is worth exactly `0`. -/
theorem claim_8_1_m {d m r x : ℝ} (hd : d < 0) (hm : 0 < m) (hr : 0 < r) :
    IsWoaSymmetricEqm d m r x ↔ x = woaHazard d m r := by
  constructor
  · rintro ⟨hx, hT, hN⟩
    rw [woaMixedPayoff_eq hr hx hx] at hT hN
    rw [woaExpPayoff_never hr hx] at hN
    have h0 := hT 0 le_rfl
    rw [woaExpPayoff_some hr hx le_rfl] at h0
    simp only [mul_zero, Real.exp_zero, sub_self, mul_zero] at h0
    rw [← woa_indiff_iff hm hr]
    set K := d + m * x / r
    have h1 : 0 ≤ K := by
      by_contra hneg
      push Not at hneg
      have : K / (x + x + r) < 0 := div_neg_of_neg_of_pos hneg (by linarith)
      linarith
    rcases h1.lt_or_eq with h1 | h1
    · exfalso
      have : K / (x + x + r) < K / (x + r) :=
        div_lt_div_of_pos_left h1 (by linarith) (by linarith)
      linarith
    · exact h1.symm
  · intro hx
    have hxpos : 0 < x := hx ▸ woaHazard_pos hd hm hr
    have hK : d + m * x / r = 0 := (woa_indiff_iff hm hr).mpr hx
    refine ⟨hxpos, fun T hT => ?_, ?_⟩
    · rw [woaMixedPayoff_eq hr hxpos hxpos, woaExpPayoff_some hr hxpos hT, hK]
      simp
    · rw [woaMixedPayoff_eq hr hxpos hxpos, woaExpPayoff_never hr hxpos, hK]
      simp

/-- **Claim** (Tirole, §8.1.3, p. 312), indifference: at the equilibrium hazard every pure
strategy and the equilibrium strategy are worth `0`, the value of dropping out. -/
theorem claim_8_1_m_indifferent {d m r : ℝ} (hd : d < 0) (hm : 0 < m) (hr : 0 < r) :
    (∀ T, 0 ≤ T → woaExpPayoff d m r (woaHazard d m r) (some T) = 0) ∧
    woaExpPayoff d m r (woaHazard d m r) none = 0 ∧
    woaMixedPayoff d m r (woaHazard d m r) (woaHazard d m r) = 0 := by
  have hx := woaHazard_pos hd hm hr
  have hK : d + m * woaHazard d m r / r = 0 := (woa_indiff_iff hm hr).mpr rfl
  refine ⟨fun T hT => ?_, ?_, ?_⟩
  · rw [woaExpPayoff_some hr hx hT, hK]
    simp
  · rw [woaExpPayoff_never hr hx, hK]
    simp
  · rw [woaMixedPayoff_eq hr hx hx, hK]
    simp

/-- **Claim** (Tirole, §8.1.3, p. 312), mixed deviations: against the equilibrium hazard, any
randomisation `μ` over exit dates `T ≥ 0` (any measure on `ℝ` carried by `[0, ∞)`) is also
worth `0`, so no mixed strategy beats the equilibrium. -/
theorem claim_8_1_m_mixed_deviation {d m r : ℝ} (hd : d < 0) (hm : 0 < m) (hr : 0 < r)
    (μ : MeasureTheory.Measure ℝ) (hμ : ∀ᵐ T ∂μ, 0 ≤ T) :
    ∫ T, woaExpPayoff d m r (woaHazard d m r) (some T) ∂μ = 0 := by
  apply MeasureTheory.integral_eq_zero_of_ae
  filter_upwards [hμ] with T hT
  exact (claim_8_1_m_indifferent hd hm hr).1 T hT

/-- **Footnote 13** (Tirole, p. 312). The cumulative probability that a firm drops out before
`t ≥ 0`, conditional on the other not dropping out, is `1 − e^{−xt}`: Mathlib's exponential
distribution `expMeasure x` has this CDF, and its density on `τ ≥ 0` is the `x e^{−xτ}` used in
`woaExpPayoff`; equivalently `∫_{(0,t]} x e^{−xτ} dτ = 1 − e^{−xt}`. -/
theorem footnote_8_13 {x : ℝ} (hx : 0 < x) {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.cdf (ProbabilityTheory.expMeasure x) t = 1 - Real.exp (-x * t) ∧
    (∀ τ, 0 ≤ τ →
      ProbabilityTheory.exponentialPDF x τ = ENNReal.ofReal (x * Real.exp (-x * τ))) ∧
    ∫ τ in Set.Ioc 0 t, x * Real.exp (-x * τ) = 1 - Real.exp (-x * t) := by
  refine ⟨?_, fun τ hτ => ?_, ?_⟩
  · rw [ProbabilityTheory.cdf_expMeasure_eq hx]
    simp only [ht, ↓reduceIte, neg_mul]
  · rw [ProbabilityTheory.exponentialPDF_of_nonneg hτ, neg_mul]
  · rw [← intervalIntegral.integral_of_le ht]
    have hderiv : ∀ u ∈ Set.uIcc 0 t,
        HasDerivAt (fun u => -Real.exp (-x * u)) (x * Real.exp (-x * u)) u := by
      intro u _
      have h := (((hasDerivAt_id' u).const_mul (-x)).exp).neg
      convert h using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
    simp only [mul_zero, Real.exp_zero]
    ring

/-- The survival function of `expMeasure x`: `P(τ > t) = e^{−xt}` for `t ≥ 0`. -/
theorem woa_expMeasure_Ioi {x : ℝ} (hx : 0 < x) {t : ℝ} (ht : 0 ≤ t) :
    (ProbabilityTheory.expMeasure x).real (Set.Ioi t) = Real.exp (-x * t) := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure hx
  rw [← Set.compl_Iic, MeasureTheory.probReal_compl_eq_one_sub measurableSet_Iic,
    ← ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_expMeasure_eq hx]
  simp only [ht, ↓reduceIte, neg_mul]
  ring

/-- **Claim** (Tirole, §8.1.3, p. 312), stationarity: the exponential exit date is memoryless,
`P(τ > t + s | τ > t) = P(τ > s)`, so conditional on both firms being in at any date `t` the
continuation game is the game at date 0 and the continuation value is again `0`. -/
theorem claim_8_1_m_memoryless {x : ℝ} (hx : 0 < x) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (ProbabilityTheory.expMeasure x).real (Set.Ioi (t + s)) /
        (ProbabilityTheory.expMeasure x).real (Set.Ioi t) =
      (ProbabilityTheory.expMeasure x).real (Set.Ioi s) := by
  rw [woa_expMeasure_Ioi hx (add_nonneg ht hs), woa_expMeasure_Ioi hx ht,
    woa_expMeasure_Ioi hx hs, show -x * (t + s) = -x * t + -x * s by ring, Real.exp_add]
  field_simp

/-- **Claim** (Tirole, §8.1.3, p. 312), the survivor stays forever: a monopolist earning the
flow `m > 0` gets `∫₀ᵀ m e^{−rt} dt < m/r = ∫₀^∞ m e^{−rt} dt` from exiting at any date `T`,
so never exiting is strictly optimal (whether or not costless reentry is allowed). -/
theorem claim_8_1_l {m r : ℝ} (hm : 0 < m) (hr : 0 < r) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, m * Real.exp (-r * t) < ∫ t in Set.Ioi (0 : ℝ), m * Real.exp (-r * t) := by
  rw [← woaLose_eq_integral hr, woa_integral_exp (by linarith)]
  unfold woaLose
  simp only [mul_zero, Real.exp_zero]
  have := Real.exp_pos (-r * T)
  rw [neg_mul, mul_one, neg_div_neg_eq]
  exact div_lt_div_of_pos_right (by nlinarith [Real.exp_pos (-(r * T))]) hr

/-- Pure-strategy Nash equilibrium of the war of attrition (`woaPayoff`): no firm gains by
switching to any exit date `T ≥ 0` or to never exiting. -/
def IsWoaPureNash (d m r : ℝ) (s₁ s₂ : Option ℝ) : Prop :=
  (∀ T, 0 ≤ T → woaPayoff d m r (some T) s₂ ≤ woaPayoff d m r s₁ s₂) ∧
    woaPayoff d m r none s₂ ≤ woaPayoff d m r s₁ s₂ ∧
    (∀ T, 0 ≤ T → woaPayoff d m r (some T) s₁ ≤ woaPayoff d m r s₂ s₁) ∧
    woaPayoff d m r none s₁ ≤ woaPayoff d m r s₂ s₁

theorem woaLose_nonpos {d r : ℝ} (hd : d < 0) (hr : 0 < r) {T : ℝ} (hT : 0 ≤ T) :
    woaLose d r T ≤ 0 := by
  unfold woaLose
  have : Real.exp (-r * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  apply div_nonpos_of_nonpos_of_nonneg _ hr.le
  nlinarith

/-- **Footnote 14** (Tirole, p. 312). Asymmetric equilibria: firm 1 never exits and firm 2
exits at once is an equilibrium (firm 1 earns `m/r > 0`, firm 2 earns `0`), and so is the
profile with the names switched. Since the symmetric equilibrium gives both firms `0`
(`claim_8_1_m_indifferent`), the equilibrium is not unique. -/
theorem footnote_8_14 {d m r : ℝ} (hd : d < 0) (hm : 0 < m) (hr : 0 < r) :
    IsWoaPureNash d m r none (some 0) ∧ IsWoaPureNash d m r (some 0) none ∧
    woaPayoff d m r none (some 0) = m / r ∧ woaPayoff d m r (some 0) none = 0 ∧
    woaPayoff d m r none (some 0) ≠
      woaMixedPayoff d m r (woaHazard d m r) (woaHazard d m r) := by
  have hwin : woaWin d m r 0 = m / r := by
    unfold woaWin
    simp
  have hlose0 : woaLose d r 0 = 0 := by
    unfold woaLose
    simp
  have h1 : ∀ T, 0 ≤ T → woaPayoff d m r (some T) (some 0) ≤ m / r := by
    intro T _
    simp only [woaPayoff]
    split_ifs
    · rw [hwin]
    · have : T = 0 := by linarith
      rw [this, hlose0]
      positivity
  have h2 : ∀ T, 0 ≤ T → woaPayoff d m r (some T) none ≤ 0 := fun T hT =>
    woaLose_nonpos hd hr hT
  have h3 : woaPayoff d m r none none ≤ 0 := div_nonpos_of_nonpos_of_nonneg hd.le hr.le
  have e1 : woaPayoff d m r none (some 0) = m / r := hwin
  have e2 : woaPayoff d m r (some 0) none = 0 := hlose0
  have k1 : ∀ T, 0 ≤ T → woaPayoff d m r (some T) (some 0) ≤ woaPayoff d m r none (some 0) :=
    fun T hT => by rw [e1]; exact h1 T hT
  have k2 : ∀ T, 0 ≤ T → woaPayoff d m r (some T) none ≤ woaPayoff d m r (some 0) none :=
    fun T hT => by rw [e2]; exact h2 T hT
  have k3 : woaPayoff d m r none none ≤ woaPayoff d m r (some 0) none := by rw [e2]; exact h3
  refine ⟨⟨k1, le_rfl, k2, k3⟩, ⟨k2, k3, k1, le_rfl⟩, e1, e2, ?_⟩
  rw [e1, (claim_8_1_m_indifferent hd hm hr).2.2]
  positivity

/-- **Claim** (Tirole, §8.1.3, p. 312), free reentry: in the symmetric equilibrium the value of
being in the market is `0`, the value of being out, and every strategy of a firm facing the
equilibrium hazard is worth `0`; so reentering is never strictly profitable and the
equilibrium is consistent with free (costless) reentry. -/
theorem claim_8_1_n {d m r : ℝ} (hd : d < 0) (hm : 0 < m) (hr : 0 < r) :
    IsWoaSymmetricEqm d m r (woaHazard d m r) ∧
    woaMixedPayoff d m r (woaHazard d m r) (woaHazard d m r) = 0 ∧
    (∀ T, 0 ≤ T → woaExpPayoff d m r (woaHazard d m r) (some T) ≤ 0) ∧
    woaExpPayoff d m r (woaHazard d m r) none ≤ 0 := by
  obtain ⟨h1, h2, h3⟩ := claim_8_1_m_indifferent hd hm hr
  exact ⟨(claim_8_1_m hd hm hr).mpr rfl, h3, fun T hT => (h1 T hT).le, h2.le⟩

/-- **Claim** (Tirole, §8.1.3, p. 312), conclusion (1′): with independent exponential exit
dates of hazard `x > 0`, both firms are still in at date `t ≥ 0` with probability
`e^{−2xt} > 0` (a random duopoly phase; the first exit is Poisson with parameter `2x`, as in
the Answer to Exercise 8.2(iii)), and this probability tends to `0` (eventually one exits). -/
theorem claim_8_1_n_conclusion_1 {x : ℝ} (hx : 0 < x) {t : ℝ} (ht : 0 ≤ t) :
    ((ProbabilityTheory.expMeasure x).prod (ProbabilityTheory.expMeasure x)).real
        {p : ℝ × ℝ | t < min p.1 p.2} = Real.exp (-(2 * x) * t) ∧
    0 < Real.exp (-(2 * x) * t) ∧
    Filter.Tendsto (fun u => Real.exp (-(2 * x) * u)) Filter.atTop (nhds 0) := by
  have hset : {p : ℝ × ℝ | t < min p.1 p.2} = Set.Ioi t ×ˢ Set.Ioi t := by
    ext p
    simp [lt_min_iff]
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure hx
  refine ⟨?_, Real.exp_pos _, ?_⟩
  · rw [hset, MeasureTheory.measureReal_def, MeasureTheory.Measure.prod_prod,
      ENNReal.toReal_mul, ← MeasureTheory.measureReal_def, woa_expMeasure_Ioi hx ht,
      ← Real.exp_add]
    ring_nf
  · exact Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (by linarith))

/-- **Claim** (Tirole, §8.1.3, p. 312), conclusion (2′): no ex ante rents (the equilibrium
value is `0`), but ex post profits: the winner's value at the date of victory is `m/r > 0`,
while the loser's realised payoff from exiting at `T > 0` is negative. -/
theorem claim_8_1_n_conclusion_2 {d m r : ℝ} (hd : d < 0) (hm : 0 < m) (hr : 0 < r) :
    woaMixedPayoff d m r (woaHazard d m r) (woaHazard d m r) = 0 ∧
    woaWin d m r 0 = m / r ∧ 0 < m / r ∧ ∀ T, 0 < T → woaLose d r T < 0 := by
  refine ⟨(claim_8_1_m_indifferent hd hm hr).2.2, by unfold woaWin; simp, by positivity,
    fun T hT => ?_⟩
  unfold woaLose
  have : Real.exp (-r * T) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  apply div_neg_of_neg_of_pos _ hr
  nlinarith

/-- The price path of the war of attrition (Tirole, §8.1.3, p. 312): marginal cost `c` while
both firms are in (Bertrand), the monopoly price `pᵐ` from the first exit date `τ` on. -/
noncomputable def woaPrice (c pm τ t : ℝ) : ℝ := if t < τ then c else pm

/-- **Figure 8.2** (Tirole, p. 312), price dynamics in natural monopoly: under contestability
the price is constant at `pᶜ`; in the war of attrition it is `c < pᶜ` before the first exit
and jumps to `pᵐ > pᶜ` at the (random) first exit date `τ`. -/
theorem figure_8_2 (S : ContestSetting) (τ : ℝ) :
    (∀ t, t < τ → woaPrice S.c S.pm τ t = S.c ∧ S.c < S.pc) ∧
    (∀ t, τ ≤ t → woaPrice S.c S.pm τ t = S.pm ∧ S.pc < S.pm) := by
  refine ⟨fun t ht => ⟨by simp [woaPrice, ht], S.c_lt_pc⟩,
    fun t ht => ⟨by simp [woaPrice, not_lt.mpr ht], S.pc_lt_pm⟩⟩

/-! ## Welfare -/

/-- Expected discounted welfare of the war of attrition (Tirole, Answer to Exercise 8.2(iii),
p. 353): instantaneous welfare `w₂` while both firms are in (probability `e^{−2xt}`) and `w₁`
once one is left: `W = ∫₀^∞ [e^{−2xt} w₂ + (1 − e^{−2xt}) w₁] e^{−rt} dt`. -/
noncomputable def woaWelfare (x r w₁ w₂ : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ),
    (Real.exp (-(2 * x) * t) * w₂ + (1 - Real.exp (-(2 * x) * t)) * w₁) * Real.exp (-r * t)

/-- The integral in closed form: `W = (2x/(2x + r)) w₁/r + (r/(2x + r)) w₂/r` (Tirole,
p. 353), a weighted average of `w₁/r` and `w₂/r`. -/
theorem woaWelfare_eq {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (w₁ w₂ : ℝ) :
    woaWelfare x r w₁ w₂ = 2 * x / (2 * x + r) * (w₁ / r) + r / (2 * x + r) * (w₂ / r) := by
  unfold woaWelfare
  have h : (fun t => (Real.exp (-(2 * x) * t) * w₂ + (1 - Real.exp (-(2 * x) * t)) * w₁) *
      Real.exp (-r * t)) =
      fun t => w₁ * Real.exp (-r * t) + (w₂ - w₁) * Real.exp (-(2 * x + r) * t) := by
    funext t
    rw [show -(2 * x + r) * t = -(2 * x) * t + -r * t by ring, Real.exp_add]
    ring
  rw [h, woa_integral_two_exp (by linarith) (by linarith)]
  simp only [mul_zero, Real.exp_zero]
  have : 2 * x + r ≠ 0 := by linarith
  field_simp
  ring

theorem woaWelfare_lt_one {x r w₁ w₂ : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (hw : w₂ < w₁) :
    woaWelfare x r w₁ w₂ < w₁ / r := by
  rw [woaWelfare_eq hx hr]
  have h : 0 < 2 * x + r := by linarith
  have hAB : 2 * x / (2 * x + r) + r / (2 * x + r) = 1 := by field_simp
  have key : w₁ / r - (2 * x / (2 * x + r) * (w₁ / r) + r / (2 * x + r) * (w₂ / r)) =
      r / (2 * x + r) * (w₁ / r - w₂ / r) := by linear_combination (-(w₁ / r)) * hAB
  have := mul_pos (div_pos hr h) (sub_pos.mpr (div_lt_div_of_pos_right hw hr))
  linarith

theorem woaWelfare_lt_two {x r w₁ w₂ : ℝ} (hx : 0 < x) (hr : 0 < r) (hw : w₁ < w₂) :
    woaWelfare x r w₁ w₂ < w₂ / r := by
  rw [woaWelfare_eq hx.le hr]
  have h : 0 < 2 * x + r := by linarith
  have hAB : 2 * x / (2 * x + r) + r / (2 * x + r) = 1 := by field_simp
  have key : w₂ / r - (2 * x / (2 * x + r) * (w₁ / r) + r / (2 * x + r) * (w₂ / r)) =
      2 * x / (2 * x + r) * (w₂ / r - w₁ / r) := by linear_combination (-(w₂ / r)) * hAB
  have := mul_pos (div_pos (by linarith : (0 : ℝ) < 2 * x) h)
    (sub_pos.mpr (div_lt_div_of_pos_right hw hr))
  linarith

theorem woaWelfare_le {x r w₁ w₂ w : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (h₁ : w₁ ≤ w)
    (h₂ : w₂ ≤ w) : woaWelfare x r w₁ w₂ ≤ w / r := by
  rw [woaWelfare_eq hx hr]
  have h : 0 < 2 * x + r := by linarith
  have hAB : 2 * x / (2 * x + r) + r / (2 * x + r) = 1 := by field_simp
  have key : w / r - (2 * x / (2 * x + r) * (w₁ / r) + r / (2 * x + r) * (w₂ / r)) =
      2 * x / (2 * x + r) * (w / r - w₁ / r) + r / (2 * x + r) * (w / r - w₂ / r) := by
    linear_combination (-(w / r)) * hAB
  have := mul_nonneg (div_nonneg (by linarith : (0 : ℝ) ≤ 2 * x) h.le)
    (sub_nonneg.mpr (div_le_div_of_nonneg_right h₁ hr.le))
  have := mul_nonneg (div_nonneg hr.le h.le)
    (sub_nonneg.mpr (div_le_div_of_nonneg_right h₂ hr.le))
  linarith

theorem woaWelfare_lt {x r w₁ w₂ w : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (h₁ : w₁ ≤ w)
    (h₂ : w₂ < w) : woaWelfare x r w₁ w₂ < w / r := by
  rw [woaWelfare_eq hx hr]
  have h : 0 < 2 * x + r := by linarith
  have hAB : 2 * x / (2 * x + r) + r / (2 * x + r) = 1 := by field_simp
  have key : w / r - (2 * x / (2 * x + r) * (w₁ / r) + r / (2 * x + r) * (w₂ / r)) =
      2 * x / (2 * x + r) * (w / r - w₁ / r) + r / (2 * x + r) * (w / r - w₂ / r) := by
    linear_combination (-(w / r)) * hAB
  have := mul_nonneg (div_nonneg (by linarith : (0 : ℝ) ≤ 2 * x) h.le)
    (sub_nonneg.mpr (div_le_div_of_nonneg_right h₁ hr.le))
  have := mul_pos (div_pos hr h) (sub_pos.mpr (div_lt_div_of_pos_right h₂ hr))
  linarith

/-- The war of attrition in the fixed-cost example `S` (Tirole, §8.1.3, pp. 311–313): fixed
cost `f`, Bertrand pricing at `c` in duopoly (`d = −f`), the monopoly price `pᵐ` afterwards
(`m = (pᵐ − c)D(pᵐ) − f`), equilibrium hazard `x = r f/m`; instantaneous welfare (net
consumer surplus with choke price `B`, plus profits) is `w₂ = ∫_c^B D − 2f` with two firms
and `w₁ = ∫_{pᵐ}^B D + (pᵐ − c)D(pᵐ) − f` with one. -/
noncomputable def woaSettingWelfare (S : ContestSetting) (B r : ℝ) : ℝ :=
  woaWelfare (woaHazard (-S.f) ((S.pm - S.c) * S.D S.pm - S.f) r) r
    (contestWelfare S.D S.c S.f B S.pm) (contestWelfare S.D S.c (2 * S.f) B S.c)

theorem woaSetting_m_pos (S : ContestSetting) : 0 < (S.pm - S.c) * S.D S.pm - S.f := by
  linarith [S.viable]

theorem woaSetting_hazard_pos (S : ContestSetting) {r : ℝ} (hr : 0 < r) :
    0 < woaHazard (-S.f) ((S.pm - S.c) * S.D S.pm - S.f) r :=
  woaHazard_pos (by linarith [S.f_pos]) (woaSetting_m_pos S) hr

theorem woa_rent_dissipation_alg {x r m f a b : ℝ} (hr : 0 < r) (hx : 0 ≤ x)
    (hxm : x * m = f * r) :
    2 * x / (2 * x + r) * ((a + m) / r) + r / (2 * x + r) * ((b - 2 * f) / r) =
      2 * x / (2 * x + r) * (a / r) + r / (2 * x + r) * (b / r) := by
  have h : 2 * x + r ≠ 0 := by linarith
  field_simp
  linear_combination 2 * hxm

/-- **Claim** (Tirole, §8.1.3, p. 313), welfare versus rent seeking: in the war of attrition
the expected profits are fully dissipated, so expected welfare is the expected discounted
consumer surplus, `W = (2x/(2x + r)) CS(pᵐ)/r + (r/(2x + r)) CS(c)/r`, and it strictly exceeds
Posner's rent-seeking welfare `CS(pᵐ)/r` (monopoly pricing at each instant, the monopoly profit
wasted). -/
theorem claim_8_1_o_posner (S : ContestSetting) (B : ℝ) {r : ℝ} (hr : 0 < r) :
    woaSettingWelfare S B r =
      2 * woaHazard (-S.f) ((S.pm - S.c) * S.D S.pm - S.f) r /
          (2 * woaHazard (-S.f) ((S.pm - S.c) * S.D S.pm - S.f) r + r) *
          ((∫ p in S.pm..B, S.D p) / r) +
        r / (2 * woaHazard (-S.f) ((S.pm - S.c) * S.D S.pm - S.f) r + r) *
          ((∫ p in S.c..B, S.D p) / r) ∧
    (∫ p in S.pm..B, S.D p) / r < woaSettingWelfare S B r := by
  set m := (S.pm - S.c) * S.D S.pm - S.f with hm
  set x := woaHazard (-S.f) m r with hx
  have hxpos : 0 < x := woaSetting_hazard_pos S hr
  have hm0 : 0 < m := woaSetting_m_pos S
  have hxm : x * m = S.f * r := by
    rw [hx]
    unfold woaHazard
    field_simp
  have heq : woaSettingWelfare S B r =
      2 * x / (2 * x + r) * ((∫ p in S.pm..B, S.D p) / r) +
        r / (2 * x + r) * ((∫ p in S.c..B, S.D p) / r) := by
    unfold woaSettingWelfare
    rw [← hm, ← hx, woaWelfare_eq hxpos.le hr]
    unfold contestWelfare
    rw [← hm, sub_self, zero_mul, zero_sub, ← sub_eq_add_neg]
    exact woa_rent_dissipation_alg hr hxpos.le hxm
  refine ⟨heq, ?_⟩
  have hcpm : S.c ≤ S.pm := le_of_lt (lt_trans S.c_lt_pc S.pc_lt_pm)
  have hsplit : (∫ p in S.c..B, S.D p) = (∫ p in S.c..S.pm, S.D p) + ∫ p in S.pm..B, S.D p :=
    (intervalIntegral.integral_add_adjacent_intervals S.D_anti.intervalIntegrable
      S.D_anti.intervalIntegrable).symm
  have hge := integral_antitone_ge S.D_anti hcpm
  have hpos : 0 < ∫ p in S.c..S.pm, S.D p := by linarith [S.viable, S.f_pos]
  rw [heq, hsplit]
  have h2 : 0 < 2 * x + r := by linarith
  have hAB : 2 * x / (2 * x + r) + r / (2 * x + r) = 1 := by field_simp
  have := mul_pos (div_pos hr h2) (div_pos hpos hr)
  have key : 2 * x / (2 * x + r) * ((∫ p in S.pm..B, S.D p) / r) +
      r / (2 * x + r) * (((∫ p in S.c..S.pm, S.D p) + ∫ p in S.pm..B, S.D p) / r) -
      (∫ p in S.pm..B, S.D p) / r =
      r / (2 * x + r) * ((∫ p in S.c..S.pm, S.D p) / r) := by
    linear_combination ((∫ p in S.pm..B, S.D p) / r) * hAB
  linarith

/-- **Claim** (Tirole, §8.1.3, pp. 312–313), welfare versus contestability, corrected. With one
firm the war of attrition's instantaneous welfare `w₁` (monopoly price) never exceeds the
contestable `wᶜ`; with two firms `w₂ ≤ wᶜ` holds exactly when `∫_c^{pᶜ} D ≤ 2f` (the
deadweight loss of contestable pricing is at most `f`). Under that condition the war of
attrition yields `W ≤ Wᶜ = wᶜ/r`, strictly if the inequality is strict. Without it the
printed claim fails (`claim_8_1_o_contest_counterexample`). -/
theorem claim_8_1_o_contest (S : ContestSetting) (B : ℝ) {r : ℝ} (hr : 0 < r) :
    contestWelfare S.D S.c S.f B S.pm ≤ contestWelfare S.D S.c S.f B S.pc ∧
    (contestWelfare S.D S.c (2 * S.f) B S.c ≤ contestWelfare S.D S.c S.f B S.pc ↔
      (∫ p in S.c..S.pc, S.D p) ≤ 2 * S.f) ∧
    ((∫ p in S.c..S.pc, S.D p) ≤ 2 * S.f →
      woaSettingWelfare S B r ≤ contestWelfare S.D S.c S.f B S.pc / r) ∧
    ((∫ p in S.c..S.pc, S.D p) < 2 * S.f →
      woaSettingWelfare S B r < contestWelfare S.D S.c S.f B S.pc / r) := by
  have h1 := claim_8_1_g_efficient S B (p := S.pm) S.viable.le
  have hdiff : contestWelfare S.D S.c (2 * S.f) B S.c - contestWelfare S.D S.c S.f B S.pc =
      (∫ p in S.c..S.pc, S.D p) - 2 * S.f := by
    unfold contestWelfare
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := S.pc)
      S.D_anti.intervalIntegrable S.D_anti.intervalIntegrable, S.root]
    ring
  have hx := woaSetting_hazard_pos S hr
  refine ⟨h1, ⟨fun h => by linarith, fun h => by linarith⟩, fun h => ?_, fun h => ?_⟩
  · exact woaWelfare_le hx.le hr h1 (by linarith)
  · exact woaWelfare_lt hx.le hr h1 (by linarith)

/-! ### A market in which the war of attrition beats contestability -/

/-- A convex-kinked demand with choke price `10` (cost `c = 0`, fixed cost `f = 1`): `4/5` up
to `p = 1`, then `6/5 − 2p/5` to `p = 2`, `3/5 − p/10` to `p = 4`, flat at `1/5` to `p = 10`,
and `0` beyond. -/
noncomputable def woaCxDemand (p : ℝ) : ℝ :=
  if p ≤ 10 then max (min (4 / 5) (max (6 / 5 - 2 / 5 * p) (3 / 5 - 1 / 10 * p))) (1 / 5)
  else 0

theorem woaCxDemand_one {p : ℝ} (hp : p ≤ 1) : woaCxDemand p = 4 / 5 := by
  have h1 : min (4 / 5) (max (6 / 5 - 2 / 5 * p) (3 / 5 - 1 / 10 * p)) = (4 / 5 : ℝ) :=
    min_eq_left (le_max_of_le_left (by linarith))
  simp only [woaCxDemand, show p ≤ 10 by linarith, ↓reduceIte, h1]
  norm_num

theorem woaCxDemand_two {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    woaCxDemand p = 6 / 5 - 2 / 5 * p := by
  have h1 : max (6 / 5 - 2 / 5 * p) (3 / 5 - 1 / 10 * p) = 6 / 5 - 2 / 5 * p :=
    max_eq_left (by linarith)
  have h2 : min (4 / 5) (6 / 5 - 2 / 5 * p) = 6 / 5 - 2 / 5 * p := min_eq_right (by linarith)
  have h3 : max (6 / 5 - 2 / 5 * p) (1 / 5) = 6 / 5 - 2 / 5 * p := max_eq_left (by linarith)
  simp only [woaCxDemand, show p ≤ 10 by linarith, ↓reduceIte, h1, h2, h3]

theorem woaCxDemand_three {p : ℝ} (hp1 : 2 ≤ p) (hp2 : p ≤ 4) :
    woaCxDemand p = 3 / 5 - 1 / 10 * p := by
  have h1 : max (6 / 5 - 2 / 5 * p) (3 / 5 - 1 / 10 * p) = 3 / 5 - 1 / 10 * p :=
    max_eq_right (by linarith)
  have h2 : min (4 / 5) (3 / 5 - 1 / 10 * p) = 3 / 5 - 1 / 10 * p := min_eq_right (by linarith)
  have h3 : max (3 / 5 - 1 / 10 * p) (1 / 5) = 3 / 5 - 1 / 10 * p := max_eq_left (by linarith)
  simp only [woaCxDemand, show p ≤ 10 by linarith, ↓reduceIte, h1, h2, h3]

theorem woaCxDemand_four {p : ℝ} (hp1 : 4 ≤ p) (hp2 : p ≤ 10) : woaCxDemand p = 1 / 5 := by
  have h1 : max (6 / 5 - 2 / 5 * p) (3 / 5 - 1 / 10 * p) = 3 / 5 - 1 / 10 * p :=
    max_eq_right (by linarith)
  have h2 : min (4 / 5) (3 / 5 - 1 / 10 * p) = 3 / 5 - 1 / 10 * p := min_eq_right (by linarith)
  have h3 : max (3 / 5 - 1 / 10 * p) (1 / 5) = 1 / 5 := max_eq_right (by linarith)
  simp only [woaCxDemand, hp2, ↓reduceIte, h1, h2, h3]

theorem woaCxDemand_anti : Antitone woaCxDemand := by
  intro a b hab
  by_cases hb : b ≤ 10
  · simp only [woaCxDemand, hb, show a ≤ 10 by linarith, ↓reduceIte]
    exact max_le_max (min_le_min le_rfl (max_le_max (by linarith) (by linarith))) le_rfl
  · have hb0 : woaCxDemand b = 0 := by simp [woaCxDemand, hb]
    rw [hb0]
    unfold woaCxDemand
    split_ifs
    · exact le_trans (by norm_num) (le_max_right _ _)
    · exact le_rfl

theorem woaCxDemand_profit_lt {p : ℝ} (hp : p < 5) : (p - 0) * woaCxDemand p < 1 := by
  rw [sub_zero]
  rcases le_total p 1 with h1 | h1
  · rw [woaCxDemand_one h1]
    linarith
  rcases le_total p 2 with h2 | h2
  · rw [woaCxDemand_two h1 h2]
    nlinarith [sq_nonneg (p - 3 / 2)]
  rcases le_total p 4 with h4 | h4
  · rw [woaCxDemand_three h2 h4]
    nlinarith [sq_nonneg (p - 3)]
  · rw [woaCxDemand_four h4 (by linarith)]
    linarith

/-- The counterexample market as a `ContestSetting`: `pᶜ = 5`, `pᵐ = 10` (`Π̃ᵐ = 2`). -/
noncomputable def woaCxSetting : ContestSetting where
  D := woaCxDemand
  c := 0
  f := 1
  pc := 5
  pm := 10
  f_pos := one_pos
  c_nonneg := le_rfl
  D_nonneg := fun p => by
    unfold woaCxDemand
    split_ifs
    · exact le_trans (by norm_num) (le_max_right _ _)
    · exact le_rfl
  D_anti := woaCxDemand_anti
  root := by rw [woaCxDemand_four (by norm_num) (by norm_num)]; norm_num
  least := fun _ hp => woaCxDemand_profit_lt hp
  viable := by rw [woaCxDemand_four (by norm_num) (by norm_num)]; norm_num
  above := by
    intro p h1 h2
    rw [woaCxDemand_four (by linarith) h2]
    linarith

theorem woa_integral_affine {D : ℝ → ℝ} {a b α β : ℝ} (hab : a ≤ b)
    (h : ∀ p, a ≤ p → p ≤ b → D p = α + β * p) :
    ∫ p in a..b, D p = α * (b - a) + β * (b ^ 2 - a ^ 2) / 2 := by
  have hcongr : Set.EqOn D (fun p => α + β * p) (Set.uIcc a b) := by
    intro p hp
    rw [Set.uIcc_of_le hab] at hp
    exact h p hp.1 hp.2
  have hβ : IntervalIntegrable (fun p : ℝ => β * p) MeasureTheory.volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add
    intervalIntegrable_const hβ,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
    smul_eq_mul]
  ring

theorem woaCxDemand_integral_zero_ten : ∫ p in (0 : ℝ)..10, woaCxDemand p = 16 / 5 := by
  have hI : ∀ a b : ℝ, IntervalIntegrable woaCxDemand MeasureTheory.volume a b :=
    fun _ _ => woaCxDemand_anti.intervalIntegrable
  have i1 : ∫ p in (0 : ℝ)..1, woaCxDemand p = 4 / 5 := by
    rw [woa_integral_affine (α := 4 / 5) (β := 0) (by norm_num)
      (fun p _ hp => by rw [woaCxDemand_one hp]; ring)]
    norm_num
  have i2 : ∫ p in (1 : ℝ)..2, woaCxDemand p = 3 / 5 := by
    rw [woa_integral_affine (α := 6 / 5) (β := -(2 / 5)) (by norm_num)
      (fun p hp1 hp2 => by rw [woaCxDemand_two hp1 hp2]; ring)]
    norm_num
  have i3 : ∫ p in (2 : ℝ)..4, woaCxDemand p = 3 / 5 := by
    rw [woa_integral_affine (α := 3 / 5) (β := -(1 / 10)) (by norm_num)
      (fun p hp1 hp2 => by rw [woaCxDemand_three hp1 hp2]; ring)]
    norm_num
  have i4 : ∫ p in (4 : ℝ)..10, woaCxDemand p = 6 / 5 := by
    rw [woa_integral_affine (α := 1 / 5) (β := 0) (by norm_num)
      (fun p hp1 hp2 => by rw [woaCxDemand_four hp1 hp2]; ring)]
    norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 4) (hI 4 10),
    ← intervalIntegral.integral_add_adjacent_intervals (hI 0 2) (hI 2 4),
    ← intervalIntegral.integral_add_adjacent_intervals (hI 0 1) (hI 1 2), i1, i2, i3, i4]
  norm_num

theorem woaCxDemand_integral_five_ten : ∫ p in (5 : ℝ)..10, woaCxDemand p = 1 := by
  rw [woa_integral_affine (α := 1 / 5) (β := 0) (by norm_num)
    (fun p hp1 hp2 => by rw [woaCxDemand_four (by linarith) hp2]; ring)]
  norm_num

/-- **Claim** (Tirole, §8.1.3, pp. 312–313), counterexample to "welfare is lower than under
contestability". In `woaCxSetting` (`c = 0`, `f = 1`, choke price `10`, `pᶜ = 5`, monopoly
price `pᵐ = 10` with `Π̃ᵐ = 2`) the contestable welfare is `wᶜ = 1`, the war of attrition has
`w₁ = 1`, `w₂ = 6/5` and equilibrium hazard `x = r`, and `W = (16/15)/r > Wᶜ = 1/r`. Here
`∫₀^{pᶜ} D = 16/5 − 1 > 2f`, so the deadweight loss of contestable pricing exceeds `f`. -/
theorem claim_8_1_o_contest_counterexample {r : ℝ} (hr : 0 < r) :
    (∀ p, p * woaCxDemand p ≤ 10 * woaCxDemand 10) ∧
    contestWelfare woaCxDemand 0 1 10 5 = 1 ∧ contestWelfare woaCxDemand 0 1 10 10 = 1 ∧
    contestWelfare woaCxDemand 0 (2 * 1) 10 0 = 6 / 5 ∧
    woaHazard (-1) ((10 - 0) * woaCxDemand 10 - 1) r = r ∧
    woaSettingWelfare woaCxSetting 10 r = 16 / 15 / r ∧
    contestWelfare woaCxDemand 0 1 10 5 / r < woaSettingWelfare woaCxSetting 10 r := by
  have hD10 : woaCxDemand 10 = 1 / 5 := woaCxDemand_four (by norm_num) le_rfl
  have hD5 : woaCxDemand 5 = 1 / 5 := woaCxDemand_four (by norm_num) (by norm_num)
  have hc : contestWelfare woaCxDemand 0 1 10 5 = 1 := by
    unfold contestWelfare
    rw [woaCxDemand_integral_five_ten, hD5]
    norm_num
  have h1 : contestWelfare woaCxDemand 0 1 10 10 = 1 := by
    unfold contestWelfare
    rw [hD10]
    simp only [intervalIntegral.integral_same]
    norm_num
  have h2 : contestWelfare woaCxDemand 0 (2 * 1) 10 0 = 6 / 5 := by
    unfold contestWelfare
    rw [woaCxDemand_integral_zero_ten]
    norm_num
  have hx : woaHazard (-1) ((10 - 0) * woaCxDemand 10 - 1) r = r := by
    unfold woaHazard
    rw [hD10]
    ring
  have hW : woaSettingWelfare woaCxSetting 10 r = 16 / 15 / r := by
    change woaWelfare (woaHazard (-1) ((10 - 0) * woaCxDemand 10 - 1) r) r
      (contestWelfare woaCxDemand 0 1 10 10) (contestWelfare woaCxDemand 0 (2 * 1) 10 0) = _
    rw [hx, h1, h2, woaWelfare_eq hr.le hr]
    field_simp
    ring
  refine ⟨fun p => ?_, hc, h1, h2, hx, hW, ?_⟩
  · rw [hD10]
    by_cases hp : p ≤ 10
    · rcases lt_or_ge p 4 with h4 | h4
      · linarith [woaCxDemand_profit_lt (p := p) (by linarith)]
      · rw [woaCxDemand_four h4 hp]
        linarith
    · simp only [woaCxDemand, hp, ↓reduceIte]
      norm_num
  · rw [hc, hW]
    exact div_lt_div_of_pos_right (by norm_num) hr

/-- **Claim** (Tirole, §8.1.3, p. 312), conclusion (3′) "welfare is lower than under
contestability", as printed for every fixed-cost market: false (`woaCxSetting`, `r = 1`). -/
theorem claim_8_1_o_contest_printed_false :
    ¬ ∀ (S : ContestSetting) (B r : ℝ), 0 < r →
      woaSettingWelfare S B r ≤ contestWelfare S.D S.c S.f B S.pc / r := by
  intro h
  have h1 := h woaCxSetting 10 1 one_pos
  have h2 := (claim_8_1_o_contest_counterexample (r := 1) one_pos).2.2.2.2.2.2
  exact absurd h1 (not_le.mpr h2)

/-- **Claim** (Tirole, §8.1.3, p. 312), conclusion (3′): the price is first competitive (`c`)
and then the monopoly price, while the contestable price `pᶜ` lies strictly between
(`figure_8_2`); the monopoly phase never beats the contestable allocation
(`w₁ ≤ wᶜ`); the duopoly phase duplicates the fixed cost. -/
theorem claim_8_1_n_conclusion_3 (S : ContestSetting) (B : ℝ) :
    S.c < S.pc ∧ S.pc < S.pm ∧
    contestWelfare S.D S.c S.f B S.pm ≤ contestWelfare S.D S.c S.f B S.pc ∧
    contestWelfare S.D S.c (2 * S.f) B S.c = contestWelfare S.D S.c S.f B S.c - S.f := by
  refine ⟨S.c_lt_pc, S.pc_lt_pm, claim_8_1_g_efficient S B S.viable.le, ?_⟩
  unfold contestWelfare
  ring

theorem woa_ex82_integral {a : ℝ} (ha : a ≤ 1) :
    ∫ p in a..1, ex82Demand p = (1 - a) ^ 2 / 2 := by
  rw [woa_integral_affine (α := 1) (β := -1) ha
    (fun p _ hp => by rw [ex82Demand_of_le hp]; ring)]
  ring

/-- **Exercise 8.2(iii)** (Tirole, p. 312; answer pp. 352–353). For `C(q) = f = 3/16`,
`D(p) = 1 − p`: the monopoly flow profit is `Π̃ᵐ = max p(1 − p) = 1/4`; the symmetric
equilibrium of the war of attrition has exit hazard `x = 3r`, from the indifference
`x(1/4 − 3/16)/r = 3/16`; instantaneous welfare is `w₂ = 1/2 − 2(3/16) = 1/8` with two firms
and `w₁ = 1/8 + (1/4 − 3/16) = 3/16` with one; the duopoly ends at Poisson rate `2x`
(`claim_8_1_n_conclusion_1`), and expected intertemporal welfare is
`W = ∫₀^∞ [e^{−2xt} w₂ + (1 − e^{−2xt}) w₁] e^{−rt} dt = (2x/(2x + r)) w₁/r + (r/(2x + r)) w₂/r
= (5/28)/r < Wᶜ = (9/32)/r` (`exercise_8_2_ii`); indeed `w₁, w₂ < wᶜ = 9/32`. -/
theorem exercise_8_2_iii {r : ℝ} (hr : 0 < r) :
    (∀ p, p * ex82Demand p ≤ 1 / 4) ∧ (1 / 2) * ex82Demand (1 / 2) = 1 / 4 ∧
    (∀ x, IsWoaSymmetricEqm (-(3 / 16)) (1 / 4 - 3 / 16) r x ↔ x = 3 * r) ∧
    3 * r * ((1 / 4 - 3 / 16) / r) = 3 / 16 ∧
    contestWelfare ex82Demand 0 (2 * (3 / 16)) 1 0 = 1 / 8 ∧
    contestWelfare ex82Demand 0 (3 / 16) 1 (1 / 2) = 3 / 16 ∧
    woaWelfare (3 * r) r (3 / 16) (1 / 8) =
      2 * (3 * r) / (2 * (3 * r) + r) * (3 / 16 / r) + r / (2 * (3 * r) + r) * (1 / 8 / r) ∧
    woaWelfare (3 * r) r (3 / 16) (1 / 8) = 5 / 28 / r ∧
    woaSettingWelfare ex82Setting 1 r = 5 / 28 / r ∧
    contestWelfare ex82Demand 0 (3 / 16) 1 (1 / 4) / r = 9 / 32 / r ∧
    5 / 28 / r < 9 / 32 / r ∧ (1 / 8 : ℝ) < 9 / 32 ∧ (3 / 16 : ℝ) < 9 / 32 := by
  have hhalf : ex82Demand (1 / 2) = 1 / 2 := by rw [ex82Demand_of_le (by norm_num)]; norm_num
  have hhaz : woaHazard (-(3 / 16)) (1 / 4 - 3 / 16) r = 3 * r := by
    unfold woaHazard
    ring
  have hw2 : contestWelfare ex82Demand 0 (2 * (3 / 16)) 1 0 = 1 / 8 := by
    unfold contestWelfare
    rw [woa_ex82_integral (by norm_num)]
    norm_num
  have hw1 : contestWelfare ex82Demand 0 (3 / 16) 1 (1 / 2) = 3 / 16 := by
    unfold contestWelfare
    rw [woa_ex82_integral (by norm_num), hhalf]
    norm_num
  have hwc : contestWelfare ex82Demand 0 (3 / 16) 1 (1 / 4) = 9 / 32 := by
    unfold contestWelfare
    rw [woa_ex82_integral (by norm_num), ex82Demand_of_le (by norm_num)]
    norm_num
  have hW : woaWelfare (3 * r) r (3 / 16) (1 / 8) = 5 / 28 / r := by
    rw [woaWelfare_eq (by linarith) hr]
    field_simp
    ring
  refine ⟨ex82_gross_le, by rw [hhalf]; norm_num, fun x => ?_, by field_simp; ring, hw2, hw1,
    woaWelfare_eq (by linarith) hr _ _, hW, ?_, by rw [hwc], ?_, by norm_num, by norm_num⟩
  · rw [claim_8_1_m (by norm_num) (by norm_num) hr, hhaz]
  · change woaWelfare (woaHazard (-(3 / 16)) ((1 / 2 - 0) * ex82Demand (1 / 2) - 3 / 16) r) r
      (contestWelfare ex82Demand 0 (3 / 16) 1 (1 / 2))
      (contestWelfare ex82Demand 0 (2 * (3 / 16)) 1 0) = _
    rw [hhalf, show ((1 / 2 - 0) * (1 / 2) - 3 / 16 : ℝ) = 1 / 4 - 3 / 16 by norm_num, hhaz,
      hw1, hw2, hW]
  · exact div_lt_div_of_pos_right (by norm_num) hr

/-! ## Rent dissipation -/

/-- **Footnote 15** (Tirole, p. 313). In the war of attrition the expenditure on obtaining the
monopoly position is the duopoly losses: with both firms exiting at the equilibrium hazard
`x = r f/m`, the expected discounted industry losses before the first exit,
`∫₀^∞ e^{−2xt}(2f)e^{−rt} dt`, equal the expected discounted value of the prize,
`∫₀^∞ 2x e^{−2xτ} e^{−rτ}(m/r) dτ`; both are `2f/(2x + r)`. -/
theorem footnote_8_15 {f m r x : ℝ} (hf : 0 < f) (hm : 0 < m) (hr : 0 < r)
    (hx : x = woaHazard (-f) m r) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(2 * x) * t) * (2 * f) * Real.exp (-r * t) =
      2 * f / (2 * x + r) ∧
    ∫ τ in Set.Ioi (0 : ℝ), 2 * x * Real.exp (-(2 * x) * τ) * (Real.exp (-r * τ) * (m / r)) =
      2 * f / (2 * x + r) := by
  have hxpos : 0 < x := hx ▸ woaHazard_pos (by linarith) hm hr
  have hxm : x * m = f * r := by
    rw [hx]
    unfold woaHazard
    field_simp
  have e : ∀ t : ℝ, Real.exp (-(2 * x) * t) * Real.exp (-r * t) =
      Real.exp (-(2 * x + r) * t) := by
    intro t
    rw [← Real.exp_add]
    ring_nf
  have h1 : (fun t => Real.exp (-(2 * x) * t) * (2 * f) * Real.exp (-r * t)) =
      fun t => 2 * f * Real.exp (-(2 * x + r) * t) := by
    funext t
    rw [← e t]
    ring
  have h2 : (fun τ => 2 * x * Real.exp (-(2 * x) * τ) * (Real.exp (-r * τ) * (m / r))) =
      fun τ => 2 * x * m / r * Real.exp (-(2 * x + r) * τ) := by
    funext τ
    rw [← e τ]
    ring
  have h3 : 0 < 2 * x + r := by linarith
  rw [h1, h2, woa_integral_exp (by linarith), woa_integral_exp (by linarith)]
  simp only [mul_zero, Real.exp_zero]
  refine ⟨by field_simp, ?_⟩
  field_simp
  linear_combination hxm

/-- **Claim** (Tirole, §8.1.3, p. 313), rent dissipation: both the contestable allocation and
the war-of-attrition equilibrium drive industry profit to zero: the contestable firm earns
`(pᶜ − c)D(pᶜ) − f = 0`, and in the war of attrition each firm's equilibrium value, hence
expected industry profit, is `0`. -/
theorem claim_8_1_o (S : ContestSetting) {r : ℝ} (hr : 0 < r) :
    (S.pc - S.c) * S.D S.pc - S.f = 0 ∧
    2 * woaMixedPayoff (-S.f) ((S.pm - S.c) * S.D S.pm - S.f) r
      (woaHazard (-S.f) ((S.pm - S.c) * S.D S.pm - S.f) r)
      (woaHazard (-S.f) ((S.pm - S.c) * S.D S.pm - S.f) r) = 0 := by
  refine ⟨by rw [S.root]; ring, ?_⟩
  rw [(claim_8_1_m_indifferent (by linarith [S.f_pos]) (woaSetting_m_pos S) hr).2.2]
  ring

/-! ## Whinston's exit biases -/

/-- Whinston's example (Tirole, §8.1.3, p. 313): two consumers with unit demands and
valuations `v₁`, `v₂`, marginal cost `c = 0`; the number of buyers at price `p`. -/
noncomputable def whinstonBuyers (v₁ v₂ p : ℝ) : ℝ :=
  (if p ≤ v₁ then 1 else 0) + (if p ≤ v₂ then 1 else 0)

/-- Social welfare per unit of time gross of fixed cost, `w(p)`, in Whinston's example: the
valuations of the consumers who buy at price `p` (`c = 0`; Tirole, p. 313). -/
noncomputable def whinstonWelfare (v₁ v₂ p : ℝ) : ℝ :=
  (if p ≤ v₁ then v₁ else 0) + (if p ≤ v₂ then v₂ else 0)

/-- **Claim** (Tirole, §8.1.3, p. 313), the business-stealing effect. With equal valuations
`v > 0` the monopolist charges `v`, sells to both consumers (flow profit `Π̃ᵐ = 2v`; the book
prints `v`, `claim_8_1_p_printed`) and introduces no distortion: `w(c) − w(pᵐ) = 0 < f`. A
single firm is socially optimal at every date, and the war of attrition, which keeps two firms
for a while, has strictly lower welfare than one firm forever: too little exit. -/
theorem claim_8_1_p {v f r : ℝ} (hv : 0 < v) (hf : 0 < f) (hr : 0 < r) :
    (∀ p, p * whinstonBuyers v v p ≤ v * whinstonBuyers v v v) ∧
    v * whinstonBuyers v v v = 2 * v ∧
    whinstonWelfare v v 0 - whinstonWelfare v v v = 0 ∧
    whinstonWelfare v v 0 - whinstonWelfare v v v < f ∧
    whinstonWelfare v v 0 - 2 * f < whinstonWelfare v v v - f ∧
    ∀ x, 0 ≤ x → woaWelfare x r (whinstonWelfare v v v - f) (whinstonWelfare v v 0 - 2 * f) <
      (whinstonWelfare v v v - f) / r := by
  have hb : whinstonBuyers v v v = 2 := by simp [whinstonBuyers]; norm_num
  have hw0 : whinstonWelfare v v 0 = 2 * v := by simp [whinstonWelfare, hv.le]; ring
  have hwv : whinstonWelfare v v v = 2 * v := by simp [whinstonWelfare]; ring
  refine ⟨fun p => ?_, by rw [hb]; ring, by rw [hw0, hwv]; ring, by rw [hw0, hwv]; linarith,
    by rw [hw0, hwv]; linarith, fun x hx => woaWelfare_lt_one hx hr (by rw [hw0, hwv]; linarith)⟩
  rw [hb]
  by_cases hp : p ≤ v
  · simp only [whinstonBuyers, hp, ↓reduceIte]
    linarith
  · simp only [whinstonBuyers, hp, ↓reduceIte]
    linarith

/-- **Claim** (Tirole, §8.1.3, p. 313), as printed: "the flow monopoly profit is then
`Π̃ᵐ = v`" is false for two unit-demand consumers of valuation `v > 0`: it is `2v`. -/
theorem claim_8_1_p_printed {v : ℝ} (hv : 0 < v) : v * whinstonBuyers v v v ≠ v := by
  simp only [whinstonBuyers, le_refl, ↓reduceIte]
  intro h
  linarith

/-- **Claim** (Tirole, §8.1.3, p. 313), imperfect appropriability of consumer surplus. With
`0 < v₁` and `v₂ > 2v₁` the monopolist charges `v₂` (flow profit `v₂ > 2v₁`, the revenue from
charging `v₁`); `w(c) − w(pᵐ) = (v₁ + v₂) − v₂ = v₁`; if `f < v₁` competition is valuable
(`w(c) − 2f > w(pᵐ) − f`), so there is socially too much exit: keeping both firms forever
beats the war of attrition (a second-best planner prevents any exit). -/
theorem claim_8_1_q {v₁ v₂ f r : ℝ} (hv₁ : 0 < v₁) (h12 : 2 * v₁ < v₂) (hfv : f < v₁)
    (hr : 0 < r) :
    (∀ p, p * whinstonBuyers v₁ v₂ p ≤ v₂ * whinstonBuyers v₁ v₂ v₂) ∧
    v₂ * whinstonBuyers v₁ v₂ v₂ = v₂ ∧ v₁ * whinstonBuyers v₁ v₂ v₁ = 2 * v₁ ∧
    whinstonWelfare v₁ v₂ 0 - whinstonWelfare v₁ v₂ v₂ = v₁ ∧
    whinstonWelfare v₁ v₂ v₂ - f < whinstonWelfare v₁ v₂ 0 - 2 * f ∧
    ∀ x, 0 < x →
      woaWelfare x r (whinstonWelfare v₁ v₂ v₂ - f) (whinstonWelfare v₁ v₂ 0 - 2 * f) <
        (whinstonWelfare v₁ v₂ 0 - 2 * f) / r := by
  have hlt : ¬ v₂ ≤ v₁ := by linarith
  have hb2 : whinstonBuyers v₁ v₂ v₂ = 1 := by simp [whinstonBuyers, hlt]
  have hb1 : whinstonBuyers v₁ v₂ v₁ = 2 := by
    simp [whinstonBuyers, show v₁ ≤ v₂ by linarith]
    norm_num
  have hw0 : whinstonWelfare v₁ v₂ 0 = v₁ + v₂ := by
    simp [whinstonWelfare, hv₁.le, show (0 : ℝ) ≤ v₂ by linarith]
  have hw2 : whinstonWelfare v₁ v₂ v₂ = v₂ := by simp [whinstonWelfare, hlt]
  refine ⟨fun p => ?_, by rw [hb2]; ring, by rw [hb1]; ring, by rw [hw0, hw2]; ring,
    by rw [hw0, hw2]; linarith, fun x hx => woaWelfare_lt_two hx hr (by rw [hw0, hw2]; linarith)⟩
  rw [hb2]
  by_cases hp1 : p ≤ v₁
  · simp only [whinstonBuyers, hp1, show p ≤ v₂ by linarith, ↓reduceIte]
    linarith
  · by_cases hp2 : p ≤ v₂
    · simp only [whinstonBuyers, hp1, hp2, ↓reduceIte]
      linarith
    · simp only [whinstonBuyers, hp1, hp2, ↓reduceIte]
      linarith

/-- **Footnote 16** (Tirole, p. 313). In the second example `Π̃ᵐ = v₂ > 2v₁ > 2f` (using
`f < v₁`); with Bertrand competition the duopoly price is the marginal cost `0`, at which each
active firm makes `−f < 0` whatever it sells, while a monopolist makes `v₂ − f > 0`: `f > 0`
makes the market a natural monopoly. -/
theorem footnote_8_16 {v₁ v₂ f : ℝ} (h12 : 2 * v₁ < v₂) (hf : 0 < f) (hfv : f < v₁) :
    2 * v₁ < v₂ ∧ 2 * f < 2 * v₁ ∧ (∀ q : ℝ, 0 * q - f < 0) ∧ 0 < v₂ - f := by
  refine ⟨h12, by linarith, fun q => by linarith, by linarith⟩

/-- Expected duration of the duopoly phase when both firms exit at hazard `x > 0`:
`∫₀^∞ e^{−2xt} dt = 1/(2x)`. -/
theorem woa_duopoly_duration {x : ℝ} (hx : 0 < x) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(2 * x) * t) = 1 / (2 * x) := by
  have h := woa_integral_exp (a := -(2 * x)) (by linarith) 0 1
  simp only [one_mul, mul_zero, Real.exp_zero] at h
  rw [h]
  field_simp

/-- **Claim** (Tirole, §8.1.3, p. 313), tacit collusion. If the duopolists collude on `pᵐ`, each
earns `Π̃ᵐ/2 − f < 0` while both are in; the symmetric equilibrium hazard `x'` solves
`(f − Π̃ᵐ/2) = x'(Π̃ᵐ − f)/r`, i.e. `x' = r(f − Π̃ᵐ/2)/(Π̃ᵐ − f) < x = r f/(Π̃ᵐ − f)`: firms exit
more slowly and the duopoly phase, whose expected length is `1/(2x')`, lasts longer — although a
single firm is socially better (the price is `pᵐ` either way and a second firm only
duplicates `f`): too little exit. -/
theorem claim_8_1_r {f prm r : ℝ} (hprm : 0 < prm) (hcol : prm / 2 < f) (hfm : f < prm)
    (hr : 0 < r) :
    (∀ x, IsWoaSymmetricEqm (prm / 2 - f) (prm - f) r x ↔
      x = r * (f - prm / 2) / (prm - f)) ∧
    f - prm / 2 = r * (f - prm / 2) / (prm - f) * (prm - f) / r ∧
    r * (f - prm / 2) / (prm - f) < r * f / (prm - f) ∧
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(2 * (r * f / (prm - f))) * t) <
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(2 * (r * (f - prm / 2) / (prm - f))) * t) ∧
    prm - 2 * f < prm - f := by
  have hm : 0 < prm - f := by linarith
  have hx' : 0 < r * (f - prm / 2) / (prm - f) := div_pos (mul_pos hr (by linarith)) hm
  have hlt : r * (f - prm / 2) / (prm - f) < r * f / (prm - f) :=
    div_lt_div_of_pos_right (by nlinarith) hm
  refine ⟨fun x => ?_, by field_simp, hlt, ?_, by linarith⟩
  · rw [claim_8_1_m (by linarith) hm hr]
    unfold woaHazard
    constructor <;> intro h <;> rw [h] <;> ring
  · rw [woa_duopoly_duration (lt_trans hx' hlt), woa_duopoly_duration hx']
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-! ## Ghemawat–Nalebuff: exit in a declining industry (footnote 18) -/

/-- The Ghemawat–Nalebuff model of footnote 18 (Tirole, p. 314): inverse demand `P(K, t)` at
industry capacity `K` and date `t`, strictly decreasing in `K` and in `t` (a declining
industry) and continuous in `t`; maintenance-cum-production cost `c` per unit of capacity;
capacities `K₁ > K₂ > 0`, exit lumpy (capacity jumps to `0`); interest rate `r > 0`. The dates
`t₁`, `t₂` solve `P(Kᵢ, tᵢ*) = c` and `tHat ≥ 0` solves `P(K₁ + K₂, t̂) = c`. -/
structure GNSetting where
  /-- Inverse demand `P(K, t)`. -/
  P : ℝ → ℝ → ℝ
  /-- Unit cost of capacity. -/
  c : ℝ
  /-- Capacity of the big firm. -/
  K₁ : ℝ
  /-- Capacity of the small firm. -/
  K₂ : ℝ
  /-- Interest rate. -/
  r : ℝ
  /-- `t₁*`: the big firm's monopoly break-even date. -/
  t₁ : ℝ
  /-- `t₂*`: the small firm's monopoly break-even date. -/
  t₂ : ℝ
  /-- The duopoly break-even date. -/
  tHat : ℝ
  K₂_pos : 0 < K₂
  K₂_lt_K₁ : K₂ < K₁
  r_pos : 0 < r
  anti_K : ∀ t, StrictAnti fun K => P K t
  anti_t : ∀ K, StrictAnti (P K)
  cont_t : ∀ K, Continuous (P K)
  def_t₁ : P K₁ t₁ = c
  def_t₂ : P K₂ t₂ = c
  def_tHat : P (K₁ + K₂) tHat = c
  tHat_nonneg : 0 ≤ tHat

/-- Discounted payoff of a firm that exits at `s` while its rival exits at `s'`: the duopoly
flow `duo` until the first exit, then the monopoly flow `mono` until its own exit. -/
noncomputable def gnPayoff (duo mono : ℝ → ℝ) (r s s' : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..min s s', duo t * Real.exp (-r * t)) +
    ∫ t in min s s'..s, mono t * Real.exp (-r * t)

/-- An example: `P(K, t) = 10 − K − t`, `c = 0`, `K₁ = 2`, `K₂ = 1`: `t₁* = 8`, `t₂* = 9`,
`t̂ = 7`. -/
noncomputable def gnExample : GNSetting where
  P := fun K t => 10 - K - t
  c := 0
  K₁ := 2
  K₂ := 1
  r := 1
  t₁ := 8
  t₂ := 9
  tHat := 7
  K₂_pos := one_pos
  K₂_lt_K₁ := by norm_num
  r_pos := one_pos
  anti_K := fun t a b hab => by simp only; linarith
  anti_t := fun K a b hab => by simp only; linarith
  cont_t := fun K => by fun_prop
  def_t₁ := by norm_num
  def_t₂ := by norm_num
  def_tHat := by norm_num
  tHat_nonneg := by norm_num

theorem gn_integral_le {g : ℝ → ℝ} (hg : Continuous g) {u a s : ℝ} (hus : u ≤ s)
    (hpos : ∀ t, u ≤ t → t ≤ a → 0 ≤ g t) (hneg : ∀ t, a ≤ t → g t ≤ 0) :
    ∫ t in u..s, g t ≤ ∫ t in u..a, g t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := a) (hg.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _)]
  rcases le_total a s with has | hsa
  · have : ∫ t in a..s, g t ≤ ∫ _ in a..s, (0 : ℝ) :=
      intervalIntegral.integral_mono_on has (hg.intervalIntegrable _ _) intervalIntegrable_const
        (fun t ht => hneg t ht.1)
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at this
    linarith
  · rw [intervalIntegral.integral_symm s a]
    have : 0 ≤ ∫ t in s..a, g t :=
      intervalIntegral.integral_nonneg hsa (fun t ht => hpos t (le_trans hus ht.1) ht.2)
    linarith

namespace GNSetting

variable (S : GNSetting)

theorem K₁_pos : 0 < S.K₁ := lt_trans S.K₂_pos S.K₂_lt_K₁

/-- **Footnote 18** (Tirole, p. 314): if `K₁ > K₂` then `t₁* < t₂*` (the big firm would exit
earlier in a monopoly situation), and the duopoly break-even date comes first, `t̂ < t₁*`. -/
theorem footnote_8_18_order : S.t₁ < S.t₂ ∧ S.tHat < S.t₁ := by
  constructor
  · have h : S.P S.K₁ S.t₂ < S.P S.K₂ S.t₂ := S.anti_K S.t₂ S.K₂_lt_K₁
    rw [S.def_t₂, ← S.def_t₁] at h
    by_contra hc
    push Not at hc
    have := (S.anti_t S.K₁).antitone hc
    linarith
  · have h : S.P (S.K₁ + S.K₂) S.t₁ < S.P S.K₁ S.t₁ :=
      S.anti_K S.t₁ (by linarith [S.K₂_pos])
    rw [S.def_t₁, ← S.def_tHat] at h
    by_contra hc
    push Not at hc
    have := (S.anti_t (S.K₁ + S.K₂)).antitone hc
    linarith

/-- **Footnote 18** (Tirole, p. 314), the hint: after `t₁*` exiting is a dominant strategy for
the big firm: its flow profit `[P(K₁ + K, t) − c]K₁` is negative whatever capacity `K ≥ 0` the
rival keeps. -/
theorem footnote_8_18_dominant {t K : ℝ} (ht : S.t₁ < t) (hK : 0 ≤ K) :
    (S.P (S.K₁ + K) t - S.c) * S.K₁ < 0 := by
  have h1 : S.P (S.K₁ + K) t ≤ S.P S.K₁ t := (S.anti_K t).antitone (by linarith)
  have h2 : S.P S.K₁ t < S.P S.K₁ S.t₁ := S.anti_t S.K₁ ht
  rw [S.def_t₁] at h2
  exact mul_neg_of_neg_of_pos (by linarith) S.K₁_pos

/-- Firm `i`'s duopoly flow profit `[P(K₁ + K₂, t) − c]Kᵢ`. -/
def duoFlow (K : ℝ) (t : ℝ) : ℝ := (S.P (S.K₁ + S.K₂) t - S.c) * K

/-- A firm's monopoly flow profit `[P(K, t) − c]K`. -/
def monoFlow (K : ℝ) (t : ℝ) : ℝ := (S.P K t - S.c) * K

theorem cont_disc (K K' : ℝ) :
    Continuous fun t => (S.P K' t - S.c) * K * Real.exp (-S.r * t) :=
  (((S.cont_t K').sub continuous_const).mul continuous_const).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))

/-- **Claim** (Tirole, §8.1.3, p. 314, and footnote 18), Ghemawat–Nalebuff: the big firm exits
first, at `t̂ < t₁*` where the duopoly flow profit turns negative (`P(K₁ + K₂, t̂) = c`), and the
small firm stays until `t₂*`. This profile of exit dates is a Nash equilibrium in exit dates:
no firm gains by exiting at any other date `s ≥ 0`. No real war of attrition takes place on
the equilibrium path. -/
theorem claim_8_1_t :
    (∀ s, 0 ≤ s → gnPayoff (S.duoFlow S.K₁) (S.monoFlow S.K₁) S.r s S.t₂ ≤
      gnPayoff (S.duoFlow S.K₁) (S.monoFlow S.K₁) S.r S.tHat S.t₂) ∧
    (∀ s, 0 ≤ s → gnPayoff (S.duoFlow S.K₂) (S.monoFlow S.K₂) S.r s S.tHat ≤
      gnPayoff (S.duoFlow S.K₂) (S.monoFlow S.K₂) S.r S.t₂ S.tHat) := by
  obtain ⟨h12, hh1⟩ := S.footnote_8_18_order
  have hexp : ∀ t, 0 < Real.exp (-S.r * t) := fun t => Real.exp_pos _
  -- sign of the duopoly flow
  have duo_pos : ∀ K, 0 < K → ∀ t, t ≤ S.tHat → 0 ≤ S.duoFlow K t * Real.exp (-S.r * t) := by
    intro K hK t ht
    have : S.c ≤ S.P (S.K₁ + S.K₂) t := S.def_tHat ▸ (S.anti_t _).antitone ht
    exact mul_nonneg (mul_nonneg (by linarith) hK.le) (hexp t).le
  have duo_neg : ∀ K, 0 < K → ∀ t, S.tHat ≤ t → S.duoFlow K t * Real.exp (-S.r * t) ≤ 0 := by
    intro K hK t ht
    have : S.P (S.K₁ + S.K₂) t ≤ S.c := S.def_tHat ▸ (S.anti_t _).antitone ht
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) hK.le) (hexp t).le
  have hd1 := S.cont_disc S.K₁ (S.K₁ + S.K₂)
  have hd2 := S.cont_disc S.K₂ (S.K₁ + S.K₂)
  have hm1 := S.cont_disc S.K₁ S.K₁
  have hm2 := S.cont_disc S.K₂ S.K₂
  have hK₁ := S.K₁_pos
  have hK₂ := S.K₂_pos
  constructor
  · intro s hs
    have hR : gnPayoff (S.duoFlow S.K₁) (S.monoFlow S.K₁) S.r S.tHat S.t₂ =
        ∫ t in (0 : ℝ)..S.tHat, S.duoFlow S.K₁ t * Real.exp (-S.r * t) := by
      unfold gnPayoff
      rw [min_eq_left (by linarith), intervalIntegral.integral_same, add_zero]
    rw [hR]
    have key : ∫ t in (0 : ℝ)..min s S.t₂, S.duoFlow S.K₁ t * Real.exp (-S.r * t) ≤
        ∫ t in (0 : ℝ)..S.tHat, S.duoFlow S.K₁ t * Real.exp (-S.r * t) :=
      gn_integral_le hd1 (le_min hs (by linarith [S.tHat_nonneg]))
        (fun t _ ht => duo_pos _ hK₁ t ht) (duo_neg _ hK₁)
    unfold gnPayoff
    rcases le_total s S.t₂ with hst | hst
    · rw [min_eq_left hst, intervalIntegral.integral_same, add_zero]
      rw [min_eq_left hst] at key
      exact key
    · rw [min_eq_right hst]
      have : ∫ t in S.t₂..s, S.monoFlow S.K₁ t * Real.exp (-S.r * t) ≤
          ∫ _ in S.t₂..s, (0 : ℝ) := by
        refine intervalIntegral.integral_mono_on hst (hm1.intervalIntegrable _ _)
          intervalIntegrable_const (fun t ht => ?_)
        have : S.P S.K₁ t ≤ S.c := S.def_t₁ ▸ (S.anti_t _).antitone (by linarith [ht.1])
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) hK₁.le) (hexp t).le
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at this
      rw [min_eq_right hst] at key
      linarith
  · intro s hs
    have mono_pos : ∀ t, t ≤ S.t₂ → 0 ≤ S.monoFlow S.K₂ t * Real.exp (-S.r * t) := by
      intro t ht
      have : S.c ≤ S.P S.K₂ t := S.def_t₂ ▸ (S.anti_t _).antitone ht
      exact mul_nonneg (mul_nonneg (by linarith) hK₂.le) (hexp t).le
    have mono_neg : ∀ t, S.t₂ ≤ t → S.monoFlow S.K₂ t * Real.exp (-S.r * t) ≤ 0 := by
      intro t ht
      have : S.P S.K₂ t ≤ S.c := S.def_t₂ ▸ (S.anti_t _).antitone ht
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hK₂.le) (hexp t).le
    unfold gnPayoff
    rw [min_eq_right (show S.tHat ≤ S.t₂ by linarith)]
    rcases le_total s S.tHat with hsh | hsh
    · rw [min_eq_left hsh, intervalIntegral.integral_same, add_zero]
      have k1 : ∫ t in (0 : ℝ)..s, S.duoFlow S.K₂ t * Real.exp (-S.r * t) ≤
          ∫ t in (0 : ℝ)..S.tHat, S.duoFlow S.K₂ t * Real.exp (-S.r * t) :=
        gn_integral_le hd2 hs (fun t _ ht => duo_pos _ hK₂ t ht) (duo_neg _ hK₂)
      have k2 : 0 ≤ ∫ t in S.tHat..S.t₂, S.monoFlow S.K₂ t * Real.exp (-S.r * t) :=
        intervalIntegral.integral_nonneg (by linarith) (fun t ht => mono_pos t ht.2)
      linarith
    · rw [min_eq_right hsh]
      have k : ∫ t in S.tHat..s, S.monoFlow S.K₂ t * Real.exp (-S.r * t) ≤
          ∫ t in S.tHat..S.t₂, S.monoFlow S.K₂ t * Real.exp (-S.r * t) :=
        gn_integral_le hm2 hsh (fun t _ ht => mono_pos t ht) mono_neg
      linarith

end GNSetting

/-- **Footnote 18** (Tirole, p. 314), existence of the big firm's exit date: if the duopoly is
viable at date `0` (`P(K₁ + K₂, 0) ≥ c`) and `P(K₁ + K₂, ·)` is continuous with
`P(K₁ + K₂, t₁*) ≤ c`, `t₁* ≥ 0`, some `t̂ ∈ [0, t₁*]` has `P(K₁ + K₂, t̂) = c`. -/
theorem footnote_8_18_exists {Q : ℝ → ℝ} {c t₁ : ℝ} (hQ : Continuous Q) (h0 : c ≤ Q 0)
    (h1 : Q t₁ ≤ c) (ht₁ : 0 ≤ t₁) : ∃ t ∈ Set.Icc 0 t₁, Q t = c := by
  have := intermediate_value_Icc' ht₁ hQ.continuousOn
  exact this ⟨h1, h0⟩

/-- **Footnote 20** (Tirole, p. 314), the precise step of the heuristic: if the static reaction
function `R(K, t)` is nonincreasing in the rival's capacity (strategic substitutes) and
strictly decreasing in `t`, the symmetric static Nash capacity `K*(t) = R(K*(t), t)` is
strictly decreasing in `t`. -/
theorem footnote_8_20 {R : ℝ → ℝ → ℝ} {Kstar : ℝ → ℝ} (hfix : ∀ t, Kstar t = R (Kstar t) t)
    (hRK : ∀ t, Antitone fun K => R K t) (hRt : ∀ K, StrictAnti (R K)) : StrictAnti Kstar := by
  intro t t' htt'
  by_contra h
  push Not at h
  have h1 : R (Kstar t') t' < R (Kstar t') t := hRt _ htt'
  have h2 : R (Kstar t') t ≤ R (Kstar t) t := hRK t h
  have e1 := hfix t
  have e2 := hfix t'
  linarith

/-- The hypotheses of `footnote_8_20` hold for linear Cournot with declining demand
`P = (a − t) − K`, zero cost: `R(K, t) = (a − t − K)/2`, `K*(t) = (a − t)/3`. -/
theorem footnote_8_20_example (a : ℝ) :
    (∀ t, (a - t) / 3 = (a - t - (a - t) / 3) / 2) ∧
    (∀ t, Antitone fun K : ℝ => (a - t - K) / 2) ∧
    (∀ K : ℝ, StrictAnti fun t : ℝ => (a - t - K) / 2) := by
  refine ⟨fun t => by ring, fun t x y hxy => by simp only; linarith,
    fun K x y hxy => by simp only; linarith⟩

end TIO.EntryAccommodationExit
