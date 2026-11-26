/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOEntryAccommodationExit.WarOfAttrition
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Darwinian selection in a war of attrition

Tirole, §9.9 (pp. 380-383), equation (9.19), Figure 9.3, footnotes 57-66.

* **The model** (pp. 380-381). `SelModel` (`Πᵈ`, `Πᵐ > Πᵈ > 0`, `r > 0`; instance
  `selExample`); the loser's and winner's values `selV1`, `selV2` as integrals (`claim_9_9_a`,
  reusing Chapter 8's `woaLose`, `woaWin`). The rival's behaviour enters through the survival
  function `S(t) = Prob[T_j ≥ t]` of its stopping time (`SelSurvival`, the book's tie
  convention); the expected payoff of the stopping time `T` (`selPayoff`, never leaving
  `selPayoffNever`, both on `[0, +∞]` in `selPay`) and best responses (`SelIsBest`,
  `claim_9_9_d` in the source map). The representation is checked against the book's
  integrand for a rival leaving at a known date (`selPayoff_dirac_win`, `selPayoff_dirac_lose`).
* **Dominance** (p. 381): types `f > Πᵐ` leave at once, types `f < Πᵈ` never leave
  (`claim_9_9_b`).
* **Footnote 62.** The payoff is `A(T) − f·B(T)` (`selPay_affine`) with `B` nondecreasing
  (`selB_mono`); adding the two incentive constraints gives `B(T(f)) ≤ B(T(f'))`
  (`footnote_9_62`), hence `T(f) ≤ T(f')` when the rival is never surely gone
  (`claim_9_9_e`, via `selB_strictMono`); without that hypothesis the claim fails
  (`footnote_9_62_counterexample`).
* **(9.19).** The marginal value of waiting (`selPayoff_hasDerivAt`); the first-order condition
  (`eq_9_19_foc`, `eq_9_19`); the conditional exit probability (`claim_9_9_h`); sufficiency:
  any solution of (9.19) gives globally optimal stopping (`eq_9_19_best_response`); an explicit
  solution `F(t) = Πᵈ + (Πᵐ − Πᵈ)/(1 + √t)`, `S(t) = s₀e^{−2r√t}` with its equilibrium
  verification (`eq_9_19_instance`) and the shape of Figure 9.3(a) (`figure_9_3`).
* **Boundary conditions and selection** (p. 382): a.e. differentiability (`claim_9_9_f`), the
  inverse `F_i` (`claim_9_9_g`), footnote 64 (`footnote_9_64`), `F_i(0) = Πᵐ`
  (`claim_9_9_i`, `claim_9_9_i_instance`), positive probability of both events at every date
  (`claim_9_9_j`); finite selection: indifference iff `f = (AΠᵈ)(t₀)` (`selAvg`,
  `claim_9_9_k`, `selAvg_const`) and footnote 65 (`footnote_9_65`).
* **Comparative statics** (p. 383): (9.19) in terms of exit times (`eq_9_19_exit_time`); a
  pointwise higher hazard `g/G` lengthens selection (`claim_9_9_m`, `claim_9_9_m_instance`);
  the symmetric "fittest survives" (`claim_9_9_o`); explicit asymmetric equilibria of (9.19)
  (`claim_9_9_o_asym`) in which the higher-cost firm survives with positive probability
  (`claim_9_9_o_wrong`, `claim_9_9_o_wrong_instance`).
* **Fudenberg-Kreps** (p. 383): the factor `N − k` cancels (`claim_9_9_q`, `claim_9_9_p`).
* **Chapter 8 cross-references**: footnotes 58 and 59 (`footnote_9_58`, `footnote_9_59`).

Departures (see the corrections file): the expected payoff is written through the rival's
survival function; footnote 62 needs the rival never to be surely gone (true in the model);
the heuristic (9.19) is proved as a necessary first-order condition and, for solutions of the
system, as a sufficient condition for global optimality; the comparative statics is proved in
the exit-time form; footnote 65 for nondecreasing bounded profits. Existence and uniqueness of
the equilibrium (Fudenberg-Tirole 1986c), the strict decrease of `T_i` and the Fudenberg-Kreps
results are only cited and are OPEN. The "wrong firm" claim is proved by an explicit asymmetric
equilibrium; the same family shows that identical cost distributions also admit an asymmetric
equilibrium selecting the wrong firm, so "fittest survives" needs a symmetric equilibrium.
-/

namespace TIO.InformationStrategicBehavior

open TIO.EntryAccommodationExit

/-! ### The model (pp. 380-381) -/

/-- **Model** (Tirole, §9.9, pp. 380-381; a stripped-down Fudenberg-Tirole 1986c). Two firms
are in the industry at date 0. While both are in, each earns the gross duopoly profit
`pd = Πᵈ > 0` per unit of time; after the rival leaves, the survivor earns the gross monopoly
profit `pm = Πᵐ > Πᵈ` forever (no reentry); a firm in the industry pays its fixed cost `f` per
unit of time; the interest rate is `r > 0`. The fixed costs are private information. -/
structure SelModel where
  /-- Gross duopoly profit `Πᵈ`. -/
  pd : ℝ
  /-- Gross monopoly profit `Πᵐ`. -/
  pm : ℝ
  /-- Interest rate. -/
  r : ℝ
  pd_pos : 0 < pd
  pd_lt_pm : pd < pm
  r_pos : 0 < r

/-- A concrete model: `Πᵈ = 1`, `Πᵐ = 2`, `r = 1`. -/
def selExample : SelModel where
  pd := 1
  pm := 2
  r := 1
  pd_pos := one_pos
  pd_lt_pm := one_lt_two
  r_pos := one_pos

/-- Present discounted profit of the firm with fixed cost `f` that leaves first, at date `T`
(Tirole, §9.9, p. 381): `V₁ = ∫₀ᵀ (Πᵈ − f₁)e^{−rt} dt` (Chapter 8's `woaLose`). -/
noncomputable def selV1 (M : SelModel) (f T : ℝ) : ℝ := woaLose (M.pd - f) M.r T

/-- Present discounted profit of the firm with fixed cost `f` whose rival leaves first, at
date `T` (Tirole, §9.9, p. 381):
`V₂ = ∫₀ᵀ (Πᵈ − f₂)e^{−rt} dt + ∫_T^∞ (Πᵐ − f₂)e^{−rt} dt` (Chapter 8's `woaWin`). -/
noncomputable def selV2 (M : SelModel) (f T : ℝ) : ℝ := woaWin (M.pd - f) (M.pm - f) M.r T

/-- **Claim** (Tirole, §9.9, p. 381). The present discounted values of the loser (who leaves at
`T`) and of the winner are the integrals `V₁ = ∫₀ᵀ (Πᵈ − f₁)e^{−rt} dt` and
`V₂ = ∫₀ᵀ (Πᵈ − f₂)e^{−rt} dt + ∫_T^∞ (Πᵐ − f₂)e^{−rt} dt`. -/
theorem claim_9_9_a (M : SelModel) (f₁ f₂ T : ℝ) :
    selV1 M f₁ T = ∫ t in (0 : ℝ)..T, (M.pd - f₁) * Real.exp (-M.r * t) ∧
    selV2 M f₂ T = (∫ t in (0 : ℝ)..T, (M.pd - f₂) * Real.exp (-M.r * t)) +
      ∫ t in Set.Ioi T, (M.pm - f₂) * Real.exp (-M.r * t) :=
  ⟨woaLose_eq_integral M.r_pos _ _, woaWin_eq_integral M.r_pos _ _ _⟩

/-- The rival's exit behaviour as seen by a firm: the survival function
`S(t) = Prob[T_j(f_j) ≥ t]` of the rival's stopping time (Tirole, §9.9, p. 381; the book's
tie convention: if `T_j = T` the firm itself leaves). It is nonincreasing, in `[0, 1]`, and
`S(0) = 1`; `1 − S(+∞)` is the probability that the rival ever leaves. -/
structure SelSurvival where
  /-- `S t = Prob[T_j ≥ t]`. -/
  S : ℝ → ℝ
  anti : Antitone S
  nonneg : ∀ t, 0 ≤ S t
  le_one : ∀ t, S t ≤ 1
  zero : S 0 = 1

/-- The integrand `(1 − S(τ))e^{−rτ}`: the discounted probability that the rival has left
strictly before `τ`. -/
noncomputable def selW (R : SelSurvival) (r τ : ℝ) : ℝ := (1 - R.S τ) * Real.exp (-r * τ)

/-- **Claim** (Tirole, §9.9, p. 381), firm 1's expected present discounted profit from the
stopping time `T`,
`Prob[T₂ ≥ T]·∫₀ᵀ (Πᵈ − f)e^{−rt}dt + E[∫₀^{T₂}(Πᵈ − f)e^{−rt}dt + ∫_{T₂}^∞(Πᵐ − f)e^{−rt}dt;`
`T₂ < T]`, written through the survival function `S` of the rival's stopping time. The
winner's value is `(Πᵈ − f)/r + (Πᵐ − Πᵈ)e^{−rT₂}/r`, and
`E[e^{−rT₂}; T₂ < T] = e^{−rT}(1 − S(T)) + r∫₀ᵀ (1 − S(τ))e^{−rτ}dτ` (Fubini). The
representation is checked against the book's integrand for a rival who leaves at a known date
in `selPayoff_dirac_win` and `selPayoff_dirac_lose`. -/
noncomputable def selPayoff (M : SelModel) (R : SelSurvival) (f T : ℝ) : ℝ :=
  R.S T * woaLose (M.pd - f) M.r T + (1 - R.S T) * (M.pd - f) / M.r +
    (M.pm - M.pd) / M.r *
      (Real.exp (-M.r * T) * (1 - R.S T) + M.r * ∫ τ in (0 : ℝ)..T, selW R M.r τ)

/-- Expected present discounted profit from never leaving: `(Πᵈ − f)/r + (Πᵐ − Πᵈ)E[e^{−rT₂}]/r`
with `E[e^{−rT₂}] = r∫₀^∞ (1 − S(τ))e^{−rτ}dτ` (Tirole, §9.9, p. 381, with `T = +∞`). -/
noncomputable def selPayoffNever (M : SelModel) (R : SelSurvival) (f : ℝ) : ℝ :=
  (M.pd - f) / M.r + (M.pm - M.pd) * ∫ τ in Set.Ioi (0 : ℝ), selW R M.r τ

/-- The payoff of a stopping time in `[0, +∞]` (`⊤` = never leave). -/
noncomputable def selPay (M : SelModel) (R : SelSurvival) (f : ℝ) (T : WithTop ℝ) : ℝ :=
  WithTop.recTopCoe (selPayoffNever M R f) (selPayoff M R f) T

/-- **Claim** (Tirole, §9.9, p. 381): the stopping time `T` maximises the expected present
discounted profit of the type with fixed cost `f` (best response to the rival's behaviour `S`;
a Nash = perfect Bayesian equilibrium is a pair of such best responses for every type). -/
def SelIsBest (M : SelModel) (R : SelSurvival) (f : ℝ) (T : WithTop ℝ) : Prop :=
  0 ≤ T ∧ ∀ T' : WithTop ℝ, 0 ≤ T' → selPay M R f T' ≤ selPay M R f T

/-- The coefficient of `−f` in the expected payoff: the expected discounted time spent in the
industry, `E∫₀^{T or ∞} e^{−rt}dt = 1/r − S(T)e^{−rT}/r`. -/
noncomputable def selB (M : SelModel) (R : SelSurvival) (T : WithTop ℝ) : ℝ :=
  WithTop.recTopCoe (1 / M.r) (fun T => 1 / M.r - R.S T * Real.exp (-M.r * T) / M.r) T

/-! ### Integrals -/

theorem sel_exp_integral (r T : ℝ) :
    ∫ τ in (0 : ℝ)..T, r * Real.exp (-r * τ) = 1 - Real.exp (-r * T) := by
  have hderiv : ∀ t ∈ Set.uIcc 0 T,
      HasDerivAt (fun t => -Real.exp (-r * t)) (r * Real.exp (-r * t)) t := by
    intro t _
    have h := (((hasDerivAt_id' t).const_mul (-r)).exp).neg
    convert h using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
  simp only [mul_zero, Real.exp_zero]
  ring

theorem selW_measurable (R : SelSurvival) (r : ℝ) : Measurable (selW R r) :=
  (measurable_const.sub R.anti.measurable).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable

theorem selW_nonneg (R : SelSurvival) (r τ : ℝ) : 0 ≤ selW R r τ :=
  mul_nonneg (by linarith [R.le_one τ]) (Real.exp_pos _).le

theorem selW_le (R : SelSurvival) (r τ : ℝ) : selW R r τ ≤ Real.exp (-r * τ) := by
  unfold selW
  have := Real.exp_pos (-r * τ)
  nlinarith [R.nonneg τ]

theorem selW_integrableOn (R : SelSurvival) {r : ℝ} (hr : 0 < r) (a : ℝ) :
    MeasureTheory.IntegrableOn (selW R r) (Set.Ioi a) := by
  have hg : MeasureTheory.IntegrableOn (fun τ => Real.exp (-r * τ)) (Set.Ioi a) :=
    integrableOn_exp_mul_Ioi (by linarith) a
  refine MeasureTheory.Integrable.mono' hg (selW_measurable R r).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun τ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (selW_nonneg R r τ)]
  exact selW_le R r τ

theorem selW_intervalIntegrable (R : SelSurvival) {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    IntervalIntegrable (selW R r) MeasureTheory.volume a b :=
  intervalIntegrable_iff.mpr ((selW_integrableOn R hr (min a b - 1)).mono_set
    (fun x hx => by
      have : min a b < x := hx.1
      exact (show min a b - 1 < x by linarith)))

/-- `∫₀^∞ (1 − S)e^{−rτ}dτ = ∫₀ᵀ (1 − S)e^{−rτ}dτ + ∫_T^∞ (1 − S)e^{−rτ}dτ`. -/
theorem selW_split (R : SelSurvival) {r : ℝ} (hr : 0 < r) {T : ℝ} (hT : 0 ≤ T) :
    ∫ τ in Set.Ioi (0 : ℝ), selW R r τ =
      (∫ τ in (0 : ℝ)..T, selW R r τ) + ∫ τ in Set.Ioi T, selW R r τ := by
  rw [intervalIntegral.integral_of_le hT, ← Set.Ioc_union_Ioi_eq_Ioi hT,
    MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((selW_integrableOn R hr 0).mono_set Set.Ioc_subset_Ioi_self) (selW_integrableOn R hr T)]

/-- `∫_T^∞ e^{−rτ}dτ = e^{−rT}/r`. -/
theorem sel_exp_integral_Ioi {r : ℝ} (hr : 0 < r) (T : ℝ) :
    ∫ τ in Set.Ioi T, Real.exp (-r * τ) = Real.exp (-r * T) / r := by
  rw [integral_exp_mul_Ioi (by linarith)]
  field_simp

/-- Bounds on the tail `∫_T^∞ (1 − S)e^{−rτ}dτ`: between `(1 − S(T))e^{−rT}/r` and `e^{−rT}/r`. -/
theorem selW_tail_bounds (R : SelSurvival) {r : ℝ} (hr : 0 < r) (T : ℝ) :
    (1 - R.S T) * (Real.exp (-r * T) / r) ≤ ∫ τ in Set.Ioi T, selW R r τ ∧
    ∫ τ in Set.Ioi T, selW R r τ ≤ Real.exp (-r * T) / r := by
  have hg : MeasureTheory.IntegrableOn (fun τ => Real.exp (-r * τ)) (Set.Ioi T) :=
    integrableOn_exp_mul_Ioi (by linarith) T
  constructor
  · rw [← sel_exp_integral_Ioi hr T, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on (hg.const_mul _) (selW_integrableOn R hr T)
      measurableSet_Ioi (fun τ hτ => ?_)
    have := R.anti (le_of_lt (Set.mem_Ioi.mp hτ))
    unfold selW
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  · rw [← sel_exp_integral_Ioi hr T]
    exact MeasureTheory.setIntegral_mono_on (selW_integrableOn R hr T) hg measurableSet_Ioi
      (fun τ _ => selW_le R r τ)

/-- `r∫₀ᵀ (1 − S)e^{−rτ}dτ ≤ (1 − S(T))(1 − e^{−rT})` for `T ≥ 0` (`S` nonincreasing). -/
theorem selW_interval_le (R : SelSurvival) {r : ℝ} (hr : 0 < r) {T : ℝ} (hT : 0 ≤ T) :
    r * ∫ τ in (0 : ℝ)..T, selW R r τ ≤ (1 - R.S T) * (1 - Real.exp (-r * T)) := by
  rw [← sel_exp_integral r T, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hT
    ((selW_intervalIntegrable R hr 0 T).const_mul r)
    (((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _).const_mul _)
    (fun τ hτ => ?_)
  have h1 := R.anti hτ.2
  unfold selW
  have h2 := mul_nonneg (sub_nonneg.mpr h1) (mul_pos hr (Real.exp_pos (-r * τ))).le
  nlinarith

theorem selW_interval_nonneg (R : SelSurvival) {r : ℝ} {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ ∫ τ in (0 : ℝ)..T, selW R r τ :=
  intervalIntegral.integral_nonneg hT (fun τ _ => selW_nonneg R r τ)

/-! ### The payoff is affine in the fixed cost (footnote 62) -/

theorem selPay_coe (M : SelModel) (R : SelSurvival) (f T : ℝ) :
    selPay M R f T = selPayoff M R f T := rfl

theorem selPay_top (M : SelModel) (R : SelSurvival) (f : ℝ) :
    selPay M R f ⊤ = selPayoffNever M R f := rfl

theorem selB_coe (M : SelModel) (R : SelSurvival) (T : ℝ) :
    selB M R T = 1 / M.r - R.S T * Real.exp (-M.r * T) / M.r := rfl

theorem selB_top (M : SelModel) (R : SelSurvival) : selB M R ⊤ = 1 / M.r := rfl

/-- The expected payoff is `A(T) − f·B(T)`, where `A(T)` is the payoff of the zero-cost type
and `B(T) = selB` does not depend on `f` (the structure behind footnote 62). -/
theorem selPay_affine (M : SelModel) (R : SelSurvival) (f : ℝ) (T : WithTop ℝ) :
    selPay M R f T = selPay M R 0 T - f * selB M R T := by
  have hr := M.r_pos
  induction T using WithTop.recTopCoe with
  | top =>
    rw [selPay_top, selPay_top, selB_top]
    unfold selPayoffNever
    field_simp
    ring
  | coe T =>
    rw [selPay_coe, selPay_coe, selB_coe]
    unfold selPayoff woaLose
    field_simp
    ring

/-- `B` is nondecreasing in the stopping time (with `+∞` largest). -/
theorem selB_mono (M : SelModel) (R : SelSurvival) {T T' : WithTop ℝ} (h : T ≤ T') :
    selB M R T ≤ selB M R T' := by
  have hr := M.r_pos
  induction T' using WithTop.recTopCoe with
  | top =>
    induction T using WithTop.recTopCoe with
    | top => exact le_rfl
    | coe T =>
      rw [selB_coe, selB_top]
      have := mul_nonneg (R.nonneg T) (Real.exp_pos (-M.r * T)).le
      have : 0 ≤ R.S T * Real.exp (-M.r * T) / M.r := div_nonneg this hr.le
      linarith
  | coe T' =>
    induction T using WithTop.recTopCoe with
    | top => exact absurd h (by simp)
    | coe T =>
      have hTT : T ≤ T' := WithTop.coe_le_coe.mp h
      rw [selB_coe, selB_coe]
      have h1 := R.anti hTT
      have h2 : Real.exp (-M.r * T') ≤ Real.exp (-M.r * T) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h3 : R.S T' * Real.exp (-M.r * T') ≤ R.S T * Real.exp (-M.r * T) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (R.nonneg T)
      have := div_le_div_of_nonneg_right h3 hr.le
      linarith

/-- `B` is strictly increasing when the rival is never surely gone (`S > 0`). -/
theorem selB_strictMono (M : SelModel) (R : SelSurvival) (hS : ∀ t, 0 < R.S t)
    {T T' : WithTop ℝ} (h : T < T') : selB M R T < selB M R T' := by
  have hr := M.r_pos
  induction T using WithTop.recTopCoe with
  | top => exact absurd h (by simp)
  | coe T =>
    induction T' using WithTop.recTopCoe with
    | top =>
      rw [selB_coe, selB_top]
      have := div_pos (mul_pos (hS T) (Real.exp_pos (-M.r * T))) hr
      linarith
    | coe T' =>
      have hTT : T < T' := WithTop.coe_lt_coe.mp h
      rw [selB_coe, selB_coe]
      have h1 := R.anti hTT.le
      have h2 : Real.exp (-M.r * T') < Real.exp (-M.r * T) :=
        Real.exp_lt_exp.mpr (by nlinarith)
      have h3 : R.S T' * Real.exp (-M.r * T') < R.S T * Real.exp (-M.r * T) :=
        calc R.S T' * Real.exp (-M.r * T') < R.S T' * Real.exp (-M.r * T) :=
              mul_lt_mul_of_pos_left h2 (hS T')
          _ ≤ R.S T * Real.exp (-M.r * T) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      have := div_lt_div_of_pos_right h3 hr
      linarith

/-- **Footnote 62** (Tirole, p. 381), the addition of the two incentive-compatibility
constraints: if `T` is a best response of type `f`, `T'` of type `f' < f`, then
`B(T) ≤ B(T')` (the higher-cost type spends weakly less expected discounted time in). -/
theorem footnote_9_62 (M : SelModel) (R : SelSurvival) {f f' : ℝ} (hff : f' < f)
    {T T' : WithTop ℝ} (hT : SelIsBest M R f T) (hT' : SelIsBest M R f' T') :
    selB M R T ≤ selB M R T' := by
  have h1 := hT.2 T' hT'.1
  have h2 := hT'.2 T hT.1
  rw [selPay_affine M R f, selPay_affine M R f] at h1
  rw [selPay_affine M R f', selPay_affine M R f'] at h2
  have : (f - f') * (selB M R T - selB M R T') ≤ 0 := by nlinarith
  by_contra hc
  push Not at hc
  nlinarith [mul_pos (sub_pos.mpr hff) (sub_pos.mpr hc)]

/-- **Claim** (Tirole, §9.9, p. 381; footnote 62): if `f > f'` then `T(f) ≤ T(f')`, for any
best responses `T(f)`, `T(f')` against a rival who is never surely gone (`S(t) > 0` for all
`t`; in the model this holds because the rival's types `f_j < Πᵈ` never leave, `claim_9_9_b`,
and `G_j(Πᵈ) > 0`). -/
theorem claim_9_9_e (M : SelModel) (R : SelSurvival) (hS : ∀ t, 0 < R.S t) {f f' : ℝ}
    (hff : f' < f) {T T' : WithTop ℝ} (hT : SelIsBest M R f T) (hT' : SelIsBest M R f' T') :
    T ≤ T' := by
  by_contra hc
  push Not at hc
  have := selB_strictMono M R hS hc
  have := footnote_9_62 M R hff hT hT'
  linarith

/-! ### Dominance for very high and very low fixed costs (p. 381) -/

/-- Never leaving versus leaving at `T ≥ 0`:
`V(∞) − V(T) = (Πᵈ − f)S(T)e^{−rT}/r + (Πᵐ − Πᵈ)[∫_T^∞ (1 − S)e^{−rτ}dτ − e^{−rT}(1 − S(T))/r]`. -/
theorem selPayoffNever_sub (M : SelModel) (R : SelSurvival) (f : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    selPayoffNever M R f - selPayoff M R f T =
      (M.pd - f) * R.S T * Real.exp (-M.r * T) / M.r +
        (M.pm - M.pd) * ((∫ τ in Set.Ioi T, selW R M.r τ) -
          Real.exp (-M.r * T) * (1 - R.S T) / M.r) := by
  have hr := M.r_pos
  unfold selPayoffNever selPayoff woaLose
  rw [selW_split R hr hT]
  field_simp
  ring

/-- **Claim** (Tirole, §9.9, p. 381). (i) A type whose fixed cost exceeds the monopoly profit
(`f > Πᵐ`) leaves at date 0: leaving at once yields `0`, and every other stopping time
(including never leaving) yields a strictly negative payoff, whatever the rival does.
(ii) A type whose fixed cost is below the duopoly profit (`f < Πᵈ`) never leaves: never
leaving is at least as good as any `T`, strictly better whenever the rival may still be in at
`T` (`S(T) > 0`). -/
theorem claim_9_9_b (M : SelModel) (R : SelSurvival) :
    (∀ f, M.pm < f → selPay M R f 0 = 0 ∧
      ∀ T : WithTop ℝ, 0 ≤ T → T ≠ 0 → selPay M R f T < 0) ∧
    (∀ f, f < M.pd → ∀ T, 0 ≤ T →
      selPayoff M R f T ≤ selPayoffNever M R f ∧
      (0 < R.S T → selPayoff M R f T < selPayoffNever M R f)) := by
  have hr := M.r_pos
  have hpp := M.pd_lt_pm
  refine ⟨fun f hf => ⟨?_, fun T hT hT0 => ?_⟩, fun f hf T hT => ?_⟩
  · change selPayoff M R f 0 = 0
    unfold selPayoff woaLose
    simp [R.zero]
  · induction T using WithTop.recTopCoe with
    | top =>
      rw [selPay_top]
      unfold selPayoffNever
      have h := (selW_tail_bounds R hr 0).2
      simp only [mul_zero, Real.exp_zero] at h
      have h2 : (M.pm - M.pd) * ∫ τ in Set.Ioi (0 : ℝ), selW R M.r τ ≤ (M.pm - M.pd) * (1 / M.r) :=
        mul_le_mul_of_nonneg_left h (by linarith)
      have h3 : (M.pd - f) / M.r + (M.pm - M.pd) * (1 / M.r) = (M.pm - f) / M.r := by
        field_simp
        ring
      have h4 : (M.pm - f) / M.r < 0 := div_neg_of_neg_of_pos (by linarith) hr
      linarith
    | coe T =>
      rw [selPay_coe]
      have hT' : 0 ≤ T := WithTop.coe_le_coe.mp hT
      have hTpos : 0 < T := lt_of_le_of_ne hT' (fun h => hT0 (by rw [← h]; rfl))
      have hI := selW_interval_le R hr hT'
      have he : Real.exp (-M.r * T) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      have he0 := Real.exp_pos (-M.r * T)
      have hs0 := R.nonneg T
      have hs1 := R.le_one T
      set s := R.S T
      set e := Real.exp (-M.r * T)
      set I := ∫ τ in (0 : ℝ)..T, selW R M.r τ
      have key : selPayoff M R f T * M.r ≤
          s * (M.pd - f) * (1 - e) + (1 - s) * (M.pm - f) := by
        unfold selPayoff woaLose
        rw [← show s = R.S T from rfl, ← show e = Real.exp (-M.r * T) from rfl,
          ← show I = ∫ τ in (0 : ℝ)..T, selW R M.r τ from rfl]
        have : (M.pm - M.pd) / M.r * (e * (1 - s) + M.r * I) * M.r ≤
            (M.pm - M.pd) * (e * (1 - s) + (1 - s) * (1 - e)) := by
          have e2 : (M.pm - M.pd) / M.r * (e * (1 - s) + M.r * I) * M.r =
              (M.pm - M.pd) * (e * (1 - s) + M.r * I) := by field_simp
          rw [e2]
          exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have e1 : (s * ((M.pd - f) * (1 - e) / M.r) + (1 - s) * (M.pd - f) / M.r) * M.r =
            s * (M.pd - f) * (1 - e) + (1 - s) * (M.pd - f) := by
          field_simp
        nlinarith
      have hneg : s * (M.pd - f) * (1 - e) + (1 - s) * (M.pm - f) < 0 := by
        rcases eq_or_lt_of_le hs0 with h | h
        · rw [← h]
          nlinarith
        · have : s * (M.pd - f) * (1 - e) < 0 := by
            have := mul_pos h (sub_pos.mpr he)
            nlinarith
          nlinarith
      by_contra hc
      push Not at hc
      nlinarith
  · have hd := selPayoffNever_sub M R f hT
    have ht := (selW_tail_bounds R hr T).1
    have he0 := Real.exp_pos (-M.r * T)
    have h1 : 0 ≤ (∫ τ in Set.Ioi T, selW R M.r τ) -
        Real.exp (-M.r * T) * (1 - R.S T) / M.r := by
      have : (1 - R.S T) * (Real.exp (-M.r * T) / M.r) =
          Real.exp (-M.r * T) * (1 - R.S T) / M.r := by ring
      linarith
    have h2 : 0 ≤ (M.pm - M.pd) * ((∫ τ in Set.Ioi T, selW R M.r τ) -
        Real.exp (-M.r * T) * (1 - R.S T) / M.r) := mul_nonneg (by linarith) h1
    refine ⟨?_, fun hS => ?_⟩
    · have : 0 ≤ (M.pd - f) * R.S T * Real.exp (-M.r * T) / M.r :=
        div_nonneg (mul_nonneg (mul_nonneg (by linarith) (R.nonneg T)) he0.le) hr.le
      linarith
    · have : 0 < (M.pd - f) * R.S T * Real.exp (-M.r * T) / M.r :=
        div_pos (mul_pos (mul_pos (by linarith) hS) he0) hr
      linarith

/-! ### A rival who leaves at a known date: the representation agrees with the book -/

/-- The survival function of a rival who leaves at the date `τ₀ ≥ 0` for sure. -/
noncomputable def selDirac (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) : SelSurvival where
  S t := if t ≤ τ₀ then 1 else 0
  anti a b hab := by
    change (if b ≤ τ₀ then (1 : ℝ) else 0) ≤ if a ≤ τ₀ then 1 else 0
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hab.trans h1) h2
    · norm_num
    · exact le_rfl
  nonneg t := by split_ifs <;> norm_num
  le_one t := by split_ifs <;> norm_num
  zero := by simp [hτ₀]

theorem selDirac_integral_zero {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) (r : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hTτ : T ≤ τ₀) : ∫ τ in (0 : ℝ)..T, selW (selDirac τ₀ hτ₀) r τ = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun τ hτ => ?_)]
  · simp
  · rw [Set.uIcc_of_le hT] at hτ
    change (1 - (if τ ≤ τ₀ then (1 : ℝ) else 0)) * Real.exp (-r * τ) = 0
    simp only [hτ.2.trans hTτ, ↓reduceIte]
    ring

theorem selDirac_integral_win {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) {r : ℝ} (hr : 0 < r) {T : ℝ}
    (hTτ : τ₀ < T) : r * ∫ τ in (0 : ℝ)..T, selW (selDirac τ₀ hτ₀) r τ =
      Real.exp (-r * τ₀) - Real.exp (-r * T) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := τ₀)
    (selW_intervalIntegrable _ hr _ _) (selW_intervalIntegrable _ hr _ _),
    selDirac_integral_zero hτ₀ r hτ₀ le_rfl, zero_add]
  rw [intervalIntegral.integral_congr_ae (g := fun τ => Real.exp (-r * τ)) ?_]
  · have hc : ∀ a b : ℝ, IntervalIntegrable (fun τ => r * Real.exp (-r * τ))
        MeasureTheory.volume a b := fun a b =>
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_interval_sub_left (hc 0 T) (hc 0 τ₀),
      sel_exp_integral r T, sel_exp_integral r τ₀]
    ring
  · refine Filter.Eventually.of_forall (fun τ hτ => ?_)
    rw [Set.uIoc_of_le hTτ.le] at hτ
    change (1 - (if τ ≤ τ₀ then (1 : ℝ) else 0)) * Real.exp (-r * τ) = Real.exp (-r * τ)
    simp only [not_le.mpr hτ.1, ↓reduceIte]
    ring

/-- **Claim** (Tirole, §9.9, p. 381), check of the representation: against a rival who leaves
for sure at `τ₀ < T`, the expected payoff of `T` is the winner's value
`V₂ = ∫₀^{τ₀}(Πᵈ − f)e^{−rt}dt + ∫_{τ₀}^∞(Πᵐ − f)e^{−rt}dt`. -/
theorem selPayoff_dirac_win (M : SelModel) {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) (f : ℝ) {T : ℝ}
    (hTτ : τ₀ < T) : selPayoff M (selDirac τ₀ hτ₀) f T = selV2 M f τ₀ := by
  have hr := M.r_pos
  have hS : (selDirac τ₀ hτ₀).S T = 0 := by
    change (if T ≤ τ₀ then (1 : ℝ) else 0) = 0
    simp only [not_le.mpr hTτ, ↓reduceIte]
  unfold selPayoff selV2 woaWin
  rw [selDirac_integral_win hτ₀ hr hTτ, hS]
  field_simp
  ring

/-- **Claim** (Tirole, §9.9, p. 381), check of the representation: against a rival who leaves
for sure at `τ₀ ≥ T`, the payoff of `T` is the loser's value `V₁ = ∫₀ᵀ (Πᵈ − f)e^{−rt}dt`
(tie: the firm itself leaves, `Prob[T₂ ≥ T]`). -/
theorem selPayoff_dirac_lose (M : SelModel) {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) (f : ℝ) {T : ℝ}
    (hT : 0 ≤ T) (hTτ : T ≤ τ₀) : selPayoff M (selDirac τ₀ hτ₀) f T = selV1 M f T := by
  have hS : (selDirac τ₀ hτ₀).S T = 1 := by
    change (if T ≤ τ₀ then (1 : ℝ) else 0) = 1
    simp only [hTτ, ↓reduceIte]
  unfold selPayoff selV1
  rw [selDirac_integral_zero hτ₀ M.r hT hTτ, hS]
  ring

/-- Never leaving against a rival who leaves at date `0` for sure yields `(Πᵐ − f)/r`. -/
theorem selPayoffNever_dirac_zero (M : SelModel) (f : ℝ) :
    selPayoffNever M (selDirac 0 le_rfl) f = (M.pm - f) / M.r := by
  have hr := M.r_pos
  unfold selPayoffNever
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    (g := fun τ => Real.exp (-M.r * τ)) (fun τ hτ => ?_)]
  · rw [sel_exp_integral_Ioi hr]
    simp only [mul_zero, Real.exp_zero]
    field_simp
    ring
  · change (1 - (if τ ≤ 0 then (1 : ℝ) else 0)) * Real.exp (-M.r * τ) = Real.exp (-M.r * τ)
    simp only [not_le.mpr (Set.mem_Ioi.mp hτ), ↓reduceIte]
    ring

/-- **Footnote 62** (Tirole, p. 381), the strictness hypothesis cannot be dropped: against a
rival who leaves at date 0 for sure, every positive stopping time is a best response of every
type `f < Πᵐ`; so `T(f) = 2 > 1 = T(f')` with `f' < f` is a pair of best responses violating
`T(f) ≤ T(f')`. (In Tirole's model `S > 0` holds, see `claim_9_9_e`.) -/
theorem footnote_9_62_counterexample (M : SelModel) {f f' : ℝ} (hff : f' < f)
    (hf : f < M.pm) :
    SelIsBest M (selDirac 0 le_rfl) f (2 : ℝ) ∧ SelIsBest M (selDirac 0 le_rfl) f' (1 : ℝ) ∧
      ¬ ((2 : ℝ) : WithTop ℝ) ≤ ((1 : ℝ) : WithTop ℝ) := by
  have hr := M.r_pos
  have best : ∀ g : ℝ, g < M.pm → ∀ t : ℝ, 0 < t →
      SelIsBest M (selDirac 0 le_rfl) g t := by
    intro g hg t ht
    have hval : selPay M (selDirac 0 le_rfl) g t = (M.pm - g) / M.r := by
      rw [selPay_coe, selPayoff_dirac_win M le_rfl g ht]
      unfold selV2 woaWin
      simp only [mul_zero, Real.exp_zero]
      field_simp
      ring
    refine ⟨WithTop.coe_le_coe.mpr ht.le, fun T' hT' => ?_⟩
    rw [hval]
    induction T' using WithTop.recTopCoe with
    | top => rw [selPay_top, selPayoffNever_dirac_zero]
    | coe T' =>
      rw [selPay_coe]
      have hT0 : 0 ≤ T' := WithTop.coe_le_coe.mp hT'
      rcases eq_or_lt_of_le hT0 with h | h
      · rw [← h, selPayoff_dirac_lose M le_rfl g le_rfl le_rfl]
        unfold selV1 woaLose
        simp only [mul_zero, Real.exp_zero, sub_self, mul_zero, zero_div]
        exact div_nonneg (by linarith) hr.le
      · rw [selPayoff_dirac_win M le_rfl g h]
        unfold selV2 woaWin
        simp only [mul_zero, Real.exp_zero]
        apply le_of_eq
        field_simp
        ring
  refine ⟨best f hf 2 two_pos, best f' (by linarith) 1 one_pos, ?_⟩
  rw [WithTop.coe_le_coe]
  norm_num

/-! ### The marginal condition (9.19) (p. 382) -/

/-- The marginal value of waiting: if the survival function is differentiable at `T`, the
expected payoff has derivative `e^{−rT}[S(T)(Πᵈ − f) − S'(T)(Πᵐ − f)/r]` at `T`: the duopoly
flow `Πᵈ − f` while the rival is in, plus the probability flow `−S'(T)` that the rival gives up
times the present value `(Πᵐ − f)/r` of the monopoly (Tirole, §9.9, p. 382). -/
theorem selPayoff_hasDerivAt (M : SelModel) (R : SelSurvival) (f : ℝ) {T S' : ℝ}
    (hS : HasDerivAt R.S S' T) :
    HasDerivAt (selPayoff M R f) (Real.exp (-M.r * T) *
      (R.S T * (M.pd - f) - S' * (M.pm - f) / M.r)) T := by
  have hr := M.r_pos
  have he : HasDerivAt (fun t => Real.exp (-M.r * t)) (Real.exp (-M.r * T) * -M.r) T := by
    have := ((hasDerivAt_id' T).const_mul (-M.r)).exp
    convert this using 1
    ring
  have hI : HasDerivAt (fun t => ∫ τ in (0 : ℝ)..t, selW R M.r τ) (selW R M.r T) T := by
    refine intervalIntegral.integral_hasDerivAt_right (selW_intervalIntegrable R hr 0 T)
      (selW_measurable R M.r).stronglyMeasurable.stronglyMeasurableAtFilter ?_
    exact (continuousAt_const.sub hS.continuousAt).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
  have hL : HasDerivAt (fun t => woaLose (M.pd - f) M.r t)
      ((M.pd - f) * Real.exp (-M.r * T)) T := by
    unfold woaLose
    have := ((he.const_sub 1).const_mul (M.pd - f)).div_const M.r
    convert this using 1
    field_simp
  have h := ((hS.mul hL).add ((hS.const_sub 1).mul_const (M.pd - f) |>.div_const M.r)).add
    (((he.mul (hS.const_sub 1)).add (hI.const_mul M.r)).const_mul ((M.pm - M.pd) / M.r))
  unfold selPayoff
  convert h using 1
  unfold selW woaLose
  field_simp
  ring

/-- **Equation (9.19)** (Tirole, §9.9, p. 382), first-order form: if leaving at `T` is locally
optimal for the type `f` and the rival may still be in (`S(T) > 0`), then the loss
`f − Πᵈ` per unit of time equals the hazard rate `−S'(T)/S(T)` of the rival's exit times the
present value `(Πᵐ − f)/r` of the monopoly. Otherwise the firm could raise its expected profit
by moving its departure date forward or backward. -/
theorem eq_9_19_foc (M : SelModel) (R : SelSurvival) (f : ℝ) {T S' : ℝ}
    (hS : HasDerivAt R.S S' T) (hpos : 0 < R.S T) (hmax : IsLocalMax (selPayoff M R f) T) :
    f - M.pd = (-S' / R.S T) * ((M.pm - f) / M.r) := by
  have hr := M.r_pos
  have h0 := hmax.hasDerivAt_eq_zero (selPayoff_hasDerivAt M R f hS)
  have he := Real.exp_pos (-M.r * T)
  have h1 : R.S T * (M.pd - f) - S' * (M.pm - f) / M.r = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · linarith
    · exact h
  field_simp
  field_simp at h1
  linarith

/-- **Claim** (Tirole, §9.9, p. 382), the conditional exit probability: if the rival's exit
function is `F_j` (types `f_j ≤ F_j(t)` are still in at `t`) with cdf `G_j` differentiable at
`F_j(t)` with density `g_j(F_j(t))`, then the probability that the rival gives up in
`[t, t + dt]`, conditional on its being in at `t`, is
`(G_j(F_j(t)) − G_j(F_j(t + dt)))/G_j(F_j(t)) ≈ (g_j(F_j(t))/G_j(F_j(t)))[−F_j'(t)dt]`. -/
theorem claim_9_9_h {G Fj : ℝ → ℝ} {g Fj' t : ℝ} (hG : HasDerivAt G g (Fj t))
    (hF : HasDerivAt Fj Fj' t) :
    Filter.Tendsto (fun h => (G (Fj t) - G (Fj (t + h))) / G (Fj t) / h)
      (nhdsWithin 0 {0}ᶜ) (nhds (g / G (Fj t) * -Fj')) := by
  have h := hasDerivAt_iff_tendsto_slope_zero.mp (hG.comp t hF)
  have h2 := h.mul_const (-1 / G (Fj t))
  convert h2 using 2 with h
  · simp only [smul_eq_mul, Function.comp_apply]
    ring
  · ring

/-- **Equation (9.19)** (Tirole, §9.9, p. 382). Suppose that, for `t > 0`, the rival is in at
`t` iff its cost is at most `F_j(t)`, so that `S(t) = G_j(F_j(t))`, and the type `f = F_i(t)`
finds it locally optimal to leave at `t > 0`. Then
`F_i(t) − Πᵈ = (−(g_j(F_j(t))/G_j(F_j(t)))F_j'(t))((Πᵐ − F_i(t))/r)`. -/
theorem eq_9_19 (M : SelModel) (R : SelSurvival) {G Fj Fi : ℝ → ℝ} {g Fj' t : ℝ}
    (ht : 0 < t) (hSG : ∀ s, 0 < s → R.S s = G (Fj s)) (hG : HasDerivAt G g (Fj t))
    (hF : HasDerivAt Fj Fj' t) (hpos : 0 < G (Fj t))
    (hmax : IsLocalMax (selPayoff M R (Fi t)) t) :
    Fi t - M.pd = (-(g / G (Fj t)) * Fj') * ((M.pm - Fi t) / M.r) := by
  have hS : HasDerivAt R.S (g * Fj') t := by
    refine (hG.comp t hF).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hSG s hs
  have := eq_9_19_foc M R (Fi t) hS (by rw [hSG t ht]; exact hpos) hmax
  rw [this, hSG t ht]
  ring

/-! ### Sufficiency: solutions of (9.19) are best responses -/

/-- A lower bound near date 0:
`V(T) ≥ [(1 − S(T))(Πᵐ − f) − (|Πᵈ − f| + Πᵐ − Πᵈ)(1 − e^{−rT})]/r` for `f ≤ Πᵐ`. -/
theorem selPayoff_lower (M : SelModel) (R : SelSurvival) {f : ℝ} (hf : f ≤ M.pm) {T : ℝ}
    (hT : 0 ≤ T) : ((1 - R.S T) * (M.pm - f) -
      (|M.pd - f| + (M.pm - M.pd)) * (1 - Real.exp (-M.r * T))) / M.r ≤
      selPayoff M R f T := by
  have hr := M.r_pos
  have hpp := M.pd_lt_pm
  have hI := selW_interval_nonneg R (r := M.r) hT
  have he1 : Real.exp (-M.r * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hs0 := R.nonneg T
  have hs1 := R.le_one T
  have habs := neg_abs_le (M.pd - f)
  unfold selPayoff woaLose
  set s := R.S T
  set e := Real.exp (-M.r * T)
  set I := ∫ τ in (0 : ℝ)..T, selW R M.r τ
  have key : (1 - s) * (M.pm - f) - (|M.pd - f| + (M.pm - M.pd)) * (1 - e) ≤
      s * ((M.pd - f) * (1 - e)) + (1 - s) * (M.pd - f) +
        (M.pm - M.pd) * (e * (1 - s) + M.r * I) := by
    have a1 : -|M.pd - f| * (1 - e) ≤ s * ((M.pd - f) * (1 - e)) := by
      have : 0 ≤ (1 - e) := by linarith
      nlinarith [mul_nonneg hs0 this, mul_nonneg (sub_nonneg.mpr hs1) this,
        abs_nonneg (M.pd - f), le_abs_self (M.pd - f)]
    have a2 : 0 ≤ (M.pm - M.pd) * (M.r * I) := mul_nonneg (by linarith) (mul_nonneg hr.le hI)
    have a3 : 0 ≤ (1 - s) * (M.pm - f) := mul_nonneg (by linarith) (by linarith)
    have a4 : (1 - s) * (M.pm - M.pd) * (1 - e) ≤ (M.pm - M.pd) * (1 - e) := by
      have : 0 ≤ (M.pm - M.pd) * (1 - e) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    nlinarith
  have e1 : s * ((M.pd - f) * (1 - e) / M.r) + (1 - s) * (M.pd - f) / M.r +
      (M.pm - M.pd) / M.r * (e * (1 - s) + M.r * I) =
      (s * ((M.pd - f) * (1 - e)) + (1 - s) * (M.pd - f) +
        (M.pm - M.pd) * (e * (1 - s) + M.r * I)) / M.r := by
    field_simp
  rw [e1]
  exact div_le_div_of_nonneg_right key hr.le

/-- An upper bound for the gain from never leaving:
`V(∞) − V(T) ≤ (|Πᵈ − f| + Πᵐ − Πᵈ)e^{−rT}/r`. -/
theorem selPayoffNever_sub_le (M : SelModel) (R : SelSurvival) (f : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    selPayoffNever M R f - selPayoff M R f T ≤
      (|M.pd - f| + (M.pm - M.pd)) * Real.exp (-M.r * T) / M.r := by
  have hr := M.r_pos
  have hpp := M.pd_lt_pm
  rw [selPayoffNever_sub M R f hT]
  have ht := (selW_tail_bounds R hr T).2
  have he := Real.exp_pos (-M.r * T)
  have hs0 := R.nonneg T
  have hs1 := R.le_one T
  set e := Real.exp (-M.r * T)
  set s := R.S T
  set J := ∫ τ in Set.Ioi T, selW R M.r τ
  have b1 : (M.pd - f) * s * e / M.r ≤ |M.pd - f| * e / M.r := by
    apply div_le_div_of_nonneg_right _ hr.le
    have : (M.pd - f) * s ≤ |M.pd - f| := by
      nlinarith [abs_nonneg (M.pd - f), le_abs_self (M.pd - f), neg_abs_le (M.pd - f)]
    exact mul_le_mul_of_nonneg_right this he.le
  have b2 : (M.pm - M.pd) * (J - e * (1 - s) / M.r) ≤ (M.pm - M.pd) * e / M.r := by
    have : J - e * (1 - s) / M.r ≤ e / M.r := by
      have : 0 ≤ e * (1 - s) / M.r := div_nonneg (mul_nonneg he.le (by linarith)) hr.le
      linarith
    have e2 : (M.pm - M.pd) * e / M.r = (M.pm - M.pd) * (e / M.r) := mul_div_assoc _ _ _
    rw [e2]
    exact mul_le_mul_of_nonneg_left this (by linarith)
  have e1 : (|M.pd - f| + (M.pm - M.pd)) * e / M.r =
      |M.pd - f| * e / M.r + (M.pm - M.pd) * e / M.r := by ring
  linarith

/-- **Equation (9.19)** (Tirole, §9.9, p. 382), sufficiency (global optimality). Let the rival's
survival function `S > 0` be differentiable on `t > 0` and let `F_i` be nonincreasing on
`t > 0` with `F_i(t) < Πᵐ`, satisfying (9.19) in the form
`S'(t)(Πᵐ − F_i(t)) = −rS(t)(F_i(t) − Πᵈ)` (the hazard `−S'/S` equals
`r(F_i − Πᵈ)/(Πᵐ − F_i)`). Then for the type `f = F_i(t*)`, `t* > 0`, leaving at `t*` is a best
response among all stopping times in `[0, +∞]`: the payoff increases up to `t*` and decreases
after it, `V(0) = 0 ≤ V(t*)`, and never leaving is the limit of `V(T)` as `T → ∞`. -/
theorem eq_9_19_best_response (M : SelModel) (R : SelSurvival) {Fi S' : ℝ → ℝ}
    (hSpos : ∀ t, 0 < t → 0 < R.S t) (hS : ∀ t, 0 < t → HasDerivAt R.S (S' t) t)
    (hode : ∀ t, 0 < t → S' t * (M.pm - Fi t) = -M.r * R.S t * (Fi t - M.pd))
    (hFi : AntitoneOn Fi (Set.Ioi 0)) (hFlt : ∀ t, 0 < t → Fi t < M.pm)
    {tstar : ℝ} (htstar : 0 < tstar) :
    SelIsBest M R (Fi tstar) tstar := by
  have hr := M.r_pos
  have hpp := M.pd_lt_pm
  set f := Fi tstar with hfdef
  have hfm : f < M.pm := hFlt tstar htstar
  set E := selPayoff M R f
  have hD : ∀ t, 0 < t → HasDerivAt E (Real.exp (-M.r * t) *
      (R.S t * (M.pd - f) - S' t * (M.pm - f) / M.r)) t :=
    fun t ht => selPayoff_hasDerivAt M R f (hS t ht)
  -- the sign of the derivative is the sign of `F_i(t) − f`
  have hsign : ∀ t, 0 < t → (Real.exp (-M.r * t) *
      (R.S t * (M.pd - f) - S' t * (M.pm - f) / M.r)) * (M.pm - Fi t) =
      Real.exp (-M.r * t) * R.S t * (M.pm - M.pd) * (Fi t - f) := by
    intro t ht
    have h := hode t ht
    have : (R.S t * (M.pd - f) - S' t * (M.pm - f) / M.r) * (M.pm - Fi t) =
        R.S t * (M.pm - M.pd) * (Fi t - f) := by
      field_simp
      linear_combination (-(M.pm - f)) * h
    rw [mul_assoc, this]
    ring
  have hderiv_nonneg : ∀ t, 0 < t → f ≤ Fi t → 0 ≤ deriv E t := by
    intro t ht hft
    rw [(hD t ht).deriv]
    have h1 := hsign t ht
    have h2 : 0 ≤ Real.exp (-M.r * t) * R.S t * (M.pm - M.pd) * (Fi t - f) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hSpos t ht).le) (by linarith))
        (by linarith)
    have h3 : 0 < M.pm - Fi t := by linarith [hFlt t ht]
    by_contra hc
    push Not at hc
    nlinarith [mul_neg_of_neg_of_pos hc h3]
  have hderiv_nonpos : ∀ t, 0 < t → Fi t ≤ f → deriv E t ≤ 0 := by
    intro t ht hft
    rw [(hD t ht).deriv]
    have h1 := hsign t ht
    have h2 : Real.exp (-M.r * t) * R.S t * (M.pm - M.pd) * (Fi t - f) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hSpos t ht).le) (by linarith))
        (by linarith)
    have h3 : 0 < M.pm - Fi t := by linarith [hFlt t ht]
    by_contra hc
    push Not at hc
    nlinarith [mul_pos hc h3]
  have hcont : ContinuousOn E (Set.Ioi 0) := fun t ht =>
    (hD t ht).continuousAt.continuousWithinAt
  -- increasing on `(0, t*]`
  have hmono : MonotoneOn E (Set.Ioc 0 tstar) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 tstar)
      (hcont.mono Set.Ioc_subset_Ioi_self) (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Ioc] at ht
      exact (hD t ht.1).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc] at ht
      exact hderiv_nonneg t ht.1 (hFi ht.1 htstar ht.2.le)
  -- decreasing on `[t*, ∞)`
  have hanti : AntitoneOn E (Set.Ici tstar) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici tstar)
      (hcont.mono (fun t ht => lt_of_lt_of_le htstar ht)) (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Ici] at ht
      exact (hD t (htstar.trans ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      exact hderiv_nonpos t (htstar.trans ht) (hFi htstar (htstar.trans ht) ht.le)
  have hfin : ∀ T, 0 < T → E T ≤ E tstar := by
    intro T hT
    rcases le_total T tstar with h | h
    · exact hmono ⟨hT, h⟩ ⟨htstar, le_rfl⟩ h
    · exact hanti (Set.mem_Ici.mpr le_rfl) (show T ∈ Set.Ici tstar from h) h
  set C := |M.pd - f| + (M.pm - M.pd)
  -- `V(0) = 0 ≤ V(t*)`
  have hzero : E 0 = 0 := by
    change selPayoff M R f 0 = 0
    unfold selPayoff woaLose
    simp [R.zero]
  have hge0 : 0 ≤ E tstar := by
    have ht : Filter.Tendsto (fun T => -(C * (1 - Real.exp (-M.r * T)) / M.r))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : Continuous (fun T => -(C * (1 - Real.exp (-M.r * T)) / M.r)) := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT htstar] with T hT
    have h1 := selPayoff_lower M R hfm.le hT.1.le
    have h2 : 0 ≤ (1 - R.S T) * (M.pm - f) / M.r :=
      div_nonneg (mul_nonneg (by linarith [R.le_one T]) (by linarith)) hr.le
    have h3 := hfin T hT.1
    rw [sub_div] at h1
    linarith
  -- never leaving
  have hnever : selPayoffNever M R f ≤ E tstar := by
    have ht : Filter.Tendsto (fun T => E tstar + C * Real.exp (-M.r * T) / M.r)
        Filter.atTop (nhds (E tstar)) := by
      have h1 : Filter.Tendsto (fun T => Real.exp (-M.r * T)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (Filter.tendsto_id.const_mul_atTop_of_neg (by linarith))
      have := ((h1.const_mul C).div_const M.r).const_add (E tstar)
      simpa using this
    refine ge_of_tendsto ht ?_
    filter_upwards [Filter.Ici_mem_atTop tstar] with T hT
    have h1 := selPayoffNever_sub_le M R f (htstar.le.trans hT)
    have h2 := hfin T (lt_of_lt_of_le htstar hT)
    linarith
  refine ⟨WithTop.coe_le_coe.mpr htstar.le, fun T' hT' => ?_⟩
  induction T' using WithTop.recTopCoe with
  | top => exact hnever
  | coe T' =>
    change E T' ≤ E tstar
    rcases eq_or_lt_of_le (WithTop.coe_le_coe.mp hT') with h | h
    · rw [← h, hzero]
      exact hge0
    · exact hfin T' h

/-! ### An explicit solution of (9.19): infinite selection (Figure 9.3a) -/

/-- An explicit rival survival function: `S(t) = s₀e^{−2r√t}` for `t > 0` (an atom
`1 − s₀` of exits at date 0), `S(t) = 1` for `t ≤ 0`. -/
noncomputable def selInstS (r s₀ : ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 1 else s₀ * Real.exp (-2 * r * Real.sqrt t)

/-- The survival function `selInstS` as a `SelSurvival` (`r ≥ 0`, `0 ≤ s₀ ≤ 1`). -/
noncomputable def selInst {r s₀ : ℝ} (hr : 0 ≤ r) (hs0 : 0 ≤ s₀) (hs1 : s₀ ≤ 1) :
    SelSurvival where
  S := selInstS r s₀
  anti a b hab := by
    unfold selInstS
    have hsq : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
    have h1 : Real.exp (-2 * r * Real.sqrt b) ≤ Real.exp (-2 * r * Real.sqrt a) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h2 : Real.exp (-2 * r * Real.sqrt b) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg b])
    split_ifs with hb ha
    · exact le_rfl
    · exact absurd (hab.trans hb) ha
    · nlinarith
    · exact mul_le_mul_of_nonneg_left h1 hs0
  nonneg t := by
    unfold selInstS
    split_ifs
    · norm_num
    · exact mul_nonneg hs0 (Real.exp_pos _).le
  le_one t := by
    unfold selInstS
    have h2 : Real.exp (-2 * r * Real.sqrt t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg t])
    split_ifs
    · exact le_rfl
    · nlinarith [Real.exp_pos (-2 * r * Real.sqrt t)]
  zero := by simp [selInstS]

/-- The explicit exit function `F(t) = Πᵈ + (Πᵐ − Πᵈ)/(1 + √t)`. -/
noncomputable def selInstF (M : SelModel) (t : ℝ) : ℝ :=
  M.pd + (M.pm - M.pd) / (1 + Real.sqrt t)

/-- **Figure 9.3(a)** (Tirole, §9.9, p. 382), stationary payoffs, infinite selection: the exit
function `F(t) = Πᵈ + (Πᵐ − Πᵈ)/(1 + √t)` starts at `F(0) = Πᵐ`, is strictly decreasing on
`[0, ∞)`, stays above `Πᵈ` and tends to `Πᵈ`; so at every date some types are still fighting
and the selection never stops. -/
theorem figure_9_3 (M : SelModel) :
    selInstF M 0 = M.pm ∧ StrictAntiOn (selInstF M) (Set.Ici 0) ∧
    (∀ t, M.pd < selInstF M t) ∧ (∀ t, 0 < t → selInstF M t < M.pm) ∧
    Filter.Tendsto (selInstF M) Filter.atTop (nhds M.pd) := by
  have hpp := M.pd_lt_pm
  refine ⟨by simp [selInstF], fun a ha b hb hab => ?_, fun t => ?_, fun t ht => ?_, ?_⟩
  · unfold selInstF
    have hsq : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt ha hab
    have := Real.sqrt_nonneg a
    have : (M.pm - M.pd) / (1 + Real.sqrt b) < (M.pm - M.pd) / (1 + Real.sqrt a) :=
      div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)
    linarith
  · unfold selInstF
    have := Real.sqrt_nonneg t
    have : 0 < (M.pm - M.pd) / (1 + Real.sqrt t) := div_pos (by linarith) (by linarith)
    linarith
  · unfold selInstF
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have : (M.pm - M.pd) / (1 + Real.sqrt t) < M.pm - M.pd := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  · have h1 : Filter.Tendsto (fun t => 1 + Real.sqrt t) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ 1 (Real.tendsto_sqrt_atTop)
    have h2 := (h1.inv_tendsto_atTop).const_mul (M.pm - M.pd)
    have h3 := h2.const_add M.pd
    simp only [mul_zero, add_zero] at h3
    convert h3 using 2 with t
    unfold selInstF
    simp [div_eq_mul_inv]

theorem selInstS_hasDerivAt {r s₀ t : ℝ} (ht : 0 < t) :
    HasDerivAt (selInstS r s₀) (-r * selInstS r s₀ t / Real.sqrt t) t := by
  have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have h := (((Real.hasDerivAt_sqrt ht.ne').const_mul (-2 * r)).exp).const_mul s₀
  have heq : selInstS r s₀ =ᶠ[nhds t] fun t => s₀ * Real.exp (-2 * r * Real.sqrt t) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    unfold selInstS
    simp only [not_le.mpr (Set.mem_Ioi.mp hu), ↓reduceIte]
  refine (h.congr_of_eventuallyEq heq).congr_deriv ?_
  unfold selInstS
  simp only [not_le.mpr ht, ↓reduceIte]
  field_simp

/-- **Equation (9.19)** (Tirole, §9.9, p. 382), an explicit solution and its equilibrium
verification. With `S(t) = s₀e^{−2r√t}` (`0 < s₀ ≤ 1`) and `F(t) = Πᵈ + (Πᵐ − Πᵈ)/(1 + √t)`:
`S(t) = G(F(t))` for `t > 0` with `G(x) = s₀e^{−2r(Πᵐ − x)/(x − Πᵈ)}`; the pair satisfies
(9.19) `S'(Πᵐ − F) = −rS(F − Πᵈ)`, i.e. `F − Πᵈ = (−(g/G)(F)F')(Πᵐ − F)/r`; and every type
`f ∈ (Πᵈ, Πᵐ)` best-responds by leaving at `t* = ((Πᵐ − Πᵈ)/(f − Πᵈ) − 1)²`, the date with
`F(t*) = f` (global optimality over `[0, +∞]`, `eq_9_19_best_response`). Types `f > Πᵐ` leave
at once and types `f < Πᵈ` never leave (`claim_9_9_b`); this `G` puts no mass below `Πᵈ`, so
it is a (symmetric) equilibrium of the natural-monopoly case `G(Πᵈ) = 0`. -/
theorem eq_9_19_instance (M : SelModel) {s₀ : ℝ} (hs0 : 0 < s₀) (hs1 : s₀ ≤ 1) :
    (∀ t, 0 < t → selInstS M.r s₀ t =
      s₀ * Real.exp (-2 * M.r * ((M.pm - selInstF M t) / (selInstF M t - M.pd)))) ∧
    (∀ t, 0 < t → (-M.r * selInstS M.r s₀ t / Real.sqrt t) * (M.pm - selInstF M t) =
      -M.r * selInstS M.r s₀ t * (selInstF M t - M.pd)) ∧
    ∀ f, M.pd < f → f < M.pm →
      0 < ((M.pm - M.pd) / (f - M.pd) - 1) ^ 2 ∧
      selInstF M (((M.pm - M.pd) / (f - M.pd) - 1) ^ 2) = f ∧
      SelIsBest M (selInst M.r_pos.le hs0.le hs1) f
        ((((M.pm - M.pd) / (f - M.pd) - 1) ^ 2 : ℝ) : WithTop ℝ) := by
  have hr := M.r_pos
  have hpp := M.pd_lt_pm
  have hode : ∀ t, 0 < t → (-M.r * selInstS M.r s₀ t / Real.sqrt t) * (M.pm - selInstF M t) =
      -M.r * selInstS M.r s₀ t * (selInstF M t - M.pd) := by
    intro t ht
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    unfold selInstF
    field_simp
    ring
  refine ⟨fun t ht => ?_, hode, fun f hf1 hf2 => ?_⟩
  · have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hratio : (M.pm - selInstF M t) / (selInstF M t - M.pd) = Real.sqrt t := by
      have : M.pm - M.pd ≠ 0 := by linarith
      have h1 : M.pm - selInstF M t = (M.pm - M.pd) * Real.sqrt t / (1 + Real.sqrt t) := by
        unfold selInstF
        field_simp
        ring
      have h2 : selInstF M t - M.pd = (M.pm - M.pd) / (1 + Real.sqrt t) := by
        unfold selInstF
        ring
      rw [h1, h2]
      field_simp
    rw [hratio]
    unfold selInstS
    simp only [not_le.mpr ht, ↓reduceIte]
  · set u := (M.pm - M.pd) / (f - M.pd) - 1 with hu
    have hu0 : 0 < u := by
      rw [hu, sub_pos, one_lt_div (by linarith)]
      linarith
    have hsq : Real.sqrt (u ^ 2) = u := Real.sqrt_sq hu0.le
    have hfd : f - M.pd ≠ 0 := by linarith
    have h1u : 1 + u = (M.pm - M.pd) / (f - M.pd) := by rw [hu]; ring
    have hF : selInstF M (u ^ 2) = f := by
      unfold selInstF
      rw [hsq, h1u]
      have : M.pm - M.pd ≠ 0 := by linarith
      field_simp
      ring
    refine ⟨by positivity, hF, ?_⟩
    have := eq_9_19_best_response M (selInst M.r_pos.le hs0.le hs1)
      (Fi := selInstF M) (S' := fun t => -M.r * selInstS M.r s₀ t / Real.sqrt t)
      (fun t ht => by
        change 0 < selInstS M.r s₀ t
        unfold selInstS
        simp only [not_le.mpr ht, ↓reduceIte]
        exact mul_pos hs0 (Real.exp_pos _))
      (fun t ht => selInstS_hasDerivAt ht) hode
      (fun a ha b hb hab => ((figure_9_3 M).2.1.antitoneOn) (Set.mem_Ici.mpr (le_of_lt ha))
        (Set.mem_Ici.mpr (le_of_lt hb)) hab)
      (fun t ht => (figure_9_3 M).2.2.2.1 t ht) (pow_pos hu0 2)
    rw [hF] at this
    exact this

/-! ### Monotonicity, inverse, boundary conditions (pp. 381-382) -/

/-- **Claim** (Tirole, §9.9, p. 382): a monotone exit-time function `T_i` is differentiable
almost everywhere (Lebesgue's theorem; the strict decrease of `T_i` is only cited, see the
source map). -/
theorem claim_9_9_f {T : ℝ → ℝ} (hT : Antitone T) :
    ∀ᵐ x ∂MeasureTheory.volume, DifferentiableAt ℝ T x := by
  filter_upwards [hT.neg.ae_differentiableAt] with x hx
  simpa using hx.neg

/-- **Claim** (Tirole, §9.9, p. 382), the definition `F_i ≡ T_i⁻¹`: a strictly decreasing
`T_i` has a left inverse `F_i` (`F_i(T_i(f)) = f`), the cost level that exits at date `t`. -/
theorem claim_9_9_g {T : ℝ → ℝ} (hT : StrictAnti T) :
    ∃ F : ℝ → ℝ, Function.LeftInverse F T :=
  ⟨Function.invFun T, Function.leftInverse_invFun hT.injective⟩

/-- **Footnote 64** (Tirole, p. 382): the rival gives up immediately (its types `f_j > Πᵐ` leave
at date 0, `claim_9_9_b`) with positive probability iff `G_j(Πᵐ) < 1`. -/
theorem footnote_9_64 (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ]
    (pm : ℝ) : 0 < μ (Set.Ioi pm) ↔ μ (Set.Iic pm) < 1 := by
  rw [← Set.compl_Iic, MeasureTheory.prob_compl_eq_one_sub measurableSet_Iic, tsub_pos_iff_lt]

/-- **Claim** (Tirole, §9.9, p. 382), the boundary condition `F_i(0) = Πᵐ`: if the rival gives up
at date 0 with positive probability (`S(t) ≤ s₀ < 1` for `t > 0`), every type `f < Πᵐ` strictly
prefers some positive stopping time to leaving at once (payoff `0`), so it waits to see whether
the rival gives up immediately; hence only types `f ≥ Πᵐ` leave at date 0. -/
theorem claim_9_9_i (M : SelModel) (R : SelSurvival) {s₀ : ℝ} (hs : s₀ < 1)
    (hS : ∀ t, 0 < t → R.S t ≤ s₀) {f : ℝ} (hf : f < M.pm) :
    selPayoff M R f 0 = 0 ∧ ∃ T, 0 < T ∧ 0 < selPayoff M R f T := by
  have hr := M.r_pos
  have hpp := M.pd_lt_pm
  refine ⟨by unfold selPayoff woaLose; simp [R.zero], ?_⟩
  set C := |M.pd - f| + (M.pm - M.pd)
  have hC : 0 < C := by have := abs_nonneg (M.pd - f); linarith
  set a := (1 - s₀) * (M.pm - f)
  have ha : 0 < a := mul_pos (by linarith) (by linarith)
  set T := a / (2 * C * M.r)
  have hT : 0 < T := div_pos ha (by positivity)
  refine ⟨T, hT, ?_⟩
  have hlow := selPayoff_lower M R hf.le hT.le
  have he : 1 - Real.exp (-M.r * T) ≤ M.r * T := by
    have := Real.add_one_le_exp (-M.r * T)
    linarith
  have hCT : C * (M.r * T) = a / 2 := by
    simp only [T]
    field_simp
  have h1 : a ≤ (1 - R.S T) * (M.pm - f) :=
    mul_le_mul_of_nonneg_right (by linarith [hS T hT]) (by linarith)
  have h2 : C * (1 - Real.exp (-M.r * T)) ≤ a / 2 := by
    rw [← hCT]
    exact mul_le_mul_of_nonneg_left he hC.le
  have h3 : 0 < ((1 - R.S T) * (M.pm - f) - C * (1 - Real.exp (-M.r * T))) / M.r :=
    div_pos (by linarith) hr
  linarith

/-- The hypotheses of `claim_9_9_i` hold for the explicit survival function `selInstS` with an
atom `1 − s₀ > 0` at date 0. -/
theorem claim_9_9_i_instance (M : SelModel) {s₀ : ℝ} (hs0 : 0 < s₀) (hs1 : s₀ < 1) {f : ℝ}
    (hf : f < M.pm) : ∃ T, 0 < T ∧ 0 < selPayoff M (selInst M.r_pos.le hs0.le hs1.le) f T := by
  refine (claim_9_9_i M _ hs1 (fun t ht => ?_) hf).2
  change selInstS M.r s₀ t ≤ s₀
  unfold selInstS
  simp only [not_le.mpr ht, ↓reduceIte]
  have : Real.exp (-2 * M.r * Real.sqrt t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg t, M.r_pos])
  nlinarith

/-- **Claim** (Tirole, §9.9, p. 382; Figure 9.3a): in equilibrium both events have positive
probability at every date `t`: the industry is still shared (both firms' costs below their
exit levels, probability `G₁(F₁(t))G₂(F₂(t)) > 0`) and one firm has dropped out (probability
`1 − G₁(F₁(t))G₂(F₂(t)) > 0`), provided `Πᵈ ≤ F_i(t) ≤ Πᵐ`, `G_i(Πᵈ) > 0` and `G_i(Πᵐ) < 1`. -/
theorem claim_9_9_j (M : SelModel) {G₁ G₂ : ℝ → ℝ} (hG₁ : Monotone G₁) (hG₂ : Monotone G₂)
    (h₁d : 0 < G₁ M.pd) (h₂d : 0 < G₂ M.pd) (h₁m : G₁ M.pm < 1) (h₂m : G₂ M.pm < 1)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Icc M.pd M.pm) (hx₂ : x₂ ∈ Set.Icc M.pd M.pm) :
    0 < G₁ x₁ * G₂ x₂ ∧ G₁ x₁ * G₂ x₂ < 1 := by
  have a1 := hG₁ hx₁.1
  have a2 := hG₂ hx₂.1
  have b1 := hG₁ hx₁.2
  have b2 := hG₂ hx₂.2
  refine ⟨mul_pos (by linarith) (by linarith), ?_⟩
  have : G₁ x₁ * G₂ x₂ ≤ G₁ x₁ * 1 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

/-! ### Finite selection (pp. 382-383) -/

/-- Average discounted duopoly profit from date `t` on,
`(AΠᵈ)(t) = ∫_t^∞ Πᵈ(s) r e^{−r(s−t)} ds` (Tirole, §9.9, p. 382). -/
noncomputable def selAvg (pdpath : ℝ → ℝ) (r t : ℝ) : ℝ :=
  ∫ s in Set.Ioi t, pdpath s * (r * Real.exp (-r * (s - t)))

theorem sel_kernel_integral {r : ℝ} (hr : 0 < r) (t : ℝ) :
    MeasureTheory.IntegrableOn (fun s => r * Real.exp (-r * (s - t))) (Set.Ioi t) ∧
    ∫ s in Set.Ioi t, r * Real.exp (-r * (s - t)) = 1 := by
  have hfun : (fun s => r * Real.exp (-r * (s - t))) =
      fun s => r * Real.exp (r * t) * Real.exp (-r * s) := by
    funext s
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  rw [hfun]
  refine ⟨(integrableOn_exp_mul_Ioi (by linarith) t).const_mul _, ?_⟩
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith)]
  have hAB : Real.exp (r * t) * Real.exp (-r * t) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hr0 : r ≠ 0 := hr.ne'
  rw [show r * Real.exp (r * t) * (-Real.exp (-r * t) / -r) =
    Real.exp (r * t) * Real.exp (-r * t) by rw [neg_div_neg_eq]; field_simp, hAB]

/-- **Claim** (Tirole, §9.9, p. 382), finite selection: a firm with cost `f` still in at `t₀`
and staying in a duopoly forever is indifferent between leaving and staying iff
`∫_{t₀}^∞ (Πᵈ(s) − f) r e^{−r(s−t₀)} ds = 0` iff `f = (AΠᵈ)(t₀)`; this replaces the boundary
condition at infinity by `F_i(t₀) = (AΠ_i^d)(t₀)`. -/
theorem claim_9_9_k {pdpath : ℝ → ℝ} {r : ℝ} (hr : 0 < r) {t₀ : ℝ}
    (hint : MeasureTheory.IntegrableOn (fun s => pdpath s * (r * Real.exp (-r * (s - t₀))))
      (Set.Ioi t₀)) (f : ℝ) :
    (∫ s in Set.Ioi t₀, (pdpath s - f) * (r * Real.exp (-r * (s - t₀)))) = 0 ↔
      f = selAvg pdpath r t₀ := by
  obtain ⟨hk, h1⟩ := sel_kernel_integral hr t₀
  have : (∫ s in Set.Ioi t₀, (pdpath s - f) * (r * Real.exp (-r * (s - t₀)))) =
      selAvg pdpath r t₀ - f := by
    simp_rw [sub_mul]
    rw [MeasureTheory.integral_sub hint (hk.const_mul f), MeasureTheory.integral_const_mul, h1,
      mul_one]
    rfl
  rw [this, sub_eq_zero, eq_comm]

/-- With constant duopoly profit, `(AΠᵈ)(t) = Πᵈ` (the stationary case of Figure 9.3a). -/
theorem selAvg_const {r : ℝ} (hr : 0 < r) (c t : ℝ) : selAvg (fun _ => c) r t = c := by
  unfold selAvg
  rw [MeasureTheory.integral_const_mul, (sel_kernel_integral hr t).2, mul_one]

/-- **Footnote 65** (Tirole, p. 383): if the duopoly profit `Πᵈ(s)` is nondecreasing (and
bounded), so is `(AΠᵈ)(t) = ∫₀^∞ Πᵈ(t + u) r e^{−ru} du`. -/
theorem footnote_9_65 {pdpath : ℝ → ℝ} (hmono : Monotone pdpath) {B : ℝ}
    (hB : ∀ s, |pdpath s| ≤ B) {r : ℝ} (hr : 0 < r) : Monotone (selAvg pdpath r) := by
  have hshift : ∀ t, selAvg pdpath r t =
      ∫ u in Set.Ioi (0 : ℝ), pdpath (u + t) * (r * Real.exp (-r * u)) := by
    intro t
    have h := (MeasureTheory.measurePreserving_add_right MeasureTheory.volume t
      ).setIntegral_preimage_emb (measurableEmbedding_addRight t)
      (fun s => pdpath s * (r * Real.exp (-r * (s - t)))) (Set.Ioi t)
    have hpre : (fun x => x + t) ⁻¹' Set.Ioi t = Set.Ioi 0 := by
      ext x
      simp
    rw [hpre] at h
    unfold selAvg
    rw [← h]
    simp only [add_sub_cancel_right]
  have hk : MeasureTheory.IntegrableOn (fun u => r * Real.exp (-r * u)) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul r
  have hint : ∀ t, MeasureTheory.IntegrableOn
      (fun u => pdpath (u + t) * (r * Real.exp (-r * u))) (Set.Ioi (0 : ℝ)) := by
    intro t
    refine MeasureTheory.Integrable.bdd_mul (c := B) hk ?_
      (Filter.Eventually.of_forall (fun u => ?_))
    · exact ((hmono.measurable).comp (measurable_id.add_const t)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact hB (u + t)
  intro t t' htt
  rw [hshift t, hshift t']
  refine MeasureTheory.setIntegral_mono_on (hint t) (hint t') measurableSet_Ioi
    (fun u _ => ?_)
  exact mul_le_mul_of_nonneg_right (hmono (by linarith)) (by positivity)

/-! ### Comparative statics in the symmetric case (p. 383) -/

/-- (9.19) in terms of the exit times: if `F(T(f)) = f` with `F'·T' = 1` at `t = T(f)`, then the
symmetric (9.19), `f − Πᵈ = (−h(f)F')(Πᵐ − f)/r` with hazard `h = g/G`, is equivalent to
`T'(f) = −h(f)(Πᵐ − f)/(r(f − Πᵈ))` (`f ≠ Πᵈ`). -/
theorem eq_9_19_exit_time (M : SelModel) {f h F' T' : ℝ} (hf : f ≠ M.pd) (hFT : F' * T' = 1) :
    f - M.pd = (-h * F') * ((M.pm - f) / M.r) ↔
      T' = -h * (M.pm - f) / (M.r * (f - M.pd)) := by
  have hr := M.r_pos.ne'
  have hfd : f - M.pd ≠ 0 := sub_ne_zero.mpr hf
  have hF' : F' ≠ 0 := by rintro rfl; simp at hFT
  have hT' : T' ≠ 0 := by rintro rfl; simp at hFT
  have hF : F' = 1 / T' := by field_simp; linarith
  rw [hF]
  constructor
  · intro h1
    field_simp at h1 ⊢
    linarith
  · intro h1
    have hne : -h * (M.pm - f) ≠ 0 := by
      intro h0
      apply hT'
      rw [h1, h0, zero_div]
    have hh : h ≠ 0 := fun h0 => hne (by rw [h0]; ring)
    have hm : M.pm - f ≠ 0 := fun h0 => hne (by rw [h0]; ring)
    rw [h1]
    field_simp

/-- **Claim** (Tirole, §9.9, p. 383), symmetric comparative statics ("it can be shown"; precise
version via footnote 66): if the hazard rate `h = g/G` of the cost distribution rises pointwise
(`h₁ ≤ h₂` on `(Πᵈ, Πᵐ)`), selection takes longer: exit times solving the symmetric (9.19),
`T'(f) = −h(f)(Πᵐ − f)/(r(f − Πᵈ))` (`eq_9_19_exit_time`), with `T(Πᵐ) = 0` (`F(0) = Πᵐ`)
satisfy `T₁(f) ≤ T₂(f)` for all `f ∈ (Πᵈ, Πᵐ]`. -/
theorem claim_9_9_m (M : SelModel) {h₁ h₂ T₁ T₂ : ℝ → ℝ}
    (hT₁ : ∀ f ∈ Set.Ioo M.pd M.pm,
      HasDerivAt T₁ (-h₁ f * (M.pm - f) / (M.r * (f - M.pd))) f)
    (hT₂ : ∀ f ∈ Set.Ioo M.pd M.pm,
      HasDerivAt T₂ (-h₂ f * (M.pm - f) / (M.r * (f - M.pd))) f)
    (hc₁ : ContinuousOn T₁ (Set.Ioc M.pd M.pm)) (hc₂ : ContinuousOn T₂ (Set.Ioc M.pd M.pm))
    (h₁m : T₁ M.pm = 0) (h₂m : T₂ M.pm = 0) (hh : ∀ f ∈ Set.Ioo M.pd M.pm, h₁ f ≤ h₂ f) :
    ∀ f ∈ Set.Ioc M.pd M.pm, T₁ f ≤ T₂ f := by
  have hr := M.r_pos
  have hpp := M.pd_lt_pm
  have hanti : AntitoneOn (fun f => T₂ f - T₁ f) (Set.Ioc M.pd M.pm) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _) (hc₂.sub hc₁) (fun f hf => ?_)
      (fun f hf => ?_)
    · rw [interior_Ioc] at hf
      exact ((hT₂ f hf).sub (hT₁ f hf)).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc] at hf
      refine (((hT₂ f hf).sub (hT₁ f hf)).deriv).trans_le ?_
      have h1 := hh f hf
      have h2 : 0 < M.r * (f - M.pd) := mul_pos hr (by linarith [hf.1])
      have h3 : 0 ≤ M.pm - f := by linarith [hf.2]
      rw [← sub_div]
      apply div_nonpos_of_nonpos_of_nonneg _ h2.le
      nlinarith
  intro f hf
  have := hanti hf ⟨hpp, le_rfl⟩ hf.2
  simp only [h₁m, h₂m, sub_zero] at this
  linarith

/-- The hypotheses of `claim_9_9_m` are satisfiable: hazards `h_k(x) = c_k(x − Πᵈ)/(Πᵐ − x)`
give the exit times `T_k(f) = c_k(Πᵐ − f)/r`, and `c₁ ≤ c₂` gives `T₁ ≤ T₂`. -/
theorem claim_9_9_m_instance (M : SelModel) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    ∀ f ∈ Set.Ioc M.pd M.pm, c₁ * (M.pm - f) / M.r ≤ c₂ * (M.pm - f) / M.r := by
  have hr := M.r_pos
  have hT : ∀ c : ℝ, ∀ f ∈ Set.Ioo M.pd M.pm, HasDerivAt (fun f => c * (M.pm - f) / M.r)
      (-(fun x => c * (x - M.pd) / (M.pm - x)) f * (M.pm - f) / (M.r * (f - M.pd))) f := by
    intro c f hf
    have h1 : M.pm - f ≠ 0 := by linarith [hf.2]
    have h2 : f - M.pd ≠ 0 := by linarith [hf.1]
    have := (((hasDerivAt_id' f).const_sub M.pm).const_mul c).div_const M.r
    convert this using 1
    field_simp
  refine claim_9_9_m M (hT c₁) (hT c₂) (by fun_prop) (by fun_prop) (by simp) (by simp)
    (fun f hf => ?_)
  have h1 : 0 < M.pm - f := by linarith [hf.2]
  have h2 : 0 ≤ f - M.pd := by linarith [hf.1]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc h2) h1.le

/-- **Claim** (Tirole, §9.9, p. 383), the second meaning of "selecting the fittest" in the
symmetric case: with a common strictly decreasing exit time `T`, if `f₁ < f₂` then firm 2
leaves first (`T(f₂) < T(f₁)`), so the surviving firm is the more efficient one. -/
theorem claim_9_9_o {T : ℝ → ℝ} (hT : StrictAnti T) {f₁ f₂ : ℝ} (h : f₁ < f₂) :
    T f₂ < T f₁ := hT h

/-! ### Asymmetric equilibria and the selection of the wrong firm (p. 383) -/

/-- The exit function `F_c(t) = Πᵈ + (Πᵐ − Πᵈ)/(1 + c√t)` (`c > 0`; `c = 1` is `selInstF`). -/
noncomputable def selAsymF (M : SelModel) (c t : ℝ) : ℝ :=
  M.pd + (M.pm - M.pd) / (1 + c * Real.sqrt t)

/-- The exit date `T_c(f) = (((Πᵐ − Πᵈ)/(f − Πᵈ) − 1)/c)²` of type `f`, the inverse of `F_c`. -/
noncomputable def selAsymT (M : SelModel) (c f : ℝ) : ℝ :=
  (((M.pm - M.pd) / (f - M.pd) - 1) / c) ^ 2

/-- The cost distribution `G(x) = s₀e^{−2r(Πᵐ − x)/(k(x − Πᵈ))}` on `(Πᵈ, Πᵐ)` (an atom
`1 − s₀` above `Πᵐ`, no mass below `Πᵈ`). -/
noncomputable def selAsymG (M : SelModel) (k s₀ x : ℝ) : ℝ :=
  s₀ * Real.exp (-2 * M.r * ((M.pm - x) / (k * (x - M.pd))))

/-- `F_c` is strictly decreasing on `[0, ∞)` and below `Πᵐ` for `t > 0`. -/
theorem selAsymF_props (M : SelModel) {c : ℝ} (hc : 0 < c) :
    StrictAntiOn (selAsymF M c) (Set.Ici 0) ∧ ∀ t, 0 < t → selAsymF M c t < M.pm := by
  have hpp := M.pd_lt_pm
  refine ⟨fun a ha b hb hab => ?_, fun t ht => ?_⟩
  · unfold selAsymF
    have hsq : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt ha hab
    have := Real.sqrt_nonneg a
    have : (M.pm - M.pd) / (1 + c * Real.sqrt b) < (M.pm - M.pd) / (1 + c * Real.sqrt a) :=
      div_lt_div_of_pos_left (by linarith) (by positivity) (by nlinarith)
    linarith
  · unfold selAsymF
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hcs : 0 < c * Real.sqrt t := mul_pos hc hs
    have : (M.pm - M.pd) / (1 + c * Real.sqrt t) < M.pm - M.pd := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    linarith

/-- (9.19) for the pair `F_c`, `S(t) = s₀e^{−2(r/c)√t}`: `S'(Πᵐ − F_c) = −rS(F_c − Πᵈ)`. -/
theorem selAsym_ode (M : SelModel) {c s₀ : ℝ} (hc : 0 < c) {t : ℝ} (ht : 0 < t) :
    (-(M.r / c) * selInstS (M.r / c) s₀ t / Real.sqrt t) * (M.pm - selAsymF M c t) =
      -M.r * selInstS (M.r / c) s₀ t * (selAsymF M c t - M.pd) := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h1 : 0 < 1 + c * Real.sqrt t := by positivity
  unfold selAsymF
  field_simp
  ring

/-- Against the rival survival function `S(t) = s₀e^{−2(r/c)√t}`, every type `f ∈ (Πᵈ, Πᵐ)`
best-responds (globally, over `[0, +∞]`) by leaving at `T_c(f) > 0`, where `F_c(T_c(f)) = f`. -/
theorem selAsym_best (M : SelModel) {c s₀ : ℝ} (hc : 0 < c) (hs0 : 0 < s₀) (hs1 : s₀ ≤ 1)
    {f : ℝ} (hf1 : M.pd < f) (hf2 : f < M.pm) :
    0 < selAsymT M c f ∧ selAsymF M c (selAsymT M c f) = f ∧
      SelIsBest M (selInst (div_nonneg M.r_pos.le hc.le) hs0.le hs1) f
        ((selAsymT M c f : ℝ) : WithTop ℝ) := by
  have hr := M.r_pos
  have hpp := M.pd_lt_pm
  set u := (M.pm - M.pd) / (f - M.pd) - 1 with hu
  have hu0 : 0 < u := by
    rw [hu, sub_pos, one_lt_div (by linarith)]
    linarith
  have hT : selAsymT M c f = (u / c) ^ 2 := rfl
  have hsq : Real.sqrt ((u / c) ^ 2) = u / c := Real.sqrt_sq (div_pos hu0 hc).le
  have h1u : 1 + u = (M.pm - M.pd) / (f - M.pd) := by rw [hu]; ring
  have hF : selAsymF M c (selAsymT M c f) = f := by
    rw [hT]
    unfold selAsymF
    rw [hsq, show c * (u / c) = u by field_simp, h1u]
    have : M.pm - M.pd ≠ 0 := by linarith
    have : f - M.pd ≠ 0 := by linarith
    field_simp
    ring
  have hTpos : 0 < selAsymT M c f := by rw [hT]; exact pow_pos (div_pos hu0 hc) 2
  refine ⟨hTpos, hF, ?_⟩
  have := eq_9_19_best_response M (selInst (div_nonneg hr.le hc.le) hs0.le hs1)
    (Fi := selAsymF M c) (S' := fun t => -(M.r / c) * selInstS (M.r / c) s₀ t / Real.sqrt t)
    (fun t ht => by
      change 0 < selInstS (M.r / c) s₀ t
      unfold selInstS
      simp only [not_le.mpr ht, ↓reduceIte]
      exact mul_pos hs0 (Real.exp_pos _))
    (fun t ht => selInstS_hasDerivAt ht) (fun t ht => selAsym_ode M hc ht)
    (fun a ha b hb hab => ((selAsymF_props M hc).1.antitoneOn) (Set.mem_Ici.mpr (le_of_lt ha))
      (Set.mem_Ici.mpr (le_of_lt hb)) hab)
    (fun t ht => (selAsymF_props M hc).2 t ht) hTpos
  rw [hF] at this
  exact this

/-- `G` is strictly increasing on `(Πᵈ, Πᵐ)`, so every subinterval has positive probability. -/
theorem selAsymG_lt (M : SelModel) {k s₀ a b : ℝ} (hk : 0 < k) (hs0 : 0 < s₀)
    (ha : M.pd < a) (hab : a < b) (hb : b < M.pm) : selAsymG M k s₀ a < selAsymG M k s₀ b := by
  have hr := M.r_pos
  unfold selAsymG
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hs0
  have h1 : (M.pm - b) / (k * (b - M.pd)) < (M.pm - a) / (k * (a - M.pd)) := by
    rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith [mul_pos hk (sub_pos.2 hab), mul_pos hk (sub_pos.2 ha)]
  nlinarith

/-- **Claim** (Tirole, §9.9, p. 383): asymmetric equilibria of the war of attrition. For any
`c₁, c₂ > 0` and `s₁, s₂ ∈ (0, 1]`, let firm `i` have the cost distribution
`Gᵢ(x) = sᵢe^{−2r(Πᵐ − x)/(c₁c₂(x − Πᵈ))}` on `(Πᵈ, Πᵐ)` (atom `1 − sᵢ` above `Πᵐ`) and the exit
function `F_{cᵢ}(t) = Πᵈ + (Πᵐ − Πᵈ)/(1 + cᵢ√t)`. Then (i) firm 1's exit-time survival function
is `S₁(t) = s₁e^{−2(r/c₂)√t} = G₁(F_{c₁}(t))` and firm 2's is
`S₂(t) = s₂e^{−2(r/c₁)√t} = G₂(F_{c₂}(t))` (`t > 0`); (ii) against `S₂` every type
`f ∈ (Πᵈ, Πᵐ)` of firm 1 best-responds by leaving at `T_{c₁}(f)` (where `F_{c₁} = f`), and
symmetrically for firm 2 (global optimality over `[0, +∞]`); the types `f > Πᵐ` (leave at once)
and `f < Πᵈ` (never leave) are covered by `claim_9_9_b`. This is the asymmetric system (9.19). -/
theorem claim_9_9_o_asym (M : SelModel) {c₁ c₂ s₁ s₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hs₁ : 0 < s₁) (hs₁' : s₁ ≤ 1) (hs₂ : 0 < s₂) (hs₂' : s₂ ≤ 1) :
    (∀ t, 0 < t → selInstS (M.r / c₂) s₁ t = selAsymG M (c₁ * c₂) s₁ (selAsymF M c₁ t)) ∧
    (∀ t, 0 < t → selInstS (M.r / c₁) s₂ t = selAsymG M (c₁ * c₂) s₂ (selAsymF M c₂ t)) ∧
    (∀ f, M.pd < f → f < M.pm → 0 < selAsymT M c₁ f ∧ selAsymF M c₁ (selAsymT M c₁ f) = f ∧
      SelIsBest M (selInst (div_nonneg M.r_pos.le hc₁.le) hs₂.le hs₂') f
        ((selAsymT M c₁ f : ℝ) : WithTop ℝ)) ∧
    (∀ f, M.pd < f → f < M.pm → 0 < selAsymT M c₂ f ∧ selAsymF M c₂ (selAsymT M c₂ f) = f ∧
      SelIsBest M (selInst (div_nonneg M.r_pos.le hc₂.le) hs₁.le hs₁') f
        ((selAsymT M c₂ f : ℝ) : WithTop ℝ)) := by
  have hpp := M.pd_lt_pm
  have hcons : ∀ {c c' s₀ : ℝ}, 0 < c → 0 < c' → ∀ t, 0 < t →
      selInstS (M.r / c') s₀ t = selAsymG M (c * c') s₀ (selAsymF M c t) := by
    intro c c' s₀ hc hc' t ht
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have h1 : 0 < 1 + c * Real.sqrt t := by positivity
    have hratio : (M.pm - selAsymF M c t) / (c * c' * (selAsymF M c t - M.pd)) =
        Real.sqrt t / c' := by
      have hD : M.pm - M.pd ≠ 0 := by linarith
      have e1 : M.pm - selAsymF M c t = (M.pm - M.pd) * (c * Real.sqrt t) / (1 + c * Real.sqrt t)
          := by
        unfold selAsymF
        field_simp
        ring
      have e2 : selAsymF M c t - M.pd = (M.pm - M.pd) / (1 + c * Real.sqrt t) := by
        unfold selAsymF
        ring
      rw [e1, e2]
      field_simp
    unfold selAsymG selInstS
    rw [hratio]
    simp only [not_le.mpr ht, ↓reduceIte]
    congr 2
    ring
  refine ⟨hcons hc₁ hc₂, fun t ht => ?_, fun f hf1 hf2 => selAsym_best M hc₁ hs₂ hs₂' hf1 hf2,
    fun f hf1 hf2 => selAsym_best M hc₂ hs₁ hs₁' hf1 hf2⟩
  rw [hcons hc₂ hc₁ t ht, mul_comm]

/-- **Claim** (Tirole, §9.9, p. 383): "competition may select the wrong firm". In the asymmetric
equilibrium of `claim_9_9_o_asym` with `c₁ = 2`, `c₂ = 1` (any `s₁, s₂ ∈ (0, 1]`, so in
particular different cost distributions), write `Δ = Πᵐ − Πᵈ`. Every type pair with
`f₁ ∈ (Πᵈ + 2Δ/5, Πᵈ + Δ/2)` and `f₂ ∈ (Πᵈ + Δ/2, Πᵈ + 4Δ/7)` has `f₁ < f₂` but firm 1 leaves
first (`T₁(f₁) < T₂(f₂)`), so the higher-cost firm 2 survives; and this event has positive
probability `(G₁(Πᵈ + Δ/2) − G₁(Πᵈ + 2Δ/5))(G₂(Πᵈ + 4Δ/7) − G₂(Πᵈ + Δ/2)) > 0` under
independent draws. -/
theorem claim_9_9_o_wrong (M : SelModel) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    (∀ f₁ f₂, M.pd + 2 * (M.pm - M.pd) / 5 < f₁ → f₁ < M.pd + (M.pm - M.pd) / 2 →
      M.pd + (M.pm - M.pd) / 2 < f₂ → f₂ < M.pd + 4 * (M.pm - M.pd) / 7 →
        f₁ < f₂ ∧ selAsymT M 2 f₁ < selAsymT M 1 f₂) ∧
    0 < (selAsymG M (2 * 1) s₁ (M.pd + (M.pm - M.pd) / 2) -
        selAsymG M (2 * 1) s₁ (M.pd + 2 * (M.pm - M.pd) / 5)) *
      (selAsymG M (2 * 1) s₂ (M.pd + 4 * (M.pm - M.pd) / 7) -
        selAsymG M (2 * 1) s₂ (M.pd + (M.pm - M.pd) / 2)) := by
  have hpp := M.pd_lt_pm
  set D := M.pm - M.pd with hD
  have hD0 : 0 < D := by rw [hD]; linarith
  refine ⟨fun f₁ f₂ h1 h2 h3 h4 => ⟨by linarith, ?_⟩, mul_pos (sub_pos.2 ?_) (sub_pos.2 ?_)⟩
  · have hf1 : 0 < f₁ - M.pd := by linarith
    have hf2 : 0 < f₂ - M.pd := by linarith
    have hu1 : D / (f₁ - M.pd) < 5 / 2 := by rw [div_lt_iff₀ hf1]; linarith
    have hu1' : 2 < D / (f₁ - M.pd) := by rw [lt_div_iff₀ hf1]; linarith
    have hu2 : 7 / 4 < D / (f₂ - M.pd) := by rw [lt_div_iff₀ hf2]; linarith
    unfold selAsymT
    rw [← hD]
    nlinarith
  · exact selAsymG_lt M (by norm_num) hs₁ (by linarith) (by linarith) (by linarith)
  · exact selAsymG_lt M (by norm_num) hs₂ (by linarith) (by linarith) (by linarith)

/-- An instance of `claim_9_9_o_asym` and `claim_9_9_o_wrong` with different cost distributions:
`selExample` (`Πᵈ = 1`, `Πᵐ = 2`, `r = 1`), `s₁ = 1/2`, `s₂ = 1` (`G₁ ≠ G₂`): the higher-cost
firm 2 with `f₂ = 31/20` outlasts firm 1 with `f₁ = 29/20`. -/
theorem claim_9_9_o_wrong_instance :
    selAsymG selExample 2 (1 / 2) (3 / 2) ≠ selAsymG selExample 2 1 (3 / 2) ∧
      (29 / 20 : ℝ) < 31 / 20 ∧ selAsymT selExample 2 (29 / 20) < selAsymT selExample 1 (31 / 20) ∧
      SelIsBest selExample (selInst (div_nonneg selExample.r_pos.le (by norm_num : (0 : ℝ) ≤ 2))
        (by norm_num : (0 : ℝ) ≤ 1) le_rfl) (29 / 20)
        ((selAsymT selExample 2 (29 / 20) : ℝ) : WithTop ℝ) ∧
      SelIsBest selExample (selInst (div_nonneg selExample.r_pos.le (by norm_num : (0 : ℝ) ≤ 1))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) (31 / 20)
        ((selAsymT selExample 1 (31 / 20) : ℝ) : WithTop ℝ) := by
  have hA := claim_9_9_o_asym selExample (c₁ := 2) (c₂ := 1) (s₁ := 1 / 2) (s₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
  have hW := (claim_9_9_o_wrong selExample (s₁ := 1 / 2) (s₂ := 1) (by norm_num)
    (by norm_num)).1 (29 / 20) (31 / 20) (by simp [selExample]; norm_num)
    (by simp [selExample]; norm_num) (by simp [selExample]; norm_num)
    (by simp [selExample]; norm_num)
  refine ⟨?_, hW.1, hW.2, (hA.2.2.1 (29 / 20) (by simp [selExample]; norm_num)
    (by simp [selExample]; norm_num)).2.2, (hA.2.2.2 (31 / 20) (by simp [selExample]; norm_num)
    (by simp [selExample]; norm_num)).2.2⟩
  unfold selAsymG
  have := Real.exp_pos (-2 * selExample.r * ((selExample.pm - 3 / 2) /
    (2 * (3 / 2 - selExample.pd))))
  intro h
  nlinarith

/-! ### Multimarket wars of attrition (Fudenberg-Kreps 1987, p. 383) -/

/-- **Claim** (Tirole, §9.9, p. 383; Fudenberg-Kreps 1987): with `N − k > 0` rivals not yet
conceded, the incumbent's cost of staying `(N − k)(f₀ − Πᵈ)` and expected gain
`(N − k)(−(g/G)F')(Πᵐ − f₀)/r` are both multiplied by `N − k`, so its indifference condition is
exactly (9.19): the differential equation, hence the equilibrium, is unchanged. -/
theorem claim_9_9_q {N k : ℕ} (hk : k < N) (M : SelModel) (f₀ hazard : ℝ) :
    ((N : ℝ) - k) * (f₀ - M.pd) = ((N : ℝ) - k) * (hazard * ((M.pm - f₀) / M.r)) ↔
      f₀ - M.pd = hazard * ((M.pm - f₀) / M.r) := by
  have : (0 : ℝ) < (N : ℝ) - k := by
    have : (k : ℝ) < N := by exact_mod_cast hk
    linarith
  exact mul_right_inj' this.ne'

/-- **Claim** (Tirole, §9.9, p. 383): without informational leakage firm 0 wages `N` independent
identical wars of attrition, each obeying (9.19); in particular a single market (`k = N − 1`)
gives (9.19) itself. -/
theorem claim_9_9_p {N : ℕ} (hN : 0 < N) (M : SelModel) (f₀ hazard : ℝ) :
    ((N : ℝ) - (N - 1 : ℕ)) * (f₀ - M.pd) =
        ((N : ℝ) - (N - 1 : ℕ)) * (hazard * ((M.pm - f₀) / M.r)) ↔
      f₀ - M.pd = hazard * ((M.pm - f₀) / M.r) :=
  claim_9_9_q (Nat.sub_lt hN one_pos) M f₀ hazard

/-! ### Cross-references to Chapter 8 (footnotes 58-59) -/

/-- **Footnote 58** (Tirole, p. 380), recalling Chapter 8: under complete information, in the
symmetric war of attrition each firm is indifferent between staying and exiting at each
instant (every stopping time is worth 0), so both firms expect no profit ex ante. -/
theorem footnote_9_58 {d m r : ℝ} (hd : d < 0) (hm : 0 < m) (hr : 0 < r) :
    (∀ T, 0 ≤ T → woaExpPayoff d m r (woaHazard d m r) (some T) = 0) ∧
    woaExpPayoff d m r (woaHazard d m r) none = 0 ∧
    woaMixedPayoff d m r (woaHazard d m r) (woaHazard d m r) = 0 :=
  claim_8_1_m_indifferent hd hm hr

/-- **Footnote 59** (Tirole, p. 380): under complete information there exist several equilibria
(the two asymmetric pure equilibria besides the symmetric one; Chapter 8, footnote 14). -/
theorem footnote_9_59 {d m r : ℝ} (hd : d < 0) (hm : 0 < m) (hr : 0 < r) :
    IsWoaPureNash d m r none (some 0) ∧ IsWoaPureNash d m r (some 0) none ∧
    woaPayoff d m r none (some 0) ≠ woaPayoff d m r (some 0) none := by
  obtain ⟨h1, h2, h3, h4, -⟩ := footnote_8_14 hd hm hr
  refine ⟨h1, h2, ?_⟩
  rw [h3, h4]
  exact (div_pos hm hr).ne'

end TIO.InformationStrategicBehavior
