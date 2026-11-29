/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The "long purse" story

Tirole, §9.7 (pp. 377-379), equations (9.16)-(9.18), footnotes 49-56, and §9.8 (p. 380).

* **Telser's argument** (p. 377). With complete information, a financially constrained firm
  that knows it will be preyed upon while it stays (a loss `ℓ > 0` per period) quits at once and
  does not pay an entry cost: `telserPayoff`, `claim_9_7_a`.
* **The entrepreneur-bank model** (p. 378). `DebtModel`: profit `Π̃` on `[Π̲, Π̄]` with a
  continuously differentiable cdf `F` and density `f = F'` (the values of `F` outside the support
  never enter). The entrepreneur's expected profit `U(D, r)` (`DebtModel.U`), the bank's `V(D, r)`
  of (9.16) (`DebtModel.V`); both are the expectations of the respective payoffs `max(Π̃ − x, 0)`
  and `x` / `Π̃ − B` with `x = D(1 + r)` (`claim_9_7_b`, `eq_9_16`). The key identity
  `U + V = EΠ̃ − B F(D(1 + r))` (`DebtModel.U_add_V`).
* **(9.17).** The assumption that the zero-profit condition defines a unique rate `r(D)` with
  `dr/dD > 0`, in the range where `1 − F − Bf > 0` (footnote 51): `ZeroProfitRate`, with the
  proved instance `uniformRate` (uniform profit on `[0, 1]`, `0 ≤ B < 1`, `1 + r₀ > 0`,
  `r(D) = 2(1 + r₀)/((1 − B) + √((1 − B)² − 2(1 + r₀)D)) − 1`), `eq_9_17`.
* **Footnote 51.** `r(D) > r₀` (`footnote_9_51_rate`, weak version `footnote_9_51_rate_le`);
  `∂V/∂r = D[1 − F − Bf]` (`footnote_9_51_deriv`); profit decreasing in `r` when `D(1 + r)` is
  close to `Π̄` (`footnote_9_51_decreasing`); no zero-profit rate may exist
  (`footnote_9_51_nonexistence`); `∂V/∂D = (1 + r)(1 − F − Bf)` (`footnote_9_51_derivD`) and the
  sign of `∂[V − (1 + r₀)D]/∂D` at a zero-profit point (`footnote_9_51_derivD_zero_profit`,
  `footnote_9_51_derivD_neg`); along `r(D)`, `d[D(1 + r(D))]/dD · (1 − F − Bf) = 1 + r₀`
  (`footnote_9_51_implicit`).
* **Investment.** `W` (`DebtModel.W`, `claim_9_7_c`); (9.18) (`eq_9_18`); `dW/dE = Bf(x)·dx/dD`
  `≥ 0`, strictly iff `Bf(x) > 0` (`claim_9_7_d`); debt and interest rate fall with equity
  (`claim_9_7_d_rate`); with `B = 0` the derivative is `0` (`claim_9_7_d_counterexample`).
* **Predation** (p. 379). `W` is monotone in equity, so predation that lowers equity is
  successful below a threshold (`claim_9_7_f`), and firm 1 preys iff its first-period loss is at
  most the discounted monopoly gain (`claim_9_7_f_worthwhile`). Footnote 53: once `W(E) < 0` the
  firm and the bank jointly gain by not going through with the project (`footnote_9_53`).

Departures (see the corrections file): Telser's informal argument is formalised with the
predator's preying strategy taken as given; `dW/dE > 0` needs `Bf > 0` (with `B = 0` the
derivative vanishes); the positivity of `dW/dE` follows from footnote 51's assumption
`1 − F − Bf > 0` and `1 + r₀ > 0`; "derivative negative if `B` is small" is proved at `B = 0`;
"close to `Π̄`" is quantified by bounds on `f`. The optimality of debt contracts (Diamond,
Gale-Hellwig, Townsend) is only cited and is OPEN.
-/

namespace TIO.InformationStrategicBehavior

/-! ### Telser's argument (p. 377) -/

/-- Payoff of a financially constrained firm that stays `s` periods while being preyed upon
(loss `ℓ` per period, discount factor `δ`) and then exits (Tirole, §9.7, p. 377). -/
def telserPayoff (ℓ δ : ℝ) (s : ℕ) : ℝ := -(ℓ * ∑ t ∈ Finset.range s, δ ^ t)

/-- **Claim** (Tirole, §9.7, p. 377; Telser 1966). A financially constrained firm that knows it
will be preyed upon (loss `ℓ > 0` per period) as long as it stays quits as early as possible:
staying `s` periods is strictly worse than exiting at once unless `s = 0`; and with an entry
cost `e ≥ 0` it (weakly) prefers not to enter, strictly if `e > 0` or `s ≥ 1`. Hence predation
does not occur in equilibrium. -/
theorem claim_9_7_a (ℓ δ e : ℝ) (hℓ : 0 < ℓ) (hδ : 0 < δ) (he : 0 ≤ e) (s : ℕ) :
    telserPayoff ℓ δ s ≤ telserPayoff ℓ δ 0 ∧
      (telserPayoff ℓ δ s = telserPayoff ℓ δ 0 ↔ s = 0) ∧
      -e + telserPayoff ℓ δ s ≤ 0 ∧ (-e + telserPayoff ℓ δ s = 0 ↔ e = 0 ∧ s = 0) := by
  have hsum : 0 ≤ ∑ t ∈ Finset.range s, δ ^ t :=
    Finset.sum_nonneg (fun t _ => (pow_pos hδ t).le)
  have hpos : s ≠ 0 → 0 < ∑ t ∈ Finset.range s, δ ^ t := by
    intro hs
    exact Finset.sum_pos (fun t _ => pow_pos hδ t) (Finset.nonempty_range_iff.mpr hs)
  have h0 : telserPayoff ℓ δ 0 = 0 := by simp [telserPayoff]
  have hle : telserPayoff ℓ δ s ≤ 0 := by
    unfold telserPayoff; nlinarith [mul_nonneg hℓ.le hsum]
  have hiff : telserPayoff ℓ δ s = 0 ↔ s = 0 := by
    constructor
    · intro h
      by_contra hs
      have := mul_pos hℓ (hpos hs)
      unfold telserPayoff at h; linarith
    · intro hs; subst hs; exact h0
  refine ⟨h0 ▸ hle, h0 ▸ hiff, by linarith, ?_⟩
  constructor
  · intro h
    have h1 : e = 0 := by linarith
    exact ⟨h1, hiff.mp (by linarith)⟩
  · rintro ⟨h1, h2⟩
    rw [h1, hiff.mpr h2]; ring

/-! ### The entrepreneur-bank debt model (p. 378) -/

/-- **Model** (Tirole, §9.7, p. 378). Random profit `Π̃ ∈ [Π̲, Π̄]` (`lo`, `hi`) with cdf `F`
and continuous density `f = F'`. Only the values of `F` on `[Π̲, Π̄]` enter the model; `F` is
given on all of `ℝ` as a differentiable function for convenience. -/
structure DebtModel where
  /-- Lowest profit `Π̲`. -/
  lo : ℝ
  /-- Highest profit `Π̄`. -/
  hi : ℝ
  /-- Cumulative distribution function on `[Π̲, Π̄]`. -/
  F : ℝ → ℝ
  /-- Density. -/
  f : ℝ → ℝ
  lo_lt_hi : lo < hi
  hasDeriv : ∀ x, HasDerivAt F (f x) x
  cont : Continuous f
  F_lo : F lo = 0
  F_hi : F hi = 1
  f_nonneg : ∀ x ∈ Set.Icc lo hi, 0 ≤ f x

namespace DebtModel

variable (M : DebtModel)

/-- The entrepreneur's expected profit `U(D, r) = ∫_{D(1+r)}^{Π̄} [Π̃ − D(1 + r)] f(Π̃) dΠ̃`
(Tirole, §9.7, p. 378). -/
noncomputable def U (D r : ℝ) : ℝ := ∫ t in D * (1 + r)..M.hi, (t - D * (1 + r)) * M.f t

/-- The bank's expected profit (9.16) (Tirole, §9.7, p. 378), with bankruptcy cost `B`:
`V(D, r) = (1 + r)D(1 − F(D(1 + r))) + ∫_{Π̲}^{D(1+r)} (Π̃ − B) f(Π̃) dΠ̃`. -/
noncomputable def V (B D r : ℝ) : ℝ :=
  (1 + r) * D * (1 - M.F (D * (1 + r))) + ∫ t in M.lo..D * (1 + r), (t - B) * M.f t

/-- Expected profit `EΠ̃ = ∫_{Π̲}^{Π̄} Π̃ f(Π̃) dΠ̃` (Tirole, §9.7, p. 378). -/
noncomputable def EProfit : ℝ := ∫ t in M.lo..M.hi, t * M.f t

/-- The entrepreneur's net benefit from the project (Tirole, §9.7, p. 378):
`W = ∫_{(K−E)(1+r)}^{Π̄} [Π̃ − (1 + r)(K − E)] f(Π̃) dΠ̃ − (1 + r₀)E`. -/
noncomputable def W (r0 K E r : ℝ) : ℝ :=
  (∫ t in (K - E) * (1 + r)..M.hi, (t - (1 + r) * (K - E)) * M.f t) - (1 + r0) * E

/-- `∫_a^b f = F(b) − F(a)`. -/
theorem integral_f (a b : ℝ) : ∫ t in a..b, M.f t = M.F b - M.F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => M.hasDeriv x)
    (M.cont.intervalIntegrable a b)

/-- `∫_a^b (t − c) f(t) dt = ∫_a^b t f(t) dt − c (F(b) − F(a))`. -/
theorem integral_sub_mul (a b c : ℝ) :
    ∫ t in a..b, (t - c) * M.f t = (∫ t in a..b, t * M.f t) - c * (M.F b - M.F a) := by
  have h : (fun t => (t - c) * M.f t) = fun t => t * M.f t - c * M.f t := by
    funext t; ring
  have i1 : IntervalIntegrable (fun t => t * M.f t) MeasureTheory.volume a b :=
    (continuous_id.mul M.cont).intervalIntegrable a b
  have i2 : IntervalIntegrable (fun t => c * M.f t) MeasureTheory.volume a b :=
    (continuous_const.mul M.cont).intervalIntegrable a b
  rw [h, intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul, integral_f]

/-- `∫_a^b (c − t) f(t) dt = c (F(b) − F(a)) − ∫_a^b t f(t) dt`. -/
theorem integral_const_sub_mul (a b c : ℝ) :
    ∫ t in a..b, (c - t) * M.f t = c * (M.F b - M.F a) - ∫ t in a..b, t * M.f t := by
  have h : (fun t => (c - t) * M.f t) = fun t => -((t - c) * M.f t) := by
    funext t; ring
  rw [h, intervalIntegral.integral_neg, integral_sub_mul]; ring

/-- The identity behind (9.18) (Tirole, §9.7, p. 378): `U(D, r) + V(D, r) = EΠ̃ − B F(D(1 + r))`.
-/
theorem U_add_V (B D r : ℝ) : M.U D r + M.V B D r = M.EProfit - B * M.F (D * (1 + r)) := by
  unfold U V EProfit
  have i1 : IntervalIntegrable (fun t => t * M.f t) MeasureTheory.volume M.lo (D * (1 + r)) :=
    (continuous_id.mul M.cont).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => t * M.f t) MeasureTheory.volume (D * (1 + r)) M.hi :=
    (continuous_id.mul M.cont).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    integral_sub_mul, integral_sub_mul, M.F_lo, M.F_hi]
  ring

/-- **Claim** (Tirole, §9.7, p. 378). The entrepreneur's expected profit `U(D, r)` is the
expectation of his payoff `max(Π̃ − D(1 + r), 0)` (he repays `D(1 + r)` if he can, and keeps
nothing when bankrupt), for `D(1 + r) ∈ [Π̲, Π̄]`. -/
theorem claim_9_7_b (D r : ℝ) (hx : D * (1 + r) ∈ Set.Icc M.lo M.hi) :
    M.U D r = ∫ t in M.lo..M.hi, max (t - D * (1 + r)) 0 * M.f t := by
  set x := D * (1 + r) with hxdef
  have hc : Continuous fun t => max (t - x) 0 * M.f t :=
    ((continuous_id.sub continuous_const).max continuous_const).mul M.cont
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable M.lo x)
    (hc.intervalIntegrable x M.hi)]
  have h1 : ∫ t in M.lo..x, max (t - x) 0 * M.f t = 0 := by
    have : Set.EqOn (fun t => max (t - x) 0 * M.f t) (fun _ => 0) (Set.uIcc M.lo x) := by
      intro t ht
      rw [Set.uIcc_of_le hx.1] at ht
      simp only
      rw [max_eq_right (by linarith [ht.2]), zero_mul]
    rw [intervalIntegral.integral_congr this, intervalIntegral.integral_zero]
  have h2 : ∫ t in x..M.hi, max (t - x) 0 * M.f t = ∫ t in x..M.hi, (t - x) * M.f t := by
    refine intervalIntegral.integral_congr ?_
    intro t ht
    rw [Set.uIcc_of_le hx.2] at ht
    simp only
    rw [max_eq_left (by linarith [ht.1])]
  rw [h1, h2, zero_add]
  rfl

/-- **Equation (9.16)** (Tirole, §9.7, p. 378). The bank's expected profit `V(D, r)` is the
expectation of its payoff: `D(1 + r)` when `Π̃ ≥ D(1 + r)` and `Π̃ − B` (it has priority in
bankruptcy and bears the bankruptcy cost `B`) when `Π̃ < D(1 + r)`, for `D(1 + r) ∈ [Π̲, Π̄]`. -/
theorem eq_9_16 (B D r : ℝ) (hx : D * (1 + r) ∈ Set.Icc M.lo M.hi) :
    M.V B D r = ∫ t in M.lo..M.hi,
      (if t < D * (1 + r) then t - B else D * (1 + r)) * M.f t := by
  set x := D * (1 + r) with hxdef
  set g := fun t => (if t < x then t - B else x) * M.f t with hg
  have hc1 : Continuous fun t => (t - B) * M.f t := (continuous_id.sub continuous_const).mul M.cont
  have hc2 : Continuous fun t => x * M.f t := continuous_const.mul M.cont
  have e1 : Set.EqOn g (fun t => (t - B) * M.f t) (Set.uIoo M.lo x) := by
    intro t ht
    rw [Set.uIoo_of_le hx.1] at ht
    simp only [hg]
    simp only [ht.2, ↓reduceIte]
  have e2 : Set.EqOn g (fun t => x * M.f t) (Set.uIoo x M.hi) := by
    intro t ht
    rw [Set.uIoo_of_le hx.2] at ht
    simp only [hg]
    simp only [not_lt.mpr ht.1.le, ↓reduceIte]
  have i1 : IntervalIntegrable g MeasureTheory.volume M.lo x :=
    (hc1.intervalIntegrable M.lo x).congr_uIoo (fun t ht => (e1 ht).symm)
  have i2 : IntervalIntegrable g MeasureTheory.volume x M.hi :=
    (hc2.intervalIntegrable x M.hi).congr_uIoo (fun t ht => (e2 ht).symm)
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_congr_uIoo e1, intervalIntegral.integral_congr_uIoo e2,
    intervalIntegral.integral_const_mul, integral_f, M.F_hi]
  unfold V
  rw [← hxdef]
  ring

/-- `V(D, r) = (1 + r)D − ∫_{Π̲}^{D(1+r)} [D(1 + r) + B − Π̃] f(Π̃) dΠ̃`. -/
theorem V_eq_sub (B D r : ℝ) :
    M.V B D r = (1 + r) * D - ∫ t in M.lo..D * (1 + r), (D * (1 + r) + B - t) * M.f t := by
  unfold V
  rw [integral_sub_mul, integral_const_sub_mul, M.F_lo]
  ring

/-- **Footnote 51** (Tirole, p. 378), weak form: with `B ≥ 0` and `D(1 + r) ∈ [Π̲, Π̄]` the
bank earns at most `(1 + r)D`, so a zero-profit rate satisfies `r ≥ r₀` (for `D > 0`). -/
theorem footnote_9_51_rate_le (B D r r0 : ℝ) (hB : 0 ≤ B) (hD : 0 < D)
    (hx : D * (1 + r) ∈ Set.Icc M.lo M.hi) (hzero : M.V B D r = (1 + r0) * D) : r0 ≤ r := by
  have hint : 0 ≤ ∫ t in M.lo..D * (1 + r), (D * (1 + r) + B - t) * M.f t := by
    refine intervalIntegral.integral_nonneg hx.1 (fun t ht => ?_)
    exact mul_nonneg (by linarith [ht.2]) (M.f_nonneg t ⟨ht.1, ht.2.trans hx.2⟩)
  rw [V_eq_sub] at hzero
  have : (1 + r0) * D ≤ (1 + r) * D := by linarith
  linarith [le_of_mul_le_mul_right this hD]

/-- **Footnote 51** (Tirole, p. 378). The zero-profit rate of (9.17) exceeds `r₀`: the bank gets
`r` when `Π̃` is high and less than `r` in bankruptcy. Precisely: if `D > 0`, `B > 0`,
`D(1 + r) ∈ [Π̲, Π̄]` and bankruptcy has positive probability `F(D(1 + r)) > 0`, then
`V(D, r) = (1 + r₀)D` implies `r > r₀`. -/
theorem footnote_9_51_rate (B D r r0 : ℝ) (hB : 0 < B) (hD : 0 < D)
    (hx : D * (1 + r) ∈ Set.Icc M.lo M.hi) (hF : 0 < M.F (D * (1 + r)))
    (hzero : M.V B D r = (1 + r0) * D) : r0 < r := by
  have hmono : ∫ t in M.lo..D * (1 + r), B * M.f t ≤
      ∫ t in M.lo..D * (1 + r), (D * (1 + r) + B - t) * M.f t := by
    refine intervalIntegral.integral_mono_on hx.1
      ((continuous_const.mul M.cont).intervalIntegrable _ _)
      (((continuous_const.sub continuous_id).mul M.cont).intervalIntegrable _ _) ?_
    intro t ht
    exact mul_le_mul_of_nonneg_right (by linarith [ht.2])
      (M.f_nonneg t ⟨ht.1, ht.2.trans hx.2⟩)
  rw [intervalIntegral.integral_const_mul, integral_f, M.F_lo, sub_zero] at hmono
  rw [V_eq_sub] at hzero
  have : (1 + r0) * D < (1 + r) * D := by nlinarith [mul_pos hB hF]
  linarith [lt_of_mul_lt_mul_right this hD.le]

/-- **Footnote 51** (Tirole, p. 378). The derivative of `V` with respect to `r` is
`D[1 − F(D(1 + r)) − B f(D(1 + r))]`, proportional to `1 − F − Bf`. -/
theorem footnote_9_51_deriv (B D r : ℝ) :
    HasDerivAt (fun s => M.V B D s)
      (D * (1 - M.F (D * (1 + r)) - B * M.f (D * (1 + r)))) r := by
  have hx : HasDerivAt (fun s : ℝ => D * (1 + s)) D r := by
    simpa using ((hasDerivAt_id r).const_add 1).const_mul D
  have hA : HasDerivAt (fun s : ℝ => (1 + s) * D) D r := by
    simpa using ((hasDerivAt_id r).const_add 1).mul_const D
  have hF := (M.hasDeriv (D * (1 + r))).comp r hx
  have hg : Continuous fun t => (t - B) * M.f t := (continuous_id.sub continuous_const).mul M.cont
  have hI := (hg.integral_hasStrictDerivAt M.lo (D * (1 + r))).hasDerivAt.comp r hx
  have h := (hA.mul ((hasDerivAt_const r (1 : ℝ)).sub hF)).add hI
  refine h.congr_deriv ?_
  simp only [Pi.sub_apply, Function.comp_apply]
  ring

/-- **Footnote 51** (Tirole, p. 378): `∂V/∂D = (1 + r)[1 − F(D(1 + r)) − B f(D(1 + r))]`. -/
theorem footnote_9_51_derivD (B D r : ℝ) :
    HasDerivAt (fun E => M.V B E r)
      ((1 + r) * (1 - M.F (D * (1 + r)) - B * M.f (D * (1 + r)))) D := by
  have hx : HasDerivAt (fun E : ℝ => E * (1 + r)) (1 + r) D := by
    simpa using (hasDerivAt_id D).mul_const (1 + r)
  have hA : HasDerivAt (fun E : ℝ => (1 + r) * E) (1 + r) D := by
    simpa using (hasDerivAt_id D).const_mul (1 + r)
  have hF := (M.hasDeriv (D * (1 + r))).comp D hx
  have hg : Continuous fun t => (t - B) * M.f t := (continuous_id.sub continuous_const).mul M.cont
  have hI := (hg.integral_hasStrictDerivAt M.lo (D * (1 + r))).hasDerivAt.comp D hx
  have h := (hA.mul ((hasDerivAt_const D (1 : ℝ)).sub hF)).add hI
  refine h.congr_deriv ?_
  simp only [Pi.sub_apply, Function.comp_apply]
  ring

/-- **Footnote 51** (Tirole, p. 378). At a zero-profit point `V(D, r) = (1 + r₀)D` with `D ≠ 0`,
the derivative of `V(D, r) − (1 + r₀)D` with respect to `D` equals
`−[x B f(x) + ∫_{Π̲}^{x} (Π̃ − B) f(Π̃) dΠ̃]/D`, `x = D(1 + r)`. -/
theorem footnote_9_51_derivD_zero_profit (B D r r0 : ℝ) (hD : D ≠ 0)
    (hzero : M.V B D r = (1 + r0) * D) :
    (1 + r) * (1 - M.F (D * (1 + r)) - B * M.f (D * (1 + r))) - (1 + r0) =
      -(D * (1 + r) * B * M.f (D * (1 + r)) +
        ∫ t in M.lo..D * (1 + r), (t - B) * M.f t) / D := by
  unfold V at hzero
  have h1 : 1 + r0 = ((1 + r) * D * (1 - M.F (D * (1 + r))) +
      ∫ t in M.lo..D * (1 + r), (t - B) * M.f t) / D := by
    rw [hzero]; field_simp
  rw [h1]
  field_simp
  ring

/-- **Footnote 51** (Tirole, p. 378). "The derivative of `V(D, r) − (1 + r₀)D` with respect to
`D` is negative if, e.g., `B` is small": at `B = 0`, with `Π̲ > 0`, `D > 0`,
`D(1 + r) ∈ [Π̲, Π̄]` and `F(D(1 + r)) > 0`, the derivative at a zero-profit point is negative.
-/
theorem footnote_9_51_derivD_neg (D r r0 : ℝ) (hlo : 0 < M.lo) (hD : 0 < D)
    (hx : D * (1 + r) ∈ Set.Icc M.lo M.hi) (hF : 0 < M.F (D * (1 + r)))
    (hzero : M.V 0 D r = (1 + r0) * D) :
    (1 + r) * (1 - M.F (D * (1 + r)) - 0 * M.f (D * (1 + r))) - (1 + r0) < 0 := by
  rw [M.footnote_9_51_derivD_zero_profit 0 D r r0 hD.ne' hzero]
  have hmono : ∫ t in M.lo..D * (1 + r), M.lo * M.f t ≤
      ∫ t in M.lo..D * (1 + r), (t - 0) * M.f t := by
    refine intervalIntegral.integral_mono_on hx.1
      ((continuous_const.mul M.cont).intervalIntegrable _ _)
      (((continuous_id.sub continuous_const).mul M.cont).intervalIntegrable _ _) ?_
    intro t ht
    exact mul_le_mul_of_nonneg_right (by linarith [ht.1])
      (M.f_nonneg t ⟨ht.1, ht.2.trans hx.2⟩)
  rw [intervalIntegral.integral_const_mul, integral_f, M.F_lo, sub_zero] at hmono
  have hpos : 0 < D * (1 + r) * 0 * M.f (D * (1 + r)) +
      ∫ t in M.lo..D * (1 + r), (t - 0) * M.f t := by
    nlinarith [mul_pos hlo hF]
  rw [neg_div]
  exact neg_neg_of_pos (div_pos hpos hD)

/-- **Footnote 51** (Tirole, p. 378). "If the sum to be reimbursed, `D(1 + r)`, is close to the
maximum profit `Π̄`, the profit decreases with `r` (assuming that `f` is bounded away from
zero)". Precisely: if `D > 0`, `B > 0`, `x = D(1 + r) ∈ [Π̲, Π̄]`, `f(x) ≥ m > 0`, `f ≤ M̄` on
`[x, Π̄]` and `M̄(Π̄ − x) < Bm`, then `∂V/∂r < 0`. -/
theorem footnote_9_51_decreasing (B D r m Mf : ℝ) (hB : 0 < B) (hD : 0 < D)
    (hx : D * (1 + r) ∈ Set.Icc M.lo M.hi) (hm : m ≤ M.f (D * (1 + r)))
    (hMf : ∀ t ∈ Set.Icc (D * (1 + r)) M.hi, M.f t ≤ Mf)
    (hclose : Mf * (M.hi - D * (1 + r)) < B * m) :
    D * (1 - M.F (D * (1 + r)) - B * M.f (D * (1 + r))) < 0 := by
  have hmono : ∫ t in D * (1 + r)..M.hi, M.f t ≤ ∫ t in D * (1 + r)..M.hi, Mf :=
    intervalIntegral.integral_mono_on hx.2 (M.cont.intervalIntegrable _ _)
      intervalIntegrable_const hMf
  rw [integral_f, intervalIntegral.integral_const, smul_eq_mul, M.F_hi] at hmono
  have : 1 - M.F (D * (1 + r)) - B * M.f (D * (1 + r)) < 0 := by
    nlinarith [mul_le_mul_of_nonneg_left hm hB.le]
  exact mul_neg_of_pos_of_neg hD this

/-- **Claim** (Tirole, §9.7, p. 378). The entrepreneur invests only if his expected profit
`U(K − E, r)` covers the opportunity cost `(1 + r₀)E` of his equity, i.e. iff `W ≥ 0`, where `W`
is the printed integral expression (which equals `U(K − E, r) − (1 + r₀)E`). -/
theorem claim_9_7_c (r0 K E r : ℝ) :
    M.W r0 K E r = M.U (K - E) r - (1 + r0) * E ∧
      (0 ≤ M.W r0 K E r ↔ (1 + r0) * E ≤ M.U (K - E) r) := by
  have h : M.W r0 K E r = M.U (K - E) r - (1 + r0) * E := by
    unfold W U
    congr 1
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    ring
  refine ⟨h, ?_⟩
  rw [h]
  constructor <;> intro h' <;> linarith

/-- **Equation (9.18)** (Tirole, §9.7, p. 378). Under the bank's zero-profit condition (9.17)
`V(K − E, r) = (1 + r₀)(K − E)`, `W = [EΠ̃ − (1 + r₀)K] − [B F((1 + r)(K − E))]`: the project's
net value in a perfect financial world minus the expected bankruptcy cost. -/
theorem eq_9_18 (B r0 K E r : ℝ) (hzero : M.V B (K - E) r = (1 + r0) * (K - E)) :
    M.W r0 K E r = (M.EProfit - (1 + r0) * K) - B * M.F ((1 + r) * (K - E)) := by
  rw [(M.claim_9_7_c r0 K E r).1]
  have h := M.U_add_V B (K - E) r
  rw [mul_comm (K - E)] at h
  linarith

/-- **Footnote 53** (Tirole, p. 379). For any loan terms `(D, r)` with `D = K − E`, the joint
surplus of the entrepreneur and the bank from going through with the project is
`U + V − (1 + r₀)K = EΠ̃ − (1 + r₀)K − B F(D(1 + r))`; at the zero-profit terms it equals `W(E)`,
so when `W(E) < 0` (after predation) the two gain by renegotiating and not investing (joint
surplus `0`): a long-term contract to finance the project whatever `E` is not credible. -/
theorem footnote_9_53 (B r0 K E r : ℝ) (hzero : M.V B (K - E) r = (1 + r0) * (K - E)) :
    M.U (K - E) r + M.V B (K - E) r - (1 + r0) * K = M.W r0 K E r ∧
      (M.W r0 K E r < 0 → M.U (K - E) r + M.V B (K - E) r - (1 + r0) * K < 0) := by
  have h : M.U (K - E) r + M.V B (K - E) r - (1 + r0) * K = M.W r0 K E r := by
    rw [M.eq_9_18 B r0 K E r hzero, M.U_add_V, mul_comm (K - E)]
    ring
  exact ⟨h, fun hW => h ▸ hW⟩

end DebtModel

/-! ### The zero-profit rate `r(D)` of (9.17) -/

/-- **Assumption** of (9.17) (Tirole, §9.7, p. 378, with footnote 51). For debt levels
`D ∈ (d₀, d₁)` (with `d₀ ≥ 0`), `r(D)` solves the zero-profit condition `V(D, r) = (1 + r₀)D`,
with `D(1 + r(D)) ∈ [Π̲, Π̄]` in the relevant range `1 − F − Bf > 0`, uniquely among rates in that
range; `r` is differentiable with `dr/dD > 0`. -/
structure ZeroProfitRate (M : DebtModel) (B r0 d₀ d₁ : ℝ) where
  /-- The rate of interest `r(D)`. -/
  r : ℝ → ℝ
  /-- Its derivative `dr/dD`. -/
  r' : ℝ → ℝ
  d₀_nonneg : 0 ≤ d₀
  zeroProfit : ∀ D ∈ Set.Ioo d₀ d₁, M.V B D (r D) = (1 + r0) * D
  inRange : ∀ D ∈ Set.Ioo d₀ d₁, D * (1 + r D) ∈ Set.Icc M.lo M.hi
  relevant : ∀ D ∈ Set.Ioo d₀ d₁, 0 < 1 - M.F (D * (1 + r D)) - B * M.f (D * (1 + r D))
  unique : ∀ D ∈ Set.Ioo d₀ d₁, ∀ s, D * (1 + s) ∈ Set.Icc M.lo M.hi →
    0 < 1 - M.F (D * (1 + s)) - B * M.f (D * (1 + s)) → M.V B D s = (1 + r0) * D → s = r D
  hasDeriv : ∀ D ∈ Set.Ioo d₀ d₁, HasDerivAt r (r' D) D
  r'_pos : ∀ D ∈ Set.Ioo d₀ d₁, 0 < r' D

namespace ZeroProfitRate

variable {M : DebtModel} {B r0 d₀ d₁ : ℝ} (R : ZeroProfitRate M B r0 d₀ d₁)

/-- The amount to be reimbursed `x(D) = D(1 + r(D))` has derivative `(1 + r(D)) + D r'(D)`. -/
theorem hasDerivAt_repay (D : ℝ) (hD : D ∈ Set.Ioo d₀ d₁) :
    HasDerivAt (fun E => E * (1 + R.r E)) ((1 + R.r D) + D * R.r' D) D := by
  have h := (hasDerivAt_id D).mul ((R.hasDeriv D hD).const_add 1)
  refine h.congr_deriv ?_
  simp

end ZeroProfitRate

open ZeroProfitRate

/-- **Footnote 51** (Tirole, p. 378). Along the zero-profit rate `r(D)`, differentiating (9.17)
gives `[(1 + r(D)) + D r'(D)]·[1 − F(x) − B f(x)] = 1 + r₀`, `x = D(1 + r(D))`; in the relevant
range the amount to be reimbursed therefore increases with `D` when `1 + r₀ > 0`. -/
theorem footnote_9_51_implicit {M : DebtModel} {B r0 d₀ d₁ : ℝ}
    (R : ZeroProfitRate M B r0 d₀ d₁) (D : ℝ) (hD : D ∈ Set.Ioo d₀ d₁) :
    ((1 + R.r D) + D * R.r' D) *
      (1 - M.F (D * (1 + R.r D)) - B * M.f (D * (1 + R.r D))) = 1 + r0 := by
  have hx := R.hasDerivAt_repay D hD
  have hA : HasDerivAt (fun E => (1 + R.r E) * E) (R.r' D * D + (1 + R.r D)) D := by
    have h := ((R.hasDeriv D hD).const_add 1).mul (hasDerivAt_id D)
    refine h.congr_deriv ?_
    simp
  have hF := (M.hasDeriv (D * (1 + R.r D))).comp D hx
  have hg : Continuous fun t => (t - B) * M.f t := (continuous_id.sub continuous_const).mul M.cont
  have hI := (hg.integral_hasStrictDerivAt M.lo (D * (1 + R.r D))).hasDerivAt.comp D hx
  have hG := (hA.mul ((hasDerivAt_const D (1 : ℝ)).sub hF)).add hI
  have hlin : HasDerivAt (fun E => (1 + r0) * E) (1 + r0) D := by
    simpa using (hasDerivAt_id D).const_mul (1 + r0)
  have heq : (fun E => (1 + R.r E) * E * ((fun _ => (1 : ℝ)) E - (M.F ∘ fun E => E * (1 + R.r E)) E)
      + ((fun u => ∫ t in M.lo..u, (t - B) * M.f t) ∘ fun E => E * (1 + R.r E)) E)
      =ᶠ[nhds D] fun E => (1 + r0) * E := by
    filter_upwards [Ioo_mem_nhds hD.1 hD.2] with E hE
    have := R.zeroProfit E hE
    unfold DebtModel.V at this
    simpa only [Function.comp_apply] using this
  have := hG.unique (hlin.congr_of_eventuallyEq heq)
  rw [← this]
  simp only [Pi.sub_apply, Function.comp_apply]
  ring

/-- The amount to be reimbursed increases with debt along `r(D)`: `d[D(1 + r(D))]/dD > 0`
(from footnote 51's assumption `1 − F − Bf > 0` and `1 + r₀ > 0`). -/
theorem repay_deriv_pos {M : DebtModel} {B r0 d₀ d₁ : ℝ} (R : ZeroProfitRate M B r0 d₀ d₁)
    (hr0 : 0 < 1 + r0) (D : ℝ) (hD : D ∈ Set.Ioo d₀ d₁) : 0 < (1 + R.r D) + D * R.r' D := by
  have h := footnote_9_51_implicit R D hD
  have hrel := R.relevant D hD
  by_contra hneg
  rw [not_lt] at hneg
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg hrel.le]

/-- The entrepreneur's net benefit as a function of his equity, at the zero-profit rate
`r(K − E)` (Tirole, §9.7, p. 378). -/
noncomputable def ZeroProfitRate.Wfun {M : DebtModel} {B r0 d₀ d₁ : ℝ}
    (R : ZeroProfitRate M B r0 d₀ d₁) (K E : ℝ) : ℝ :=
  M.W r0 K E (R.r (K - E))

/-- `W` along the zero-profit rate, written with (9.18) near any admissible equity level. -/
theorem wfun_eventually {M : DebtModel} {B r0 d₀ d₁ : ℝ} (R : ZeroProfitRate M B r0 d₀ d₁)
    (K E : ℝ) (hE : K - E ∈ Set.Ioo d₀ d₁) :
    (fun E' => R.Wfun K E') =ᶠ[nhds E] fun E' =>
      (M.EProfit - (1 + r0) * K) - B * M.F ((K - E') * (1 + R.r (K - E'))) := by
  have hopen : Set.Ioo (K - d₁) (K - d₀) ∈ nhds E :=
    Ioo_mem_nhds (by linarith [hE.2]) (by linarith [hE.1])
  filter_upwards [hopen] with E' hE'
  have hD : K - E' ∈ Set.Ioo d₀ d₁ := ⟨by linarith [hE'.2], by linarith [hE'.1]⟩
  unfold ZeroProfitRate.Wfun
  rw [M.eq_9_18 B r0 K E' _ (R.zeroProfit _ hD), mul_comm (1 + R.r (K - E'))]

/-- **Claim** (Tirole, §9.7, p. 378). Higher equity makes the project more attractive: at the
zero-profit rate, `dW/dE = B f(x)·[(1 + r(D)) + D r'(D)]` with `D = K − E`, `x = D(1 + r(D))`.
With `B ≥ 0` and `1 + r₀ > 0` this is `≥ 0`, and `> 0` iff `B f(x) > 0`. -/
theorem claim_9_7_d {M : DebtModel} {B r0 d₀ d₁ : ℝ} (R : ZeroProfitRate M B r0 d₀ d₁)
    (hB : 0 ≤ B) (hr0 : 0 < 1 + r0) (K E : ℝ) (hE : K - E ∈ Set.Ioo d₀ d₁) :
    HasDerivAt (fun E' => R.Wfun K E')
      (B * M.f ((K - E) * (1 + R.r (K - E))) * ((1 + R.r (K - E)) + (K - E) * R.r' (K - E)))
      E ∧
    0 ≤ B * M.f ((K - E) * (1 + R.r (K - E))) * ((1 + R.r (K - E)) + (K - E) * R.r' (K - E)) ∧
    (0 < B * M.f ((K - E) * (1 + R.r (K - E))) * ((1 + R.r (K - E)) + (K - E) * R.r' (K - E))
      ↔ 0 < B * M.f ((K - E) * (1 + R.r (K - E)))) := by
  have hz : HasDerivAt (fun E' : ℝ => K - E') (-1) E := by
    simpa using (hasDerivAt_id E).const_sub K
  have hx := (R.hasDerivAt_repay (K - E) hE).comp E hz
  have hF := (M.hasDeriv ((K - E) * (1 + R.r (K - E)))).comp E hx
  have h := (hasDerivAt_const E (M.EProfit - (1 + r0) * K)).sub (hF.const_mul B)
  have hd : HasDerivAt (fun E' => R.Wfun K E')
      (B * M.f ((K - E) * (1 + R.r (K - E))) * ((1 + R.r (K - E)) + (K - E) * R.r' (K - E)))
      E := (h.congr_of_eventuallyEq (wfun_eventually R K E hE)).congr_deriv (by ring)
  have hy := repay_deriv_pos R hr0 (K - E) hE
  have hf := M.f_nonneg _ (R.inRange (K - E) hE)
  refine ⟨hd, mul_nonneg (mul_nonneg hB hf) hy.le, ?_⟩
  exact mul_pos_iff_of_pos_right hy

/-- **Claim** (Tirole, §9.7, p. 378). "A higher equity lowers debt `(K − E)` as well as the rate
of interest": `r` is strictly increasing on the debt range (from `dr/dD > 0`), so the rate
`r(K − E)` strictly decreases with `E`. -/
theorem claim_9_7_d_rate {M : DebtModel} {B r0 d₀ d₁ : ℝ} (R : ZeroProfitRate M B r0 d₀ d₁) :
    StrictMonoOn R.r (Set.Ioo d₀ d₁) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo d₀ d₁)
    (fun D hD => (R.hasDeriv D hD).continuousAt.continuousWithinAt) ?_
  intro D hD
  rw [interior_Ioo] at hD
  rw [(R.hasDeriv D hD).deriv]
  exact R.r'_pos D hD

/-- **Claim** (Tirole, §9.7, p. 379). `W` is monotone in equity on the admissible range, so
predation that lowers firm 2's equity from `E₁` to `E₂ ≤ E₁` lowers `W`, and the region where
predation succeeds (`W < 0`: firm 2 does not continue) is a lower set of equity levels: if
`W(E₁) < 0` then `W(E₂) < 0`. -/
theorem claim_9_7_f {M : DebtModel} {B r0 d₀ d₁ : ℝ} (R : ZeroProfitRate M B r0 d₀ d₁)
    (hB : 0 ≤ B) (hr0 : 0 < 1 + r0) (K E₁ E₂ : ℝ) (h₁ : K - E₁ ∈ Set.Ioo d₀ d₁)
    (h₂ : K - E₂ ∈ Set.Ioo d₀ d₁) (h12 : E₂ ≤ E₁) :
    R.Wfun K E₂ ≤ R.Wfun K E₁ ∧ (R.Wfun K E₁ < 0 → R.Wfun K E₂ < 0) := by
  have hmono : MonotoneOn (fun E => R.Wfun K E) (Set.Ioo (K - d₁) (K - d₀)) := by
    have hd : ∀ E ∈ Set.Ioo (K - d₁) (K - d₀), K - E ∈ Set.Ioo d₀ d₁ :=
      fun E hE => ⟨by linarith [hE.2], by linarith [hE.1]⟩
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      (fun E hE => (claim_9_7_d R hB hr0 K E (hd E hE)).1.continuousAt.continuousWithinAt)
      (fun E hE => ?_) (fun E hE => ?_)
    · rw [interior_Ioo] at hE
      exact (claim_9_7_d R hB hr0 K E (hd E hE)).1.differentiableAt.differentiableWithinAt
    · rw [interior_Ioo] at hE
      rw [(claim_9_7_d R hB hr0 K E (hd E hE)).1.deriv]
      exact (claim_9_7_d R hB hr0 K E (hd E hE)).2.1
  have hle : R.Wfun K E₂ ≤ R.Wfun K E₁ :=
    hmono ⟨by linarith [h₂.2], by linarith [h₂.1]⟩ ⟨by linarith [h₁.2], by linarith [h₁.1]⟩ h12
  exact ⟨hle, fun h => lt_of_le_of_lt hle h⟩

/-- **Claim** (Tirole, §9.7, p. 379). If preying in period 1 drives firm 2 out (its `W` falls
below zero) while accommodation keeps it in, predation is worthwhile to firm 1 iff the
first-period profit loss `π₁ᵃ − π₁ᵖ` is offset by the discounted second-period gain from
becoming a monopolist `δ(πᵐ − πᵈ)`. -/
theorem claim_9_7_f_worthwhile (profAcc profPrey δ profMono profDuo : ℝ) :
    profAcc + δ * profDuo ≤ profPrey + δ * profMono ↔
      profAcc - profPrey ≤ δ * (profMono - profDuo) := by
  constructor <;> intro h <;> linarith

/-! ### The uniform instance -/

/-- Profit uniform on `[0, 1]`: `F(x) = x`, `f = 1` (Tirole, §9.7, instance). -/
noncomputable def uniformDebtModel : DebtModel where
  lo := 0
  hi := 1
  F := id
  f := fun _ => 1
  lo_lt_hi := zero_lt_one
  hasDeriv := fun x => hasDerivAt_id x
  cont := continuous_const
  F_lo := rfl
  F_hi := rfl
  f_nonneg := fun _ _ => zero_le_one

/-- In the uniform instance, `V(D, r) = (1 − B)x − x²/2` with `x = D(1 + r)`. -/
theorem uniform_V (B D r : ℝ) :
    uniformDebtModel.V B D r = (1 - B) * (D * (1 + r)) - (D * (1 + r)) ^ 2 / 2 := by
  unfold DebtModel.V
  rw [DebtModel.integral_sub_mul]
  have h : (∫ t in uniformDebtModel.lo..D * (1 + r), t * uniformDebtModel.f t) =
      ∫ t in (0 : ℝ)..D * (1 + r), t := by
    simp [uniformDebtModel]
  rw [h, integral_id]
  simp only [uniformDebtModel, id]
  ring

/-- The explicit zero-profit rate in the uniform instance (`c = 1 − B`, `a = 1 + r₀`):
`r(D) = 2a/(c + √(c² − 2aD)) − 1`. -/
noncomputable def uniformRateFn (B r0 : ℝ) (D : ℝ) : ℝ :=
  2 * (1 + r0) * (1 - B + √((1 - B) ^ 2 - 2 * (1 + r0) * D))⁻¹ - 1

/-- Its derivative `2a²/(s(c + s)²)`, `s = √(c² − 2aD)`. -/
noncomputable def uniformRateDeriv (B r0 : ℝ) (D : ℝ) : ℝ :=
  2 * (1 + r0) ^ 2 /
    (√((1 - B) ^ 2 - 2 * (1 + r0) * D) * (1 - B + √((1 - B) ^ 2 - 2 * (1 + r0) * D)) ^ 2)

/-- In the uniform instance, `D(1 + r(D)) = c − √(c² − 2aD)`. -/
theorem uniform_repay (B r0 D : ℝ) (hB1 : B < 1) (ha : 0 < 1 + r0)
    (hD1 : D < (1 - B) ^ 2 / (2 * (1 + r0))) :
    D * (1 + uniformRateFn B r0 D) = 1 - B - √((1 - B) ^ 2 - 2 * (1 + r0) * D) := by
  have hc : 0 < 1 - B := by linarith
  have hin : 0 ≤ (1 - B) ^ 2 - 2 * (1 + r0) * D := by
    rw [lt_div_iff₀ (by positivity)] at hD1; linarith
  have hs := Real.sq_sqrt hin
  have hspos := Real.sqrt_nonneg ((1 - B) ^ 2 - 2 * (1 + r0) * D)
  have hden : 0 < 1 - B + √((1 - B) ^ 2 - 2 * (1 + r0) * D) := by linarith
  unfold uniformRateFn
  set s := √((1 - B) ^ 2 - 2 * (1 + r0) * D)
  have hprod : (1 - B - s) * (1 - B + s) = 2 * (1 + r0) * D := by nlinarith
  calc D * (1 + (2 * (1 + r0) * (1 - B + s)⁻¹ - 1))
      = (2 * (1 + r0) * D) * (1 - B + s)⁻¹ := by ring
    _ = (1 - B - s) * (1 - B + s) * (1 - B + s)⁻¹ := by rw [hprod]
    _ = 1 - B - s := by field_simp

/-- **Instance** of the assumption of (9.17) (Tirole, §9.7, p. 378): profit uniform on `[0, 1]`,
`0 ≤ B < 1`, `1 + r₀ > 0`, debt `D ∈ (0, (1 − B)²/(2(1 + r₀)))`. -/
noncomputable def uniformRate (B r0 : ℝ) (hB0 : 0 ≤ B) (hB1 : B < 1) (ha : 0 < 1 + r0) :
    ZeroProfitRate uniformDebtModel B r0 0 ((1 - B) ^ 2 / (2 * (1 + r0))) where
  r := uniformRateFn B r0
  r' := uniformRateDeriv B r0
  d₀_nonneg := le_rfl
  zeroProfit := by
    intro D hD
    have hc : 0 < 1 - B := by linarith
    have hin : 0 ≤ (1 - B) ^ 2 - 2 * (1 + r0) * D := by
      have := hD.2; rw [lt_div_iff₀ (by positivity)] at this; linarith
    have hs := Real.sq_sqrt hin
    rw [uniform_V, uniform_repay B r0 D hB1 ha hD.2]
    nlinarith
  inRange := by
    intro D hD
    have hc : 0 < 1 - B := by linarith
    have hin : 0 ≤ (1 - B) ^ 2 - 2 * (1 + r0) * D := by
      have := hD.2; rw [lt_div_iff₀ (by positivity)] at this; linarith
    have hle : √((1 - B) ^ 2 - 2 * (1 + r0) * D) ≤ 1 - B := by
      rw [Real.sqrt_le_left hc.le]; nlinarith [mul_pos ha hD.1]
    rw [uniform_repay B r0 D hB1 ha hD.2]
    have hsn := Real.sqrt_nonneg ((1 - B) ^ 2 - 2 * (1 + r0) * D)
    exact ⟨by simp only [uniformDebtModel]; linarith,
      by simp only [uniformDebtModel]; linarith⟩
  relevant := by
    intro D hD
    have hpos : 0 < (1 - B) ^ 2 - 2 * (1 + r0) * D := by
      have := hD.2; rw [lt_div_iff₀ (by positivity)] at this; linarith
    rw [uniform_repay B r0 D hB1 ha hD.2]
    simp only [uniformDebtModel, id]
    have := Real.sqrt_pos.mpr hpos
    linarith
  unique := by
    intro D hD s hs hrel hV
    have hin : 0 ≤ (1 - B) ^ 2 - 2 * (1 + r0) * D := by
      have := hD.2; rw [lt_div_iff₀ (by positivity)] at this; linarith
    have hsq := Real.sq_sqrt hin
    have hspos := Real.sqrt_nonneg ((1 - B) ^ 2 - 2 * (1 + r0) * D)
    simp only [uniformDebtModel, id] at hrel
    rw [uniform_V] at hV
    have hx := uniform_repay B r0 D hB1 ha hD.2
    set y := √((1 - B) ^ 2 - 2 * (1 + r0) * D)
    have hprod : (D * (1 + s) - (1 - B - y)) * (2 * (1 - B) - D * (1 + s) - (1 - B - y)) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp hprod with h | h
    · have : D * (1 + s) = D * (1 + uniformRateFn B r0 D) := by rw [hx]; linarith
      have := mul_left_cancel₀ hD.1.ne' this
      linarith
    · nlinarith
  hasDeriv := by
    intro D hD
    have hpos : 0 < (1 - B) ^ 2 - 2 * (1 + r0) * D := by
      have := hD.2; rw [lt_div_iff₀ (by positivity)] at this; linarith
    have hspos := Real.sqrt_pos.mpr hpos
    have hc : 0 < 1 - B := by linarith
    have hin : HasDerivAt (fun E : ℝ => (1 - B) ^ 2 - 2 * (1 + r0) * E) (-(2 * (1 + r0))) D := by
      simpa using ((hasDerivAt_id D).const_mul (2 * (1 + r0))).const_sub ((1 - B) ^ 2)
    have hsq := hin.sqrt hpos.ne'
    have hden := hsq.const_add (1 - B)
    have hinv := hden.inv (by linarith)
    have h := (hinv.const_mul (2 * (1 + r0))).sub_const 1
    unfold uniformRateFn
    refine h.congr_deriv ?_
    unfold uniformRateDeriv
    field_simp
  r'_pos := by
    intro D hD
    have hpos : 0 < (1 - B) ^ 2 - 2 * (1 + r0) * D := by
      have := hD.2; rw [lt_div_iff₀ (by positivity)] at this; linarith
    have hspos := Real.sqrt_pos.mpr hpos
    have hc : 0 < 1 - B := by linarith
    unfold uniformRateDeriv
    positivity

/-- **Equation (9.17)** (Tirole, §9.7, p. 378), in the uniform instance with `0 ≤ B < 1`,
`1 + r₀ > 0`: for `0 < D < (1 − B)²/(2(1 + r₀))` the rate
`r(D) = 2(1 + r₀)/((1 − B) + √((1 − B)² − 2(1 + r₀)D)) − 1` satisfies `V(D, r(D)) = (1 + r₀)D`,
is the unique zero-profit rate in the relevant range, is strictly increasing in `D`, and
exceeds `r₀` when `B > 0` (footnote 51). -/
theorem eq_9_17 (B r0 : ℝ) (hB0 : 0 ≤ B) (hB1 : B < 1) (ha : 0 < 1 + r0) (D : ℝ)
    (hD : D ∈ Set.Ioo 0 ((1 - B) ^ 2 / (2 * (1 + r0)))) :
    uniformDebtModel.V B D (uniformRateFn B r0 D) = (1 + r0) * D ∧
      StrictMonoOn (uniformRateFn B r0) (Set.Ioo 0 ((1 - B) ^ 2 / (2 * (1 + r0)))) ∧
      (0 < B → r0 < uniformRateFn B r0 D) := by
  set R := uniformRate B r0 hB0 hB1 ha
  refine ⟨R.zeroProfit D hD, claim_9_7_d_rate R, fun hB => ?_⟩
  have hpos : 0 < (1 - B) ^ 2 - 2 * (1 + r0) * D := by
    have := hD.2; rw [lt_div_iff₀ (by positivity)] at this; linarith
  have hlt : √((1 - B) ^ 2 - 2 * (1 + r0) * D) < 1 - B := by
    rw [Real.sqrt_lt' (by linarith)]; nlinarith [mul_pos ha hD.1]
  have hx := uniform_repay B r0 D hB1 ha hD.2
  have hF : 0 < uniformDebtModel.F (D * (1 + uniformRateFn B r0 D)) := by
    change 0 < D * (1 + uniformRateFn B r0 D)
    rw [hx]; linarith
  exact uniformDebtModel.footnote_9_51_rate B D _ r0 hB hD.1 (R.inRange D hD) hF
    (R.zeroProfit D hD)

/-- **Footnote 51** (Tirole, p. 378). "For a given `D`, there may not exist a rate of interest
that satisfies the zero-profit constraint": with profit uniform on `[0, 1]`, `B = 1/2`,
`r₀ = 0` and `D = 1/4`, no `r` gives `V(D, r) = (1 + r₀)D`. -/
theorem footnote_9_51_nonexistence (r : ℝ) :
    uniformDebtModel.V (1 / 2) (1 / 4) r ≠ (1 + 0) * (1 / 4) := by
  rw [uniform_V]
  intro h
  nlinarith [sq_nonneg ((1 / 4 : ℝ) * (1 + r) - 1 / 2)]

/-- **Claim 9.7(d), strict version, instance** (Tirole, §9.7, p. 378): in the uniform instance
with `B = 1/2`, `r₀ = 0`, `K = 1/16`, the net benefit strictly increases with equity at
`E = 0`. -/
theorem claim_9_7_d_instance :
    0 < (1 / 2) * uniformDebtModel.f ((1 / 16 - 0) * (1 + uniformRateFn (1 / 2) 0 (1 / 16 - 0))) *
      ((1 + uniformRateFn (1 / 2) 0 (1 / 16 - 0)) +
        (1 / 16 - 0) * uniformRateDeriv (1 / 2) 0 (1 / 16 - 0)) := by
  have hD : (1 / 16 - 0 : ℝ) ∈ Set.Ioo 0 ((1 - 1 / 2) ^ 2 / (2 * (1 + 0))) := by norm_num
  have h := (claim_9_7_d (uniformRate (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (1 / 16) 0 hD).2.2
  exact h.mpr (by simp [uniformDebtModel])

/-- **Correction to Claim 9.7(d)** (Tirole, §9.7, p. 378). The book's `dW/dE > 0` fails without
bankruptcy costs: with profit uniform on `[0, 1]`, `B = 0`, `r₀ = 0`, `K = 1/4`, the derivative
of `W` with respect to equity at `E = 0` is `0`. -/
theorem claim_9_7_d_counterexample :
    HasDerivAt (fun E' => (uniformRate 0 0 le_rfl zero_lt_one (by norm_num)).Wfun (1 / 4) E')
      0 0 := by
  have hD : (1 / 4 - 0 : ℝ) ∈ Set.Ioo 0 ((1 - 0) ^ 2 / (2 * (1 + 0))) := by norm_num
  have h := (claim_9_7_d (uniformRate 0 0 le_rfl zero_lt_one (by norm_num))
    le_rfl (by norm_num) (1 / 4) 0 hD).1
  simpa using h

end TIO.InformationStrategicBehavior
