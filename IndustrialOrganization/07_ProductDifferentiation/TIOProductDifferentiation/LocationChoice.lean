/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOProductDifferentiation.LinearCity
import TIOProductDifferentiation.LinearCityGeneral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The linear city: product (location) choice

Tirole, *The Theory of Industrial Organization*, §7.1.1.2, pp. 281-282.

Two firms first choose locations simultaneously (firm 1 at `a`, firm 2 at `1 − b`), then prices
simultaneously; transport costs are quadratic. The second stage is the covered-market price
game of `TIOProductDifferentiation.LinearCityGeneral`, whose unique Nash equilibrium is
(7.7)-(7.8).

* `locPrice₁`, `locPrice₂`, `locProfit₁`, `locProfit₂`, `redProfit₁`, `eq_7_9`: the
  reduced-form profit (7.9) is the stage-2 equilibrium profit and equals
  `t(1 − a − b)(3 + a − b)²/18`.
* `claim_7_1_h_envelope`, `eq_7_10`, `eq_7_11`: the envelope theorem (`∂Π¹/∂p₁ = 0` at the
  price equilibrium), the demand effect (7.10) and the strategic effect (7.11), and
  `dΠ¹/da = (p₁ᶜ − c)(∂D₁/∂a + (∂D₁/∂p₂)(dp₂ᶜ/da))`; `claim_7_1_h_deriv`: this is negative
  for `a, b ≥ 0`, `a + b < 1`, also for the true stage-2 profit `locProfit₁`.
* `claim_7_1_h`: maximal differentiation `a = b = 0` is the unique equilibrium of Tirole's
  location game (firm 1 chooses `a ∈ [0, 1 − b)`, firm 2 `b ∈ [0, 1 − a)`);
  `claim_7_1_h_full`: in the location game on all of `[0, 1]²`, with leapfrogging allowed and
  the Bertrand profit `0` at a common location (`eq_7_4`), the equilibria are exactly the two
  extreme configurations.
* `claim_7_1_i`: the demand effect is positive for `a ≤ 1/2` and the strategic effect
  dominates.
* `claim_7_1_j`: with quadratic costs and consumers going to the nearer firm, the total
  transport cost is minimised exactly at locations `{1/4, 3/4}` (value `t/48`), whereas the
  market locations `0, 1` cost `t/12`; `claim_7_1_j_linear`: the same optimum `{1/4, 3/4}`
  with linear costs (value `t/8`, market `t/4`).
Exercise 7.2 (unequal costs, investment game) is in `TIOProductDifferentiation.CostInvestment`.

Departures (see `docs/corrections.md`): the location game is formalised both with Tirole's
ordered strategy space and on all of `[0, 1]²`; the social optimum is proved over all pairs of
locations in `[0, 1]`, for quadratic and for linear costs.
-/

namespace TIO.ProductDifferentiation

open MeasureTheory TIO.ShortRunPriceCompetition

/-! ### The reduced-form profit (7.9) -/

/-- Firm 1's stage-2 equilibrium price (7.7). -/
noncomputable def locPrice₁ (t c a b : ℝ) : ℝ := c + t * (1 - a - b) * (1 + (a - b) / 3)

/-- Firm 2's stage-2 equilibrium price (7.8). -/
noncomputable def locPrice₂ (t c a b : ℝ) : ℝ := c + t * (1 - a - b) * (1 + (b - a) / 3)

/-- Firm 1's stage-2 equilibrium profit at locations `a`, `1 − b`. -/
noncomputable def locProfit₁ (t c a b : ℝ) : ℝ :=
  quadProfit₁ t c a b (locPrice₁ t c a b) (locPrice₂ t c a b)

/-- Firm 2's stage-2 equilibrium profit at locations `a`, `1 − b`. -/
noncomputable def locProfit₂ (t c a b : ℝ) : ℝ :=
  quadProfit₂ t c a b (locPrice₂ t c a b) (locPrice₁ t c a b)

/-- The reduced form (7.9) as printed: `[p₁ᶜ − c] D₁[a, b, p₁ᶜ, p₂ᶜ]` with `D₁` the formula
(7.5). -/
noncomputable def redProfit₁ (t c a b : ℝ) : ℝ :=
  (locPrice₁ t c a b - c) * xq t a b (locPrice₁ t c a b) (locPrice₂ t c a b)

/-- The closed form `t(1 − a − b)(3 + a − b)²/18` of the reduced-form profit. -/
noncomputable def locR (t a b : ℝ) : ℝ := t * (1 - a - b) * (3 + a - b) ^ 2 / 18

theorem loc_xq_eqm {t c a b : ℝ} (ht : t ≠ 0) (hL : 1 - a - b ≠ 0) :
    xq t a b (locPrice₁ t c a b) (locPrice₂ t c a b) = (3 + a - b) / 6 := by
  unfold xq locPrice₁ locPrice₂; field_simp; ring

theorem loc_redProfit₁_eq {t c a b : ℝ} (ht : t ≠ 0) (hL : 1 - a - b ≠ 0) :
    redProfit₁ t c a b = locR t a b := by
  rw [redProfit₁, loc_xq_eqm ht hL, locPrice₁, locR]; ring

/-- The true stage-2 profit equals the printed reduced form whenever `a + b < 1` and
`|a − b| < 3`. -/
theorem loc_locProfit₁_eq {t c a b : ℝ} (ht : 0 < t) (hab : a + b < 1) (h1 : -3 < a - b)
    (h2 : a - b < 3) : locProfit₁ t c a b = redProfit₁ t c a b := by
  have hL : 1 - a - b ≠ 0 := (show 0 < 1 - a - b by linarith).ne'
  rw [locProfit₁, quadProfit₁, lc_demand₁ ht hab, redProfit₁, loc_xq_eqm ht.ne' hL,
    clamp01_of_mem (by linarith) (by linarith)]

theorem loc_locProfit₂_eq {t c a b : ℝ} (ht : 0 < t) (hab : a + b < 1) (h1 : -3 < a - b)
    (h2 : a - b < 3) : locProfit₂ t c a b = locR t b a := by
  have hL : 1 - a - b ≠ 0 := (show 0 < 1 - a - b by linarith).ne'
  rw [locProfit₂, quadProfit₂, lc_demand₂ ht hab, loc_xq_eqm ht.ne' hL,
    clamp01_of_mem (by linarith) (by linarith), locPrice₂, locR]
  ring

/-- **Equation (7.9)** (Tirole, §7.1.1.2, p. 281). Quadratic costs, `t > 0`, `a, b ≥ 0`,
`a + b < 1`: the stage-2 prices `(p₁ᶜ(a, b), p₂ᶜ(a, b))` are the unique price equilibrium, and
firm 1's profit there is the reduced form
`Π¹(a, b) = [p₁ᶜ(a, b) − c] D₁[a, b, p₁ᶜ(a, b), p₂ᶜ(a, b)]` with `D₁` from (7.5), which equals
`t(1 − a − b)(3 + a − b)²/18`; symmetrically `Π²(a, b) = t(1 − a − b)(3 + b − a)²/18`. -/
theorem eq_7_9 {t c a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < 1) :
    IsNashPair (quadProfit₁ t c a b) (quadProfit₂ t c a b) (locPrice₁ t c a b)
        (locPrice₂ t c a b) ∧
      (∀ p₁ p₂, IsNashPair (quadProfit₁ t c a b) (quadProfit₂ t c a b) p₁ p₂ →
        p₁ = locPrice₁ t c a b ∧ p₂ = locPrice₂ t c a b) ∧
      locProfit₁ t c a b = (locPrice₁ t c a b - c) * (a + (1 - a - b) / 2 +
        (locPrice₂ t c a b - locPrice₁ t c a b) / (2 * t * (1 - a - b))) ∧
      locProfit₁ t c a b = locR t a b ∧ locProfit₂ t c a b = locR t b a := by
  have hL : 1 - a - b ≠ 0 := (show 0 < 1 - a - b by linarith).ne'
  refine ⟨(claim_7_1_g ht ha hb hab _ _).2 ⟨rfl, rfl⟩,
    fun p₁ p₂ h => (claim_7_1_g ht ha hb hab p₁ p₂).1 h, ?_, ?_,
    loc_locProfit₂_eq ht hab (by linarith) (by linarith)⟩
  · rw [loc_locProfit₁_eq ht hab (by linarith) (by linarith)]; rfl
  · rw [loc_locProfit₁_eq ht hab (by linarith) (by linarith), loc_redProfit₁_eq ht.ne' hL]

/-! ### The envelope decomposition, (7.10) and (7.11) -/

theorem loc_hasDerivAt_xq_a {t a b p₁ p₂ : ℝ} (ht : t ≠ 0) (hL : 1 - a - b ≠ 0) :
    HasDerivAt (fun x => xq t x b p₁ p₂) (1 / 2 + (p₂ - p₁) / (2 * t * (1 - a - b) ^ 2)) a := by
  have hd : HasDerivAt (fun x => 2 * t * (1 - x - b)) (2 * t * (-1)) a :=
    (((hasDerivAt_id' a).const_sub 1).sub_const b).const_mul (2 * t)
  have hden : 2 * t * (1 - a - b) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero ht) hL
  have h := ((hasDerivAt_id' a).add ((((hasDerivAt_id' a).const_sub 1).sub_const b).div_const
    2)).add ((hasDerivAt_const a (p₂ - p₁)).div hd hden)
  unfold xq
  convert h using 1
  field_simp
  ring

theorem loc_hasDerivAt_xq_p₂ {t a b p₁ p₂ : ℝ} :
    HasDerivAt (fun q => xq t a b p₁ q) (1 / (2 * t * (1 - a - b))) p₂ := by
  have h := (((hasDerivAt_id' p₂).sub_const p₁).div_const (2 * t * (1 - a - b))).const_add
    (a + (1 - a - b) / 2)
  unfold xq
  convert h using 1

theorem loc_hasDerivAt_xq_p₁ {t a b p₁ p₂ : ℝ} :
    HasDerivAt (fun p => xq t a b p p₂) (-1 / (2 * t * (1 - a - b))) p₁ := by
  have h := (((hasDerivAt_const p₁ p₂).sub (hasDerivAt_id' p₁)).div_const
    (2 * t * (1 - a - b))).const_add (a + (1 - a - b) / 2)
  unfold xq
  convert h using 1
  ring

theorem loc_hasDerivAt_price₁ (t c a b : ℝ) :
    HasDerivAt (fun x => locPrice₁ t c x b) (-2 * t * (1 + a) / 3) a := by
  have h := (((((hasDerivAt_id' a).const_sub 1).sub_const b).const_mul t).mul
    ((((hasDerivAt_id' a).sub_const b).div_const 3).const_add 1)).const_add c
  unfold locPrice₁
  convert h using 1
  ring

theorem loc_hasDerivAt_price₂ (t c a b : ℝ) :
    HasDerivAt (fun x => locPrice₂ t c x b) (t * (-4 / 3 + 2 * a / 3)) a := by
  have h := (((((hasDerivAt_id' a).const_sub 1).sub_const b).const_mul t).mul
    ((((hasDerivAt_const a b).sub (hasDerivAt_id' a)).div_const 3).const_add 1)).const_add c
  unfold locPrice₂
  convert h using 1
  simp only [Pi.sub_apply]
  ring

theorem loc_hasDerivAt_locR (t a b : ℝ) :
    HasDerivAt (fun x => locR t x b) (-(t * (3 + a - b) * (1 + 3 * a + b)) / 18) a := by
  have h := (((((hasDerivAt_id' a).const_sub 1).sub_const b).const_mul t).mul
    ((((hasDerivAt_id' a).const_add 3).sub_const b).pow 2)).div_const 18
  unfold locR
  convert h using 1
  simp only [Pi.pow_apply]
  push_cast
  ring

/-- The reduced form (7.9) has derivative `−t(3 + a − b)(1 + 3a + b)/18` in `a`. -/
theorem loc_hasDerivAt_redProfit₁ {t c a b : ℝ} (ht : t ≠ 0) (hL : 1 - a - b ≠ 0) :
    HasDerivAt (fun x => redProfit₁ t c x b) (-(t * (3 + a - b) * (1 + 3 * a + b)) / 18) a := by
  have hev : ∀ᶠ x in nhds a, 1 - x - b ≠ 0 :=
    ((continuous_const.sub continuous_id).sub continuous_const).continuousAt.eventually_ne hL
  exact (loc_hasDerivAt_locR t a b).congr_of_eventuallyEq
    (hev.mono fun x hx => loc_redProfit₁_eq ht hx)

/-- **Equation (7.10)** (Tirole, §7.1.1.2, p. 281). The demand effect: for given prices,
`∂D₁/∂a = 1/2 + (p₂ − p₁)/2t(1 − a − b)²` (from (7.5)); at the prices (7.7)-(7.8) this is
`(3 − 5a − b)/6(1 − a − b)`. -/
theorem eq_7_10 {t c a b : ℝ} (ht : 0 < t) (hab : a + b < 1) :
    (∀ p₁ p₂, HasDerivAt (fun x => xq t x b p₁ p₂)
      (1 / 2 + (p₂ - p₁) / (2 * t * (1 - a - b) ^ 2)) a) ∧
      1 / 2 + (locPrice₂ t c a b - locPrice₁ t c a b) / (2 * t * (1 - a - b) ^ 2) =
        (3 - 5 * a - b) / (6 * (1 - a - b)) := by
  have hL : 1 - a - b ≠ 0 := (show 0 < 1 - a - b by linarith).ne'
  refine ⟨fun _ _ => loc_hasDerivAt_xq_a ht.ne' hL, ?_⟩
  unfold locPrice₁ locPrice₂
  field_simp
  ring

/-- **Equation (7.11)** (Tirole, §7.1.1.2, p. 281). The strategic effect:
`∂D₁/∂p₂ = 1/2t(1 − a − b)` (from (7.5)), `dp₂ᶜ/da = t(−4/3 + 2a/3)` (from (7.8)), and their
product is `(−2 + a)/3(1 − a − b)`. -/
theorem eq_7_11 {t c a b : ℝ} (ht : 0 < t) (hab : a + b < 1) :
    HasDerivAt (fun q => xq t a b (locPrice₁ t c a b) q) (1 / (2 * t * (1 - a - b)))
        (locPrice₂ t c a b) ∧
      HasDerivAt (fun x => locPrice₂ t c x b) (t * (-4 / 3 + 2 * a / 3)) a ∧
      1 / (2 * t * (1 - a - b)) * (t * (-4 / 3 + 2 * a / 3)) = (-2 + a) / (3 * (1 - a - b)) := by
  have hL : 1 - a - b ≠ 0 := (show 0 < 1 - a - b by linarith).ne'
  refine ⟨loc_hasDerivAt_xq_p₂, loc_hasDerivAt_price₂ t c a b, ?_⟩
  field_simp
  ring

/-- **Claim, envelope decomposition** (Tirole, §7.1.1.2, p. 281). At the price equilibrium
`∂Π¹/∂p₁ = 0`, so the total derivative of the reduced form (7.9),
`dΠ¹/da = (∂Π¹/∂p₁)(dp₁ᶜ/da) + (p₁ᶜ − c)(∂D₁/∂a + (∂D₁/∂p₂)(dp₂ᶜ/da))`, reduces to the demand
effect plus the strategic effect: `dΠ¹/da = (p₁ᶜ − c)(∂D₁/∂a + (∂D₁/∂p₂)(dp₂ᶜ/da))`. -/
theorem claim_7_1_h_envelope {t c a b : ℝ} (ht : 0 < t) (hab : a + b < 1) :
    HasDerivAt (fun p => (p - c) * xq t a b p (locPrice₂ t c a b)) 0 (locPrice₁ t c a b) ∧
      HasDerivAt (fun x => locPrice₁ t c x b) (-2 * t * (1 + a) / 3) a ∧
      HasDerivAt (fun x => redProfit₁ t c x b)
        (0 * (-2 * t * (1 + a) / 3) + (locPrice₁ t c a b - c) *
          ((1 / 2 + (locPrice₂ t c a b - locPrice₁ t c a b) / (2 * t * (1 - a - b) ^ 2)) +
            1 / (2 * t * (1 - a - b)) * (t * (-4 / 3 + 2 * a / 3)))) a := by
  have hL : 1 - a - b ≠ 0 := (show 0 < 1 - a - b by linarith).ne'
  refine ⟨?_, loc_hasDerivAt_price₁ t c a b, ?_⟩
  · have h := ((hasDerivAt_id' (locPrice₁ t c a b)).sub_const c).mul
      (loc_hasDerivAt_xq_p₁ (t := t) (a := a) (b := b) (p₂ := locPrice₂ t c a b))
    convert h using 1
    unfold xq locPrice₁ locPrice₂
    field_simp
    ring
  · convert loc_hasDerivAt_redProfit₁ (c := c) ht.ne' hL using 1
    unfold locPrice₁ locPrice₂
    field_simp
    ring

/-- **Claim** (Tirole, §7.1.1.2, p. 281): "`dΠ¹/da < 0`". For `t > 0`, `a, b ≥ 0`, `a + b < 1`:
the mark-up `p₁ᶜ − c` is positive, (7.10) + (7.11) `= −(1 + 3a + b)/6(1 − a − b) < 0`, and the
derivative of the reduced form, `−t(3 + a − b)(1 + 3a + b)/18`, is negative; the same holds for
the true stage-2 equilibrium profit `locProfit₁`. Firm 1 wants to move leftward. -/
theorem claim_7_1_h_deriv {t c a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b < 1) :
    0 < locPrice₁ t c a b - c ∧
      (3 - 5 * a - b) / (6 * (1 - a - b)) + (-2 + a) / (3 * (1 - a - b)) =
        -(1 + 3 * a + b) / (6 * (1 - a - b)) ∧
      -(1 + 3 * a + b) / (6 * (1 - a - b)) < 0 ∧
      HasDerivAt (fun x => redProfit₁ t c x b) (-(t * (3 + a - b) * (1 + 3 * a + b)) / 18) a ∧
      HasDerivAt (fun x => locProfit₁ t c x b) (-(t * (3 + a - b) * (1 + 3 * a + b)) / 18) a ∧
      -(t * (3 + a - b) * (1 + 3 * a + b)) / 18 < 0 := by
  have hL0 : 0 < 1 - a - b := by linarith
  have hL : 1 - a - b ≠ 0 := hL0.ne'
  have hR := loc_hasDerivAt_redProfit₁ (c := c) ht.ne' hL
  refine ⟨?_, ?_, ?_, hR, ?_, ?_⟩
  · unfold locPrice₁
    have : 0 < 1 + (a - b) / 3 := by linarith
    have := mul_pos (mul_pos ht hL0) this
    linarith
  · field_simp; ring
  · exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  · have hev : ∀ᶠ x in nhds a, x + b < 1 ∧ -3 < x - b ∧ x - b < 3 := by
      filter_upwards [eventually_lt_nhds (show a < 1 - b by linarith),
        eventually_gt_nhds (show b - 3 < a by linarith),
        eventually_lt_nhds (show a < b + 3 by linarith)] with x h1 h2 h3
      exact ⟨by linarith, by linarith, by linarith⟩
    exact hR.congr_of_eventuallyEq (hev.mono fun x hx => loc_locProfit₁_eq ht hx.1 hx.2.1 hx.2.2)
  · have : 0 < t * (3 + a - b) * (1 + 3 * a + b) :=
      mul_pos (mul_pos ht (by linarith)) (by linarith)
    linarith

/-! ### The location game: maximal differentiation (p. 281) -/

theorem loc_locR_pos {t a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hab : a + b < 1) :
    0 < locR t a b := by
  unfold locR
  have : 0 < 3 + a - b := by linarith
  have := mul_pos (mul_pos ht (show 0 < 1 - a - b by linarith)) (pow_pos this 2)
  positivity

/-- The reduced-form profit is strictly decreasing in own location `a` on `[0, 1 − b)`. -/
theorem loc_locR_anti {t a a' b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (haa : a < a') (hb : 0 ≤ b)
    (hab : a' + b < 1) : locR t a' b < locR t a b := by
  set y₁ := 3 + a - b with hy₁
  set y₂ := 3 + a' - b with hy₂
  set Q := y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2 - (4 - 2 * b) * (y₁ + y₂) with hQ
  have key : locR t a b - locR t a' b = t * (a' - a) * Q / 18 := by
    unfold locR; rw [hQ, hy₁, hy₂]; ring
  have h1 : 0 ≤ y₁ * (a + b) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ y₂ * (a' + b) := mul_nonneg (by linarith) (by linarith)
  have h3 : 1 < (y₁ - 1) * (y₂ - 1) := by
    have e1 : 1 < y₁ - 1 := by linarith
    have e2 : 1 < y₂ - 1 := by linarith
    nlinarith
  have hQpos : 0 < Q := by
    have : Q = y₁ * (a + b) + y₂ * (a' + b) + ((y₁ - 1) * (y₂ - 1) - 1) := by
      rw [hQ, hy₁, hy₂]; ring
    rw [this]; linarith
  have : 0 < t * (a' - a) * Q / 18 := by
    have := mul_pos (mul_pos ht (sub_pos.2 haa)) hQpos
    positivity
  linarith

theorem loc_locR_le {t a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < 1) :
    locR t a b ≤ locR t 0 b := by
  rcases ha.eq_or_lt with h | h
  · rw [← h]
  · exact (loc_locR_anti ht le_rfl h hb hab).le

theorem loc_profit₁_R {t c a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < 1) :
    locProfit₁ t c a b = locR t a b := (eq_7_9 ht ha hb hab).2.2.2.1

theorem loc_profit₂_R {t c a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < 1) :
    locProfit₂ t c a b = locR t b a := (eq_7_9 ht ha hb hab).2.2.2.2

/-- Tirole's location game (p. 281, "suppose ... that in equilibrium `0 ≤ a ≤ 1 − b ≤ 1`"):
firm 1 chooses `a ∈ [0, 1 − b)` given `b`, firm 2 chooses `b ∈ [0, 1 − a)` given `a`, each
maximising its stage-2 equilibrium profit. -/
def IsLocationEqm (t c a b : ℝ) : Prop :=
  (∀ a', 0 ≤ a' → a' + b < 1 → locProfit₁ t c a' b ≤ locProfit₁ t c a b) ∧
    ∀ b', 0 ≤ b' → a + b' < 1 → locProfit₂ t c a b' ≤ locProfit₂ t c a b

/-- **Claim** (Tirole, §7.1.1.2, p. 281; d'Aspremont, Gabszewicz and Thisse 1979). With
quadratic transport costs the equilibrium of the location game exhibits maximal
differentiation: among location pairs `a, b ≥ 0`, `a + b < 1`, the pair `(a, b)` is an
equilibrium of Tirole's location game (`IsLocationEqm`) iff `a = b = 0`. -/
theorem claim_7_1_h {t c a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < 1) :
    IsLocationEqm t c a b ↔ a = 0 ∧ b = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_contra hne
      have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
      have := h1 0 le_rfl (by linarith)
      rw [loc_profit₁_R ht le_rfl hb (by linarith), loc_profit₁_R ht ha hb hab] at this
      linarith [loc_locR_anti ht le_rfl hpos hb hab]
    · by_contra hne
      have hpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hne)
      have := h2 0 le_rfl (by linarith)
      rw [loc_profit₂_R ht ha le_rfl (by linarith), loc_profit₂_R ht ha hb hab] at this
      linarith [loc_locR_anti ht le_rfl hpos ha (by linarith)]
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun a' ha' h => ?_, fun b' hb' h => ?_⟩
    · rw [loc_profit₁_R ht ha' le_rfl h, loc_profit₁_R ht le_rfl le_rfl (by norm_num)]
      exact loc_locR_le ht ha' le_rfl h
    · rw [loc_profit₂_R ht le_rfl hb' h, loc_profit₂_R ht le_rfl le_rfl (by norm_num)]
      exact loc_locR_le ht hb' le_rfl (by linarith)

/-- The location game on all of `[0, 1]²` (firm 1 at `x`, rival at `y`): the stage-2
equilibrium profit, with the roles of the left and right firm assigned by the order of the
locations (leapfrogging allowed), and the Bertrand profit `0` at a common location
(`eq_7_3`, `eq_7_4`; see `loc_fullPayoff_self`). Both firms have this payoff (own location
first). -/
noncomputable def fullLocPayoff (t c x y : ℝ) : ℝ :=
  if x < y then locProfit₁ t c x (1 - y) else if y < x then locProfit₂ t c y (1 - x) else 0

theorem loc_full_lt {t c x y : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hy : y ≤ 1) (h : x < y) :
    fullLocPayoff t c x y = locR t x (1 - y) := by
  simp only [fullLocPayoff, h, ↓reduceIte]
  exact loc_profit₁_R ht hx (by linarith) (by linarith)

theorem loc_full_gt {t c x y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) (hx : x ≤ 1) (h : y < x) :
    fullLocPayoff t c x y = locR t (1 - x) y := by
  simp only [fullLocPayoff, not_lt.2 h.le, h, ↓reduceIte]
  exact loc_profit₂_R ht hy (by linarith) (by linarith)

/-- At a common location the payoff is the Bertrand equilibrium profit of the covered market
(`D ≡ 1`), which is `0` (`eq_7_4`). -/
theorem loc_fullPayoff_self (t c x : ℝ) :
    fullLocPayoff t c x x = 0 ∧
      fullLocPayoff t c x x = MWG.MarketPower.mbProfit (fun _ => (1 : ℝ)) c c c := by
  have h : fullLocPayoff t c x x = 0 := by simp [fullLocPayoff]
  exact ⟨h, by rw [h, eq_7_4 lc_const_demand one_pos]⟩

theorem loc_full_le_one {t c u : ℝ} (ht : 0 < t) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    fullLocPayoff t c u 1 ≤ locR t 0 0 := by
  rcases hu1.lt_or_eq with h | h
  · rw [loc_full_lt ht hu0 le_rfl h, sub_self]
    exact loc_locR_le ht hu0 le_rfl (by linarith)
  · rw [h, (loc_fullPayoff_self t c 1).1]
    exact (loc_locR_pos ht le_rfl (by norm_num)).le

theorem loc_full_le_zero {t c u : ℝ} (ht : 0 < t) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    fullLocPayoff t c u 0 ≤ locR t 0 0 := by
  rcases hu0.lt_or_eq with h | h
  · rw [loc_full_gt ht le_rfl hu1 h]
    exact loc_locR_le ht (by linarith) le_rfl (by linarith)
  · rw [← h, (loc_fullPayoff_self t c 0).1]
    exact (loc_locR_pos ht le_rfl (by norm_num)).le

/-- **Claim, full location game** (Tirole, §7.1.1.2, p. 281). In the location game in which
each firm may choose any location in `[0, 1]` (including the rival's location and locations
beyond it), the Nash equilibria are exactly the two configurations with the firms at the two
extremes of the city: maximal differentiation. -/
theorem claim_7_1_h_full {t c : ℝ} (ht : 0 < t) (x y : Set.Icc (0 : ℝ) 1) :
    IsNashPair (fun u v : Set.Icc (0 : ℝ) 1 => fullLocPayoff t c u v)
        (fun u v : Set.Icc (0 : ℝ) 1 => fullLocPayoff t c u v) x y ↔
      ((x : ℝ) = 0 ∧ (y : ℝ) = 1) ∨ ((x : ℝ) = 1 ∧ (y : ℝ) = 0) := by
  obtain ⟨x, hx0, hx1⟩ := x
  obtain ⟨y, hy0, hy1⟩ := y
  simp only [IsNashPair, Subtype.forall, Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy x y with hlt | heq | hgt
    · left
      refine ⟨?_, ?_⟩
      · by_contra hne
        have hpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hne)
        have := h1 0 ⟨le_rfl, zero_le_one⟩
        rw [loc_full_lt ht le_rfl hy1 (by linarith), loc_full_lt ht hx0 hy1 hlt] at this
        linarith [loc_locR_anti ht le_rfl hpos (by linarith : 0 ≤ 1 - y) (by linarith)]
      · by_contra hne
        have hlt1 : y < 1 := lt_of_le_of_ne hy1 hne
        have := h2 1 ⟨zero_le_one, le_rfl⟩
        rw [loc_full_gt ht hx0 le_rfl (by linarith), loc_full_gt ht hx0 hy1 hlt, sub_self]
          at this
        linarith [loc_locR_anti ht le_rfl (by linarith : 0 < 1 - y) hx0 (by linarith)]
    · subst heq
      rcases hx0.lt_or_eq with hpos | hzero
      · have := h1 0 ⟨le_rfl, zero_le_one⟩
        rw [loc_full_lt ht le_rfl hx1 hpos, (loc_fullPayoff_self t c x).1] at this
        linarith [loc_locR_pos ht le_rfl (by linarith : 0 + (1 - x) < 1)]
      · have := h1 1 ⟨zero_le_one, le_rfl⟩
        rw [← hzero, loc_full_gt ht le_rfl le_rfl one_pos, (loc_fullPayoff_self t c 0).1,
          sub_self] at this
        linarith [loc_locR_pos ht le_rfl (by norm_num : (0 : ℝ) + 0 < 1)]
    · right
      refine ⟨?_, ?_⟩
      · by_contra hne
        have hlt1 : x < 1 := lt_of_le_of_ne hx1 hne
        have := h1 1 ⟨zero_le_one, le_rfl⟩
        rw [loc_full_gt ht hy0 le_rfl (by linarith), loc_full_gt ht hy0 hx1 hgt, sub_self]
          at this
        linarith [loc_locR_anti ht le_rfl (by linarith : 0 < 1 - x) hy0 (by linarith)]
      · by_contra hne
        have hpos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hne)
        have := h2 0 ⟨le_rfl, zero_le_one⟩
        rw [loc_full_lt ht le_rfl hx1 (by linarith), loc_full_lt ht hy0 hx1 hgt] at this
        linarith [loc_locR_anti ht le_rfl hpos (by linarith : 0 ≤ 1 - x) (by linarith)]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have hv : fullLocPayoff t c 0 1 = locR t 0 0 := by
        rw [loc_full_lt ht le_rfl le_rfl one_pos, sub_self]
      have hw : fullLocPayoff t c 1 0 = locR t 0 0 := by
        rw [loc_full_gt ht le_rfl le_rfl one_pos, sub_self]
      exact ⟨fun u hu => hv ▸ loc_full_le_one ht hu.1 hu.2,
        fun v hv' => hw ▸ loc_full_le_zero ht hv'.1 hv'.2⟩
    · have hv : fullLocPayoff t c 0 1 = locR t 0 0 := by
        rw [loc_full_lt ht le_rfl le_rfl one_pos, sub_self]
      have hw : fullLocPayoff t c 1 0 = locR t 0 0 := by
        rw [loc_full_gt ht le_rfl le_rfl one_pos, sub_self]
      exact ⟨fun u hu => hw ▸ loc_full_le_zero ht hu.1 hu.2,
        fun v hv' => hv ▸ loc_full_le_one ht hv'.1 hv'.2⟩

/-- **Claim** (Tirole, §7.1.1.2, pp. 281-282). For given prices, the demand effect (7.10) is
positive when `a ≤ 1/2` (using `1 − b > a`): firm 1 would like to move toward the centre.
The strategic effect (7.11) is negative, and dominates: for `a, b ≥ 0` the sum is negative,
i.e. `(7.10) < −(7.11)`. -/
theorem claim_7_1_i {a b : ℝ} (hab : a + b < 1) :
    (a ≤ 1 / 2 → 0 < (3 - 5 * a - b) / (6 * (1 - a - b))) ∧
      (0 ≤ b → (-2 + a) / (3 * (1 - a - b)) < 0) ∧
      (0 ≤ a → 0 ≤ b →
        (3 - 5 * a - b) / (6 * (1 - a - b)) < -((-2 + a) / (3 * (1 - a - b)))) := by
  have hL : 0 < 1 - a - b := by linarith
  refine ⟨fun h => div_pos (by linarith) (by linarith),
    fun hb => div_neg_of_neg_of_pos (by linarith) (by linarith), fun ha hb => ?_⟩
  rw [← neg_div, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-! ### The social optimum (p. 282) -/

/-- Total (= average, the city has mass `1`) transport cost when firms are at `y₁` and `y₂`
and every consumer travels to the nearer firm, quadratic costs. -/
noncomputable def transportCost (t y₁ y₂ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, min (t * (x - y₁) ^ 2) (t * (x - y₂) ^ 2)

theorem loc_integral_sq (t y m n : ℝ) :
    ∫ x in m..n, t * (x - y) ^ 2 = t * ((n - y) ^ 3 - (m - y) ^ 3) / 3 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => t * (x - y) ^ 3 / 3)
    (fun x _ => by
      have h := ((((hasDerivAt_id' x).sub_const y).pow 3).const_mul t).div_const 3
      convert h using 1
      push_cast
      ring)
    ((by fun_prop : Continuous fun x => t * (x - y) ^ 2).intervalIntegrable _ _)]
  ring

theorem loc_transportCost_symm (t y₁ y₂ : ℝ) : transportCost t y₁ y₂ = transportCost t y₂ y₁ := by
  unfold transportCost
  congr 1
  funext x
  exact min_comm _ _

/-- For ordered locations `0 ≤ y₁ ≤ y₂ ≤ 1` the consumers left of the midpoint go to firm 1, and
the total transport cost is `t(u³ + 2d³ + w³)/3` with `u = y₁`, `d = (y₂ − y₁)/2`,
`w = 1 − y₂`. -/
theorem loc_transportCost_ordered {t y₁ y₂ : ℝ} (ht : 0 ≤ t) (h0 : 0 ≤ y₁) (h12 : y₁ ≤ y₂)
    (h1 : y₂ ≤ 1) :
    transportCost t y₁ y₂ = t * (y₁ ^ 3 + 2 * ((y₂ - y₁) / 2) ^ 3 + (1 - y₂) ^ 3) / 3 := by
  set m := (y₁ + y₂) / 2 with hm
  have hc : Continuous fun x : ℝ => min (t * (x - y₁) ^ 2) (t * (x - y₂) ^ 2) :=
    (by fun_prop : Continuous fun x : ℝ => t * (x - y₁) ^ 2).min (by fun_prop)
  have hL : ∫ x in (0 : ℝ)..m, min (t * (x - y₁) ^ 2) (t * (x - y₂) ^ 2) =
      ∫ x in (0 : ℝ)..m, t * (x - y₁) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    have : (x - y₁) ^ 2 ≤ (x - y₂) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 h12) (show 0 ≤ y₁ + y₂ - 2 * x by linarith [hx.2])]
    exact min_eq_left (mul_le_mul_of_nonneg_left this ht)
  have hR : ∫ x in m..1, min (t * (x - y₁) ^ 2) (t * (x - y₂) ^ 2) =
      ∫ x in m..1, t * (x - y₂) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    have : (x - y₂) ^ 2 ≤ (x - y₁) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 h12) (show 0 ≤ 2 * x - y₁ - y₂ by linarith [hx.1])]
    exact min_eq_right (mul_le_mul_of_nonneg_left this ht)
  unfold transportCost
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), hL, hR, loc_integral_sq, loc_integral_sq, hm]
  ring

/-- The cost bound in the ordered case, with the equality case. -/
theorem loc_cost_bound {y₁ y₂ : ℝ} (h0 : 0 ≤ y₁) (h12 : y₁ ≤ y₂) (h1 : y₂ ≤ 1) :
    1 / 16 ≤ y₁ ^ 3 + 2 * ((y₂ - y₁) / 2) ^ 3 + (1 - y₂) ^ 3 ∧
      (y₁ ^ 3 + 2 * ((y₂ - y₁) / 2) ^ 3 + (1 - y₂) ^ 3 = 1 / 16 → y₁ = 1 / 4 ∧ y₂ = 3 / 4) := by
  have e : y₁ ^ 3 + 2 * ((y₂ - y₁) / 2) ^ 3 + (1 - y₂) ^ 3 - 1 / 16 =
      (y₁ - 1 / 4) ^ 2 * (y₁ + 1 / 2) + 2 * ((y₂ - y₁) / 2 - 1 / 4) ^ 2 * ((y₂ - y₁) / 2 + 1 / 2)
        + (3 / 4 - y₂) ^ 2 * (3 / 2 - y₂) := by ring
  have t1 : 0 ≤ (y₁ - 1 / 4) ^ 2 * (y₁ + 1 / 2) := mul_nonneg (sq_nonneg _) (by linarith)
  have t2 : 0 ≤ 2 * ((y₂ - y₁) / 2 - 1 / 4) ^ 2 * ((y₂ - y₁) / 2 + 1 / 2) :=
    mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (by linarith)
  have t3 : 0 ≤ (3 / 4 - y₂) ^ 2 * (3 / 2 - y₂) := mul_nonneg (sq_nonneg _) (by linarith)
  refine ⟨by linarith, fun heq => ?_⟩
  have z1 : (y₁ - 1 / 4) ^ 2 * (y₁ + 1 / 2) = 0 := by linarith
  have z3 : (3 / 4 - y₂) ^ 2 * (3 / 2 - y₂) = 0 := by linarith
  rcases mul_eq_zero.1 z1 with h | h
  · rcases mul_eq_zero.1 z3 with h' | h'
    · exact ⟨by nlinarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 h],
        by nlinarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 h']⟩
    · linarith
  · linarith

/-- **Claim** (Tirole, §7.1.1.2, p. 282): the social optimum. With quadratic transport costs
and every consumer buying from the nearer firm, over all pairs of locations in `[0, 1]` the
total transport cost is at least `t/48`, with equality exactly when the firms are at `1/4`
and `3/4` (the middle of each half of the market). The market outcome (locations `0` and `1`,
`claim_7_1_h`) costs `t/12 > t/48` and is more differentiated: too much differentiation. -/
theorem claim_7_1_j {t : ℝ} (ht : 0 < t) :
    (∀ y₁ y₂, y₁ ∈ Set.Icc (0 : ℝ) 1 → y₂ ∈ Set.Icc (0 : ℝ) 1 →
      t / 48 ≤ transportCost t y₁ y₂) ∧
      transportCost t (1 / 4) (3 / 4) = t / 48 ∧
      (∀ y₁ y₂, y₁ ∈ Set.Icc (0 : ℝ) 1 → y₂ ∈ Set.Icc (0 : ℝ) 1 →
        transportCost t y₁ y₂ = t / 48 →
          (y₁ = 1 / 4 ∧ y₂ = 3 / 4) ∨ (y₁ = 3 / 4 ∧ y₂ = 1 / 4)) ∧
      transportCost t 0 1 = t / 12 ∧ t / 48 < t / 12 ∧ (3 / 4 : ℝ) - 1 / 4 < 1 - 0 := by
  -- ordered case
  have ord : ∀ y₁ y₂, 0 ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ 1 → t / 48 ≤ transportCost t y₁ y₂ ∧
      (transportCost t y₁ y₂ = t / 48 → y₁ = 1 / 4 ∧ y₂ = 3 / 4) := by
    intro y₁ y₂ h0 h12 h1
    obtain ⟨hb, heq⟩ := loc_cost_bound h0 h12 h1
    rw [loc_transportCost_ordered ht.le h0 h12 h1]
    refine ⟨by nlinarith, fun h => heq ?_⟩
    field_simp at h
    nlinarith
  refine ⟨fun y₁ y₂ h₁ h₂ => ?_, ?_, fun y₁ y₂ h₁ h₂ h => ?_, ?_, by linarith, by norm_num⟩
  · rcases le_total y₁ y₂ with h | h
    · exact (ord y₁ y₂ h₁.1 h h₂.2).1
    · rw [loc_transportCost_symm]; exact (ord y₂ y₁ h₂.1 h h₁.2).1
  · rw [loc_transportCost_ordered ht.le (by norm_num) (by norm_num) (by norm_num)]; ring
  · rcases le_total y₁ y₂ with h' | h'
    · exact Or.inl ((ord y₁ y₂ h₁.1 h' h₂.2).2 h)
    · rw [loc_transportCost_symm] at h
      obtain ⟨e1, e2⟩ := (ord y₂ y₁ h₂.1 h' h₁.2).2 h
      exact Or.inr ⟨e2, e1⟩
  · rw [loc_transportCost_ordered ht.le le_rfl zero_le_one le_rfl]; ring

/-! ### The social optimum with linear transport costs -/

/-- Total transport cost with linear costs `t|x − y|`, every consumer going to the nearer
firm. -/
noncomputable def linTransportCost (t y₁ y₂ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, min (t * |x - y₁|) (t * |x - y₂|)

theorem loc_integral_abs {t y m n : ℝ} (hm : m ≤ y) (hn : y ≤ n) :
    ∫ x in m..n, t * |x - y| = t * ((y - m) ^ 2 + (n - y) ^ 2) / 2 := by
  have hc : Continuous fun x : ℝ => t * |x - y| := by fun_prop
  have h1 : ∫ x in m..y, t * |x - y| = ∫ x in m..y, t * (y - x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hm] at hx
    simp only [abs_of_nonpos (by linarith [hx.2] : x - y ≤ 0), neg_sub]
  have h2 : ∫ x in y..n, t * |x - y| = ∫ x in y..n, t * (x - y) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hn] at hx
    simp only [abs_of_nonneg (by linarith [hx.1] : 0 ≤ x - y)]
  have i1 : ∫ x in m..y, t * (y - x) = t * (y - m) ^ 2 / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -(t * (y - x) ^ 2 / 2))
      (fun x _ => by
        have h := ((((hasDerivAt_const x y).sub (hasDerivAt_id' x)).pow 2).const_mul t).div_const
          2 |>.neg
        convert h using 1
        simp only [Pi.sub_apply]
        push_cast
        ring)
      ((by fun_prop : Continuous fun x => t * (y - x)).intervalIntegrable _ _)]
    ring
  have i2 : ∫ x in y..n, t * (x - y) = t * (n - y) ^ 2 / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => t * (x - y) ^ 2 / 2)
      (fun x _ => by
        have h := ((((hasDerivAt_id' x).sub_const y).pow 2).const_mul t).div_const 2
        convert h using 1
        push_cast
        ring)
      ((by fun_prop : Continuous fun x => t * (x - y)).intervalIntegrable _ _)]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := y) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), h1, h2, i1, i2]
  ring

theorem loc_linTransportCost_symm (t y₁ y₂ : ℝ) :
    linTransportCost t y₁ y₂ = linTransportCost t y₂ y₁ := by
  unfold linTransportCost
  congr 1
  funext x
  exact min_comm _ _

/-- For ordered locations `0 ≤ y₁ ≤ y₂ ≤ 1` the linear total transport cost is
`t(u² + 2d² + w²)/2` with `u = y₁`, `d = (y₂ − y₁)/2`, `w = 1 − y₂`. -/
theorem loc_linTransportCost_ordered {t y₁ y₂ : ℝ} (ht : 0 ≤ t) (h0 : 0 ≤ y₁) (h12 : y₁ ≤ y₂)
    (h1 : y₂ ≤ 1) :
    linTransportCost t y₁ y₂ = t * (y₁ ^ 2 + 2 * ((y₂ - y₁) / 2) ^ 2 + (1 - y₂) ^ 2) / 2 := by
  set m := (y₁ + y₂) / 2 with hm
  have hc : Continuous fun x : ℝ => min (t * |x - y₁|) (t * |x - y₂|) :=
    (by fun_prop : Continuous fun x : ℝ => t * |x - y₁|).min (by fun_prop)
  have hL : ∫ x in (0 : ℝ)..m, min (t * |x - y₁|) (t * |x - y₂|) =
      ∫ x in (0 : ℝ)..m, t * |x - y₁| := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    have : (x - y₁) ^ 2 ≤ (x - y₂) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 h12) (show 0 ≤ y₁ + y₂ - 2 * x by linarith [hx.2])]
    exact min_eq_left (mul_le_mul_of_nonneg_left (sq_le_sq.1 this) ht)
  have hR : ∫ x in m..1, min (t * |x - y₁|) (t * |x - y₂|) = ∫ x in m..1, t * |x - y₂| := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    have : (x - y₂) ^ 2 ≤ (x - y₁) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 h12) (show 0 ≤ 2 * x - y₁ - y₂ by linarith [hx.1])]
    exact min_eq_right (mul_le_mul_of_nonneg_left (sq_le_sq.1 this) ht)
  unfold linTransportCost
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), hL, hR, loc_integral_abs h0 (by linarith),
    loc_integral_abs (by linarith) h1, hm]
  ring

/-- **Claim, linear costs** (Tirole, §7.1.1.2, p. 282: "the location that minimizes the
average transportation cost on a market segment is the middle of this market segment"). With
linear transport costs and every consumer going to the nearer firm, over all pairs of
locations in `[0, 1]` the total transport cost is at least `t/8`, with equality exactly at
`{1/4, 3/4}`; the market locations `0, 1` cost `t/4`. -/
theorem claim_7_1_j_linear {t : ℝ} (ht : 0 < t) :
    (∀ y₁ y₂, y₁ ∈ Set.Icc (0 : ℝ) 1 → y₂ ∈ Set.Icc (0 : ℝ) 1 →
      t / 8 ≤ linTransportCost t y₁ y₂) ∧
      linTransportCost t (1 / 4) (3 / 4) = t / 8 ∧
      (∀ y₁ y₂, y₁ ∈ Set.Icc (0 : ℝ) 1 → y₂ ∈ Set.Icc (0 : ℝ) 1 →
        linTransportCost t y₁ y₂ = t / 8 →
          (y₁ = 1 / 4 ∧ y₂ = 3 / 4) ∨ (y₁ = 3 / 4 ∧ y₂ = 1 / 4)) ∧
      linTransportCost t 0 1 = t / 4 ∧ t / 8 < t / 4 := by
  have ord : ∀ y₁ y₂, 0 ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ 1 → t / 8 ≤ linTransportCost t y₁ y₂ ∧
      (linTransportCost t y₁ y₂ = t / 8 → y₁ = 1 / 4 ∧ y₂ = 3 / 4) := by
    intro y₁ y₂ h0 h12 h1
    have e : y₁ ^ 2 + 2 * ((y₂ - y₁) / 2) ^ 2 + (1 - y₂) ^ 2 - 1 / 4 =
        (y₁ - 1 / 4) ^ 2 + 2 * ((y₂ - y₁) / 2 - 1 / 4) ^ 2 + (3 / 4 - y₂) ^ 2 := by ring
    have s1 := sq_nonneg (y₁ - 1 / 4)
    have s2 := sq_nonneg ((y₂ - y₁) / 2 - 1 / 4)
    have s3 := sq_nonneg (3 / 4 - y₂)
    rw [loc_linTransportCost_ordered ht.le h0 h12 h1]
    refine ⟨by nlinarith, fun h => ?_⟩
    have hz : y₁ ^ 2 + 2 * ((y₂ - y₁) / 2) ^ 2 + (1 - y₂) ^ 2 = 1 / 4 := by
      field_simp at h; nlinarith
    have z1 : (y₁ - 1 / 4) ^ 2 = 0 := by linarith
    have z3 : (3 / 4 - y₂) ^ 2 = 0 := by linarith
    exact ⟨by linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 z1],
      by linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 z3]⟩
  refine ⟨fun y₁ y₂ h₁ h₂ => ?_, ?_, fun y₁ y₂ h₁ h₂ h => ?_, ?_, by linarith⟩
  · rcases le_total y₁ y₂ with h | h
    · exact (ord y₁ y₂ h₁.1 h h₂.2).1
    · rw [loc_linTransportCost_symm]; exact (ord y₂ y₁ h₂.1 h h₁.2).1
  · rw [loc_linTransportCost_ordered ht.le (by norm_num) (by norm_num) (by norm_num)]; ring
  · rcases le_total y₁ y₂ with h' | h'
    · exact Or.inl ((ord y₁ y₂ h₁.1 h' h₂.2).2 h)
    · rw [loc_linTransportCost_symm] at h
      obtain ⟨e1, e2⟩ := (ord y₂ y₁ h₂.1 h' h₁.2).2 h
      exact Or.inr ⟨e2, e1⟩
  · rw [loc_linTransportCost_ordered ht.le le_rfl zero_le_one le_rfl]; ring

end TIO.ProductDifferentiation
