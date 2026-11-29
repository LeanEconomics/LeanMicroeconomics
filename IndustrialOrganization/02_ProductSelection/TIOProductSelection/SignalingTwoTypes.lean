/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Order.MinMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Exercise 2.7: high or low prices as signals of quality

Tirole, Exercise 2.7, p. 121 (Answers, p. 128).

Two types of consumers, `θ₁ > θ₀`, in proportions `q₁` and `1 − q₁`; the high quality `s₁` costs
`c₁` per unit, the low quality `s₀` costs `c₀ ≤ c₁`. Parameter sets
`S₁ = {c₁ = 1/2, c₀ = 0, θ₁ = 2, θ₀ = 1, s₁ = 1, s₀ = 1/2, δ = 1, 1/3 ≤ q₁ ≤ 1/2}` and
`S₂ = {c₁ = c₀ = 1, θ₁ = 2, θ₀ = 1, s₁ = 2, s₀ = 1, δ = 1, q₁ ≤ 1/3}`.

* (i) Full information: the monopoly profit with both consumer types available is
  `max(θ₀s − c, q₁(θ₁s − c))` (selling to all at `θ₀s` or to the `θ₁` consumers at `θ₁s`,
  `twoTypeProfit_le`). Under `S₁` the high-quality monopolist sells only to the `θ₁` consumers and
  the low-quality one to all; under `S₂` the conclusion is reversed (`exercise_2_7_i_S1`,
  `exercise_2_7_i_S2`); at the boundary values of `q₁` the monopolist is indifferent
  (docs/corrections.md).
* (ii) Consumers learn the quality in period 1, and only period-1 buyers buy in period 2, when the
  monopolist sets the full-information price for those buyers. `IsTwoTypeSepEq` is a revealing
  equilibrium: on-path purchases are optimal for consumers, neither type mimics the other, and no
  other price (believed to signal low quality) is profitable. Under `S₁` there is a revealing
  equilibrium where the high-quality monopolist charges `θ₀s₁ = 1 > θ₀s₀ = 1/2`, the low-quality
  price (`exercise_2_7_ii_S1`); under `S₂` one where it charges `1 + q₁ < θ₁s₀ = 2`
  (`exercise_2_7_ii_S2`).

Consumers are taken to decide period by period (as in the Answers' computations), and indifferent
consumers on the equilibrium path act as the equilibrium prescribes.
-/

namespace TIO.ProductSelection

/-! ### (i) Full-information monopoly pricing with two consumer types -/

/-- One-period profit at price `p` for quality `s` at unit cost `c`, both consumer types available:
everybody buys if `p ≤ θ₀s`, only the `θ₁` consumers if `θ₀s < p ≤ θ₁s`. -/
noncomputable def twoTypeProfit (θ₀ θ₁ q₁ s c p : ℝ) : ℝ :=
  (p - c) * (if p ≤ θ₀ * s then 1 else if p ≤ θ₁ * s then q₁ else 0)

/-- One-period profit when only the `θ₁` consumers are available. -/
noncomputable def highOnlyProfit (θ₁ q₁ s c p : ℝ) : ℝ := (p - c) * (if p ≤ θ₁ * s then q₁ else 0)

/-- The full-information monopoly profit with both types: `max(θ₀s − c, q₁(θ₁s − c), 0)`. -/
noncomputable def v2All (θ₀ θ₁ q₁ s c : ℝ) : ℝ := max (max (θ₀ * s - c) (q₁ * (θ₁ * s - c))) 0

/-- The monopoly profit when only the `θ₁` consumers are available: `max(q₁(θ₁s − c), 0)`. -/
noncomputable def v2High (θ₁ q₁ s c : ℝ) : ℝ := max (q₁ * (θ₁ * s - c)) 0

/-- The full-information monopoly profit: no price earns more than
`max(θ₀s − c, q₁(θ₁s − c), 0)` (with `0 ≤ q₁ ≤ 1`). -/
theorem twoTypeProfit_le {θ₀ θ₁ q₁ s c : ℝ} (hq : 0 ≤ q₁) (p : ℝ) :
    twoTypeProfit θ₀ θ₁ q₁ s c p ≤ v2All θ₀ θ₁ q₁ s c := by
  unfold twoTypeProfit v2All
  split_ifs with h1 h2
  · rw [mul_one]
    exact (le_max_left _ _).trans' ((sub_le_sub_right h1 c).trans (le_max_left _ _))
  · push Not at h1
    have : (p - c) * q₁ ≤ q₁ * (θ₁ * s - c) := by nlinarith
    exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
  · rw [mul_zero]; exact le_max_right _ _

theorem highOnlyProfit_le {θ₁ q₁ s c : ℝ} (hq : 0 ≤ q₁) (p : ℝ) :
    highOnlyProfit θ₁ q₁ s c p ≤ v2High θ₁ q₁ s c := by
  unfold highOnlyProfit v2High
  split_ifs with h1
  · have : (p - c) * q₁ ≤ q₁ * (θ₁ * s - c) := by nlinarith
    exact this.trans (le_max_left _ _)
  · rw [mul_zero]; exact le_max_right _ _

/-- **Exercise 2.7 (i)**, `S₁` (Tirole, p. 121; Answers, p. 128). With full information, for
`1/3 ≤ q₁ ≤ 1/2`: the low-quality monopolist's best profit `1/2` is reached by selling to all at
`θ₀s₀ = 1/2`, and the high-quality monopolist's `3q₁/2` by selling to the `θ₁` consumers only at
`θ₁s₁ = 2`; for `1/3 < q₁ < 1/2` each strictly prefers this to the other option. -/
theorem exercise_2_7_i_S1 {q₁ : ℝ} (hq : 1 / 3 ≤ q₁) (hq' : q₁ ≤ 1 / 2) :
    (∀ p, twoTypeProfit 1 2 q₁ (1 / 2) 0 p ≤ twoTypeProfit 1 2 q₁ (1 / 2) 0 (1 / 2)) ∧
      twoTypeProfit 1 2 q₁ (1 / 2) 0 (1 / 2) = 1 / 2 ∧
      (∀ p, twoTypeProfit 1 2 q₁ 1 (1 / 2) p ≤ twoTypeProfit 1 2 q₁ 1 (1 / 2) 2) ∧
      twoTypeProfit 1 2 q₁ 1 (1 / 2) 2 = 3 * q₁ / 2 ∧
      (q₁ < 1 / 2 → twoTypeProfit 1 2 q₁ (1 / 2) 0 1 < twoTypeProfit 1 2 q₁ (1 / 2) 0 (1 / 2)) ∧
      (1 / 3 < q₁ → twoTypeProfit 1 2 q₁ 1 (1 / 2) 1 < twoTypeProfit 1 2 q₁ 1 (1 / 2) 2) := by
  have hq0 : 0 ≤ q₁ := by linarith
  have eL : twoTypeProfit 1 2 q₁ (1 / 2) 0 (1 / 2) = 1 / 2 := by norm_num [twoTypeProfit]
  have eH : twoTypeProfit 1 2 q₁ 1 (1 / 2) 2 = 3 * q₁ / 2 := by
    norm_num [twoTypeProfit]; ring
  refine ⟨fun p => ?_, eL, fun p => ?_, eH, fun h => ?_, fun h => ?_⟩
  · rw [eL]
    refine (twoTypeProfit_le hq0 p).trans ?_
    unfold v2All
    exact max_le (max_le (by norm_num) (by nlinarith)) (by norm_num)
  · rw [eH]
    refine (twoTypeProfit_le hq0 p).trans ?_
    unfold v2All
    exact max_le (max_le (by nlinarith) (by nlinarith)) (by nlinarith)
  · rw [eL]; norm_num [twoTypeProfit]; linarith
  · rw [eH]; norm_num [twoTypeProfit]; linarith

/-- **Exercise 2.7 (i)**, `S₂` (Tirole, p. 121; Answers, p. 128). The conclusion is reversed: for
`0 < q₁ ≤ 1/3`, the low-quality monopolist sells only to the `θ₁` consumers (at `θ₁s₀ = 2`, profit
`q₁ > 0` versus `0` from selling to all) and the high-quality one sells to all at `θ₀s₁ = 2`
(profit `1 ≥ 3q₁`, strictly for `q₁ < 1/3`). -/
theorem exercise_2_7_i_S2 {q₁ : ℝ} (hq : 0 < q₁) (hq' : q₁ ≤ 1 / 3) :
    (∀ p, twoTypeProfit 1 2 q₁ 1 1 p ≤ twoTypeProfit 1 2 q₁ 1 1 2) ∧
      twoTypeProfit 1 2 q₁ 1 1 2 = q₁ ∧ twoTypeProfit 1 2 q₁ 1 1 1 < twoTypeProfit 1 2 q₁ 1 1 2 ∧
      (∀ p, twoTypeProfit 1 2 q₁ 2 1 p ≤ twoTypeProfit 1 2 q₁ 2 1 2) ∧
      twoTypeProfit 1 2 q₁ 2 1 2 = 1 ∧
      (q₁ < 1 / 3 → twoTypeProfit 1 2 q₁ 2 1 4 < twoTypeProfit 1 2 q₁ 2 1 2) := by
  have eL : twoTypeProfit 1 2 q₁ 1 1 2 = q₁ := by norm_num [twoTypeProfit]
  have eH : twoTypeProfit 1 2 q₁ 2 1 2 = 1 := by norm_num [twoTypeProfit]
  refine ⟨fun p => ?_, eL, by rw [eL]; norm_num [twoTypeProfit]; exact hq, fun p => ?_, eH,
    fun h => ?_⟩
  · rw [eL]
    refine (twoTypeProfit_le hq.le p).trans ?_
    unfold v2All
    exact max_le (max_le (by nlinarith) (by nlinarith)) (by nlinarith)
  · rw [eH]
    refine (twoTypeProfit_le hq.le p).trans ?_
    unfold v2All
    exact max_le (max_le (by nlinarith) (by nlinarith)) (by nlinarith)
  · rw [eH]; norm_num [twoTypeProfit]; linarith

/-! ### (ii) Revealing equilibria -/

/-- Period-1 profit at price `p` for unit cost `c`, when everybody buys (`all`) or only the `θ₁`
consumers buy. -/
noncomputable def period1 (q₁ p c : ℝ) (all : Bool) : ℝ := (p - c) * (if all then 1 else q₁)

/-- Period-2 profit: the full-information monopoly profit on the period-1 buyers. -/
noncomputable def period2 (θ₀ θ₁ q₁ s c : ℝ) (all : Bool) : ℝ :=
  if all then v2All θ₀ θ₁ q₁ s c else v2High θ₁ q₁ s c

/-- The payoff from a price `p` that consumers take as a signal of low quality `s₀`, for a
monopolist with true quality `s` and cost `c`: everybody buys if `p ≤ θ₀s₀`, the `θ₁` consumers if
`p ≤ θ₁s₀` (indifferent consumers buy, which favours the deviation). -/
noncomputable def devPayoff (θ₀ θ₁ q₁ δ s₀ s c p : ℝ) : ℝ :=
  if p ≤ θ₀ * s₀ then (p - c) + δ * v2All θ₀ θ₁ q₁ s c
  else if p ≤ θ₁ * s₀ then q₁ * (p - c) + δ * v2High θ₁ q₁ s c else 0

/-- Consumer `θ`'s purchase at price `p` of a good believed of quality `ŝ` is consistent: a buyer
has `θŝ ≥ p`, a non-buyer `θŝ ≤ p`. -/
def BuyConsistent (θ ŝ p : ℝ) (buys : Bool) : Prop := if buys then p ≤ θ * ŝ else θ * ŝ ≤ p

/-- A revealing equilibrium of Exercise 2.7 (ii): the high-quality monopolist charges `pH`, sold to
everybody iff `aH`; the low-quality one charges `pL ≠ pH`, sold to everybody iff `aL` (the `θ₁`
consumers always buy on the path). Consumers' purchases are consistent with the revealed quality;
neither type gains by mimicking the other; and every other price, which consumers take as a signal
of low quality, earns at most the equilibrium payoff. -/
structure IsTwoTypeSepEq (θ₀ θ₁ q₁ δ s₀ s₁ c₀ c₁ pH pL : ℝ) (aH aL : Bool) : Prop where
  ne : pH ≠ pL
  buyH₁ : pH ≤ θ₁ * s₁
  buyH₀ : BuyConsistent θ₀ s₁ pH aH
  buyL₁ : pL ≤ θ₁ * s₀
  buyL₀ : BuyConsistent θ₀ s₀ pL aL
  noMimicL : period1 q₁ pH c₀ aH + δ * period2 θ₀ θ₁ q₁ s₀ c₀ aH ≤
    period1 q₁ pL c₀ aL + δ * period2 θ₀ θ₁ q₁ s₀ c₀ aL
  noMimicH : period1 q₁ pL c₁ aL + δ * period2 θ₀ θ₁ q₁ s₁ c₁ aL ≤
    period1 q₁ pH c₁ aH + δ * period2 θ₀ θ₁ q₁ s₁ c₁ aH
  devH : ∀ p, p ≠ pH → p ≠ pL → devPayoff θ₀ θ₁ q₁ δ s₀ s₁ c₁ p ≤
    period1 q₁ pH c₁ aH + δ * period2 θ₀ θ₁ q₁ s₁ c₁ aH
  devL : ∀ p, p ≠ pH → p ≠ pL → devPayoff θ₀ θ₁ q₁ δ s₀ s₀ c₀ p ≤
    period1 q₁ pL c₀ aL + δ * period2 θ₀ θ₁ q₁ s₀ c₀ aL

/-- **Exercise 2.7 (ii)**, `S₁` (Tirole, p. 121; Answers, p. 128). Under `S₁` there is a revealing
equilibrium in which the high-quality monopolist charges `p₁ = θ₀s₁ = 1` and sells to the `θ₁`
consumers only (payoff `2q₁`), while the low-quality monopolist charges its full-information price
`θ₀s₀ = 1/2` to all (payoff `(θ₀s₀ − c₀)(1 + δ) = 1`): the high-quality monopolist charges the
higher
price. -/
theorem exercise_2_7_ii_S1 {q₁ : ℝ} (hq : 1 / 3 ≤ q₁) (hq' : q₁ ≤ 1 / 2) :
    IsTwoTypeSepEq 1 2 q₁ 1 (1 / 2) 1 0 (1 / 2) 1 (1 / 2) false true ∧ (1 / 2 : ℝ) < 1 := by
  have hq0 : 0 ≤ q₁ := by linarith
  have vAL : v2All 1 2 q₁ (1 / 2) 0 = 1 / 2 := by
    unfold v2All
    rw [max_eq_left (by nlinarith : q₁ * (2 * (1 / 2) - 0) ≤ 1 * (1 / 2) - 0),
      max_eq_left (by norm_num)]
    norm_num
  have vHL : v2High 2 q₁ (1 / 2) 0 = q₁ := by
    unfold v2High; rw [max_eq_left (by nlinarith)]; ring
  have vAH : v2All 1 2 q₁ 1 (1 / 2) = 3 * q₁ / 2 := by
    unfold v2All
    rw [max_eq_right (by nlinarith : 1 * 1 - 1 / 2 ≤ q₁ * (2 * 1 - 1 / 2)),
      max_eq_left (by nlinarith)]
    ring
  have vHH : v2High 2 q₁ 1 (1 / 2) = 3 * q₁ / 2 := by
    unfold v2High; rw [max_eq_left (by nlinarith)]; ring
  refine ⟨⟨by norm_num, by norm_num, by norm_num [BuyConsistent], by norm_num,
    by norm_num [BuyConsistent], ?_, ?_, fun p _ _ => ?_, fun p _ _ => ?_⟩, by norm_num⟩
  · simp only [period1, period2, Bool.false_eq_true, ↓reduceIte, vHL, vAL]; nlinarith
  · simp only [period1, period2, Bool.false_eq_true, ↓reduceIte, vHH, vAH]; nlinarith
  · simp only [devPayoff, period1, period2, Bool.false_eq_true, ↓reduceIte, vAH, vHH]
    split_ifs <;> nlinarith
  · simp only [devPayoff, period1, period2, ↓reduceIte, vAL, vHL]
    split_ifs <;> nlinarith

/-- **Exercise 2.7 (ii)**, `S₂` (Tirole, p. 121). Under `S₂` (with `0 < q₁ ≤ 1/3`) there is a
revealing equilibrium in which the high-quality monopolist charges `1 + q₁` to all consumers and the
low-quality one its full-information price `θ₁s₀ = 2` to the `θ₁` consumers: the high-quality
monopolist charges the lower price. -/
theorem exercise_2_7_ii_S2 {q₁ : ℝ} (hq : 0 < q₁) (hq' : q₁ ≤ 1 / 3) :
    IsTwoTypeSepEq 1 2 q₁ 1 1 2 1 1 (1 + q₁) 2 true false ∧ 1 + q₁ < 2 := by
  have vAL : v2All 1 2 q₁ 1 1 = q₁ := by
    unfold v2All
    rw [max_eq_right (by nlinarith : 1 * 1 - 1 ≤ q₁ * (2 * 1 - 1)), max_eq_left (by nlinarith)]
    ring
  have vHL : v2High 2 q₁ 1 1 = q₁ := by
    unfold v2High; rw [max_eq_left (by nlinarith)]; ring
  have vAH : v2All 1 2 q₁ 2 1 = 1 := by
    unfold v2All
    rw [max_eq_left (by nlinarith : q₁ * (2 * 2 - 1) ≤ 1 * 2 - 1), max_eq_left (by norm_num)]
    norm_num
  have vHH : v2High 2 q₁ 2 1 = 3 * q₁ := by
    unfold v2High; rw [max_eq_left (by nlinarith)]; ring
  refine ⟨⟨by intro h; linarith, by linarith, ?_, by norm_num, by norm_num [BuyConsistent], ?_, ?_,
    fun p _ _ => ?_, fun p _ _ => ?_⟩, by linarith⟩
  · simp only [BuyConsistent, ↓reduceIte]; linarith
  · simp only [period1, period2, Bool.false_eq_true, ↓reduceIte, vHL, vAL]; nlinarith
  · simp only [period1, period2, Bool.false_eq_true, ↓reduceIte, vHH, vAH]; nlinarith
  · simp only [devPayoff, period1, period2, ↓reduceIte, vAH, vHH]
    split_ifs <;> nlinarith
  · simp only [devPayoff, period1, period2, Bool.false_eq_true, ↓reduceIte, vAL, vHL]
    split_ifs <;> nlinarith

end TIO.ProductSelection
