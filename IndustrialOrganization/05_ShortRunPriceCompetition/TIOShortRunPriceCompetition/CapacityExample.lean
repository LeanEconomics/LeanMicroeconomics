/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOShortRunPriceCompetition.RationingRules
import MWGMarketPower.LinearCityCosts

/-!
# A capacity-constrained example, two-stage games and the Cournot reduced form

Tirole, *The Theory of Industrial Organization*, §5.3.2.1-§5.3.4, pp. 215-218, Exercise 5.2
(p. 216) and its Answer (p. 234).

The example: demand `D(p) = 1 − p` (MWG's `capDemandEx = max{0, 1 − p}`), capacities `q̄ᵢ`
installed at unit cost `c₀ ∈ [3/4, 1]`, zero marginal cost up to capacity. Under efficient
rationing the price game is MWG's capacity game (`capSales`, `capProfit`, `IsCapNE`, MWG Ch 12),
whose high-price sales are `min{q̄ᵢ, effResid}` (`ce_capSales_gt_eff`).

* `claim_5_3_h`: `max p(1 − p) = 1/4`, gross profit never exceeds `1/4`, and net profit is
  negative for any capacity `q̄ᵢ ≥ 1/3` (whatever the prices), while `q̄ᵢ = 0` earns `0`.
* `claim_5_3_i`: for `q̄₁, q̄₂ ∈ [0, 1/3]`, `p₁ = p₂ = p* = 1 − (q̄₁ + q̄₂)` is an equilibrium (more
  generally whenever `2q̄ᵢ + q̄ⱼ ≤ 1`); `claim_5_3_i_unique`: it is the only one when both
  capacities are positive; `claim_5_3_i_zero_capacity`: with a zero capacity it is not unique;
  `claim_5_3_i_cournot`: above `p*` the profit is the Cournot profit `(1 − q − q̄ⱼ)q`.
* `eq_5_2`, `eq_5_3`: the reduced-form profits, gross and net of investment;
  `ce_eqm_payoff`: every equilibrium of every price subgame with capacities in `[0, 1/3]` yields
  the gross profit (5.2) (the exact Cournot reduced form).
* `exercise_5_2_i`, `exercise_5_2_ii` (proportional rationing, `propCapSales`): for capacities
  below `1/4` (more generally `q̄₁ + q̄₂ ≤ 1/2`), `(p*, p*)` is an equilibrium with gross profit
  `q̄ᵢ(1 − q̄ᵢ − q̄ⱼ)`; `exercise_5_2_needs_small`: at `q̄₁ = q̄₂ = 1/3` it is not.
* `claim_5_3_j`: larger capacities: no pure-strategy equilibrium if `q̄₁ > (1 − q̄₂)/2 > 0`,
  `q̄₂ > 0` (from MWG's Exercise 12.C.11(b)); `(0, 0)` is an equilibrium if both capacities cover
  demand at the competitive price `0`.
* `claim_5_3_m`: an exact Cournot reduced form implies the Cournot outcome in the two-stage game
  (built on `claim_introII_b`); `claim_5_3_k`: in the example (capacities in `[0, 1/3]`) the
  subgame-perfect equilibria of the two-stage game have the Cournot capacities `(1 − c₀)/3` and,
  for `c₀ < 1`, the Cournot price `(1 + 2c₀)/3`; such an equilibrium exists.
* `claim_5_3_n`: the cross-partial `P' + P''q̄ᵢ` of the Cournot profit, negative for decreasing
  concave inverse demand (strategic substitutes).
* `claim_5_3_o`: the Hotelling reduced form `Πⁱ(cᵢ, cⱼ) = (t + (cⱼ − cᵢ)/3)²/(2t)`, from the
  equilibrium of MWG's linear city with costs (`exercise_12_C_17`); `claim_5_3_p`,
  `claim_5_3_p_invest`: `∂²Πⁱ/∂cᵢ∂cⱼ = −1/(9t) < 0` and `∂²Πⁱ/∂Iᵢ∂Iⱼ < 0`.

Departures: uniqueness of `(p*, p*)` needs positive capacities; the two-stage game of
`claim_5_3_k` restricts capacities to `[0, 1/3]`, justified by `claim_5_3_h` (larger capacities
are strictly dominated by `0` whatever the prices); the Hotelling model is MWG's linear city
(linear transport cost, firms at the ends, unit mass); the Kreps-Scheinkman theorem is proved in
a later module.
-/

namespace TIO.ShortRunPriceCompetition

open MWG.MarketPower

/-! ### The example (p. 215) -/

theorem ce_D_of_le {p : ℝ} (h : p ≤ 1) : capDemandEx p = 1 - p := max_eq_right (by linarith)

theorem ce_D_of_ge {p : ℝ} (h : 1 ≤ p) : capDemandEx p = 0 := max_eq_left (by linarith)

/-- Bridge: in MWG's capacity game the high-price firm sells `min{q̄ᵢ, D̃ᵢ(pᵢ)}`, where `D̃ᵢ` is
Tirole's efficient-rationing residual demand. -/
theorem ce_capSales_gt_eff {x : ℝ → ℝ} {qi qj a b : ℝ} (h : b < a) :
    capSales x qi qj a b = min qi (effResid x qj a) :=
  capSales_gt h

/-- Sales never exceed capacity or demand. -/
theorem ce_sales_le {qi qj a b : ℝ} (hj : 0 ≤ qj) :
    capSales capDemandEx qi qj a b ≤ min qi (capDemandEx a) := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [capSales_lt h]
  · rw [capSales_eq]
    exact min_le_min le_rfl (max_le (by linarith [capDemandEx_nonneg a]) (by linarith))
  · rw [capSales_gt h]
    exact min_le_min le_rfl (max_le (by linarith) (capDemandEx_nonneg a))

/-- A firm without capacity sells nothing. -/
theorem ce_sales_zero {qj a b : ℝ} (hj : 0 ≤ qj) : capSales capDemandEx 0 qj a b = 0 :=
  le_antisymm ((ce_sales_le hj).trans (min_le_left _ _)) (capSales_nonneg capDemandEx_nonneg le_rfl)

/-- Gross profit is bounded by any `M` bounding `p s` over feasible sales `0 ≤ s ≤ q̄ᵢ, D(p)`. -/
theorem ce_profit_le {qi qj a b M : ℝ} (hi : 0 ≤ qi) (hj : 0 ≤ qj)
    (hM : ∀ s, 0 ≤ s → s ≤ qi → s ≤ capDemandEx a → a * s ≤ M) :
    capProfit capDemandEx 0 qi qj a b ≤ M := by
  unfold capProfit
  rw [sub_zero]
  have h := ce_sales_le (qi := qi) (a := a) (b := b) hj
  exact hM _ (capSales_nonneg capDemandEx_nonneg hi) (h.trans (min_le_left _ _))
    (h.trans (min_le_right _ _))

/-- The monopoly bound: gross profit is at most `1/4`. -/
theorem ce_profit_le_quarter {qi qj a b : ℝ} (hi : 0 ≤ qi) (hj : 0 ≤ qj) :
    capProfit capDemandEx 0 qi qj a b ≤ 1 / 4 := by
  refine ce_profit_le hi hj fun s hs0 _ hsD => ?_
  rcases le_total a 0 with ha | ha
  · nlinarith
  rcases le_total 1 a with h1 | h1
  · rw [ce_D_of_ge h1] at hsD
    have : s = 0 := le_antisymm hsD hs0
    rw [this]; norm_num
  · rw [ce_D_of_le h1] at hsD
    nlinarith [mul_le_mul_of_nonneg_left hsD ha, sq_nonneg (a - 1 / 2)]

/-- The capacity-constrained monopoly bound: with `q̄ᵢ ≤ 1/2`, gross profit is at most
`(1 − q̄ᵢ)q̄ᵢ`. -/
theorem ce_profit_le_cournot {qi qj a b : ℝ} (hi : 0 ≤ qi) (hi' : qi ≤ 1 / 2) (hj : 0 ≤ qj) :
    capProfit capDemandEx 0 qi qj a b ≤ (1 - qi) * qi := by
  refine ce_profit_le hi hj fun s hs0 hsq hsD => ?_
  rcases le_total a 0 with ha | ha
  · nlinarith
  rcases le_total a (1 - qi) with hu | hu
  · nlinarith [mul_le_mul_of_nonneg_left hsq ha]
  rcases le_total 1 a with h1 | h1
  · rw [ce_D_of_ge h1] at hsD
    have : s = 0 := le_antisymm hsD hs0
    rw [this]; nlinarith
  · rw [ce_D_of_le h1] at hsD
    nlinarith [mul_le_mul_of_nonneg_left hsD ha,
      mul_nonneg (sub_nonneg.2 hu) (by linarith : (0 : ℝ) ≤ a - qi)]

/-- **Claim** (Tirole, §5.3.2.1, p. 215). `max_p p(1 − p) = 1/4`; a firm's gross profit in the
price game never exceeds this monopoly profit; with `c₀ ≥ 3/4` its net profit is strictly negative
for any capacity `q̄ᵢ ≥ 1/3` whatever the prices, whereas `q̄ᵢ = 0` earns `0`: firms do not invest
more than `1/3`. -/
theorem claim_5_3_h :
    IsGreatest (Set.range fun p : ℝ => p * (1 - p)) (1 / 4) ∧
      (∀ qi qj a b : ℝ, 0 ≤ qi → 0 ≤ qj → capProfit capDemandEx 0 qi qj a b ≤ 1 / 4) ∧
      ∀ c₀ qi qj a b : ℝ, 3 / 4 ≤ c₀ → 1 / 3 ≤ qi → 0 ≤ qj →
        capProfit capDemandEx 0 qi qj a b - c₀ * qi < 0 ∧
          capProfit capDemandEx 0 0 qj a b - c₀ * 0 = 0 := by
  refine ⟨⟨⟨1 / 2, by norm_num⟩, ?_⟩, fun qi qj a b hi hj => ce_profit_le_quarter hi hj,
    fun c₀ qi qj a b hc hi hj => ⟨?_, ?_⟩⟩
  · rintro _ ⟨p, rfl⟩
    nlinarith [sq_nonneg (p - 1 / 2)]
  · have hs0 : 0 ≤ capSales capDemandEx qi qj a b :=
      capSales_nonneg capDemandEx_nonneg (by linarith)
    have hsle := ce_sales_le (qi := qi) (a := a) (b := b) hj
    have hsq := hsle.trans (min_le_left _ _)
    have hsD := hsle.trans (min_le_right _ _)
    unfold capProfit
    rw [sub_zero]
    set s := capSales capDemandEx qi qj a b
    have h : a * s < 3 / 4 * qi := by
      rcases le_or_gt a 0 with ha | ha
      · nlinarith [mul_nonpos_of_nonpos_of_nonneg ha hs0]
      rcases lt_or_ge a (3 / 4) with h34 | h34
      · nlinarith [mul_le_mul_of_nonneg_left hsq ha.le]
      rcases le_total 1 a with h1 | h1
      · rw [ce_D_of_ge h1] at hsD
        have : s = 0 := le_antisymm hsD hs0
        rw [this]; nlinarith
      · rw [ce_D_of_le h1] at hsD
        nlinarith [mul_le_mul_of_nonneg_left hsD ha.le,
          mul_nonneg (show (0 : ℝ) ≤ a - 3 / 4 by linarith) (show (0 : ℝ) ≤ a - 1 / 4 by linarith)]
    nlinarith
  · unfold capProfit
    rw [ce_sales_zero hj]
    ring

/-- At `p* = 1 − (q̄ᵢ + q̄ⱼ)` a firm sells its whole capacity, whatever its rival charges. -/
theorem ce_guarantee {qi qj : ℝ} (hi : 0 ≤ qi) (hj : 0 ≤ qj) (b : ℝ) :
    capSales capDemandEx qi qj (1 - (qi + qj)) b = qi := by
  have hD : capDemandEx (1 - (qi + qj)) = qi + qj := by
    rw [ce_D_of_le (by linarith)]; ring
  rcases lt_trichotomy (1 - (qi + qj)) b with hb | rfl | hb
  · rw [capSales_lt hb, hD]; exact min_eq_left (by linarith)
  · rw [capSales_eq, hD]; exact min_eq_left (le_max_of_le_right (by linarith))
  · rw [capSales_gt hb, hD, max_eq_left (by linarith)]; exact min_eq_left (by linarith)

/-- **Equation (5.2)** (Tirole, p. 215). At `p₁ = p₂ = p* = 1 − (q̄ᵢ + q̄ⱼ)` both firms dump their
capacities and firm `i`'s gross profit is `Πⁱᵍ(q̄ᵢ, q̄ⱼ) = [1 − (q̄ᵢ + q̄ⱼ)]q̄ᵢ`. -/
theorem eq_5_2 {qi qj : ℝ} (hi : 0 ≤ qi) (hj : 0 ≤ qj) :
    capProfit capDemandEx 0 qi qj (1 - (qi + qj)) (1 - (qi + qj)) = (1 - (qi + qj)) * qi := by
  unfold capProfit
  rw [ce_guarantee hi hj, sub_zero]

/-- **Equation (5.3)** (Tirole, p. 216). Net of the investment cost `c₀q̄ᵢ`, the reduced-form
profit is `Πⁱⁿ(q̄ᵢ, q̄ⱼ) = {[1 − (q̄ᵢ + q̄ⱼ)] − c₀}q̄ᵢ`: the exact Cournot reduced form. -/
theorem eq_5_3 {qi qj : ℝ} (hi : 0 ≤ qi) (hj : 0 ≤ qj) (c₀ : ℝ) :
    capProfit capDemandEx 0 qi qj (1 - (qi + qj)) (1 - (qi + qj)) - c₀ * qi =
      ((1 - (qi + qj)) - c₀) * qi := by
  rw [eq_5_2 hi hj]; ring

/-- Firm `i` cannot gain by deviating from `p*` when `2q̄ᵢ + q̄ⱼ ≤ 1`. -/
theorem ce_side {qi qj : ℝ} (hi : 0 ≤ qi) (hj : 0 ≤ qj) (h : 2 * qi + qj ≤ 1) (p : ℝ) :
    capProfit capDemandEx 0 qi qj p (1 - (qi + qj)) ≤
      capProfit capDemandEx 0 qi qj (1 - (qi + qj)) (1 - (qi + qj)) := by
  rw [eq_5_2 hi hj]
  have hs0 : 0 ≤ capSales capDemandEx qi qj p (1 - (qi + qj)) :=
    capSales_nonneg capDemandEx_nonneg hi
  have hsle := ce_sales_le (qi := qi) (a := p) (b := 1 - (qi + qj)) hj
  unfold capProfit
  rw [sub_zero]
  set s := capSales capDemandEx qi qj p (1 - (qi + qj)) with hs
  have hsq : s ≤ qi := hsle.trans (min_le_left _ _)
  have hP0 : 0 ≤ (1 - (qi + qj)) * qi := mul_nonneg (by linarith) hi
  rcases le_or_gt p (1 - (qi + qj)) with hp | hp
  · rcases le_total 0 p with h0 | h0
    · nlinarith [mul_le_mul_of_nonneg_left hsq h0]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg h0 hs0]
  · have hgt : s ≤ max (capDemandEx p - qj) 0 := by
      rw [hs, capSales_gt hp]; exact min_le_right _ _
    rcases le_total 1 p with h1 | h1
    · rw [ce_D_of_ge h1] at hgt
      have : s = 0 := le_antisymm (hgt.trans (max_le (by linarith) le_rfl)) hs0
      rw [this, mul_zero]; exact hP0
    · rw [ce_D_of_le h1] at hgt
      rcases le_total (1 - p - qj) 0 with hu | hu
      · have : s = 0 := le_antisymm (hgt.trans (max_le hu le_rfl)) hs0
        rw [this, mul_zero]; exact hP0
      · rw [max_eq_left hu] at hgt
        have hp0 : 0 ≤ p := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hgt hp0,
          mul_nonneg (show 0 ≤ qi - (1 - p - qj) by linarith) (show 0 ≤ p - qi by linarith)]

/-- `(p*, p*)` is an equilibrium of the capacity game whenever `2q̄₁ + q̄₂ ≤ 1` and
`q̄₁ + 2q̄₂ ≤ 1`. -/
theorem ce_eqm {q₁ q₂ : ℝ} (h1 : 0 ≤ q₁) (h2 : 0 ≤ q₂) (h12 : 2 * q₁ + q₂ ≤ 1)
    (h21 : q₁ + 2 * q₂ ≤ 1) :
    IsCapNE capDemandEx 0 q₁ q₂ (1 - (q₁ + q₂)) (1 - (q₁ + q₂)) := by
  refine ⟨ce_side h1 h2 h12, fun p => ?_⟩
  have := ce_side h2 h1 (by linarith) p
  rwa [add_comm q₂ q₁] at this

/-- **Claim** (Tirole, §5.3.2.1, p. 215). If `q̄₁, q̄₂ ∈ [0, 1/3]`, both firms charging
`p* = 1 − (q̄₁ + q̄₂)` is a Nash equilibrium of the price game with efficient rationing, in which
each firm earns (5.2). -/
theorem claim_5_3_i {q₁ q₂ : ℝ} (h1 : 0 ≤ q₁) (h1' : q₁ ≤ 1 / 3) (h2 : 0 ≤ q₂) (h2' : q₂ ≤ 1 / 3) :
    IsNashPair (capProfit capDemandEx 0 q₁ q₂) (capProfit capDemandEx 0 q₂ q₁)
      (1 - (q₁ + q₂)) (1 - (q₁ + q₂)) :=
  ce_eqm h1 h2 (by linarith) (by linarith)

/-- **Claim** (Tirole, §5.3.2.1, p. 215: "This equilibrium is unique"). With positive capacities
and `q̄₁ + q̄₂ < 1`, every Nash equilibrium of the price game has `p₁ = p₂ = p*`. -/
theorem claim_5_3_i_unique {q₁ q₂ p₁ p₂ : ℝ} (h1 : 0 < q₁) (h2 : 0 < q₂) (hQ : q₁ + q₂ < 1)
    (hne : IsCapNE capDemandEx 0 q₁ q₂ p₁ p₂) :
    p₁ = 1 - (q₁ + q₂) ∧ p₂ = 1 - (q₁ + q₂) := by
  have hg : capProfit capDemandEx 0 q₁ q₂ (1 - (q₁ + q₂)) p₂ = (1 - (q₁ + q₂)) * q₁ := by
    unfold capProfit; rw [ce_guarantee h1.le h2.le, sub_zero]
  have hpos : 0 < capProfit capDemandEx 0 q₁ q₂ p₁ p₂ := by
    have := hne.1 (1 - (q₁ + q₂))
    rw [hg] at this
    nlinarith [mul_pos (sub_pos.2 hQ) h1]
  obtain ⟨h12, hx⟩ := capNE_eq capDemandEx_cont capDemandEx_nonneg capDemandEx_anti h1 h2 hne hpos
  have e : 1 - p₁ = q₁ + q₂ := by
    unfold capDemandEx at hx
    rcases le_total 0 (1 - p₁) with h | h
    · rw [max_eq_right h] at hx; exact hx
    · rw [max_eq_left h] at hx; linarith
  exact ⟨by linarith, by rw [← h12]; linarith⟩

/-- A firm whose rival has no capacity earns, in any best response, the capacity-constrained
monopoly profit `(1 − q̄ᵢ)q̄ᵢ` (for `q̄ᵢ ≤ 1/2`). -/
theorem ce_payoff_alone {qi a b : ℝ} (hi : 0 ≤ qi) (hi' : qi ≤ 1 / 2)
    (hbr : ∀ p, capProfit capDemandEx 0 qi 0 p a ≤ capProfit capDemandEx 0 qi 0 b a) :
    capProfit capDemandEx 0 qi 0 b a = (1 - qi) * qi := by
  refine le_antisymm (ce_profit_le_cournot hi hi' le_rfl) ?_
  have h := hbr (1 - (qi + 0))
  unfold capProfit at h ⊢
  rw [ce_guarantee hi le_rfl, add_zero] at h
  linarith

/-- **Claim, correction** (Tirole, §5.3.2.1, p. 215): uniqueness fails when a capacity is zero.
With `q̄₁ = 0`, `q̄₂ = 1/3`, the prices `p₁ = 0`, `p₂ = 2/3 = p*` form an equilibrium (firm 1's
price is arbitrary), different from `p₁ = p₂ = p*`. -/
theorem claim_5_3_i_zero_capacity :
    IsCapNE capDemandEx 0 0 (1 / 3) 0 (2 / 3) ∧ (0 : ℝ) ≠ 1 - (0 + 1 / 3) := by
  refine ⟨⟨fun p => ?_, fun p => ?_⟩, by norm_num⟩
  · unfold capProfit
    rw [ce_sales_zero (by norm_num), ce_sales_zero (by norm_num)]
    norm_num
  · have hv : capProfit capDemandEx 0 (1 / 3) 0 (2 / 3) 0 = 2 / 9 := by
      unfold capProfit
      rw [capSales_gt (by norm_num), ce_D_of_le (by norm_num)]
      norm_num
    rw [hv]
    have := ce_profit_le_cournot (qi := 1 / 3) (qj := 0) (a := p) (b := 0) (by norm_num)
      (by norm_num) le_rfl
    linarith

/-- **Claim** (Tirole, §5.3.2.1, p. 215): the Cournot profit. For a price `p` between `p*` and
`1 − q̄ⱼ`, when the rival charges `p*`, firm `i` sells `q = 1 − p − q̄ⱼ ∈ [0, q̄ᵢ)` and earns
`p(1 − p − q̄ⱼ) = (1 − q − q̄ⱼ)q`. This is concave in `q` with derivative `1 − 2q − q̄ⱼ`, which at
`q = q̄ᵢ` is `1 − 2q̄ᵢ − q̄ⱼ ≥ 0` for `q̄ᵢ, q̄ⱼ ≤ 1/3` (`> 0` below `1/3`). -/
theorem claim_5_3_i_cournot {qi qj p : ℝ} (hj : 0 ≤ qj)
    (hp : 1 - (qi + qj) < p) (hp' : p ≤ 1 - qj) :
    capProfit capDemandEx 0 qi qj p (1 - (qi + qj)) = (1 - (1 - p - qj) - qj) * (1 - p - qj) ∧
      0 ≤ 1 - p - qj ∧ 1 - p - qj < qi ∧
      HasDerivAt (fun q => (1 - q - qj) * q) (1 - 2 * qi - qj) qi ∧
      (qi ≤ 1 / 3 → qj ≤ 1 / 3 → 0 ≤ 1 - 2 * qi - qj) ∧
      (qi < 1 / 3 → qj < 1 / 3 → 0 < 1 - 2 * qi - qj) := by
  refine ⟨?_, by linarith, by linarith, ?_, fun h1 h2 => by linarith, fun h1 h2 => by linarith⟩
  · unfold capProfit
    rw [capSales_gt hp, ce_D_of_le (by linarith), max_eq_left (by linarith),
      min_eq_right (by linarith)]
    ring
  · have h := ((hasDerivAt_id' qi).const_sub (1 - qj) |>.mul (hasDerivAt_id' qi))
    convert h using 1
    · funext q; simp only [Pi.mul_apply]; ring
    · ring

/-! ### Exercise 5.2: proportional rationing (pp. 216, 234) -/

/-- Sales in the capacity game under **proportional rationing** (Tirole, Exercise 5.2): as
`capSales`, except that the high-price firm faces the proportional residual demand
`D(pᵢ)(D(pⱼ) − sⱼ)/D(pⱼ)` left by its rival's sales `sⱼ = min{q̄ⱼ, D(pⱼ)}`. -/
noncomputable def propCapSales (x : ℝ → ℝ) (qi qj a b : ℝ) : ℝ :=
  if a < b then min qi (x a)
  else if b < a then min qi (propResid x b (min qj (x b)) a)
  else min qi (max (x a / 2) (x a - qj))

/-- The profit `(pᵢ − c)sᵢ` under proportional rationing. -/
noncomputable def propCapProfit (x : ℝ → ℝ) (c qi qj a b : ℝ) : ℝ :=
  (a - c) * propCapSales x qi qj a b

theorem propCapSales_lt {x : ℝ → ℝ} {qi qj a b : ℝ} (h : a < b) :
    propCapSales x qi qj a b = min qi (x a) := by
  unfold propCapSales; simp only [h, ↓reduceIte]

theorem propCapSales_gt {x : ℝ → ℝ} {qi qj a b : ℝ} (h : b < a) :
    propCapSales x qi qj a b = min qi (propResid x b (min qj (x b)) a) := by
  unfold propCapSales; simp only [not_lt.2 h.le, h, ↓reduceIte]

theorem propCapSales_eq {x : ℝ → ℝ} {qi qj a : ℝ} :
    propCapSales x qi qj a a = min qi (max (x a / 2) (x a - qj)) := by
  unfold propCapSales; simp only [lt_irrefl, ↓reduceIte]

/-- **Exercise 5.2, gross profit** (Tirole, p. 216): under proportional rationing, at
`p₁ = p₂ = p* = 1 − (q̄₁ + q̄₂)` firm `i` sells its capacity and earns
`Πⁱᵍ(q̄ᵢ, q̄ⱼ) = q̄ᵢ(1 − q̄ᵢ − q̄ⱼ)`. -/
theorem exercise_5_2_ii {qi qj : ℝ} (hi : 0 ≤ qi) (hj : 0 ≤ qj) :
    propCapProfit capDemandEx 0 qi qj (1 - (qi + qj)) (1 - (qi + qj)) = qi * (1 - qi - qj) := by
  unfold propCapProfit
  rw [propCapSales_eq, ce_D_of_le (by linarith), min_eq_left (le_max_of_le_right (by linarith))]
  ring

/-- Firm `i` cannot gain by deviating from `p*` under proportional rationing when
`q̄ᵢ + q̄ⱼ ≤ 1/2` (so `p* ≥ 1/2`). -/
theorem exercise_5_2_side {qi qj : ℝ} (hi : 0 ≤ qi) (hj : 0 ≤ qj) (h : qi + qj ≤ 1 / 2) (p : ℝ) :
    propCapProfit capDemandEx 0 qi qj p (1 - (qi + qj)) ≤
      propCapProfit capDemandEx 0 qi qj (1 - (qi + qj)) (1 - (qi + qj)) := by
  rw [exercise_5_2_ii hi hj]
  unfold propCapProfit
  rw [sub_zero]
  have hP0 : 0 ≤ qi * (1 - qi - qj) := mul_nonneg hi (by linarith)
  rcases lt_trichotomy p (1 - (qi + qj)) with hp | hp | hp
  · rw [propCapSales_lt hp]
    have hs0 : 0 ≤ min qi (capDemandEx p) := le_min hi (capDemandEx_nonneg p)
    have hsq : min qi (capDemandEx p) ≤ qi := min_le_left _ _
    rcases le_total 0 p with h0 | h0
    · nlinarith [mul_le_mul_of_nonneg_left hsq h0]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg h0 hs0]
  · rw [hp, propCapSales_eq, ce_D_of_le (by linarith),
      min_eq_left (le_max_of_le_right (by linarith))]
    linarith
  · rw [propCapSales_gt hp]
    have hD : capDemandEx (1 - (qi + qj)) = qi + qj := by rw [ce_D_of_le (by linarith)]; ring
    have hp0 : 0 < p := by linarith
    have hle : min qi (propResid capDemandEx (1 - (qi + qj))
        (min qj (capDemandEx (1 - (qi + qj)))) p) ≤ capDemandEx p * (qi / (qi + qj)) := by
      refine (min_le_right _ _).trans (le_of_eq ?_)
      unfold propResid
      rw [hD, min_eq_left (by linarith)]
      ring_nf
    have hr : 0 ≤ qi / (qi + qj) := div_nonneg hi (by linarith)
    refine (mul_le_mul_of_nonneg_left hle hp0.le).trans ?_
    rcases le_total 1 p with h1 | h1
    · rw [ce_D_of_ge h1]; nlinarith
    · rw [ce_D_of_le h1]
      rcases eq_or_lt_of_le (add_nonneg hi hj) with hQ | hQ
      · rw [← hQ, div_zero]; nlinarith
      · have hrQ : qi / (qi + qj) * (qi + qj) = qi := div_mul_cancel₀ qi hQ.ne'
        have hpp : p * (1 - p) ≤ (1 - (qi + qj)) * (qi + qj) := by
          nlinarith [mul_nonneg (show 0 ≤ p - (1 - (qi + qj)) by linarith)
            (show 0 ≤ p + (1 - (qi + qj)) - 1 by linarith)]
        nlinarith [mul_le_mul_of_nonneg_right hpp hr]

/-- **Exercise 5.2** (Tirole, p. 216, Answer p. 234). Demand `1 − p`, zero marginal cost up to
capacity, proportional rationing, capacities `q̄₁, q̄₂ < 1/4`: both firms charging
`p* = 1 − (q̄₁ + q̄₂)` is a Nash equilibrium of the price game. -/
theorem exercise_5_2_i {q₁ q₂ : ℝ} (h1 : 0 ≤ q₁) (h1' : q₁ < 1 / 4) (h2 : 0 ≤ q₂)
    (h2' : q₂ < 1 / 4) :
    IsNashPair (propCapProfit capDemandEx 0 q₁ q₂) (propCapProfit capDemandEx 0 q₂ q₁)
      (1 - (q₁ + q₂)) (1 - (q₁ + q₂)) := by
  refine ⟨exercise_5_2_side h1 h2 (by linarith), fun p => ?_⟩
  have := exercise_5_2_side h2 h1 (by linarith) p
  rwa [add_comm q₂ q₁] at this

/-- Exercise 5.2 needs small capacities: under proportional rationing with
`q̄₁ = q̄₂ = 1/3`, `(p*, p*) = (1/3, 1/3)` is not an equilibrium (firm 1 earns `1/8 > 1/9` at
`p = 1/2`), whereas under efficient rationing it is (`claim_5_3_i`). -/
theorem exercise_5_2_needs_small :
    ¬ IsNashPair (propCapProfit capDemandEx 0 (1 / 3) (1 / 3))
      (propCapProfit capDemandEx 0 (1 / 3) (1 / 3)) (1 / 3) (1 / 3) := by
  intro h
  have hd := h.1 (1 / 2)
  unfold propCapProfit at hd
  rw [propCapSales_gt (by norm_num), propCapSales_eq] at hd
  unfold propResid at hd
  rw [ce_D_of_le (by norm_num), ce_D_of_le (by norm_num)] at hd
  norm_num at hd

/-! ### Larger capacities (p. 216) -/

/-- **Claim** (Tirole, §5.3.2.1, p. 216), in the example: for larger capacities there is no
pure-strategy equilibrium, unless capacities allow each firm to supply the whole demand at the
competitive price. If `q̄₂ > 0` and `q̄₁ > (1 − q̄₂)/2 > 0` (firm 1's capacity exceeds its Cournot
best response) there is no pure-strategy equilibrium (MWG, Exercise 12.C.11(b)); if
`q̄₁, q̄₂ ≥ D(0) = 1`, the Bertrand prices `p₁ = p₂ = 0` form an equilibrium. -/
theorem claim_5_3_j :
    (∀ q₁ q₂ : ℝ, 0 < q₂ → q₂ < 1 → (1 - q₂) / 2 < q₁ →
      ¬ ∃ p₁ p₂, IsCapNE capDemandEx 0 q₁ q₂ p₁ p₂) ∧
    ∀ q₁ q₂ : ℝ, 1 ≤ q₁ → 1 ≤ q₂ → IsCapNE capDemandEx 0 q₁ q₂ 0 0 := by
  refine ⟨fun q₁ q₂ h2 h2' h1 => ?_, fun q₁ q₂ h1 h2 => ?_⟩
  · have hbr : IsCournotBRc (fun Q => 1 - Q) 0 q₂ ((1 - q₂) / 2) :=
      ⟨by linarith, fun y _ => by nlinarith [sq_nonneg (y - (1 - q₂) / 2)]⟩
    exact exercise_12_C_11b capDemandEx_cont capDemandEx_nonneg capDemandEx_anti
      capDemandEx_concave capDemandEx_inv (by linarith) h2
      (Or.inl ⟨(1 - q₂) / 2, hbr, by linarith, h1⟩)
  · have side : ∀ qi qj : ℝ, 1 ≤ qi → 1 ≤ qj → ∀ p,
        capProfit capDemandEx 0 qi qj p 0 ≤ capProfit capDemandEx 0 qi qj 0 0 := by
      intro qi qj hi hj p
      have h0 : capProfit capDemandEx 0 qi qj 0 0 = 0 := by unfold capProfit; ring
      rw [h0]
      unfold capProfit
      rcases le_or_gt p 0 with hp | hp
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
          (capSales_nonneg capDemandEx_nonneg (by linarith))
      · rw [capSales_gt hp]
        have hD : capDemandEx p ≤ 1 := max_le (by norm_num) (by linarith)
        rw [max_eq_right (by linarith), min_eq_right (by linarith), mul_zero]
    exact ⟨side q₁ q₂ h1 h2, side q₂ q₁ h2 h1⟩

/-! ### §5.3.3-§5.3.4 Two-stage games and the Cournot reduced form (pp. 216-217) -/

/-- **Claim** (Tirole, §5.3.4, p. 217): the exact Cournot reduced form implies the Cournot
outcome in the two-stage game. Suppose every equilibrium of every second-stage (price) subgame
`h = (x₁, x₂)` gives the firms the Cournot payoffs `K₁(x₁, x₂)`, `K₂(x₂, x₁)` (an exact Cournot
reduced form). Then a profile is a subgame-perfect equilibrium of the two-stage game iff it
induces an equilibrium in every price subgame and the capacities `(x₁, x₂)` are a Cournot
equilibrium (a Nash equilibrium of the game with payoffs `K₁`, `K₂`). -/
theorem claim_5_3_m {X₁ X₂ A₁ A₂ : Type*} (U₁ : X₁ × X₂ → A₁ → A₂ → ℝ)
    (U₂ : X₁ × X₂ → A₂ → A₁ → ℝ) (K₁ : X₁ → X₂ → ℝ) (K₂ : X₂ → X₁ → ℝ)
    (hred : ∀ h a b, IsNashPair (U₁ h) (U₂ h) a b → U₁ h a b = K₁ h.1 h.2 ∧ U₂ h b a = K₂ h.2 h.1)
    (x₁ : X₁) (x₂ : X₂) (s₁ : X₁ × X₂ → A₁) (s₂ : X₁ × X₂ → A₂) :
    IsTwoStageSPE U₁ U₂ x₁ x₂ s₁ s₂ ↔
      (∀ h, IsNashPair (U₁ h) (U₂ h) (s₁ h) (s₂ h)) ∧ IsNashPair K₁ K₂ x₁ x₂ := by
  rw [claim_introII_b]
  refine and_congr_right fun hs => ?_
  have e1 : (fun y z => U₁ (y, z) (s₁ (y, z)) (s₂ (y, z))) = K₁ :=
    funext fun y => funext fun z => (hred (y, z) _ _ (hs (y, z))).1
  have e2 : (fun z y => U₂ (y, z) (s₂ (y, z)) (s₁ (y, z))) = K₂ :=
    funext fun z => funext fun y => (hred (y, z) _ _ (hs (y, z))).2
  rw [e1, e2]

/-- Capacities in `[0, 1/3]`, the relevant range by `claim_5_3_h`. -/
abbrev CapSet : Type := {q : ℝ // 0 ≤ q ∧ q ≤ 1 / 3}

/-- Firm 1's payoff in the two-stage game of the example: gross profit of the price game minus
the investment cost `c₀q̄₁`. -/
noncomputable def ceU₁ (c₀ : ℝ) (h : CapSet × CapSet) (a b : ℝ) : ℝ :=
  capProfit capDemandEx 0 h.1.1 h.2.1 a b - c₀ * h.1.1

/-- Firm 2's payoff in the two-stage game of the example (own price first). -/
noncomputable def ceU₂ (c₀ : ℝ) (h : CapSet × CapSet) (a b : ℝ) : ℝ :=
  capProfit capDemandEx 0 h.2.1 h.1.1 a b - c₀ * h.2.1

/-- The Cournot profit (5.3) with inverse demand `1 − Q` and unit cost `c₀`. -/
def ceK (c₀ : ℝ) (x y : CapSet) : ℝ := (1 - (x.1 + y.1) - c₀) * x.1

/-- The second-stage policy `p* = 1 − (q̄₁ + q̄₂)`. -/
def cePolicy (h : CapSet × CapSet) : ℝ := 1 - (h.1.1 + h.2.1)

/-- **Exact Cournot reduced form** in the example (Tirole, pp. 215-216): with capacities in
`[0, 1/3]`, every Nash equilibrium of the price subgame gives each firm the gross profit (5.2),
`[1 − (q̄₁ + q̄₂)]q̄ᵢ`. -/
theorem ce_eqm_payoff {q₁ q₂ a b : ℝ} (h1 : 0 ≤ q₁) (h1' : q₁ ≤ 1 / 3) (h2 : 0 ≤ q₂)
    (h2' : q₂ ≤ 1 / 3) (hne : IsCapNE capDemandEx 0 q₁ q₂ a b) :
    capProfit capDemandEx 0 q₁ q₂ a b = (1 - (q₁ + q₂)) * q₁ ∧
      capProfit capDemandEx 0 q₂ q₁ b a = (1 - (q₁ + q₂)) * q₂ := by
  have zero : ∀ qj c d : ℝ, 0 ≤ qj → capProfit capDemandEx 0 0 qj c d = 0 := fun qj c d hj => by
    unfold capProfit; rw [ce_sales_zero hj, mul_zero]
  rcases eq_or_lt_of_le h1 with e1 | p1
  · subst e1
    refine ⟨by rw [zero q₂ a b h2]; ring, ?_⟩
    rw [ce_payoff_alone h2 (by linarith) hne.2]
    ring
  rcases eq_or_lt_of_le h2 with e2 | p2
  · subst e2
    refine ⟨?_, by rw [zero q₁ b a h1]; ring⟩
    rw [ce_payoff_alone h1 (by linarith) hne.1]
    ring
  obtain ⟨ha, hb⟩ := claim_5_3_i_unique p1 p2 (by linarith) hne
  subst ha hb
  refine ⟨eq_5_2 h1 h2, ?_⟩
  rw [add_comm q₁ q₂]
  exact eq_5_2 h2 h1

/-- The best response in the Cournot game of the example (capacities in `[0, 1/3]`, cost
`c₀ ∈ [3/4, 1]`): `x = max{(1 − c₀ − y)/2, 0}`. -/
theorem ce_br {c₀ x y : ℝ} (hc : 3 / 4 ≤ c₀) (hy : 0 ≤ y) (hx : 0 ≤ x)
    (hbr : ∀ z, 0 ≤ z → z ≤ 1 / 3 → (1 - (z + y) - c₀) * z ≤ (1 - (x + y) - c₀) * x) :
    x = max ((1 - c₀ - y) / 2) 0 := by
  rcases le_total 0 (1 - c₀ - y) with h | h
  · rw [max_eq_left (by linarith)]
    have hd := hbr ((1 - c₀ - y) / 2) (by linarith) (by linarith)
    have hsq : (x - (1 - c₀ - y) / 2) ^ 2 = 0 :=
      le_antisymm (by nlinarith) (sq_nonneg _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq
    linarith
  · rw [max_eq_right (by linarith)]
    have hd := hbr 0 le_rfl (by norm_num)
    have : x ≤ 0 := by nlinarith
    linarith

/-- The Cournot game of the example has the unique equilibrium `q̄₁ = q̄₂ = (1 − c₀)/3`. -/
theorem ce_cournot_nash {c₀ : ℝ} (hc : 3 / 4 ≤ c₀) (hc1 : c₀ ≤ 1) (x y : CapSet) :
    IsNashPair (ceK c₀) (ceK c₀) x y ↔ x.1 = (1 - c₀) / 3 ∧ y.1 = (1 - c₀) / 3 := by
  constructor
  · rintro ⟨h1, h2⟩
    have bx := ce_br hc y.2.1 x.2.1 fun z hz hz' => h1 ⟨z, hz, hz'⟩
    have by' := ce_br hc x.2.1 y.2.1 fun z hz hz' => by
      have := h2 ⟨z, hz, hz'⟩
      unfold ceK at this
      simp only at this
      linarith
    rcases le_total 0 (1 - c₀ - y.1) with hy | hy <;>
      rcases le_total 0 (1 - c₀ - x.1) with hx | hx
    · rw [max_eq_left (by linarith)] at bx by'
      constructor <;> linarith
    · rw [max_eq_left (by linarith)] at bx
      rw [max_eq_right (by linarith)] at by'
      constructor <;> linarith
    · rw [max_eq_right (by linarith)] at bx
      rw [max_eq_left (by linarith)] at by'
      constructor <;> linarith
    · rw [max_eq_right (by linarith)] at bx by'
      constructor <;> linarith
  · rintro ⟨hx, hy⟩
    refine ⟨fun z => ?_, fun z => ?_⟩
    · unfold ceK; rw [hx, hy]; nlinarith [sq_nonneg (z.1 - (1 - c₀) / 3)]
    · unfold ceK; rw [hx, hy]; nlinarith [sq_nonneg (z.1 - (1 - c₀) / 3)]

/-- The exact Cournot reduced form of the two-stage game of the example, in the form used by
`claim_5_3_m`. -/
theorem ce_hred (c₀ : ℝ) (h : CapSet × CapSet) (a b : ℝ)
    (hne : IsNashPair (ceU₁ c₀ h) (ceU₂ c₀ h) a b) :
    ceU₁ c₀ h a b = ceK c₀ h.1 h.2 ∧ ceU₂ c₀ h b a = ceK c₀ h.2 h.1 := by
  have hcap : IsCapNE capDemandEx 0 h.1.1 h.2.1 a b :=
    ⟨fun p => by have := hne.1 p; unfold ceU₁ at this; linarith,
      fun p => by have := hne.2 p; unfold ceU₂ at this; linarith⟩
  obtain ⟨e1, e2⟩ := ce_eqm_payoff h.1.2.1 h.1.2.2 h.2.2.1 h.2.2.2 hcap
  unfold ceU₁ ceU₂ ceK
  rw [e1, e2]
  constructor <;> ring

/-- The policy `p*` is a Nash equilibrium of every price subgame with capacities in `[0, 1/3]`. -/
theorem ce_policy_nash (c₀ : ℝ) (h : CapSet × CapSet) :
    IsNashPair (ceU₁ c₀ h) (ceU₂ c₀ h) (cePolicy h) (cePolicy h) := by
  have hne := claim_5_3_i h.1.2.1 h.1.2.2 h.2.2.1 h.2.2.2
  refine ⟨fun p => ?_, fun p => ?_⟩
  · unfold ceU₁ cePolicy; linarith [hne.1 p]
  · unfold ceU₂ cePolicy; linarith [hne.2 p]

/-- **Claim** (Tirole, §5.3.3, p. 216): in the example the two-stage game (capacities, observed,
then prices) is equivalent to the one-stage Cournot game. With capacities in `[0, 1/3]` and
`c₀ ∈ [3/4, 1]`: every subgame-perfect equilibrium has the Cournot capacities
`q̄₁ = q̄₂ = (1 − c₀)/3`; the profile with these capacities and second-stage prices `p*` is
subgame perfect; and for `c₀ < 1` every subgame-perfect equilibrium charges the Cournot price
`p = P(q̄₁ + q̄₂) = (1 + 2c₀)/3`. -/
theorem claim_5_3_k {c₀ : ℝ} (hc : 3 / 4 ≤ c₀) (hc1 : c₀ ≤ 1) :
    (∀ (x₁ x₂ : CapSet) (s₁ s₂ : CapSet × CapSet → ℝ),
      IsTwoStageSPE (ceU₁ c₀) (ceU₂ c₀) x₁ x₂ s₁ s₂ →
        x₁.1 = (1 - c₀) / 3 ∧ x₂.1 = (1 - c₀) / 3) ∧
    IsTwoStageSPE (ceU₁ c₀) (ceU₂ c₀) ⟨(1 - c₀) / 3, by constructor <;> linarith⟩
      ⟨(1 - c₀) / 3, by constructor <;> linarith⟩ cePolicy cePolicy ∧
    (c₀ < 1 → ∀ (x₁ x₂ : CapSet) (s₁ s₂ : CapSet × CapSet → ℝ),
      IsTwoStageSPE (ceU₁ c₀) (ceU₂ c₀) x₁ x₂ s₁ s₂ →
        s₁ (x₁, x₂) = (1 + 2 * c₀) / 3 ∧ s₂ (x₁, x₂) = (1 + 2 * c₀) / 3) := by
  have hm := claim_5_3_m (ceU₁ c₀) (ceU₂ c₀) (ceK c₀) (ceK c₀) (ce_hred c₀)
  refine ⟨fun x₁ x₂ s₁ s₂ h => ?_, ?_, fun hlt x₁ x₂ s₁ s₂ h => ?_⟩
  · exact (ce_cournot_nash hc hc1 x₁ x₂).1 ((hm x₁ x₂ s₁ s₂).1 h).2
  · exact (hm _ _ _ _).2 ⟨ce_policy_nash c₀, (ce_cournot_nash hc hc1 _ _).2 ⟨rfl, rfl⟩⟩
  · obtain ⟨hs, hn⟩ := (hm x₁ x₂ s₁ s₂).1 h
    obtain ⟨e1, e2⟩ := (ce_cournot_nash hc hc1 x₁ x₂).1 hn
    have hne := hs (x₁, x₂)
    have hcap : IsCapNE capDemandEx 0 x₁.1 x₂.1 (s₁ (x₁, x₂)) (s₂ (x₁, x₂)) :=
      ⟨fun p => by have := hne.1 p; unfold ceU₁ at this; linarith,
        fun p => by have := hne.2 p; unfold ceU₂ at this; linarith⟩
    obtain ⟨p1, p2⟩ := claim_5_3_i_unique (by rw [e1]; linarith) (by rw [e2]; linarith)
      (by rw [e1, e2]; linarith) hcap
    rw [p1, p2, e1, e2]
    constructor <;> ring

/-! ### §5.3.4 Strategic substitutes and the Hotelling reduced form (p. 218) -/

/-- **Claim** (Tirole, §5.3.4, p. 218). For the Cournot profit `Πⁱ = [P(q̄ᵢ + q̄ⱼ) − c]q̄ᵢ`, the
marginal profit is `P'q̄ᵢ + P − c` and the cross-partial derivative is
`∂²Πⁱ/∂q̄ᵢ∂q̄ⱼ = P' + P''q̄ᵢ`; it is negative (strategic substitutes) when `P' < 0`, `P'' ≤ 0`
(concave inverse demand) and `q̄ᵢ ≥ 0`. -/
theorem claim_5_3_n {P P' P'' : ℝ → ℝ} (c : ℝ) (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hP' : ∀ Q, HasDerivAt P' (P'' Q) Q) (qi qj : ℝ) :
    HasDerivAt (fun x => (P (x + qj) - c) * x) (P' (qi + qj) * qi + (P (qi + qj) - c)) qi ∧
      HasDerivAt (fun y => P' (qi + y) * qi + (P (qi + y) - c))
        (P' (qi + qj) + P'' (qi + qj) * qi) qj ∧
      (P' (qi + qj) < 0 → P'' (qi + qj) ≤ 0 → 0 ≤ qi →
        P' (qi + qj) + P'' (qi + qj) * qi < 0) := by
  have hx : HasDerivAt (fun x => x + qj) 1 qi := (hasDerivAt_id' qi).add_const qj
  have hy : HasDerivAt (fun y => qi + y) 1 qj := (hasDerivAt_id' qj).const_add qi
  refine ⟨?_, ?_, fun h1 h2 h3 => by nlinarith⟩
  · have h := (((hP (qi + qj)).comp qi hx).sub_const c).mul (hasDerivAt_id' qi)
    exact h.congr_deriv (by simp only [Function.comp_apply]; ring)
  · have h := (((hP' (qi + qj)).comp qj hy).mul_const qi).add
      (((hP (qi + qj)).comp qj hy).sub_const c)
    exact h.congr_deriv (by ring)

/-- `claim_5_3_n` applies to linear inverse demand `P(Q) = 1 − Q`: `P' = −1`, `P'' = 0`, and the
quantities are strategic substitutes. -/
theorem claim_5_3_n_instance :
    (∀ Q : ℝ, HasDerivAt (fun Q => 1 - Q) (-1) Q) ∧ (∀ Q : ℝ, HasDerivAt (fun _ => (-1 : ℝ)) 0 Q) ∧
      StrategicSubstitutes (fun qi qj : ℝ =>
        (fun _ : ℝ => (-1 : ℝ)) (qi + qj) + (fun _ : ℝ => (0 : ℝ)) (qi + qj) * qi) := by
  refine ⟨fun Q => ?_, fun Q => hasDerivAt_const Q _, fun a b => by norm_num⟩
  simpa using (hasDerivAt_id' Q).const_sub 1

/-- Tirole's reduced-form Hotelling profit `Πⁱ(cᵢ, cⱼ) = (t + (cⱼ − cᵢ)/3)²/(2t)` (p. 218). -/
noncomputable def hotReduced (t ci cj : ℝ) : ℝ := (t + (cj - ci) / 3) ^ 2 / (2 * t)

theorem ce_hotelling_ordered {t c₁ c₂ : ℝ} (ht : 0 < t) (h12 : c₁ ≤ c₂) (hlt : c₂ - c₁ < 3 * t) :
    (∀ p₁ p₂, IsNashPair (lcProfit t 1 c₁) (lcProfit t 1 c₂) p₁ p₂ ↔
      p₁ = t + (2 * c₁ + c₂) / 3 ∧ p₂ = t + (2 * c₂ + c₁) / 3) ∧
    lcProfit t 1 c₁ (t + (2 * c₁ + c₂) / 3) (t + (2 * c₂ + c₁) / 3) = hotReduced t c₁ c₂ ∧
    lcProfit t 1 c₂ (t + (2 * c₂ + c₁) / 3) (t + (2 * c₁ + c₂) / 3) = hotReduced t c₂ c₁ := by
  obtain ⟨hiff, -⟩ := (exercise_12_C_17 (M := 1) ht one_pos h12).1 hlt
  obtain ⟨e1, e2, -⟩ := exercise_12_C_17_statics (M := 1) ht one_pos c₁ h12 hlt
  have e : t + (2 * c₂ + c₁) / 3 = t + (c₁ + 2 * c₂) / 3 := by ring
  refine ⟨fun p₁ p₂ => ?_, ?_, ?_⟩
  · change IsLCNash2 t 1 c₁ c₂ p₁ p₂ ↔ _
    rw [hiff p₁ p₂, e]
  · rw [e, e1]; unfold hotReduced; ring
  · rw [e, e2]; unfold hotReduced; ring

/-- **Claim** (Tirole, §5.3.4, p. 218): the Hotelling reduced form. Two firms at the ends of a
linear city of length 1 (unit mass of consumers, transport cost `t` per unit distance) with unit
costs `c₁, c₂`, `|c₂ − c₁| < 3t`. The price game has the unique equilibrium
`pᵢ = t + (2cᵢ + cⱼ)/3`, and firm `i`'s equilibrium profit is `(t + (cⱼ − cᵢ)/3)²/(2t)`. -/
theorem claim_5_3_o {t c₁ c₂ : ℝ} (ht : 0 < t) (hc : |c₂ - c₁| < 3 * t) :
    (∀ p₁ p₂, IsNashPair (lcProfit t 1 c₁) (lcProfit t 1 c₂) p₁ p₂ ↔
      p₁ = t + (2 * c₁ + c₂) / 3 ∧ p₂ = t + (2 * c₂ + c₁) / 3) ∧
    lcProfit t 1 c₁ (t + (2 * c₁ + c₂) / 3) (t + (2 * c₂ + c₁) / 3) = hotReduced t c₁ c₂ ∧
    lcProfit t 1 c₂ (t + (2 * c₂ + c₁) / 3) (t + (2 * c₁ + c₂) / 3) = hotReduced t c₂ c₁ := by
  obtain ⟨hl, hr⟩ := abs_lt.1 hc
  rcases le_total c₁ c₂ with h12 | h21
  · exact ce_hotelling_ordered ht h12 hr
  · obtain ⟨hiff, e1, e2⟩ := ce_hotelling_ordered ht h21 (by linarith)
    refine ⟨fun p₁ p₂ => ?_, e2, e1⟩
    have hs : IsNashPair (lcProfit t 1 c₁) (lcProfit t 1 c₂) p₁ p₂ ↔
        IsNashPair (lcProfit t 1 c₂) (lcProfit t 1 c₁) p₂ p₁ := And.comm
    rw [hs, hiff, and_comm]

/-- **Claim** (Tirole, §5.3.4, p. 218): costs are strategic substitutes in the Hotelling reduced
form. `∂Πⁱ/∂cᵢ = −(t + (cⱼ − cᵢ)/3)/(3t)` and `∂²Πⁱ/∂cᵢ∂cⱼ = −1/(9t) < 0`. -/
theorem claim_5_3_p {t : ℝ} (ht : 0 < t) (ci cj : ℝ) :
    HasDerivAt (fun x => hotReduced t x cj) (-(t + (cj - ci) / 3) / (3 * t)) ci ∧
      HasDerivAt (fun y => -(t + (y - ci) / 3) / (3 * t)) (-1 / (9 * t)) cj ∧
      StrategicSubstitutes (fun _ _ : ℝ => -1 / (9 * t)) := by
  refine ⟨?_, ?_, fun _ _ => div_neg_of_neg_of_pos (by norm_num) (by positivity)⟩
  · have hg : HasDerivAt (fun x => t + (cj - x) / 3) (-1 / 3) ci := by
      convert (((hasDerivAt_id' ci).const_sub cj).div_const 3).const_add t using 1
    unfold hotReduced
    convert (hg.pow 2).div_const (2 * t) using 1
    field_simp
    ring
  · convert ((((hasDerivAt_id' cj).sub_const ci).div_const 3).const_add t).neg.div_const
      (3 * t) using 1
    field_simp
    ring

/-- **Claim** (Tirole, §5.3.4, p. 218): investments are strategic substitutes. If investment
`Iᵢ` determines the unit cost `cᵢ(Iᵢ)` with `cᵢ' < 0`, the reduced form `Πⁱ(cᵢ(Iᵢ), cⱼ(Iⱼ))` has
`∂Πⁱ/∂Iᵢ = (∂Πⁱ/∂cᵢ)cᵢ'(Iᵢ)` and `∂²Πⁱ/∂Iᵢ∂Iⱼ = −cᵢ'(Iᵢ)cⱼ'(Iⱼ)/(9t) < 0`. -/
theorem claim_5_3_p_invest {t : ℝ} (ht : 0 < t) {cI cJ : ℝ → ℝ} {I J dI dJ : ℝ}
    (hI : HasDerivAt cI dI I) (hJ : HasDerivAt cJ dJ J) (hdI : dI < 0) (hdJ : dJ < 0) :
    HasDerivAt (fun x => hotReduced t (cI x) (cJ J)) (-(t + (cJ J - cI I) / 3) / (3 * t) * dI) I ∧
      HasDerivAt (fun y => -(t + (cJ y - cI I) / 3) / (3 * t) * dI) (-1 / (9 * t) * dJ * dI) J ∧
      -1 / (9 * t) * dJ * dI < 0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact ((claim_5_3_p ht (cI I) (cJ J)).1).comp I hI
  · convert ((((hJ.sub_const (cI I)).div_const 3).const_add t).neg.div_const (3 * t)).mul_const
      dI using 1
    field_simp
    ring
  · have h9 : -1 / (9 * t) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
    exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h9 hdJ) hdI

end TIO.ShortRunPriceCompetition
