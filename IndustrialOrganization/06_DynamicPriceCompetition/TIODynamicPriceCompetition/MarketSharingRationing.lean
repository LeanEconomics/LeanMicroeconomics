/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIODynamicPriceCompetition.MarketSharing

/-!
# Market sharing: rationed consumers and the lump-sum transfer (Tirole, Exercise 6.1, p. 242)

Two verbal sentences of Exercise 6.1 (p. 242) made precise.

**Rationing.** "The interpretation of these market shares is that firm `i` produces exactly
`qᵢ = sᵢD(p)`; if `sᵢ < 1/2`, the consumers who go to firm `i` and are rationed buy from firm
`j`." At the common price `p` the consumers split equally between the firms (`D(p)/2` go to
each). Firm `i` serves `sᵢD(p)`, and `msRationedAt` is the number it turns away. If
`sᵢ ≤ 1/2`, the rationed consumers `(1/2 − sᵢ)D(p)` plus firm `j`'s own visitors fill `j`'s
quota exactly, `j` rations nobody, and all demand is served (`ms_rationing_consistent`). If
`sᵢ < 1/2` and `D(p) > 0`, the redirection is needed: `j`'s quota exceeds its own visitors, and
without it demand would go unserved (`ms_rationing_needed`). The residual demand facing `j` at
the common price, under either rationing rule of Chapter 5 (efficient `effResid` or
proportional `propResid`), is exactly `j`'s quota `sⱼD(p)` (`ms_rationing_residual`).

**Transfer.** With side payments firm 1 produces everything at `pᵐ(c₁)`
(`exercise_6_1_contract`), and a lump-sum transfer `t` from firm 1 to firm 2 gives profits
`(Πᵐ(c₁) − t, t)`. Every division of the pie is achieved this way, and the transfer
`t = Π²(x)` makes both firms at least as well off as under any market-sharing allocation `x`
(`exercise_6_1_transfer`).
-/

namespace TIO.DynamicPriceCompetition

open MWG.MarketPower TIO.ShortRunPriceCompetition

/-- The consumers turned away by a firm with market share `s` at the common price `p`, when the
consumers split equally between the two firms: `max(D(p)/2 − sD(p), 0)`. -/
noncomputable def msRationedAt (D : ℝ → ℝ) (p s : ℝ) : ℝ := max (D p / 2 - s * D p) 0

/-- **Exercise 6.1, "if `sᵢ < 1/2`, the consumers who go to firm `i` and are rationed buy from
firm `j`"** (Tirole, p. 242), consistency. With `sᵢ + sⱼ = 1`, `sᵢ ≤ 1/2` and
`D(p) ≥ 0`:
* firm `i` serves only part of its visitors (`sᵢD(p) ≤ D(p)/2`);
* it rations `(1/2 − sᵢ)D(p)`;
* firm `j`'s own visitors plus those rationed consumers fill `j`'s quota `sⱼD(p)` exactly;
* firm `j` rations nobody;
* all demand is served. -/
theorem ms_rationing_consistent {D : ℝ → ℝ} {p si sj : ℝ} (hD : 0 ≤ D p) (hs : si + sj = 1)
    (hsi : si ≤ 1 / 2) :
    si * D p ≤ D p / 2 ∧ msRationedAt D p si = (1 / 2 - si) * D p ∧
      D p / 2 + msRationedAt D p si = sj * D p ∧ msRationedAt D p sj = 0 ∧
      si * D p + sj * D p = D p := by
  have h1 : si * D p ≤ D p / 2 := by nlinarith
  have h2 : msRationedAt D p si = (1 / 2 - si) * D p := by
    unfold msRationedAt
    rw [max_eq_left (by linarith)]; ring
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · rw [h2]; have : sj = 1 - si := by linarith
    rw [this]; ring
  · unfold msRationedAt
    rw [max_eq_right]
    have : sj = 1 - si := by linarith
    rw [this]; nlinarith
  · rw [← add_mul, hs, one_mul]

/-- **Exercise 6.1, rationing: what goes wrong without redirection** (Tirole, p. 242). If
`sᵢ < 1/2` and `D(p) > 0`, firm `j`'s quota `sⱼD(p)` exceeds the `D(p)/2` consumers who come to
it. If the consumers rationed at `i` did not buy from `j`, then `j` could not sell its quota,
and total sales `sᵢD(p) + D(p)/2` would fall short of demand `D(p)`. -/
theorem ms_rationing_needed {D : ℝ → ℝ} {p si sj : ℝ} (hD : 0 < D p) (hs : si + sj = 1)
    (hsi : si < 1 / 2) : D p / 2 < sj * D p ∧ si * D p + D p / 2 < D p := by
  have : sj = 1 - si := by linarith
  subst this
  constructor <;> nlinarith

/-- **Exercise 6.1, rationing and the rationing rules of Chapter 5** (Tirole, p. 242). At the
common price `p`, once firm `i` has sold its quota `sᵢD(p)`, the residual demand facing `j` is
`sⱼD(p)`, under efficient rationing (`effResid`, for `D(p) ≥ 0`, `0 ≤ sⱼ`) and under
proportional rationing (`propResid`, for `D(p) ≠ 0`). So the quota allocation is the same for
both rules: the rationed consumers are exactly `j`'s quota beyond its own visitors. -/
theorem ms_rationing_residual {D : ℝ → ℝ} {p si sj : ℝ} (hs : si + sj = 1) :
    (0 ≤ D p → 0 ≤ sj → effResid D (si * D p) p = sj * D p) ∧
      (D p ≠ 0 → propResid D p (si * D p) p = sj * D p) := by
  have e : sj = 1 - si := by linarith
  subst e
  constructor
  · intro hD hsj
    unfold effResid
    rw [max_eq_left (by nlinarith)]; ring
  · intro hD
    unfold propResid
    field_simp

/-- **Exercise 6.1, "the pie could then be divided between the two firms through an arbitrary
lump-sum transfer"** (Tirole, p. 242). Let firm 1 produce everything at `pᵐ(c₁)` and pay
firm 2 a lump sum `t`.
* Every division `(π₁, π₂)` of the maximal industry profit `Πᵐ(c₁)` is attained, with
  `t = π₂`.
* For every feasible market-sharing allocation `x` (any target), the transfer `t = Π²(x)`
  gives firm 2 exactly its profit under `x` and firm 1 at least its profit under `x`
  (`exercise_6_1_contract`). So side payments weakly Pareto-dominate every market-sharing
  allocation. -/
theorem exercise_6_1_transfer {D D' : ℝ → ℝ} {c₁ c₂ pm₁ pm₂ : ℝ}
    (S : MsSetting D D' c₁ c₂ pm₁ pm₂) :
    (∀ π₁ π₂, π₁ + π₂ = saIndustryProfit D c₁ pm₁ →
      msProfit D c₁ pm₁ 1 - π₂ = π₁ ∧ msProfit D c₂ pm₁ 0 + π₂ = π₂) ∧
    (∀ t x, IsMsFeasible D c₂ t x →
      msProfit D c₁ x.p x.s₁ ≤ msProfit D c₁ pm₁ 1 - msProfit D c₂ x.p x.s₂ ∧
        msProfit D c₂ pm₁ 0 + msProfit D c₂ x.p x.s₂ = msProfit D c₂ x.p x.s₂) := by
  refine ⟨fun π₁ π₂ h => ?_, fun t x hx => ?_⟩
  · rw [msProfit_eq, msProfit_eq]
    constructor <;> linarith
  · obtain ⟨h1, h2⟩ := exercise_6_1_contract S hx
    refine ⟨?_, by rw [msProfit_eq]; ring⟩
    have h3 : msProfit D c₂ pm₁ 0 = 0 := by rw [msProfit_eq]; ring
    linarith

end TIO.DynamicPriceCompetition
