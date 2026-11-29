/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOPriceDiscrimination.TwoTypeModel

/-!
# Two-part tariffs with two types of consumers

Tirole, §3.3.1.1-§3.3.1.4, pp. 145-146, with Exercises 3.3 and 3.4 and their Answers and Hints
(pp. 163-164). The model is `TIOPriceDiscrimination.TwoTypeModel`; prices and profits:

* `linearProfit`: `(p − c)D(p)`; `twoPartProfit`: `S₁(p) + (p − c)D(p)` (the fee `A = S₁(p)`);
  `perfectDiscProfit`: `lam S₁(c) + (1 − lam)S₂(c)`.
* Example: `quadLinearProfit` (truncated demands), `linearPrice` `p₂ = (c + θ)/2`,
  `linearMonopolyProfit` `Π₂`, `highOnlyProfit` `Π₂'`, `twoPartPrice` `p₃ = c/(2 − θ/θ₁)`,
  `serveBothThreshold` `lam*`.

Proved:
* §3.3.1.1: `claim_3_3_1_1_a` to `claim_3_3_1_1_f`, `footnote_3_18` (premiums `Sᵢ(c)`, `Π₁`,
  welfare optimality, the high type mimics the low type and not conversely).
* §3.3.1.2: `claim_3_3_1_2_a` to `claim_3_3_1_2_c`; `exercise_3_3_i` to `exercise_3_3_iv`
  (the optimal linear price serves both classes iff `lam > lam*`, an explicit threshold).
* §3.3.1.3: `claim_3_3_1_3_a` to `claim_3_3_1_3_d` (`p₃` maximises `S₁(p) + (p − c)D(p)`).
* §3.3.1.4: `claim_3_3_1_4_a` to `claim_3_3_1_4_g`, `footnote_3_19` (`Π₁ ≥ Π₃ ≥ Π₂`,
  `c < p₃ < p₂`, the envelope `δA = −D₁δp`, the first-order arguments at `pᵐ` and at `c`,
  welfare higher under the two-part tariff); example cases `tpt_quadSurplus_deriv`,
  `tpt_example_deriv_at_monopoly`, `tpt_example_deriv_at_cost`.
* Exercise 3.4 in the general two-type model (`exercise_3_4`) and in the example
  (`exercise_3_4_example`, `exercise_3_4_example_high`); the Answers' "type `θ₁` sticks to `T`"
  needs `p̃` close to `p` (`exercise_3_4_answer_counterexample`).

Departures (docs/corrections.md): the Answers' "`Π₂ − Π₂'` grows with `lam`" and "`< 0` at
`lam = 0`" are false (`exercise_3_3_lambda_zero`, `exercise_3_3_not_monotone`); `c > 0` is
needed for `c < p₃`; the comparisons assume the linear monopoly price serves both classes.
-/

namespace TIO.PriceDiscrimination

/-! ### Profits -/

/-- Linear-pricing profit `(p − c)D(p)` (Tirole, p. 145). -/
def linearProfit (lam : ℝ) (D₁ D₂ : ℝ → ℝ) (c p : ℝ) : ℝ := (p - c) * twoTypeDemand lam D₁ D₂ p

/-- Two-part-tariff profit with the fee `A = S₁(p)`: `S₁(p) + (p − c)D(p)` (Tirole, p. 145). -/
def twoPartProfit (V : ℝ → ℝ) (θ₁ lam : ℝ) (D₁ D₂ : ℝ → ℝ) (c p : ℝ) : ℝ :=
  typeSurplus V θ₁ D₁ p + (p - c) * twoTypeDemand lam D₁ D₂ p

/-- Perfect-discrimination profit `lam S₁(c) + (1 − lam) S₂(c)` (Tirole, p. 145). -/
def perfectDiscProfit (V : ℝ → ℝ) (θ₁ θ₂ lam : ℝ) (D₁ D₂ : ℝ → ℝ) (c : ℝ) : ℝ :=
  lam * typeSurplus V θ₁ D₁ c + (1 - lam) * typeSurplus V θ₂ D₂ c

/-- The example's linear-pricing profit with the demands truncated at zero. -/
noncomputable def quadLinearProfit (lam θ₁ θ₂ c p : ℝ) : ℝ :=
  linearProfit lam (quadDemandCut θ₁) (quadDemandCut θ₂) c p

/-- The monopoly price `p₂ = (c + θ)/2` (Tirole, p. 145). -/
noncomputable def linearPrice (lam θ₁ θ₂ c : ℝ) : ℝ := (c + harmonicMean lam θ₁ θ₂) / 2

/-- The monopoly profit `Π₂ = (θ − c)²/4θ` (Tirole, p. 145). -/
noncomputable def linearMonopolyProfit (lam θ₁ θ₂ c : ℝ) : ℝ :=
  (harmonicMean lam θ₁ θ₂ - c) ^ 2 / (4 * harmonicMean lam θ₁ θ₂)

/-- The profit `Π₂' = (1 − lam)(θ₂ − c)²/4θ₂` from serving only type `θ₂` (Tirole, p. 163). -/
noncomputable def highOnlyProfit (lam θ₂ c : ℝ) : ℝ := (1 - lam) * (θ₂ - c) ^ 2 / (4 * θ₂)

/-- The two-part tariff's marginal price `p₃ = c/(2 − θ/θ₁)` (Tirole, p. 145). -/
noncomputable def twoPartPrice (lam θ₁ θ₂ c : ℝ) : ℝ := c / (2 - harmonicMean lam θ₁ θ₂ / θ₁)

/-- The threshold `lam*` above which linear pricing serves both classes (Exercise 3.3). -/
noncomputable def serveBothThreshold (θ₁ θ₂ c : ℝ) : ℝ :=
  θ₁ * ((θ₂ - θ₁) ^ 2 - (θ₁ - c) ^ 2) / ((θ₂ - θ₁) * (θ₁ * (θ₂ - θ₁) + (θ₁ - c) ^ 2))

/-! ### §3.3.1.1 Perfect discrimination -/

/-- **Claim** (Tirole, §3.3.1.1, p. 145). Under perfect discrimination type `θ` faces the
two-part tariff with marginal price `c` and fee `A = S(c) = (θ − c)²/2θ`: he buys `D(c)` and is
left with zero net utility. -/
theorem claim_3_3_1_1_a {θ c : ℝ} (hθ : 0 < θ) (hc : c < θ) :
    IsBestResponse (fun y => θ * quadV y) (twoPartTariff (quadSurplus θ c) c) (quadDemand θ c) ∧
      θ * quadV (quadDemand θ c) - twoPartTariff (quadSurplus θ c) c (quadDemand θ c) = 0 ∧
      quadSurplus θ c = (θ - c) ^ 2 / (2 * θ) := by
  have hd := claim_3_3_1_d hθ hc.le
  have hq : 0 < quadDemand θ c := by
    unfold quadDemand; rw [sub_pos, div_lt_one hθ]; exact hc
  have hS : typeNetSurplus quadV θ c (quadDemand θ c) = quadSurplus θ c := claim_3_3_1_e hθ c
  refine ⟨(claim_3_3_1_c quadV_zero hq hd.1).1 hS.ge, ?_, rfl⟩
  simp only [twoPartTariff, hq, ↓reduceIte]
  rw [← hS, typeNetSurplus]; ring

/-- **Claim** (Tirole, §3.3.1.1, p. 145). "The fixed premium is naturally higher for the
high-demand consumer": `S₁(c) < S₂(c)` (for `0 ≤ c < θ₁ < θ₂`). -/
theorem claim_3_3_1_1_b {θ₁ θ₂ c : ℝ} (hc : 0 ≤ c) (hc1 : c < θ₁) (h12 : θ₁ < θ₂) :
    quadSurplus θ₁ c < quadSurplus θ₂ c := by
  have h1 : 0 < θ₁ := lt_of_le_of_lt hc hc1
  have h2 : 0 < θ₂ := h1.trans h12
  unfold quadSurplus
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : 0 < θ₁ * θ₂ - c ^ 2 := by nlinarith
  nlinarith [mul_pos (sub_pos.2 h12) this]

/-- **Claim** (Tirole, §3.3.1.1, p. 145). The perfect-discrimination profit: the monopolist
earns the fee on each type, `Π₁ = lam(θ₁ − c)²/2θ₁ + (1 − lam)(θ₂ − c)²/2θ₂`. -/
theorem claim_3_3_1_1_c {lam θ₁ θ₂ c : ℝ} (h1 : 0 < θ₁) (h2 : 0 < θ₂) (hc1 : c < θ₁)
    (hc2 : c < θ₂) :
    lam * (twoPartTariff (quadSurplus θ₁ c) c (quadDemand θ₁ c) - c * quadDemand θ₁ c) +
        (1 - lam) * (twoPartTariff (quadSurplus θ₂ c) c (quadDemand θ₂ c) -
          c * quadDemand θ₂ c) =
      perfectDiscProfit quadV θ₁ θ₂ lam (quadDemand θ₁) (quadDemand θ₂) c ∧
      perfectDiscProfit quadV θ₁ θ₂ lam (quadDemand θ₁) (quadDemand θ₂) c =
        lam * (θ₁ - c) ^ 2 / (2 * θ₁) + (1 - lam) * (θ₂ - c) ^ 2 / (2 * θ₂) := by
  have hq : ∀ θ, 0 < θ → c < θ → 0 < quadDemand θ c := by
    intro θ hθ hc; unfold quadDemand; rw [sub_pos, div_lt_one hθ]; exact hc
  unfold perfectDiscProfit
  rw [claim_3_3_1_e h1, claim_3_3_1_e h2]
  simp only [twoPartTariff, hq θ₁ h1 hc1, hq θ₂ h2 hc2, ↓reduceIte]
  constructor
  · ring
  · unfold quadSurplus; ring

/-- **Claim** (Tirole, §3.3.1.1, p. 145; cf. §3.1). Perfect discrimination is welfare optimal:
the allocation `(D₁(c), D₂(c))` maximises aggregate welfare over all quantities, and that
maximal welfare is the perfect-discrimination profit (general two-type model). -/
theorem claim_3_3_1_1_d {V : ℝ → ℝ} {θ₁ θ₂ lam c : ℝ} {D₁ D₂ : ℝ → ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hD₁ : IsTypeDemand V θ₁ c (D₁ c)) (hD₂ : IsTypeDemand V θ₂ c (D₂ c)) :
    (∀ y₁ y₂, 0 ≤ y₁ → 0 ≤ y₂ →
      twoTypeWelfare V θ₁ θ₂ lam c y₁ y₂ ≤ twoTypeWelfare V θ₁ θ₂ lam c (D₁ c) (D₂ c)) ∧
      twoTypeWelfare V θ₁ θ₂ lam c (D₁ c) (D₂ c) = perfectDiscProfit V θ₁ θ₂ lam D₁ D₂ c := by
  refine ⟨fun y₁ y₂ hy₁ hy₂ => ?_, rfl⟩
  have a := mul_le_mul_of_nonneg_left (hD₁.2 y₁ hy₁) hl0
  have b := mul_le_mul_of_nonneg_left (hD₂.2 y₂ hy₂) (sub_nonneg.2 hl1)
  unfold twoTypeWelfare
  unfold typeNetSurplus at a b
  linarith

/-- **Footnote 18** (Tirole, p. 145). A type-`θ₂` consumer who takes the type-`θ₁` bundle
(`q₁ > 0` units for `A₁ + cq₁`, `A₁ = θ₁V(q₁) − cq₁`) gets `(θ₂ − θ₁)V(q₁)`, which is
positive when `θ₂ > θ₁` and `V(q₁) > 0` (general model). -/
theorem footnote_3_18 {V : ℝ → ℝ} {θ₁ θ₂ c q₁ : ℝ} (hq : 0 < q₁) :
    θ₂ * V q₁ - twoPartTariff (typeNetSurplus V θ₁ c q₁) c q₁ = (θ₂ - θ₁) * V q₁ ∧
      (θ₁ < θ₂ → 0 < V q₁ → 0 < (θ₂ - θ₁) * V q₁) := by
  refine ⟨?_, fun h hV => mul_pos (sub_pos.2 h) hV⟩
  simp only [twoPartTariff, hq, ↓reduceIte, typeNetSurplus]; ring

/-- **Claim** (Tirole, §3.3.1.1, p. 145). If types were not observed, the perfect-discrimination
allocation could not be implemented: the high-demand consumer, whose surplus is fully
extracted, strictly prefers the low-demand bundle (`0 ≤ c < θ₁ < θ₂`). -/
theorem claim_3_3_1_1_e {θ₁ θ₂ c : ℝ} (hc : 0 ≤ c) (hc1 : c < θ₁) (h12 : θ₁ < θ₂) :
    θ₂ * quadV (quadDemand θ₂ c) - twoPartTariff (quadSurplus θ₂ c) c (quadDemand θ₂ c) <
      θ₂ * quadV (quadDemand θ₁ c) - twoPartTariff (quadSurplus θ₁ c) c (quadDemand θ₁ c) := by
  have h1 : 0 < θ₁ := lt_of_le_of_lt hc hc1
  have h2 : 0 < θ₂ := h1.trans h12
  have hq : 0 < quadDemand θ₁ c := by
    unfold quadDemand; rw [sub_pos, div_lt_one h1]; exact hc1
  have hq1 : quadDemand θ₁ c ≤ 1 := by
    unfold quadDemand; have : 0 ≤ c / θ₁ := div_nonneg hc h1.le; linarith
  rw [(claim_3_3_1_1_a h2 (hc1.trans h12)).2.1, ← claim_3_3_1_e h1 c]
  unfold typeSurplus
  rw [(footnote_3_18 hq).1]
  exact (footnote_3_18 (c := c) hq).2 h12 (quadV_pos hq (by linarith))

/-- **Claim** (Tirole, §3.3.1.1, p. 145). "The low-demand consumers would not": taking the
high-demand bundle gives a type-`θ₁` consumer `−(θ₂ − θ₁)V(D₂(c)) < 0`. -/
theorem claim_3_3_1_1_f {θ₁ θ₂ c : ℝ} (hc : 0 ≤ c) (hc1 : c < θ₁) (h12 : θ₁ < θ₂) :
    θ₁ * quadV (quadDemand θ₂ c) - twoPartTariff (quadSurplus θ₂ c) c (quadDemand θ₂ c) =
        -((θ₂ - θ₁) * quadV (quadDemand θ₂ c)) ∧
      θ₁ * quadV (quadDemand θ₂ c) - twoPartTariff (quadSurplus θ₂ c) c (quadDemand θ₂ c) <
        0 := by
  have h1 : 0 < θ₁ := lt_of_le_of_lt hc hc1
  have h2 : 0 < θ₂ := h1.trans h12
  have hq : 0 < quadDemand θ₂ c := by
    unfold quadDemand; rw [sub_pos, div_lt_one h2]; linarith
  have hq1 : quadDemand θ₂ c ≤ 1 := by
    unfold quadDemand; have : 0 ≤ c / θ₂ := div_nonneg hc h2.le; linarith
  have e : θ₁ * quadV (quadDemand θ₂ c) - twoPartTariff (quadSurplus θ₂ c) c (quadDemand θ₂ c) =
      -((θ₂ - θ₁) * quadV (quadDemand θ₂ c)) := by
    rw [← claim_3_3_1_e h2 c]
    simp only [twoPartTariff, hq, ↓reduceIte, typeSurplus, typeNetSurplus]; ring
  refine ⟨e, ?_⟩
  rw [e]
  have := mul_pos (sub_pos.2 h12) (quadV_pos hq (by linarith))
  linarith

/-! ### §3.3.1.2 Monopoly price -/

/-- The linear profit with demand `1 − p/θ` in completed-square form. -/
theorem tpt_linear_eq {θ : ℝ} (hθ : 0 < θ) (c p : ℝ) :
    (p - c) * quadDemand θ p = (θ - c) ^ 2 / (4 * θ) - (p - (c + θ) / 2) ^ 2 / θ := by
  unfold quadDemand; field_simp; ring

/-- **Claim** (Tirole, §3.3.1.2, p. 145). With aggregate demand `D(p) = 1 − p/θ`
(`claim_3_3_1_g`), the monopoly price `p₂ = (c + θ)/2` maximises `(p − c)D(p)` over all `p`,
and the monopoly profit is `Π₂ = (θ − c)²/4θ`. -/
theorem claim_3_3_1_2_a {lam θ₁ θ₂ c : ℝ} (hθ : 0 < harmonicMean lam θ₁ θ₂) :
    (∀ p, linearProfit lam (quadDemand θ₁) (quadDemand θ₂) c p ≤
      linearProfit lam (quadDemand θ₁) (quadDemand θ₂) c (linearPrice lam θ₁ θ₂ c)) ∧
      linearProfit lam (quadDemand θ₁) (quadDemand θ₂) c (linearPrice lam θ₁ θ₂ c) =
        linearMonopolyProfit lam θ₁ θ₂ c := by
  have e : ∀ p, linearProfit lam (quadDemand θ₁) (quadDemand θ₂) c p =
      linearMonopolyProfit lam θ₁ θ₂ c - (p - linearPrice lam θ₁ θ₂ c) ^ 2 /
        harmonicMean lam θ₁ θ₂ := by
    intro p; unfold linearProfit; rw [claim_3_3_1_g, tpt_linear_eq hθ]; rfl
  refine ⟨fun p => ?_, ?_⟩
  · rw [e, e]
    have : 0 ≤ (p - linearPrice lam θ₁ θ₂ c) ^ 2 / harmonicMean lam θ₁ θ₂ := by positivity
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_zero]
    linarith
  · rw [e]; simp

/-- **Claim** (Tirole, §3.3.1.2, p. 145; Answers p. 163). Serving only type `θ₂` at the price
`(c + θ₂)/2` is optimal among such strategies and yields `Π₂' = (1 − lam)(θ₂ − c)²/4θ₂`. -/
theorem claim_3_3_1_2_b {lam θ₂ c : ℝ} (hl1 : lam ≤ 1) (h2 : 0 < θ₂) :
    (∀ p, (1 - lam) * ((p - c) * quadDemand θ₂ p) ≤ highOnlyProfit lam θ₂ c) ∧
      (1 - lam) * (((c + θ₂) / 2 - c) * quadDemand θ₂ ((c + θ₂) / 2)) =
        highOnlyProfit lam θ₂ c := by
  refine ⟨fun p => ?_, ?_⟩
  · rw [tpt_linear_eq h2]
    have : 0 ≤ (p - (c + θ₂) / 2) ^ 2 / θ₂ := by positivity
    have h := mul_le_mul_of_nonneg_left (show (θ₂ - c) ^ 2 / (4 * θ₂) -
      (p - (c + θ₂) / 2) ^ 2 / θ₂ ≤ (θ₂ - c) ^ 2 / (4 * θ₂) by linarith) (sub_nonneg.2 hl1)
    unfold highOnlyProfit
    calc _ ≤ (1 - lam) * ((θ₂ - c) ^ 2 / (4 * θ₂)) := h
      _ = _ := by ring
  · rw [tpt_linear_eq h2]; unfold highOnlyProfit; simp; ring

/-- The true linear profit when both types buy (`p ≤ θ₁ < θ₂`). -/
theorem tpt_lp_low {lam θ₁ θ₂ c p : ℝ} (h1 : 0 < θ₁) (h12 : θ₁ < θ₂) (hp : p ≤ θ₁) :
    quadLinearProfit lam θ₁ θ₂ c p = (p - c) * quadDemand (harmonicMean lam θ₁ θ₂) p := by
  have h2 : 0 < θ₂ := h1.trans h12
  have e1 : quadDemandCut θ₁ p = quadDemand θ₁ p := max_eq_right (claim_3_3_1_d h1 hp).1.1
  have e2 : quadDemandCut θ₂ p = quadDemand θ₂ p :=
    max_eq_right (claim_3_3_1_d h2 (hp.trans h12.le)).1.1
  unfold quadLinearProfit linearProfit
  rw [← claim_3_3_1_g]
  unfold twoTypeDemand
  rw [e1, e2]

/-- The true linear profit when only type `θ₂` buys (`θ₁ ≤ p ≤ θ₂`). -/
theorem tpt_lp_mid {lam θ₁ θ₂ c p : ℝ} (h1 : 0 < θ₁) (h12 : θ₁ < θ₂) (hp1 : θ₁ ≤ p)
    (hp2 : p ≤ θ₂) :
    quadLinearProfit lam θ₁ θ₂ c p = (1 - lam) * ((p - c) * quadDemand θ₂ p) := by
  have h2 : 0 < θ₂ := h1.trans h12
  have e1 : quadDemandCut θ₁ p = 0 := by
    unfold quadDemandCut; apply max_eq_left
    rw [sub_nonpos, le_div_iff₀ h1]; linarith
  have e2 : quadDemandCut θ₂ p = quadDemand θ₂ p := max_eq_right (claim_3_3_1_d h2 hp2).1.1
  unfold quadLinearProfit linearProfit twoTypeDemand
  rw [e1, e2]; ring

/-- The true linear profit is zero when nobody buys (`p ≥ θ₂`). -/
theorem tpt_lp_high {lam θ₁ θ₂ c p : ℝ} (h1 : 0 < θ₁) (h12 : θ₁ < θ₂) (hp : θ₂ ≤ p) :
    quadLinearProfit lam θ₁ θ₂ c p = 0 := by
  have h2 : 0 < θ₂ := h1.trans h12
  have e : ∀ θ, 0 < θ → θ ≤ p → quadDemandCut θ p = 0 := by
    intro θ hθ hθp
    unfold quadDemandCut; apply max_eq_left
    rw [sub_nonpos, le_div_iff₀ hθ]; linarith
  unfold quadLinearProfit linearProfit twoTypeDemand
  rw [e θ₁ h1 (h12.le.trans hp), e θ₂ h2 hp]; ring

/-- Above `θ₁` (and `c`), the both-served formula is below the high-only profit function. -/
theorem tpt_low_le_mid {lam θ₁ θ₂ c p : ℝ} (hl0 : 0 ≤ lam) (h1 : 0 < θ₁) (hp1 : θ₁ ≤ p)
    (hcp : c ≤ p) :
    (p - c) * quadDemand (harmonicMean lam θ₁ θ₂) p ≤ (1 - lam) * ((p - c) * quadDemand θ₂ p) := by
  rw [← claim_3_3_1_g]
  unfold twoTypeDemand
  have : quadDemand θ₁ p ≤ 0 := by
    unfold quadDemand; rw [sub_nonpos, le_div_iff₀ h1]; linarith
  have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.2 hcp) hl0) this
  nlinarith

/-- The true linear profit never exceeds `max(Π₂, Π₂')`. -/
theorem tpt_lp_le_max {lam θ₁ θ₂ c : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (h1 : 0 < θ₁)
    (h12 : θ₁ < θ₂) (p : ℝ) :
    quadLinearProfit lam θ₁ θ₂ c p ≤
      max (linearMonopolyProfit lam θ₁ θ₂ c) (highOnlyProfit lam θ₂ c) := by
  have h2 : 0 < θ₂ := h1.trans h12
  have hθ := harmonicMean_pos hl0 hl1 h1 h2
  rcases le_or_gt p θ₁ with hp | hp
  · rw [tpt_lp_low h1 h12 hp]
    have := (claim_3_3_1_2_a (lam := lam) (θ₁ := θ₁) (θ₂ := θ₂) (c := c) hθ).1 p
    rw [(claim_3_3_1_2_a hθ).2] at this
    unfold linearProfit at this
    rw [claim_3_3_1_g] at this
    exact this.trans (le_max_left _ _)
  rcases le_or_gt p θ₂ with hp2 | hp2
  · rw [tpt_lp_mid h1 h12 hp.le hp2]
    exact ((claim_3_3_1_2_b hl1 h2).1 p).trans (le_max_right _ _)
  · rw [tpt_lp_high h1 h12 hp2.le]
    have : 0 ≤ highOnlyProfit lam θ₂ c := by
      unfold highOnlyProfit; have := sub_nonneg.2 hl1; positivity
    exact this.trans (le_max_right _ _)

/-- The profit gap `Π₂ − Π₂'` in factored form. -/
theorem tpt_gap_eq {lam θ₁ θ₂ c : ℝ} (hl0 : 0 ≤ lam) (h1 : 0 < θ₁)
    (h12 : θ₁ < θ₂) (hc1 : c < θ₁) :
    linearMonopolyProfit lam θ₁ θ₂ c - highOnlyProfit lam θ₂ c =
      lam * (θ₂ - θ₁) * ((θ₁ - c) ^ 2 + θ₁ * (θ₂ - θ₁)) *
        (lam - serveBothThreshold θ₁ θ₂ c) / (4 * θ₁ * (θ₁ + lam * (θ₂ - θ₁))) := by
  have h2 : 0 < θ₂ := h1.trans h12
  have hd : 0 < lam * θ₂ + (1 - lam) * θ₁ := by nlinarith
  have hd' : 0 < θ₁ + lam * (θ₂ - θ₁) := by nlinarith
  have hΔ : 0 < θ₂ - θ₁ := sub_pos.2 h12
  have hk : 0 < θ₁ * (θ₂ - θ₁) + (θ₁ - c) ^ 2 := by positivity
  unfold linearMonopolyProfit highOnlyProfit serveBothThreshold
  rw [harmonicMean_eq h1.ne' h2.ne',
    show lam * θ₂ + (1 - lam) * θ₁ = θ₁ + lam * (θ₂ - θ₁) by ring]
  field_simp [hd'.ne']
  ring

/-- **Exercise 3.3** (i) (Tirole, p. 145; Answers p. 163). The gap between serving both classes
and serving only type `θ₂` is `Π₂ − Π₂' = lam[(θ₁ − c)² − (θ₂ − θ₁)(θ − θ₁)]/4θ₁`, which has
the sign of `lam − lam*` for `lam > 0`. -/
theorem exercise_3_3_i {lam θ₁ θ₂ c : ℝ} (hl0 : 0 < lam) (h1 : 0 < θ₁)
    (h12 : θ₁ < θ₂) (hc1 : c < θ₁) :
    linearMonopolyProfit lam θ₁ θ₂ c - highOnlyProfit lam θ₂ c =
        lam * ((θ₁ - c) ^ 2 - (θ₂ - θ₁) * (harmonicMean lam θ₁ θ₂ - θ₁)) / (4 * θ₁) ∧
      (highOnlyProfit lam θ₂ c < linearMonopolyProfit lam θ₁ θ₂ c ↔
        serveBothThreshold θ₁ θ₂ c < lam) ∧
      (linearMonopolyProfit lam θ₁ θ₂ c < highOnlyProfit lam θ₂ c ↔
        lam < serveBothThreshold θ₁ θ₂ c) := by
  have h2 : 0 < θ₂ := h1.trans h12
  have hd' : 0 < θ₁ + lam * (θ₂ - θ₁) := by nlinarith
  have hΔ : 0 < θ₂ - θ₁ := sub_pos.2 h12
  have hk : 0 < (θ₁ - c) ^ 2 + θ₁ * (θ₂ - θ₁) := by positivity
  have hpos : 0 < lam * (θ₂ - θ₁) * ((θ₁ - c) ^ 2 + θ₁ * (θ₂ - θ₁)) /
      (4 * θ₁ * (θ₁ + lam * (θ₂ - θ₁))) := by positivity
  have hg := tpt_gap_eq hl0.le h1 h12 hc1
  have hg' : linearMonopolyProfit lam θ₁ θ₂ c - highOnlyProfit lam θ₂ c =
      lam * (θ₂ - θ₁) * ((θ₁ - c) ^ 2 + θ₁ * (θ₂ - θ₁)) /
        (4 * θ₁ * (θ₁ + lam * (θ₂ - θ₁))) * (lam - serveBothThreshold θ₁ θ₂ c) := by
    rw [hg]; ring
  refine ⟨?_, ?_, ?_⟩
  · have hd : 0 < lam * θ₂ + (1 - lam) * θ₁ := by nlinarith
    unfold linearMonopolyProfit highOnlyProfit
    rw [harmonicMean_eq h1.ne' h2.ne',
      show lam * θ₂ + (1 - lam) * θ₁ = θ₁ + lam * (θ₂ - θ₁) by ring]
    field_simp [hd'.ne']
    ring
  · rw [← sub_pos, hg']
    constructor
    · intro h; by_contra hn; rw [not_lt] at hn
      have := mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.2 hn); linarith
    · intro h; exact mul_pos hpos (sub_pos.2 h)
  · rw [← sub_neg, show linearMonopolyProfit lam θ₁ θ₂ c - highOnlyProfit lam θ₂ c =
      lam * (θ₂ - θ₁) * ((θ₁ - c) ^ 2 + θ₁ * (θ₂ - θ₁)) /
        (4 * θ₁ * (θ₁ + lam * (θ₂ - θ₁))) * (lam - serveBothThreshold θ₁ θ₂ c) from hg']
    constructor
    · intro h; by_contra hn; rw [not_lt] at hn
      have := mul_nonneg hpos.le (sub_nonneg.2 hn); linarith
    · intro h; exact mul_neg_of_pos_of_neg hpos (sub_neg.2 h)

/-- **Exercise 3.3** (iv) (Tirole, p. 163). The threshold satisfies `lam* < 1` ("large enough"
values of `lam` exist), and `lam* > 0` iff `(c + θ₂)/2 > θ₁` (the Answers' alternative: if
`θ₁ > (c + θ₂)/2`, linear pricing serves both classes for every `lam > 0`). -/
theorem exercise_3_3_iv {θ₁ θ₂ c : ℝ} (h1 : 0 < θ₁) (h12 : θ₁ < θ₂) (hc1 : c < θ₁) :
    serveBothThreshold θ₁ θ₂ c < 1 ∧
      (0 < serveBothThreshold θ₁ θ₂ c ↔ θ₁ < (c + θ₂) / 2) := by
  have hΔ : 0 < θ₂ - θ₁ := sub_pos.2 h12
  have he : 0 < (θ₁ - c) ^ 2 := by have := sub_pos.2 hc1; positivity
  have hden : 0 < (θ₂ - θ₁) * (θ₁ * (θ₂ - θ₁) + (θ₁ - c) ^ 2) := by positivity
  unfold serveBothThreshold
  refine ⟨?_, ?_⟩
  · rw [div_lt_one hden]; nlinarith
  · rw [div_pos_iff_of_pos_right hden]
    constructor
    · intro h
      have hX : 0 < (θ₂ - θ₁) ^ 2 - (θ₁ - c) ^ 2 := pos_of_mul_pos_right h h1.le
      by_contra hn; rw [not_lt] at hn
      have hc' : 0 < θ₁ - c := sub_pos.2 hc1
      nlinarith
    · intro h
      have : θ₁ - c < θ₂ - θ₁ := by linarith
      have : (θ₁ - c) ^ 2 < (θ₂ - θ₁) ^ 2 := by nlinarith [sub_pos.2 hc1]
      have : 0 < (θ₂ - θ₁) ^ 2 - (θ₁ - c) ^ 2 := by linarith
      positivity

/-- **Exercise 3.3** (ii) (Tirole, p. 145; Answers p. 163). For `lam* < lam ≤ 1` linear pricing
serves both classes: `p₂ < θ₁`, `p₂` is an optimal linear price (truncated demands, all real
prices) with profit `Π₂`, and every optimal linear price `p` has `p < θ₁` (type `θ₁` buys). -/
theorem exercise_3_3_ii {lam θ₁ θ₂ c : ℝ} (hl0 : 0 < lam) (hl1 : lam ≤ 1) (h1 : 0 < θ₁)
    (h12 : θ₁ < θ₂) (hc1 : c < θ₁) (hlam : serveBothThreshold θ₁ θ₂ c < lam) :
    linearPrice lam θ₁ θ₂ c < θ₁ ∧
      quadLinearProfit lam θ₁ θ₂ c (linearPrice lam θ₁ θ₂ c) =
        linearMonopolyProfit lam θ₁ θ₂ c ∧
      (∀ p, quadLinearProfit lam θ₁ θ₂ c p ≤
        quadLinearProfit lam θ₁ θ₂ c (linearPrice lam θ₁ θ₂ c)) ∧
      (∀ p, (∀ p', quadLinearProfit lam θ₁ θ₂ c p' ≤ quadLinearProfit lam θ₁ θ₂ c p) →
        p < θ₁ ∧ 0 < quadDemandCut θ₁ p) := by
  have h2 : 0 < θ₂ := h1.trans h12
  have hb := harmonicMean_bounds hl0.le hl1 h1 h12
  have hθ := harmonicMean_pos hl0.le hl1 h1 h2
  have hgap := ((exercise_3_3_i hl0 h1 h12 hc1).2.1).2 hlam
  have hA := claim_3_3_1_2_a (lam := lam) (θ₁ := θ₁) (θ₂ := θ₂) (c := c) hθ
  have hv : (linearPrice lam θ₁ θ₂ c - c) *
      quadDemand (harmonicMean lam θ₁ θ₂) (linearPrice lam θ₁ θ₂ c) =
        linearMonopolyProfit lam θ₁ θ₂ c := by
    have := hA.2; unfold linearProfit at this; rwa [claim_3_3_1_g] at this
  have hp2 : linearPrice lam θ₁ θ₂ c < θ₁ := by
    by_contra hn; rw [not_lt] at hn
    have hcp : c ≤ linearPrice lam θ₁ θ₂ c := by unfold linearPrice; linarith [hb.1.1]
    have := tpt_low_le_mid (θ₂ := θ₂) hl0.le h1 hn hcp
    have := (claim_3_3_1_2_b (c := c) hl1 h2).1 (linearPrice lam θ₁ θ₂ c)
    linarith
  have hval : quadLinearProfit lam θ₁ θ₂ c (linearPrice lam θ₁ θ₂ c) =
      linearMonopolyProfit lam θ₁ θ₂ c := by
    rw [tpt_lp_low h1 h12 hp2.le, hv]
  have hmax : ∀ p, quadLinearProfit lam θ₁ θ₂ c p ≤ linearMonopolyProfit lam θ₁ θ₂ c :=
    fun p => (tpt_lp_le_max hl0.le hl1 h1 h12 p).trans (max_le le_rfl hgap.le)
  refine ⟨hp2, hval, fun p => by rw [hval]; exact hmax p, fun p hp => ?_⟩
  have hge := hp (linearPrice lam θ₁ θ₂ c); rw [hval] at hge
  have hpθ : p < θ₁ := by
    by_contra hn; rw [not_lt] at hn
    have : quadLinearProfit lam θ₁ θ₂ c p ≤ highOnlyProfit lam θ₂ c := by
      rcases le_or_gt p θ₂ with hp2' | hp2'
      · rw [tpt_lp_mid h1 h12 hn hp2']; exact (claim_3_3_1_2_b hl1 h2).1 p
      · rw [tpt_lp_high h1 h12 hp2'.le]; unfold highOnlyProfit
        have := sub_nonneg.2 hl1; positivity
    linarith
  refine ⟨hpθ, ?_⟩
  unfold quadDemandCut
  exact lt_max_of_lt_right (by rw [sub_pos, div_lt_one h1]; exact hpθ)

/-- **Exercise 3.3** (iii) (Tirole, p. 145; Answers p. 163). For `0 < lam < lam*` linear pricing
serves only type `θ₂`: `θ₁ < (c + θ₂)/2`, the price `(c + θ₂)/2` is optimal with profit `Π₂'`,
and at every optimal linear price type `θ₁` does not buy. -/
theorem exercise_3_3_iii {lam θ₁ θ₂ c : ℝ} (hl0 : 0 < lam) (hl1 : lam ≤ 1) (h1 : 0 < θ₁)
    (h12 : θ₁ < θ₂) (hc1 : c < θ₁) (hlam : lam < serveBothThreshold θ₁ θ₂ c) :
    θ₁ < (c + θ₂) / 2 ∧
      quadLinearProfit lam θ₁ θ₂ c ((c + θ₂) / 2) = highOnlyProfit lam θ₂ c ∧
      (∀ p, quadLinearProfit lam θ₁ θ₂ c p ≤ quadLinearProfit lam θ₁ θ₂ c ((c + θ₂) / 2)) ∧
      (∀ p, (∀ p', quadLinearProfit lam θ₁ θ₂ c p' ≤ quadLinearProfit lam θ₁ θ₂ c p) →
        θ₁ ≤ p ∧ quadDemandCut θ₁ p = 0) := by
  have h2 : 0 < θ₂ := h1.trans h12
  have hθ := harmonicMean_pos hl0.le hl1 h1 h2
  have hgap := ((exercise_3_3_i hl0 h1 h12 hc1).2.2).2 hlam
  have hm : θ₁ < (c + θ₂) / 2 := (exercise_3_3_iv h1 h12 hc1).2.1 (hl0.trans hlam)
  have hm2 : (c + θ₂) / 2 ≤ θ₂ := by linarith
  have hval : quadLinearProfit lam θ₁ θ₂ c ((c + θ₂) / 2) = highOnlyProfit lam θ₂ c := by
    rw [tpt_lp_mid h1 h12 hm.le hm2]; exact (claim_3_3_1_2_b hl1 h2).2
  have hmax : ∀ p, quadLinearProfit lam θ₁ θ₂ c p ≤ highOnlyProfit lam θ₂ c := fun p =>
    (tpt_lp_le_max hl0.le hl1 h1 h12 p).trans (max_le hgap.le le_rfl)
  refine ⟨hm, hval, fun p => by rw [hval]; exact hmax p, fun p hp => ?_⟩
  have hge := hp ((c + θ₂) / 2); rw [hval] at hge
  have hpθ : θ₁ ≤ p := by
    by_contra hn; rw [not_le] at hn
    have h := claim_3_3_1_2_a (lam := lam) (θ₁ := θ₁) (θ₂ := θ₂) (c := c) hθ
    have := h.1 p; rw [h.2] at this; unfold linearProfit at this; rw [claim_3_3_1_g] at this
    rw [tpt_lp_low h1 h12 hn.le] at hge
    linarith
  refine ⟨hpθ, ?_⟩
  unfold quadDemandCut; apply max_eq_left; rw [sub_nonpos, le_div_iff₀ h1]; linarith

/-- **Claim** (Tirole, §3.3.1.2, p. 145), the caveat's first assumption. If
`(c + θ₂)/2 ≤ θ₁`, then for every `lam ∈ (0, 1]` the monopoly price `p₂` serves both classes and
is an optimal linear price (truncated demands). -/
theorem claim_3_3_1_2_c {lam θ₁ θ₂ c : ℝ} (hl0 : 0 < lam) (hl1 : lam ≤ 1) (h1 : 0 < θ₁)
    (h12 : θ₁ < θ₂) (hc1 : c < θ₁) (hcav : (c + θ₂) / 2 ≤ θ₁) :
    linearPrice lam θ₁ θ₂ c < θ₁ ∧
      ∀ p, quadLinearProfit lam θ₁ θ₂ c p ≤
        quadLinearProfit lam θ₁ θ₂ c (linearPrice lam θ₁ θ₂ c) := by
  have hlam : serveBothThreshold θ₁ θ₂ c < lam := by
    have : ¬ 0 < serveBothThreshold θ₁ θ₂ c := fun h =>
      absurd ((exercise_3_3_iv h1 h12 hc1).2.1 h) (not_lt.2 hcav)
    linarith [not_lt.1 this]
  have h := exercise_3_3_ii hl0 hl1 h1 h12 hc1 hlam
  exact ⟨h.1, h.2.2.1⟩

/-- **Exercise 3.3**, correction (Tirole, Answers p. 163). At `lam = 0`, `Π₂ − Π₂' = 0`, not
`< 0` as printed: with `θ = θ₂` both formulas give `(θ₂ − c)²/4θ₂`. -/
theorem exercise_3_3_lambda_zero (θ₁ θ₂ c : ℝ) :
    linearMonopolyProfit 0 θ₁ θ₂ c - highOnlyProfit 0 θ₂ c = 0 := by
  have : harmonicMean 0 θ₁ θ₂ = θ₂ := by
    simp only [harmonicMean, zero_div, sub_zero, one_div, zero_add, inv_inv]
  unfold linearMonopolyProfit highOnlyProfit; rw [this]; ring

/-- **Exercise 3.3**, counterexample (Tirole, Answers p. 163). "`Π₂ − Π₂'` grows with `lam`" is
false: for `θ₁ = 1`, `θ₂ = 4`, `c = 1/2` the gap is `0` at `lam = 0` and `−31/160` at
`lam = 1/2`. -/
theorem exercise_3_3_not_monotone :
    linearMonopolyProfit 0 1 4 (1 / 2) - highOnlyProfit 0 4 (1 / 2) = 0 ∧
      linearMonopolyProfit (1 / 2) 1 4 (1 / 2) - highOnlyProfit (1 / 2) 4 (1 / 2) =
        -31 / 160 := by
  refine ⟨exercise_3_3_lambda_zero 1 4 (1 / 2), ?_⟩
  norm_num [linearMonopolyProfit, highOnlyProfit, harmonicMean]

/-! ### §3.3.1.3 Two-part tariff -/

/-- **Claim** (Tirole, §3.3.1.3, p. 145). The largest fixed premium consistent with type `θ`
buying is `S(p)`: under the tariff `A + pq` (with a positive demand `q` at `p`, `V(0) = 0`) the
consumer has a positive best response iff `A ≤ S(p)`. -/
theorem claim_3_3_1_3_a {V : ℝ → ℝ} {θ p q A : ℝ} (hV0 : V 0 = 0) (hq : 0 < q)
    (h : IsTypeDemand V θ p q) :
    (∃ x, 0 < x ∧ IsBestResponse (fun y => θ * V y) (twoPartTariff A p) x) ↔
      A ≤ typeNetSurplus V θ p q := by
  constructor
  · rintro ⟨x, hx, hbr⟩
    have h0 := hbr.2 0 le_rfl
    have hxle := h.2 x hx.le
    simp only [twoPartTariff, hx, ↓reduceIte, lt_self_iff_false, hV0] at h0
    unfold typeNetSurplus at hxle ⊢
    linarith
  · intro hA; exact ⟨q, hq, (claim_3_3_1_c hV0 hq h).1 hA⟩

/-- **Claim** (Tirole, §3.3.1.3, p. 145). With `A = S₁(p)` (`0 ≤ p < θ₁ < θ₂`),
`S₂(p) > S₁(p) = A`, so both types buy: `Dᵢ(p)` is a best response of type `θᵢ`. -/
theorem claim_3_3_1_3_b {θ₁ θ₂ p : ℝ} (hp : 0 ≤ p) (hp1 : p < θ₁) (h12 : θ₁ < θ₂) :
    quadSurplus θ₁ p < quadSurplus θ₂ p ∧
      IsBestResponse (fun y => θ₁ * quadV y) (twoPartTariff (quadSurplus θ₁ p) p)
        (quadDemand θ₁ p) ∧
      IsBestResponse (fun y => θ₂ * quadV y) (twoPartTariff (quadSurplus θ₁ p) p)
        (quadDemand θ₂ p) := by
  have h1 : 0 < θ₁ := lt_of_le_of_lt hp hp1
  have h2 : 0 < θ₂ := h1.trans h12
  have hlt := claim_3_3_1_1_b hp hp1 h12
  have hq : ∀ θ, 0 < θ → p < θ → 0 < quadDemand θ p := by
    intro θ hθ hpθ; unfold quadDemand; rw [sub_pos, div_lt_one hθ]; exact hpθ
  refine ⟨hlt, ?_, ?_⟩
  · exact (claim_3_3_1_c quadV_zero (hq θ₁ h1 hp1) (claim_3_3_1_d h1 hp1.le).1).1
      (claim_3_3_1_e h1 p).ge
  · exact (claim_3_3_1_c quadV_zero (hq θ₂ h2 (hp1.trans h12))
      (claim_3_3_1_d h2 (hp1.trans h12).le).1).1 (by
        have := claim_3_3_1_e h2 p; unfold typeSurplus at this; rw [this]; exact hlt.le)

/-- **Claim** (Tirole, §3.3.1.3, p. 145). When both types buy `Dᵢ(p)` under the tariff
`A + pq` with `A ≤ S₁(p)`, the profit `lam(A + (p − c)D₁) + (1 − lam)(A + (p − c)D₂)` is at most
`S₁(p) + (p − c)D(p)`, with equality at `A = S₁(p)` (general model). -/
theorem claim_3_3_1_3_c {V : ℝ → ℝ} {θ₁ lam c p A : ℝ} {D₁ D₂ : ℝ → ℝ}
    (hA : A ≤ typeSurplus V θ₁ D₁ p) :
    lam * (A + (p - c) * D₁ p) + (1 - lam) * (A + (p - c) * D₂ p) ≤
        twoPartProfit V θ₁ lam D₁ D₂ c p ∧
      lam * (typeSurplus V θ₁ D₁ p + (p - c) * D₁ p) +
          (1 - lam) * (typeSurplus V θ₁ D₁ p + (p - c) * D₂ p) =
        twoPartProfit V θ₁ lam D₁ D₂ c p := by
  have e : ∀ B, lam * (B + (p - c) * D₁ p) + (1 - lam) * (B + (p - c) * D₂ p) =
      B + (p - c) * twoTypeDemand lam D₁ D₂ p := by
    intro B; unfold twoTypeDemand; ring
  rw [e, e]
  exact ⟨by unfold twoPartProfit; linarith, rfl⟩

/-- The example's two-part objective `S₁(p) + (p − c)(1 − p/θ)`. -/
theorem tpt_twoPart_quad_eq {lam θ₁ θ₂ c : ℝ} (h1 : 0 < θ₁) (p : ℝ) :
    twoPartProfit quadV θ₁ lam (quadDemand θ₁) (quadDemand θ₂) c p =
      quadSurplus θ₁ p + (p - c) * quadDemand (harmonicMean lam θ₁ θ₂) p := by
  unfold twoPartProfit; rw [claim_3_3_1_e h1, claim_3_3_1_g]

/-- The completed square behind `p₃`: if `P(2θ₁ − θ) = cθ₁`, the objective
`S₁(p) + (p − c)(1 − p/θ)` falls short of its value at `P` by `(2θ₁ − θ)(p − P)²/2θ₁θ`. -/
theorem tpt_twoPart_square {θ₁ θ c p P : ℝ} (h1 : 0 < θ₁) (hθ : 0 < θ)
    (hP : P * (2 * θ₁ - θ) = c * θ₁) :
    quadSurplus θ₁ P + (P - c) * quadDemand θ P - (quadSurplus θ₁ p + (p - c) * quadDemand θ p) =
      (2 * θ₁ - θ) / (2 * θ₁ * θ) * (p - P) ^ 2 := by
  unfold quadSurplus quadDemand
  field_simp
  linear_combination (2 * (p - P)) * hP

/-- `p = c/(2 − θ/θ₁)` maximises `S₁(p) + (p − c)(1 − p/θ)` when `0 < θ < 2θ₁`. -/
theorem tpt_quad_twoPart_max {θ₁ θ c : ℝ} (h1 : 0 < θ₁) (hθ : 0 < θ) (h2θ : θ < 2 * θ₁)
    (p : ℝ) :
    quadSurplus θ₁ p + (p - c) * quadDemand θ p ≤
      quadSurplus θ₁ (c / (2 - θ / θ₁)) +
        (c / (2 - θ / θ₁) - c) * quadDemand θ (c / (2 - θ / θ₁)) := by
  have hk : 0 < 2 * θ₁ - θ := by linarith
  have hP : c / (2 - θ / θ₁) * (2 * θ₁ - θ) = c * θ₁ := by
    rw [show 2 - θ / θ₁ = (2 * θ₁ - θ) / θ₁ by field_simp, div_div_eq_mul_div,
      div_mul_cancel₀ _ hk.ne']
  have key := tpt_twoPart_square (p := p) h1 hθ hP
  have : 0 ≤ (2 * θ₁ - θ) / (2 * θ₁ * θ) * (p - c / (2 - θ / θ₁)) ^ 2 := by positivity
  linarith

/-- **Claim** (Tirole, §3.3.1.3, p. 145). In the example, when `θ < 2θ₁`, the two-part tariff's
marginal price `p₃ = c/(2 − θ/θ₁)` maximises `S₁(p) + (p − c)D(p)` over all `p`. -/
theorem claim_3_3_1_3_d {lam θ₁ θ₂ c : ℝ} (h1 : 0 < θ₁) (hθ : 0 < harmonicMean lam θ₁ θ₂)
    (h2θ : harmonicMean lam θ₁ θ₂ < 2 * θ₁) (p : ℝ) :
    twoPartProfit quadV θ₁ lam (quadDemand θ₁) (quadDemand θ₂) c p ≤
      twoPartProfit quadV θ₁ lam (quadDemand θ₁) (quadDemand θ₂) c (twoPartPrice lam θ₁ θ₂ c) := by
  rw [tpt_twoPart_quad_eq h1, tpt_twoPart_quad_eq h1]
  exact tpt_quad_twoPart_max h1 hθ h2θ p

/-! ### §3.3.1.4 Comparison -/

/-- **Claim** (Tirole, §3.3.1.4, p. 145), `Π₁ ≥ Π₃ ≥ Π₂` pointwise in the general model. At any
marginal price `p` with `S₁(p) ≤ S₂(p)`: replacing the linear tariff by the two-part tariff with
fee `S₁(p)` raises profit by `S₁(p) ≥ 0`, and perfect discrimination earns at least as much. -/
theorem claim_3_3_1_4_a {V : ℝ → ℝ} {θ₁ θ₂ lam c p : ℝ} {D₁ D₂ : ℝ → ℝ} (hV0 : V 0 = 0)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hc₁ : IsTypeDemand V θ₁ c (D₁ c))
    (hc₂ : IsTypeDemand V θ₂ c (D₂ c)) (hp₁ : IsTypeDemand V θ₁ p (D₁ p))
    (hp₂ : IsTypeDemand V θ₂ p (D₂ p)) (hS : typeSurplus V θ₁ D₁ p ≤ typeSurplus V θ₂ D₂ p) :
    linearProfit lam D₁ D₂ c p ≤ twoPartProfit V θ₁ lam D₁ D₂ c p ∧
      twoPartProfit V θ₁ lam D₁ D₂ c p ≤ perfectDiscProfit V θ₁ θ₂ lam D₁ D₂ c := by
  have hS0 : 0 ≤ typeSurplus V θ₁ D₁ p := tt_surplus_nonneg hV0 hp₁
  refine ⟨by unfold linearProfit twoPartProfit; linarith, ?_⟩
  have a := hc₁.2 (D₁ p) hp₁.1
  have b := hc₂.2 (D₂ p) hp₂.1
  have e : twoPartProfit V θ₁ lam D₁ D₂ c p =
      lam * (typeSurplus V θ₁ D₁ p + (p - c) * D₁ p) +
        (1 - lam) * (typeSurplus V θ₁ D₁ p + (p - c) * D₂ p) := by
    unfold twoPartProfit twoTypeDemand; ring
  have a' : typeSurplus V θ₁ D₁ p + (p - c) * D₁ p ≤ typeSurplus V θ₁ D₁ c := by
    unfold typeSurplus typeNetSurplus at *; linarith
  have b' : typeSurplus V θ₁ D₁ p + (p - c) * D₂ p ≤ typeSurplus V θ₂ D₂ c := by
    unfold typeSurplus typeNetSurplus at *; linarith
  rw [e]; unfold perfectDiscProfit
  nlinarith [mul_le_mul_of_nonneg_left a' hl0, mul_le_mul_of_nonneg_left b' (sub_nonneg.2 hl1)]

/-- **Claim** (Tirole, §3.3.1.4, p. 146). In the example (`0 < c < θ₁ < θ₂`, `0 < lam < 1`,
and the linear monopoly price serving both classes, `c + θ < 2θ₁`):
`p₁ = c < p₃ < p₂ = pᵐ`, with `p₂ < θ₁` and `p₂` maximising `(p − c)D(p)`. -/
theorem claim_3_3_1_4_c {lam θ₁ θ₂ c : ℝ} (hc : 0 < c) (hc1 : c < θ₁) (h12 : θ₁ < θ₂)
    (hl0 : 0 < lam) (hl1 : lam < 1) (hboth : c + harmonicMean lam θ₁ θ₂ < 2 * θ₁) :
    c < twoPartPrice lam θ₁ θ₂ c ∧ twoPartPrice lam θ₁ θ₂ c < linearPrice lam θ₁ θ₂ c ∧
      linearPrice lam θ₁ θ₂ c < θ₁ ∧
      ∀ p, linearProfit lam (quadDemand θ₁) (quadDemand θ₂) c p ≤
        linearProfit lam (quadDemand θ₁) (quadDemand θ₂) c (linearPrice lam θ₁ θ₂ c) := by
  have h1 : 0 < θ₁ := hc.trans hc1
  have hb := harmonicMean_mem hl0 hl1 h1 h12
  set th := harmonicMean lam θ₁ θ₂ with hth
  have hθ : 0 < th := h1.trans hb.1
  have hk0 : 0 < 2 - th / θ₁ := by
    rw [sub_pos, div_lt_iff₀ h1]; linarith
  have hk1 : 2 - th / θ₁ < 1 := by
    have : 1 < th / θ₁ := by rw [one_lt_div h1]; exact hb.1
    linarith
  refine ⟨?_, ?_, ?_, (claim_3_3_1_2_a hθ).1⟩
  · unfold twoPartPrice; rw [← hth, lt_div_iff₀ hk0]; nlinarith
  · unfold twoPartPrice linearPrice; rw [← hth, div_lt_iff₀ hk0]
    have e : (c + th) / 2 * (2 - th / θ₁) - c = th * (2 * θ₁ - th - c) / (2 * θ₁) := by
      field_simp; ring
    have : 0 < th * (2 * θ₁ - th - c) / (2 * θ₁) := by
      have : 0 < 2 * θ₁ - th - c := by linarith
      positivity
    linarith
  · unfold linearPrice; rw [← hth]; linarith

/-- **Claim** (Tirole, §3.3.1.4, p. 145), `Π₁ ≥ Π₃ ≥ Π₂` in the example (hypotheses of
`claim_3_3_1_4_c`), with `Π₃ > Π₂`: the profit `Π₃` at `p₃` lies strictly above
`Π₂ = (θ − c)²/4θ` and below `Π₁ = lam(θ₁ − c)²/2θ₁ + (1 − lam)(θ₂ − c)²/2θ₂`. -/
theorem claim_3_3_1_4_b {lam θ₁ θ₂ c : ℝ} (hc : 0 < c) (hc1 : c < θ₁) (h12 : θ₁ < θ₂)
    (hl0 : 0 < lam) (hl1 : lam < 1) (hboth : c + harmonicMean lam θ₁ θ₂ < 2 * θ₁) :
    linearMonopolyProfit lam θ₁ θ₂ c <
        twoPartProfit quadV θ₁ lam (quadDemand θ₁) (quadDemand θ₂) c (twoPartPrice lam θ₁ θ₂ c) ∧
      twoPartProfit quadV θ₁ lam (quadDemand θ₁) (quadDemand θ₂) c (twoPartPrice lam θ₁ θ₂ c) ≤
        lam * (θ₁ - c) ^ 2 / (2 * θ₁) + (1 - lam) * (θ₂ - c) ^ 2 / (2 * θ₂) := by
  have h1 : 0 < θ₁ := hc.trans hc1
  have h2 : 0 < θ₂ := h1.trans h12
  have hb := harmonicMean_mem hl0 hl1 h1 h12
  have hθ : 0 < harmonicMean lam θ₁ θ₂ := h1.trans hb.1
  have hpr := claim_3_3_1_4_c hc hc1 h12 hl0 hl1 hboth
  have h2θ : harmonicMean lam θ₁ θ₂ < 2 * θ₁ := by linarith
  constructor
  · have h3 := claim_3_3_1_3_d (θ₂ := θ₂) (c := c) h1 hθ h2θ (linearPrice lam θ₁ θ₂ c)
    have hv := (claim_3_3_1_2_a (lam := lam) (θ₁ := θ₁) (θ₂ := θ₂) (c := c) hθ).2
    have e : twoPartProfit quadV θ₁ lam (quadDemand θ₁) (quadDemand θ₂) c
        (linearPrice lam θ₁ θ₂ c) = quadSurplus θ₁ (linearPrice lam θ₁ θ₂ c) +
          linearProfit lam (quadDemand θ₁) (quadDemand θ₂) c (linearPrice lam θ₁ θ₂ c) := by
      unfold twoPartProfit linearProfit; rw [claim_3_3_1_e h1]
    have hS : 0 < quadSurplus θ₁ (linearPrice lam θ₁ θ₂ c) := by
      unfold quadSurplus; have := sub_pos.2 hpr.2.2.1; positivity
    rw [e, hv] at h3
    linarith
  · set p₃ := twoPartPrice lam θ₁ θ₂ c
    have hp0 : 0 ≤ p₃ := (hc.trans hpr.1).le
    have hp1 : p₃ < θ₁ := hpr.2.1.trans hpr.2.2.1
    have hS := (claim_3_3_1_3_b hp0 hp1 h12).1
    have h := claim_3_3_1_4_a (V := quadV) (θ₁ := θ₁) (θ₂ := θ₂) (lam := lam) (c := c)
      (p := p₃) (D₁ := quadDemand θ₁) (D₂ := quadDemand θ₂) quadV_zero hl0.le hl1.le
      (claim_3_3_1_d h1 hc1.le).1 (claim_3_3_1_d h2 (hc1.trans h12).le).1
      (claim_3_3_1_d h1 hp1.le).1 (claim_3_3_1_d h2 (hp1.trans h12).le).1
      (by rw [claim_3_3_1_e h1, claim_3_3_1_e h2]; exact hS.le)
    rw [← (claim_3_3_1_1_c h1 h2 hc1 (hc1.trans h12)).2]
    exact h.2

/-- **Claim** (Tirole, §3.3.1.4, p. 146), the envelope argument `δA = δS₁(p) = −D₁(p)δp`: if
`D` is differentiable at `p`, `V` at `D(p)`, and the first-order condition `θV'(D(p)) = p`
holds, then `S'(p) = −D(p)` (general model). -/
theorem claim_3_3_1_4_d {V D : ℝ → ℝ} {θ p v d : ℝ} (hV : HasDerivAt V v (D p))
    (hD : HasDerivAt D d p) (hfoc : θ * v = p) :
    HasDerivAt (typeSurplus V θ D) (-D p) p := by
  have h := ((hV.comp p hD).const_mul θ).sub ((hasDerivAt_id' p).mul hD)
  have e : typeSurplus V θ D = fun x => θ * (V ∘ D) x - x * D x := rfl
  rw [e]
  convert h using 1
  linear_combination (-d) * hfoc

/-- The example's demand derivative `D'(p) = −1/θ`. -/
theorem tpt_quadDemand_deriv (θ p : ℝ) : HasDerivAt (quadDemand θ) (-(1 / θ)) p := by
  have h := ((hasDerivAt_id' p).div_const θ).const_sub 1
  exact h

/-- The envelope result in the example: `Sᵢ'(p) = −Dᵢ(p)` (a special case of `claim_3_3_1_4_d`). -/
theorem tpt_quadSurplus_deriv {θ : ℝ} (hθ : 0 < θ) (p : ℝ) :
    HasDerivAt (typeSurplus quadV θ (quadDemand θ)) (-quadDemand θ p) p := by
  refine claim_3_3_1_4_d (quadV_deriv (quadDemand θ p)).1 (tpt_quadDemand_deriv θ p) ?_
  unfold quadDemand; field_simp; ring

/-- **Claim** (Tirole, §3.3.1.4, p. 146). Starting from the monopoly price `pᵐ`
(`(p − c)D(p)` stationary there), a price change has a second-order effect on the variable
profit but the fee moves by `−D₁(pᵐ)δp`: the two-part profit has derivative `−D₁(pᵐ)` at `pᵐ`
(general model; `< 0` when type `θ₁` buys). -/
theorem claim_3_3_1_4_e {V : ℝ → ℝ} {θ₁ lam c pm : ℝ} {D₁ D₂ : ℝ → ℝ}
    (hL : HasDerivAt (linearProfit lam D₁ D₂ c) 0 pm)
    (hS : HasDerivAt (typeSurplus V θ₁ D₁) (-D₁ pm) pm) :
    HasDerivAt (twoPartProfit V θ₁ lam D₁ D₂ c) (-D₁ pm) pm := by
  have e : twoPartProfit V θ₁ lam D₁ D₂ c =
      fun p => typeSurplus V θ₁ D₁ p + linearProfit lam D₁ D₂ c p := rfl
  rw [e]; convert hS.add hL using 1; ring

/-- The example's case of `claim_3_3_1_4_e`: at `p₂ = (c + θ)/2` the linear profit is
stationary and the two-part profit has derivative `−D₁(p₂) < 0` (when `p₂ < θ₁`). -/
theorem tpt_example_deriv_at_monopoly {lam θ₁ θ₂ c : ℝ} (h1 : 0 < θ₁)
    (hθ : 0 < harmonicMean lam θ₁ θ₂) (hp2 : linearPrice lam θ₁ θ₂ c < θ₁) :
    HasDerivAt (linearProfit lam (quadDemand θ₁) (quadDemand θ₂) c) 0
        (linearPrice lam θ₁ θ₂ c) ∧
      HasDerivAt (twoPartProfit quadV θ₁ lam (quadDemand θ₁) (quadDemand θ₂) c)
        (-quadDemand θ₁ (linearPrice lam θ₁ θ₂ c)) (linearPrice lam θ₁ θ₂ c) ∧
      -quadDemand θ₁ (linearPrice lam θ₁ θ₂ c) < 0 := by
  set th := harmonicMean lam θ₁ θ₂ with hth
  have hL : HasDerivAt (linearProfit lam (quadDemand θ₁) (quadDemand θ₂) c) 0
      (linearPrice lam θ₁ θ₂ c) := by
    have e : linearProfit lam (quadDemand θ₁) (quadDemand θ₂) c =
        fun p => (p - c) * quadDemand th p := by
      funext p; unfold linearProfit; rw [claim_3_3_1_g]
    rw [e]
    have h := ((hasDerivAt_id' (linearPrice lam θ₁ θ₂ c)).sub_const c).mul
      (tpt_quadDemand_deriv th (linearPrice lam θ₁ θ₂ c))
    convert h using 1
    unfold linearPrice quadDemand; rw [← hth]; field_simp; ring
  refine ⟨hL, claim_3_3_1_4_e hL (tpt_quadSurplus_deriv h1 _), ?_⟩
  have : 0 < quadDemand θ₁ (linearPrice lam θ₁ θ₂ c) := by
    unfold quadDemand; rw [sub_pos, div_lt_one h1]; exact hp2
  linarith

/-- **Claim** (Tirole, §3.3.1.4, p. 146). Starting from the competitive price `c`: raising the
price and lowering the fee to keep type `θ₁` indifferent leaves the profit from type `θ₁`
unchanged to first order (derivative `0`), raises that from type `θ₂` at rate `D₂(c) − D₁(c)`,
so the total two-part profit has derivative `(1 − lam)[D₂(c) − D₁(c)]` at `c` (general model). -/
theorem claim_3_3_1_4_f {V : ℝ → ℝ} {θ₁ lam c d₁ d₂ : ℝ} {D₁ D₂ : ℝ → ℝ}
    (hD₁ : HasDerivAt D₁ d₁ c) (hD₂ : HasDerivAt D₂ d₂ c)
    (hS : HasDerivAt (typeSurplus V θ₁ D₁) (-D₁ c) c) :
    HasDerivAt (fun p => typeSurplus V θ₁ D₁ p + (p - c) * D₁ p) 0 c ∧
      HasDerivAt (fun p => typeSurplus V θ₁ D₁ p + (p - c) * D₂ p) (D₂ c - D₁ c) c ∧
      HasDerivAt (twoPartProfit V θ₁ lam D₁ D₂ c) ((1 - lam) * (D₂ c - D₁ c)) c := by
  have m : ∀ (D : ℝ → ℝ) (d : ℝ), HasDerivAt D d c →
      HasDerivAt (fun p => (p - c) * D p) (D c) c := by
    intro D d hD
    have := ((hasDerivAt_id' c).sub_const c).mul hD
    convert this using 1; ring
  refine ⟨?_, ?_, ?_⟩
  · convert hS.add (m D₁ d₁ hD₁) using 1; ring
  · have := hS.add (m D₂ d₂ hD₂)
    convert this using 1; ring
  · have hT : HasDerivAt (twoTypeDemand lam D₁ D₂) (lam * d₁ + (1 - lam) * d₂) c :=
      (hD₁.const_mul lam).add (hD₂.const_mul (1 - lam))
    have := hS.add (m _ _ hT)
    have e : twoPartProfit V θ₁ lam D₁ D₂ c =
        fun p => typeSurplus V θ₁ D₁ p + (p - c) * twoTypeDemand lam D₁ D₂ p := rfl
    rw [e]; convert this using 1; unfold twoTypeDemand; ring

/-- The example's case of `claim_3_3_1_4_f`: at `c` the two-part profit has derivative
`(1 − lam)[D₂(c) − D₁(c)] > 0` (`0 < c`, `0 < θ₁ < θ₂`, `lam < 1`). -/
theorem tpt_example_deriv_at_cost {lam θ₁ θ₂ c : ℝ} (hc : 0 < c) (h1 : 0 < θ₁) (h12 : θ₁ < θ₂)
    (hl1 : lam < 1) :
    HasDerivAt (twoPartProfit quadV θ₁ lam (quadDemand θ₁) (quadDemand θ₂) c)
        ((1 - lam) * (quadDemand θ₂ c - quadDemand θ₁ c)) c ∧
      0 < (1 - lam) * (quadDemand θ₂ c - quadDemand θ₁ c) := by
  refine ⟨(claim_3_3_1_4_f (tpt_quadDemand_deriv θ₁ c) (tpt_quadDemand_deriv θ₂ c)
    (tpt_quadSurplus_deriv h1 c)).2.2, ?_⟩
  have : c / θ₂ < c / θ₁ := div_lt_div_of_pos_left hc h1 h12
  have : 0 < quadDemand θ₂ c - quadDemand θ₁ c := by unfold quadDemand; linarith
  exact mul_pos (sub_pos.2 hl1) this

/-- **Footnote 19** (Tirole, p. 146). Aggregate welfare
`lam S₁ᵍ(p) + (1 − lam)S₂ᵍ(p) − c[lam D₁(p) + (1 − lam)D₂(p)]` is nonincreasing in the marginal
price on `p ≥ c` (general model, by revealed preference). -/
theorem footnote_3_19 {V : ℝ → ℝ} {θ₁ θ₂ lam c : ℝ} {D₁ D₂ : ℝ → ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hD₁ : ∀ r, c ≤ r → IsTypeDemand V θ₁ r (D₁ r))
    (hD₂ : ∀ r, c ≤ r → IsTypeDemand V θ₂ r (D₂ r)) :
    AntitoneOn (fun p => twoTypeWelfare V θ₁ θ₂ lam c (D₁ p) (D₂ p)) (Set.Ici c) := by
  intro p hp p' hp' hpp
  have key : ∀ (θ : ℝ) (D : ℝ → ℝ), (∀ r, c ≤ r → IsTypeDemand V θ r (D r)) →
      θ * V (D p') - c * D p' ≤ θ * V (D p) - c * D p := by
    intro θ D hD
    rcases hpp.lt_or_eq with h | h
    · have hq := tt_demand_anti (hD p hp) (hD p' hp') h
      have := (hD p hp).2 (D p') (hD p' hp').1
      unfold typeNetSurplus at this
      have hp0 : 0 ≤ p - c := sub_nonneg.2 hp
      nlinarith [mul_nonneg hp0 (sub_nonneg.2 hq)]
    · rw [h]
  unfold twoTypeWelfare
  nlinarith [mul_le_mul_of_nonneg_left (key θ₁ D₁ hD₁) hl0,
    mul_le_mul_of_nonneg_left (key θ₂ D₂ hD₂) (sub_nonneg.2 hl1)]

/-- The example's per-type welfare `θV(D(p)) − cD(p) = ((θ − c)² − (p − c)²)/2θ`. -/
theorem tpt_quad_welfare_eq {θ : ℝ} (hθ : 0 < θ) (c p : ℝ) :
    θ * quadV (quadDemand θ p) - c * quadDemand θ p = ((θ - c) ^ 2 - (p - c) ^ 2) / (2 * θ) := by
  unfold quadV quadDemand; field_simp; ring

/-- **Claim** (Tirole, §3.3.1.4, p. 146). Welfare is strictly higher under the optimal two-part
tariff than under linear pricing (example, hypotheses of `claim_3_3_1_4_c`): the marginal price
is lower, `c < p₃ < p₂`, which reduces the distortion. -/
theorem claim_3_3_1_4_g {lam θ₁ θ₂ c : ℝ} (hc : 0 < c) (hc1 : c < θ₁) (h12 : θ₁ < θ₂)
    (hl0 : 0 < lam) (hl1 : lam < 1) (hboth : c + harmonicMean lam θ₁ θ₂ < 2 * θ₁) :
    twoTypeWelfare quadV θ₁ θ₂ lam c (quadDemand θ₁ (linearPrice lam θ₁ θ₂ c))
        (quadDemand θ₂ (linearPrice lam θ₁ θ₂ c)) <
      twoTypeWelfare quadV θ₁ θ₂ lam c (quadDemand θ₁ (twoPartPrice lam θ₁ θ₂ c))
        (quadDemand θ₂ (twoPartPrice lam θ₁ θ₂ c)) := by
  have h1 : 0 < θ₁ := hc.trans hc1
  have h2 : 0 < θ₂ := h1.trans h12
  have hpr := claim_3_3_1_4_c hc hc1 h12 hl0 hl1 hboth
  set p₂ := linearPrice lam θ₁ θ₂ c
  set p₃ := twoPartPrice lam θ₁ θ₂ c
  have hsq : (p₃ - c) ^ 2 < (p₂ - c) ^ 2 := by
    have a := sub_pos.2 hpr.1
    have b := sub_pos.2 hpr.2.1
    nlinarith
  unfold twoTypeWelfare
  rw [tpt_quad_welfare_eq h1, tpt_quad_welfare_eq h1, tpt_quad_welfare_eq h2,
    tpt_quad_welfare_eq h2]
  have a : (θ₁ - c) ^ 2 - (p₂ - c) ^ 2 < (θ₁ - c) ^ 2 - (p₃ - c) ^ 2 := by linarith
  have b : (θ₂ - c) ^ 2 - (p₂ - c) ^ 2 < (θ₂ - c) ^ 2 - (p₃ - c) ^ 2 := by linarith
  have a' := mul_lt_mul_of_pos_left (div_lt_div_of_pos_right a (by positivity : (0 : ℝ) < 2 * θ₁))
    hl0
  have b' := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right b.le (by positivity : (0 : ℝ) ≤ 2 * θ₂)) (sub_nonneg.2 hl1.le)
  linarith

/-! ### Exercise 3.4 -/

/-- **Exercise 3.4** (Tirole, p. 146; Answers pp. 163-164), in the general two-type model.
Let the linear tariff `T(q) = pq` with `p > c` be given, with type `θ₂` buying more than type
`θ₁` (`D₁(p) < D₂(p)`), `D₁` continuous at `p`, `V` differentiable at `D₂(p)` and `lam < 1`.
There is a two-part tariff `T̃(q) = Ã + p̃q` with `c < p̃ < p` and `pD₂(p) = Ã + p̃D₂(p)` such
that, when consumers may choose between `T` and `T̃`: type `θ₁` strictly prefers to keep `T`
(so is as well off as before), type `θ₂` strictly prefers `T̃` (so is strictly better off) and
buys more, and the monopolist's profit strictly rises. -/
theorem exercise_3_4 {V : ℝ → ℝ} {θ₁ θ₂ lam c p : ℝ} {D₁ D₂ : ℝ → ℝ} (hcp : c < p)
    (hl1 : lam < 1)
    (hD₁ : ∀ r, c < r → r ≤ p → IsTypeDemand V θ₁ r (D₁ r))
    (hD₂ : ∀ r, c < r → r ≤ p → IsTypeDemand V θ₂ r (D₂ r))
    (hcont : ContinuousAt D₁ p) (hsc : D₁ p < D₂ p) (hV : DifferentiableAt ℝ V (D₂ p)) :
    ∃ A' p', c < p' ∧ p' < p ∧ A' + p' * D₂ p = p * D₂ p ∧
      typeSurplus V θ₁ D₁ p' - A' < typeSurplus V θ₁ D₁ p ∧
      typeSurplus V θ₂ D₂ p < typeSurplus V θ₂ D₂ p' - A' ∧
      D₂ p < D₂ p' ∧
      linearProfit lam D₁ D₂ c p <
        lam * ((p - c) * D₁ p) + (1 - lam) * (A' + (p' - c) * D₂ p') := by
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff.1 (Filter.Tendsto.eventually hcont (gt_mem_nhds hsc))
  set p' := max (p - ε / 2) ((c + p) / 2) with hp'
  have hp'c : c < p' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hp'p : p' < p := max_lt (by linarith) (by linarith)
  have hdist : dist p' p < ε := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
    have := le_max_left (p - ε / 2) ((c + p) / 2)
    linarith
  have hq1 : D₁ p' < D₂ p := hball hdist
  set q := D₂ p with hqdef
  have h1p := hD₁ p hcp le_rfl
  have h1p' := hD₁ p' hp'c hp'p.le
  have h2p := hD₂ p hcp le_rfl
  have h2p' := hD₂ p' hp'c hp'p.le
  have hq0 : 0 < q := lt_of_le_of_lt h1p.1 hsc
  refine ⟨(p - p') * q, p', hp'c, hp'p, by ring, ?_, ?_⟩
  · have := tt_surplus_le h1p h1p'
    have : (p - p') * D₁ p' < (p - p') * q := mul_lt_mul_of_pos_left hq1 (sub_pos.2 hp'p)
    unfold typeSurplus
    linarith
  have hnot := tt_demand_not_max_of_ne hV hq0 h2p (ne_of_lt hp'p)
  have hge := tt_surplus_ge (p := p) h2p' hq0.le
  have e : typeNetSurplus V θ₂ p' q = typeNetSurplus V θ₂ p q + (p - p') * q := by
    unfold typeNetSurplus; ring
  have hstrict : typeNetSurplus V θ₂ p q + (p - p') * q < typeNetSurplus V θ₂ p' (D₂ p') := by
    rcases hge.lt_or_eq with h | h
    · exact h
    · exfalso; apply hnot; refine ⟨hq0.le, fun y hy => ?_⟩
      have := h2p'.2 y hy
      linarith
  have hmono : q ≤ D₂ p' := tt_demand_anti h2p' h2p hp'p
  have hD2 : q < D₂ p' := by
    rcases hmono.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hstrict; linarith
  refine ⟨by unfold typeSurplus; linarith, hD2, ?_⟩
  unfold linearProfit twoTypeDemand
  have := mul_pos (mul_pos (sub_pos.2 hl1) (sub_pos.2 hp'c)) (sub_pos.2 hD2)
  nlinarith

/-- **Exercise 3.4** in the example (Tirole, p. 146), for every linear price `c < p < θ₂`
(`0 ≤ c`, `0 < θ₁ < θ₂`, `lam < 1`; truncated demands, so type `θ₁` may not buy at `p`):
a special case of `exercise_3_4`. -/
theorem exercise_3_4_example {θ₁ θ₂ lam c p : ℝ} (hc : 0 ≤ c) (hcp : c < p) (hp2 : p < θ₂)
    (h1 : 0 < θ₁) (h12 : θ₁ < θ₂) (hl1 : lam < 1) :
    ∃ A' p', c < p' ∧ p' < p ∧ A' + p' * quadDemandCut θ₂ p = p * quadDemandCut θ₂ p ∧
      typeSurplus quadV θ₁ (quadDemandCut θ₁) p' - A' <
        typeSurplus quadV θ₁ (quadDemandCut θ₁) p ∧
      typeSurplus quadV θ₂ (quadDemandCut θ₂) p <
        typeSurplus quadV θ₂ (quadDemandCut θ₂) p' - A' ∧
      quadDemandCut θ₂ p < quadDemandCut θ₂ p' ∧
      quadLinearProfit lam θ₁ θ₂ c p <
        lam * ((p - c) * quadDemandCut θ₁ p) +
          (1 - lam) * (A' + (p' - c) * quadDemandCut θ₂ p') := by
  have h2 : 0 < θ₂ := h1.trans h12
  have hp0 : 0 < p := lt_of_le_of_lt hc hcp
  have hsc : quadDemandCut θ₁ p < quadDemandCut θ₂ p := by
    have hpos : 0 < 1 - p / θ₂ := by rw [sub_pos, div_lt_one h2]; exact hp2
    have hlt : 1 - p / θ₁ < 1 - p / θ₂ := by
      have := div_lt_div_of_pos_left hp0 h1 h12; linarith
    unfold quadDemandCut
    exact lt_of_lt_of_le (max_lt hpos hlt) (le_max_right _ _)
  exact exercise_3_4 hcp hl1 (fun r _ _ => quadDemandCut_isTypeDemand h1 r)
    (fun r _ _ => quadDemandCut_isTypeDemand h2 r) (quadDemandCut_continuous θ₁).continuousAt
    hsc (quadV_differentiable _)

/-- **Exercise 3.4** in the example for linear prices `p ≥ θ₂` (nobody buys; outside the
Answers' construction): offering in addition the two-part tariff with `Ã = 0` and
`p̃ = (c + θ₂)/2` leaves both types weakly better off (type `θ₂` strictly) and strictly raises
the monopolist's profit from `0` (`0 ≤ c < θ₁ < θ₂`, `0 ≤ lam < 1`). -/
theorem exercise_3_4_example_high {θ₁ θ₂ lam c p : ℝ} (hc : 0 ≤ c) (hc1 : c < θ₁)
    (h12 : θ₁ < θ₂) (hp : θ₂ ≤ p) (hl0 : 0 ≤ lam) (hl1 : lam < 1) :
    ∃ A' p', c < p' ∧ p' < p ∧
      typeSurplus quadV θ₁ (quadDemandCut θ₁) p = 0 ∧
      typeSurplus quadV θ₂ (quadDemandCut θ₂) p = 0 ∧
      0 ≤ typeSurplus quadV θ₁ (quadDemandCut θ₁) p' - A' ∧
      0 < typeSurplus quadV θ₂ (quadDemandCut θ₂) p' - A' ∧
      quadLinearProfit lam θ₁ θ₂ c p = 0 ∧
      0 < lam * (A' + (p' - c) * quadDemandCut θ₁ p') +
        (1 - lam) * (A' + (p' - c) * quadDemandCut θ₂ p') := by
  have h1 : 0 < θ₁ := lt_of_le_of_lt hc hc1
  have h2 : 0 < θ₂ := h1.trans h12
  have hm : (c + θ₂) / 2 < θ₂ := by linarith
  have hcut0 : ∀ θ, 0 < θ → θ ≤ p → quadDemandCut θ p = 0 := by
    intro θ hθ hθp
    unfold quadDemandCut; apply max_eq_left
    rw [sub_nonpos, le_div_iff₀ hθ]; linarith
  have hS0 : ∀ θ, 0 < θ → θ ≤ p → typeSurplus quadV θ (quadDemandCut θ) p = 0 := by
    intro θ hθ hθp
    unfold typeSurplus typeNetSurplus; rw [hcut0 θ hθ hθp, quadV_zero]; ring
  have hq2 : quadDemandCut θ₂ ((c + θ₂) / 2) = quadDemand θ₂ ((c + θ₂) / 2) :=
    max_eq_right (claim_3_3_1_d h2 hm.le).1.1
  have hq2pos : 0 < quadDemand θ₂ ((c + θ₂) / 2) := by
    unfold quadDemand; rw [sub_pos, div_lt_one h2]; exact hm
  refine ⟨0, (c + θ₂) / 2, by linarith, by linarith, hS0 θ₁ h1 (h12.le.trans hp),
    hS0 θ₂ h2 hp, ?_, ?_, tpt_lp_high h1 h12 hp, ?_⟩
  · rw [sub_zero]; exact tt_surplus_nonneg quadV_zero (quadDemandCut_isTypeDemand h1 _)
  · rw [sub_zero]
    have e : typeSurplus quadV θ₂ (quadDemandCut θ₂) ((c + θ₂) / 2) =
        quadSurplus θ₂ ((c + θ₂) / 2) := by
      unfold typeSurplus; rw [hq2]; exact claim_3_3_1_e h2 _
    rw [e]; unfold quadSurplus
    have : 0 < θ₂ - (c + θ₂) / 2 := by linarith
    positivity
  · have a : 0 ≤ lam * (0 + ((c + θ₂) / 2 - c) * quadDemandCut θ₁ ((c + θ₂) / 2)) := by
      have : 0 ≤ quadDemandCut θ₁ ((c + θ₂) / 2) := le_max_left _ _
      have : 0 ≤ (c + θ₂) / 2 - c := by linarith
      positivity
    have b : 0 < (1 - lam) * (0 + ((c + θ₂) / 2 - c) * quadDemandCut θ₂ ((c + θ₂) / 2)) := by
      rw [hq2]
      have : 0 < (c + θ₂) / 2 - c := by linarith
      have := sub_pos.2 hl1
      positivity
    linarith

/-- **Exercise 3.4**, counterexample to the Answers (Tirole, p. 164). "Type-`θ₁` consumers stick
to their old consumption pattern" fails for some `c < p̃ < p` with `Ã = (p − p̃)D₂(p)`: for
`θ₁ = 1`, `θ₂ = 11/10`, `c = 0`, `p = 9/10`, `p̃ = 1/10`, type `θ₁` strictly prefers `T̃`
(`S₁(p̃) − Ã > S₁(p)`). `p̃` must be close enough to `p` (as in `exercise_3_4`). -/
theorem exercise_3_4_answer_counterexample :
    quadSurplus 1 (9 / 10) <
      quadSurplus 1 (1 / 10) - (9 / 10 - 1 / 10) * quadDemand (11 / 10) (9 / 10) := by
  norm_num [quadSurplus, quadDemand]

end TIO.PriceDiscrimination
