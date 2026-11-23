/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOProductSelection.ProductSpace
import TIOMonopoly.Pricing
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Goodwill and introductory offers

Tirole, §2.6.1.1, pp. 116-118, with Exercise 2.6 (Answers, pp. 127-128) and footnote 39.

A consumer of taste `θ` (distribution `F`) likes the good with probability `x ∈ (0, 1)`, worth `θ`
when liked; the unit cost is `c`. In period 1 the expected surplus is `xθ − p₁`, so period-1 demand
is
the vertical-differentiation demand with quality `x` (`claim_2_6_1_1_a`), and the profit is
`x(p̃₁ − c̃)[1 − F(p̃₁)]` with `p̃₁ = p₁/x`, `c̃ = c/x` (`claim_2_6_1_1_b`). Monopoly prices are
those of
Chapter 1 (`TIO.Monopoly.IsMonopolyPrice` for demand `1 − F` and unit cost `γ`).

* `claim_2_6_1_1_c`: `p̃₁ = pᵐ(c̃) ≥ pᵐ(c)`, i.e. `p₁ ≥ xpᵐ(c)` (Chapter 1's monotonicity,
  `TIO.Monopoly.claim_1_1_1_1_g`).
* Period 2 (Figure 2.3, `gwDemand2`): the myopic monopolist caters exactly to its goodwill,
  `p₂ = p̃₁ = p₁/x` (`claim_2_6_1_1_d`, `footnote_2_39`); reaching new customers is strictly
  dominated (`claim_2_6_1_1_e`); the second-period price is higher and there is no introductory
  offer in Farrell's sense (`claim_2_6_1_1_f`).
* Nonmyopic parties: with `p₂ = p̃₁` the period-1 marginal consumer is myopic (`claim_2_6_1_1_g`);
the
  monopolist does not cater to part of its goodwill (`claim_2_6_1_1_h`).
* Exercise 2.6: the intertemporal profit is that of a monopolist with unit cost
  `c(δ) = (c̃ + δc)/(1 + δ)`, decreasing in `δ` and tending to `c`; both prices decrease with `δ`.
* `gwExpInstance`: with `F(θ) = 1 − e^{-θ}` the monopoly price at unit cost `γ` is `1 + γ`, an
  instance of the hypotheses.
-/

namespace TIO.ProductSelection

open MeasureTheory Set TIO.Monopoly

/-- **Claim** (Tirole, §2.6.1.1, p. 116). In period 1 a myopic consumer buys iff
`E(θs) − p₁ = xθ − p₁ ≥ 0`, i.e. `θ ≥ p₁/x`: the demand `1 − F(p₁/x)` is the vertical demand with
quality `x`; equivalently a price `p₁` is a price `p₁/x` paid only when satisfied. -/
theorem claim_2_6_1_1_a (μ : Measure ℝ) [IsProbabilityMeasure μ] {x p₁ θ : ℝ} (hx : 0 < x) :
    vertDemand μ 1 x p₁ = 1 - tasteCDF μ (p₁ / x) ∧ θ * x - p₁ = x * (θ - p₁ / x) := by
  refine ⟨by rw [claim_2_1_1_b μ hx, one_mul], by field_simp⟩

/-- **Claim** (Tirole, §2.6.1.1, p. 116). The first-period profit `(p₁ − c)[1 − F(p₁/x)]` equals
`x(p̃₁ − c̃)[1 − F(p̃₁)]` with `p̃₁ = p₁/x` and `c̃ = c/x`: the full-information profit with the
cost
"per satisfied customer". -/
theorem claim_2_6_1_1_b (F : ℝ → ℝ) {x c p₁ : ℝ} (hx : 0 < x) :
    (p₁ - c) * (1 - F (p₁ / x)) = x * (p₁ / x - c / x) * (1 - F (p₁ / x)) := by
  field_simp

/-- **Claim** (Tirole, §2.6.1.1, p. 117). With costs `0 < c < c̃` (`c̃ = c/x` for `x < 1`) and a
demand `1 − F` strictly decreasing and nonnegative on `(0, ∞)`, any monopoly price `p̃₁ = pᵐ(c̃)`
weakly exceeds any `pᵐ(c)` (Chapter 1); hence `p₁ = xp̃₁ ≥ xpᵐ(c)`. -/
theorem claim_2_6_1_1_c {F : ℝ → ℝ} {x c ct pt pm : ℝ} (hx : 0 < x) (hc : c < ct)
    (hF1 : ∀ p, 0 < p → F p ≤ 1) (hF : StrictMonoOn F (Ioi 0))
    (h₁ : IsMonopolyPrice (fun p => 1 - F p) (fun q => c * q) pm)
    (h₂ : IsMonopolyPrice (fun p => 1 - F p) (fun q => ct * q) pt) :
    pm ≤ pt ∧ x * pm ≤ x * pt := by
  have h := claim_1_1_1_1_g (D := fun p => 1 - F p) (C₁' := fun _ => c) (C₂' := fun _ => ct)
    (by fun_prop) (by fun_prop) (fun q _ => by simpa using (hasDerivAt_id q).const_mul c)
    (fun q _ => by simpa using (hasDerivAt_id q).const_mul ct) (fun _ _ => hc)
    (fun p hp => by simp only [sub_nonneg]; exact hF1 p hp)
    (fun a ha b hb hab => by simp only; linarith [hF ha hb hab]) h₁ h₂
  exact ⟨h, mul_le_mul_of_nonneg_left h hx.le⟩

/-- Second-period demand (Figure 2.3, p. 117) when period-1 buyers are those with `θ ≥ p̃₁`: at
`p₂ ≥ p̃₁` only satisfied goodwill customers with `θ ≥ p₂`; at `xp̃₁ ≤ p₂ ≤ p̃₁` all satisfied
goodwill
customers `x[1 − F(p̃₁)]`; at `p₂ ≤ xp̃₁` also new customers with `xθ ≥ p₂`. -/
noncomputable def gwDemand2 (F : ℝ → ℝ) (x pt p₂ : ℝ) : ℝ :=
  if pt ≤ p₂ then x * (1 - F p₂)
  else if x * pt ≤ p₂ then x * (1 - F pt)
  else x * (1 - F pt) + F pt - F (p₂ / x)

/-- Monopoly profit at unit cost `γ` for the demand `1 − F` is nonnegative at an optimum. -/
theorem gw_profit_nonneg {F : ℝ → ℝ} {γ pt : ℝ} (hγ : 0 ≤ γ)
    (hF1 : ∀ p, 0 < p → F p ≤ 1)
    (h : IsMonopolyPrice (fun p => 1 - F p) (fun q => γ * q) pt) :
    0 ≤ (pt - γ) * (1 - F pt) := by
  have := h.2 (γ + 1) (by linarith)
  simp only [priceProfit] at this
  have h1 : 0 ≤ 1 - F (γ + 1) := by linarith [hF1 (γ + 1) (by linarith)]
  nlinarith

/-- **Claim** (Tirole, §2.6.1.1, p. 117) and **footnote 39**. With myopic parties, let
`p̃₁ = pᵐ(c̃)`, `c̃ = c/x`. The second-period profit `(p₂ − c)D₂(p₂)` is maximised at `p₂ = p̃₁`:
above
`p̃₁` the profit is that of the first period with the lower cost `c ≤ c̃`, so the price cannot
exceed
`p̃₁` (footnote 39); between `xp̃₁` and `p̃₁` demand is the goodwill clientele; below `xp̃₁` the
strategy is dominated. The monopolist charges `p₂ = p̃₁ = p₁/x`. -/
theorem claim_2_6_1_1_d {F : ℝ → ℝ} {x c pt : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    (hc : 0 ≤ c) (hF : MonotoneOn F (Ioi 0)) (hF1 : ∀ p, 0 < p → F p ≤ 1)
    (h : IsMonopolyPrice (fun p => 1 - F p) (fun q => c / x * q) pt) :
    ∀ p₂, 0 < p₂ → (p₂ - c) * gwDemand2 F x pt p₂ ≤ (pt - c) * gwDemand2 F x pt pt := by
  intro p₂ hp₂
  have hpt := h.1
  have hct : c ≤ c / x := by rw [le_div_iff₀ hx]; nlinarith
  have hopt : ∀ p, 0 < p → (p - c / x) * (1 - F p) ≤ (pt - c / x) * (1 - F pt) := by
    intro p hp
    have := h.2 p hp
    simp only [priceProfit] at this
    linarith
  have hnn := gw_profit_nonneg (div_nonneg hc hx.le) hF1 h
  have hFpt := hF1 pt hpt
  have hval : gwDemand2 F x pt pt = x * (1 - F pt) := by simp [gwDemand2]
  rw [hval]
  unfold gwDemand2
  split_ifs with h1 h2
  · -- `p₂ ≥ p̃₁`: revealed preference, the cost being lower
    have h3 := hopt p₂ hp₂
    have hFm : F pt ≤ F p₂ := hF hpt hp₂ h1
    have h4 : (p₂ - c) * (1 - F p₂) ≤ (pt - c) * (1 - F pt) := by nlinarith
    nlinarith
  · -- `x p̃₁ ≤ p₂ ≤ p̃₁`
    push Not at h1
    have : 0 ≤ x * (1 - F pt) := mul_nonneg hx.le (by linarith)
    nlinarith
  · -- new customers: dominated
    push Not at h1 h2
    have hp₂x : 0 < p₂ / x := div_pos hp₂ hx
    have hle : p₂ / x ≤ pt := by rw [div_le_iff₀ hx]; linarith
    have hFle : F (p₂ / x) ≤ F pt := hF hp₂x hpt hle
    have hFq := hF1 _ hp₂x
    have e : (p₂ - c) * (x * (1 - F pt) + F pt - F (p₂ / x)) =
        x * (p₂ / x - c / x) * (x * (1 - F pt) + F pt - F (p₂ / x)) := by field_simp
    have e2 : (pt - c) * (x * (1 - F pt)) ≥ x * ((pt - c / x) * (1 - F pt)) := by
      have : x * (pt - c / x) ≤ x * (pt - c) := by
        rw [mul_sub, mul_div_cancel₀ _ hx.ne']; nlinarith
      nlinarith
    rw [e]
    rcases le_or_gt (p₂ / x) (c / x) with hq | hq
    · have h5 : x * (p₂ / x - c / x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx.le (by linarith)
      have hb : 0 ≤ x * (1 - F pt) + F pt - F (p₂ / x) := by nlinarith
      have h6 : x * (p₂ / x - c / x) * (x * (1 - F pt) + F pt - F (p₂ / x)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h5 hb
      nlinarith
    · have hb : x * (1 - F pt) + F pt - F (p₂ / x) ≤ 1 - F (p₂ / x) := by nlinarith
      have h7 : x * (p₂ / x - c / x) * (x * (1 - F pt) + F pt - F (p₂ / x)) ≤
          x * (p₂ / x - c / x) * (1 - F (p₂ / x)) :=
        mul_le_mul_of_nonneg_left hb (by nlinarith)
      have h8 := mul_le_mul_of_nonneg_left (hopt (p₂ / x) hp₂x) hx.le
      nlinarith

/-- **Footnote 39** (Tirole, p. 117). For prices above `p̃₁` the second-period profit is the
first-period one with unit cost `c` instead of `c̃ ≥ c`, so the second-period price cannot exceed
the
first-period `p̃₁`: with `0 < c < c̃` and `1 − F` strictly decreasing, every monopoly price at cost
`c` is at most every monopoly price at `c̃`. -/
theorem footnote_2_39 {F : ℝ → ℝ} {c ct pt p₂ : ℝ} (hc : c < ct)
    (hF1 : ∀ p, 0 < p → F p ≤ 1) (hF : StrictMonoOn F (Ioi 0))
    (h₁ : IsMonopolyPrice (fun p => 1 - F p) (fun q => c * q) p₂)
    (h₂ : IsMonopolyPrice (fun p => 1 - F p) (fun q => ct * q) pt) : p₂ ≤ pt :=
  (claim_2_6_1_1_c (x := 1) one_pos hc hF1 hF h₁ h₂).1

/-- **Claim** (Tirole, §2.6.1.1, p. 117). Reaching new customers (`p₂ ≤ xp̃₁`) is strictly dominated
by catering to the goodwill only, when `x < 1`, `F(p̃₁) < 1` and the price covers the cost per
satisfied customer: `x(p̃₂ − c̃){x[1 − F(p̃₁)] + F(p̃₁) − F(p̃₂)} < x(p̃₂ − c̃)[1 − F(p̃₂)]`,
`p̃₂ = p₂/x`. -/
theorem claim_2_6_1_1_e {F : ℝ → ℝ} {x c pt p₂ : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hFpt : F pt < 1) (hp : c / x < p₂ / x) :
    (p₂ - c) * (x * (1 - F pt) + F pt - F (p₂ / x)) =
        x * (p₂ / x - c / x) * (x * (1 - F pt) + F pt - F (p₂ / x)) ∧
      x * (p₂ / x - c / x) * (x * (1 - F pt) + F pt - F (p₂ / x)) <
        x * (p₂ / x - c / x) * (1 - F (p₂ / x)) := by
  refine ⟨by field_simp, ?_⟩
  apply mul_lt_mul_of_pos_left _ (mul_pos hx (by linarith))
  nlinarith

/-- **Claim** (Tirole, §2.6.1.1, p. 117). With myopic consumers and monopolist, `p₂ = p₁/x`: the
second-period price is higher than the first-period one (for `x < 1`), and there is no
introductory offer in Farrell's sense (`p₁ < x p₂` fails: `p₁ = x p₂`). -/
theorem claim_2_6_1_1_f {x pt : ℝ} (hx1 : x < 1) (hpt : 0 < pt) :
    x * pt < pt ∧ ¬ (x * pt < x * pt) :=
  ⟨by nlinarith, lt_irrefl _⟩

/-- **Claim** (Tirole, §2.6.1.1, p. 118). Nonmyopic consumers with discount factor `δ ≥ 0` facing
`p₁ = xp̃₁` and `p₂ = p̃₁`: buying in period 1 yields `x(θ − p̃₁) + δx·max(θ − p̃₁, 0)`, nonnegative
iff `θ ≥ p̃₁`. The marginal consumer decides myopically, and the demand at `p₁ = xp̃₁` is
`1 − F(p̃₁)`. -/
theorem claim_2_6_1_1_g {x δ pt θ : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ) :
    0 ≤ θ * x - x * pt + δ * (x * max (θ - pt) 0) ↔ pt ≤ θ := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    rw [max_eq_right (by linarith)] at h
    nlinarith
  · intro h
    rw [max_eq_left (by linarith)]
    have : 0 ≤ x * (θ - pt) := mul_nonneg hx.le (by linarith)
    have : 0 ≤ δ * (x * (θ - pt)) := mul_nonneg hδ this
    nlinarith

/-- **Claim** (Tirole, §2.6.1.1, p. 118). Even with a dynamic perspective the monopolist does not
cater to only part of its goodwill. If it charged `p₂ > p̃₁`, the period-1 marginal consumer would
be
myopic, period-1 profit `x(p̃₁ − c̃)[1 − F(p̃₁)]` and period-2 profit `x(p₂ − c)[1 − F(p₂)]` would
be
maximised separately, at costs `c̃` and `c < c̃`; Chapter 1 then gives `p₂ ≤ p̃₁`. -/
theorem claim_2_6_1_1_h {F : ℝ → ℝ} {c ct pt p₂ : ℝ} (hc : c < ct)
    (hF1 : ∀ p, 0 < p → F p ≤ 1) (hF : StrictMonoOn F (Ioi 0))
    (h₁ : IsMonopolyPrice (fun p => 1 - F p) (fun q => c * q) p₂)
    (h₂ : IsMonopolyPrice (fun p => 1 - F p) (fun q => ct * q) pt) : ¬ pt < p₂ :=
  not_lt.2 (footnote_2_39 hc hF1 hF h₁ h₂)

/-- The average discounted cost `c(δ) = (c̃ + δc)/(1 + δ)` (Tirole, Answers, p. 127). -/
noncomputable def gwCost (ct c δ : ℝ) : ℝ := (ct + δ * c) / (1 + δ)

/-- **Exercise 2.6** (Tirole, p. 118; Answers, pp. 127-128), the reduction. When the monopolist
caters to its goodwill (`p₂ = p̃₁`), the intertemporal profit
`x(p̃₁ − c̃)[1 − F(p̃₁)] + δx(p̃₁ − c)[1 − F(p̃₁)]` equals `(1 + δ)x[p̃₁ − c(δ)][1 − F(p̃₁)]`: that
of a
monopolist with unit cost `c(δ)`, which decreases strictly with `δ` (for `c < c̃`) and tends to `c`
as
`δ → ∞`. -/
theorem exercise_2_6_reduction {F : ℝ → ℝ} {x c ct δ pt : ℝ} (hδ : 0 ≤ δ) :
    x * (pt - ct) * (1 - F pt) + δ * (x * (pt - c) * (1 - F pt)) =
      (1 + δ) * x * (pt - gwCost ct c δ) * (1 - F pt) := by
  unfold gwCost
  have : (1 + δ) ≠ 0 := by linarith
  field_simp
  ring

theorem gwCost_strictAnti {c ct : ℝ} (hc : c < ct) : StrictAntiOn (gwCost ct c) (Ici 0) := by
  intro a ha b hb hab
  unfold gwCost
  rw [div_lt_div_iff₀ (by linarith [hb.out]) (by linarith [ha.out])]
  nlinarith

theorem gwCost_tendsto (c ct : ℝ) :
    Filter.Tendsto (gwCost ct c) Filter.atTop (nhds c) := by
  have h : ∀ δ : ℝ, 0 < δ → gwCost ct c δ = (ct / δ + c) / (1 / δ + 1) := by
    intro δ hδ
    unfold gwCost
    field_simp
  have hlim : Filter.Tendsto (fun δ : ℝ => (ct / δ + c) / (1 / δ + 1)) Filter.atTop
      (nhds ((0 + c) / (0 + 1))) := by
    apply Filter.Tendsto.div _ _ (by norm_num)
    · exact (tendsto_const_nhds.div_atTop Filter.tendsto_id).add tendsto_const_nhds
    · exact (tendsto_const_nhds.div_atTop Filter.tendsto_id).add tendsto_const_nhds
  rw [zero_add, zero_add, div_one] at hlim
  exact hlim.congr' (Filter.eventually_gt_atTop 0 |>.mono fun δ hδ => (h δ hδ).symm)

/-- **Exercise 2.6** (Tirole, p. 118; Answers, pp. 127-128). A dynamic perspective leads to a
greater
goodwill: for `0 ≤ δ < δ'`, every optimal `p̃₁` at `δ'` (a monopoly price at unit cost `c(δ')`) is
at
most every optimal one at `δ`; so the second-period price `p₂ = p̃₁` and the first-period price
`p₁ = xp̃₁` decrease with the discount factor. (Intuition: the cost of building goodwill is offset
more and more by its second-period benefit.) -/
theorem exercise_2_6 {F : ℝ → ℝ} {x c ct δ δ' p p' : ℝ} (hx : 0 < x) (hc : c < ct)
    (hδ : 0 ≤ δ) (hδδ : δ < δ') (hF1 : ∀ p, 0 < p → F p ≤ 1) (hF : StrictMonoOn F (Ioi 0))
    (h : IsMonopolyPrice (fun p => 1 - F p) (fun q => gwCost ct c δ * q) p)
    (h' : IsMonopolyPrice (fun p => 1 - F p) (fun q => gwCost ct c δ' * q) p') :
    p' ≤ p ∧ x * p' ≤ x * p :=
  claim_2_6_1_1_c hx (gwCost_strictAnti hc hδ (le_of_lt (hδ.trans_lt hδδ)) hδδ) hF1 hF h' h

/-- An instance of the hypotheses: with `F(θ) = 1 − e^{-θ}` (so `1 − F = e^{-θ}`, strictly
decreasing, at most `1`), the monopoly price at unit cost `γ ≥ 0` is `1 + γ`. -/
theorem gwExpInstance {γ : ℝ} (hγ : 0 ≤ γ) :
    IsMonopolyPrice (fun p => 1 - (1 - Real.exp (-p))) (fun q => γ * q) (1 + γ) ∧
      (∀ p, 0 < p → 1 - Real.exp (-p) ≤ 1) ∧ StrictMonoOn (fun p => 1 - Real.exp (-p)) (Ioi 0) := by
  refine ⟨⟨by linarith, fun p _ => ?_⟩, fun p _ => by linarith [Real.exp_pos (-p)],
    fun a _ b _ hab => by simp only; linarith [Real.exp_lt_exp.2 (neg_lt_neg hab)]⟩
  simp only [priceProfit, sub_sub_cancel]
  have h1 : p * Real.exp (-p) - γ * Real.exp (-p) = (p - γ) * Real.exp (-p) := by ring
  have h2 : (1 + γ) * Real.exp (-(1 + γ)) - γ * Real.exp (-(1 + γ)) = Real.exp (-(1 + γ)) := by
    ring
  rw [h1, h2]
  -- `(p − γ) e^{-p} ≤ e^{-(1+γ)}` from `1 + t ≤ eᵗ` with `t = p − 1 − γ`
  have := Real.add_one_le_exp (p - 1 - γ)
  have he : Real.exp (-(1 + γ)) = Real.exp (p - 1 - γ) * Real.exp (-p) := by
    rw [← Real.exp_add]; ring_nf
  rw [he]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

end TIO.ProductSelection
