/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOMonopoly.Pricing

/-!
# Leasing versus selling, the Coase problem in two periods, commitment, obsolescence

Tirole, §1.5.2.1-§1.5.2.4, pp. 81-87, and Exercise 1.10 with its answer, p. 90.

Two periods, no depreciation, the good obsolete after period 2, zero production cost, a common
discount factor `δ`, and the per-period (rental) demand `D(p) = 1 − p`; equivalently a
continuum of consumers with unit demands and per-period valuations uniform on `[0, 1]`.

* Leasing: `claim_1_5_2_1_a` (`p₁ = p₂ = 1/2`, `Πˡ = (1 + δ)/4`).
* Selling: `claim_1_5_2_1_b` (period 2: `q₂ = (1 − q₁)/2`, profit `(1 − q₁)²/4`,
  `p₂ = (1 − q₁)/2`), `claim_1_5_2_1_c` (`p₁ = (1 − q₁)(1 + δ/2)`; demand at `p₁` below the
  commitment demand; `p₁ > p₂`), `claim_1_5_2_1_d` (`q₁ = 2/(4 + δ)`,
  `p₁ = (2 + δ)²/(2(4 + δ)) < (1 + δ)/2`, `Πˢ < Πˡ`).
* The Coase problem: `claim_1_5_2_2_a` (residual demand `1/2 − p`, price `1/4`),
  `claim_1_5_2_2_b` (the consumer `1/2 + ε` prefers to wait iff `ε < δ/4`).
* Commitment and price protection: `claim_1_5_2_3_a` (announcing `p₁ = (1 + δ)/2`,
  `p₂ ≥ 1/2` yields `Πˡ`), `claim_1_5_2_3_b` (commitment does at least as well),
  `claim_1_5_2_3_c`, `claim_1_5_2_3_d` (money-back guarantee).
* Planned obsolescence, Exercise 1.10: `exercise_1_10_i` (commitment: `c₁'(x) = δc₂`),
  `exercise_1_10_envelope`, `exercise_1_10_ii` (no commitment:
  `c₁'(x) = δ(c₂ + p₂'(xq₁)xq₁) < δc₂`), `exercise_1_10_ii_lower` (durability below the
  cost-minimising level).
-/

namespace TIO.Monopoly

open Set

/-! ### Leasing (§1.5.2.1) -/

/-- The leasing profit `p₁(1 − p₁) + δp₂(1 − p₂)` (Tirole, p. 81). -/
def leaseProfit (δ p₁ p₂ : ℝ) : ℝ := p₁ * (1 - p₁) + δ * (p₂ * (1 - p₂))

/-- **Claim** (Tirole, §1.5.2.1, p. 81). A leasing monopolist charges `p₁ = p₂ = 1/2`, rents
`1/2` in each period (producing `q₁ = 1/2`, `q₂ = 0`), and earns `Πˡ = (1 + δ)/4`. -/
theorem claim_1_5_2_1_a {δ : ℝ} (hδ : 0 ≤ δ) :
    (∀ p₁ p₂, leaseProfit δ p₁ p₂ ≤ leaseProfit δ (1 / 2) (1 / 2)) ∧
      leaseProfit δ (1 / 2) (1 / 2) = (1 + δ) / 4 := by
  refine ⟨fun p₁ p₂ => ?_, by unfold leaseProfit; ring⟩
  unfold leaseProfit
  nlinarith [sq_nonneg (p₁ - 1 / 2), sq_nonneg (p₂ - 1 / 2), mul_nonneg hδ (sq_nonneg (p₂ - 1 / 2))]

/-! ### Selling (§1.5.2.1) -/

/-- **Claim** (Tirole, §1.5.2.1, p. 81). Having sold `q₁`, the monopolist chooses `q₂` to
maximise `q₂(1 − q₁ − q₂)`: `q₂ = (1 − q₁)/2`, with period-2 profit `(1 − q₁)²/4` and price
`p₂ = 1 − q₁ − q₂ = (1 − q₁)/2`. -/
theorem claim_1_5_2_1_b (q₁ : ℝ) :
    (∀ q₂, q₂ * (1 - q₁ - q₂) ≤ (1 - q₁) / 2 * (1 - q₁ - (1 - q₁) / 2)) ∧
      (1 - q₁) / 2 * (1 - q₁ - (1 - q₁) / 2) = (1 - q₁) ^ 2 / 4 ∧
      1 - q₁ - (1 - q₁) / 2 = (1 - q₁) / 2 := by
  refine ⟨fun q₂ => ?_, by ring, by ring⟩
  nlinarith [sq_nonneg (q₂ - (1 - q₁) / 2)]

/-- **Claim** (Tirole, §1.5.2.1, pp. 81-82). With rational expectations `p₂ᵃ = p₂ = (1 − q₁)/2`,
the first-period price is `p₁ = (1 − q₁) + δp₂ = (1 − q₁)(1 + δ/2)`. The quantity demanded at
any price `p₁ > 0` is lower than under commitment not to produce in period 2
(`p₁ = (1 − q₁)(1 + δ)`), and the first-period price exceeds the second-period one. -/
theorem claim_1_5_2_1_c {δ q₁ p₁ : ℝ} (hδ : 0 < δ) (hp : 0 < p₁) (hq : q₁ < 1) :
    (1 - q₁) + δ * ((1 - q₁) / 2) = (1 - q₁) * (1 + δ / 2) ∧
      1 - p₁ / (1 + δ / 2) < 1 - p₁ / (1 + δ) ∧
      (1 - q₁) / 2 < (1 - q₁) * (1 + δ / 2) := by
  refine ⟨by ring, ?_, by nlinarith⟩
  have : p₁ / (1 + δ) < p₁ / (1 + δ / 2) :=
    div_lt_div_of_pos_left hp (by linarith) (by linarith)
  linarith

/-- The selling profit as a function of the first-period output (Tirole, p. 82):
`q₁(1 − q₁)(1 + δ/2) + δ(1 − q₁)²/4`. -/
noncomputable def sellProfit (δ q₁ : ℝ) : ℝ := q₁ * (1 - q₁) * (1 + δ / 2) + δ * ((1 - q₁) ^ 2 / 4)

/-- **Claim** (Tirole, §1.5.2.1, p. 82, "left to the reader"). The selling monopolist chooses
`q₁ = 2/(4 + δ)`; the first-period price is `p₁ = (2 + δ)²/(2(4 + δ))`, below `(1 + δ)/2`, and the
profit `Πˢ = (2 + δ)²/(4(4 + δ))` is below the leasing profit `Πˡ = (1 + δ)/4` (for `δ > 0`). -/
theorem claim_1_5_2_1_d {δ : ℝ} (hδ : 0 < δ) :
    (∀ q₁, sellProfit δ q₁ ≤ sellProfit δ (2 / (4 + δ))) ∧
      (1 - 2 / (4 + δ)) * (1 + δ / 2) = (2 + δ) ^ 2 / (2 * (4 + δ)) ∧
      (2 + δ) ^ 2 / (2 * (4 + δ)) < (1 + δ) / 2 ∧
      sellProfit δ (2 / (4 + δ)) = (2 + δ) ^ 2 / (4 * (4 + δ)) ∧
      sellProfit δ (2 / (4 + δ)) < (1 + δ) / 4 := by
  have h4 : 0 < 4 + δ := by linarith
  have hval : sellProfit δ (2 / (4 + δ)) = (2 + δ) ^ 2 / (4 * (4 + δ)) := by
    unfold sellProfit; field_simp; ring
  refine ⟨fun q₁ => ?_, by field_simp; ring, ?_, hval, ?_⟩
  · rw [hval]
    unfold sellProfit
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((4 + δ) * q₁ - 2), sq_nonneg q₁]
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · rw [hval, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith

/-! ### The Coase problem (§1.5.2.2) -/

/-- **Claim** (Tirole, §1.5.2.2, p. 82). If the consumers with per-period willingness to pay
above `1/2` have bought, the residual demand is `1/2 − p`, and the monopolist lowers his price
to `1/4`. -/
theorem claim_1_5_2_2_a : ∀ p : ℝ, p * (1 / 2 - p) ≤ (1 / 4) * (1 / 2 - 1 / 4) := by
  intro p
  nlinarith [sq_nonneg (p - 1 / 4)]

/-- **Claim** (Tirole, §1.5.2.2, p. 82). A consumer with per-period willingness to pay
`1/2 + ε` enjoys `ε(1 + δ)` by buying at `(1 + δ)/2` and `δ(1/4 + ε)` by waiting for the price
`1/4`; waiting is strictly better iff `ε < δ/4` ("ε small"). -/
theorem claim_1_5_2_2_b {δ ε : ℝ} :
    (1 / 2 + ε) * (1 + δ) - (1 + δ) / 2 = ε * (1 + δ) ∧
      δ * (1 / 2 + ε - 1 / 4) = δ * (1 / 4 + ε) ∧
      (ε * (1 + δ) < δ * (1 / 4 + ε) ↔ ε < δ / 4) := by
  refine ⟨by ring, by ring, ?_⟩
  constructor <;> intro h <;> linarith

/-! ### Commitment (§1.5.2.3) -/

/-- The surplus of a consumer with per-period valuation `v`: buying in period 1 at `p₁` gives
`(1 + δ)v − p₁`; buying in period 2 at `p₂` gives `δ(v − p₂)`; not buying gives `0`. -/
def buyFirst (δ v p₁ : ℝ) : ℝ := (1 + δ) * v - p₁

/-- **Claim** (Tirole, §1.5.2.3, p. 84). If the monopolist commits to `p₁ = (1 + δ)/2` and
`p₂ ≥ 1/2`, every consumer with `v ≥ 1/2` prefers buying in period 1 to waiting and to not
buying, every consumer with `v < 1/2` prefers not buying; so `q₁ = 1/2`, `q₂ = 0`, and the
profit `p₁q₁ = (1 + δ)/4 = Πˡ`. -/
theorem claim_1_5_2_3_a {δ p₂ : ℝ} (hδ : 0 ≤ δ) (hp₂ : 1 / 2 ≤ p₂) :
    (∀ v, 1 / 2 ≤ v → 0 ≤ buyFirst δ v ((1 + δ) / 2) ∧ δ * (v - p₂) ≤ buyFirst δ v ((1 + δ) / 2))
      ∧ (∀ v, v < 1 / 2 → buyFirst δ v ((1 + δ) / 2) < 0 ∧ δ * (v - p₂) ≤ 0) ∧
      (1 + δ) / 2 * (1 / 2) = (1 + δ) / 4 := by
  refine ⟨fun v hv => ⟨?_, ?_⟩, fun v hv => ⟨?_, ?_⟩, by ring⟩
  · unfold buyFirst; nlinarith
  · unfold buyFirst; nlinarith
  · unfold buyFirst; nlinarith
  · nlinarith

/-- **Claim** (Tirole, §1.5.2.3, p. 84). An agent who can commit does at least as well as one
who cannot: here the commitment profit `Πˡ = (1 + δ)/4` is at least the no-commitment profit
`Πˢ`, strictly when `δ > 0`. -/
theorem claim_1_5_2_3_b {δ : ℝ} (hδ : 0 < δ) : sellProfit δ (2 / (4 + δ)) < (1 + δ) / 4 :=
  (claim_1_5_2_1_d hδ).2.2.2.2

/-- **Claim** (Tirole, §1.5.2.3, p. 85), the money-back guarantee. With `p₁ = (1 + δ)pᵐ` and a
reimbursement of `pᵐ − p₂` if `p₂ < pᵐ`, consumers effectively pay
`(1 + δ)pᵐ − δ(pᵐ − p₂) = pᵐ + δp₂`. -/
theorem claim_1_5_2_3_c (δ pm p₂ : ℝ) : (1 + δ) * pm - δ * (pm - p₂) = pm + δ * p₂ := by ring

/-- **Claim** (Tirole, §1.5.2.3, p. 85). Under the money-back guarantee (`pᵐ = 1/2`, `q₁ = 1/2`
sold), the second-period profit, sales `max(1/2 − p₂, 0)` to the residual consumers minus the
refunds `(1/2)(1/2 − p₂)` owed when `p₂ < 1/2`, is maximised by `p₂ = pᵐ` (not producing), and
every price below `pᵐ` does strictly worse: the monopolist is de facto committed. -/
theorem claim_1_5_2_3_d :
    ∀ p₂ : ℝ, 0 ≤ p₂ →
      p₂ * max (1 / 2 - p₂) 0 - 1 / 2 * max (1 / 2 - p₂) 0 ≤
        (1 / 2) * max (1 / 2 - 1 / 2) 0 - 1 / 2 * max (1 / 2 - 1 / 2) 0 ∧
      (p₂ < 1 / 2 → p₂ * max (1 / 2 - p₂) 0 - 1 / 2 * max (1 / 2 - p₂) 0 < 0) := by
  intro p₂ _
  refine ⟨?_, fun h => ?_⟩
  · simp only [sub_self, max_self, mul_zero]
    rcases le_or_gt p₂ (1 / 2) with h | h
    · rw [max_eq_left (by linarith)]; nlinarith
    · rw [max_eq_right (by linarith)]; simp
  · rw [max_eq_left (by linarith)]
    nlinarith

/-! ### Planned obsolescence: Exercise 1.10 -/

/-- The two-period profit under commitment (equivalently leasing), as a function of the
first-period output `q₁`, the second-period stock `Q₂ = xq₁ + q₂` and the durability `x`:
`q₁P(q₁) + δQ₂P(Q₂) − c₁(x)q₁ − δc₂(Q₂ − xq₁)` (Tirole, Exercise 1.10, p. 87). -/
def obsCommitProfit (P c₁ : ℝ → ℝ) (c₂ δ q₁ Q₂ x : ℝ) : ℝ :=
  q₁ * P q₁ + δ * (Q₂ * P Q₂) - c₁ x * q₁ - δ * c₂ * (Q₂ - x * q₁)

/-- **Exercise 1.10 (i)** (Tirole, p. 87; Answers, p. 90). If the monopolist can commit, he
chooses the cost-minimising durability: at an optimum with `q₁ > 0`, interior durability
`x ∈ (0, 1)` and positive new production `Q₂ − xq₁ > 0`, `c₁'(x) = δc₂`. -/
theorem exercise_1_10_i {P c₁ : ℝ → ℝ} {c₂ δ q₁ Q₂ x c₁' : ℝ} (hq₁ : 0 < q₁)
    (hx : x ∈ Ioo 0 1) (hnew : 0 < Q₂ - x * q₁)
    (hopt : ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ Q₂ - y * q₁ →
      obsCommitProfit P c₁ c₂ δ q₁ Q₂ y ≤ obsCommitProfit P c₁ c₂ δ q₁ Q₂ x)
    (hc : HasDerivAt c₁ c₁' x) : c₁' = δ * c₂ := by
  have hd : HasDerivAt (fun y => obsCommitProfit P c₁ c₂ δ q₁ Q₂ y)
      (-(c₁' * q₁) + δ * c₂ * q₁) x := by
    have h := ((hc.mul_const q₁).neg.add
      (((hasDerivAt_id x).mul_const q₁).const_mul (δ * c₂)))
    refine ((h.const_add (q₁ * P q₁ + δ * (Q₂ * P Q₂) - δ * c₂ * Q₂)).congr_deriv
      (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall (fun y => ?_))
    simp only [obsCommitProfit, Pi.add_apply, Pi.neg_apply, id]
    ring
  have hcont : ContinuousAt (fun y => Q₂ - y * q₁) x := by fun_prop
  have h1 : ∀ᶠ y in nhds x, y ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhds hx.1 hx.2
  have hev : ∀ᶠ y in nhds x, y ∈ Ioo (0 : ℝ) 1 ∧ 0 < Q₂ - y * q₁ :=
    h1.and (hcont.eventually (Ioi_mem_nhds hnew))
  have hmax : IsLocalMax (fun y => obsCommitProfit P c₁ c₂ δ q₁ Q₂ y) x :=
    hev.mono (fun y hy => hopt y hy.1 hy.2.le)
  have h0 := hmax.hasDerivAt_eq_zero hd
  have : (c₁' - δ * c₂) * q₁ = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

/-- **Exercise 1.10 (ii)**, the envelope step (Tirole, Answers, p. 90). The second-period profit
`π₂(s) = (p₂(s) − c₂)(D(p₂(s)) − s)` given the stock `s` still around, where `p₂(s)` is an
interior optimal second-period price, has derivative `π₂'(s) = −(p₂(s) − c₂)`. -/
theorem exercise_1_10_envelope {D p₂ : ℝ → ℝ} {c₂ s D' p₂' : ℝ}
    (hopt : ∀ p, (p - c₂) * (D p - s) ≤ (p₂ s - c₂) * (D (p₂ s) - s))
    (hD : HasDerivAt D D' (p₂ s)) (hp : HasDerivAt p₂ p₂' s) :
    HasDerivAt (fun z => (p₂ z - c₂) * (D (p₂ z) - z)) (-(p₂ s - c₂)) s := by
  have hfoc : (D (p₂ s) - s) + (p₂ s - c₂) * D' = 0 := by
    have hd : HasDerivAt (fun p => (p - c₂) * (D p - s)) ((D (p₂ s) - s) + (p₂ s - c₂) * D')
        (p₂ s) := by
      have h := ((hasDerivAt_id (p₂ s)).sub_const c₂).mul (hD.sub_const s)
      refine h.congr_deriv ?_
      simp only [id]
      ring
    exact (IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hopt) hd)
  have h := (hp.sub_const c₂).mul ((hD.comp s hp).sub (hasDerivAt_id s))
  refine h.congr_deriv ?_
  simp only [Pi.sub_apply, Function.comp_apply, id]
  linear_combination p₂' * hfoc

/-- **Exercise 1.10 (ii)** (Tirole, p. 87; Answers, p. 90). Without commitment, consumers pay
in period 1 the rental `P(q₁)` plus the discounted resale value `δp₂(xq₁)x` of the surviving
fraction, and the monopolist maximises
`q₁[P(q₁) + δp₂(xq₁)x − c₁(x)] + δπ₂(xq₁)` in `x`. At an interior optimum,
`c₁'(x) = δ(c₂ + p₂'(xq₁)xq₁)`, which is below `δc₂` when `p₂' < 0` and `xq₁ > 0`. -/
theorem exercise_1_10_ii {P c₁ D p₂ : ℝ → ℝ} {c₂ δ q₁ x c₁' D' p₂' : ℝ} (hq₁ : 0 < q₁)
    (hx : x ∈ Ioo 0 1)
    (hopt : ∀ y ∈ Ioo (0 : ℝ) 1,
      q₁ * (P q₁ + δ * p₂ (y * q₁) * y - c₁ y) +
          δ * ((p₂ (y * q₁) - c₂) * (D (p₂ (y * q₁)) - y * q₁)) ≤
        q₁ * (P q₁ + δ * p₂ (x * q₁) * x - c₁ x) +
          δ * ((p₂ (x * q₁) - c₂) * (D (p₂ (x * q₁)) - x * q₁)))
    (h2 : ∀ p, (p - c₂) * (D p - x * q₁) ≤ (p₂ (x * q₁) - c₂) * (D (p₂ (x * q₁)) - x * q₁))
    (hc : HasDerivAt c₁ c₁' x) (hD : HasDerivAt D D' (p₂ (x * q₁)))
    (hp : HasDerivAt p₂ p₂' (x * q₁)) :
    c₁' = δ * (c₂ + p₂' * (x * q₁)) ∧ (p₂' < 0 → c₁' < δ * c₂ ∨ δ ≤ 0) := by
  have henv := exercise_1_10_envelope h2 hD hp
  have hxq : HasDerivAt (fun y => y * q₁) q₁ x := by
    simpa using (hasDerivAt_id x).mul_const q₁
  have hp' : HasDerivAt (fun y => p₂ (y * q₁)) (p₂' * q₁) x := hp.comp x hxq
  have hpi : HasDerivAt (fun y => (p₂ (y * q₁) - c₂) * (D (p₂ (y * q₁)) - y * q₁))
      (-(p₂ (x * q₁) - c₂) * q₁) x := by
    have := henv.comp x hxq
    exact this
  have hres : HasDerivAt (fun y => p₂ (y * q₁) * y) (p₂' * q₁ * x + p₂ (x * q₁)) x := by
    have := hp'.mul (hasDerivAt_id x)
    simp only [id, mul_one] at this
    exact this
  have hG := ((((hres.const_mul δ).const_add (P q₁)).sub hc).const_mul q₁).add (hpi.const_mul δ)
  have hmax : IsLocalMax (fun y => q₁ * (P q₁ + δ * p₂ (y * q₁) * y - c₁ y) +
      δ * ((p₂ (y * q₁) - c₂) * (D (p₂ (y * q₁)) - y * q₁))) x :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) (fun y hy => hopt y hy)
  have hG' : HasDerivAt (fun y => q₁ * (P q₁ + δ * p₂ (y * q₁) * y - c₁ y) +
      δ * ((p₂ (y * q₁) - c₂) * (D (p₂ (y * q₁)) - y * q₁)))
      (q₁ * (δ * (p₂' * q₁ * x + p₂ (x * q₁)) - c₁') + δ * (-(p₂ (x * q₁) - c₂) * q₁)) x := by
    refine (hG.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    · ring
    · simp only [Pi.add_apply, Pi.sub_apply]
      ring
  have h0 := hmax.hasDerivAt_eq_zero hG'
  have heq : c₁' = δ * (c₂ + p₂' * (x * q₁)) := by
    have : q₁ * (δ * (c₂ + p₂' * (x * q₁)) - c₁') = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  refine ⟨heq, fun hneg => ?_⟩
  rcases le_or_gt δ 0 with hδ | hδ
  · exact Or.inr hδ
  · left
    rw [heq]
    have : p₂' * (x * q₁) < 0 := mul_neg_of_neg_of_pos hneg (mul_pos hx.1 hq₁)
    nlinarith

/-- **Exercise 1.10 (ii)**, "durability is suboptimal" (Tirole, p. 87). With `c₁'` strictly
increasing (`c₁'' > 0`), the no-commitment durability `xⁿ` (with `c₁'(xⁿ) < δc₂`) is strictly
below the cost-minimising durability `xᶜ` (`c₁'(xᶜ) = δc₂`). -/
theorem exercise_1_10_ii_lower {c₁' : ℝ → ℝ} {δ c₂ xn xc : ℝ} (hmono : StrictMono c₁')
    (hn : c₁' xn < δ * c₂) (hc : c₁' xc = δ * c₂) : xn < xc := by
  by_contra h
  push Not at h
  have := hmono.monotone h
  linarith

end TIO.Monopoly
