/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOMonopoly.PricingExercises
import Mathlib.Analysis.Convex.Deriv

/-!
# Independent demands, dependent costs

Tirole, §1.1.2.2, pp. 71-72, with the Answers to Exercise 1.6, p. 89.

* Exercise 1.6 (peak-load pricing): off-peak demand `D₁` and peak demand `D₂ ≥ D₁`, unit cost
  `c`, capacity cost `γ`. `exercise_1_6_i`: if the separate optima satisfy
  `D₁(p₁*) ≤ D₂(p₂*)` ("off-peak demand small"), they are jointly optimal, with
  `MR₁ = c` and `MR₂ = c + γ` (`exercise_1_6_i_mr`); with `D₁ = λD₂` the off-peak price does not
  depend on `λ` and the condition is `λD₂(p₁*) ≤ D₂(p₂*)` (`exercise_1_6_i_lambda`).
  `exercise_1_6_ii`: when it fails, equal outputs `q̂` with `R₁'(q̂) + R₂'(q̂) = 2c + γ`,
  `R₁'(q̂) ≥ c`, `R₂'(q̂) ≤ c + γ` are optimal (concave revenues); `exercise_1_6_ii_ce`: the
  constant-elasticity solution `p₂ = (2c + γ)/((1 − 1/ε)(1 + (α₁/α₂)^{1/ε}))`, `p₁ < p₂`.
* Learning by doing: `claim_1_1_2_2_a` (second-period Lerner index equals the inverse
  elasticity), `claim_1_1_2_2_b` (first-period marginal revenue below marginal cost),
  `claim_1_1_2_2_c` (first-period price below the myopic monopoly price, for a strictly concave
  static profit).
-/

namespace TIO.Monopoly

open Set Real

/-- Tangent-line inequality for a function concave on `S` and differentiable at `x ∈ S`. -/
theorem concave_le_tangent {f : ℝ → ℝ} {S : Set ℝ} {x y f' : ℝ} (hf : ConcaveOn ℝ S f)
    (hx : x ∈ S) (hy : y ∈ S) (hd : HasDerivAt f f' x) : f y ≤ f x + f' * (y - x) := by
  rcases lt_trichotomy x y with h | h | h
  · have := hf.slope_le_of_hasDerivAt hx hy h hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    linarith
  · subst h; simp
  · have := hf.le_slope_of_hasDerivAt hy hx h hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    linarith

/-! ### Exercise 1.6 -/

/-- Peak-load profit at prices `(p₁, p₂)`: the capacity serves both periods and costs `γ` per
unit (Tirole, Exercise 1.6, p. 71). -/
noncomputable def peakProfit (D₁ D₂ : ℝ → ℝ) (c γ p₁ p₂ : ℝ) : ℝ :=
  (p₁ - c) * D₁ p₁ + (p₂ - c) * D₂ p₂ - γ * max (D₁ p₁) (D₂ p₂)

/-- **Exercise 1.6 (i)** (Tirole, p. 71; Answers, p. 89). If `p₁*` maximises `(p − c)D₁(p)`,
`p₂*` maximises `(p − c − γ)D₂(p)`, and the off-peak quantity does not exceed the peak quantity
(`D₁(p₁*) ≤ D₂(p₂*)`: "off-peak demand is small"), then `(p₁*, p₂*)` maximises the peak-load
profit (with nonnegative demands). -/
theorem exercise_1_6_i {D₁ D₂ : ℝ → ℝ} {c γ s₁ s₂ : ℝ} (hγ : 0 ≤ γ)
    (h₁ : ∀ p, (p - c) * D₁ p ≤ (s₁ - c) * D₁ s₁)
    (h₂ : ∀ p, (p - c - γ) * D₂ p ≤ (s₂ - c - γ) * D₂ s₂) (hsmall : D₁ s₁ ≤ D₂ s₂) :
    ∀ p₁ p₂, peakProfit D₁ D₂ c γ p₁ p₂ ≤ peakProfit D₁ D₂ c γ s₁ s₂ := by
  intro p₁ p₂
  unfold peakProfit
  rw [max_eq_right hsmall]
  have hm : D₂ p₂ ≤ max (D₁ p₁) (D₂ p₂) := le_max_right _ _
  have := h₁ p₁
  have := h₂ p₂
  nlinarith

/-- **Exercise 1.6 (i)**, marginal revenues (Tirole, Answers, p. 89). At such interior optima the
monopolist equates the marginal revenues to `c` and `c + γ`:
`p₁(1 − 1/ε₁) = c` and `p₂(1 − 1/ε₂) = c + γ`. -/
theorem exercise_1_6_i_mr {D₁ D₂ : ℝ → ℝ} {c γ s₁ s₂ d₁ d₂ : ℝ}
    (h₁ : IsMonopolyPrice D₁ (fun q => c * q) s₁)
    (h₂ : IsMonopolyPrice D₂ (fun q => (c + γ) * q) s₂)
    (hd₁ : HasDerivAt D₁ d₁ s₁) (hd₂ : HasDerivAt D₂ d₂ s₂) (hn₁ : d₁ < 0) (hn₂ : d₂ < 0)
    (hp₁ : 0 < D₁ s₁) (hp₂ : 0 < D₂ s₂) :
    s₁ * (1 - 1 / elasticity d₁ (D₁ s₁) s₁) = c ∧
      s₂ * (1 - 1 / elasticity d₂ (D₂ s₂) s₂) = c + γ := by
  have hc₁ : HasDerivAt (fun q => c * q) c (D₁ s₁) := by
    simpa using (hasDerivAt_id (D₁ s₁)).const_mul c
  have hc₂ : HasDerivAt (fun q => (c + γ) * q) (c + γ) (D₂ s₂) := by
    simpa using (hasDerivAt_id (D₂ s₂)).const_mul (c + γ)
  have e₁ := eq_1_1 h₁ hd₁ hc₁ hn₁ hp₁
  have e₂ := eq_1_1 h₂ hd₂ hc₂ hn₂ hp₂
  have hs₁ := h₁.1
  have hs₂ := h₂.1
  constructor
  · rw [← e₁]; field_simp; ring
  · rw [← e₂]; field_simp; ring

/-- **Exercise 1.6 (i)**, the meaning of "small" (Tirole, p. 71). With `D₁ = λD₂`, `λ > 0`, the
off-peak optimal price maximises `(p − c)D₂(p)`, independently of `λ`, so the condition of
`exercise_1_6_i` reads `λ D₂(p₁*) ≤ D₂(p₂*)`. -/
theorem exercise_1_6_i_lambda {D₂ : ℝ → ℝ} {c lam s₁ : ℝ} (hlam : 0 < lam) :
    (∀ p, (p - c) * (lam * D₂ p) ≤ (s₁ - c) * (lam * D₂ s₁)) ↔
      ∀ p, (p - c) * D₂ p ≤ (s₁ - c) * D₂ s₁ := by
  constructor
  · intro h p
    have := h p
    nlinarith
  · intro h p
    have := h p
    nlinarith

/-- The peak-load profit in quantities, `R₁(q₁) + R₂(q₂) − c(q₁ + q₂) − γ max(q₁, q₂)`
(Tirole, Answers, p. 89: "maximizing with respect to output instead of prices"). -/
noncomputable def peakQProfit (R₁ R₂ : ℝ → ℝ) (c γ q₁ q₂ : ℝ) : ℝ :=
  R₁ q₁ + R₂ q₂ - c * (q₁ + q₂) - γ * max q₁ q₂

/-- **Exercise 1.6 (ii)** (Tirole, p. 71; Answers, p. 89). When the capacity binds in both
periods, the optimum has equal outputs `q̂` with `R₁'(q̂) + R₂'(q̂) = 2c + γ` (in prices,
`p₁(1 − 1/ε₁) + p₂(1 − 1/ε₂) = 2c + γ`). Precisely: for revenues concave on `[0, ∞)`, if
`q̂ > 0` satisfies this equation with `c ≤ R₁'(q̂) ≤ c + γ` (equivalently both marginal revenues
lie in `[c, c + γ]`), then `(q̂, q̂)` maximises the profit over all nonnegative outputs. -/
theorem exercise_1_6_ii {R₁ R₂ : ℝ → ℝ} {c γ qh m₁ m₂ : ℝ}
    (hR₁ : ConcaveOn ℝ (Ici 0) R₁) (hR₂ : ConcaveOn ℝ (Ici 0) R₂) (hq : 0 < qh)
    (hd₁ : HasDerivAt R₁ m₁ qh) (hd₂ : HasDerivAt R₂ m₂ qh) (hsum : m₁ + m₂ = 2 * c + γ)
    (hlo : c ≤ m₁) (hhi : m₁ ≤ c + γ) :
    ∀ q₁ q₂, 0 ≤ q₁ → 0 ≤ q₂ → peakQProfit R₁ R₂ c γ q₁ q₂ ≤ peakQProfit R₁ R₂ c γ qh qh := by
  intro q₁ q₂ h₁ h₂
  have t₁ := concave_le_tangent hR₁ (mem_Ici.2 hq.le) (mem_Ici.2 h₁) hd₁
  have t₂ := concave_le_tangent hR₂ (mem_Ici.2 hq.le) (mem_Ici.2 h₂) hd₂
  unfold peakQProfit
  rw [max_self]
  have hγ : 0 ≤ γ := by linarith
  have hm₂ : c ≤ m₂ := by linarith
  have hm1 : q₁ ≤ max q₁ q₂ := le_max_left _ _
  have hm2 : q₂ ≤ max q₁ q₂ := le_max_right _ _
  -- weights w₁ = (m₁ − c)/γ, w₂ = (m₂ − c)/γ; max ≥ w₁q₁ + w₂q₂
  have key : (m₁ - c) * q₁ + (m₂ - c) * q₂ ≤ γ * max q₁ q₂ := by
    have a : (m₁ - c) * q₁ ≤ (m₁ - c) * max q₁ q₂ := mul_le_mul_of_nonneg_left hm1 (by linarith)
    have b : (m₂ - c) * q₂ ≤ (m₂ - c) * max q₁ q₂ :=
      mul_le_mul_of_nonneg_left hm2 (by linarith)
    nlinarith
  nlinarith

/-- **Exercise 1.6 (ii)**, constant elasticity (Tirole, Answers, p. 89). With `Dᵢ(p) = αᵢp^{-ε}`,
`ε > 1`, `0 < α₁ < α₂`, the binding solution has
`p₂ = (2c + γ)/((1 − 1/ε)(1 + (α₁/α₂)^{1/ε}))` and `p₁ = (α₁/α₂)^{1/ε} p₂ < p₂`; both periods
sell the same quantity, and these prices satisfy `p₁(1 − 1/ε) + p₂(1 − 1/ε) = 2c + γ`. -/
theorem exercise_1_6_ii_ce {ε α₁ α₂ c γ : ℝ} (hε : 1 < ε) (h₁ : 0 < α₁) (h₁₂ : α₁ < α₂)
    (hc : 0 < 2 * c + γ) :
    let k := (α₁ / α₂) ^ (1 / ε)
    let p₂ := (2 * c + γ) / ((1 - 1 / ε) * (1 + k))
    let p₁ := k * p₂
    α₁ * p₁ ^ (-ε) = α₂ * p₂ ^ (-ε) ∧ p₁ * (1 - 1 / ε) + p₂ * (1 - 1 / ε) = 2 * c + γ ∧
      p₁ < p₂ := by
  intro k p₂ p₁
  have hε0 : 0 < ε := by linarith
  have h₂ : 0 < α₂ := by linarith
  have hr : 0 < α₁ / α₂ := div_pos h₁ h₂
  have hε1 : ε - 1 ≠ 0 := by linarith
  have hk : 0 < k := rpow_pos_of_pos hr _
  have hk1 : k < 1 := by
    apply rpow_lt_one hr.le ((div_lt_one h₂).2 h₁₂) (by positivity)
  have hb : 0 < 1 - 1 / ε := by
    have : 1 / ε < 1 := by rw [div_lt_one hε0]; exact hε
    linarith
  have hp₂ : 0 < p₂ := div_pos hc (mul_pos hb (by linarith))
  refine ⟨?_, ?_, ?_⟩
  · change α₁ * (k * p₂) ^ (-ε) = α₂ * p₂ ^ (-ε)
    rw [mul_rpow hk.le hp₂.le]
    have hkε : k ^ (-ε) = α₂ / α₁ := by
      change ((α₁ / α₂) ^ (1 / ε)) ^ (-ε) = α₂ / α₁
      rw [← rpow_mul hr.le]
      have : 1 / ε * -ε = -1 := by field_simp
      rw [this, rpow_neg_one, inv_div]
    rw [hkε]
    field_simp
  · change k * p₂ * (1 - 1 / ε) + p₂ * (1 - 1 / ε) = 2 * c + γ
    have : p₂ * ((1 - 1 / ε) * (1 + k)) = 2 * c + γ := by
      change (2 * c + γ) / ((1 - 1 / ε) * (1 + k)) * ((1 - 1 / ε) * (1 + k)) = 2 * c + γ
      field_simp
    linarith
  · change k * p₂ < p₂
    nlinarith

/-- An instance of the hypotheses of `exercise_1_6_ii`: `R₁(q) = 2q − q²/2`,
`R₂(q) = 3q − q²/2`, `c = 1`, `γ = 1`, `q̂ = 1`: marginal revenues `1` and `2`, sum `3 = 2c + γ`,
with `c ≤ 1 ≤ c + γ`. -/
theorem exercise_1_6_ii_instance :
    ∀ q₁ q₂ : ℝ, 0 ≤ q₁ → 0 ≤ q₂ →
      peakQProfit (fun q => 2 * q - q ^ 2 / 2) (fun q => 3 * q - q ^ 2 / 2) 1 1 q₁ q₂ ≤
        peakQProfit (fun q => 2 * q - q ^ 2 / 2) (fun q => 3 * q - q ^ 2 / 2) 1 1 1 1 := by
  have hc : ∀ a : ℝ, ConcaveOn ℝ (Ici 0) (fun q => a * q - q ^ 2 / 2) := by
    intro a
    have h1 : ConcaveOn ℝ (Ici (0 : ℝ)) (fun q => a * q) :=
      (LinearMap.mulLeft ℝ a).concaveOn (convex_Ici 0)
    have h2 : ConvexOn ℝ (Ici (0 : ℝ)) (fun q : ℝ => q ^ 2 / 2) := by
      have := (convexOn_pow 2).smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      refine this.congr (fun x _ => ?_)
      simp only [smul_eq_mul]
      ring
    exact h1.sub h2
  have d : ∀ a : ℝ, HasDerivAt (fun q => a * q - q ^ 2 / 2) (a - 1) 1 := by
    intro a
    have := ((hasDerivAt_id (1 : ℝ)).const_mul a).sub ((hasDerivAt_pow 2 (1 : ℝ)).div_const 2)
    simp only [id] at this
    convert this using 1
    norm_num
  exact exercise_1_6_ii (hc 2) (hc 3) one_pos (d 2) (d 3) (by norm_num) (by norm_num)
    (by norm_num)

/-! ### Learning by doing (application, p. 72) -/

/-- The learning-by-doing profit `p₁D₁(p₁) − C₁(D₁(p₁)) + δ(p₂D₂(p₂) − C₂(D₂(p₂), D₁(p₁)))`
(Tirole, p. 72). -/
def lbdProfit (D₁ D₂ C₁ : ℝ → ℝ) (C₂ : ℝ → ℝ → ℝ) (δ p₁ p₂ : ℝ) : ℝ :=
  p₁ * D₁ p₁ - C₁ (D₁ p₁) + δ * (p₂ * D₂ p₂ - C₂ (D₂ p₂) (D₁ p₁))

/-- **Claim** (Tirole, p. 72). In the second period the learning monopolist equates marginal
revenue and marginal cost: the second-period Lerner index is the inverse elasticity. -/
theorem claim_1_1_2_2_a {D₁ D₂ C₁ : ℝ → ℝ} {C₂ : ℝ → ℝ → ℝ} {δ p₁ p₂ d₂ c₂ : ℝ} (hδ : 0 < δ)
    (hp₂ : 0 < p₂)
    (hopt : ∀ y, 0 < y → lbdProfit D₁ D₂ C₁ C₂ δ p₁ y ≤ lbdProfit D₁ D₂ C₁ C₂ δ p₁ p₂)
    (hD : HasDerivAt D₂ d₂ p₂) (hC : HasDerivAt (fun q => C₂ q (D₁ p₁)) c₂ (D₂ p₂))
    (hd : d₂ < 0) (hpos : 0 < D₂ p₂) :
    (p₂ - c₂) / p₂ = 1 / elasticity d₂ (D₂ p₂) p₂ := by
  have hm : IsMonopolyPrice D₂ (fun q => C₂ q (D₁ p₁)) p₂ := by
    refine ⟨hp₂, fun y hy => ?_⟩
    have := hopt y hy
    unfold lbdProfit at this
    unfold priceProfit
    have h2 : δ * (y * D₂ y - C₂ (D₂ y) (D₁ p₁)) ≤ δ * (p₂ * D₂ p₂ - C₂ (D₂ p₂) (D₁ p₁)) := by
      linarith
    exact le_of_mul_le_mul_left h2 hδ
  exact eq_1_1 hm hD hC hd hpos

/-- **Claim** (Tirole, p. 72). In the first period the marginal revenue `p₁ + D₁/D₁'` (with
respect to current output) is lower than the marginal cost: it equals
`C₁' + δ ∂C₂/∂q₁ < C₁'`. -/
theorem claim_1_1_2_2_b {D₁ D₂ C₁ : ℝ → ℝ} {C₂ : ℝ → ℝ → ℝ} {δ p₁ p₂ d₁ c₁ c₂₁ : ℝ}
    (hδ : 0 < δ) (hp₁ : 0 < p₁)
    (hopt : ∀ x, 0 < x → lbdProfit D₁ D₂ C₁ C₂ δ x p₂ ≤ lbdProfit D₁ D₂ C₁ C₂ δ p₁ p₂)
    (hD₁ : HasDerivAt D₁ d₁ p₁) (hC₁ : HasDerivAt C₁ c₁ (D₁ p₁))
    (hC₂ : HasDerivAt (fun x => C₂ (D₂ p₂) x) c₂₁ (D₁ p₁)) (hd : d₁ ≠ 0) (hlearn : c₂₁ < 0) :
    p₁ + D₁ p₁ / d₁ = c₁ + δ * c₂₁ ∧ p₁ + D₁ p₁ / d₁ < c₁ := by
  have hder : HasDerivAt (fun x => lbdProfit D₁ D₂ C₁ C₂ δ x p₂)
      ((D₁ p₁ + p₁ * d₁ - c₁ * d₁) + δ * -(c₂₁ * d₁)) p₁ := by
    have h1 := hasDerivAt_priceProfit hD₁ hC₁
    have h2 := ((hC₂.comp p₁ hD₁).neg.const_add (p₂ * D₂ p₂)).const_mul δ
    have := h1.add h2
    unfold lbdProfit
    refine this.congr_deriv (by ring)
  have hmax : IsLocalMax (fun x => lbdProfit D₁ D₂ C₁ C₂ δ x p₂) p₁ :=
    Filter.eventually_of_mem (Ioi_mem_nhds hp₁) (fun x hx => hopt x hx)
  have h0 := hmax.hasDerivAt_eq_zero hder
  have heq : p₁ + D₁ p₁ / d₁ = c₁ + δ * c₂₁ := by
    field_simp
    linarith
  refine ⟨heq, ?_⟩
  rw [heq]
  nlinarith

/-- **Claim** (Tirole, p. 72). The learning monopolist charges less in the first period than the
myopic monopoly price. Precisely, the derivative `S'` of the static profit `p₁D₁ − C₁(D₁)` is
positive at the optimum when demand slopes down; if `S'` is strictly decreasing, `p₁` is below
any myopic monopoly price `pˢ` (`S'(pˢ) = 0`). -/
theorem claim_1_1_2_2_c {D₁ D₂ C₁ : ℝ → ℝ} {C₂ : ℝ → ℝ → ℝ} {δ p₁ p₂ d₁ c₁ c₂₁ : ℝ}
    {S' : ℝ → ℝ} {ps : ℝ} (hδ : 0 < δ) (hp₁ : 0 < p₁)
    (hopt : ∀ x, 0 < x → lbdProfit D₁ D₂ C₁ C₂ δ x p₂ ≤ lbdProfit D₁ D₂ C₁ C₂ δ p₁ p₂)
    (hD₁ : HasDerivAt D₁ d₁ p₁) (hC₁ : HasDerivAt C₁ c₁ (D₁ p₁))
    (hC₂ : HasDerivAt (fun x => C₂ (D₂ p₂) x) c₂₁ (D₁ p₁)) (hd : d₁ < 0) (hlearn : c₂₁ < 0)
    (hS : ∀ x, HasDerivAt (priceProfit D₁ C₁) (S' x) x) (hS' : StrictAnti S')
    (hps : S' ps = 0) :
    0 < S' p₁ ∧ p₁ < ps := by
  have hder : HasDerivAt (fun x => lbdProfit D₁ D₂ C₁ C₂ δ x p₂)
      ((D₁ p₁ + p₁ * d₁ - c₁ * d₁) + δ * -(c₂₁ * d₁)) p₁ := by
    have h1 := hasDerivAt_priceProfit hD₁ hC₁
    have h2 := ((hC₂.comp p₁ hD₁).neg.const_add (p₂ * D₂ p₂)).const_mul δ
    have := h1.add h2
    unfold lbdProfit
    refine this.congr_deriv (by ring)
  have hmax : IsLocalMax (fun x => lbdProfit D₁ D₂ C₁ C₂ δ x p₂) p₁ :=
    Filter.eventually_of_mem (Ioi_mem_nhds hp₁) (fun x hx => hopt x hx)
  have h0 := hmax.hasDerivAt_eq_zero hder
  have hSp : S' p₁ = D₁ p₁ + p₁ * d₁ - c₁ * d₁ := (hS p₁).unique (hasDerivAt_priceProfit hD₁ hC₁)
  have hpos : 0 < S' p₁ := by
    rw [hSp]
    have : 0 < δ * (c₂₁ * d₁) := mul_pos hδ (mul_pos_of_neg_of_neg hlearn hd)
    linarith
  refine ⟨hpos, ?_⟩
  by_contra hle
  push Not at hle
  have := hS'.antitone hle
  linarith

end TIO.Monopoly
