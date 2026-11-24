/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOVerticalControl.SufficientRestraints
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Input substitution

Tirole, §4.2.2 Example 3, pp. 179-181, Exercise 4.5 and its Answer, p. 200.

**Model.** The downstream unit produces `q = f(x, x')` from the manufacturer's good `x` (unit
cost `c`) and a second input `x'` produced competitively at cost `c'`; `f` is homogeneous of
degree 1 on the non-negative orthant (`IsHomOne`); `P = D⁻¹` is the inverse demand. The
integrated profit is `P(f(x, x'))f(x, x') − cx − c'x'` (`isProfit`, `IsISIntegrated`). An
`ISContract` specifies a fee `A`, input prices `p_w`, `p'_w` (with `p'_w = c'` unless the second
input is tied), a royalty per unit of final output and the allowed final prices (RPM). A
downstream monopolist chooses inputs (`IsISDownstreamChoice`); a competitive downstream
industry minimises cost and prices at unit cost (`IsISCompetitive`). `is_bridge` relates the
profit to `aggregateProfit` of `DoubleMarginalization` when only the first input matters.

**Results.**
* `is_downstreamChoice_costMin`, `is_integrated_costMin`, `is_costMin_revealed`,
  `is_costMin_scale`: every choice is cost-minimising; revealed preference; CRS scaling.
* `claim_4_2_2_r` (weak, general), `claim_4_2_2_r_strict` (differentiable `f`),
  `claim_4_2_2_r_cobbDouglas`: linear pricing `p_w > c`, `p'_w = c'` distorts the input ratio
  toward `x'`; `claim_4_2_2_r_fixedProportions`: no distortion with fixed proportions.
* `claim_4_2_2_s`, `claim_4_2_2_s_price`: the franchise fee `p_w = c`, `A = Πᵐ` is sufficient,
  the input mix is efficient and output is higher (price lower) than under linear pricing.
* `eq_4_1`, `eq_4_2`, `eq_4_3`, `claim_4_2_2_t`, `footnote_4_17`: tie-in with RPM.
* `footnote_4_16`, `footnote_4_16_rays`, `footnote_4_16_cobbDouglas`: degree-0 partials, rays,
  the Cobb-Douglas ratio; `footnote_4_18`: unit cost independent of scale.
* `claim_4_2_2_u`, `claim_4_2_2_v`, `claim_4_2_2_w`, `footnote_4_19`: competitive downstream.
* `exercise_4_5_i_presentValue`, `exercise_4_5_i`, `exercise_4_5_ii`,
  `exercise_4_5_ii_remedy`, `exercise_4_5_iii`, `exercise_4_5_iii_shape`: durable goods and
  maintenance.
* `is_instance`: the Cobb-Douglas `f = 2√(xx')`, `P(q) = 1 − q`, `c = c' = 1/4`, `p_w = 1`.
* `claim_4_2_2_n_example3`, `claim_4_2_2_n_example3_instance`: welfare (p. 177, "the same
  conclusion holds for example 3"): consumer surplus `∫_{P(q)}^∞ D` plus profit (`isWelfare`)
  is weakly higher at the integrated outcome than under linear pricing.

**Departures.** "Substitutes toward the second input" is proved as a weak inequality of input
ratios by revealed preference under CRS and monotonicity; strictly with a differentiable
`f(·, 1)`; and exactly for Cobb-Douglas. "Solutions to (4.2) are rays" needs strict concavity of
`f(·, 1)` (strict quasiconcavity). Welfare under the franchise fee is proved as higher output,
lower price and (weakly) higher consumer surplus and welfare. Exercise 4.5 uses minimisation
over `x' > 0` for the first-order conditions.
-/

namespace TIO.VerticalControl

open Filter Topology

/-! ### The model (§4.2.2 Example 3, p. 179) -/

/-- The vertically integrated profit `P(f(x, x'))f(x, x') − cx − c'x'` (Tirole, §4.2.2,
p. 179). -/
def isProfit (P : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (c c' x x' : ℝ) : ℝ :=
  P (f x x') * f x x' - c * x - c' * x'

/-- `(xᵐ, x'ᵐ)` are the integrated (optimal) inputs: they maximise `isProfit` over the
non-negative orthant (Tirole, p. 179, `Πᵐ`). -/
def IsISIntegrated (P : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (c c' x x' : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ x' ∧ ∀ y y', 0 ≤ y → 0 ≤ y' → isProfit P f c c' y y' ≤ isProfit P f c c' x x'

/-- `f` is homogeneous of degree 1 (constant returns to scale) on the non-negative orthant
(Tirole, p. 179). -/
def IsHomOne (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ t x x', 0 < t → 0 ≤ x → 0 ≤ x' → f (t * x) (t * x') = t * f x x'

/-- `(x, x')` minimises the cost `wx + w'x'` of producing `q` (Tirole, p. 180). -/
def IsCostMin (f : ℝ → ℝ → ℝ) (w w' q x x' : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ x' ∧ f x x' = q ∧
    ∀ y y', 0 ≤ y → 0 ≤ y' → f y y' = q → w * x + w' * x' ≤ w * y + w' * y'

/-- A contract in the input-substitution model (Tirole, pp. 179-181): a fee `A`, the price `p_w`
of the manufacturer's input, the price `p'_w` of the second input (`c'` unless it is tied), a
royalty per unit of final output and the allowed final prices. -/
structure ISContract where
  /-- The franchise fee. -/
  A : ℝ
  /-- The price of the manufacturer's input. -/
  pw : ℝ
  /-- The price of the second input. -/
  pw' : ℝ
  /-- The royalty per unit of final output. -/
  royalty : ℝ
  /-- The allowed final prices. -/
  prices : Set ℝ

/-- The downstream profit `P(f)f − p_w x − p'_w x' − ρf − A`. -/
def isDownstreamProfit (P : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (K : ISContract) (x x' : ℝ) : ℝ :=
  P (f x x') * f x x' - K.pw * x - K.pw' * x' - K.royalty * f x x' - K.A

/-- The manufacturer's profit `A + ρf + (p_w − c)x + (p'_w − c')x'` (the last term is zero
unless the second input is tied). -/
def isUpstreamProfit (c c' : ℝ) (f : ℝ → ℝ → ℝ) (K : ISContract) (x x' : ℝ) : ℝ :=
  K.A + K.royalty * f x x' + (K.pw - c) * x + (K.pw' - c') * x'

/-- `(x, x')` is the downstream monopolist's choice under `K` (Tirole, p. 179). -/
def IsISDownstreamChoice (P : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (K : ISContract) (x x' : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ x' ∧ P (f x x') ∈ K.prices ∧ ∀ y y', 0 ≤ y → 0 ≤ y' → P (f y y') ∈ K.prices →
    isDownstreamProfit P f K y y' ≤ isDownstreamProfit P f K x x'

/-- A class of contracts is sufficient with a downstream monopolist: under one of them the
downstream unit chooses `(x, x')`, accepts, and the manufacturer gets `Πᵐ`. -/
def IsISSufficient (P : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (c c' : ℝ) (𝒦 : Set ISContract) : Prop :=
  ∃ K ∈ 𝒦, ∃ x x', IsISDownstreamChoice P f K x x' ∧ 0 ≤ isDownstreamProfit P f K x x' ∧
    ∀ y y', 0 ≤ y → 0 ≤ y' → isProfit P f c c' y y' ≤ isUpstreamProfit c c' f K x x'

/-- A competitive downstream outcome under `K` (Tirole, p. 181): inputs minimise cost at the
prices `p_w`, `p'_w` and the final price equals unit cost plus royalty (zero operating profit). -/
def IsISCompetitive (P : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (K : ISContract) (x x' : ℝ) : Prop :=
  P (f x x') ∈ K.prices ∧ IsCostMin f K.pw K.pw' (f x x') x x' ∧
    isDownstreamProfit P f K x x' + K.A = 0

/-- A class of contracts is sufficient with a competitive downstream industry. -/
def IsISCompSufficient (P : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (c c' : ℝ) (𝒦 : Set ISContract) : Prop :=
  ∃ K ∈ 𝒦, ∃ x x', IsISCompetitive P f K x x' ∧ 0 ≤ isDownstreamProfit P f K x x' ∧
    ∀ y y', 0 ≤ y → 0 ≤ y' → isProfit P f c c' y y' ≤ isUpstreamProfit c c' f K x x'

/-- Linear pricing: `p_w` for the manufacturer's good, the second input at cost `c'`. -/
def isLinear (c' pw : ℝ) : ISContract := ⟨0, pw, c', 0, Set.univ⟩

/-- The franchise fee `A` with wholesale price `p_w` (second input at cost). -/
def isFranchise (c' A pw : ℝ) : ISContract := ⟨A, pw, c', 0, Set.univ⟩

/-- Franchise contracts (Tirole, p. 180). -/
def isFranchiseClass (c' : ℝ) : Set ISContract := {K | ∃ A pw, K = isFranchise c' A pw}

/-- Tie-in at prices `p_w`, `p'_w` with RPM at `p₀` (Tirole, p. 180, Figure 4.8). -/
def isTieRPM (pw pw' p0 : ℝ) : ISContract := ⟨0, pw, pw', 0, {p0}⟩

/-- Tie-ins with RPM. -/
def isTieRPMClass : Set ISContract := {K | ∃ pw pw' p0, K = isTieRPM pw pw' p0}

/-- Tie-in at prices `p_w`, `p'_w` without RPM (Tirole, p. 181). -/
def isTie (pw pw' : ℝ) : ISContract := ⟨0, pw, pw', 0, Set.univ⟩

/-- Tie-ins without RPM. -/
def isTieClass : Set ISContract := {K | ∃ pw pw', K = isTie pw pw'}

/-- Wholesale price `p_w` plus a royalty `ρ` per unit of final output (Tirole, p. 181). -/
def isRoyalty (c' pw ρ : ℝ) : ISContract := ⟨0, pw, c', ρ, Set.univ⟩

/-- Royalty contracts. -/
def isRoyaltyClass (c' : ℝ) : Set ISContract := {K | ∃ pw ρ, K = isRoyalty c' pw ρ}

/-- The Cobb-Douglas technology `k x^α (x')^{1−α}` (Tirole, fn 16, p. 180). -/
noncomputable def cobbDouglas (k α : ℝ) : ℝ → ℝ → ℝ := fun x x' => k * x ^ α * x' ^ (1 - α)

/-! ### Basic facts -/

/-- Downstream plus upstream profit is the integrated profit: the downstream unit ignores the
manufacturer's margin `(p_w − c)x` (Tirole, p. 179). -/
theorem is_downstream_add_upstream (P : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (c c' : ℝ) (K : ISContract)
    (x x' : ℝ) :
    isDownstreamProfit P f K x x' + isUpstreamProfit c c' f K x x' = isProfit P f c c' x x' := by
  unfold isDownstreamProfit isUpstreamProfit isProfit
  ring

/-- Bridge to `DoubleMarginalization`: when output is the first input, `f(x, x') = x`, and
`D(P(x)) = x`, the integrated profit is `aggregateProfit c D (P x)` less the cost of `x'`. -/
theorem is_bridge (P D : ℝ → ℝ) (c c' x x' : ℝ) (hDP : D (P x) = x) :
    isProfit P (fun y _ => y) c c' x x' = aggregateProfit c D (P x) - c' * x' := by
  unfold isProfit aggregateProfit
  rw [hDP]
  ring

/-- A homogeneous technology has `f(0, 0) = 0`. -/
theorem isHomOne_zero {f : ℝ → ℝ → ℝ} (hf : IsHomOne f) : f 0 0 = 0 := by
  have h := hf 2 0 0 two_pos le_rfl le_rfl
  rw [mul_zero] at h
  linarith

/-- The downstream unit's choice minimises the cost of its output at the prices `p_w`, `p'_w`
(Tirole, p. 180: "the downstream unit minimizes cost over the two inputs"). -/
theorem is_downstreamChoice_costMin {P : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {K : ISContract} {x x' : ℝ}
    (h : IsISDownstreamChoice P f K x x') : IsCostMin f K.pw K.pw' (f x x') x x' := by
  obtain ⟨hx, hx', hp, hmax⟩ := h
  refine ⟨hx, hx', rfl, fun y y' hy hy' hq => ?_⟩
  have h1 := hmax y y' hy hy' (by rw [hq]; exact hp)
  rw [isDownstreamProfit, isDownstreamProfit, hq] at h1
  linarith

/-- The integrated inputs minimise the cost of `qᵐ` at the true costs `c`, `c'`. -/
theorem is_integrated_costMin {P : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {c c' x x' : ℝ}
    (h : IsISIntegrated P f c c' x x') : IsCostMin f c c' (f x x') x x' := by
  obtain ⟨hx, hx', hmax⟩ := h
  refine ⟨hx, hx', rfl, fun y y' hy hy' hq => ?_⟩
  have h1 := hmax y y' hy hy'
  rw [isProfit, isProfit, hq] at h1
  linarith

/-- Revealed preference for cost minimisation at the same output. -/
theorem is_costMin_revealed {f : ℝ → ℝ → ℝ} {w w' c c' q x x' y y' : ℝ}
    (h1 : IsCostMin f w w' q x x') (h2 : IsCostMin f c c' q y y') :
    (w - c) * (x - y) + (w' - c') * (x' - y') ≤ 0 := by
  have a := h1.2.2.2 y y' h2.1 h2.2.1 h2.2.2.1
  have b := h2.2.2.2 x x' h1.1 h1.2.1 h1.2.2.1
  nlinarith

/-- With constant returns to scale a cost-minimising bundle scaled by `t > 0` minimises the cost
of `t` times the output. -/
theorem is_costMin_scale {f : ℝ → ℝ → ℝ} (hf : IsHomOne f) {w w' q x x' t : ℝ} (ht : 0 < t)
    (h : IsCostMin f w w' q x x') : IsCostMin f w w' (t * q) (t * x) (t * x') := by
  obtain ⟨hx, hx', hq, hmin⟩ := h
  refine ⟨by positivity, by positivity, by rw [hf t x x' ht hx hx', hq],
    fun y y' hy hy' hyq => ?_⟩
  have hs : f (t⁻¹ * y) (t⁻¹ * y') = q := by
    rw [hf _ _ _ (inv_pos.2 ht) hy hy', hyq, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
  have h1 := hmin _ _ (by positivity) (by positivity) hs
  have e : w * (t⁻¹ * y) + w' * (t⁻¹ * y') = t⁻¹ * (w * y + w' * y') := by ring
  rw [e] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 ht.le
  rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at h2
  calc w * (t * x) + w' * (t * x') = t * (w * x + w' * x') := by ring
    _ ≤ _ := h2

/-- **Footnote 18** (Tirole, p. 181). With constant returns to scale the minimal cost per unit of
output does not depend on the scale: marginal cost is independent of the scale of operations. -/
theorem footnote_4_18 {f : ℝ → ℝ → ℝ} (hf : IsHomOne f) {w w' q₁ q₂ x₁ x₁' x₂ x₂' : ℝ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (h₁ : IsCostMin f w w' q₁ x₁ x₁')
    (h₂ : IsCostMin f w w' q₂ x₂ x₂') :
    (w * x₁ + w' * x₁') / q₁ = (w * x₂ + w' * x₂') / q₂ := by
  have hs := is_costMin_scale hf (div_pos hq₂ hq₁) h₁
  rw [div_mul_cancel₀ _ hq₁.ne'] at hs
  have key : w * (q₂ / q₁ * x₁) + w' * (q₂ / q₁ * x₁') = w * x₂ + w' * x₂' :=
    le_antisymm (hs.2.2.2 x₂ x₂' h₂.1 h₂.2.1 h₂.2.2.1) (h₂.2.2.2 _ _ hs.1 hs.2.1 hs.2.2.1)
  rw [← key]
  field_simp

/-! ### Linear pricing distorts the input mix (p. 179) -/

/-- **Claim** (Tirole, §4.2.2, p. 179). Under linear pricing `p_w > c`, `p'_w = c'`, the
downstream unit "substitutes toward the second input": with constant returns, `f`
non-decreasing in `x` and strictly increasing in `x'`, its input ratio `x/x'` is at most the
efficient ratio `xᵐ/x'ᵐ` (cross-multiplied). -/
theorem claim_4_2_2_r {P : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {c c' pw x₁ x₁' xm xm' : ℝ}
    (hf : IsHomOne f) (hmono : ∀ y z y', 0 ≤ y → y ≤ z → 0 ≤ y' → f y y' ≤ f z y')
    (hsmono : ∀ y y' z', 0 < y → 0 ≤ y' → y' < z' → f y y' < f y z') (hcw : c < pw)
    (hd : IsISDownstreamChoice P f (isLinear c' pw) x₁ x₁') (hm : IsISIntegrated P f c c' xm xm')
    (hq₁ : 0 < f x₁ x₁') (hqm : 0 < f xm xm') :
    x₁ * xm' ≤ xm * x₁' := by
  rcases hd.1.eq_or_lt with h0 | hx₁
  · rw [← h0, zero_mul]
    exact mul_nonneg hm.1 hd.2.1
  set t := f xm xm' / f x₁ x₁' with ht_def
  have ht : 0 < t := div_pos hqm hq₁
  have hc1 : IsCostMin f pw c' (f x₁ x₁') x₁ x₁' := is_downstreamChoice_costMin hd
  have hs := is_costMin_scale hf ht hc1
  rw [ht_def, div_mul_cancel₀ _ hq₁.ne', ← ht_def] at hs
  have hcm := is_integrated_costMin hm
  have rp := is_costMin_revealed hs hcm
  have h1 : t * x₁ ≤ xm := by nlinarith
  have h2 : xm' ≤ t * x₁' := by
    by_contra hlt
    push Not at hlt
    have a := hsmono (t * x₁) (t * x₁') xm' (mul_pos ht hx₁) hs.2.1 hlt
    have b := hmono (t * x₁) xm xm' hs.1 h1 hm.2.1
    rw [hs.2.2.1] at a
    linarith
  have h3 : t * (x₁ * xm') ≤ t * (xm * x₁') := by
    have := hm.1
    have := hm.2.1
    have := hs.2.1
    nlinarith
  exact le_of_mul_le_mul_left h3 ht

/-- The cost-minimising ratio `k = x/x'` minimises the unit cost `(wk + w')/f(k, 1)` among
ratios with positive `f(k, 1)` (constant returns). -/
theorem is_ratio_min {f : ℝ → ℝ → ℝ} (hf : IsHomOne f) {w w' x x' : ℝ} (hx : 0 ≤ x)
    (hx' : 0 < x') (hq : 0 < f x x') (hmin : IsCostMin f w w' (f x x') x x') {k : ℝ}
    (hk : 0 < k) (hgk : 0 < f k 1) :
    (w * (x / x') + w') / f (x / x') 1 ≤ (w * k + w') / f k 1 := by
  have hg0 : f (x / x') 1 = f x x' / x' := by
    have h := hf x' (x / x') 1 hx' (div_nonneg hx hx'.le) zero_le_one
    rw [mul_div_cancel₀ _ hx'.ne', mul_one] at h
    rw [h]
    field_simp
  set s := f x x' / f k 1 with hs_def
  have hs : 0 < s := div_pos hq hgk
  have hprod : f (s * k) (s * 1) = f x x' := by
    rw [hf s k 1 hs hk.le zero_le_one, hs_def, div_mul_cancel₀ _ hgk.ne']
  have hc := hmin.2.2.2 (s * k) (s * 1) (by positivity) (by positivity) hprod
  rw [hg0, div_le_div_iff₀ (div_pos hq hx') hgk]
  have e1 : (w * (x / x') + w') * f k 1 = (w * x + w' * x') * f k 1 / x' := by
    field_simp
  have e2 : (w * k + w') * (f x x' / x') = s * (w * k + w') * f k 1 / x' := by
    rw [hs_def]
    field_simp
  rw [e1, e2]
  apply div_le_div_of_nonneg_right _ hx'.le
  have : s * (w * k + w') = w * (s * k) + w' * (s * 1) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right hc hgk.le

/-- **Equation (4.2)** (Tirole, p. 180). At an interior cost-minimising bundle the marginal rate
of substitution equals the price ratio. With constant returns, `∂f/∂x = g'(k)` and
`∂f/∂x' = g(k) − kg'(k)` where `g = f(·, 1)` and `k = x/x'` (`footnote_4_16`); the condition is
stated cross-multiplied: `w·∂f/∂x' = w'·∂f/∂x`. -/
theorem eq_4_2 {f : ℝ → ℝ → ℝ} (hf : IsHomOne f) {w w' x x' g' : ℝ} (hx : 0 < x)
    (hx' : 0 < x') (hq : 0 < f x x') (hmin : IsCostMin f w w' (f x x') x x')
    (hg : HasDerivAt (fun k => f k 1) g' (x / x')) :
    w * (f (x / x') 1 - x / x' * g') = w' * g' := by
  have hk0 : 0 < x / x' := div_pos hx hx'
  have hg0 : 0 < f (x / x') 1 := by
    have h := hf x' (x / x') 1 hx' hk0.le zero_le_one
    rw [mul_div_cancel₀ _ hx'.ne', mul_one] at h
    have : f (x / x') 1 = f x x' / x' := by rw [h]; field_simp
    rw [this]
    exact div_pos hq hx'
  have hev1 : ∀ᶠ k in 𝓝 (x / x'), 0 < f k 1 := hg.continuousAt.eventually (lt_mem_nhds hg0)
  have hev2 : ∀ᶠ k in 𝓝 (x / x'), 0 < k := lt_mem_nhds hk0
  have hloc : IsLocalMin (fun k => (w * k + w') / f k 1) (x / x') := by
    filter_upwards [hev1, hev2] with k h1 h2
    exact is_ratio_min hf hx.le hx' hq hmin h2 h1
  have hd := (((hasDerivAt_id' (x / x')).const_mul w).add_const w').div hg hg0.ne'
  have h0 := hloc.hasDerivAt_eq_zero hd
  rw [div_eq_zero_iff] at h0
  rcases h0 with h0 | h0
  · linear_combination h0
  · exact absurd h0 (pow_ne_zero 2 hg0.ne')

/-- The partial derivatives of a degree-1 homogeneous `f` at `(x, x')`, `x, x' > 0`:
`∂f/∂x = g'(x/x')` and `∂f/∂x' = g(x/x') − (x/x')g'(x/x')`, where `g = f(·, 1)`. -/
theorem is_partials {f : ℝ → ℝ → ℝ} (hf : IsHomOne f) {x x' g' : ℝ} (hx : 0 < x) (hx' : 0 < x')
    (hg : HasDerivAt (fun k => f k 1) g' (x / x')) :
    HasDerivAt (fun y => f y x') g' x ∧
      HasDerivAt (fun y' => f x y') (f (x / x') 1 - x / x' * g') x' := by
  constructor
  · have hin : HasDerivAt (fun y => y / x') (1 / x') x := (hasDerivAt_id' x).div_const x'
    have hc := (hg.comp x hin).const_mul x'
    have heq : (fun y => f y x') =ᶠ[𝓝 x] fun y => x' * (fun k => f k 1) ((fun y => y / x') y) := by
      filter_upwards [lt_mem_nhds hx] with y hy
      have h := hf x' (y / x') 1 hx' (div_nonneg hy.le hx'.le) zero_le_one
      rw [mul_div_cancel₀ _ hx'.ne', mul_one] at h
      simp only [h]
    refine (hc.congr_of_eventuallyEq heq).congr_deriv ?_
    field_simp
  · have hin : HasDerivAt (fun y' => x / y') ((0 * x' - x * 1) / x' ^ 2) x' :=
      (hasDerivAt_const x' x).div (hasDerivAt_id' x') hx'.ne'
    have hc := (hasDerivAt_id' x').mul (hg.comp x' hin)
    have heq : (fun y' => f x y') =ᶠ[𝓝 x']
        fun y' => y' * (fun k => f k 1) ((fun y' => x / y') y') := by
      filter_upwards [lt_mem_nhds hx'] with y hy
      have h := hf y (x / y) 1 hy (div_nonneg hx.le hy.le) zero_le_one
      rw [mul_div_cancel₀ _ hy.ne', mul_one] at h
      simp only [h]
    refine (hc.congr_of_eventuallyEq heq).congr_deriv ?_
    simp only [Function.comp_apply]
    field_simp
    ring

/-- **Footnote 16** (Tirole, p. 180). The partial derivatives of a function homogeneous of
degree 1 are homogeneous of degree 0: at `(λx, λx')` they equal those at `(x, x')`. -/
theorem footnote_4_16 {f : ℝ → ℝ → ℝ} (hf : IsHomOne f) {x x' t g' : ℝ} (hx : 0 < x)
    (hx' : 0 < x') (ht : 0 < t) (hg : HasDerivAt (fun k => f k 1) g' (x / x')) :
    HasDerivAt (fun y => f y x') g' x ∧ HasDerivAt (fun y => f y (t * x')) g' (t * x) ∧
      HasDerivAt (fun y' => f x y') (f (x / x') 1 - x / x' * g') x' ∧
      HasDerivAt (fun y' => f (t * x) y') (f (x / x') 1 - x / x' * g') (t * x') := by
  have hr : t * x / (t * x') = x / x' := mul_div_mul_left x x' ht.ne'
  obtain ⟨a, b⟩ := is_partials hf hx hx' hg
  obtain ⟨c, d⟩ := is_partials hf (mul_pos ht hx) (mul_pos ht hx') (by rw [hr]; exact hg)
  rw [hr] at d
  exact ⟨a, c, b, d⟩

/-- **Footnote 16** (Tirole, p. 180): "the solutions to (4.2) have the form `{λxᵐ, λx'ᵐ}`".
Precise version: if `g = f(·, 1)` is strictly concave on `(0, ∞)` (strict quasiconcavity) and
input prices are positive, any two interior cost-minimising bundles of positive output lie on
the same ray. (Conversely every point of the ray minimises cost: `is_costMin_scale`.) -/
theorem footnote_4_16_rays {f : ℝ → ℝ → ℝ} (hf : IsHomOne f)
    (hg : StrictConcaveOn ℝ (Set.Ioi 0) (fun k => f k 1)) {w w' q₁ q₂ x₁ x₁' x₂ x₂' : ℝ}
    (hw : 0 < w) (hw' : 0 < w') (hx₁ : 0 < x₁) (hx₁' : 0 < x₁') (hx₂ : 0 < x₂) (hx₂' : 0 < x₂')
    (h₁ : IsCostMin f w w' q₁ x₁ x₁') (h₂ : IsCostMin f w w' q₂ x₂ x₂') (hq₁ : 0 < q₁)
    (hq₂ : 0 < q₂) :
    ∃ lam, 0 < lam ∧ x₁ = lam * x₂ ∧ x₁' = lam * x₂' := by
  have e₁ := h₁.2.2.1
  have e₂ := h₂.2.2.1
  subst e₁ e₂
  have gpos : ∀ y y', 0 < y → 0 < y' → 0 < f y y' → 0 < f (y / y') 1 := by
    intro y y' hy hy' hq
    have h := hf y' (y / y') 1 hy' (div_nonneg hy.le hy'.le) zero_le_one
    rw [mul_div_cancel₀ _ hy'.ne', mul_one] at h
    have : f (y / y') 1 = f y y' / y' := by rw [h]; field_simp
    rw [this]
    exact div_pos hq hy'
  set k₁ := x₁ / x₁'
  set k₂ := x₂ / x₂'
  have hk₁ : 0 < k₁ := div_pos hx₁ hx₁'
  have hk₂ : 0 < k₂ := div_pos hx₂ hx₂'
  have hg₁ := gpos _ _ hx₁ hx₁' hq₁
  have hg₂ := gpos _ _ hx₂ hx₂' hq₂
  have m₁ := fun k hk hgk => is_ratio_min hf hx₁.le hx₁' hq₁ h₁ (k := k) hk hgk
  have m₂ := fun k hk hgk => is_ratio_min hf hx₂.le hx₂' hq₂ h₂ (k := k) hk hgk
  have heq : k₁ = k₂ := by
    by_contra hne
    set μ := (w * k₁ + w') / f k₁ 1 with hμ
    have hμ' : (w * k₂ + w') / f k₂ 1 = μ := le_antisymm (m₂ k₁ hk₁ hg₁) (m₁ k₂ hk₂ hg₂)
    have hμpos : 0 < μ := div_pos (by positivity) hg₁
    have a₁ : w * k₁ + w' = μ * f k₁ 1 := by rw [hμ, div_mul_cancel₀ _ hg₁.ne']
    have a₂ : w * k₂ + w' = μ * f k₂ 1 := by rw [← hμ', div_mul_cancel₀ _ hg₂.ne']
    have hs := hg.2 (Set.mem_Ioi.2 hk₁) (Set.mem_Ioi.2 hk₂) hne
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hs
    set m := 1 / 2 * k₁ + 1 / 2 * k₂
    have hm : 0 < m := by positivity
    have hgm : 0 < f m 1 := by linarith
    have hmin := m₁ m hm hgm
    rw [le_div_iff₀ hgm] at hmin
    have h3 := mul_lt_mul_of_pos_left hs hμpos
    have hmdef : w * m = 1 / 2 * (w * k₁) + 1 / 2 * (w * k₂) := by simp only [m]; ring
    rw [mul_add] at h3
    linarith
  refine ⟨x₁' / x₂', div_pos hx₁' hx₂', ?_, by field_simp⟩
  have : x₁ = k₁ * x₁' := by simp only [k₁]; field_simp
  rw [this, heq]
  simp only [k₂]
  field_simp

/-- Constant returns to scale of the Cobb-Douglas technology. -/
theorem cobbDouglas_isHomOne (k α : ℝ) : IsHomOne (cobbDouglas k α) := by
  intro t x x' ht hx hx'
  simp only [cobbDouglas]
  rw [Real.mul_rpow ht.le hx, Real.mul_rpow ht.le hx']
  have h : t ^ α * t ^ (1 - α) = t := by
    rw [← Real.rpow_add ht]
    simp
  linear_combination (k * x ^ α * x' ^ (1 - α)) * h

/-- The derivative of the Cobb-Douglas `g(k) = f(k, 1) = k·k^α`. -/
theorem cobbDouglas_hasDerivAt (K α : ℝ) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (fun y => cobbDouglas K α y 1) (K * (α * k ^ (α - 1))) k := by
  have h := ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hk.ne')).const_mul K).mul_const
    ((1 : ℝ) ^ (1 - α))
  simp only [Real.one_rpow, mul_one] at h
  simpa only [cobbDouglas, Real.one_rpow, mul_one] using h

/-- **Footnote 16** (Tirole, p. 180). For the Cobb-Douglas `f(x, x') = kx^α(x')^{1−α}`,
`0 < α < 1`, an interior cost-minimising bundle at prices `w, w' > 0` has
`x/x' = [α/(1 − α)](w'/w)`; at `(c, c')` this is `xᵐ/x'ᵐ`. -/
theorem footnote_4_16_cobbDouglas {K α w w' x x' : ℝ} (hK : 0 < K) (hα1 : α < 1)
    (hw : 0 < w) (hx : 0 < x) (hx' : 0 < x')
    (hmin : IsCostMin (cobbDouglas K α) w w' (cobbDouglas K α x x') x x') :
    x / x' = α / (1 - α) * (w' / w) := by
  have hq : 0 < cobbDouglas K α x x' := by
    simp only [cobbDouglas]
    have := Real.rpow_pos_of_pos hx α
    have := Real.rpow_pos_of_pos hx' (1 - α)
    positivity
  have hk : 0 < x / x' := div_pos hx hx'
  have h := eq_4_2 (cobbDouglas_isHomOne K α) hx hx' hq hmin (cobbDouglas_hasDerivAt K α hk)
  simp only [cobbDouglas, Real.one_rpow, mul_one] at h
  rw [Real.rpow_sub_one hk.ne'] at h
  set k := x / x'
  have hA : 0 < k ^ α := Real.rpow_pos_of_pos hk α
  have h3 : w * k * (1 - α) - w' * α = 0 := by
    field_simp at h
    linear_combination h
  have h1α : (1 - α) ≠ 0 := by linarith
  field_simp
  linarith

/-- **Claim** (Tirole, §4.2.2, p. 179), strict version. If moreover the inputs are interior,
`c' > 0` and `g = f(·, 1)` is differentiable at the efficient ratio, the downstream ratio is
strictly below the efficient one: `x/x' < xᵐ/x'ᵐ`. -/
theorem claim_4_2_2_r_strict {P : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {c c' pw x₁ x₁' xm xm' g' : ℝ}
    (hf : IsHomOne f) (hmono : ∀ y z y', 0 ≤ y → y ≤ z → 0 ≤ y' → f y y' ≤ f z y')
    (hsmono : ∀ y y' z', 0 < y → 0 ≤ y' → y' < z' → f y y' < f y z') (hcw : c < pw)
    (hc' : 0 < c') (hd : IsISDownstreamChoice P f (isLinear c' pw) x₁ x₁')
    (hm : IsISIntegrated P f c c' xm xm') (hx₁ : 0 < x₁) (hx₁' : 0 < x₁') (hxm : 0 < xm)
    (hxm' : 0 < xm') (hq₁ : 0 < f x₁ x₁') (hqm : 0 < f xm xm')
    (hg : HasDerivAt (fun k => f k 1) g' (xm / xm')) :
    x₁ / x₁' < xm / xm' := by
  have hweak := claim_4_2_2_r hf hmono hsmono hcw hd hm hq₁ hqm
  rw [div_lt_div_iff₀ hx₁' hxm']
  refine lt_of_le_of_ne hweak fun heq => ?_
  have hr : x₁ / x₁' = xm / xm' := by rw [div_eq_div_iff hx₁'.ne' hxm'.ne']; exact heq
  have hc1 : IsCostMin f pw c' (f x₁ x₁') x₁ x₁' := is_downstreamChoice_costMin hd
  have e1 := eq_4_2 hf hx₁ hx₁' hq₁ hc1 (by rw [hr]; exact hg)
  have e2 := eq_4_2 hf hxm hxm' hqm (is_integrated_costMin hm) hg
  rw [hr] at e1
  have hgpos : 0 < f (xm / xm') 1 := by
    have h := hf xm' (xm / xm') 1 hxm' (div_pos hxm hxm').le zero_le_one
    rw [mul_div_cancel₀ _ hxm'.ne', mul_one] at h
    have : f (xm / xm') 1 = f xm xm' / xm' := by rw [h]; field_simp
    rw [this]
    exact div_pos hqm hxm'
  have h3 : (pw - c) * (f (xm / xm') 1 - xm / xm' * g') = 0 := by linear_combination e1 - e2
  have h4 : f (xm / xm') 1 - xm / xm' * g' = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · exact h
  have h5 : g' = 0 := by
    rw [h4, mul_zero] at e2
    rcases mul_eq_zero.1 e2.symm with h | h
    · linarith
    · exact h
  rw [h5, mul_zero, sub_zero] at h4
  linarith

/-- **Claim** (Tirole, p. 179, Bowman): with fixed proportions `f(x, x') = min(x, x')` there is
no input substitution: at any positive prices a cost-minimising bundle has `x = x' = q`. -/
theorem claim_4_2_2_r_fixedProportions {w w' q x x' : ℝ} (hw : 0 < w) (hw' : 0 < w')
    (h : IsCostMin (fun y y' => min y y') w w' q x x') : x = q ∧ x' = q := by
  obtain ⟨hx, hx', hq, hmin⟩ := h
  simp only at hq hmin
  rcases lt_trichotomy x x' with hlt | heq | hgt
  · rw [min_eq_left hlt.le] at hq
    have := hmin x x hx hx (by rw [min_self, hq])
    nlinarith
  · subst heq
    rw [min_self] at hq
    exact ⟨hq, hq⟩
  · rw [min_eq_right hgt.le] at hq
    have := hmin x' x' hx' hx' (by rw [min_self, hq])
    nlinarith

/-- **Claim** (Tirole, p. 179), Cobb-Douglas: under linear pricing `p_w > c`, `p'_w = c'`, the
downstream ratio is `[α/(1 − α)](c'/p_w)`, strictly below the efficient `[α/(1 − α)](c'/c)`. -/
theorem claim_4_2_2_r_cobbDouglas {P : ℝ → ℝ} {K α c c' pw x₁ x₁' xm xm' : ℝ} (hK : 0 < K)
    (hα : 0 < α) (hα1 : α < 1) (hc : 0 < c) (hc' : 0 < c') (hcw : c < pw)
    (hd : IsISDownstreamChoice P (cobbDouglas K α) (isLinear c' pw) x₁ x₁')
    (hm : IsISIntegrated P (cobbDouglas K α) c c' xm xm') (hx₁ : 0 < x₁) (hx₁' : 0 < x₁')
    (hxm : 0 < xm) (hxm' : 0 < xm') :
    x₁ / x₁' = α / (1 - α) * (c' / pw) ∧ xm / xm' = α / (1 - α) * (c' / c) ∧
      x₁ / x₁' < xm / xm' := by
  have h1 := footnote_4_16_cobbDouglas hK hα1 (hc.trans hcw) hx₁ hx₁'
    (is_downstreamChoice_costMin hd)
  have h2 := footnote_4_16_cobbDouglas hK hα1 hc hxm hxm' (is_integrated_costMin hm)
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  have : 0 < α / (1 - α) := div_pos hα (by linarith)
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_left hc' hc hcw) this

/-! ### Franchise fee (p. 180) -/

/-- Under the franchise fee `A` with `p_w = c` the downstream profit is `isProfit − A`. -/
theorem isDownstreamProfit_franchise (P : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (c c' A x x' : ℝ) :
    isDownstreamProfit P f (isFranchise c' A c) x x' = isProfit P f c c' x x' - A := by
  simp only [isDownstreamProfit, isFranchise, isProfit]
  ring

/-- **Claim** (Tirole, §4.2.2, p. 180). The franchise fee `p_w = c`,
`A = P(f(xᵐ, x'ᵐ))f(xᵐ, x'ᵐ) − cxᵐ − c'x'ᵐ` makes the downstream unit the residual claimant:
it chooses `(xᵐ, x'ᵐ)`, earns zero, the manufacturer gets `Πᵐ`, franchise contracts are
sufficient, and under `p_w = c` every downstream choice is integrated (the input mix is
efficient). -/
theorem claim_4_2_2_s {P : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {c c' xm xm' : ℝ}
    (hm : IsISIntegrated P f c c' xm xm') :
    IsISDownstreamChoice P f (isFranchise c' (isProfit P f c c' xm xm') c) xm xm' ∧
    isDownstreamProfit P f (isFranchise c' (isProfit P f c c' xm xm') c) xm xm' = 0 ∧
    isUpstreamProfit c c' f (isFranchise c' (isProfit P f c c' xm xm') c) xm xm' =
      isProfit P f c c' xm xm' ∧
    IsISSufficient P f c c' (isFranchiseClass c') ∧
    ∀ A x x', IsISDownstreamChoice P f (isFranchise c' A c) x x' →
      IsISIntegrated P f c c' x x' := by
  set K := isFranchise c' (isProfit P f c c' xm xm') c
  have hch : IsISDownstreamChoice P f K xm xm' :=
    ⟨hm.1, hm.2.1, Set.mem_univ _, fun y y' hy hy' _ => by
      simp only [K, isDownstreamProfit_franchise]
      linarith [hm.2.2 y y' hy hy']⟩
  have hz : isDownstreamProfit P f K xm xm' = 0 := by
    simp only [K, isDownstreamProfit_franchise, sub_self]
  have hu : isUpstreamProfit c c' f K xm xm' = isProfit P f c c' xm xm' := by
    simp only [K, isUpstreamProfit, isFranchise]
    ring
  refine ⟨hch, hz, hu, ⟨K, ⟨_, c, rfl⟩, xm, xm', hch, hz.ge, fun y y' hy hy' => ?_⟩, ?_⟩
  · rw [hu]
    exact hm.2.2 y y' hy hy'
  · rintro A x x' ⟨hx, hx', -, hmax⟩
    refine ⟨hx, hx', fun y y' hy hy' => ?_⟩
    have := hmax y y' hy hy' (Set.mem_univ _)
    rw [isDownstreamProfit_franchise, isDownstreamProfit_franchise] at this
    linarith

/-- **Claim** (Tirole, p. 180: "the downstream monopolist pays a lower marginal price for the
first input and therefore charges a lower price"). With constant returns, if `x > 0` under
linear pricing `p_w > c`, output under the franchise fee (`qᵐ`) is at least the linear-pricing
output, and with a decreasing inverse demand the final price is weakly lower. -/
theorem claim_4_2_2_s_price {P : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {c c' pw x₁ x₁' xm xm' : ℝ}
    (hf : IsHomOne f) (hcw : c < pw) (hd : IsISDownstreamChoice P f (isLinear c' pw) x₁ x₁')
    (hm : IsISIntegrated P f c c' xm xm') (hx₁ : 0 < x₁) (hq₁ : 0 < f x₁ x₁')
    (hqm : 0 < f xm xm') (hP : AntitoneOn P (Set.Ioi 0)) :
    f x₁ x₁' ≤ f xm xm' ∧ P (f xm xm') ≤ P (f x₁ x₁') := by
  set q₁ := f x₁ x₁'
  set q₂ := f xm xm'
  set t := q₂ / q₁ with ht_def
  set u := q₁ / q₂ with hu_def
  have ht : 0 < t := div_pos hqm hq₁
  have hu : 0 < u := div_pos hq₁ hqm
  have htu : t * u = 1 := by rw [ht_def, hu_def]; field_simp
  have htq : t * q₁ = q₂ := by rw [ht_def]; field_simp
  have huq : u * q₂ = q₁ := by rw [hu_def]; field_simp
  have hft : f (t * x₁) (t * x₁') = q₂ := by rw [hf t x₁ x₁' ht hd.1 hd.2.1, htq]
  have hfu : f (u * xm) (u * xm') = q₁ := by rw [hf u xm xm' hu hm.1 hm.2.1, huq]
  have hA := hd.2.2.2 (t * x₁) (t * x₁') (by positivity) (mul_nonneg ht.le hd.2.1)
    (Set.mem_univ _)
  have hB := hm.2.2 (u * xm) (u * xm') (mul_nonneg hu.le hm.1) (mul_nonneg hu.le hm.2.1)
  have hC := (is_integrated_costMin hm).2.2.2 (t * x₁) (t * x₁') (by positivity)
    (mul_nonneg ht.le hd.2.1) hft
  simp only [isDownstreamProfit, isLinear, isProfit, hft, hfu] at hA hB
  have hlt : c * (t * x₁) < pw * (t * x₁) := mul_lt_mul_of_pos_right hcw (by positivity)
  have hle : q₁ ≤ q₂ := by
    by_contra hgt
    push Not at hgt
    have ht1 : t < 1 := by
      have : t * q₁ < 1 * q₁ := by rw [htq, one_mul]; exact hgt
      exact lt_of_mul_lt_mul_right this hq₁.le
    have hu1 : 1 < u := by nlinarith
    set Cm := c * xm + c' * xm'
    set C1 := pw * x₁ + c' * x₁'
    have hCm : Cm < t * C1 := by simp only [Cm, C1]; nlinarith
    have hk : (u - 1) * Cm < (u - 1) * (t * C1) := mul_lt_mul_of_pos_left hCm (by linarith)
    have e1 : (u - 1) * (t * C1) = (1 - t) * C1 := by linear_combination C1 * htu
    nlinarith
  exact ⟨hle, hP hq₁ (Set.mem_Ioi.2 hqm) hle⟩

/-! ### Tie-in together with RPM (p. 180) -/

/-- **Equation (4.1)** (Tirole, p. 180). If the tie-in prices are proportional to marginal costs,
`p_w/p'_w = c/c'`, the downstream unit's cost-minimising bundles are exactly the efficient ones
(at any output). -/
theorem eq_4_1 {f : ℝ → ℝ → ℝ} {c c' pw pw' q x x' : ℝ} (hc' : 0 < c') (hpw' : 0 < pw')
    (h41 : pw / pw' = c / c') :
    IsCostMin f pw pw' q x x' ↔ IsCostMin f c c' q x x' := by
  set μ := pw' / c' with hμ
  have hμpos : 0 < μ := div_pos hpw' hc'
  have hpw : pw = μ * c := by
    rw [div_eq_div_iff hpw'.ne' hc'.ne'] at h41
    rw [hμ]
    field_simp
    linarith
  have hpw'' : pw' = μ * c' := by rw [hμ]; field_simp
  rw [hpw, hpw'']
  constructor
  · rintro ⟨hx, hx', hq, hmin⟩
    refine ⟨hx, hx', hq, fun y y' hy hy' hyq => ?_⟩
    have := hmin y y' hy hy' hyq
    have e : μ * c * x + μ * c' * x' = μ * (c * x + c' * x') := by ring
    have e' : μ * c * y + μ * c' * y' = μ * (c * y + c' * y') := by ring
    rw [e, e'] at this
    exact le_of_mul_le_mul_left this hμpos
  · rintro ⟨hx, hx', hq, hmin⟩
    refine ⟨hx, hx', hq, fun y y' hy hy' hyq => ?_⟩
    have := mul_le_mul_of_nonneg_left (hmin y y' hy hy' hyq) hμpos.le
    linarith

/-- **Equation (4.3)** (Tirole, p. 180). The tie-in prices `p_w = μc`, `p'_w = μc'` with
`μ = pᵐqᵐ/(cxᵐ + c'x'ᵐ)` satisfy (4.1) and `p_w xᵐ + p'_w x'ᵐ = pᵐ f(xᵐ, x'ᵐ)`. -/
theorem eq_4_3 {P : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {c c' xm xm' : ℝ}
    (hCm : 0 < c * xm + c' * xm') (hpm : 0 < P (f xm xm')) (hqm : 0 < f xm xm') :
    let μ := P (f xm xm') * f xm xm' / (c * xm + c' * xm')
    (μ * c) / (μ * c') = c / c' ∧ μ * c * xm + μ * c' * xm' = P (f xm xm') * f xm xm' := by
  intro μ
  have hμ : 0 < μ := div_pos (mul_pos hpm hqm) hCm
  refine ⟨mul_div_mul_left c c' hμ.ne', ?_⟩
  simp only [μ]
  field_simp

/-- **Footnote 17** (Tirole, p. 180). If `(4.3)` holds and `f` is homogeneous of degree 1, every
bundle `λ(xᵐ, x'ᵐ)`, `λ ≥ 0`, on the efficient ray costs exactly its revenue at `pᵐ`: the
downstream unit makes zero profit along the ray. -/
theorem footnote_4_17 {f : ℝ → ℝ → ℝ} (hf : IsHomOne f) {pw pw' pm xm xm' lam : ℝ}
    (hxm : 0 ≤ xm) (hxm' : 0 ≤ xm') (hlam : 0 ≤ lam) (h43 : pw * xm + pw' * xm' = pm * f xm xm') :
    pw * (lam * xm) + pw' * (lam * xm') = pm * f (lam * xm) (lam * xm') := by
  rcases hlam.eq_or_lt with h0 | hpos
  · subst h0
    simp only [zero_mul, mul_zero, add_zero, isHomOne_zero hf]
  · rw [hf lam xm xm' hpos hxm hxm']
    linear_combination lam * h43

/-- With the tie-in prices of `eq_4_3` and constant returns, revenue at `pᵐ` never exceeds the
cost of the inputs: `pᵐ f(y, y') ≤ μ(cy + c'y')`. -/
theorem is_tie_bound {P : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {c c' xm xm' : ℝ} (hf : IsHomOne f)
    (hm : IsISIntegrated P f c c' xm xm') (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (hCm : 0 < c * xm + c' * xm') (hpm : 0 < P (f xm xm')) (hqm : 0 < f xm xm') {y y' : ℝ}
    (hy : 0 ≤ y) (hy' : 0 ≤ y') :
    P (f xm xm') * f y y' ≤
      P (f xm xm') * f xm xm' / (c * xm + c' * xm') * (c * y + c' * y') := by
  set μ := P (f xm xm') * f xm xm' / (c * xm + c' * xm') with hμ
  have hμpos : 0 < μ := div_pos (mul_pos hpm hqm) hCm
  have hμC : μ * (c * xm + c' * xm') = P (f xm xm') * f xm xm' := by
    rw [hμ]; field_simp
  rcases le_or_gt (f y y') 0 with hle | hgt
  · have : P (f xm xm') * f y y' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpm.le hle
    have : 0 ≤ μ * (c * y + c' * y') := by positivity
    linarith
  · set s := f y y' / f xm xm' with hs
    have hspos : 0 < s := div_pos hgt hqm
    have hsc := is_costMin_scale hf hspos (is_integrated_costMin hm)
    have hsq : s * f xm xm' = f y y' := by rw [hs]; field_simp
    rw [hsq] at hsc
    have h1 := hsc.2.2.2 y y' hy hy' rfl
    have h2 : s * (c * xm + c' * xm') ≤ c * y + c' * y' := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hμpos.le
    calc P (f xm xm') * f y y' = P (f xm xm') * (s * f xm xm') := by rw [hsq]
      _ = s * (μ * (c * xm + c' * xm')) := by rw [hμC]; ring
      _ = μ * (s * (c * xm + c' * xm')) := by ring
      _ ≤ _ := h3

/-- **Claim** (Tirole, §4.2.2, p. 180). Tie-in with RPM: with the prices of (4.1) and (4.3) and
RPM at `pᵐ = P(qᵐ)`, the downstream unit cannot improve on the monopoly allocation (its profit
is at most zero at every feasible bundle), it chooses `(xᵐ, x'ᵐ)` with zero profit, every choice
gives it zero profit, the manufacturer gets `Πᵐ`, and tie-ins with RPM are sufficient. -/
theorem claim_4_2_2_t {P : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {c c' xm xm' : ℝ} (hf : IsHomOne f)
    (hm : IsISIntegrated P f c c' xm xm') (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (hCm : 0 < c * xm + c' * xm') (hpm : 0 < P (f xm xm')) (hqm : 0 < f xm xm') :
    let μ := P (f xm xm') * f xm xm' / (c * xm + c' * xm')
    let K := isTieRPM (μ * c) (μ * c') (P (f xm xm'))
    (∀ y y', 0 ≤ y → 0 ≤ y' → P (f y y') ∈ K.prices → isDownstreamProfit P f K y y' ≤ 0) ∧
    IsISDownstreamChoice P f K xm xm' ∧ isDownstreamProfit P f K xm xm' = 0 ∧
    (∀ x x', IsISDownstreamChoice P f K x x' → isDownstreamProfit P f K x x' = 0) ∧
    isUpstreamProfit c c' f K xm xm' = isProfit P f c c' xm xm' ∧
    IsISSufficient P f c c' isTieRPMClass := by
  intro μ K
  have hμC : μ * (c * xm + c' * xm') = P (f xm xm') * f xm xm' := by
    simp only [μ]; field_simp
  have hbound : ∀ y y', 0 ≤ y → 0 ≤ y' → P (f y y') ∈ K.prices →
      isDownstreamProfit P f K y y' ≤ 0 := by
    intro y y' hy hy' hp
    have hp' : P (f y y') = P (f xm xm') := hp
    have := is_tie_bound hf hm hc hc' hCm hpm hqm hy hy'
    simp only [isDownstreamProfit, K, isTieRPM, hp']
    simp only [μ] at this ⊢
    linarith
  have hz : isDownstreamProfit P f K xm xm' = 0 := by
    simp only [isDownstreamProfit, K, isTieRPM]
    linear_combination -hμC
  have hch : IsISDownstreamChoice P f K xm xm' :=
    ⟨hm.1, hm.2.1, rfl, fun y y' hy hy' hp => by rw [hz]; exact hbound y y' hy hy' hp⟩
  have hu : isUpstreamProfit c c' f K xm xm' = isProfit P f c c' xm xm' := by
    simp only [isUpstreamProfit, K, isTieRPM, isProfit]
    linear_combination hμC
  refine ⟨hbound, hch, hz, fun x x' hx => ?_, hu,
    ⟨K, ⟨_, _, _, rfl⟩, xm, xm', hch, hz.ge, fun y y' hy hy' => ?_⟩⟩
  · have a := hbound x x' hx.1 hx.2.1 hx.2.2.1
    have b := hx.2.2.2 xm xm' hm.1 hm.2.1 rfl
    linarith
  · rw [hu]
    exact hm.2.2 y y' hy hy'

/-! ### Competitive downstream industry (p. 181) -/

/-- **Claim** (Tirole, §4.2.2, p. 181). With a competitive downstream industry a franchise fee
with `p_w = c` is no longer sufficient: at any competitive outcome the final price equals the
structure's unit cost (no aggregate profit), no positive fee can be imposed (`A ≤ 0`), and the
manufacturer earns `A < Πᵐ` whenever `Πᵐ > 0`. -/
theorem claim_4_2_2_u {P : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {c c' xm xm' : ℝ}
    (hpos : 0 < isProfit P f c c' xm xm') (A x x' : ℝ)
    (hcomp : IsISCompetitive P f (isFranchise c' A c) x x')
    (hacc : 0 ≤ isDownstreamProfit P f (isFranchise c' A c) x x') :
    isProfit P f c c' x x' = 0 ∧ A ≤ 0 ∧
      isUpstreamProfit c c' f (isFranchise c' A c) x x' < isProfit P f c c' xm xm' := by
  have h0 := hcomp.2.2
  rw [isDownstreamProfit_franchise] at h0 hacc
  simp only [isFranchise] at h0
  have hA : A ≤ 0 := by linarith
  refine ⟨by linarith, hA, ?_⟩
  simp only [isUpstreamProfit, isFranchise]
  linarith

/-- **Claim** (Tirole, §4.2.2, p. 181). With a competitive downstream industry a tie-in with the
prices of (4.1) and (4.3) is sufficient without RPM: `(xᵐ, x'ᵐ)` is a competitive outcome (cost
minimising at the tie-in prices, price `pᵐ` equal to unit cost) and the manufacturer gets
`Πᵐ`. -/
theorem claim_4_2_2_v {P : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {c c' xm xm' : ℝ}
    (hm : IsISIntegrated P f c c' xm xm') (hc' : 0 < c') (hCm : 0 < c * xm + c' * xm')
    (hpm : 0 < P (f xm xm')) (hqm : 0 < f xm xm') :
    let μ := P (f xm xm') * f xm xm' / (c * xm + c' * xm')
    IsISCompetitive P f (isTie (μ * c) (μ * c')) xm xm' ∧
    isUpstreamProfit c c' f (isTie (μ * c) (μ * c')) xm xm' = isProfit P f c c' xm xm' ∧
    IsISCompSufficient P f c c' isTieClass := by
  intro μ
  obtain ⟨h41, h43⟩ := eq_4_3 hCm hpm hqm
  have hμ : 0 < μ := div_pos (mul_pos hpm hqm) hCm
  have hcm : IsCostMin f (μ * c) (μ * c') (f xm xm') xm xm' :=
    (eq_4_1 hc' (mul_pos hμ hc') h41).2 (is_integrated_costMin hm)
  have hz : isDownstreamProfit P f (isTie (μ * c) (μ * c')) xm xm' = 0 := by
    simp only [isDownstreamProfit, isTie]
    linear_combination -h43
  have hcomp : IsISCompetitive P f (isTie (μ * c) (μ * c')) xm xm' :=
    ⟨Set.mem_univ _, hcm, by rw [hz, zero_add]; rfl⟩
  have hu : isUpstreamProfit c c' f (isTie (μ * c) (μ * c')) xm xm' =
      isProfit P f c c' xm xm' := by
    simp only [isUpstreamProfit, isTie, isProfit]
    linear_combination h43
  refine ⟨hcomp, hu, ⟨_, ⟨_, _, rfl⟩, xm, xm', hcomp, hz.ge, fun y y' hy hy' => ?_⟩⟩
  rw [hu]
  exact hm.2.2 y y' hy hy'

/-- **Footnote 19** (Tirole, p. 181). The adequate royalty per unit of output
`ρ = (pᵐqᵐ − cxᵐ − c'x'ᵐ)/qᵐ` collects exactly `Πᵐ` on the output `qᵐ`. -/
theorem footnote_4_19 {P : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {c c' xm xm' : ℝ} (hqm : 0 < f xm xm') :
    (P (f xm xm') * f xm xm' - c * xm - c' * xm') / f xm xm' * f xm xm' =
      isProfit P f c c' xm xm' := by
  rw [div_mul_cancel₀ _ hqm.ne']
  rfl

/-- **Claim** (Tirole, §4.2.2, p. 181). With a competitive downstream industry a royalty on final
output is sufficient: with `p_w = c` (no input distortion) and the royalty of footnote 19,
`(xᵐ, x'ᵐ)` is a competitive outcome at the price `pᵐ` and the manufacturer gets `Πᵐ`. -/
theorem claim_4_2_2_w {P : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {c c' xm xm' : ℝ}
    (hm : IsISIntegrated P f c c' xm xm') (hqm : 0 < f xm xm') :
    let ρ := (P (f xm xm') * f xm xm' - c * xm - c' * xm') / f xm xm'
    IsISCompetitive P f (isRoyalty c' c ρ) xm xm' ∧
    isUpstreamProfit c c' f (isRoyalty c' c ρ) xm xm' = isProfit P f c c' xm xm' ∧
    IsISCompSufficient P f c c' (isRoyaltyClass c') := by
  intro ρ
  have h19 : ρ * f xm xm' = isProfit P f c c' xm xm' := footnote_4_19 hqm
  have hz : isDownstreamProfit P f (isRoyalty c' c ρ) xm xm' = 0 := by
    simp only [isDownstreamProfit, isRoyalty]
    simp only [isProfit] at h19
    linear_combination -h19
  have hcomp : IsISCompetitive P f (isRoyalty c' c ρ) xm xm' :=
    ⟨Set.mem_univ _, is_integrated_costMin hm, by rw [hz, zero_add]; rfl⟩
  have hu : isUpstreamProfit c c' f (isRoyalty c' c ρ) xm xm' = isProfit P f c c' xm xm' := by
    simp only [isUpstreamProfit, isRoyalty]
    rw [← h19]
    ring
  refine ⟨hcomp, hu, ⟨_, ⟨_, _, rfl⟩, xm, xm', hcomp, hz.ge, fun y y' hy hy' => ?_⟩⟩
  rw [hu]
  exact hm.2.2 y y' hy hy'

/-! ### Exercise 4.5: durable goods and maintenance (p. 181; Answer p. 200) -/

/-- **Exercise 4.5 (i)** (Tirole, p. 181; Answer p. 200). The expected total cost `C` of owning
one unit of the durable good permanently, `C = p_w + ∫₀^∞ αe^{−αt}e^{−rt}C dt` (breakdown hazard
`α ≥ 0`, interest rate `r > 0`), satisfies `rC = p_w(r + α)`. -/
theorem exercise_4_5_i_presentValue {pw r a C : ℝ} (hr : 0 < r) (ha : 0 ≤ a)
    (hC : C = pw + ∫ t in Set.Ioi (0 : ℝ), a * Real.exp (-a * t) * Real.exp (-r * t) * C) :
    r * C = pw * (r + a) := by
  have hfun : (fun t : ℝ => a * Real.exp (-a * t) * Real.exp (-r * t) * C) =
      fun t => (a * C) * Real.exp ((-(a + r)) * t) := by
    funext t
    rw [show -(a + r) * t = -a * t + -r * t by ring, Real.exp_add]
    ring
  have har : 0 < a + r := by linarith
  rw [hfun, MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith) 0] at hC
  simp only [mul_zero, Real.exp_zero] at hC
  field_simp at hC
  linear_combination hC

/-- **Exercise 4.5 (i)**: the present-value equation has the solution `C = p_w(r + α)/r`. -/
theorem exercise_4_5_i_presentValue_solution {pw r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    pw * (r + a) / r = pw + ∫ t in Set.Ioi (0 : ℝ),
      a * Real.exp (-a * t) * Real.exp (-r * t) * (pw * (r + a) / r) := by
  have hfun : (fun t : ℝ => a * Real.exp (-a * t) * Real.exp (-r * t) * (pw * (r + a) / r)) =
      fun t => (a * (pw * (r + a) / r)) * Real.exp ((-(a + r)) * t) := by
    funext t
    rw [show -(a + r) * t = -a * t + -r * t by ring, Real.exp_add]
    ring
  have har : 0 < a + r := by linarith
  rw [hfun, MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp
  ring

/-- **Exercise 4.5 (i)** (Tirole, p. 181). A competitive downstream industry prices the final
good at the minimal cost per unit of output and time, `r C(x') + c'x'`, where `C(y)` is the
present-value cost with maintenance `y`. Hence `p = c'x' + p_w[r + α(x')]` with `x'` minimising
the right-hand side. -/
theorem exercise_4_5_i {pw c' r p x' : ℝ} {α C : ℝ → ℝ} (hr : 0 < r)
    (hα : ∀ y, 0 ≤ y → 0 ≤ α y)
    (hC : ∀ y, 0 ≤ y → C y = pw + ∫ t in Set.Ioi (0 : ℝ),
      α y * Real.exp (-α y * t) * Real.exp (-r * t) * C y)
    (hx' : 0 ≤ x') (hmin : ∀ y, 0 ≤ y → r * C x' + c' * x' ≤ r * C y + c' * y)
    (hp : p = r * C x' + c' * x') :
    p = c' * x' + pw * (r + α x') ∧ ∀ y, 0 ≤ y → p ≤ c' * y + pw * (r + α y) := by
  have key : ∀ y, 0 ≤ y → r * C y = pw * (r + α y) := fun y hy =>
    exercise_4_5_i_presentValue hr (hα y hy) (hC y hy)
  refine ⟨by rw [hp, key x' hx']; ring, fun y hy => ?_⟩
  have := hmin y hy
  rw [key x' hx', key y hy] at this
  rw [hp, key x' hx']
  linarith

/-- **Exercise 4.5 (ii)** (Tirole, p. 181; Answer p. 200). With `α'' > 0` and `p_w > c > 0`,
`c' > 0`, the downstream industry's interior cost-minimising maintenance `x'(p_w)` (first-order
condition `c' + p_wα'(x') = 0`) strictly exceeds the vertically integrated one `x'(c)`
(`c' + cα'(x') = 0`): it consumes too much maintenance. -/
theorem exercise_4_5_ii {c pw c' r xi xd : ℝ} {α α' α'' : ℝ → ℝ} (hc : 0 < c) (hcw : c < pw)
    (hc' : 0 < c') (hα : ∀ y, 0 < y → HasDerivAt α (α' y) y)
    (hα' : ∀ y, 0 < y → HasDerivAt α' (α'' y) y) (hα'' : ∀ y, 0 < y → 0 < α'' y)
    (hxi : 0 < xi) (hxd : 0 < xd)
    (hmi : ∀ y, 0 < y → c' * xi + c * (r + α xi) ≤ c' * y + c * (r + α y))
    (hmd : ∀ y, 0 < y → c' * xd + pw * (r + α xd) ≤ c' * y + pw * (r + α y)) :
    xi < xd := by
  have foc : ∀ w z, 0 < z → (∀ y, 0 < y → c' * z + w * (r + α z) ≤ c' * y + w * (r + α y)) →
      c' + w * α' z = 0 := by
    intro w z hz hmin
    have hloc : IsLocalMin (fun y => c' * y + w * (r + α y)) z :=
      Filter.eventually_of_mem (Ioi_mem_nhds hz) fun y hy => hmin y hy
    have hd := ((hasDerivAt_id' z).const_mul c').add (((hα z hz).const_add r).const_mul w)
    have := hloc.hasDerivAt_eq_zero hd
    linear_combination this
  have h1 := foc c xi hxi hmi
  have h2 := foc pw xd hxd hmd
  have hmono : StrictMonoOn α' (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun y hy => (hα' y hy).continuousAt.continuousWithinAt) fun y hy => ?_
    rw [interior_Ioi] at hy
    rw [(hα' y hy).deriv]
    exact hα'' y hy
  have hlt : α' xi < α' xd := by
    by_contra hle
    rw [not_lt] at hle
    have ha : α' xi < 0 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left hle (hc.trans hcw).le
    have h4 := mul_lt_mul_of_neg_right hcw ha
    linarith
  exact (hmono.lt_iff_lt (Set.mem_Ioi.2 hxi) (Set.mem_Ioi.2 hxd)).1 hlt

/-- **Exercise 4.5 (ii)**, the remedy (Tirole, p. 181; Answer p. 200: "sufficient restraints
include a tie-in and a royalty"). Tying maintenance at the price `c'p_w/c` (proportional to
marginal costs, as in (4.1)), or selling the durable good at `p_w = c` with a royalty `ρ` per unit
of output, makes the downstream industry choose exactly the vertically integrated
maintenance levels. -/
theorem exercise_4_5_ii_remedy {c pw c' r ρ : ℝ} {α : ℝ → ℝ} (hc : 0 < c) (hpw : 0 < pw)
    (y : ℝ) :
    ((∀ z, 0 ≤ z → c' * pw / c * y + pw * (r + α y) ≤ c' * pw / c * z + pw * (r + α z)) ↔
      ∀ z, 0 ≤ z → c' * y + c * (r + α y) ≤ c' * z + c * (r + α z)) ∧
    ((∀ z, 0 ≤ z → c' * y + c * (r + α y) + ρ ≤ c' * z + c * (r + α z) + ρ) ↔
      ∀ z, 0 ≤ z → c' * y + c * (r + α y) ≤ c' * z + c * (r + α z)) := by
  have e : ∀ z, c' * pw / c * z + pw * (r + α z) = pw / c * (c' * z + c * (r + α z)) := by
    intro z
    field_simp
  refine ⟨?_, forall₂_congr fun z _ => add_le_add_iff_right ρ⟩
  simp only [e]
  exact forall₂_congr fun z _ => mul_le_mul_iff_of_pos_left (div_pos hpw hc)

/-- **Exercise 4.5 (iii)** (Tirole, p. 181; Answer p. 200). The analogy with input substitution:
with the fictitious input `x ≡ r + α(x')`, choosing maintenance `x'` to minimise
`c'x' + p_w[r + α(x')]` is the cost-minimisation problem `min c'x' + p_w x` over the input
requirement set `{(x, x') : x' ≥ 0, x ≥ r + α(x')}`. -/
theorem exercise_4_5_iii {pw c' r y : ℝ} {α : ℝ → ℝ} (hpw : 0 < pw) :
    (∀ z, 0 ≤ z → c' * y + pw * (r + α y) ≤ c' * z + pw * (r + α z)) ↔
      ∀ x z, 0 ≤ z → r + α z ≤ x → c' * y + pw * (r + α y) ≤ c' * z + pw * x := by
  constructor
  · intro h x z hz hx
    have := h z hz
    nlinarith
  · intro h z hz
    exact h _ z hz le_rfl

/-- **Exercise 4.5 (iii)**, shape of the isoquant (Answer p. 200: `dx/dx' < 0`, `d²x/dx'² > 0`).
If `α' < 0` the fictitious input `x(x') = r + α(x')` is strictly decreasing (the inputs are
substitutes), and if `α` is convex the input requirement set is convex. -/
theorem exercise_4_5_iii_shape {r : ℝ} {α α' : ℝ → ℝ}
    (hα : ∀ y, 0 < y → HasDerivAt α (α' y) y) (hneg : ∀ y, 0 < y → α' y < 0)
    (hconv : ConvexOn ℝ (Set.Ici 0) α) :
    StrictAntiOn (fun y => r + α y) (Set.Ioi 0) ∧
      Convex ℝ {p : ℝ × ℝ | 0 ≤ p.2 ∧ r + α p.2 ≤ p.1} := by
  constructor
  · refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun y hy => ((hα y hy).continuousAt.const_add r).continuousWithinAt) fun y hy => ?_
    rw [interior_Ioi] at hy
    rw [((hα y hy).const_add r).deriv]
    exact hneg y hy
  · rintro ⟨p1, p2⟩ ⟨hp2, hp⟩ ⟨q1, q2⟩ ⟨hq2, hq⟩ a b ha hb hab
    change 0 ≤ (a • (p1, p2) + b • (q1, q2)).2 ∧
      r + α (a • (p1, p2) + b • (q1, q2)).2 ≤ (a • (p1, p2) + b • (q1, q2)).1
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hp2 hq2 ⊢
    refine ⟨by positivity, ?_⟩
    have := hconv.2 (Set.mem_Ici.2 hp2) (Set.mem_Ici.2 hq2) ha hb hab
    simp only [smul_eq_mul] at this
    have h1 := mul_le_mul_of_nonneg_left hp ha
    have h2 := mul_le_mul_of_nonneg_left hq hb
    have hr : r = a * r + b * r := by rw [← add_mul, hab, one_mul]
    linarith

/-! ### A Cobb-Douglas example -/

/-- The Cobb-Douglas `2x^{1/2}(x')^{1/2}` is `2√(xx')` on the non-negative orthant. -/
theorem cobbDouglas_half {x x' : ℝ} (hx : 0 ≤ x) :
    cobbDouglas 2 (1 / 2) x x' = 2 * Real.sqrt (x * x') := by
  simp only [cobbDouglas]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul hx]
  ring

/-- A worked example of the model: `f(x, x') = 2√(xx')`, inverse demand `P(q) = 1 − q`, costs
`c = c' = 1/4`. The integrated inputs are `xᵐ = x'ᵐ = 3/16` (output `3/8`, `Πᵐ = 9/64`). Under
linear pricing `p_w = 1` the downstream monopolist chooses `(1/16, 1/4)` (output `1/4`), with
the strictly distorted ratio `1/4 < 1`; `f(·, 1)` is strictly concave on `(0, ∞)`. This
instantiates the hypotheses of `claim_4_2_2_r`, `claim_4_2_2_r_strict`,
`claim_4_2_2_r_cobbDouglas`, `claim_4_2_2_s_price`, `claim_4_2_2_t`, `claim_4_2_2_v`,
`footnote_4_16_rays` and `footnote_4_16_cobbDouglas`. -/
theorem is_instance :
    IsISIntegrated (fun q => 1 - q) (cobbDouglas 2 (1 / 2)) (1 / 4) (1 / 4) (3 / 16) (3 / 16) ∧
    IsISDownstreamChoice (fun q => 1 - q) (cobbDouglas 2 (1 / 2)) (isLinear (1 / 4) 1)
      (1 / 16) (1 / 4) ∧
    cobbDouglas 2 (1 / 2) (3 / 16) (3 / 16) = 3 / 8 ∧
    cobbDouglas 2 (1 / 2) (1 / 16) (1 / 4) = 1 / 4 ∧
    (1 / 16 : ℝ) / (1 / 4) < (3 / 16) / (3 / 16) ∧
    StrictConcaveOn ℝ (Set.Ioi 0) (fun k => cobbDouglas 2 (1 / 2) k 1) ∧
    (∀ y z y', 0 ≤ y → y ≤ z → 0 ≤ y' →
      cobbDouglas 2 (1 / 2) y y' ≤ cobbDouglas 2 (1 / 2) z y') ∧
    (∀ y y' z', 0 < y → 0 ≤ y' → y' < z' →
      cobbDouglas 2 (1 / 2) y y' < cobbDouglas 2 (1 / 2) y z') := by
  have hm : cobbDouglas 2 (1 / 2) (3 / 16) (3 / 16) = 3 / 8 := by
    rw [cobbDouglas_half (by norm_num), Real.sqrt_mul_self (by norm_num)]
    norm_num
  have hd : cobbDouglas 2 (1 / 2) (1 / 16) (1 / 4) = 1 / 4 := by
    rw [cobbDouglas_half (by norm_num), show (1 / 16 : ℝ) * (1 / 4) = 1 / 8 * (1 / 8) by norm_num,
      Real.sqrt_mul_self (by norm_num)]
    norm_num
  refine ⟨⟨by norm_num, by norm_num, fun y y' hy hy' => ?_⟩,
    ⟨by norm_num, by norm_num, Set.mem_univ _, fun y y' hy hy' _ => ?_⟩, hm, hd,
    by norm_num, ?_, ?_, ?_⟩
  · simp only [isProfit, hm, cobbDouglas_half hy]
    have hs := Real.sq_sqrt (mul_nonneg hy hy')
    have hs0 := Real.sqrt_nonneg (y * y')
    have hle : Real.sqrt (y * y') ≤ (y + y') / 2 :=
      (Real.sqrt_le_left (by positivity)).2 (by nlinarith [sq_nonneg (y - y')])
    nlinarith [sq_nonneg (Real.sqrt (y * y') - 3 / 16)]
  · simp only [isDownstreamProfit, isLinear, hd, cobbDouglas_half hy]
    have hs0 := Real.sqrt_nonneg (y * y')
    have hle : Real.sqrt (y * y') ≤ y + y' / 4 :=
      (Real.sqrt_le_left (by positivity)).2 (by nlinarith [sq_nonneg (y - y' / 4)])
    nlinarith [sq_nonneg (Real.sqrt (y * y') - 1 / 8)]
  · refine ⟨convex_Ioi 0, fun x hx z hz hxz a b ha hb hab => ?_⟩
    have h := (Real.strictConcaveOn_rpow (p := 1 / 2) (by norm_num) (by norm_num)).2
      (Set.mem_Ici.2 (Set.mem_Ioi.1 hx).le) (Set.mem_Ici.2 (Set.mem_Ioi.1 hz).le) hxz ha hb hab
    simp only [smul_eq_mul, cobbDouglas, Real.one_rpow, mul_one] at h ⊢
    linarith
  · intro y z y' hy hyz hy'
    rw [cobbDouglas_half hy, cobbDouglas_half (hy.trans hyz)]
    have := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hyz hy')
    linarith
  · intro y y' z' hy hy' hlt
    rw [cobbDouglas_half hy.le, cobbDouglas_half hy.le]
    have := Real.sqrt_lt_sqrt (mul_nonneg hy.le hy') (mul_lt_mul_of_pos_left hlt hy)
    linarith

/-! ### Welfare in Example 3 (p. 177) -/

/-- Welfare in Example 3 at the inputs `(x, x')`: consumer surplus `∫_{P(q)}^∞ D` at the final
price `P(q)`, `q = f(x, x')` (`consumerSurplusAt`, as for Example 1), plus the vertical
structure's profit `isProfit` (Tirole, §4.2.2, p. 177). Here `D` is the demand whose inverse is
`P`. -/
noncomputable def isWelfare (D P : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (c c' x x' : ℝ) : ℝ :=
  consumerSurplusAt D (P (f x x')) + isProfit P f c c' x x'

/-- **Claim** (Tirole, §4.2.2, p. 177: "The same conclusion holds for ... examples 2 and 3"),
Example 3. With constant returns, a decreasing inverse demand `P`, linear pricing `p_w > c` with
`x > 0` and positive outputs, compared with the integrated (franchise-fee, `claim_4_2_2_s`)
outcome: the vertical structure makes (weakly) more money, so does the manufacturer, consumers
face a (weakly) lower price, and consumer surplus `∫_p^∞ D` and welfare are (weakly) higher, for
any demand `D` that is non-negative and integrable above the integrated price. -/
theorem claim_4_2_2_n_example3 {D P : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {c c' pw x₁ x₁' xm xm' : ℝ}
    (hf : IsHomOne f) (hcw : c < pw) (hd : IsISDownstreamChoice P f (isLinear c' pw) x₁ x₁')
    (hm : IsISIntegrated P f c c' xm xm') (hx₁ : 0 < x₁) (hq₁ : 0 < f x₁ x₁')
    (hqm : 0 < f xm xm') (hP : AntitoneOn P (Set.Ioi 0))
    (hD0 : ∀ p, P (f xm xm') < p → 0 ≤ D p)
    (hint : MeasureTheory.IntegrableOn D (Set.Ioi (P (f xm xm')))) :
    isProfit P f c c' x₁ x₁' ≤ isProfit P f c c' xm xm' ∧
    isUpstreamProfit c c' f (isLinear c' pw) x₁ x₁' ≤ isProfit P f c c' xm xm' ∧
    P (f xm xm') ≤ P (f x₁ x₁') ∧
    consumerSurplusAt D (P (f x₁ x₁')) ≤ consumerSurplusAt D (P (f xm xm')) ∧
    isWelfare D P f c c' x₁ x₁' ≤ isWelfare D P f c c' xm xm' := by
  have hprof := hm.2.2 x₁ x₁' hd.1 hd.2.1
  have hlow := (claim_4_2_2_s_price hf hcw hd hm hx₁ hq₁ hqm hP).2
  have h0 := hd.2.2.2 0 0 le_rfl le_rfl (Set.mem_univ _)
  have hdown : 0 ≤ isDownstreamProfit P f (isLinear c' pw) x₁ x₁' := by
    simp only [isDownstreamProfit, isLinear, isHomOne_zero hf] at h0 ⊢
    linarith
  have hsum := is_downstream_add_upstream P f c c' (isLinear c' pw) x₁ x₁'
  have hCS : consumerSurplusAt D (P (f x₁ x₁')) ≤ consumerSurplusAt D (P (f xm xm')) := by
    unfold consumerSurplusAt
    refine MeasureTheory.setIntegral_mono_set hint ?_ (Set.Ioi_subset_Ioi hlow).eventuallyLE
    exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun x hx => hD0 x hx)
  refine ⟨hprof, by linarith, hlow, hCS, ?_⟩
  unfold isWelfare
  linarith

/-- **Claim** (Tirole, §4.2.2, p. 177), Example 3 instance (the data of `is_instance`): with
`P(q) = 1 − q`, its demand `D(p) = max(1 − p, 0)`, `f = 2√(xx')`, `c = c' = 1/4` and
`p_w = 1`, the final price falls from `3/4` to `5/8` and consumer surplus and welfare rise. -/
theorem claim_4_2_2_n_example3_instance :
    (∀ q : ℝ, 0 ≤ q → q ≤ 1 → max (1 - (1 - q)) 0 = q) ∧
    consumerSurplusAt (fun p => max (1 - p) 0) (3 / 4) ≤
      consumerSurplusAt (fun p => max (1 - p) 0) (5 / 8) ∧
    isWelfare (fun p => max (1 - p) 0) (fun q => 1 - q) (cobbDouglas 2 (1 / 2)) (1 / 4) (1 / 4)
        (1 / 16) (1 / 4) ≤
      isWelfare (fun p => max (1 - p) 0) (fun q => 1 - q) (cobbDouglas 2 (1 / 2)) (1 / 4) (1 / 4)
        (3 / 16) (3 / 16) := by
  obtain ⟨hm, hd, hqm, hq₁, -⟩ := is_instance
  have hI : ∀ a : ℝ, MeasureTheory.IntegrableOn (fun p : ℝ => max (1 - p) 0) (Set.Ioi a) := by
    intro a
    have h1 : MeasureTheory.IntegrableOn (fun p : ℝ => max (1 - p) 0) (Set.Icc a 1) :=
      ((continuous_const.sub continuous_id).max continuous_const).integrableOn_Icc
    have h2 : MeasureTheory.IntegrableOn (fun p : ℝ => max (1 - p) 0) (Set.Ioi 1) :=
      MeasureTheory.integrableOn_zero.congr_fun (fun x hx => by
        simp only [Set.mem_Ioi] at hx
        exact (max_eq_right (by linarith)).symm) measurableSet_Ioi
    refine (h1.union h2).mono_set fun x hx => ?_
    by_cases h : x ≤ 1
    · exact Or.inl ⟨(Set.mem_Ioi.1 hx).le, h⟩
    · exact Or.inr (Set.mem_Ioi.2 (not_le.1 h))
  have hP : AntitoneOn (fun q : ℝ => 1 - q) (Set.Ioi 0) := fun x _ y _ hxy => by
    simp only
    linarith
  have h := claim_4_2_2_n_example3 (D := fun p => max (1 - p) 0) (cobbDouglas_isHomOne 2 (1 / 2))
    (by norm_num : (1 / 4 : ℝ) < 1) hd hm (by norm_num) (by rw [hq₁]; norm_num)
    (by rw [hqm]; norm_num) hP (fun p _ => le_max_right _ _) (hI _)
  obtain ⟨-, -, -, hCS, hW⟩ := h
  simp only [hqm, hq₁] at hCS
  norm_num at hCS
  refine ⟨fun q hq hq1 => ?_, hCS, hW⟩
  rw [sub_sub_cancel]
  exact max_eq_left hq

end TIO.VerticalControl
