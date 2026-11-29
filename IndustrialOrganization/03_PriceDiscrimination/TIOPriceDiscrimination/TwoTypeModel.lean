/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOPriceDiscrimination.ThirdDegree
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The two-type model of second-degree price discrimination

Tirole, §3.3.1, pp. 143-144 (the model used in §3.3.1.1-§3.3.1.5, §3.3.2 and §3.5.1.1).

A consumer of taste `θ` buying `q` units for the total payment `T` gets `U = θV(q) − T`, and `0`
if he does not buy (`V(0) = 0`, `V' > 0`, `V'' < 0`). Facing the marginal price `p` he buys a
quantity `q` maximising `θV(q) − pq` over `q ≥ 0` (`IsTypeDemand`); his net surplus is
`S(p) = θV(D(p)) − pD(p)` (`typeSurplus`, for a demand function `D`). A proportion `lam` of
consumers has taste `θ₁`, the rest `θ₂`; aggregate demand is `lam D₁ + (1 − lam) D₂`
(`twoTypeDemand`) and aggregate welfare `twoTypeWelfare`.

The worked example: `V(q) = (1 − (1 − q)²)/2` (`quadV`), `Dᵢ(p) = 1 − p/θᵢ` (`quadDemand`,
truncated at zero in `quadDemandCut`), `Sᵢ(p) = (θᵢ − p)²/2θᵢ` (`quadSurplus`), harmonic mean
`1/θ = lam/θ₁ + (1 − lam)/θ₂` (`harmonicMean`), `D(p) = 1 − p/θ`.

* `claim_3_3_1_a`, `claim_3_3_1_b`: the income interpretation (`θ = 1/U'(I)`, increasing in `I`).
* `footnote_3_17`: `θV(q)` satisfies the extension's conditions `∂V/∂θ > 0`, `∂²V/∂q∂θ > 0`.
* `claim_3_3_1_c`: the fixed premium affects only the decision whether to buy.
* `claim_3_3_1_d` to `claim_3_3_1_g`, `figure_3_4`: demands, surpluses (`Sᵢ(θᵢ) = 0`, surplus as
  the area under demand), harmonic-mean aggregate demand.
* Revealed-preference lemmas used later: `tt_demand_anti`, `tt_surplus_ge`, `tt_surplus_le`,
  `tt_demand_not_max_of_ne` (an interior demand at `p` is not a demand at `p' ≠ p`).

The model only uses `V(0) = 0` and the maximisation; `V' > 0` holds for the example only on
`[0, 1)` (`quadV_deriv`), which contains every quantity bought at a positive price.
-/

namespace TIO.PriceDiscrimination

open MeasureTheory

/-! ### The general two-type model -/

/-- The net surplus `θV(q) − pq` of a type-`θ` consumer buying `q` at the marginal price `p`
(Tirole, p. 144). -/
def typeNetSurplus (V : ℝ → ℝ) (θ p q : ℝ) : ℝ := θ * V q - p * q

/-- `q` is a demand of type `θ` at the marginal price `p` (Tirole, p. 144): `q ≥ 0` maximises
`θV(q) − pq` over `q ≥ 0`. -/
def IsTypeDemand (V : ℝ → ℝ) (θ p q : ℝ) : Prop :=
  0 ≤ q ∧ ∀ y, 0 ≤ y → typeNetSurplus V θ p y ≤ typeNetSurplus V θ p q

/-- The net surplus `S(p) = θV(D(p)) − pD(p)` for the demand function `D` (Tirole, p. 144). -/
def typeSurplus (V : ℝ → ℝ) (θ : ℝ) (D : ℝ → ℝ) (p : ℝ) : ℝ := typeNetSurplus V θ p (D p)

/-- Aggregate demand `D(p) = lam D₁(p) + (1 − lam) D₂(p)` (Tirole, p. 144). -/
def twoTypeDemand (lam : ℝ) (D₁ D₂ : ℝ → ℝ) (p : ℝ) : ℝ := lam * D₁ p + (1 - lam) * D₂ p

/-- Aggregate welfare when the types buy `q₁`, `q₂` at unit cost `c` (Tirole, p. 146, fn. 19):
`lam(θ₁V(q₁) − cq₁) + (1 − lam)(θ₂V(q₂) − cq₂)`. -/
def twoTypeWelfare (V : ℝ → ℝ) (θ₁ θ₂ lam c q₁ q₂ : ℝ) : ℝ :=
  lam * (θ₁ * V q₁ - c * q₁) + (1 - lam) * (θ₂ * V q₂ - c * q₂)

/-- A demand leaves a nonnegative surplus when `V(0) = 0`. -/
theorem tt_surplus_nonneg {V : ℝ → ℝ} {θ p q : ℝ} (hV0 : V 0 = 0) (h : IsTypeDemand V θ p q) :
    0 ≤ typeNetSurplus V θ p q := by
  have := h.2 0 le_rfl
  simp only [typeNetSurplus, hV0, mul_zero, sub_zero] at this
  exact this

/-- Revealed preference: the surplus at `p'` is at least that of the old bundle `q`,
`S(p') ≥ θV(q) − pq + (p − p')q`. -/
theorem tt_surplus_ge {V : ℝ → ℝ} {θ p p' q q' : ℝ} (h' : IsTypeDemand V θ p' q') (hq : 0 ≤ q) :
    typeNetSurplus V θ p q + (p - p') * q ≤ typeNetSurplus V θ p' q' := by
  have := h'.2 q hq
  unfold typeNetSurplus at *
  linarith

/-- Revealed preference: `S(p') ≤ S(p) + (p − p')q'` where `q'` is the demand at `p'`. -/
theorem tt_surplus_le {V : ℝ → ℝ} {θ p p' q q' : ℝ} (h : IsTypeDemand V θ p q)
    (h' : IsTypeDemand V θ p' q') :
    typeNetSurplus V θ p' q' ≤ typeNetSurplus V θ p q + (p - p') * q' := by
  have := h.2 q' h'.1
  unfold typeNetSurplus at *
  linarith

/-- Revealed preference: demand is nonincreasing in the marginal price. -/
theorem tt_demand_anti {V : ℝ → ℝ} {θ p p' q q' : ℝ} (h : IsTypeDemand V θ p q)
    (h' : IsTypeDemand V θ p' q') (hpp : p < p') : q' ≤ q := by
  have h1 := h.2 q' h'.1
  have h2 := h'.2 q h.1
  unfold typeNetSurplus at h1 h2
  nlinarith

/-- A positive demand `q` at `p`, with `V` differentiable at `q`, is not a demand at any other
price `p' ≠ p` (first-order condition `θV'(q) = p`). -/
theorem tt_demand_not_max_of_ne {V : ℝ → ℝ} {θ p p' q : ℝ} (hV : DifferentiableAt ℝ V q)
    (hq : 0 < q) (h : IsTypeDemand V θ p q) (hne : p' ≠ p) : ¬ IsTypeDemand V θ p' q := by
  intro h'
  have hfoc : ∀ r, IsTypeDemand V θ r q → θ * deriv V q - r = 0 := by
    intro r hr
    have hmax : IsLocalMax (fun y => θ * V y - r * y) q := by
      filter_upwards [Ioi_mem_nhds hq] with y hy
      exact hr.2 y (le_of_lt hy)
    have hd : HasDerivAt (fun y => θ * V y - r * y) (θ * deriv V q - r * 1) q :=
      (hV.hasDerivAt.const_mul θ).sub ((hasDerivAt_id q).const_mul r)
    have := hmax.hasDerivAt_eq_zero hd
    linarith
  have := hfoc p h
  have := hfoc p' h'
  exact hne (by linarith)

/-! ### Preferences and income (p. 143-144) -/

/-- **Claim** (Tirole, §3.3.1, pp. 143-144), the income interpretation. With the approximate
utility `U(I) − TU'(I) + V(q)` and `U'(I) > 0`, the consumer ranks bundles `(q, T)` exactly as
`θV(q) − T` with `θ = 1/U'(I)` (the first-order approximation itself is verbal). -/
theorem claim_3_3_1_a {V : ℝ → ℝ} {UI u1 : ℝ} (hu : 0 < u1) (q T q' T' : ℝ) :
    UI - T * u1 + V q ≤ UI - T' * u1 + V q' ↔ (1 / u1) * V q - T ≤ (1 / u1) * V q' - T' := by
  have e : ∀ x S, UI - S * u1 + V x = u1 * ((1 / u1) * V x - S) + UI := by
    intro x S; field_simp; ring
  rw [e q T, e q' T', add_le_add_iff_right, mul_le_mul_iff_of_pos_left hu]

/-- **Claim** (Tirole, §3.3.1, p. 144). With decreasing marginal utility of income
(`U'` positive and strictly decreasing), the taste parameter `θ = 1/U'(I)` is strictly
increasing in income: apparent taste differences from income differences. -/
theorem claim_3_3_1_b {U' : ℝ → ℝ} (hpos : ∀ I, 0 < U' I) (hdec : StrictAnti U') :
    StrictMono (fun I => 1 / U' I) := by
  intro I J hIJ
  exact one_div_lt_one_div_of_lt (hpos J) (hdec hIJ)

/-- **Footnote 17** (Tirole, p. 144). The preferences `θV(q) − T` are the special case
`V(q, θ) = θV(q)` of the extension to `V(q, θ) − T`, and they satisfy its conditions: for
`q > 0`, `∂V/∂θ = V(q) > 0`, and the cross partial `∂²V/∂q∂θ = V'(q) > 0` (when `V' > 0`).
That the analysis extends is verbal. -/
theorem footnote_3_17 {V : ℝ → ℝ} {v q θ : ℝ} (hV0 : V 0 = 0) (hmono : StrictMono V)
    (hq : 0 < q) (hv : HasDerivAt V v q) (hvpos : 0 < v) :
    HasDerivAt (fun t => t * V q) (V q) θ ∧ 0 < V q ∧
      HasDerivAt (fun y => θ * V y) (θ * v) q ∧ HasDerivAt (fun t => t * v) v θ ∧ 0 < v := by
  refine ⟨by simpa using (hasDerivAt_id θ).mul_const (V q), ?_, hv.const_mul θ,
    by simpa using (hasDerivAt_id θ).mul_const v, hvpos⟩
  rw [← hV0]; exact hmono hq

/-- **Claim** (Tirole, §3.3.1, p. 144). "The fixed premium affects only the decision whether to
buy". Let `q > 0` be the demand at `p` and `V(0) = 0`. Under the two-part tariff `A + pq`:
(i) if `A ≤ S(p)`, `q` is a best response; (ii) if `A > S(p)`, not buying is; (iii) every
positive best response is a demand at `p`, whatever `A`. -/
theorem claim_3_3_1_c {V : ℝ → ℝ} {θ p q A : ℝ} (hV0 : V 0 = 0) (hq : 0 < q)
    (h : IsTypeDemand V θ p q) :
    (A ≤ typeNetSurplus V θ p q → IsBestResponse (fun y => θ * V y) (twoPartTariff A p) q) ∧
      (typeNetSurplus V θ p q < A →
        IsBestResponse (fun y => θ * V y) (twoPartTariff A p) 0) ∧
      (∀ x, 0 < x → IsBestResponse (fun y => θ * V y) (twoPartTariff A p) x →
        IsTypeDemand V θ p x) := by
  have hS0 := tt_surplus_nonneg hV0 h
  have hpos : ∀ y, 0 < y → θ * V y - twoPartTariff A p y = typeNetSurplus V θ p y - A := by
    intro y hy; simp only [twoPartTariff, hy, ↓reduceIte, typeNetSurplus]; ring
  have hzero : θ * V 0 - twoPartTariff A p 0 = 0 := by
    simp [twoPartTariff, hV0]
  refine ⟨fun hA => ⟨hq.le, fun y hy => ?_⟩, fun hA => ⟨le_rfl, fun y hy => ?_⟩,
    fun x hx hbr => ⟨hx.le, fun y hy => ?_⟩⟩
  · rw [hpos q hq]
    rcases hy.lt_or_eq with hy | hy
    · rw [hpos y hy]; linarith [h.2 y hy.le]
    · rw [← hy, hzero]; linarith
  · rw [hzero]
    rcases hy.lt_or_eq with hy | hy
    · rw [hpos y hy]; linarith [h.2 y hy.le]
    · rw [← hy, hzero]
  · have hxq := hbr.2 q hq.le
    rw [hpos q hq, hpos x hx] at hxq
    rcases hy.lt_or_eq with hy | hy
    · have := hbr.2 y hy.le
      rw [hpos y hy, hpos x hx] at this
      linarith
    · have := h.2 y (le_of_eq hy)
      linarith

/-! ### The quadratic example -/

/-- The example's utility `V(q) = (1 − (1 − q)²)/2` (Tirole, p. 144). -/
noncomputable def quadV (q : ℝ) : ℝ := (1 - (1 - q) ^ 2) / 2

/-- The example's demand `Dᵢ(p) = 1 − p/θᵢ` (Tirole, p. 144). -/
noncomputable def quadDemand (θ p : ℝ) : ℝ := 1 - p / θ

/-- The example's demand truncated at zero, `max(0, 1 − p/θ)`: the demand at every price. -/
noncomputable def quadDemandCut (θ p : ℝ) : ℝ := max 0 (1 - p / θ)

/-- The example's net surplus `Sᵢ(p) = (θᵢ − p)²/2θᵢ` (Tirole, p. 144). -/
noncomputable def quadSurplus (θ p : ℝ) : ℝ := (θ - p) ^ 2 / (2 * θ)

/-- The harmonic mean `θ` of the tastes, `1/θ = lam/θ₁ + (1 − lam)/θ₂` (Tirole, p. 144). -/
noncomputable def harmonicMean (lam θ₁ θ₂ : ℝ) : ℝ := (lam / θ₁ + (1 - lam) / θ₂)⁻¹

theorem quadV_zero : quadV 0 = 0 := by norm_num [quadV]

/-- `V'(q) = 1 − q` ("linear in quantity", p. 144), positive on `q < 1`, and `V'' = −1 < 0`. -/
theorem quadV_deriv (q : ℝ) :
    HasDerivAt quadV (1 - q) q ∧ HasDerivAt (fun x : ℝ => 1 - x) (-1) q := by
  refine ⟨?_, by simpa using (hasDerivAt_id q).const_sub 1⟩
  have hfun : quadV = fun x => x - x ^ 2 / 2 := by funext x; unfold quadV; ring
  rw [hfun]
  have h := (hasDerivAt_id' q).sub ((hasDerivAt_pow 2 q).div_const 2)
  convert h using 1
  simp

theorem quadV_differentiable : Differentiable ℝ quadV := fun q => (quadV_deriv q).1.differentiableAt

theorem quadV_pos {q : ℝ} (h0 : 0 < q) (h2 : q < 2) : 0 < quadV q := by
  unfold quadV; nlinarith

/-- The example's net surplus identity: `θV(q) − pq` relative to the optimum. -/
theorem quad_netSurplus_eq {θ : ℝ} (hθ : 0 < θ) (p y : ℝ) :
    typeNetSurplus quadV θ p y = quadSurplus θ p - θ / 2 * (y - quadDemand θ p) ^ 2 := by
  unfold typeNetSurplus quadV quadSurplus quadDemand
  field_simp
  ring

/-- **Claim** (Tirole, §3.3.1, p. 144). In the example the demand of type `θ` at the marginal
price `p ≤ θ` is `D(p) = 1 − p/θ` (from `θV'(q) = θ(1 − q) = p`). -/
theorem claim_3_3_1_d {θ p : ℝ} (hθ : 0 < θ) (hp : p ≤ θ) :
    IsTypeDemand quadV θ p (quadDemand θ p) ∧ θ * (1 - quadDemand θ p) = p := by
  refine ⟨⟨?_, fun y _ => ?_⟩, ?_⟩
  · unfold quadDemand; rw [sub_nonneg, div_le_one hθ]; exact hp
  · rw [quad_netSurplus_eq hθ, quad_netSurplus_eq hθ]
    nlinarith [sq_nonneg (y - quadDemand θ p)]
  · unfold quadDemand; field_simp; ring

/-- At prices `p ≥ θ` the type does not buy. -/
theorem quad_isTypeDemand_zero {θ p : ℝ} (hθ : 0 < θ) (hp : θ ≤ p) : IsTypeDemand quadV θ p 0 := by
  refine ⟨le_rfl, fun y hy => ?_⟩
  unfold typeNetSurplus quadV
  nlinarith [sq_nonneg y]

/-- The truncated demand `max(0, 1 − p/θ)` is a demand at every price. -/
theorem quadDemandCut_isTypeDemand {θ : ℝ} (hθ : 0 < θ) (p : ℝ) :
    IsTypeDemand quadV θ p (quadDemandCut θ p) := by
  rcases le_or_gt p θ with hp | hp
  · have h1 : quadDemandCut θ p = quadDemand θ p :=
      max_eq_right (claim_3_3_1_d hθ hp).1.1
    rw [h1]; exact (claim_3_3_1_d hθ hp).1
  · have h1 : quadDemandCut θ p = 0 := by
      unfold quadDemandCut; apply max_eq_left
      rw [sub_nonpos, le_div_iff₀ hθ]; linarith
    rw [h1]; exact quad_isTypeDemand_zero hθ hp.le

theorem quadDemandCut_continuous (θ : ℝ) : Continuous (quadDemandCut θ) := by
  unfold quadDemandCut; fun_prop

/-- **Claim** (Tirole, §3.3.1, p. 144). In the example `Sᵢ(p) = θᵢV(Dᵢ(p)) − pDᵢ(p)` equals
`(θᵢ − p)²/2θᵢ`. -/
theorem claim_3_3_1_e {θ : ℝ} (hθ : 0 < θ) (p : ℝ) :
    typeSurplus quadV θ (quadDemand θ) p = quadSurplus θ p := by
  unfold typeSurplus
  rw [quad_netSurplus_eq hθ]; ring

/-- **Claim** (Tirole, §3.3.1, p. 144). `Sᵢ(θᵢ) = 0` (the rest of the parenthesis is cropped
in the source copy). -/
theorem claim_3_3_1_f (θ : ℝ) : quadSurplus θ θ = 0 := by simp [quadSurplus]

/-- **Figure 3.4** (Tirole, p. 144). The net surplus `Sᵢ(p)` is the area under the demand curve
`Dᵢ` between `p` and the choke price `θᵢ`: `Sᵢ(p) = ∫_p^{θᵢ} Dᵢ` (`consSurplus`, §3.2.2). -/
theorem figure_3_4 {θ : ℝ} (hθ : 0 < θ) (p : ℝ) :
    consSurplus (quadDemand θ) θ p = quadSurplus θ p := by
  unfold consSurplus
  have hF : ∀ x ∈ Set.uIcc p θ, HasDerivAt (fun x : ℝ => x - x ^ 2 / (2 * θ))
      (quadDemand θ x) x := by
    intro x _
    have h := (hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const (2 * θ))
    convert h using 1
    unfold quadDemand; field_simp; simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF]
  · unfold quadSurplus; field_simp; ring
  · apply Continuous.intervalIntegrable
    unfold quadDemand; fun_prop

/-- **Claim** (Tirole, §3.3.1, p. 144). With the harmonic mean `θ`, the aggregate demand is
`D(p) = lam D₁(p) + (1 − lam) D₂(p) = 1 − p/θ`. -/
theorem claim_3_3_1_g (lam θ₁ θ₂ p : ℝ) :
    twoTypeDemand lam (quadDemand θ₁) (quadDemand θ₂) p =
      quadDemand (harmonicMean lam θ₁ θ₂) p := by
  unfold twoTypeDemand quadDemand harmonicMean
  rw [div_inv_eq_mul]; ring

/-- For `0 < lam < 1` and `0 < θ₁ < θ₂`, the harmonic mean lies strictly between `θ₁` and `θ₂`. -/
theorem harmonicMean_mem {lam θ₁ θ₂ : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) (h1 : 0 < θ₁)
    (h12 : θ₁ < θ₂) : θ₁ < harmonicMean lam θ₁ θ₂ ∧ harmonicMean lam θ₁ θ₂ < θ₂ := by
  have h2 : 0 < θ₂ := h1.trans h12
  have hinv : 1 / θ₂ < 1 / θ₁ := one_div_lt_one_div_of_lt h1 h12
  have hx1 : lam / θ₁ + (1 - lam) / θ₂ < 1 / θ₁ := by
    have : lam / θ₁ + (1 - lam) / θ₂ = 1 / θ₁ - (1 - lam) * (1 / θ₁ - 1 / θ₂) := by ring
    rw [this]; nlinarith
  have hx2 : 1 / θ₂ < lam / θ₁ + (1 - lam) / θ₂ := by
    have : lam / θ₁ + (1 - lam) / θ₂ = 1 / θ₂ + lam * (1 / θ₁ - 1 / θ₂) := by ring
    rw [this]; nlinarith
  have hpos : 0 < 1 / θ₂ := by positivity
  unfold harmonicMean
  constructor
  · have := inv_strictAnti₀ (hpos.trans hx2) hx1
    simpa using this
  · have := inv_strictAnti₀ hpos hx2
    simpa using this

/-- The harmonic mean is positive for `0 ≤ lam ≤ 1` and positive tastes. -/
theorem harmonicMean_pos {lam θ₁ θ₂ : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (h1 : 0 < θ₁)
    (h2 : 0 < θ₂) : 0 < harmonicMean lam θ₁ θ₂ := by
  unfold harmonicMean
  rcases hl0.lt_or_eq with hl | hl
  · have : 0 < lam / θ₁ + (1 - lam) / θ₂ := by
      have := div_pos hl h1
      have : 0 ≤ (1 - lam) / θ₂ := div_nonneg (by linarith) h2.le
      linarith
    positivity
  · subst hl; simp only [zero_div, sub_zero, one_div, zero_add, inv_inv]; positivity

/-- Bounds on the harmonic mean for `0 ≤ lam ≤ 1` and `0 < θ₁ < θ₂`: `θ₁ ≤ θ ≤ θ₂`, with
`θ < θ₂` when `lam > 0` and `θ₁ < θ` when `lam < 1`. -/
theorem harmonicMean_bounds {lam θ₁ θ₂ : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (h1 : 0 < θ₁)
    (h12 : θ₁ < θ₂) :
    (θ₁ ≤ harmonicMean lam θ₁ θ₂ ∧ harmonicMean lam θ₁ θ₂ ≤ θ₂) ∧
      (0 < lam → harmonicMean lam θ₁ θ₂ < θ₂) ∧ (lam < 1 → θ₁ < harmonicMean lam θ₁ θ₂) := by
  have h2 : 0 < θ₂ := h1.trans h12
  have hinv : 1 / θ₂ < 1 / θ₁ := one_div_lt_one_div_of_lt h1 h12
  have e1 : lam / θ₁ + (1 - lam) / θ₂ = 1 / θ₁ - (1 - lam) * (1 / θ₁ - 1 / θ₂) := by ring
  have e2 : lam / θ₁ + (1 - lam) / θ₂ = 1 / θ₂ + lam * (1 / θ₁ - 1 / θ₂) := by ring
  have hpos : 0 < 1 / θ₂ := by positivity
  have hx1 : lam / θ₁ + (1 - lam) / θ₂ ≤ 1 / θ₁ := by rw [e1]; nlinarith
  have hx2 : 1 / θ₂ ≤ lam / θ₁ + (1 - lam) / θ₂ := by rw [e2]; nlinarith
  have hxpos : 0 < lam / θ₁ + (1 - lam) / θ₂ := lt_of_lt_of_le hpos hx2
  unfold harmonicMean
  refine ⟨⟨?_, ?_⟩, fun hl => ?_, fun hl => ?_⟩
  · simpa using inv_anti₀ hxpos hx1
  · simpa using inv_anti₀ hpos hx2
  · have hx : 1 / θ₂ < lam / θ₁ + (1 - lam) / θ₂ := by rw [e2]; nlinarith
    simpa using inv_strictAnti₀ hpos hx
  · have hx : lam / θ₁ + (1 - lam) / θ₂ < 1 / θ₁ := by rw [e1]; nlinarith
    simpa using inv_strictAnti₀ hxpos hx

/-- The harmonic mean in closed form, `θ = θ₁θ₂/(lam θ₂ + (1 − lam)θ₁)`. -/
theorem harmonicMean_eq {lam θ₁ θ₂ : ℝ} (h1 : θ₁ ≠ 0) (h2 : θ₂ ≠ 0) :
    harmonicMean lam θ₁ θ₂ = θ₁ * θ₂ / (lam * θ₂ + (1 - lam) * θ₁) := by
  unfold harmonicMean
  rw [div_add_div _ _ h1 h2, inv_div]
  ring_nf

end TIO.PriceDiscrimination
