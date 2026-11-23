/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import MWGMarketPower.Monopoly
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The single-product monopolist

Tirole, §1.1.1, pp. 66-69.

The monopolist faces the demand `q = D(p)` and the cost `C(q)` and chooses a price `p > 0`
to maximise `p D(p) − C(D(p))`.

* `eq_1_1_foc`, `eq_1_1`: the first-order condition and the inverse elasticity rule (1.1).
* `claim_1_1_1_1_a`: marginal revenue equals marginal cost in quantities, as MWG's (12.B.4)
  (`MWG.MarketPower.eq_12_B_4`, imported).
* `claim_1_1_1_1_b`, `claim_1_1_1_1_c`: constant elasticity `q = k p^{-ε}` gives a constant Lerner
  index; with `ε = 2` and constant unit cost the price is twice the unit cost.
* `claim_1_1_1_1_d`, `claim_1_1_1_1_e`: the monopolist operates where the elasticity is at least 1
  (above 1 when marginal cost is positive); where it is below 1 revenue rises with the price.
* `eq_1_2` to `eq_1_5`, `claim_1_1_1_1_f`, `footnote_1_3`: the monopoly price is a nondecreasing
  function of marginal cost, for every selection of optimal prices.
* `claim_1_1_1_2_a`, `claim_1_3_a`: total surplus, the dead-weight loss and its decomposition.
* `claim_1_1_1_3_a` to `claim_1_1_1_3_c`, `footnote_1_6`: commodity taxation; the tax that restores
  the social optimum is the subsidy `t = D(pᶜ)/D'(pᶜ) < 0`, i.e. `t/pᶜ = −1/ε`.
* `claim_1_1_1_4_a`, `claim_1_1_1_4_b`: `R'' = 2D' + pD''`, negative when demand is concave.

Departures (docs/corrections.md): `claim_1_1_1_1_f` uses costs continuous on `[0, ∞)` and
differentiable for `q > 0`; the integral form (1.5) needs integrable marginal costs
(correction 1).
-/

namespace TIO.Monopoly

open Set

/-- The monopolist's profit at price `p`: `p D(p) − C(D(p))` (Tirole, §1.1.1.1, p. 66). -/
def priceProfit (D C : ℝ → ℝ) (p : ℝ) : ℝ := p * D p - C (D p)

/-- `pm` is a monopoly price: it maximises `p D(p) − C(D(p))` over prices `p > 0`
(Tirole, §1.1.1.1, p. 66). -/
def IsMonopolyPrice (D C : ℝ → ℝ) (pm : ℝ) : Prop :=
  0 < pm ∧ ∀ p, 0 < p → priceProfit D C p ≤ priceProfit D C pm

/-- The price elasticity of demand `ε = −D'(p) p / D(p)` (Tirole, p. 66). -/
noncomputable def elasticity (D' D p : ℝ) : ℝ := -D' * p / D

/-- The derivative of the profit in the price: `D + pD' − C'(D)D'`. -/
theorem hasDerivAt_priceProfit {D C : ℝ → ℝ} {p D' C' : ℝ} (hD : HasDerivAt D D' p)
    (hC : HasDerivAt C C' (D p)) :
    HasDerivAt (priceProfit D C) (D p + p * D' - C' * D') p := by
  have h := ((hasDerivAt_id p).mul hD).sub (hC.comp p hD)
  simp only [id, one_mul] at h
  exact h

/-- **First-order condition** (Tirole, §1.1.1.1, p. 66). At a monopoly price `pᵐ`, with
`D'(pᵐ) < 0`: `pᵐ − C'(D(pᵐ)) = −D(pᵐ)/D'(pᵐ)`. -/
theorem eq_1_1_foc {D C : ℝ → ℝ} {pm D' C' : ℝ} (hm : IsMonopolyPrice D C pm)
    (hD : HasDerivAt D D' pm) (hC : HasDerivAt C C' (D pm)) (hD' : D' < 0) :
    pm - C' = -D pm / D' := by
  have hmax : IsLocalMax (priceProfit D C) pm :=
    Filter.eventually_of_mem (Ioi_mem_nhds hm.1) (fun p hp => hm.2 p hp)
  have h0 := hmax.hasDerivAt_eq_zero (hasDerivAt_priceProfit hD hC)
  rw [eq_div_iff hD'.ne]
  linarith

/-- **Equation (1.1)**, the inverse elasticity rule (Tirole, §1.1.1.1, p. 66). At a monopoly
price with `D'(pᵐ) < 0` and `D(pᵐ) > 0`, the Lerner index equals the inverse elasticity:
`(pᵐ − C')/pᵐ = 1/ε`. -/
theorem eq_1_1 {D C : ℝ → ℝ} {pm D' C' : ℝ} (hm : IsMonopolyPrice D C pm)
    (hD : HasDerivAt D D' pm) (hC : HasDerivAt C C' (D pm)) (hD' : D' < 0) (hpos : 0 < D pm) :
    (pm - C') / pm = 1 / elasticity D' (D pm) pm := by
  have h := eq_1_1_foc hm hD hC hD'
  have hp := hm.1
  unfold elasticity
  rw [h]
  field_simp

/-- **Marginal revenue equals marginal cost** (Tirole, §1.1.1.1, p. 66):
`MR(qᵐ) ≡ P(qᵐ) + P'(qᵐ)qᵐ = C'(qᵐ)`. In quantities this is MWG's condition (12.B.4), which is
imported (`MWG.MarketPower.eq_12_B_4`): for an optimum of `P(q)q − C(q)` over `q ≥ 0` with
`P(0) > C'(0)`, the optimum is interior and marginal revenue equals marginal cost. -/
theorem claim_1_1_1_1_a {P C P' C' : ℝ → ℝ} {qm : ℝ}
    (hP : HasDerivWithinAt P (P' qm) (Ici 0) qm) (hC : HasDerivWithinAt C (C' qm) (Ici 0) qm)
    (hqm : MWG.MarketPower.IsMonopolyOptimum P C qm) (h0 : C' 0 < P 0) :
    0 < qm ∧ P qm + P' qm * qm = C' qm := by
  obtain ⟨h1, h2⟩ := MWG.MarketPower.eq_12_B_4 hP hC hqm h0
  exact ⟨h1, by linarith⟩

/-- The constant-elasticity demand `k p^{-ε}` has derivative `−ε k p^{-ε-1}`. -/
theorem hasDerivAt_constElast {k ε p : ℝ} (hp : 0 < p) :
    HasDerivAt (fun x => k * x ^ (-ε)) (k * (-ε * p ^ (-ε - 1))) p :=
  (Real.hasDerivAt_rpow_const (Or.inl hp.ne')).const_mul k

/-- **Constant elasticity** (Tirole, §1.1.1.1, p. 66). For `q = k p^{-ε}` with `k > 0`, the
elasticity is `ε` at every price. -/
theorem elasticity_constElast {k ε p : ℝ} (hk : 0 < k) (hp : 0 < p) :
    elasticity (k * (-ε * p ^ (-ε - 1))) (k * p ^ (-ε)) p = ε := by
  unfold elasticity
  have h1 : p ^ (-ε - 1) * p = p ^ (-ε) := by
    rw [Real.rpow_sub_one hp.ne']
    field_simp
  have h2 : 0 < p ^ (-ε) := Real.rpow_pos_of_pos hp _
  field_simp
  rw [← h1]
  ring

/-- **Claim** (Tirole, §1.1.1.1, p. 66). If demand is `q = k p^{-ε}` (`k > 0`, `ε > 0`), the
Lerner index at any monopoly price is the constant `1/ε`. -/
theorem claim_1_1_1_1_b {k ε pm C' : ℝ} {C : ℝ → ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hm : IsMonopolyPrice (fun x => k * x ^ (-ε)) C pm)
    (hC : HasDerivAt C C' (k * pm ^ (-ε))) :
    (pm - C') / pm = 1 / ε := by
  have hD' : k * (-ε * pm ^ (-ε - 1)) < 0 := by
    have := Real.rpow_pos_of_pos hm.1 (-ε - 1)
    have : 0 < ε * pm ^ (-ε - 1) := mul_pos hε this
    nlinarith
  have h := eq_1_1 hm (hasDerivAt_constElast hm.1) hC hD'
    (mul_pos hk (Real.rpow_pos_of_pos hm.1 _))
  rw [h, elasticity_constElast hk hm.1]

/-- **Claim** (Tirole, §1.1.1.1, p. 66). With constant returns (unit cost `c`) and demand of
elasticity 2, the monopolist charges twice the unit cost. -/
theorem claim_1_1_1_1_c {k c pm : ℝ} (hk : 0 < k)
    (hm : IsMonopolyPrice (fun x => k * x ^ (-(2 : ℝ))) (fun q => c * q) pm) :
    pm = 2 * c := by
  have hC : HasDerivAt (fun q => c * q) c (k * pm ^ (-(2 : ℝ))) := by
    simpa using (hasDerivAt_id (k * pm ^ (-(2 : ℝ)))).const_mul c
  have h := claim_1_1_1_1_b hk two_pos hm hC
  have hp := hm.1
  field_simp at h
  linarith

/-- **Claim** (Tirole, §1.1.1.1, p. 66). A monopoly operates where the elasticity of demand is
at least 1, and above 1 when marginal cost is positive. -/
theorem claim_1_1_1_1_d {D C : ℝ → ℝ} {pm D' C' : ℝ} (hm : IsMonopolyPrice D C pm)
    (hD : HasDerivAt D D' pm) (hC : HasDerivAt C C' (D pm)) (hD' : D' < 0) (hpos : 0 < D pm) :
    (0 ≤ C' → 1 ≤ elasticity D' (D pm) pm) ∧ (0 < C' → 1 < elasticity D' (D pm) pm) := by
  have h := eq_1_1_foc hm hD hC hD'
  have hp := hm.1
  have hε : elasticity D' (D pm) pm = pm / (pm - C') := by
    unfold elasticity
    rw [h]
    have : D pm ≠ 0 := hpos.ne'
    have : D' ≠ 0 := hD'.ne
    field_simp
  have hgap : 0 < pm - C' := by
    rw [h]
    exact div_pos_of_neg_of_neg (neg_neg_of_pos hpos) hD'
  rw [hε]
  constructor
  · intro hc
    rw [le_div_iff₀ hgap]
    linarith
  · intro hc
    rw [lt_div_iff₀ hgap]
    linarith

/-- **Claim** (Tirole, §1.1.1.1, p. 66). Where the elasticity is below 1, revenue `pD(p)` is
increasing in the price: its derivative `D + pD' = D(1 − ε)` is positive. -/
theorem claim_1_1_1_1_e {D : ℝ → ℝ} {p D' : ℝ} (hD : HasDerivAt D D' p)
    (hpos : 0 < D p) (hε : elasticity D' (D p) p < 1) :
    HasDerivAt (fun x => x * D x) (D p + p * D') p ∧ 0 < D p + p * D' := by
  refine ⟨?_, ?_⟩
  · have h := (hasDerivAt_id p).mul hD
    simp only [id, one_mul] at h
    exact h
  · unfold elasticity at hε
    rw [div_lt_one hpos] at hε
    linarith

/-- **Equations (1.2) and (1.3)** (Tirole, §1.1.1.1, pp. 66-67): revealed preference between
the monopoly prices for two cost functions. -/
theorem eq_1_2_and_1_3 {D C₁ C₂ : ℝ → ℝ} {p₁ p₂ : ℝ} (h₁ : IsMonopolyPrice D C₁ p₁)
    (h₂ : IsMonopolyPrice D C₂ p₂) :
    p₁ * D p₁ - C₁ (D p₁) ≥ p₂ * D p₂ - C₁ (D p₂) ∧
      p₂ * D p₂ - C₂ (D p₂) ≥ p₁ * D p₁ - C₂ (D p₁) :=
  ⟨h₁.2 p₂ h₂.1, h₂.2 p₁ h₁.1⟩

/-- **Equation (1.4)** (Tirole, p. 67): adding (1.2) and (1.3),
`[C₂(q₁ᵐ) − C₂(q₂ᵐ)] − [C₁(q₁ᵐ) − C₁(q₂ᵐ)] ≥ 0`, where `qᵢᵐ = D(pᵢᵐ)`. -/
theorem eq_1_4 {D C₁ C₂ : ℝ → ℝ} {p₁ p₂ : ℝ} (h₁ : IsMonopolyPrice D C₁ p₁)
    (h₂ : IsMonopolyPrice D C₂ p₂) :
    0 ≤ (C₂ (D p₁) - C₂ (D p₂)) - (C₁ (D p₁) - C₁ (D p₂)) := by
  obtain ⟨a, b⟩ := eq_1_2_and_1_3 h₁ h₂
  linarith

/-- If `C₂' > C₁'` on `(0, ∞)` and both costs are continuous on `[0, ∞)`, then `C₂ − C₁` is
strictly increasing on `[0, ∞)`. -/
theorem costDiff_strictMonoOn {C₁ C₂ C₁' C₂' : ℝ → ℝ}
    (hc₁ : ContinuousOn C₁ (Ici 0)) (hc₂ : ContinuousOn C₂ (Ici 0))
    (hd₁ : ∀ q, 0 < q → HasDerivAt C₁ (C₁' q) q) (hd₂ : ∀ q, 0 < q → HasDerivAt C₂ (C₂' q) q)
    (hlt : ∀ q, 0 < q → C₁' q < C₂' q) : StrictMonoOn (fun q => C₂ q - C₁ q) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) (hc₂.sub hc₁)
  intro x hx
  rw [interior_Ici] at hx
  rw [((hd₂ x hx).sub (hd₁ x hx)).deriv]
  linarith [hlt x hx]

/-- **Claim** (Tirole, §1.1.1.1, p. 67): `q₁ᵐ ≥ q₂ᵐ`. If `C₂'(q) > C₁'(q)` for all `q > 0`,
the monopoly output under `C₁` is at least that under `C₂`, for ANY monopoly prices
(`footnote_1_3`). Costs are continuous on `[0, ∞)` and differentiable for `q > 0`. -/
theorem claim_1_1_1_1_f {D C₁ C₂ C₁' C₂' : ℝ → ℝ} {p₁ p₂ : ℝ}
    (hc₁ : ContinuousOn C₁ (Ici 0)) (hc₂ : ContinuousOn C₂ (Ici 0))
    (hd₁ : ∀ q, 0 < q → HasDerivAt C₁ (C₁' q) q) (hd₂ : ∀ q, 0 < q → HasDerivAt C₂ (C₂' q) q)
    (hlt : ∀ q, 0 < q → C₁' q < C₂' q) (hD : ∀ p, 0 < p → 0 ≤ D p)
    (h₁ : IsMonopolyPrice D C₁ p₁) (h₂ : IsMonopolyPrice D C₂ p₂) : D p₂ ≤ D p₁ := by
  by_contra hcon
  push Not at hcon
  have hm := costDiff_strictMonoOn hc₁ hc₂ hd₁ hd₂ hlt
  have := hm (hD p₁ h₁.1) (hD p₂ h₂.1) hcon
  simp only at this
  linarith [eq_1_4 h₁ h₂]

/-- **Claim** (Tirole, §1.1.1.1, p. 67): the monopoly price is a nondecreasing function of
marginal cost. With demand strictly decreasing on `(0, ∞)`, `p₁ᵐ ≤ p₂ᵐ`. -/
theorem claim_1_1_1_1_g {D C₁ C₂ C₁' C₂' : ℝ → ℝ} {p₁ p₂ : ℝ}
    (hc₁ : ContinuousOn C₁ (Ici 0)) (hc₂ : ContinuousOn C₂ (Ici 0))
    (hd₁ : ∀ q, 0 < q → HasDerivAt C₁ (C₁' q) q) (hd₂ : ∀ q, 0 < q → HasDerivAt C₂ (C₂' q) q)
    (hlt : ∀ q, 0 < q → C₁' q < C₂' q) (hD : ∀ p, 0 < p → 0 ≤ D p)
    (hdec : StrictAntiOn D (Ioi 0))
    (h₁ : IsMonopolyPrice D C₁ p₁) (h₂ : IsMonopolyPrice D C₂ p₂) : p₁ ≤ p₂ := by
  by_contra hcon
  push Not at hcon
  have := hdec h₂.1 h₁.1 hcon
  linarith [claim_1_1_1_1_f hc₁ hc₂ hd₁ hd₂ hlt hD h₁ h₂]

/-- **Footnote 3** (Tirole, p. 67). The monopoly price may be nonunique; the comparison holds
for the correspondences: any optimal price for `C₂` weakly exceeds any optimal price for
`C₁`. -/
theorem footnote_1_3 {D C₁ C₂ C₁' C₂' : ℝ → ℝ}
    (hc₁ : ContinuousOn C₁ (Ici 0)) (hc₂ : ContinuousOn C₂ (Ici 0))
    (hd₁ : ∀ q, 0 < q → HasDerivAt C₁ (C₁' q) q) (hd₂ : ∀ q, 0 < q → HasDerivAt C₂ (C₂' q) q)
    (hlt : ∀ q, 0 < q → C₁' q < C₂' q) (hD : ∀ p, 0 < p → 0 ≤ D p)
    (hdec : StrictAntiOn D (Ioi 0)) :
    ∀ p₁ ∈ {p | IsMonopolyPrice D C₁ p}, ∀ p₂ ∈ {p | IsMonopolyPrice D C₂ p}, p₁ ≤ p₂ :=
  fun _ h₁ _ h₂ => claim_1_1_1_1_g hc₁ hc₂ hd₁ hd₂ hlt hD hdec h₁ h₂

/-- **Equation (1.5)** (Tirole, p. 67): `∫_{q₂ᵐ}^{q₁ᵐ} [C₂'(x) − C₁'(x)] dx ≥ 0`, for costs
differentiable everywhere with integrable marginal costs (the fundamental theorem of calculus
turns (1.4) into (1.5)). -/
theorem eq_1_5 {D C₁ C₂ C₁' C₂' : ℝ → ℝ} {p₁ p₂ : ℝ}
    (hd₁ : ∀ q, HasDerivAt C₁ (C₁' q) q) (hd₂ : ∀ q, HasDerivAt C₂ (C₂' q) q)
    (hi₁ : IntervalIntegrable C₁' MeasureTheory.volume (D p₂) (D p₁))
    (hi₂ : IntervalIntegrable C₂' MeasureTheory.volume (D p₂) (D p₁))
    (h₁ : IsMonopolyPrice D C₁ p₁) (h₂ : IsMonopolyPrice D C₂ p₂) :
    0 ≤ ∫ x in D p₂..D p₁, (C₂' x - C₁' x) := by
  rw [intervalIntegral.integral_sub hi₂ hi₁,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd₂ x) hi₂,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd₁ x) hi₁]
  linarith [eq_1_4 h₁ h₂]

/-! ### Total surplus and the dead-weight loss (§1.1.1.2) -/

/-- Gross consumer utility `∫₀^q P` (the area under the inverse demand). -/
noncomputable def grossUtility (P : ℝ → ℝ) (q : ℝ) : ℝ := ∫ x in (0 : ℝ)..q, P x

/-- Total surplus at output `q`: consumer utility minus production cost (Tirole, p. 67). -/
noncomputable def totalSurplus (P C : ℝ → ℝ) (q : ℝ) : ℝ := grossUtility P q - C q

/-- Net consumer surplus at output `q` (sold at price `P(q)`). -/
noncomputable def consumerSurplus (P : ℝ → ℝ) (q : ℝ) : ℝ := grossUtility P q - P q * q

/-- **Claim** (Tirole, §1.1.1.2, p. 67). Total surplus is the sum of consumer surplus and
profit. -/
theorem claim_1_1_1_2_a (P C : ℝ → ℝ) (q : ℝ) :
    totalSurplus P C q = consumerSurplus P q + MWG.MarketPower.monopolyProfit P C q := by
  unfold totalSurplus consumerSurplus MWG.MarketPower.monopolyProfit
  ring

/-- **Claim** (Tirole, §1.1.1.2, p. 67, figure 1.1). The dead-weight loss, the difference of
total surplus at the competitive output `qᶜ` and at the monopoly output `qᵐ`, is
`∫_{qᵐ}^{qᶜ} (P − C')`; it is positive when `qᵐ < qᶜ` and `P > C'` on `[qᵐ, qᶜ)`. -/
theorem claim_1_1_1_2_b {P C C' : ℝ → ℝ} {qm qc : ℝ} (hP : Continuous P)
    (hC : ∀ x, HasDerivAt C (C' x) x) (hC' : Continuous C') (hlt : qm < qc)
    (hgap : ∀ x ∈ Ico qm qc, C' x < P x) :
    totalSurplus P C qc - totalSurplus P C qm = (∫ x in qm..qc, (P x - C' x)) ∧
      0 < totalSurplus P C qc - totalSurplus P C qm := by
  have hPi : ∀ a b : ℝ, IntervalIntegrable P MeasureTheory.volume a b :=
    fun a b => hP.intervalIntegrable a b
  have hCi : IntervalIntegrable C' MeasureTheory.volume qm qc := hC'.intervalIntegrable _ _
  have heq : totalSurplus P C qc - totalSurplus P C qm = ∫ x in qm..qc, (P x - C' x) := by
    unfold totalSurplus grossUtility
    rw [intervalIntegral.integral_sub (hPi _ _) hCi,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hC x) hCi,
      ← intervalIntegral.integral_interval_sub_left (hPi 0 qc) (hPi 0 qm)]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    ((hP.sub hC').intervalIntegrable _ _) _ hlt
  intro x hx
  exact sub_pos.2 (hgap x ⟨hx.1.le, hx.2⟩)

/-- **Claim** (Tirole, §1.3, p. 76). The decrease in consumer surplus in moving from the
competitive output to the monopoly output exceeds the increase in profit by exactly the
dead-weight loss. -/
theorem claim_1_3_a (P C : ℝ → ℝ) (qm qc : ℝ) :
    consumerSurplus P qc - consumerSurplus P qm =
      (MWG.MarketPower.monopolyProfit P C qm - MWG.MarketPower.monopolyProfit P C qc) +
        (totalSurplus P C qc - totalSurplus P C qm) := by
  rw [claim_1_1_1_2_a P C qc, claim_1_1_1_2_a P C qm]
  ring

/-! ### Commodity taxation (§1.1.1.3) -/

/-- The monopolist's profit at producer price `p` under a unit tax `t`:
`p D(p + t) − C(D(p + t))` (Tirole, §1.1.1.3, p. 68). -/
def taxedProfit (D C : ℝ → ℝ) (t p : ℝ) : ℝ := p * D (p + t) - C (D (p + t))

/-- **Claim** (Tirole, §1.1.1.3, p. 68). At an optimal producer price `p > 0` under the tax `t`,
`D(p + t) + D'(p + t)(p − C') = 0`, equivalently
`[D(p + t) − tD'(p + t)] + D'(p + t)(p + t − C') = 0`. -/
theorem claim_1_1_1_3_a {D C : ℝ → ℝ} {t p D' C' : ℝ} (hp : 0 < p)
    (hopt : ∀ x, 0 < x → taxedProfit D C t x ≤ taxedProfit D C t p)
    (hD : HasDerivAt D D' (p + t)) (hC : HasDerivAt C C' (D (p + t))) :
    D (p + t) + D' * (p - C') = 0 ∧ (D (p + t) - t * D') + D' * (p + t - C') = 0 := by
  have hDt : HasDerivAt (fun x => D (x + t)) D' p := by
    simpa using hD.comp_add_const p t
  have hder : HasDerivAt (taxedProfit D C t) (D (p + t) + p * D' - C' * D') p := by
    have h := ((hasDerivAt_id p).mul hDt).sub (hC.comp p hDt)
    simp only [id, one_mul] at h
    exact h
  have hmax : IsLocalMax (taxedProfit D C t) p :=
    Filter.eventually_of_mem (Ioi_mem_nhds hp) (fun x hx => hopt x hx)
  have h0 := hmax.hasDerivAt_eq_zero hder
  constructor <;> linarith

/-- **Claim** (Tirole, §1.1.1.3, p. 68). To restore the social optimum the consumer price
`p + t` must equal the competitive price `pᶜ = C'(D(pᶜ))`. If the monopolist's optimal
producer price `p` under the tax `t` yields the consumer price `pᶜ`, then
`t = D(pᶜ)/D'(pᶜ)`, which is negative (a subsidy), i.e. `t/pᶜ = −1/ε`. -/
theorem claim_1_1_1_3_b {D C : ℝ → ℝ} {t p pc D' C' : ℝ} (hp : 0 < p) (hpc : 0 < pc)
    (hopt : ∀ x, 0 < x → taxedProfit D C t x ≤ taxedProfit D C t p) (hsum : p + t = pc)
    (hD : HasDerivAt D D' pc) (hC : HasDerivAt C C' (D pc)) (hcomp : pc = C')
    (hD' : D' < 0) (hpos : 0 < D pc) :
    t = D pc / D' ∧ t < 0 ∧ t / pc = -1 / elasticity D' (D pc) pc := by
  rw [← hsum] at hD hC
  obtain ⟨_, h2⟩ := claim_1_1_1_3_a hp hopt hD hC
  rw [hsum] at h2
  have ht : t = D pc / D' := by
    rw [eq_div_iff hD'.ne]
    rw [← hcomp] at h2
    linarith
  refine ⟨ht, ?_, ?_⟩
  · rw [ht]
    exact div_neg_of_pos_of_neg hpos hD'
  · rw [ht]
    unfold elasticity
    field_simp

/-- An instance of `claim_1_1_1_3_b`: demand `D(p) = 1 − p` and cost `C(q) = q/2`, so `pᶜ = 1/2`.
The subsidy `t = D(pᶜ)/D'(pᶜ) = −1/2` makes the producer price `p = 1` optimal, and the
consumer price is `pᶜ`. -/
theorem claim_1_1_1_3_b_instance :
    (∀ x, 0 < x → taxedProfit (fun y => 1 - y) (fun q => q / 2) (-1 / 2) x ≤
      taxedProfit (fun y => 1 - y) (fun q => q / 2) (-1 / 2) 1) ∧
    (1 : ℝ) + (-1 / 2) = 1 / 2 ∧ (-1 / 2 : ℝ) = (1 - 1 / 2) / (-1) := by
  refine ⟨fun x _ => ?_, by norm_num, by norm_num⟩
  unfold taxedProfit
  nlinarith [sq_nonneg (x - 1)]

/-- **Footnote 6** (Tirole, p. 69), the envelope computation. For fixed producer price `p`,
the derivative of the profit in the tax is `(p − C')D'(p + t)`, which equals `−D(p + t)` by the
first-order condition. -/
theorem footnote_1_6 {D C : ℝ → ℝ} {t p D' C' : ℝ} (hp : 0 < p)
    (hopt : ∀ x, 0 < x → taxedProfit D C t x ≤ taxedProfit D C t p)
    (hD : HasDerivAt D D' (p + t)) (hC : HasDerivAt C C' (D (p + t))) :
    HasDerivAt (fun s => taxedProfit D C s p) ((p - C') * D') t ∧
      (p - C') * D' = -D (p + t) := by
  refine ⟨?_, ?_⟩
  · have hDt : HasDerivAt (fun s => D (p + s)) D' t := by
      simpa using hD.comp_const_add p t
    have h := (hDt.const_mul p).sub (hC.comp t hDt)
    unfold taxedProfit
    exact h.congr_deriv (by ring)
  · obtain ⟨h1, _⟩ := claim_1_1_1_3_a hp hopt hD hC
    linarith

/-! ### Second-order conditions (§1.1.1.4) -/

/-- **Claim** (Tirole, §1.1.1.4, p. 69). The second derivative of revenue `R(p) = pD(p)` is
`R''(p) = 2D'(p) + pD''(p)`. -/
theorem claim_1_1_1_4_a {D D' : ℝ → ℝ} {p D'' : ℝ} (hD : ∀ x, HasDerivAt D (D' x) x)
    (hD' : HasDerivAt D' D'' p) :
    HasDerivAt (fun x => D x + x * D' x) (2 * D' p + p * D'') p ∧
      ∀ x, HasDerivAt (fun y => y * D y) (D x + x * D' x) x := by
  refine ⟨?_, fun x => ?_⟩
  · have h := (hD p).add ((hasDerivAt_id p).mul hD')
    simp only [id, one_mul] at h
    exact h.congr_deriv (by ring)
  · have h := (hasDerivAt_id x).mul (hD x)
    simp only [id, one_mul] at h
    exact h

/-- **Claim** (Tirole, §1.1.1.4, p. 69). With downward-sloping demand, `R''(p) < 0` when
demand is concave (`D'' ≤ 0`) and `p ≥ 0`. -/
theorem claim_1_1_1_4_b {D' D'' p : ℝ} (hD' : D' < 0) (hD'' : D'' ≤ 0) (hp : 0 ≤ p) :
    2 * D' + p * D'' < 0 := by
  nlinarith

end TIO.Monopoly
