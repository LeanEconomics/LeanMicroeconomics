import MWGMarketPower.Monopoly
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exercises 1.1-1.4 (single-product monopoly)

Tirole, §1.1.1, pp. 67-69, with the Answers and Hints, pp. 88-89.

* Exercise 1.1, constant elasticity `D(p) = p^{-ε}`, `ε > 1`, constant marginal cost `c`:
  `exercise_1_1_i` (`Wᶜ = c^{1-ε}/(ε − 1)`, attained by marginal-cost pricing),
  `exercise_1_1_ii` (the monopoly price `cε/(ε − 1)` and the welfare loss
  `WL = Wᶜ[1 − K(ε)] > 0`), `exercise_1_1_iii_ratio` (`WL/Wᶜ` strictly increasing),
  `exercise_1_1_iii_profit` (`Πᵐ/Wᶜ = ((ε − 1)/ε)^ε` strictly increasing),
  `exercise_1_1_iii_nonmonotone` (with `c = 3/5`, `WL` is neither increasing nor decreasing in
  `ε`; correction 2).
* Exercise 1.2, identical unit demands: `exercise_1_2`.
* Exercise 1.3 (i), the pass-through `dpᵐ/dc̃` for three inverse demands: `exercise_1_3_i_a`
  (`1/(1 − 1/ε)`), `exercise_1_3_i_b` (`1/(1 + δ)`), `exercise_1_3_i_c` (`1`).
* Exercise 1.4, quasi-concavity of the profit for constant elasticity `ε > 1` and convex cost:
  `exercise_1_4`; with `ε < 1` no monopoly price exists: `answer_1_4`.
-/

namespace TIO.Monopoly

open Set Real

/-! ### Two inequalities for real powers -/

/-- Tangent-line inequality for a negative exponent: `1 + a(t − 1) ≤ t^a` for `a < 0`, `t > 0`
(weighted AM-GM). -/
theorem one_add_mul_sub_le_rpow_of_neg {a t : ℝ} (ha : a < 0) (ht : 0 < t) :
    1 + a * (t - 1) ≤ t ^ a := by
  have h1a : 0 < 1 - a := by linarith
  have hw₁ : 0 ≤ -a / (1 - a) := div_nonneg (by linarith) h1a.le
  have hw₂ : 0 ≤ 1 / (1 - a) := div_nonneg zero_le_one h1a.le
  have hw : -a / (1 - a) + 1 / (1 - a) = 1 := by field_simp; ring
  have hta : 0 ≤ t ^ a := (rpow_pos_of_pos ht a).le
  have h := geom_mean_le_arith_mean2_weighted hw₁ hw₂ ht.le hta hw
  have hprod : t ^ (-a / (1 - a)) * (t ^ a) ^ (1 / (1 - a)) = 1 := by
    rw [← rpow_mul ht.le, ← rpow_add ht]
    have : -a / (1 - a) + a * (1 / (1 - a)) = 0 := by field_simp; ring
    rw [this, rpow_zero]
  rw [hprod] at h
  have h2 : 1 - a ≤ -a * t + t ^ a := by
    have := mul_le_mul_of_nonneg_left h h1a.le
    have e : (1 - a) * (-a / (1 - a) * t + 1 / (1 - a) * t ^ a) = -a * t + t ^ a := by
      field_simp
    linarith
  linarith

/-! ### Exercise 1.1 -/

/-- Consumer surplus at price `p` for the demand `p^{-ε}`: `∫_p^∞ x^{-ε} dx`. -/
noncomputable def ceCS (ε p : ℝ) : ℝ := ∫ x in Ioi p, x ^ (-ε)

/-- Total welfare at price `p` with constant marginal cost `c`: consumer surplus plus profit
(Tirole, Answers, p. 88). -/
noncomputable def ceWelfare (ε c p : ℝ) : ℝ := ceCS ε p + (p - c) * p ^ (-ε)

/-- The monopoly price `c/(1 − 1/ε) = cε/(ε − 1)` (Tirole, Answers, p. 88). -/
noncomputable def cePm (ε c : ℝ) : ℝ := c * ε / (ε - 1)

/-- The factor `K(ε) = ((2ε − 1)/(ε − 1)) (ε/(ε − 1))^{-ε}` (Tirole, Answers, p. 88). -/
noncomputable def ceK (ε : ℝ) : ℝ := (2 * ε - 1) / (ε - 1) * (ε / (ε - 1)) ^ (-ε)

/-- The welfare loss `WL = Wᶜ − Wᵐ`. -/
noncomputable def ceWL (ε c : ℝ) : ℝ := ceWelfare ε c c - ceWelfare ε c (cePm ε c)

theorem ceCS_eq {ε p : ℝ} (hε : 1 < ε) (hp : 0 < p) : ceCS ε p = p ^ (1 - ε) / (ε - 1) := by
  unfold ceCS
  rw [integral_Ioi_rpow_of_lt (by linarith) hp]
  have : -ε + 1 = 1 - ε := by ring
  rw [this]
  have h1 : (1 - ε) ≠ 0 := by linarith
  have h2 : (ε - 1) ≠ 0 := by linarith
  field_simp
  ring

/-- **Exercise 1.1 (i)** (Tirole, p. 67; Answers, p. 88). Marginal-cost pricing maximises
total welfare, and `Wᶜ = c^{1-ε}/(ε − 1)` for `ε > 1`. -/
theorem exercise_1_1_i {ε c : ℝ} (hε : 1 < ε) (hc : 0 < c) :
    (∀ p, 0 < p → ceWelfare ε c p ≤ ceWelfare ε c c) ∧
      ceWelfare ε c c = c ^ (1 - ε) / (ε - 1) := by
  have hWc : ceWelfare ε c c = c ^ (1 - ε) / (ε - 1) := by
    unfold ceWelfare
    rw [ceCS_eq hε hc]
    ring
  refine ⟨fun p hp => ?_, hWc⟩
  rw [hWc]
  unfold ceWelfare
  rw [ceCS_eq hε hp]
  set t := c / p with ht
  have htpos : 0 < t := div_pos hc hp
  have hct : c = p * t := by rw [ht]; field_simp
  have hA : 0 < p ^ (1 - ε) := rpow_pos_of_pos hp _
  have hpe : p ^ (-ε) = p ^ (1 - ε) / p := by
    rw [show (1 - ε) = -ε + 1 by ring, rpow_add_one hp.ne']
    field_simp
  have hcA : c ^ (1 - ε) = p ^ (1 - ε) * t ^ (1 - ε) := by
    rw [hct, mul_rpow hp.le htpos.le]
  have key := one_add_mul_sub_le_rpow_of_neg (show 1 - ε < 0 by linarith) htpos
  rw [hpe, hcA]
  have hε1 : 0 < ε - 1 := by linarith
  rw [div_add' _ _ _ hε1.ne', div_le_div_iff_of_pos_right hε1]
  have e : p ^ (1 - ε) + (p - c) * (p ^ (1 - ε) / p) * (ε - 1) =
      p ^ (1 - ε) * (1 + (1 - ε) * (t - 1)) := by
    rw [hct]; field_simp; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left key hA.le

/-- The monopoly price `cε/(ε − 1)` maximises the profit `(p − c)p^{-ε}` (Tirole, Answers,
p. 88). -/
theorem cePm_isMonopolyPrice {ε c : ℝ} (hε : 1 < ε) (hc : 0 < c) :
    0 < cePm ε c ∧ ∀ p, 0 < p → (p - c) * p ^ (-ε) ≤ (cePm ε c - c) * cePm ε c ^ (-ε) := by
  have hε1 : 0 < ε - 1 := by linarith
  have hpm : 0 < cePm ε c := div_pos (mul_pos hc (by linarith)) hε1
  refine ⟨hpm, fun p hp => ?_⟩
  set pm := cePm ε c with hpmdef
  set t := p / pm with ht
  have htpos : 0 < t := div_pos hp hpm
  have hpt : p = pm * t := by rw [ht]; field_simp
  have hcpm : c = pm * (ε - 1) / ε := by
    rw [hpmdef]; unfold cePm; field_simp
  have bern := one_add_mul_self_le_rpow_one_add (show -1 ≤ t - 1 by linarith) hε.le
  rw [show 1 + (t - 1) = t by ring] at bern
  have hX : 0 < pm ^ (-ε) := rpow_pos_of_pos hpm _
  have hpe : p ^ (-ε) = pm ^ (-ε) * t ^ (-ε) := by rw [hpt, mul_rpow hpm.le htpos.le]
  have htt : t ^ ε * t ^ (-ε) = 1 := by
    rw [← rpow_add htpos]; simp
  have hT : 0 < t ^ (-ε) := rpow_pos_of_pos htpos _
  rw [hpe]
  have hlhs : (p - c) = pm / ε * (1 + ε * (t - 1)) := by
    rw [hpt, hcpm]; field_simp; ring
  have hrhs : (pm - c) = pm / ε := by rw [hcpm]; field_simp; ring
  rw [hlhs, hrhs]
  have hpe0 : 0 ≤ pm / ε := (div_pos hpm (by linarith)).le
  calc pm / ε * (1 + ε * (t - 1)) * (pm ^ (-ε) * t ^ (-ε))
      ≤ pm / ε * t ^ ε * (pm ^ (-ε) * t ^ (-ε)) := by
        apply mul_le_mul_of_nonneg_right _ (mul_pos hX hT).le
        exact mul_le_mul_of_nonneg_left bern hpe0
    _ = pm / ε * pm ^ (-ε) := by
        rw [show pm / ε * t ^ ε * (pm ^ (-ε) * t ^ (-ε)) =
          pm / ε * pm ^ (-ε) * (t ^ ε * t ^ (-ε)) by ring, htt, mul_one]

/-- `K(ε) < 1` for `ε > 1` (strict Bernoulli). -/
theorem ceK_lt_one {ε : ℝ} (hε : 1 < ε) : ceK ε < 1 := by
  have hε1 : 0 < ε - 1 := by linarith
  have hs : (0 : ℝ) < 1 / (ε - 1) := by positivity
  have bern := one_add_mul_self_lt_rpow_one_add (show -1 ≤ 1 / (ε - 1) by linarith) hs.ne' hε
  have hr : 1 + 1 / (ε - 1) = ε / (ε - 1) := by field_simp; ring
  rw [hr] at bern
  have hrpos : 0 < ε / (ε - 1) := div_pos (by linarith) hε1
  have hpow : 0 < (ε / (ε - 1)) ^ ε := rpow_pos_of_pos hrpos _
  unfold ceK
  rw [rpow_neg hrpos.le, ← div_eq_mul_inv, div_div, div_lt_one (mul_pos hε1 hpow)]
  have : 1 + ε * (1 / (ε - 1)) = (2 * ε - 1) / (ε - 1) := by field_simp; ring
  rw [this] at bern
  rw [div_lt_iff₀ hε1] at bern
  linarith

/-- **Exercise 1.1 (ii)** (Tirole, p. 67; Answers, p. 88). The welfare loss under monopoly is
`WL = (c^{1-ε}/(ε − 1)) [1 − ((2ε − 1)/(ε − 1)) (ε/(ε − 1))^{-ε}] > 0`. -/
theorem exercise_1_1_ii {ε c : ℝ} (hε : 1 < ε) (hc : 0 < c) :
    ceWL ε c = c ^ (1 - ε) / (ε - 1) * (1 - ceK ε) ∧ 0 < ceWL ε c := by
  have hε1 : 0 < ε - 1 := by linarith
  have hr : 0 < ε / (ε - 1) := div_pos (by linarith) hε1
  have hpm := (cePm_isMonopolyPrice hε hc).1
  have hWm : ceWelfare ε c (cePm ε c) = c ^ (1 - ε) / (ε - 1) * ceK ε := by
    unfold ceWelfare ceK
    rw [ceCS_eq hε hpm]
    have hpmr : cePm ε c = c * (ε / (ε - 1)) := by unfold cePm; ring
    rw [hpmr, mul_rpow hc.le hr.le, mul_rpow hc.le hr.le,
      show (1 - ε) = 1 + -ε by ring, rpow_add hc, rpow_add hr, rpow_one, rpow_one]
    field_simp
    ring
  have heq : ceWL ε c = c ^ (1 - ε) / (ε - 1) * (1 - ceK ε) := by
    unfold ceWL
    rw [hWm, (exercise_1_1_i hε hc).2]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have := ceK_lt_one hε
  have : 0 < c ^ (1 - ε) / (ε - 1) := div_pos (rpow_pos_of_pos hc _) hε1
  nlinarith

/-- The logarithm of `K`: `ln(2ε − 1) − ln(ε − 1) − ε(ln ε − ln(ε − 1))` (Tirole, p. 88). -/
noncomputable def ceLogK (ε : ℝ) : ℝ := log (2 * ε - 1) - log (ε - 1) - ε * (log ε - log (ε - 1))

theorem ceK_eq_exp {ε : ℝ} (hε : 1 < ε) : ceK ε = exp (ceLogK ε) := by
  have hε1 : 0 < ε - 1 := by linarith
  have hr : 0 < ε / (ε - 1) := div_pos (by linarith) hε1
  have e1 : (2 * ε - 1) / (ε - 1) = exp (log (2 * ε - 1) - log (ε - 1)) := by
    rw [← log_div (by linarith) hε1.ne', exp_log (div_pos (by linarith) hε1)]
  unfold ceK ceLogK
  rw [rpow_def_of_pos hr, e1, ← exp_add, log_div (by linarith) hε1.ne']
  ring_nf

/-- `ln(ε/(ε − 1)) > 2/(2ε − 1)` for `ε > 1`, from the series of `ln((1 + u)/(1 − u))`. -/
theorem log_ratio_gt {ε : ℝ} (hε : 1 < ε) : 2 / (2 * ε - 1) < log ε - log (ε - 1) := by
  have hε1 : 0 < ε - 1 := by linarith
  set u := 1 / (2 * ε - 1) with hu
  have hupos : 0 < u := by rw [hu]; apply div_pos one_pos; linarith
  have hu1 : u < 1 := by rw [hu, div_lt_one (by linarith)]; linarith
  have habs : |u| < 1 := by rw [abs_of_pos hupos]; exact hu1
  have hs := hasSum_log_sub_log_of_abs_lt_one habs
  have hle := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity) hs
  have h2e : (2 * ε - 1) ≠ 0 := by linarith
  have hlog : log (1 + u) - log (1 - u) = log ε - log (ε - 1) := by
    rw [← log_div (by linarith) (by linarith), ← log_div (by linarith) hε1.ne']
    congr 1
    have e1 : 1 + u = 2 * ε / (2 * ε - 1) := by rw [hu]; field_simp; ring
    have e2 : 1 - u = 2 * (ε - 1) / (2 * ε - 1) := by rw [hu]; field_simp; ring
    rw [e1, e2]
    field_simp
  rw [hlog] at hle
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hle
  have : 2 / (2 * ε - 1) = 2 * u := by rw [hu]; ring
  rw [this]
  have h3 : 0 < u ^ 3 := by positivity
  norm_num at hle
  nlinarith

/-- The derivative of `ln K`: `2/(2ε − 1) − (ln ε − ln(ε − 1))` (Tirole, p. 88). -/
theorem hasDerivAt_ceLogK {ε : ℝ} (hε : 1 < ε) :
    HasDerivAt ceLogK (2 / (2 * ε - 1) - (log ε - log (ε - 1))) ε := by
  have hε1 : (ε - 1) ≠ 0 := by linarith
  have h2 : (2 * ε - 1) ≠ 0 := by linarith
  have hε0 : ε ≠ 0 := by linarith
  have d1 : HasDerivAt (fun x => log (2 * x - 1)) (2 / (2 * ε - 1)) ε := by
    have := (((hasDerivAt_id ε).const_mul 2).sub_const 1).log h2
    simpa using this
  have d2 : HasDerivAt (fun x => log (x - 1)) (1 / (ε - 1)) ε := by
    have := ((hasDerivAt_id ε).sub_const 1).log hε1
    simpa using this
  have d3 : HasDerivAt (fun x => log x) (1 / ε) ε := by
    simpa using hasDerivAt_log hε0
  have h := (d1.sub d2).sub ((hasDerivAt_id ε).mul (d3.sub d2))
  unfold ceLogK
  refine h.congr_deriv ?_
  simp only [Pi.sub_apply, id]
  field_simp
  ring

/-- **Exercise 1.1 (iii)**, first part (Tirole, p. 67; Answers, p. 88). The relative
dead-weight loss `WL/Wᶜ = 1 − K(ε)` increases strictly with `ε` on `(1, ∞)`. -/
theorem exercise_1_1_iii_ratio {c : ℝ} (hc : 0 < c) :
    (∀ ε, 1 < ε → ceWL ε c / ceWelfare ε c c = 1 - ceK ε) ∧
      StrictMonoOn (fun ε => 1 - ceK ε) (Ioi 1) := by
  refine ⟨fun ε hε => ?_, ?_⟩
  · rw [(exercise_1_1_ii hε hc).1, (exercise_1_1_i hε hc).2]
    have : 0 < c ^ (1 - ε) / (ε - 1) := div_pos (rpow_pos_of_pos hc _) (by linarith)
    exact mul_div_cancel_left₀ _ this.ne'
  · have hanti : StrictAntiOn ceLogK (Ioi 1) := by
      apply strictAntiOn_of_deriv_neg (convex_Ioi 1)
      · intro x hx
        exact (hasDerivAt_ceLogK hx).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ioi] at hx
        rw [(hasDerivAt_ceLogK hx).deriv]
        linarith [log_ratio_gt hx]
    intro a ha b hb hab
    simp only
    rw [ceK_eq_exp (mem_Ioi.1 ha), ceK_eq_exp (mem_Ioi.1 hb)]
    have := hanti ha hb hab
    linarith [exp_lt_exp.2 this]

/-- The monopoly profit `Πᵐ = (pᵐ − c)(pᵐ)^{-ε}`. -/
noncomputable def ceProfit (ε c : ℝ) : ℝ := (cePm ε c - c) * cePm ε c ^ (-ε)

/-- **Exercise 1.1 (iii)**, last part (Tirole, p. 67; Answers, p. 88). The fraction of the
potential surplus captured by the monopolist is `Πᵐ/Wᶜ = ε^{-ε}/(ε − 1)^{-ε} = ((ε − 1)/ε)^ε`,
strictly increasing in `ε` on `(1, ∞)`. -/
theorem exercise_1_1_iii_profit {c : ℝ} (hc : 0 < c) :
    (∀ ε, 1 < ε → ceProfit ε c / ceWelfare ε c c = ε ^ (-ε) / (ε - 1) ^ (-ε) ∧
      ε ^ (-ε) / (ε - 1) ^ (-ε) = ((ε - 1) / ε) ^ ε) ∧
      StrictMonoOn (fun ε : ℝ => ((ε - 1) / ε) ^ ε) (Ioi 1) := by
  refine ⟨fun ε hε => ?_, ?_⟩
  · have hε1 : 0 < ε - 1 := by linarith
    have hε0 : 0 < ε := by linarith
    have hr : 0 < ε / (ε - 1) := div_pos hε0 hε1
    have h2 : ε ^ (-ε) / (ε - 1) ^ (-ε) = ((ε - 1) / ε) ^ ε := by
      rw [rpow_neg hε0.le, rpow_neg hε1.le, div_rpow hε1.le hε0.le]
      field_simp
    refine ⟨?_, h2⟩
    unfold ceProfit
    rw [(exercise_1_1_i hε hc).2, ← div_rpow hε0.le hε1.le]
    have hpmr : cePm ε c = c * (ε / (ε - 1)) := by unfold cePm; ring
    rw [hpmr, mul_rpow hc.le hr.le, show (1 - ε) = 1 + -ε by ring, rpow_add hc, rpow_one]
    have : 0 < c ^ (-ε) := rpow_pos_of_pos hc _
    have : 0 < (ε / (ε - 1)) ^ (-ε) := rpow_pos_of_pos hr _
    field_simp
    ring
  · have hf : ∀ x, 1 < x → ((x - 1) / x) ^ x = exp (x * (log (x - 1) - log x)) := by
      intro x hx
      rw [rpow_def_of_pos (div_pos (by linarith) (by linarith)),
        log_div (by linarith) (by linarith)]
      ring_nf
    have hd : ∀ x, 1 < x → HasDerivAt (fun y => y * (log (y - 1) - log y))
        ((log (x - 1) - log x) + 1 / (x - 1)) x := by
      intro x hx
      have hx1 : (x - 1) ≠ 0 := by linarith
      have hx0 : x ≠ 0 := by linarith
      have d2 : HasDerivAt (fun y => log (y - 1)) (1 / (x - 1)) x := by
        simpa using ((hasDerivAt_id x).sub_const 1).log hx1
      have d3 : HasDerivAt (fun y => log y) (1 / x) x := by simpa using hasDerivAt_log hx0
      have h := (hasDerivAt_id x).mul (d2.sub d3)
      refine h.congr_deriv ?_
      simp only [Pi.sub_apply, id]
      field_simp
      ring
    have hmono : StrictMonoOn (fun y => y * (log (y - 1) - log y)) (Ioi 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioi 1)
      · intro x hx
        exact (hd x hx).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ioi] at hx
        rw [(hd x hx).deriv]
        have hx1 : 0 < x - 1 := by linarith [mem_Ioi.1 hx]
        have hlt := log_lt_sub_one_of_pos (div_pos (by linarith) hx1)
          (show x / (x - 1) ≠ 1 by
            intro h; rw [div_eq_one_iff_eq hx1.ne'] at h; linarith)
        rw [log_div (by linarith) hx1.ne'] at hlt
        have : x / (x - 1) - 1 = 1 / (x - 1) := by field_simp; ring
        linarith
    intro a ha b hb hab
    simp only
    rw [hf a (mem_Ioi.1 ha), hf b (mem_Ioi.1 hb)]
    exact exp_lt_exp.2 (hmono ha hb hab)

theorem rpow_neg_nat {x : ℝ} (hx : 0 < x) (n : ℕ) : x ^ (-(n : ℝ)) = (x ^ n)⁻¹ := by
  rw [rpow_neg hx.le, rpow_natCast]

/-- **Exercise 1.1 (iii)**, middle part (Tirole, p. 67; Answers, p. 88: "WL is nonmonotonic
in ε"). The claim depends on `c`; with `c = 3/5`, `WL(2) = 5/12`, `WL(3) = 175/486` and
`WL(4) = 8375/20736`, so `WL` is neither increasing nor decreasing in `ε` (correction 2). -/
theorem exercise_1_1_iii_nonmonotone :
    ceWL 2 (3 / 5) = 5 / 12 ∧ ceWL 3 (3 / 5) = 175 / 486 ∧ ceWL 4 (3 / 5) = 8375 / 20736 ∧
      ¬ MonotoneOn (fun ε => ceWL ε (3 / 5)) (Ioi 1) ∧
      ¬ AntitoneOn (fun ε => ceWL ε (3 / 5)) (Ioi 1) := by
  have hc : (0 : ℝ) < 3 / 5 := by norm_num
  have e2 : ceWL 2 (3 / 5) = 5 / 12 := by
    rw [(exercise_1_1_ii (by norm_num) hc).1]
    unfold ceK
    rw [show (1 : ℝ) - 2 = -((1 : ℕ) : ℝ) by norm_num, show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      rpow_neg_nat hc, rpow_neg_nat (by norm_num)]
    norm_num
  have e3 : ceWL 3 (3 / 5) = 175 / 486 := by
    rw [(exercise_1_1_ii (by norm_num) hc).1]
    unfold ceK
    rw [show (1 : ℝ) - 3 = -((2 : ℕ) : ℝ) by norm_num, show -(3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      rpow_neg_nat hc, rpow_neg_nat (by norm_num)]
    norm_num
  have e4 : ceWL 4 (3 / 5) = 8375 / 20736 := by
    rw [(exercise_1_1_ii (by norm_num) hc).1]
    unfold ceK
    rw [show (1 : ℝ) - 4 = -((3 : ℕ) : ℝ) by norm_num, show -(4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num,
      rpow_neg_nat hc, rpow_neg_nat (by norm_num)]
    norm_num
  refine ⟨e2, e3, e4, fun h => ?_, fun h => ?_⟩
  · have := h (show (2 : ℝ) ∈ Ioi 1 by norm_num) (show (3 : ℝ) ∈ Ioi 1 by norm_num)
      (by norm_num)
    simp only [e2, e3] at this
    norm_num at this
  · have := h (show (3 : ℝ) ∈ Ioi 1 by norm_num) (show (4 : ℝ) ∈ Ioi 1 by norm_num)
      (by norm_num)
    simp only [e3, e4] at this
    norm_num at this

/-! ### Exercise 1.2 -/

/-- Unit demands: `N` identical consumers each buy one unit if the price is at most their
valuation `s̄` (Tirole, Exercise 1.2, p. 67). -/
noncomputable def unitDemand (N sbar p : ℝ) : ℝ := if p ≤ sbar then N else 0

/-- Total surplus at price `p` with unit cost `c`: each buyer contributes `s̄ − c`. -/
noncomputable def unitWelfare (N sbar c p : ℝ) : ℝ := if p ≤ sbar then N * (sbar - c) else 0

/-- **Exercise 1.2** (Tirole, p. 67; Answers, p. 88). With `N > 0` identical consumers of
valuation `s̄` and constant unit cost `c ≤ s̄`, the monopoly price is `s̄`; the quantity sold
is the number of consumers, the same as under marginal-cost pricing, so total surplus is
maximal and there is no welfare loss; monopoly pricing transfers `s̄ − c` per consumer from
the consumers to the firm. -/
theorem exercise_1_2 {N sbar c : ℝ} (hN : 0 < N) (hs : 0 < sbar) (hc : c ≤ sbar) :
    IsMonopolyPrice (unitDemand N sbar) (fun q => c * q) sbar ∧
      unitDemand N sbar sbar = unitDemand N sbar c ∧
      (∀ p, unitWelfare N sbar c p ≤ unitWelfare N sbar c sbar) ∧
      unitWelfare N sbar c sbar = unitWelfare N sbar c c ∧
      priceProfit (unitDemand N sbar) (fun q => c * q) sbar = N * (sbar - c) := by
  have hprof : priceProfit (unitDemand N sbar) (fun q => c * q) sbar = N * (sbar - c) := by
    unfold priceProfit unitDemand
    simp only [le_refl, ↓reduceIte]
    ring
  refine ⟨⟨hs, fun p _ => ?_⟩, ?_, fun p => ?_, ?_, hprof⟩
  · rw [hprof]
    unfold priceProfit unitDemand
    split_ifs with h
    · nlinarith
    · nlinarith
  · unfold unitDemand
    simp [hc]
  · unfold unitWelfare
    split_ifs <;> nlinarith
  · unfold unitWelfare
    simp [hc]

/-! ### Exercise 1.3 (i) -/

/-- The monopolist's profit in quantities with constant marginal cost `c̃`. -/
def quantityProfit (P : ℝ → ℝ) (ct q : ℝ) : ℝ := P q * q - ct * q

/-- **Exercise 1.3 (i)**, first demand (Tirole, p. 68; Answers, p. 88). For `p = q^{-1/ε}`
(`ε > 1`) and marginal cost `c̃ > 0`, the output `qᵐ = (c̃ε/(ε − 1))^{-ε}` maximises profit, the
monopoly price is `pᵐ(c̃) = c̃/(1 − 1/ε)`, and `dpᵐ/dc̃ = 1/(1 − 1/ε)`. -/
theorem exercise_1_3_i_a {ε ct : ℝ} (hε : 1 < ε) (hct : 0 < ct) :
    (∀ q, 0 < q → quantityProfit (fun x => x ^ (-1 / ε)) ct q ≤
      quantityProfit (fun x => x ^ (-1 / ε)) ct (cePm ε ct ^ (-ε))) ∧
      (cePm ε ct ^ (-ε)) ^ (-1 / ε) = ct / (1 - 1 / ε) ∧
      HasDerivAt (fun x => x / (1 - 1 / ε)) (1 / (1 - 1 / ε)) ct := by
  have hε0 : 0 < ε := by linarith
  obtain ⟨hpm, hmax⟩ := cePm_isMonopolyPrice hε hct
  have hinv : ∀ p : ℝ, 0 < p → (p ^ (-ε)) ^ (-1 / ε) = p := by
    intro p hp
    rw [← rpow_mul hp.le]
    have : -ε * (-1 / ε) = 1 := by field_simp
    rw [this, rpow_one]
  have hprof : ∀ p : ℝ, 0 < p → quantityProfit (fun x => x ^ (-1 / ε)) ct (p ^ (-ε)) =
      (p - ct) * p ^ (-ε) := by
    intro p hp
    unfold quantityProfit
    simp only
    rw [hinv p hp]
    ring
  refine ⟨fun q hq => ?_, ?_, ?_⟩
  · set p := q ^ (-1 / ε) with hp
    have hppos : 0 < p := rpow_pos_of_pos hq _
    have hq' : q = p ^ (-ε) := by
      rw [hp, ← rpow_mul hq.le]
      have : -1 / ε * -ε = 1 := by field_simp
      rw [this, rpow_one]
    rw [hq', hprof p hppos, hprof _ hpm]
    exact hmax p hppos
  · rw [hinv _ hpm]
    unfold cePm
    field_simp
  · simpa using (hasDerivAt_id ct).div_const (1 - 1 / ε)

/-- **Exercise 1.3 (i)**, second demand (Tirole, p. 68; Answers, p. 88). For `p = α − βq^δ`
(`β, δ > 0`, `α > c̃`), the output with `βqᵐ^δ = (α − c̃)/(1 + δ)` maximises profit, the price
is `pᵐ(c̃) = (αδ + c̃)/(1 + δ)`, and `dpᵐ/dc̃ = 1/(1 + δ)`. -/
theorem exercise_1_3_i_b {α β δ ct : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (hα : ct < α) :
    (∀ q, 0 < q → quantityProfit (fun x => α - β * x ^ δ) ct q ≤
      quantityProfit (fun x => α - β * x ^ δ) ct (((α - ct) / (β * (1 + δ))) ^ (1 / δ))) ∧
      α - β * (((α - ct) / (β * (1 + δ))) ^ (1 / δ)) ^ δ = (α * δ + ct) / (1 + δ) ∧
      HasDerivAt (fun x => (α * δ + x) / (1 + δ)) (1 / (1 + δ)) ct := by
  set A := (α - ct) / (β * (1 + δ)) with hA
  have hApos : 0 < A := div_pos (by linarith) (by positivity)
  set qm := A ^ (1 / δ) with hqm
  have hqmpos : 0 < qm := rpow_pos_of_pos hApos _
  have hqmδ : qm ^ δ = A := by
    rw [hqm, ← rpow_mul hApos.le]
    have : 1 / δ * δ = 1 := by field_simp
    rw [this, rpow_one]
  refine ⟨fun q hq => ?_, ?_, ?_⟩
  · unfold quantityProfit
    simp only
    set t := q / qm with ht
    have htpos : 0 < t := div_pos hq hqmpos
    have hqt : q = qm * t := by rw [ht]; field_simp
    have bern := one_add_mul_self_le_rpow_one_add (show -1 ≤ t - 1 by linarith)
      (show 1 ≤ 1 + δ by linarith)
    rw [show 1 + (t - 1) = t by ring] at bern
    have hq1 : q ^ δ * q = qm ^ δ * qm * t ^ (1 + δ) := by
      rw [hqt, mul_rpow hqmpos.le htpos.le, rpow_add htpos, rpow_one]
      ring
    have hqm1 : qm ^ δ * qm * β * (1 + δ) = (α - ct) * qm := by
      rw [hqmδ, hA]; field_simp
    have key : (α - β * q ^ δ) * q - ct * q ≤ (α - β * qm ^ δ) * qm - ct * qm := by
      have e1 : (α - β * q ^ δ) * q - ct * q = (α - ct) * q - β * (q ^ δ * q) := by ring
      rw [e1, hq1]
      have hX : 0 < qm ^ δ * qm := mul_pos (rpow_pos_of_pos hqmpos _) hqmpos
      have := mul_le_mul_of_nonneg_left bern (mul_pos hβ hX).le
      have e3 : (α - β * qm ^ δ) * qm - ct * qm = (α - ct) * qm - β * (qm ^ δ * qm) := by ring
      rw [e3]
      have hq2 : (α - ct) * q = (α - ct) * qm * t := by rw [hqt]; ring
      rw [hq2]
      nlinarith
    exact key
  · rw [hqmδ, hA]
    field_simp
    ring
  · simpa using ((hasDerivAt_id ct).const_add (α * δ)).div_const (1 + δ)

/-- **Exercise 1.3 (i)**, third demand (Tirole, p. 68; Answers, p. 88). For `p = a − b ln q`
(`b > 0`), the output `qᵐ = exp((a − c̃ − b)/b)` maximises profit, the price is
`pᵐ(c̃) = c̃ + b`, and `dpᵐ/dc̃ = 1`. -/
theorem exercise_1_3_i_c {a b ct : ℝ} (hb : 0 < b) :
    (∀ q, 0 < q → quantityProfit (fun x => a - b * log x) ct q ≤
      quantityProfit (fun x => a - b * log x) ct (exp ((a - ct - b) / b))) ∧
      a - b * log (exp ((a - ct - b) / b)) = ct + b ∧
      HasDerivAt (fun x => x + b) 1 ct := by
  set qm := exp ((a - ct - b) / b) with hqm
  have hqmpos : 0 < qm := exp_pos _
  have hlog : log qm = (a - ct - b) / b := by rw [hqm, log_exp]
  refine ⟨fun q hq => ?_, ?_, ?_⟩
  · unfold quantityProfit
    simp only
    have hl := one_sub_inv_le_log_of_pos (div_pos hq hqmpos)
    rw [log_div hq.ne' hqmpos.ne', inv_div] at hl
    have hmul := mul_le_mul_of_nonneg_left hl hq.le
    have e : q * (1 - qm / q) = q - qm := by field_simp
    rw [e] at hmul
    have hlb : b * log qm = a - ct - b := by rw [hlog]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left hmul hb.le]
  · rw [hlog]; field_simp; ring
  · simpa using (hasDerivAt_id ct).add_const b

/-! ### Exercise 1.4 -/

/-- **Exercise 1.4** (Tirole, p. 69; Answers, p. 89). With constant-elasticity demand
`D(p) = p^{-ε}`, `ε > 1`, and a cost function convex on `[0, ∞)`, the monopolist's profit
`p D(p) − C(D(p))` is quasi-concave in the price on `(0, ∞)`. (Proof: in the quantity
`q = p^{-ε}` the profit is `q^{1-1/ε} − C(q)`, concave; `p ↦ p^{-ε}` is monotone, so the
upper level sets in `p` are intervals.) -/
theorem exercise_1_4 {ε : ℝ} {C : ℝ → ℝ} (hε : 1 < ε) (hC : ConvexOn ℝ (Ici 0) C) :
    QuasiconcaveOn ℝ (Ioi 0) (priceProfit (fun p => p ^ (-ε)) C) := by
  have hε0 : 0 < ε := by linarith
  have hb0 : 0 ≤ 1 - 1 / ε := by
    rw [sub_nonneg, div_le_one hε0]; exact hε.le
  have hb1 : 1 - 1 / ε ≤ 1 := by
    have : 0 < 1 / ε := by positivity
    linarith
  set g : ℝ → ℝ := fun q => q ^ (1 - 1 / ε) - C q with hg
  have hgc : ConcaveOn ℝ (Ici 0) g := (concaveOn_rpow hb0 hb1).sub hC
  have hgq : QuasiconcaveOn ℝ (Ici 0) g := hgc.quasiconcaveOn
  have hcomp : ∀ p, 0 < p → priceProfit (fun p => p ^ (-ε)) C p = g (p ^ (-ε)) := by
    intro p hp
    unfold priceProfit
    simp only [hg]
    rw [← rpow_mul hp.le]
    have : -ε * (1 - 1 / ε) = -ε + 1 := by field_simp; ring
    rw [this, rpow_add_one hp.ne']
    ring
  intro r
  rw [convex_iff_ordConnected]
  refine ⟨fun x hx y hy z hz => ?_⟩
  have hx0 : 0 < x := hx.1
  have hz0 : 0 < z := lt_of_lt_of_le hx0 hz.1
  refine ⟨hz0, ?_⟩
  have hxr := hx.2
  have hyr := hy.2
  rw [hcomp x hx0] at hxr
  rw [hcomp y hy.1] at hyr
  rw [hcomp z hz0]
  have hset := hgq r
  rw [convex_iff_ordConnected] at hset
  have hmx : y ^ (-ε) ≤ z ^ (-ε) := rpow_le_rpow_of_nonpos hz0 hz.2 (by linarith)
  have hmz : z ^ (-ε) ≤ x ^ (-ε) := rpow_le_rpow_of_nonpos hx0 hz.1 (by linarith)
  have hmem := hset.out ⟨(rpow_pos_of_pos hy.1 _).le, hyr⟩ ⟨(rpow_pos_of_pos hx0 _).le, hxr⟩
    ⟨hmx, hmz⟩
  exact hmem.2

/-- **Claim** (Tirole, Answers to Exercise 1.4, p. 89). If `ε < 1` the profit is unbounded
(for a cost convex on `[0, ∞)`), so the first-order condition has no solution and no monopoly
price exists. -/
theorem answer_1_4 {ε : ℝ} {C : ℝ → ℝ} (hε0 : 0 < ε) (hε : ε < 1)
    (hC : ConvexOn ℝ (Ici 0) C) :
    (∀ M, ∃ p, 0 < p ∧ M < priceProfit (fun p => p ^ (-ε)) C p) ∧
      ¬ ∃ pm, IsMonopolyPrice (fun p => p ^ (-ε)) C pm := by
  have hbound : ∀ p, 1 ≤ p → C (p ^ (-ε)) ≤ max (C 0) (C 1) := by
    intro p hp
    have h0 : 0 ≤ p ^ (-ε) := (rpow_pos_of_pos (by linarith) _).le
    have h1 : p ^ (-ε) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hp (by linarith)
    exact hC.le_max_of_mem_Icc (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) ⟨h0, h1⟩
  have hunb : ∀ M, ∃ p, 0 < p ∧ M < priceProfit (fun p => p ^ (-ε)) C p := by
    intro M
    have ht := tendsto_rpow_atTop (show 0 < 1 - ε by linarith)
    have hev := (ht.eventually_gt_atTop (M + max (C 0) (C 1))).and
      (Filter.eventually_ge_atTop 1)
    obtain ⟨p, hp1, hp2⟩ := hev.exists
    refine ⟨p, by linarith, ?_⟩
    unfold priceProfit
    simp only
    have hpp : p * p ^ (-ε) = p ^ (1 - ε) := by
      rw [show 1 - ε = -ε + 1 by ring, rpow_add_one (by linarith)]
      ring
    rw [hpp]
    linarith [hbound p hp2]
  refine ⟨hunb, fun ⟨pm, hpm⟩ => ?_⟩
  obtain ⟨p, hp, hlt⟩ := hunb (priceProfit (fun p => p ^ (-ε)) C pm)
  linarith [hpm.2 p hp]

end TIO.Monopoly

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The multiproduct monopolist

Tirole, §1.1.2, pp. 69-72.

The firm sells goods `i ∈ ι` at prices `p`, with demands `Dᵢ(p)` and cost `C(q)`, and
maximises `∑ pᵢDᵢ(p) − C(D(p))`.

* `eq_1_6`: the first-order condition (1.6), for a cost with a Fréchet derivative.
* `eq_1_6_separable`, `claim_1_1_2_1_a`: with separable costs, the Lerner formula
  `Lᵢ = 1/εᵢᵢ − ∑_{j≠i} (pⱼ − Cⱼ')Dⱼεᵢⱼ/(Rᵢεᵢᵢ)`.
* `claim_1_1_2_1_b`, `claim_1_1_2_1_c`: the sign of `Lᵢ − 1/εᵢᵢ` is that of
  `∑_{j≠i}(pⱼ − Cⱼ')∂Dⱼ/∂pᵢ`: substitutes with nonnegative margins elsewhere (one positive)
  give `Lᵢ > 1/εᵢᵢ`; complements with such margins give `Lᵢ < 1/εᵢᵢ` (correction 3: the text
  omits the sign of the other margins).
* `exercise_1_5`: perfect complements reduce (1.6) to the single-market formula.
* `claim_1_1_2_1_d`, `claim_1_1_2_1_e`: the goodwill application (second-period Lerner index equals
  the inverse elasticity; first-period price below the static monopoly price).
-/

namespace TIO.Monopoly

open Set Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The multiproduct monopolist's profit `∑ᵢ pᵢDᵢ(p) − C(D₁(p), …, Dₙ(p))` (Tirole, p. 70). -/
def multiProfit (D : ι → (ι → ℝ) → ℝ) (C : (ι → ℝ) → ℝ) (p : ι → ℝ) : ℝ :=
  ∑ j, p j * D j p - C (fun j => D j p)

omit [Fintype ι] in
/-- The derivative of the revenue term `pⱼDⱼ` when only `pᵢ` varies. -/
theorem hasDerivAt_revenue_update {D : ι → (ι → ℝ) → ℝ} {p : ι → ℝ} {i j : ι} {dD : ℝ}
    (hD : HasDerivAt (fun t => D j (Function.update p i t)) dD (p i)) :
    HasDerivAt (fun t => Function.update p i t j * D j (Function.update p i t))
      (if j = i then D j p + p i * dD else p j * dD) (p i) := by
  by_cases hji : j = i
  · subst hji
    have h := (hasDerivAt_id (p j)).mul hD
    simp only [id, one_mul, Function.update_eq_self] at h
    simp only [Function.update_self, ↓reduceIte]
    exact h
  · have h := hD.const_mul (p j)
    simp only [hji, ↓reduceIte]
    refine (h.congr_of_eventuallyEq ?_)
    exact Filter.Eventually.of_forall (fun t => by simp [Function.update_of_ne hji])

/-- **Equation (1.6)** (Tirole, §1.1.2, p. 70). If the price vector `p` maximises profit
locally in the price `pᵢ`, demands are differentiable in `pᵢ` with `∂Dⱼ/∂pᵢ = dDⱼ`, and the cost
is differentiable at `D(p)` with partial derivatives `∂C/∂qⱼ = C'(eⱼ)`, then
`(Dᵢ + pᵢ∂Dᵢ/∂pᵢ) + ∑_{j≠i} pⱼ∂Dⱼ/∂pᵢ = ∑ⱼ (∂C/∂qⱼ)(∂Dⱼ/∂pᵢ)`. -/
theorem eq_1_6 {D : ι → (ι → ℝ) → ℝ} {C : (ι → ℝ) → ℝ} {p : ι → ℝ} {i : ι} {dD : ι → ℝ}
    {C' : (ι → ℝ) →L[ℝ] ℝ}
    (hopt : IsLocalMax (fun t => multiProfit D C (Function.update p i t)) (p i))
    (hD : ∀ j, HasDerivAt (fun t => D j (Function.update p i t)) (dD j) (p i))
    (hC : HasFDerivAt C C' (fun j => D j p)) :
    (D i p + p i * dD i) + ∑ j ∈ univ.erase i, p j * dD j =
      ∑ j, C' (Pi.single j 1) * dD j := by
  have hrev : HasDerivAt (fun t => ∑ j, Function.update p i t j * D j (Function.update p i t))
      (∑ j, if j = i then D j p + p i * dD j else p j * dD j) (p i) := by
    have := HasDerivAt.fun_sum (u := univ) (fun j _ => hasDerivAt_revenue_update (hD j))
    simpa using this
  have hvec : HasDerivAt (fun t => fun j => D j (Function.update p i t)) dD (p i) :=
    hasDerivAt_pi.2 hD
  have hC' : HasFDerivAt C C' (fun j => D j (Function.update p i (p i))) := by
    simpa using hC
  have hcost := hC'.comp_hasDerivAt (p i) hvec
  have htot := hrev.sub hcost
  have h0 := hopt.hasDerivAt_eq_zero htot
  have hlin : C' dD = ∑ j, C' (Pi.single j 1) * dD j := by
    conv_lhs => rw [pi_eq_sum_univ' dD]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul, smul_eq_mul, mul_comm]
  have hsplit : (∑ j, if j = i then D j p + p i * dD j else p j * dD j) =
      (D i p + p i * dD i) + ∑ j ∈ univ.erase i, p j * dD j := by
    rw [← Finset.add_sum_erase _ _ (mem_univ i)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    simp [Finset.ne_of_mem_erase hj]
  rw [← hlin, ← hsplit]
  linarith

/-- **Equation (1.6) with separable costs** (Tirole, §1.1.2.1, p. 70). With
`C(q) = ∑ⱼ Cⱼ(qⱼ)`, the first-order condition in `pᵢ` reads
`Dᵢ + (pᵢ − Cᵢ')∂Dᵢ/∂pᵢ + ∑_{j≠i} (pⱼ − Cⱼ')∂Dⱼ/∂pᵢ = 0`. -/
theorem eq_1_6_separable {D : ι → (ι → ℝ) → ℝ} {Cs : ι → ℝ → ℝ} {p : ι → ℝ} {i : ι}
    {dD MC : ι → ℝ}
    (hopt : IsLocalMax (fun t => multiProfit D (fun q => ∑ j, Cs j (q j))
      (Function.update p i t)) (p i))
    (hD : ∀ j, HasDerivAt (fun t => D j (Function.update p i t)) (dD j) (p i))
    (hC : ∀ j, HasDerivAt (Cs j) (MC j) (D j p)) :
    D i p + (p i - MC i) * dD i + ∑ j ∈ univ.erase i, (p j - MC j) * dD j = 0 := by
  have hrev : HasDerivAt (fun t => ∑ j, Function.update p i t j * D j (Function.update p i t))
      (∑ j, if j = i then D j p + p i * dD j else p j * dD j) (p i) := by
    have := HasDerivAt.fun_sum (u := univ) (fun j _ => hasDerivAt_revenue_update (hD j))
    simpa using this
  have hcost : HasDerivAt (fun t => ∑ j, Cs j (D j (Function.update p i t)))
      (∑ j, MC j * dD j) (p i) := by
    have := HasDerivAt.fun_sum (u := univ) (fun j _ =>
      (show HasDerivAt (Cs j) (MC j) (D j (Function.update p i (p i))) by simpa using hC j).comp
        (p i) (hD j))
    simpa using this
  have h0 := hopt.hasDerivAt_eq_zero (hrev.sub hcost)
  have hsplit : (∑ j, if j = i then D j p + p i * dD j else p j * dD j) =
      (D i p + p i * dD i) + ∑ j ∈ univ.erase i, p j * dD j := by
    rw [← Finset.add_sum_erase _ _ (mem_univ i)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    simp [Finset.ne_of_mem_erase hj]
  have hsplit2 : ∑ j, MC j * dD j = MC i * dD i + ∑ j ∈ univ.erase i, MC j * dD j :=
    (Finset.add_sum_erase _ _ (mem_univ i)).symm
  have hsub : ∑ j ∈ univ.erase i, (p j - MC j) * dD j =
      ∑ j ∈ univ.erase i, p j * dD j - ∑ j ∈ univ.erase i, MC j * dD j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hsplit] at h0
  rw [hsplit2] at h0
  rw [hsub]
  linarith

/-- The own elasticity `εᵢᵢ = −(∂Dᵢ/∂pᵢ)(pᵢ/Dᵢ)` and cross elasticity
`εᵢⱼ = −(∂Dⱼ/∂pᵢ)(pᵢ/Dⱼ)` (Tirole, p. 70). -/
noncomputable def crossElasticity (dDji pi Dj : ℝ) : ℝ := -dDji * (pi / Dj)

/-- **Claim** (Tirole, §1.1.2.1, p. 70): "after some algebraic manipulation, equation 1.6
becomes" `(pᵢ − Cᵢ')/pᵢ = 1/εᵢᵢ − ∑_{j≠i} (pⱼ − Cⱼ')Dⱼεᵢⱼ/(Rᵢεᵢᵢ)`, with `Rᵢ = pᵢDᵢ`. -/
theorem claim_1_1_2_1_a {Dv dD MC p : ι → ℝ} {i : ι} (hp : 0 < p i) (hDi : 0 < Dv i)
    (hdi : dD i ≠ 0) (hDj : ∀ j, Dv j ≠ 0)
    (hfoc : Dv i + (p i - MC i) * dD i + ∑ j ∈ univ.erase i, (p j - MC j) * dD j = 0) :
    (p i - MC i) / p i = 1 / crossElasticity (dD i) (p i) (Dv i) -
      ∑ j ∈ univ.erase i, (p j - MC j) * Dv j * crossElasticity (dD j) (p i) (Dv j) /
        (p i * Dv i * crossElasticity (dD i) (p i) (Dv i)) := by
  unfold crossElasticity
  have hterm : ∀ j ∈ univ.erase i, (p j - MC j) * Dv j * (-dD j * (p i / Dv j)) /
      (p i * Dv i * (-dD i * (p i / Dv i))) = (p j - MC j) * dD j / (p i * dD i) := by
    intro j _
    have := hDj j
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hpi : p i ≠ 0 := hp.ne'
  have hD : Dv i ≠ 0 := hDi.ne'
  have h1 : 1 / (-dD i * (p i / Dv i)) = -Dv i / (p i * dD i) := by field_simp
  have h2 : (p i - MC i) / p i = (p i - MC i) * dD i / (p i * dD i) := by field_simp
  rw [h1, h2, div_sub_div_same]
  congr 1
  linarith

/-- The first-order condition with separable costs, rearranged:
`Lᵢ = 1/εᵢᵢ + (−∑_{j≠i}(pⱼ − Cⱼ')∂Dⱼ/∂pᵢ)/(pᵢ∂Dᵢ/∂pᵢ)`. -/
theorem lerner_sub_inverse_elasticity {Dv dD MC p : ι → ℝ} {i : ι} (hp : 0 < p i)
    (hDi : 0 < Dv i) (hdi : dD i ≠ 0)
    (hfoc : Dv i + (p i - MC i) * dD i + ∑ j ∈ univ.erase i, (p j - MC j) * dD j = 0) :
    (p i - MC i) / p i = 1 / crossElasticity (dD i) (p i) (Dv i) +
      (-∑ j ∈ univ.erase i, (p j - MC j) * dD j) / (p i * dD i) := by
  unfold crossElasticity
  have hpi : p i ≠ 0 := hp.ne'
  have hD : Dv i ≠ 0 := hDi.ne'
  have h1 : 1 / (-dD i * (p i / Dv i)) = -Dv i / (p i * dD i) := by field_simp
  have h2 : (p i - MC i) / p i = (p i - MC i) * dD i / (p i * dD i) := by field_simp
  rw [h1, h2, ← add_div]
  congr 1
  linarith

/-- **Claim** (Tirole, §1.1.2.1, p. 70), the sign of the bias. Under the first-order condition,
`Lᵢ − 1/εᵢᵢ = −∑_{j≠i}(pⱼ − Cⱼ')∂Dⱼ/∂pᵢ / (pᵢ ∂Dᵢ/∂pᵢ)`; with `∂Dᵢ/∂pᵢ < 0`, it has the sign
of `∑_{j≠i}(pⱼ − Cⱼ')∂Dⱼ/∂pᵢ`. Substitutes (`∂Dⱼ/∂pᵢ > 0`) with nonnegative margins on the other
goods, one of them positive, give a Lerner index above the inverse own elasticity. -/
theorem claim_1_1_2_1_b {Dv dD MC p : ι → ℝ} {i : ι} (hp : 0 < p i) (hDi : 0 < Dv i)
    (hdi : dD i < 0)
    (hfoc : Dv i + (p i - MC i) * dD i + ∑ j ∈ univ.erase i, (p j - MC j) * dD j = 0)
    (hsub : ∀ j ∈ univ.erase i, 0 < dD j) (hmarg : ∀ j ∈ univ.erase i, MC j ≤ p j)
    (hone : ∃ j ∈ univ.erase i, MC j < p j) :
    1 / crossElasticity (dD i) (p i) (Dv i) < (p i - MC i) / p i := by
  have hS : 0 < ∑ j ∈ univ.erase i, (p j - MC j) * dD j := by
    obtain ⟨k, hk, hlt⟩ := hone
    apply Finset.sum_pos' (fun j hj => mul_nonneg (sub_nonneg.2 (hmarg j hj)) (hsub j hj).le)
    exact ⟨k, hk, mul_pos (sub_pos.2 hlt) (hsub k hk)⟩
  rw [lerner_sub_inverse_elasticity hp hDi hdi.ne hfoc]
  have : 0 < (-∑ j ∈ univ.erase i, (p j - MC j) * dD j) / (p i * dD i) :=
    div_pos_of_neg_of_neg (by linarith) (mul_neg_of_pos_of_neg hp hdi)
  linarith

/-- **Claim** (Tirole, §1.1.2.1, p. 70), complements. With `∂Dⱼ/∂pᵢ < 0` for `j ≠ i` and
nonnegative margins on the other goods, one positive, the inverse own elasticity exceeds the
Lerner index. -/
theorem claim_1_1_2_1_c {Dv dD MC p : ι → ℝ} {i : ι} (hp : 0 < p i) (hDi : 0 < Dv i)
    (hdi : dD i < 0)
    (hfoc : Dv i + (p i - MC i) * dD i + ∑ j ∈ univ.erase i, (p j - MC j) * dD j = 0)
    (hcomp : ∀ j ∈ univ.erase i, dD j < 0) (hmarg : ∀ j ∈ univ.erase i, MC j ≤ p j)
    (hone : ∃ j ∈ univ.erase i, MC j < p j) :
    (p i - MC i) / p i < 1 / crossElasticity (dD i) (p i) (Dv i) := by
  have hS : ∑ j ∈ univ.erase i, (p j - MC j) * dD j < 0 := by
    obtain ⟨k, hk, hlt⟩ := hone
    have := Finset.sum_pos' (s := univ.erase i) (f := fun j => (p j - MC j) * -dD j)
      (fun j hj => mul_nonneg (sub_nonneg.2 (hmarg j hj)) (by linarith [hcomp j hj]))
      ⟨k, hk, mul_pos (sub_pos.2 hlt) (by linarith [hcomp k hk])⟩
    simp only [mul_neg, Finset.sum_neg_distrib] at this
    linarith
  rw [lerner_sub_inverse_elasticity hp hDi hdi.ne hfoc]
  have : (-∑ j ∈ univ.erase i, (p j - MC j) * dD j) / (p i * dD i) < 0 :=
    div_neg_of_pos_of_neg (by linarith) (mul_neg_of_pos_of_neg hp hdi)
  linarith

/-- An instance of the substitutes hypotheses: two goods, `pᵢ = 1`, demands `1/2`, slopes
`∂D₀/∂p₀ = −1`, `∂D₁/∂p₀ = 1/2`, marginal costs `0` and `1/2`; the first-order condition holds
and the Lerner index `1` exceeds `1/ε₀₀ = 1/2`. -/
theorem claim_1_1_2_1_b_instance :
    (1 / 2 : ℝ) + (1 - 0) * (-1) + ∑ j ∈ (univ : Finset (Fin 2)).erase 0,
      ((fun _ => (1 : ℝ)) j - (![0, 1 / 2] : Fin 2 → ℝ) j) * (![-1, 1] : Fin 2 → ℝ) j = 0 ∧
    1 / crossElasticity (-1) 1 (1 / 2) < (1 - 0) / 1 := by
  refine ⟨?_, ?_⟩
  · rw [show (univ : Finset (Fin 2)).erase 0 = {1} by decide]
    simp
    norm_num
  · unfold crossElasticity; norm_num

/-! ### Exercise 1.5 -/

/-- **Exercise 1.5** (Tirole, p. 71; Answers, p. 89). Nuts and bolts are perfect complements:
`Dᵢ(p₁, p₂) = D(p₁ + p₂)`. Then (1.6) for either good reduces to the monopoly-pricing formula
of a single composite market with price `P = p₁ + p₂` and cost `C̃(q) = C(q, q)`:
`D(P) + P D'(P) = (∂C/∂q₁ + ∂C/∂q₂) D'(P)`; the profit is the composite profit. -/
theorem exercise_1_5 {D : ℝ → ℝ} {C : (Fin 2 → ℝ) → ℝ} {p : Fin 2 → ℝ} {i : Fin 2} {D' : ℝ}
    {C' : (Fin 2 → ℝ) →L[ℝ] ℝ}
    (hopt : IsLocalMax (fun t => multiProfit (fun _ x => D (x 0 + x 1)) C
      (Function.update p i t)) (p i))
    (hD : HasDerivAt D D' (p 0 + p 1)) (hC : HasFDerivAt C C' (fun _ => D (p 0 + p 1))) :
    D (p 0 + p 1) + (p 0 + p 1) * D' =
        (C' (Pi.single 0 1) + C' (Pi.single 1 1)) * D' ∧
      ∀ x : Fin 2 → ℝ, multiProfit (fun _ y => D (y 0 + y 1)) C x =
        priceProfit D (fun q => C (fun _ => q)) (x 0 + x 1) := by
  refine ⟨?_, fun x => ?_⟩
  · have hDj : ∀ j : Fin 2, HasDerivAt (fun t => (fun _ x => D (x 0 + x 1)) j
        (Function.update p i t)) D' (p i) := by
      intro j
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl
      · have h := hD.comp_add_const (p 0) (p 1)
        refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => ?_))
        simp
      · have h := hD.comp_const_add (p 0) (p 1)
        refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => ?_))
        simp
    have h := eq_1_6 hopt hDj hC
    rw [Fin.sum_univ_two] at h
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · rw [show (univ : Finset (Fin 2)).erase 0 = {1} by decide] at h
      simp at h
      linarith
    · rw [show (univ : Finset (Fin 2)).erase 1 = {0} by decide] at h
      simp at h
      linarith
  · unfold multiProfit priceProfit
    rw [Fin.sum_univ_two]
    ring

/-! ### Intertemporal pricing and goodwill (application, p. 71) -/

/-- The two-period goodwill profit `p₁D₁(p₁) − C₁(D₁(p₁)) + δ(p₂D₂(p₂, p₁) − C₂(D₂(p₂, p₁)))`
(Tirole, p. 71). -/
def goodwillProfit (D₁ C₁ C₂ : ℝ → ℝ) (D₂ : ℝ → ℝ → ℝ) (δ p₁ p₂ : ℝ) : ℝ :=
  p₁ * D₁ p₁ - C₁ (D₁ p₁) + δ * (p₂ * D₂ p₂ p₁ - C₂ (D₂ p₂ p₁))

/-- **Claim** (Tirole, p. 71). At an optimum `(p₁, p₂)` the monopolist charges, in the second
period, the monopoly price conditional on the goodwill accumulated in the first: the
second-period Lerner index equals the inverse of the second-period elasticity. -/
theorem claim_1_1_2_1_d {D₁ C₁ C₂ : ℝ → ℝ} {D₂ : ℝ → ℝ → ℝ} {δ p₁ p₂ d₂ c₂ : ℝ} (hδ : 0 < δ)
    (hp₂ : 0 < p₂)
    (hopt : ∀ x y, 0 < x → 0 < y → goodwillProfit D₁ C₁ C₂ D₂ δ x y ≤
      goodwillProfit D₁ C₁ C₂ D₂ δ p₁ p₂) (hp₁ : 0 < p₁)
    (hD : HasDerivAt (fun x => D₂ x p₁) d₂ p₂) (hC : HasDerivAt C₂ c₂ (D₂ p₂ p₁))
    (hd : d₂ < 0) (hpos : 0 < D₂ p₂ p₁) :
    (p₂ - c₂) / p₂ = 1 / elasticity d₂ (D₂ p₂ p₁) p₂ := by
  have hm : IsMonopolyPrice (fun x => D₂ x p₁) C₂ p₂ := by
    refine ⟨hp₂, fun y hy => ?_⟩
    have := hopt p₁ y hp₁ hy
    unfold goodwillProfit at this
    unfold priceProfit
    have h2 : δ * (y * D₂ y p₁ - C₂ (D₂ y p₁)) ≤ δ * (p₂ * D₂ p₂ p₁ - C₂ (D₂ p₂ p₁)) := by
      linarith
    exact le_of_mul_le_mul_left h2 hδ
  exact eq_1_1 hm hD hC hd hpos

/-- **Claim** (Tirole, p. 71). In the first period the goodwill monopolist charges less than the
static monopoly price. Precisely: at an interior optimum with second-period margin
`p₂ > C₂'` and goodwill `∂D₂/∂p₁ < 0`, the derivative `S'(p₁)` of the static profit
`S = p₁D₁ − C₁(D₁)` is positive; so if `S'` is strictly decreasing (static profit strictly
concave), `p₁` is below any static monopoly price `p₁ˢ` (with `S'(p₁ˢ) = 0`). -/
theorem claim_1_1_2_1_e {D₁ C₁ C₂ : ℝ → ℝ} {D₂ : ℝ → ℝ → ℝ} {δ p₁ p₂ d₁ c₁ e₂ c₂ : ℝ}
    {S' : ℝ → ℝ} {ps : ℝ} (hδ : 0 < δ) (hp₁ : 0 < p₁)
    (hopt : ∀ x, 0 < x → goodwillProfit D₁ C₁ C₂ D₂ δ x p₂ ≤
      goodwillProfit D₁ C₁ C₂ D₂ δ p₁ p₂)
    (hD₁ : HasDerivAt D₁ d₁ p₁) (hC₁ : HasDerivAt C₁ c₁ (D₁ p₁))
    (hD₂ : HasDerivAt (fun x => D₂ p₂ x) e₂ p₁) (hC₂ : HasDerivAt C₂ c₂ (D₂ p₂ p₁))
    (hgood : e₂ < 0) (hmarg : c₂ < p₂)
    (hS : ∀ x, HasDerivAt (priceProfit D₁ C₁) (S' x) x) (hS' : StrictAnti S')
    (hps : S' ps = 0) :
    0 < S' p₁ ∧ p₁ < ps := by
  have hd1 : HasDerivAt (priceProfit D₁ C₁) (D₁ p₁ + p₁ * d₁ - c₁ * d₁) p₁ :=
    hasDerivAt_priceProfit hD₁ hC₁
  have hsec : HasDerivAt (fun x => p₂ * D₂ p₂ x - C₂ (D₂ p₂ x)) (p₂ * e₂ - c₂ * e₂) p₁ :=
    (hD₂.const_mul p₂).sub (hC₂.comp p₁ hD₂)
  have htot : HasDerivAt (fun x => goodwillProfit D₁ C₁ C₂ D₂ δ x p₂)
      ((D₁ p₁ + p₁ * d₁ - c₁ * d₁) + δ * (p₂ * e₂ - c₂ * e₂)) p₁ := by
    have := hd1.add (hsec.const_mul δ)
    unfold goodwillProfit
    exact this
  have hmax : IsLocalMax (fun x => goodwillProfit D₁ C₁ C₂ D₂ δ x p₂) p₁ :=
    Filter.eventually_of_mem (Ioi_mem_nhds hp₁) (fun x hx => hopt x hx)
  have h0 := hmax.hasDerivAt_eq_zero htot
  have hSp : S' p₁ = D₁ p₁ + p₁ * d₁ - c₁ * d₁ := (hS p₁).unique hd1
  have hpos : 0 < S' p₁ := by
    rw [hSp]
    have : δ * ((p₂ - c₂) * e₂) < 0 :=
      mul_neg_of_pos_of_neg hδ (mul_neg_of_pos_of_neg (by linarith) hgood)
    nlinarith
  refine ⟨hpos, ?_⟩
  by_contra hle
  push Not at hle
  have := hS'.antitone hle
  linarith

end TIO.Monopoly

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exercise 1.7: learning by doing in continuous time

Tirole, Exercise 1.7, p. 72, and the Answers, p. 89.

The unit cost is `c(ω(t))`, decreasing in experience `ω`, with `dω/dt = q(t)`. Write
`U(s) = c(ω(s))` for the unit cost along the path, so `U'(s) = c'(ω(s))q(s) ≤ 0`, and
`A(t) = ∫_t^∞ U(s) r e^{−r(s−t)} ds`, the average discounted future unit cost.

* `exercise_1_7_i`: the optimality condition of the Answers,
  `MR(q(t)) = c(ω(t)) + ∫_t^∞ c'(ω(s))q(s)e^{−r(s−t)} ds`, is the condition `MR(q(t)) = A(t)`
  ("integrate by parts, remembering that `dω/ds = q(s)`"): `learning_ibp` proves
  `U(t) + ∫_t^∞ U'(s)e^{−r(s−t)} ds = A(t)`.
* `exercise_1_7_ii`: `dA/dt = r[A(t) − c(ω(t))] < 0`, so with `R'' < 0` output increases over
  time.

The derivation of the marginal condition from the optimality of the path itself (Tirole refers
to Pontryagin's theory of optimal control) is in `TIOMonopoly.LearningVariational`, by a direct
first-variation argument.
-/

namespace TIO.Monopoly

open Set Filter Topology MeasureTheory

/-- The average discounted future unit cost `A(t) = ∫_t^∞ U(s) r e^{−r(s−t)} ds` (Tirole,
Exercise 1.7 (i), p. 72). -/
noncomputable def futureCost (r : ℝ) (U : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioi t, U s * r * Real.exp (-(r * (s - t)))

variable {r : ℝ} {U U' : ℝ → ℝ}

theorem learning_U_bounds (hU : ∀ s, HasDerivAt U (U' s) s) (hneg : ∀ s, U' s ≤ 0)
    (hlow : ∀ s, 0 ≤ U s) {a s : ℝ} (has : a ≤ s) : 0 ≤ U s ∧ U s ≤ U a :=
  ⟨hlow s, antitone_of_hasDerivAt_nonpos hU (fun x => hneg x) has⟩

theorem integrableOn_discount (hr : 0 < r) (a t : ℝ) :
    IntegrableOn (fun s => Real.exp (-(r * (s - t)))) (Ioi a) := by
  have h := (exp_neg_integrableOn_Ioi a hr).const_mul (Real.exp (r * t))
  refine IntegrableOn.congr_fun h (fun s _ => ?_) measurableSet_Ioi
  rw [← Real.exp_add]; congr 1; ring

theorem integrableOn_U_discount (hr : 0 < r) (hU : ∀ s, HasDerivAt U (U' s) s)
    (hneg : ∀ s, U' s ≤ 0) (hlow : ∀ s, 0 ≤ U s) (a t : ℝ) :
    IntegrableOn (fun s => U s * Real.exp (-(r * (s - t)))) (Ioi a) := by
  have hcont : Continuous U := continuous_iff_continuousAt.2 (fun s => (hU s).continuousAt)
  refine (integrableOn_discount hr a t).bdd_mul hcont.aestronglyMeasurable (c := U a) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (fun s hs => ?_))
  obtain ⟨h0, h1⟩ := learning_U_bounds hU hneg hlow (le_of_lt hs)
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h1

/-- Integration by parts (Tirole, Answers to Exercise 1.7, p. 89): for a unit-cost path
`U = c ∘ ω` with `U' ≤ 0` and `U ≥ 0`,
`U(t) + ∫_t^∞ U'(s)e^{−r(s−t)} ds = ∫_t^∞ U(s) r e^{−r(s−t)} ds = A(t)`. -/
theorem learning_ibp (hr : 0 < r) (hU : ∀ s, HasDerivAt U (U' s) s) (hneg : ∀ s, U' s ≤ 0)
    (hlow : ∀ s, 0 ≤ U s) (t : ℝ) :
    U t + ∫ s in Ioi t, U' s * Real.exp (-(r * (s - t))) = futureCost r U t := by
  have hcont : Continuous U := continuous_iff_continuousAt.2 (fun s => (hU s).continuousAt)
  have hanti : Antitone U := antitone_of_hasDerivAt_nonpos hU (fun x => hneg x)
  have hbdd : BddBelow (range U) := ⟨0, by rintro _ ⟨s, rfl⟩; exact hlow s⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  set v : ℝ → ℝ := fun s => Real.exp (-(r * (s - t))) with hvdef
  have hv : ∀ x, HasDerivAt v (-r * v x) x := by
    intro x
    have h1 : HasDerivAt (fun s => -(r * (s - t))) (-r) x := by
      exact ((((hasDerivAt_id' x).sub_const t).const_mul r).neg).congr_deriv (by ring)
    refine h1.exp.congr_deriv ?_
    simp only [hvdef]
    ring
  have hU'int : IntegrableOn U' (Ioi t) :=
    integrableOn_Ioi_deriv_of_nonpos' (fun x _ => hU x) (fun x _ => hneg x) hlim
  have hvb : ∀ᵐ x ∂(volume.restrict (Ioi t)), ‖v x‖ ≤ 1 := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (fun s hs => ?_))
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have : 0 < s - t := sub_pos.2 hs
    nlinarith
  have hvmeas : AEStronglyMeasurable v (volume.restrict (Ioi t)) :=
    (Real.continuous_exp.comp ((continuous_const.mul
      (continuous_id.sub continuous_const)).neg)).aestronglyMeasurable
  have hu'v : IntegrableOn (U' * v) (Ioi t) := hU'int.mul_bdd hvmeas hvb
  have huv : IntegrableOn (fun s => U s * v s) (Ioi t) :=
    integrableOn_U_discount hr hU hneg hlow t t
  have huv' : IntegrableOn (U * fun x => -r * v x) (Ioi t) := by
    have := huv.const_mul (-r)
    refine IntegrableOn.congr_fun this (fun s _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply]
    ring
  have hzero : Tendsto (U * v) (𝓝[>] t) (𝓝 (U t * 1)) := by
    have hc : ContinuousAt (U * v) t := (hcont.continuousAt).mul (hv t).continuousAt
    have hvt : v t = 1 := by simp [hvdef]
    have := hc.tendsto
    rw [Pi.mul_apply, hvt] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hinf : Tendsto (U * v) atTop (𝓝 0) := by
    have hv0 : Tendsto v atTop (𝓝 0) := by
      apply Real.tendsto_exp_atBot.comp
      apply tendsto_neg_atTop_atBot.comp
      exact (tendsto_atTop_add_const_right _ (-t) tendsto_id).const_mul_atTop hr |>.congr
        (fun s => by simp only [id]; ring)
    have := hlim.mul hv0
    rw [mul_zero] at this
    exact this
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul (fun x _ => hU x) (fun x _ => hv x) huv'
    hu'v hzero hinf
  have hleft : ∫ x in Ioi t, U x * (-r * v x) = -futureCost r U t := by
    unfold futureCost
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
    simp only [hvdef]
    ring
  rw [hleft] at hibp
  linarith

/-- **Exercise 1.7 (i)** (Tirole, p. 72; Answers, p. 89). Along an experience path `ω` with
`ω' = q ≥ 0`, unit cost `c` with `c' < 0` and `c > 0`, marginal revenue equals current cost minus
discounted future cost savings,
`MR(q(t)) = c(ω(t)) + ∫_t^∞ c'(ω(s))q(s)e^{−r(s−t)} ds`, iff it equals the average discounted
future unit cost `A(t) = ∫_t^∞ c(ω(s)) r e^{−r(s−t)} ds`. -/
theorem exercise_1_7_i {c c' ω q : ℝ → ℝ} {MR : ℝ} (hr : 0 < r) (t : ℝ)
    (hω : ∀ s, HasDerivAt ω (q s) s) (hc : ∀ x, HasDerivAt c (c' x) x) (hq : ∀ s, 0 ≤ q s)
    (hc' : ∀ x, c' x < 0) (hcpos : ∀ x, 0 < c x) :
    (MR = c (ω t) + ∫ s in Ioi t, c' (ω s) * q s * Real.exp (-(r * (s - t)))) ↔
      MR = futureCost r (fun s => c (ω s)) t := by
  have hU : ∀ s, HasDerivAt (fun s => c (ω s)) (c' (ω s) * q s) s :=
    fun s => (hc (ω s)).comp s (hω s)
  have h := learning_ibp hr hU (fun s => mul_nonpos_of_nonpos_of_nonneg (hc' _).le (hq s))
    (fun s => (hcpos _).le) t
  rw [← h]

/-- The average future cost along a path with positive output: `A(t) < c(ω(t))`,
`dA/dt = r[A(t) − c(ω(t))]`, and `A` is strictly decreasing (Tirole, Answers to Exercise 1.7,
p. 89). -/
theorem futureCost_strictAnti {c c' ω q : ℝ → ℝ} (hr : 0 < r)
    (hω : ∀ s, HasDerivAt ω (q s) s) (hc : ∀ x, HasDerivAt c (c' x) x) (hq : ∀ s, 0 < q s)
    (hc' : ∀ x, c' x < 0) (hcpos : ∀ x, 0 < c x) :
    (∀ t, futureCost r (fun s => c (ω s)) t < c (ω t)) ∧
      (∀ t, HasDerivAt (futureCost r (fun s => c (ω s)))
        (r * (futureCost r (fun s => c (ω s)) t - c (ω t))) t) ∧
      StrictAnti (futureCost r (fun s => c (ω s))) := by
  set U : ℝ → ℝ := fun s => c (ω s) with hUdef
  have hU : ∀ s, HasDerivAt U (c' (ω s) * q s) s := fun s => (hc (ω s)).comp s (hω s)
  have hneg : ∀ s, c' (ω s) * q s < 0 := fun s => mul_neg_of_neg_of_pos (hc' _) (hq s)
  have hlow : ∀ s, 0 ≤ U s := fun s => (hcpos _).le
  have hcont : Continuous U := continuous_iff_continuousAt.2 (fun s => (hU s).continuousAt)
  -- A(t) < U(t)
  have hlt : ∀ t, futureCost r U t < U t := by
    intro t
    have hibp := learning_ibp hr hU (fun s => (hneg s).le) hlow t
    set f : ℝ → ℝ := fun s => -(c' (ω s) * q s * Real.exp (-(r * (s - t)))) with hf
    have hanti : Antitone U := antitone_of_hasDerivAt_nonpos hU (fun x => (hneg x).le)
    have hbdd : BddBelow (range U) := ⟨0, by rintro _ ⟨s, rfl⟩; exact hlow s⟩
    have hU'int : IntegrableOn (fun s => c' (ω s) * q s) (Ioi t) :=
      integrableOn_Ioi_deriv_of_nonpos' (fun x _ => hU x) (fun x _ => (hneg x).le)
        (tendsto_atTop_ciInf hanti hbdd)
    have hvb : ∀ᵐ x ∂(volume.restrict (Ioi t)), ‖Real.exp (-(r * (x - t)))‖ ≤ 1 := by
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (fun s hs => ?_))
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have : 0 < s - t := sub_pos.2 hs
      nlinarith
    have hint : IntegrableOn (fun s => c' (ω s) * q s * Real.exp (-(r * (s - t)))) (Ioi t) :=
      hU'int.mul_bdd (Real.continuous_exp.comp ((continuous_const.mul
        (continuous_id.sub continuous_const)).neg)).aestronglyMeasurable hvb
    have hpos : 0 < ∫ s in Ioi t, f s := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · have : Function.support f ∩ Ioi t = Ioi t := by
          apply inter_eq_right.2
          intro s _
          rw [Function.mem_support, hf]
          exact (neg_pos.2 (mul_neg_of_neg_of_pos (hneg s) (Real.exp_pos _))).ne'
        rw [this, Real.volume_Ioi]
        simp
      · exact Eventually.of_forall (fun s => (neg_pos.2 (mul_neg_of_neg_of_pos (hneg s)
          (Real.exp_pos _))).le)
      · exact hint.neg
    have : ∫ s in Ioi t, f s = -∫ s in Ioi t, c' (ω s) * q s * Real.exp (-(r * (s - t))) :=
      integral_neg _
    linarith
  -- the derivative of A
  have hderiv : ∀ t, HasDerivAt (futureCost r U) (r * (futureCost r U t - U t)) t := by
    intro t
    set g : ℝ → ℝ := fun s => U s * Real.exp (-(r * s)) with hg
    have hgint : ∀ a, IntegrableOn g (Ioi a) := by
      intro a
      have := integrableOn_U_discount hr hU (fun s => (hneg s).le) hlow a 0
      refine IntegrableOn.congr_fun this (fun s _ => ?_) measurableSet_Ioi
      simp only [hg, sub_zero]
    set J : ℝ → ℝ := fun x => ∫ s in Ioi x, g s with hJ
    have hA : ∀ x, futureCost r U x = r * Real.exp (r * x) * J x := by
      intro x
      unfold futureCost
      rw [hJ, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
      simp only [hg]
      rw [show -(r * (s - x)) = r * x + -(r * s) by ring, Real.exp_add]
      ring
    have hgc : Continuous g := hcont.mul (Real.continuous_exp.comp (continuous_const.mul
      continuous_id).neg)
    have hJd : HasDerivAt J (-g t) t := by
      set a := t - 1
      have hloc : ∀ x, a < x → J x = J a - ∫ s in a..x, g s := by
        intro x hx
        have := intervalIntegral.integral_Ioi_sub_Ioi (hgint a) hx.le
        simp only [hJ]
        linarith
      have hFTC := intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable a t)
        hgc.aestronglyMeasurable.stronglyMeasurableAtFilter hgc.continuousAt
      have := (hFTC.const_sub (J a))
      refine this.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (show a < t by simp [a])] with x hx
      exact hloc x hx
    have hE : HasDerivAt (fun x => r * Real.exp (r * x)) (r * (r * Real.exp (r * t))) t := by
      have := ((hasDerivAt_id' t).const_mul r).exp.const_mul r
      refine this.congr_deriv ?_
      ring
    have h := (hE.mul hJd)
    have hfun : futureCost r U = fun x => r * Real.exp (r * x) * J x := funext hA
    rw [hfun]
    refine h.congr_deriv ?_
    have hee : Real.exp (r * t) * Real.exp (-(r * t)) = 1 := by rw [← Real.exp_add]; simp
    change _ = r * (r * Real.exp (r * t) * J t - U t)
    simp only [hg]
    linear_combination (-(r * U t)) * hee
  exact ⟨hlt, hderiv, strictAnti_of_hasDerivAt_neg hderiv
    (fun t => mul_neg_of_pos_of_neg hr (by linarith [hlt t]))⟩

/-- **Exercise 1.7 (ii)** (Tirole, p. 72; Answers, p. 89). If output is positive (`q > 0`, so
experience grows and the unit cost falls, `c' < 0`), then `A(t) < c(ω(t))` and
`dA/dt = r[A(t) − c(ω(t))] < 0`; so if marginal revenue `R'` is strictly decreasing on
`(0, ∞)` (`R'' < 0`) and `R'(q(t)) = A(t)` for all `t`, output strictly increases over time. -/
theorem exercise_1_7_ii {c c' ω q R' : ℝ → ℝ} (hr : 0 < r)
    (hω : ∀ s, HasDerivAt ω (q s) s) (hc : ∀ x, HasDerivAt c (c' x) x) (hq : ∀ s, 0 < q s)
    (hc' : ∀ x, c' x < 0) (hcpos : ∀ x, 0 < c x) (hR : StrictAntiOn R' (Ioi 0))
    (hMR : ∀ t, R' (q t) = futureCost r (fun s => c (ω s)) t) :
    (∀ t, futureCost r (fun s => c (ω s)) t < c (ω t)) ∧
      (∀ t, HasDerivAt (futureCost r (fun s => c (ω s)))
        (r * (futureCost r (fun s => c (ω s)) t - c (ω t))) t) ∧ StrictMono q := by
  obtain ⟨hlt, hderiv, hAanti⟩ := futureCost_strictAnti hr hω hc hq hc' hcpos
  refine ⟨hlt, hderiv, fun t₁ t₂ h => ?_⟩
  by_contra hle
  push Not at hle
  have h1 := hR.antitoneOn (mem_Ioi.2 (hq t₂)) (mem_Ioi.2 (hq t₁)) hle
  rw [hMR, hMR] at h1
  linarith [hAanti h]

/-- An instance of the hypotheses of `exercise_1_7_ii`: `r = 1`, unit cost `c(x) = 1 + e^{−x}`,
experience `ω(t) = eᵗ` with output `q(t) = eᵗ`, and the marginal revenue
`R'(y) = A(log y)` (strictly decreasing on `(0, ∞)` because `A` is). -/
theorem exercise_1_7_ii_instance :
    ∃ R' : ℝ → ℝ, StrictAntiOn R' (Ioi 0) ∧
      ∀ t, R' (Real.exp t) = futureCost 1 (fun s => 1 + Real.exp (-Real.exp s)) t := by
  have hc : ∀ x, HasDerivAt (fun x => 1 + Real.exp (-x)) (-Real.exp (-x)) x := by
    intro x
    have := ((hasDerivAt_neg' x).exp).const_add 1
    exact this.congr_deriv (by ring)
  obtain ⟨_, _, hA⟩ := futureCost_strictAnti (c := fun x => 1 + Real.exp (-x))
    (c' := fun x => -Real.exp (-x)) (ω := Real.exp) (q := Real.exp) one_pos
    Real.hasDerivAt_exp hc Real.exp_pos (fun x => neg_neg_of_pos (Real.exp_pos _))
    (fun x => by positivity)
  refine ⟨fun y => futureCost 1 (fun s => 1 + Real.exp (-Real.exp s)) (Real.log y), ?_, ?_⟩
  · intro y₁ h₁ y₂ h₂ h
    exact hA (Real.log_lt_log h₁ h)
  · intro t
    simp only [Real.log_exp]

end TIO.Monopoly

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exercise 1.7 (i): the marginal condition derived from optimality of the path

Tirole, Exercise 1.7, p. 72, and the Answers, p. 89 ("For a formal proof, use the Pontryagin
theory of optimal control").

The monopolist chooses an output path `q` on `[0, ∞)`; experience is
`ω(t) = ω₀ + ∫₀ᵗ q`, and the objective is
`J(q) = ∫₀^∞ [R(q(t)) − c(ω(t))q(t)] e^{−rt} dt` (`learningObjective`).
Instead of Pontryagin's principle we use a direct variational argument.

* `learning_gateaux`: for every continuous, compactly supported variation `h`, the map
  `ε ↦ J(q + εh)` is differentiable at `0` with derivative
  `∫₀^∞ h(t)[e^{−rt}R'(q(t)) − Ψ(t)] dt`, where `Ψ(t) = ∫_t^∞ r c(ω(s)) e^{−rs} ds`
  (`discountedTail`) is `e^{−rt}A(t)`. The future-cost effect of `h` (it shifts experience at
  all later dates) is handled exactly, by writing the cost as `d/dt` of a primitive of `c`
  along the path and integrating by parts twice; only continuity of `c` is used.
* `exercise_1_7_i_necessity`: if `q` is not improved by any small smooth compactly supported
  variation on `(0, ∞)`, then `R'(q(t)) = A(t)` for every `t > 0` (fundamental lemma of the
  calculus of variations, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`).
* `exercise_1_7_i_derivation`: under the book's hypotheses (`c > 0`, `c' < 0`), the same
  condition in the printed form `MR(q(t)) = c(ω(t)) + ∫_t^∞ c'(ω(s))q(s)e^{−r(s−t)} ds`.
* `exercise_1_7_i_necessity_instance`: all hypotheses of `exercise_1_7_i_necessity`, optimality
  included, hold for a concrete model.

Departures (docs/corrections.md, correction 15): the admissible paths are continuous with
`0 ≤ q ≤ Q` (bounded output); `R` is differentiable on `ℝ` with continuous `R'`; optimality is
needed only against small variations `q + εh`.
-/

namespace TIO.Monopoly

open Set Filter Topology MeasureTheory

/-- Experience along the output path `q`: `ω(t) = ω₀ + ∫₀ᵗ q(s) ds` (Tirole, Exercise 1.7,
p. 72: `dω/dt = q`). -/
noncomputable def experience (ω₀ : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ := ω₀ + ∫ s in (0 : ℝ)..t, q s

/-- The monopolist's objective `∫₀^∞ [R(q(t)) − c(ω(t))q(t)] e^{−rt} dt` (Tirole, Exercise 1.7,
p. 72). -/
noncomputable def learningObjective (r ω₀ : ℝ) (R c q : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi 0, (R (q t) - c (experience ω₀ q t) * q t) * Real.exp (-(r * t))

/-- A primitive of the unit cost, `G(x) = ∫_{ω₀}^x c`. -/
noncomputable def costPrimitive (ω₀ : ℝ) (c : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in ω₀..x, c y

/-- The discounted tail `Ψ(t) = ∫_t^∞ r U(s) e^{−rs} ds`, equal to `e^{−rt}A(t)`. -/
noncomputable def discountedTail (r : ℝ) (U : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioi t, r * U s * Real.exp (-(r * s))

theorem experience_hasDerivAt {q : ℝ → ℝ} (ω₀ : ℝ) (hq : Continuous q) (t : ℝ) :
    HasDerivAt (experience ω₀ q) (q t) t :=
  ((hq.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add ω₀

theorem experience_continuous {q : ℝ → ℝ} (ω₀ : ℝ) (hq : Continuous q) :
    Continuous (experience ω₀ q) :=
  continuous_iff_continuousAt.2 (fun t => (experience_hasDerivAt ω₀ hq t).continuousAt)

theorem experience_ge {q : ℝ → ℝ} (ω₀ : ℝ) (hq0 : ∀ t, 0 ≤ q t) {t : ℝ} (ht : 0 ≤ t) :
    ω₀ ≤ experience ω₀ q t := by
  unfold experience
  have := intervalIntegral.integral_nonneg (μ := volume) ht (fun s _ => hq0 s)
  linarith

theorem experience_zero (ω₀ : ℝ) (q : ℝ → ℝ) : experience ω₀ q 0 = ω₀ := by
  simp [experience]

theorem experience_add {q h : ℝ → ℝ} (ω₀ : ℝ) (hq : Continuous q) (hh : Continuous h)
    (ε t : ℝ) : experience ω₀ (fun s => q s + ε * h s) t =
      experience ω₀ q t + ε * ∫ s in (0 : ℝ)..t, h s := by
  unfold experience
  rw [intervalIntegral.integral_add (hq.intervalIntegrable _ _)
    ((hh.intervalIntegrable _ _).const_mul ε), intervalIntegral.integral_const_mul]
  ring

theorem primitive_abs_le {h : ℝ → ℝ} (hh : Continuous h) (hs : HasCompactSupport h) {t : ℝ}
    (ht : 0 ≤ t) : |∫ s in (0 : ℝ)..t, h s| ≤ ∫ x, |h x| := by
  have hi : Integrable (fun x => |h x|) := (hh.integrable_of_hasCompactSupport hs).abs
  calc |∫ s in (0 : ℝ)..t, h s| ≤ ∫ s in (0 : ℝ)..t, |h s| :=
        intervalIntegral.abs_integral_le_integral_abs ht
    _ = ∫ s in Ioc 0 t, |h s| := intervalIntegral.integral_of_le ht
    _ ≤ ∫ x, |h x| := setIntegral_le_integral hi (Eventually.of_forall (fun x => abs_nonneg _))

/-- A continuous function bounded on `(0, ∞)`, times `e^{−rt}`, is integrable on `(0, ∞)`. -/
theorem expw_integrable {r K : ℝ} {g : ℝ → ℝ} (hr : 0 < r) (hg : Continuous g)
    (hK : ∀ t, 0 < t → |g t| ≤ K) :
    IntegrableOn (fun t => g t * Real.exp (-(r * t))) (Ioi 0) := by
  have h0 : IntegrableOn (fun s => Real.exp (-(r * s))) (Ioi 0) := by
    refine IntegrableOn.congr_fun (integrableOn_discount hr 0 0) (fun s _ => ?_) measurableSet_Ioi
    simp only [sub_zero]
  refine h0.bdd_mul hg.aestronglyMeasurable (c := K) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (fun s hs => ?_))
  rw [Real.norm_eq_abs]
  exact hK s hs

theorem exp_neg_hasDerivAt (r x : ℝ) :
    HasDerivAt (fun s => Real.exp (-(r * s))) (-r * Real.exp (-(r * x))) x := by
  have h1 : HasDerivAt (fun s => -(r * s)) (-r) x :=
    (((hasDerivAt_id' x).const_mul r).neg).congr_deriv (by ring)
  exact h1.exp.congr_deriv (by ring)

theorem exp_neg_tendsto {r : ℝ} (hr : 0 < r) (K : ℝ) :
    Tendsto (fun t => K * Real.exp (-(r * t))) atTop (𝓝 0) := by
  have h : Tendsto (fun t => Real.exp (-(r * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop hr))
  simpa using h.const_mul K

theorem costPrimitive_hasDerivAt {c : ℝ → ℝ} (ω₀ : ℝ) (hc : Continuous c) (x : ℝ) :
    HasDerivAt (costPrimitive ω₀ c) (c x) x :=
  (hc.integral_hasStrictDerivAt ω₀ x).hasDerivAt

theorem costPrimitive_continuous {c : ℝ → ℝ} (ω₀ : ℝ) (hc : Continuous c) :
    Continuous (costPrimitive ω₀ c) :=
  continuous_iff_continuousAt.2 (fun x => (costPrimitive_hasDerivAt ω₀ hc x).continuousAt)

/-- With `c` positive and nonincreasing, the primitive is `c(L)`-Lipschitz on `[L, ∞)`. -/
theorem costPrimitive_sub_le {c : ℝ → ℝ} (ω₀ : ℝ) (hc : Continuous c) (hanti : Antitone c)
    (hpos : ∀ x, 0 < c x) {L x y : ℝ} (hx : L ≤ x) (hy : L ≤ y) :
    |costPrimitive ω₀ c x - costPrimitive ω₀ c y| ≤ c L * |x - y| := by
  unfold costPrimitive
  rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := c L)
    (f := c) (fun z hz => by
      have hz' := Set.uIoc_subset_uIcc hz
      rw [Set.mem_uIcc] at hz'
      have hLz : L ≤ z := by rcases hz' with h | h <;> linarith [h.1]
      rw [Real.norm_eq_abs, abs_of_pos (hpos z)]
      exact hanti hLz)
  rw [Real.norm_eq_abs] at h
  exact h

/-- The revenue part of the variation: `ε ↦ ∫₀^∞ [R(q + εh) − R(q)] e^{−rt}` has derivative
`∫₀^∞ R'(q)h e^{−rt}` at `0`. -/
theorem learning_revenue_deriv {R R' q h : ℝ → ℝ} {r Q : ℝ} (hR : ∀ x, HasDerivAt R (R' x) x)
    (hR' : Continuous R') (hq : Continuous q) (hq0 : ∀ t, 0 ≤ q t) (hqQ : ∀ t, q t ≤ Q)
    (hh : Continuous h) (hs : HasCompactSupport h) :
    HasDerivAt (fun ε => ∫ t in Ioi 0, (R (q t + ε * h t) - R (q t)) * Real.exp (-(r * t)))
      (∫ t in Ioi 0, R' (q t) * h t * Real.exp (-(r * t))) 0 := by
  have hRc : Continuous R := continuous_iff_continuousAt.2 (fun x => (hR x).continuousAt)
  obtain ⟨Bh, hBh⟩ := hh.bounded_above_of_compact_support hs
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(Q + Bh)) (b := Q + Bh)).exists_bound_of_continuousOn
    hR'.continuousOn
  have hbsupp : HasCompactSupport (fun t => M * ‖h t‖ * Real.exp (-(r * t))) := by
    refine hs.mono ?_
    intro t ht
    rw [Function.mem_support] at ht ⊢
    intro h0
    apply ht
    simp [h0]
  have hbint : Integrable (fun t => M * ‖h t‖ * Real.exp (-(r * t))) :=
    (by fun_prop : Continuous (fun t => M * ‖h t‖ * Real.exp (-(r * t)))
      ).integrable_of_hasCompactSupport hbsupp
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (x₀ := (0 : ℝ)) (s := Metric.ball 0 1)
    (F := fun ε t => (R (q t + ε * h t) - R (q t)) * Real.exp (-(r * t)))
    (F' := fun ε t => R' (q t + ε * h t) * h t * Real.exp (-(r * t)))
    (bound := fun t => M * ‖h t‖ * Real.exp (-(r * t))) (Metric.ball_mem_nhds 0 one_pos)
    (Eventually.of_forall (fun ε => (by fun_prop : Continuous (fun t =>
      (R (q t + ε * h t) - R (q t)) * Real.exp (-(r * t)))).aestronglyMeasurable))
    (by simp only [zero_mul, add_zero, sub_self]; exact integrable_zero _ _ _)
    ((by fun_prop : Continuous (fun t =>
      R' (q t + 0 * h t) * h t * Real.exp (-(r * t)))).aestronglyMeasurable)
    (Eventually.of_forall (fun t ε hε => by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
      have hht : |h t| ≤ Bh := by rw [← Real.norm_eq_abs]; exact hBh t
      have hεh : |ε * h t| ≤ Bh := by
        rw [abs_mul]; nlinarith [abs_nonneg ε, abs_nonneg (h t)]
      have hmem : q t + ε * h t ∈ Icc (-(Q + Bh)) (Q + Bh) := by
        rw [abs_le] at hεh
        constructor <;> linarith [hq0 t, hqQ t]
      have hb := hM _ hmem
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      gcongr))
    hbint.integrableOn
    (Eventually.of_forall (fun t ε _ => by
      have h1 : HasDerivAt (fun ε => q t + ε * h t) (h t) ε := by
        simpa using ((hasDerivAt_id ε).mul_const (h t)).const_add (q t)
      exact (((hR (q t + ε * h t)).comp ε h1).sub_const (R (q t))).mul_const
        (Real.exp (-(r * t)))))
  have h2 := key.2
  simp only [zero_mul, add_zero] at h2
  exact h2

/-- The cost part of the variation, through the primitive `G` of `c`:
`ε ↦ ∫₀^∞ [G(ω + εH) − G(ω)] e^{−rt}` (with `H(t) = ∫₀ᵗ h`) has derivative
`∫₀^∞ c(ω)H e^{−rt}` at `0`. -/
theorem learning_cost_deriv {c q h : ℝ → ℝ} {r ω₀ : ℝ} (hr : 0 < r) (hc : Continuous c)
    (hanti : Antitone c) (hpos : ∀ x, 0 < c x) (hq : Continuous q) (hq0 : ∀ t, 0 ≤ q t)
    (hh : Continuous h) (hs : HasCompactSupport h) :
    HasDerivAt (fun ε => ∫ t in Ioi 0, (costPrimitive ω₀ c (experience ω₀ q t +
        ε * ∫ s in (0 : ℝ)..t, h s) - costPrimitive ω₀ c (experience ω₀ q t)) *
          Real.exp (-(r * t)))
      (∫ t in Ioi 0, c (experience ω₀ q t) * (∫ s in (0 : ℝ)..t, h s) *
        Real.exp (-(r * t))) 0 := by
  set Hb := ∫ x, |h x| with hHb
  set ω := experience ω₀ q with hωdef
  set H : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, h s with hHdef
  have hHd : ∀ t, HasDerivAt H (h t) t := fun t => (hh.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hHc : Continuous H := continuous_iff_continuousAt.2 (fun t => (hHd t).continuousAt)
  have hωc : Continuous ω := experience_continuous ω₀ hq
  have hGc : Continuous (costPrimitive ω₀ c) := costPrimitive_continuous ω₀ hc
  have hbint : IntegrableOn (fun t => c (ω₀ - Hb) * Hb * Real.exp (-(r * t))) (Ioi 0) :=
    expw_integrable hr continuous_const (fun _ _ => le_abs_self _)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (x₀ := (0 : ℝ)) (s := Metric.ball 0 1)
    (F := fun ε t => (costPrimitive ω₀ c (ω t + ε * H t) - costPrimitive ω₀ c (ω t)) *
      Real.exp (-(r * t)))
    (F' := fun ε t => c (ω t + ε * H t) * H t * Real.exp (-(r * t)))
    (bound := fun t => c (ω₀ - Hb) * Hb * Real.exp (-(r * t))) (Metric.ball_mem_nhds 0 one_pos)
    (Eventually.of_forall (fun ε => (by fun_prop : Continuous (fun t =>
      (costPrimitive ω₀ c (ω t + ε * H t) - costPrimitive ω₀ c (ω t)) *
        Real.exp (-(r * t)))).aestronglyMeasurable))
    (by simp only [zero_mul, add_zero, sub_self]; exact integrable_zero _ _ _)
    ((by fun_prop : Continuous (fun t =>
      c (ω t + 0 * H t) * H t * Real.exp (-(r * t)))).aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (fun t ht ε hε => by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
      have hHt : |H t| ≤ Hb := primitive_abs_le hh hs (le_of_lt ht)
      have hωt : ω₀ ≤ ω t := experience_ge ω₀ hq0 (le_of_lt ht)
      have hεH : |ε * H t| ≤ Hb := by
        rw [abs_mul]; nlinarith [abs_nonneg ε, abs_nonneg (H t)]
      have hcle : c (ω t + ε * H t) ≤ c (ω₀ - Hb) := by
        apply hanti
        rw [abs_le] at hεH
        linarith
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos (hpos _)]
      gcongr
      exact (hpos _).le)))
    hbint
    (Eventually.of_forall (fun t ε _ => by
      have h1 : HasDerivAt (fun ε => ω t + ε * H t) (H t) ε := by
        simpa using ((hasDerivAt_id ε).mul_const (H t)).const_add (ω t)
      exact (((costPrimitive_hasDerivAt ω₀ hc (ω t + ε * H t)).comp ε h1).sub_const
        (costPrimitive ω₀ c (ω t))).mul_const (Real.exp (-(r * t)))))
  have h2 := key.2
  simp only [zero_mul, add_zero] at h2
  exact h2

/-- The objective's integrand is integrable along any continuous bounded path whose experience
stays above `L` on `(0, ∞)`. -/
theorem learning_integrand_integrable {R c p : ℝ → ℝ} {r ω₀ P L : ℝ} (hr : 0 < r)
    (hR : Continuous R) (hc : Continuous c) (hanti : Antitone c) (hpos : ∀ x, 0 < c x)
    (hp : Continuous p) (hP : ∀ t, |p t| ≤ P) (hL : ∀ t, 0 < t → L ≤ experience ω₀ p t) :
    IntegrableOn (fun t => (R (p t) - c (experience ω₀ p t) * p t) * Real.exp (-(r * t)))
      (Ioi 0) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -P) (b := P)).exists_bound_of_continuousOn
    hR.continuousOn
  have hωc := experience_continuous ω₀ hp
  refine expw_integrable hr (by fun_prop) (K := M + c L * P) (fun t ht => ?_)
  have hmem : p t ∈ Icc (-P) P := abs_le.1 (hP t)
  have h1 : |R (p t)| ≤ M := by rw [← Real.norm_eq_abs]; exact hM _ hmem
  have h2 : |c (experience ω₀ p t) * p t| ≤ c L * P := by
    rw [abs_mul, abs_of_pos (hpos _)]
    exact mul_le_mul (hanti (hL t ht)) (hP t) (abs_nonneg _) (hpos _).le
  calc |R (p t) - c (experience ω₀ p t) * p t| ≤ |R (p t)| + |c (experience ω₀ p t) * p t| :=
        abs_sub _ _
    _ ≤ M + c L * P := add_le_add h1 h2

/-- Integration by parts for the cost difference: for every `ε`,
`∫₀^∞ [c(ω_ε)q_ε − c(ω)q] e^{−rt} = r ∫₀^∞ [G(ω + εH) − G(ω)] e^{−rt}`, where `q_ε = q + εh`,
`ω_ε = ω + εH` is its experience and `G` a primitive of `c`. -/
theorem learning_cost_ibp {c q h : ℝ → ℝ} {r ω₀ Q : ℝ} (hr : 0 < r) (hc : Continuous c)
    (hanti : Antitone c) (hpos : ∀ x, 0 < c x) (hq : Continuous q) (hq0 : ∀ t, 0 ≤ q t)
    (hqQ : ∀ t, q t ≤ Q) (hh : Continuous h) (hs : HasCompactSupport h) (ε : ℝ) :
    IntegrableOn (fun t => (c (experience ω₀ (fun s => q s + ε * h s) t) * (q t + ε * h t) -
        c (experience ω₀ q t) * q t) * Real.exp (-(r * t))) (Ioi 0) ∧
    ∫ t in Ioi 0, (c (experience ω₀ (fun s => q s + ε * h s) t) * (q t + ε * h t) -
        c (experience ω₀ q t) * q t) * Real.exp (-(r * t)) =
      r * ∫ t in Ioi 0, (costPrimitive ω₀ c (experience ω₀ q t +
        ε * ∫ s in (0 : ℝ)..t, h s) - costPrimitive ω₀ c (experience ω₀ q t)) *
          Real.exp (-(r * t)) := by
  set Hb := ∫ x, |h x| with hHb
  obtain ⟨Bh, hBh⟩ := hh.bounded_above_of_compact_support hs
  set ω := experience ω₀ q with hωdef
  set H : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, h s with hHdef
  set G := costPrimitive ω₀ c with hGdef
  have hHd : ∀ t, HasDerivAt H (h t) t := fun t => (hh.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hHc : Continuous H := continuous_iff_continuousAt.2 (fun t => (hHd t).continuousAt)
  have hωd : ∀ t, HasDerivAt ω (q t) t := experience_hasDerivAt ω₀ hq
  have hωc : Continuous ω := experience_continuous ω₀ hq
  have hGd : ∀ x, HasDerivAt G (c x) x := costPrimitive_hasDerivAt ω₀ hc
  have hGc : Continuous G := costPrimitive_continuous ω₀ hc
  have hadd : ∀ t, experience ω₀ (fun s => q s + ε * h s) t = ω t + ε * H t :=
    experience_add ω₀ hq hh ε
  simp only [hadd]
  set L := ω₀ - |ε| * Hb with hLdef
  have hHt : ∀ t, 0 < t → |H t| ≤ Hb := fun t ht => primitive_abs_le hh hs ht.le
  have hεH : ∀ t, 0 < t → |ε * H t| ≤ |ε| * Hb := fun t ht => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hHt t ht) (abs_nonneg ε)
  have hωt : ∀ t, 0 < t → ω₀ ≤ ω t := fun t ht => experience_ge ω₀ hq0 ht.le
  have hHb0 : 0 ≤ Hb := integral_nonneg (fun x => abs_nonneg _)
  have hLω : ∀ t, 0 < t → L ≤ ω t := fun t ht => by
    have := mul_nonneg (abs_nonneg ε) hHb0; linarith [hωt t ht]
  have hLωε : ∀ t, 0 < t → L ≤ ω t + ε * H t := fun t ht => by
    have := abs_le.1 (hεH t ht); linarith [hωt t ht]
  set u : ℝ → ℝ := fun t => G (ω t + ε * H t) - G (ω t) with hudef
  set u' : ℝ → ℝ := fun t => c (ω t + ε * H t) * (q t + ε * h t) - c (ω t) * q t with hu'def
  have hu : ∀ t, HasDerivAt u (u' t) t := fun t =>
    ((hGd _).comp t ((hωd t).add ((hHd t).const_mul ε))).sub ((hGd _).comp t (hωd t))
  have hub : ∀ t, 0 < t → |u t| ≤ c L * (|ε| * Hb) := fun t ht => by
    have := costPrimitive_sub_le ω₀ hc hanti hpos (hLωε t ht) (hLω t ht)
    rw [show ω t + ε * H t - ω t = ε * H t by ring] at this
    exact this.trans (mul_le_mul_of_nonneg_left (hεH t ht) (hpos L).le)
  have huc : Continuous u := by fun_prop
  have hu'c : Continuous u' := by fun_prop
  have hu'b : ∀ t, 0 < t → |u' t| ≤ c L * (Q + |ε| * Bh) + c L * Q := fun t ht => by
    have hqe : |q t + ε * h t| ≤ Q + |ε| * Bh := by
      have h1 : |ε * h t| ≤ |ε| * Bh := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by rw [← Real.norm_eq_abs]; exact hBh t)
          (abs_nonneg ε)
      have h2 : |q t| ≤ Q := by rw [abs_of_nonneg (hq0 t)]; exact hqQ t
      exact (abs_add_le _ _).trans (add_le_add h2 h1)
    have hqb : |q t| ≤ Q := by rw [abs_of_nonneg (hq0 t)]; exact hqQ t
    calc |u' t| ≤ |c (ω t + ε * H t) * (q t + ε * h t)| + |c (ω t) * q t| := abs_sub _ _
      _ ≤ c L * (Q + |ε| * Bh) + c L * Q := by
        rw [abs_mul, abs_mul, abs_of_pos (hpos _), abs_of_pos (hpos _)]
        exact add_le_add (mul_le_mul (hanti (hLωε t ht)) hqe (abs_nonneg _) (hpos L).le)
          (mul_le_mul (hanti (hLω t ht)) hqb (abs_nonneg _) (hpos L).le)
  have hu'int : IntegrableOn (fun t => u' t * Real.exp (-(r * t))) (Ioi 0) :=
    expw_integrable hr hu'c hu'b
  refine ⟨hu'int, ?_⟩
  have huv' : IntegrableOn (u * fun t => -r * Real.exp (-(r * t))) (Ioi 0) := by
    have := expw_integrable hr (by fun_prop : Continuous (fun t => -r * u t))
      (K := r * (c L * (|ε| * Hb))) (fun t ht => by
        rw [abs_mul, abs_neg, abs_of_pos hr]
        exact mul_le_mul_of_nonneg_left (hub t ht) hr.le)
    refine IntegrableOn.congr_fun this (fun t _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply]
    ring
  have hu'v : IntegrableOn (u' * fun t => Real.exp (-(r * t))) (Ioi 0) := hu'int
  have hzero : Tendsto (u * fun t => Real.exp (-(r * t))) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (u * fun t => Real.exp (-(r * t))) := by
      exact huc.mul (by fun_prop)
    have h0 : (u * fun t => Real.exp (-(r * t))) 0 = 0 := by
      simp [hudef, hHdef]
    have := hcont.tendsto 0
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hinf : Tendsto (u * fun t => Real.exp (-(r * t))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (exp_neg_tendsto hr (c L * (|ε| * Hb)))
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hub t ht) (Real.exp_pos _).le
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul (fun t _ => hu t)
    (fun t _ => exp_neg_hasDerivAt r t) huv' hu'v hzero hinf
  have hleft : ∫ t in Ioi 0, u t * (-r * Real.exp (-(r * t))) =
      -r * ∫ t in Ioi 0, u t * Real.exp (-(r * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    ring
  rw [hleft] at hibp
  have : ∫ t in Ioi 0, u' t * Real.exp (-(r * t)) =
      r * ∫ t in Ioi 0, u t * Real.exp (-(r * t)) := by
    linarith
  exact this

/-- The objective along `q + εh` splits into the objective along `q`, the revenue change and
`r` times the cost-primitive change. -/
theorem learning_objective_split {R c q h : ℝ → ℝ} {r ω₀ Q : ℝ} (hr : 0 < r)
    (hR : Continuous R) (hc : Continuous c) (hanti : Antitone c) (hpos : ∀ x, 0 < c x)
    (hq : Continuous q) (hq0 : ∀ t, 0 ≤ q t) (hqQ : ∀ t, q t ≤ Q) (hh : Continuous h)
    (hs : HasCompactSupport h) (ε : ℝ) :
    learningObjective r ω₀ R c (fun t => q t + ε * h t) = learningObjective r ω₀ R c q +
      ((∫ t in Ioi 0, (R (q t + ε * h t) - R (q t)) * Real.exp (-(r * t))) -
        r * ∫ t in Ioi 0, (costPrimitive ω₀ c (experience ω₀ q t +
          ε * ∫ s in (0 : ℝ)..t, h s) - costPrimitive ω₀ c (experience ω₀ q t)) *
            Real.exp (-(r * t))) := by
  obtain ⟨Bh, hBh⟩ := hh.bounded_above_of_compact_support hs
  set Hb := ∫ x, |h x| with hHb
  have hHb0 : 0 ≤ Hb := integral_nonneg (fun x => abs_nonneg _)
  obtain ⟨hCint, hCeq⟩ := learning_cost_ibp (ω₀ := ω₀) hr hc hanti hpos hq hq0 hqQ hh hs ε
  have hqb : ∀ t, |q t| ≤ Q := fun t => by rw [abs_of_nonneg (hq0 t)]; exact hqQ t
  have hFq := learning_integrand_integrable (ω₀ := ω₀) (r := r) hr hR hc hanti hpos hq hqb
    (L := ω₀) (fun t ht => experience_ge ω₀ hq0 ht.le)
  have hFp := learning_integrand_integrable (ω₀ := ω₀) (r := r) (p := fun t => q t + ε * h t)
    (P := Q + |ε| * Bh) (L := ω₀ - |ε| * Hb) hr hR hc hanti hpos (by fun_prop)
    (fun t => by
      have h1 : |ε * h t| ≤ |ε| * Bh := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by rw [← Real.norm_eq_abs]; exact hBh t)
          (abs_nonneg ε)
      exact (abs_add_le _ _).trans (add_le_add (hqb t) h1))
    (fun t ht => by
      rw [experience_add ω₀ hq hh ε t]
      have h1 : |ε * ∫ s in (0 : ℝ)..t, h s| ≤ |ε| * Hb := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (primitive_abs_le hh hs ht.le)
          (abs_nonneg ε)
      have := abs_le.1 h1
      linarith [experience_ge ω₀ hq0 ht.le])
  unfold learningObjective
  rw [← hCeq]
  have hdiff := integral_sub hFp hFq
  have hsplit : ∫ t in Ioi 0, ((R (q t + ε * h t) - c (experience ω₀ (fun s => q s + ε * h s) t) *
      (q t + ε * h t)) * Real.exp (-(r * t)) - (R (q t) - c (experience ω₀ q t) * q t) *
        Real.exp (-(r * t))) = ∫ t in Ioi 0, ((R (q t + ε * h t) - R (q t)) *
          Real.exp (-(r * t)) - (c (experience ω₀ (fun s => q s + ε * h s) t) *
            (q t + ε * h t) - c (experience ω₀ q t) * q t) * Real.exp (-(r * t))) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    ring
  have hRint : IntegrableOn (fun t => (R (q t + ε * h t) - R (q t)) * Real.exp (-(r * t)))
      (Ioi 0) := by
    have := (hFp.sub hFq).add hCint
    refine IntegrableOn.congr_fun this (fun t _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [integral_sub hRint hCint] at hsplit
  linarith

/-- The tail integrand `r c(ω(s)) e^{−rs}` is integrable on `(0, ∞)`. -/
theorem learning_tail_integrable {c q : ℝ → ℝ} {r ω₀ : ℝ} (hr : 0 < r) (hc : Continuous c)
    (hanti : Antitone c) (hpos : ∀ x, 0 < c x) (hq : Continuous q) (hq0 : ∀ t, 0 ≤ q t) :
    IntegrableOn (fun s => r * c (experience ω₀ q s) * Real.exp (-(r * s))) (Ioi 0) := by
  have hωc := experience_continuous ω₀ hq
  refine expw_integrable hr (by fun_prop) (K := r * c ω₀) (fun t ht => ?_)
  rw [abs_mul, abs_of_pos hr, abs_of_pos (hpos _)]
  exact mul_le_mul_of_nonneg_left (hanti (experience_ge ω₀ hq0 ht.le)) hr.le

/-- `Ψ'(t) = −r c(ω(t)) e^{−rt}` for `t > 0`. -/
theorem learning_tail_hasDerivAt {c q : ℝ → ℝ} {r ω₀ : ℝ} (hr : 0 < r) (hc : Continuous c)
    (hanti : Antitone c) (hpos : ∀ x, 0 < c x) (hq : Continuous q) (hq0 : ∀ t, 0 ≤ q t)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (discountedTail r (fun s => c (experience ω₀ q s)))
      (-(r * c (experience ω₀ q x) * Real.exp (-(r * x)))) x := by
  set f : ℝ → ℝ := fun s => r * c (experience ω₀ q s) * Real.exp (-(r * s)) with hf
  have hωc := experience_continuous ω₀ hq
  have hfc : Continuous f := by fun_prop
  have hfi := learning_tail_integrable (ω₀ := ω₀) hr hc hanti hpos hq hq0
  set a := x / 2 with ha
  have ha0 : 0 ≤ a := by positivity
  have hax : a < x := by rw [ha]; linarith
  have hloc : ∀ y, a < y → discountedTail r (fun s => c (experience ω₀ q s)) y =
      discountedTail r (fun s => c (experience ω₀ q s)) a - ∫ s in a..y, f s := by
    intro y hy
    have := intervalIntegral.integral_Ioi_sub_Ioi (hfi.mono_set (Ioi_subset_Ioi ha0)) hy.le
    unfold discountedTail
    linarith
  have hFTC := intervalIntegral.integral_hasDerivAt_right (hfc.intervalIntegrable a x)
    hfc.aestronglyMeasurable.stronglyMeasurableAtFilter hfc.continuousAt
  refine (hFTC.const_sub (discountedTail r (fun s => c (experience ω₀ q s)) a)
    ).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hax] with y hy
  exact hloc y hy

/-- The second integration by parts: `r ∫₀^∞ c(ω)H e^{−rt} = ∫₀^∞ h(t)Ψ(t) dt`, with
`H(t) = ∫₀ᵗ h`. -/
theorem learning_tail_ibp {c q h : ℝ → ℝ} {r ω₀ : ℝ} (hr : 0 < r) (hc : Continuous c)
    (hanti : Antitone c) (hpos : ∀ x, 0 < c x) (hq : Continuous q) (hq0 : ∀ t, 0 ≤ q t)
    (hh : Continuous h) (hs : HasCompactSupport h) :
    IntegrableOn (fun t => h t * discountedTail r (fun s => c (experience ω₀ q s)) t) (Ioi 0) ∧
    r * ∫ t in Ioi 0, c (experience ω₀ q t) * (∫ s in (0 : ℝ)..t, h s) * Real.exp (-(r * t)) =
      ∫ t in Ioi 0, h t * discountedTail r (fun s => c (experience ω₀ q s)) t := by
  set Ψ := discountedTail r (fun s => c (experience ω₀ q s)) with hΨdef
  set f : ℝ → ℝ := fun s => r * c (experience ω₀ q s) * Real.exp (-(r * s)) with hf
  set Hb := ∫ x, |h x| with hHb
  set H : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, h s with hHdef
  have hHd : ∀ t, HasDerivAt H (h t) t := fun t => (hh.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hHc : Continuous H := continuous_iff_continuousAt.2 (fun t => (hHd t).continuousAt)
  have hωc := experience_continuous ω₀ hq
  have hfi : IntegrableOn f (Ioi 0) := learning_tail_integrable hr hc hanti hpos hq hq0
  have hΨd : ∀ x, 0 < x → HasDerivAt Ψ (-(f x)) x := fun x hx =>
    learning_tail_hasDerivAt hr hc hanti hpos hq hq0 hx
  have hΨc : ContinuousOn Ψ (Ioi 0) := fun x hx => (hΨd x hx).continuousAt.continuousWithinAt
  set KΨ := ∫ s in Ioi 0, ‖f s‖ with hKΨ
  have hΨb : ∀ x, 0 < x → ‖Ψ x‖ ≤ KΨ := by
    intro x hx
    calc ‖Ψ x‖ ≤ ∫ s in Ioi x, ‖f s‖ := norm_integral_le_integral_norm _
      _ ≤ KΨ := setIntegral_mono_set hfi.norm (Eventually.of_forall (fun _ => norm_nonneg _))
          (Ioi_subset_Ioi hx.le).eventuallyLE
  have hhi : IntegrableOn h (Ioi 0) := (hh.integrable_of_hasCompactSupport hs).integrableOn
  have hhΨ : IntegrableOn (h * Ψ) (Ioi 0) :=
    hhi.mul_bdd (hΨc.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hΨb))
  refine ⟨hhΨ, ?_⟩
  have huv' : IntegrableOn (H * fun t => -(f t)) (Ioi 0) := by
    have := expw_integrable hr (by fun_prop : Continuous (fun t =>
      -(H t * r * c (experience ω₀ q t)))) (K := Hb * r * c ω₀) (fun t ht => by
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos hr, abs_of_pos (hpos _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (primitive_abs_le hh hs ht.le) hr.le)
          (hanti (experience_ge ω₀ hq0 ht.le)) (hpos _).le
          (mul_nonneg (integral_nonneg (fun x => abs_nonneg _)) hr.le))
    refine IntegrableOn.congr_fun this (fun t _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply, hf]
    ring
  have hzero : Tendsto (H * Ψ) (𝓝[>] 0) (𝓝 0) := by
    have hH0 : Tendsto (fun t => KΨ * ‖H t‖) (𝓝[>] 0) (𝓝 0) := by
      have := ((hHc.tendsto 0).norm.const_mul KΨ).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [hHdef] using this
    refine squeeze_zero_norm' ?_ hH0
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Pi.mul_apply, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hΨb t ht) (norm_nonneg _)
  have hinf : Tendsto (H * Ψ) atTop (𝓝 0) := by
    have hΨ0 : Tendsto Ψ atTop (𝓝 0) := by
      have h1 := (intervalIntegral_tendsto_integral_Ioi 0 hfi tendsto_id).const_sub
        (∫ s in Ioi 0, f s)
      rw [sub_self] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      have := intervalIntegral.integral_Ioi_sub_Ioi hfi ht
      simp only [id, hΨdef, discountedTail]
      linarith
    have h2 : Tendsto (fun t => Hb * ‖Ψ t‖) atTop (𝓝 0) := by
      simpa using hΨ0.norm.const_mul Hb
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs (H t)]
    exact mul_le_mul_of_nonneg_right (primitive_abs_le hh hs ht.le) (norm_nonneg _)
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul (fun t _ => hHd t) hΨd huv' hhΨ hzero hinf
  have hleft : ∫ t in Ioi 0, H t * -(f t) =
      -(r * ∫ t in Ioi 0, c (experience ω₀ q t) * H t * Real.exp (-(r * t))) := by
    rw [← integral_const_mul, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp only [hf]
    ring
  rw [hleft] at hibp
  linarith

/-- The future cost is `A(t) = e^{rt}Ψ(t)`. -/
theorem futureCost_eq_tail (r : ℝ) (U : ℝ → ℝ) (t : ℝ) :
    futureCost r U t = Real.exp (r * t) * discountedTail r U t := by
  unfold futureCost discountedTail
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
  rw [show -(r * (s - t)) = r * t + -(r * s) by ring, Real.exp_add]
  ring

/-- **Exercise 1.7 (i)**, the first variation (Tirole, p. 72; Answers, p. 89). For a continuous
output path `0 ≤ q ≤ Q`, a positive nonincreasing continuous unit cost `c` and a revenue `R`
with continuous derivative `R'`, and every continuous compactly supported variation `h`,
`ε ↦ J(q + εh)` is differentiable at `0` with derivative
`∫₀^∞ h(t)[e^{−rt}R'(q(t)) − Ψ(t)] dt`, `Ψ(t) = ∫_t^∞ r c(ω(s))e^{−rs} ds = e^{−rt}A(t)`:
raising output at `t` earns `R'` now and raises experience, hence lowers cost, at every later
date. -/
theorem learning_gateaux {R R' c q h : ℝ → ℝ} {r ω₀ Q : ℝ} (hr : 0 < r)
    (hR : ∀ x, HasDerivAt R (R' x) x) (hR' : Continuous R') (hc : Continuous c)
    (hanti : Antitone c) (hpos : ∀ x, 0 < c x) (hq : Continuous q) (hq0 : ∀ t, 0 ≤ q t)
    (hqQ : ∀ t, q t ≤ Q) (hh : Continuous h) (hs : HasCompactSupport h) :
    HasDerivAt (fun ε => learningObjective r ω₀ R c (fun t => q t + ε * h t))
      (∫ t in Ioi 0, h t * (Real.exp (-(r * t)) * R' (q t) -
        discountedTail r (fun s => c (experience ω₀ q s)) t)) 0 := by
  have hRc : Continuous R := continuous_iff_continuousAt.2 (fun x => (hR x).continuousAt)
  have hA := learning_revenue_deriv (r := r) hR hR' hq hq0 hqQ hh hs
  have hB := learning_cost_deriv (ω₀ := ω₀) hr hc hanti hpos hq hq0 hh hs
  have hD := ((hA.sub (hB.const_mul r)).const_add (learningObjective r ω₀ R c q))
  have hJ : HasDerivAt (fun ε => learningObjective r ω₀ R c (fun t => q t + ε * h t))
      ((∫ t in Ioi 0, R' (q t) * h t * Real.exp (-(r * t))) -
        r * ∫ t in Ioi 0, c (experience ω₀ q t) * (∫ s in (0 : ℝ)..t, h s) *
          Real.exp (-(r * t))) 0 :=
    hD.congr_of_eventuallyEq (Eventually.of_forall (fun ε =>
      learning_objective_split hr hRc hc hanti hpos hq hq0 hqQ hh hs ε))
  obtain ⟨hhΨ, htail⟩ := learning_tail_ibp (ω₀ := ω₀) hr hc hanti hpos hq hq0 hh hs
  rw [htail] at hJ
  have hRint : IntegrableOn (fun t => R' (q t) * h t * Real.exp (-(r * t))) (Ioi 0) := by
    have hsupp : HasCompactSupport (fun t => R' (q t) * h t * Real.exp (-(r * t))) := by
      refine hs.mono ?_
      intro t ht
      rw [Function.mem_support] at ht ⊢
      intro h0
      apply ht
      simp [h0]
    exact ((by fun_prop : Continuous (fun t => R' (q t) * h t * Real.exp (-(r * t)))
      ).integrable_of_hasCompactSupport hsupp).integrableOn
  rw [← integral_sub hRint hhΨ] at hJ
  refine hJ.congr_deriv (setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_))
  ring

open scoped ContDiff in
/-- **Exercise 1.7 (i)** (Tirole, p. 72; Answers, p. 89), the marginal condition derived from
optimality. Let output `0 ≤ q ≤ Q` be continuous, the unit cost `c` positive, nonincreasing and
continuous, and `R` differentiable with continuous `R'`. If no small variation `q + εh`, with
`h` smooth and compactly supported in `(0, ∞)`, raises the objective, then at each instant
`t > 0` marginal revenue equals the average discounted future unit cost:
`R'(q(t)) = A(t) = ∫_t^∞ c(ω(s)) r e^{−r(s−t)} ds`. -/
theorem exercise_1_7_i_necessity {R R' c q : ℝ → ℝ} {r ω₀ Q : ℝ} (hr : 0 < r)
    (hR : ∀ x, HasDerivAt R (R' x) x) (hR' : Continuous R') (hc : Continuous c)
    (hanti : Antitone c) (hpos : ∀ x, 0 < c x) (hq : Continuous q) (hq0 : ∀ t, 0 ≤ q t)
    (hqQ : ∀ t, q t ≤ Q)
    (hopt : ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ Ioi 0 →
      ∀ᶠ ε in 𝓝 0, learningObjective r ω₀ R c (fun t => q t + ε * h t) ≤
        learningObjective r ω₀ R c q) :
    ∀ t, 0 < t → R' (q t) = futureCost r (fun s => c (experience ω₀ q s)) t := by
  set Ψ := discountedTail r (fun s => c (experience ω₀ q s)) with hΨdef
  set g : ℝ → ℝ := fun t => Real.exp (-(r * t)) * R' (q t) - Ψ t with hg
  have hΨc : ContinuousOn Ψ (Ioi 0) := fun x hx =>
    (learning_tail_hasDerivAt hr hc hanti hpos hq hq0 hx).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (Ioi 0) :=
    ((by fun_prop : Continuous (fun t => Real.exp (-(r * t)) * R' (q t))).continuousOn).sub hΨc
  have hint : ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ Ioi 0 →
      ∫ x, h x • g x = 0 := by
    intro h hh hs hsupp
    have hd := learning_gateaux (ω₀ := ω₀) hr hR hR' hc hanti hpos hq hq0 hqQ hh.continuous hs
    have hmax : IsLocalMax (fun ε => learningObjective r ω₀ R c (fun t => q t + ε * h t)) 0 := by
      filter_upwards [hopt h hh hs hsupp] with ε hε
      simpa only [zero_mul, add_zero] using hε
    have h0 := hmax.hasDerivAt_eq_zero hd
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0) (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h' => hx (hsupp h')), zero_smul])]
    simpa only [smul_eq_mul] using h0
  have hae := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hgc.locallyIntegrableOn measurableSet_Ioi) hint
  have hopen : IsOpen (Ioi (0 : ℝ) ∩ g ⁻¹' {0}ᶜ) :=
    hgc.isOpen_inter_preimage isOpen_Ioi isOpen_compl_singleton
  have hnull : volume (Ioi (0 : ℝ) ∩ g ⁻¹' {0}ᶜ) = 0 := by
    rw [ae_iff] at hae
    refine measure_mono_null ?_ hae
    intro x hx
    change ¬(x ∈ Ioi 0 → g x = 0)
    exact fun h' => hx.2 (h' hx.1)
  have hempty := (hopen.measure_eq_zero_iff volume).1 hnull
  intro t ht
  have hgt : g t = 0 := by
    by_contra hne
    have : t ∈ Ioi (0 : ℝ) ∩ g ⁻¹' {0}ᶜ := ⟨ht, hne⟩
    rw [hempty] at this
    exact this
  rw [futureCost_eq_tail, ← hΨdef]
  have he : Real.exp (r * t) * Real.exp (-(r * t)) = 1 := by
    rw [← Real.exp_add]; simp
  have : Real.exp (-(r * t)) * R' (q t) = Ψ t := by
    simp only [hg] at hgt; linarith
  rw [← this, ← mul_assoc, he, one_mul]

open scoped ContDiff in
/-- **Exercise 1.7 (i)** (Tirole, p. 72; Answers, p. 89) under the book's hypotheses: `c > 0`
and `c' < 0`. An output path `0 ≤ q ≤ Q` that no small smooth compactly supported variation
improves satisfies, at each `t > 0`, both `MR(q(t)) = A(t)` and the Answers' printed form
`MR(q(t)) = c(ω(t)) + ∫_t^∞ c'(ω(s))q(s)e^{−r(s−t)} ds`: marginal revenue equals current
cost minus future cost savings. -/
theorem exercise_1_7_i_derivation {R R' c c' q : ℝ → ℝ} {r ω₀ Q : ℝ} (hr : 0 < r)
    (hR : ∀ x, HasDerivAt R (R' x) x) (hR' : Continuous R')
    (hc : ∀ x, HasDerivAt c (c' x) x) (hc' : ∀ x, c' x < 0) (hpos : ∀ x, 0 < c x)
    (hq : Continuous q) (hq0 : ∀ t, 0 ≤ q t) (hqQ : ∀ t, q t ≤ Q)
    (hopt : ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ Ioi 0 →
      ∀ᶠ ε in 𝓝 0, learningObjective r ω₀ R c (fun t => q t + ε * h t) ≤
        learningObjective r ω₀ R c q) (t : ℝ) (ht : 0 < t) :
    R' (q t) = futureCost r (fun s => c (experience ω₀ q s)) t ∧
      R' (q t) = c (experience ω₀ q t) + ∫ s in Ioi t, c' (experience ω₀ q s) * q s *
        Real.exp (-(r * (s - t))) := by
  have hcc : Continuous c := continuous_iff_continuousAt.2 (fun x => (hc x).continuousAt)
  have hanti : Antitone c := antitone_of_hasDerivAt_nonpos hc (fun x => (hc' x).le)
  have h1 := exercise_1_7_i_necessity hr hR hR' hcc hanti hpos hq hq0 hqQ hopt t ht
  exact ⟨h1, (exercise_1_7_i hr t (experience_hasDerivAt ω₀ hq) hc hq0 hc' hpos).2 h1⟩

open scoped ContDiff in
/-- An instance of all the hypotheses of `exercise_1_7_i_necessity`, optimality included:
`r = 1`, `ω₀ = 0`, constant unit cost `c = 1`, revenue `R(x) = 2x − x²/2` (`R'(x) = 2 − x`) and
output `q = 1 = Q`. Since `R(x) − x ≤ 1/2 = R(1) − 1` pointwise, no path improves on `q`; and
the conclusion holds: `R'(1) = 1 = A(t)`. -/
theorem exercise_1_7_i_necessity_instance :
    (∀ x : ℝ, HasDerivAt (fun x => 2 * x - x ^ 2 / 2) (2 - x) x) ∧
      Continuous (fun x : ℝ => 2 - x) ∧ Continuous (fun _ : ℝ => (1 : ℝ)) ∧
      Antitone (fun _ : ℝ => (1 : ℝ)) ∧ (∀ x : ℝ, 0 < (fun _ : ℝ => (1 : ℝ)) x) ∧
      Continuous (fun _ : ℝ => (1 : ℝ)) ∧ (∀ t : ℝ, 0 ≤ (fun _ : ℝ => (1 : ℝ)) t) ∧
      (∀ t : ℝ, (fun _ : ℝ => (1 : ℝ)) t ≤ 1) ∧
      (∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ Ioi 0 →
        ∀ᶠ ε in 𝓝 0, learningObjective 1 0 (fun x => 2 * x - x ^ 2 / 2) (fun _ => 1)
          (fun t => (fun _ : ℝ => (1 : ℝ)) t + ε * h t) ≤
          learningObjective 1 0 (fun x => 2 * x - x ^ 2 / 2) (fun _ => 1) (fun _ => 1)) := by
  refine ⟨fun x => ?_, by fun_prop, continuous_const, fun _ _ _ => le_rfl, fun _ => one_pos,
    continuous_const, fun _ => zero_le_one, fun _ => le_rfl, fun h hh hs _ =>
      Eventually.of_forall (fun ε => ?_)⟩
  · have := ((hasDerivAt_id x).const_mul 2).sub ((hasDerivAt_pow 2 x).div_const 2)
    refine this.congr_deriv ?_
    ring
  · obtain ⟨Bh, hBh⟩ := hh.continuous.bounded_above_of_compact_support hs
    have hp : Continuous (fun t => 1 + ε * h t) := by
      have := hh.continuous; fun_prop
    have hP : ∀ t, |1 + ε * h t| ≤ 1 + |ε| * Bh := fun t => by
      have h1 : |ε * h t| ≤ |ε| * Bh := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by rw [← Real.norm_eq_abs]; exact hBh t)
          (abs_nonneg ε)
      exact (abs_add_le _ _).trans (add_le_add (by norm_num) h1)
    have hhc := hh.continuous
    have hi1 := learning_integrand_integrable (ω₀ := 0) (r := 1)
      (L := -(|ε| * ∫ x, |h x|)) one_pos
      (by fun_prop : Continuous (fun x : ℝ => 2 * x - x ^ 2 / 2)) continuous_const
      (fun _ _ _ => le_rfl) (fun _ => one_pos) hp hP (fun t ht => by
        rw [experience_add 0 continuous_const hhc ε t]
        have h1 : |ε * ∫ s in (0 : ℝ)..t, h s| ≤ |ε| * ∫ x, |h x| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (primitive_abs_le hhc hs ht.le)
            (abs_nonneg ε)
        have := abs_le.1 h1
        linarith [experience_ge 0 (q := fun _ => (1 : ℝ)) (fun _ => zero_le_one) ht.le])
    have hi2 : IntegrableOn (fun t => ((fun x : ℝ => 2 * x - x ^ 2 / 2) ((fun _ : ℝ => (1 : ℝ)) t) -
        (fun _ : ℝ => (1 : ℝ)) (experience 0 (fun _ => 1) t) * (fun _ : ℝ => (1 : ℝ)) t) *
          Real.exp (-(1 * t))) (Ioi 0) :=
      learning_integrand_integrable (ω₀ := 0) (r := 1) (L := 0) (P := 1) one_pos
        (by fun_prop : Continuous (fun x : ℝ => 2 * x - x ^ 2 / 2)) continuous_const
        (fun _ _ _ => le_rfl) (fun _ => one_pos) continuous_const (fun _ => by norm_num)
        (fun _ ht => experience_ge 0 (q := fun _ => (1 : ℝ)) (fun _ => zero_le_one) ht.le)
    unfold learningObjective
    refine setIntegral_mono_on hi1 hi2 measurableSet_Ioi (fun t _ => ?_)
    have he := (Real.exp_pos (-(1 * t))).le
    have : 2 * (1 + ε * h t) - (1 + ε * h t) ^ 2 / 2 - 1 * (1 + ε * h t) ≤
        2 * 1 - 1 ^ 2 / 2 - 1 * 1 := by nlinarith [sq_nonneg (ε * h t)]
    exact mul_le_mul_of_nonneg_right this he

end TIO.Monopoly

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The durable-good example and rent seeking

Tirole, §1.1.3, p. 73; §1.3, pp. 76-77; footnote 45, p. 86.

* `claim_1_1_3_a`: with seven consumers of valuations `1, …, 7` and zero cost, the
  once-and-for-all monopoly price is `4` and the profit `16`.
* `claim_1_1_3_b`: in the last period the residual demand `{1, 2, 3}` gives the price `2`.
* `footnote_1_17`, `claim_1_1_3_c`: a consumer accepts `4` in period 1 (rather than `2` in
  period 2) iff `v ≥ (4 − 2δ)/(1 − δ)`; such valuations among `1, …, 7` exist iff `δ ≤ 3/5`;
  the consumer of valuation 4 waits whenever `δ > 0`.
* `claim_1_3_b`: ten firms spending `1` each for a 10 percent chance of a rent of `10` dissipate
  the rent exactly (axiom 1), and `claim_1_3_c`: with symmetric bidders for a franchise, a bid
  equal to the rent leaves the winner nothing.
* `footnote_1_45`: in the quality example, immediate trade at a price `≥ 4` gives the buyer an
  expected surplus at most `−1 < 0`.
-/

namespace TIO.Monopoly

/-- The number of the seven consumers (valuations `1, …, 7`) with valuation at least `p`. -/
noncomputable def sevenCount (p : ℝ) : ℕ :=
  ((Finset.Icc 1 7 : Finset ℕ).filter (fun v : ℕ => p ≤ (v : ℝ))).card

/-- The count for natural prices. -/
def sevenCountNat (k : ℕ) : ℕ := ((Finset.Icc 1 7 : Finset ℕ).filter (fun v : ℕ => k ≤ v)).card

theorem sevenCount_eq_ceil (p : ℝ) : sevenCount p = sevenCountNat ⌈p⌉₊ := by
  unfold sevenCount sevenCountNat
  congr 1
  apply Finset.filter_congr
  intro v _
  rw [Nat.ceil_le]

theorem sevenCountNat_bound (k : ℕ) : k * sevenCountNat k ≤ 16 := by
  rcases Nat.lt_or_ge k 8 with h | h
  · unfold sevenCountNat
    interval_cases k <;> decide
  · have : sevenCountNat k = 0 := by
      unfold sevenCountNat
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv
      simp only [Finset.mem_Icc] at hv
      omega
    rw [this]; omega

/-- **Claim** (Tirole, §1.1.3, p. 73). With a once-and-for-all offer to the seven consumers
(zero cost), every price earns at most `16`, and the monopoly price `4` earns `16`. -/
theorem claim_1_1_3_a :
    (∀ p : ℝ, 0 < p → p * sevenCount p ≤ 16) ∧ (4 : ℝ) * sevenCount 4 = 16 := by
  refine ⟨fun p hp => ?_, ?_⟩
  · rw [sevenCount_eq_ceil p]
    have h1 : p ≤ (⌈p⌉₊ : ℝ) := Nat.le_ceil p
    have h2 : ((⌈p⌉₊ * sevenCountNat ⌈p⌉₊ : ℕ) : ℝ) ≤ 16 := by
      exact_mod_cast sevenCountNat_bound _
    push_cast at h2
    have : p * (sevenCountNat ⌈p⌉₊ : ℝ) ≤ (⌈p⌉₊ : ℝ) * sevenCountNat ⌈p⌉₊ :=
      mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
    linarith
  · rw [sevenCount_eq_ceil 4]
    have : ⌈(4 : ℝ)⌉₊ = 4 := by norm_num
    rw [this]
    have : sevenCountNat 4 = 4 := by decide
    rw [this]; norm_num

/-- **Claim** (Tirole, §1.1.3, p. 73). Facing the residual demand of the consumers with
valuations `1, 2, 3` in the last period, the monopolist charges `2` (profit `4`); this is the
best among all prices. -/
theorem claim_1_1_3_b :
    (∀ p : ℝ, 0 < p →
      p * ((Finset.Icc 1 3 : Finset ℕ).filter (fun v : ℕ => p ≤ (v : ℝ))).card ≤ 4) ∧
      (2 : ℝ) * ((Finset.Icc 1 3 : Finset ℕ).filter (fun v : ℕ => (2 : ℝ) ≤ (v : ℝ))).card = 4 := by
  refine ⟨fun p hp => ?_, ?_⟩
  · have hcongr : (Finset.Icc 1 3 : Finset ℕ).filter (fun v : ℕ => p ≤ (v : ℝ)) =
        (Finset.Icc 1 3 : Finset ℕ).filter (fun v : ℕ => ⌈p⌉₊ ≤ v) := by
      apply Finset.filter_congr
      intro v _
      rw [Nat.ceil_le]
    rw [hcongr]
    have hb : ∀ k : ℕ, k * ((Finset.Icc 1 3 : Finset ℕ).filter (fun v : ℕ => k ≤ v)).card ≤ 4 := by
      intro k
      rcases Nat.lt_or_ge k 4 with h | h
      · interval_cases k <;> decide
      · have : ((Finset.Icc 1 3 : Finset ℕ).filter (fun v : ℕ => k ≤ v)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro v hv
          simp only [Finset.mem_Icc] at hv
          omega
        rw [this]; omega
    have h2 : ((⌈p⌉₊ * ((Finset.Icc 1 3 : Finset ℕ).filter (fun v : ℕ => ⌈p⌉₊ ≤ v)).card : ℕ) : ℝ)
        ≤ 4 := by exact_mod_cast hb _
    push_cast at h2
    have := mul_le_mul_of_nonneg_right (Nat.le_ceil p)
      (Nat.cast_nonneg (α := ℝ) ((Finset.Icc 1 3 : Finset ℕ).filter (fun v : ℕ => ⌈p⌉₊ ≤ v)).card)
    linarith
  · have hcongr : (Finset.Icc 1 3 : Finset ℕ).filter (fun v : ℕ => (2 : ℝ) ≤ (v : ℝ)) =
        (Finset.Icc 1 3 : Finset ℕ).filter (fun v : ℕ => 2 ≤ v) := by
      apply Finset.filter_congr
      intro v _
      constructor
      · intro h; exact_mod_cast h
      · intro h; exact_mod_cast h
    rw [hcongr]
    have : ((Finset.Icc 1 3 : Finset ℕ).filter (fun v : ℕ => 2 ≤ v)).card = 2 := by decide
    rw [this]; norm_num

/-- **Footnote 17** (Tirole, p. 73). A consumer of valuation `v` accepts the price `4` in period
1, rather than wait for the price `2` in period 2, iff `v − 4 ≥ δ(v − 2)`, i.e. iff
`v ≥ (4 − 2δ)/(1 − δ)` (for `δ < 1`). -/
theorem footnote_1_17 {v δ : ℝ} (hδ : δ < 1) :
    v - 4 ≥ δ * (v - 2) ↔ v ≥ (4 - 2 * δ) / (1 - δ) := by
  rw [ge_iff_le, ge_iff_le, div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- **Claim** (Tirole, footnote 17, p. 73: "Such v's exist if the discount factor is not too
close to unity"). Among the valuations `1, …, 7`, some consumer accepts `4` in period 1 iff
`δ ≤ 3/5`; and the consumer of valuation 4 does not buy at `4` when `δ > 0`. -/
theorem claim_1_1_3_c {δ : ℝ} (hδ : δ < 1) :
    ((∃ v ∈ (Finset.Icc 1 7 : Finset ℕ), (v : ℝ) - 4 ≥ δ * ((v : ℝ) - 2)) ↔ δ ≤ 3 / 5) ∧
      (0 < δ → (4 : ℝ) - 4 < δ * (4 - 2)) := by
  refine ⟨⟨fun ⟨v, hv, h⟩ => ?_, fun h => ⟨7, by simp, by push_cast; linarith⟩⟩,
    fun h => by linarith⟩
  simp only [Finset.mem_Icc] at hv
  have : (v : ℝ) ≤ 7 := by exact_mod_cast hv.2
  nlinarith

/-! ### Rent seeking (§1.3) -/

/-- **Claim** (Tirole, §1.3, p. 77). Ten firms each spending `1` for a 10 percent chance of the
rent `10`: each firm's expected rent equals its cost, and the total cost equals the rent
(rent dissipation, axiom 1). -/
theorem claim_1_3_b :
    (1 / 10 : ℝ) * 10 = 1 ∧ (∑ _i ∈ Finset.range 10, (1 : ℝ)) = 10 := by
  refine ⟨by norm_num, ?_⟩
  simp

/-- **Claim** (Tirole, §1.3, p. 77). Free entry into rent seeking: with `n` symmetric firms each
spending `e` for an equal chance `1/n` of the rent `R`, zero expected profit (`R/n = e`) means
the total expenditure `n e` equals the rent. -/
theorem claim_1_3_c {n : ℕ} {R e : ℝ} (hn : 0 < n) (hzero : R / n - e = 0) : n * e = R := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp at hzero
  linarith

/-- **Claim** (Tirole, §1.3, p. 77). When firms bid for a franchise monopoly worth `Rᵢ` to firm
`i`, with the franchise going to the highest bidder at its bid: if all firms are symmetric
(`Rᵢ = R`) and competition drives the winning bid `b` to the rent, the winner keeps nothing
(the highest bid equals the common rent); with asymmetric bidders, a winning bid equal to the
second-highest valuation `R₂ < R₁` leaves the strongest firm `R₁ − R₂ > 0`. -/
theorem claim_1_3_d {R R₁ R₂ : ℝ} (h : R₂ < R₁) : R - R = 0 ∧ 0 < R₁ - R₂ :=
  ⟨sub_self R, sub_pos.2 h⟩

/-! ### Footnote 45 -/

/-- **Footnote 45** (Tirole, p. 86). A high-quality good is worth `5` to the buyer and costs `4`;
a low-quality good is worth `1` and costs `0`; both equally likely. If trade occurs immediately
at a single price `p ≥ 4` (needed for the high-quality seller to trade), the buyer's expected
surplus is at most `(1/2)5 + (1/2)1 − 4 = −1 < 0`. -/
theorem footnote_1_45 {p : ℝ} (hp : 4 ≤ p) :
    (1 / 2 : ℝ) * 5 + (1 / 2) * 1 - p ≤ -1 ∧ (1 / 2 : ℝ) * 5 + (1 / 2) * 1 - 4 = -1 := by
  exact ⟨by linarith, by norm_num⟩

end TIO.Monopoly

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Recycling

Tirole, §1.5.1, pp. 79-80.

A monopolist produces primary aluminium at unit cost `c`; a competitive industry recycles the
fraction `x(p)` of last period's total output when the price is `p`. The period-`t` profit is
`πₜ = [P(qₜ) − c](qₜ − xₜqₜ₋₁)` with `q₀ = 0`, and the monopolist maximises `∑ₜ δᵗπₜ`.

* `claim_1_5_1_a`: if marginal recycling cost `C'` is strictly increasing, the recycled fraction
  `x(p)` defined by `p = C'(x(p))` is strictly increasing.
* `recycling_deviation`: two paths differing only at one date differ in discounted profit by the
  two affected terms; so an optimal path is optimal against one-date deviations.
* `eq_1_7`: in an optimal stationary state, `(p − c)(1 − δx − x'P'q) = −P'(1 − x)q` (1.7), the
  "exercise for the reader" of p. 80.
* `claim_1_5_1_b`, `claim_1_5_1_c`: then `p > c`, and the Lerner index
  `(p − c)/p = (1/ε)(1 − x)/(1 − δx − x'P'q)` is below `1/ε`.
-/

namespace TIO.Monopoly

open Set

/-- **Claim** (Tirole, §1.5.1, p. 79). With a strictly increasing marginal recycling cost `C'`,
the competitive recycled fraction `x(p)`, defined by `p = C'(x(p))`, is a strictly increasing
function of the price. -/
theorem claim_1_5_1_a {C' x : ℝ → ℝ} (hC' : StrictMono C') (hx : ∀ p, C' (x p) = p) :
    StrictMono x := by
  intro p p' hpp'
  by_contra h
  push Not at h
  have := hC'.monotone h
  rw [hx, hx] at this
  linarith

/-- The recycling-period profit `[P(q) − c](q − x(P(q)) q₋)`, with `q₋` last period's output. -/
def recyclingProfit (P x : ℝ → ℝ) (c qprev q : ℝ) : ℝ := (P q - c) * (q - x (P q) * qprev)

/-- The discounted profit stream of a path `q` (with `q 0 = 0`): the term for date `n + 1` is
`δ^{n+1} π(qₙ, qₙ₊₁)`. -/
def recyclingTerm (P x : ℝ → ℝ) (c δ : ℝ) (q : ℕ → ℝ) (n : ℕ) : ℝ :=
  δ ^ (n + 1) * recyclingProfit P x c (q n) (q (n + 1))

/-- The present discounted value `Π = ∑_{t ≥ 1} δᵗπₜ` (Tirole, p. 80). -/
noncomputable def recyclingValue (P x : ℝ → ℝ) (c δ : ℝ) (q : ℕ → ℝ) : ℝ :=
  ∑' n, recyclingTerm P x c δ q n

/-- A path is optimal: it starts from `q₀ = 0`, its profit stream is summable, and no other such
path does better. -/
def IsOptimalRecyclingPath (P x : ℝ → ℝ) (c δ : ℝ) (q : ℕ → ℝ) : Prop :=
  q 0 = 0 ∧ Summable (recyclingTerm P x c δ q) ∧
    ∀ q' : ℕ → ℝ, q' 0 = 0 → Summable (recyclingTerm P x c δ q') →
      recyclingValue P x c δ q' ≤ recyclingValue P x c δ q

/-- Changing the output at a single date `m + 1` changes the discounted profit by the two
affected terms. -/
theorem recycling_deviation {P x : ℝ → ℝ} {c δ : ℝ} {q : ℕ → ℝ} (m : ℕ) (y : ℝ)
    (hs : Summable (recyclingTerm P x c δ q)) :
    Summable (recyclingTerm P x c δ (Function.update q (m + 1) y)) ∧
      recyclingValue P x c δ (Function.update q (m + 1) y) - recyclingValue P x c δ q =
        δ ^ (m + 1) * (recyclingProfit P x c (q m) y - recyclingProfit P x c (q m) (q (m + 1))) +
        δ ^ (m + 2) * (recyclingProfit P x c y (q (m + 2)) -
          recyclingProfit P x c (q (m + 1)) (q (m + 2))) := by
  set q' := Function.update q (m + 1) y
  set d : ℕ → ℝ := fun n => recyclingTerm P x c δ q' n - recyclingTerm P x c δ q n with hd
  have hzero : ∀ n ∉ ({m, m + 1} : Finset ℕ), d n = 0 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp only [hd, recyclingTerm, q']
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    ring
  have hds : Summable d := summable_of_ne_finset_zero hzero
  have hs' : Summable (recyclingTerm P x c δ q') := by
    have := hds.add hs
    refine this.congr (fun n => ?_)
    simp [hd]
  refine ⟨hs', ?_⟩
  unfold recyclingValue
  rw [← hs'.tsum_sub hs, tsum_eq_sum hzero, Finset.sum_pair (by omega)]
  simp only [hd, recyclingTerm, q', Function.update_self,
    Function.update_of_ne (show m ≠ m + 1 by omega),
    Function.update_of_ne (show m + 2 ≠ m + 1 by omega)]
  ring

/-- An optimal path is optimal against a deviation at any single date `m + 1`:
`π(qₘ, y) + δπ(y, qₘ₊₂) ≤ π(qₘ, qₘ₊₁) + δπ(qₘ₊₁, qₘ₊₂)` (for `δ > 0`). -/
theorem recycling_one_date {P x : ℝ → ℝ} {c δ : ℝ} {q : ℕ → ℝ} (hδ : 0 < δ)
    (hq : IsOptimalRecyclingPath P x c δ q) (m : ℕ) (y : ℝ) :
    recyclingProfit P x c (q m) y + δ * recyclingProfit P x c y (q (m + 2)) ≤
      recyclingProfit P x c (q m) (q (m + 1)) +
        δ * recyclingProfit P x c (q (m + 1)) (q (m + 2)) := by
  obtain ⟨hs', heq⟩ := recycling_deviation (P := P) (x := x) (c := c) m y hq.2.1
  have h0 : Function.update q (m + 1) y 0 = 0 := by
    rw [Function.update_of_ne (by omega)]; exact hq.1
  have hle := hq.2.2 _ h0 hs'
  have hpos : 0 < δ ^ (m + 1) := pow_pos hδ _
  have : δ ^ (m + 1) * ((recyclingProfit P x c (q m) y + δ * recyclingProfit P x c y (q (m + 2)))
      - (recyclingProfit P x c (q m) (q (m + 1)) +
        δ * recyclingProfit P x c (q (m + 1)) (q (m + 2)))) ≤ 0 := by
    have e : δ ^ (m + 2) = δ ^ (m + 1) * δ := pow_succ δ (m + 1)
    rw [e] at heq
    nlinarith
  have := (mul_nonpos_iff.1 this)
  rcases this with ⟨h1, h2⟩ | ⟨h1, _⟩
  · linarith
  · linarith

/-- The stationary path with output `q̄` from date 1 on. -/
def stationaryPath (qbar : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else qbar

/-- An instance of `IsOptimalRecyclingPath`: without recycling (`x ≡ 0`), demand `P(q) = 1 − q`
and zero cost, the stationary path at the static monopoly output `1/2` is optimal
(`0 ≤ δ < 1`). -/
theorem isOptimalRecyclingPath_instance {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1) :
    IsOptimalRecyclingPath (fun q => 1 - q) (fun _ => 0) 0 δ (stationaryPath (1 / 2)) := by
  have hgeo : Summable (fun n : ℕ => δ ^ (n + 1) * (1 / 4 : ℝ)) := by
    have := (summable_geometric_of_lt_one hδ0 hδ).mul_left (δ * (1 / 4))
    refine this.congr (fun n => ?_)
    ring
  have hterm : ∀ n, recyclingTerm (fun q => 1 - q) (fun _ => 0) 0 δ (stationaryPath (1 / 2)) n =
      δ ^ (n + 1) * (1 / 4) := by
    intro n
    simp only [recyclingTerm, recyclingProfit, stationaryPath, show n + 1 ≠ 0 by omega,
      ↓reduceIte]
    ring
  have hs : Summable (recyclingTerm (fun q => 1 - q) (fun _ => 0) 0 δ (stationaryPath (1 / 2))) :=
    hgeo.congr (fun n => (hterm n).symm)
  refine ⟨by simp [stationaryPath], hs, fun q' _ hs' => ?_⟩
  unfold recyclingValue
  apply hs'.tsum_le_tsum _ hs
  intro n
  rw [hterm n]
  simp only [recyclingTerm, recyclingProfit, zero_mul, sub_zero]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hδ0 _)
  nlinarith [sq_nonneg (q' (n + 1) - 1 / 2)]

/-- **Equation (1.7)** (Tirole, §1.5.1, p. 80; left as an exercise for the reader). If the
stationary path `q̄ > 0` is optimal, with `P` differentiable at `q̄` (`P'`), `x` differentiable
at `p = P(q̄)` (`x'`) and `δ > 0`, then
`(p − c)(1 − δx − x'P'q̄) = −P'(1 − x)q̄`. -/
theorem eq_1_7 {P x : ℝ → ℝ} {c δ qbar P' x' : ℝ} (hδ : 0 < δ)
    (hq : IsOptimalRecyclingPath P x c δ (stationaryPath qbar))
    (hP : HasDerivAt P P' qbar) (hx : HasDerivAt x x' (P qbar)) :
    (P qbar - c) * (1 - δ * x (P qbar) - x' * P' * qbar) = -P' * (1 - x (P qbar)) * qbar := by
  have hone := recycling_one_date hδ hq 1
  simp only [stationaryPath, one_ne_zero, ↓reduceIte, show (1 : ℕ) + 1 ≠ 0 by omega,
    show (1 : ℕ) + 2 ≠ 0 by omega] at hone
  set f : ℝ → ℝ := fun y => recyclingProfit P x c qbar y + δ * recyclingProfit P x c y qbar
    with hf
  have hmax : IsLocalMax f qbar := Filter.Eventually.of_forall (fun y => hone y)
  have hxP : HasDerivAt (fun y => x (P y)) (x' * P') qbar := hx.comp qbar hP
  have d1 : HasDerivAt (fun y => recyclingProfit P x c qbar y)
      (P' * (qbar - x (P qbar) * qbar) + (P qbar - c) * (1 - x' * P' * qbar)) qbar := by
    have h := (hP.sub_const c).mul ((hasDerivAt_id qbar).sub (hxP.mul_const qbar))
    unfold recyclingProfit
    refine h.congr_deriv ?_
    simp only [Pi.sub_apply, id]
  have d2 : HasDerivAt (fun y => recyclingProfit P x c y qbar) ((P qbar - c) * (-x (P qbar)))
      qbar := by
    have h := ((hasDerivAt_id qbar).const_mul (x (P qbar))).const_sub qbar
    have h2 := h.const_mul (P qbar - c)
    unfold recyclingProfit
    refine h2.congr_deriv ?_
    ring
  have h0 := hmax.hasDerivAt_eq_zero (d1.add (d2.const_mul δ))
  linarith

/-- **Claim** (Tirole, §1.5.1, p. 80). Since `x' > 0` and `P' < 0`, (1.7) implies `p > c` (for
`0 ≤ x < 1`, `δ < 1`, `q̄ > 0`). -/
theorem claim_1_5_1_b {p c δ xv x' P' q : ℝ} (hx' : 0 < x') (hP' : P' < 0) (hx0 : 0 ≤ xv)
    (hx1 : xv < 1) (hδ : δ < 1) (hq : 0 < q)
    (h17 : (p - c) * (1 - δ * xv - x' * P' * q) = -P' * (1 - xv) * q) :
    0 < 1 - δ * xv - x' * P' * q ∧ c < p := by
  have hden : 0 < 1 - δ * xv - x' * P' * q := by
    have : x' * P' * q < 0 := by
      have := mul_neg_of_pos_of_neg hx' hP'
      exact mul_neg_of_neg_of_pos this hq
    nlinarith
  refine ⟨hden, ?_⟩
  have hrhs : 0 < -P' * (1 - xv) * q := by
    have : 0 < -P' * (1 - xv) := mul_pos (by linarith) (by linarith)
    exact mul_pos this hq
  rw [← h17] at hrhs
  by_contra hle
  push Not at hle
  nlinarith

/-- **Claim** (Tirole, §1.5.1, p. 80). With `ε = −P/(P'q)`, (1.7) can be rewritten as
`(p − c)/p = (1/ε)(1 − x)/(1 − δx − x'P'q)`, and the Lerner index is lower than `1/ε`, the one
chosen by a monopolist in an industry without recycling. -/
theorem claim_1_5_1_c {p c δ xv x' P' q : ℝ} (hp : 0 < p) (hx' : 0 < x') (hP' : P' < 0)
    (hx0 : 0 ≤ xv) (hx1 : xv < 1) (hδ : δ < 1) (hq : 0 < q)
    (h17 : (p - c) * (1 - δ * xv - x' * P' * q) = -P' * (1 - xv) * q) :
    (p - c) / p = 1 / (-p / (P' * q)) * ((1 - xv) / (1 - δ * xv - x' * P' * q)) ∧
      (p - c) / p < 1 / (-p / (P' * q)) := by
  obtain ⟨hden, _⟩ := claim_1_5_1_b hx' hP' hx0 hx1 hδ hq h17
  have hPq : P' * q ≠ 0 := (mul_neg_of_neg_of_pos hP' hq).ne
  have heq : (p - c) / p = 1 / (-p / (P' * q)) * ((1 - xv) / (1 - δ * xv - x' * P' * q)) := by
    have hpc : p - c = -P' * (1 - xv) * q / (1 - δ * xv - x' * P' * q) := by
      rw [eq_div_iff hden.ne']; exact h17
    rw [hpc]
    field_simp
  refine ⟨heq, ?_⟩
  rw [heq]
  have hinv : 0 < 1 / (-p / (P' * q)) := by
    rw [one_div_pos]
    exact div_pos_of_neg_of_neg (by linarith) (mul_neg_of_neg_of_pos hP' hq)
  have hratio : (1 - xv) / (1 - δ * xv - x' * P' * q) < 1 := by
    rw [div_lt_one hden]
    have : x' * P' * q < 0 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hx' hP') hq
    nlinarith
  calc 1 / (-p / (P' * q)) * ((1 - xv) / (1 - δ * xv - x' * P' * q))
      < 1 / (-p / (P' * q)) * 1 := mul_lt_mul_of_pos_left hratio hinv
    _ = 1 / (-p / (P' * q)) := mul_one _

end TIO.Monopoly

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Infinite-horizon durable-good monopoly: Exercises 1.8 and 1.9

Tirole, §1.5.2.2-§1.5.2.3, pp. 83-85, with the Answers, pp. 89-90.

Consumers and monopolist are infinitely lived, the good is infinitely durable and costless,
valuations (present values) are uniform; we measure the mass of consumers by the length of the
valuation interval (density 1; Tirole's `V(v)` divides by `v`, a normalisation).

Exercise 1.8 (no commitment, Sobel-Takahashi): buyers with valuation above `w(p) = λp` buy at
price `p`; facing the cutoff `v`, the monopolist charges `μv`.
* `exercise_1_8_i`: the payoff from cutoff `v` is `κv²`, `κ = μ(1 − λμ)/(1 − δλ²μ²)`.
* `exercise_1_8_ii`: given `κ`, `μv` solves the monopolist's problem `max_p (v − λp)p + δκ(λp)²`
  iff `1 − 2λμ + δλ²μ² = 0` (`exercise_1_8_ii_nec`, `exercise_1_8_ii_suff`).
* `exercise_1_8_iii`: the indifference of `w(p)` is `λ − 1 = δλ(1 − μ)`, and then a buyer
  prefers buying now to waiting one period iff `v ≥ λp`.
* `exercise_1_8_iv`: the unique solution with `λ > 1`, `λμ < 1` is `λ = 1/√(1 − δ)`,
  `μ = (√(1 − δ) − (1 − δ))/δ`; `exercise_1_8_iv_limit`: `μ → 0` as `δ → 1`, and the profit as a
  fraction of the commitment profit, `2μ`, tends to 0 (correction 4).

Exercise 1.9 (commitment to `p₀, p₁, …`):
* `exercise_1_9_i`: a price at least as high as an earlier one is accepted by nobody.
* `exercise_1_9_ii`: the first-order conditions (partial derivatives of the objective) and
  `exercise_1_9_ii_unique` (the book's uniqueness argument: a nonconstant solution of the
  recursion eventually has negative prices).
* `exercise_1_9_iii`: the constant price `pᵐ = V/2` (`= 1/(2(1 − δ))` for `V = 1/(1 − δ)`) is
  optimal among all bounded price paths: every path earns at most `V²/4`.
-/

namespace TIO.Monopoly

open Filter Topology

/-! ### Exercise 1.8 -/

/-- **Exercise 1.8 (i)** (Tirole, p. 83; Answers, p. 90). With cutoff `v`, linear rules give
cutoffs `bₖ = (λμ)ᵏv` and prices `pₖ = μbₖ`; the monopolist's payoff
`∑ₖ δᵏ pₖ(bₖ − bₖ₊₁)` equals `κv²` with `κ = μ(1 − λμ)/(1 − δ(λμ)²)`. -/
theorem exercise_1_8_i {lam μ δ v : ℝ} (h0 : 0 ≤ δ * (lam * μ) ^ 2)
    (h1 : δ * (lam * μ) ^ 2 < 1) :
    HasSum (fun k : ℕ => δ ^ k * (μ * ((lam * μ) ^ k * v)) *
        ((lam * μ) ^ k * v - (lam * μ) ^ (k + 1) * v))
      (μ * (1 - lam * μ) / (1 - δ * (lam * μ) ^ 2) * v ^ 2) := by
  have hg := (hasSum_geometric_of_lt_one h0 h1).mul_left (μ * (1 - lam * μ) * v ^ 2)
  have e : μ * (1 - lam * μ) / (1 - δ * (lam * μ) ^ 2) * v ^ 2 =
      μ * (1 - lam * μ) * v ^ 2 * (1 - δ * (lam * μ) ^ 2)⁻¹ := by
    field_simp
  rw [e]
  refine hg.congr_fun (fun k => ?_)
  rw [mul_pow δ, ← pow_mul, pow_succ, mul_pow lam μ]
  ring

/-- The monopolist's one-period problem facing cutoff `v`, with continuation `κb²` from the
next cutoff `b = λp`: `(v − λp)p + δκ(λp)²` (Tirole, Answers, p. 90). -/
def coaseStep (lam δ κ v p : ℝ) : ℝ := (v - lam * p) * p + δ * κ * (lam * p) ^ 2

/-- **Exercise 1.8 (ii)**, sufficiency (Tirole, p. 83). If `1 − 2λμ + δλ²μ² = 0`, `μ > 0`, and
`κ = μ/2`, then `μv` maximises `(v − λp)p + δκ(λp)²` and the value is `κv²` (so `κ` is
self-consistent: it equals the payoff formula of (i)). -/
theorem exercise_1_8_ii_suff {lam μ δ v : ℝ} (hμ : 0 < μ) (hδ : δ < 1)
    (heq : 1 - 2 * lam * μ + δ * lam ^ 2 * μ ^ 2 = 0) :
    (∀ p, coaseStep lam δ (μ / 2) v p ≤ coaseStep lam δ (μ / 2) v (μ * v)) ∧
      coaseStep lam δ (μ / 2) v (μ * v) = μ / 2 * v ^ 2 ∧
      μ / 2 = μ * (1 - lam * μ) / (1 - δ * (lam * μ) ^ 2) := by
  have hval : coaseStep lam δ (μ / 2) v (μ * v) = μ / 2 * v ^ 2 := by
    unfold coaseStep
    linear_combination (μ * v ^ 2 / 2) * heq
  refine ⟨fun p => ?_, hval, ?_⟩
  · rw [hval]
    unfold coaseStep
    have hid : μ / 2 * v ^ 2 - ((v - lam * p) * p + δ * (μ / 2) * (lam * p) ^ 2) =
        (p - μ * v) ^ 2 / (2 * μ) := by
      rw [eq_div_iff (by positivity)]
      linear_combination (-(p ^ 2)) * heq
    have : 0 ≤ (p - μ * v) ^ 2 / (2 * μ) := by positivity
    linarith
  · have hd : 1 - δ * (lam * μ) ^ 2 = 2 * (1 - lam * μ) := by linear_combination -heq
    rcases eq_or_ne (1 - lam * μ) 0 with h | h
    · exfalso
      have : lam * μ = 1 := by linarith
      have : δ = 1 := by
        have := heq
        rw [show δ * lam ^ 2 * μ ^ 2 = δ * (lam * μ) ^ 2 by ring, show 2 * lam * μ = 2 * (lam * μ)
          by ring, ‹lam * μ = 1›] at this
        linarith
      linarith
    · rw [hd, eq_div_iff (mul_ne_zero two_ne_zero h)]
      ring

/-- **Exercise 1.8 (ii)**, necessity (Tirole, p. 83; Answers, p. 90: "differentiating with
respect to `p₁` gives `v − 2λp₁ + δλp₂ = 0`"). If `μv` (`v ≠ 0`) maximises the monopolist's
problem with the payoff coefficient `κ` of (i), `κ(1 − δλ²μ²) = μ(1 − λμ)`, then
`1 − 2λμ + δλ²μ² = 0`. -/
theorem exercise_1_8_ii_nec {lam μ δ κ v : ℝ} (hv : v ≠ 0)
    (hmax : ∀ p, coaseStep lam δ κ v p ≤ coaseStep lam δ κ v (μ * v))
    (hκ : κ * (1 - δ * lam ^ 2 * μ ^ 2) = μ * (1 - lam * μ)) :
    1 - 2 * lam * μ + δ * lam ^ 2 * μ ^ 2 = 0 := by
  have hd : HasDerivAt (coaseStep lam δ κ v) (v - 2 * lam * (μ * v) + 2 * δ * κ * lam ^ 2 *
      (μ * v)) (μ * v) := by
    have hl : HasDerivAt (fun p => lam * p) lam (μ * v) := by
      simpa using (hasDerivAt_id (μ * v)).const_mul lam
    have h := ((hl.const_sub v).mul (hasDerivAt_id (μ * v))).add ((hl.pow 2).const_mul (δ * κ))
    unfold coaseStep
    refine h.congr_deriv ?_
    simp only [id]
    ring
  have h0 := IsLocalMax.hasDerivAt_eq_zero (Eventually.of_forall hmax) hd
  have hfoc : 1 - 2 * lam * μ + 2 * δ * κ * lam ^ 2 * μ = 0 := by
    have : v * (1 - 2 * lam * μ + 2 * δ * κ * lam ^ 2 * μ) = 0 := by linear_combination h0
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hv
    · exact h
  linear_combination (1 - δ * lam ^ 2 * μ ^ 2) * hfoc - 2 * δ * lam ^ 2 * μ * hκ

/-- **Exercise 1.8 (iii)** (Tirole, p. 83; Answers, p. 90). The buyer with valuation `λp` is
indifferent between buying at `p` and buying next period at `μ(λp)` iff
`λ − 1 = δλ(1 − μ)` (for `p ≠ 0`); and then (with `δ < 1`, `p > 0`) a buyer prefers buying now
to waiting one period iff his valuation is at least `λp`. -/
theorem exercise_1_8_iii {lam μ δ p : ℝ} (hp : 0 < p) (hδ : δ < 1) :
    (lam * p - p = δ * (lam * p - μ * (lam * p)) ↔ lam - 1 = δ * lam * (1 - μ)) ∧
      (lam - 1 = δ * lam * (1 - μ) →
        ∀ v, (δ * (v - μ * (lam * p)) ≤ v - p ↔ lam * p ≤ v)) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h v => ?_⟩
  · have : p * (lam - 1 - δ * lam * (1 - μ)) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · linarith
  · linear_combination p * h
  · have key : v - p - δ * (v - μ * (lam * p)) = (1 - δ) * (v - lam * p) := by
      linear_combination p * h
    constructor
    · intro hle
      by_contra hlt
      push Not at hlt
      have : (1 - δ) * (v - lam * p) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
      linarith
    · intro hle
      have : 0 ≤ (1 - δ) * (v - lam * p) := mul_nonneg (by linarith) (by linarith)
      linarith

/-- **Exercise 1.8 (iv)** (Tirole, p. 83; Answers, p. 90). For `0 < δ < 1`, with
`s = √(1 − δ)`: `λ = 1/s`, `μ = (s − (1 − δ))/δ` solve (ii) and (iii), with `λ > 1`, `0 < μ < 1`,
`λμ = (1 − s)/δ < 1`; and this is the only solution with `λμ < 1`. -/
theorem exercise_1_8_iv {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    let s := Real.sqrt (1 - δ)
    (1 - 2 * (1 / s) * ((s - (1 - δ)) / δ) + δ * (1 / s) ^ 2 * ((s - (1 - δ)) / δ) ^ 2 = 0 ∧
      1 / s - 1 = δ * (1 / s) * (1 - (s - (1 - δ)) / δ) ∧ 1 < 1 / s ∧
      0 < (s - (1 - δ)) / δ ∧ (s - (1 - δ)) / δ < 1 ∧
      1 / s * ((s - (1 - δ)) / δ) = (1 - s) / δ ∧ (1 - s) / δ < 1) ∧
    ∀ lam μ : ℝ, lam * μ < 1 → 1 - 2 * lam * μ + δ * lam ^ 2 * μ ^ 2 = 0 →
      lam - 1 = δ * lam * (1 - μ) → lam = 1 / s ∧ μ = (s - (1 - δ)) / δ := by
  intro s
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hss : s ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
  clear_value s
  have hδ' : δ = 1 - s ^ 2 := by linarith
  subst hδ'
  have hs1 : s < 1 := by nlinarith
  have hsδ : s ^ 2 < s := by nlinarith
  have hn : (1 - s ^ 2) ≠ 0 := by linarith
  have hn1 : (1 - s) ≠ 0 := by linarith
  have hsn : s ≠ 0 := hs0.ne'
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun lam μ ha heq hind => ?_⟩
  · field_simp; ring
  · field_simp; ring
  · rw [lt_div_iff₀ hs0]; linarith
  · apply div_pos _ h0; nlinarith
  · rw [div_lt_one h0]; nlinarith
  · field_simp; ring
  · rw [div_lt_one h0]; nlinarith
  · set a := lam * μ with ha'
    have hq : (1 - s ^ 2) * a ^ 2 - 2 * a + 1 = 0 := by rw [ha']; linear_combination heq
    have hroot : a = (1 - s) / (1 - s ^ 2) := by
      have hfac : ((1 - s ^ 2) * a - (1 - s)) * ((1 - s ^ 2) * a - (1 + s)) = 0 := by
        linear_combination (1 - s ^ 2) * hq
      rcases mul_eq_zero.1 hfac with h | h
      · field_simp; linarith
      · exfalso
        have : (1 - s ^ 2) * a = 1 + s := by linarith
        have : (1 - s ^ 2) * a < 1 - s ^ 2 := by nlinarith
        nlinarith
    have hlam : lam * s ^ 2 = s := by
      have : lam - 1 = (1 - s ^ 2) * lam - (1 - s ^ 2) * a := by
        rw [ha']; linear_combination hind
      have : lam * s ^ 2 = 1 - (1 - s ^ 2) * a := by linarith
      rw [this, hroot]
      field_simp
      ring
    have hlam' : lam = 1 / s := by
      field_simp
      nlinarith
    refine ⟨hlam', ?_⟩
    have hlam0 : lam ≠ 0 := by rw [hlam']; positivity
    have hμ : μ = a / lam := by rw [ha']; field_simp
    rw [hμ, hroot, hlam']
    field_simp
    ring

/-- **Exercise 1.8 (iv)**, the limit (Tirole, p. 83: "the monopolist's profit tends to zero";
Answers, p. 90: `lim_{δ→1} μ = 0`). As `δ → 1⁻`, `μ(δ) = (√(1 − δ) − (1 − δ))/δ → 0`. With
valuations `v` uniform on `[0, 1/(1 − δ)]` (unit mass, density `1 − δ`) the profit is
`(1 − δ)κ/(1 − δ)² = μ/(2(1 − δ))`, and the commitment (static monopoly) profit is
`1/(4(1 − δ))`: their ratio is `2μ → 0` (correction 4: in absolute terms the profit is
`(1 − s)/(2δs)`, which diverges, because the valuations scale with `1/(1 − δ)`). -/
theorem exercise_1_8_iv_limit :
    Tendsto (fun δ : ℝ => (Real.sqrt (1 - δ) - (1 - δ)) / δ) (𝓝[<] 1) (𝓝 0) ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 →
        (Real.sqrt (1 - δ) - (1 - δ)) / δ / (2 * (1 - δ)) / (1 / (4 * (1 - δ))) =
          2 * ((Real.sqrt (1 - δ) - (1 - δ)) / δ) := by
  refine ⟨?_, fun δ h0 h1 => ?_⟩
  · have hc : ContinuousAt (fun δ : ℝ => (Real.sqrt (1 - δ) - (1 - δ)) / δ) 1 := by
      apply ContinuousAt.div _ continuousAt_id one_ne_zero
      fun_prop
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    simpa using this
  · have : 1 - δ ≠ 0 := by linarith
    field_simp
    ring

/-! ### Exercise 1.9 -/

/-- **Exercise 1.9 (i)** (Tirole, p. 85; Answers, p. 90). Under any committed price sequence, a
consumer who buys at date `t` with positive surplus, choosing `t` to maximise `δᵗ(v − pₜ)`,
pays a price strictly below every earlier price; so a price `pₜ ≥ pₜ₋ₖ` is accepted by no
consumer, and replacing `pₜ` by `min_{k ≥ 0} pₜ₋ₖ` changes nothing. -/
theorem exercise_1_9_i {δ v : ℝ} {p : ℕ → ℝ} {t : ℕ} (h0 : 0 < δ) (h1 : δ < 1)
    (hopt : ∀ s, δ ^ s * (v - p s) ≤ δ ^ t * (v - p t)) (hpos : 0 < δ ^ t * (v - p t)) :
    ∀ s < t, p t < p s := by
  intro s hs
  by_contra hle
  push Not at hle
  have hvt : 0 < v - p t := by
    have := pow_pos h0 t
    exact pos_of_mul_pos_right hpos this.le
  have hlt : δ ^ t < δ ^ s := pow_lt_pow_right_of_lt_one₀ h0 h1 hs
  have := hopt s
  have : δ ^ t * (v - p t) < δ ^ s * (v - p s) := by
    calc δ ^ t * (v - p t) < δ ^ s * (v - p t) := mul_lt_mul_of_pos_right hlt hvt
      _ ≤ δ ^ s * (v - p s) := mul_le_mul_of_nonneg_left (by linarith) (pow_pos h0 s).le
  linarith

/-- The cutoff valuation at date `t + 1` under a committed path: the buyer indifferent between
`pₜ` and `pₜ₊₁`, `(v − pₜ) = δ(v − pₜ₊₁)` (Tirole, Answers to Exercise 1.9 (ii), p. 90). -/
noncomputable def commitCutoff (δ V : ℝ) (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => V
  | t + 1 => (p t - δ * p (t + 1)) / (1 - δ)

/-- The revenue up to date `N`: `∑_{t < N} δᵗ pₜ (bₜ − bₜ₊₁)`. -/
noncomputable def commitPartial (δ V : ℝ) (p : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ t ∈ Finset.range N, δ ^ t * p t * (commitCutoff δ V p t - commitCutoff δ V p (t + 1))

/-- Summation by parts: `∑_{t<N} δᵗpₜ(bₜ − bₜ₊₁) = (1 − δ)∑_{s=1}^{N} δ^{s−1} bₛ(b₀ − bₛ) +
δᴺ pₙ(b₀ − bₙ)`. -/
theorem commitPartial_eq {δ V : ℝ} (hδ : δ < 1) (p : ℕ → ℝ) (N : ℕ) :
    commitPartial δ V p N =
      (1 - δ) * ∑ s ∈ Finset.range N, δ ^ s * commitCutoff δ V p (s + 1) *
        (V - commitCutoff δ V p (s + 1)) + δ ^ N * p N * (V - commitCutoff δ V p N) := by
  have h1 : (1 - δ) ≠ 0 := by linarith
  induction N with
  | zero => simp [commitPartial, commitCutoff]
  | succ n ih =>
    unfold commitPartial at ih ⊢
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [commitCutoff]
    cases n with
    | zero =>
      simp only [pow_zero, Finset.range_zero, Finset.sum_empty]
      field_simp
      ring
    | succ m =>
      field_simp
      ring

/-- **Exercise 1.9 (iii)** (Tirole, p. 85; Answers, p. 90). Under commitment, with valuations
uniform on `[0, V]`, every bounded price path (`|pₜ| ≤ M`) whose revenue series
`∑ δᵗpₜ(bₜ − bₜ₊₁)` converges earns at most `V²/4`, and the constant path `pₜ = V/2` earns
exactly `V²/4`: "no haggling" is optimal and the optimal price is the static monopoly price
(`1/(2(1 − δ))` for `V = 1/(1 − δ)`). -/
theorem exercise_1_9_iii {δ V M R : ℝ} {p : ℕ → ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (hM : ∀ t, |p t| ≤ M)
    (hR : HasSum (fun t => δ ^ t * p t * (commitCutoff δ V p t - commitCutoff δ V p (t + 1)))
      R) :
    R ≤ V ^ 2 / 4 ∧
      HasSum (fun t => δ ^ t * (fun _ => V / 2) t *
        (commitCutoff δ V (fun _ => V / 2) t - commitCutoff δ V (fun _ => V / 2) (t + 1)))
        (V ^ 2 / 4) := by
  have hne : (1 - δ) ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · have hlim : Tendsto (commitPartial δ V p) atTop (𝓝 R) := hR.tendsto_sum_nat
    -- upper bound for the partial sums
    have hbound : ∀ N, commitPartial δ V p N ≤
        V ^ 2 / 4 * (1 - δ ^ N) + δ ^ N * (p N * (V - commitCutoff δ V p N)) := by
      intro N
      rw [commitPartial_eq h1]
      have hs : ∑ s ∈ Finset.range N, δ ^ s * commitCutoff δ V p (s + 1) *
          (V - commitCutoff δ V p (s + 1)) ≤ ∑ s ∈ Finset.range N, δ ^ s * (V ^ 2 / 4) := by
        apply Finset.sum_le_sum
        intro s _
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg h0 s)
        nlinarith [sq_nonneg (commitCutoff δ V p (s + 1) - V / 2)]
      have hgeo : (1 - δ) * ∑ s ∈ Finset.range N, δ ^ s * (V ^ 2 / 4) =
          V ^ 2 / 4 * (1 - δ ^ N) := by
        rw [← Finset.sum_mul, geom_sum_eq (by linarith : δ ≠ 1)]
        have hne2 : δ - 1 ≠ 0 := by linarith
        field_simp
        ring
      have := mul_le_mul_of_nonneg_left hs (by linarith : (0 : ℝ) ≤ 1 - δ)
      rw [hgeo] at this
      linarith
    -- the remainder term tends to 0
    have hcut : ∀ N, |commitCutoff δ V p N| ≤ |V| + 2 * M / (1 - δ) := by
      intro N
      cases N with
      | zero =>
        simp only [commitCutoff]
        have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
        have : 0 ≤ 2 * M / (1 - δ) := div_nonneg (by linarith) (by linarith)
        linarith
      | succ n =>
        simp only [commitCutoff]
        rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 - δ)]
        have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
        have : |p n - δ * p (n + 1)| ≤ 2 * M := by
          calc |p n - δ * p (n + 1)| ≤ |p n| + |δ * p (n + 1)| := abs_sub _ _
            _ ≤ M + M := by
              apply add_le_add (hM n)
              rw [abs_mul, abs_of_nonneg h0]
              have := hM (n + 1)
              nlinarith [abs_nonneg (p (n + 1))]
            _ = 2 * M := by ring
        have : |p n - δ * p (n + 1)| / (1 - δ) ≤ 2 * M / (1 - δ) :=
          div_le_div_of_nonneg_right this (by linarith)
        have : 0 ≤ |V| := abs_nonneg V
        linarith
    set K := M * (|V| + (|V| + 2 * M / (1 - δ))) with hK
    have hrem : Tendsto (fun N => δ ^ N * (p N * (V - commitCutoff δ V p N))) atTop (𝓝 0) := by
      have hgeo := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const K
      rw [zero_mul] at hgeo
      apply squeeze_zero_norm _ hgeo
      intro N
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 N), abs_mul]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg h0 N)
      apply mul_le_mul (hM N) _ (abs_nonneg _) (le_trans (abs_nonneg _) (hM 0))
      calc |V - commitCutoff δ V p N| ≤ |V| + |commitCutoff δ V p N| := abs_sub _ _
        _ ≤ |V| + (|V| + 2 * M / (1 - δ)) := by linarith [hcut N]
    have hup : Tendsto (fun N => V ^ 2 / 4 * (1 - δ ^ N) +
        δ ^ N * (p N * (V - commitCutoff δ V p N))) atTop (𝓝 (V ^ 2 / 4)) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_sub 1).const_mul (V ^ 2 / 4)
      have := this.add hrem
      simpa using this
    exact le_of_tendsto_of_tendsto' hlim hup hbound
  · have hterm : ∀ t, δ ^ t * (fun _ => V / 2) t *
        (commitCutoff δ V (fun _ => V / 2) t - commitCutoff δ V (fun _ => V / 2) (t + 1)) =
        if t = 0 then V ^ 2 / 4 else 0 := by
      intro t
      cases t with
      | zero => simp only [commitCutoff, pow_zero, ↓reduceIte]; field_simp; ring
      | succ n =>
        simp only [commitCutoff, Nat.succ_ne_zero, ↓reduceIte]
        field_simp
        ring
    rw [show (fun t => δ ^ t * (fun _ => V / 2) t *
        (commitCutoff δ V (fun _ => V / 2) t - commitCutoff δ V (fun _ => V / 2) (t + 1))) =
        fun t => if t = 0 then V ^ 2 / 4 else 0 from funext hterm]
    exact hasSum_ite_eq 0 (V ^ 2 / 4)

/-- **Exercise 1.9 (ii)** (Tirole, p. 85; Answers, p. 90). The price `pₜ = x` enters only the
revenue terms of dates `t − 1`, `t`, `t + 1`, through the cutoffs `bₜ = (e − δx)/(1 − δ)` and
`bₜ₊₁ = (x − δf)/(1 − δ)` (`e = pₜ₋₁`, `f = pₜ₊₁`; `B = bₜ₋₁`, `C = bₜ₊₂` do not depend on `x`).
Divided by `δ^{t−1}`, their sum has derivative `2δ(e − (1 + δ)x + δf)/(1 − δ)`; so the
first-order condition for `t ≥ 1` is `pₜ = (pₜ₋₁ + δpₜ₊₁)/(1 + δ)`. -/
theorem exercise_1_9_ii {δ B C e f x : ℝ} (hδ : δ ≠ 1) :
    HasDerivAt (fun y => e * (B - (e - δ * y) / (1 - δ)) +
        δ * (y * ((e - δ * y) / (1 - δ) - (y - δ * f) / (1 - δ))) +
        δ ^ 2 * (f * ((y - δ * f) / (1 - δ) - C)))
      (2 * δ * (e - (1 + δ) * x + δ * f) / (1 - δ)) x := by
  have h1 : (1 - δ) ≠ 0 := sub_ne_zero.2 (Ne.symm hδ)
  have hlin : ∀ (u v : ℝ), HasDerivAt (fun y => (u - v * y) / (1 - δ)) (-v / (1 - δ)) x := by
    intro u v
    have := ((hasDerivAt_id x).const_mul v |>.const_sub u).div_const (1 - δ)
    simpa using this
  have hlin2 : HasDerivAt (fun y => (y - δ * f) / (1 - δ)) (1 / (1 - δ)) x := by
    have := ((hasDerivAt_id x).sub_const (δ * f)).div_const (1 - δ)
    simpa using this
  have h := (((hlin e δ).const_sub B).const_mul e).add
    ((((hasDerivAt_id x).mul ((hlin e δ).sub hlin2))).const_mul δ) |>.add
    (((hlin2.sub_const C).const_mul f).const_mul (δ ^ 2))
  refine h.congr_deriv ?_
  simp only [Pi.sub_apply, id]
  field_simp
  ring

/-- **Exercise 1.9 (ii)**, the first-period condition (Tirole, Answers, p. 90). The terms of
dates 0 and 1 involving `p₀ = x` have derivative `V − 2(x − δf)/(1 − δ)` (`f = p₁`,
`C = b₂`), so the condition is `p₀ − δp₁ = (1 − δ)V/2` (`p₁ = 1/2 + δp₂` in Tirole's dating
with `V = 1/(1 − δ)`). -/
theorem exercise_1_9_ii_first {δ V C f x : ℝ} (hδ : δ ≠ 1) :
    HasDerivAt (fun y => y * (V - (y - δ * f) / (1 - δ)) +
        δ * (f * ((y - δ * f) / (1 - δ) - C)))
      (V - 2 * (x - δ * f) / (1 - δ)) x := by
  have h1 : (1 - δ) ≠ 0 := sub_ne_zero.2 (Ne.symm hδ)
  have hlin2 : HasDerivAt (fun y => (y - δ * f) / (1 - δ)) (1 / (1 - δ)) x := by
    have := ((hasDerivAt_id x).sub_const (δ * f)).div_const (1 - δ)
    simpa using this
  have h := ((hasDerivAt_id x).mul (hlin2.const_sub V)).add
    (((hlin2.sub_const C).const_mul f).const_mul δ)
  refine h.congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- **Exercise 1.9 (iii)**, uniqueness (Tirole, Answers, p. 90). The constant sequence
`pₜ = V/2` solves the first-order conditions, and it is the only nonincreasing, nonnegative
solution: the recursion gives `pₜ − pₜ₊₁ = (pₜ₋₁ − pₜ)/δ`, so a positive drop at the start
grows without bound and the prices eventually become negative. -/
theorem exercise_1_9_ii_unique {δ V : ℝ} {p : ℕ → ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    (hfirst : p 0 - δ * p 1 = (1 - δ) * V / 2)
    (hrec : ∀ t, (1 + δ) * p (t + 1) = p t + δ * p (t + 2))
    (hnonneg : ∀ t, 0 ≤ p t) (hdec : p 1 ≤ p 0) : ∀ t, p t = V / 2 := by
  set d : ℕ → ℝ := fun t => p t - p (t + 1) with hd
  have hdrec : ∀ t, d t = δ * d (t + 1) := by
    intro t; simp only [hd]; linear_combination (-1 : ℝ) * hrec t
  have hdge : ∀ t, d 0 ≤ d t := by
    intro t
    induction t with
    | zero => exact le_rfl
    | succ n ih =>
      have hn := hdrec n
      have hd0 : 0 ≤ d 0 := by simp only [hd]; linarith
      have : 0 ≤ d n := le_trans hd0 ih
      have : d n ≤ d (n + 1) := by
        rcases le_or_gt (d (n + 1)) 0 with h | h
        · nlinarith
        · nlinarith
      linarith
  have hzero : d 0 = 0 := by
    by_contra hne
    have hpos : 0 < d 0 := lt_of_le_of_ne (by simp only [hd]; linarith) (Ne.symm hne)
    have hp : ∀ n, p n ≤ p 0 - n * d 0 := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        have := hdge k
        simp only [hd] at this
        push_cast
        linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (p 0 / d 0)
    have := hp n
    have : p 0 < n * d 0 := by rwa [div_lt_iff₀ hpos] at hn
    linarith [hnonneg n]
  have hall : ∀ t, d t = 0 := by
    intro t
    induction t with
    | zero => exact hzero
    | succ n ih =>
      have := hdrec n
      rw [ih] at this
      rcases mul_eq_zero.1 this.symm with h | h
      · linarith
      · exact h
  have hconst : ∀ t, p t = p 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ n ih =>
      have := hall n
      simp only [hd] at this
      linarith
  have hp0 : p 0 = V / 2 := by
    have := hconst 1
    rw [this] at hfirst
    have : (1 - δ) * (p 0 - V / 2) = 0 := by linear_combination hfirst
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  intro t
  rw [hconst t, hp0]

end TIO.Monopoly

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Appendix: a heuristic proof of the Coase conjecture

Tirole, Appendix to Chapter 1, pp. 91-92 (with §1.5.2.2, pp. 82-83, and footnotes 36 and 48).

Buyers use a stationary strategy: at price `p` the remaining buyers with valuation above
`β(p)` buy. The monopolist's continuation profit depends only on the cut-off valuation `b`
(buyers above `b` have bought) and is `W(b)` (Tirole's `V(b)`); `F` is the distribution of
valuations, and `δ = exp(−rΔ)` with `Δ` the period length.

`IsCoaseEquilibrium` makes the appendix's setting precise: the seller's value satisfies the
Bellman inequality against every price, the equilibrium path attains it, cut-offs follow the
buyers' rule, the marginal buyer `bₜ₊₁` is indifferent between `pₜ` and `pₜ₊₁` (A4), `W` is
nondecreasing, and `β(p) ≥ p`.

* `eq_A2` (the seller prefers `pₜ, pₜ₊₁` to `pₜ₊₁` at once), `eq_A2_iff_A3`, `eq_A5`, `eq_A6`,
  `eq_A7`, `eq_A7_iff_A8`, `eq_A9`: the appendix's chain of inequalities, ending in
  `δW(bₜ₊₂) ≤ (bₜ₊₁ − pₜ₊₁)(Fₜ − Fₜ₊₂)`.
* `eq_A1`: among any `N` consecutive pairs of periods one sells at most `2/N` (the precise
  form of (A1)).
* `claim_1_app_a`: `W(b_{N+1}) ≤ 2B/(δN)` for valuations bounded by `B`, and
  `claim_1_app_b`: the profit from any real time `ε > 0` on tends to 0 as `Δ → 0`, uniformly
  over all such equilibria (the appendix's conclusion, in its printed setting `c = 0`,
  `F(b) > 0` for `b > 0`).
* `coase_conjecture` (= `claim_1_app_c`): in the gap case (lowest valuation `L > 0 = c`, a
  density bounded below on `[L, B]`), every price charged lies within `η` of `L` once `Δ` is
  small: prices converge to the lowest valuation, and `claim_1_app_d`: while buyers remain,
  no price is below `L`.
* Instances: `coaseEq_linear` (no gap: Exercise 1.8's linear equilibrium, uniform valuations on
  `[0, 1]`, total profit `μ/2 → 0`, `claim_1_app_e`) and `coaseEq_gap` (gap: uniform on
  `[1, 2]`, price `1` at once).

Departures (docs/corrections.md, correction 5): the printed appendix assumes no gap; its
argument proves that profits from real time `ε` on vanish, but its "routine" last step (total
profit and prices tend to 0) is not derived for general no-gap equilibria (OPEN: this is the
Gul-Sonnenschein-Wilson theorem, cited in footnote 48; `TIOMonopoly.Closer` shows the appendix's
assumptions do not suffice); it is proved here for the linear equilibrium, and the full
conjecture is proved in the gap case.
-/

namespace TIO.Monopoly

open Filter Topology

/-- The stationary durable-good equilibrium of the appendix (Tirole, pp. 91-92). -/
structure IsCoaseEquilibrium (F β W : ℝ → ℝ) (δ B : ℝ) (p b : ℕ → ℝ) : Prop where
  F_mono : Monotone F
  F_nonneg : ∀ x, 0 ≤ F x
  F_le_one : ∀ x, F x ≤ 1
  /-- The seller cannot do better, from any cut-off `x`, than `W(x)`. -/
  bellman : ∀ x q, β q ≤ x → q * (F x - F (β q)) + δ * W (β q) ≤ W x
  /-- The equilibrium path attains `W`. -/
  path : ∀ t, W (b t) = p t * (F (b t) - F (b (t + 1))) + δ * W (b (t + 1))
  next : ∀ t, b (t + 1) = β (p t)
  /-- (A4): the buyer `bₜ₊₁` is indifferent between `pₜ` and `pₜ₊₁`. -/
  indiff : ∀ t, b (t + 1) - p t = δ * (b (t + 1) - p (t + 1))
  b_anti : Antitone b
  W_mono : Monotone W
  p_nonneg : ∀ t, 0 ≤ p t
  b_le : ∀ t, b t ≤ B
  β_ge : ∀ q, 0 ≤ q → q ≤ β q

variable {F β W : ℝ → ℝ} {δ B : ℝ} {p b : ℕ → ℝ}

/-- **Equation (A2)** (Tirole, p. 91). The monopolist prefers charging `pₜ` and then `pₜ₊₁` to
charging `pₜ₊₁` at date `t` directly. -/
theorem eq_A2 (E : IsCoaseEquilibrium F β W δ B p b) (t : ℕ) :
    p t * (F (b t) - F (b (t + 1))) + δ * p (t + 1) * (F (b (t + 1)) - F (b (t + 2))) +
        δ ^ 2 * W (b (t + 2)) ≥
      p (t + 1) * (F (b t) - F (b (t + 2))) + δ * W (b (t + 2)) := by
  have hb := E.bellman (b t) (p (t + 1)) (by rw [← E.next (t + 1)]; exact E.b_anti (by omega))
  rw [← E.next (t + 1)] at hb
  have h1 := E.path t
  have h2 := E.path (t + 1)
  have : W (b t) = p t * (F (b t) - F (b (t + 1))) +
      δ * p (t + 1) * (F (b (t + 1)) - F (b (t + 2))) + δ ^ 2 * W (b (t + 2)) := by
    rw [h1, h2]; ring
  linarith

/-- **Equation (A3)** (Tirole, p. 91): (A2) is equivalent to
`(pₜ − pₜ₊₁)Fₜ − (pₜ − δpₜ₊₁)Fₜ₊₁ + (1 − δ)pₜ₊₁Fₜ₊₂ ≥ δ(1 − δ)V(bₜ₊₂)`. -/
theorem eq_A2_iff_A3 (δ pt pt1 Ft Ft1 Ft2 V : ℝ) :
    pt * (Ft - Ft1) + δ * pt1 * (Ft1 - Ft2) + δ ^ 2 * V ≥ pt1 * (Ft - Ft2) + δ * V ↔
      (pt - pt1) * Ft - (pt - δ * pt1) * Ft1 + (1 - δ) * pt1 * Ft2 ≥ δ * (1 - δ) * V := by
  constructor <;> intro h <;> nlinarith

/-- **Equation (A5)** (Tirole, p. 91): (A4) implies `pₜ − δpₜ₊₁ = (1 − δ)bₜ₊₁`. -/
theorem eq_A5 {δ bt1 pt pt1 : ℝ} (h : bt1 - pt = δ * (bt1 - pt1)) :
    pt - δ * pt1 = (1 - δ) * bt1 := by linarith

/-- **Equation (A6)** (Tirole, p. 91): (A4) implies `pₜ − pₜ₊₁ = (1 − δ)(bₜ₊₁ − pₜ₊₁)`. -/
theorem eq_A6 {δ bt1 pt pt1 : ℝ} (h : bt1 - pt = δ * (bt1 - pt1)) :
    pt - pt1 = (1 - δ) * (bt1 - pt1) := by linarith

/-- **Equation (A7)** (Tirole, p. 91). Substituting (A5) and (A6) into (A3) and dividing by
`1 − δ > 0`: `(bₜ₊₁ − pₜ₊₁)Fₜ − bₜ₊₁Fₜ₊₁ + pₜ₊₁Fₜ₊₂ ≥ δV(bₜ₊₂)`. -/
theorem eq_A7 {δ bt1 pt pt1 Ft Ft1 Ft2 V : ℝ} (hδ : δ < 1) (h4 : bt1 - pt = δ * (bt1 - pt1))
    (h3 : (pt - pt1) * Ft - (pt - δ * pt1) * Ft1 + (1 - δ) * pt1 * Ft2 ≥ δ * (1 - δ) * V) :
    (bt1 - pt1) * Ft - bt1 * Ft1 + pt1 * Ft2 ≥ δ * V := by
  rw [eq_A6 h4, eq_A5 h4] at h3
  have : (1 - δ) * ((bt1 - pt1) * Ft - bt1 * Ft1 + pt1 * Ft2 - δ * V) ≥ 0 := by nlinarith
  have h1 : 0 < 1 - δ := by linarith
  have := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (1 - δ) *
    ((bt1 - pt1) * Ft - bt1 * Ft1 + pt1 * Ft2 - δ * V)) h1
  linarith

/-- **Equation (A8)** (Tirole, p. 91): (A7) is
`bₜ₊₁(Fₜ − Fₜ₊₁) − pₜ₊₁(Fₜ − Fₜ₊₂) ≥ δV(bₜ₊₂)`. -/
theorem eq_A7_iff_A8 (δ bt1 pt1 Ft Ft1 Ft2 V : ℝ) :
    (bt1 - pt1) * Ft - bt1 * Ft1 + pt1 * Ft2 ≥ δ * V ↔
      bt1 * (Ft - Ft1) - pt1 * (Ft - Ft2) ≥ δ * V := by
  constructor <;> intro h <;> linarith

/-- **Equation (A9)** (Tirole, p. 92). In equilibrium (with `δ < 1`),
`δW(bₜ₊₂) ≤ (bₜ₊₁ − pₜ₊₁)(Fₜ − Fₜ₊₂)`. -/
theorem eq_A9 (E : IsCoaseEquilibrium F β W δ B p b) (hδ : δ < 1) (t : ℕ) :
    δ * W (b (t + 2)) ≤ (b (t + 1) - p (t + 1)) * (F (b t) - F (b (t + 2))) := by
  have h3 := (eq_A2_iff_A3 δ (p t) (p (t + 1)) (F (b t)) (F (b (t + 1))) (F (b (t + 2)))
    (W (b (t + 2)))).1 (eq_A2 E t)
  have h7 := eq_A7 hδ (E.indiff t) h3
  have h8 := (eq_A7_iff_A8 _ _ _ _ _ _ _).1 h7
  have hb0 : 0 ≤ b (t + 1) := by
    rw [E.next t]; exact le_trans (E.p_nonneg t) (E.β_ge _ (E.p_nonneg t))
  have hF : F (b (t + 2)) ≤ F (b (t + 1)) := E.F_mono (E.b_anti (by omega))
  nlinarith

/-- Telescoping: `∑_{t<N} (fₜ − fₜ₊₂) = f₀ + f₁ − f_N − f_{N+1}`. -/
theorem sum_sub_two (f : ℕ → ℝ) (N : ℕ) :
    ∑ t ∈ Finset.range N, (f t - f (t + 2)) = f 0 + f 1 - f N - f (N + 1) := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- **Equation (A1)** (Tirole, p. 91), made precise. If the fraction of buyers who have not
bought, `fₜ = F(bₜ)`, lies in `[0, 1]`, then among the first `N` pairs of consecutive
periods there is one in which at most `2/N` is sold: `fₜ − fₜ₊₂ ≤ 2/N` for some `t < N`. -/
theorem eq_A1 {f : ℕ → ℝ} (h0 : ∀ t, 0 ≤ f t) (h1 : ∀ t, f t ≤ 1) {N : ℕ}
    (hN : 1 ≤ N) : ∃ t < N, f t - f (t + 2) ≤ 2 / N := by
  by_contra hcon
  push Not at hcon
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hlt : ∑ t ∈ Finset.range N, (2 / (N : ℝ)) < ∑ t ∈ Finset.range N, (f t - f (t + 2)) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 (by omega))
      (fun t ht => hcon t (Finset.mem_range.1 ht))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_sub_two] at hlt
  have : (N : ℝ) * (2 / N) = 2 := by field_simp
  rw [this] at hlt
  linarith [h0 N, h0 (N + 1), h1 0, h1 1]

/-- **Claim** (Tirole, Appendix, p. 92), the bound behind "by choosing `η` sufficiently small we
can make the seller's present discounted value of profits from real time `ε` on arbitrarily
small". With valuations bounded by `B` and `0 < δ < 1`, for every `N ≥ 1`,
`W(b_{N+1}) ≤ 2B/(δN)`. -/
theorem claim_1_app_a (E : IsCoaseEquilibrium F β W δ B p b) (h0 : 0 < δ) (h1 : δ < 1)
    {N : ℕ} (hN : 1 ≤ N) : W (b (N + 1)) ≤ 2 * B / (δ * N) := by
  have hfa : Antitone (fun t => F (b t)) := fun s t hst => E.F_mono (E.b_anti hst)
  obtain ⟨t, htN, hgap⟩ := eq_A1 (fun t => E.F_nonneg (b t)) (fun t => E.F_le_one _) hN
  have h9 := eq_A9 E h1 t
  have hp : p (t + 1) ≤ b (t + 2) := by rw [E.next (t + 1)]; exact E.β_ge _ (E.p_nonneg _)
  have hbb : b (t + 2) ≤ b (t + 1) := E.b_anti (by omega)
  have hmarg0 : 0 ≤ b (t + 1) - p (t + 1) := by linarith
  have hmargB : b (t + 1) - p (t + 1) ≤ B := by linarith [E.b_le (t + 1), E.p_nonneg (t + 1)]
  have hgap0 : 0 ≤ F (b t) - F (b (t + 2)) := by linarith [hfa (show t ≤ t + 2 by omega)]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hB : 0 ≤ B := le_trans hmarg0 hmargB
  have hprod : (b (t + 1) - p (t + 1)) * (F (b t) - F (b (t + 2))) ≤ B * (2 / N) :=
    mul_le_mul hmargB hgap (by linarith) hB
  have hW : W (b (N + 1)) ≤ W (b (t + 2)) := E.W_mono (E.b_anti (by omega))
  rw [le_div_iff₀ (mul_pos h0 hNpos)]
  have : δ * W (b (N + 1)) ≤ 2 * B / N := by
    have := mul_le_mul_of_nonneg_left hW h0.le
    have e : B * (2 / N) = 2 * B / N := by ring
    linarith
  rw [le_div_iff₀ hNpos] at this
  linarith

/-- `exp(−rΔ)` lies in `[1/2, 1)` for `0 < rΔ ≤ 1/2`, and `exp(−rΔ)ᴺ ≥ 1 − rNΔ`. -/
theorem discount_bounds {r Δ : ℝ} (hr : 0 < r) (hΔ : 0 < Δ) (hsmall : r * Δ ≤ 1 / 2) (N : ℕ) :
    1 / 2 ≤ Real.exp (-(r * Δ)) ∧ Real.exp (-(r * Δ)) < 1 ∧
      1 - r * N * Δ ≤ Real.exp (-(r * Δ)) ^ N := by
  refine ⟨?_, ?_, ?_⟩
  · have := Real.add_one_le_exp (-(r * Δ)); linarith
  · rw [Real.exp_lt_one_iff]; nlinarith
  · rw [← Real.exp_nat_mul]
    have := Real.add_one_le_exp (N * -(r * Δ)); linarith

/-- **Claim** (Tirole, Appendix, p. 92): the present discounted value of profits from any real
time `ε > 0` on can be made arbitrarily small by choosing `Δ` small, uniformly over all
stationary equilibria with valuations in `[0, B]` and `δ = exp(−rΔ)`. -/
theorem claim_1_app_b {r B ε η : ℝ} (hr : 0 < r) (hB : 0 ≤ B) (hε : 0 < ε) (hη : 0 < η) :
    ∃ Δ₀ > 0, ∀ Δ, 0 < Δ → Δ < Δ₀ → ∀ (F β W : ℝ → ℝ) (p b : ℕ → ℝ),
      IsCoaseEquilibrium F β W (Real.exp (-(r * Δ))) B p b →
      ∀ n : ℕ, ε ≤ n * Δ → W (b n) ≤ η := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * B / η)
  have hN1 : 1 ≤ N + 1 := by omega
  refine ⟨min (ε / (N + 2)) (1 / (2 * r)), lt_min (by positivity) (by positivity),
    fun Δ hΔ hΔ0 F β W p b E n hn => ?_⟩
  have hΔ1 : Δ < ε / (N + 2) := lt_of_lt_of_le hΔ0 (min_le_left _ _)
  have hΔ2 : Δ < 1 / (2 * r) := lt_of_lt_of_le hΔ0 (min_le_right _ _)
  have hrΔ : r * Δ ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hΔ2; linarith
  obtain ⟨hδ1, hδ2, _⟩ := discount_bounds hr hΔ hrΔ 0
  have hn' : N + 2 ≤ n := by
    by_contra h
    push Not at h
    have : (n : ℝ) ≤ N + 1 := by exact_mod_cast Nat.lt_succ_iff.1 h
    rw [lt_div_iff₀ (by positivity)] at hΔ1
    nlinarith
  have ha := claim_1_app_a E (by linarith) hδ2 hN1
  have hmono : W (b n) ≤ W (b (N + 1 + 1)) := E.W_mono (E.b_anti (by omega))
  have hW2 : W (b (N + 1 + 1)) ≤ W (b (N + 1)) := E.W_mono (E.b_anti (by omega))
  have hNpos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  have hbound : 2 * B / (Real.exp (-(r * Δ)) * ((N + 1 : ℕ) : ℝ)) ≤ 4 * B / ((N + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hNpos]
    have : (0 : ℝ) ≤ B * (N + 1 : ℕ) := by positivity
    nlinarith
  have h4 : 4 * B / ((N + 1 : ℕ) : ℝ) ≤ η := by
    rw [div_le_iff₀ hNpos]
    rw [div_lt_iff₀ hη] at hN
    push_cast
    nlinarith
  linarith

/-! ### The gap case -/

/-- The gap case (Tirole, footnote 36, p. 83, and §1.5.2.2): valuations at least `L > 0` (the
cost is `0`), with a density at least `φ > 0` on `[L, B]`; at the price `L` all remaining buyers
buy; no buyers left means no profit; `β` is nondecreasing and `W ≥ 0`. -/
structure IsGapCase (F β W : ℝ → ℝ) (L φ B : ℝ) : Prop where
  L_pos : 0 < L
  φ_pos : 0 < φ
  F_low : ∀ x, x ≤ L → F x = 0
  density : ∀ x, L ≤ x → x ≤ B → φ * (x - L) ≤ F x
  accept_low : β L ≤ L
  W_nonneg : ∀ x, 0 ≤ W x
  W_zero : ∀ x, F x = 0 → W x = 0
  β_mono : Monotone β

/-- In the gap case the seller can always sell to every remaining buyer at `L`:
`W(x) ≥ L F(x)`. -/
theorem gap_W_ge (E : IsCoaseEquilibrium F β W δ B p b) {L φ : ℝ} (G : IsGapCase F β W L φ B)
    (x : ℝ) : L * F x ≤ W x := by
  by_cases hx : β L ≤ x
  · have h := E.bellman x L hx
    have hF : F (β L) = 0 := G.F_low _ G.accept_low
    rw [hF, G.W_zero _ hF] at h
    linarith
  · push Not at hx
    rw [G.F_low x (by linarith [G.accept_low])]
    simp [G.W_nonneg x]

/-- Prices fall over time: (A6) and `pₜ₊₁ ≤ bₜ₊₂ ≤ bₜ₊₁` give `pₜ₊₁ ≤ pₜ`. -/
theorem coase_price_anti (E : IsCoaseEquilibrium F β W δ B p b) (hδ : δ < 1) :
    Antitone p := by
  apply antitone_nat_of_succ_le
  intro t
  have h6 := eq_A6 (E.indiff t)
  have hp : p (t + 1) ≤ b (t + 2) := by rw [E.next (t + 1)]; exact E.β_ge _ (E.p_nonneg _)
  have hbb : b (t + 2) ≤ b (t + 1) := E.b_anti (by omega)
  have : 0 ≤ (1 - δ) * (b (t + 1) - p (t + 1)) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- Iterating (A5): `p₀ ≤ (1 − δᵐ)B + pₘ` (with `0 ≤ δ < 1`). -/
theorem coase_price_iter (E : IsCoaseEquilibrium F β W δ B p b) (h0 : 0 ≤ δ) (h1 : δ < 1)
    (m : ℕ) : p 0 ≤ (1 - δ ^ m) * B + δ ^ m * p m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h5 := eq_A5 (E.indiff k)
    have hb := E.b_le (k + 1)
    have : δ ^ k * p k ≤ δ ^ k * ((1 - δ) * B + δ * p (k + 1)) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg h0 k)
      have : p k = (1 - δ) * b (k + 1) + δ * p (k + 1) := by linarith
      rw [this]
      nlinarith
    rw [pow_succ]
    nlinarith

/-- The gap-case bound: for `0 < δ < 1` and `N ≥ 1`, every price satisfies
`pₜ ≤ (1 − δᴺ)B + L + 2B/(δNLφ)`. -/
theorem gap_price_bound (E : IsCoaseEquilibrium F β W δ B p b) {L φ : ℝ}
    (G : IsGapCase F β W L φ B) (h0 : 0 < δ) (h1 : δ < 1) {N : ℕ} (hN : 1 ≤ N) (s : ℕ) :
    p s ≤ (1 - δ ^ N) * B + L + 2 * B / (δ * N * L * φ) := by
  have hfa : Antitone (fun t => F (b t)) := fun s t hst => E.F_mono (E.b_anti hst)
  obtain ⟨t, htN, hgap⟩ := eq_A1 (fun t => E.F_nonneg (b t)) (fun t => E.F_le_one _) hN
  have h9 := eq_A9 E h1 t
  have hp : p (t + 1) ≤ b (t + 2) := by rw [E.next (t + 1)]; exact E.β_ge _ (E.p_nonneg _)
  have hbb : b (t + 2) ≤ b (t + 1) := E.b_anti (by omega)
  have hmargB : b (t + 1) - p (t + 1) ≤ B := by linarith [E.b_le (t + 1), E.p_nonneg (t + 1)]
  have hmarg0 : 0 ≤ b (t + 1) - p (t + 1) := by linarith
  have hgap0 : 0 ≤ F (b t) - F (b (t + 2)) := by linarith [hfa (show t ≤ t + 2 by omega)]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hB : 0 ≤ B := le_trans hmarg0 hmargB
  have hL := G.L_pos
  have hφ := G.φ_pos
  -- δ L F(b_{t+2}) ≤ δ W(b_{t+2}) ≤ 2B/N
  have hW : δ * W (b (t + 2)) ≤ B * (2 / N) :=
    le_trans h9 (mul_le_mul hmargB hgap hgap0 hB)
  have hLF : L * F (b (t + 2)) ≤ W (b (t + 2)) := gap_W_ge E G _
  have hF : F (b (t + 2)) ≤ 2 * B / (δ * N * L) := by
    rw [le_div_iff₀ (by positivity)]
    have e : B * (2 / N) * N = 2 * B := by field_simp
    have := mul_le_mul_of_nonneg_left hLF h0.le
    have := mul_le_mul_of_nonneg_right (le_trans this hW) hNpos.le
    nlinarith
  -- the cut-off b_{t+2} is close to L
  have hb2 : b (t + 2) ≤ L + 2 * B / (δ * N * L * φ) := by
    by_cases hbL : L ≤ b (t + 2)
    · have hd := G.density _ hbL (E.b_le _)
      have : b (t + 2) - L ≤ F (b (t + 2)) / φ := by rw [le_div_iff₀ hφ]; linarith
      have e : 2 * B / (δ * N * L) / φ = 2 * B / (δ * N * L * φ) := by
        rw [div_div]
      have := div_le_div_of_nonneg_right hF hφ.le
      linarith
    · push Not at hbL
      have : 0 ≤ 2 * B / (δ * N * L * φ) := by positivity
      linarith
  -- price iteration
  have hiter := coase_price_iter E h0.le h1 (t + 1)
  have hpow : δ ^ N ≤ δ ^ (t + 1) := pow_le_pow_of_le_one h0.le h1.le (by omega)
  have hδp : δ ^ (t + 1) * p (t + 1) ≤ p (t + 1) := by
    have : δ ^ (t + 1) ≤ 1 := pow_le_one₀ h0.le h1.le
    nlinarith [E.p_nonneg (t + 1)]
  have hps : p s ≤ p 0 := coase_price_anti E h1 (Nat.zero_le s)
  have : (1 - δ ^ (t + 1)) * B ≤ (1 - δ ^ N) * B := mul_le_mul_of_nonneg_right (by linarith) hB
  linarith

/-- **Claim** (Tirole, Appendix, p. 92: "the profit can go to zero only if prices tend to … the
marginal cost"; gap case). While buyers remain (`F(bₜ) > 0`), no price is below the lowest
valuation `L`: charging `L` would sell to all of them. -/
theorem claim_1_app_d (E : IsCoaseEquilibrium F β W δ B p b) {L φ : ℝ}
    (G : IsGapCase F β W L φ B) (t : ℕ) (hpos : 0 < F (b t)) : L ≤ p t := by
  by_contra hlt
  push Not at hlt
  have hb1 : b (t + 1) ≤ L := by
    rw [E.next t]; exact le_trans (G.β_mono hlt.le) G.accept_low
  have hF1 : F (b (t + 1)) = 0 := G.F_low _ hb1
  have hW1 : W (b (t + 1)) = 0 := G.W_zero _ hF1
  have hbt : L < b t := by
    by_contra h; push Not at h; rw [G.F_low _ h] at hpos; exact lt_irrefl 0 hpos
  have hbell := E.bellman (b t) L (le_trans G.accept_low hbt.le)
  have hFL : F (β L) = 0 := G.F_low _ G.accept_low
  rw [hFL, G.W_zero _ hFL, E.path t, hF1, hW1] at hbell
  have : L * F (b t) ≤ p t * F (b t) := by linarith
  have := le_of_mul_le_mul_right this hpos
  linarith

/-- **The Coase conjecture** (Tirole, §1.5.2.2, pp. 82-83, and Appendix, pp. 91-92), gap case
(`claim_1_app_c`). Let valuations lie in `[L, B]`, `0 < L`, with density at least `φ > 0`, and
cost `0`. For every `η > 0` there is `Δ₀ > 0` such that in every stationary equilibrium with
period length `Δ < Δ₀` (`δ = exp(−rΔ)`) every price is at most `L + η`; with
`claim_1_app_d`, all prices charged while buyers remain lie in `[L, L + η]`: as price
adjustments become frequent, the monopolist charges close to the lowest valuation. -/
theorem coase_conjecture {r L φ B η : ℝ} (hr : 0 < r) (hL : 0 < L) (hφ : 0 < φ) (hB : 0 ≤ B)
    (hη : 0 < η) :
    ∃ Δ₀ > 0, ∀ Δ, 0 < Δ → Δ < Δ₀ → ∀ (F β W : ℝ → ℝ) (p b : ℕ → ℝ),
      IsCoaseEquilibrium F β W (Real.exp (-(r * Δ))) B p b → IsGapCase F β W L φ B →
      ∀ t, p t ≤ L + η := by
  obtain ⟨N, hN⟩ := exists_nat_gt (8 * B / (η * L * φ))
  have hN1 : 1 ≤ N + 1 := by omega
  set N' : ℕ := N + 1 with hN'
  have hN'pos : (0 : ℝ) < N' := by positivity
  refine ⟨min (1 / (2 * r)) (η / (2 * r * N' * (B + 1))), lt_min (by positivity) (by positivity),
    fun Δ hΔ hΔ0 F β W p b E G t => ?_⟩
  have hΔ1 : Δ < 1 / (2 * r) := lt_of_lt_of_le hΔ0 (min_le_left _ _)
  have hΔ2 : Δ < η / (2 * r * N' * (B + 1)) := lt_of_lt_of_le hΔ0 (min_le_right _ _)
  have hrΔ : r * Δ ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hΔ1; linarith
  obtain ⟨hδ1, hδ2, hδN⟩ := discount_bounds hr hΔ hrΔ N'
  have hbd := gap_price_bound E G (by linarith) hδ2 hN1 t
  set δ := Real.exp (-(r * Δ))
  -- (1 − δᴺ)B ≤ rNΔB < η/2
  have h1 : (1 - δ ^ N') * B ≤ η / 2 := by
    have : 1 - δ ^ N' ≤ r * N' * Δ := by linarith
    have h2 : (1 - δ ^ N') * B ≤ r * N' * Δ * B := mul_le_mul_of_nonneg_right this hB
    rw [lt_div_iff₀ (by positivity)] at hΔ2
    have : r * N' * Δ * B ≤ r * N' * Δ * (B + 1) := by
      have : 0 ≤ r * N' * Δ := by positivity
      nlinarith
    nlinarith
  -- 2B/(δNLφ) ≤ 4B/(NLφ) ≤ η/2
  have h2 : 2 * B / (δ * N' * L * φ) ≤ η / 2 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hN
    have hN'' : (N : ℝ) + 1 = N' := by rw [hN']; push_cast; ring
    have : 8 * B ≤ η * L * φ * N' := by nlinarith
    have : 0 ≤ L * φ * N' := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hδ1 this]
  linarith

/-- **Claim** (Tirole, Appendix, p. 92), the same as `coase_conjecture`. -/
theorem claim_1_app_c {r L φ B η : ℝ} (hr : 0 < r) (hL : 0 < L) (hφ : 0 < φ) (hB : 0 ≤ B)
    (hη : 0 < η) :
    ∃ Δ₀ > 0, ∀ Δ, 0 < Δ → Δ < Δ₀ → ∀ (F β W : ℝ → ℝ) (p b : ℕ → ℝ),
      IsCoaseEquilibrium F β W (Real.exp (-(r * Δ))) B p b → IsGapCase F β W L φ B →
      ∀ t, p t ≤ L + η :=
  coase_conjecture hr hL hφ hB hη

/-! ### Instances -/

/-- The uniform distribution function on `[0, 1]`: `x ↦ max 0 (min x 1)`. -/
noncomputable def clamp01 (x : ℝ) : ℝ := max 0 (min x 1)

theorem clamp01_mono : Monotone clamp01 :=
  fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

theorem clamp01_nonneg (x : ℝ) : 0 ≤ clamp01 x := le_max_left _ _

theorem clamp01_le_one (x : ℝ) : clamp01 x ≤ 1 := max_le zero_le_one (min_le_right _ _)

theorem clamp01_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clamp01 x = x := by
  unfold clamp01; rw [min_eq_left h1, max_eq_right h0]

theorem clamp01_of_le_zero {x : ℝ} (h : x ≤ 0) : clamp01 x = 0 := by
  unfold clamp01; rw [max_eq_left (le_trans (min_le_left _ _) h)]

theorem clamp01_of_one_le {x : ℝ} (h : 1 ≤ x) : clamp01 x = 1 := by
  unfold clamp01; rw [min_eq_right h, max_eq_right zero_le_one]

/-- **Instance, no gap** (Tirole, Exercise 1.8 with the appendix's normalisation). For
`0 < δ < 1`, valuations uniform on `[0, 1]`, buyers' rule `β(p) = λp` and prices `μbₜ` with
`λ = 1/√(1 − δ)`, `μ = (√(1 − δ) − (1 − δ))/δ`, value `W(b) = (μ/2)b²`, cut-offs
`bₜ = (λμ)ᵗ`, form a stationary equilibrium in the sense of `IsCoaseEquilibrium`. -/
theorem coaseEq_linear {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    let lam := 1 / Real.sqrt (1 - δ)
    let μ := (Real.sqrt (1 - δ) - (1 - δ)) / δ
    IsCoaseEquilibrium clamp01 (fun q => lam * q) (fun x => μ / 2 * clamp01 x ^ 2) δ 1
      (fun t => μ * (lam * μ) ^ t) (fun t => (lam * μ) ^ t) := by
  intro lam μ
  obtain ⟨⟨heq, hind, hlam, hμ0, hμ1, ha, ha1⟩, _⟩ := exercise_1_8_iv h0 h1
  have heq' : 1 - 2 * lam * μ + δ * lam ^ 2 * μ ^ 2 = 0 := heq
  have hind' : lam - 1 = δ * lam * (1 - μ) := hind
  have hlam1 : 1 < lam := hlam
  have hμ0' : 0 < μ := hμ0
  set a := lam * μ with hadef
  have ha0 : 0 < a := mul_pos (by linarith) hμ0'
  have ha1' : a < 1 := by
    have : a = (1 - Real.sqrt (1 - δ)) / δ := ha
    rw [this]; exact ha1
  have hstep := fun v => (exercise_1_8_ii_suff (v := v) hμ0' h1 heq').1
  have hval := fun v => (exercise_1_8_ii_suff (v := v) hμ0' h1 heq').2.1
  refine ⟨clamp01_mono, clamp01_nonneg, clamp01_le_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the Bellman inequality
    intro x q hq
    have hκ : 0 ≤ μ / 2 := by positivity
    rcases lt_or_ge q 0 with hneg | hnn
    · rw [clamp01_of_le_zero (show lam * q ≤ 0 by nlinarith)]
      have := clamp01_nonneg x
      nlinarith [sq_nonneg (clamp01 x)]
    · rcases le_or_gt 1 (lam * q) with hbig | hsmall
      · rw [clamp01_of_one_le hbig, clamp01_of_one_le (le_trans hbig hq)]
        nlinarith
      · rw [clamp01_of_mem (by nlinarith) hsmall.le]
        rcases le_or_gt 1 x with hx1 | hx1
        · rw [clamp01_of_one_le hx1]
          have := hstep 1 q
          rw [hval 1] at this
          unfold coaseStep at this
          nlinarith
        · rw [clamp01_of_mem (by nlinarith) hx1.le]
          have := hstep x q
          rw [hval x] at this
          unfold coaseStep at this
          nlinarith
  · -- the path attains W
    intro t
    have hat : 0 < a ^ t := pow_pos ha0 t
    have hat1 : a ^ t ≤ 1 := pow_le_one₀ ha0.le ha1'.le
    have hat2 : a ^ (t + 1) ≤ 1 := pow_le_one₀ ha0.le ha1'.le
    rw [clamp01_of_mem hat.le hat1, clamp01_of_mem (pow_pos ha0 _).le hat2, pow_succ]
    have : 1 - 2 * a + δ * a ^ 2 = 0 := by rw [hadef]; linear_combination heq'
    linear_combination (-(μ * (a ^ t) ^ 2 / 2)) * this
  · intro t; rw [pow_succ, hadef]; ring
  · intro t
    rw [pow_succ, hadef]
    linear_combination (μ * (lam * μ) ^ t) * hind'
  · intro s t hst
    exact pow_le_pow_of_le_one ha0.le ha1'.le hst
  · intro x y hxy
    have hκ : 0 ≤ μ / 2 := by positivity
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (clamp01_nonneg x) (clamp01_mono hxy) 2) hκ
  · intro t; positivity
  · intro t; exact pow_le_one₀ ha0.le ha1'.le
  · intro q hq; nlinarith

/-- **Claim** (Tirole, §1.5.2.2, p. 83: "a monopolist who can change his price very quickly
loses his monopoly power completely"), no-gap instance. In the linear equilibrium of
`coaseEq_linear` the total profit is `W(b₀) = μ/2` and the first price is `μ`, and both tend
to 0 as `δ → 1`. -/
theorem claim_1_app_e :
    (∀ δ : ℝ, 0 < δ → δ < 1 →
      (Real.sqrt (1 - δ) - (1 - δ)) / δ / 2 * clamp01 ((1 / Real.sqrt (1 - δ) *
        ((Real.sqrt (1 - δ) - (1 - δ)) / δ)) ^ 0) ^ 2 = (Real.sqrt (1 - δ) - (1 - δ)) / δ / 2) ∧
      Tendsto (fun δ : ℝ => (Real.sqrt (1 - δ) - (1 - δ)) / δ / 2) (𝓝[<] 1) (𝓝 0) := by
  refine ⟨fun δ _ _ => by rw [pow_zero, clamp01_of_one_le le_rfl]; ring, ?_⟩
  have := (exercise_1_8_iv_limit.1).div_const 2
  simpa using this

/-- The buyers' rule of the gap instance: buy at `q ≤ 1`; above `1`, the indifferent valuation
given the future price `1`, `(q − δ)/(1 − δ)`. -/
noncomputable def gapBeta (δ q : ℝ) : ℝ := if q ≤ 1 then q else (q - δ) / (1 - δ)

/-- **Instance, gap** (Tirole, footnote 36: the gap case). Valuations uniform on `[1, 2]`
(`F(x) = clamp01 (x − 1)`), cost `0`: charging `1` at once (`pₜ = 1`, `b₀ = 2`, `bₜ = 1`
afterwards), with `W = F` and the buyers' rule `gapBeta`, is a stationary equilibrium, for every
`0 < δ < 1`; and the gap hypotheses hold with `L = 1`, `φ = 1`, `B = 2`. -/
theorem coaseEq_gap {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    IsCoaseEquilibrium (fun x => clamp01 (x - 1)) (gapBeta δ) (fun x => clamp01 (x - 1)) δ 2
      (fun _ => 1) (fun t => if t = 0 then 2 else 1) ∧
    IsGapCase (fun x => clamp01 (x - 1)) (gapBeta δ) (fun x => clamp01 (x - 1)) 1 1 2 := by
  have hd : 0 < 1 - δ := by linarith
  have hβmono : Monotone (gapBeta δ) := by
    intro x y hxy
    unfold gapBeta
    split_ifs with hx hy hy
    · exact hxy
    · rw [le_div_iff₀ hd]; nlinarith
    · linarith
    · exact div_le_div_of_nonneg_right (by linarith) hd.le
  refine ⟨⟨fun x y h => clamp01_mono (by linarith), fun x => clamp01_nonneg _,
    fun x => clamp01_le_one _, ?_, ?_, ?_, ?_, ?_, fun x y h => clamp01_mono (by linarith),
    fun _ => zero_le_one, ?_, ?_⟩, ⟨one_pos, one_pos, ?_, ?_, ?_, fun x => clamp01_nonneg _,
    fun x h => h, hβmono⟩⟩
  · -- Bellman
    intro x q hq
    unfold gapBeta at hq ⊢
    split_ifs at hq ⊢ with hq1
    · rw [clamp01_of_le_zero (show q - 1 ≤ 0 by linarith)]
      have := clamp01_nonneg (x - 1)
      nlinarith
    · push Not at hq1
      set y := (q - δ) / (1 - δ) with hy
      have hqy : q = (1 - δ) * y + δ := by rw [hy]; field_simp; ring
      have hy1 : 1 < y := by rw [hy, lt_div_iff₀ hd]; linarith
      rcases le_or_gt y 2 with hy2 | hy2
      · rw [clamp01_of_mem (x := y - 1) (by linarith) (by linarith)]
        have hX1 := clamp01_le_one (x - 1)
        have hXY : y - 1 ≤ clamp01 (x - 1) := by
          rw [← clamp01_of_mem (show 0 ≤ y - 1 by linarith) (by linarith)]
          exact clamp01_mono (by linarith)
        rw [hqy]
        nlinarith [mul_nonneg (mul_nonneg hd.le (show 0 ≤ y - 1 by linarith))
          (show 0 ≤ 1 - clamp01 (x - 1) + (y - 1) by linarith)]
      · rw [clamp01_of_one_le (by linarith), clamp01_of_one_le (by linarith)]
        nlinarith
  · -- path
    intro t
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht
      simp only [↓reduceIte, show (0 : ℕ) + 1 ≠ 0 by omega]
      rw [clamp01_of_one_le (by norm_num), show (1 : ℝ) - 1 = 0 by norm_num,
        clamp01_of_le_zero le_rfl]
      ring
    · simp only [show t ≠ 0 by omega, show t + 1 ≠ 0 by omega, ↓reduceIte, sub_self,
        clamp01_of_le_zero le_rfl]
      ring
  · intro t
    simp only [show t + 1 ≠ 0 by omega, ↓reduceIte]
    unfold gapBeta
    simp
  · intro t
    simp only [show t + 1 ≠ 0 by omega, ↓reduceIte]
    ring
  · intro s t hst
    dsimp only
    split_ifs <;> first | (exfalso; omega) | norm_num
  · intro t
    split_ifs <;> norm_num
  · intro q hq
    unfold gapBeta
    split_ifs with h
    · exact le_rfl
    · push Not at h
      rw [le_div_iff₀ hd]
      nlinarith
  · intro x hx
    exact clamp01_of_le_zero (by linarith)
  · intro x hx hx2
    rw [clamp01_of_mem (by linarith) (by linarith)]
    linarith
  · unfold gapBeta; simp

/-- In the gap instance, every price is `1`, the lowest valuation, for every `δ` (so the
conclusion of `coase_conjecture` holds there for all `Δ`). -/
theorem coaseEq_gap_price {δ : ℝ} (_h0 : 0 < δ) (_h1 : δ < 1) (t : ℕ) :
    (fun _ : ℕ => (1 : ℝ)) t = 1 := rfl

end TIO.Monopoly

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Closing the open items of Chapter 1

Tirole, §1.1.1.3 (p. 68), Exercise 1.9 with its Answers (pp. 85, 90), §1.5.2.3 with
footnotes 38-39 (p. 84), and the Appendix (pp. 91-92).

* Commodity taxation, sufficiency: `concave_max_of_hasDerivAt_zero`, `claim_1_1_1_3_b_suff`
  (under concavity of the taxed profit, the tax `t = D(pᶜ)/D'(pᶜ)` makes `pᶜ − t` optimal, so
  it induces the competitive consumer price), `claim_1_1_1_3_b_iff` (the complete
  characterisation), `claim_1_1_1_3_b_unique` (with strict concavity the induced consumer price
  is exactly `pᶜ`), `claim_1_1_1_3_b_suff_instance`.
* No haggling for any distribution (Answers to Exercise 1.9, p. 90): `commitPartialD_eq`
  (summation by parts for a general demand `D`) and `exercise_1_9_no_haggling`: under
  commitment, with any bounded demand `D` (the mass of valuations above `b`) and a static
  monopoly price `pᵐ`, no bounded price path earns more than `pᵐD(pᵐ)`, which the constant path
  `pᵐ` earns; `exercise_1_9_no_haggling_instance`.
* Appendix, no-gap case: `claim_1_app_prices_vanish` (along every equilibrium with `β`
  nondecreasing and `β(p) > p`, prices and cut-offs tend to `0`); `coaseEq_nogap_slow` and
  `claim_1_app_nogap_counterexample`: the appendix's assumptions (`IsCoaseEquilibrium`, `β`
  strictly increasing, `β(p) > p`, `F(0) = 0`, `F > 0` on `(0, ∞)`) do NOT imply that the first
  price tends to `0` as `Δ → 0`.
* Footnote 38, two periods (§1.5.2.1's model): non-anonymous leasing. `naLease_lessee_opt`,
  `naLease_newcomer_opt`, `naLease_cutoff` and `footnote_1_38`: the non-anonymous leasing profit
  equals the selling profit `Πˢ` exactly.

Departures: docs/corrections.md, corrections 14, 16, 17, 18.
-/

namespace TIO.Monopoly

/-! ### Commodity taxation: sufficiency (§1.1.1.3) -/

/-- A concave function with zero derivative at a point of a convex set is maximised there. -/
theorem concave_max_of_hasDerivAt_zero {f : ℝ → ℝ} {S : Set ℝ} {x : ℝ}
    (hfc : ConcaveOn ℝ S f) (hx : x ∈ S) (hd : HasDerivAt f 0 x) : ∀ y ∈ S, f y ≤ f x := by
  intro y hy
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · have h := hfc.slope_le_of_hasDerivAt hx hy hxy hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at h
    linarith
  · exact le_rfl
  · have h := hfc.le_slope_of_hasDerivAt hy hx hxy hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at h
    linarith

/-- A strictly concave function with zero derivative at a point of a convex set is maximised
there, uniquely. -/
theorem strictConcave_max_of_hasDerivAt_zero {f : ℝ → ℝ} {S : Set ℝ} {x : ℝ}
    (hfc : StrictConcaveOn ℝ S f) (hx : x ∈ S) (hd : HasDerivAt f 0 x) :
    ∀ y ∈ S, y ≠ x → f y < f x := by
  intro y hy hne
  rcases lt_or_gt_of_ne hne with hxy | hxy
  · have h := hfc.lt_slope_of_hasDerivAt hy hx hxy hd
    rw [slope_def_field, lt_div_iff₀ (by linarith)] at h
    linarith
  · have h := hfc.slope_lt_of_hasDerivAt hx hy hxy hd
    rw [slope_def_field, div_lt_iff₀ (by linarith)] at h
    linarith

/-- The derivative of the taxed profit at the producer price `pᶜ − t` when
`t = D(pᶜ)/D'(pᶜ)` and `pᶜ = C'(D(pᶜ))` is zero. -/
theorem taxedProfit_deriv_zero {D C : ℝ → ℝ} {pc D' C' : ℝ} (hD : HasDerivAt D D' pc)
    (hC : HasDerivAt C C' (D pc)) (hcomp : pc = C') (hD' : D' < 0) :
    HasDerivAt (taxedProfit D C (D pc / D')) 0 (pc - D pc / D') := by
  set t := D pc / D' with ht
  have hpt : pc - t + t = pc := by ring
  have hDt : HasDerivAt (fun x => D (x + t)) D' (pc - t) := by
    have := (hpt ▸ hD).comp_add_const (pc - t) t
    simpa using this
  have hCt : HasDerivAt C C' (D (pc - t + t)) := by rw [hpt]; exact hC
  have htD : t * D' = D pc := by rw [ht, div_mul_cancel₀ _ hD'.ne]
  clear_value t
  have h := ((hasDerivAt_id (pc - t)).mul hDt).sub (hCt.comp (pc - t) hDt)
  simp only [id, one_mul] at h
  refine h.congr_deriv ?_
  rw [hpt, ← hcomp]
  linear_combination -htD

/-- **Claim** (Tirole, §1.1.1.3, p. 68), sufficiency. Let `pᶜ > 0` be the competitive price,
`pᶜ = C'(D(pᶜ))`, with `D(pᶜ) > 0` and `D'(pᶜ) < 0`, and set `t = D(pᶜ)/D'(pᶜ) < 0`. If the
taxed profit `x ↦ xD(x + t) − C(D(x + t))` is concave on `(0, ∞)` (the second-order condition
Tirole sets aside in footnote 9), then the producer price `pᶜ − t > 0` is optimal and the
consumer price is `pᶜ`: the subsidy restores the competitive price. -/
theorem claim_1_1_1_3_b_suff {D C : ℝ → ℝ} {pc D' C' : ℝ} (hpc : 0 < pc)
    (hD : HasDerivAt D D' pc) (hC : HasDerivAt C C' (D pc)) (hcomp : pc = C') (hD' : D' < 0)
    (hpos : 0 < D pc) (hconc : ConcaveOn ℝ (Set.Ioi 0) (taxedProfit D C (D pc / D'))) :
    0 < pc - D pc / D' ∧ pc - D pc / D' + D pc / D' = pc ∧
      ∀ x, 0 < x → taxedProfit D C (D pc / D') x ≤
        taxedProfit D C (D pc / D') (pc - D pc / D') := by
  have ht : D pc / D' < 0 := div_neg_of_pos_of_neg hpos hD'
  have hp : 0 < pc - D pc / D' := by linarith
  refine ⟨hp, by ring, fun x hx => ?_⟩
  exact concave_max_of_hasDerivAt_zero hconc hp (taxedProfit_deriv_zero hD hC hcomp hD') x hx

/-- **Claim** (Tirole, §1.1.1.3, p. 68), the complete characterisation. Under the second-order
condition (the taxed profit concave on `(0, ∞)`), the tax `t` induces the competitive consumer
price `pᶜ` (some optimal producer price `p > 0` has `p + t = pᶜ`) if and only if
`t = D(pᶜ)/D'(pᶜ)`. -/
theorem claim_1_1_1_3_b_iff {D C : ℝ → ℝ} {t pc D' C' : ℝ} (hpc : 0 < pc)
    (hD : HasDerivAt D D' pc) (hC : HasDerivAt C C' (D pc)) (hcomp : pc = C') (hD' : D' < 0)
    (hpos : 0 < D pc) (hconc : ConcaveOn ℝ (Set.Ioi 0) (taxedProfit D C t)) :
    (∃ p, 0 < p ∧ (∀ x, 0 < x → taxedProfit D C t x ≤ taxedProfit D C t p) ∧ p + t = pc) ↔
      t = D pc / D' := by
  constructor
  · rintro ⟨p, hp, hopt, hsum⟩
    exact (claim_1_1_1_3_b hp hpc hopt hsum hD hC hcomp hD' hpos).1
  · intro ht
    subst ht
    obtain ⟨hp, hsum, hopt⟩ := claim_1_1_1_3_b_suff hpc hD hC hcomp hD' hpos hconc
    exact ⟨_, hp, hopt, hsum⟩

/-- **Claim** (Tirole, §1.1.1.3, p. 68), uniqueness. If the taxed profit under
`t = D(pᶜ)/D'(pᶜ)` is strictly concave on `(0, ∞)`, every optimal producer price equals
`pᶜ − t`: the tax induces exactly the competitive consumer price. -/
theorem claim_1_1_1_3_b_unique {D C : ℝ → ℝ} {pc D' C' p : ℝ} (hpc : 0 < pc)
    (hD : HasDerivAt D D' pc) (hC : HasDerivAt C C' (D pc)) (hcomp : pc = C') (hD' : D' < 0)
    (hpos : 0 < D pc) (hconc : StrictConcaveOn ℝ (Set.Ioi 0) (taxedProfit D C (D pc / D')))
    (hp : 0 < p) (hopt : ∀ x, 0 < x → taxedProfit D C (D pc / D') x ≤
      taxedProfit D C (D pc / D') p) : p + D pc / D' = pc := by
  obtain ⟨hp0, -, -⟩ := claim_1_1_1_3_b_suff hpc hD hC hcomp hD' hpos hconc.concaveOn
  by_contra hne
  have hne' : p ≠ pc - D pc / D' := fun h => hne (by rw [h]; ring)
  have := strictConcave_max_of_hasDerivAt_zero hconc hp0
    (taxedProfit_deriv_zero hD hC hcomp hD') p hp hne'
  linarith [hopt _ hp0]

/-- An instance of `claim_1_1_1_3_b_suff`, `claim_1_1_1_3_b_iff` and `claim_1_1_1_3_b_unique`:
`D(p) = 1 − p`, `C(q) = q/2`, `pᶜ = 1/2`, `t = −1/2`; the taxed profit
`x(3/2 − x) − (3/2 − x)/2` is strictly concave. -/
theorem claim_1_1_1_3_b_suff_instance :
    HasDerivAt (fun y : ℝ => 1 - y) (-1) (1 / 2) ∧
      HasDerivAt (fun q : ℝ => q / 2) (1 / 2) ((fun y : ℝ => 1 - y) (1 / 2)) ∧
      (0 : ℝ) < (fun y : ℝ => 1 - y) (1 / 2) ∧
      StrictConcaveOn ℝ (Set.Ioi 0) (taxedProfit (fun y => 1 - y) (fun q => q / 2)
        ((fun y : ℝ => 1 - y) (1 / 2) / (-1))) := by
  refine ⟨?_, ?_, by norm_num, convex_Ioi 0, fun x _ y _ hxy a b ha hb hab => ?_⟩
  · simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_sub 1
  · simpa using (hasDerivAt_id ((fun y : ℝ => 1 - y) (1 / 2))).div_const 2
  · unfold taxedProfit
    simp only [smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    have hxy' : 0 < (x - y) ^ 2 := by positivity
    nlinarith [mul_pos (mul_pos ha hb) hxy']

/-! ### No haggling for any distribution (Answers to Exercise 1.9, p. 90) -/

/-- The committed revenue up to date `N` with a general demand `D` (`D(b)` = mass of
valuations above `b`): `∑_{t<N} δᵗ pₜ [D(bₜ₊₁) − D(bₜ)]`, cut-offs from
`(bₜ₊₁ − pₜ) = δ(bₜ₊₁ − pₜ₊₁)`. -/
noncomputable def commitPartialD (δ V : ℝ) (D : ℝ → ℝ) (p : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ t ∈ Finset.range N, δ ^ t * p t *
    (D (commitCutoff δ V p (t + 1)) - D (commitCutoff δ V p t))

/-- Summation by parts for a general demand:
`∑_{t<N} δᵗpₜ[D(bₜ₊₁) − D(bₜ)] = (1 − δ)∑_{s<N} δˢ bₛ₊₁[D(bₛ₊₁) − D(b₀)] +
δᴺpₙ[D(bₙ) − D(b₀)]`. -/
theorem commitPartialD_eq {δ V : ℝ} (D : ℝ → ℝ) (hδ : δ < 1) (p : ℕ → ℝ) (N : ℕ) :
    commitPartialD δ V D p N =
      (1 - δ) * ∑ s ∈ Finset.range N, δ ^ s * commitCutoff δ V p (s + 1) *
        (D (commitCutoff δ V p (s + 1)) - D V) +
        δ ^ N * p N * (D (commitCutoff δ V p N) - D V) := by
  have h1 : (1 - δ) ≠ 0 := by linarith
  induction N with
  | zero => simp [commitPartialD, commitCutoff]
  | succ n ih =>
    unfold commitPartialD at ih ⊢
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hb : (1 - δ) * commitCutoff δ V p (n + 1) = p n - δ * p (n + 1) := by
      simp only [commitCutoff]; field_simp
    linear_combination (-(δ ^ n * (D (commitCutoff δ V p (n + 1)) - D V))) * hb

/-- **No haggling** (Tirole, Answers to Exercise 1.9, p. 90: "holds for any distribution of
valuations, not only for the uniform one"; Stokey 1979). Under commitment, let `D` be any
bounded demand (`D(b)` the mass of valuations above `b`, `D(V) = 0` at the top valuation `V`)
and `pᵐ` a static monopoly price (`bD(b) ≤ pᵐD(pᵐ)` for all `b`). Every bounded price path whose
revenue series converges earns at most `pᵐD(pᵐ)`, and the constant path `pₜ = pᵐ` earns
exactly `pᵐD(pᵐ)`: the commitment optimum is a single price. -/
theorem exercise_1_9_no_haggling {δ V M K pm R : ℝ} {D : ℝ → ℝ} {p : ℕ → ℝ} (h0 : 0 ≤ δ)
    (h1 : δ < 1) (hM : ∀ t, |p t| ≤ M) (hK : ∀ b, |D b| ≤ K) (hV : D V = 0)
    (hmon : ∀ b, b * D b ≤ pm * D pm)
    (hR : HasSum (fun t => δ ^ t * p t *
      (D (commitCutoff δ V p (t + 1)) - D (commitCutoff δ V p t))) R) :
    R ≤ pm * D pm ∧
      HasSum (fun t => δ ^ t * (fun _ => pm) t * (D (commitCutoff δ V (fun _ => pm) (t + 1)) -
        D (commitCutoff δ V (fun _ => pm) t))) (pm * D pm) := by
  have hne : (1 - δ) ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · have hlim : Filter.Tendsto (commitPartialD δ V D p) Filter.atTop (nhds R) :=
      hR.tendsto_sum_nat
    have hbound : ∀ N, commitPartialD δ V D p N ≤
        pm * D pm * (1 - δ ^ N) + δ ^ N * (p N * (D (commitCutoff δ V p N) - D V)) := by
      intro N
      rw [commitPartialD_eq D h1]
      have hs : ∑ s ∈ Finset.range N, δ ^ s * commitCutoff δ V p (s + 1) *
          (D (commitCutoff δ V p (s + 1)) - D V) ≤
            ∑ s ∈ Finset.range N, δ ^ s * (pm * D pm) := by
        apply Finset.sum_le_sum
        intro s _
        rw [hV, sub_zero, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hmon _) (pow_nonneg h0 s)
      have hgeo : (1 - δ) * ∑ s ∈ Finset.range N, δ ^ s * (pm * D pm) =
          pm * D pm * (1 - δ ^ N) := by
        rw [← Finset.sum_mul, geom_sum_eq (by linarith : δ ≠ 1)]
        have hne2 : δ - 1 ≠ 0 := by linarith
        field_simp
        ring
      have := mul_le_mul_of_nonneg_left hs (by linarith : (0 : ℝ) ≤ 1 - δ)
      rw [hgeo] at this
      linarith
    have hrem : Filter.Tendsto (fun N => δ ^ N * (p N * (D (commitCutoff δ V p N) - D V)))
        Filter.atTop (nhds 0) := by
      have hgeo := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const (M * (2 * K))
      rw [zero_mul] at hgeo
      apply squeeze_zero_norm _ hgeo
      intro N
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 N), abs_mul]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg h0 N)
      apply mul_le_mul (hM N) _ (abs_nonneg _) (le_trans (abs_nonneg _) (hM 0))
      calc |D (commitCutoff δ V p N) - D V| ≤ |D (commitCutoff δ V p N)| + |D V| := abs_sub _ _
        _ ≤ 2 * K := by linarith [hK (commitCutoff δ V p N), hK V]
    have hup : Filter.Tendsto (fun N => pm * D pm * (1 - δ ^ N) +
        δ ^ N * (p N * (D (commitCutoff δ V p N) - D V))) Filter.atTop (nhds (pm * D pm)) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_sub 1).const_mul (pm * D pm)
      have := this.add hrem
      simpa using this
    exact le_of_tendsto_of_tendsto' hlim hup hbound
  · have hterm : ∀ t, δ ^ t * (fun _ => pm) t * (D (commitCutoff δ V (fun _ => pm) (t + 1)) -
        D (commitCutoff δ V (fun _ => pm) t)) = if t = 0 then pm * D pm else 0 := by
      have hc : (pm - δ * pm) / (1 - δ) = pm := by field_simp
      intro t
      cases t with
      | zero => simp only [commitCutoff, pow_zero, ↓reduceIte, hc, hV]; ring
      | succ n => simp only [commitCutoff, Nat.succ_ne_zero, ↓reduceIte, hc]; ring
    rw [show (fun t => δ ^ t * (fun _ => pm) t * (D (commitCutoff δ V (fun _ => pm) (t + 1)) -
        D (commitCutoff δ V (fun _ => pm) t))) = fun t => if t = 0 then pm * D pm else 0 from
        funext hterm]
    exact hasSum_ite_eq 0 (pm * D pm)

/-- An instance of `exercise_1_9_no_haggling`'s hypotheses: valuations uniform on `[0, 1]`,
`D(b) = clamp01 (1 − b)`, top valuation `V = 1`, monopoly price `pᵐ = 1/2`. -/
theorem exercise_1_9_no_haggling_instance :
    (∀ b, |clamp01 (1 - b)| ≤ 1) ∧ clamp01 (1 - 1) = 0 ∧
      ∀ b, b * clamp01 (1 - b) ≤ 1 / 2 * clamp01 (1 - 1 / 2) := by
  refine ⟨fun b => ?_, clamp01_of_le_zero (by norm_num), fun b => ?_⟩
  · rw [abs_of_nonneg (clamp01_nonneg _)]; exact clamp01_le_one _
  · rw [clamp01_of_mem (x := 1 - 1 / 2) (by norm_num) (by norm_num)]
    rcases le_or_gt b 0 with hb | hb
    · have := mul_nonpos_of_nonpos_of_nonneg hb (clamp01_nonneg (1 - b))
      linarith
    · rcases le_or_gt 1 b with hb1 | hb1
      · rw [clamp01_of_le_zero (x := 1 - b) (by linarith)]; norm_num
      · rw [clamp01_of_mem (by linarith) (by linarith)]
        nlinarith [sq_nonneg (b - 1 / 2)]

/-! ### The appendix in the no-gap case -/

/-- **Claim** (Tirole, Appendix, p. 92, no-gap case). Along every stationary equilibrium in
which `β` is nondecreasing and `β(p) > p` for `p > 0` (the appendix's assumptions on the buyers'
rule), prices and cut-offs tend to `0` (the marginal cost) as `t → ∞`, for each fixed `δ < 1`.
-/
theorem claim_1_app_prices_vanish {F β W : ℝ → ℝ} {δ B : ℝ} {p b : ℕ → ℝ}
    (E : IsCoaseEquilibrium F β W δ B p b) (h1 : δ < 1) (hβ : Monotone β)
    (hβp : ∀ q, 0 < q → q < β q) :
    Filter.Tendsto p Filter.atTop (nhds 0) ∧ Filter.Tendsto b Filter.atTop (nhds 0) := by
  have hpa : Antitone p := coase_price_anti E h1
  have hp0 : ∀ t, 0 ≤ p t := E.p_nonneg
  have hb0 : ∀ t, 0 ≤ b t := fun t => by
    have h := E.b_anti (Nat.le_succ t)
    rw [E.next t] at h
    linarith [E.β_ge _ (hp0 t), hp0 t]
  have hpl := tendsto_atTop_ciInf hpa ⟨0, by rintro _ ⟨t, rfl⟩; exact hp0 t⟩
  have hbl := tendsto_atTop_ciInf E.b_anti ⟨0, by rintro _ ⟨t, rfl⟩; exact hb0 t⟩
  set P := ⨅ t, p t with hP
  set Kb := ⨅ t, b t with hKb
  have hpl1 : Filter.Tendsto (fun t => p (t + 1)) Filter.atTop (nhds P) :=
    hpl.comp (Filter.tendsto_add_atTop_nat 1)
  have hbl1 : Filter.Tendsto (fun t => b (t + 1)) Filter.atTop (nhds Kb) :=
    hbl.comp (Filter.tendsto_add_atTop_nat 1)
  have hlim1 : Filter.Tendsto (fun t => p t - p (t + 1)) Filter.atTop (nhds (P - P)) :=
    hpl.sub hpl1
  have hlim2 : Filter.Tendsto (fun t => p t - p (t + 1)) Filter.atTop
      (nhds ((1 - δ) * (Kb - P))) := by
    have := (hbl1.sub hpl1).const_mul (1 - δ)
    refine this.congr (fun t => ?_)
    exact (eq_A6 (E.indiff t)).symm
  have heq := tendsto_nhds_unique hlim1 hlim2
  have hKP : Kb = P := by
    have h1' : (1 - δ) ≠ 0 := by linarith
    have : (1 - δ) * (Kb - P) = 0 := by rw [← heq]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h1'
    · linarith
  have hP0 : 0 ≤ P := ge_of_tendsto hpl (Filter.Eventually.of_forall hp0)
  have hPz : P = 0 := by
    by_contra hne
    have hPpos : 0 < P := lt_of_le_of_ne hP0 (Ne.symm hne)
    have hle : β P ≤ Kb := by
      refine ge_of_tendsto hbl1 (Filter.Eventually.of_forall (fun t => ?_))
      rw [E.next t]
      exact hβ (ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact hp0 s⟩ t)
    linarith [hβp P hPpos]
  rw [hPz] at hpl
  rw [hKP, hPz] at hbl
  exact ⟨hpl, hbl⟩

/-- The valuation distribution of the no-gap counterexample: half the buyers uniform on
`[0, 1]`, half with valuation `2`. -/
noncomputable def ngF (x : ℝ) : ℝ := clamp01 x / 2 + if 2 ≤ x then 1 / 2 else 0

/-- The buyers' rule of the no-gap counterexample (`K ≥ 2`, `p₀ = 1 − 1/K`): at `q ≤ 0`
everyone with valuation above `q` buys; at `0 < q ≤ p₀` only valuations above `1 + q` buy; above
`p₀` only valuations above `2 + (q − p₀)`. -/
noncomputable def ngBeta (K : ℕ) (q : ℝ) : ℝ :=
  if q ≤ 0 then q else if q ≤ 1 - 1 / (K : ℝ) then 1 + q else 2 + (q - (1 - 1 / (K : ℝ)))

/-- The prices of the counterexample: `pₜ = max(0, (K − 1 − t)/K)`, falling by `1/K` per period
from `1 − 1/K` to `0`. -/
noncomputable def ngPrice (K t : ℕ) : ℝ := max 0 (((K : ℝ) - 1 - t) / K)

/-- The cut-offs of the counterexample: `b₀ = 2`, `bₜ = 2 − t/K` for `0 < t < K`, `0` after. -/
noncomputable def ngCut (K t : ℕ) : ℝ := if t = 0 then 2 else if t < K then 2 - (t : ℝ) / K else 0

/-- The seller's value in the counterexample: `p₀/2` once the valuation-`2` buyers remain. -/
noncomputable def ngW (K : ℕ) (x : ℝ) : ℝ := if 2 ≤ x then (1 - 1 / (K : ℝ)) / 2 else 0

theorem ngF_low {x : ℝ} (h : x ≤ 0) : ngF x = 0 := by
  have h2 : ¬ (2 ≤ x) := by linarith
  unfold ngF; rw [clamp01_of_le_zero h]; simp only [h2, ↓reduceIte]; ring

theorem ngF_mid {x : ℝ} (h1 : 1 ≤ x) (h2 : x < 2) : ngF x = 1 / 2 := by
  have h3 : ¬ (2 ≤ x) := by linarith
  unfold ngF; rw [clamp01_of_one_le h1]; simp only [h3, ↓reduceIte]; ring

theorem ngF_high {x : ℝ} (h : 2 ≤ x) : ngF x = 1 := by
  unfold ngF; rw [clamp01_of_one_le (by linarith)]; simp only [h, ↓reduceIte]; ring

theorem ngF_le_half {x : ℝ} (h : x < 2) : ngF x ≤ 1 / 2 := by
  have h2 : ¬ (2 ≤ x) := by linarith
  unfold ngF; simp only [h2, ↓reduceIte]; linarith [clamp01_le_one x]

theorem ngPrice_of_lt {K t : ℕ} (hK : 0 < K) (ht : t < K) :
    ngPrice K t = ((K : ℝ) - 1 - t) / K := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have : (t : ℝ) + 1 ≤ K := by exact_mod_cast ht
  unfold ngPrice
  exact max_eq_right (div_nonneg (by linarith) hKr.le)

theorem ngPrice_of_ge {K t : ℕ} (hK : 0 < K) (ht : K ≤ t + 1) : ngPrice K t = 0 := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have : (K : ℝ) ≤ t + 1 := by exact_mod_cast ht
  unfold ngPrice
  exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hKr.le)

/-- **Counterexample** (Tirole, Appendix, pp. 91-92, no-gap case). For every `K ≥ 2` and
`δ = K/(K + 1)`, valuations half uniform on `[0, 1]` and half equal to `2` (`F(0) = 0`,
`F(b) > 0` for `b > 0`), the buyers' rule `ngBeta` (strictly increasing, `β(p) > p` for
`p > 0`), prices `max(0, (K − 1 − t)/K)` and value `ngW` form a stationary equilibrium in the
sense of `IsCoaseEquilibrium`, whose first price is `1 − 1/K ≥ 1/2`. -/
theorem coaseEq_nogap_slow {K : ℕ} (hK : 2 ≤ K) :
    IsCoaseEquilibrium ngF (ngBeta K) (ngW K) ((K : ℝ) / (K + 1)) 2 (ngPrice K) (ngCut K) ∧
      StrictMono (ngBeta K) ∧ (∀ q, 0 < q → q < ngBeta K q) ∧ ngF 0 = 0 ∧
      (∀ x, 0 < x → 0 < ngF x) ∧ 1 / 2 ≤ ngPrice K 0 := by
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : 0 < K := by omega
  have hKpos : (0 : ℝ) < K := by linarith
  set p0 : ℝ := 1 - 1 / (K : ℝ) with hp0
  have hinv : 0 < 1 / (K : ℝ) ∧ 1 / (K : ℝ) ≤ 1 / 2 := ⟨by positivity, by
    rw [div_le_div_iff₀ hKpos (by norm_num)]; linarith⟩
  have hp0lo : 1 / 2 ≤ p0 := by linarith [hinv.2]
  have hp0hi : p0 < 1 := by linarith [hinv.1]
  have hδ0 : (0 : ℝ) ≤ (K : ℝ) / (K + 1) := by positivity
  have hδ1 : (K : ℝ) / (K + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hW0 : ∀ x, 0 ≤ ngW K x := fun x => by unfold ngW; split_ifs <;> linarith
  have hWlow : ∀ x, x < 2 → ngW K x = 0 := fun x hx => by
    have h2 : ¬ (2 ≤ x) := by linarith
    unfold ngW; simp only [h2, ↓reduceIte]
  have hp00 : ngPrice K 0 = p0 := by
    rw [ngPrice_of_lt hK0 hK0, hp0]; field_simp; ring
  have hcut_lt : ∀ t : ℕ, 0 < t → t < K → ngCut K t = 2 - (t : ℝ) / K := fun t h0 hlt => by
    have h1 : t ≠ 0 := by omega
    unfold ngCut; simp only [h1, hlt, ↓reduceIte]
  have hcut_ge : ∀ t : ℕ, K ≤ t → ngCut K t = 0 := fun t h => by
    have h1 : t ≠ 0 := by omega
    have h2 : ¬ t < K := by omega
    unfold ngCut; simp only [h1, h2, ↓reduceIte]
  have hcut_mid : ∀ t : ℕ, 0 < t → t < K → 1 < ngCut K t ∧ ngCut K t < 2 := fun t h0 hlt => by
    rw [hcut_lt t h0 hlt]
    have h1 : (1 : ℝ) ≤ t := by exact_mod_cast h0
    have h2 : (t : ℝ) + 1 ≤ K := by exact_mod_cast hlt
    constructor
    · have : (t : ℝ) / K < 1 := by rw [div_lt_one hKpos]; linarith
      linarith
    · have : 0 < (t : ℝ) / K := by positivity
      linarith
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ngF_low le_rfl, ?_, ?_⟩
  · -- F monotone
    intro x y hxy
    unfold ngF
    have := clamp01_mono hxy
    split_ifs with h1 h2 <;> linarith
  · intro x; unfold ngF; have := clamp01_nonneg x; split_ifs <;> linarith
  · intro x; unfold ngF; have := clamp01_le_one x; split_ifs <;> linarith
  · -- Bellman
    intro x q hq
    unfold ngBeta at hq ⊢
    split_ifs at hq ⊢ with h1 h2
    · rw [ngF_low h1, hWlow q (by linarith)]
      have : 0 ≤ ngF x := by unfold ngF; have := clamp01_nonneg x; split_ifs <;> linarith
      nlinarith [hW0 x]
    · push Not at h1
      rw [ngF_mid (x := 1 + q) (by linarith) (by linarith), hWlow (1 + q) (by linarith)]
      rcases le_or_gt 2 x with hx | hx
      · rw [ngF_high hx]; unfold ngW; simp only [hx, ↓reduceIte]; nlinarith
      · rw [hWlow x hx]; nlinarith [ngF_le_half hx]
    · push Not at h1 h2
      have hx : 2 ≤ x := by linarith
      have hβ2 : 2 ≤ 2 + (q - (1 - 1 / (K : ℝ))) := by linarith
      rw [ngF_high hx, ngF_high hβ2]
      unfold ngW; simp only [hx, hβ2, ↓reduceIte]
      nlinarith
  · -- the path attains W
    intro t
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have hb1 := hcut_mid 1 one_pos (by omega)
      rw [show ngCut K 0 = 2 by simp [ngCut], ngF_high le_rfl,
        ngF_mid hb1.1.le hb1.2, hWlow _ hb1.2, hp00]
      unfold ngW; simp only [le_refl, ↓reduceIte]; ring
    · have hbt : ngCut K t < 2 := by
        rcases lt_or_ge t K with h | h
        · exact (hcut_mid t ht h).2
        · rw [hcut_ge t h]; norm_num
      have hbt1 : ngCut K (t + 1) < 2 := by
        rcases lt_or_ge (t + 1) K with h | h
        · exact (hcut_mid (t + 1) (by omega) h).2
        · rw [hcut_ge (t + 1) h]; norm_num
      rw [hWlow _ hbt, hWlow _ hbt1]
      rcases lt_or_ge (t + 1) K with h | h
      · have m1 := hcut_mid t ht (by omega)
        have m2 := hcut_mid (t + 1) (by omega) h
        rw [ngF_mid m1.1.le m1.2, ngF_mid m2.1.le m2.2]; ring
      · rw [ngPrice_of_ge hK0 h]; ring
  · -- next
    intro t
    rcases lt_or_ge (t + 1) K with h | h
    · rw [hcut_lt (t + 1) (by omega) h, ngPrice_of_lt hK0 (by omega)]
      have hpos : 0 < ((K : ℝ) - 1 - t) / K := by
        have : (t : ℝ) + 1 < K := by exact_mod_cast h
        exact div_pos (by linarith) hKpos
      have hle : ((K : ℝ) - 1 - t) / K ≤ 1 - 1 / (K : ℝ) := by
        rw [div_le_iff₀ hKpos]; field_simp; have : (0 : ℝ) ≤ t := Nat.cast_nonneg t; linarith
      have hn : ¬ (((K : ℝ) - 1 - t) / K ≤ 0) := by linarith
      unfold ngBeta
      simp only [hn, hle, ↓reduceIte]
      push_cast
      field_simp
      ring
    · rw [hcut_ge (t + 1) h, ngPrice_of_ge hK0 h]
      simp [ngBeta]
  · -- (A4)
    intro t
    rcases lt_or_ge (t + 1) K with h | h
    · rw [hcut_lt (t + 1) (by omega) h, ngPrice_of_lt hK0 (by omega),
        ngPrice_of_lt hK0 (by omega)]
      push_cast
      field_simp
      ring
    · rw [hcut_ge (t + 1) h, ngPrice_of_ge hK0 h, ngPrice_of_ge hK0 (by omega)]
      ring
  · -- cut-offs fall
    apply antitone_nat_of_succ_le
    intro t
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [show ngCut K 0 = 2 by simp [ngCut]]
      exact (hcut_mid 1 one_pos (by omega)).2.le
    · rcases lt_or_ge (t + 1) K with h | h
      · rw [hcut_lt (t + 1) (by omega) h, hcut_lt t ht (by omega)]
        push_cast
        have : (0 : ℝ) < 1 / K := hinv.1
        rw [add_div]
        linarith
      · rw [hcut_ge (t + 1) h]
        rcases lt_or_ge t K with h' | h'
        · exact (zero_lt_one.trans (hcut_mid t ht h').1).le
        · rw [hcut_ge t h']
  · intro x y hxy; unfold ngW; split_ifs with h1 h2 <;> linarith
  · intro t; exact le_max_left _ _
  · intro t
    unfold ngCut
    split_ifs
    · exact le_rfl
    · have : 0 ≤ (t : ℝ) / K := by positivity
      linarith
    · norm_num
  · intro q hq
    unfold ngBeta
    split_ifs <;> linarith
  · -- strictly increasing
    intro x y hxy
    unfold ngBeta
    split_ifs <;> linarith
  · intro q hq
    unfold ngBeta
    split_ifs <;> linarith
  · intro x hx
    unfold ngF
    have : 0 < clamp01 x := by
      unfold clamp01
      exact lt_max_of_lt_right (lt_min hx one_pos)
    split_ifs <;> linarith
  · rw [hp00]; exact hp0lo

/-- **Correction** (Tirole, Appendix, p. 92: "The end of the 'proof' of the Coase conjecture is
then routine"), no-gap case. The appendix's assumptions do not imply that the first price tends
to `0`: for every `r > 0` it is false that for each `η > 0` all stationary equilibria (in the
sense of `IsCoaseEquilibrium`, with `β` strictly increasing, `β(p) > p` for `p > 0`, `F(0) = 0`
and `F(b) > 0` for `b > 0`, valuations in `[0, 2]`) with period length `Δ` small enough have
`p₀ ≤ η`. Missing is the buyers' optimality after every price, off the equilibrium path, used by
Gul, Sonnenschein and Wilson. -/
theorem claim_1_app_nogap_counterexample {r : ℝ} (hr : 0 < r) :
    ¬ ∀ η > 0, ∃ Δ₀ > 0, ∀ Δ, 0 < Δ → Δ < Δ₀ → ∀ (F β W : ℝ → ℝ) (p b : ℕ → ℝ),
      IsCoaseEquilibrium F β W (Real.exp (-(r * Δ))) 2 p b → StrictMono β →
      (∀ q, 0 < q → q < β q) → F 0 = 0 → (∀ x, 0 < x → 0 < F x) → p 0 ≤ η := by
  intro h
  obtain ⟨Δ₀, hΔ₀, hall⟩ := h (1 / 4) (by norm_num)
  obtain ⟨K, hK⟩ := exists_nat_gt (2 + 1 / (r * Δ₀))
  have hrΔ : 0 < r * Δ₀ := mul_pos hr hΔ₀
  have hKr : (2 : ℝ) < K := by
    have : 0 < 1 / (r * Δ₀) := by positivity
    linarith
  have hK2 : 2 ≤ K := by exact_mod_cast hKr.le
  have hKpos : (0 : ℝ) < K := by linarith
  have hq : 1 < ((K : ℝ) + 1) / K := by rw [one_lt_div hKpos]; linarith
  set Δ := Real.log (((K : ℝ) + 1) / K) / r with hΔ
  have hlog : 0 < Real.log (((K : ℝ) + 1) / K) := Real.log_pos hq
  have hΔpos : 0 < Δ := div_pos hlog hr
  have hΔlt : Δ < Δ₀ := by
    rw [hΔ, div_lt_iff₀ hr]
    have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < ((K : ℝ) + 1) / K)
    have h2 : ((K : ℝ) + 1) / K - 1 = 1 / K := by field_simp; ring
    have h3 : 1 / (K : ℝ) < r * Δ₀ := by
      rw [div_lt_iff₀ hKpos]
      have : 1 / (r * Δ₀) < K := by linarith
      rw [div_lt_iff₀ hrΔ] at this
      linarith
    linarith
  have hδ : Real.exp (-(r * Δ)) = (K : ℝ) / (K + 1) := by
    rw [hΔ, mul_div_cancel₀ _ hr.ne', Real.exp_neg, Real.exp_log (by linarith)]
    field_simp
  obtain ⟨E, hmono, hgt, hF0, hFpos, hp0⟩ := coaseEq_nogap_slow hK2
  have := hall Δ hΔpos hΔlt ngF (ngBeta K) (ngW K) (ngPrice K) (ngCut K) (hδ ▸ E) hmono hgt
    hF0 hFpos
  linarith

/-! ### Footnote 38: non-anonymous leasing in two periods (§1.5.2.1's model) -/

/-- Period 2, past lessees (valuations in `[v, 1]`): the optimal revenue from renting to them,
`v(1 − v)` if `v ≥ 1/2` (rent `v`, all of them rent) and `1/4` otherwise (rent `1/2`). -/
noncomputable def naLesseeValue (v : ℝ) : ℝ := if 1 / 2 ≤ v then v * (1 - v) else 1 / 4

/-- Period 2, the rent charged to past lessees: `max(v, 1/2)`. -/
noncomputable def naLesseeRent (v : ℝ) : ℝ := max v (1 / 2)

/-- Period 1, the rent at which the cut-off consumer is `v`: `a₁ = v(1 − δ/2)`. -/
noncomputable def naFirstRent (δ v : ℝ) : ℝ := v * (1 - δ / 2)

/-- The non-anonymous leasing profit with first-period cut-off `v`:
`a₁(1 − v) + δ[lessee revenue + v²/4]` (past lessees and newcomers priced separately). -/
noncomputable def naLeaseProfit (δ v : ℝ) : ℝ :=
  naFirstRent δ v * (1 - v) + δ * (naLesseeValue v + v ^ 2 / 4)

/-- A consumer with per-period valuation `w` who leases in period 1 (and is then identified as a
past lessee): `(w − a₁) + δ max(0, w − max(v, 1/2))`. -/
noncomputable def naLeaseSurplus (δ v w : ℝ) : ℝ :=
  (w - naFirstRent δ v) + δ * max 0 (w - naLesseeRent v)

/-- A consumer who waits and rents in period 2 as a newcomer at `v/2`: `δ max(0, w − v/2)`. -/
noncomputable def naWaitSurplus (δ v w : ℝ) : ℝ := δ * max 0 (w - v / 2)

/-- **Footnote 38** (Tirole, p. 84), period 2 with past lessees. Facing the consumers with
valuations in `[v, 1]` (`v ≤ 1`), any rent `r ≥ 0` earns `r(1 − max(r, v))` at most
`naLesseeValue v`, attained at `naLesseeRent v`. -/
theorem naLease_lessee_opt {v : ℝ} (hv1 : v ≤ 1) :
    (∀ r, 0 ≤ r → r * (1 - max r v) ≤ naLesseeValue v) ∧
      naLesseeRent v * (1 - max (naLesseeRent v) v) = naLesseeValue v := by
  unfold naLesseeValue naLesseeRent
  by_cases hv : 1 / 2 ≤ v
  · simp only [hv, ↓reduceIte, max_eq_left hv, max_self]
    refine ⟨fun r hr => ?_, trivial⟩
    rcases le_or_gt r v with hrv | hrv
    · rw [max_eq_right hrv]; nlinarith
    · rw [max_eq_left hrv.le]; nlinarith
  · push Not at hv
    simp only [show ¬ (1 / 2 ≤ v) by linarith, ↓reduceIte, max_eq_right hv.le,
      max_eq_left hv.le]
    refine ⟨fun r hr => ?_, by norm_num⟩
    have := le_max_left r v
    nlinarith [sq_nonneg (r - 1 / 2)]

/-- **Footnote 38** (Tirole, p. 84), period 2 with newcomers (valuations in `[0, v]`): any rent
earns `r(v − r) ≤ v²/4`, attained at `v/2`. -/
theorem naLease_newcomer_opt (v : ℝ) :
    (∀ r, r * (v - r) ≤ v ^ 2 / 4) ∧ v / 2 * (v - v / 2) = v ^ 2 / 4 :=
  ⟨fun r => by nlinarith [sq_nonneg (r - v / 2)], by ring⟩

/-- **Footnote 38** (Tirole, p. 84), period 1. With period-2 rents `max(v, 1/2)` to past lessees
and `v/2` to newcomers and the first-period rent `a₁ = v(1 − δ/2)`, exactly the consumers with
valuation at least `v` lease in period 1: they weakly prefer leasing, those below strictly
prefer waiting, and `v` is indifferent. -/
theorem naLease_cutoff {δ v : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hv0 : 0 < v) :
    (∀ w, v ≤ w → naWaitSurplus δ v w ≤ naLeaseSurplus δ v w) ∧
      (∀ w, w < v → naLeaseSurplus δ v w < naWaitSurplus δ v w) ∧
      naLeaseSurplus δ v v = naWaitSurplus δ v v := by
  unfold naWaitSurplus naLeaseSurplus naFirstRent naLesseeRent
  refine ⟨fun w hw => ?_, fun w hw => ?_, ?_⟩
  · rw [max_eq_right (by linarith : 0 ≤ w - v / 2)]
    have := le_max_left 0 (w - max v (1 / 2))
    nlinarith
  · rw [max_eq_left (by linarith [le_max_left v (1 / 2)] : w - max v (1 / 2) ≤ 0)]
    rcases le_or_gt (v / 2) w with hw2 | hw2
    · rw [max_eq_right (by linarith : 0 ≤ w - v / 2)]
      nlinarith
    · rw [max_eq_left (by linarith : w - v / 2 ≤ 0)]
      nlinarith
  · rw [max_eq_left (by linarith [le_max_left v (1 / 2)] : v - max v (1 / 2) ≤ 0),
      max_eq_right (by linarith : 0 ≤ v - v / 2)]
    ring

/-- With cut-off `v ≥ 1/2`, the non-anonymous leasing profit equals the selling profit with the
same first-period output `1 − v` (Tirole, p. 82, `sellProfit`). -/
theorem naLeaseProfit_eq_sell {δ v : ℝ} (hv : 1 / 2 ≤ v) :
    naLeaseProfit δ v = sellProfit δ (1 - v) := by
  unfold naLeaseProfit naFirstRent naLesseeValue sellProfit
  simp only [hv, ↓reduceIte]
  ring

/-- **Footnote 38** (Tirole, p. 84: "in the absence of buyer anonymity the monopolist does even
worse when leasing than when selling: `Πˡ < Πˢ`"), two periods. In §1.5.2.1's model
(per-period valuations uniform on `[0, 1]`, `0 < δ ≤ 1`), the non-anonymous leasing profit is at
most the selling profit `Πˢ` for every first-period cut-off, and equals it at the cut-off
`(2 + δ)/(4 + δ)`: the best non-anonymous leasing profit is exactly `Πˢ`. In two periods the
strict inequality fails (correction 18); it is Hart and Tirole's longer-horizon result. -/
theorem footnote_1_38 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (∀ v, 0 ≤ v → v ≤ 1 → naLeaseProfit δ v ≤ sellProfit δ (2 / (4 + δ))) ∧
      naLeaseProfit δ ((2 + δ) / (4 + δ)) = sellProfit δ (2 / (4 + δ)) := by
  have hmax := (claim_1_5_2_1_d hδ0).1
  have h4 : 0 < 4 + δ := by linarith
  refine ⟨fun v hv0 hv1 => ?_, ?_⟩
  · by_cases hv : 1 / 2 ≤ v
    · rw [naLeaseProfit_eq_sell hv]; exact hmax _
    · push Not at hv
      refine le_trans ?_ (hmax (1 / 2))
      unfold naLeaseProfit naFirstRent naLesseeValue sellProfit
      simp only [show ¬ (1 / 2 ≤ v) by linarith, ↓reduceIte]
      have h1 : 0 ≤ (1 - δ / 2) * (1 / 2 - v) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      have h2 : 0 ≤ δ * (1 / 16 - v ^ 2 / 4) := mul_nonneg hδ0.le (by nlinarith)
      nlinarith
  · have hv : 1 / 2 ≤ (2 + δ) / (4 + δ) := by
      rw [div_le_div_iff₀ (by norm_num) h4]; linarith
    rw [naLeaseProfit_eq_sell hv]
    congr 1
    field_simp
    ring

end TIO.Monopoly

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Review Exercises tagged [1]

Tirole, Review Exercises, pp. 461-462: Exercises 3, 4, 5 (tag `[1]`) and 6 (tags `[1, 2, 3]`).

* Review Exercise 3 (linear demand `q = a − bp`, marginal cost `c`):
  `review_exercise_3_i` (the elasticity increases with `b`), `review_exercise_3_ii` (the
  welfare loss `(a − bc)²/(8b)`, a constant fraction `1/4` of the welfare `(a − bc)²/(2b)`
  under marginal-cost pricing, whatever `b`).
* Review Exercise 4 (demand `D(p, d)`): `review_exercise_4_i` (`∂²D/∂p∂d ≥ 0` and
  `∂D/∂d > 0` imply that any monopoly price for `d'` is at most any monopoly price for
  `d > d'`), `review_exercise_4_ii` (for `D = d(1 − p)` the condition fails and the monopoly
  price does not depend on `d`).
* Review Exercise 5 (learning by doing with linear demand): `review_exercise_5` (the optimal
  outputs, Lerner indices, and output growth `q₂ − q₁ = (1 − c)λ(1 − δ)/(4 − δλ²)`;
  correction 6: output rises iff the future is discounted, `δ < 1`).
* Review Exercise 6 is a discussion question (listed only).
-/

namespace TIO.Monopoly

open Set

/-! ### Review Exercise 3 -/

/-- **Review Exercise 3 (i)** (Tirole, p. 461). For linear demand `q = a − bp`, the elasticity
`ε = bp/(a − bp)` (a positive number) is, at any price `p > 0`, a strictly increasing function
of `b` on the range `0 < b < a/p` where demand is positive. -/
theorem review_exercise_3_i {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    StrictMonoOn (fun b => b * p / (a - b * p)) (Ioo 0 (a / p)) ∧
      ∀ b, 0 < b → b * p < a → elasticity (-b) (a - b * p) p = b * p / (a - b * p) := by
  refine ⟨?_, fun b _ _ => by unfold elasticity; ring⟩
  intro x hx y hy hxy
  have hx' : x * p < a := by have := hx.2; rwa [lt_div_iff₀ hp] at this
  have hy' : y * p < a := by have := hy.2; rwa [lt_div_iff₀ hp] at this
  simp only
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos ha hp]

/-- Total welfare under linear demand `q = a − bp` at price `p ≤ a/b` with unit cost `c`:
consumer surplus `∫_p^{a/b} (a − bx) dx` plus profit `(p − c)(a − bp)`. -/
noncomputable def linWelfare (a b c p : ℝ) : ℝ :=
  (∫ x in p..a / b, (a - b * x)) + (p - c) * (a - b * p)

theorem linCS_eq {a b p : ℝ} (hb : 0 < b) :
    (∫ x in p..a / b, (a - b * x)) = (a - b * p) ^ 2 / (2 * b) := by
  have hd : ∀ x ∈ Set.uIcc p (a / b),
      HasDerivAt (fun y => a * y - b * y ^ 2 / 2) (a - b * x) x := by
    intro x _
    have := ((hasDerivAt_id' x).const_mul a).sub (((hasDerivAt_pow 2 x).const_mul b).div_const 2)
    refine this.congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  field_simp
  ring

/-- **Review Exercise 3 (ii)** (Tirole, p. 461). With `0 < b`, `0 ≤ c < a/b`, the monopoly
price `pᵐ = (a + bc)/(2b)` maximises profit; the welfare under marginal-cost pricing is
`(a − bc)²/(2b)`, the welfare loss is `(a − bc)²/(8b)`, and the relative welfare loss is `1/4`
for every `b`. -/
theorem review_exercise_3_ii {a b c : ℝ} (hb : 0 < b) (hc : b * c < a) :
    (∀ p, (p - c) * (a - b * p) ≤ ((a + b * c) / (2 * b) - c) * (a - b * ((a + b * c) / (2 * b))))
      ∧ linWelfare a b c c = (a - b * c) ^ 2 / (2 * b) ∧
      linWelfare a b c c - linWelfare a b c ((a + b * c) / (2 * b)) = (a - b * c) ^ 2 / (8 * b) ∧
      (linWelfare a b c c - linWelfare a b c ((a + b * c) / (2 * b))) / linWelfare a b c c =
        1 / 4 := by
  have hW : ∀ p, linWelfare a b c p = (a - b * p) ^ 2 / (2 * b) + (p - c) * (a - b * p) := by
    intro p; unfold linWelfare; rw [linCS_eq hb]
  have hpos : 0 < a - b * c := by linarith
  have hWc : linWelfare a b c c = (a - b * c) ^ 2 / (2 * b) := by rw [hW]; ring
  have hWL : linWelfare a b c c - linWelfare a b c ((a + b * c) / (2 * b)) =
      (a - b * c) ^ 2 / (8 * b) := by
    rw [hW, hW]; field_simp; ring
  refine ⟨fun p => ?_, hWc, hWL, ?_⟩
  · have e : ((a + b * c) / (2 * b) - c) * (a - b * ((a + b * c) / (2 * b))) =
        (a - b * c) ^ 2 / (4 * b) := by field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * b * p - a - b * c)]
  · rw [hWL, hWc]
    have : (a - b * c) ^ 2 ≠ 0 := by positivity
    field_simp
    ring

/-! ### Review Exercise 4 -/

/-- **Review Exercise 4 (i)** (Tirole, pp. 461-462). Constant marginal cost `c`, demand
`D(p, d)` differentiable, with `∂D/∂d > 0` and `∂²D/∂p∂d ≥ 0`, and positive sales at the
monopoly price for `d`. Then the monopoly
price is a nondecreasing function of `d`, in the strong sense of the exercise: any monopoly
price for `d'` does not exceed any monopoly price for `d` when `d' < d` (proved by the
revealed-preference reasoning of §1.1.1, without concavity; the concave case is a special
case). -/
theorem review_exercise_4_i {D Dp Dpd Dd : ℝ → ℝ → ℝ} {c d d' pm pm' : ℝ}
    (hDpos : 0 < D pm d)
    (hDp : ∀ x e, HasDerivAt (fun y => D y e) (Dp x e) x)
    (hDpd : ∀ x e, HasDerivAt (fun e' => Dp x e') (Dpd x e) e) (hcross : ∀ x e, 0 ≤ Dpd x e)
    (hDd : ∀ x e, HasDerivAt (fun e' => D x e') (Dd x e) e) (hshift : ∀ x e, 0 < Dd x e)
    (hdd : d' < d)
    (hm : ∀ p, (p - c) * D p d ≤ (pm - c) * D pm d)
    (hm' : ∀ p, (p - c) * D p d' ≤ (pm' - c) * D pm' d') : pm' ≤ pm := by
  -- the monopoly price is at least c
  have hc : c ≤ pm := by
    by_contra h
    push Not at h
    have := hm c
    simp only [sub_self, zero_mul] at this
    have : (pm - c) * D pm d < 0 := mul_neg_of_neg_of_pos (by linarith) hDpos
    linarith
  -- h(x) = D(x, d) − D(x, d') is positive and nondecreasing
  have hDpmono : ∀ x, Monotone (fun e => Dp x e) :=
    fun x => monotone_of_hasDerivAt_nonneg (hDpd x) (fun e => hcross x e)
  have hh : Monotone (fun x => D x d - D x d') := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun x => Dp x d - Dp x d')
      (fun x => (hDp x d).sub (hDp x d'))
    intro x
    simp only [Pi.zero_apply, sub_nonneg]
    exact hDpmono x hdd.le
  have hhpos : ∀ x, 0 < D x d - D x d' := by
    intro x
    have := strictMono_of_hasDerivAt_pos (hDd x) (hshift x) hdd
    linarith
  by_contra hlt
  push Not at hlt
  have h1 := hm' pm
  have h2 := hm pm'
  have key : (pm' - c) * (D pm' d - D pm' d') ≤ (pm - c) * (D pm d - D pm d') := by nlinarith
  have hmono := hh hlt.le
  simp only at hmono
  have : (pm - c) * (D pm d - D pm d') < (pm' - c) * (D pm' d - D pm' d') := by
    calc (pm - c) * (D pm d - D pm d') ≤ (pm - c) * (D pm' d - D pm' d') :=
          mul_le_mul_of_nonneg_left hmono (by linarith)
      _ < (pm' - c) * (D pm' d - D pm' d') :=
          mul_lt_mul_of_pos_right (by linarith) (hhpos pm')
  linarith

/-- An instance of the hypotheses of `review_exercise_4_i`: `D(p, d) = d − p` (so
`∂D/∂d = 1`, `∂²D/∂p∂d = 0`), `c = 0`, `d' = 1 < d = 2`, with monopoly prices `1/2` and `1`. -/
theorem review_exercise_4_i_instance : (1 / 2 : ℝ) ≤ 1 :=
  review_exercise_4_i (D := fun p e => e - p) (Dp := fun _ _ => -1) (Dpd := fun _ _ => 0)
    (Dd := fun _ _ => 1) (c := 0) (d := 2) (d' := 1) (by norm_num)
    (fun x e => by simpa using (hasDerivAt_id x).const_sub e)
    (fun x e => hasDerivAt_const e _) (fun _ _ => le_rfl)
    (fun x e => by simpa using (hasDerivAt_id e).sub_const x) (fun _ _ => one_pos)
    (by norm_num) (fun p => by nlinarith [sq_nonneg (p - 1)])
    (fun p => by nlinarith [sq_nonneg (p - 1 / 2)])

/-- **Review Exercise 4 (ii)** (Tirole, p. 462). For `D(p, d) = d(1 − p)` (`d > 0`),
`∂D/∂d = 1 − p > 0` on `p < 1` while `∂²D/∂p∂d = −1 < 0`: the sufficient condition fails, and
the monopoly price `(1 + c)/2` does not depend on `d`. -/
theorem review_exercise_4_ii {c d : ℝ} (hd : 0 < d) :
    (∀ p, (p - c) * (d * (1 - p)) ≤ ((1 + c) / 2 - c) * (d * (1 - (1 + c) / 2))) ∧
      HasDerivAt (fun p => d * (1 - p)) (-d) 0 ∧
      HasDerivAt (fun e => -e) (-1) d := by
  refine ⟨fun p => ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hd.le (sq_nonneg (p - (1 + c) / 2))]
  · have := ((hasDerivAt_id (0 : ℝ)).const_sub 1).const_mul d
    simpa using this
  · exact (hasDerivAt_id' d).neg

/-! ### Review Exercise 5 -/

/-- Two-period profit with linear demand `q = 1 − p`, marginal cost `c` in period 1 and
`c − λq₁` in period 2, discount factor `δ` (Tirole, Review Exercise 5, p. 462). -/
def reviewFiveProfit (c lam δ p₁ p₂ : ℝ) : ℝ :=
  (p₁ - c) * (1 - p₁) + δ * ((p₂ - (c - lam * (1 - p₁))) * (1 - p₂))

/-- **Review Exercise 5** (Tirole, p. 462). With `0 < λ`, `0 < δ ≤ 1`, `δλ² < 4` ("λ small")
and `c < 1`: the optimal outputs are `q₁ = (1 − c)(2 + δλ)/(4 − δλ²)` and
`q₂ = (1 − c + λq₁)/2` (prices `pᵢ = 1 − qᵢ`); in period 2 the Lerner index equals the inverse
elasticity `q₂/p₂` (with marginal cost `c − λq₁`), in period 1 it is below it
(`(p₁ − c)/p₁ < q₁/p₁`: the firm sells more to learn); and output grows,
`q₂ − q₁ = (1 − c)λ(1 − δ)/(4 − δλ²)`, which is positive iff `δ < 1` (with no discounting
output is constant, correction 6). -/
theorem review_exercise_5 {c lam δ : ℝ} (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsmall : δ * lam ^ 2 < 4) (hc : c < 1) :
    let q₁ := (1 - c) * (2 + δ * lam) / (4 - δ * lam ^ 2)
    let q₂ := (1 - c + lam * q₁) / 2
    (∀ p₁ p₂, reviewFiveProfit c lam δ p₁ p₂ ≤ reviewFiveProfit c lam δ (1 - q₁) (1 - q₂)) ∧
      ((1 - q₂) - (c - lam * q₁) = q₂) ∧ (1 - q₁ - c < q₁) ∧
      q₂ - q₁ = (1 - c) * lam * (1 - δ) / (4 - δ * lam ^ 2) ∧ (0 < q₂ - q₁ ↔ δ < 1) := by
  intro q₁ q₂
  have hden : 0 < 4 - δ * lam ^ 2 := by linarith
  have hq₁ : q₁ * (4 - δ * lam ^ 2) = (1 - c) * (2 + δ * lam) := by
    change (1 - c) * (2 + δ * lam) / (4 - δ * lam ^ 2) * (4 - δ * lam ^ 2) = _
    field_simp
  have hgrow : q₂ - q₁ = (1 - c) * lam * (1 - δ) / (4 - δ * lam ^ 2) := by
    change (1 - c + lam * q₁) / 2 - q₁ = _
    rw [eq_div_iff hden.ne']
    nlinarith
  refine ⟨fun p₁ p₂ => ?_, ?_, ?_, hgrow, ?_⟩
  · -- inner maximisation over p₂, then the concave quadratic in q₁ = 1 − p₁
    unfold reviewFiveProfit
    set x := 1 - p₁ with hx
    have hin : δ * ((p₂ - (c - lam * x)) * (1 - p₂)) ≤ δ * ((1 - c + lam * x) ^ 2 / 4) := by
      apply mul_le_mul_of_nonneg_left _ hδ0.le
      nlinarith [sq_nonneg (p₂ - (1 + c - lam * x) / 2)]
    have hp1 : p₁ = 1 - x := by rw [hx]; ring
    rw [hp1]
    have hopt2 : δ * ((1 - q₂ - (c - lam * (1 - (1 - q₁)))) * (1 - (1 - q₂))) =
        δ * ((1 - c + lam * q₁) ^ 2 / 4) := by
      change δ * ((1 - (1 - c + lam * q₁) / 2 - (c - lam * (1 - (1 - q₁)))) *
        (1 - (1 - (1 - c + lam * q₁) / 2))) = _
      ring
    rw [hopt2]
    clear_value q₂ q₁
    have e : ((1 - q₁ - c) * (1 - (1 - q₁)) + δ * ((1 - c + lam * q₁) ^ 2 / 4)) -
        ((1 - x - c) * (1 - (1 - x)) + δ * ((1 - c + lam * x) ^ 2 / 4)) =
        (4 - δ * lam ^ 2) / 4 * (x - q₁) ^ 2 := by
      linear_combination (-(q₁ - x) / 2) * hq₁
    have hsq : 0 ≤ (4 - δ * lam ^ 2) / 4 * (x - q₁) ^ 2 := by positivity
    linarith
  · change 1 - (1 - c + lam * q₁) / 2 - (c - lam * q₁) = (1 - c + lam * q₁) / 2
    ring
  · have : (1 - c) / 2 < q₁ := by
      change (1 - c) / 2 < (1 - c) * (2 + δ * lam) / (4 - δ * lam ^ 2)
      rw [div_lt_div_iff₀ (by norm_num) hden]
      have : 0 < 1 - c := by linarith
      nlinarith [mul_pos hδ0 hlam, mul_pos this (mul_pos hδ0 hlam)]
    linarith
  · rw [hgrow]
    have h1c : 0 < 1 - c := by linarith
    constructor
    · intro h
      by_contra hδ
      push Not at hδ
      have : δ = 1 := le_antisymm hδ1 hδ
      rw [this] at h
      simp at h
    · intro h
      apply div_pos _ hden
      exact mul_pos (mul_pos h1c hlam) (by linarith)

end TIO.Monopoly

set_option linter.style.longLine false
#print axioms TIO.Monopoly.priceProfit
#print axioms TIO.Monopoly.IsMonopolyPrice
#print axioms TIO.Monopoly.elasticity
#print axioms TIO.Monopoly.hasDerivAt_priceProfit
#print axioms TIO.Monopoly.eq_1_1_foc
#print axioms TIO.Monopoly.eq_1_1
#print axioms TIO.Monopoly.claim_1_1_1_1_a
#print axioms TIO.Monopoly.hasDerivAt_constElast
#print axioms TIO.Monopoly.elasticity_constElast
#print axioms TIO.Monopoly.claim_1_1_1_1_b
#print axioms TIO.Monopoly.claim_1_1_1_1_c
#print axioms TIO.Monopoly.claim_1_1_1_1_d
#print axioms TIO.Monopoly.claim_1_1_1_1_e
#print axioms TIO.Monopoly.eq_1_2_and_1_3
#print axioms TIO.Monopoly.eq_1_4
#print axioms TIO.Monopoly.costDiff_strictMonoOn
#print axioms TIO.Monopoly.claim_1_1_1_1_f
#print axioms TIO.Monopoly.claim_1_1_1_1_g
#print axioms TIO.Monopoly.footnote_1_3
#print axioms TIO.Monopoly.eq_1_5
#print axioms TIO.Monopoly.grossUtility
#print axioms TIO.Monopoly.totalSurplus
#print axioms TIO.Monopoly.consumerSurplus
#print axioms TIO.Monopoly.claim_1_1_1_2_a
#print axioms TIO.Monopoly.claim_1_1_1_2_b
#print axioms TIO.Monopoly.claim_1_3_a
#print axioms TIO.Monopoly.taxedProfit
#print axioms TIO.Monopoly.claim_1_1_1_3_a
#print axioms TIO.Monopoly.claim_1_1_1_3_b
#print axioms TIO.Monopoly.claim_1_1_1_3_b_instance
#print axioms TIO.Monopoly.footnote_1_6
#print axioms TIO.Monopoly.claim_1_1_1_4_a
#print axioms TIO.Monopoly.claim_1_1_1_4_b
#print axioms TIO.Monopoly.one_add_mul_sub_le_rpow_of_neg
#print axioms TIO.Monopoly.ceCS
#print axioms TIO.Monopoly.ceWelfare
#print axioms TIO.Monopoly.cePm
#print axioms TIO.Monopoly.ceK
#print axioms TIO.Monopoly.ceWL
#print axioms TIO.Monopoly.ceCS_eq
#print axioms TIO.Monopoly.exercise_1_1_i
#print axioms TIO.Monopoly.cePm_isMonopolyPrice
#print axioms TIO.Monopoly.ceK_lt_one
#print axioms TIO.Monopoly.exercise_1_1_ii
#print axioms TIO.Monopoly.ceLogK
#print axioms TIO.Monopoly.ceK_eq_exp
#print axioms TIO.Monopoly.log_ratio_gt
#print axioms TIO.Monopoly.hasDerivAt_ceLogK
#print axioms TIO.Monopoly.exercise_1_1_iii_ratio
#print axioms TIO.Monopoly.ceProfit
#print axioms TIO.Monopoly.exercise_1_1_iii_profit
#print axioms TIO.Monopoly.rpow_neg_nat
#print axioms TIO.Monopoly.exercise_1_1_iii_nonmonotone
#print axioms TIO.Monopoly.unitDemand
#print axioms TIO.Monopoly.unitWelfare
#print axioms TIO.Monopoly.exercise_1_2
#print axioms TIO.Monopoly.quantityProfit
#print axioms TIO.Monopoly.exercise_1_3_i_a
#print axioms TIO.Monopoly.exercise_1_3_i_b
#print axioms TIO.Monopoly.exercise_1_3_i_c
#print axioms TIO.Monopoly.exercise_1_4
#print axioms TIO.Monopoly.answer_1_4
#print axioms TIO.Monopoly.multiProfit
#print axioms TIO.Monopoly.hasDerivAt_revenue_update
#print axioms TIO.Monopoly.eq_1_6
#print axioms TIO.Monopoly.eq_1_6_separable
#print axioms TIO.Monopoly.crossElasticity
#print axioms TIO.Monopoly.claim_1_1_2_1_a
#print axioms TIO.Monopoly.lerner_sub_inverse_elasticity
#print axioms TIO.Monopoly.claim_1_1_2_1_b
#print axioms TIO.Monopoly.claim_1_1_2_1_c
#print axioms TIO.Monopoly.claim_1_1_2_1_b_instance
#print axioms TIO.Monopoly.exercise_1_5
#print axioms TIO.Monopoly.goodwillProfit
#print axioms TIO.Monopoly.claim_1_1_2_1_d
#print axioms TIO.Monopoly.claim_1_1_2_1_e
#print axioms TIO.Monopoly.concave_le_tangent
#print axioms TIO.Monopoly.peakProfit
#print axioms TIO.Monopoly.exercise_1_6_i
#print axioms TIO.Monopoly.exercise_1_6_i_mr
#print axioms TIO.Monopoly.exercise_1_6_i_lambda
#print axioms TIO.Monopoly.peakQProfit
#print axioms TIO.Monopoly.exercise_1_6_ii
#print axioms TIO.Monopoly.exercise_1_6_ii_ce
#print axioms TIO.Monopoly.exercise_1_6_ii_instance
#print axioms TIO.Monopoly.lbdProfit
#print axioms TIO.Monopoly.claim_1_1_2_2_a
#print axioms TIO.Monopoly.claim_1_1_2_2_b
#print axioms TIO.Monopoly.claim_1_1_2_2_c
#print axioms TIO.Monopoly.futureCost
#print axioms TIO.Monopoly.learning_U_bounds
#print axioms TIO.Monopoly.integrableOn_discount
#print axioms TIO.Monopoly.integrableOn_U_discount
#print axioms TIO.Monopoly.learning_ibp
#print axioms TIO.Monopoly.exercise_1_7_i
#print axioms TIO.Monopoly.futureCost_strictAnti
#print axioms TIO.Monopoly.exercise_1_7_ii
#print axioms TIO.Monopoly.exercise_1_7_ii_instance
#print axioms TIO.Monopoly.experience
#print axioms TIO.Monopoly.learningObjective
#print axioms TIO.Monopoly.costPrimitive
#print axioms TIO.Monopoly.discountedTail
#print axioms TIO.Monopoly.experience_hasDerivAt
#print axioms TIO.Monopoly.experience_continuous
#print axioms TIO.Monopoly.experience_ge
#print axioms TIO.Monopoly.experience_zero
#print axioms TIO.Monopoly.experience_add
#print axioms TIO.Monopoly.primitive_abs_le
#print axioms TIO.Monopoly.expw_integrable
#print axioms TIO.Monopoly.exp_neg_hasDerivAt
#print axioms TIO.Monopoly.exp_neg_tendsto
#print axioms TIO.Monopoly.costPrimitive_hasDerivAt
#print axioms TIO.Monopoly.costPrimitive_continuous
#print axioms TIO.Monopoly.costPrimitive_sub_le
#print axioms TIO.Monopoly.learning_revenue_deriv
#print axioms TIO.Monopoly.learning_cost_deriv
#print axioms TIO.Monopoly.learning_integrand_integrable
#print axioms TIO.Monopoly.learning_cost_ibp
#print axioms TIO.Monopoly.learning_objective_split
#print axioms TIO.Monopoly.learning_tail_integrable
#print axioms TIO.Monopoly.learning_tail_hasDerivAt
#print axioms TIO.Monopoly.learning_tail_ibp
#print axioms TIO.Monopoly.futureCost_eq_tail
#print axioms TIO.Monopoly.learning_gateaux
#print axioms TIO.Monopoly.exercise_1_7_i_necessity
#print axioms TIO.Monopoly.exercise_1_7_i_derivation
#print axioms TIO.Monopoly.exercise_1_7_i_necessity_instance
#print axioms TIO.Monopoly.sevenCount
#print axioms TIO.Monopoly.sevenCountNat
#print axioms TIO.Monopoly.sevenCount_eq_ceil
#print axioms TIO.Monopoly.sevenCountNat_bound
#print axioms TIO.Monopoly.claim_1_1_3_a
#print axioms TIO.Monopoly.claim_1_1_3_b
#print axioms TIO.Monopoly.footnote_1_17
#print axioms TIO.Monopoly.claim_1_1_3_c
#print axioms TIO.Monopoly.claim_1_3_b
#print axioms TIO.Monopoly.claim_1_3_c
#print axioms TIO.Monopoly.claim_1_3_d
#print axioms TIO.Monopoly.footnote_1_45
#print axioms TIO.Monopoly.claim_1_5_1_a
#print axioms TIO.Monopoly.recyclingProfit
#print axioms TIO.Monopoly.recyclingTerm
#print axioms TIO.Monopoly.recyclingValue
#print axioms TIO.Monopoly.IsOptimalRecyclingPath
#print axioms TIO.Monopoly.recycling_deviation
#print axioms TIO.Monopoly.recycling_one_date
#print axioms TIO.Monopoly.stationaryPath
#print axioms TIO.Monopoly.isOptimalRecyclingPath_instance
#print axioms TIO.Monopoly.eq_1_7
#print axioms TIO.Monopoly.claim_1_5_1_b
#print axioms TIO.Monopoly.claim_1_5_1_c
#print axioms TIO.Monopoly.leaseProfit
#print axioms TIO.Monopoly.claim_1_5_2_1_a
#print axioms TIO.Monopoly.claim_1_5_2_1_b
#print axioms TIO.Monopoly.claim_1_5_2_1_c
#print axioms TIO.Monopoly.sellProfit
#print axioms TIO.Monopoly.claim_1_5_2_1_d
#print axioms TIO.Monopoly.claim_1_5_2_2_a
#print axioms TIO.Monopoly.claim_1_5_2_2_b
#print axioms TIO.Monopoly.buyFirst
#print axioms TIO.Monopoly.claim_1_5_2_3_a
#print axioms TIO.Monopoly.claim_1_5_2_3_b
#print axioms TIO.Monopoly.claim_1_5_2_3_c
#print axioms TIO.Monopoly.claim_1_5_2_3_d
#print axioms TIO.Monopoly.obsCommitProfit
#print axioms TIO.Monopoly.exercise_1_10_i
#print axioms TIO.Monopoly.exercise_1_10_envelope
#print axioms TIO.Monopoly.exercise_1_10_ii
#print axioms TIO.Monopoly.exercise_1_10_ii_lower
#print axioms TIO.Monopoly.exercise_1_8_i
#print axioms TIO.Monopoly.coaseStep
#print axioms TIO.Monopoly.exercise_1_8_ii_suff
#print axioms TIO.Monopoly.exercise_1_8_ii_nec
#print axioms TIO.Monopoly.exercise_1_8_iii
#print axioms TIO.Monopoly.exercise_1_8_iv
#print axioms TIO.Monopoly.exercise_1_8_iv_limit
#print axioms TIO.Monopoly.exercise_1_9_i
#print axioms TIO.Monopoly.commitCutoff
#print axioms TIO.Monopoly.commitPartial
#print axioms TIO.Monopoly.commitPartial_eq
#print axioms TIO.Monopoly.exercise_1_9_iii
#print axioms TIO.Monopoly.exercise_1_9_ii
#print axioms TIO.Monopoly.exercise_1_9_ii_first
#print axioms TIO.Monopoly.exercise_1_9_ii_unique
#print axioms TIO.Monopoly.IsCoaseEquilibrium
#print axioms TIO.Monopoly.IsCoaseEquilibrium.mk
#print axioms TIO.Monopoly.IsCoaseEquilibrium.F_mono
#print axioms TIO.Monopoly.IsCoaseEquilibrium.F_nonneg
#print axioms TIO.Monopoly.IsCoaseEquilibrium.F_le_one
#print axioms TIO.Monopoly.IsCoaseEquilibrium.bellman
#print axioms TIO.Monopoly.IsCoaseEquilibrium.path
#print axioms TIO.Monopoly.IsCoaseEquilibrium.next
#print axioms TIO.Monopoly.IsCoaseEquilibrium.indiff
#print axioms TIO.Monopoly.IsCoaseEquilibrium.b_anti
#print axioms TIO.Monopoly.IsCoaseEquilibrium.W_mono
#print axioms TIO.Monopoly.IsCoaseEquilibrium.p_nonneg
#print axioms TIO.Monopoly.IsCoaseEquilibrium.b_le
#print axioms TIO.Monopoly.IsCoaseEquilibrium.β_ge
#print axioms TIO.Monopoly.eq_A2
#print axioms TIO.Monopoly.eq_A2_iff_A3
#print axioms TIO.Monopoly.eq_A5
#print axioms TIO.Monopoly.eq_A6
#print axioms TIO.Monopoly.eq_A7
#print axioms TIO.Monopoly.eq_A7_iff_A8
#print axioms TIO.Monopoly.eq_A9
#print axioms TIO.Monopoly.sum_sub_two
#print axioms TIO.Monopoly.eq_A1
#print axioms TIO.Monopoly.claim_1_app_a
#print axioms TIO.Monopoly.discount_bounds
#print axioms TIO.Monopoly.claim_1_app_b
#print axioms TIO.Monopoly.IsGapCase
#print axioms TIO.Monopoly.IsGapCase.mk
#print axioms TIO.Monopoly.IsGapCase.L_pos
#print axioms TIO.Monopoly.IsGapCase.φ_pos
#print axioms TIO.Monopoly.IsGapCase.F_low
#print axioms TIO.Monopoly.IsGapCase.density
#print axioms TIO.Monopoly.IsGapCase.accept_low
#print axioms TIO.Monopoly.IsGapCase.W_nonneg
#print axioms TIO.Monopoly.IsGapCase.W_zero
#print axioms TIO.Monopoly.IsGapCase.β_mono
#print axioms TIO.Monopoly.gap_W_ge
#print axioms TIO.Monopoly.coase_price_anti
#print axioms TIO.Monopoly.coase_price_iter
#print axioms TIO.Monopoly.gap_price_bound
#print axioms TIO.Monopoly.claim_1_app_d
#print axioms TIO.Monopoly.coase_conjecture
#print axioms TIO.Monopoly.claim_1_app_c
#print axioms TIO.Monopoly.clamp01
#print axioms TIO.Monopoly.clamp01_mono
#print axioms TIO.Monopoly.clamp01_nonneg
#print axioms TIO.Monopoly.clamp01_le_one
#print axioms TIO.Monopoly.clamp01_of_mem
#print axioms TIO.Monopoly.clamp01_of_le_zero
#print axioms TIO.Monopoly.clamp01_of_one_le
#print axioms TIO.Monopoly.coaseEq_linear
#print axioms TIO.Monopoly.claim_1_app_e
#print axioms TIO.Monopoly.gapBeta
#print axioms TIO.Monopoly.coaseEq_gap
#print axioms TIO.Monopoly.coaseEq_gap_price
#print axioms TIO.Monopoly.concave_max_of_hasDerivAt_zero
#print axioms TIO.Monopoly.strictConcave_max_of_hasDerivAt_zero
#print axioms TIO.Monopoly.taxedProfit_deriv_zero
#print axioms TIO.Monopoly.claim_1_1_1_3_b_suff
#print axioms TIO.Monopoly.claim_1_1_1_3_b_iff
#print axioms TIO.Monopoly.claim_1_1_1_3_b_unique
#print axioms TIO.Monopoly.claim_1_1_1_3_b_suff_instance
#print axioms TIO.Monopoly.commitPartialD
#print axioms TIO.Monopoly.commitPartialD_eq
#print axioms TIO.Monopoly.exercise_1_9_no_haggling
#print axioms TIO.Monopoly.exercise_1_9_no_haggling_instance
#print axioms TIO.Monopoly.claim_1_app_prices_vanish
#print axioms TIO.Monopoly.ngF
#print axioms TIO.Monopoly.ngBeta
#print axioms TIO.Monopoly.ngPrice
#print axioms TIO.Monopoly.ngCut
#print axioms TIO.Monopoly.ngW
#print axioms TIO.Monopoly.ngF_low
#print axioms TIO.Monopoly.ngF_mid
#print axioms TIO.Monopoly.ngF_high
#print axioms TIO.Monopoly.ngF_le_half
#print axioms TIO.Monopoly.ngPrice_of_lt
#print axioms TIO.Monopoly.ngPrice_of_ge
#print axioms TIO.Monopoly.coaseEq_nogap_slow
#print axioms TIO.Monopoly.claim_1_app_nogap_counterexample
#print axioms TIO.Monopoly.naLesseeValue
#print axioms TIO.Monopoly.naLesseeRent
#print axioms TIO.Monopoly.naFirstRent
#print axioms TIO.Monopoly.naLeaseProfit
#print axioms TIO.Monopoly.naLeaseSurplus
#print axioms TIO.Monopoly.naWaitSurplus
#print axioms TIO.Monopoly.naLease_lessee_opt
#print axioms TIO.Monopoly.naLease_newcomer_opt
#print axioms TIO.Monopoly.naLease_cutoff
#print axioms TIO.Monopoly.naLeaseProfit_eq_sell
#print axioms TIO.Monopoly.footnote_1_38
#print axioms TIO.Monopoly.review_exercise_3_i
#print axioms TIO.Monopoly.linWelfare
#print axioms TIO.Monopoly.linCS_eq
#print axioms TIO.Monopoly.review_exercise_3_ii
#print axioms TIO.Monopoly.review_exercise_4_i
#print axioms TIO.Monopoly.review_exercise_4_i_instance
#print axioms TIO.Monopoly.review_exercise_4_ii
#print axioms TIO.Monopoly.reviewFiveProfit
#print axioms TIO.Monopoly.review_exercise_5
