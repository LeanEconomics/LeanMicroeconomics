import TIOShortRunPriceCompetition.BertrandParadox
import TIOShortRunPriceCompetition.CournotOligopoly
import TIOMonopoly.Pricing
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import TIOShortRunPriceCompetition.RationingRules
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Topology.Order.Compact
import MWGMarketPower.FolkTheorem
import MWGMarketPower.RepeatedBertrand2
import MWGMarketPower.FiniteRepeatedBertrand
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Ring.GeomSum
import MWGMarketPower.RepeatedBertrandExercises
import MWGMarketPower.BertrandCosts
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.CDF
import MWGMarketPower.Bertrand
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import MWGMarketPower.CournotFolk
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Conventional wisdom and static approaches (Tirole, Ch 6 intro, §6.1, §6.2, pp. 239-245)

The opening of Tirole's Chapter 6, *Dynamic Price Competition and Tacit Collusion*.

* §6.1.1 (p. 240): the industry profit `Π(p) = (p − c)D(p)`, the monopoly price `pᵐ`, and the
  kinked conjecture "the rival stays at `pᵐ` if I raise my price, matches if I cut it". Under it
  no deviation from `pᵐ` pays (`claim_6_1_a`). The perceived profit is the Bertrand profit
  (5.1) of Chapter 5 (`mbProfit`) evaluated at the conjectured reaction.
* §6.1.2 (p. 241): a price cut that is never observed is as if prices were simultaneous, and the
  Bertrand paradox applies (`claim_6_1_b`, a bridge to `claim_5_1_c`).
* §6.1.3 (p. 242): a lower marginal cost implies a lower monopoly price (`claim_6_1_c`, a bridge
  to Tirole Ch 1, `claim_1_1_1_1_g`, for linear costs).
* §6.2.1 (pp. 243-244): the kinked demand curve with a focal price `pᶠ`: the conjectured reaction
  `R(p) = min(p, pᶠ)` (Figure 6.1, `figure_6_1`), the perceived demand (Figure 6.2,
  `figure_6_2`), the optimal price and the continuum of "equilibria" `c ≤ pᶠ ≤ pᵐ`
  (`claim_6_2_a`, with an `iff`), and the asymmetric response to cost changes (`claim_6_2_b`,
  `claim_6_2_b_down`).
* §6.2.2 and footnote 11 (p. 244): conjectural variations. The first-order conditions are proved
  as derivative computations of the stated objectives (`footnote_6_11`,
  `footnote_6_11_quantity`), with the Cournot (`R₂' = 0`), competitive (`R₂' = −1`) and
  collusive cases.

The single-peakedness hypothesis of §6.2.1 is the structure `SaSinglePeaked`, with the proved
example `D(p) = e^{−p}`, `pᵐ = c + 1` (`saSinglePeaked_exp`).

Departures (docs/corrections.md): the "equilibrium" range "between `c` and `pᵐ`" is read as
`c ≤ pᶠ ≤ pᵐ` and proved to be exactly the equilibrium set when `c ≤ pᵐ`; "the price remains at
`pᵐ(c)`" after a cost increase needs `c' ≤ pᵐ(c)` (counterexample otherwise); "collusive outcome
for positive conjectural variations" is pinned down as: in the symmetric duopoly the symmetric
conjectural-variation first-order condition coincides with the joint-profit one iff `v = 1`.
-/

namespace TIO.DynamicPriceCompetition

open MWG.MarketPower TIO.ShortRunPriceCompetition TIO.Monopoly

/-! ### §6.1.1 Collusion and the kinked conjecture (p. 240) -/

/-- The industry profit `Π(p) = (p − c)D(p)` when the lowest price charged is `p`
(Tirole, §6.1.1, p. 240). -/
def saIndustryProfit (D : ℝ → ℝ) (c p : ℝ) : ℝ := (p - c) * D p

/-- `pm` is a monopoly price: it maximises the industry profit `(p − c)D(p)` over all prices
(Tirole, §6.1.1, p. 240). -/
def IsSaMonopolyPrice (D : ℝ → ℝ) (c pm : ℝ) : Prop :=
  ∀ p, saIndustryProfit D c p ≤ saIndustryProfit D c pm

/-- The kinked conjecture about the rival's reaction (Tirole, §6.1.1, p. 240, and §6.2.1,
p. 243): the rival stays at the focal price `pf` if the firm charges more and matches a price at
or below `pf`. -/
noncomputable def saKinkedReaction (pf p : ℝ) : ℝ := min p pf

/-- The profit a firm perceives from the price `p` under the kinked conjecture: the Bertrand
profit (5.1) of Chapter 5 against the conjectured reaction. -/
noncomputable def saPerceivedProfit (D : ℝ → ℝ) (c pf p : ℝ) : ℝ :=
  mbProfit D c p (saKinkedReaction pf p)

theorem saPerceivedProfit_of_le {D : ℝ → ℝ} {c pf p : ℝ} (h : p ≤ pf) :
    saPerceivedProfit D c pf p = saIndustryProfit D c p / 2 := by
  unfold saPerceivedProfit saKinkedReaction
  rw [min_eq_left h, mbProfit_self]
  rfl

theorem saPerceivedProfit_of_gt {D : ℝ → ℝ} {c pf p : ℝ} (h : pf < p) :
    saPerceivedProfit D c pf p = 0 := by
  unfold saPerceivedProfit saKinkedReaction
  rw [min_eq_right h.le, mbProfit_of_gt D h]

theorem saIndustryProfit_self (D : ℝ → ℝ) (c : ℝ) : saIndustryProfit D c c = 0 := by
  simp [saIndustryProfit]

/-- The monopoly profit is nonnegative: `Πᵐ ≥ Π(c) = 0`. -/
theorem IsSaMonopolyPrice.profit_nonneg {D : ℝ → ℝ} {c pm : ℝ} (h : IsSaMonopolyPrice D c pm) :
    0 ≤ saIndustryProfit D c pm := by
  have := h c
  rwa [saIndustryProfit_self] at this

/-- **Claim** (Tirole, §6.1.1, p. 240). Under the kinked conjecture (the rival stays at `pᵐ` if
the firm raises its price, matches a cut), deviating from the monopoly price is not profitable:
a price increase gives zero profit, a cut to `p ≤ pᵐ` gives `Π(p)/2 ≤ Πᵐ/2`, and so no price
beats `pᵐ`, which yields `Πᵐ/2`. -/
theorem claim_6_1_a {D : ℝ → ℝ} {c pm : ℝ} (hpm : IsSaMonopolyPrice D c pm) :
    saPerceivedProfit D c pm pm = saIndustryProfit D c pm / 2 ∧
      (∀ p, pm < p → saPerceivedProfit D c pm p = 0) ∧
      (∀ p, p ≤ pm → saPerceivedProfit D c pm p = saIndustryProfit D c p / 2 ∧
        saIndustryProfit D c p / 2 ≤ saIndustryProfit D c pm / 2) ∧
      ∀ p, saPerceivedProfit D c pm p ≤ saPerceivedProfit D c pm pm := by
  have hm : saPerceivedProfit D c pm pm = saIndustryProfit D c pm / 2 :=
    saPerceivedProfit_of_le le_rfl
  have h0 := hpm.profit_nonneg
  refine ⟨hm, fun p hp => saPerceivedProfit_of_gt hp,
    fun p hp => ⟨saPerceivedProfit_of_le hp, by linarith [hpm p]⟩, fun p => ?_⟩
  rw [hm]
  rcases le_or_gt p pm with hp | hp
  · rw [saPerceivedProfit_of_le hp]
    linarith [hpm p]
  · rw [saPerceivedProfit_of_gt hp]
    linarith

/-! ### §6.1.2-§6.1.3 Back-references (pp. 241-242) -/

/-- **Claim** (Tirole, §6.1.2, p. 241). If a price cut is never observed, everything is as if
firms chose prices simultaneously, and (Chapter 5) absent capacity constraints firms charge
marginal cost and make no profit: the Bertrand paradox `claim_5_1_c`. -/
theorem claim_6_1_b {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c : ℝ} (hDc : 0 < D c) :
    IsBertrandEqm D c c c c ∧ (∀ p₁ p₂, IsBertrandEqm D c c p₁ p₂ → p₁ = c ∧ p₂ = c) ∧
      mbProfit D c c c = 0 :=
  claim_5_1_c hT hDc

/-- Bridge to Tirole Ch 1: with a linear cost `C(q) = cq`, `c > 0`, Ch 1's monopoly price (a
maximiser over `p > 0`) is a positive maximiser of `(p − c)D(p)` over all prices. -/
theorem sa_isMonopolyPrice_iff {D : ℝ → ℝ} {c pm : ℝ} (hc : 0 < c) (hD : ∀ p, 0 ≤ D p) :
    IsMonopolyPrice D (fun q => c * q) pm ↔ 0 < pm ∧ IsSaMonopolyPrice D c pm := by
  have hpp : ∀ p, priceProfit D (fun q => c * q) p = saIndustryProfit D c p := fun p => by
    simp only [priceProfit, saIndustryProfit]
    ring
  constructor
  · rintro ⟨hpm, hmax⟩
    refine ⟨hpm, fun p => ?_⟩
    rcases le_or_gt p 0 with hp | hp
    · have h1 := hmax c hc
      rw [hpp, hpp, saIndustryProfit_self] at h1
      have h2 : saIndustryProfit D c p ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (hD p)
      linarith
    · have := hmax p hp
      rwa [hpp, hpp] at this
  · rintro ⟨hpm, hmax⟩
    refine ⟨hpm, fun p _ => ?_⟩
    rw [hpp, hpp]
    exact hmax p

/-- **Claim** (Tirole, §6.1.3, p. 242, citing Chapter 1). A low marginal cost implies a low
monopoly price: with linear costs `c₁ < c₂` and demand nonnegative and strictly decreasing on
`(0, ∞)`, `pᵐ(c₁) ≤ pᵐ(c₂)` (Tirole Ch 1, `claim_1_1_1_1_g`). -/
theorem claim_6_1_c {D : ℝ → ℝ} {c₁ c₂ p₁ p₂ : ℝ} (hc : c₁ < c₂)
    (hD : ∀ p, 0 < p → 0 ≤ D p) (hdec : StrictAntiOn D (Set.Ioi 0))
    (h₁ : IsMonopolyPrice D (fun q => c₁ * q) p₁) (h₂ : IsMonopolyPrice D (fun q => c₂ * q) p₂) :
    p₁ ≤ p₂ := by
  have hlin : ∀ (k q : ℝ), HasDerivAt (fun x => k * x) k q := fun k q => by
    simpa using (hasDerivAt_id q).const_mul k
  exact claim_1_1_1_1_g (C₁' := fun _ => c₁) (C₂' := fun _ => c₂)
    (continuous_const.mul continuous_id).continuousOn
    (continuous_const.mul continuous_id).continuousOn
    (fun q _ => hlin c₁ q) (fun q _ => hlin c₂ q) (fun _ _ => hc) hD hdec h₁ h₂

/-! ### §6.2.1 The kinked demand curve (pp. 243-244) -/

/-- **Figure 6.1** (Tirole, §6.2.1, p. 243). The reaction function for the kinked demand curve:
the rival matches (45° line) a price `pᵢ ≤ pᶠ` and stays at `pᶠ` above it. -/
theorem figure_6_1 (pf p : ℝ) :
    (p ≤ pf → saKinkedReaction pf p = p) ∧ (pf < p → saKinkedReaction pf p = pf) :=
  ⟨fun h => min_eq_left h, fun h => min_eq_right h.le⟩

/-- **Figure 6.2** (Tirole, §6.2.1, p. 243). The perceived (residual) demand of a firm under the
kinked conjecture is zero above the focal price and `D(p)/2` at `p ≤ pᶠ`. -/
theorem figure_6_2 (D : ℝ → ℝ) (pf p : ℝ) :
    tieDemand D p (saKinkedReaction pf p) = if p ≤ pf then D p / 2 else 0 := by
  unfold tieDemand saKinkedReaction
  rcases le_or_gt p pf with h | h
  · simp [h]
  · simp [min_eq_right h.le, h.not_ge, h.not_gt, h.ne']

/-- Tirole's single-peakedness assumption (§6.2.1, pp. 243-244): the industry profit
`(p − c)D(p)` is increasing to the left of `pᵐ` and decreasing to its right. -/
structure SaSinglePeaked (D : ℝ → ℝ) (c pm : ℝ) : Prop where
  mono : StrictMonoOn (saIndustryProfit D c) (Set.Iic pm)
  anti : StrictAntiOn (saIndustryProfit D c) (Set.Ici pm)

/-- The peak of a single-peaked industry profit is the monopoly price. -/
theorem SaSinglePeaked.isMonopolyPrice {D : ℝ → ℝ} {c pm : ℝ} (h : SaSinglePeaked D c pm) :
    IsSaMonopolyPrice D c pm := fun p => by
  rcases le_total p pm with hp | hp
  · exact h.mono.monotoneOn hp (Set.mem_Iic.2 le_rfl) hp
  · exact h.anti.antitoneOn (Set.mem_Ici.2 le_rfl) hp hp

/-- Both firms charging the focal price `pf` is an "equilibrium" under the kinked conjectures
(Tirole, §6.2.1, p. 244): `pf` maximises each firm's perceived profit. The two firms are
symmetric, so one condition covers both. -/
def IsSaKinkedEqm (D : ℝ → ℝ) (c pf : ℝ) : Prop :=
  ∀ p, saPerceivedProfit D c pf p ≤ saPerceivedProfit D c pf pf

/-- **Claim** (Tirole, §6.2.1, pp. 243-244). With `(p − c)D(p)` increasing left of `pᵐ` and
decreasing right of it, a firm maximising `(p − c)D(p)/2` subject to `p ≤ pᶠ` chooses
(i) `pᶠ` if `c ≤ pᶠ ≤ pᵐ`, (ii) `pᵐ` if `pᶠ > pᵐ`, where `pᶠ` is strictly worse; hence
(iii) when `c ≤ pᵐ`, both charging `pᶠ` is an equilibrium iff `c ≤ pᶠ ≤ pᵐ`. -/
theorem claim_6_2_a {D : ℝ → ℝ} {c pm : ℝ} (hsp : SaSinglePeaked D c pm) :
    (∀ pf, c ≤ pf → pf ≤ pm → ∀ p, saPerceivedProfit D c pf p ≤ saPerceivedProfit D c pf pf) ∧
      (∀ pf, pm < pf → (∀ p, saPerceivedProfit D c pf p ≤ saPerceivedProfit D c pf pm) ∧
        saPerceivedProfit D c pf pf < saPerceivedProfit D c pf pm) ∧
      (c ≤ pm → ∀ pf, IsSaKinkedEqm D c pf ↔ c ≤ pf ∧ pf ≤ pm) := by
  have hM := hsp.isMonopolyPrice
  have h0 := hM.profit_nonneg
  have part1 : ∀ pf, c ≤ pf → pf ≤ pm →
      ∀ p, saPerceivedProfit D c pf p ≤ saPerceivedProfit D c pf pf := by
    intro pf hc hpf p
    rw [saPerceivedProfit_of_le le_rfl]
    rcases le_or_gt p pf with hp | hp
    · rw [saPerceivedProfit_of_le hp]
      have := hsp.mono.monotoneOn (Set.mem_Iic.2 (hp.trans hpf)) (Set.mem_Iic.2 hpf) hp
      linarith
    · rw [saPerceivedProfit_of_gt hp]
      have := hsp.mono.monotoneOn (Set.mem_Iic.2 (hc.trans hpf)) (Set.mem_Iic.2 hpf) hc
      rw [saIndustryProfit_self] at this
      linarith
  have part2 : ∀ pf, pm < pf → (∀ p, saPerceivedProfit D c pf p ≤ saPerceivedProfit D c pf pm) ∧
      saPerceivedProfit D c pf pf < saPerceivedProfit D c pf pm := by
    intro pf hpf
    rw [saPerceivedProfit_of_le hpf.le]
    refine ⟨fun p => ?_, ?_⟩
    · rcases le_or_gt p pf with hp | hp
      · rw [saPerceivedProfit_of_le hp]
        linarith [hM p]
      · rw [saPerceivedProfit_of_gt hp]
        linarith
    · rw [saPerceivedProfit_of_le le_rfl]
      have := hsp.anti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hpf.le) hpf
      linarith
  refine ⟨part1, part2, fun hcm pf => ⟨fun h => ?_, fun h => part1 pf h.1 h.2⟩⟩
  have hle : pf ≤ pm := by
    by_contra hcon
    have := (part2 pf (lt_of_not_ge hcon)).2
    linarith [h pm]
  refine ⟨?_, hle⟩
  by_contra hcon
  have hlt : pf < c := lt_of_not_ge hcon
  have hneg := hsp.mono (Set.mem_Iic.2 hle) (Set.mem_Iic.2 hcm) hlt
  rw [saIndustryProfit_self] at hneg
  have := h (pf + 1)
  rw [saPerceivedProfit_of_gt (by linarith), saPerceivedProfit_of_le le_rfl] at this
  linarith

/-- The exponential demand `D(p) = e^{−p}`. -/
noncomputable def saExpDemand (p : ℝ) : ℝ := Real.exp (-p)

theorem saExpDemand_hasDerivAt (c x : ℝ) :
    HasDerivAt (saIndustryProfit saExpDemand c) ((c + 1 - x) * Real.exp (-x)) x := by
  have h1 : HasDerivAt (fun p => p - c) 1 x := (hasDerivAt_id x).sub_const c
  have h2 : HasDerivAt (fun p => Real.exp (-p)) (Real.exp (-x) * (-1)) x :=
    (hasDerivAt_neg x).exp
  change HasDerivAt (fun p => (p - c) * Real.exp (-p)) _ x
  exact (h1.mul h2).congr_deriv (by ring)

/-- **Instance** of `SaSinglePeaked`: with `D(p) = e^{−p}` the industry profit `(p − c)e^{−p}`
is single-peaked at `pᵐ = c + 1`. -/
theorem saSinglePeaked_exp (c : ℝ) : SaSinglePeaked saExpDemand c (c + 1) := by
  have hcont : Continuous (saIndustryProfit saExpDemand c) :=
    continuous_iff_continuousAt.2 fun x => (saExpDemand_hasDerivAt c x).continuousAt
  constructor
  · refine strictMonoOn_of_deriv_pos (convex_Iic _) hcont.continuousOn fun x hx => ?_
    rw [interior_Iic] at hx
    rw [(saExpDemand_hasDerivAt c x).deriv]
    exact mul_pos (by linarith [Set.mem_Iio.1 hx]) (Real.exp_pos _)
  · refine strictAntiOn_of_deriv_neg (convex_Ici _) hcont.continuousOn fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(saExpDemand_hasDerivAt c x).deriv]
    exact mul_neg_of_neg_of_pos (by linarith [Set.mem_Ioi.1 hx]) (Real.exp_pos _)

theorem saExpDemand_pos (p : ℝ) : 0 < saExpDemand p := Real.exp_pos _

theorem saExpDemand_strictAnti : StrictAntiOn saExpDemand (Set.Ioi 0) :=
  fun _ _ _ _ h => Real.exp_lt_exp.2 (neg_lt_neg h)

/-- **Instance** of `claim_6_2_a`: with `D(p) = e^{−p}` and `c = 1` (so `pᵐ = 2`), both firms
charging `pᶠ` is an equilibrium exactly for `1 ≤ pᶠ ≤ 2`. -/
theorem claim_6_2_a_instance (pf : ℝ) : IsSaKinkedEqm saExpDemand 1 pf ↔ 1 ≤ pf ∧ pf ≤ 2 := by
  have := (claim_6_2_a (saSinglePeaked_exp 1)).2.2 (by norm_num) pf
  norm_num at this
  exact this

/-- A positive single-peaked monopoly price: if demand is nonnegative and strictly decreasing on
`(0, ∞)` and `c > 0`, the monopoly price is positive. -/
theorem sa_monopolyPrice_pos {D : ℝ → ℝ} {c pm : ℝ} (hc : 0 < c) (hD : ∀ p, 0 ≤ D p)
    (hdec : StrictAntiOn D (Set.Ioi 0)) (h : IsSaMonopolyPrice D c pm) : 0 < pm := by
  by_contra hcon
  have hpm : pm ≤ 0 := le_of_not_gt hcon
  have hpos : 0 < D (c + 1) := lt_of_le_of_lt (hD (c + 2))
    (hdec (Set.mem_Ioi.2 (by linarith)) (Set.mem_Ioi.2 (by linarith)) (by linarith))
  have h1 := h (c + 1)
  have h2 : saIndustryProfit D c pm ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (hD pm)
  simp only [saIndustryProfit] at h1 h2
  nlinarith

/-- **Claim** (Tirole, §6.2.1, p. 244). Upward rigidity: let the focal price be `pᵐ(c)` and let
the cost rise to `c' > c`. Then `pᵐ(c) ≤ pᵐ(c')` (Chapter 1), so, as long as `c' ≤ pᵐ(c)`,
both firms charging `pᵐ(c)` remains an equilibrium: the price stays at `pᵐ(c)`. -/
theorem claim_6_2_b {D : ℝ → ℝ} {c c' pm pm' : ℝ} (hc0 : 0 < c) (hcc : c < c')
    (hD : ∀ p, 0 ≤ D p) (hdec : StrictAntiOn D (Set.Ioi 0)) (hsp : SaSinglePeaked D c pm)
    (hsp' : SaSinglePeaked D c' pm') (hpm : c' ≤ pm) : pm ≤ pm' ∧ IsSaKinkedEqm D c' pm := by
  have hM := hsp.isMonopolyPrice
  have hM' := hsp'.isMonopolyPrice
  have hp0 : 0 < pm := by linarith
  have hp0' := sa_monopolyPrice_pos (by linarith) hD hdec hM'
  have h1 := (sa_isMonopolyPrice_iff hc0 hD).2 ⟨hp0, hM⟩
  have h2 := (sa_isMonopolyPrice_iff (by linarith) hD).2 ⟨hp0', hM'⟩
  have hle := claim_6_1_c hcc (fun p _ => hD p) hdec h1 h2
  exact ⟨hle, (claim_6_2_a hsp').1 pm hpm hle⟩

/-- **Claim** (Tirole, §6.2.1, p. 244). No downward rigidity: if the cost falls to `c''` with
`pᵐ(c'') < pᵐ(c)`, then `pᵐ(c)` is no longer an equilibrium focal price, and the new monopoly
price `pᵐ(c'')` is one (when `c'' ≤ pᵐ(c'')`). -/
theorem claim_6_2_b_down {D : ℝ → ℝ} {c'' pm pm'' : ℝ} (hsp : SaSinglePeaked D c'' pm'')
    (hlt : pm'' < pm) (hc : c'' ≤ pm'') :
    ¬ IsSaKinkedEqm D c'' pm ∧ IsSaKinkedEqm D c'' pm'' := by
  have h := (claim_6_2_a hsp).2.2 hc
  refine ⟨fun hh => ?_, (h pm'').2 ⟨hc, le_rfl⟩⟩
  have := ((h pm).1 hh).2
  linarith

/-- **Instance** of `claim_6_2_b` and `claim_6_2_b_down`: with `D(p) = e^{−p}`, `c = 1`
(`pᵐ(c) = 2`), a rise to `c' = 3/2` (`pᵐ(c') = 5/2`) keeps the price at 2, while a fall to
`c'' = 1/2` (`pᵐ(c'') = 3/2`) moves it to `3/2`. -/
theorem claim_6_2_b_instance :
    ((2 : ℝ) ≤ 5 / 2 ∧ IsSaKinkedEqm saExpDemand (3 / 2) 2) ∧
      (¬ IsSaKinkedEqm saExpDemand (1 / 2) 2 ∧ IsSaKinkedEqm saExpDemand (1 / 2) (3 / 2)) := by
  have hsp := saSinglePeaked_exp 1
  have hsp' := saSinglePeaked_exp (3 / 2)
  have hsp'' := saSinglePeaked_exp (1 / 2)
  norm_num at hsp hsp' hsp''
  exact ⟨claim_6_2_b (by norm_num) (by norm_num) (fun p => (saExpDemand_pos p).le)
    saExpDemand_strictAnti hsp hsp' (by norm_num),
    claim_6_2_b_down hsp'' (by norm_num) (by norm_num)⟩

/-- **Claim, correction** (Tirole, §6.2.1, p. 244). "The price remains at `pᵐ(c)`" after a cost
increase needs `c' ≤ pᵐ(c)`: with `D(p) = e^{−p}`, `c = 1` (`pᵐ(c) = 2`) and `c' = 3 > 2`,
charging `2` is no longer an equilibrium (it is below cost). -/
theorem claim_6_2_b_large_increase : ¬ IsSaKinkedEqm saExpDemand 3 2 := by
  have h := (claim_6_2_a (saSinglePeaked_exp 3)).2.2 (by norm_num) 2
  intro hh
  have := h.1 hh
  norm_num at this

/-! ### §6.2.2 Conjectural variations and footnote 11 (p. 244) -/

/-- The conjectural-variations objective of firm 1 (Tirole, §6.2.2, p. 244): firm 1 believes
firm 2 reacts by `R₂(p₁)` and maximises `Π¹(p₁, R₂(p₁))`. -/
def saCVObjective (prof : ℝ × ℝ → ℝ) (R : ℝ → ℝ) (p : ℝ) : ℝ := prof (p, R p)

/-- **Footnote 11** (Tirole, p. 244). If `Π¹` and `R₂` are differentiable, the objective
`Π¹(p₁, R₂(p₁))` has derivative `Π¹₁ + Π¹₂ R₂'`, where `Π¹₁ = Π¹'(1, 0)` and `Π¹₂ = Π¹'(0, 1)` are
the partial derivatives; at an (interior, local) maximiser, `Π¹₁ + Π¹₂ R₂' = 0`. -/
theorem footnote_6_11 {F : ℝ × ℝ → ℝ} {F' : ℝ × ℝ →L[ℝ] ℝ} {R : ℝ → ℝ} {r p₁ : ℝ}
    (hF : HasFDerivAt F F' (p₁, R p₁)) (hR : HasDerivAt R r p₁) :
    HasDerivAt (fun p => F (p, R p₁)) (F' (1, 0)) p₁ ∧
      HasDerivAt (fun q => F (p₁, q)) (F' (0, 1)) (R p₁) ∧
      HasDerivAt (saCVObjective F R) (F' (1, 0) + F' (0, 1) * r) p₁ ∧
      (IsLocalMax (saCVObjective F R) p₁ → F' (1, 0) + F' (0, 1) * r = 0) := by
  have hsplit : F' (1, r) = F' (1, 0) + F' (0, 1) * r := by
    have : ((1 : ℝ), r) = (1, 0) + r • (0, 1) := by ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]
    ring
  have hg : HasDerivAt (saCVObjective F R) (F' (1, 0) + F' (0, 1) * r) p₁ := by
    have := hF.comp_hasDerivAt p₁ ((hasDerivAt_id p₁).prodMk hR)
    rw [← hsplit]
    exact this
  refine ⟨?_, ?_, hg, fun hmax => hmax.hasDerivAt_eq_zero hg⟩
  · exact hF.comp_hasDerivAt p₁ ((hasDerivAt_id p₁).prodMk (hasDerivAt_const p₁ (R p₁)))
  · exact hF.comp_hasDerivAt (R p₁) ((hasDerivAt_const (R p₁) p₁).prodMk (hasDerivAt_id (R p₁)))

/-- **Footnote 11, quantity version** (Tirole, p. 244). Firm 1 perceives that firm 2 reacts to
`q₁` by `q₂ = R₂(q₁)`; the derivative of `P(q₁ + R₂(q₁))q₁ − C₁(q₁)` is
`P − C₁' + q₁P'(1 + R₂')`, which vanishes at an interior maximiser. -/
theorem footnote_6_11_quantity {P C R : ℝ → ℝ} {Pd Cd r q₁ : ℝ}
    (hP : HasDerivAt P Pd (q₁ + R q₁)) (hR : HasDerivAt R r q₁) (hC : HasDerivAt C Cd q₁) :
    HasDerivAt (fun q => P (q + R q) * q - C q) (P (q₁ + R q₁) - Cd + q₁ * Pd * (1 + r)) q₁ ∧
      (IsLocalMax (fun q => P (q + R q) * q - C q) q₁ →
        P (q₁ + R q₁) - Cd + q₁ * Pd * (1 + r) = 0) := by
  have hin : HasDerivAt (fun q => q + R q) (1 + r) q₁ := (hasDerivAt_id q₁).add hR
  have hcomp : HasDerivAt (fun q => P (q + R q)) (Pd * (1 + r)) q₁ := hP.comp q₁ hin
  have hg : HasDerivAt (fun q => P (q + R q) * q - C q)
      (P (q₁ + R q₁) - Cd + q₁ * Pd * (1 + r)) q₁ := by
    exact ((hcomp.mul (hasDerivAt_id' q₁)).sub hC).congr_deriv (by ring)
  exact ⟨hg, fun hmax => hmax.hasDerivAt_eq_zero hg⟩

/-- **Footnote 11, Cournot** (Tirole, p. 244). Cournot competition is "zero conjectural
variation": with `R₂ ≡ q₂` (so `R₂' = 0`) the objective is Chapter 5's Cournot profit
`courProfit` and the first-order condition is Chapter 5's Cournot marginal profit `courMarg`. -/
theorem footnote_6_11_cournot {P C P' C' : ℝ → ℝ} {q₁ q₂ : ℝ}
    (hP : HasDerivAt P (P' (q₁ + q₂)) (q₁ + q₂)) (hC : HasDerivAt C (C' q₁) q₁) :
    (∀ q, P (q + q₂) * q - C q = courProfit P C q q₂) ∧
      HasDerivAt (fun q => P (q + q₂) * q - C q) (courMarg P P' C' q₁ q₂) q₁ := by
  refine ⟨fun q => by simp only [courProfit]; ring, ?_⟩
  have := (footnote_6_11_quantity (R := fun _ => q₂) hP (hasDerivAt_const q₁ q₂) hC).1
  convert this using 1
  simp only [courMarg]
  ring

/-- **Footnote 11, competitive solution** (Tirole, p. 244). With the conjectural variation
`R₂' = −1` (e.g. `R₂(q₁) = K − q₁`, so total output is perceived constant), the first-order
condition `P − C₁' + q₁P'(1 + R₂') = 0` reduces to price equals marginal cost. -/
theorem footnote_6_11_competitive (K q₁ Pd Cd Pval : ℝ) :
    (∀ q, q + (K - q) = K) ∧ HasDerivAt (fun q => K - q) (-1) q₁ ∧
      (Pval - Cd + q₁ * Pd * (1 + -1) = 0 ↔ Pval = Cd) := by
  refine ⟨fun q => by ring, by simpa using (hasDerivAt_id q₁).const_sub K, ?_⟩
  constructor <;> intro h <;> linarith

/-- **Footnote 11, collusive outcome** (Tirole, p. 244), pinned down for the symmetric duopoly
with common cost `C`: the industry profit with each firm producing `x` is `P(2x)2x − 2C(x)`,
with derivative `2(P + 2qP' − C')`. The symmetric conjectural-variation condition
`P − C' + qP'(1 + v) = 0` is this joint-profit condition when `v = 1`, and, when `qP' ≠ 0`,
only then. -/
theorem footnote_6_11_collusive {P C : ℝ → ℝ} {Pd Cd q : ℝ}
    (hP : HasDerivAt P Pd (2 * q)) (hC : HasDerivAt C Cd q) :
    HasDerivAt (fun x => P (2 * x) * (2 * x) - 2 * C x) (2 * (P (2 * q) + 2 * q * Pd - Cd)) q ∧
      (P (2 * q) - Cd + q * Pd * (1 + 1) = 0 ↔ P (2 * q) + 2 * q * Pd - Cd = 0) ∧
      (q * Pd ≠ 0 → ∀ v, P (2 * q) - Cd + q * Pd * (1 + v) = 0 →
        P (2 * q) + 2 * q * Pd - Cd = 0 → v = 1) := by
  have h2 : HasDerivAt (fun x => 2 * x) 2 q := by
    simpa using (hasDerivAt_id q).const_mul (2 : ℝ)
  have hcomp : HasDerivAt (fun x => P (2 * x)) (Pd * 2) q := hP.comp q h2
  refine ⟨?_, ⟨fun h => by linarith, fun h => by linarith⟩, fun hne v h1 h2' => ?_⟩
  · have := (hcomp.mul h2).sub (hC.const_mul 2)
    convert this using 1
    ring
  · have : q * Pd * (v - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hne
    · linarith

end TIO.DynamicPriceCompetition

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Efficient market sharing with asymmetric costs (Tirole, Exercise 6.1, pp. 242, 271-272)

Tirole's Exercise 6.1*** (§6.1.3, p. 242) and its answer (pp. 271-272, Figure 6.7). Two firms
with unit costs `c₁ < c₂` may not make side payments. Given a profit target `Π̄²` for firm 2,
an efficient market-sharing allocation is a common price `p` and shares `s₁ + s₂ = 1` maximising
`Π¹ = (p − c₁)s₁D(p)` subject to `Π² = (p − c₂)s₂D(p) ≥ Π̄²` (6.1). Write
`Φᵢ(p) = (p − cᵢ)D(p)` (`saIndustryProfit` of `StaticApproaches`).

The setting `MsSetting` assumes `D` differentiable, `Φ₁` and `Φ₂` concave on `ℝ` (Tirole:
"`(p − c)D(p)` concave for all `p` and `c`", used only at `c₁`, `c₂`), `D ≥ 0` at prices up to
`c₂`, monopoly prices `pᵐ(c₁)`, `pᵐ(c₂)` (`IsSaMonopolyPrice`) and `Πᵐ(c₂) > 0`. The linear
demand `D(p) = 1 − p` with `c₁ = 0`, `c₂ = 1/2` is an instance (`msSetting_linear`).

* with side payments firm 1 would produce everything at `pᵐ(c₁)` (`exercise_6_1_contract`).
* (6.1) and the substitution of `s₁` (`eq_6_1`): for `Π̄² > 0` an allocation is efficient iff
  its price maximises `Φ₁(p)(1 − Π̄²/Φ₂(p))` on `{p : Φ₂(p) ≥ Π̄²}` and the constraint binds.
* (i) the objective is concave, hence quasi-concave, on that set (`exercise_6_1_i`); an optimum
  exists (`exercise_6_1_i_exists`); the first-order condition as printed holds at the optimum
  (`exercise_6_1_i_foc`); `pᵐ(c₁) < pᵐ(c₂)` (`exercise_6_1_i_pm`) and, for
  `0 < Π̄² < Πᵐ(c₂)`, `Φ₁' < 0 < Φ₂'` and `pᵐ(c₁) < p < pᵐ(c₂)` (`exercise_6_1_i_bounds`).
* (ii) the printed first-order condition (`exercise_6_1_ii`).
* (iii) the share formula (`exercise_6_1_iii_share`), `p` and `s₂` strictly increase with the
  target (`exercise_6_1_iii`), and the endpoints `Π̄² = 0`, `Π̄² = Πᵐ(c₂)`
  (`exercise_6_1_iii_zero`, `exercise_6_1_iii_top`).
* (iv) the Pareto frontier `Π̄² ↦ max Π¹` (`msFrontier`) is strictly convex
  (`exercise_6_1_iv`), with the envelope supporting line of slope `−Φ₁/Φ₂`
  (`exercise_6_1_iv_envelope`) and slopes increasing in the target (`exercise_6_1_iv_slope`);
  Figure 6.7 (`figure_6_7`); the drastic case `pᵐ(c₁) < c₂` (`exercise_6_1_iv_drastic`).
* (v) tossing a coin over who is monopolist beats every deterministic allocation that gives firm
  2 the same expected profit (`exercise_6_1_v`).
* (vi) with different prices and efficient rationing (Ch 5, `effResid`) a Pareto-efficient
  allocation in which both firms sell has equal prices (`exercise_6_1_vi`).

Departures (docs/corrections.md): shares are required to be nonnegative; Tirole's
second-derivative argument for quasi-concavity is replaced by a proof that the objective is
concave on the feasible set; the envelope derivative is proved in supporting-line form; (vi) is
stated for Pareto efficiency with `D` continuous.
-/

namespace TIO.DynamicPriceCompetition

open MWG.MarketPower TIO.ShortRunPriceCompetition

/-! ### The model (6.1) -/

/-- A market-sharing allocation (Tirole, Exercise 6.1, p. 242): a common price `p` and market
shares `s₁`, `s₂`; firm `i` produces `qᵢ = sᵢD(p)`. -/
structure MsAlloc where
  /-- The common price. -/
  p : ℝ
  /-- Firm 1's market share. -/
  s₁ : ℝ
  /-- Firm 2's market share. -/
  s₂ : ℝ

/-- Firm profit `(p − c)sD(p)` in a market-sharing allocation (Tirole, (6.1), p. 242). -/
def msProfit (D : ℝ → ℝ) (c p s : ℝ) : ℝ := (p - c) * s * D p

/-- Feasibility in (6.1): nonnegative shares summing to one and firm 2's profit at least the
target `tgt = Π̄²`. -/
def IsMsFeasible (D : ℝ → ℝ) (c₂ tgt : ℝ) (x : MsAlloc) : Prop :=
  0 ≤ x.s₁ ∧ 0 ≤ x.s₂ ∧ x.s₁ + x.s₂ = 1 ∧ tgt ≤ msProfit D c₂ x.p x.s₂

/-- An efficient market-sharing allocation (Tirole, (6.1), p. 242): a feasible allocation
maximising firm 1's profit. -/
def IsMsEfficient (D : ℝ → ℝ) (c₁ c₂ tgt : ℝ) (x : MsAlloc) : Prop :=
  IsMsFeasible D c₂ tgt x ∧
    ∀ y, IsMsFeasible D c₂ tgt y → msProfit D c₁ y.p y.s₁ ≤ msProfit D c₁ x.p x.s₁

/-- The objective after substituting `s₁` (Tirole, p. 271): `Φ₁(p)(1 − Π̄²/Φ₂(p))`. -/
noncomputable def msObjective (D : ℝ → ℝ) (c₁ c₂ tgt p : ℝ) : ℝ :=
  saIndustryProfit D c₁ p * (1 - tgt / saIndustryProfit D c₂ p)

/-- The assumptions of Exercise 6.1 (Tirole, p. 242): `c₁ < c₂`, `D` differentiable with
derivative `D'`, `Φᵢ(p) = (p − cᵢ)D(p)` concave, demand nonnegative at prices up to `c₂`,
monopoly prices `pm₁ = pᵐ(c₁)`, `pm₂ = pᵐ(c₂)`, and a positive monopoly profit `Πᵐ(c₂)`. -/
structure MsSetting (D D' : ℝ → ℝ) (c₁ c₂ pm₁ pm₂ : ℝ) : Prop where
  cost_lt : c₁ < c₂
  hasDeriv : ∀ p, HasDerivAt D (D' p) p
  concave₁ : ConcaveOn ℝ Set.univ (saIndustryProfit D c₁)
  concave₂ : ConcaveOn ℝ Set.univ (saIndustryProfit D c₂)
  demand_nonneg : ∀ p, p ≤ c₂ → 0 ≤ D p
  monopoly₁ : IsSaMonopolyPrice D c₁ pm₁
  monopoly₂ : IsSaMonopolyPrice D c₂ pm₂
  profit₂_pos : 0 < saIndustryProfit D c₂ pm₂

variable {D D' : ℝ → ℝ} {c₁ c₂ pm₁ pm₂ : ℝ}

theorem msProfit_eq (D : ℝ → ℝ) (c p s : ℝ) : msProfit D c p s = s * saIndustryProfit D c p := by
  unfold msProfit saIndustryProfit
  ring

/-- `Φ₁ − Φ₂ = (c₂ − c₁)D`. -/
theorem ms_phi_sub (D : ℝ → ℝ) (c₁ c₂ p : ℝ) :
    saIndustryProfit D c₁ p - saIndustryProfit D c₂ p = (c₂ - c₁) * D p := by
  unfold saIndustryProfit
  ring

/-- `Φᵢ'(p) = D(p) + (p − cᵢ)D'(p)`. -/
theorem ms_phi_hasDerivAt {d p : ℝ} (hD : HasDerivAt D d p) (c : ℝ) :
    HasDerivAt (saIndustryProfit D c) (D p + (p - c) * d) p := by
  have h := ((hasDerivAt_id p).sub_const c).mul hD
  convert h using 1
  · funext x
    simp [saIndustryProfit]
  · simp

theorem ms_continuous (S : MsSetting D D' c₁ c₂ pm₁ pm₂) : Continuous D :=
  continuous_iff_continuousAt.2 fun p => (S.hasDeriv p).continuousAt

theorem ms_phi_continuous (S : MsSetting D D' c₁ c₂ pm₁ pm₂) (c : ℝ) :
    Continuous (saIndustryProfit D c) :=
  (continuous_id.sub continuous_const).mul (ms_continuous S)

/-- Where `Φ₂ > 0`, the price exceeds `c₂` and demand is positive. -/
theorem ms_pos_of_phi₂_pos (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {p : ℝ}
    (h : 0 < saIndustryProfit D c₂ p) : c₂ < p ∧ 0 < D p := by
  have hp : c₂ < p := by
    by_contra hp
    have hp' : p ≤ c₂ := not_lt.1 hp
    have : saIndustryProfit D c₂ p ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (S.demand_nonneg p hp')
    linarith
  exact ⟨hp, pos_of_mul_pos_right h (sub_pos.2 hp).le⟩

/-- Where `Φ₂ > 0`, `Φ₂ < Φ₁`. -/
theorem ms_phi₂_lt_phi₁ (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {p : ℝ}
    (h : 0 < saIndustryProfit D c₂ p) : saIndustryProfit D c₂ p < saIndustryProfit D c₁ p := by
  have h1 := ms_phi_sub D c₁ c₂ p
  have h2 := mul_pos (sub_pos.2 S.cost_lt) (ms_pos_of_phi₂_pos S h).2
  linarith

/-- **Claim** (Tirole, Exercise 6.1, p. 242). With side payments, industry profit is maximised by
letting firm 1 produce everything at `pᵐ(c₁)`: no market-sharing allocation gives a total profit
above `Πᵐ(c₁)`, which `(pᵐ(c₁), 1, 0)` attains. -/
theorem exercise_6_1_contract (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t : ℝ} {x : MsAlloc}
    (hx : IsMsFeasible D c₂ t x) :
    msProfit D c₁ x.p x.s₁ + msProfit D c₂ x.p x.s₂ ≤ saIndustryProfit D c₁ pm₁ ∧
      msProfit D c₁ pm₁ 1 + msProfit D c₂ pm₁ 0 = saIndustryProfit D c₁ pm₁ := by
  obtain ⟨h1, h2, hs, -⟩ := hx
  refine ⟨?_, by simp [msProfit_eq]⟩
  rw [msProfit_eq, msProfit_eq]
  have hA := S.monopoly₁ x.p
  have hB := S.monopoly₂ x.p
  have hC := ms_phi₂_lt_phi₁ S S.profit₂_pos
  have hD := S.monopoly₁ pm₂
  have e1 := mul_le_mul_of_nonneg_left hA h1
  have e2 := mul_le_mul_of_nonneg_left
    (show saIndustryProfit D c₂ x.p ≤ saIndustryProfit D c₁ pm₁ by linarith) h2
  have e3 : x.s₁ * saIndustryProfit D c₁ pm₁ + x.s₂ * saIndustryProfit D c₁ pm₁ =
      saIndustryProfit D c₁ pm₁ := by rw [← add_mul, hs, one_mul]
  linarith

/-! ### One-variable facts about concave functions -/

/-- The tangent line lies above a differentiable concave function. -/
theorem ms_tangent {f : ℝ → ℝ} {d x : ℝ} (hf : ConcaveOn ℝ Set.univ f) (hd : HasDerivAt f d x)
    (y : ℝ) : f y ≤ f x + d * (y - x) := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have h := hf.neg.le_slope_of_hasDerivAt (Set.mem_univ x) (Set.mem_univ y) hxy hd.neg
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hxy)] at h
    simp only [Pi.neg_apply] at h
    linarith
  · simp
  · have h := hf.neg.slope_le_of_hasDerivAt (Set.mem_univ y) (Set.mem_univ x) hyx hd.neg
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hyx)] at h
    simp only [Pi.neg_apply] at h
    linarith

/-- The derivative of a concave function is antitone. -/
theorem ms_deriv_anti {f : ℝ → ℝ} {d e x y : ℝ} (hf : ConcaveOn ℝ Set.univ f)
    (hd : HasDerivAt f d x) (he : HasDerivAt f e y) (hxy : x ≤ y) : e ≤ d := by
  rcases hxy.lt_or_eq with h | rfl
  · have h1 := ms_tangent hf hd y
    have h2 := ms_tangent hf he x
    nlinarith
  · exact le_of_eq (he.unique hd)

/-- At a global maximum the derivative vanishes. -/
theorem ms_deriv_eq_zero_of_max {f : ℝ → ℝ} {d m : ℝ} (hm : ∀ q, f q ≤ f m)
    (hd : HasDerivAt f d m) : d = 0 :=
  IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hm) hd

/-- A concave function with a negative derivative at `p` is past its maximiser. -/
theorem ms_lt_of_deriv_neg {f : ℝ → ℝ} {d m p : ℝ} (hf : ConcaveOn ℝ Set.univ f)
    (hm : ∀ q, f q ≤ f m) (hd : HasDerivAt f d p) (hneg : d < 0) : m < p := by
  by_contra h
  rcases (not_lt.1 h).lt_or_eq with h' | rfl
  · have := ms_tangent hf hd m
    have := hm p
    nlinarith
  · have := ms_deriv_eq_zero_of_max hm hd
    linarith

/-- A concave function with a positive derivative at `p` is before its maximiser. -/
theorem ms_lt_of_deriv_pos {f : ℝ → ℝ} {d m p : ℝ} (hf : ConcaveOn ℝ Set.univ f)
    (hm : ∀ q, f q ≤ f m) (hd : HasDerivAt f d p) (hpos : 0 < d) : p < m := by
  by_contra h
  rcases (not_lt.1 h).lt_or_eq with h' | h'
  · have := ms_tangent hf hd m
    have := hm p
    nlinarith
  · subst h'
    have := ms_deriv_eq_zero_of_max hm hd
    linarith

/-- A concave function is nondecreasing to the left of a maximiser. -/
theorem ms_mono_left {f : ℝ → ℝ} {m x y : ℝ} (hf : ConcaveOn ℝ Set.univ f)
    (hm : ∀ q, f q ≤ f m) (hxy : x ≤ y) (hym : y ≤ m) : f x ≤ f y := by
  rcases hxy.lt_or_eq with h | rfl
  · have hxm : 0 < m - x := by linarith
    have ha : 0 ≤ (m - y) / (m - x) := div_nonneg (by linarith) hxm.le
    have hb : 0 ≤ (y - x) / (m - x) := div_nonneg (by linarith) hxm.le
    have hab : (m - y) / (m - x) + (y - x) / (m - x) = 1 := by
      field_simp
      ring
    have h1 := hf.2 (Set.mem_univ x) (Set.mem_univ m) ha hb hab
    have hy : ((m - y) / (m - x)) • x + ((y - x) / (m - x)) • m = y := by
      simp only [smul_eq_mul]
      field_simp [hxm.ne']
      ring
    rw [hy] at h1
    simp only [smul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left (hm x) hb
    have h3 := congrArg (· * f x) hab
    simp only [add_mul, one_mul] at h3
    linarith
  · exact le_rfl

/-- A concave function is nonincreasing to the right of a maximiser. -/
theorem ms_anti_right {f : ℝ → ℝ} {m x y : ℝ} (hf : ConcaveOn ℝ Set.univ f)
    (hm : ∀ q, f q ≤ f m) (hmy : m ≤ y) (hyx : y ≤ x) : f x ≤ f y := by
  rcases hyx.lt_or_eq with h | rfl
  · have hxm : 0 < x - m := by linarith
    have ha : 0 ≤ (x - y) / (x - m) := div_nonneg (by linarith) hxm.le
    have hb : 0 ≤ (y - m) / (x - m) := div_nonneg (by linarith) hxm.le
    have hab : (x - y) / (x - m) + (y - m) / (x - m) = 1 := by
      field_simp
      ring
    have h1 := hf.2 (Set.mem_univ m) (Set.mem_univ x) ha hb hab
    have hy : ((x - y) / (x - m)) • m + ((y - m) / (x - m)) • x = y := by
      simp only [smul_eq_mul]
      field_simp [hxm.ne']
      ring
    rw [hy] at h1
    simp only [smul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left (hm x) ha
    have h3 := congrArg (· * f x) hab
    simp only [add_mul, one_mul] at h3
    linarith
  · exact le_rfl

/-! ### Substituting `s₁`: (6.1) as a one-variable problem -/

/-- Every feasible allocation with a positive target has `Φ₂(p) ≥ Π̄²` and gives firm 1 at most
`Φ₁(p)(1 − Π̄²/Φ₂(p))`. -/
theorem ms_feasible_bound (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t : ℝ} (ht : 0 < t) {x : MsAlloc}
    (hx : IsMsFeasible D c₂ t x) :
    t ≤ saIndustryProfit D c₂ x.p ∧ msProfit D c₁ x.p x.s₁ ≤ msObjective D c₁ c₂ t x.p := by
  obtain ⟨h1, h2, hs, hπ⟩ := hx
  rw [msProfit_eq] at hπ
  have hpos : 0 < saIndustryProfit D c₂ x.p :=
    pos_of_mul_pos_right (lt_of_lt_of_le ht hπ) h2
  have hle : t ≤ saIndustryProfit D c₂ x.p := by nlinarith
  refine ⟨hle, ?_⟩
  have hΦ₁ := ms_phi₂_lt_phi₁ S hpos
  have hdiv : t / saIndustryProfit D c₂ x.p ≤ x.s₂ := by
    rw [div_le_iff₀ hpos]
    linarith
  rw [msProfit_eq]
  unfold msObjective
  have : x.s₁ ≤ 1 - t / saIndustryProfit D c₂ x.p := by linarith
  nlinarith

/-- For `0 ≤ Π̄² ≤ Φ₂(p)` with `Φ₂(p) > 0`, the binding shares `s₂ = Π̄²/Φ₂(p)` are feasible and
give firm 1 exactly `Φ₁(p)(1 − Π̄²/Φ₂(p))`. -/
theorem ms_feasible_of {t p : ℝ} (ht : 0 ≤ t) (hp : t ≤ saIndustryProfit D c₂ p)
    (hpos : 0 < saIndustryProfit D c₂ p) :
    IsMsFeasible D c₂ t ⟨p, 1 - t / saIndustryProfit D c₂ p, t / saIndustryProfit D c₂ p⟩ ∧
      msProfit D c₁ p (1 - t / saIndustryProfit D c₂ p) = msObjective D c₁ c₂ t p := by
  have h1 : t / saIndustryProfit D c₂ p ≤ 1 := (div_le_one hpos).2 hp
  refine ⟨⟨by linarith, div_nonneg ht hpos.le, by ring, ?_⟩, ?_⟩
  · rw [msProfit_eq]
    field_simp
    exact le_rfl
  · rw [msProfit_eq]
    unfold msObjective
    ring

/-- **Equation (6.1)** (Tirole, Exercise 6.1, p. 242, and p. 271). For a positive target `Π̄²`,
an allocation solves (6.1) iff its price maximises `Φ₁(p)(1 − Π̄²/Φ₂(p))` over
`{p : Φ₂(p) ≥ Π̄²}` and the constraint binds: `s₂ = Π̄²/Φ₂(p)`, `s₁ = 1 − s₂`. -/
theorem eq_6_1 (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t : ℝ} (ht : 0 < t) (x : MsAlloc) :
    IsMsEfficient D c₁ c₂ t x ↔
      t ≤ saIndustryProfit D c₂ x.p ∧
        (∀ q, t ≤ saIndustryProfit D c₂ q → msObjective D c₁ c₂ t q ≤ msObjective D c₁ c₂ t x.p) ∧
        x.s₂ = t / saIndustryProfit D c₂ x.p ∧ x.s₁ = 1 - t / saIndustryProfit D c₂ x.p := by
  constructor
  · rintro ⟨hx, hmax⟩
    obtain ⟨hle, hb⟩ := ms_feasible_bound S ht hx
    have hpos : 0 < saIndustryProfit D c₂ x.p := lt_of_lt_of_le ht hle
    have hq : ∀ q, t ≤ saIndustryProfit D c₂ q →
        msObjective D c₁ c₂ t q ≤ msProfit D c₁ x.p x.s₁ := fun q hq => by
      obtain ⟨hf, he⟩ := ms_feasible_of (c₁ := c₁) ht.le hq (lt_of_lt_of_le ht hq)
      rw [← he]
      exact hmax _ hf
    have heq : msProfit D c₁ x.p x.s₁ = msObjective D c₁ c₂ t x.p := le_antisymm hb (hq _ hle)
    have hΦ₁ := ms_phi₂_lt_phi₁ S hpos
    rw [msProfit_eq] at heq
    unfold msObjective at heq
    have hs₁ : x.s₁ = 1 - t / saIndustryProfit D c₂ x.p := by
      have := mul_right_cancel₀ (ne_of_gt (lt_trans hpos hΦ₁))
        (heq.trans (mul_comm _ _))
      exact this
    refine ⟨hle, fun q hq' => (hq q hq').trans hb, ?_, hs₁⟩
    have := hx.2.2.1
    linarith
  · rintro ⟨hle, hmax, hs₂, hs₁⟩
    have hpos : 0 < saIndustryProfit D c₂ x.p := lt_of_lt_of_le ht hle
    obtain ⟨hf, he⟩ := ms_feasible_of (c₁ := c₁) ht.le hle hpos
    obtain ⟨p, s₁, s₂⟩ := x
    simp only at hs₁ hs₂ hf he hmax hle ⊢
    subst hs₁ hs₂
    refine ⟨hf, fun y hy => ?_⟩
    obtain ⟨hyle, hyb⟩ := ms_feasible_bound S ht hy
    rw [he]
    exact hyb.trans (hmax _ hyle)

/-- On `{Φ₂ > 0}` the objective is `Φ₁(p) − Π̄² − Π̄²(c₂ − c₁)/(p − c₂)`. -/
theorem ms_objective_eq (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t p : ℝ}
    (h : 0 < saIndustryProfit D c₂ p) :
    msObjective D c₁ c₂ t p = saIndustryProfit D c₁ p - t - t * (c₂ - c₁) * (p - c₂)⁻¹ := by
  obtain ⟨hp, hDp⟩ := ms_pos_of_phi₂_pos S h
  have h1 : p - c₂ ≠ 0 := (sub_pos.2 hp).ne'
  unfold msObjective saIndustryProfit
  field_simp
  ring

/-- `p ↦ (p − c)⁻¹` is convex on `(c, ∞)`. -/
theorem ms_inv_convex (c : ℝ) : ConvexOn ℝ (Set.Ioi c) fun p => (p - c)⁻¹ := by
  have h := ((convexOn_zpow (𝕜 := ℝ) (-1)).translate_right (-c))
  refine (h.subset ?_ (convex_Ioi c)).congr ?_
  · intro z hz
    simp only [Set.mem_preimage, Set.mem_Ioi] at hz ⊢
    linarith
  · intro z _
    simp only [Function.comp_apply, zpow_neg, zpow_one]
    ring

/-- **Exercise 6.1 (i)** (Tirole, p. 242; answer p. 271). For a positive target, the objective
`Φ₁(p)(1 − Π̄²/Φ₂(p))` obtained by substituting `s₁` is concave on the feasible prices
`{p : Φ₂(p) ≥ Π̄²}`, and hence quasi-concave there. -/
theorem exercise_6_1_i (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t : ℝ} (ht : 0 < t) :
    ConcaveOn ℝ {p | t ≤ saIndustryProfit D c₂ p} (msObjective D c₁ c₂ t) ∧
      QuasiconcaveOn ℝ {p | t ≤ saIndustryProfit D c₂ p} (msObjective D c₁ c₂ t) := by
  have hF : Convex ℝ {p | t ≤ saIndustryProfit D c₂ p} := by
    simpa using S.concave₂.convex_ge t
  have hsub : {p | t ≤ saIndustryProfit D c₂ p} ⊆ Set.Ioi c₂ := fun p hp =>
    (ms_pos_of_phi₂_pos S (lt_of_lt_of_le ht hp)).1
  have hk : ConvexOn ℝ {p | t ≤ saIndustryProfit D c₂ p}
      (fun p => (t * (c₂ - c₁)) • (p - c₂)⁻¹) :=
    ((ms_inv_convex c₂).subset hsub hF).smul
      (mul_nonneg ht.le (sub_pos.2 S.cost_lt).le)
  have h1 : ConcaveOn ℝ {p | t ≤ saIndustryProfit D c₂ p} (saIndustryProfit D c₁) :=
    S.concave₁.subset (Set.subset_univ _) hF
  have h2 := (h1.sub (convexOn_const t hF)).sub hk
  have h3 : ConcaveOn ℝ {p | t ≤ saIndustryProfit D c₂ p} (msObjective D c₁ c₂ t) := by
    refine h2.congr fun p hp => ?_
    rw [ms_objective_eq S (lt_of_lt_of_le ht hp)]
    simp only [Pi.sub_apply, smul_eq_mul]
  exact ⟨h3, h3.quasiconcaveOn⟩

/-- The derivative of the objective (Tirole, p. 271):
`Φ₁'(1 − Π̄²/Φ₂) + Φ₁Π̄²Φ₂'/Φ₂²`, with `Φᵢ' = D + (p − cᵢ)D'`. -/
theorem ms_objective_hasDerivAt {d p : ℝ} (hD : HasDerivAt D d p) (t : ℝ)
    (hne : saIndustryProfit D c₂ p ≠ 0) :
    HasDerivAt (msObjective D c₁ c₂ t)
      ((D p + (p - c₁) * d) * (1 - t / saIndustryProfit D c₂ p) +
        saIndustryProfit D c₁ p * t * (D p + (p - c₂) * d) / saIndustryProfit D c₂ p ^ 2) p := by
  have h1 := ms_phi_hasDerivAt hD c₁
  have h2 := ms_phi_hasDerivAt hD c₂
  have h3 := ((hasDerivAt_const p t).div h2 hne).const_sub 1
  have h4 := h1.mul h3
  convert h4 using 1
  · funext x
    simp [msObjective]
  · simp only [Pi.div_apply]
    field_simp
    ring

/-- The two printed forms of the first-order condition agree: the book's
`Φ₁'(1 − Π̄²/Φ₂) + Φ₁Π̄²Φ₂'/Φ₂²` equals `[(p − c₁)D' + D] + (c₂ − c₁)Π̄²/(p − c₂)²`. -/
theorem ms_foc_eq {d p t : ℝ} (hD : D p ≠ 0) (hp : p - c₂ ≠ 0) :
    (D p + (p - c₁) * d) * (1 - t / saIndustryProfit D c₂ p) +
        saIndustryProfit D c₁ p * t * (D p + (p - c₂) * d) / saIndustryProfit D c₂ p ^ 2 =
      ((p - c₁) * d + D p) + (c₂ - c₁) * t / (p - c₂) ^ 2 := by
  unfold saIndustryProfit
  field_simp
  ring

/-- `Π¹` at `p = pᵐ(c₂)` is positive for a target below `Πᵐ(c₂)`. -/
theorem ms_objective_pm₂_pos (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t : ℝ}
    (htm : t < saIndustryProfit D c₂ pm₂) : 0 < msObjective D c₁ c₂ t pm₂ := by
  have hΦ := ms_phi₂_lt_phi₁ S S.profit₂_pos
  unfold msObjective
  have : t / saIndustryProfit D c₂ pm₂ < 1 := (div_lt_one S.profit₂_pos).2 htm
  exact mul_pos (lt_trans S.profit₂_pos hΦ) (by linarith)

/-- For `0 < Π̄² < Πᵐ(c₂)` the constraint `s₂ ≤ 1` is slack at the optimum: `Φ₂(p) > Π̄²`. -/
theorem ms_efficient_interior (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t : ℝ} (ht : 0 < t)
    (htm : t < saIndustryProfit D c₂ pm₂) {x : MsAlloc} (hx : IsMsEfficient D c₁ c₂ t x) :
    t < saIndustryProfit D c₂ x.p := by
  obtain ⟨hle, hmax, -, -⟩ := (eq_6_1 S ht x).1 hx
  refine lt_of_le_of_ne hle fun h => ?_
  have h1 := hmax pm₂ htm.le
  have h2 := ms_objective_pm₂_pos (c₁ := c₁) S htm
  unfold msObjective at h1
  rw [← h, div_self ht.ne', sub_self, mul_zero] at h1
  unfold msObjective at h2
  linarith

/-- **Exercise 6.1 (i), first-order condition** (Tirole, p. 242; answer p. 271). For
`0 < Π̄² < Πᵐ(c₂)`, at an efficient allocation
`Φ₁'(p)(1 − Π̄²/Φ₂(p)) + Φ₁(p)Π̄²Φ₂'(p)/Φ₂(p)² = 0`. -/
theorem exercise_6_1_i_foc (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t : ℝ} (ht : 0 < t)
    (htm : t < saIndustryProfit D c₂ pm₂) {x : MsAlloc} (hx : IsMsEfficient D c₁ c₂ t x) :
    (D x.p + (x.p - c₁) * D' x.p) * (1 - t / saIndustryProfit D c₂ x.p) +
        saIndustryProfit D c₁ x.p * t * (D x.p + (x.p - c₂) * D' x.p) /
          saIndustryProfit D c₂ x.p ^ 2 = 0 := by
  have hint := ms_efficient_interior S ht htm hx
  obtain ⟨-, hmax, -, -⟩ := (eq_6_1 S ht x).1 hx
  have hU : IsOpen {q | t < saIndustryProfit D c₂ q} :=
    isOpen_lt continuous_const (ms_phi_continuous S c₂)
  have hloc : IsLocalMax (msObjective D c₁ c₂ t) x.p :=
    Filter.eventually_of_mem (hU.mem_nhds hint) fun q hq => hmax q (le_of_lt hq)
  exact hloc.hasDerivAt_eq_zero
    (ms_objective_hasDerivAt (S.hasDeriv x.p) t (lt_trans ht hint).ne')

/-- **Exercise 6.1 (ii)** (Tirole, p. 242). For `0 < Π̄² < Πᵐ(c₂)`, at an efficient allocation
`[(p − c₁)D'(p) + D(p)] + (c₂ − c₁)Π̄²/(p − c₂)² = 0`. -/
theorem exercise_6_1_ii (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t : ℝ} (ht : 0 < t)
    (htm : t < saIndustryProfit D c₂ pm₂) {x : MsAlloc} (hx : IsMsEfficient D c₁ c₂ t x) :
    ((x.p - c₁) * D' x.p + D x.p) + (c₂ - c₁) * t / (x.p - c₂) ^ 2 = 0 := by
  have hint := ms_efficient_interior S ht htm hx
  obtain ⟨hp, hDp⟩ := ms_pos_of_phi₂_pos S (lt_trans ht hint)
  rw [← ms_foc_eq hDp.ne' (sub_pos.2 hp).ne']
  exact exercise_6_1_i_foc S ht htm hx

/-- **Claim** (Tirole, p. 271, "because `p₁ᵐ < p₂ᵐ`"; Ch 1). In the setting of Exercise 6.1 the
low-cost monopoly price is strictly below the high-cost one. -/
theorem exercise_6_1_i_pm (S : MsSetting D D' c₁ c₂ pm₁ pm₂) : pm₁ < pm₂ := by
  obtain ⟨hp, hDp⟩ := ms_pos_of_phi₂_pos S S.profit₂_pos
  have h2 := ms_deriv_eq_zero_of_max S.monopoly₂ (ms_phi_hasDerivAt (S.hasDeriv pm₂) c₂)
  have hd : D' pm₂ < 0 := by nlinarith
  refine ms_lt_of_deriv_neg S.concave₁ S.monopoly₁ (ms_phi_hasDerivAt (S.hasDeriv pm₂) c₁) ?_
  nlinarith [S.cost_lt]

/-- **Exercise 6.1 (i), price bounds** (Tirole, p. 242; answer p. 271). For
`0 < Π̄² < Πᵐ(c₂)`, at an efficient allocation `Φ₁'(p) < 0 < Φ₂'(p)` (the derivatives have
opposite signs) and `pᵐ(c₁) < p < pᵐ(c₂)`. -/
theorem exercise_6_1_i_bounds (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t : ℝ} (ht : 0 < t)
    (htm : t < saIndustryProfit D c₂ pm₂) {x : MsAlloc} (hx : IsMsEfficient D c₁ c₂ t x) :
    D x.p + (x.p - c₁) * D' x.p < 0 ∧ 0 < D x.p + (x.p - c₂) * D' x.p ∧
      pm₁ < x.p ∧ x.p < pm₂ := by
  have hint := ms_efficient_interior S ht htm hx
  have hpos : 0 < saIndustryProfit D c₂ x.p := lt_trans ht hint
  obtain ⟨hp, -⟩ := ms_pos_of_phi₂_pos S hpos
  have hii := exercise_6_1_ii S ht htm hx
  have hfrac : 0 < (c₂ - c₁) * t / (x.p - c₂) ^ 2 :=
    div_pos (mul_pos (sub_pos.2 S.cost_lt) ht) (pow_pos (sub_pos.2 hp) 2)
  have h1 : D x.p + (x.p - c₁) * D' x.p < 0 := by linarith
  have hfoc := exercise_6_1_i_foc S ht htm hx
  have hslack : 0 < 1 - t / saIndustryProfit D c₂ x.p := by
    have := (div_lt_one hpos).2 hint
    linarith
  have hK : 0 < saIndustryProfit D c₁ x.p * t / saIndustryProfit D c₂ x.p ^ 2 :=
    div_pos (mul_pos (lt_trans hpos (ms_phi₂_lt_phi₁ S hpos)) ht) (pow_pos hpos 2)
  have hA := mul_neg_of_neg_of_pos h1 hslack
  have hre : saIndustryProfit D c₁ x.p * t * (D x.p + (x.p - c₂) * D' x.p) /
      saIndustryProfit D c₂ x.p ^ 2 = saIndustryProfit D c₁ x.p * t /
        saIndustryProfit D c₂ x.p ^ 2 * (D x.p + (x.p - c₂) * D' x.p) := by ring
  rw [hre] at hfoc
  have h2 : 0 < D x.p + (x.p - c₂) * D' x.p :=
    pos_of_mul_pos_right (by linarith) hK.le
  exact ⟨h1, h2,
    ms_lt_of_deriv_neg S.concave₁ S.monopoly₁ (ms_phi_hasDerivAt (S.hasDeriv x.p) c₁) h1,
    ms_lt_of_deriv_pos S.concave₂ S.monopoly₂ (ms_phi_hasDerivAt (S.hasDeriv x.p) c₂) h2⟩

/-- Firm 1 never earns more than its monopoly profit in a market-sharing allocation. -/
theorem ms_profit₁_le_monopoly (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t : ℝ} {x : MsAlloc}
    (hx : IsMsFeasible D c₂ t x) : msProfit D c₁ x.p x.s₁ ≤ saIndustryProfit D c₁ pm₁ := by
  obtain ⟨h1, h2, hs, -⟩ := hx
  rw [msProfit_eq]
  have hm := S.monopoly₁ x.p
  have h0 := S.monopoly₁.profit_nonneg
  rcases le_or_gt 0 (saIndustryProfit D c₁ x.p) with h | h
  · nlinarith
  · nlinarith

/-- Comparison of objective values used for existence. -/
theorem ms_objective_le_of (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t q r : ℝ} (ht : 0 < t)
    (hq : t ≤ saIndustryProfit D c₂ q) (h1 : saIndustryProfit D c₁ q ≤ saIndustryProfit D c₁ r)
    (h2 : saIndustryProfit D c₂ q ≤ saIndustryProfit D c₂ r) :
    msObjective D c₁ c₂ t q ≤ msObjective D c₁ c₂ t r := by
  have hq0 : 0 < saIndustryProfit D c₂ q := lt_of_lt_of_le ht hq
  have hΦ := ms_phi₂_lt_phi₁ S hq0
  have hf : 0 ≤ 1 - t / saIndustryProfit D c₂ q := by
    have := (div_le_one hq0).2 hq
    linarith
  have hfr : t / saIndustryProfit D c₂ r ≤ t / saIndustryProfit D c₂ q :=
    div_le_div_of_nonneg_left ht.le hq0 h2
  unfold msObjective
  exact mul_le_mul h1 (by linarith) hf (by linarith)

/-- **Exercise 6.1 (i), existence** (Tirole, p. 271, "we do have an optimum"). For every target
`0 ≤ Π̄² ≤ Πᵐ(c₂)` an efficient market-sharing allocation exists. -/
theorem exercise_6_1_i_exists (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t : ℝ} (ht : 0 ≤ t)
    (htm : t ≤ saIndustryProfit D c₂ pm₂) : ∃ x, IsMsEfficient D c₁ c₂ t x := by
  rcases ht.lt_or_eq with ht | rfl
  · have hpm := exercise_6_1_i_pm S
    set K := Set.Icc pm₁ pm₂ ∩ {q | t ≤ saIndustryProfit D c₂ q} with hKdef
    have hK : IsCompact K :=
      isCompact_Icc.inter_right (isClosed_le continuous_const (ms_phi_continuous S c₂))
    have hne : K.Nonempty := ⟨pm₂, ⟨hpm.le, le_rfl⟩, htm⟩
    have hcont : ContinuousOn (msObjective D c₁ c₂ t) K := by
      have : ContinuousOn
          (fun q => saIndustryProfit D c₁ q * (1 - t / saIndustryProfit D c₂ q)) K :=
        (ms_phi_continuous S c₁).continuousOn.mul (continuousOn_const.sub
          (continuousOn_const.div (ms_phi_continuous S c₂).continuousOn
            fun q hq => (lt_of_lt_of_le ht hq.2).ne'))
      exact this
    obtain ⟨p, hpK, hpmax⟩ := hK.exists_isMaxOn hne hcont
    have hmax : ∀ q, t ≤ saIndustryProfit D c₂ q →
        msObjective D c₁ c₂ t q ≤ msObjective D c₁ c₂ t p := by
      intro q hq
      rcases lt_or_ge q pm₁ with h | h
      · have hm₁F : t ≤ saIndustryProfit D c₂ pm₁ :=
          hq.trans (ms_mono_left S.concave₂ S.monopoly₂ h.le hpm.le)
        refine (ms_objective_le_of S ht hq (S.monopoly₁ q)
          (ms_mono_left S.concave₂ S.monopoly₂ h.le hpm.le)).trans ?_
        exact isMaxOn_iff.1 hpmax pm₁ ⟨⟨le_rfl, hpm.le⟩, hm₁F⟩
      rcases le_or_gt q pm₂ with h' | h'
      · exact isMaxOn_iff.1 hpmax q ⟨⟨h, h'⟩, hq⟩
      · refine (ms_objective_le_of S ht hq
          (ms_anti_right S.concave₁ S.monopoly₁ hpm.le h'.le) (S.monopoly₂ q)).trans ?_
        exact isMaxOn_iff.1 hpmax pm₂ ⟨⟨hpm.le, le_rfl⟩, htm⟩
    have hpF : t ≤ saIndustryProfit D c₂ p := hpK.2
    exact ⟨⟨p, 1 - t / saIndustryProfit D c₂ p, t / saIndustryProfit D c₂ p⟩,
      (eq_6_1 S ht _).2 ⟨hpF, hmax, rfl, rfl⟩⟩
  · refine ⟨⟨pm₁, 1, 0⟩, ⟨le_rfl.trans zero_le_one, le_rfl, by norm_num, ?_⟩, fun y hy => ?_⟩
    · simp [msProfit]
    · have := ms_profit₁_le_monopoly S hy
      simpa [msProfit_eq] using this

/-! ### (iii) Comparative statics in the target -/

/-- **Exercise 6.1 (iii), share formula** (Tirole, p. 271). For `0 < Π̄² < Πᵐ(c₂)`, at an
efficient allocation `s₂ = −(p − c₂)Φ₁'(p)/((c₂ − c₁)D(p))`. -/
theorem exercise_6_1_iii_share (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t : ℝ} (ht : 0 < t)
    (htm : t < saIndustryProfit D c₂ pm₂) {x : MsAlloc} (hx : IsMsEfficient D c₁ c₂ t x) :
    x.s₂ = -(x.p - c₂) * (D x.p + (x.p - c₁) * D' x.p) / ((c₂ - c₁) * D x.p) := by
  have hint := ms_efficient_interior S ht htm hx
  obtain ⟨hp, hDp⟩ := ms_pos_of_phi₂_pos S (lt_trans ht hint)
  obtain ⟨-, -, hs₂, -⟩ := (eq_6_1 S ht x).1 hx
  have hii := exercise_6_1_ii S ht htm hx
  have hpc : x.p - c₂ ≠ 0 := (sub_pos.2 hp).ne'
  have hc : c₂ - c₁ ≠ 0 := (sub_pos.2 S.cost_lt).ne'
  field_simp at hii
  rw [hs₂]
  unfold saIndustryProfit
  rw [div_eq_div_iff (mul_ne_zero hpc hDp.ne') (mul_ne_zero hc hDp.ne')]
  linear_combination D x.p * hii

/-- **Exercise 6.1 (iii)** (Tirole, p. 242; answer p. 271). As the target `Π̄²` grows within
`(0, Πᵐ(c₂))`, both the efficient price and firm 2's efficient share strictly grow. -/
theorem exercise_6_1_iii (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b < saIndustryProfit D c₂ pm₂) {x y : MsAlloc} (hx : IsMsEfficient D c₁ c₂ a x)
    (hy : IsMsEfficient D c₁ c₂ b y) : x.p < y.p ∧ x.s₂ < y.s₂ := by
  have hb0 : 0 < b := ha.trans hab
  have ham : a < saIndustryProfit D c₂ pm₂ := hab.trans hb
  have hix := ms_efficient_interior S ha ham hx
  have hiy := ms_efficient_interior S hb0 hb hy
  obtain ⟨hpx, hDx⟩ := ms_pos_of_phi₂_pos S (lt_trans ha hix)
  obtain ⟨hpy, hDy⟩ := ms_pos_of_phi₂_pos S (lt_trans hb0 hiy)
  have hc := sub_pos.2 S.cost_lt
  have hiix := exercise_6_1_ii S ha ham hx
  have hiiy := exercise_6_1_ii S hb0 hb hy
  have hderx := ms_phi_hasDerivAt (S.hasDeriv x.p) c₁
  have hdery := ms_phi_hasDerivAt (S.hasDeriv y.p) c₁
  have hlt : x.p < y.p := by
    by_contra h
    have hyx : y.p ≤ x.p := not_lt.1 h
    have h1 := ms_deriv_anti S.concave₁ hdery hderx hyx
    have hsq : (y.p - c₂) ^ 2 ≤ (x.p - c₂) ^ 2 :=
      pow_le_pow_left₀ (sub_pos.2 hpy).le (by linarith) 2
    have h2 : (c₂ - c₁) * b / (x.p - c₂) ^ 2 ≤ (c₂ - c₁) * b / (y.p - c₂) ^ 2 :=
      div_le_div_of_nonneg_left (mul_pos hc hb0).le (pow_pos (sub_pos.2 hpy) 2) hsq
    have h3 : (c₂ - c₁) * a / (x.p - c₂) ^ 2 < (c₂ - c₁) * b / (x.p - c₂) ^ 2 :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab hc) (pow_pos (sub_pos.2 hpx) 2)
    linarith
  refine ⟨hlt, ?_⟩
  have hbx := exercise_6_1_i_bounds S ha ham hx
  have hby := exercise_6_1_i_bounds S hb0 hb hy
  have hanti := ms_deriv_anti S.concave₁ hderx hdery hlt.le
  -- demand falls between the two prices
  have hDlt : D y.p < D x.p := by
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope D D' hlt
      (ms_continuous S).continuousOn fun z _ => S.hasDeriv z
    have hξΦ : 0 < saIndustryProfit D c₂ ξ :=
      lt_of_lt_of_le (lt_trans ha hix)
        (ms_mono_left S.concave₂ S.monopoly₂ hξ.1.le (hξ.2.trans hby.2.2.2).le)
    obtain ⟨hξp, hDξ⟩ := ms_pos_of_phi₂_pos S hξΦ
    have hξd := ms_deriv_anti S.concave₁ hderx (ms_phi_hasDerivAt (S.hasDeriv ξ) c₁) hξ.1.le
    have hD'ξ : D' ξ < 0 := by nlinarith [hbx.1]
    rw [eq_div_iff (sub_pos.2 hlt).ne'] at hslope
    nlinarith [sub_pos.2 hlt]
  rw [exercise_6_1_iii_share S ha ham hx, exercise_6_1_iii_share S hb0 hb hy,
    div_lt_div_iff₀ (mul_pos hc hDx) (mul_pos hc hDy)]
  have hn : (x.p - c₂) * -(D x.p + (x.p - c₁) * D' x.p) <
      (y.p - c₂) * -(D y.p + (y.p - c₁) * D' y.p) := by
    nlinarith [hbx.1, sub_pos.2 hpx]
  have hn0 : 0 < (x.p - c₂) * -(D x.p + (x.p - c₁) * D' x.p) :=
    mul_pos (sub_pos.2 hpx) (by linarith [hbx.1])
  have e1 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hDlt hc) hn0
  have e2 := mul_lt_mul_of_pos_right hn (mul_pos hc hDx)
  nlinarith [e1, e2]

/-- **Exercise 6.1 (iii), target zero** (Tirole, p. 271). For `Π̄² = 0`, `(pᵐ(c₁), 1, 0)` is
efficient, and every efficient allocation has `s₁ = 1`, `s₂ = 0` and a monopoly price for `c₁`. -/
theorem exercise_6_1_iii_zero (S : MsSetting D D' c₁ c₂ pm₁ pm₂) :
    IsMsEfficient D c₁ c₂ 0 ⟨pm₁, 1, 0⟩ ∧
      ∀ x, IsMsEfficient D c₁ c₂ 0 x → x.s₁ = 1 ∧ x.s₂ = 0 ∧ IsSaMonopolyPrice D c₁ x.p := by
  have hA : IsMsEfficient D c₁ c₂ 0 ⟨pm₁, 1, 0⟩ :=
    ⟨⟨zero_le_one, le_rfl, by norm_num, by simp [msProfit]⟩, fun y hy => by
      simpa [msProfit_eq] using ms_profit₁_le_monopoly S hy⟩
  refine ⟨hA, fun x hx => ?_⟩
  have h1 := hx.2 _ hA.1
  have h2 := ms_profit₁_le_monopoly S hx.1
  simp only [msProfit_eq, one_mul] at h1 h2
  obtain ⟨hs₁, hs₂, hs, -⟩ := hx.1
  have hpos : 0 < saIndustryProfit D c₁ pm₁ :=
    lt_of_lt_of_le (lt_trans S.profit₂_pos (ms_phi₂_lt_phi₁ S S.profit₂_pos)) (S.monopoly₁ pm₂)
  have hm := S.monopoly₁ x.p
  have hΦx : 0 < saIndustryProfit D c₁ x.p := by
    by_contra h
    nlinarith
  have hs1 : x.s₁ = 1 := by nlinarith
  refine ⟨hs1, by linarith, fun q => ?_⟩
  rw [hs1, one_mul] at h1
  exact (S.monopoly₁ q).trans h1

/-- **Exercise 6.1 (iii), target `Πᵐ(c₂)`** (Tirole, p. 271). For `Π̄² = Πᵐ(c₂)` every feasible
allocation has `s₂ = 1`, `s₁ = 0` and a monopoly price for `c₂`, and `(pᵐ(c₂), 0, 1)` is
efficient. (The book writes the target as `Π̄ᵐ(c₂)`, a notational slip for `Πᵐ(c₂)`.) -/
theorem exercise_6_1_iii_top (S : MsSetting D D' c₁ c₂ pm₁ pm₂) :
    IsMsEfficient D c₁ c₂ (saIndustryProfit D c₂ pm₂) ⟨pm₂, 0, 1⟩ ∧
      ∀ x, IsMsFeasible D c₂ (saIndustryProfit D c₂ pm₂) x →
        x.s₂ = 1 ∧ x.s₁ = 0 ∧ IsSaMonopolyPrice D c₂ x.p := by
  have hall : ∀ x, IsMsFeasible D c₂ (saIndustryProfit D c₂ pm₂) x →
      x.s₂ = 1 ∧ x.s₁ = 0 ∧ IsSaMonopolyPrice D c₂ x.p := by
    intro x hx
    obtain ⟨hs₁, hs₂, hs, hπ⟩ := hx
    rw [msProfit_eq] at hπ
    have hm := S.monopoly₂ x.p
    have h0 := S.profit₂_pos
    have hΦ : 0 < saIndustryProfit D c₂ x.p :=
      pos_of_mul_pos_right (lt_of_lt_of_le h0 hπ) hs₂
    have hs2 : x.s₂ = 1 := by nlinarith
    refine ⟨hs2, by linarith, fun q => ?_⟩
    rw [hs2, one_mul] at hπ
    exact (S.monopoly₂ q).trans hπ
  refine ⟨⟨⟨le_rfl, zero_le_one, by norm_num, by simp [msProfit_eq]⟩, fun y hy => ?_⟩, hall⟩
  rw [(hall y hy).2.1]
  simp [msProfit]

/-! ### (iv) The Pareto frontier -/

/-- The values of firm 1's profit over the allocations feasible for the target `tgt`. -/
def msValues (D : ℝ → ℝ) (c₁ c₂ tgt : ℝ) : Set ℝ :=
  {v | ∃ x, IsMsFeasible D c₂ tgt x ∧ msProfit D c₁ x.p x.s₁ = v}

/-- The (constrained) Pareto frontier of Figure 6.7 (Tirole, p. 271): the highest profit of
firm 1 given the target `Π̄²` for firm 2. -/
noncomputable def msFrontier (D : ℝ → ℝ) (c₁ c₂ tgt : ℝ) : ℝ := sSup (msValues D c₁ c₂ tgt)

theorem ms_values_bdd (S : MsSetting D D' c₁ c₂ pm₁ pm₂) (t : ℝ) :
    BddAbove (msValues D c₁ c₂ t) :=
  ⟨saIndustryProfit D c₁ pm₁, by
    rintro v ⟨x, hx, rfl⟩
    exact ms_profit₁_le_monopoly S hx⟩

theorem ms_le_frontier (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t : ℝ} {x : MsAlloc}
    (hx : IsMsFeasible D c₂ t x) : msProfit D c₁ x.p x.s₁ ≤ msFrontier D c₁ c₂ t :=
  le_csSup (ms_values_bdd S t) ⟨x, hx, rfl⟩

/-- The frontier is attained by every efficient allocation. -/
theorem ms_frontier_eq {t : ℝ} {x : MsAlloc}
    (hx : IsMsEfficient D c₁ c₂ t x) : msFrontier D c₁ c₂ t = msProfit D c₁ x.p x.s₁ := by
  have hg : IsGreatest (msValues D c₁ c₂ t) (msProfit D c₁ x.p x.s₁) :=
    ⟨⟨x, hx.1, rfl⟩, by
      rintro v ⟨y, hy, rfl⟩
      exact hx.2 y hy⟩
  exact hg.csSup_eq

/-- A feasible allocation attaining the frontier is efficient. -/
theorem ms_efficient_of_frontier (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t : ℝ} {x : MsAlloc}
    (hx : IsMsFeasible D c₂ t x) (h : msProfit D c₁ x.p x.s₁ = msFrontier D c₁ c₂ t) :
    IsMsEfficient D c₁ c₂ t x :=
  ⟨hx, fun _ hy => h ▸ ms_le_frontier S hy⟩

/-- Every price with `Φ₂(p) > 0` gives an affine minorant `Φ₁(p)(1 − t/Φ₂(p))` of the frontier
on `[0, Πᵐ(c₂)]`. -/
theorem ms_line_le_frontier (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t p : ℝ} (ht : 0 ≤ t)
    (htm : t ≤ saIndustryProfit D c₂ pm₂) (hp : 0 < saIndustryProfit D c₂ p) :
    saIndustryProfit D c₁ p * (1 - t / saIndustryProfit D c₂ p) ≤ msFrontier D c₁ c₂ t := by
  rcases le_or_gt t (saIndustryProfit D c₂ p) with h | h
  · obtain ⟨hf, he⟩ := ms_feasible_of (c₁ := c₁) ht h hp
    have := ms_le_frontier S hf
    rw [he] at this
    exact this
  · have hΦ := ms_phi₂_lt_phi₁ S hp
    have h1 : 1 < t / saIndustryProfit D c₂ p := (one_lt_div hp).2 h
    have hB : IsMsFeasible D c₂ t ⟨pm₂, 0, 1⟩ :=
      ⟨le_rfl, zero_le_one, by norm_num, by simpa [msProfit_eq] using htm⟩
    have h0 := ms_le_frontier (c₁ := c₁) S hB
    simp only [msProfit_eq, zero_mul] at h0
    nlinarith

/-- The frontier at a positive target equals the objective at any efficient price. -/
theorem ms_frontier_eq_objective (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t : ℝ} (ht : 0 < t)
    {x : MsAlloc} (hx : IsMsEfficient D c₁ c₂ t x) :
    msFrontier D c₁ c₂ t = msObjective D c₁ c₂ t x.p := by
  obtain ⟨hle, -, -, hs₁⟩ := (eq_6_1 S ht x).1 hx
  rw [ms_frontier_eq hx, hs₁]
  exact (ms_feasible_of ht.le hle (lt_of_lt_of_le ht hle)).2

theorem ms_frontier_strict_aux (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {x₀ x₁ a b : ℝ}
    (h0 : 0 ≤ x₀) (hlt : x₀ < x₁) (h1 : x₁ ≤ saIndustryProfit D c₂ pm₂) (ha : 0 < a)
    (hb : 0 < b) (hab : a + b = 1) :
    msFrontier D c₁ c₂ (a * x₀ + b * x₁) <
      a * msFrontier D c₁ c₂ x₀ + b * msFrontier D c₁ c₂ x₁ := by
  obtain rfl : b = 1 - a := by linarith
  set t := a * x₀ + (1 - a) * x₁ with htdef
  have htx₀ : x₀ < t := by nlinarith
  have htx₁ : t < x₁ := by nlinarith
  have ht : 0 < t := by linarith
  have htm : t < saIndustryProfit D c₂ pm₂ := by linarith
  obtain ⟨z, hz⟩ := exercise_6_1_i_exists S ht.le htm.le
  have hint := ms_efficient_interior S ht htm hz
  have hpos : 0 < saIndustryProfit D c₂ z.p := lt_trans ht hint
  obtain ⟨hp, -⟩ := ms_pos_of_phi₂_pos S hpos
  have hV : msFrontier D c₁ c₂ t =
      saIndustryProfit D c₁ z.p * (1 - t / saIndustryProfit D c₂ z.p) :=
    ms_frontier_eq_objective S ht hz
  have hL₁ := ms_line_le_frontier (c₁ := c₁) S (h0.trans hlt.le) h1 hpos
  have hL₀ := ms_line_le_frontier (c₁ := c₁) S h0 (hlt.le.trans h1) hpos
  have hii := exercise_6_1_ii S ht htm hz
  have hstrict : saIndustryProfit D c₁ z.p * (1 - x₀ / saIndustryProfit D c₂ z.p) <
      msFrontier D c₁ c₂ x₀ := by
    refine lt_of_le_of_ne hL₀ fun heq => ?_
    obtain ⟨hf, he⟩ := ms_feasible_of (c₁ := c₁) h0 (htx₀.trans hint).le hpos
    have heff := ms_efficient_of_frontier S hf (he.trans (by rw [msObjective]; exact heq))
    rcases h0.lt_or_eq with hx₀ | hx₀
    · have hii₀ := exercise_6_1_ii S hx₀ (htx₀.trans htm) heff
      simp only at hii₀
      have hq : 0 < (z.p - c₂) ^ 2 := pow_pos (sub_pos.2 hp) 2
      have he2 : (c₂ - c₁) * t / (z.p - c₂) ^ 2 = (c₂ - c₁) * x₀ / (z.p - c₂) ^ 2 := by
        linarith
      rw [div_left_inj' hq.ne'] at he2
      have := mul_left_cancel₀ (sub_pos.2 S.cost_lt).ne' he2
      linarith
    · subst hx₀
      have hmono := ((exercise_6_1_iii_zero S).2 _ heff).2.2
      have hd := ms_deriv_eq_zero_of_max hmono (ms_phi_hasDerivAt (S.hasDeriv z.p) c₁)
      have hfrac : 0 < (c₂ - c₁) * t / (z.p - c₂) ^ 2 :=
        div_pos (mul_pos (sub_pos.2 S.cost_lt) ht) (pow_pos (sub_pos.2 hp) 2)
      linarith
  have hlin : saIndustryProfit D c₁ z.p * (1 - t / saIndustryProfit D c₂ z.p) =
      a * (saIndustryProfit D c₁ z.p * (1 - x₀ / saIndustryProfit D c₂ z.p)) +
        (1 - a) * (saIndustryProfit D c₁ z.p * (1 - x₁ / saIndustryProfit D c₂ z.p)) := by
    rw [htdef]
    ring
  have ha1 : 0 < 1 - a := hb
  rw [hV, hlin]
  nlinarith [mul_lt_mul_of_pos_left hstrict ha, mul_le_mul_of_nonneg_left hL₁ ha1.le]

/-- **Exercise 6.1 (iv)** (Tirole, p. 242; answer p. 271). The (constrained) Pareto frontier
`Π̄² ↦ max Π¹` is strictly convex on `[0, Πᵐ(c₂)]`. -/
theorem exercise_6_1_iv (S : MsSetting D D' c₁ c₂ pm₁ pm₂) :
    StrictConvexOn ℝ (Set.Icc 0 (saIndustryProfit D c₂ pm₂)) (msFrontier D c₁ c₂) := by
  refine ⟨convex_Icc _ _, fun x hx y hy hxy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rcases hxy.lt_or_gt with h | h
  · exact ms_frontier_strict_aux S hx.1 h hy.2 ha hb hab
  · have := ms_frontier_strict_aux (c₁ := c₁) S hy.1 h hx.2 hb ha (by linarith)
    have e : a * x + b * y = b * y + a * x := by ring
    rw [e]
    linarith

/-- The frontier is convex (Tirole, p. 242, (iv) as printed). -/
theorem exercise_6_1_iv_convex (S : MsSetting D D' c₁ c₂ pm₁ pm₂) :
    ConvexOn ℝ (Set.Icc 0 (saIndustryProfit D c₂ pm₂)) (msFrontier D c₁ c₂) :=
  (exercise_6_1_iv S).convexOn

/-- **Exercise 6.1 (iv), envelope** (Tirole, p. 271, "`dΠ¹/dΠ̄² = −Φ₁(p)/Φ₂(p)`"). At a
positive target, the line through the frontier with slope `−Φ₁(p)/Φ₂(p)` (at an efficient
price `p`) supports the frontier from below on `[0, Πᵐ(c₂)]`. -/
theorem exercise_6_1_iv_envelope (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t : ℝ} (ht : 0 < t)
    {x : MsAlloc} (hx : IsMsEfficient D c₁ c₂ t x) {t' : ℝ} (ht' : 0 ≤ t')
    (ht'm : t' ≤ saIndustryProfit D c₂ pm₂) :
    msFrontier D c₁ c₂ t -
        saIndustryProfit D c₁ x.p / saIndustryProfit D c₂ x.p * (t' - t) ≤
      msFrontier D c₁ c₂ t' := by
  obtain ⟨hle, -, -, -⟩ := (eq_6_1 S ht x).1 hx
  have hpos : 0 < saIndustryProfit D c₂ x.p := lt_of_lt_of_le ht hle
  have hL := ms_line_le_frontier (c₁ := c₁) S ht' ht'm hpos
  rw [ms_frontier_eq_objective S ht hx]
  unfold msObjective
  calc _ = saIndustryProfit D c₁ x.p * (1 - t' / saIndustryProfit D c₂ x.p) := by
        field_simp
        ring
    _ ≤ _ := hL

/-- **Exercise 6.1 (iv), second derivative** (Tirole, p. 271, "`d²Π¹/dΠ̄²² > 0`"). The
envelope slope `−Φ₁(p)/Φ₂(p)` at the efficient price strictly increases with the target in
`(0, Πᵐ(c₂))`. -/
theorem exercise_6_1_iv_slope (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hb : b < saIndustryProfit D c₂ pm₂) {x y : MsAlloc}
    (hx : IsMsEfficient D c₁ c₂ a x) (hy : IsMsEfficient D c₁ c₂ b y) :
    -(saIndustryProfit D c₁ x.p / saIndustryProfit D c₂ x.p) <
      -(saIndustryProfit D c₁ y.p / saIndustryProfit D c₂ y.p) := by
  have hlt := (exercise_6_1_iii S ha hab hb hx hy).1
  have hix := ms_efficient_interior S ha (hab.trans hb) hx
  have hiy := ms_efficient_interior S (ha.trans hab) hb hy
  obtain ⟨hpx, hDx⟩ := ms_pos_of_phi₂_pos S (lt_trans ha hix)
  obtain ⟨hpy, hDy⟩ := ms_pos_of_phi₂_pos S (lt_trans (ha.trans hab) hiy)
  rw [neg_lt_neg_iff]
  unfold saIndustryProfit
  rw [div_lt_div_iff₀ (mul_pos (sub_pos.2 hpy) hDy) (mul_pos (sub_pos.2 hpx) hDx)]
  have hc := sub_pos.2 S.cost_lt
  have key : (y.p - c₁) * (x.p - c₂) < (x.p - c₁) * (y.p - c₂) := by
    nlinarith [mul_pos hc (sub_pos.2 hlt)]
  have := mul_lt_mul_of_pos_right key (mul_pos hDx hDy)
  nlinarith [this]

/-- **Figure 6.7** (Tirole, p. 271). The frontier runs from `A = (0, Πᵐ(c₁))` to
`B = (Πᵐ(c₂), 0)`, is strictly decreasing, and lies strictly below the chord `AB` at interior
targets; along it the price and firm 2's share increase (`exercise_6_1_iii`). -/
theorem figure_6_7 (S : MsSetting D D' c₁ c₂ pm₁ pm₂) :
    msFrontier D c₁ c₂ 0 = saIndustryProfit D c₁ pm₁ ∧
      msFrontier D c₁ c₂ (saIndustryProfit D c₂ pm₂) = 0 ∧
      StrictAntiOn (msFrontier D c₁ c₂) (Set.Icc 0 (saIndustryProfit D c₂ pm₂)) ∧
      ∀ t, 0 < t → t < saIndustryProfit D c₂ pm₂ →
        msFrontier D c₁ c₂ t <
          (1 - t / saIndustryProfit D c₂ pm₂) * saIndustryProfit D c₁ pm₁ := by
  have hA : msFrontier D c₁ c₂ 0 = saIndustryProfit D c₁ pm₁ := by
    rw [ms_frontier_eq (exercise_6_1_iii_zero S).1, msProfit_eq, one_mul]
  have hB : msFrontier D c₁ c₂ (saIndustryProfit D c₂ pm₂) = 0 := by
    rw [ms_frontier_eq (exercise_6_1_iii_top S).1]
    simp [msProfit]
  have h0 := S.profit₂_pos
  refine ⟨hA, hB, fun a ha b hb hab => ?_, fun t ht htm => ?_⟩
  · have hb0 : 0 < b := lt_of_le_of_lt ha.1 hab
    obtain ⟨y, hy⟩ := exercise_6_1_i_exists S hb0.le hb.2
    obtain ⟨hle, -, -, -⟩ := (eq_6_1 S hb0 y).1 hy
    have hpos : 0 < saIndustryProfit D c₂ y.p := lt_of_lt_of_le hb0 hle
    have hΦ := ms_phi₂_lt_phi₁ S hpos
    have hL := ms_line_le_frontier (c₁ := c₁) S ha.1 (hab.le.trans hb.2) hpos
    rw [ms_frontier_eq_objective S hb0 hy]
    unfold msObjective
    have : a / saIndustryProfit D c₂ y.p < b / saIndustryProfit D c₂ y.p :=
      div_lt_div_of_pos_right hab hpos
    nlinarith
  · set lam := t / saIndustryProfit D c₂ pm₂ with hlam
    have hl0 : 0 < lam := div_pos ht h0
    have hl1 : lam < 1 := (div_lt_one h0).2 htm
    have hx0 : (0 : ℝ) ∈ Set.Icc 0 (saIndustryProfit D c₂ pm₂) := ⟨le_rfl, h0.le⟩
    have hy0 : saIndustryProfit D c₂ pm₂ ∈ Set.Icc 0 (saIndustryProfit D c₂ pm₂) :=
      ⟨h0.le, le_rfl⟩
    have hl' : 0 < 1 - lam := by linarith
    have h := (exercise_6_1_iv (c₁ := c₁) S).2 hx0 hy0 h0.ne hl' hl0 (by ring)
    have ht' : (1 - lam) • (0 : ℝ) + lam • saIndustryProfit D c₂ pm₂ = t := by
      simp only [smul_eq_mul, mul_zero, zero_add, hlam]
      field_simp
    rw [ht', hA, hB] at h
    simp only [smul_eq_mul, mul_zero, add_zero] at h
    exact h

/-- **Claim** (Tirole, p. 271, parenthetical on Schmalensee 1987). If the low-cost firm's
monopoly price is below its rival's marginal cost, the low-cost firm cannot gain from colluding:
no market-sharing allocation gives it more than `Πᵐ(c₁)`, which it earns by charging
`pᵐ(c₁)` in Bertrand competition against any rival price `p₂ ≥ c₂`. -/
theorem exercise_6_1_iv_drastic (S : MsSetting D D' c₁ c₂ pm₁ pm₂) (hlt : pm₁ < c₂) :
    (∀ t x, IsMsFeasible D c₂ t x → msProfit D c₁ x.p x.s₁ ≤ saIndustryProfit D c₁ pm₁) ∧
      ∀ p₂, c₂ ≤ p₂ → mbProfit D c₁ pm₁ p₂ = saIndustryProfit D c₁ pm₁ := by
  refine ⟨fun t x hx => ms_profit₁_le_monopoly S hx, fun p₂ hp₂ => ?_⟩
  have h : pm₁ < p₂ := lt_of_lt_of_le hlt hp₂
  simp [mbProfit, h, saIndustryProfit]

/-! ### (v) Randomisation beats deterministic market sharing -/

/-- **Exercise 6.1 (v)** (Tirole, p. 242; answer pp. 271-272). Tossing a coin that makes firm 1
the monopolist (`(pᵐ(c₁), 1, 0)`) with probability `λ` and firm 2 (`(pᵐ(c₂), 0, 1)`) with
probability `1 − λ`, `0 < λ < 1`, gives firm 2 the expected profit `Π̄² = (1 − λ)Πᵐ(c₂)` and
firm 1 the expected profit `λΠᵐ(c₁)` (the chord `AB`), strictly more than any deterministic
market-sharing allocation meeting the same target. -/
theorem exercise_6_1_v (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {lam : ℝ} (hl0 : 0 < lam)
    (hl1 : lam < 1) :
    lam * msProfit D c₂ pm₁ 0 + (1 - lam) * msProfit D c₂ pm₂ 1 =
        (1 - lam) * saIndustryProfit D c₂ pm₂ ∧
      lam * msProfit D c₁ pm₁ 1 + (1 - lam) * msProfit D c₁ pm₂ 0 =
        lam * saIndustryProfit D c₁ pm₁ ∧
      ∀ x, IsMsFeasible D c₂ ((1 - lam) * saIndustryProfit D c₂ pm₂) x →
        msProfit D c₁ x.p x.s₁ < lam * saIndustryProfit D c₁ pm₁ := by
  refine ⟨by simp [msProfit_eq], by simp [msProfit_eq], fun x hx => ?_⟩
  have h0 := S.profit₂_pos
  obtain ⟨hA, hB, -, hchord⟩ := figure_6_7 S
  have ht : 0 < (1 - lam) * saIndustryProfit D c₂ pm₂ := mul_pos (by linarith) h0
  have htm : (1 - lam) * saIndustryProfit D c₂ pm₂ < saIndustryProfit D c₂ pm₂ := by nlinarith
  have h := hchord _ ht htm
  have hr : 1 - (1 - lam) * saIndustryProfit D c₂ pm₂ / saIndustryProfit D c₂ pm₂ = lam := by
    field_simp
    ring
  rw [hr] at h
  have := ms_le_frontier S hx
  linarith

/-! ### (vi) Different prices under efficient rationing -/

/-- An allocation in which prices may differ (Tirole, Exercise 6.1 (vi), p. 242): firm `i`
charges `pᵢ` and sells `qᵢ`. -/
structure ErAlloc where
  /-- Firm 1's price. -/
  p₁ : ℝ
  /-- Firm 1's sales. -/
  q₁ : ℝ
  /-- Firm 2's price. -/
  p₂ : ℝ
  /-- Firm 2's sales. -/
  q₂ : ℝ

/-- Feasibility under efficient rationing (Ch 5, `effResid`): the low-price firm sells at most
demand at its price, the high-price firm at most the residual demand `max(D(p) − q, 0)`, and at a
common price total sales are at most demand. -/
def IsErFeasible (D : ℝ → ℝ) (x : ErAlloc) : Prop :=
  0 ≤ x.q₁ ∧ 0 ≤ x.q₂ ∧
    (x.p₁ < x.p₂ → x.q₁ ≤ D x.p₁ ∧ x.q₂ ≤ effResid D x.q₁ x.p₂) ∧
    (x.p₂ < x.p₁ → x.q₂ ≤ D x.p₂ ∧ x.q₁ ≤ effResid D x.q₂ x.p₁) ∧
    (x.p₁ = x.p₂ → x.q₁ + x.q₂ ≤ D x.p₁)

/-- Profit `(p − c)q`. -/
def erProfit (c p q : ℝ) : ℝ := (p - c) * q

/-- Pareto efficiency among deterministic allocations under efficient rationing. -/
def IsErParetoEfficient (D : ℝ → ℝ) (c₁ c₂ : ℝ) (x : ErAlloc) : Prop :=
  IsErFeasible D x ∧ ¬ ∃ y, IsErFeasible D y ∧
    erProfit c₁ x.p₁ x.q₁ ≤ erProfit c₁ y.p₁ y.q₁ ∧ erProfit c₂ x.p₂ x.q₂ ≤ erProfit c₂ y.p₂ y.q₂ ∧
    (erProfit c₁ x.p₁ x.q₁ < erProfit c₁ y.p₁ y.q₁ ∨ erProfit c₂ x.p₂ x.q₂ < erProfit c₂ y.p₂ y.q₂)

/-- **Exercise 6.1 (vi), the improvement** (Tirole, p. 272). If the low-price firm sells
`ql > 0` at `pl < ph` and the high-price firm sells `qh > 0` out of the residual demand
`D(ph) − ql`, the low-price firm can raise its price to some `p' ∈ (pl, ph)`, still sell `ql`
(and leave the rival's residual demand unchanged), and strictly gain. -/
theorem exercise_6_1_vi_raise {D : ℝ → ℝ} {pl ph ql qh c : ℝ} (hD : ContinuousAt D ph)
    (hlt : pl < ph) (hql : 0 < ql) (hqh : 0 < qh) (hres : qh ≤ effResid D ql ph) :
    ∃ p', pl < p' ∧ p' < ph ∧ ql ≤ D p' ∧ erProfit c pl ql < erProfit c p' ql := by
  have hgt : ql < D ph := by
    unfold effResid at hres
    rcases le_max_iff.1 hres with h | h <;> linarith
  have hev : ∀ᶠ p in nhds ph, ql < D p := hD.eventually (lt_mem_nhds hgt)
  have hI : ∀ᶠ p in nhdsWithin ph (Set.Iio ph), p ∈ Set.Ioo pl ph := Ioo_mem_nhdsLT hlt
  obtain ⟨p, hp, hpI⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and hI).exists
  refine ⟨p, hpI.1, hpI.2, hp.le, ?_⟩
  unfold erProfit
  nlinarith [hpI.1]

/-- **Exercise 6.1 (vi)** (Tirole, p. 242; answer p. 272). With `D` continuous, under efficient
rationing a Pareto-efficient deterministic allocation in which both firms sell charges identical
prices. -/
theorem exercise_6_1_vi {D : ℝ → ℝ} {c₁ c₂ : ℝ} (hD : Continuous D) {x : ErAlloc}
    (hx : IsErParetoEfficient D c₁ c₂ x) (hq₁ : 0 < x.q₁) (hq₂ : 0 < x.q₂) : x.p₁ = x.p₂ := by
  obtain ⟨hf, hnot⟩ := hx
  obtain ⟨h1, h2, hlt, hgt, -⟩ := hf
  rcases lt_trichotomy x.p₁ x.p₂ with h | h | h
  · obtain ⟨hd, hr⟩ := hlt h
    obtain ⟨p', hp1, hp2, hpd, hgain⟩ :=
      exercise_6_1_vi_raise (c := c₁) hD.continuousAt h hq₁ hq₂ hr
    refine absurd ⟨⟨p', x.q₁, x.p₂, x.q₂⟩, ⟨h1, h2, fun _ => ⟨hpd, hr⟩,
      fun h' => absurd h' (not_lt.2 hp2.le), fun h' => absurd h' hp2.ne⟩,
      hgain.le, le_rfl, Or.inl hgain⟩ hnot
  · exact h
  · obtain ⟨hd, hr⟩ := hgt h
    obtain ⟨p', hp1, hp2, hpd, hgain⟩ :=
      exercise_6_1_vi_raise (c := c₂) hD.continuousAt h hq₂ hq₁ hr
    refine absurd ⟨⟨x.p₁, x.q₁, p', x.q₂⟩, ⟨h1, h2, fun h' => absurd h' (not_lt.2 hp2.le),
      fun _ => ⟨hpd, hr⟩, fun h' => absurd h'.symm hp2.ne⟩,
      le_rfl, hgain.le, Or.inr hgain⟩ hnot

/-! ### Concrete instances -/

/-- The linear demand `D(p) = 1 − p`. -/
def msLinDemand (p : ℝ) : ℝ := 1 - p

theorem msLin_concave (c : ℝ) : ConcaveOn ℝ Set.univ (saIndustryProfit msLinDemand c) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  simp only [saIndustryProfit, msLinDemand, smul_eq_mul]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

theorem msLin_monopoly (c : ℝ) : IsSaMonopolyPrice msLinDemand c ((1 + c) / 2) := by
  intro p
  simp only [saIndustryProfit, msLinDemand]
  nlinarith [sq_nonneg (p - (1 + c) / 2)]

/-- The hypotheses of Exercise 6.1 hold for `D(p) = 1 − p`, `c₁ = 0`, `c₂ = 1/2`,
`pᵐ(c₁) = 1/2`, `pᵐ(c₂) = 3/4`. -/
theorem msSetting_linear :
    MsSetting msLinDemand (fun _ => -1) 0 (1 / 2) (1 / 2) (3 / 4) where
  cost_lt := by norm_num
  hasDeriv p := (hasDerivAt_id p).const_sub 1
  concave₁ := msLin_concave 0
  concave₂ := msLin_concave (1 / 2)
  demand_nonneg p hp := by
    simp only [msLinDemand]
    linarith
  monopoly₁ := by simpa using msLin_monopoly 0
  monopoly₂ := by
    have h := msLin_monopoly (1 / 2)
    norm_num at h
    exact h
  profit₂_pos := by norm_num [saIndustryProfit, msLinDemand]

/-- An instance of the drastic case `pᵐ(c₁) < c₂`: `D(p) = 1 − p`, `c₁ = 0`, `c₂ = 3/5`,
`pᵐ(c₂) = 4/5`. -/
theorem msSetting_linear_drastic :
    MsSetting msLinDemand (fun _ => -1) 0 (3 / 5) (1 / 2) (4 / 5) ∧ (1 / 2 : ℝ) < 3 / 5 := by
  refine ⟨⟨by norm_num, fun p => (hasDerivAt_id p).const_sub 1,
    msLin_concave 0, msLin_concave (3 / 5), fun p hp => ?_, by simpa using msLin_monopoly 0,
    ?_, by norm_num [saIndustryProfit, msLinDemand]⟩, by norm_num⟩
  · simp only [msLinDemand]
    linarith
  · have h := msLin_monopoly (3 / 5)
    norm_num at h
    exact h

/-- An instance for (vi): with `D(p) = 1 − p` and zero costs, equal prices `1/2` and equal
sales `1/4` form a Pareto-efficient allocation in which both firms sell. -/
theorem msLin_pareto_instance :
    IsErParetoEfficient msLinDemand 0 0 ⟨1 / 2, 1 / 4, 1 / 2, 1 / 4⟩ := by
  refine ⟨⟨by norm_num, by norm_num, fun h => absurd h (lt_irrefl _),
    fun h => absurd h (lt_irrefl _), fun _ => by norm_num [msLinDemand]⟩, ?_⟩
  rintro ⟨⟨p₁, q₁, p₂, q₂⟩, ⟨h1, h2, hlt, hgt, heq⟩, hA, hB, hC⟩
  simp only [erProfit, sub_zero] at hA hB hC hlt hgt heq h1 h2
  -- total profit never exceeds the monopoly revenue `1/4`
  have htot : p₁ * q₁ + p₂ * q₂ ≤ 1 / 4 := by
    rcases lt_trichotomy p₁ p₂ with h | h | h
    · obtain ⟨hd, hr⟩ := hlt h
      unfold effResid msLinDemand at hr
      unfold msLinDemand at hd
      rcases le_max_iff.1 hr with hr | hr
      · nlinarith [sq_nonneg (p₂ - 1 / 2), sq_nonneg (p₁ - 1 / 2)]
      · nlinarith [sq_nonneg (p₁ - 1 / 2)]
    · subst h
      have := heq rfl
      unfold msLinDemand at this
      rcases le_or_gt 0 p₁ with hp | hp
      · nlinarith [mul_le_mul_of_nonneg_left this hp, sq_nonneg (p₁ - 1 / 2)]
      · nlinarith [mul_nonneg h1 (neg_nonneg.2 hp.le), mul_nonneg h2 (neg_nonneg.2 hp.le)]
    · obtain ⟨hd, hr⟩ := hgt h
      unfold effResid msLinDemand at hr
      unfold msLinDemand at hd
      rcases le_max_iff.1 hr with hr | hr
      · nlinarith [sq_nonneg (p₁ - 1 / 2), sq_nonneg (p₂ - 1 / 2)]
      · nlinarith [sq_nonneg (p₂ - 1 / 2)]
  rcases hC with hC | hC <;> norm_num at hA hB hC <;> linarith

end TIO.DynamicPriceCompetition

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Supergames: the theory (Tirole, §6.3.1, pp. 245-247, Exercises 6.2-6.3, pp. 272-273)

Tirole's repeated price game is MWG's repeated Bertrand game (MWG Ch 12, `RepeatedGames`,
`RepeatedBertrand`), and we use its definitions:

* the stage game: firms `ι` (Tirole: two firms, `Fin 2`) of §5.1 with perfect substitutes and
  common marginal cost `c`; the lowest price takes the market and ties split it
  (`bertrandStage x c`, which is Ch 5's `mbProfit` for two firms, `eq_5_1`); prices are
  nonnegative (`SgPrice`) and demand satisfies MWG's `IsBertrandDemand` (continuous, strictly
  decreasing where positive, zero above a choke price), so per-period profits are bounded;
* histories `H_t` (`SgHist`), pure strategies depending on the history (`SgProfile`), the
  present discounted value `∑ δᵗΠⁱ(p_it, p_jt)` from a history (`sgValue`, MWG's `osValue`),
  perfect equilibrium (`IsSgPerfect`, MWG's `IsRepeatedSPNE`; finite horizon `T + 1` periods
  `t = 0, …, T`: `IsSgFinitePerfect`), the trigger strategies of footnote 13 (`sgTrigger`,
  MWG's `nashReversion`) and the discount factor `δ = e^{−rτ}` (`sgDiscount`).

Results:
* `claim_6_3_a`: finite horizon, backward induction: every perfect equilibrium charges `c`
  after every history, and charging `c` always is a perfect equilibrium (bridge to MWG's
  `finite_repeated_bertrand`).
* `claim_6_3_b`: infinite horizon, charging `c` always is a perfect equilibrium (any `n ≥ 2`).
* `claim_6_3_c`, `footnote_6_13`: the trigger strategies at `pᵐ` are a perfect equilibrium iff
  `δ ≥ 1/2`, iff `(Πᵐ/2)(1 + δ + δ² + ⋯) ≥ Πᵐ`; per-period payoffs `Πᵐ/2`.
* `claim_6_3_d`: every `p ∈ [c, pᵐ]` is sustained by trigger strategies for `δ ≥ 1/2` when
  `Π` is nondecreasing on `[0, pᵐ]`, with the deviation gain at most `Π(p)/2` and the loss
  `Π(p)δ/(2(1 − δ))`; `claim_6_3_d_profit`: every industry profit in `[0, Πᵐ]` is an
  equilibrium industry profit (intermediate value theorem).
* `claim_6_3_e` (the folk theorem for this game), `footnote_6_14`, `figure_6_3`,
  `exercise_6_2`: every `(Π¹, Π²)` with `Π¹, Π² > 0`, `Π¹ + Π² ≤ Πᵐ` is EXACTLY the per-period
  payoff of a perfect equilibrium for `δ` close to `1` (via MWG's `proposition_12_AA_5`).
  The Answer's alternating scheme: `exercise_6_2_answer_identity` (the payoff formula),
  `exercise_6_2_answer_limit` (`→ m/(m + n)Π(p)`), `exercise_6_2_answer_approx`.
* `exercise_6_3`: for `δ < 1/2` every perfect equilibrium gives both firms zero profit from
  every history (via MWG's `proposition_12_D_2_part2`); `exercise_6_3_gain` and
  `exercise_6_3_printed_gain` on the Answer's deviation gain (correction).
* `claim_6_3_f`: aggregate profit never exceeds `Πᵐ`; equilibrium profits are nonnegative.
* `claim_6_3_g`: the minmax value is `0` and Bertrand reversion attains it; a path is a perfect
  equilibrium path iff eternal Bertrand reversion sustains it.
* `claim_6_3_h`: `(Πᵐ/2, Πᵐ/2)` is attainable for `δ ≥ 1/2` and Pareto-dominates every other
  symmetric attainable payoff.

Departures (docs/corrections.md): prices are restricted to `p ≥ 0` and demand vanishes above a
choke price (MWG's setting, for bounded payoffs); uniqueness results use `c > 0`; `claim_6_3_d`
assumes `Π` nondecreasing on `[0, pᵐ]` (implied by single-peakedness, `SaSinglePeaked`), and
reads "δ greater than 1/2" as `δ ≥ 1/2`; the Answer to Exercise 6.3 prints the deviation gain
`s₁Π(p)/2`, which should be (in the limit) `s₁Π(p)`.
-/

namespace TIO.DynamicPriceCompetition

open MWG.MarketPower MWG.DynamicGames Function Filter Topology

/-! ### The model (p. 245) -/

/-- The price space of the repeated game: nonnegative prices. -/
abbrev SgPrice := Set.Ici (0 : ℝ)

/-- Histories `H_t = (p_{10}, p_{20}; …; p_{1,t−1}, p_{2,t−1})` (most recent first). -/
abbrev SgHist (ι : Type*) := OSHist fun _ : ι => SgPrice

/-- Pure strategy profiles: each firm's price depends on the history. -/
abbrev SgProfile (ι : Type*) := OSProfile fun _ : ι => SgPrice

/-- The present discounted value `∑_{t ≥ 0} δᵗ Πⁱ(p_it, p_jt)` of firm `i` from the history `h`
on, when the profile `σ` is played (Tirole, p. 245; MWG's `osValue`). -/
noncomputable abbrev sgValue {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ℝ → ℝ) (c : SgPrice)
    (δ : ℝ) (σ : SgProfile ι) (h : SgHist ι) (i : ι) : ℝ :=
  osValue (stageU (bertrandStage x c)) δ σ h i

/-- A perfect equilibrium of the infinitely repeated price game (Tirole, p. 245): at every
history no firm gains by changing its strategy from that date on (MWG's `IsRepeatedSPNE`). -/
abbrev IsSgPerfect {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ℝ → ℝ) (c : SgPrice) (δ : ℝ)
    (σ : SgProfile ι) : Prop :=
  IsRepeatedSPNE (bertrandStage x c) δ σ

/-- A perfect equilibrium of the price game repeated `T + 1` times, `t = 0, …, T`
(Tirole, p. 245; MWG's `IsFiniteRepeatedSPNE` with `T + 1` periods). -/
abbrev IsSgFinitePerfect {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ℝ → ℝ) (c : SgPrice)
    (δ : ℝ) (T : ℕ) (σ : SgProfile ι) : Prop :=
  IsFiniteRepeatedSPNE (bertrandStage x c) δ (T + 1) σ

/-- The trigger strategies of footnote 13 (p. 246) for the price `p`: charge `p` if every
earlier period had all firms at `p`, and `c` otherwise (MWG's `nashReversion`). -/
noncomputable abbrev sgTrigger (ι : Type*) (p c : SgPrice) : SgProfile ι :=
  nashReversion (fun _ => constPrice ι p) (constPrice ι c)

/-- The discount factor `δ = e^{−rτ}` (p. 245): `r` the instantaneous interest rate, `τ` the
real time between periods. -/
noncomputable def sgDiscount (r τ : ℝ) : ℝ := Real.exp (-(r * τ))

/-- The discount factor `e^{−rτ}` lies in `(0, 1)` for `r, τ > 0`, and tends to `1` as the
period length `τ` shrinks (rapid price changes, p. 245). -/
theorem sg_discount {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) :
    0 < sgDiscount r τ ∧ sgDiscount r τ < 1 ∧
      Tendsto (fun s => sgDiscount r s) (𝓝 0) (𝓝 1) := by
  refine ⟨Real.exp_pos _, ?_, ?_⟩
  · unfold sgDiscount
    rw [← Real.exp_zero]
    have := mul_pos hr hτ
    exact Real.exp_lt_exp.2 (by linarith)
  · have hc : Continuous fun s => sgDiscount r s :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
    have := hc.tendsto 0
    simpa [sgDiscount] using this

/-- Per-period profits are bounded (MWG's `bertrandStage_bound`). -/
theorem sg_bound {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar) (c : SgPrice)
    (hpbar : 0 ≤ pbar) :
    ∀ j (p : Fin 2 → SgPrice), |bertrandStage x c j p| ≤ (pbar + c) * x 0 :=
  bertrandStage_bound hx c.2 hpbar

/-- At a common price `p` each firm earns half the industry profit, `Π(p)/2`. -/
theorem sg_stage_const (x : ℝ → ℝ) (c p : SgPrice) (i : Fin 2) :
    bertrandStage x c i (constPrice (Fin 2) p) = saIndustryProfit x c p / 2 := by
  rw [(bertrandStage_update (x := x) (c := c) p p i (by simp)).2.2]
  simp only [saIndustryProfit, Fintype.card_fin, Nat.cast_ofNat]
  ring

/-- Undercutting a common price `p` captures the market: profit `Π(a)`. -/
theorem sg_stage_undercut (x : ℝ → ℝ) (c p a : SgPrice) (i : Fin 2) (h : (a : ℝ) < p) :
    bertrandStage x c i (update (constPrice (Fin 2) p) i a) = saIndustryProfit x c a :=
  (bertrandStage_update (x := x) (c := c) p a i (by simp)).1 h

/-- A firm charging `c` earns nothing, whatever its rival does. -/
theorem sg_stage_cost (x : ℝ → ℝ) (c : SgPrice) (i : Fin 2) (p : Fin 2 → SgPrice) :
    bertrandStage x c i (update p i c) = 0 := by
  simp [bertrandStage, bertrandProfit]

/-- Monopoly by firm 1 (firm 2 prices higher) or by firm 2. -/
theorem sg_stage_lead (x : ℝ → ℝ) (c p q : SgPrice) (h : (p : ℝ) < q) :
    bertrandStage x c 0 ![p, q] = saIndustryProfit x c p ∧ bertrandStage x c 1 ![p, q] = 0 ∧
      bertrandStage x c 0 ![q, p] = 0 ∧ bertrandStage x c 1 ![q, p] = saIndustryProfit x c p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold bertrandStage
    rw [duopoly_profit_lt x c _ (j := 0) (k := 1) (by decide) (by simpa using h)]
    simp [saIndustryProfit]
  · unfold bertrandStage
    exact duopoly_profit_gt x c _ (j := 1) (k := 0) (by simpa using h)
  · unfold bertrandStage
    exact duopoly_profit_gt x c _ (j := 0) (k := 1) (by simpa using h)
  · unfold bertrandStage
    rw [duopoly_profit_lt x c _ (j := 1) (k := 0) (by decide) (by simpa using h)]
    simp [saIndustryProfit]

/-- Aggregate per-period profit is the industry profit at the lowest price, so at most `Πᵐ`. -/
theorem sg_stage_sum_le {x : ℝ → ℝ} {c pm : ℝ} (hpm : IsSaMonopolyPrice x c pm)
    (q : Fin 2 → ℝ) :
    bertrandProfit x c q 0 + bertrandProfit x c q 1 ≤ saIndustryProfit x c pm := by
  rcases lt_trichotomy (q 0) (q 1) with h | h | h
  · rw [duopoly_profit_lt x c q (j := 0) (k := 1) (by decide) h,
      duopoly_profit_gt x c q (j := 1) (k := 0) h, add_zero]
    exact hpm (q 0)
  · rw [duopoly_profit_eq x c q (j := 0) (k := 1) (by decide) h,
      duopoly_profit_eq x c q (j := 1) (k := 0) (by decide) h.symm, ← h]
    have := hpm (q 0)
    unfold saIndustryProfit at this ⊢
    linarith
  · rw [duopoly_profit_gt x c q (j := 0) (k := 1) h,
      duopoly_profit_lt x c q (j := 1) (k := 0) (by decide) h, zero_add]
    exact hpm (q 1)

/-- `osPath` composes: `t + n` periods from `h` are `n` periods from the history after `t`. -/
theorem sg_osPath_add {I : Type*} {A : I → Type*} (σ : OSProfile A) (h : OSHist A) (t n : ℕ) :
    osPath σ h (t + n) = osPath σ (osPath σ h t) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← add_assoc, osPath_succ', osPath_succ', ih]

/-! ### Finite horizon (p. 245) -/

/-- **Claim** (Tirole, §6.3.1, p. 245). With a finite horizon (`T + 1` periods `t = 0, …, T`),
backward induction: in every perfect equilibrium both firms charge `c` after every history
(`p_iT = p_{i,T−1} = ⋯ = c`) and earn zero; and charging `c` always is a perfect equilibrium
(`δ ≥ 0`). The outcome is the Bertrand solution repeated `T + 1` times (MWG's
`finite_repeated_bertrand`, with `c > 0`, `D(c) > 0`). -/
theorem claim_6_3_a {x : ℝ → ℝ} {pbar δ : ℝ} (hx : IsBertrandDemand x pbar) (c : SgPrice)
    (hc : 0 < (c : ℝ)) (hxc : 0 < x c) (T : ℕ) (σ : SgProfile (Fin 2)) :
    (IsSgFinitePerfect x c δ T σ →
      (∀ h : SgHist (Fin 2), h.length ≤ T → osPlay σ h = constPrice (Fin 2) c) ∧
      ∀ h : SgHist (Fin 2), h.length ≤ T + 1 → ∀ j,
        fhValue (bertrandStage (ι := Fin 2) x c) δ σ (T + 1 - h.length) h j = 0) ∧
    (0 ≤ δ → IsSgFinitePerfect x c δ T (fun _ _ => c : SgProfile (Fin 2))) := by
  obtain ⟨h1, h2⟩ := finite_repeated_bertrand (δ := δ) hx c hc hxc (T + 1) σ
  exact ⟨fun hs => ⟨fun h hh => (h1 hs).1 h (Nat.lt_succ_of_le hh), (h1 hs).2⟩, h2⟩

/-! ### Infinite horizon: Bertrand forever and trigger strategies (pp. 245-246) -/

/-- Nash reversion to `q` along the constant path `q` is "play `q` always". -/
theorem sg_nashReversion_const {I : Type*} {A : I → Type*} (q : (i : I) → A i) :
    nashReversion (fun _ => q) q = (fun i _ => q i : OSProfile A) := by
  funext i h
  unfold nashReversion
  split_ifs <;> rfl

/-- **Claim** (Tirole, §6.3.1, p. 245). With an infinite horizon, every firm charging `c` in every
period regardless of the history is a perfect equilibrium (any number `n ≥ 2` of firms), with zero
profits. -/
theorem claim_6_3_b {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ℝ → ℝ} {pbar δ : ℝ}
    (hx : IsBertrandDemand x pbar) (c : SgPrice) (hpbar : 0 ≤ pbar) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (h2 : 2 ≤ Fintype.card ι) :
    IsSgPerfect x c δ (fun _ _ => c : SgProfile ι) ∧
      ∀ h i, sgValue x c δ (fun _ _ => c : SgProfile ι) h i = 0 := by
  constructor
  · have := stage_nash_spne hδ0 hδ1 (bertrandStage_bound hx c.2 hpbar)
      (bertrandStage_nash (ι := ι) hx c h2)
    rw [sg_nashReversion_const] at this
    exact this
  · intro h i
    simp [sgValue, osValue, stageU, bertrandStage, bertrandProfit, osPlay]

/-- **Footnote 13** (Tirole, p. 246). Formally, the trigger strategies are `p_it(H_t) = pᵐ` if
`H_t = (pᵐ, pᵐ; …; pᵐ, pᵐ)` and `p_it(H_t) = c` otherwise. -/
theorem footnote_6_13 (pm c : SgPrice) (t : ℕ) (h : SgHist (Fin 2)) :
    osPlay (sgTrigger (Fin 2) pm c) (pathHist (fun _ => constPrice (Fin 2) pm) t) =
      constPrice (Fin 2) pm ∧
    (h ≠ pathHist (fun _ => constPrice (Fin 2) pm) h.length →
      osPlay (sgTrigger (Fin 2) pm c) h = constPrice (Fin 2) c) :=
  ⟨osPlay_nashReversion_on t, fun hh => osPlay_nashReversion_off hh⟩

/-- The per-period payoff `(1 − δ)∑ δᵗΠⁱ` of the trigger strategies for `p` is `Π(p)/2`. -/
theorem sg_trigger_value {x : ℝ → ℝ} {pbar δ : ℝ} (hx : IsBertrandDemand x pbar) (c p : SgPrice)
    (hpbar : 0 ≤ pbar) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (i : Fin 2) :
    (1 - δ) * sgValue x c δ (sgTrigger (Fin 2) p c) [] i = saIndustryProfit x c p / 2 := by
  have hval := osValue_nashReversion hδ0 hδ1 (sg_bound hx c hpbar)
    (fun _ => constPrice (Fin 2) p) (constPrice (Fin 2) c) i ([] : SgHist (Fin 2))
  have e : ([] : SgHist (Fin 2)) = pathHist (fun _ => constPrice (Fin 2) p) 0 := rfl
  rw [e] at hval
  rw [sgValue, e, hval, nashReversionValue_on, pathValue_const _ hδ0 hδ1, sg_stage_const]
  have : (1 - δ) ≠ 0 := by linarith
  field_simp

/-- **Claim** (Tirole, §6.3.1, p. 246). Let `pᵐ > c` maximise `(p − c)D(p)` with `D(pᵐ) > 0`.
The trigger strategies (charge `pᵐ` while both always have, `c` forever after a deviation) are a
perfect equilibrium iff `δ ≥ 1/2`, which is iff `(Πᵐ/2)(1 + δ + δ² + ⋯) ≥ Πᵐ`; each firm then
earns `Πᵐ/2` per period (MWG's `proposition_12_D_1`). -/
theorem claim_6_3_c {x : ℝ → ℝ} {pbar δ : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpbar : 0 ≤ pbar) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hpm : IsSaMonopolyPrice x c pm)
    (hpc : (c : ℝ) < pm) (hxp : 0 < x pm) :
    (IsSgPerfect x c δ (sgTrigger (Fin 2) pm c) ↔ 1 / 2 ≤ δ) ∧
      (saIndustryProfit x c pm ≤ saIndustryProfit x c pm / 2 * ∑' t : ℕ, δ ^ t ↔ 1 / 2 ≤ δ) ∧
      ∀ i, (1 - δ) * sgValue x c δ (sgTrigger (Fin 2) pm c) [] i = saIndustryProfit x c pm / 2 := by
  refine ⟨proposition_12_D_1 hx c pm hpbar hδ0 hδ1 hpc hxp fun a _ => hpm a, ?_,
    fun i => sg_trigger_value hx c pm hpbar hδ0 hδ1 i⟩
  rw [tsum_geometric_of_lt_one hδ0 hδ1]
  have hR : 0 < saIndustryProfit x c pm := mul_pos (by linarith) hxp
  have h1δ : 0 < 1 - δ := by linarith
  rw [div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- With `Π` nondecreasing on `[0, p]`, a deviation from the common price `p ≥ c` earns at most
`Π(p)` in the deviation period (p. 246). -/
theorem sg_deviation_le {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar) (c p : SgPrice)
    (hcp : (c : ℝ) ≤ p) (hmono : MonotoneOn (saIndustryProfit x c) (Set.Icc 0 (p : ℝ)))
    (i : Fin 2) (a : SgPrice) :
    bertrandStage x c i (update (constPrice (Fin 2) p) i a) ≤ saIndustryProfit x c p := by
  have hP0 : 0 ≤ saIndustryProfit x c p := mul_nonneg (by linarith) (hx.nonneg _)
  rcases lt_trichotomy (a : ℝ) p with h | h | h
  · rw [sg_stage_undercut x c p a i h]
    exact hmono ⟨a.2, h.le⟩ ⟨p.2, le_rfl⟩ h.le
  · have ha : a = constPrice (Fin 2) p i := Subtype.ext h
    rw [ha, update_eq_self, sg_stage_const]
    linarith
  · rw [(bertrandStage_update (x := x) (c := c) p a i (by simp)).2.1 h]
    exact hP0

/-- **Claim** (Tirole, §6.3.1, p. 246). Any price `p ∈ [c, pᵐ]` can be sustained as a
time-invariant equilibrium price by trigger strategies when `δ ≥ 1/2`, provided the industry
profit `Π` is nondecreasing on `[0, pᵐ]` (true under single-peakedness). By conforming a firm
gets `Π(p)/2` per period; a deviation gets at most `Π(p)` in the deviation period, a gain of at
most `Π(p)/2`, and loses `Π(p)δ/(2(1 − δ))` thereafter; for `Π(p) > 0`, the gain is at most the
loss iff `δ ≥ 1/2`. -/
theorem claim_6_3_d {x : ℝ → ℝ} {pbar δ : ℝ} (hx : IsBertrandDemand x pbar) (c pm p : SgPrice)
    (hpbar : 0 ≤ pbar) (hδ : 1 / 2 ≤ δ) (hδ1 : δ < 1)
    (hmono : MonotoneOn (saIndustryProfit x c) (Set.Icc 0 (pm : ℝ))) (hcp : (c : ℝ) ≤ p)
    (hppm : (p : ℝ) ≤ pm) :
    IsSgPerfect x c δ (sgTrigger (Fin 2) p c) ∧
      (∀ i, (1 - δ) * sgValue x c δ (sgTrigger (Fin 2) p c) [] i = saIndustryProfit x c p / 2) ∧
      (∀ i a, bertrandStage x c i (update (constPrice (Fin 2) p) i a) -
        bertrandStage x c i (constPrice (Fin 2) p) ≤ saIndustryProfit x c p / 2) ∧
      (∀ i, δ * sgValue x c δ (sgTrigger (Fin 2) p c) [] i -
        δ * sgValue x c δ (fun _ _ => c : SgProfile (Fin 2)) [] i =
          saIndustryProfit x c p * δ / (2 * (1 - δ))) ∧
      (0 < saIndustryProfit x c p → (saIndustryProfit x c p / 2 ≤
        saIndustryProfit x c p * δ / (2 * (1 - δ)) ↔ 1 / 2 ≤ δ)) := by
  have hδ0 : 0 ≤ δ := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  have hg := sg_bound hx c hpbar
  have hmono' : MonotoneOn (saIndustryProfit x c) (Set.Icc 0 (p : ℝ)) :=
    hmono.mono (Set.Icc_subset_Icc le_rfl hppm)
  have hP0 : 0 ≤ saIndustryProfit x c p := mul_nonneg (by linarith) (hx.nonneg _)
  have hdev := sg_deviation_le hx c p hcp hmono'
  have hV : ∀ i, sgValue x c δ (sgTrigger (Fin 2) p c) [] i =
      saIndustryProfit x c p / 2 / (1 - δ) := fun i => by
    rw [eq_div_iff h1δ.ne', mul_comm, sg_trigger_value hx c p hpbar hδ0 hδ1]
  refine ⟨?_, fun i => sg_trigger_value hx c p hpbar hδ0 hδ1 i, fun i a => ?_, fun i => ?_,
    fun hpos => ?_⟩
  · rw [IsSgPerfect, sgTrigger, nashReversion_spne_iff hδ0 hδ1 hg _
      (bertrandStage_nash hx c (by simp))]
    intro t i a _
    rw [pathValue_const _ hδ0 hδ1]
    simp only [sg_stage_const, saIndustryProfit_self, zero_div, mul_zero, add_zero]
    rw [le_div_iff₀ h1δ]
    have := hdev i a
    nlinarith
  · rw [sg_stage_const]
    linarith [hdev i a]
  · rw [hV, (claim_6_3_b (ι := Fin 2) hx c hpbar hδ0 hδ1 (by simp)).2, mul_zero, sub_zero]
    field_simp
  · rw [le_div_iff₀ (by positivity)]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith

/-- **Claim** (Tirole, §6.3.1, p. 246). Hence any symmetric per-period industry profit
`v ∈ [0, Πᵐ]` (each firm `v/2`) is an equilibrium profit for `δ ≥ 1/2`: by continuity some
`p ∈ [c, pᵐ]` has `Π(p) = v`. -/
theorem claim_6_3_d_profit {x : ℝ → ℝ} {pbar δ : ℝ} (hx : IsBertrandDemand x pbar)
    (c pm : SgPrice) (hpbar : 0 ≤ pbar) (hδ : 1 / 2 ≤ δ) (hδ1 : δ < 1)
    (hmono : MonotoneOn (saIndustryProfit x c) (Set.Icc 0 (pm : ℝ))) (hcpm : (c : ℝ) ≤ pm)
    {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ saIndustryProfit x c pm) :
    ∃ p : SgPrice, (c : ℝ) ≤ p ∧ (p : ℝ) ≤ pm ∧ saIndustryProfit x c p = v ∧
      IsSgPerfect x c δ (sgTrigger (Fin 2) p c) ∧
      ∀ i, (1 - δ) * sgValue x c δ (sgTrigger (Fin 2) p c) [] i = v / 2 := by
  have hcont : Continuous (saIndustryProfit x c) :=
    (continuous_id.sub continuous_const).mul hx.cont
  have hivt := intermediate_value_Icc hcpm hcont.continuousOn
  rw [saIndustryProfit_self] at hivt
  obtain ⟨p, ⟨hp1, hp2⟩, hpv⟩ := hivt ⟨hv0, hv⟩
  set q : SgPrice := ⟨p, le_trans c.2 hp1⟩
  obtain ⟨h1, h2, -⟩ := claim_6_3_d hx c pm q hpbar hδ hδ1 hmono hp1 hp2
  refine ⟨q, hp1, hp2, hpv, h1, fun i => ?_⟩
  rw [h2 i]
  change saIndustryProfit x c p / 2 = v / 2
  rw [hpv]

/-! ### Profits: upper and lower bounds (p. 247) -/

/-- In a perfect equilibrium each firm's continuation profit is nonnegative after every history:
charging `c` forever guarantees zero. -/
theorem sg_value_nonneg {x : ℝ → ℝ} {δ : ℝ} (c : SgPrice) {σ : SgProfile (Fin 2)}
    (hσ : IsSgPerfect x c δ σ) (h : SgHist (Fin 2)) (i : Fin 2) : 0 ≤ sgValue x c δ σ h i := by
  have hdev := hσ i (fun _ => c) h
  have h0 : osValue (stageU (bertrandStage (ι := Fin 2) x c)) δ (update σ i fun _ => c) h i =
      0 := by
    unfold osValue
    simp [stageU, osPlay_update, sg_stage_cost]
  rw [h0] at hdev
  exact hdev

/-- **Claim** (Tirole, §6.3.1, p. 247). "Everything is an equilibrium" is bounded by two facts:
(i) for any strategies whatever, aggregate per-period profit cannot exceed `Πᵐ`; (ii) in a
perfect equilibrium each firm's profit from every history is nonnegative, since a firm can
always guarantee itself zero (here: by charging `c`). -/
theorem claim_6_3_f {x : ℝ → ℝ} {pbar δ : ℝ} (hx : IsBertrandDemand x pbar) (c : SgPrice)
    {pm : ℝ} (hpm : IsSaMonopolyPrice x c pm) (hpbar : 0 ≤ pbar) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (∀ (σ : SgProfile (Fin 2)) h,
      (1 - δ) * (sgValue x c δ σ h 0 + sgValue x c δ σ h 1) ≤ saIndustryProfit x c pm) ∧
    ∀ σ : SgProfile (Fin 2), IsSgPerfect x c δ σ → ∀ h i, 0 ≤ sgValue x c δ σ h i := by
  have hg := stageU_bound (sg_bound hx c hpbar)
  have h1δ : 0 < 1 - δ := by linarith
  constructor
  · intro σ h
    have hs := fun i => osValue_summable hδ0 hδ1 hg σ h i
    have hsum : sgValue x c δ σ h 0 + sgValue x c δ σ h 1 ≤ ∑' n : ℕ, δ ^ n *
        saIndustryProfit x c pm := by
      simp only [sgValue, osValue]
      rw [← (hs 0).tsum_add (hs 1)]
      refine ((hs 0).add (hs 1)).tsum_le_tsum (fun n => ?_)
        ((summable_geometric_of_lt_one hδ0 hδ1).mul_right _)
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        (sg_stage_sum_le hpm fun k => (osPlay σ (osPath σ h n) k : ℝ)) (pow_nonneg hδ0 n)
    rw [tsum_mul_right, tsum_geometric_of_lt_one hδ0 hδ1] at hsum
    have := mul_le_mul_of_nonneg_left hsum h1δ.le
    rwa [← mul_assoc, mul_inv_cancel₀ h1δ.ne', one_mul] at this
  · exact fun σ hσ h i => sg_value_nonneg c hσ h i

/-! ### The folk theorem (p. 246, footnote 14, Figure 6.3, Exercise 6.2) -/

/-- **Footnote 14** (Tirole, p. 246). Multiplying by `1 − δ` normalises the intertemporal payoff
to a per-period equivalent: a constant stream `Πⁱ` gives `(1 − δ)∑ δᵗΠⁱ = Πⁱ`. -/
theorem footnote_6_14 {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (v : ℝ) :
    (1 - δ) * ∑' t : ℕ, δ ^ t * v = v := by
  rw [tsum_mul_right, tsum_geometric_of_lt_one hδ0 hδ1]
  have : (1 - δ) ≠ 0 := by linarith
  field_simp

/-- **Claim: the folk theorem for the repeated price game** (Tirole, §6.3.1, p. 246). Let `pᵐ`
have `Πᵐ = Π(pᵐ) > 0`. Every pair `(Π¹, Π²)` with `Π¹ > 0`, `Π² > 0`, `Π¹ + Π² ≤ Πᵐ` is a
per-period equilibrium payoff for `δ` close to `1`: there is `δ̲ < 1` such that for every
`δ ∈ (δ̲, 1)` some perfect equilibrium has `(1 − δ)∑ δᵗΠⁱ(p_it, p_jt) = Πⁱ` exactly. (Proof:
`(Π¹, Π²)` is a convex combination of the stage payoffs `(Πᵐ, 0)`, `(0, Πᵐ)`, `(0, 0)`, and
Bertrand pricing holds each firm to `0`; MWG's `proposition_12_AA_5`.) -/
theorem claim_6_3_e {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpbar : 0 ≤ pbar) (hpos : 0 < saIndustryProfit x c pm) {v : Fin 2 → ℝ}
    (hv : ∀ i, 0 < v i) (hsum : v 0 + v 1 ≤ saIndustryProfit x c pm) :
    ∃ δ₀ < 1, ∀ δ, δ₀ < δ → δ < 1 → ∃ σ : SgProfile (Fin 2),
      IsSgPerfect x c δ σ ∧ ∀ i, (1 - δ) * sgValue x c δ σ [] i = v i := by
  have hS : saIndustryProfit x c pm ≠ 0 := hpos.ne'
  set pm' : SgPrice := ⟨pm + 1, by have := pm.2; simp only [Set.mem_Ici] at this ⊢; linarith⟩
  have hlt : (pm : ℝ) < pm' := by simp [pm']
  obtain ⟨hA0, hA1, hB0, hB1⟩ := sg_stage_lead x c pm pm' hlt
  have hg := sg_bound hx c hpbar
  have hmm : ∀ i (b : SgPrice),
      bertrandStage x c i (update (constPrice (Fin 2) c) i b) ≤ (fun _ => (0 : ℝ)) i := by
    intro i b
    have := bertrandStage_nash (ι := Fin 2) hx c (by simp) i b
    rwa [sg_stage_const, saIndustryProfit_self, zero_div] at this
  have hc0 : ∀ i, bertrandStage x c i (constPrice (Fin 2) c) = 0 := fun i => by
    rw [sg_stage_const, saIndustryProfit_self, zero_div]
  rcases lt_or_eq_of_le hsum with hlt' | heq
  · obtain ⟨δ₀, hδ₀, H⟩ := proposition_12_AA_5 (n := 2) hg (constPrice (Fin 2) c) _ hmm
      ![![(pm : SgPrice), pm'], ![pm', pm], constPrice (Fin 2) c]
      ![v 0 / saIndustryProfit x c pm, v 1 / saIndustryProfit x c pm,
        1 - v 0 / saIndustryProfit x c pm - v 1 / saIndustryProfit x c pm]
      (fun l => by
        fin_cases l
        · exact div_pos (hv 0) hpos
        · exact div_pos (hv 1) hpos
        · simp only [Fin.reduceFinMk, Matrix.cons_val]
          rw [sub_sub, ← add_div, sub_pos, div_lt_one hpos]
          exact hlt')
      (by simp [Fin.sum_univ_three]) v
      (fun i => by
        fin_cases i
        · simp [Fin.sum_univ_three, hA0, hB0, hc0, hS]
        · simp [Fin.sum_univ_three, hA1, hB1, hc0, hS])
      (fun i => hv i)
    exact ⟨δ₀, hδ₀, H⟩
  · obtain ⟨δ₀, hδ₀, H⟩ := proposition_12_AA_5 (n := 1) hg (constPrice (Fin 2) c) _ hmm
      ![![(pm : SgPrice), pm'], ![pm', pm]]
      ![v 0 / saIndustryProfit x c pm, v 1 / saIndustryProfit x c pm]
      (fun l => by
        fin_cases l
        · exact div_pos (hv 0) hpos
        · exact div_pos (hv 1) hpos)
      (by
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
        simp only [Fin.isValue, Matrix.cons_val_zero, Fin.succ_zero_eq_one, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, add_zero]
        rw [← add_div, heq, div_self hS])
      v
      (fun i => by
        fin_cases i
        · simp [Fin.sum_univ_two, hA0, hB0, hS]
        · simp [Fin.sum_univ_two, hA1, hB1, hS])
      (fun i => hv i)
    exact ⟨δ₀, hδ₀, H⟩

/-- **Exercise 6.2** (Tirole, p. 247). Any payoff `(Π¹, Π²)` with `Π¹ > 0`, `Π² > 0`,
`Π¹ + Π² ≤ Πᵐ` is an equilibrium (per-period) payoff for `δ` close to `1`, exactly (not only
approximately, as in the Answer, p. 272). -/
theorem exercise_6_2 {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpbar : 0 ≤ pbar) (hpos : 0 < saIndustryProfit x c pm) {v : Fin 2 → ℝ}
    (hv : ∀ i, 0 < v i) (hsum : v 0 + v 1 ≤ saIndustryProfit x c pm) :
    ∃ δ₀ < 1, ∀ δ, δ₀ < δ → δ < 1 → ∃ σ : SgProfile (Fin 2),
      IsSgPerfect x c δ σ ∧ ∀ i, (1 - δ) * sgValue x c δ σ [] i = v i :=
  claim_6_3_e hx c pm hpbar hpos hv hsum

/-- **Figure 6.3** (Tirole, p. 246). The attainable per-period payoffs for `δ` close to `1`: every
perfect equilibrium per-period payoff lies in the triangle `Π¹, Π² ≥ 0`, `Π¹ + Π² ≤ Πᵐ`, and
every point of it with `Π¹, Π² > 0` is attained for `δ` close to `1`. -/
theorem figure_6_3 {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpbar : 0 ≤ pbar) (hpm : IsSaMonopolyPrice x c pm) (hpos : 0 < saIndustryProfit x c pm) :
    (∀ δ, 0 ≤ δ → δ < 1 → ∀ σ : SgProfile (Fin 2), IsSgPerfect x c δ σ → ∀ h,
      0 ≤ (1 - δ) * sgValue x c δ σ h 0 ∧ 0 ≤ (1 - δ) * sgValue x c δ σ h 1 ∧
      (1 - δ) * sgValue x c δ σ h 0 + (1 - δ) * sgValue x c δ σ h 1 ≤
        saIndustryProfit x c pm) ∧
    ∀ v : Fin 2 → ℝ, (∀ i, 0 < v i) → v 0 + v 1 ≤ saIndustryProfit x c pm →
      ∃ δ₀ < 1, ∀ δ, δ₀ < δ → δ < 1 → ∃ σ : SgProfile (Fin 2),
        IsSgPerfect x c δ σ ∧ ∀ i, (1 - δ) * sgValue x c δ σ [] i = v i := by
  refine ⟨fun δ hδ0 hδ1 σ hσ h => ?_, fun v hv hsum => claim_6_3_e hx c pm hpbar hpos hv hsum⟩
  obtain ⟨hA, hB⟩ := claim_6_3_f hx c hpm hpbar hδ0 hδ1
  have h1δ : 0 ≤ 1 - δ := by linarith
  refine ⟨mul_nonneg h1δ (hB σ hσ h 0), mul_nonneg h1δ (hB σ hσ h 1), ?_⟩
  rw [← mul_add]
  exact hA σ h

/-! ### The Answer to Exercise 6.2: taking turns (p. 272) -/

/-- The Answer's alternating outcome path: in each cycle of `m + n` periods, firm 1 serves the
market at `p` for `m` periods while firm 2 charges `p' > p`, then the roles swap for `n`
periods. -/
def sgAltPath (m n : ℕ) (p p' : SgPrice) : ℕ → Fin 2 → SgPrice :=
  fun t => if t % (m + n) < m then ![p, p'] else ![p', p]

/-- **Exercise 6.2, the Answer's identity** (Tirole, p. 272). Along the alternating path firm 1's
per-period payoff is
`(1 − δ)Π(p)[(1 + ⋯ + δ^{m−1}) + (δ^{m+n} + ⋯ + δ^{2m+n−1}) + ⋯]
  = (1 + ⋯ + δ^{m−1})/(1 + ⋯ + δ^{n+m−1}) · Π(p)`. -/
theorem exercise_6_2_answer_identity {x : ℝ → ℝ} {pbar δ : ℝ} (hx : IsBertrandDemand x pbar)
    (c p p' : SgPrice) (hpbar : 0 ≤ pbar) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hpp : (p : ℝ) < p')
    {m n : ℕ} (hmn : 0 < m + n) :
    (1 - δ) * pathValue (bertrandStage (ι := Fin 2) x c) δ (sgAltPath m n p p') 0 0 =
      (∑ k ∈ Finset.range m, δ ^ k) / (∑ k ∈ Finset.range (m + n), δ ^ k) *
        saIndustryProfit x c p := by
  set g := bertrandStage (ι := Fin 2) x c with hgdef
  set Q := sgAltPath m n p p' with hQdef
  have hg := sg_bound hx c hpbar
  have hQ : ∀ s, Q (s + (m + n)) = Q s := fun s => by
    simp only [hQdef, sgAltPath, Nat.add_mod_right]
  have hper : pathValue g δ Q (0 + (m + n)) 0 = pathValue g δ Q 0 0 := by
    unfold pathValue
    refine tsum_congr fun k => ?_
    rw [show 0 + (m + n) + k = k + (m + n) by ring, hQ, zero_add]
  have hiter : ∀ N t, pathValue g δ Q t 0 = ∑ k ∈ Finset.range N, δ ^ k * g 0 (Q (t + k)) +
      δ ^ N * pathValue g δ Q (t + N) 0 := by
    intro N
    induction N with
    | zero => intro t; simp
    | succ N ih =>
      intro t
      rw [ih t, Finset.sum_range_succ, pathValue_succ hδ0 hδ1 hg Q (t + N) 0,
        show t + (N + 1) = t + N + 1 by ring]
      ring
  have hstage : ∀ k, k < m + n → g 0 (Q k) = if k < m then saIndustryProfit x c p else 0 := by
    intro k hk
    simp only [hQdef, sgAltPath, Nat.mod_eq_of_lt hk]
    split_ifs
    · exact (sg_stage_lead x c p p' hpp).1
    · exact (sg_stage_lead x c p p' hpp).2.2.1
  have hsum : ∑ k ∈ Finset.range (m + n), δ ^ k * g 0 (Q (0 + k)) =
      saIndustryProfit x c p * ∑ k ∈ Finset.range m, δ ^ k := by
    rw [Finset.sum_range_add, Finset.mul_sum]
    have h2 : ∑ k ∈ Finset.range n, δ ^ (m + k) * g 0 (Q (0 + (m + k))) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [zero_add, hstage (m + k) (by omega)]
      simp
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [zero_add, hstage k (by omega)]
    simp only [hk, ↓reduceIte]
    ring
  have e1 := hiter (m + n) 0
  rw [hsum, hper] at e1
  have e2 := geom_sum_mul δ (m + n)
  have hSL : 0 < ∑ k ∈ Finset.range (m + n), δ ^ k :=
    Finset.sum_pos' (fun k _ => pow_nonneg hδ0 k) ⟨0, by simp; omega, by simp⟩
  rw [div_mul_eq_mul_div, eq_div_iff hSL.ne']
  linear_combination (-pathValue g δ Q 0 0) * e2 + e1

/-- **Exercise 6.2, the Answer's limit** (Tirole, p. 272): `(1 + ⋯ + δ^{m−1})/(1 + ⋯ + δ^{n+m−1})`
tends to `m/(m + n)` as `δ → 1`. -/
theorem exercise_6_2_answer_limit (m n : ℕ) (hmn : 0 < m + n) :
    Tendsto (fun δ : ℝ => (∑ k ∈ Finset.range m, δ ^ k) / (∑ k ∈ Finset.range (m + n), δ ^ k))
      (𝓝 1) (𝓝 ((m : ℝ) / ((m : ℝ) + n))) := by
  have hc : ∀ N : ℕ, Tendsto (fun δ : ℝ => ∑ k ∈ Finset.range N, δ ^ k) (𝓝 1) (𝓝 (N : ℝ)) := by
    intro N
    have hcont : Continuous fun δ : ℝ => ∑ k ∈ Finset.range N, δ ^ k :=
      continuous_finsetSum _ fun k _ => continuous_pow k
    simpa using hcont.tendsto 1
  have h2 := hc (m + n)
  push_cast at h2
  have hne : (m : ℝ) + n ≠ 0 := by
    have : (0 : ℝ) < (m : ℝ) + n := by exact_mod_cast hmn
    exact this.ne'
  exact (hc m).div h2 hne

/-- Rational approximation of a share (Tirole, p. 272: "any real number can be approximated as
closely as is wished by a rational number"): for `α ∈ (0, 1)` and `ε > 0` there are `m, n ≥ 1`
with `|m/(m + n) − α| < ε`. -/
theorem sg_share_approx {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ |(m : ℝ) / ((m : ℝ) + n) - α| < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / ε) (max (2 / (1 - α)) (2 / α)))
  have hN1 : 1 / ε < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hN2 : 2 / (1 - α) < N := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN3 : 2 / α < N := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN1
  have h1α : 0 < 1 - α := by linarith
  have hb2 : 2 < (1 - α) * N := by rw [div_lt_iff₀ h1α] at hN2; linarith
  have hb3 : 2 < α * N := by rw [div_lt_iff₀ hα0] at hN3; linarith
  have hb1 : 1 < ε * N := by rw [div_lt_iff₀ hε] at hN1; linarith
  set m := ⌈α * N⌉₊ with hm
  have hm1 : α * N ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) < α * N + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmN : m < N := by
    have : (m : ℝ) < N := by linarith
    exact_mod_cast this
  refine ⟨m, N - m, ?_, by omega, ?_⟩
  · have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  · rw [Nat.cast_sub hmN.le, add_sub_cancel, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
      lt_div_iff₀ hNpos, div_lt_iff₀ hNpos]
    constructor <;> nlinarith

/-- **Exercise 6.2, the Answer's approximation** (Tirole, p. 272). Let `0 < Π(p)` and `α ∈ (0, 1)`.
For every `ε > 0` there are `m, n ≥ 1` such that, for all `δ < 1` close to `1`, firm 1's
per-period payoff along the alternating path is within `ε` of `αΠ(p)`. -/
theorem exercise_6_2_answer_approx {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar)
    (c p p' : SgPrice) (hpbar : 0 ≤ pbar) (hpp : (p : ℝ) < p')
    (hP : 0 < saIndustryProfit x c p) {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ ∀ᶠ δ in 𝓝[<] 1,
      |(1 - δ) * pathValue (bertrandStage (ι := Fin 2) x c) δ (sgAltPath m n p p') 0 0 -
        α * saIndustryProfit x c p| < ε := by
  set P := saIndustryProfit x c p with hPdef
  obtain ⟨m, n, hm, hn, happ⟩ := sg_share_approx hα0 hα1 (by positivity : 0 < ε / (2 * P))
  refine ⟨m, n, hm, hn, ?_⟩
  have hmn : 0 < m + n := by omega
  have hlim0 : Tendsto (fun δ : ℝ => (∑ k ∈ Finset.range m, δ ^ k) /
      (∑ k ∈ Finset.range (m + n), δ ^ k)) (𝓝[<] (1 : ℝ)) (𝓝 ((m : ℝ) / ((m : ℝ) + n))) :=
    (exercise_6_2_answer_limit m n hmn).mono_left nhdsWithin_le_nhds
  have hlim := hlim0.mul_const P
  have hev1 : ∀ᶠ δ in 𝓝[<] (1 : ℝ),
      |(∑ k ∈ Finset.range m, δ ^ k) / (∑ k ∈ Finset.range (m + n), δ ^ k) * P -
        (m : ℝ) / ((m : ℝ) + n) * P| < ε / 2 :=
    (Metric.tendsto_nhds.1 hlim) (ε / 2) (by positivity) |>.mono fun δ hδ => by
      rwa [Real.dist_eq] at hδ
  have hev2 : ∀ᶠ δ in 𝓝[<] (1 : ℝ), δ ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT (by norm_num)
  filter_upwards [hev1, hev2] with δ h1 h2
  rw [exercise_6_2_answer_identity hx c p p' hpbar h2.1.le h2.2 hpp hmn]
  have h3 : |(m : ℝ) / ((m : ℝ) + n) * P - α * P| < ε / 2 := by
    rw [← sub_mul, abs_mul, abs_of_pos hP]
    calc |(m : ℝ) / ((m : ℝ) + n) - α| * P < ε / (2 * P) * P :=
          mul_lt_mul_of_pos_right happ hP
      _ = ε / 2 := by field_simp
  calc _ ≤ |(∑ k ∈ Finset.range m, δ ^ k) / (∑ k ∈ Finset.range (m + n), δ ^ k) * P -
        (m : ℝ) / ((m : ℝ) + n) * P| + |(m : ℝ) / ((m : ℝ) + n) * P - α * P| :=
          abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h3
    _ = ε := by ring

/-! ### Exercise 6.3: impatient firms (pp. 247, 272) -/

/-- **Exercise 6.3** (Tirole, p. 247). For `δ < 1/2` the only (pure-strategy) perfect equilibrium
profit is the competitive one: in every perfect equilibrium, from every history, each firm earns
zero in every period, hence zero in present value (MWG's `proposition_12_D_2_part2`: the lowest
price is `c` in every period; assumes `c > 0`, `D(c) > 0`). -/
theorem exercise_6_3 {x : ℝ → ℝ} {pbar δ : ℝ} (hx : IsBertrandDemand x pbar) (c : SgPrice)
    (hc : 0 < (c : ℝ)) (hxc : 0 < x c) (hpbar : 0 ≤ pbar) (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    {σ : SgProfile (Fin 2)} (hσ : IsSgPerfect x c δ σ) (h : SgHist (Fin 2)) (i : Fin 2) :
    sgValue x c δ σ h i = 0 ∧ ∀ t, bertrandStage x c i (osPlay σ (osPath σ h t)) = 0 := by
  have hzero : ∀ t, bertrandStage x c i (osPlay σ (osPath σ h t)) = 0 := by
    intro t
    have hmin := proposition_12_D_2_part2 hx c hc hxc hpbar hδ0 hδ hσ h t
    set P := osPlay σ (osPath σ h t) with hP
    have hle : (c : ℝ) ≤ P i := by
      rw [← hmin]
      fin_cases i
      exacts [min_le_left _ _, min_le_right _ _]
    by_cases hPi : (P i : ℝ) = c
    · simp [bertrandStage, bertrandProfit, hPi]
    · obtain ⟨k, hk⟩ : ∃ k, (P k : ℝ) = c := by
        rcases min_choice (P 0 : ℝ) (P 1) with e | e
        · exact ⟨0, by rw [← e]; exact hmin⟩
        · exact ⟨1, by rw [← e]; exact hmin⟩
      have hlt : (P k : ℝ) < P i := by
        rw [hk]
        exact lt_of_le_of_ne hle fun e => hPi e.symm
      unfold bertrandStage
      exact duopoly_profit_gt x c _ (j := i) (k := k) hlt
  refine ⟨?_, hzero⟩
  simp only [sgValue, osValue, stageU, hzero, mul_zero, tsum_zero]

/-- **The Answer to Exercise 6.3: the deviation gain** (Tirole, p. 272). If firm 1 charges the
lowest price `p` with market share `s₁` (firm 2 earning `(1 − s₁)Π(p)`), firm 2's gain from
undercutting slightly tends to `s₁Π(p)` as its price rises to `p` (it captures the whole market).
The Answer prints `s₁Π(p)/2`; see `exercise_6_3_printed_gain`. -/
theorem exercise_6_3_gain {x : ℝ → ℝ} (hx : Continuous x) (c p s : ℝ) :
    Tendsto (fun a => saIndustryProfit x c a - (1 - s) * saIndustryProfit x c p) (𝓝[<] p)
      (𝓝 (s * saIndustryProfit x c p)) := by
  have h1 : Tendsto (saIndustryProfit x c) (𝓝[<] p) (𝓝 (saIndustryProfit x c p)) :=
    (((continuous_id.sub continuous_const).mul hx).tendsto p).mono_left nhdsWithin_le_nhds
  have := h1.sub_const ((1 - s) * saIndustryProfit x c p)
  rwa [show saIndustryProfit x c p - (1 - s) * saIndustryProfit x c p =
    s * saIndustryProfit x c p by ring] at this

/-- **The Answer to Exercise 6.3, the contradiction** (Tirole, p. 272). With the corrected gain
`G ≥ Π̄ − ε` the Answer's contradiction goes through: for `δ < 1/2` and `Π̄ > 0` there is `ε > 0`
with `Π̄δ/(1 − δ) < Π̄ − ε`. With the printed gain `G/2` it does not: at `δ = 2/5 < 1/2`, for every
`Π̄ > 0` and `G ≤ Π̄`, `G/2 < Π̄δ/(1 − δ)`. -/
theorem exercise_6_3_printed_gain :
    (∀ δ Pbar : ℝ, 0 ≤ δ → δ < 1 / 2 → 0 < Pbar →
      ∃ ε > 0, Pbar * (δ / (1 - δ)) < Pbar - ε) ∧
    ∀ Pbar G : ℝ, 0 < Pbar → G ≤ Pbar → G / 2 < Pbar * ((2 / 5) / (1 - 2 / 5)) := by
  refine ⟨fun δ Pbar hδ0 hδ hP => ?_, fun Pbar G hP hG => by norm_num; linarith⟩
  have h1δ : 0 < 1 - δ := by linarith
  have hq : δ / (1 - δ) < 1 := by rw [div_lt_one h1δ]; linarith
  refine ⟨Pbar * (1 - δ / (1 - δ)) / 2, by have := sub_pos.2 hq; positivity, ?_⟩
  nlinarith

/-! ### Maximal punishments and focal equilibria (p. 247) -/

/-- The minmax value of each firm in the price game is `0`. -/
theorem sg_minimax {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar) (c : SgPrice)
    (hpbar : 0 ≤ pbar) (i : Fin 2) : minimaxValue (bertrandStage (ι := Fin 2) x c) i = 0 := by
  have hg := sg_bound hx c hpbar
  have : Nonempty SgPrice := ⟨c⟩
  have hbdd : BddBelow (Set.range fun q : Fin 2 → SgPrice =>
      bestReplyValue (bertrandStage (ι := Fin 2) x c) i q) :=
    ⟨-((pbar + c) * x 0), fun _ ⟨q, hq⟩ => hq ▸ bestReplyValue_ge hg i q⟩
  apply le_antisymm
  · refine (ciInf_le hbdd (constPrice (Fin 2) c)).trans (ciSup_le fun a => ?_)
    have := bertrandStage_nash (ι := Fin 2) hx c (by simp) i a
    rwa [sg_stage_const, saIndustryProfit_self, zero_div] at this
  · refine le_ciInf fun q => ?_
    have := le_bestReplyValue hg i q c
    rwa [sg_stage_cost] at this

/-- **Claim** (Tirole, §6.3.1, Remark, p. 247). Maximal punishments are the competitive Bertrand
equilibrium: each firm's minmax value is `0` (it can guarantee `0` by pricing at `c` or above,
and rivals pricing at `c` hold it to at most `0`), and eternal Bertrand reversion gives exactly
`0`. Hence, to check that a behaviour is sustainable it suffices to punish any deviation by
eternal reversion to Bertrand: an outcome path `Q` is the path of some perfect equilibrium iff
Nash (Bertrand) reversion along `Q` is a perfect equilibrium. -/
theorem claim_6_3_g {x : ℝ → ℝ} {pbar δ : ℝ} (hx : IsBertrandDemand x pbar) (c : SgPrice)
    (hpbar : 0 ≤ pbar) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (Q : ℕ → Fin 2 → SgPrice) :
    (∀ i, minimaxValue (bertrandStage (ι := Fin 2) x c) i = 0) ∧
    (∀ h i, sgValue x c δ (fun _ _ => c : SgProfile (Fin 2)) h i = 0) ∧
    ((∃ σ : SgProfile (Fin 2), IsSgPerfect x c δ σ ∧ ∀ t, osPlay σ (osPath σ [] t) = Q t) ↔
      IsSgPerfect x c δ (nashReversion Q (constPrice (Fin 2) c))) := by
  have hg := sg_bound hx c hpbar
  have hqs := bertrandStage_nash (ι := Fin 2) hx c (by simp)
  have hc0 : ∀ i, bertrandStage x c i (constPrice (Fin 2) c) = 0 := fun i => by
    rw [sg_stage_const, saIndustryProfit_self, zero_div]
  refine ⟨sg_minimax hx c hpbar, (claim_6_3_b (ι := Fin 2) hx c hpbar hδ0 hδ1 (by simp)).2,
    ⟨fun ⟨σ, hσ, hQ⟩ => ?_, fun hrev => ⟨_, hrev, fun t => ?_⟩⟩⟩
  · rw [IsSgPerfect, nashReversion_spne_iff hδ0 hδ1 hg Q hqs]
    intro t i a _
    rw [hc0, zero_div, mul_zero, add_zero]
    have hos := (oneShot_deviation_principle_discounted_iff hδ0 hδ1 (stageU_bound hg) σ).1 hσ i
      (osPath σ [] t) a
    have hnn : 0 ≤ osValue (stageU (bertrandStage (ι := Fin 2) x c)) δ σ
        (update (Q t) i a :: osPath σ [] t) i :=
      sg_value_nonneg c hσ (update (Q t) i a :: osPath σ [] t) i
    have hval : osValue (stageU (bertrandStage (ι := Fin 2) x c)) δ σ (osPath σ [] t) i =
        pathValue (bertrandStage (ι := Fin 2) x c) δ Q t i := by
      unfold osValue pathValue
      refine tsum_congr fun n => ?_
      rw [← sg_osPath_add, hQ (t + n)]
      rfl
    rw [hval, hQ t] at hos
    have := mul_nonneg hδ0 hnn
    simp only [stageU] at hos
    linarith
  · have hpath : ∀ t, osPath (nashReversion Q (constPrice (Fin 2) c)) [] t = pathHist Q t := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => rw [osPath_succ', ih, osPlay_nashReversion_on]; rfl
    rw [hpath, osPlay_nashReversion_on]

/-- **Claim** (Tirole, §6.3.1, p. 247). The symmetric, Pareto-optimal focal equilibrium: for
`δ ≥ 1/2` the trigger strategies at `pᵐ` give each firm `Πᵐ/2` per period; no strategies
whatever give both firms the same per-period payoff above `Πᵐ/2`; and `(Πᵐ/2, Πᵐ/2)` is Pareto
optimal (any strategies giving both firms at least `Πᵐ/2` give exactly `Πᵐ/2`). -/
theorem claim_6_3_h {x : ℝ → ℝ} {pbar δ : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpbar : 0 ≤ pbar) (hδ : 1 / 2 ≤ δ) (hδ1 : δ < 1) (hpm : IsSaMonopolyPrice x c pm)
    (hpc : (c : ℝ) < pm) (hxp : 0 < x pm) :
    IsSgPerfect x c δ (sgTrigger (Fin 2) pm c) ∧
    (∀ i, (1 - δ) * sgValue x c δ (sgTrigger (Fin 2) pm c) [] i = saIndustryProfit x c pm / 2) ∧
    (∀ (σ : SgProfile (Fin 2)) h w, (∀ i, (1 - δ) * sgValue x c δ σ h i = w) →
      w ≤ saIndustryProfit x c pm / 2) ∧
    ∀ (σ : SgProfile (Fin 2)) h,
      (∀ i, saIndustryProfit x c pm / 2 ≤ (1 - δ) * sgValue x c δ σ h i) →
      ∀ i, (1 - δ) * sgValue x c δ σ h i = saIndustryProfit x c pm / 2 := by
  have hδ0 : 0 ≤ δ := by linarith
  obtain ⟨h1, -, h3⟩ := claim_6_3_c hx c pm hpbar hδ0 hδ1 hpm hpc hxp
  have hA := (claim_6_3_f hx c hpm hpbar hδ0 hδ1).1
  refine ⟨h1.2 hδ, h3, fun σ h w hw => ?_, fun σ h hge i => ?_⟩
  · have := hA σ h
    rw [mul_add, hw 0, hw 1] at this
    linarith
  · have := hA σ h
    rw [mul_add] at this
    have h0 := hge 0
    have h1' := hge 1
    fin_cases i
    · simp only [Fin.zero_eta]; linarith
    · simp only [Fin.mk_one]; linarith

/-! ### A concrete example -/

/-- The hypotheses used above hold for the linear demand `D(p) = max{0, 10 − p}` with `c = 1`:
it is a Bertrand demand (choke price `10`), `pᵐ = 11/2` is the monopoly price with
`Πᵐ = 81/4`, `Π` is nondecreasing on `[0, pᵐ]`, and `D(c) > 0`. -/
theorem sg_instance :
    IsBertrandDemand (bcLinDemand 10) 10 ∧ IsSaMonopolyPrice (bcLinDemand 10) 1 (11 / 2) ∧
      MonotoneOn (saIndustryProfit (bcLinDemand 10) 1) (Set.Icc 0 (11 / 2)) ∧
      saIndustryProfit (bcLinDemand 10) 1 (11 / 2) = 81 / 4 ∧ 0 < bcLinDemand 10 1 := by
  have hm : saIndustryProfit (bcLinDemand 10) 1 (11 / 2) = 81 / 4 := by
    simp only [saIndustryProfit, bcLinDemand]
    norm_num
  refine ⟨bcLinDemand_isBertrand 10, fun p => ?_, fun a ha b hb hab => ?_, hm, ?_⟩
  · rw [hm]
    simp only [saIndustryProfit, bcLinDemand]
    rcases le_total (10 - p) 0 with h | h
    · rw [max_eq_left h]; norm_num
    · rw [max_eq_right h]; nlinarith [sq_nonneg (p - 11 / 2)]
  · simp only [saIndustryProfit, bcLinDemand]
    have ha' : (0 : ℝ) ≤ 10 - a := by linarith [ha.2]
    have hb' : (0 : ℝ) ≤ 10 - b := by linarith [hb.2]
    rw [max_eq_right ha', max_eq_right hb']
    nlinarith [mul_nonneg (sub_nonneg.2 hab) (by linarith [ha.2, hb.2] : (0 : ℝ) ≤ 11 - a - b)]
  · simp only [bcLinDemand]
    norm_num

/-- The monopoly price `11/2` for `D(p) = max{0, 10 − p}`, `c = 1`. -/
noncomputable def sgInstPm : SgPrice := ⟨11 / 2, by norm_num⟩

/-- **Instance of `claim_6_3_c`, `claim_6_3_d`, `claim_6_3_e`, `exercise_6_3`.** For
`D(p) = max{0, 10 − p}` and `c = 1`: the trigger strategies at `pᵐ = 11/2` are a perfect
equilibrium iff `δ ≥ 1/2`; every `p ∈ [1, 11/2]` is sustainable for `δ ≥ 1/2`; the payoff
`(5, 10)` is an exact equilibrium payoff for `δ` near `1`; and for `δ < 1/2` every perfect
equilibrium gives zero. -/
theorem sg_instance_claims :
    (∀ δ, 0 ≤ δ → δ < 1 →
      (IsSgPerfect (bcLinDemand 10) cexC1 δ (sgTrigger (Fin 2) sgInstPm cexC1) ↔ 1 / 2 ≤ δ)) ∧
    (∀ δ, 1 / 2 ≤ δ → δ < 1 → ∀ p : SgPrice, 1 ≤ (p : ℝ) → (p : ℝ) ≤ 11 / 2 →
      IsSgPerfect (bcLinDemand 10) cexC1 δ (sgTrigger (Fin 2) p cexC1)) ∧
    (∃ δ₀ < 1, ∀ δ, δ₀ < δ → δ < 1 → ∃ σ : SgProfile (Fin 2),
      IsSgPerfect (bcLinDemand 10) cexC1 δ σ ∧
      ∀ i, (1 - δ) * sgValue (bcLinDemand 10) cexC1 δ σ [] i = ![5, 10] i) ∧
    ∀ δ, 0 ≤ δ → δ < 1 / 2 → ∀ σ : SgProfile (Fin 2), IsSgPerfect (bcLinDemand 10) cexC1 δ σ →
      ∀ h i, sgValue (bcLinDemand 10) cexC1 δ σ h i = 0 := by
  obtain ⟨hx, hpm, hmono, hval, hxc⟩ := sg_instance
  have hc : ((cexC1 : SgPrice) : ℝ) = 1 := rfl
  have hp : ((sgInstPm : SgPrice) : ℝ) = 11 / 2 := rfl
  refine ⟨fun δ hδ0 hδ1 => ?_, fun δ hδ hδ1 p h1 h2 => ?_, ?_, fun δ hδ0 hδ σ hσ h i => ?_⟩
  · refine (claim_6_3_c hx cexC1 sgInstPm (by norm_num) hδ0 hδ1 (by rwa [hc, hp]) ?_ ?_).1
    · rw [hc, hp]; norm_num
    · rw [hp]; simp only [bcLinDemand]; norm_num
  · exact (claim_6_3_d hx cexC1 sgInstPm p (by norm_num) hδ hδ1 (by rwa [hc, hp])
      (by rw [hc]; exact h1) (by rw [hp]; exact h2)).1
  · refine claim_6_3_e hx cexC1 sgInstPm (by norm_num) (by rw [hc, hp, hval]; norm_num)
      (fun i => by fin_cases i <;> simp) (by rw [hc, hp, hval]; simp; norm_num)
  · exact (exercise_6_3 hx cexC1 (by rw [hc]; norm_num) (by rw [hc]; exact hxc) (by norm_num)
      hδ0 hδ hσ h i).1

end TIO.DynamicPriceCompetition

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Supergames: applications (Tirole, §6.3.2.1-§6.3.2.3, pp. 247-250, Exercise 6.4, pp. 250, 272)

We apply the repeated Bertrand game of `Supergame` (MWG's `osValue`, `IsRepeatedSPNE`,
`nashReversion`) to Tirole's first three applications and to Exercise 6.4.

* **Application 1 (market concentration, pp. 247-248).** With `n ≥ 2` firms of equal marginal
  cost, the trigger strategies at `pᵐ` are a perfect equilibrium iff `δ ≥ 1 − 1/n`
  (`claim_6_3_i`, via MWG's `bertrand_nashReversion_iff`); per-firm collusive profit `Πᵐ/n`
  falls with `n` while the short-run gain from undercutting, whose supremum is `Πᵐ(1 − 1/n)`,
  rises with `n` (`claim_6_3_i_profit`, `claim_6_3_i_monotone`).
* **Application 2 (information lags, p. 248).** In the duopoly where a rival's price is observed
  only two periods after it is chosen, the rival's lagged trigger (charge `pᵐ` as long as every
  price observed so far was `pᵐ`, `c` forever after) leaves no profitable deviation iff
  `δ ≥ 1/√2`, iff `(Πᵐ/2)(1 + δ + ⋯) ≥ Πᵐ(1 + δ)` (`claim_6_3_j`).
* **Application 3 (fluctuating demand, Rotemberg-Saloner, pp. 248-250).** Demand is `D₁` or
  `D₂` with probability `1/2` each, i.i.d. and observed before pricing; prices `(p₁, p₂)` are
  state contingent; `V` is the expected present value (`rsV`, `sga_rs_value_tsum`). A pair is
  sustainable (`IsRsSustainable`) if the reversion to `c` is a stage equilibrium in both states
  and in neither state undercutting beats conforming plus the loss `δV`. We prove (6.2)-(6.4)
  (`eq_6_2`, `eq_6_3`, `eq_6_4`), `1/2 < δ₀ < 2/3` (`claim_6_3_k`), the incentive constraints
  (6.6), (6.7) (`eq_6_6`, `eq_6_7`), their equivalence with (6.5')-(6.7') (`eq_6_5_prime`,
  `eq_6_6_prime`, `eq_6_7_prime`), footnotes 17 and 18, and the solution: `p₁ = p₁ᵐ`,
  `Π₂(p₂) = KΠ₁ᵐ`, which maximises industry profit among ALL sustainable pairs
  (`claim_6_3_l`), with `p₂ < p₂ᵐ` for `δ ∈ [1/2, δ₀)` (`claim_6_3_m`); `p₂` can lie below or
  above `p₁` (`claim_6_3_m_example`).
* **Exercise 6.4.** Demand `μᵗD(p)` at date `t`, `μδ < 1`: the per-period payoff
  `μ^{|h|}Πⁱ` makes the game a supergame with discount factor `δμ`, so the trigger strategies
  at `pᵐ` are perfect iff `δμ ≥ 1 − 1/n` (`exercise_6_4`, `exercise_6_4_answer`); the
  threshold `(1 − 1/n)/μ` on `δ` falls with `μ` (`exercise_6_4_ii`).

Departures (docs/corrections.md): "must exceed `1 − 1/n`" is the weak `δ ≥ 1 − 1/n`;
Application 2 is proved for `pᵐ` as the Nash condition against the rival's lagged trigger (the
deviator's own price sequence is arbitrary; off-path behaviour is not modelled); Application 3's
stochastic game is represented by its one-shot (no-undercutting) conditions, as in MWG's
Exercise 12.D.5, with demands vanishing above a choke price (so `D₂ > D₁` holds only where
`D₂ > 0`; only `0 < Π₁ᵐ < Π₂ᵐ` is used); `δ₀ < 2/3` needs `Π₁ᵐ > 0` (`claim_6_3_k_boundary`);
on p. 250 the interval `[1/2, δ₀]` is closed, but at `δ = δ₀` the optimum has `Π₂(p₂) = Π₂ᵐ`
(full collusion), so `p₂ < p₂ᵐ` fails when `p₂ᵐ` is the unique monopoly price
(`claim_6_3_m_endpoint`, `claim_6_3_m_endpoint_example`).
-/

namespace TIO.DynamicPriceCompetition

open MWG.MarketPower MWG.DynamicGames Function Filter Topology

/-! ### Application 1: market concentration (pp. 247-248) -/

/-- **Claim** (Tirole, §6.3.2.1, p. 248). With `n ≥ 2` firms facing the same constant marginal
cost `c` and `pᵐ > c` a monopoly price with `D(pᵐ) > 0`, the trigger strategies (all charge `pᵐ`
as long as all have, `c` forever after a deviation) are a perfect equilibrium iff
`δ ≥ 1 − 1/n` (Tirole: "the discount factor must exceed `1 − 1/n`"; MWG's
`bertrand_nashReversion_iff`). -/
theorem claim_6_3_i {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ℝ → ℝ} {pbar δ : ℝ}
    (hx : IsBertrandDemand x pbar) (c pm : SgPrice) (hpbar : 0 ≤ pbar) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (h2 : 2 ≤ Fintype.card ι) (hpm : IsSaMonopolyPrice x c pm)
    (hpc : (c : ℝ) < pm) (hxp : 0 < x pm) :
    IsSgPerfect x c δ (sgTrigger ι pm c) ↔ 1 - 1 / (Fintype.card ι : ℝ) ≤ δ := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  refine (bertrand_nashReversion_iff hx c pm hpbar hδ0 hδ1 h2 hpc hxp
    (fun a _ _ => hpm a)).trans ?_
  rw [sub_div, div_self hn.ne']

/-- **Claim** (Tirole, §6.3.2.1, p. 248). In the fully collusive outcome each of the `n` firms
earns `Πᵐ/n` per period; undercutting `pᵐ` gains at most `Πᵐ(1 − 1/n)` in the deviation period,
and (by continuity of demand) slightly undercutting gains more than `Πᵐ(1 − 1/n) − ε`, for every
`ε > 0`. -/
theorem claim_6_3_i_profit {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ℝ → ℝ} {pbar : ℝ}
    (hx : IsBertrandDemand x pbar) (c pm : SgPrice) (h2 : 2 ≤ Fintype.card ι)
    (hpm : IsSaMonopolyPrice x c pm) (hpc : (c : ℝ) < pm) :
    (∀ i, bertrandStage x c i (constPrice ι pm) =
      saIndustryProfit x c pm / Fintype.card ι) ∧
    (∀ i (a : SgPrice), bertrandStage x c i (update (constPrice ι pm) i a) -
      bertrandStage x c i (constPrice ι pm) ≤
        saIndustryProfit x c pm * (1 - 1 / Fintype.card ι)) ∧
    (∀ i, ∀ ε > 0, ∃ a : SgPrice, (a : ℝ) < pm ∧
      saIndustryProfit x c pm * (1 - 1 / Fintype.card ι) - ε <
        bertrandStage x c i (update (constPrice ι pm) i a) -
          bertrandStage x c i (constPrice ι pm)) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hn1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (by omega : 1 ≤ Fintype.card ι)
  have hP0 := hpm.profit_nonneg
  have hconst : ∀ i, bertrandStage x c i (constPrice ι pm) =
      saIndustryProfit x c pm / Fintype.card ι := fun i => by
    rw [(bertrandStage_update (x := x) (c := c) pm pm i h2).2.2, saIndustryProfit]
    ring
  have hq : 1 / (Fintype.card ι : ℝ) ≤ 1 := by rw [div_le_one hn]; exact hn1
  have hP : saIndustryProfit x c pm / Fintype.card ι =
      saIndustryProfit x c pm * (1 / Fintype.card ι) := by ring
  refine ⟨hconst, fun i a => ?_, fun i ε hε => ?_⟩
  · rw [hconst, hP]
    rcases lt_trichotomy (a : ℝ) pm with h | h | h
    · rw [(bertrandStage_update (x := x) (c := c) pm a i h2).1 h]
      have := hpm a
      unfold saIndustryProfit at this ⊢
      nlinarith
    · have ha : a = constPrice ι pm i := Subtype.ext h
      rw [ha, update_eq_self, hconst, hP]
      nlinarith
    · rw [(bertrandStage_update (x := x) (c := c) pm a i h2).2.1 h]
      nlinarith
  · by_contra hne
    have hb : ∀ a : ℝ, 0 ≤ a → a < pm → (a - c) * x a ≤ saIndustryProfit x c pm - ε := by
      intro a ha hap
      have h' : ¬ (saIndustryProfit x c pm * (1 - 1 / Fintype.card ι) - ε <
          bertrandStage x c i (update (constPrice ι pm) i ⟨a, ha⟩) -
            bertrandStage x c i (constPrice ι pm)) := fun hlt => hne ⟨⟨a, ha⟩, hap, hlt⟩
      rw [not_lt, (bertrandStage_update (x := x) (c := c) pm ⟨a, ha⟩ i h2).1 hap, hconst,
        hP] at h'
      nlinarith
    have := rbx_le_of_below hx.cont c.2 hpc hb
    unfold saIndustryProfit at this
    linarith

/-- **Claim** (Tirole, §6.3.2.1, p. 248). For `Πᵐ > 0`, the per-firm collusive profit `Πᵐ/n` is
decreasing in `n`, the short-run gain `Πᵐ(1 − 1/n)` is increasing in `n`, and so is the critical
discount factor `1 − 1/n`: market concentration facilitates tacit collusion. -/
theorem claim_6_3_i_monotone {P : ℝ} (hP : 0 < P) {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    P / n < P / m ∧ P * (1 - 1 / m) < P * (1 - 1 / n) ∧ 1 - 1 / (m : ℝ) < 1 - 1 / n := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
  have h1 : 1 / (n : ℝ) < 1 / m := one_div_lt_one_div_of_lt hm' hmn'
  have h2 : P / n < P / m := by
    rw [div_eq_mul_one_div P (n : ℝ), div_eq_mul_one_div P (m : ℝ)]
    exact mul_lt_mul_of_pos_left h1 hP
  refine ⟨h2, ?_, by linarith⟩
  have := mul_lt_mul_of_pos_left h1 hP
  nlinarith

/-! ### Application 2: long information lags (p. 248) -/

open Classical in
/-- Application 2 (p. 248): the rival observes prices two periods after they are chosen. Facing
the own price sequence `a`, its lagged trigger strategy charges `pᵐ` at date `t` iff `a_s = pᵐ`
at every date `s ≤ t − 2` it has observed, and `c` otherwise. -/
noncomputable def sgaLagRival (pm c : SgPrice) (a : ℕ → SgPrice) (t : ℕ) : SgPrice :=
  if ∀ s, s + 2 ≤ t → a s = pm then pm else c

/-- The present discounted profit `∑ δᵗΠ⁰(a_t, r_t)` of firm `0` charging `a_t` against the
rival's lagged trigger `r_t` (`sgaLagRival`). -/
noncomputable def sgaLagValue (x : ℝ → ℝ) (c pm : SgPrice) (δ : ℝ) (a : ℕ → SgPrice) : ℝ :=
  ∑' t : ℕ, δ ^ t * bertrandStage x c 0 ![a t, sgaLagRival pm c a t]

/-- Stage profits of firm `0` against the rival's price `r`: at most `Πᵐ`; at most `0` against
`c`; `Π(a)` when undercutting; `Π(r)/2` when matching. -/
theorem sga_lag_stage {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpm : IsSaMonopolyPrice x c pm) (a r : SgPrice) :
    bertrandStage x c 0 ![a, r] ≤ saIndustryProfit x c pm ∧
      bertrandStage x c 0 ![a, c] ≤ 0 ∧
      ((a : ℝ) < r → bertrandStage x c 0 ![a, r] = saIndustryProfit x c a) ∧
      bertrandStage x c 0 ![r, r] = saIndustryProfit x c r / 2 := by
  have hlt : ∀ a r : SgPrice, (a : ℝ) < r →
      bertrandStage x c 0 ![a, r] = saIndustryProfit x c a := fun a r h => by
    unfold bertrandStage
    rw [duopoly_profit_lt x c _ (j := 0) (k := 1) (by decide) (by simpa using h)]
    simp [saIndustryProfit]
  have heq : ∀ r : SgPrice, bertrandStage x c 0 ![r, r] = saIndustryProfit x c r / 2 :=
    fun r => by
      unfold bertrandStage
      rw [duopoly_profit_eq x c _ (j := 0) (k := 1) (by decide) (by simp)]
      simp [saIndustryProfit]
  have hgt : ∀ a r : SgPrice, (r : ℝ) < a → bertrandStage x c 0 ![a, r] = 0 := fun a r h => by
    unfold bertrandStage
    exact duopoly_profit_gt x c _ (j := 0) (k := 1) (by simpa using h)
  have hP0 := hpm.profit_nonneg
  refine ⟨?_, ?_, hlt a r, heq r⟩
  · rcases lt_trichotomy (a : ℝ) r with h | h | h
    · rw [hlt a r h]; exact hpm a
    · rw [Subtype.ext h, heq r]
      linarith [hpm r]
    · rw [hgt a r h]; exact hP0
  · rcases le_or_gt (a : ℝ) c with h | h
    · unfold bertrandStage
      exact bertrandProfit_le_zero hx.nonneg (by simpa using h)
    · rw [hgt a c h]

/-- `1/√2 ≤ δ` iff `δ² ≥ 1/2`, for `δ ≥ 0`; and `1/2 < 1/√2`. -/
theorem sga_inv_sqrt_two {δ : ℝ} (hδ0 : 0 ≤ δ) :
    (1 / Real.sqrt 2 ≤ δ ↔ 1 / 2 ≤ δ ^ 2) ∧ 1 / 2 < 1 / Real.sqrt 2 := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsl : Real.sqrt 2 < 2 := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [← pow_le_pow_iff_left₀ (by positivity) hδ0 two_ne_zero, div_pow, hs2, one_pow]
  · rw [div_lt_div_iff₀ (by norm_num) hs]
    linarith

/-- **Claim** (Tirole, §6.3.2.2, p. 248). Duopoly; prices are observed two periods after they
are chosen (and own profit and demand no earlier), so a firm can cut its price for two periods
before being detected. Against the rival's lagged trigger at the monopoly price `pᵐ > c`
(`D(pᵐ) > 0`), no price sequence `a` of firm `0` earns more than conforming (`a_t = pᵐ` always)
iff `δ ≥ 1/√2`, iff `(Πᵐ/2)(1 + δ + δ² + ⋯) ≥ Πᵐ(1 + δ)`; and `1/√2 > 1/2`, the threshold
without lag (`claim_6_3_c`). Since the rival's play depends only on firm `0`'s past prices, every
strategy of firm `0` induces such a sequence: this is the Nash condition of the lagged trigger
profile (firm `1` is symmetric). -/
theorem claim_6_3_j {x : ℝ → ℝ} {pbar δ : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpbar : 0 ≤ pbar) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hpm : IsSaMonopolyPrice x c pm)
    (hpc : (c : ℝ) < pm) (hxp : 0 < x pm) :
    ((∀ a : ℕ → SgPrice, sgaLagValue x c pm δ a ≤ sgaLagValue x c pm δ fun _ => pm) ↔
      1 / Real.sqrt 2 ≤ δ) ∧
    (saIndustryProfit x c pm * (1 + δ) ≤ saIndustryProfit x c pm / 2 * ∑' t : ℕ, δ ^ t ↔
      1 / Real.sqrt 2 ≤ δ) ∧ 1 / 2 < 1 / Real.sqrt 2 := by
  obtain ⟨hsq, hhalf⟩ := sga_inv_sqrt_two hδ0
  set P := saIndustryProfit x c pm with hPdef
  have hP : 0 < P := mul_pos (by linarith) hxp
  have h1δ : 0 < 1 - δ := by linarith
  have hgeo := tsum_geometric_of_lt_one hδ0 hδ1
  have hsg := summable_geometric_of_lt_one hδ0 hδ1
  -- the key algebra
  have hkey : P * (1 + δ) ≤ P / 2 * (1 - δ)⁻¹ ↔ 1 / 2 ≤ δ ^ 2 := by
    rw [← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  -- conforming
  have hconf : sgaLagValue x c pm δ (fun _ => pm) = ∑' t : ℕ, δ ^ t * (P / 2) := by
    unfold sgaLagValue
    refine tsum_congr fun t => ?_
    have hr : sgaLagRival pm c (fun _ => pm) t = pm := by simp [sgaLagRival]
    rw [hr, (sga_lag_stage hx c pm hpm pm pm).2.2.2]
  have hconf' : sgaLagValue x c pm δ (fun _ => pm) = P / 2 * (1 - δ)⁻¹ := by
    rw [hconf, tsum_mul_right, hgeo, mul_comm]
  refine ⟨?_, by rw [hgeo, hkey, hsq], hhalf⟩
  rw [hsq]
  constructor
  · -- necessity: deviate to `b ∈ (c, pᵐ)` forever; detected only from date 2 on
    intro H
    rw [← hkey]
    have hdev : ∀ b : SgPrice, (c : ℝ) < b → (b : ℝ) < pm →
        saIndustryProfit x c b * (1 + δ) ≤ P / 2 * (1 - δ)⁻¹ := by
      intro b hcb hbp
      have hval : sgaLagValue x c pm δ (fun _ => b) = saIndustryProfit x c b * (1 + δ) := by
        unfold sgaLagValue
        rw [tsum_eq_sum (s := Finset.range 2) fun t ht => ?_]
        · have h0 : sgaLagRival pm c (fun _ => b) 0 = pm := by simp [sgaLagRival]
          have h1 : sgaLagRival pm c (fun _ => b) 1 = pm := by simp [sgaLagRival]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1,
            (sga_lag_stage hx c pm hpm b pm).2.2.1 hbp]
          ring
        · have ht2 : 2 ≤ t := by simp only [Finset.mem_range, not_lt] at ht; omega
          have hne : b ≠ pm := fun h => by rw [h] at hbp; exact lt_irrefl _ hbp
          have hr : sgaLagRival pm c (fun _ => b) t = c := by
            simp only [sgaLagRival]
            split_ifs with h
            · exact absurd (h 0 (by omega)) hne
            · rfl
          rw [hr]
          unfold bertrandStage
          rw [duopoly_profit_gt x c _ (j := 0) (k := 1) (by simpa using hcb), mul_zero]
      have := H fun _ => b
      rwa [hval, hconf'] at this
    have hB : 0 ≤ P / 2 * (1 - δ)⁻¹ / (1 + δ) := by positivity
    have hb : ∀ a : ℝ, 0 ≤ a → a < pm → (a - c) * x a ≤ P / 2 * (1 - δ)⁻¹ / (1 + δ) := by
      intro a ha hap
      rcases le_or_gt a c with hac | hac
      · have : (a - c) * x a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (hx.nonneg a)
        linarith
      · rw [le_div_iff₀ (by linarith)]
        exact hdev ⟨a, ha⟩ hac hap
    have := rbx_le_of_below hx.cont c.2 hpc hb
    rw [le_div_iff₀ (by linarith)] at this
    exact this
  · -- sufficiency: compare with the first deviation date `T`
    intro hδ2
    have hconfP := (hkey.2 hδ2)
    intro a
    by_cases hall : ∀ s, a s = pm
    · have : a = fun _ => pm := funext hall
      rw [this]
    push Not at hall
    classical
    set T := Nat.find hall with hTdef
    have hT : a T ≠ pm := Nat.find_spec hall
    have hbef : ∀ s < T, a s = pm := fun s hs => by
      have := Nat.find_min hall hs
      push Not at this
      exact this
    have hr1 : ∀ t ≤ T + 1, sgaLagRival pm c a t = pm := fun t ht => by
      simp only [sgaLagRival]
      split_ifs with h
      · rfl
      · exact absurd (fun s hs => hbef s (by omega)) h
    have hr2 : ∀ t, T + 2 ≤ t → sgaLagRival pm c a t = c := fun t ht => by
      simp only [sgaLagRival]
      split_ifs with h
      · exact absurd (h T ht) hT
      · rfl
    set F : ℕ → ℝ := fun t => δ ^ t * bertrandStage x c 0 ![a t, sgaLagRival pm c a t] with hF
    set C : ℕ → ℝ := fun t => δ ^ t * (P / 2) with hC
    have hM := sg_bound hx c hpbar
    have hFs : Summable F := by
      refine Summable.of_norm_bounded (hsg.mul_right ((pbar + c) * x 0)) fun t => ?_
      rw [Real.norm_eq_abs, hF, abs_mul, abs_of_nonneg (pow_nonneg hδ0 t)]
      exact mul_le_mul_of_nonneg_left (hM 0 _) (pow_nonneg hδ0 t)
    have hCs : Summable C := hsg.mul_right _
    have hFle : ∀ t, F t ≤ δ ^ t * P := fun t =>
      mul_le_mul_of_nonneg_left (sga_lag_stage hx c pm hpm (a t) _).1 (pow_nonneg hδ0 t)
    have hFtail : ∑' i, F (i + (T + 2)) ≤ 0 := by
      refine tsum_nonpos fun i => ?_
      simp only [hF]
      rw [hr2 _ (by omega)]
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hδ0 _)
        (sga_lag_stage hx c pm hpm (a _) pm).2.1
    have hCtail : ∑' i, C (i + (T + 2)) = δ ^ (T + 2) * (P / 2) * (1 - δ)⁻¹ := by
      simp only [hC]
      rw [← hgeo, ← tsum_mul_left]
      refine tsum_congr fun i => ?_
      rw [pow_add]; ring
    have hhead : ∑ i ∈ Finset.range T, F i = ∑ i ∈ Finset.range T, C i := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have htT : t < T := Finset.mem_range.1 ht
      simp only [hF, hC]
      rw [hbef t htT, hr1 t (by omega), (sga_lag_stage hx c pm hpm pm pm).2.2.2]
    have hval : sgaLagValue x c pm δ a = ∑' t, F t := rfl
    rw [hval, hconf, ← hFs.sum_add_tsum_nat_add (T + 2), ← hCs.sum_add_tsum_nat_add (T + 2),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, hhead, hCtail]
    have hFT := hFle T
    have hFT1 := hFle (T + 1)
    simp only [hC]
    have hyP : 0 ≤ δ ^ T * P := mul_nonneg (pow_nonneg hδ0 T) hP.le
    have hk : P * (1 + δ) * (1 - δ) ≤ P / 2 := by
      have := hconfP
      rw [← div_eq_mul_inv, le_div_iff₀ h1δ] at this
      exact this
    have hinv : (1 - δ) * (1 - δ)⁻¹ = 1 := mul_inv_cancel₀ h1δ.ne'
    have hz : δ ^ T * P * (1 + δ) ≤ δ ^ T * P * (1 + δ) / 2 +
        δ ^ (T + 2) * (P / 2) * (1 - δ)⁻¹ := by
      have e : δ ^ (T + 2) * (P / 2) * (1 - δ)⁻¹ = δ ^ T * (δ ^ 2 * (P / 2) * (1 - δ)⁻¹) := by
        rw [pow_add]; ring
      rw [e]
      have hw : P * (1 + δ) / 2 ≤ δ ^ 2 * (P / 2) * (1 - δ)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ h1δ]
        nlinarith
      have := mul_le_mul_of_nonneg_left hw (pow_nonneg hδ0 T)
      nlinarith
    rw [pow_succ] at hFT1 ⊢
    nlinarith [hFtail, pow_nonneg hδ0 T]

/-! ### Application 3: fluctuating demand (Rotemberg-Saloner, pp. 248-250) -/

/-- Application 3 (p. 248): demand is `D₁` (low) or `D₂` (high) with probability `1/2` each,
i.i.d. over time and observed before pricing; with state-contingent prices `(p₁, p₂)` each duopolist
expects `V = ((1/2)Π₁(p₁)/2 + (1/2)Π₂(p₂)/2)/(1 − δ)`, `Π_s(p) = (p − c)D_s(p)`. -/
noncomputable def rsV (D₁ D₂ : ℝ → ℝ) (c δ p₁ p₂ : ℝ) : ℝ :=
  (1 / 2 * (saIndustryProfit D₁ c p₁ / 2) + 1 / 2 * (saIndustryProfit D₂ c p₂ / 2)) / (1 - δ)

/-- `V` is the printed series `∑ δᵗ((1/2)(D₁(p₁)/2)(p₁ − c) + (1/2)(D₂(p₂)/2)(p₂ − c))` (p. 248). -/
theorem sga_rs_value_tsum (D₁ D₂ : ℝ → ℝ) (c p₁ p₂ : ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ∑' t : ℕ, δ ^ t * (1 / 2 * (D₁ p₁ / 2) * (p₁ - c) + 1 / 2 * (D₂ p₂ / 2) * (p₂ - c)) =
      rsV D₁ D₂ c δ p₁ p₂ := by
  rw [tsum_mul_right, tsum_geometric_of_lt_one hδ0 hδ1, rsV, saIndustryProfit,
    saIndustryProfit, div_eq_mul_inv _ (1 - δ)]
  ring

/-- With full collusion, `V = ((Π₁ᵐ + Π₂ᵐ)/4)/(1 − δ)` (p. 249). -/
theorem sga_rs_full_value (D₁ D₂ : ℝ → ℝ) (c δ p₁ p₂ : ℝ) :
    rsV D₁ D₂ c δ p₁ p₂ =
      (saIndustryProfit D₁ c p₁ + saIndustryProfit D₂ c p₂) / 4 / (1 - δ) := by
  unfold rsV; ring

/-- No firm gains by undercutting the common price `p` in a state with demand `y`, when the
loss of future collusion is `B` (the maximal punishment, eternal reversion to `c`). -/
def RsNoUndercut (y : ℝ → ℝ) (c p : SgPrice) (B : ℝ) : Prop :=
  ∀ (j : Fin 2) (a : SgPrice), a ≠ p →
    bertrandStage y c j (update (constPrice (Fin 2) p) j a) ≤
      bertrandStage y c j (constPrice (Fin 2) p) + B

/-- Sustainability of the state-contingent prices `(p₁, p₂)` (Tirole's condition (b), p. 248):
the punishment (both charge `c` forever) is a stage equilibrium in each state, and in neither
state does deviating from `p_s` beat conforming, the loss being `δV`. These are the one-shot
deviation conditions of the stochastic game (as in MWG's Exercise 12.D.5). -/
def IsRsSustainable (D₁ D₂ : ℝ → ℝ) (c : SgPrice) (δ : ℝ) (p₁ p₂ : SgPrice) : Prop :=
  IsStageNash (bertrandStage (ι := Fin 2) D₁ c) (constPrice (Fin 2) c) ∧
    IsStageNash (bertrandStage (ι := Fin 2) D₂ c) (constPrice (Fin 2) c) ∧
    RsNoUndercut D₁ c p₁ (δ * rsV D₁ D₂ c δ p₁ p₂) ∧
    RsNoUndercut D₂ c p₂ (δ * rsV D₁ D₂ c δ p₁ p₂)

/-- No undercutting implies `Π(p)/2 ≤ B` (undercutting slightly earns almost `Π(p)`). -/
theorem sga_rs_ic {y : ℝ → ℝ} {pbar : ℝ} (hy : IsBertrandDemand y pbar) (c p : SgPrice)
    {B : ℝ} (h : RsNoUndercut y c p B) : saIndustryProfit y c p / 2 ≤ B := by
  obtain ⟨h1, h2⟩ := (rs_state_iff y c p B).1 h
  have e : ((p : ℝ) - c) * (y p / 2) = saIndustryProfit y c p / 2 := by
    unfold saIndustryProfit; ring
  rcases le_or_gt (p : ℝ) c with hpc | hpc
  · have : saIndustryProfit y c p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (hy.nonneg p)
    linarith
  · have := rbx_le_of_below hy.cont c.2 hpc h1
    have e' : ((p : ℝ) - c) * y p = saIndustryProfit y c p := rfl
    linarith

/-- If no lower price earns more than `p` and `Π(p) ≥ 0`, no undercutting is `Π(p)/2 ≤ B`. -/
theorem sga_rs_state_iff {y : ℝ → ℝ} {pbar : ℝ} (hy : IsBertrandDemand y pbar) (c p : SgPrice)
    (B : ℝ) (hmax : ∀ a : ℝ, 0 ≤ a → a < p → saIndustryProfit y c a ≤ saIndustryProfit y c p)
    (hnn : 0 ≤ saIndustryProfit y c p) :
    RsNoUndercut y c p B ↔ saIndustryProfit y c p / 2 ≤ B := by
  refine ⟨sga_rs_ic hy c p, fun h => (rs_state_iff y c p B).2 ⟨fun a ha hap => ?_, ?_⟩⟩
  · have := hmax a ha hap
    unfold saIndustryProfit at this h
    linarith
  · unfold saIndustryProfit at hnn h
    linarith

/-- The constant `K ≡ δ/(2 − 3δ)` of (6.6'), (6.7') (p. 249). -/
noncomputable def rsK (δ : ℝ) : ℝ := δ / (2 - 3 * δ)

/-- The critical discount factor `δ₀ ≡ 2Π₂ᵐ/(3Π₂ᵐ + Π₁ᵐ)` of (6.4) (p. 249). -/
noncomputable def rsDelta0 (u v : ℝ) : ℝ := 2 * v / (3 * v + u)

/-- `K ≥ 1` iff `δ ≥ 1/2`, and `K > 0`, for `0 < δ < 2/3` (p. 249). -/
theorem sga_rsK {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 2 / 3) :
    0 < rsK δ ∧ (1 ≤ rsK δ ↔ 1 / 2 ≤ δ) := by
  have h2 : 0 < 2 - 3 * δ := by linarith
  refine ⟨div_pos hδ0 h2, ?_⟩
  rw [rsK, le_div_iff₀ h2]
  constructor <;> intro h <;> linarith

/-- **Equation (6.6)** (Tirole, p. 249). In the low state, no undercutting of `p₁` (given that no
lower price earns more than `p₁`, and `Π₁(p₁) ≥ 0`) is the incentive constraint
`Π₁(p₁)/2 ≤ δ((1/2)Π₁(p₁)/2 + (1/2)Π₂(p₂)/2)/(1 − δ)`. -/
theorem eq_6_6 {D₁ D₂ : ℝ → ℝ} {pb₁ δ : ℝ} (hD₁ : IsBertrandDemand D₁ pb₁) (c p₁ p₂ : SgPrice)
    (hmax : ∀ a : ℝ, 0 ≤ a → a < p₁ → saIndustryProfit D₁ c a ≤ saIndustryProfit D₁ c p₁)
    (hnn : 0 ≤ saIndustryProfit D₁ c p₁) :
    RsNoUndercut D₁ c p₁ (δ * rsV D₁ D₂ c δ p₁ p₂) ↔ saIndustryProfit D₁ c p₁ / 2 ≤
      δ * ((1 / 2 * (saIndustryProfit D₁ c p₁ / 2) + 1 / 2 * (saIndustryProfit D₂ c p₂ / 2)) /
        (1 - δ)) :=
  sga_rs_state_iff hD₁ c p₁ _ hmax hnn

/-- **Equation (6.7)** (Tirole, p. 249). In the high state, no undercutting of `p₂` is
`Π₂(p₂)/2 ≤ δ((1/2)Π₁(p₁)/2 + (1/2)Π₂(p₂)/2)/(1 − δ)`. -/
theorem eq_6_7 {D₁ D₂ : ℝ → ℝ} {pb₂ δ : ℝ} (hD₂ : IsBertrandDemand D₂ pb₂) (c p₁ p₂ : SgPrice)
    (hmax : ∀ a : ℝ, 0 ≤ a → a < p₂ → saIndustryProfit D₂ c a ≤ saIndustryProfit D₂ c p₂)
    (hnn : 0 ≤ saIndustryProfit D₂ c p₂) :
    RsNoUndercut D₂ c p₂ (δ * rsV D₁ D₂ c δ p₁ p₂) ↔ saIndustryProfit D₂ c p₂ / 2 ≤
      δ * ((1 / 2 * (saIndustryProfit D₁ c p₁ / 2) + 1 / 2 * (saIndustryProfit D₂ c p₂ / 2)) /
        (1 - δ)) :=
  sga_rs_state_iff hD₂ c p₂ _ hmax hnn

/-- **Equation (6.2)** (Tirole, p. 249). Full collusion (`p_s = p_sᵐ` in each state) is
sustainable iff `Π_sᵐ/2 ≤ δV` for both states, `V = ((Π₁ᵐ + Π₂ᵐ)/4)/(1 − δ)`: undercutting `p_sᵐ`
slightly yields an extra gain of almost `Πᵐ_s − Πᵐ_s/2 = Πᵐ_s/2`. -/
theorem eq_6_2 {D₁ D₂ : ℝ → ℝ} {pb₁ pb₂ δ : ℝ} (hD₁ : IsBertrandDemand D₁ pb₁)
    (hD₂ : IsBertrandDemand D₂ pb₂) (c p1m p2m : SgPrice) (hp1 : IsSaMonopolyPrice D₁ c p1m)
    (hp2 : IsSaMonopolyPrice D₂ c p2m) :
    IsRsSustainable D₁ D₂ c δ p1m p2m ↔
      saIndustryProfit D₁ c p1m / 2 ≤ δ * ((saIndustryProfit D₁ c p1m +
        saIndustryProfit D₂ c p2m) / 4 / (1 - δ)) ∧
      saIndustryProfit D₂ c p2m / 2 ≤ δ * ((saIndustryProfit D₁ c p1m +
        saIndustryProfit D₂ c p2m) / 4 / (1 - δ)) := by
  have h1 := sga_rs_state_iff hD₁ c p1m (δ * rsV D₁ D₂ c δ p1m p2m) (fun a _ _ => hp1 a)
    hp1.profit_nonneg
  have h2 := sga_rs_state_iff hD₂ c p2m (δ * rsV D₁ D₂ c δ p1m p2m) (fun a _ _ => hp2 a)
    hp2.profit_nonneg
  unfold IsRsSustainable
  rw [sga_rs_full_value] at h1 h2 ⊢
  rw [h1, h2]
  exact ⟨fun h => h.2.2, fun h => ⟨bertrandStage_nash hD₁ c (by simp),
    bertrandStage_nash hD₂ c (by simp), h⟩⟩

/-- **Equation (6.3)** (Tirole, p. 249). Because `Π₁ᵐ ≤ Π₂ᵐ`, (6.2) holds iff `Π₂ᵐ/2 ≤ δV`. -/
theorem eq_6_3 {D₁ D₂ : ℝ → ℝ} {pb₁ pb₂ δ : ℝ} (hD₁ : IsBertrandDemand D₁ pb₁)
    (hD₂ : IsBertrandDemand D₂ pb₂) (c p1m p2m : SgPrice) (hp1 : IsSaMonopolyPrice D₁ c p1m)
    (hp2 : IsSaMonopolyPrice D₂ c p2m)
    (hle : saIndustryProfit D₁ c p1m ≤ saIndustryProfit D₂ c p2m) :
    IsRsSustainable D₁ D₂ c δ p1m p2m ↔
      saIndustryProfit D₂ c p2m / 2 ≤ δ * ((saIndustryProfit D₁ c p1m +
        saIndustryProfit D₂ c p2m) / 4 / (1 - δ)) := by
  rw [eq_6_2 hD₁ hD₂ c p1m p2m hp1 hp2]
  exact ⟨fun h => h.2, fun h => ⟨by linarith, h⟩⟩

/-- **Equation (6.4)** (Tirole, p. 249). Substituting for `V`, full collusion is sustainable iff
`δ ≥ δ₀ ≡ 2Π₂ᵐ/(3Π₂ᵐ + Π₁ᵐ)` (for `0 ≤ δ < 1`, `Π₂ᵐ > 0`, `Π₁ᵐ ≤ Π₂ᵐ`). -/
theorem eq_6_4 {D₁ D₂ : ℝ → ℝ} {pb₁ pb₂ δ : ℝ} (hD₁ : IsBertrandDemand D₁ pb₁)
    (hD₂ : IsBertrandDemand D₂ pb₂) (c p1m p2m : SgPrice) (hp1 : IsSaMonopolyPrice D₁ c p1m)
    (hp2 : IsSaMonopolyPrice D₂ c p2m)
    (hle : saIndustryProfit D₁ c p1m ≤ saIndustryProfit D₂ c p2m)
    (hpos : 0 < saIndustryProfit D₂ c p2m) (hδ1 : δ < 1) :
    IsRsSustainable D₁ D₂ c δ p1m p2m ↔
      rsDelta0 (saIndustryProfit D₁ c p1m) (saIndustryProfit D₂ c p2m) ≤ δ := by
  rw [eq_6_3 hD₁ hD₂ c p1m p2m hp1 hp2 hle]
  have h0 := hp1.profit_nonneg
  have h1δ : 0 < 1 - δ := by linarith
  rw [mul_div_assoc', le_div_iff₀ h1δ, rsDelta0, div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- **Claim** (Tirole, §6.3.2.3, p. 249). Because `Π₂ᵐ > Π₁ᵐ` (and `Π₁ᵐ > 0`), `δ₀` lies strictly
between `1/2` and `2/3`. -/
theorem claim_6_3_k {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    1 / 2 < rsDelta0 u v ∧ rsDelta0 u v < 2 / 3 := by
  unfold rsDelta0
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

/-- With `Π₁ᵐ = 0` (and `Π₂ᵐ > 0`), `δ₀ = 2/3`: the strict upper bound needs `Π₁ᵐ > 0`. -/
theorem claim_6_3_k_boundary {v : ℝ} (hv : 0 < v) : rsDelta0 0 v = 2 / 3 := by
  unfold rsDelta0
  field_simp
  ring

/-- **Claim** (Tirole, §6.3.2.3, p. 249). When `δ` lies between `1/2` and `δ₀` (indeed for any
`δ < δ₀`), full collusion cannot be sustained (in the high-demand state), contrary to the case of
deterministic demand where `δ ≥ 1/2` suffices (`claim_6_3_c`). -/
theorem claim_6_3_k_fail {D₁ D₂ : ℝ → ℝ} {pb₁ pb₂ δ : ℝ} (hD₁ : IsBertrandDemand D₁ pb₁)
    (hD₂ : IsBertrandDemand D₂ pb₂) (c p1m p2m : SgPrice) (hp1 : IsSaMonopolyPrice D₁ c p1m)
    (hp2 : IsSaMonopolyPrice D₂ c p2m)
    (hlt : saIndustryProfit D₁ c p1m < saIndustryProfit D₂ c p2m)
    (hδ : δ < rsDelta0 (saIndustryProfit D₁ c p1m) (saIndustryProfit D₂ c p2m)) :
    ¬ IsRsSustainable D₁ D₂ c δ p1m p2m ∧
      ¬ RsNoUndercut D₂ c p2m (δ * rsV D₁ D₂ c δ p1m p2m) := by
  have h0 := hp1.profit_nonneg
  have hd1 : δ < 1 := by
    have hδc := hδ
    unfold rsDelta0 at hδc
    rw [lt_div_iff₀ (by linarith)] at hδc
    nlinarith
  have hn : ¬ IsRsSustainable D₁ D₂ c δ p1m p2m := fun h =>
    absurd ((eq_6_4 hD₁ hD₂ c p1m p2m hp1 hp2 hlt.le (by linarith) hd1).1 h) (not_le.2 hδ)
  refine ⟨hn, fun h => hn ?_⟩
  rw [eq_6_3 hD₁ hD₂ c p1m p2m hp1 hp2 hlt.le, ← sga_rs_full_value]
  exact sga_rs_ic hD₂ c p2m h

/-- **Equation (6.5')** (Tirole, p. 249). The objective (6.5) is `(Π₁(p₁) + Π₂(p₂))/(4(1 − δ))`,
so (for `δ < 1`) maximising (6.5) is maximising `Π₁(p₁) + Π₂(p₂)`. -/
theorem eq_6_5_prime {δ : ℝ} (hδ1 : δ < 1) (u v u' v' : ℝ) :
    (1 / 2 * (u / 2) + 1 / 2 * (v / 2)) / (1 - δ) ≤
        (1 / 2 * (u' / 2) + 1 / 2 * (v' / 2)) / (1 - δ) ↔ u + v ≤ u' + v' := by
  rw [div_le_div_iff_of_pos_right (by linarith)]
  constructor <;> intro h <;> linarith

/-- **Equation (6.6')** (Tirole, p. 249). For `δ < 2/3`, (6.6) is `Π₁(p₁) ≤ KΠ₂(p₂)`. -/
theorem eq_6_6_prime {δ : ℝ} (hδ : δ < 2 / 3) (u v : ℝ) :
    u / 2 ≤ δ * ((1 / 2 * (u / 2) + 1 / 2 * (v / 2)) / (1 - δ)) ↔ u ≤ rsK δ * v := by
  have h1 : 0 < 1 - δ := by linarith
  have h2 : 0 < 2 - 3 * δ := by linarith
  have e1 : δ * ((1 / 2 * (u / 2) + 1 / 2 * (v / 2)) / (1 - δ)) =
      δ * (u + v) / 4 / (1 - δ) := by ring
  have e2 : rsK δ * v = δ * v / (2 - 3 * δ) := by unfold rsK; ring
  rw [e1, e2, le_div_iff₀ h1, le_div_iff₀ h2]
  constructor <;> intro h <;> nlinarith

/-- **Equation (6.7')** (Tirole, p. 249). For `δ < 2/3`, (6.7) is `Π₂(p₂) ≤ KΠ₁(p₁)`. -/
theorem eq_6_7_prime {δ : ℝ} (hδ : δ < 2 / 3) (u v : ℝ) :
    v / 2 ≤ δ * ((1 / 2 * (u / 2) + 1 / 2 * (v / 2)) / (1 - δ)) ↔ v ≤ rsK δ * u := by
  have h1 : 0 < 1 - δ := by linarith
  have h2 : 0 < 2 - 3 * δ := by linarith
  have e1 : δ * ((1 / 2 * (u / 2) + 1 / 2 * (v / 2)) / (1 - δ)) =
      δ * (u + v) / 4 / (1 - δ) := by ring
  have e2 : rsK δ * u = δ * u / (2 - 3 * δ) := by unfold rsK; ring
  rw [e1, e2, le_div_iff₀ h1, le_div_iff₀ h2]
  constructor <;> intro h <;> nlinarith

/-- **Footnote 17** (Tirole, p. 249). For `1/2 ≤ δ ≤ δ₀`, `KΠ₁ᵐ = δΠ₁ᵐ/(2 − 3δ) ≤ Π₂ᵐ` (strictly
for `δ < δ₀`), so (intermediate value theorem on `[c, p₂ᵐ]`) some `p₂ ∈ [c, p₂ᵐ]` has
`Π₂(p₂) = KΠ₁ᵐ`, below `p₂ᵐ` when `δ < δ₀`; and the ignored constraint (6.6') holds:
`KΠ₂(p₂) = K²Π₁ᵐ ≥ Π₁ᵐ` as `K ≥ 1`. -/
theorem footnote_6_17 {D₁ D₂ : ℝ → ℝ} {δ : ℝ} (hD₂ : Continuous D₂) (c p1m p2m : ℝ)
    (hc2 : c ≤ p2m) (hpos : 0 < saIndustryProfit D₁ c p1m)
    (hlt : saIndustryProfit D₁ c p1m < saIndustryProfit D₂ c p2m) (hδ : 1 / 2 ≤ δ)
    (hδ0 : δ ≤ rsDelta0 (saIndustryProfit D₁ c p1m) (saIndustryProfit D₂ c p2m)) :
    rsK δ * saIndustryProfit D₁ c p1m ≤ saIndustryProfit D₂ c p2m ∧
    (δ < rsDelta0 (saIndustryProfit D₁ c p1m) (saIndustryProfit D₂ c p2m) →
      rsK δ * saIndustryProfit D₁ c p1m < saIndustryProfit D₂ c p2m) ∧
    (∃ p₂, c ≤ p₂ ∧ p₂ ≤ p2m ∧ saIndustryProfit D₂ c p₂ = rsK δ * saIndustryProfit D₁ c p1m ∧
      (δ < rsDelta0 (saIndustryProfit D₁ c p1m) (saIndustryProfit D₂ c p2m) → p₂ < p2m)) ∧
    saIndustryProfit D₁ c p1m ≤ rsK δ * (rsK δ * saIndustryProfit D₁ c p1m) := by
  set u := saIndustryProfit D₁ c p1m with hu
  set v := saIndustryProfit D₂ c p2m with hv
  have hk := claim_6_3_k hpos hlt
  have hδ23 : δ < 2 / 3 := lt_of_le_of_lt hδ0 hk.2
  obtain ⟨hK0, hK1⟩ := sga_rsK (by linarith) hδ23
  have hK := hK1.2 hδ
  have h2 : 0 < 2 - 3 * δ := by linarith
  have e2 : rsK δ * u = δ * u / (2 - 3 * δ) := by unfold rsK; ring
  have hle : rsK δ * u ≤ v := by
    have h := hδ0
    unfold rsDelta0 at h
    rw [le_div_iff₀ (by linarith)] at h
    rw [e2, div_le_iff₀ h2]
    nlinarith
  have hstrict : δ < rsDelta0 u v → rsK δ * u < v := fun h => by
    unfold rsDelta0 at h
    rw [lt_div_iff₀ (by linarith)] at h
    rw [e2, div_lt_iff₀ h2]
    nlinarith
  have hKK : 1 * 1 ≤ rsK δ * rsK δ := mul_le_mul hK hK zero_le_one (by linarith)
  refine ⟨hle, hstrict, ?_, by nlinarith⟩
  have hcont : Continuous (saIndustryProfit D₂ c) := (continuous_id.sub continuous_const).mul hD₂
  have hivt := intermediate_value_Icc hc2 hcont.continuousOn
  rw [saIndustryProfit_self] at hivt
  obtain ⟨p, ⟨hp1, hp2⟩, hpv⟩ := hivt ⟨by positivity, hle⟩
  refine ⟨p, hp1, hp2, hpv, fun h => lt_of_le_of_ne hp2 fun he => ?_⟩
  rw [he] at hpv
  linarith [hstrict h]

/-- **Footnote 17, the other root** (Tirole, p. 249). One must choose `p₂ < p₂ᵐ`: a root
`p₂ > p₂ᵐ` of `Π₂(p₂) = KΠ₁ᵐ < Π₂ᵐ` is not sustainable when (6.7) binds (`δV = Π₂(p₂)/2`),
because a firm could undercut to `p₂ᵐ` in the high state. -/
theorem footnote_6_17_other_root {D₂ : ℝ → ℝ} (c p2m p₂ : SgPrice) (hp : (p2m : ℝ) < p₂)
    (hlt : saIndustryProfit D₂ c p₂ < saIndustryProfit D₂ c p2m) :
    ¬ RsNoUndercut D₂ c p₂ (saIndustryProfit D₂ c p₂ / 2) := by
  intro h
  have := ((rs_state_iff D₂ c p₂ _).1 h).1 p2m p2m.2 hp
  unfold saIndustryProfit at this hlt
  linarith

/-- **Footnote 18** (Tirole, p. 249). Maximising (6.5') subject to (6.6') alone would call for
`p₂ = p₂ᵐ` and `Π₁(p₁) = KΠ₂ᵐ`; no such `p₁` exists, because `K ≥ 1` and `Π₁ᵐ < Π₂ᵐ`. -/
theorem footnote_6_18 {D₁ D₂ : ℝ → ℝ} {δ c p1m p2m : ℝ} (hp1 : IsSaMonopolyPrice D₁ c p1m)
    (hlt : saIndustryProfit D₁ c p1m < saIndustryProfit D₂ c p2m) (hK : 1 ≤ rsK δ) :
    ¬ ∃ p₁, saIndustryProfit D₁ c p₁ = rsK δ * saIndustryProfit D₂ c p2m := by
  rintro ⟨p₁, hp⟩
  have h1 := hp1 p₁
  have h0 := hp1.profit_nonneg
  nlinarith

/-- **Claim** (Tirole, §6.3.2.3, p. 249). Let `1/2 ≤ δ < 2/3` (so `K ≥ 1`), and let `p₂` satisfy
`Π₂(p₂) = KΠ₁ᵐ` with no lower price earning more than `p₂`. Then `(p₁ᵐ, p₂)` satisfies (6.6')
and (6.7'), is sustainable, and solves the program: it maximises `Π₁(p₁) + Π₂(p₂)` even when
(6.6') is ignored, and among ALL sustainable pairs; every optimal sustainable pair has
`Π₁(q₁) = Π₁ᵐ` and `Π₂(q₂) = KΠ₁ᵐ`. -/
theorem claim_6_3_l {D₁ D₂ : ℝ → ℝ} {pb₁ pb₂ δ : ℝ} (hD₁ : IsBertrandDemand D₁ pb₁)
    (hD₂ : IsBertrandDemand D₂ pb₂) (c p1m p₂ : SgPrice) (hp1 : IsSaMonopolyPrice D₁ c p1m)
    (hδ : 1 / 2 ≤ δ) (hδ' : δ < 2 / 3)
    (hmax : ∀ a : ℝ, 0 ≤ a → a < p₂ → saIndustryProfit D₂ c a ≤ saIndustryProfit D₂ c p₂)
    (hval : saIndustryProfit D₂ c p₂ = rsK δ * saIndustryProfit D₁ c p1m) :
    (saIndustryProfit D₁ c p1m ≤ rsK δ * saIndustryProfit D₂ c p₂ ∧
      saIndustryProfit D₂ c p₂ ≤ rsK δ * saIndustryProfit D₁ c p1m) ∧
    IsRsSustainable D₁ D₂ c δ p1m p₂ ∧
    (∀ q₁ q₂ : ℝ, saIndustryProfit D₂ c q₂ ≤ rsK δ * saIndustryProfit D₁ c q₁ →
      saIndustryProfit D₁ c q₁ + saIndustryProfit D₂ c q₂ ≤
        saIndustryProfit D₁ c p1m + saIndustryProfit D₂ c p₂) ∧
    ∀ q₁ q₂ : SgPrice, IsRsSustainable D₁ D₂ c δ q₁ q₂ →
      saIndustryProfit D₁ c q₁ + saIndustryProfit D₂ c q₂ ≤
        saIndustryProfit D₁ c p1m + saIndustryProfit D₂ c p₂ ∧
      (saIndustryProfit D₁ c q₁ + saIndustryProfit D₂ c q₂ =
        saIndustryProfit D₁ c p1m + saIndustryProfit D₂ c p₂ →
        saIndustryProfit D₁ c q₁ = saIndustryProfit D₁ c p1m ∧
          saIndustryProfit D₂ c q₂ = saIndustryProfit D₂ c p₂) := by
  have hδ0 : 0 ≤ δ := by linarith
  obtain ⟨hK0, hK1⟩ := sga_rsK (by linarith) hδ'
  have hK := hK1.2 hδ
  have hu0 := hp1.profit_nonneg
  have h66 : saIndustryProfit D₁ c p1m ≤ rsK δ * saIndustryProfit D₂ c p₂ := by
    have hKK : 1 * 1 ≤ rsK δ * rsK δ := mul_le_mul hK hK zero_le_one (by linarith)
    rw [hval]; nlinarith
  have h67 : saIndustryProfit D₂ c p₂ ≤ rsK δ * saIndustryProfit D₁ c p1m := hval.le
  have hrel : ∀ q₁ q₂ : ℝ, saIndustryProfit D₂ c q₂ ≤ rsK δ * saIndustryProfit D₁ c q₁ →
      saIndustryProfit D₁ c q₁ ≤ saIndustryProfit D₁ c p1m ∧
        saIndustryProfit D₂ c q₂ ≤ saIndustryProfit D₂ c p₂ := fun q₁ q₂ h => by
    have := hp1 q₁
    refine ⟨this, ?_⟩
    rw [hval]
    exact h.trans (mul_le_mul_of_nonneg_left this hK0.le)
  refine ⟨⟨h66, h67⟩, ⟨bertrandStage_nash hD₁ c (by simp), bertrandStage_nash hD₂ c (by simp),
    ?_, ?_⟩, fun q₁ q₂ h => by linarith [(hrel q₁ q₂ h).1, (hrel q₁ q₂ h).2],
    fun q₁ q₂ hq => ?_⟩
  · exact (sga_rs_state_iff hD₁ c p1m _ (fun a _ _ => hp1 a) hu0).2
      ((eq_6_6_prime hδ' _ _).2 h66)
  · exact (sga_rs_state_iff hD₂ c p₂ _ hmax (by rw [hval]; positivity)).2
      ((eq_6_7_prime hδ' _ _).2 h67)
  · have h2 := sga_rs_ic hD₂ c q₂ hq.2.2.2
    have h7 := (eq_6_7_prime hδ' _ _).1 h2
    obtain ⟨b1, b2⟩ := hrel q₁ q₂ h7
    exact ⟨by linarith, fun he => ⟨by linarith, by linarith⟩⟩

/-- **Claim** (Tirole, §6.3.2.3, p. 250). For `δ ∈ [1/2, δ₀)` some collusion is sustainable: in
the low state firms charge the monopoly price `p₁ = p₁ᵐ`, in the high state a price
`p₂ ∈ (c, p₂ᵐ)` below the monopoly price, with `Π₂(p₂) = KΠ₁ᵐ`; this pair maximises industry
profit among all sustainable pairs. (Hypotheses: `Π₁ᵐ > 0`, `Π₁ᵐ < Π₂ᵐ`, `p₂ᵐ > c`, and `Π₂`
nondecreasing on `[0, p₂ᵐ]`.) -/
theorem claim_6_3_m {D₁ D₂ : ℝ → ℝ} {pb₁ pb₂ δ : ℝ} (hD₁ : IsBertrandDemand D₁ pb₁)
    (hD₂ : IsBertrandDemand D₂ pb₂) (c p1m p2m : SgPrice) (hp1 : IsSaMonopolyPrice D₁ c p1m)
    (hc2 : (c : ℝ) < p2m) (hmono : MonotoneOn (saIndustryProfit D₂ c) (Set.Icc 0 (p2m : ℝ)))
    (hpos : 0 < saIndustryProfit D₁ c p1m)
    (hlt : saIndustryProfit D₁ c p1m < saIndustryProfit D₂ c p2m) (hδ : 1 / 2 ≤ δ)
    (hδ0 : δ < rsDelta0 (saIndustryProfit D₁ c p1m) (saIndustryProfit D₂ c p2m)) :
    ∃ p₂ : SgPrice, (c : ℝ) < p₂ ∧ (p₂ : ℝ) < p2m ∧
      saIndustryProfit D₂ c p₂ = rsK δ * saIndustryProfit D₁ c p1m ∧
      IsRsSustainable D₁ D₂ c δ p1m p₂ ∧
      ∀ q₁ q₂ : SgPrice, IsRsSustainable D₁ D₂ c δ q₁ q₂ →
        saIndustryProfit D₁ c q₁ + saIndustryProfit D₂ c q₂ ≤
          saIndustryProfit D₁ c p1m + saIndustryProfit D₂ c p₂ := by
  have hk := claim_6_3_k hpos hlt
  have hδ' : δ < 2 / 3 := hδ0.trans hk.2
  obtain ⟨hK0, -⟩ := sga_rsK (by linarith) hδ'
  obtain ⟨-, -, ⟨p, hcp, -, hpv, hpm⟩, -⟩ :=
    footnote_6_17 hD₂.cont c p1m p2m hc2.le hpos hlt hδ hδ0.le
  have hp2 := hpm hδ0
  have hcp' : (c : ℝ) < p := lt_of_le_of_ne hcp fun he => by
    rw [← he, saIndustryProfit_self] at hpv
    have := mul_pos hK0 hpos
    linarith
  set q : SgPrice := ⟨p, le_trans c.2 hcp⟩
  have hmax : ∀ a : ℝ, 0 ≤ a → a < q → saIndustryProfit D₂ c a ≤ saIndustryProfit D₂ c q :=
    fun a ha haq => hmono ⟨ha, by change a < p at haq; linarith⟩
      ⟨q.2, hp2.le⟩ haq.le
  obtain ⟨-, hs, -, hopt⟩ := claim_6_3_l hD₁ hD₂ c p1m q hp1 hδ hδ' hmax hpv
  exact ⟨q, hcp', hp2, hpv, hs, fun q₁ q₂ h => (hopt q₁ q₂ h).1⟩

/-- **Claim, the endpoint** (Tirole, §6.3.2.3, p. 250, printed `[1/2, δ₀]`). At `δ = δ₀` full
collusion is sustainable (6.4), and every sustainable pair maximising industry profit has
`Π₂(q₂) = Π₂ᵐ`: the optimal high-state price is a monopoly price, not below it. -/
theorem claim_6_3_m_endpoint {D₁ D₂ : ℝ → ℝ} {pb₁ pb₂ : ℝ} (hD₁ : IsBertrandDemand D₁ pb₁)
    (hD₂ : IsBertrandDemand D₂ pb₂) (c p1m p2m : SgPrice) (hp1 : IsSaMonopolyPrice D₁ c p1m)
    (hp2 : IsSaMonopolyPrice D₂ c p2m) (hpos : 0 < saIndustryProfit D₁ c p1m)
    (hlt : saIndustryProfit D₁ c p1m < saIndustryProfit D₂ c p2m) :
    IsRsSustainable D₁ D₂ c (rsDelta0 (saIndustryProfit D₁ c p1m) (saIndustryProfit D₂ c p2m))
        p1m p2m ∧
      ∀ q₁ q₂ : SgPrice, saIndustryProfit D₁ c q₁ + saIndustryProfit D₂ c q₂ =
        saIndustryProfit D₁ c p1m + saIndustryProfit D₂ c p2m →
          saIndustryProfit D₂ c q₂ = saIndustryProfit D₂ c p2m := by
  have hk := claim_6_3_k hpos hlt
  refine ⟨(eq_6_4 hD₁ hD₂ c p1m p2m hp1 hp2 hlt.le (by linarith) (by linarith)).2 le_rfl,
    fun q₁ q₂ he => ?_⟩
  linarith [hp1 q₁, hp2 q₂]

/-! ### A linear example for Application 3 -/

/-- The linear demand `D(p) = max{0, a − p}` with `c = 0`: the monopoly price is `a/2`, with
profit `a²/4`, and `Π` is nondecreasing on `[0, a/2]`. -/
theorem sga_lin_facts {a : ℝ} (ha : 0 < a) :
    IsSaMonopolyPrice (bcLinDemand a) 0 (a / 2) ∧
      saIndustryProfit (bcLinDemand a) 0 (a / 2) = a ^ 2 / 4 ∧
      MonotoneOn (saIndustryProfit (bcLinDemand a) 0) (Set.Icc 0 (a / 2)) := by
  have hm : saIndustryProfit (bcLinDemand a) 0 (a / 2) = a ^ 2 / 4 := by
    simp only [saIndustryProfit, bcLinDemand, sub_zero]
    rw [max_eq_right (by linarith)]
    ring
  refine ⟨fun p => ?_, hm, fun x hx y hy hxy => ?_⟩
  · rw [hm]
    simp only [saIndustryProfit, bcLinDemand, sub_zero]
    rcases le_total (a - p) 0 with h | h
    · rw [max_eq_left h, mul_zero]; positivity
    · rw [max_eq_right h]; nlinarith [sq_nonneg (p - a / 2)]
  · simp only [saIndustryProfit, bcLinDemand, sub_zero]
    rw [max_eq_right (by linarith [hx.2]), max_eq_right (by linarith [hy.2])]
    nlinarith [mul_nonneg (sub_nonneg.2 hxy) (by linarith [hx.2, hy.2] : (0 : ℝ) ≤ a - x - y)]

/-- The cost `c = 0`. -/
def sgaC0 : SgPrice := ⟨0, by simp⟩

/-- **Claim, examples** (Tirole, §6.3.2.3, p. 250): "`p₂` can be higher or lower than `p₁`,
depending on the demand function". Take `D₁(p) = max{0, 1 − p}`, `D₂(p) = max{0, 2 − p}`, `c = 0`:
`p₁ᵐ = 1/2`, `Π₁ᵐ = 1/4`, `p₂ᵐ = 1`, `Π₂ᵐ = 1`, `δ₀ = 8/13`. At `δ = 14/25` (`K = 7/4`) the
optimal sustainable pair is `(1/2, 1/4)`, so `p₂ < p₁`; at `δ = 30/49` (`K = 15/4`) it is
`(1/2, 3/4)`, so `p₁ < p₂ < p₂ᵐ`. -/
theorem claim_6_3_m_example :
    rsDelta0 (saIndustryProfit (bcLinDemand 1) sgaC0 (1 / 2))
        (saIndustryProfit (bcLinDemand 2) sgaC0 1) = 8 / 13 ∧
    (IsRsSustainable (bcLinDemand 1) (bcLinDemand 2) sgaC0 (14 / 25) ⟨1 / 2, by norm_num⟩
        ⟨1 / 4, by norm_num⟩ ∧
      ∀ q₁ q₂ : SgPrice, IsRsSustainable (bcLinDemand 1) (bcLinDemand 2) sgaC0 (14 / 25) q₁ q₂ →
        saIndustryProfit (bcLinDemand 1) sgaC0 q₁ + saIndustryProfit (bcLinDemand 2) sgaC0 q₂ ≤
          saIndustryProfit (bcLinDemand 1) sgaC0 (1 / 2) +
            saIndustryProfit (bcLinDemand 2) sgaC0 (1 / 4)) ∧
    (IsRsSustainable (bcLinDemand 1) (bcLinDemand 2) sgaC0 (30 / 49) ⟨1 / 2, by norm_num⟩
        ⟨3 / 4, by norm_num⟩ ∧
      ∀ q₁ q₂ : SgPrice, IsRsSustainable (bcLinDemand 1) (bcLinDemand 2) sgaC0 (30 / 49) q₁ q₂ →
        saIndustryProfit (bcLinDemand 1) sgaC0 q₁ + saIndustryProfit (bcLinDemand 2) sgaC0 q₂ ≤
          saIndustryProfit (bcLinDemand 1) sgaC0 (1 / 2) +
            saIndustryProfit (bcLinDemand 2) sgaC0 (3 / 4)) := by
  have hc : ((sgaC0 : SgPrice) : ℝ) = 0 := rfl
  obtain ⟨h1m, h1v, -⟩ := sga_lin_facts (a := 1) one_pos
  obtain ⟨-, h2v, h2mono⟩ := sga_lin_facts (a := 2) two_pos
  norm_num at h1v h2v h2mono
  have hD₁ := bcLinDemand_isBertrand 1
  have hD₂ := bcLinDemand_isBertrand 2
  have hmax : ∀ p : ℝ, p ≤ 1 → ∀ a : ℝ, 0 ≤ a → a < p →
      saIndustryProfit (bcLinDemand 2) 0 a ≤ saIndustryProfit (bcLinDemand 2) 0 p :=
    fun p hp a ha hap => h2mono ⟨ha, by linarith⟩ ⟨by linarith, hp⟩ hap.le
  have hv : ∀ p : ℝ, p ≤ 2 → saIndustryProfit (bcLinDemand 2) 0 p = p * (2 - p) := fun p hp => by
    simp only [saIndustryProfit, bcLinDemand, sub_zero]
    rw [max_eq_right (by linarith)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hc, h1v, h2v, rsDelta0]; norm_num
  · obtain ⟨-, hs, -, hopt⟩ := claim_6_3_l (δ := 14 / 25) hD₁ hD₂ sgaC0 ⟨1 / 2, by norm_num⟩
      ⟨1 / 4, by norm_num⟩ (by rw [hc]; exact h1m) (by norm_num) (by norm_num)
      (by rw [hc]; exact hmax (1 / 4) (by norm_num))
      (by rw [hc]; change saIndustryProfit (bcLinDemand 2) 0 (1 / 4) = _
          rw [hv _ (by norm_num), h1v, rsK]; norm_num)
    exact ⟨hs, fun q₁ q₂ h => (hopt q₁ q₂ h).1⟩
  · obtain ⟨-, hs, -, hopt⟩ := claim_6_3_l (δ := 30 / 49) hD₁ hD₂ sgaC0 ⟨1 / 2, by norm_num⟩
      ⟨3 / 4, by norm_num⟩ (by rw [hc]; exact h1m) (by norm_num) (by norm_num)
      (by rw [hc]; exact hmax (3 / 4) (by norm_num))
      (by rw [hc]; change saIndustryProfit (bcLinDemand 2) 0 (3 / 4) = _
          rw [hv _ (by norm_num), h1v, rsK]; norm_num)
    exact ⟨hs, fun q₁ q₂ h => (hopt q₁ q₂ h).1⟩

/-- **Counterexample to the closed endpoint** (Tirole, p. 250, `[1/2, δ₀]`). In the linear example
(`δ₀ = 8/13`), at `δ = δ₀` full collusion `(1/2, 1)` is sustainable, and every pair with maximal
industry profit has `p₂ = 1 = p₂ᵐ`: no optimal collusion has `p₂ < p₂ᵐ`. -/
theorem claim_6_3_m_endpoint_example :
    IsRsSustainable (bcLinDemand 1) (bcLinDemand 2) sgaC0 (8 / 13) ⟨1 / 2, by norm_num⟩
        ⟨1, by norm_num⟩ ∧
      ∀ q₁ q₂ : SgPrice,
        saIndustryProfit (bcLinDemand 1) sgaC0 q₁ + saIndustryProfit (bcLinDemand 2) sgaC0 q₂ =
          saIndustryProfit (bcLinDemand 1) sgaC0 (1 / 2) +
            saIndustryProfit (bcLinDemand 2) sgaC0 1 → (q₂ : ℝ) = 1 := by
  have hc : ((sgaC0 : SgPrice) : ℝ) = 0 := rfl
  obtain ⟨h1m, h1v, -⟩ := sga_lin_facts (a := 1) one_pos
  obtain ⟨h2m, h2v, -⟩ := sga_lin_facts (a := 2) two_pos
  norm_num at h1v h2v h2m
  have hD₁ := bcLinDemand_isBertrand 1
  have hD₂ := bcLinDemand_isBertrand 2
  obtain ⟨hs, hopt⟩ := claim_6_3_m_endpoint hD₁ hD₂ sgaC0 ⟨1 / 2, by norm_num⟩ ⟨1, by norm_num⟩
    (by rw [hc]; exact h1m) (by rw [hc]; exact h2m) (by rw [hc, h1v]; norm_num)
    (by rw [hc, h1v]; change (1 : ℝ) / 4 < saIndustryProfit (bcLinDemand 2) 0 1; rw [h2v]
        norm_num)
  have hd : rsDelta0 (saIndustryProfit (bcLinDemand 1) sgaC0 (1 / 2))
      (saIndustryProfit (bcLinDemand 2) sgaC0 1) = 8 / 13 := by
    rw [hc, h1v]; change rsDelta0 (1 / 4) (saIndustryProfit (bcLinDemand 2) 0 1) = _
    rw [h2v, rsDelta0]; norm_num
  refine ⟨by rw [← hd]; exact hs, fun q₁ q₂ he => ?_⟩
  have h := hopt q₁ q₂ he
  rw [hc] at h
  change saIndustryProfit (bcLinDemand 2) 0 q₂ = saIndustryProfit (bcLinDemand 2) 0 1 at h
  rw [h2v] at h
  simp only [saIndustryProfit, bcLinDemand, sub_zero] at h
  rcases le_total (2 - (q₂ : ℝ)) 0 with h' | h'
  · rw [max_eq_left h'] at h; norm_num at h
  · rw [max_eq_right h'] at h
    nlinarith [sq_nonneg ((q₂ : ℝ) - 1)]

/-! ### Exercise 6.4: growing or declining demand (pp. 250, 272) -/

/-- Exercise 6.4 (p. 250): at date `t` (a history of length `t`) demand is `μᵗD(p)`; the
per-period payoff is the Bertrand profit with that demand. -/
noncomputable def growU {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ℝ → ℝ) (c : SgPrice)
    (μ : ℝ) : ι → SgHist ι → (ι → SgPrice) → ℝ :=
  fun i h p => bertrandStage (fun q => μ ^ h.length * x q) c i p

/-- Perfect equilibrium of the supergame with demand `μᵗD(p)`: at every history no firm gains by
changing its strategy from that date on. -/
def IsGrowPerfect {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ℝ → ℝ) (c : SgPrice) (μ δ : ℝ)
    (σ : SgProfile ι) : Prop :=
  ∀ i (τ : SgHist ι → SgPrice) h,
    osValue (growU x c μ) δ (update σ i τ) h i ≤ osValue (growU x c μ) δ σ h i

/-- Scaling demand by `k` scales Bertrand profits by `k`. -/
theorem sga_stage_scale {ι : Type*} [Fintype ι] (x : ℝ → ℝ) (c : ℝ) (k : ℝ)
    (i : ι) (p : ι → SgPrice) :
    bertrandStage (fun q => k * x q) c i p = k * bertrandStage x c i p := by
  simp only [bertrandStage, bertrandProfit, bertrandSales]
  split_ifs <;> ring

/-- The value with growing demand is `μ^{|h|}` times the value of the stationary supergame with
discount factor `δμ`. -/
theorem sga_grow_value {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ℝ → ℝ) (c : SgPrice)
    (μ δ : ℝ) (σ : SgProfile ι) (h : SgHist ι) (i : ι) :
    osValue (growU x c μ) δ σ h i =
      μ ^ h.length * osValue (stageU (bertrandStage x c)) (δ * μ) σ h i := by
  unfold osValue
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [growU, stageU, sga_stage_scale, osPath_length]
  ring

/-- With `μ > 0`, a profile is a perfect equilibrium of the growing-demand supergame with
discount factor `δ` iff it is one of the stationary supergame with discount factor `δμ`. -/
theorem sga_grow_perfect_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ℝ → ℝ) (c : SgPrice)
    {μ : ℝ} (hμ : 0 < μ) (δ : ℝ) (σ : SgProfile ι) :
    IsGrowPerfect x c μ δ σ ↔ IsSgPerfect x c (δ * μ) σ := by
  unfold IsGrowPerfect
  simp only [IsSgPerfect, IsRepeatedSPNE, sga_grow_value]
  exact forall_congr' fun i => forall_congr' fun τ => forall_congr' fun h =>
    mul_le_mul_iff_of_pos_left (pow_pos hμ _)

/-- **Exercise 6.4** (Tirole, p. 250; Answer p. 272). `n ≥ 2` firms with marginal cost `c`,
demand `μᵗD(p)` at date `t`, `μ > 0`, `μδ < 1`. Full collusion (all charge `pᵐ`, sustained by
reversion to `c` forever) is a perfect equilibrium iff `δμ ≥ 1 − 1/n`. -/
theorem exercise_6_4 {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ℝ → ℝ} {pbar μ δ : ℝ}
    (hx : IsBertrandDemand x pbar) (c pm : SgPrice) (hpbar : 0 ≤ pbar) (hμ : 0 < μ)
    (hδ0 : 0 ≤ δ) (hδμ : δ * μ < 1) (h2 : 2 ≤ Fintype.card ι) (hpm : IsSaMonopolyPrice x c pm)
    (hpc : (c : ℝ) < pm) (hxp : 0 < x pm) :
    IsGrowPerfect x c μ δ (sgTrigger ι pm c) ↔ 1 - 1 / (Fintype.card ι : ℝ) ≤ δ * μ := by
  rw [sga_grow_perfect_iff x c hμ]
  exact claim_6_3_i hx c pm hpbar (by positivity) hδμ h2 hpm hpc hxp

/-- **Exercise 6.4, the Answer's inequality** (Tirole, p. 272). With `Πᵐ > 0`, `n ≥ 1`,
`0 ≤ δμ < 1`: `((n − 1)/n)Πᵐ ≤ (Πᵐ/n)(δμ + δ²μ² + ⋯)` iff `δμ ≥ 1 − 1/n` (the gain from
deviating against the long-term loss). -/
theorem exercise_6_4_answer {P q : ℝ} {n : ℕ} (hP : 0 < P) (hn : 1 ≤ n) (hq0 : 0 ≤ q)
    (hq1 : q < 1) :
    ((n : ℝ) - 1) / n * P ≤ P / n * ∑' t : ℕ, q ^ (t + 1) ↔ 1 - 1 / (n : ℝ) ≤ q := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1q : 0 < 1 - q := by linarith
  have hs : ∑' t : ℕ, q ^ (t + 1) = q / (1 - q) := by
    simp_rw [pow_succ]
    rw [tsum_mul_right, tsum_geometric_of_lt_one hq0 hq1, div_eq_inv_mul]
  have hid : P / n * (q / (1 - q)) - ((n : ℝ) - 1) / n * P = P / (1 - q) * (q - (1 - 1 / n)) := by
    field_simp
    ring
  rw [hs, ← sub_nonneg, hid, mul_nonneg_iff_of_pos_left (div_pos hP h1q), sub_nonneg]

/-- **Exercise 6.4, expanding versus declining industries** (Tirole, p. 250; Answer p. 272). For
`μ > 0` the set of discount factors `δ ∈ [0, 1/μ)` for which full collusion is sustainable is
`[(1 − 1/n)/μ, 1/μ)`; the threshold `(1 − 1/n)/μ` is strictly decreasing in `μ`, below the
stationary threshold `1 − 1/n` in an expanding industry (`μ > 1`) and above it in a declining one
(`μ < 1`): collusion is easier to sustain when the market grows. -/
theorem exercise_6_4_ii {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ℝ → ℝ} {pbar μ : ℝ}
    (hx : IsBertrandDemand x pbar) (c pm : SgPrice) (hpbar : 0 ≤ pbar) (hμ : 0 < μ)
    (h2 : 2 ≤ Fintype.card ι) (hpm : IsSaMonopolyPrice x c pm) (hpc : (c : ℝ) < pm)
    (hxp : 0 < x pm) :
    {δ : ℝ | 0 ≤ δ ∧ δ * μ < 1 ∧ IsGrowPerfect x c μ δ (sgTrigger ι pm c)} =
      Set.Ico ((1 - 1 / (Fintype.card ι : ℝ)) / μ) (1 / μ) ∧
    StrictAntiOn (fun m : ℝ => (1 - 1 / (Fintype.card ι : ℝ)) / m) (Set.Ioi 0) ∧
    (1 < μ → (1 - 1 / (Fintype.card ι : ℝ)) / μ < 1 - 1 / (Fintype.card ι : ℝ)) ∧
    (μ < 1 → 1 - 1 / (Fintype.card ι : ℝ) < (1 - 1 / (Fintype.card ι : ℝ)) / μ) := by
  have hn : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast h2
  have hA : 0 < 1 - 1 / (Fintype.card ι : ℝ) := by
    have : 1 / (Fintype.card ι : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hn
    linarith
  refine ⟨Set.ext fun δ => ?_, fun a ha b hb hab => ?_, fun h => div_lt_self hA h, fun h => ?_⟩
  · rw [Set.mem_Ico]
    change (0 ≤ δ ∧ δ * μ < 1 ∧ IsGrowPerfect x c μ δ (sgTrigger ι pm c)) ↔ _
    constructor
    · rintro ⟨hδ0, hδμ, hp⟩
      have := (exercise_6_4 hx c pm hpbar hμ hδ0 hδμ h2 hpm hpc hxp).1 hp
      exact ⟨by rw [div_le_iff₀ hμ]; exact this, by rw [lt_div_iff₀ hμ]; exact hδμ⟩
    · rintro ⟨h1, h2'⟩
      rw [div_le_iff₀ hμ] at h1
      rw [lt_div_iff₀ hμ] at h2'
      have hδ0 : 0 ≤ δ := by
        by_contra hneg
        push Not at hneg
        nlinarith
      exact ⟨hδ0, h2', (exercise_6_4 hx c pm hpbar hμ hδ0 h2' h2 hpm hpc hxp).2 h1⟩
  · exact div_lt_div_of_pos_left hA ha hab
  · rw [lt_div_iff₀ hμ]
    nlinarith

/-- **Instance of `exercise_6_4`.** With `D(p) = max{0, 10 − p}`, `c = 1`, `pᵐ = 11/2`, two
firms and demand doubling every period (`μ = 2`), full collusion is sustainable for
`δ ∈ [0, 1/2)` iff `δ ≥ 1/4` (half the stationary threshold `1/2`). -/
theorem exercise_6_4_instance (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ * 2 < 1) :
    IsGrowPerfect (bcLinDemand 10) cexC1 2 δ (sgTrigger (Fin 2) sgInstPm cexC1) ↔ 1 / 4 ≤ δ := by
  obtain ⟨hx, hpm, -, -, -⟩ := sg_instance
  have hc : ((cexC1 : SgPrice) : ℝ) = 1 := rfl
  have hp : ((sgInstPm : SgPrice) : ℝ) = 11 / 2 := rfl
  rw [exercise_6_4 hx cexC1 sgInstPm (by norm_num) two_pos hδ0 hδ (by simp) (by rwa [hc, hp])
    (by rw [hc, hp]; norm_num) (by rw [hp]; simp only [bcLinDemand]; norm_num)]
  simp only [Fintype.card_fin]
  constructor <;> intro h <;> linarith

end TIO.DynamicPriceCompetition

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Cost asymmetries, multimarket contact, secret price cuts, discussion
(Tirole, §6.3.2.4-§6.3.4, pp. 250-253, Exercises 6.5-6.7, answers pp. 272-273)

* **Application 4 and Exercise 6.5 (cost asymmetries, pp. 250, 272-273).** A genuine repeated
  game on MWG's framework (`IsRepeatedSPNE`, `nashReversion` via `sgTrigger`): the stage game
  `esStage` has firms with unit costs `c₁ < c₂` choosing prices; the lower price takes the market,
  and at the agreed common price `p*` the agreement splits the market `s₁*`, `1 − s₁*` (the
  agreement fixes production); at any other common price the low-cost firm serves the market
  (MWG's tie rule), which makes Bertrand reversion `(c₂, c₂)` a stage equilibrium
  (`es_stage_nash`). `exercise_6_5`: the trigger strategies are a perfect equilibrium iff
  constraint (1) `Π¹ᵐ − Π¹* ≤ δ(Π¹* − (c₂ − c₁)D(c₂))/(1 − δ)` and firm 2's constraint hold;
  `exercise_6_5_set`: iff `s̲₁(δ) ≤ s₁* ≤ δ` with `s̲₁(δ) > 0` (`esLowShare`);
  `footnote_6_54` (corrected: also needs `s₁* < 1`), `footnote_6_54_counterexample(_instance)`;
  `footnote_6_21`: Bertrand profit `(c₂ − c₁)D(c₂) > 0` but minimax `0`, and every perfect
  equilibrium gives firm 1 at least `0`; `exercise_6_5_turns`: taking turns gives average
  payoffs `δΠ₁ᵐ/(1 + δ)`, `Π₂ᵐ/(1 + δ)` `→ Π₁ᵐ/2, Π₂ᵐ/2`; `es_instance`,
  `exercise_6_5_instance`: linear demand.
* **Application 5 (multimarket contact, p. 251).** Firm `0`'s price sequences in two markets
  against the rival's trigger, which reacts to every observed deviation in the market
  concerned (single-market contact: `mmSingle5`) or in both (multimarket contact: `mmMulti5`);
  market 1 meets every period, market 2 every even period (`mmMeet5`). `claim_6_3_n` (the
  single-market constraint `δ ≥ 1/2`), `mm5_single_iff` (single contact: `δ ≥ 1/2` and
  `δ² ≥ 1/2`; market 2 has implicit discount factor `δ²`, `mm5_single_value`), `eq_6_8`, `eq_6_9`
  (multimarket contact: iff `4δ² + δ − 2 ≥ 0`, root `(−1 + √33)/8 ≈ 0.5931`),
  `claim_6_3_n_multimarket` (`δ² < 1/2 < δ`), `claim_6_3_o` (`δ = 0.6`), `claim_6_3_p` (pooling).
* **Exercise 6.6 (p. 251; answer p. 273).** Both markets meet every period; prices in market 1
  are observed after one period, in market 2 after two. `exercise_6_6_i` (via Application 2's
  `claim_6_3_j`: `δ ≥ 1/√2`), `exercise_6_6_ii` (multimarket contact: `δ ≥ (1 + √17)/8 ≈ 0.640`,
  optimal deviation over all deviation patterns), `exercise_6_6_ii_answer`.
* **§6.3.4.2 (p. 253).** Survival probability `q` per period: `claim_6_3_r` (finite horizon
  almost surely; expected payoffs and perfect equilibria are those of the supergame with
  `δ̃ = δq`; collusion at `pᵐ` iff `δq ≥ 1/2`).

§6.3.3 (secret price cuts; the model is §6.7.1), Exercise 6.7, §6.3.4.1 and §6.3.4.3 are verbal.

Departures (docs/corrections.md): in Applications 5 and 6.6 (as in Application 2,
`claim_6_3_j`) sustainability is the Nash condition of firm `0` against the rival's trigger
over all price sequences (strategies with lagged observation are not modelled in MWG's
framework); "no amount of collusion" in market 2 is proved for triggers at every price `p > c`;
(6.8) is proved to be necessary as well as sufficient; footnote 54 needs `s₁* < 1`; Exercise
6.5's hypotheses on `p*` (`p₁ᵐ ≤ p*`, firm 2's profit nondecreasing below `p*`, non-drastic
costs) are those efficient allocations satisfy; the sustainability of taking turns is not
formalised.
-/

namespace TIO.DynamicPriceCompetition

open MWG.MarketPower MWG.DynamicGames Function Filter Topology

/-! ### Generic tools for deviation sequences -/

/-- Splitting a discounted sum at the first deviation date `T`: if two bounded per-period
profit streams agree before `T` and the continuation from `T` of the first is no larger, so is
its present value. -/
theorem mm_split {δ M : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {F G : ℕ → ℝ} (hF : ∀ t, |F t| ≤ M)
    (hG : ∀ t, |G t| ≤ M) (T : ℕ) (hpre : ∀ t < T, F t = G t)
    (htail : ∑' i, δ ^ i * F (T + i) ≤ ∑' i, δ ^ i * G (T + i)) :
    ∑' t, δ ^ t * F t ≤ ∑' t, δ ^ t * G t := by
  have hsg := summable_geometric_of_lt_one hδ0 hδ1
  have hs : ∀ H : ℕ → ℝ, (∀ t, |H t| ≤ M) → Summable fun t => δ ^ t * H t := fun H hH =>
    Summable.of_norm_bounded (hsg.mul_right M) fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hδ0 t)]
      exact mul_le_mul_of_nonneg_left (hH t) (pow_nonneg hδ0 t)
  have hsplit : ∀ H : ℕ → ℝ, (∀ t, |H t| ≤ M) → ∑' t, δ ^ t * H t =
      ∑ t ∈ Finset.range T, δ ^ t * H t + δ ^ T * ∑' i, δ ^ i * H (T + i) := by
    intro H hH
    rw [← (hs H hH).sum_add_tsum_nat_add T, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun i => ?_
    rw [add_comm i T, pow_add]
    ring
  rw [hsplit F hF, hsplit G hG, Finset.sum_congr rfl fun t ht => by
    rw [hpre t (Finset.mem_range.1 ht)]]
  have := mul_le_mul_of_nonneg_left htail (pow_nonneg hδ0 T)
  linarith

/-- If a bounded stream is nonpositive from `T + D` on, its continuation from `T` is at most the
discounted sum of its first `D` terms. -/
theorem mm_tail {δ M : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {F : ℕ → ℝ} (hF : ∀ t, |F t| ≤ M)
    (T D : ℕ) (hz : ∀ i, D ≤ i → F (T + i) ≤ 0) :
    ∑' i, δ ^ i * F (T + i) ≤ ∑ i ∈ Finset.range D, δ ^ i * F (T + i) := by
  have hsg := summable_geometric_of_lt_one hδ0 hδ1
  have hs : Summable fun i => δ ^ i * F (T + i) :=
    Summable.of_norm_bounded (hsg.mul_right M) fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hδ0 t)]
      exact mul_le_mul_of_nonneg_left (hF _) (pow_nonneg hδ0 t)
  rw [← hs.sum_add_tsum_nat_add D]
  have : ∑' i, δ ^ (i + D) * F (T + (i + D)) ≤ 0 :=
    tsum_nonpos fun i => mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hδ0 _) (hz _ (by omega))
  linarith

/-- The discounted value of a constant stream from any date. -/
theorem mm_const_tail {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (g : ℝ) :
    ∑' i : ℕ, δ ^ i * g = g / (1 - δ) := by
  rw [tsum_mul_right, tsum_geometric_of_lt_one hδ0 hδ1, div_eq_inv_mul]

/-! ### A single market with a one-period observation lag -/

open Classical in
/-- The rival's trigger in a single market where a price is observed one period after it is
charged: at date `t` it charges `p` iff the firm charged `p` at every date `s < t`, and `c`
otherwise. -/
noncomputable def mmLagRival (p c : SgPrice) (b : ℕ → SgPrice) (t : ℕ) : SgPrice :=
  if ∀ s < t, b s = p then p else c

/-- Firm `0`'s present value `∑ dᵗΠ⁰(b_t, r_t)` from the price sequence `b` against the rival's
trigger `r_t` (`mmLagRival`) with per-meeting discount factor `d`. -/
noncomputable def mmLagValue (x : ℝ → ℝ) (c p : SgPrice) (d : ℝ) (b : ℕ → SgPrice) : ℝ :=
  ∑' t : ℕ, d ^ t * bertrandStage x c 0 ![b t, mmLagRival p c b t]

/-- Conforming to the trigger at `p` yields `(Π(p)/2)/(1 − d)`. -/
theorem mm_lag_conform (x : ℝ → ℝ) (c p : SgPrice) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) :
    mmLagValue x c p d (fun _ => p) = saIndustryProfit x c p / 2 / (1 - d) := by
  unfold mmLagValue
  rw [← mm_const_tail hd0 hd1]
  refine tsum_congr fun t => ?_
  have hr : mmLagRival p c (fun _ => p) t = p := by simp [mmLagRival]
  rw [hr, ← sg_stage_const x c p 0]
  congr 2
  funext i
  fin_cases i <;> rfl

/-- Undercutting the trigger price `p` once and forever with `b ∈ (c, p)` yields `Π(b)`: the
rival reacts from the next meeting on, after which nothing is earned. -/
theorem mm_lag_undercut (x : ℝ → ℝ) (c p b : SgPrice) (d : ℝ) (hcb : (c : ℝ) < b)
    (hbp : (b : ℝ) < p) : mmLagValue x c p d (fun _ => b) = saIndustryProfit x c b := by
  unfold mmLagValue
  rw [tsum_eq_single 0 fun t ht => ?_]
  · have hr : mmLagRival p c (fun _ => b) 0 = p := by simp [mmLagRival]
    rw [hr, (sg_stage_lead x c b p hbp).1, pow_zero, one_mul]
  · have hne : b ≠ p := fun h => by rw [h] at hbp; exact lt_irrefl _ hbp
    have hr : mmLagRival p c (fun _ => b) t = c := by
      simp only [mmLagRival]
      split_ifs with h
      · exact absurd (h 0 (Nat.pos_of_ne_zero ht)) hne
      · rfl
    rw [hr, (sg_stage_lead x c c b hcb).2.2.1, mul_zero]

/-- **Necessity in a single market with a one-period lag.** If no price sequence beats conforming
to the trigger at a price `p > c` with `D(p) > 0`, then `d ≥ 1/2`. -/
theorem mm_lag_necessary {x : ℝ → ℝ} {pbar d : ℝ} (hx : IsBertrandDemand x pbar) (c p : SgPrice)
    (hd0 : 0 ≤ d) (hd1 : d < 1) (hcp : (c : ℝ) < p) (hxp : 0 < x p)
    (H : ∀ b : ℕ → SgPrice, mmLagValue x c p d b ≤ mmLagValue x c p d fun _ => p) :
    1 / 2 ≤ d := by
  have h1d : 0 < 1 - d := by linarith
  set P := saIndustryProfit x c p with hP
  have hPpos : 0 < P := mul_pos (by linarith) hxp
  have hB : 0 ≤ P / 2 / (1 - d) := by positivity
  have hb : ∀ a : ℝ, 0 ≤ a → a < p → (a - c) * x a ≤ P / 2 / (1 - d) := by
    intro a ha hap
    rcases le_or_gt a c with hac | hac
    · have : (a - c) * x a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (hx.nonneg a)
      linarith
    · have := H fun _ => ⟨a, ha⟩
      rwa [mm_lag_undercut x c p ⟨a, ha⟩ d hac hap, mm_lag_conform x c p hd0 hd1] at this
  have h := rbx_le_of_below hx.cont c.2 hcp hb
  rw [le_div_iff₀ h1d] at h
  have : P * (1 - d) ≤ P / 2 := h
  nlinarith

/-- **Sufficiency in a single market with a one-period lag.** For `d ≥ 1/2` no price sequence
beats conforming to the trigger at a monopoly price `pᵐ`. -/
theorem mm_lag_sufficient {x : ℝ → ℝ} {pbar d : ℝ} (hx : IsBertrandDemand x pbar)
    (c pm : SgPrice) (hpbar : 0 ≤ pbar) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hpm : IsSaMonopolyPrice x c pm) (hd : 1 / 2 ≤ d) (b : ℕ → SgPrice) :
    mmLagValue x c pm d b ≤ mmLagValue x c pm d fun _ => pm := by
  classical
  set P := saIndustryProfit x c pm with hP
  have hP0 : 0 ≤ P := hpm.profit_nonneg
  have h1d : 0 < 1 - d := by linarith
  by_cases hall : ∀ s, b s = pm
  · rw [show b = fun _ => pm from funext hall]
  push Not at hall
  set T := Nat.find hall
  have hT : b T ≠ pm := Nat.find_spec hall
  have hbef : ∀ s < T, b s = pm := fun s hs => by
    have := Nat.find_min hall hs
    push Not at this
    exact this
  set M := (pbar + c) * x 0
  have hM := sg_bound hx c hpbar
  have hconf : mmLagValue x c pm d (fun _ => pm) = ∑' t : ℕ, d ^ t * (P / 2) := by
    rw [mm_lag_conform x c pm hd0 hd1, mm_const_tail hd0 hd1]
  rw [hconf]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ![pm, pm])
  refine mm_split hd0 hd1 (M := M) (F := fun t => bertrandStage x c 0 ![b t, mmLagRival pm c b t])
    (fun t => hM 0 _) (fun _ => ?_) T (fun t ht => ?_) ?_
  · rw [abs_of_nonneg (by positivity)]
    have h := (sga_lag_stage hx c pm hpm pm pm).2.2.2
    have h2 := hM 0 ![pm, pm]
    rw [h, abs_of_nonneg (by positivity)] at h2
    exact h2
  · have hr : mmLagRival pm c b t = pm := by
      simp only [mmLagRival]
      split_ifs with h
      · rfl
      · exact absurd (fun s hs => hbef s (by omega)) h
    rw [hbef t ht, hr, (sga_lag_stage hx c pm hpm pm pm).2.2.2]
  · refine (mm_tail hd0 hd1 (F := fun t => bertrandStage x c 0 ![b t, mmLagRival pm c b t])
      (fun t => hM 0 _) T 1 fun i hi => ?_).trans ?_
    · have hr : mmLagRival pm c b (T + i) = c := by
        simp only [mmLagRival]
        split_ifs with h
        · exact absurd (h T (by omega)) hT
        · rfl
      rw [hr]
      exact (sga_lag_stage hx c pm hpm _ pm).2.1
    · rw [mm_const_tail hd0 hd1, Finset.sum_range_one, pow_zero, one_mul, add_zero]
      refine ((sga_lag_stage hx c pm hpm _ _).1).trans ?_
      rw [le_div_iff₀ h1d]
      nlinarith

/-- **A single market with a one-period lag** (Tirole, p. 251, the constraint
`Πᵐ/2 ≤ δ(Πᵐ/2)(1 + δ + ⋯)`). No price sequence of firm `0` beats conforming to the rival's
trigger at the monopoly price iff `d ≥ 1/2`. -/
theorem mm_lag_iff {x : ℝ → ℝ} {pbar d : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpbar : 0 ≤ pbar) (hd0 : 0 ≤ d) (hd1 : d < 1) (hpm : IsSaMonopolyPrice x c pm)
    (hpc : (c : ℝ) < pm) (hxp : 0 < x pm) :
    (∀ b : ℕ → SgPrice, mmLagValue x c pm d b ≤ mmLagValue x c pm d fun _ => pm) ↔ 1 / 2 ≤ d :=
  ⟨mm_lag_necessary hx c pm hd0 hd1 hpc hxp,
    fun hd b => mm_lag_sufficient hx c pm hpbar hd0 hd1 hpm hd b⟩

/-! ### Two markets -/

/-- Firm `0`'s profit at date `t` in two markets `k = 0, 1` (Tirole's markets 1 and 2): `w k t`
is `1` if market `k` meets at `t` and `0` otherwise; `a k t` is firm `0`'s price and `r k t` its
rival's price in market `k`. Each market is the Bertrand duopoly of `Supergame`. -/
noncomputable def mmPeriod (x : ℝ → ℝ) (c : SgPrice) (w : Fin 2 → ℕ → ℝ)
    (a r : Fin 2 → ℕ → SgPrice) (t : ℕ) : ℝ :=
  w 0 t * bertrandStage x c 0 ![a 0 t, r 0 t] + w 1 t * bertrandStage x c 0 ![a 1 t, r 1 t]

/-- Firm `0`'s present value `∑ δᵗ(profit in both markets at t)`. -/
noncomputable def mmValue (x : ℝ → ℝ) (c : SgPrice) (δ : ℝ) (w : Fin 2 → ℕ → ℝ)
    (a r : Fin 2 → ℕ → SgPrice) : ℝ :=
  ∑' t : ℕ, δ ^ t * mmPeriod x c w a r t

/-- Per-period profits in two markets are bounded. -/
theorem mm_period_bound {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar) (c : SgPrice)
    (hpbar : 0 ≤ pbar) {w : Fin 2 → ℕ → ℝ} (hw : ∀ k t, 0 ≤ w k t ∧ w k t ≤ 1)
    (a r : Fin 2 → ℕ → SgPrice) (t : ℕ) :
    |mmPeriod x c w a r t| ≤ 2 * ((pbar + c) * x 0) := by
  have hM := sg_bound hx c hpbar
  have h1 : ∀ k (q : Fin 2 → SgPrice), |w k t * bertrandStage x c 0 q| ≤ (pbar + c) * x 0 :=
    fun k q => by
      rw [abs_mul, abs_of_nonneg (hw k t).1]
      have := hM 0 q
      have h0 : 0 ≤ |bertrandStage x c 0 q| := abs_nonneg _
      nlinarith [(hw k t).2]
  unfold mmPeriod
  refine (abs_add_le _ _).trans ?_
  linarith [h1 0 ![a 0 t, r 0 t], h1 1 ![a 1 t, r 1 t]]

/-- Profit bounds in two markets: at most `w₀Πᵐ + w₁Πᵐ`; at most `0` once the rival charges `c`
in both markets. -/
theorem mm_period_le {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpm : IsSaMonopolyPrice x c pm) {w : Fin 2 → ℕ → ℝ} (hw : ∀ k t, 0 ≤ w k t ∧ w k t ≤ 1)
    (a r : Fin 2 → ℕ → SgPrice) (t : ℕ) :
    mmPeriod x c w a r t ≤ (w 0 t + w 1 t) * saIndustryProfit x c pm ∧
      (r 0 t = c → r 1 t = c → mmPeriod x c w a r t ≤ 0) := by
  unfold mmPeriod
  refine ⟨?_, fun h0 h1 => ?_⟩
  · have e0 := mul_le_mul_of_nonneg_left (sga_lag_stage hx c pm hpm (a 0 t) (r 0 t)).1
      (hw 0 t).1
    have e1 := mul_le_mul_of_nonneg_left (sga_lag_stage hx c pm hpm (a 1 t) (r 1 t)).1
      (hw 1 t).1
    linarith
  · rw [h0, h1]
    have e0 := mul_nonpos_of_nonneg_of_nonpos (hw 0 t).1 (sga_lag_stage hx c pm hpm (a 0 t) pm).2.1
    have e1 := mul_nonpos_of_nonneg_of_nonpos (hw 1 t).1 (sga_lag_stage hx c pm hpm (a 1 t) pm).2.1
    linarith

/-- When both firms charge `pᵐ` in both markets, firm `0` earns `(w₀ + w₁)Πᵐ/2`. -/
theorem mm_period_conform {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar)
    (c pm : SgPrice) (hpm : IsSaMonopolyPrice x c pm) (w : Fin 2 → ℕ → ℝ)
    (a r : Fin 2 → ℕ → SgPrice) (t : ℕ) (ha0 : a 0 t = pm) (ha1 : a 1 t = pm)
    (hr0 : r 0 t = pm) (hr1 : r 1 t = pm) :
    mmPeriod x c w a r t = (w 0 t + w 1 t) * (saIndustryProfit x c pm / 2) := by
  unfold mmPeriod
  rw [ha0, ha1, hr0, hr1, (sga_lag_stage hx c pm hpm pm pm).2.2.2]
  ring

/-! ### Application 5: market 2 meets every other period (p. 251) -/

/-- Application 5 (p. 251): market 1 (`k = 0`) meets every period, market 2 (`k = 1`) every even
period. -/
noncomputable def mmMeet5 (k : Fin 2) (t : ℕ) : ℝ :=
  if k = 0 then 1 else if t % 2 = 0 then 1 else 0

theorem mm_meet5_bound (k : Fin 2) (t : ℕ) : 0 ≤ mmMeet5 k t ∧ mmMeet5 k t ≤ 1 := by
  unfold mmMeet5
  split_ifs <;> norm_num

open Classical in
/-- Multimarket contact in Application 5: the rival charges `pᵐ` in both markets at `t` iff the
firm charged `pᵐ` in every earlier meeting of either market (prices are observed by the next
period), and `c` in both markets otherwise. -/
noncomputable def mmMulti5 (pm c : SgPrice) (a : Fin 2 → ℕ → SgPrice) (_k : Fin 2) (t : ℕ) :
    SgPrice :=
  if ∀ s < t, a 0 s = pm ∧ (s % 2 = 0 → a 1 s = pm) then pm else c

open Classical in
/-- Single-market contact in Application 5: in each market the rival's trigger depends only on
the firm's earlier prices in that market. -/
noncomputable def mmSingle5 (pm c : SgPrice) (a : Fin 2 → ℕ → SgPrice) (k : Fin 2) (t : ℕ) :
    SgPrice :=
  if k = 0 then mmLagRival pm c (a 0) t
  else if ∀ s < t, s % 2 = 0 → a 1 s = pm then pm else c

/-- The discounted number of meetings of market 2 from date `e` on:
`∑ᵢ δⁱ 1[e + i even] = 1/(1 − δ²)` for `e` even and `δ/(1 − δ²)` for `e` odd. -/
theorem mm_even_tail {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (e : ℕ) :
    ∑' i : ℕ, δ ^ i * mmMeet5 1 (e + i) = (if e % 2 = 0 then 1 else δ) / (1 - δ ^ 2) := by
  have hsg := summable_geometric_of_lt_one hδ0 hδ1
  set S : ℕ → ℝ := fun e => ∑' i : ℕ, δ ^ i * mmMeet5 1 (e + i) with hS
  have hsum : ∀ e, Summable fun i => δ ^ i * mmMeet5 1 (e + i) := fun e =>
    Summable.of_norm_bounded (hsg.mul_right 1) fun i => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hδ0 i),
        abs_of_nonneg (mm_meet5_bound 1 _).1]
      exact mul_le_mul_of_nonneg_left (mm_meet5_bound 1 _).2 (pow_nonneg hδ0 i)
  have hrec : ∀ e, S e = mmMeet5 1 e + δ * S (e + 1) := fun e => by
    simp only [hS]
    rw [(hsum e).tsum_eq_zero_add, ← tsum_mul_left]
    simp only [pow_zero, one_mul, add_zero]
    congr 1
    refine tsum_congr fun i => ?_
    rw [pow_succ, show e + (i + 1) = e + 1 + i by ring]
    ring
  have hper : ∀ e, S (e + 2) = S e := fun e => by
    simp only [hS]
    refine tsum_congr fun i => ?_
    have : (e + 2 + i) % 2 = (e + i) % 2 := by omega
    simp only [mmMeet5, this]
  have h2 := hrec e
  rw [hrec (e + 1), hper] at h2
  have hd2 : 0 < 1 - δ ^ 2 := by nlinarith
  change S e = _
  rw [eq_div_iff hd2.ne']
  rcases Nat.mod_two_eq_zero_or_one e with he | he
  · have h1 : (e + 1) % 2 = 1 := by omega
    simp only [mmMeet5, he, h1] at h2 ⊢
    norm_num at h2 ⊢
    linarith
  · have h1 : (e + 1) % 2 = 0 := by omega
    simp only [mmMeet5, he, h1] at h2 ⊢
    norm_num at h2 ⊢
    linarith

/-- Conforming in Application 5 (both markets at `pᵐ` whenever they meet) yields
`(Πᵐ/2)/(1 − δ) + (Πᵐ/2)/(1 − δ²)`. -/
theorem mm5_conform {x : ℝ → ℝ} {pbar δ : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpm : IsSaMonopolyPrice x c pm) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (r : Fin 2 → ℕ → SgPrice) (hr : ∀ k t, r k t = pm) :
    mmValue x c δ mmMeet5 (fun _ _ => pm) r =
      saIndustryProfit x c pm / 2 / (1 - δ) + saIndustryProfit x c pm / 2 / (1 - δ ^ 2) := by
  set P := saIndustryProfit x c pm
  have hsg := summable_geometric_of_lt_one hδ0 hδ1
  have h0 := mm_even_tail hδ0 hδ1 0
  simp only [zero_add, Nat.zero_mod, ↓reduceIte] at h0
  have hs2 : Summable fun i : ℕ => δ ^ i * mmMeet5 1 i :=
    Summable.of_norm_bounded (hsg.mul_right 1) fun i => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hδ0 i),
        abs_of_nonneg (mm_meet5_bound 1 _).1]
      exact mul_le_mul_of_nonneg_left (mm_meet5_bound 1 _).2 (pow_nonneg hδ0 i)
  unfold mmValue
  have e : ∀ t, δ ^ t * mmPeriod x c mmMeet5 (fun _ _ => pm) r t =
      δ ^ t * (P / 2) + δ ^ t * mmMeet5 1 t * (P / 2) := fun t => by
    rw [mm_period_conform hx c pm hpm mmMeet5 _ r t rfl rfl (hr 0 t) (hr 1 t)]
    simp only [mmMeet5, ↓reduceIte]
    ring
  rw [tsum_congr e, Summable.tsum_add (hsg.mul_right _) (hs2.mul_right _),
    mm_const_tail hδ0 hδ1, tsum_mul_right, h0]
  ring

/-- Multimarket contact in Application 5: no pair of price sequences beats conforming iff
`4δ² + δ − 2 ≥ 0` (the core of (6.8)-(6.9)). -/
theorem mm5_multi_iff {x : ℝ → ℝ} {pbar δ : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpbar : 0 ≤ pbar) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hpm : IsSaMonopolyPrice x c pm)
    (hpc : (c : ℝ) < pm) (hxp : 0 < x pm) :
    (∀ a : Fin 2 → ℕ → SgPrice, mmValue x c δ mmMeet5 a (mmMulti5 pm c a) ≤
      mmValue x c δ mmMeet5 (fun _ _ => pm) (mmMulti5 pm c fun _ _ => pm)) ↔
      0 ≤ 4 * δ ^ 2 + δ - 2 := by
  classical
  set P := saIndustryProfit x c pm with hPdef
  have hPpos : 0 < P := mul_pos (by linarith) hxp
  have h1δ : 0 < 1 - δ := by linarith
  have hd2 : 0 < 1 - δ ^ 2 := by nlinarith
  have hconfr : ∀ k t, mmMulti5 pm c (fun _ _ => pm) k t = pm := fun k t => by
    simp [mmMulti5]
  have hK : P / 2 / (1 - δ) + P / 2 / (1 - δ ^ 2) = P / 2 * (2 + δ) / (1 - δ ^ 2) := by
    field_simp
    ring
  constructor
  · intro H
    have hdev : ∀ b : SgPrice, (c : ℝ) < b → (b : ℝ) < pm →
        2 * saIndustryProfit x c b ≤ P / 2 * (2 + δ) / (1 - δ ^ 2) := by
      intro b hcb hbp
      have hne : b ≠ pm := fun h => by rw [h] at hbp; exact lt_irrefl _ hbp
      have hv : mmValue x c δ mmMeet5 (fun _ _ => b) (mmMulti5 pm c fun _ _ => b) =
          2 * saIndustryProfit x c b := by
        unfold mmValue
        rw [tsum_eq_single 0 fun t ht => ?_]
        · have hr : ∀ k, mmMulti5 pm c (fun _ _ => b) k 0 = pm := fun k => by simp [mmMulti5]
          simp only [mmPeriod, hr, (sg_stage_lead x c b pm hbp).1, mmMeet5]
          norm_num
          ring
        · have hr : ∀ k, mmMulti5 pm c (fun _ _ => b) k t = c := fun k => by
            simp only [mmMulti5]
            split_ifs with h
            · exact absurd (h 0 (Nat.pos_of_ne_zero ht)).1 hne
            · rfl
          simp only [mmPeriod, hr, (sg_stage_lead x c c b hcb).2.2.1]
          ring
      have := H fun _ _ => b
      rwa [hv, mm5_conform hx c pm hpm hδ0 hδ1 _ hconfr, hK] at this
    have hb : ∀ a : ℝ, 0 ≤ a → a < pm → (a - c) * x a ≤ P / 2 * (2 + δ) / (1 - δ ^ 2) / 2 := by
      intro a ha hap
      rcases le_or_gt a c with hac | hac
      · have : (a - c) * x a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (hx.nonneg a)
        have : 0 ≤ P / 2 * (2 + δ) / (1 - δ ^ 2) / 2 := by positivity
        linarith
      · have := hdev ⟨a, ha⟩ hac hap
        simp only [saIndustryProfit] at this
        linarith
    have h := rbx_le_of_below hx.cont c.2 hpc hb
    have h' : P * 4 * (1 - δ ^ 2) ≤ P * (2 + δ) := by
      have : P ≤ P / 2 * (2 + δ) / (1 - δ ^ 2) / 2 := h
      rw [div_div, le_div_iff₀ (by positivity)] at this
      nlinarith
    by_contra hneg
    push Not at hneg
    nlinarith
  · intro h4 a
    by_cases hall : ∀ s, a 0 s = pm ∧ (s % 2 = 0 → a 1 s = pm)
    · -- no deviation ever: same profits
      unfold mmValue
      refine le_of_eq (tsum_congr fun t => ?_)
      have hr : ∀ k, mmMulti5 pm c a k t = pm := fun k => by
        simp only [mmMulti5]
        split_ifs with h
        · rfl
        · exact absurd (fun s _ => hall s) h
      congr 1
      simp only [mmPeriod, hr, (hall t).1, hconfr]
      rcases Nat.mod_two_eq_zero_or_one t with ht | ht
      · rw [(hall t).2 ht]
      · simp [mmMeet5, ht]
    push Not at hall
    set T := Nat.find hall
    have hT := Nat.find_spec hall
    have hbef : ∀ s < T, a 0 s = pm ∧ (s % 2 = 0 → a 1 s = pm) := fun s hs => by
      have := Nat.find_min hall hs
      push Not at this
      exact this
    set M := (pbar + c) * x 0
    have hb := mm_period_bound hx c hpbar mm_meet5_bound
    unfold mmValue
    refine mm_split hδ0 hδ1 (M := 2 * M) (fun t => hb _ _ t) (fun t => hb _ _ t) T
      (fun t ht => ?_) ?_
    · have hr : ∀ k, mmMulti5 pm c a k t = pm := fun k => by
        simp only [mmMulti5]
        split_ifs with h
        · rfl
        · exact absurd (fun s hs => hbef s (by omega)) h
      simp only [mmPeriod, hr, (hbef t ht).1, hconfr]
      rcases Nat.mod_two_eq_zero_or_one t with ht2 | ht2
      · rw [(hbef t ht).2 ht2]
      · simp [mmMeet5, ht2]
    · refine (mm_tail hδ0 hδ1 (fun t => hb _ _ t) T 1 fun i hi => ?_).trans ?_
      · have hr : ∀ k, mmMulti5 pm c a k (T + i) = c := fun k => by
          simp only [mmMulti5]
          split_ifs with h
          · exact absurd (h T (by omega)) (by simpa using hT)
          · rfl
        exact (mm_period_le hx c pm hpm mm_meet5_bound a _ (T + i)).2 (hr 0) (hr 1)
      · rw [Finset.sum_range_one, pow_zero, one_mul, add_zero]
        refine ((mm_period_le hx c pm hpm mm_meet5_bound a _ T).1).trans ?_
        have hsg := summable_geometric_of_lt_one hδ0 hδ1
        have hs2 : Summable fun i : ℕ => δ ^ i * mmMeet5 1 (T + i) :=
          Summable.of_norm_bounded (hsg.mul_right 1) fun i => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hδ0 i),
              abs_of_nonneg (mm_meet5_bound 1 _).1]
            exact mul_le_mul_of_nonneg_left (mm_meet5_bound 1 _).2 (pow_nonneg hδ0 i)
        have e : ∀ i, δ ^ i * mmPeriod x c mmMeet5 (fun _ _ => pm)
            (mmMulti5 pm c fun _ _ => pm) (T + i) =
            δ ^ i * (P / 2) + δ ^ i * mmMeet5 1 (T + i) * (P / 2) := fun i => by
          rw [mm_period_conform hx c pm hpm mmMeet5 _ _ _ rfl rfl (hconfr 0 _) (hconfr 1 _)]
          simp only [mmMeet5, ↓reduceIte]
          ring
        rw [tsum_congr e, Summable.tsum_add (hsg.mul_right _) (hs2.mul_right _),
          mm_const_tail hδ0 hδ1, tsum_mul_right, mm_even_tail hδ0 hδ1 T]
        have hP0 := hPpos.le
        have hq : P / 2 / (1 - δ) = P / 2 * (1 + δ) / (1 - δ ^ 2) := by
          field_simp
          ring
        rw [hq]
        rw [← hPdef]
        rcases Nat.mod_two_eq_zero_or_one T with hT2 | hT2
        · simp only [mmMeet5, hT2, ↓reduceIte, one_ne_zero]
          rw [show P / 2 * (1 + δ) / (1 - δ ^ 2) + 1 / (1 - δ ^ 2) * (P / 2) =
            P / 2 * (2 + δ) / (1 - δ ^ 2) by field_simp; ring, le_div_iff₀ hd2]
          nlinarith
        · simp only [mmMeet5, hT2, ↓reduceIte, one_ne_zero]
          rw [show P / 2 * (1 + δ) / (1 - δ ^ 2) + δ / (1 - δ ^ 2) * (P / 2) =
            P / 2 * (1 + 2 * δ) / (1 - δ ^ 2) by field_simp; ring, le_div_iff₀ hd2]
          nlinarith

/-- Without multimarket contact, firm `0`'s value in Application 5 splits into market 1, a
one-period-lag market with discount `δ`, and market 2, which meets at dates `2n` and is a
one-meeting-lag market with discount `δ²` (the implicit discount factor of market 2). -/
theorem mm5_single_value {x : ℝ → ℝ} {pbar δ : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpbar : 0 ≤ pbar) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (a : Fin 2 → ℕ → SgPrice) :
    mmValue x c δ mmMeet5 a (mmSingle5 pm c a) =
      mmLagValue x c pm δ (a 0) + mmLagValue x c pm (δ ^ 2) fun n => a 1 (2 * n) := by
  have hsg := summable_geometric_of_lt_one hδ0 hδ1
  have hM := sg_bound hx c hpbar
  have hsum : ∀ H : ℕ → ℝ, (∀ t, |H t| ≤ (pbar + c) * x 0) →
      Summable fun t => δ ^ t * H t := fun H hH =>
    Summable.of_norm_bounded (hsg.mul_right ((pbar + c) * x 0)) fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hδ0 t)]
      exact mul_le_mul_of_nonneg_left (hH t) (pow_nonneg hδ0 t)
  have hB : ∀ t, |mmMeet5 1 t * bertrandStage x c 0 ![a 1 t, mmSingle5 pm c a 1 t]| ≤
      (pbar + c) * x 0 := fun t => by
    rw [abs_mul, abs_of_nonneg (mm_meet5_bound 1 t).1]
    have := hM 0 ![a 1 t, mmSingle5 pm c a 1 t]
    have h0 : 0 ≤ |bertrandStage x c 0 ![a 1 t, mmSingle5 pm c a 1 t]| := abs_nonneg _
    nlinarith [(mm_meet5_bound 1 t).2]
  have hsplit : ∀ t, δ ^ t * mmPeriod x c mmMeet5 a (mmSingle5 pm c a) t =
      δ ^ t * bertrandStage x c 0 ![a 0 t, mmLagRival pm c (a 0) t] +
        δ ^ t * (mmMeet5 1 t * bertrandStage x c 0 ![a 1 t, mmSingle5 pm c a 1 t]) :=
    fun t => by
      simp only [mmPeriod, mmSingle5, mmMeet5, ↓reduceIte]
      ring
  have hsB := hsum _ hB
  unfold mmValue
  rw [tsum_congr hsplit, Summable.tsum_add (hsum _ fun t => hM 0 _) hsB]
  congr 1
  have he : Summable fun k : ℕ => δ ^ (2 * k) *
      (mmMeet5 1 (2 * k) * bertrandStage x c 0 ![a 1 (2 * k), mmSingle5 pm c a 1 (2 * k)]) :=
    hsB.comp_injective (i := fun k : ℕ => 2 * k) fun m n (h : 2 * m = 2 * n) => by omega
  have ho : Summable fun k : ℕ => δ ^ (2 * k + 1) * (mmMeet5 1 (2 * k + 1) *
      bertrandStage x c 0 ![a 1 (2 * k + 1), mmSingle5 pm c a 1 (2 * k + 1)]) :=
    hsB.comp_injective (i := fun k : ℕ => 2 * k + 1)
      fun m n (h : 2 * m + 1 = 2 * n + 1) => by omega
  rw [← tsum_even_add_odd (f := fun t => δ ^ t *
    (mmMeet5 1 t * bertrandStage x c 0 ![a 1 t, mmSingle5 pm c a 1 t])) he ho]
  have hodd : ∀ k : ℕ, mmMeet5 1 (2 * k + 1) = 0 := fun k => by
    have : (2 * k + 1) % 2 = 1 := by omega
    simp [mmMeet5, this]
  simp only [hodd, zero_mul, mul_zero, tsum_zero, add_zero]
  unfold mmLagValue
  refine tsum_congr fun k => ?_
  have hev : (2 * k) % 2 = 0 := by omega
  have hiff : (∀ s < 2 * k, s % 2 = 0 → a 1 s = pm) ↔ ∀ m < k, a 1 (2 * m) = pm :=
    ⟨fun h m hm => h (2 * m) (by omega) (by omega), fun h s hs he => by
      have := h (s / 2) (by omega)
      rwa [show 2 * (s / 2) = s by omega] at this⟩
  have hr : mmSingle5 pm c a 1 (2 * k) = mmLagRival pm c (fun n => a 1 (2 * n)) k := by
    simp only [mmSingle5, mmLagRival, one_ne_zero, ↓reduceIte, hiff]
  have hm : mmMeet5 1 (2 * k) = 1 := by simp [mmMeet5, hev]
  rw [hr, hm, one_mul, pow_mul]

/-- Without multimarket contact in Application 5, conforming is optimal in both markets iff
`δ ≥ 1/2` (market 1) and `δ² ≥ 1/2` (market 2). -/
theorem mm5_single_iff {x : ℝ → ℝ} {pbar δ : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpbar : 0 ≤ pbar) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hpm : IsSaMonopolyPrice x c pm)
    (hpc : (c : ℝ) < pm) (hxp : 0 < x pm) :
    (∀ a : Fin 2 → ℕ → SgPrice, mmValue x c δ mmMeet5 a (mmSingle5 pm c a) ≤
      mmValue x c δ mmMeet5 (fun _ _ => pm) (mmSingle5 pm c fun _ _ => pm)) ↔
      1 / 2 ≤ δ ∧ 1 / 2 ≤ δ ^ 2 := by
  have hd0 : 0 ≤ δ ^ 2 := by positivity
  have hd1 : δ ^ 2 < 1 := by nlinarith
  have h1 := mm_lag_iff hx c pm hpbar hδ0 hδ1 hpm hpc hxp
  have h2 := mm_lag_iff hx c pm hpbar hd0 hd1 hpm hpc hxp
  simp only [mm5_single_value hx c pm hpbar hδ0 hδ1]
  rw [← h1, ← h2]
  constructor
  · intro H
    refine ⟨fun b => ?_, fun b => ?_⟩
    · have := H ![b, fun _ => pm]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      linarith
    · have := H ![fun _ => pm, fun t => b (t / 2)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      have e : (fun n => b (2 * n / 2)) = b := funext fun n => by
        rw [Nat.mul_div_cancel_left n two_pos]
      rw [e] at this
      linarith
  · rintro ⟨H1, H2⟩ a
    exact add_le_add (H1 _) (H2 _)

/-- The two series of (6.8): `δ + δ² + ⋯ = δ/(1 − δ)` and `δ² + δ⁴ + ⋯ = δ²/(1 − δ²)`. -/
theorem mm_series {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ∑' t : ℕ, δ ^ (t + 1) = δ / (1 - δ) ∧ ∑' t : ℕ, δ ^ (2 * (t + 1)) = δ ^ 2 / (1 - δ ^ 2) := by
  have hd0 : 0 ≤ δ ^ 2 := by positivity
  have hd1 : δ ^ 2 < 1 := by nlinarith
  constructor
  · rw [tsum_congr fun t => pow_succ δ t, tsum_mul_right, tsum_geometric_of_lt_one hδ0 hδ1,
      div_eq_inv_mul]
  · have e : ∀ t : ℕ, δ ^ (2 * (t + 1)) = (δ ^ 2) ^ t * δ ^ 2 := fun t => by ring
    rw [tsum_congr e, tsum_mul_right, tsum_geometric_of_lt_one hd0 hd1, div_eq_inv_mul]

/-- **Claim** (Tirole, §6.3.2.5, p. 251). In a single market the incentive constraint for a
constant price `pᵐ` is `Πᵐ/2 ≤ δ(Πᵐ/2)(1 + δ + ⋯)`, i.e. `1 ≤ δ/(1 − δ)`, i.e. `δ ≥ 1/2`; so
`δ = 1/2` suffices for full collusion (the trigger strategies are then a perfect equilibrium,
`claim_6_3_c`). -/
theorem claim_6_3_n {x : ℝ → ℝ} {pbar δ : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpbar : 0 ≤ pbar) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hpm : IsSaMonopolyPrice x c pm)
    (hpc : (c : ℝ) < pm) (hxp : 0 < x pm) :
    (saIndustryProfit x c pm / 2 ≤ δ * (saIndustryProfit x c pm / 2) * ∑' t : ℕ, δ ^ t ↔
      1 ≤ δ / (1 - δ)) ∧ (1 ≤ δ / (1 - δ) ↔ 1 / 2 ≤ δ) ∧
      IsSgPerfect x c (1 / 2) (sgTrigger (Fin 2) pm c) := by
  have hP : 0 < saIndustryProfit x c pm := mul_pos (by linarith) hxp
  have h1δ : 0 < 1 - δ := by linarith
  rw [tsum_geometric_of_lt_one hδ0 hδ1]
  refine ⟨?_, ?_, (claim_6_3_c hx c pm hpbar (by norm_num) (by norm_num) hpm hpc hxp).1.2 le_rfl⟩
  · rw [show δ * (saIndustryProfit x c pm / 2) * (1 - δ)⁻¹ =
      saIndustryProfit x c pm / 2 * (δ / (1 - δ)) by field_simp]
    constructor
    · intro h
      by_contra hc
      push Not at hc
      have := mul_lt_mul_of_pos_left hc (half_pos hP)
      linarith
    · intro h
      have := mul_le_mul_of_nonneg_left h (half_pos hP).le
      linarith
  · rw [le_div_iff₀ h1δ]
    constructor <;> intro h <;> linarith

/-- **Equation (6.8)** (Tirole, §6.3.2.5, p. 251). Two identical independent markets; market 1
meets every period and market 2 every even period, each with Tirole's duopoly at the monopoly
price `pᵐ > c`, `D(pᵐ) > 0`. Under multimarket contact (the rival charges `pᵐ` in both markets
as long as the firm always did, `c` in both forever after a detected deviation) full collusion
on both markets is sustained (no pair of price sequences beats conforming) iff
`2 × Πᵐ/2 ≤ (Πᵐ/2)(δ + δ² + δ³ + ⋯) + (Πᵐ/2)(δ² + δ⁴ + δ⁶ + ⋯)`. -/
theorem eq_6_8 {x : ℝ → ℝ} {pbar δ : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpbar : 0 ≤ pbar) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hpm : IsSaMonopolyPrice x c pm)
    (hpc : (c : ℝ) < pm) (hxp : 0 < x pm) :
    (∀ a : Fin 2 → ℕ → SgPrice, mmValue x c δ mmMeet5 a (mmMulti5 pm c a) ≤
      mmValue x c δ mmMeet5 (fun _ _ => pm) (mmMulti5 pm c fun _ _ => pm)) ↔
      2 * (saIndustryProfit x c pm / 2) ≤
        saIndustryProfit x c pm / 2 * ∑' t : ℕ, δ ^ (t + 1) +
          saIndustryProfit x c pm / 2 * ∑' t : ℕ, δ ^ (2 * (t + 1)) := by
  rw [mm5_multi_iff hx c pm hpbar hδ0 hδ1 hpm hpc hxp, (mm_series hδ0 hδ1).1,
    (mm_series hδ0 hδ1).2]
  set P := saIndustryProfit x c pm
  have hP : 0 < P := mul_pos (by linarith) hxp
  have hd2 : 0 < 1 - δ ^ 2 := by nlinarith
  have hne1 : 1 - δ ≠ 0 := by linarith
  have hne2 : 1 - δ ^ 2 ≠ 0 := hd2.ne'
  have hsq : 1 - δ ^ 2 = (1 - δ) * (1 + δ) := by ring
  have hne3 : 1 + δ ≠ 0 := by linarith
  rw [show P / 2 * (δ / (1 - δ)) + P / 2 * (δ ^ 2 / (1 - δ ^ 2)) =
    P / 2 * (2 * δ ^ 2 + δ) / (1 - δ ^ 2) by rw [hsq]; field_simp; ring, le_div_iff₀ hd2]
  constructor
  · intro h
    nlinarith
  · intro h
    by_contra hc
    push Not at hc
    nlinarith

/-- `0 ≤ 4δ² + δ − 2` iff `δ ≥ (−1 + √33)/8` (for `δ ≥ 0`), and `0.593 < (−1 + √33)/8 < 0.5931`. -/
theorem mm_root_six_nine {δ : ℝ} (hδ0 : 0 ≤ δ) :
    (0 ≤ 4 * δ ^ 2 + δ - 2 ↔ (-1 + Real.sqrt 33) / 8 ≤ δ) ∧
      0.593 < (-1 + Real.sqrt 33) / 8 ∧ (-1 + Real.sqrt 33) / 8 < 0.5931 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 33 by norm_num)
  have hs0 := Real.sqrt_nonneg 33
  have hlo : (5.744 : ℝ) < Real.sqrt 33 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hhi : Real.sqrt 33 < 5.7448 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, by linarith, by linarith⟩
  · by_contra hc
    push Not at hc
    have h1 : 0 < (-1 + Real.sqrt 33) / 8 - δ := by linarith
    have h2 : 0 < δ + (1 + Real.sqrt 33) / 8 := by linarith
    nlinarith [mul_pos h1 h2]
  · have h1 : 0 ≤ δ - (-1 + Real.sqrt 33) / 8 := by linarith
    have h2 : 0 ≤ δ + (1 + Real.sqrt 33) / 8 := by linarith
    nlinarith [mul_nonneg h1 h2]

/-- **Equation (6.9)** (Tirole, §6.3.2.5, p. 251). (6.8) is equivalent to `0 ≤ 4δ² + δ − 2`, i.e.
`δ ≥ (−1 + √33)/8 ≈ 0.5931` ("or `δ ≥ 0.593`": the root lies in `(0.593, 0.5931)`). -/
theorem eq_6_9 {P δ : ℝ} (hP : 0 < P) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (2 * (P / 2) ≤ P / 2 * ∑' t : ℕ, δ ^ (t + 1) + P / 2 * ∑' t : ℕ, δ ^ (2 * (t + 1)) ↔
      0 ≤ 4 * δ ^ 2 + δ - 2) ∧
    (0 ≤ 4 * δ ^ 2 + δ - 2 ↔ (-1 + Real.sqrt 33) / 8 ≤ δ) ∧
      0.593 < (-1 + Real.sqrt 33) / 8 ∧ (-1 + Real.sqrt 33) / 8 < 0.5931 := by
  refine ⟨?_, mm_root_six_nine hδ0⟩
  rw [(mm_series hδ0 hδ1).1, (mm_series hδ0 hδ1).2]
  have hd2 : 0 < 1 - δ ^ 2 := by nlinarith
  have hne1 : 1 - δ ≠ 0 := by linarith
  have hne2 : 1 - δ ^ 2 ≠ 0 := hd2.ne'
  have hsq : 1 - δ ^ 2 = (1 - δ) * (1 + δ) := by ring
  have hne3 : 1 + δ ≠ 0 := by linarith
  rw [show P / 2 * (δ / (1 - δ)) + P / 2 * (δ ^ 2 / (1 - δ ^ 2)) =
    P / 2 * (2 * δ ^ 2 + δ) / (1 - δ ^ 2) by rw [hsq]; field_simp; ring, le_div_iff₀ hd2]
  constructor
  · intro h
    nlinarith
  · intro h
    by_contra hc
    push Not at hc
    nlinarith

/-- **Claim** (Tirole, §6.3.2.5, p. 251). If `δ² < 1/2 < δ`, then without multimarket contact
collusion at `pᵐ` is sustainable in market 1 but not in market 2 (the trigger in market 2 fails
at every price `p > c` with `D(p) > 0`); with multimarket contact full collusion on both
markets is sustainable iff `4δ² + δ − 2 ≥ 0`. -/
theorem claim_6_3_n_multimarket {x : ℝ → ℝ} {pbar δ : ℝ} (hx : IsBertrandDemand x pbar)
    (c pm : SgPrice) (hpbar : 0 ≤ pbar) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hpm : IsSaMonopolyPrice x c pm) (hpc : (c : ℝ) < pm) (hxp : 0 < x pm)
    (hlo : δ ^ 2 < 1 / 2) (hhi : 1 / 2 < δ) :
    (∀ b : ℕ → SgPrice, mmLagValue x c pm δ b ≤ mmLagValue x c pm δ fun _ => pm) ∧
    (∀ p : SgPrice, (c : ℝ) < p → 0 < x p →
      ¬ ∀ b : ℕ → SgPrice, mmLagValue x c p (δ ^ 2) b ≤ mmLagValue x c p (δ ^ 2) fun _ => p) ∧
    ((∀ a : Fin 2 → ℕ → SgPrice, mmValue x c δ mmMeet5 a (mmMulti5 pm c a) ≤
      mmValue x c δ mmMeet5 (fun _ _ => pm) (mmMulti5 pm c fun _ _ => pm)) ↔
      0 ≤ 4 * δ ^ 2 + δ - 2) := by
  refine ⟨mm_lag_sufficient hx c pm hpbar hδ0 hδ1 hpm hhi.le, fun p hcp hxp' H => ?_,
    mm5_multi_iff hx c pm hpbar hδ0 hδ1 hpm hpc hxp⟩
  have := mm_lag_necessary hx c p (by positivity) (by nlinarith) hcp hxp' H
  linarith

/-- **Claim** (Tirole, §6.3.2.5, p. 251). For `δ = 0.6`: full collusion on both markets is
sustainable under multimarket contact, whereas no collusion (no trigger at any price `p > c`
with `D(p) > 0`) is sustainable in market 2 under single-market contact. -/
theorem claim_6_3_o {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpbar : 0 ≤ pbar) (hpm : IsSaMonopolyPrice x c pm) (hpc : (c : ℝ) < pm) (hxp : 0 < x pm) :
    (∀ a : Fin 2 → ℕ → SgPrice, mmValue x c 0.6 mmMeet5 a (mmMulti5 pm c a) ≤
      mmValue x c 0.6 mmMeet5 (fun _ _ => pm) (mmMulti5 pm c fun _ _ => pm)) ∧
    ∀ p : SgPrice, (c : ℝ) < p → 0 < x p →
      ¬ ∀ b : ℕ → SgPrice, mmLagValue x c p (0.6 ^ 2) b ≤ mmLagValue x c p (0.6 ^ 2) fun _ => p :=
  ⟨(mm5_multi_iff hx c pm hpbar (by norm_num) (by norm_num) hpm hpc hxp).2 (by norm_num),
    (claim_6_3_n_multimarket hx c pm hpbar (by norm_num) (by norm_num) hpm hpc hxp
      (by norm_num) (by norm_num)).2.1⟩

/-- **Claim** (Tirole, §6.3.2.5, p. 251). The two single-market incentive constraints are pooled
into (6.8): if both hold (`δ ≥ 1/2`, `δ² ≥ 1/2`), (6.8) holds, but not conversely (`δ = 0.6`);
so in the model the set of discount factors sustaining full collusion cannot be smaller under
multimarket contact than under single-market contact, and is strictly larger. -/
theorem claim_6_3_p {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpbar : 0 ≤ pbar) (hpm : IsSaMonopolyPrice x c pm) (hpc : (c : ℝ) < pm) (hxp : 0 < x pm) :
    (∀ δ : ℝ, 0 ≤ δ → δ < 1 →
      (∀ a : Fin 2 → ℕ → SgPrice, mmValue x c δ mmMeet5 a (mmSingle5 pm c a) ≤
        mmValue x c δ mmMeet5 (fun _ _ => pm) (mmSingle5 pm c fun _ _ => pm)) →
      ∀ a : Fin 2 → ℕ → SgPrice, mmValue x c δ mmMeet5 a (mmMulti5 pm c a) ≤
        mmValue x c δ mmMeet5 (fun _ _ => pm) (mmMulti5 pm c fun _ _ => pm)) ∧
    (∀ δ : ℝ, 1 / 2 ≤ δ → 1 / 2 ≤ δ ^ 2 → 0 ≤ 4 * δ ^ 2 + δ - 2) ∧
    ((∀ a : Fin 2 → ℕ → SgPrice, mmValue x c 0.6 mmMeet5 a (mmMulti5 pm c a) ≤
        mmValue x c 0.6 mmMeet5 (fun _ _ => pm) (mmMulti5 pm c fun _ _ => pm)) ∧
      ¬ ∀ a : Fin 2 → ℕ → SgPrice, mmValue x c 0.6 mmMeet5 a (mmSingle5 pm c a) ≤
        mmValue x c 0.6 mmMeet5 (fun _ _ => pm) (mmSingle5 pm c fun _ _ => pm)) := by
  refine ⟨fun δ hδ0 hδ1 H => ?_, fun δ h1 h2 => by nlinarith, (claim_6_3_o hx c pm hpbar hpm hpc
    hxp).1, fun H => ?_⟩
  · obtain ⟨h1, h2⟩ := (mm5_single_iff hx c pm hpbar hδ0 hδ1 hpm hpc hxp).1 H
    exact (mm5_multi_iff hx c pm hpbar hδ0 hδ1 hpm hpc hxp).2 (by nlinarith)
  · have := ((mm5_single_iff hx c pm hpbar (by norm_num) (by norm_num) hpm hpc hxp).1 H).2
    norm_num at this

/-! ### Exercise 6.6: two markets with different observation lags (pp. 251, 273) -/

/-- Exercise 6.6 (p. 251): both markets meet every period. -/
def mmMeet6 (_k : Fin 2) (_t : ℕ) : ℝ := 1

theorem mm_meet6_bound (k : Fin 2) (t : ℕ) : 0 ≤ mmMeet6 k t ∧ mmMeet6 k t ≤ 1 := by
  simp [mmMeet6]

open Classical in
/-- Multimarket contact in Exercise 6.6: a price in market 1 (`k = 0`) is observed one period
later, a price in market 2 (`k = 1`) two periods later; the rival charges `pᵐ` in both markets at
`t` iff every price of the firm observed by `t` was `pᵐ`, and `c` in both otherwise. -/
noncomputable def mmMulti6 (pm c : SgPrice) (a : Fin 2 → ℕ → SgPrice) (_k : Fin 2) (t : ℕ) :
    SgPrice :=
  if (∀ s, s + 1 ≤ t → a 0 s = pm) ∧ (∀ s, s + 2 ≤ t → a 1 s = pm) then pm else c

/-- Single-market contact in Exercise 6.6: the trigger in market 1 has a one-period lag
(`mmLagRival`) and in market 2 a two-period lag (`sgaLagRival` of Application 2). -/
noncomputable def mmSingle6 (pm c : SgPrice) (a : Fin 2 → ℕ → SgPrice) (k : Fin 2) (t : ℕ) :
    SgPrice :=
  if k = 0 then mmLagRival pm c (a 0) t else sgaLagRival pm c (a 1) t

/-- Conforming in Exercise 6.6 yields `Πᵐ/(1 − δ)`. -/
theorem mm6_conform {x : ℝ → ℝ} {pbar δ : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpm : IsSaMonopolyPrice x c pm) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (r : Fin 2 → ℕ → SgPrice) (hr : ∀ k t, r k t = pm) :
    mmValue x c δ mmMeet6 (fun _ _ => pm) r = saIndustryProfit x c pm / (1 - δ) := by
  unfold mmValue
  rw [← mm_const_tail hδ0 hδ1]
  refine tsum_congr fun t => ?_
  rw [mm_period_conform hx c pm hpm mmMeet6 _ r t rfl rfl (hr 0 t) (hr 1 t)]
  simp only [mmMeet6]
  ring

/-- `0 ≤ 4δ² − δ − 1` iff `δ ≥ (1 + √17)/8` (for `δ ≥ 0`); `0.64 < (1 + √17)/8 < 0.641`; and
`(1 + √17)/8 < 1/√2`. -/
theorem mm_root_six_six {δ : ℝ} (hδ0 : 0 ≤ δ) :
    (0 ≤ 4 * δ ^ 2 - δ - 1 ↔ (1 + Real.sqrt 17) / 8 ≤ δ) ∧
      0.64 < (1 + Real.sqrt 17) / 8 ∧ (1 + Real.sqrt 17) / 8 < 0.641 ∧
      (1 + Real.sqrt 17) / 8 < 1 / Real.sqrt 2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num)
  have hs0 := Real.sqrt_nonneg 17
  have hlo : (4.12 : ℝ) < Real.sqrt 17 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hhi : Real.sqrt 17 < 4.128 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h2 : Real.sqrt 2 < 10 / 7 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h2p : 0 < Real.sqrt 2 := by positivity
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, by linarith, by linarith, ?_⟩
  · by_contra hc
    push Not at hc
    have h1 : 0 < (1 + Real.sqrt 17) / 8 - δ := by linarith
    have h2 : 0 < δ + (Real.sqrt 17 - 1) / 8 := by linarith
    nlinarith [mul_pos h1 h2]
  · have h1 : 0 ≤ δ - (1 + Real.sqrt 17) / 8 := by linarith
    have h2 : 0 ≤ δ + (Real.sqrt 17 - 1) / 8 := by linarith
    nlinarith [mul_nonneg h1 h2]
  · rw [lt_div_iff₀ h2p]
    nlinarith

/-- Multimarket contact in Exercise 6.6: no pair of price sequences beats conforming iff
`4δ² − δ − 1 ≥ 0`. The optimal deviation starts in market 2 and deviates in both markets the
following period; a deviation in market 1 is punished from the next period on. -/
theorem mm6_multi_iff {x : ℝ → ℝ} {pbar δ : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpbar : 0 ≤ pbar) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hpm : IsSaMonopolyPrice x c pm)
    (hpc : (c : ℝ) < pm) (hxp : 0 < x pm) :
    (∀ a : Fin 2 → ℕ → SgPrice, mmValue x c δ mmMeet6 a (mmMulti6 pm c a) ≤
      mmValue x c δ mmMeet6 (fun _ _ => pm) (mmMulti6 pm c fun _ _ => pm)) ↔
      0 ≤ 4 * δ ^ 2 - δ - 1 := by
  classical
  set P := saIndustryProfit x c pm with hPdef
  have hPpos : 0 < P := mul_pos (by linarith) hxp
  have h1δ : 0 < 1 - δ := by linarith
  have hconfr : ∀ k t, mmMulti6 pm c (fun _ _ => pm) k t = pm := fun k t => by
    simp [mmMulti6]
  have hconf := mm6_conform hx c pm hpm hδ0 hδ1 _ hconfr
  constructor
  · intro H
    have hdev : ∀ b : SgPrice, (c : ℝ) < b → (b : ℝ) < pm →
        P / 2 + saIndustryProfit x c b + δ * (2 * saIndustryProfit x c b) ≤ P / (1 - δ) := by
      intro b hcb hbp
      have hne : b ≠ pm := fun h => by rw [h] at hbp; exact lt_irrefl _ hbp
      set a : Fin 2 → ℕ → SgPrice := ![fun t => if t = 0 then pm else b, fun _ => b] with ha
      have ha0 : ∀ t, a 0 t = if t = 0 then pm else b := fun t => rfl
      have ha1 : ∀ t, a 1 t = b := fun t => rfl
      have hv : mmValue x c δ mmMeet6 a (mmMulti6 pm c a) =
          P / 2 + saIndustryProfit x c b + δ * (2 * saIndustryProfit x c b) := by
        unfold mmValue
        rw [tsum_eq_sum (s := Finset.range 2) fun t ht => ?_]
        · have hr0 : ∀ k, mmMulti6 pm c a k 0 = pm := fun k => by
            simp only [mmMulti6]
            split_ifs with h
            · rfl
            · exact absurd ⟨fun s hs => by omega, fun s hs => by omega⟩ h
          have hr1 : ∀ k, mmMulti6 pm c a k 1 = pm := fun k => by
            simp only [mmMulti6]
            split_ifs with h
            · rfl
            · refine absurd ⟨fun s hs => ?_, fun s hs => by omega⟩ h
              simp [ha0, show s = 0 by omega]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, mmPeriod, mmMeet6, hr0, hr1,
            ha0, ha1, ↓reduceIte, one_ne_zero, (sga_lag_stage hx c pm hpm pm pm).2.2.2,
            (sg_stage_lead x c b pm hbp).1]
          ring
        · have ht2 : 2 ≤ t := by simp only [Finset.mem_range, not_lt] at ht; omega
          have hr : ∀ k, mmMulti6 pm c a k t = c := fun k => by
            simp only [mmMulti6]
            split_ifs with h
            · exact absurd (h.2 0 (by omega)) (by rw [ha1]; exact hne)
            · rfl
          have ht0 : t ≠ 0 := by omega
          simp only [mmPeriod, mmMeet6, hr, ha0, ha1, ht0, ↓reduceIte,
            (sg_stage_lead x c c b hcb).2.2.1]
          ring
      have := H a
      rwa [hv, hconf] at this
    have hB : 0 ≤ (P / (1 - δ) - P / 2) / (1 + 2 * δ) := by
      have : P / 2 ≤ P / (1 - δ) := by
        rw [le_div_iff₀ h1δ]; nlinarith
      exact div_nonneg (by linarith) (by linarith)
    have hb : ∀ a : ℝ, 0 ≤ a → a < pm →
        (a - c) * x a ≤ (P / (1 - δ) - P / 2) / (1 + 2 * δ) := by
      intro a ha hap
      rcases le_or_gt a c with hac | hac
      · have : (a - c) * x a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (hx.nonneg a)
        linarith
      · have := hdev ⟨a, ha⟩ hac hap
        rw [le_div_iff₀ (by linarith)]
        simp only [saIndustryProfit] at this
        linarith
    have h := rbx_le_of_below hx.cont c.2 hpc hb
    have h' : P * (1 + 2 * δ) * (1 - δ) ≤ P - P / 2 * (1 - δ) := by
      have : P ≤ (P / (1 - δ) - P / 2) / (1 + 2 * δ) := h
      rw [le_div_iff₀ (by linarith)] at this
      have e : (P / (1 - δ) - P / 2) * (1 - δ) = P - P / 2 * (1 - δ) := by
        field_simp
      nlinarith
    by_contra hneg
    push Not at hneg
    nlinarith
  · intro h4 a
    have hδh : 1 / 2 ≤ δ := by nlinarith
    rw [hconf, ← mm_const_tail hδ0 hδ1]
    by_cases hall : ∀ s, a 0 s = pm ∧ a 1 s = pm
    · unfold mmValue
      refine le_of_eq (tsum_congr fun t => ?_)
      have hr : ∀ k, mmMulti6 pm c a k t = pm := fun k => by
        simp only [mmMulti6]
        split_ifs with h
        · rfl
        · exact absurd ⟨fun s _ => (hall s).1, fun s _ => (hall s).2⟩ h
      rw [mm_period_conform hx c pm hpm mmMeet6 a _ t (hall t).1 (hall t).2 (hr 0) (hr 1)]
      simp only [mmMeet6]
      ring
    push Not at hall
    set T := Nat.find hall
    have hT := Nat.find_spec hall
    have hbef : ∀ s < T, a 0 s = pm ∧ a 1 s = pm := fun s hs => by
      have := Nat.find_min hall hs
      push Not at this
      exact this
    have hb := mm_period_bound hx c hpbar mm_meet6_bound
    set M := (pbar + c) * x 0
    have hPM : |P| ≤ 2 * M := by
      have := hb (fun _ _ => pm) (mmMulti6 pm c fun _ _ => pm) 0
      rwa [mm_period_conform hx c pm hpm mmMeet6 _ _ 0 rfl rfl (hconfr 0 0) (hconfr 1 0),
        show mmMeet6 0 0 + mmMeet6 1 0 = 2 by norm_num [mmMeet6],
        show 2 * (P / 2) = P by ring] at this
    have hrT : ∀ t ≤ T, ∀ k, mmMulti6 pm c a k t = pm := fun t ht k => by
      simp only [mmMulti6]
      split_ifs with h
      · rfl
      · exact absurd ⟨fun s hs => (hbef s (by omega)).1, fun s hs => (hbef s (by omega)).2⟩ h
    refine mm_split hδ0 hδ1 (M := 2 * M) (fun t => hb _ _ t) (fun _ => hPM) T
      (fun t ht => ?_) ?_
    · rw [mm_period_conform hx c pm hpm mmMeet6 a _ t (hbef t ht).1 (hbef t ht).2
        (hrT t ht.le 0) (hrT t ht.le 1)]
      simp only [mmMeet6]
      ring
    · have hle := fun t => (mm_period_le hx c pm hpm mm_meet6_bound a (mmMulti6 pm c a) t).1
      simp only [mmMeet6, ← hPdef] at hle
      rw [mm_const_tail hδ0 hδ1]
      by_cases h0 : a 0 T = pm
      · have h1 : a 1 T ≠ pm := hT h0
        refine (mm_tail hδ0 hδ1 (fun t => hb _ _ t) T 2 fun i hi => ?_).trans ?_
        · have hr : ∀ k, mmMulti6 pm c a k (T + i) = c := fun k => by
            simp only [mmMulti6]
            split_ifs with h
            · exact absurd (h.2 T (by omega)) h1
            · rfl
          exact (mm_period_le hx c pm hpm mm_meet6_bound a _ (T + i)).2 (hr 0) (hr 1)
        · have hFT : mmPeriod x c mmMeet6 a (mmMulti6 pm c a) T ≤ P / 2 + P := by
            simp only [mmPeriod, mmMeet6, one_mul, h0, hrT T le_rfl,
              (sga_lag_stage hx c pm hpm pm pm).2.2.2]
            linarith [(sga_lag_stage hx c pm hpm (a 1 T) pm).1]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, one_mul,
            zero_add, add_zero]
          have h2 := hle (T + 1)
          rw [le_div_iff₀ h1δ]
          nlinarith [mul_le_mul_of_nonneg_left h2 hδ0]
      · refine (mm_tail hδ0 hδ1 (fun t => hb _ _ t) T 1 fun i hi => ?_).trans ?_
        · have hr : ∀ k, mmMulti6 pm c a k (T + i) = c := fun k => by
            simp only [mmMulti6]
            split_ifs with h
            · exact absurd (h.1 T (by omega)) h0
            · rfl
          exact (mm_period_le hx c pm hpm mm_meet6_bound a _ (T + i)).2 (hr 0) (hr 1)
        · simp only [Finset.sum_range_one, pow_zero, one_mul, add_zero]
          have h2 := hle T
          rw [le_div_iff₀ h1δ]
          nlinarith

/-- Without multimarket contact the value in Exercise 6.6 splits into market 1 (one-period lag)
and market 2 (two-period lag, Application 2's `sgaLagValue`). -/
theorem mm6_single_value {x : ℝ → ℝ} {pbar δ : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpbar : 0 ≤ pbar) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (a : Fin 2 → ℕ → SgPrice) :
    mmValue x c δ mmMeet6 a (mmSingle6 pm c a) =
      mmLagValue x c pm δ (a 0) + sgaLagValue x c pm δ (a 1) := by
  have hsg := summable_geometric_of_lt_one hδ0 hδ1
  have hM := sg_bound hx c hpbar
  have hsum : ∀ H : ℕ → ℝ, (∀ t, |H t| ≤ (pbar + c) * x 0) →
      Summable fun t => δ ^ t * H t := fun H hH =>
    Summable.of_norm_bounded (hsg.mul_right ((pbar + c) * x 0)) fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hδ0 t)]
      exact mul_le_mul_of_nonneg_left (hH t) (pow_nonneg hδ0 t)
  unfold mmValue mmLagValue sgaLagValue
  rw [← Summable.tsum_add (hsum _ fun t => hM 0 _) (hsum _ fun t => hM 0 _)]
  refine tsum_congr fun t => ?_
  simp only [mmPeriod, mmMeet6, mmSingle6, one_mul, one_ne_zero, ↓reduceIte]
  ring

/-- **Exercise 6.6 (i)** (Tirole, p. 251; answer p. 273). Two firms in two identical independent
markets meeting every period; a price in market 1 is observed one period later, in market 2 two
periods later. Without multimarket contact, collusion at `pᵐ` in market 2 is sustainable (no
price sequence beats conforming to the rival's lagged trigger) iff `δ ≥ 1/√2 ≈ 0.71` (the
implicit discount factor of market 2 is `δ²`: a firm can deviate for two consecutive periods
undetected); and collusion in both markets iff `δ ≥ 1/√2`. -/
theorem exercise_6_6_i {x : ℝ → ℝ} {pbar δ : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpbar : 0 ≤ pbar) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hpm : IsSaMonopolyPrice x c pm)
    (hpc : (c : ℝ) < pm) (hxp : 0 < x pm) :
    ((∀ b : ℕ → SgPrice, sgaLagValue x c pm δ b ≤ sgaLagValue x c pm δ fun _ => pm) ↔
      1 / Real.sqrt 2 ≤ δ) ∧
    ((∀ a : Fin 2 → ℕ → SgPrice, mmValue x c δ mmMeet6 a (mmSingle6 pm c a) ≤
      mmValue x c δ mmMeet6 (fun _ _ => pm) (mmSingle6 pm c fun _ _ => pm)) ↔
      1 / Real.sqrt 2 ≤ δ) ∧
    0.7 < 1 / Real.sqrt 2 ∧ 1 / Real.sqrt 2 < 0.71 := by
  have hj := (claim_6_3_j hx c pm hpbar hδ0 hδ1 hpm hpc hxp).1
  have hhalf := (claim_6_3_j hx c pm hpbar hδ0 hδ1 hpm hpc hxp).2.2
  have h1 := mm_lag_iff hx c pm hpbar hδ0 hδ1 hpm hpc hxp
  have h2p : 0 < Real.sqrt 2 := by positivity
  have hlo : (1.41 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hhi : Real.sqrt 2 < 10 / 7 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  refine ⟨hj, ?_, by rw [lt_div_iff₀ h2p]; nlinarith, by rw [div_lt_iff₀ h2p]; nlinarith⟩
  simp only [mm6_single_value hx c pm hpbar hδ0 hδ1]
  constructor
  · intro H
    rw [← hj]
    intro b
    have := H ![fun _ => pm, b]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    linarith
  · intro hd a
    exact add_le_add ((h1.2 (by linarith)) _) ((hj.2 hd) _)

/-- **Exercise 6.6 (ii)** (Tirole, p. 251; answer p. 273). Under multimarket contact, collusion
in both markets is sustainable (no pair of price sequences beats conforming) iff
`δ ≥ δ̲ = (1 + √17)/8 ≈ 0.640` (`4δ² − δ − 1 ≥ 0`); `δ̲ < 1/√2`. -/
theorem exercise_6_6_ii {x : ℝ → ℝ} {pbar δ : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpbar : 0 ≤ pbar) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hpm : IsSaMonopolyPrice x c pm)
    (hpc : (c : ℝ) < pm) (hxp : 0 < x pm) :
    ((∀ a : Fin 2 → ℕ → SgPrice, mmValue x c δ mmMeet6 a (mmMulti6 pm c a) ≤
      mmValue x c δ mmMeet6 (fun _ _ => pm) (mmMulti6 pm c fun _ _ => pm)) ↔
      (1 + Real.sqrt 17) / 8 ≤ δ) ∧
    0.64 < (1 + Real.sqrt 17) / 8 ∧ (1 + Real.sqrt 17) / 8 < 0.641 ∧
      (1 + Real.sqrt 17) / 8 < 1 / Real.sqrt 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := mm_root_six_six hδ0
  exact ⟨(mm6_multi_iff hx c pm hpbar hδ0 hδ1 hpm hpc hxp).trans h1, h2, h3, h4⟩

/-- **Exercise 6.6 (ii), the Answer's computation** (Tirole, p. 273). The maximal gain from the
optimal deviation (market 2 at `t`, both markets at `t + 1`) is `(Πᵐ/2)(1 + 2δ)`, the loss
`δ²Πᵐ/(1 − δ)`; gain `≤` loss iff `4δ² − δ − 1 ≥ 0`. -/
theorem exercise_6_6_ii_answer {P δ : ℝ} (hP : 0 < P) (hδ1 : δ < 1) :
    (P / 2 + P + δ * (2 * P)) - (P + δ * P) = P / 2 * (1 + 2 * δ) ∧
      (P / 2 * (1 + 2 * δ) ≤ δ ^ 2 * P / (1 - δ) ↔ 0 ≤ 4 * δ ^ 2 - δ - 1) := by
  have h1δ : 0 < 1 - δ := by linarith
  refine ⟨by ring, ?_⟩
  rw [le_div_iff₀ h1δ]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    nlinarith
  · intro h
    nlinarith

/-! ### Application 4 and Exercise 6.5: cost asymmetries (pp. 250, 272-273) -/

/-- Firm 1's (unit cost `c₁`) stage profit at own price `p` against the rival's price `q`
(Exercise 6.5, p. 250): the lower price takes the market; at a common price the agreed
market-sharing allocation `{p*, s₁*}` gives firm 1 the share `s₁*` at `p = p*`, and at any other
common price the low-cost firm serves the market (MWG's tie rule `bcTieProfit₁`). -/
noncomputable def esProfit₁ (D : ℝ → ℝ) (c₁ ps s p q : ℝ) : ℝ :=
  (p - c₁) * (if p < q then D p else if p = q then (if p = ps then s else 1) * D p else 0)

/-- Firm 2's (unit cost `c₂`) stage profit at own price `p` against firm 1's price `q`: share
`1 − s₁*` at the common price `p*`, nothing at another common price. -/
noncomputable def esProfit₂ (D : ℝ → ℝ) (c₂ ps s p q : ℝ) : ℝ :=
  (p - c₂) * (if p < q then D p else if p = q then (if p = ps then 1 - s else 0) * D p else 0)

/-- The stage game of Exercise 6.5: firms `0` (Tirole's firm 1, cost `c₁`) and `1` (firm 2,
cost `c₂`) choose prices; the agreed allocation `{p*, s₁*}` is `(ps, s)`. -/
noncomputable def esStage (D : ℝ → ℝ) (c₁ c₂ ps s : ℝ) (i : Fin 2) (p : Fin 2 → SgPrice) : ℝ :=
  if i = 0 then esProfit₁ D c₁ ps s (p 0) (p 1) else esProfit₂ D c₂ ps s (p 1) (p 0)

theorem es_profit₁_form (D : ℝ → ℝ) (c₁ ps s p q : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∃ k, 0 ≤ k ∧ k ≤ 1 ∧ esProfit₁ D c₁ ps s p q = (p - c₁) * (k * D p) := by
  unfold esProfit₁
  split_ifs
  · exact ⟨1, by norm_num, le_rfl, by ring⟩
  · exact ⟨s, hs0, hs1, rfl⟩
  · exact ⟨1, by norm_num, le_rfl, rfl⟩
  · exact ⟨0, le_rfl, by norm_num, by ring⟩

theorem es_profit₂_form (D : ℝ → ℝ) (c₂ ps s p q : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∃ k, 0 ≤ k ∧ k ≤ 1 ∧ esProfit₂ D c₂ ps s p q = (p - c₂) * (k * D p) := by
  unfold esProfit₂
  split_ifs
  · exact ⟨1, by norm_num, le_rfl, by ring⟩
  · exact ⟨1 - s, by linarith, by linarith, rfl⟩
  · exact ⟨0, le_rfl, by norm_num, rfl⟩
  · exact ⟨0, le_rfl, by norm_num, by ring⟩

/-- `|(p − c)kD(p)| ≤ (p̄ + c)D(0)` for `p ≥ 0`, `c ≥ 0`, `k ∈ [0, 1]`. -/
theorem es_bound_aux {D : ℝ → ℝ} {pbar : ℝ} (hD : IsBertrandDemand D pbar) (hpbar : 0 ≤ pbar)
    {c k : ℝ} (hc : 0 ≤ c) (p : SgPrice) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    |(p - c) * (k * D p)| ≤ (pbar + c) * D 0 := by
  have hD0 : D p ≤ D 0 := mb_x_anti hD p.2
  have hDp := hD.nonneg p
  have hp := p.2
  simp only [Set.mem_Ici] at hp
  rcases lt_or_ge (p : ℝ) pbar with h | h
  · rw [abs_mul, abs_of_nonneg (mul_nonneg hk0 hDp)]
    have h1 : |(p : ℝ) - c| ≤ pbar + c := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : k * D p ≤ D 0 := by nlinarith
    exact mul_le_mul h1 h2 (mul_nonneg hk0 hDp) (by linarith)
  · rw [hD.zero p h, mul_zero, mul_zero, abs_zero]
    exact mul_nonneg (by linarith) (hD.nonneg 0)

/-- The stage payoffs of Exercise 6.5 are bounded. -/
theorem es_stage_bound {D : ℝ → ℝ} {pbar : ℝ} (hD : IsBertrandDemand D pbar) (hpbar : 0 ≤ pbar)
    (c₁ c₂ : SgPrice) (ps s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∀ i p, |esStage D c₁ c₂ ps s i p| ≤ (pbar + c₁ + c₂) * D 0 := by
  have hD0 := hD.nonneg 0
  have h1 := c₁.2
  have h2 := c₂.2
  simp only [Set.mem_Ici] at h1 h2
  intro i p
  unfold esStage
  split_ifs
  · obtain ⟨k, hk0, hk1, e⟩ := es_profit₁_form D c₁ ps s (p 0) (p 1) hs0 hs1
    rw [e]
    refine (es_bound_aux hD hpbar h1 (p 0) hk0 hk1).trans ?_
    nlinarith
  · obtain ⟨k, hk0, hk1, e⟩ := es_profit₂_form D c₂ ps s (p 1) (p 0) hs0 hs1
    rw [e]
    refine (es_bound_aux hD hpbar h2 (p 1) hk0 hk1).trans ?_
    nlinarith

theorem es_stage_update (D : ℝ → ℝ) (c₁ c₂ ps s : ℝ) (q a : SgPrice) :
    esStage D c₁ c₂ ps s 0 (update (constPrice (Fin 2) q) 0 a) = esProfit₁ D c₁ ps s a q ∧
      esStage D c₁ c₂ ps s 1 (update (constPrice (Fin 2) q) 1 a) = esProfit₂ D c₂ ps s a q ∧
      esStage D c₁ c₂ ps s 0 (constPrice (Fin 2) q) = esProfit₁ D c₁ ps s q q ∧
      esStage D c₁ c₂ ps s 1 (constPrice (Fin 2) q) = esProfit₂ D c₂ ps s q q := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [esStage, constPrice]

/-- Firm 1's Bertrand profit: in the reversion `(c₂, c₂)` (with `c₂ ≠ p*`) firm 1 serves the
market and earns `(c₂ − c₁)D(c₂)`, firm 2 earns `0`. -/
theorem es_bertrand (D : ℝ → ℝ) (c₁ c₂ ps s : ℝ) (h : c₂ ≠ ps) :
    esProfit₁ D c₁ ps s c₂ c₂ = (c₂ - c₁) * D c₂ ∧ esProfit₂ D c₂ ps s c₂ c₂ = 0 := by
  simp [esProfit₁, esProfit₂, h]

/-- Undercutting (`p < q`) captures the market, overpricing (`p > q`) sells nothing. -/
theorem es_profit_lt_gt (D : ℝ → ℝ) (c ps s : ℝ) {p q : ℝ} :
    (p < q → esProfit₁ D c ps s p q = saIndustryProfit D c p ∧
      esProfit₂ D c ps s p q = saIndustryProfit D c p) ∧
    (q < p → esProfit₁ D c ps s p q = 0 ∧ esProfit₂ D c ps s p q = 0) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp [esProfit₁, esProfit₂, saIndustryProfit, h]
  · simp [esProfit₁, esProfit₂, not_lt.2 h.le, h.ne']

/-- The Bertrand reversion `(c₂, c₂)` is a Nash equilibrium of the stage game when firm 1's
profit `(p − c₁)D(p)` does not exceed `(c₂ − c₁)D(c₂)` below `c₂` (the non-drastic case). -/
theorem es_stage_nash {D : ℝ → ℝ} {pbar : ℝ} (hD : IsBertrandDemand D pbar) (c₁ c₂ ps : SgPrice)
    (s : ℝ) (h12 : (c₁ : ℝ) < c₂) (hc2p : (c₂ : ℝ) ≠ ps)
    (hmono₁ : ∀ p : ℝ, p ≤ c₂ → saIndustryProfit D c₁ p ≤ saIndustryProfit D c₁ c₂) :
    IsStageNash (esStage D c₁ c₂ ps s) (constPrice (Fin 2) c₂) := by
  obtain ⟨hb1, hb2⟩ := es_bertrand D c₁ c₂ ps s hc2p
  intro i a
  fin_cases i
  · change esStage D c₁ c₂ ps s 0 (update (constPrice (Fin 2) c₂) 0 a) ≤
      esStage D c₁ c₂ ps s 0 (constPrice (Fin 2) c₂)
    rw [(es_stage_update D c₁ c₂ ps s c₂ a).1, (es_stage_update D c₁ c₂ ps s c₂ a).2.2.1, hb1]
    rcases lt_trichotomy (a : ℝ) c₂ with h | h | h
    · rw [((es_profit_lt_gt D c₁ ps s).1 h).1]
      exact hmono₁ a h.le
    · rw [Subtype.ext h, hb1]
    · rw [((es_profit_lt_gt D c₁ ps s).2 h).1]
      exact mul_nonneg (by linarith) (hD.nonneg _)
  · change esStage D c₁ c₂ ps s 1 (update (constPrice (Fin 2) c₂) 1 a) ≤
      esStage D c₁ c₂ ps s 1 (constPrice (Fin 2) c₂)
    rw [(es_stage_update D c₁ c₂ ps s c₂ a).2.1, (es_stage_update D c₁ c₂ ps s c₂ a).2.2.2, hb2]
    rcases lt_trichotomy (a : ℝ) c₂ with h | h | h
    · rw [((es_profit_lt_gt D c₂ ps s).1 h).2]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hD.nonneg _)
    · rw [Subtype.ext h, hb2]
    · rw [((es_profit_lt_gt D c₂ ps s).2 h).2]

/-- The lower bound `s̲₁(δ)` on firm 1's share defined by constraint (1) of the Answer
(p. 273): `((1 − δ)Π¹ᵐ + δ(c₂ − c₁)D(c₂))/((p* − c₁)D(p*))`. -/
noncomputable def esLowShare (D : ℝ → ℝ) (c₁ c₂ ps pm₁ δ : ℝ) : ℝ :=
  ((1 - δ) * saIndustryProfit D c₁ pm₁ + δ * ((c₂ - c₁) * D c₂)) / saIndustryProfit D c₁ ps

/-- **Exercise 6.5** (Tirole, p. 250; answer pp. 272-273). Two firms with unit costs `c₁ < c₂`
and the market-sharing allocation `{p*, s₁*}` with `p* > c₂`, `D(p*) > 0`, `p*` at least firm 1's
monopoly price `p₁ᵐ` (as for efficient allocations, `exercise_6_1_i_bounds`) and no higher
price-cost margin for firm 2 below `p*` (`p* ≤ pᵐ(c₂)` with single-peaked profit). The
strategies "charge `p*` (and produce `sᵢ*D(p*)`) as long as both have complied, Bertrand
`(c₂, c₂)` forever after a deviation" are a perfect equilibrium iff
(1) `Π¹ᵐ − Π¹* ≤ δ(Π¹* − (c₂ − c₁)D(c₂))/(1 − δ)` (firm 1's best deviation: its monopoly price)
and (2) `s₁*D(p*)(p* − c₂) ≤ δ(1 − s₁*)D(p*)(p* − c₂)/(1 − δ)` (firm 2's: undercut slightly),
where `Π¹* = s₁*D(p*)(p* − c₁)` and `Π¹ᵐ = max (p − c₁)D(p)`. -/
theorem exercise_6_5 {D : ℝ → ℝ} {pbar δ pm₁ : ℝ} (hD : IsBertrandDemand D pbar)
    (hpbar : 0 ≤ pbar) (c₁ c₂ ps : SgPrice) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h12 : (c₁ : ℝ) < c₂) (hc2p : (c₂ : ℝ) < ps) (hDps : 0 < D ps)
    (hpm₁ : IsSaMonopolyPrice D c₁ pm₁) (hpm₁ps : pm₁ ≤ ps)
    (hmono₁ : ∀ p : ℝ, p ≤ c₂ → saIndustryProfit D c₁ p ≤ saIndustryProfit D c₁ c₂)
    (hmono₂ : ∀ p : ℝ, p ≤ ps → saIndustryProfit D c₂ p ≤ saIndustryProfit D c₂ ps)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsRepeatedSPNE (esStage D c₁ c₂ ps s) δ (sgTrigger (Fin 2) ps c₂) ↔
      (saIndustryProfit D c₁ pm₁ - s * D ps * (ps - c₁) ≤
          δ * (s * D ps * (ps - c₁) - (c₂ - c₁) * D c₂) / (1 - δ) ∧
        s * D ps * (ps - c₂) ≤ δ * ((1 - s) * D ps * (ps - c₂)) / (1 - δ)) := by
  have h1δ : 0 < 1 - δ := by linarith
  have hne : (c₂ : ℝ) ≠ ps := hc2p.ne
  have hg := es_stage_bound hD hpbar c₁ c₂ ps s hs0 hs1
  have hqs := es_stage_nash hD c₁ c₂ ps s h12 hne hmono₁
  obtain ⟨hb1, hb2⟩ := es_bertrand D c₁ c₂ ps s hne
  have hu := es_stage_update D c₁ c₂ ps s
  have hc1 := c₁.2
  simp only [Set.mem_Ici] at hc1
  set P1m := saIndustryProfit D c₁ pm₁
  set B := ((c₂ : ℝ) - c₁) * D c₂
  set V1 := s * D ps * (ps - c₁) with hV1
  set V2 := (1 - s) * D ps * (ps - c₂) with hV2
  set F2 := saIndustryProfit D c₂ ps with hF2
  have hDc2 : 0 < D c₂ := lt_of_lt_of_le hDps (mb_x_anti hD hc2p.le)
  have hB : 0 < B := mul_pos (by linarith) hDc2
  have hP1m : B ≤ P1m := hpm₁ c₂
  have hpm0 : 0 ≤ pm₁ := by
    by_contra h
    push Not at h
    have : saIndustryProfit D c₁ pm₁ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (hD.nonneg _)
    linarith
  have hv0 : esStage D c₁ c₂ ps s 0 (constPrice (Fin 2) ps) = V1 := by
    rw [hu ps ps |>.2.2.1]; simp [esProfit₁, hV1]; ring
  have hv1 : esStage D c₁ c₂ ps s 1 (constPrice (Fin 2) ps) = V2 := by
    rw [hu ps ps |>.2.2.2]; simp [esProfit₂, hV2]; ring
  have hq0 : esStage D c₁ c₂ ps s 0 (constPrice (Fin 2) c₂) = B := by
    rw [(hu c₂ c₂).2.2.1, hb1]
  have hq1 : esStage D c₁ c₂ ps s 1 (constPrice (Fin 2) c₂) = 0 := by
    rw [(hu c₂ c₂).2.2.2, hb2]
  refine (nashReversion_spne_iff hδ0 hδ1 hg _ hqs).trans ?_
  simp only [pathValue_const _ hδ0 hδ1]
  -- the conditions at the deviation `a` for each firm
  have key1 : (∀ a : SgPrice, a ≠ ps →
      esProfit₁ D c₁ ps s a ps + δ * (B / (1 - δ)) ≤ V1 / (1 - δ)) ↔
      P1m + δ * (B / (1 - δ)) ≤ V1 / (1 - δ) := by
    constructor
    · intro H
      have hlt : ∀ a : ℝ, 0 ≤ a → a < ps →
          (a - c₁) * D a ≤ V1 / (1 - δ) - δ * (B / (1 - δ)) := by
        intro a ha hap
        have := H ⟨a, ha⟩ (fun h => by rw [← h] at hap; exact lt_irrefl _ hap)
        rw [((es_profit_lt_gt D c₁ ps s).1 hap).1] at this
        simp only [saIndustryProfit] at this
        linarith
      rcases hpm₁ps.lt_or_eq with h | h
      · have := hlt pm₁ hpm0 h
        simp only [P1m, saIndustryProfit]
        linarith
      · have := rbx_le_of_below hD.cont hc1 (lt_of_lt_of_le h12 hc2p.le) hlt
        simp only [P1m, saIndustryProfit, h]
        linarith
    · intro H a ha
      have hle : esProfit₁ D c₁ ps s a ps ≤ P1m := by
        rcases lt_or_gt_of_ne (fun h : (a : ℝ) = ps => ha (Subtype.ext h)) with h | h
        · rw [((es_profit_lt_gt D c₁ ps s).1 h).1]
          exact hpm₁ a
        · rw [((es_profit_lt_gt D c₁ ps s).2 h).1]
          exact hpm₁.profit_nonneg
      linarith
  have key2 : (∀ a : SgPrice, a ≠ ps →
      esProfit₂ D c₂ ps s a ps + δ * (0 / (1 - δ)) ≤ V2 / (1 - δ)) ↔
      F2 ≤ V2 / (1 - δ) := by
    have hF0 : 0 ≤ F2 := mul_nonneg (by linarith) (hD.nonneg _)
    constructor
    · intro H
      have hlt : ∀ a : ℝ, 0 ≤ a → a < ps → (a - c₂) * D a ≤ V2 / (1 - δ) := by
        intro a ha hap
        have := H ⟨a, ha⟩ (fun h => by rw [← h] at hap; exact lt_irrefl _ hap)
        rw [((es_profit_lt_gt D c₂ ps s).1 hap).2] at this
        simp only [saIndustryProfit, zero_div, mul_zero, add_zero] at this
        linarith
      exact rbx_le_of_below hD.cont c₂.2 hc2p hlt
    · intro H a ha
      have hle : esProfit₂ D c₂ ps s a ps ≤ F2 := by
        rcases lt_or_gt_of_ne (fun h : (a : ℝ) = ps => ha (Subtype.ext h)) with h | h
        · rw [((es_profit_lt_gt D c₂ ps s).1 h).2]
          exact hmono₂ a h.le
        · rw [((es_profit_lt_gt D c₂ ps s).2 h).2]
          exact hF0
      simp only [zero_div, mul_zero, add_zero]
      linarith
  have hiff : (∀ (t : ℕ) (i : Fin 2) (a : SgPrice), a ≠ ps →
      esStage D c₁ c₂ ps s i (update (constPrice (Fin 2) ps) i a) +
        δ * (esStage D c₁ c₂ ps s i (constPrice (Fin 2) c₂) / (1 - δ)) ≤
          esStage D c₁ c₂ ps s i (constPrice (Fin 2) ps) / (1 - δ)) ↔
      (∀ a : SgPrice, a ≠ ps → esProfit₁ D c₁ ps s a ps + δ * (B / (1 - δ)) ≤ V1 / (1 - δ)) ∧
      (∀ a : SgPrice, a ≠ ps →
        esProfit₂ D c₂ ps s a ps + δ * (0 / (1 - δ)) ≤ V2 / (1 - δ)) := by
    have e0 := hu ps
    constructor
    · intro H
      refine ⟨fun a ha => ?_, fun a ha => ?_⟩
      · have := H 0 0 a ha
        rwa [(e0 a).1, hq0, hv0] at this
      · have := H 0 1 a ha
        rwa [(e0 a).2.1, hq1, hv1] at this
    · rintro ⟨H1, H2⟩ t i a ha
      fin_cases i
      · change esStage D c₁ c₂ ps s 0 (update (constPrice (Fin 2) ps) 0 a) +
          δ * (esStage D c₁ c₂ ps s 0 (constPrice (Fin 2) c₂) / (1 - δ)) ≤
            esStage D c₁ c₂ ps s 0 (constPrice (Fin 2) ps) / (1 - δ)
        rw [(e0 a).1, hq0, hv0]
        exact H1 a ha
      · change esStage D c₁ c₂ ps s 1 (update (constPrice (Fin 2) ps) 1 a) +
          δ * (esStage D c₁ c₂ ps s 1 (constPrice (Fin 2) c₂) / (1 - δ)) ≤
            esStage D c₁ c₂ ps s 1 (constPrice (Fin 2) ps) / (1 - δ)
        rw [(e0 a).2.1, hq1, hv1]
        exact H2 a ha
  refine (hiff.trans (and_congr key1 key2)).trans ?_
  have hF2e : F2 = s * D ps * (ps - c₂) + V2 := by
    simp only [hF2, hV2, saIndustryProfit]; ring
  have hfrac : ∀ X : ℝ, X / (1 - δ) = X + δ * X / (1 - δ) := fun X => by
    field_simp
    ring
  constructor
  · rintro ⟨H1, H2⟩
    refine ⟨?_, ?_⟩
    · have e : δ * (V1 - B) / (1 - δ) = V1 / (1 - δ) - V1 - δ * (B / (1 - δ)) := by
        rw [hfrac V1]; ring
      rw [e]; linarith
    · rw [hF2e, hfrac V2] at H2
      linarith
  · rintro ⟨H1, H2⟩
    refine ⟨?_, ?_⟩
    · have e : δ * (V1 - B) / (1 - δ) = V1 / (1 - δ) - V1 - δ * (B / (1 - δ)) := by
        rw [hfrac V1]; ring
      rw [e] at H1; linarith
    · rw [hF2e, hfrac V2]
      linarith

/-- **Exercise 6.5, the set of enforceable allocations** (Tirole, p. 273). Under the hypotheses
of `exercise_6_5`, the allocation is enforced by the trigger strategies iff
`s̲₁(δ) ≤ s₁* ≤ δ` ("not too unfair"), where `s̲₁(δ) > 0` (`esLowShare`) is defined by (1). -/
theorem exercise_6_5_set {D : ℝ → ℝ} {pbar δ pm₁ : ℝ} (hD : IsBertrandDemand D pbar)
    (hpbar : 0 ≤ pbar) (c₁ c₂ ps : SgPrice) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h12 : (c₁ : ℝ) < c₂) (hc2p : (c₂ : ℝ) < ps) (hDps : 0 < D ps)
    (hpm₁ : IsSaMonopolyPrice D c₁ pm₁) (hpm₁ps : pm₁ ≤ ps)
    (hmono₁ : ∀ p : ℝ, p ≤ c₂ → saIndustryProfit D c₁ p ≤ saIndustryProfit D c₁ c₂)
    (hmono₂ : ∀ p : ℝ, p ≤ ps → saIndustryProfit D c₂ p ≤ saIndustryProfit D c₂ ps)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (IsRepeatedSPNE (esStage D c₁ c₂ ps s) δ (sgTrigger (Fin 2) ps c₂) ↔
      esLowShare D c₁ c₂ ps pm₁ δ ≤ s ∧ s ≤ δ) ∧ 0 < esLowShare D c₁ c₂ ps pm₁ δ := by
  have h1δ : 0 < 1 - δ := by linarith
  have hDc2 : 0 < D c₂ := lt_of_lt_of_le hDps (mb_x_anti hD hc2p.le)
  have hB : 0 < ((c₂ : ℝ) - c₁) * D c₂ := mul_pos (by linarith) hDc2
  have hP1m : ((c₂ : ℝ) - c₁) * D c₂ ≤ saIndustryProfit D c₁ pm₁ := hpm₁ c₂
  have hF1 : 0 < saIndustryProfit D c₁ ps := mul_pos (by linarith) hDps
  have hF2 : 0 < D ps * (ps - c₂) := mul_pos hDps (by linarith)
  refine ⟨(exercise_6_5 hD hpbar c₁ c₂ ps hs0 hs1 h12 hc2p hDps hpm₁ hpm₁ps hmono₁ hmono₂ hδ0
    hδ1).trans (and_congr ?_ ?_), ?_⟩
  · unfold esLowShare
    rw [div_le_iff₀ hF1, le_div_iff₀ h1δ]
    simp only [saIndustryProfit]
    constructor <;> intro h <;> nlinarith
  · rw [le_div_iff₀ h1δ]
    constructor
    · intro h
      by_contra hc
      push Not at hc
      nlinarith [mul_lt_mul_of_pos_right hc hF2]
    · intro h
      nlinarith [mul_le_mul_of_nonneg_right h hF2.le]
  · unfold esLowShare
    refine div_pos ?_ hF1
    rcases eq_or_lt_of_le hδ0 with h | h
    · rw [← h]; nlinarith
    · nlinarith

/-- **Footnote 54, corrected** (Tirole, p. 273). Such an `s₁*` exists for `δ` close to `1`: if
`Π¹* = s₁*D(p*)(p* − c₁)` exceeds firm 1's Bertrand profit `(c₂ − c₁)D(c₂)` AND `s₁* < 1`, there
is `δ₀ < 1` such that the allocation is enforced for every `δ ∈ [δ₀, 1)`. -/
theorem footnote_6_54 {D : ℝ → ℝ} {pbar pm₁ : ℝ} (hD : IsBertrandDemand D pbar)
    (hpbar : 0 ≤ pbar) (c₁ c₂ ps : SgPrice) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (h12 : (c₁ : ℝ) < c₂) (hc2p : (c₂ : ℝ) < ps) (hDps : 0 < D ps)
    (hpm₁ : IsSaMonopolyPrice D c₁ pm₁) (hpm₁ps : pm₁ ≤ ps)
    (hmono₁ : ∀ p : ℝ, p ≤ c₂ → saIndustryProfit D c₁ p ≤ saIndustryProfit D c₁ c₂)
    (hmono₂ : ∀ p : ℝ, p ≤ ps → saIndustryProfit D c₂ p ≤ saIndustryProfit D c₂ ps)
    (hV1gt : ((c₂ : ℝ) - c₁) * D c₂ < s * D ps * (ps - c₁)) :
    ∃ δ₀ < 1, ∀ δ, δ₀ ≤ δ → δ < 1 →
      IsRepeatedSPNE (esStage D c₁ c₂ ps s) δ (sgTrigger (Fin 2) ps c₂) := by
  set B := ((c₂ : ℝ) - c₁) * D c₂
  set P1m := saIndustryProfit D c₁ pm₁
  set V1 := s * D ps * (ps - c₁)
  have hP1m : B ≤ P1m := hpm₁ c₂
  have hgap : 0 < V1 - B := by linarith
  have hK : 0 < P1m - B + 1 := by linarith
  have hfr : 0 < (V1 - B) / (P1m - B + 1) := div_pos hgap hK
  refine ⟨max s (1 - (V1 - B) / (P1m - B + 1)), max_lt hs1 (by linarith), fun δ hδ hδ1 => ?_⟩
  have hδs : s ≤ δ := (le_max_left _ _).trans hδ
  have hδ2 : 1 - (V1 - B) / (P1m - B + 1) ≤ δ := (le_max_right _ _).trans hδ
  have h1δ : 0 < 1 - δ := by linarith
  have hF2 : 0 < D ps * (ps - c₂) := mul_pos hDps (by linarith)
  refine (exercise_6_5 hD hpbar c₁ c₂ ps hs0 hs1.le h12 hc2p hDps hpm₁ hpm₁ps hmono₁ hmono₂
    (hs0.trans hδs) hδ1).2 ⟨?_, ?_⟩
  · rw [le_div_iff₀ h1δ]
    have h3 : (1 - δ) * (P1m - B + 1) ≤ V1 - B := by
      have := (le_div_iff₀ hK).1 (show 1 - δ ≤ (V1 - B) / (P1m - B + 1) by linarith)
      linarith
    nlinarith
  · rw [le_div_iff₀ h1δ]
    nlinarith [mul_le_mul_of_nonneg_right hδs hF2.le]

/-- **Footnote 54 as printed fails** (Tirole, p. 273). With `s₁* = 1` (firm 2 sells nothing,
e.g. the efficient allocation for the target `Π̄² = 0`), `Π¹* > (c₂ − c₁)D(c₂)` may hold, yet the
allocation is enforced for no `δ ∈ [0, 1)`: firm 2 gains by undercutting and loses nothing. -/
theorem footnote_6_54_counterexample {D : ℝ → ℝ} {pbar pm₁ δ : ℝ}
    (hD : IsBertrandDemand D pbar) (hpbar : 0 ≤ pbar) (c₁ c₂ ps : SgPrice)
    (h12 : (c₁ : ℝ) < c₂) (hc2p : (c₂ : ℝ) < ps) (hDps : 0 < D ps)
    (hpm₁ : IsSaMonopolyPrice D c₁ pm₁) (hpm₁ps : pm₁ ≤ ps)
    (hmono₁ : ∀ p : ℝ, p ≤ c₂ → saIndustryProfit D c₁ p ≤ saIndustryProfit D c₁ c₂)
    (hmono₂ : ∀ p : ℝ, p ≤ ps → saIndustryProfit D c₂ p ≤ saIndustryProfit D c₂ ps)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ¬ IsRepeatedSPNE (esStage D c₁ c₂ ps 1) δ (sgTrigger (Fin 2) ps c₂) := by
  intro H
  have := ((exercise_6_5 hD hpbar c₁ c₂ ps zero_le_one le_rfl h12 hc2p hDps hpm₁ hpm₁ps hmono₁
    hmono₂ hδ0 hδ1).1 H).2
  have hF2 : 0 < D ps * (ps - c₂) := mul_pos hDps (by linarith)
  simp only [sub_self, zero_mul, mul_zero, zero_div, one_mul] at this
  linarith

/-- The hypotheses of Exercise 6.5 hold for `D(p) = max{0, 1 − p}`, `c₁ = 0`, `c₂ = 1/4`,
`p* = p₁ᵐ = 1/2`. -/
theorem es_instance :
    IsBertrandDemand (bcLinDemand 1) 1 ∧ 0 < bcLinDemand 1 (1 / 2) ∧
      IsSaMonopolyPrice (bcLinDemand 1) 0 (1 / 2) ∧
      (∀ p : ℝ, p ≤ 1 / 4 → saIndustryProfit (bcLinDemand 1) 0 p ≤
        saIndustryProfit (bcLinDemand 1) 0 (1 / 4)) ∧
      (∀ p : ℝ, p ≤ 1 / 2 → saIndustryProfit (bcLinDemand 1) (1 / 4) p ≤
        saIndustryProfit (bcLinDemand 1) (1 / 4) (1 / 2)) := by
  have hl : ∀ p : ℝ, p ≤ 1 → bcLinDemand 1 p = 1 - p := fun p hp =>
    max_eq_right (by linarith)
  refine ⟨bcLinDemand_isBertrand 1, by rw [hl _ (by norm_num)]; norm_num, fun p => ?_,
    fun p hp => ?_, fun p hp => ?_⟩
  · simp only [saIndustryProfit]
    rw [hl (1 / 2) (by norm_num)]
    rcases le_or_gt p 1 with h | h
    · rw [hl p h]; nlinarith [sq_nonneg (p - 1 / 2)]
    · rw [show bcLinDemand 1 p = 0 from max_eq_left (by linarith)]; norm_num
  · simp only [saIndustryProfit]
    rw [hl p (by linarith), hl _ (by norm_num)]
    nlinarith
  · simp only [saIndustryProfit]
    rw [hl p (by linarith), hl _ (by norm_num)]
    nlinarith

/-- An instance of footnote 54's counterexample: `D(p) = max{0, 1 − p}`, `c₁ = 0`, `c₂ = 1/4`,
`p* = 1/2`, `s₁* = 1`: `Π¹* = 1/4 > 3/16 = (c₂ − c₁)D(c₂)`, and the allocation is enforced for
no `δ ∈ [0, 1)`. -/
theorem footnote_6_54_counterexample_instance (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ((1 / 4 : ℝ) - 0) * bcLinDemand 1 (1 / 4) < 1 * bcLinDemand 1 (1 / 2) * (1 / 2 - 0) ∧
      ¬ IsRepeatedSPNE (esStage (bcLinDemand 1) (sgaC0 : ℝ) (1 / 4) (1 / 2) 1) δ
        (sgTrigger (Fin 2) ⟨1 / 2, by norm_num⟩ ⟨1 / 4, by norm_num⟩) := by
  obtain ⟨hD, hDps, hpm, hm1, hm2⟩ := es_instance
  have hl : ∀ p : ℝ, p ≤ 1 → bcLinDemand 1 p = 1 - p := fun p hp =>
    max_eq_right (by linarith)
  refine ⟨by rw [hl _ (by norm_num), hl _ (by norm_num)]; norm_num, ?_⟩
  exact footnote_6_54_counterexample (pm₁ := 1 / 2) hD zero_le_one sgaC0 ⟨1 / 4, by norm_num⟩
    ⟨1 / 2, by norm_num⟩ (by simp [sgaC0]) (by norm_num) hDps (by simpa [sgaC0] using hpm)
    le_rfl (by simpa [sgaC0] using hm1) hm2 hδ0 hδ1

/-- An instance of Exercise 6.5: with the data of `es_instance` (`Π¹ᵐ = 1/4`, Bertrand profit
`3/16`), `s̲₁(δ) = 1 − δ/4`, so an allocation `{1/2, s₁*}` is enforced iff `1 − δ/4 ≤ s₁* ≤ δ`
(nonempty iff `δ ≥ 4/5`); e.g. `s₁* = 17/20` at `δ = 9/10`. -/
theorem exercise_6_5_instance {δ s : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) :
    esLowShare (bcLinDemand 1) 0 (1 / 4) (1 / 2) (1 / 2) δ = 1 - δ / 4 ∧
      (IsRepeatedSPNE (esStage (bcLinDemand 1) (sgaC0 : ℝ) (1 / 4) (1 / 2) s) δ
        (sgTrigger (Fin 2) ⟨1 / 2, by norm_num⟩ ⟨1 / 4, by norm_num⟩) ↔
        1 - δ / 4 ≤ s ∧ s ≤ δ) ∧
      IsRepeatedSPNE (esStage (bcLinDemand 1) (sgaC0 : ℝ) (1 / 4) (1 / 2) (17 / 20)) (9 / 10)
        (sgTrigger (Fin 2) ⟨1 / 2, by norm_num⟩ ⟨1 / 4, by norm_num⟩) := by
  obtain ⟨hD, hDps, hpm, hm1, hm2⟩ := es_instance
  have hl : ∀ p : ℝ, p ≤ 1 → bcLinDemand 1 p = 1 - p := fun p hp =>
    max_eq_right (by linarith)
  have hlow : ∀ d : ℝ, esLowShare (bcLinDemand 1) 0 (1 / 4) (1 / 2) (1 / 2) d = 1 - d / 4 :=
    fun d => by
      unfold esLowShare saIndustryProfit
      rw [hl _ (by norm_num), hl _ (by norm_num)]
      ring
  have hset := fun (d t : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) =>
    (exercise_6_5_set (pm₁ := 1 / 2) hD zero_le_one sgaC0 ⟨1 / 4, by norm_num⟩
      ⟨1 / 2, by norm_num⟩ ht0 ht1 (by simp [sgaC0]) (by norm_num) hDps
      (by simpa [sgaC0] using hpm) le_rfl (by simpa [sgaC0] using hm1) hm2 hd0 hd1).1
  refine ⟨hlow δ, ?_, ?_⟩
  · rw [← hlow δ]
    exact hset δ s hδ0 hδ1 hs0 hs1
  · refine (hset (9 / 10) (17 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
      ⟨?_, by norm_num⟩
    change esLowShare (bcLinDemand 1) 0 (1 / 4) (1 / 2) (1 / 2) (9 / 10) ≤ 17 / 20
    rw [hlow]
    norm_num

/-- **Footnote 21** (Tirole, p. 250). With asymmetric costs, reversion to Bertrand behaviour is
not the maximal punishment for the low-cost firm: its Bertrand profit `(c₂ − c₁)D(c₂)` (the
stage equilibrium `(c₂, c₂)`) is positive, while its minimax payoff in the stage game is `0`
(firm 2 pricing at `c₁`), and in every perfect equilibrium of the repeated game its average
payoff is at least `0` from every history (MWG's `minimax_le_spne_value`). -/
theorem footnote_6_21 {D : ℝ → ℝ} {pbar δ : ℝ} (hD : IsBertrandDemand D pbar)
    (hpbar : 0 ≤ pbar) (c₁ c₂ ps : SgPrice) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h12 : (c₁ : ℝ) < c₂) (hc2p : (c₂ : ℝ) ≠ ps) (hDc2 : 0 < D c₂)
    (hmono₁ : ∀ p : ℝ, p ≤ c₂ → saIndustryProfit D c₁ p ≤ saIndustryProfit D c₁ c₂)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsStageNash (esStage D c₁ c₂ ps s) (constPrice (Fin 2) c₂) ∧
      esStage D c₁ c₂ ps s 0 (constPrice (Fin 2) c₂) = ((c₂ : ℝ) - c₁) * D c₂ ∧
      0 < ((c₂ : ℝ) - c₁) * D c₂ ∧ minimaxValue (esStage D c₁ c₂ ps s) 0 = 0 ∧
      ∀ σ : SgProfile (Fin 2), IsRepeatedSPNE (esStage D c₁ c₂ ps s) δ σ → ∀ h,
        0 ≤ (1 - δ) * osValue (stageU (esStage D c₁ c₂ ps s)) δ σ h 0 := by
  have hg := es_stage_bound hD hpbar c₁ c₂ ps s hs0 hs1
  set g := esStage D c₁ c₂ ps s
  have hupd : ∀ (x : Fin 2 → SgPrice) (a : SgPrice), g 0 (update x 0 a) =
      esProfit₁ D c₁ ps s a (x 1) := fun x a => by
    simp [g, esStage]
  have hzero : minimaxValue g 0 = 0 := by
    have hne : Nonempty (Fin 2 → SgPrice) := ⟨constPrice (Fin 2) c₁⟩
    have hne' : Nonempty SgPrice := ⟨c₁⟩
    have hbdd : BddBelow (Set.range fun x : Fin 2 → SgPrice => bestReplyValue g 0 x) :=
      ⟨-((pbar + c₁ + c₂) * D 0), fun _ ⟨x, hx⟩ => hx ▸ bestReplyValue_ge hg 0 x⟩
    refine le_antisymm ?_ (le_ciInf fun x => ?_)
    · refine (ciInf_le hbdd (constPrice (Fin 2) c₁)).trans (ciSup_le fun a => ?_)
      rw [hupd]
      change esProfit₁ D c₁ ps s a c₁ ≤ 0
      obtain ⟨k, hk0, -, e⟩ := es_profit₁_form D c₁ ps s a c₁ hs0 hs1
      rcases lt_trichotomy (a : ℝ) c₁ with h | h | h
      · rw [e]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg hk0 (hD.nonneg _))
      · rw [e, h, sub_self, zero_mul]
      · rw [((es_profit_lt_gt D c₁ ps s).2 h).1]
    · refine le_trans ?_ (le_bestReplyValue hg 0 x c₁)
      rw [hupd]
      obtain ⟨k, -, -, e⟩ := es_profit₁_form D c₁ ps s c₁ (x 1) hs0 hs1
      rw [e, sub_self, zero_mul]
  refine ⟨es_stage_nash hD c₁ c₂ ps s h12 hc2p hmono₁, ?_, mul_pos (by linarith) hDc2, hzero,
    fun σ hσ h => ?_⟩
  · exact (es_stage_update D c₁ c₂ ps s c₂ c₂).2.2.1.trans (es_bertrand D c₁ c₂ ps s hc2p).1
  · have := minimax_le_spne_value hδ0 hδ1 hg hσ 0 h
    rwa [hzero] at this

/-- Taking turns (Tirole, p. 273): firm 1 is the monopolist at `p₁ᵐ` in odd periods, firm 2 at
`p₂ᵐ` in even periods (the other firm charges a higher price `p₁ᵐ + p₂ᵐ + 1`). -/
noncomputable def esTurns (pm₁ pm₂ : SgPrice) (t : ℕ) : Fin 2 → SgPrice :=
  if t % 2 = 0 then ![⟨pm₁ + pm₂ + 1,
    Set.mem_Ici.2 (by linarith [Set.mem_Ici.1 pm₁.2, Set.mem_Ici.1 pm₂.2])⟩, pm₂]
  else ![pm₁, ⟨pm₁ + pm₂ + 1,
    Set.mem_Ici.2 (by linarith [Set.mem_Ici.1 pm₁.2, Set.mem_Ici.1 pm₂.2])⟩]

/-- **Exercise 6.5, taking turns** (Tirole, p. 273). Along the alternating path firm 1's average
payoff is `δ/(1 + δ)·Π₁ᵐ` and firm 2's `1/(1 + δ)·Π₂ᵐ`, which tend to `Π₁ᵐ/2` and `Π₂ᵐ/2` as
`δ → 1` (per-period profits "approximately `Π₁ᵐ/2` and `Π₂ᵐ/2` for `δ` close to 1"). -/
theorem exercise_6_5_turns (D : ℝ → ℝ) (c₁ c₂ ps s : ℝ) (pm₁ pm₂ : SgPrice) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (1 - δ) * pathValue (esStage D c₁ c₂ ps s) δ (esTurns pm₁ pm₂) 0 0 =
        δ / (1 + δ) * saIndustryProfit D c₁ pm₁ ∧
      (1 - δ) * pathValue (esStage D c₁ c₂ ps s) δ (esTurns pm₁ pm₂) 0 1 =
        1 / (1 + δ) * saIndustryProfit D c₂ pm₂ ∧
      Tendsto (fun d : ℝ => d / (1 + d) * saIndustryProfit D c₁ pm₁) (𝓝 1)
        (𝓝 (saIndustryProfit D c₁ pm₁ / 2)) ∧
      Tendsto (fun d : ℝ => 1 / (1 + d) * saIndustryProfit D c₂ pm₂) (𝓝 1)
        (𝓝 (saIndustryProfit D c₂ pm₂ / 2)) := by
  have h1 := Set.mem_Ici.1 pm₁.2
  have h2 := Set.mem_Ici.1 pm₂.2
  have hlt1 : (pm₁ : ℝ) < pm₁ + pm₂ + 1 := by linarith
  have hlt2 : (pm₂ : ℝ) < pm₁ + pm₂ + 1 := by linarith
  have hd2 : 0 < 1 - δ ^ 2 := by nlinarith
  have hp0 : ∀ n, esStage D c₁ c₂ ps s 0 (esTurns pm₁ pm₂ n) =
      mmMeet5 1 (1 + n) * saIndustryProfit D c₁ pm₁ := fun n => by
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h' : (1 + n) % 2 = 1 := by omega
      simp only [esTurns, esStage, mmMeet5, h, h', ↓reduceIte, one_ne_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [((es_profit_lt_gt D c₁ ps s).2 hlt2).1]
      ring
    · have h' : (1 + n) % 2 = 0 := by omega
      simp only [esTurns, esStage, mmMeet5, h, h', ↓reduceIte, one_ne_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [((es_profit_lt_gt D c₁ ps s).1 hlt1).1]
      ring
  have hp1 : ∀ n, esStage D c₁ c₂ ps s 1 (esTurns pm₁ pm₂ n) =
      mmMeet5 1 n * saIndustryProfit D c₂ pm₂ := fun n => by
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · simp only [esTurns, esStage, mmMeet5, h, ↓reduceIte, one_ne_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [((es_profit_lt_gt D c₂ ps s).1 hlt2).2]
      ring
    · simp only [esTurns, esStage, mmMeet5, h, ↓reduceIte, one_ne_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [((es_profit_lt_gt D c₂ ps s).2 hlt1).2]
      ring
  have hc : ContinuousAt (fun d : ℝ => d / (1 + d)) 1 :=
    continuousAt_id.div (continuousAt_const.add continuousAt_id) (by norm_num)
  have hc' : ContinuousAt (fun d : ℝ => 1 / (1 + d)) 1 :=
    continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold pathValue
    simp only [zero_add, hp0]
    rw [tsum_congr fun n => (mul_assoc _ _ _).symm, tsum_mul_right, mm_even_tail hδ0 hδ1 1]
    simp only [Nat.one_mod, one_ne_zero, ↓reduceIte]
    field_simp
    ring
  · unfold pathValue
    simp only [zero_add, hp1]
    have := mm_even_tail hδ0 hδ1 0
    simp only [zero_add, Nat.zero_mod, ↓reduceIte] at this
    rw [tsum_congr fun n => (mul_assoc _ _ _).symm, tsum_mul_right, this]
    field_simp
    ring
  · have := (hc.tendsto).mul_const (saIndustryProfit D c₁ pm₁)
    convert this using 2
    norm_num
    ring
  · have := (hc'.tendsto).mul_const (saIndustryProfit D c₂ pm₂)
    convert this using 2
    norm_num
    ring

/-! ### §6.3.4.2: a random horizon (p. 253) -/

/-- The expected discounted payoff when the market survives each period with probability
`q ∈ (0, 1)`, independently: the date-`n` profit counts with probability `qⁿ`,
`∑ δⁿqⁿΠⁱ_n` (Tirole, p. 253). -/
noncomputable def srValue (x : ℝ → ℝ) (c : SgPrice) (δ q : ℝ) (σ : SgProfile (Fin 2))
    (h : SgHist (Fin 2)) (i : Fin 2) : ℝ :=
  ∑' n : ℕ, δ ^ n * (q ^ n * stageU (bertrandStage x c) i (osPath σ h n)
    (osPlay σ (osPath σ h n)))

/-- Perfect equilibrium of the random-horizon game: at every history no firm gains, in expected
discounted payoff, by changing its strategy. -/
def IsSrPerfect (x : ℝ → ℝ) (c : SgPrice) (δ q : ℝ) (σ : SgProfile (Fin 2)) : Prop :=
  ∀ i (τ : SgHist (Fin 2) → SgPrice) h, srValue x c δ q (update σ i τ) h i ≤ srValue x c δ q σ h i

/-- **Claim** (Tirole, §6.3.4.2, p. 253). If the market survives each period with probability
`q ∈ (0, 1)`, the game ends in finite time with probability one (the survival probability `qᵗ`
tends to `0` and the ending-date probabilities `qᵗ(1 − q)` sum to `1`), yet everything is as if
the horizon were infinite with discount factor `δ̃ = δq`: expected payoffs equal the supergame
payoffs at `δq`, perfect equilibria coincide, and the trigger strategies at `pᵐ` are a perfect
equilibrium iff `δq ≥ 1/2` (so collusion is enforceable when both `δ` and `q` are high). -/
theorem claim_6_3_r {x : ℝ → ℝ} {pbar δ q : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpbar : 0 ≤ pbar) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hpm : IsSaMonopolyPrice x c pm) (hpc : (c : ℝ) < pm) (hxp : 0 < x pm) :
    Tendsto (fun t : ℕ => q ^ t) atTop (𝓝 0) ∧ ∑' t : ℕ, q ^ t * (1 - q) = 1 ∧
    (∀ σ h i, srValue x c δ q σ h i = sgValue x c (δ * q) σ h i) ∧
    (∀ σ, IsSrPerfect x c δ q σ ↔ IsSgPerfect x c (δ * q) σ) ∧
    (IsSrPerfect x c δ q (sgTrigger (Fin 2) pm c) ↔ 1 / 2 ≤ δ * q) := by
  have hval : ∀ σ h i, srValue x c δ q σ h i = sgValue x c (δ * q) σ h i := fun σ h i => by
    unfold srValue sgValue osValue
    refine tsum_congr fun n => ?_
    rw [mul_pow]
    ring
  have hperf : ∀ σ, IsSrPerfect x c δ q σ ↔ IsSgPerfect x c (δ * q) σ := fun σ => by
    unfold IsSrPerfect
    simp only [hval]
    rfl
  have hdq0 : 0 ≤ δ * q := mul_nonneg hδ0 hq0.le
  have hdq1 : δ * q < 1 := by nlinarith
  refine ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1, ?_, hval, hperf, ?_⟩
  · rw [tsum_mul_right, tsum_geometric_of_lt_one hq0.le hq1]
    exact inv_mul_cancel₀ (by linarith)
  · rw [hperf]
    exact (claim_6_3_c hx c pm hpbar hdq0 hdq1 hpm hpc hxp).1

end TIO.DynamicPriceCompetition

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Secret price cuts (Tirole, §6.7.1, pp. 262-265; Exercises 6.8-6.9, p. 264; Answers p. 274)

**The model (pp. 262-263).** Two firms, perfect substitutes, unit cost `c`; each period demand
is absent with probability `α` and equal to `D(p)` with probability `1 − α`, i.i.d.; in the
high-demand state the stage game is MWG's Bertrand duopoly (`bertrandStage`, prices `p ≥ 0`,
`IsBertrandDemand`), with monopoly price `pᵐ` (`IsSaMonopolyPrice`) and `Πᵐ > 0`. Prices are not
observed; what is public is whether some firm made no profit (a firm that sells nothing cannot
tell low demand from a price cut). The strategies: a collusive phase at `pᵐ` until one firm
makes zero profit, then a punishment phase at `c` for exactly `T ∈ ℕ ∪ {∞}` periods (`ℕ∞`),
then back.

**Values as expected discounted sums.** The phase follows a Markov chain (`spChain`: phase `0`
collusive, phase `k ≥ 1` punishment with `k` periods left; `spChainInf` for `T = ∞`), and
`V⁺`, `V⁻` are the expected present discounted values `∑ δᵗ E[profit_t]` of that chain
(`spMarkovValue`, `spVplus`, `spVminus`, `spPriceVplus`, `spPriceVminus`), via the `t`-step
transition matrices. `sp_bellman` (Bellman equation for any finite Markov reward process) and
`sp_chain_values` give (6.10) `eq_6_10`, (6.11) `eq_6_11`; `eq_6_14` shows the pair solving
(6.10)-(6.11) is unique (closed forms (6.14) `eq_6_14_value`, (6.15) `eq_6_15`).

**Incentives.** `spCollusiveDev` is a firm's payoff from a one-shot deviation in the collusive
phase (its stage profit, then the next phase as triggered by the public zero-profit event),
`spPunishDev` in the punishment phase; `IsSpEquilibrium` = no profitable one-shot deviation in
either phase. `eq_6_12`: no profitable deviation iff (6.12); `eq_6_13`; `eq_6_16`;
`sp_equilibrium_iff`: equilibrium iff (6.16). `claim_6_7_a` (one-shot game: Bertrand),
`claim_6_7_b` (punishment phase), `footnote_6_45` (bang-bang), `claim_6_7_c` (+ strict),
`claim_6_7_d`, `claim_6_7_e` (+ `_none`, `_max`), `claim_6_7_f` (+ `_deterministic`),
`claim_6_7_g` (+ `_finite`, `_boundary`), footnote 46 (`footnote_6_46_values`,
`footnote_6_46_equilibrium_iff`, `footnote_6_46`, `footnote_6_46_optimal`), Exercise 6.8
(`exercise_6_8`, `_some`, `_exceed`, `_two_thirds`, `_T_one`, `_two_periods`, `_instance`).

**Quantity competition (Exercise 6.9).** `θ ∼ μ`, `F = cdf μ`, `Πⁱ(qᵢ, qⱼ) = E[(θP(qᵢ + qⱼ) −
c)qᵢ]` (`spQProfit`), `α(qᵢ, qⱼ) = F(p⁺/P(qᵢ + qⱼ))` (`spQWar`); the same phase chain with
rewards `Π(q⁺)`, `Π(q^c)`. `exercise_6_9_i`, `exercise_6_9_ii` (the constraint is the
first-order condition of the deviation problem), `exercise_6_9_iii_flat`,
`exercise_6_9_iii_temptation` (the ingredients of the hint). `footnote_6_47_instance` (MLRP),
`footnote_6_44_a` (one sealed-bid auction: price `c`), `exercise_6_9_iii_noiseless` (+ `_qm`,
`_instance`: without noise no trigger price sustains `q^m`). Footnote 44's descending clock
(`spClockPay`, `spClock`): `footnote_6_44_b` (exiting at cost weakly dominates, so the
refined outcome is `c`; unrefined, a Nash equilibrium at price `v` exists), `footnote_6_44_c`
(the rotation scheme `spRot` is a subgame-perfect equilibrium of the repeated clock auction at
price `v` for every `δ ∈ [0, 1)`).

Departures (docs/corrections.md): equilibrium is checked by one-shot deviations against the
public phase process (the one-shot deviation principle, §6.7.2.1, is used, not re-proved for
this game with imperfect monitoring); the finitely repeated game in `claim_6_7_a` is proved for
the one-shot game only; Exercise 6.8's "δ must exceed 2/3" holds for finite `T`
(`exercise_6_8_exceed`), while with `T = ∞` the Answer's `δ ≥ 2/3` is exact
(`exercise_6_8_some`, `exercise_6_8_two_thirds`); in Exercise 6.9 (ii) only the necessity of
the first-order condition is proved; (iii)'s "`q⁺ > q^m`" and "`q⁺ → q^m`" are settled in
`GreenPorterLimit` (both false in general; the noiseless limit model is discontinuous,
`exercise_6_9_iii_noiseless_qm`); footnote 44's
one-shot descending auction is competitive only under a weak-dominance refinement, and finitely
many auctions are not formalised.
-/

namespace TIO.DynamicPriceCompetition

open MWG.MarketPower MWG.DynamicGames Function Filter Topology

/-! ### Expected discounted values of a finite Markov chain -/

/-- The expected present discounted value `∑_{t ≥ 0} δᵗ E[r(s_t) | s_0 = j]` of the per-period
reward `r` along the Markov chain with transition matrix `P` started in state `j`: the law of
the state at date `t` is row `j` of `Pᵗ`, so `E[r(s_t) | s_0 = j] = (Pᵗ r)(j)`. -/
noncomputable def spMarkovValue {S : Type*} [Fintype S] [DecidableEq S] (P : Matrix S S ℝ)
    (r : S → ℝ) (δ : ℝ) (j : S) : ℝ :=
  ∑' t : ℕ, δ ^ t * Matrix.mulVec (P ^ t) r j

/-- A stochastic matrix does not increase the sum of absolute values: `|(P v)(j)| ≤ ∑ₖ |v k|`. -/
theorem sp_mulVec_abs_le {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (v : S → ℝ) (j : S) :
    |Matrix.mulVec P v j| ≤ ∑ k, |v k| := by
  simp only [Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_of_nonneg (Matrix.nonneg_of_mem_rowStochastic hP)]
  exact mul_le_of_le_one_left (abs_nonneg _) (Matrix.le_one_of_mem_rowStochastic hP)

/-- The discounted series defining `spMarkovValue` converges for `|δ| < 1`. -/
theorem sp_summable {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (r : S → ℝ) {δ : ℝ} (hδ : |δ| < 1) (j : S) :
    Summable fun t : ℕ => δ ^ t * Matrix.mulVec (P ^ t) r j := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (abs_nonneg _) hδ).mul_left (∑ k, |r k|)) ?_
  intro t
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (sp_mulVec_abs_le (pow_mem hP t) r j)
    (pow_nonneg (abs_nonneg _) _)

/-- **The Bellman equation** of a Markov reward process: `V(j) = r(j) + δ ∑ₖ P(j,k) V(k)`. -/
theorem sp_bellman {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (r : S → ℝ) {δ : ℝ} (hδ : |δ| < 1) (j : S) :
    spMarkovValue P r δ j = r j + δ * ∑ k, P j k * spMarkovValue P r δ k := by
  unfold spMarkovValue
  rw [(sp_summable hP r hδ j).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, Matrix.one_mulVec]
  congr 1
  have h : ∀ t : ℕ, δ ^ (t + 1) * Matrix.mulVec (P ^ (t + 1)) r j =
      δ * ∑ k, P j k * (δ ^ t * Matrix.mulVec (P ^ t) r k) := by
    intro t
    rw [pow_succ' δ, pow_succ' P, ← Matrix.mulVec_mulVec]
    change δ * δ ^ t * (∑ k, P j k * Matrix.mulVec (P ^ t) r k) = _
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [h]
  rw [tsum_mul_left, Summable.tsum_finsetSum fun k _ =>
    (sp_summable hP r hδ k).mul_left (P j k)]
  simp_rw [tsum_mul_left]


/-! ### The phase process of the Green–Porter strategies (p. 263, footnote 46) -/

/-- The phase process of the collusive/punishment strategies, with a (possibly randomised)
punishment length. Phases are `Fin (N + 1)`: `0` is the collusive phase and `k ≥ 1` the
punishment phase with `k` periods left. From the collusive phase, high demand (probability
`1 − α`) keeps the game in the collusive phase; low demand (probability `α`) starts a
punishment of length `k` with probability `w k` (length `0`: back to the collusive phase at
once; footnote 46 randomises the length). A punishment phase counts down. -/
noncomputable def spChain (N : ℕ) (α : ℝ) (w : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun j k => if j = 0 then (if k = 0 then 1 - α else 0) + α * w k
    else if (k : ℕ) + 1 = j then 1 else 0

/-- The per-period expected reward: `a` in the collusive phase, `b` in a punishment phase. -/
def spReward {N : ℕ} (a b : ℝ) : Fin (N + 1) → ℝ := fun j => if j = 0 then a else b

/-- The phase process with an infinite punishment (`T = ∞`): phase `0` collusive, phase `1` the
absorbing punishment phase. -/
noncomputable def spChainInf (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 - α, α; 0, 1]

/-- The phase process is a Markov chain: its transition matrix is stochastic. -/
theorem spChain_mem {N : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {w : Fin (N + 1) → ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) :
    spChain N α w ∈ Matrix.rowStochastic ℝ (Fin (N + 1)) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun j k => ?_, fun j => ?_⟩
  · have := mul_nonneg hα0 (hw0 k)
    unfold spChain
    split_ifs <;> linarith
  · unfold spChain
    split_ifs with hj
    · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.mul_sum, hw1]
      simp
    · have hj' : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
      rw [Finset.sum_eq_single (⟨(j : ℕ) - 1, by omega⟩ : Fin (N + 1))]
      · simp only [ite_eq_left_iff]
        omega
      · intro b _ hb
        have : (b : ℕ) + 1 ≠ j := fun h => hb (Fin.ext (by simp only; omega))
        simp [this]
      · simp

/-- The infinite-punishment phase process is a Markov chain. -/
theorem spChainInf_mem {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    spChainInf α ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun j k => ?_, fun j => ?_⟩
  · fin_cases j <;> fin_cases k <;> simp [spChainInf] <;> linarith
  · fin_cases j <;> simp [spChainInf, Fin.sum_univ_two]

/-- In a punishment phase with `k + 1` periods left the value is the punishment reward plus the
discounted value of the phase with `k` periods left. -/
theorem sp_chain_down {N : ℕ} {α δ a b : ℝ} {w : Fin (N + 1) → ℝ}
    (hP : spChain N α w ∈ Matrix.rowStochastic ℝ (Fin (N + 1))) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (k : ℕ) (hk : k + 1 ≤ N) :
    spMarkovValue (spChain N α w) (spReward a b) δ ⟨k + 1, by omega⟩ =
      b + δ * spMarkovValue (spChain N α w) (spReward a b) δ ⟨k, by omega⟩ := by
  rw [sp_bellman hP _ (abs_lt.2 ⟨by linarith, hδ1⟩)]
  have h0 : (⟨k + 1, by omega⟩ : Fin (N + 1)) ≠ 0 := fun h => by
    simpa using congrArg Fin.val h
  have hr : spReward (N := N) a b ⟨k + 1, by omega⟩ = b := by simp [spReward, h0]
  have hs : ∑ j, spChain N α w ⟨k + 1, by omega⟩ j *
      spMarkovValue (spChain N α w) (spReward a b) δ j =
      spMarkovValue (spChain N α w) (spReward a b) δ ⟨k, by omega⟩ := by
    rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin (N + 1))]
    · simp [spChain, h0]
    · intro j _ hj
      have : (j : ℕ) ≠ k := fun h => hj (Fin.ext (by simp only; omega))
      simp [spChain, h0, this]
    · simp
  rw [hr, hs]

/-- The value with `k` punishment periods left: `b(1 + δ + ⋯ + δ^{k−1}) + δ^k V(0)`. -/
theorem sp_chain_count {N : ℕ} {α δ a b : ℝ} {w : Fin (N + 1) → ℝ}
    (hP : spChain N α w ∈ Matrix.rowStochastic ℝ (Fin (N + 1))) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (k : ℕ) (hk : k ≤ N) :
    spMarkovValue (spChain N α w) (spReward a b) δ ⟨k, by omega⟩ =
      b * ∑ i ∈ Finset.range k, δ ^ i +
        δ ^ k * spMarkovValue (spChain N α w) (spReward a b) δ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hg : ∑ i ∈ Finset.range k, δ ^ (i + 1) = δ * ∑ i ∈ Finset.range k, δ ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => pow_succ' δ i
    rw [sp_chain_down hP hδ0 hδ1 k hk, ih (by omega), Finset.sum_range_succ', hg]
    ring

/-- The collusive-phase Bellman equation: `V(0) = a + δ((1 − α)V(0) + α ∑ₖ w_k V(k))`. -/
theorem sp_chain_zero {N : ℕ} {α δ a b : ℝ} {w : Fin (N + 1) → ℝ}
    (hP : spChain N α w ∈ Matrix.rowStochastic ℝ (Fin (N + 1))) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    spMarkovValue (spChain N α w) (spReward a b) δ 0 =
      a + δ * ((1 - α) * spMarkovValue (spChain N α w) (spReward a b) δ 0 +
        α * ∑ k, w k * spMarkovValue (spChain N α w) (spReward a b) δ k) := by
  conv_lhs => rw [sp_bellman hP _ (abs_lt.2 ⟨by linarith, hδ1⟩)]
  have hr : spReward (N := N) a b 0 = a := by simp [spReward]
  rw [hr]
  congr 2
  simp only [spChain, ↓reduceIte, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, mul_assoc, ← Finset.mul_sum]


/-- **The values of the phase process.** With `d = ∑ₖ w_k δᵏ` (the expected discount factor
of the punishment length), the value at the start of the punishment phase
`V⁻ = ∑ₖ w_k V(k)` and the collusive value `V⁺ = V(0)` satisfy `V⁻ = b(1 − d)/(1 − δ) + dV⁺`
and `V⁺ = a + δ((1 − α)V⁺ + αV⁻)`. -/
theorem sp_chain_values {N : ℕ} {α δ a b : ℝ} {w : Fin (N + 1) → ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ∑ k, w k * spMarkovValue (spChain N α w) (spReward a b) δ k =
        b * (1 - ∑ k, w k * δ ^ (k : ℕ)) / (1 - δ) +
          (∑ k, w k * δ ^ (k : ℕ)) * spMarkovValue (spChain N α w) (spReward a b) δ 0 ∧
      spMarkovValue (spChain N α w) (spReward a b) δ 0 =
        a + δ * ((1 - α) * spMarkovValue (spChain N α w) (spReward a b) δ 0 +
          α * ∑ k, w k * spMarkovValue (spChain N α w) (spReward a b) δ k) := by
  have hP := spChain_mem hα0 hα1 hw0 hw1
  refine ⟨?_, sp_chain_zero hP hδ0 hδ1⟩
  set V0 := spMarkovValue (spChain N α w) (spReward a b) δ 0 with hV0
  have hd : (1 - δ) ≠ 0 := ne_of_gt (by linarith)
  have hk : ∀ k : Fin (N + 1), w k * spMarkovValue (spChain N α w) (spReward a b) δ k =
      b / (1 - δ) * w k - b / (1 - δ) * (w k * δ ^ (k : ℕ)) + w k * δ ^ (k : ℕ) * V0 := by
    intro k
    have := sp_chain_count (a := a) (b := b) hP hδ0 hδ1 k (by omega)
    rw [geom_sum_eq (by linarith : δ ≠ 1)] at this
    simp only [Fin.eta] at this
    rw [this]
    have hd' : δ - 1 ≠ 0 := ne_of_lt (by linarith)
    field_simp
    ring
  simp_rw [hk]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_mul, hw1]
  field_simp

/-- `δ^T` for a punishment length `T ∈ ℕ ∪ {∞}` (`ℕ∞`), with `δ^∞ = 0` (the limit of `δ^T`
for `0 ≤ δ < 1`). -/
noncomputable def spPow (δ : ℝ) (T : ℕ∞) : ℝ :=
  ENat.recTopCoe (C := fun _ => ℝ) 0 (fun n => δ ^ n) T

@[simp] theorem spPow_top (δ : ℝ) : spPow δ ⊤ = 0 := rfl

@[simp] theorem spPow_natCast (δ : ℝ) (n : ℕ) : spPow δ n = δ ^ n := rfl

/-- `V⁺`: the expected present discounted value of a firm's profit at a date at which the game
is in the collusive phase, when the punishment lasts `T ∈ ℕ ∪ {∞}` periods and the per-period
expected profit is `a` in the collusive and `b` in the punishment phase. -/
noncomputable def spVplus (α δ a b : ℝ) (T : ℕ∞) : ℝ :=
  ENat.recTopCoe (C := fun _ => ℝ) (spMarkovValue (spChainInf α) (spReward a b) δ 0)
    (fun n => spMarkovValue (spChain n α (Pi.single (Fin.last n) 1)) (spReward a b) δ 0) T

/-- `V⁻`: the expected present discounted value at a date at which the punishment phase
starts (`T` periods of punishment left). -/
noncomputable def spVminus (α δ a b : ℝ) (T : ℕ∞) : ℝ :=
  ENat.recTopCoe (C := fun _ => ℝ) (spMarkovValue (spChainInf α) (spReward a b) δ 1)
    (fun n => spMarkovValue (spChain n α (Pi.single (Fin.last n) 1)) (spReward a b) δ
      (Fin.last n)) T

/-- **The value equations** for `T ∈ ℕ ∪ {∞}`: `V⁻ = b(1 − δ^T)/(1 − δ) + δ^T V⁺` and
`V⁺ = a + δ((1 − α)V⁺ + αV⁻)`. -/
theorem sp_values {α δ a b : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (T : ℕ∞) :
    spVminus α δ a b T = b * (1 - spPow δ T) / (1 - δ) + spPow δ T * spVplus α δ a b T ∧
      spVplus α δ a b T = a + δ * ((1 - α) * spVplus α δ a b T + α * spVminus α δ a b T) := by
  induction T using ENat.recTopCoe with
  | top =>
    have hP := spChainInf_mem hα0 hα1
    have hδ : |δ| < 1 := abs_lt.2 ⟨by linarith, hδ1⟩
    simp only [spVminus, spVplus, ENat.recTopCoe_top, spPow_top, sub_zero, mul_one, zero_mul,
      add_zero]
    have h1 := sp_bellman hP (spReward (N := 1) a b) hδ 1
    have h0 := sp_bellman hP (spReward (N := 1) a b) hδ 0
    set V := spMarkovValue (spChainInf α) (spReward (N := 1) a b) δ with hV
    simp only [Fin.sum_univ_two, spChainInf, spReward] at h1 h0
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val', ↓reduceIte,
      one_ne_zero, zero_mul, one_mul, zero_add] at h1 h0
    have hd : (1 - δ) ≠ 0 := ne_of_gt (by linarith)
    refine ⟨?_, h0⟩
    field_simp
    linarith
  | coe n =>
    have hw0 : ∀ k, 0 ≤ (Pi.single (Fin.last n) (1 : ℝ) : Fin (n + 1) → ℝ) k := by
      intro k
      rw [Pi.single_apply]
      split_ifs <;> norm_num
    have hw1 : ∑ k, (Pi.single (Fin.last n) (1 : ℝ) : Fin (n + 1) → ℝ) k = 1 := by simp
    obtain ⟨h1, h2⟩ := sp_chain_values (a := a) (b := b) hα0 hα1 hw0 hw1 hδ0 hδ1
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Fin.val_last] at h1 h2
    simp only [spVminus, spVplus, ENat.recTopCoe_natCast, spPow_natCast]
    exact ⟨h1, h2⟩


theorem spPow_nonneg {δ : ℝ} (hδ0 : 0 ≤ δ) (T : ℕ∞) : 0 ≤ spPow δ T := by
  induction T using ENat.recTopCoe with
  | top => simp
  | coe n => simpa using pow_nonneg hδ0 n

theorem spPow_le_one {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (T : ℕ∞) : spPow δ T ≤ 1 := by
  induction T using ENat.recTopCoe with
  | top => simp
  | coe n => simpa using pow_le_one₀ hδ0 hδ1

/-- `δ^T` is nonincreasing in `T ∈ ℕ ∪ {∞}`. -/
theorem spPow_anti {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {T T' : ℕ∞} (h : T ≤ T') :
    spPow δ T' ≤ spPow δ T := by
  induction T' using ENat.recTopCoe with
  | top => simpa using spPow_nonneg hδ0 T
  | coe m =>
    induction T using ENat.recTopCoe with
    | top => simp at h
    | coe n =>
      simp only [spPow_natCast]
      exact pow_le_pow_of_le_one hδ0 hδ1 (by exact_mod_cast h)

/-- `δ^T` is strictly decreasing in `T ∈ ℕ ∪ {∞}` for `0 < δ < 1`. -/
theorem spPow_strictAnti {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {T T' : ℕ∞} (h : T < T') :
    spPow δ T' < spPow δ T := by
  induction T' using ENat.recTopCoe with
  | top =>
    induction T using ENat.recTopCoe with
    | top => simp at h
    | coe n => simpa using pow_pos hδ0 n
  | coe m =>
    induction T using ENat.recTopCoe with
    | top => simp at h
    | coe n =>
      simp only [spPow_natCast]
      exact pow_lt_pow_right_of_lt_one₀ hδ0 hδ1 (by exact_mod_cast h)

/-- The common denominator `1 − (1 − α)δ − αδ^{T+1}` of (6.14)-(6.15) (with `δ^{T+1}` written
`δ · δ^T`, so that `δ^{∞+1} = 0`). -/
noncomputable def spDen (α δ : ℝ) (T : ℕ∞) : ℝ := 1 - (1 - α) * δ - α * (δ * spPow δ T)

theorem spDen_pos {α δ : ℝ} (hα0 : 0 ≤ α) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (T : ℕ∞) : 0 < spDen α δ T := by
  unfold spDen
  have h1 := spPow_le_one hδ0 hδ1.le T
  have h2 : α * (δ * spPow δ T) ≤ α * δ :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hδ0 h1) hα0
  nlinarith

/-! ### §6.7.1.1 The price game: values (6.10)-(6.11), (6.14)-(6.15) (p. 263) -/

/-- `V⁺` of the price game (p. 263): in the collusive phase both firms charge `pᵐ`, each
earning `Πᵐ/2` with probability `1 − α` (high demand) and nothing otherwise, so the expected
per-period profit is `(1 − α)Πᵐ/2`; profits are zero in the punishment phase. Here `prof` is
the industry profit `Πᵐ` at the collusive price. -/
noncomputable def spPriceVplus (α δ prof : ℝ) (T : ℕ∞) : ℝ :=
  spVplus α δ ((1 - α) * (prof / 2)) 0 T

/-- `V⁻` of the price game: the value at the start of the punishment phase. -/
noncomputable def spPriceVminus (α δ prof : ℝ) (T : ℕ∞) : ℝ :=
  spVminus α δ ((1 - α) * (prof / 2)) 0 T

/-- **Equation (6.10)** (Tirole, §6.7.1.1, p. 263). The collusive value satisfies
`V⁺ = (1 − α)(Πᵐ/2 + δV⁺) + α(δV⁻)` (for every `T ∈ ℕ ∪ {∞}`; `0 ≤ α ≤ 1`, `0 ≤ δ < 1`). -/
theorem eq_6_10 {α δ : ℝ} (prof : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (T : ℕ∞) :
    spPriceVplus α δ prof T = (1 - α) * (prof / 2 + δ * spPriceVplus α δ prof T) +
      α * (δ * spPriceVminus α δ prof T) := by
  have := (sp_values (a := (1 - α) * (prof / 2)) (b := 0) hα0 hα1 hδ0 hδ1 T).2
  unfold spPriceVplus spPriceVminus
  linear_combination this

/-- **Equation (6.11)** (Tirole, §6.7.1.1, p. 263). `V⁻ = δ^T V⁺`: `T` periods of zero profit,
then the collusive phase (`δ^∞ = 0`: `V⁻ = 0` for `T = ∞`). -/
theorem eq_6_11 {α δ : ℝ} (prof : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (T : ℕ∞) : spPriceVminus α δ prof T = spPow δ T * spPriceVplus α δ prof T := by
  have := (sp_values (a := (1 - α) * (prof / 2)) (b := 0) hα0 hα1 hδ0 hδ1 T).1
  unfold spPriceVplus spPriceVminus
  rw [this]
  ring

/-- **Equation (6.14)** (Tirole, §6.7.1.1, p. 263). Any `(V⁺, V⁻)` solving (6.10)-(6.11) has
`V⁺ = ((1 − α)Πᵐ/2)/(1 − (1 − α)δ − αδ^{T+1})` and `V⁻ = δ^T V⁺`; in particular (6.10)-(6.11)
characterise the expected discounted values `spPriceVplus`, `spPriceVminus`. -/
theorem eq_6_14 {α δ : ℝ} (prof : ℝ) (hα0 : 0 ≤ α) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (T : ℕ∞) (Vp Vm : ℝ) :
    (Vp = (1 - α) * (prof / 2 + δ * Vp) + α * (δ * Vm) ∧ Vm = spPow δ T * Vp) ↔
      Vp = (1 - α) * (prof / 2) / spDen α δ T ∧ Vm = spPow δ T * Vp := by
  have hD := spDen_pos hα0 hδ0 hδ1 T
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rw [eq_div_iff hD.ne', spDen]
    rw [h2] at h1
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rw [h2]
    rw [eq_div_iff hD.ne', spDen] at h1
    linarith

/-- The closed form (6.14) for the Markov values. -/
theorem eq_6_14_value {α δ : ℝ} (prof : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (T : ℕ∞) :
    spPriceVplus α δ prof T = (1 - α) * (prof / 2) / spDen α δ T :=
  ((eq_6_14 prof hα0 hδ0 hδ1 T _ _).1
    ⟨eq_6_10 prof hα0 hα1 hδ0 hδ1 T, eq_6_11 prof hα0 hα1 hδ0 hδ1 T⟩).1

/-- **Equation (6.15)** (Tirole, §6.7.1.1, p. 263).
`V⁻ = ((1 − α)δ^T Πᵐ/2)/(1 − (1 − α)δ − αδ^{T+1})`. -/
theorem eq_6_15 {α δ : ℝ} (prof : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (T : ℕ∞) :
    spPriceVminus α δ prof T = (1 - α) * spPow δ T * (prof / 2) / spDen α δ T := by
  rw [eq_6_11 prof hα0 hα1 hδ0 hδ1 T, eq_6_14_value prof hα0 hα1 hδ0 hδ1 T]
  ring

/-- The incentive constraint (6.12) on a pair `(V⁺, V⁻)`:
`V⁺ ≥ (1 − α)(Πᵐ + δV⁻) + α(δV⁻)`. -/
def SpIC (α δ prof Vp Vm : ℝ) : Prop := (1 - α) * (prof + δ * Vm) + α * (δ * Vm) ≤ Vp

/-- **Equation (6.13)** (Tirole, §6.7.1.1, p. 263). Given (6.10) and `α < 1`, the incentive
constraint (6.12) is equivalent to `δ(V⁺ − V⁻) ≥ Πᵐ/2`. -/
theorem eq_6_13 {α δ prof Vp Vm : ℝ} (hα1 : α < 1)
    (h610 : Vp = (1 - α) * (prof / 2 + δ * Vp) + α * (δ * Vm)) :
    SpIC α δ prof Vp Vm ↔ prof / 2 ≤ δ * (Vp - Vm) := by
  unfold SpIC
  have h1 : 0 < 1 - α := by linarith
  constructor
  · intro h
    have : (1 - α) * (prof / 2) ≤ (1 - α) * (δ * (Vp - Vm)) := by nlinarith
    exact le_of_mul_le_mul_left this h1
  · intro h
    nlinarith

/-- (6.13) needs `α < 1`: for `α = 1` (never any demand) (6.10) gives `V⁺ = δV⁻`, (6.12) holds,
but `δ(V⁺ − V⁻) ≥ Πᵐ/2` fails for `Πᵐ > 0`, `V⁺ = V⁻ = 0`. -/
theorem eq_6_13_alpha_one : (0 : ℝ) = (1 - 1) * (1 / 2 + (1 / 2) * 0) + 1 * ((1 / 2) * 0) ∧
    SpIC 1 (1 / 2) 1 0 0 ∧ ¬ (1 : ℝ) / 2 ≤ 1 / 2 * (0 - 0) := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  unfold SpIC
  norm_num

/-- (6.16) for a general punishment discount `d ∈ [0, 1]` (`V⁻ = dV⁺`, e.g. `d = δ^T`, or the
expected `δ^T` of a randomised length, footnote 46): with
`V⁺ = ((1 − α)Πᵐ/2)/(1 − (1 − α)δ − αδd)`, (6.12) holds iff `1 ≤ 2(1 − α)δ + (2α − 1)δd`. -/
theorem sp_ic_iff_d {α δ prof d : ℝ} (hprof : 0 < prof) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hd1 : d ≤ 1) :
    SpIC α δ prof ((1 - α) * (prof / 2) / (1 - (1 - α) * δ - α * (δ * d)))
        (d * ((1 - α) * (prof / 2) / (1 - (1 - α) * δ - α * (δ * d)))) ↔
      1 ≤ 2 * (1 - α) * δ + (2 * α - 1) * (δ * d) := by
  have hD : 0 < 1 - (1 - α) * δ - α * (δ * d) := by
    have : α * (δ * d) ≤ α * δ :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hδ0 hd1) hα0
    nlinarith
  set D := 1 - (1 - α) * δ - α * (δ * d) with hDdef
  have h610 : (1 - α) * (prof / 2) / D = (1 - α) * (prof / 2 + δ * ((1 - α) * (prof / 2) / D)) +
      α * (δ * (d * ((1 - α) * (prof / 2) / D))) := by
    field_simp
    rw [hDdef]
    ring
  rw [eq_6_13 hα1 h610]
  have e : δ * ((1 - α) * (prof / 2) / D - d * ((1 - α) * (prof / 2) / D)) =
      prof / 2 * ((1 - α) * δ * (1 - d) / D) := by
    field_simp
  rw [e]
  have hp : 0 < prof / 2 := by linarith
  rw [le_mul_iff_one_le_right hp, one_le_div hD, hDdef]
  constructor <;> intro h <;> nlinarith

/-- **Equation (6.16)** (Tirole, §6.7.1.1, p. 263). For the values (6.14)-(6.15), with
`Πᵐ > 0`, `0 ≤ α < 1`, `0 ≤ δ < 1`, the incentive constraint (6.12) (equivalently (6.13)) holds
iff `1 ≤ 2(1 − α)δ + (2α − 1)δ^{T+1}`. -/
theorem eq_6_16 {α δ prof : ℝ} (hprof : 0 < prof) (hα0 : 0 ≤ α) (hα1 : α < 1) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (T : ℕ∞) :
    SpIC α δ prof (spPriceVplus α δ prof T) (spPriceVminus α δ prof T) ↔
      1 ≤ 2 * (1 - α) * δ + (2 * α - 1) * (δ * spPow δ T) := by
  rw [eq_6_11 prof hα0 hα1.le hδ0 hδ1 T, eq_6_14_value prof hα0 hα1.le hδ0 hδ1 T, spDen]
  exact sp_ic_iff_d hprof hα0 hα1 hδ0 hδ1 (spPow_le_one hδ0 hδ1.le T)

/-! ### §6.7.1.1 The price game: strategies and incentives (pp. 262-263) -/

/-- **Claim** (Tirole, §6.7.1.1, p. 263). In the nonrepeated game both firms charge `c`: with
expected profits `(1 − α)Πⁱ(p₁, p₂)` (high demand with probability `1 − α < 1`, no demand
otherwise), the unique Nash equilibrium is the Bertrand outcome `p₁ = p₂ = c` (MWG's
`bertrandStage_nash_iff`; `c > 0`, `D(c) > 0`). -/
theorem claim_6_7_a {x : ℝ → ℝ} {pbar α : ℝ} (hx : IsBertrandDemand x pbar) (c : SgPrice)
    (hc : 0 < (c : ℝ)) (hxc : 0 < x c) (hα1 : α < 1) (q : Fin 2 → SgPrice) :
    IsStageNash (fun j p => (1 - α) * bertrandStage x c j p) q ↔ q = constPrice (Fin 2) c := by
  rw [← bertrandStage_nash_iff hx c hc hxc q]
  have h1 : 0 < 1 - α := by linarith
  exact forall_congr' fun j => forall_congr' fun a => mul_le_mul_iff_right₀ h1

/-- The rival of a firm undercutting the common price `p` sells nothing. -/
theorem sp_stage_rival (x : ℝ → ℝ) (c p a : SgPrice) {i j : Fin 2} (hij : j ≠ i)
    (h : (a : ℝ) < p) : bertrandStage x c j (update (constPrice (Fin 2) p) i a) = 0 := by
  unfold bertrandStage
  exact duopoly_profit_gt x c _ (j := j) (k := i)
    (by simpa [update_of_ne hij, constPrice] using h)

open Classical in
/-- The phase after a high-demand date of the collusive phase with prices `p`: the game stays
in the collusive phase (value `V⁺`) iff both firms make a positive profit; if one firm makes no
profit — publicly known (p. 262), even though prices are not observed — the punishment phase
starts (value `V⁻`). -/
noncomputable def spContinuation (x : ℝ → ℝ) (c : SgPrice) (Vp Vm : ℝ)
    (p : Fin 2 → SgPrice) : ℝ :=
  if ∀ j, 0 < bertrandStage x c j p then Vp else Vm

/-- Firm `i`'s expected payoff at a date of the collusive phase when it charges `a`, its rival
charges the collusive price `p`, and both follow the strategies from the next date on (a
one-shot deviation): with probability `1 − α` demand is high, firm `i` earns its Bertrand
profit and the next phase is determined by `spContinuation`; with probability `α` there is no
demand, nobody sells, and the punishment phase starts. -/
noncomputable def spCollusiveDev (x : ℝ → ℝ) (c p : SgPrice) (α δ Vp Vm : ℝ) (i : Fin 2)
    (a : SgPrice) : ℝ :=
  (1 - α) * (bertrandStage x c i (update (constPrice (Fin 2) p) i a) +
    δ * spContinuation x c Vp Vm (update (constPrice (Fin 2) p) i a)) + α * (δ * Vm)

/-- Firm `i`'s expected payoff at a date of the punishment phase when it charges `a` and its
rival charges `c`; the continuation value `W` does not depend on current prices (the
punishment lasts exactly `T` periods whatever happens). -/
noncomputable def spPunishDev (x : ℝ → ℝ) (c : SgPrice) (α δ W : ℝ) (i : Fin 2)
    (a : SgPrice) : ℝ :=
  (1 - α) * bertrandStage x c i (update (constPrice (Fin 2) c) i a) + δ * W

/-- No profitable one-shot deviation in either phase, given the continuation values `V⁺`, `V⁻`
(collusive price `p`). -/
def IsSpOneShot (x : ℝ → ℝ) (c p : SgPrice) (α δ Vp Vm : ℝ) : Prop :=
  (∀ i a, spCollusiveDev x c p α δ Vp Vm i a ≤ spCollusiveDev x c p α δ Vp Vm i p) ∧
    ∀ i a W, spPunishDev x c α δ W i a ≤ spPunishDev x c α δ W i c

/-- The collusive/punishment strategies with collusive price `p` and punishment length
`T ∈ ℕ ∪ {∞}` form an equilibrium (p. 263): no profitable one-shot deviation at the values
`V⁺ = spPriceVplus`, `V⁻ = spPriceVminus`. -/
def IsSpEquilibrium (x : ℝ → ℝ) (c p : SgPrice) (α δ : ℝ) (T : ℕ∞) : Prop :=
  IsSpOneShot x c p α δ (spPriceVplus α δ (saIndustryProfit x c p) T)
    (spPriceVminus α δ (saIndustryProfit x c p) T)

/-- **Claim** (Tirole, §6.7.1.1, p. 263). The strategies are always optimal in the punishment
phase: the rival charges `c` whatever happens, so a firm cannot improve on `c` (`α ≤ 1`). -/
theorem claim_6_7_b {x : ℝ → ℝ} {pbar α δ : ℝ} (hx : IsBertrandDemand x pbar) (c : SgPrice)
    (hα1 : α ≤ 1) (i : Fin 2) (a : SgPrice) (W : ℝ) :
    spPunishDev x c α δ W i a ≤ spPunishDev x c α δ W i c := by
  unfold spPunishDev
  rw [show update (constPrice (Fin 2) c) i c = constPrice (Fin 2) c from update_eq_self i _]
  have h := bertrandStage_nash (ι := Fin 2) hx c (by simp) i a
  have h1 : 0 ≤ 1 - α := by linarith
  have := mul_le_mul_of_nonneg_left h h1
  linarith

/-- Staying at the collusive price: the payoff is `(1 − α)(Π(p)/2 + δV⁺) + α(δV⁻)`. -/
theorem sp_dev_stay (x : ℝ → ℝ) (c p : SgPrice) (hp : 0 < saIndustryProfit x c p)
    (α δ Vp Vm : ℝ) (i : Fin 2) :
    spCollusiveDev x c p α δ Vp Vm i p =
      (1 - α) * (saIndustryProfit x c p / 2 + δ * Vp) + α * (δ * Vm) := by
  unfold spCollusiveDev spContinuation
  have hu : update (constPrice (Fin 2) p) i p = constPrice (Fin 2) p := update_eq_self i _
  have hs : ∀ j, bertrandStage x c j (constPrice (Fin 2) p) = saIndustryProfit x c p / 2 :=
    fun j => sg_stage_const x c p j
  have h2 : ∀ j : Fin 2, (0 : ℝ) < saIndustryProfit x c p / 2 := fun _ => by linarith
  simp only [hu, hs]
  split_ifs
  rfl

/-- Undercutting the collusive price to `a < p`: the payoff is `(1 − α)(Π(a) + δV⁻) + α(δV⁻)`
(the rival sells nothing, which triggers the punishment). -/
theorem sp_dev_under (x : ℝ → ℝ) (c p a : SgPrice) (h : (a : ℝ) < p) (α δ Vp Vm : ℝ)
    (i : Fin 2) :
    spCollusiveDev x c p α δ Vp Vm i a =
      (1 - α) * (saIndustryProfit x c a + δ * Vm) + α * (δ * Vm) := by
  unfold spCollusiveDev spContinuation
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by simp : 1 < Fintype.card (Fin 2)) i
  have hz := sp_stage_rival x c p a hj h
  have hn : ¬ ∀ k, 0 < bertrandStage x c k (update (constPrice (Fin 2) p) i a) :=
    fun hall => by have := hall j; linarith
  rw [sg_stage_undercut x c p a i h]
  simp [hn]

/-- Pricing above the collusive price: no sales, punishment. -/
theorem sp_dev_over (x : ℝ → ℝ) (c p a : SgPrice) (h : (p : ℝ) < a) (α δ Vp Vm : ℝ)
    (i : Fin 2) :
    spCollusiveDev x c p α δ Vp Vm i a = (1 - α) * (0 + δ * Vm) + α * (δ * Vm) := by
  unfold spCollusiveDev spContinuation
  have hz : bertrandStage x c i (update (constPrice (Fin 2) p) i a) = 0 :=
    (bertrandStage_update (x := x) (c := c) p a i (by simp)).2.1 h
  have hn : ¬ ∀ k, 0 < bertrandStage x c k (update (constPrice (Fin 2) p) i a) :=
    fun hall => by have := hall i; linarith
  rw [hz]
  simp [hn]

/-- A collusive price with positive industry profit exceeds `c ≥ 0`, so it is positive. -/
theorem sp_price_pos {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar) (c p : SgPrice)
    (hp : 0 < saIndustryProfit x c p) : (c : ℝ) < p ∧ (0 : ℝ) < p := by
  unfold saIndustryProfit at hp
  have hxp := hx.nonneg p
  have : (c : ℝ) < p := by
    by_contra h
    have h' := not_lt.mp h
    nlinarith
  exact ⟨this, lt_of_le_of_lt c.2 this⟩

/-- Necessity of the incentive constraint: if no undercutting of the collusive price `p` is
profitable, then `(1 − α)(Π(p) + δV⁻) + α(δV⁻)` is at most the payoff of staying (the
deviation payoff tends to it as `a ↑ p`; `D` continuous). -/
theorem sp_ic_necessary {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar) (c p : SgPrice)
    (hp : 0 < saIndustryProfit x c p) {α δ Vp Vm : ℝ} (i : Fin 2)
    (h : ∀ a, spCollusiveDev x c p α δ Vp Vm i a ≤ spCollusiveDev x c p α δ Vp Vm i p) :
    (1 - α) * (saIndustryProfit x c p + δ * Vm) + α * (δ * Vm) ≤
      spCollusiveDev x c p α δ Vp Vm i p := by
  obtain ⟨_, hp0⟩ := sp_price_pos hx c p hp
  have hg : Continuous fun a : ℝ => (1 - α) * (saIndustryProfit x c a + δ * Vm) + α * (δ * Vm) := by
    unfold saIndustryProfit
    have := hx.cont
    fun_prop
  have ht : Tendsto (fun a : ℝ => (1 - α) * (saIndustryProfit x c a + δ * Vm) + α * (δ * Vm))
      (𝓝[<] (p : ℝ)) (𝓝 ((1 - α) * (saIndustryProfit x c p + δ * Vm) + α * (δ * Vm))) :=
    (hg.tendsto (p : ℝ)).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT hp0] with a ha
  have := h ⟨a, ha.1.le⟩
  rwa [sp_dev_under x c p ⟨a, ha.1.le⟩ ha.2] at this

/-- **Equation (6.12)** (Tirole, §6.7.1.1, p. 263). Given (6.10), no one-shot deviation from the
collusive phase at the monopoly price `pᵐ` (`Πᵐ > 0`) is profitable iff
`V⁺ ≥ (1 − α)(Πᵐ + δV⁻) + α(δV⁻)`: undercutting earns at most (and, as the undercut shrinks,
approaches) `Πᵐ` and triggers the punishment, pricing higher earns nothing and triggers it too;
with low demand nothing changes. -/
theorem eq_6_12 {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpm : IsSaMonopolyPrice x c pm) (hprofm : 0 < saIndustryProfit x c pm) {α δ Vp Vm : ℝ}
    (hα1 : α ≤ 1)
    (h610 : Vp = (1 - α) * (saIndustryProfit x c pm / 2 + δ * Vp) + α * (δ * Vm)) (i : Fin 2) :
    (∀ a, spCollusiveDev x c pm α δ Vp Vm i a ≤ spCollusiveDev x c pm α δ Vp Vm i pm) ↔
      SpIC α δ (saIndustryProfit x c pm) Vp Vm := by
  have hstay := sp_dev_stay x c pm hprofm α δ Vp Vm i
  rw [← h610] at hstay
  unfold SpIC
  constructor
  · intro h
    have := sp_ic_necessary hx c pm hprofm i h
    rwa [hstay] at this
  · intro h a
    rw [hstay]
    have h1 : 0 ≤ 1 - α := by linarith
    rcases lt_trichotomy (a : ℝ) pm with ha | ha | ha
    · rw [sp_dev_under x c pm a ha]
      have := mul_le_mul_of_nonneg_left (hpm a) h1
      nlinarith
    · have : a = pm := Subtype.ext ha
      rw [this, hstay]
    · rw [sp_dev_over x c pm a ha]
      have := mul_nonneg h1 hprofm.le
      nlinarith

/-- **Claim** (Tirole, §6.7.1.1, pp. 263-264). The collusive/punishment strategies at `pᵐ` with
punishment length `T ∈ ℕ ∪ {∞}` are an equilibrium iff (6.16)
`1 ≤ 2(1 − α)δ + (2α − 1)δ^{T+1}` (`Πᵐ > 0`, `0 ≤ α < 1`, `0 ≤ δ < 1`). -/
theorem sp_equilibrium_iff {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpm : IsSaMonopolyPrice x c pm) (hprofm : 0 < saIndustryProfit x c pm) {α δ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (T : ℕ∞) :
    IsSpEquilibrium x c pm α δ T ↔ 1 ≤ 2 * (1 - α) * δ + (2 * α - 1) * (δ * spPow δ T) := by
  rw [← eq_6_16 hprofm hα0 hα1 hδ0 hδ1 T]
  have h610 := eq_6_10 (saIndustryProfit x c pm) hα0 hα1.le hδ0 hδ1 T
  constructor
  · intro h
    exact (eq_6_12 hx c pm hpm hprofm hα1.le h610 0).1 (h.1 0)
  · intro h
    exact ⟨fun i => (eq_6_12 hx c pm hpm hprofm hα1.le h610 i).2 h,
      fun i a W => claim_6_7_b hx c hα1.le i a W⟩


/-- **Footnote 45** (Tirole, p. 263). The "bang-bang" property: there is no reason to collude at
a price below `pᵐ`. If the strategies with some collusive price `p` (`Π(p) > 0`) and punishment
length `T` are an equilibrium, then so are those with `pᵐ` and the same `T` (the incentive
constraint (6.16) does not involve the collusive price), and they give a higher `V⁺`. -/
theorem footnote_6_45 {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar) (c pm p : SgPrice)
    (hpm : IsSaMonopolyPrice x c pm) (hp : 0 < saIndustryProfit x c p) {α δ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (T : ℕ∞)
    (h : IsSpEquilibrium x c p α δ T) :
    IsSpEquilibrium x c pm α δ T ∧
      spPriceVplus α δ (saIndustryProfit x c p) T ≤
        spPriceVplus α δ (saIndustryProfit x c pm) T := by
  have hpm' : 0 < saIndustryProfit x c pm := lt_of_lt_of_le hp (hpm p)
  have hnec := sp_ic_necessary hx c p hp 0 (h.1 0)
  rw [sp_dev_stay x c p hp, ← eq_6_10 _ hα0 hα1.le hδ0 hδ1 T] at hnec
  have h616 := (eq_6_16 hp hα0 hα1 hδ0 hδ1 T).1 hnec
  refine ⟨(sp_equilibrium_iff hx c pm hpm hpm' hα0 hα1 hδ0 hδ1 T).2 h616, ?_⟩
  rw [eq_6_14_value _ hα0 hα1.le hδ0 hδ1 T, eq_6_14_value _ hα0 hα1.le hδ0 hδ1 T]
  have hD := spDen_pos hα0 hδ0 hδ1 T
  have h1 : 0 ≤ 1 - α := by linarith
  gcongr
  exact hpm p

/-- The right-hand side `2(1 − α)δ + (2α − 1)δ^{T+1}` of (6.16), `T ∈ ℕ ∪ {∞}`. -/
noncomputable def spRHS (α δ : ℝ) (T : ℕ∞) : ℝ := 2 * (1 - α) * δ + (2 * α - 1) * (δ * spPow δ T)

/-- **Claim** (Tirole, §6.7.1.1, p. 264). `V⁺` (6.14) is a nonincreasing function of the
punishment length `T ∈ ℕ ∪ {∞}`: longer punishments reduce the expected profits. -/
theorem claim_6_7_c {α δ prof : ℝ} (hprof : 0 ≤ prof) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {T T' : ℕ∞} (h : T ≤ T') :
    spPriceVplus α δ prof T' ≤ spPriceVplus α δ prof T := by
  rw [eq_6_14_value _ hα0 hα1 hδ0 hδ1, eq_6_14_value _ hα0 hα1 hδ0 hδ1]
  have hD := spDen_pos hα0 hδ0 hδ1 T
  have hle : spDen α δ T ≤ spDen α δ T' := by
    unfold spDen
    have := mul_le_mul_of_nonneg_left (spPow_anti hδ0 hδ1.le h) (mul_nonneg hα0 hδ0)
    nlinarith
  have h1 : 0 ≤ 1 - α := by linarith
  exact div_le_div_of_nonneg_left (by positivity) hD hle

/-- **Claim** (Tirole, §6.7.1.1, p. 264), strict version: `V⁺` is strictly decreasing in `T`
when `0 < α < 1`, `0 < δ < 1` and `Πᵐ > 0`. -/
theorem claim_6_7_c_strict {α δ prof : ℝ} (hprof : 0 < prof) (hα0 : 0 < α) (hα1 : α < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {T T' : ℕ∞} (h : T < T') :
    spPriceVplus α δ prof T' < spPriceVplus α δ prof T := by
  rw [eq_6_14_value _ hα0.le hα1.le hδ0.le hδ1, eq_6_14_value _ hα0.le hα1.le hδ0.le hδ1]
  have hD := spDen_pos hα0.le hδ0.le hδ1 T
  have hlt : spDen α δ T < spDen α δ T' := by
    unfold spDen
    have := mul_lt_mul_of_pos_left (spPow_strictAnti hδ0 hδ1 h) (mul_pos hα0 hδ0)
    nlinarith
  have h1 : 0 < 1 - α := by linarith
  exact div_lt_div_of_pos_left (by positivity) hD hlt

/-- **Claim** (Tirole, §6.7.1.1, p. 264). (6.16) is not satisfied for `T = 0`: its right-hand
side is then `δ < 1` (non-negligible punishments are required). -/
theorem claim_6_7_d (α : ℝ) {δ : ℝ} (hδ1 : δ < 1) : ¬ 1 ≤ spRHS α δ 0 := by
  have : spRHS α δ 0 = δ := by
    rw [show ((0 : ℕ∞)) = ((0 : ℕ) : ℕ∞) from rfl]
    unfold spRHS
    rw [spPow_natCast]
    ring
  rw [this]
  linarith

/-- **Claim** (Tirole, §6.7.1.1, p. 264). For `0 < δ < 1`, the right-hand side of (6.16)
increases (strictly) with `T ∈ ℕ` if and only if `α < 1/2`. -/
theorem claim_6_7_e {α δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    StrictMono (fun n : ℕ => spRHS α δ n) ↔ α < 1 / 2 := by
  have key : ∀ n : ℕ, spRHS α δ ((n + 1 : ℕ) : ℕ∞) - spRHS α δ (n : ℕ∞) =
      (1 - 2 * α) * (δ ^ (n + 1) * (1 - δ)) := by
    intro n
    unfold spRHS
    rw [spPow_natCast, spPow_natCast, pow_succ]
    ring
  have hpos : ∀ n : ℕ, 0 < δ ^ (n + 1) * (1 - δ) :=
    fun n => mul_pos (pow_pos hδ0 _) (by linarith)
  constructor
  · intro h
    by_contra hα
    have h01 : spRHS α δ ((0 : ℕ) : ℕ∞) < spRHS α δ ((0 + 1 : ℕ) : ℕ∞) := h (by norm_num)
    have k := key 0
    have : (1 - 2 * α) * (δ ^ (0 + 1) * (1 - δ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (hpos 0).le
    linarith
  · intro hα
    refine strictMono_nat_of_lt_succ fun n => ?_
    have := key n
    have := mul_pos (show (0 : ℝ) < 1 - 2 * α by linarith) (hpos n)
    simp only [Nat.cast_add, Nat.cast_one] at *
    linarith

/-- **Claim** (Tirole, §6.7.1.1, p. 264). If `α ≥ 1/2`, no `T ∈ ℕ ∪ {∞}` satisfies (6.16)
(`0 ≤ δ < 1`). -/
theorem claim_6_7_e_none {α δ : ℝ} (hα : 1 / 2 ≤ α) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (T : ℕ∞) :
    ¬ 1 ≤ spRHS α δ T := by
  unfold spRHS
  have h1 := spPow_le_one hδ0 hδ1.le T
  have : (2 * α - 1) * (δ * spPow δ T) ≤ (2 * α - 1) * δ :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hδ0 h1) (by linarith)
  nlinarith

/-- **Claim** (Tirole, §6.7.1.1, p. 264). If `α < 1/2`, the right-hand side of (6.16) is
maximal for `T = +∞` (strictly larger than at every finite `T`, `0 < δ`). -/
theorem claim_6_7_e_max {α δ : ℝ} (hα : α < 1 / 2) (hδ0 : 0 < δ) (T : ℕ∞) :
    spRHS α δ T ≤ spRHS α δ ⊤ ∧ (T ≠ ⊤ → spRHS α δ T < spRHS α δ ⊤) := by
  unfold spRHS
  rw [spPow_top]
  induction T using ENat.recTopCoe with
  | top => simp
  | coe n =>
    rw [spPow_natCast]
    have := mul_pos hδ0 (pow_pos hδ0 n)
    have : (2 * α - 1) * (δ * δ ^ n) < 0 := mul_neg_of_neg_of_pos (by linarith) this
    exact ⟨by linarith, fun _ => by linarith⟩

/-- **Claim** (Tirole, §6.7.1.1, p. 264). With maximal punishments (`T = +∞`), (6.16) holds iff
`(1 − α)δ ≥ 1/2`; so `(1 − α)δ ≥ 1/2` guarantees that the high price is sustainable, and is
also necessary for any `T` (by `claim_6_7_e_none`, `claim_6_7_e_max`). -/
theorem claim_6_7_f {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpm : IsSaMonopolyPrice x c pm) (hprofm : 0 < saIndustryProfit x c pm) {α δ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsSpEquilibrium x c pm α δ ⊤ ↔ 1 / 2 ≤ (1 - α) * δ := by
  rw [sp_equilibrium_iff hx c pm hpm hprofm hα0 hα1 hδ0 hδ1, spPow_top]
  constructor <;> intro h <;> linarith

/-- **Claim** (Tirole, §6.7.1.1, p. 264). The condition `(1 − α)δ ≥ 1/2` generalises the
condition for deterministic demand, `α = 0`: `δ ≥ 1/2` (§6.3, `claim_6_3_c`). -/
theorem claim_6_7_f_deterministic {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar)
    (c pm : SgPrice) (hpm : IsSaMonopolyPrice x c pm) (hprofm : 0 < saIndustryProfit x c pm)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsSpEquilibrium x c pm 0 δ ⊤ ↔ 1 / 2 ≤ δ := by
  rw [claim_6_7_f hx c pm hpm hprofm le_rfl (by norm_num) hδ0 hδ1, sub_zero, one_mul]

/-- **Claim** (Tirole, §6.7.1.1, p. 264). The optimal punishment length: if some
`T ∈ ℕ ∪ {∞}` satisfies (6.16), the smallest such `T*` satisfies it and maximises `V⁺` over all
`T` satisfying (6.16) (`V⁺` is nonincreasing in `T`, `claim_6_7_c`). -/
theorem claim_6_7_g {α δ prof : ℝ} (hprof : 0 ≤ prof) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hex : ∃ T, 1 ≤ spRHS α δ T) :
    1 ≤ spRHS α δ (sInf {T | 1 ≤ spRHS α δ T}) ∧
      ∀ T, 1 ≤ spRHS α δ T → sInf {T | 1 ≤ spRHS α δ T} ≤ T ∧
        spPriceVplus α δ prof T ≤ spPriceVplus α δ prof (sInf {T | 1 ≤ spRHS α δ T}) := by
  refine ⟨csInf_mem hex, fun T hT => ⟨csInf_le' hT, ?_⟩⟩
  exact claim_6_7_c hprof hα0 hα1 hδ0 hδ1 (csInf_le' hT)

/-- **Claim** (Tirole, §6.7.1.1, p. 264): "a (finite) optimal length of punishment". If
`(1 − α)δ > 1/2`, some finite `T` satisfies (6.16), so the optimal `T*` is finite. -/
theorem claim_6_7_g_finite {α δ : ℝ} (hα0 : 0 ≤ α) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h : 1 / 2 < (1 - α) * δ) :
    ∃ n : ℕ, 1 ≤ spRHS α δ n ∧ sInf {T | 1 ≤ spRHS α δ T} ≤ n ∧
      sInf {T | 1 ≤ spRHS α δ T} ≠ ⊤ := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 2 * (1 - α) * δ - 1 by linarith) hδ1
  have hn' : 1 ≤ spRHS α δ n := by
    unfold spRHS
    rw [spPow_natCast]
    have h1 : δ * δ ^ n ≤ δ ^ n := mul_le_of_le_one_left (pow_nonneg hδ0.le n) hδ1.le
    have h2 : 0 ≤ 2 * α * (δ * δ ^ n) := by positivity
    nlinarith
  have hle : sInf {T | 1 ≤ spRHS α δ T} ≤ n := csInf_le' hn'
  exact ⟨n, hn', hle, ne_top_of_le_ne_top (ENat.natCast_ne_top n) hle⟩

/-- At the boundary `(1 − α)δ = 1/2`, only the infinite punishment satisfies (6.16): no finite
`T` does. -/
theorem claim_6_7_g_boundary {α δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h : (1 - α) * δ = 1 / 2) (n : ℕ) : ¬ 1 ≤ spRHS α δ n := by
  unfold spRHS
  rw [spPow_natCast]
  have hα : α < 1 / 2 := by nlinarith
  have := mul_pos hδ0 (pow_pos hδ0 n)
  have : (2 * α - 1) * (δ * δ ^ n) < 0 := mul_neg_of_neg_of_pos (by linarith) this
  nlinarith


/-! ### Footnote 46: randomised punishment lengths (p. 264) -/

/-- Footnote 46's randomising device: at the start of a punishment phase the length is `T`
with probability `1 − λ` and `T + 1` with probability `λ` (a public lottery). -/
noncomputable def spRandWeights (T : ℕ) (lam : ℝ) : Fin (T + 1 + 1) → ℝ :=
  (1 - lam) • Pi.single (Fin.castSucc (Fin.last T)) 1 + lam • Pi.single (Fin.last (T + 1)) 1

theorem sp_rand_weights_sum (T : ℕ) (lam : ℝ) (f : Fin (T + 1 + 1) → ℝ) :
    ∑ k, spRandWeights T lam k * f k =
      (1 - lam) * f (Fin.castSucc (Fin.last T)) + lam * f (Fin.last (T + 1)) := by
  simp only [spRandWeights, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    mul_ite, mul_one, mul_zero, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- `V⁺` of the price game with the randomised punishment length. -/
noncomputable def spRandVplus (α δ prof : ℝ) (T : ℕ) (lam : ℝ) : ℝ :=
  spMarkovValue (spChain (T + 1) α (spRandWeights T lam)) (spReward ((1 - α) * (prof / 2)) 0)
    δ 0

/-- `V⁻` with the randomised punishment length: the expected value at the start of the
punishment phase, before the lottery. -/
noncomputable def spRandVminus (α δ prof : ℝ) (T : ℕ) (lam : ℝ) : ℝ :=
  ∑ k, spRandWeights T lam k *
    spMarkovValue (spChain (T + 1) α (spRandWeights T lam)) (spReward ((1 - α) * (prof / 2)) 0)
      δ k

/-- **Footnote 46** (Tirole, p. 264): the values with the randomised length. With
`d_λ = (1 − λ)δ^T + λδ^{T+1}`: `V⁻ = d_λV⁺`, (6.10) holds, and
`V⁺ = ((1 − α)Πᵐ/2)/(1 − (1 − α)δ − αδd_λ)`. -/
theorem footnote_6_46_values {α δ : ℝ} (prof : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (T : ℕ) {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    spRandVminus α δ prof T lam =
        ((1 - lam) * δ ^ T + lam * δ ^ (T + 1)) * spRandVplus α δ prof T lam ∧
      spRandVplus α δ prof T lam = (1 - α) * (prof / 2 + δ * spRandVplus α δ prof T lam) +
        α * (δ * spRandVminus α δ prof T lam) ∧
      spRandVplus α δ prof T lam = (1 - α) * (prof / 2) /
        (1 - (1 - α) * δ - α * (δ * ((1 - lam) * δ ^ T + lam * δ ^ (T + 1)))) := by
  have hw0 : ∀ k, 0 ≤ spRandWeights T lam k := by
    intro k
    simp only [spRandWeights, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> nlinarith
  have hw1 : ∑ k, spRandWeights T lam k = 1 := by
    have := sp_rand_weights_sum T lam (fun _ => 1)
    simp only [mul_one] at this
    rw [this]
    ring
  obtain ⟨h1, h2⟩ := sp_chain_values (a := (1 - α) * (prof / 2)) (b := 0) hα0 hα1 hw0 hw1
    hδ0 hδ1
  rw [sp_rand_weights_sum T lam (fun k => δ ^ (k : ℕ))] at h1
  simp only [Fin.val_castSucc, Fin.val_last, zero_mul, zero_div, zero_add] at h1
  have e1 : spRandVminus α δ prof T lam =
      ((1 - lam) * δ ^ T + lam * δ ^ (T + 1)) * spRandVplus α δ prof T lam := h1
  have e2 : spRandVplus α δ prof T lam = (1 - α) * (prof / 2 + δ * spRandVplus α δ prof T lam) +
      α * (δ * spRandVminus α δ prof T lam) := by
    unfold spRandVplus spRandVminus
    linear_combination h2
  refine ⟨e1, e2, ?_⟩
  have hd1 : (1 - lam) * δ ^ T + lam * δ ^ (T + 1) ≤ 1 := by
    have a1 := pow_le_one₀ (n := T) hδ0 hδ1.le
    have a2 := pow_le_one₀ (n := T + 1) hδ0 hδ1.le
    nlinarith
  have hD : 0 < 1 - (1 - α) * δ - α * (δ * ((1 - lam) * δ ^ T + lam * δ ^ (T + 1))) := by
    have : α * (δ * ((1 - lam) * δ ^ T + lam * δ ^ (T + 1))) ≤ α * δ :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hδ0 hd1) hα0
    nlinarith
  rw [eq_div_iff hD.ne']
  rw [e1] at e2
  linarith

/-- The right-hand side of (6.16) under the randomised length is the mixture
`(1 − λ)·RHS(T) + λ·RHS(T + 1)`. -/
theorem sp_rand_rhs (α δ : ℝ) (T : ℕ) (lam : ℝ) :
    2 * (1 - α) * δ + (2 * α - 1) * (δ * ((1 - lam) * δ ^ T + lam * δ ^ (T + 1))) =
      (1 - lam) * spRHS α δ T + lam * spRHS α δ ((T + 1 : ℕ) : ℕ∞) := by
  unfold spRHS
  rw [spPow_natCast, spPow_natCast]
  ring

/-- **Footnote 46** (Tirole, p. 264): the randomised strategies at `pᵐ` are an equilibrium iff
the mixture `(1 − λ)RHS(T) + λRHS(T + 1)` of the right-hand sides of (6.16) is at least `1`. -/
theorem footnote_6_46_equilibrium_iff {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar)
    (c pm : SgPrice) (hpm : IsSaMonopolyPrice x c pm) (hprofm : 0 < saIndustryProfit x c pm)
    {α δ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (T : ℕ) {lam : ℝ}
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    IsSpOneShot x c pm α δ (spRandVplus α δ (saIndustryProfit x c pm) T lam)
        (spRandVminus α δ (saIndustryProfit x c pm) T lam) ↔
      1 ≤ (1 - lam) * spRHS α δ T + lam * spRHS α δ ((T + 1 : ℕ) : ℕ∞) := by
  obtain ⟨e1, e2, e3⟩ := footnote_6_46_values (saIndustryProfit x c pm) hα0 hα1.le hδ0 hδ1 T
    hl0 hl1
  have hd1 : (1 - lam) * δ ^ T + lam * δ ^ (T + 1) ≤ 1 := by
    have a1 := pow_le_one₀ (n := T) hδ0 hδ1.le
    have a2 := pow_le_one₀ (n := T + 1) hδ0 hδ1.le
    nlinarith
  have hic : SpIC α δ (saIndustryProfit x c pm) (spRandVplus α δ (saIndustryProfit x c pm) T lam)
      (spRandVminus α δ (saIndustryProfit x c pm) T lam) ↔
      1 ≤ (1 - lam) * spRHS α δ T + lam * spRHS α δ ((T + 1 : ℕ) : ℕ∞) := by
    rw [e1, e3, ← sp_rand_rhs]
    exact sp_ic_iff_d hprofm hα0 hα1 hδ0 hδ1 hd1
  rw [← hic]
  constructor
  · intro h
    exact (eq_6_12 hx c pm hpm hprofm hα1.le e2 0).1 (h.1 0)
  · intro h
    exact ⟨fun i => (eq_6_12 hx c pm hpm hprofm hα1.le e2 i).2 h,
      fun i a W => claim_6_7_b hx c hα1.le i a W⟩

/-- **Footnote 46** (Tirole, p. 264). If (6.16) fails at `T` but holds at `T + 1`, there is a
unique `λ* ∈ (0, 1]` at which the randomised constraint binds exactly; the randomised
constraint holds at `λ ∈ [0, 1]` iff `λ ≥ λ*`. -/
theorem footnote_6_46 {α δ : ℝ} {T : ℕ} (hT : ¬ 1 ≤ spRHS α δ T)
    (hT1 : 1 ≤ spRHS α δ ((T + 1 : ℕ) : ℕ∞)) :
    ∃ lam, 0 < lam ∧ lam ≤ 1 ∧
      (1 - lam) * spRHS α δ T + lam * spRHS α δ ((T + 1 : ℕ) : ℕ∞) = 1 ∧
      ∀ l, (1 ≤ (1 - l) * spRHS α δ T + l * spRHS α δ ((T + 1 : ℕ) : ℕ∞) ↔ lam ≤ l) := by
  set r0 := spRHS α δ T
  set r1 := spRHS α δ ((T + 1 : ℕ) : ℕ∞)
  have h0 : r0 < 1 := not_le.mp hT
  have hpos : 0 < r1 - r0 := by linarith
  refine ⟨(1 - r0) / (r1 - r0), div_pos (by linarith) hpos,
    (div_le_one hpos).2 (by linarith), ?_, fun l => ?_⟩
  · field_simp
    ring
  · have e : (1 - l) * r0 + l * r1 = r0 + l * (r1 - r0) := by ring
    rw [e, div_le_iff₀ hpos]
    constructor <;> intro h <;> linarith

/-- **Footnote 46** (Tirole, p. 264): randomising is better than rounding up. `V⁺` with the
randomised length is nonincreasing in `λ` and equals `V⁺` with length `T + 1` at `λ = 1`; so the
smallest `λ` satisfying the constraint (the binding `λ*` of `footnote_6_46`) maximises `V⁺` among
the randomised schemes and does at least as well as the integer `T + 1`. -/
theorem footnote_6_46_optimal {α δ : ℝ} (prof : ℝ) (hprof : 0 ≤ prof) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (T : ℕ) :
    (∀ l l', 0 ≤ l → l ≤ l' → l' ≤ 1 →
      spRandVplus α δ prof T l' ≤ spRandVplus α δ prof T l) ∧
      spRandVplus α δ prof T 1 = spPriceVplus α δ prof ((T + 1 : ℕ) : ℕ∞) := by
  have hnum : 0 ≤ (1 - α) * (prof / 2) := mul_nonneg (by linarith) (by linarith)
  refine ⟨fun l l' hl hll' hl' => ?_, ?_⟩
  · rw [(footnote_6_46_values prof hα0 hα1 hδ0 hδ1 T hl (hll'.trans hl')).2.2,
      (footnote_6_46_values prof hα0 hα1 hδ0 hδ1 T (hl.trans hll') hl').2.2]
    have hdl : (1 - l) * δ ^ T + l * δ ^ (T + 1) ≤ 1 := by
      have a1 := pow_le_one₀ (n := T) hδ0 hδ1.le
      have a2 := pow_le_one₀ (n := T + 1) hδ0 hδ1.le
      nlinarith
    have hD : 0 < 1 - (1 - α) * δ - α * (δ * ((1 - l) * δ ^ T + l * δ ^ (T + 1))) := by
      have : α * (δ * ((1 - l) * δ ^ T + l * δ ^ (T + 1))) ≤ α * δ :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hδ0 hdl) hα0
      nlinarith
    refine div_le_div_of_nonneg_left hnum hD ?_
    have hmono : (1 - l') * δ ^ T + l' * δ ^ (T + 1) ≤ (1 - l) * δ ^ T + l * δ ^ (T + 1) := by
      have : δ ^ (T + 1) ≤ δ ^ T := pow_le_pow_of_le_one hδ0 hδ1.le (by omega)
      nlinarith
    have := mul_le_mul_of_nonneg_left hmono (mul_nonneg hα0 hδ0)
    nlinarith
  · rw [(footnote_6_46_values prof hα0 hα1 hδ0 hδ1 T zero_le_one le_rfl).2.2,
      eq_6_14_value prof hα0 hα1 hδ0 hδ1, spDen, spPow_natCast]
    ring_nf


/-! ### Exercise 6.8 (p. 264; Answer p. 274) -/

/-- **Exercise 6.8** (Tirole, p. 264; Answer, p. 274). The rederivation of §6.7.1.1 is
`sp_equilibrium_iff` and `claim_6_7_g`: the optimal punishment length is the smallest `T`
satisfying (6.16). For `α = 1/4`, (6.16) reads `3δ − δ^{T+1} ≥ 2`. -/
theorem exercise_6_8 (δ : ℝ) (T : ℕ∞) : 1 ≤ spRHS (1 / 4) δ T ↔ 2 ≤ 3 * δ - δ * spPow δ T := by
  unfold spRHS
  constructor <;> intro h <;> linarith

/-- **Exercise 6.8** (Answer, p. 274): "δ ≥ 2/3 if this condition is to be satisfied for some
`T`": for `0 ≤ δ < 1`, some `T ∈ ℕ ∪ {∞}` satisfies (6.16) at `α = 1/4` iff `δ ≥ 2/3`. -/
theorem exercise_6_8_some {δ : ℝ} (hδ0 : 0 ≤ δ) :
    (∃ T : ℕ∞, 1 ≤ spRHS (1 / 4) δ T) ↔ 2 / 3 ≤ δ := by
  constructor
  · rintro ⟨T, hT⟩
    rw [exercise_6_8] at hT
    have := mul_nonneg hδ0 (spPow_nonneg hδ0 T)
    linarith
  · intro h
    refine ⟨⊤, ?_⟩
    rw [exercise_6_8, spPow_top]
    linarith

/-- **Exercise 6.8** (Tirole, p. 264): "δ must exceed 2/3". With a finite punishment length the
condition is strict: some `T ∈ ℕ` satisfies (6.16) at `α = 1/4` iff `δ > 2/3` (`0 ≤ δ < 1`). -/
theorem exercise_6_8_exceed {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (∃ n : ℕ, 1 ≤ spRHS (1 / 4) δ n) ↔ 2 / 3 < δ := by
  constructor
  · rintro ⟨n, hn⟩
    rw [exercise_6_8, spPow_natCast] at hn
    have h23 : 2 / 3 ≤ δ := by
      have := mul_nonneg hδ0 (pow_nonneg hδ0 n)
      linarith
    have := mul_pos (by linarith : (0 : ℝ) < δ) (pow_pos (by linarith : (0 : ℝ) < δ) n)
    linarith
  · intro h
    obtain ⟨n, hn, _⟩ := claim_6_7_g_finite (α := 1 / 4) (by norm_num) (by linarith) hδ1
      (by linarith)
    exact ⟨n, hn⟩

/-- **Exercise 6.8**: at `δ = 2/3` (and `α = 1/4`) only the infinite punishment works, so "δ
must exceed 2/3" holds exactly for finite punishments. -/
theorem exercise_6_8_two_thirds (n : ℕ) : ¬ 1 ≤ spRHS (1 / 4) (2 / 3) n :=
  claim_6_7_g_boundary (by norm_num) (by norm_num) (by norm_num) n

/-- **Exercise 6.8** (Answer, p. 274): "For `T = 1` it is not satisfied unless `δ = 1`":
for `δ ≤ 1`, `3δ − δ² ≥ 2` iff `δ = 1`. -/
theorem exercise_6_8_T_one {δ : ℝ} (hδ1 : δ ≤ 1) : 2 ≤ 3 * δ - δ * δ ^ 1 ↔ δ = 1 := by
  constructor
  · intro h
    nlinarith
  · rintro rfl
    norm_num

/-- **Exercise 6.8** (Tirole, p. 264): at least two periods of punishment are required: for
`0 ≤ δ < 1`, every `T ∈ ℕ ∪ {∞}` satisfying (6.16) at `α = 1/4` has `T ≥ 2` (`δ < 1`). -/
theorem exercise_6_8_two_periods {δ : ℝ} (hδ1 : δ < 1) {T : ℕ∞}
    (hT : 1 ≤ spRHS (1 / 4) δ T) : 2 ≤ T := by
  induction T using ENat.recTopCoe with
  | top => exact le_top
  | coe n =>
    by_contra hn
    have hn2 : n < 2 := by exact_mod_cast not_le.mp hn
    interval_cases n
    · exact claim_6_7_d _ hδ1 hT
    · rw [exercise_6_8, spPow_natCast] at hT
      have := (exercise_6_8_T_one hδ1.le).1 hT
      linarith

/-- **Exercise 6.8**, an instance: for `α = 1/4`, `δ = 9/10` the optimal punishment length is
`T* = 3` (`3δ − δ⁴ ≈ 2.044 ≥ 2 > 3δ − δ³ ≈ 1.971`). -/
theorem exercise_6_8_instance : sInf {T : ℕ∞ | 1 ≤ spRHS (1 / 4) (9 / 10) T} = 3 := by
  have h3 : 1 ≤ spRHS (1 / 4) (9 / 10) ((3 : ℕ) : ℕ∞) := by
    rw [exercise_6_8, spPow_natCast]
    norm_num
  refine le_antisymm (csInf_le' h3) (le_csInf ⟨_, h3⟩ fun T hT => ?_)
  induction T using ENat.recTopCoe with
  | top => exact le_top
  | coe n =>
    by_contra hn
    have hn3 : n < 3 := by exact_mod_cast not_le.mp hn
    have hT' : 1 ≤ spRHS (1 / 4) (9 / 10) ((n : ℕ) : ℕ∞) := hT
    rw [exercise_6_8, spPow_natCast] at hT'
    interval_cases n <;> norm_num at hT'


/-! ### §6.7.1.2 Quantity competition: Exercise 6.9 (pp. 264-265) -/

/-- Firm `i`'s expected per-period profit `Πⁱ(qᵢ, qⱼ) = E_θ[(θP(qᵢ + qⱼ) − c)qᵢ]` (p. 264) when
the market price is `θP(q₁ + q₂)` and `θ` has law `μ`. -/
noncomputable def spQProfit (μ : MeasureTheory.Measure ℝ) (P : ℝ → ℝ) (c qi qj : ℝ) : ℝ :=
  ∫ θ, (θ * P (qi + qj) - c) * qi ∂μ

/-- `Π(q) = E_θ[(θP(2q) − c)q]`, the expected per-period profit when both firms produce `q`. -/
noncomputable def spQSym (μ : MeasureTheory.Measure ℝ) (P : ℝ → ℝ) (c q : ℝ) : ℝ :=
  spQProfit μ P c q q

/-- The probability of a price war `α(qᵢ, qⱼ) = F(p⁺/P(qᵢ + qⱼ))`, `F` the c.d.f. of `θ`
(a war is triggered when the price `θP(qᵢ + qⱼ)` is at most the trigger price `p⁺`). -/
noncomputable def spQWar (μ : MeasureTheory.Measure ℝ) (P : ℝ → ℝ) (pplus qi qj : ℝ) : ℝ :=
  ProbabilityTheory.cdf μ (pplus / P (qi + qj))

/-- `q^c` is a symmetric Cournot output: `q^c` maximises `Πⁱ(qᵢ, q^c)`. -/
def IsSpCournot (μ : MeasureTheory.Measure ℝ) (P : ℝ → ℝ) (c qc : ℝ) : Prop :=
  ∀ q, spQProfit μ P c q qc ≤ spQProfit μ P c qc qc

/-- With an integrable shock, `Πⁱ(qᵢ, qⱼ) = (E[θ]P(qᵢ + qⱼ) − c)qᵢ`. -/
theorem spQProfit_eq (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ]
    (hθ : MeasureTheory.Integrable (fun θ : ℝ => θ) μ) (P : ℝ → ℝ) (c qi qj : ℝ) :
    spQProfit μ P c qi qj = ((∫ θ, θ ∂μ) * P (qi + qj) - c) * qi := by
  unfold spQProfit
  rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_sub (hθ.mul_const _)
    (MeasureTheory.integrable_const c), MeasureTheory.integral_mul_const,
    MeasureTheory.integral_const]
  simp

/-- In the punishment phase producing the Cournot output is optimal: the rival produces `q^c`
whatever happens and the continuation `W` does not depend on current outputs. -/
theorem sp_q_punish_optimal {μ : MeasureTheory.Measure ℝ} {P : ℝ → ℝ} {c qc : ℝ}
    (hqc : IsSpCournot μ P c qc) (δ W q : ℝ) :
    spQProfit μ P c q qc + δ * W ≤ spQProfit μ P c qc qc + δ * W := by
  have := hqc q
  linarith

/-- The closed form of `V⁺` for general rewards: `V⁺ = b/(1 − δ) + (a − b)/(1 − αδ^{T+1} −
(1 − α)δ)` (collusive reward `a`, punishment reward `b`). -/
theorem sp_vplus_closed {α δ a b : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (T : ℕ∞) :
    spVplus α δ a b T = b / (1 - δ) + (a - b) / (1 - α * (δ * spPow δ T) - (1 - α) * δ) ∧
      spVplus α δ a b T - spVminus α δ a b T =
        (a - b) / (1 - α * (δ * spPow δ T) - (1 - α) * δ) * (1 - spPow δ T) := by
  obtain ⟨h1, h2⟩ := sp_values (a := a) (b := b) hα0 hα1 hδ0 hδ1 T
  have hD := spDen_pos hα0 hδ0 hδ1 T
  unfold spDen at hD
  have hD' : 0 < 1 - α * (δ * spPow δ T) - (1 - α) * δ := by linarith
  have hd : (1 - δ) ≠ 0 := ne_of_gt (by linarith)
  set Vp := spVplus α δ a b T
  set Vm := spVminus α δ a b T
  set d := spPow δ T
  set D' := 1 - α * (δ * d) - (1 - α) * δ with hD'def
  set B := b / (1 - δ) with hBdef
  have hb : b = B * (1 - δ) := by rw [hBdef]; field_simp
  have hm : Vm = B * (1 - d) + d * Vp := by rw [h1, hBdef]; ring
  rw [hm] at h2
  have e : (Vp - B) * D' = a - b := by
    rw [hD'def]
    linear_combination h2 + hb
  have hVB : Vp - B = (a - b) / D' := by
    rw [← e, mul_div_assoc, div_self hD'.ne', mul_one]
  refine ⟨by linarith, ?_⟩
  rw [hm, show Vp - (B * (1 - d) + d * Vp) = (Vp - B) * (1 - d) by ring, hVB]

/-- **Exercise 6.9 (i)** (Tirole, p. 264). With collusive output `q⁺`, punishment by `T`
periods of Cournot output `q^c` (`T ∈ ℕ ∪ {∞}`), and `α⁺ = α(q⁺, q⁺)`,
`V⁺ = Π(q^c)/(1 − δ) + (Π(q⁺) − Π(q^c))/(1 − α⁺δ^{T+1} − (1 − α⁺)δ)`. -/
theorem exercise_6_9_i (μ : MeasureTheory.Measure ℝ) (P : ℝ → ℝ) (c pplus qplus qc : ℝ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (T : ℕ∞) :
    spVplus (spQWar μ P pplus qplus qplus) δ (spQSym μ P c qplus) (spQSym μ P c qc) T =
      spQSym μ P c qc / (1 - δ) + (spQSym μ P c qplus - spQSym μ P c qc) /
        (1 - spQWar μ P pplus qplus qplus * (δ * spPow δ T) -
          (1 - spQWar μ P pplus qplus qplus) * δ) :=
  (sp_vplus_closed (ProbabilityTheory.cdf_nonneg μ _) (ProbabilityTheory.cdf_le_one μ _) hδ0
    hδ1 T).1

/-- Firm `i`'s payoff from a one-shot deviation to output `qᵢ` in the collusive phase (rival at
`q⁺`): `Πⁱ(qᵢ, q⁺) + δ[(1 − α(qᵢ, q⁺))V⁺ + α(qᵢ, q⁺)V⁻]`. -/
noncomputable def spQDev (μ : MeasureTheory.Measure ℝ) (P : ℝ → ℝ) (c pplus qplus δ Vp Vm qi : ℝ) :
    ℝ :=
  spQProfit μ P c qi qplus +
    δ * ((1 - spQWar μ P pplus qi qplus) * Vp + spQWar μ P pplus qi qplus * Vm)

/-- **Exercise 6.9 (ii)** (Tirole, p. 264). The constraint of the program is the first-order
condition of the deviation problem. If `qᵢ ↦ Πⁱ(qᵢ, q⁺)` and `qᵢ ↦ α(qᵢ, q⁺)` have derivatives
`∂Πⁱ/∂qᵢ` and `∂α/∂qᵢ` at `q⁺`, then the deviation payoff has derivative
`∂Πⁱ/∂qᵢ − δ ∂α/∂qᵢ (V⁺ − V⁻)` there, with
`V⁺ − V⁻ = ((Π(q⁺) − Π(q^c))/(1 − α⁺δ^{T+1} − (1 − α⁺)δ))(1 − δ^T)`; it vanishes iff the printed
constraint holds; and if `q⁺` is a best (local) deviation — the strategies are an equilibrium —
the constraint holds. -/
theorem exercise_6_9_ii (μ : MeasureTheory.Measure ℝ) (P : ℝ → ℝ) (c pplus qplus qc : ℝ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (T : ℕ∞) {dProf dWar : ℝ}
    (hProf : HasDerivAt (fun q => spQProfit μ P c q qplus) dProf qplus)
    (hWar : HasDerivAt (fun q => spQWar μ P pplus q qplus) dWar qplus) :
    let aplus := spQWar μ P pplus qplus qplus
    let Vp := spVplus aplus δ (spQSym μ P c qplus) (spQSym μ P c qc) T
    let Vm := spVminus aplus δ (spQSym μ P c qplus) (spQSym μ P c qc) T
    let rhs := δ * dWar * ((spQSym μ P c qplus - spQSym μ P c qc) /
      (1 - aplus * (δ * spPow δ T) - (1 - aplus) * δ)) * (1 - spPow δ T)
    HasDerivAt (spQDev μ P c pplus qplus δ Vp Vm) (dProf - rhs) qplus ∧
      (dProf - rhs = 0 ↔ dProf = rhs) ∧
      (IsLocalMax (spQDev μ P c pplus qplus δ Vp Vm) qplus → dProf = rhs) := by
  intro aplus Vp Vm rhs
  have hdiff : Vp - Vm = (spQSym μ P c qplus - spQSym μ P c qc) /
      (1 - aplus * (δ * spPow δ T) - (1 - aplus) * δ) * (1 - spPow δ T) :=
    (sp_vplus_closed (ProbabilityTheory.cdf_nonneg μ _) (ProbabilityTheory.cdf_le_one μ _) hδ0
      hδ1 T).2
  have hr : rhs = δ * dWar * (Vp - Vm) := by
    rw [hdiff]
    simp only [rhs]
    ring
  have hd : HasDerivAt (spQDev μ P c pplus qplus δ Vp Vm) (dProf - rhs) qplus := by
    have h := hProf.add (((hWar.const_sub 1).mul_const Vp).add (hWar.mul_const Vm) |>.const_mul δ)
    rw [hr]
    convert h using 1
    · funext q
      simp only [spQDev, Pi.add_apply]
    · ring
  refine ⟨hd, sub_eq_zero, fun hmax => ?_⟩
  exact sub_eq_zero.1 (hmax.hasDerivAt_eq_zero hd)

/-- **Exercise 6.9 (iii)**, first-order ingredient (Tirole, p. 264, hint): at `q⁺ = q^m`,
increasing `q⁺` has no first-order effect on `V⁺` (for given `α⁺` and `T`): if `Π` has
derivative `0` at `q^m` (`q^m` maximises `Π`), so does
`q ↦ Π(q^c)/(1 − δ) + (Π(q) − Π(q^c))/(1 − α⁺δ^{T+1} − (1 − α⁺)δ)`. -/
theorem exercise_6_9_iii_flat {Pi : ℝ → ℝ} {qm b D : ℝ} (hPi : HasDerivAt Pi 0 qm) (δ : ℝ) :
    HasDerivAt (fun q => b / (1 - δ) + (Pi q - b) / D) 0 qm := by
  have := ((hPi.sub_const b).div_const D).const_add (b / (1 - δ))
  simpa using this

/-- **Exercise 6.9 (iii)**, the deviation incentive at `q^m` (Tirole, p. 264, hint): with
`Πⁱ(qᵢ, qⱼ) = (θ̄P(qᵢ + qⱼ) − c)qᵢ` (`θ̄ = E[θ]`), if `q^m` satisfies the first-order condition
of `max_q (θ̄P(2q) − c)q`, i.e. `θ̄(P(2q^m) + 2q^mP'(2q^m)) = c`, then
`∂Πⁱ/∂qᵢ(q^m, q^m) = −θ̄q^mP'(2q^m) > 0` when `θ̄ > 0`, `q^m > 0`, `P' < 0`: the temptation to
expand output at `q^m` is of first order, while its cost in `V⁺` is of second order
(`exercise_6_9_iii_flat`). -/
theorem exercise_6_9_iii_temptation {P : ℝ → ℝ} {θbar c qm dP : ℝ}
    (hP : HasDerivAt P dP (qm + qm)) (hfoc : θbar * (P (qm + qm) + 2 * qm * dP) = c)
    (hθ : 0 < θbar) (hqm : 0 < qm) (hdP : dP < 0) :
    HasDerivAt (fun q => (θbar * P (q + qm) - c) * q) (-(θbar * qm * dP)) qm ∧
      0 < -(θbar * qm * dP) := by
  refine ⟨?_, by nlinarith [mul_pos hθ hqm]⟩
  have h1 : HasDerivAt (fun q => P (q + qm)) dP qm := hP.comp_add_const qm qm
  have h2 := ((h1.const_mul θbar).sub_const c).mul (hasDerivAt_id qm)
  convert h2 using 1
  · rfl
  · change -(θbar * qm * dP) = θbar * dP * qm + (θbar * P (qm + qm) - c) * 1
    linear_combination -hfoc

/-- The c.d.f. of the point mass at `1` (no noise, `θ ≡ 1`). -/
theorem sp_cdf_dirac_one (x : ℝ) :
    ProbabilityTheory.cdf (MeasureTheory.Measure.dirac 1) x = if 1 ≤ x then 1 else 0 := by
  rw [ProbabilityTheory.cdf_eq_real]
  simp only [MeasureTheory.measureReal_def,
    MeasureTheory.Measure.dirac_apply' _ measurableSet_Iic, Set.indicator, Set.mem_Iic]
  split_ifs <;> simp

/-- **Exercise 6.9 (iii)**, the noiseless limit model (Tirole, p. 264): with no noise (`θ ≡ 1`,
`μ` the point mass at `1`) and the book's trigger rule (war iff the price is at most `p⁺`), NO
collusive output `q⁺` at which a firm's own marginal profit `∂Πⁱ/∂qᵢ(q⁺, q⁺)` is positive is
sustainable, whatever the trigger price `p⁺`, the discount factor and the continuation values:
a small expansion is either undetected (`p⁺ < P(2q⁺)`: no war after either output) or changes
nothing (`p⁺ ≥ P(2q⁺)`: war after both), and it raises the current profit. (`P` decreasing,
continuous and positive at `2q⁺`.) -/
theorem exercise_6_9_iii_noiseless {P : ℝ → ℝ} {c qplus pplus δ Vp Vm d : ℝ}
    (hP : Antitone P) (hPc : ContinuousAt P (qplus + qplus)) (hPpos : 0 < P (qplus + qplus))
    (hd : HasDerivAt (fun q => (P (q + qplus) - c) * q) d qplus) (hd0 : 0 < d) :
    ∃ q, qplus < q ∧ spQDev (MeasureTheory.Measure.dirac 1) P c pplus qplus δ Vp Vm qplus <
      spQDev (MeasureTheory.Measure.dirac 1) P c pplus qplus δ Vp Vm q := by
  have hprof : ∀ q, spQProfit (MeasureTheory.Measure.dirac 1) P c q qplus =
      (P (q + qplus) - c) * q := fun q => by
    simp [spQProfit, MeasureTheory.integral_dirac]
  have hs := hd.tendsto_slope_zero_right
  have e1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • ((fun q => (P (q + qplus) - c) * q) (qplus + t) -
      (fun q => (P (q + qplus) - c) * q) qplus) := hs.eventually (lt_mem_nhds hd0)
  have hPc' : Tendsto (fun t : ℝ => P (qplus + t + qplus)) (𝓝 0) (𝓝 (P (qplus + qplus))) := by
    have : Tendsto (fun t : ℝ => qplus + t + qplus) (𝓝 0) (𝓝 (qplus + qplus)) := by
      have hc : Continuous (fun t : ℝ => qplus + t + qplus) := by fun_prop
      simpa using hc.tendsto 0
    exact hPc.tendsto.comp this
  have e2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < P (qplus + t + qplus) ∧
      (pplus < P (qplus + qplus) → pplus < P (qplus + t + qplus)) := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have h1 := hPc'.eventually (lt_mem_nhds hPpos)
    by_cases hp : pplus < P (qplus + qplus)
    · filter_upwards [h1, hPc'.eventually (lt_mem_nhds hp)] with t ht1 ht2
      exact ⟨ht1, fun _ => ht2⟩
    · filter_upwards [h1] with t ht1
      exact ⟨ht1, fun h => absurd h hp⟩
  have e3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht1, ⟨ht2, ht3⟩, ht0⟩ := (e1.and (e2.and e3)).exists
  refine ⟨qplus + t, by linarith, ?_⟩
  have hgain : (P (qplus + qplus) - c) * qplus < (P (qplus + t + qplus) - c) * (qplus + t) := by
    simp only [smul_eq_mul] at ht1
    have := (mul_pos_iff_of_pos_left (inv_pos.2 ht0)).1 ht1
    linarith
  have hanti : P (qplus + t + qplus) ≤ P (qplus + qplus) := hP (by linarith)
  have hwar : spQWar (MeasureTheory.Measure.dirac 1) P pplus (qplus + t) qplus =
      spQWar (MeasureTheory.Measure.dirac 1) P pplus qplus qplus := by
    simp only [spQWar, sp_cdf_dirac_one]
    by_cases hp : pplus < P (qplus + qplus)
    · have hA : ¬ 1 ≤ pplus / P (qplus + t + qplus) := by
        rw [one_le_div ht2]; linarith [ht3 hp]
      have hB : ¬ 1 ≤ pplus / P (qplus + qplus) := by rw [one_le_div hPpos]; linarith
      simp only [hA, hB, ↓reduceIte]
    · have hA : 1 ≤ pplus / P (qplus + t + qplus) := by rw [one_le_div ht2]; linarith
      have hB : 1 ≤ pplus / P (qplus + qplus) := by rw [one_le_div hPpos]; linarith
      simp only [hA, hB, ↓reduceIte]
  simp only [spQDev, hprof, hwar]
  linarith

/-- **Exercise 6.9 (iii)**, "`q⁺ → q^m` as the noise vanishes" (Tirole, p. 264): the monopoly
output `q^m` (first-order condition `P(2q^m) + 2q^mP'(2q^m) = c`, `P' < 0`) is NOT sustainable
in the noiseless model by any trigger price (`exercise_6_9_iii_noiseless`,
`exercise_6_9_iii_temptation`): the limit `q⁺ → q^m` cannot be read as "`q⁺ = q^m` without
noise", and the noiseless model is a discontinuous limit of the noisy ones. -/
theorem exercise_6_9_iii_noiseless_qm {P : ℝ → ℝ} {c qm dP pplus δ Vp Vm : ℝ}
    (hP : Antitone P) (hPd : HasDerivAt P dP (qm + qm)) (hfoc : P (qm + qm) + 2 * qm * dP = c)
    (hqm : 0 < qm) (hdP : dP < 0) (hPpos : 0 < P (qm + qm)) :
    ∃ q, qm < q ∧ spQDev (MeasureTheory.Measure.dirac 1) P c pplus qm δ Vp Vm qm <
      spQDev (MeasureTheory.Measure.dirac 1) P c pplus qm δ Vp Vm q := by
  obtain ⟨hD, hpos⟩ := exercise_6_9_iii_temptation (c := c) hPd (by rw [one_mul]; exact hfoc)
    one_pos hqm hdP
  simp only [one_mul] at hD hpos
  exact exercise_6_9_iii_noiseless hP hPd.continuousAt hPpos hD hpos

/-- **Exercise 6.9 (iii)**, an instance of `exercise_6_9_iii_noiseless_qm`: `P(Q) = 1 − Q`,
`c = 0`, `q^m = 1/4`; without noise, every trigger price leaves a profitable expansion of the
monopoly output. -/
theorem exercise_6_9_iii_noiseless_instance (pplus δ Vp Vm : ℝ) :
    ∃ q, 1 / 4 < q ∧
      spQDev (MeasureTheory.Measure.dirac 1) (fun Q => 1 - Q) 0 pplus (1 / 4) δ Vp Vm (1 / 4) <
      spQDev (MeasureTheory.Measure.dirac 1) (fun Q => 1 - Q) 0 pplus (1 / 4) δ Vp Vm q := by
  have hd : HasDerivAt (fun Q : ℝ => 1 - Q) (-1) (1 / 4 + 1 / 4) := by
    simpa using (hasDerivAt_id (1 / 4 + 1 / 4 : ℝ)).const_sub 1
  exact exercise_6_9_iii_noiseless_qm (fun a b hab => by linarith) hd (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-! ### Footnote 47: the monotone likelihood ratio property (p. 265) -/

/-- **Footnote 47** (Tirole, p. 265): the conditional density `f(p | Q)` of the price given
aggregate output satisfies the monotone likelihood ratio property (MLRP) if
`∂/∂p ((∂f/∂Q)/f) < 0` (for all prices `p` and outputs `Q > 0`). -/
def IsSpMLRP (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ p Q, 0 < Q → deriv (fun p' => deriv (fun Q' => f p' Q') Q / f p' Q) p < 0

/-- An instance of MLRP: the exponential price density `f(p | Q) = Q e^{−Qp}` (a higher output
makes low prices more likely): `(∂f/∂Q)/f = 1/Q − p`, whose `p`-derivative is `−1 < 0`. -/
theorem footnote_6_47_instance : IsSpMLRP fun p Q => Q * Real.exp (-(Q * p)) := by
  intro p Q hQ
  have hfun : (fun p' => deriv (fun Q' => Q' * Real.exp (-(Q' * p'))) Q /
      (Q * Real.exp (-(Q * p')))) = fun p' => 1 / Q - p' := by
    funext p'
    have hd : HasDerivAt (fun Q' => Q' * Real.exp (-(Q' * p')))
        (1 * Real.exp (-(Q * p')) + Q * (Real.exp (-(Q * p')) * (-(1 * p')))) Q :=
      (hasDerivAt_id Q).mul (((hasDerivAt_id Q).mul_const p').neg.exp)
    rw [hd.deriv]
    have he := Real.exp_pos (-(Q * p'))
    field_simp
    ring
  rw [hfun]
  have : HasDerivAt (fun p' : ℝ => 1 / Q - p') (-1) p := by
    simpa using (hasDerivAt_id p).const_sub (1 / Q)
  rw [this.deriv]
  norm_num


/-! ### Footnote 44: a single sealed-bid auction (p. 262) -/

/-- Footnote 44's buyer: one unit is bought at any price `p ≤ v` (reservation value `v`). -/
noncomputable def spUnitDemand (v p : ℝ) : ℝ := if p ≤ v then 1 else 0

theorem spUnitDemand_nonneg (v p : ℝ) : 0 ≤ spUnitDemand v p := by
  unfold spUnitDemand
  split_ifs <;> norm_num

/-- Undercutting the rival at a price `a ≤ v` wins the auction at `a`. -/
theorem sp_unit_dev_lt (v c : ℝ) (q : Fin 2 → ℝ) {j k : Fin 2} (hk : k ≠ j) {a : ℝ}
    (ha : a < q k) (hav : a ≤ v) : bertrandProfit (spUnitDemand v) c (update q j a) j = a - c := by
  rw [duopoly_profit_lt _ c _ hk (by simpa [update_of_ne hk] using ha)]
  simp [spUnitDemand, hav]

/-- Quoting above the rival loses the auction. -/
theorem sp_unit_dev_gt (v c : ℝ) (q : Fin 2 → ℝ) {j k : Fin 2} (hk : k ≠ j) {a : ℝ}
    (ha : q k < a) : bertrandProfit (spUnitDemand v) c (update q j a) j = 0 :=
  duopoly_profit_gt _ c _ (j := j) (k := k) (by simpa [update_of_ne hk] using ha)

/-- **Footnote 44, first part** (Tirole, p. 262; Milgrom 1985), for the sealed-bid auction:
two firms with cost `c` quote prices simultaneously to a buyer with value `v > c`, who buys from
the lower quote (a tie is split). This is the Bertrand game with unit demand, and its unique
Nash equilibrium is `p₁ = p₂ = c`: the buyer pays the competitive price `c`. -/
theorem footnote_6_44_a {v c : ℝ} (hcv : c < v) (q : Fin 2 → ℝ) :
    IsStageNash (fun j p => bertrandProfit (spUnitDemand v) c p j) q ↔ q = fun _ => c := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hx1 : ∀ p, p ≤ v → spUnitDemand v p = 1 := fun p hp => by simp [spUnitDemand, hp]
  constructor
  · intro hN
    have hN0 : ∀ a, bertrandProfit (spUnitDemand v) c (update q 0 a) 0 ≤
        bertrandProfit (spUnitDemand v) c q 0 := fun a => hN 0 a
    have hN1 : ∀ a, bertrandProfit (spUnitDemand v) c (update q 1 a) 1 ≤
        bertrandProfit (spUnitDemand v) c q 1 := fun a => hN 1 a
    rcases lt_trichotomy (q 0) (q 1) with h | h | h
    · exfalso
      have hg1 : bertrandProfit (spUnitDemand v) c q 1 = 0 :=
        duopoly_profit_gt _ c q (j := 1) (k := 0) h
      have hg0 : bertrandProfit (spUnitDemand v) c q 0 = (q 0 - c) * spUnitDemand v (q 0) :=
        duopoly_profit_lt _ c q h10 h
      rcases lt_or_ge c (q 0) with hc | hc
      · have hm : c < min (q 0) v := lt_min hc hcv
        have := hN1 ((c + min (q 0) v) / 2)
        rw [sp_unit_dev_lt v c q h01 (by linarith [min_le_left (q 0) v])
          (by linarith [min_le_right (q 0) v]), hg1] at this
        linarith
      · rw [hx1 _ (by linarith), mul_one] at hg0
        rcases lt_or_eq_of_le hc with hc' | hc'
        · have := hN0 (q 1 + 1)
          rw [sp_unit_dev_gt v c q h10 (by linarith), hg0] at this
          linarith
        · have hm : c < min (q 1) v := lt_min (by linarith) hcv
          have := hN0 ((c + min (q 1) v) / 2)
          rw [sp_unit_dev_lt v c q h10 (by linarith [min_le_left (q 1) v])
            (by linarith [min_le_right (q 1) v]), hg0] at this
          linarith
    · have hg0 : bertrandProfit (spUnitDemand v) c q 0 =
          (q 0 - c) * spUnitDemand v (q 0) / 2 := duopoly_profit_eq _ c q h10 h
      have hq0 : q 0 = c := by
        rcases lt_trichotomy (q 0) c with hc | hc | hc
        · rw [hx1 _ (by linarith), mul_one] at hg0
          have := hN0 (q 1 + 1)
          rw [sp_unit_dev_gt v c q h10 (by linarith), hg0] at this
          linarith
        · exact hc
        · exfalso
          rcases le_or_gt (q 0) v with hv | hv
          · rw [hx1 _ hv, mul_one] at hg0
            have := hN0 (c + 3 * (q 0 - c) / 4)
            rw [sp_unit_dev_lt v c q h10 (by linarith) (by linarith), hg0] at this
            linarith
          · have hz : spUnitDemand v (q 0) = 0 := by simp [spUnitDemand, not_le.2 hv]
            rw [hz, mul_zero, zero_div] at hg0
            have := hN0 ((c + v) / 2)
            rw [sp_unit_dev_lt v c q h10 (by linarith) (by linarith), hg0] at this
            linarith
      funext k
      fin_cases k
      · exact hq0
      · simp only [Fin.mk_one]
        rw [← h, hq0]
    · exfalso
      have hg0 : bertrandProfit (spUnitDemand v) c q 0 = 0 :=
        duopoly_profit_gt _ c q (j := 0) (k := 1) h
      have hg1 : bertrandProfit (spUnitDemand v) c q 1 = (q 1 - c) * spUnitDemand v (q 1) :=
        duopoly_profit_lt _ c q h01 h
      rcases lt_or_ge c (q 1) with hc | hc
      · have hm : c < min (q 1) v := lt_min hc hcv
        have := hN0 ((c + min (q 1) v) / 2)
        rw [sp_unit_dev_lt v c q h10 (by linarith [min_le_left (q 1) v])
          (by linarith [min_le_right (q 1) v]), hg0] at this
        linarith
      · rw [hx1 _ (by linarith), mul_one] at hg1
        rcases lt_or_eq_of_le hc with hc' | hc'
        · have := hN1 (q 0 + 1)
          rw [sp_unit_dev_gt v c q h01 (by linarith), hg1] at this
          linarith
        · have hm : c < min (q 0) v := lt_min (by linarith) hcv
          have := hN1 ((c + min (q 0) v) / 2)
          rw [sp_unit_dev_lt v c q h01 (by linarith [min_le_left (q 0) v])
            (by linarith [min_le_right (q 0) v]), hg1] at this
          linarith
  · rintro rfl i a
    obtain ⟨k, hk⟩ := Fintype.exists_ne_of_one_lt_card (by simp : 1 < Fintype.card (Fin 2)) i
    have h0 : bertrandProfit (spUnitDemand v) c (fun _ => c) i = 0 := by
      simp [bertrandProfit]
    simp only [h0]
    rcases le_or_gt a c with ha | ha
    · exact bertrandProfit_le_zero (spUnitDemand_nonneg v) (by simpa using ha)
    · rw [sp_unit_dev_gt v c _ hk ha]

/-! ### Footnote 44: descending (open) auctions (p. 262) -/

/-- A seller's profit in an open descending (procurement) clock auction (Tirole, fn 44, p. 262;
Milgrom 1985): the price falls from the buyer's value; a seller with cost `c` who exits at
`own` while the rival exits at `riv` wins if it stays longer (`own < riv`) and is paid the
price `riv` at which the rival quits; a tie is split. -/
noncomputable def spClockPay (c own riv : ℝ) : ℝ :=
  if own < riv then riv - c else if own = riv then (own - c) / 2 else 0

/-- The descending clock as a stage game: exit prices in `[c, v]` (the clock starts at the
buyer's value `v`; no seller stays below its cost `c`). -/
noncomputable def spClock (c v : ℝ) (i : Fin 2) (e : Fin 2 → Set.Icc c v) : ℝ :=
  spClockPay c (e i) (e (1 - i))

theorem spClockPay_nonneg {c own riv : ℝ} (ho : c ≤ own) :
    0 ≤ spClockPay c own riv := by
  unfold spClockPay; split_ifs <;> linarith

theorem spClockPay_le {c own riv : ℝ} (hr : c ≤ riv) :
    spClockPay c own riv ≤ riv - c := by
  unfold spClockPay; split_ifs with h1 h2
  · exact le_rfl
  · rw [h2]; linarith
  · linarith

/-- Exiting at cost weakly dominates: `spClockPay c c riv = riv − c` is the most a seller can get
against a rival exit `riv ≥ c`. -/
theorem spClockPay_cost {c riv : ℝ} (hr : c ≤ riv) : spClockPay c c riv = riv - c := by
  unfold spClockPay; split_ifs with h1 h2
  · rfl
  · rw [h2]; ring
  · exact absurd (lt_of_le_of_ne hr (Ne.symm (fun h => h2 h.symm))) h1

/-- In `Fin 2`, the rival `1 − i` of `i` is not `i`. -/
theorem sp_fin2_sub (i : Fin 2) : (1 - i) ≠ i := by fin_cases i <;> decide

theorem spClock_update_self (c v : ℝ) (e : Fin 2 → Set.Icc c v) (i : Fin 2) (a : Set.Icc c v) :
    spClock c v i (update e i a) = spClockPay c a (e (1 - i)) := by
  simp [spClock, update_of_ne (sp_fin2_sub i)]

/-- **Footnote 44** (Tirole, p. 262; Milgrom 1985), a single descending auction. (i) Exiting at
cost weakly dominates every other exit price, strictly against some rival exit; so under the
refinement "no weakly dominated strategies" both sellers exit at `c` and the buyer pays the
competitive price `c` (as in the sealed-bid auction, `footnote_6_44_a`). (ii) Without the
refinement the claim fails: one seller quitting at once (`v`) and the other staying to its cost
is a Nash equilibrium at the monopoly price `v`. -/
theorem footnote_6_44_b {c v : ℝ} (hcv : c < v) :
    (∀ (i : Fin 2) (e : Fin 2 → Set.Icc c v) (a : Set.Icc c v),
      spClock c v i (update e i a) ≤ spClock c v i (update e i ⟨c, le_rfl, hcv.le⟩)) ∧
    (∀ (i : Fin 2) (a : Set.Icc c v), (a : ℝ) ≠ c → ∃ e : Fin 2 → Set.Icc c v,
      spClock c v i (update e i a) < spClock c v i (update e i ⟨c, le_rfl, hcv.le⟩)) ∧
    (∀ i, spClock c v i (fun _ => ⟨c, le_rfl, hcv.le⟩) = 0) ∧
    IsStageNash (spClock c v) ![⟨v, hcv.le, le_rfl⟩, ⟨c, le_rfl, hcv.le⟩] ∧
    spClock c v 1 ![⟨v, hcv.le, le_rfl⟩, ⟨c, le_rfl, hcv.le⟩] = v - c := by
  refine ⟨fun i e a => ?_, fun i a ha => ?_, fun i => ?_, ?_, ?_⟩
  · rw [spClock_update_self, spClock_update_self, spClockPay_cost (e (1 - i)).2.1]
    exact spClockPay_le (e (1 - i)).2.1
  · have hca : c < a := lt_of_le_of_ne a.2.1 (Ne.symm ha)
    refine ⟨fun _ => a, ?_⟩
    rw [spClock_update_self, spClock_update_self, spClockPay_cost a.2.1]
    simp only [spClockPay, lt_irrefl, ↓reduceIte]
    linarith
  · simp [spClock, spClockPay]
  · intro i
    revert i
    rw [Fin.forall_fin_two]
    refine ⟨fun a => ?_, fun a => ?_⟩
    · rw [spClock_update_self]
      have h1 : ((![⟨v, hcv.le, le_rfl⟩, ⟨c, le_rfl, hcv.le⟩] : Fin 2 → Set.Icc c v)
          (1 - 0) : ℝ) = c := rfl
      have h2 : ((![⟨v, hcv.le, le_rfl⟩, ⟨c, le_rfl, hcv.le⟩] : Fin 2 → Set.Icc c v)
          0 : ℝ) = v := rfl
      simp only [spClock, h1, h2]
      have := a.2.1
      unfold spClockPay; split_ifs <;> linarith
    · rw [spClock_update_self]
      have h1 : ((![⟨v, hcv.le, le_rfl⟩, ⟨c, le_rfl, hcv.le⟩] : Fin 2 → Set.Icc c v)
          (1 - 1) : ℝ) = v := rfl
      have h2 : ((![⟨v, hcv.le, le_rfl⟩, ⟨c, le_rfl, hcv.le⟩] : Fin 2 → Set.Icc c v)
          1 : ℝ) = c := rfl
      simp only [spClock, h1, h2]
      have := a.2.2
      unfold spClockPay; split_ifs <;> linarith
  · simp [spClock, spClockPay, hcv]

/-- The rotation scheme of footnote 44's repeated descending auction: in period `t` the seller
`t mod 2` is the designated winner and stays in the clock down to its cost (ready to match any
undercutting at once), the other quits at once at `v`. -/
noncomputable def spRot (c v : ℝ) (hcv : c ≤ v) (t : ℕ) : Fin 2 → Set.Icc c v := fun i =>
  if t % 2 = (i : ℕ) then ⟨c, le_rfl, hcv⟩ else ⟨v, hcv, le_rfl⟩

/-- **Footnote 44** (Tirole, p. 262; Milgrom 1985), the repeated descending auction: because a
deviation is observed at once and matched within the auction (the designated winner stays in
down to its cost), collusion at the monopoly price `v` is sustainable for EVERY discount factor
`δ ∈ [0, 1)`: the rotation scheme `spRot` (with reversion to both staying to cost after a
deviation) is a subgame-perfect equilibrium of the infinitely repeated clock auction (MWG's
`IsRepeatedSPNE`), and on its path the buyer pays `v` every period, the designated winner
earning `v − c`. (In contrast, the repeated sealed-bid auction is the repeated Bertrand game of
§6.3: collusion needs `δ` high enough, `claim_6_3_c`.) -/
theorem footnote_6_44_c {c v δ : ℝ} (hcv : c < v) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsRepeatedSPNE (spClock c v) δ
      (nashReversion (spRot c v hcv.le) (fun _ => ⟨c, le_rfl, hcv.le⟩)) ∧
    ∀ t (i : Fin 2), t % 2 = (i : ℕ) →
      spClock c v i (spRot c v hcv.le t) = v - c ∧
        spClock c v (1 - i) (spRot c v hcv.le t) = 0 := by
  have hb : ∀ i (x : Fin 2 → Set.Icc c v), |spClock c v i x| ≤ v - c := fun i x => by
    change |spClockPay c (x i) (x (1 - i))| ≤ v - c
    rw [abs_of_nonneg (spClockPay_nonneg (x i).2.1)]
    linarith [spClockPay_le (own := x i) (x (1 - i)).2.1, (x (1 - i)).2.2]
  have hn : ∀ i (x : Fin 2 → Set.Icc c v), 0 ≤ spClock c v i x := fun i x =>
    spClockPay_nonneg (x i).2.1
  have hrot : ∀ t (i : Fin 2), spClock c v i (spRot c v hcv.le t) =
      if t % 2 = (i : ℕ) then v - c else 0 := by
    intro t i
    have hm := Nat.mod_lt t (show 0 < 2 by norm_num)
    fin_cases i <;> rcases (by omega : t % 2 = 0 ∨ t % 2 = 1) with h | h <;>
      simp [spClock, spRot, spClockPay, h, hcv, not_lt.2 hcv.le, hcv.ne']
  have hstage : ∀ t, IsStageNash (spClock c v) (spRot c v hcv.le t) := by
    intro t i a
    rw [spClock_update_self, hrot]
    have hriv : ((spRot c v hcv.le t (1 - i)) : ℝ) = if t % 2 = (i : ℕ) then v else c := by
      have hm := Nat.mod_lt t (show 0 < 2 by norm_num)
      fin_cases i <;> rcases (by omega : t % 2 = 0 ∨ t % 2 = 1) with h | h <;> simp [spRot, h]
    rw [hriv]
    have ha1 := a.2.1
    have ha2 := a.2.2
    by_cases hti : t % 2 = (i : ℕ)
    · simp only [hti, ↓reduceIte]
      unfold spClockPay; split_ifs <;> linarith
    · simp only [hti, ↓reduceIte]
      unfold spClockPay; split_ifs <;> linarith
  have hqs : IsStageNash (spClock c v) (fun _ => ⟨c, le_rfl, hcv.le⟩) := by
    intro i a
    rw [spClock_update_self]
    simp only [spClock]
    have := a.2.1
    unfold spClockPay; split_ifs <;> linarith
  refine ⟨(nashReversion_spne_iff hδ0 hδ1 hb _ hqs).2 fun t i a _ => ?_, fun t i ht => ?_⟩
  · have h0 : spClock c v i (fun _ => ⟨c, le_rfl, hcv.le⟩) = 0 := by
      simp [spClock, spClockPay]
    rw [h0, zero_div, mul_zero, add_zero, pathValue_succ hδ0 hδ1 hb]
    have hpv : 0 ≤ pathValue (spClock c v) δ (spRot c v hcv.le) (t + 1) i :=
      tsum_nonneg fun n => mul_nonneg (pow_nonneg hδ0 n) (hn _ _)
    have := hstage t i a
    nlinarith
  · refine ⟨by rw [hrot]; simp [ht], ?_⟩
    rw [hrot]
    have hne : t % 2 ≠ ((1 - i : Fin 2) : ℕ) := by
      fin_cases i <;> simp_all
    simp [hne]

/-! ### Instances -/

/-- **Instance** of the price game with `D(p) = max{0, 10 − p}`, `c = 1`, `pᵐ = 11/2`
(`sg_instance`) and `α = 1/4`: for `δ = 9/10` the strategies with `T = 3` are an equilibrium and
those with `T = 2` are not; for `δ = 2/3` only `T = ∞` works. -/
theorem sp_instance :
    IsSpEquilibrium (bcLinDemand 10) cexC1 sgInstPm (1 / 4) (9 / 10) (3 : ℕ) ∧
      ¬ IsSpEquilibrium (bcLinDemand 10) cexC1 sgInstPm (1 / 4) (9 / 10) (2 : ℕ) ∧
      IsSpEquilibrium (bcLinDemand 10) cexC1 sgInstPm (1 / 4) (2 / 3) ⊤ ∧
      ∀ n : ℕ, ¬ IsSpEquilibrium (bcLinDemand 10) cexC1 sgInstPm (1 / 4) (2 / 3) n := by
  obtain ⟨hx, hpm, _, hval, _⟩ := sg_instance
  have hpm' : IsSaMonopolyPrice (bcLinDemand 10) (cexC1 : ℝ) (sgInstPm : ℝ) := hpm
  have hprof : 0 < saIndustryProfit (bcLinDemand 10) (cexC1 : ℝ) (sgInstPm : ℝ) := by
    change 0 < saIndustryProfit (bcLinDemand 10) 1 (11 / 2)
    rw [hval]
    norm_num
  have e := fun δ (h0 : (0 : ℝ) ≤ δ) (h1 : δ < 1) T =>
    sp_equilibrium_iff hx cexC1 sgInstPm hpm' hprof (α := 1 / 4) (δ := δ) (by norm_num)
      (by norm_num) h0 h1 T
  refine ⟨?_, ?_, ?_, fun n => ?_⟩
  · rw [e _ (by norm_num) (by norm_num), spPow_natCast]
    norm_num
  · rw [e _ (by norm_num) (by norm_num), spPow_natCast]
    norm_num
  · rw [e _ (by norm_num) (by norm_num), spPow_top]
    norm_num
  · rw [e _ (by norm_num) (by norm_num)]
    exact claim_6_7_g_boundary (by norm_num) (by norm_num) (by norm_num) n

/-- **Instance** of footnote 46: with the same data (`α = 1/4`, `δ = 9/10`), randomising the
punishment length between `2` and `3` with equal probabilities is an equilibrium, although the
integer length `2` is not (`sp_instance`). -/
theorem footnote_6_46_instance :
    IsSpOneShot (bcLinDemand 10) cexC1 sgInstPm (1 / 4) (9 / 10)
      (spRandVplus (1 / 4) (9 / 10) (saIndustryProfit (bcLinDemand 10) cexC1 sgInstPm) 2 (1 / 2))
      (spRandVminus (1 / 4) (9 / 10) (saIndustryProfit (bcLinDemand 10) cexC1 sgInstPm) 2
        (1 / 2)) := by
  obtain ⟨hx, hpm, _, hval, _⟩ := sg_instance
  have hprof : 0 < saIndustryProfit (bcLinDemand 10) (cexC1 : ℝ) (sgInstPm : ℝ) := by
    change 0 < saIndustryProfit (bcLinDemand 10) 1 (11 / 2)
    rw [hval]
    norm_num
  rw [footnote_6_46_equilibrium_iff hx cexC1 sgInstPm hpm hprof (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)]
  unfold spRHS
  rw [spPow_natCast, spPow_natCast]
  norm_num

/-- **Instance** of a symmetric Cournot output for Exercise 6.9: no noise (`θ = 1`),
`P(Q) = 1 − Q`, `c = 0`; then `q^c = 1/3`. -/
theorem sp_q_cournot_instance :
    IsSpCournot (MeasureTheory.Measure.dirac 1) (fun Q => 1 - Q) 0 (1 / 3) := by
  intro q
  unfold spQProfit
  rw [MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
  nlinarith [sq_nonneg (q - 1 / 3)]

end TIO.DynamicPriceCompetition

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Price rigidities: the alternating-move price game (Tirole, §6.4, pp. 253-256; §6.7.2.1-2)

**The model (p. 254).** Two firms sell perfect substitutes and move alternately: firm 1 at
odd, firm 2 at even periods, and a price is locked in for two periods. Prices lie in a finite
set `S`; `prof k h` is a firm's per-period profit when it charges `p_k` and its rival `p_h`. A
Markov reaction function is a (possibly mixed) map from the rival's committed price to a
distribution over own prices (`IsAmReaction`, the `α_hk` of §6.7.2.2; pure ones via `amPure`).
Against the rival's reaction `ρ`, a firm's decision problem at its decision dates has state
`p_h`. A deviation is ANY behaviour strategy (`IsAmBehaviour`: a distribution over own prices
for every history of prices and every committed rival price). Its objective `∑_t δᵗΠⁱ` is
`amPayoff`, the limit of the payoffs over the first `n` two-period cycles (`amJ`), which
exists for `0 ≤ δ < 1` (`amJ_tendsto`). `IsAmBestReply`: no behaviour strategy does better from
any history. `IsAmMPE`: Markov perfect equilibrium (each reaction a best reply to the other).

**Results.** Value `amValue` and the Bellman equation (`am_bellman`, uniqueness
`am_value_eq_of_fixed`); the Bellman characterisation of §6.4 (`claim_6_4_a`); the
one-period-deviation criterion (`claim_6_7_h` = `claim_6_4_b`), with the book's two steps:
(a) finite sequences, by induction on their length (`amJ_le_of_super`), (b) infinite ones, via
`δ < 1` (`amPayoff_le_of_super`). The system (6.17) (`IsEq617`, `eq_6_17_value`), and
`claim_6_7_i`: `(R, R)` is a symmetric MPE iff `(V, W, α)` solves (6.17)
(`eq_6_17_printed_counterexample`: with the printed `∑_k α_hk ≥ 1` this fails).

**The kinked-demand-curve example (§6.4.1).** `D(p) = 1 − p`, `c = 0`, `p_h = h/6`; firm profit
is MWG's Bertrand duopoly profit (`kdProfit`, `kd_profit_36`), Table 6.1 (`table_6_1`,
`kdReaction`). Exercise 6.10: the valuations (`exercise_6_10_values`), `α` (uniqueness
`exercise_6_10_alpha_unique`, limit `4/7` and sign `exercise_6_10_alpha`), and the equilibrium
for every `δ ∈ [5/9, 1)` (`exercise_6_10`, hence `claim_6_4_c`); the focal-price check
`claim_6_4_d`; Remark 1's numbers (`remark_6_4_1`); Remark 2's Edgeworth cycle is an MPE for
every `δ ∈ [3/5, 1)` (`claim_6_4_e`).

Departures (docs/corrections.md): equilibrium is checked at a firm's decision dates against all
behaviour strategies; (6.17) uses `∑_k α_hk = 1`; "δ close to 1" is made explicit (`δ ≥ 5/9`,
`δ ≥ 3/5`); Answer 6.10's `W₂` denominator is `1 − δ`.
-/

namespace TIO.DynamicPriceCompetition

open MWG.MarketPower Filter Topology

variable {S : Type*} [Fintype S]

/-! ### The model -/

/-- A (possibly mixed) **Markov reaction function** (Tirole, §6.7.2.2, p. 266): `α h k ≥ 0` is
the probability that a firm reacts to the rival's committed price `p_h` by charging `p_k`, and
`∑_k α h k = 1`. -/
def IsAmReaction (α : S → S → ℝ) : Prop := ∀ h, (∀ k, 0 ≤ α h k) ∧ ∑ k, α h k = 1

/-- A history at one of a firm's decision dates: the list (latest first) of the earlier pairs
(rival's committed price, own price chosen in reaction). -/
abbrev AmHist (S : Type*) := List (S × S)

/-- A **behaviour strategy** of a firm: at each of its decision dates, given the whole history of
prices and the rival's currently committed price, a probability distribution over its price. This
is the class of all (history-dependent, mixed) strategies. -/
def IsAmBehaviour (σ : AmHist S → S → S → ℝ) : Prop :=
  ∀ hist h, (∀ k, 0 ≤ σ hist h k) ∧ ∑ k, σ hist h k = 1

/-- The Markov strategy `α` as a behaviour strategy (Tirole, p. 254): it ignores the history. -/
def amMarkov (α : S → S → ℝ) : AmHist S → S → S → ℝ := fun _ h k => α h k

/-- The expected profit over one decision cycle (two periods) of a firm that charges `p_k`
against the rival's committed `p_h`, when the rival then reacts by `ρ`: `Π(p_k, p_h) +
δ ∑_ℓ ρ_{kℓ} Π(p_k, p_ℓ)` (Tirole, p. 254: the price is locked in for two periods). -/
def amReward (prof : S → S → ℝ) (δ : ℝ) (ρ : S → S → ℝ) (h k : S) : ℝ :=
  prof k h + δ * ∑ ℓ, ρ k ℓ * prof k ℓ

/-- Expected discounted profit over the first `n` decision cycles (`2n` periods) of a firm
using the behaviour strategy `σ` from the history `hist`, the rival being committed to `p_h`
and reacting by `ρ`. The objective `∑_t δᵗ Πⁱ(p_it, p_jt)` (p. 254) is its limit. -/
def amJ (prof : S → S → ℝ) (δ : ℝ) (ρ : S → S → ℝ) (σ : AmHist S → S → S → ℝ) :
    ℕ → AmHist S → S → ℝ
  | 0, _, _ => 0
  | n + 1, hist, h => ∑ k, σ hist h k *
      (amReward prof δ ρ h k + δ ^ 2 * ∑ ℓ, ρ k ℓ * amJ prof δ ρ σ n ((h, k) :: hist) ℓ)

/-- **The objective** (Tirole, p. 254): the expected present discounted value `∑_t δᵗΠⁱ` of
the behaviour strategy `σ` against the rival's reaction `ρ`, from the history `hist` with the
rival committed to `p_h` (the limit of `amJ`; it exists, `amJ_tendsto`). -/
noncomputable def amPayoff (prof : S → S → ℝ) (δ : ℝ) (ρ : S → S → ℝ)
    (σ : AmHist S → S → S → ℝ) (hist : AmHist S) (h : S) : ℝ :=
  limUnder atTop fun n => amJ prof δ ρ σ n hist h

/-- `amJ` for a Markov strategy, without the history. -/
def amJM (prof : S → S → ℝ) (δ : ℝ) (ρ α : S → S → ℝ) : ℕ → S → ℝ
  | 0, _ => 0
  | n + 1, h => ∑ k, α h k * (amReward prof δ ρ h k + δ ^ 2 * ∑ ℓ, ρ k ℓ * amJM prof δ ρ α n ℓ)

/-- The value `V(p_h)` of the Markov strategy `α` against `ρ` (Tirole, pp. 254, 266). -/
noncomputable def amValue (prof : S → S → ℝ) (δ : ℝ) (ρ α : S → S → ℝ) (h : S) : ℝ :=
  amPayoff prof δ ρ (amMarkov α) [] h

/-- `α` is a **best reply** to the rival's Markov reaction `ρ`: from every history and every
committed rival price, no behaviour strategy (history-dependent, mixed) does better. -/
def IsAmBestReply (prof : S → S → ℝ) (δ : ℝ) (ρ α : S → S → ℝ) : Prop :=
  ∀ σ, IsAmBehaviour σ → ∀ hist h,
    amPayoff prof δ ρ σ hist h ≤ amPayoff prof δ ρ (amMarkov α) hist h

/-- **Markov perfect equilibrium** (Tirole, p. 254): a pair of Markov reaction functions, each a
best reply to the other at every decision date (firm `i`'s profit is `profᵢ (own) (rival)`). -/
def IsAmMPE (prof₁ prof₂ : S → S → ℝ) (δ : ℝ) (α₁ α₂ : S → S → ℝ) : Prop :=
  IsAmReaction α₁ ∧ IsAmReaction α₂ ∧ IsAmBestReply prof₁ δ α₂ α₁ ∧ IsAmBestReply prof₂ δ α₁ α₂

/-! ### Weighted averages -/

theorem am_wavg_abs_le {w f : S → ℝ} {c : ℝ} (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    (hf : ∀ k, |f k| ≤ c) : |∑ k, w k * f k| ≤ c := by
  calc |∑ k, w k * f k| ≤ ∑ k, |w k * f k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, w k * c := Finset.sum_le_sum fun k _ => by
        rw [abs_mul, abs_of_nonneg (hw0 k)]; exact mul_le_mul_of_nonneg_left (hf k) (hw0 k)
    _ = c := by rw [← Finset.sum_mul, hw1, one_mul]

theorem am_wavg_le {w f g : S → ℝ} (hw0 : ∀ k, 0 ≤ w k) (hfg : ∀ k, f k ≤ g k) :
    ∑ k, w k * f k ≤ ∑ k, w k * g k :=
  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hfg k) (hw0 k)

theorem am_wavg_add_const {w f : S → ℝ} (hw1 : ∑ k, w k = 1) (c : ℝ) :
    ∑ k, w k * (f k + c) = ∑ k, w k * f k + c := by
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]

/-! ### Existence of the payoff -/

/-- A bound on the one-cycle rewards. -/
def amBound (prof : S → S → ℝ) (δ : ℝ) (ρ : S → S → ℝ) : ℝ :=
  ∑ h, ∑ k, |amReward prof δ ρ h k|

theorem amReward_abs_le (prof : S → S → ℝ) (δ : ℝ) (ρ : S → S → ℝ) (h k : S) :
    |amReward prof δ ρ h k| ≤ amBound prof δ ρ :=
  (Finset.single_le_sum (f := fun k => |amReward prof δ ρ h k|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ k)).trans
    (Finset.single_le_sum (f := fun h => ∑ k, |amReward prof δ ρ h k|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ h))

theorem amJ_succ_sub {prof : S → S → ℝ} {δ : ℝ} {ρ : S → S → ℝ} {σ : AmHist S → S → S → ℝ}
    (hσ : IsAmBehaviour σ) (hρ : IsAmReaction ρ) (n : ℕ) :
    ∀ hist h, |amJ prof δ ρ σ (n + 1) hist h - amJ prof δ ρ σ n hist h|
      ≤ amBound prof δ ρ * (δ ^ 2) ^ n := by
  induction n with
  | zero =>
    intro hist h
    simp only [amJ, mul_zero, Finset.sum_const_zero, add_zero, sub_zero, pow_zero, mul_one]
    exact am_wavg_abs_le (hσ hist h).1 (hσ hist h).2 fun k => amReward_abs_le prof δ ρ h k
  | succ n ih =>
    intro hist h
    have e : amJ prof δ ρ σ (n + 1 + 1) hist h - amJ prof δ ρ σ (n + 1) hist h =
        ∑ k, σ hist h k * (δ ^ 2 * ∑ ℓ, ρ k ℓ * (amJ prof δ ρ σ (n + 1) ((h, k) :: hist) ℓ -
          amJ prof δ ρ σ n ((h, k) :: hist) ℓ)) := by
      simp only [amJ, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [mul_sub, Finset.sum_sub_distrib]; ring
    rw [e]
    refine am_wavg_abs_le (hσ hist h).1 (hσ hist h).2 fun k => ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg δ)]
    calc _ ≤ δ ^ 2 * (amBound prof δ ρ * (δ ^ 2) ^ n) := mul_le_mul_of_nonneg_left
          (am_wavg_abs_le (hρ k).1 (hρ k).2 fun ℓ => ih _ _) (sq_nonneg δ)
      _ = _ := by ring

/-- The finite-horizon payoffs converge, so the objective `∑ δᵗΠⁱ` is well defined for every
behaviour strategy when `0 ≤ δ < 1`. -/
theorem amJ_tendsto {prof : S → S → ℝ} {δ : ℝ} {ρ : S → S → ℝ} {σ : AmHist S → S → S → ℝ}
    (hσ : IsAmBehaviour σ) (hρ : IsAmReaction ρ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hist : AmHist S) (h : S) :
    Tendsto (fun n => amJ prof δ ρ σ n hist h) atTop (𝓝 (amPayoff prof δ ρ σ hist h)) := by
  have hr : δ ^ 2 < 1 := by nlinarith
  have hc : CauchySeq fun n => amJ prof δ ρ σ n hist h := by
    refine cauchySeq_of_le_geometric (δ ^ 2) (amBound prof δ ρ) hr fun n => ?_
    rw [Real.dist_eq, abs_sub_comm]; exact amJ_succ_sub hσ hρ n hist h
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  exact tendsto_nhds_limUnder ⟨a, ha⟩

theorem amMarkov_behaviour {α : S → S → ℝ} (hα : IsAmReaction α) :
    IsAmBehaviour (amMarkov α) := fun _ h => hα h

theorem amJ_markov (prof : S → S → ℝ) (δ : ℝ) (ρ α : S → S → ℝ) (n : ℕ) :
    ∀ hist h, amJ prof δ ρ (amMarkov α) n hist h = amJM prof δ ρ α n h := by
  induction n with
  | zero => intro _ _; rfl
  | succ n ih => intro hist h; simp only [amJ, amJM, amMarkov, ih]

theorem amPayoff_markov (prof : S → S → ℝ) (δ : ℝ) (ρ α : S → S → ℝ) (hist : AmHist S) (h : S) :
    amPayoff prof δ ρ (amMarkov α) hist h = amValue prof δ ρ α h := by
  simp only [amValue, amPayoff, amJ_markov]

theorem amJM_tendsto {prof : S → S → ℝ} {δ : ℝ} {ρ α : S → S → ℝ} (hα : IsAmReaction α)
    (hρ : IsAmReaction ρ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (h : S) :
    Tendsto (fun n => amJM prof δ ρ α n h) atTop (𝓝 (amValue prof δ ρ α h)) := by
  have := amJ_tendsto (prof := prof) (amMarkov_behaviour hα) hρ hδ0 hδ1 [] h
  have e := funext fun n => amJ_markov prof δ ρ α n [] h
  rw [e] at this
  exact this

/-! ### The Bellman equation -/

/-- **Bellman equation** for a Markov strategy (Tirole, p. 254): `V(p_h) = ∑_k α_hk [Π(p_k, p_h) +
δ∑_ℓ ρ_kℓ Π(p_k, p_ℓ) + δ² ∑_ℓ ρ_kℓ V(p_ℓ)]`. -/
theorem am_bellman {prof : S → S → ℝ} {δ : ℝ} {ρ α : S → S → ℝ} (hα : IsAmReaction α)
    (hρ : IsAmReaction ρ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (h : S) :
    amValue prof δ ρ α h = ∑ k, α h k *
      (amReward prof δ ρ h k + δ ^ 2 * ∑ ℓ, ρ k ℓ * amValue prof δ ρ α ℓ) := by
  have h1 := (amJM_tendsto (prof := prof) hα hρ hδ0 hδ1 h).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => amJM prof δ ρ α (n + 1) h) atTop (𝓝 (∑ k, α h k *
      (amReward prof δ ρ h k + δ ^ 2 * ∑ ℓ, ρ k ℓ * amValue prof δ ρ α ℓ))) := by
    simp only [amJM]
    exact tendsto_finsetSum _ fun k _ => (tendsto_const_nhds.add ((tendsto_finsetSum _
      fun ℓ _ => (amJM_tendsto hα hρ hδ0 hδ1 ℓ).const_mul _).const_mul _)).const_mul _
  exact tendsto_nhds_unique h1 h2

/-- A fixed point of the Bellman equation of `α` IS the value of `α` (uniqueness). -/
theorem am_value_eq_of_fixed {prof : S → S → ℝ} {δ : ℝ} {ρ α : S → S → ℝ} {V : S → ℝ}
    (hα : IsAmReaction α) (hρ : IsAmReaction ρ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hV : ∀ h, V h = ∑ k, α h k * (amReward prof δ ρ h k + δ ^ 2 * ∑ ℓ, ρ k ℓ * V ℓ)) (h : S) :
    amValue prof δ ρ α h = V h := by
  have hr : δ ^ 2 < 1 := by nlinarith
  have hb : ∀ n h, |amJM prof δ ρ α n h - V h| ≤ (∑ h, |V h|) * (δ ^ 2) ^ n := by
    intro n
    induction n with
    | zero =>
      intro h
      simp only [amJM, zero_sub, abs_neg, pow_zero, mul_one]
      exact Finset.single_le_sum (f := fun h => |V h|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ h)
    | succ n ih =>
      intro h
      have e : amJM prof δ ρ α (n + 1) h - V h = ∑ k, α h k *
          (δ ^ 2 * ∑ ℓ, ρ k ℓ * (amJM prof δ ρ α n ℓ - V ℓ)) := by
        rw [hV h]
        simp only [amJM, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [mul_sub, Finset.sum_sub_distrib]; ring
      rw [e]
      refine am_wavg_abs_le (hα h).1 (hα h).2 fun k => ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg δ)]
      calc _ ≤ δ ^ 2 * ((∑ h, |V h|) * (δ ^ 2) ^ n) := mul_le_mul_of_nonneg_left
            (am_wavg_abs_le (hρ k).1 (hρ k).2 fun ℓ => ih ℓ) (sq_nonneg δ)
        _ = _ := by ring
  have ht : Tendsto (fun n => amJM prof δ ρ α n h) atTop (𝓝 (V h)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg δ) hr).const_mul
        (∑ h, |V h|))
    rw [Real.dist_eq]; exact hb n h
  exact tendsto_nhds_unique (amJM_tendsto hα hρ hδ0 hδ1 h) ht

/-! ### The one-period-deviation criterion -/

/-- **Step (a) of §6.7.2.1** (finite sequences of deviations, by induction on their length): if
`U` has no profitable one-period deviation (`U` is a super-solution of the Bellman equation),
the first `n` cycles of any behaviour strategy earn at most `U(p_h) + δ²ⁿM`. -/
theorem amJ_le_of_super {prof : S → S → ℝ} {δ : ℝ} {ρ : S → S → ℝ}
    {σ : AmHist S → S → S → ℝ} {U : S → ℝ} {M : ℝ} (hσ : IsAmBehaviour σ) (hρ : IsAmReaction ρ)
    (hU : ∀ h k, amReward prof δ ρ h k + δ ^ 2 * ∑ ℓ, ρ k ℓ * U ℓ ≤ U h)
    (hM : ∀ h, -U h ≤ M) (n : ℕ) :
    ∀ hist h, amJ prof δ ρ σ n hist h ≤ U h + (δ ^ 2) ^ n * M := by
  induction n with
  | zero => intro hist h; simp only [amJ, pow_zero, one_mul]; linarith [hM h]
  | succ n ih =>
    intro hist h
    calc amJ prof δ ρ σ (n + 1) hist h
        ≤ ∑ k, σ hist h k * ((amReward prof δ ρ h k + δ ^ 2 * ∑ ℓ, ρ k ℓ * U ℓ) +
            (δ ^ 2) ^ (n + 1) * M) := by
          refine am_wavg_le (hσ hist h).1 fun k => ?_
          have := am_wavg_le (hρ k).1 fun ℓ => ih ((h, k) :: hist) ℓ
          rw [am_wavg_add_const (hρ k).2] at this
          have h2 := mul_le_mul_of_nonneg_left this (sq_nonneg δ)
          have e : (δ ^ 2) ^ (n + 1) * M = δ ^ 2 * ((δ ^ 2) ^ n * M) := by ring
          rw [e]
          linarith
      _ ≤ ∑ k, σ hist h k * (U h + (δ ^ 2) ^ (n + 1) * M) :=
          am_wavg_le (hσ hist h).1 fun k => by linarith [hU h k]
      _ = U h + (δ ^ 2) ^ (n + 1) * M := by
          rw [← Finset.sum_mul, (hσ hist h).2, one_mul]

/-- **Step (b) of §6.7.2.1** (infinite sequences of deviations, via `δ < 1`): a super-solution
`U` bounds the payoff of every behaviour strategy. -/
theorem amPayoff_le_of_super {prof : S → S → ℝ} {δ : ℝ} {ρ : S → S → ℝ}
    {σ : AmHist S → S → S → ℝ} {U : S → ℝ} (hσ : IsAmBehaviour σ) (hρ : IsAmReaction ρ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hU : ∀ h k, amReward prof δ ρ h k + δ ^ 2 * ∑ ℓ, ρ k ℓ * U ℓ ≤ U h) (hist : AmHist S)
    (h : S) : amPayoff prof δ ρ σ hist h ≤ U h := by
  have hr : δ ^ 2 < 1 := by nlinarith
  have hM : ∀ h, -U h ≤ ∑ h, |U h| := fun h => (neg_le_abs (U h)).trans
    (Finset.single_le_sum (f := fun h => |U h|) (fun _ _ => abs_nonneg _) (Finset.mem_univ h))
  have ht : Tendsto (fun n => U h + (δ ^ 2) ^ n * ∑ h, |U h|) atTop (𝓝 (U h)) := by
    simpa using tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg δ)
      hr).mul_const (∑ h, |U h|))
  exact le_of_tendsto_of_tendsto' (amJ_tendsto hσ hρ hδ0 hδ1 hist h) ht
    fun n => amJ_le_of_super hσ hρ hU hM n hist h

/-- The one-period deviation to `p_k` at the current date, conforming to `α` afterwards. -/
def amOneDev [DecidableEq S] (α : S → S → ℝ) (k : S) : AmHist S → S → S → ℝ :=
  fun hist h k' => if hist.isEmpty then (if k' = k then 1 else 0) else α h k'

omit [Fintype S] in
theorem amOneDev_behaviour [Fintype S] [DecidableEq S] {α : S → S → ℝ} (hα : IsAmReaction α)
    (k : S) : IsAmBehaviour (amOneDev α k) := by
  intro hist h
  cases hist with
  | nil => refine ⟨fun k' => ?_, ?_⟩ <;> simp [amOneDev]; split_ifs <;> norm_num
  | cons a t => simpa [amOneDev] using hα h

theorem amJ_oneDev_cons [DecidableEq S] (prof : S → S → ℝ) (δ : ℝ) (ρ α : S → S → ℝ) (k : S)
    (n : ℕ) : ∀ a hist h, amJ prof δ ρ (amOneDev α k) n (a :: hist) h = amJM prof δ ρ α n h := by
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih => intro a hist h; simp only [amJ, amJM, amOneDev, List.isEmpty_cons, ih]; rfl

/-- The payoff of the one-period deviation to `p_k`: `Π(p_k,p_h) + δ∑ρΠ + δ²∑_ℓ ρ_kℓ V(p_ℓ)`. -/
theorem amPayoff_oneDev [DecidableEq S] {prof : S → S → ℝ} {δ : ℝ} {ρ α : S → S → ℝ}
    (hα : IsAmReaction α) (hρ : IsAmReaction ρ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (h k : S) :
    amPayoff prof δ ρ (amOneDev α k) [] h =
      amReward prof δ ρ h k + δ ^ 2 * ∑ ℓ, ρ k ℓ * amValue prof δ ρ α ℓ := by
  have h1 := (amJ_tendsto (prof := prof) (amOneDev_behaviour hα k) hρ hδ0 hδ1 [] h).comp
    (tendsto_add_atTop_nat 1)
  have e : (fun n => amJ prof δ ρ (amOneDev α k) n [] h) ∘ (fun n => n + 1) =
      fun n => amReward prof δ ρ h k + δ ^ 2 * ∑ ℓ, ρ k ℓ * amJM prof δ ρ α n ℓ := by
    funext n
    simp [amJ, amOneDev, amJ_oneDev_cons]
  rw [e] at h1
  exact tendsto_nhds_unique h1 (tendsto_const_nhds.add ((tendsto_finsetSum _
    fun ℓ _ => (amJM_tendsto hα hρ hδ0 hδ1 ℓ).const_mul _).const_mul _))

/-- **The one-period-deviation criterion** (Tirole, §6.7.2.1, p. 265): the Markov strategy `α`
is a best reply to `ρ` against ALL behaviour strategies (history-dependent, mixed, deviating at
any finite or infinite set of dates) iff no one-period deviation is profitable:
`Π(p_k,p_h) + δ∑_ℓρ_kℓΠ(p_k,p_ℓ) + δ²∑_ℓ ρ_kℓ V(p_ℓ) ≤ V(p_h)` for all `h, k`. Necessity is
`amPayoff_oneDev`; sufficiency is steps (a) `amJ_le_of_super` and (b) `amPayoff_le_of_super`. -/
theorem claim_6_7_h {prof : S → S → ℝ} {δ : ℝ} {ρ α : S → S → ℝ}
    (hα : IsAmReaction α) (hρ : IsAmReaction ρ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsAmBestReply prof δ ρ α ↔ ∀ h k,
      amReward prof δ ρ h k + δ ^ 2 * ∑ ℓ, ρ k ℓ * amValue prof δ ρ α ℓ ≤ amValue prof δ ρ α h := by
  classical
  constructor
  · intro hbr h k
    have := hbr _ (amOneDev_behaviour hα k) [] h
    rwa [amPayoff_oneDev hα hρ hδ0 hδ1, amPayoff_markov] at this
  · intro hU σ hσ hist h
    rw [amPayoff_markov]
    exact amPayoff_le_of_super hσ hρ hδ0 hδ1 hU hist h

/-- **The one-period-deviation criterion** as stated in §6.4 (Tirole, p. 254): necessary and
sufficient for equilibrium (the same statement as `claim_6_7_h`). -/
theorem claim_6_4_b {prof : S → S → ℝ} {δ : ℝ} {ρ α : S → S → ℝ}
    (hα : IsAmReaction α) (hρ : IsAmReaction ρ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsAmBestReply prof δ ρ α ↔ ∀ h k,
      amReward prof δ ρ h k + δ ^ 2 * ∑ ℓ, ρ k ℓ * amValue prof δ ρ α ℓ ≤ amValue prof δ ρ α h :=
  claim_6_7_h hα hρ hδ0 hδ1

/-! ### Scale invariance -/

theorem amJ_mul (prof : S → S → ℝ) (c δ : ℝ) (ρ : S → S → ℝ) (σ : AmHist S → S → S → ℝ)
    (n : ℕ) : ∀ hist h, amJ (fun k h => c * prof k h) δ ρ σ n hist h =
      c * amJ prof δ ρ σ n hist h := by
  induction n with
  | zero => intro _ _; simp [amJ]
  | succ n ih =>
    intro hist h
    simp only [amJ, amReward, ih]
    rw [Finset.mul_sum (s := Finset.univ) (a := c)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e1 : ∑ ℓ, ρ k ℓ * (c * prof k ℓ) = c * ∑ ℓ, ρ k ℓ * prof k ℓ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have e2 : ∑ ℓ, ρ k ℓ * (c * amJ prof δ ρ σ n ((h, k) :: hist) ℓ) =
        c * ∑ ℓ, ρ k ℓ * amJ prof δ ρ σ n ((h, k) :: hist) ℓ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e1, e2]; ring

theorem amPayoff_mul {prof : S → S → ℝ} {c δ : ℝ} {ρ : S → S → ℝ} {σ : AmHist S → S → S → ℝ}
    (hσ : IsAmBehaviour σ) (hρ : IsAmReaction ρ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hist : AmHist S)
    (h : S) : amPayoff (fun k h => c * prof k h) δ ρ σ hist h = c * amPayoff prof δ ρ σ hist h := by
  have h1 := amJ_tendsto (prof := fun k h => c * prof k h) hσ hρ hδ0 hδ1 hist h
  simp only [amJ_mul] at h1
  exact tendsto_nhds_unique h1 ((amJ_tendsto hσ hρ hδ0 hδ1 hist h).const_mul c)

/-- Multiplying all profits by `c > 0` (e.g. Tirole's "all profits multiplied by 36", p. 255)
does not change best replies. -/
theorem amBestReply_mul_iff {prof : S → S → ℝ} {c δ : ℝ} {ρ α : S → S → ℝ} (hc : 0 < c)
    (hα : IsAmReaction α) (hρ : IsAmReaction ρ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsAmBestReply (fun k h => c * prof k h) δ ρ α ↔ IsAmBestReply prof δ ρ α := by
  constructor
  · intro hb σ hσ hist h
    have := hb σ hσ hist h
    rwa [amPayoff_mul hσ hρ hδ0 hδ1, amPayoff_mul (amMarkov_behaviour hα) hρ hδ0 hδ1,
      mul_le_mul_iff_right₀ hc] at this
  · intro hb σ hσ hist h
    rw [amPayoff_mul hσ hρ hδ0 hδ1, amPayoff_mul (amMarkov_behaviour hα) hρ hδ0 hδ1]
    exact mul_le_mul_of_nonneg_left (hb σ hσ hist h) hc.le

/-! ### Pure reaction functions and the Bellman equation of §6.4 -/

/-- A pure Markov reaction function `R` as a degenerate distribution. -/
def amPure [DecidableEq S] (R : S → S) : S → S → ℝ := fun h k => if R h = k then 1 else 0

theorem amPure_reaction [DecidableEq S] (R : S → S) : IsAmReaction (amPure R) := by
  intro h; refine ⟨fun k => ?_, ?_⟩ <;> simp only [amPure]
  · split_ifs <;> norm_num
  · simp

theorem amPure_sum [DecidableEq S] (R : S → S) (h : S) (f : S → ℝ) :
    ∑ k, amPure R h k * f k = f (R h) := by
  simp [amPure]

/-- **Claim** (Tirole, §6.4, p. 254): in a Markov perfect equilibrium `(R₁, R₂)` in pure
strategies, firm 1's value `V¹(p₂)` of reacting to `p₂` is
`max_{p₁} [Π¹(p₁,p₂) + δΠ¹(p₁,R₂(p₁)) + δ²V¹(R₂(p₁))]`, where `V¹(R₂(p₁)) = Π¹(R₁(R₂(p₁)),R₂(p₁))
+ ⋯` is the value of following `R₁` from `R₂(p₁)` on, and `R₁(p₂)` attains the maximum for all
`p₂`. (The converse is `claim_6_4_b`.) -/
theorem claim_6_4_a [DecidableEq S] {prof₁ prof₂ : S → S → ℝ} {δ : ℝ} {R₁ R₂ : S → S}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (heq : IsAmMPE prof₁ prof₂ δ (amPure R₁) (amPure R₂)) (h : S) :
    IsGreatest (Set.range fun k => prof₁ k h + δ * prof₁ k (R₂ k) +
        δ ^ 2 * amValue prof₁ δ (amPure R₂) (amPure R₁) (R₂ k))
      (amValue prof₁ δ (amPure R₂) (amPure R₁) h) ∧
    amValue prof₁ δ (amPure R₂) (amPure R₁) h = prof₁ (R₁ h) h + δ * prof₁ (R₁ h) (R₂ (R₁ h)) +
        δ ^ 2 * amValue prof₁ δ (amPure R₂) (amPure R₁) (R₂ (R₁ h)) := by
  have hb := (claim_6_7_h (prof := prof₁) (amPure_reaction R₁) (amPure_reaction R₂) hδ0
    hδ1).1 heq.2.2.1
  have hv := am_bellman (prof := prof₁) (amPure_reaction R₁) (amPure_reaction R₂) hδ0 hδ1 h
  simp only [amPure_sum, amReward] at hb hv
  refine ⟨⟨⟨R₁ h, hv.symm⟩, ?_⟩, hv⟩
  rintro _ ⟨k, rfl⟩
  exact hb h k

/-! ### The dynamic programming equations (6.17) -/

/-- The value `W_k` of a firm committed to `p_k` whose rival is about to react (Tirole, p. 266):
`W_k = ∑_ℓ α_kℓ [Π(p_k, p_ℓ) + δ V_ℓ]`. -/
def amW (prof : S → S → ℝ) (δ : ℝ) (α : S → S → ℝ) (V : S → ℝ) (k : S) : ℝ :=
  ∑ ℓ, α k ℓ * (prof k ℓ + δ * V ℓ)

theorem amW_rel (prof : S → S → ℝ) (δ : ℝ) (α : S → S → ℝ) (V : S → ℝ) (h k : S) :
    prof k h + δ * amW prof δ α V k = amReward prof δ α h k + δ ^ 2 * ∑ ℓ, α k ℓ * V ℓ := by
  have e : amW prof δ α V k = ∑ ℓ, α k ℓ * prof k ℓ + δ * ∑ ℓ, α k ℓ * V ℓ := by
    simp only [amW, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun ℓ _ => by ring
  rw [e, amReward]; ring

/-- **The system (6.17)** (Tirole, p. 266), with `∑_k α_hk = 1` (the definition of `α`, p. 266;
the display prints `≥ 1`, see `eq_6_17_printed_counterexample`). -/
def IsEq617 (prof : S → S → ℝ) (δ : ℝ) (V W : S → ℝ) (α : S → S → ℝ) : Prop :=
  (∀ h, V h = ∑ k, α h k * (prof k h + δ * W k)) ∧
  (∀ k, W k = ∑ ℓ, α k ℓ * (prof k ℓ + δ * V ℓ)) ∧
  (∀ h k, (V h - prof k h - δ * W k) * α h k = 0) ∧
  (∀ h k, prof k h + δ * W k ≤ V h) ∧ (∀ h, ∑ k, α h k = 1) ∧ ∀ h k, 0 ≤ α h k

/-- The `V` of a solution of (6.17) is the value function of the Markov chain `α` and `W` is the
rival's value `amW` (Tirole, p. 266: "the first two equations simply use the definitions"). -/
theorem eq_6_17_value {prof : S → S → ℝ} {δ : ℝ} {V W : S → ℝ} {α : S → S → ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hs : IsEq617 prof δ V W α) :
    (∀ h, amValue prof δ α α h = V h) ∧ ∀ k, W k = amW prof δ α V k := by
  obtain ⟨h1, h2, -, -, h5, h6⟩ := hs
  have hα : IsAmReaction α := fun h => ⟨h6 h, h5 h⟩
  have hW : ∀ k, W k = amW prof δ α V k := h2
  refine ⟨fun h => am_value_eq_of_fixed hα hα hδ0 hδ1 (fun h => ?_) h, hW⟩
  rw [h1 h]
  exact Finset.sum_congr rfl fun k _ => by rw [hW k, amW_rel]

/-- In (6.17) the complementary-slackness condition follows from the others. -/
theorem isEq617_of {prof : S → S → ℝ} {δ : ℝ} {V W : S → ℝ} {α : S → S → ℝ}
    (h1 : ∀ h, V h = ∑ k, α h k * (prof k h + δ * W k))
    (h2 : ∀ k, W k = ∑ ℓ, α k ℓ * (prof k ℓ + δ * V ℓ))
    (h4 : ∀ h k, prof k h + δ * W k ≤ V h) (h5 : ∀ h, ∑ k, α h k = 1)
    (h6 : ∀ h k, 0 ≤ α h k) : IsEq617 prof δ V W α := by
  refine ⟨h1, h2, fun h k => ?_, h4, h5, h6⟩
  have hz : ∑ k, α h k * (V h - (prof k h + δ * W k)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h5 h, one_mul]
    rw [← h1 h, sub_self]
  have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
    mul_nonneg (h6 h k) (sub_nonneg.2 (h4 h k))).1 hz k (Finset.mem_univ k)
  linarith

/-- **Claim** (Tirole, §6.7.2.2, pp. 265-266): `(R, R)` is a symmetric Markov perfect
equilibrium (against all behaviour-strategy deviations) iff `(V, W, α)` solves (6.17)
(`IsEq617`, with `∑_k α_hk = 1`). -/
theorem claim_6_7_i {prof : S → S → ℝ} {δ : ℝ} {α : S → S → ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsAmMPE prof prof δ α α ↔ ∃ V W, IsEq617 prof δ V W α := by
  constructor
  · rintro ⟨hα, -, hb, -⟩
    have hc := (claim_6_7_h hα hα hδ0 hδ1).1 hb
    set V := amValue prof δ α α
    have h4 : ∀ h k, prof k h + δ * amW prof δ α V k ≤ V h := fun h k => by
      rw [amW_rel]; exact hc h k
    have h1 : ∀ h, V h = ∑ k, α h k * (prof k h + δ * amW prof δ α V k) := fun h =>
      (am_bellman hα hα hδ0 hδ1 h).trans (Finset.sum_congr rfl fun k _ => by rw [amW_rel])
    refine ⟨V, amW prof δ α V, h1, fun _ => rfl, fun h k => ?_, h4, fun h => (hα h).2,
      fun h k => (hα h).1 k⟩
    have hz : ∑ k, α h k * (V h - (prof k h + δ * amW prof δ α V k)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hα h).2, one_mul]
      rw [← h1 h, sub_self]
    have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg ((hα h).1 k) (sub_nonneg.2 (h4 h k))).1 hz k (Finset.mem_univ k)
    linarith
  · rintro ⟨V, W, hs⟩
    obtain ⟨hv, hw⟩ := eq_6_17_value hδ0 hδ1 hs
    obtain ⟨-, -, -, h4, h5, h6⟩ := hs
    have hα : IsAmReaction α := fun h => ⟨h6 h, h5 h⟩
    refine ⟨hα, hα, (claim_6_7_h hα hα hδ0 hδ1).2 fun h k => ?_, ?_⟩
    · have e : ∀ ℓ, amValue prof δ α α ℓ = V ℓ := hv
      simp only [e]
      rw [← amW_rel, ← hw k]; exact h4 h k
    · have e : ∀ ℓ, amValue prof δ α α ℓ = V ℓ := hv
      refine (claim_6_7_h hα hα hδ0 hδ1).2 fun h k => ?_
      simp only [e]
      rw [← amW_rel, ← hw k]; exact h4 h k

/-- (6.17) as printed, with `∑_k α_hk ≥ 1` in place of `= 1`, does not characterise reaction
functions: with one price and zero profits, `V = W = 0` and `α = 2` solve the printed system,
but `α` is not a probability distribution. -/
theorem eq_6_17_printed_counterexample :
    let α : Unit → Unit → ℝ := fun _ _ => 2
    let V : Unit → ℝ := fun _ => 0
    (∀ h, V h = ∑ k, α h k * ((fun _ _ => (0 : ℝ)) k h + (1 / 2) * V k)) ∧
    (∀ h k, (V h - 0 - (1 / 2) * V k) * α h k = 0) ∧
    (∀ h k, (0 : ℝ) + (1 / 2) * V k ≤ V h) ∧ (∀ h, 1 ≤ ∑ k, α h k) ∧ (∀ h k, 0 ≤ α h k) ∧
    ¬ IsAmReaction α := by
  intro α V
  refine ⟨fun _ => by simp [α, V], fun _ _ => by simp [V], fun _ _ => by simp [V],
    fun _ => by simp [α], fun _ _ => by simp [α], fun h => ?_⟩
  have := (h ()).2
  simp [α] at this

/-! ### The kinked-demand-curve example (§6.4.1, Table 6.1) -/

/-- The price grid `p_h = h/6`, `h = 0, …, 6` (Tirole, p. 254). -/
noncomputable def kdPrice (h : Fin 7) : ℝ := ((h : ℕ) : ℝ) / 6

/-- Firm profit `Π(p_k, p_h)` with `D(p) = 1 − p`, `c = 0` and perfect substitutes: MWG's
Bertrand duopoly profit (`bertrandProfit`), demand split equally at equal prices. -/
noncomputable def kdProfit (k h : Fin 7) : ℝ :=
  bertrandProfit (fun p => 1 - p) 0 ![kdPrice k, kdPrice h] 0

/-- `36 Π(p_k, p_h)`: `k(6 − k)` if `k < h`, half of it if `k = h`, `0` if `k > h`. -/
noncomputable def kd36 (k h : Fin 7) : ℝ :=
  if k < h then ((k : ℕ) : ℝ) * (6 - ((k : ℕ) : ℝ))
  else if k = h then ((k : ℕ) : ℝ) * (6 - ((k : ℕ) : ℝ)) / 2 else 0

theorem kd_profit_36 (k h : Fin 7) : 36 * kdProfit k h = kd36 k h := by
  unfold kdProfit bertrandProfit
  rw [bertrandSales_duopoly]
  fin_cases k <;> fin_cases h <;> norm_num [kdPrice, kd36]

theorem kdProfit_eq : kdProfit = fun k h => (1 / 36) * kd36 k h := by
  funext k h; rw [← kd_profit_36]; ring

/-- **Table 6.1, right-hand column** (Tirole, p. 255): the industry profit `36Π(p_h) = h(6 − h)`
when the lowest price is `p_h` (`0, 5, 8, 9, 8, 5, 0` for `h = 0, …, 6`), equal to the sum of the
two firms' profits when both charge `p_h`; `p_0 = 0` is the competitive price and `p_3 = 1/2` the
monopoly price (`36Π(p_h) ≤ 36Π(p_3) = 9`). -/
theorem table_6_1 :
    (∀ h : Fin 7, 36 * (kdPrice h * (1 - kdPrice h)) = ((h : ℕ) : ℝ) * (6 - ((h : ℕ) : ℝ))) ∧
    (∀ h : Fin 7, 36 * (kdProfit h h + kdProfit h h) = 36 * (kdPrice h * (1 - kdPrice h))) ∧
    (fun h : Fin 7 => 36 * (kdPrice h * (1 - kdPrice h))) = ![0, 5, 8, 9, 8, 5, 0] ∧
    kdPrice 0 = 0 ∧ kdPrice 3 = 1 / 2 ∧
    ∀ h : Fin 7, kdPrice h * (1 - kdPrice h) ≤ kdPrice 3 * (1 - kdPrice 3) := by
  refine ⟨fun h => by simp only [kdPrice]; ring, fun h => ?_, ?_, by simp [kdPrice], ?_, ?_⟩
  · rw [mul_add, kd_profit_36]; fin_cases h <;> norm_num [kd36, kdPrice]
  · funext h; fin_cases h <;> norm_num [kdPrice]
  · norm_num [kdPrice]
  · intro h; fin_cases h <;> norm_num [kdPrice]

/-- **Table 6.1** (Tirole, p. 255): the symmetric reaction function `R(p₆) = R(p₅) = R(p₄) =
R(p₃) = R(p₀) = p₃`, `R(p₂) = p₁`, and `R(p₁) = p₃` with probability `a`, `p₁` with
probability `1 − a`. -/
def kdReaction (a : ℝ) : Fin 7 → Fin 7 → ℝ := fun h k =>
  if h = 1 then (if k = 3 then a else if k = 1 then 1 - a else 0)
  else if h = 2 then (if k = 1 then 1 else 0) else if k = 3 then 1 else 0

theorem kdReaction_reaction {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    IsAmReaction (kdReaction a) := by
  intro h
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases h <;> fin_cases k <;> simp [kdReaction] <;> linarith
  · fin_cases h <;> simp [kdReaction, Fin.sum_univ_succ]

/-- `4.5/(1 − δ)` (×36): the value at the focal price. -/
noncomputable def kdA (δ : ℝ) : ℝ := 9 / 2 / (1 - δ)

/-- The probability `α = (4δ + 9δ² − 5)/(5δ + 9δ²)` of relenting at `p₁` (Answer 6.10, p. 274). -/
noncomputable def kdAlpha (δ : ℝ) : ℝ := (4 * δ + 9 * δ ^ 2 - 5) / (5 * δ + 9 * δ ^ 2)

/-- `W₁` of Answer 6.10 (p. 274). -/
noncomputable def kdW1 (δ : ℝ) : ℝ :=
  kdAlpha δ * (5 + δ * kdA δ) + (1 - kdAlpha δ) * (5 / 2 + δ ^ 2 * kdA δ)

/-- The valuations `V_h` (×36) of Answer 6.10 (p. 274), indexed `h = 0, …, 6`. -/
noncomputable def kdV (δ : ℝ) : Fin 7 → ℝ :=
  ![δ * kdA δ, δ * kdA δ, 5 + δ * kdW1 δ, kdA δ, 9 + δ * kdA δ, 9 + δ * kdA δ, 9 + δ * kdA δ]

/-- The valuations `W_k` (×36) of Answer 6.10 (p. 274), with `W₂ = δ²4.5/(1 − δ)`. -/
noncomputable def kdWv (δ : ℝ) : Fin 7 → ℝ :=
  ![δ * kdA δ, kdW1 δ, δ ^ 2 * kdA δ, kdA δ, δ * kdA δ, δ * kdA δ, δ * kdA δ]

theorem kdA_rel {δ : ℝ} (hδ1 : δ < 1) : kdA δ = 9 / 2 + δ * kdA δ := by
  unfold kdA; have : (1 - δ) ≠ 0 := by linarith
  field_simp; ring

theorem kdW1_rel {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : δ * kdW1 δ = δ * kdA δ - 5 / 2 := by
  unfold kdW1 kdAlpha kdA
  have h1 : (1 - δ) ≠ 0 := by linarith
  have h2 : (5 * δ + 9 * δ ^ 2) ≠ 0 := by positivity
  field_simp; ring

theorem kdAlpha_mem {δ : ℝ} (hδ : 5 / 9 ≤ δ) : 0 ≤ kdAlpha δ ∧ kdAlpha δ ≤ 1 := by
  unfold kdAlpha
  have h2 : 0 < 5 * δ + 9 * δ ^ 2 := by positivity
  constructor
  · apply div_nonneg _ h2.le; nlinarith
  · rw [div_le_one h2]; linarith

theorem kd_key {δ : ℝ} (hδ : 5 / 9 ≤ δ) (hδ1 : δ < 1) : 8 + δ ^ 3 * kdA δ < kdA δ := by
  have hA := kdA_rel hδ1
  have h1 : 0 < 1 - δ := by linarith
  have e : kdA δ - δ ^ 3 * kdA δ = 9 / 2 * (1 + δ + δ ^ 2) := by
    unfold kdA; field_simp; ring
  nlinarith

/-- The Table 6.1 strategies with `α = α(δ)` and the valuations of Answer 6.10 solve (6.17)
for every `δ ∈ [5/9, 1)` (profits ×36). -/
theorem kd_eq617 {δ : ℝ} (hδ : 5 / 9 ≤ δ) (hδ1 : δ < 1) :
    IsEq617 kd36 δ (kdV δ) (kdWv δ) (kdReaction (kdAlpha δ)) := by
  have hδ0 : 0 < δ := by linarith
  have hA := kdA_rel hδ1
  have hW := kdW1_rel hδ0 hδ1
  have hk := kd_key hδ hδ1
  have hApos : 0 < kdA δ := by unfold kdA; apply div_pos <;> linarith
  have hm1 : δ * kdA δ ≤ kdA δ := by nlinarith
  have hm2 : δ ^ 2 * kdA δ ≤ δ * kdA δ := by nlinarith
  have hm3 : δ ^ 3 * kdA δ ≤ δ ^ 2 * kdA δ := by nlinarith
  have hp3 : 0 ≤ δ ^ 3 * kdA δ := by positivity
  have hαW : kdAlpha δ * (δ * kdW1 δ) = kdAlpha δ * (δ * kdA δ - 5 / 2) := by rw [hW]
  obtain ⟨ha0, ha1⟩ := kdAlpha_mem hδ
  refine isEq617_of (fun h => ?_) (fun k => ?_) (fun h k => ?_) (fun h => ?_) (fun h k => ?_)
  · fin_cases h <;> simp [kdReaction, kd36, kdV, kdWv, Fin.sum_univ_succ] <;> linarith
  · fin_cases k <;> simp [kdReaction, kd36, kdV, kdWv, Fin.sum_univ_succ, kdW1] <;> linarith
  · fin_cases h <;> fin_cases k <;> norm_num [kdReaction, kd36, kdV, kdWv] <;> linarith
  · exact ((kdReaction_reaction ha0 ha1) h).2
  · exact ((kdReaction_reaction ha0 ha1) h).1 k

theorem kd_mpe36 {δ : ℝ} (hδ : 5 / 9 ≤ δ) (hδ1 : δ < 1) :
    IsAmMPE kd36 kd36 δ (kdReaction (kdAlpha δ)) (kdReaction (kdAlpha δ)) :=
  (claim_6_7_i (by linarith) hδ1).2 ⟨_, _, kd_eq617 hδ hδ1⟩

/-- **Exercise 6.10**, equilibrium (Tirole, pp. 266, 274) and **Claim** (§6.4.1, p. 254): for
every `δ ∈ [5/9, 1)` the Table 6.1 strategies with `α = (4δ + 9δ² − 5)/(5δ + 9δ²)` form a
symmetric Markov perfect equilibrium of the alternating-move game with `D(p) = 1 − p`, `c = 0`
(no profitable deviation to any behaviour strategy). -/
theorem exercise_6_10 {δ : ℝ} (hδ : 5 / 9 ≤ δ) (hδ1 : δ < 1) :
    IsAmMPE kdProfit kdProfit δ (kdReaction (kdAlpha δ)) (kdReaction (kdAlpha δ)) := by
  obtain ⟨h1, h2, h3, -⟩ := kd_mpe36 hδ hδ1
  have hδ0 : (0 : ℝ) ≤ δ := by linarith
  have hb := (amBestReply_mul_iff (prof := kd36) (c := 1 / 36) (by norm_num) h1 h2 hδ0 hδ1).2 h3
  rw [kdProfit_eq]
  exact ⟨h1, h2, hb, hb⟩

/-- **Claim** (Tirole, §6.4.1, p. 254): the Table 6.1 strategies form an equilibrium for any
discount factor sufficiently close to 1 (with `α` depending on `δ`); here `δ̄ = 5/9`. -/
theorem claim_6_4_c : ∃ δbar < 1, ∀ δ, δbar ≤ δ → δ < 1 → ∃ a, 0 ≤ a ∧ a ≤ 1 ∧
    IsAmMPE kdProfit kdProfit δ (kdReaction a) (kdReaction a) :=
  ⟨5 / 9, by norm_num, fun _ hδ hδ1 =>
    ⟨_, (kdAlpha_mem hδ).1, (kdAlpha_mem hδ).2, exercise_6_10 hδ hδ1⟩⟩

/-- **Exercise 6.10**, valuations (Answer, p. 274; ×36): the value functions of the Table 6.1
strategies are `V₆ = V₅ = V₄ = 9 + δ·4.5/(1 − δ) = 4.5(2 − δ)/(1 − δ)`, `V₃ = 4.5/(1 − δ) = W₃`,
`V₂ = 5 + δW₁`, `V₁ = V₀ = δ·4.5/(1 − δ) = W₆ = W₅ = W₄ = W₀`, `W₂ = δ²·4.5/(1 − δ)` and
`W₁ = α(5 + δ·4.5/(1 − δ)) + (1 − α)(2.5 + δ²·4.5/(1 − δ))`. -/
theorem exercise_6_10_values {δ : ℝ} (hδ : 5 / 9 ≤ δ) (hδ1 : δ < 1) :
    let R := kdReaction (kdAlpha δ)
    let V := amValue kd36 δ R R
    let W := amW kd36 δ R V
    (V 6 = V 5 ∧ V 5 = V 4 ∧ V 4 = 9 + δ * (9 / 2 / (1 - δ)) ∧
      9 + δ * (9 / 2 / (1 - δ)) = 9 / 2 * ((2 - δ) / (1 - δ))) ∧
    (V 3 = 9 / 2 / (1 - δ) ∧ W 3 = V 3) ∧ V 2 = 5 + δ * W 1 ∧
    (V 1 = V 0 ∧ V 0 = δ / (1 - δ) * (9 / 2) ∧ W 6 = V 0 ∧ W 5 = V 0 ∧ W 4 = V 0 ∧ W 0 = V 0) ∧
    W 2 = δ ^ 2 / (1 - δ) * (9 / 2) ∧
    W 1 = kdAlpha δ * (5 + δ / (1 - δ) * (9 / 2)) +
      (1 - kdAlpha δ) * (5 / 2 + δ ^ 2 / (1 - δ) * (9 / 2)) := by
  intro R V W
  have hs := kd_eq617 hδ hδ1
  obtain ⟨hv, hw⟩ := eq_6_17_value (by linarith) hδ1 hs
  have hV : V = kdV δ := funext hv
  have hW : W = kdWv δ := by
    funext k; rw [hs.2.1 k]; change amW kd36 δ R V k = _; rw [hV]; rfl
  have h1 : (1 - δ) ≠ 0 := by linarith
  have eV : ∀ h, V h = kdV δ h := fun h => by rw [hV]
  have eW : ∀ k, W k = kdWv δ k := fun k => by rw [hW]
  simp only [eV, eW]
  refine ⟨⟨rfl, rfl, rfl, by field_simp; ring⟩, ⟨rfl, rfl⟩, rfl,
    ⟨rfl, ?_, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · change δ * kdA δ = _; unfold kdA; ring
  · change δ ^ 2 * kdA δ = _; unfold kdA; ring
  · change kdW1 δ = _; unfold kdW1 kdA; ring

/-- **Exercise 6.10**, the probability `α` (Answer, p. 274): `α` is pinned down by the
indifference of a firm at `p₁` between staying at `p₁` and relenting to the monopoly price
(`V₁ = 2.5 + δW₁ = δW₃`): if the Table 6.1 strategies with any `a ∈ (0, 1)` form a symmetric
Markov perfect equilibrium, then `a = (4δ + 9δ² − 5)/(5δ + 9δ²)`. -/
theorem exercise_6_10_alpha_unique {δ a : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (ha0 : 0 < a)
    (ha1 : a < 1) (heq : IsAmMPE kd36 kd36 δ (kdReaction a) (kdReaction a)) :
    a = kdAlpha δ := by
  obtain ⟨V, W, h1, h2, h3, -, -, -⟩ := (claim_6_7_i hδ0.le hδ1).1 heq
  have s13 : (V 1 - kd36 3 1 - δ * W 3) * kdReaction a 1 3 = 0 := h3 1 3
  have s11 : (V 1 - kd36 1 1 - δ * W 1) * kdReaction a 1 1 = 0 := h3 1 1
  rw [show kdReaction a 1 3 = a by simp [kdReaction], show kd36 3 1 = 0 by norm_num [kd36]] at s13
  rw [show kdReaction a 1 1 = 1 - a by simp [kdReaction],
    show kd36 1 1 = 5 / 2 by norm_num [kd36]] at s11
  have s13' := (mul_eq_zero.1 s13).resolve_right ha0.ne'
  have s11' := (mul_eq_zero.1 s11).resolve_right (by linarith)
  have v3 := h1 3
  have w3 := h2 3
  have w1 := h2 1
  norm_num [kdReaction, kd36, Fin.sum_univ_succ] at v3 w3 w1
  have hX3 : W 3 = V 3 := by
    have : (1 + δ) * (V 3 - W 3) = 0 := by linear_combination v3 - w3
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have E3 : V 3 * (1 - δ) = 9 / 2 := by linear_combination v3 + δ * hX3
  have h5 : 0 < 5 * δ + 9 * δ ^ 2 := by positivity
  rw [kdAlpha, eq_div_iff h5.ne']
  have eV1 : V 1 = δ * V 3 := by linear_combination s13' + δ * hX3
  have E := s11'
  rw [w1, eV1] at E
  linear_combination (-2) * E + (2 * δ * (1 + δ) - 2 * a * δ ^ 2) * E3

/-- **Exercise 6.10**, `α` (Answer, p. 274): `α(δ) → 4/7` as `δ → 1`, and `α(δ) < 0` for
`0 < δ < 5/9` (so the Table 6.1 strategies need `δ ≥ 5/9`); the Answer's check that at `p₂`
undercutting to `p₁` (`5 + δW₁ = 2.5 + V₁`) beats relenting (`V₁`). -/
theorem exercise_6_10_alpha :
    Tendsto kdAlpha (𝓝 1) (𝓝 (4 / 7)) ∧ (∀ δ, 0 < δ → δ < 5 / 9 → kdAlpha δ < 0) ∧
    ∀ δ, 5 / 9 ≤ δ → δ < 1 →
      5 + δ * kdW1 δ = 5 / 2 + kdV δ 1 ∧ kdV δ 1 < 5 / 2 + kdV δ 1 := by
  refine ⟨?_, fun δ h0 h1 => ?_, fun δ hδ hδ1 => ⟨?_, by linarith⟩⟩
  · have hc : ContinuousAt kdAlpha 1 := by
      unfold kdAlpha
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have := hc.tendsto
    norm_num [kdAlpha] at this ⊢
    exact this
  · unfold kdAlpha
    apply div_neg_of_neg_of_pos _ (by positivity)
    nlinarith
  · simp only [kdV]
    have := kdW1_rel (by linarith) hδ1
    norm_num; linarith

/-- **Claim** (Tirole, §6.4.1, p. 255; ×36): at the focal price `V(p₃) = (1 + δ + δ² + ⋯)4.5 =
4.5/(1 − δ)`; undercutting to `p₂` (then conforming) yields `8 + δ·0 + δ²·0 + (δ³ + δ⁴ + ⋯)4.5`,
which is `< V(p₃)` for every `δ ∈ [5/9, 1)`: a gain of `8 − 4.5 = 3.5` today against a loss
of `4.5` in each of the following two periods. -/
theorem claim_6_4_d {δ : ℝ} (hδ : 5 / 9 ≤ δ) (hδ1 : δ < 1) :
    let R := kdReaction (kdAlpha δ)
    amValue kd36 δ R R 3 = ∑' t : ℕ, δ ^ t * (9 / 2) ∧
    ∑' t : ℕ, δ ^ t * (9 / 2) = 9 / 2 / (1 - δ) ∧
    amPayoff kd36 δ R (amOneDev R 2) [] 3 =
      8 + δ * 0 + δ ^ 2 * 0 + ∑' t : ℕ, δ ^ (t + 3) * (9 / 2) ∧
    8 + δ * 0 + δ ^ 2 * 0 + ∑' t : ℕ, δ ^ (t + 3) * (9 / 2) < amValue kd36 δ R R 3 ∧
    (8 : ℝ) - 9 / 2 = 7 / 2 := by
  intro R
  have hδ0 : 0 ≤ δ := by linarith
  have hs := kd_eq617 hδ hδ1
  obtain ⟨hv0, -⟩ := eq_6_17_value hδ0 hδ1 hs
  have hv : ∀ h, amValue kd36 δ R R h = kdV δ h := hv0
  have hg : ∑' t : ℕ, δ ^ t * (9 / 2) = 9 / 2 / (1 - δ) := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hδ0 hδ1]; ring
  have hg3 : ∑' t : ℕ, δ ^ (t + 3) * (9 / 2) = δ ^ 3 * kdA δ := by
    simp only [pow_add]
    rw [tsum_mul_right, tsum_mul_right, tsum_geometric_of_lt_one hδ0 hδ1, kdA]
    field_simp
  have hR : IsAmReaction R := kdReaction_reaction (kdAlpha_mem hδ).1 (kdAlpha_mem hδ).2
  have hd : amPayoff kd36 δ R (amOneDev R 2) [] 3 = 8 + δ ^ 3 * kdA δ := by
    rw [amPayoff_oneDev hR hR hδ0 hδ1]
    simp only [hv]
    simp [amReward, R, kdReaction, kd36, kdV, Fin.sum_univ_succ]
    ring
  have h3 : amValue kd36 δ R R 3 = kdA δ := by rw [hv]; rfl
  refine ⟨by rw [h3, hg]; rfl, hg, by rw [hd, hg3]; ring, ?_, by norm_num⟩
  rw [hg3, h3]; have := kd_key hδ hδ1; linarith

/-- **Remark 1** (Tirole, §6.4.1, p. 255): in the stationary state at `p₃` each firm needs
capacity `D(p₃)/2 = 1/4`, while demand at `p₁` is `D(p₁) = 5/6 > 1/4`, so with capacity `1/4`
a firm cannot serve the demand its price-war threat at `p₁` would attract. -/
theorem remark_6_4_1 :
    (1 - kdPrice 3) / 2 = 1 / 4 ∧ 1 - kdPrice 1 = 5 / 6 ∧ (1 : ℝ) / 4 < 5 / 6 := by
  norm_num [kdPrice]

/-! ### Remark 2: an Edgeworth-cycle equilibrium -/

/-- **Remark 2** (Tirole, p. 255): the symmetric strategies `R(p₆) = R(p₅) = p₄`, `R(p₄) = p₃`,
`R(p₃) = p₂`, `R(p₂) = p₁`, `R(p₁) = p₀`, and `R(p₀) = p₀` with probability `b`, `p₅` with
probability `1 − b`. -/
def ecReaction (b : ℝ) : Fin 7 → Fin 7 → ℝ := fun h k =>
  if h = 0 then (if k = 0 then b else if k = 5 then 1 - b else 0)
  else if k = (![0, 0, 1, 2, 3, 4, 4] : Fin 7 → Fin 7) h then 1 else 0

/-- `V(p₀) = V(p₁) = (9δ² + 5δ⁴)/(1 − δ⁶)` (×36) in the Edgeworth cycle. -/
noncomputable def ecX (δ : ℝ) : ℝ := (9 * δ ^ 2 + 5 * δ ^ 4) / (1 - δ ^ 6)

/-- The valuations `V_h` (×36) of the Edgeworth-cycle strategies. -/
noncomputable def ecV (δ : ℝ) : Fin 7 → ℝ :=
  ![ecX δ, ecX δ, 5 + δ ^ 2 * ecX δ, 8 + δ ^ 2 * ecX δ, 9 + 5 * δ ^ 2 + δ ^ 4 * ecX δ,
    8 + 8 * δ ^ 2 + δ ^ 4 * ecX δ, 8 + 8 * δ ^ 2 + δ ^ 4 * ecX δ]

/-- The probability `β` of staying at `p₀` (indifference between `p₀` and `p₅`). -/
noncomputable def ecBeta (δ : ℝ) : ℝ :=
  (3 * δ ^ 2 - 1) / (8 + 8 * δ ^ 2 + δ ^ 4 * ecX δ - ecX δ)

/-- `W₀` of the Edgeworth cycle. -/
noncomputable def ecW0 (δ : ℝ) : ℝ :=
  δ * (ecBeta δ * ecX δ + (1 - ecBeta δ) * (8 + 8 * δ ^ 2 + δ ^ 4 * ecX δ))

/-- The valuations `W_k` (×36) of the Edgeworth-cycle strategies. -/
noncomputable def ecWv (δ : ℝ) : Fin 7 → ℝ :=
  ![ecW0 δ, δ * ecX δ, δ * ecX δ, δ * (5 + δ ^ 2 * ecX δ), δ * (8 + δ ^ 2 * ecX δ),
    δ * (9 + 5 * δ ^ 2 + δ ^ 4 * ecX δ), δ * (9 + 5 * δ ^ 2 + δ ^ 4 * ecX δ)]

theorem ec_facts {δ : ℝ} (hδ : 3 / 5 ≤ δ) (hδ1 : δ < 1) :
    let x := ecX δ
    let b := ecBeta δ
    (0 < δ ∧ 9 / 25 ≤ δ ^ 2 ∧ δ ^ 2 < 1 ∧ δ ^ 4 ≤ δ ^ 2 ∧ 0 ≤ δ ^ 4) ∧
    (x = 9 * δ ^ 2 + 5 * δ ^ 4 + δ ^ 6 * x ∧ 0 ≤ x ∧ δ ^ 2 * x ≤ x ∧ δ ^ 4 * x ≤ δ ^ 2 * x ∧
      δ ^ 6 * x ≤ δ ^ 4 * x) ∧
    (5 / 2 ≤ x - δ ^ 2 * x ∧ x - δ ^ 2 * x ≤ 5 ∧ δ ^ 2 * (x - δ ^ 2 * x) ≤ δ ^ 2 * 5 ∧
      δ ^ 2 * (5 / 2) ≤ δ ^ 2 * (x - δ ^ 2 * x)) ∧
    (8 * δ ^ 2 ≤ x - δ ^ 4 * x ∧ 8 * δ ^ 2 ≤ 5 + δ ^ 2 * (x - δ ^ 2 * x) ∧
      x - δ ^ 4 * x ≤ 3 + 8 * δ ^ 2 ∧ 3 + 3 * δ ^ 2 ≤ 8 + 8 * δ ^ 2 + δ ^ 4 * x - x) ∧
    (0 ≤ b ∧ b ≤ 1 ∧ δ * ecW0 δ = x ∧ b * (δ * ecW0 δ) = b * x ∧
      b * x = b * (9 * δ ^ 2 + 5 * δ ^ 4 + δ ^ 6 * x) ∧
      ecW0 δ = δ * (b * x + (1 - b) * (8 + 8 * δ ^ 2 + δ ^ 4 * x))) := by
  intro x' b'
  have hδ0 : 0 < δ := by linarith
  have hd2 : 9 / 25 ≤ δ ^ 2 := by nlinarith
  have hd21 : δ ^ 2 < 1 := by nlinarith
  have hd4 : δ ^ 4 ≤ δ ^ 2 := by nlinarith
  have hd40 : 0 ≤ δ ^ 4 := by positivity
  have h6 : 0 < 1 - δ ^ 6 := by
    have : δ ^ 6 < 1 := pow_lt_one₀ hδ0.le hδ1 (by norm_num)
    linarith
  set x := ecX δ with hxdef
  have hxx : x' = x := rfl
  have hx : x = 9 * δ ^ 2 + 5 * δ ^ 4 + δ ^ 6 * x := by
    rw [hxdef, ecX]; field_simp; ring
  have hx0 : 0 ≤ x := by rw [hxdef, ecX]; positivity
  have hm1 : δ ^ 2 * x ≤ x := by nlinarith
  have hm2 : δ ^ 4 * x ≤ δ ^ 2 * x := by nlinarith
  have hm3 : δ ^ 6 * x ≤ δ ^ 4 * x := by nlinarith
  have hy : (x - δ ^ 2 * x) * (1 + δ ^ 2 + δ ^ 4) = 9 * δ ^ 2 + 5 * δ ^ 4 := by
    linear_combination hx
  have hy1 : 5 / 2 ≤ x - δ ^ 2 * x := by nlinarith
  have hy2 : x - δ ^ 2 * x ≤ 5 := by nlinarith
  have hy3 : δ ^ 2 * (x - δ ^ 2 * x) ≤ δ ^ 2 * 5 :=
    mul_le_mul_of_nonneg_left hy2 (by positivity)
  have hden : 3 + 3 * δ ^ 2 ≤ 8 + 8 * δ ^ 2 + δ ^ 4 * x - x := by nlinarith
  set b := ecBeta δ with hbdef
  have hbb : b' = b := rfl
  have hP : 0 < 1 + δ ^ 2 + δ ^ 4 := by positivity
  have hY : (x - δ ^ 4 * x) * (1 + δ ^ 2 + δ ^ 4) = (9 * δ ^ 2 + 5 * δ ^ 4) * (1 + δ ^ 2) := by
    linear_combination (1 + δ ^ 2) * hy
  have hq0 : 0 ≤ δ ^ 2 := by positivity
  have Fa : 8 * δ ^ 2 ≤ x - δ ^ 4 * x := by
    refine le_of_mul_le_mul_right ?_ hP
    rw [hY]
    nlinarith [mul_nonneg hq0 (show 0 ≤ 1 + 6 * δ ^ 2 - 3 * δ ^ 4 by nlinarith)]
  have Fb : 8 * δ ^ 2 ≤ 5 + δ ^ 2 * (x - δ ^ 2 * x) := by
    refine le_of_mul_le_mul_right ?_ hP
    have e : (5 + δ ^ 2 * (x - δ ^ 2 * x)) * (1 + δ ^ 2 + δ ^ 4) =
        5 * (1 + δ ^ 2 + δ ^ 4) + δ ^ 2 * (9 * δ ^ 2 + 5 * δ ^ 4) := by
      linear_combination δ ^ 2 * hy
    rw [e]
    nlinarith [mul_nonneg hq0 (show 0 ≤ 1 - δ ^ 2 by linarith), mul_nonneg hq0 hq0]
  have Fc : x - δ ^ 4 * x ≤ 3 + 8 * δ ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hP
    rw [hY]
    nlinarith [mul_nonneg (mul_nonneg hq0 hq0) hq0]
  have hne : 8 + 8 * δ ^ 2 + δ ^ 4 * x - x ≠ 0 := by linarith
  have hb : b * (8 + 8 * δ ^ 2 + δ ^ 4 * x - x) = 3 * δ ^ 2 - 1 := by
    rw [hbdef, ecBeta, ← hxdef]; exact div_mul_cancel₀ _ hne
  have hy4 : δ ^ 2 * (5 / 2) ≤ δ ^ 2 * (x - δ ^ 2 * x) :=
    mul_le_mul_of_nonneg_left hy1 (by positivity)
  have hb0 : 0 ≤ b := by
    rw [hbdef, ecBeta, ← hxdef]; apply div_nonneg <;> nlinarith
  have hb1 : b ≤ 1 := by
    rw [hbdef, ecBeta, ← hxdef, div_le_one (by linarith)]; linarith
  have hW0 : δ * ecW0 δ = x := by
    rw [ecW0, ← hbdef, ← hxdef]; linear_combination (-δ ^ 2) * hb - hx
  have hbW0 : b * (δ * ecW0 δ) = b * x := by rw [hW0]
  have hbx : b * x = b * (9 * δ ^ 2 + 5 * δ ^ 4 + δ ^ 6 * x) := by rw [← hx]
  have hW0d : ecW0 δ = δ * (b * x + (1 - b) * (8 + 8 * δ ^ 2 + δ ^ 4 * x)) := by
    rw [ecW0, ← hbdef, ← hxdef]
  rw [hxx, hbb]
  exact ⟨⟨hδ0, hd2, hd21, hd4, hd40⟩, ⟨hx, hx0, hm1, hm2, hm3⟩, ⟨hy1, hy2, hy3, hy4⟩,
    ⟨Fa, Fb, Fc, hden⟩, ⟨hb0, hb1, hW0, hbW0, hbx, hW0d⟩⟩

theorem ec_eq617 {δ : ℝ} (hδ : 3 / 5 ≤ δ) (hδ1 : δ < 1) :
    IsEq617 kd36 δ (ecV δ) (ecWv δ) (ecReaction (ecBeta δ)) ∧
      0 ≤ ecBeta δ ∧ ecBeta δ ≤ 1 := by
  obtain ⟨⟨hδ0, hd2, hd21, hd4, hd40⟩, ⟨hx, hx0, hm1, hm2, hm3⟩, ⟨hy1, hy2, hy3, hy4⟩,
    ⟨Fa, Fb, Fc, hden⟩, ⟨hb0, hb1, hW0, hbW0, hbx, hW0d⟩⟩ := ec_facts hδ hδ1
  refine ⟨isEq617_of (fun h => ?_) (fun k => ?_) (fun h k => ?_) (fun h => ?_) (fun h k => ?_),
    hb0, hb1⟩
  · fin_cases h <;> simp [ecReaction, kd36, ecV, ecWv, Fin.sum_univ_succ] <;> linarith
  · fin_cases k <;> simp [ecReaction, kd36, ecV, ecWv, Fin.sum_univ_succ]
    linarith
  · fin_cases h <;> fin_cases k <;> norm_num [ecReaction, kd36, ecV, ecWv] <;> linarith
  · fin_cases h <;> simp [ecReaction, Fin.sum_univ_succ]
  · fin_cases h <;> fin_cases k <;> simp [ecReaction] <;> linarith

/-- **Remark 2** (Tirole, §6.4.1, pp. 255-256): the Edgeworth-cycle strategies, with `β`
depending on `δ`, form a symmetric Markov perfect equilibrium for every `δ ∈ [3/5, 1)` (Tirole
states it for `δ` close to 1 without proof). -/
theorem claim_6_4_e {δ : ℝ} (hδ : 3 / 5 ≤ δ) (hδ1 : δ < 1) :
    0 ≤ ecBeta δ ∧ ecBeta δ ≤ 1 ∧
    IsAmMPE kdProfit kdProfit δ (ecReaction (ecBeta δ)) (ecReaction (ecBeta δ)) := by
  obtain ⟨hs, hb0, hb1⟩ := ec_eq617 hδ hδ1
  have hδ0 : (0 : ℝ) ≤ δ := by linarith
  obtain ⟨h1, h2, h3, -⟩ := (claim_6_7_i hδ0 hδ1).2 ⟨_, _, hs⟩
  have hb := (amBestReply_mul_iff (prof := kd36) (c := 1 / 36) (by norm_num) h1 h2 hδ0 hδ1).2 h3
  rw [kdProfit_eq]
  exact ⟨hb0, hb1, h1, h2, hb, hb⟩

end TIO.DynamicPriceCompetition

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Markov perfect equilibria: profits bounded away from zero (Tirole, §6.7.2.3-4, pp. 266-268)

The alternating-move price game of `AlternatingMoves.lean` on a finite ordered price grid with
perfect substitutes: industry profit `ind` (`Π(p) = (p − c)D(p) ≥ 0`), firm profit `bsProf`
(all of the market below the rival's price, half at equal prices, nothing above).

**§6.7.2.3 Profits are bounded away from zero.** For a symmetric Markov perfect equilibrium
(solving (6.17)), with `p*` the smallest best reply to `p^m + k`:
Case a, `p* ≥ p^m` (`claim_6_7_j_case_a`): from every price a firm about to move earns at least
`δ²Π(p^m − k)/(1 − δ⁴)`, and one whose rival moves at least `δ³Π(p^m − k)/(1 − δ⁴)`; per period
this tends to `Π(p^m − k)/4` (`claim_6_7_j_case_a_limit`). Case b, `p* < p^m`
(`claim_6_7_j_case_b`): every reaction to `p^m` is `≥ p*` (the step the book leaves implicit),
and `(1 − δ)W(p^m) ≥ (δ/(1 + δ))(Π(p^m) − Π(p*)/2) ≥ (δ/(1 + δ))Π(p^m)/2`. `claim_6_7_j`
combines them for any symmetric MPE. The asymmetric case (`claim_6_7_j_asym`): in EVERY MPE
at least one firm is in Case a or Case b (the firm whose rival does not undercut `p^m + k`
below `p^m`, or else the keener undercutter), with the limit form `claim_6_7_j_asym_limit`
(per-period profit `≥ (1/4 − ε)Π` for `δ` close to 1). Footnote 49 (`footnote_6_49`); the
per-firm reading of "each firm's per-period profit exceeds `(4/7)Π(p^m)`" is refuted
(`claim_6_7_k_per_firm`, `claim_6_7_k_table`).

**§6.7.2.4 Exercise 6.11.** `R*(p) = p̲` for `p̲ < p < p^m`, `p^m` otherwise (`rsR`). On any
grid, `(R*, R*)` is an MPE under the book's definition of `p̲` plus explicit fine-grid and
`δ`-close-to-1 conditions (`exercise_6_11`), with an instance for `D = 1 − p`, `c = 0`, grid
`1/12`, every `δ ∈ [9/10, 1)` (`exercise_6_11_instance`).

**§6.4.1 Remark 1.** With capacities `1/4` each and efficient rationing (`kcSales`,
`kcProfit`), the Table 6.1 strategies are not an MPE for any `δ ∈ [0, 1)`
(`remark_6_4_1_capacity`).

Departures (docs/corrections.md): the bounds of §6.7.2.3 are proved as stated by the proof
(Case b bounds the value at `p^m` only); the `(4/7)`/`(2/3)` focal-price
characterisation and the uniqueness / renegotiation-proofness of `(R*, R*)` are OPEN (cited
Maskin–Tirole 1988).
-/

namespace TIO.DynamicPriceCompetition

open Filter Topology

variable {S : Type*} [Fintype S] [LinearOrder S]

/-- Firm profit on an ordered price grid with perfect substitutes (Tirole, p. 266): with
industry profit `ind p = (p − c)D(p)`, a firm charging `p_k` against `p_h` earns `ind p_k` if
`p_k < p_h`, half of it if `p_k = p_h`, and nothing if `p_k > p_h`. -/
noncomputable def bsProf (ind : S → ℝ) (k h : S) : ℝ :=
  if k < h then ind k else if k = h then ind k / 2 else 0

omit [Fintype S] in
theorem bsProf_of_lt (ind : S → ℝ) {k h : S} (hkh : k < h) : bsProf ind k h = ind k := by
  simp [bsProf, hkh]

omit [Fintype S] in
theorem bsProf_of_gt (ind : S → ℝ) {k h : S} (hkh : h < k) : bsProf ind k h = 0 := by
  simp [bsProf, not_lt.2 hkh.le, hkh.ne']

omit [Fintype S] in
theorem bsProf_nonneg {ind : S → ℝ} (hind : ∀ j, 0 ≤ ind j) (k h : S) : 0 ≤ bsProf ind k h := by
  unfold bsProf; split_ifs
  · exact hind k
  · linarith [hind k]
  · exact le_rfl

omit [Fintype S] in
theorem bsProf_ge_half {ind : S → ℝ} (hind : ∀ j, 0 ≤ ind j) {k h : S} (hkh : k ≤ h) :
    ind k / 2 ≤ bsProf ind k h := by
  unfold bsProf; split_ifs with h1 h2
  · linarith [hind k]
  · exact le_rfl
  · exact absurd (lt_of_le_of_ne hkh h2) h1

omit [Fintype S] in
theorem bsProf_le {ind : S → ℝ} (hind : ∀ j, 0 ≤ ind j) (k h : S) : bsProf ind k h ≤ ind k := by
  unfold bsProf; split_ifs
  · exact le_rfl
  · linarith [hind k]
  · exact hind k

omit [LinearOrder S] in
/-- A lower bound on `W_k` from a lower bound on every price in the support of the reaction. -/
theorem mpb_W_ge {prof : S → S → ℝ} {δ : ℝ} {V W : S → ℝ} {α : S → S → ℝ}
    (hs : IsEq617 prof δ V W α) {k : S} {c : ℝ}
    (hc : ∀ ℓ, 0 < α k ℓ → c ≤ prof k ℓ + δ * V ℓ) : c ≤ W k := by
  rw [hs.2.1 k]
  calc c = ∑ ℓ, α k ℓ * c := by rw [← Finset.sum_mul, hs.2.2.2.2.1 k, one_mul]
    _ ≤ ∑ ℓ, α k ℓ * (prof k ℓ + δ * V ℓ) := Finset.sum_le_sum fun ℓ _ => by
        rcases (hs.2.2.2.2.2 k ℓ).eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · exact mul_le_mul_of_nonneg_left (hc ℓ h0) h0.le

omit [LinearOrder S] in
/-- A price played with positive probability is a best reply (complementary slackness). -/
theorem mpb_support {prof : S → S → ℝ} {δ : ℝ} {V W : S → ℝ} {α : S → S → ℝ}
    (hs : IsEq617 prof δ V W α) {h k : S} (hk : 0 < α h k) : V h = prof k h + δ * W k := by
  have := hs.2.2.1 h k
  rcases mul_eq_zero.1 this with e | e
  · linarith
  · exact absurd e hk.ne'

/-- **§6.7.2.3, Case a** (Tirole, pp. 266-267): if every reaction to `p^m + k` is at least
`p^m` (`p* ≥ p^m`), then from every price a firm about to move earns at least
`δ²Π(p^m − k)/(1 − δ⁴)` and a firm whose rival is about to move at least `δ³Π(p^m − k)/(1 − δ⁴)`
(`lo` plays `p^m − k`, `mm` plays `p^m`, `mp` plays `p^m + k`; only `lo < mm` is used). -/
theorem claim_6_7_j_case_a {ind : S → ℝ} {δ : ℝ} {V W : S → ℝ} {α : S → S → ℝ}
    (hs : IsEq617 (bsProf ind) δ V W α) (hind : ∀ j, 0 ≤ ind j) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {lo mm mp : S} (hlo : lo < mm) (ha : ∀ ℓ, 0 < α mp ℓ → mm ≤ ℓ) :
    (∀ h, δ ^ 2 * ind lo / (1 - δ ^ 4) ≤ V h) ∧ ∀ k, δ ^ 3 * ind lo / (1 - δ ^ 4) ≤ W k := by
  have hV4 := hs.2.2.2.1
  have hWmp : δ * (ind lo + δ * W lo) ≤ W mp := mpb_W_ge hs fun ℓ hℓ => by
    have h1 := hV4 ℓ lo
    rw [bsProf_of_lt ind (lt_of_lt_of_le hlo (ha ℓ hℓ))] at h1
    have h2 := bsProf_nonneg hind mp ℓ
    nlinarith
  have hV1 : ∀ h, δ ^ 2 * (ind lo + δ * W lo) ≤ V h := fun h => by
    have h1 := hV4 h mp
    have h2 := bsProf_nonneg hind mp h
    have h3 := mul_le_mul_of_nonneg_left hWmp hδ0
    nlinarith
  have hW1 : ∀ k, δ ^ 3 * (ind lo + δ * W lo) ≤ W k := fun k => mpb_W_ge hs fun ℓ _ => by
    have h2 := bsProf_nonneg hind k ℓ
    have h3 := mul_le_mul_of_nonneg_left (hV1 ℓ) hδ0
    nlinarith
  have h4 : 0 < 1 - δ ^ 4 := by
    have : δ ^ 4 < 1 := pow_lt_one₀ hδ0 hδ1 (by norm_num)
    linarith
  have hWlo : δ ^ 3 * ind lo / (1 - δ ^ 4) ≤ W lo := by
    rw [div_le_iff₀ h4]; have := hW1 lo; nlinarith
  have key : δ * (δ ^ 3 * ind lo / (1 - δ ^ 4)) ≤ δ * W lo := mul_le_mul_of_nonneg_left hWlo hδ0
  have e1 : δ ^ 2 * ind lo / (1 - δ ^ 4) =
      δ ^ 2 * (ind lo + δ * (δ ^ 3 * ind lo / (1 - δ ^ 4))) := by
    field_simp; ring
  have e2 : δ ^ 3 * ind lo / (1 - δ ^ 4) =
      δ ^ 3 * (ind lo + δ * (δ ^ 3 * ind lo / (1 - δ ^ 4))) := by
    field_simp; ring
  refine ⟨fun h => ?_, fun k => ?_⟩
  · rw [e1]
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans (hV1 h)
  · rw [e2]
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans (hW1 k)

/-- **§6.7.2.3, Case a, the book's form** (p. 267): `δ²/(1 − δ⁴) = (δ²/(1 + δ + δ² + δ³))/(1 − δ)`,
and the per-period profit `(1 − δ)·δ²Π/(1 − δ⁴) → Π/4` as `δ → 1`. -/
theorem claim_6_7_j_case_a_limit :
    (∀ δ : ℝ, 0 ≤ δ → δ < 1 → δ ^ 2 / (1 - δ ^ 4) = δ ^ 2 / (1 + δ + δ ^ 2 + δ ^ 3) / (1 - δ)) ∧
    Tendsto (fun δ : ℝ => δ ^ 2 / (1 + δ + δ ^ 2 + δ ^ 3)) (𝓝 1) (𝓝 (1 / 4)) := by
  refine ⟨fun δ _ _ => ?_, ?_⟩
  · have e : 1 - δ ^ 4 = (1 + δ + δ ^ 2 + δ ^ 3) * (1 - δ) := by ring
    rw [e, div_div]
  · have hc : ContinuousAt (fun δ : ℝ => δ ^ 2 / (1 + δ + δ ^ 2 + δ ^ 3)) 1 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    convert hc.tendsto using 2
    norm_num

/-- **§6.7.2.3, Case b** (Tirole, p. 267): let `p* < p^m` be the smallest best reply to
`p^m + k` (`ps`, `mm`, `mp`). Then `Π(p*) + δW(p*) ≥ Π(p^m) + δW(p^m)`; every reaction to `p^m`
is at least `p*` (this justifies the book's "a firm committed to `p^m` is at worst undercut to
`p*`"); `W(p^m) ≥ δΠ(p*)/2 + δ²W(p*)`; hence `(1 − δ)W(p^m) ≥ (δ/(1 + δ))(Π(p^m) − Π(p*)/2) ≥
(δ/(1 + δ))Π(p^m)/2`. -/
theorem claim_6_7_j_case_b {ind : S → ℝ} {δ : ℝ} {V W : S → ℝ} {α : S → S → ℝ}
    (hs : IsEq617 (bsProf ind) δ V W α) (hind : ∀ j, 0 ≤ ind j) (hδ0 : 0 ≤ δ)
    {mm mp ps : S} (hmp : mm < mp) (hmax : ∀ j, ind j ≤ ind mm) (hps : ps < mm)
    (hbest : ∀ p, bsProf ind p mp + δ * W p ≤ bsProf ind ps mp + δ * W ps)
    (hleast : ∀ p, p < ps → bsProf ind p mp + δ * W p < bsProf ind ps mp + δ * W ps) :
    ind mm + δ * W mm ≤ ind ps + δ * W ps ∧ (∀ ℓ, 0 < α mm ℓ → ps ≤ ℓ) ∧
    δ * (ind ps / 2 + δ * W ps) ≤ W mm ∧
    δ / (1 + δ) * (ind mm - ind ps / 2) ≤ (1 - δ) * W mm ∧
    δ / (1 + δ) * (ind mm / 2) ≤ (1 - δ) * W mm := by
  have hV4 := hs.2.2.2.1
  have h1 : ind mm + δ * W mm ≤ ind ps + δ * W ps := by
    have := hbest mm
    rwa [bsProf_of_lt ind hmp, bsProf_of_lt ind (hps.trans hmp)] at this
  have h2 : ∀ ℓ, 0 < α mm ℓ → ps ≤ ℓ := by
    intro ℓ hℓ
    by_contra hl
    replace hl := not_le.1 hl
    have e := mpb_support hs hℓ
    have hl2 := hleast ℓ hl
    rw [bsProf_of_lt ind ((hl.trans hps).trans hmp), bsProf_of_lt ind (hps.trans hmp)] at hl2
    rw [bsProf_of_lt ind (hl.trans hps)] at e
    have h3 := hV4 mm ps
    rw [bsProf_of_lt ind hps] at h3
    linarith
  have h3 : δ * (ind ps / 2 + δ * W ps) ≤ W mm := mpb_W_ge hs fun ℓ hℓ => by
    have e1 := hV4 ℓ ps
    have e2 := bsProf_ge_half hind (h2 ℓ hℓ)
    have e3 := bsProf_nonneg hind mm ℓ
    nlinarith
  have h4 : δ * (ind mm - ind ps / 2) ≤ (1 - δ ^ 2) * W mm := by
    have := mul_le_mul_of_nonneg_left h1 hδ0
    nlinarith
  have hp : 0 < 1 + δ := by linarith
  have h5 : δ / (1 + δ) * (ind mm - ind ps / 2) ≤ (1 - δ) * W mm := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    nlinarith
  refine ⟨h1, h2, h3, h5, le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h5⟩
  linarith [hmax ps]

/-- **Claim** (Tirole, §6.7.2.3, pp. 266-267; §6.4.2, p. 256, `claim_6_4_f`): in every symmetric
Markov perfect equilibrium of the alternating-move Bertrand game on a finite grid (with
`Π ≥ 0` maximal at `p^m`, and grid prices `p^m − k < p^m < p^m + k`), profits are bounded away
from zero: either (Case a) from EVERY price a firm about to move has value at least
`δ²Π(p^m − k)/(1 − δ⁴)`, or (Case b) a firm committed to `p^m` has value `W(p^m)` with
`(1 − δ)W(p^m) ≥ (δ/(1 + δ))Π(p^m)/2`; both per-period bounds tend to one-fourth of the
respective profit as `δ → 1` (`claim_6_7_j_case_a_limit`). -/
theorem claim_6_7_j {ind : S → ℝ} {δ : ℝ} {α : S → S → ℝ}
    (heq : IsAmMPE (bsProf ind) (bsProf ind) δ α α) (hind : ∀ j, 0 ≤ ind j) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) {lo mm mp : S} (hlo : lo < mm) (hmp : mm < mp) (hmax : ∀ j, ind j ≤ ind mm) :
    (∀ h, δ ^ 2 * ind lo / (1 - δ ^ 4) ≤ amValue (bsProf ind) δ α α h) ∨
    δ / (1 + δ) * (ind mm / 2) ≤
      (1 - δ) * amW (bsProf ind) δ α (amValue (bsProf ind) δ α α) mm := by
  classical
  obtain ⟨V, W, hs⟩ := (claim_6_7_i hδ0 hδ1).1 heq
  obtain ⟨hv, hw⟩ := eq_6_17_value hδ0 hδ1 hs
  have eV : amValue (bsProf ind) δ α α = V := funext hv
  rw [eV, ← funext hw]
  set f : S → ℝ := fun p => bsProf ind p mp + δ * W p with hf
  have hne : (Finset.univ.filter fun p => ∀ q, f q ≤ f p).Nonempty := by
    obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ f ⟨lo, Finset.mem_univ _⟩
    exact ⟨p, by simpa using fun q => hp q (Finset.mem_univ q)⟩
  set ps := (Finset.univ.filter fun p => ∀ q, f q ≤ f p).min' hne with hpsdef
  have hpsmem := Finset.min'_mem _ hne
  rw [← hpsdef] at hpsmem
  have hbest : ∀ q, f q ≤ f ps := (Finset.mem_filter.1 hpsmem).2
  have hleast : ∀ p, p < ps → f p < f ps := by
    intro p hp
    by_contra hc
    replace hc := not_lt.1 hc
    have hmem : p ∈ Finset.univ.filter fun p => ∀ q, f q ≤ f p :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, fun q => (hbest q).trans hc⟩
    exact absurd (Finset.min'_le _ p hmem) (by rw [← hpsdef]; exact not_le.2 hp)
  rcases le_or_gt mm ps with hcase | hcase
  · left
    refine (claim_6_7_j_case_a (mp := mp) hs hind hδ0 hδ1 hlo fun ℓ hℓ => ?_).1
    have e := mpb_support hs hℓ
    have hmem : ℓ ∈ Finset.univ.filter fun p => ∀ q, f q ≤ f p :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, fun q => by
        have := hs.2.2.2.1 mp q; simp only [hf]; linarith⟩
    exact hcase.trans (by rw [hpsdef]; exact Finset.min'_le _ ℓ hmem)
  · right
    exact (claim_6_7_j_case_b hs hind hδ0 hmp hmax hcase hbest hleast).2.2.2.2

/-! ### §6.7.2.3 The asymmetric case -/

omit [LinearOrder S] in
/-- The dynamic-programming facts of ONE firm in a (possibly asymmetric) Markov perfect
equilibrium (Tirole, §6.7.2.2, p. 266, without symmetry): with `V` its value when about to move
and `W = amW` its value when committed while the rival reacts by `ρ`, every price `p_k` gives
`Π(p_k, p_h) + δW_k ≤ V_h`, with equality on the support of its own reaction `α`. -/
theorem mpb_dp {prof : S → S → ℝ} {δ : ℝ} {ρ α : S → S → ℝ} (hα : IsAmReaction α)
    (hρ : IsAmReaction ρ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hb : IsAmBestReply prof δ ρ α) :
    (∀ h k, prof k h + δ * amW prof δ ρ (amValue prof δ ρ α) k ≤ amValue prof δ ρ α h) ∧
    ∀ h k, 0 < α h k →
      amValue prof δ ρ α h = prof k h + δ * amW prof δ ρ (amValue prof δ ρ α) k := by
  have hc := (claim_6_7_h hα hρ hδ0 hδ1).1 hb
  have h4 : ∀ h k, prof k h + δ * amW prof δ ρ (amValue prof δ ρ α) k ≤
      amValue prof δ ρ α h := fun h k => by
    rw [amW_rel]; exact hc h k
  refine ⟨h4, fun h k hk => ?_⟩
  have h1 : amValue prof δ ρ α h =
      ∑ k, α h k * (prof k h + δ * amW prof δ ρ (amValue prof δ ρ α) k) :=
    (am_bellman hα hρ hδ0 hδ1 h).trans (Finset.sum_congr rfl fun k _ => by rw [amW_rel])
  have hz : ∑ k, α h k * (amValue prof δ ρ α h -
      (prof k h + δ * amW prof δ ρ (amValue prof δ ρ α) k)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hα h).2, one_mul]
    rw [← h1, sub_self]
  have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
    mul_nonneg ((hα h).1 k) (sub_nonneg.2 (h4 h k))).1 hz k (Finset.mem_univ k)
  rcases mul_eq_zero.1 this with e | e
  · exact absurd e hk.ne'
  · linarith

omit [LinearOrder S] in
/-- A lower bound on `W_k = ∑_ℓ ρ_kℓ[Π(p_k, p_ℓ) + δV_ℓ]` from a lower bound on every price in
the support of the rival's reaction `ρ` to `p_k`. -/
theorem mpb_amW_ge {prof : S → S → ℝ} {δ : ℝ} {ρ : S → S → ℝ} {V : S → ℝ}
    (hρ : IsAmReaction ρ) {k : S} {c : ℝ} (hc : ∀ ℓ, 0 < ρ k ℓ → c ≤ prof k ℓ + δ * V ℓ) :
    c ≤ amW prof δ ρ V k := by
  unfold amW
  calc c = ∑ ℓ, ρ k ℓ * c := by rw [← Finset.sum_mul, (hρ k).2, one_mul]
    _ ≤ ∑ ℓ, ρ k ℓ * (prof k ℓ + δ * V ℓ) := Finset.sum_le_sum fun ℓ _ => by
        rcases ((hρ k).1 ℓ).eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · exact mul_le_mul_of_nonneg_left (hc ℓ h0) h0.le

omit [Fintype S] in
/-- On a finite ordered grid every function has a smallest maximiser (the `p*` of p. 266). -/
theorem mpb_least_argmax [Finite S] (f : S → ℝ) (x : S) :
    ∃ ps, (∀ q, f q ≤ f ps) ∧ ∀ p, p < ps → f p < f ps := by
  classical
  have := Fintype.ofFinite S
  have hne : (Finset.univ.filter fun p => ∀ q, f q ≤ f p).Nonempty := by
    obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ f ⟨x, Finset.mem_univ _⟩
    exact ⟨p, by simpa using fun q => hp q (Finset.mem_univ q)⟩
  have hmem := Finset.min'_mem _ hne
  refine ⟨_, (Finset.mem_filter.1 hmem).2, fun p hp => ?_⟩
  by_contra hc
  replace hc := not_lt.1 hc
  have hpm : p ∈ Finset.univ.filter fun p => ∀ q, f q ≤ f p :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, fun q => ((Finset.mem_filter.1 hmem).2 q).trans hc⟩
  exact absurd (Finset.min'_le _ p hpm) (not_le.2 hp)

/-- **§6.7.2.3, Case a for one firm of an asymmetric equilibrium** (Tirole, pp. 266-267): if
every reaction of the RIVAL (`ρ`) to `p^m + k` is at least `p^m`, then from every price the
firm, when about to move, earns at least `δ²Π(p^m − k)/(1 − δ⁴)`, and when committed at least
`δ³Π(p^m − k)/(1 − δ⁴)`. Only the firm's own optimality is used. -/
theorem claim_6_7_j_asym_case_a {ind : S → ℝ} {δ : ℝ} {ρ : S → S → ℝ} {V : S → ℝ}
    (hρ : IsAmReaction ρ) (hle : ∀ h k, bsProf ind k h + δ * amW (bsProf ind) δ ρ V k ≤ V h)
    (hind : ∀ j, 0 ≤ ind j) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {lo mm mp : S} (hlo : lo < mm) (ha : ∀ ℓ, 0 < ρ mp ℓ → mm ≤ ℓ) :
    (∀ h, δ ^ 2 * ind lo / (1 - δ ^ 4) ≤ V h) ∧
    ∀ k, δ ^ 3 * ind lo / (1 - δ ^ 4) ≤ amW (bsProf ind) δ ρ V k := by
  set W := amW (bsProf ind) δ ρ V with hWdef
  have hWmp : δ * (ind lo + δ * W lo) ≤ W mp := mpb_amW_ge hρ fun ℓ hℓ => by
    have h1 := hle ℓ lo
    rw [bsProf_of_lt ind (lt_of_lt_of_le hlo (ha ℓ hℓ))] at h1
    have h2 := bsProf_nonneg hind mp ℓ
    nlinarith
  have hV1 : ∀ h, δ ^ 2 * (ind lo + δ * W lo) ≤ V h := fun h => by
    have h1 := hle h mp
    have h2 := bsProf_nonneg hind mp h
    have h3 := mul_le_mul_of_nonneg_left hWmp hδ0
    nlinarith
  have hW1 : ∀ k, δ ^ 3 * (ind lo + δ * W lo) ≤ W k := fun k => mpb_amW_ge hρ fun ℓ _ => by
    have h2 := bsProf_nonneg hind k ℓ
    have h3 := mul_le_mul_of_nonneg_left (hV1 ℓ) hδ0
    nlinarith
  have h4 : 0 < 1 - δ ^ 4 := by
    have : δ ^ 4 < 1 := pow_lt_one₀ hδ0 hδ1 (by norm_num)
    linarith
  have hWlo : δ ^ 3 * ind lo / (1 - δ ^ 4) ≤ W lo := by
    rw [div_le_iff₀ h4]; have := hW1 lo; nlinarith
  have key : δ * (δ ^ 3 * ind lo / (1 - δ ^ 4)) ≤ δ * W lo := mul_le_mul_of_nonneg_left hWlo hδ0
  have e1 : δ ^ 2 * ind lo / (1 - δ ^ 4) =
      δ ^ 2 * (ind lo + δ * (δ ^ 3 * ind lo / (1 - δ ^ 4))) := by
    field_simp; ring
  have e2 : δ ^ 3 * ind lo / (1 - δ ^ 4) =
      δ ^ 3 * (ind lo + δ * (δ ^ 3 * ind lo / (1 - δ ^ 4))) := by
    field_simp; ring
  refine ⟨fun h => ?_, fun k => ?_⟩
  · rw [e1]
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans (hV1 h)
  · rw [e2]
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans (hW1 k)

/-- **§6.7.2.3, Case b for one firm of an asymmetric equilibrium** (Tirole, p. 267): if `p* <
p^m` is a best reply of the firm to `p^m + k` (only `Π(p*) + δW(p*) ≥ Π(p^m) + δW(p^m)` is used)
and every reaction of the RIVAL to `p^m` is at least `p*`, then `(1 − δ)W(p^m) ≥
(δ/(1 + δ))(Π(p^m) − Π(p*)/2) ≥ (δ/(1 + δ))Π(p^m)/2`. -/
theorem claim_6_7_j_asym_case_b {ind : S → ℝ} {δ : ℝ} {ρ : S → S → ℝ} {V : S → ℝ}
    (hρ : IsAmReaction ρ) (hle : ∀ h k, bsProf ind k h + δ * amW (bsProf ind) δ ρ V k ≤ V h)
    (hind : ∀ j, 0 ≤ ind j) (hδ0 : 0 ≤ δ) {mm mp ps : S} (hmp : mm < mp)
    (hmax : ∀ j, ind j ≤ ind mm) (hps : ps < mm)
    (hbest : bsProf ind mm mp + δ * amW (bsProf ind) δ ρ V mm ≤
      bsProf ind ps mp + δ * amW (bsProf ind) δ ρ V ps)
    (hriv : ∀ ℓ, 0 < ρ mm ℓ → ps ≤ ℓ) :
    δ / (1 + δ) * (ind mm - ind ps / 2) ≤ (1 - δ) * amW (bsProf ind) δ ρ V mm ∧
    δ / (1 + δ) * (ind mm / 2) ≤ (1 - δ) * amW (bsProf ind) δ ρ V mm := by
  set W := amW (bsProf ind) δ ρ V with hWdef
  have h1 : ind mm + δ * W mm ≤ ind ps + δ * W ps := by
    rwa [bsProf_of_lt ind hmp, bsProf_of_lt ind (hps.trans hmp)] at hbest
  have h3 : δ * (ind ps / 2 + δ * W ps) ≤ W mm := mpb_amW_ge hρ fun ℓ hℓ => by
    have e1 := hle ℓ ps
    have e2 := bsProf_ge_half hind (hriv ℓ hℓ)
    have e3 := bsProf_nonneg hind mm ℓ
    nlinarith
  have h4 : δ * (ind mm - ind ps / 2) ≤ (1 - δ ^ 2) * W mm := by
    have := mul_le_mul_of_nonneg_left h1 hδ0
    nlinarith
  have hp : 0 < 1 + δ := by linarith
  have h5 : δ / (1 + δ) * (ind mm - ind ps / 2) ≤ (1 - δ) * W mm := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    nlinarith
  refine ⟨h5, le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h5⟩
  linarith [hmax ps]

/-- **Claim** (Tirole, §6.7.2.3, p. 266: "a basically similar proof shows that, even in an
asymmetric equilibrium, at least one firm must earn an average profit of no less than
`Π(p^m)/4`"), precise version for every `δ ∈ [0, 1)`: in EVERY Markov perfect equilibrium
`(α₁, α₂)` of the alternating-move Bertrand game on a finite grid (`Π ≥ 0` maximal at `p^m`,
grid prices `p^m − k < p^m < p^m + k`), at least one firm `i` has either (Case a) value at least
`δ²Π(p^m − k)/(1 − δ⁴)` from every price when about to move, or (Case b) value `Wⁱ(p^m)` when
committed to `p^m` with `(1 − δ)Wⁱ(p^m) ≥ (δ/(1 + δ))Π(p^m)/2`. With `p*ᵢ` the smallest best reply
of firm `i` to `p^m + k`: if `p*₂ ≥ p^m` firm 1 is in Case a, if `p*₁ ≥ p^m` firm 2 is; otherwise
the firm with the smaller `p*ᵢ` (the keener undercutter) is in Case b. Firm 1's value is
`amValue (bsProf ind) δ α₂ α₁`, firm 2's `amValue (bsProf ind) δ α₁ α₂`. -/
theorem claim_6_7_j_asym {ind : S → ℝ} {δ : ℝ} {α₁ α₂ : S → S → ℝ}
    (heq : IsAmMPE (bsProf ind) (bsProf ind) δ α₁ α₂) (hind : ∀ j, 0 ≤ ind j) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) {lo mm mp : S} (hlo : lo < mm) (hmp : mm < mp) (hmax : ∀ j, ind j ≤ ind mm) :
    (∀ h, δ ^ 2 * ind lo / (1 - δ ^ 4) ≤ amValue (bsProf ind) δ α₂ α₁ h) ∨
    (∀ h, δ ^ 2 * ind lo / (1 - δ ^ 4) ≤ amValue (bsProf ind) δ α₁ α₂ h) ∨
    δ / (1 + δ) * (ind mm / 2) ≤
      (1 - δ) * amW (bsProf ind) δ α₂ (amValue (bsProf ind) δ α₂ α₁) mm ∨
    δ / (1 + δ) * (ind mm / 2) ≤
      (1 - δ) * amW (bsProf ind) δ α₁ (amValue (bsProf ind) δ α₁ α₂) mm := by
  obtain ⟨hα₁, hα₂, hb₁, hb₂⟩ := heq
  obtain ⟨hle₁, hs₁⟩ := mpb_dp hα₁ hα₂ hδ0 hδ1 hb₁
  obtain ⟨hle₂, hs₂⟩ := mpb_dp hα₂ hα₁ hδ0 hδ1 hb₂
  set V₁ := amValue (bsProf ind) δ α₂ α₁
  set V₂ := amValue (bsProf ind) δ α₁ α₂
  set W₁ := amW (bsProf ind) δ α₂ V₁
  set W₂ := amW (bsProf ind) δ α₁ V₂
  obtain ⟨p₁, hb1, hl1⟩ := mpb_least_argmax (fun p => bsProf ind p mp + δ * W₁ p) lo
  obtain ⟨p₂, hb2, hl2⟩ := mpb_least_argmax (fun p => bsProf ind p mp + δ * W₂ p) lo
  -- every reaction of firm `i` to `p` is at least `p*ᵢ`, for `p = p^m + k` and for `p = p^m`
  have hr₁ : ∀ ℓ, 0 < α₁ mp ℓ → p₁ ≤ ℓ := fun ℓ hℓ => by
    by_contra hc
    have e := hs₁ mp ℓ hℓ
    have e2 := hl1 ℓ (not_le.1 hc)
    have e3 := hle₁ mp p₁
    linarith
  have hr₂ : ∀ ℓ, 0 < α₂ mp ℓ → p₂ ≤ ℓ := fun ℓ hℓ => by
    by_contra hc
    have e := hs₂ mp ℓ hℓ
    have e2 := hl2 ℓ (not_le.1 hc)
    have e3 := hle₂ mp p₂
    linarith
  rcases le_or_gt mm p₂ with c2 | c2
  · exact Or.inl (claim_6_7_j_asym_case_a hα₂ hle₁ hind hδ0 hδ1 hlo
      fun ℓ hℓ => c2.trans (hr₂ ℓ hℓ)).1
  rcases le_or_gt mm p₁ with c1 | c1
  · exact Or.inr (Or.inl (claim_6_7_j_asym_case_a hα₁ hle₂ hind hδ0 hδ1 hlo
      fun ℓ hℓ => c1.trans (hr₁ ℓ hℓ)).1)
  have hm₁ : ∀ ℓ, 0 < α₁ mm ℓ → p₁ ≤ ℓ := fun ℓ hℓ => by
    by_contra hl
    replace hl := not_le.1 hl
    have e := hs₁ mm ℓ hℓ
    have hl2 := hl1 ℓ hl
    rw [bsProf_of_lt ind ((hl.trans c1).trans hmp), bsProf_of_lt ind (c1.trans hmp)] at hl2
    rw [bsProf_of_lt ind (hl.trans c1)] at e
    have h3 := hle₁ mm p₁
    rw [bsProf_of_lt ind c1] at h3
    linarith
  have hm₂ : ∀ ℓ, 0 < α₂ mm ℓ → p₂ ≤ ℓ := fun ℓ hℓ => by
    by_contra hl
    replace hl := not_le.1 hl
    have e := hs₂ mm ℓ hℓ
    have hl2 := hl2 ℓ hl
    rw [bsProf_of_lt ind ((hl.trans c2).trans hmp), bsProf_of_lt ind (c2.trans hmp)] at hl2
    rw [bsProf_of_lt ind (hl.trans c2)] at e
    have h3 := hle₂ mm p₂
    rw [bsProf_of_lt ind c2] at h3
    linarith
  rcases le_total p₂ p₁ with c | c
  · exact Or.inr (Or.inr (Or.inr (claim_6_7_j_asym_case_b hα₁ hle₂ hind hδ0 hmp hmax c2
      (hb2 mm) fun ℓ hℓ => c.trans (hm₁ ℓ hℓ)).2))
  · exact Or.inr (Or.inr (Or.inl (claim_6_7_j_asym_case_b hα₂ hle₁ hind hδ0 hmp hmax c1
      (hb1 mm) fun ℓ hℓ => c.trans (hm₂ ℓ hℓ)).2))

/-- **Claim** (Tirole, §6.7.2.3, p. 266), the asymmetric case in limit form ("for `δ` close to
1"): for every `ε > 0`, for all `δ < 1` close enough to 1, in every Markov perfect equilibrium
at least one firm earns per period (`(1 − δ)` times its value) at least `(1/4 − ε)Π(p^m − k)`
from every price when about to move, or at least `(1/4 − ε)Π(p^m)` when committed to `p^m`. -/
theorem claim_6_7_j_asym_limit {ind : S → ℝ} (hind : ∀ j, 0 ≤ ind j) {lo mm mp : S}
    (hlo : lo < mm) (hmp : mm < mp) (hmax : ∀ j, ind j ≤ ind mm) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[<] 1, ∀ α₁ α₂ : S → S → ℝ, IsAmMPE (bsProf ind) (bsProf ind) δ α₁ α₂ →
      (∀ h, (1 / 4 - ε) * ind lo ≤ (1 - δ) * amValue (bsProf ind) δ α₂ α₁ h) ∨
      (∀ h, (1 / 4 - ε) * ind lo ≤ (1 - δ) * amValue (bsProf ind) δ α₁ α₂ h) ∨
      (1 / 4 - ε) * ind mm ≤
        (1 - δ) * amW (bsProf ind) δ α₂ (amValue (bsProf ind) δ α₂ α₁) mm ∨
      (1 / 4 - ε) * ind mm ≤
        (1 - δ) * amW (bsProf ind) δ α₁ (amValue (bsProf ind) δ α₁ α₂) mm := by
  have ta : Tendsto (fun δ : ℝ => δ ^ 2 / (1 + δ + δ ^ 2 + δ ^ 3)) (𝓝[<] 1) (𝓝 (1 / 4)) :=
    claim_6_7_j_case_a_limit.2.mono_left nhdsWithin_le_nhds
  have tb : Tendsto (fun δ : ℝ => δ / (1 + δ) / 2) (𝓝[<] 1) (𝓝 (1 / 4)) := by
    have hc : ContinuousAt (fun δ : ℝ => δ / (1 + δ) / 2) 1 :=
      ContinuousAt.div_const (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)) _
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    norm_num at this ⊢
    exact this
  have e0 : ∀ᶠ δ in 𝓝[<] (1 : ℝ), 0 < δ :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by norm_num))
  have e1 : ∀ᶠ δ in 𝓝[<] (1 : ℝ), δ < 1 := self_mem_nhdsWithin
  have ea := ta.eventually (lt_mem_nhds (show 1 / 4 - ε < 1 / 4 by linarith))
  have eb := tb.eventually (lt_mem_nhds (show 1 / 4 - ε < 1 / 4 by linarith))
  filter_upwards [e0, e1, ea, eb] with δ h0 h1 ha hb α₁ α₂ heq
  have hlo0 := hind lo
  have hmm0 := hind mm
  have h1d : 0 < 1 - δ := by linarith
  have hca : (1 / 4 - ε) * ind lo ≤ (1 - δ) * (δ ^ 2 * ind lo / (1 - δ ^ 4)) := by
    have e : (1 - δ) * (δ ^ 2 * ind lo / (1 - δ ^ 4)) =
        δ ^ 2 / (1 + δ + δ ^ 2 + δ ^ 3) * ind lo := by
      have : 1 - δ ^ 4 = (1 + δ + δ ^ 2 + δ ^ 3) * (1 - δ) := by ring
      rw [this]; field_simp
    rw [e]; exact mul_le_mul_of_nonneg_right ha.le hlo0
  have hcb : (1 / 4 - ε) * ind mm ≤ δ / (1 + δ) * (ind mm / 2) := by
    have e : δ / (1 + δ) * (ind mm / 2) = δ / (1 + δ) / 2 * ind mm := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right hb.le hmm0
  rcases claim_6_7_j_asym heq hind h0.le h1 hlo hmp hmax with c | c | c | c
  · exact Or.inl fun h => hca.trans (mul_le_mul_of_nonneg_left (c h) h1d.le)
  · exact Or.inr (Or.inl fun h => hca.trans (mul_le_mul_of_nonneg_left (c h) h1d.le))
  · exact Or.inr (Or.inr (Or.inl (hcb.trans c)))
  · exact Or.inr (Or.inr (Or.inr (hcb.trans c)))

/-- **Footnote 49** (Tirole, p. 266): with a continuum of prices there is no best way to undercut:
if profit is strictly increasing on `[a, p_j)`, no price in `[a, p_j)` maximises it there. -/
theorem footnote_6_49 {ind : ℝ → ℝ} {a pj : ℝ} (hmono : StrictMonoOn ind (Set.Ico a pj)) :
    ¬ ∃ p ∈ Set.Ico a pj, ∀ q ∈ Set.Ico a pj, ind q ≤ ind p := by
  rintro ⟨p, hp, hmax⟩
  have hq : (p + pj) / 2 ∈ Set.Ico a pj := ⟨by linarith [hp.1, hp.2], by linarith [hp.2]⟩
  have := hmono hp hq (by linarith [hp.2])
  linarith [hmax _ hq]

omit [Fintype S] in
/-- **Claim** (Tirole, §6.7.2.3, p. 267), per-firm reading refuted: when both firms charge the
same price `p` (a symmetric steady state), each earns `Π(p)/2 ≤ Π(p^m)/2 < (4/7)Π(p^m)` per
period, so "each firm's per-period profit exceeds `(4/7)Π(p^m)`" cannot hold per firm. -/
theorem claim_6_7_k_per_firm {ind : S → ℝ} {mm : S} (hmax : ∀ j, ind j ≤ ind mm)
    (hpos : 0 < ind mm) (p : S) : bsProf ind p p < 4 / 7 * ind mm := by
  simp only [bsProf, lt_irrefl, ↓reduceIte]
  linarith [hmax p]

/-- **Claim** (Tirole, p. 267), the per-firm reading fails in the Table 6.1 equilibrium: at the
focal price each firm's per-period profit (×36) is `(1 − δ)V(p₃) = 4.5 = Π(p^m)/2 < (4/7)·9`,
while the industry's, `9`, does exceed `(4/7)Π(p^m)`. -/
theorem claim_6_7_k_table {δ : ℝ} (hδ : 5 / 9 ≤ δ) (hδ1 : δ < 1) :
    (1 - δ) * amValue kd36 δ (kdReaction (kdAlpha δ)) (kdReaction (kdAlpha δ)) 3 = 9 / 2 ∧
    (9 / 2 : ℝ) < 4 / 7 * 9 ∧ 4 / 7 * 9 ≤ (9 : ℝ) := by
  obtain ⟨h1, -⟩ := claim_6_4_d hδ hδ1
  obtain ⟨h2, -⟩ := (claim_6_4_d hδ hδ1).2
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [h1, h2]
  have : 1 - δ ≠ 0 := by linarith
  field_simp

/-! ### §6.7.2.4 The renegotiation-proof equilibrium -/

/-- The reaction function `R*` of §6.7.2.4 (Tirole, p. 267): `R*(p) = p̲` if `p̲ < p < p^m`,
`p^m` otherwise (`lo` plays `p̲`, `mm` plays `p^m`). -/
def rsR (lo mm : S) : S → S := fun h => if lo < h ∧ h < mm then lo else mm

/-- `Π(p^m)/(2(1 − δ))`: the value at the focal price `p^m`. -/
noncomputable def rsA (ind : S → ℝ) (δ : ℝ) (mm : S) : ℝ := ind mm / 2 / (1 - δ)

/-- The valuations `V(p)` of `(R*, R*)`. -/
noncomputable def mpbRsV (ind : S → ℝ) (δ : ℝ) (lo mm : S) (h : S) : ℝ :=
  if lo < h ∧ h < mm then (1 + δ) * ind lo + δ ^ 2 * rsA ind δ mm
  else if h = mm then rsA ind δ mm else if mm < h then ind mm + δ * rsA ind δ mm
  else δ * rsA ind δ mm

/-- The valuations `W(p)` of `(R*, R*)`. -/
noncomputable def mpbRsW (ind : S → ℝ) (δ : ℝ) (lo mm : S) (k : S) : ℝ :=
  if k ≤ lo then ind k + δ * rsA ind δ mm else if k < mm then δ ^ 2 * rsA ind δ mm
  else if k = mm then rsA ind δ mm else δ * rsA ind δ mm

omit [Fintype S] in
/-- The four regions of the grid: `p ≤ p̲`, `p̲ < p < p^m`, `p = p^m`, `p > p^m`. -/
theorem rs_cases (lo mm h : S) :
    h ≤ lo ∨ (lo < h ∧ h < mm) ∨ h = mm ∨ mm < h := by
  rcases le_or_gt h lo with h1 | h1
  · exact Or.inl h1
  · rcases lt_trichotomy h mm with h2 | h2 | h2
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr h2))

/-- **Exercise 6.11** (Tirole, p. 267; Answer: see Maskin–Tirole 1988), general form: on any
finite ordered grid, with `Π ≥ 0` maximal at `p^m`, nondecreasing up to `p̲ < p^m`, `(R*, R*)` is
a symmetric Markov perfect equilibrium (against all behaviour strategies) whenever
(C1) `(1 + δ)Π(p̲) ≥ δΠ(p^m)/2` and (C2) `(1 + δ)Π(p) < δΠ(p^m)/2` for `p < p̲` (the book's
definition of `p̲`), (C3) `(1 + 2δ)Π(p̲) ≤ δΠ(p^m)` (a fine grid: `Π(p̲) ≈ Π(p^m)/4`) and (C4)
`Π(p) ≤ (1 + δ)Π(p̲) + δ²Π(p^m)/2` for `p̲ < p < p^m` (`δ` close to 1 given the grid). -/
theorem exercise_6_11 {ind : S → ℝ} {δ : ℝ} {lo mm : S} (hind : ∀ j, 0 ≤ ind j)
    (hmax : ∀ j, ind j ≤ ind mm) (hmono : ∀ j, j ≤ lo → ind j ≤ ind lo) (hlo : lo < mm)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (C1 : δ * ind mm / 2 ≤ (1 + δ) * ind lo)
    (C2 : ∀ j, j < lo → (1 + δ) * ind j < δ * ind mm / 2)
    (C3 : (1 + 2 * δ) * ind lo ≤ δ * ind mm)
    (C4 : ∀ k, lo < k → k < mm → ind k ≤ (1 + δ) * ind lo + δ ^ 2 * ind mm / 2) :
    IsAmMPE (bsProf ind) (bsProf ind) δ (amPure (rsR lo mm)) (amPure (rsR lo mm)) := by
  set A := rsA ind δ mm with hAdef
  set M := ind mm
  set L := ind lo
  have h1d : 0 < 1 - δ := by linarith
  have hA : A = M / 2 + δ * A := by rw [hAdef, rsA]; field_simp; ring
  have hA0 : 0 ≤ A := by rw [hAdef, rsA]; have := hind mm; positivity
  have hm1 : δ * A ≤ A := by nlinarith
  have hm2 : δ ^ 2 * A ≤ δ * A := by nlinarith
  have hm3 : δ ^ 3 * A ≤ δ ^ 2 * A := by nlinarith
  have hp3 : 0 ≤ δ ^ 3 * A := by positivity
  have hA1 : δ * A - δ ^ 2 * A = δ * M / 2 := by linear_combination δ * hA
  have hA2 : δ ^ 2 * A - δ ^ 3 * A = δ ^ 2 * M / 2 := by linear_combination δ ^ 2 * hA
  have hL0 : 0 ≤ L := hind lo
  have hLM : 2 * L ≤ M := by nlinarith [hind mm]
  have hLM1 : (1 + δ) * L ≤ (1 + δ) * (M / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hVin : ∀ h, lo < h → h < mm → mpbRsV ind δ lo mm h = (1 + δ) * L + δ ^ 2 * A :=
    fun h h1 h2 => by simp [mpbRsV, h1, h2, hAdef, L]
  have hVmm : mpbRsV ind δ lo mm mm = A := by simp [mpbRsV, hAdef]
  have hVgt : ∀ h, mm < h → mpbRsV ind δ lo mm h = M + δ * A := fun h h1 => by
    simp [mpbRsV, h1, h1.ne', not_lt.2 h1.le, hAdef, M]
  have hVle : ∀ h, h ≤ lo → mpbRsV ind δ lo mm h = δ * A := fun h h1 => by
    simp [mpbRsV, not_lt.2 h1, (lt_of_le_of_lt h1 hlo).ne, not_lt.2 (h1.trans hlo.le), hAdef]
  have hWle : ∀ k, k ≤ lo → mpbRsW ind δ lo mm k = ind k + δ * A := fun k h1 => by
    simp [mpbRsW, h1, hAdef]
  have hWin : ∀ k, lo < k → k < mm → mpbRsW ind δ lo mm k = δ ^ 2 * A := fun k h1 h2 => by
    simp [mpbRsW, not_le.2 h1, h2, hAdef]
  have hWmm : mpbRsW ind δ lo mm mm = A := by simp [mpbRsW, not_le.2 hlo, hAdef]
  have hWgt : ∀ k, mm < k → mpbRsW ind δ lo mm k = δ * A := fun k h1 => by
    simp [mpbRsW, not_le.2 (hlo.trans h1), not_lt.2 h1.le, h1.ne', hAdef]
  have hRin : ∀ h, lo < h → h < mm → rsR lo mm h = lo := fun h h1 h2 => by simp [rsR, h1, h2]
  have hRout : ∀ h, ¬ (lo < h ∧ h < mm) → rsR lo mm h = mm := fun h h1 => by simp [rsR, h1]
  refine (claim_6_7_i hδ0 hδ1).2 ⟨mpbRsV ind δ lo mm, mpbRsW ind δ lo mm,
    isEq617_of (fun h => ?_) (fun k => ?_) (fun h k => ?_) (fun h => (amPure_reaction _ h).2)
      (fun h k => (amPure_reaction _ h).1 k)⟩
  · rw [amPure_sum]
    rcases rs_cases lo mm h with hh | ⟨hh1, hh2⟩ | hh | hh
    · rw [hRout h (fun c => absurd c.1 (not_lt.2 hh)), hVle h hh, hWmm,
        bsProf_of_gt ind (lt_of_le_of_lt hh hlo)]
      ring
    · rw [hRin h hh1 hh2, hVin h hh1 hh2, hWle lo le_rfl, bsProf_of_lt ind hh1]
      ring
    · subst hh
      rw [hRout _ (fun c => lt_irrefl _ c.2), hVmm, hWmm]
      simp only [bsProf, lt_irrefl, ↓reduceIte]
      linarith
    · rw [hRout h (fun c => absurd c.2 (not_lt.2 hh.le)), hVgt h hh, hWmm, bsProf_of_lt ind hh]
  · rw [amPure_sum]
    rcases rs_cases lo mm k with hk | ⟨hk1, hk2⟩ | hk | hk
    · rw [hRout k (fun c => absurd c.1 (not_lt.2 hk)), hWle k hk, hVmm,
        bsProf_of_lt ind (lt_of_le_of_lt hk hlo)]
    · rw [hRin k hk1 hk2, hWin k hk1 hk2, hVle lo le_rfl, bsProf_of_gt ind hk1]
      ring
    · subst hk
      rw [hRout _ (fun c => lt_irrefl _ c.2), hVmm, hWmm]
      simp only [bsProf, lt_irrefl, ↓reduceIte]
      linarith
    · rw [hRout k (fun c => absurd c.2 (not_lt.2 hk.le)), hWgt k hk, hVmm, bsProf_of_gt ind hk]
      ring
  · have hP0 := bsProf_nonneg hind k h
    have hPle := bsProf_le hind k h
    rcases rs_cases lo mm k with hk | ⟨hk1, hk2⟩ | hk | hk
    · rw [hWle k hk]
      have hkL := hmono k hk
      have hkM : (1 + δ) * ind k ≤ (1 + δ) * (M / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have hdk : δ * ind k ≤ δ * L := mul_le_mul_of_nonneg_left hkL hδ0
      rcases rs_cases lo mm h with hh | ⟨hh1, hh2⟩ | hh | hh
      · rw [hVle h hh]
        rcases lt_trichotomy k h with c | c | c
        · rw [bsProf_of_lt ind c]
          have := C2 k (lt_of_lt_of_le c hh)
          nlinarith
        · subst c
          simp only [bsProf, lt_irrefl, ↓reduceIte]
          have : δ * (2 * ind k) ≤ δ * (2 * L) := by nlinarith
          nlinarith
        · rw [bsProf_of_gt ind c]
          have : δ * (2 * L) ≤ δ * M := mul_le_mul_of_nonneg_left hLM hδ0
          nlinarith
      · rw [hVin h hh1 hh2]; nlinarith
      · subst hh; rw [hVmm]; nlinarith
      · rw [hVgt h hh]; nlinarith
    · rw [hWin k hk1 hk2]
      have hC4 := C4 k hk1 hk2
      rcases rs_cases lo mm h with hh | ⟨hh1, hh2⟩ | hh | hh
      · rw [hVle h hh, bsProf_of_gt ind (lt_of_le_of_lt hh hk1)]; nlinarith
      · rw [hVin h hh1 hh2]; nlinarith
      · subst hh; rw [hVmm]; nlinarith
      · rw [hVgt h hh]; nlinarith [hmax k]
    · rw [hk, hWmm]
      rcases rs_cases lo mm h with hh | ⟨hh1, hh2⟩ | hh | hh
      · rw [hVle h hh, bsProf_of_gt ind (lt_of_le_of_lt hh hlo)]; linarith
      · rw [hVin h hh1 hh2, bsProf_of_gt ind hh2]; nlinarith
      · subst hh; rw [hVmm]; simp only [bsProf, lt_irrefl, ↓reduceIte]; linarith
      · rw [hVgt h hh, bsProf_of_lt ind hh]
    · rw [hWgt k hk]
      rcases rs_cases lo mm h with hh | ⟨hh1, hh2⟩ | hh | hh
      · rw [hVle h hh, bsProf_of_gt ind ((lt_of_le_of_lt hh hlo).trans hk)]; linarith
      · rw [hVin h hh1 hh2, bsProf_of_gt ind (hh2.trans hk)]; nlinarith
      · subst hh; rw [hVmm, bsProf_of_gt ind hk]; linarith
      · rw [hVgt h hh]; nlinarith [hmax k]

/-- Industry profit `p(1 − p)` (`D(p) = 1 − p`, `c = 0`) on the finer grid `p_j = j/12`. -/
noncomputable def rsInd12 (j : Fin 13) : ℝ := ((j : ℕ) : ℝ) / 12 * (1 - ((j : ℕ) : ℝ) / 12)

/-- **Exercise 6.11**, an instance (Tirole, p. 267): with `D(p) = 1 − p`, `c = 0` and the grid
`p_j = j/12`, `p^m = 1/2` (`j = 6`) and `p̲ = 1/12` (`j = 1`: `(1 + δ)Π(p̲) ≥ δΠ(p^m)/2 >
(1 + δ)Π(p̲ − k)`), and `(R*, R*)` is a Markov perfect equilibrium for every `δ ∈ [9/10, 1)`. -/
theorem exercise_6_11_instance {δ : ℝ} (hδ : 9 / 10 ≤ δ) (hδ1 : δ < 1) :
    (δ * rsInd12 6 / 2 ≤ (1 + δ) * rsInd12 1 ∧ (1 + δ) * rsInd12 0 < δ * rsInd12 6 / 2) ∧
    IsAmMPE (bsProf rsInd12) (bsProf rsInd12) δ (amPure (rsR 1 6)) (amPure (rsR 1 6)) := by
  refine ⟨⟨by norm_num [rsInd12]; linarith, by norm_num [rsInd12]; linarith⟩,
    exercise_6_11 (fun j => ?_) (fun j => ?_) (fun j hj => ?_) (by decide) (by linarith) hδ1
      ?_ (fun j hj => ?_) ?_ (fun k h1 h2 => ?_)⟩
  · fin_cases j <;> norm_num [rsInd12]
  · fin_cases j <;> norm_num [rsInd12]
  · fin_cases j <;> simp [rsInd12, Fin.le_def] at hj ⊢
    norm_num
  · norm_num [rsInd12]; linarith
  · fin_cases j <;> simp [rsInd12, Fin.lt_def] at hj ⊢
    linarith
  · norm_num [rsInd12]; linarith
  · fin_cases k <;> simp [rsInd12, Fin.lt_def] at h1 h2 ⊢ <;> nlinarith

/-! ### §6.4.1 Remark 1: the Table 6.1 equilibrium under capacity constraints -/

/-- **Remark 1** (Tirole, §6.4.1, p. 255), the capacity-constrained alternating-move game: sales
of a firm with capacity `K` charging `p` against the rival's `p'` (`D(p) = 1 − p`). The lower
price sells `min(K, D(p))`; at equal prices each sells `min(K, D(p)/2)`; the higher price
serves `min(K, D̃(p))`, with `D̃` the efficient-rationing residual demand (Ch 5's `effResid`)
left by the rival's sales `min(K, D(p'))`. -/
noncomputable def kcSales (K p p' : ℝ) : ℝ :=
  if p < p' then min K (1 - p) else if p = p' then min K ((1 - p) / 2)
  else min K (ShortRunPriceCompetition.effResid (fun q => 1 - q) (min K (1 - p')) p)

/-- Firm profit `p_k · sales` on the grid `p_h = h/6` (`c = 0`) with capacities `1/4` each
(Tirole, p. 255: the stationary capacity `D(p₃)/2`). -/
noncomputable def kcProfit (k h : Fin 7) : ℝ :=
  kdPrice k * kcSales (1 / 4) (kdPrice k) (kdPrice h)

/-- The capacity-constrained profits used below: at `p₃` a firm earns `1/8` (its capacity
`1/4` times `1/2`) whether its rival charges `p₃`, `p₂` or `p₁` (the rival's capacity leaves
residual demand `1/2 − 1/4 = 1/4`), and at `p₁` it earns `1/24` (capacity binds) whatever the
rival charges among `p₁, p₂, p₃`. -/
theorem kc_values :
    kcProfit 3 3 = 1 / 8 ∧ kcProfit 3 2 = 1 / 8 ∧ kcProfit 3 1 = 1 / 8 ∧
    kcProfit 1 1 = 1 / 24 ∧ kcProfit 1 2 = 1 / 24 ∧ kcProfit 1 3 = 1 / 24 := by
  norm_num [kcProfit, kcSales, kdPrice, ShortRunPriceCompetition.effResid]

/-- **Remark 1** (Tirole, §6.4.1, p. 255): with capacities `1/4` each (the stationary capacity
at `p₃`), the Table 6.1 equilibrium at `p₃` is no longer an equilibrium: for EVERY `δ ∈ [0, 1)`
and every probability `a` of relenting at `p₁`, the Table 6.1 strategies `kdReaction a` are not
a Markov perfect equilibrium of the capacity-constrained alternating-move game. The threat to
answer `p₂` by `p₁` is not credible: charging `p₃` against `p₂` earns `1/8` (the rival cannot
serve the market), versus `1/24` at `p₁`, and leads to the focal price at once; in equilibrium
`V(p₁) ≤ V(p₃)`, so the deviation gains at least `(1 + δ)/12`. (Without capacity constraints
these strategies are an MPE for `δ ∈ [5/9, 1)`, `exercise_6_10`.) -/
theorem remark_6_4_1_capacity {δ a : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ¬ IsAmMPE kcProfit kcProfit δ (kdReaction a) (kdReaction a) := by
  rintro ⟨hR, -, hb, -⟩
  have ha0 : 0 ≤ a := by simpa [kdReaction] using (hR 1).1 3
  have ha1 : 0 ≤ 1 - a := by simpa [kdReaction] using (hR 1).1 1
  have hc := (claim_6_7_h hR hR hδ0 hδ1).1 hb
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := kc_values
  set V := amValue kcProfit δ (kdReaction a) (kdReaction a)
  have b3 : V 3 = 8⁻¹ + δ * 8⁻¹ + δ ^ 2 * V 3 := by
    simpa [amReward, kdReaction, Fin.sum_univ_succ, v1] using
      am_bellman (prof := kcProfit) hR hR hδ0 hδ1 3
  have b1 : V 1 = (1 - a) * (24⁻¹ + δ * ((1 - a) * 24⁻¹ + a * 24⁻¹) +
      δ ^ 2 * ((1 - a) * V 1 + a * V 3)) + a * (8⁻¹ + δ * 8⁻¹ + δ ^ 2 * V 3) := by
    simpa [amReward, kdReaction, Fin.sum_univ_succ, v1, v3, v4, v6] using
      am_bellman (prof := kcProfit) hR hR hδ0 hδ1 1
  have b2 : V 2 = 24⁻¹ + δ * ((1 - a) * 24⁻¹ + a * 24⁻¹) +
      δ ^ 2 * ((1 - a) * V 1 + a * V 3) := by
    simpa [amReward, kdReaction, Fin.sum_univ_succ, v4, v5, v6] using
      am_bellman (prof := kcProfit) hR hR hδ0 hδ1 2
  have d : 8⁻¹ + δ * 8⁻¹ + δ ^ 2 * V 3 ≤ V 2 := by
    simpa [amReward, kdReaction, Fin.sum_univ_succ, v1, v2] using hc 2 3
  have hE : V 1 - V 3 = -(1 - a) * (1 + δ) / 12 + δ ^ 2 * (1 - a) ^ 2 * (V 1 - V 3) := by
    linear_combination b1 - b3
  have hP : (1 + δ) / 12 ≤ δ ^ 2 * (1 - a) * (V 1 - V 3) := by linarith
  have hX : δ ^ 2 * (1 - a) * (V 1 - V 3) * (1 - δ ^ 2 * (1 - a) ^ 2) =
      -(δ ^ 2 * (1 - a) ^ 2 * (1 + δ) / 12) := by
    linear_combination (δ ^ 2 * (1 - a)) * hE
  have hq : δ ^ 2 < 1 := by nlinarith
  have ht : (1 - a) ^ 2 ≤ 1 := by nlinarith
  have hpos : 0 < 1 - δ ^ 2 * (1 - a) ^ 2 := by nlinarith [sq_nonneg δ, sq_nonneg (1 - a)]
  have h1 : 0 < δ ^ 2 * (1 - a) * (V 1 - V 3) * (1 - δ ^ 2 * (1 - a) ^ 2) :=
    mul_pos (by linarith) hpos
  have h2 : 0 ≤ δ ^ 2 * (1 - a) ^ 2 * (1 + δ) / 12 := by positivity
  linarith

end TIO.DynamicPriceCompetition

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Reputation for friendly behaviour (Tirole, §6.5, pp. 256-261)

**The prisoner's dilemma of Figure 6.4** (`true` = cooperate `C`, `false` = fink `F`):
`repPay a b` is a player's payoff when he plays `a` and his opponent `b`; `repStage` is the same
game in MWG's form `g : Fin 2 → (Fin 2 → Bool) → ℝ`, so that MWG's repeated-game machinery
(`IsStageNash`, `IsFiniteRepeatedSPNE`, `IsRepeatedSPNE`, `nashReversion`) applies.

* `figure_6_4`, `claim_6_5_a`: `F` is strictly dominant and `(F, F)` is the unique Nash
  equilibrium;
* `claim_6_5_b`: repeated `T + 1` times (any discount factor), every subgame-perfect equilibrium
  plays `(F, F)` after every history (MWG's `finite_repeated_spne_iff`);
* `claim_6_5_c`: infinitely repeated, the grim trigger strategies (Nash reversion to `(F, F)`)
  sustaining `(C, C)` are a perfect equilibrium iff `δ ≥ 1/4`.

**The Kreps–Milgrom–Roberts–Wilson model (pp. 258-259).** Dates `t = 0, …, T`, `δ = 1`. Each
player is sane (payoffs of Figure 6.4) with probability `1 − α` and crazy with probability `α`;
the crazy type cooperates as long as the opponent has always cooperated, and finks otherwise
(`repCrazy`). Histories are lists of action pairs in chronological order, from the point of view
of the player concerned (own action first; `repSwap` gives the rival's view), and a strategy of a
sane type is a pure strategy `RepStrat` on such histories (the game is symmetric, so one type
serves both players). `repCont s o n x` is the payoff over the `n` dates following `x` when the
player uses `s` against `o`. Sequential rationality `repSeqOpt T μ s c o x`: at history `x`,
holding belief `μ` that the rival is crazy (strategy `c`, else the sane strategy `o`), no
strategy gives a higher expected payoff over the remaining dates.

* `rep_backward`: the backward-induction engine. On the histories extending `h`, if each rival
  crazy type's play there depends only on the date (or is believed absent), then any sequentially
  rational sane strategies fink at every history up to date `T`, for every system of beliefs.
* `claim_6_5_d_eqm`, `footnote_6_36`, `claim_6_5_d`: after a fink by player 1 (who must then be
  sane: `rep_crazy_never_first`), both finking to the end is an equilibrium continuation and the
  only one, and a sane player who finks at date 0 gets at most `4`.
* `claim_6_5_e_guarantee`: the crazy type's own strategy guarantees a sane player
  `α·3(T + 1) + (1 − α)(−1)` whatever the sane rival does; `claim_6_5_e`: there is `T₀` such
  that at every history of full cooperation `x` with `T − |x| ≥ T₀` finking is not sequentially
  rational for a sane player holding the (Bayes) belief `α` (`footnote_6_37`), whatever the sane
  rival's strategy, provided play after the fink is sequentially rational;
  `claim_6_5_e_date0` (date `0`); `claim_6_5_e_instance`: "always fink" is not an equilibrium.
* `claim_6_5_f_zero` (`α = 0`), `claim_6_5_g`, `footnote_6_39`: with no crazy type, or with a
  crazy type who always cooperates, sane players fink at every history in every sequentially
  rational profile, and always finking is sequentially rational.
* `claim_6_5_h_guarantee`: with tit-for-tat craziness, tit-for-tat guarantees the same
  `α·3(T + 1) − (1 − α)`; against tit for tat any strategy earns at most `3n + 1` over `n`
  dates (`repTFT_le`), so finking first costs at least `2` against the crazy type
  (`claim_6_5_h_crazy`); but tit for tat forgives, so a date-`0` fink earns `3(n + 1)` over
  `n + 2` dates against it (`claim_6_5_h_forgives`) and the `≤ 4` bound of §6.5.1 fails. The
  equilibrium claim itself is OPEN (cited, Kreps et al. 1982).

Departures (docs/corrections.md): the crazy type cooperates from date `0` (the book prints "date
1", but play starts at `t = 0` and the payoff `3(T + 1)` counts date `0`); `δ ≥ 1/4` is our
threshold for `claim_6_5_c`; strategies of sane types are pure; "cooperation as long as
`t ≤ T − T₀`" is proved in the one-shot form above (finking at a history of full cooperation is
not optimal), not as a description of a particular equilibrium (whose existence is not proved).
-/

namespace TIO.DynamicPriceCompetition

open MWG.MarketPower MWG.DynamicGames Function

/-! ### The prisoner's dilemma (Figure 6.4) -/

/-- The payoffs of Figure 6.4 (p. 258) to a player who plays `a` against `b`
(`true` = cooperate `C`, `false` = fink `F`): `(C,C) ↦ 3`, `(C,F) ↦ −1`, `(F,C) ↦ 4`,
`(F,F) ↦ 0`. -/
def repPay : Bool → Bool → ℝ
  | true, true => 3
  | true, false => -1
  | false, true => 4
  | false, false => 0

/-- Figure 6.4 as a two-player stage game in MWG's form: player `i` plays `x i`, his rival
`x (1 - i)`. -/
def repStage (i : Fin 2) (x : Fin 2 → Bool) : ℝ := repPay (x i) (x (1 - i))

theorem repPay_gain (b : Bool) : repPay true b + 1 ≤ repPay false b := by
  cases b <;> norm_num [repPay]

theorem repPay_le_four (a b : Bool) : repPay a b ≤ 4 := by
  cases a <;> cases b <;> norm_num [repPay]

theorem repPay_fink_nonpos (a : Bool) : repPay a false ≤ 0 := by
  cases a <;> norm_num [repPay]

theorem repStage_bound (i : Fin 2) (x : Fin 2 → Bool) : |repStage i x| ≤ 4 := by
  unfold repStage
  cases x i <;> cases x (1 - i) <;> norm_num [repPay]

/-- **Figure 6.4** (Tirole, p. 258). The payoff matrix (player 1 chooses the row):
`(C,C) = (3,3)`, `(C,F) = (−1,4)`, `(F,C) = (4,−1)`, `(F,F) = (0,0)`. -/
theorem figure_6_4 :
    (repStage 0 ![true, true], repStage 1 ![true, true]) = (3, 3) ∧
    (repStage 0 ![true, false], repStage 1 ![true, false]) = (-1, 4) ∧
    (repStage 0 ![false, true], repStage 1 ![false, true]) = (4, -1) ∧
    (repStage 0 ![false, false], repStage 1 ![false, false]) = (0, 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [repStage, repPay]

theorem repStage_update (q : Fin 2 → Bool) (i : Fin 2) (a : Bool) :
    repStage i (update q i a) = repPay a (q (1 - i)) := by
  fin_cases i <;> simp [repStage, update]

/-- **Claim** (Tirole, §6.5.1, p. 258). In the one-shot prisoner's dilemma finking is a
(strictly) dominant strategy for both players, and the only Nash equilibrium is `(F, F)`. -/
theorem claim_6_5_a :
    (∀ i (q : Fin 2 → Bool), repStage i (update q i true) < repStage i (update q i false)) ∧
    ∀ q : Fin 2 → Bool, IsStageNash repStage q ↔ q = fun _ => false := by
  refine ⟨fun i q => ?_, fun q => ⟨fun hq => ?_, fun hq => ?_⟩⟩
  · rw [repStage_update, repStage_update]
    linarith [repPay_gain (q (1 - i))]
  · funext j
    have h := hq j false
    rw [repStage_update] at h
    unfold repStage at h
    cases hj : q j
    · rfl
    · rw [hj] at h
      linarith [repPay_gain (q (1 - j))]
  · subst hq
    intro i a
    rw [repStage_update]
    cases a <;> simp [repStage, repPay]

theorem repStage_nash : IsStageNash repStage (fun _ => false) :=
  (claim_6_5_a.2 _).2 rfl

/-- **Claim** (Tirole, §6.5.1, p. 258). Repeating the prisoner's dilemma `T + 1` times does not
help: in every subgame-perfect equilibrium both players fink after every history (whatever the
discount factor), and for `δ ≥ 0` always finking is subgame perfect (MWG's
`finite_repeated_spne_iff`, backward induction). -/
theorem claim_6_5_b (δ : ℝ) (T : ℕ) :
    (∀ σ : OSProfile fun _ : Fin 2 => Bool, IsFiniteRepeatedSPNE repStage δ (T + 1) σ →
      ∀ h : OSHist fun _ : Fin 2 => Bool, h.length ≤ T → osPlay σ h = fun _ => false) ∧
    (0 ≤ δ → IsFiniteRepeatedSPNE repStage δ (T + 1) (fun _ _ => false)) := by
  have huniq : ∀ q, IsStageNash repStage q → q = fun _ => false := fun q => (claim_6_5_a.2 q).1
  refine ⟨fun σ hσ h hh => (finite_repeated_unique_spne huniq hσ).1 h (by omega), fun hδ => ?_⟩
  exact (finite_repeated_spne_iff hδ repStage_nash huniq _).2 fun _ _ => rfl

/-- **Claim** (Tirole, §6.5.1, p. 258). In the infinitely repeated prisoner's dilemma, collusion
`(C, C)` is sustained by the threat to revert to `(F, F)` forever (grim trigger, MWG's
`nashReversion`) iff `δ ≥ 1/4`; `(F, F)` remains the only Nash equilibrium of each period's game
(`claim_6_5_a`). -/
theorem claim_6_5_c {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsRepeatedSPNE repStage δ (nashReversion (fun _ _ => true) fun _ => false) ↔ 1 / 4 ≤ δ := by
  have h1δ : (0 : ℝ) < 1 - δ := by linarith
  rw [nashReversion_spne_iff hδ0 hδ1 repStage_bound _ repStage_nash]
  simp only [pathValue_const repStage hδ0 hδ1]
  have h0 : ∀ i, repStage i (fun _ => false) = 0 := fun i => by simp [repStage, repPay]
  have h3 : ∀ i, repStage i (fun _ => true) = 3 := fun i => by simp [repStage, repPay]
  simp only [h0, h3, zero_div, mul_zero, add_zero]
  constructor
  · intro h
    have := h 0 0 false (by simp)
    rw [repStage_update] at this
    simp only [repPay] at this
    rw [le_div_iff₀ h1δ] at this
    linarith
  · intro hδ t i a ha
    have ha' : a = false := by cases a <;> simp_all
    subst ha'
    rw [repStage_update]
    simp only [repPay]
    rw [le_div_iff₀ h1δ]
    linarith

/-! ### The Kreps–Milgrom–Roberts–Wilson model (pp. 258-259) -/

/-- Histories of the finitely repeated game: the action pairs of dates `0, …, t − 1` in
chronological order, as seen by one player (own action first). -/
abbrev RepHist := List (Bool × Bool)

/-- A pure strategy (of a sane type): an action after each history. -/
abbrev RepStrat := RepHist → Bool

/-- The same history from the rival's point of view. -/
def repSwap (h : RepHist) : RepHist := h.map Prod.swap

/-- The payoff `∑` (no discounting, `δ = 1`) over the `n` dates following the history `x` of a
player using `s` against a rival using `o`. -/
def repCont (s o : RepStrat) : ℕ → RepHist → ℝ
  | 0, _ => 0
  | n + 1, x => repPay (s x) (o (repSwap x)) + repCont s o n (x ++ [(s x, o (repSwap x))])

/-- The crazy type (p. 258): cooperate as long as the opponent has cooperated, otherwise fink.
(This is also the strategy of claim 6.5.e: "cooperate unless the rival deviates, then fink".) -/
def repCrazy : RepStrat := fun h => h.all fun p => p.2

/-- Always fink. -/
def repFink : RepStrat := fun _ => false

/-- **Sequential rationality** of the sane type's strategy `s` at history `x` of the game with
dates `0, …, T`: with belief `μ` that the rival is crazy (and plays `c`) rather than sane (and
plays `o`), no strategy gives a higher expected payoff over the remaining `T + 1 − |x|` dates. -/
def repSeqOpt (T : ℕ) (μ : ℝ) (s c o : RepStrat) (x : RepHist) : Prop :=
  ∀ s' : RepStrat,
    μ * repCont s' c (T + 1 - x.length) x + (1 - μ) * repCont s' o (T + 1 - x.length) x ≤
      μ * repCont s c (T + 1 - x.length) x + (1 - μ) * repCont s o (T + 1 - x.length) x

theorem repSwap_swap (h : RepHist) : repSwap (repSwap h) = h := by
  simp [repSwap, List.map_map, Function.comp_def]

theorem repSwap_length (h : RepHist) : (repSwap h).length = h.length := by
  simp [repSwap]

theorem repSwap_prefix {h x : RepHist} (hx : h <+: x) : repSwap h <+: repSwap x :=
  hx.map _

theorem repSwap_prefix_iff {h x : RepHist} : repSwap h <+: x ↔ h <+: repSwap x := by
  constructor
  · intro hx
    have := repSwap_prefix hx
    rwa [repSwap_swap] at this
  · intro hx
    have := repSwap_prefix hx
    rwa [repSwap_swap] at this

theorem repCrazy_swap (x : RepHist) : repCrazy (repSwap x) = x.all fun p => p.1 := by
  simp [repCrazy, repSwap, List.all_map, Function.comp_def]

/-- A crazy player never takes the initiative to fink first (p. 259): if he finks after `x`,
his rival has finked in `x`. -/
theorem rep_crazy_never_first {x : RepHist} (hx : repCrazy x = false) : ∃ p ∈ x, p.2 = false := by
  simpa [repCrazy] using hx

/-- The payoff from `x` depends only on the strategy at histories at least as long as `x`. -/
theorem repCont_congr {s s' o : RepStrat} {L : ℕ} (hag : ∀ z : RepHist, L ≤ z.length → s' z = s z) :
    ∀ n (x : RepHist), L ≤ x.length → repCont s' o n x = repCont s o n x := by
  intro n
  induction n with
  | zero => intro x _; rfl
  | succ n ih =>
    intro x hx
    simp only [repCont, hag x hx]
    rw [ih _ (by simp; omega)]

/-- If `s` finks and the rival's play depends only on the date at the histories extending `b`
of length `L, …, L + k − 1`, the payoff over `k` dates is the same from any two such histories
of length `L`. -/
theorem repCont_len {s q : RepStrat} {b : RepHist} (k : ℕ) :
    ∀ (L : ℕ) (y y' : RepHist), b <+: y → b <+: y' → y.length = L → y'.length = L →
      (∀ z, b <+: z → L ≤ z.length → z.length < L + k → s z = false) →
      (∀ z z', b <+: z → b <+: z' → L ≤ z.length → z.length < L + k → z.length = z'.length →
        q (repSwap z) = q (repSwap z')) →
      repCont s q k y = repCont s q k y' := by
  induction k with
  | zero => intro _ _ _ _ _ _ _ _ _; rfl
  | succ k ih =>
    intro L y y' hy hy' hyl hyl' hs hq
    have hsy : s y = false := hs y hy (by omega) (by omega)
    have hsy' : s y' = false := hs y' hy' (by omega) (by omega)
    have hqy : q (repSwap y) = q (repSwap y') := hq y y' hy hy' (by omega) (by omega) (by omega)
    simp only [repCont, hsy, hsy', hqy]
    congr 1
    refine ih (L + 1) _ _ (hy.trans (List.prefix_append _ _))
      (hy'.trans (List.prefix_append _ _)) (by simp; omega) (by simp; omega)
      (fun z hz h1 h2 => hs z hz (by omega) (by omega))
      (fun z z' hz hz' h1 h2 h3 => hq z z' hz hz' (by omega) (by omega) h3)

/-- **One-shot dominance.** At history `x` (extending `b`) with `m + 1` dates left, suppose that
afterwards `s` finks and each rival type with positive weight plays a date-dependent action. If
`s` is sequentially rational at `x`, it finks at `x`. -/
theorem rep_fink_of_opt {s c o : RepStrat} {b x : RepHist} {μ : ℝ} {m : ℕ} (hμ0 : 0 ≤ μ)
    (hμ1 : μ ≤ 1) (hbx : b <+: x)
    (hs : ∀ z, b <+: z → x.length < z.length → z.length ≤ x.length + m → s z = false)
    (ho : ∀ z z', b <+: z → b <+: z' → x.length < z.length → z.length ≤ x.length + m →
      z.length = z'.length → o (repSwap z) = o (repSwap z'))
    (hc : μ = 0 ∨ ∀ z z', b <+: z → b <+: z' → x.length < z.length →
      z.length ≤ x.length + m → z.length = z'.length → c (repSwap z) = c (repSwap z'))
    (hopt : ∀ s' : RepStrat,
      μ * repCont s' c (m + 1) x + (1 - μ) * repCont s' o (m + 1) x ≤
        μ * repCont s c (m + 1) x + (1 - μ) * repCont s o (m + 1) x) :
    s x = false := by
  by_contra hsx
  have hsx' : s x = true := by simpa using hsx
  set s' : RepStrat := fun z => if z.length = x.length then false else s z with hs'
  have hag : ∀ z : RepHist, x.length + 1 ≤ z.length → s' z = s z := fun z hz => by
    have hne : z.length ≠ x.length := by omega
    simp [hs', hne]
  have key : ∀ q : RepStrat, (∀ z z', b <+: z → b <+: z' → x.length < z.length →
      z.length ≤ x.length + m → z.length = z'.length → q (repSwap z) = q (repSwap z')) →
      repCont s q (m + 1) x + 1 ≤ repCont s' q (m + 1) x := by
    intro q hq
    have hs'x : s' x = false := by simp [hs']
    simp only [repCont, hs'x, hsx']
    rw [repCont_congr hag m _ (by simp)]
    have hlen := repCont_len (s := s) (q := q) (b := b) m (x.length + 1)
      (x ++ [(true, q (repSwap x))]) (x ++ [(false, q (repSwap x))])
      (hbx.trans (List.prefix_append _ _)) (hbx.trans (List.prefix_append _ _)) (by simp)
      (by simp) (fun z hz h1 h2 => hs z hz (by omega) (by omega))
      (fun z z' hz hz' h1 h2 h3 => hq z z' hz hz' (by omega) (by omega) h3)
    rw [hlen]
    linarith [repPay_gain (q (repSwap x))]
  have hko := key o ho
  have h := hopt s'
  rcases hc with hμ | hc
  · subst hμ
    linarith
  · have hkc := key c hc
    nlinarith

/-- **Backward induction in the reputation game.** Let `h` be a history. Suppose that, on the
histories extending `h`, the crazy type of player 2 (strategy `c₂`, as seen by player 1) plays a
date-dependent action or is believed absent by player 1, and likewise for the crazy type of
player 1 (`c₁`) and player 2's beliefs. If the sane strategies `s₁`, `s₂` are sequentially
rational (for the beliefs `μ₁`, `μ₂`, which are otherwise arbitrary) at every history extending
`h` up to date `T`, then both sane types fink at every such history. -/
theorem rep_backward {T : ℕ} {h : RepHist} {s₁ s₂ c₁ c₂ : RepStrat} {μ₁ μ₂ : RepHist → ℝ}
    (hμ₁ : ∀ x, 0 ≤ μ₁ x ∧ μ₁ x ≤ 1) (hμ₂ : ∀ x, 0 ≤ μ₂ x ∧ μ₂ x ≤ 1)
    (hc₂ : (∀ x, h <+: x → μ₁ x = 0) ∨
      ∀ x y, h <+: x → h <+: y → x.length = y.length → c₂ (repSwap x) = c₂ (repSwap y))
    (hc₁ : (∀ x, h <+: x → μ₂ x = 0) ∨
      ∀ x y, h <+: x → h <+: y → x.length = y.length → c₁ x = c₁ y)
    (hs₁ : ∀ x, h <+: x → x.length ≤ T → repSeqOpt T (μ₁ x) s₁ c₂ s₂ x)
    (hs₂ : ∀ x, h <+: x → x.length ≤ T → repSeqOpt T (μ₂ x) s₂ c₁ s₁ (repSwap x)) :
    ∀ x, h <+: x → x.length ≤ T → s₁ x = false ∧ s₂ (repSwap x) = false := by
  suffices H : ∀ m, ∀ x, h <+: x → x.length + m = T → s₁ x = false ∧ s₂ (repSwap x) = false by
    intro x hx hxT
    exact H (T - x.length) x hx (by omega)
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x hx hxm
    have IH : ∀ z, h <+: z → x.length < z.length → z.length ≤ x.length + m →
        s₁ z = false ∧ s₂ (repSwap z) = false := fun z hz h1 h2 =>
      ih (T - z.length) (by omega) z hz (by omega)
    have hrem : T + 1 - x.length = m + 1 := by omega
    refine ⟨?_, ?_⟩
    · have hopt := hs₁ x hx (by omega)
      unfold repSeqOpt at hopt
      rw [hrem] at hopt
      refine rep_fink_of_opt (b := h) (hμ₁ x).1 (hμ₁ x).2 hx
        (fun z hz h1 h2 => (IH z hz h1 h2).1) (fun z z' hz hz' h1 h2 h3 => ?_) ?_ hopt
      · rw [(IH z hz h1 h2).2, (IH z' hz' (by omega) (by omega)).2]
      · rcases hc₂ with h0 | hc
        · exact Or.inl (h0 x hx)
        · exact Or.inr fun z z' hz hz' _ _ h3 => hc z z' hz hz' h3
    · have hopt := hs₂ x hx (by omega)
      unfold repSeqOpt at hopt
      rw [repSwap_length, hrem] at hopt
      have hb : repSwap h <+: repSwap x := repSwap_prefix hx
      refine rep_fink_of_opt (b := repSwap h) (hμ₂ x).1 (hμ₂ x).2 hb
        (fun z hz h1 h2 => ?_) (fun z z' hz hz' h1 h2 h3 => ?_) ?_ hopt
      · rw [repSwap_prefix_iff] at hz
        rw [repSwap_length] at h1 h2
        have := (IH (repSwap z) hz (by rwa [repSwap_length]) (by rwa [repSwap_length])).2
        rwa [repSwap_swap] at this
      · rw [repSwap_prefix_iff] at hz hz'
        rw [repSwap_length] at h1 h2
        rw [(IH (repSwap z) hz (by rwa [repSwap_length]) (by rw [repSwap_length]; omega)).1,
          (IH (repSwap z') hz' (by rw [repSwap_length]; omega)
            (by rw [repSwap_length]; omega)).1]
      · rcases hc₁ with h0 | hc
        · exact Or.inl (h0 x hx)
        · refine Or.inr fun z z' hz hz' _ _ h3 => ?_
          rw [repSwap_prefix_iff] at hz hz'
          exact hc _ _ hz hz' (by rw [repSwap_length, repSwap_length, h3])

/-- Against a rival who finks at all histories extending `x` (within the next `n` dates), the
payoff over those dates is at most `0`. -/
theorem repCont_nonpos {s q : RepStrat} :
    ∀ n (x : RepHist), (∀ z, x <+: z → z.length < x.length + n → q (repSwap z) = false) →
      repCont s q n x ≤ 0 := by
  intro n
  induction n with
  | zero => intro _ _; simp [repCont]
  | succ n ih =>
    intro x hq
    simp only [repCont]
    rw [hq x (List.prefix_refl x) (by omega)]
    have h1 := repPay_fink_nonpos (s x)
    have h2 := ih (x ++ [(s x, false)]) fun z hz hl =>
      hq z ((List.prefix_append _ _).trans hz) (by simp at hl; omega)
    linarith

/-- Always finking against a rival who finks gives `0`. -/
theorem repCont_fink_zero {q : RepStrat} :
    ∀ n (x : RepHist), (∀ z, x <+: z → q (repSwap z) = false) → repCont repFink q n x = 0 := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro x hq
    simp only [repCont]
    rw [hq x (List.prefix_refl x), ih _ fun z hz => hq z ((List.prefix_append _ _).trans hz)]
    simp [repFink, repPay]

/-- After player 1 has finked, the crazy type of player 2 finks at every later history. -/
theorem repCrazy_after_fink {h x : RepHist} (hf : ∃ p ∈ h, p.1 = false) (hx : h <+: x) :
    repCrazy (repSwap x) = false := by
  rw [repCrazy_swap, Bool.eq_false_iff]
  obtain ⟨p, hp, hp1⟩ := hf
  intro hall
  rw [List.all_eq_true] at hall
  have := hall p (hx.subset hp)
  simp_all

/-- **Claim** (Tirole, §6.5.1, p. 259), existence part. After a history `h` in which player 1
has finked, both (sane) players finking until the end is an equilibrium continuation: at every
later history, always finking is sequentially rational for player 1 (whatever his belief about
player 2) and for player 2 (who knows that player 1 is sane, `rep_crazy_never_first`). -/
theorem claim_6_5_d_eqm {T : ℕ} {h : RepHist} (hf : ∃ p ∈ h, p.1 = false) {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    ∀ x, h <+: x → repSeqOpt T μ repFink repCrazy repFink x ∧
      repSeqOpt T 0 repFink repCrazy repFink (repSwap x) := by
  intro x hx
  have hcr : ∀ z, x <+: z → repCrazy (repSwap z) = false := fun z hz =>
    repCrazy_after_fink hf (hx.trans hz)
  have hfk : ∀ z : RepHist, repFink z = false := fun _ => rfl
  refine ⟨fun s' => ?_, fun s' => ?_⟩
  · rw [repCont_fink_zero _ _ hcr, repCont_fink_zero _ _ fun z _ => hfk _]
    have h1 := repCont_nonpos (s := s') (T + 1 - x.length) x fun z hz _ => hcr z hz
    have h2 := repCont_nonpos (s := s') (q := repFink) (T + 1 - x.length) x
      fun z _ _ => hfk _
    nlinarith
  · rw [repCont_fink_zero _ _ fun z _ => hfk _]
    have h2 := repCont_nonpos (s := s') (q := repFink) (T + 1 - (repSwap x).length) (repSwap x)
      fun z _ _ => hfk _
    simp only [zero_mul, zero_add, sub_zero, one_mul, mul_zero]
    exact h2

/-- **Footnote 36** (Tirole, p. 259). After a history `h` in which player 1 has finked, finking
by both sane players at every later date is the ONLY equilibrium continuation: if the sane
strategies are sequentially rational at every history extending `h` (player 1 with any beliefs,
player 2 knowing that player 1 is sane), both fink at all of them (at date `T` finking is
dominant; the crazy player 2 retaliates; backward induction). -/
theorem footnote_6_36 {T : ℕ} {h : RepHist} (hf : ∃ p ∈ h, p.1 = false) {s₁ s₂ : RepStrat}
    {μ₁ : RepHist → ℝ} (hμ₁ : ∀ x, 0 ≤ μ₁ x ∧ μ₁ x ≤ 1)
    (hs₁ : ∀ x, h <+: x → x.length ≤ T → repSeqOpt T (μ₁ x) s₁ repCrazy s₂ x)
    (hs₂ : ∀ x, h <+: x → x.length ≤ T → repSeqOpt T 0 s₂ repCrazy s₁ (repSwap x)) :
    ∀ x, h <+: x → x.length ≤ T → s₁ x = false ∧ s₂ (repSwap x) = false :=
  rep_backward (μ₂ := fun _ => 0) hμ₁ (fun _ => ⟨le_rfl, zero_le_one⟩)
    (Or.inr fun x y hx hy _ => by rw [repCrazy_after_fink hf hx, repCrazy_after_fink hf hy])
    (Or.inl fun _ _ => rfl) hs₁ hs₂

/-- The payoff of a sane player 1 who finks at the history `x`,
when afterwards the sane rival finks: at most `4` against either type of rival. -/
theorem rep_fink_payoff {T : ℕ} {x : RepHist} (hxT : x.length ≤ T) {s₁ s₂ : RepStrat}
    (hsx : s₁ x = false)
    (hs₂ : ∀ z, x ++ [(false, s₂ (repSwap x))] <+: z → z.length ≤ T → s₂ (repSwap z) = false) :
    repCont s₁ repCrazy (T + 1 - x.length) x ≤ 4 ∧ repCont s₁ s₂ (T + 1 - x.length) x ≤ 4 := by
  have hrem : T + 1 - x.length = (T - x.length) + 1 := by omega
  rw [hrem]
  simp only [repCont, hsx]
  refine ⟨?_, ?_⟩
  · have h1 := repPay_le_four false (repCrazy (repSwap x))
    have h2 := repCont_nonpos (s := s₁) (q := repCrazy) (T - x.length)
      (x ++ [(false, repCrazy (repSwap x))])
      fun z hz _ => repCrazy_after_fink ⟨(false, repCrazy (repSwap x)), by simp, rfl⟩ hz
    linarith
  · have h1 := repPay_le_four false (s₂ (repSwap x))
    have h2 := repCont_nonpos (s := s₁) (q := s₂) (T - x.length)
      (x ++ [(false, s₂ (repSwap x))]) fun z hz hl => hs₂ z hz (by simp at hl; omega)
    linarith

/-- **Claim** (Tirole, §6.5.1, p. 259). If a (necessarily sane) player 1 finks at date `0` and
play afterwards is sequentially rational (`footnote_6_36`), his payoff is at most `4`: at most
`4` at date `0` and `0` at dates `1, …, T`, against either type of player 2. -/
theorem claim_6_5_d {T : ℕ} {s₁ s₂ : RepStrat} (h0 : s₁ [] = false) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {μ₁ : RepHist → ℝ} (hμ₁ : ∀ x, 0 ≤ μ₁ x ∧ μ₁ x ≤ 1)
    (hs₁ : ∀ x, [(false, s₂ [])] <+: x → x.length ≤ T → repSeqOpt T (μ₁ x) s₁ repCrazy s₂ x)
    (hs₂ : ∀ x, [(false, s₂ [])] <+: x → x.length ≤ T →
      repSeqOpt T 0 s₂ repCrazy s₁ (repSwap x)) :
    α * repCont s₁ repCrazy (T + 1) [] + (1 - α) * repCont s₁ s₂ (T + 1) [] ≤ 4 := by
  have hfk := footnote_6_36 ⟨(false, s₂ []), by simp, rfl⟩ hμ₁ hs₁ hs₂
  have H := rep_fink_payoff (T := T) (x := []) (by simp) h0
    (fun z hz hl => (hfk z (by simpa [repSwap] using hz) hl).2)
  simp only [List.length_nil, Nat.sub_zero] at H
  nlinarith [H.1, H.2]

/-- The crazy strategy guarantees `−1` against any rival from a history in which the rival has
always cooperated, and `0` from one in which he has not. -/
theorem repCrazy_ge (o : RepStrat) :
    ∀ n (x : RepHist), ((x.all fun p => p.2) = true → -1 ≤ repCont repCrazy o n x) ∧
      ((x.all fun p => p.2) = false → 0 ≤ repCont repCrazy o n x) := by
  intro n
  induction n with
  | zero => intro x; simp [repCont]
  | succ n ih =>
    intro x
    have hcx : repCrazy x = x.all fun p => p.2 := rfl
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · simp only [repCont, hcx, hx]
      cases hd : o (repSwap x)
      · have := (ih (x ++ [(true, false)])).2 (by simp)
        simp only [repPay]; linarith
      · have := (ih (x ++ [(true, true)])).1 (by simp [hx])
        simp only [repPay]; linarith
    · simp only [repCont, hcx, hx]
      have := (ih (x ++ [(false, o (repSwap x))])).2 (by simp [hx])
      revert this
      cases o (repSwap x) <;> simp only [repPay] <;> intro this <;> linarith

/-- Two crazy types facing each other after full cooperation cooperate to the end. -/
theorem repCrazy_self (n : ℕ) :
    ∀ x : RepHist, (x.all fun p => p.1) = true → (x.all fun p => p.2) = true →
      repCont repCrazy repCrazy n x = 3 * n := by
  induction n with
  | zero => intro _ _ _; simp [repCont]
  | succ n ih =>
    intro x h1 h2
    have hc1 : repCrazy x = true := h2
    have hc2 : repCrazy (repSwap x) = true := by rw [repCrazy_swap]; exact h1
    simp only [repCont, hc1, hc2]
    rw [ih _ (by simp [h1]) (by simp [h2])]
    simp only [repPay]
    push_cast
    ring

/-- **Claim** (Tirole, §6.5.1, p. 259), the guarantee. From a history of full cooperation `x`
with `n` dates left, the strategy "cooperate until the rival deviates, then fink" (the crazy
type's) gives a sane player `3n` against a crazy rival and at least `−1` against any sane rival
(he is caught cooperating for at most one period); hence, with belief `α`, at least
`α·3n + (1 − α)(−1)`. At date `0`, `n = T + 1`. -/
theorem claim_6_5_e_guarantee {α : ℝ} (hα1 : α ≤ 1) (o : RepStrat) (n : ℕ)
    {x : RepHist} (h1 : (x.all fun p => p.1) = true) (h2 : (x.all fun p => p.2) = true) :
    α * (3 * n) + (1 - α) * (-1) ≤
      α * repCont repCrazy repCrazy n x + (1 - α) * repCont repCrazy o n x := by
  rw [repCrazy_self n x h1 h2]
  have := ((repCrazy_ge o n x).1 h2)
  nlinarith

/-- For every `α > 0` there is `T₀` with `α·3n + (1 − α)(−1) > 4` for every `n > T₀`. -/
theorem rep_horizon {α : ℝ} (hα0 : 0 < α) :
    ∃ T₀ : ℕ, ∀ n : ℕ, T₀ < n → 4 < α * (3 * n) + (1 - α) * (-1) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (5 / (3 * α))
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) < n := by exact_mod_cast hn
  have h3 : 5 < 3 * α * n := by
    rw [div_lt_iff₀ (by positivity)] at hN
    nlinarith
  nlinarith

/-- **Claim** (Tirole, §6.5.1, p. 259, with footnote 37). For every `α > 0` there is `T₀` such
that, at any history `x` of full cooperation with `T − |x| ≥ T₀` dates left after it, finking is
not sequentially rational for a sane player 1 holding the belief `α` (the Bayes posterior,
`footnote_6_37`), whatever the sane rival's strategy `s₂`, provided play after the fink is
sequentially rational (`footnote_6_36`): the fink yields at most `4`, cooperating until a
deviation yields at least `α·3(T − |x| + 1) − (1 − α) > 4`. In particular cooperation by both
players is observed as long as `t ≤ T − T₀`, in the sense that no sane player finks first. -/
theorem claim_6_5_e {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ T₀ : ℕ, ∀ (T : ℕ) (x : RepHist), (x.all fun p => p.1) = true →
      (x.all fun p => p.2) = true → x.length + T₀ ≤ T →
      ∀ (s₁ s₂ : RepStrat) (μ₁ : RepHist → ℝ), (∀ y, 0 ≤ μ₁ y ∧ μ₁ y ≤ 1) →
      (∀ y, x ++ [(false, s₂ (repSwap x))] <+: y → y.length ≤ T →
        repSeqOpt T (μ₁ y) s₁ repCrazy s₂ y) →
      (∀ y, x ++ [(false, s₂ (repSwap x))] <+: y → y.length ≤ T →
        repSeqOpt T 0 s₂ repCrazy s₁ (repSwap y)) →
      s₁ x = false → ¬ repSeqOpt T α s₁ repCrazy s₂ x := by
  obtain ⟨T₀, hT₀⟩ := rep_horizon hα0
  refine ⟨T₀, fun T x h1 h2 hT s₁ s₂ μ₁ hμ₁ hs₁ hs₂ hsx hopt => ?_⟩
  have hfk := footnote_6_36 ⟨(false, s₂ (repSwap x)), by simp, rfl⟩ hμ₁ hs₁ hs₂
  have H := rep_fink_payoff (by omega) hsx fun z hz hl => (hfk z hz hl).2
  have hg := claim_6_5_e_guarantee hα1 s₂ (T + 1 - x.length) h1 h2
  have hlt := hT₀ (T + 1 - x.length) (by omega)
  have := hopt repCrazy
  nlinarith [H.1, H.2]

/-- **Claim** (Tirole, §6.5.1, p. 259), date `0`. For a sufficiently long horizon `T ≥ T₀`,
finking at date `0` is not optimal for a sane player 1, whatever the sane player 2's strategy
(given sequentially rational play after the fink). By symmetry the same holds for player 2. -/
theorem claim_6_5_e_date0 {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ T₀ : ℕ, ∀ T, T₀ ≤ T → ∀ (s₁ s₂ : RepStrat) (μ₁ : RepHist → ℝ),
      (∀ y, 0 ≤ μ₁ y ∧ μ₁ y ≤ 1) →
      (∀ y, [(false, s₂ [])] <+: y → y.length ≤ T → repSeqOpt T (μ₁ y) s₁ repCrazy s₂ y) →
      (∀ y, [(false, s₂ [])] <+: y → y.length ≤ T → repSeqOpt T 0 s₂ repCrazy s₁ (repSwap y)) →
      s₁ [] = false → ¬ repSeqOpt T α s₁ repCrazy s₂ [] := by
  obtain ⟨T₀, hT₀⟩ := claim_6_5_e hα0 hα1
  exact ⟨T₀, fun T hT s₁ s₂ μ₁ hμ₁ hs₁ hs₂ => hT₀ T [] rfl rfl (by simpa using hT) s₁ s₂ μ₁ hμ₁
    hs₁ hs₂⟩

/-- **Claim 6.5.e, an instance.** The hypotheses of `claim_6_5_e_date0` hold for "always fink"
(`claim_6_5_d_eqm`), and for long horizons "always fink" is NOT sequentially rational at date
`0`: both sane players finking throughout is not an equilibrium. -/
theorem claim_6_5_e_instance {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ T₀ : ℕ, ∀ T, T₀ ≤ T → (∀ y, [(false, repFink [])] <+: y →
      repSeqOpt T α repFink repCrazy repFink y ∧
        repSeqOpt T 0 repFink repCrazy repFink (repSwap y)) ∧
      ¬ repSeqOpt T α repFink repCrazy repFink [] := by
  obtain ⟨T₀, hT₀⟩ := claim_6_5_e_date0 hα0 hα1
  refine ⟨T₀, fun T hT => ⟨claim_6_5_d_eqm ⟨(false, false), by simp [repFink], rfl⟩ hα0.le hα1,
    hT₀ T hT repFink repFink (fun _ => α) (fun _ => ⟨hα0.le, hα1⟩)
      (fun y hy _ => (claim_6_5_d_eqm ⟨(false, false), by simp [repFink], rfl⟩ hα0.le hα1
        y hy).1)
      (fun y hy _ => (claim_6_5_d_eqm ⟨(false, false), by simp [repFink], rfl⟩ hα0.le hα1
        y hy).2) rfl⟩⟩

/-- The Bayes posterior that the rival is crazy, from the prior `α` and the likelihoods `pc`,
`ps` of the observed history under the crazy and the sane type's strategies. -/
noncomputable def repPosterior (α pc ps : ℝ) : ℝ := α * pc / (α * pc + (1 - α) * ps)

/-- A rival's (pure) strategy `o` is consistent with the history `x` (seen by the observer):
it prescribes the actions the rival took. -/
def RepConsistent (o : RepStrat) (x : RepHist) : Prop :=
  ∀ k, k < x.length → o (repSwap (x.take k)) = (x.getD k (true, true)).2

/-- The crazy type is consistent with every history in which both players always cooperated. -/
theorem repCrazy_consistent {x : RepHist} (h1 : (x.all fun p => p.1) = true)
    (h2 : (x.all fun p => p.2) = true) : RepConsistent repCrazy x := by
  intro k hk
  rw [repCrazy_swap]
  have hmem : x.getD k (true, true) ∈ x := by
    rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  have h2' : (x.getD k (true, true)).2 = true := by
    simp only [List.all_eq_true] at h2; exact h2 _ hmem
  rw [h2']
  simp only [List.all_eq_true] at h1 ⊢
  exact fun p hp => h1 p (List.mem_of_mem_take hp)

/-- **Footnote 37** (Tirole, p. 259). If both types' strategies cooperate at dates
`0, …, t − 1`, the history of full cooperation is consistent with both types of rival
(likelihood `1` each), and the posterior is still the prior `α`. -/
theorem footnote_6_37 {α : ℝ} {x : RepHist} (h1 : (x.all fun p => p.1) = true)
    (h2 : (x.all fun p => p.2) = true) {s : RepStrat} (hs : RepConsistent s x) :
    RepConsistent repCrazy x ∧ RepConsistent s x ∧ repPosterior α 1 1 = α := by
  refine ⟨repCrazy_consistent h1 h2, hs, ?_⟩
  simp [repPosterior]

/-! ### §6.5.2: other kinds of craziness -/

/-- **Claim** (Tirole, §6.5.2, p. 259), `α = 0`. Without crazy types (beliefs `0` throughout),
every sequentially rational pair of strategies of the game with dates `0, …, T` has both
players finking at every history (cooperation is not sustainable; `claim_6_5_b`). -/
theorem claim_6_5_f_zero {T : ℕ} {s₁ s₂ c₁ c₂ : RepStrat}
    (hs₁ : ∀ x : RepHist, x.length ≤ T → repSeqOpt T 0 s₁ c₂ s₂ x)
    (hs₂ : ∀ x : RepHist, x.length ≤ T → repSeqOpt T 0 s₂ c₁ s₁ (repSwap x)) :
    ∀ x : RepHist, x.length ≤ T → s₁ x = false ∧ s₂ (repSwap x) = false := by
  intro x hx
  exact rep_backward (h := []) (μ₁ := fun _ => 0) (μ₂ := fun _ => 0)
    (fun _ => ⟨le_rfl, zero_le_one⟩) (fun _ => ⟨le_rfl, zero_le_one⟩)
    (Or.inl fun _ _ => rfl) (Or.inl fun _ _ => rfl) (fun y _ hy => hs₁ y hy)
    (fun y _ hy => hs₂ y hy) x (List.nil_prefix) hx

/-- The crazy type of §6.5.2 who cooperates no matter what. -/
def repAlwaysC : RepStrat := fun _ => true

/-- **Claim** (Tirole, §6.5.2, p. 259). If a crazy player cooperates no matter what, collusion
is not sustainable for any `α`: whatever the beliefs, every sequentially rational pair of sane
strategies finks at every history. -/
theorem claim_6_5_g {T : ℕ} {s₁ s₂ : RepStrat} {μ₁ μ₂ : RepHist → ℝ}
    (hμ₁ : ∀ x, 0 ≤ μ₁ x ∧ μ₁ x ≤ 1) (hμ₂ : ∀ x, 0 ≤ μ₂ x ∧ μ₂ x ≤ 1)
    (hs₁ : ∀ x : RepHist, x.length ≤ T → repSeqOpt T (μ₁ x) s₁ repAlwaysC s₂ x)
    (hs₂ : ∀ x : RepHist, x.length ≤ T → repSeqOpt T (μ₂ x) s₂ repAlwaysC s₁ (repSwap x)) :
    ∀ x : RepHist, x.length ≤ T → s₁ x = false ∧ s₂ (repSwap x) = false := by
  intro x hx
  exact rep_backward (h := []) hμ₁ hμ₂ (Or.inr fun _ _ _ _ _ => rfl)
    (Or.inr fun _ _ _ _ _ => rfl) (fun y _ hy => hs₁ y hy) (fun y _ hy => hs₂ y hy) x
    (List.nil_prefix) hx

/-- Against a rival whose action is fixed, always finking does at least as well as any
strategy. -/
theorem repCont_le_fink (s : RepStrat) (b : Bool) :
    ∀ n (x : RepHist), repCont s (fun _ => b) n x ≤ repCont repFink (fun _ => b) n x := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro x
    simp only [repCont]
    have h1 : repPay (s x) b ≤ repPay (repFink x) b := by
      rw [show repFink x = false from rfl]
      cases s x
      · rfl
      · linarith [repPay_gain b]
    linarith [ih (x ++ [(s x, b)]), ih (x ++ [(repFink x, b)]),
      show repCont repFink (fun _ => b) n (x ++ [(s x, b)]) =
        repCont repFink (fun _ => b) n (x ++ [(repFink x, b)]) from
        repCont_len (b := []) n _ _ _ (List.nil_prefix) (List.nil_prefix) rfl
          (by simp) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)]

/-- **Footnote 39** (Tirole, p. 259). With the always-cooperating crazy type, finking is a
"dominant" strategy for the sane type at each date: always finking is sequentially rational at
every history whatever the beliefs, so the sane players play `F` in each period (and, by
`claim_6_5_g`, only then). -/
theorem footnote_6_39 {T : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (x : RepHist) :
    repSeqOpt T μ repFink repAlwaysC repFink x := by
  intro s'
  have h1 := repCont_le_fink s' true (T + 1 - x.length) x
  have h2 := repCont_le_fink s' false (T + 1 - x.length) x
  have e1 : repCont repFink repFink (T + 1 - x.length) x =
      repCont repFink (fun _ => false) (T + 1 - x.length) x := rfl
  have e2 : repCont s' repFink (T + 1 - x.length) x =
      repCont s' (fun _ => false) (T + 1 - x.length) x := rfl
  have e3 : repCont s' repAlwaysC (T + 1 - x.length) x =
      repCont s' (fun _ => true) (T + 1 - x.length) x := rfl
  have e4 : repCont repFink repAlwaysC (T + 1 - x.length) x =
      repCont repFink (fun _ => true) (T + 1 - x.length) x := rfl
  rw [e1, e2, e3, e4]
  nlinarith

/-- Tit for tat (p. 260): cooperate at date `0`, then do what the rival did on the previous
move. -/
def repTFT : RepStrat := fun h => (h.getLast?.map fun p => p.2).getD true

/-- Tit for tat guarantees `−1` from a history whose last rival move was `C` (or the empty
history) and `0` from one whose last rival move was `F`, against any rival. -/
theorem repTFT_ge (o : RepStrat) :
    ∀ n (x : RepHist), (repTFT x = true → -1 ≤ repCont repTFT o n x) ∧
      (repTFT x = false → 0 ≤ repCont repTFT o n x) := by
  intro n
  induction n with
  | zero => intro x; simp [repCont]
  | succ n ih =>
    intro x
    have hnext : ∀ a b : Bool, repTFT (x ++ [(a, b)]) = b := fun a b => by simp [repTFT]
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · simp only [repCont, hx]
      cases hd : o (repSwap x)
      · have := (ih (x ++ [(true, false)])).2 (hnext _ _)
        simp only [repPay]; linarith
      · have := (ih (x ++ [(true, true)])).1 (hnext _ _)
        simp only [repPay]; linarith
    · simp only [repCont, hx]
      cases hd : o (repSwap x)
      · have := (ih (x ++ [(false, false)])).2 (hnext _ _)
        simp only [repPay]; linarith
      · have := (ih (x ++ [(false, true)])).1 (hnext _ _)
        simp only [repPay]; linarith

/-- Two tit-for-tat players cooperate throughout. -/
theorem repTFT_self (n : ℕ) :
    ∀ x : RepHist, repTFT x = true → repTFT (repSwap x) = true →
      repCont repTFT repTFT n x = 3 * n := by
  induction n with
  | zero => intro _ _ _; simp [repCont]
  | succ n ih =>
    intro x h1 h2
    simp only [repCont, h1, h2]
    rw [ih _ (by simp [repTFT]) (by simp [repTFT, repSwap])]
    simp only [repPay]
    push_cast
    ring

/-- **Claim** (Tirole, §6.5.2, p. 260), the guarantee part. If craziness means playing tit for
tat, then tit for tat guarantees a sane player `α·3(T + 1) + (1 − α)(−1)` from date `0`,
whatever the sane rival does. (That cooperation is then sustained in equilibrium, Kreps et al.
1982, is OPEN: unlike the grim crazy type, tit for tat forgives, so a fink at date `0` is not
punished forever and the bound `4` of `claim_6_5_d` fails.) -/
theorem claim_6_5_h_guarantee {α : ℝ} (hα1 : α ≤ 1) (o : RepStrat) (T : ℕ) :
    α * (3 * (T + 1 : ℕ)) + (1 - α) * (-1) ≤
      α * repCont repTFT repTFT (T + 1) [] + (1 - α) * repCont repTFT o (T + 1) [] := by
  rw [repTFT_self (T + 1) [] rfl rfl]
  have := (repTFT_ge o (T + 1) []).1 rfl
  nlinarith

theorem repTFT_swap_snoc (x : RepHist) (a b : Bool) : repTFT (repSwap (x ++ [(a, b)])) = a := by
  simp [repTFT, repSwap]

/-- **Best reply to tit for tat** (Tirole, §6.5.2, p. 260): against tit for tat, any strategy
earns at most `3n + 1` over `n` dates when tit for tat cooperates next, at most `3n` when it
finks next, and at most `3n` over `n + 1` dates when it finks next (the best is to cooperate
until the last date and fink then). -/
theorem repTFT_le (s : RepStrat) :
    ∀ n (x : RepHist), (repTFT (repSwap x) = true → repCont s repTFT n x ≤ 3 * n + 1) ∧
      (repTFT (repSwap x) = false → repCont s repTFT n x ≤ 3 * n) ∧
      (repTFT (repSwap x) = false → repCont s repTFT (n + 1) x ≤ 3 * n) := by
  intro n
  induction n with
  | zero =>
    intro x
    refine ⟨fun _ => by simp [repCont], fun _ => by simp [repCont], fun hx => ?_⟩
    simp only [repCont, hx]
    have := repPay_fink_nonpos (s x)
    push_cast; linarith
  | succ n ih =>
    have hC : ∀ x : RepHist, repTFT (repSwap x) = true →
        repCont s repTFT (n + 1) x ≤ 3 * ((n + 1 : ℕ) : ℝ) + 1 := by
      intro x hx
      simp only [repCont, hx]
      cases hsx : s x
      · have := (ih (x ++ [(false, true)])).2.1 (repTFT_swap_snoc _ _ _)
        simp only [repPay]; push_cast; linarith
      · have := (ih (x ++ [(true, true)])).1 (repTFT_swap_snoc _ _ _)
        simp only [repPay]; push_cast; linarith
    intro x
    refine ⟨hC x, fun hx => ?_, fun hx => ?_⟩
    · have := (ih x).2.2 hx
      push_cast; linarith
    · rw [repCont]
      simp only [hx]
      cases hsx : s x
      · have := (ih (x ++ [(false, false)])).2.2 (repTFT_swap_snoc _ _ _)
        simp only [repPay]; push_cast; linarith
      · have := hC (x ++ [(true, false)]) (repTFT_swap_snoc _ _ _)
        simp only [repPay]; push_cast at this ⊢; linarith

/-- **Claim** (Tirole, §6.5.2, p. 260), the crazy-type half of the comparison. Against a crazy
(tit-for-tat) rival who cooperates next, a sane player who finks first with `n + 2` dates left
earns at most `3(n + 2) − 2`, at least `2` less than tit for tat itself (`3(n + 2)` from a
history of full cooperation, `repTFT_self`). -/
theorem claim_6_5_h_crazy {s : RepStrat} {x : RepHist} (hx : repTFT (repSwap x) = true)
    (hsx : s x = false) (n : ℕ) :
    repCont s repTFT (n + 2) x ≤ 3 * ((n + 2 : ℕ) : ℝ) - 2 := by
  rw [repCont]
  simp only [hx, hsx]
  have := (repTFT_le s n (x ++ [(false, true)])).2.2 (repTFT_swap_snoc _ _ _)
  simp only [repPay]; push_cast; linarith

/-- Finking at date `0` and cooperating afterwards. -/
def repFinkFirst : RepStrat := fun h => !h.isEmpty

/-- Cooperating against tit for tat from a nonempty history whose last own move was `C`. -/
theorem repFinkFirst_cont (n : ℕ) :
    ∀ x : RepHist, x ≠ [] → repTFT (repSwap x) = true →
      repCont repFinkFirst repTFT n x = 3 * n := by
  induction n with
  | zero => intro _ _ _; simp [repCont]
  | succ n ih =>
    intro x hne hx
    have hs : repFinkFirst x = true := by simp [repFinkFirst, hne]
    simp only [repCont, hs, hx]
    rw [ih _ (by simp) (repTFT_swap_snoc _ _ _)]
    simp only [repPay]; push_cast; ring

/-- **Claim** (Tirole, §6.5.2, p. 260): the argument of §6.5.1 does not carry over to tit-for-tat
craziness. There a first fink yields at most `4` (`claim_6_5_d`) because the crazy type punishes
forever; tit for tat forgives, so finking at date `0` and cooperating afterwards earns `3(n + 1)`
over `n + 2` dates against it (more than `4` once `n ≥ 1`), only `3` less than cooperating. -/
theorem claim_6_5_h_forgives (n : ℕ) :
    repCont repFinkFirst repTFT (n + 2) [] = 3 * ((n + 1 : ℕ) : ℝ) ∧
    repCont repTFT repTFT (n + 2) [] = 3 * ((n + 2 : ℕ) : ℝ) := by
  refine ⟨?_, repTFT_self (n + 2) [] rfl rfl⟩
  have h0 : repFinkFirst [] = false := rfl
  have ht0 : repTFT (repSwap []) = true := rfl
  rw [repCont, repCont]
  simp only [h0, ht0, List.nil_append]
  have h1 : repFinkFirst [(false, true)] = true := rfl
  have ht1 : repTFT (repSwap [(false, true)]) = false := rfl
  simp only [h1, ht1]
  rw [repFinkFirst_cont n _ (by simp) (repTFT_swap_snoc _ _ _)]
  simp only [repPay]; push_cast; ring

end TIO.DynamicPriceCompetition

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Folk theorems (Tirole, §6.7.3, pp. 268-270)

The constituent game is MWG's stage game `g : I → ((i : I) → A i) → ℝ` with bounded payoffs
(Tirole: finite pure-strategy sets); the repeated game, its discounted payoff
`Vⁱ = ∑ δᵗΠⁱ(a(t))` (`osValue`), the average payoff `vⁱ = (1 − δ)Vⁱ`, perfect equilibrium
(`IsRepeatedSPNE`), the reservation utility `Πⁱ* = min max Πⁱ` (`minimaxValue`), and Nash
threats (`nashReversion`) are MWG's (Ch 12, Appendix A).

§6.7.3.1:
* `claim_6_7_m`: no player gets less than `Πⁱ*` in the constituent game (by best-responding)
  or on average in any perfect equilibrium of the repeated game (MWG's `minimax_le_spne_value`);
* `claim_6_7_n`: reservation profits are `0` in the Bertrand game (`sg_minimax`) and in a
  Cournot game (`p(Q) = max(4 − Q, 0)`, `c = 1`, quantities in `[0, 3]`: rivals flood the
  market);
* `claim_6_7_o`: in the Bertrand duopoly every pair of NONNEGATIVE profits with sum at most
  `Πᵐ` is the payoff of a pair of independent mixed strategies (each firm randomises between
  `pᵐ` and a price above the choke price);
* `claim_6_7_p` (Friedman 1971, pure `a`, as in the book's proof), `footnote_6_50`,
  `claim_6_7_p_loss` (the loss `(vⁱ − Πⁱᴺ)(δ + δ² + ⋯)` exceeds any bound for `δ` near 1);
* `claim_6_7_q`, `figure_6_5`: Bertrand: Nash = reservation = `0`, all individually rational
  feasible payoffs are equilibrium payoffs for `δ` near `1`; Cournot: the Nash payoff `1`
  exceeds the reservation value `0`, and every payoff pair above `(1, 1)` with sum at most
  `Πᵐ = 9/4` is an equilibrium payoff enforced by Nash punishments for `δ` near `1`; all pure
  Cournot payoffs have sum at most `9/4`.

§6.7.3.2: `figure_6_6`, `claim_6_7_s`: the coordination game has the two pure Nash equilibria
`(U, L)`, `(D, R)`; repeated three times without discounting, playing `(D, L)` first and then
`(U, L)` twice after compliance, `(D, R)` twice after a deviation, is subgame perfect (MWG's
`IsFiniteRepeatedSPNE`), since `5 + 1 + 1 < 0 + 5 + 5`.

§6.7.3.3: `claim_6_7_v` (the arithmetic of the sketch with the remaining horizon),
`claim_6_7_v_game` (the `n`-player game: crazy rivals play `ftCrazy`, Nash reversion to `aᴺ`;
against all-crazy rivals a deviation with `R + 1` periods left loses at least
`(vⁱ − Πⁱᴺ)R − G`, so with a bounded gain in the other event it is not optimal for `R ≥ T₀`;
an example is `claim_6_7_v_game_instance`) and `claim_6_7_v_average`; the two-player instance with
sequential rationality is `claim_6_5_e` (`Reputation.lean`).

Departures (docs/corrections.md): strategies and the reservation utility are pure (Tirole uses
mixed strategies); `claim_6_7_o` needs nonnegative profits; `claim_6_7_p` is for pure `a` (as
in the book's proof) and reads `δ ≥ δ₀` with `δ < 1`; the Cournot region of Figure 6.5 is
sustained by Nash punishments of finite length (MWG's `proposition_12_AA_5`), feasibility via
public randomisation over pure profiles; the loss in §6.7.3.3 is over the remaining periods,
not `T`.
-/

namespace TIO.DynamicPriceCompetition

open MWG.MarketPower MWG.DynamicGames Function Filter Topology

/-! ### §6.7.3.1 Infinitely repeated games of complete information -/

/-- Individual rationality (Tirole, p. 268): `Πⁱ > Πⁱ*` for every player. -/
def IsFtIndivRational {I : Type*} [DecidableEq I] {A : I → Type*}
    (g : I → ((i : I) → A i) → ℝ) (v : I → ℝ) : Prop :=
  ∀ i, minimaxValue g i < v i

/-- Feasibility by a (pure) action profile (Tirole, p. 268): `Πⁱ = Πⁱ(a)` for every player. -/
def IsFtFeasible {I : Type*} {A : I → Type*} (g : I → ((i : I) → A i) → ℝ) (v : I → ℝ) :
    Prop :=
  ∃ a : (i : I) → A i, ∀ i, v i = g i a

/-- **Claim** (Tirole, §6.7.3.1, p. 268). Player `i` cannot get less than his reservation
utility `Πⁱ* = min_{a₋ᵢ} max_{aᵢ} Πⁱ`: anticipating any `a₋ᵢ`, his best reply yields at least
`Πⁱ*`; and in every perfect equilibrium of the repeated game his average payoff (from any
history) is at least `Πⁱ*` (MWG's `minimax_le_spne_value`). -/
theorem claim_6_7_m {I : Type*} [DecidableEq I] {A : I → Type*}
    {g : I → ((i : I) → A i) → ℝ} {M : ℝ} (hg : ∀ i x, |g i x| ≤ M) (i : I) :
    (∀ x : (i : I) → A i, minimaxValue g i ≤ bestReplyValue g i x) ∧
    ∀ δ, 0 ≤ δ → δ < 1 → ∀ σ : OSProfile A, IsRepeatedSPNE g δ σ → ∀ h : OSHist A,
      minimaxValue g i ≤ (1 - δ) * osValue (stageU g) δ σ h i :=
  ⟨fun x => ciInf_le ⟨-M, fun _ ⟨y, hy⟩ => hy ▸ bestReplyValue_ge hg i y⟩ x,
    fun _ hδ0 hδ1 _ hσ h => minimax_le_spne_value hδ0 hδ1 hg hσ i h⟩

/-- The Cournot constituent game used for §6.7.3: inverse demand `p(Q) = max(4 − Q, 0)`, unit
cost `1`, quantities in `[0, 3]` (MWG's `cfG`, `pLin4`). -/
noncomputable abbrev ftCournot : Fin 2 → (Fin 2 → Set.Icc (0 : ℝ) 3) → ℝ := cfG pLin4 1 3

theorem ftCournot_bound (i : Fin 2) (q : Fin 2 → Set.Icc (0 : ℝ) 3) : |ftCournot i q| ≤ 9 := by
  have h0 := (q 0).2
  have h1 := (q 1).2
  have hi := (q i).2
  simp only [Set.mem_Icc] at h0 h1 hi
  have hp0 : 0 ≤ pLin4 ((q 0 : ℝ) + q 1) := le_max_right _ _
  have hp4 : pLin4 ((q 0 : ℝ) + q 1) ≤ 4 := max_le (by linarith) (by norm_num)
  unfold ftCournot cfG
  rw [abs_le]
  constructor <;> nlinarith

/-- Flooding: a rival producing `3` drives the price to at most the unit cost. -/
theorem ftCournot_flood (i : Fin 2) (a : Set.Icc (0 : ℝ) 3) :
    ftCournot i (update (fun _ => (⟨3, by norm_num⟩ : Set.Icc (0 : ℝ) 3)) i a) ≤ 0 := by
  unfold ftCournot cfG
  rw [cfG_update_sum, cfG_update_own]
  have ha := a.2
  simp only [Set.mem_Icc] at ha
  have : pLin4 ((a : ℝ) + 3) ≤ 1 := max_le (by linarith) (by norm_num)
  nlinarith

/-- The reservation profit in the Cournot game `ftCournot` is `0`. -/
theorem ftCournot_minimax (i : Fin 2) : minimaxValue ftCournot i = 0 := by
  have hbdd : BddBelow (Set.range fun q : Fin 2 → Set.Icc (0 : ℝ) 3 =>
      bestReplyValue ftCournot i q) :=
    ⟨-9, fun _ ⟨q, hq⟩ => hq ▸ bestReplyValue_ge ftCournot_bound i q⟩
  have hne : Nonempty (Set.Icc (0 : ℝ) 3) := ⟨⟨0, by norm_num⟩⟩
  apply le_antisymm
  · exact (ciInf_le hbdd (fun _ => ⟨3, by norm_num⟩)).trans
      (ciSup_le fun a => ftCournot_flood i a)
  · refine le_ciInf fun q => ?_
    have := le_bestReplyValue ftCournot_bound i q ⟨0, by norm_num⟩
    refine le_trans (le_of_eq ?_) this
    simp [ftCournot, cfG]

/-- **Claim** (Tirole, §6.7.3.1, p. 268). Reservation profits are zero: in the Bertrand price
game (rivals pricing at marginal cost; `sg_minimax`) and in the Cournot quantity game (rivals
flooding the market). Firms cannot be forced to make negative profits. -/
theorem claim_6_7_n {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar) (c : SgPrice)
    (hpbar : 0 ≤ pbar) (i : Fin 2) :
    minimaxValue (bertrandStage (ι := Fin 2) x c) i = 0 ∧ minimaxValue ftCournot i = 0 :=
  ⟨sg_minimax hx c hpbar i, ftCournot_minimax i⟩

/-- The expected profit of firm `i` when the two firms randomise independently, firm `j`
charging `pᵐ` with probability `y j` and `p'` otherwise. -/
noncomputable def ftMixPay (x : ℝ → ℝ) (c pm p' : SgPrice) (y : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  y 0 * y 1 * bertrandStage x c i ![pm, pm] + y 0 * (1 - y 1) * bertrandStage x c i ![pm, p'] +
    (1 - y 0) * y 1 * bertrandStage x c i ![p', pm] +
    (1 - y 0) * (1 - y 1) * bertrandStage x c i ![p', p']

/-- Solving the two bilinear equations of `claim_6_7_o`. -/
theorem ft_mix_solve {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (huw : u + w ≤ 1) :
    ∃ y₀ y₁ : ℝ, 0 ≤ y₀ ∧ y₀ ≤ 1 ∧ 0 ≤ y₁ ∧ y₁ ≤ 1 ∧ y₀ * (1 - y₁ / 2) = u ∧
      y₁ * (1 - y₀ / 2) = w := by
  set d := u - w with hd
  set D := 4 * (1 - u - w) + d ^ 2 with hD
  have hD0 : 0 ≤ D := by nlinarith
  set r := Real.sqrt D with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg D
  have hr2 : r ^ 2 = D := Real.sq_sqrt hD0
  refine ⟨(2 + d - r) / 2, (2 - d - r) / 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- **Claim** (Tirole, §6.7.3.1, p. 268), precise version. In the Bertrand duopoly with
`Πᵐ = Π(pᵐ) > 0`, every pair of profits `(Π¹, Π²)` with `Π¹, Π² ≥ 0` and `Π¹ + Π² ≤ Πᵐ` is
feasible with independent mixed strategies: firm `j` charges `pᵐ` with probability `y_j` and a
price `p'` above the choke price (and above `pᵐ`) otherwise; firm 1 then earns
`Πᵐ y₁(1 − y₂/2)` and firm 2 `Πᵐ y₂(1 − y₁/2)`. (Nonnegativity is needed: profits are never
negative, `claim_6_3_f`.) -/
theorem claim_6_7_o {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpos : 0 < saIndustryProfit x c pm) {v : Fin 2 → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hsum : v 0 + v 1 ≤ saIndustryProfit x c pm) :
    ∃ (p' : SgPrice) (y : Fin 2 → ℝ), (pm : ℝ) < p' ∧ pbar ≤ p' ∧ (∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧
      ∀ i, ftMixPay x c pm p' y i = v i := by
  set S := saIndustryProfit x c pm with hS
  have hpm0 : (0 : ℝ) ≤ pm := pm.2
  set p' : SgPrice := ⟨max ((pm : ℝ) + 1) pbar, le_trans
    (show (0 : ℝ) ≤ pm + 1 by linarith) (le_max_left _ _)⟩ with hp'
  have hlt : (pm : ℝ) < p' := by
    change (pm : ℝ) < max ((pm : ℝ) + 1) pbar
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hge : pbar ≤ (p' : ℝ) := le_max_right _ _
  obtain ⟨hA0, hA1, hB0, hB1⟩ := sg_stage_lead x c pm p' hlt
  have hcc : ∀ i (q : SgPrice), bertrandStage x c i ![q, q] = saIndustryProfit x c q / 2 := by
    intro i q
    rw [← sg_stage_const x c q i]
    congr 1
    funext j
    fin_cases j <;> rfl
  have hzero : saIndustryProfit x c p' = 0 := by
    simp [saIndustryProfit, hx.zero _ hge]
  obtain ⟨y₀, y₁, h0, h1, h2, h3, e0, e1⟩ := ft_mix_solve (div_nonneg (hv 0) hpos.le)
    (div_nonneg (hv 1) hpos.le) (by rw [← add_div, div_le_one hpos]; exact hsum)
  refine ⟨p', ![y₀, y₁], hlt, hge, fun j => ?_, fun i => ?_⟩
  · fin_cases j
    · exact ⟨h0, h1⟩
    · exact ⟨h2, h3⟩
  fin_cases i
  · simp only [ftMixPay, hcc, hA0, hB0, hzero, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have : v 0 = S * (v 0 / S) := by field_simp
    rw [this, ← e0]
    ring
  · simp only [ftMixPay, hcc, hA1, hB1, hzero, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have : v 1 = S * (v 1 / S) := by field_simp
    rw [this, ← e1]
    ring

/-- **Footnote 50** (Tirole, p. 268). `aᴺ` is a Nash equilibrium of the constituent game:
`Πⁱ(aᵢᴺ, a₋ᵢᴺ) ≥ Πⁱ(aᵢ, a₋ᵢᴺ)` for all `i` and `aᵢ ∈ Aᵢ` (MWG's `IsStageNash`). -/
theorem footnote_6_50 {I : Type*} [DecidableEq I] {A : I → Type*}
    (g : I → ((i : I) → A i) → ℝ) (aN : (i : I) → A i) :
    IsStageNash g aN ↔ ∀ i (a : A i), g i (update aN i a) ≤ g i aN :=
  Iff.rfl

/-- **Claim: Friedman's folk theorem** (Tirole, §6.7.3.1, pp. 268-269; Friedman 1971). Let `aᴺ`
be a Nash equilibrium of the constituent game (finitely many players, bounded payoffs) and `a` a
pure profile with `vⁱ = Πⁱ(a) > Πⁱᴺ = Πⁱ(aᴺ)` for all `i`. There is `δ₀ < 1` such that for
every `δ ∈ [δ₀, 1)` the Nash-threat strategies (play `aᵢ` as long as everyone has, `aᵢᴺ`
forever after a deviation) are a perfect equilibrium with average payoffs
`(1 − δ)Vⁱ = vⁱ` (MWG's `proposition_12_AA_3`). -/
theorem claim_6_7_p {I : Type*} [Finite I] [Nonempty I] [DecidableEq I] {A : I → Type*}
    {g : I → ((i : I) → A i) → ℝ} {M : ℝ} (hg : ∀ i x, |g i x| ≤ M) {aN a : (i : I) → A i}
    (haN : IsStageNash g aN) (hgt : ∀ i, g i aN < g i a) :
    ∃ δ₀ < 1, ∀ δ, δ₀ ≤ δ → δ < 1 →
      IsRepeatedSPNE g δ (nashReversion (fun _ => a) aN) ∧
      ∀ i, (1 - δ) * osValue (stageU g) δ (nashReversion (fun _ => a) aN) [] i = g i a := by
  obtain ⟨δ₁, hδ₁, H⟩ := proposition_12_AA_3 hg haN hgt
  refine ⟨max ((δ₁ + 1) / 2) 0, max_lt (by linarith) one_pos, fun δ hδ hδ1 => ?_⟩
  have h1 : (δ₁ + 1) / 2 ≤ δ := le_trans (le_max_left _ _) hδ
  have h0 : 0 ≤ δ := le_trans (le_max_right _ _) hδ
  refine ⟨H δ (by linarith) hδ1 h0, fun i => ?_⟩
  rw [osValue_nashReversion h0 hδ1 hg]
  have := nashReversionValue_on g δ (fun _ => a) aN i 0
  simp only [pathHist] at this
  rw [this, pathValue_const g h0 hδ1]
  have : (1 - δ) ≠ 0 := by linarith
  field_simp

/-- **Claim** (Tirole, §6.7.3.1, p. 269). The gain from deviating is bounded while the loss
`(vⁱ − Πⁱᴺ)(δ + δ² + ⋯) = (vⁱ − Πⁱᴺ)δ/(1 − δ)` tends to infinity as `δ → 1`: it exceeds any
bound `B` for all `δ` close to `1`. -/
theorem claim_6_7_p_loss {k : ℝ} (hk : 0 < k) :
    (∀ δ : ℝ, 0 ≤ δ → δ < 1 → k * ∑' t : ℕ, δ ^ (t + 1) = k * (δ / (1 - δ))) ∧
    ∀ B : ℝ, ∃ δ₀ < 1, ∀ δ, δ₀ < δ → δ < 1 → B < k * (δ / (1 - δ)) := by
  refine ⟨fun δ h0 h1 => ?_, fun B => ?_⟩
  · congr 1
    simp only [pow_succ]
    rw [tsum_mul_right, tsum_geometric_of_lt_one h0 h1, div_eq_inv_mul]
  · set B' := |B| + 1 with hB'
    have hB'0 : 0 < B' := by positivity
    refine ⟨B' / (k + B'), (div_lt_one (by linarith)).2 (by linarith), fun δ hδ hδ1 => ?_⟩
    have h1δ : 0 < 1 - δ := by linarith
    rw [div_lt_iff₀ (by linarith)] at hδ
    rw [mul_div_assoc', lt_div_iff₀ h1δ]
    have : B ≤ |B| := le_abs_self B
    nlinarith

/-- The Cournot equilibrium of `ftCournot`: `q₁ = q₂ = 1`. -/
noncomputable def ftCournotNash : Fin 2 → Set.Icc (0 : ℝ) 3 := fun _ => ⟨1, by norm_num⟩

theorem ftCournotNash_pay (i : Fin 2) : ftCournot i ftCournotNash = 1 := by
  simp [ftCournot, cfG, ftCournotNash, pLin4]
  norm_num

theorem ftCournotNash_nash : IsStageNash ftCournot ftCournotNash := by
  intro i a
  rw [ftCournotNash_pay]
  unfold ftCournot cfG ftCournotNash
  rw [cfG_update_sum, cfG_update_own]
  have ha := a.2
  simp only [Set.mem_Icc] at ha
  have : pLin4 ((a : ℝ) + 1) = 3 - a := by
    simp only [pLin4]
    rw [max_eq_left (by linarith)]
    ring
  rw [this]
  nlinarith [sq_nonneg ((a : ℝ) - 1)]

/-- **Claim** (Tirole, §6.7.3.1, p. 269). Bertrand with identical marginal costs: the Nash
equilibrium of the constituent game (both at `c`) gives zero profits, which are the reservation
payoffs; hence every individually rational feasible pair (`Πⁱ > 0`, `Π¹ + Π² ≤ Πᵐ`) is an
equilibrium (average) payoff for `δ` close to `1` (`claim_6_3_e`). Cournot: the Nash payoffs
`(1, 1)` exceed the reservation values `0`. -/
theorem claim_6_7_q {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpbar : 0 ≤ pbar) (hpos : 0 < saIndustryProfit x c pm) :
    (IsStageNash (bertrandStage (ι := Fin 2) x c) (constPrice (Fin 2) c) ∧
      ∀ i, bertrandStage x c i (constPrice (Fin 2) c) = 0 ∧
        minimaxValue (bertrandStage (ι := Fin 2) x c) i = 0) ∧
    (∀ v : Fin 2 → ℝ, (∀ i, 0 < v i) → v 0 + v 1 ≤ saIndustryProfit x c pm →
      ∃ δ₀ < 1, ∀ δ, δ₀ < δ → δ < 1 → ∃ σ : SgProfile (Fin 2),
        IsSgPerfect x c δ σ ∧ ∀ i, (1 - δ) * sgValue x c δ σ [] i = v i) ∧
    (IsStageNash ftCournot ftCournotNash ∧
      ∀ i, minimaxValue ftCournot i < ftCournot i ftCournotNash) := by
  refine ⟨⟨bertrandStage_nash hx c (by simp), fun i => ⟨?_, sg_minimax hx c hpbar i⟩⟩,
    fun v hv hsum => claim_6_3_e hx c pm hpbar hpos hv hsum,
    ftCournotNash_nash, fun i => ?_⟩
  · rw [sg_stage_const, saIndustryProfit_self, zero_div]
  · rw [(claim_6_7_n hx c hpbar i).2, ftCournotNash_pay]
    norm_num

/-- The Cournot monopoly profit: industry profit `(p(Q) − 1)Q ≤ 9/4` for every pure profile. -/
theorem ftCournot_sum_le (q : Fin 2 → Set.Icc (0 : ℝ) 3) :
    ftCournot 0 q + ftCournot 1 q ≤ 9 / 4 := by
  unfold ftCournot cfG
  have h0 := (q 0).2
  have h1 := (q 1).2
  simp only [Set.mem_Icc] at h0 h1
  rw [← mul_add]
  set Q := (q 0 : ℝ) + q 1
  rcases le_total Q 4 with hQ | hQ
  · have : pLin4 Q = 4 - Q := max_eq_left (by linarith)
    rw [this]
    nlinarith [sq_nonneg (Q - 3 / 2)]
  · have : pLin4 Q = 0 := max_eq_right (by linarith)
    rw [this]
    nlinarith

/-- **Figure 6.5** (Tirole, p. 269), Nash threats. Bertrand: every pair with `Πⁱ > 0`
(the Nash and reservation payoffs) and `Π¹ + Π² ≤ Πᵐ`, the whole triangle, is an equilibrium
payoff for `δ` close to `1` (`claim_6_3_e`). Cournot (`ftCournot`, `Πᵐ = 9/4`): every pure
profile has `Π¹ + Π² ≤ 9/4`, and every pair with `Πⁱ > 1` (the Cournot payoffs) and
`Π¹ + Π² ≤ 9/4` is the average payoff of a perfect equilibrium for `δ` close to `1` in which
deviations are punished by reverting to the Cournot equilibrium (MWG's
`proposition_12_AA_5` with the Nash profile as punishment). -/
theorem figure_6_5 :
    (∀ q, ftCournot 0 q + ftCournot 1 q ≤ 9 / 4) ∧
    ∀ v : Fin 2 → ℝ, (∀ i, 1 < v i) → v 0 + v 1 ≤ 9 / 4 →
      ∃ δ₀ < 1, ∀ δ, δ₀ < δ → δ < 1 → ∃ σ : OSProfile fun _ : Fin 2 => Set.Icc (0 : ℝ) 3,
        IsRepeatedSPNE ftCournot δ σ ∧
          ∀ i, (1 - δ) * osValue (stageU ftCournot) δ σ [] i = v i := by
  refine ⟨ftCournot_sum_le, fun v hv hsum => ?_⟩
  set qm : Set.Icc (0 : ℝ) 3 := ⟨3 / 2, by norm_num⟩
  set q0 : Set.Icc (0 : ℝ) 3 := ⟨0, by norm_num⟩
  have hA0 : ftCournot 0 ![qm, q0] = 9 / 4 := by
    simp [ftCournot, cfG, pLin4, qm, q0]; norm_num
  have hA1 : ftCournot 1 ![qm, q0] = 0 := by simp [ftCournot, cfG, q0]
  have hB0 : ftCournot 0 ![q0, qm] = 0 := by simp [ftCournot, cfG, q0]
  have hB1 : ftCournot 1 ![q0, qm] = 9 / 4 := by
    simp [ftCournot, cfG, pLin4, qm, q0]; norm_num
  have hC : ∀ i, ftCournot i (fun _ => q0) = 0 := fun i => by simp [ftCournot, cfG, q0]
  have hmm : ∀ i (b : Set.Icc (0 : ℝ) 3), ftCournot i (update ftCournotNash i b) ≤ 1 :=
    fun i b => (ftCournotNash_nash i b).trans (ftCournotNash_pay i).le
  rcases lt_or_eq_of_le hsum with hlt | heq
  · obtain ⟨δ₀, hδ₀, H⟩ := proposition_12_AA_5 (n := 2) ftCournot_bound ftCournotNash
      (fun _ => 1) hmm ![![qm, q0], ![q0, qm], fun _ => q0]
      ![v 0 / (9 / 4), v 1 / (9 / 4), 1 - v 0 / (9 / 4) - v 1 / (9 / 4)]
      (fun l => by
        fin_cases l
        · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
          have := hv 0; positivity
        · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
          have := hv 1; positivity
        · simp only [Fin.reduceFinMk, Matrix.cons_val]
          linarith)
      (by simp [Fin.sum_univ_three]) v
      (fun i => by
        fin_cases i
        · simp [Fin.sum_univ_three, hA0, hB0, hC]
        · simp [Fin.sum_univ_three, hA1, hB1, hC])
      hv
    exact ⟨δ₀, hδ₀, H⟩
  · obtain ⟨δ₀, hδ₀, H⟩ := proposition_12_AA_5 (n := 1) ftCournot_bound ftCournotNash
      (fun _ => 1) hmm ![![qm, q0], ![q0, qm]] ![v 0 / (9 / 4), v 1 / (9 / 4)]
      (fun l => by
        fin_cases l
        · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
          have := hv 0; positivity
        · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          have := hv 1; positivity)
      (by simp [Fin.sum_univ_two]; linarith) v
      (fun i => by
        fin_cases i
        · simp [Fin.sum_univ_two, hA0, hB0]
        · simp [Fin.sum_univ_two, hA1, hB1])
      hv
    exact ⟨δ₀, hδ₀, H⟩

/-- The definitions on an instance: in `ftCournot`, the joint-monopoly payoff `(9/8, 9/8)`
(both firms produce `3/4`) is feasible and individually rational (it exceeds the reservation
values `0`), and it exceeds the Cournot payoffs `(1, 1)`, so Nash threats sustain it
(`claim_6_7_p`). -/
theorem ft_instance :
    IsFtFeasible ftCournot (fun _ => 9 / 8) ∧ IsFtIndivRational ftCournot (fun _ => 9 / 8) ∧
      ∀ i, ftCournot i ftCournotNash < 9 / 8 := by
  refine ⟨⟨fun _ => ⟨3 / 4, by norm_num⟩, fun i => ?_⟩, fun i => ?_, fun i => ?_⟩
  · simp [ftCournot, cfG, pLin4]; norm_num
  · rw [ftCournot_minimax i]; norm_num
  · rw [ftCournotNash_pay]; norm_num

/-! ### §6.7.3.2 Finitely repeated games with multiple stage equilibria (Figure 6.6) -/

/-- The coordination game of Figure 6.6 (p. 270): player 1 chooses `U` (`true`) or `D`,
player 2 `L` (`true`) or `R`; `(U,L) ↦ (5,5)`, `(D,R) ↦ (1,1)`, otherwise `(0,0)`. -/
def ftCoord (_ : Fin 2) (x : Fin 2 → Bool) : ℝ :=
  if x 0 = x 1 then (if x 0 then 5 else 1) else 0

/-- **Figure 6.6** (Tirole, p. 270): the payoff matrix. -/
theorem figure_6_6 :
    (ftCoord 0 ![true, true], ftCoord 1 ![true, true]) = (5, 5) ∧
    (ftCoord 0 ![true, false], ftCoord 1 ![true, false]) = (0, 0) ∧
    (ftCoord 0 ![false, true], ftCoord 1 ![false, true]) = (0, 0) ∧
    (ftCoord 0 ![false, false], ftCoord 1 ![false, false]) = (1, 1) := by
  simp [ftCoord]

theorem ftCoord_le (i : Fin 2) (x : Fin 2 → Bool) : ftCoord i x ≤ 5 := by
  unfold ftCoord; split_ifs <;> norm_num

/-- The first-period profile `(D, L)`. -/
def ftDL : Fin 2 → Bool := ![false, true]

/-- The strategies of p. 270: `(D, L)` in the first period; afterwards `(U, L)` if the first
period was `(D, L)` and `(D, R)` otherwise. (Histories list the most recent profile first.) -/
def ftSigma : OSProfile fun _ : Fin 2 => Bool := fun i h =>
  match h.getLast? with
  | none => decide (i = 1)
  | some y => decide (y = ftDL)

theorem ftCoord_nash_const (b : Bool) : IsStageNash ftCoord fun _ => b := by
  intro i a
  fin_cases i <;> cases a <;> cases b <;> simp [ftCoord, update]

theorem ftSigma_play {h : OSHist fun _ : Fin 2 => Bool} {y : Fin 2 → Bool}
    (hy : h.getLast? = some y) : osPlay ftSigma h = fun _ => decide (y = ftDL) := by
  funext i
  simp [osPlay, ftSigma, hy]

theorem ftSigma_cont (i : Fin 2) (τ : OSHist (fun _ : Fin 2 => Bool) → Bool) (y : Fin 2 → Bool) :
    ∀ k (h : OSHist fun _ : Fin 2 => Bool), h.getLast? = some y →
      fhValue ftCoord 1 (update ftSigma i τ) k h i ≤ k * ftCoord i (fun _ => decide (y = ftDL)) ∧
      fhValue ftCoord 1 ftSigma k h i = k * ftCoord i (fun _ => decide (y = ftDL)) := by
  intro k
  induction k with
  | zero => intro _ _; simp [fhValue]
  | succ k ih =>
    intro h hy
    have hcons : ∀ z, (z :: h).getLast? = some y := fun z => by
      rw [List.getLast?_cons, hy]; rfl
    have hnash := ftCoord_nash_const (decide (y = ftDL)) i (τ h)
    simp only [fhValue, osPlay_update, ftSigma_play hy]
    refine ⟨?_, ?_⟩
    · have := (ih _ (hcons (update (fun _ => decide (y = ftDL)) i (τ h)))).1
      push_cast
      linarith
    · rw [(ih _ (hcons _)).2]
      push_cast
      ring

/-- **Claim** (Tirole, §6.7.3.2, pp. 269-270). The coordination game has exactly the two pure
Nash equilibria `(U, L)` and `(D, R)`. Repeated three times without discounting, the strategies
`ftSigma` (`(D, L)` first; then `(U, L)` twice after compliance, `(D, R)` twice after a
deviation) are a subgame-perfect equilibrium in which `(D, L)`, which is not a stage
equilibrium and gives both players `0`, is played in the first period; the total payoff is
`0 + 5 + 5 = 10`, and a first-period deviation yields at most `5 + 1 + 1 < 10`. -/
theorem claim_6_7_s :
    (∀ q, IsStageNash ftCoord q ↔ q = (fun _ => true) ∨ q = fun _ => false) ∧
    IsFiniteRepeatedSPNE ftCoord 1 3 ftSigma ∧ osPlay ftSigma [] = ftDL ∧
    ¬ IsStageNash ftCoord ftDL ∧ (∀ i, ftCoord i ftDL = 0) ∧
    (∀ i, fhValue ftCoord 1 ftSigma 3 [] i = 10) ∧ (5 + 1 + 1 : ℝ) < 0 + 5 + 5 := by
  have hplay0 : osPlay ftSigma [] = ftDL := by
    funext i; fin_cases i <;> rfl
  have hDL : ∀ i, ftCoord i ftDL = 0 := fun i => by simp [ftCoord, ftDL]
  have hval : ∀ i, fhValue ftCoord 1 ftSigma 3 [] i = 10 := by
    intro i
    have e : fhValue ftCoord 1 ftSigma 3 [] i = ftCoord i (osPlay ftSigma []) +
        1 * fhValue ftCoord 1 ftSigma 2 [osPlay ftSigma []] i := rfl
    rw [e, hplay0, hDL, (ftSigma_cont i (ftSigma i) ftDL 2 [ftDL] rfl).2]
    simp [ftCoord]
    norm_num
  refine ⟨fun q => ⟨fun hq => ?_, fun hq => ?_⟩, ?_, hplay0, fun h => ?_, hDL, hval,
    by norm_num⟩
  · have h0 := hq 0 (q 1)
    have h1 := hq 1 (q 0)
    cases hq0 : q 0 <;> cases hq1 : q 1
    · right; funext j; fin_cases j <;> simp [hq0, hq1]
    · exfalso
      simp [ftCoord, update, hq0, hq1] at h0
      linarith
    · exfalso
      simp [ftCoord, update, hq0, hq1] at h0
      linarith
    · left; funext j; fin_cases j <;> simp [hq0, hq1]
  · rcases hq with rfl | rfl
    · exact ftCoord_nash_const true
    · exact ftCoord_nash_const false
  · intro h hh i τ
    rcases hlast : h.getLast? with _ | y
    · have hnil : h = [] := List.getLast?_eq_none_iff.1 hlast
      subst hnil
      simp only [List.length_nil, Nat.sub_zero]
      rw [hval]
      have e : fhValue ftCoord 1 (update ftSigma i τ) 3 [] i =
          ftCoord i (osPlay (update ftSigma i τ) []) +
            1 * fhValue ftCoord 1 (update ftSigma i τ) 2 [osPlay (update ftSigma i τ) []] i := rfl
      rw [e, osPlay_update, hplay0]
      set y := update ftDL i (τ []) with hy
      have hc := (ftSigma_cont i τ y 2 [y] rfl).1
      by_cases hyDL : y = ftDL
      · rw [hyDL] at hc ⊢
        rw [hDL]
        simp [ftCoord] at hc
        linarith
      · simp only [hyDL, decide_false] at hc
        have h5 := ftCoord_le i y
        simp [ftCoord] at hc
        linarith
    · exact (ftSigma_cont i τ y _ h hlast).1.trans (ftSigma_cont i τ y _ h hlast).2.symm.le
  · have := h 0 true
    simp [ftCoord, ftDL, update] at this
    linarith

/-! ### §6.7.3.3 Finitely repeated games of incomplete information -/

/-- **Claim** (Tirole, §6.7.3.3, p. 270), the arithmetic of the sketch. With `n` players, a
deviation gain bounded by `G`, and `vⁱ > Πⁱᴺ`, the expected loss of cooperation with crazy
rivals (all `n − 1` crazy with probability `αⁿ⁻¹`) over the `R` remaining periods,
`αⁿ⁻¹(vⁱ − Πⁱᴺ)R`, exceeds `G` as soon as `R ≥ T₀` (with `δ = 1`). (The book writes the loss
with the horizon `T`; it is the remaining horizon that matters.) The two-player game of §6.5.1
is `claim_6_5_e`. -/
theorem claim_6_7_v {α v vN G : ℝ} (hα : 0 < α) (hv : vN < v) (n : ℕ) :
    ∃ T₀ : ℕ, ∀ R : ℕ, T₀ ≤ R → G < α ^ (n - 1) * (v - vN) * R := by
  have hk : 0 < α ^ (n - 1) * (v - vN) := mul_pos (pow_pos hα _) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (G / (α ^ (n - 1) * (v - vN)))
  refine ⟨N, fun R hR => ?_⟩
  have hR' : (N : ℝ) ≤ R := by exact_mod_cast hR
  rw [div_lt_iff₀ hk] at hN
  nlinarith

/-- The crazy profile of §6.7.3.3 (Tirole, p. 270): play `a` as long as everybody has played
`a`, and the stage Nash equilibrium `aᴺ` after any deviation (MWG's Nash reversion with the
constant path `a`). -/
noncomputable def ftCrazy {I : Type*} [DecidableEq I] {A : I → Type*}
    (a aN : (i : I) → A i) : OSProfile A :=
  nashReversion (fun _ => a) aN

/-- Against crazy rivals, complying for `R` periods from a history of full compliance earns
`R·vⁱ` (`δ = 1`). -/
theorem ftCrazy_comply {I : Type*} [DecidableEq I] {A : I → Type*}
    (g : I → ((i : I) → A i) → ℝ) (a aN : (i : I) → A i) (i : I) (R : ℕ) :
    ∀ t, fhValue g 1 (ftCrazy a aN) R (pathHist (fun _ => a) t) i = R * g i a := by
  induction R with
  | zero => intro t; simp [fhValue]
  | succ R ih =>
    intro t
    have hp : osPlay (ftCrazy a aN) (pathHist (fun _ => a) t) = a :=
      osPlay_nashReversion_on (Q := fun _ => a) t
    rw [fhValue, hp, pathHist_succ_eq (fun _ => a) t, ih (t + 1)]
    push_cast; ring

/-- After a deviation, crazy rivals play `aᴺ` forever, so player `i` earns at most `Πⁱᴺ` per
period (`aᴺ` is a stage Nash equilibrium), whatever he does. -/
theorem ftCrazy_off {I : Type*} [DecidableEq I] {A : I → Type*}
    {g : I → ((i : I) → A i) → ℝ} {a aN : (i : I) → A i} (hN : IsStageNash g aN) (i : I)
    (τ : OSHist A → A i) (R : ℕ) :
    ∀ h : OSHist A, h ≠ pathHist (fun _ => a) h.length →
      fhValue g 1 (update (ftCrazy a aN) i τ) R h i ≤ R * g i aN := by
  induction R with
  | zero => intro h _; simp [fhValue]
  | succ R ih =>
    intro h hh
    have hp : osPlay (update (ftCrazy a aN) i τ) h = update aN i (τ h) := by
      rw [osPlay_update, ftCrazy, osPlay_nashReversion_off hh]
    rw [fhValue, hp]
    have h1 := hN i (τ h)
    have h2 := ih _ (not_pathHist_cons hh (update aN i (τ h)))
    push_cast; linarith

/-- **Claim** (Tirole, §6.7.3.3, p. 270), the sketch for `n` players, made precise. Each of the
`n − 1` rivals of player `i` is crazy (plays `ftCrazy a aᴺ`) with probability `α`, independently,
so all are crazy with probability `αⁿ⁻¹`; `aᴺ` is a stage Nash equilibrium with `Πⁱᴺ < vⁱ`,
and a one-period deviation from `a` gains at most `G`. At a history of full compliance with
`R + 1` periods left, against all-crazy rivals a strategy that deviates now earns at most
`vⁱ + G + RΠⁱᴺ`, against `(R + 1)vⁱ` from complying: a loss of at least `(vⁱ − Πⁱᴺ)R − G`
(the book's `(vⁱ − Πⁱᴺ)T` with `T` read as the remaining periods after the deviation). Hence,
if in the complementary event (some rival sane, probability `1 − αⁿ⁻¹`) the deviation gains at
most a bounded `B` (the book's "bounded gain"), there is `T₀` such that deviating is strictly
worse whenever `R ≥ T₀`. -/
theorem claim_6_7_v_game {I : Type*} [DecidableEq I] [Fintype I] {A : I → Type*}
    {g : I → ((i : I) → A i) → ℝ} {a aN : (i : I) → A i} (hN : IsStageNash g aN) {i : I}
    (hv : g i aN < g i a) {G : ℝ} (hG : ∀ b, g i (update a i b) ≤ g i a + G) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (B : ℝ) :
    ∃ T₀ : ℕ, ∀ R t : ℕ, T₀ ≤ R → ∀ τ : OSHist A → A i, τ (pathHist (fun _ => a) t) ≠ a i →
      fhValue g 1 (update (ftCrazy a aN) i τ) (R + 1) (pathHist (fun _ => a) t) i ≤
        g i a + G + R * g i aN ∧
      fhValue g 1 (ftCrazy a aN) (R + 1) (pathHist (fun _ => a) t) i = (R + 1) * g i a ∧
      ∀ Ydev Ycomp : ℝ, Ydev ≤ Ycomp + B →
        α ^ (Fintype.card I - 1) *
            fhValue g 1 (update (ftCrazy a aN) i τ) (R + 1) (pathHist (fun _ => a) t) i +
          (1 - α ^ (Fintype.card I - 1)) * Ydev <
        α ^ (Fintype.card I - 1) * fhValue g 1 (ftCrazy a aN) (R + 1) (pathHist (fun _ => a) t) i +
          (1 - α ^ (Fintype.card I - 1)) * Ycomp := by
  set p := α ^ (Fintype.card I - 1) with hpdef
  have hp0 : 0 < p := pow_pos hα0 _
  have hp1 : p ≤ 1 := pow_le_one₀ hα0.le hα1
  obtain ⟨T₀, hT₀⟩ := claim_6_7_v (G := p * G + |B|) hα0 hv (Fintype.card I)
  refine ⟨T₀, fun R t hR τ hdev => ?_⟩
  have hdevb : fhValue g 1 (update (ftCrazy a aN) i τ) (R + 1) (pathHist (fun _ => a) t) i ≤
      g i a + G + R * g i aN := by
    have hp : osPlay (update (ftCrazy a aN) i τ) (pathHist (fun _ => a) t) =
        update a i (τ (pathHist (fun _ => a) t)) := by
      rw [osPlay_update, ftCrazy, osPlay_nashReversion_on (Q := fun _ => a) t]
    rw [fhValue, hp]
    have h1 := hG (τ (pathHist (fun _ => a) t))
    have h2 := ftCrazy_off hN i τ R _ (update_cons_off (Q := fun _ => a) (t := t) hdev)
    linarith
  have hcomp := ftCrazy_comply g a aN i (R + 1) t
  push_cast at hcomp
  refine ⟨hdevb, hcomp, fun Ydev Ycomp hY => ?_⟩
  have hk := hT₀ R hR
  rw [← hpdef] at hk
  have hk' : p * G + |B| < p * ((g i a - g i aN) * R) := by linarith
  have h1 : p * (fhValue g 1 (update (ftCrazy a aN) i τ) (R + 1) (pathHist (fun _ => a) t) i -
      fhValue g 1 (ftCrazy a aN) (R + 1) (pathHist (fun _ => a) t) i) ≤
      p * (G - (g i a - g i aN) * R) := by
    apply mul_le_mul_of_nonneg_left _ hp0.le
    rw [hcomp]; linarith
  have h2 : (1 - p) * (Ydev - Ycomp) ≤ (1 - p) * B :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h3 : (1 - p) * B ≤ |B| := by
    have := le_abs_self B
    have := abs_nonneg B
    nlinarith
  nlinarith

/-- **Claim** (Tirole, §6.7.3.3, p. 270), the hypotheses of `claim_6_7_v_game` have an instance:
in the coordination game of Figure 6.6, `aᴺ = (D, R)` is a stage Nash equilibrium with
`Πⁱᴺ = 1 < 5 = vⁱ` for `a = (U, L)`, and deviating from `(U, L)` gains at most `G = 0`. -/
theorem claim_6_7_v_game_instance (i : Fin 2) :
    IsStageNash ftCoord (fun _ => false) ∧ ftCoord i (fun _ => false) < ftCoord i (fun _ => true) ∧
    ∀ b, ftCoord i (update (fun _ => true) i b) ≤ ftCoord i (fun _ => true) + 0 :=
  ⟨ftCoord_nash_const false, by simp [ftCoord], fun b => by
    rw [add_zero]; exact ftCoord_nash_const true i b⟩

/-- **Claim** (Tirole, §6.7.3.3, p. 270). If collusion on `a` (payoff `vⁱ`) lasts for all but
`T₀` of the `T + 1` periods and payoffs in the other periods are at least `w`, the average
payoff `((T + 1 − T₀)vⁱ + T₀w)/(T + 1)` tends to `vⁱ` as `T → ∞`. -/
theorem claim_6_7_v_average (v w : ℝ) (T₀ : ℕ) :
    Tendsto (fun T : ℕ => (((T + 1 : ℝ) - T₀) * v + T₀ * w) / (T + 1)) atTop (𝓝 v) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat ((T₀ : ℝ) * (w - v))).comp
    (tendsto_add_atTop_nat 1)
  have h2 := (tendsto_const_nhds (x := v)).add h
  rw [add_zero] at h2
  refine h2.congr fun T => ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  have : (T : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

end TIO.DynamicPriceCompetition

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Green-Porter quantity collusion: `q⁺` versus `q^m` and the vanishing-noise limit
(Tirole, Exercise 6.9 (iii), p. 264)

Exercise 6.9 (iii) says that "intuitively `q⁺ > q^m`" (at `q⁺ = q^m` the temptation
`∂Πⁱ/∂qᵢ > 0` is of first order while the cost of raising `q⁺` in `V⁺` is of second order) and
that `q⁺ → q^m` as the noise vanishes. Here `q⁺` is an optimum of the program of (ii):
maximise `V⁺` over `(q⁺, p⁺, T)` subject to the first-order incentive constraint
(`GpFeasible`, `IsGpOptimal`, `gpV`; `gpV_eq` writes `V⁺ = gpValue` with `s = δ(1 − δ^T)`).

**The intuition, made precise.** `gp_value_hasDerivAt`: along a feasible locus
`q ↦ (q, A(q))` the derivative of `V⁺` at `q^m` is `−(Π(q^m) − Π(q^c))A'(q^m)s/D²`, so outputs
just above `q^m` are better iff the war probability falls along the locus
(`exercise_6_9_iii_local_right`; mirror `exercise_6_9_iii_local_left`). With the two
properties the book's intuition uses, (H1) below `q^m` the required war probability is no
lower and (H2) at `q^m` a feasible locus with `A'(q^m) < 0` exists, every optimum has
`q⁺ > q^m` (`exercise_6_9_iii_gt`).

**Counterexample.** `θ = 1 + εη`, `η` uniform on `[−1, 1]` (`gpUnif`, c.d.f. `gpCdf`), with
`P(Q) = 1 − Q`, `c = 0` (`q^m = 1/4`, `q^c = 1/3`). Wherever the trigger is in the support the
marginal war probability is of order `1/ε` (`gp_unif_dwar`), so the incentive constraint
forces a stake `Π(q⁺) − Π(q^c)` of order `ε`: every feasible point beating Cournot has
`1/6 < q⁺ ≤ 1/6 + 2ε/(δ(1 − δ)(1 − ε))` and `V⁺ ≤ Π(q^c)/(1 − δ) + O(ε)` (`gp_unif_bound`);
such points exist (`gp_unif_witness`). Hence for small `ε` every optimum has `q⁺ < q^m`
(`exercise_6_9_iii_counterexample`, `_optimal`, `_instance` with `δ = 1/2`, `ε = 1/100`), and as
`ε → 0` optimal outputs converge to `1/6`, not to `q^m`, with `V⁺ → Π(q^c)/(1 − δ)`
(`exercise_6_9_iii_limit`, `exercise_6_9_iii_limit_optimal`).

**What is true.** The first-order program misses the best equilibrium: with the trigger at the
lower edge of the support of the price at `q^m`, `p⁺ = (1 − ε)/2`, and `T = ∞`, there are no
wars on path, `V⁺ = Π(q^m)/(1 − δ)` (the largest value of any trigger profile,
`gp_unif_vplus_le`), and no one-shot deviation is profitable for `0 < ε ≤ 1/20`,
`3/5 ≤ δ < 1` (`exercise_6_9_iii_kink`): `q⁺ = q^m` exactly for all small `ε`, at a point
where `α(·, q^m)` has a kink and the program's differentiability fails.
-/

namespace TIO.DynamicPriceCompetition

open MeasureTheory Set Filter Topology

/-- The uniform law of `θ = 1 + εη`, `η` uniform on `[−1, 1]`: density `1/(2ε)` on
`[1 − ε, 1 + ε]`. -/
noncomputable def gpUnif (ε : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / (2 * ε)) • volume.restrict (Icc (1 - ε) (1 + ε))

/-- `μ_ε(−∞, y] = (1/(2ε)) · λ([1 − ε, min y (1 + ε)])`. -/
theorem gpUnif_Iic (ε y : ℝ) : gpUnif ε (Iic y) =
    ENNReal.ofReal (1 / (2 * ε)) * ENNReal.ofReal (min y (1 + ε) - (1 - ε)) := by
  have hs : Iic y ∩ Icc (1 - ε) (1 + ε) = Icc (1 - ε) (min y (1 + ε)) := by
    ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]; tauto
  simp [gpUnif, Measure.restrict_apply measurableSet_Iic, hs, Real.volume_Icc]

/-- `μ_ε` is a probability measure for `ε > 0`. -/
theorem gpUnif_isProb {ε : ℝ} (hε : 0 < ε) : IsProbabilityMeasure (gpUnif ε) := by
  constructor
  simp only [gpUnif, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Icc, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (by positivity)]
  have : 1 / (2 * ε) * (1 + ε - (1 - ε)) = 1 := by field_simp; ring
  rw [this, ENNReal.ofReal_one]

/-- The c.d.f. of `μ_ε`: `F_ε(y) = max 0 (min y (1 + ε) − (1 − ε))/(2ε)`. -/
theorem gpUnif_cdf {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    ProbabilityTheory.cdf (gpUnif ε) y = max 0 (min y (1 + ε) - (1 - ε)) / (2 * ε) := by
  have := gpUnif_isProb hε
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def, gpUnif_Iic,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal']
  rw [max_comm]; ring

/-- `θ` is integrable under `μ_ε`. -/
theorem gpUnif_integrable (ε : ℝ) : Integrable (fun θ : ℝ => θ) (gpUnif ε) := by
  unfold gpUnif
  have h : Integrable (fun θ : ℝ => θ) (volume.restrict (Icc (1 - ε) (1 + ε))) :=
    continuous_id.integrableOn_Icc
  exact h.smul_measure ENNReal.ofReal_ne_top

/-- `E_ε[θ] = 1`. -/
theorem gpUnif_mean {ε : ℝ} (hε : 0 < ε) : ∫ θ, θ ∂(gpUnif ε) = 1 := by
  unfold gpUnif
  rw [integral_smul_measure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), integral_id,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul]
  field_simp
  ring

/-- The c.d.f. of `μ_ε` as an explicit function: `F_ε(y) = max 0 (min y (1 + ε) − (1 − ε))/(2ε)`
(`gpUnif_cdf`). -/
noncomputable def gpCdf (ε y : ℝ) : ℝ := max 0 (min y (1 + ε) - (1 - ε)) / (2 * ε)

/-- `F_ε = 0` below the support. -/
theorem gpCdf_zero {ε y : ℝ} (hy : y ≤ 1 - ε) : gpCdf ε y = 0 := by
  unfold gpCdf
  rw [max_eq_left (by have := min_le_left y (1 + ε); linarith), zero_div]

/-- `F_ε = 1` above the support. -/
theorem gpCdf_one {ε y : ℝ} (hε : 0 < ε) (hy : 1 + ε ≤ y) : gpCdf ε y = 1 := by
  unfold gpCdf
  rw [min_eq_right hy, max_eq_right (by linarith)]
  field_simp; ring

/-- `F_ε(y) = (y − (1 − ε))/(2ε)` on the support. -/
theorem gpCdf_lin {ε y : ℝ} (hy0 : 1 - ε ≤ y) (hy1 : y ≤ 1 + ε) :
    gpCdf ε y = (y - (1 - ε)) / (2 * ε) := by
  unfold gpCdf
  rw [min_eq_left hy1, max_eq_right (by linarith)]

/-- Profits in the uniform family with `P(Q) = 1 − Q`, `c = 0`: `Πⁱ(qᵢ, qⱼ) = (1 − qᵢ − qⱼ)qᵢ`
(`E_ε[θ] = 1`). -/
theorem gpUnif_profit {ε : ℝ} (hε : 0 < ε) (qi qj : ℝ) :
    spQProfit (gpUnif ε) (fun Q => 1 - Q) 0 qi qj = (1 - (qi + qj)) * qi := by
  have := gpUnif_isProb hε
  rw [spQProfit_eq _ (gpUnif_integrable ε), gpUnif_mean hε]
  ring

/-- The war probability in the uniform family: `α(qᵢ, qⱼ) = F_ε(p⁺/(1 − qᵢ − qⱼ))`. -/
theorem gpUnif_war {ε : ℝ} (hε : 0 < ε) (pplus qi qj : ℝ) :
    spQWar (gpUnif ε) (fun Q => 1 - Q) pplus qi qj = gpCdf ε (pplus / (1 - (qi + qj))) := by
  unfold spQWar
  rw [gpUnif_cdf hε]
  rfl

/-- The derivative of `qᵢ ↦ p/(1 − qᵢ − q)` at `q` (`2q < 1`). -/
theorem gp_ratio_deriv (pplus q : ℝ) (hq : q + q < 1) :
    HasDerivAt (fun x => pplus / (1 - (x + q))) (pplus / (1 - (q + q)) ^ 2) q := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - (x + q)) (-1) q := by
    simpa using ((hasDerivAt_id q).add_const q).const_sub 1
  have h2 := (hasDerivAt_const q pplus).div h1 (by linarith)
  convert h2 using 1
  ring

/-- **The marginal war probability in the uniform family.** If `qᵢ ↦ α(qᵢ, q)` is
differentiable at `q` (`2q < 1`, `0 < ε < 1`) with a nonzero derivative `α'`, then the trigger
`y = p⁺/(1 − 2q)` lies in the support, `1 − ε ≤ y ≤ 1 + ε`, and `α' = y/(2ε(1 − 2q))`
(the density `1/(2ε)` times `∂y/∂qᵢ`). At the edges of the support the two-sided derivative
forces the one-sided slope from inside. -/
theorem gp_unif_dwar {ε pplus q dWar : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hq : q + q < 1)
    (hd : HasDerivAt (fun x => spQWar (gpUnif ε) (fun Q => 1 - Q) pplus x q) dWar q)
    (hne : dWar ≠ 0) :
    1 - ε ≤ pplus / (1 - (q + q)) ∧ pplus / (1 - (q + q)) ≤ 1 + ε ∧
      dWar = pplus / (1 - (q + q)) / (2 * ε * (1 - (q + q))) := by
  simp only [gpUnif_war hε] at hd
  set r : ℝ → ℝ := fun x => pplus / (1 - (x + q)) with hr
  have hden : 0 < 1 - (q + q) := by linarith
  have hrd := gp_ratio_deriv pplus q hq
  have hrc : ContinuousAt r q := hrd.continuousAt
  set y0 := r q with hy0
  have hy0' : y0 = pplus / (1 - (q + q)) := rfl
  -- outside the support the war probability is locally constant
  have hconst : ∀ k : ℝ, (∀ᶠ x in 𝓝 q, gpCdf ε (r x) = k) → False := by
    intro k hk
    have h0 : HasDerivAt (fun x => gpCdf ε (r x)) 0 q :=
      (hasDerivAt_const q k).congr_of_eventuallyEq hk
    exact hne (hd.unique h0)
  have hlo : 1 - ε ≤ y0 := by
    by_contra h
    replace h := lt_of_not_ge h
    refine hconst 0 ?_
    filter_upwards [hrc.eventually (gt_mem_nhds h)] with x hx
    exact gpCdf_zero hx.le
  have hhi : y0 ≤ 1 + ε := by
    by_contra h
    replace h := lt_of_not_ge h
    refine hconst 1 ?_
    filter_upwards [hrc.eventually (lt_mem_nhds h)] with x hx
    exact gpCdf_one hε hx.le
  have hp : 0 < pplus := by
    have : 0 < y0 := by linarith
    rw [hy0'] at this
    exact (div_pos_iff_of_pos_right hden).1 this
  -- inside: the slope from the appropriate side
  set L : ℝ → ℝ := fun x => (r x - (1 - ε)) / (2 * ε) with hL
  have hLd : HasDerivAt L (pplus / (1 - (q + q)) ^ 2 / (2 * ε)) q :=
    (hrd.sub_const (1 - ε)).div_const (2 * ε)
  have hval : pplus / (1 - (q + q)) ^ 2 / (2 * ε) =
      pplus / (1 - (q + q)) / (2 * ε * (1 - (q + q))) := by
    field_simp
  have hden_ev : ∀ᶠ x in 𝓝 q, 0 < 1 - (x + q) := by
    have hc : ContinuousAt (fun x : ℝ => 1 - (x + q)) q := by fun_prop
    exact hc.eventually (lt_mem_nhds hden)
  refine ⟨hlo, hhi, ?_⟩
  rw [← hval]
  rcases lt_or_eq_of_le hhi with hlt | heq
  · -- right side: `r` increases from `y0 ∈ [1 − ε, 1 + ε)`
    have hev : (fun x => gpCdf ε (r x)) =ᶠ[𝓝[Ici q] q] L := by
      have h1 : ∀ᶠ x in 𝓝[Ici q] q, x ∈ Ici q := self_mem_nhdsWithin
      have h2 : ∀ᶠ x in 𝓝[Ici q] q, r x < 1 + ε :=
        nhdsWithin_le_nhds (hrc.eventually (gt_mem_nhds hlt))
      have h3 : ∀ᶠ x in 𝓝[Ici q] q, 0 < 1 - (x + q) := nhdsWithin_le_nhds hden_ev
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      have hmono : y0 ≤ r x := by
        simp only [hy0', hr]
        exact div_le_div_of_nonneg_left hp.le hx3 (by simp only [mem_Ici] at hx1; linarith)
      exact gpCdf_lin (by linarith) hx2.le
    have h1 : HasDerivWithinAt (fun x => gpCdf ε (r x))
        (pplus / (1 - (q + q)) ^ 2 / (2 * ε)) (Ici q) q :=
      hLd.hasDerivWithinAt.congr_of_eventuallyEq hev (gpCdf_lin hlo hhi)
    exact (uniqueDiffWithinAt_Ici q).eq_deriv _ hd.hasDerivWithinAt h1
  · -- left side: `r` decreases to `y0 = 1 + ε` from the left
    have hgt : 1 - ε < y0 := by linarith
    have hev : (fun x => gpCdf ε (r x)) =ᶠ[𝓝[Iic q] q] L := by
      have h1 : ∀ᶠ x in 𝓝[Iic q] q, x ∈ Iic q := self_mem_nhdsWithin
      have h2 : ∀ᶠ x in 𝓝[Iic q] q, 1 - ε < r x :=
        nhdsWithin_le_nhds (hrc.eventually (lt_mem_nhds hgt))
      have h3 : ∀ᶠ x in 𝓝[Iic q] q, 0 < 1 - (x + q) := nhdsWithin_le_nhds hden_ev
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      have hmono : r x ≤ y0 := by
        simp only [hy0', hr]
        exact div_le_div_of_nonneg_left hp.le hden (by simp only [mem_Iic] at hx1; linarith)
      exact gpCdf_lin hx2.le (by linarith)
    have h1 : HasDerivWithinAt (fun x => gpCdf ε (r x))
        (pplus / (1 - (q + q)) ^ 2 / (2 * ε)) (Iic q) q :=
      hLd.hasDerivWithinAt.congr_of_eventuallyEq hev (gpCdf_lin hlo hhi)
    exact (uniqueDiffWithinAt_Iic q).eq_deriv _ hd.hasDerivWithinAt h1

/-! ### The program of Exercise 6.9 (ii) -/

/-- `V⁺` in closed form as a function of the war probability `α` and of `s = δ(1 − δ^T)`:
`b/(1 − δ) + (a − b)/(1 − δ + αs)` (collusive reward `a`, punishment reward `b`). -/
noncomputable def gpValue (δ b a α s : ℝ) : ℝ := b / (1 - δ) + (a - b) / (1 - δ + α * s)

/-- `V⁺(q⁺, p⁺, T)`: the collusive value of Exercise 6.9 with collusive output `q⁺`, trigger
price `p⁺`, `T` periods of Cournot punishment at `q^c`. -/
noncomputable def gpV (μ : Measure ℝ) (P : ℝ → ℝ) (c qc δ q pplus : ℝ) (T : ℕ∞) : ℝ :=
  spVplus (spQWar μ P pplus q q) δ (spQSym μ P c q) (spQSym μ P c qc) T

/-- The feasible set of the program in Exercise 6.9 (ii): `qᵢ ↦ Πⁱ(qᵢ, q⁺)` and
`qᵢ ↦ α(qᵢ, q⁺)` are differentiable at `q⁺` and the printed incentive constraint (the
first-order condition of the deviation problem, `exercise_6_9_ii`) holds. -/
def GpFeasible (μ : Measure ℝ) (P : ℝ → ℝ) (c qc δ q pplus : ℝ) (T : ℕ∞) : Prop :=
  ∃ dProf dWar, HasDerivAt (fun x => spQProfit μ P c x q) dProf q ∧
    HasDerivAt (fun x => spQWar μ P pplus x q) dWar q ∧
    dProf = δ * dWar * ((spQSym μ P c q - spQSym μ P c qc) /
      (1 - spQWar μ P pplus q q * (δ * spPow δ T) - (1 - spQWar μ P pplus q q) * δ)) *
        (1 - spPow δ T)

/-- `(q⁺, p⁺, T)` solves the program of Exercise 6.9 (ii): it is feasible and no feasible
`(q', p', T')` gives a higher `V⁺`. -/
def IsGpOptimal (μ : Measure ℝ) (P : ℝ → ℝ) (c qc δ q pplus : ℝ) (T : ℕ∞) : Prop :=
  GpFeasible μ P c qc δ q pplus T ∧
    ∀ q' p' T', GpFeasible μ P c qc δ q' p' T' → gpV μ P c qc δ q' p' T' ≤ gpV μ P c qc δ q pplus T

/-- `V⁺ = gpValue` with `α = α(q⁺, q⁺)` and `s = δ(1 − δ^T)` (`exercise_6_9_i`). -/
theorem gpV_eq (μ : Measure ℝ) (P : ℝ → ℝ) (c qc q pplus : ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (T : ℕ∞) :
    gpV μ P c qc δ q pplus T = gpValue δ (spQSym μ P c qc) (spQSym μ P c q)
      (spQWar μ P pplus q q) (δ * (1 - spPow δ T)) := by
  rw [gpV, exercise_6_9_i μ P c pplus q qc hδ0 hδ1 T, gpValue]
  congr 2
  ring

/-- The denominator `1 − δ + αs` lies in `[1 − δ, 1]` for `α ∈ [0, 1]`, `s = δ(1 − δ^T)`. -/
theorem gp_den_bounds {δ α : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (T : ℕ∞) : 1 - δ ≤ 1 - δ + α * (δ * (1 - spPow δ T)) ∧
      1 - δ + α * (δ * (1 - spPow δ T)) ≤ 1 := by
  have h0 := spPow_nonneg hδ0 T
  have h1 := spPow_le_one hδ0 hδ1.le T
  have hs0 : 0 ≤ δ * (1 - spPow δ T) := mul_nonneg hδ0 (by linarith)
  have hs1 : δ * (1 - spPow δ T) ≤ δ := by nlinarith
  constructor <;> nlinarith [mul_nonneg hα0 hs0, mul_le_mul_of_nonneg_right hα1 hs0]

/-- The first-order effect of `q⁺` on `V⁺` along a feasible locus `q ↦ (q, α = A(q))`: at a
maximiser `q^m` of `Π` (`Π'(q^m) = 0`), only the change in the war probability counts,
`dV⁺/dq = −(Π(q^m) − Π(q^c)) A'(q^m) s/(1 − δ + A(q^m)s)²`. -/
theorem gp_value_hasDerivAt {Pi A : ℝ → ℝ} {qm b δ s dA : ℝ} (hPi : HasDerivAt Pi 0 qm)
    (hA : HasDerivAt A dA qm) (hD : 1 - δ + A qm * s ≠ 0) :
    HasDerivAt (fun q => gpValue δ b (Pi q) (A q) s)
      (-((Pi qm - b) * (dA * s)) / (1 - δ + A qm * s) ^ 2) qm := by
  have h := ((hPi.sub_const b).div ((hA.mul_const s).const_add (1 - δ)) hD).const_add
    (b / (1 - δ))
  unfold gpValue
  convert h using 1
  field_simp
  ring

/-- **Exercise 6.9 (iii), the book's first- vs second-order argument, made precise.** Along a
feasible locus `q ↦ (q, A(q))` through `q^m` on which the war probability falls to first order
(`A'(q^m) < 0`), with `Π(q^m) > Π(q^c)` and `s = δ(1 − δ^T) > 0`, outputs slightly ABOVE
`q^m` give a strictly higher `V⁺`: the loss in `Π` is of second order, the gain from fewer
wars of first order. -/
theorem exercise_6_9_iii_local_right {Pi A : ℝ → ℝ} {qm b δ s dA : ℝ}
    (hPi : HasDerivAt Pi 0 qm) (hA : HasDerivAt A dA qm) (hdA : dA < 0) (hs : 0 < s)
    (hgain : b < Pi qm) (hD : 0 < 1 - δ + A qm * s) :
    ∀ᶠ q in 𝓝[>] qm, gpValue δ b (Pi qm) (A qm) s < gpValue δ b (Pi q) (A q) s := by
  have hd := gp_value_hasDerivAt (b := b) hPi hA hD.ne'
  have hpos : 0 < -((Pi qm - b) * (dA * s)) / (1 - δ + A qm * s) ^ 2 := by
    apply div_pos _ (by positivity)
    have : dA * s < 0 := mul_neg_of_neg_of_pos hdA hs
    nlinarith
  have ht := (hasDerivAt_iff_tendsto_slope.1 hd).eventually (lt_mem_nhds hpos)
  have ht' := nhdsWithin_mono qm (fun x (hx : x ∈ Ioi qm) => ne_of_gt hx) ht
  filter_upwards [ht', self_mem_nhdsWithin] with q hq hq'
  rw [slope_def_field] at hq
  have hq'' : 0 < q - qm := sub_pos.2 hq'
  have := (div_pos_iff_of_pos_right hq'').1 hq
  linarith

/-- The mirror image of `exercise_6_9_iii_local_right`: if the war probability RISES along the
feasible locus (`A'(q^m) > 0`), outputs slightly BELOW `q^m` give a strictly higher `V⁺`. So
`q^m` is never optimal when the locus is transversal, and the side of `q^m` on which the
optimum lies is the side on which the required war probability falls. -/
theorem exercise_6_9_iii_local_left {Pi A : ℝ → ℝ} {qm b δ s dA : ℝ}
    (hPi : HasDerivAt Pi 0 qm) (hA : HasDerivAt A dA qm) (hdA : 0 < dA) (hs : 0 < s)
    (hgain : b < Pi qm) (hD : 0 < 1 - δ + A qm * s) :
    ∀ᶠ q in 𝓝[<] qm, gpValue δ b (Pi qm) (A qm) s < gpValue δ b (Pi q) (A q) s := by
  have hd := gp_value_hasDerivAt (b := b) hPi hA hD.ne'
  have hneg : -((Pi qm - b) * (dA * s)) / (1 - δ + A qm * s) ^ 2 < 0 := by
    apply div_neg_of_neg_of_pos _ (by positivity)
    have : 0 < dA * s := mul_pos hdA hs
    nlinarith
  have ht := (hasDerivAt_iff_tendsto_slope.1 hd).eventually (gt_mem_nhds hneg)
  have ht' := nhdsWithin_mono qm (fun x (hx : x ∈ Iio qm) => ne_of_lt hx) ht
  filter_upwards [ht', self_mem_nhdsWithin] with q hq hq'
  rw [slope_def_field] at hq
  have hq'' : q - qm < 0 := sub_neg.2 hq'
  have := (div_neg_iff.1 hq)
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · linarith
  · linarith

/-- **Exercise 6.9 (iii), "`q⁺ > q^m`" (Tirole, p. 264), correct version.** Let `q^m` be the
unique maximiser of `Π`, differentiable there, with `Π(q^m) > Π(q^c)` and a positive
temptation `∂Πⁱ/∂qᵢ(q^m, q^m) > 0` (`exercise_6_9_iii_temptation`). Assume the two properties
the book's intuition uses:
(H1) below `q^m` the required punishment is larger: every feasible `(q, p, T)` with `q < q^m`
can be matched by a feasible `(q^m, p', T)` with no higher war probability;
(H2) at `q^m` the required punishment falls with output: through every feasible `(q^m, p, T)`
runs a feasible locus `q ↦ (q, p'(q), T)`, `q > q^m`, whose war probability `A(q)` has
`A'(q^m) < 0`.
Then every solution `(q⁺, p⁺, T)` of the program of Exercise 6.9 (ii) has `q⁺ > q^m`. Neither
(H1) nor (H2) holds in general: see `exercise_6_9_iii_counterexample`. -/
theorem exercise_6_9_iii_gt {μ : Measure ℝ} {P : ℝ → ℝ} {c qc qm δ dm : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hm : ∀ q, q ≠ qm → spQSym μ P c q < spQSym μ P c qm)
    (hPi : HasDerivAt (fun q => spQSym μ P c q) 0 qm)
    (hcm : spQSym μ P c qc < spQSym μ P c qm)
    (hdm : HasDerivAt (fun x => spQProfit μ P c x qm) dm qm) (hdm0 : 0 < dm)
    (H1 : ∀ q p T, q < qm → GpFeasible μ P c qc δ q p T →
      ∃ p', GpFeasible μ P c qc δ qm p' T ∧ spQWar μ P p' qm qm ≤ spQWar μ P p q q)
    (H2 : ∀ p T, GpFeasible μ P c qc δ qm p T → ∃ A : ℝ → ℝ, ∃ dA, HasDerivAt A dA qm ∧
      dA < 0 ∧ A qm = spQWar μ P p qm qm ∧
      ∀ᶠ q in 𝓝[>] qm, ∃ p', GpFeasible μ P c qc δ q p' T ∧ spQWar μ P p' q q = A q)
    {q pplus : ℝ} {T : ℕ∞} (hopt : IsGpOptimal μ P c qc δ q pplus T) : qm < q := by
  obtain ⟨hfeas, hbest⟩ := hopt
  rcases lt_trichotomy q qm with hlt | heq | hgt
  · exfalso
    obtain ⟨p', hf', hα'⟩ := H1 q pplus T hlt hfeas
    have hle := hbest qm p' T hf'
    rw [gpV_eq μ P c qc qm p' hδ0 hδ1 T, gpV_eq μ P c qc q pplus hδ0 hδ1 T] at hle
    have hPq := hm q hlt.ne
    have hα0 := ProbabilityTheory.cdf_nonneg μ (p' / P (qm + qm))
    have hα1 := ProbabilityTheory.cdf_le_one μ (pplus / P (q + q))
    have hα0' := ProbabilityTheory.cdf_nonneg μ (pplus / P (q + q))
    have hα1' := ProbabilityTheory.cdf_le_one μ (p' / P (qm + qm))
    unfold spQWar at hα'
    obtain ⟨hD1, -⟩ := gp_den_bounds hδ0 hδ1 hα0 hα1' T
    obtain ⟨hD2, -⟩ := gp_den_bounds hδ0 hδ1 hα0' hα1 T
    have hs0 : 0 ≤ δ * (1 - spPow δ T) :=
      mul_nonneg hδ0 (by linarith [spPow_le_one hδ0 hδ1.le T])
    unfold gpValue spQWar at hle
    set D1 := 1 - δ + ProbabilityTheory.cdf μ (p' / P (qm + qm)) * (δ * (1 - spPow δ T))
    set D2 := 1 - δ + ProbabilityTheory.cdf μ (pplus / P (q + q)) * (δ * (1 - spPow δ T))
    have hD12 : D1 ≤ D2 := by
      simp only [D1, D2]; nlinarith [mul_le_mul_of_nonneg_right hα' hs0]
    have hpos1 : 0 < D1 := by linarith
    have hpos2 : 0 < D2 := by linarith
    have key : (spQSym μ P c q - spQSym μ P c qc) / D2 <
        (spQSym μ P c qm - spQSym μ P c qc) / D1 := by
      calc (spQSym μ P c q - spQSym μ P c qc) / D2
          < (spQSym μ P c qm - spQSym μ P c qc) / D2 :=
            div_lt_div_of_pos_right (by linarith) hpos2
        _ ≤ (spQSym μ P c qm - spQSym μ P c qc) / D1 :=
            div_le_div_of_nonneg_left (by linarith) hpos1 hD12
    linarith
  · exfalso
    subst heq
    obtain ⟨dProf, dWar, hP', hW', hfoc⟩ := hfeas
    have hdp : dProf = dm := hP'.unique hdm
    -- the punishment must bite: `s = δ(1 − δ^T) > 0`
    have hs : 0 < δ * (1 - spPow δ T) := by
      have h1 := spPow_le_one hδ0 hδ1.le T
      rcases (mul_nonneg hδ0 (sub_nonneg.2 h1)).lt_or_eq with h | h
      · exact h
      · exfalso
        have : dProf = 0 := by
          rw [hfoc]
          have : δ * dWar * ((spQSym μ P c q - spQSym μ P c qc) / (1 - spQWar μ P pplus q q *
              (δ * spPow δ T) - (1 - spQWar μ P pplus q q) * δ)) * (1 - spPow δ T) =
              (δ * (1 - spPow δ T)) * (dWar * ((spQSym μ P c q - spQSym μ P c qc) /
              (1 - spQWar μ P pplus q q * (δ * spPow δ T) -
                (1 - spQWar μ P pplus q q) * δ))) := by ring
          rw [this, ← h, zero_mul]
        linarith
    obtain ⟨A, dA, hA, hdA, hA0, hloc⟩ := H2 pplus T ⟨dProf, dWar, hP', hW', hfoc⟩
    have hα0 := ProbabilityTheory.cdf_nonneg μ (pplus / P (q + q))
    have hα1 := ProbabilityTheory.cdf_le_one μ (pplus / P (q + q))
    obtain ⟨hD, -⟩ := gp_den_bounds hδ0 hδ1 hα0 hα1 T
    have hD' : 0 < 1 - δ + A q * (δ * (1 - spPow δ T)) := by
      rw [hA0]; unfold spQWar; linarith
    have himp := exercise_6_9_iii_local_right (b := spQSym μ P c qc) hPi hA hdA hs hcm hD'
    obtain ⟨q', ⟨p', hf', hwar⟩, hlt⟩ := (hloc.and himp).exists
    have hle := hbest q' p' T hf'
    rw [gpV_eq μ P c qc q' p' hδ0 hδ1 T, gpV_eq μ P c qc q pplus hδ0 hδ1 T, hwar, ← hA0] at hle
    linarith
  · exact hgt

/-! ### The uniform family: `P(Q) = 1 − Q`, `c = 0`, `θ = 1 + εη`, `η ∼ U[−1, 1]` -/

/-- `Π(q) = (1 − 2q)q` in the uniform family (`q^m = 1/4`, `Π(q^m) = 1/8`; `q^c = 1/3`,
`Π(q^c) = 1/9`). -/
theorem gpUnif_sym {ε : ℝ} (hε : 0 < ε) (q : ℝ) :
    spQSym (gpUnif ε) (fun Q => 1 - Q) 0 q = (1 - (q + q)) * q :=
  gpUnif_profit hε q q

/-- `q^c = 1/3` is the symmetric Cournot output of the uniform family. -/
theorem gpUnif_cournot {ε : ℝ} (hε : 0 < ε) :
    IsSpCournot (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) := by
  intro q
  rw [gpUnif_profit hε, gpUnif_profit hε]
  nlinarith [sq_nonneg (q - 1 / 3)]

/-- The own marginal profit `∂Πⁱ/∂qᵢ(q, q) = 1 − 3q` in the uniform family. -/
theorem gpUnif_dprof {ε : ℝ} (hε : 0 < ε) (q : ℝ) :
    HasDerivAt (fun x => spQProfit (gpUnif ε) (fun Q => 1 - Q) 0 x q) (1 - 3 * q) q := by
  have h : (fun x => spQProfit (gpUnif ε) (fun Q => 1 - Q) 0 x q) =
      fun x => (1 - (x + q)) * x := funext fun x => gpUnif_profit hε x q
  rw [h]
  have h1 : HasDerivAt (fun x : ℝ => 1 - (x + q)) (-1) q := by
    simpa using ((hasDerivAt_id q).add_const q).const_sub 1
  convert h1.mul (hasDerivAt_id' q) using 1
  ring

/-- `δ^T ≤ δ` for a punishment of positive length `T ≠ 0`. -/
theorem gp_spPow_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {T : ℕ∞} (hT : T ≠ 0) :
    spPow δ T ≤ δ := by
  induction T using ENat.recTopCoe with
  | top => simpa using hδ0
  | coe n =>
    have hn : n ≠ 0 := by exact_mod_cast hT
    simpa using pow_le_of_le_one hδ0 hδ1 hn

/-- **The program of Exercise 6.9 (ii) in the uniform family: bounds.** For `0 < ε < 1`,
`0 < δ < 1`, every feasible `(q⁺, p⁺, T)` that beats the Cournot value `Π(q^c)/(1 − δ)`
has `1/6 < q⁺ ≤ 1/6 + 2ε/(δ(1 − δ)(1 − ε))` and
`V⁺ ≤ Π(q^c)/(1 − δ) + 2ε/(3δ(1 − δ)(1 − ε))`. The density `1/(2ε)` makes the marginal war
probability of order `1/ε` wherever the trigger lies in the support, so the first-order
condition can only hold with a stake `Π(q⁺) − Π(q^c)` of order `ε`. -/
theorem gp_unif_bound {ε δ q pplus : ℝ} {T : ℕ∞} (hε : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hf : GpFeasible (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T)
    (hV : 1 / 9 / (1 - δ) < gpV (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T) :
    1 / 6 < q ∧ q ≤ 1 / 6 + 2 * ε / (δ * (1 - δ) * (1 - ε)) ∧
      gpV (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T ≤
        1 / 9 / (1 - δ) + 2 * ε / (3 * (δ * (1 - δ) * (1 - ε))) := by
  have hsym := gpUnif_sym hε
  have h13 : spQSym (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) = 1 / 9 := by rw [hsym]; norm_num
  obtain ⟨dProf, dWar, hP, hW, hfoc⟩ := hf
  have hdp : dProf = 1 - 3 * q := hP.unique (gpUnif_dprof hε q)
  set α := spQWar (gpUnif ε) (fun Q => 1 - Q) pplus q q with hα
  set sp := spPow δ T with hsp
  set s := δ * (1 - sp) with hs
  have hα0 : 0 ≤ α := ProbabilityTheory.cdf_nonneg _ _
  have hα1 : α ≤ 1 := ProbabilityTheory.cdf_le_one _ _
  have hsp0 : 0 ≤ sp := spPow_nonneg hδ0.le T
  have hsp1 : sp ≤ 1 := spPow_le_one hδ0.le hδ1.le T
  obtain ⟨hD0, hD1⟩ := gp_den_bounds hδ0.le hδ1 hα0 hα1 T
  set D := 1 - δ + α * s with hD
  have hDpos : 0 < D := by linarith
  have hDeq : 1 - α * (δ * sp) - (1 - α) * δ = D := by rw [hD, hs]; ring
  rw [gpV_eq _ _ _ _ _ _ hδ0.le hδ1, gpValue, h13, hsym] at hV ⊢
  rw [← hD] at hV ⊢
  rw [hdp, hsym, h13, hDeq] at hfoc
  set N := (1 - (q + q)) * q - 1 / 9 with hN
  have hND : 0 < N / D := by linarith
  have hNpos : 0 < N := (div_pos_iff_of_pos_right hDpos).1 hND
  have hprod : 0 < (1 / 3 - q) * (q - 1 / 6) := by rw [hN] at hNpos; nlinarith
  have hq6 : 1 / 6 < q := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · linarith
    · linarith
  have hq3 : q < 1 / 3 := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · linarith
    · linarith
  -- the multiplied first-order condition `(1 − 3q)D = dWar · s · N`
  have hfoc' : (1 - 3 * q) * D = dWar * s * N := by
    rw [hfoc, hs]; field_simp
  have hW0 : dWar ≠ 0 := by
    intro h0
    rw [h0] at hfoc'
    nlinarith
  obtain ⟨hy0, -, hdW⟩ := gp_unif_dwar hε hε1 (by linarith) hW hW0
  have hden : 0 < 1 - (q + q) := by linarith
  -- `4εα' ≥ 3(1 − ε)`
  have hdWy : dWar * (2 * ε * (1 - (q + q))) = pplus / (1 - (q + q)) := by
    rw [hdW]; field_simp
  have hdWpos : 0 < dWar := by
    rw [hdW]; apply div_pos (by linarith) (by positivity)
  have hX : 3 * (1 - ε) ≤ 4 * ε * dWar := by nlinarith
  have hspos : 0 < s := by
    have : 0 < dWar * s * N := by rw [← hfoc']; nlinarith
    have h1 : 0 < dWar * s := (pos_iff_pos_of_mul_pos this).2 hNpos
    exact (pos_iff_pos_of_mul_pos h1).1 hdWpos
  have hT : T ≠ 0 := by
    intro h0
    have h1 : spPow δ 0 = 1 := by simpa using spPow_natCast δ 0
    rw [hs, hsp, h0, h1] at hspos
    simp at hspos
  have hs1 : δ * (1 - δ) ≤ s := by
    rw [hs]; have := gp_spPow_le hδ0.le hδ1.le hT; nlinarith
  -- cancel `1/3 − q`: `3D = 2 · dWar · s · (q − 1/6)`
  have hkey : 3 * D = 2 * dWar * s * (q - 1 / 6) := by
    have h1 : (1 / 3 - q) * (3 * D) = (1 / 3 - q) * (2 * dWar * s * (q - 1 / 6)) := by
      rw [hN] at hfoc'; linear_combination hfoc'
    exact mul_left_cancel₀ (by linarith) h1
  have hδ1' : 0 < 1 - δ := by linarith
  have hε1' : 0 < 1 - ε := by linarith
  have hB : 0 < δ * (1 - δ) * (1 - ε) := by positivity
  have hXs : 3 * (1 - ε) * (δ * (1 - δ)) ≤ 4 * ε * dWar * s :=
    mul_le_mul hX hs1 (by positivity) (by positivity)
  have hu : 0 < q - 1 / 6 := by linarith
  -- the core inequality `(q − 1/6)δ(1 − δ)(1 − ε) ≤ 2εD`
  have hcore : (q - 1 / 6) * (δ * (1 - δ) * (1 - ε)) ≤ 2 * ε * D := by
    have h1 := mul_le_mul_of_nonneg_left hXs hu.le
    have h2 : (q - 1 / 6) * (4 * ε * dWar * s) = 6 * ε * D := by
      linear_combination (-2 * ε) * hkey
    linarith
  refine ⟨hq6, ?_, ?_⟩
  · have h2 : (q - 1 / 6) * (δ * (1 - δ) * (1 - ε)) ≤ 2 * ε := by
      have := mul_le_mul_of_nonneg_left hD1 (by linarith : (0 : ℝ) ≤ 2 * ε)
      linarith
    have : q - 1 / 6 ≤ 2 * ε / (δ * (1 - δ) * (1 - ε)) := by
      rw [le_div_iff₀ hB]; exact h2
    linarith
  · have hNeq : N = 2 * (1 / 3 - q) * (q - 1 / 6) := by rw [hN]; ring
    have h3 : N / D ≤ 2 * ε / (3 * (δ * (1 - δ) * (1 - ε))) := by
      rw [div_le_div_iff₀ hDpos (by positivity), hNeq]
      have h4 : 2 * (1 / 3 - q) * (q - 1 / 6) * (3 * (δ * (1 - δ) * (1 - ε))) ≤
          (q - 1 / 6) * (δ * (1 - δ) * (1 - ε)) := by
        have h5 : 0 ≤ (q - 1 / 6) * (δ * (1 - δ) * (1 - ε)) := by positivity
        have h6 : 6 * (1 / 3 - q) ≤ 1 := by linarith
        have := mul_le_mul_of_nonneg_right h6 h5
        linarith
      linarith
    linarith

/-- The collusive output of an explicit feasible point of the uniform program:
`q₀ = 1/6 + 2εk/(δ + 6εk)`, `k = 1 − δ/2` (trigger at the median, `α = 1/2`, `T = ∞`). -/
noncomputable def gpWitness (ε δ : ℝ) : ℝ :=
  1 / 6 + 2 * ε * (1 - δ / 2) / (δ + 6 * ε * (1 - δ / 2))

/-- **A feasible point beating Cournot.** For `0 < ε < δ/6`, `0 < δ < 1`, the output
`q₀ = gpWitness ε δ` with trigger `p⁺ = P(2q₀)` (war iff `θ ≤ 1`, probability `1/2`) and
`T = ∞` satisfies the incentive constraint of Exercise 6.9 (ii) and gives
`V⁺ > Π(q^c)/(1 − δ)`; `1/6 < q₀ < 1/3`. -/
theorem gp_unif_witness {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hεδ : ε < δ / 6) :
    GpFeasible (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) δ (gpWitness ε δ)
        (1 - (gpWitness ε δ + gpWitness ε δ)) ⊤ ∧
      1 / 9 / (1 - δ) < gpV (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) δ (gpWitness ε δ)
        (1 - (gpWitness ε δ + gpWitness ε δ)) ⊤ ∧
      1 / 6 < gpWitness ε δ ∧ gpWitness ε δ < 1 / 3 := by
  set k := 1 - δ / 2 with hk
  have hk0 : 0 < k := by linarith
  have hk1 : k ≤ 1 := by linarith
  set v := 2 * ε * k / (δ + 6 * ε * k) with hvdef
  have hpos : 0 < δ + 6 * ε * k := by positivity
  have hv : v * (δ + 6 * ε * k) = 2 * ε * k := by rw [hvdef]; field_simp
  have hv0 : 0 < v := by positivity
  have hv6 : v < 1 / 6 := by
    rw [hvdef, div_lt_iff₀ hpos]; nlinarith
  have hq : gpWitness ε δ = 1 / 6 + v := rfl
  set q := gpWitness ε δ
  clear_value q v
  set den := 1 - (q + q) with hden
  have hden0 : 0 < den := by rw [hden, hq]; linarith
  have hsym := gpUnif_sym hε
  have h13 : spQSym (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) = 1 / 9 := by rw [hsym]; norm_num
  have hr1 : den / (1 - (q + q)) = 1 := by rw [← hden]; exact div_self hden0.ne'
  have hα : spQWar (gpUnif ε) (fun Q => 1 - Q) den q q = 1 / 2 := by
    rw [gpUnif_war hε, hr1, gpCdf_lin (by linarith) (by linarith)]
    field_simp; ring
  -- the war probability is affine in the trigger ratio near `q`
  have hrd := gp_ratio_deriv den q (by linarith)
  have hW : HasDerivAt (fun x => spQWar (gpUnif ε) (fun Q => 1 - Q) den x q)
      (den / (1 - (q + q)) ^ 2 / (2 * ε)) q := by
    have hL := (hrd.sub_const (1 - ε)).div_const (2 * ε)
    apply hL.congr_of_eventuallyEq
    have hc := hrd.continuousAt
    rw [ContinuousAt, hr1] at hc
    filter_upwards [hc.eventually (lt_mem_nhds (by linarith : 1 - ε < (1 : ℝ))),
      hc.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε))] with x h1 h2
    rw [gpUnif_war hε, gpCdf_lin h1.le h2.le]
  refine ⟨⟨1 - 3 * q, _, gpUnif_dprof hε q, hW, ?_⟩, ?_, by linarith, by linarith⟩
  · rw [h13, hsym, hα, spPow_top, ← hden]
    have hden' : den = 2 / 3 - 2 * v := by rw [hden, hq]; ring
    rw [hden', hq]
    have h1 : (2 / 3 - 2 * v) ≠ 0 := by linarith
    have h2 : (1 - 1 / 2 * (δ * 0) - (1 - 1 / 2) * δ) = k := by rw [hk]; ring
    rw [h2]
    have h3 : 1 - v * 3 ≠ 0 := by linarith
    field_simp
    ring_nf
    field_simp
    linear_combination (-54 * (1 - 6 * v)) * hv
  · rw [gpV_eq _ _ _ _ _ _ hδ0.le hδ1, gpValue, h13, hsym, hα, spPow_top]
    have hD : 1 - δ + 1 / 2 * (δ * (1 - 0)) = k := by rw [hk]; ring
    rw [hD]
    have hN : 0 < (1 - (q + q)) * q - 1 / 9 := by rw [hq]; nlinarith
    have := div_pos hN hk0
    linarith

/-- **Exercise 6.9 (iii), "`q⁺ > q^m`" (Tirole, p. 264): counterexample.** In the uniform
family (`P(Q) = 1 − Q`, `c = 0`, `q^m = 1/4`, `q^c = 1/3`) with `0 < ε < min(1, δ/6)` and
`2ε/(δ(1 − δ)(1 − ε)) < 1/12`, every feasible `(q⁺, p⁺, T)` of the program of Exercise 6.9 (ii)
that does at least as well as the explicit feasible point `gp_unif_witness` has `q⁺ < q^m`;
and that point exists, so the claim is not vacuous. In particular every optimum (and every
sufficiently good near-optimum) has `q⁺ < q^m`. -/
theorem exercise_6_9_iii_counterexample {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hεδ : ε < δ / 6) (hsmall : 2 * ε / (δ * (1 - δ) * (1 - ε)) < 1 / 12) :
    (GpFeasible (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) δ (gpWitness ε δ)
        (1 - (gpWitness ε δ + gpWitness ε δ)) ⊤ ∧ gpWitness ε δ < 1 / 4) ∧
      ∀ q pplus T, GpFeasible (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T →
        gpV (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) δ (gpWitness ε δ)
            (1 - (gpWitness ε δ + gpWitness ε δ)) ⊤ ≤
          gpV (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T → q < 1 / 4 := by
  obtain ⟨hf0, hV0, -, -⟩ := gp_unif_witness hε hδ0 hδ1 hεδ
  have key : ∀ q pplus T, GpFeasible (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T →
      1 / 9 / (1 - δ) < gpV (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T → q < 1 / 4 :=
    fun q pplus T hf hV => by
      have := (gp_unif_bound hε hε1 hδ0 hδ1 hf hV).2.1
      linarith
  exact ⟨⟨hf0, key _ _ _ hf0 hV0⟩, fun q pplus T hf hle => key q pplus T hf (by linarith)⟩

/-- **Exercise 6.9 (iii), counterexample, optimal form.** Under the hypotheses of
`exercise_6_9_iii_counterexample`, every solution of the program of Exercise 6.9 (ii) has
`q⁺ < q^m = 1/4`. -/
theorem exercise_6_9_iii_counterexample_optimal {ε δ q pplus : ℝ} {T : ℕ∞} (hε : 0 < ε)
    (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hεδ : ε < δ / 6)
    (hsmall : 2 * ε / (δ * (1 - δ) * (1 - ε)) < 1 / 12)
    (hopt : IsGpOptimal (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T) : q < 1 / 4 := by
  obtain ⟨⟨hf0, -⟩, h⟩ := exercise_6_9_iii_counterexample hε hε1 hδ0 hδ1 hεδ hsmall
  exact h q pplus T hopt.1 (hopt.2 _ _ _ hf0)

/-- **Exercise 6.9 (iii), counterexample, an instance:** `δ = 1/2`, `ε = 1/100` (`θ` uniform on
`[0.99, 1.01]`): every optimum of the program has `q⁺ < q^m = 1/4`, and the feasible point
`gp_unif_witness` (`q₀ ≈ 0.177`) beats Cournot. -/
theorem exercise_6_9_iii_counterexample_instance :
    (GpFeasible (gpUnif (1 / 100)) (fun Q => 1 - Q) 0 (1 / 3) (1 / 2) (gpWitness (1 / 100) (1 / 2))
        (1 - (gpWitness (1 / 100) (1 / 2) + gpWitness (1 / 100) (1 / 2))) ⊤ ∧
      gpWitness (1 / 100) (1 / 2) < 1 / 4) ∧
    ∀ q pplus T, IsGpOptimal (gpUnif (1 / 100)) (fun Q => 1 - Q) 0 (1 / 3) (1 / 2) q pplus T →
      q < 1 / 4 := by
  have h := exercise_6_9_iii_counterexample (ε := 1 / 100) (δ := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.1, fun q pplus T hopt => exercise_6_9_iii_counterexample_optimal (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hopt⟩

/-- **Exercise 6.9 (iii), "`q⁺ → q^m` as the noise vanishes" (Tirole, p. 264): false in the
uniform family.** Let `ε → 0` along any filter, and let `(q⁺, p⁺, T)` be feasible for the
program of Exercise 6.9 (ii) at noise `ε` and beat the Cournot value (as every optimum and
every sufficiently good near-optimum does, `exercise_6_9_iii_limit_optimal`). Then
`q⁺ → 1/6` (not `q^m = 1/4`) and `V⁺ → Π(q^c)/(1 − δ)`: the first-order program's collusion
collapses to the Cournot payoff. -/
theorem exercise_6_9_iii_limit {ι : Type*} {l : Filter ι} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ε q pplus : ι → ℝ) (T : ι → ℕ∞) (hε : ∀ᶠ i in l, 0 < ε i) (hlim : Tendsto ε l (𝓝 0))
    (h : ∀ᶠ i in l, GpFeasible (gpUnif (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i) ∧
      1 / 9 / (1 - δ) < gpV (gpUnif (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i)) :
    Tendsto q l (𝓝 (1 / 6)) ∧
      Tendsto (fun i => gpV (gpUnif (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i)) l
        (𝓝 (1 / 9 / (1 - δ))) := by
  have hε1 : ∀ᶠ i in l, ε i < 1 := hlim.eventually (gt_mem_nhds one_pos)
  have hb : ∀ i, 0 < ε i → ε i < 1 →
      (GpFeasible (gpUnif (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i) ∧
        1 / 9 / (1 - δ) < gpV (gpUnif (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i)) →
      1 / 6 < q i ∧ q i ≤ 1 / 6 + 2 * ε i / (δ * (1 - δ) * (1 - ε i)) ∧
        gpV (gpUnif (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i) ≤
          1 / 9 / (1 - δ) + 2 * ε i / (3 * (δ * (1 - δ) * (1 - ε i))) :=
    fun i h1 h2 h3 => gp_unif_bound h1 h2 hδ0 hδ1 h3.1 h3.2
  have hden : Tendsto (fun i => δ * (1 - δ) * (1 - ε i)) l (𝓝 (δ * (1 - δ) * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub hlim)
  have hne : δ * (1 - δ) * (1 - 0) ≠ 0 := by
    have : 0 < δ * (1 - δ) := mul_pos hδ0 (by linarith)
    simpa using this.ne'
  have hup1 : Tendsto (fun i => 1 / 6 + 2 * ε i / (δ * (1 - δ) * (1 - ε i))) l (𝓝 (1 / 6)) := by
    have := ((hlim.const_mul 2).div hden hne).const_add (1 / 6)
    simpa using this
  have hup2 : Tendsto (fun i => 1 / 9 / (1 - δ) + 2 * ε i / (3 * (δ * (1 - δ) * (1 - ε i)))) l
      (𝓝 (1 / 9 / (1 - δ))) := by
    have hne3 : 3 * (δ * (1 - δ) * (1 - 0)) ≠ 0 := mul_ne_zero (by norm_num) hne
    have := ((hlim.const_mul 2).div (hden.const_mul 3) hne3).const_add (1 / 9 / (1 - δ))
    simpa using this
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup1 ?_ ?_
    · filter_upwards [hε, hε1, h] with i h1 h2 h3
      exact (hb i h1 h2 h3).1.le
    · filter_upwards [hε, hε1, h] with i h1 h2 h3
      exact (hb i h1 h2 h3).2.1
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup2 ?_ ?_
    · filter_upwards [h] with i h3
      exact h3.2.le
    · filter_upwards [hε, hε1, h] with i h1 h2 h3
      exact (hb i h1 h2 h3).2.2

/-- **Exercise 6.9 (iii), the vanishing-noise limit of the optimum (uniform family).** If
`(q⁺(ε), p⁺(ε), T(ε))` solves the program of Exercise 6.9 (ii) at noise `ε` and `ε → 0`, then
`q⁺(ε) → 1/6`, so `q⁺(ε)` does NOT converge to `q^m = 1/4`, and `V⁺(ε) → Π(q^c)/(1 − δ)`. -/
theorem exercise_6_9_iii_limit_optimal {ι : Type*} {l : Filter ι} [l.NeBot] {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (ε q pplus : ι → ℝ) (T : ι → ℕ∞) (hε : ∀ᶠ i in l, 0 < ε i)
    (hlim : Tendsto ε l (𝓝 0))
    (hopt : ∀ᶠ i in l, IsGpOptimal (gpUnif (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i)
      (T i)) :
    Tendsto q l (𝓝 (1 / 6)) ∧ ¬ Tendsto q l (𝓝 (1 / 4)) ∧
      Tendsto (fun i => gpV (gpUnif (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i)) l
        (𝓝 (1 / 9 / (1 - δ))) := by
  have hεδ : ∀ᶠ i in l, ε i < δ / 6 := hlim.eventually (gt_mem_nhds (by linarith))
  have h : ∀ᶠ i in l, GpFeasible (gpUnif (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i)
      (T i) ∧
      1 / 9 / (1 - δ) < gpV (gpUnif (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i) := by
    filter_upwards [hε, hεδ, hopt] with i h1 h2 h3
    obtain ⟨hf0, hV0, -, -⟩ := gp_unif_witness h1 hδ0 hδ1 h2
    exact ⟨h3.1, lt_of_lt_of_le hV0 (h3.2 _ _ _ hf0)⟩
  obtain ⟨h1, h2⟩ := exercise_6_9_iii_limit hδ0 hδ1 ε q pplus T hε hlim h
  refine ⟨h1, fun h4 => ?_, h2⟩
  have := tendsto_nhds_unique h1 h4
  norm_num at this

/-- No trigger profile beats monopoly in the uniform family: `V⁺ ≤ Π(q^m)/(1 − δ) = 1/(8(1 − δ))`
for every `(q⁺, p⁺, T)` (feasible or not). -/
theorem gp_unif_vplus_le {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (q pplus : ℝ)
    (T : ℕ∞) : gpV (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T ≤ 1 / 8 / (1 - δ) := by
  have hsym := gpUnif_sym hε
  have h13 : spQSym (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) = 1 / 9 := by rw [hsym]; norm_num
  rw [gpV_eq _ _ _ _ _ _ hδ0 hδ1, gpValue, h13, hsym]
  have hα0 := ProbabilityTheory.cdf_nonneg (gpUnif ε) (pplus / (1 - (q + q)))
  have hα1 := ProbabilityTheory.cdf_le_one (gpUnif ε) (pplus / (1 - (q + q)))
  obtain ⟨hD0, -⟩ := gp_den_bounds hδ0 hδ1 hα0 hα1 T
  unfold spQWar
  set D := 1 - δ + ProbabilityTheory.cdf (gpUnif ε) (pplus / (1 - (q + q))) *
    (δ * (1 - spPow δ T))
  have hd : 0 < 1 - δ := by linarith
  have hDpos : 0 < D := by linarith
  have hq : (1 - (q + q)) * q ≤ 1 / 8 := by nlinarith [sq_nonneg (q - 1 / 4)]
  have h1 : ((1 - (q + q)) * q - 1 / 9) / D ≤ (1 / 8 - 1 / 9) / (1 - δ) := by
    rcases le_or_gt ((1 - (q + q)) * q - 1 / 9) 0 with h | h
    · exact le_trans (div_nonpos_of_nonpos_of_nonneg h hDpos.le) (by positivity)
    · calc ((1 - (q + q)) * q - 1 / 9) / D ≤ (1 / 8 - 1 / 9) / D :=
            div_le_div_of_nonneg_right (by linarith) hDpos.le
        _ ≤ (1 / 8 - 1 / 9) / (1 - δ) := div_le_div_of_nonneg_left (by norm_num) hd hD0
  have h2 : 1 / 9 / (1 - δ) + (1 / 8 - 1 / 9) / (1 - δ) = 1 / 8 / (1 - δ) := by
    field_simp; ring
  linarith

/-- **Exercise 6.9 (iii), what is true: monopoly output at the edge of the support.** In the
uniform family with `0 < ε ≤ 1/20` and `3/5 ≤ δ < 1`, put the trigger price at the bottom of
the support of the price at `q^m`, `p⁺ = (1 − ε)P(2q^m) = (1 − ε)/2`, and punish forever
(`T = ∞`). Then on the collusive path there is never a war (`α⁺ = 0`), so
`V⁺ = Π(q^m)/(1 − δ) = 1/(8(1 − δ))`, the largest value of any trigger profile
(`gp_unif_vplus_le`), and NO one-shot deviation `qᵢ` in the collusive phase is profitable,
while Cournot `q^c = 1/3` is a stage equilibrium in the punishment phase. So `q⁺ = q^m` exactly
for all small `ε`. This point is not in the program of Exercise 6.9 (ii): `qᵢ ↦ α(qᵢ, q^m)` has
a kink at `q^m` (zero slope to the left, slope of order `1/ε` to the right). -/
theorem exercise_6_9_iii_kink {ε δ : ℝ} (hε : 0 < ε) (hε20 : ε ≤ 1 / 20) (hδ : 3 / 5 ≤ δ)
    (hδ1 : δ < 1) :
    spQWar (gpUnif ε) (fun Q => 1 - Q) ((1 - ε) / 2) (1 / 4) (1 / 4) = 0 ∧
      spQSym (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 4) = 1 / 8 ∧
      spQSym (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) = 1 / 9 ∧
      spVplus 0 δ (1 / 8) (1 / 9) ⊤ = 1 / 8 / (1 - δ) ∧
      gpV (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) δ (1 / 4) ((1 - ε) / 2) ⊤ = 1 / 8 / (1 - δ) ∧
      (∀ qi, spQDev (gpUnif ε) (fun Q => 1 - Q) 0 ((1 - ε) / 2) (1 / 4) δ
          (spVplus 0 δ (1 / 8) (1 / 9) ⊤) (spVminus 0 δ (1 / 8) (1 / 9) ⊤) qi ≤
        spQDev (gpUnif ε) (fun Q => 1 - Q) 0 ((1 - ε) / 2) (1 / 4) δ
          (spVplus 0 δ (1 / 8) (1 / 9) ⊤) (spVminus 0 δ (1 / 8) (1 / 9) ⊤) (1 / 4)) ∧
      IsSpCournot (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) := by
  have hsym := gpUnif_sym hε
  have h14 : spQSym (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 4) = 1 / 8 := by rw [hsym]; norm_num
  have h13 : spQSym (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) = 1 / 9 := by rw [hsym]; norm_num
  have hα : spQWar (gpUnif ε) (fun Q => 1 - Q) ((1 - ε) / 2) (1 / 4) (1 / 4) = 0 := by
    rw [gpUnif_war hε]
    exact gpCdf_zero (le_of_eq (by ring))
  have hd : 0 < 1 - δ := by linarith
  obtain ⟨hVp, hVd⟩ := sp_vplus_closed (α := 0) (a := 1 / 8) (b := 1 / 9) le_rfl zero_le_one
    (by linarith) hδ1 ⊤
  simp only [spPow_top, mul_zero, sub_zero, one_mul, mul_one] at hVp hVd
  have hVp' : spVplus 0 δ (1 / 8) (1 / 9) ⊤ = 1 / 8 / (1 - δ) := by
    rw [hVp]; field_simp; ring
  refine ⟨hα, h14, h13, hVp', ?_, ?_, gpUnif_cournot hε⟩
  · rw [gpV, hα, h14, h13, hVp']
  intro qi
  set Vp := spVplus 0 δ (1 / 8) (1 / 9) ⊤
  set Vm := spVminus 0 δ (1 / 8) (1 / 9) ⊤
  have hdiff : Vp - Vm = 1 / 72 / (1 - δ) := by rw [hVd]; norm_num
  set w := spQWar (gpUnif ε) (fun Q => 1 - Q) ((1 - ε) / 2) qi (1 / 4) with hw
  have hw0 : 0 ≤ w := ProbabilityTheory.cdf_nonneg _ _
  -- reduce to: current gain `≤ δ w (V⁺ − V⁻)`
  suffices hs : (1 - (qi + 1 / 4)) * qi - 1 / 8 ≤ δ * w * (1 / 72 / (1 - δ)) by
    simp only [spQDev, gpUnif_profit hε, ← hw, hα]
    have : δ * w * (1 / 72 / (1 - δ)) = δ * w * (Vp - Vm) := by rw [hdiff]
    nlinarith
  have hR0 : 0 ≤ δ * w * (1 / 72 / (1 - δ)) := by positivity
  rcases le_or_gt qi (1 / 4) with h1 | h1
  · nlinarith
  rcases le_or_gt (1 / 2) qi with h2 | h2
  · nlinarith
  -- `1/4 < qᵢ < 1/2`: the deviation raises the war probability
  set d := 3 / 4 - qi with hd'
  have hd0 : 1 / 4 < d := by linarith
  have hd1 : d < 1 / 2 := by linarith
  have hy : (1 - ε) / 2 / (1 - (qi + 1 / 4)) = (1 - ε) / (2 * d) := by
    rw [hd']; field_simp; ring
  rw [hw, gpUnif_war hε, hy]
  have hygt : 1 - ε + 2 * (1 - ε) * (qi - 1 / 4) ≤ (1 - ε) / (2 * d) := by
    rw [le_div_iff₀ (by linarith)]
    have : 0 ≤ (1 - ε) * (qi - 1 / 4) * (1 - 2 * d) := by
      apply mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    nlinarith
  rcases le_or_gt (1 + ε) ((1 - ε) / (2 * d)) with h3 | h3
  · rw [gpCdf_one hε h3, mul_one]
    have hg : (1 - (qi + 1 / 4)) * qi - 1 / 8 ≤ 1 / 64 := by nlinarith [sq_nonneg (qi - 3 / 8)]
    have : 1 / 64 ≤ δ * (1 / 72 / (1 - δ)) := by
      rw [mul_div_assoc', le_div_iff₀ hd]; nlinarith
    linarith
  · rw [gpCdf_lin (by nlinarith) h3.le]
    have hlow : 2 * (1 - ε) * (qi - 1 / 4) / (2 * ε) ≤
        ((1 - ε) / (2 * d) - (1 - ε)) / (2 * ε) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hm : δ * (2 * (1 - ε) * (qi - 1 / 4) / (2 * ε)) * (1 / 72 / (1 - δ)) ≤
        δ * (((1 - ε) / (2 * d) - (1 - ε)) / (2 * ε)) * (1 / 72 / (1 - δ)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hlow (by linarith)
    have hfin : (1 - (qi + 1 / 4)) * qi - 1 / 8 ≤
        δ * (2 * (1 - ε) * (qi - 1 / 4) / (2 * ε)) * (1 / 72 / (1 - δ)) := by
      have e : δ * (2 * (1 - ε) * (qi - 1 / 4) / (2 * ε)) * (1 / 72 / (1 - δ)) =
          δ * (1 - ε) * (qi - 1 / 4) / (72 * ε * (1 - δ)) := by
        field_simp
      rw [e, le_div_iff₀ (by positivity)]
      have hq : 0 < qi - 1 / 4 := by linarith
      have k1 : 72 * ε * (1 - δ) * (1 / 2 - qi) ≤ δ * (1 - ε) := by
        have ka : ε * (1 - δ) ≤ 1 / 20 * (2 / 5) :=
          mul_le_mul hε20 (by linarith) hd.le (by norm_num)
        have kb : ε * (1 - δ) * (1 / 2 - qi) ≤ 1 / 20 * (2 / 5) * (1 / 4) :=
          mul_le_mul ka (by linarith) (by linarith) (by norm_num)
        have kc : 3 / 5 * (19 / 20) ≤ δ * (1 - ε) :=
          mul_le_mul hδ (by linarith) (by norm_num) (by linarith)
        linarith
      have : (1 - (qi + 1 / 4)) * qi - 1 / 8 = (qi - 1 / 4) * (1 / 2 - qi) := by ring
      rw [this]
      linarith [mul_le_mul_of_nonneg_left k1 hq.le]
    linarith

end TIO.DynamicPriceCompetition

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Green-Porter quantity collusion with Gaussian noise (Tirole, Exercise 6.9 (iii), p. 264)

`GreenPorterLimit` refutes both claims of Exercise 6.9 (iii) for uniform noise, whose density
does not vanish at the bottom of the support. Here the noise has full support:
`θ = 1 + εη`, `η ∼ N(0, 1)` (`gpGauss`, c.d.f. `Φ((y − 1)/ε)`, `gpGauss_cdf`; mean `1`,
`gpGauss_mean`), with `P(Q) = 1 − Q`, `c = 0` (`q^m = 1/4`, `q^c = 1/3`). There is no bottom of
the price support, every trigger gives a differentiable war probability (`gpGauss_dwar`), and
the program of Exercise 6.9 (ii) (`GpFeasible`, `IsGpOptimal`) is the right object.

**The constraint.** For `1/6 < q < 1/3`, with `y = p⁺/(1 − 2q)`, `z = (y − 1)/ε`,
`s = δ(1 − δ^T)`, `D = 1 − δ + Φ(z)s`, feasibility is `3εD(1 − 2q) = 2sφ(z)y(q − 1/6)`
(`gp_gauss_feasible`, `gp_gauss_foc`). At `q^m` it reads `sφ(z)(1 + εz) = 9εD(z)` and is solved
by the intermediate value theorem (`gp_gauss_ivt`, `gp_gauss_qm_point`). For any `k` and small
`ε` a solution has `z ≤ −k`, so the war probability is at most `Φ(−k)` (`gp_gauss_witness`):
the trigger sits in the thin lower tail, where `φ(z)/ε` stays bounded.

**Claim (a) holds.** For `ε ≤ δφ(0)/18` every optimum has `q⁺ > q^m`
(`exercise_6_9_iii_gauss_gt`). Below `q^m` a feasible point at `q^m` with fewer wars does
better. At `q^m` the feasible locus parametrised by the trigger has `Π` flat and the war
probability strictly increasing, so a lower trigger does better (`gp_gauss_locus`).

**Claim (b) holds.** As `ε → 0`, every sequence within `η → 0` of the supremum has
`V⁺ → Π(q^m)/(1 − δ)` and `q⁺ → q^m` (`exercise_6_9_iii_gauss_limit`); for optima also
`q⁺ > q^m` eventually (`exercise_6_9_iii_gauss_limit_optimal`). `gp_gauss_vplus_le`:
`V⁺ ≤ max(Π(q⁺), Π(q^c))/(1 − δ)`.
-/

namespace TIO.DynamicPriceCompetition

open MeasureTheory Set Filter Topology ProbabilityTheory

/-- The law of `θ = 1 + εη` with `η` standard normal (full support). -/
noncomputable def gpGauss (ε : ℝ) : Measure ℝ :=
  (gaussianReal 0 1).map (fun η => 1 + ε * η)

/-- `Φ`, the standard normal c.d.f. -/
noncomputable def gpPhi (z : ℝ) : ℝ := cdf (gaussianReal 0 1) z

/-- `Φ(z) = ∫_{(−∞, z]} φ`, `φ` the standard normal density. -/
theorem gpPhi_eq_integral (z : ℝ) : gpPhi z = ∫ x in Iic z, gaussianPDFReal 0 1 x := by
  rw [gpPhi, cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic
      (fun x _ => gaussianPDFReal_nonneg 0 1 x))]

/-- The standard normal density is continuous. -/
theorem gp_phi_continuous : Continuous (gaussianPDFReal 0 1) := by
  rw [gaussianPDFReal_def]; fun_prop

/-- `Φ' = φ`. -/
theorem gpPhi_hasDerivAt (z : ℝ) : HasDerivAt gpPhi (gaussianPDFReal 0 1 z) z := by
  have hI : ∀ a : ℝ, IntegrableOn (gaussianPDFReal 0 1) (Iic a) :=
    fun a => (integrable_gaussianPDFReal 0 1).integrableOn
  have h : gpPhi = fun u => gpPhi 0 + ∫ x in (0 : ℝ)..u, gaussianPDFReal 0 1 x := by
    funext u
    rw [← intervalIntegral.integral_Iic_sub_Iic (hI 0) (hI u), gpPhi_eq_integral,
      gpPhi_eq_integral]
    ring
  rw [h]
  exact ((gp_phi_continuous.integral_hasStrictDerivAt 0 z).hasDerivAt).const_add _

/-- `φ(−k) = φ(k)`. -/
theorem gp_phi_neg (k : ℝ) : gaussianPDFReal 0 1 (-k) = gaussianPDFReal 0 1 k := by
  simp [gaussianPDFReal_def]

/-- `θ = 1 + εη` is a probability law. -/
theorem gpGauss_isProb (ε : ℝ) : IsProbabilityMeasure (gpGauss ε) :=
  by unfold gpGauss; infer_instance

/-- The c.d.f. of `θ = 1 + εη`: `F_ε(y) = Φ((y − 1)/ε)`. -/
theorem gpGauss_cdf {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    cdf (gpGauss ε) y = gpPhi ((y - 1) / ε) := by
  have := gpGauss_isProb ε
  rw [cdf_eq_real, gpPhi, cdf_eq_real, measureReal_def, measureReal_def, gpGauss,
    Measure.map_apply (by fun_prop) measurableSet_Iic]
  congr 2
  ext x
  simp only [mem_preimage, mem_Iic]
  rw [le_div_iff₀ hε]
  constructor <;> intro h <;> linarith

/-- `θ` is integrable under `1 + εη`. -/
theorem gpGauss_integrable (ε : ℝ) : Integrable (fun θ : ℝ => θ) (gpGauss ε) := by
  rw [gpGauss, integrable_map_measure (by fun_prop) (by fun_prop)]
  have h1 : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  exact (integrable_const 1).add (h1.const_mul ε)

/-- `E[θ] = 1`. -/
theorem gpGauss_mean (ε : ℝ) : ∫ θ, θ ∂(gpGauss ε) = 1 := by
  rw [gpGauss, integral_map (by fun_prop) (by fun_prop)]
  have h1 : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  rw [integral_add (integrable_const 1) (h1.const_mul ε), integral_const_mul,
    integral_id_gaussianReal]
  simp

/-- Profits under Gaussian noise, `P(Q) = 1 − Q`, `c = 0`: `Πⁱ(qᵢ, qⱼ) = (1 − qᵢ − qⱼ)qᵢ`. -/
theorem gpGauss_profit (ε qi qj : ℝ) :
    spQProfit (gpGauss ε) (fun Q => 1 - Q) 0 qi qj = (1 - (qi + qj)) * qi := by
  have := gpGauss_isProb ε
  rw [spQProfit_eq _ (gpGauss_integrable ε), gpGauss_mean ε]
  ring

/-- `Π(q) = (1 − 2q)q` under Gaussian noise. -/
theorem gpGauss_sym (ε q : ℝ) :
    spQSym (gpGauss ε) (fun Q => 1 - Q) 0 q = (1 - (q + q)) * q :=
  gpGauss_profit ε q q

/-- The war probability under Gaussian noise: `α(qᵢ, qⱼ) = Φ((p⁺/(1 − qᵢ − qⱼ) − 1)/ε)`. -/
theorem gpGauss_war {ε : ℝ} (hε : 0 < ε) (pplus qi qj : ℝ) :
    spQWar (gpGauss ε) (fun Q => 1 - Q) pplus qi qj =
      gpPhi ((pplus / (1 - (qi + qj)) - 1) / ε) := by
  unfold spQWar
  rw [gpGauss_cdf hε]

/-- The marginal war probability under Gaussian noise (`2q < 1`):
`∂α/∂qᵢ(q, q) = φ(z) · (p⁺/(1 − 2q)²)/ε`, `z = (p⁺/(1 − 2q) − 1)/ε`. -/
theorem gpGauss_dwar {ε : ℝ} (hε : 0 < ε) (pplus q : ℝ) (hq : q + q < 1) :
    HasDerivAt (fun x => spQWar (gpGauss ε) (fun Q => 1 - Q) pplus x q)
      (gaussianPDFReal 0 1 ((pplus / (1 - (q + q)) - 1) / ε) *
        (pplus / (1 - (q + q)) ^ 2 / ε)) q := by
  simp only [gpGauss_war hε]
  have h := ((gp_ratio_deriv pplus q hq).sub_const 1).div_const ε
  exact (gpPhi_hasDerivAt _).comp q h

/-- The own marginal profit `1 − 3q` under Gaussian noise. -/
theorem gpGauss_dprof (ε q : ℝ) :
    HasDerivAt (fun x => spQProfit (gpGauss ε) (fun Q => 1 - Q) 0 x q) (1 - 3 * q) q := by
  have h : (fun x => spQProfit (gpGauss ε) (fun Q => 1 - Q) 0 x q) =
      fun x => (1 - (x + q)) * x := funext fun x => gpGauss_profit ε x q
  rw [h]
  have h1 : HasDerivAt (fun x : ℝ => 1 - (x + q)) (-1) q := by
    simpa using ((hasDerivAt_id q).add_const q).const_sub 1
  convert h1.mul (hasDerivAt_id' q) using 1
  ring

/-- **The incentive constraint under Gaussian noise, sufficiency.** For `1/6 < q < 1/3`, a
trigger ratio `y` (`p⁺ = y(1 − 2q)`, standardised trigger `z = (y − 1)/ε`), `T`, and
`s = δ(1 − δ^T)`, `D = 1 − δ + Φ(z)s`: if `3εD(1 − 2q) = 2sφ(z)y(q − 1/6)` then
`(q, p⁺, T)` is feasible for the program of Exercise 6.9 (ii). -/
theorem gp_gauss_feasible {ε δ q y : ℝ} {T : ℕ∞} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hq6 : 1 / 6 < q) (hq3 : q < 1 / 3)
    (hfoc : 3 * ε * (1 - δ + gpPhi ((y - 1) / ε) * (δ * (1 - spPow δ T))) * (1 - (q + q)) =
      2 * (δ * (1 - spPow δ T)) * gaussianPDFReal 0 1 ((y - 1) / ε) * y * (q - 1 / 6)) :
    GpFeasible (gpGauss ε) (fun Q => 1 - Q) 0 (1 / 3) δ q (y * (1 - (q + q))) T := by
  have hden : 0 < 1 - (q + q) := by linarith
  have hy : y * (1 - (q + q)) / (1 - (q + q)) = y := by
    rw [mul_div_assoc, div_self hden.ne', mul_one]
  have hW := gpGauss_dwar hε (y * (1 - (q + q))) q (by linarith)
  rw [hy] at hW
  refine ⟨1 - 3 * q, _, gpGauss_dprof ε q, hW, ?_⟩
  rw [gpGauss_sym, gpGauss_sym, gpGauss_war hε, hy,
    show (1 - (1 / 3 + 1 / 3)) * (1 / 3 : ℝ) = 1 / 9 by norm_num]
  set Φz := gpPhi ((y - 1) / ε)
  set φz := gaussianPDFReal 0 1 ((y - 1) / ε)
  set sp := spPow δ T
  have hD : 1 - Φz * (δ * sp) - (1 - Φz) * δ = 1 - δ + Φz * (δ * (1 - sp)) := by ring
  rw [hD]
  have hΦ0 : 0 ≤ Φz := cdf_nonneg _ _
  have hΦ1 : Φz ≤ 1 := cdf_le_one _ _
  obtain ⟨hD0, -⟩ := gp_den_bounds hδ0 hδ1 hΦ0 hΦ1 T
  have hDpos : 0 < 1 - δ + Φz * (δ * (1 - sp)) := by linarith
  set D := 1 - δ + Φz * (δ * (1 - sp))
  have e : y * (1 - (q + q)) / (1 - (q + q)) ^ 2 = y / (1 - (q + q)) := by
    field_simp
  rw [e]
  symm
  calc δ * (φz * (y / (1 - (q + q)) / ε)) * (((1 - (q + q)) * q - 1 / 9) / D) * (1 - sp)
      = (1 / 3 - q) * (2 * (δ * (1 - sp)) * φz * y * (q - 1 / 6)) /
          (ε * (1 - (q + q)) * D) := by field_simp; ring
    _ = (1 / 3 - q) * (3 * ε * D * (1 - (q + q))) / (ε * (1 - (q + q)) * D) := by rw [← hfoc]
    _ = (1 / 3 - q) * 3 * ((ε * (1 - (q + q)) * D) / (ε * (1 - (q + q)) * D)) := by ring
    _ = 1 - 3 * q := by rw [div_self (mul_pos (mul_pos hε hden) hDpos).ne']; ring

/-- **The incentive constraint under Gaussian noise, necessity.** If `(q, p⁺, T)` is feasible
and `1/6 < q < 1/3`, then with `y = p⁺/(1 − 2q)`, `z = (y − 1)/ε`:
`3εD(1 − 2q) = 2sφ(z)y(q − 1/6)`. -/
theorem gp_gauss_foc {ε δ q pplus : ℝ} {T : ℕ∞} (hε : 0 < ε) (hq6 : 1 / 6 < q)
    (hq3 : q < 1 / 3) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hf : GpFeasible (gpGauss ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T) :
    3 * ε * (1 - δ + gpPhi ((pplus / (1 - (q + q)) - 1) / ε) * (δ * (1 - spPow δ T))) *
        (1 - (q + q)) =
      2 * (δ * (1 - spPow δ T)) * gaussianPDFReal 0 1 ((pplus / (1 - (q + q)) - 1) / ε) *
        (pplus / (1 - (q + q))) * (q - 1 / 6) := by
  obtain ⟨dProf, dWar, hP, hW, hfoc⟩ := hf
  have hden : 0 < 1 - (q + q) := by linarith
  have hdp : dProf = 1 - 3 * q := hP.unique (gpGauss_dprof ε q)
  have hdw := hW.unique (gpGauss_dwar hε pplus q (by linarith))
  rw [hdp, hdw, gpGauss_sym, gpGauss_sym, gpGauss_war hε,
    show (1 - (1 / 3 + 1 / 3)) * (1 / 3 : ℝ) = 1 / 9 by norm_num] at hfoc
  set Φz := gpPhi ((pplus / (1 - (q + q)) - 1) / ε)
  set φz := gaussianPDFReal 0 1 ((pplus / (1 - (q + q)) - 1) / ε)
  set sp := spPow δ T
  have hΦ0 : 0 ≤ Φz := cdf_nonneg _ _
  have hΦ1 : Φz ≤ 1 := cdf_le_one _ _
  obtain ⟨hD0, -⟩ := gp_den_bounds hδ0 hδ1 hΦ0 hΦ1 T
  have hD : 1 - Φz * (δ * sp) - (1 - Φz) * δ = 1 - δ + Φz * (δ * (1 - sp)) := by ring
  rw [hD] at hfoc
  have hDpos : 0 < 1 - δ + Φz * (δ * (1 - sp)) := by linarith
  have e : pplus / (1 - (q + q)) ^ 2 = pplus / (1 - (q + q)) / (1 - (q + q)) := by
    field_simp
  rw [e] at hfoc
  set y := pplus / (1 - (q + q))
  set D := 1 - δ + Φz * (δ * (1 - sp))
  have key : (1 - 3 * q) * (ε * (1 - (q + q)) * D) =
      δ * (1 - sp) * φz * y * ((1 - (q + q)) * q - 1 / 9) := by
    have hw : 1 - (q + q) ≠ 0 := hden.ne'
    have hD' : D ≠ 0 := hDpos.ne'
    have hε' : ε ≠ 0 := hε.ne'
    clear_value y D φz Φz sp
    generalize 1 - (q + q) = w at hfoc hw ⊢
    rw [hfoc]
    field_simp
  have h3 : (1 / 3 - q) * (3 * ε * D * (1 - (q + q))) =
      (1 / 3 - q) * (2 * (δ * (1 - sp)) * φz * y * (q - 1 / 6)) := by
    linear_combination key
  exact mul_left_cancel₀ (by linarith) h3

/-- `Φ` is monotone. -/
theorem gpPhi_mono {a b : ℝ} (h : a ≤ b) : gpPhi a ≤ gpPhi b := monotone_cdf _ h

/-- **The incentive constraint at `q^m = 1/4`, existence by the intermediate value theorem.**
With `s = δ(1 − δ^T)`, `D(w) = 1 − δ + Φ(w)s`, the constraint at `q^m` reads
`sφ(w)(1 + εw) = 9εD(w)`. If at some `z ≥ −1/ε` the left side is at least the right side, a
solution `w ∈ [−1/ε, z]` exists (at `w = −1/ε` the trigger price is `0` and the left side
vanishes). -/
theorem gp_gauss_ivt {ε δ z : ℝ} {T : ℕ∞} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hz : -1 / ε ≤ z)
    (hpos : 9 * ε * (1 - δ + gpPhi z * (δ * (1 - spPow δ T))) ≤
      δ * (1 - spPow δ T) * gaussianPDFReal 0 1 z * (1 + ε * z)) :
    ∃ w ∈ Icc (-1 / ε) z, δ * (1 - spPow δ T) * gaussianPDFReal 0 1 w * (1 + ε * w) =
      9 * ε * (1 - δ + gpPhi w * (δ * (1 - spPow δ T))) := by
  set s := δ * (1 - spPow δ T)
  set H : ℝ → ℝ := fun w => s * gaussianPDFReal 0 1 w * (1 + ε * w) -
    9 * ε * (1 - δ + gpPhi w * s) with hH
  have hc : Continuous H := by
    have h1 : Continuous gpPhi :=
      continuous_iff_continuousAt.2 fun x => (gpPhi_hasDerivAt x).continuousAt
    have h2 := gp_phi_continuous
    rw [hH]; fun_prop
  have hlo : H (-1 / ε) ≤ 0 := by
    have hΦ0 : 0 ≤ gpPhi (-1 / ε) := cdf_nonneg _ _
    have hΦ1 : gpPhi (-1 / ε) ≤ 1 := cdf_le_one _ _
    obtain ⟨hD0, -⟩ := gp_den_bounds hδ0 hδ1 hΦ0 hΦ1 T
    have e : 1 + ε * (-1 / ε) = 0 := by field_simp; ring
    simp only [hH, e, mul_zero, zero_sub]
    have : 0 ≤ 9 * ε * (1 - δ + gpPhi (-1 / ε) * s) := by
      apply mul_nonneg (by positivity); linarith
    linarith
  have hhi : 0 ≤ H z := by simp only [hH]; linarith
  obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc hz hc.continuousOn ⟨hlo, hhi⟩
  refine ⟨w, hw, ?_⟩
  simp only [hH] at hw0
  linarith

/-- **The monopoly-output point.** If `sφ(w)(1 + εw) = 9εD(w)`, then `q⁺ = q^m = 1/4` with
trigger price `p⁺ = (1 + εw)/2` (standardised trigger `w`) and punishment `T` is feasible for
the program of Exercise 6.9 (ii), with `V⁺ = Π(q^c)/(1 − δ) + (1/72)/(1 − δ + Φ(w)s)`. -/
theorem gp_gauss_qm_point {ε δ w : ℝ} {T : ℕ∞} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hw : δ * (1 - spPow δ T) * gaussianPDFReal 0 1 w * (1 + ε * w) =
      9 * ε * (1 - δ + gpPhi w * (δ * (1 - spPow δ T)))) :
    GpFeasible (gpGauss ε) (fun Q => 1 - Q) 0 (1 / 3) δ (1 / 4)
        ((1 + ε * w) * (1 - (1 / 4 + 1 / 4))) T ∧
      gpV (gpGauss ε) (fun Q => 1 - Q) 0 (1 / 3) δ (1 / 4) ((1 + ε * w) * (1 - (1 / 4 + 1 / 4))) T
        = 1 / 9 / (1 - δ) + 1 / 72 / (1 - δ + gpPhi w * (δ * (1 - spPow δ T))) := by
  have hz : (1 + ε * w - 1) / ε = w := by field_simp; ring
  constructor
  · apply gp_gauss_feasible hε hδ0 hδ1 (by norm_num) (by norm_num)
    rw [hz]
    linear_combination (-1 / 6) * hw
  · rw [gpV_eq _ _ _ _ _ _ hδ0 hδ1, gpValue, gpGauss_sym, gpGauss_sym, gpGauss_war hε]
    have hy : (1 + ε * w) * (1 - (1 / 4 + 1 / 4)) / (1 - (1 / 4 + 1 / 4)) = 1 + ε * w := by
      field_simp
    rw [hy, hz]
    norm_num

/-- **A feasible monopoly-output point with few wars.** For `εk ≤ 1/2` and
`ε ≤ δφ(k)/18`, there is a trigger price `p⁺` such that `(q^m, p⁺, ∞)` is feasible and
`V⁺ ≥ Π(q^c)/(1 − δ) + (1/72)/(1 − δ + Φ(−k)δ)`: the war probability on path is at most
`Φ(−k)`. -/
theorem gp_gauss_witness {ε δ k : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hεk : ε * k ≤ 1 / 2) (hsmall : ε ≤ δ * gaussianPDFReal 0 1 k / 18) :
    ∃ pplus, GpFeasible (gpGauss ε) (fun Q => 1 - Q) 0 (1 / 3) δ (1 / 4) pplus ⊤ ∧
      1 / 9 / (1 - δ) + 1 / 72 / (1 - δ + gpPhi (-k) * δ) ≤
        gpV (gpGauss ε) (fun Q => 1 - Q) 0 (1 / 3) δ (1 / 4) pplus ⊤ := by
  have hs : δ * (1 - spPow δ ⊤) = δ := by simp
  have hφ := gaussianPDFReal_pos 0 1 k one_ne_zero
  have hΦ0 : 0 ≤ gpPhi (-k) := cdf_nonneg _ _
  have hΦ1 : gpPhi (-k) ≤ 1 := cdf_le_one _ _
  have hzk : -1 / ε ≤ -k := by
    rw [div_le_iff₀ hε]; nlinarith
  obtain ⟨w, hw, hw0⟩ := gp_gauss_ivt (T := ⊤) hε hδ0.le hδ1 hzk (by
    rw [hs, gp_phi_neg]
    have h1 : 1 - δ + gpPhi (-k) * δ ≤ 1 := by nlinarith
    have h2 : δ * gaussianPDFReal 0 1 k * (1 / 2) ≤ δ * gaussianPDFReal 0 1 k * (1 + ε * -k) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith)
  obtain ⟨hf, hV⟩ := gp_gauss_qm_point hε hδ0.le hδ1 hw0
  refine ⟨_, hf, ?_⟩
  rw [hV, hs]
  have hΦw : gpPhi w ≤ gpPhi (-k) := gpPhi_mono hw.2
  have hΦw0 : 0 ≤ gpPhi w := cdf_nonneg _ _
  have hd : 0 < 1 - δ + gpPhi w * δ := by nlinarith
  have : 1 / 72 / (1 - δ + gpPhi (-k) * δ) ≤ 1 / 72 / (1 - δ + gpPhi w * δ) :=
    div_le_div_of_nonneg_left (by norm_num) hd (by nlinarith)
  linarith

/-- `V⁺ ≤ max(Π(q⁺), Π(q^c))/(1 − δ)` for every `(q⁺, p⁺, T)` under Gaussian noise. -/
theorem gp_gauss_vplus_le {ε δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (q pplus : ℝ)
    (T : ℕ∞) : gpV (gpGauss ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T ≤
      max ((1 - (q + q)) * q) (1 / 9) / (1 - δ) := by
  rw [gpV_eq _ _ _ _ _ _ hδ0 hδ1, gpValue, gpGauss_sym, gpGauss_sym,
    show (1 - (1 / 3 + 1 / 3)) * (1 / 3 : ℝ) = 1 / 9 by norm_num]
  have hα0 := cdf_nonneg (gpGauss ε) (pplus / (1 - (q + q)))
  have hα1 := cdf_le_one (gpGauss ε) (pplus / (1 - (q + q)))
  obtain ⟨hD0, -⟩ := gp_den_bounds hδ0 hδ1 hα0 hα1 T
  unfold spQWar
  set D := 1 - δ + cdf (gpGauss ε) (pplus / (1 - (q + q))) * (δ * (1 - spPow δ T))
  have hd : 0 < 1 - δ := by linarith
  have hDpos : 0 < D := by linarith
  rcases le_or_gt ((1 - (q + q)) * q) (1 / 9) with h | h
  · rw [max_eq_right h]
    have := div_nonpos_of_nonpos_of_nonneg (by linarith : (1 - (q + q)) * q - 1 / 9 ≤ 0)
      hDpos.le
    linarith
  · rw [max_eq_left h.le]
    have h1 : ((1 - (q + q)) * q - 1 / 9) / D ≤ ((1 - (q + q)) * q - 1 / 9) / (1 - δ) :=
      div_le_div_of_nonneg_left (by linarith) hd hD0
    have h2 : 1 / 9 / (1 - δ) + ((1 - (q + q)) * q - 1 / 9) / (1 - δ) =
        (1 - (q + q)) * q / (1 - δ) := by field_simp; ring
    linarith

/-- **The feasible locus through a monopoly-output point.** If `(q^m, p⁺, T)` is feasible with
standardised trigger `z` (`sφ(z)(1 + εz) = 9εD(z)`, `s = δ(1 − δ^T) > 0`), then some
feasible `(q', p', T)` has a strictly higher `V⁺`. Along the locus
`q(w) = (9 + v(w))/(6(3 + v(w)))`, `v(w) = sφ(w)(1 + εw)/(εD(w))`, the profit `Π(q(w))` is
flat at `w = z` (`Π'(q^m) = 0`) while the war probability `Φ(w)` has slope `φ(z) > 0`, so a
trigger slightly below `z` is better (`exercise_6_9_iii_local_left`). -/
theorem gp_gauss_locus {ε δ z : ℝ} {T : ℕ∞} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hspos : 0 < δ * (1 - spPow δ T))
    (h9 : δ * (1 - spPow δ T) * gaussianPDFReal 0 1 z * (1 + ε * z) =
      9 * ε * (1 - δ + gpPhi z * (δ * (1 - spPow δ T)))) :
    ∃ q' p', GpFeasible (gpGauss ε) (fun Q => 1 - Q) 0 (1 / 3) δ q' p' T ∧
      gpValue δ (1 / 9) (1 / 8) (gpPhi z) (δ * (1 - spPow δ T)) <
        gpV (gpGauss ε) (fun Q => 1 - Q) 0 (1 / 3) δ q' p' T := by
  set s := δ * (1 - spPow δ T) with hs
  have hφz := gaussianPDFReal_pos 0 1 z one_ne_zero
  set D : ℝ → ℝ := fun w => 1 - δ + gpPhi w * s with hDdef
  have hDp : ∀ w, 0 < D w := by
    intro w
    have h0 : 0 ≤ gpPhi w := cdf_nonneg _ _
    simp only [hDdef]; linarith [mul_nonneg h0 hspos.le]
  set v : ℝ → ℝ := fun w => s * gaussianPDFReal 0 1 w * (1 + ε * w) / (ε * D w) with hvdef
  have hvz : v z = 9 := by
    simp only [hvdef]
    rw [h9, div_eq_iff (mul_pos hε (hDp z)).ne']
    simp only [hDdef]; ring
  set Qf : ℝ → ℝ := fun w => (9 + v w) / (6 * (3 + v w)) with hQdef
  have hQz : Qf z = 1 / 4 := by simp only [hQdef]; rw [hvz]; norm_num
  have hφd : Differentiable ℝ (gaussianPDFReal 0 1) := by
    rw [gaussianPDFReal_def]; fun_prop
  have hΦd : Differentiable ℝ gpPhi := fun x => (gpPhi_hasDerivAt x).differentiableAt
  have hvd : DifferentiableAt ℝ v z := by
    have hn : DifferentiableAt ℝ (fun w => s * gaussianPDFReal 0 1 w * (1 + ε * w)) z := by
      have := hφd z; fun_prop
    have hdn : DifferentiableAt ℝ (fun w => ε * D w) z := by
      have := hΦd z; simp only [hDdef]; fun_prop
    exact hn.div hdn (mul_pos hε (hDp z)).ne'
  have hQd : DifferentiableAt ℝ Qf z := by
    have h3 : 6 * (3 + v z) ≠ 0 := by rw [hvz]; norm_num
    exact ((differentiableAt_const _).add hvd).div
      (((differentiableAt_const _).add hvd).const_mul 6) h3
  have hQ := hQd.hasDerivAt
  have hPi : HasDerivAt (fun w => (1 - (Qf w + Qf w)) * Qf w) 0 z := by
    have h := ((hQ.add hQ).const_sub 1).mul hQ
    convert h using 1
    simp only [Pi.add_apply, hQz]; ring
  have hgain : (1 : ℝ) / 9 < (1 - (Qf z + Qf z)) * Qf z := by rw [hQz]; norm_num
  have hloc := exercise_6_9_iii_local_left (b := 1 / 9) (δ := δ) hPi (gpPhi_hasDerivAt z)
    hφz hspos hgain (hDp z)
  have hv3 : ∀ᶠ w in 𝓝[<] z, 3 < v w :=
    nhdsWithin_le_nhds (hvd.continuousAt.eventually (lt_mem_nhds (by rw [hvz]; norm_num)))
  obtain ⟨w, hlt, hv3w⟩ := (hloc.and hv3).exists
  have hVd : v w * (ε * D w) = s * gaussianPDFReal 0 1 w * (1 + ε * w) := by
    simp only [hvdef]
    exact div_mul_cancel₀ _ (mul_pos hε (hDp w)).ne'
  have hqw' : Qf w = (9 + v w) / (6 * (3 + v w)) := rfl
  have hDw : D w = 1 - δ + gpPhi w * s := rfl
  rw [hQz] at hlt
  clear_value Qf v D
  set V := v w
  set qw := Qf w
  have h3V : 0 < 3 + V := by linarith
  have hq6w : 1 / 6 < qw := by rw [hqw', lt_div_iff₀ (by positivity)]; linarith
  have hq3w : qw < 1 / 3 := by rw [hqw', div_lt_iff₀ (by positivity)]; linarith
  have hzw : (1 + ε * w - 1) / ε = w := by field_simp; ring
  refine ⟨qw, (1 + ε * w) * (1 - (qw + qw)), ?_, ?_⟩
  · apply gp_gauss_feasible hε hδ0 hδ1 hq6w hq3w
    rw [hzw, ← hs, ← hDw]
    have e : 2 * s * gaussianPDFReal 0 1 w * (1 + ε * w) * (qw - 1 / 6) =
        2 * (V * (ε * D w)) * (qw - 1 / 6) := by rw [hVd]; ring
    rw [e, hqw']
    have hV3 : (3 + V) ≠ 0 := h3V.ne'
    field_simp
    ring
  · have hden' : 0 < 1 - (qw + qw) := by linarith
    have hyw : (1 + ε * w) * (1 - (qw + qw)) / (1 - (qw + qw)) = 1 + ε * w := by
      rw [mul_div_assoc, div_self hden'.ne', mul_one]
    rw [gpV_eq _ _ _ _ _ _ hδ0 hδ1, gpGauss_sym, gpGauss_sym, gpGauss_war hε, hyw, hzw, ← hs,
      show (1 - (1 / 3 + 1 / 3)) * (1 / 3 : ℝ) = 1 / 9 by norm_num]
    convert hlt using 2
    norm_num

/-- **Exercise 6.9 (iii), "`q⁺ > q^m`" (Tirole, p. 264), holds under Gaussian noise.** With
`θ = 1 + εη`, `η ∼ N(0, 1)`, `P(Q) = 1 − Q`, `c = 0` (`q^m = 1/4`), `0 < δ < 1` and
`ε ≤ δφ(0)/18`, every solution `(q⁺, p⁺, T)` of the program of Exercise 6.9 (ii) has
`q⁺ > q^m`. Proof: an optimum beats Cournot (`gp_gauss_witness`), so `1/6 < q⁺ < 1/3`.
Below `q^m` the required marginal war probability is larger, and the
intermediate-value theorem gives a feasible `(q^m, p', T)` with fewer wars and higher `V⁺`.
At `q^m` the feasible locus parametrised by the standardised trigger `w`,
`q(w) = (9 + v(w))/(6(3 + v(w)))` with `v = sφ(w)(1 + εw)/(εD(w))`, has `Π(q(w))` flat at
`q^m` while the war probability `Φ(w)` has slope `φ > 0`, so lowering `w` slightly is a strict
improvement (`exercise_6_9_iii_local_left`). The existence of an optimum is not claimed. -/
theorem exercise_6_9_iii_gauss_gt {ε δ q pplus : ℝ} {T : ℕ∞} (hε : 0 < ε) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hsmall : ε ≤ δ * gaussianPDFReal 0 1 0 / 18)
    (hopt : IsGpOptimal (gpGauss ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T) : 1 / 4 < q := by
  obtain ⟨hf, hbest⟩ := hopt
  have h19 : (1 - (1 / 3 + 1 / 3)) * (1 / 3 : ℝ) = 1 / 9 := by norm_num
  -- an optimum beats the Cournot value
  obtain ⟨pw, hfw, hVw⟩ := gp_gauss_witness (k := 0) hε hδ0 hδ1 (by simp) hsmall
  have hL : 1 / 9 / (1 - δ) < 1 / 9 / (1 - δ) + 1 / 72 / (1 - δ + gpPhi (-0) * δ) := by
    have h0 : 0 ≤ gpPhi (-0) := cdf_nonneg _ _
    have : 0 < 1 - δ + gpPhi (-0) * δ := by linarith [mul_nonneg h0 hδ0.le]
    linarith [div_pos (by norm_num : (0 : ℝ) < 1 / 72) this]
  have hV : 1 / 9 / (1 - δ) < gpV (gpGauss ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T :=
    lt_of_lt_of_le hL (hVw.trans (hbest _ _ _ hfw))
  have hmax := gp_gauss_vplus_le (ε := ε) hδ0.le hδ1 q pplus T
  have hd : 0 < 1 - δ := by linarith
  have hPq : 1 / 9 < (1 - (q + q)) * q := by
    by_contra h
    rw [max_eq_right (not_lt.1 h)] at hmax
    linarith
  have hprod : 0 < (1 / 3 - q) * (q - 1 / 6) := by
    have : (1 - (q + q)) * q - 1 / 9 = 2 * ((1 / 3 - q) * (q - 1 / 6)) := by ring
    linarith
  have hq6 : 1 / 6 < q := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hq3 : q < 1 / 3 := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hfoc := gp_gauss_foc hε hq6 hq3 hδ0.le hδ1 hf
  have hden : 0 < 1 - (q + q) := by linarith
  set y := pplus / (1 - (q + q)) with hy
  set z := (y - 1) / ε with hz
  set s := δ * (1 - spPow δ T) with hs
  have hs0 : 0 ≤ s := mul_nonneg hδ0.le (by linarith [spPow_le_one hδ0.le hδ1.le T])
  have hφz := gaussianPDFReal_pos 0 1 z one_ne_zero
  have hΦz0 : 0 ≤ gpPhi z := cdf_nonneg _ _
  have hΦz1 : gpPhi z ≤ 1 := cdf_le_one _ _
  obtain ⟨hDz, -⟩ := gp_den_bounds hδ0.le hδ1 hΦz0 hΦz1 T
  rw [← hs] at hDz
  have hDpos : 0 < 1 - δ + gpPhi z * s := by linarith
  have hwar : spQWar (gpGauss ε) (fun Q => 1 - Q) pplus q q = gpPhi z := gpGauss_war hε _ _ _
  have hVopt : gpV (gpGauss ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T =
      gpValue δ (1 / 9) ((1 - (q + q)) * q) (gpPhi z) s := by
    rw [gpV_eq _ _ _ _ _ _ hδ0.le hδ1, gpGauss_sym, gpGauss_sym, h19, hwar]
  have h1εz : 1 + ε * z = y := by rw [hz]; field_simp; ring
  rcases lt_trichotomy q (1 / 4) with hlt | heq | hgt
  · -- below `q^m`: move to `q^m` with no more wars
    exfalso
    have hrhs : 0 < 2 * s * gaussianPDFReal 0 1 z * y * (q - 1 / 6) := by
      rw [← hfoc]; positivity
    have hsφy : 0 < s * gaussianPDFReal 0 1 z * y := by
      have e : 2 * s * gaussianPDFReal 0 1 z * y * (q - 1 / 6) =
          (s * gaussianPDFReal 0 1 z * y) * (2 * (q - 1 / 6)) := by ring
      rw [e] at hrhs
      exact (pos_iff_pos_of_mul_pos hrhs).2 (by linarith)
    have hypos : 0 < y := by
      by_contra h
      have : s * gaussianPDFReal 0 1 z * y ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs0 hφz.le) (not_lt.1 h)
      linarith
    have hzlo : -1 / ε ≤ z := by
      rw [hz]; exact div_le_div_of_nonneg_right (by linarith) hε.le
    have hneed : 9 * ε * (1 - δ + gpPhi z * s) ≤ s * gaussianPDFReal 0 1 z * (1 + ε * z) := by
      rw [h1εz]
      have hk : 0 < q - 1 / 6 := by linarith
      have h1 : 9 * ε * (1 - δ + gpPhi z * s) * (2 * (q - 1 / 6)) ≤
          3 * ε * (1 - δ + gpPhi z * s) * (1 - (q + q)) := by
        have : 0 ≤ ε * (1 - δ + gpPhi z * s) := by positivity
        nlinarith
      have h2 : 3 * ε * (1 - δ + gpPhi z * s) * (1 - (q + q)) =
          (s * gaussianPDFReal 0 1 z * y) * (2 * (q - 1 / 6)) := by rw [hfoc]; ring
      rw [h2] at h1
      exact le_of_mul_le_mul_right h1 (by linarith)
    obtain ⟨w, hw, hw0⟩ := gp_gauss_ivt hε hδ0.le hδ1 hzlo hneed
    obtain ⟨hf', hV'⟩ := gp_gauss_qm_point hε hδ0.le hδ1 hw0
    have hle := hbest _ _ _ hf'
    rw [hV', hVopt, gpValue, ← hs] at hle
    have hΦw : gpPhi w ≤ gpPhi z := gpPhi_mono hw.2
    have hΦw0 : 0 ≤ gpPhi w := cdf_nonneg _ _
    have hDw : 0 < 1 - δ + gpPhi w * s := by linarith [mul_nonneg hΦw0 hs0]
    have hDle : 1 - δ + gpPhi w * s ≤ 1 - δ + gpPhi z * s := by
      linarith [mul_le_mul_of_nonneg_right hΦw hs0]
    have hgap : (1 - (q + q)) * q - 1 / 9 < 1 / 72 := by
      have h1 := sq_pos_of_pos (sub_pos.2 hlt)
      have h2 : (1 / 8 : ℝ) - (1 - (q + q)) * q = 2 * (1 / 4 - q) ^ 2 := by ring
      linarith
    have k1 : ((1 - (q + q)) * q - 1 / 9) / (1 - δ + gpPhi z * s) <
        1 / 72 / (1 - δ + gpPhi z * s) := div_lt_div_of_pos_right hgap hDpos
    have k2 : 1 / 72 / (1 - δ + gpPhi z * s) ≤ 1 / 72 / (1 - δ + gpPhi w * s) :=
      div_le_div_of_nonneg_left (by norm_num) hDw hDle
    linarith
  · -- at `q^m`: move along the feasible locus in the trigger
    exfalso
    have h9 : s * gaussianPDFReal 0 1 z * (1 + ε * z) = 9 * ε * (1 - δ + gpPhi z * s) := by
      rw [h1εz]; rw [heq] at hfoc; linear_combination (-6) * hfoc
    have hspos : 0 < s := by
      rcases hs0.lt_or_eq with h | h
      · exact h
      · exfalso
        have hp : 0 < 9 * ε * (1 - δ + gpPhi z * s) := mul_pos (mul_pos (by norm_num) hε) hDpos
        rw [← h9, ← h] at hp
        simp at hp
    obtain ⟨q', p', hf', hlt⟩ := gp_gauss_locus hε hδ0.le hδ1 (hs ▸ hspos) (hs ▸ h9)
    have hle := hbest _ _ _ hf'
    rw [hVopt, heq] at hle
    rw [← hs] at hlt
    norm_num at hle hlt
    linarith
  · exact hgt

/-- **Exercise 6.9 (iii), "`q⁺ → q^m` as the noise vanishes" (Tirole, p. 264), holds under
Gaussian noise.** Let `ε → 0` along any filter, and let `(q⁺, p⁺, T)` come within `η → 0` of
the supremum of the program of Exercise 6.9 (ii) at noise `ε` (every feasible point gives at
most `V⁺ + η`). Then `V⁺ → Π(q^m)/(1 − δ) = 1/(8(1 − δ))` (full monopoly profit, no wars in
the limit) and `q⁺ → q^m = 1/4`. The trigger can sit far in the lower tail
(`Φ(z) ≤ Φ(−k)` for any fixed `k` once `ε` is small, `gp_gauss_witness`), where the density,
unlike the uniform density, is small. -/
theorem exercise_6_9_iii_gauss_limit {ι : Type*} {l : Filter ι} {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (ε q pplus η : ι → ℝ) (T : ι → ℕ∞) (hε : ∀ᶠ i in l, 0 < ε i)
    (hlim : Tendsto ε l (𝓝 0)) (hη : Tendsto η l (𝓝 0))
    (hnear : ∀ᶠ i in l, ∀ q' p' T',
      GpFeasible (gpGauss (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ q' p' T' →
      gpV (gpGauss (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ q' p' T' ≤
        gpV (gpGauss (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i) + η i) :
    Tendsto (fun i => gpV (gpGauss (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i)) l
        (𝓝 (1 / 8 / (1 - δ))) ∧ Tendsto q l (𝓝 (1 / 4)) := by
  set Vf := fun i => gpV (gpGauss (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i)
    with hVf
  have hd : 0 < 1 - δ := by linarith
  have hmax : ∀ i, Vf i ≤ max ((1 - (q i + q i)) * q i) (1 / 9) / (1 - δ) := fun i =>
    gp_gauss_vplus_le hδ0.le hδ1 (q i) (pplus i) (T i)
  have hup : ∀ i, Vf i ≤ 1 / 8 / (1 - δ) := by
    intro i
    have h1 : max ((1 - (q i + q i)) * q i) (1 / 9) ≤ 1 / 8 :=
      max_le (by nlinarith [sq_nonneg (q i - 1 / 4)]) (by norm_num)
    exact (hmax i).trans (div_le_div_of_nonneg_right h1 hd.le)
  have hLk : Tendsto (fun k : ℝ => 1 / 9 / (1 - δ) + 1 / 72 / (1 - δ + gpPhi (-k) * δ)) atTop
      (𝓝 (1 / 8 / (1 - δ))) := by
    have h1 : Tendsto (fun k : ℝ => gpPhi (-k)) atTop (𝓝 0) :=
      (ProbabilityTheory.tendsto_cdf_atBot (μ := gaussianReal 0 1)).comp
        tendsto_neg_atTop_atBot
    have h2 : Tendsto (fun k : ℝ => 1 - δ + gpPhi (-k) * δ) atTop (𝓝 (1 - δ + 0 * δ)) :=
      tendsto_const_nhds.add (h1.mul_const δ)
    have h3 := (tendsto_const_nhds (x := (1 / 72 : ℝ))).div h2 (by simp; linarith)
    have h4 := h3.const_add (1 / 9 / (1 - δ))
    convert h4 using 2
    field_simp; ring
  have hlow : ∀ a < 1 / 8 / (1 - δ), ∀ᶠ i in l, a < Vf i := by
    intro a ha
    obtain ⟨k, hk⟩ := (hLk.eventually (lt_mem_nhds ha)).exists
    have hφk := gaussianPDFReal_pos 0 1 k one_ne_zero
    have hgap : 0 < 1 / 9 / (1 - δ) + 1 / 72 / (1 - δ + gpPhi (-k) * δ) - a := by linarith
    have e1 : ∀ᶠ i in l, ε i * k < 1 / 2 := by
      have := hlim.mul_const k
      rw [zero_mul] at this
      exact this.eventually (gt_mem_nhds (by norm_num))
    have e2 : ∀ᶠ i in l, ε i < δ * gaussianPDFReal 0 1 k / 18 :=
      hlim.eventually (gt_mem_nhds (by positivity))
    have e3 := hη.eventually (gt_mem_nhds hgap)
    filter_upwards [hε, e1, e2, e3, hnear] with i h1 h2 h3 h4 h5
    obtain ⟨pw, hfw, hVw⟩ := gp_gauss_witness h1 hδ0 hδ1 h2.le h3.le
    have := h5 _ _ _ hfw
    simp only [hVf]
    linarith
  have hV : Tendsto Vf l (𝓝 (1 / 8 / (1 - δ))) :=
    tendsto_order.2 ⟨hlow, fun b hb => Eventually.of_forall fun i => lt_of_le_of_lt (hup i) hb⟩
  refine ⟨hV, ?_⟩
  -- `Π(q⁺) ≥ (1 − δ)V⁺ → Π(q^m)`, and `Π(q^m) − Π(q) = 2(q − q^m)²`
  have h98 : 1 / 9 / (1 - δ) < 1 / 8 / (1 - δ) := div_lt_div_of_pos_right (by norm_num) hd
  have hbig := hlow _ h98
  set g := fun i => (1 / 8 - (1 - δ) * Vf i) / 2 with hg
  have hgt : Tendsto g l (𝓝 0) := by
    have := ((tendsto_const_nhds (x := (1 / 8 : ℝ))).sub (hV.const_mul (1 - δ))).div_const 2
    convert this using 2
    field_simp; ring
  have hsq : ∀ᶠ i in l, (q i - 1 / 4) ^ 2 ≤ g i := by
    filter_upwards [hbig] with i hi
    have hPq2 : (1 - δ) * Vf i ≤ (1 - (q i + q i)) * q i := by
      rcases le_or_gt ((1 - (q i + q i)) * q i) (1 / 9) with h | h
      · have := hmax i
        rw [max_eq_right h] at this
        linarith
      · have := hmax i
        rw [max_eq_left h.le, le_div_iff₀ hd] at this
        linarith
    simp only [hg]
    nlinarith
  have habs : Tendsto (fun i => |q i - 1 / 4|) l (𝓝 0) := by
    have hs : Tendsto (fun i => Real.sqrt (g i)) l (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hgt
      rw [Real.sqrt_zero] at this
      exact this
    refine squeeze_zero' (Eventually.of_forall fun i => abs_nonneg _) ?_ hs
    filter_upwards [hsq] with i hi
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hi
  have h0 : Tendsto (fun i => q i - 1 / 4) l (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).2 habs
  have := h0.add_const (1 / 4)
  simpa using this

/-- **Exercise 6.9 (iii), the vanishing-noise limit of the optimum (Gaussian noise).** If
`(q⁺(ε), p⁺(ε), T(ε))` solves the program of Exercise 6.9 (ii) at noise `ε` and `ε → 0`, then
`V⁺(ε) → Π(q^m)/(1 − δ)` and `q⁺(ε) → q^m = 1/4`, with `q⁺(ε) > q^m` once
`ε ≤ δφ(0)/18` (`exercise_6_9_iii_gauss_gt`): Tirole's claims hold in this family. -/
theorem exercise_6_9_iii_gauss_limit_optimal {ι : Type*} {l : Filter ι} {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (ε q pplus : ι → ℝ) (T : ι → ℕ∞) (hε : ∀ᶠ i in l, 0 < ε i)
    (hlim : Tendsto ε l (𝓝 0))
    (hopt : ∀ᶠ i in l, IsGpOptimal (gpGauss (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i)
      (T i)) :
    Tendsto (fun i => gpV (gpGauss (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i)) l
        (𝓝 (1 / 8 / (1 - δ))) ∧ Tendsto q l (𝓝 (1 / 4)) ∧ ∀ᶠ i in l, 1 / 4 < q i := by
  have hnear : ∀ᶠ i in l, ∀ q' p' T', GpFeasible (gpGauss (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ
      q' p' T' → gpV (gpGauss (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ q' p' T' ≤
        gpV (gpGauss (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i) + 0 := by
    filter_upwards [hopt] with i hi q' p' T' hf
    rw [add_zero]; exact hi.2 _ _ _ hf
  obtain ⟨h1, h2⟩ := exercise_6_9_iii_gauss_limit hδ0 hδ1 ε q pplus (fun _ => 0) T hε hlim
    tendsto_const_nhds hnear
  refine ⟨h1, h2, ?_⟩
  have hφ := gaussianPDFReal_pos 0 1 0 one_ne_zero
  filter_upwards [hε, hopt, hlim.eventually (gt_mem_nhds (by positivity :
    (0 : ℝ) < δ * gaussianPDFReal 0 1 0 / 18))] with i h1 h2 h3
  exact exercise_6_9_iii_gauss_gt h1 hδ0 hδ1 h3.le h2

end TIO.DynamicPriceCompetition

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Green-Porter quantity collusion with full-support noise: the general class, existence of an
optimum (Tirole, Exercise 6.9 (iii), p. 264)

The proofs of `GreenPorterGaussian` use only the following properties of the noise `η`, which
define the class `IsGpNoise ν φ`: `ν` is a probability law with finite mean `0`; its c.d.f.
`F_η` has derivative `φ` everywhere; `φ` is differentiable and positive everywhere. The law of
`θ = 1 + εη` is `gpNoise ν ε`, with c.d.f. `F_η((y − 1)/ε)` and mean `1`. `P(Q) = 1 − Q`,
`c = 0`, so `q^m = 1/4` and `q^c = 1/3`.

**Claims (a) and (b) in the class.** For `ε ≤ δφ(0)/18` every optimum of the program of
Exercise 6.9 (ii) has `q⁺ > q^m` (`exercise_6_9_iii_fullsupport_gt`). As `ε → 0`, every
near-optimal sequence has `V⁺ → Π(q^m)/(1 − δ)` and `q⁺ → q^m`
(`exercise_6_9_iii_fullsupport_limit`, `_limit_optimal`). The building blocks are the
constraint (`gp_noise_feasible`, `gp_noise_foc`), the intermediate value theorem at `q^m`
(`gp_noise_ivt`, `gp_noise_qm_point`, `gp_noise_witness`), the bound
`V⁺ ≤ max(Π, Π(q^c))/(1 − δ)` (`gp_noise_vplus_le`) and the feasible locus (`gp_noise_locus`).

**Existence.** With the extra tail condition `zφ(z) → 0` as `z → ∞`, an optimum exists
(`exercise_6_9_iii_fullsupport_exists`, with `_exists_gt`). Every collusive feasible point is a
point `(s, z)` of the locus, `s = δ(1 − δ^T)`, `u(s, z) > 3` (`gpU`), with
`V⁺ = Π(q^c)/(1 − δ) + W(s, z)` (`gpW`, `gp_noise_on_locus`, `gp_noise_locus_point`). The set
of values of `s` is compact. The tail condition confines `u > 3` to a compact range of
triggers, so the continuous `W` attains its maximum.

**Instances.** The standard normal is in the class (`gp_gauss_isGpNoise`) and satisfies the tail
condition (`gp_gauss_tail`), so the Gaussian program has an optimum and every optimum has
`q⁺ > q^m` (`exercise_6_9_iii_gauss_exists`); `gpGauss_eq` identifies the two constructions.
Uniform noise is not in the class (`gp_unif_not_fullsupport`): its c.d.f. vanishes at the
bottom of the support, where its density jumps from `0` to `1/(2ε)`.
-/

namespace TIO.DynamicPriceCompetition

open MeasureTheory Set Filter Topology ProbabilityTheory

/-- The class of full-support noises `η` used for Exercise 6.9 (iii): a probability law `ν` on
`ℝ` with finite mean `0`, whose c.d.f. has derivative `φ` everywhere (a density), with `φ`
differentiable and positive everywhere. -/
structure IsGpNoise (ν : Measure ℝ) (φ : ℝ → ℝ) : Prop where
  /-- `ν` is a probability law. -/
  prob : IsProbabilityMeasure ν
  /-- `η` is integrable. -/
  integrable : Integrable (fun x : ℝ => x) ν
  /-- `E[η] = 0`. -/
  mean : ∫ x, x ∂ν = 0
  /-- The c.d.f. has derivative `φ` everywhere. -/
  deriv : ∀ z, HasDerivAt (cdf ν) (φ z) z
  /-- The density is differentiable. -/
  diff : Differentiable ℝ φ
  /-- The density is positive everywhere (full support). -/
  pos : ∀ z, 0 < φ z

/-- The law of `θ = 1 + εη`, `η ∼ ν`. -/
noncomputable def gpNoise (ν : Measure ℝ) (ε : ℝ) : Measure ℝ :=
  ν.map (fun η => 1 + ε * η)

/-- `θ = 1 + εη` is a probability law. -/
theorem gpNoise_isProb {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ) (ε : ℝ) :
    IsProbabilityMeasure (gpNoise ν ε) := by
  have := hν.prob
  unfold gpNoise; infer_instance

/-- The c.d.f. of `θ = 1 + εη`: `F_ε(y) = F_η((y − 1)/ε)`. -/
theorem gpNoise_cdf {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ) {ε : ℝ} (hε : 0 < ε)
    (y : ℝ) : cdf (gpNoise ν ε) y = cdf ν ((y - 1) / ε) := by
  have := gpNoise_isProb hν ε
  have := hν.prob
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def, gpNoise,
    Measure.map_apply (by fun_prop) measurableSet_Iic]
  congr 2
  ext x
  simp only [mem_preimage, mem_Iic]
  rw [le_div_iff₀ hε]
  constructor <;> intro h <;> linarith

/-- `θ` is integrable. -/
theorem gpNoise_integrable {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ) (ε : ℝ) :
    Integrable (fun θ : ℝ => θ) (gpNoise ν ε) := by
  have := hν.prob
  rw [gpNoise, integrable_map_measure (by fun_prop) (by fun_prop)]
  exact (integrable_const 1).add (hν.integrable.const_mul ε)

/-- `E[θ] = 1`. -/
theorem gpNoise_mean {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ) (ε : ℝ) :
    ∫ θ, θ ∂(gpNoise ν ε) = 1 := by
  have := hν.prob
  rw [gpNoise, integral_map (by fun_prop) (by fun_prop),
    integral_add (integrable_const 1) (hν.integrable.const_mul ε), integral_const_mul,
    hν.mean]
  simp

/-- Profits under full-support noise, `P(Q) = 1 − Q`, `c = 0`: `Πⁱ(qᵢ, qⱼ) = (1 − qᵢ − qⱼ)qᵢ`. -/
theorem gpNoise_profit {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    (ε qi qj : ℝ) :
    spQProfit (gpNoise ν ε) (fun Q => 1 - Q) 0 qi qj = (1 - (qi + qj)) * qi := by
  have := gpNoise_isProb hν ε
  rw [spQProfit_eq _ (gpNoise_integrable hν ε), gpNoise_mean hν ε]
  ring

/-- `Π(q) = (1 − 2q)q` under full-support noise. -/
theorem gpNoise_sym {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    (ε q : ℝ) :
    spQSym (gpNoise ν ε) (fun Q => 1 - Q) 0 q = (1 - (q + q)) * q :=
  gpNoise_profit hν ε q q

/-- The war probability under full-support noise: `α(qᵢ, qⱼ) = Φ((p⁺/(1 − qᵢ − qⱼ) − 1)/ε)`. -/
theorem gpNoise_war {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    {ε : ℝ} (hε : 0 < ε) (pplus qi qj : ℝ) :
    spQWar (gpNoise ν ε) (fun Q => 1 - Q) pplus qi qj =
      cdf ν ((pplus / (1 - (qi + qj)) - 1) / ε) := by
  unfold spQWar
  rw [gpNoise_cdf hν hε]

/-- The marginal war probability under full-support noise (`2q < 1`):
`∂α/∂qᵢ(q, q) = φ(z) · (p⁺/(1 − 2q)²)/ε`, `z = (p⁺/(1 − 2q) − 1)/ε`. -/
theorem gpNoise_dwar {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    {ε : ℝ} (hε : 0 < ε) (pplus q : ℝ) (hq : q + q < 1) :
    HasDerivAt (fun x => spQWar (gpNoise ν ε) (fun Q => 1 - Q) pplus x q)
      (φ ((pplus / (1 - (q + q)) - 1) / ε) *
        (pplus / (1 - (q + q)) ^ 2 / ε)) q := by
  simp only [gpNoise_war hν hε]
  have h := ((gp_ratio_deriv pplus q hq).sub_const 1).div_const ε
  exact (hν.deriv _).comp q h

/-- The own marginal profit `1 − 3q` under full-support noise. -/
theorem gpNoise_dprof {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    (ε q : ℝ) :
    HasDerivAt (fun x => spQProfit (gpNoise ν ε) (fun Q => 1 - Q) 0 x q) (1 - 3 * q) q := by
  have h : (fun x => spQProfit (gpNoise ν ε) (fun Q => 1 - Q) 0 x q) =
      fun x => (1 - (x + q)) * x := funext fun x => gpNoise_profit hν ε x q
  rw [h]
  have h1 : HasDerivAt (fun x : ℝ => 1 - (x + q)) (-1) q := by
    simpa using ((hasDerivAt_id q).add_const q).const_sub 1
  convert h1.mul (hasDerivAt_id' q) using 1
  ring

/-- **The incentive constraint under full-support noise, sufficiency.** For `1/6 < q < 1/3`, a
trigger ratio `y` (`p⁺ = y(1 − 2q)`, standardised trigger `z = (y − 1)/ε`), `T`, and
`s = δ(1 − δ^T)`, `D = 1 − δ + Φ(z)s`: if `3εD(1 − 2q) = 2sφ(z)y(q − 1/6)` then
`(q, p⁺, T)` is feasible for the program of Exercise 6.9 (ii). -/
theorem gp_noise_feasible {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    {ε δ q y : ℝ} {T : ℕ∞} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hq6 : 1 / 6 < q) (hq3 : q < 1 / 3)
    (hfoc : 3 * ε * (1 - δ + cdf ν ((y - 1) / ε) * (δ * (1 - spPow δ T))) * (1 - (q + q)) =
      2 * (δ * (1 - spPow δ T)) * φ ((y - 1) / ε) * y * (q - 1 / 6)) :
    GpFeasible (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ q (y * (1 - (q + q))) T := by
  have hden : 0 < 1 - (q + q) := by linarith
  have hy : y * (1 - (q + q)) / (1 - (q + q)) = y := by
    rw [mul_div_assoc, div_self hden.ne', mul_one]
  have hW := gpNoise_dwar hν hε (y * (1 - (q + q))) q (by linarith)
  rw [hy] at hW
  refine ⟨1 - 3 * q, _, gpNoise_dprof hν ε q, hW, ?_⟩
  rw [gpNoise_sym hν, gpNoise_sym hν, gpNoise_war hν hε, hy,
    show (1 - (1 / 3 + 1 / 3)) * (1 / 3 : ℝ) = 1 / 9 by norm_num]
  set Φz := cdf ν ((y - 1) / ε)
  set φz := φ ((y - 1) / ε)
  set sp := spPow δ T
  have hD : 1 - Φz * (δ * sp) - (1 - Φz) * δ = 1 - δ + Φz * (δ * (1 - sp)) := by ring
  rw [hD]
  have hΦ0 : 0 ≤ Φz := cdf_nonneg _ _
  have hΦ1 : Φz ≤ 1 := cdf_le_one _ _
  obtain ⟨hD0, -⟩ := gp_den_bounds hδ0 hδ1 hΦ0 hΦ1 T
  have hDpos : 0 < 1 - δ + Φz * (δ * (1 - sp)) := by linarith
  set D := 1 - δ + Φz * (δ * (1 - sp))
  have e : y * (1 - (q + q)) / (1 - (q + q)) ^ 2 = y / (1 - (q + q)) := by
    field_simp
  rw [e]
  symm
  calc δ * (φz * (y / (1 - (q + q)) / ε)) * (((1 - (q + q)) * q - 1 / 9) / D) * (1 - sp)
      = (1 / 3 - q) * (2 * (δ * (1 - sp)) * φz * y * (q - 1 / 6)) /
          (ε * (1 - (q + q)) * D) := by field_simp; ring
    _ = (1 / 3 - q) * (3 * ε * D * (1 - (q + q))) / (ε * (1 - (q + q)) * D) := by rw [← hfoc]
    _ = (1 / 3 - q) * 3 * ((ε * (1 - (q + q)) * D) / (ε * (1 - (q + q)) * D)) := by ring
    _ = 1 - 3 * q := by rw [div_self (mul_pos (mul_pos hε hden) hDpos).ne']; ring

/-- **The incentive constraint under full-support noise, necessity.** If `(q, p⁺, T)` is feasible
and `1/6 < q < 1/3`, then with `y = p⁺/(1 − 2q)`, `z = (y − 1)/ε`:
`3εD(1 − 2q) = 2sφ(z)y(q − 1/6)`. -/
theorem gp_noise_foc {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    {ε δ q pplus : ℝ} {T : ℕ∞} (hε : 0 < ε) (hq6 : 1 / 6 < q)
    (hq3 : q < 1 / 3) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hf : GpFeasible (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T) :
    3 * ε * (1 - δ + cdf ν ((pplus / (1 - (q + q)) - 1) / ε) * (δ * (1 - spPow δ T))) *
        (1 - (q + q)) =
      2 * (δ * (1 - spPow δ T)) * φ ((pplus / (1 - (q + q)) - 1) / ε) *
        (pplus / (1 - (q + q))) * (q - 1 / 6) := by
  obtain ⟨dProf, dWar, hP, hW, hfoc⟩ := hf
  have hden : 0 < 1 - (q + q) := by linarith
  have hdp : dProf = 1 - 3 * q := hP.unique (gpNoise_dprof hν ε q)
  have hdw := hW.unique (gpNoise_dwar hν hε pplus q (by linarith))
  rw [hdp, hdw, gpNoise_sym hν, gpNoise_sym hν, gpNoise_war hν hε,
    show (1 - (1 / 3 + 1 / 3)) * (1 / 3 : ℝ) = 1 / 9 by norm_num] at hfoc
  set Φz := cdf ν ((pplus / (1 - (q + q)) - 1) / ε)
  set φz := φ ((pplus / (1 - (q + q)) - 1) / ε)
  set sp := spPow δ T
  have hΦ0 : 0 ≤ Φz := cdf_nonneg _ _
  have hΦ1 : Φz ≤ 1 := cdf_le_one _ _
  obtain ⟨hD0, -⟩ := gp_den_bounds hδ0 hδ1 hΦ0 hΦ1 T
  have hD : 1 - Φz * (δ * sp) - (1 - Φz) * δ = 1 - δ + Φz * (δ * (1 - sp)) := by ring
  rw [hD] at hfoc
  have hDpos : 0 < 1 - δ + Φz * (δ * (1 - sp)) := by linarith
  have e : pplus / (1 - (q + q)) ^ 2 = pplus / (1 - (q + q)) / (1 - (q + q)) := by
    field_simp
  rw [e] at hfoc
  set y := pplus / (1 - (q + q))
  set D := 1 - δ + Φz * (δ * (1 - sp))
  have key : (1 - 3 * q) * (ε * (1 - (q + q)) * D) =
      δ * (1 - sp) * φz * y * ((1 - (q + q)) * q - 1 / 9) := by
    have hw : 1 - (q + q) ≠ 0 := hden.ne'
    have hD' : D ≠ 0 := hDpos.ne'
    have hε' : ε ≠ 0 := hε.ne'
    clear_value y D φz Φz sp
    generalize 1 - (q + q) = w at hfoc hw ⊢
    rw [hfoc]
    field_simp
  have h3 : (1 / 3 - q) * (3 * ε * D * (1 - (q + q))) =
      (1 / 3 - q) * (2 * (δ * (1 - sp)) * φz * y * (q - 1 / 6)) := by
    linear_combination key
  exact mul_left_cancel₀ (by linarith) h3

/-- **The incentive constraint at `q^m = 1/4`, existence by the intermediate value theorem.**
With `s = δ(1 − δ^T)`, `D(w) = 1 − δ + Φ(w)s`, the constraint at `q^m` reads
`sφ(w)(1 + εw) = 9εD(w)`. If at some `z ≥ −1/ε` the left side is at least the right side, a
solution `w ∈ [−1/ε, z]` exists (at `w = −1/ε` the trigger price is `0` and the left side
vanishes). -/
theorem gp_noise_ivt {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    {ε δ z : ℝ} {T : ℕ∞} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hz : -1 / ε ≤ z)
    (hpos : 9 * ε * (1 - δ + cdf ν z * (δ * (1 - spPow δ T))) ≤
      δ * (1 - spPow δ T) * φ z * (1 + ε * z)) :
    ∃ w ∈ Icc (-1 / ε) z, δ * (1 - spPow δ T) * φ w * (1 + ε * w) =
      9 * ε * (1 - δ + cdf ν w * (δ * (1 - spPow δ T))) := by
  set s := δ * (1 - spPow δ T)
  set H : ℝ → ℝ := fun w => s * φ w * (1 + ε * w) -
    9 * ε * (1 - δ + cdf ν w * s) with hH
  have hc : Continuous H := by
    have h1 : Continuous (fun x => cdf ν x) :=
      continuous_iff_continuousAt.2 fun x => (hν.deriv x).continuousAt
    have h2 : Continuous φ := hν.diff.continuous
    rw [hH]; fun_prop
  have hlo : H (-1 / ε) ≤ 0 := by
    have hΦ0 : 0 ≤ cdf ν (-1 / ε) := cdf_nonneg _ _
    have hΦ1 : cdf ν (-1 / ε) ≤ 1 := cdf_le_one _ _
    obtain ⟨hD0, -⟩ := gp_den_bounds hδ0 hδ1 hΦ0 hΦ1 T
    have e : 1 + ε * (-1 / ε) = 0 := by field_simp; ring
    simp only [hH, e, mul_zero, zero_sub]
    have : 0 ≤ 9 * ε * (1 - δ + cdf ν (-1 / ε) * s) := by
      apply mul_nonneg (by positivity); linarith
    linarith
  have hhi : 0 ≤ H z := by simp only [hH]; linarith
  obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc hz hc.continuousOn ⟨hlo, hhi⟩
  refine ⟨w, hw, ?_⟩
  simp only [hH] at hw0
  linarith

/-- **The monopoly-output point.** If `sφ(w)(1 + εw) = 9εD(w)`, then `q⁺ = q^m = 1/4` with
trigger price `p⁺ = (1 + εw)/2` (standardised trigger `w`) and punishment `T` is feasible for
the program of Exercise 6.9 (ii), with `V⁺ = Π(q^c)/(1 − δ) + (1/72)/(1 − δ + Φ(w)s)`. -/
theorem gp_noise_qm_point {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    {ε δ w : ℝ} {T : ℕ∞} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hw : δ * (1 - spPow δ T) * φ w * (1 + ε * w) =
      9 * ε * (1 - δ + cdf ν w * (δ * (1 - spPow δ T)))) :
    GpFeasible (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ (1 / 4)
        ((1 + ε * w) * (1 - (1 / 4 + 1 / 4))) T ∧
      gpV (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ (1 / 4) ((1 + ε * w) * (1 - (1 / 4 + 1 / 4))) T
        = 1 / 9 / (1 - δ) + 1 / 72 / (1 - δ + cdf ν w * (δ * (1 - spPow δ T))) := by
  have hz : (1 + ε * w - 1) / ε = w := by field_simp; ring
  constructor
  · apply gp_noise_feasible hν hε hδ0 hδ1 (by norm_num) (by norm_num)
    rw [hz]
    linear_combination (-1 / 6) * hw
  · rw [gpV_eq _ _ _ _ _ _ hδ0 hδ1, gpValue, gpNoise_sym hν, gpNoise_sym hν, gpNoise_war hν hε]
    have hy : (1 + ε * w) * (1 - (1 / 4 + 1 / 4)) / (1 - (1 / 4 + 1 / 4)) = 1 + ε * w := by
      field_simp
    rw [hy, hz]
    norm_num

/-- **A feasible monopoly-output point with few wars.** For `εk ≤ 1/2` and
`ε ≤ δφ(k)/18`, there is a trigger price `p⁺` such that `(q^m, p⁺, ∞)` is feasible and
`V⁺ ≥ Π(q^c)/(1 − δ) + (1/72)/(1 − δ + Φ(−k)δ)`: the war probability on path is at most
`Φ(−k)`. -/
theorem gp_noise_witness {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    {ε δ k : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hεk : ε * k ≤ 1 / 2) (hsmall : ε ≤ δ * φ (-k) / 18) :
    ∃ pplus, GpFeasible (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ (1 / 4) pplus ⊤ ∧
      1 / 9 / (1 - δ) + 1 / 72 / (1 - δ + cdf ν (-k) * δ) ≤
        gpV (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ (1 / 4) pplus ⊤ := by
  have hs : δ * (1 - spPow δ ⊤) = δ := by simp
  have hφ := hν.pos (-k)
  have hΦ0 : 0 ≤ cdf ν (-k) := cdf_nonneg _ _
  have hΦ1 : cdf ν (-k) ≤ 1 := cdf_le_one _ _
  have hzk : -1 / ε ≤ -k := by
    rw [div_le_iff₀ hε]; nlinarith
  obtain ⟨w, hw, hw0⟩ := gp_noise_ivt hν (T := ⊤) hε hδ0.le hδ1 hzk (by
    rw [hs]
    have h1 : 1 - δ + cdf ν (-k) * δ ≤ 1 := by nlinarith
    have h2 : δ * φ (-k) * (1 / 2) ≤
        δ * φ (-k) * (1 + ε * -k) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith)
  obtain ⟨hf, hV⟩ := gp_noise_qm_point hν hε hδ0.le hδ1 hw0
  refine ⟨_, hf, ?_⟩
  rw [hV, hs]
  have hΦw : cdf ν w ≤ cdf ν (-k) := monotone_cdf ν hw.2
  have hΦw0 : 0 ≤ cdf ν w := cdf_nonneg _ _
  have hd : 0 < 1 - δ + cdf ν w * δ := by nlinarith
  have : 1 / 72 / (1 - δ + cdf ν (-k) * δ) ≤ 1 / 72 / (1 - δ + cdf ν w * δ) :=
    div_le_div_of_nonneg_left (by norm_num) hd (by nlinarith)
  linarith

/-- `V⁺ ≤ max(Π(q⁺), Π(q^c))/(1 − δ)` for every `(q⁺, p⁺, T)` under full-support noise. -/
theorem gp_noise_vplus_le {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    {ε δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (q pplus : ℝ)
    (T : ℕ∞) : gpV (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T ≤
      max ((1 - (q + q)) * q) (1 / 9) / (1 - δ) := by
  rw [gpV_eq _ _ _ _ _ _ hδ0 hδ1, gpValue, gpNoise_sym hν, gpNoise_sym hν,
    show (1 - (1 / 3 + 1 / 3)) * (1 / 3 : ℝ) = 1 / 9 by norm_num]
  have hα0 := cdf_nonneg (gpNoise ν ε) (pplus / (1 - (q + q)))
  have hα1 := cdf_le_one (gpNoise ν ε) (pplus / (1 - (q + q)))
  obtain ⟨hD0, -⟩ := gp_den_bounds hδ0 hδ1 hα0 hα1 T
  unfold spQWar
  set D := 1 - δ + cdf (gpNoise ν ε) (pplus / (1 - (q + q))) * (δ * (1 - spPow δ T))
  have hd : 0 < 1 - δ := by linarith
  have hDpos : 0 < D := by linarith
  rcases le_or_gt ((1 - (q + q)) * q) (1 / 9) with h | h
  · rw [max_eq_right h]
    have := div_nonpos_of_nonpos_of_nonneg (by linarith : (1 - (q + q)) * q - 1 / 9 ≤ 0)
      hDpos.le
    linarith
  · rw [max_eq_left h.le]
    have h1 : ((1 - (q + q)) * q - 1 / 9) / D ≤ ((1 - (q + q)) * q - 1 / 9) / (1 - δ) :=
      div_le_div_of_nonneg_left (by linarith) hd hD0
    have h2 : 1 / 9 / (1 - δ) + ((1 - (q + q)) * q - 1 / 9) / (1 - δ) =
        (1 - (q + q)) * q / (1 - δ) := by field_simp; ring
    linarith

/-- **The feasible locus through a monopoly-output point.** If `(q^m, p⁺, T)` is feasible with
standardised trigger `z` (`sφ(z)(1 + εz) = 9εD(z)`, `s = δ(1 − δ^T) > 0`), then some
feasible `(q', p', T)` has a strictly higher `V⁺`. Along the locus
`q(w) = (9 + v(w))/(6(3 + v(w)))`, `v(w) = sφ(w)(1 + εw)/(εD(w))`, the profit `Π(q(w))` is
flat at `w = z` (`Π'(q^m) = 0`) while the war probability `Φ(w)` has slope `φ(z) > 0`, so a
trigger slightly below `z` is better (`exercise_6_9_iii_local_left`). -/
theorem gp_noise_locus {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    {ε δ z : ℝ} {T : ℕ∞} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hspos : 0 < δ * (1 - spPow δ T))
    (h9 : δ * (1 - spPow δ T) * φ z * (1 + ε * z) =
      9 * ε * (1 - δ + cdf ν z * (δ * (1 - spPow δ T)))) :
    ∃ q' p', GpFeasible (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ q' p' T ∧
      gpValue δ (1 / 9) (1 / 8) (cdf ν z) (δ * (1 - spPow δ T)) <
        gpV (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ q' p' T := by
  set s := δ * (1 - spPow δ T) with hs
  have hφz := hν.pos z
  set D : ℝ → ℝ := fun w => 1 - δ + cdf ν w * s with hDdef
  have hDp : ∀ w, 0 < D w := by
    intro w
    have h0 : 0 ≤ cdf ν w := cdf_nonneg _ _
    simp only [hDdef]; linarith [mul_nonneg h0 hspos.le]
  set v : ℝ → ℝ := fun w => s * φ w * (1 + ε * w) / (ε * D w) with hvdef
  have hvz : v z = 9 := by
    simp only [hvdef]
    rw [h9, div_eq_iff (mul_pos hε (hDp z)).ne']
    simp only [hDdef]; ring
  set Qf : ℝ → ℝ := fun w => (9 + v w) / (6 * (3 + v w)) with hQdef
  have hQz : Qf z = 1 / 4 := by simp only [hQdef]; rw [hvz]; norm_num
  have hφd : Differentiable ℝ φ := hν.diff
  have hΦd : Differentiable ℝ (fun x => cdf ν x) := fun x => (hν.deriv x).differentiableAt
  have hvd : DifferentiableAt ℝ v z := by
    have hn : DifferentiableAt ℝ (fun w => s * φ w * (1 + ε * w)) z := by
      have := hφd z; fun_prop
    have hdn : DifferentiableAt ℝ (fun w => ε * D w) z := by
      have := hΦd z; simp only [hDdef]; fun_prop
    exact hn.div hdn (mul_pos hε (hDp z)).ne'
  have hQd : DifferentiableAt ℝ Qf z := by
    have h3 : 6 * (3 + v z) ≠ 0 := by rw [hvz]; norm_num
    exact ((differentiableAt_const _).add hvd).div
      (((differentiableAt_const _).add hvd).const_mul 6) h3
  have hQ := hQd.hasDerivAt
  have hPi : HasDerivAt (fun w => (1 - (Qf w + Qf w)) * Qf w) 0 z := by
    have h := ((hQ.add hQ).const_sub 1).mul hQ
    convert h using 1
    simp only [Pi.add_apply, hQz]; ring
  have hgain : (1 : ℝ) / 9 < (1 - (Qf z + Qf z)) * Qf z := by rw [hQz]; norm_num
  have hloc := exercise_6_9_iii_local_left (b := 1 / 9) (δ := δ) hPi (hν.deriv z)
    hφz hspos hgain (hDp z)
  have hv3 : ∀ᶠ w in 𝓝[<] z, 3 < v w :=
    nhdsWithin_le_nhds (hvd.continuousAt.eventually (lt_mem_nhds (by rw [hvz]; norm_num)))
  obtain ⟨w, hlt, hv3w⟩ := (hloc.and hv3).exists
  have hVd : v w * (ε * D w) = s * φ w * (1 + ε * w) := by
    simp only [hvdef]
    exact div_mul_cancel₀ _ (mul_pos hε (hDp w)).ne'
  have hqw' : Qf w = (9 + v w) / (6 * (3 + v w)) := rfl
  have hDw : D w = 1 - δ + cdf ν w * s := rfl
  rw [hQz] at hlt
  clear_value Qf v D
  set V := v w
  set qw := Qf w
  have h3V : 0 < 3 + V := by linarith
  have hq6w : 1 / 6 < qw := by rw [hqw', lt_div_iff₀ (by positivity)]; linarith
  have hq3w : qw < 1 / 3 := by rw [hqw', div_lt_iff₀ (by positivity)]; linarith
  have hzw : (1 + ε * w - 1) / ε = w := by field_simp; ring
  refine ⟨qw, (1 + ε * w) * (1 - (qw + qw)), ?_, ?_⟩
  · apply gp_noise_feasible hν hε hδ0 hδ1 hq6w hq3w
    rw [hzw, ← hs, ← hDw]
    have e : 2 * s * φ w * (1 + ε * w) * (qw - 1 / 6) =
        2 * (V * (ε * D w)) * (qw - 1 / 6) := by rw [hVd]; ring
    rw [e, hqw']
    have hV3 : (3 + V) ≠ 0 := h3V.ne'
    field_simp
    ring
  · have hden' : 0 < 1 - (qw + qw) := by linarith
    have hyw : (1 + ε * w) * (1 - (qw + qw)) / (1 - (qw + qw)) = 1 + ε * w := by
      rw [mul_div_assoc, div_self hden'.ne', mul_one]
    rw [gpV_eq _ _ _ _ _ _ hδ0 hδ1, gpNoise_sym hν, gpNoise_sym hν, gpNoise_war hν hε, hyw, hzw,
      ← hs,
      show (1 - (1 / 3 + 1 / 3)) * (1 / 3 : ℝ) = 1 / 9 by norm_num]
    convert hlt using 2
    norm_num

/-- **Exercise 6.9 (iii), "`q⁺ > q^m`" (Tirole, p. 264), holds under full-support noise.** With
`θ = 1 + εη`, `η ∼ ν` (`IsGpNoise`), `P(Q) = 1 − Q`, `c = 0` (`q^m = 1/4`), `0 < δ < 1` and
`ε ≤ δφ(0)/18`, every solution `(q⁺, p⁺, T)` of the program of Exercise 6.9 (ii) has
`q⁺ > q^m`. Proof: an optimum beats Cournot (`gp_noise_witness hν`), so `1/6 < q⁺ < 1/3`.
Below `q^m` the required marginal war probability is larger, and the
intermediate-value theorem gives a feasible `(q^m, p', T)` with fewer wars and higher `V⁺`.
At `q^m` the feasible locus parametrised by the standardised trigger `w`,
`q(w) = (9 + v(w))/(6(3 + v(w)))` with `v = sφ(w)(1 + εw)/(εD(w))`, has `Π(q(w))` flat at
`q^m` while the war probability `Φ(w)` has slope `φ > 0`, so lowering `w` slightly is a strict
improvement (`exercise_6_9_iii_local_left`). The existence of an optimum is not claimed. -/
theorem exercise_6_9_iii_fullsupport_gt {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    {ε δ q pplus : ℝ} {T : ℕ∞} (hε : 0 < ε) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hsmall : ε ≤ δ * φ 0 / 18)
    (hopt : IsGpOptimal (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T) : 1 / 4 < q := by
  obtain ⟨hf, hbest⟩ := hopt
  have h19 : (1 - (1 / 3 + 1 / 3)) * (1 / 3 : ℝ) = 1 / 9 := by norm_num
  -- an optimum beats the Cournot value
  obtain ⟨pw, hfw, hVw⟩ := gp_noise_witness hν (k := 0) hε hδ0 hδ1 (by simp) (by rwa [neg_zero])
  have hL : 1 / 9 / (1 - δ) < 1 / 9 / (1 - δ) + 1 / 72 / (1 - δ + cdf ν (-0) * δ) := by
    have h0 : 0 ≤ cdf ν (-0) := cdf_nonneg _ _
    have : 0 < 1 - δ + cdf ν (-0) * δ := by linarith [mul_nonneg h0 hδ0.le]
    linarith [div_pos (by norm_num : (0 : ℝ) < 1 / 72) this]
  have hV : 1 / 9 / (1 - δ) < gpV (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T :=
    lt_of_lt_of_le hL (hVw.trans (hbest _ _ _ hfw))
  have hmax := gp_noise_vplus_le hν (ε := ε) hδ0.le hδ1 q pplus T
  have hd : 0 < 1 - δ := by linarith
  have hPq : 1 / 9 < (1 - (q + q)) * q := by
    by_contra h
    rw [max_eq_right (not_lt.1 h)] at hmax
    linarith
  have hprod : 0 < (1 / 3 - q) * (q - 1 / 6) := by
    have : (1 - (q + q)) * q - 1 / 9 = 2 * ((1 / 3 - q) * (q - 1 / 6)) := by ring
    linarith
  have hq6 : 1 / 6 < q := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hq3 : q < 1 / 3 := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hfoc := gp_noise_foc hν hε hq6 hq3 hδ0.le hδ1 hf
  have hden : 0 < 1 - (q + q) := by linarith
  set y := pplus / (1 - (q + q)) with hy
  set z := (y - 1) / ε with hz
  set s := δ * (1 - spPow δ T) with hs
  have hs0 : 0 ≤ s := mul_nonneg hδ0.le (by linarith [spPow_le_one hδ0.le hδ1.le T])
  have hφz := hν.pos z
  have hΦz0 : 0 ≤ cdf ν z := cdf_nonneg _ _
  have hΦz1 : cdf ν z ≤ 1 := cdf_le_one _ _
  obtain ⟨hDz, -⟩ := gp_den_bounds hδ0.le hδ1 hΦz0 hΦz1 T
  rw [← hs] at hDz
  have hDpos : 0 < 1 - δ + cdf ν z * s := by linarith
  have hwar : spQWar (gpNoise ν ε) (fun Q => 1 - Q) pplus q q = cdf ν z := gpNoise_war hν hε _ _ _
  have hVopt : gpV (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T =
      gpValue δ (1 / 9) ((1 - (q + q)) * q) (cdf ν z) s := by
    rw [gpV_eq _ _ _ _ _ _ hδ0.le hδ1, gpNoise_sym hν, gpNoise_sym hν, h19, hwar]
  have h1εz : 1 + ε * z = y := by rw [hz]; field_simp; ring
  rcases lt_trichotomy q (1 / 4) with hlt | heq | hgt
  · -- below `q^m`: move to `q^m` with no more wars
    exfalso
    have hrhs : 0 < 2 * s * φ z * y * (q - 1 / 6) := by
      rw [← hfoc]; positivity
    have hsφy : 0 < s * φ z * y := by
      have e : 2 * s * φ z * y * (q - 1 / 6) =
          (s * φ z * y) * (2 * (q - 1 / 6)) := by ring
      rw [e] at hrhs
      exact (pos_iff_pos_of_mul_pos hrhs).2 (by linarith)
    have hypos : 0 < y := by
      by_contra h
      have : s * φ z * y ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs0 hφz.le) (not_lt.1 h)
      linarith
    have hzlo : -1 / ε ≤ z := by
      rw [hz]; exact div_le_div_of_nonneg_right (by linarith) hε.le
    have hneed : 9 * ε * (1 - δ + cdf ν z * s) ≤ s * φ z * (1 + ε * z) := by
      rw [h1εz]
      have hk : 0 < q - 1 / 6 := by linarith
      have h1 : 9 * ε * (1 - δ + cdf ν z * s) * (2 * (q - 1 / 6)) ≤
          3 * ε * (1 - δ + cdf ν z * s) * (1 - (q + q)) := by
        have : 0 ≤ ε * (1 - δ + cdf ν z * s) := by positivity
        nlinarith
      have h2 : 3 * ε * (1 - δ + cdf ν z * s) * (1 - (q + q)) =
          (s * φ z * y) * (2 * (q - 1 / 6)) := by rw [hfoc]; ring
      rw [h2] at h1
      exact le_of_mul_le_mul_right h1 (by linarith)
    obtain ⟨w, hw, hw0⟩ := gp_noise_ivt hν hε hδ0.le hδ1 hzlo hneed
    obtain ⟨hf', hV'⟩ := gp_noise_qm_point hν hε hδ0.le hδ1 hw0
    have hle := hbest _ _ _ hf'
    rw [hV', hVopt, gpValue, ← hs] at hle
    have hΦw : cdf ν w ≤ cdf ν z := monotone_cdf ν hw.2
    have hΦw0 : 0 ≤ cdf ν w := cdf_nonneg _ _
    have hDw : 0 < 1 - δ + cdf ν w * s := by linarith [mul_nonneg hΦw0 hs0]
    have hDle : 1 - δ + cdf ν w * s ≤ 1 - δ + cdf ν z * s := by
      linarith [mul_le_mul_of_nonneg_right hΦw hs0]
    have hgap : (1 - (q + q)) * q - 1 / 9 < 1 / 72 := by
      have h1 := sq_pos_of_pos (sub_pos.2 hlt)
      have h2 : (1 / 8 : ℝ) - (1 - (q + q)) * q = 2 * (1 / 4 - q) ^ 2 := by ring
      linarith
    have k1 : ((1 - (q + q)) * q - 1 / 9) / (1 - δ + cdf ν z * s) <
        1 / 72 / (1 - δ + cdf ν z * s) := div_lt_div_of_pos_right hgap hDpos
    have k2 : 1 / 72 / (1 - δ + cdf ν z * s) ≤ 1 / 72 / (1 - δ + cdf ν w * s) :=
      div_le_div_of_nonneg_left (by norm_num) hDw hDle
    linarith
  · -- at `q^m`: move along the feasible locus in the trigger
    exfalso
    have h9 : s * φ z * (1 + ε * z) = 9 * ε * (1 - δ + cdf ν z * s) := by
      rw [h1εz]; rw [heq] at hfoc; linear_combination (-6) * hfoc
    have hspos : 0 < s := by
      rcases hs0.lt_or_eq with h | h
      · exact h
      · exfalso
        have hp : 0 < 9 * ε * (1 - δ + cdf ν z * s) := mul_pos (mul_pos (by norm_num) hε) hDpos
        rw [← h9, ← h] at hp
        simp at hp
    obtain ⟨q', p', hf', hlt⟩ := gp_noise_locus hν hε hδ0.le hδ1 (hs ▸ hspos) (hs ▸ h9)
    have hle := hbest _ _ _ hf'
    rw [hVopt, heq] at hle
    rw [← hs] at hlt
    norm_num at hle hlt
    linarith
  · exact hgt

/-- **Exercise 6.9 (iii), "`q⁺ → q^m` as the noise vanishes" (Tirole, p. 264), holds under
full-support noise.** Let `ε → 0` along any filter, and let `(q⁺, p⁺, T)` come within `η → 0` of
the supremum of the program of Exercise 6.9 (ii) at noise `ε` (every feasible point gives at
most `V⁺ + η`). Then `V⁺ → Π(q^m)/(1 − δ) = 1/(8(1 − δ))` (full monopoly profit, no wars in
the limit) and `q⁺ → q^m = 1/4`. The trigger can sit far in the lower tail
(`Φ(z) ≤ Φ(−k)` for any fixed `k` once `ε` is small, `gp_noise_witness hν`), where the density,
unlike the uniform density, is small. -/
theorem exercise_6_9_iii_fullsupport_limit {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    {ι : Type*} {l : Filter ι} {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (ε q pplus η : ι → ℝ) (T : ι → ℕ∞) (hε : ∀ᶠ i in l, 0 < ε i)
    (hlim : Tendsto ε l (𝓝 0)) (hη : Tendsto η l (𝓝 0))
    (hnear : ∀ᶠ i in l, ∀ q' p' T',
      GpFeasible (gpNoise ν (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ q' p' T' →
      gpV (gpNoise ν (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ q' p' T' ≤
        gpV (gpNoise ν (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i) + η i) :
    Tendsto (fun i => gpV (gpNoise ν (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i)) l
        (𝓝 (1 / 8 / (1 - δ))) ∧ Tendsto q l (𝓝 (1 / 4)) := by
  set Vf := fun i => gpV (gpNoise ν (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i)
    with hVf
  have hd : 0 < 1 - δ := by linarith
  have hmax : ∀ i, Vf i ≤ max ((1 - (q i + q i)) * q i) (1 / 9) / (1 - δ) := fun i =>
    gp_noise_vplus_le hν hδ0.le hδ1 (q i) (pplus i) (T i)
  have hup : ∀ i, Vf i ≤ 1 / 8 / (1 - δ) := by
    intro i
    have h1 : max ((1 - (q i + q i)) * q i) (1 / 9) ≤ 1 / 8 :=
      max_le (by nlinarith [sq_nonneg (q i - 1 / 4)]) (by norm_num)
    exact (hmax i).trans (div_le_div_of_nonneg_right h1 hd.le)
  have hLk : Tendsto (fun k : ℝ => 1 / 9 / (1 - δ) + 1 / 72 / (1 - δ + cdf ν (-k) * δ)) atTop
      (𝓝 (1 / 8 / (1 - δ))) := by
    have h1 : Tendsto (fun k : ℝ => cdf ν (-k)) atTop (𝓝 0) :=
      (ProbabilityTheory.tendsto_cdf_atBot (μ := ν)).comp
        tendsto_neg_atTop_atBot
    have h2 : Tendsto (fun k : ℝ => 1 - δ + cdf ν (-k) * δ) atTop (𝓝 (1 - δ + 0 * δ)) :=
      tendsto_const_nhds.add (h1.mul_const δ)
    have h3 := (tendsto_const_nhds (x := (1 / 72 : ℝ))).div h2 (by simp; linarith)
    have h4 := h3.const_add (1 / 9 / (1 - δ))
    convert h4 using 2
    field_simp; ring
  have hlow : ∀ a < 1 / 8 / (1 - δ), ∀ᶠ i in l, a < Vf i := by
    intro a ha
    obtain ⟨k, hk⟩ := (hLk.eventually (lt_mem_nhds ha)).exists
    have hφk := hν.pos (-k)
    have hgap : 0 < 1 / 9 / (1 - δ) + 1 / 72 / (1 - δ + cdf ν (-k) * δ) - a := by linarith
    have e1 : ∀ᶠ i in l, ε i * k < 1 / 2 := by
      have := hlim.mul_const k
      rw [zero_mul] at this
      exact this.eventually (gt_mem_nhds (by norm_num))
    have e2 : ∀ᶠ i in l, ε i < δ * φ (-k) / 18 :=
      hlim.eventually (gt_mem_nhds (by positivity))
    have e3 := hη.eventually (gt_mem_nhds hgap)
    filter_upwards [hε, e1, e2, e3, hnear] with i h1 h2 h3 h4 h5
    obtain ⟨pw, hfw, hVw⟩ := gp_noise_witness hν h1 hδ0 hδ1 h2.le h3.le
    have := h5 _ _ _ hfw
    simp only [hVf]
    linarith
  have hV : Tendsto Vf l (𝓝 (1 / 8 / (1 - δ))) :=
    tendsto_order.2 ⟨hlow, fun b hb => Eventually.of_forall fun i => lt_of_le_of_lt (hup i) hb⟩
  refine ⟨hV, ?_⟩
  -- `Π(q⁺) ≥ (1 − δ)V⁺ → Π(q^m)`, and `Π(q^m) − Π(q) = 2(q − q^m)²`
  have h98 : 1 / 9 / (1 - δ) < 1 / 8 / (1 - δ) := div_lt_div_of_pos_right (by norm_num) hd
  have hbig := hlow _ h98
  set g := fun i => (1 / 8 - (1 - δ) * Vf i) / 2 with hg
  have hgt : Tendsto g l (𝓝 0) := by
    have := ((tendsto_const_nhds (x := (1 / 8 : ℝ))).sub (hV.const_mul (1 - δ))).div_const 2
    convert this using 2
    field_simp; ring
  have hsq : ∀ᶠ i in l, (q i - 1 / 4) ^ 2 ≤ g i := by
    filter_upwards [hbig] with i hi
    have hPq2 : (1 - δ) * Vf i ≤ (1 - (q i + q i)) * q i := by
      rcases le_or_gt ((1 - (q i + q i)) * q i) (1 / 9) with h | h
      · have := hmax i
        rw [max_eq_right h] at this
        linarith
      · have := hmax i
        rw [max_eq_left h.le, le_div_iff₀ hd] at this
        linarith
    simp only [hg]
    nlinarith
  have habs : Tendsto (fun i => |q i - 1 / 4|) l (𝓝 0) := by
    have hs : Tendsto (fun i => Real.sqrt (g i)) l (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hgt
      rw [Real.sqrt_zero] at this
      exact this
    refine squeeze_zero' (Eventually.of_forall fun i => abs_nonneg _) ?_ hs
    filter_upwards [hsq] with i hi
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hi
  have h0 : Tendsto (fun i => q i - 1 / 4) l (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).2 habs
  have := h0.add_const (1 / 4)
  simpa using this

/-- **Exercise 6.9 (iii), the vanishing-noise limit of the optimum (full-support noise).** If
`(q⁺(ε), p⁺(ε), T(ε))` solves the program of Exercise 6.9 (ii) at noise `ε` and `ε → 0`, then
`V⁺(ε) → Π(q^m)/(1 − δ)` and `q⁺(ε) → q^m = 1/4`, with `q⁺(ε) > q^m` once
`ε ≤ δφ(0)/18` (`exercise_6_9_iii_fullsupport_gt hν`): Tirole's claims hold in this family. -/
theorem exercise_6_9_iii_fullsupport_limit_optimal {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    {ι : Type*} {l : Filter ι} {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (ε q pplus : ι → ℝ) (T : ι → ℕ∞) (hε : ∀ᶠ i in l, 0 < ε i)
    (hlim : Tendsto ε l (𝓝 0))
    (hopt : ∀ᶠ i in l, IsGpOptimal (gpNoise ν (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i)
      (T i)) :
    Tendsto (fun i => gpV (gpNoise ν (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i)) l
        (𝓝 (1 / 8 / (1 - δ))) ∧ Tendsto q l (𝓝 (1 / 4)) ∧ ∀ᶠ i in l, 1 / 4 < q i := by
  have hnear : ∀ᶠ i in l, ∀ q' p' T', GpFeasible (gpNoise ν (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ
      q' p' T' → gpV (gpNoise ν (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ q' p' T' ≤
        gpV (gpNoise ν (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i) + 0 := by
    filter_upwards [hopt] with i hi q' p' T' hf
    rw [add_zero]; exact hi.2 _ _ _ hf
  obtain ⟨h1, h2⟩ := exercise_6_9_iii_fullsupport_limit hν hδ0 hδ1 ε q pplus (fun _ => 0) T hε hlim
    tendsto_const_nhds hnear
  refine ⟨h1, h2, ?_⟩
  have hφ := hν.pos 0
  filter_upwards [hε, hopt, hlim.eventually (gt_mem_nhds (by positivity :
    (0 : ℝ) < δ * φ 0 / 18))] with i h1 h2 h3
  exact exercise_6_9_iii_fullsupport_gt hν h1 hδ0 hδ1 h3.le h2

/-! ### Existence of an optimum -/

/-- The required-hazard index of a trigger `z` given `s = δ(1 − δ^T)`:
`u(s, z) = sφ(z)(1 + εz)/(εD)`, `D = 1 − δ + F_η(z)s`. A feasible collusive output is
`q = (9 + u)/(6(3 + u))`. -/
noncomputable def gpU (ν : Measure ℝ) (φ : ℝ → ℝ) (ε δ s z : ℝ) : ℝ :=
  s * φ z * (1 + ε * z) / (ε * (1 - δ + cdf ν z * s))

/-- The collusive gain over Cournot along the feasible locus:
`W(s, z) = (u − 3)/(3(3 + u)²D)`, so `V⁺ = Π(q^c)/(1 − δ) + W`. -/
noncomputable def gpW (ν : Measure ℝ) (φ : ℝ → ℝ) (ε δ s z : ℝ) : ℝ :=
  (gpU ν φ ε δ s z - 3) / (3 * (3 + gpU ν φ ε δ s z) ^ 2 * (1 - δ + cdf ν z * s))

/-- **Every collusive feasible point lies on the locus.** If `(q, p⁺, T)` is feasible and
`1/6 < q < 1/3`, then with `s = δ(1 − δ^T)` and `z = (p⁺/(1 − 2q) − 1)/ε`: `u(s, z) > 3`,
`z > −1/ε` and `V⁺ = Π(q^c)/(1 − δ) + W(s, z)`. -/
theorem gp_noise_on_locus {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    {ε δ q pplus : ℝ} {T : ℕ∞} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hq6 : 1 / 6 < q)
    (hq3 : q < 1 / 3) (hf : GpFeasible (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T) :
    3 < gpU ν φ ε δ (δ * (1 - spPow δ T)) ((pplus / (1 - (q + q)) - 1) / ε) ∧
      -1 / ε < (pplus / (1 - (q + q)) - 1) / ε ∧
      gpV (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T =
        1 / 9 / (1 - δ) + gpW ν φ ε δ (δ * (1 - spPow δ T)) ((pplus / (1 - (q + q)) - 1) / ε) := by
  have hfoc := gp_noise_foc hν hε hq6 hq3 hδ0 hδ1 hf
  have hV := gpV_eq (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) q pplus hδ0 hδ1 T
  rw [gpNoise_sym hν, gpNoise_sym hν, gpNoise_war hν hε,
    show (1 - (1 / 3 + 1 / 3)) * (1 / 3 : ℝ) = 1 / 9 by norm_num] at hV
  rw [hV]
  unfold gpW gpU gpValue
  set y := pplus / (1 - (q + q))
  set z := (y - 1) / ε with hz
  set s := δ * (1 - spPow δ T) with hs
  have hs0 : 0 ≤ s := mul_nonneg hδ0 (by linarith [spPow_le_one hδ0 hδ1.le T])
  have hΦ0 : 0 ≤ cdf ν z := cdf_nonneg _ _
  have hΦ1 : cdf ν z ≤ 1 := cdf_le_one _ _
  obtain ⟨hD0, -⟩ := gp_den_bounds hδ0 hδ1 hΦ0 hΦ1 T
  rw [← hs] at hD0
  set D := 1 - δ + cdf ν z * s with hD
  have hDpos : 0 < D := by linarith
  have h1εz : 1 + ε * z = y := by rw [hz]; field_simp; ring
  rw [h1εz]
  set u := s * φ z * y / (ε * D) with hu
  have hue : u * (ε * D) = s * φ z * y := div_mul_cancel₀ _ (mul_pos hε hDpos).ne'
  -- `3(1 − 2q) = 2u(q − 1/6)`
  have hrel : 3 * (1 - (q + q)) = 2 * u * (q - 1 / 6) := by
    have h : (ε * D) * (3 * (1 - (q + q))) = (ε * D) * (2 * u * (q - 1 / 6)) := by
      linear_combination hfoc + (-2 * (q - 1 / 6)) * hue
    exact mul_left_cancel₀ (mul_pos hε hDpos).ne' h
  have hu3 : 3 < u := by
    by_contra h
    have : 2 * u * (q - 1 / 6) ≤ 2 * 3 * (q - 1 / 6) :=
      mul_le_mul_of_nonneg_right (by linarith [not_lt.1 h]) (by linarith)
    linarith
  have hφz := hν.pos z
  have hy : 0 < y := by
    by_contra h
    have h1 : s * φ z * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs0 hφz.le)
      (not_lt.1 h)
    have h2 : 0 < u * (ε * D) := mul_pos (by linarith) (mul_pos hε hDpos)
    linarith
  have hzlo : -1 / ε < z := by
    rw [hz]; exact div_lt_div_of_pos_right (by linarith) hε
  refine ⟨hu3, hzlo, ?_⟩
  have hq : q = (9 + u) / (6 * (3 + u)) := by
    rw [eq_div_iff (by positivity)]; linarith
  congr 1
  rw [← div_div, hq]
  congr 1
  have h3u : (3 + u) ≠ 0 := by positivity
  field_simp
  ring

/-- **Every point of the locus is feasible.** If `u(s, z) > 3` for `s = δ(1 − δ^T)`, then
`q = (9 + u)/(6(3 + u))`, `p⁺ = (1 + εz)(1 − 2q)` and `T` form a feasible point with
`V⁺ = Π(q^c)/(1 − δ) + W(s, z)`. -/
theorem gp_noise_locus_point {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    {ε δ z : ℝ} {T : ℕ∞} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hu : 3 < gpU ν φ ε δ (δ * (1 - spPow δ T)) z) :
    ∃ q pplus, GpFeasible (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T ∧
      gpV (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T =
        1 / 9 / (1 - δ) + gpW ν φ ε δ (δ * (1 - spPow δ T)) z := by
  set s := δ * (1 - spPow δ T) with hs
  have hs0 : 0 ≤ s := mul_nonneg hδ0 (by linarith [spPow_le_one hδ0 hδ1.le T])
  have hΦ0 : 0 ≤ cdf ν z := cdf_nonneg _ _
  have hΦ1 : cdf ν z ≤ 1 := cdf_le_one _ _
  obtain ⟨hD0, -⟩ := gp_den_bounds hδ0 hδ1 hΦ0 hΦ1 T
  rw [← hs] at hD0
  have hDpos : 0 < 1 - δ + cdf ν z * s := by linarith
  set V := gpU ν φ ε δ s z with hV
  have hVd : V * (ε * (1 - δ + cdf ν z * s)) = s * φ z * (1 + ε * z) := by
    rw [hV, gpU]; exact div_mul_cancel₀ _ (mul_pos hε hDpos).ne'
  set q := (9 + V) / (6 * (3 + V)) with hq
  have h3V : 0 < 3 + V := by linarith
  have hq6 : 1 / 6 < q := by rw [hq, lt_div_iff₀ (by positivity)]; linarith
  have hq3 : q < 1 / 3 := by rw [hq, div_lt_iff₀ (by positivity)]; linarith
  have hzw : (1 + ε * z - 1) / ε = z := by field_simp; ring
  have hf : GpFeasible (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ q
      ((1 + ε * z) * (1 - (q + q))) T := by
    apply gp_noise_feasible hν hε hδ0 hδ1 hq6 hq3
    rw [hzw, ← hs]
    have e : 2 * s * φ z * (1 + ε * z) * (q - 1 / 6) =
        2 * (V * (ε * (1 - δ + cdf ν z * s))) * (q - 1 / 6) := by rw [hVd]; ring
    rw [e, hq]
    have hV3 : (3 + V) ≠ 0 := h3V.ne'
    field_simp
    ring
  refine ⟨q, _, hf, ?_⟩
  obtain ⟨-, -, hval⟩ := gp_noise_on_locus hν hε hδ0 hδ1 hq6 hq3 hf
  have hden : 0 < 1 - (q + q) := by linarith
  have hyw : (1 + ε * z) * (1 - (q + q)) / (1 - (q + q)) = 1 + ε * z := by
    rw [mul_div_assoc, div_self hden.ne', mul_one]
  rw [hval, hyw, hzw]

/-- **Existence of an optimum of the program of Exercise 6.9 (ii) under full-support noise.**
Assume in addition the tail condition `zφ(z) → 0` as `z → ∞`. For `0 < δ < 1` and
`ε ≤ δφ(0)/18` the program has a solution `(q⁺, p⁺, T)`. Proof: collusive feasible points
are exactly the points `(s, z)` of the locus with `u(s, z) > 3` (`gp_noise_on_locus`,
`gp_noise_locus_point`), with `V⁺ = Π(q^c)/(1 − δ) + W(s, z)`. The values
`s = δ(1 − δ^T)`, `T ∈ ℕ ∪ {∞}`, form a compact set (a sequence with its limit `δ`). The tail
condition puts every point with `u > 3` in `z ∈ [−1/ε, Z]`, and `W` is continuous there. So `W`
attains its maximum on a compact set. That maximum is positive (`gp_noise_witness`), so it is a
collusive feasible point, and it beats every feasible point (non-collusive ones give at most
the Cournot value, `gp_noise_vplus_le`). -/
theorem exercise_6_9_iii_fullsupport_exists {ν : Measure ℝ} {φ : ℝ → ℝ} (hν : IsGpNoise ν φ)
    (htail : Tendsto (fun z => z * φ z) atTop (𝓝 0)) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hsmall : ε ≤ δ * φ 0 / 18) :
    ∃ q pplus T, IsGpOptimal (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T := by
  have hd : 0 < 1 - δ := by linarith
  -- the compact set of values of `s = δ(1 − δ^T)`
  set S : Set ℝ := insert δ (range fun n : ℕ => δ * (1 - δ ^ n)) with hS
  have hSc : IsCompact S := by
    have h : Tendsto (fun n : ℕ => δ * (1 - δ ^ n)) atTop (𝓝 δ) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hδ0.le hδ1).const_sub 1).const_mul δ
      simpa using this
    exact h.isCompact_insert_range
  have hSmem : ∀ T : ℕ∞, δ * (1 - spPow δ T) ∈ S := by
    intro T
    induction T using ENat.recTopCoe with
    | top => simp [hS]
    | coe n => exact Or.inr ⟨n, by simp⟩
  have hSinv : ∀ s ∈ S, ∃ T : ℕ∞, s = δ * (1 - spPow δ T) := by
    rintro s (rfl | ⟨n, rfl⟩)
    · exact ⟨⊤, by simp⟩
    · exact ⟨n, by simp⟩
  have hSbd : ∀ s ∈ S, 0 ≤ s ∧ s ≤ δ := by
    intro s hs
    obtain ⟨T, rfl⟩ := hSinv s hs
    have h0 := spPow_nonneg hδ0.le T
    have h1 := spPow_le_one hδ0.le hδ1.le T
    constructor <;> nlinarith
  -- the tail bound: large triggers cannot satisfy the constraint
  have hφ0 : Tendsto φ atTop (𝓝 0) := by
    have h1 : Tendsto (fun z : ℝ => z * φ z * z⁻¹) atTop (𝓝 (0 * 0)) :=
      htail.mul tendsto_inv_atTop_zero
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with z hz
    field_simp
  have htail2 : Tendsto (fun z => δ * (φ z * (1 + ε * z))) atTop (𝓝 0) := by
    have := (hφ0.add (htail.const_mul ε)).const_mul δ
    rw [mul_zero, add_zero, mul_zero] at this
    refine this.congr' (Eventually.of_forall fun z => ?_)
    ring
  obtain ⟨Z0, hZ0⟩ := eventually_atTop.1
    (htail2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 3 * ε * (1 - δ))))
  have hDp : ∀ s ∈ S, ∀ z, 1 - δ ≤ 1 - δ + cdf ν z * s := fun s hs z => by
    linarith [mul_nonneg (cdf_nonneg ν z) (hSbd s hs).1]
  have hZb : ∀ s ∈ S, ∀ z, Z0 ≤ z → gpU ν φ ε δ s z ≤ 3 := by
    intro s hs z hz
    obtain ⟨hs0, hs1⟩ := hSbd s hs
    have hD := hDp s hs z
    unfold gpU
    rw [div_le_iff₀ (mul_pos hε (by linarith))]
    rcases le_or_gt (1 + ε * z) 0 with h | h
    · have h1 : s * φ z * (1 + ε * z) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs0 (hν.pos z).le) h
      have h2 : 0 ≤ 3 * (ε * (1 - δ + cdf ν z * s)) := by
        have : 0 < ε * (1 - δ + cdf ν z * s) := mul_pos hε (by linarith)
        linarith
      linarith
    · have h1 : s * φ z * (1 + ε * z) ≤ δ * (φ z * (1 + ε * z)) := by
        have := mul_le_mul_of_nonneg_right hs1 (mul_pos (hν.pos z) h).le
        linarith
      have h2 := hZ0 z hz
      have h3 : 3 * ε * (1 - δ) ≤ 3 * (ε * (1 - δ + cdf ν z * s)) := by
        have := mul_le_mul_of_nonneg_left hD hε.le
        linarith
      linarith
  -- the compact domain and the continuous gain
  set Z := max Z0 (-1 / ε) with hZ
  set K : Set (ℝ × ℝ) := S ×ˢ Icc (-1 / ε) Z with hK
  have hKc : IsCompact K := hSc.prod isCompact_Icc
  have hKne : K.Nonempty := ⟨(δ, -1 / ε), mem_insert _ _, le_rfl, le_max_right _ _⟩
  have hKD : ∀ x ∈ K, 0 < 1 - δ + cdf ν x.2 * x.1 := fun x hx => by
    linarith [hDp x.1 hx.1 x.2]
  have hKy : ∀ x ∈ K, 0 ≤ 1 + ε * x.2 := fun x hx => by
    have h := hx.2.1
    rw [div_le_iff₀ hε] at h
    linarith
  have hΦc : Continuous (fun x => cdf ν x) :=
    continuous_iff_continuousAt.2 fun x => (hν.deriv x).continuousAt
  have hφc : Continuous φ := hν.diff.continuous
  have hDc : Continuous (fun x : ℝ × ℝ => 1 - δ + cdf ν x.2 * x.1) := by fun_prop
  have hKu0 : ∀ x ∈ K, 0 ≤ gpU ν φ ε δ x.1 x.2 := fun x hx => by
    unfold gpU
    exact div_nonneg (mul_nonneg (mul_nonneg (hSbd x.1 hx.1).1 (hν.pos _).le) (hKy x hx))
      (mul_pos hε (hKD x hx)).le
  have huc : ContinuousOn (fun x : ℝ × ℝ => gpU ν φ ε δ x.1 x.2) K := by
    unfold gpU
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    exact (mul_pos hε (hKD x hx)).ne'
  set F : ℝ × ℝ → ℝ := fun x => gpW ν φ ε δ x.1 x.2 with hF
  have hFc : ContinuousOn F K := by
    simp only [hF, gpW]
    apply ContinuousOn.div (huc.sub continuousOn_const)
      ((continuousOn_const.mul ((continuousOn_const.add huc).pow 2)).mul hDc.continuousOn)
    intro x hx
    have h1 := hKu0 x hx
    have h2 := hKD x hx
    have h3 : 0 < 3 + gpU ν φ ε δ x.1 x.2 := by linarith
    exact (mul_pos (mul_pos (by norm_num) (pow_pos h3 2)) h2).ne'
  obtain ⟨xs, hxs, hmax⟩ := hKc.exists_isMaxOn hKne hFc
  -- membership in `K` of every collusive feasible point
  have hinK : ∀ T : ℕ∞, ∀ z, -1 / ε < z → 3 < gpU ν φ ε δ (δ * (1 - spPow δ T)) z →
      (δ * (1 - spPow δ T), z) ∈ K := by
    intro T z hz hu
    refine ⟨hSmem T, hz.le, ?_⟩
    by_contra h
    have h' : Z0 ≤ z := le_trans (le_max_left _ _) (not_le.1 h).le
    linarith [hZb _ (hSmem T) z h']
  -- the maximum is positive
  obtain ⟨pw, hfw, hVw⟩ := gp_noise_witness hν (k := 0) hε hδ0 hδ1 (by simp)
    (by rwa [neg_zero])
  have hL : 1 / 9 / (1 - δ) < 1 / 9 / (1 - δ) + 1 / 72 / (1 - δ + cdf ν (-0) * δ) := by
    have h0 : 0 ≤ cdf ν (-0) := cdf_nonneg _ _
    have : 0 < 1 - δ + cdf ν (-0) * δ := by linarith [mul_nonneg h0 hδ0.le]
    linarith [div_pos (by norm_num : (0 : ℝ) < 1 / 72) this]
  obtain ⟨huw, hzw, hvalw⟩ := gp_noise_on_locus hν hε hδ0.le hδ1 (by norm_num) (by norm_num) hfw
  have hFw : F (δ * (1 - spPow δ ⊤), (pw / (1 - (1 / 4 + 1 / 4)) - 1) / ε) ≤ F xs :=
    hmax (hinK _ _ hzw huw)
  have hFpos : 0 < F xs := by
    simp only [hF] at hFw ⊢
    linarith
  have hus : 3 < gpU ν φ ε δ xs.1 xs.2 := by
    by_contra h
    have h1 := hKD xs hxs
    have : F xs ≤ 0 := by
      simp only [hF, gpW]
      apply div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 h])
      positivity
    linarith
  obtain ⟨Ts, hTs⟩ := hSinv xs.1 hxs.1
  rw [hTs] at hus
  obtain ⟨qs, ps, hfs, hVs⟩ := gp_noise_locus_point hν hε hδ0.le hδ1 hus
  refine ⟨qs, ps, Ts, hfs, fun q' p' T' hf' => ?_⟩
  rw [hVs, ← hTs]
  have hFs : gpW ν φ ε δ xs.1 xs.2 = F xs := rfl
  rw [hFs]
  have hmax' := gp_noise_vplus_le hν (ε := ε) hδ0.le hδ1 q' p' T'
  rcases le_or_gt ((1 - (q' + q')) * q') (1 / 9) with h | h
  · rw [max_eq_right h] at hmax'
    linarith
  · have hprod : 0 < (1 / 3 - q') * (q' - 1 / 6) := by
      have : (1 - (q' + q')) * q' - 1 / 9 = 2 * ((1 / 3 - q') * (q' - 1 / 6)) := by ring
      linarith
    have hq6 : 1 / 6 < q' := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    have hq3 : q' < 1 / 3 := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    obtain ⟨hu', hz', hval'⟩ := gp_noise_on_locus hν hε hδ0.le hδ1 hq6 hq3 hf'
    rw [hval']
    have : F (δ * (1 - spPow δ T'), (p' / (1 - (q' + q')) - 1) / ε) ≤ F xs :=
      hmax (hinK _ _ hz' hu')
    simp only [hF] at this
    linarith

/-! ### The Gaussian instance, and why uniform noise is outside the class -/

/-- `θ = 1 + εη` with `η ∼ N(0, 1)` is the instance `ν = N(0, 1)` of `gpNoise`. -/
theorem gpGauss_eq (ε : ℝ) : gpGauss ε = gpNoise (gaussianReal 0 1) ε := rfl

/-- The standard normal law is a full-support noise in the sense of `IsGpNoise`. -/
theorem gp_gauss_isGpNoise : IsGpNoise (gaussianReal 0 1) (gaussianPDFReal 0 1) :=
  ⟨inferInstance, (memLp_id_gaussianReal 1).integrable le_rfl, integral_id_gaussianReal,
    fun z => gpPhi_hasDerivAt z, by rw [gaussianPDFReal_def]; fun_prop,
    fun z => gaussianPDFReal_pos 0 1 z one_ne_zero⟩

/-- The Gaussian tail condition `zφ(z) → 0` as `z → ∞`. -/
theorem gp_gauss_tail : Tendsto (fun z => z * gaussianPDFReal 0 1 z) atTop (𝓝 0) := by
  have h1 : Tendsto (fun z : ℝ => z * Real.exp (-z)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 := h1.const_mul (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹
  rw [mul_zero] at h2
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [eventually_ge_atTop 0] with z hz
    exact mul_nonneg hz (gaussianPDFReal_nonneg 0 1 z)
  · filter_upwards [eventually_ge_atTop 2] with z hz
    rw [gaussianPDFReal_def]
    have he : Real.exp (-(z - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ Real.exp (-z) := by
      apply Real.exp_le_exp.2
      simp only [sub_zero, NNReal.coe_one, mul_one]
      nlinarith
    have hc : 0 ≤ (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ := by positivity
    calc z * ((√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ *
          Real.exp (-(z - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))))
        = (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ *
            (z * Real.exp (-(z - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)))) := by ring
      _ ≤ (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ * (z * Real.exp (-z)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by linarith)) hc

/-- **Existence of an optimum under Gaussian noise.** For `0 < δ < 1` and `ε ≤ δφ(0)/18`, the
program of Exercise 6.9 (ii) with `θ = 1 + εη`, `η ∼ N(0, 1)`, has a solution, and every
solution has `q⁺ > q^m` (`exercise_6_9_iii_gauss_gt`), so that theorem is not vacuous. -/
theorem exercise_6_9_iii_gauss_exists {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hsmall : ε ≤ δ * gaussianPDFReal 0 1 0 / 18) :
    ∃ q pplus T, IsGpOptimal (gpGauss ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T ∧ 1 / 4 < q := by
  obtain ⟨q, pplus, T, h⟩ :=
    exercise_6_9_iii_fullsupport_exists gp_gauss_isGpNoise gp_gauss_tail hε hδ0 hδ1 hsmall
  exact ⟨q, pplus, T, h, exercise_6_9_iii_gauss_gt hε hδ0 hδ1 hsmall h⟩

/-- **Existence and `q⁺ > q^m` together under full-support noise:** with the tail condition,
for `ε ≤ δφ(0)/18` an optimum exists and every optimum has `q⁺ > q^m`. -/
theorem exercise_6_9_iii_fullsupport_exists_gt {ν : Measure ℝ} {φ : ℝ → ℝ}
    (hν : IsGpNoise ν φ) (htail : Tendsto (fun z => z * φ z) atTop (𝓝 0)) {ε δ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hsmall : ε ≤ δ * φ 0 / 18) :
    ∃ q pplus T, IsGpOptimal (gpNoise ν ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T ∧
      1 / 4 < q := by
  obtain ⟨q, pplus, T, h⟩ := exercise_6_9_iii_fullsupport_exists hν htail hε hδ0 hδ1 hsmall
  exact ⟨q, pplus, T, h, exercise_6_9_iii_fullsupport_gt hν hε hδ0 hδ1 hsmall h⟩

/-- **Uniform noise is outside the class.** For `ε > 0`, the uniform law of `GreenPorterLimit`
is not `1 + εη` for any full-support noise `η`. With full support every price level has
positive war probability (`F_η` is strictly increasing). Under uniform noise there is none at or
below `1 − ε`: the density jumps from `0` to `1/(2ε)` at the bottom of the support, so the
positivity and continuity of the density, which `gp_noise_ivt` uses, fail exactly there. -/
theorem gp_unif_not_fullsupport {ε : ℝ} (hε : 0 < ε) {ν : Measure ℝ} {φ : ℝ → ℝ}
    (hν : IsGpNoise ν φ) : gpUnif ε ≠ gpNoise ν ε := by
  intro h
  have hmono : StrictMono (fun x => cdf ν x) :=
    strictMono_of_deriv_pos fun x => by rw [(hν.deriv x).deriv]; exact hν.pos x
  have h1 : 0 < cdf ν ((1 - ε - 1) / ε) :=
    lt_of_le_of_lt (cdf_nonneg ν ((1 - ε - 1) / ε - 1)) (hmono (by linarith))
  have h2 := gpUnif_cdf hε (1 - ε)
  rw [h, gpNoise_cdf hν hε] at h2
  have h3 : max 0 (min (1 - ε) (1 + ε) - (1 - ε)) / (2 * ε) = 0 := gpCdf_zero le_rfl
  linarith

end TIO.DynamicPriceCompetition

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

set_option linter.style.longLine false
#print axioms TIO.DynamicPriceCompetition.saIndustryProfit
#print axioms TIO.DynamicPriceCompetition.IsSaMonopolyPrice
#print axioms TIO.DynamicPriceCompetition.saKinkedReaction
#print axioms TIO.DynamicPriceCompetition.saPerceivedProfit
#print axioms TIO.DynamicPriceCompetition.saPerceivedProfit_of_le
#print axioms TIO.DynamicPriceCompetition.saPerceivedProfit_of_gt
#print axioms TIO.DynamicPriceCompetition.saIndustryProfit_self
#print axioms TIO.DynamicPriceCompetition.IsSaMonopolyPrice.profit_nonneg
#print axioms TIO.DynamicPriceCompetition.claim_6_1_a
#print axioms TIO.DynamicPriceCompetition.claim_6_1_b
#print axioms TIO.DynamicPriceCompetition.sa_isMonopolyPrice_iff
#print axioms TIO.DynamicPriceCompetition.claim_6_1_c
#print axioms TIO.DynamicPriceCompetition.figure_6_1
#print axioms TIO.DynamicPriceCompetition.figure_6_2
#print axioms TIO.DynamicPriceCompetition.SaSinglePeaked
#print axioms TIO.DynamicPriceCompetition.SaSinglePeaked.mk
#print axioms TIO.DynamicPriceCompetition.SaSinglePeaked.mono
#print axioms TIO.DynamicPriceCompetition.SaSinglePeaked.anti
#print axioms TIO.DynamicPriceCompetition.SaSinglePeaked.isMonopolyPrice
#print axioms TIO.DynamicPriceCompetition.IsSaKinkedEqm
#print axioms TIO.DynamicPriceCompetition.claim_6_2_a
#print axioms TIO.DynamicPriceCompetition.saExpDemand
#print axioms TIO.DynamicPriceCompetition.saExpDemand_hasDerivAt
#print axioms TIO.DynamicPriceCompetition.saSinglePeaked_exp
#print axioms TIO.DynamicPriceCompetition.saExpDemand_pos
#print axioms TIO.DynamicPriceCompetition.saExpDemand_strictAnti
#print axioms TIO.DynamicPriceCompetition.claim_6_2_a_instance
#print axioms TIO.DynamicPriceCompetition.sa_monopolyPrice_pos
#print axioms TIO.DynamicPriceCompetition.claim_6_2_b
#print axioms TIO.DynamicPriceCompetition.claim_6_2_b_down
#print axioms TIO.DynamicPriceCompetition.claim_6_2_b_instance
#print axioms TIO.DynamicPriceCompetition.claim_6_2_b_large_increase
#print axioms TIO.DynamicPriceCompetition.saCVObjective
#print axioms TIO.DynamicPriceCompetition.footnote_6_11
#print axioms TIO.DynamicPriceCompetition.footnote_6_11_quantity
#print axioms TIO.DynamicPriceCompetition.footnote_6_11_cournot
#print axioms TIO.DynamicPriceCompetition.footnote_6_11_competitive
#print axioms TIO.DynamicPriceCompetition.footnote_6_11_collusive
#print axioms TIO.DynamicPriceCompetition.MsAlloc
#print axioms TIO.DynamicPriceCompetition.MsAlloc.mk
#print axioms TIO.DynamicPriceCompetition.MsAlloc.p
#print axioms TIO.DynamicPriceCompetition.MsAlloc.s₁
#print axioms TIO.DynamicPriceCompetition.MsAlloc.s₂
#print axioms TIO.DynamicPriceCompetition.msProfit
#print axioms TIO.DynamicPriceCompetition.IsMsFeasible
#print axioms TIO.DynamicPriceCompetition.IsMsEfficient
#print axioms TIO.DynamicPriceCompetition.msObjective
#print axioms TIO.DynamicPriceCompetition.MsSetting
#print axioms TIO.DynamicPriceCompetition.MsSetting.mk
#print axioms TIO.DynamicPriceCompetition.MsSetting.cost_lt
#print axioms TIO.DynamicPriceCompetition.MsSetting.hasDeriv
#print axioms TIO.DynamicPriceCompetition.MsSetting.concave₁
#print axioms TIO.DynamicPriceCompetition.MsSetting.concave₂
#print axioms TIO.DynamicPriceCompetition.MsSetting.demand_nonneg
#print axioms TIO.DynamicPriceCompetition.MsSetting.monopoly₁
#print axioms TIO.DynamicPriceCompetition.MsSetting.monopoly₂
#print axioms TIO.DynamicPriceCompetition.MsSetting.profit₂_pos
#print axioms TIO.DynamicPriceCompetition.msProfit_eq
#print axioms TIO.DynamicPriceCompetition.ms_phi_sub
#print axioms TIO.DynamicPriceCompetition.ms_phi_hasDerivAt
#print axioms TIO.DynamicPriceCompetition.ms_continuous
#print axioms TIO.DynamicPriceCompetition.ms_phi_continuous
#print axioms TIO.DynamicPriceCompetition.ms_pos_of_phi₂_pos
#print axioms TIO.DynamicPriceCompetition.ms_phi₂_lt_phi₁
#print axioms TIO.DynamicPriceCompetition.exercise_6_1_contract
#print axioms TIO.DynamicPriceCompetition.ms_tangent
#print axioms TIO.DynamicPriceCompetition.ms_deriv_anti
#print axioms TIO.DynamicPriceCompetition.ms_deriv_eq_zero_of_max
#print axioms TIO.DynamicPriceCompetition.ms_lt_of_deriv_neg
#print axioms TIO.DynamicPriceCompetition.ms_lt_of_deriv_pos
#print axioms TIO.DynamicPriceCompetition.ms_mono_left
#print axioms TIO.DynamicPriceCompetition.ms_anti_right
#print axioms TIO.DynamicPriceCompetition.ms_feasible_bound
#print axioms TIO.DynamicPriceCompetition.ms_feasible_of
#print axioms TIO.DynamicPriceCompetition.eq_6_1
#print axioms TIO.DynamicPriceCompetition.ms_objective_eq
#print axioms TIO.DynamicPriceCompetition.ms_inv_convex
#print axioms TIO.DynamicPriceCompetition.exercise_6_1_i
#print axioms TIO.DynamicPriceCompetition.ms_objective_hasDerivAt
#print axioms TIO.DynamicPriceCompetition.ms_foc_eq
#print axioms TIO.DynamicPriceCompetition.ms_objective_pm₂_pos
#print axioms TIO.DynamicPriceCompetition.ms_efficient_interior
#print axioms TIO.DynamicPriceCompetition.exercise_6_1_i_foc
#print axioms TIO.DynamicPriceCompetition.exercise_6_1_ii
#print axioms TIO.DynamicPriceCompetition.exercise_6_1_i_pm
#print axioms TIO.DynamicPriceCompetition.exercise_6_1_i_bounds
#print axioms TIO.DynamicPriceCompetition.ms_profit₁_le_monopoly
#print axioms TIO.DynamicPriceCompetition.ms_objective_le_of
#print axioms TIO.DynamicPriceCompetition.exercise_6_1_i_exists
#print axioms TIO.DynamicPriceCompetition.exercise_6_1_iii_share
#print axioms TIO.DynamicPriceCompetition.exercise_6_1_iii
#print axioms TIO.DynamicPriceCompetition.exercise_6_1_iii_zero
#print axioms TIO.DynamicPriceCompetition.exercise_6_1_iii_top
#print axioms TIO.DynamicPriceCompetition.msValues
#print axioms TIO.DynamicPriceCompetition.msFrontier
#print axioms TIO.DynamicPriceCompetition.ms_values_bdd
#print axioms TIO.DynamicPriceCompetition.ms_le_frontier
#print axioms TIO.DynamicPriceCompetition.ms_frontier_eq
#print axioms TIO.DynamicPriceCompetition.ms_efficient_of_frontier
#print axioms TIO.DynamicPriceCompetition.ms_line_le_frontier
#print axioms TIO.DynamicPriceCompetition.ms_frontier_eq_objective
#print axioms TIO.DynamicPriceCompetition.ms_frontier_strict_aux
#print axioms TIO.DynamicPriceCompetition.exercise_6_1_iv
#print axioms TIO.DynamicPriceCompetition.exercise_6_1_iv_convex
#print axioms TIO.DynamicPriceCompetition.exercise_6_1_iv_envelope
#print axioms TIO.DynamicPriceCompetition.exercise_6_1_iv_slope
#print axioms TIO.DynamicPriceCompetition.figure_6_7
#print axioms TIO.DynamicPriceCompetition.exercise_6_1_iv_drastic
#print axioms TIO.DynamicPriceCompetition.exercise_6_1_v
#print axioms TIO.DynamicPriceCompetition.ErAlloc
#print axioms TIO.DynamicPriceCompetition.ErAlloc.mk
#print axioms TIO.DynamicPriceCompetition.ErAlloc.p₁
#print axioms TIO.DynamicPriceCompetition.ErAlloc.q₁
#print axioms TIO.DynamicPriceCompetition.ErAlloc.p₂
#print axioms TIO.DynamicPriceCompetition.ErAlloc.q₂
#print axioms TIO.DynamicPriceCompetition.IsErFeasible
#print axioms TIO.DynamicPriceCompetition.erProfit
#print axioms TIO.DynamicPriceCompetition.IsErParetoEfficient
#print axioms TIO.DynamicPriceCompetition.exercise_6_1_vi_raise
#print axioms TIO.DynamicPriceCompetition.exercise_6_1_vi
#print axioms TIO.DynamicPriceCompetition.msLinDemand
#print axioms TIO.DynamicPriceCompetition.msLin_concave
#print axioms TIO.DynamicPriceCompetition.msLin_monopoly
#print axioms TIO.DynamicPriceCompetition.msSetting_linear
#print axioms TIO.DynamicPriceCompetition.msSetting_linear_drastic
#print axioms TIO.DynamicPriceCompetition.msLin_pareto_instance
#print axioms TIO.DynamicPriceCompetition.SgPrice
#print axioms TIO.DynamicPriceCompetition.SgHist
#print axioms TIO.DynamicPriceCompetition.SgProfile
#print axioms TIO.DynamicPriceCompetition.sgValue
#print axioms TIO.DynamicPriceCompetition.IsSgPerfect
#print axioms TIO.DynamicPriceCompetition.IsSgFinitePerfect
#print axioms TIO.DynamicPriceCompetition.sgTrigger
#print axioms TIO.DynamicPriceCompetition.sgDiscount
#print axioms TIO.DynamicPriceCompetition.sg_discount
#print axioms TIO.DynamicPriceCompetition.sg_bound
#print axioms TIO.DynamicPriceCompetition.sg_stage_const
#print axioms TIO.DynamicPriceCompetition.sg_stage_undercut
#print axioms TIO.DynamicPriceCompetition.sg_stage_cost
#print axioms TIO.DynamicPriceCompetition.sg_stage_lead
#print axioms TIO.DynamicPriceCompetition.sg_stage_sum_le
#print axioms TIO.DynamicPriceCompetition.sg_osPath_add
#print axioms TIO.DynamicPriceCompetition.claim_6_3_a
#print axioms TIO.DynamicPriceCompetition.sg_nashReversion_const
#print axioms TIO.DynamicPriceCompetition.claim_6_3_b
#print axioms TIO.DynamicPriceCompetition.footnote_6_13
#print axioms TIO.DynamicPriceCompetition.sg_trigger_value
#print axioms TIO.DynamicPriceCompetition.claim_6_3_c
#print axioms TIO.DynamicPriceCompetition.sg_deviation_le
#print axioms TIO.DynamicPriceCompetition.claim_6_3_d
#print axioms TIO.DynamicPriceCompetition.claim_6_3_d_profit
#print axioms TIO.DynamicPriceCompetition.sg_value_nonneg
#print axioms TIO.DynamicPriceCompetition.claim_6_3_f
#print axioms TIO.DynamicPriceCompetition.footnote_6_14
#print axioms TIO.DynamicPriceCompetition.claim_6_3_e
#print axioms TIO.DynamicPriceCompetition.exercise_6_2
#print axioms TIO.DynamicPriceCompetition.figure_6_3
#print axioms TIO.DynamicPriceCompetition.sgAltPath
#print axioms TIO.DynamicPriceCompetition.exercise_6_2_answer_identity
#print axioms TIO.DynamicPriceCompetition.exercise_6_2_answer_limit
#print axioms TIO.DynamicPriceCompetition.sg_share_approx
#print axioms TIO.DynamicPriceCompetition.exercise_6_2_answer_approx
#print axioms TIO.DynamicPriceCompetition.exercise_6_3
#print axioms TIO.DynamicPriceCompetition.exercise_6_3_gain
#print axioms TIO.DynamicPriceCompetition.exercise_6_3_printed_gain
#print axioms TIO.DynamicPriceCompetition.sg_minimax
#print axioms TIO.DynamicPriceCompetition.claim_6_3_g
#print axioms TIO.DynamicPriceCompetition.claim_6_3_h
#print axioms TIO.DynamicPriceCompetition.sg_instance
#print axioms TIO.DynamicPriceCompetition.sgInstPm
#print axioms TIO.DynamicPriceCompetition.sg_instance_claims
#print axioms TIO.DynamicPriceCompetition.claim_6_3_i
#print axioms TIO.DynamicPriceCompetition.claim_6_3_i_profit
#print axioms TIO.DynamicPriceCompetition.claim_6_3_i_monotone
#print axioms TIO.DynamicPriceCompetition.sgaLagRival
#print axioms TIO.DynamicPriceCompetition.sgaLagValue
#print axioms TIO.DynamicPriceCompetition.sga_lag_stage
#print axioms TIO.DynamicPriceCompetition.sga_inv_sqrt_two
#print axioms TIO.DynamicPriceCompetition.claim_6_3_j
#print axioms TIO.DynamicPriceCompetition.rsV
#print axioms TIO.DynamicPriceCompetition.sga_rs_value_tsum
#print axioms TIO.DynamicPriceCompetition.sga_rs_full_value
#print axioms TIO.DynamicPriceCompetition.RsNoUndercut
#print axioms TIO.DynamicPriceCompetition.IsRsSustainable
#print axioms TIO.DynamicPriceCompetition.sga_rs_ic
#print axioms TIO.DynamicPriceCompetition.sga_rs_state_iff
#print axioms TIO.DynamicPriceCompetition.rsK
#print axioms TIO.DynamicPriceCompetition.rsDelta0
#print axioms TIO.DynamicPriceCompetition.sga_rsK
#print axioms TIO.DynamicPriceCompetition.eq_6_6
#print axioms TIO.DynamicPriceCompetition.eq_6_7
#print axioms TIO.DynamicPriceCompetition.eq_6_2
#print axioms TIO.DynamicPriceCompetition.eq_6_3
#print axioms TIO.DynamicPriceCompetition.eq_6_4
#print axioms TIO.DynamicPriceCompetition.claim_6_3_k
#print axioms TIO.DynamicPriceCompetition.claim_6_3_k_boundary
#print axioms TIO.DynamicPriceCompetition.claim_6_3_k_fail
#print axioms TIO.DynamicPriceCompetition.eq_6_5_prime
#print axioms TIO.DynamicPriceCompetition.eq_6_6_prime
#print axioms TIO.DynamicPriceCompetition.eq_6_7_prime
#print axioms TIO.DynamicPriceCompetition.footnote_6_17
#print axioms TIO.DynamicPriceCompetition.footnote_6_17_other_root
#print axioms TIO.DynamicPriceCompetition.footnote_6_18
#print axioms TIO.DynamicPriceCompetition.claim_6_3_l
#print axioms TIO.DynamicPriceCompetition.claim_6_3_m
#print axioms TIO.DynamicPriceCompetition.claim_6_3_m_endpoint
#print axioms TIO.DynamicPriceCompetition.sga_lin_facts
#print axioms TIO.DynamicPriceCompetition.sgaC0
#print axioms TIO.DynamicPriceCompetition.claim_6_3_m_example
#print axioms TIO.DynamicPriceCompetition.claim_6_3_m_endpoint_example
#print axioms TIO.DynamicPriceCompetition.growU
#print axioms TIO.DynamicPriceCompetition.IsGrowPerfect
#print axioms TIO.DynamicPriceCompetition.sga_stage_scale
#print axioms TIO.DynamicPriceCompetition.sga_grow_value
#print axioms TIO.DynamicPriceCompetition.sga_grow_perfect_iff
#print axioms TIO.DynamicPriceCompetition.exercise_6_4
#print axioms TIO.DynamicPriceCompetition.exercise_6_4_answer
#print axioms TIO.DynamicPriceCompetition.exercise_6_4_ii
#print axioms TIO.DynamicPriceCompetition.exercise_6_4_instance
#print axioms TIO.DynamicPriceCompetition.mm_split
#print axioms TIO.DynamicPriceCompetition.mm_tail
#print axioms TIO.DynamicPriceCompetition.mm_const_tail
#print axioms TIO.DynamicPriceCompetition.mmLagRival
#print axioms TIO.DynamicPriceCompetition.mmLagValue
#print axioms TIO.DynamicPriceCompetition.mm_lag_conform
#print axioms TIO.DynamicPriceCompetition.mm_lag_undercut
#print axioms TIO.DynamicPriceCompetition.mm_lag_necessary
#print axioms TIO.DynamicPriceCompetition.mm_lag_sufficient
#print axioms TIO.DynamicPriceCompetition.mm_lag_iff
#print axioms TIO.DynamicPriceCompetition.mmPeriod
#print axioms TIO.DynamicPriceCompetition.mmValue
#print axioms TIO.DynamicPriceCompetition.mm_period_bound
#print axioms TIO.DynamicPriceCompetition.mm_period_le
#print axioms TIO.DynamicPriceCompetition.mm_period_conform
#print axioms TIO.DynamicPriceCompetition.mmMeet5
#print axioms TIO.DynamicPriceCompetition.mm_meet5_bound
#print axioms TIO.DynamicPriceCompetition.mmMulti5
#print axioms TIO.DynamicPriceCompetition.mmSingle5
#print axioms TIO.DynamicPriceCompetition.mm_even_tail
#print axioms TIO.DynamicPriceCompetition.mm5_conform
#print axioms TIO.DynamicPriceCompetition.mm5_multi_iff
#print axioms TIO.DynamicPriceCompetition.mm5_single_value
#print axioms TIO.DynamicPriceCompetition.mm5_single_iff
#print axioms TIO.DynamicPriceCompetition.mm_series
#print axioms TIO.DynamicPriceCompetition.claim_6_3_n
#print axioms TIO.DynamicPriceCompetition.eq_6_8
#print axioms TIO.DynamicPriceCompetition.mm_root_six_nine
#print axioms TIO.DynamicPriceCompetition.eq_6_9
#print axioms TIO.DynamicPriceCompetition.claim_6_3_n_multimarket
#print axioms TIO.DynamicPriceCompetition.claim_6_3_o
#print axioms TIO.DynamicPriceCompetition.claim_6_3_p
#print axioms TIO.DynamicPriceCompetition.mmMeet6
#print axioms TIO.DynamicPriceCompetition.mm_meet6_bound
#print axioms TIO.DynamicPriceCompetition.mmMulti6
#print axioms TIO.DynamicPriceCompetition.mmSingle6
#print axioms TIO.DynamicPriceCompetition.mm6_conform
#print axioms TIO.DynamicPriceCompetition.mm_root_six_six
#print axioms TIO.DynamicPriceCompetition.mm6_multi_iff
#print axioms TIO.DynamicPriceCompetition.mm6_single_value
#print axioms TIO.DynamicPriceCompetition.exercise_6_6_i
#print axioms TIO.DynamicPriceCompetition.exercise_6_6_ii
#print axioms TIO.DynamicPriceCompetition.exercise_6_6_ii_answer
#print axioms TIO.DynamicPriceCompetition.esProfit₁
#print axioms TIO.DynamicPriceCompetition.esProfit₂
#print axioms TIO.DynamicPriceCompetition.esStage
#print axioms TIO.DynamicPriceCompetition.es_profit₁_form
#print axioms TIO.DynamicPriceCompetition.es_profit₂_form
#print axioms TIO.DynamicPriceCompetition.es_bound_aux
#print axioms TIO.DynamicPriceCompetition.es_stage_bound
#print axioms TIO.DynamicPriceCompetition.es_stage_update
#print axioms TIO.DynamicPriceCompetition.es_bertrand
#print axioms TIO.DynamicPriceCompetition.es_profit_lt_gt
#print axioms TIO.DynamicPriceCompetition.es_stage_nash
#print axioms TIO.DynamicPriceCompetition.esLowShare
#print axioms TIO.DynamicPriceCompetition.exercise_6_5
#print axioms TIO.DynamicPriceCompetition.exercise_6_5_set
#print axioms TIO.DynamicPriceCompetition.footnote_6_54
#print axioms TIO.DynamicPriceCompetition.footnote_6_54_counterexample
#print axioms TIO.DynamicPriceCompetition.es_instance
#print axioms TIO.DynamicPriceCompetition.footnote_6_54_counterexample_instance
#print axioms TIO.DynamicPriceCompetition.exercise_6_5_instance
#print axioms TIO.DynamicPriceCompetition.footnote_6_21
#print axioms TIO.DynamicPriceCompetition.esTurns
#print axioms TIO.DynamicPriceCompetition.exercise_6_5_turns
#print axioms TIO.DynamicPriceCompetition.srValue
#print axioms TIO.DynamicPriceCompetition.IsSrPerfect
#print axioms TIO.DynamicPriceCompetition.claim_6_3_r
#print axioms TIO.DynamicPriceCompetition.spMarkovValue
#print axioms TIO.DynamicPriceCompetition.sp_mulVec_abs_le
#print axioms TIO.DynamicPriceCompetition.sp_summable
#print axioms TIO.DynamicPriceCompetition.sp_bellman
#print axioms TIO.DynamicPriceCompetition.spChain
#print axioms TIO.DynamicPriceCompetition.spReward
#print axioms TIO.DynamicPriceCompetition.spChainInf
#print axioms TIO.DynamicPriceCompetition.spChain_mem
#print axioms TIO.DynamicPriceCompetition.spChainInf_mem
#print axioms TIO.DynamicPriceCompetition.sp_chain_down
#print axioms TIO.DynamicPriceCompetition.sp_chain_count
#print axioms TIO.DynamicPriceCompetition.sp_chain_zero
#print axioms TIO.DynamicPriceCompetition.sp_chain_values
#print axioms TIO.DynamicPriceCompetition.spPow
#print axioms TIO.DynamicPriceCompetition.spPow_top
#print axioms TIO.DynamicPriceCompetition.spPow_natCast
#print axioms TIO.DynamicPriceCompetition.spVplus
#print axioms TIO.DynamicPriceCompetition.spVminus
#print axioms TIO.DynamicPriceCompetition.sp_values
#print axioms TIO.DynamicPriceCompetition.spPow_nonneg
#print axioms TIO.DynamicPriceCompetition.spPow_le_one
#print axioms TIO.DynamicPriceCompetition.spPow_anti
#print axioms TIO.DynamicPriceCompetition.spPow_strictAnti
#print axioms TIO.DynamicPriceCompetition.spDen
#print axioms TIO.DynamicPriceCompetition.spDen_pos
#print axioms TIO.DynamicPriceCompetition.spPriceVplus
#print axioms TIO.DynamicPriceCompetition.spPriceVminus
#print axioms TIO.DynamicPriceCompetition.eq_6_10
#print axioms TIO.DynamicPriceCompetition.eq_6_11
#print axioms TIO.DynamicPriceCompetition.eq_6_14
#print axioms TIO.DynamicPriceCompetition.eq_6_14_value
#print axioms TIO.DynamicPriceCompetition.eq_6_15
#print axioms TIO.DynamicPriceCompetition.SpIC
#print axioms TIO.DynamicPriceCompetition.eq_6_13
#print axioms TIO.DynamicPriceCompetition.eq_6_13_alpha_one
#print axioms TIO.DynamicPriceCompetition.sp_ic_iff_d
#print axioms TIO.DynamicPriceCompetition.eq_6_16
#print axioms TIO.DynamicPriceCompetition.claim_6_7_a
#print axioms TIO.DynamicPriceCompetition.sp_stage_rival
#print axioms TIO.DynamicPriceCompetition.spContinuation
#print axioms TIO.DynamicPriceCompetition.spCollusiveDev
#print axioms TIO.DynamicPriceCompetition.spPunishDev
#print axioms TIO.DynamicPriceCompetition.IsSpOneShot
#print axioms TIO.DynamicPriceCompetition.IsSpEquilibrium
#print axioms TIO.DynamicPriceCompetition.claim_6_7_b
#print axioms TIO.DynamicPriceCompetition.sp_dev_stay
#print axioms TIO.DynamicPriceCompetition.sp_dev_under
#print axioms TIO.DynamicPriceCompetition.sp_dev_over
#print axioms TIO.DynamicPriceCompetition.sp_price_pos
#print axioms TIO.DynamicPriceCompetition.sp_ic_necessary
#print axioms TIO.DynamicPriceCompetition.eq_6_12
#print axioms TIO.DynamicPriceCompetition.sp_equilibrium_iff
#print axioms TIO.DynamicPriceCompetition.footnote_6_45
#print axioms TIO.DynamicPriceCompetition.spRHS
#print axioms TIO.DynamicPriceCompetition.claim_6_7_c
#print axioms TIO.DynamicPriceCompetition.claim_6_7_c_strict
#print axioms TIO.DynamicPriceCompetition.claim_6_7_d
#print axioms TIO.DynamicPriceCompetition.claim_6_7_e
#print axioms TIO.DynamicPriceCompetition.claim_6_7_e_none
#print axioms TIO.DynamicPriceCompetition.claim_6_7_e_max
#print axioms TIO.DynamicPriceCompetition.claim_6_7_f
#print axioms TIO.DynamicPriceCompetition.claim_6_7_f_deterministic
#print axioms TIO.DynamicPriceCompetition.claim_6_7_g
#print axioms TIO.DynamicPriceCompetition.claim_6_7_g_finite
#print axioms TIO.DynamicPriceCompetition.claim_6_7_g_boundary
#print axioms TIO.DynamicPriceCompetition.spRandWeights
#print axioms TIO.DynamicPriceCompetition.sp_rand_weights_sum
#print axioms TIO.DynamicPriceCompetition.spRandVplus
#print axioms TIO.DynamicPriceCompetition.spRandVminus
#print axioms TIO.DynamicPriceCompetition.footnote_6_46_values
#print axioms TIO.DynamicPriceCompetition.sp_rand_rhs
#print axioms TIO.DynamicPriceCompetition.footnote_6_46_equilibrium_iff
#print axioms TIO.DynamicPriceCompetition.footnote_6_46
#print axioms TIO.DynamicPriceCompetition.footnote_6_46_optimal
#print axioms TIO.DynamicPriceCompetition.exercise_6_8
#print axioms TIO.DynamicPriceCompetition.exercise_6_8_some
#print axioms TIO.DynamicPriceCompetition.exercise_6_8_exceed
#print axioms TIO.DynamicPriceCompetition.exercise_6_8_two_thirds
#print axioms TIO.DynamicPriceCompetition.exercise_6_8_T_one
#print axioms TIO.DynamicPriceCompetition.exercise_6_8_two_periods
#print axioms TIO.DynamicPriceCompetition.exercise_6_8_instance
#print axioms TIO.DynamicPriceCompetition.spQProfit
#print axioms TIO.DynamicPriceCompetition.spQSym
#print axioms TIO.DynamicPriceCompetition.spQWar
#print axioms TIO.DynamicPriceCompetition.IsSpCournot
#print axioms TIO.DynamicPriceCompetition.spQProfit_eq
#print axioms TIO.DynamicPriceCompetition.sp_q_punish_optimal
#print axioms TIO.DynamicPriceCompetition.sp_vplus_closed
#print axioms TIO.DynamicPriceCompetition.exercise_6_9_i
#print axioms TIO.DynamicPriceCompetition.spQDev
#print axioms TIO.DynamicPriceCompetition.exercise_6_9_ii
#print axioms TIO.DynamicPriceCompetition.exercise_6_9_iii_flat
#print axioms TIO.DynamicPriceCompetition.exercise_6_9_iii_temptation
#print axioms TIO.DynamicPriceCompetition.sp_cdf_dirac_one
#print axioms TIO.DynamicPriceCompetition.exercise_6_9_iii_noiseless
#print axioms TIO.DynamicPriceCompetition.exercise_6_9_iii_noiseless_qm
#print axioms TIO.DynamicPriceCompetition.exercise_6_9_iii_noiseless_instance
#print axioms TIO.DynamicPriceCompetition.IsSpMLRP
#print axioms TIO.DynamicPriceCompetition.footnote_6_47_instance
#print axioms TIO.DynamicPriceCompetition.spUnitDemand
#print axioms TIO.DynamicPriceCompetition.spUnitDemand_nonneg
#print axioms TIO.DynamicPriceCompetition.sp_unit_dev_lt
#print axioms TIO.DynamicPriceCompetition.sp_unit_dev_gt
#print axioms TIO.DynamicPriceCompetition.footnote_6_44_a
#print axioms TIO.DynamicPriceCompetition.spClockPay
#print axioms TIO.DynamicPriceCompetition.spClock
#print axioms TIO.DynamicPriceCompetition.spClockPay_nonneg
#print axioms TIO.DynamicPriceCompetition.spClockPay_le
#print axioms TIO.DynamicPriceCompetition.spClockPay_cost
#print axioms TIO.DynamicPriceCompetition.sp_fin2_sub
#print axioms TIO.DynamicPriceCompetition.spClock_update_self
#print axioms TIO.DynamicPriceCompetition.footnote_6_44_b
#print axioms TIO.DynamicPriceCompetition.spRot
#print axioms TIO.DynamicPriceCompetition.footnote_6_44_c
#print axioms TIO.DynamicPriceCompetition.sp_instance
#print axioms TIO.DynamicPriceCompetition.footnote_6_46_instance
#print axioms TIO.DynamicPriceCompetition.sp_q_cournot_instance
#print axioms TIO.DynamicPriceCompetition.IsAmReaction
#print axioms TIO.DynamicPriceCompetition.AmHist
#print axioms TIO.DynamicPriceCompetition.IsAmBehaviour
#print axioms TIO.DynamicPriceCompetition.amMarkov
#print axioms TIO.DynamicPriceCompetition.amReward
#print axioms TIO.DynamicPriceCompetition.amJ
#print axioms TIO.DynamicPriceCompetition.amPayoff
#print axioms TIO.DynamicPriceCompetition.amJM
#print axioms TIO.DynamicPriceCompetition.amValue
#print axioms TIO.DynamicPriceCompetition.IsAmBestReply
#print axioms TIO.DynamicPriceCompetition.IsAmMPE
#print axioms TIO.DynamicPriceCompetition.am_wavg_abs_le
#print axioms TIO.DynamicPriceCompetition.am_wavg_le
#print axioms TIO.DynamicPriceCompetition.am_wavg_add_const
#print axioms TIO.DynamicPriceCompetition.amBound
#print axioms TIO.DynamicPriceCompetition.amReward_abs_le
#print axioms TIO.DynamicPriceCompetition.amJ_succ_sub
#print axioms TIO.DynamicPriceCompetition.amJ_tendsto
#print axioms TIO.DynamicPriceCompetition.amMarkov_behaviour
#print axioms TIO.DynamicPriceCompetition.amJ_markov
#print axioms TIO.DynamicPriceCompetition.amPayoff_markov
#print axioms TIO.DynamicPriceCompetition.amJM_tendsto
#print axioms TIO.DynamicPriceCompetition.am_bellman
#print axioms TIO.DynamicPriceCompetition.am_value_eq_of_fixed
#print axioms TIO.DynamicPriceCompetition.amJ_le_of_super
#print axioms TIO.DynamicPriceCompetition.amPayoff_le_of_super
#print axioms TIO.DynamicPriceCompetition.amOneDev
#print axioms TIO.DynamicPriceCompetition.amOneDev_behaviour
#print axioms TIO.DynamicPriceCompetition.amJ_oneDev_cons
#print axioms TIO.DynamicPriceCompetition.amPayoff_oneDev
#print axioms TIO.DynamicPriceCompetition.claim_6_7_h
#print axioms TIO.DynamicPriceCompetition.claim_6_4_b
#print axioms TIO.DynamicPriceCompetition.amJ_mul
#print axioms TIO.DynamicPriceCompetition.amPayoff_mul
#print axioms TIO.DynamicPriceCompetition.amBestReply_mul_iff
#print axioms TIO.DynamicPriceCompetition.amPure
#print axioms TIO.DynamicPriceCompetition.amPure_reaction
#print axioms TIO.DynamicPriceCompetition.amPure_sum
#print axioms TIO.DynamicPriceCompetition.claim_6_4_a
#print axioms TIO.DynamicPriceCompetition.amW
#print axioms TIO.DynamicPriceCompetition.amW_rel
#print axioms TIO.DynamicPriceCompetition.IsEq617
#print axioms TIO.DynamicPriceCompetition.eq_6_17_value
#print axioms TIO.DynamicPriceCompetition.isEq617_of
#print axioms TIO.DynamicPriceCompetition.claim_6_7_i
#print axioms TIO.DynamicPriceCompetition.eq_6_17_printed_counterexample
#print axioms TIO.DynamicPriceCompetition.kdPrice
#print axioms TIO.DynamicPriceCompetition.kdProfit
#print axioms TIO.DynamicPriceCompetition.kd36
#print axioms TIO.DynamicPriceCompetition.kd_profit_36
#print axioms TIO.DynamicPriceCompetition.kdProfit_eq
#print axioms TIO.DynamicPriceCompetition.table_6_1
#print axioms TIO.DynamicPriceCompetition.kdReaction
#print axioms TIO.DynamicPriceCompetition.kdReaction_reaction
#print axioms TIO.DynamicPriceCompetition.kdA
#print axioms TIO.DynamicPriceCompetition.kdAlpha
#print axioms TIO.DynamicPriceCompetition.kdW1
#print axioms TIO.DynamicPriceCompetition.kdV
#print axioms TIO.DynamicPriceCompetition.kdWv
#print axioms TIO.DynamicPriceCompetition.kdA_rel
#print axioms TIO.DynamicPriceCompetition.kdW1_rel
#print axioms TIO.DynamicPriceCompetition.kdAlpha_mem
#print axioms TIO.DynamicPriceCompetition.kd_key
#print axioms TIO.DynamicPriceCompetition.kd_eq617
#print axioms TIO.DynamicPriceCompetition.kd_mpe36
#print axioms TIO.DynamicPriceCompetition.exercise_6_10
#print axioms TIO.DynamicPriceCompetition.claim_6_4_c
#print axioms TIO.DynamicPriceCompetition.exercise_6_10_values
#print axioms TIO.DynamicPriceCompetition.exercise_6_10_alpha_unique
#print axioms TIO.DynamicPriceCompetition.exercise_6_10_alpha
#print axioms TIO.DynamicPriceCompetition.claim_6_4_d
#print axioms TIO.DynamicPriceCompetition.remark_6_4_1
#print axioms TIO.DynamicPriceCompetition.ecReaction
#print axioms TIO.DynamicPriceCompetition.ecX
#print axioms TIO.DynamicPriceCompetition.ecV
#print axioms TIO.DynamicPriceCompetition.ecBeta
#print axioms TIO.DynamicPriceCompetition.ecW0
#print axioms TIO.DynamicPriceCompetition.ecWv
#print axioms TIO.DynamicPriceCompetition.ec_facts
#print axioms TIO.DynamicPriceCompetition.ec_eq617
#print axioms TIO.DynamicPriceCompetition.claim_6_4_e
#print axioms TIO.DynamicPriceCompetition.bsProf
#print axioms TIO.DynamicPriceCompetition.bsProf_of_lt
#print axioms TIO.DynamicPriceCompetition.bsProf_of_gt
#print axioms TIO.DynamicPriceCompetition.bsProf_nonneg
#print axioms TIO.DynamicPriceCompetition.bsProf_ge_half
#print axioms TIO.DynamicPriceCompetition.bsProf_le
#print axioms TIO.DynamicPriceCompetition.mpb_W_ge
#print axioms TIO.DynamicPriceCompetition.mpb_support
#print axioms TIO.DynamicPriceCompetition.claim_6_7_j_case_a
#print axioms TIO.DynamicPriceCompetition.claim_6_7_j_case_a_limit
#print axioms TIO.DynamicPriceCompetition.claim_6_7_j_case_b
#print axioms TIO.DynamicPriceCompetition.claim_6_7_j
#print axioms TIO.DynamicPriceCompetition.mpb_dp
#print axioms TIO.DynamicPriceCompetition.mpb_amW_ge
#print axioms TIO.DynamicPriceCompetition.mpb_least_argmax
#print axioms TIO.DynamicPriceCompetition.claim_6_7_j_asym_case_a
#print axioms TIO.DynamicPriceCompetition.claim_6_7_j_asym_case_b
#print axioms TIO.DynamicPriceCompetition.claim_6_7_j_asym
#print axioms TIO.DynamicPriceCompetition.claim_6_7_j_asym_limit
#print axioms TIO.DynamicPriceCompetition.footnote_6_49
#print axioms TIO.DynamicPriceCompetition.claim_6_7_k_per_firm
#print axioms TIO.DynamicPriceCompetition.claim_6_7_k_table
#print axioms TIO.DynamicPriceCompetition.rsR
#print axioms TIO.DynamicPriceCompetition.rsA
#print axioms TIO.DynamicPriceCompetition.mpbRsV
#print axioms TIO.DynamicPriceCompetition.mpbRsW
#print axioms TIO.DynamicPriceCompetition.rs_cases
#print axioms TIO.DynamicPriceCompetition.exercise_6_11
#print axioms TIO.DynamicPriceCompetition.rsInd12
#print axioms TIO.DynamicPriceCompetition.exercise_6_11_instance
#print axioms TIO.DynamicPriceCompetition.kcSales
#print axioms TIO.DynamicPriceCompetition.kcProfit
#print axioms TIO.DynamicPriceCompetition.kc_values
#print axioms TIO.DynamicPriceCompetition.remark_6_4_1_capacity
#print axioms TIO.DynamicPriceCompetition.repPay
#print axioms TIO.DynamicPriceCompetition.repStage
#print axioms TIO.DynamicPriceCompetition.repPay_gain
#print axioms TIO.DynamicPriceCompetition.repPay_le_four
#print axioms TIO.DynamicPriceCompetition.repPay_fink_nonpos
#print axioms TIO.DynamicPriceCompetition.repStage_bound
#print axioms TIO.DynamicPriceCompetition.figure_6_4
#print axioms TIO.DynamicPriceCompetition.repStage_update
#print axioms TIO.DynamicPriceCompetition.claim_6_5_a
#print axioms TIO.DynamicPriceCompetition.repStage_nash
#print axioms TIO.DynamicPriceCompetition.claim_6_5_b
#print axioms TIO.DynamicPriceCompetition.claim_6_5_c
#print axioms TIO.DynamicPriceCompetition.RepHist
#print axioms TIO.DynamicPriceCompetition.RepStrat
#print axioms TIO.DynamicPriceCompetition.repSwap
#print axioms TIO.DynamicPriceCompetition.repCont
#print axioms TIO.DynamicPriceCompetition.repCrazy
#print axioms TIO.DynamicPriceCompetition.repFink
#print axioms TIO.DynamicPriceCompetition.repSeqOpt
#print axioms TIO.DynamicPriceCompetition.repSwap_swap
#print axioms TIO.DynamicPriceCompetition.repSwap_length
#print axioms TIO.DynamicPriceCompetition.repSwap_prefix
#print axioms TIO.DynamicPriceCompetition.repSwap_prefix_iff
#print axioms TIO.DynamicPriceCompetition.repCrazy_swap
#print axioms TIO.DynamicPriceCompetition.rep_crazy_never_first
#print axioms TIO.DynamicPriceCompetition.repCont_congr
#print axioms TIO.DynamicPriceCompetition.repCont_len
#print axioms TIO.DynamicPriceCompetition.rep_fink_of_opt
#print axioms TIO.DynamicPriceCompetition.rep_backward
#print axioms TIO.DynamicPriceCompetition.repCont_nonpos
#print axioms TIO.DynamicPriceCompetition.repCont_fink_zero
#print axioms TIO.DynamicPriceCompetition.repCrazy_after_fink
#print axioms TIO.DynamicPriceCompetition.claim_6_5_d_eqm
#print axioms TIO.DynamicPriceCompetition.footnote_6_36
#print axioms TIO.DynamicPriceCompetition.rep_fink_payoff
#print axioms TIO.DynamicPriceCompetition.claim_6_5_d
#print axioms TIO.DynamicPriceCompetition.repCrazy_ge
#print axioms TIO.DynamicPriceCompetition.repCrazy_self
#print axioms TIO.DynamicPriceCompetition.claim_6_5_e_guarantee
#print axioms TIO.DynamicPriceCompetition.rep_horizon
#print axioms TIO.DynamicPriceCompetition.claim_6_5_e
#print axioms TIO.DynamicPriceCompetition.claim_6_5_e_date0
#print axioms TIO.DynamicPriceCompetition.claim_6_5_e_instance
#print axioms TIO.DynamicPriceCompetition.repPosterior
#print axioms TIO.DynamicPriceCompetition.RepConsistent
#print axioms TIO.DynamicPriceCompetition.repCrazy_consistent
#print axioms TIO.DynamicPriceCompetition.footnote_6_37
#print axioms TIO.DynamicPriceCompetition.claim_6_5_f_zero
#print axioms TIO.DynamicPriceCompetition.repAlwaysC
#print axioms TIO.DynamicPriceCompetition.claim_6_5_g
#print axioms TIO.DynamicPriceCompetition.repCont_le_fink
#print axioms TIO.DynamicPriceCompetition.footnote_6_39
#print axioms TIO.DynamicPriceCompetition.repTFT
#print axioms TIO.DynamicPriceCompetition.repTFT_ge
#print axioms TIO.DynamicPriceCompetition.repTFT_self
#print axioms TIO.DynamicPriceCompetition.claim_6_5_h_guarantee
#print axioms TIO.DynamicPriceCompetition.repTFT_swap_snoc
#print axioms TIO.DynamicPriceCompetition.repTFT_le
#print axioms TIO.DynamicPriceCompetition.claim_6_5_h_crazy
#print axioms TIO.DynamicPriceCompetition.repFinkFirst
#print axioms TIO.DynamicPriceCompetition.repFinkFirst_cont
#print axioms TIO.DynamicPriceCompetition.claim_6_5_h_forgives
#print axioms TIO.DynamicPriceCompetition.IsFtIndivRational
#print axioms TIO.DynamicPriceCompetition.IsFtFeasible
#print axioms TIO.DynamicPriceCompetition.claim_6_7_m
#print axioms TIO.DynamicPriceCompetition.ftCournot
#print axioms TIO.DynamicPriceCompetition.ftCournot_bound
#print axioms TIO.DynamicPriceCompetition.ftCournot_flood
#print axioms TIO.DynamicPriceCompetition.ftCournot_minimax
#print axioms TIO.DynamicPriceCompetition.claim_6_7_n
#print axioms TIO.DynamicPriceCompetition.ftMixPay
#print axioms TIO.DynamicPriceCompetition.ft_mix_solve
#print axioms TIO.DynamicPriceCompetition.claim_6_7_o
#print axioms TIO.DynamicPriceCompetition.footnote_6_50
#print axioms TIO.DynamicPriceCompetition.claim_6_7_p
#print axioms TIO.DynamicPriceCompetition.claim_6_7_p_loss
#print axioms TIO.DynamicPriceCompetition.ftCournotNash
#print axioms TIO.DynamicPriceCompetition.ftCournotNash_pay
#print axioms TIO.DynamicPriceCompetition.ftCournotNash_nash
#print axioms TIO.DynamicPriceCompetition.claim_6_7_q
#print axioms TIO.DynamicPriceCompetition.ftCournot_sum_le
#print axioms TIO.DynamicPriceCompetition.figure_6_5
#print axioms TIO.DynamicPriceCompetition.ft_instance
#print axioms TIO.DynamicPriceCompetition.ftCoord
#print axioms TIO.DynamicPriceCompetition.figure_6_6
#print axioms TIO.DynamicPriceCompetition.ftCoord_le
#print axioms TIO.DynamicPriceCompetition.ftDL
#print axioms TIO.DynamicPriceCompetition.ftSigma
#print axioms TIO.DynamicPriceCompetition.ftCoord_nash_const
#print axioms TIO.DynamicPriceCompetition.ftSigma_play
#print axioms TIO.DynamicPriceCompetition.ftSigma_cont
#print axioms TIO.DynamicPriceCompetition.claim_6_7_s
#print axioms TIO.DynamicPriceCompetition.claim_6_7_v
#print axioms TIO.DynamicPriceCompetition.ftCrazy
#print axioms TIO.DynamicPriceCompetition.ftCrazy_comply
#print axioms TIO.DynamicPriceCompetition.ftCrazy_off
#print axioms TIO.DynamicPriceCompetition.claim_6_7_v_game
#print axioms TIO.DynamicPriceCompetition.claim_6_7_v_game_instance
#print axioms TIO.DynamicPriceCompetition.claim_6_7_v_average
#print axioms TIO.DynamicPriceCompetition.gpUnif
#print axioms TIO.DynamicPriceCompetition.gpUnif_Iic
#print axioms TIO.DynamicPriceCompetition.gpUnif_isProb
#print axioms TIO.DynamicPriceCompetition.gpUnif_cdf
#print axioms TIO.DynamicPriceCompetition.gpUnif_integrable
#print axioms TIO.DynamicPriceCompetition.gpUnif_mean
#print axioms TIO.DynamicPriceCompetition.gpCdf
#print axioms TIO.DynamicPriceCompetition.gpCdf_zero
#print axioms TIO.DynamicPriceCompetition.gpCdf_one
#print axioms TIO.DynamicPriceCompetition.gpCdf_lin
#print axioms TIO.DynamicPriceCompetition.gpUnif_profit
#print axioms TIO.DynamicPriceCompetition.gpUnif_war
#print axioms TIO.DynamicPriceCompetition.gp_ratio_deriv
#print axioms TIO.DynamicPriceCompetition.gp_unif_dwar
#print axioms TIO.DynamicPriceCompetition.gpValue
#print axioms TIO.DynamicPriceCompetition.gpV
#print axioms TIO.DynamicPriceCompetition.GpFeasible
#print axioms TIO.DynamicPriceCompetition.IsGpOptimal
#print axioms TIO.DynamicPriceCompetition.gpV_eq
#print axioms TIO.DynamicPriceCompetition.gp_den_bounds
#print axioms TIO.DynamicPriceCompetition.gp_value_hasDerivAt
#print axioms TIO.DynamicPriceCompetition.exercise_6_9_iii_local_right
#print axioms TIO.DynamicPriceCompetition.exercise_6_9_iii_local_left
#print axioms TIO.DynamicPriceCompetition.exercise_6_9_iii_gt
#print axioms TIO.DynamicPriceCompetition.gpUnif_sym
#print axioms TIO.DynamicPriceCompetition.gpUnif_cournot
#print axioms TIO.DynamicPriceCompetition.gpUnif_dprof
#print axioms TIO.DynamicPriceCompetition.gp_spPow_le
#print axioms TIO.DynamicPriceCompetition.gp_unif_bound
#print axioms TIO.DynamicPriceCompetition.gpWitness
#print axioms TIO.DynamicPriceCompetition.gp_unif_witness
#print axioms TIO.DynamicPriceCompetition.exercise_6_9_iii_counterexample
#print axioms TIO.DynamicPriceCompetition.exercise_6_9_iii_counterexample_optimal
#print axioms TIO.DynamicPriceCompetition.exercise_6_9_iii_counterexample_instance
#print axioms TIO.DynamicPriceCompetition.exercise_6_9_iii_limit
#print axioms TIO.DynamicPriceCompetition.exercise_6_9_iii_limit_optimal
#print axioms TIO.DynamicPriceCompetition.gp_unif_vplus_le
#print axioms TIO.DynamicPriceCompetition.exercise_6_9_iii_kink
#print axioms TIO.DynamicPriceCompetition.gpGauss
#print axioms TIO.DynamicPriceCompetition.gpPhi
#print axioms TIO.DynamicPriceCompetition.gpPhi_eq_integral
#print axioms TIO.DynamicPriceCompetition.gp_phi_continuous
#print axioms TIO.DynamicPriceCompetition.gpPhi_hasDerivAt
#print axioms TIO.DynamicPriceCompetition.gp_phi_neg
#print axioms TIO.DynamicPriceCompetition.gpGauss_isProb
#print axioms TIO.DynamicPriceCompetition.gpGauss_cdf
#print axioms TIO.DynamicPriceCompetition.gpGauss_integrable
#print axioms TIO.DynamicPriceCompetition.gpGauss_mean
#print axioms TIO.DynamicPriceCompetition.gpGauss_profit
#print axioms TIO.DynamicPriceCompetition.gpGauss_sym
#print axioms TIO.DynamicPriceCompetition.gpGauss_war
#print axioms TIO.DynamicPriceCompetition.gpGauss_dwar
#print axioms TIO.DynamicPriceCompetition.gpGauss_dprof
#print axioms TIO.DynamicPriceCompetition.gp_gauss_feasible
#print axioms TIO.DynamicPriceCompetition.gp_gauss_foc
#print axioms TIO.DynamicPriceCompetition.gpPhi_mono
#print axioms TIO.DynamicPriceCompetition.gp_gauss_ivt
#print axioms TIO.DynamicPriceCompetition.gp_gauss_qm_point
#print axioms TIO.DynamicPriceCompetition.gp_gauss_witness
#print axioms TIO.DynamicPriceCompetition.gp_gauss_vplus_le
#print axioms TIO.DynamicPriceCompetition.gp_gauss_locus
#print axioms TIO.DynamicPriceCompetition.exercise_6_9_iii_gauss_gt
#print axioms TIO.DynamicPriceCompetition.exercise_6_9_iii_gauss_limit
#print axioms TIO.DynamicPriceCompetition.exercise_6_9_iii_gauss_limit_optimal
#print axioms TIO.DynamicPriceCompetition.IsGpNoise
#print axioms TIO.DynamicPriceCompetition.IsGpNoise.mk
#print axioms TIO.DynamicPriceCompetition.IsGpNoise.prob
#print axioms TIO.DynamicPriceCompetition.IsGpNoise.integrable
#print axioms TIO.DynamicPriceCompetition.IsGpNoise.mean
#print axioms TIO.DynamicPriceCompetition.IsGpNoise.deriv
#print axioms TIO.DynamicPriceCompetition.IsGpNoise.diff
#print axioms TIO.DynamicPriceCompetition.IsGpNoise.pos
#print axioms TIO.DynamicPriceCompetition.gpNoise
#print axioms TIO.DynamicPriceCompetition.gpNoise_isProb
#print axioms TIO.DynamicPriceCompetition.gpNoise_cdf
#print axioms TIO.DynamicPriceCompetition.gpNoise_integrable
#print axioms TIO.DynamicPriceCompetition.gpNoise_mean
#print axioms TIO.DynamicPriceCompetition.gpNoise_profit
#print axioms TIO.DynamicPriceCompetition.gpNoise_sym
#print axioms TIO.DynamicPriceCompetition.gpNoise_war
#print axioms TIO.DynamicPriceCompetition.gpNoise_dwar
#print axioms TIO.DynamicPriceCompetition.gpNoise_dprof
#print axioms TIO.DynamicPriceCompetition.gp_noise_feasible
#print axioms TIO.DynamicPriceCompetition.gp_noise_foc
#print axioms TIO.DynamicPriceCompetition.gp_noise_ivt
#print axioms TIO.DynamicPriceCompetition.gp_noise_qm_point
#print axioms TIO.DynamicPriceCompetition.gp_noise_witness
#print axioms TIO.DynamicPriceCompetition.gp_noise_vplus_le
#print axioms TIO.DynamicPriceCompetition.gp_noise_locus
#print axioms TIO.DynamicPriceCompetition.exercise_6_9_iii_fullsupport_gt
#print axioms TIO.DynamicPriceCompetition.exercise_6_9_iii_fullsupport_limit
#print axioms TIO.DynamicPriceCompetition.exercise_6_9_iii_fullsupport_limit_optimal
#print axioms TIO.DynamicPriceCompetition.gpU
#print axioms TIO.DynamicPriceCompetition.gpW
#print axioms TIO.DynamicPriceCompetition.gp_noise_on_locus
#print axioms TIO.DynamicPriceCompetition.gp_noise_locus_point
#print axioms TIO.DynamicPriceCompetition.exercise_6_9_iii_fullsupport_exists
#print axioms TIO.DynamicPriceCompetition.gpGauss_eq
#print axioms TIO.DynamicPriceCompetition.gp_gauss_isGpNoise
#print axioms TIO.DynamicPriceCompetition.gp_gauss_tail
#print axioms TIO.DynamicPriceCompetition.exercise_6_9_iii_gauss_exists
#print axioms TIO.DynamicPriceCompetition.exercise_6_9_iii_fullsupport_exists_gt
#print axioms TIO.DynamicPriceCompetition.gp_unif_not_fullsupport
#print axioms TIO.DynamicPriceCompetition.msRationedAt
#print axioms TIO.DynamicPriceCompetition.ms_rationing_consistent
#print axioms TIO.DynamicPriceCompetition.ms_rationing_needed
#print axioms TIO.DynamicPriceCompetition.ms_rationing_residual
#print axioms TIO.DynamicPriceCompetition.exercise_6_1_transfer
