/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOShortRunPriceCompetition.BertrandParadox
import TIOShortRunPriceCompetition.CournotOligopoly
import TIOMonopoly.Pricing
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod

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
