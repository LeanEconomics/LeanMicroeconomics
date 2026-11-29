import TIOShortRunPriceCompetition.BertrandParadox
import MWGSimultaneousMoveGames.Bayesian
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.L2Space
import MWGAdverseSelection.Refinements
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.IntermediateValue
import TIOEntryAccommodationExit.ReviewExercises
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TIOEntryAccommodationExit.WarOfAttrition
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TIOProductDifferentiation.LinearCity
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Static competition under asymmetric information

Tirole, Chapter 9 introduction and §9.1, pp. 361-364, Exercise 9.1 and its answer (p. 384).

* **The model (p. 362).** Linear differentiated duopoly `Dᵢ(pᵢ, pⱼ) = a − b pᵢ + d pⱼ`, firm 2's
  cost `c₂` common knowledge, firm 1's cost `c₁ ∈ {c₁ᴸ, c₁ᴴ}` known only to firm 1,
  prior `x` on `c₁ᴸ`.
  `IsSAIBayesEqm` is the Bayesian equilibrium (footnote 3): each type of firm 1 and firm 2
  (maximising expected profit) play GLOBAL best responses (Chapter 5's `IsBestResp`);
  `isSAIBayesEqm_iff_isBNE` identifies it with MWG's Bayesian Nash equilibrium (Definition 8.E.1)
  of the corresponding Bayesian game when `0 < x < 1`.
* **(9.1)-(9.4)** (`claim_9_1_a`, `eq_9_1`, `eq_9_2`, `claim_9_1_b`, `eq_9_3`, `eq_9_4`,
  `claim_9_1_c`): profit is a concave quadratic in the own price, so the first-order condition
  characterises the unique best response; the Bayesian equilibrium exists, is unique and is given
  by (9.4) and (9.1). Comparative statics `claim_9_1_d`; Figure 9.1 `figure_9_1`.
* **Information exchange (§9.1.1.1).** `footnote_9_6` is a finite-type verifiable-disclosure
  (unravelling) theorem: in every equilibrium every type except possibly the lowest discloses;
  `claim_9_1_e` applies it to the two-type model (the high-cost type reveals).
* **Exercise 9.1** with costs that are general independent square-integrable random variables
  with common mean `cᵉ` and common variance `σ²` (Mathlib `ProbabilityTheory`):
  ex-ante profits `1 + σ²/4` without and `1 + 2σ²/9` with sharing.
* **Auctions (§9.1.1.2)**, `claim_9_1_f`; **Discussion (§9.1.2)**, precise linear-model versions
  `claim_9_1_g`, `claim_9_1_h`, `claim_9_1_i` and footnotes 10, 12, 13.

Departures (all recorded in the corrections file): demand is linear on all of `ℝ²` (Tirole:
"over the relevant range"); the Bayesian equilibrium of the main model is shown for the weaker
condition `d² < 4b²` (Tirole: `0 < d < b`); Exercise 9.1 only uses equal means and variances
(Tirole: a common distribution) and its equilibrium is required at every cost; the informal
§9.1.2 claims are proved in their linear-model versions; the auction's tie rule is an equal split.
-/

namespace TIO.InformationStrategicBehavior

open TIO.ShortRunPriceCompetition

/-! ### The model (p. 362) -/

/-- **The model** (Tirole, §9.1.1, p. 362). Ex post profit
`Πⁱ(pᵢ, pⱼ) = (pᵢ − cᵢ)(a − b pᵢ + d pⱼ)` of a firm with unit cost `c`. -/
def saiProfit (a b d c p q : ℝ) : ℝ := (p - c) * (a - b * p + d * q)

/-- **(9.1)** (Tirole, p. 362). The reaction function `p₁ = (a + d p₂ + b c₁)/(2b)`. -/
noncomputable def saiBR (a b d c q : ℝ) : ℝ := (a + d * q + b * c) / (2 * b)

/-- **The model** (Tirole, p. 362). Firm 1's expected cost `c₁ᵉ ≡ x c₁ᴸ + (1 − x) c₁ᴴ`. -/
def saiExpCost (x cL cH : ℝ) : ℝ := x * cL + (1 - x) * cH

/-- **The model** (Tirole, p. 362). Firm 2's expected profit when firm 1 charges `r.1` if its
cost is low (probability `x`) and `r.2` if it is high. -/
def saiExpProfit2 (a b d c₂ x p₂ : ℝ) (r : ℝ × ℝ) : ℝ :=
  x * saiProfit a b d c₂ p₂ r.1 + (1 - x) * saiProfit a b d c₂ p₂ r.2

/-- **Footnote 3** (Tirole, p. 362). The Bayesian (Bertrand) equilibrium of the model: the
low-cost type charges `pL`, the high-cost type `pH`, firm 2 charges `p₂`; every type of firm 1
best-responds to `p₂` and firm 2 maximises its expected profit. -/
def IsSAIBayesEqm (a b d c₂ cL cH x pL pH p₂ : ℝ) : Prop :=
  IsBestResp (saiProfit a b d cL) p₂ pL ∧ IsBestResp (saiProfit a b d cH) p₂ pH ∧
    IsBestResp (saiExpProfit2 a b d c₂ x) (pL, pH) p₂

/-- **(9.4)** (Tirole, p. 363). Firm 2's equilibrium price as a function of firm 1's expected
cost `cᵉ`: `p₂* = (2ab + 2b²c₂ + ad + bd cᵉ)/(4b² − d²)`. -/
noncomputable def saiP2Star (a b d c₂ ce : ℝ) : ℝ :=
  (2 * a * b + 2 * b ^ 2 * c₂ + a * d + b * d * ce) / (4 * b ^ 2 - d ^ 2)

variable {a b d c c₂ cL cH x : ℝ}

/-- Profit is a concave quadratic in the own price, maximised at the reaction `saiBR`:
`Π(p) = Π(R(q)) − b (p − R(q))²`. -/
theorem saiProfit_eq_sub_sq (hb : b ≠ 0) (p q : ℝ) :
    saiProfit a b d c p q =
      saiProfit a b d c (saiBR a b d c q) q - b * (p - saiBR a b d c q) ^ 2 := by
  unfold saiProfit saiBR
  field_simp
  ring

/-- **Claim** (Tirole, §9.1.1, p. 362). Firm 1's first-order condition: the derivative of
`p ↦ (p − c₁)(a − b p + d p₂)` is `a − 2b p + d p₂ + b c₁`. -/
theorem claim_9_1_a (p q : ℝ) :
    HasDerivAt (fun p => saiProfit a b d c p q) (a - 2 * b * p + d * q + b * c) p := by
  have h1 : HasDerivAt (fun p : ℝ => p - c) 1 p := (hasDerivAt_id p).sub_const c
  have h2 : HasDerivAt (fun p : ℝ => a - b * p + d * q) (-b) p := by
    simpa using ((hasDerivAt_id p).const_mul b).const_sub a |>.add_const (d * q)
  rw [show a - 2 * b * p + d * q + b * c = 1 * (a - b * p + d * q) + (p - c) * -b by ring]
  exact h1.mul h2

/-- **Claim** (Tirole, §9.1.1, p. 362): the first-order condition vanishes exactly at
`saiBR`, and profit is strictly concave (second derivative `−2b < 0`). -/
theorem claim_9_1_a_foc (hb : 0 < b) (p q : ℝ) :
    a - 2 * b * p + d * q + b * c = 0 ↔ p = saiBR a b d c q := by
  unfold saiBR
  rw [eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- **(9.1)** (Tirole, p. 362). `p₁` is a (global) best response to `p₂` iff
`p₁ = (a + d p₂ + b c₁)/(2b)`: the best response exists and is unique. -/
theorem eq_9_1 (hb : 0 < b) (p q : ℝ) :
    IsBestResp (saiProfit a b d c) q p ↔ p = saiBR a b d c q := by
  constructor
  · intro h
    have h1 := h (saiBR a b d c q)
    have e := saiProfit_eq_sub_sq (a := a) (d := d) (c := c) hb.ne' p q
    have h2 : b * (p - saiBR a b d c q) ^ 2 ≤ 0 := by linarith
    have h3 : (p - saiBR a b d c q) ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg (p - saiBR a b d c q)]) (sq_nonneg _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3
    linarith
  · rintro rfl p'
    have e := saiProfit_eq_sub_sq (a := a) (d := d) (c := c) hb.ne' p' q
    nlinarith [sq_nonneg (p' - saiBR a b d c q)]

/-- **Remark after (9.1)** (Tirole, p. 362). `p₁` is an increasing function of firm 1's cost,
whatever price firm 2 is expected to charge. -/
theorem eq_9_1_strictMono (hb : 0 < b) (q : ℝ) : StrictMono fun c => saiBR a b d c q := by
  intro u v huv
  unfold saiBR
  apply div_lt_div_of_pos_right _ (by positivity)
  nlinarith

/-- **(9.2)** (Tirole, p. 362). Firm 1's expected price
`p₁ᵉ ≡ x p₁ᴸ + (1 − x) p₁ᴴ = (a + d p₂* + b c₁ᵉ)/(2b)`. -/
theorem eq_9_2 (q : ℝ) :
    x * saiBR a b d cL q + (1 - x) * saiBR a b d cH q = saiBR a b d (saiExpCost x cL cH) q := by
  unfold saiBR saiExpCost
  ring

/-- **Claim** (Tirole, §9.1.1, p. 362). Firm 2's expected profit
`x(p₂ − c₂)(a − b p₂ + d p₁ᴸ) + (1 − x)(p₂ − c₂)(a − b p₂ + d p₁ᴴ)`
`= (p₂ − c₂)(a − b p₂ + d p₁ᵉ)`. -/
theorem claim_9_1_b (p₂ : ℝ) (r : ℝ × ℝ) :
    saiExpProfit2 a b d c₂ x p₂ r = saiProfit a b d c₂ p₂ (x * r.1 + (1 - x) * r.2) := by
  unfold saiExpProfit2 saiProfit
  ring

/-- **(9.3)** (Tirole, p. 363). `p₂` maximises firm 2's expected profit iff
`p₂ = (a + d p₁ᵉ + b c₂)/(2b)`. -/
theorem eq_9_3 (hb : 0 < b) (pL pH p₂ : ℝ) :
    IsBestResp (saiExpProfit2 a b d c₂ x) (pL, pH) p₂ ↔
      p₂ = saiBR a b d c₂ (x * pL + (1 - x) * pH) := by
  unfold IsBestResp
  simp only [claim_9_1_b]
  exact eq_9_1 hb p₂ _

/-- **Footnote 4** (Tirole, p. 363). Firm 2's expected profit depends on firm 1's strategy only
through firm 1's expected price (a property of the linear structure). -/
theorem footnote_9_4 (r r' : ℝ × ℝ) (h : x * r.1 + (1 - x) * r.2 = x * r'.1 + (1 - x) * r'.2)
    (p₂ : ℝ) : saiExpProfit2 a b d c₂ x p₂ r = saiExpProfit2 a b d c₂ x p₂ r' := by
  rw [claim_9_1_b, claim_9_1_b, h]

/-- **(9.4)** (Tirole, p. 363). With `b > 0` and `d² < 4b²` (implied by Tirole's `0 < d < b`),
`(p₁ᴸ, p₁ᴴ, p₂)` is a Bayesian equilibrium iff `p₂ = p₂*` of (9.4) and each type of firm 1
plays its reaction (9.1) to `p₂*`. -/
theorem eq_9_4 (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (pL pH p₂ : ℝ) :
    IsSAIBayesEqm a b d c₂ cL cH x pL pH p₂ ↔
      p₂ = saiP2Star a b d c₂ (saiExpCost x cL cH) ∧ pL = saiBR a b d cL p₂ ∧
        pH = saiBR a b d cH p₂ := by
  have hden : 4 * b ^ 2 - d ^ 2 ≠ 0 := by linarith
  have h2b : (2 * b) ≠ 0 := by positivity
  unfold IsSAIBayesEqm
  rw [eq_9_1 hb, eq_9_1 hb, eq_9_3 hb]
  unfold saiP2Star saiBR saiExpCost
  constructor
  · rintro ⟨hL, hH, h2⟩
    refine ⟨?_, hL, hH⟩
    rw [eq_div_iff h2b] at hL hH h2
    rw [eq_div_iff hden]
    linear_combination (2 * b) * h2 + (d * x) * hL + (d * (1 - x)) * hH
  · rintro ⟨h2, hL, hH⟩
    refine ⟨hL, hH, ?_⟩
    rw [eq_div_iff h2b] at hL hH
    rw [eq_div_iff hden] at h2
    rw [eq_div_iff h2b]
    have : 2 * b * (2 * b * p₂ - (a + d * (x * pL + (1 - x) * pH) + b * c₂)) = 0 := by
      linear_combination h2 - (d * x) * hL - (d * (1 - x)) * hH
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h2b
    · linarith

/-- **Claim** (Tirole, §9.1.1, p. 363). The Bayesian equilibrium exists and is unique: in Nash
equilibrium `p₂ = p₂*`, (9.2) and (9.3) give `p₁ᵉ` and `p₂*`, and (9.1) then gives `p₁ᴸ`, `p₁ᴴ`;
firm 1's expected price is its reaction (9.2) to `p₂*` at the expected cost. -/
theorem claim_9_1_c (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) :
    ∃! t : ℝ × ℝ × ℝ, IsSAIBayesEqm a b d c₂ cL cH x t.1 t.2.1 t.2.2 ∧
      x * t.1 + (1 - x) * t.2.1 = saiBR a b d (saiExpCost x cL cH) t.2.2 := by
  set p := saiP2Star a b d c₂ (saiExpCost x cL cH)
  refine ⟨(saiBR a b d cL p, saiBR a b d cH p, p), ⟨(eq_9_4 hb hd _ _ _).2 ⟨rfl, rfl, rfl⟩,
    eq_9_2 p⟩, ?_⟩
  rintro ⟨pL, pH, p₂⟩ ⟨h, -⟩
  obtain ⟨h2, hL, hH⟩ := (eq_9_4 hb hd _ _ _).1 h
  simp only at h2 hL hH
  subst h2
  rw [hL, hH]

/-- **Claim** (Tirole, §9.1.1, p. 363). Firm 2's equilibrium price (9.4) is an increasing function
of firm 1's expected cost (here `0 < b`, `0 < d`, `d² < 4b²`; Tirole: `0 < d < b`). -/
theorem claim_9_1_d (hb : 0 < b) (hd0 : 0 < d) (hd : d ^ 2 < 4 * b ^ 2) :
    StrictMono (saiP2Star a b d c₂) := by
  intro u v huv
  unfold saiP2Star
  apply div_lt_div_of_pos_right _ (by linarith)
  nlinarith [mul_pos hb hd0]

/-- **Claim** (Tirole, §9.1.1, p. 363). ... and therefore an increasing function of `1 − x`: firm 2
raises its price when it becomes more likely that firm 1's cost is high. -/
theorem claim_9_1_d_prob (hb : 0 < b) (hd0 : 0 < d) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL < cH)
    {x x' : ℝ} (hx : 1 - x < 1 - x') :
    saiP2Star a b d c₂ (saiExpCost x cL cH) < saiP2Star a b d c₂ (saiExpCost x' cL cH) := by
  apply claim_9_1_d hb hd0 hd
  unfold saiExpCost
  nlinarith

/-- **Footnote 5** (Tirole, p. 363). When the high-cost type reveals its cost (posterior `x' = 0`),
firm 2's price is `(2ab + 2b²c₂ + ad + bd c₁ᴴ)/(4b² − d²)`. -/
theorem footnote_9_5 (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) {pL pH p₂ : ℝ}
    (h : IsSAIBayesEqm a b d c₂ cL cH 0 pL pH p₂) :
    p₂ = (2 * a * b + 2 * b ^ 2 * c₂ + a * d + b * d * cH) / (4 * b ^ 2 - d ^ 2) := by
  rw [((eq_9_4 hb hd _ _ _).1 h).1]
  unfold saiP2Star saiExpCost
  ring_nf

/-- **Figure 9.1** (Tirole, p. 363). Under symmetric information with firm 1's cost `c₁`, the
Bertrand equilibrium (points `B`, `C`) is `(R₁(p₂*(c₁)), p₂*(c₁))`. -/
theorem figure_9_1_full_info (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (c₁ p₁ p₂ : ℝ) :
    IsNashPair (saiProfit a b d c₁) (saiProfit a b d c₂) p₁ p₂ ↔
      p₂ = saiP2Star a b d c₂ c₁ ∧ p₁ = saiBR a b d c₁ p₂ := by
  have key := eq_9_4 (a := a) (c₂ := c₂) (cL := c₁) (cH := c₁) (x := 1) hb hd p₁ p₁ p₂
  have e1 : saiExpCost 1 c₁ c₁ = c₁ := by unfold saiExpCost; ring
  rw [e1] at key
  have hb2 : IsBestResp (saiExpProfit2 a b d c₂ 1) (p₁, p₁) p₂ ↔
      IsBestResp (saiProfit a b d c₂) p₁ p₂ := by
    unfold IsBestResp
    simp only [claim_9_1_b]
    ring_nf
  unfold IsSAIBayesEqm at key
  rw [hb2] at key
  rw [isNashPair_iff_bestResp]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(key.1 ⟨h1, h1, h2⟩).1, (key.1 ⟨h1, h1, h2⟩).2.1⟩
  · rintro ⟨h2, h1⟩
    exact ⟨(key.2 ⟨h2, h1, h1⟩).1, (key.2 ⟨h2, h1, h1⟩).2.2⟩

/-- **Figure 9.1** (Tirole, p. 363). Under asymmetric information everything is "as if" firm 1
had the average reaction curve `R₁ᵉ`: `(p₁ᵉ, p₂*)` is the intersection `A` of `R₂` and `R₁ᵉ`, i.e.
the symmetric-information equilibrium with cost `c₁ᵉ`; the reaction curves shift right with the
cost, so `p₁ᴸ < p₁ᵉ < p₁ᴴ` at height `p₂*` when `0 < x < 1`, and `B` lies below `A` below `C`. -/
theorem figure_9_1 (hb : 0 < b) (hd0 : 0 < d) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL < cH)
    (hx0 : 0 < x) (hx1 : x < 1) {pL pH p₂ : ℝ} (h : IsSAIBayesEqm a b d c₂ cL cH x pL pH p₂) :
    IsNashPair (saiProfit a b d (saiExpCost x cL cH)) (saiProfit a b d c₂)
        (x * pL + (1 - x) * pH) p₂ ∧
      pL < x * pL + (1 - x) * pH ∧ x * pL + (1 - x) * pH < pH ∧
      saiP2Star a b d c₂ cL < p₂ ∧ p₂ < saiP2Star a b d c₂ cH := by
  obtain ⟨h2, hL, hH⟩ := (eq_9_4 hb hd _ _ _).1 h
  have hLH : pL < pH := by rw [hL, hH]; exact eq_9_1_strictMono hb p₂ hc
  have hce : cL < saiExpCost x cL cH ∧ saiExpCost x cL cH < cH := by
    unfold saiExpCost; constructor <;> nlinarith
  refine ⟨?_, by nlinarith, by nlinarith, ?_, ?_⟩
  · rw [figure_9_1_full_info hb hd]
    refine ⟨h2, ?_⟩
    rw [hL, hH]
    exact eq_9_2 p₂
  · rw [h2]; exact claim_9_1_d hb hd0 hd hce.1
  · rw [h2]; exact claim_9_1_d hb hd0 hd hce.2

/-! ### Bridge to MWG's Bayesian Nash equilibrium (footnote 3) -/

/-- Firm 1's cost at type `t` (`true` = low cost `c₁ᴸ`, `false` = high cost `c₁ᴴ`). -/
def saiCost (cL cH : ℝ) (t : Bool) : ℝ := if t then cL else cH

open MWG.SimultaneousMoveGames in
/-- **Footnote 3** (Tirole, p. 362). The model as an MWG Bayesian game (Section 8.E): players
`0` (firm 1) and `1` (firm 2), prices as actions, firm 1's type `true` (low cost, probability `x`)
or `false`; firm 2's type is `false` with probability one. -/
def saiBayesGame (a b d c₂ cL cH x : ℝ) : BayesianGame (Fin 2) (fun _ => ℝ) (fun _ => Bool) where
  prior θ := if θ 1 = false then (if θ 0 then x else 1 - x) else 0
  payoff i s θ := if i = 0 then saiProfit a b d (saiCost cL cH (θ 0)) (s 0) (s 1)
    else saiProfit a b d c₂ (s 1) (s 0)

/-- The decision rules of a candidate equilibrium: firm 1 charges `pL` or `pH` by type, firm 2
charges `p₂`. -/
def saiStrat (pL pH p₂ : ℝ) : Fin 2 → Bool → ℝ := ![fun t => if t then pL else pH, fun _ => p₂]

open MWG.SimultaneousMoveGames in
/-- The MWG game's prior is a probability distribution when `0 ≤ x ≤ 1`. -/
theorem saiBayesGame_isPrior (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (saiBayesGame a b d c₂ cL cH x).IsPrior := by
  constructor
  · intro θ
    simp only [saiBayesGame]
    split_ifs <;> linarith
  · rw [← (piFinTwoEquiv (fun _ => Bool)).symm.sum_comp]
    simp [saiBayesGame, Fintype.sum_prod_type]

open MWG.SimultaneousMoveGames in
theorem saiBayesGame_expectedPayoff_zero (s : Fin 2 → Bool → ℝ) :
    (saiBayesGame a b d c₂ cL cH x).expectedPayoff s 0 =
      x * saiProfit a b d cL (s 0 true) (s 1 false) +
        (1 - x) * saiProfit a b d cH (s 0 false) (s 1 false) := by
  unfold BayesianGame.expectedPayoff BayesianGame.play
  rw [← (piFinTwoEquiv (fun _ => Bool)).symm.sum_comp]
  simp [saiBayesGame, Fintype.sum_prod_type, saiCost]

open MWG.SimultaneousMoveGames in
theorem saiBayesGame_expectedPayoff_one (s : Fin 2 → Bool → ℝ) :
    (saiBayesGame a b d c₂ cL cH x).expectedPayoff s 1 =
      saiExpProfit2 a b d c₂ x (s 1 false) (s 0 true, s 0 false) := by
  unfold BayesianGame.expectedPayoff BayesianGame.play
  rw [← (piFinTwoEquiv (fun _ => Bool)).symm.sum_comp]
  simp [saiBayesGame, Fintype.sum_prod_type, saiExpProfit2]

open MWG.SimultaneousMoveGames in
/-- **Footnote 3** (Tirole, p. 362), bridge: for `0 < x < 1`, Tirole's Bayesian equilibrium is
exactly MWG's Bayesian Nash equilibrium (Definition 8.E.1) of `saiBayesGame`. -/
theorem isSAIBayesEqm_iff_isBNE (hx0 : 0 < x) (hx1 : x < 1) (pL pH p₂ : ℝ) :
    IsSAIBayesEqm a b d c₂ cL cH x pL pH p₂ ↔
      (saiBayesGame a b d c₂ cL cH x).IsBNE (saiStrat pL pH p₂) := by
  rw [BayesianGame.isBNE_iff]
  have hx1' : 0 < 1 - x := by linarith
  constructor
  · rintro ⟨hL, hH, h2⟩ i s'
    fin_cases i
    · simp only [Fin.zero_eta, saiBayesGame_expectedPayoff_zero, Function.update_self,
        ne_eq, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, not_false_eq_true,
        Function.update_of_ne]
      simp only [saiStrat, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true]
      have e1 := mul_le_mul_of_nonneg_left (hL (s' true)) hx0.le
      have e2 := mul_le_mul_of_nonneg_left (hH (s' false)) hx1'.le
      simp only [Bool.false_eq_true, ite_false]
      linarith
    · simp only [Fin.mk_one, saiBayesGame_expectedPayoff_one, Function.update_self,
        ne_eq, zero_ne_one, not_false_eq_true, Function.update_of_ne]
      simpa [saiStrat] using h2 (s' false)
  · intro h
    refine ⟨fun p => ?_, fun p => ?_, fun p => ?_⟩
    · have := h 0 (fun t => if t then p else pH)
      simp [saiBayesGame_expectedPayoff_zero, saiStrat] at this
      nlinarith
    · have := h 0 (fun t => if t then pL else p)
      simp [saiBayesGame_expectedPayoff_zero, saiStrat] at this
      nlinarith
    · have := h 1 (fun _ => p)
      simpa [saiBayesGame_expectedPayoff_one, saiStrat] using this

/-! ### Information exchange (§9.1.1.1, p. 363) -/

/-- Firm `i`'s profit at its best response: `Π(R(q), q) = (a + d q − b c)²/(4b)`. -/
theorem saiProfit_saiBR (hb : 0 < b) (q : ℝ) :
    saiProfit a b d c (saiBR a b d c q) q = (a + d * q - b * c) ^ 2 / (4 * b) := by
  unfold saiProfit saiBR
  field_simp
  ring

/-- The receiver's posterior mean of the type given that it lies in `N`, with prior weights `q`:
`∑_{t ∈ N} q(t) t / ∑_{t ∈ N} q(t)`. -/
noncomputable def saiPostMean (q : ℝ → ℝ) (N : Finset ℝ) : ℝ :=
  (∑ t ∈ N, q t * t) / ∑ t ∈ N, q t

/-- **Footnote 6** (Tirole, p. 363). A verifiable-disclosure equilibrium with finitely many types
`T ⊆ [lo, hi]`, prior weights `q`, and sender payoff `u t m` for type `t` when the receiver's
posterior mean is `m`. The types in `N ⊆ T` stay silent, the others reveal (and are then believed,
posterior mean `t`); after silence the receiver's posterior mean is `m` (Bayes' rule when `N` is
nonempty, an arbitrary belief in `[lo, hi]` otherwise); no type gains by deviating. -/
def IsDisclosureEqm (T : Finset ℝ) (q : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (lo hi : ℝ) (N : Finset ℝ)
    (m : ℝ) : Prop :=
  N ⊆ T ∧ (N.Nonempty → m = saiPostMean q N) ∧ m ∈ Set.Icc lo hi ∧
    (∀ t ∈ N, u t t ≤ u t m) ∧ ∀ t ∈ T, t ∉ N → u t m ≤ u t t

/-- A posterior mean is at most the largest type in its support, with equality only if the
support is that single type. -/
theorem saiPostMean_le {q : ℝ → ℝ} {N : Finset ℝ} (hq : ∀ s ∈ N, 0 < q s) (hne : N.Nonempty)
    {M : ℝ} (hM : ∀ s ∈ N, s ≤ M) :
    saiPostMean q N ≤ M ∧ (saiPostMean q N = M → ∀ s ∈ N, s = M) := by
  have hS : 0 < ∑ s ∈ N, q s := Finset.sum_pos hq hne
  have hle : ∑ s ∈ N, q s * s ≤ M * ∑ s ∈ N, q s := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun s hs => by nlinarith [hq s hs, hM s hs]
  unfold saiPostMean
  refine ⟨(div_le_iff₀ hS).2 hle, fun h s hs => ?_⟩
  rw [div_eq_iff hS.ne'] at h
  have h0 : ∑ s ∈ N, q s * (M - s) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [h]
    ring
  have hnn : ∀ s ∈ N, 0 ≤ q s * (M - s) := fun s hs =>
    mul_nonneg (hq s hs).le (by linarith [hM s hs])
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 s hs
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd h1 (hq s hs).ne'
  · linarith

/-- **Footnote 6** (Tirole, p. 363), the unravelling argument: if every type's payoff is strictly
increasing in the receiver's posterior mean, then in every disclosure equilibrium every type
except possibly the lowest one reveals (a silent type is below no other type). -/
theorem footnote_9_6 {T : Finset ℝ} {q : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {lo hi : ℝ}
    (hq : ∀ t ∈ T, 0 < q t) (hT : ∀ t ∈ T, t ∈ Set.Icc lo hi)
    (hu : ∀ t ∈ T, StrictMonoOn (u t) (Set.Icc lo hi)) {N : Finset ℝ} {m : ℝ}
    (h : IsDisclosureEqm T q u lo hi N m) : ∀ t ∈ N, ∀ t' ∈ T, t ≤ t' := by
  obtain ⟨hsub, hbayes, hm, hsil, hrev⟩ := h
  intro t ht t' ht'
  by_contra hlt
  push Not at hlt
  have hne : N.Nonempty := ⟨t, ht⟩
  set M := N.max' hne
  have hMN : M ∈ N := N.max'_mem hne
  have hle : ∀ s ∈ N, s ≤ M := fun s hs => N.le_max' s hs
  obtain ⟨h1, h2⟩ := saiPostMean_le (fun s hs => hq s (hsub hs)) hne hle
  have hMm : M ≤ m := by
    by_contra hc
    push Not at hc
    have := hu M (hsub hMN) hm (hT M (hsub hMN)) hc
    linarith [hsil M hMN]
  have hmM : m = M := le_antisymm (by rw [hbayes hne]; exact h1) hMm
  have hall := h2 (by rw [← hbayes hne, hmM])
  have htM := hall t ht
  by_cases ht'N : t' ∈ N
  · linarith [hall t' ht'N]
  · have := hu t' ht' (hT t' ht') hm (by linarith)
    linarith [hrev t' ht' ht'N]

/-- **Footnote 6** (Tirole, p. 363). Consequently at most one type is silent, so in every
disclosure equilibrium the receiver learns the sender's type (e.g. with three types the high and
the intermediate types both reveal). -/
theorem footnote_9_6_card {T : Finset ℝ} {q : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {lo hi : ℝ}
    (hq : ∀ t ∈ T, 0 < q t) (hT : ∀ t ∈ T, t ∈ Set.Icc lo hi)
    (hu : ∀ t ∈ T, StrictMonoOn (u t) (Set.Icc lo hi)) {N : Finset ℝ} {m : ℝ}
    (h : IsDisclosureEqm T q u lo hi N m) : N.card ≤ 1 := by
  have key := footnote_9_6 hq hT hu h
  exact Finset.card_le_one.2 fun s hs s' hs' =>
    le_antisymm (key s hs s' (h.1 hs')) (key s' hs' s (h.1 hs))

/-- **Footnote 6** (Tirole, p. 363). A disclosure equilibrium exists: every type reveals and
silence is believed to come from the lowest type. -/
theorem footnote_9_6_exists {T : Finset ℝ} {q : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {lo hi : ℝ}
    (hTne : T.Nonempty) (hT : ∀ t ∈ T, t ∈ Set.Icc lo hi)
    (hu : ∀ t ∈ T, StrictMonoOn (u t) (Set.Icc lo hi)) :
    IsDisclosureEqm T q u lo hi ∅ (T.min' hTne) := by
  have hmin := T.min'_mem hTne
  refine ⟨Finset.empty_subset _, fun h => absurd h Finset.not_nonempty_empty, hT _ hmin,
    fun t ht => absurd ht (Finset.notMem_empty t), fun t ht _ => ?_⟩
  exact (hu t ht).monotoneOn (hT _ hmin) (hT t ht) (T.min'_le t ht)

/-- Type `t`'s profit when firm 2's posterior expected cost is `m`: firm 2 charges `p₂*(m)` of
(9.4) (the continuation Bayesian equilibrium) and type `t` best-responds by (9.1). -/
noncomputable def saiRevealPayoff (a b d c₂ t m : ℝ) : ℝ :=
  saiProfit a b d t (saiBR a b d t (saiP2Star a b d c₂ m)) (saiP2Star a b d c₂ m)

/-- With positive margins (`a + d p₂*(c₁ᴸ) − b c₁ᴴ > 0`), each type's profit is strictly
increasing in firm 2's posterior expected cost on `[c₁ᴸ, c₁ᴴ]`. -/
theorem saiRevealPayoff_strictMonoOn (hb : 0 < b) (hd0 : 0 < d) (hd : d ^ 2 < 4 * b ^ 2)
    (hmarg : 0 < a + d * saiP2Star a b d c₂ cL - b * cH) {t : ℝ} (ht : t ≤ cH) :
    StrictMonoOn (saiRevealPayoff a b d c₂ t) (Set.Icc cL cH) := by
  intro m hm m' _ hmm'
  unfold saiRevealPayoff
  rw [saiProfit_saiBR hb, saiProfit_saiBR hb]
  have hmono := claim_9_1_d (a := a) (c₂ := c₂) hb hd0 hd
  have h1 : saiP2Star a b d c₂ cL ≤ saiP2Star a b d c₂ m := hmono.monotone hm.1
  have h2 := hmono hmm'
  apply div_lt_div_of_pos_right _ (by positivity)
  apply pow_lt_pow_left₀ _ (by nlinarith) (by norm_num)
  nlinarith

/-- **Claim** (Tirole, §9.1.1.1, p. 363). With costless verifiable reporting (two types, prior
`x ∈ (0, 1)` on `c₁ᴸ < c₁ᴴ`, positive margins), in every disclosure equilibrium the high-cost
firm reveals its cost (so silence signals low cost and firm 2 learns `c₁`); revelation of `c₁ᴴ`
makes firm 2's price as high as it can be in equilibrium; and such an equilibrium exists. -/
theorem claim_9_1_e (hb : 0 < b) (hd0 : 0 < d) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL < cH)
    (hx0 : 0 < x) (hx1 : x < 1) (hmarg : 0 < a + d * saiP2Star a b d c₂ cL - b * cH) :
    (∀ (N : Finset ℝ) (m : ℝ), IsDisclosureEqm {cL, cH} (fun t => if t = cL then x else 1 - x)
        (saiRevealPayoff a b d c₂) cL cH N m → cH ∉ N) ∧
      (∀ m ∈ Set.Icc cL cH, saiP2Star a b d c₂ m ≤ saiP2Star a b d c₂ cH) ∧
      ∃ N m, IsDisclosureEqm {cL, cH} (fun t => if t = cL then x else 1 - x)
        (saiRevealPayoff a b d c₂) cL cH N m := by
  have hT : ∀ t ∈ ({cL, cH} : Finset ℝ), t ∈ Set.Icc cL cH := by
    intro t ht
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact ⟨le_rfl, hc.le⟩
    · rw [Finset.mem_singleton.1 ht]; exact ⟨hc.le, le_rfl⟩
  have hu : ∀ t ∈ ({cL, cH} : Finset ℝ), StrictMonoOn (saiRevealPayoff a b d c₂ t)
      (Set.Icc cL cH) := fun t ht => saiRevealPayoff_strictMonoOn hb hd0 hd hmarg (hT t ht).2
  refine ⟨fun N m h hH => ?_, fun m hm => (claim_9_1_d hb hd0 hd).monotone hm.2,
    ⟨_, _, footnote_9_6_exists (Finset.insert_nonempty _ _) hT hu⟩⟩
  have hq : ∀ t ∈ ({cL, cH} : Finset ℝ), 0 < (fun t => if t = cL then x else 1 - x) t := by
    intro t _
    simp only
    split_ifs <;> linarith
  have := footnote_9_6 hq hT hu h cH hH cL (by simp)
  linarith

/-! ### Auctions (§9.1.1.2, p. 364) -/

/-- **§9.1.1.2** (Tirole, p. 364). A seller's payoff in a first-price (procurement) auction with
two sellers: the buyer has unit demand, the lowest bidder sells one unit at his bid; ties are
split equally (Tirole does not state a tie rule). -/
noncomputable def fpaPayoff (c bid bid' : ℝ) : ℝ :=
  if bid < bid' then bid - c else if bid = bid' then (bid - c) / 2 else 0

/-- **Claim** (Tirole, §9.1.1.2, p. 364). The first-price auction is price competition with
perfect substitutes and the unit demand curve `D ≡ 1`: the auction payoff is Chapter 5's Bertrand
profit (5.1) `(p − c) D̃(p, p')` (MWG's `mbProfit`). -/
theorem claim_9_1_f (c bid bid' : ℝ) :
    fpaPayoff c bid bid' = MWG.MarketPower.mbProfit (fun _ => 1) c bid bid' ∧
      MWG.MarketPower.mbProfit (fun _ => 1) c bid bid' =
        (bid - c) * tieDemand (fun _ => 1) bid bid' := by
  refine ⟨?_, (eq_5_1 _ c bid bid').1⟩
  unfold fpaPayoff MWG.MarketPower.mbProfit
  split_ifs <;> ring

/-! ### Discussion (§9.1.2, p. 364) -/

/-- **Claim** (Tirole, p. 363). With demand substitutes (`d > 0`) the prices are strategic
complements: the cross partial `∂²Πⁱ/∂pᵢ∂pⱼ = d > 0` and the reaction curves slope upward. -/
theorem claim_9_1_d_strategic_complements (hb : 0 < b) (hd0 : 0 < d) (p q : ℝ) :
    HasDerivAt (fun q => a - 2 * b * p + d * q + b * c) d q ∧
      StrategicComplements (fun _ _ => d) ∧ StrictMono (saiBR a b d c) := by
  refine ⟨?_, fun _ _ => hd0, fun u v huv => ?_⟩
  · simpa using ((hasDerivAt_id q).const_mul d).const_add (a - 2 * b * p) |>.add_const (b * c)
  · unfold saiBR
    apply div_lt_div_of_pos_right _ (by positivity)
    nlinarith

/-- **Footnote 10** (Tirole, p. 364). With demand complements (`d < 0`) the prices are strategic
substitutes (cross partial `d < 0`, downward-sloping reaction curves), so a low price of firm 2 is
"softness" in the sense of Chapter 8's taxonomy. -/
theorem footnote_9_10 (hb : 0 < b) (hd0 : d < 0) :
    StrategicSubstitutes (fun _ _ => d) ∧ StrictAnti (saiBR a b d c) := by
  refine ⟨fun _ _ => hd0, fun u v huv => ?_⟩
  unfold saiBR
  apply div_lt_div_of_pos_right _ (by positivity)
  nlinarith

/-- **Claim** (Tirole, §9.1.2, p. 364), precise linear-model version. With demand complements
(`d < 0`, `d² < 4b²`): firm 2's equilibrium price (9.4) DEcreases in firm 1's expected cost;
firm 1's
profit decreases in `p₂` whenever its margin is positive; hence, with positive margins, every type
of firm 1 gains when firm 2 believes its cost is higher: each firm wants to pretend its cost is
high. -/
theorem claim_9_1_g (hb : 0 < b) (hd0 : d < 0) (hd : d ^ 2 < 4 * b ^ 2)
    (hmarg : 0 < a + d * saiP2Star a b d c₂ cL - b * cH) :
    StrictAnti (saiP2Star a b d c₂) ∧
      (∀ c p q q', c < p → q < q' → saiProfit a b d c p q' < saiProfit a b d c p q) ∧
      ∀ t ≤ cH, StrictMonoOn (saiRevealPayoff a b d c₂ t) (Set.Icc cL cH) := by
  have hanti : StrictAnti (saiP2Star a b d c₂) := by
    intro u v huv
    unfold saiP2Star
    apply div_lt_div_of_pos_right _ (by linarith)
    nlinarith [mul_neg_of_pos_of_neg hb hd0]
  refine ⟨hanti, fun c p q q' hcp hqq' => ?_, fun t ht m hm m' _ hmm' => ?_⟩
  · unfold saiProfit
    nlinarith [mul_pos (sub_pos.2 hcp) (sub_pos.2 hqq')]
  · unfold saiRevealPayoff
    rw [saiProfit_saiBR hb, saiProfit_saiBR hb]
    have h1 : saiP2Star a b d c₂ m ≤ saiP2Star a b d c₂ cL := hanti.antitone hm.1
    have h2 := hanti hmm'
    apply div_lt_div_of_pos_right _ (by positivity)
    apply pow_lt_pow_left₀ _ (by nlinarith) (by norm_num)
    nlinarith

/-- The margin hypotheses of `claim_9_1_e` (substitutes) and `claim_9_1_g` (complements) hold at
concrete parameters (`a = 10`, `b = 1`, `d = ±1/2`, `c₂ = c₁ᴸ = 0`, `c₁ᴴ = 1`). -/
theorem sai_margin_instances :
    0 < (10 : ℝ) + 1 / 2 * saiP2Star 10 1 (1 / 2) 0 0 - 1 * 1 ∧
      0 < (10 : ℝ) + (-1 / 2) * saiP2Star 10 1 (-1 / 2) 0 0 - 1 * 1 := by
  unfold saiP2Star
  norm_num

/-- **Claim** (Tirole, §9.1.2, p. 364), precise version for privately observed demand. Let firm
`i`'s demand be `aᵢ − b pᵢ + d pⱼ`. With intercepts known to both firms, the Bertrand equilibrium
is unique, firm 2's price `(2b a₂ + 2b²c₂ + d a₁ + bd c₁)/(4b² − d²)` strictly increases in firm 1's
intercept (as firm 2 perceives it) when `d > 0`, and firm 1's best-response profit increases in
`p₂` at a positive margin: each firm wants to pretend that its demand is high. -/
theorem claim_9_1_h (hb : 0 < b) (hd0 : 0 < d) (hd : d ^ 2 < 4 * b ^ 2) (a₁ a₂ c₁ : ℝ) :
    (∀ p₁ p₂, IsNashPair (saiProfit a₁ b d c₁) (saiProfit a₂ b d c₂) p₁ p₂ ↔
      p₂ = (2 * b * a₂ + 2 * b ^ 2 * c₂ + d * a₁ + b * d * c₁) / (4 * b ^ 2 - d ^ 2) ∧
        p₁ = saiBR a₁ b d c₁ p₂) ∧
      StrictMono (fun a₁ : ℝ =>
        (2 * b * a₂ + 2 * b ^ 2 * c₂ + d * a₁ + b * d * c₁) / (4 * b ^ 2 - d ^ 2)) ∧
      ∀ q q', 0 < a₁ + d * q - b * c₁ → q < q' →
        saiProfit a₁ b d c₁ (saiBR a₁ b d c₁ q) q <
          saiProfit a₁ b d c₁ (saiBR a₁ b d c₁ q') q' := by
  have hden : 0 < 4 * b ^ 2 - d ^ 2 := by linarith
  have h2b : (2 * b) ≠ 0 := by positivity
  refine ⟨fun p₁ p₂ => ?_, fun u v huv => ?_, fun q q' hm hqq' => ?_⟩
  · rw [isNashPair_iff_bestResp, eq_9_1 hb, eq_9_1 hb]
    unfold saiBR
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1⟩
      rw [eq_div_iff h2b] at h1 h2
      rw [eq_div_iff hden.ne']
      linear_combination (2 * b) * h2 + d * h1
    · rintro ⟨h2, h1⟩
      refine ⟨h1, ?_⟩
      rw [eq_div_iff h2b] at h1
      rw [eq_div_iff hden.ne'] at h2
      rw [eq_div_iff h2b]
      have : 2 * b * (2 * b * p₂ - (a₂ + d * p₁ + b * c₂)) = 0 := by
        linear_combination h2 - d * h1
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h h2b
      · linarith
  · apply div_lt_div_of_pos_right _ hden
    nlinarith
  · rw [saiProfit_saiBR hb, saiProfit_saiBR hb]
    apply div_lt_div_of_pos_right _ (by positivity)
    apply pow_lt_pow_left₀ _ hm.le (by norm_num)
    nlinarith

/-- **Footnote 12** (Tirole, p. 364), via (9.4): with `a > 0`, `c₂ ≥ 0`, `c₁ᵉ ≥ 0` and
`0 < d < d' < b`, firm 2's equilibrium price is higher under the larger `d` (firms like to pretend
that `d` is high). -/
theorem footnote_9_12_d (ha : 0 < a) (hc₂ : 0 ≤ c₂) {ce d' : ℝ} (hce : 0 ≤ ce) (hd0 : 0 < d)
    (hdd : d < d') (hdb : d' < b) : saiP2Star a b d c₂ ce < saiP2Star a b d' c₂ ce := by
  unfold saiP2Star
  have hb : 0 < b := by linarith
  have hD' : 0 < 4 * b ^ 2 - d' ^ 2 := by nlinarith
  have hD : 4 * b ^ 2 - d' ^ 2 < 4 * b ^ 2 - d ^ 2 := by nlinarith
  have hN : 0 < 2 * a * b + 2 * b ^ 2 * c₂ + a * d + b * d * ce := by positivity
  have hNN : 2 * a * b + 2 * b ^ 2 * c₂ + a * d + b * d * ce <
      2 * a * b + 2 * b ^ 2 * c₂ + a * d' + b * d' * ce := by nlinarith [mul_nonneg hb.le hce]
  rw [div_lt_div_iff₀ (by linarith) hD']
  nlinarith

/-- **Footnote 12** (Tirole, p. 364), via (9.4): with `a > 0`, `c₂ ≥ 0`, `c₁ᵉ ≥ 0` and
`0 < d < b < b'`, firm 2's equilibrium price is lower under the larger slope `b'` (firms like to
pretend that `b` is low). -/
theorem footnote_9_12_b (ha : 0 < a) (hc₂ : 0 ≤ c₂) {ce b' : ℝ} (hce : 0 ≤ ce) (hd0 : 0 < d)
    (hdb : d < b) (hbb : b < b') : saiP2Star a b' d c₂ ce < saiP2Star a b d c₂ ce := by
  have hb : 0 < b := by linarith
  have dec : ∀ β : ℝ, d < β → saiP2Star a β d c₂ ce =
      a / (2 * β - d) + c₂ / 2 + c₂ * d ^ 2 / 2 / (4 * β ^ 2 - d ^ 2) +
        d * ce * (β / (4 * β ^ 2 - d ^ 2)) := by
    intro β hβ
    have h1 : 2 * β - d ≠ 0 := by linarith
    have h3 : 2 * β + d ≠ 0 := by linarith
    have hD : 4 * β ^ 2 - d ^ 2 = (2 * β - d) * (2 * β + d) := by ring
    unfold saiP2Star
    rw [hD]
    field_simp
    ring
  rw [dec b' (by linarith), dec b hdb]
  have t1 : a / (2 * b' - d) < a / (2 * b - d) :=
    div_lt_div_of_pos_left ha (by linarith) (by linarith)
  have hD : 0 < 4 * b ^ 2 - d ^ 2 := by nlinarith
  have hD' : 4 * b ^ 2 - d ^ 2 < 4 * b' ^ 2 - d ^ 2 := by nlinarith
  have t2 : c₂ * d ^ 2 / 2 / (4 * b' ^ 2 - d ^ 2) ≤ c₂ * d ^ 2 / 2 / (4 * b ^ 2 - d ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) hD hD'.le
  have t3 : b' / (4 * b' ^ 2 - d ^ 2) ≤ b / (4 * b ^ 2 - d ^ 2) := by
    rw [div_le_div_iff₀ (by linarith) hD]
    nlinarith [mul_pos hb (show 0 < b' by linarith)]
  have t4 := mul_le_mul_of_nonneg_left t3 (mul_nonneg hd0.le hce)
  linarith

/-! ### Price versus quantity competition (§9.1.2, p. 364) -/

/-- Cournot profit `qᵢ (A − qᵢ − qⱼ − cᵢ)` with linear inverse demand `A − q₁ − q₂`. -/
def cqProfit (A c q q' : ℝ) : ℝ := q * (A - q - q' - c)

/-- The Cournot reaction function `(A − qⱼ − cᵢ)/2`. -/
noncomputable def cqBR (A c q' : ℝ) : ℝ := (A - q' - c) / 2

/-- The Bayesian Cournot equilibrium with firm 1's cost privately known (`c₁ᴸ` with
probability `x`). -/
def IsCQBayesEqm (A c₂ cL cH x qL qH q₂ : ℝ) : Prop :=
  IsBestResp (cqProfit A cL) q₂ qL ∧ IsBestResp (cqProfit A cH) q₂ qH ∧
    IsBestResp (fun q (r : ℝ × ℝ) => x * cqProfit A c₂ q r.1 + (1 - x) * cqProfit A c₂ q r.2)
      (qL, qH) q₂

theorem cqProfit_eq_sub_sq (A c q q' : ℝ) :
    cqProfit A c q q' = cqProfit A c (cqBR A c q') q' - (q - cqBR A c q') ^ 2 := by
  unfold cqProfit cqBR
  ring

theorem cq_bestResp_iff (A c q q' : ℝ) : IsBestResp (cqProfit A c) q' q ↔ q = cqBR A c q' := by
  constructor
  · intro h
    have h1 := h (cqBR A c q')
    have e := cqProfit_eq_sub_sq A c q q'
    have h3 : (q - cqBR A c q') ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3
    linarith
  · rintro rfl q''
    have e := cqProfit_eq_sub_sq A c q'' q'
    nlinarith [sq_nonneg (q'' - cqBR A c q')]

/-- **Claim** (Tirole, §9.1.2, p. 364), precise linear version of the reversal under quantity
competition: the Bayesian Cournot equilibrium is unique with `q₂* = (A − 2c₂ + c₁ᵉ)/3`, which
increases in firm 1's expected cost; firm 1's best-response profit `((A − q₂ − c₁)/2)²` falls as
`q₂` rises (at a positive margin); so each type of firm 1 gains when firm 2 believes its cost is
LOWER: a firm wants to demonstrate a low cost. -/
theorem claim_9_1_i (A : ℝ) (qL qH q₂ : ℝ) :
    (IsCQBayesEqm A c₂ cL cH x qL qH q₂ ↔
      q₂ = (A - 2 * c₂ + saiExpCost x cL cH) / 3 ∧ qL = cqBR A cL q₂ ∧ qH = cqBR A cH q₂) ∧
      StrictMono (fun ce : ℝ => (A - 2 * c₂ + ce) / 3) ∧
      ∀ t q q', 0 < A - q' - t → q < q' →
        cqProfit A t (cqBR A t q') q' < cqProfit A t (cqBR A t q) q := by
  refine ⟨?_, fun u v huv => by simp only; linarith, fun t q q' hm hqq' => ?_⟩
  · have e2 : ∀ q u v, x * cqProfit A c₂ q u + (1 - x) * cqProfit A c₂ q v =
        cqProfit A c₂ q (x * u + (1 - x) * v) := fun q u v => by unfold cqProfit; ring
    unfold IsCQBayesEqm
    have hb2 : IsBestResp (fun q (r : ℝ × ℝ) => x * cqProfit A c₂ q r.1 +
        (1 - x) * cqProfit A c₂ q r.2) (qL, qH) q₂ ↔
        q₂ = cqBR A c₂ (x * qL + (1 - x) * qH) := by
      rw [← cq_bestResp_iff]
      unfold IsBestResp
      simp only [e2]
    rw [cq_bestResp_iff, cq_bestResp_iff, hb2]
    unfold cqBR saiExpCost
    constructor
    · rintro ⟨hL, hH, h2⟩
      refine ⟨?_, hL, hH⟩
      linear_combination (4 / 3) * h2 - (2 * x / 3) * hL - (2 * (1 - x) / 3) * hH
    · rintro ⟨h2, hL, hH⟩
      refine ⟨hL, hH, ?_⟩
      rw [hL, hH]
      linear_combination (3 / 4) * h2
  · unfold cqProfit cqBR
    nlinarith

/-- **Footnote 13** (Tirole, p. 364). In the linear models, prices are strategic complements
(cross partial `d > 0`) while quantities are strategic substitutes (cross partial `−1 < 0`). -/
theorem footnote_9_13 (hd0 : 0 < d) (A c q q' : ℝ) :
    StrategicComplements (fun _ _ => d) ∧ StrategicSubstitutes (fun _ _ => (-1 : ℝ)) ∧
      HasDerivAt (fun q' => A - 2 * q - q' - c) (-1) q' := by
  refine ⟨fun _ _ => hd0, fun _ _ => by norm_num, ?_⟩
  simpa using ((hasDerivAt_id q').const_sub (A - 2 * q)).sub_const c

/-! ### Exercise 9.1 (pp. 363-364, answer p. 384) -/

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] in
/-- **Exercise 9.1** (Tirole, p. 363). The marginal costs `c₁`, `c₂` are independent
square-integrable random variables on `(Ω, P)` with common mean `cᵉ` and common variance `σ²`. -/
structure Ex91Costs (P : Measure Ω) (c₁ c₂ : Ω → ℝ) (ce σ2 : ℝ) : Prop where
  memLp₁ : MemLp c₁ 2 P
  memLp₂ : MemLp c₂ 2 P
  indep : IndepFun c₁ c₂ P
  mean₁ : ∫ ω, c₁ ω ∂P = ce
  mean₂ : ∫ ω, c₂ ω ∂P = ce
  var₁ : variance c₁ P = σ2
  var₂ : variance c₂ P = σ2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c₁ c₂ : Ω → ℝ} {ce σ2 : ℝ}

/-- **Exercise 9.1** (Tirole, p. 364). Interim expected profit of a firm with cost `c` charging
`p` when its rival, with cost `r`, follows the pricing rule `s`; demand `1 − pᵢ + pⱼ`. -/
noncomputable def ex91Interim (P : Measure Ω) (r : Ω → ℝ) (s : ℝ → ℝ) (c p : ℝ) : ℝ :=
  ∫ ω, saiProfit 1 1 1 c p (s (r ω)) ∂P

/-- **Exercise 9.1 (i)** (Tirole, p. 364). A Bayesian equilibrium without information sharing:
pricing rules `s₁`, `s₂` such that, at every cost, each firm's price maximises its interim
expected profit. -/
def IsEx91BayesEqm (P : Measure Ω) (c₁ c₂ : Ω → ℝ) (s₁ s₂ : ℝ → ℝ) : Prop :=
  (∀ c p, ex91Interim P c₂ s₂ c p ≤ ex91Interim P c₂ s₂ c (s₁ c)) ∧
    ∀ c p, ex91Interim P c₁ s₁ c p ≤ ex91Interim P c₁ s₁ c (s₂ c)

/-- **Exercise 9.1 (i)** (Tirole, p. 384). The equilibrium pricing rule `p(c) = (2 + cᵉ + c)/2`. -/
noncomputable def ex91Strat (ce c : ℝ) : ℝ := (2 + ce + c) / 2

/-- **Exercise 9.1 (ii)** (Tirole, p. 364). Full-information Bertrand price of the firm with cost
`c` against a rival with cost `c'`: `1 + (2c + c')/3`. -/
noncomputable def ex91SharePrice (c c' : ℝ) : ℝ := 1 + (2 * c + c') / 3

theorem ex91Interim_eq [IsProbabilityMeasure P] {r : Ω → ℝ} {s : ℝ → ℝ}
    (hint : Integrable (fun ω => s (r ω)) P) (c p : ℝ) :
    ex91Interim P r s c p = saiProfit 1 1 1 c p (∫ ω, s (r ω) ∂P) := by
  unfold ex91Interim saiProfit
  have e : ∀ ω, (p - c) * (1 - 1 * p + 1 * s (r ω)) = (p - c) * (1 - p) + (p - c) * s (r ω) :=
    fun ω => by ring
  simp_rw [e]
  rw [integral_add (integrable_const _) (hint.const_mul _), integral_const, integral_const_mul]
  simp only [probReal_univ, one_smul]
  ring

theorem ex91_integral_affine [IsProbabilityMeasure P] {r : Ω → ℝ} (hint : Integrable r P)
    (hmean : ∫ ω, r ω ∂P = ce) (α β : ℝ) : ∫ ω, (α + β * r ω) ∂P = α + β * ce := by
  rw [integral_add (integrable_const _) (hint.const_mul _), integral_const, integral_const_mul,
    hmean]
  simp

/-- The moments used in Exercise 9.1: with `uᵢ = cᵢ − cᵉ`,
`E[A + B u₁ + C u₂ + D u₁² + E u₁u₂ + F u₂²] = A + (D + F)σ²` (independence kills `E[u₁u₂]`). -/
theorem ex91_moments [IsProbabilityMeasure P] (h : Ex91Costs P c₁ c₂ ce σ2)
    (A B C D E F : ℝ) :
    ∫ ω, (A + B * (c₁ ω - ce) + C * (c₂ ω - ce) + D * (c₁ ω - ce) ^ 2 +
      E * ((c₁ ω - ce) * (c₂ ω - ce)) + F * (c₂ ω - ce) ^ 2) ∂P = A + (D + F) * σ2 := by
  have m1 : MemLp (fun ω => c₁ ω - ce) 2 P := h.memLp₁.sub (memLp_const ce)
  have m2 : MemLp (fun ω => c₂ ω - ce) 2 P := h.memLp₂.sub (memLp_const ce)
  have i1 : Integrable (fun ω => c₁ ω - ce) P := m1.integrable one_le_two
  have i2 : Integrable (fun ω => c₂ ω - ce) P := m2.integrable one_le_two
  have s1 : Integrable (fun ω => (c₁ ω - ce) ^ 2) P := m1.integrable_sq
  have s2 : Integrable (fun ω => (c₂ ω - ce) ^ 2) P := m2.integrable_sq
  have ind : IndepFun (fun ω => c₁ ω - ce) (fun ω => c₂ ω - ce) P :=
    h.indep.comp (measurable_id.sub_const ce) (measurable_id.sub_const ce)
  have i12 : Integrable (fun ω => (c₁ ω - ce) * (c₂ ω - ce)) P := ind.integrable_mul i1 i2
  have e1 : ∫ ω, (c₁ ω - ce) ∂P = 0 := by
    rw [integral_sub (h.memLp₁.integrable one_le_two) (integrable_const ce), h.mean₁]
    simp
  have e2 : ∫ ω, (c₂ ω - ce) ∂P = 0 := by
    rw [integral_sub (h.memLp₂.integrable one_le_two) (integrable_const ce), h.mean₂]
    simp
  have v1 : ∫ ω, (c₁ ω - ce) ^ 2 ∂P = σ2 := by
    rw [← h.var₁, variance_eq_integral h.memLp₁.aestronglyMeasurable.aemeasurable, h.mean₁]
  have v2 : ∫ ω, (c₂ ω - ce) ^ 2 ∂P = σ2 := by
    rw [← h.var₂, variance_eq_integral h.memLp₂.aestronglyMeasurable.aemeasurable, h.mean₂]
  have e12 : ∫ ω, (c₁ ω - ce) * (c₂ ω - ce) ∂P = 0 := by
    rw [ind.integral_fun_mul_eq_mul_integral i1.aestronglyMeasurable i2.aestronglyMeasurable,
      e1, zero_mul]
  have j1 : Integrable (fun ω => A + B * (c₁ ω - ce)) P := (integrable_const A).add (i1.const_mul B)
  have j2 : Integrable (fun ω => A + B * (c₁ ω - ce) + C * (c₂ ω - ce)) P :=
    j1.add (i2.const_mul C)
  have j3 : Integrable
      (fun ω => A + B * (c₁ ω - ce) + C * (c₂ ω - ce) + D * (c₁ ω - ce) ^ 2) P :=
    j2.add (s1.const_mul D)
  have j4 : Integrable (fun ω => A + B * (c₁ ω - ce) + C * (c₂ ω - ce) + D * (c₁ ω - ce) ^ 2 +
      E * ((c₁ ω - ce) * (c₂ ω - ce))) P := j3.add (i12.const_mul E)
  rw [integral_add j4 (s2.const_mul F), integral_add j3 (i12.const_mul E),
    integral_add j2 (s1.const_mul D), integral_add j1 (i2.const_mul C),
    integral_add (integrable_const A) (i1.const_mul B), integral_const, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    e1, e2, v1, v2, e12]
  simp only [probReal_univ, one_smul]
  ring

/-- **Exercise 9.1 (i)** (Tirole, pp. 364, 384). Without information sharing, the pricing rules
`pᵢ(c) = (2 + cᵉ + c)/2` form a Bayesian equilibrium (each price a global best response at every
cost); each firm's average price is `pᵉ = 1 + cᵉ`; the interim expected profit of a firm with cost
`c` is `(2 + cᵉ − c)²/4`; and each firm's ex ante profit is `E E Πⁱ = 1 + σ²/4`. -/
theorem exercise_9_1_i [IsProbabilityMeasure P] (h : Ex91Costs P c₁ c₂ ce σ2) :
    IsEx91BayesEqm P c₁ c₂ (ex91Strat ce) (ex91Strat ce) ∧
      ∫ ω, ex91Strat ce (c₁ ω) ∂P = 1 + ce ∧ ∫ ω, ex91Strat ce (c₂ ω) ∂P = 1 + ce ∧
      (∀ c, ex91Interim P c₂ (ex91Strat ce) c (ex91Strat ce c) = (2 + ce - c) ^ 2 / 4) ∧
      ∫ ω, saiProfit 1 1 1 (c₁ ω) (ex91Strat ce (c₁ ω)) (ex91Strat ce (c₂ ω)) ∂P =
        1 + σ2 / 4 ∧
      ∫ ω, saiProfit 1 1 1 (c₂ ω) (ex91Strat ce (c₂ ω)) (ex91Strat ce (c₁ ω)) ∂P =
        1 + σ2 / 4 := by
  have i1 : Integrable c₁ P := h.memLp₁.integrable one_le_two
  have i2 : Integrable c₂ P := h.memLp₂.integrable one_le_two
  have hs : ∀ r : Ω → ℝ, (fun ω => ex91Strat ce (r ω)) = fun ω => (2 + ce) / 2 + 1 / 2 * r ω :=
    fun r => funext fun ω => by unfold ex91Strat; ring
  have int1 : Integrable (fun ω => ex91Strat ce (c₁ ω)) P := by
    rw [hs]; exact (integrable_const _).add (i1.const_mul _)
  have int2 : Integrable (fun ω => ex91Strat ce (c₂ ω)) P := by
    rw [hs]; exact (integrable_const _).add (i2.const_mul _)
  have m1 : ∫ ω, ex91Strat ce (c₁ ω) ∂P = 1 + ce := by
    rw [hs, ex91_integral_affine i1 h.mean₁]; ring
  have m2 : ∫ ω, ex91Strat ce (c₂ ω) ∂P = 1 + ce := by
    rw [hs, ex91_integral_affine i2 h.mean₂]; ring
  have br : ∀ c, IsBestResp (saiProfit 1 1 1 c) (1 + ce) (ex91Strat ce c) := fun c =>
    (eq_9_1 one_pos _ _).2 (by unfold ex91Strat saiBR; ring)
  refine ⟨⟨fun c p => ?_, fun c p => ?_⟩, m1, m2, fun c => ?_, ?_, ?_⟩
  · rw [ex91Interim_eq int2, ex91Interim_eq int2, m2]; exact br c p
  · rw [ex91Interim_eq int1, ex91Interim_eq int1, m1]; exact br c p
  · rw [ex91Interim_eq int2, m2]; unfold saiProfit ex91Strat; ring
  · calc _ = ∫ ω, (1 + (-1) * (c₁ ω - ce) + 1 / 2 * (c₂ ω - ce) + 1 / 4 * (c₁ ω - ce) ^ 2 +
          (-1 / 4) * ((c₁ ω - ce) * (c₂ ω - ce)) + 0 * (c₂ ω - ce) ^ 2) ∂P :=
          integral_congr_ae (Filter.Eventually.of_forall fun ω => by
            simp only [saiProfit, ex91Strat]; ring)
      _ = 1 + σ2 / 4 := by rw [ex91_moments h]; ring
  · calc _ = ∫ ω, (1 + 1 / 2 * (c₁ ω - ce) + (-1) * (c₂ ω - ce) + 0 * (c₁ ω - ce) ^ 2 +
          (-1 / 4) * ((c₁ ω - ce) * (c₂ ω - ce)) + 1 / 4 * (c₂ ω - ce) ^ 2) ∂P :=
          integral_congr_ae (Filter.Eventually.of_forall fun ω => by
            simp only [saiProfit, ex91Strat]; ring)
      _ = 1 + σ2 / 4 := by rw [ex91_moments h]; ring

/-- **Exercise 9.1 (i)** (Tirole, p. 364), uniqueness: every Bayesian equilibrium without sharing
in which the prices are integrable is the one of `exercise_9_1_i`. -/
theorem exercise_9_1_i_unique [IsProbabilityMeasure P] (h : Ex91Costs P c₁ c₂ ce σ2)
    {s₁ s₂ : ℝ → ℝ} (hint₁ : Integrable (fun ω => s₁ (c₁ ω)) P)
    (hint₂ : Integrable (fun ω => s₂ (c₂ ω)) P) (he : IsEx91BayesEqm P c₁ c₂ s₁ s₂) :
    s₁ = ex91Strat ce ∧ s₂ = ex91Strat ce := by
  set m₁ := ∫ ω, s₁ (c₁ ω) ∂P
  set m₂ := ∫ ω, s₂ (c₂ ω) ∂P
  have hs₁ : ∀ c, s₁ c = saiBR 1 1 1 c m₂ := fun c =>
    (eq_9_1 one_pos _ _).1 fun p => by
      have := he.1 c p
      rwa [ex91Interim_eq hint₂, ex91Interim_eq hint₂] at this
  have hs₂ : ∀ c, s₂ c = saiBR 1 1 1 c m₁ := fun c =>
    (eq_9_1 one_pos _ _).1 fun p => by
      have := he.2 c p
      rwa [ex91Interim_eq hint₁, ex91Interim_eq hint₁] at this
  have aff : ∀ (r : Ω → ℝ) (m : ℝ), (fun ω => saiBR 1 1 1 (r ω) m) =
      fun ω => (1 + m) / 2 + 1 / 2 * r ω := fun r m => funext fun ω => by unfold saiBR; ring
  have e1 : m₁ = (1 + m₂) / 2 + 1 / 2 * ce := by
    change ∫ ω, s₁ (c₁ ω) ∂P = _
    simp_rw [hs₁]
    rw [aff, ex91_integral_affine (h.memLp₁.integrable one_le_two) h.mean₁]
  have e2 : m₂ = (1 + m₁) / 2 + 1 / 2 * ce := by
    change ∫ ω, s₂ (c₂ ω) ∂P = _
    simp_rw [hs₂]
    rw [aff, ex91_integral_affine (h.memLp₂.integrable one_le_two) h.mean₂]
  have hm₁ : m₁ = 1 + ce := by linarith
  have hm₂ : m₂ = 1 + ce := by linarith
  refine ⟨funext fun c => ?_, funext fun c => ?_⟩
  · rw [hs₁, hm₂]; unfold saiBR ex91Strat; ring
  · rw [hs₂, hm₁]; unfold saiBR ex91Strat; ring

/-- **Exercise 9.1 (ii)** (Tirole, p. 364). With information sharing the costs are common
knowledge at the price stage; for every cost realisation the (full-information) Bertrand
equilibrium is unique, `pᵢ = 1 + (2cᵢ + cⱼ)/3`, and each firm's ex ante profit is
`E E Πⁱ = 1 + 2σ²/9`. -/
theorem exercise_9_1_ii [IsProbabilityMeasure P] (h : Ex91Costs P c₁ c₂ ce σ2) :
    (∀ k₁ k₂ p₁ p₂ : ℝ, IsNashPair (saiProfit 1 1 1 k₁) (saiProfit 1 1 1 k₂) p₁ p₂ ↔
      p₁ = ex91SharePrice k₁ k₂ ∧ p₂ = ex91SharePrice k₂ k₁) ∧
      ∫ ω, saiProfit 1 1 1 (c₁ ω) (ex91SharePrice (c₁ ω) (c₂ ω)) (ex91SharePrice (c₂ ω) (c₁ ω))
        ∂P = 1 + 2 * σ2 / 9 ∧
      ∫ ω, saiProfit 1 1 1 (c₂ ω) (ex91SharePrice (c₂ ω) (c₁ ω)) (ex91SharePrice (c₁ ω) (c₂ ω))
        ∂P = 1 + 2 * σ2 / 9 := by
  refine ⟨fun k₁ k₂ p₁ p₂ => ?_, ?_, ?_⟩
  · rw [figure_9_1_full_info one_pos (by norm_num)]
    unfold saiP2Star saiBR ex91SharePrice
    constructor
    · rintro ⟨h2, h1⟩
      refine ⟨?_, ?_⟩ <;> [rw [h1, h2]; rw [h2]] <;> ring
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩ <;> [rw [h2]; rw [h1, h2]] <;> ring
  · calc _ = ∫ ω, (1 + (-2 / 3) * (c₁ ω - ce) + 2 / 3 * (c₂ ω - ce) + 1 / 9 * (c₁ ω - ce) ^ 2 +
          (-2 / 9) * ((c₁ ω - ce) * (c₂ ω - ce)) + 1 / 9 * (c₂ ω - ce) ^ 2) ∂P :=
          integral_congr_ae (Filter.Eventually.of_forall fun ω => by
            simp only [saiProfit, ex91SharePrice]; ring)
      _ = 1 + 2 * σ2 / 9 := by rw [ex91_moments h]; ring
  · calc _ = ∫ ω, (1 + 2 / 3 * (c₁ ω - ce) + (-2 / 3) * (c₂ ω - ce) + 1 / 9 * (c₁ ω - ce) ^ 2 +
          (-2 / 9) * ((c₁ ω - ce) * (c₂ ω - ce)) + 1 / 9 * (c₂ ω - ce) ^ 2) ∂P :=
          integral_congr_ae (Filter.Eventually.of_forall fun ω => by
            simp only [saiProfit, ex91SharePrice]; ring)
      _ = 1 + 2 * σ2 / 9 := by rw [ex91_moments h]; ring

/-- **Exercise 9.1 (iii)** (Tirole, p. 364). The firms do not agree to share cost information:
each firm's ex ante profit without sharing is at least its profit with sharing
(`1 + 2σ²/9 ≤ 1 + σ²/4`), strictly so whenever costs are uncertain (`σ² > 0`). -/
theorem exercise_9_1_iii [IsProbabilityMeasure P] (h : Ex91Costs P c₁ c₂ ce σ2) :
    (∫ ω, saiProfit 1 1 1 (c₁ ω) (ex91SharePrice (c₁ ω) (c₂ ω)) (ex91SharePrice (c₂ ω) (c₁ ω))
        ∂P ≤ ∫ ω, saiProfit 1 1 1 (c₁ ω) (ex91Strat ce (c₁ ω)) (ex91Strat ce (c₂ ω)) ∂P) ∧
      (∫ ω, saiProfit 1 1 1 (c₂ ω) (ex91SharePrice (c₂ ω) (c₁ ω)) (ex91SharePrice (c₁ ω) (c₂ ω))
        ∂P ≤ ∫ ω, saiProfit 1 1 1 (c₂ ω) (ex91Strat ce (c₂ ω)) (ex91Strat ce (c₁ ω)) ∂P) ∧
      (0 < σ2 →
        ∫ ω, saiProfit 1 1 1 (c₁ ω) (ex91SharePrice (c₁ ω) (c₂ ω))
          (ex91SharePrice (c₂ ω) (c₁ ω)) ∂P <
          ∫ ω, saiProfit 1 1 1 (c₁ ω) (ex91Strat ce (c₁ ω)) (ex91Strat ce (c₂ ω)) ∂P) := by
  obtain ⟨-, -, -, -, n1, n2⟩ := exercise_9_1_i h
  obtain ⟨-, s1, s2⟩ := exercise_9_1_ii h
  have hσ : 0 ≤ σ2 := h.var₁ ▸ variance_nonneg c₁ P
  rw [n1, n2, s1, s2]
  refine ⟨by linarith, by linarith, fun hpos => by linarith⟩

/-- A fair coin on `Bool`: probability `1/2` on each value. -/
noncomputable def ex91Coin : Measure Bool :=
  (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

/-- The cost `1` (if `true`) or `0` (if `false`). -/
def ex91CoinCost (t : Bool) : ℝ := if t then 1 else 0

theorem ex91Coin_isProbabilityMeasure : IsProbabilityMeasure ex91Coin := by
  constructor
  simp only [ex91Coin, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

theorem ex91Coin_integral (f : Bool → ℝ) : ∫ t, f t ∂ex91Coin = (f true + f false) / 2 := by
  rw [ex91Coin, integral_smul_measure, integral_add_measure Integrable.of_finite
    Integrable.of_finite, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- **Exercise 9.1** (Tirole, p. 363), a nondegenerate example of the hypotheses: two independent
fair coins with costs in `{0, 1}`, so `cᵉ = 1/2` and `σ² = 1/4 > 0`. -/
theorem ex91Costs_coin :
    Ex91Costs (ex91Coin.prod ex91Coin) (fun ω => ex91CoinCost ω.1) (fun ω => ex91CoinCost ω.2)
      (1 / 2) (1 / 4) := by
  have := ex91Coin_isProbabilityMeasure
  have hb : ∀ t, ‖ex91CoinCost t‖ ≤ 1 := fun t => by
    unfold ex91CoinCost; split_ifs <;> norm_num
  have e1 : ∫ ω, ex91CoinCost ω.1 ∂(ex91Coin.prod ex91Coin) = 1 / 2 := by
    rw [integral_fun_fst, probReal_univ, one_smul, ex91Coin_integral]
    norm_num [ex91CoinCost]
  have e2 : ∫ ω, ex91CoinCost ω.2 ∂(ex91Coin.prod ex91Coin) = 1 / 2 := by
    rw [integral_fun_snd, probReal_univ, one_smul, ex91Coin_integral]
    norm_num [ex91CoinCost]
  refine ⟨MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => hb ω.1),
    MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => hb ω.2),
    indepFun_prod (measurable_of_countable _) (measurable_of_countable _), e1, e2, ?_, ?_⟩
  · rw [variance_eq_integral (measurable_of_countable _).aemeasurable, e1,
      integral_fun_fst (f := fun t => (ex91CoinCost t - 1 / 2) ^ 2), probReal_univ, one_smul,
      ex91Coin_integral]
    norm_num [ex91CoinCost]
  · rw [variance_eq_integral (measurable_of_countable _).aemeasurable, e2,
      integral_fun_snd (f := fun t => (ex91CoinCost t - 1 / 2) ^ 2), probReal_univ, one_smul,
      ex91Coin_integral]
    norm_num [ex91CoinCost]

end TIO.InformationStrategicBehavior

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Dynamics, accommodation and tacit collusion

Tirole, §9.2 (pp. 364-365) and §9.3 (pp. 365-367), equations (9.5)-(9.7), footnotes 14-23.

* **§9.2.** Footnote 14's sorting condition: the cross partial
  `∂/∂cᵢ ∂/∂pᵢ[(pᵢ − cᵢ)Dᵢ]` equals `−∂Dᵢ/∂pᵢ`, positive iff residual demand falls with the own
  price (`footnote_9_14`). The signal-extraction problem of the signal-jamming model:
  a rival's demand observation cannot separate the demand intercept from the hidden price
  (`claim_9_2_a`).
* **Ortega-Reichert (pp. 365-366).** First-order stochastic dominance in a parameter
  (`IsFOSDParam`, footnote 17); the exponential family `F(c|λ) = 1 − e^{−λc}` is FOSD-ordered and
  has the monotone likelihood ratio property; Tirole's gamma density integrates to one; with the
  gamma prior the posterior of `λ` given a cost `c` is gamma `(r + 1, Δ + c)` with mean
  `(r + 1)/(Δ + c)`, strictly decreasing in `c`: a low cost signals a high `λ` (footnotes 17-18).
  Ortega-Reichert's closed-form perfect Bayesian equilibrium is cited, not derived (OPEN).
* **Riordan-type model (pp. 366-367).** Zero cost, demand `qᵢ = a − pᵢ + pⱼ`, unknown intercept
  `a` with law `μ` on `ℝ` (`RjIntercept`: probability measure with finite second moment, instance
  `rjIntercept_gaussian`). One period: unique (global) best response `(aᵉ + pⱼ)/2` and unique
  Bertrand equilibrium `aᵉ`. Two periods: (9.5), the conjectural variation `γ = 1`, the
  second-period best response, the envelope theorem, (9.6), and (9.7): with `δ < 4` (the global
  second-order condition of footnote 22) the symmetric equilibrium exists and is unique, with
  first-period price `α = aᵉ(1 + δ)` (`rj_symmetric_eqm_iff`, `eq_9_7_eqm`); each deviation is
  strictly unprofitable. For `δ > 4` there is no symmetric equilibrium
  (`footnote_9_22_counter`). Footnote 23 is proved for the Cournot analogue: the conjectural
  variation is `−1/3`.

Departures (recorded in the corrections file): the intercept `a` ranges over `ℝ` and demand may be
negative (as Tirole says, "for simplicity"); `δ` is any real with `δ < 4` (Tirole: a discount
factor); the equilibrium is written as the symmetric equilibrium of the signal-jamming game with
firm `j` holding the point belief `ã` (on path it learns `a` exactly); the gamma facts hold for
all `r > 0` (Tirole: `r ≥ 2`); footnote 23 is proved in a linear Cournot analogue.
-/

namespace TIO.InformationStrategicBehavior

open TIO.ShortRunPriceCompetition MeasureTheory ProbabilityTheory

/-! ### §9.2 Dynamics: a heuristic approach (pp. 364-365) -/

/-- **Footnote 14** (Tirole, §9.2, p. 365). The sorting condition. Let firm `i`'s residual
demand `p ↦ D p` (rivals' prices fixed) have derivative `D'` at `pᵢ`. The marginal profit is
`∂/∂pᵢ[(pᵢ − cᵢ)D] = D(pᵢ) + (pᵢ − cᵢ)D'`, its derivative in `cᵢ` is `−D'`, and the sorting
condition `∂/∂cᵢ(∂/∂pᵢ[(pᵢ − cᵢ)D]) > 0` holds iff `D' < 0`; then raising the price is marginally
less costly to a higher-cost firm. -/
theorem footnote_9_14 {D : ℝ → ℝ} {D' p c : ℝ} (hD : HasDerivAt D D' p) :
    HasDerivAt (fun p => (p - c) * D p) (D p + (p - c) * D') p ∧
      HasDerivAt (fun c => D p + (p - c) * D') (-D') c ∧ (0 < -D' ↔ D' < 0) ∧
        (D' < 0 → ∀ c', c < c' → D p + (p - c) * D' < D p + (p - c') * D') := by
  refine ⟨?_, ?_, neg_pos, fun h c' hc => by nlinarith⟩
  · convert ((hasDerivAt_id' p).sub_const c).mul hD using 1
    ring
  · convert (((hasDerivAt_id' c).const_sub p).mul_const D').const_add (D p) using 1
    ring

/-- **Footnote 14** (Tirole, p. 365), linear instance: for `Dᵢ = a − b pᵢ + d pⱼ` (§9.1) the
sorting cross partial is `b`, so the sorting condition holds iff `b > 0`. -/
theorem footnote_9_14_linear (a b d q p c : ℝ) :
    HasDerivAt (fun c => (a - b * p + d * q) + (p - c) * (-b)) b c := by
  have h := (footnote_9_14 (c := c) ((((hasDerivAt_id' p).const_mul b).const_sub a).add_const
    (d * q))).2.1
  simpa using h

/-- Demand `qᵢ = a − pᵢ + pⱼ` of the Riordan-type model (Tirole, §9.3, p. 366). -/
def rjDemand (a p q : ℝ) : ℝ := a - p + q

/-- **Claim** (Tirole, §9.2, p. 365): the signal-extraction problem of the signal-jamming model.
Firm 2 observes only its demand `a − p₂ + p₁`, which depends on the demand state `a` and firm 1's
unobserved price `p₁` only through `a + p₁`: a lower price `p₁ − t` is indistinguishable from a
lower demand state `a − t`. Once `p₁` is known, the observation reveals `a`. -/
theorem claim_9_2_a (a p₁ p₂ t : ℝ) :
    rjDemand (a - t) p₂ p₁ = rjDemand a p₂ (p₁ - t) ∧
      ∀ a', rjDemand a p₂ p₁ = rjDemand a' p₂ p₁ → a = a' := by
  refine ⟨by unfold rjDemand; ring, fun a' h => ?_⟩
  unfold rjDemand at h
  linarith

/-! ### §9.3 Ortega-Reichert's model: stochastic dominance (pp. 365-366, fns 17-18) -/

/-- **Footnote 17** (Tirole, §9.3, p. 366). `λ` is a parameter of first-order stochastic
dominance for the family of cdfs `F(c|λ)` (on the parameter set `Λ` and cost set `C`): `λ > λ'`
implies `F(c|λ) ≥ F(c|λ')` for all `c`, i.e. a higher `λ` puts more weight on low costs. -/
def IsFOSDParam (F : ℝ → ℝ → ℝ) (Λ C : Set ℝ) : Prop :=
  ∀ lam ∈ Λ, ∀ lam' ∈ Λ, lam' < lam → ∀ c ∈ C, F c lam' ≤ F c lam

/-- **Footnote 18** (Tirole, p. 366). The exponential cdf `F(c|λ) = 1 − e^{−λc}` (`c, λ > 0`). -/
noncomputable def orExpCDF (c lam : ℝ) : ℝ := 1 - Real.exp (-(lam * c))

/-- **Footnote 18** (Tirole, p. 366). The exponential density `f(c|λ) = λ e^{−λc}`. -/
noncomputable def orExpDens (lam c : ℝ) : ℝ := lam * Real.exp (-(lam * c))

/-- **Footnote 18** (Tirole, p. 366). The gamma density
`g(λ) = Δʳ λ^{r−1} e^{−Δλ}/Γ(r)`. -/
noncomputable def orGammaDens (Δ r lam : ℝ) : ℝ :=
  Δ ^ r * lam ^ (r - 1) * Real.exp (-(Δ * lam)) / Real.Gamma r

/-- **Footnote 18** (Tirole, p. 366): `f(c|λ) = λe^{−λc}` is the density of `F(c|λ)`. -/
theorem footnote_9_18_density (c lam : ℝ) :
    HasDerivAt (fun c => orExpCDF c lam) (orExpDens lam c) c := by
  have e : (fun c => orExpCDF c lam) = fun c => 1 - Real.exp (-lam * c) := by
    funext c; unfold orExpCDF; ring_nf
  rw [e]
  convert (((hasDerivAt_id' c).const_mul (-lam)).exp).const_sub 1 using 1
  unfold orExpDens
  ring_nf

/-- **Footnotes 17-18** (Tirole, p. 366): the exponential family is ordered by first-order
stochastic dominance in `λ > 0` on costs `c ≥ 0` (strictly for `c > 0`). -/
theorem footnote_9_18_fosd :
    IsFOSDParam orExpCDF (Set.Ioi 0) (Set.Ici 0) ∧
      ∀ lam lam' c : ℝ, lam' < lam → 0 < c → orExpCDF c lam' < orExpCDF c lam := by
  refine ⟨fun lam _ lam' _ hl c hc => ?_, fun lam lam' c hl hc => ?_⟩
  · have hc' : (0 : ℝ) ≤ c := hc
    unfold orExpCDF
    have := Real.exp_le_exp.mpr (show -(lam * c) ≤ -(lam' * c) by nlinarith)
    linarith
  · unfold orExpCDF
    have := Real.exp_lt_exp.mpr (show -(lam * c) < -(lam' * c) by nlinarith)
    linarith

/-- **Footnote 17** (Tirole, p. 366), precise form of "a low cost signals a high `λ`": the
exponential family has the strict monotone likelihood ratio property. For `λ' < λ` and costs
`c < c'`, `f(c|λ) f(c'|λ') > f(c|λ') f(c'|λ)`: the likelihood ratio `f(·|λ)/f(·|λ')` strictly
decreases in the cost. -/
theorem footnote_9_17_mlrp {lam lam' c c' : ℝ} (hl' : 0 < lam') (hl : lam' < lam) (hc : c < c') :
    orExpDens lam' c * orExpDens lam c' < orExpDens lam c * orExpDens lam' c' := by
  unfold orExpDens
  have hlam : 0 < lam := hl'.trans hl
  have e1 : lam' * Real.exp (-(lam' * c)) * (lam * Real.exp (-(lam * c'))) =
      lam * lam' * Real.exp (-(lam' * c) + -(lam * c')) := by rw [Real.exp_add]; ring
  have e2 : lam * Real.exp (-(lam * c)) * (lam' * Real.exp (-(lam' * c'))) =
      lam * lam' * Real.exp (-(lam * c) + -(lam' * c')) := by rw [Real.exp_add]; ring
  rw [e1, e2]
  have := Real.exp_lt_exp.mpr (show -(lam' * c) + -(lam * c') < -(lam * c) + -(lam' * c') by
    nlinarith)
  exact mul_lt_mul_of_pos_left this (by positivity)

/-- Tirole's gamma density is Mathlib's `gammaPDFReal r Δ` (shape `r`, rate `Δ`) on `λ ≥ 0`. -/
theorem orGammaDens_eq_gammaPDFReal {Δ r lam : ℝ} (hl : 0 ≤ lam) :
    orGammaDens Δ r lam = gammaPDFReal r Δ lam := by
  unfold orGammaDens gammaPDFReal
  simp only [hl, ↓reduceIte]
  ring

/-- **Footnote 18** (Tirole, p. 366): the gamma density integrates to one over `λ > 0` (for all
`Δ > 0`, `r > 0`; Tirole takes `r ≥ 2`). -/
theorem footnote_9_18_gamma {Δ r : ℝ} (hΔ : 0 < Δ) (hr : 0 < r) :
    ∫ lam in Set.Ioi 0, orGammaDens Δ r lam = 1 := by
  have e : (fun lam => orGammaDens Δ r lam) =
      fun lam => Δ ^ r / Real.Gamma r * (lam ^ (r - 1) * Real.exp (-(Δ * lam))) := by
    funext lam
    unfold orGammaDens
    ring
  rw [e, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hr hΔ,
    Real.div_rpow zero_le_one hΔ.le, Real.one_rpow]
  have h1 : 0 < Δ ^ r := Real.rpow_pos_of_pos hΔ r
  have h2 : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
  field_simp

/-- Bayes' rule in the exponential-gamma model (Tirole, fn 18, p. 366): likelihood times prior
is the marginal density `r Δʳ/(Δ + c)^{r+1}` times the gamma `(r + 1, Δ + c)` density. -/
theorem orExp_mul_gamma {Δ r c lam : ℝ} (hΔ : 0 < Δ) (hr : 0 < r) (hc : 0 ≤ c) (hl : 0 < lam) :
    orExpDens lam c * orGammaDens Δ r lam =
      r * Δ ^ r / (Δ + c) ^ (r + 1) * orGammaDens (Δ + c) (r + 1) lam := by
  unfold orExpDens orGammaDens
  have hΔc : 0 < Δ + c := by linarith
  rw [Real.Gamma_add_one hr.ne', show r + 1 - 1 = r - 1 + 1 by ring,
    Real.rpow_add_one hl.ne', Real.rpow_add_one hΔc.ne']
  have e : Real.exp (-(lam * c)) * Real.exp (-(Δ * lam)) = Real.exp (-((Δ + c) * lam)) := by
    rw [← Real.exp_add]; ring_nf
  have h1 : 0 < (Δ + c) ^ r := Real.rpow_pos_of_pos hΔc r
  have h2 : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
  rw [← e]
  field_simp

/-- The mean of the gamma `(k, β)` distribution is `k/β`. -/
theorem orGamma_mean {β k : ℝ} (hβ : 0 < β) (hk : 0 < k) :
    ∫ lam in Set.Ioi 0, lam * orGammaDens β k lam = k / β := by
  have e : ∀ lam ∈ Set.Ioi (0 : ℝ), lam * orGammaDens β k lam =
      k / β * orGammaDens β (k + 1) lam := by
    intro lam hl
    have hl : (0 : ℝ) < lam := hl
    unfold orGammaDens
    rw [Real.Gamma_add_one hk.ne', show k + 1 - 1 = k - 1 + 1 by ring,
      Real.rpow_add_one hl.ne', Real.rpow_add_one hβ.ne']
    have h1 : 0 < β ^ k := Real.rpow_pos_of_pos hβ k
    have h2 : 0 < Real.Gamma k := Real.Gamma_pos_of_pos hk
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    footnote_9_18_gamma hβ (by linarith), mul_one]

/-- **Footnotes 17-18** (Tirole, p. 366), precise form of "a low `cᵢᴬ` signals that `λ` is likely
to be high" in the exponential-gamma model. With prior `g = Gamma(r, Δ)` and observed cost `c ≥ 0`,
(i) the posterior density `f(c|λ)g(λ)/m(c)` is the `Gamma(r + 1, Δ + c)` density, where
`m(c) = r Δʳ/(Δ + c)^{r+1}` is the marginal density of `c` (it integrates out correctly), and
(ii) the posterior mean of `λ` is `(r + 1)/(Δ + c)`, strictly decreasing in `c`. -/
theorem footnote_9_17_posterior {Δ r c : ℝ} (hΔ : 0 < Δ) (hr : 0 < r) (hc : 0 ≤ c) :
    (∫ lam in Set.Ioi 0, orExpDens lam c * orGammaDens Δ r lam) = r * Δ ^ r / (Δ + c) ^ (r + 1) ∧
      (∀ lam, 0 < lam → orExpDens lam c * orGammaDens Δ r lam /
        (r * Δ ^ r / (Δ + c) ^ (r + 1)) = orGammaDens (Δ + c) (r + 1) lam) ∧
      (∫ lam in Set.Ioi 0, lam * orGammaDens (Δ + c) (r + 1) lam) = (r + 1) / (Δ + c) ∧
      ∀ c', c < c' → (r + 1) / (Δ + c') < (r + 1) / (Δ + c) := by
  have hΔc : 0 < Δ + c := by linarith
  have hm : 0 < r * Δ ^ r / (Δ + c) ^ (r + 1) := by
    have := Real.rpow_pos_of_pos hΔ r
    have := Real.rpow_pos_of_pos hΔc (r + 1)
    positivity
  refine ⟨?_, fun lam hl => ?_, orGamma_mean hΔc (by linarith), fun c' hc' => ?_⟩
  · rw [setIntegral_congr_fun measurableSet_Ioi (fun lam hl => orExp_mul_gamma hΔ hr hc hl),
      integral_const_mul, footnote_9_18_gamma hΔc (by linarith), mul_one]
  · rw [orExp_mul_gamma hΔ hr hc hl]
    field_simp
  · exact div_lt_div_of_pos_left (by linarith) hΔc (by linarith)

/-! ### §9.3 The Riordan-type model: one period (p. 366) -/

/-- Profit with zero marginal cost, `pᵢ(a − pᵢ + pⱼ)`, is §9.1's `saiProfit a 1 1 0`. -/
theorem rjProfit_eq (a p q : ℝ) : saiProfit a 1 1 0 p q = rjDemand a p q * p := by
  unfold saiProfit rjDemand
  ring

/-- **The model** (Tirole, §9.3, p. 366): the law `μ` of the unknown intercept `a` on the real
line, with finite mean `aᵉ = ∫ a dμ` and finite second moment. -/
structure RjIntercept (μ : Measure ℝ) : Prop where
  isProb : IsProbabilityMeasure μ
  int1 : Integrable (fun a => a) μ
  int2 : Integrable (fun a => a ^ 2) μ

/-- Instance: a normal intercept `a ~ N(m, v)` ("distributed along the real line"). -/
theorem rjIntercept_gaussian (m : ℝ) (v : NNReal) : RjIntercept (gaussianReal m v) where
  isProb := inferInstance
  int1 := (memLp_id_gaussianReal 1).integrable le_rfl
  int2 := (memLp_id_gaussianReal 2).integrable_sq

/-- Expected one-period profit `E[(a − pᵢ + pⱼ)pᵢ]` (Tirole, p. 366). -/
noncomputable def rjExpProfit (μ : Measure ℝ) (p q : ℝ) : ℝ := ∫ a, saiProfit a 1 1 0 p q ∂μ

/-- **Footnote 21** (Tirole, §9.3, p. 367) and the one-period reaction curve (p. 366): with
known intercept `a`, `p` is a (global) best response to `q` iff `p = (a + q)/2`. -/
theorem rj_bestResp_iff (a p q : ℝ) :
    IsBestResp (saiProfit a 1 1 0) q p ↔ p = (a + q) / 2 := by
  have e : saiBR a 1 1 0 q = (a + q) / 2 := by unfold saiBR; ring
  rw [eq_9_1 one_pos, e]

/-- **Footnote 21** (Tirole, §9.3, p. 367). With known intercept `a`, the reaction curves are
`pᵢᴮ = (a + pⱼᴮ)/2`, and the unique (Bertrand) equilibrium is `pᵢᴮ = pⱼᴮ = a`. -/
theorem footnote_9_21 (a p q : ℝ) :
    IsNashPair (saiProfit a 1 1 0) (saiProfit a 1 1 0) p q ↔ p = a ∧ q = a := by
  rw [isNashPair_iff_bestResp, rj_bestResp_iff, rj_bestResp_iff]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    constructor <;> ring

/-- **Claim** (Tirole, §9.3, p. 366). One-period model: firm `i`'s expected profit is
`E(a − pᵢ + pⱼ)pᵢ = (aᵉ − pᵢ + pⱼ)pᵢ`, and it is maximised (globally, uniquely) at
`pᵢ = (aᵉ + pⱼ)/2`. -/
theorem claim_9_3_c {μ : Measure ℝ} (h : RjIntercept μ) (p q : ℝ) :
    rjExpProfit μ p q = saiProfit (∫ a, a ∂μ) 1 1 0 p q ∧
      (IsBestResp (rjExpProfit μ) q p ↔ p = ((∫ a, a ∂μ) + q) / 2) := by
  have := h.isProb
  have key : ∀ p q, rjExpProfit μ p q = saiProfit (∫ a, a ∂μ) 1 1 0 p q := by
    intro p q
    have e : (fun a => saiProfit a 1 1 0 p q) = fun a => a * p + (q - p) * p := by
      funext a; unfold saiProfit; ring
    unfold rjExpProfit
    rw [e, integral_add (h.int1.mul_const p) (integrable_const _), integral_mul_const,
      integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    unfold saiProfit
    ring
  have e : rjExpProfit μ = saiProfit (∫ a, a ∂μ) 1 1 0 := funext fun p => funext (key p)
  exact ⟨key p q, by rw [e, rj_bestResp_iff]⟩

/-- **Claim** (Tirole, §9.3, p. 366). By symmetry, the static Bertrand equilibrium under
incomplete information is `p₁ = p₂ = aᵉ`, and it is the unique equilibrium. -/
theorem claim_9_3_d {μ : Measure ℝ} (h : RjIntercept μ) (p₁ p₂ : ℝ) :
    IsNashPair (rjExpProfit μ) (rjExpProfit μ) p₁ p₂ ↔ p₁ = ∫ a, a ∂μ ∧ p₂ = ∫ a, a ∂μ := by
  have e : rjExpProfit μ = saiProfit (∫ a, a ∂μ) 1 1 0 :=
    funext fun p => funext fun q => (claim_9_3_c h p q).1
  rw [e, footnote_9_21]

/-! ### §9.3 The Riordan-type model: two periods (p. 367) -/

/-- **Claim** (Tirole, §9.3, p. 367). On the equilibrium path both firms charge `α` in period A
and firm `i` observes `Dᵢᴬ = a − α + α = a`: it learns the intercept perfectly, and the
second-period game is one of complete information, whose Bertrand equilibrium has both firms
charging `a` (footnote 21). -/
theorem claim_9_3_e (a α : ℝ) :
    rjDemand a α α = a ∧ (∀ a', rjDemand a α α = rjDemand a' α α → a = a') ∧
      IsNashPair (saiProfit a 1 1 0) (saiProfit a 1 1 0) a a := by
  refine ⟨by unfold rjDemand; ring, fun a' h' => by unfold rjDemand at h'; linarith, ?_⟩
  exact (footnote_9_21 a a a).2 ⟨rfl, rfl⟩

/-- **(9.5)** (Tirole, p. 367). Firm `j`'s perception `ã(pᵢᴬ) = a + (pᵢᴬ − α)` of the intercept
after firm `i` secretly charges `pᵢᴬ` while `j` expects `α`. -/
def rjPerceived (a α p : ℝ) : ℝ := a + (p - α)

/-- **Claim** (Tirole, §9.3, p. 367). If firm `i` deviates to `pᵢᴬ`, firm `j` observes
`Dⱼᴬ = a − α + pᵢᴬ`; its perception `ã` solves `a − α + pᵢᴬ = ã − α + α`, and it is erroneous
exactly when `i` deviated. -/
theorem claim_9_3_f (a α p : ℝ) :
    rjDemand a α p = a - α + p ∧ rjDemand (rjPerceived a α p) α α = rjDemand a α p ∧
      (rjPerceived a α p ≠ a ↔ p ≠ α) := by
  refine ⟨by unfold rjDemand; ring, by unfold rjDemand rjPerceived; ring, ?_⟩
  unfold rjPerceived
  constructor
  · intro h1 h2
    exact h1 (by rw [h2]; ring)
  · intro h1 h2
    exact h1 (by linarith)

/-- **(9.5)** (Tirole, p. 367). The perception `ã` solving `a − α + pᵢᴬ = ã − α + α` is unique and
equals `ã(pᵢᴬ) = a + (pᵢᴬ − α)`. -/
theorem eq_9_5 (a α p at' : ℝ) :
    rjDemand a α p = rjDemand at' α α ↔ at' = rjPerceived a α p := by
  unfold rjDemand rjPerceived
  constructor <;> intro h <;> linarith

/-- **Claim** (Tirole, §9.3, p. 367). In period B firm `j` believes it plays the
complete-information game with intercept `ã(pᵢᴬ)`, whose unique Bertrand equilibrium has both
firms charging `ã(pᵢᴬ)`; so it charges `pⱼᴮ = ã(pᵢᴬ)`, and the "conjectural variation" is
`dpⱼᴮ/dpᵢᴬ = γ = 1`. -/
theorem claim_9_3_g (a α p : ℝ) :
    (∀ q₁ q₂, IsNashPair (saiProfit (rjPerceived a α p) 1 1 0)
        (saiProfit (rjPerceived a α p) 1 1 0) q₁ q₂ ↔
          q₁ = rjPerceived a α p ∧ q₂ = rjPerceived a α p) ∧
      HasDerivAt (fun p => rjPerceived a α p) 1 p := by
  refine ⟨fun q₁ q₂ => footnote_9_21 _ q₁ q₂, ?_⟩
  unfold rjPerceived
  simpa using ((hasDerivAt_id' p).sub_const α).const_add a

/-- Firm `i`'s second-period price `a + (pᵢᴬ − α)/2` after a first-period price `pᵢᴬ`. -/
noncomputable def rjBR2 (a α p : ℝ) : ℝ := a + (p - α) / 2

/-- **Claim** (Tirole, §9.3, p. 367). Firm `i`, not fooled about `a`, maximises
`[a − pᵢᴮ + ã(pᵢᴬ)]pᵢᴮ`; its unique (global) best response is
`pᵢᴮ = (a + ã(pᵢᴬ))/2 = a + (pᵢᴬ − α)/2`. -/
theorem claim_9_3_h (a α p pB : ℝ) :
    (IsBestResp (saiProfit a 1 1 0) (rjPerceived a α p) pB ↔ pB = rjBR2 a α p) ∧
      rjBR2 a α p = (a + rjPerceived a α p) / 2 := by
  have e : (a + rjPerceived a α p) / 2 = rjBR2 a α p := by unfold rjPerceived rjBR2; ring
  rw [rj_bestResp_iff, e]
  exact ⟨Iff.rfl, rfl⟩

/-- Firm `i`'s maximised second-period profit after a first-period price `pᵢᴬ`. -/
noncomputable def rjValue2 (a α p : ℝ) : ℝ :=
  saiProfit a 1 1 0 (rjBR2 a α p) (rjPerceived a α p)

theorem rjValue2_eq (a α p : ℝ) :
    rjValue2 a α p = a ^ 2 + ((p - α) * a + (p - α) ^ 2 / 4) := by
  unfold rjValue2 saiProfit rjBR2 rjPerceived
  ring

/-- **Claim** (Tirole, §9.3, p. 367): the envelope theorem. The second-period profit holding
`pᵢᴮ` fixed has derivative `pᵢᴮ · dã/dpᵢᴬ = pᵢᴮ` in `pᵢᴬ`; the maximised second-period profit
`V(pᵢᴬ) = (pᵢᴮ)²` has the same derivative `pᵢᴮ = a + (pᵢᴬ − α)/2`; and its expectation over `a`
is `aᵉ + (pᵢᴬ − α)/2`. -/
theorem claim_9_3_i {μ : Measure ℝ} (h : RjIntercept μ) (a α p pB : ℝ) :
    HasDerivAt (fun p => saiProfit a 1 1 0 pB (rjPerceived a α p)) pB p ∧
      rjValue2 a α p = rjBR2 a α p ^ 2 ∧
      HasDerivAt (fun p => rjValue2 a α p) (rjBR2 a α p) p ∧
      ∫ a, rjBR2 a α p ∂μ = (∫ a, a ∂μ) + (p - α) / 2 := by
  have := h.isProb
  refine ⟨?_, by unfold rjValue2 saiProfit rjBR2 rjPerceived; ring, ?_, ?_⟩
  · have e : (fun p => saiProfit a 1 1 0 pB (rjPerceived a α p)) =
        fun p => pB * (2 * a - pB - α) + pB * p := by
      funext p; unfold saiProfit rjPerceived; ring
    rw [e]
    convert ((hasDerivAt_id' p).const_mul pB).const_add (pB * (2 * a - pB - α)) using 1
    ring
  · have hf : HasDerivAt (fun p => a + (p - α) / 2) (1 / 2) p := by
      simpa using (((hasDerivAt_id' p).sub_const α).div_const 2).const_add a
    have e : (fun p => rjValue2 a α p) = fun p => (a + (p - α) / 2) * (a + (p - α) / 2) := by
      funext p
      unfold rjValue2 saiProfit rjBR2 rjPerceived
      ring
    rw [e]
    convert hf.mul hf using 1
    unfold rjBR2
    ring
  · unfold rjBR2
    rw [integral_add h.int1 (integrable_const _), integral_const]
    simp

/-- Firm `i`'s expected discounted two-period profit when firm `j` charges `α` in period A and
`ã(pᵢᴬ)` in period B, and `i` charges `pᵢᴬ` and then plays its second-period best response. -/
noncomputable def rjPayoff (μ : Measure ℝ) (δ α p : ℝ) : ℝ :=
  ∫ a, saiProfit a 1 1 0 p α ∂μ + δ * ∫ a, rjValue2 a α p ∂μ

theorem rjValue2_integrable {μ : Measure ℝ} (h : RjIntercept μ) (α p : ℝ) :
    Integrable (fun a => rjValue2 a α p) μ := by
  have := h.isProb
  have e : (fun a => rjValue2 a α p) = fun a => a ^ 2 + ((p - α) * a + (p - α) ^ 2 / 4) :=
    funext fun a => rjValue2_eq a α p
  rw [e]
  exact h.int2.add ((h.int1.const_mul _).add (integrable_const _))

/-- Closed form of the two-period payoff: with `x = pᵢᴬ − α`,
`W(pᵢᴬ) = W(α) + x (aᵉ − α + δaᵉ) − (1 − δ/4) x²`. -/
theorem rjPayoff_sub {μ : Measure ℝ} (h : RjIntercept μ) (δ α p : ℝ) :
    rjPayoff μ δ α p = rjPayoff μ δ α α + (p - α) * ((∫ a, a ∂μ) - α + δ * ∫ a, a ∂μ) -
      (1 - δ / 4) * (p - α) ^ 2 := by
  have := h.isProb
  have hW : ∀ p, rjPayoff μ δ α p = ((∫ a, a ∂μ) - p + α) * p +
      δ * ((∫ a, a ^ 2 ∂μ) + ((p - α) * (∫ a, a ∂μ) + (p - α) ^ 2 / 4)) := by
    intro p
    unfold rjPayoff
    have e1 : (fun a => saiProfit a 1 1 0 p α) = fun a => a * p + (α - p) * p := by
      funext a; unfold saiProfit; ring
    have e2 : (fun a => rjValue2 a α p) = fun a => a ^ 2 + ((p - α) * a + (p - α) ^ 2 / 4) :=
      funext fun a => rjValue2_eq a α p
    have hI1 : Integrable (fun a => (p - α) * a) μ := h.int1.const_mul _
    have hI2 : Integrable (fun a => (p - α) * a + (p - α) ^ 2 / 4) μ :=
      hI1.add (integrable_const _)
    rw [e1, e2, integral_add (h.int1.mul_const p) (integrable_const _), integral_mul_const,
      integral_const, integral_add h.int2 hI2, integral_add hI1 (integrable_const _),
      integral_const_mul, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    ring
  rw [hW p, hW α]
  ring

/-- **(9.6)** (Tirole, p. 367). Firm `i`'s first-order condition in period A: the derivative of
the expected discounted profit is the first-period marginal profit
`d/dpᵢᴬ[(aᵉ − pᵢᴬ + α)pᵢᴬ]` plus `δ` times the expected second-period marginal profit,
`aᵉ − 2pᵢᴬ + α + δ(aᵉ + (pᵢᴬ − α)/2)`. -/
theorem eq_9_6 {μ : Measure ℝ} (h : RjIntercept μ) (δ α p : ℝ) :
    HasDerivAt (rjPayoff μ δ α)
      ((∫ a, a ∂μ) - 2 * p + α + δ * ((∫ a, a ∂μ) + (p - α) / 2)) p := by
  set ae := ∫ a, a ∂μ
  have e : rjPayoff μ δ α = fun p => rjPayoff μ δ α α + ((p - α) * (ae - α + δ * ae) -
      (1 - δ / 4) * ((p - α) * (p - α))) := by
    funext p; rw [rjPayoff_sub h δ α]; ring
  rw [e]
  have hx : HasDerivAt (fun p : ℝ => p - α) 1 p := (hasDerivAt_id' p).sub_const α
  have h2 : HasDerivAt (fun p => rjPayoff μ δ α α + ((p - α) * (ae - α + δ * ae) -
      (1 - δ / 4) * ((p - α) * (p - α))))
      (1 * (ae - α + δ * ae) - (1 - δ / 4) * (1 * (p - α) + (p - α) * 1)) p :=
    ((hx.mul_const (ae - α + δ * ae)).sub ((hx.mul hx).const_mul (1 - δ / 4))).const_add
      (rjPayoff μ δ α α)
  convert h2 using 1
  ring

/-- **Footnote 22** (Tirole, p. 367): the second-order condition. The derivative in (9.6) has
slope `−2 + δ/2` in `pᵢᴬ`, negative iff `δ < 4`; in particular it holds for every discount factor
`0 ≤ δ ≤ 1`. -/
theorem footnote_9_22 (ae α δ p : ℝ) :
    HasDerivAt (fun p => ae - 2 * p + α + δ * (ae + (p - α) / 2)) (-2 + δ / 2) p ∧
      (-2 + δ / 2 < 0 ↔ δ < 4) ∧ (δ ≤ 1 → -2 + δ / 2 < 0) := by
  refine ⟨?_, by constructor <;> intro h <;> linarith, fun h => by linarith⟩
  have e : (fun p => ae - 2 * p + α + δ * (ae + (p - α) / 2)) =
      fun p => (ae + α + δ * ae - δ * α / 2) + (-2 + δ / 2) * p := by
    funext p; ring
  rw [e]
  simpa using ((hasDerivAt_id' p).const_mul (-2 + δ / 2)).const_add
    (ae + α + δ * ae - δ * α / 2)

/-- **(9.7)** (Tirole, p. 367). In a symmetric equilibrium `pᵢᴬ = α`; then (9.6) reads
`aᵉ − α + δaᵉ = 0`, whose unique solution is `α = aᵉ(1 + δ)`. -/
theorem eq_9_7 (ae α δ : ℝ) :
    ae - 2 * α + α + δ * (ae + (α - α) / 2) = 0 ↔ α = ae * (1 + δ) := by
  constructor <;> intro h <;> linarith

/-- **(9.7)** (Tirole, p. 367), global version. Under the second-order condition `δ < 4`
(footnote 22), the first-period price `α` is a global best response for firm `i` (when firm `j`
charges `α` in period A and `ã` in period B and `i` best-responds in period B) iff
`α = aᵉ(1 + δ)`; then every deviation `pᵢᴬ ≠ α` is strictly unprofitable. -/
theorem eq_9_7_eqm {μ : Measure ℝ} (h : RjIntercept μ) {δ : ℝ} (hδ : δ < 4) (α : ℝ) :
    ((∀ p, rjPayoff μ δ α p ≤ rjPayoff μ δ α α) ↔ α = (∫ a, a ∂μ) * (1 + δ)) ∧
      (α = (∫ a, a ∂μ) * (1 + δ) → ∀ p, p ≠ α → rjPayoff μ δ α p < rjPayoff μ δ α α) := by
  set ae := ∫ a, a ∂μ
  have hs : 0 < 1 - δ / 4 := by linarith
  set s := 1 - δ / 4
  set D := ae - α + δ * ae
  have hsub : ∀ p, rjPayoff μ δ α p = rjPayoff μ δ α α + (p - α) * D - s * (p - α) ^ 2 :=
    rjPayoff_sub h δ α
  have hD : α = ae * (1 + δ) ↔ D = 0 := by
    constructor <;> intro h' <;> simp only [D] at * <;> linarith
  refine ⟨⟨fun hall => ?_, fun hα p => ?_⟩, fun hα p hp => ?_⟩
  · rw [hD]
    have h1 := hall (α + D / (2 * s))
    rw [hsub] at h1
    have key : (α + D / (2 * s) - α) * D - s * (α + D / (2 * s) - α) ^ 2 = D ^ 2 / (4 * s) := by
      field_simp
      ring
    have h2 : D ^ 2 / (4 * s) ≤ 0 := by linarith
    have h3 : D ^ 2 ≤ 0 := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * s)).1 h2
      linarith
    nlinarith [sq_nonneg D]
  · rw [hsub p, hD.1 hα]
    nlinarith [sq_nonneg (p - α)]
  · rw [hsub p, hD.1 hα]
    have : 0 < (p - α) ^ 2 := by
      have : p - α ≠ 0 := sub_ne_zero.mpr hp
      positivity
    nlinarith

/-- **Footnote 22** (Tirole, p. 367), failure of the global second-order condition: for `δ > 4`
no first-period price `α` is a symmetric equilibrium (every `α` admits a profitable
deviation). -/
theorem footnote_9_22_counter {μ : Measure ℝ} (h : RjIntercept μ) {δ : ℝ} (hδ : 4 < δ)
    (α : ℝ) : ∃ p, rjPayoff μ δ α α < rjPayoff μ δ α p := by
  set D := (∫ a, a ∂μ) - α + δ * ∫ a, a ∂μ
  rcases le_or_gt 0 D with hD | hD
  · refine ⟨α + 1, ?_⟩
    rw [rjPayoff_sub h δ α (α + 1)]
    nlinarith
  · refine ⟨α - 1, ?_⟩
    rw [rjPayoff_sub h δ α (α - 1)]
    nlinarith

/-- **The two-period model** (Tirole, §9.3, p. 367): the symmetric equilibrium of the
signal-jamming game in which both firms charge `α` in period A. (i) Firm `i` has no profitable
first-period deviation `pᵢᴬ`, given that `j` charges `α` in A and `ã(pᵢᴬ)` in B and `i`
best-responds in B; (ii) in period B firm `i` (knowing `a` and its own deviation) best-responds
to `ã(pᵢᴬ)` with `rjBR2`; (iii) firm `j`, which has not observed the deviation, holds the point
belief `ã(pᵢᴬ)` and charges its complete-information Bertrand price, a best response to the
price `ã(pᵢᴬ)` it expects from `i` in the game with intercept `ã(pᵢᴬ)`; (iv) on the equilibrium
path both charge `a` in period B, the complete-information Bertrand equilibrium. -/
def IsRjSymEqm (μ : Measure ℝ) (δ α : ℝ) : Prop :=
  (∀ p, rjPayoff μ δ α p ≤ rjPayoff μ δ α α) ∧
    (∀ a p, IsBestResp (saiProfit a 1 1 0) (rjPerceived a α p) (rjBR2 a α p)) ∧
    (∀ a p, IsBestResp (saiProfit (rjPerceived a α p) 1 1 0) (rjPerceived a α p)
      (rjPerceived a α p)) ∧
    ∀ a, IsNashPair (saiProfit a 1 1 0) (saiProfit a 1 1 0) (rjBR2 a α α) (rjPerceived a α α)

/-- Using the second-period best response in `rjPayoff` is without loss: for `δ ≥ 0`, any
integrable second-period pricing plan `s(a)` of firm `i` earns at most `rjPayoff`. -/
theorem rj_plan_le {μ : Measure ℝ} (h : RjIntercept μ) {δ : ℝ} (hδ : 0 ≤ δ) (α p : ℝ)
    (s : ℝ → ℝ) (hs : Integrable (fun a => saiProfit a 1 1 0 (s a) (rjPerceived a α p)) μ) :
    ∫ a, saiProfit a 1 1 0 p α ∂μ + δ * ∫ a, saiProfit a 1 1 0 (s a) (rjPerceived a α p) ∂μ ≤
      rjPayoff μ δ α p := by
  unfold rjPayoff
  have hle : ∫ a, saiProfit a 1 1 0 (s a) (rjPerceived a α p) ∂μ ≤ ∫ a, rjValue2 a α p ∂μ :=
    integral_mono hs (rjValue2_integrable h α p)
      fun a => ((claim_9_3_h a α p (rjBR2 a α p)).1.2 rfl) (s a)
  nlinarith

/-- **(9.7)** (Tirole, p. 367): existence and uniqueness of the symmetric equilibrium. Under the
second-order condition `δ < 4` (footnote 22), `α` is a symmetric equilibrium first-period price
iff `α = aᵉ(1 + δ)`. -/
theorem rj_symmetric_eqm_iff {μ : Measure ℝ} (h : RjIntercept μ) {δ : ℝ} (hδ : δ < 4)
    (α : ℝ) : IsRjSymEqm μ δ α ↔ α = (∫ a, a ∂μ) * (1 + δ) := by
  have h2 : ∀ a p, IsBestResp (saiProfit a 1 1 0) (rjPerceived a α p) (rjBR2 a α p) :=
    fun a p => (claim_9_3_h a α p _).1.2 rfl
  have h3 : ∀ a p, IsBestResp (saiProfit (rjPerceived a α p) 1 1 0) (rjPerceived a α p)
      (rjPerceived a α p) := fun a p => ((footnote_9_21 _ _ _).2 ⟨rfl, rfl⟩).1
  have h4 : ∀ a, IsNashPair (saiProfit a 1 1 0) (saiProfit a 1 1 0) (rjBR2 a α α)
      (rjPerceived a α α) := fun a =>
    (footnote_9_21 a _ _).2 ⟨by unfold rjBR2; ring, by unfold rjPerceived; ring⟩
  constructor
  · exact fun hE => ((eq_9_7_eqm h hδ α).1).1 hE.1
  · exact fun hα => ⟨((eq_9_7_eqm h hδ α).1).2 hα, h2, h3, h4⟩

/-- **Claim** (Tirole, §9.3, p. 367). Each firm charges `aᵉ(1 + δ)` in the first period rather
than `aᵉ`, the static (single-period) equilibrium price under incomplete information
(`claim_9_3_d`), which is also the average complete-information price (footnote 21); the
first-period price exceeds `aᵉ` iff `δ aᵉ > 0` (e.g. `δ > 0`, `aᵉ > 0`). -/
theorem claim_9_3_j {μ : Measure ℝ} (h : RjIntercept μ) {δ : ℝ} (hδ : δ < 4) :
    IsRjSymEqm μ δ ((∫ a, a ∂μ) * (1 + δ)) ∧
      IsNashPair (rjExpProfit μ) (rjExpProfit μ) (∫ a, a ∂μ) (∫ a, a ∂μ) ∧
      ((∫ a, a ∂μ) < (∫ a, a ∂μ) * (1 + δ) ↔ 0 < δ * ∫ a, a ∂μ) := by
  refine ⟨(rj_symmetric_eqm_iff h hδ _).2 rfl, (claim_9_3_d h _ _).2 ⟨rfl, rfl⟩, ?_⟩
  constructor <;> intro h' <;> nlinarith

/-- Instance: with a normal intercept `a ~ N(1, 1)` and `δ = 1/2`, the symmetric equilibrium
first-period price is `3/2 > 1 = aᵉ`. -/
theorem rj_eqm_instance : IsRjSymEqm (gaussianReal 1 1) (1 / 2) (3 / 2) := by
  have h := (rj_symmetric_eqm_iff (rjIntercept_gaussian 1 1) (δ := 1 / 2) (by norm_num)
    (3 / 2)).2
  rw [integral_id_gaussianReal] at h
  exact h (by norm_num)

/-! ### Footnote 23: quantity competition -/

/-- Firm `j`'s perception of the intercept in the Cournot analogue: inverse demand
`pⱼ = a − qⱼ − qᵢ`; on path both produce `β`, and if `i` secretly produces `qᵢᴬ`, `j` observes
`a − β − qᵢᴬ = ã − β − β`, so `ã = a − (qᵢᴬ − β)`. -/
def rjqPerceived (a β q : ℝ) : ℝ := a - (q - β)

/-- **Footnote 23** (Tirole, §9.3, p. 367), precise version in a Riordan-type Cournot analogue
(zero cost, inverse demand `pᵢ = a − qᵢ − qⱼ`, §9.1's `cqProfit`). (i) `j`'s perception solves
its price observation; (ii) with known intercept `A` the unique Cournot equilibrium is
`q₁ = q₂ = A/3`; so `j` produces `ã/3` in period B, and (iii) the conjectural variation
`dqⱼᴮ/dqᵢᴬ = −1/3` is negative. -/
theorem footnote_9_23 (a β q : ℝ) :
    (∀ at', a - β - q = at' - β - β ↔ at' = rjqPerceived a β q) ∧
      (∀ A q₁ q₂, IsNashPair (cqProfit A 0) (cqProfit A 0) q₁ q₂ ↔ q₁ = A / 3 ∧ q₂ = A / 3) ∧
      HasDerivAt (fun q => rjqPerceived a β q / 3) (-1 / 3) q := by
  refine ⟨fun at' => by unfold rjqPerceived; constructor <;> intro h <;> linarith,
    fun A q₁ q₂ => ?_, ?_⟩
  · rw [isNashPair_iff_bestResp, cq_bestResp_iff, cq_bestResp_iff]
    unfold cqBR
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      constructor <;> ring
  · unfold rjqPerceived
    convert ((((hasDerivAt_id' q).sub_const β).const_sub a).div_const 3) using 1

end TIO.InformationStrategicBehavior

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The Milgrom-Roberts model of limit pricing

Tirole, §9.4 introduction and §9.4.1 (pp. 367-371), equations (9.8)-(9.13), Figure 9.2,
footnotes 24-32.

* **Model (p. 368).** `LPModel`: types `true` (low cost, `L`, probability `x`) and `false`
  (high cost, `H`); first-period monopoly profit `M t p₁`, monopoly prices `pm t`, second-period
  duopoly profits `D1 t`, `D2 t`, discount factor `δ`. The incumbent's total payoff is
  `pay t p₁ enter = M t p₁ + δ (D1 t or M t (pm t))`; the entrant enters iff its expected
  profit `x' D2 L + (1 − x') D2 H` under the posterior `x'` is positive. `IsLPPBE` is the pure
  perfect Bayesian equilibrium (Bayes' rule on path, arbitrary beliefs off path), and
  `isLPPBE_iff_isPBE` proves that it is exactly MWG's `SignalingGame.IsPBE` (Appendix A to
  Chapter 13) for the signalling game `lpGame` when `0 < x < 1`. `LPModel.Hyp` collects Tirole's
  assumptions (strict concavity, continuity, single crossing, (9.8), `Mᵗ > Dᵗ`).
* **Separating equilibria.** Necessity: the high type charges `p_m^H` and is entered on, the low
  type's price satisfies (9.9) and (9.10) (`claim_9_4_d`, `eq_9_9`, `eq_9_10`). Sufficiency: every
  price satisfying (9.9)-(9.10) supports a separating PBE with off-path belief `x' = 0`
  (`claim_9_4_k`), with global deviation checks. (9.11) holds iff the full-information prices are
  not an equilibrium (`eq_9_11`).
* **The interval (§9.4.1.1).** Single crossing (`claim_9_4_f`, from `(p − c)Dᵐ(p)` with falling
  demand), the curves cross at most once (`claim_9_4_g`), the envelope computation of
  `d[M₁(c₁) − D₁(c₁)]/dc₁` (`claim_9_4_h`) and its sign (`claim_9_4_i`); existence of
  `p̿₁ < p̄₁ < p_m^L` with `[p̿₁, p̄₁]` = the separating prices below `p_m^L` (`claim_9_4_e`,
  `figure_9_2`); `p̄₁` is the low type's preferred separating price (`claim_9_4_j`).
* **Refinement (§9.4.1.2).** Prices below `p̄₁` are strictly dominated for the high type in the
  sense of MWG (13.AA.1) (`claim_9_4_l`); with MWG's reasonable beliefs the only separating PBE
  has `p₁ᴸ = p̄₁` (`claim_9_4_m`), and that one exists (`claim_9_4_m_exists`). Conclusions 1-3
  (`claim_9_4_n`, `claim_9_4_o`, `claim_9_4_p`) and footnote 31 (`footnote_9_31`).
* **Pooling (§9.4.1.3).** Every pooling PBE deters entry and so satisfies the weak form of (9.12),
  (9.10) and (9.13) (`eq_9_12`, `claim_9_4_q`, `claim_9_4_r`, `eq_9_13`); an interval around
  `p_m^L` satisfies (9.10) and (9.13) (`claim_9_4_s`); each such price is a pooling PBE price
  (`claim_9_4_t`); pooling at `p_m^L` and Conclusions 1'-3' (`claim_9_4_u`,
  `claim_9_4_u_welfare`).
* **Footnote 32 (p. 371).** With MWG's intuitive criterion (13.AA.4), a pooling PBE violates it iff
  the pooling price exceeds `p_m^L` (`footnote_9_32`); so it eliminates some pooling equilibria
  (`footnote_9_32_some`: in `lpEx`, pooling at `p_m^L` survives, pooling at `p_m^H` does not) and,
  when (9.11) fails strictly, all of them (`footnote_9_32_all`, `footnote_9_32_all_instance`).
* **Instances.** Linear demand `1 − p`, costs `0` and `1/5`, `δ = 1` (`lpEx`): all hypotheses
  hold, the separating prices are exactly `[1/4, 2/5]` and pooling at `1/2` is an equilibrium for
  `x = 3/4`.

Departures (see the corrections file): (9.9)-(9.10) can also hold at prices above `p_m^H`, so
the separating prices are `[p̿₁, p̄₁]` only below `p_m^L` (`lp_sep_above_counter`: an instance
satisfying all of Tirole's assumptions with a separating PBE at `9/10 > p_m^H`; the refinement
still selects `p̄₁`); the existence of `p̿₁` needs a price where the low type's loss reaches
`δ(M^L − D^L)` (`Interval.low`); "(9.12) violated" is proved in its weak form (every pooling PBE
has `x D₂ᴸ + (1 − x) D₂ᴴ ≤ 0`); the envelope formula is proved at differentiable optimisers
satisfying first-order conditions; welfare uses a consumer surplus with derivative `−Dᵐ`.
-/

namespace TIO.InformationStrategicBehavior

open MWG.NoncooperativeGames MWG.SimultaneousMoveGames MWG.AdverseSelection

/-- **Model** (Tirole, §9.4.1, p. 368). The two-type limit-pricing game. Type `true` is the
low-cost incumbent (`L`), `false` the high-cost one (`H`). `M t p` is type `t`'s first-period
monopoly profit at price `p`, `pm t` its monopoly price, `D1 t` and `D2 t` the incumbent's and
the entrant's second-period duopoly profits (`D2` possibly net of entry costs), `δ` the common
discount factor. -/
structure LPModel where
  /-- `M_1^t(p₁)`. -/
  M : Bool → ℝ → ℝ
  /-- `p_m^t`. -/
  pm : Bool → ℝ
  /-- `D_1^t`. -/
  D1 : Bool → ℝ
  /-- `D_2^t`. -/
  D2 : Bool → ℝ
  /-- `δ`. -/
  δ : ℝ

namespace LPModel

variable (m : LPModel)

/-- `M_1^t ≡ M_1^t(p_m^t)` (Tirole, p. 368). -/
def Mm (t : Bool) : ℝ := m.M t (m.pm t)

/-- The incumbent's total payoff when type `t` charges `p` and the entrant enters (`true`) or
stays out (`false`). -/
def pay (t : Bool) (p : ℝ) (enter : Bool) : ℝ :=
  m.M t p + m.δ * (if enter then m.D1 t else m.Mm t)

/-- The entrant's expected profit from entering when it puts probability `ν` on low cost. -/
def entProfit (ν : ℝ) : ℝ := ν * m.D2 true + (1 - ν) * m.D2 false

/-- The first-period loss `M_1^t − M_1^t(p)` of type `t` (the curves of Figure 9.2). -/
def loss (t : Bool) (p : ℝ) : ℝ := m.Mm t - m.M t p

/-- The gain `δ(M_1^t − D_1^t)` of type `t` from deterring entry. -/
def gain (t : Bool) : ℝ := m.δ * (m.Mm t - m.D1 t)

/-- **Perfect Bayesian equilibrium** (Tirole, §9.4.1, p. 369). Pure strategies: prices `s t`,
entry decisions `e p` and posteriors `μ p` (probability of low cost). (i) Each type's price is
optimal given the entry rule; (ii) Bayes' rule on the equilibrium path (prior `x`); (iii) beliefs
are probabilities and entry is a best response to them. -/
def IsLPPBE (x : ℝ) (s : Bool → ℝ) (e : ℝ → Bool) (μ : ℝ → ℝ) : Prop :=
  (∀ t p, m.pay t p (e p) ≤ m.pay t (s t) (e (s t))) ∧
    (∀ p, s true = p → s false = p → μ p = x) ∧
    (∀ p, s true = p → s false ≠ p → μ p = 1) ∧
    (∀ p, s false = p → s true ≠ p → μ p = 0) ∧
    ∀ p, 0 ≤ μ p ∧ μ p ≤ 1 ∧ (e p = true → 0 ≤ m.entProfit (μ p)) ∧
      (e p = false → m.entProfit (μ p) ≤ 0)

/-- **Separating / pooling** (Tirole, p. 369): the first-period price depends / does not depend
on the type. -/
def IsSeparating (s : Bool → ℝ) : Prop := s true ≠ s false

/-- See `IsSeparating`. -/
def IsPooling (s : Bool → ℝ) : Prop := s true = s false

/-- Tirole's standing assumptions (pp. 368-369): `δ > 0`; `M_1^t` strictly concave, continuous,
maximised at `p_m^t`; `p_m^L < p_m^H`; single crossing; (9.8); `M_1^t > D_1^t`. -/
structure Hyp (m : LPModel) : Prop where
  δ_pos : 0 < m.δ
  conc : ∀ t, StrictConcaveOn ℝ Set.univ (m.M t)
  cont : ∀ t, Continuous (m.M t)
  max : ∀ t p, m.M t p ≤ m.Mm t
  pm_lt : m.pm true < m.pm false
  sc : StrictMono fun p => m.M false p - m.M true p
  d2L : m.D2 true < 0
  d2H : 0 < m.D2 false
  mono : ∀ t, m.D1 t < m.Mm t

/-- The further assumptions of §9.4.1.1 used for the interval `[p̿₁, p̄₁]`: the low type
benefits more from monopoly (`claim_9_4_i`), (9.11), and the low type's first-period loss reaches
`δ(M^L − D^L)` at some price below `p_m^L`. -/
structure Interval (m : LPModel) : Prop where
  hyp : m.Hyp
  gain_lt : m.gain false < m.gain true
  eq911 : m.loss false (m.pm true) < m.gain false
  low : ∃ p₀ ≤ m.pm true, m.gain true ≤ m.loss true p₀

end LPModel

open LPModel

/-! ### Strictly concave functions -/

/-- A strictly concave function maximised at `q` is strictly below its maximum elsewhere. -/
theorem lp_lt_max {f : ℝ → ℝ} {q p : ℝ} (hf : StrictConcaveOn ℝ Set.univ f)
    (hq : ∀ y, f y ≤ f q) (hne : p ≠ q) : f p < f q := by
  have h := hf.2 (Set.mem_univ p) (Set.mem_univ q) hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have := hq (1 / 2 * p + 1 / 2 * q)
  linarith

/-- A strictly concave function maximised at `q` is strictly increasing on `(−∞, q]`. -/
theorem lp_strictMonoOn_Iic {f : ℝ → ℝ} {q : ℝ} (hf : StrictConcaveOn ℝ Set.univ f)
    (hq : ∀ y, f y ≤ f q) : StrictMonoOn f (Set.Iic q) := by
  intro a _ b hb hab
  rcases eq_or_lt_of_le (Set.mem_Iic.1 hb) with rfl | hbq
  · exact lp_lt_max hf hq hab.ne
  · have hqa : 0 < q - a := by linarith
    have ht0 : 0 < (q - b) / (q - a) := div_pos (by linarith) hqa
    have ht1 : 0 < 1 - (q - b) / (q - a) := by
      rw [sub_pos, div_lt_one hqa]; linarith
    have h := hf.2 (Set.mem_univ a) (Set.mem_univ q) (hab.trans hbq).ne ht0 ht1 (by ring)
    have hb' : (q - b) / (q - a) * a + (1 - (q - b) / (q - a)) * q = b := by
      field_simp; ring
    simp only [smul_eq_mul, hb'] at h
    have := hq a
    nlinarith [mul_nonneg ht1.le (sub_nonneg.2 this)]

/-- A strictly concave function maximised at `q` is strictly decreasing on `[q, ∞)`. -/
theorem lp_strictAntiOn_Ici {f : ℝ → ℝ} {q : ℝ} (hf : StrictConcaveOn ℝ Set.univ f)
    (hq : ∀ y, f y ≤ f q) : StrictAntiOn f (Set.Ici q) := by
  intro a ha b _ hab
  rcases eq_or_lt_of_le (Set.mem_Ici.1 ha) with rfl | hqa
  · exact lp_lt_max hf hq hab.ne'
  · have hbq : 0 < b - q := by linarith
    have ht0 : 0 < (b - a) / (b - q) := div_pos (by linarith) hbq
    have ht1 : 0 < 1 - (b - a) / (b - q) := by
      rw [sub_pos, div_lt_one hbq]; linarith
    have h := hf.2 (Set.mem_univ q) (Set.mem_univ b) (hqa.trans hab).ne ht0 ht1 (by ring)
    have ha' : (b - a) / (b - q) * q + (1 - (b - a) / (b - q)) * b = a := by
      field_simp; ring
    simp only [smul_eq_mul, ha'] at h
    have := hq b
    nlinarith [mul_nonneg ht0.le (sub_nonneg.2 this)]

namespace LPModel

variable {m : LPModel}

theorem Hyp.loss_nonneg (h : m.Hyp) (t : Bool) (p : ℝ) : 0 ≤ m.loss t p := by
  unfold loss; linarith [h.max t p]

theorem Hyp.loss_self (t : Bool) : m.loss t (m.pm t) = 0 := by
  unfold loss Mm; ring

theorem Hyp.loss_pos (h : m.Hyp) {t : Bool} {p : ℝ} (hp : p ≠ m.pm t) : 0 < m.loss t p := by
  unfold loss Mm; linarith [lp_lt_max (h.conc t) (h.max t) hp]

theorem Hyp.lossAnti (h : m.Hyp) (t : Bool) : StrictAntiOn (m.loss t) (Set.Iic (m.pm t)) :=
  fun _ ha _ hb hab => by
    unfold loss; linarith [lp_strictMonoOn_Iic (h.conc t) (h.max t) ha hb hab]

theorem Hyp.lossMono (h : m.Hyp) (t : Bool) : StrictMonoOn (m.loss t) (Set.Ici (m.pm t)) :=
  fun _ ha _ hb hab => by
    unfold loss; linarith [lp_strictAntiOn_Ici (h.conc t) (h.max t) ha hb hab]

theorem Hyp.gain_pos (h : m.Hyp) (t : Bool) : 0 < m.gain t :=
  mul_pos h.δ_pos (by linarith [h.mono t])

theorem Hyp.continuous_loss (h : m.Hyp) (t : Bool) : Continuous (m.loss t) :=
  continuous_const.sub (h.cont t)

/-- The worst case for the incumbent is entry: `M t p + δ D1 t ≤ pay t p b`. -/
theorem Hyp.pay_ge (h : m.Hyp) (t : Bool) (p : ℝ) (b : Bool) :
    m.M t p + m.δ * m.D1 t ≤ m.pay t p b := by
  have := mul_le_mul_of_nonneg_left (h.mono t).le h.δ_pos.le
  unfold pay
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
  · simp only [↓reduceIte, le_refl]

/-- The best case for the incumbent is no entry: `pay t p b ≤ M t p + δ Mᵗ`. -/
theorem Hyp.pay_le (h : m.Hyp) (t : Bool) (p : ℝ) (b : Bool) :
    m.pay t p b ≤ m.M t p + m.δ * m.Mm t := by
  have := mul_le_mul_of_nonneg_left (h.mono t).le h.δ_pos.le
  unfold pay
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, le_refl]
  · simp only [↓reduceIte]; linarith

theorem entProfit_one : m.entProfit 1 = m.D2 true := by unfold entProfit; ring

theorem entProfit_zero : m.entProfit 0 = m.D2 false := by unfold entProfit; ring

/-- In a PBE, the entrant stays out after a price at which it is sure the cost is low. -/
theorem IsLPPBE.stay_of_one {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool} {μ : ℝ → ℝ} (h : m.Hyp)
    (hp : m.IsLPPBE x s e μ) {p : ℝ} (hμ : μ p = 1) : e p = false := by
  cases he : e p
  · rfl
  · have := (hp.2.2.2.2 p).2.2.1 he
    rw [hμ, entProfit_one] at this
    linarith [h.d2L]

/-- In a PBE, the entrant enters after a price at which it is sure the cost is high. -/
theorem IsLPPBE.enter_of_zero {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool} {μ : ℝ → ℝ} (h : m.Hyp)
    (hp : m.IsLPPBE x s e μ) {p : ℝ} (hμ : μ p = 0) : e p = true := by
  cases he : e p
  · have := (hp.2.2.2.2 p).2.2.2 he
    rw [hμ, entProfit_zero] at this
    linarith [h.d2H]
  · rfl

end LPModel

/-! ### The model: (9.8), footnote 26, the two kinds of equilibria -/

/-- **(9.8)** (Tirole, §9.4.1, p. 368). Under symmetric information the entrant enters iff the
incumbent's cost is high: entering is strictly profitable against the high type and strictly
unprofitable against the low type. -/
theorem eq_9_8 {m : LPModel} (h : m.Hyp) : m.entProfit 1 < 0 ∧ 0 < m.entProfit 0 := by
  rw [LPModel.entProfit_one, LPModel.entProfit_zero]; exact ⟨h.d2L, h.d2H⟩

/-- **Footnote 26** (Tirole, p. 368) and the comparative statics of Chapter 1 quoted on p. 368.
With `M_1^t(p₁) = (p₁ − c_1^t)Dᵐ(p₁)`, strictly decreasing demand differentiable at the monopoly
prices with negative slope, and `c^L < c^H`, the monopoly prices (maximisers) satisfy
`p_m^L < p_m^H`. -/
theorem footnote_9_26 {Dm : ℝ → ℝ} {cL cH pL pH dL dH : ℝ} (hc : cL < cH)
    (hD : StrictAnti Dm) (hdL : HasDerivAt Dm dL pL) (hdH : HasDerivAt Dm dH pH) (hdL0 : dL < 0)
    (hmL : ∀ p, (p - cL) * Dm p ≤ (pL - cL) * Dm pL)
    (hmH : ∀ p, (p - cH) * Dm p ≤ (pH - cH) * Dm pH) : pL < pH := by
  have hw : pL ≤ pH := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 := hmL pH
    have h2 := hmH pL
    have h3 := hD hlt
    nlinarith
  rcases eq_or_lt_of_le hw with heq | hlt
  · exfalso
    subst heq
    have dL' : HasDerivAt (fun p => (p - cL) * Dm p) (1 * Dm pL + (pL - cL) * dL) pL :=
      ((hasDerivAt_id pL).sub_const cL).mul hdL
    have dH' : HasDerivAt (fun p => (p - cH) * Dm p) (1 * Dm pL + (pL - cH) * dL) pL :=
      ((hasDerivAt_id pL).sub_const cH).mul hdL
    have hL0 : 1 * Dm pL + (pL - cL) * dL = 0 :=
      (IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hmL) dL')
    have hH0 : 1 * Dm pL + (pL - cH) * dL = 0 :=
      (IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hmH) dH')
    nlinarith
  · exact hlt

namespace LPModel

variable {m : LPModel} {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool} {μ : ℝ → ℝ}

/-- **Claim** (Tirole, §9.4.1, p. 369). In a separating equilibrium the price fully reveals the
cost (posterior `1` after the low type's price, `0` after the high type's); in a pooling
equilibrium the posterior equals the prior `x`. -/
theorem claim_9_4_c (hp : m.IsLPPBE x s e μ) :
    (IsSeparating s → μ (s true) = 1 ∧ μ (s false) = 0) ∧
      (IsPooling s → μ (s true) = x) := by
  refine ⟨fun hs => ⟨hp.2.2.1 _ rfl hs.symm, hp.2.2.2.1 _ rfl hs⟩, fun hs => hp.2.1 _ rfl hs.symm⟩

/-- **Claim** (Tirole, §9.4.1, p. 369). Necessary conditions for a separating PBE: the high type
charges `p_m^H` and induces entry, the low type deters entry, and the low type's price satisfies
(9.9) and (9.10). -/
theorem claim_9_4_d (h : m.Hyp) (hp : m.IsLPPBE x s e μ) (hs : IsSeparating s) :
    s false = m.pm false ∧ e (s false) = true ∧ e (s true) = false ∧
      m.gain false ≤ m.loss false (s true) ∧ m.loss true (s true) ≤ m.gain true := by
  obtain ⟨h1, h0⟩ := claim_9_4_c hp
  have eH := hp.enter_of_zero h (h1 hs).2
  have eL := hp.stay_of_one h (h1 hs).1
  have hH := hp.1 false (m.pm false)
  have hL := hp.1 true (m.pm true)
  have hdevH := hp.1 false (s true)
  have gH := h.pay_ge false (m.pm false) (e (m.pm false))
  have gL := h.pay_ge true (m.pm true) (e (m.pm true))
  rw [eH] at hH hdevH
  rw [eL] at hL hdevH
  have pH : m.pay false (s false) true = m.M false (s false) + m.δ * m.D1 false := by
    simp [pay]
  have pL : m.pay true (s true) false = m.M true (s true) + m.δ * m.Mm true := by simp [pay]
  have pD : m.pay false (s true) false = m.M false (s true) + m.δ * m.Mm false := by simp [pay]
  rw [pH] at hH hdevH
  rw [pL] at hL
  rw [pD] at hdevH
  refine ⟨?_, eH, eL, ?_, ?_⟩
  · by_contra hne
    have := lp_lt_max (h.conc false) (h.max false) hne
    have hMm : m.Mm false = m.M false (m.pm false) := rfl
    linarith
  · unfold loss gain; nlinarith [h.max false (s false)]
  · have hMm : m.Mm true = m.M true (m.pm true) := rfl
    unfold loss gain; linarith

end LPModel

open LPModel

/-- **(9.9)** (Tirole, §9.4.1, p. 369). In a separating PBE the high type does not want to mimic
the low type: `M^H − M^H(p₁ᴸ) ≥ δ(M^H − D^H)`. -/
theorem eq_9_9 {m : LPModel} {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool} {μ : ℝ → ℝ} (h : m.Hyp)
    (hp : m.IsLPPBE x s e μ) (hs : IsSeparating s) :
    m.Mm false - m.M false (s true) ≥ m.δ * (m.Mm false - m.D1 false) :=
  (claim_9_4_d h hp hs).2.2.2.1

/-- **(9.10)** (Tirole, §9.4.1, p. 369). In a separating PBE the low type prefers its price to
its monopoly price followed (at worst) by entry: `M^L − M^L(p₁ᴸ) ≤ δ(M^L − D^L)`. -/
theorem eq_9_10 {m : LPModel} {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool} {μ : ℝ → ℝ} (h : m.Hyp)
    (hp : m.IsLPPBE x s e μ) (hs : IsSeparating s) :
    m.Mm true - m.M true (s true) ≤ m.δ * (m.Mm true - m.D1 true) :=
  (claim_9_4_d h hp hs).2.2.2.2

namespace LPModel

variable {m : LPModel}

/-- The separating profile of §9.4.1.2: low type `pL`, high type `p_m^H`. -/
def sepStrat (pL : ℝ) : Bool → ℝ := fun t => if t then pL else m.pm false

/-- Beliefs of §9.4.1.2: low cost after `pL`, high cost (`x' = 0`) after every other price. -/
noncomputable def sepBel (pL : ℝ) : ℝ → ℝ := fun p => if p = pL then 1 else 0

/-- Entry after every price except `pL`. -/
noncomputable def sepEntry (pL : ℝ) : ℝ → Bool := fun p => if p = pL then false else true

/-- **Claim** (Tirole, §9.4.1.2, p. 370). The necessary conditions are sufficient: if `p₁ᴸ`
satisfies (9.9) and (9.10), then the high type charging `p_m^H`, the low type charging `p₁ᴸ`, the
off-path belief `x' = 0` and entry iff `p₁ ≠ p₁ᴸ` form a separating PBE, for every prior `x`.
All deviations to every real price are checked. -/
theorem claim_9_4_k (h : m.Hyp) {pL : ℝ} (h99 : m.gain false ≤ m.loss false pL)
    (h910 : m.loss true pL ≤ m.gain true) (x : ℝ) :
    m.IsLPPBE x (m.sepStrat pL) (sepEntry pL) (sepBel pL) ∧ IsSeparating (m.sepStrat pL) := by
  have hne : m.pm false ≠ pL := by
    intro heq
    have := h.gain_pos false
    rw [← heq, Hyp.loss_self] at h99
    linarith
  have hst : m.sepStrat pL true = pL := rfl
  have hsf : m.sepStrat pL false = m.pm false := rfl
  have eL : sepEntry pL pL = false := by simp [sepEntry]
  have eH : sepEntry pL (m.pm false) = true := by simp [sepEntry, hne]
  refine ⟨⟨fun t p => ?_, fun p h1 h2 => ?_, fun p h1 _ => ?_, fun p h1 h2 => ?_,
    fun p => ?_⟩, ?_⟩
  · by_cases hp : p = pL
    · subst hp
      cases t
      · rw [hsf, eH, eL]
        simp only [pay, ↓reduceIte, Bool.false_eq_true]
        unfold loss gain at h99; unfold Mm at h99 ⊢; linarith
      · rw [hst]
    · have he : sepEntry pL p = true := by simp [sepEntry, hp]
      rw [he]
      cases t
      · rw [hsf, eH]
        simp only [pay, ↓reduceIte]
        have := h.max false p
        have hMm : m.Mm false = m.M false (m.pm false) := rfl
        linarith
      · rw [hst, eL]
        simp only [pay, ↓reduceIte, Bool.false_eq_true]
        unfold loss gain at h910
        have := h.max true p
        unfold Mm at h910 this ⊢
        nlinarith [h.max true p]
  · rw [hst] at h1; rw [hsf] at h2; exact absurd (h2.trans h1.symm) hne
  · rw [hst] at h1; simp [sepBel, ← h1]
  · rw [hsf] at h1; rw [hst] at h2; simp [sepBel, ← h1, hne]
  · by_cases hp : p = pL
    · simp only [sepBel, sepEntry, hp, ↓reduceIte, zero_le_one, le_refl, Bool.false_eq_true,
        false_imp_iff, entProfit_one, true_and, forall_const]
      exact h.d2L.le
    · simp only [sepBel, sepEntry, hp, ↓reduceIte, le_refl, zero_le_one, entProfit_zero,
        forall_const, Bool.true_eq_false, false_imp_iff, and_true, true_and]
      exact h.d2H.le
  · exact fun heq => hne heq.symm

end LPModel

open LPModel

/-- **(9.11)** (Tirole, §9.4.1, p. 369). Under the standing assumptions, (9.11),
`M^H − M^H(p_m^L) < δ(M^H − D^H)`, holds iff there is no separating PBE in which each type
charges its full-information monopoly price. -/
theorem eq_9_11 {m : LPModel} (h : m.Hyp) (x : ℝ) :
    m.Mm false - m.M false (m.pm true) < m.δ * (m.Mm false - m.D1 false) ↔
      ¬ ∃ e μ, m.IsLPPBE x m.pm e μ := by
  constructor
  · rintro h11 ⟨e, μ, hp⟩
    have := (claim_9_4_d h hp h.pm_lt.ne).2.2.2.1
    unfold loss gain at this
    linarith
  · intro hno
    by_contra h11
    rw [not_lt] at h11
    have h910 : m.loss true (m.pm true) ≤ m.gain true := by
      rw [Hyp.loss_self]; exact (h.gain_pos true).le
    have hk := (claim_9_4_k h (pL := m.pm true) h11 h910 x).1
    have hs : m.sepStrat (m.pm true) = m.pm := by
      funext t; cases t <;> rfl
    rw [hs] at hk
    exact hno ⟨_, _, hk⟩

/-! ### Bridge to MWG's signalling games (Appendix A to Chapter 13) -/

/-- The limit-pricing game as an MWG `SignalingGame`: the incumbent's type is `Bool`, its action
a price in `ℝ`, the single responder (`Unit`) chooses to enter (`true`) or not; the entrant's
payoff is `D2 θ` after entry and `0` otherwise. -/
def lpGame (m : LPModel) : SignalingGame Bool ℝ Unit (fun _ => Bool) where
  u1 a s θ := m.pay θ a (s ())
  u _ _ s θ := if s () then m.D2 θ else 0

/-- The prior: low cost with probability `x`. -/
def lpPrior (x : ℝ) : Bool → ℝ := fun θ => if θ then x else 1 - x

/-- Beliefs `μ p` on low cost as an MWG belief system. -/
def lpBel (μ : ℝ → ℝ) : ℝ → Bool → ℝ := fun a θ => if θ then μ a else 1 - μ a

/-- The entrant's response is an MWG Nash equilibrium of the response game iff it is a best
response to the posterior. -/
theorem lp_nash_iff (m : LPModel) (μ : ℝ → ℝ) (a : ℝ) (b : Bool) :
    IsNashEquilibrium ((lpGame m).responseGame a (lpBel μ a)) (fun _ => b) ↔
      (b = true → 0 ≤ m.entProfit (μ a)) ∧ (b = false → m.entProfit (μ a) ≤ 0) := by
  have key : ∀ c : Bool, ((lpGame m).responseGame a (lpBel μ a)).payoff ()
      (Function.update (fun _ => b) () c) = if c then m.entProfit (μ a) else 0 := by
    intro c
    cases c <;> simp [SignalingGame.responseGame, lpGame, lpBel, entProfit]
  have key' : ((lpGame m).responseGame a (lpBel μ a)).payoff () (fun _ => b) =
      if b then m.entProfit (μ a) else 0 := by
    have : (fun _ : Unit => b) = Function.update (fun _ => b) () b := by
      funext u; simp
    rw [this, key]
  unfold IsNashEquilibrium
  constructor
  · intro hN
    have h1 := hN () true
    have h0 := hN () false
    rw [key, key'] at h1 h0
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h1
      exact ⟨fun h => (by cases h), fun _ => h1⟩
    · simp only [↓reduceIte, Bool.false_eq_true] at h0
      exact ⟨fun _ => h0, fun h => (by cases h)⟩
  · rintro ⟨hT, hF⟩ i c
    cases i
    rw [key, key']
    cases b <;> cases c <;> simp_all

/-- **Bridge** (Tirole, p. 369; MWG, Appendix A to Chapter 13, p. 468). For a nondegenerate prior
`0 < x < 1`, Tirole's perfect Bayesian equilibrium of the limit-pricing game is exactly MWG's
pure-strategy PBE `SignalingGame.IsPBE` of `lpGame`. -/
theorem isLPPBE_iff_isPBE (m : LPModel) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (s : Bool → ℝ)
    (e : ℝ → Bool) (μ : ℝ → ℝ) :
    m.IsLPPBE x s e μ ↔ (lpGame m).IsPBE (lpPrior x) s (fun a _ => e a) (lpBel μ) := by
  have hsum : ∀ a, ∑ θ' ∈ Finset.univ.filter (fun θ' => s θ' = a), lpPrior x θ' =
      (if s true = a then x else 0) + (if s false = a then 1 - x else 0) := by
    intro a
    rw [Finset.sum_filter, Fintype.sum_bool]
    simp [lpPrior]
  have hbel : ∀ a, SignalingGame.IsBeliefOn Set.univ (lpBel μ a) ↔ 0 ≤ μ a ∧ μ a ≤ 1 := by
    intro a
    simp only [SignalingGame.IsBeliefOn, lpBel, Fintype.sum_bool, Set.mem_univ, implies_true,
      and_true, ↓reduceIte, Bool.false_eq_true, Bool.forall_bool]
    constructor
    · rintro ⟨⟨h0, h1⟩, _⟩; exact ⟨h1, by linarith⟩
    · rintro ⟨h0, h1⟩; exact ⟨⟨by linarith, h0⟩, by ring⟩
  constructor
  · rintro ⟨hi, hpool, hL, hH, hb⟩
    refine ⟨fun θ a => hi θ a, fun a θ _ => ?_, fun a => ⟨(hbel a).2 ⟨(hb a).1, (hb a).2.1⟩,
      (lp_nash_iff m μ a (e a)).2 (hb a).2.2⟩⟩
    rw [hsum]
    by_cases h1 : s true = a <;> by_cases h2 : s false = a
    · have hμ := hpool a h1 h2; cases θ <;> simp [lpBel, lpPrior, h1, h2, hμ]
    · have hμ := hL a h1 h2; cases θ <;> simp [lpBel, lpPrior, h1, h2, hμ]
    · have hμ := hH a h2 h1; cases θ <;> simp [lpBel, lpPrior, h1, h2, hμ]
    · cases θ <;> simp [h1, h2]
  · rintro ⟨hi, hbayes, hresp⟩
    refine ⟨fun t p => hi t p, fun p h1 h2 => ?_, fun p h1 h2 => ?_, fun p h1 h2 => ?_,
      fun p => ?_⟩
    · have := hbayes p true ⟨true, h1⟩
      rw [hsum] at this
      simpa [lpBel, lpPrior, h1, h2] using this
    · have := hbayes p true ⟨true, h1⟩
      rw [hsum] at this
      simp only [lpBel, lpPrior, h1, h2, ↓reduceIte, add_zero] at this
      field_simp at this
      exact this
    · have := hbayes p true ⟨false, h1⟩
      rw [hsum] at this
      simp only [lpBel, h1, h2, ↓reduceIte, zero_add] at this
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h (by linarith)
    · obtain ⟨hB, hN⟩ := hresp p
      exact ⟨((hbel p).1 hB).1, ((hbel p).1 hB).2, (lp_nash_iff m μ p (e p)).1 hN⟩

/-! ### §9.4.1.1: the interval of separating prices -/

/-- **Claim** (Tirole, §9.4.1.1, p. 369): the sorting (single-crossing) condition. With
`M_1^t(p₁) = (p₁ − c_1^t)Dᵐ(p₁)` and `dDᵐ/dp₁ < 0`, the cross partial
`∂²[(p₁ − c₁)Dᵐ(p₁)]/∂p₁∂c₁` equals `−dDᵐ/dp₁ > 0`, and
`∂[M_1^H(p₁) − M_1^L(p₁)]/∂p₁ = (c^L − c^H) dDᵐ/dp₁ > 0`. -/
theorem claim_9_4_f {Dm : ℝ → ℝ} {cL cH p d : ℝ} (hc : cL < cH) (hD : HasDerivAt Dm d p)
    (hd : d < 0) :
    (∀ c, HasDerivAt (fun c' => Dm p + (p - c') * d) (-d) c) ∧ 0 < -d ∧
      HasDerivAt (fun q => (q - cH) * Dm q - (q - cL) * Dm q) ((cL - cH) * d) p ∧
      0 < (cL - cH) * d := by
  refine ⟨fun c => ?_, by linarith, ?_, mul_pos_of_neg_of_neg (by linarith) hd⟩
  · have := ((hasDerivAt_id' c).const_sub p).mul_const d
    have h2 := this.const_add (Dm p)
    convert h2 using 1; ring
  · have hfun : (fun q => (q - cH) * Dm q - (q - cL) * Dm q) = fun q => (cL - cH) * Dm q := by
      funext q; ring
    rw [hfun]
    exact hD.const_mul _

/-- **Claim** (Tirole, §9.4.1.1, p. 369), global form: with strictly decreasing demand and
`c^L < c^H`, `M_1^H − M_1^L` is strictly increasing (the `sc` field of `LPModel.Hyp`). -/
theorem claim_9_4_f_strictMono {Dm : ℝ → ℝ} {cL cH : ℝ} (hc : cL < cH) (hD : StrictAnti Dm) :
    StrictMono fun q => (q - cH) * Dm q - (q - cL) * Dm q := by
  intro a b hab
  have := hD hab
  simp only
  nlinarith

/-- **Claim** (Tirole, §9.4.1.1, p. 369). The curves `y = M^L − M^L(p₁ᴸ)` and
`y = M^H − M^H(p₁ᴸ)` cross at most once. -/
theorem claim_9_4_g {m : LPModel} (h : m.Hyp) {p q : ℝ} (hp : m.loss true p = m.loss false p)
    (hq : m.loss true q = m.loss false q) : p = q := by
  apply h.sc.injective
  simp only [loss] at hp hq ⊢
  linarith

/-- Below `p_m^L` the low type's loss is below the high type's, strictly below `p_m^L`. -/
theorem lp_loss_le {m : LPModel} (h : m.Hyp) {p : ℝ} (hp : p < m.pm true) :
    m.loss true p < m.loss false p := by
  have h1 := h.sc hp
  have h2 := h.loss_nonneg false (m.pm true)
  simp only [loss, Mm] at h2 ⊢
  simp only at h1
  linarith

/-- **Claim** (Tirole, §9.4.1, p. 369, derived in §9.4.1.1, pp. 369-370). Under the assumptions
`Interval` (including (9.11) and `M^L − D^L > M^H − D^H`), there are prices `p̿₁ < p̄₁ < p_m^L`
with `M^L − M^L(p̿₁) = δ(M^L − D^L)` and `M^H − M^H(p̄₁) = δ(M^H − D^H)` such that a price
`p₁ ≤ p_m^L` satisfies (9.9) and (9.10) iff `p₁ ∈ [p̿₁, p̄₁]`. -/
theorem claim_9_4_e {m : LPModel} (hI : m.Interval) :
    ∃ pbb pbar, pbb < pbar ∧ pbar < m.pm true ∧ m.loss true pbb = m.gain true ∧
      m.loss false pbar = m.gain false ∧ ∀ p ≤ m.pm true,
        (m.gain false ≤ m.loss false p ∧ m.loss true p ≤ m.gain true ↔ pbb ≤ p ∧ p ≤ pbar) := by
  have h := hI.hyp
  obtain ⟨p₀, hp₀, hlow⟩ := hI.low
  have hle₀ : m.loss true p₀ ≤ m.loss false p₀ := by
    rcases eq_or_lt_of_le hp₀ with heq | hlt
    · rw [heq, Hyp.loss_self]; exact h.loss_nonneg _ _
    · exact (lp_loss_le h hlt).le
  have hg := hI.gain_lt
  have h911 := hI.eq911
  obtain ⟨pbar, ⟨hb1, hb2⟩, hbv⟩ := intermediate_value_Icc' hp₀
    (h.continuous_loss false).continuousOn ⟨h911.le, by linarith⟩
  obtain ⟨pbb, ⟨hc1, hc2⟩, hcv⟩ := intermediate_value_Icc' hp₀
    (h.continuous_loss true).continuousOn ⟨by rw [Hyp.loss_self]; exact (h.gain_pos true).le,
      hlow⟩
  have hbar : pbar < m.pm true := by
    rcases eq_or_lt_of_le hb2 with heq | hlt
    · rw [heq] at hbv; linarith
    · exact hlt
  have hpmH : m.pm true ≤ m.pm false := h.pm_lt.le
  have hbb : pbb < pbar := by
    by_contra hle
    rw [not_lt] at hle
    have h1 := lp_loss_le h hbar
    have h2 := (h.lossAnti true).antitoneOn (Set.mem_Iic.2 hbar.le) (Set.mem_Iic.2 hc2) hle
    linarith
  refine ⟨pbb, pbar, hbb, hbar, hcv, hbv, fun p hp => ?_⟩
  rw [← hbv, ← hcv, (h.lossAnti false).le_iff_ge (Set.mem_Iic.2 (hbar.le.trans hpmH))
    (Set.mem_Iic.2 (hp.trans hpmH)), (h.lossAnti true).le_iff_ge (Set.mem_Iic.2 hp)
    (Set.mem_Iic.2 hc2)]
  exact and_comm

/-- The low type's first-period profit at any price satisfying (9.9), other than `p̄₁`, is
strictly below its profit at `p̄₁`. -/
theorem lp_low_lt_pbar {m : LPModel} (h : m.Hyp) {pbar p : ℝ} (hpbar : pbar < m.pm true)
    (hbar : m.loss false pbar = m.gain false) (h99 : m.gain false ≤ m.loss false p)
    (hne : p ≠ pbar) : m.M true p < m.M true pbar := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact lp_strictMonoOn_Iic (h.conc true) (h.max true)
      (Set.mem_Iic.2 (hlt.trans hpbar).le) (Set.mem_Iic.2 hpbar.le) hlt
  · have hpH : m.pm false < p := by
      by_contra hle
      rw [not_lt] at hle
      have := (h.lossAnti false) (Set.mem_Iic.2 (hpbar.trans h.pm_lt).le) (Set.mem_Iic.2 hle) hgt
      linarith
    have hsc := h.sc hgt
    simp only [loss] at hbar h99
    simp only at hsc
    linarith

/-- **Claim** (Tirole, §9.4.1.1, p. 370). `p̄₁` is the least-cost separating price: among all
prices satisfying (9.9) the low type's first-period profit is highest at `p̄₁`, uniquely. -/
theorem claim_9_4_j {m : LPModel} (h : m.Hyp) {pbar : ℝ} (hpbar : pbar < m.pm true)
    (hbar : m.loss false pbar = m.gain false) :
    m.gain false ≤ m.loss false pbar ∧ ∀ p, m.gain false ≤ m.loss false p → p ≠ pbar →
      m.M true p < m.M true pbar :=
  ⟨hbar.ge, fun _ h99 hne => lp_low_lt_pbar h hpbar hbar h99 hne⟩

/-- **Figure 9.2** (Tirole, p. 370). The two U-shaped loss curves have minimum `0` at `p_m^L` and
`p_m^H`; the horizontal lines satisfy `δ(M^L − D^L) > δ(M^H − D^H) > 0`; and
`p̿₁ < p̄₁ < p_m^L < p_m^H`, where the low type's curve meets the upper line at `p̿₁` and the
high type's curve meets the lower line at `p̄₁`. -/
theorem figure_9_2 {m : LPModel} (hI : m.Interval) :
    (∀ t p, 0 ≤ m.loss t p) ∧ (∀ t, m.loss t (m.pm t) = 0) ∧
      0 < m.gain false ∧ m.gain false < m.gain true ∧
      ∃ pbb pbar, pbb < pbar ∧ pbar < m.pm true ∧ m.pm true < m.pm false ∧
        m.loss true pbb = m.gain true ∧ m.loss false pbar = m.gain false := by
  obtain ⟨pbb, pbar, h1, h2, h3, h4, _⟩ := claim_9_4_e hI
  exact ⟨hI.hyp.loss_nonneg, fun _ => Hyp.loss_self _, hI.hyp.gain_pos false, hI.gain_lt,
    pbb, pbar, h1, h2, hI.hyp.pm_lt, h3, h4⟩

/-- **Claim** (Tirole, §9.4.1.1, pp. 369-370): the envelope computation. Let
`M₁(c) = (pᵐ(c) − c)Dᵐ(pᵐ(c))` and `D₁(c) = (p₁ᵈ(c) − c)D₁(p₁ᵈ(c), p₂ᵈ(c))`, with
differentiable optimisers satisfying the first-order conditions
`Dᵐ + (pᵐ − c)Dᵐ' = 0` and `D₁ + (p₁ᵈ − c)∂D₁/∂p₁ = 0`. Then
`d[M₁ − D₁]/dc = −Dᵐ(pᵐ) + D₁(p₁ᵈ, p₂ᵈ) − (p₁ᵈ − c)(∂D₁/∂p₂)(∂p₂ᵈ/∂c)`. -/
theorem claim_9_4_h {Dm : ℝ → ℝ} {D1 : ℝ × ℝ → ℝ} {pm p1 p2 : ℝ → ℝ}
    {c dm pm' p1' p2' a b : ℝ} (hDm : HasDerivAt Dm dm (pm c)) (hpm : HasDerivAt pm pm' c)
    (hD1 : HasFDerivAt D1 (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (p1 c, p2 c))
    (hp1 : HasDerivAt p1 p1' c) (hp2 : HasDerivAt p2 p2' c)
    (focM : Dm (pm c) + (pm c - c) * dm = 0) (focD : D1 (p1 c, p2 c) + (p1 c - c) * a = 0) :
    HasDerivAt (fun c => (pm c - c) * Dm (pm c) - (p1 c - c) * D1 (p1 c, p2 c))
      (-Dm (pm c) + D1 (p1 c, p2 c) - (p1 c - c) * b * p2') c := by
  have hM := (hpm.sub (hasDerivAt_id' c)).mul (hDm.comp c hpm)
  have hcomp := hD1.comp_hasDerivAt c (hp1.prodMk hp2)
  have hD := (hp1.sub (hasDerivAt_id' c)).mul hcomp
  have := hM.sub hD
  refine this.congr_deriv ?_
  simp only [Function.comp_apply, Pi.sub_apply]
  simp
  linear_combination pm' * focM - p1' * focD

/-- **Claim** (Tirole, §9.4.1.1, p. 370). If on `[c^L, c^H]` the derivative of `M₁ − D₁` has the
form `−Dᵐ(pᵐ) + D₁(p₁ᵈ, p₂ᵈ) − T` with the third term `T ≥ 0` (presumably, since `p₁ᵈ − c₁ > 0`,
`∂D₁/∂p₂ > 0`, `∂p₂ᵈ/∂c₁ > 0`), monopoly demand at least duopoly demand, and one of the two
strict at each cost, then `M₁ − D₁` strictly decreases in `c₁`, so
`M^L − D^L > M^H − D^H`. -/
theorem claim_9_4_i {g X Y T : ℝ → ℝ} {cL cH : ℝ} (hc : cL < cH)
    (hg : ∀ c ∈ Set.Icc cL cH, HasDerivAt g (-X c + Y c - T c) c)
    (hXY : ∀ c ∈ Set.Icc cL cH, Y c ≤ X c) (hT : ∀ c ∈ Set.Icc cL cH, 0 ≤ T c)
    (hstrict : ∀ c ∈ Set.Icc cL cH, Y c < X c ∨ 0 < T c) : g cH < g cL := by
  have hanti : StrictAntiOn g (Set.Icc cL cH) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc cL cH)
      (fun c hc' => (hg c hc').continuousAt.continuousWithinAt)
    intro c hc'
    rw [interior_Icc] at hc'
    have hm := Set.Ioo_subset_Icc_self hc'
    rw [(hg c hm).deriv]
    rcases hstrict c hm with h1 | h1 <;> linarith [hXY c hm, hT c hm]
  exact hanti (Set.left_mem_Icc.2 hc.le) (Set.right_mem_Icc.2 hc.le) hc

/-- An instance of the hypotheses of `claim_9_4_h`/`claim_9_4_i`: demand `1 − p`, a
market-sharing duopoly `D₁(p₁, p₂) = (1 − p₁)/2` (so the third term vanishes),
`M₁(c) − D₁(c) = (1 − c)²/8`, strictly decreasing on `[0, 1/2]`. -/
theorem claim_9_4_i_instance :
    (fun c : ℝ => (1 - c) ^ 2 / 8) (1 / 2) < (fun c : ℝ => (1 - c) ^ 2 / 8) 0 := by
  refine claim_9_4_i (g := fun c : ℝ => (1 - c) ^ 2 / 8) (X := fun c => (1 - c) / 2)
    (Y := fun c => (1 - c) / 4) (T := fun _ => 0) (cL := 0) (cH := 1 / 2)
    (by norm_num) (fun c _ => ?_) (fun c hc => ?_) (fun _ _ => le_refl _) (fun c hc => ?_)
  · have := ((hasDerivAt_id' c).const_sub 1).pow 2 |>.div_const 8
    convert this using 1; simp; ring
  · linarith [hc.2]
  · left; linarith [hc.2]

/-! ### §9.4.1.2: the reasonable separating equilibrium and its properties -/

/-- MWG's strict domination (13.AA.1) in `lpGame`: price `p` is strictly dominated for type `t`
iff its best case (no entry) is worse than the worst case (entry) at `p_m^t`. -/
theorem lp_dominatedFor_iff {m : LPModel} (h : m.Hyp) (p : ℝ) (t : Bool) :
    (lpGame m).DominatedFor (fun _ => Set.univ) p t ↔
      m.M t p + m.δ * m.Mm t < m.Mm t + m.δ * m.D1 t := by
  have hMm : m.Mm t = m.M t (m.pm t) := rfl
  constructor
  · rintro ⟨a', ha'⟩
    have := ha' (fun _ => false) trivial (fun _ => true) trivial
    simp only [lpGame, pay, Bool.false_eq_true, ↓reduceIte] at this
    linarith [h.max t a']
  · intro hlt
    refine ⟨m.pm t, fun s _ s' _ => ?_⟩
    change m.pay t p (s ()) < m.pay t (m.pm t) (s' ())
    linarith [h.pay_le t p (s ()), h.pay_ge t (m.pm t) (s' ())]

/-- **Claim** (Tirole, §9.4.1.2, p. 370). A price `p₁ < p̄₁` is dominated for the high type:
`M^H + δD^H > M^H(p₁) + δM^H`, i.e. strictly dominated by `p_m^H` in the sense of MWG
(13.AA.1). -/
theorem claim_9_4_l {m : LPModel} (h : m.Hyp) {pbar p : ℝ} (hpbar : pbar ≤ m.pm false)
    (hbar : m.loss false pbar = m.gain false) (hp : p < pbar) :
    m.Mm false + m.δ * m.D1 false > m.M false p + m.δ * m.Mm false ∧
      (lpGame m).DominatedFor (fun _ => Set.univ) p false := by
  have hl := (h.lossAnti false) (Set.mem_Iic.2 (hp.le.trans hpbar)) (Set.mem_Iic.2 hpbar) hp
  have key : m.M false p + m.δ * m.Mm false < m.Mm false + m.δ * m.D1 false := by
    simp only [loss, gain] at hl hbar; nlinarith
  exact ⟨key, (lp_dominatedFor_iff h p false).2 key⟩

/-- **Claim** (Tirole, §9.4.1.2, pp. 370-371). Uniqueness of the reasonable separating equilibrium:
in any separating PBE whose beliefs are reasonable in MWG's sense (positive weight only on types
for which the price is not strictly dominated, `SignalingGame.ReasonableBeliefs` relative to
`typesUndominated`), the high type charges `p_m^H` and the low type charges exactly `p̄₁`. -/
theorem claim_9_4_m {m : LPModel} (h : m.Hyp) {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool}
    {μ : ℝ → ℝ} {pbar : ℝ} (hpbar : pbar < m.pm true) (hbar : m.loss false pbar = m.gain false)
    (hp : m.IsLPPBE x s e μ) (hs : IsSeparating s)
    (hr : SignalingGame.ReasonableBeliefs (lpGame m).typesUndominated (lpBel μ)) :
    s true = pbar ∧ s false = m.pm false := by
  obtain ⟨hsH, _, eL, h99, h910⟩ := claim_9_4_d h hp hs
  refine ⟨?_, hsH⟩
  by_contra hne
  have hlt := lp_low_lt_pbar h hpbar hbar h99 hne
  have hU : IsOpen {p | m.M true (s true) < m.M true p} := isOpen_lt continuous_const (h.cont true)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU pbar hlt
  have hmem : pbar - ε / 2 ∈ Metric.ball pbar ε := by
    rw [Metric.mem_ball, Real.dist_eq, show pbar - ε / 2 - pbar = -(ε / 2) by ring, abs_neg,
      abs_of_pos (by linarith)]
    linarith
  have hp' : m.M true (s true) < m.M true (pbar - ε / 2) := hball hmem
  have hp'lt : pbar - ε / 2 < pbar := by linarith
  have hdomH := (claim_9_4_l h (hpbar.trans h.pm_lt).le hbar hp'lt).2
  have hT : true ∈ (lpGame m).typesUndominated (pbar - ε / 2) := by
    change ¬ _
    rw [lp_dominatedFor_iff h]
    simp only [loss, gain] at h910
    intro hc
    linarith
  have hμ1 : μ (pbar - ε / 2) = 1 := by
    by_contra hne1
    have hle := (hp.2.2.2.2 (pbar - ε / 2)).2.1
    have hpos : 0 < lpBel μ (pbar - ε / 2) false := by
      simp only [lpBel, Bool.false_eq_true, ↓reduceIte]
      exact sub_pos.2 (lt_of_le_of_ne hle hne1)
    exact hr _ ⟨true, hT⟩ false hpos hdomH
  have he' := hp.stay_of_one h hμ1
  have hdev := hp.1 true (pbar - ε / 2)
  rw [he', eL] at hdev
  simp only [pay, Bool.false_eq_true, ↓reduceIte] at hdev
  linarith

namespace LPModel

/-- The beliefs supporting the reasonable separating equilibrium: low cost after `p̄₁` and after
every price that is strictly dominated for the high type, high cost otherwise. -/
noncomputable def reasBel (m : LPModel) (pbar : ℝ) : ℝ → ℝ :=
  fun p => if p = pbar ∨ m.gain false < m.loss false p then 1 else 0

/-- Entry iff the belief `reasBel` puts weight on high cost. -/
noncomputable def reasEntry (m : LPModel) (pbar : ℝ) : ℝ → Bool :=
  fun p => if p = pbar ∨ m.gain false < m.loss false p then false else true

end LPModel

/-- **Claim** (Tirole, §9.4.1.2, pp. 370-371). Existence of the reasonable separating equilibrium:
the high type at `p_m^H`, the low type at `p̄₁`, beliefs `reasBel` form a separating PBE whose
beliefs are reasonable in MWG's sense. -/
theorem claim_9_4_m_exists {m : LPModel} (h : m.Hyp) {pbar : ℝ} (hpbar : pbar < m.pm true)
    (hbar : m.loss false pbar = m.gain false) (h910 : m.loss true pbar ≤ m.gain true) (x : ℝ) :
    m.IsLPPBE x (m.sepStrat pbar) (m.reasEntry pbar) (m.reasBel pbar) ∧
      IsSeparating (m.sepStrat pbar) ∧
      SignalingGame.ReasonableBeliefs (lpGame m).typesUndominated (lpBel (m.reasBel pbar)) := by
  have hne : m.pm false ≠ pbar := (hpbar.trans h.pm_lt).ne'
  have hCH : ¬ (m.pm false = pbar ∨ m.gain false < m.loss false (m.pm false)) := by
    rw [Hyp.loss_self]
    rintro (h1 | h1)
    · exact hne h1
    · linarith [h.gain_pos false]
  have hst : m.sepStrat pbar true = pbar := rfl
  have hsf : m.sepStrat pbar false = m.pm false := rfl
  have eL : m.reasEntry pbar pbar = false := by simp [reasEntry]
  have eH : m.reasEntry pbar (m.pm false) = true := by
    simp only [reasEntry, hCH, ↓reduceIte]
  have hMmT : m.Mm true = m.M true (m.pm true) := rfl
  have hMmF : m.Mm false = m.M false (m.pm false) := rfl
  refine ⟨⟨fun t p => ?_, fun p h1 h2 => ?_, fun p h1 _ => ?_, fun p h1 _ => ?_,
    fun p => ?_⟩, fun heq => hne heq.symm, fun a hT θ hpos => ?_⟩
  · by_cases hC : p = pbar ∨ m.gain false < m.loss false p
    · have he : m.reasEntry pbar p = false := by simp only [reasEntry, hC, ↓reduceIte]
      rw [he]
      cases t
      · rw [hsf, eH]
        simp only [pay, Bool.false_eq_true, ↓reduceIte]
        rcases hC with rfl | hC
        · simp only [loss, gain] at hbar; linarith
        · simp only [loss, gain] at hC; linarith
      · rw [hst, eL]
        simp only [pay, Bool.false_eq_true, ↓reduceIte]
        by_cases hpb : p = pbar
        · rw [hpb]
        · have hgl : m.gain false ≤ m.loss false p := by
            rcases hC with h1 | h1
            · exact absurd h1 hpb
            · exact h1.le
          linarith [lp_low_lt_pbar h hpbar hbar hgl hpb]
    · have he : m.reasEntry pbar p = true := by simp only [reasEntry, hC, ↓reduceIte]
      rw [he]
      cases t
      · rw [hsf, eH]
        simp only [pay, ↓reduceIte]
        linarith [h.max false p]
      · rw [hst, eL]
        simp only [pay, Bool.false_eq_true, ↓reduceIte]
        simp only [loss, gain] at h910
        nlinarith [h.max true p]
  · rw [hst] at h1; rw [hsf] at h2; exact absurd (h2.trans h1.symm) hne
  · rw [hst] at h1; simp [reasBel, ← h1]
  · rw [hsf] at h1; rw [← h1]; simp only [reasBel, hCH, ↓reduceIte]
  · by_cases hC : p = pbar ∨ m.gain false < m.loss false p
    · simp only [reasBel, reasEntry, hC, ↓reduceIte, zero_le_one, le_refl, Bool.false_eq_true,
        false_imp_iff, entProfit_one, true_and, forall_const]
      exact h.d2L.le
    · simp only [reasBel, reasEntry, hC, ↓reduceIte, le_refl, zero_le_one, entProfit_zero,
        forall_const, Bool.true_eq_false, false_imp_iff, and_true, true_and]
      exact h.d2H.le
  · by_cases hC : a = pbar ∨ m.gain false < m.loss false a
    · have hθ : θ = true := by
        cases θ
        · simp [lpBel, reasBel, hC] at hpos
        · rfl
      subst hθ
      rcases hC with rfl | hC
      · change ¬ _
        rw [lp_dominatedFor_iff h]
        simp only [loss, gain] at h910
        intro hc; linarith
      · obtain ⟨θ0, hθ0⟩ := hT
        cases θ0
        · exfalso
          apply hθ0
          rw [lp_dominatedFor_iff h]
          simp only [loss, gain] at hC
          linarith
        · exact hθ0
    · have hθ : θ = false := by
        cases θ
        · rfl
        · simp [lpBel, reasBel, hC] at hpos
      subst hθ
      change ¬ _
      rw [lp_dominatedFor_iff h]
      rw [not_or, not_lt] at hC
      simp only [loss, gain] at hC
      intro hc; linarith [hC.2]

/-- **Claim** (Tirole, §9.4.1.2, p. 371), Conclusion 1: in a separating PBE the entrant is not
fooled; entry occurs exactly when it would under symmetric information (iff `D₂ᵗ > 0`). -/
theorem claim_9_4_n {m : LPModel} (h : m.Hyp) {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool}
    {μ : ℝ → ℝ} (hp : m.IsLPPBE x s e μ) (hs : IsSeparating s) (t : Bool) :
    e (s t) = true ↔ 0 < m.D2 t := by
  obtain ⟨_, eH, eL, _, _⟩ := claim_9_4_d h hp hs
  cases t
  · simp [eH, h.d2H]
  · simp only [eL, Bool.false_eq_true, false_iff, not_lt]; exact h.d2L.le

/-- **Claim** (Tirole, §9.4.1.2, p. 371), Conclusion 2: under (9.11) the low type engages in limit
pricing in every separating PBE: it does not charge `p_m^L` and sacrifices first-period profit
(in the reasonable one it charges `p̄₁ < p_m^L`, `claim_9_4_e`). -/
theorem claim_9_4_o {m : LPModel} (h : m.Hyp) (h911 : m.loss false (m.pm true) < m.gain false)
    {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool} {μ : ℝ → ℝ} (hp : m.IsLPPBE x s e μ)
    (hs : IsSeparating s) : s true ≠ m.pm true ∧ m.M true (s true) < m.Mm true := by
  have h99 := (claim_9_4_d h hp hs).2.2.2.1
  have hne : s true ≠ m.pm true := by
    intro heq; rw [heq] at h99; linarith
  exact ⟨hne, lp_lt_max (h.conc true) (h.max true) hne⟩

/-- First-period total surplus `W(p) = CS(p) + (p − c)Dᵐ(p)` with `CS' = −Dᵐ` and decreasing
demand is strictly decreasing in the price on `[c, ∞)`: `W'(p) = (p − c)Dᵐ'(p)`. -/
theorem lp_welfare_strictAntiOn {CS Dm Dm' : ℝ → ℝ} (c : ℝ)
    (hCS : ∀ p, HasDerivAt CS (-Dm p) p) (hD : ∀ p, HasDerivAt Dm (Dm' p) p)
    (hneg : ∀ p, Dm' p < 0) : StrictAntiOn (fun p => CS p + (p - c) * Dm p) (Set.Ici c) := by
  have hW : ∀ p, HasDerivAt (fun p => CS p + (p - c) * Dm p) ((p - c) * Dm' p) p := by
    intro p
    have := (hCS p).add (((hasDerivAt_id' p).sub_const c).mul (hD p))
    exact this.congr_deriv (by ring)
  apply strictAntiOn_of_deriv_neg (convex_Ici c)
    (fun p _ => (hW p).continuousAt.continuousWithinAt)
  intro p hp
  rw [interior_Ici] at hp
  rw [(hW p).deriv]
  exact mul_neg_of_pos_of_neg (sub_pos.2 hp) (hneg p)

/-- **Claim** (Tirole, §9.4.1.2, p. 371), Conclusion 3: first-period welfare is higher than
under symmetric information when the low type charges `p̄₁ ∈ [c^L, p_m^L)` instead of `p_m^L`
(the high type's price and, by Conclusion 1, entry are unchanged). -/
theorem claim_9_4_p {CS Dm Dm' : ℝ → ℝ} {cL pbar pmL : ℝ}
    (hCS : ∀ p, HasDerivAt CS (-Dm p) p) (hD : ∀ p, HasDerivAt Dm (Dm' p) p)
    (hneg : ∀ p, Dm' p < 0) (hc : cL ≤ pbar) (hlt : pbar < pmL) :
    CS pmL + (pmL - cL) * Dm pmL < CS pbar + (pbar - cL) * Dm pbar :=
  lp_welfare_strictAntiOn cL hCS hD hneg (Set.mem_Ici.2 hc) (Set.mem_Ici.2 (hc.trans hlt.le)) hlt

/-- **Footnote 31** (Tirole, p. 370). If the entrant knows the cost is low (`x = 1`), it never
enters and the low type's unique optimal price is its monopoly price `p_m^L`; for `x < 1`, under
(9.11), the low type never charges `p_m^L` in a separating PBE (`claim_9_4_o`). -/
theorem footnote_9_31 {m : LPModel} (h : m.Hyp) :
    m.entProfit 1 < 0 ∧ (∀ p, m.pay true p false ≤ m.pay true (m.pm true) false) ∧
      ∀ p, m.pay true p false = m.pay true (m.pm true) false → p = m.pm true := by
  refine ⟨(eq_9_8 h).1, fun p => ?_, fun p hp => ?_⟩
  · have hMm : m.Mm true = m.M true (m.pm true) := rfl
    simp only [pay, Bool.false_eq_true, ↓reduceIte]; linarith [h.max true p]
  · by_contra hne
    have := lp_lt_max (h.conc true) (h.max true) hne
    simp only [pay, Bool.false_eq_true, ↓reduceIte] at hp
    linarith

/-- **Footnote 28** (Tirole, p. 369). Lowering the price from `p'` to `p < p'` costs the low type
strictly less first-period profit than the high type (single crossing): a cost of `$1` imposed
on the high type by a price cut costs the low type less than `$1`. -/
theorem footnote_9_28 {m : LPModel} (h : m.Hyp) {p p' : ℝ} (hpp : p < p') :
    m.M true p' - m.M true p < m.M false p' - m.M false p := by
  have := h.sc hpp
  simp only at this
  linarith

/-! ### §9.4.1.3: pooling equilibria -/

namespace LPModel

/-- Pooling beliefs: the prior `x` after the pooling price `p`, high cost (`x' = 0`) elsewhere. -/
noncomputable def poolBel (x p : ℝ) : ℝ → ℝ := fun q => if q = p then x else 0

/-- Entry after every price except the pooling price. -/
noncomputable def poolEntry (p : ℝ) : ℝ → Bool := fun q => if q = p then false else true

end LPModel

/-- In every pooling PBE the entrant stays out at the pooling price. -/
theorem lp_pool_stay {m : LPModel} (h : m.Hyp) {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool}
    {μ : ℝ → ℝ} (hp : m.IsLPPBE x s e μ) (hs : IsPooling s) : e (s true) = false := by
  cases he : e (s true)
  · rfl
  · exfalso
    have he' : e (s false) = true := by rw [← hs]; exact he
    by_cases hpL : s true = m.pm true
    · have hneH : s false ≠ m.pm false := by
        rw [← hs, hpL]; exact h.pm_lt.ne
      have h1 := hp.1 false (m.pm false)
      have h2 := h.pay_ge false (m.pm false) (e (m.pm false))
      have h3 := lp_lt_max (h.conc false) (h.max false) hneH
      rw [he', show m.pay false (s false) true = m.M false (s false) + m.δ * m.D1 false by
        simp [pay]] at h1
      linarith
    · have h1 := hp.1 true (m.pm true)
      have h2 := h.pay_ge true (m.pm true) (e (m.pm true))
      have h3 := lp_lt_max (h.conc true) (h.max true) hpL
      rw [he, show m.pay true (s true) true = m.M true (s true) + m.δ * m.D1 true by
        simp [pay]] at h1
      linarith

/-- **(9.12)** (Tirole, §9.4.1.3, p. 371), weak form: in every pooling PBE the pooling price
deters entry, so `x D₂ᴸ + (1 − x)D₂ᴴ ≤ 0`. -/
theorem eq_9_12 {m : LPModel} (h : m.Hyp) {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool}
    {μ : ℝ → ℝ} (hp : m.IsLPPBE x s e μ) (hs : IsPooling s) :
    x * m.D2 true + (1 - x) * m.D2 false ≤ 0 := by
  have hμ := (claim_9_4_c hp).2 hs
  have := (hp.2.2.2.2 (s true)).2.2.2 (lp_pool_stay h hp hs)
  rw [hμ] at this
  exact this

/-- **Claim** (Tirole, §9.4.1.3, p. 371). If (9.12) is violated strictly, there is no pooling
PBE. -/
theorem claim_9_4_q {m : LPModel} (h : m.Hyp) {x : ℝ}
    (h912 : 0 < x * m.D2 true + (1 - x) * m.D2 false) :
    ¬ ∃ s e μ, m.IsLPPBE x s e μ ∧ IsPooling s := by
  rintro ⟨s, e, μ, hp, hs⟩
  linarith [eq_9_12 h hp hs]

/-- **Claim** (Tirole, §9.4.1.3, p. 371). Necessary conditions for a pooling price `p₁`: neither
type wants to deviate to its monopoly price, i.e. `p₁` satisfies (9.10) and (9.13). -/
theorem claim_9_4_r {m : LPModel} (h : m.Hyp) {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool}
    {μ : ℝ → ℝ} (hp : m.IsLPPBE x s e μ) (hs : IsPooling s) :
    m.loss true (s true) ≤ m.gain true ∧ m.loss false (s true) ≤ m.gain false := by
  have he := lp_pool_stay h hp hs
  have he' : e (s false) = false := by rw [← hs]; exact he
  have h1 := hp.1 true (m.pm true)
  have h2 := hp.1 false (m.pm false)
  have g1 := h.pay_ge true (m.pm true) (e (m.pm true))
  have g2 := h.pay_ge false (m.pm false) (e (m.pm false))
  rw [he, show m.pay true (s true) false = m.M true (s true) + m.δ * m.Mm true by
    simp [pay]] at h1
  rw [he', ← hs, show m.pay false (s true) false = m.M false (s true) + m.δ * m.Mm false by
    simp [pay]] at h2
  have hMmT : m.Mm true = m.M true (m.pm true) := rfl
  have hMmF : m.Mm false = m.M false (m.pm false) := rfl
  simp only [loss, gain]
  constructor <;> linarith

/-- **(9.13)** (Tirole, §9.4.1.3, p. 371). At a pooling price `M^H − M^H(p₁) ≤ δ(M^H − D^H)`. -/
theorem eq_9_13 {m : LPModel} (h : m.Hyp) {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool}
    {μ : ℝ → ℝ} (hp : m.IsLPPBE x s e μ) (hs : IsPooling s) :
    m.Mm false - m.M false (s true) ≤ m.δ * (m.Mm false - m.D1 false) :=
  (claim_9_4_r h hp hs).2

/-- **Claim** (Tirole, §9.4.1.3, p. 371). By (9.11) there is an interval of prices around
`p_m^L` satisfying (9.10) and (9.13). -/
theorem claim_9_4_s {m : LPModel} (h : m.Hyp) (h911 : m.loss false (m.pm true) < m.gain false) :
    ∃ ε > 0, ∀ p, |p - m.pm true| < ε →
      m.loss true p ≤ m.gain true ∧ m.loss false p ≤ m.gain false := by
  have hU : IsOpen ({p | m.loss true p < m.gain true} ∩ {p | m.loss false p < m.gain false}) :=
    (isOpen_lt (h.continuous_loss true) continuous_const).inter
      (isOpen_lt (h.continuous_loss false) continuous_const)
  have hmem : m.pm true ∈ {p | m.loss true p < m.gain true} ∩ {p | m.loss false p < m.gain false}
      := ⟨by
        change m.loss true (m.pm true) < m.gain true
        rw [Hyp.loss_self]; exact h.gain_pos true, h911⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU _ hmem
  refine ⟨ε, hε, fun p hp => ?_⟩
  have := hball (show p ∈ Metric.ball (m.pm true) ε by rw [Metric.mem_ball, Real.dist_eq]; exact hp)
  exact ⟨this.1.le, this.2.le⟩

/-- **Claim** (Tirole, §9.4.1.3, p. 371). If `x D₂ᴸ + (1 − x)D₂ᴴ ≤ 0` (in particular under (9.12))
and `p₁` satisfies (9.10) and (9.13), then both types charging `p₁`, the prior after `p₁`, the
belief `x' = 0` (entry) after every other price form a pooling PBE. -/
theorem claim_9_4_t {m : LPModel} (h : m.Hyp) {x p : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (h912 : x * m.D2 true + (1 - x) * m.D2 false ≤ 0) (h910 : m.loss true p ≤ m.gain true)
    (h913 : m.loss false p ≤ m.gain false) :
    m.IsLPPBE x (fun _ => p) (poolEntry p) (poolBel x p) ∧ IsPooling (fun _ : Bool => p) := by
  have hl : ∀ t, m.loss t p ≤ m.gain t := by intro t; cases t; exacts [h913, h910]
  have eP : poolEntry p p = false := by simp [poolEntry]
  refine ⟨⟨fun t q => ?_, fun q h1 _ => ?_, fun q h1 h2 => ?_, fun q h1 h2 => ?_,
    fun q => ?_⟩, rfl⟩
  · by_cases hq : q = p
    · rw [hq]
    · have he : poolEntry p q = true := by simp [poolEntry, hq]
      simp only
      rw [he, eP]
      simp only [pay, Bool.false_eq_true, ↓reduceIte]
      have := hl t
      have hm := h.max t q
      simp only [loss, gain] at this
      nlinarith
  · simp [poolBel, ← h1]
  · exact absurd h1 h2
  · exact absurd h1 h2
  · by_cases hq : q = p
    · simp only [poolBel, poolEntry, hq, ↓reduceIte, Bool.false_eq_true, false_imp_iff,
        true_and, forall_const]
      exact ⟨hx0, hx1, h912⟩
    · simp only [poolBel, poolEntry, hq, ↓reduceIte, le_refl, zero_le_one, entProfit_zero,
        forall_const, Bool.true_eq_false, false_imp_iff, and_true, true_and]
      exact h.d2H.le

/-- **Claim** (Tirole, §9.4.1.3, p. 371): pooling at `p_m^L`. Under (9.11) and (9.12) both types
charging `p_m^L` is a pooling PBE. Conclusion 1': the price reveals nothing (posterior = prior)
and entry is always deterred, whereas under symmetric information the high type is entered on;
Conclusion 2': the low type charges its monopoly price, the high type limit-prices
(`p_m^L < p_m^H`). -/
theorem claim_9_4_u {m : LPModel} (h : m.Hyp) (h911 : m.loss false (m.pm true) < m.gain false)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (h912 : x * m.D2 true + (1 - x) * m.D2 false < 0) :
    m.IsLPPBE x (fun _ => m.pm true) (poolEntry (m.pm true)) (poolBel x (m.pm true)) ∧
      poolBel x (m.pm true) (m.pm true) = x ∧
      (∀ t, poolEntry (m.pm true) ((fun _ : Bool => m.pm true) t) = false) ∧ 0 < m.D2 false ∧
      m.pm true < m.pm false := by
  refine ⟨(claim_9_4_t h hx0 hx1 h912.le ?_ h911.le).1, by simp [poolBel],
    fun _ => by simp [poolEntry], h.d2H, h.pm_lt⟩
  rw [Hyp.loss_self]; exact (h.gain_pos true).le

/-- **Claim** (Tirole, §9.4.1.3, p. 371), Conclusion 3': in the pooling equilibrium at `p_m^L`
first-period welfare rises when the high type lowers its price from `p_m^H` to `p_m^L`
(when `c^H ≤ p_m^L`); the loss from less entry in period 2 is verbal. -/
theorem claim_9_4_u_welfare {CS Dm Dm' : ℝ → ℝ} {cH pmL pmH : ℝ}
    (hCS : ∀ p, HasDerivAt CS (-Dm p) p) (hD : ∀ p, HasDerivAt Dm (Dm' p) p)
    (hneg : ∀ p, Dm' p < 0) (hc : cH ≤ pmL) (hlt : pmL < pmH) :
    CS pmH + (pmH - cH) * Dm pmH < CS pmL + (pmL - cH) * Dm pmL :=
  lp_welfare_strictAntiOn cH hCS hD hneg (Set.mem_Ici.2 hc) (Set.mem_Ici.2 (hc.trans hlt.le)) hlt

/-! ### Concrete instances: linear demand -/

/-- Marginal costs of the instance: `c^L = 0`, `c^H = 1/5`. -/
noncomputable def lpExCost (t : Bool) : ℝ := if t then 0 else 1 / 5

/-- The linear-demand instance: `Dᵐ(p) = 1 − p`, `M_1^t(p) = (p − cᵗ)(1 − p)` (footnote 26),
`p_m^t = (1 + cᵗ)/2`, `D_1^L = dL`, `D_1^H = 3/25`, `D_2^L = −1`, `D_2^H = 1`, `δ = 1`. -/
noncomputable def lpExModel (dL : ℝ) : LPModel where
  M t p := (p - lpExCost t) * (1 - p)
  pm t := (1 + lpExCost t) / 2
  D1 t := if t then dL else 3 / 25
  D2 t := if t then -1 else 1
  δ := 1

/-- `(p − c)(1 − p)` is strictly concave. -/
theorem lpEx_strictConcave (c : ℝ) : StrictConcaveOn ℝ Set.univ fun p : ℝ => (p - c) * (1 - p) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hxy' : 0 < (x - y) ^ 2 := by positivity
  nlinarith [mul_pos (mul_pos ha hb) hxy']

theorem lpEx_loss (dL : ℝ) (t : Bool) (p : ℝ) :
    (lpExModel dL).loss t p = (p - (1 + lpExCost t) / 2) ^ 2 := by
  simp only [LPModel.loss, LPModel.Mm, lpExModel]; ring

theorem lpEx_hyp {dL : ℝ} (hd : dL < 1 / 4) : (lpExModel dL).Hyp where
  δ_pos := by simp [lpExModel]
  conc t := lpEx_strictConcave (lpExCost t)
  cont t := by simp only [lpExModel]; fun_prop
  max t p := by
    have := lpEx_loss dL t p
    simp only [LPModel.loss] at this
    nlinarith [sq_nonneg (p - (1 + lpExCost t) / 2)]
  pm_lt := by simp [lpExModel, lpExCost]; norm_num
  sc := by
    intro a b hab
    simp only [lpExModel, lpExCost, Bool.false_eq_true, ↓reduceIte]
    nlinarith
  d2L := by simp [lpExModel]
  d2H := by simp [lpExModel]
  mono t := by
    cases t <;> simp [LPModel.Mm, lpExModel, lpExCost] <;> norm_num
    linarith

/-- The instance with `D_1^L = 3/16`: `δ(M^L − D^L) = 1/16`, `δ(M^H − D^H) = 1/25`. -/
noncomputable def lpEx : LPModel := lpExModel (3 / 16)

theorem lpEx_gain : lpEx.gain true = 1 / 16 ∧ lpEx.gain false = 1 / 25 := by
  simp [lpEx, LPModel.gain, LPModel.Mm, lpExModel, lpExCost]; norm_num

/-- All assumptions of §9.4.1.1 hold in `lpEx`. -/
theorem lpEx_interval : lpEx.Interval where
  hyp := lpEx_hyp (by norm_num)
  gain_lt := by rw [lpEx_gain.1, lpEx_gain.2]; norm_num
  eq911 := by
    rw [lpEx_gain.2, lpEx, lpEx_loss]; simp [lpExModel, lpExCost]; norm_num
  low := ⟨1 / 4, by simp [lpEx, lpExModel, lpExCost]; norm_num, by
    rw [lpEx_gain.1, lpEx, lpEx_loss]; simp [lpExCost]; norm_num⟩

/-- In `lpEx` the separating prices of the low type ((9.9) and (9.10)) are exactly
`[p̿₁, p̄₁] = [1/4, 2/5]`, with `p_m^L = 1/2`, `p_m^H = 3/5`. -/
theorem lpEx_sepSet (p : ℝ) :
    lpEx.gain false ≤ lpEx.loss false p ∧ lpEx.loss true p ≤ lpEx.gain true ↔
      1 / 4 ≤ p ∧ p ≤ 2 / 5 := by
  rw [lpEx_gain.1, lpEx_gain.2, lpEx, lpEx_loss, lpEx_loss]
  simp only [lpExCost, Bool.false_eq_true, ↓reduceIte]
  constructor
  · rintro ⟨h1, h2⟩
    have hlo : 1 / 4 ≤ p := by nlinarith
    have hhi : p ≤ 3 / 4 := by nlinarith
    refine ⟨hlo, ?_⟩
    by_contra hc
    rw [not_le] at hc
    nlinarith
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith

/-- The pbar and p-double-bar of `lpEx`: `M^H − M^H(2/5) = 1/25` and `M^L − M^L(1/4) = 1/16`, and
the reasonable separating equilibrium (low type `2/5`, high type `3/5`) exists. -/
theorem lpEx_reasonable (x : ℝ) :
    lpEx.loss false (2 / 5) = lpEx.gain false ∧ lpEx.loss true (1 / 4) = lpEx.gain true ∧
      lpEx.IsLPPBE x (lpEx.sepStrat (2 / 5)) (lpEx.reasEntry (2 / 5)) (lpEx.reasBel (2 / 5)) := by
  have h1 : lpEx.loss false (2 / 5) = lpEx.gain false := by
    rw [lpEx_gain.2, lpEx, lpEx_loss]; simp [lpExCost]; norm_num
  refine ⟨h1, by rw [lpEx_gain.1, lpEx, lpEx_loss]; simp [lpExCost]; norm_num,
    (claim_9_4_m_exists (lpEx_interval.hyp) (by simp [lpEx, lpExModel, lpExCost]; norm_num) h1
      ((lpEx_sepSet (2 / 5)).2 (by norm_num)).2 x).1⟩

/-- Pooling at `p_m^L = 1/2` in `lpEx` with prior `x = 3/4` (so (9.12): `−3/4 + 1/4 < 0`). -/
theorem lpEx_pooling :
    lpEx.IsLPPBE (3 / 4) (fun _ => lpEx.pm true) (poolEntry (lpEx.pm true))
      (poolBel (3 / 4) (lpEx.pm true)) :=
  (claim_9_4_u lpEx_interval.hyp lpEx_interval.eq911 (by norm_num) (by norm_num)
    (by simp [lpEx, lpExModel]; norm_num)).1

/-- **Correction** to (Tirole, p. 369): (9.9)-(9.10) need not define only the interval
`[p̿₁, p̄₁]`. In `lpExModel 0` (all assumptions of `Interval` hold, `[p̿₁, p̄₁] = [0, 2/5]`) the
price `9/10 > p_m^H = 3/5` also satisfies (9.9) and (9.10) and supports a separating PBE. -/
theorem lp_sep_above_counter :
    (lpExModel 0).Interval ∧ (lpExModel 0).pm false < 9 / 10 ∧
      (lpExModel 0).gain false ≤ (lpExModel 0).loss false (9 / 10) ∧
      (lpExModel 0).loss true (9 / 10) ≤ (lpExModel 0).gain true ∧
      (lpExModel 0).IsLPPBE (1 / 2) ((lpExModel 0).sepStrat (9 / 10)) (sepEntry (9 / 10))
        (sepBel (9 / 10)) := by
  have hg : (lpExModel 0).gain true = 1 / 4 ∧ (lpExModel 0).gain false = 1 / 25 := by
    simp [LPModel.gain, LPModel.Mm, lpExModel, lpExCost]; norm_num
  have h99 : (lpExModel 0).gain false ≤ (lpExModel 0).loss false (9 / 10) := by
    rw [hg.2, lpEx_loss]; simp [lpExCost]; norm_num
  have h910 : (lpExModel 0).loss true (9 / 10) ≤ (lpExModel 0).gain true := by
    rw [hg.1, lpEx_loss]; simp [lpExCost]; norm_num
  have hI : (lpExModel 0).Interval :=
    { hyp := lpEx_hyp (by norm_num)
      gain_lt := by rw [hg.1, hg.2]; norm_num
      eq911 := by rw [hg.2, lpEx_loss]; simp [lpExModel, lpExCost]; norm_num
      low := ⟨0, by simp [lpExModel, lpExCost], by
        rw [hg.1, lpEx_loss]; simp [lpExCost]; norm_num⟩ }
  exact ⟨hI, by simp [lpExModel, lpExCost]; norm_num, h99, h910,
    (claim_9_4_k hI.hyp h99 h910 _).1⟩

/-- The welfare hypotheses hold for linear demand: `CS(p) = (1 − p)²/2`, `Dᵐ(p) = 1 − p`. In
`lpEx`, first-period welfare is higher at `p̄₁ = 2/5` than at `p_m^L = 1/2` for the low type
(Conclusion 3) and at `p_m^L = 1/2` than at `p_m^H = 3/5` for the high type (Conclusion 3'). -/
theorem lpEx_welfare :
    (1 - 1 / 2 : ℝ) ^ 2 / 2 + (1 / 2 - 0) * (1 - 1 / 2) <
        (1 - 2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 - 0) * (1 - 2 / 5) ∧
      (1 - 3 / 5 : ℝ) ^ 2 / 2 + (3 / 5 - 1 / 5) * (1 - 3 / 5) <
        (1 - 1 / 2 : ℝ) ^ 2 / 2 + (1 / 2 - 1 / 5) * (1 - 1 / 2) := by
  have hCS : ∀ p : ℝ, HasDerivAt (fun p => (1 - p) ^ 2 / 2) (-(1 - p)) p := by
    intro p
    have := (((hasDerivAt_id' p).const_sub 1).pow 2).div_const 2
    convert this using 1; simp; ring
  have hD : ∀ p : ℝ, HasDerivAt (fun p => 1 - p) (-1) p := by
    intro p
    have := (hasDerivAt_id' p).const_sub 1
    convert this using 1
  exact ⟨claim_9_4_p (CS := fun p => (1 - p) ^ 2 / 2) (Dm := fun p => 1 - p) hCS hD
      (fun _ => by norm_num) (by norm_num) (by norm_num),
    claim_9_4_u_welfare (CS := fun p => (1 - p) ^ 2 / 2) (Dm := fun p => 1 - p) hCS hD
      (fun _ => by norm_num) (by norm_num) (by norm_num)⟩

/-! ### Footnote 32: the intuitive criterion and pooling equilibria -/

/-- A strictly concave function maximised at `q` takes arbitrarily low values to the left of any
`b < q`. -/
theorem lp_exists_lt_left {f : ℝ → ℝ} {q b : ℝ} (hf : StrictConcaveOn ℝ Set.univ f)
    (hq : ∀ y, f y ≤ f q) (hb : b < q) (c : ℝ) : ∃ a < b, f a < c := by
  have hfb := lp_lt_max hf hq hb.ne
  set sl := (f q - f b) / (q - b) with hsl
  have hsl0 : 0 < sl := div_pos (by linarith) (by linarith)
  set t := (|f b - c| + 1) / sl with ht
  have ht0 : 0 < t := div_pos (by positivity) hsl0
  have hts : t * sl = |f b - c| + 1 := by rw [ht]; field_simp
  refine ⟨b - t, by linarith, ?_⟩
  have h := hf.concaveOn.slope_anti_adjacent (Set.mem_univ (b - t)) (Set.mem_univ q)
    (by linarith : b - t < b) hb
  rw [← hsl, show b - (b - t) = t by ring, le_div_iff₀ ht0] at h
  have := le_abs_self (f b - c)
  nlinarith

/-- In `lpGame`, after any price, "no entry" is an equilibrium response to beliefs concentrated
on a set containing the low type. -/
theorem lp_noEntry_mem {m : LPModel} (h : m.Hyp) (a : ℝ) {T : Set Bool} (hT : true ∈ T) :
    (fun _ : Unit => false) ∈ (lpGame m).eqResponses T a := by
  refine ⟨lpBel (fun _ => 1) a, ⟨fun θ => ?_, ?_, fun θ hθ => ?_⟩,
    (lp_nash_iff m _ a false).2 ⟨fun hc => absurd hc (by simp), fun _ => ?_⟩⟩
  · cases θ <;> simp [lpBel]
  · simp [lpBel]
  · cases θ
    · simp [lpBel] at hθ
    · exact hT
  · rw [entProfit_one]; exact h.d2L.le

/-- In `lpGame`, after any price, "entry" is an equilibrium response to beliefs concentrated on a
set containing the high type. -/
theorem lp_entry_mem {m : LPModel} (h : m.Hyp) (a : ℝ) {T : Set Bool} (hT : false ∈ T) :
    (fun _ : Unit => true) ∈ (lpGame m).eqResponses T a := by
  refine ⟨lpBel (fun _ => 0) a, ⟨fun θ => ?_, ?_, fun θ hθ => ?_⟩,
    (lp_nash_iff m _ a true).2 ⟨fun _ => ?_, fun hc => absurd hc (by simp)⟩⟩
  · cases θ <;> simp [lpBel]
  · simp [lpBel]
  · cases θ
    · exact hT
    · simp [lpBel] at hθ
  · rw [entProfit_zero]; exact h.d2H.le

/-- In `lpGame`, the only equilibrium response to beliefs concentrated on the low type is "no
entry". -/
theorem lp_eqResponses_low {m : LPModel} (h : m.Hyp) {a : ℝ} {σ : Unit → Bool}
    (hσ : σ ∈ (lpGame m).eqResponses {true} a) : σ () = false := by
  obtain ⟨ν, hν, hN⟩ := hσ
  obtain ⟨h1, h0⟩ := SignalingGame.two_types_singleton hν
  have hνeq : ν = lpBel (fun _ => 1) a := by
    funext θ
    cases θ
    · simpa [lpBel] using h0
    · simpa [lpBel] using h1
  have hσeq : σ = fun _ => σ () := by funext u; cases u; rfl
  rw [hνeq, hσeq] at hN
  have := ((lp_nash_iff m _ a (σ ())).1 hN).1
  cases hb : σ ()
  · rfl
  · have := this hb
    rw [entProfit_one] at this
    linarith [h.d2L]

/-- In `lpGame`, a price `a` is equilibrium dominated for type `θ` (MWG (13.AA.3)) iff even
without entry it gives `θ` less than its equilibrium payoff. -/
theorem lp_eqDominated_iff {m : LPModel} (h : m.Hyp) (uS : Bool → ℝ) (a : ℝ) (θ : Bool) :
    (lpGame m).EqDominated uS a θ ↔ m.pay θ a false < uS θ := by
  constructor
  · intro hd
    exact hd _ (lp_noEntry_mem h a (Set.mem_univ true))
  · intro hlt σ _
    have h1 := h.pay_le θ a (σ ())
    have h2 : m.pay θ a false = m.M θ a + m.δ * m.Mm θ := by simp [pay]
    change m.pay θ a (σ ()) < uS θ
    linarith

/-- If the pooling price is above `p_m^L`, some price gives the low type more and the high type
less first-period profit. -/
theorem lp_pool_deviation {m : LPModel} (h : m.Hyp) {p : ℝ} (hz : m.pm true < p) :
    ∃ a, m.M true p < m.M true a ∧ m.M false a < m.M false p := by
  by_cases hpH : p ≤ m.pm false
  · refine ⟨(m.pm true + p) / 2, ?_, ?_⟩
    · exact lp_strictAntiOn_Ici (h.conc true) (h.max true)
        (Set.mem_Ici.2 (by linarith)) (Set.mem_Ici.2 hz.le) (by linarith)
    · exact lp_strictMonoOn_Iic (h.conc false) (h.max false)
        (Set.mem_Iic.2 (by linarith)) (Set.mem_Iic.2 hpH) (by linarith)
  · rw [not_le] at hpH
    obtain ⟨y, hy, hyv⟩ := lp_exists_lt_left (h.conc false) (h.max false) h.pm_lt (m.M false p)
    obtain ⟨r, ⟨hr1, hr2⟩, hrv⟩ := intermediate_value_Icc (hy.trans h.pm_lt).le
      (h.cont false).continuousOn (show m.M false p ∈ Set.Icc (m.M false y)
        (m.M false (m.pm false)) from ⟨hyv.le, h.max false p⟩)
    have hrp : r < p := hr2.trans_lt hpH
    have hsc := h.sc hrp
    simp only at hsc
    have hLr : m.M true p < m.M true r := by linarith
    have hU : IsOpen {q | m.M true p < m.M true q} := isOpen_lt continuous_const (h.cont true)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU r hLr
    have hmem : r - ε / 2 ∈ Metric.ball r ε := by
      rw [Metric.mem_ball, Real.dist_eq, show r - ε / 2 - r = -(ε / 2) by ring, abs_neg,
        abs_of_pos (by linarith)]
      linarith
    refine ⟨r - ε / 2, hball hmem, ?_⟩
    rw [← hrv]
    exact lp_strictMonoOn_Iic (h.conc false) (h.max false)
      (Set.mem_Iic.2 (by linarith)) (Set.mem_Iic.2 hr2) (by linarith)

/-- **Footnote 32** (Tirole, p. 371). Restrictions on beliefs can eliminate some (or possibly
all) pooling equilibria; one way is the Cho-Kreps intuitive criterion. Precise version, with the
intuitive criterion of MWG (13.AA.4) (`SignalingGame.ViolatesIC`) for the signalling game
`lpGame` (`isLPPBE_iff_isPBE`): a pooling PBE violates the intuitive criterion iff its pooling
price exceeds the low type's monopoly price `p_m^L`. -/
theorem footnote_9_32 {m : LPModel} (h : m.Hyp) {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool}
    {μ : ℝ → ℝ} (hp : m.IsLPPBE x s e μ) (hs : IsPooling s) :
    (lpGame m).ViolatesIC ((lpGame m).eqPayoff s (fun a _ => e a)) ↔ m.pm true < s true := by
  set uS := (lpGame m).eqPayoff s (fun a _ => e a) with huS
  have he := lp_pool_stay h hp hs
  have hu : ∀ θ, uS θ = m.M θ (s true) + m.δ * m.Mm θ := by
    intro θ
    cases θ
    · change m.pay false (s false) (e (s false)) = _
      rw [← hs, he]; simp [pay]
    · change m.pay true (s true) (e (s true)) = _
      rw [he]; simp [pay]
  have hpf : ∀ θ q, m.pay θ q false = m.M θ q + m.δ * m.Mm θ := by intro θ q; simp [pay]
  have hpt : ∀ θ q, m.pay θ q true = m.M θ q + m.δ * m.D1 θ := by intro θ q; simp [pay]
  have hr := claim_9_4_r h hp hs
  constructor
  · rintro ⟨θ, a, hv⟩
    by_contra hle
    rw [not_lt] at hle
    by_cases hg : m.M θ a ≤ m.M θ (s true)
    · have hne : (SignalingGame.icTypes (lpGame m) uS a).Nonempty := by
        unfold SignalingGame.icTypes
        split_ifs with hne
        · exact hne
        · exact ⟨true, trivial⟩
      obtain ⟨θ0, hθ0⟩ := hne
      have key : ∀ b : Bool, uS θ < m.pay θ a b → False := by
        intro b hb
        have := h.pay_le θ a b
        rw [hu θ] at hb
        linarith
      cases θ0
      · exact key true (hv _ (lp_entry_mem h a hθ0))
      · exact key false (hv _ (lp_noEntry_mem h a hθ0))
    · rw [not_le] at hg
      have hH : m.M false (s true) ≤ m.M false a := by
        cases θ
        · exact hg.le
        · have hpa : s true < a := by
            by_contra hc
            rw [not_lt] at hc
            have := (lp_strictMonoOn_Iic (h.conc true) (h.max true)).monotoneOn
              (Set.mem_Iic.2 (hc.trans hle)) (Set.mem_Iic.2 hle) hc
            linarith
          have := h.sc hpa
          simp only at this
          linarith
      have hF : false ∈ (lpGame m).typesNotEqDominated uS a := by
        change ¬ _
        rw [lp_eqDominated_iff h, hpf, hu]
        linarith
      have hic : SignalingGame.icTypes (lpGame m) uS a = (lpGame m).typesNotEqDominated uS a := by
        have hne : ((lpGame m).typesNotEqDominated uS a).Nonempty := ⟨false, hF⟩
        unfold SignalingGame.icTypes
        simp only [hne, ↓reduceIte]
      have hv' := hv _ (lp_entry_mem h a (hic ▸ hF))
      change uS θ < m.pay θ a true at hv'
      rw [hu, hpt] at hv'
      have hrθ : m.loss θ (s true) ≤ m.gain θ := by cases θ; exacts [hr.2, hr.1]
      have := h.max θ a
      simp only [loss, gain] at hrθ
      nlinarith [h.δ_pos]
  · intro hz
    obtain ⟨a, hL, hH⟩ := lp_pool_deviation h hz
    have hT : (lpGame m).typesNotEqDominated uS a = {true} := by
      ext θ
      cases θ
      · simp only [Set.mem_singleton_iff, Bool.false_eq_true, iff_false, not_not,
          SignalingGame.typesNotEqDominated, Set.mem_ofPred_eq]
        rw [lp_eqDominated_iff h, hpf, hu]
        linarith
      · simp only [Set.mem_singleton_iff, iff_true, SignalingGame.typesNotEqDominated,
          Set.mem_ofPred_eq]
        rw [lp_eqDominated_iff h, hpf, hu]
        linarith
    have hic : SignalingGame.icTypes (lpGame m) uS a = {true} := by
      unfold SignalingGame.icTypes
      rw [hT]
      simp only [Set.singleton_nonempty, ↓reduceIte]
    refine ⟨true, a, fun σ hσ => ?_⟩
    rw [hic] at hσ
    change uS true < m.pay true a (σ ())
    rw [lp_eqResponses_low h hσ, hpf, hu]
    linarith

/-- **Footnote 32** (Tirole, p. 371), "possibly all": if (9.11) fails strictly
(`M^H − M^H(p_m^L) > δ(M^H − D^H)`), every pooling PBE violates the intuitive criterion, so it
eliminates all pooling equilibria. -/
theorem footnote_9_32_all {m : LPModel} (h : m.Hyp)
    (h911 : m.gain false < m.loss false (m.pm true)) {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool}
    {μ : ℝ → ℝ} (hp : m.IsLPPBE x s e μ) (hs : IsPooling s) :
    (lpGame m).ViolatesIC ((lpGame m).eqPayoff s (fun a _ => e a)) := by
  rw [footnote_9_32 h hp hs]
  by_contra hle
  rw [not_lt] at hle
  have h913 := (claim_9_4_r h hp hs).2
  have := (h.lossAnti false).antitoneOn (Set.mem_Iic.2 (hle.trans h.pm_lt.le))
    (Set.mem_Iic.2 h.pm_lt.le) hle
  linarith

/-- **Footnote 32** (Tirole, p. 371), instance of "some": in `lpEx` with prior `x = 3/4`,
pooling at `p_m^L = 1/2` is a PBE that passes the intuitive criterion, while pooling at
`p_m^H = 3/5` is a PBE that violates it. -/
theorem footnote_9_32_some :
    lpEx.IsLPPBE (3 / 4) (fun _ => lpEx.pm true) (poolEntry (lpEx.pm true))
        (poolBel (3 / 4) (lpEx.pm true)) ∧
      ¬ (lpGame lpEx).ViolatesIC ((lpGame lpEx).eqPayoff (fun _ => lpEx.pm true)
        (fun a _ => poolEntry (lpEx.pm true) a)) ∧
      lpEx.IsLPPBE (3 / 4) (fun _ => 3 / 5) (poolEntry (3 / 5)) (poolBel (3 / 4) (3 / 5)) ∧
      (lpGame lpEx).ViolatesIC ((lpGame lpEx).eqPayoff (fun _ => 3 / 5)
        (fun a _ => poolEntry (3 / 5) a)) := by
  have h := lpEx_interval.hyp
  have hpool : lpEx.IsLPPBE (3 / 4) (fun _ => 3 / 5) (poolEntry (3 / 5))
      (poolBel (3 / 4) (3 / 5)) :=
    (claim_9_4_t h (by norm_num) (by norm_num) (by simp [lpEx, lpExModel]; norm_num)
      (by rw [lpEx_gain.1, lpEx, lpEx_loss]; simp [lpExCost]; norm_num)
      (by rw [lpEx_gain.2, lpEx, lpEx_loss]; simp [lpExCost]; norm_num)).1
  refine ⟨lpEx_pooling, ?_, hpool, ?_⟩
  · rw [footnote_9_32 h lpEx_pooling rfl]
    exact lt_irrefl _
  · rw [footnote_9_32 h hpool rfl]
    simp [lpEx, lpExModel, lpExCost]; norm_num

/-- The instance `lpEx` with `D_1^H = 31/200` instead of `3/25`: `δ(M^H − D^H) = 1/200`, so
(9.11) fails. -/
noncomputable def lpEx2 : LPModel :=
  { lpExModel (3 / 16) with D1 := fun t => if t then 3 / 16 else 31 / 200 }

theorem lpEx2_hyp : lpEx2.Hyp where
  δ_pos := (lpEx_hyp (dL := 3 / 16) (by norm_num)).δ_pos
  conc := (lpEx_hyp (dL := 3 / 16) (by norm_num)).conc
  cont := (lpEx_hyp (dL := 3 / 16) (by norm_num)).cont
  max := (lpEx_hyp (dL := 3 / 16) (by norm_num)).max
  pm_lt := (lpEx_hyp (dL := 3 / 16) (by norm_num)).pm_lt
  sc := (lpEx_hyp (dL := 3 / 16) (by norm_num)).sc
  d2L := (lpEx_hyp (dL := 3 / 16) (by norm_num)).d2L
  d2H := (lpEx_hyp (dL := 3 / 16) (by norm_num)).d2H
  mono t := by
    cases t <;> simp [LPModel.Mm, lpEx2, lpExModel, lpExCost] <;> norm_num

/-- **Footnote 32** (Tirole, p. 371), instance of "possibly all": in `lpEx2` (all standing
assumptions hold, (9.11) fails strictly) pooling at `3/5` is a PBE for `x = 3/4`, and every
pooling PBE, for every prior, violates the intuitive criterion. -/
theorem footnote_9_32_all_instance :
    lpEx2.Hyp ∧ lpEx2.gain false < lpEx2.loss false (lpEx2.pm true) ∧
      lpEx2.IsLPPBE (3 / 4) (fun _ => 3 / 5) (poolEntry (3 / 5)) (poolBel (3 / 4) (3 / 5)) ∧
      ∀ x s e μ, lpEx2.IsLPPBE x s e μ → IsPooling s →
        (lpGame lpEx2).ViolatesIC ((lpGame lpEx2).eqPayoff s (fun a _ => e a)) := by
  have h := lpEx2_hyp
  have hl : ∀ t p, lpEx2.loss t p = (p - (1 + lpExCost t) / 2) ^ 2 := lpEx_loss (3 / 16)
  have hg : lpEx2.gain true = 1 / 16 ∧ lpEx2.gain false = 1 / 200 := by
    simp [LPModel.gain, LPModel.Mm, lpEx2, lpExModel, lpExCost]; norm_num
  have h911 : lpEx2.gain false < lpEx2.loss false (lpEx2.pm true) := by
    rw [hg.2, hl]; simp [lpEx2, lpExModel, lpExCost]; norm_num
  refine ⟨h, h911, (claim_9_4_t h (by norm_num) (by norm_num)
    (by simp [lpEx2, lpExModel]; norm_num) (by rw [hg.1, hl]; simp [lpExCost]; norm_num)
    (by rw [hg.2, hl]; simp [lpExCost]; norm_num)).1, fun x s e μ hp hs =>
    footnote_9_32_all h h911 hp hs⟩

end TIO.InformationStrategicBehavior

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Discussion of limit pricing, predation for merger, multimarket reputation

Tirole, §9.4.2 (pp. 372-374), §9.5 (pp. 374-376), equations (9.14)-(9.15), §9.6 (pp. 376-377),
footnotes 33-48.

* **§9.4.2.** Footnote 37's Bayes formula `x'[xαᴸ + (1 − x)αᴴ] = xαᴸ` (`BayesRule`,
  `footnote_9_37`); off-path beliefs `x' = 0` can be attached to any unused price in any PBE of
  the limit-pricing game, which then triggers entry (`claim_9_4_z`); with full-support noise
  Bayes' rule always applies (`claim_9_4_aa`); Harrington's variant, written as the
  limit-pricing model with the price reflected (`hrModel`): the incumbent signals a *high* cost
  by a price *above* its monopoly price (`claim_9_4_v`, instance `claim_9_4_v_instance`); the
  ex ante effect of predation on entry (`claim_9_4_x`); predatory prices above or below marginal
  cost in the Areeda-Turner sense of Chapter 8 (`claim_9_4_y`); a separating price below cost
  needs `δ > 1` or `D_1^L < 0` (`claim_9_4_y_bound`), and with `δ = 4` the reasonable separating
  price is below cost at a nonnegative price with positive demand (`claim_9_4_y_below`).
* **§9.5, Saloner's model.** `MergerModel` extends the limit-pricing primitives `LPModel` by
  `M̃₁ᵗ`; after entry the incumbent makes a take-it-or-leave-it merger offer. `IsMPBE` is the
  pure perfect Bayesian equilibrium of the three-stage game (price, offer, acceptance), with
  footnote 37's Bayes rule at both information sets. Results: (9.14) makes entry dominant
  (`eq_9_14`); footnote 41 (`footnote_9_41`, `claim_9_5_a`); existence and uniqueness of `p₁*`
  (`eq_9_15`); the separating equilibrium (`claim_9_5_b`) and its offers and acceptances
  (`claim_9_5_c`); necessary conditions in every separating PBE with passive offer beliefs
  (`claim_9_5_c_nec`) and least cost (`claim_9_5_c_leastcost`); footnote 42 (`footnote_9_42`)
  and the low type's incentives (`claim_9_5_d`); pooling equilibria (`claim_9_5_e`); welfare
  (`claim_9_5_f`); firms always merge (`claim_9_5_g`, `claim_9_5_g_every`). Instance `mgEx`.
* **§9.6.** The two-market predation game with a strong (always preys) and a weak incumbent
  (`TwoMarket`, `IsTMPBE`, behaviour strategies): the weak incumbent never preys in market 2
  (`claim_9_6_a_market2`); if the gain from monopolising market 2 exceeds the predation cost,
  no PBE has the weak incumbent acquiescing for sure in market 1 (`claim_9_6_a`), a PBE exists
  (`claim_9_6_a_exists`), and conversely (`claim_9_6_a_converse`). Selten's chain-store paradox
  (footnote 47): in the `T`-market game under complete information every SPE has entry and
  acquiescence after every history, and that profile is an SPE (`footnote_9_47`,
  `footnote_9_47_exists`).

Departures (see the corrections file): footnote 37's uniqueness needs `0 < x < 1`
(`footnote_9_37_degenerate`); the existence of `p₁*` assumes the analogue of (9.11) and a price
`p₀ ≤ p_m^L` where the high type's loss reaches `δ(D₂ᴴ − D₂ᴸ)`; Tirole's acceptance rule
(depending on `p₁` only) is formalised by passive beliefs at the offer stage; the entrant
accepts at indifference; in §9.6 beliefs after market-1 entry are computed conditional on entry
(no updating from the entrant's own move).
-/

namespace TIO.InformationStrategicBehavior

open MWG.NoncooperativeGames MWG.SimultaneousMoveGames MWG.AdverseSelection LPModel

/-! ### §9.4.2: footnote 37, multiplicity, noisy prices -/

/-- **Bayes' rule** of footnote 37 (Tirole, p. 373): the low type chooses `p₁` with probability
`αᴸ`, the high type with probability `αᴴ`; the posterior `x'` satisfies
`x'[xαᴸ + (1 − x)αᴴ] = xαᴸ`. -/
def BayesRule (x αL αH x' : ℝ) : Prop := x' * (x * αL + (1 - x) * αH) = x * αL

/-- With a positive denominator, Bayes' rule has a unique solution. -/
theorem bayesRule_existsUnique {x αL αH : ℝ} (hden : 0 < x * αL + (1 - x) * αH) :
    ∃! x', BayesRule x αL αH x' :=
  ⟨x * αL / (x * αL + (1 - x) * αH), by unfold BayesRule; field_simp,
    fun y hy => (eq_div_iff hden.ne').2 hy⟩

/-- **Footnote 37** (Tirole, p. 373). For a nondegenerate prior `0 < x < 1`: after a
positive-probability event (`αᴸ + αᴴ > 0`) the posterior `x'` is uniquely defined; after a
zero-probability event (`αᴸ = αᴴ = 0`) every `x'` (in particular every `x' ∈ [0, 1]`) is
admissible. -/
theorem footnote_9_37 {x αL αH : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hL : 0 ≤ αL) (hH : 0 ≤ αH) :
    (0 < αL + αH → ∃! x', BayesRule x αL αH x') ∧
      (αL = 0 → αH = 0 → ∀ x', BayesRule x αL αH x') := by
  refine ⟨fun hpos => bayesRule_existsUnique ?_, fun h1 h2 x' => ?_⟩
  · rcases eq_or_lt_of_le hL with hL0 | hLp
    · have : 0 < αH := by linarith
      nlinarith [mul_pos (sub_pos.2 hx1) this]
    · nlinarith [mul_pos hx0 hLp, mul_nonneg (sub_pos.2 hx1).le hH]
  · subst h1 h2; unfold BayesRule; ring

/-- **Correction** to footnote 37 (Tirole, p. 373): "positive probability" needs `0 < x < 1`.
With `x = 0`, `αᴸ = 1`, `αᴴ = 0` we have `αᴸ + αᴴ > 0`, yet every `x'` satisfies Bayes' rule
(the event has probability `xαᴸ + (1 − x)αᴴ = 0`). -/
theorem footnote_9_37_degenerate : (0 : ℝ) < 1 + 0 ∧ ∀ x' : ℝ, BayesRule 0 1 0 x' :=
  ⟨by norm_num, fun x' => by unfold BayesRule; ring⟩

/-- **Claim** (Tirole, §9.4.2, p. 373). Multiplicity through off-path beliefs: in any PBE of the
limit-pricing game, at any price `p₀` charged by neither type the posterior may be reset to
`x'(p₀) = 0`, so that `p₀` triggers entry, and the result is again a PBE; consistently, no type
gains by choosing `p₀`. -/
theorem claim_9_4_z {m : LPModel} (h : m.Hyp) {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool}
    {μ : ℝ → ℝ} (hp : m.IsLPPBE x s e μ) {p₀ : ℝ} (h1 : s true ≠ p₀) (h2 : s false ≠ p₀) :
    m.IsLPPBE x s (Function.update e p₀ true) (Function.update μ p₀ 0) ∧
      Function.update e p₀ true p₀ = true ∧ ∀ t, m.pay t p₀ true ≤ m.pay t (s t) (e (s t)) := by
  obtain ⟨hi, hb1, hb2, hb3, hb4⟩ := hp
  have hpay : ∀ t, m.pay t p₀ true ≤ m.pay t (s t) (e (s t)) := by
    intro t
    have hA : m.pay t p₀ true = m.M t p₀ + m.δ * m.D1 t := by simp [pay]
    rw [hA]
    exact (h.pay_ge t p₀ (e p₀)).trans (hi t p₀)
  have hs : ∀ t, s t ≠ p₀ := fun t => by cases t <;> assumption
  refine ⟨⟨fun t p => ?_, fun p ha hb => ?_, fun p ha hb => ?_, fun p ha hb => ?_,
    fun p => ?_⟩, Function.update_self _ _ _, hpay⟩
  · rw [Function.update_of_ne (hs t)]
    by_cases hpp : p = p₀
    · subst hpp; rw [Function.update_self]; exact hpay t
    · rw [Function.update_of_ne hpp]; exact hi t p
  · have : p ≠ p₀ := ha ▸ h1
    rw [Function.update_of_ne this]; exact hb1 p ha hb
  · have : p ≠ p₀ := ha ▸ h1
    rw [Function.update_of_ne this]; exact hb2 p ha hb
  · have : p ≠ p₀ := ha ▸ h2
    rw [Function.update_of_ne this]; exact hb3 p ha hb
  · by_cases hpp : p = p₀
    · subst hpp
      simp only [Function.update_self]
      refine ⟨le_rfl, zero_le_one, fun _ => ?_, fun hc => absurd hc (by simp)⟩
      rw [entProfit_zero]; exact h.d2H.le
    · rw [Function.update_of_ne hpp, Function.update_of_ne hpp]; exact hb4 p

/-- **Claim** (Tirole, §9.4.2, p. 374), the precise piece of the Matthews-Mirman / Saloner route:
if the entrant observes a noisy price whose conditional densities `fᴸ, fᴴ` at the observed value
are positive (full support), there are no zero-probability events: for every prior
`x ∈ [0, 1]`, Bayes' rule determines the posterior uniquely. -/
theorem claim_9_4_aa {x fL fH : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hL : 0 < fL) (hH : 0 < fH) :
    ∃! x', BayesRule x fL fH x' := by
  apply bayesRule_existsUnique
  rcases eq_or_lt_of_le hx0 with h0 | h0
  · rw [← h0]; simpa using hH
  · nlinarith [mul_pos h0 hL, mul_nonneg (sub_nonneg.2 hx1) hH.le]

/-! ### §9.4.2: Harrington's variant -/

/-- **Model** (Tirole, §9.4.2, p. 372, Harrington 1985) written in the format of `LPModel`. In
Harrington's variant the entrant's profit falls with the incumbent's cost, `D₂ᴸ > 0 > D₂ᴴ`, so the
type that wants to deter entry is the *high*-cost one. Writing the price as `−p₁` and swapping
the labels turns the game into a limit-pricing game: `hrModel m` has `M t p = M_{¬t}(−p)`,
`p_m = −p_m^{¬t}`; its type `true` is the original high-cost type. -/
def hrModel (m : LPModel) : LPModel where
  M t p := m.M (!t) (-p)
  pm t := -m.pm (!t)
  D1 t := m.D1 (!t)
  D2 t := m.D2 (!t)
  δ := m.δ

/-- Harrington's assumptions (Tirole, p. 372): those of `LPModel.Hyp` with (9.8) reversed,
`D₂ᴸ > 0 > D₂ᴴ` (the entrant's profit decreases with `c₁`). -/
structure HarringtonHyp (m : LPModel) : Prop where
  δ_pos : 0 < m.δ
  conc : ∀ t, StrictConcaveOn ℝ Set.univ (m.M t)
  cont : ∀ t, Continuous (m.M t)
  max : ∀ t p, m.M t p ≤ m.Mm t
  pm_lt : m.pm true < m.pm false
  sc : StrictMono fun p => m.M false p - m.M true p
  d2L : 0 < m.D2 true
  d2H : m.D2 false < 0
  mono : ∀ t, m.D1 t < m.Mm t

/-- Strict concavity survives the reflection `p ↦ −p`. -/
theorem hr_strictConcave_neg {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ Set.univ f) :
    StrictConcaveOn ℝ Set.univ fun p => f (-p) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  have := hf.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) (neg_injective.ne hxy) ha hb hab
  simp only [smul_eq_mul] at this ⊢
  have e : -(a * x + b * y) = a * -x + b * -y := by ring
  rw [e]; exact this

/-- Under Harrington's assumptions the reflected game satisfies all of Tirole's limit-pricing
assumptions. -/
theorem hrModel_hyp {m : LPModel} (h : HarringtonHyp m) : (hrModel m).Hyp where
  δ_pos := h.δ_pos
  conc t := hr_strictConcave_neg (h.conc (!t))
  cont t := (h.cont (!t)).comp continuous_neg
  max t p := by
    change m.M (!t) (-p) ≤ m.M (!t) (- -m.pm (!t))
    rw [neg_neg]; exact h.max (!t) (-p)
  pm_lt := by change -m.pm false < -m.pm true; linarith [h.pm_lt]
  sc := by
    intro a b hab
    have := h.sc (neg_lt_neg hab)
    change m.M true (-a) - m.M false (-a) < m.M true (-b) - m.M false (-b)
    simp only at this
    linarith
  d2L := h.d2H
  d2H := h.d2L
  mono t := by
    change m.D1 (!t) < m.M (!t) (- -m.pm (!t))
    rw [neg_neg]; exact h.mono (!t)

/-- **Claim** (Tirole, §9.4.2, p. 372), conclusion (3), Harrington 1985, made precise. In
Harrington's game (`hrModel m`, prices written as `−p₁`) under the assumptions of §9.4.1.1 there
is a reasonable separating PBE, and in every separating PBE with reasonable beliefs the
high-cost incumbent signals its *high* cost by the price `p₁ = −p̄ > p_m^H`, above its monopoly
price. -/
theorem claim_9_4_v {m : LPModel} (hI : (hrModel m).Interval) (x : ℝ) :
    ∃ pbar, m.pm false < -pbar ∧
      (hrModel m).IsLPPBE x ((hrModel m).sepStrat pbar) ((hrModel m).reasEntry pbar)
        ((hrModel m).reasBel pbar) ∧ IsSeparating ((hrModel m).sepStrat pbar) ∧
      ∀ s e μ, (hrModel m).IsLPPBE x s e μ → IsSeparating s →
        SignalingGame.ReasonableBeliefs (lpGame (hrModel m)).typesUndominated (lpBel μ) →
          s true = pbar := by
  obtain ⟨pbb, pbar, hbb, hbar, _, hbv, hiff⟩ := claim_9_4_e hI
  have h910 := ((hiff pbar hbar.le).2 ⟨hbb.le, le_rfl⟩).2
  have hlt : pbar < -m.pm false := hbar
  obtain ⟨hE, hS, _⟩ := claim_9_4_m_exists hI.hyp hbar hbv h910 x
  exact ⟨pbar, by linarith, hE, hS, fun s e μ hp hs hr => (claim_9_4_m hI.hyp hbar hbv hp hs hr).1⟩

/-- Instance of Harrington's game: `M_1^t(p) = (p − cᵗ)(1 − p)`, `cᴸ = 0`, `cᴴ = 1/5`,
`D₁ᴸ = 21/100`, `D₁ᴴ = 0`, `D₂ᴸ = 1`, `D₂ᴴ = −1`, `δ = 1`. -/
noncomputable def hrExBase : LPModel where
  M t p := (p - lpExCost t) * (1 - p)
  pm t := (1 + lpExCost t) / 2
  D1 t := if t then 21 / 100 else 0
  D2 t := if t then 1 else -1
  δ := 1

theorem hrExBase_hyp : HarringtonHyp hrExBase where
  δ_pos := by simp [hrExBase]
  conc t := lpEx_strictConcave (lpExCost t)
  cont t := by simp only [hrExBase]; fun_prop
  max t p := by
    simp only [LPModel.Mm, hrExBase]
    nlinarith [sq_nonneg (p - (1 + lpExCost t) / 2)]
  pm_lt := by simp [hrExBase, lpExCost]; norm_num
  sc := by
    intro a b hab
    simp only [hrExBase, lpExCost, Bool.false_eq_true, ↓reduceIte]
    nlinarith
  d2L := by simp [hrExBase]
  d2H := by simp [hrExBase]
  mono t := by cases t <;> simp [LPModel.Mm, hrExBase, lpExCost] <;> norm_num

/-- The reflected instance satisfies all assumptions of §9.4.1.1. -/
theorem hrEx_interval : (hrModel hrExBase).Interval where
  hyp := hrModel_hyp hrExBase_hyp
  gain_lt := by simp [LPModel.gain, LPModel.Mm, hrModel, hrExBase, lpExCost]; norm_num
  eq911 := by simp [LPModel.gain, LPModel.loss, LPModel.Mm, hrModel, hrExBase, lpExCost]; norm_num
  low := ⟨-1, by simp [hrModel, hrExBase, lpExCost]; norm_num, by
    simp [LPModel.gain, LPModel.loss, LPModel.Mm, hrModel, hrExBase, lpExCost]⟩

/-- **Claim** (Tirole, §9.4.2, p. 372), Harrington's conclusion in the instance: the high type's
reasonable separating price is `p₁ = 7/10`, above its monopoly price `p_m^H = 3/5`, and it is a
PBE price for every prior. -/
theorem claim_9_4_v_instance (x : ℝ) :
    hrExBase.pm false < 7 / 10 ∧
      (hrModel hrExBase).IsLPPBE x ((hrModel hrExBase).sepStrat (-(7 / 10)))
        ((hrModel hrExBase).reasEntry (-(7 / 10))) ((hrModel hrExBase).reasBel (-(7 / 10))) := by
  have hbar : (hrModel hrExBase).loss false (-(7 / 10)) = (hrModel hrExBase).gain false := by
    simp [LPModel.gain, LPModel.loss, LPModel.Mm, hrModel, hrExBase, lpExCost]; norm_num
  have h910 : (hrModel hrExBase).loss true (-(7 / 10)) ≤ (hrModel hrExBase).gain true := by
    simp [LPModel.gain, LPModel.loss, LPModel.Mm, hrModel, hrExBase, lpExCost]; norm_num
  have hlt : -(7 / 10 : ℝ) < (hrModel hrExBase).pm true := by
    simp [hrModel, hrExBase, lpExCost]; norm_num
  exact ⟨by simp [hrExBase, lpExCost]; norm_num,
    (claim_9_4_m_exists hrEx_interval.hyp hlt hbar h910 x).1⟩

/-! ### §9.4.2: predation, entry ex ante, and the Areeda-Turner test -/

/-- **Claim** (Tirole, §9.4.2, p. 372) and **footnote 34**, made precise. Let the entrant's
period-1 profit `π₂(p₁)` be strictly increasing in the incumbent's price, the low type
(probability `x > 0`) charge `p₁* < p_m^L` in the separating equilibrium (the high type `p_m^H`
as under symmetric information), and `R` be the expected continuation (the same under both
regimes since the entrant is not fooled). Then the entrant's expected profit is strictly lower
than under symmetric information, and the set of entry costs `K` for which it enters in
period 0 shrinks strictly: it stays out for a larger range of entry costs. -/
theorem claim_9_4_x {π₂ : ℝ → ℝ} (hπ : StrictMono π₂) {x pstar pmL pmH R : ℝ} (hx : 0 < x)
    (hp : pstar < pmL) :
    x * π₂ pstar + (1 - x) * π₂ pmH + R < x * π₂ pmL + (1 - x) * π₂ pmH + R ∧
      {K : ℝ | K ≤ x * π₂ pstar + (1 - x) * π₂ pmH + R} ⊂
        {K : ℝ | K ≤ x * π₂ pmL + (1 - x) * π₂ pmH + R} := by
  have hlt : x * π₂ pstar + (1 - x) * π₂ pmH + R < x * π₂ pmL + (1 - x) * π₂ pmH + R := by
    nlinarith [hπ hp]
  refine ⟨hlt, Set.ssubset_iff_subset_ne.2 ⟨fun K hK => le_trans hK hlt.le, fun heq => ?_⟩⟩
  have hmem : x * π₂ pmL + (1 - x) * π₂ pmH + R ∈
      {K : ℝ | K ≤ x * π₂ pmL + (1 - x) * π₂ pmH + R} := by
    change x * π₂ pmL + (1 - x) * π₂ pmH + R ≤ x * π₂ pmL + (1 - x) * π₂ pmH + R
    exact le_rfl
  rw [← heq] at hmem
  exact absurd hmem (not_le.2 hlt)

/-- **Claim** (Tirole, §9.4.2, p. 373): in the Milgrom-Roberts model predatory pricing can
involve prices above or below marginal cost, so the Areeda-Turner test (Chapter 8,
`IsPredatoryAT`) does not detect it. In `lpEx` the reasonable separating (limit) price `2/5` is
strategic (`< p_m^L = 1/2`) but above the low type's marginal cost `0`; in `lpExModel (−1)` the
price `−1/10`, below marginal cost, is the low type's price in a separating PBE. -/
theorem claim_9_4_y (x : ℝ) :
    (lpEx.IsLPPBE x (lpEx.sepStrat (2 / 5)) (lpEx.reasEntry (2 / 5)) (lpEx.reasBel (2 / 5)) ∧
        (2 / 5 : ℝ) < lpEx.pm true ∧
        ¬ TIO.EntryAccommodationExit.IsPredatoryAT (2 / 5) (lpExCost true)) ∧
      (lpExModel (-1)).IsLPPBE x ((lpExModel (-1)).sepStrat (-(1 / 10))) (sepEntry (-(1 / 10)))
          (sepBel (-(1 / 10))) ∧
        TIO.EntryAccommodationExit.IsPredatoryAT (-(1 / 10)) (lpExCost true) := by
  have hg : (lpExModel (-1)).gain true = 5 / 4 ∧ (lpExModel (-1)).gain false = 1 / 25 := by
    simp [LPModel.gain, LPModel.Mm, lpExModel, lpExCost]; norm_num
  have h99 : (lpExModel (-1)).gain false ≤ (lpExModel (-1)).loss false (-(1 / 10)) := by
    rw [hg.2, lpEx_loss]; simp [lpExCost]; norm_num
  have h910 : (lpExModel (-1)).loss true (-(1 / 10)) ≤ (lpExModel (-1)).gain true := by
    rw [hg.1, lpEx_loss]; simp [lpExCost]; norm_num
  refine ⟨⟨(lpEx_reasonable x).2.2, by simp [lpEx, lpExModel, lpExCost]; norm_num, ?_⟩,
    (claim_9_4_k (lpEx_hyp (by norm_num)) h99 h910 x).1, ?_⟩
  · simp [TIO.EntryAccommodationExit.IsPredatoryAT, lpExCost]; norm_num
  · simp [TIO.EntryAccommodationExit.IsPredatoryAT, lpExCost]

/-- **Claim** (Tirole, §9.4.2, p. 373), when can the limit price be below cost. By (9.10), in
every separating PBE the low type's first-period profit is at least `(1 − δ)M^L + δD^L`. So with
`δ ≤ 1` and `D_1^L ≥ 0` it is nonnegative: with `M_1^L(p) = (p − c^L)Dᵐ(p)` and positive demand,
the separating price is then at least marginal cost. A below-cost separating price requires
`δ > 1` (a long post-entry period) or `D_1^L < 0`. -/
theorem claim_9_4_y_bound {m : LPModel} (h : m.Hyp) {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool}
    {μ : ℝ → ℝ} (hp : m.IsLPPBE x s e μ) (hs : IsSeparating s) :
    (1 - m.δ) * m.Mm true + m.δ * m.D1 true ≤ m.M true (s true) ∧
      (m.δ ≤ 1 → 0 ≤ m.D1 true → 0 ≤ m.M true (s true)) := by
  have h910 := eq_9_10 h hp hs
  refine ⟨by linarith, fun hδ hD => ?_⟩
  have h1 : 0 ≤ (1 - m.δ) * m.Mm true :=
    mul_nonneg (by linarith) (hD.trans (h.mono true).le)
  have h2 : 0 ≤ m.δ * m.D1 true := mul_nonneg h.δ_pos.le hD
  linarith

/-- Marginal costs of the below-cost instance: `c^L = 1/5`, `c^H = 2/5`. -/
noncomputable def lpBelowCost (t : Bool) : ℝ := if t then 1 / 5 else 2 / 5

/-- The below-cost instance: `Dᵐ(p) = 1 − p`, `M_1^t(p) = (p − cᵗ)(1 − p)`, `c^L = 1/5`,
`c^H = 2/5`, `p_m^t = (1 + cᵗ)/2`, `D_1^L = 1/25`, `D_1^H = 0`, `D_2^L = −1`, `D_2^H = 1` and
`δ = 4` (a post-entry period four times as long as the first). -/
noncomputable def lpBelow : LPModel where
  M t p := (p - lpBelowCost t) * (1 - p)
  pm t := (1 + lpBelowCost t) / 2
  D1 t := if t then 1 / 25 else 0
  D2 t := if t then -1 else 1
  δ := 4

theorem lpBelow_loss (t : Bool) (p : ℝ) :
    lpBelow.loss t p = (p - (1 + lpBelowCost t) / 2) ^ 2 := by
  simp only [LPModel.loss, LPModel.Mm, lpBelow]; ring

theorem lpBelow_hyp : lpBelow.Hyp where
  δ_pos := by simp [lpBelow]
  conc t := lpEx_strictConcave (lpBelowCost t)
  cont t := by simp only [lpBelow]; fun_prop
  max t p := by
    have := lpBelow_loss t p
    simp only [LPModel.loss] at this
    nlinarith [sq_nonneg (p - (1 + lpBelowCost t) / 2)]
  pm_lt := by simp [lpBelow, lpBelowCost]; norm_num
  sc := by
    intro a b hab
    simp only [lpBelow, lpBelowCost, Bool.false_eq_true, ↓reduceIte]
    nlinarith
  d2L := by simp [lpBelow]
  d2H := by simp [lpBelow]
  mono t := by
    cases t <;> simp [LPModel.Mm, lpBelow, lpBelowCost] <;> norm_num

/-- **Claim** (Tirole, §9.4.2, p. 373): predatory (limit) prices can be below marginal cost,
with nonnegative prices and positive demand. In `lpBelow` (all standing assumptions, (9.11) and
`δ(M^L − D^L) = 12/25 > δ(M^H − D^H) = 9/25`) the reasonable separating PBE of
`claim_9_4_m_exists` has the low type charging `p̄₁ = 1/10 ≥ 0`, with demand `9/10 > 0`, below
its marginal cost `c^L = 1/5` (Areeda-Turner predatory, Chapter 8's `IsPredatoryAT`); its
first-period profit is negative. By `claim_9_4_y_bound` this needs `δ > 1` or `D_1^L < 0`. -/
theorem claim_9_4_y_below (x : ℝ) :
    lpBelow.Hyp ∧ lpBelow.gain false < lpBelow.gain true ∧
      lpBelow.loss false (lpBelow.pm true) < lpBelow.gain false ∧
      lpBelow.loss false (1 / 10) = lpBelow.gain false ∧
      lpBelow.IsLPPBE x (lpBelow.sepStrat (1 / 10)) (lpBelow.reasEntry (1 / 10))
        (lpBelow.reasBel (1 / 10)) ∧
      SignalingGame.ReasonableBeliefs (lpGame lpBelow).typesUndominated
        (lpBel (lpBelow.reasBel (1 / 10))) ∧
      (0 : ℝ) ≤ 1 / 10 ∧ (0 : ℝ) < 1 - 1 / 10 ∧ lpBelow.M true (1 / 10) < 0 ∧
      TIO.EntryAccommodationExit.IsPredatoryAT (1 / 10) (lpBelowCost true) := by
  have hg : lpBelow.gain true = 12 / 25 ∧ lpBelow.gain false = 9 / 25 := by
    simp [LPModel.gain, LPModel.Mm, lpBelow, lpBelowCost]; norm_num
  have hbar : lpBelow.loss false (1 / 10) = lpBelow.gain false := by
    rw [hg.2, lpBelow_loss]; simp [lpBelowCost]; norm_num
  have h910 : lpBelow.loss true (1 / 10) ≤ lpBelow.gain true := by
    rw [hg.1, lpBelow_loss]; simp [lpBelowCost]; norm_num
  have hlt : (1 / 10 : ℝ) < lpBelow.pm true := by simp [lpBelow, lpBelowCost]; norm_num
  obtain ⟨hpbe, _, hreas⟩ := claim_9_4_m_exists lpBelow_hyp hlt hbar h910 x
  refine ⟨lpBelow_hyp, by rw [hg.1, hg.2]; norm_num, ?_, hbar, hpbe, hreas, by norm_num,
    by norm_num, ?_, ?_⟩
  · rw [hg.2, lpBelow_loss]; simp [lpBelow, lpBelowCost]; norm_num
  · simp [lpBelow, lpBelowCost]; norm_num
  · simp [TIO.EntryAccommodationExit.IsPredatoryAT, lpBelowCost]; norm_num

/-! ### §9.5: Saloner's model of predation for merger -/

/-- **Model** (Tirole, §9.5, p. 375, Saloner 1987, bare-bones version). The limit-pricing
primitives `lp` (first-period profits `M_1^t(p₁)`, monopoly prices, duopoly profits `D_1^t`,
`D_2^t`, discount factor `δ`), plus `M̃_1^t`, firm 1's monopoly profit when it owns firm 2's
assets and technology. After entry and before second-period competition the incumbent makes a
take-it-or-leave-it merger offer `b`; if it is accepted firm 1 earns `M̃_1^t − b` and firm 2
earns `b`; if it is turned down the entrant learns the cost and the duopoly payoffs `D_1^t`,
`D_2^t` accrue. -/
structure MergerModel where
  /-- The limit-pricing primitives. -/
  lp : LPModel
  /-- `M̃_1^t`. -/
  Mt : Bool → ℝ

/-- `1` if `P` holds, `0` otherwise: the probability with which a type takes a given action in a
pure strategy. -/
noncomputable def bayesInd (P : Prop) [Decidable P] : ℝ := if P then 1 else 0

namespace MergerModel

variable (mm : MergerModel)

/-- The entrant's reservation price for selling out: its expected duopoly profit
`ν D₂ᴸ + (1 − ν) D₂ᴴ` under the belief `ν` that the cost is low. -/
def reserv (ν : ℝ) : ℝ := mm.lp.entProfit ν

/-- The incumbent's second-period payoff when the offer `b` is accepted (`true`) or not. -/
def contVal (t acc : Bool) (b : ℝ) : ℝ := if acc then mm.Mt t - b else mm.lp.D1 t

/-- The incumbent's total payoff: first-period profit at `p` plus discounted second-period
payoff. -/
def total (t : Bool) (p : ℝ) (acc : Bool) (b : ℝ) : ℝ := mm.lp.M t p + mm.lp.δ * mm.contVal t acc b

/-- **Perfect Bayesian equilibrium** of the merger game (Tirole, §9.5, p. 375). Pure strategies:
prices `s t`, offers `o t p₁` after each price, acceptance `acc p₁ b`, beliefs `μ p₁` after the
price and `μ2 p₁ b` after the offer (probabilities of low cost). (i) prices are optimal given the
continuation; (ii) after every price, the offer is optimal given the acceptance rule; (iii)
acceptance is optimal given `μ2`; (iv) Bayes' rule of footnote 37 at both stages (prior `x`,
then `μ p₁`); (v) beliefs are probabilities. -/
def IsMPBE (x : ℝ) (s : Bool → ℝ) (o : Bool → ℝ → ℝ) (acc : ℝ → ℝ → Bool) (μ : ℝ → ℝ)
    (μ2 : ℝ → ℝ → ℝ) : Prop :=
  (∀ t p, mm.total t p (acc p (o t p)) (o t p) ≤
      mm.total t (s t) (acc (s t) (o t (s t))) (o t (s t))) ∧
    (∀ t p b, mm.contVal t (acc p b) b ≤ mm.contVal t (acc p (o t p)) (o t p)) ∧
    (∀ p b, (acc p b = true → mm.reserv (μ2 p b) ≤ b) ∧
      (acc p b = false → b ≤ mm.reserv (μ2 p b))) ∧
    (∀ p, BayesRule x (bayesInd (s true = p)) (bayesInd (s false = p)) (μ p)) ∧
    (∀ p b, BayesRule (μ p) (bayesInd (o true p = b)) (bayesInd (o false p = b)) (μ2 p b)) ∧
    (∀ p, 0 ≤ μ p ∧ μ p ≤ 1) ∧ ∀ p b, 0 ≤ μ2 p b ∧ μ2 p b ≤ 1

/-- Passive beliefs at the offer stage: the offer does not change the entrant's belief. This
formalises Tirole's description of the acceptance rule as depending on `p₁` only (p. 375). -/
def Passive (μ : ℝ → ℝ) (μ2 : ℝ → ℝ → ℝ) : Prop := ∀ p b, μ2 p b = μ p

/-- Tirole's assumptions for §9.5 (p. 375): the first-period assumptions of §9.4.1, (9.14)
`D₂ᴴ > D₂ᴸ > 0`, footnote 41 (`M̃ᵗ ≥ Mᵗ` and `D₁ᵗ + D₂ᵗ ≤ M̃ᵗ`), and the simplifying assumption
that the low type wants to merge even when perceived as having a high cost. -/
structure Hyp (mm : MergerModel) : Prop where
  δ_pos : 0 < mm.lp.δ
  conc : ∀ t, StrictConcaveOn ℝ Set.univ (mm.lp.M t)
  cont : ∀ t, Continuous (mm.lp.M t)
  max : ∀ t p, mm.lp.M t p ≤ mm.lp.Mm t
  pm_lt : mm.lp.pm true < mm.lp.pm false
  sc : StrictMono fun p => mm.lp.M false p - mm.lp.M true p
  d2L : 0 < mm.lp.D2 true
  d2LH : mm.lp.D2 true < mm.lp.D2 false
  mt_ge : ∀ t, mm.lp.Mm t ≤ mm.Mt t
  fn41 : ∀ t, mm.lp.D1 t + mm.lp.D2 t ≤ mm.Mt t
  mergeL : mm.lp.D1 true + mm.lp.D2 false ≤ mm.Mt true

/-- The present value `δ(D₂ᴴ − D₂ᴸ)` of the difference in merger prices. -/
def gap : ℝ := mm.lp.δ * (mm.lp.D2 false - mm.lp.D2 true)

/-- An auxiliary limit-pricing model with the same first-period profits, whose deterrence gain
of the high type is `δ(D₂ᴴ − D₂ᴸ)`: used to reuse the first-period lemmas of §9.4. -/
def aux : LPModel :=
  { mm.lp with D1 := fun t => if t then mm.lp.Mm true - 1 else mm.lp.Mm false - mm.gap,
               D2 := fun t => if t then -1 else 1, δ := 1 }

variable {mm}

theorem Hyp.gap_pos (h : mm.Hyp) : 0 < mm.gap := mul_pos h.δ_pos (by linarith [h.d2LH])

theorem Hyp.aux_hyp (h : mm.Hyp) : mm.aux.Hyp where
  δ_pos := one_pos
  conc := h.conc
  cont := h.cont
  max := h.max
  pm_lt := h.pm_lt
  sc := h.sc
  d2L := by simp [aux]
  d2H := by simp [aux]
  mono t := by
    cases t
    · change mm.lp.Mm false - mm.gap < mm.lp.Mm false; linarith [h.gap_pos]
    · change mm.lp.Mm true - 1 < mm.lp.Mm true; linarith

theorem aux_loss (t : Bool) (p : ℝ) : mm.aux.loss t p = mm.lp.loss t p := rfl

theorem aux_gain_false : mm.aux.gain false = mm.gap := by
  change 1 * (mm.lp.Mm false - (mm.lp.Mm false - mm.gap)) = mm.gap; ring

theorem reserv_one : mm.reserv 1 = mm.lp.D2 true := entProfit_one

theorem reserv_zero : mm.reserv 0 = mm.lp.D2 false := entProfit_zero

theorem Hyp.reserv_le (h : mm.Hyp) {ν : ℝ} (hν0 : 0 ≤ ν) : mm.reserv ν ≤ mm.lp.D2 false := by
  unfold reserv entProfit; nlinarith [mul_nonneg hν0 (sub_nonneg.2 h.d2LH.le)]

theorem Hyp.reserv_ge (h : mm.Hyp) {ν : ℝ} (hν1 : ν ≤ 1) : mm.lp.D2 true ≤ mm.reserv ν := by
  unfold reserv entProfit; nlinarith [mul_nonneg (sub_nonneg.2 hν1) (sub_nonneg.2 h.d2LH.le)]

/-- Both types prefer selling-out at the reservation price to duopoly, whatever the belief. -/
theorem Hyp.merge_ok (h : mm.Hyp) (t : Bool) {ν : ℝ} (hν0 : 0 ≤ ν) :
    mm.lp.D1 t ≤ mm.Mt t - mm.reserv ν := by
  have hr := h.reserv_le hν0
  cases t
  · linarith [h.fn41 false]
  · linarith [h.mergeL]

end MergerModel

open MergerModel

/-- **(9.14)** (Tirole, §9.5, p. 375). With `D₂ᴴ > D₂ᴸ > 0`, firm 2 would enter even if it were
not bought out: for every belief `ν ≤ 1` (in particular `ν ∈ [0, 1]`) its expected duopoly
profit is positive, and after entry, accepting only offers at least its reservation price, it
earns at least that much, more than the `0` from staying out. -/
theorem eq_9_14 {mm : MergerModel} (h : mm.Hyp) {ν : ℝ} (hν1 : ν ≤ 1) :
    0 < mm.reserv ν ∧ ∀ (acc : Bool) (b : ℝ), (acc = true → mm.reserv ν ≤ b) →
      0 < (if acc then b else mm.reserv ν) := by
  have hpos : 0 < mm.reserv ν := lt_of_lt_of_le h.d2L (h.reserv_ge hν1)
  refine ⟨hpos, fun acc b hb => ?_⟩
  cases acc
  · simpa using hpos
  · simp only [↓reduceIte]; linarith [hb rfl]

/-- **Footnote 41** (Tirole, p. 375). Owning firm 2's technology, firm 1 produces at cost
`min(c₁, c₂)` (perfect substitutes, demand `Dᵐ ≥ 0`): its monopoly profit `M̃₁` is at least
`M₁`, with equality when `c₂ ≥ c₁` (it then only acquires the right to prevent its rival from
producing). -/
theorem footnote_9_41 {Dm : ℝ → ℝ} (hD : ∀ p, 0 ≤ Dm p) {c1 c2 pm pt : ℝ}
    (hM : ∀ p, (p - c1) * Dm p ≤ (pm - c1) * Dm pm)
    (hMt : ∀ p, (p - min c1 c2) * Dm p ≤ (pt - min c1 c2) * Dm pt) :
    (pm - c1) * Dm pm ≤ (pt - min c1 c2) * Dm pt ∧
      (c1 ≤ c2 → (pt - min c1 c2) * Dm pt = (pm - c1) * Dm pm) := by
  have h1 : (pm - c1) * Dm pm ≤ (pm - min c1 c2) * Dm pm :=
    mul_le_mul_of_nonneg_right (by linarith [min_le_left c1 c2]) (hD pm)
  refine ⟨h1.trans (hMt pm), fun hc => ?_⟩
  rw [min_eq_left hc] at hMt ⊢
  exact le_antisymm (hM pt) (hMt pm)

/-- **Claim** (Tirole, §9.5, p. 375): a monopoly makes more profit than a duopoly,
`D₁ᵗ + D₂ᵗ ≤ M̃₁ᵗ` (footnote 41); together with the low type's wish to merge, each type prefers
buying out the entrant at its reservation price to duopoly, whatever the entrant believes. -/
theorem claim_9_5_a {mm : MergerModel} (h : mm.Hyp) :
    (∀ t, mm.lp.D1 t + mm.lp.D2 t ≤ mm.Mt t) ∧
      ∀ t ν, 0 ≤ ν → mm.lp.D1 t ≤ mm.Mt t - mm.reserv ν :=
  ⟨h.fn41, fun t _ hν => h.merge_ok t hν⟩

namespace MergerModel

variable {mm : MergerModel} {x : ℝ} {s : Bool → ℝ} {o : Bool → ℝ → ℝ} {acc : ℝ → ℝ → Bool}
  {μ : ℝ → ℝ} {μ2 : ℝ → ℝ → ℝ}

/-- In every PBE with passive offer beliefs, the continuation payoff of type `t` after the price
`p` is `M̃ᵗ − r(μ p)`: the incumbent buys the entrant out at its reservation price. -/
theorem IsMPBE.cont_eq (h : mm.Hyp) (hp : mm.IsMPBE x s o acc μ μ2) (hpas : Passive μ μ2)
    (t : Bool) (p : ℝ) : mm.contVal t (acc p (o t p)) (o t p) = mm.Mt t - mm.reserv (μ p) := by
  obtain ⟨_, hoff, hacc, _, _, hμ, _⟩ := hp
  have hm := h.merge_ok t (hμ p).1
  have hup : mm.contVal t (acc p (o t p)) (o t p) ≤ mm.Mt t - mm.reserv (μ p) := by
    cases ha : acc p (o t p)
    · simpa [contVal] using hm
    · have := (hacc p (o t p)).1 ha
      rw [hpas] at this
      simp only [contVal, ↓reduceIte]; linarith
  refine le_antisymm hup ?_
  by_contra hlt
  rw [not_le] at hlt
  set V := mm.contVal t (acc p (o t p)) (o t p) with hV
  set b := mm.reserv (μ p) + (mm.Mt t - mm.reserv (μ p) - V) / 2 with hb
  have hbacc : acc p b = true := by
    cases hc : acc p b
    · have := (hacc p b).2 hc
      rw [hpas] at this; linarith
    · rfl
  have := hoff t p b
  rw [hbacc, ← hV] at this
  simp only [contVal, ↓reduceIte] at this
  linarith

/-- The total payoff in a PBE with passive offer beliefs. -/
theorem IsMPBE.total_eq (h : mm.Hyp) (hp : mm.IsMPBE x s o acc μ μ2) (hpas : Passive μ μ2)
    (t : Bool) (p : ℝ) :
    mm.total t p (acc p (o t p)) (o t p) = mm.lp.M t p + mm.lp.δ * (mm.Mt t - mm.reserv (μ p)) := by
  unfold total; rw [hp.cont_eq h hpas]

/-- In a separating PBE the price reveals the cost. -/
theorem IsMPBE.bel_sep (hx0 : 0 < x) (hx1 : x < 1) (hp : mm.IsMPBE x s o acc μ μ2)
    (hs : IsSeparating s) : μ (s true) = 1 ∧ μ (s false) = 0 := by
  have h1 := hp.2.2.2.1 (s true)
  have h2 := hp.2.2.2.1 (s false)
  have hs1 : s true ≠ s false := hs
  have hs' : s false ≠ s true := fun e => hs e.symm
  simp only [BayesRule, bayesInd, hs1, hs', ↓reduceIte] at h1 h2
  simp only [mul_one, mul_zero, add_zero, zero_add] at h1 h2
  constructor
  · have : (μ (s true) - 1) * x = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  · rcases mul_eq_zero.1 h2 with h | h
    · exact h
    · linarith

/-- The offer and acceptance strategies of Tirole's equilibria: after a price at which the
entrant believes `μ p`, both types offer the reservation price `r(μ p)`. -/
def mgOffer (mm : MergerModel) (μ : ℝ → ℝ) : Bool → ℝ → ℝ := fun _ p => mm.reserv (μ p)

/-- The entrant accepts iff the offer is at least its reservation price. -/
noncomputable def mgAcc (mm : MergerModel) (μ : ℝ → ℝ) : ℝ → ℝ → Bool :=
  fun p b => decide (mm.reserv (μ p) ≤ b)

theorem mgAcc_offer (t : Bool) (p : ℝ) : mm.mgAcc μ p (mm.mgOffer μ t p) = true := by
  simp [mgAcc, mgOffer]

/-- The offer stage of Tirole's equilibria: given beliefs `μ` with values in `[0, 1]` and passive
beliefs at the offer stage, offering the reservation price is optimal, accepting iff the offer
covers it is optimal, Bayes' rule holds at the offer stage, and both types merge. -/
theorem mg_stage2 (h : mm.Hyp) (hμ : ∀ p, 0 ≤ μ p ∧ μ p ≤ 1) :
    (∀ t p b, mm.contVal t (mm.mgAcc μ p b) b ≤
        mm.contVal t (mm.mgAcc μ p (mm.mgOffer μ t p)) (mm.mgOffer μ t p)) ∧
      (∀ p b, (mm.mgAcc μ p b = true → mm.reserv (μ p) ≤ b) ∧
        (mm.mgAcc μ p b = false → b ≤ mm.reserv (μ p))) ∧
      (∀ p b, BayesRule (μ p) (bayesInd (mm.mgOffer μ true p = b))
        (bayesInd (mm.mgOffer μ false p = b)) (μ p)) ∧
      ∀ t p, mm.contVal t (mm.mgAcc μ p (mm.mgOffer μ t p)) (mm.mgOffer μ t p) =
        mm.Mt t - mm.reserv (μ p) := by
  have hval : ∀ t p, mm.contVal t (mm.mgAcc μ p (mm.mgOffer μ t p)) (mm.mgOffer μ t p) =
      mm.Mt t - mm.reserv (μ p) := by
    intro t p; rw [mgAcc_offer]; simp [contVal, mgOffer]
  refine ⟨fun t p b => ?_, fun p b => ⟨fun hb => ?_, fun hb => ?_⟩, fun p b => ?_, hval⟩
  · rw [hval]
    by_cases hb : mm.reserv (μ p) ≤ b
    · simp only [contVal, mgAcc, hb, decide_true, ↓reduceIte]; linarith
    · simp only [contVal, mgAcc, hb, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact h.merge_ok t (hμ p).1
  · simpa [mgAcc] using hb
  · simp only [mgAcc, decide_eq_false_iff_not, not_le] at hb; exact hb.le
  · unfold BayesRule mgOffer; ring

end MergerModel

open MergerModel

/-- **Footnote 42** (Tirole, p. 375). Since `M^H > M^H(p_m^L)` and
`∂[M_1^H(p₁) − M_1^L(p₁)]/∂p₁ > 0`, at any price `p₁ < p_m^L` (in particular at `p₁*`) the low
type's first-period loss is smaller than the high type's:
`M^L − M^L(p₁) < M^H − M^H(p₁)`. -/
theorem footnote_9_42 {mm : MergerModel} (h : mm.Hyp) {p : ℝ} (hp : p < mm.lp.pm true) :
    mm.lp.M false (mm.lp.pm true) < mm.lp.Mm false ∧ mm.lp.loss true p < mm.lp.loss false p :=
  ⟨lp_lt_max (h.conc false) (h.max false) h.pm_lt.ne, lp_loss_le h.aux_hyp hp⟩

/-- **(9.15)** (Tirole, §9.5, p. 375): `p₁*` is well defined. Under the analogue of (9.11),
`M^H − M^H(p_m^L) < δ(D₂ᴴ − D₂ᴸ)`, and given a price `p₀ ≤ p_m^L` at which the high type's loss
reaches `δ(D₂ᴴ − D₂ᴸ)` (both assumptions are not stated in the book), there is a unique
`p₁* ≤ p_m^L` with `M^H − M^H(p₁*) = δ(D₂ᴴ − D₂ᴸ)`, and `p₁* < p_m^L`. -/
theorem eq_9_15 {mm : MergerModel} (h : mm.Hyp) (h911 : mm.lp.loss false (mm.lp.pm true) < mm.gap)
    (hlow : ∃ p₀ ≤ mm.lp.pm true, mm.gap ≤ mm.lp.loss false p₀) :
    ∃ pstar, pstar < mm.lp.pm true ∧ mm.lp.loss false pstar = mm.gap ∧
      ∀ p ≤ mm.lp.pm true, mm.lp.loss false p = mm.gap → p = pstar := by
  have ha := h.aux_hyp
  obtain ⟨p₀, hp₀, hl⟩ := hlow
  have hc : Continuous (mm.lp.loss false) := ha.continuous_loss false
  obtain ⟨pstar, ⟨_, hs2⟩, hsv⟩ := intermediate_value_Icc' hp₀ hc.continuousOn ⟨h911.le, hl⟩
  have hlt : pstar < mm.lp.pm true := by
    rcases eq_or_lt_of_le hs2 with heq | hlt
    · rw [heq] at hsv; linarith
    · exact hlt
  refine ⟨pstar, hlt, hsv, fun p hp hpv => ?_⟩
  have hI : StrictAntiOn (mm.lp.loss false) (Set.Iic (mm.lp.pm false)) := ha.lossAnti false
  exact hI.injOn (Set.mem_Iic.2 (hp.trans h.pm_lt.le)) (Set.mem_Iic.2 (hs2.trans h.pm_lt.le))
    (hpv.trans hsv.symm)

/-- **Claim** (Tirole, §9.5, p. 375): the separating equilibrium. If `p₁* < p_m^L` satisfies
(9.15), then for every prior `x`: the high type charges `p_m^H`, the low type `p₁*`; the entrant
believes the cost is low after `p₁*` and high after every other price; after each price both
types offer the entrant's reservation price and the entrant accepts offers covering it (passive
beliefs at the offer stage). This is a separating PBE of the merger game. -/
theorem claim_9_5_b {mm : MergerModel} (h : mm.Hyp) {pstar : ℝ} (hlt : pstar < mm.lp.pm true)
    (h915 : mm.lp.loss false pstar = mm.gap) (x : ℝ) :
    mm.IsMPBE x (mm.lp.sepStrat pstar) (mm.mgOffer (sepBel pstar)) (mm.mgAcc (sepBel pstar))
        (sepBel pstar) (fun p _ => sepBel pstar p) ∧ IsSeparating (mm.lp.sepStrat pstar) := by
  have hne : mm.lp.pm false ≠ pstar := (hlt.trans h.pm_lt).ne'
  have hμ : ∀ p, 0 ≤ sepBel pstar p ∧ sepBel pstar p ≤ 1 := by
    intro p; unfold sepBel; split_ifs <;> norm_num
  obtain ⟨h2, h3, h5, hval⟩ := mg_stage2 h hμ
  have hb1 : sepBel pstar pstar = 1 := by simp [sepBel]
  have hb0 : sepBel pstar (mm.lp.pm false) = 0 := by simp [sepBel, hne]
  have hfn := (footnote_9_42 h hlt).2
  have hMmT : mm.lp.Mm true = mm.lp.M true (mm.lp.pm true) := rfl
  have hMmF : mm.lp.Mm false = mm.lp.M false (mm.lp.pm false) := rfl
  unfold LPModel.loss at hfn h915
  unfold gap at h915
  refine ⟨⟨fun t p => ?_, h2, fun p b => h3 p b, fun p => ?_, fun p b => h5 p b, hμ,
    fun p _ => hμ p⟩, fun e => hne e.symm⟩
  · unfold total; rw [hval, hval]
    have hsT : mm.lp.sepStrat pstar true = pstar := rfl
    have hsF : mm.lp.sepStrat pstar false = mm.lp.pm false := rfl
    cases t
    · rw [hsF, hb0, reserv_zero]
      by_cases hp : p = pstar
      · rw [hp, hb1, reserv_one]; linarith
      · rw [show sepBel pstar p = 0 by simp [sepBel, hp], reserv_zero]
        linarith [h.max false p]
    · rw [hsT, hb1, reserv_one]
      by_cases hp : p = pstar
      · rw [hp, hb1, reserv_one]
      · rw [show sepBel pstar p = 0 by simp [sepBel, hp], reserv_zero]
        linarith [h.max true p]
  · unfold BayesRule bayesInd
    change sepBel pstar p * (x * (if pstar = p then 1 else 0) +
      (1 - x) * (if mm.lp.pm false = p then 1 else 0)) = x * (if pstar = p then 1 else 0)
    by_cases h1 : pstar = p
    · rw [← h1, hb1]; simp [hne]
    · by_cases h2 : mm.lp.pm false = p
      · rw [← h2, hb0]; simp [hne.symm]
      · simp [h1, h2]

/-- **Claim** (Tirole, §9.5, p. 375). In the separating equilibrium of `claim_9_5_b`: after
`p_m^H` the entrant accepts iff the merger price is at least `D₂ᴴ`; after `p₁*` iff it is at
least `D₂ᴸ`; the incumbent offers `D₂ᴴ` after `p_m^H` and `D₂ᴸ` after `p₁*`; and by (9.15) the
high type is exactly indifferent between `p_m^H` and masquerading at `p₁*` (the saving
`δ(D₂ᴴ − D₂ᴸ)` on the merger price equals the first-period loss `M^H − M^H(p₁*)`). -/
theorem claim_9_5_c {mm : MergerModel} (h : mm.Hyp) {pstar : ℝ} (hlt : pstar < mm.lp.pm true)
    (h915 : mm.lp.loss false pstar = mm.gap) :
    (∀ b, mm.mgAcc (sepBel pstar) (mm.lp.pm false) b = true ↔ mm.lp.D2 false ≤ b) ∧
      (∀ b, mm.mgAcc (sepBel pstar) pstar b = true ↔ mm.lp.D2 true ≤ b) ∧
      (∀ t, mm.mgOffer (sepBel pstar) t (mm.lp.pm false) = mm.lp.D2 false ∧
        mm.mgOffer (sepBel pstar) t pstar = mm.lp.D2 true) ∧
      mm.lp.M false pstar + mm.lp.δ * (mm.Mt false - mm.lp.D2 true) =
        mm.lp.Mm false + mm.lp.δ * (mm.Mt false - mm.lp.D2 false) := by
  have hne : mm.lp.pm false ≠ pstar := (hlt.trans h.pm_lt).ne'
  have hb1 : sepBel pstar pstar = 1 := by simp [sepBel]
  have hb0 : sepBel pstar (mm.lp.pm false) = 0 := by simp [sepBel, hne]
  refine ⟨fun b => ?_, fun b => ?_, fun t => ?_, ?_⟩
  · simp [mgAcc, hb0, reserv_zero]
  · simp [mgAcc, hb1, reserv_one]
  · simp only [mgOffer, hb0, hb1, reserv_zero, reserv_one, and_self]
  · unfold LPModel.loss gap at h915; linarith

/-- **Claim** (Tirole, §9.5, p. 375): "(9.15) says that the high-cost type has no incentive to
masquerade", made precise as necessary conditions. In every separating PBE with passive offer
beliefs (nondegenerate prior), the high type charges `p_m^H`, does not gain by mimicking
(`M^H − M^H(p₁ᴸ) ≥ δ(D₂ᴴ − D₂ᴸ)`), and the low type does not gain by charging its monopoly price
(`M^L − M^L(p₁ᴸ) ≤ δ(D₂ᴴ − D₂ᴸ)`). -/
theorem claim_9_5_c_nec {mm : MergerModel} (h : mm.Hyp) {x : ℝ} {s : Bool → ℝ}
    {o : Bool → ℝ → ℝ} {acc : ℝ → ℝ → Bool} {μ : ℝ → ℝ} {μ2 : ℝ → ℝ → ℝ} (hx0 : 0 < x)
    (hx1 : x < 1) (hp : mm.IsMPBE x s o acc μ μ2) (hpas : Passive μ μ2) (hs : IsSeparating s) :
    s false = mm.lp.pm false ∧ mm.gap ≤ mm.lp.loss false (s true) ∧
      mm.lp.loss true (s true) ≤ mm.gap := by
  obtain ⟨hμ1, hμ0⟩ := hp.bel_sep hx0 hx1 hs
  have hT := hp.total_eq h hpas
  have hμ := hp.2.2.2.2.2.1
  have hδ := h.δ_pos
  have dH := hp.1 false (mm.lp.pm false)
  have dHL := hp.1 false (s true)
  have dL := hp.1 true (mm.lp.pm true)
  rw [hT, hT] at dH dHL dL
  rw [hμ0] at dH dHL
  rw [hμ1] at dHL dL
  rw [reserv_zero] at dH dHL
  rw [reserv_one] at dHL dL
  have r1 := mul_le_mul_of_nonneg_left (h.reserv_le (hμ (mm.lp.pm false)).1) hδ.le
  have r2 := mul_le_mul_of_nonneg_left (h.reserv_le (hμ (mm.lp.pm true)).1) hδ.le
  have hMmF : mm.lp.Mm false = mm.lp.M false (mm.lp.pm false) := rfl
  have hMmT : mm.lp.Mm true = mm.lp.M true (mm.lp.pm true) := rfl
  have hmax := h.max false (s false)
  refine ⟨?_, ?_, ?_⟩
  · by_contra hne
    have := lp_lt_max (h.conc false) (h.max false) hne
    nlinarith
  · unfold LPModel.loss gap; nlinarith
  · unfold LPModel.loss gap; nlinarith

/-- **Claim** (Tirole, §9.5, p. 375): `p₁*` is the least-cost separating price. Among the prices
at which the high type does not gain by mimicking (`M^H − M^H(p₁) ≥ δ(D₂ᴴ − D₂ᴸ)`), the low
type's first-period profit is uniquely highest at `p₁*`. -/
theorem claim_9_5_c_leastcost {mm : MergerModel} (h : mm.Hyp) {pstar : ℝ}
    (hlt : pstar < mm.lp.pm true) (h915 : mm.lp.loss false pstar = mm.gap) {p : ℝ}
    (hp : mm.gap ≤ mm.lp.loss false p) (hne : p ≠ pstar) : mm.lp.M true p < mm.lp.M true pstar := by
  have hb : mm.aux.loss false pstar = mm.aux.gain false := by rw [aux_gain_false]; exact h915
  have hp' : mm.aux.gain false ≤ mm.aux.loss false p := by rw [aux_gain_false]; exact hp
  exact lp_low_lt_pbar h.aux_hyp hlt hb hp' hne

/-- **Claim** (Tirole, §9.5, p. 375). The low type does not charge its monopoly price (nor, a
fortiori, mimic the high type): if prices other than `p₁*` lead to the belief that the cost is
high, charging `p_m^L` (or `p_m^H`) gains `M^L − M^L(p₁*) < M^H − M^H(p₁*)` in the first period
(footnote 42) but raises the merger price by `D₂ᴴ − D₂ᴸ`, whose present value equals
`M^H − M^H(p₁*)` by (9.15). -/
theorem claim_9_5_d {mm : MergerModel} (h : mm.Hyp) {pstar : ℝ} (hlt : pstar < mm.lp.pm true)
    (h915 : mm.lp.loss false pstar = mm.gap) :
    mm.lp.loss true pstar < mm.lp.loss false pstar ∧
      mm.lp.Mm true + mm.lp.δ * (mm.Mt true - mm.lp.D2 false) <
        mm.lp.M true pstar + mm.lp.δ * (mm.Mt true - mm.lp.D2 true) ∧
      mm.lp.M true (mm.lp.pm false) + mm.lp.δ * (mm.Mt true - mm.lp.D2 false) <
        mm.lp.M true pstar + mm.lp.δ * (mm.Mt true - mm.lp.D2 true) := by
  have hfn := (footnote_9_42 h hlt).2
  have hm := h.max true (mm.lp.pm false)
  refine ⟨hfn, ?_, ?_⟩ <;> unfold LPModel.loss at hfn h915 <;> unfold gap at h915 <;> linarith

/-- **Claim** (Tirole, §9.5, p. 375), "there exist pooling equilibria", made precise. Both types
charging `p₀`, belief equal to the prior `x` after `p₀` and high cost after every other price,
offers at the reservation price: this is a pooling PBE whenever both types' first-period losses
at `p₀` are at most `δx(D₂ᴴ − D₂ᴸ)`, the present value of the reduction in the merger price. -/
theorem claim_9_5_e {mm : MergerModel} (h : mm.Hyp) {x p₀ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hloss : ∀ t, mm.lp.loss t p₀ ≤ x * mm.gap) :
    mm.IsMPBE x (fun _ => p₀) (mm.mgOffer (poolBel x p₀)) (mm.mgAcc (poolBel x p₀))
        (poolBel x p₀) (fun p _ => poolBel x p₀ p) ∧ IsPooling (fun _ : Bool => p₀) := by
  have hμ : ∀ p, 0 ≤ poolBel x p₀ p ∧ poolBel x p₀ p ≤ 1 := by
    intro p; unfold poolBel; split_ifs
    · exact ⟨hx0, hx1⟩
    · norm_num
  obtain ⟨h2, h3, h5, hval⟩ := mg_stage2 h hμ
  have hbx : poolBel x p₀ p₀ = x := by simp [poolBel]
  have hres : mm.reserv x = mm.lp.D2 false - x * (mm.lp.D2 false - mm.lp.D2 true) := by
    unfold reserv entProfit; ring
  refine ⟨⟨fun t p => ?_, h2, fun p b => h3 p b, fun p => ?_, fun p b => h5 p b, hμ,
    fun p _ => hμ p⟩, rfl⟩
  · unfold total; rw [hval, hval, hbx, hres]
    by_cases hp : p = p₀
    · subst hp; rw [hbx, hres]
    · have hbp : poolBel x p₀ p = 0 := by simp [poolBel, hp]
      rw [hbp, reserv_zero]
      have hl := hloss t
      have hm := h.max t p
      unfold LPModel.loss gap at hl
      nlinarith
  · unfold BayesRule bayesInd
    by_cases hp : p₀ = p
    · subst hp; simp only [↓reduceIte, hbx]; ring
    · have hbp : poolBel x p₀ p = 0 := by simp [poolBel, Ne.symm hp]
      simp [hp]

/-- **Claim** (Tirole, §9.5, p. 375): welfare. In the separating equilibrium the merger occurs
after each type's price, as under symmetric information, and the high type charges `p_m^H` as
under symmetric information; only the sell-out price differs. The low type's price
`p₁* ∈ [cᴸ, p_m^L)` raises first-period welfare `CS + (p − cᴸ)Dᵐ` above its level at the
symmetric-information price `p_m^L` (linear-in-income welfare as in `claim_9_4_p`). -/
theorem claim_9_5_f {mm : MergerModel} (h : mm.Hyp) {pstar : ℝ} (hlt : pstar < mm.lp.pm true)
    (h915 : mm.lp.loss false pstar = mm.gap) {CS Dm Dm' : ℝ → ℝ} {cL : ℝ}
    (hCS : ∀ p, HasDerivAt CS (-Dm p) p) (hD : ∀ p, HasDerivAt Dm (Dm' p) p)
    (hneg : ∀ p, Dm' p < 0) (hc : cL ≤ pstar) :
    (∀ t, mm.mgAcc (sepBel pstar) (mm.lp.sepStrat pstar t)
        (mm.mgOffer (sepBel pstar) t (mm.lp.sepStrat pstar t)) = true) ∧
      mm.lp.sepStrat pstar false = mm.lp.pm false ∧
      CS (mm.lp.pm true) + (mm.lp.pm true - cL) * Dm (mm.lp.pm true) <
        CS pstar + (pstar - cL) * Dm pstar := by
  have _ := (claim_9_5_b h hlt h915 0).1
  exact ⟨fun t => mgAcc_offer t _, rfl, claim_9_4_p hCS hD hneg hc hlt⟩

/-- **Claim** (Tirole, §9.5, p. 375): "in this model, firms always merge". In the equilibria
constructed here, after every first-period price (on or off the equilibrium path) both types'
offers are accepted. -/
theorem claim_9_5_g {mm : MergerModel} (μ : ℝ → ℝ) (t : Bool) (p : ℝ) :
    mm.mgAcc μ p (mm.mgOffer μ t p) = true :=
  mgAcc_offer t p

/-- **Claim** (Tirole, §9.5, p. 375), firms always merge, for every PBE with passive offer
beliefs: if each type strictly prefers buying out the entrant at `D₂ᴴ` to duopoly, the offer is
accepted after every price. -/
theorem claim_9_5_g_every {mm : MergerModel} (h : mm.Hyp) {x : ℝ} {s : Bool → ℝ}
    {o : Bool → ℝ → ℝ} {acc : ℝ → ℝ → Bool} {μ : ℝ → ℝ} {μ2 : ℝ → ℝ → ℝ}
    (hp : mm.IsMPBE x s o acc μ μ2) (hpas : Passive μ μ2)
    (hstrict : ∀ t, mm.lp.D1 t + mm.lp.D2 false < mm.Mt t) (t : Bool) (p : ℝ) :
    acc p (o t p) = true := by
  have hv := hp.cont_eq h hpas t p
  have hr := h.reserv_le (hp.2.2.2.2.2.1 p).1
  cases ha : acc p (o t p)
  · rw [ha] at hv
    simp only [contVal, Bool.false_eq_true, ↓reduceIte] at hv
    linarith [hstrict t]
  · rfl

/-! ### §9.5: an instance -/

/-- Instance of the merger model: `M_1^t(p) = (p − cᵗ)(1 − p)`, `cᴸ = 0`, `cᴴ = 1/5`
(`p_m^L = 1/2`, `p_m^H = 3/5`), `D₁ᴸ = 1/8`, `D₁ᴴ = 1/25`, `D₂ᴸ = 1/50`, `D₂ᴴ = 3/50`, `δ = 1`,
perfect substitutes so `M̃ᵗ = Mᵗ` (footnote 41). -/
noncomputable def mgEx : MergerModel where
  lp :=
    { M := fun t p => (p - lpExCost t) * (1 - p)
      pm := fun t => (1 + lpExCost t) / 2
      D1 := fun t => if t then 1 / 8 else 1 / 25
      D2 := fun t => if t then 1 / 50 else 3 / 50
      δ := 1 }
  Mt t := if t then 1 / 4 else 4 / 25

theorem mgEx_loss (t : Bool) (p : ℝ) : mgEx.lp.loss t p = (p - (1 + lpExCost t) / 2) ^ 2 := by
  simp only [LPModel.loss, LPModel.Mm, mgEx]; ring

theorem mgEx_hyp : mgEx.Hyp where
  δ_pos := by simp [mgEx]
  conc t := lpEx_strictConcave (lpExCost t)
  cont t := by simp only [mgEx]; fun_prop
  max t p := by
    have := mgEx_loss t p
    simp only [LPModel.loss] at this
    nlinarith [sq_nonneg (p - (1 + lpExCost t) / 2)]
  pm_lt := by simp [mgEx, lpExCost]; norm_num
  sc := by
    intro a b hab
    simp only [mgEx, lpExCost, Bool.false_eq_true, ↓reduceIte]
    nlinarith
  d2L := by simp [mgEx]
  d2LH := by simp [mgEx]; norm_num
  mt_ge t := by cases t <;> simp [LPModel.Mm, mgEx, lpExCost] <;> norm_num
  fn41 t := by cases t <;> simp [mgEx] <;> norm_num
  mergeL := by simp [mgEx]; norm_num

theorem mgEx_gap : mgEx.gap = 1 / 25 := by simp [gap, mgEx]; norm_num

/-- In `mgEx`, (9.15) gives `p₁* = 2/5 < p_m^L = 1/2`, the existence assumptions of `eq_9_15`
hold, the separating PBE of `claim_9_5_b` exists for every prior, and pooling at `p_m^L = 1/2`
with prior `x = 1/2` is a PBE (`claim_9_5_e`). -/
theorem mgEx_eqm (x : ℝ) :
    (2 / 5 : ℝ) < mgEx.lp.pm true ∧ mgEx.lp.loss false (2 / 5) = mgEx.gap ∧
      mgEx.lp.loss false (mgEx.lp.pm true) < mgEx.gap ∧
      (∃ p₀ ≤ mgEx.lp.pm true, mgEx.gap ≤ mgEx.lp.loss false p₀) ∧
      mgEx.IsMPBE x (mgEx.lp.sepStrat (2 / 5)) (mgEx.mgOffer (sepBel (2 / 5)))
        (mgEx.mgAcc (sepBel (2 / 5))) (sepBel (2 / 5)) (fun p _ => sepBel (2 / 5) p) ∧
      mgEx.IsMPBE (1 / 2) (fun _ => 1 / 2) (mgEx.mgOffer (poolBel (1 / 2) (1 / 2)))
        (mgEx.mgAcc (poolBel (1 / 2) (1 / 2))) (poolBel (1 / 2) (1 / 2))
        (fun p _ => poolBel (1 / 2) (1 / 2) p) := by
  have hpm : mgEx.lp.pm true = 1 / 2 := by simp [mgEx, lpExCost]
  have h915 : mgEx.lp.loss false (2 / 5) = mgEx.gap := by
    rw [mgEx_gap, mgEx_loss]; simp [lpExCost]; norm_num
  have hlt : (2 / 5 : ℝ) < mgEx.lp.pm true := by rw [hpm]; norm_num
  refine ⟨hlt, h915, ?_, ⟨0, by rw [hpm]; norm_num, ?_⟩, (claim_9_5_b mgEx_hyp hlt h915 x).1, ?_⟩
  · rw [mgEx_gap, mgEx_loss, hpm]; simp [lpExCost]; norm_num
  · rw [mgEx_gap, mgEx_loss]; simp [lpExCost]; norm_num
  · have := (claim_9_5_e mgEx_hyp (x := 1 / 2) (p₀ := 1 / 2) (by norm_num) (by norm_num)
      (fun t => by rw [mgEx_gap, mgEx_loss]; cases t <;> norm_num [lpExCost])).1
    exact this

/-! ### §9.6: two-market predation -/

/-- **Model** (Tirole, §9.6, pp. 376-377): the two-market version of the Kreps-Wilson /
Milgrom-Roberts predation game. With prior probability `q` the incumbent is strong and always
preys; otherwise it is weak. In each market an entrant decides whether to enter; after entry the
incumbent preys or acquiesces. An entrant earns `a > 0` if the incumbent acquiesces and `−c < 0`
if it preys (entry cost included), `0` if it stays out. The weak incumbent earns `mon` in a market
without entry, `duo` after entry and acquiescence, `duo − f` after entry and predation. -/
structure TwoMarket where
  /-- Prior probability that the incumbent is strong. -/
  q : ℝ
  /-- The entrant's profit if the incumbent acquiesces. -/
  a : ℝ
  /-- The entrant's loss if the incumbent preys. -/
  c : ℝ
  /-- The weak incumbent's monopoly profit in a market. -/
  mon : ℝ
  /-- The weak incumbent's profit after entry and acquiescence. -/
  duo : ℝ
  /-- The weak incumbent's cost of preying. -/
  f : ℝ

/-- The assumptions of §9.6 (p. 377): nondegenerate prior, the entrant gains if the incumbent
acquiesces and loses if it preys, preying is costly for the weak incumbent, and entry lowers the
incumbent's profit. -/
structure TwoMarket.Hyp (G : TwoMarket) : Prop where
  q_pos : 0 < G.q
  q_lt : G.q < 1
  a_pos : 0 < G.a
  c_pos : 0 < G.c
  duo_lt : G.duo < G.mon
  f_pos : 0 < G.f

/-- A behaviour-strategy profile with beliefs. The market-1 history is `none` (no entry),
`some true` (entry, predation) or `some false` (entry, acquiescence). `e1`: entry probability in
market 1; `σ1`: the weak incumbent's probability of preying in market 1; `e2 h`, `σ2 h`: entry
and (weak) predation probabilities in market 2 after `h`; `μ h`: the second entrant's belief that
the incumbent is strong. -/
structure TMProfile where
  /-- Entry probability in market 1. -/
  e1 : ℝ
  /-- The weak incumbent's predation probability in market 1. -/
  σ1 : ℝ
  /-- Entry probability in market 2 after each market-1 history. -/
  e2 : Option Bool → ℝ
  /-- The weak incumbent's predation probability in market 2. -/
  σ2 : Option Bool → ℝ
  /-- The second entrant's belief that the incumbent is strong. -/
  μ : Option Bool → ℝ

/-- `z` is the probability of an action worth `vA` against an alternative worth `vB`, and is a
best response: a probability, positive only if `vA ≥ vB`, below one only if `vA ≤ vB`. -/
def IsBR (z vA vB : ℝ) : Prop := 0 ≤ z ∧ z ≤ 1 ∧ (0 < z → vB ≤ vA) ∧ (z < 1 → vA ≤ vB)

namespace TwoMarket

variable (G : TwoMarket)

/-- The second entrant's expected profit from entering after `h`. -/
def ent2Profit (P : TMProfile) (h : Option Bool) : ℝ :=
  P.μ h * (-G.c) + (1 - P.μ h) * (P.σ2 h * (-G.c) + (1 - P.σ2 h) * G.a)

/-- The weak incumbent's expected market-2 payoff after `h`. -/
def weak2 (P : TMProfile) (h : Option Bool) : ℝ :=
  P.e2 h * (P.σ2 h * (G.duo - G.f) + (1 - P.σ2 h) * G.duo) + (1 - P.e2 h) * G.mon

/-- The first entrant's expected profit from entering. -/
def ent1Profit (P : TMProfile) : ℝ :=
  G.q * (-G.c) + (1 - G.q) * (P.σ1 * (-G.c) + (1 - P.σ1) * G.a)

/-- **Perfect Bayesian equilibrium** of the two-market game (Tirole, §9.6, p. 377). Every
player's behaviour is a best response at every information set (the weak incumbent after entry
into market 1 taking its market-2 continuation into account, and after every market-1 history in
market 2), and the second entrant's beliefs follow Bayes' rule (footnote 37) given the
incumbent's strategy, conditional on entry (the strong type preys for sure). -/
def IsTMPBE (P : TMProfile) : Prop :=
  IsBR P.e1 (G.ent1Profit P) 0 ∧
    IsBR P.σ1 (G.duo - G.f + G.weak2 P (some true)) (G.duo + G.weak2 P (some false)) ∧
    (∀ h, IsBR (P.e2 h) (G.ent2Profit P h) 0) ∧ (∀ h, IsBR (P.σ2 h) (G.duo - G.f) G.duo) ∧
    BayesRule G.q 1 P.σ1 (P.μ (some true)) ∧ BayesRule G.q 0 (1 - P.σ1) (P.μ (some false)) ∧
    BayesRule G.q 1 1 (P.μ none) ∧ ∀ h, 0 ≤ P.μ h ∧ P.μ h ≤ 1

variable {G}

/-- **Claim** (Tirole, §9.6, p. 377): in market 2 the weak incumbent never preys ("there is no
future, i.e. no reputation to maintain"), after every market-1 history. -/
theorem claim_9_6_a_market2 (hG : G.Hyp) {P : TMProfile} (hP : G.IsTMPBE P) (h : Option Bool) :
    P.σ2 h = 0 := by
  obtain ⟨h0, _, hpos, _⟩ := hP.2.2.2.1 h
  rcases eq_or_lt_of_le h0 with e | hlt
  · exact e.symm
  · have := hpos hlt; linarith [hG.f_pos]

/-- **Claim** (Tirole, §9.6, p. 377): if the weak incumbent never preyed in market 1, predation
in market 1 would reveal a strong incumbent, and after predation entry would not occur in
market 2. -/
theorem claim_9_6_a_reveal (hG : G.Hyp) {P : TMProfile} (hP : G.IsTMPBE P) (h0 : P.σ1 = 0) :
    P.μ (some true) = 1 ∧ P.e2 (some true) = 0 := by
  have hB := hP.2.2.2.2.1
  unfold BayesRule at hB
  rw [h0] at hB
  have hq := hG.q_pos
  have hμ : P.μ (some true) = 1 := by
    have : (P.μ (some true) - 1) * G.q = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  refine ⟨hμ, ?_⟩
  obtain ⟨he0, _, hpos, _⟩ := hP.2.2.1 (some true)
  rcases eq_or_lt_of_le he0 with e | hlt
  · exact e.symm
  · have := hpos hlt
    unfold ent2Profit at this
    rw [hμ] at this
    linarith [hG.c_pos]

/-- After acquiescence in market 1, if the weak type acquiesces with positive probability, the
second entrant knows the incumbent is weak and enters, so the weak incumbent earns `duo`. -/
theorem tm_after_acq (hG : G.Hyp) {P : TMProfile} (hP : G.IsTMPBE P) (h1 : P.σ1 < 1) :
    P.μ (some false) = 0 ∧ P.e2 (some false) = 1 ∧ G.weak2 P (some false) = G.duo := by
  have hB := hP.2.2.2.2.2.1
  unfold BayesRule at hB
  have hq := hG.q_lt
  have hμ : P.μ (some false) = 0 := by
    have hpos : 0 < (1 - G.q) * (1 - P.σ1) := mul_pos (by linarith) (by linarith)
    have : P.μ (some false) * ((1 - G.q) * (1 - P.σ1)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  have hσ := claim_9_6_a_market2 hG hP (some false)
  obtain ⟨_, he1, _, hlt⟩ := hP.2.2.1 (some false)
  have he : P.e2 (some false) = 1 := by
    rcases eq_or_lt_of_le he1 with e | hl
    · exact e
    · have := hlt hl
      unfold ent2Profit at this
      rw [hμ, hσ] at this
      linarith [hG.a_pos]
  refine ⟨hμ, he, ?_⟩
  unfold weak2; rw [he, hσ]; ring

/-- **Claim** (Tirole, §9.6, p. 377). If the gain from monopolising market 2 exceeds the
predation cost in market 1 (`mon − duo > f`), there is no PBE in which the weak incumbent
acquiesces for sure in market 1: in every PBE it preys with positive probability. -/
theorem claim_9_6_a (hG : G.Hyp) (hgain : G.f < G.mon - G.duo) {P : TMProfile}
    (hP : G.IsTMPBE P) : 0 < P.σ1 := by
  obtain ⟨h0, _, _, hlt1⟩ := hP.2.1
  rcases eq_or_lt_of_le h0 with e | hlt
  · exfalso
    have hσ : P.σ1 = 0 := e.symm
    obtain ⟨_, he⟩ := claim_9_6_a_reveal hG hP hσ
    obtain ⟨_, _, hw⟩ := tm_after_acq hG hP (by rw [hσ]; norm_num)
    have := hlt1 (by rw [hσ]; norm_num)
    have hs := claim_9_6_a_market2 hG hP (some true)
    rw [hw] at this
    unfold weak2 at this
    rw [he, hs] at this
    linarith
  · exact hlt

/-- **Claim** (Tirole, §9.6, p. 377), the converse made precise: preying "can be worthwhile only
if it raises profits in another market"; if the predation cost exceeds the gain from
monopolising market 2 (`f > mon − duo`), the weak incumbent acquiesces for sure in every PBE. -/
theorem claim_9_6_a_converse (hG : G.Hyp) (hcost : G.mon - G.duo < G.f) {P : TMProfile}
    (hP : G.IsTMPBE P) : P.σ1 = 0 := by
  obtain ⟨h0, _, hpos, _⟩ := hP.2.1
  have hw : ∀ h, G.duo ≤ G.weak2 P h ∧ G.weak2 P h ≤ G.mon := by
    intro h
    obtain ⟨e0, e1, _, _⟩ := hP.2.2.1 h
    unfold weak2; rw [claim_9_6_a_market2 hG hP h]
    constructor <;> nlinarith [hG.duo_lt]
  rcases eq_or_lt_of_le h0 with e | hlt
  · exact e.symm
  · have := hpos hlt
    linarith [(hw (some true)).2, (hw (some false)).1]

/-- **Claim** (Tirole, §9.6, p. 377): existence. If `mon − duo > f`, a PBE exists (in it the
weak incumbent preys in market 1 with positive probability, by `claim_9_6_a`). If
`qc ≥ (1 − q)a` the weak incumbent preys for sure and predation deters entry into market 2;
otherwise it preys with probability `qc/((1 − q)a)`, the second entrant then believes the
incumbent strong with probability `a/(a + c)` and enters with probability `1 − f/(mon − duo)`. -/
theorem claim_9_6_a_exists (hG : G.Hyp) (hgain : G.f < G.mon - G.duo) :
    ∃ P, G.IsTMPBE P ∧ 0 < P.σ1 := by
  have hq0 := hG.q_pos
  have hq1 := hG.q_lt
  have ha := hG.a_pos
  have hc := hG.c_pos
  have hf := hG.f_pos
  have hd := hG.duo_lt
  have hTF : (some true : Option Bool) ≠ some false := by simp
  have hFT : (some false : Option Bool) ≠ some true := by simp
  have hNF : (none : Option Bool) ≠ some false := by simp
  have hNT : (none : Option Bool) ≠ some true := by simp
  suffices h : ∃ P, G.IsTMPBE P from
    let ⟨P, hP⟩ := h; ⟨P, hP, claim_9_6_a hG hgain hP⟩
  by_cases hcase : (1 - G.q) * G.a ≤ G.q * G.c
  · refine ⟨⟨0, 1, fun h => if h = some false then 1 else 0, fun _ => 0,
      fun h => if h = some false then 0 else G.q⟩, ?_, ?_, fun h => ?_, fun _ => ?_, ?_, ?_, ?_,
      fun h => ?_⟩
    · refine ⟨le_rfl, zero_le_one, fun h => absurd h (lt_irrefl 0), fun _ => ?_⟩
      unfold ent1Profit; nlinarith
    · refine ⟨zero_le_one, le_rfl, fun _ => ?_, fun h => absurd h (lt_irrefl 1)⟩
      simp only [weak2, hTF, ↓reduceIte]; linarith
    · by_cases hh : h = some false
      · subst hh
        refine ⟨zero_le_one, le_rfl, fun _ => ?_, fun h => absurd h (lt_irrefl 1)⟩
        simp only [ent2Profit, ↓reduceIte]; linarith
      · refine ⟨by simp [hh], by simp [hh], fun h => by simp [hh] at h, fun _ => ?_⟩
        simp only [ent2Profit, hh, ↓reduceIte]; linarith
    · exact ⟨le_rfl, zero_le_one, fun h => absurd h (lt_irrefl 0), fun _ => by linarith⟩
    · unfold BayesRule; simp only [hTF, ↓reduceIte]; ring
    · unfold BayesRule; simp only [↓reduceIte]; ring
    · unfold BayesRule; simp only [hNF, ↓reduceIte]; ring
    · dsimp only
      split_ifs
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨hq0.le, hq1.le⟩
  · rw [not_le] at hcase
    set σ := G.q * G.c / ((1 - G.q) * G.a) with hσdef
    set μs := G.a / (G.a + G.c) with hμdef
    set es := 1 - G.f / (G.mon - G.duo) with hesdef
    have hqa : 0 < (1 - G.q) * G.a := mul_pos (by linarith) ha
    have hσ0 : 0 < σ := div_pos (mul_pos hq0 hc) hqa
    have hσ1 : σ < 1 := (div_lt_one hqa).2 hcase
    have hmd : 0 < G.mon - G.duo := by linarith
    have hfd : G.f / (G.mon - G.duo) < 1 := (div_lt_one hmd).2 hgain
    have hfd0 : 0 < G.f / (G.mon - G.duo) := div_pos hf hmd
    have hac : 0 < G.a + G.c := by linarith
    have hμs0 : 0 ≤ μs := (div_pos ha hac).le
    have hμs1 : μs ≤ 1 := (div_le_one hac).2 (by linarith)
    have hent2 : μs * (-G.c) + (1 - μs) * G.a = 0 := by
      rw [hμdef]; field_simp; ring
    have hw2 : es * G.duo + (1 - es) * G.mon = G.duo + G.f := by
      rw [hesdef]; field_simp; ring
    set e1v : ℝ := if 0 ≤ G.q * (-G.c) + (1 - G.q) * (σ * (-G.c) + (1 - σ) * G.a) then 1 else 0
      with he1v
    let P : TMProfile := ⟨e1v, σ, fun h => if h = some true then es else 1, fun _ => 0,
      fun h => if h = some true then μs else if h = some false then 0 else G.q⟩
    have pσ1 : P.σ1 = σ := rfl
    have pe1 : P.e1 = e1v := rfl
    have pe2T : P.e2 (some true) = es := rfl
    have pe2F : P.e2 (some false) = 1 := rfl
    have pe2N : P.e2 none = 1 := rfl
    have pσ2 : ∀ h, P.σ2 h = 0 := fun _ => rfl
    have pμT : P.μ (some true) = μs := rfl
    have pμF : P.μ (some false) = 0 := rfl
    have pμN : P.μ none = G.q := rfl
    refine ⟨P, ?_, ?_, fun h => ?_, fun h => ?_, ?_, ?_, ?_, fun h => ?_⟩
    · unfold ent1Profit
      rw [pe1, pσ1, he1v]
      split_ifs with hE
      · exact ⟨zero_le_one, le_rfl, fun _ => hE, fun h => absurd h (lt_irrefl 1)⟩
      · rw [not_le] at hE
        exact ⟨le_rfl, zero_le_one, fun h => absurd h (lt_irrefl 0), fun _ => hE.le⟩
    · have hv : G.duo - G.f + G.weak2 P (some true) = G.duo + G.duo := by
        simp only [weak2, pe2T, pσ2]; linarith
      have hv' : G.duo + G.weak2 P (some false) = G.duo + G.duo := by
        simp only [weak2, pe2F, pσ2]; ring
      rw [hv, hv']
      exact ⟨hσ0.le, hσ1.le, fun _ => le_rfl, fun _ => le_rfl⟩
    · cases h with
      | none =>
        unfold ent2Profit; rw [pe2N, pμN, pσ2]
        exact ⟨zero_le_one, le_rfl, fun _ => by nlinarith, fun h => absurd h (lt_irrefl 1)⟩
      | some b =>
        cases b
        · unfold ent2Profit; rw [pe2F, pμF, pσ2]
          exact ⟨zero_le_one, le_rfl, fun _ => by linarith, fun h => absurd h (lt_irrefl 1)⟩
        · have hp0 : G.ent2Profit P (some true) = 0 := by
            unfold ent2Profit; rw [pμT, pσ2]; linarith
          rw [pe2T, hp0]
          exact ⟨by linarith, by linarith, fun _ => le_rfl, fun _ => le_rfl⟩
    · rw [pσ2]
      exact ⟨le_rfl, zero_le_one, fun h => absurd h (lt_irrefl 0), fun _ => by linarith⟩
    · have hq' : 1 - G.q ≠ 0 := (sub_pos.2 hq1).ne'
      unfold BayesRule; rw [pμT, pσ1, hμdef, hσdef]; field_simp
    · unfold BayesRule; rw [pμF]; ring
    · unfold BayesRule; rw [pμN]; ring
    · cases h with
      | none => rw [pμN]; exact ⟨hq0.le, hq1.le⟩
      | some b =>
        cases b
        · rw [pμF]; exact ⟨le_rfl, zero_le_one⟩
        · rw [pμT]; exact ⟨hμs0, hμs1⟩

end TwoMarket

/-! ### §9.6, footnote 47: Selten's chain-store paradox -/

/-- **Model** (Tirole, §9.6, footnote 47, Selten 1978): the chain-store game under complete
information. A known (weak) incumbent faces `T` entrants in sequence; entrant `k` observes the
history of the previous markets (most recent first: `none` = no entry, `some true` = predation,
`some false` = acquiescence). Payoffs per market as in `TwoMarket`. -/
structure ChainStore where
  /-- The entrant's profit if the incumbent acquiesces. -/
  a : ℝ
  /-- The entrant's loss if the incumbent preys. -/
  c : ℝ
  /-- The incumbent's monopoly profit in a market. -/
  mon : ℝ
  /-- The incumbent's profit after entry and acquiescence. -/
  duo : ℝ
  /-- The incumbent's cost of preying. -/
  f : ℝ

namespace ChainStore

/-- The incumbent's payoff from the remaining `n` markets starting at history `h`, when entrants
use `ent` and the incumbent uses `pr` (both pure, history-dependent). -/
def incVal (G : ChainStore) (ent pr : List (Option Bool) → Bool) :
    ℕ → List (Option Bool) → ℝ
  | 0, _ => 0
  | n + 1, h =>
    if ent h then
      (if pr h then G.duo - G.f + incVal G ent pr n (some true :: h)
        else G.duo + incVal G ent pr n (some false :: h))
    else G.mon + incVal G ent pr n (none :: h)

/-- The incumbent's payoff from the node after entry at `h`, with `n` further markets. -/
def postVal (G : ChainStore) (ent pr : List (Option Bool) → Bool) (n : ℕ)
    (h : List (Option Bool)) : ℝ :=
  if pr h then G.duo - G.f + G.incVal ent pr n (some true :: h)
  else G.duo + G.incVal ent pr n (some false :: h)

/-- The payoff of the entrant at `h` from entering (`true`) or not. -/
def entPay (G : ChainStore) (pr : List (Option Bool) → Bool) (h : List (Option Bool))
    (enter : Bool) : ℝ :=
  if enter then (if pr h then -G.c else G.a) else 0

/-- **Subgame-perfect equilibrium** of the `T`-market chain-store game: in every subgame (at
every history `h` of length `< T`, both at the entrant's node and after entry) the incumbent's
strategy is a best response among all strategies, and each entrant's decision is optimal. -/
def IsSPE (G : ChainStore) (T : ℕ) (ent pr : List (Option Bool) → Bool) : Prop :=
  ∀ h : List (Option Bool), h.length < T →
    (∀ pr', G.incVal ent pr' (T - h.length) h ≤ G.incVal ent pr (T - h.length) h) ∧
    (∀ pr', G.postVal ent pr' (T - h.length - 1) h ≤ G.postVal ent pr (T - h.length - 1) h) ∧
    ∀ b, G.entPay pr h b ≤ G.entPay pr h (ent h)

variable {G : ChainStore}

/-- The incumbent's continuation payoff depends only on its strategy at longer histories. -/
theorem incVal_congr {ent pr pr' : List (Option Bool) → Bool} {k : ℕ}
    (hpr : ∀ h', k ≤ h'.length → pr h' = pr' h') :
    ∀ n h, k ≤ h.length → G.incVal ent pr n h = G.incVal ent pr' n h := by
  intro n
  induction n with
  | zero => intro h _; rfl
  | succ n ih =>
    intro h hk
    have hl : ∀ x : Option Bool, k ≤ (x :: h).length := fun x => by simp; omega
    simp only [incVal, hpr h hk, ih _ (hl _)]

/-- **Footnote 47** (Tirole, p. 376), Selten's chain-store paradox: under symmetric (complete)
information no predation occurs, however many markets `T` the incumbent faces. In every SPE of
the `T`-market game, after every history every entrant enters and the incumbent acquiesces. -/
theorem footnote_9_47 (ha : 0 < G.a) (hf : 0 < G.f) {T : ℕ} {ent pr : List (Option Bool) → Bool}
    (hspe : G.IsSPE T ent pr) (h : List (Option Bool)) (hh : h.length < T) :
    ent h = true ∧ pr h = false := by
  have key : ∀ n h, h.length + n = T →
      (0 < n → ent h = true ∧ pr h = false) ∧ G.incVal ent pr n h = n * G.duo := by
    intro n
    induction n with
    | zero => intro h _; exact ⟨fun h => absurd h (lt_irrefl 0), by simp [incVal]⟩
    | succ n ih =>
      intro h hT
      have ih' : ∀ x : Option Bool, G.incVal ent pr n (x :: h) = n * G.duo := fun x =>
        (ih (x :: h) (by simp; omega)).2
      obtain ⟨_, hpost, hent⟩ := hspe h (by omega)
      have e1 : T - h.length - 1 = n := by omega
      rw [e1] at hpost
      have hpr : pr h = false := by
        cases hp : pr h
        · rfl
        · exfalso
          have hd := hpost (Function.update pr h false)
          have hc : G.incVal ent (Function.update pr h false) n (some false :: h) =
              G.incVal ent pr n (some false :: h) := by
            refine (incVal_congr (k := h.length + 1) (fun h' hh' => ?_) n _ (by simp)).symm
            have : h' ≠ h := fun e => by rw [e] at hh'; omega
            rw [Function.update_of_ne this]
          simp only [postVal, Function.update_self, Bool.false_eq_true, ↓reduceIte, hp] at hd
          rw [hc, ih' (some false), ih' (some true)] at hd
          linarith
      have hen : ent h = true := by
        cases he : ent h
        · have := hent true
          rw [he] at this
          simp only [entPay, hpr, ↓reduceIte, Bool.false_eq_true] at this
          linarith
        · rfl
      refine ⟨fun _ => ⟨hen, hpr⟩, ?_⟩
      simp only [incVal, hen, hpr, ↓reduceIte, Bool.false_eq_true, ih' (some false)]
      push_cast; ring
  exact (key (T - h.length) h (by omega)).1 (by omega)

/-- With entrants always entering, the incumbent earns at most `duo` per market. -/
theorem incVal_le (hf : 0 ≤ G.f) (pr : List (Option Bool) → Bool) :
    ∀ n h, G.incVal (fun _ => true) pr n h ≤ n * G.duo := by
  intro n
  induction n with
  | zero => intro h; simp [incVal]
  | succ n ih =>
    intro h
    have h1 := ih (some true :: h)
    have h2 := ih (some false :: h)
    simp only [incVal, ↓reduceIte]
    push_cast
    split_ifs <;> linarith

/-- Always entering and always acquiescing gives the incumbent `duo` per market. -/
theorem incVal_acq : ∀ n h, G.incVal (fun _ => true) (fun _ => false) n h = n * G.duo := by
  intro n
  induction n with
  | zero => intro h; simp [incVal]
  | succ n ih =>
    intro h
    simp only [incVal, ↓reduceIte, Bool.false_eq_true, ih]
    push_cast; ring

/-- **Footnote 47** (Tirole, p. 376), existence: entry after every history and acquiescence
after every history form an SPE of the `T`-market chain-store game under complete information. -/
theorem footnote_9_47_exists (ha : 0 ≤ G.a) (hf : 0 ≤ G.f) (T : ℕ) :
    G.IsSPE T (fun _ => true) (fun _ => false) := by
  intro h _
  refine ⟨fun pr' => ?_, fun pr' => ?_, fun b => ?_⟩
  · rw [incVal_acq]; exact incVal_le hf pr' _ h
  · have h1 := incVal_le hf pr' (T - h.length - 1) (some true :: h)
    have h2 := incVal_le hf pr' (T - h.length - 1) (some false :: h)
    simp only [postVal, Bool.false_eq_true, ↓reduceIte, incVal_acq]
    split_ifs <;> linarith
  · cases b <;> simp [entPay, ha]

end ChainStore

end TIO.InformationStrategicBehavior

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The "long purse" story

Tirole, §9.7 (pp. 377-379), equations (9.16)-(9.18), footnotes 49-56, and §9.8 (p. 380).

* **Telser's argument** (p. 377). With complete information, a financially constrained firm
  that knows it will be preyed upon while it stays (a loss `ℓ > 0` per period) quits at once and
  does not pay an entry cost: `telserPayoff`, `claim_9_7_a`.
* **The entrepreneur-bank model** (p. 378). `DebtModel`: profit `Π̃` on `[Π̲, Π̄]` with a
  continuously differentiable cdf `F` and density `f = F'` (the values of `F` outside the support
  never enter). The entrepreneur's expected profit `U(D, r)` (`DebtModel.U`), the bank's `V(D, r)`
  of (9.16) (`DebtModel.V`); both are the expectations of the respective payoffs `max(Π̃ − x, 0)`
  and `x` / `Π̃ − B` with `x = D(1 + r)` (`claim_9_7_b`, `eq_9_16`). The key identity
  `U + V = EΠ̃ − B F(D(1 + r))` (`DebtModel.U_add_V`).
* **(9.17).** The assumption that the zero-profit condition defines a unique rate `r(D)` with
  `dr/dD > 0`, in the range where `1 − F − Bf > 0` (footnote 51): `ZeroProfitRate`, with the
  proved instance `uniformRate` (uniform profit on `[0, 1]`, `0 ≤ B < 1`, `1 + r₀ > 0`,
  `r(D) = 2(1 + r₀)/((1 − B) + √((1 − B)² − 2(1 + r₀)D)) − 1`), `eq_9_17`.
* **Footnote 51.** `r(D) > r₀` (`footnote_9_51_rate`, weak version `footnote_9_51_rate_le`);
  `∂V/∂r = D[1 − F − Bf]` (`footnote_9_51_deriv`); profit decreasing in `r` when `D(1 + r)` is
  close to `Π̄` (`footnote_9_51_decreasing`); no zero-profit rate may exist
  (`footnote_9_51_nonexistence`); `∂V/∂D = (1 + r)(1 − F − Bf)` (`footnote_9_51_derivD`) and the
  sign of `∂[V − (1 + r₀)D]/∂D` at a zero-profit point (`footnote_9_51_derivD_zero_profit`,
  `footnote_9_51_derivD_neg`); along `r(D)`, `d[D(1 + r(D))]/dD · (1 − F − Bf) = 1 + r₀`
  (`footnote_9_51_implicit`).
* **Investment.** `W` (`DebtModel.W`, `claim_9_7_c`); (9.18) (`eq_9_18`); `dW/dE = Bf(x)·dx/dD`
  `≥ 0`, strictly iff `Bf(x) > 0` (`claim_9_7_d`); debt and interest rate fall with equity
  (`claim_9_7_d_rate`); with `B = 0` the derivative is `0` (`claim_9_7_d_counterexample`).
* **Predation** (p. 379). `W` is monotone in equity, so predation that lowers equity is
  successful below a threshold (`claim_9_7_f`), and firm 1 preys iff its first-period loss is at
  most the discounted monopoly gain (`claim_9_7_f_worthwhile`). Footnote 53: once `W(E) < 0` the
  firm and the bank jointly gain by not going through with the project (`footnote_9_53`).

Departures (see the corrections file): Telser's informal argument is formalised with the
predator's preying strategy taken as given; `dW/dE > 0` needs `Bf > 0` (with `B = 0` the
derivative vanishes); the positivity of `dW/dE` follows from footnote 51's assumption
`1 − F − Bf > 0` and `1 + r₀ > 0`; "derivative negative if `B` is small" is proved at `B = 0`;
"close to `Π̄`" is quantified by bounds on `f`. The optimality of debt contracts (Diamond,
Gale-Hellwig, Townsend) is only cited and is OPEN.
-/

namespace TIO.InformationStrategicBehavior

/-! ### Telser's argument (p. 377) -/

/-- Payoff of a financially constrained firm that stays `s` periods while being preyed upon
(loss `ℓ` per period, discount factor `δ`) and then exits (Tirole, §9.7, p. 377). -/
def telserPayoff (ℓ δ : ℝ) (s : ℕ) : ℝ := -(ℓ * ∑ t ∈ Finset.range s, δ ^ t)

/-- **Claim** (Tirole, §9.7, p. 377; Telser 1966). A financially constrained firm that knows it
will be preyed upon (loss `ℓ > 0` per period) as long as it stays quits as early as possible:
staying `s` periods is strictly worse than exiting at once unless `s = 0`; and with an entry
cost `e ≥ 0` it (weakly) prefers not to enter, strictly if `e > 0` or `s ≥ 1`. Hence predation
does not occur in equilibrium. -/
theorem claim_9_7_a (ℓ δ e : ℝ) (hℓ : 0 < ℓ) (hδ : 0 < δ) (he : 0 ≤ e) (s : ℕ) :
    telserPayoff ℓ δ s ≤ telserPayoff ℓ δ 0 ∧
      (telserPayoff ℓ δ s = telserPayoff ℓ δ 0 ↔ s = 0) ∧
      -e + telserPayoff ℓ δ s ≤ 0 ∧ (-e + telserPayoff ℓ δ s = 0 ↔ e = 0 ∧ s = 0) := by
  have hsum : 0 ≤ ∑ t ∈ Finset.range s, δ ^ t :=
    Finset.sum_nonneg (fun t _ => (pow_pos hδ t).le)
  have hpos : s ≠ 0 → 0 < ∑ t ∈ Finset.range s, δ ^ t := by
    intro hs
    exact Finset.sum_pos (fun t _ => pow_pos hδ t) (Finset.nonempty_range_iff.mpr hs)
  have h0 : telserPayoff ℓ δ 0 = 0 := by simp [telserPayoff]
  have hle : telserPayoff ℓ δ s ≤ 0 := by
    unfold telserPayoff; nlinarith [mul_nonneg hℓ.le hsum]
  have hiff : telserPayoff ℓ δ s = 0 ↔ s = 0 := by
    constructor
    · intro h
      by_contra hs
      have := mul_pos hℓ (hpos hs)
      unfold telserPayoff at h; linarith
    · intro hs; subst hs; exact h0
  refine ⟨h0 ▸ hle, h0 ▸ hiff, by linarith, ?_⟩
  constructor
  · intro h
    have h1 : e = 0 := by linarith
    exact ⟨h1, hiff.mp (by linarith)⟩
  · rintro ⟨h1, h2⟩
    rw [h1, hiff.mpr h2]; ring

/-! ### The entrepreneur-bank debt model (p. 378) -/

/-- **Model** (Tirole, §9.7, p. 378). Random profit `Π̃ ∈ [Π̲, Π̄]` (`lo`, `hi`) with cdf `F`
and continuous density `f = F'`. Only the values of `F` on `[Π̲, Π̄]` enter the model; `F` is
given on all of `ℝ` as a differentiable function for convenience. -/
structure DebtModel where
  /-- Lowest profit `Π̲`. -/
  lo : ℝ
  /-- Highest profit `Π̄`. -/
  hi : ℝ
  /-- Cumulative distribution function on `[Π̲, Π̄]`. -/
  F : ℝ → ℝ
  /-- Density. -/
  f : ℝ → ℝ
  lo_lt_hi : lo < hi
  hasDeriv : ∀ x, HasDerivAt F (f x) x
  cont : Continuous f
  F_lo : F lo = 0
  F_hi : F hi = 1
  f_nonneg : ∀ x ∈ Set.Icc lo hi, 0 ≤ f x

namespace DebtModel

variable (M : DebtModel)

/-- The entrepreneur's expected profit `U(D, r) = ∫_{D(1+r)}^{Π̄} [Π̃ − D(1 + r)] f(Π̃) dΠ̃`
(Tirole, §9.7, p. 378). -/
noncomputable def U (D r : ℝ) : ℝ := ∫ t in D * (1 + r)..M.hi, (t - D * (1 + r)) * M.f t

/-- The bank's expected profit (9.16) (Tirole, §9.7, p. 378), with bankruptcy cost `B`:
`V(D, r) = (1 + r)D(1 − F(D(1 + r))) + ∫_{Π̲}^{D(1+r)} (Π̃ − B) f(Π̃) dΠ̃`. -/
noncomputable def V (B D r : ℝ) : ℝ :=
  (1 + r) * D * (1 - M.F (D * (1 + r))) + ∫ t in M.lo..D * (1 + r), (t - B) * M.f t

/-- Expected profit `EΠ̃ = ∫_{Π̲}^{Π̄} Π̃ f(Π̃) dΠ̃` (Tirole, §9.7, p. 378). -/
noncomputable def EProfit : ℝ := ∫ t in M.lo..M.hi, t * M.f t

/-- The entrepreneur's net benefit from the project (Tirole, §9.7, p. 378):
`W = ∫_{(K−E)(1+r)}^{Π̄} [Π̃ − (1 + r)(K − E)] f(Π̃) dΠ̃ − (1 + r₀)E`. -/
noncomputable def W (r0 K E r : ℝ) : ℝ :=
  (∫ t in (K - E) * (1 + r)..M.hi, (t - (1 + r) * (K - E)) * M.f t) - (1 + r0) * E

/-- `∫_a^b f = F(b) − F(a)`. -/
theorem integral_f (a b : ℝ) : ∫ t in a..b, M.f t = M.F b - M.F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => M.hasDeriv x)
    (M.cont.intervalIntegrable a b)

/-- `∫_a^b (t − c) f(t) dt = ∫_a^b t f(t) dt − c (F(b) − F(a))`. -/
theorem integral_sub_mul (a b c : ℝ) :
    ∫ t in a..b, (t - c) * M.f t = (∫ t in a..b, t * M.f t) - c * (M.F b - M.F a) := by
  have h : (fun t => (t - c) * M.f t) = fun t => t * M.f t - c * M.f t := by
    funext t; ring
  have i1 : IntervalIntegrable (fun t => t * M.f t) MeasureTheory.volume a b :=
    (continuous_id.mul M.cont).intervalIntegrable a b
  have i2 : IntervalIntegrable (fun t => c * M.f t) MeasureTheory.volume a b :=
    (continuous_const.mul M.cont).intervalIntegrable a b
  rw [h, intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul, integral_f]

/-- `∫_a^b (c − t) f(t) dt = c (F(b) − F(a)) − ∫_a^b t f(t) dt`. -/
theorem integral_const_sub_mul (a b c : ℝ) :
    ∫ t in a..b, (c - t) * M.f t = c * (M.F b - M.F a) - ∫ t in a..b, t * M.f t := by
  have h : (fun t => (c - t) * M.f t) = fun t => -((t - c) * M.f t) := by
    funext t; ring
  rw [h, intervalIntegral.integral_neg, integral_sub_mul]; ring

/-- The identity behind (9.18) (Tirole, §9.7, p. 378): `U(D, r) + V(D, r) = EΠ̃ − B F(D(1 + r))`.
-/
theorem U_add_V (B D r : ℝ) : M.U D r + M.V B D r = M.EProfit - B * M.F (D * (1 + r)) := by
  unfold U V EProfit
  have i1 : IntervalIntegrable (fun t => t * M.f t) MeasureTheory.volume M.lo (D * (1 + r)) :=
    (continuous_id.mul M.cont).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => t * M.f t) MeasureTheory.volume (D * (1 + r)) M.hi :=
    (continuous_id.mul M.cont).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    integral_sub_mul, integral_sub_mul, M.F_lo, M.F_hi]
  ring

/-- **Claim** (Tirole, §9.7, p. 378). The entrepreneur's expected profit `U(D, r)` is the
expectation of his payoff `max(Π̃ − D(1 + r), 0)` (he repays `D(1 + r)` if he can, and keeps
nothing when bankrupt), for `D(1 + r) ∈ [Π̲, Π̄]`. -/
theorem claim_9_7_b (D r : ℝ) (hx : D * (1 + r) ∈ Set.Icc M.lo M.hi) :
    M.U D r = ∫ t in M.lo..M.hi, max (t - D * (1 + r)) 0 * M.f t := by
  set x := D * (1 + r) with hxdef
  have hc : Continuous fun t => max (t - x) 0 * M.f t :=
    ((continuous_id.sub continuous_const).max continuous_const).mul M.cont
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable M.lo x)
    (hc.intervalIntegrable x M.hi)]
  have h1 : ∫ t in M.lo..x, max (t - x) 0 * M.f t = 0 := by
    have : Set.EqOn (fun t => max (t - x) 0 * M.f t) (fun _ => 0) (Set.uIcc M.lo x) := by
      intro t ht
      rw [Set.uIcc_of_le hx.1] at ht
      simp only
      rw [max_eq_right (by linarith [ht.2]), zero_mul]
    rw [intervalIntegral.integral_congr this, intervalIntegral.integral_zero]
  have h2 : ∫ t in x..M.hi, max (t - x) 0 * M.f t = ∫ t in x..M.hi, (t - x) * M.f t := by
    refine intervalIntegral.integral_congr ?_
    intro t ht
    rw [Set.uIcc_of_le hx.2] at ht
    simp only
    rw [max_eq_left (by linarith [ht.1])]
  rw [h1, h2, zero_add]
  rfl

/-- **Equation (9.16)** (Tirole, §9.7, p. 378). The bank's expected profit `V(D, r)` is the
expectation of its payoff: `D(1 + r)` when `Π̃ ≥ D(1 + r)` and `Π̃ − B` (it has priority in
bankruptcy and bears the bankruptcy cost `B`) when `Π̃ < D(1 + r)`, for `D(1 + r) ∈ [Π̲, Π̄]`. -/
theorem eq_9_16 (B D r : ℝ) (hx : D * (1 + r) ∈ Set.Icc M.lo M.hi) :
    M.V B D r = ∫ t in M.lo..M.hi,
      (if t < D * (1 + r) then t - B else D * (1 + r)) * M.f t := by
  set x := D * (1 + r) with hxdef
  set g := fun t => (if t < x then t - B else x) * M.f t with hg
  have hc1 : Continuous fun t => (t - B) * M.f t := (continuous_id.sub continuous_const).mul M.cont
  have hc2 : Continuous fun t => x * M.f t := continuous_const.mul M.cont
  have e1 : Set.EqOn g (fun t => (t - B) * M.f t) (Set.uIoo M.lo x) := by
    intro t ht
    rw [Set.uIoo_of_le hx.1] at ht
    simp only [hg]
    simp only [ht.2, ↓reduceIte]
  have e2 : Set.EqOn g (fun t => x * M.f t) (Set.uIoo x M.hi) := by
    intro t ht
    rw [Set.uIoo_of_le hx.2] at ht
    simp only [hg]
    simp only [not_lt.mpr ht.1.le, ↓reduceIte]
  have i1 : IntervalIntegrable g MeasureTheory.volume M.lo x :=
    (hc1.intervalIntegrable M.lo x).congr_uIoo (fun t ht => (e1 ht).symm)
  have i2 : IntervalIntegrable g MeasureTheory.volume x M.hi :=
    (hc2.intervalIntegrable x M.hi).congr_uIoo (fun t ht => (e2 ht).symm)
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_congr_uIoo e1, intervalIntegral.integral_congr_uIoo e2,
    intervalIntegral.integral_const_mul, integral_f, M.F_hi]
  unfold V
  rw [← hxdef]
  ring

/-- `V(D, r) = (1 + r)D − ∫_{Π̲}^{D(1+r)} [D(1 + r) + B − Π̃] f(Π̃) dΠ̃`. -/
theorem V_eq_sub (B D r : ℝ) :
    M.V B D r = (1 + r) * D - ∫ t in M.lo..D * (1 + r), (D * (1 + r) + B - t) * M.f t := by
  unfold V
  rw [integral_sub_mul, integral_const_sub_mul, M.F_lo]
  ring

/-- **Footnote 51** (Tirole, p. 378), weak form: with `B ≥ 0` and `D(1 + r) ∈ [Π̲, Π̄]` the
bank earns at most `(1 + r)D`, so a zero-profit rate satisfies `r ≥ r₀` (for `D > 0`). -/
theorem footnote_9_51_rate_le (B D r r0 : ℝ) (hB : 0 ≤ B) (hD : 0 < D)
    (hx : D * (1 + r) ∈ Set.Icc M.lo M.hi) (hzero : M.V B D r = (1 + r0) * D) : r0 ≤ r := by
  have hint : 0 ≤ ∫ t in M.lo..D * (1 + r), (D * (1 + r) + B - t) * M.f t := by
    refine intervalIntegral.integral_nonneg hx.1 (fun t ht => ?_)
    exact mul_nonneg (by linarith [ht.2]) (M.f_nonneg t ⟨ht.1, ht.2.trans hx.2⟩)
  rw [V_eq_sub] at hzero
  have : (1 + r0) * D ≤ (1 + r) * D := by linarith
  linarith [le_of_mul_le_mul_right this hD]

/-- **Footnote 51** (Tirole, p. 378). The zero-profit rate of (9.17) exceeds `r₀`: the bank gets
`r` when `Π̃` is high and less than `r` in bankruptcy. Precisely: if `D > 0`, `B > 0`,
`D(1 + r) ∈ [Π̲, Π̄]` and bankruptcy has positive probability `F(D(1 + r)) > 0`, then
`V(D, r) = (1 + r₀)D` implies `r > r₀`. -/
theorem footnote_9_51_rate (B D r r0 : ℝ) (hB : 0 < B) (hD : 0 < D)
    (hx : D * (1 + r) ∈ Set.Icc M.lo M.hi) (hF : 0 < M.F (D * (1 + r)))
    (hzero : M.V B D r = (1 + r0) * D) : r0 < r := by
  have hmono : ∫ t in M.lo..D * (1 + r), B * M.f t ≤
      ∫ t in M.lo..D * (1 + r), (D * (1 + r) + B - t) * M.f t := by
    refine intervalIntegral.integral_mono_on hx.1
      ((continuous_const.mul M.cont).intervalIntegrable _ _)
      (((continuous_const.sub continuous_id).mul M.cont).intervalIntegrable _ _) ?_
    intro t ht
    exact mul_le_mul_of_nonneg_right (by linarith [ht.2])
      (M.f_nonneg t ⟨ht.1, ht.2.trans hx.2⟩)
  rw [intervalIntegral.integral_const_mul, integral_f, M.F_lo, sub_zero] at hmono
  rw [V_eq_sub] at hzero
  have : (1 + r0) * D < (1 + r) * D := by nlinarith [mul_pos hB hF]
  linarith [lt_of_mul_lt_mul_right this hD.le]

/-- **Footnote 51** (Tirole, p. 378). The derivative of `V` with respect to `r` is
`D[1 − F(D(1 + r)) − B f(D(1 + r))]`, proportional to `1 − F − Bf`. -/
theorem footnote_9_51_deriv (B D r : ℝ) :
    HasDerivAt (fun s => M.V B D s)
      (D * (1 - M.F (D * (1 + r)) - B * M.f (D * (1 + r)))) r := by
  have hx : HasDerivAt (fun s : ℝ => D * (1 + s)) D r := by
    simpa using ((hasDerivAt_id r).const_add 1).const_mul D
  have hA : HasDerivAt (fun s : ℝ => (1 + s) * D) D r := by
    simpa using ((hasDerivAt_id r).const_add 1).mul_const D
  have hF := (M.hasDeriv (D * (1 + r))).comp r hx
  have hg : Continuous fun t => (t - B) * M.f t := (continuous_id.sub continuous_const).mul M.cont
  have hI := (hg.integral_hasStrictDerivAt M.lo (D * (1 + r))).hasDerivAt.comp r hx
  have h := (hA.mul ((hasDerivAt_const r (1 : ℝ)).sub hF)).add hI
  refine h.congr_deriv ?_
  simp only [Pi.sub_apply, Function.comp_apply]
  ring

/-- **Footnote 51** (Tirole, p. 378): `∂V/∂D = (1 + r)[1 − F(D(1 + r)) − B f(D(1 + r))]`. -/
theorem footnote_9_51_derivD (B D r : ℝ) :
    HasDerivAt (fun E => M.V B E r)
      ((1 + r) * (1 - M.F (D * (1 + r)) - B * M.f (D * (1 + r)))) D := by
  have hx : HasDerivAt (fun E : ℝ => E * (1 + r)) (1 + r) D := by
    simpa using (hasDerivAt_id D).mul_const (1 + r)
  have hA : HasDerivAt (fun E : ℝ => (1 + r) * E) (1 + r) D := by
    simpa using (hasDerivAt_id D).const_mul (1 + r)
  have hF := (M.hasDeriv (D * (1 + r))).comp D hx
  have hg : Continuous fun t => (t - B) * M.f t := (continuous_id.sub continuous_const).mul M.cont
  have hI := (hg.integral_hasStrictDerivAt M.lo (D * (1 + r))).hasDerivAt.comp D hx
  have h := (hA.mul ((hasDerivAt_const D (1 : ℝ)).sub hF)).add hI
  refine h.congr_deriv ?_
  simp only [Pi.sub_apply, Function.comp_apply]
  ring

/-- **Footnote 51** (Tirole, p. 378). At a zero-profit point `V(D, r) = (1 + r₀)D` with `D ≠ 0`,
the derivative of `V(D, r) − (1 + r₀)D` with respect to `D` equals
`−[x B f(x) + ∫_{Π̲}^{x} (Π̃ − B) f(Π̃) dΠ̃]/D`, `x = D(1 + r)`. -/
theorem footnote_9_51_derivD_zero_profit (B D r r0 : ℝ) (hD : D ≠ 0)
    (hzero : M.V B D r = (1 + r0) * D) :
    (1 + r) * (1 - M.F (D * (1 + r)) - B * M.f (D * (1 + r))) - (1 + r0) =
      -(D * (1 + r) * B * M.f (D * (1 + r)) +
        ∫ t in M.lo..D * (1 + r), (t - B) * M.f t) / D := by
  unfold V at hzero
  have h1 : 1 + r0 = ((1 + r) * D * (1 - M.F (D * (1 + r))) +
      ∫ t in M.lo..D * (1 + r), (t - B) * M.f t) / D := by
    rw [hzero]; field_simp
  rw [h1]
  field_simp
  ring

/-- **Footnote 51** (Tirole, p. 378). "The derivative of `V(D, r) − (1 + r₀)D` with respect to
`D` is negative if, e.g., `B` is small": at `B = 0`, with `Π̲ > 0`, `D > 0`,
`D(1 + r) ∈ [Π̲, Π̄]` and `F(D(1 + r)) > 0`, the derivative at a zero-profit point is negative.
-/
theorem footnote_9_51_derivD_neg (D r r0 : ℝ) (hlo : 0 < M.lo) (hD : 0 < D)
    (hx : D * (1 + r) ∈ Set.Icc M.lo M.hi) (hF : 0 < M.F (D * (1 + r)))
    (hzero : M.V 0 D r = (1 + r0) * D) :
    (1 + r) * (1 - M.F (D * (1 + r)) - 0 * M.f (D * (1 + r))) - (1 + r0) < 0 := by
  rw [M.footnote_9_51_derivD_zero_profit 0 D r r0 hD.ne' hzero]
  have hmono : ∫ t in M.lo..D * (1 + r), M.lo * M.f t ≤
      ∫ t in M.lo..D * (1 + r), (t - 0) * M.f t := by
    refine intervalIntegral.integral_mono_on hx.1
      ((continuous_const.mul M.cont).intervalIntegrable _ _)
      (((continuous_id.sub continuous_const).mul M.cont).intervalIntegrable _ _) ?_
    intro t ht
    exact mul_le_mul_of_nonneg_right (by linarith [ht.1])
      (M.f_nonneg t ⟨ht.1, ht.2.trans hx.2⟩)
  rw [intervalIntegral.integral_const_mul, integral_f, M.F_lo, sub_zero] at hmono
  have hpos : 0 < D * (1 + r) * 0 * M.f (D * (1 + r)) +
      ∫ t in M.lo..D * (1 + r), (t - 0) * M.f t := by
    nlinarith [mul_pos hlo hF]
  rw [neg_div]
  exact neg_neg_of_pos (div_pos hpos hD)

/-- **Footnote 51** (Tirole, p. 378). "If the sum to be reimbursed, `D(1 + r)`, is close to the
maximum profit `Π̄`, the profit decreases with `r` (assuming that `f` is bounded away from
zero)". Precisely: if `D > 0`, `B > 0`, `x = D(1 + r) ∈ [Π̲, Π̄]`, `f(x) ≥ m > 0`, `f ≤ M̄` on
`[x, Π̄]` and `M̄(Π̄ − x) < Bm`, then `∂V/∂r < 0`. -/
theorem footnote_9_51_decreasing (B D r m Mf : ℝ) (hB : 0 < B) (hD : 0 < D)
    (hx : D * (1 + r) ∈ Set.Icc M.lo M.hi) (hm : m ≤ M.f (D * (1 + r)))
    (hMf : ∀ t ∈ Set.Icc (D * (1 + r)) M.hi, M.f t ≤ Mf)
    (hclose : Mf * (M.hi - D * (1 + r)) < B * m) :
    D * (1 - M.F (D * (1 + r)) - B * M.f (D * (1 + r))) < 0 := by
  have hmono : ∫ t in D * (1 + r)..M.hi, M.f t ≤ ∫ t in D * (1 + r)..M.hi, Mf :=
    intervalIntegral.integral_mono_on hx.2 (M.cont.intervalIntegrable _ _)
      intervalIntegrable_const hMf
  rw [integral_f, intervalIntegral.integral_const, smul_eq_mul, M.F_hi] at hmono
  have : 1 - M.F (D * (1 + r)) - B * M.f (D * (1 + r)) < 0 := by
    nlinarith [mul_le_mul_of_nonneg_left hm hB.le]
  exact mul_neg_of_pos_of_neg hD this

/-- **Claim** (Tirole, §9.7, p. 378). The entrepreneur invests only if his expected profit
`U(K − E, r)` covers the opportunity cost `(1 + r₀)E` of his equity, i.e. iff `W ≥ 0`, where `W`
is the printed integral expression (which equals `U(K − E, r) − (1 + r₀)E`). -/
theorem claim_9_7_c (r0 K E r : ℝ) :
    M.W r0 K E r = M.U (K - E) r - (1 + r0) * E ∧
      (0 ≤ M.W r0 K E r ↔ (1 + r0) * E ≤ M.U (K - E) r) := by
  have h : M.W r0 K E r = M.U (K - E) r - (1 + r0) * E := by
    unfold W U
    congr 1
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    ring
  refine ⟨h, ?_⟩
  rw [h]
  constructor <;> intro h' <;> linarith

/-- **Equation (9.18)** (Tirole, §9.7, p. 378). Under the bank's zero-profit condition (9.17)
`V(K − E, r) = (1 + r₀)(K − E)`, `W = [EΠ̃ − (1 + r₀)K] − [B F((1 + r)(K − E))]`: the project's
net value in a perfect financial world minus the expected bankruptcy cost. -/
theorem eq_9_18 (B r0 K E r : ℝ) (hzero : M.V B (K - E) r = (1 + r0) * (K - E)) :
    M.W r0 K E r = (M.EProfit - (1 + r0) * K) - B * M.F ((1 + r) * (K - E)) := by
  rw [(M.claim_9_7_c r0 K E r).1]
  have h := M.U_add_V B (K - E) r
  rw [mul_comm (K - E)] at h
  linarith

/-- **Footnote 53** (Tirole, p. 379). For any loan terms `(D, r)` with `D = K − E`, the joint
surplus of the entrepreneur and the bank from going through with the project is
`U + V − (1 + r₀)K = EΠ̃ − (1 + r₀)K − B F(D(1 + r))`; at the zero-profit terms it equals `W(E)`,
so when `W(E) < 0` (after predation) the two gain by renegotiating and not investing (joint
surplus `0`): a long-term contract to finance the project whatever `E` is not credible. -/
theorem footnote_9_53 (B r0 K E r : ℝ) (hzero : M.V B (K - E) r = (1 + r0) * (K - E)) :
    M.U (K - E) r + M.V B (K - E) r - (1 + r0) * K = M.W r0 K E r ∧
      (M.W r0 K E r < 0 → M.U (K - E) r + M.V B (K - E) r - (1 + r0) * K < 0) := by
  have h : M.U (K - E) r + M.V B (K - E) r - (1 + r0) * K = M.W r0 K E r := by
    rw [M.eq_9_18 B r0 K E r hzero, M.U_add_V, mul_comm (K - E)]
    ring
  exact ⟨h, fun hW => h ▸ hW⟩

end DebtModel

/-! ### The zero-profit rate `r(D)` of (9.17) -/

/-- **Assumption** of (9.17) (Tirole, §9.7, p. 378, with footnote 51). For debt levels
`D ∈ (d₀, d₁)` (with `d₀ ≥ 0`), `r(D)` solves the zero-profit condition `V(D, r) = (1 + r₀)D`,
with `D(1 + r(D)) ∈ [Π̲, Π̄]` in the relevant range `1 − F − Bf > 0`, uniquely among rates in that
range; `r` is differentiable with `dr/dD > 0`. -/
structure ZeroProfitRate (M : DebtModel) (B r0 d₀ d₁ : ℝ) where
  /-- The rate of interest `r(D)`. -/
  r : ℝ → ℝ
  /-- Its derivative `dr/dD`. -/
  r' : ℝ → ℝ
  d₀_nonneg : 0 ≤ d₀
  zeroProfit : ∀ D ∈ Set.Ioo d₀ d₁, M.V B D (r D) = (1 + r0) * D
  inRange : ∀ D ∈ Set.Ioo d₀ d₁, D * (1 + r D) ∈ Set.Icc M.lo M.hi
  relevant : ∀ D ∈ Set.Ioo d₀ d₁, 0 < 1 - M.F (D * (1 + r D)) - B * M.f (D * (1 + r D))
  unique : ∀ D ∈ Set.Ioo d₀ d₁, ∀ s, D * (1 + s) ∈ Set.Icc M.lo M.hi →
    0 < 1 - M.F (D * (1 + s)) - B * M.f (D * (1 + s)) → M.V B D s = (1 + r0) * D → s = r D
  hasDeriv : ∀ D ∈ Set.Ioo d₀ d₁, HasDerivAt r (r' D) D
  r'_pos : ∀ D ∈ Set.Ioo d₀ d₁, 0 < r' D

namespace ZeroProfitRate

variable {M : DebtModel} {B r0 d₀ d₁ : ℝ} (R : ZeroProfitRate M B r0 d₀ d₁)

/-- The amount to be reimbursed `x(D) = D(1 + r(D))` has derivative `(1 + r(D)) + D r'(D)`. -/
theorem hasDerivAt_repay (D : ℝ) (hD : D ∈ Set.Ioo d₀ d₁) :
    HasDerivAt (fun E => E * (1 + R.r E)) ((1 + R.r D) + D * R.r' D) D := by
  have h := (hasDerivAt_id D).mul ((R.hasDeriv D hD).const_add 1)
  refine h.congr_deriv ?_
  simp

end ZeroProfitRate

open ZeroProfitRate

/-- **Footnote 51** (Tirole, p. 378). Along the zero-profit rate `r(D)`, differentiating (9.17)
gives `[(1 + r(D)) + D r'(D)]·[1 − F(x) − B f(x)] = 1 + r₀`, `x = D(1 + r(D))`; in the relevant
range the amount to be reimbursed therefore increases with `D` when `1 + r₀ > 0`. -/
theorem footnote_9_51_implicit {M : DebtModel} {B r0 d₀ d₁ : ℝ}
    (R : ZeroProfitRate M B r0 d₀ d₁) (D : ℝ) (hD : D ∈ Set.Ioo d₀ d₁) :
    ((1 + R.r D) + D * R.r' D) *
      (1 - M.F (D * (1 + R.r D)) - B * M.f (D * (1 + R.r D))) = 1 + r0 := by
  have hx := R.hasDerivAt_repay D hD
  have hA : HasDerivAt (fun E => (1 + R.r E) * E) (R.r' D * D + (1 + R.r D)) D := by
    have h := ((R.hasDeriv D hD).const_add 1).mul (hasDerivAt_id D)
    refine h.congr_deriv ?_
    simp
  have hF := (M.hasDeriv (D * (1 + R.r D))).comp D hx
  have hg : Continuous fun t => (t - B) * M.f t := (continuous_id.sub continuous_const).mul M.cont
  have hI := (hg.integral_hasStrictDerivAt M.lo (D * (1 + R.r D))).hasDerivAt.comp D hx
  have hG := (hA.mul ((hasDerivAt_const D (1 : ℝ)).sub hF)).add hI
  have hlin : HasDerivAt (fun E => (1 + r0) * E) (1 + r0) D := by
    simpa using (hasDerivAt_id D).const_mul (1 + r0)
  have heq : (fun E => (1 + R.r E) * E * ((fun _ => (1 : ℝ)) E - (M.F ∘ fun E => E * (1 + R.r E)) E)
      + ((fun u => ∫ t in M.lo..u, (t - B) * M.f t) ∘ fun E => E * (1 + R.r E)) E)
      =ᶠ[nhds D] fun E => (1 + r0) * E := by
    filter_upwards [Ioo_mem_nhds hD.1 hD.2] with E hE
    have := R.zeroProfit E hE
    unfold DebtModel.V at this
    simpa only [Function.comp_apply] using this
  have := hG.unique (hlin.congr_of_eventuallyEq heq)
  rw [← this]
  simp only [Pi.sub_apply, Function.comp_apply]
  ring

/-- The amount to be reimbursed increases with debt along `r(D)`: `d[D(1 + r(D))]/dD > 0`
(from footnote 51's assumption `1 − F − Bf > 0` and `1 + r₀ > 0`). -/
theorem repay_deriv_pos {M : DebtModel} {B r0 d₀ d₁ : ℝ} (R : ZeroProfitRate M B r0 d₀ d₁)
    (hr0 : 0 < 1 + r0) (D : ℝ) (hD : D ∈ Set.Ioo d₀ d₁) : 0 < (1 + R.r D) + D * R.r' D := by
  have h := footnote_9_51_implicit R D hD
  have hrel := R.relevant D hD
  by_contra hneg
  rw [not_lt] at hneg
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg hrel.le]

/-- The entrepreneur's net benefit as a function of his equity, at the zero-profit rate
`r(K − E)` (Tirole, §9.7, p. 378). -/
noncomputable def ZeroProfitRate.Wfun {M : DebtModel} {B r0 d₀ d₁ : ℝ}
    (R : ZeroProfitRate M B r0 d₀ d₁) (K E : ℝ) : ℝ :=
  M.W r0 K E (R.r (K - E))

/-- `W` along the zero-profit rate, written with (9.18) near any admissible equity level. -/
theorem wfun_eventually {M : DebtModel} {B r0 d₀ d₁ : ℝ} (R : ZeroProfitRate M B r0 d₀ d₁)
    (K E : ℝ) (hE : K - E ∈ Set.Ioo d₀ d₁) :
    (fun E' => R.Wfun K E') =ᶠ[nhds E] fun E' =>
      (M.EProfit - (1 + r0) * K) - B * M.F ((K - E') * (1 + R.r (K - E'))) := by
  have hopen : Set.Ioo (K - d₁) (K - d₀) ∈ nhds E :=
    Ioo_mem_nhds (by linarith [hE.2]) (by linarith [hE.1])
  filter_upwards [hopen] with E' hE'
  have hD : K - E' ∈ Set.Ioo d₀ d₁ := ⟨by linarith [hE'.2], by linarith [hE'.1]⟩
  unfold ZeroProfitRate.Wfun
  rw [M.eq_9_18 B r0 K E' _ (R.zeroProfit _ hD), mul_comm (1 + R.r (K - E'))]

/-- **Claim** (Tirole, §9.7, p. 378). Higher equity makes the project more attractive: at the
zero-profit rate, `dW/dE = B f(x)·[(1 + r(D)) + D r'(D)]` with `D = K − E`, `x = D(1 + r(D))`.
With `B ≥ 0` and `1 + r₀ > 0` this is `≥ 0`, and `> 0` iff `B f(x) > 0`. -/
theorem claim_9_7_d {M : DebtModel} {B r0 d₀ d₁ : ℝ} (R : ZeroProfitRate M B r0 d₀ d₁)
    (hB : 0 ≤ B) (hr0 : 0 < 1 + r0) (K E : ℝ) (hE : K - E ∈ Set.Ioo d₀ d₁) :
    HasDerivAt (fun E' => R.Wfun K E')
      (B * M.f ((K - E) * (1 + R.r (K - E))) * ((1 + R.r (K - E)) + (K - E) * R.r' (K - E)))
      E ∧
    0 ≤ B * M.f ((K - E) * (1 + R.r (K - E))) * ((1 + R.r (K - E)) + (K - E) * R.r' (K - E)) ∧
    (0 < B * M.f ((K - E) * (1 + R.r (K - E))) * ((1 + R.r (K - E)) + (K - E) * R.r' (K - E))
      ↔ 0 < B * M.f ((K - E) * (1 + R.r (K - E)))) := by
  have hz : HasDerivAt (fun E' : ℝ => K - E') (-1) E := by
    simpa using (hasDerivAt_id E).const_sub K
  have hx := (R.hasDerivAt_repay (K - E) hE).comp E hz
  have hF := (M.hasDeriv ((K - E) * (1 + R.r (K - E)))).comp E hx
  have h := (hasDerivAt_const E (M.EProfit - (1 + r0) * K)).sub (hF.const_mul B)
  have hd : HasDerivAt (fun E' => R.Wfun K E')
      (B * M.f ((K - E) * (1 + R.r (K - E))) * ((1 + R.r (K - E)) + (K - E) * R.r' (K - E)))
      E := (h.congr_of_eventuallyEq (wfun_eventually R K E hE)).congr_deriv (by ring)
  have hy := repay_deriv_pos R hr0 (K - E) hE
  have hf := M.f_nonneg _ (R.inRange (K - E) hE)
  refine ⟨hd, mul_nonneg (mul_nonneg hB hf) hy.le, ?_⟩
  exact mul_pos_iff_of_pos_right hy

/-- **Claim** (Tirole, §9.7, p. 378). "A higher equity lowers debt `(K − E)` as well as the rate
of interest": `r` is strictly increasing on the debt range (from `dr/dD > 0`), so the rate
`r(K − E)` strictly decreases with `E`. -/
theorem claim_9_7_d_rate {M : DebtModel} {B r0 d₀ d₁ : ℝ} (R : ZeroProfitRate M B r0 d₀ d₁) :
    StrictMonoOn R.r (Set.Ioo d₀ d₁) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo d₀ d₁)
    (fun D hD => (R.hasDeriv D hD).continuousAt.continuousWithinAt) ?_
  intro D hD
  rw [interior_Ioo] at hD
  rw [(R.hasDeriv D hD).deriv]
  exact R.r'_pos D hD

/-- **Claim** (Tirole, §9.7, p. 379). `W` is monotone in equity on the admissible range, so
predation that lowers firm 2's equity from `E₁` to `E₂ ≤ E₁` lowers `W`, and the region where
predation succeeds (`W < 0`: firm 2 does not continue) is a lower set of equity levels: if
`W(E₁) < 0` then `W(E₂) < 0`. -/
theorem claim_9_7_f {M : DebtModel} {B r0 d₀ d₁ : ℝ} (R : ZeroProfitRate M B r0 d₀ d₁)
    (hB : 0 ≤ B) (hr0 : 0 < 1 + r0) (K E₁ E₂ : ℝ) (h₁ : K - E₁ ∈ Set.Ioo d₀ d₁)
    (h₂ : K - E₂ ∈ Set.Ioo d₀ d₁) (h12 : E₂ ≤ E₁) :
    R.Wfun K E₂ ≤ R.Wfun K E₁ ∧ (R.Wfun K E₁ < 0 → R.Wfun K E₂ < 0) := by
  have hmono : MonotoneOn (fun E => R.Wfun K E) (Set.Ioo (K - d₁) (K - d₀)) := by
    have hd : ∀ E ∈ Set.Ioo (K - d₁) (K - d₀), K - E ∈ Set.Ioo d₀ d₁ :=
      fun E hE => ⟨by linarith [hE.2], by linarith [hE.1]⟩
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      (fun E hE => (claim_9_7_d R hB hr0 K E (hd E hE)).1.continuousAt.continuousWithinAt)
      (fun E hE => ?_) (fun E hE => ?_)
    · rw [interior_Ioo] at hE
      exact (claim_9_7_d R hB hr0 K E (hd E hE)).1.differentiableAt.differentiableWithinAt
    · rw [interior_Ioo] at hE
      rw [(claim_9_7_d R hB hr0 K E (hd E hE)).1.deriv]
      exact (claim_9_7_d R hB hr0 K E (hd E hE)).2.1
  have hle : R.Wfun K E₂ ≤ R.Wfun K E₁ :=
    hmono ⟨by linarith [h₂.2], by linarith [h₂.1]⟩ ⟨by linarith [h₁.2], by linarith [h₁.1]⟩ h12
  exact ⟨hle, fun h => lt_of_le_of_lt hle h⟩

/-- **Claim** (Tirole, §9.7, p. 379). If preying in period 1 drives firm 2 out (its `W` falls
below zero) while accommodation keeps it in, predation is worthwhile to firm 1 iff the
first-period profit loss `π₁ᵃ − π₁ᵖ` is offset by the discounted second-period gain from
becoming a monopolist `δ(πᵐ − πᵈ)`. -/
theorem claim_9_7_f_worthwhile (profAcc profPrey δ profMono profDuo : ℝ) :
    profAcc + δ * profDuo ≤ profPrey + δ * profMono ↔
      profAcc - profPrey ≤ δ * (profMono - profDuo) := by
  constructor <;> intro h <;> linarith

/-! ### The uniform instance -/

/-- Profit uniform on `[0, 1]`: `F(x) = x`, `f = 1` (Tirole, §9.7, instance). -/
noncomputable def uniformDebtModel : DebtModel where
  lo := 0
  hi := 1
  F := id
  f := fun _ => 1
  lo_lt_hi := zero_lt_one
  hasDeriv := fun x => hasDerivAt_id x
  cont := continuous_const
  F_lo := rfl
  F_hi := rfl
  f_nonneg := fun _ _ => zero_le_one

/-- In the uniform instance, `V(D, r) = (1 − B)x − x²/2` with `x = D(1 + r)`. -/
theorem uniform_V (B D r : ℝ) :
    uniformDebtModel.V B D r = (1 - B) * (D * (1 + r)) - (D * (1 + r)) ^ 2 / 2 := by
  unfold DebtModel.V
  rw [DebtModel.integral_sub_mul]
  have h : (∫ t in uniformDebtModel.lo..D * (1 + r), t * uniformDebtModel.f t) =
      ∫ t in (0 : ℝ)..D * (1 + r), t := by
    simp [uniformDebtModel]
  rw [h, integral_id]
  simp only [uniformDebtModel, id]
  ring

/-- The explicit zero-profit rate in the uniform instance (`c = 1 − B`, `a = 1 + r₀`):
`r(D) = 2a/(c + √(c² − 2aD)) − 1`. -/
noncomputable def uniformRateFn (B r0 : ℝ) (D : ℝ) : ℝ :=
  2 * (1 + r0) * (1 - B + √((1 - B) ^ 2 - 2 * (1 + r0) * D))⁻¹ - 1

/-- Its derivative `2a²/(s(c + s)²)`, `s = √(c² − 2aD)`. -/
noncomputable def uniformRateDeriv (B r0 : ℝ) (D : ℝ) : ℝ :=
  2 * (1 + r0) ^ 2 /
    (√((1 - B) ^ 2 - 2 * (1 + r0) * D) * (1 - B + √((1 - B) ^ 2 - 2 * (1 + r0) * D)) ^ 2)

/-- In the uniform instance, `D(1 + r(D)) = c − √(c² − 2aD)`. -/
theorem uniform_repay (B r0 D : ℝ) (hB1 : B < 1) (ha : 0 < 1 + r0)
    (hD1 : D < (1 - B) ^ 2 / (2 * (1 + r0))) :
    D * (1 + uniformRateFn B r0 D) = 1 - B - √((1 - B) ^ 2 - 2 * (1 + r0) * D) := by
  have hc : 0 < 1 - B := by linarith
  have hin : 0 ≤ (1 - B) ^ 2 - 2 * (1 + r0) * D := by
    rw [lt_div_iff₀ (by positivity)] at hD1; linarith
  have hs := Real.sq_sqrt hin
  have hspos := Real.sqrt_nonneg ((1 - B) ^ 2 - 2 * (1 + r0) * D)
  have hden : 0 < 1 - B + √((1 - B) ^ 2 - 2 * (1 + r0) * D) := by linarith
  unfold uniformRateFn
  set s := √((1 - B) ^ 2 - 2 * (1 + r0) * D)
  have hprod : (1 - B - s) * (1 - B + s) = 2 * (1 + r0) * D := by nlinarith
  calc D * (1 + (2 * (1 + r0) * (1 - B + s)⁻¹ - 1))
      = (2 * (1 + r0) * D) * (1 - B + s)⁻¹ := by ring
    _ = (1 - B - s) * (1 - B + s) * (1 - B + s)⁻¹ := by rw [hprod]
    _ = 1 - B - s := by field_simp

/-- **Instance** of the assumption of (9.17) (Tirole, §9.7, p. 378): profit uniform on `[0, 1]`,
`0 ≤ B < 1`, `1 + r₀ > 0`, debt `D ∈ (0, (1 − B)²/(2(1 + r₀)))`. -/
noncomputable def uniformRate (B r0 : ℝ) (hB0 : 0 ≤ B) (hB1 : B < 1) (ha : 0 < 1 + r0) :
    ZeroProfitRate uniformDebtModel B r0 0 ((1 - B) ^ 2 / (2 * (1 + r0))) where
  r := uniformRateFn B r0
  r' := uniformRateDeriv B r0
  d₀_nonneg := le_rfl
  zeroProfit := by
    intro D hD
    have hc : 0 < 1 - B := by linarith
    have hin : 0 ≤ (1 - B) ^ 2 - 2 * (1 + r0) * D := by
      have := hD.2; rw [lt_div_iff₀ (by positivity)] at this; linarith
    have hs := Real.sq_sqrt hin
    rw [uniform_V, uniform_repay B r0 D hB1 ha hD.2]
    nlinarith
  inRange := by
    intro D hD
    have hc : 0 < 1 - B := by linarith
    have hin : 0 ≤ (1 - B) ^ 2 - 2 * (1 + r0) * D := by
      have := hD.2; rw [lt_div_iff₀ (by positivity)] at this; linarith
    have hle : √((1 - B) ^ 2 - 2 * (1 + r0) * D) ≤ 1 - B := by
      rw [Real.sqrt_le_left hc.le]; nlinarith [mul_pos ha hD.1]
    rw [uniform_repay B r0 D hB1 ha hD.2]
    have hsn := Real.sqrt_nonneg ((1 - B) ^ 2 - 2 * (1 + r0) * D)
    exact ⟨by simp only [uniformDebtModel]; linarith,
      by simp only [uniformDebtModel]; linarith⟩
  relevant := by
    intro D hD
    have hpos : 0 < (1 - B) ^ 2 - 2 * (1 + r0) * D := by
      have := hD.2; rw [lt_div_iff₀ (by positivity)] at this; linarith
    rw [uniform_repay B r0 D hB1 ha hD.2]
    simp only [uniformDebtModel, id]
    have := Real.sqrt_pos.mpr hpos
    linarith
  unique := by
    intro D hD s hs hrel hV
    have hin : 0 ≤ (1 - B) ^ 2 - 2 * (1 + r0) * D := by
      have := hD.2; rw [lt_div_iff₀ (by positivity)] at this; linarith
    have hsq := Real.sq_sqrt hin
    have hspos := Real.sqrt_nonneg ((1 - B) ^ 2 - 2 * (1 + r0) * D)
    simp only [uniformDebtModel, id] at hrel
    rw [uniform_V] at hV
    have hx := uniform_repay B r0 D hB1 ha hD.2
    set y := √((1 - B) ^ 2 - 2 * (1 + r0) * D)
    have hprod : (D * (1 + s) - (1 - B - y)) * (2 * (1 - B) - D * (1 + s) - (1 - B - y)) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp hprod with h | h
    · have : D * (1 + s) = D * (1 + uniformRateFn B r0 D) := by rw [hx]; linarith
      have := mul_left_cancel₀ hD.1.ne' this
      linarith
    · nlinarith
  hasDeriv := by
    intro D hD
    have hpos : 0 < (1 - B) ^ 2 - 2 * (1 + r0) * D := by
      have := hD.2; rw [lt_div_iff₀ (by positivity)] at this; linarith
    have hspos := Real.sqrt_pos.mpr hpos
    have hc : 0 < 1 - B := by linarith
    have hin : HasDerivAt (fun E : ℝ => (1 - B) ^ 2 - 2 * (1 + r0) * E) (-(2 * (1 + r0))) D := by
      simpa using ((hasDerivAt_id D).const_mul (2 * (1 + r0))).const_sub ((1 - B) ^ 2)
    have hsq := hin.sqrt hpos.ne'
    have hden := hsq.const_add (1 - B)
    have hinv := hden.inv (by linarith)
    have h := (hinv.const_mul (2 * (1 + r0))).sub_const 1
    unfold uniformRateFn
    refine h.congr_deriv ?_
    unfold uniformRateDeriv
    field_simp
  r'_pos := by
    intro D hD
    have hpos : 0 < (1 - B) ^ 2 - 2 * (1 + r0) * D := by
      have := hD.2; rw [lt_div_iff₀ (by positivity)] at this; linarith
    have hspos := Real.sqrt_pos.mpr hpos
    have hc : 0 < 1 - B := by linarith
    unfold uniformRateDeriv
    positivity

/-- **Equation (9.17)** (Tirole, §9.7, p. 378), in the uniform instance with `0 ≤ B < 1`,
`1 + r₀ > 0`: for `0 < D < (1 − B)²/(2(1 + r₀))` the rate
`r(D) = 2(1 + r₀)/((1 − B) + √((1 − B)² − 2(1 + r₀)D)) − 1` satisfies `V(D, r(D)) = (1 + r₀)D`,
is the unique zero-profit rate in the relevant range, is strictly increasing in `D`, and
exceeds `r₀` when `B > 0` (footnote 51). -/
theorem eq_9_17 (B r0 : ℝ) (hB0 : 0 ≤ B) (hB1 : B < 1) (ha : 0 < 1 + r0) (D : ℝ)
    (hD : D ∈ Set.Ioo 0 ((1 - B) ^ 2 / (2 * (1 + r0)))) :
    uniformDebtModel.V B D (uniformRateFn B r0 D) = (1 + r0) * D ∧
      StrictMonoOn (uniformRateFn B r0) (Set.Ioo 0 ((1 - B) ^ 2 / (2 * (1 + r0)))) ∧
      (0 < B → r0 < uniformRateFn B r0 D) := by
  set R := uniformRate B r0 hB0 hB1 ha
  refine ⟨R.zeroProfit D hD, claim_9_7_d_rate R, fun hB => ?_⟩
  have hpos : 0 < (1 - B) ^ 2 - 2 * (1 + r0) * D := by
    have := hD.2; rw [lt_div_iff₀ (by positivity)] at this; linarith
  have hlt : √((1 - B) ^ 2 - 2 * (1 + r0) * D) < 1 - B := by
    rw [Real.sqrt_lt' (by linarith)]; nlinarith [mul_pos ha hD.1]
  have hx := uniform_repay B r0 D hB1 ha hD.2
  have hF : 0 < uniformDebtModel.F (D * (1 + uniformRateFn B r0 D)) := by
    change 0 < D * (1 + uniformRateFn B r0 D)
    rw [hx]; linarith
  exact uniformDebtModel.footnote_9_51_rate B D _ r0 hB hD.1 (R.inRange D hD) hF
    (R.zeroProfit D hD)

/-- **Footnote 51** (Tirole, p. 378). "For a given `D`, there may not exist a rate of interest
that satisfies the zero-profit constraint": with profit uniform on `[0, 1]`, `B = 1/2`,
`r₀ = 0` and `D = 1/4`, no `r` gives `V(D, r) = (1 + r₀)D`. -/
theorem footnote_9_51_nonexistence (r : ℝ) :
    uniformDebtModel.V (1 / 2) (1 / 4) r ≠ (1 + 0) * (1 / 4) := by
  rw [uniform_V]
  intro h
  nlinarith [sq_nonneg ((1 / 4 : ℝ) * (1 + r) - 1 / 2)]

/-- **Claim 9.7(d), strict version, instance** (Tirole, §9.7, p. 378): in the uniform instance
with `B = 1/2`, `r₀ = 0`, `K = 1/16`, the net benefit strictly increases with equity at
`E = 0`. -/
theorem claim_9_7_d_instance :
    0 < (1 / 2) * uniformDebtModel.f ((1 / 16 - 0) * (1 + uniformRateFn (1 / 2) 0 (1 / 16 - 0))) *
      ((1 + uniformRateFn (1 / 2) 0 (1 / 16 - 0)) +
        (1 / 16 - 0) * uniformRateDeriv (1 / 2) 0 (1 / 16 - 0)) := by
  have hD : (1 / 16 - 0 : ℝ) ∈ Set.Ioo 0 ((1 - 1 / 2) ^ 2 / (2 * (1 + 0))) := by norm_num
  have h := (claim_9_7_d (uniformRate (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (1 / 16) 0 hD).2.2
  exact h.mpr (by simp [uniformDebtModel])

/-- **Correction to Claim 9.7(d)** (Tirole, §9.7, p. 378). The book's `dW/dE > 0` fails without
bankruptcy costs: with profit uniform on `[0, 1]`, `B = 0`, `r₀ = 0`, `K = 1/4`, the derivative
of `W` with respect to equity at `E = 0` is `0`. -/
theorem claim_9_7_d_counterexample :
    HasDerivAt (fun E' => (uniformRate 0 0 le_rfl zero_lt_one (by norm_num)).Wfun (1 / 4) E')
      0 0 := by
  have hD : (1 / 4 - 0 : ℝ) ∈ Set.Ioo 0 ((1 - 0) ^ 2 / (2 * (1 + 0))) := by norm_num
  have h := (claim_9_7_d (uniformRate 0 0 le_rfl zero_lt_one (by norm_num))
    le_rfl (by norm_num) (1 / 4) 0 hD).1
  simpa using h

end TIO.InformationStrategicBehavior

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Darwinian selection in a war of attrition

Tirole, §9.9 (pp. 380-383), equation (9.19), Figure 9.3, footnotes 57-66.

* **The model** (pp. 380-381). `SelModel` (`Πᵈ`, `Πᵐ > Πᵈ > 0`, `r > 0`; instance
  `selExample`); the loser's and winner's values `selV1`, `selV2` as integrals (`claim_9_9_a`,
  reusing Chapter 8's `woaLose`, `woaWin`). The rival's behaviour enters through the survival
  function `S(t) = Prob[T_j ≥ t]` of its stopping time (`SelSurvival`, the book's tie
  convention); the expected payoff of the stopping time `T` (`selPayoff`, never leaving
  `selPayoffNever`, both on `[0, +∞]` in `selPay`) and best responses (`SelIsBest`,
  `claim_9_9_d` in the source map). The representation is checked against the book's
  integrand for a rival leaving at a known date (`selPayoff_dirac_win`, `selPayoff_dirac_lose`).
* **Dominance** (p. 381): types `f > Πᵐ` leave at once, types `f < Πᵈ` never leave
  (`claim_9_9_b`).
* **Footnote 62.** The payoff is `A(T) − f·B(T)` (`selPay_affine`) with `B` nondecreasing
  (`selB_mono`); adding the two incentive constraints gives `B(T(f)) ≤ B(T(f'))`
  (`footnote_9_62`), hence `T(f) ≤ T(f')` when the rival is never surely gone
  (`claim_9_9_e`, via `selB_strictMono`); without that hypothesis the claim fails
  (`footnote_9_62_counterexample`).
* **(9.19).** The marginal value of waiting (`selPayoff_hasDerivAt`); the first-order condition
  (`eq_9_19_foc`, `eq_9_19`); the conditional exit probability (`claim_9_9_h`); sufficiency:
  any solution of (9.19) gives globally optimal stopping (`eq_9_19_best_response`); an explicit
  solution `F(t) = Πᵈ + (Πᵐ − Πᵈ)/(1 + √t)`, `S(t) = s₀e^{−2r√t}` with its equilibrium
  verification (`eq_9_19_instance`) and the shape of Figure 9.3(a) (`figure_9_3`).
* **Boundary conditions and selection** (p. 382): a.e. differentiability (`claim_9_9_f`), the
  inverse `F_i` (`claim_9_9_g`), footnote 64 (`footnote_9_64`), `F_i(0) = Πᵐ`
  (`claim_9_9_i`, `claim_9_9_i_instance`), positive probability of both events at every date
  (`claim_9_9_j`); finite selection: indifference iff `f = (AΠᵈ)(t₀)` (`selAvg`,
  `claim_9_9_k`, `selAvg_const`) and footnote 65 (`footnote_9_65`).
* **Comparative statics** (p. 383): (9.19) in terms of exit times (`eq_9_19_exit_time`); a
  pointwise higher hazard `g/G` lengthens selection (`claim_9_9_m`, `claim_9_9_m_instance`);
  the symmetric "fittest survives" (`claim_9_9_o`); explicit asymmetric equilibria of (9.19)
  (`claim_9_9_o_asym`) in which the higher-cost firm survives with positive probability
  (`claim_9_9_o_wrong`, `claim_9_9_o_wrong_instance`).
* **Fudenberg-Kreps** (p. 383): the factor `N − k` cancels (`claim_9_9_q`, `claim_9_9_p`).
* **Chapter 8 cross-references**: footnotes 58 and 59 (`footnote_9_58`, `footnote_9_59`).

Departures (see the corrections file): the expected payoff is written through the rival's
survival function; footnote 62 needs the rival never to be surely gone (true in the model);
the heuristic (9.19) is proved as a necessary first-order condition and, for solutions of the
system, as a sufficient condition for global optimality; the comparative statics is proved in
the exit-time form; footnote 65 for nondecreasing bounded profits. Existence and uniqueness of
the equilibrium (Fudenberg-Tirole 1986c), the strict decrease of `T_i` and the Fudenberg-Kreps
results are only cited and are OPEN. The "wrong firm" claim is proved by an explicit asymmetric
equilibrium; the same family shows that identical cost distributions also admit an asymmetric
equilibrium selecting the wrong firm, so "fittest survives" needs a symmetric equilibrium.
-/

namespace TIO.InformationStrategicBehavior

open TIO.EntryAccommodationExit

/-! ### The model (pp. 380-381) -/

/-- **Model** (Tirole, §9.9, pp. 380-381; a stripped-down Fudenberg-Tirole 1986c). Two firms
are in the industry at date 0. While both are in, each earns the gross duopoly profit
`pd = Πᵈ > 0` per unit of time; after the rival leaves, the survivor earns the gross monopoly
profit `pm = Πᵐ > Πᵈ` forever (no reentry); a firm in the industry pays its fixed cost `f` per
unit of time; the interest rate is `r > 0`. The fixed costs are private information. -/
structure SelModel where
  /-- Gross duopoly profit `Πᵈ`. -/
  pd : ℝ
  /-- Gross monopoly profit `Πᵐ`. -/
  pm : ℝ
  /-- Interest rate. -/
  r : ℝ
  pd_pos : 0 < pd
  pd_lt_pm : pd < pm
  r_pos : 0 < r

/-- A concrete model: `Πᵈ = 1`, `Πᵐ = 2`, `r = 1`. -/
def selExample : SelModel where
  pd := 1
  pm := 2
  r := 1
  pd_pos := one_pos
  pd_lt_pm := one_lt_two
  r_pos := one_pos

/-- Present discounted profit of the firm with fixed cost `f` that leaves first, at date `T`
(Tirole, §9.9, p. 381): `V₁ = ∫₀ᵀ (Πᵈ − f₁)e^{−rt} dt` (Chapter 8's `woaLose`). -/
noncomputable def selV1 (M : SelModel) (f T : ℝ) : ℝ := woaLose (M.pd - f) M.r T

/-- Present discounted profit of the firm with fixed cost `f` whose rival leaves first, at
date `T` (Tirole, §9.9, p. 381):
`V₂ = ∫₀ᵀ (Πᵈ − f₂)e^{−rt} dt + ∫_T^∞ (Πᵐ − f₂)e^{−rt} dt` (Chapter 8's `woaWin`). -/
noncomputable def selV2 (M : SelModel) (f T : ℝ) : ℝ := woaWin (M.pd - f) (M.pm - f) M.r T

/-- **Claim** (Tirole, §9.9, p. 381). The present discounted values of the loser (who leaves at
`T`) and of the winner are the integrals `V₁ = ∫₀ᵀ (Πᵈ − f₁)e^{−rt} dt` and
`V₂ = ∫₀ᵀ (Πᵈ − f₂)e^{−rt} dt + ∫_T^∞ (Πᵐ − f₂)e^{−rt} dt`. -/
theorem claim_9_9_a (M : SelModel) (f₁ f₂ T : ℝ) :
    selV1 M f₁ T = ∫ t in (0 : ℝ)..T, (M.pd - f₁) * Real.exp (-M.r * t) ∧
    selV2 M f₂ T = (∫ t in (0 : ℝ)..T, (M.pd - f₂) * Real.exp (-M.r * t)) +
      ∫ t in Set.Ioi T, (M.pm - f₂) * Real.exp (-M.r * t) :=
  ⟨woaLose_eq_integral M.r_pos _ _, woaWin_eq_integral M.r_pos _ _ _⟩

/-- The rival's exit behaviour as seen by a firm: the survival function
`S(t) = Prob[T_j(f_j) ≥ t]` of the rival's stopping time (Tirole, §9.9, p. 381; the book's
tie convention: if `T_j = T` the firm itself leaves). It is nonincreasing, in `[0, 1]`, and
`S(0) = 1`; `1 − S(+∞)` is the probability that the rival ever leaves. -/
structure SelSurvival where
  /-- `S t = Prob[T_j ≥ t]`. -/
  S : ℝ → ℝ
  anti : Antitone S
  nonneg : ∀ t, 0 ≤ S t
  le_one : ∀ t, S t ≤ 1
  zero : S 0 = 1

/-- The integrand `(1 − S(τ))e^{−rτ}`: the discounted probability that the rival has left
strictly before `τ`. -/
noncomputable def selW (R : SelSurvival) (r τ : ℝ) : ℝ := (1 - R.S τ) * Real.exp (-r * τ)

/-- **Claim** (Tirole, §9.9, p. 381), firm 1's expected present discounted profit from the
stopping time `T`,
`Prob[T₂ ≥ T]·∫₀ᵀ (Πᵈ − f)e^{−rt}dt + E[∫₀^{T₂}(Πᵈ − f)e^{−rt}dt + ∫_{T₂}^∞(Πᵐ − f)e^{−rt}dt;`
`T₂ < T]`, written through the survival function `S` of the rival's stopping time. The
winner's value is `(Πᵈ − f)/r + (Πᵐ − Πᵈ)e^{−rT₂}/r`, and
`E[e^{−rT₂}; T₂ < T] = e^{−rT}(1 − S(T)) + r∫₀ᵀ (1 − S(τ))e^{−rτ}dτ` (Fubini). The
representation is checked against the book's integrand for a rival who leaves at a known date
in `selPayoff_dirac_win` and `selPayoff_dirac_lose`. -/
noncomputable def selPayoff (M : SelModel) (R : SelSurvival) (f T : ℝ) : ℝ :=
  R.S T * woaLose (M.pd - f) M.r T + (1 - R.S T) * (M.pd - f) / M.r +
    (M.pm - M.pd) / M.r *
      (Real.exp (-M.r * T) * (1 - R.S T) + M.r * ∫ τ in (0 : ℝ)..T, selW R M.r τ)

/-- Expected present discounted profit from never leaving: `(Πᵈ − f)/r + (Πᵐ − Πᵈ)E[e^{−rT₂}]/r`
with `E[e^{−rT₂}] = r∫₀^∞ (1 − S(τ))e^{−rτ}dτ` (Tirole, §9.9, p. 381, with `T = +∞`). -/
noncomputable def selPayoffNever (M : SelModel) (R : SelSurvival) (f : ℝ) : ℝ :=
  (M.pd - f) / M.r + (M.pm - M.pd) * ∫ τ in Set.Ioi (0 : ℝ), selW R M.r τ

/-- The payoff of a stopping time in `[0, +∞]` (`⊤` = never leave). -/
noncomputable def selPay (M : SelModel) (R : SelSurvival) (f : ℝ) (T : WithTop ℝ) : ℝ :=
  WithTop.recTopCoe (selPayoffNever M R f) (selPayoff M R f) T

/-- **Claim** (Tirole, §9.9, p. 381): the stopping time `T` maximises the expected present
discounted profit of the type with fixed cost `f` (best response to the rival's behaviour `S`;
a Nash = perfect Bayesian equilibrium is a pair of such best responses for every type). -/
def SelIsBest (M : SelModel) (R : SelSurvival) (f : ℝ) (T : WithTop ℝ) : Prop :=
  0 ≤ T ∧ ∀ T' : WithTop ℝ, 0 ≤ T' → selPay M R f T' ≤ selPay M R f T

/-- The coefficient of `−f` in the expected payoff: the expected discounted time spent in the
industry, `E∫₀^{T or ∞} e^{−rt}dt = 1/r − S(T)e^{−rT}/r`. -/
noncomputable def selB (M : SelModel) (R : SelSurvival) (T : WithTop ℝ) : ℝ :=
  WithTop.recTopCoe (1 / M.r) (fun T => 1 / M.r - R.S T * Real.exp (-M.r * T) / M.r) T

/-! ### Integrals -/

theorem sel_exp_integral (r T : ℝ) :
    ∫ τ in (0 : ℝ)..T, r * Real.exp (-r * τ) = 1 - Real.exp (-r * T) := by
  have hderiv : ∀ t ∈ Set.uIcc 0 T,
      HasDerivAt (fun t => -Real.exp (-r * t)) (r * Real.exp (-r * t)) t := by
    intro t _
    have h := (((hasDerivAt_id' t).const_mul (-r)).exp).neg
    convert h using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
  simp only [mul_zero, Real.exp_zero]
  ring

theorem selW_measurable (R : SelSurvival) (r : ℝ) : Measurable (selW R r) :=
  (measurable_const.sub R.anti.measurable).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable

theorem selW_nonneg (R : SelSurvival) (r τ : ℝ) : 0 ≤ selW R r τ :=
  mul_nonneg (by linarith [R.le_one τ]) (Real.exp_pos _).le

theorem selW_le (R : SelSurvival) (r τ : ℝ) : selW R r τ ≤ Real.exp (-r * τ) := by
  unfold selW
  have := Real.exp_pos (-r * τ)
  nlinarith [R.nonneg τ]

theorem selW_integrableOn (R : SelSurvival) {r : ℝ} (hr : 0 < r) (a : ℝ) :
    MeasureTheory.IntegrableOn (selW R r) (Set.Ioi a) := by
  have hg : MeasureTheory.IntegrableOn (fun τ => Real.exp (-r * τ)) (Set.Ioi a) :=
    integrableOn_exp_mul_Ioi (by linarith) a
  refine MeasureTheory.Integrable.mono' hg (selW_measurable R r).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun τ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (selW_nonneg R r τ)]
  exact selW_le R r τ

theorem selW_intervalIntegrable (R : SelSurvival) {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    IntervalIntegrable (selW R r) MeasureTheory.volume a b :=
  intervalIntegrable_iff.mpr ((selW_integrableOn R hr (min a b - 1)).mono_set
    (fun x hx => by
      have : min a b < x := hx.1
      exact (show min a b - 1 < x by linarith)))

/-- `∫₀^∞ (1 − S)e^{−rτ}dτ = ∫₀ᵀ (1 − S)e^{−rτ}dτ + ∫_T^∞ (1 − S)e^{−rτ}dτ`. -/
theorem selW_split (R : SelSurvival) {r : ℝ} (hr : 0 < r) {T : ℝ} (hT : 0 ≤ T) :
    ∫ τ in Set.Ioi (0 : ℝ), selW R r τ =
      (∫ τ in (0 : ℝ)..T, selW R r τ) + ∫ τ in Set.Ioi T, selW R r τ := by
  rw [intervalIntegral.integral_of_le hT, ← Set.Ioc_union_Ioi_eq_Ioi hT,
    MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((selW_integrableOn R hr 0).mono_set Set.Ioc_subset_Ioi_self) (selW_integrableOn R hr T)]

/-- `∫_T^∞ e^{−rτ}dτ = e^{−rT}/r`. -/
theorem sel_exp_integral_Ioi {r : ℝ} (hr : 0 < r) (T : ℝ) :
    ∫ τ in Set.Ioi T, Real.exp (-r * τ) = Real.exp (-r * T) / r := by
  rw [integral_exp_mul_Ioi (by linarith)]
  field_simp

/-- Bounds on the tail `∫_T^∞ (1 − S)e^{−rτ}dτ`: between `(1 − S(T))e^{−rT}/r` and `e^{−rT}/r`. -/
theorem selW_tail_bounds (R : SelSurvival) {r : ℝ} (hr : 0 < r) (T : ℝ) :
    (1 - R.S T) * (Real.exp (-r * T) / r) ≤ ∫ τ in Set.Ioi T, selW R r τ ∧
    ∫ τ in Set.Ioi T, selW R r τ ≤ Real.exp (-r * T) / r := by
  have hg : MeasureTheory.IntegrableOn (fun τ => Real.exp (-r * τ)) (Set.Ioi T) :=
    integrableOn_exp_mul_Ioi (by linarith) T
  constructor
  · rw [← sel_exp_integral_Ioi hr T, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on (hg.const_mul _) (selW_integrableOn R hr T)
      measurableSet_Ioi (fun τ hτ => ?_)
    have := R.anti (le_of_lt (Set.mem_Ioi.mp hτ))
    unfold selW
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  · rw [← sel_exp_integral_Ioi hr T]
    exact MeasureTheory.setIntegral_mono_on (selW_integrableOn R hr T) hg measurableSet_Ioi
      (fun τ _ => selW_le R r τ)

/-- `r∫₀ᵀ (1 − S)e^{−rτ}dτ ≤ (1 − S(T))(1 − e^{−rT})` for `T ≥ 0` (`S` nonincreasing). -/
theorem selW_interval_le (R : SelSurvival) {r : ℝ} (hr : 0 < r) {T : ℝ} (hT : 0 ≤ T) :
    r * ∫ τ in (0 : ℝ)..T, selW R r τ ≤ (1 - R.S T) * (1 - Real.exp (-r * T)) := by
  rw [← sel_exp_integral r T, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hT
    ((selW_intervalIntegrable R hr 0 T).const_mul r)
    (((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _).const_mul _)
    (fun τ hτ => ?_)
  have h1 := R.anti hτ.2
  unfold selW
  have h2 := mul_nonneg (sub_nonneg.mpr h1) (mul_pos hr (Real.exp_pos (-r * τ))).le
  nlinarith

theorem selW_interval_nonneg (R : SelSurvival) {r : ℝ} {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ ∫ τ in (0 : ℝ)..T, selW R r τ :=
  intervalIntegral.integral_nonneg hT (fun τ _ => selW_nonneg R r τ)

/-! ### The payoff is affine in the fixed cost (footnote 62) -/

theorem selPay_coe (M : SelModel) (R : SelSurvival) (f T : ℝ) :
    selPay M R f T = selPayoff M R f T := rfl

theorem selPay_top (M : SelModel) (R : SelSurvival) (f : ℝ) :
    selPay M R f ⊤ = selPayoffNever M R f := rfl

theorem selB_coe (M : SelModel) (R : SelSurvival) (T : ℝ) :
    selB M R T = 1 / M.r - R.S T * Real.exp (-M.r * T) / M.r := rfl

theorem selB_top (M : SelModel) (R : SelSurvival) : selB M R ⊤ = 1 / M.r := rfl

/-- The expected payoff is `A(T) − f·B(T)`, where `A(T)` is the payoff of the zero-cost type
and `B(T) = selB` does not depend on `f` (the structure behind footnote 62). -/
theorem selPay_affine (M : SelModel) (R : SelSurvival) (f : ℝ) (T : WithTop ℝ) :
    selPay M R f T = selPay M R 0 T - f * selB M R T := by
  have hr := M.r_pos
  induction T using WithTop.recTopCoe with
  | top =>
    rw [selPay_top, selPay_top, selB_top]
    unfold selPayoffNever
    field_simp
    ring
  | coe T =>
    rw [selPay_coe, selPay_coe, selB_coe]
    unfold selPayoff woaLose
    field_simp
    ring

/-- `B` is nondecreasing in the stopping time (with `+∞` largest). -/
theorem selB_mono (M : SelModel) (R : SelSurvival) {T T' : WithTop ℝ} (h : T ≤ T') :
    selB M R T ≤ selB M R T' := by
  have hr := M.r_pos
  induction T' using WithTop.recTopCoe with
  | top =>
    induction T using WithTop.recTopCoe with
    | top => exact le_rfl
    | coe T =>
      rw [selB_coe, selB_top]
      have := mul_nonneg (R.nonneg T) (Real.exp_pos (-M.r * T)).le
      have : 0 ≤ R.S T * Real.exp (-M.r * T) / M.r := div_nonneg this hr.le
      linarith
  | coe T' =>
    induction T using WithTop.recTopCoe with
    | top => exact absurd h (by simp)
    | coe T =>
      have hTT : T ≤ T' := WithTop.coe_le_coe.mp h
      rw [selB_coe, selB_coe]
      have h1 := R.anti hTT
      have h2 : Real.exp (-M.r * T') ≤ Real.exp (-M.r * T) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h3 : R.S T' * Real.exp (-M.r * T') ≤ R.S T * Real.exp (-M.r * T) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (R.nonneg T)
      have := div_le_div_of_nonneg_right h3 hr.le
      linarith

/-- `B` is strictly increasing when the rival is never surely gone (`S > 0`). -/
theorem selB_strictMono (M : SelModel) (R : SelSurvival) (hS : ∀ t, 0 < R.S t)
    {T T' : WithTop ℝ} (h : T < T') : selB M R T < selB M R T' := by
  have hr := M.r_pos
  induction T using WithTop.recTopCoe with
  | top => exact absurd h (by simp)
  | coe T =>
    induction T' using WithTop.recTopCoe with
    | top =>
      rw [selB_coe, selB_top]
      have := div_pos (mul_pos (hS T) (Real.exp_pos (-M.r * T))) hr
      linarith
    | coe T' =>
      have hTT : T < T' := WithTop.coe_lt_coe.mp h
      rw [selB_coe, selB_coe]
      have h1 := R.anti hTT.le
      have h2 : Real.exp (-M.r * T') < Real.exp (-M.r * T) :=
        Real.exp_lt_exp.mpr (by nlinarith)
      have h3 : R.S T' * Real.exp (-M.r * T') < R.S T * Real.exp (-M.r * T) :=
        calc R.S T' * Real.exp (-M.r * T') < R.S T' * Real.exp (-M.r * T) :=
              mul_lt_mul_of_pos_left h2 (hS T')
          _ ≤ R.S T * Real.exp (-M.r * T) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      have := div_lt_div_of_pos_right h3 hr
      linarith

/-- **Footnote 62** (Tirole, p. 381), the addition of the two incentive-compatibility
constraints: if `T` is a best response of type `f`, `T'` of type `f' < f`, then
`B(T) ≤ B(T')` (the higher-cost type spends weakly less expected discounted time in). -/
theorem footnote_9_62 (M : SelModel) (R : SelSurvival) {f f' : ℝ} (hff : f' < f)
    {T T' : WithTop ℝ} (hT : SelIsBest M R f T) (hT' : SelIsBest M R f' T') :
    selB M R T ≤ selB M R T' := by
  have h1 := hT.2 T' hT'.1
  have h2 := hT'.2 T hT.1
  rw [selPay_affine M R f, selPay_affine M R f] at h1
  rw [selPay_affine M R f', selPay_affine M R f'] at h2
  have : (f - f') * (selB M R T - selB M R T') ≤ 0 := by nlinarith
  by_contra hc
  push Not at hc
  nlinarith [mul_pos (sub_pos.mpr hff) (sub_pos.mpr hc)]

/-- **Claim** (Tirole, §9.9, p. 381; footnote 62): if `f > f'` then `T(f) ≤ T(f')`, for any
best responses `T(f)`, `T(f')` against a rival who is never surely gone (`S(t) > 0` for all
`t`; in the model this holds because the rival's types `f_j < Πᵈ` never leave, `claim_9_9_b`,
and `G_j(Πᵈ) > 0`). -/
theorem claim_9_9_e (M : SelModel) (R : SelSurvival) (hS : ∀ t, 0 < R.S t) {f f' : ℝ}
    (hff : f' < f) {T T' : WithTop ℝ} (hT : SelIsBest M R f T) (hT' : SelIsBest M R f' T') :
    T ≤ T' := by
  by_contra hc
  push Not at hc
  have := selB_strictMono M R hS hc
  have := footnote_9_62 M R hff hT hT'
  linarith

/-! ### Dominance for very high and very low fixed costs (p. 381) -/

/-- Never leaving versus leaving at `T ≥ 0`:
`V(∞) − V(T) = (Πᵈ − f)S(T)e^{−rT}/r + (Πᵐ − Πᵈ)[∫_T^∞ (1 − S)e^{−rτ}dτ − e^{−rT}(1 − S(T))/r]`. -/
theorem selPayoffNever_sub (M : SelModel) (R : SelSurvival) (f : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    selPayoffNever M R f - selPayoff M R f T =
      (M.pd - f) * R.S T * Real.exp (-M.r * T) / M.r +
        (M.pm - M.pd) * ((∫ τ in Set.Ioi T, selW R M.r τ) -
          Real.exp (-M.r * T) * (1 - R.S T) / M.r) := by
  have hr := M.r_pos
  unfold selPayoffNever selPayoff woaLose
  rw [selW_split R hr hT]
  field_simp
  ring

/-- **Claim** (Tirole, §9.9, p. 381). (i) A type whose fixed cost exceeds the monopoly profit
(`f > Πᵐ`) leaves at date 0: leaving at once yields `0`, and every other stopping time
(including never leaving) yields a strictly negative payoff, whatever the rival does.
(ii) A type whose fixed cost is below the duopoly profit (`f < Πᵈ`) never leaves: never
leaving is at least as good as any `T`, strictly better whenever the rival may still be in at
`T` (`S(T) > 0`). -/
theorem claim_9_9_b (M : SelModel) (R : SelSurvival) :
    (∀ f, M.pm < f → selPay M R f 0 = 0 ∧
      ∀ T : WithTop ℝ, 0 ≤ T → T ≠ 0 → selPay M R f T < 0) ∧
    (∀ f, f < M.pd → ∀ T, 0 ≤ T →
      selPayoff M R f T ≤ selPayoffNever M R f ∧
      (0 < R.S T → selPayoff M R f T < selPayoffNever M R f)) := by
  have hr := M.r_pos
  have hpp := M.pd_lt_pm
  refine ⟨fun f hf => ⟨?_, fun T hT hT0 => ?_⟩, fun f hf T hT => ?_⟩
  · change selPayoff M R f 0 = 0
    unfold selPayoff woaLose
    simp [R.zero]
  · induction T using WithTop.recTopCoe with
    | top =>
      rw [selPay_top]
      unfold selPayoffNever
      have h := (selW_tail_bounds R hr 0).2
      simp only [mul_zero, Real.exp_zero] at h
      have h2 : (M.pm - M.pd) * ∫ τ in Set.Ioi (0 : ℝ), selW R M.r τ ≤ (M.pm - M.pd) * (1 / M.r) :=
        mul_le_mul_of_nonneg_left h (by linarith)
      have h3 : (M.pd - f) / M.r + (M.pm - M.pd) * (1 / M.r) = (M.pm - f) / M.r := by
        field_simp
        ring
      have h4 : (M.pm - f) / M.r < 0 := div_neg_of_neg_of_pos (by linarith) hr
      linarith
    | coe T =>
      rw [selPay_coe]
      have hT' : 0 ≤ T := WithTop.coe_le_coe.mp hT
      have hTpos : 0 < T := lt_of_le_of_ne hT' (fun h => hT0 (by rw [← h]; rfl))
      have hI := selW_interval_le R hr hT'
      have he : Real.exp (-M.r * T) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      have he0 := Real.exp_pos (-M.r * T)
      have hs0 := R.nonneg T
      have hs1 := R.le_one T
      set s := R.S T
      set e := Real.exp (-M.r * T)
      set I := ∫ τ in (0 : ℝ)..T, selW R M.r τ
      have key : selPayoff M R f T * M.r ≤
          s * (M.pd - f) * (1 - e) + (1 - s) * (M.pm - f) := by
        unfold selPayoff woaLose
        rw [← show s = R.S T from rfl, ← show e = Real.exp (-M.r * T) from rfl,
          ← show I = ∫ τ in (0 : ℝ)..T, selW R M.r τ from rfl]
        have : (M.pm - M.pd) / M.r * (e * (1 - s) + M.r * I) * M.r ≤
            (M.pm - M.pd) * (e * (1 - s) + (1 - s) * (1 - e)) := by
          have e2 : (M.pm - M.pd) / M.r * (e * (1 - s) + M.r * I) * M.r =
              (M.pm - M.pd) * (e * (1 - s) + M.r * I) := by field_simp
          rw [e2]
          exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have e1 : (s * ((M.pd - f) * (1 - e) / M.r) + (1 - s) * (M.pd - f) / M.r) * M.r =
            s * (M.pd - f) * (1 - e) + (1 - s) * (M.pd - f) := by
          field_simp
        nlinarith
      have hneg : s * (M.pd - f) * (1 - e) + (1 - s) * (M.pm - f) < 0 := by
        rcases eq_or_lt_of_le hs0 with h | h
        · rw [← h]
          nlinarith
        · have : s * (M.pd - f) * (1 - e) < 0 := by
            have := mul_pos h (sub_pos.mpr he)
            nlinarith
          nlinarith
      by_contra hc
      push Not at hc
      nlinarith
  · have hd := selPayoffNever_sub M R f hT
    have ht := (selW_tail_bounds R hr T).1
    have he0 := Real.exp_pos (-M.r * T)
    have h1 : 0 ≤ (∫ τ in Set.Ioi T, selW R M.r τ) -
        Real.exp (-M.r * T) * (1 - R.S T) / M.r := by
      have : (1 - R.S T) * (Real.exp (-M.r * T) / M.r) =
          Real.exp (-M.r * T) * (1 - R.S T) / M.r := by ring
      linarith
    have h2 : 0 ≤ (M.pm - M.pd) * ((∫ τ in Set.Ioi T, selW R M.r τ) -
        Real.exp (-M.r * T) * (1 - R.S T) / M.r) := mul_nonneg (by linarith) h1
    refine ⟨?_, fun hS => ?_⟩
    · have : 0 ≤ (M.pd - f) * R.S T * Real.exp (-M.r * T) / M.r :=
        div_nonneg (mul_nonneg (mul_nonneg (by linarith) (R.nonneg T)) he0.le) hr.le
      linarith
    · have : 0 < (M.pd - f) * R.S T * Real.exp (-M.r * T) / M.r :=
        div_pos (mul_pos (mul_pos (by linarith) hS) he0) hr
      linarith

/-! ### A rival who leaves at a known date: the representation agrees with the book -/

/-- The survival function of a rival who leaves at the date `τ₀ ≥ 0` for sure. -/
noncomputable def selDirac (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) : SelSurvival where
  S t := if t ≤ τ₀ then 1 else 0
  anti a b hab := by
    change (if b ≤ τ₀ then (1 : ℝ) else 0) ≤ if a ≤ τ₀ then 1 else 0
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hab.trans h1) h2
    · norm_num
    · exact le_rfl
  nonneg t := by split_ifs <;> norm_num
  le_one t := by split_ifs <;> norm_num
  zero := by simp [hτ₀]

theorem selDirac_integral_zero {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) (r : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hTτ : T ≤ τ₀) : ∫ τ in (0 : ℝ)..T, selW (selDirac τ₀ hτ₀) r τ = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun τ hτ => ?_)]
  · simp
  · rw [Set.uIcc_of_le hT] at hτ
    change (1 - (if τ ≤ τ₀ then (1 : ℝ) else 0)) * Real.exp (-r * τ) = 0
    simp only [hτ.2.trans hTτ, ↓reduceIte]
    ring

theorem selDirac_integral_win {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) {r : ℝ} (hr : 0 < r) {T : ℝ}
    (hTτ : τ₀ < T) : r * ∫ τ in (0 : ℝ)..T, selW (selDirac τ₀ hτ₀) r τ =
      Real.exp (-r * τ₀) - Real.exp (-r * T) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := τ₀)
    (selW_intervalIntegrable _ hr _ _) (selW_intervalIntegrable _ hr _ _),
    selDirac_integral_zero hτ₀ r hτ₀ le_rfl, zero_add]
  rw [intervalIntegral.integral_congr_ae (g := fun τ => Real.exp (-r * τ)) ?_]
  · have hc : ∀ a b : ℝ, IntervalIntegrable (fun τ => r * Real.exp (-r * τ))
        MeasureTheory.volume a b := fun a b =>
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_interval_sub_left (hc 0 T) (hc 0 τ₀),
      sel_exp_integral r T, sel_exp_integral r τ₀]
    ring
  · refine Filter.Eventually.of_forall (fun τ hτ => ?_)
    rw [Set.uIoc_of_le hTτ.le] at hτ
    change (1 - (if τ ≤ τ₀ then (1 : ℝ) else 0)) * Real.exp (-r * τ) = Real.exp (-r * τ)
    simp only [not_le.mpr hτ.1, ↓reduceIte]
    ring

/-- **Claim** (Tirole, §9.9, p. 381), check of the representation: against a rival who leaves
for sure at `τ₀ < T`, the expected payoff of `T` is the winner's value
`V₂ = ∫₀^{τ₀}(Πᵈ − f)e^{−rt}dt + ∫_{τ₀}^∞(Πᵐ − f)e^{−rt}dt`. -/
theorem selPayoff_dirac_win (M : SelModel) {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) (f : ℝ) {T : ℝ}
    (hTτ : τ₀ < T) : selPayoff M (selDirac τ₀ hτ₀) f T = selV2 M f τ₀ := by
  have hr := M.r_pos
  have hS : (selDirac τ₀ hτ₀).S T = 0 := by
    change (if T ≤ τ₀ then (1 : ℝ) else 0) = 0
    simp only [not_le.mpr hTτ, ↓reduceIte]
  unfold selPayoff selV2 woaWin
  rw [selDirac_integral_win hτ₀ hr hTτ, hS]
  field_simp
  ring

/-- **Claim** (Tirole, §9.9, p. 381), check of the representation: against a rival who leaves
for sure at `τ₀ ≥ T`, the payoff of `T` is the loser's value `V₁ = ∫₀ᵀ (Πᵈ − f)e^{−rt}dt`
(tie: the firm itself leaves, `Prob[T₂ ≥ T]`). -/
theorem selPayoff_dirac_lose (M : SelModel) {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) (f : ℝ) {T : ℝ}
    (hT : 0 ≤ T) (hTτ : T ≤ τ₀) : selPayoff M (selDirac τ₀ hτ₀) f T = selV1 M f T := by
  have hS : (selDirac τ₀ hτ₀).S T = 1 := by
    change (if T ≤ τ₀ then (1 : ℝ) else 0) = 1
    simp only [hTτ, ↓reduceIte]
  unfold selPayoff selV1
  rw [selDirac_integral_zero hτ₀ M.r hT hTτ, hS]
  ring

/-- Never leaving against a rival who leaves at date `0` for sure yields `(Πᵐ − f)/r`. -/
theorem selPayoffNever_dirac_zero (M : SelModel) (f : ℝ) :
    selPayoffNever M (selDirac 0 le_rfl) f = (M.pm - f) / M.r := by
  have hr := M.r_pos
  unfold selPayoffNever
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    (g := fun τ => Real.exp (-M.r * τ)) (fun τ hτ => ?_)]
  · rw [sel_exp_integral_Ioi hr]
    simp only [mul_zero, Real.exp_zero]
    field_simp
    ring
  · change (1 - (if τ ≤ 0 then (1 : ℝ) else 0)) * Real.exp (-M.r * τ) = Real.exp (-M.r * τ)
    simp only [not_le.mpr (Set.mem_Ioi.mp hτ), ↓reduceIte]
    ring

/-- **Footnote 62** (Tirole, p. 381), the strictness hypothesis cannot be dropped: against a
rival who leaves at date 0 for sure, every positive stopping time is a best response of every
type `f < Πᵐ`; so `T(f) = 2 > 1 = T(f')` with `f' < f` is a pair of best responses violating
`T(f) ≤ T(f')`. (In Tirole's model `S > 0` holds, see `claim_9_9_e`.) -/
theorem footnote_9_62_counterexample (M : SelModel) {f f' : ℝ} (hff : f' < f)
    (hf : f < M.pm) :
    SelIsBest M (selDirac 0 le_rfl) f (2 : ℝ) ∧ SelIsBest M (selDirac 0 le_rfl) f' (1 : ℝ) ∧
      ¬ ((2 : ℝ) : WithTop ℝ) ≤ ((1 : ℝ) : WithTop ℝ) := by
  have hr := M.r_pos
  have best : ∀ g : ℝ, g < M.pm → ∀ t : ℝ, 0 < t →
      SelIsBest M (selDirac 0 le_rfl) g t := by
    intro g hg t ht
    have hval : selPay M (selDirac 0 le_rfl) g t = (M.pm - g) / M.r := by
      rw [selPay_coe, selPayoff_dirac_win M le_rfl g ht]
      unfold selV2 woaWin
      simp only [mul_zero, Real.exp_zero]
      field_simp
      ring
    refine ⟨WithTop.coe_le_coe.mpr ht.le, fun T' hT' => ?_⟩
    rw [hval]
    induction T' using WithTop.recTopCoe with
    | top => rw [selPay_top, selPayoffNever_dirac_zero]
    | coe T' =>
      rw [selPay_coe]
      have hT0 : 0 ≤ T' := WithTop.coe_le_coe.mp hT'
      rcases eq_or_lt_of_le hT0 with h | h
      · rw [← h, selPayoff_dirac_lose M le_rfl g le_rfl le_rfl]
        unfold selV1 woaLose
        simp only [mul_zero, Real.exp_zero, sub_self, mul_zero, zero_div]
        exact div_nonneg (by linarith) hr.le
      · rw [selPayoff_dirac_win M le_rfl g h]
        unfold selV2 woaWin
        simp only [mul_zero, Real.exp_zero]
        apply le_of_eq
        field_simp
        ring
  refine ⟨best f hf 2 two_pos, best f' (by linarith) 1 one_pos, ?_⟩
  rw [WithTop.coe_le_coe]
  norm_num

/-! ### The marginal condition (9.19) (p. 382) -/

/-- The marginal value of waiting: if the survival function is differentiable at `T`, the
expected payoff has derivative `e^{−rT}[S(T)(Πᵈ − f) − S'(T)(Πᵐ − f)/r]` at `T`: the duopoly
flow `Πᵈ − f` while the rival is in, plus the probability flow `−S'(T)` that the rival gives up
times the present value `(Πᵐ − f)/r` of the monopoly (Tirole, §9.9, p. 382). -/
theorem selPayoff_hasDerivAt (M : SelModel) (R : SelSurvival) (f : ℝ) {T S' : ℝ}
    (hS : HasDerivAt R.S S' T) :
    HasDerivAt (selPayoff M R f) (Real.exp (-M.r * T) *
      (R.S T * (M.pd - f) - S' * (M.pm - f) / M.r)) T := by
  have hr := M.r_pos
  have he : HasDerivAt (fun t => Real.exp (-M.r * t)) (Real.exp (-M.r * T) * -M.r) T := by
    have := ((hasDerivAt_id' T).const_mul (-M.r)).exp
    convert this using 1
    ring
  have hI : HasDerivAt (fun t => ∫ τ in (0 : ℝ)..t, selW R M.r τ) (selW R M.r T) T := by
    refine intervalIntegral.integral_hasDerivAt_right (selW_intervalIntegrable R hr 0 T)
      (selW_measurable R M.r).stronglyMeasurable.stronglyMeasurableAtFilter ?_
    exact (continuousAt_const.sub hS.continuousAt).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
  have hL : HasDerivAt (fun t => woaLose (M.pd - f) M.r t)
      ((M.pd - f) * Real.exp (-M.r * T)) T := by
    unfold woaLose
    have := ((he.const_sub 1).const_mul (M.pd - f)).div_const M.r
    convert this using 1
    field_simp
  have h := ((hS.mul hL).add ((hS.const_sub 1).mul_const (M.pd - f) |>.div_const M.r)).add
    (((he.mul (hS.const_sub 1)).add (hI.const_mul M.r)).const_mul ((M.pm - M.pd) / M.r))
  unfold selPayoff
  convert h using 1
  unfold selW woaLose
  field_simp
  ring

/-- **Equation (9.19)** (Tirole, §9.9, p. 382), first-order form: if leaving at `T` is locally
optimal for the type `f` and the rival may still be in (`S(T) > 0`), then the loss
`f − Πᵈ` per unit of time equals the hazard rate `−S'(T)/S(T)` of the rival's exit times the
present value `(Πᵐ − f)/r` of the monopoly. Otherwise the firm could raise its expected profit
by moving its departure date forward or backward. -/
theorem eq_9_19_foc (M : SelModel) (R : SelSurvival) (f : ℝ) {T S' : ℝ}
    (hS : HasDerivAt R.S S' T) (hpos : 0 < R.S T) (hmax : IsLocalMax (selPayoff M R f) T) :
    f - M.pd = (-S' / R.S T) * ((M.pm - f) / M.r) := by
  have hr := M.r_pos
  have h0 := hmax.hasDerivAt_eq_zero (selPayoff_hasDerivAt M R f hS)
  have he := Real.exp_pos (-M.r * T)
  have h1 : R.S T * (M.pd - f) - S' * (M.pm - f) / M.r = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · linarith
    · exact h
  field_simp
  field_simp at h1
  linarith

/-- **Claim** (Tirole, §9.9, p. 382), the conditional exit probability: if the rival's exit
function is `F_j` (types `f_j ≤ F_j(t)` are still in at `t`) with cdf `G_j` differentiable at
`F_j(t)` with density `g_j(F_j(t))`, then the probability that the rival gives up in
`[t, t + dt]`, conditional on its being in at `t`, is
`(G_j(F_j(t)) − G_j(F_j(t + dt)))/G_j(F_j(t)) ≈ (g_j(F_j(t))/G_j(F_j(t)))[−F_j'(t)dt]`. -/
theorem claim_9_9_h {G Fj : ℝ → ℝ} {g Fj' t : ℝ} (hG : HasDerivAt G g (Fj t))
    (hF : HasDerivAt Fj Fj' t) :
    Filter.Tendsto (fun h => (G (Fj t) - G (Fj (t + h))) / G (Fj t) / h)
      (nhdsWithin 0 {0}ᶜ) (nhds (g / G (Fj t) * -Fj')) := by
  have h := hasDerivAt_iff_tendsto_slope_zero.mp (hG.comp t hF)
  have h2 := h.mul_const (-1 / G (Fj t))
  convert h2 using 2 with h
  · simp only [smul_eq_mul, Function.comp_apply]
    ring
  · ring

/-- **Equation (9.19)** (Tirole, §9.9, p. 382). Suppose that, for `t > 0`, the rival is in at
`t` iff its cost is at most `F_j(t)`, so that `S(t) = G_j(F_j(t))`, and the type `f = F_i(t)`
finds it locally optimal to leave at `t > 0`. Then
`F_i(t) − Πᵈ = (−(g_j(F_j(t))/G_j(F_j(t)))F_j'(t))((Πᵐ − F_i(t))/r)`. -/
theorem eq_9_19 (M : SelModel) (R : SelSurvival) {G Fj Fi : ℝ → ℝ} {g Fj' t : ℝ}
    (ht : 0 < t) (hSG : ∀ s, 0 < s → R.S s = G (Fj s)) (hG : HasDerivAt G g (Fj t))
    (hF : HasDerivAt Fj Fj' t) (hpos : 0 < G (Fj t))
    (hmax : IsLocalMax (selPayoff M R (Fi t)) t) :
    Fi t - M.pd = (-(g / G (Fj t)) * Fj') * ((M.pm - Fi t) / M.r) := by
  have hS : HasDerivAt R.S (g * Fj') t := by
    refine (hG.comp t hF).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hSG s hs
  have := eq_9_19_foc M R (Fi t) hS (by rw [hSG t ht]; exact hpos) hmax
  rw [this, hSG t ht]
  ring

/-! ### Sufficiency: solutions of (9.19) are best responses -/

/-- A lower bound near date 0:
`V(T) ≥ [(1 − S(T))(Πᵐ − f) − (|Πᵈ − f| + Πᵐ − Πᵈ)(1 − e^{−rT})]/r` for `f ≤ Πᵐ`. -/
theorem selPayoff_lower (M : SelModel) (R : SelSurvival) {f : ℝ} (hf : f ≤ M.pm) {T : ℝ}
    (hT : 0 ≤ T) : ((1 - R.S T) * (M.pm - f) -
      (|M.pd - f| + (M.pm - M.pd)) * (1 - Real.exp (-M.r * T))) / M.r ≤
      selPayoff M R f T := by
  have hr := M.r_pos
  have hpp := M.pd_lt_pm
  have hI := selW_interval_nonneg R (r := M.r) hT
  have he1 : Real.exp (-M.r * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hs0 := R.nonneg T
  have hs1 := R.le_one T
  have habs := neg_abs_le (M.pd - f)
  unfold selPayoff woaLose
  set s := R.S T
  set e := Real.exp (-M.r * T)
  set I := ∫ τ in (0 : ℝ)..T, selW R M.r τ
  have key : (1 - s) * (M.pm - f) - (|M.pd - f| + (M.pm - M.pd)) * (1 - e) ≤
      s * ((M.pd - f) * (1 - e)) + (1 - s) * (M.pd - f) +
        (M.pm - M.pd) * (e * (1 - s) + M.r * I) := by
    have a1 : -|M.pd - f| * (1 - e) ≤ s * ((M.pd - f) * (1 - e)) := by
      have : 0 ≤ (1 - e) := by linarith
      nlinarith [mul_nonneg hs0 this, mul_nonneg (sub_nonneg.mpr hs1) this,
        abs_nonneg (M.pd - f), le_abs_self (M.pd - f)]
    have a2 : 0 ≤ (M.pm - M.pd) * (M.r * I) := mul_nonneg (by linarith) (mul_nonneg hr.le hI)
    have a3 : 0 ≤ (1 - s) * (M.pm - f) := mul_nonneg (by linarith) (by linarith)
    have a4 : (1 - s) * (M.pm - M.pd) * (1 - e) ≤ (M.pm - M.pd) * (1 - e) := by
      have : 0 ≤ (M.pm - M.pd) * (1 - e) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    nlinarith
  have e1 : s * ((M.pd - f) * (1 - e) / M.r) + (1 - s) * (M.pd - f) / M.r +
      (M.pm - M.pd) / M.r * (e * (1 - s) + M.r * I) =
      (s * ((M.pd - f) * (1 - e)) + (1 - s) * (M.pd - f) +
        (M.pm - M.pd) * (e * (1 - s) + M.r * I)) / M.r := by
    field_simp
  rw [e1]
  exact div_le_div_of_nonneg_right key hr.le

/-- An upper bound for the gain from never leaving:
`V(∞) − V(T) ≤ (|Πᵈ − f| + Πᵐ − Πᵈ)e^{−rT}/r`. -/
theorem selPayoffNever_sub_le (M : SelModel) (R : SelSurvival) (f : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    selPayoffNever M R f - selPayoff M R f T ≤
      (|M.pd - f| + (M.pm - M.pd)) * Real.exp (-M.r * T) / M.r := by
  have hr := M.r_pos
  have hpp := M.pd_lt_pm
  rw [selPayoffNever_sub M R f hT]
  have ht := (selW_tail_bounds R hr T).2
  have he := Real.exp_pos (-M.r * T)
  have hs0 := R.nonneg T
  have hs1 := R.le_one T
  set e := Real.exp (-M.r * T)
  set s := R.S T
  set J := ∫ τ in Set.Ioi T, selW R M.r τ
  have b1 : (M.pd - f) * s * e / M.r ≤ |M.pd - f| * e / M.r := by
    apply div_le_div_of_nonneg_right _ hr.le
    have : (M.pd - f) * s ≤ |M.pd - f| := by
      nlinarith [abs_nonneg (M.pd - f), le_abs_self (M.pd - f), neg_abs_le (M.pd - f)]
    exact mul_le_mul_of_nonneg_right this he.le
  have b2 : (M.pm - M.pd) * (J - e * (1 - s) / M.r) ≤ (M.pm - M.pd) * e / M.r := by
    have : J - e * (1 - s) / M.r ≤ e / M.r := by
      have : 0 ≤ e * (1 - s) / M.r := div_nonneg (mul_nonneg he.le (by linarith)) hr.le
      linarith
    have e2 : (M.pm - M.pd) * e / M.r = (M.pm - M.pd) * (e / M.r) := mul_div_assoc _ _ _
    rw [e2]
    exact mul_le_mul_of_nonneg_left this (by linarith)
  have e1 : (|M.pd - f| + (M.pm - M.pd)) * e / M.r =
      |M.pd - f| * e / M.r + (M.pm - M.pd) * e / M.r := by ring
  linarith

/-- **Equation (9.19)** (Tirole, §9.9, p. 382), sufficiency (global optimality). Let the rival's
survival function `S > 0` be differentiable on `t > 0` and let `F_i` be nonincreasing on
`t > 0` with `F_i(t) < Πᵐ`, satisfying (9.19) in the form
`S'(t)(Πᵐ − F_i(t)) = −rS(t)(F_i(t) − Πᵈ)` (the hazard `−S'/S` equals
`r(F_i − Πᵈ)/(Πᵐ − F_i)`). Then for the type `f = F_i(t*)`, `t* > 0`, leaving at `t*` is a best
response among all stopping times in `[0, +∞]`: the payoff increases up to `t*` and decreases
after it, `V(0) = 0 ≤ V(t*)`, and never leaving is the limit of `V(T)` as `T → ∞`. -/
theorem eq_9_19_best_response (M : SelModel) (R : SelSurvival) {Fi S' : ℝ → ℝ}
    (hSpos : ∀ t, 0 < t → 0 < R.S t) (hS : ∀ t, 0 < t → HasDerivAt R.S (S' t) t)
    (hode : ∀ t, 0 < t → S' t * (M.pm - Fi t) = -M.r * R.S t * (Fi t - M.pd))
    (hFi : AntitoneOn Fi (Set.Ioi 0)) (hFlt : ∀ t, 0 < t → Fi t < M.pm)
    {tstar : ℝ} (htstar : 0 < tstar) :
    SelIsBest M R (Fi tstar) tstar := by
  have hr := M.r_pos
  have hpp := M.pd_lt_pm
  set f := Fi tstar with hfdef
  have hfm : f < M.pm := hFlt tstar htstar
  set E := selPayoff M R f
  have hD : ∀ t, 0 < t → HasDerivAt E (Real.exp (-M.r * t) *
      (R.S t * (M.pd - f) - S' t * (M.pm - f) / M.r)) t :=
    fun t ht => selPayoff_hasDerivAt M R f (hS t ht)
  -- the sign of the derivative is the sign of `F_i(t) − f`
  have hsign : ∀ t, 0 < t → (Real.exp (-M.r * t) *
      (R.S t * (M.pd - f) - S' t * (M.pm - f) / M.r)) * (M.pm - Fi t) =
      Real.exp (-M.r * t) * R.S t * (M.pm - M.pd) * (Fi t - f) := by
    intro t ht
    have h := hode t ht
    have : (R.S t * (M.pd - f) - S' t * (M.pm - f) / M.r) * (M.pm - Fi t) =
        R.S t * (M.pm - M.pd) * (Fi t - f) := by
      field_simp
      linear_combination (-(M.pm - f)) * h
    rw [mul_assoc, this]
    ring
  have hderiv_nonneg : ∀ t, 0 < t → f ≤ Fi t → 0 ≤ deriv E t := by
    intro t ht hft
    rw [(hD t ht).deriv]
    have h1 := hsign t ht
    have h2 : 0 ≤ Real.exp (-M.r * t) * R.S t * (M.pm - M.pd) * (Fi t - f) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hSpos t ht).le) (by linarith))
        (by linarith)
    have h3 : 0 < M.pm - Fi t := by linarith [hFlt t ht]
    by_contra hc
    push Not at hc
    nlinarith [mul_neg_of_neg_of_pos hc h3]
  have hderiv_nonpos : ∀ t, 0 < t → Fi t ≤ f → deriv E t ≤ 0 := by
    intro t ht hft
    rw [(hD t ht).deriv]
    have h1 := hsign t ht
    have h2 : Real.exp (-M.r * t) * R.S t * (M.pm - M.pd) * (Fi t - f) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hSpos t ht).le) (by linarith))
        (by linarith)
    have h3 : 0 < M.pm - Fi t := by linarith [hFlt t ht]
    by_contra hc
    push Not at hc
    nlinarith [mul_pos hc h3]
  have hcont : ContinuousOn E (Set.Ioi 0) := fun t ht =>
    (hD t ht).continuousAt.continuousWithinAt
  -- increasing on `(0, t*]`
  have hmono : MonotoneOn E (Set.Ioc 0 tstar) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 tstar)
      (hcont.mono Set.Ioc_subset_Ioi_self) (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Ioc] at ht
      exact (hD t ht.1).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc] at ht
      exact hderiv_nonneg t ht.1 (hFi ht.1 htstar ht.2.le)
  -- decreasing on `[t*, ∞)`
  have hanti : AntitoneOn E (Set.Ici tstar) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici tstar)
      (hcont.mono (fun t ht => lt_of_lt_of_le htstar ht)) (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Ici] at ht
      exact (hD t (htstar.trans ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      exact hderiv_nonpos t (htstar.trans ht) (hFi htstar (htstar.trans ht) ht.le)
  have hfin : ∀ T, 0 < T → E T ≤ E tstar := by
    intro T hT
    rcases le_total T tstar with h | h
    · exact hmono ⟨hT, h⟩ ⟨htstar, le_rfl⟩ h
    · exact hanti (Set.mem_Ici.mpr le_rfl) (show T ∈ Set.Ici tstar from h) h
  set C := |M.pd - f| + (M.pm - M.pd)
  -- `V(0) = 0 ≤ V(t*)`
  have hzero : E 0 = 0 := by
    change selPayoff M R f 0 = 0
    unfold selPayoff woaLose
    simp [R.zero]
  have hge0 : 0 ≤ E tstar := by
    have ht : Filter.Tendsto (fun T => -(C * (1 - Real.exp (-M.r * T)) / M.r))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : Continuous (fun T => -(C * (1 - Real.exp (-M.r * T)) / M.r)) := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT htstar] with T hT
    have h1 := selPayoff_lower M R hfm.le hT.1.le
    have h2 : 0 ≤ (1 - R.S T) * (M.pm - f) / M.r :=
      div_nonneg (mul_nonneg (by linarith [R.le_one T]) (by linarith)) hr.le
    have h3 := hfin T hT.1
    rw [sub_div] at h1
    linarith
  -- never leaving
  have hnever : selPayoffNever M R f ≤ E tstar := by
    have ht : Filter.Tendsto (fun T => E tstar + C * Real.exp (-M.r * T) / M.r)
        Filter.atTop (nhds (E tstar)) := by
      have h1 : Filter.Tendsto (fun T => Real.exp (-M.r * T)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (Filter.tendsto_id.const_mul_atTop_of_neg (by linarith))
      have := ((h1.const_mul C).div_const M.r).const_add (E tstar)
      simpa using this
    refine ge_of_tendsto ht ?_
    filter_upwards [Filter.Ici_mem_atTop tstar] with T hT
    have h1 := selPayoffNever_sub_le M R f (htstar.le.trans hT)
    have h2 := hfin T (lt_of_lt_of_le htstar hT)
    linarith
  refine ⟨WithTop.coe_le_coe.mpr htstar.le, fun T' hT' => ?_⟩
  induction T' using WithTop.recTopCoe with
  | top => exact hnever
  | coe T' =>
    change E T' ≤ E tstar
    rcases eq_or_lt_of_le (WithTop.coe_le_coe.mp hT') with h | h
    · rw [← h, hzero]
      exact hge0
    · exact hfin T' h

/-! ### An explicit solution of (9.19): infinite selection (Figure 9.3a) -/

/-- An explicit rival survival function: `S(t) = s₀e^{−2r√t}` for `t > 0` (an atom
`1 − s₀` of exits at date 0), `S(t) = 1` for `t ≤ 0`. -/
noncomputable def selInstS (r s₀ : ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 1 else s₀ * Real.exp (-2 * r * Real.sqrt t)

/-- The survival function `selInstS` as a `SelSurvival` (`r ≥ 0`, `0 ≤ s₀ ≤ 1`). -/
noncomputable def selInst {r s₀ : ℝ} (hr : 0 ≤ r) (hs0 : 0 ≤ s₀) (hs1 : s₀ ≤ 1) :
    SelSurvival where
  S := selInstS r s₀
  anti a b hab := by
    unfold selInstS
    have hsq : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
    have h1 : Real.exp (-2 * r * Real.sqrt b) ≤ Real.exp (-2 * r * Real.sqrt a) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h2 : Real.exp (-2 * r * Real.sqrt b) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg b])
    split_ifs with hb ha
    · exact le_rfl
    · exact absurd (hab.trans hb) ha
    · nlinarith
    · exact mul_le_mul_of_nonneg_left h1 hs0
  nonneg t := by
    unfold selInstS
    split_ifs
    · norm_num
    · exact mul_nonneg hs0 (Real.exp_pos _).le
  le_one t := by
    unfold selInstS
    have h2 : Real.exp (-2 * r * Real.sqrt t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg t])
    split_ifs
    · exact le_rfl
    · nlinarith [Real.exp_pos (-2 * r * Real.sqrt t)]
  zero := by simp [selInstS]

/-- The explicit exit function `F(t) = Πᵈ + (Πᵐ − Πᵈ)/(1 + √t)`. -/
noncomputable def selInstF (M : SelModel) (t : ℝ) : ℝ :=
  M.pd + (M.pm - M.pd) / (1 + Real.sqrt t)

/-- **Figure 9.3(a)** (Tirole, §9.9, p. 382), stationary payoffs, infinite selection: the exit
function `F(t) = Πᵈ + (Πᵐ − Πᵈ)/(1 + √t)` starts at `F(0) = Πᵐ`, is strictly decreasing on
`[0, ∞)`, stays above `Πᵈ` and tends to `Πᵈ`; so at every date some types are still fighting
and the selection never stops. -/
theorem figure_9_3 (M : SelModel) :
    selInstF M 0 = M.pm ∧ StrictAntiOn (selInstF M) (Set.Ici 0) ∧
    (∀ t, M.pd < selInstF M t) ∧ (∀ t, 0 < t → selInstF M t < M.pm) ∧
    Filter.Tendsto (selInstF M) Filter.atTop (nhds M.pd) := by
  have hpp := M.pd_lt_pm
  refine ⟨by simp [selInstF], fun a ha b hb hab => ?_, fun t => ?_, fun t ht => ?_, ?_⟩
  · unfold selInstF
    have hsq : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt ha hab
    have := Real.sqrt_nonneg a
    have : (M.pm - M.pd) / (1 + Real.sqrt b) < (M.pm - M.pd) / (1 + Real.sqrt a) :=
      div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)
    linarith
  · unfold selInstF
    have := Real.sqrt_nonneg t
    have : 0 < (M.pm - M.pd) / (1 + Real.sqrt t) := div_pos (by linarith) (by linarith)
    linarith
  · unfold selInstF
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have : (M.pm - M.pd) / (1 + Real.sqrt t) < M.pm - M.pd := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  · have h1 : Filter.Tendsto (fun t => 1 + Real.sqrt t) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ 1 (Real.tendsto_sqrt_atTop)
    have h2 := (h1.inv_tendsto_atTop).const_mul (M.pm - M.pd)
    have h3 := h2.const_add M.pd
    simp only [mul_zero, add_zero] at h3
    convert h3 using 2 with t
    unfold selInstF
    simp [div_eq_mul_inv]

theorem selInstS_hasDerivAt {r s₀ t : ℝ} (ht : 0 < t) :
    HasDerivAt (selInstS r s₀) (-r * selInstS r s₀ t / Real.sqrt t) t := by
  have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have h := (((Real.hasDerivAt_sqrt ht.ne').const_mul (-2 * r)).exp).const_mul s₀
  have heq : selInstS r s₀ =ᶠ[nhds t] fun t => s₀ * Real.exp (-2 * r * Real.sqrt t) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    unfold selInstS
    simp only [not_le.mpr (Set.mem_Ioi.mp hu), ↓reduceIte]
  refine (h.congr_of_eventuallyEq heq).congr_deriv ?_
  unfold selInstS
  simp only [not_le.mpr ht, ↓reduceIte]
  field_simp

/-- **Equation (9.19)** (Tirole, §9.9, p. 382), an explicit solution and its equilibrium
verification. With `S(t) = s₀e^{−2r√t}` (`0 < s₀ ≤ 1`) and `F(t) = Πᵈ + (Πᵐ − Πᵈ)/(1 + √t)`:
`S(t) = G(F(t))` for `t > 0` with `G(x) = s₀e^{−2r(Πᵐ − x)/(x − Πᵈ)}`; the pair satisfies
(9.19) `S'(Πᵐ − F) = −rS(F − Πᵈ)`, i.e. `F − Πᵈ = (−(g/G)(F)F')(Πᵐ − F)/r`; and every type
`f ∈ (Πᵈ, Πᵐ)` best-responds by leaving at `t* = ((Πᵐ − Πᵈ)/(f − Πᵈ) − 1)²`, the date with
`F(t*) = f` (global optimality over `[0, +∞]`, `eq_9_19_best_response`). Types `f > Πᵐ` leave
at once and types `f < Πᵈ` never leave (`claim_9_9_b`); this `G` puts no mass below `Πᵈ`, so
it is a (symmetric) equilibrium of the natural-monopoly case `G(Πᵈ) = 0`. -/
theorem eq_9_19_instance (M : SelModel) {s₀ : ℝ} (hs0 : 0 < s₀) (hs1 : s₀ ≤ 1) :
    (∀ t, 0 < t → selInstS M.r s₀ t =
      s₀ * Real.exp (-2 * M.r * ((M.pm - selInstF M t) / (selInstF M t - M.pd)))) ∧
    (∀ t, 0 < t → (-M.r * selInstS M.r s₀ t / Real.sqrt t) * (M.pm - selInstF M t) =
      -M.r * selInstS M.r s₀ t * (selInstF M t - M.pd)) ∧
    ∀ f, M.pd < f → f < M.pm →
      0 < ((M.pm - M.pd) / (f - M.pd) - 1) ^ 2 ∧
      selInstF M (((M.pm - M.pd) / (f - M.pd) - 1) ^ 2) = f ∧
      SelIsBest M (selInst M.r_pos.le hs0.le hs1) f
        ((((M.pm - M.pd) / (f - M.pd) - 1) ^ 2 : ℝ) : WithTop ℝ) := by
  have hr := M.r_pos
  have hpp := M.pd_lt_pm
  have hode : ∀ t, 0 < t → (-M.r * selInstS M.r s₀ t / Real.sqrt t) * (M.pm - selInstF M t) =
      -M.r * selInstS M.r s₀ t * (selInstF M t - M.pd) := by
    intro t ht
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    unfold selInstF
    field_simp
    ring
  refine ⟨fun t ht => ?_, hode, fun f hf1 hf2 => ?_⟩
  · have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hratio : (M.pm - selInstF M t) / (selInstF M t - M.pd) = Real.sqrt t := by
      have : M.pm - M.pd ≠ 0 := by linarith
      have h1 : M.pm - selInstF M t = (M.pm - M.pd) * Real.sqrt t / (1 + Real.sqrt t) := by
        unfold selInstF
        field_simp
        ring
      have h2 : selInstF M t - M.pd = (M.pm - M.pd) / (1 + Real.sqrt t) := by
        unfold selInstF
        ring
      rw [h1, h2]
      field_simp
    rw [hratio]
    unfold selInstS
    simp only [not_le.mpr ht, ↓reduceIte]
  · set u := (M.pm - M.pd) / (f - M.pd) - 1 with hu
    have hu0 : 0 < u := by
      rw [hu, sub_pos, one_lt_div (by linarith)]
      linarith
    have hsq : Real.sqrt (u ^ 2) = u := Real.sqrt_sq hu0.le
    have hfd : f - M.pd ≠ 0 := by linarith
    have h1u : 1 + u = (M.pm - M.pd) / (f - M.pd) := by rw [hu]; ring
    have hF : selInstF M (u ^ 2) = f := by
      unfold selInstF
      rw [hsq, h1u]
      have : M.pm - M.pd ≠ 0 := by linarith
      field_simp
      ring
    refine ⟨by positivity, hF, ?_⟩
    have := eq_9_19_best_response M (selInst M.r_pos.le hs0.le hs1)
      (Fi := selInstF M) (S' := fun t => -M.r * selInstS M.r s₀ t / Real.sqrt t)
      (fun t ht => by
        change 0 < selInstS M.r s₀ t
        unfold selInstS
        simp only [not_le.mpr ht, ↓reduceIte]
        exact mul_pos hs0 (Real.exp_pos _))
      (fun t ht => selInstS_hasDerivAt ht) hode
      (fun a ha b hb hab => ((figure_9_3 M).2.1.antitoneOn) (Set.mem_Ici.mpr (le_of_lt ha))
        (Set.mem_Ici.mpr (le_of_lt hb)) hab)
      (fun t ht => (figure_9_3 M).2.2.2.1 t ht) (pow_pos hu0 2)
    rw [hF] at this
    exact this

/-! ### Monotonicity, inverse, boundary conditions (pp. 381-382) -/

/-- **Claim** (Tirole, §9.9, p. 382): a monotone exit-time function `T_i` is differentiable
almost everywhere (Lebesgue's theorem; the strict decrease of `T_i` is only cited, see the
source map). -/
theorem claim_9_9_f {T : ℝ → ℝ} (hT : Antitone T) :
    ∀ᵐ x ∂MeasureTheory.volume, DifferentiableAt ℝ T x := by
  filter_upwards [hT.neg.ae_differentiableAt] with x hx
  simpa using hx.neg

/-- **Claim** (Tirole, §9.9, p. 382), the definition `F_i ≡ T_i⁻¹`: a strictly decreasing
`T_i` has a left inverse `F_i` (`F_i(T_i(f)) = f`), the cost level that exits at date `t`. -/
theorem claim_9_9_g {T : ℝ → ℝ} (hT : StrictAnti T) :
    ∃ F : ℝ → ℝ, Function.LeftInverse F T :=
  ⟨Function.invFun T, Function.leftInverse_invFun hT.injective⟩

/-- **Footnote 64** (Tirole, p. 382): the rival gives up immediately (its types `f_j > Πᵐ` leave
at date 0, `claim_9_9_b`) with positive probability iff `G_j(Πᵐ) < 1`. -/
theorem footnote_9_64 (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ]
    (pm : ℝ) : 0 < μ (Set.Ioi pm) ↔ μ (Set.Iic pm) < 1 := by
  rw [← Set.compl_Iic, MeasureTheory.prob_compl_eq_one_sub measurableSet_Iic, tsub_pos_iff_lt]

/-- **Claim** (Tirole, §9.9, p. 382), the boundary condition `F_i(0) = Πᵐ`: if the rival gives up
at date 0 with positive probability (`S(t) ≤ s₀ < 1` for `t > 0`), every type `f < Πᵐ` strictly
prefers some positive stopping time to leaving at once (payoff `0`), so it waits to see whether
the rival gives up immediately; hence only types `f ≥ Πᵐ` leave at date 0. -/
theorem claim_9_9_i (M : SelModel) (R : SelSurvival) {s₀ : ℝ} (hs : s₀ < 1)
    (hS : ∀ t, 0 < t → R.S t ≤ s₀) {f : ℝ} (hf : f < M.pm) :
    selPayoff M R f 0 = 0 ∧ ∃ T, 0 < T ∧ 0 < selPayoff M R f T := by
  have hr := M.r_pos
  have hpp := M.pd_lt_pm
  refine ⟨by unfold selPayoff woaLose; simp [R.zero], ?_⟩
  set C := |M.pd - f| + (M.pm - M.pd)
  have hC : 0 < C := by have := abs_nonneg (M.pd - f); linarith
  set a := (1 - s₀) * (M.pm - f)
  have ha : 0 < a := mul_pos (by linarith) (by linarith)
  set T := a / (2 * C * M.r)
  have hT : 0 < T := div_pos ha (by positivity)
  refine ⟨T, hT, ?_⟩
  have hlow := selPayoff_lower M R hf.le hT.le
  have he : 1 - Real.exp (-M.r * T) ≤ M.r * T := by
    have := Real.add_one_le_exp (-M.r * T)
    linarith
  have hCT : C * (M.r * T) = a / 2 := by
    simp only [T]
    field_simp
  have h1 : a ≤ (1 - R.S T) * (M.pm - f) :=
    mul_le_mul_of_nonneg_right (by linarith [hS T hT]) (by linarith)
  have h2 : C * (1 - Real.exp (-M.r * T)) ≤ a / 2 := by
    rw [← hCT]
    exact mul_le_mul_of_nonneg_left he hC.le
  have h3 : 0 < ((1 - R.S T) * (M.pm - f) - C * (1 - Real.exp (-M.r * T))) / M.r :=
    div_pos (by linarith) hr
  linarith

/-- The hypotheses of `claim_9_9_i` hold for the explicit survival function `selInstS` with an
atom `1 − s₀ > 0` at date 0. -/
theorem claim_9_9_i_instance (M : SelModel) {s₀ : ℝ} (hs0 : 0 < s₀) (hs1 : s₀ < 1) {f : ℝ}
    (hf : f < M.pm) : ∃ T, 0 < T ∧ 0 < selPayoff M (selInst M.r_pos.le hs0.le hs1.le) f T := by
  refine (claim_9_9_i M _ hs1 (fun t ht => ?_) hf).2
  change selInstS M.r s₀ t ≤ s₀
  unfold selInstS
  simp only [not_le.mpr ht, ↓reduceIte]
  have : Real.exp (-2 * M.r * Real.sqrt t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg t, M.r_pos])
  nlinarith

/-- **Claim** (Tirole, §9.9, p. 382; Figure 9.3a): in equilibrium both events have positive
probability at every date `t`: the industry is still shared (both firms' costs below their
exit levels, probability `G₁(F₁(t))G₂(F₂(t)) > 0`) and one firm has dropped out (probability
`1 − G₁(F₁(t))G₂(F₂(t)) > 0`), provided `Πᵈ ≤ F_i(t) ≤ Πᵐ`, `G_i(Πᵈ) > 0` and `G_i(Πᵐ) < 1`. -/
theorem claim_9_9_j (M : SelModel) {G₁ G₂ : ℝ → ℝ} (hG₁ : Monotone G₁) (hG₂ : Monotone G₂)
    (h₁d : 0 < G₁ M.pd) (h₂d : 0 < G₂ M.pd) (h₁m : G₁ M.pm < 1) (h₂m : G₂ M.pm < 1)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Icc M.pd M.pm) (hx₂ : x₂ ∈ Set.Icc M.pd M.pm) :
    0 < G₁ x₁ * G₂ x₂ ∧ G₁ x₁ * G₂ x₂ < 1 := by
  have a1 := hG₁ hx₁.1
  have a2 := hG₂ hx₂.1
  have b1 := hG₁ hx₁.2
  have b2 := hG₂ hx₂.2
  refine ⟨mul_pos (by linarith) (by linarith), ?_⟩
  have : G₁ x₁ * G₂ x₂ ≤ G₁ x₁ * 1 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

/-! ### Finite selection (pp. 382-383) -/

/-- Average discounted duopoly profit from date `t` on,
`(AΠᵈ)(t) = ∫_t^∞ Πᵈ(s) r e^{−r(s−t)} ds` (Tirole, §9.9, p. 382). -/
noncomputable def selAvg (pdpath : ℝ → ℝ) (r t : ℝ) : ℝ :=
  ∫ s in Set.Ioi t, pdpath s * (r * Real.exp (-r * (s - t)))

theorem sel_kernel_integral {r : ℝ} (hr : 0 < r) (t : ℝ) :
    MeasureTheory.IntegrableOn (fun s => r * Real.exp (-r * (s - t))) (Set.Ioi t) ∧
    ∫ s in Set.Ioi t, r * Real.exp (-r * (s - t)) = 1 := by
  have hfun : (fun s => r * Real.exp (-r * (s - t))) =
      fun s => r * Real.exp (r * t) * Real.exp (-r * s) := by
    funext s
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  rw [hfun]
  refine ⟨(integrableOn_exp_mul_Ioi (by linarith) t).const_mul _, ?_⟩
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith)]
  have hAB : Real.exp (r * t) * Real.exp (-r * t) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hr0 : r ≠ 0 := hr.ne'
  rw [show r * Real.exp (r * t) * (-Real.exp (-r * t) / -r) =
    Real.exp (r * t) * Real.exp (-r * t) by rw [neg_div_neg_eq]; field_simp, hAB]

/-- **Claim** (Tirole, §9.9, p. 382), finite selection: a firm with cost `f` still in at `t₀`
and staying in a duopoly forever is indifferent between leaving and staying iff
`∫_{t₀}^∞ (Πᵈ(s) − f) r e^{−r(s−t₀)} ds = 0` iff `f = (AΠᵈ)(t₀)`; this replaces the boundary
condition at infinity by `F_i(t₀) = (AΠ_i^d)(t₀)`. -/
theorem claim_9_9_k {pdpath : ℝ → ℝ} {r : ℝ} (hr : 0 < r) {t₀ : ℝ}
    (hint : MeasureTheory.IntegrableOn (fun s => pdpath s * (r * Real.exp (-r * (s - t₀))))
      (Set.Ioi t₀)) (f : ℝ) :
    (∫ s in Set.Ioi t₀, (pdpath s - f) * (r * Real.exp (-r * (s - t₀)))) = 0 ↔
      f = selAvg pdpath r t₀ := by
  obtain ⟨hk, h1⟩ := sel_kernel_integral hr t₀
  have : (∫ s in Set.Ioi t₀, (pdpath s - f) * (r * Real.exp (-r * (s - t₀)))) =
      selAvg pdpath r t₀ - f := by
    simp_rw [sub_mul]
    rw [MeasureTheory.integral_sub hint (hk.const_mul f), MeasureTheory.integral_const_mul, h1,
      mul_one]
    rfl
  rw [this, sub_eq_zero, eq_comm]

/-- With constant duopoly profit, `(AΠᵈ)(t) = Πᵈ` (the stationary case of Figure 9.3a). -/
theorem selAvg_const {r : ℝ} (hr : 0 < r) (c t : ℝ) : selAvg (fun _ => c) r t = c := by
  unfold selAvg
  rw [MeasureTheory.integral_const_mul, (sel_kernel_integral hr t).2, mul_one]

/-- **Footnote 65** (Tirole, p. 383): if the duopoly profit `Πᵈ(s)` is nondecreasing (and
bounded), so is `(AΠᵈ)(t) = ∫₀^∞ Πᵈ(t + u) r e^{−ru} du`. -/
theorem footnote_9_65 {pdpath : ℝ → ℝ} (hmono : Monotone pdpath) {B : ℝ}
    (hB : ∀ s, |pdpath s| ≤ B) {r : ℝ} (hr : 0 < r) : Monotone (selAvg pdpath r) := by
  have hshift : ∀ t, selAvg pdpath r t =
      ∫ u in Set.Ioi (0 : ℝ), pdpath (u + t) * (r * Real.exp (-r * u)) := by
    intro t
    have h := (MeasureTheory.measurePreserving_add_right MeasureTheory.volume t
      ).setIntegral_preimage_emb (measurableEmbedding_addRight t)
      (fun s => pdpath s * (r * Real.exp (-r * (s - t)))) (Set.Ioi t)
    have hpre : (fun x => x + t) ⁻¹' Set.Ioi t = Set.Ioi 0 := by
      ext x
      simp
    rw [hpre] at h
    unfold selAvg
    rw [← h]
    simp only [add_sub_cancel_right]
  have hk : MeasureTheory.IntegrableOn (fun u => r * Real.exp (-r * u)) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul r
  have hint : ∀ t, MeasureTheory.IntegrableOn
      (fun u => pdpath (u + t) * (r * Real.exp (-r * u))) (Set.Ioi (0 : ℝ)) := by
    intro t
    refine MeasureTheory.Integrable.bdd_mul (c := B) hk ?_
      (Filter.Eventually.of_forall (fun u => ?_))
    · exact ((hmono.measurable).comp (measurable_id.add_const t)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact hB (u + t)
  intro t t' htt
  rw [hshift t, hshift t']
  refine MeasureTheory.setIntegral_mono_on (hint t) (hint t') measurableSet_Ioi
    (fun u _ => ?_)
  exact mul_le_mul_of_nonneg_right (hmono (by linarith)) (by positivity)

/-! ### Comparative statics in the symmetric case (p. 383) -/

/-- (9.19) in terms of the exit times: if `F(T(f)) = f` with `F'·T' = 1` at `t = T(f)`, then the
symmetric (9.19), `f − Πᵈ = (−h(f)F')(Πᵐ − f)/r` with hazard `h = g/G`, is equivalent to
`T'(f) = −h(f)(Πᵐ − f)/(r(f − Πᵈ))` (`f ≠ Πᵈ`). -/
theorem eq_9_19_exit_time (M : SelModel) {f h F' T' : ℝ} (hf : f ≠ M.pd) (hFT : F' * T' = 1) :
    f - M.pd = (-h * F') * ((M.pm - f) / M.r) ↔
      T' = -h * (M.pm - f) / (M.r * (f - M.pd)) := by
  have hr := M.r_pos.ne'
  have hfd : f - M.pd ≠ 0 := sub_ne_zero.mpr hf
  have hF' : F' ≠ 0 := by rintro rfl; simp at hFT
  have hT' : T' ≠ 0 := by rintro rfl; simp at hFT
  have hF : F' = 1 / T' := by field_simp; linarith
  rw [hF]
  constructor
  · intro h1
    field_simp at h1 ⊢
    linarith
  · intro h1
    have hne : -h * (M.pm - f) ≠ 0 := by
      intro h0
      apply hT'
      rw [h1, h0, zero_div]
    have hh : h ≠ 0 := fun h0 => hne (by rw [h0]; ring)
    have hm : M.pm - f ≠ 0 := fun h0 => hne (by rw [h0]; ring)
    rw [h1]
    field_simp

/-- **Claim** (Tirole, §9.9, p. 383), symmetric comparative statics ("it can be shown"; precise
version via footnote 66): if the hazard rate `h = g/G` of the cost distribution rises pointwise
(`h₁ ≤ h₂` on `(Πᵈ, Πᵐ)`), selection takes longer: exit times solving the symmetric (9.19),
`T'(f) = −h(f)(Πᵐ − f)/(r(f − Πᵈ))` (`eq_9_19_exit_time`), with `T(Πᵐ) = 0` (`F(0) = Πᵐ`)
satisfy `T₁(f) ≤ T₂(f)` for all `f ∈ (Πᵈ, Πᵐ]`. -/
theorem claim_9_9_m (M : SelModel) {h₁ h₂ T₁ T₂ : ℝ → ℝ}
    (hT₁ : ∀ f ∈ Set.Ioo M.pd M.pm,
      HasDerivAt T₁ (-h₁ f * (M.pm - f) / (M.r * (f - M.pd))) f)
    (hT₂ : ∀ f ∈ Set.Ioo M.pd M.pm,
      HasDerivAt T₂ (-h₂ f * (M.pm - f) / (M.r * (f - M.pd))) f)
    (hc₁ : ContinuousOn T₁ (Set.Ioc M.pd M.pm)) (hc₂ : ContinuousOn T₂ (Set.Ioc M.pd M.pm))
    (h₁m : T₁ M.pm = 0) (h₂m : T₂ M.pm = 0) (hh : ∀ f ∈ Set.Ioo M.pd M.pm, h₁ f ≤ h₂ f) :
    ∀ f ∈ Set.Ioc M.pd M.pm, T₁ f ≤ T₂ f := by
  have hr := M.r_pos
  have hpp := M.pd_lt_pm
  have hanti : AntitoneOn (fun f => T₂ f - T₁ f) (Set.Ioc M.pd M.pm) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _) (hc₂.sub hc₁) (fun f hf => ?_)
      (fun f hf => ?_)
    · rw [interior_Ioc] at hf
      exact ((hT₂ f hf).sub (hT₁ f hf)).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc] at hf
      refine (((hT₂ f hf).sub (hT₁ f hf)).deriv).trans_le ?_
      have h1 := hh f hf
      have h2 : 0 < M.r * (f - M.pd) := mul_pos hr (by linarith [hf.1])
      have h3 : 0 ≤ M.pm - f := by linarith [hf.2]
      rw [← sub_div]
      apply div_nonpos_of_nonpos_of_nonneg _ h2.le
      nlinarith
  intro f hf
  have := hanti hf ⟨hpp, le_rfl⟩ hf.2
  simp only [h₁m, h₂m, sub_zero] at this
  linarith

/-- The hypotheses of `claim_9_9_m` are satisfiable: hazards `h_k(x) = c_k(x − Πᵈ)/(Πᵐ − x)`
give the exit times `T_k(f) = c_k(Πᵐ − f)/r`, and `c₁ ≤ c₂` gives `T₁ ≤ T₂`. -/
theorem claim_9_9_m_instance (M : SelModel) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    ∀ f ∈ Set.Ioc M.pd M.pm, c₁ * (M.pm - f) / M.r ≤ c₂ * (M.pm - f) / M.r := by
  have hr := M.r_pos
  have hT : ∀ c : ℝ, ∀ f ∈ Set.Ioo M.pd M.pm, HasDerivAt (fun f => c * (M.pm - f) / M.r)
      (-(fun x => c * (x - M.pd) / (M.pm - x)) f * (M.pm - f) / (M.r * (f - M.pd))) f := by
    intro c f hf
    have h1 : M.pm - f ≠ 0 := by linarith [hf.2]
    have h2 : f - M.pd ≠ 0 := by linarith [hf.1]
    have := (((hasDerivAt_id' f).const_sub M.pm).const_mul c).div_const M.r
    convert this using 1
    field_simp
  refine claim_9_9_m M (hT c₁) (hT c₂) (by fun_prop) (by fun_prop) (by simp) (by simp)
    (fun f hf => ?_)
  have h1 : 0 < M.pm - f := by linarith [hf.2]
  have h2 : 0 ≤ f - M.pd := by linarith [hf.1]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc h2) h1.le

/-- **Claim** (Tirole, §9.9, p. 383), the second meaning of "selecting the fittest" in the
symmetric case: with a common strictly decreasing exit time `T`, if `f₁ < f₂` then firm 2
leaves first (`T(f₂) < T(f₁)`), so the surviving firm is the more efficient one. -/
theorem claim_9_9_o {T : ℝ → ℝ} (hT : StrictAnti T) {f₁ f₂ : ℝ} (h : f₁ < f₂) :
    T f₂ < T f₁ := hT h

/-! ### Asymmetric equilibria and the selection of the wrong firm (p. 383) -/

/-- The exit function `F_c(t) = Πᵈ + (Πᵐ − Πᵈ)/(1 + c√t)` (`c > 0`; `c = 1` is `selInstF`). -/
noncomputable def selAsymF (M : SelModel) (c t : ℝ) : ℝ :=
  M.pd + (M.pm - M.pd) / (1 + c * Real.sqrt t)

/-- The exit date `T_c(f) = (((Πᵐ − Πᵈ)/(f − Πᵈ) − 1)/c)²` of type `f`, the inverse of `F_c`. -/
noncomputable def selAsymT (M : SelModel) (c f : ℝ) : ℝ :=
  (((M.pm - M.pd) / (f - M.pd) - 1) / c) ^ 2

/-- The cost distribution `G(x) = s₀e^{−2r(Πᵐ − x)/(k(x − Πᵈ))}` on `(Πᵈ, Πᵐ)` (an atom
`1 − s₀` above `Πᵐ`, no mass below `Πᵈ`). -/
noncomputable def selAsymG (M : SelModel) (k s₀ x : ℝ) : ℝ :=
  s₀ * Real.exp (-2 * M.r * ((M.pm - x) / (k * (x - M.pd))))

/-- `F_c` is strictly decreasing on `[0, ∞)` and below `Πᵐ` for `t > 0`. -/
theorem selAsymF_props (M : SelModel) {c : ℝ} (hc : 0 < c) :
    StrictAntiOn (selAsymF M c) (Set.Ici 0) ∧ ∀ t, 0 < t → selAsymF M c t < M.pm := by
  have hpp := M.pd_lt_pm
  refine ⟨fun a ha b hb hab => ?_, fun t ht => ?_⟩
  · unfold selAsymF
    have hsq : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt ha hab
    have := Real.sqrt_nonneg a
    have : (M.pm - M.pd) / (1 + c * Real.sqrt b) < (M.pm - M.pd) / (1 + c * Real.sqrt a) :=
      div_lt_div_of_pos_left (by linarith) (by positivity) (by nlinarith)
    linarith
  · unfold selAsymF
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hcs : 0 < c * Real.sqrt t := mul_pos hc hs
    have : (M.pm - M.pd) / (1 + c * Real.sqrt t) < M.pm - M.pd := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    linarith

/-- (9.19) for the pair `F_c`, `S(t) = s₀e^{−2(r/c)√t}`: `S'(Πᵐ − F_c) = −rS(F_c − Πᵈ)`. -/
theorem selAsym_ode (M : SelModel) {c s₀ : ℝ} (hc : 0 < c) {t : ℝ} (ht : 0 < t) :
    (-(M.r / c) * selInstS (M.r / c) s₀ t / Real.sqrt t) * (M.pm - selAsymF M c t) =
      -M.r * selInstS (M.r / c) s₀ t * (selAsymF M c t - M.pd) := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h1 : 0 < 1 + c * Real.sqrt t := by positivity
  unfold selAsymF
  field_simp
  ring

/-- Against the rival survival function `S(t) = s₀e^{−2(r/c)√t}`, every type `f ∈ (Πᵈ, Πᵐ)`
best-responds (globally, over `[0, +∞]`) by leaving at `T_c(f) > 0`, where `F_c(T_c(f)) = f`. -/
theorem selAsym_best (M : SelModel) {c s₀ : ℝ} (hc : 0 < c) (hs0 : 0 < s₀) (hs1 : s₀ ≤ 1)
    {f : ℝ} (hf1 : M.pd < f) (hf2 : f < M.pm) :
    0 < selAsymT M c f ∧ selAsymF M c (selAsymT M c f) = f ∧
      SelIsBest M (selInst (div_nonneg M.r_pos.le hc.le) hs0.le hs1) f
        ((selAsymT M c f : ℝ) : WithTop ℝ) := by
  have hr := M.r_pos
  have hpp := M.pd_lt_pm
  set u := (M.pm - M.pd) / (f - M.pd) - 1 with hu
  have hu0 : 0 < u := by
    rw [hu, sub_pos, one_lt_div (by linarith)]
    linarith
  have hT : selAsymT M c f = (u / c) ^ 2 := rfl
  have hsq : Real.sqrt ((u / c) ^ 2) = u / c := Real.sqrt_sq (div_pos hu0 hc).le
  have h1u : 1 + u = (M.pm - M.pd) / (f - M.pd) := by rw [hu]; ring
  have hF : selAsymF M c (selAsymT M c f) = f := by
    rw [hT]
    unfold selAsymF
    rw [hsq, show c * (u / c) = u by field_simp, h1u]
    have : M.pm - M.pd ≠ 0 := by linarith
    have : f - M.pd ≠ 0 := by linarith
    field_simp
    ring
  have hTpos : 0 < selAsymT M c f := by rw [hT]; exact pow_pos (div_pos hu0 hc) 2
  refine ⟨hTpos, hF, ?_⟩
  have := eq_9_19_best_response M (selInst (div_nonneg hr.le hc.le) hs0.le hs1)
    (Fi := selAsymF M c) (S' := fun t => -(M.r / c) * selInstS (M.r / c) s₀ t / Real.sqrt t)
    (fun t ht => by
      change 0 < selInstS (M.r / c) s₀ t
      unfold selInstS
      simp only [not_le.mpr ht, ↓reduceIte]
      exact mul_pos hs0 (Real.exp_pos _))
    (fun t ht => selInstS_hasDerivAt ht) (fun t ht => selAsym_ode M hc ht)
    (fun a ha b hb hab => ((selAsymF_props M hc).1.antitoneOn) (Set.mem_Ici.mpr (le_of_lt ha))
      (Set.mem_Ici.mpr (le_of_lt hb)) hab)
    (fun t ht => (selAsymF_props M hc).2 t ht) hTpos
  rw [hF] at this
  exact this

/-- `G` is strictly increasing on `(Πᵈ, Πᵐ)`, so every subinterval has positive probability. -/
theorem selAsymG_lt (M : SelModel) {k s₀ a b : ℝ} (hk : 0 < k) (hs0 : 0 < s₀)
    (ha : M.pd < a) (hab : a < b) (hb : b < M.pm) : selAsymG M k s₀ a < selAsymG M k s₀ b := by
  have hr := M.r_pos
  unfold selAsymG
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hs0
  have h1 : (M.pm - b) / (k * (b - M.pd)) < (M.pm - a) / (k * (a - M.pd)) := by
    rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith [mul_pos hk (sub_pos.2 hab), mul_pos hk (sub_pos.2 ha)]
  nlinarith

/-- **Claim** (Tirole, §9.9, p. 383): asymmetric equilibria of the war of attrition. For any
`c₁, c₂ > 0` and `s₁, s₂ ∈ (0, 1]`, let firm `i` have the cost distribution
`Gᵢ(x) = sᵢe^{−2r(Πᵐ − x)/(c₁c₂(x − Πᵈ))}` on `(Πᵈ, Πᵐ)` (atom `1 − sᵢ` above `Πᵐ`) and the exit
function `F_{cᵢ}(t) = Πᵈ + (Πᵐ − Πᵈ)/(1 + cᵢ√t)`. Then (i) firm 1's exit-time survival function
is `S₁(t) = s₁e^{−2(r/c₂)√t} = G₁(F_{c₁}(t))` and firm 2's is
`S₂(t) = s₂e^{−2(r/c₁)√t} = G₂(F_{c₂}(t))` (`t > 0`); (ii) against `S₂` every type
`f ∈ (Πᵈ, Πᵐ)` of firm 1 best-responds by leaving at `T_{c₁}(f)` (where `F_{c₁} = f`), and
symmetrically for firm 2 (global optimality over `[0, +∞]`); the types `f > Πᵐ` (leave at once)
and `f < Πᵈ` (never leave) are covered by `claim_9_9_b`. This is the asymmetric system (9.19). -/
theorem claim_9_9_o_asym (M : SelModel) {c₁ c₂ s₁ s₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hs₁ : 0 < s₁) (hs₁' : s₁ ≤ 1) (hs₂ : 0 < s₂) (hs₂' : s₂ ≤ 1) :
    (∀ t, 0 < t → selInstS (M.r / c₂) s₁ t = selAsymG M (c₁ * c₂) s₁ (selAsymF M c₁ t)) ∧
    (∀ t, 0 < t → selInstS (M.r / c₁) s₂ t = selAsymG M (c₁ * c₂) s₂ (selAsymF M c₂ t)) ∧
    (∀ f, M.pd < f → f < M.pm → 0 < selAsymT M c₁ f ∧ selAsymF M c₁ (selAsymT M c₁ f) = f ∧
      SelIsBest M (selInst (div_nonneg M.r_pos.le hc₁.le) hs₂.le hs₂') f
        ((selAsymT M c₁ f : ℝ) : WithTop ℝ)) ∧
    (∀ f, M.pd < f → f < M.pm → 0 < selAsymT M c₂ f ∧ selAsymF M c₂ (selAsymT M c₂ f) = f ∧
      SelIsBest M (selInst (div_nonneg M.r_pos.le hc₂.le) hs₁.le hs₁') f
        ((selAsymT M c₂ f : ℝ) : WithTop ℝ)) := by
  have hpp := M.pd_lt_pm
  have hcons : ∀ {c c' s₀ : ℝ}, 0 < c → 0 < c' → ∀ t, 0 < t →
      selInstS (M.r / c') s₀ t = selAsymG M (c * c') s₀ (selAsymF M c t) := by
    intro c c' s₀ hc hc' t ht
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have h1 : 0 < 1 + c * Real.sqrt t := by positivity
    have hratio : (M.pm - selAsymF M c t) / (c * c' * (selAsymF M c t - M.pd)) =
        Real.sqrt t / c' := by
      have hD : M.pm - M.pd ≠ 0 := by linarith
      have e1 : M.pm - selAsymF M c t = (M.pm - M.pd) * (c * Real.sqrt t) / (1 + c * Real.sqrt t)
          := by
        unfold selAsymF
        field_simp
        ring
      have e2 : selAsymF M c t - M.pd = (M.pm - M.pd) / (1 + c * Real.sqrt t) := by
        unfold selAsymF
        ring
      rw [e1, e2]
      field_simp
    unfold selAsymG selInstS
    rw [hratio]
    simp only [not_le.mpr ht, ↓reduceIte]
    congr 2
    ring
  refine ⟨hcons hc₁ hc₂, fun t ht => ?_, fun f hf1 hf2 => selAsym_best M hc₁ hs₂ hs₂' hf1 hf2,
    fun f hf1 hf2 => selAsym_best M hc₂ hs₁ hs₁' hf1 hf2⟩
  rw [hcons hc₂ hc₁ t ht, mul_comm]

/-- **Claim** (Tirole, §9.9, p. 383): "competition may select the wrong firm". In the asymmetric
equilibrium of `claim_9_9_o_asym` with `c₁ = 2`, `c₂ = 1` (any `s₁, s₂ ∈ (0, 1]`, so in
particular different cost distributions), write `Δ = Πᵐ − Πᵈ`. Every type pair with
`f₁ ∈ (Πᵈ + 2Δ/5, Πᵈ + Δ/2)` and `f₂ ∈ (Πᵈ + Δ/2, Πᵈ + 4Δ/7)` has `f₁ < f₂` but firm 1 leaves
first (`T₁(f₁) < T₂(f₂)`), so the higher-cost firm 2 survives; and this event has positive
probability `(G₁(Πᵈ + Δ/2) − G₁(Πᵈ + 2Δ/5))(G₂(Πᵈ + 4Δ/7) − G₂(Πᵈ + Δ/2)) > 0` under
independent draws. -/
theorem claim_9_9_o_wrong (M : SelModel) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    (∀ f₁ f₂, M.pd + 2 * (M.pm - M.pd) / 5 < f₁ → f₁ < M.pd + (M.pm - M.pd) / 2 →
      M.pd + (M.pm - M.pd) / 2 < f₂ → f₂ < M.pd + 4 * (M.pm - M.pd) / 7 →
        f₁ < f₂ ∧ selAsymT M 2 f₁ < selAsymT M 1 f₂) ∧
    0 < (selAsymG M (2 * 1) s₁ (M.pd + (M.pm - M.pd) / 2) -
        selAsymG M (2 * 1) s₁ (M.pd + 2 * (M.pm - M.pd) / 5)) *
      (selAsymG M (2 * 1) s₂ (M.pd + 4 * (M.pm - M.pd) / 7) -
        selAsymG M (2 * 1) s₂ (M.pd + (M.pm - M.pd) / 2)) := by
  have hpp := M.pd_lt_pm
  set D := M.pm - M.pd with hD
  have hD0 : 0 < D := by rw [hD]; linarith
  refine ⟨fun f₁ f₂ h1 h2 h3 h4 => ⟨by linarith, ?_⟩, mul_pos (sub_pos.2 ?_) (sub_pos.2 ?_)⟩
  · have hf1 : 0 < f₁ - M.pd := by linarith
    have hf2 : 0 < f₂ - M.pd := by linarith
    have hu1 : D / (f₁ - M.pd) < 5 / 2 := by rw [div_lt_iff₀ hf1]; linarith
    have hu1' : 2 < D / (f₁ - M.pd) := by rw [lt_div_iff₀ hf1]; linarith
    have hu2 : 7 / 4 < D / (f₂ - M.pd) := by rw [lt_div_iff₀ hf2]; linarith
    unfold selAsymT
    rw [← hD]
    nlinarith
  · exact selAsymG_lt M (by norm_num) hs₁ (by linarith) (by linarith) (by linarith)
  · exact selAsymG_lt M (by norm_num) hs₂ (by linarith) (by linarith) (by linarith)

/-- An instance of `claim_9_9_o_asym` and `claim_9_9_o_wrong` with different cost distributions:
`selExample` (`Πᵈ = 1`, `Πᵐ = 2`, `r = 1`), `s₁ = 1/2`, `s₂ = 1` (`G₁ ≠ G₂`): the higher-cost
firm 2 with `f₂ = 31/20` outlasts firm 1 with `f₁ = 29/20`. -/
theorem claim_9_9_o_wrong_instance :
    selAsymG selExample 2 (1 / 2) (3 / 2) ≠ selAsymG selExample 2 1 (3 / 2) ∧
      (29 / 20 : ℝ) < 31 / 20 ∧ selAsymT selExample 2 (29 / 20) < selAsymT selExample 1 (31 / 20) ∧
      SelIsBest selExample (selInst (div_nonneg selExample.r_pos.le (by norm_num : (0 : ℝ) ≤ 2))
        (by norm_num : (0 : ℝ) ≤ 1) le_rfl) (29 / 20)
        ((selAsymT selExample 2 (29 / 20) : ℝ) : WithTop ℝ) ∧
      SelIsBest selExample (selInst (div_nonneg selExample.r_pos.le (by norm_num : (0 : ℝ) ≤ 1))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) (31 / 20)
        ((selAsymT selExample 1 (31 / 20) : ℝ) : WithTop ℝ) := by
  have hA := claim_9_9_o_asym selExample (c₁ := 2) (c₂ := 1) (s₁ := 1 / 2) (s₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
  have hW := (claim_9_9_o_wrong selExample (s₁ := 1 / 2) (s₂ := 1) (by norm_num)
    (by norm_num)).1 (29 / 20) (31 / 20) (by simp [selExample]; norm_num)
    (by simp [selExample]; norm_num) (by simp [selExample]; norm_num)
    (by simp [selExample]; norm_num)
  refine ⟨?_, hW.1, hW.2, (hA.2.2.1 (29 / 20) (by simp [selExample]; norm_num)
    (by simp [selExample]; norm_num)).2.2, (hA.2.2.2 (31 / 20) (by simp [selExample]; norm_num)
    (by simp [selExample]; norm_num)).2.2⟩
  unfold selAsymG
  have := Real.exp_pos (-2 * selExample.r * ((selExample.pm - 3 / 2) /
    (2 * (3 / 2 - selExample.pd))))
  intro h
  nlinarith

/-! ### Multimarket wars of attrition (Fudenberg-Kreps 1987, p. 383) -/

/-- **Claim** (Tirole, §9.9, p. 383; Fudenberg-Kreps 1987): with `N − k > 0` rivals not yet
conceded, the incumbent's cost of staying `(N − k)(f₀ − Πᵈ)` and expected gain
`(N − k)(−(g/G)F')(Πᵐ − f₀)/r` are both multiplied by `N − k`, so its indifference condition is
exactly (9.19): the differential equation, hence the equilibrium, is unchanged. -/
theorem claim_9_9_q {N k : ℕ} (hk : k < N) (M : SelModel) (f₀ hazard : ℝ) :
    ((N : ℝ) - k) * (f₀ - M.pd) = ((N : ℝ) - k) * (hazard * ((M.pm - f₀) / M.r)) ↔
      f₀ - M.pd = hazard * ((M.pm - f₀) / M.r) := by
  have : (0 : ℝ) < (N : ℝ) - k := by
    have : (k : ℝ) < N := by exact_mod_cast hk
    linarith
  exact mul_right_inj' this.ne'

/-- **Claim** (Tirole, §9.9, p. 383): without informational leakage firm 0 wages `N` independent
identical wars of attrition, each obeying (9.19); in particular a single market (`k = N − 1`)
gives (9.19) itself. -/
theorem claim_9_9_p {N : ℕ} (hN : 0 < N) (M : SelModel) (f₀ hazard : ℝ) :
    ((N : ℝ) - (N - 1 : ℕ)) * (f₀ - M.pd) =
        ((N : ℝ) - (N - 1 : ℕ)) * (hazard * ((M.pm - f₀) / M.r)) ↔
      f₀ - M.pd = hazard * ((M.pm - f₀) / M.r) :=
  claim_9_9_q (Nat.sub_lt hN one_pos) M f₀ hazard

/-! ### Cross-references to Chapter 8 (footnotes 58-59) -/

/-- **Footnote 58** (Tirole, p. 380), recalling Chapter 8: under complete information, in the
symmetric war of attrition each firm is indifferent between staying and exiting at each
instant (every stopping time is worth 0), so both firms expect no profit ex ante. -/
theorem footnote_9_58 {d m r : ℝ} (hd : d < 0) (hm : 0 < m) (hr : 0 < r) :
    (∀ T, 0 ≤ T → woaExpPayoff d m r (woaHazard d m r) (some T) = 0) ∧
    woaExpPayoff d m r (woaHazard d m r) none = 0 ∧
    woaMixedPayoff d m r (woaHazard d m r) (woaHazard d m r) = 0 :=
  claim_8_1_m_indifferent hd hm hr

/-- **Footnote 59** (Tirole, p. 380): under complete information there exist several equilibria
(the two asymmetric pure equilibria besides the symmetric one; Chapter 8, footnote 14). -/
theorem footnote_9_59 {d m r : ℝ} (hd : d < 0) (hm : 0 < m) (hr : 0 < r) :
    IsWoaPureNash d m r none (some 0) ∧ IsWoaPureNash d m r (some 0) none ∧
    woaPayoff d m r none (some 0) ≠ woaPayoff d m r (some 0) none := by
  obtain ⟨h1, h2, h3, h4, -⟩ := footnote_8_14 hd hm hr
  refine ⟨h1, h2, ?_⟩
  rw [h3, h4]
  exact (div_pos hm hr).ne'

end TIO.InformationStrategicBehavior

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exercises 9.2-9.3: incomplete-information wars of attrition

Tirole, Exercises 9.2 and 9.3 (p. 384), Answers and Hints (pp. 384-385), footnote 67.

* **Exercise 9.2 (Riley 1980).** The expected payoff `v(1 − S(T)) − ∫₀ᵀ S` (`rileyPayoff`,
  `rileyNever`) and its derivative (`rileyPayoff_hasDerivAt`); (i) the first-order condition
  is the printed system `V_jV_i'g(V_i) = 1 − G(V_i)` (`exercise_9_2_i`); (ii) for
  `G(v) = 1 − e^{−v}`, `V₁ = K√t`, `V₂ = (2/K)√t` solve it (`exercise_9_2_ii`) and form an
  equilibrium for every `K > 0`, with global optimality over all dates and never dropping out
  (`exercise_9_2_ii_eqm`, via `riley_best_response`, `rileyExpS`, `rileyPhi`); the printed
  `K = 0` fails (`exercise_9_2_ii_K_zero`).
* **Exercise 9.3 (Kreps-Wilson 1982).** Footnote 67's Bayes limit (`footnote_9_67`); the hazard
  equation `q̇ = q/(a(1 − t))` (`exercise_9_3_i_hazard`); (i) `q_t = k p_t^{b/a}`
  (`exercise_9_3_i`), `k = 1` (`exercise_9_3_i_k`), explicit paths and the common-date
  characterisation (`exercise_9_3_i_path`); (ii) an atom at date 0 is needed off the curve
  (`exercise_9_3_ii_atom`), its size and the posterior jump (`exercise_9_3_ii`, `kwBayes`), and
  the weak types' payoffs with comparative statics in `a`, `b`, `p`, `q`
  (`kwWeak2Payoff`, `exercise_9_3_ii_payoff`).

Departures: the printed `K ∈ [0, +∞)` is corrected to `K > 0`; the atom at date 0 is needed only
when `q₀ ≠ p₀^{b/a}`; the "intuitive arguments" are formalised as first-order conditions of the
explicit expected payoffs.
-/

namespace TIO.InformationStrategicBehavior

/-! ### Exercise 9.2: Riley's war of attrition -/

/-- **Exercise 9.2** (Tirole, p. 384; Riley 1980), the expected payoff of an animal with
valuation `v` that drops out at date `T` (if the rival is still there): it wins the prize with
the probability `1 − S(T)` that the rival has left before `T`, and pays the expected time
`E[min(T, T_j)] = ∫₀ᵀ S(τ)dτ` (`S(τ) = Prob[T_j ≥ τ]`), so the payoff is
`v(1 − S(T)) − ∫₀ᵀ S(τ)dτ` (winner `v − t`, loser `−t`). -/
noncomputable def rileyPayoff (R : SelSurvival) (v T : ℝ) : ℝ :=
  v * (1 - R.S T) - ∫ τ in (0 : ℝ)..T, R.S τ

/-- The payoff of never dropping out when `S(t) → S∞`: `v(1 − S∞) − ∫₀^∞ S(τ)dτ`. -/
noncomputable def rileyNever (R : SelSurvival) (v sinf : ℝ) : ℝ :=
  v * (1 - sinf) - ∫ τ in Set.Ioi (0 : ℝ), R.S τ

/-- The marginal value of waiting in Riley's war of attrition: `−vS'(T) − S(T)`. -/
theorem rileyPayoff_hasDerivAt (R : SelSurvival) (v : ℝ) {T S' : ℝ}
    (hS : HasDerivAt R.S S' T) : HasDerivAt (rileyPayoff R v) (-v * S' - R.S T) T := by
  have hI : HasDerivAt (fun t => ∫ τ in (0 : ℝ)..t, R.S τ) (R.S T) T :=
    intervalIntegral.integral_hasDerivAt_right R.anti.intervalIntegrable
      R.anti.measurable.stronglyMeasurable.stronglyMeasurableAtFilter hS.continuousAt
  have h := ((hS.const_sub 1).const_mul v).sub hI
  exact h.congr_deriv (by ring)

/-- **Exercise 9.2(i)** (Tirole, p. 384; Answer p. 385). If, for `t > 0`, the rival `j` is
still in at `t` iff its valuation is at least `V_j(t)` (`S(t) = 1 − G(V_j(t))`), and dropping
out at `T > 0` is locally optimal for the valuation `v = V_i(T)`, then
`V_i(T)V_j'(T)g(V_j(T)) = 1 − G(V_j(T))`: the cost `dt` of waiting equals the prize times the
conditional probability `g(V_j)V_j'dt/(1 − G(V_j))` that the rival gives up. With the roles of
`i` and `j` exchanged this is the printed system `V_j(t)V_i'(t)g(V_i(t)) = 1 − G(V_i(t))`. -/
theorem exercise_9_2_i (R : SelSurvival) {G Vi Vj : ℝ → ℝ} {g Vj' T : ℝ} (hT : 0 < T)
    (hSG : ∀ s, 0 < s → R.S s = 1 - G (Vj s)) (hG : HasDerivAt G g (Vj T))
    (hV : HasDerivAt Vj Vj' T) (hmax : IsLocalMax (rileyPayoff R (Vi T)) T) :
    Vi T * Vj' * g = 1 - G (Vj T) := by
  have hS : HasDerivAt R.S (-(g * Vj')) T := by
    refine ((hG.comp T hV).const_sub 1).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hT] with s hs
    exact hSG s hs
  have h0 := hmax.hasDerivAt_eq_zero (rileyPayoff_hasDerivAt R (Vi T) hS)
  rw [hSG T hT] at h0
  linarith

/-- The survival function `S(t) = e^{−c√t}` of the rival's drop-out date when its valuation is
exponential, `G(v) = 1 − e^{−v}`, and it drops out at `t` when its valuation is `c√t`
(`√t = 0` for `t ≤ 0`, so `S(t) = 1` there). -/
noncomputable def rileyExpS {c : ℝ} (hc : 0 ≤ c) : SelSurvival where
  S t := Real.exp (-c * Real.sqrt t)
  anti a b hab := by
    change Real.exp (-c * Real.sqrt b) ≤ Real.exp (-c * Real.sqrt a)
    have := Real.sqrt_le_sqrt hab
    exact Real.exp_le_exp.mpr (by nlinarith)
  nonneg t := (Real.exp_pos _).le
  le_one t := Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg t])
  zero := by simp

/-- The antiderivative `Φ(τ) = −(2/c)(√τ + 1/c)e^{−c√τ}` of `e^{−c√τ}`. -/
noncomputable def rileyPhi (c τ : ℝ) : ℝ :=
  -(2 / c) * (Real.sqrt τ + 1 / c) * Real.exp (-c * Real.sqrt τ)

theorem rileyPhi_hasDerivAt {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    HasDerivAt (rileyPhi c) (Real.exp (-c * Real.sqrt τ)) τ := by
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have h1 := Real.hasDerivAt_sqrt hτ.ne'
  have h := ((h1.add_const (1 / c)).const_mul (-(2 / c))).mul ((h1.const_mul (-c)).exp)
  unfold rileyPhi
  convert h using 1
  field_simp
  ring

theorem rileyPhi_continuous (c : ℝ) : Continuous (rileyPhi c) := by
  unfold rileyPhi
  fun_prop

theorem rileyPhi_tendsto {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (rileyPhi c) Filter.atTop (nhds 0) := by
  have hsq : Filter.Tendsto (fun τ => c * Real.sqrt τ) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.const_mul_atTop hc
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hsq
  have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero).comp hsq
  have h3 := ((h1.const_mul (-(2 / c) / c)).add (h2.const_mul (-(2 / c) * (1 / c))))
  simp only [mul_zero, add_zero] at h3
  refine h3.congr (fun τ => ?_)
  unfold rileyPhi
  simp only [Function.comp_apply, pow_one]
  field_simp
  ring_nf

theorem rileyExpS_integral {c : ℝ} (hc : 0 < c) {T : ℝ} (hT : 0 ≤ T) :
    ∫ τ in (0 : ℝ)..T, (rileyExpS hc.le).S τ = rileyPhi c T - rileyPhi c 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT (rileyPhi_continuous c).continuousOn
    (fun _ hτ => rileyPhi_hasDerivAt hc hτ.1)
    ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_sqrt)).intervalIntegrable
      _ _)

theorem rileyExpS_integral_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ τ in Set.Ioi (0 : ℝ), (rileyExpS hc.le).S τ = 2 / c ^ 2 := by
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg
    (rileyPhi_continuous c).continuousWithinAt (fun τ hτ => rileyPhi_hasDerivAt hc hτ)
    (fun τ _ => (Real.exp_pos _).le) (rileyPhi_tendsto hc)
  refine h.trans ?_
  unfold rileyPhi
  simp only [Real.sqrt_zero, mul_zero, Real.exp_zero, mul_one, zero_add]
  field_simp
  ring

/-- Best response against `S(t) = e^{−c√t}`: the animal with valuation `v ≥ 0` drops out at
`T* = (vc/2)²`; this beats every other date `T ≥ 0` and never dropping out (which yields
`v − 2/c²`, the prize surely but at the expected time cost `E[T_j] = 2/c²`). -/
theorem riley_best_response {c : ℝ} (hc : 0 < c) {v : ℝ} (hv : 0 ≤ v) :
    (∀ T, 0 ≤ T → rileyPayoff (rileyExpS hc.le) v T ≤
      rileyPayoff (rileyExpS hc.le) v ((v * c / 2) ^ 2)) ∧
    rileyNever (rileyExpS hc.le) v 0 < rileyPayoff (rileyExpS hc.le) v ((v * c / 2) ^ 2) := by
  set R := rileyExpS hc.le
  set Ts := (v * c / 2) ^ 2 with hTs
  have hsqTs : Real.sqrt Ts = v * c / 2 := Real.sqrt_sq (by positivity)
  set E := rileyPayoff R v
  have hS : ∀ t, 0 < t → HasDerivAt R.S
      (Real.exp (-c * Real.sqrt t) * (-c * (1 / (2 * Real.sqrt t)))) t :=
    fun t ht => ((Real.hasDerivAt_sqrt ht.ne').const_mul (-c)).exp
  have hD : ∀ t, 0 < t → HasDerivAt E
      (Real.exp (-c * Real.sqrt t) * ((v * c - 2 * Real.sqrt t) / (2 * Real.sqrt t))) t := by
    intro t ht
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    refine (rileyPayoff_hasDerivAt R v (hS t ht)).congr_deriv ?_
    change -v * (Real.exp (-c * Real.sqrt t) * (-c * (1 / (2 * Real.sqrt t)))) -
      Real.exp (-c * Real.sqrt t) = _
    field_simp
  have hIcont : Continuous (fun T => ∫ τ in (0 : ℝ)..T, R.S τ) :=
    intervalIntegral.continuous_primitive
      (fun a b => (Real.continuous_exp.comp
        (continuous_const.mul Real.continuous_sqrt)).intervalIntegrable a b) 0
  have hcont : Continuous E := by
    have : Continuous (fun T => v * (1 - Real.exp (-c * Real.sqrt T))) := by fun_prop
    exact this.sub hIcont
  have hmono : MonotoneOn E (Set.Icc 0 Ts) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 Ts) hcont.continuousOn
      (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht
      exact (hD t ht.1).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(hD t ht.1).deriv]
      have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
      have : Real.sqrt t ≤ v * c / 2 := by
        rw [← hsqTs]
        exact Real.sqrt_le_sqrt ht.2.le
      exact mul_nonneg (Real.exp_pos _).le (div_nonneg (by linarith) (by linarith))
  have hanti : AntitoneOn E (Set.Ici Ts) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici Ts) hcont.continuousOn
      (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Ici] at ht
      have : 0 < t := lt_of_le_of_lt (by positivity) ht
      exact (hD t this).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      have h0 : 0 < t := lt_of_le_of_lt (by positivity) ht
      rw [(hD t h0).deriv]
      have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr h0
      have : v * c / 2 ≤ Real.sqrt t := by
        rw [← hsqTs]
        exact Real.sqrt_le_sqrt (le_of_lt ht)
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  refine ⟨fun T hT => ?_, ?_⟩
  · rcases le_total T Ts with h | h
    · exact hmono ⟨hT, h⟩ ⟨by positivity, le_rfl⟩ h
    · exact hanti (Set.mem_Ici.mpr le_rfl) (show T ∈ Set.Ici Ts from h) h
  · change v * (1 - 0) - ∫ τ in Set.Ioi (0 : ℝ), R.S τ <
      v * (1 - R.S Ts) - ∫ τ in (0 : ℝ)..Ts, R.S τ
    rw [rileyExpS_integral_Ioi hc, rileyExpS_integral hc (by positivity)]
    change v * (1 - 0) - 2 / c ^ 2 < v * (1 - Real.exp (-c * Real.sqrt Ts)) -
      (rileyPhi c Ts - rileyPhi c 0)
    unfold rileyPhi
    rw [hsqTs]
    simp only [Real.sqrt_zero, mul_zero, Real.exp_zero, mul_one, zero_add]
    have he := Real.exp_pos (-c * (v * c / 2))
    have key : v * (1 - Real.exp (-c * (v * c / 2))) -
        (-(2 / c) * (v * c / 2 + 1 / c) * Real.exp (-c * (v * c / 2)) - -(2 / c) * (1 / c)) =
        v - 2 / c ^ 2 + 2 / c ^ 2 * Real.exp (-c * (v * c / 2)) := by
      field_simp
      ring
    rw [key]
    have : 0 < 2 / c ^ 2 * Real.exp (-c * (v * c / 2)) := by positivity
    linarith

/-- **Exercise 9.2(ii)** (Tirole, p. 384; Answer p. 385), the differential equations. For
`G(v) = 1 − e^{−v}` the hazard is `g/(1 − G) = 1`, and for every `K > 0` the exit functions
`V₁(t) = K√t`, `V₂(t) = (2/K)√t` solve the system `V_j V_i' g(V_i) = 1 − G(V_i)`, i.e.
`V₂V₁' = 1` and `V₁V₂' = 1`, at every `t > 0`. -/
theorem exercise_9_2_ii {K : ℝ} (hK : 0 < K) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => K * Real.sqrt s) (K / (2 * Real.sqrt t)) t ∧
    HasDerivAt (fun s => 2 / K * Real.sqrt s) (1 / (K * Real.sqrt t)) t ∧
    2 / K * Real.sqrt t * (K / (2 * Real.sqrt t)) * Real.exp (-(K * Real.sqrt t)) =
      1 - (1 - Real.exp (-(K * Real.sqrt t))) ∧
    K * Real.sqrt t * (1 / (K * Real.sqrt t)) * Real.exp (-(2 / K * Real.sqrt t)) =
      1 - (1 - Real.exp (-(2 / K * Real.sqrt t))) := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h1 := Real.hasDerivAt_sqrt ht.ne'
  refine ⟨(h1.const_mul K).congr_deriv (by field_simp),
    (h1.const_mul (2 / K)).congr_deriv (by field_simp), ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring

/-- **Exercise 9.2(ii)** (Tirole, p. 384), the continuum of equilibria: for every `K > 0` the
profile `V₁(t) = K√t`, `V₂(t) = (2/K)√t` is an equilibrium. Animal 1 with valuation `v ≥ 0`
faces the survival function `Prob[v₂ ≥ V₂(t)] = e^{−(2/K)√t}` and best-responds (over all dates
and never dropping out) by `T* = (v/K)²`, which is the date with `V₁(T*) = v`; animal 2 faces
`e^{−K√t}` and best-responds by `T* = (vK/2)²`, with `V₂(T*) = v`. -/
theorem exercise_9_2_ii_eqm {K : ℝ} (hK : 0 < K) :
    (∀ v, 0 ≤ v → (v * (2 / K) / 2) ^ 2 = (v / K) ^ 2 ∧ K * Real.sqrt ((v / K) ^ 2) = v ∧
      (∀ T, 0 ≤ T → rileyPayoff (rileyExpS (div_pos two_pos hK).le) v T ≤
        rileyPayoff (rileyExpS (div_pos two_pos hK).le) v ((v / K) ^ 2)) ∧
      rileyNever (rileyExpS (div_pos two_pos hK).le) v 0 <
        rileyPayoff (rileyExpS (div_pos two_pos hK).le) v ((v / K) ^ 2)) ∧
    (∀ v, 0 ≤ v → 2 / K * Real.sqrt ((v * K / 2) ^ 2) = v ∧
      (∀ T, 0 ≤ T → rileyPayoff (rileyExpS hK.le) v T ≤
        rileyPayoff (rileyExpS hK.le) v ((v * K / 2) ^ 2)) ∧
      rileyNever (rileyExpS hK.le) v 0 < rileyPayoff (rileyExpS hK.le) v ((v * K / 2) ^ 2)) := by
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · have he : (v * (2 / K) / 2) ^ 2 = (v / K) ^ 2 := by field_simp
    have hb := riley_best_response (div_pos two_pos hK) hv
    rw [he] at hb
    refine ⟨he, ?_, hb.1, hb.2⟩
    rw [Real.sqrt_sq (div_nonneg hv hK.le)]
    field_simp
  · have hb := riley_best_response hK hv
    refine ⟨?_, hb.1, hb.2⟩
    rw [Real.sqrt_sq (by positivity)]
    field_simp

/-- **Exercise 9.2(ii)** (Tirole, p. 384), correction: the printed range `K ∈ [0, +∞)` must be
`K ∈ (0, +∞)`. At `K = 0`, `V₂(t) = (2/K)√t` is undefined (it is `0` with Lean's `2/0 = 0`),
and the system `V₂V₁'g(V₁) = 1 − G(V₁)` fails (`0 ≠ 1` at `t = 1`). -/
theorem exercise_9_2_ii_K_zero :
    ¬ (2 / (0 : ℝ) * Real.sqrt 1 * (0 / (2 * Real.sqrt 1)) * Real.exp (-(0 * Real.sqrt 1)) =
      1 - (1 - Real.exp (-(0 * Real.sqrt 1)))) := by
  simp

/-! ### Exercise 9.3: the Kreps-Wilson war of attrition -/

/-- **Footnote 67** (Tirole, p. 385): Bayes' rule in discrete time,
`q(t + dt) = q(t)/(q(t) + [1 − q(t)](1 − ρ_t dt))` (no concession observed while the weak type
concedes at rate `ρ_t`), has derivative `q(1 − q)ρ` in `dt` at `dt = 0`; hence
`q̇_t = q_t(1 − q_t)ρ_t`. -/
theorem footnote_9_67 (q ρ : ℝ) :
    HasDerivAt (fun h => q / (q + (1 - q) * (1 - ρ * h))) (q * (1 - q) * ρ) 0 := by
  have hD : HasDerivAt (fun h => q + (1 - q) * (1 - ρ * h)) ((1 - q) * -ρ) 0 := by
    have := ((((hasDerivAt_id' (0 : ℝ)).const_mul ρ).const_sub 1).const_mul (1 - q)).const_add q
    convert this using 1
    ring
  have h := (hasDerivAt_const (0 : ℝ) q).div hD (by simp)
  convert h using 1
  simp only [mul_zero, sub_zero, zero_mul, zero_sub]
  ring

/-- **Exercise 9.3(i)** (Tirole, p. 384; Answer p. 385), the hazard equation: weak player 1's
indifference `1 = [(1 − q_t)ρ_t][a(1 − t)]` (cost of fighting `dt` equals the probability
`(1 − q_t)ρ_t dt` that player 2 concedes times the gain `a(1 − t)`) and Bayes' rule
`q̇_t = q_t(1 − q_t)ρ_t` give `q̇_t = q_t/(a(1 − t))`. -/
theorem exercise_9_3_i_hazard {a t q ρ : ℝ} (ha : a ≠ 0) (ht : t < 1)
    (hind : 1 = (1 - q) * ρ * (a * (1 - t))) : q * (1 - q) * ρ = q / (a * (1 - t)) := by
  have h1 : (1 : ℝ) - t ≠ 0 := by linarith
  have h : (1 - q) * ρ = 1 / (a * (1 - t)) := by
    field_simp
    linarith
  calc q * (1 - q) * ρ = q * ((1 - q) * ρ) := by ring
    _ = q / (a * (1 - t)) := by rw [h]; ring

/-- **Exercise 9.3(i)** (Tirole, p. 384; Answer p. 385): if the posteriors solve
`q̇ = q/(a(1 − t))` and `ṗ = p/(b(1 − t))` on `[0, t₁]` (`t₁ < 1`), then
`q̇/q = (b/a)ṗ/p`, so `q_t = k p_t^{b/a}` with `k = q₀/p₀^{b/a}`. -/
theorem exercise_9_3_i {a b t₁ : ℝ} (ha : 0 < a) (hb : 0 < b) (ht₁ : t₁ < 1) (ht₀ : 0 ≤ t₁)
    {p q : ℝ → ℝ} (hp : ∀ t ∈ Set.Icc 0 t₁, 0 < p t) (hq : ∀ t ∈ Set.Icc 0 t₁, 0 < q t)
    (hp' : ∀ t ∈ Set.Icc 0 t₁, HasDerivAt p (p t / (b * (1 - t))) t)
    (hq' : ∀ t ∈ Set.Icc 0 t₁, HasDerivAt q (q t / (a * (1 - t))) t) :
    ∀ t ∈ Set.Icc 0 t₁, q t = q 0 / p 0 ^ (b / a) * p t ^ (b / a) := by
  set ψ := fun t => Real.log (q t) - b / a * Real.log (p t)
  have hψ : ∀ t ∈ Set.Icc 0 t₁, HasDerivAt ψ 0 t := by
    intro t ht
    have h1 : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
    have := ((hq' t ht).log (hq t ht).ne').sub (((hp' t ht).log (hp t ht).ne').const_mul (b / a))
    convert this using 1
    have := (hq t ht).ne'
    have := (hp t ht).ne'
    field_simp
    ring
  have hcont : ContinuousOn ψ (Set.Icc 0 t₁) := fun t ht =>
    (hψ t ht).continuousAt.continuousWithinAt
  have hm : MonotoneOn ψ (Set.Icc 0 t₁) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t₁) hcont
      (fun t ht => (hψ t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hψ t (interior_subset ht)).deriv])
  have hn : AntitoneOn ψ (Set.Icc 0 t₁) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t₁) hcont
      (fun t ht => (hψ t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hψ t (interior_subset ht)).deriv])
  intro t ht
  have h0 : (0 : ℝ) ∈ Set.Icc 0 t₁ := ⟨le_rfl, ht₀⟩
  have heq : ψ t = ψ 0 := le_antisymm (hn h0 ht ht.1) (hm h0 ht ht.1)
  simp only [ψ] at heq
  rw [Real.rpow_def_of_pos (hp 0 h0), Real.rpow_def_of_pos (hp t ht),
    ← Real.exp_log (hq t ht), ← Real.exp_log (hq 0 h0), ← Real.exp_sub, ← Real.exp_add]
  congr 1
  linarith

/-- **Exercise 9.3(i)** (Tirole, p. 385), `k = 1`: on `q = k p^{b/a}`, if both posteriors reach
`1` at a common date then `k = 1`, so `q = p^{b/a}`. They must: once a player is known to be
strong (posterior `1`), the rival's weak type concedes immediately, since conceding at `t`
(payoff `−t`) beats conceding later at any `s > t` (payoff `−s`, it never wins). -/
theorem exercise_9_3_i_k {a b k pbar qbar : ℝ} (hcurve : qbar = k * pbar ^ (b / a))
    (hp : pbar = 1) (hq : qbar = 1) : k = 1 ∧ ∀ t s : ℝ, t < s → -s < -t := by
  rw [hp, hq, Real.one_rpow, mul_one] at hcurve
  exact ⟨hcurve.symm, fun t s h => by linarith⟩

/-- **Exercise 9.3(i)** (Tirole, p. 385), the explicit posterior path: `p_t = p₀(1 − t)^{−1/b}`
solves `ṗ = p/(b(1 − t))` on `t < 1` and reaches `1` at `t_p = 1 − p₀^b < 1`; similarly `q`
reaches `1` at `1 − q₀^a`. Both reach certainty at the same date iff `q₀ = p₀^{b/a}`, i.e. iff
the initial beliefs lie on the curve (`k = 1`). -/
theorem exercise_9_3_i_path {a b p₀ q₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (hp₀ : 0 < p₀)
    (hq₀ : 0 < q₀) :
    (∀ t, t < 1 → HasDerivAt (fun s => p₀ * (1 - s) ^ (-1 / b))
      (p₀ * (1 - t) ^ (-1 / b) / (b * (1 - t))) t) ∧
    p₀ * (1 - (1 - p₀ ^ b)) ^ (-1 / b) = 1 ∧
    (1 - q₀ ^ a = 1 - p₀ ^ b ↔ q₀ = p₀ ^ (b / a)) := by
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · have h1 : (1 : ℝ) - t ≠ 0 := by linarith
    have hpos : 0 < 1 - t := by linarith
    have h := ((((hasDerivAt_id' t).const_sub 1).rpow_const (p := -1 / b)
      (Or.inl h1))).const_mul p₀
    convert h using 1
    rw [Real.rpow_sub_one h1]
    field_simp
  · rw [sub_sub_cancel, ← Real.rpow_mul hp₀.le]
    have : b * (-1 / b) = -1 := by field_simp
    rw [this, Real.rpow_neg_one]
    field_simp
  · constructor
    · intro h
      have h1 : q₀ ^ a = p₀ ^ b := by linarith
      calc q₀ = (q₀ ^ a) ^ (1 / a) := by
            rw [← Real.rpow_mul hq₀.le, mul_one_div_cancel ha.ne', Real.rpow_one]
        _ = p₀ ^ (b / a) := by rw [h1, ← Real.rpow_mul hp₀.le]; ring_nf
    · intro h
      rw [h, ← Real.rpow_mul hp₀.le, div_mul_cancel₀ _ ha.ne']

/-- Posterior that a player is strong after its weak type concedes with probability `m` and no
concession is observed: `p/(p + (1 − p)(1 − m))`. -/
noncomputable def kwBayes (p m : ℝ) : ℝ := p / (p + (1 - p) * (1 - m))

theorem kwBayes_zero (p : ℝ) : kwBayes p 0 = p := by
  unfold kwBayes
  simp

/-- **Exercise 9.3(ii)** (Tirole, p. 384; Answer p. 385), necessity of an atom: if the initial
beliefs are off the curve (`q₀ ≠ p₀^{b/a}`) while the posteriors right after date 0, obtained
from date-0 concession probabilities `m₁`, `m₂`, are on it, then some weak type concedes with
positive probability at date 0. (When `q₀ = p₀^{b/a}`, a non-generic case, no atom is needed:
the printed claim implicitly assumes beliefs off the curve.) -/
theorem exercise_9_3_ii_atom {a b p₀ q₀ m₁ m₂ : ℝ} (hoff : q₀ ≠ p₀ ^ (b / a))
    (hcurve : kwBayes q₀ m₂ = kwBayes p₀ m₁ ^ (b / a)) : m₁ ≠ 0 ∨ m₂ ≠ 0 := by
  by_contra h
  push Not at h
  rw [h.1, h.2, kwBayes_zero, kwBayes_zero] at hcurve
  exact hoff hcurve

/-- **Exercise 9.3(ii)** (Tirole, p. 384; Answer p. 385), the atom. If `q₀ > p₀^{b/a}`
(`0 < p₀, q₀ < 1`), weak player 1 concedes at date 0 with probability
`m = 1 − p₀(1 − p')/(p'(1 − p₀)) ∈ (0, 1)`, `p' = q₀^{a/b}`; the posterior jumps to
`p' ∈ (p₀, 1)`, which lies on the curve (`p'^{b/a} = q₀`), and the probability that player 1
concedes at date 0 is `(1 − p₀)m = 1 − p₀/p'` (symmetrically if `q₀ < p₀^{b/a}`). -/
theorem exercise_9_3_ii {a b p₀ q₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (hp₀ : 0 < p₀)
    (hq₀ : 0 < q₀) (hq₁ : q₀ < 1) (hreg : p₀ ^ (b / a) < q₀) :
    p₀ < q₀ ^ (a / b) ∧ q₀ ^ (a / b) < 1 ∧
    0 < 1 - p₀ * (1 - q₀ ^ (a / b)) / (q₀ ^ (a / b) * (1 - p₀)) ∧
    1 - p₀ * (1 - q₀ ^ (a / b)) / (q₀ ^ (a / b) * (1 - p₀)) < 1 ∧
    kwBayes p₀ (1 - p₀ * (1 - q₀ ^ (a / b)) / (q₀ ^ (a / b) * (1 - p₀))) = q₀ ^ (a / b) ∧
    (q₀ ^ (a / b)) ^ (b / a) = q₀ ∧
    (1 - p₀) * (1 - p₀ * (1 - q₀ ^ (a / b)) / (q₀ ^ (a / b) * (1 - p₀))) =
      1 - p₀ / q₀ ^ (a / b) := by
  have hab : a / b * (b / a) = 1 := by field_simp
  have hba : b / a * (a / b) = 1 := by field_simp
  set p' := q₀ ^ (a / b) with hp'
  have hp'pos : 0 < p' := Real.rpow_pos_of_pos hq₀ _
  have hp1 : p₀ < 1 := by
    by_contra h
    push Not at h
    have : 1 ≤ p₀ ^ (b / a) := Real.one_le_rpow h (by positivity)
    linarith
  have hlt : p₀ < p' := by
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg hp₀.le _) hreg (div_pos ha hb)
    rwa [← Real.rpow_mul hp₀.le, hba, Real.rpow_one] at h
  have hlt1 : p' < 1 := Real.rpow_lt_one hq₀.le hq₁ (div_pos ha hb)
  have h1p : 0 < 1 - p₀ := by linarith
  have hratio_pos : 0 < p₀ * (1 - p') / (p' * (1 - p₀)) :=
    div_pos (mul_pos hp₀ (by linarith)) (mul_pos hp'pos h1p)
  have hratio_lt : p₀ * (1 - p') / (p' * (1 - p₀)) < 1 := by
    rw [div_lt_one (mul_pos hp'pos h1p)]
    nlinarith
  refine ⟨hlt, hlt1, by linarith, by linarith, ?_, ?_, ?_⟩
  · have h1m : (1 - p₀) * (1 - (1 - p₀ * (1 - p') / (p' * (1 - p₀)))) =
        p₀ * (1 - p') / p' := by
      field_simp
      ring
    have hden : p₀ + p₀ * (1 - p') / p' = p₀ / p' := by
      field_simp
      ring
    unfold kwBayes
    rw [h1m, hden]
    field_simp
  · rw [hp', ← Real.rpow_mul hq₀.le, hab, Real.rpow_one]
  · field_simp
    ring

/-- The equilibrium payoff of weak player 2 when weak player 1 concedes at date 0
(`q₀ > p₀^{b/a}`): `b·Prob[player 1 concedes at 0] = b(1 − p₀ q₀^{−a/b})` (afterwards weak
player 2 is indifferent, so conceding at `0⁺` is optimal and earns `0`). Weak player 1 is
indifferent between conceding at once and fighting, so its payoff is `0`. -/
noncomputable def kwWeak2Payoff (a b p₀ q₀ : ℝ) : ℝ := b * (1 - p₀ * q₀ ^ (-a / b))

/-- **Exercise 9.3(ii)** (Tirole, p. 384), the payoffs (the Answer does not give them). With
`q₀ > p₀^{b/a}`, weak player 2's payoff `b(1 − p₀ q₀^{−a/b})` equals `b` times the probability
`1 − p₀/q₀^{a/b}` of player 1's concession at date 0 and is positive. Comparative statics:
it falls with `p₀` and with `a`, and rises with `q₀` and with `b` (weak player 1 gets `0`
whatever the parameters). -/
theorem exercise_9_3_ii_payoff {a b p₀ q₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (hp₀ : 0 < p₀)
    (hq₀ : 0 < q₀) (hq₁ : q₀ < 1) (hreg : p₀ ^ (b / a) < q₀) :
    kwWeak2Payoff a b p₀ q₀ = b * (1 - p₀ / q₀ ^ (a / b)) ∧ 0 < kwWeak2Payoff a b p₀ q₀ ∧
    (∀ p₁, p₀ < p₁ → kwWeak2Payoff a b p₁ q₀ < kwWeak2Payoff a b p₀ q₀) ∧
    (∀ q₁, q₀ < q₁ → kwWeak2Payoff a b p₀ q₀ < kwWeak2Payoff a b p₀ q₁) ∧
    (∀ a₁, a < a₁ → kwWeak2Payoff a₁ b p₀ q₀ < kwWeak2Payoff a b p₀ q₀) ∧
    (∀ b₁, b < b₁ → kwWeak2Payoff a b p₀ q₀ < kwWeak2Payoff a b₁ p₀ q₀) := by
  have heq : kwWeak2Payoff a b p₀ q₀ = b * (1 - p₀ / q₀ ^ (a / b)) := by
    unfold kwWeak2Payoff
    rw [neg_div, Real.rpow_neg hq₀.le]
    ring
  obtain ⟨hlt, -, -, -, -, -, -⟩ := exercise_9_3_ii ha hb hp₀ hq₀ hq₁ hreg
  have hpos' : 0 < q₀ ^ (a / b) := Real.rpow_pos_of_pos hq₀ _
  have hX : 0 < 1 - p₀ * q₀ ^ (-a / b) := by
    rw [neg_div, Real.rpow_neg hq₀.le, ← div_eq_mul_inv, sub_pos, div_lt_one hpos']
    exact hlt
  refine ⟨heq, mul_pos hb hX, fun p₁ hp => ?_, fun q₁ hq => ?_, fun a₁ ha₁ => ?_,
    fun b₁ hb₁ => ?_⟩
  · unfold kwWeak2Payoff
    have := Real.rpow_pos_of_pos hq₀ (-a / b)
    nlinarith [mul_pos (mul_pos hb (sub_pos.mpr hp)) this]
  · unfold kwWeak2Payoff
    have h := Real.rpow_lt_rpow_of_neg hq₀ hq (div_neg_of_neg_of_pos (neg_neg_of_pos ha) hb)
    nlinarith [mul_pos (mul_pos hb hp₀) (sub_pos.mpr h)]
  · unfold kwWeak2Payoff
    have h : q₀ ^ (-a / b) < q₀ ^ (-a₁ / b) :=
      Real.rpow_lt_rpow_of_exponent_gt hq₀ hq₁ (div_lt_div_of_pos_right (by linarith) hb)
    nlinarith [mul_pos (mul_pos hb hp₀) (sub_pos.mpr h)]
  · unfold kwWeak2Payoff
    have hb1 : 0 < b₁ := by linarith
    have h : q₀ ^ (-a / b₁) < q₀ ^ (-a / b) := by
      refine Real.rpow_lt_rpow_of_exponent_gt hq₀ hq₁ ?_
      rw [neg_div, neg_div, neg_lt_neg_iff]
      exact div_lt_div_of_pos_left ha hb hb₁
    have h2 : 1 - p₀ * q₀ ^ (-a / b) < 1 - p₀ * q₀ ^ (-a / b₁) := by
      nlinarith [mul_lt_mul_of_pos_left h hp₀]
    nlinarith [mul_lt_mul_of_pos_right hb₁ hX, mul_lt_mul_of_pos_left h2 hb1]

end TIO.InformationStrategicBehavior

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Review Exercises 35-38 (first tag [9])

Tirole, Review Exercises, pp. 469-470: Exercises 35 [9]**, 36 [9]*, 37 [9]** and 38 [9, 11]**.

* **Exercise 35.** Linear differentiated Bertrand duopoly `qᵢ = a − b pᵢ + d pⱼ` (`saiProfit` of
  §9.1) with two-sided private costs `c_L`, `c_H` (equal probabilities, independent).
  (i) The Bayesian equilibrium exists, is unique and symmetric:
  `pᵢ(c) = (a + d pᵉ + b c)/(2b)`, `pᵉ = (a + b cᵉ)/(2b − d)` (`review_exercise_35_i`), and it is
  MWG's Bayesian Nash equilibrium of the corresponding Bayesian game (`re35_isBNE_iff`).
  (ii) With `d = 0` the one-period prices are the first-period prices of every optimal plan,
  whatever the rival's reaction (`review_exercise_35_ii_d_zero`); with `d ≠ 0` and a rival whose
  second-period price is its §9.1 equilibrium price given a perceived cost that increases with the
  first-period price, the one-period price is not optimal and the firm gains by raising its
  first-period price, for either sign of `d` (`review_exercise_35_ii_signal`). The dynamic
  equilibrium, as a symmetric pure-strategy separating PBE with point beliefs
  (`IsRE35SepPBE`; the second-period continuation is the unique Bayesian equilibrium of each
  subgame, `review_exercise_35_ii_stage2`): the one-period prices are first-period equilibrium
  prices iff the low type does not want to mimic the high type at them
  (`review_exercise_35_ii_one_period`); otherwise in every separating PBE the low type is
  undistorted and the high type distorts (`review_exercise_35_ii_distort`); sufficiency
  `review_exercise_35_ii_suff`; instances for both signs of `d`
  (`review_exercise_35_ii_one_period_instance`, `review_exercise_35_ii_distort_instance`).
  Pooling, mixed (hybrid) equilibria and the intuitive-criterion selection are in
  `ReviewExercise35Dynamic`.
* **Exercise 36** is verbal.
* **Exercise 37.** The linear city of Chapter 7 (`cityDemand`, `linCost`) with valuation `v`,
  `t ≤ v ≤ 3t/2`. (i) Monopoly profit `v²/4t` (`review_exercise_37_i_monopoly`); the symmetric
  duopoly equilibrium price `v − t/2` and profit `½(v − t/2)` (`review_exercise_37_i_duopoly`),
  the only symmetric equilibrium (`review_exercise_37_i_symm_unique`). (ii) The Milgrom-Roberts
  model as an instance `re37LP` of §9.4's `LPModel`: necessary conditions for a separating PBE
  (`review_exercise_37_ii_a`, `review_exercise_37_ii_b`), sufficiency
  (`review_exercise_37_ii_b_suff`), the comparison with `v̲/2` (`review_exercise_37_ii_b_lt`,
  `review_exercise_37_ii_b_ge`) and, for `δ = 1`, `v̄ = 3t/2`, the unique (hence least-cost)
  separating price `t/2 ≤ v̲/2` (`review_exercise_37_ii_c`).
* **Exercise 38.** The entry game is §9.6's chain-store game (`ChainStore`) for (i)-(ii) and the
  two-market game (`TwoMarket`) for (iii)-(iv): unique perfect equilibrium (E, A)
  (`review_exercise_38_i`), (E, A) in both periods (`review_exercise_38_ii`), the weak incumbent
  preys with positive probability in period 1 (`review_exercise_38_iii`), and the full
  characterisation of the PBE for `α ≤ 1/2` and `α > 1/2` (`review_exercise_38_iv_le`,
  `review_exercise_38_iv_gt`), with a further threshold `α = 3/4` for first-period entry.

Departures (see the corrections file): Exercise 37(i) also has asymmetric equilibria
(`review_exercise_37_i_asymm`), so "the duopoly price" is the symmetric one; in 37(ii)(c) the
strict `t/2 < v̲/2` needs `v̲ > t` (`review_exercise_37_ii_c_counter`); in 38(iii)-(iv) the
"enjoys preying" type is assumed to prey always (weakly dominant, `review_exercise_38_iii_strong`)
and the two periods have two short-lived entrants, as in §9.6.
-/

namespace TIO.InformationStrategicBehavior

open TIO.ShortRunPriceCompetition TIO.ProductDifferentiation LPModel

/-! ### Review Exercise 35 -/

/-- **Review Exercise 35** (Tirole, p. 469), the model. The interim expected profit of a firm with
unit cost `c` charging `p` when the rival charges `r true` if its cost is low and `r false` if it
is high, each with probability `1/2`. -/
noncomputable def re35Interim (a b d c p : ℝ) (r : Bool → ℝ) : ℝ :=
  (saiProfit a b d c p (r true) + saiProfit a b d c p (r false)) / 2

/-- **Review Exercise 35** (Tirole, p. 469). The Bayesian (price) equilibrium with two-sided
private costs: every type of every firm plays a global best response to the rival's strategy
(`true` = low cost `c_L`, `false` = high cost `c_H`). -/
def IsRE35Eqm (a b d cL cH : ℝ) (s₁ s₂ : Bool → ℝ) : Prop :=
  ∀ t, IsBestResp (re35Interim a b d (saiCost cL cH t)) s₂ (s₁ t) ∧
    IsBestResp (re35Interim a b d (saiCost cL cH t)) s₁ (s₂ t)

/-- The equilibrium expected price `pᵉ = (a + b cᵉ)/(2b − d)`, `cᵉ = (c_L + c_H)/2`. -/
noncomputable def re35Pe (a b d cL cH : ℝ) : ℝ := (a + b * ((cL + cH) / 2)) / (2 * b - d)

/-- The equilibrium strategy `p(c) = (a + d pᵉ + b c)/(2b)`. -/
noncomputable def re35Strat (a b d cL cH : ℝ) : Bool → ℝ :=
  fun t => saiBR a b d (saiCost cL cH t) (re35Pe a b d cL cH)

variable {a b d cL cH : ℝ}

/-- The interim profit is the ex post profit at the rival's expected price. -/
theorem re35Interim_eq (a b d c p : ℝ) (r : Bool → ℝ) :
    re35Interim a b d c p r = saiProfit a b d c p ((r true + r false) / 2) := by
  unfold re35Interim saiProfit; ring

/-- A type's global best response is the reaction (9.1) to the rival's expected price. -/
theorem re35_bestResp_iff (hb : 0 < b) (c p : ℝ) (r : Bool → ℝ) :
    IsBestResp (re35Interim a b d c) r p ↔ p = saiBR a b d c ((r true + r false) / 2) := by
  have e : IsBestResp (re35Interim a b d c) r p ↔
      IsBestResp (saiProfit a b d c) ((r true + r false) / 2) p := by
    unfold IsBestResp; simp only [re35Interim_eq]
  rw [e, eq_9_1 hb]

/-- **Review Exercise 35(i)** (Tirole, p. 469). For `b > 0` and `−b ≤ d ≤ b`, the one-period
Bayesian price equilibrium exists and is unique: both firms play
`pᵢ(c) = (a + d pᵉ + b c)/(2b)` with `pᵉ = (a + b cᵉ)/(2b − d)`. -/
theorem review_exercise_35_i (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b) (s₁ s₂ : Bool → ℝ) :
    IsRE35Eqm a b d cL cH s₁ s₂ ↔
      s₁ = re35Strat a b d cL cH ∧ s₂ = re35Strat a b d cL cH := by
  have hb2 : (2 * b) ≠ 0 := by positivity
  have hden : 2 * b - d ≠ 0 := by intro h; linarith
  have hpe : re35Pe a b d cL cH * (2 * b - d) = a + b * ((cL + cH) / 2) := by
    unfold re35Pe; exact div_mul_cancel₀ _ hden
  have hmean : (re35Strat a b d cL cH true + re35Strat a b d cL cH false) / 2 =
      re35Pe a b d cL cH := by
    simp only [re35Strat, saiBR, saiCost, ↓reduceIte, Bool.false_eq_true]
    rw [← add_div, div_div, div_eq_iff (by positivity)]
    linear_combination (-2) * hpe
  simp only [IsRE35Eqm, re35_bestResp_iff hb]
  constructor
  · intro h
    have k1T : s₁ true * (2 * b) = a + d * ((s₂ true + s₂ false) / 2) + b * cL := by
      rw [(h true).1]; simp only [saiBR, saiCost, ↓reduceIte]; field_simp
    have k1F : s₁ false * (2 * b) = a + d * ((s₂ true + s₂ false) / 2) + b * cH := by
      rw [(h false).1]; simp only [saiBR, saiCost, ↓reduceIte, Bool.false_eq_true]; field_simp
    have k2T : s₂ true * (2 * b) = a + d * ((s₁ true + s₁ false) / 2) + b * cL := by
      rw [(h true).2]; simp only [saiBR, saiCost, ↓reduceIte]; field_simp
    have k2F : s₂ false * (2 * b) = a + d * ((s₁ true + s₁ false) / 2) + b * cH := by
      rw [(h false).2]; simp only [saiBR, saiCost, ↓reduceIte, Bool.false_eq_true]; field_simp
    have hM : (s₁ true + s₁ false) - (s₂ true + s₂ false) = 0 := by
      have e : ((s₁ true + s₁ false) - (s₂ true + s₂ false)) * (2 * b + d) = 0 := by
        linear_combination k1T + k1F - k2T - k2F
      rcases mul_eq_zero.1 e with e | e
      · exact e
      · exfalso; linarith
    have hP1 : (s₁ true + s₁ false) / 2 = re35Pe a b d cL cH := by
      unfold re35Pe
      rw [eq_div_iff hden]
      linear_combination (k1T + k1F) / 2 - d / 2 * hM
    have hP2 : (s₂ true + s₂ false) / 2 = re35Pe a b d cL cH := by
      rw [← hP1]; linarith
    refine ⟨funext fun t => ?_, funext fun t => ?_⟩
    · rw [(h t).1, hP2]; rfl
    · rw [(h t).2, hP1]; rfl
  · rintro ⟨rfl, rfl⟩ t
    rw [hmean]
    exact ⟨rfl, rfl⟩

/-- The equilibrium of Review Exercise 35(i) exists (an instance of `review_exercise_35_i`). -/
theorem review_exercise_35_i_exists (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b) :
    IsRE35Eqm a b d cL cH (re35Strat a b d cL cH) (re35Strat a b d cL cH) :=
  (review_exercise_35_i hb hd1 hd2 _ _).2 ⟨rfl, rfl⟩

open MWG.SimultaneousMoveGames in
/-- **Review Exercise 35** (Tirole, p. 469) as an MWG Bayesian game (Section 8.E): players `0` and
`1`, prices as actions, independent types with probability `1/4` for each type profile. -/
noncomputable def re35BayesGame (a b d cL cH : ℝ) :
    BayesianGame (Fin 2) (fun _ => ℝ) (fun _ => Bool) where
  prior _ := 1 / 4
  payoff i s θ := if i = 0 then saiProfit a b d (saiCost cL cH (θ 0)) (s 0) (s 1)
    else saiProfit a b d (saiCost cL cH (θ 1)) (s 1) (s 0)

open MWG.SimultaneousMoveGames in
theorem re35BayesGame_isPrior : (re35BayesGame a b d cL cH).IsPrior := by
  refine ⟨fun _ => by simp [re35BayesGame], ?_⟩
  rw [← (piFinTwoEquiv (fun _ => Bool)).symm.sum_comp]
  simp [re35BayesGame]

open MWG.SimultaneousMoveGames in
theorem re35BayesGame_expectedPayoff_zero (s : Fin 2 → Bool → ℝ) :
    (re35BayesGame a b d cL cH).expectedPayoff s 0 =
      (re35Interim a b d cL (s 0 true) (s 1) + re35Interim a b d cH (s 0 false) (s 1)) / 2 := by
  unfold BayesianGame.expectedPayoff BayesianGame.play
  rw [← (piFinTwoEquiv (fun _ => Bool)).symm.sum_comp]
  simp [re35BayesGame, Fintype.sum_prod_type, saiCost, re35Interim]
  ring

open MWG.SimultaneousMoveGames in
theorem re35BayesGame_expectedPayoff_one (s : Fin 2 → Bool → ℝ) :
    (re35BayesGame a b d cL cH).expectedPayoff s 1 =
      (re35Interim a b d cL (s 1 true) (s 0) + re35Interim a b d cH (s 1 false) (s 0)) / 2 := by
  unfold BayesianGame.expectedPayoff BayesianGame.play
  rw [← (piFinTwoEquiv (fun _ => Bool)).symm.sum_comp]
  simp [re35BayesGame, Fintype.sum_prod_type, saiCost, re35Interim]
  ring

open MWG.SimultaneousMoveGames in
/-- **Review Exercise 35(i)**, bridge: the equilibrium of `IsRE35Eqm` is exactly MWG's Bayesian
Nash equilibrium (Definition 8.E.1) of `re35BayesGame`. -/
theorem re35_isBNE_iff (s₁ s₂ : Bool → ℝ) :
    IsRE35Eqm a b d cL cH s₁ s₂ ↔ (re35BayesGame a b d cL cH).IsBNE ![s₁, s₂] := by
  rw [BayesianGame.isBNE_iff]
  constructor
  · intro h i s'
    fin_cases i
    · simp only [Fin.zero_eta, re35BayesGame_expectedPayoff_zero, Function.update_self,
        ne_eq, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, not_false_eq_true,
        Function.update_of_ne]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have e1 := (h true).1 (s' true)
      have e2 := (h false).1 (s' false)
      simp only [saiCost, ↓reduceIte, Bool.false_eq_true] at e1 e2
      linarith
    · simp only [Fin.mk_one, re35BayesGame_expectedPayoff_one, Function.update_self,
        ne_eq, zero_ne_one, not_false_eq_true, Function.update_of_ne]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have e1 := (h true).2 (s' true)
      have e2 := (h false).2 (s' false)
      simp only [saiCost, ↓reduceIte, Bool.false_eq_true] at e1 e2
      linarith
  · intro h t
    refine ⟨fun p => ?_, fun p => ?_⟩
    · have := h 0 (Function.update s₁ t p)
      cases t <;>
        simp [re35BayesGame_expectedPayoff_zero, saiCost] at this ⊢ <;>
        linarith
    · have := h 1 (Function.update s₂ t p)
      cases t <;>
        simp [re35BayesGame_expectedPayoff_one, saiCost] at this ⊢ <;>
        linarith

/-- With `d = 0` the rival's price does not affect a firm's profit. -/
theorem saiProfit_d_zero (a b c p q : ℝ) : saiProfit a b 0 c p q = saiProfit a b 0 c p 0 := by
  simp [saiProfit]

/-- **Review Exercise 35(ii)** (Tirole, p. 470), the case `d = 0`. Firm `i` with cost `c` faces
a rival charging `q₁` in period 1 and `g p₁` in period 2, where `g` is ANY reaction to firm `i`'s
first-period price (for instance through the rival's beliefs); the firm plans `p₁` and a
second-period price `σ p₁` and discounts by `δ > 0`. With `d = 0` a plan is optimal iff both
prices are the one-period equilibrium price `(a + b c)/(2b)`: the one-period equilibrium gives
the first-period prices. -/
theorem review_exercise_35_ii_d_zero (hb : 0 < b) {δ c q₁ p₁ : ℝ} (hδ : 0 < δ) (g σ : ℝ → ℝ) :
    (∀ p₁' (σ' : ℝ → ℝ), saiProfit a b 0 c p₁' q₁ + δ * saiProfit a b 0 c (σ' p₁') (g p₁') ≤
        saiProfit a b 0 c p₁ q₁ + δ * saiProfit a b 0 c (σ p₁) (g p₁)) ↔
      p₁ = (a + b * c) / (2 * b) ∧ σ p₁ = (a + b * c) / (2 * b) := by
  have hR : saiBR a b 0 c 0 = (a + b * c) / (2 * b) := by unfold saiBR; ring_nf
  have key := fun p => saiProfit_eq_sub_sq (a := a) (d := 0) (c := c) hb.ne' p 0
  simp only [saiProfit_d_zero a b c _ q₁, saiProfit_d_zero a b c _ (g _)]
  rw [← hR]
  set R := saiBR a b 0 c 0
  set F := saiProfit a b 0 c R 0
  constructor
  · intro h
    have h1 := h R (fun _ => R)
    rw [key p₁, key (σ p₁), key R, sub_self] at h1
    have hx := mul_nonneg hb.le (sq_nonneg (p₁ - R))
    have hy := mul_nonneg hb.le (sq_nonneg (σ p₁ - R))
    have hy' := mul_nonneg hδ.le hy
    have hp : b * (p₁ - R) ^ 2 = 0 := le_antisymm (by nlinarith) hx
    have hs : b * (σ p₁ - R) ^ 2 = 0 := by
      have : δ * (b * (σ p₁ - R) ^ 2) = 0 := le_antisymm (by nlinarith) hy'
      exact (mul_eq_zero.1 this).resolve_left hδ.ne'
    have e1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      ((mul_eq_zero.1 hp).resolve_left hb.ne')
    have e2 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      ((mul_eq_zero.1 hs).resolve_left hb.ne')
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩ p₁' σ'
    rw [key p₁', key (σ' p₁'), key p₁, key (σ p₁), h2, h1]
    nlinarith [sq_nonneg (p₁' - R), sq_nonneg (σ' p₁' - R), mul_nonneg hb.le (sq_nonneg (p₁' - R)),
      mul_nonneg hb.le (sq_nonneg (σ' p₁' - R))]

/-- With `d = 0` the one-period equilibrium of Review Exercise 35(i) is `(a + b c)/(2b)`. -/
theorem re35Strat_d_zero (hb : 0 < b) (t : Bool) :
    re35Strat a b 0 cL cH t = (a + b * saiCost cL cH t) / (2 * b) := by
  have : b ≠ 0 := hb.ne'
  simp only [re35Strat, saiBR]
  ring

/-- Firm `i`'s two-period payoff in Review Exercise 35(ii) when it charges `p` in period 1 against
the rival's `q₁`, the rival then perceives firm `i`'s expected cost as `φ p` and charges its §9.1
equilibrium price (9.4) `p₂*(φ p)`, and firm `i` best-responds in period 2 (discount `δ`). -/
noncomputable def re35Total (a b d c c₂ δ q₁ : ℝ) (φ : ℝ → ℝ) (p : ℝ) : ℝ :=
  saiProfit a b d c p q₁ + δ * saiProfit a b d c (saiBR a b d c (saiP2Star a b d c₂ (φ p)))
    (saiP2Star a b d c₂ (φ p))

/-- **Review Exercise 35(ii)** (Tirole, p. 470), the case `d ≠ 0`. Suppose that, as in a
separating equilibrium, the rival's second-period price is its equilibrium price (9.4) given a
perceived expected cost `φ(p₁)` of firm `i` that increases with firm `i`'s first-period price
(`φ' > 0`). At the one-period price `p₁ = (a + d q₁ + b c)/(2b)` the two-period payoff has
derivative `δ · d (p₂ − c) · bdφ'/(4b² − d²) > 0`: the one-period equilibrium price is NOT
optimal in period 1, and the firm gains by raising it (to look high-cost). The sign of `d` makes
no qualitative difference: the derivative involves `d²`. -/
theorem review_exercise_35_ii_signal (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hd0 : d ≠ 0)
    {δ c c₂ q₁ p₁ φ' : ℝ} {φ : ℝ → ℝ} (hδ : 0 < δ) (hp₁ : p₁ = saiBR a b d c q₁)
    (hφ : HasDerivAt φ φ' p₁) (hφ' : 0 < φ')
    (hm : c < saiBR a b d c (saiP2Star a b d c₂ (φ p₁))) :
    HasDerivAt (re35Total a b d c c₂ δ q₁ φ)
        (δ * (d * (saiBR a b d c (saiP2Star a b d c₂ (φ p₁)) - c)) *
          (b * d * φ' / (4 * b ^ 2 - d ^ 2))) p₁ ∧
      0 < δ * (d * (saiBR a b d c (saiP2Star a b d c₂ (φ p₁)) - c)) *
          (b * d * φ' / (4 * b ^ 2 - d ^ 2)) ∧
      ¬ ∀ p, re35Total a b d c c₂ δ q₁ φ p ≤ re35Total a b d c c₂ δ q₁ φ p₁ := by
  have hden : 0 < 4 * b ^ 2 - d ^ 2 := by linarith
  have hS : HasDerivAt (fun p => saiProfit a b d c p q₁) 0 p₁ := by
    have := claim_9_1_a (a := a) (b := b) (d := d) (c := c) p₁ q₁
    rwa [(claim_9_1_a_foc hb p₁ q₁).2 hp₁] at this
  have hh : HasDerivAt (fun p => saiP2Star a b d c₂ (φ p))
      (b * d * φ' / (4 * b ^ 2 - d ^ 2)) p₁ := by
    have := ((hφ.const_mul (b * d)).const_add (2 * a * b + 2 * b ^ 2 * c₂ + a * d)).div_const
      (4 * b ^ 2 - d ^ 2)
    unfold saiP2Star
    convert this using 1
  have hT : re35Total a b d c c₂ δ q₁ φ = fun p => saiProfit a b d c p q₁ +
      δ * ((a + d * saiP2Star a b d c₂ (φ p) - b * c) ^ 2 / (4 * b)) := by
    funext p; unfold re35Total; rw [saiProfit_saiBR hb]
  have hD := hS.add (((((hh.const_mul d).const_add a).sub_const (b * c)).pow 2).div_const
    (4 * b) |>.const_mul δ)
  have hderiv : HasDerivAt (re35Total a b d c c₂ δ q₁ φ)
      (δ * (d * (saiBR a b d c (saiP2Star a b d c₂ (φ p₁)) - c)) *
        (b * d * φ' / (4 * b ^ 2 - d ^ 2))) p₁ := by
    rw [hT]
    convert hD using 1
    unfold saiBR
    field_simp
    ring
  have hd2 : 0 < d ^ 2 := by
    rcases lt_or_gt_of_ne hd0 with h | h <;> nlinarith
  have hm' : 0 < saiBR a b d c (saiP2Star a b d c₂ (φ p₁)) - c := sub_pos.2 hm
  have hpos : 0 < δ * (d * (saiBR a b d c (saiP2Star a b d c₂ (φ p₁)) - c)) *
      (b * d * φ' / (4 * b ^ 2 - d ^ 2)) := by
    have e : δ * (d * (saiBR a b d c (saiP2Star a b d c₂ (φ p₁)) - c)) *
        (b * d * φ' / (4 * b ^ 2 - d ^ 2)) = δ * (saiBR a b d c (saiP2Star a b d c₂ (φ p₁)) - c)
          * b * φ' * d ^ 2 / (4 * b ^ 2 - d ^ 2) := by ring
    rw [e]
    exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos hδ hm') hb) hφ') hd2) hden
  refine ⟨hderiv, hpos, fun hmax => ?_⟩
  have hloc : IsLocalMax (re35Total a b d c c₂ δ q₁ φ) p₁ := Filter.Eventually.of_forall hmax
  have := hloc.hasDerivAt_eq_zero hderiv
  linarith

/-! ### Review Exercise 35(ii): a dynamic (separating) equilibrium -/

/-- The complete-information Bertrand price `(2b(a + b cᵢ) + d(a + b cⱼ))/(4b² − d²)` of a firm
with cost `cᵢ` against a rival with cost `cⱼ`. -/
noncomputable def re35P2 (a b d ci cj : ℝ) : ℝ :=
  (2 * b * (a + b * ci) + d * (a + b * cj)) / (4 * b ^ 2 - d ^ 2)

/-- `re35P2` is the best response to the rival's `re35P2`: it is the complete-information
equilibrium. -/
theorem re35P2_fix (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (ci cj : ℝ) :
    re35P2 a b d ci cj = saiBR a b d ci (re35P2 a b d cj ci) := by
  obtain ⟨D, hD⟩ : ∃ D, D = 4 * b ^ 2 - d ^ 2 := ⟨_, rfl⟩
  have hden : D ≠ 0 := by rw [hD]; linarith
  unfold re35P2
  rw [← hD]
  unfold saiBR
  field_simp
  rw [hD]
  ring

/-- **Review Exercise 35(ii)** (Tirole, p. 470), the second period. After the first-period
prices, firm 1 believes firm 2's type is `β₂` and firm 2 believes firm 1's type is `β₁` (point
beliefs, as in a separating equilibrium; they are wrong only after a deviation). The
second-period strategies `σ₁ σ₂ : Bool → ℝ` (price by own type) form a Bayesian equilibrium of
this subgame (every type best-responds globally to the price of the rival's believed type) iff
`σᵢ(t) = (a + d p_j + b c_t)/(2b)` with `p_j` the complete-information price of the rival's
believed type against `βᵢ`: the continuation equilibrium exists and is unique. -/
theorem review_exercise_35_ii_stage2 (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (β₁ β₂ : Bool)
    (σ₁ σ₂ : Bool → ℝ) :
    (∀ t, IsBestResp (saiProfit a b d (saiCost cL cH t)) (σ₂ β₂) (σ₁ t) ∧
        IsBestResp (saiProfit a b d (saiCost cL cH t)) (σ₁ β₁) (σ₂ t)) ↔
      ∀ t, σ₁ t = saiBR a b d (saiCost cL cH t)
          (re35P2 a b d (saiCost cL cH β₂) (saiCost cL cH β₁)) ∧
        σ₂ t = saiBR a b d (saiCost cL cH t)
          (re35P2 a b d (saiCost cL cH β₁) (saiCost cL cH β₂)) := by
  have hden : 4 * b ^ 2 - d ^ 2 ≠ 0 := by linarith
  simp only [eq_9_1 hb]
  constructor
  · intro h
    have hx := (h β₁).1
    have hy := (h β₂).2
    have e1 : σ₁ β₁ = re35P2 a b d (saiCost cL cH β₁) (saiCost cL cH β₂) := by
      rw [hy] at hx
      unfold saiBR at hx
      unfold re35P2
      rw [eq_div_iff hden]
      field_simp at hx
      linear_combination hx
    have e2 : σ₂ β₂ = re35P2 a b d (saiCost cL cH β₂) (saiCost cL cH β₁) := by
      rw [hy, e1, ← re35P2_fix hb hd]
    exact fun t => ⟨by rw [(h t).1, e2], by rw [(h t).2, e1]⟩
  · intro h t
    have e1 : σ₁ β₁ = re35P2 a b d (saiCost cL cH β₁) (saiCost cL cH β₂) := by
      rw [(h β₁).1, ← re35P2_fix hb hd]
    have e2 : σ₂ β₂ = re35P2 a b d (saiCost cL cH β₂) (saiCost cL cH β₁) := by
      rw [(h β₂).2, ← re35P2_fix hb hd]
    exact ⟨by rw [e2]; exact (h t).1, by rw [e1]; exact (h t).2⟩

/-- Firm `i`'s expected second-period profit when its type is `t`, the rival (whose type `u` is
revealed, each with probability `1/2`) believes it is of type `t'`, and both play the
continuation equilibrium of `review_exercise_35_ii_stage2`: the rival charges
`re35P2 c_u c_{t'}` and firm `i` best-responds. -/
noncomputable def re35W (a b d cL cH : ℝ) (t t' : Bool) : ℝ :=
  (saiProfit a b d (saiCost cL cH t)
      (saiBR a b d (saiCost cL cH t) (re35P2 a b d cL (saiCost cL cH t')))
      (re35P2 a b d cL (saiCost cL cH t')) +
    saiProfit a b d (saiCost cL cH t)
      (saiBR a b d (saiCost cL cH t) (re35P2 a b d cH (saiCost cL cH t')))
      (re35P2 a b d cH (saiCost cL cH t'))) / 2

/-- **Review Exercise 35(ii)** (Tirole, p. 470), the dynamic game. A symmetric pure-strategy
separating perfect Bayesian equilibrium with point beliefs: in period 1 each firm charges `s t`
when its type is `t`; after the first-period price `p` the rival believes the firm's type is
`β p`, with Bayes' rule on the path (`β (s t) = t`, `s L ≠ s H`); in period 2 the continuation
equilibrium of `review_exercise_35_ii_stage2` is played after every history; and no type gains
from any first-period deviation `p` (first-period interim profit against the rival's `s` plus `δ`
times the continuation payoff `re35W`). -/
def IsRE35SepPBE (a b d cL cH δ : ℝ) (s : Bool → ℝ) (β : ℝ → Bool) : Prop :=
  s true ≠ s false ∧ β (s true) = true ∧ β (s false) = false ∧
    ∀ t p, re35Interim a b d (saiCost cL cH t) p s + δ * re35W a b d cL cH t (β p) ≤
      re35Interim a b d (saiCost cL cH t) (s t) s + δ * re35W a b d cL cH t t

/-- The low type's no-mimicking constraint at a separating profile `s`: charging the high type's
price and being taken for high cost does not pay. -/
def RE35NoMimic (a b d cL cH δ : ℝ) (s : Bool → ℝ) : Prop :=
  re35Interim a b d cL (s false) s + δ * re35W a b d cL cH true false ≤
    re35Interim a b d cL (s true) s + δ * re35W a b d cL cH true true

/-- The beliefs used below: high cost after the high type's price, low cost after every other
price. -/
noncomputable def re35Bel (s : Bool → ℝ) : ℝ → Bool := fun p => if p = s false then false else true

/-- Being taken for high cost is (weakly) good for every type: with `c_L ≤ c_H`, `d² < 4b²` and
nonnegative second-period margins, `W(t, L) ≤ W(t, H)` (the rival's price moves by
`bd(c_H − c_L)/(4b² − d²)`, which changes the firm's profit by a multiple of `d²`, whatever the
sign of `d`). -/
theorem re35W_le (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL ≤ cH) (t : Bool)
    (hm : ∀ cu ∈ ({cL, cH} : Set ℝ), 0 ≤ a + d * re35P2 a b d cu cL - b * saiCost cL cH t) :
    re35W a b d cL cH t true ≤ re35W a b d cL cH t false := by
  have hden : 0 < 4 * b ^ 2 - d ^ 2 := by linarith
  have key : ∀ cu ∈ ({cL, cH} : Set ℝ), (a + d * re35P2 a b d cu cL - b * saiCost cL cH t) ^ 2
      ≤ (a + d * re35P2 a b d cu cH - b * saiCost cL cH t) ^ 2 := by
    intro cu hcu
    have hX := hm cu hcu
    have hdiff : d * re35P2 a b d cu cH - d * re35P2 a b d cu cL =
        d ^ 2 * b * (cH - cL) / (4 * b ^ 2 - d ^ 2) := by
      unfold re35P2; rw [← mul_sub, ← sub_div]; ring
    have hpos : 0 ≤ d ^ 2 * b * (cH - cL) / (4 * b ^ 2 - d ^ 2) :=
      div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg d) hb.le) (by linarith)) hden.le
    nlinarith
  unfold re35W
  simp only [saiProfit_saiBR hb, saiCost, ↓reduceIte, Bool.false_eq_true]
  have k1 := key cL (by simp)
  have k2 := key cH (by simp)
  simp only [saiCost] at k1 k2
  have h4b : 0 < 4 * b := by linarith
  have := div_le_div_of_nonneg_right k1 h4b.le
  have := div_le_div_of_nonneg_right k2 h4b.le
  linarith

/-- **Review Exercise 35(ii)** (Tirole, p. 470), sufficiency. If the low type charges its
one-period best response to the mean of `s`, `s L ≠ s H`, the low type does not want to mimic
(`RE35NoMimic`), and the high type prefers `s H` (taken for high cost) to its one-period best
response taken for low cost, then `s` with the beliefs `re35Bel s` is a separating PBE. -/
theorem review_exercise_35_ii_suff (hb : 0 < b) {δ : ℝ} {s : Bool → ℝ}
    (hL : s true = saiBR a b d cL ((s true + s false) / 2)) (hne : s true ≠ s false)
    (hmim : RE35NoMimic a b d cL cH δ s)
    (hH : re35Interim a b d cH (saiBR a b d cH ((s true + s false) / 2)) s +
        δ * re35W a b d cL cH false true ≤
      re35Interim a b d cH (s false) s + δ * re35W a b d cL cH false false) :
    IsRE35SepPBE a b d cL cH δ s (re35Bel s) := by
  have hbT : re35Bel s (s true) = true := by simp [re35Bel, hne]
  have hbF : re35Bel s (s false) = false := by simp [re35Bel]
  refine ⟨hne, hbT, hbF, fun t p => ?_⟩
  cases t
  · have hbr := (re35_bestResp_iff (a := a) (d := d) hb cH
      (saiBR a b d cH ((s true + s false) / 2)) s).2 rfl p
    by_cases hp : p = s false
    · rw [hp, hbF]
    · have hb' : re35Bel s p = true := by simp [re35Bel, hp]
      rw [hb']
      simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at hbr ⊢
      linarith
  · have hbr := (re35_bestResp_iff (a := a) (d := d) hb cL (s true) s).2 hL p
    by_cases hp : p = s false
    · rw [hp, hbF]
      simp only [saiCost, ↓reduceIte]
      exact hmim
    · have hb' : re35Bel s p = true := by simp [re35Bel, hp]
      rw [hb']
      simp only [saiCost, ↓reduceIte] at hbr ⊢
      linarith

/-- **Review Exercise 35(ii)** (Tirole, p. 470): "does the previous one-period equilibrium yield
the first-period equilibrium prices?" Answer: exactly when the low type does not want to mimic
the high type at the one-period prices. If `RE35NoMimic` holds at `re35Strat` (and the
second-period margins are nonnegative), the one-period equilibrium prices with the beliefs
`re35Bel` are a separating PBE of the two-period game; conversely, if they are the first-period
prices of some separating PBE, `RE35NoMimic` holds at them. -/
theorem review_exercise_35_ii_one_period (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) {δ : ℝ} (hδ : 0 ≤ δ)
    (hm : ∀ cu ∈ ({cL, cH} : Set ℝ), 0 ≤ a + d * re35P2 a b d cu cL - b * cH) :
    (∃ β, IsRE35SepPBE a b d cL cH δ (re35Strat a b d cL cH) β) ↔
      RE35NoMimic a b d cL cH δ (re35Strat a b d cL cH) := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  have hmean : (re35Strat a b d cL cH true + re35Strat a b d cL cH false) / 2 =
      re35Pe a b d cL cH := by
    obtain ⟨E, hE⟩ : ∃ E, E = 2 * b - d := ⟨_, rfl⟩
    have hE0 : E ≠ 0 := by rw [hE]; linarith
    have hpe : re35Pe a b d cL cH = (a + b * ((cL + cH) / 2)) / E := by rw [hE]; rfl
    simp only [re35Strat, hpe, saiBR, saiCost, ↓reduceIte, Bool.false_eq_true]
    field_simp
    rw [hE]
    ring
  have hS : ∀ t, re35Strat a b d cL cH t =
      saiBR a b d (saiCost cL cH t) ((re35Strat a b d cL cH true +
        re35Strat a b d cL cH false) / 2) := by
    intro t; rw [hmean]; rfl
  have hne : re35Strat a b d cL cH true ≠ re35Strat a b d cL cH false := by
    simp only [re35Strat, saiBR, saiCost, ↓reduceIte, Bool.false_eq_true]
    intro h
    have hb2 : (2 * b) ≠ 0 := by positivity
    field_simp at h
    nlinarith
  constructor
  · rintro ⟨β, _, _, hβF, hIC⟩
    have := hIC true (re35Strat a b d cL cH false)
    rw [hβF] at this
    simpa [RE35NoMimic, saiCost] using this
  · intro hmim
    refine ⟨_, review_exercise_35_ii_suff hb (hS true) hne hmim ?_⟩
    have hS' := hS false
    simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at hS'
    rw [← hS']
    have := re35W_le (a := a) hb hd hc.le false (fun cu hcu => by simpa [saiCost] using hm cu hcu)
    have := mul_le_mul_of_nonneg_left this hδ
    linarith

/-- **Review Exercise 35(ii)** (Tirole, p. 470): "if not, explain what happens". If the low type
would mimic the high type at the one-period prices (`¬ RE35NoMimic` at `re35Strat`), then in
EVERY separating PBE the low type still charges its one-period best response to the mean
first-period price, but the high type does NOT: it distorts its first-period price away from its
one-period best response (to separate), so the one-period equilibrium does not give the
first-period prices. -/
theorem review_exercise_35_ii_distort (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL ≤ cH) {δ : ℝ} (hδ : 0 ≤ δ)
    (hm : ∀ cu ∈ ({cL, cH} : Set ℝ), 0 ≤ a + d * re35P2 a b d cu cL - b * cL)
    (hfail : ¬ RE35NoMimic a b d cL cH δ (re35Strat a b d cL cH)) {s : Bool → ℝ}
    {β : ℝ → Bool} (h : IsRE35SepPBE a b d cL cH δ s β) :
    s true = saiBR a b d cL ((s true + s false) / 2) ∧
      s false ≠ saiBR a b d cH ((s true + s false) / 2) ∧ s ≠ re35Strat a b d cL cH := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  obtain ⟨_, hβT, hβF, hIC⟩ := h
  have hW := re35W_le (a := a) hb hd hc true (fun cu hcu => by simpa [saiCost] using hm cu hcu)
  have hWd := mul_le_mul_of_nonneg_left hW hδ
  have hL : s true = saiBR a b d cL ((s true + s false) / 2) := by
    rw [← re35_bestResp_iff hb]
    intro p
    have := hIC true p
    simp only [saiCost, ↓reduceIte] at this
    cases hβ : β p
    · rw [hβ] at this; linarith
    · rw [hβ] at this; linarith
  have hnot : s ≠ re35Strat a b d cL cH := by
    intro hs
    apply hfail
    have := hIC true (s false)
    rw [hβF] at this
    simp only [saiCost, ↓reduceIte] at this
    rw [← hs]
    exact this
  refine ⟨hL, fun hH => hnot ?_, hnot⟩
  have hE : IsRE35Eqm a b d cL cH s s := by
    intro t
    have : IsBestResp (re35Interim a b d (saiCost cL cH t)) s (s t) := by
      rw [re35_bestResp_iff hb]
      cases t
      · exact hH
      · exact hL
    exact ⟨this, this⟩
  exact ((review_exercise_35_i hb hd1 hd2 s s).1 hE).1

/-- **Review Exercise 35(ii)** (Tirole, p. 470), instance where the one-period equilibrium gives
the first-period prices: `a = b = 1`, `d = 1/2`, `c_L = 0`, `c_H = 1/2`, `δ = 1` (one-period
prices `17/24` and `23/24`). -/
theorem review_exercise_35_ii_one_period_instance :
    RE35NoMimic 1 1 (1 / 2) 0 (1 / 2) 1 (re35Strat 1 1 (1 / 2) 0 (1 / 2)) ∧
      ∃ β, IsRE35SepPBE 1 1 (1 / 2) 0 (1 / 2) 1 (re35Strat 1 1 (1 / 2) 0 (1 / 2)) β := by
  have hmim : RE35NoMimic 1 1 (1 / 2) 0 (1 / 2) 1 (re35Strat 1 1 (1 / 2) 0 (1 / 2)) := by
    simp only [RE35NoMimic, re35Interim, re35W, re35Strat, re35Pe, re35P2, saiBR, saiProfit,
      saiCost, ↓reduceIte, Bool.false_eq_true]
    norm_num
  refine ⟨hmim, (review_exercise_35_ii_one_period (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun cu hcu => ?_)).2 hmim⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcu
  rcases hcu with rfl | rfl <;> norm_num [re35P2]

/-- **Review Exercise 35(ii)** (Tirole, p. 470), instances of first-period distortion, for both
signs of `d`. (i) `a = b = 1`, `d = 1/2`, `c_L = 0`, `c_H = 1/10`, `δ = 1`: the low type would
mimic at the one-period prices `27/40`, `29/40`; the prices `19/28` (low) and `3/4` (high) with
`re35Bel` form a separating PBE in which the high type's price is not its one-period best
response. (ii) The same with `d = −1/2`, `c_H = 1/5`, `δ = 4` (one-period prices `39/100`,
`49/100`; equilibrium prices `23/60` and `11/20`). -/
theorem review_exercise_35_ii_distort_instance :
    (¬ RE35NoMimic 1 1 (1 / 2) 0 (1 / 10) 1 (re35Strat 1 1 (1 / 2) 0 (1 / 10)) ∧
      IsRE35SepPBE 1 1 (1 / 2) 0 (1 / 10) 1 (fun t => if t then 19 / 28 else 3 / 4)
        (re35Bel fun t => if t then 19 / 28 else 3 / 4) ∧
      (3 / 4 : ℝ) ≠ saiBR 1 1 (1 / 2) (1 / 10) ((19 / 28 + 3 / 4) / 2)) ∧
    (¬ RE35NoMimic 1 1 (-(1 / 2)) 0 (1 / 5) 4 (re35Strat 1 1 (-(1 / 2)) 0 (1 / 5)) ∧
      IsRE35SepPBE 1 1 (-(1 / 2)) 0 (1 / 5) 4 (fun t => if t then 23 / 60 else 11 / 20)
        (re35Bel fun t => if t then 23 / 60 else 11 / 20) ∧
      (11 / 20 : ℝ) ≠ saiBR 1 1 (-(1 / 2)) (1 / 5) ((23 / 60 + 11 / 20) / 2)) := by
  have f1 : ¬ RE35NoMimic 1 1 (1 / 2) 0 (1 / 10) 1 (re35Strat 1 1 (1 / 2) 0 (1 / 10)) := by
    simp only [RE35NoMimic, re35Interim, re35W, re35Strat, re35Pe, re35P2, saiBR, saiProfit,
      saiCost, ↓reduceIte, Bool.false_eq_true]
    norm_num
  have f2 : ¬ RE35NoMimic 1 1 (-(1 / 2)) 0 (1 / 5) 4 (re35Strat 1 1 (-(1 / 2)) 0 (1 / 5)) := by
    simp only [RE35NoMimic, re35Interim, re35W, re35Strat, re35Pe, re35P2, saiBR, saiProfit,
      saiCost, ↓reduceIte, Bool.false_eq_true]
    norm_num
  have e1 : IsRE35SepPBE 1 1 (1 / 2) 0 (1 / 10) 1 (fun t => if t then 19 / 28 else 3 / 4)
      (re35Bel fun t => if t then 19 / 28 else 3 / 4) := by
    refine review_exercise_35_ii_suff (by norm_num) ?_ (by norm_num) ?_ ?_
    · simp only [saiBR, ↓reduceIte, Bool.false_eq_true]; norm_num
    · simp only [RE35NoMimic, re35Interim, re35W, re35P2, saiBR, saiProfit, saiCost, ↓reduceIte,
        Bool.false_eq_true]
      norm_num
    · simp only [re35Interim, re35W, re35P2, saiBR, saiProfit, saiCost, ↓reduceIte,
        Bool.false_eq_true]
      norm_num
  have e2 : IsRE35SepPBE 1 1 (-(1 / 2)) 0 (1 / 5) 4 (fun t => if t then 23 / 60 else 11 / 20)
      (re35Bel fun t => if t then 23 / 60 else 11 / 20) := by
    refine review_exercise_35_ii_suff (by norm_num) ?_ (by norm_num) ?_ ?_
    · simp only [saiBR, ↓reduceIte, Bool.false_eq_true]; norm_num
    · simp only [RE35NoMimic, re35Interim, re35W, re35P2, saiBR, saiProfit, saiCost, ↓reduceIte,
        Bool.false_eq_true]
      norm_num
    · simp only [re35Interim, re35W, re35P2, saiBR, saiProfit, saiCost, ↓reduceIte,
        Bool.false_eq_true]
      norm_num
  have hm : ∀ {d cH : ℝ}, 0 ≤ 1 + d * re35P2 1 1 d 0 0 - 1 * 0 →
      0 ≤ 1 + d * re35P2 1 1 d cH 0 - 1 * 0 →
      ∀ cu ∈ ({0, cH} : Set ℝ), 0 ≤ 1 + d * re35P2 1 1 d cu 0 - 1 * 0 := by
    intro d cH h0 h1 cu hcu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcu
    rcases hcu with rfl | rfl
    · exact h0
    · exact h1
  have d1 := review_exercise_35_ii_distort (a := 1) (b := 1) (d := 1 / 2) (cL := 0)
    (cH := 1 / 10) (δ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hm (by norm_num [re35P2]) (by norm_num [re35P2])) f1 e1
  have d2 := review_exercise_35_ii_distort (a := 1) (b := 1) (d := -(1 / 2)) (cL := 0)
    (cH := 1 / 5) (δ := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hm (by norm_num [re35P2]) (by norm_num [re35P2])) f2 e2
  exact ⟨⟨f1, e1, by simpa using d1.2.1⟩, ⟨f2, e2, by simpa using d2.2.1⟩⟩

/-! ### Review Exercise 37(i): the linear city with unit demand -/

/-- **Review Exercise 37(i)** (Tirole, p. 470). Firm 1's demand as a monopolist at the left end of
the line: the consumers in `[0, 1]` with `p + t x ≤ v` (Chapter 7's `cityDemand` with no rival). -/
noncomputable def re37MonoDemand (v t p : ℝ) : ℝ := cityDemand v (linCost t p 0) (fun _ => v)

/-- Firm 1's monopoly profit (production costs are `0`). -/
noncomputable def re37Mono (v t p : ℝ) : ℝ := p * re37MonoDemand v t p

/-- Firm 1's duopoly profit at the left end, against firm 2 at the right end charging `q`. -/
noncomputable def re37Profit1 (v t p q : ℝ) : ℝ := p * cityDemand v (linCost t p 0) (linCost t q 1)

/-- Firm 2's duopoly profit at the right end charging `q`, against firm 1 charging `p`. -/
noncomputable def re37Profit2 (v t q p : ℝ) : ℝ := q * cityDemand v (linCost t q 1) (linCost t p 0)

/-- The closed form of a firm's duopoly demand: `clamp01(min((q − p + t)/2t, (v − p)/t))`. -/
noncomputable def re37Q (v t p q : ℝ) : ℝ := clamp01 (min ((q - p + t) / (2 * t)) ((v - p) / t))

/-- The duopoly profit `½(v − t/2)` of Review Exercise 37(i). -/
noncomputable def re37Duo (v t : ℝ) : ℝ := (v - t / 2) / 2

variable {v t : ℝ}

theorem re37MonoDemand_eq (ht : 0 < t) (v p : ℝ) :
    re37MonoDemand v t p = clamp01 ((v - p) / t) := by
  unfold re37MonoDemand cityDemand
  rw [lc_set_congr (Q := fun x => x ≤ (v - p) / t) (fun x hx => ?_), lc_vol_le]
  simp only [linCost, sub_zero, abs_of_nonneg hx.1, and_self, le_div_iff₀ ht]
  constructor <;> intro h <;> linarith

theorem re37Demand1_eq (ht : 0 < t) (v p q : ℝ) :
    cityDemand v (linCost t p 0) (linCost t q 1) = re37Q v t p q := by
  unfold cityDemand re37Q
  rw [lc_set_congr (Q := fun x => x ≤ min ((q - p + t) / (2 * t)) ((v - p) / t))
    (fun x hx => ?_), lc_vol_le]
  have h1 : x - 1 ≤ 0 := by linarith [hx.2]
  simp only [linCost, sub_zero, abs_of_nonneg hx.1, abs_of_nonpos h1, le_min_iff,
    le_div_iff₀ ht, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * t)]
  constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith

theorem re37Demand2_eq (ht : 0 < t) (v p q : ℝ) :
    cityDemand v (linCost t q 1) (linCost t p 0) = re37Q v t q p := by
  unfold cityDemand re37Q
  rw [lc_set_congr (Q := fun x => 1 - min ((p - q + t) / (2 * t)) ((v - q) / t) ≤ x)
    (fun x hx => ?_), lc_vol_ge, sub_sub_cancel]
  have h1 : x - 1 ≤ 0 := by linarith [hx.2]
  simp only [linCost, sub_zero, abs_of_nonneg hx.1, abs_of_nonpos h1]
  rw [sub_le_comm, le_min_iff, le_div_iff₀ ht, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * t)]
  constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith

/-- `p · clamp01 z ≤ max(0, p z)` for `p ≥ 0`. -/
theorem re37_mul_clamp_le {p : ℝ} (hp : 0 ≤ p) (z : ℝ) : p * clamp01 z ≤ max 0 (p * z) := by
  rcases le_total z 0 with hz | hz
  · rw [clamp01_of_nonpos hz, mul_zero]; exact le_max_left _ _
  · have : clamp01 z ≤ z := max_le (min_le_right _ _) hz
    exact (mul_le_mul_of_nonneg_left this hp).trans (le_max_right _ _)

theorem re37Mono_eq (ht : 0 < t) (v p : ℝ) : re37Mono v t p = p * clamp01 ((v - p) / t) := by
  rw [re37Mono, re37MonoDemand_eq ht]

/-- On `[v − t, v]` the monopolist sells to `(v − p)/t` consumers. -/
theorem re37Mono_mid (ht : 0 < t) {p : ℝ} (h1 : v - t ≤ p) (h2 : p ≤ v) :
    4 * t * re37Mono v t p = 4 * p * (v - p) := by
  rw [re37Mono_eq ht, clamp01_of_mem (div_nonneg (by linarith) ht.le)
    ((div_le_one ht).2 (by linarith))]
  field_simp

/-- At prices `p ≥ v` nobody buys. -/
theorem re37Mono_high (ht : 0 < t) {p : ℝ} (h : v ≤ p) : re37Mono v t p = 0 := by
  rw [re37Mono_eq ht, clamp01_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) ht.le),
    mul_zero]

/-- At prices `p ≤ v − t` the whole market buys. -/
theorem re37Mono_low (ht : 0 < t) {p : ℝ} (h : p ≤ v - t) : re37Mono v t p = p := by
  rw [re37Mono_eq ht, clamp01_of_one_le ((one_le_div ht).2 (by linarith)), mul_one]

theorem re37Mono_half (ht : 0 < t) (hv : 0 ≤ v) (hv2 : v ≤ 2 * t) :
    re37Mono v t (v / 2) = v ^ 2 / (4 * t) := by
  rw [re37Mono_eq ht, clamp01_of_mem (div_nonneg (by linarith) ht.le)
    ((div_le_one ht).2 (by linarith))]
  field_simp
  ring

theorem re37Mono_lt (ht : 0 < t) (hv : 0 < v) {p : ℝ} (hp : p ≠ v / 2) :
    re37Mono v t p < v ^ 2 / (4 * t) := by
  rw [re37Mono_eq ht]
  have hpos : 0 < v ^ 2 / (4 * t) := by positivity
  rcases le_or_gt p 0 with h | h
  · have := clamp01_nonneg ((v - p) / t)
    nlinarith [mul_nonneg (neg_nonneg.2 h) this]
  · refine (re37_mul_clamp_le h.le _).trans_lt (max_lt hpos ?_)
    have hne : p - v / 2 ≠ 0 := sub_ne_zero.2 hp
    have hsq : 0 < (p - v / 2) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hne).symm
    rw [mul_div_assoc', div_lt_div_iff₀ ht (by positivity)]
    nlinarith [mul_pos ht hsq]

theorem re37Mono_le (ht : 0 < t) (hv : 0 < v) (hv2 : v ≤ 2 * t) (p : ℝ) :
    re37Mono v t p ≤ v ^ 2 / (4 * t) := by
  by_cases hp : p = v / 2
  · rw [hp, re37Mono_half ht hv.le hv2]
  · exact (re37Mono_lt ht hv hp).le

/-- **Review Exercise 37(i)** (Tirole, p. 470), monopoly. For `t ≤ v ≤ 3t/2`, if firm 2 does not
enter, firm 1's monopoly profit is `v²/4t`, earned at the unique optimal price `v/2`. -/
theorem review_exercise_37_i_monopoly (ht : 0 < t) (hv1 : t ≤ v) (hv2 : v ≤ 3 * t / 2) :
    (∀ p, re37Mono v t p ≤ v ^ 2 / (4 * t)) ∧ re37Mono v t (v / 2) = v ^ 2 / (4 * t) ∧
      ∀ p, re37Mono v t p = v ^ 2 / (4 * t) → p = v / 2 := by
  have hv : 0 < v := by linarith
  refine ⟨re37Mono_le ht hv (by linarith), re37Mono_half ht hv.le (by linarith), fun p hp => ?_⟩
  by_contra hne
  exact (re37Mono_lt ht hv hne).ne hp

/-- A price on the "kink" `p + q = 2v − t` (the marginal consumer gets zero surplus) is a global
best response to `q` when `v/2 ≤ p` (raising the price as a local monopolist does not pay) and
`2p ≤ q + t` (cutting it to steal customers does not pay). -/
theorem re37_kink_br (ht : 0 < t) (hv : 0 < v) (hv2 : v ≤ 2 * t) {p q : ℝ}
    (hk : p + q = 2 * v - t) (h1 : v / 2 ≤ p) (h2 : 2 * p ≤ q + t) :
    re37Q v t p q = (v - p) / t ∧ ∀ p', p' * re37Q v t p' q ≤ p * re37Q v t p q := by
  have hpv : p ≤ v := by linarith
  have hB : (q - p + t) / (2 * t) = (v - p) / t := by
    rw [show q - p + t = 2 * (v - p) by linarith, mul_div_mul_left _ _ two_ne_zero]
  have hQ : re37Q v t p q = (v - p) / t := by
    unfold re37Q
    rw [hB, min_self, clamp01_of_mem (div_nonneg (by linarith) ht.le)
      ((div_le_one ht).2 (by linarith))]
  refine ⟨hQ, fun p' => ?_⟩
  rw [hQ]
  have h0 : 0 ≤ p * ((v - p) / t) := mul_nonneg (by linarith) (div_nonneg (by linarith) ht.le)
  rcases le_or_gt p' 0 with hp' | hp'
  · have := clamp01_nonneg (min ((q - p' + t) / (2 * t)) ((v - p') / t))
    unfold re37Q
    nlinarith [mul_nonneg (neg_nonneg.2 hp') this]
  · unfold re37Q
    refine (re37_mul_clamp_le hp'.le _).trans (max_le h0 ?_)
    rcases le_total p p' with hpp | hpp
    · calc p' * min ((q - p' + t) / (2 * t)) ((v - p') / t) ≤ p' * ((v - p') / t) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hp'.le
        _ ≤ p * ((v - p) / t) := by
            rw [mul_div_assoc', mul_div_assoc']
            exact div_le_div_of_nonneg_right
              (by nlinarith [mul_nonneg (sub_nonneg.2 hpp) (by linarith : 0 ≤ p' + p - v)]) ht.le
    · calc p' * min ((q - p' + t) / (2 * t)) ((v - p') / t) ≤ p' * ((q - p' + t) / (2 * t)) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hp'.le
        _ ≤ p * ((q - p + t) / (2 * t)) := by
            rw [mul_div_assoc', mul_div_assoc']
            exact div_le_div_of_nonneg_right
              (by nlinarith [mul_nonneg (sub_nonneg.2 hpp) (by linarith : 0 ≤ q + t - p - p')])
              (by positivity)
        _ = p * ((v - p) / t) := by rw [hB]

/-- Every price pair on the kink `p + q = 2v − t` with `v/2 ≤ p, q` and `2p ≤ q + t`,
`2q ≤ p + t` is a Nash equilibrium of the duopoly (global best responses). -/
theorem re37_kink_nash (ht : 0 < t) (hv : 0 < v) (hv2 : v ≤ 2 * t) {p q : ℝ}
    (hk : p + q = 2 * v - t) (h1 : v / 2 ≤ p) (h2 : 2 * p ≤ q + t) (h3 : v / 2 ≤ q)
    (h4 : 2 * q ≤ p + t) :
    IsNashPair (re37Profit1 v t) (re37Profit2 v t) p q := by
  unfold IsNashPair
  simp only [re37Profit1, re37Profit2, re37Demand1_eq ht, re37Demand2_eq ht]
  exact ⟨(re37_kink_br ht hv hv2 hk h1 h2).2, (re37_kink_br ht hv hv2 (by linarith) h3 h4).2⟩

/-- **Review Exercise 37(i)** (Tirole, p. 470), duopoly. For `t ≤ v ≤ 3t/2`, if firm 2 enters,
both firms charging `v − t/2` is a Nash equilibrium (global best responses) and each firm's
duopoly profit is `½(v − t/2)`. -/
theorem review_exercise_37_i_duopoly (ht : 0 < t) (hv1 : t ≤ v) (hv2 : v ≤ 3 * t / 2) :
    IsNashPair (re37Profit1 v t) (re37Profit2 v t) (v - t / 2) (v - t / 2) ∧
      re37Profit1 v t (v - t / 2) (v - t / 2) = re37Duo v t ∧
      re37Profit2 v t (v - t / 2) (v - t / 2) = re37Duo v t := by
  have hv : 0 < v := by linarith
  have hk := re37_kink_br ht hv (by linarith) (p := v - t / 2) (q := v - t / 2) (by ring)
    (by linarith) (by linarith)
  have hval : (v - t / 2) * ((v - (v - t / 2)) / t) = re37Duo v t := by
    unfold re37Duo; field_simp; ring
  refine ⟨re37_kink_nash ht hv (by linarith) (by ring) (by linarith) (by linarith)
    (by linarith) (by linarith), ?_, ?_⟩
  · rw [re37Profit1, re37Demand1_eq ht, hk.1, hval]
  · rw [re37Profit2, re37Demand2_eq ht, hk.1, hval]

/-- **Review Exercise 37(i)** (Tirole, p. 470): `v − t/2` is the only symmetric duopoly
equilibrium price (for `t ≤ v ≤ 3t/2`). -/
theorem review_exercise_37_i_symm_unique (ht : 0 < t) (hv1 : t ≤ v) (hv2 : v ≤ 3 * t / 2)
    {p : ℝ} (h : IsNashPair (re37Profit1 v t) (re37Profit2 v t) p p) : p = v - t / 2 := by
  have hd := h.1
  simp only [re37Profit1, re37Demand1_eq ht] at hd
  have hhalf : (p - p + t) / (2 * t) = 1 / 2 := by
    rw [sub_self, zero_add]; field_simp
  have hQpp : re37Q v t p p = clamp01 (min (1 / 2) ((v - p) / t)) := by
    unfold re37Q; rw [hhalf]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hA : 1 / 2 < (v - p) / t := by rw [lt_div_iff₀ ht]; linarith
    have hQ : re37Q v t p p = 1 / 2 := by
      rw [hQpp, min_eq_left hA.le, clamp01_of_mem (by norm_num) (by norm_num)]
    rcases lt_or_ge p 0 with hp0 | hp0
    · have h1 := hd v
      have hv0 : re37Q v t v p = 0 := by
        unfold re37Q; rw [sub_self, zero_div]; exact clamp01_of_nonpos (min_le_right _ _)
      rw [hQ, hv0] at h1
      linarith
    · rcases lt_or_eq_of_le hv2 with hv3 | hv3
      · have h1 := hd (v - t / 2)
        have hz : re37Q v t (v - t / 2) p = (p - (v - t / 2) + t) / (2 * t) := by
          unfold re37Q
          rw [min_eq_left, clamp01_of_mem]
          · exact div_nonneg (by linarith) (by positivity)
          · exact (div_le_one (by positivity)).2 (by linarith)
          · rw [div_le_div_iff₀ (by positivity) ht]; nlinarith
        rw [hQ, hz, mul_div_assoc', div_le_iff₀ (by positivity)] at h1
        nlinarith [mul_pos (sub_pos.2 hlt) (by linarith : 0 < t - (v - t / 2)), ht]
      · have hpt : p < t := by linarith
        have h1 := hd ((p + t) / 2)
        have hB : (p - (p + t) / 2 + t) / (2 * t) = (p + t) / (4 * t) := by
          field_simp; ring
        have hz : re37Q v t ((p + t) / 2) p = (p + t) / (4 * t) := by
          unfold re37Q
          rw [hB, min_eq_left, clamp01_of_mem]
          · exact div_nonneg (by linarith) (by positivity)
          · exact (div_le_one (by positivity)).2 (by linarith)
          · rw [div_le_div_iff₀ (by positivity) ht]
            nlinarith [mul_le_mul_of_nonneg_left hpt.le ht.le]
        have he : (p + t) / 2 * ((p + t) / (4 * t)) = (p + t) ^ 2 / (8 * t) := by
          field_simp; ring
        rw [hQ, hz, he, div_le_iff₀ (by positivity)] at h1
        nlinarith [mul_pos (sub_pos.2 hpt) (sub_pos.2 hpt)]
  · have hA : (v - p) / t < 1 / 2 := by rw [div_lt_iff₀ ht]; linarith
    have hQ : re37Q v t p p = clamp01 ((v - p) / t) := by rw [hQpp, min_eq_right hA.le]
    have h1 := hd (v - t / 2)
    have hz : re37Q v t (v - t / 2) p = 1 / 2 := by
      unfold re37Q
      have e : (v - (v - t / 2)) / t = 1 / 2 := by field_simp; ring
      rw [e, min_eq_right, clamp01_of_mem (by norm_num) (by norm_num)]
      rw [le_div_iff₀ (by positivity)]; linarith
    rw [hz, hQ] at h1
    have hp0 : 0 < p := by linarith
    have hb := re37_mul_clamp_le hp0.le ((v - p) / t)
    have hm : max 0 (p * ((v - p) / t)) < (v - t / 2) * (1 / 2) := by
      apply max_lt (by nlinarith)
      rw [mul_div_assoc', div_lt_iff₀ ht]
      nlinarith [mul_pos (sub_pos.2 hgt) (by linarith : 0 < p - t / 2)]
    linarith

/-- **Review Exercise 37(i)**, departure: the duopoly also has ASYMMETRIC equilibria. With
`t = 4`, `v = 5` (so `t ≤ v ≤ 3t/2`) the prices `(14/5, 16/5)` form a Nash equilibrium; the
symmetric price is `v − t/2 = 3`. -/
theorem review_exercise_37_i_asymm :
    IsNashPair (re37Profit1 5 4) (re37Profit2 5 4) (14 / 5) (16 / 5) ∧ (4 : ℝ) ≤ 5 ∧
      (5 : ℝ) ≤ 3 * 4 / 2 ∧ (14 / 5 : ℝ) ≠ 16 / 5 :=
  ⟨re37_kink_nash (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num, by norm_num⟩

/-! ### Review Exercise 37(ii): Milgrom-Roberts limit pricing on the line -/

/-- The demand parameter of type `b` (`true` = `v̲`, the type that does not attract entry). -/
def re37Val (vl vh : ℝ) (b : Bool) : ℝ := if b then vl else vh

/-- **Review Exercise 37(ii)** (Tirole, p. 470). The Milgrom-Roberts game of §9.4 (`LPModel`) for
the linear city: type `true` has demand parameter `v̲`, type `false` has `v̄`; first-period
monopoly profit `re37Mono v`, monopoly price `v/2`, second-period duopoly profit `½(v − t/2)`
for the incumbent and for the entrant (who learns `v` before competing), the entrant's net of
the entry cost `f`, discount factor `δ`. -/
noncomputable def re37LP (vl vh t f δ : ℝ) : LPModel where
  M b p := re37Mono (re37Val vl vh b) t p
  pm b := re37Val vl vh b / 2
  D1 b := re37Duo (re37Val vl vh b) t
  D2 b := re37Duo (re37Val vl vh b) t - f
  δ := δ

/-- The assumptions of Review Exercise 37(ii): `t ≤ v̲`, `v̄ ≤ 3t/2`, the entry cost strictly
between `½(v̲ − t/2)` and `½(v̄ − t/2)` (so `v̲ < v̄`), and `δ > 0`. -/
structure RE37Hyp (vl vh t f δ : ℝ) : Prop where
  t_pos : 0 < t
  t_le : t ≤ vl
  le_vh : vh ≤ 3 * t / 2
  f_lo : re37Duo vl t < f
  f_hi : f < re37Duo vh t
  δ_pos : 0 < δ

/-- An instance of `RE37Hyp`: `t = 2`, `v̲ = 2`, `v̄ = 3`, `f = 3/4`, `δ = 1`. -/
theorem re37Hyp_instance : RE37Hyp 2 3 2 (3 / 4) 1 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num [re37Duo], by norm_num [re37Duo],
    by norm_num⟩

variable {vl vh f δ : ℝ}

theorem RE37Hyp.lt (h : RE37Hyp vl vh t f δ) : vl < vh := by
  have := h.f_lo; have := h.f_hi; unfold re37Duo at *; linarith

/-- `M(v) − D(v) = (v − t)²/4t`: the gain from monopolising the second period. -/
theorem re37_gap (ht : 0 < t) (v : ℝ) : v ^ 2 / (4 * t) - re37Duo v t = (v - t) ^ 2 / (4 * t) := by
  unfold re37Duo; field_simp; ring

/-- The conditions of Review Exercise 37(ii)(b) in polynomial form. -/
theorem re37_poly (ht : 0 < t) (v M δ : ℝ) :
    (δ * (v ^ 2 / (4 * t) - re37Duo v t) ≤ v ^ 2 / (4 * t) - M ↔
        δ * (v - t) ^ 2 ≤ v ^ 2 - 4 * t * M) ∧
      (v ^ 2 / (4 * t) - M ≤ δ * (v ^ 2 / (4 * t) - re37Duo v t) ↔
        v ^ 2 - 4 * t * M ≤ δ * (v - t) ^ 2) := by
  have e1 : δ * (v ^ 2 / (4 * t) - re37Duo v t) = δ * (v - t) ^ 2 / (4 * t) := by
    rw [re37_gap ht, mul_div_assoc']
  have e2 : v ^ 2 / (4 * t) - M = (v ^ 2 - 4 * t * M) / (4 * t) := by field_simp
  have h4 : (0 : ℝ) < 4 * t := by positivity
  rw [e1, e2, div_le_div_iff_of_pos_right h4, div_le_div_iff_of_pos_right h4]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem RE37Hyp.val_ge (h : RE37Hyp vl vh t f δ) (b : Bool) : t ≤ re37Val vl vh b := by
  cases b
  · simp only [re37Val, Bool.false_eq_true, ↓reduceIte]; linarith [h.lt, h.t_le]
  · exact h.t_le

theorem RE37Hyp.val_le (h : RE37Hyp vl vh t f δ) (b : Bool) : re37Val vl vh b ≤ 3 * t / 2 := by
  cases b
  · exact h.le_vh
  · simp only [re37Val, ↓reduceIte]; linarith [h.lt, h.le_vh]

/-- In `re37LP`, `Mᵗ = v²/4t`. -/
theorem re37LP_Mm (h : RE37Hyp vl vh t f δ) (b : Bool) :
    (re37LP vl vh t f δ).Mm b = re37Val vl vh b ^ 2 / (4 * t) :=
  re37Mono_half h.t_pos (by linarith [h.val_ge b, h.t_pos]) (by linarith [h.val_le b, h.t_pos])

/-- The incumbent's total payoff in `re37LP`. -/
theorem re37LP_pay (h : RE37Hyp vl vh t f δ) (b : Bool) (p : ℝ) (c : Bool) :
    (re37LP vl vh t f δ).pay b p c = re37Mono (re37Val vl vh b) t p +
      δ * (if c then re37Duo (re37Val vl vh b) t else re37Val vl vh b ^ 2 / (4 * t)) := by
  unfold LPModel.pay; rw [re37LP_Mm h]; rfl

/-- The entrant's expected profit in `re37LP`. -/
theorem re37LP_entProfit (ν : ℝ) :
    (re37LP vl vh t f δ).entProfit ν = ν * (re37Duo vl t - f) + (1 - ν) * (re37Duo vh t - f) :=
  rfl

/-- Necessary conditions for a separating PBE of `re37LP` (Review Exercise 37(ii)(a),(b)). -/
theorem re37_nec (h : RE37Hyp vl vh t f δ) {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool} {μ : ℝ → ℝ}
    (hp : (re37LP vl vh t f δ).IsLPPBE x s e μ) (hs : IsSeparating s) :
    s false = vh / 2 ∧ e (s false) = true ∧ e (s true) = false ∧
      δ * (vh ^ 2 / (4 * t) - re37Duo vh t) ≤ vh ^ 2 / (4 * t) - re37Mono vh t (s true) ∧
      vl ^ 2 / (4 * t) - re37Mono vl t (s true) ≤ δ * (vl ^ 2 / (4 * t) - re37Duo vl t) := by
  have ht := h.t_pos
  obtain ⟨h1, h0⟩ := (LPModel.claim_9_4_c hp).1 hs
  have hgap : ∀ v, re37Duo v t ≤ v ^ 2 / (4 * t) := fun v => by
    have := re37_gap ht v
    have : 0 ≤ (v - t) ^ 2 / (4 * t) := by positivity
    linarith
  have eH : e (s false) = true := by
    have hb := (hp.2.2.2.2 (s false)).2.2.2
    rw [h0, re37LP_entProfit] at hb
    cases he : e (s false)
    · have := hb he; have := h.f_hi; linarith
    · rfl
  have eL : e (s true) = false := by
    have hb := (hp.2.2.2.2 (s true)).2.2.1
    rw [h1, re37LP_entProfit] at hb
    cases he : e (s true)
    · rfl
    · have := hb he; have := h.f_lo; linarith
  have hvh : 0 < vh := by linarith [h.lt, h.t_le]
  have hvl : 0 < vl := by linarith [h.t_le]
  have hite : ∀ v (c : Bool), δ * re37Duo v t ≤
      δ * (if c = true then re37Duo v t else v ^ 2 / (4 * t)) := by
    intro v c
    split_ifs
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left (hgap v) h.δ_pos.le
  have dH := hp.1 false (vh / 2)
  rw [eH] at dH
  simp only [re37LP_pay h, re37Val, Bool.false_eq_true, ↓reduceIte] at dH
  rw [re37Mono_half ht hvh.le (by linarith [h.le_vh])] at dH
  have := hite vh (e (vh / 2))
  have hsF : s false = vh / 2 := by
    by_contra hne
    have := re37Mono_lt ht hvh hne
    linarith
  have d99 := hp.1 false (s true)
  rw [eL, eH] at d99
  simp only [re37LP_pay h, re37Val, Bool.false_eq_true, ↓reduceIte] at d99
  rw [hsF, re37Mono_half ht hvh.le (by linarith [h.le_vh])] at d99
  have d910 := hp.1 true (vl / 2)
  rw [eL] at d910
  simp only [re37LP_pay h, re37Val, Bool.false_eq_true, ↓reduceIte] at d910
  rw [re37Mono_half ht hvl.le (by linarith [h.lt, h.le_vh])] at d910
  have := hite vl (e (vl / 2))
  refine ⟨hsF, eH, eL, by nlinarith, by nlinarith⟩

/-- **Review Exercise 37(ii)(a)** (Tirole, p. 470). In every separating PBE the high-demand type
`v̄` charges its monopoly price `v̄/2` (and entry follows), while the price of type `v̲` deters
entry. -/
theorem review_exercise_37_ii_a (h : RE37Hyp vl vh t f δ) {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool}
    {μ : ℝ → ℝ} (hp : (re37LP vl vh t f δ).IsLPPBE x s e μ) (hs : IsSeparating s) :
    s false = vh / 2 ∧ e (s false) = true ∧ e (s true) = false :=
  let ⟨a1, a2, a3, _⟩ := re37_nec h hp hs; ⟨a1, a2, a3⟩

/-- **Review Exercise 37(ii)(b)** (Tirole, p. 470), the conditions on the price `p₁` of type `v̲`
in every separating PBE, the analogues of (9.9) and (9.10):
`M(v̄) − M_{v̄}(p₁) ≥ δ(M(v̄) − D(v̄))` and `M(v̲) − M_{v̲}(p₁) ≤ δ(M(v̲) − D(v̲))`, with
`M(v) = v²/4t`, `D(v) = ½(v − t/2)`. -/
theorem review_exercise_37_ii_b (h : RE37Hyp vl vh t f δ) {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool}
    {μ : ℝ → ℝ} (hp : (re37LP vl vh t f δ).IsLPPBE x s e μ) (hs : IsSeparating s) :
    δ * (vh ^ 2 / (4 * t) - re37Duo vh t) ≤ vh ^ 2 / (4 * t) - re37Mono vh t (s true) ∧
      vl ^ 2 / (4 * t) - re37Mono vl t (s true) ≤ δ * (vl ^ 2 / (4 * t) - re37Duo vl t) :=
  let ⟨_, _, _, a4, a5⟩ := re37_nec h hp hs; ⟨a4, a5⟩

/-- **Review Exercise 37(ii)(b)** (Tirole, p. 470), sufficiency: every price `p₁` satisfying the
two conditions is the price of type `v̲` in a separating PBE (type `v̄` at `v̄/2`, off-path belief
`v = v̄`, entry iff `p ≠ p₁`), for every prior `x`. -/
theorem review_exercise_37_ii_b_suff (h : RE37Hyp vl vh t f δ) {pL : ℝ}
    (h99 : δ * (vh ^ 2 / (4 * t) - re37Duo vh t) ≤ vh ^ 2 / (4 * t) - re37Mono vh t pL)
    (h910 : vl ^ 2 / (4 * t) - re37Mono vl t pL ≤ δ * (vl ^ 2 / (4 * t) - re37Duo vl t))
    (x : ℝ) :
    (re37LP vl vh t f δ).IsLPPBE x (LPModel.sepStrat (m := re37LP vl vh t f δ) pL)
        (LPModel.sepEntry pL) (LPModel.sepBel pL) ∧
      IsSeparating (LPModel.sepStrat (m := re37LP vl vh t f δ) pL) := by
  have ht := h.t_pos
  have hvh : 0 < vh := by linarith [h.lt, h.t_le]
  have hvl : 0 < vl := by linarith [h.t_le]
  have hMh := re37Mono_half ht hvh.le (by linarith [h.le_vh])
  have hgH : 0 < δ * (vh ^ 2 / (4 * t) - re37Duo vh t) := by
    rw [re37_gap ht]
    have : 0 < vh - t := by linarith [h.lt, h.t_le]
    exact mul_pos h.δ_pos (div_pos (pow_pos this 2) (by positivity))
  have hne : vh / 2 ≠ pL := by
    intro heq
    rw [← heq, hMh] at h99
    linarith
  have hst : LPModel.sepStrat (m := re37LP vl vh t f δ) pL true = pL := rfl
  have hsf : LPModel.sepStrat (m := re37LP vl vh t f δ) pL false = vh / 2 := rfl
  have eL : LPModel.sepEntry pL pL = false := by simp [LPModel.sepEntry]
  have eH : LPModel.sepEntry pL (vh / 2) = true := by simp [LPModel.sepEntry, hne]
  have hmaxH := re37Mono_le ht hvh (by linarith [h.le_vh])
  have hmaxL := re37Mono_le ht hvl (by linarith [h.lt, h.le_vh])
  have hgapL : 0 ≤ δ * (vl ^ 2 / (4 * t) - re37Duo vl t) := by
    rw [re37_gap ht]; exact mul_nonneg h.δ_pos.le (by positivity)
  refine ⟨⟨fun b p => ?_, fun p h1 h2 => ?_, fun p h1 _ => ?_, fun p h1 h2 => ?_,
    fun p => ?_⟩, ?_⟩
  · by_cases hp : p = pL
    · subst hp
      cases b
      · rw [hsf, eH, eL, re37LP_pay h, re37LP_pay h]
        simp only [re37Val, Bool.false_eq_true, ↓reduceIte]
        rw [hMh]; linarith
      · rw [hst]
    · have he : LPModel.sepEntry pL p = true := by simp [LPModel.sepEntry, hp]
      rw [he]
      cases b
      · rw [hsf, eH, re37LP_pay h, re37LP_pay h]
        simp only [re37Val, Bool.false_eq_true, ↓reduceIte]
        rw [hMh]; linarith [hmaxH p]
      · rw [hst, eL, re37LP_pay h, re37LP_pay h]
        simp only [re37Val, Bool.false_eq_true, ↓reduceIte]
        linarith [hmaxL p]
  · rw [hst] at h1; rw [hsf] at h2; exact absurd (h2.trans h1.symm) hne
  · rw [hst] at h1; simp [LPModel.sepBel, ← h1]
  · rw [hsf] at h1; rw [hst] at h2; simp [LPModel.sepBel, ← h1, hne]
  · by_cases hp : p = pL
    · simp only [LPModel.sepBel, LPModel.sepEntry, hp, ↓reduceIte, re37LP_entProfit]
      refine ⟨zero_le_one, le_rfl, fun h' => absurd h' (by decide), fun _ => ?_⟩
      have := h.f_lo; linarith
    · simp only [LPModel.sepBel, LPModel.sepEntry, hp, ↓reduceIte, re37LP_entProfit]
      refine ⟨le_rfl, zero_le_one, fun _ => ?_, fun h' => absurd h' (by decide)⟩
      have := h.f_hi; linarith
  · exact fun heq => hne heq.symm

/-- **Review Exercise 37(ii)(b)** (Tirole, p. 470): how `p₁` compares with `v̲/2`. If the
full-information price `v̲/2` does not separate, i.e. `(v̄ − v̲)² < δ(v̄ − t)²` (the analogue of
(9.11)), then in every separating PBE type `v̲` charges strictly less than `v̲/2`: limit pricing
(for `δ ≤ 1`). -/
theorem review_exercise_37_ii_b_lt (h : RE37Hyp vl vh t f δ) (hδ1 : δ ≤ 1)
    (h911 : (vh - vl) ^ 2 < δ * (vh - t) ^ 2) {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool}
    {μ : ℝ → ℝ} (hp : (re37LP vl vh t f δ).IsLPPBE x s e μ) (hs : IsSeparating s) :
    s true < vl / 2 := by
  have ht := h.t_pos
  have hlt := h.lt
  have htl := h.t_le
  have hle := h.le_vh
  obtain ⟨hA, hB⟩ := review_exercise_37_ii_b h hp hs
  rw [(re37_poly ht _ _ _).1] at hA
  rw [(re37_poly ht _ _ _).2] at hB
  by_contra hge
  rw [not_lt] at hge
  have hδ0 := h.δ_pos
  rcases le_or_gt (s true) (vh / 2) with h1 | h1
  · rw [re37Mono_mid ht (by linarith) (by linarith)] at hA
    nlinarith [mul_nonneg (by linarith : 0 ≤ vh - 2 * s true) (by linarith : 0 ≤ 2 * s true - vl)]
  · rcases le_or_gt (s true) vl with h2 | h2
    · rw [re37Mono_mid ht (by linarith) (by linarith)] at hA
      rw [re37Mono_mid ht (by linarith) (by linarith)] at hB
      have k1 : δ * (vl - t) ^ 2 ≤ δ * (vh - t) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) hδ0.le
      nlinarith [mul_pos (by linarith : 0 < vh - vl) (by linarith : 0 < 4 * s true - vl - vh)]
    · rw [re37Mono_high ht h2.le] at hB
      have k1 : δ * (vl - t) ^ 2 ≤ (vl - t) ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) hδ1
      nlinarith [mul_pos ht (by linarith : 0 < 2 * vl - t)]

/-- **Review Exercise 37(ii)(b)**, converse: if `δ(v̄ − t)² ≤ (v̄ − v̲)²`, the full-information
monopoly price `v̲/2` is itself the price of type `v̲` in a separating PBE (no limit pricing). -/
theorem review_exercise_37_ii_b_ge (h : RE37Hyp vl vh t f δ)
    (h911 : δ * (vh - t) ^ 2 ≤ (vh - vl) ^ 2) (x : ℝ) :
    (re37LP vl vh t f δ).IsLPPBE x (LPModel.sepStrat (m := re37LP vl vh t f δ) (vl / 2))
        (LPModel.sepEntry (vl / 2)) (LPModel.sepBel (vl / 2)) ∧
      IsSeparating (LPModel.sepStrat (m := re37LP vl vh t f δ) (vl / 2)) := by
  have ht := h.t_pos
  have hlt := h.lt
  have htl := h.t_le
  have hle := h.le_vh
  refine review_exercise_37_ii_b_suff h ?_ ?_ x
  · rw [(re37_poly ht _ _ _).1, re37Mono_mid ht (by linarith) (by linarith)]
    nlinarith
  · rw [(re37_poly ht _ _ _).2, re37Mono_mid ht (by linarith) (by linarith)]
    nlinarith [mul_nonneg h.δ_pos.le (sq_nonneg (vl - t))]

/-- **Review Exercise 37(ii)(c)** (Tirole, p. 470). For `δ = 1` and `v̄ = 3t/2`: `t/2` is the
price of type `v̲` in a separating PBE, it is the ONLY separating price (so it is the least-cost
separating price), type `v̄` charges `3t/4`, and `t/2 ≤ v̲/2`, with `t/2 < v̲/2` iff `v̲ > t`. -/
theorem review_exercise_37_ii_c (h : RE37Hyp vl vh t f δ) (hδ : δ = 1) (hvh : vh = 3 * t / 2)
    (x : ℝ) :
    ((re37LP vl vh t f δ).IsLPPBE x (LPModel.sepStrat (m := re37LP vl vh t f δ) (t / 2))
        (LPModel.sepEntry (t / 2)) (LPModel.sepBel (t / 2)) ∧
      IsSeparating (LPModel.sepStrat (m := re37LP vl vh t f δ) (t / 2))) ∧
      (∀ s e μ, (re37LP vl vh t f δ).IsLPPBE x s e μ → IsSeparating s →
        s true = t / 2 ∧ s false = 3 * t / 4) ∧
      t / 2 ≤ vl / 2 ∧ (t / 2 < vl / 2 ↔ t < vl) := by
  have ht := h.t_pos
  have hlt := h.lt
  have htl := h.t_le
  refine ⟨review_exercise_37_ii_b_suff h ?_ ?_ x, fun s e μ hp hs => ?_, by linarith,
    ⟨fun h' => by linarith, fun h' => by linarith⟩⟩
  · rw [(re37_poly ht _ _ _).1, re37Mono_mid ht (by linarith) (by linarith), hδ, hvh]
    nlinarith
  · rw [(re37_poly ht _ _ _).2, re37Mono_mid ht (by linarith) (by linarith), hδ]
    nlinarith
  · have hsF := (review_exercise_37_ii_a h hp hs).1
    refine ⟨?_, by rw [hsF, hvh]; ring⟩
    obtain ⟨hA, hB⟩ := review_exercise_37_ii_b h hp hs
    rw [(re37_poly ht _ _ _).1, hδ, hvh] at hA
    rw [(re37_poly ht _ _ _).2, hδ] at hB
    set p := s true
    rcases le_or_gt p (vl - t) with h1 | h1
    · rw [re37Mono_low ht h1] at hB
      nlinarith
    rcases le_or_gt p vl with h2 | h2
    · rw [re37Mono_mid ht h1.le h2] at hB
      have hp1 : t / 2 ≤ p := by
        by_contra hc
        rw [not_le] at hc
        nlinarith [mul_pos (by linarith : 0 < t / 2 - p) (by linarith : 0 < vl - t / 2 - p)]
      have hp2 : p ≤ vl - t / 2 := by
        by_contra hc
        rw [not_le] at hc
        nlinarith [mul_pos (by linarith : 0 < p - t / 2) (by linarith : 0 < p - (vl - t / 2))]
      rw [re37Mono_mid ht (by linarith) (by linarith)] at hA
      by_contra hc
      have hp3 : t / 2 < p := lt_of_le_of_ne hp1 (Ne.symm hc)
      nlinarith [mul_pos (by linarith : 0 < p - t / 2) (by linarith : 0 < t - p)]
    · rw [re37Mono_high ht h2.le] at hB
      nlinarith

/-- **Review Exercise 37(ii)(c)**, correction: the printed strict `p₁ = t/2 < v̲/2` fails at the
admissible boundary `v̲ = t`. With `t = 2`, `v̲ = 2`, `v̄ = 3 = 3t/2`, `f = 3/4`, `δ = 1` all
assumptions hold, and in every separating PBE type `v̲` charges `t/2 = 1 = v̲/2`. -/
theorem review_exercise_37_ii_c_counter (x : ℝ) :
    RE37Hyp 2 3 2 (3 / 4) 1 ∧
      (∀ s e μ, (re37LP 2 3 2 (3 / 4) 1).IsLPPBE x s e μ → IsSeparating s → s true = 2 / 2) ∧
      ¬ ((2 : ℝ) / 2 < 2 / 2) :=
  ⟨re37Hyp_instance,
    fun s e μ hp hs => ((review_exercise_37_ii_c re37Hyp_instance rfl (by norm_num) x).2.1
      s e μ hp hs).1, lt_irrefl _⟩

/-- **Review Exercise 37(ii)(c)**, bridge: for a nondegenerate prior the equilibrium at `t/2` is
MWG's perfect Bayesian equilibrium (Appendix A to Chapter 13) of the signalling game `lpGame`. -/
theorem review_exercise_37_ii_c_isPBE (h : RE37Hyp vl vh t f δ) (hδ : δ = 1)
    (hvh : vh = 3 * t / 2) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (lpGame (re37LP vl vh t f δ)).IsPBE (lpPrior x)
      (LPModel.sepStrat (m := re37LP vl vh t f δ) (t / 2))
      (fun a _ => LPModel.sepEntry (t / 2) a) (lpBel (LPModel.sepBel (t / 2))) :=
  (isLPPBE_iff_isPBE _ hx0 hx1 _ _ _).1 (review_exercise_37_ii_c h hδ hvh x).1.1

/-! ### Review Exercise 38 -/

/-- **Review Exercise 38** (Tirole, p. 470). The entry game as Chapter 9's chain-store game: the
entrant earns `1` if the incumbent acquiesces and `−1` if it preys; the incumbent earns `4` without
entry, `2` after acquiescence and `1 = 2 − 1` after predation. -/
def re38Chain : ChainStore := ⟨1, 1, 4, 2, 1⟩

/-- **Review Exercise 38(i)** (Tirole, p. 470). The perfect equilibrium of the one-shot game is
unique: the entrant enters and the incumbent acquiesces; payoffs `(2, 1)`. -/
theorem review_exercise_38_i :
    (∀ ent pr, re38Chain.IsSPE 1 ent pr → ent [] = true ∧ pr [] = false) ∧
      re38Chain.IsSPE 1 (fun _ => true) (fun _ => false) ∧
      re38Chain.incVal (fun _ => true) (fun _ => false) 1 [] = 2 ∧
      re38Chain.entPay (fun _ => false) [] true = 1 := by
  refine ⟨fun ent pr hs => ChainStore.footnote_9_47 (by norm_num [re38Chain])
    (by norm_num [re38Chain]) hs [] (by simp), ChainStore.footnote_9_47_exists
    (by norm_num [re38Chain]) (by norm_num [re38Chain]) 1, ?_, ?_⟩
  · simp [ChainStore.incVal, re38Chain]
  · simp [ChainStore.entPay, re38Chain]

/-- **Review Exercise 38(ii)** (Tirole, p. 470). Repeated twice (`δ = 1`) under complete
information, every perfect equilibrium has entry and acquiescence after every history (Selten's
chain-store paradox), and that profile is a perfect equilibrium. -/
theorem review_exercise_38_ii :
    (∀ ent pr, re38Chain.IsSPE 2 ent pr →
        ∀ h : List (Option Bool), h.length < 2 → ent h = true ∧ pr h = false) ∧
      re38Chain.IsSPE 2 (fun _ => true) (fun _ => false) :=
  ⟨fun _ _ hs h hh => ChainStore.footnote_9_47 (by norm_num [re38Chain])
    (by norm_num [re38Chain]) hs h hh, ChainStore.footnote_9_47_exists
    (by norm_num [re38Chain]) (by norm_num [re38Chain]) 2⟩

/-- **Review Exercise 38(iii)** (Tirole, p. 470). The game of (iii) as §9.6's two-market game:
with probability `1 − α` the incumbent "enjoys preying" (and preys), with probability `α` it has
the payoffs of (i). -/
def re38TM (α : ℝ) : TwoMarket := ⟨1 - α, 1, 1, 4, 2, 1⟩

theorem re38TM_hyp {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : (re38TM α).Hyp :=
  ⟨by simp only [re38TM]; linarith, by simp only [re38TM]; linarith, by norm_num [re38TM],
    by norm_num [re38TM], by norm_num [re38TM], by norm_num [re38TM]⟩

/-- **Review Exercise 38(iii)** (Tirole, p. 470), the incumbent that enjoys preying: preying is
strictly better in period 2 (`3 > 2`) and weakly dominant in period 1, whatever the entry
probabilities `e_P`, `e_A` after predation and acquiescence (it then preys if entry occurs). -/
theorem review_exercise_38_iii_strong {eP eA : ℝ} (hP : eP ≤ 1) (hA : 0 ≤ eA) :
    (2 : ℝ) < 3 ∧ 2 + (eA * 3 + (1 - eA) * 4) ≤ 3 + (eP * 3 + (1 - eP) * 4) :=
  ⟨by norm_num, by linarith⟩

/-- **Review Exercise 38(iii)** (Tirole, p. 470). The incumbent with the payoffs of (i) does NOT
play as in (ii) (always acquiesce): in every PBE it preys with positive probability in period 1. -/
theorem review_exercise_38_iii {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {P : TMProfile}
    (hP : (re38TM α).IsTMPBE P) : 0 < P.σ1 :=
  TwoMarket.claim_9_6_a (re38TM_hyp h0 h1) (by norm_num [re38TM]) hP

/-- In every PBE of the game of Review Exercise 38(iii), if the weak incumbent acquiesces with
positive probability in period 1, then `α σ₁ = 1 − α`, the posterior after predation is `1/2`,
the second entrant then enters with probability `1/2`, and after acquiescence it knows the
incumbent is weak and enters. -/
theorem re38_interior {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {P : TMProfile}
    (hP : (re38TM α).IsTMPBE P) (hσ : P.σ1 < 1) :
    α * P.σ1 = 1 - α ∧ P.μ (some true) = 1 / 2 ∧ P.e2 (some true) = 1 / 2 ∧
      P.μ (some false) = 0 ∧ P.e2 (some false) = 1 := by
  have hG := re38TM_hyp h0 h1
  have hσ2 := fun h => TwoMarket.claim_9_6_a_market2 hG hP h
  have hpos := review_exercise_38_iii h0 h1 hP
  obtain ⟨hμF, he2F, hwF⟩ := TwoMarket.tm_after_acq hG hP hσ
  obtain ⟨_, hS1, hE2, _, hBT, _, _, _⟩ := id hP
  have hwT : (re38TM α).weak2 P (some true) = 4 - 2 * P.e2 (some true) := by
    simp only [TwoMarket.weak2, re38TM, hσ2]; ring
  have hw3 : (re38TM α).weak2 P (some true) = 3 := by
    have a1 := hS1.2.2.1 hpos
    have a2 := hS1.2.2.2 hσ
    rw [hwF] at a1 a2
    rw [show (re38TM α).duo = 2 from rfl, show (re38TM α).f = 1 from rfl] at a1 a2
    linarith
  have he : P.e2 (some true) = 1 / 2 := by linarith
  have hent : (re38TM α).ent2Profit P (some true) = 1 - 2 * P.μ (some true) := by
    simp only [TwoMarket.ent2Profit, re38TM, hσ2]; ring
  have hμ : P.μ (some true) = 1 / 2 := by
    have a1 := (hE2 (some true)).2.2.1 (by rw [he]; norm_num)
    have a2 := (hE2 (some true)).2.2.2 (by rw [he]; norm_num)
    rw [hent] at a1 a2
    linarith
  have hB : P.μ (some true) * ((1 - α) + α * P.σ1) = 1 - α := by
    unfold BayesRule at hBT; simp only [re38TM] at hBT; linear_combination hBT
  rw [hμ] at hB
  exact ⟨by linarith, hμ, he, hμF, he2F⟩

/-- Bayes' rule when no entry occurred in period 1: the posterior is the prior `1 − α`. -/
theorem re38_none {α : ℝ} {P : TMProfile} (hP : (re38TM α).IsTMPBE P) : P.μ none = 1 - α := by
  have hBN := hP.2.2.2.2.2.2.1
  unfold BayesRule at hBN; simp only [re38TM] at hBN; linear_combination hBN

/-- **Review Exercise 38(iv)** (Tirole, p. 470), the case `α ≤ 1/2`. In every PBE the weak
incumbent preys for sure in period 1, so predation reveals nothing (posterior `1 − α`, the prior),
the first entrant stays out, and with no entry in period 1 the entrant does not learn the type;
for `α < 1/2` the second entrant also stays out. -/
theorem review_exercise_38_iv_le {α : ℝ} (h0 : 0 < α) (hα : α ≤ 1 / 2) {P : TMProfile}
    (hP : (re38TM α).IsTMPBE P) :
    P.σ1 = 1 ∧ P.e1 = 0 ∧ P.μ (some true) = 1 - α ∧ P.μ none = 1 - α ∧
      (α < 1 / 2 → P.e2 none = 0) := by
  have h1 : α < 1 := by linarith
  have hG := re38TM_hyp h0 h1
  have hσ2 := fun h => TwoMarket.claim_9_6_a_market2 hG hP h
  obtain ⟨hE1, hS1, hE2, _, hBT, _, _, _⟩ := id hP
  have hσ : P.σ1 = 1 := by
    rcases eq_or_lt_of_le hS1.2.1 with e | e
    · exact e
    · have := (re38_interior h0 h1 hP e).1
      nlinarith
  have hμT : P.μ (some true) = 1 - α := by
    unfold BayesRule at hBT; simp only [re38TM] at hBT; rw [hσ] at hBT; linear_combination hBT
  have hent1 : (re38TM α).ent1Profit P = -1 := by
    simp only [TwoMarket.ent1Profit, re38TM, hσ]; ring
  have he1 : P.e1 = 0 := by
    rcases eq_or_lt_of_le hE1.1 with e | e
    · exact e.symm
    · have := hE1.2.2.1 e; rw [hent1] at this; linarith
  refine ⟨hσ, he1, hμT, re38_none hP, fun hlt => ?_⟩
  have hent : (re38TM α).ent2Profit P none = 2 * α - 1 := by
    simp only [TwoMarket.ent2Profit, re38TM, hσ2, re38_none hP]; ring
  rcases eq_or_lt_of_le (hE2 none).1 with e | e
  · exact e.symm
  · have := (hE2 none).2.2.1 e; rw [hent] at this; linarith

/-- **Review Exercise 38(iv)** (Tirole, p. 470), the case `α > 1/2`. In every PBE the weak
incumbent preys in period 1 with probability `σ₁ = (1 − α)/α ∈ (0, 1)`; after predation the
entrant's posterior is `1/2` (partial learning) and it enters with probability `1/2`; after
acquiescence it learns that the incumbent is weak and enters. With no entry in period 1 the
second entrant enters for sure. The first entrant's expected profit is `4α − 3`, so it stays out
for `α < 3/4` and enters for `α > 3/4` (a further threshold). -/
theorem review_exercise_38_iv_gt {α : ℝ} (hα : 1 / 2 < α) (h1 : α < 1) {P : TMProfile}
    (hP : (re38TM α).IsTMPBE P) :
    P.σ1 = (1 - α) / α ∧ P.μ (some true) = 1 / 2 ∧ P.e2 (some true) = 1 / 2 ∧
      P.μ (some false) = 0 ∧ P.e2 (some false) = 1 ∧ P.μ none = 1 - α ∧ P.e2 none = 1 ∧
      (re38TM α).ent1Profit P = 4 * α - 3 ∧ (α < 3 / 4 → P.e1 = 0) ∧ (3 / 4 < α → P.e1 = 1) := by
  have h0 : 0 < α := by linarith
  have hG := re38TM_hyp h0 h1
  have hσ2 := fun h => TwoMarket.claim_9_6_a_market2 hG hP h
  have hpos := review_exercise_38_iii h0 h1 hP
  obtain ⟨hE1, hS1, hE2, _, hBT, _, _, _⟩ := id hP
  have hσ : P.σ1 < 1 := by
    rcases eq_or_lt_of_le hS1.2.1 with e | e
    · exfalso
      have hμT : P.μ (some true) = 1 - α := by
        unfold BayesRule at hBT; simp only [re38TM] at hBT; rw [e] at hBT
        linear_combination hBT
      have hent : (re38TM α).ent2Profit P (some true) = 2 * α - 1 := by
        simp only [TwoMarket.ent2Profit, re38TM, hσ2, hμT]; ring
      have he2 : P.e2 (some true) = 1 := by
        rcases eq_or_lt_of_le (hE2 (some true)).2.1 with e' | e'
        · exact e'
        · have := (hE2 (some true)).2.2.2 e'; rw [hent] at this; linarith
      have hwT : (re38TM α).weak2 P (some true) = 2 := by
        simp only [TwoMarket.weak2, re38TM, hσ2, he2]; ring
      have hwF : 2 ≤ (re38TM α).weak2 P (some false) := by
        have := (hE2 (some false)).2.1
        simp only [TwoMarket.weak2, re38TM, hσ2]; nlinarith
      have a1 := hS1.2.2.1 hpos
      rw [hwT] at a1
      simp only [re38TM] at a1 hwF
      linarith
    · exact e
  obtain ⟨hk, hμT, he2T, hμF, he2F⟩ := re38_interior h0 h1 hP hσ
  have hσv : P.σ1 = (1 - α) / α := by rw [eq_div_iff h0.ne']; linarith
  have hN := re38_none hP
  have hentN : (re38TM α).ent2Profit P none = 2 * α - 1 := by
    simp only [TwoMarket.ent2Profit, re38TM, hσ2, hN]; ring
  have he2N : P.e2 none = 1 := by
    rcases eq_or_lt_of_le (hE2 none).2.1 with e' | e'
    · exact e'
    · have := (hE2 none).2.2.2 e'; rw [hentN] at this; linarith
  have hent1 : (re38TM α).ent1Profit P = 4 * α - 3 := by
    simp only [TwoMarket.ent1Profit, re38TM]; linear_combination (-2) * hk
  refine ⟨hσv, hμT, he2T, hμF, he2F, hN, he2N, hent1, fun hlt => ?_, fun hgt => ?_⟩
  · rcases eq_or_lt_of_le hE1.1 with e | e
    · exact e.symm
    · have := hE1.2.2.1 e; rw [hent1] at this; linarith
  · rcases eq_or_lt_of_le hE1.2.1 with e | e
    · exact e
    · have := hE1.2.2.2 e; rw [hent1] at this; linarith

/-- **Review Exercise 38(iv)** (Tirole, p. 470): a PBE exists for every `0 < α < 1` (Chapter 9's
`claim_9_6_a_exists`), so the characterisations above describe the equilibrium. -/
theorem review_exercise_38_iv_exists {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ∃ P, (re38TM α).IsTMPBE P :=
  (TwoMarket.claim_9_6_a_exists (re38TM_hyp h0 h1) (by norm_num [re38TM])).imp fun _ h => h.1

end TIO.InformationStrategicBehavior

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Review Exercise 35(ii): pooling, hybrid equilibria and the intuitive criterion

Tirole, Review Exercise 35(ii), p. 470: "If you are courageous, solve for the dynamic
equilibrium." The separating equilibria are characterised in `ReviewExercises`
(`IsRE35SepPBE`). This module treats the whole symmetric equilibrium set.

* **Second period with arbitrary beliefs.** After first-period prices with posterior
  probabilities `μ₁`, `μ₂` of low cost, the continuation equilibrium exists and is unique and
  only depends on the believed mean costs (`review_exercise_35_ii_stage2_beliefs`); a firm's
  second-period payoff is `re35G`.
* **Symmetric perfect Bayesian equilibria with finitely supported mixed first-period strategies**
  (`IsRE35MixPBE`). The rival's continuation enters a firm's incentives only through the prior
  mean, because posterior means average to the prior (`re35MixPay_eq`): every equilibrium is an
  equilibrium of the reduced signalling problem with payoff `re35R` (`isRE35MixPBE_iff`).
* **(a) Pooling.** A pooling price `p` is an equilibrium price for some beliefs iff it is one for
  the most pessimistic beliefs (low cost after every deviation) iff
  `b (p − BR_t(p))² ≤ δ (G_t(c̄) − G_t(c_L))` for both types (`review_exercise_35_ii_pool_iff`);
  pooling equilibria exist iff `b(c_H − c_L) ≤ √(4bδΔ_L) + √(4bδΔ_H)`
  (`review_exercise_35_ii_pool_exists_iff`); instances of existence and nonexistence
  (`review_exercise_35_ii_pool_instance`, `review_exercise_35_ii_no_pool_instance`).
* **(b) Hybrid equilibria.** Support structure: the difference of the two types' payoffs is
  affine (`re35R_diff`), so every price of the low type has a weakly lower index `re35Psi` than
  every price of the high type and all shared prices have the same index
  (`review_exercise_35_ii_sorting`, `review_exercise_35_ii_shared_psi`); a price played only by
  the low type is its one-period best response (`review_exercise_35_ii_low_only`); the prices
  played only by the high type are symmetric about its one-period best response
  (`review_exercise_35_ii_high_only`); a shared price has an interior posterior
  (`re35Mix_shared_mu`). A semi-separating equilibrium exists
  (`review_exercise_35_ii_hybrid_instance`).
* **(c) Selection.** The Cho-Kreps intuitive criterion for this game (`RE35Intuitive`). Every
  equilibrium with a shared price that passes it satisfies `Y(c) ≤ 2x + κ(c)`
  (`review_exercise_35_ii_shared_intuitive`); for pooling this is an iff
  (`review_exercise_35_ii_pool_intuitive_iff`). Single crossing fails globally in this model
  (being taken for high cost is worth more to the LOW type, whose margin is larger); under the
  parameter condition `RE35SC` (implied by `re35SC_of`) the least-cost separating equilibrium
  `re35LCL`, `re35LCH` is the unique outcome passing the criterion
  (`review_exercise_35_ii_intuitive`; among separating outcomes no condition is needed,
  `review_exercise_35_ii_intuitive_sep`), and it does pass it whenever it is an equilibrium
  (`review_exercise_35_ii_least_cost`; it is an `IsRE35SepPBE`,
  `review_exercise_35_ii_least_cost_sep`). Instances: the criterion selects the least-cost
  outcome (`review_exercise_35_ii_intuitive_instance`); without `RE35SC` uniqueness fails, a
  pooling equilibrium and the least-cost separating equilibrium both pass the criterion
  (`review_exercise_35_ii_intuitive_counter`).
-/

namespace TIO.InformationStrategicBehavior

open TIO.ShortRunPriceCompetition Finset

variable {a b d cL cH δ : ℝ}

/-! ### The second period with arbitrary beliefs -/

/-- The margin term `a + d P₂(c̄, c') − b c` of a firm with cost `c` that the rival believes has
mean cost `c'`, the rival's own believed mean cost being the prior mean `c̄ = (c_L + c_H)/2`. -/
noncomputable def re35X (a b d cL cH c' c : ℝ) : ℝ :=
  a + d * re35P2 a b d ((cL + cH) / 2) c' - b * c

/-- The slope `e = d² b/(4b² − d²)` of the margin `re35X` in the believed cost. -/
noncomputable def re35E (b d : ℝ) : ℝ := d ^ 2 * b / (4 * b ^ 2 - d ^ 2)

/-- The expected second-period profit of a firm with cost `c` whose rival believes it has mean
cost `ci`, when it believes the rival has mean cost `cj`: the rival's expected price is the
complete-information price `P₂(cj, ci)` and the firm best-responds to it. -/
noncomputable def re35G (a b d c ci cj : ℝ) : ℝ :=
  saiProfit a b d c (saiBR a b d c (re35P2 a b d cj ci)) (re35P2 a b d cj ci)

/-- `re35G` in closed form: the squared margin over `4b`. -/
theorem re35G_eq (hb : 0 < b) (c ci cj : ℝ) :
    re35G a b d c ci cj = (a + d * re35P2 a b d cj ci - b * c) ^ 2 / (4 * b) :=
  saiProfit_saiBR hb _

/-- The margin is affine in the believed cost with slope `re35E`. -/
theorem re35X_sub (hd : d ^ 2 < 4 * b ^ 2) (c₁ c₂ c : ℝ) :
    re35X a b d cL cH c₂ c - re35X a b d cL cH c₁ c = re35E b d * (c₂ - c₁) := by
  have hden : 4 * b ^ 2 - d ^ 2 ≠ 0 := by linarith
  unfold re35X re35E re35P2
  field_simp
  ring

/-- `0 ≤ re35E`. -/
theorem re35E_nonneg (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) : 0 ≤ re35E b d :=
  div_nonneg (mul_nonneg (sq_nonneg d) hb.le) (by linarith)

/-- `0 < re35E` when `d ≠ 0`. -/
theorem re35E_pos (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hd0 : d ≠ 0) : 0 < re35E b d :=
  div_pos (mul_pos (by positivity) hb) (by linarith)

/-- **Review Exercise 35(ii)** (Tirole, p. 470), the second period after ANY first-period
beliefs. Firm 2 believes firm 1 has low cost with probability `μ₁`, firm 1 believes firm 2 has
low cost with probability `μ₂` (any numbers; in an equilibrium they are posteriors). The
second-period prices `σ₁ σ₂ : Bool → ℝ` (by own type) form a Bayesian equilibrium of the
subgame (every type best-responds to the expected price of the rival, which is what its expected
profit depends on) iff each type `t` charges `(a + d P + b c_t)/(2b)` with `P` the
complete-information price of a rival with the rival's believed mean cost against a firm with
the firm's believed mean cost: the continuation equilibrium exists, is unique and depends on the
beliefs only through the believed mean costs `saiExpCost μᵢ c_L c_H`. -/
theorem review_exercise_35_ii_stage2_beliefs (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2)
    (μ₁ μ₂ : ℝ) (σ₁ σ₂ : Bool → ℝ) :
    (∀ t, IsBestResp (saiProfit a b d (saiCost cL cH t)) (μ₂ * σ₂ true + (1 - μ₂) * σ₂ false)
          (σ₁ t) ∧
        IsBestResp (saiProfit a b d (saiCost cL cH t)) (μ₁ * σ₁ true + (1 - μ₁) * σ₁ false)
          (σ₂ t)) ↔
      ∀ t, σ₁ t = saiBR a b d (saiCost cL cH t)
          (re35P2 a b d (saiExpCost μ₂ cL cH) (saiExpCost μ₁ cL cH)) ∧
        σ₂ t = saiBR a b d (saiCost cL cH t)
          (re35P2 a b d (saiExpCost μ₁ cL cH) (saiExpCost μ₂ cL cH)) := by
  have hden : 4 * b ^ 2 - d ^ 2 ≠ 0 := by linarith
  have hb2 : (2 * b) ≠ 0 := by positivity
  simp only [eq_9_1 hb]
  constructor
  · intro h
    set y := μ₂ * σ₂ true + (1 - μ₂) * σ₂ false with hy
    set x := μ₁ * σ₁ true + (1 - μ₁) * σ₁ false with hx
    have ex : x = saiBR a b d (saiExpCost μ₁ cL cH) y := by
      rw [hx, (h true).1, (h false).1]
      simp only [saiBR, saiCost, saiExpCost, ↓reduceIte, Bool.false_eq_true]
      field_simp
      ring
    have ey : y = saiBR a b d (saiExpCost μ₂ cL cH) x := by
      rw [hy, (h true).2, (h false).2]
      simp only [saiBR, saiCost, saiExpCost, ↓reduceIte, Bool.false_eq_true]
      field_simp
      ring
    have ey' : y = re35P2 a b d (saiExpCost μ₂ cL cH) (saiExpCost μ₁ cL cH) := by
      rw [ex] at ey
      unfold saiBR at ey
      unfold re35P2
      rw [eq_div_iff hden]
      field_simp at ey
      linear_combination ey
    have ex' : x = re35P2 a b d (saiExpCost μ₁ cL cH) (saiExpCost μ₂ cL cH) := by
      rw [ex, ey', ← re35P2_fix hb hd]
    exact fun t => ⟨by rw [(h t).1, ey'], by rw [(h t).2, ex']⟩
  · intro h t
    have ey : μ₂ * σ₂ true + (1 - μ₂) * σ₂ false =
        re35P2 a b d (saiExpCost μ₂ cL cH) (saiExpCost μ₁ cL cH) := by
      rw [(h true).2, (h false).2, re35P2_fix hb hd (saiExpCost μ₂ cL cH)]
      simp only [saiBR, saiCost, saiExpCost, ↓reduceIte, Bool.false_eq_true]
      field_simp
      ring
    have ex : μ₁ * σ₁ true + (1 - μ₁) * σ₁ false =
        re35P2 a b d (saiExpCost μ₁ cL cH) (saiExpCost μ₂ cL cH) := by
      rw [(h true).1, (h false).1, re35P2_fix hb hd (saiExpCost μ₁ cL cH)]
      simp only [saiBR, saiCost, saiExpCost, ↓reduceIte, Bool.false_eq_true]
      field_simp
      ring
    exact ⟨by rw [ey]; exact (h t).1, by rw [ex]; exact (h t).2⟩

/-- In the continuation equilibrium of `review_exercise_35_ii_stage2_beliefs`, firm 1 of type `t`
earns `re35G` (its expected profit is linear in the rival's price). -/
theorem review_exercise_35_ii_stage2_payoff (μ₁ μ₂ : ℝ) (σ₂ : Bool → ℝ) (t : Bool)
    (h2 : μ₂ * σ₂ true + (1 - μ₂) * σ₂ false =
      re35P2 a b d (saiExpCost μ₂ cL cH) (saiExpCost μ₁ cL cH)) :
    μ₂ * saiProfit a b d (saiCost cL cH t) (saiBR a b d (saiCost cL cH t)
        (re35P2 a b d (saiExpCost μ₂ cL cH) (saiExpCost μ₁ cL cH))) (σ₂ true) +
      (1 - μ₂) * saiProfit a b d (saiCost cL cH t) (saiBR a b d (saiCost cL cH t)
        (re35P2 a b d (saiExpCost μ₂ cL cH) (saiExpCost μ₁ cL cH))) (σ₂ false) =
      re35G a b d (saiCost cL cH t) (saiExpCost μ₁ cL cH) (saiExpCost μ₂ cL cH) := by
  unfold re35G
  rw [← h2]
  unfold saiProfit
  ring

/-! ### The reduced first-period problem -/

/-- The reduced payoff of type `t` (`true` = low cost) that charges `q` in period 1 when the
rival's mean first-period price is `m` and the rival then believes its mean cost is `c'`:
first-period profit plus `δ` times the second-period profit against a rival believed to have the
prior mean cost. -/
noncomputable def re35R (a b d cL cH δ m : ℝ) (t : Bool) (q c' : ℝ) : ℝ :=
  saiProfit a b d (saiCost cL cH t) q m + δ * re35G a b d (saiCost cL cH t) c' ((cL + cH) / 2)

/-- Completing the square in `re35R`. -/
theorem re35R_sq (hb : 0 < b) (m : ℝ) (t : Bool) (q c' : ℝ) :
    re35R a b d cL cH δ m t q c' = (a + d * m - b * saiCost cL cH t) ^ 2 / (4 * b) -
      b * (q - saiBR a b d (saiCost cL cH t) m) ^ 2 +
      δ * (re35X a b d cL cH c' (saiCost cL cH t) ^ 2 / (4 * b)) := by
  unfold re35R
  rw [saiProfit_eq_sub_sq hb.ne', saiProfit_saiBR hb, re35G_eq hb]
  rfl

/-- The low type's margin exceeds the high type's by `b (c_H − c_L)`. -/
theorem re35X_true_false (c' : ℝ) :
    re35X a b d cL cH c' cL = re35X a b d cL cH c' cH + b * (cH - cL) := by
  unfold re35X; ring

/-- Margins are nonnegative for all believed costs in `[c_L, c_H]` and both types when the high
type's margin is nonnegative when it is believed to have low cost. -/
theorem re35X_nonneg (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL ≤ cH)
    (hm : 0 ≤ re35X a b d cL cH cL cH) {c' : ℝ} (hc' : cL ≤ c') (t : Bool) :
    0 ≤ re35X a b d cL cH c' (saiCost cL cH t) := by
  have h1 := re35X_sub (cL := cL) (cH := cH) (a := a) hd cL c' cH
  have h2 := re35E_nonneg hb hd
  have h3 := mul_nonneg h2 (sub_nonneg.2 hc')
  cases t
  · simp only [saiCost, Bool.false_eq_true, ↓reduceIte]; linarith
  · simp only [saiCost, ↓reduceIte]
    rw [re35X_true_false]
    nlinarith

/-- Being believed to have a higher cost is (weakly) good for every type: `re35R` is monotone in
the believed cost on `[c_L, c_H]` (for either sign of `d`, the effect is a multiple of `d²`). -/
theorem re35R_mono (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL ≤ cH) (hδ : 0 ≤ δ)
    (hm : 0 ≤ re35X a b d cL cH cL cH) (m : ℝ) (t : Bool) (q : ℝ) {c₁ c₂ : ℝ}
    (h1 : cL ≤ c₁) (h12 : c₁ ≤ c₂) :
    re35R a b d cL cH δ m t q c₁ ≤ re35R a b d cL cH δ m t q c₂ := by
  rw [re35R_sq hb, re35R_sq hb]
  have hX := re35X_nonneg hb hd hc hm h1 t
  have hs := re35X_sub (cL := cL) (cH := cH) (a := a) hd c₁ c₂ (saiCost cL cH t)
  have he := mul_nonneg (re35E_nonneg hb hd) (sub_nonneg.2 h12)
  have hsq : re35X a b d cL cH c₁ (saiCost cL cH t) ^ 2 ≤
      re35X a b d cL cH c₂ (saiCost cL cH t) ^ 2 := by nlinarith
  have h4b : 0 < 4 * b := by linarith
  have := div_le_div_of_nonneg_right hsq h4b.le
  have := mul_le_mul_of_nonneg_left this hδ
  linarith

/-- The believed cost lies in `[c_L, c_H]`. -/
theorem re35ExpCost_mem (hc : cL ≤ cH) {ν : ℝ} (h0 : 0 ≤ ν) (h1 : ν ≤ 1) :
    cL ≤ saiExpCost ν cL cH ∧ saiExpCost ν cL cH ≤ cH := by
  unfold saiExpCost; constructor <;> nlinarith

/-- The index `ψ(q, c') = b q − a − d m − δ (X_L(c') + X_H(c'))/4`, which the high type values
relatively more than the low type (`re35R_diff`). It increases in the price and decreases in the
believed cost. -/
noncomputable def re35Psi (a b d cL cH δ m q c' : ℝ) : ℝ :=
  b * q - a - d * m - δ * (re35X a b d cL cH c' cL + re35X a b d cL cH c' cH) / 4

/-- The difference of the two types' reduced payoffs is `(c_H − c_L) ψ`: affine in the price and
in the believed cost. -/
theorem re35R_diff (hb : 0 < b) (m q c' : ℝ) :
    re35R a b d cL cH δ m false q c' - re35R a b d cL cH δ m true q c' =
      (cH - cL) * re35Psi a b d cL cH δ m q c' := by
  unfold re35R re35Psi
  rw [re35G_eq hb, re35G_eq hb]
  have hb4 : (4 * b) ≠ 0 := by positivity
  simp only [saiCost, saiProfit, Bool.false_eq_true, ↓reduceIte, re35X]
  field_simp
  ring

/-- `re35G` against a rival believed to have the prior mean cost, as a squared margin. -/
theorem re35G_eq_X (hb : 0 < b) (c c' : ℝ) :
    re35G a b d c c' ((cL + cH) / 2) = re35X a b d cL cH c' c ^ 2 / (4 * b) :=
  re35G_eq hb _ _ _

/-- The second-period payoff increases with the believed cost on `[c_L, c_H]`. -/
theorem re35G_mono (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL ≤ cH)
    (hm : 0 ≤ re35X a b d cL cH cL cH) (t : Bool) {c₁ c₂ : ℝ} (h1 : cL ≤ c₁) (h12 : c₁ ≤ c₂) :
    re35G a b d (saiCost cL cH t) c₁ ((cL + cH) / 2) ≤
      re35G a b d (saiCost cL cH t) c₂ ((cL + cH) / 2) := by
  rw [re35G_eq_X hb, re35G_eq_X hb]
  have hX := re35X_nonneg hb hd hc hm h1 t
  have hs := re35X_sub (cL := cL) (cH := cH) (a := a) hd c₁ c₂ (saiCost cL cH t)
  have he := mul_nonneg (re35E_nonneg hb hd) (sub_nonneg.2 h12)
  have hsq : re35X a b d cL cH c₁ (saiCost cL cH t) ^ 2 ≤
      re35X a b d cL cH c₂ (saiCost cL cH t) ^ 2 := by nlinarith
  exact div_le_div_of_nonneg_right hsq (by linarith)

/-- Completing the square in `re35R`, keeping the second-period payoff `re35G`. -/
theorem re35R_sq' (hb : 0 < b) (m : ℝ) (t : Bool) (q c' : ℝ) :
    re35R a b d cL cH δ m t q c' = (a + d * m - b * saiCost cL cH t) ^ 2 / (4 * b) -
      b * (q - saiBR a b d (saiCost cL cH t) m) ^ 2 +
      δ * re35G a b d (saiCost cL cH t) c' ((cL + cH) / 2) := by
  unfold re35R
  rw [saiProfit_eq_sub_sq hb.ne', saiProfit_saiBR hb]

/-- The one-period best response maximises the reduced payoff at a given belief. -/
theorem re35R_le_BR (hb : 0 < b) (m : ℝ) (t : Bool) (q c' : ℝ) :
    re35R a b d cL cH δ m t q c' ≤
      re35R a b d cL cH δ m t (saiBR a b d (saiCost cL cH t) m) c' := by
  rw [re35R_sq' hb, re35R_sq' hb]
  nlinarith [sq_nonneg (q - saiBR a b d (saiCost cL cH t) m)]

/-- Belief "low cost for sure". -/
theorem re35ExpCost_one : saiExpCost 1 cL cH = cL := by unfold saiExpCost; ring

/-- Belief "high cost for sure". -/
theorem re35ExpCost_zero : saiExpCost 0 cL cH = cH := by unfold saiExpCost; ring

/-- The prior belief. -/
theorem re35ExpCost_half : saiExpCost (1 / 2) cL cH = (cL + cH) / 2 := by unfold saiExpCost; ring

/-- The two types' one-period best responses differ by `(c_H − c_L)/2`. -/
theorem re35BR_sub (hb : 0 < b) (m : ℝ) :
    saiBR a b d cH m = saiBR a b d cL m + (cH - cL) / 2 := by
  unfold saiBR; field_simp; ring

/-! ### Symmetric perfect Bayesian equilibria with mixed first-period strategies -/

/-- A symmetric first-period profile with finite support `S`: type `t` (`true` = low cost)
charges `p` with probability `σ t p`, and after the first-period price `p` the rival believes
the firm has low cost with probability `μ p`. Consistency: probabilities, beliefs in `[0, 1]`,
and Bayes' rule at every price of `S` (`μ p (σ L p + σ H p) = σ L p`, the prior being `1/2`). -/
def RE35MixProfile (S : Finset ℝ) (σ : Bool → ℝ → ℝ) (μ : ℝ → ℝ) : Prop :=
  (∀ t p, 0 ≤ σ t p) ∧ (∀ t, ∑ p ∈ S, σ t p = 1) ∧ (∀ p, 0 ≤ μ p ∧ μ p ≤ 1) ∧
    ∀ p ∈ S, μ p * (σ true p + σ false p) = σ true p

/-- The rival's expected first-period price (each type with probability `1/2`). -/
noncomputable def re35MixMean (S : Finset ℝ) (σ : Bool → ℝ → ℝ) : ℝ :=
  (∑ p ∈ S, σ true p * p + ∑ p ∈ S, σ false p * p) / 2

/-- The expected second-period payoff of a firm with cost `c` whose rival believes its mean cost
is `ci`, the rival's own first-period price (and so the firm's posterior about it) being drawn
from the profile: `re35G` averaged over the rival's type and price. -/
noncomputable def re35MixCont (a b d cL cH : ℝ) (S : Finset ℝ) (σ : Bool → ℝ → ℝ)
    (μ : ℝ → ℝ) (c ci : ℝ) : ℝ :=
  (∑ p ∈ S, σ true p * re35G a b d c ci (saiExpCost (μ p) cL cH) +
    ∑ p ∈ S, σ false p * re35G a b d c ci (saiExpCost (μ p) cL cH)) / 2

/-- The variance of the posterior mean cost of the rival under the profile. -/
noncomputable def re35MixVar (cL cH : ℝ) (S : Finset ℝ) (σ : Bool → ℝ → ℝ) (μ : ℝ → ℝ) : ℝ :=
  (∑ p ∈ S, σ true p * (saiExpCost (μ p) cL cH - (cL + cH) / 2) ^ 2 +
    ∑ p ∈ S, σ false p * (saiExpCost (μ p) cL cH - (cL + cH) / 2) ^ 2) / 2

/-- The two-period payoff of type `t` charging `q` in period 1 when the rival then holds the
belief `ν` (probability of low cost) about it: first-period expected profit against the rival's
profile plus `δ` times the expected continuation payoff (the continuation equilibrium of
`review_exercise_35_ii_stage2_beliefs`). -/
noncomputable def re35MixPay (a b d cL cH δ : ℝ) (S : Finset ℝ) (σ : Bool → ℝ → ℝ)
    (μ : ℝ → ℝ) (t : Bool) (q ν : ℝ) : ℝ :=
  saiProfit a b d (saiCost cL cH t) q (re35MixMean S σ) +
    δ * re35MixCont a b d cL cH S σ μ (saiCost cL cH t) (saiExpCost ν cL cH)

/-- **Review Exercise 35(ii)** (Tirole, p. 470), the dynamic game: a symmetric perfect Bayesian
equilibrium with finitely supported (possibly mixed) first-period strategies. The profile is
consistent (`RE35MixProfile`), the continuation equilibrium of
`review_exercise_35_ii_stage2_beliefs` is played after every pair of first-period prices, and no
type gains by deviating from a price it plays with positive probability to any price `q`
(evaluated at the belief `μ q`). Pure separating, pure pooling and hybrid equilibria are special
cases. -/
def IsRE35MixPBE (a b d cL cH δ : ℝ) (S : Finset ℝ) (σ : Bool → ℝ → ℝ) (μ : ℝ → ℝ) : Prop :=
  RE35MixProfile S σ μ ∧ ∀ t, ∀ p ∈ S, 0 < σ t p → ∀ q,
    re35MixPay a b d cL cH δ S σ μ t q (μ q) ≤ re35MixPay a b d cL cH δ S σ μ t p (μ p)

/-- Posterior means average to the prior mean (from Bayes' rule). -/
theorem re35Mix_martingale {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (h : RE35MixProfile S σ μ) :
    ∑ p ∈ S, σ true p * (saiExpCost (μ p) cL cH - (cL + cH) / 2) +
      ∑ p ∈ S, σ false p * (saiExpCost (μ p) cL cH - (cL + cH) / 2) = 0 := by
  rw [← Finset.sum_add_distrib]
  have e : ∀ p ∈ S, σ true p * (saiExpCost (μ p) cL cH - (cL + cH) / 2) +
      σ false p * (saiExpCost (μ p) cL cH - (cL + cH) / 2) =
      σ true p * cL + σ false p * cH - (σ true p + σ false p) * ((cL + cH) / 2) := by
    intro p hp
    have hB := h.2.2.2 p hp
    unfold saiExpCost
    linear_combination (cL - cH) * hB
  rw [Finset.sum_congr rfl e]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, h.2.1 true,
    h.2.1 false]
  ring

/-- `re35G` is quadratic in the rival's believed cost. -/
theorem re35G_expand (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (c ci cj c₀ : ℝ) :
    re35G a b d c ci cj = re35G a b d c ci c₀ +
      2 * (a + d * re35P2 a b d c₀ ci - b * c) * (2 * b ^ 2 * d / (4 * b ^ 2 - d ^ 2)) /
        (4 * b) * (cj - c₀) +
      (2 * b ^ 2 * d / (4 * b ^ 2 - d ^ 2)) ^ 2 / (4 * b) * (cj - c₀) ^ 2 := by
  obtain ⟨D, hD⟩ : ∃ D, D = 4 * b ^ 2 - d ^ 2 := ⟨_, rfl⟩
  have hD0 : D ≠ 0 := by rw [hD]; linarith
  rw [re35G_eq hb, re35G_eq hb]
  unfold re35P2
  rw [← hD]
  field_simp
  ring

/-- The continuation payoff is the payoff against a rival believed to have the prior mean cost,
plus a term proportional to the variance of the rival's posterior mean that does not depend on
the firm's own type or reputation. -/
theorem re35MixCont_eq (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) {S : Finset ℝ}
    {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ} (h : RE35MixProfile S σ μ) (c ci : ℝ) :
    re35MixCont a b d cL cH S σ μ c ci = re35G a b d c ci ((cL + cH) / 2) +
      (2 * b ^ 2 * d / (4 * b ^ 2 - d ^ 2)) ^ 2 / (4 * b) * re35MixVar cL cH S σ μ := by
  set k₁ := 2 * (a + d * re35P2 a b d ((cL + cH) / 2) ci - b * c) *
    (2 * b ^ 2 * d / (4 * b ^ 2 - d ^ 2)) / (4 * b)
  set k₂ := (2 * b ^ 2 * d / (4 * b ^ 2 - d ^ 2)) ^ 2 / (4 * b)
  have e : ∀ t p, σ t p * re35G a b d c ci (saiExpCost (μ p) cL cH) =
      re35G a b d c ci ((cL + cH) / 2) * σ t p +
        k₁ * (σ t p * (saiExpCost (μ p) cL cH - (cL + cH) / 2)) +
        k₂ * (σ t p * (saiExpCost (μ p) cL cH - (cL + cH) / 2) ^ 2) := by
    intro t p
    rw [re35G_expand hb hd c ci _ ((cL + cH) / 2)]
    ring
  unfold re35MixCont re35MixVar
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, h.2.1 true, h.2.1 false]
  have hm := re35Mix_martingale (cL := cL) (cH := cH) h
  linear_combination k₁ / 2 * hm

/-- **Reduction.** The two-period payoff of `IsRE35MixPBE` is the reduced payoff `re35R` at the
rival's mean price, plus a constant (the same for both types and all prices and beliefs). -/
theorem re35MixPay_eq (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) {S : Finset ℝ}
    {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ} (h : RE35MixProfile S σ μ) (t : Bool) (q ν : ℝ) :
    re35MixPay a b d cL cH δ S σ μ t q ν =
      re35R a b d cL cH δ (re35MixMean S σ) t q (saiExpCost ν cL cH) +
        δ * ((2 * b ^ 2 * d / (4 * b ^ 2 - d ^ 2)) ^ 2 / (4 * b) * re35MixVar cL cH S σ μ) := by
  unfold re35MixPay re35R
  rw [re35MixCont_eq hb hd h]
  ring

/-- **Review Exercise 35(ii)**, reduction: a profile is a symmetric PBE iff it is consistent and
no type gains in the reduced signalling problem `re35R` (rival's mean price `m`, reputation =
believed mean cost). -/
theorem isRE35MixPBE_iff (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (S : Finset ℝ)
    (σ : Bool → ℝ → ℝ) (μ : ℝ → ℝ) :
    IsRE35MixPBE a b d cL cH δ S σ μ ↔ RE35MixProfile S σ μ ∧ ∀ t, ∀ p ∈ S, 0 < σ t p → ∀ q,
      re35R a b d cL cH δ (re35MixMean S σ) t q (saiExpCost (μ q) cL cH) ≤
        re35R a b d cL cH δ (re35MixMean S σ) t p (saiExpCost (μ p) cL cH) := by
  constructor
  · rintro ⟨h, hIC⟩
    refine ⟨h, fun t p hp hσ q => ?_⟩
    have := hIC t p hp hσ q
    rw [re35MixPay_eq hb hd h, re35MixPay_eq hb hd h] at this
    linarith
  · rintro ⟨h, hIC⟩
    refine ⟨h, fun t p hp hσ q => ?_⟩
    rw [re35MixPay_eq hb hd h, re35MixPay_eq hb hd h]
    linarith [hIC t p hp hσ q]

/-! ### (b) The support structure of equilibria -/

/-- A price played only by the low type reveals it (`μ = 1`). -/
theorem re35Mix_low_only_mu {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (h : RE35MixProfile S σ μ) {p : ℝ} (hp : p ∈ S) (hL : 0 < σ true p) (hH : σ false p = 0) :
    μ p = 1 := by
  have hB := h.2.2.2 p hp
  rw [hH, add_zero] at hB
  have : (μ p - 1) * σ true p = 0 := by linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · linarith
  · exact absurd h1 hL.ne'

/-- A price played only by the high type reveals it (`μ = 0`). -/
theorem re35Mix_high_only_mu {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (h : RE35MixProfile S σ μ) {p : ℝ} (hp : p ∈ S) (hL : σ true p = 0) (hH : 0 < σ false p) :
    μ p = 0 := by
  have hB := h.2.2.2 p hp
  rw [hL, zero_add] at hB
  rcases mul_eq_zero.1 hB with h1 | h1
  · exact h1
  · exact absurd h1 hH.ne'

/-- A price played by both types has an interior posterior, `0 < μ < 1`. -/
theorem re35Mix_shared_mu {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (h : RE35MixProfile S σ μ) {p : ℝ} (hp : p ∈ S) (hL : 0 < σ true p) (hH : 0 < σ false p) :
    0 < μ p ∧ μ p < 1 := by
  have hB := h.2.2.2 p hp
  constructor
  · by_contra hc
    push Not at hc
    nlinarith
  · by_contra hc
    push Not at hc
    nlinarith

/-- In an equilibrium every type is indifferent among the prices it plays. -/
theorem re35Mix_indiff (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) {S : Finset ℝ}
    {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ} (hE : IsRE35MixPBE a b d cL cH δ S σ μ) {t : Bool}
    {p p' : ℝ} (hp : p ∈ S) (hσ : 0 < σ t p) (hp' : p' ∈ S) (hσ' : 0 < σ t p') :
    re35R a b d cL cH δ (re35MixMean S σ) t p (saiExpCost (μ p) cL cH) =
      re35R a b d cL cH δ (re35MixMean S σ) t p' (saiExpCost (μ p') cL cH) := by
  obtain ⟨_, hIC⟩ := (isRE35MixPBE_iff hb hd S σ μ).1 hE
  exact le_antisymm (hIC t p' hp' hσ' p) (hIC t p hp hσ p')

/-- In an equilibrium, a type's distortion at any price it plays is bounded by its reputation
gain over the worst belief: `b (p − BR_t(m))² ≤ δ (G_t(c(p)) − G_t(c_L))`. -/
theorem re35Mix_dev_bound (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL ≤ cH) (hδ : 0 ≤ δ)
    (hm : 0 ≤ re35X a b d cL cH cL cH) {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (hE : IsRE35MixPBE a b d cL cH δ S σ μ) {t : Bool} {p : ℝ} (hp : p ∈ S)
    (hσ : 0 < σ t p) :
    b * (p - saiBR a b d (saiCost cL cH t) (re35MixMean S σ)) ^ 2 ≤
      δ * (re35G a b d (saiCost cL cH t) (saiExpCost (μ p) cL cH) ((cL + cH) / 2) -
        re35G a b d (saiCost cL cH t) cL ((cL + cH) / 2)) := by
  obtain ⟨h, hIC⟩ := (isRE35MixPBE_iff hb hd S σ μ).1 hE
  set m := re35MixMean S σ
  set q := saiBR a b d (saiCost cL cH t) m
  have h1 := hIC t p hp hσ q
  have hq := re35ExpCost_mem hc (h.2.2.1 q).1 (h.2.2.1 q).2
  have h2 := re35R_mono (δ := δ) hb hd hc hδ hm m t q le_rfl hq.1
  rw [re35R_sq' hb, re35R_sq' hb] at h1 h2
  simp only [q, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, sub_zero] at h1 h2
  linarith

/-- **Review Exercise 35(ii)**, support structure (sorting). Since the high type's payoff minus
the low type's is `(c_H − c_L) ψ` (`re35R_diff`), every price the low type plays has a weakly
lower index `ψ(p, c(p))` than every price the high type plays (`c(p)` the believed mean cost
after `p`). -/
theorem review_exercise_35_ii_sorting (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL < cH)
    {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ} (hE : IsRE35MixPBE a b d cL cH δ S σ μ)
    {p p' : ℝ} (hp : p ∈ S) (hL : 0 < σ true p) (hp' : p' ∈ S) (hH : 0 < σ false p') :
    re35Psi a b d cL cH δ (re35MixMean S σ) p (saiExpCost (μ p) cL cH) ≤
      re35Psi a b d cL cH δ (re35MixMean S σ) p' (saiExpCost (μ p') cL cH) := by
  obtain ⟨_, hIC⟩ := (isRE35MixPBE_iff hb hd S σ μ).1 hE
  have h1 := hIC true p hp hL p'
  have h2 := hIC false p' hp' hH p
  have e1 := re35R_diff (δ := δ) (cL := cL) (cH := cH) (a := a) (d := d) hb (re35MixMean S σ) p
    (saiExpCost (μ p) cL cH)
  have e2 := re35R_diff (δ := δ) (cL := cL) (cH := cH) (a := a) (d := d) hb (re35MixMean S σ) p'
    (saiExpCost (μ p') cL cH)
  have : (cH - cL) * re35Psi a b d cL cH δ (re35MixMean S σ) p (saiExpCost (μ p) cL cH) ≤
      (cH - cL) * re35Psi a b d cL cH δ (re35MixMean S σ) p' (saiExpCost (μ p') cL cH) := by
    linarith
  exact le_of_mul_le_mul_left this (by linarith)

/-- **Review Exercise 35(ii)**, support structure: all prices played by both types have the same
index `ψ` (the largest index among the low type's prices and the smallest among the high
type's). -/
theorem review_exercise_35_ii_shared_psi (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL < cH)
    {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ} (hE : IsRE35MixPBE a b d cL cH δ S σ μ)
    {p p' : ℝ} (hp : p ∈ S) (hL : 0 < σ true p) (hH : 0 < σ false p) (hp' : p' ∈ S)
    (hL' : 0 < σ true p') (hH' : 0 < σ false p') :
    re35Psi a b d cL cH δ (re35MixMean S σ) p (saiExpCost (μ p) cL cH) =
      re35Psi a b d cL cH δ (re35MixMean S σ) p' (saiExpCost (μ p') cL cH) :=
  le_antisymm (review_exercise_35_ii_sorting hb hd hc hE hp hL hp' hH')
    (review_exercise_35_ii_sorting hb hd hc hE hp' hL' hp hH)

/-- **Review Exercise 35(ii)**, support structure: a price played only by the low type is its
one-period best response to the rival's mean price (it is revealed, and being revealed as low
cost is the worst reputation, so it does not distort). In particular the low type has at most one
such price. -/
theorem review_exercise_35_ii_low_only (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL ≤ cH)
    (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH) {S : Finset ℝ} {σ : Bool → ℝ → ℝ}
    {μ : ℝ → ℝ} (hE : IsRE35MixPBE a b d cL cH δ S σ μ) {p : ℝ} (hp : p ∈ S)
    (hL : 0 < σ true p) (hH : σ false p = 0) :
    p = saiBR a b d cL (re35MixMean S σ) := by
  have h := re35Mix_dev_bound hb hd hc hδ hm hE hp hL
  rw [re35Mix_low_only_mu hE.1 hp hL hH, re35ExpCost_one] at h
  simp only [saiCost, ↓reduceIte, sub_self, mul_zero] at h
  have : (p - saiBR a b d cL (re35MixMean S σ)) ^ 2 = 0 := by
    nlinarith [sq_nonneg (p - saiBR a b d cL (re35MixMean S σ))]
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith

/-- **Review Exercise 35(ii)**, support structure: the prices played only by the high type are at
the same distance from its one-period best response (so there are at most two of them). -/
theorem review_exercise_35_ii_high_only (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2)
    {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ} (hE : IsRE35MixPBE a b d cL cH δ S σ μ)
    {p p' : ℝ} (hp : p ∈ S) (hL : σ true p = 0) (hH : 0 < σ false p) (hp' : p' ∈ S)
    (hL' : σ true p' = 0) (hH' : 0 < σ false p') :
    (p - saiBR a b d cH (re35MixMean S σ)) ^ 2 = (p' - saiBR a b d cH (re35MixMean S σ)) ^ 2 := by
  have h := re35Mix_indiff hb hd hE hp hH hp' hH'
  rw [re35Mix_high_only_mu hE.1 hp hL hH, re35Mix_high_only_mu hE.1 hp' hL' hH',
    re35R_sq' hb, re35R_sq' hb] at h
  simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at h
  nlinarith

/-- The hybrid strategies: the low type charges `ps` with probability `1 − λ` and `qL` with
probability `λ`; the high type charges `ps`. -/
noncomputable def re35HybSigma (lam qL ps : ℝ) : Bool → ℝ → ℝ := fun t p =>
  if t then (if p = ps then 1 - lam else if p = qL then lam else 0) else (if p = ps then 1 else 0)

/-- The hybrid beliefs: Bayes' rule `(1 − λ)/(2 − λ)` after `ps`, low cost after every other
price. -/
noncomputable def re35HybBel (lam ps : ℝ) : ℝ → ℝ := fun p =>
  if p = ps then (1 - lam) / (2 - lam) else 1

/-- **Review Exercise 35(ii)**, semi-separating equilibria: sufficient conditions. The low type
randomises between its one-period best response `qL` (revealing itself) and the price `ps` of the
high type, at which the posterior is `(1 − λ)/(2 − λ)`. The profile is an equilibrium if `qL` is
the low type's best response to the mean price, the low type is indifferent, and the high type
prefers `ps` (with the pooled reputation) to its best response with the worst reputation. -/
theorem review_exercise_35_ii_hybrid_suff (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2)
    {lam qL ps : ℝ} (hne : qL ≠ ps) (h0 : 0 < lam) (h1 : lam < 1)
    (hq : qL = saiBR a b d cL ((lam * qL + (1 - lam) * ps + ps) / 2))
    (hind : re35R a b d cL cH δ ((lam * qL + (1 - lam) * ps + ps) / 2) true ps
        (saiExpCost ((1 - lam) / (2 - lam)) cL cH) =
      re35R a b d cL cH δ ((lam * qL + (1 - lam) * ps + ps) / 2) true qL cL)
    (hH : re35R a b d cL cH δ ((lam * qL + (1 - lam) * ps + ps) / 2) false
        (saiBR a b d cH ((lam * qL + (1 - lam) * ps + ps) / 2)) cL ≤
      re35R a b d cL cH δ ((lam * qL + (1 - lam) * ps + ps) / 2) false ps
        (saiExpCost ((1 - lam) / (2 - lam)) cL cH)) :
    IsRE35MixPBE a b d cL cH δ {qL, ps} (re35HybSigma lam qL ps) (re35HybBel lam ps) := by
  have h2 : 0 < 2 - lam := by linarith
  have hmean : re35MixMean {qL, ps} (re35HybSigma lam qL ps) =
      (lam * qL + (1 - lam) * ps + ps) / 2 := by
    unfold re35MixMean re35HybSigma
    rw [Finset.sum_pair hne, Finset.sum_pair hne]
    simp only [hne, ↓reduceIte, Bool.false_eq_true]
    ring
  have hprof : RE35MixProfile {qL, ps} (re35HybSigma lam qL ps) (re35HybBel lam ps) := by
    refine ⟨fun t p => ?_, fun t => ?_, fun p => ?_, fun p hp => ?_⟩
    · cases t <;> simp only [re35HybSigma, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;>
        linarith
    · rw [Finset.sum_pair hne]
      cases t <;> simp only [re35HybSigma, hne, ↓reduceIte, Bool.false_eq_true] <;> ring
    · simp only [re35HybBel]
      split_ifs
      · exact ⟨div_nonneg (by linarith) h2.le, (div_le_one h2).2 (by linarith)⟩
      · norm_num
    · rcases Finset.mem_insert.1 hp with rfl | hp
      · simp only [re35HybBel, re35HybSigma, hne, ↓reduceIte, Bool.false_eq_true]
        ring
      · rw [Finset.mem_singleton.1 hp]
        simp only [re35HybBel, re35HybSigma, ↓reduceIte, Bool.false_eq_true]
        field_simp
        ring
  refine (isRE35MixPBE_iff hb hd _ _ _).2 ⟨hprof, ?_⟩
  rw [hmean]
  intro t p hp hσ q
  have hbel : ∀ q, q ≠ ps → saiExpCost (re35HybBel lam ps q) cL cH = cL := by
    intro q hq
    simp only [re35HybBel, hq, ↓reduceIte, re35ExpCost_one]
  cases t
  · -- the high type plays only `ps`
    have hpps : p = ps := by
      by_contra hpne
      simp [re35HybSigma, hpne] at hσ
    subst hpps
    by_cases hqs : q = p
    · rw [hqs]
    · rw [hbel q hqs]
      simp only [re35HybBel, ↓reduceIte]
      exact (re35R_le_BR hb _ false q cL).trans hH
  · have hU : re35R a b d cL cH δ ((lam * qL + (1 - lam) * ps + ps) / 2) true p
        (saiExpCost (re35HybBel lam ps p) cL cH) =
        re35R a b d cL cH δ ((lam * qL + (1 - lam) * ps + ps) / 2) true qL cL := by
      rcases Finset.mem_insert.1 hp with rfl | hp
      · rw [hbel p hne]
      · rw [Finset.mem_singleton.1 hp]
        simp only [re35HybBel, ↓reduceIte]
        exact hind
    rw [hU]
    by_cases hqs : q = ps
    · rw [hqs]
      simp only [re35HybBel, ↓reduceIte]
      exact hind.le
    · rw [hbel q hqs]
      have := re35R_le_BR (δ := δ) (cL := cL) (cH := cH) (a := a) (d := d) hb
        ((lam * qL + (1 - lam) * ps + ps) / 2) true q cL
      simp only [saiCost, ↓reduceIte] at this
      rw [← hq] at this
      exact this

/-! ### (a) Pooling equilibria -/

/-- The most pessimistic pooling beliefs: the prior after the pooling price `p`, low cost (the
worst reputation, `re35R_mono`) after every other price. -/
noncomputable def re35PoolBel (p : ℝ) : ℝ → ℝ := fun q => if q = p then 1 / 2 else 1

/-- The rival's mean price in a pooling profile is the pooling price. -/
theorem re35Pool_mean (p : ℝ) : re35MixMean {p} (fun _ _ => 1) = p := by
  simp only [re35MixMean, Finset.sum_singleton]
  ring

/-- Bayes' rule at the pooling price: the prior. -/
theorem re35Pool_mu {p : ℝ} {μ : ℝ → ℝ} (h : RE35MixProfile {p} (fun _ _ => 1) μ) :
    μ p = 1 / 2 := by
  have := h.2.2.2 p (Finset.mem_singleton_self p)
  linarith

/-- The pooling condition at `p`: for both types, the gain from the one-period best response to
`p` is at most the reputation loss from being taken for low cost,
`b (p − BR_t(p))² ≤ δ (G_t(c̄) − G_t(c_L))`. -/
def RE35PoolCond (a b d cL cH δ p : ℝ) : Prop :=
  ∀ t, b * (p - saiBR a b d (saiCost cL cH t) p) ^ 2 ≤
    δ * (re35G a b d (saiCost cL cH t) ((cL + cH) / 2) ((cL + cH) / 2) -
      re35G a b d (saiCost cL cH t) cL ((cL + cH) / 2))

/-- Necessity of `RE35PoolCond` for a pooling equilibrium at `p` with any beliefs. -/
theorem re35Pool_necessary (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL ≤ cH) (hδ : 0 ≤ δ)
    (hm : 0 ≤ re35X a b d cL cH cL cH) {p : ℝ} {μ : ℝ → ℝ}
    (hE : IsRE35MixPBE a b d cL cH δ {p} (fun _ _ => 1) μ) : RE35PoolCond a b d cL cH δ p := by
  intro t
  have h := re35Mix_dev_bound (t := t) hb hd hc hδ hm hE (Finset.mem_singleton_self p) zero_lt_one
  rwa [re35Pool_mean, re35Pool_mu hE.1, re35ExpCost_half] at h

/-- Sufficiency of `RE35PoolCond`: pooling at `p` with the pessimistic beliefs is an
equilibrium. -/
theorem re35Pool_sufficient (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) {p : ℝ}
    (h : RE35PoolCond a b d cL cH δ p) :
    IsRE35MixPBE a b d cL cH δ {p} (fun _ _ => 1) (re35PoolBel p) := by
  have hp : re35PoolBel p p = 1 / 2 := by simp [re35PoolBel]
  refine (isRE35MixPBE_iff hb hd _ _ _).2 ⟨⟨fun _ _ => zero_le_one, fun t => by simp,
    fun q => ?_, fun q hq => ?_⟩, ?_⟩
  · simp only [re35PoolBel]
    split_ifs <;> norm_num
  · rw [Finset.mem_singleton.1 hq, hp]
    norm_num
  · intro t p' hp' _ q
    rw [Finset.mem_singleton.1 hp', re35Pool_mean, hp, re35ExpCost_half]
    by_cases hq : q = p
    · rw [hq, hp, re35ExpCost_half]
    · have h1 : re35PoolBel p q = 1 := by simp [re35PoolBel, hq]
      rw [h1, re35ExpCost_one, re35R_sq' hb, re35R_sq' hb]
      have := h t
      nlinarith [sq_nonneg (q - saiBR a b d (saiCost cL cH t) p)]

/-- **Review Exercise 35(ii)**, pooling equilibria, characterisation. Pooling at `p` is an
equilibrium for SOME beliefs iff it is one for the most pessimistic beliefs `re35PoolBel p` iff
`RE35PoolCond` holds: for both types, `b (p − BR_t(p))² ≤ δ (G_t(c̄) − G_t(c_L))`. -/
theorem review_exercise_35_ii_pool_iff (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b) (hc : cL ≤ cH)
    (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH) (p : ℝ) :
    ((∃ μ, IsRE35MixPBE a b d cL cH δ {p} (fun _ _ => 1) μ) ↔ RE35PoolCond a b d cL cH δ p) ∧
      (IsRE35MixPBE a b d cL cH δ {p} (fun _ _ => 1) (re35PoolBel p) ↔
        RE35PoolCond a b d cL cH δ p) := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  exact ⟨⟨fun ⟨_, hE⟩ => re35Pool_necessary hb hd hc hδ hm hE,
      fun h => ⟨_, re35Pool_sufficient hb hd h⟩⟩,
    ⟨re35Pool_necessary hb hd hc hδ hm, re35Pool_sufficient hb hd⟩⟩

/-- The pooling inequality in terms of `u = (2b − d) p − a − b c = 2b (p − BR_c(p))`. -/
theorem re35Pool_u_iff (hb : 0 < b) (p c K : ℝ) :
    b * (p - saiBR a b d c p) ^ 2 ≤ K ↔ ((2 * b - d) * p - a - b * c) ^ 2 ≤ 4 * b * K := by
  have e : b * (p - saiBR a b d c p) ^ 2 = ((2 * b - d) * p - a - b * c) ^ 2 / (4 * b) := by
    unfold saiBR; field_simp; ring
  rw [e, div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- **Review Exercise 35(ii)**, existence of pooling equilibria: some pooling equilibrium exists
iff `b (c_H − c_L) ≤ √(4bδΔ_L) + √(4bδΔ_H)`, `Δ_t = G_t(c̄) − G_t(c_L)` the value to type `t` of
the prior reputation over the worst one (the two intervals of admissible pooling prices, centred
at `(a + b c_t)/(2b − d)`, overlap). -/
theorem review_exercise_35_ii_pool_exists_iff (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL ≤ cH) (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH) :
    (∃ p μ, IsRE35MixPBE a b d cL cH δ {p} (fun _ _ => 1) μ) ↔
      b * (cH - cL) ≤
        √(4 * b * (δ * (re35G a b d cL ((cL + cH) / 2) ((cL + cH) / 2) -
          re35G a b d cL cL ((cL + cH) / 2)))) +
        √(4 * b * (δ * (re35G a b d cH ((cL + cH) / 2) ((cL + cH) / 2) -
          re35G a b d cH cL ((cL + cH) / 2)))) := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  have hcm : cL ≤ (cL + cH) / 2 := by linarith
  have gL := re35G_mono hb hd hc hm true le_rfl hcm
  have gH := re35G_mono hb hd hc hm false le_rfl hcm
  simp only [saiCost, ↓reduceIte, Bool.false_eq_true] at gL gH
  set KL := 4 * b * (δ * (re35G a b d cL ((cL + cH) / 2) ((cL + cH) / 2) -
    re35G a b d cL cL ((cL + cH) / 2)))
  set KH := 4 * b * (δ * (re35G a b d cH ((cL + cH) / 2) ((cL + cH) / 2) -
    re35G a b d cH cL ((cL + cH) / 2)))
  have hKL : 0 ≤ KL := mul_nonneg (by positivity) (mul_nonneg hδ (by linarith))
  have hKH : 0 ≤ KH := mul_nonneg (by positivity) (mul_nonneg hδ (by linarith))
  constructor
  · rintro ⟨p, μ, hE⟩
    have hcond := re35Pool_necessary hb hd hc hδ hm hE
    have h1 := hcond true
    have h2 := hcond false
    simp only [saiCost, ↓reduceIte, Bool.false_eq_true] at h1 h2
    rw [re35Pool_u_iff hb] at h1 h2
    have a1 := Real.abs_le_sqrt h1
    have a2 := Real.abs_le_sqrt h2
    have e : ((2 * b - d) * p - a - b * cL) - ((2 * b - d) * p - a - b * cH) = b * (cH - cL) := by
      ring
    linarith [le_abs_self ((2 * b - d) * p - a - b * cL),
      neg_abs_le ((2 * b - d) * p - a - b * cH)]
  · intro h
    set D := b * (cH - cL)
    have hD : 0 ≤ D := mul_nonneg hb.le (by linarith)
    set uH := -min (√KH) D
    have h2bd : 0 < 2 * b - d := by linarith
    refine ⟨(uH + a + b * cH) / (2 * b - d), _, re35Pool_sufficient hb hd (fun t => ?_)⟩
    have eH : (2 * b - d) * ((uH + a + b * cH) / (2 * b - d)) - a - b * cH = uH := by
      field_simp; ring
    have eL : (2 * b - d) * ((uH + a + b * cH) / (2 * b - d)) - a - b * cL = uH + D := by
      field_simp; ring
    have sL := Real.sq_sqrt hKL
    have sH := Real.sq_sqrt hKH
    have r0 := Real.sqrt_nonneg KH
    have r1 := Real.sqrt_nonneg KL
    have m1 := min_le_left (√KH) D
    have m2 := min_le_right (√KH) D
    have m0 : 0 ≤ min (√KH) D := le_min r0 hD
    cases t
    · simp only [saiCost, Bool.false_eq_true, ↓reduceIte]
      rw [re35Pool_u_iff hb, eH]
      nlinarith
    · simp only [saiCost, ↓reduceIte]
      rw [re35Pool_u_iff hb, eL]
      have hup : uH + D ≤ √KL := by
        rcases le_total (√KH) D with hle | hle
        · rw [show uH = -√KH from by simp [uH, min_eq_left hle]]; linarith
        · rw [show uH = -D from by simp [uH, min_eq_right hle]]; linarith
      have hlo : 0 ≤ uH + D := by simp only [uH]; linarith
      nlinarith

/-- **Review Exercise 35(ii)**, a pooling equilibrium: `a = b = 1`, `d = 1/2`, `c_L = 0`,
`c_H = 1/10`, `δ = 1` (the parameters of `review_exercise_35_ii_distort_instance`): both types
charging `7/10` is an equilibrium with the pessimistic beliefs. -/
theorem review_exercise_35_ii_pool_instance :
    IsRE35MixPBE 1 1 (1 / 2) 0 (1 / 10) 1 {7 / 10} (fun _ _ => 1) (re35PoolBel (7 / 10)) :=
  re35Pool_sufficient (by norm_num) (by norm_num) (fun t => by
    cases t <;> norm_num [re35G, saiProfit, saiBR, re35P2, saiCost])

/-- **Review Exercise 35(ii)**, nonexistence of pooling equilibria: with `a = b = 1`, `d = 1/2`,
`c_L = 0`, `c_H = 1/2`, `δ = 1` (the parameters of `review_exercise_35_ii_one_period_instance`)
there is no pooling equilibrium at any price with any beliefs. -/
theorem review_exercise_35_ii_no_pool_instance :
    ¬ ∃ p μ, IsRE35MixPBE 1 1 (1 / 2) 0 (1 / 2) 1 {p} (fun _ _ => 1) μ := by
  rintro ⟨p, μ, hE⟩
  have hc := re35Pool_necessary (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [re35X, re35P2]) hE
  have h1 := hc true
  have h2 := hc false
  norm_num [re35G, saiProfit, saiBR, re35P2, saiCost] at h1 h2
  nlinarith [sq_nonneg (3 * p / 2 - 5 / 4)]

/-! ### (c) The intuitive criterion -/

/-- **The Cho-Kreps intuitive criterion** (MWG (13.AA.4), Cho and Kreps 1987) for the
first-period signalling of Review Exercise 35(ii), with two types. At an off-path price `q`
(played by no type): if `q` is equilibrium-dominated for the low type (it earns less than its
equilibrium payoff, at the price `pL` it plays, under EVERY belief `ν ∈ [0, 1]`), the belief
after `q` must be concentrated on the high type (`ν = 0`), and the high type must then not gain
over its equilibrium payoff (at the price `pH` it plays); and symmetrically with the types
exchanged. (With two types, the cases in which `q` is equilibrium-dominated for both types or for
neither impose nothing beyond the perfect Bayesian equilibrium conditions.) -/
def RE35Intuitive (a b d cL cH δ : ℝ) (S : Finset ℝ) (σ : Bool → ℝ → ℝ) (μ : ℝ → ℝ) : Prop :=
  ∀ q, (∀ t, q ∈ S → σ t q = 0) → ∀ pL ∈ S, 0 < σ true pL → ∀ pH ∈ S, 0 < σ false pH →
    ((∀ ν, 0 ≤ ν → ν ≤ 1 → re35MixPay a b d cL cH δ S σ μ true q ν <
        re35MixPay a b d cL cH δ S σ μ true pL (μ pL)) →
      re35MixPay a b d cL cH δ S σ μ false q 0 ≤
        re35MixPay a b d cL cH δ S σ μ false pH (μ pH)) ∧
    ((∀ ν, 0 ≤ ν → ν ≤ 1 → re35MixPay a b d cL cH δ S σ μ false q ν <
        re35MixPay a b d cL cH δ S σ μ false pH (μ pH)) →
      re35MixPay a b d cL cH δ S σ μ true q 1 ≤
        re35MixPay a b d cL cH δ S σ μ true pL (μ pL))

/-- The intuitive criterion in the reduced problem: since the best belief for every type is
"high cost" (`re35R_mono`), `q` is equilibrium-dominated for a type iff its reduced payoff at
`q` with reputation `c_H` is below its equilibrium payoff. -/
theorem re35Intuitive_iff (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL ≤ cH) (hδ : 0 ≤ δ)
    (hm : 0 ≤ re35X a b d cL cH cL cH) {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (h : RE35MixProfile S σ μ) :
    RE35Intuitive a b d cL cH δ S σ μ ↔ ∀ q, (∀ t, q ∈ S → σ t q = 0) →
      ∀ pL ∈ S, 0 < σ true pL → ∀ pH ∈ S, 0 < σ false pH →
      (re35R a b d cL cH δ (re35MixMean S σ) true q cH <
          re35R a b d cL cH δ (re35MixMean S σ) true pL (saiExpCost (μ pL) cL cH) →
        re35R a b d cL cH δ (re35MixMean S σ) false q cH ≤
          re35R a b d cL cH δ (re35MixMean S σ) false pH (saiExpCost (μ pH) cL cH)) ∧
      (re35R a b d cL cH δ (re35MixMean S σ) false q cH <
          re35R a b d cL cH δ (re35MixMean S σ) false pH (saiExpCost (μ pH) cL cH) →
        re35R a b d cL cH δ (re35MixMean S σ) true q cL ≤
          re35R a b d cL cH δ (re35MixMean S σ) true pL (saiExpCost (μ pL) cL cH)) := by
  have hdom : ∀ t q p, (∀ ν, 0 ≤ ν → ν ≤ 1 → re35MixPay a b d cL cH δ S σ μ t q ν <
      re35MixPay a b d cL cH δ S σ μ t p (μ p)) ↔
      re35R a b d cL cH δ (re35MixMean S σ) t q cH <
        re35R a b d cL cH δ (re35MixMean S σ) t p (saiExpCost (μ p) cL cH) := by
    intro t q p
    simp only [re35MixPay_eq hb hd h]
    constructor
    · intro H
      have := H 0 le_rfl zero_le_one
      rw [re35ExpCost_zero] at this
      linarith
    · intro H ν h0 h1
      have hmem := re35ExpCost_mem hc h0 h1
      have := re35R_mono (δ := δ) hb hd hc hδ hm (re35MixMean S σ) t q hmem.1 hmem.2
      linarith
  have e0 : ∀ t q p, re35MixPay a b d cL cH δ S σ μ t q 0 ≤
      re35MixPay a b d cL cH δ S σ μ t p (μ p) ↔
      re35R a b d cL cH δ (re35MixMean S σ) t q cH ≤
        re35R a b d cL cH δ (re35MixMean S σ) t p (saiExpCost (μ p) cL cH) := by
    intro t q p
    rw [re35MixPay_eq hb hd h, re35MixPay_eq hb hd h, re35ExpCost_zero]
    constructor <;> intro H <;> linarith
  have e1 : ∀ t q p, re35MixPay a b d cL cH δ S σ μ t q 1 ≤
      re35MixPay a b d cL cH δ S σ μ t p (μ p) ↔
      re35R a b d cL cH δ (re35MixMean S σ) t q cL ≤
        re35R a b d cL cH δ (re35MixMean S σ) t p (saiExpCost (μ p) cL cH) := by
    intro t q p
    rw [re35MixPay_eq hb hd h, re35MixPay_eq hb hd h, re35ExpCost_one]
    constructor <;> intro H <;> linarith
  unfold RE35Intuitive
  simp only [hdom, e0, e1]

/-- In every equilibrium the second clause of the intuitive criterion holds (the low type cannot
gain with the worst reputation). -/
theorem re35Mix_clause2 (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL ≤ cH) (hδ : 0 ≤ δ)
    (hm : 0 ≤ re35X a b d cL cH cL cH) {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (hE : IsRE35MixPBE a b d cL cH δ S σ μ) (q : ℝ) {pL : ℝ} (hpL : pL ∈ S)
    (hσ : 0 < σ true pL) :
    re35R a b d cL cH δ (re35MixMean S σ) true q cL ≤
      re35R a b d cL cH δ (re35MixMean S σ) true pL (saiExpCost (μ pL) cL cH) := by
  obtain ⟨h, hIC⟩ := (isRE35MixPBE_iff hb hd S σ μ).1 hE
  have hmem := re35ExpCost_mem hc (h.2.2.1 q).1 (h.2.2.1 q).2
  exact (re35R_mono hb hd hc hδ hm _ true q le_rfl hmem.1).trans (hIC true pL hpL hσ q)

/-- `κ(c) = δ e (c_H − c)/(2b)`: the low type's extra gain (per unit of `c_H − c_L`) from moving
the reputation from `c` to `c_H`. -/
noncomputable def re35Kap (b d cH δ c : ℝ) : ℝ := δ * re35E b d * (cH - c) / (2 * b)

/-- `Y(c) = (X_H(c_H) + X_H(c))/(2b)`: the high type's average second-period margin between
reputations `c` and `c_H`. -/
noncomputable def re35Y (a b d cL cH c : ℝ) : ℝ :=
  (re35X a b d cL cH cH cH + re35X a b d cL cH c cH) / (2 * b)

/-- The payoff changes from `(p, c)` to `(q, c_H)` for both types, in terms of the high type's
distortions `x = p − BR_H(m)`, `y = q − BR_H(m)`: for the high type `b (x² + κY − y²)`, for the
low type `b (x² + κY − y² + (c_H − c_L)(x + κ − y))`. -/
theorem re35R_shared_eq (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (m p q c : ℝ) :
    re35R a b d cL cH δ m false q cH - re35R a b d cL cH δ m false p c =
        b * ((p - saiBR a b d cH m) ^ 2 + re35Kap b d cH δ c * re35Y a b d cL cH c -
          (q - saiBR a b d cH m) ^ 2) ∧
      re35R a b d cL cH δ m true q cH - re35R a b d cL cH δ m true p c =
        b * ((p - saiBR a b d cH m) ^ 2 + re35Kap b d cH δ c * re35Y a b d cL cH c -
          (q - saiBR a b d cH m) ^ 2 + (cH - cL) * ((p - saiBR a b d cH m) +
            re35Kap b d cH δ c - (q - saiBR a b d cH m))) := by
  have hs := re35X_sub (cL := cL) (cH := cH) (a := a) hd c cH cH
  have hs' := re35X_true_false (a := a) (b := b) (d := d) (cL := cL) (cH := cH) cH
  have hs'' := re35X_true_false (a := a) (b := b) (d := d) (cL := cL) (cH := cH) c
  have hBR := re35BR_sub (a := a) (d := d) (cL := cL) (cH := cH) hb m
  rw [re35R_sq hb, re35R_sq hb, re35R_sq hb, re35R_sq hb]
  simp only [saiCost, ↓reduceIte, Bool.false_eq_true]
  have hX : re35X a b d cL cH cH cH = re35X a b d cL cH c cH + re35E b d * (cH - c) := by
    linarith
  unfold re35Kap re35Y
  rw [hBR, hs', hs'', hX]
  constructor <;> field_simp <;> ring

/-- **Review Exercise 35(ii)**, the intuitive criterion against shared prices. If an equilibrium
passes the intuitive criterion, every price `p` played by both types (with posterior mean cost
`c`) satisfies `Y(c) ≤ 2x + κ(c)`, `x = p − BR_H(m)` the high type's distortion. Otherwise a
price slightly above the low type's indifference point at reputation `c_H` is
equilibrium-dominated for the low type but profitable for the high type. -/
theorem review_exercise_35_ii_shared_intuitive (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 < δ) (hd0 : d ≠ 0) (hm : 0 ≤ re35X a b d cL cH cL cH)
    {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ} (hE : IsRE35MixPBE a b d cL cH δ S σ μ)
    (hI : RE35Intuitive a b d cL cH δ S σ μ) {p : ℝ} (hp : p ∈ S) (hL : 0 < σ true p)
    (hH : 0 < σ false p) :
    re35Y a b d cL cH (saiExpCost (μ p) cL cH) ≤
      2 * (p - saiBR a b d cH (re35MixMean S σ)) + re35Kap b d cH δ (saiExpCost (μ p) cL cH) := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  obtain ⟨h, _⟩ := (isRE35MixPBE_iff hb hd S σ μ).1 hE
  set m := re35MixMean S σ
  set c := saiExpCost (μ p) cL cH with hcdef
  by_contra hlt
  push Not at hlt
  have hμ := re35Mix_shared_mu h hp hL hH
  have hcL : cL ≤ c := (re35ExpCost_mem hc.le (h.2.2.1 p).1 (h.2.2.1 p).2).1
  have hcH : c < cH := by rw [hcdef]; unfold saiExpCost; nlinarith
  have he := re35E_pos hb hd hd0
  have hκ : 0 < re35Kap b d cH δ c := by
    unfold re35Kap; exact div_pos (mul_pos (mul_pos hδ he) (by linarith)) (by linarith)
  have hY : 0 ≤ re35Y a b d cL cH c := by
    unfold re35Y
    have h1 := re35X_nonneg hb hd hc.le hm hc.le false
    have h2 := re35X_nonneg hb hd hc.le hm hcL false
    simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at h1 h2
    positivity
  set x := p - saiBR a b d cH m
  set κ := re35Kap b d cH δ c
  set Y := re35Y a b d cL cH c
  set ρ := √(x ^ 2 + κ * Y)
  have hρ2 : ρ ^ 2 = x ^ 2 + κ * Y := Real.sq_sqrt (by positivity)
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hxk : (x + κ) ^ 2 < ρ ^ 2 := by rw [hρ2]; nlinarith
  have hxρ : |x + κ| < ρ := abs_lt_of_sq_lt_sq hxk hρ0
  have hρpos : 0 < ρ := lt_of_le_of_lt (abs_nonneg _) hxρ
  have hγ : 0 < ρ - (x + κ) := by linarith [le_abs_self (x + κ)]
  set γ := ρ - (x + κ)
  set Δ := cH - cL
  have hΔ : 0 < Δ := by simp only [Δ]; linarith
  have hden : 0 < 2 * ρ + Δ := by linarith
  set ε := min ρ (Δ * γ / (2 * ρ + Δ)) / 2
  have hε0 : 0 < ε := by
    have : 0 < min ρ (Δ * γ / (2 * ρ + Δ)) := lt_min hρpos (div_pos (mul_pos hΔ hγ) hden)
    simp only [ε]; linarith
  have hερ : ε ≤ ρ / 2 := by
    have := min_le_left ρ (Δ * γ / (2 * ρ + Δ)); simp only [ε]; linarith
  have hεγ : ε * (2 * ρ + Δ) ≤ Δ * γ / 2 := by
    have h1 := min_le_right ρ (Δ * γ / (2 * ρ + Δ))
    have h2 : Δ * γ / (2 * ρ + Δ) * (2 * ρ + Δ) = Δ * γ := div_mul_cancel₀ _ hden.ne'
    have h3 : ε ≤ Δ * γ / (2 * ρ + Δ) / 2 := by simp only [ε]; linarith
    nlinarith
  set q := saiBR a b d cH m + (ρ - ε)
  obtain ⟨eH, eL⟩ := re35R_shared_eq (δ := δ) (a := a) (cL := cL) (cH := cH) hb hd m p q c
  have hqy : q - saiBR a b d cH m = ρ - ε := by simp only [q]; ring
  rw [hqy] at eH eL
  have hRH : re35R a b d cL cH δ m false p c < re35R a b d cL cH δ m false q cH := by
    have : 0 < b * ((p - saiBR a b d cH m) ^ 2 + κ * Y - (ρ - ε) ^ 2) := by
      apply mul_pos hb
      have : (p - saiBR a b d cH m) ^ 2 + κ * Y = ρ ^ 2 := hρ2.symm
      rw [this]
      have e : ρ ^ 2 - (ρ - ε) ^ 2 = ε * (2 * ρ - ε) := by ring
      rw [e]
      exact mul_pos hε0 (by linarith)
    linarith
  have hRL : re35R a b d cL cH δ m true q cH < re35R a b d cL cH δ m true p c := by
    have : b * ((p - saiBR a b d cH m) ^ 2 + κ * Y - (ρ - ε) ^ 2 +
        Δ * ((p - saiBR a b d cH m) + κ - (ρ - ε))) < 0 := by
      apply mul_neg_of_pos_of_neg hb
      have : (p - saiBR a b d cH m) ^ 2 + κ * Y = ρ ^ 2 := hρ2.symm
      rw [this]
      have : (p - saiBR a b d cH m) + κ = ρ - γ := by simp only [γ, x]; ring
      rw [this]
      have e : ρ ^ 2 - (ρ - ε) ^ 2 + Δ * (ρ - γ - (ρ - ε)) = ε * (2 * ρ + Δ) - ε ^ 2 - Δ * γ := by
        ring
      rw [e]
      have h1 := sq_nonneg ε
      have h2 := mul_pos hΔ hγ
      linarith
    linarith
  have hLq : q ∈ S → σ true q = 0 := by
    intro hqS
    by_contra hne
    have hpos : 0 < σ true q := lt_of_le_of_ne (h.1 true q) (Ne.symm hne)
    have hind := re35Mix_indiff hb hd hE hqS hpos hp hL
    have hmem := re35ExpCost_mem hc.le (h.2.2.1 q).1 (h.2.2.1 q).2
    have := re35R_mono (δ := δ) hb hd hc.le hδ.le hm m true q hmem.1 hmem.2
    linarith
  have hoff : ∀ t, q ∈ S → σ t q = 0 := by
    intro t hqS
    cases t
    · by_contra hne
      have hpos : 0 < σ false q := lt_of_le_of_ne (h.1 false q) (Ne.symm hne)
      have hind := re35Mix_indiff hb hd hE hqS hpos hp hH
      rw [re35Mix_high_only_mu h hqS (hLq hqS) hpos, re35ExpCost_zero] at hind
      linarith
    · exact hLq hqS
  have := (((re35Intuitive_iff hb hd hc.le hδ.le hm h).1 hI) q hoff p hp hL p hp hH).1 hRL
  linarith

/-- **Review Exercise 35(ii)**, the intuitive criterion and pooling: a pooling equilibrium at `p`
passes the intuitive criterion iff `Y(c̄) ≤ 2 (p − BR_H(p)) + κ(c̄)`. -/
theorem review_exercise_35_ii_pool_intuitive_iff (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 < δ) (hd0 : d ≠ 0) (hm : 0 ≤ re35X a b d cL cH cL cH) {p : ℝ}
    {μ : ℝ → ℝ} (hE : IsRE35MixPBE a b d cL cH δ {p} (fun _ _ => 1) μ) :
    RE35Intuitive a b d cL cH δ {p} (fun _ _ => 1) μ ↔
      re35Y a b d cL cH ((cL + cH) / 2) ≤
        2 * (p - saiBR a b d cH p) + re35Kap b d cH δ ((cL + cH) / 2) := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  have hμ := re35Pool_mu hE.1
  constructor
  · intro hI
    have := review_exercise_35_ii_shared_intuitive hb hd1 hd2 hc hδ hd0 hm hE hI
      (Finset.mem_singleton_self p) zero_lt_one zero_lt_one
    rwa [hμ, re35ExpCost_half, re35Pool_mean] at this
  · intro hcond
    rw [re35Intuitive_iff hb hd hc.le hδ.le hm hE.1]
    intro q _ pL hpL _ pH hpH _
    rw [Finset.mem_singleton.1 hpL, Finset.mem_singleton.1 hpH, hμ, re35ExpCost_half,
      re35Pool_mean]
    refine ⟨fun hlt => ?_, fun _ => ?_⟩
    · by_contra hgt
      push Not at hgt
      obtain ⟨eH, eL⟩ := re35R_shared_eq (δ := δ) (a := a) (cL := cL) (cH := cH) hb hd p p q
        ((cL + cH) / 2)
      have hκ : 0 ≤ re35Kap b d cH δ ((cL + cH) / 2) := by
        unfold re35Kap
        exact div_nonneg (mul_nonneg (mul_nonneg hδ.le (re35E_nonneg hb hd)) (by linarith))
          (by linarith)
      have hY : 0 ≤ re35Y a b d cL cH ((cL + cH) / 2) := by
        unfold re35Y
        have h1 := re35X_nonneg hb hd hc.le hm hc.le false
        have h2 := re35X_nonneg hb hd hc.le hm (c' := (cL + cH) / 2) (by linarith) false
        simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at h1 h2
        positivity
      set x := p - saiBR a b d cH p
      set y := q - saiBR a b d cH p
      set κ := re35Kap b d cH δ ((cL + cH) / 2)
      set Y := re35Y a b d cL cH ((cL + cH) / 2)
      have h1 : y ^ 2 < x ^ 2 + κ * Y := by nlinarith
      have h2 : x ^ 2 + κ * Y ≤ (x + κ) ^ 2 := by nlinarith
      have h3 : 0 ≤ x + κ := by nlinarith
      have h4 : y < x + κ := by
        have := abs_lt_of_sq_lt_sq (lt_of_lt_of_le h1 h2) h3
        linarith [le_abs_self y]
      have : 0 < b * (x ^ 2 + κ * Y - y ^ 2 + (cH - cL) * (x + κ - y)) := by
        apply mul_pos hb
        nlinarith
      linarith
    · have := re35Mix_clause2 hb hd hc.le hδ.le hm hE q (Finset.mem_singleton_self p) zero_lt_one
      rwa [hμ, re35ExpCost_half, re35Pool_mean] at this

/-! ### (c) Single crossing and the least-cost separating equilibrium -/

/-- **The single-crossing condition used for the selection.** Single crossing fails globally in
this model: being taken for high cost raises the rival's second-period price, which is worth more
to the LOW type (its margin is larger), so the two types' indifference curves in (price,
reputation) can cross twice (`re35R_diff`: the difference of payoffs is affine). The condition:
at every interior reputation `c ∈ [c_L, c_H)` and every distortion `x` of the high type that is
compatible with equilibrium (`b x² ≤ δ (G_H(c) − G_H(c_L))`, `re35Mix_dev_bound`),
`2x + κ(c) < Y(c)` (the high type's indifference curve is the flatter one where it matters). -/
def RE35SC (a b d cL cH δ : ℝ) : Prop :=
  ∀ c, cL ≤ c → c < cH → ∀ x, b * x ^ 2 ≤ δ * (re35G a b d cH c ((cL + cH) / 2) -
      re35G a b d cH cL ((cL + cH) / 2)) →
    2 * x + re35Kap b d cH δ c < re35Y a b d cL cH c

/-- A checkable sufficient condition for `RE35SC`: `κ(c_L) < Y(c_L)` and
`4δ (G_H(c_H) − G_H(c_L)) < b (Y(c_L) − κ(c_L))²`. -/
theorem re35SC_of (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL ≤ cH) (hδ : 0 ≤ δ)
    (hm : 0 ≤ re35X a b d cL cH cL cH)
    (h1 : re35Kap b d cH δ cL < re35Y a b d cL cH cL)
    (h2 : 4 * (δ * (re35G a b d cH cH ((cL + cH) / 2) - re35G a b d cH cL ((cL + cH) / 2))) <
      b * (re35Y a b d cL cH cL - re35Kap b d cH δ cL) ^ 2) :
    RE35SC a b d cL cH δ := by
  intro c hc1 hc2 x hx
  have gm := re35G_mono hb hd hc hm false hc1 hc2.le
  simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at gm
  have h3 : b * (2 * x) ^ 2 < b * (re35Y a b d cL cH cL - re35Kap b d cH δ cL) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left gm hδ]
  have h4 := lt_of_mul_lt_mul_left h3 hb.le
  have h5 : 2 * x < re35Y a b d cL cH cL - re35Kap b d cH δ cL := by
    have := abs_lt_of_sq_lt_sq h4 (by linarith)
    linarith [le_abs_self (2 * x)]
  have hs := re35X_sub (cL := cL) (cH := cH) (a := a) hd cL c cH
  have he := re35E_nonneg hb hd
  have hXc : re35X a b d cL cH c cH = re35X a b d cL cH cL cH + re35E b d * (c - cL) := by
    linarith
  have key : re35Y a b d cL cH c - re35Kap b d cH δ c -
      (re35Y a b d cL cH cL - re35Kap b d cH δ cL) =
      re35E b d * (c - cL) * (1 + δ) / (2 * b) := by
    unfold re35Y re35Kap
    rw [hXc]
    field_simp
    ring
  have : 0 ≤ re35E b d * (c - cL) * (1 + δ) / (2 * b) :=
    div_nonneg (mul_nonneg (mul_nonneg he (by linarith)) (by linarith)) (by linarith)
  linarith

/-- The least-cost distance between the two types' prices: `max((c_H − c_L)/2, s)`,
`s = √(δ (G_L(c_H) − G_L(c_L))/b)` the distance at which the low type is indifferent between its
best response revealed and mimicking. -/
noncomputable def re35Gap (a b d cL cH δ : ℝ) : ℝ :=
  max ((cH - cL) / 2)
    √(δ * (re35G a b d cL cH ((cL + cH) / 2) - re35G a b d cL cL ((cL + cH) / 2)) / b)

/-- The low type's price in the least-cost separating equilibrium,
`(a + b c_L + d·gap/2)/(2b − d)` (its one-period best response to the mean price). -/
noncomputable def re35LCL (a b d cL cH δ : ℝ) : ℝ :=
  (a + b * cL + d * re35Gap a b d cL cH δ / 2) / (2 * b - d)

/-- The high type's price in the least-cost separating equilibrium: `re35LCL + gap`. -/
noncomputable def re35LCH (a b d cL cH δ : ℝ) : ℝ :=
  re35LCL a b d cL cH δ + re35Gap a b d cL cH δ

/-- The high type's incentive constraint in the least-cost separating profile: its distortion
`gap − (c_H − c_L)/2` from the one-period best response is worth the reputation. -/
def RE35HIC (a b d cL cH δ : ℝ) : Prop :=
  b * (re35Gap a b d cL cH δ - (cH - cL) / 2) ^ 2 ≤
    δ * (re35G a b d cH cH ((cL + cH) / 2) - re35G a b d cH cL ((cL + cH) / 2))

/-- If the high type's price `qL + z` is feasible (`s² ≤ z²`) and beats every price that is
equilibrium-dominated for the low type (`s² < w²`), then `z = max(h, s)`. -/
theorem re35_gap_eq {h s z : ℝ} (hh : 0 < h) (hs : 0 ≤ s) (hz : s ^ 2 ≤ z ^ 2)
    (hIC : ∀ w, s ^ 2 < w ^ 2 → (z - h) ^ 2 ≤ (w - h) ^ 2) : z = max h s := by
  rcases lt_or_ge s h with hsh | hsh
  · have h1 := hIC h (by nlinarith)
    rw [max_eq_left hsh.le]
    have : (z - h) ^ 2 = 0 := le_antisymm (by simpa using h1) (sq_nonneg _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith
  · rw [max_eq_right hsh]
    have hle : (z - h) ^ 2 ≤ (s - h) ^ 2 := by
      by_contra hlt
      push Not at hlt
      set g := (z - h) ^ 2 - (s - h) ^ 2
      have hg : 0 < g := by simp only [g]; linarith
      have hC : 0 < 2 * (s - h) + 1 := by linarith
      set ε := min 1 (g / (2 * (2 * (s - h) + 1)))
      have hε0 : 0 < ε := lt_min one_pos (div_pos hg (by linarith))
      have hε1 : ε ≤ 1 := min_le_left _ _
      have hεg : ε * (2 * (s - h) + 1) ≤ g / 2 := by
        have h1 := min_le_right 1 (g / (2 * (2 * (s - h) + 1)))
        have h2 : g / (2 * (2 * (s - h) + 1)) * (2 * (s - h) + 1) = g / 2 := by
          field_simp
        nlinarith
      have h1 := hIC (s + ε) (by nlinarith)
      nlinarith
    have habs : s ≤ |z| := by
      have := sq_le_sq.1 hz
      rwa [abs_of_nonneg hs] at this
    rcases le_abs'.1 habs with hz' | hz'
    · nlinarith
    · nlinarith

/-- The least-cost price beats every price that is equilibrium-dominated for the low type. -/
theorem re35_gap_le {h s w : ℝ} (hh : 0 < h) (hs : 0 ≤ s) (hw : s ^ 2 < w ^ 2) :
    (max h s - h) ^ 2 ≤ (w - h) ^ 2 := by
  rcases le_total s h with hsh | hsh
  · rw [max_eq_left hsh, sub_self]
    simpa using sq_nonneg (w - h)
  · rw [max_eq_right hsh]
    have := sq_lt_sq.1 hw
    rw [abs_of_nonneg hs] at this
    rcases lt_abs.1 this with hw' | hw'
    · nlinarith
    · nlinarith

/-- The low type's payoff change from `(qL, c_L)`, `qL` its one-period best response, to
`(q, c_H)`: `b (s² − (q − qL)²)`. -/
theorem re35_low_eq (hb : 0 < b) (m q : ℝ) :
    re35R a b d cL cH δ m true q cH - re35R a b d cL cH δ m true (saiBR a b d cL m) cL =
      b * (δ * (re35G a b d cL cH ((cL + cH) / 2) - re35G a b d cL cL ((cL + cH) / 2)) / b -
        (q - saiBR a b d cL m) ^ 2) := by
  rw [re35R_sq' hb, re35R_sq' hb]
  simp only [saiCost, ↓reduceIte]
  field_simp
  ring

/-- **Review Exercise 35(ii)**, the intuitive criterion among separating outcomes (no single
crossing needed). In every equilibrium passing the intuitive criterion in which no price is
played by both types, the low type charges `re35LCL` and the high type `re35LCH`, each with
probability one, and `RE35HIC` holds: the criterion selects the least-cost separating
equilibrium among all separating ones. -/
theorem review_exercise_35_ii_intuitive_sep (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH)
    {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (hE : IsRE35MixPBE a b d cL cH δ S σ μ) (hI : RE35Intuitive a b d cL cH δ S σ μ)
    (hns : ∀ p ∈ S, 0 < σ true p → σ false p = 0) :
    re35LCL a b d cL cH δ ∈ S ∧ re35LCH a b d cL cH δ ∈ S ∧ σ true (re35LCL a b d cL cH δ) = 1 ∧
      σ false (re35LCH a b d cL cH δ) = 1 ∧ RE35HIC a b d cL cH δ := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  obtain ⟨h, hIC⟩ := (isRE35MixPBE_iff hb hd S σ μ).1 hE
  have hpos : ∀ t p, σ t p ≠ 0 → 0 < σ t p := fun t p hne =>
    lt_of_le_of_ne (h.1 t p) (Ne.symm hne)
  have hLp : ∀ p ∈ S, 0 < σ true p → p = saiBR a b d cL (re35MixMean S σ) := fun p hp hL =>
    review_exercise_35_ii_low_only hb hd hc.le hδ hm hE hp hL (hns p hp hL)
  set m := re35MixMean S σ with hmdef
  set qL := saiBR a b d cL m with hqLdef
  -- the low type plays `qL` for sure
  have hL0 : ∀ p ∈ S, p ≠ qL → σ true p = 0 := fun p hp hne => by
    by_contra h0
    exact hne (hLp p hp (hpos true p h0))
  have hqLS : qL ∈ S := by
    by_contra hq
    have := h.2.1 true
    rw [Finset.sum_eq_zero (fun p hp => hL0 p hp (fun e => hq (e ▸ hp)))] at this
    norm_num at this
  have hσL : σ true qL = 1 := by
    have := h.2.1 true
    rwa [Finset.sum_eq_single_of_mem qL hqLS (fun p hp hne => hL0 p hp hne)] at this
  have hσLpos : 0 < σ true qL := by rw [hσL]; norm_num
  have hμL : μ qL = 1 := re35Mix_low_only_mu h hqLS hσLpos (hns qL hqLS hσLpos)
  -- the high type plays `qL + gap` for sure
  have hBRH : saiBR a b d cH m = qL + (cH - cL) / 2 := re35BR_sub hb m
  have hGL := re35G_mono hb hd hc.le hm true le_rfl hc.le
  simp only [saiCost, ↓reduceIte] at hGL
  set s := √(δ * (re35G a b d cL cH ((cL + cH) / 2) - re35G a b d cL cL ((cL + cH) / 2)) / b)
    with hsdef
  have hs2 : s ^ 2 =
      δ * (re35G a b d cL cH ((cL + cH) / 2) - re35G a b d cL cL ((cL + cH) / 2)) / b :=
    Real.sq_sqrt (div_nonneg (mul_nonneg hδ (by linarith)) hb.le)
  have eL : ∀ q, re35R a b d cL cH δ m true q cH - re35R a b d cL cH δ m true qL cL =
      b * (s ^ 2 - (q - qL) ^ 2) := by
    intro q
    rw [hs2]
    exact re35_low_eq hb m q
  have hgapS : ∀ p ∈ S, 0 < σ false p → p = qL + re35Gap a b d cL cH δ := by
    intro p hp hH
    have hLp0 : σ true p = 0 := by
      by_contra h0
      have := hns p hp (hpos true p h0)
      linarith
    have hμp := re35Mix_high_only_mu h hp hLp0 hH
    have hf := hIC true qL hqLS hσLpos p
    rw [hμp, hμL, re35ExpCost_zero, re35ExpCost_one] at hf
    have hic : ∀ q, re35R a b d cL cH δ m true q cH < re35R a b d cL cH δ m true qL cL →
        re35R a b d cL cH δ m false q cH ≤ re35R a b d cL cH δ m false p cH := by
      intro q hq
      by_cases hoff : ∀ t, q ∈ S → σ t q = 0
      · have := (((re35Intuitive_iff hb hd hc.le hδ hm h).1 hI) q hoff qL hqLS hσLpos p hp
          hH).1
        rw [hμL, hμp, re35ExpCost_one, re35ExpCost_zero] at this
        exact this hq
      · push Not at hoff
        obtain ⟨t, hqS, hne⟩ := hoff
        cases t
        · have hHq := hpos false q hne
          have hLq0 : σ true q = 0 := by
            by_contra h0
            have := hns q hqS (hpos true q h0)
            linarith
          have hμq := re35Mix_high_only_mu h hqS hLq0 hHq
          have := re35Mix_indiff hb hd hE hqS hHq hp hH
          rw [hμq, hμp, re35ExpCost_zero] at this
          exact this.le
        · have := hLp q hqS (hpos true q hne)
          rw [this] at hq
          have := re35R_mono (δ := δ) hb hd hc.le hδ hm m true qL le_rfl hc.le
          linarith
    have hz : s ^ 2 ≤ (p - qL) ^ 2 := by
      have := eL p
      have : b * (s ^ 2 - (p - qL) ^ 2) ≤ b * 0 := by linarith
      have := le_of_mul_le_mul_left this hb
      linarith
    have hw : ∀ w, s ^ 2 < w ^ 2 → (p - qL - (cH - cL) / 2) ^ 2 ≤ (w - (cH - cL) / 2) ^ 2 := by
      intro w hw
      have h1 := eL (qL + w)
      have h2 := hic (qL + w) (by
        have : b * (s ^ 2 - (qL + w - qL) ^ 2) < 0 :=
          mul_neg_of_pos_of_neg hb (by ring_nf; nlinarith)
        linarith)
      rw [re35R_sq' hb, re35R_sq' hb] at h2
      simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at h2
      rw [hBRH] at h2
      have h3 : b * (p - (qL + (cH - cL) / 2)) ^ 2 ≤ b * (qL + w - (qL + (cH - cL) / 2)) ^ 2 := by
        linarith
      have h4 := le_of_mul_le_mul_left h3 hb
      have e1 : (p - (qL + (cH - cL) / 2)) ^ 2 = (p - qL - (cH - cL) / 2) ^ 2 := by ring
      have e2 : (qL + w - (qL + (cH - cL) / 2)) ^ 2 = (w - (cH - cL) / 2) ^ 2 := by ring
      linarith
    have := re35_gap_eq (by linarith) (Real.sqrt_nonneg _) hz hw
    unfold re35Gap
    rw [← hsdef]
    linarith
  set gap := re35Gap a b d cL cH δ with hgapdef
  have hgap0 : 0 < gap := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  set qH := qL + gap with hqHdef
  have hH0 : ∀ p ∈ S, p ≠ qH → σ false p = 0 := fun p hp hne => by
    by_contra h0
    exact hne (hgapS p hp (hpos false p h0))
  have hqHS : qH ∈ S := by
    by_contra hq
    have := h.2.1 false
    rw [Finset.sum_eq_zero (fun p hp => hH0 p hp (fun e => hq (e ▸ hp)))] at this
    norm_num at this
  have hσH : σ false qH = 1 := by
    have := h.2.1 false
    rwa [Finset.sum_eq_single_of_mem qH hqHS (fun p hp hne => hH0 p hp hne)] at this
  have hσHpos : 0 < σ false qH := by rw [hσH]; norm_num
  -- the mean price and the fixed point
  have hmean : m = (qL + qH) / 2 := by
    have e1 : ∑ p ∈ S, σ true p * p = qL := by
      rw [Finset.sum_eq_single_of_mem qL hqLS (fun p hp hne => by rw [hL0 p hp hne, zero_mul]),
        hσL, one_mul]
    have e2 : ∑ p ∈ S, σ false p * p = qH := by
      rw [Finset.sum_eq_single_of_mem qH hqHS (fun p hp hne => by rw [hH0 p hp hne, zero_mul]),
        hσH, one_mul]
    rw [hmdef]
    unfold re35MixMean
    rw [e1, e2]
  have hLC : qL = re35LCL a b d cL cH δ := by
    have hq : qL = saiBR a b d cL m := hqLdef
    rw [hmean, hqHdef] at hq
    unfold saiBR at hq
    unfold re35LCL
    rw [← hgapdef, eq_div_iff (by linarith)]
    field_simp at hq
    linarith
  have hLCH : qH = re35LCH a b d cL cH δ := by
    unfold re35LCH
    rw [← hLC, ← hgapdef]
  -- the high type's incentive constraint
  have hLqH : σ true qH = 0 := hL0 qH hqHS (by simp only [qH]; linarith)
  have hx := re35Mix_dev_bound (t := false) hb hd hc.le hδ hm hE hqHS hσHpos
  rw [re35Mix_high_only_mu h hqHS hLqH hσHpos, re35ExpCost_zero] at hx
  simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at hx
  rw [← hmdef, hBRH] at hx
  refine ⟨hLC ▸ hqLS, hLCH ▸ hqHS, hLC ▸ hσL, hLCH ▸ hσH, ?_⟩
  unfold RE35HIC
  rw [← hgapdef]
  have e : qH - (qL + (cH - cL) / 2) = gap - (cH - cL) / 2 := by simp only [qH]; ring
  rwa [e] at hx

/-- **Review Exercise 35(ii)**, the selection. Under the single-crossing condition `RE35SC`
(with `d ≠ 0`, `δ > 0`, `c_L < c_H`), every symmetric equilibrium (possibly mixed) that passes the
intuitive criterion is the least-cost separating equilibrium: the low type charges `re35LCL`
and the high type `re35LCH`, each with probability one, and the least-cost profile satisfies the
high type's incentive constraint `RE35HIC`. Pooling, hybrid and all other separating
equilibria fail the criterion. -/
theorem review_exercise_35_ii_intuitive (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 < δ) (hd0 : d ≠ 0) (hm : 0 ≤ re35X a b d cL cH cL cH)
    (hSC : RE35SC a b d cL cH δ) {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (hE : IsRE35MixPBE a b d cL cH δ S σ μ) (hI : RE35Intuitive a b d cL cH δ S σ μ) :
    re35LCL a b d cL cH δ ∈ S ∧ re35LCH a b d cL cH δ ∈ S ∧ σ true (re35LCL a b d cL cH δ) = 1 ∧
      σ false (re35LCH a b d cL cH δ) = 1 ∧ RE35HIC a b d cL cH δ := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  obtain ⟨h, -⟩ := (isRE35MixPBE_iff hb hd S σ μ).1 hE
  have hpos : ∀ t p, σ t p ≠ 0 → 0 < σ t p := fun t p hne =>
    lt_of_le_of_ne (h.1 t p) (Ne.symm hne)
  -- no price is played by both types
  have hns : ∀ p ∈ S, 0 < σ true p → σ false p = 0 := by
    intro p hp hL
    by_contra hne
    have hH := hpos false p hne
    have h1 := review_exercise_35_ii_shared_intuitive hb hd1 hd2 hc hδ hd0 hm hE hI hp hL hH
    have hμ := re35Mix_shared_mu h hp hL hH
    have hmem := re35ExpCost_mem hc.le (h.2.2.1 p).1 (h.2.2.1 p).2
    have hcH : saiExpCost (μ p) cL cH < cH := by unfold saiExpCost; nlinarith
    have hx := re35Mix_dev_bound (t := false) hb hd hc.le hδ.le hm hE hp hH
    simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at hx
    have := hSC _ hmem.1 hcH _ hx
    linarith
  exact review_exercise_35_ii_intuitive_sep hb hd1 hd2 hc hδ.le hm hE hI hns

/-- The least-cost separating strategies: the low type charges `re35LCL`, the high type
`re35LCH`. -/
noncomputable def re35LCSigma (a b d cL cH δ : ℝ) : Bool → ℝ → ℝ := fun t p =>
  if t then (if p = re35LCL a b d cL cH δ then 1 else 0)
  else (if p = re35LCH a b d cL cH δ then 1 else 0)

/-- The least-cost separating beliefs: high cost after `re35LCH`, low cost after every other
price (the most pessimistic beliefs). -/
noncomputable def re35LCBel (a b d cL cH δ : ℝ) : ℝ → ℝ := fun p =>
  if p = re35LCH a b d cL cH δ then 0 else 1

/-- The properties of the least-cost separating profile, at the mean price
`m = (re35LCL + re35LCH)/2`: the two prices differ; the low type's price is its one-period best
response; the low type does not mimic; `RE35HIC` is the high type's incentive constraint against
its best response with the worst reputation; and every price that is equilibrium-dominated for
the low type is worse for the high type than its own price. -/
theorem re35LC_facts (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b) (hc : cL < cH) (hδ : 0 ≤ δ)
    (hm : 0 ≤ re35X a b d cL cH cL cH) :
    re35LCL a b d cL cH δ ≠ re35LCH a b d cL cH δ ∧
    saiBR a b d cL ((re35LCL a b d cL cH δ + re35LCH a b d cL cH δ) / 2) =
      re35LCL a b d cL cH δ ∧
    re35R a b d cL cH δ ((re35LCL a b d cL cH δ + re35LCH a b d cL cH δ) / 2) true
        (re35LCH a b d cL cH δ) cH ≤
      re35R a b d cL cH δ ((re35LCL a b d cL cH δ + re35LCH a b d cL cH δ) / 2) true
        (re35LCL a b d cL cH δ) cL ∧
    (RE35HIC a b d cL cH δ ↔
      re35R a b d cL cH δ ((re35LCL a b d cL cH δ + re35LCH a b d cL cH δ) / 2) false
          (saiBR a b d cH ((re35LCL a b d cL cH δ + re35LCH a b d cL cH δ) / 2)) cL ≤
        re35R a b d cL cH δ ((re35LCL a b d cL cH δ + re35LCH a b d cL cH δ) / 2) false
          (re35LCH a b d cL cH δ) cH) ∧
    ∀ q, re35R a b d cL cH δ ((re35LCL a b d cL cH δ + re35LCH a b d cL cH δ) / 2) true q cH <
        re35R a b d cL cH δ ((re35LCL a b d cL cH δ + re35LCH a b d cL cH δ) / 2) true
          (re35LCL a b d cL cH δ) cL →
      re35R a b d cL cH δ ((re35LCL a b d cL cH δ + re35LCH a b d cL cH δ) / 2) false q cH ≤
        re35R a b d cL cH δ ((re35LCL a b d cL cH δ + re35LCH a b d cL cH δ) / 2) false
          (re35LCH a b d cL cH δ) cH := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  set gap := re35Gap a b d cL cH δ with hgapdef
  set qL := re35LCL a b d cL cH δ with hqLdef
  have hqH : re35LCH a b d cL cH δ = qL + gap := rfl
  rw [hqH]
  set s := √(δ * (re35G a b d cL cH ((cL + cH) / 2) - re35G a b d cL cL ((cL + cH) / 2)) / b)
    with hsdef
  have hgs : s ≤ gap := le_max_right _ _
  have hgh : (cH - cL) / 2 ≤ gap := le_max_left _ _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hGL := re35G_mono hb hd hc.le hm true le_rfl hc.le
  simp only [saiCost, ↓reduceIte] at hGL
  have hs2 : s ^ 2 =
      δ * (re35G a b d cL cH ((cL + cH) / 2) - re35G a b d cL cL ((cL + cH) / 2)) / b :=
    Real.sq_sqrt (div_nonneg (mul_nonneg hδ (by linarith)) hb.le)
  have hBRL : saiBR a b d cL ((qL + (qL + gap)) / 2) = qL := by
    obtain ⟨E, hE⟩ : ∃ E, E = 2 * b - d := ⟨_, rfl⟩
    have hE0 : E ≠ 0 := by rw [hE]; linarith
    rw [hqLdef]
    unfold saiBR re35LCL
    rw [← hgapdef, ← hE]
    field_simp
    rw [hE]
    ring
  have hBRH : saiBR a b d cH ((qL + (qL + gap)) / 2) = qL + (cH - cL) / 2 := by
    rw [re35BR_sub hb, hBRL]
  have eL : ∀ q, re35R a b d cL cH δ ((qL + (qL + gap)) / 2) true q cH -
      re35R a b d cL cH δ ((qL + (qL + gap)) / 2) true qL cL = b * (s ^ 2 - (q - qL) ^ 2) := by
    intro q
    have := re35_low_eq (δ := δ) (cL := cL) (cH := cH) (a := a) (d := d) hb
      ((qL + (qL + gap)) / 2) q
    rw [hBRL] at this
    rw [this, hs2]
  have eH : ∀ q c, re35R a b d cL cH δ ((qL + (qL + gap)) / 2) false q c =
      (a + d * ((qL + (qL + gap)) / 2) - b * cH) ^ 2 / (4 * b) -
        b * (q - (qL + (cH - cL) / 2)) ^ 2 +
        δ * re35G a b d cH c ((cL + cH) / 2) := by
    intro q c
    rw [re35R_sq' hb]
    simp only [saiCost, Bool.false_eq_true, ↓reduceIte]
    rw [hBRH]
  refine ⟨by linarith, hBRL, ?_, ?_, fun q hq => ?_⟩
  · have h1 := eL (qL + gap)
    have h2 : s ^ 2 ≤ gap ^ 2 := pow_le_pow_left₀ hs0 hgs 2
    have e : (qL + gap - qL) ^ 2 = gap ^ 2 := by ring
    rw [e] at h1
    have : b * (s ^ 2 - gap ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb.le (by linarith)
    linarith
  · unfold RE35HIC
    rw [← hgapdef, eH, eH, hBRH]
    constructor <;> intro H
    · have e : (qL + gap - (qL + (cH - cL) / 2)) ^ 2 = (gap - (cH - cL) / 2) ^ 2 := by ring
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_zero, e]
      linarith
    · have e : (qL + gap - (qL + (cH - cL) / 2)) ^ 2 = (gap - (cH - cL) / 2) ^ 2 := by ring
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_zero, e] at H
      linarith
  · have hw : s ^ 2 < (q - qL) ^ 2 := by
      have := eL q
      have : b * (s ^ 2 - (q - qL) ^ 2) < b * 0 := by linarith
      have := lt_of_mul_lt_mul_left this hb.le
      linarith
    have := re35_gap_le (h := (cH - cL) / 2) (by linarith) hs0 hw
    rw [eH, eH]
    have e1 : (q - (qL + (cH - cL) / 2)) ^ 2 = (q - qL - (cH - cL) / 2) ^ 2 := by ring
    have e2 : (qL + gap - (qL + (cH - cL) / 2)) ^ 2 = (gap - (cH - cL) / 2) ^ 2 := by ring
    have e3 : max ((cH - cL) / 2) s = gap := rfl
    rw [e3] at this
    rw [e1, e2]
    nlinarith

/-- **Review Exercise 35(ii)**, the least-cost separating equilibrium. The profile `re35LCSigma`
with the pessimistic beliefs `re35LCBel` is an equilibrium iff the high type's incentive
constraint `RE35HIC` holds, and then it passes the intuitive criterion (no single-crossing
condition is needed for this direction). -/
theorem review_exercise_35_ii_least_cost (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH) :
    (IsRE35MixPBE a b d cL cH δ {re35LCL a b d cL cH δ, re35LCH a b d cL cH δ}
        (re35LCSigma a b d cL cH δ) (re35LCBel a b d cL cH δ) ∧
      RE35Intuitive a b d cL cH δ {re35LCL a b d cL cH δ, re35LCH a b d cL cH δ}
        (re35LCSigma a b d cL cH δ) (re35LCBel a b d cL cH δ)) ↔ RE35HIC a b d cL cH δ := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  obtain ⟨hne, hBRL, hmim, hHIC, hdom⟩ := re35LC_facts hb hd1 hd2 hc hδ hm
  have hne' : re35LCH a b d cL cH δ ≠ re35LCL a b d cL cH δ := fun e => hne e.symm
  have hmean : re35MixMean {re35LCL a b d cL cH δ, re35LCH a b d cL cH δ}
      (re35LCSigma a b d cL cH δ) =
      (re35LCL a b d cL cH δ + re35LCH a b d cL cH δ) / 2 := by
    unfold re35MixMean re35LCSigma
    rw [Finset.sum_pair hne, Finset.sum_pair hne]
    simp only [hne, hne', ↓reduceIte, Bool.false_eq_true]
    ring
  have hbel : ∀ q, q ≠ re35LCH a b d cL cH δ →
      saiExpCost (re35LCBel a b d cL cH δ q) cL cH = cL := by
    intro q hq
    simp only [re35LCBel, hq, ↓reduceIte, re35ExpCost_one]
  have hbelH : saiExpCost (re35LCBel a b d cL cH δ (re35LCH a b d cL cH δ)) cL cH = cH := by
    simp only [re35LCBel, ↓reduceIte, re35ExpCost_zero]
  have hσL : ∀ p, 0 < re35LCSigma a b d cL cH δ true p → p = re35LCL a b d cL cH δ := by
    intro p hp
    by_contra hpne
    simp [re35LCSigma, hpne] at hp
  have hσH : ∀ p, 0 < re35LCSigma a b d cL cH δ false p → p = re35LCH a b d cL cH δ := by
    intro p hp
    by_contra hpne
    simp [re35LCSigma, hpne] at hp
  have hσH1 : 0 < re35LCSigma a b d cL cH δ false (re35LCH a b d cL cH δ) := by simp [re35LCSigma]
  have hprof : RE35MixProfile {re35LCL a b d cL cH δ, re35LCH a b d cL cH δ}
      (re35LCSigma a b d cL cH δ)
      (re35LCBel a b d cL cH δ) := by
    refine ⟨fun t p => ?_, fun t => ?_, fun p => ?_, fun p hp => ?_⟩
    · cases t <;> simp only [re35LCSigma, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;>
        norm_num
    · rw [Finset.sum_pair hne]
      cases t <;> simp [re35LCSigma, hne, hne']
    · simp only [re35LCBel]
      split_ifs <;> norm_num
    · rcases Finset.mem_insert.1 hp with rfl | hp
      · simp [re35LCBel, re35LCSigma, hne]
      · rw [Finset.mem_singleton.1 hp]
        simp [re35LCBel, re35LCSigma, hne']
  set qL := re35LCL a b d cL cH δ
  set qH := re35LCH a b d cL cH δ
  have hPBE : RE35HIC a b d cL cH δ →
      IsRE35MixPBE a b d cL cH δ {qL, qH} (re35LCSigma a b d cL cH δ)
        (re35LCBel a b d cL cH δ) := by
    intro hH
    refine (isRE35MixPBE_iff hb hd _ _ _).2 ⟨hprof, ?_⟩
    rw [hmean]
    intro t p _ hσ q
    cases t
    · rw [hσH p hσ, hbelH]
      by_cases hq : q = qH
      · rw [hq, hbelH]
      · rw [hbel q hq]
        exact (re35R_le_BR hb _ false q cL).trans (hHIC.1 hH)
    · rw [hσL p hσ, hbel qL hne]
      by_cases hq : q = qH
      · rw [hq, hbelH]
        exact hmim
      · rw [hbel q hq]
        have := re35R_le_BR (δ := δ) (cL := cL) (cH := cH) (a := a) (d := d) hb
          ((qL + qH) / 2) true q cL
        simp only [saiCost, ↓reduceIte] at this
        rwa [hBRL] at this
  constructor
  · rintro ⟨hE, _⟩
    have hx := re35Mix_dev_bound (t := false) hb hd hc.le hδ hm hE
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self qH)) hσH1
    rw [hmean, hbelH] at hx
    simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at hx
    apply hHIC.2
    rw [re35R_sq' hb, re35R_sq' hb]
    simp only [saiCost, Bool.false_eq_true, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, sub_zero]
    linarith
  · intro hH
    have hE := hPBE hH
    refine ⟨hE, ?_⟩
    rw [re35Intuitive_iff hb hd hc.le hδ hm hprof]
    intro q _ pL hpL hσL' pH hpH hσH'
    have h1 := re35Mix_clause2 hb hd hc.le hδ hm hE q hpL hσL'
    rw [hσL pL hσL', hσH pH hσH', hmean, hbel qL hne, hbelH] at *
    exact ⟨hdom q, fun _ => h1⟩

/-- The separating continuation payoff `re35W` of `ReviewExercises` is `re35G` against a rival at
the prior mean plus the constant variance term (the rival's type is revealed). -/
theorem re35W_eq (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (t t' : Bool) :
    re35W a b d cL cH t t' =
      re35G a b d (saiCost cL cH t) (saiCost cL cH t') ((cL + cH) / 2) +
        (2 * b ^ 2 * d / (4 * b ^ 2 - d ^ 2)) ^ 2 / (4 * b) * ((cH - cL) / 2) ^ 2 := by
  obtain ⟨D, hD⟩ : ∃ D, D = 4 * b ^ 2 - d ^ 2 := ⟨_, rfl⟩
  have hD0 : D ≠ 0 := by rw [hD]; linarith
  unfold re35W
  rw [saiProfit_saiBR hb, saiProfit_saiBR hb, re35G_eq hb]
  generalize saiCost cL cH t = c
  generalize saiCost cL cH t' = c'
  unfold re35P2
  rw [← hD]
  field_simp
  ring

/-- **Review Exercise 35(ii)**, the least-cost separating equilibrium is a separating PBE in the
sense of `IsRE35SepPBE` (with the beliefs `re35Bel`) whenever `RE35HIC` holds. -/
theorem review_exercise_35_ii_least_cost_sep (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH)
    (hH : RE35HIC a b d cL cH δ) :
    IsRE35SepPBE a b d cL cH δ
      (fun t => if t then re35LCL a b d cL cH δ else re35LCH a b d cL cH δ)
      (re35Bel fun t => if t then re35LCL a b d cL cH δ else re35LCH a b d cL cH δ) := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  obtain ⟨hne, hBRL, hmim, hHIC, -⟩ := re35LC_facts hb hd1 hd2 hc hδ hm
  have hH' := hHIC.1 hH
  set K := (2 * b ^ 2 * d / (4 * b ^ 2 - d ^ 2)) ^ 2 / (4 * b) * ((cH - cL) / 2) ^ 2
  refine review_exercise_35_ii_suff hb ?_ ?_ ?_ ?_
  · simp only [↓reduceIte, Bool.false_eq_true]
    exact hBRL.symm
  · simpa using hne
  · unfold RE35NoMimic
    rw [re35Interim_eq, re35Interim_eq, re35W_eq hb hd, re35W_eq hb hd]
    simp only [↓reduceIte, Bool.false_eq_true, saiCost]
    unfold re35R at hmim
    simp only [saiCost, ↓reduceIte] at hmim
    linarith [mul_add δ (re35G a b d cL cH ((cL + cH) / 2)) K,
      mul_add δ (re35G a b d cL cL ((cL + cH) / 2)) K]
  · rw [re35Interim_eq, re35Interim_eq, re35W_eq hb hd, re35W_eq hb hd]
    simp only [↓reduceIte, Bool.false_eq_true, saiCost]
    unfold re35R at hH'
    simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at hH'
    linarith [mul_add δ (re35G a b d cH cL ((cL + cH) / 2)) K,
      mul_add δ (re35G a b d cH cH ((cL + cH) / 2)) K]

/-! ### Instances -/

/-- **Review Exercise 35(ii)**, a semi-separating (hybrid) equilibrium: `a = b = 1`, `d = 1/2`,
`c_L = 0`, `c_H = 1/10`, `δ = 2025/2428`. The low type charges its one-period best response
`163/240` (revealing itself) or the high type's price `35/48` with probability `1/2` each; the
high type charges `35/48`, its one-period best response to the mean price `43/60`; the posterior
after `35/48` is `1/3`. It fails the intuitive criterion. -/
theorem review_exercise_35_ii_hybrid_instance :
    IsRE35MixPBE 1 1 (1 / 2) 0 (1 / 10) (2025 / 2428) {163 / 240, 35 / 48}
        (re35HybSigma (1 / 2) (163 / 240) (35 / 48)) (re35HybBel (1 / 2) (35 / 48)) ∧
      ¬ RE35Intuitive 1 1 (1 / 2) 0 (1 / 10) (2025 / 2428) {163 / 240, 35 / 48}
        (re35HybSigma (1 / 2) (163 / 240) (35 / 48)) (re35HybBel (1 / 2) (35 / 48)) := by
  have hE : IsRE35MixPBE 1 1 (1 / 2) 0 (1 / 10) (2025 / 2428) {163 / 240, 35 / 48}
      (re35HybSigma (1 / 2) (163 / 240) (35 / 48)) (re35HybBel (1 / 2) (35 / 48)) := by
    refine review_exercise_35_ii_hybrid_suff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_ ?_
    · norm_num [saiBR]
    · norm_num [re35R, re35G, saiProfit, saiBR, re35P2, saiCost, saiExpCost]
    · norm_num [re35R, re35G, saiProfit, saiBR, re35P2, saiCost, saiExpCost]
  refine ⟨hE, fun hI => ?_⟩
  have hne : (163 / 240 : ℝ) ≠ 35 / 48 := by norm_num
  have := review_exercise_35_ii_shared_intuitive (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [re35X, re35P2]) hE hI
    (p := 35 / 48) (by simp) (by norm_num [re35HybSigma]) (by norm_num [re35HybSigma])
  simp only [re35MixMean, Finset.sum_pair hne] at this
  norm_num [re35Y, re35Kap, re35E, re35X, re35P2, saiBR, re35HybSigma, re35HybBel,
    saiExpCost] at this

/-- **Review Exercise 35(ii)**, the selection at work: `a = b = 1`, `d = 1/2`, `c_L = 0`,
`c_H = 1/10`, `δ = 80/81`. The single-crossing condition `RE35SC` holds, the least-cost gap is
`1/15 > (c_H − c_L)/2` (the high type distorts upwards), the least-cost separating prices are
`61/90` and `67/90`, the least-cost profile is an equilibrium passing the intuitive criterion, and
every equilibrium passing the criterion has these prices (so the pooling equilibria that exist at
these parameters, as in `review_exercise_35_ii_pool_instance`, are eliminated). -/
theorem review_exercise_35_ii_intuitive_instance :
    RE35SC 1 1 (1 / 2) 0 (1 / 10) (80 / 81) ∧
      re35LCL 1 1 (1 / 2) 0 (1 / 10) (80 / 81) = 61 / 90 ∧
      re35LCH 1 1 (1 / 2) 0 (1 / 10) (80 / 81) = 67 / 90 ∧
      (IsRE35MixPBE 1 1 (1 / 2) 0 (1 / 10) (80 / 81)
          {re35LCL 1 1 (1 / 2) 0 (1 / 10) (80 / 81), re35LCH 1 1 (1 / 2) 0 (1 / 10) (80 / 81)}
          (re35LCSigma 1 1 (1 / 2) 0 (1 / 10) (80 / 81))
          (re35LCBel 1 1 (1 / 2) 0 (1 / 10) (80 / 81)) ∧
        RE35Intuitive 1 1 (1 / 2) 0 (1 / 10) (80 / 81)
          {re35LCL 1 1 (1 / 2) 0 (1 / 10) (80 / 81), re35LCH 1 1 (1 / 2) 0 (1 / 10) (80 / 81)}
          (re35LCSigma 1 1 (1 / 2) 0 (1 / 10) (80 / 81))
          (re35LCBel 1 1 (1 / 2) 0 (1 / 10) (80 / 81))) ∧
      ∀ (S : Finset ℝ) (σ : Bool → ℝ → ℝ) (μ : ℝ → ℝ),
        IsRE35MixPBE 1 1 (1 / 2) 0 (1 / 10) (80 / 81) S σ μ →
        RE35Intuitive 1 1 (1 / 2) 0 (1 / 10) (80 / 81) S σ μ →
        (61 / 90 : ℝ) ∈ S ∧ (67 / 90 : ℝ) ∈ S ∧ σ true (61 / 90) = 1 ∧ σ false (67 / 90) = 1 := by
  have hsq : √((80 / 81 : ℝ) * (re35G 1 1 (1 / 2) 0 (1 / 10) ((0 + 1 / 10) / 2) -
      re35G 1 1 (1 / 2) 0 0 ((0 + 1 / 10) / 2)) / 1) = 1 / 15 := by
    rw [show (80 / 81 : ℝ) * (re35G 1 1 (1 / 2) 0 (1 / 10) ((0 + 1 / 10) / 2) -
      re35G 1 1 (1 / 2) 0 0 ((0 + 1 / 10) / 2)) / 1 = (1 / 15) ^ 2 by
        norm_num [re35G, saiProfit, saiBR, re35P2]]
    exact Real.sqrt_sq (by norm_num)
  have hgap : re35Gap 1 1 (1 / 2) 0 (1 / 10) (80 / 81) = 1 / 15 := by
    unfold re35Gap
    rw [hsq]
    norm_num
  have hLCL : re35LCL 1 1 (1 / 2) 0 (1 / 10) (80 / 81) = 61 / 90 := by
    unfold re35LCL
    rw [hgap]
    norm_num
  have hLCH : re35LCH 1 1 (1 / 2) 0 (1 / 10) (80 / 81) = 67 / 90 := by
    unfold re35LCH
    rw [hLCL, hgap]
    norm_num
  have hSC : RE35SC 1 1 (1 / 2) 0 (1 / 10) (80 / 81) :=
    re35SC_of (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [re35X, re35P2])
      (by norm_num [re35Kap, re35Y, re35E, re35X, re35P2])
      (by norm_num [re35G, saiProfit, saiBR, re35P2, re35Y, re35Kap, re35E, re35X])
  have hHIC : RE35HIC 1 1 (1 / 2) 0 (1 / 10) (80 / 81) := by
    unfold RE35HIC
    rw [hgap]
    norm_num [re35G, saiProfit, saiBR, re35P2]
  refine ⟨hSC, hLCL, hLCH, (review_exercise_35_ii_least_cost (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [re35X, re35P2])).2 hHIC,
    fun S σ μ hE hI => ?_⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := review_exercise_35_ii_intuitive (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [re35X, re35P2]) hSC
    hE hI
  rw [hLCL] at h1 h3
  rw [hLCH] at h2 h4
  exact ⟨h1, h2, h3, h4⟩

/-- **Review Exercise 35(ii)**, uniqueness fails without single crossing: `a = b = 1`, `d = 1`,
`c_L = 0`, `c_H = 1/2`, `δ = 16`. Pooling at `3` (with the pessimistic beliefs) is an equilibrium
that passes the intuitive criterion, and so is the least-cost separating equilibrium (gap `√3`):
two equilibrium outcomes pass the criterion, and `RE35SC` fails. -/
theorem review_exercise_35_ii_intuitive_counter :
    (IsRE35MixPBE 1 1 1 0 (1 / 2) 16 {3} (fun _ _ => 1) (re35PoolBel 3) ∧
        RE35Intuitive 1 1 1 0 (1 / 2) 16 {3} (fun _ _ => 1) (re35PoolBel 3)) ∧
      (IsRE35MixPBE 1 1 1 0 (1 / 2) 16
          {re35LCL 1 1 1 0 (1 / 2) 16, re35LCH 1 1 1 0 (1 / 2) 16}
          (re35LCSigma 1 1 1 0 (1 / 2) 16) (re35LCBel 1 1 1 0 (1 / 2) 16) ∧
        RE35Intuitive 1 1 1 0 (1 / 2) 16
          {re35LCL 1 1 1 0 (1 / 2) 16, re35LCH 1 1 1 0 (1 / 2) 16}
          (re35LCSigma 1 1 1 0 (1 / 2) 16) (re35LCBel 1 1 1 0 (1 / 2) 16)) ∧
      ¬ RE35SC 1 1 1 0 (1 / 2) 16 := by
  have hm : 0 ≤ re35X 1 1 1 0 (1 / 2) 0 (1 / 2) := by norm_num [re35X, re35P2]
  have hEp : IsRE35MixPBE 1 1 1 0 (1 / 2) 16 {3} (fun _ _ => 1) (re35PoolBel 3) :=
    re35Pool_sufficient (by norm_num) (by norm_num) (fun t => by
      cases t <;> norm_num [re35G, saiProfit, saiBR, re35P2, saiCost])
  have hIp : RE35Intuitive 1 1 1 0 (1 / 2) 16 {3} (fun _ _ => 1) (re35PoolBel 3) :=
    (review_exercise_35_ii_pool_intuitive_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hm hEp).2
      (by norm_num [re35Y, re35Kap, re35E, re35X, re35P2, saiBR])
  have h3 : (0 : ℝ) ≤ 3 := by norm_num
  have hsq : √((16 : ℝ) * (re35G 1 1 1 0 (1 / 2) ((0 + 1 / 2) / 2) -
      re35G 1 1 1 0 0 ((0 + 1 / 2) / 2)) / 1) = √3 := by
    congr 1
    norm_num [re35G, saiProfit, saiBR, re35P2]
  have hgap : re35Gap 1 1 1 0 (1 / 2) 16 = √3 := by
    unfold re35Gap
    rw [hsq]
    apply max_eq_right
    nlinarith [Real.sq_sqrt h3, Real.sqrt_nonneg 3]
  have hHIC : RE35HIC 1 1 1 0 (1 / 2) 16 := by
    unfold RE35HIC
    rw [hgap]
    norm_num [re35G, saiProfit, saiBR, re35P2]
    nlinarith [Real.sq_sqrt h3, Real.sqrt_nonneg 3]
  refine ⟨⟨hEp, hIp⟩, (review_exercise_35_ii_least_cost (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hm).2 hHIC, fun hSC => ?_⟩
  have h := (review_exercise_35_ii_intuitive (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hm hSC hEp hIp).1
  rw [Finset.mem_singleton] at h
  unfold re35LCL at h
  rw [hgap] at h
  norm_num at h
  nlinarith [Real.sq_sqrt h3, Real.sqrt_nonneg 3]

end TIO.InformationStrategicBehavior

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Review Exercise 35(ii): the support of an equilibrium is finite

Tirole, Review Exercise 35(ii), p. 470. Pointwise facts about the reduced first-period problem
`re35R` that bound the number of prices an equilibrium can use.

* Three distinct (price, reputation) pairs between which BOTH types are indifferent, the low
  type doing at least as well as with its one-period best response and the worst reputation, do
  not exist (`re35_three_shared`). The two indifferences force a common index `ψ` and then pin the
  discount factor to `δ = 1` and the low type's distortion to its second-period margin, which is
  incompatible with the low type's no-deviation bound (its margin at the worst reputation is
  positive).
* Three distinct prices at the same distance from a point do not exist (`re35_three_equidist`).
* Consequently every symmetric equilibrium uses at most two shared prices
  (`review_exercise_35_ii_shared_le_two`), at most two prices played only by the high type
  (`review_exercise_35_ii_high_only_le_two`) and at most one played only by the low type, so at
  most five prices in all (`review_exercise_35_ii_support_card`).
-/

namespace TIO.InformationStrategicBehavior

open TIO.ShortRunPriceCompetition Finset

variable {a b d cL cH δ : ℝ}

/-- Two (price, reputation) pairs between which both types are indifferent have the same index
`ψ`; in terms of the low type's margins, `δ (X_L(c₂) − X_L(c₁)) = 2b (p₂ − p₁)`. -/
theorem re35_shared_psi_X (hb : 0 < b) (hc : cL < cH) (m : ℝ) {p₁ p₂ c₁ c₂ : ℝ}
    (hL : re35R a b d cL cH δ m true p₂ c₂ = re35R a b d cL cH δ m true p₁ c₁)
    (hH : re35R a b d cL cH δ m false p₂ c₂ = re35R a b d cL cH δ m false p₁ c₁) :
    δ * (re35X a b d cL cH c₂ cL - re35X a b d cL cH c₁ cL) = 2 * b * (p₂ - p₁) := by
  have e1 := re35R_diff (δ := δ) (cL := cL) (cH := cH) (a := a) (d := d) hb m p₁ c₁
  have e2 := re35R_diff (δ := δ) (cL := cL) (cH := cH) (a := a) (d := d) hb m p₂ c₂
  have h : (cH - cL) * re35Psi a b d cL cH δ m p₂ c₂ =
      (cH - cL) * re35Psi a b d cL cH δ m p₁ c₁ := by linarith
  have hψ := mul_left_cancel₀ (by linarith : cH - cL ≠ 0) h
  have t1 := re35X_true_false (a := a) (b := b) (d := d) (cL := cL) (cH := cH) c₁
  have t2 := re35X_true_false (a := a) (b := b) (d := d) (cL := cL) (cH := cH) c₂
  have t1' : re35X a b d cL cH c₁ cH = re35X a b d cL cH c₁ cL - b * (cH - cL) := by linarith
  have t2' : re35X a b d cL cH c₂ cH = re35X a b d cL cH c₂ cL - b * (cH - cL) := by linarith
  unfold re35Psi at hψ
  rw [t1', t2'] at hψ
  linear_combination -2 * hψ

/-- The low type's indifference between two pairs, multiplied out:
`δ (X₂² − X₁²) = 4b² ((p₂ − B)² − (p₁ − B)²)`, `B = BR_L(m)`. -/
theorem re35_low_indiff_X (hb : 0 < b) (m : ℝ) {p₁ p₂ c₁ c₂ : ℝ}
    (hL : re35R a b d cL cH δ m true p₂ c₂ = re35R a b d cL cH δ m true p₁ c₁) :
    δ * (re35X a b d cL cH c₂ cL ^ 2 - re35X a b d cL cH c₁ cL ^ 2) =
      4 * b ^ 2 * ((p₂ - saiBR a b d cL m) ^ 2 - (p₁ - saiBR a b d cL m) ^ 2) := by
  rw [re35R_sq hb, re35R_sq hb] at hL
  simp only [saiCost, ↓reduceIte] at hL
  have h4 : δ * (re35X a b d cL cH c₂ cL ^ 2 / (4 * b)) -
      δ * (re35X a b d cL cH c₁ cL ^ 2 / (4 * b)) =
      b * ((p₂ - saiBR a b d cL m) ^ 2 - (p₁ - saiBR a b d cL m) ^ 2) := by linarith
  have e : δ * (re35X a b d cL cH c₂ cL ^ 2 - re35X a b d cL cH c₁ cL ^ 2) =
      4 * b * (δ * (re35X a b d cL cH c₂ cL ^ 2 / (4 * b)) -
        δ * (re35X a b d cL cH c₁ cL ^ 2 / (4 * b))) := by
    field_simp
  rw [e, h4]
  ring

/-- For two distinct pairs between which both types are indifferent,
`2 X_L(c₁) + (X_L(c₂) − X_L(c₁)) = 2b ((p₂ − p₁) + 2 (p₁ − BR_L(m)))`. -/
theorem re35_shared_pair (hb : 0 < b) (hc : cL < cH) (m : ℝ) {p₁ p₂ c₁ c₂ : ℝ}
    (hne : p₁ ≠ p₂)
    (hL : re35R a b d cL cH δ m true p₂ c₂ = re35R a b d cL cH δ m true p₁ c₁)
    (hH : re35R a b d cL cH δ m false p₂ c₂ = re35R a b d cL cH δ m false p₁ c₁) :
    2 * re35X a b d cL cH c₁ cL + (re35X a b d cL cH c₂ cL - re35X a b d cL cH c₁ cL) =
      2 * b * ((p₂ - p₁) + 2 * (p₁ - saiBR a b d cL m)) := by
  have hψ := re35_shared_psi_X hb hc m hL hH
  have hI := re35_low_indiff_X hb m hL
  have hmul : (p₂ - p₁) * (2 * b) * (2 * re35X a b d cL cH c₁ cL +
      (re35X a b d cL cH c₂ cL - re35X a b d cL cH c₁ cL) -
      2 * b * ((p₂ - p₁) + 2 * (p₁ - saiBR a b d cL m))) = 0 := by
    linear_combination hI - (re35X a b d cL cH c₁ cL + re35X a b d cL cH c₂ cL) * hψ
  rcases mul_eq_zero.1 hmul with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd (by linarith : p₁ = p₂) hne
    · linarith
  · linarith

/-- **Review Exercise 35(ii)**, at most two shared prices (pointwise). There are no three distinct
prices `p₁ p₂ p₃` with reputations `c₁ c₂ c₃` between which both types are indifferent and at
which the low type does at least as well as with its one-period best response and the worst
reputation (`c_L < c_H`, nonnegative margins; no condition on `δ` or `d`). -/
theorem re35_three_shared (hb : 0 < b) (hc : cL < cH)
    (hm : 0 ≤ re35X a b d cL cH cL cH) (m : ℝ) {p₁ p₂ p₃ c₁ c₂ c₃ : ℝ}
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hL2 : re35R a b d cL cH δ m true p₂ c₂ = re35R a b d cL cH δ m true p₁ c₁)
    (hL3 : re35R a b d cL cH δ m true p₃ c₃ = re35R a b d cL cH δ m true p₁ c₁)
    (hH2 : re35R a b d cL cH δ m false p₂ c₂ = re35R a b d cL cH δ m false p₁ c₁)
    (hH3 : re35R a b d cL cH δ m false p₃ c₃ = re35R a b d cL cH δ m false p₁ c₁)
    (hB : re35R a b d cL cH δ m true (saiBR a b d cL m) cL ≤
      re35R a b d cL cH δ m true p₁ c₁) : False := by
  have E2 := re35_shared_pair hb hc m h12 hL2 hH2
  have E3 := re35_shared_pair hb hc m h13 hL3 hH3
  have P2 := re35_shared_psi_X hb hc m hL2 hH2
  have P3 := re35_shared_psi_X hb hc m hL3 hH3
  set X₁ := re35X a b d cL cH c₁ cL
  set X₂ := re35X a b d cL cH c₂ cL
  set X₃ := re35X a b d cL cH c₃ cL
  set B := saiBR a b d cL m with hBdef
  -- `δ = 1`
  have hw : X₂ - X₃ = 2 * b * (p₂ - p₃) := by linarith
  have hw0 : X₂ - X₃ ≠ 0 := by
    rw [hw]; exact mul_ne_zero (by positivity) (sub_ne_zero.2 h23)
  have hδ1 : δ = 1 := by
    have : δ * (X₂ - X₃) = 1 * (X₂ - X₃) := by linarith
    exact mul_right_cancel₀ hw0 this
  subst hδ1
  have hX1 : X₁ = 2 * b * (p₁ - B) := by linarith
  -- the low type's bound
  rw [re35R_sq hb, re35R_sq hb] at hB
  simp only [saiCost, ↓reduceIte, ← hBdef, sub_self] at hB
  have hX0 : 0 < re35X a b d cL cH cL cL := by
    rw [re35X_true_false]
    have : 0 < b * (cH - cL) := mul_pos hb (by linarith)
    linarith
  have h4b : 0 < 4 * b := by linarith
  have hsq : re35X a b d cL cH cL cL ^ 2 / (4 * b) ≤ 0 := by
    have e : X₁ ^ 2 / (4 * b) = b * (p₁ - B) ^ 2 := by rw [hX1]; field_simp; ring
    have : (0:ℝ) ^ 2 = 0 := by norm_num
    linarith
  have := div_pos (pow_pos hX0 2) h4b
  linarith

/-- Three distinct reals are never at the same distance from a point. -/
theorem re35_three_equidist {B p₁ p₂ p₃ : ℝ} (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (e2 : (p₂ - B) ^ 2 = (p₁ - B) ^ 2) (e3 : (p₃ - B) ^ 2 = (p₁ - B) ^ 2) : False := by
  have f2 : (p₂ - p₁) * (p₂ + p₁ - 2 * B) = 0 := by linear_combination e2
  have f3 : (p₃ - p₁) * (p₃ + p₁ - 2 * B) = 0 := by linear_combination e3
  rcases mul_eq_zero.1 f2 with h | h
  · exact h12 (by linarith)
  rcases mul_eq_zero.1 f3 with h' | h'
  · exact h13 (by linarith)
  exact h23 (by linarith)

/-- A set without three distinct elements is contained in a finset with at most two
elements. -/
theorem re35_set_le_two {T : Set ℝ}
    (h : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ y → x ≠ z → y ≠ z → False) :
    ∃ F : Finset ℝ, F.card ≤ 2 ∧ T ⊆ ↑F := by
  classical
  by_cases hT : T = ∅
  · exact ⟨∅, by simp, by simp [hT]⟩
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hT
  by_cases hT' : T ⊆ {x}
  · exact ⟨{x}, by simp, by simpa using hT'⟩
  obtain ⟨y, hy, hyx⟩ := Set.not_subset.1 hT'
  have hyx' : y ≠ x := hyx
  refine ⟨{x, y}, (Finset.card_insert_le _ _).trans (by simp), fun z hz => ?_⟩
  by_contra hzF
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or] at hzF
  exact h x hx y hy z hz (Ne.symm hyx') (Ne.symm hzF.1) (Ne.symm hzF.2)

/-- A set with at most one element is contained in a finset with at most one element. -/
theorem re35_set_le_one {T : Set ℝ} {x₀ : ℝ} (h : ∀ x ∈ T, x = x₀) :
    ∃ F : Finset ℝ, F.card ≤ 1 ∧ T ⊆ ↑F :=
  ⟨{x₀}, by simp, fun x hx => by simp [h x hx]⟩

/-- **Review Exercise 35(ii)**, support structure: a symmetric equilibrium has no three distinct
prices played by both types. -/
theorem review_exercise_35_ii_shared_le_two (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2)
    (hc : cL < cH) (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH) {S : Finset ℝ}
    {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ} (hE : IsRE35MixPBE a b d cL cH δ S σ μ)
    {p₁ p₂ p₃ : ℝ} (h1 : p₁ ∈ S) (h2 : p₂ ∈ S) (h3 : p₃ ∈ S)
    (hL1 : 0 < σ true p₁) (hL2 : 0 < σ true p₂) (hL3 : 0 < σ true p₃)
    (hH1 : 0 < σ false p₁) (hH2 : 0 < σ false p₂) (hH3 : 0 < σ false p₃)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) : False := by
  obtain ⟨h, hIC⟩ := (isRE35MixPBE_iff hb hd S σ μ).1 hE
  have hmem := re35ExpCost_mem hc.le (h.2.2.1 (saiBR a b d cL (re35MixMean S σ))).1
    (h.2.2.1 (saiBR a b d cL (re35MixMean S σ))).2
  have hB := (re35R_mono (δ := δ) hb hd hc.le hδ hm (re35MixMean S σ) true
    (saiBR a b d cL (re35MixMean S σ)) le_rfl hmem.1).trans
    (hIC true p₁ h1 hL1 (saiBR a b d cL (re35MixMean S σ)))
  exact re35_three_shared hb hc hm _ h12 h13 h23
    (re35Mix_indiff hb hd hE h2 hL2 h1 hL1) (re35Mix_indiff hb hd hE h3 hL3 h1 hL1)
    (re35Mix_indiff hb hd hE h2 hH2 h1 hH1) (re35Mix_indiff hb hd hE h3 hH3 h1 hH1) hB

/-- **Review Exercise 35(ii)**, support structure: a symmetric equilibrium has no three distinct
prices played only by the high type. -/
theorem review_exercise_35_ii_high_only_le_two (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2)
    {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ} (hE : IsRE35MixPBE a b d cL cH δ S σ μ)
    {p₁ p₂ p₃ : ℝ} (h1 : p₁ ∈ S) (h2 : p₂ ∈ S) (h3 : p₃ ∈ S)
    (hL1 : σ true p₁ = 0) (hL2 : σ true p₂ = 0) (hL3 : σ true p₃ = 0)
    (hH1 : 0 < σ false p₁) (hH2 : 0 < σ false p₂) (hH3 : 0 < σ false p₃)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) : False :=
  re35_three_equidist h12 h13 h23
    (review_exercise_35_ii_high_only hb hd hE h2 hL2 hH2 h1 hL1 hH1)
    (review_exercise_35_ii_high_only hb hd hE h3 hL3 hH3 h1 hL1 hH1)

/-- **Review Exercise 35(ii)**, the support of every symmetric equilibrium has at most five
prices: at most one played only by the low type, at most two only by the high type and at most
two by both (`c_L < c_H`, `δ ≥ 0`, nonnegative margins). -/
theorem review_exercise_35_ii_support_card (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH) {S : Finset ℝ}
    {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ} (hE : IsRE35MixPBE a b d cL cH δ S σ μ) :
    (S.filter fun p => 0 < σ true p ∨ 0 < σ false p).card ≤ 5 := by
  classical
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  have hσ := hE.1.1
  set SL := S.filter fun p => 0 < σ true p ∧ σ false p = 0
  set SH := S.filter fun p => σ true p = 0 ∧ 0 < σ false p
  set SS := S.filter fun p => 0 < σ true p ∧ 0 < σ false p
  have hsub : (S.filter fun p => 0 < σ true p ∨ 0 < σ false p) ⊆ SL ∪ SH ∪ SS := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    obtain ⟨hpS, hp⟩ := hp
    simp only [SL, SH, SS, Finset.mem_union, Finset.mem_filter]
    rcases (hσ true p).lt_or_eq with hT | hT <;> rcases (hσ false p).lt_or_eq with hF | hF
    · exact Or.inr ⟨hpS, hT, hF⟩
    · exact Or.inl (Or.inl ⟨hpS, hT, hF.symm⟩)
    · exact Or.inl (Or.inr ⟨hpS, hT.symm, hF⟩)
    · rcases hp with hp | hp <;> linarith
  have cL1 : SL.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [SL, Finset.mem_filter] at hx hy
    rw [review_exercise_35_ii_low_only hb hd hc.le hδ hm hE hx.1 hx.2.1 hx.2.2,
      review_exercise_35_ii_low_only hb hd hc.le hδ hm hE hy.1 hy.2.1 hy.2.2]
  have cH2 : SH.card ≤ 2 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 hlt
    simp only [SH, Finset.mem_filter] at hx hy hz
    exact review_exercise_35_ii_high_only_le_two hb hd hE hx.1 hy.1 hz.1 hx.2.1 hy.2.1 hz.2.1
      hx.2.2 hy.2.2 hz.2.2 hxy hxz hyz
  have cS2 : SS.card ≤ 2 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 hlt
    simp only [SS, Finset.mem_filter] at hx hy hz
    exact review_exercise_35_ii_shared_le_two hb hd hc hδ hm hE hx.1 hy.1 hz.1 hx.2.1 hy.2.1
      hz.2.1 hx.2.2 hy.2.2 hz.2.2 hxy hxz hyz
  calc _ ≤ (SL ∪ SH ∪ SS).card := Finset.card_le_card hsub
    _ ≤ (SL ∪ SH).card + SS.card := Finset.card_union_le _ _
    _ ≤ SL.card + SH.card + SS.card := by
        have := Finset.card_union_le SL SH; omega
    _ ≤ 5 := by omega

end TIO.InformationStrategicBehavior

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Review Exercise 35(ii): existence of hybrid equilibria

Tirole, Review Exercise 35(ii), p. 470. A hybrid (semi-separating) equilibrium is a symmetric
equilibrium (`IsRE35MixPBE`) with a price played by both types and a price played by one type
only (`IsRE35Hybrid`).

* **Exact characterisation** (`review_exercise_35_ii_hybrid_iff`, for `δ > 0`, `d ≠ 0`): a
  hybrid equilibrium exists iff `RE35HybCond` holds: there are a high-type distortion `x` and an
  interior reputation `c ∈ (c_L, c_H)` such that both types prefer the shared price (with
  reputation `c`) to their one-period best responses with the worst reputation, and either
  `c > c̄` and the low type is indifferent with its revealed best response (`re35HybEL`), or
  `c < c̄` and a revealed high-type price exists that the high type finds as good and the low
  type does not mimic (`re35HybHO`), or `c = c̄` and both. Necessity (no condition on `δ`, `d`)
  uses the support structure and the martingale property of posteriors
  (`re35Hybrid_necessary`); sufficiency builds a three-price equilibrium
  (`re35_hyb3_pbe`, `re35Hybrid_sufficient`); the mean price is never an obstruction because
  the fixed point `m = BR_H(m) + offset` always has a solution.
* **Nonexistence.** If `2δ (ΔG_L + ΔG_H) < b ((c_H − c_L)/2)²` no equilibrium has a shared price
  (`review_exercise_35_ii_no_shared`), so there is no hybrid and no pooling equilibrium; instance
  `review_exercise_35_ii_no_hybrid_instance`. Existence instance:
  `review_exercise_35_ii_hybrid_exists_instance`.
-/

namespace TIO.InformationStrategicBehavior

open TIO.ShortRunPriceCompetition Finset

variable {a b d cL cH δ : ℝ}

/-- A hybrid (semi-separating) symmetric equilibrium: an equilibrium with a price played by both
types and a price played by only one type. -/
def IsRE35Hybrid (a b d cL cH δ : ℝ) (S : Finset ℝ) (σ : Bool → ℝ → ℝ) (μ : ℝ → ℝ) : Prop :=
  IsRE35MixPBE a b d cL cH δ S σ μ ∧ (∃ p ∈ S, 0 < σ true p ∧ 0 < σ false p) ∧
    ∃ p ∈ S, (0 < σ true p ∧ σ false p = 0) ∨ (σ true p = 0 ∧ 0 < σ false p)

/-- The low type's second-period payoff at reputation `c` (rival at the prior mean). -/
noncomputable def re35GL (a b d cL cH c : ℝ) : ℝ := re35G a b d cL c ((cL + cH) / 2)

/-- The high type's second-period payoff at reputation `c` (rival at the prior mean). -/
noncomputable def re35GH (a b d cL cH c : ℝ) : ℝ := re35G a b d cH c ((cL + cH) / 2)

/-- The low type is indifferent between the shared price (distortion `x` of the high type,
reputation `c`) and its revealed one-period best response. -/
def re35HybEL (a b d cL cH δ x c : ℝ) : Prop :=
  b * (x + (cH - cL) / 2) ^ 2 = δ * (re35GL a b d cL cH c - re35GL a b d cL cH cL)

/-- A revealed price of the high type (distortion `y`) that the high type finds as good as the
shared price and the low type does not mimic. -/
def re35HybHO (a b d cL cH δ x c : ℝ) : Prop :=
  ∃ y, b * y ^ 2 = b * x ^ 2 + δ * (re35GH a b d cL cH cH - re35GH a b d cL cH c) ∧
    b * (x + (cH - cL) / 2) ^ 2 + δ * (re35GL a b d cL cH cH - re35GL a b d cL cH c) ≤
      b * (y + (cH - cL) / 2) ^ 2

/-- **The existence condition for hybrid equilibria.** -/
def RE35HybCond (a b d cL cH δ : ℝ) : Prop :=
  ∃ x c, cL < c ∧ c < cH ∧
    b * x ^ 2 ≤ δ * (re35GH a b d cL cH c - re35GH a b d cL cH cL) ∧
    b * (x + (cH - cL) / 2) ^ 2 ≤ δ * (re35GL a b d cL cH c - re35GL a b d cL cH cL) ∧
    (((cL + cH) / 2 < c ∧ re35HybEL a b d cL cH δ x c) ∨
      (c < (cL + cH) / 2 ∧ re35HybHO a b d cL cH δ x c) ∨
      (c = (cL + cH) / 2 ∧ re35HybEL a b d cL cH δ x c ∧ re35HybHO a b d cL cH δ x c))

/-- The reduced payoffs in terms of the distance to the high type's best response `B`. -/
theorem re35R_offsets (hb : 0 < b) {m B : ℝ} (hB : saiBR a b d cH m = B) (q c : ℝ) :
    re35R a b d cL cH δ m true q c = (a + d * m - b * cL) ^ 2 / (4 * b) -
        b * (q - B + (cH - cL) / 2) ^ 2 + δ * re35GL a b d cL cH c ∧
      re35R a b d cL cH δ m false q c = (a + d * m - b * cH) ^ 2 / (4 * b) -
        b * (q - B) ^ 2 + δ * re35GH a b d cL cH c := by
  have hL : saiBR a b d cL m = B - (cH - cL) / 2 := by
    have := re35BR_sub (a := a) (d := d) (cL := cL) (cH := cH) hb m; linarith
  rw [re35R_sq' hb, re35R_sq' hb]
  simp only [saiCost, ↓reduceIte, Bool.false_eq_true, hL, hB, re35GL, re35GH]
  exact ⟨by ring, trivial⟩

/-- The second-period payoffs are strictly increasing in the reputation on `[c_L, c_H]` when
`d ≠ 0`. -/
theorem re35G_strict_mono (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hd0 : d ≠ 0) (hc : cL ≤ cH)
    (hm : 0 ≤ re35X a b d cL cH cL cH) (t : Bool) {c₁ c₂ : ℝ} (h1 : cL ≤ c₁) (h12 : c₁ < c₂) :
    re35G a b d (saiCost cL cH t) c₁ ((cL + cH) / 2) <
      re35G a b d (saiCost cL cH t) c₂ ((cL + cH) / 2) := by
  rw [re35G_eq_X hb, re35G_eq_X hb]
  have hX := re35X_nonneg hb hd hc hm h1 t
  have hs := re35X_sub (cL := cL) (cH := cH) (a := a) hd c₁ c₂ (saiCost cL cH t)
  have he := mul_pos (re35E_pos hb hd hd0) (sub_pos.2 h12)
  have hsq : re35X a b d cL cH c₁ (saiCost cL cH t) ^ 2 <
      re35X a b d cL cH c₂ (saiCost cL cH t) ^ 2 := by nlinarith
  exact div_lt_div_of_pos_right hsq (by linarith)

/-! ### Necessity -/

/-- In an equilibrium, a shared price gives the two worst-belief bounds of `RE35HybCond`. -/
theorem re35Hyb_shared_bounds (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL < cH)
    (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH) {S : Finset ℝ} {σ : Bool → ℝ → ℝ}
    {μ : ℝ → ℝ} (hE : IsRE35MixPBE a b d cL cH δ S σ μ) {p : ℝ} (hp : p ∈ S)
    (hL : 0 < σ true p) (hH : 0 < σ false p) :
    cL < saiExpCost (μ p) cL cH ∧ saiExpCost (μ p) cL cH < cH ∧
      b * (p - saiBR a b d cH (re35MixMean S σ)) ^ 2 ≤
        δ * (re35GH a b d cL cH (saiExpCost (μ p) cL cH) - re35GH a b d cL cH cL) ∧
      b * (p - saiBR a b d cH (re35MixMean S σ) + (cH - cL) / 2) ^ 2 ≤
        δ * (re35GL a b d cL cH (saiExpCost (μ p) cL cH) - re35GL a b d cL cH cL) := by
  have hμ := re35Mix_shared_mu hE.1 hp hL hH
  have h1 := re35Mix_dev_bound (t := false) hb hd hc.le hδ hm hE hp hH
  have h2 := re35Mix_dev_bound (t := true) hb hd hc.le hδ hm hE hp hL
  have hBR := re35BR_sub (a := a) (d := d) (cL := cL) (cH := cH) hb (re35MixMean S σ)
  simp only [saiCost, ↓reduceIte, Bool.false_eq_true] at h1 h2
  refine ⟨by unfold saiExpCost; nlinarith, by unfold saiExpCost; nlinarith, h1, ?_⟩
  have e : p - saiBR a b d cH (re35MixMean S σ) + (cH - cL) / 2 =
      p - saiBR a b d cL (re35MixMean S σ) := by rw [hBR]; ring
  rw [e]
  exact h2

/-- If the low type has a revealed price, `re35HybEL` holds at every shared price. -/
theorem re35Hyb_EL_of (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL < cH) (hδ : 0 ≤ δ)
    (hm : 0 ≤ re35X a b d cL cH cL cH) {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (hE : IsRE35MixPBE a b d cL cH δ S σ μ) {p q : ℝ} (hp : p ∈ S) (hL : 0 < σ true p)
    (hq : q ∈ S) (hqL : 0 < σ true q) (hqH : σ false q = 0) :
    re35HybEL a b d cL cH δ (p - saiBR a b d cH (re35MixMean S σ)) (saiExpCost (μ p) cL cH) := by
  have hq' := review_exercise_35_ii_low_only hb hd hc.le hδ hm hE hq hqL hqH
  have hI := re35Mix_indiff hb hd hE hq hqL hp hL
  rw [re35Mix_low_only_mu hE.1 hq hqL hqH, re35ExpCost_one] at hI
  obtain ⟨o1, _⟩ := re35R_offsets (δ := δ) (cL := cL) (cH := cH) (a := a) (d := d) hb
    (m := re35MixMean S σ) rfl q cL
  obtain ⟨o2, _⟩ := re35R_offsets (δ := δ) (cL := cL) (cH := cH) (a := a) (d := d) hb
    (m := re35MixMean S σ) rfl p (saiExpCost (μ p) cL cH)
  have hBR := re35BR_sub (a := a) (d := d) (cL := cL) (cH := cH) hb (re35MixMean S σ)
  have e : q - saiBR a b d cH (re35MixMean S σ) + (cH - cL) / 2 = 0 := by rw [hq', hBR]; ring
  rw [e] at o1
  unfold re35HybEL
  nlinarith

/-- If the high type has a revealed price, `re35HybHO` holds at every shared price. -/
theorem re35Hyb_HO_of (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) {S : Finset ℝ}
    {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ} (hE : IsRE35MixPBE a b d cL cH δ S σ μ) {p q : ℝ}
    (hp : p ∈ S) (hL : 0 < σ true p) (hH : 0 < σ false p) (hq : q ∈ S)
    (hqL : σ true q = 0) (hqH : 0 < σ false q) :
    re35HybHO a b d cL cH δ (p - saiBR a b d cH (re35MixMean S σ)) (saiExpCost (μ p) cL cH) := by
  obtain ⟨_, hIC⟩ := (isRE35MixPBE_iff hb hd S σ μ).1 hE
  have hμq := re35Mix_high_only_mu hE.1 hq hqL hqH
  have hI := re35Mix_indiff hb hd hE hq hqH hp hH
  have hN := hIC true p hp hL q
  rw [hμq, re35ExpCost_zero] at hI hN
  obtain ⟨o1, o2⟩ := re35R_offsets (δ := δ) (cL := cL) (cH := cH) (a := a) (d := d) hb
    (m := re35MixMean S σ) rfl q cH
  obtain ⟨o3, o4⟩ := re35R_offsets (δ := δ) (cL := cL) (cH := cH) (a := a) (d := d) hb
    (m := re35MixMean S σ) rfl p (saiExpCost (μ p) cL cH)
  refine ⟨q - saiBR a b d cH (re35MixMean S σ), by linarith, by linarith⟩

/-- **Review Exercise 35(ii)**, necessity: every hybrid equilibrium satisfies `RE35HybCond`. If
only the low type has a revealed price, posteriors average to the prior so some shared price
has reputation above `c̄` (and symmetrically for the high type). -/
theorem re35Hybrid_necessary (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b) (hc : cL < cH)
    (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH) {S : Finset ℝ} {σ : Bool → ℝ → ℝ}
    {μ : ℝ → ℝ} (hH : IsRE35Hybrid a b d cL cH δ S σ μ) : RE35HybCond a b d cL cH δ := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  obtain ⟨hE, ⟨ps, hps, hLs, hHs⟩, ⟨p0, hp0, hcase⟩⟩ := hH
  have h := hE.1
  set m := re35MixMean S σ
  have hpos : ∀ t p, σ t p ≠ 0 → 0 < σ t p := fun t p hne =>
    lt_of_le_of_ne (h.1 t p) (Ne.symm hne)
  -- the combined martingale sum
  have hmart : ∑ p ∈ S, (σ true p + σ false p) * (saiExpCost (μ p) cL cH - (cL + cH) / 2) = 0 := by
    have := re35Mix_martingale (cL := cL) (cH := cH) h
    rw [← Finset.sum_add_distrib] at this
    rw [← this]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  -- the conclusion from a shared price with the right side of `c̄`
  have fin : ∀ p ∈ S, 0 < σ true p → 0 < σ false p →
      (((cL + cH) / 2 < saiExpCost (μ p) cL cH ∧
          re35HybEL a b d cL cH δ (p - saiBR a b d cH m) (saiExpCost (μ p) cL cH)) ∨
        (saiExpCost (μ p) cL cH < (cL + cH) / 2 ∧
          re35HybHO a b d cL cH δ (p - saiBR a b d cH m) (saiExpCost (μ p) cL cH)) ∨
        (saiExpCost (μ p) cL cH = (cL + cH) / 2 ∧
          re35HybEL a b d cL cH δ (p - saiBR a b d cH m) (saiExpCost (μ p) cL cH) ∧
          re35HybHO a b d cL cH δ (p - saiBR a b d cH m) (saiExpCost (μ p) cL cH))) →
      RE35HybCond a b d cL cH δ := by
    intro p hp hL hH' hor
    obtain ⟨b1, b2, b3, b4⟩ := re35Hyb_shared_bounds hb hd hc hδ hm hE hp hL hH'
    exact ⟨_, _, b1, b2, b3, b4, hor⟩
  by_cases hLo : ∃ q ∈ S, 0 < σ true q ∧ σ false q = 0
  · obtain ⟨q, hq, hqL, hqH⟩ := hLo
    by_cases hHo : ∃ q ∈ S, σ true q = 0 ∧ 0 < σ false q
    · obtain ⟨q', hq', hq'L, hq'H⟩ := hHo
      have eL := re35Hyb_EL_of hb hd hc hδ hm hE hps hLs hq hqL hqH
      have eH := re35Hyb_HO_of hb hd hE hps hLs hHs hq' hq'L hq'H
      refine fin ps hps hLs hHs ?_
      rcases lt_trichotomy ((cL + cH) / 2) (saiExpCost (μ ps) cL cH) with h1 | h1 | h1
      · exact Or.inl ⟨h1, eL⟩
      · exact Or.inr (Or.inr ⟨h1.symm, eL, eH⟩)
      · exact Or.inr (Or.inl ⟨h1, eH⟩)
    · push Not at hHo
      by_contra hno
      -- every shared price has reputation at most `c̄`
      have hle : ∀ p ∈ S, 0 < σ true p → 0 < σ false p → saiExpCost (μ p) cL cH ≤ (cL + cH) / 2 :=
        fun p hp hL hH' => by
          by_contra hgt
          push Not at hgt
          exact hno (fin p hp hL hH'
            (Or.inl ⟨hgt, re35Hyb_EL_of hb hd hc hδ hm hE hp hL hq hqL hqH⟩))
      have hlt : ∑ p ∈ S, (σ true p + σ false p) * (saiExpCost (μ p) cL cH - (cL + cH) / 2) <
          ∑ p ∈ S, (0 : ℝ) := by
        apply Finset.sum_lt_sum
        · intro p hp
          rcases (h.1 true p).lt_or_eq with hT | hT <;>
            rcases (h.1 false p).lt_or_eq with hF | hF
          · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hle p hp hT hF])
          · rw [re35Mix_low_only_mu h hp hT hF.symm, re35ExpCost_one]
            exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
          · exact absurd hF (not_lt.2 (hHo p hp hT.symm))
          · rw [← hT, ← hF]; simp
        · refine ⟨q, hq, ?_⟩
          rw [re35Mix_low_only_mu h hq hqL hqH, re35ExpCost_one, hqH]
          exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
      rw [hmart, Finset.sum_const_zero] at hlt
      exact lt_irrefl _ hlt
  · push Not at hLo
    rcases hcase with ⟨h0L, h0H⟩ | ⟨h0L, h0H⟩
    · exact absurd h0H (hLo p0 hp0 h0L)
    by_contra hno
    have hge : ∀ p ∈ S, 0 < σ true p → 0 < σ false p → (cL + cH) / 2 ≤ saiExpCost (μ p) cL cH :=
      fun p hp hL hH' => by
        by_contra hgt
        push Not at hgt
        exact hno (fin p hp hL hH'
          (Or.inr (Or.inl ⟨hgt, re35Hyb_HO_of hb hd hE hp hL hH' hp0 h0L h0H⟩)))
    have hlt : ∑ p ∈ S, (0 : ℝ) <
        ∑ p ∈ S, (σ true p + σ false p) * (saiExpCost (μ p) cL cH - (cL + cH) / 2) := by
      apply Finset.sum_lt_sum
      · intro p hp
        rcases (h.1 true p).lt_or_eq with hT | hT <;>
          rcases (h.1 false p).lt_or_eq with hF | hF
        · exact mul_nonneg (by linarith) (by linarith [hge p hp hT hF])
        · exact absurd hF.symm (hLo p hp hT)
        · rw [re35Mix_high_only_mu h hp hT.symm hF, re35ExpCost_zero]
          exact mul_nonneg (by linarith) (by linarith)
        · rw [← hT, ← hF]; simp
      · refine ⟨p0, hp0, ?_⟩
        rw [re35Mix_high_only_mu h hp0 h0L h0H, re35ExpCost_zero, h0L]
        exact mul_pos (by linarith) (by linarith)
    rw [hmart, Finset.sum_const_zero] at hlt
    exact lt_irrefl _ hlt

/-! ### Sufficiency -/

/-- The three-price hybrid strategies: the low type charges `q₀` with probability `α` and the
shared price `p` otherwise; the high type charges `q₁` with probability `β` and `p` otherwise. -/
noncomputable def re35Hyb3Sigma (α β q₀ p q₁ : ℝ) : Bool → ℝ → ℝ := fun t r =>
  if t then (if r = q₀ then α else if r = p then 1 - α else 0)
  else (if r = q₁ then β else if r = p then 1 - β else 0)

/-- The three-price hybrid beliefs: Bayes' rule `(1 − α)/(2 − α − β)` at `p`, high cost at `q₁`
if the high type plays it, low cost otherwise. -/
noncomputable def re35Hyb3Bel (α β p q₁ : ℝ) : ℝ → ℝ := fun r =>
  if r = p then (1 - α) / (2 - α - β) else if r = q₁ then (if β = 0 then 1 else 0) else 1

/-- **Sufficient conditions for a three-price hybrid equilibrium**, in the reduced problem at the
mean price `m`: both types prefer the shared price `p` (reputation `c`) to their best responses
with the worst reputation; if `α > 0`, `q₀` is the low type's best response and it is
indifferent; if `β > 0`, the high type is indifferent between `q₁` (revealed) and `p` and the low
type does not mimic `q₁`. -/
theorem re35_hyb3_pbe (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) {α β q₀ p q₁ m : ℝ}
    (h0p : q₀ ≠ p) (h01 : q₀ ≠ q₁) (hp1 : p ≠ q₁) (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hmean : m = (α * q₀ + (1 - α) * p + β * q₁ + (1 - β) * p) / 2)
    (hBL : re35R a b d cL cH δ m true (saiBR a b d cL m) cL ≤
      re35R a b d cL cH δ m true p (saiExpCost ((1 - α) / (2 - α - β)) cL cH))
    (hBH : re35R a b d cL cH δ m false (saiBR a b d cH m) cL ≤
      re35R a b d cL cH δ m false p (saiExpCost ((1 - α) / (2 - α - β)) cL cH))
    (hEL : 0 < α → q₀ = saiBR a b d cL m ∧ re35R a b d cL cH δ m true q₀ cL =
      re35R a b d cL cH δ m true p (saiExpCost ((1 - α) / (2 - α - β)) cL cH))
    (hHO : 0 < β → re35R a b d cL cH δ m false q₁ cH =
        re35R a b d cL cH δ m false p (saiExpCost ((1 - α) / (2 - α - β)) cL cH) ∧
      re35R a b d cL cH δ m true q₁ cH ≤
        re35R a b d cL cH δ m true p (saiExpCost ((1 - α) / (2 - α - β)) cL cH)) :
    IsRE35MixPBE a b d cL cH δ {q₀, p, q₁} (re35Hyb3Sigma α β q₀ p q₁)
      (re35Hyb3Bel α β p q₁) := by
  have hp0 : p ≠ q₀ := fun e => h0p e.symm
  have h10 : q₁ ≠ q₀ := fun e => h01 e.symm
  have h1p : q₁ ≠ p := fun e => hp1 e.symm
  have hden : 0 < 2 - α - β := by linarith
  have hnot : q₀ ∉ ({p, q₁} : Finset ℝ) := by simp [h0p, h01]
  have hsum : ∀ f : ℝ → ℝ, ∑ r ∈ ({q₀, p, q₁} : Finset ℝ), f r = f q₀ + f p + f q₁ := by
    intro f
    rw [Finset.sum_insert hnot, Finset.sum_pair hp1]
    ring
  set c := saiExpCost ((1 - α) / (2 - α - β)) cL cH
  have hprof : RE35MixProfile {q₀, p, q₁} (re35Hyb3Sigma α β q₀ p q₁)
      (re35Hyb3Bel α β p q₁) := by
    refine ⟨fun t r => ?_, fun t => ?_, fun r => ?_, fun r hr => ?_⟩
    · cases t <;> simp only [re35Hyb3Sigma, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;>
        linarith
    · rw [hsum]
      cases t <;> simp [re35Hyb3Sigma, h0p, h01, hp1, hp0, h10, h1p]
    · simp only [re35Hyb3Bel]
      split_ifs
      · exact ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).2 (by linarith)⟩
      · norm_num
      · norm_num
      · norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · simp [re35Hyb3Bel, re35Hyb3Sigma, h0p, h01]
      · simp only [re35Hyb3Bel, re35Hyb3Sigma, hp0, hp1, ↓reduceIte, Bool.false_eq_true]
        field_simp
        ring
      · by_cases hβ : β = 0
        · simp [re35Hyb3Bel, re35Hyb3Sigma, h10, h1p, hβ]
        · simp [re35Hyb3Bel, re35Hyb3Sigma, h10, h1p, hβ]
  have hm : re35MixMean {q₀, p, q₁} (re35Hyb3Sigma α β q₀ p q₁) = m := by
    unfold re35MixMean
    rw [hsum, hsum, hmean]
    simp [re35Hyb3Sigma, h0p, h01, hp1, hp0, h10, h1p]
    ring
  refine (isRE35MixPBE_iff hb hd _ _ _).2 ⟨hprof, ?_⟩
  rw [hm]
  have hbp : saiExpCost (re35Hyb3Bel α β p q₁ p) cL cH = c := by
    simp only [re35Hyb3Bel, ↓reduceIte, c]
  have hb1 : saiExpCost (re35Hyb3Bel α β p q₁ q₁) cL cH = if β = 0 then cL else cH := by
    by_cases hβ : β = 0 <;> simp [re35Hyb3Bel, h1p, hβ, re35ExpCost_one, re35ExpCost_zero]
  have hbo : ∀ r, r ≠ p → r ≠ q₁ → saiExpCost (re35Hyb3Bel α β p q₁ r) cL cH = cL := by
    intro r h1 h2
    simp [re35Hyb3Bel, h1, h2, re35ExpCost_one]
  -- every deviation is bounded by the payoff at `p`
  have hall : ∀ t q, re35R a b d cL cH δ m t q (saiExpCost (re35Hyb3Bel α β p q₁ q) cL cH) ≤
      re35R a b d cL cH δ m t p c := by
    intro t q
    by_cases hqp : q = p
    · rw [hqp, hbp]
    by_cases hq1 : q = q₁
    · rw [hq1, hb1]
      by_cases hβ : β = 0
      · simp only [hβ, ↓reduceIte]
        cases t
        · exact (re35R_le_BR hb m false q₁ cL).trans hBH
        · exact (re35R_le_BR hb m true q₁ cL).trans hBL
      · simp only [hβ, ↓reduceIte]
        have hβp : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm hβ)
        cases t
        · exact (hHO hβp).1.le
        · exact (hHO hβp).2
    · rw [hbo q hqp hq1]
      cases t
      · exact (re35R_le_BR hb m false q cL).trans hBH
      · exact (re35R_le_BR hb m true q cL).trans hBL
  intro t r hr hσ q
  refine (hall t q).trans (le_of_eq ?_)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · cases t
    · simp [re35Hyb3Sigma, h01, h0p] at hσ
    · have hα : 0 < α := by simpa [re35Hyb3Sigma] using hσ
      rw [hbo r h0p h01]
      exact (hEL hα).2.symm
  · rw [hbp]
  · cases t
    · have hβ : 0 < β := by simpa [re35Hyb3Sigma] using hσ
      rw [hb1]
      simp only [hβ.ne', ↓reduceIte]
      exact (hHO hβ).1.symm
    · simp [re35Hyb3Sigma, h10, h1p] at hσ

/-- The three-price construction in offsets: shared price `B + x`, revealed prices `B + z`
(low type, weight `α`) and `B + y` (high type, weight `β`), with `B` chosen so that `B` is the
high type's best response to the resulting mean price. -/
theorem re35_hyb_build (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b) {α β x y z c : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hαβ : 0 < α ∨ 0 < β)
    (hratio : saiExpCost ((1 - α) / (2 - α - β)) cL cH = c) (hzx : z ≠ x) (hzy : z ≠ y)
    (hxy : x ≠ y)
    (hBH : b * x ^ 2 ≤ δ * (re35GH a b d cL cH c - re35GH a b d cL cH cL))
    (hBL : b * (x + (cH - cL) / 2) ^ 2 ≤ δ * (re35GL a b d cL cH c - re35GL a b d cL cH cL))
    (hELc : 0 < α → z = -((cH - cL) / 2) ∧
      b * (x + (cH - cL) / 2) ^ 2 = δ * (re35GL a b d cL cH c - re35GL a b d cL cH cL))
    (hHOc : 0 < β → b * y ^ 2 = b * x ^ 2 + δ * (re35GH a b d cL cH cH - re35GH a b d cL cH c) ∧
      b * (x + (cH - cL) / 2) ^ 2 + δ * (re35GL a b d cL cH cH - re35GL a b d cL cH c) ≤
        b * (y + (cH - cL) / 2) ^ 2) :
    ∃ S σ μ, IsRE35Hybrid a b d cL cH δ S σ μ := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  obtain ⟨o, ho⟩ : ∃ o, o = (α * z + (2 - α - β) * x + β * y) / 2 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = 2 * b - d := ⟨_, rfl⟩
  have hE0 : E ≠ 0 := by rw [hE]; linarith
  obtain ⟨B, hBd⟩ : ∃ B, B = (a + d * o + b * cH) / E := ⟨_, rfl⟩
  have hB : saiBR a b d cH (B + o) = B := by
    unfold saiBR
    rw [hBd]
    field_simp
    rw [hE]
    ring
  have hmean : B + o = (α * (B + z) + (1 - α) * (B + x) + β * (B + y) +
      (1 - β) * (B + x)) / 2 := by rw [ho]; ring
  have hBRL : saiBR a b d cL (B + o) = B - (cH - cL) / 2 := by
    have := re35BR_sub (a := a) (d := d) (cL := cL) (cH := cH) hb (B + o); linarith
  have off := fun q c' => re35R_offsets (δ := δ) (cL := cL) (cH := cH) (a := a) (d := d) hb
    hB q c'
  rw [mul_sub] at hBH hBL
  have c1 : re35R a b d cL cH δ (B + o) true (saiBR a b d cL (B + o)) cL ≤
      re35R a b d cL cH δ (B + o) true (B + x) (saiExpCost ((1 - α) / (2 - α - β)) cL cH) := by
    rw [hratio, (off _ _).1, (off _ _).1, hBRL]
    have e1 : B - (cH - cL) / 2 - B + (cH - cL) / 2 = 0 := by ring
    have e2 : B + x - B + (cH - cL) / 2 = x + (cH - cL) / 2 := by ring
    rw [e1, e2]
    linarith
  have c2 : re35R a b d cL cH δ (B + o) false (saiBR a b d cH (B + o)) cL ≤
      re35R a b d cL cH δ (B + o) false (B + x) (saiExpCost ((1 - α) / (2 - α - β)) cL cH) := by
    rw [hratio, (off _ _).2, (off _ _).2, hB]
    have e1 : B + x - B = x := by ring
    rw [e1, sub_self]
    linarith
  have c3 : 0 < α → B + z = saiBR a b d cL (B + o) ∧
      re35R a b d cL cH δ (B + o) true (B + z) cL =
        re35R a b d cL cH δ (B + o) true (B + x)
          (saiExpCost ((1 - α) / (2 - α - β)) cL cH) := by
    intro hα
    obtain ⟨hz, hel⟩ := hELc hα
    rw [mul_sub] at hel
    refine ⟨by rw [hBRL, hz]; ring, ?_⟩
    rw [hratio, (off _ _).1, (off _ _).1, hz]
    have e1 : B + -((cH - cL) / 2) - B + (cH - cL) / 2 = 0 := by ring
    have e2 : B + x - B + (cH - cL) / 2 = x + (cH - cL) / 2 := by ring
    rw [e1, e2]
    linarith
  have c4 : 0 < β → re35R a b d cL cH δ (B + o) false (B + y) cH =
        re35R a b d cL cH δ (B + o) false (B + x)
          (saiExpCost ((1 - α) / (2 - α - β)) cL cH) ∧
      re35R a b d cL cH δ (B + o) true (B + y) cH ≤
        re35R a b d cL cH δ (B + o) true (B + x)
          (saiExpCost ((1 - α) / (2 - α - β)) cL cH) := by
    intro hβ
    obtain ⟨h1, h2⟩ := hHOc hβ
    rw [mul_sub] at h1 h2
    rw [hratio, (off _ _).1, (off _ _).1, (off _ _).2, (off _ _).2]
    have e1 : B + y - B + (cH - cL) / 2 = y + (cH - cL) / 2 := by ring
    have e2 : B + x - B + (cH - cL) / 2 = x + (cH - cL) / 2 := by ring
    have e3 : B + y - B = y := by ring
    have e4 : B + x - B = x := by ring
    rw [e1, e2, e3, e4]
    exact ⟨by linarith, by linarith⟩
  have hzx' : B + z ≠ B + x := fun e => hzx (by linarith)
  have hzy' : B + z ≠ B + y := fun e => hzy (by linarith)
  have hxy' : B + x ≠ B + y := fun e => hxy (by linarith)
  have hPBE := re35_hyb3_pbe hb hd hzx' hzy' hxy' hα0 hα1 hβ0 hβ1 hmean c1 c2 c3 c4
  refine ⟨_, _, _, hPBE, ⟨B + x, by simp, ?_, ?_⟩, ?_⟩
  · simp [re35Hyb3Sigma, hzx'.symm]; linarith
  · simp [re35Hyb3Sigma, hxy']; linarith
  · rcases hαβ with hα | hβ
    · exact ⟨B + z, by simp, Or.inl ⟨by simpa [re35Hyb3Sigma] using hα,
        by simp [re35Hyb3Sigma, hzy', hzx']⟩⟩
    · exact ⟨B + y, by simp, Or.inr ⟨by simp [re35Hyb3Sigma, hzy'.symm, hxy'.symm],
        by simpa [re35Hyb3Sigma] using hβ⟩⟩

/-- **Review Exercise 35(ii)**, sufficiency: `RE35HybCond` gives a hybrid equilibrium
(`δ > 0`, `d ≠ 0`). -/
theorem re35Hybrid_sufficient (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b) (hc : cL < cH)
    (hδ : 0 < δ) (hd0 : d ≠ 0) (hm : 0 ≤ re35X a b d cL cH cL cH)
    (hC : RE35HybCond a b d cL cH δ) : ∃ S σ μ, IsRE35Hybrid a b d cL cH δ S σ μ := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  obtain ⟨x, c, hc1, hc2, hBH, hBL, hcase⟩ := hC
  have hh : 0 < (cH - cL) / 2 := by linarith
  have gL := re35G_strict_mono hb hd hd0 hc.le hm true le_rfl hc1
  have gL' := re35G_strict_mono hb hd hd0 hc.le hm true hc1.le hc2
  have gH' := re35G_strict_mono hb hd hd0 hc.le hm false hc1.le hc2
  simp only [saiCost, ↓reduceIte, Bool.false_eq_true] at gL gL' gH'
  change re35GL a b d cL cH cL < re35GL a b d cL cH c at gL
  change re35GL a b d cL cH c < re35GL a b d cL cH cH at gL'
  change re35GH a b d cL cH c < re35GH a b d cL cH cH at gH'
  have hxEL : re35HybEL a b d cL cH δ x c → x ≠ -((cH - cL) / 2) := by
    intro hE hx
    unfold re35HybEL at hE
    rw [hx] at hE
    have : 0 < δ * (re35GL a b d cL cH c - re35GL a b d cL cH cL) := mul_pos hδ (by linarith)
    nlinarith
  have hyHO : ∀ y, b * y ^ 2 = b * x ^ 2 + δ * (re35GH a b d cL cH cH - re35GH a b d cL cH c) →
      b * (x + (cH - cL) / 2) ^ 2 + δ * (re35GL a b d cL cH cH - re35GL a b d cL cH c) ≤
        b * (y + (cH - cL) / 2) ^ 2 →
      y ≠ x ∧ y ≠ -((cH - cL) / 2) := by
    intro y h1 h2
    have p1 : 0 < δ * (re35GH a b d cL cH cH - re35GH a b d cL cH c) := mul_pos hδ (by linarith)
    have p2 : 0 < δ * (re35GL a b d cL cH cH - re35GL a b d cL cH c) := mul_pos hδ (by linarith)
    constructor
    · intro e; rw [e] at h1; linarith
    · intro e; rw [e] at h2; nlinarith [sq_nonneg (x + (cH - cL) / 2)]
  set ν := (cH - c) / (cH - cL)
  have hcc : cH - cL ≠ 0 := by linarith
  have hν : saiExpCost ν cL cH = c := by
    simp only [ν, saiExpCost]; field_simp; ring
  have hcpos : 0 < cH - cL := by linarith
  have hν0 : 0 < ν := div_pos (by linarith) hcpos
  have hν1 : ν < 1 := (div_lt_one hcpos).2 (by linarith)
  have hνc : (ν < 1 / 2 ↔ (cL + cH) / 2 < c) ∧ (1 / 2 < ν ↔ c < (cL + cH) / 2) := by
    simp only [ν]
    constructor
    · rw [div_lt_iff₀ hcpos]; constructor <;> intro h' <;> linarith
    · rw [lt_div_iff₀ hcpos]; constructor <;> intro h' <;> linarith
  rcases hcase with ⟨hgt, hel⟩ | ⟨hlt, ⟨y, hy1, hy2⟩⟩ | ⟨heq, hel, ⟨y, hy1, hy2⟩⟩
  · -- the low type mixes
    have hνh : ν < 1 / 2 := hνc.1.2 hgt
    have hx := hxEL hel
    have h1ν : 1 - ν ≠ 0 := by linarith
    refine re35_hyb_build hb hd1 hd2 (α := (1 - 2 * ν) / (1 - ν)) (β := 0)
      (z := -((cH - cL) / 2)) (y := |x| + (cH - cL) / 2 + 1) (div_nonneg (by linarith)
      (by linarith)) ((div_lt_one (by linarith)).2 (by linarith)) le_rfl one_pos
      (Or.inl (div_pos (by linarith) (by linarith))) ?_ (Ne.symm hx) ?_ ?_ hBH hBL
      (fun _ => ⟨rfl, hel⟩) (fun h0 => absurd h0 (lt_irrefl 0))
    · rw [← hν]
      congr 1
      field_simp
      ring
    · intro e; linarith [abs_nonneg x]
    · intro e; linarith [le_abs_self x]
  · -- the high type mixes
    have hνh : 1 / 2 < ν := hνc.2.2 hlt
    obtain ⟨hyx, _⟩ := hyHO y hy1 hy2
    refine re35_hyb_build hb hd1 hd2 (α := 0) (β := (2 * ν - 1) / ν)
      (z := -(|x| + |y| + 1)) (y := y) le_rfl one_pos
      (div_nonneg (by linarith) (by linarith)) ((div_lt_one (by linarith)).2 (by linarith))
      (Or.inr (div_pos (by linarith) (by linarith))) ?_ ?_ ?_ (Ne.symm hyx) hBH hBL
      (fun h0 => absurd h0 (lt_irrefl 0)) (fun _ => ⟨hy1, hy2⟩)
    · rw [← hν]
      congr 1
      field_simp
      ring
    · intro e; linarith [abs_nonneg y, neg_abs_le x]
    · intro e; linarith [abs_nonneg x, neg_abs_le y]
  · -- both mix
    have hν2 : ν = 1 / 2 := by
      rcases lt_trichotomy ν (1 / 2) with h1 | h1 | h1
      · exact absurd (hνc.1.1 h1) (by rw [heq]; exact lt_irrefl _)
      · exact h1
      · exact absurd (hνc.2.1 h1) (by rw [heq]; exact lt_irrefl _)
    obtain ⟨hyx, hyh⟩ := hyHO y hy1 hy2
    have hx := hxEL hel
    refine re35_hyb_build hb hd1 hd2 (α := 1 / 2) (β := 1 / 2) (z := -((cH - cL) / 2)) (y := y)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
      (by rw [← hν, hν2]; norm_num) (Ne.symm hx) (Ne.symm hyh) (Ne.symm hyx) hBH hBL
      (fun _ => ⟨rfl, hel⟩) (fun _ => ⟨hy1, hy2⟩)

/-- **Review Exercise 35(ii)**, hybrid equilibria: exact characterisation. With `δ > 0` and
`d ≠ 0`, a hybrid (semi-separating) symmetric equilibrium exists iff `RE35HybCond` holds. -/
theorem review_exercise_35_ii_hybrid_iff (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 < δ) (hd0 : d ≠ 0) (hm : 0 ≤ re35X a b d cL cH cL cH) :
    (∃ S σ μ, IsRE35Hybrid a b d cL cH δ S σ μ) ↔ RE35HybCond a b d cL cH δ :=
  ⟨fun ⟨_, _, _, hH⟩ => re35Hybrid_necessary hb hd1 hd2 hc hδ.le hm hH,
    re35Hybrid_sufficient hb hd1 hd2 hc hδ hd0 hm⟩

/-- **Review Exercise 35(ii)**, nonexistence: if `2δ (ΔG_L + ΔG_H) < b ((c_H − c_L)/2)²`
(reputation gains from `c_L` to `c_H`), no symmetric equilibrium has a price played by both
types; in particular there is no hybrid and no pooling equilibrium. -/
theorem review_exercise_35_ii_no_shared (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH)
    (hsmall : 2 * δ * ((re35GL a b d cL cH cH - re35GL a b d cL cH cL) +
      (re35GH a b d cL cH cH - re35GH a b d cL cH cL)) < b * ((cH - cL) / 2) ^ 2)
    {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ} (hE : IsRE35MixPBE a b d cL cH δ S σ μ)
    {p : ℝ} (hp : p ∈ S) (hL : 0 < σ true p) (hH : 0 < σ false p) : False := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  obtain ⟨b1, b2, b3, b4⟩ := re35Hyb_shared_bounds hb hd hc hδ hm hE hp hL hH
  have m1 := re35G_mono hb hd hc.le hm true b1.le b2.le
  have m2 := re35G_mono hb hd hc.le hm false b1.le b2.le
  simp only [saiCost, ↓reduceIte, Bool.false_eq_true] at m1 m2
  change re35GL a b d cL cH _ ≤ re35GL a b d cL cH cH at m1
  change re35GH a b d cL cH _ ≤ re35GH a b d cL cH cH at m2
  have k1 := mul_le_mul_of_nonneg_left m1 hδ
  have k2 := mul_le_mul_of_nonneg_left m2 hδ
  set x := p - saiBR a b d cH (re35MixMean S σ)
  have : b * ((cH - cL) / 2) ^ 2 ≤ 2 * (b * x ^ 2 + b * (x + (cH - cL) / 2) ^ 2) := by
    nlinarith [sq_nonneg (2 * x + (cH - cL) / 2), hb]
  nlinarith

/-- **Review Exercise 35(ii)**, an instance of existence: the semi-separating equilibrium of
`review_exercise_35_ii_hybrid_instance` is a hybrid equilibrium. -/
theorem review_exercise_35_ii_hybrid_exists_instance :
    ∃ S σ μ, IsRE35Hybrid 1 1 (1 / 2) 0 (1 / 10) (2025 / 2428) S σ μ :=
  ⟨_, _, _, review_exercise_35_ii_hybrid_instance.1,
    ⟨35 / 48, by simp, by norm_num [re35HybSigma], by norm_num [re35HybSigma]⟩,
    ⟨163 / 240, by simp, Or.inl ⟨by norm_num [re35HybSigma], by norm_num [re35HybSigma]⟩⟩⟩

/-- **Review Exercise 35(ii)**, an instance of nonexistence: with `a = b = 1`, `d = 1/2`,
`c_L = 0`, `c_H = 1/2`, `δ = 1/2` there is no hybrid equilibrium (and `RE35HybCond` fails). -/
theorem review_exercise_35_ii_no_hybrid_instance :
    (¬ ∃ S σ μ, IsRE35Hybrid 1 1 (1 / 2) 0 (1 / 2) (1 / 2) S σ μ) ∧
      ¬ RE35HybCond 1 1 (1 / 2) 0 (1 / 2) (1 / 2) := by
  have hno : ¬ ∃ S σ μ, IsRE35Hybrid 1 1 (1 / 2) 0 (1 / 2) (1 / 2) S σ μ := by
    rintro ⟨S, σ, μ, hE, ⟨p, hp, hL, hH⟩, -⟩
    exact review_exercise_35_ii_no_shared (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [re35X, re35P2])
      (by norm_num [re35GL, re35GH, re35G, saiProfit, saiBR, re35P2]) hE hp hL hH
  exact ⟨hno, fun hC => hno ((review_exercise_35_ii_hybrid_iff (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [re35X, re35P2])).2 hC)⟩

end TIO.InformationStrategicBehavior

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Review Exercise 35(ii): asymmetric equilibria

Tirole, Review Exercise 35(ii), p. 470, without the symmetry restriction: the two firms may use
different (finitely supported, possibly mixed) first-period strategies (`IsRE35AsymPBE`).

* The second-period continuation after arbitrary beliefs (`review_exercise_35_ii_stage2_beliefs`)
  was already proved for two different beliefs, so it carries over unchanged.
* **Reduction.** Each firm's incentives depend on the rival only through the rival's mean
  first-period price (posterior means of the rival average to the prior): a pair of profiles is
  an equilibrium iff each firm's profile solves the reduced problem `re35R` at the RIVAL's mean
  price (`RE35RedEq`, `isRE35AsymPBE_iff`); symmetric equilibria are the diagonal
  (`isRE35MixPBE_iff_asym`, `isRE35MixPBE_iff_redEq`).
* **Carry-over.** Everything proved for the reduced problem at a given mean price holds for each
  firm separately: indifference, the distortion bound, sorting, the revealed low-type price,
  the revealed high-type prices, at most two shared prices (`re35RedEq_indiff`,
  `re35RedEq_dev_bound`, `re35RedEq_sorting`, `re35RedEq_low_only`, `re35RedEq_high_only`,
  `re35RedEq_shared_le_two`), and the characterisations of pooling (`re35RedEq_pool_iff`) and of
  pure separation (`re35RedEq_sep_iff`).
* **Characterisation.** The reduced problem is translation invariant: shifting the mean price
  moves every reduced equilibrium by the change in the best responses (`re35RedEq_shift`), and for
  any offsets of the two firms the mean prices are uniquely determined (`re35_asym_means`). So
  the asymmetric equilibria are exactly the pairs of (translated) reduced equilibria, chosen
  independently for the two firms.
* **New outcomes.** Hence asymmetric equilibria with outcomes no symmetric equilibrium has exist
  whenever two different reduced equilibria exist: one firm separates while the other pools
  (`review_exercise_35_ii_asym_instance`).
-/

namespace TIO.InformationStrategicBehavior

open TIO.ShortRunPriceCompetition Finset

variable {a b d cL cH δ : ℝ}

/-- **Review Exercise 35(ii)**, the dynamic game without symmetry: firm `i` uses the profile
`(Sᵢ, σᵢ)` with beliefs `μᵢ` about it after its first-period price. Both profiles are consistent,
the continuation equilibrium of `review_exercise_35_ii_stage2_beliefs` is played after every
pair of prices, and no type of either firm gains by deviating, its payoff being evaluated against
the RIVAL's profile (`re35MixPay` with the rival's data and the firm's own belief). -/
def IsRE35AsymPBE (a b d cL cH δ : ℝ) (S₁ : Finset ℝ) (σ₁ : Bool → ℝ → ℝ) (μ₁ : ℝ → ℝ)
    (S₂ : Finset ℝ) (σ₂ : Bool → ℝ → ℝ) (μ₂ : ℝ → ℝ) : Prop :=
  RE35MixProfile S₁ σ₁ μ₁ ∧ RE35MixProfile S₂ σ₂ μ₂ ∧
    (∀ t, ∀ p ∈ S₁, 0 < σ₁ t p → ∀ q,
      re35MixPay a b d cL cH δ S₂ σ₂ μ₂ t q (μ₁ q) ≤ re35MixPay a b d cL cH δ S₂ σ₂ μ₂ t p (μ₁ p)) ∧
    ∀ t, ∀ p ∈ S₂, 0 < σ₂ t p → ∀ q,
      re35MixPay a b d cL cH δ S₁ σ₁ μ₁ t q (μ₂ q) ≤ re35MixPay a b d cL cH δ S₁ σ₁ μ₁ t p (μ₂ p)

/-- The symmetric equilibria are the asymmetric equilibria in which both firms use the same
profile. -/
theorem isRE35MixPBE_iff_asym (S : Finset ℝ) (σ : Bool → ℝ → ℝ) (μ : ℝ → ℝ) :
    IsRE35MixPBE a b d cL cH δ S σ μ ↔ IsRE35AsymPBE a b d cL cH δ S σ μ S σ μ :=
  ⟨fun ⟨h, hIC⟩ => ⟨h, h, hIC, hIC⟩, fun ⟨h, _, hIC, _⟩ => ⟨h, hIC⟩⟩

/-- A solution of the reduced first-period problem at an exogenous rival mean price `m`: a
consistent profile in which no type gains in `re35R` at `m`. -/
def RE35RedEq (a b d cL cH δ m : ℝ) (S : Finset ℝ) (σ : Bool → ℝ → ℝ) (μ : ℝ → ℝ) : Prop :=
  RE35MixProfile S σ μ ∧ ∀ t, ∀ p ∈ S, 0 < σ t p → ∀ q,
    re35R a b d cL cH δ m t q (saiExpCost (μ q) cL cH) ≤
      re35R a b d cL cH δ m t p (saiExpCost (μ p) cL cH)

/-- A symmetric equilibrium is a reduced equilibrium at its own mean price. -/
theorem isRE35MixPBE_iff_redEq (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (S : Finset ℝ)
    (σ : Bool → ℝ → ℝ) (μ : ℝ → ℝ) :
    IsRE35MixPBE a b d cL cH δ S σ μ ↔ RE35RedEq a b d cL cH δ (re35MixMean S σ) S σ μ :=
  isRE35MixPBE_iff hb hd S σ μ

/-- **Review Exercise 35(ii)**, asymmetric equilibria, reduction: a pair of profiles is an
equilibrium iff each firm's profile is a reduced equilibrium at the RIVAL's mean price. -/
theorem isRE35AsymPBE_iff (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (S₁ : Finset ℝ)
    (σ₁ : Bool → ℝ → ℝ) (μ₁ : ℝ → ℝ) (S₂ : Finset ℝ) (σ₂ : Bool → ℝ → ℝ) (μ₂ : ℝ → ℝ) :
    IsRE35AsymPBE a b d cL cH δ S₁ σ₁ μ₁ S₂ σ₂ μ₂ ↔
      RE35RedEq a b d cL cH δ (re35MixMean S₂ σ₂) S₁ σ₁ μ₁ ∧
        RE35RedEq a b d cL cH δ (re35MixMean S₁ σ₁) S₂ σ₂ μ₂ := by
  constructor
  · rintro ⟨h₁, h₂, hIC₁, hIC₂⟩
    refine ⟨⟨h₁, fun t p hp hσ q => ?_⟩, ⟨h₂, fun t p hp hσ q => ?_⟩⟩
    · have := hIC₁ t p hp hσ q
      rw [re35MixPay_eq hb hd h₂, re35MixPay_eq hb hd h₂] at this
      linarith
    · have := hIC₂ t p hp hσ q
      rw [re35MixPay_eq hb hd h₁, re35MixPay_eq hb hd h₁] at this
      linarith
  · rintro ⟨⟨h₁, hR₁⟩, ⟨h₂, hR₂⟩⟩
    refine ⟨h₁, h₂, fun t p hp hσ q => ?_, fun t p hp hσ q => ?_⟩
    · rw [re35MixPay_eq hb hd h₂, re35MixPay_eq hb hd h₂]
      linarith [hR₁ t p hp hσ q]
    · rw [re35MixPay_eq hb hd h₁, re35MixPay_eq hb hd h₁]
      linarith [hR₂ t p hp hσ q]

/-! ### Carry-over to every reduced equilibrium -/

/-- In a reduced equilibrium every type is indifferent among the prices it plays. -/
theorem re35RedEq_indiff {m : ℝ} {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (hE : RE35RedEq a b d cL cH δ m S σ μ) {t : Bool} {p p' : ℝ} (hp : p ∈ S)
    (hσ : 0 < σ t p) (hp' : p' ∈ S) (hσ' : 0 < σ t p') :
    re35R a b d cL cH δ m t p (saiExpCost (μ p) cL cH) =
      re35R a b d cL cH δ m t p' (saiExpCost (μ p') cL cH) :=
  le_antisymm (hE.2 t p' hp' hσ' p) (hE.2 t p hp hσ p')

/-- In a reduced equilibrium at `m`, `b (p − BR_t(m))² ≤ δ (G_t(c(p)) − G_t(c_L))`. -/
theorem re35RedEq_dev_bound (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL ≤ cH) (hδ : 0 ≤ δ)
    (hm : 0 ≤ re35X a b d cL cH cL cH) {m : ℝ} {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (hE : RE35RedEq a b d cL cH δ m S σ μ) {t : Bool} {p : ℝ} (hp : p ∈ S) (hσ : 0 < σ t p) :
    b * (p - saiBR a b d (saiCost cL cH t) m) ^ 2 ≤
      δ * (re35G a b d (saiCost cL cH t) (saiExpCost (μ p) cL cH) ((cL + cH) / 2) -
        re35G a b d (saiCost cL cH t) cL ((cL + cH) / 2)) := by
  set q := saiBR a b d (saiCost cL cH t) m
  have h1 := hE.2 t p hp hσ q
  have hq := re35ExpCost_mem hc (hE.1.2.2.1 q).1 (hE.1.2.2.1 q).2
  have h2 := re35R_mono (δ := δ) hb hd hc hδ hm m t q le_rfl hq.1
  rw [re35R_sq' hb, re35R_sq' hb] at h1 h2
  simp only [q, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, sub_zero] at h1 h2
  linarith

/-- Sorting in every reduced equilibrium (`review_exercise_35_ii_sorting` at an exogenous mean
price). -/
theorem re35RedEq_sorting (hb : 0 < b) (hc : cL < cH) {m : ℝ} {S : Finset ℝ}
    {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ} (hE : RE35RedEq a b d cL cH δ m S σ μ) {p p' : ℝ}
    (hp : p ∈ S) (hL : 0 < σ true p) (hp' : p' ∈ S) (hH : 0 < σ false p') :
    re35Psi a b d cL cH δ m p (saiExpCost (μ p) cL cH) ≤
      re35Psi a b d cL cH δ m p' (saiExpCost (μ p') cL cH) := by
  have h1 := hE.2 true p hp hL p'
  have h2 := hE.2 false p' hp' hH p
  have e1 := re35R_diff (δ := δ) (cL := cL) (cH := cH) (a := a) (d := d) hb m p
    (saiExpCost (μ p) cL cH)
  have e2 := re35R_diff (δ := δ) (cL := cL) (cH := cH) (a := a) (d := d) hb m p'
    (saiExpCost (μ p') cL cH)
  have : (cH - cL) * re35Psi a b d cL cH δ m p (saiExpCost (μ p) cL cH) ≤
      (cH - cL) * re35Psi a b d cL cH δ m p' (saiExpCost (μ p') cL cH) := by linarith
  exact le_of_mul_le_mul_left this (by linarith)

/-- A price played only by the low type in a reduced equilibrium at `m` is `BR_L(m)`. -/
theorem re35RedEq_low_only (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL ≤ cH) (hδ : 0 ≤ δ)
    (hm : 0 ≤ re35X a b d cL cH cL cH) {m : ℝ} {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (hE : RE35RedEq a b d cL cH δ m S σ μ) {p : ℝ} (hp : p ∈ S) (hL : 0 < σ true p)
    (hH : σ false p = 0) : p = saiBR a b d cL m := by
  have h := re35RedEq_dev_bound (t := true) hb hd hc hδ hm hE hp hL
  rw [re35Mix_low_only_mu hE.1 hp hL hH, re35ExpCost_one] at h
  simp only [saiCost, ↓reduceIte, sub_self, mul_zero] at h
  have : (p - saiBR a b d cL m) ^ 2 = 0 := by nlinarith [sq_nonneg (p - saiBR a b d cL m)]
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith

/-- The prices played only by the high type in a reduced equilibrium at `m` are equidistant
from `BR_H(m)`. -/
theorem re35RedEq_high_only (hb : 0 < b) {m : ℝ} {S : Finset ℝ} {σ : Bool → ℝ → ℝ}
    {μ : ℝ → ℝ} (hE : RE35RedEq a b d cL cH δ m S σ μ) {p p' : ℝ} (hp : p ∈ S)
    (hL : σ true p = 0) (hH : 0 < σ false p) (hp' : p' ∈ S) (hL' : σ true p' = 0)
    (hH' : 0 < σ false p') :
    (p - saiBR a b d cH m) ^ 2 = (p' - saiBR a b d cH m) ^ 2 := by
  have h := re35RedEq_indiff hE hp hH hp' hH'
  rw [re35Mix_high_only_mu hE.1 hp hL hH, re35Mix_high_only_mu hE.1 hp' hL' hH',
    re35R_sq' hb, re35R_sq' hb] at h
  simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at h
  nlinarith

/-- No reduced equilibrium has three distinct prices played by both types. -/
theorem re35RedEq_shared_le_two (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL < cH)
    (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH) {m : ℝ} {S : Finset ℝ}
    {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ} (hE : RE35RedEq a b d cL cH δ m S σ μ)
    {p₁ p₂ p₃ : ℝ} (h1 : p₁ ∈ S) (h2 : p₂ ∈ S) (h3 : p₃ ∈ S)
    (hL1 : 0 < σ true p₁) (hL2 : 0 < σ true p₂) (hL3 : 0 < σ true p₃)
    (hH1 : 0 < σ false p₁) (hH2 : 0 < σ false p₂) (hH3 : 0 < σ false p₃)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) : False := by
  have hmem := re35ExpCost_mem hc.le (hE.1.2.2.1 (saiBR a b d cL m)).1
    (hE.1.2.2.1 (saiBR a b d cL m)).2
  have hB := (re35R_mono (δ := δ) hb hd hc.le hδ hm m true (saiBR a b d cL m) le_rfl
    hmem.1).trans (hE.2 true p₁ h1 hL1 (saiBR a b d cL m))
  exact re35_three_shared hb hc hm m h12 h13 h23
    (re35RedEq_indiff hE h2 hL2 h1 hL1) (re35RedEq_indiff hE h3 hL3 h1 hL1)
    (re35RedEq_indiff hE h2 hH2 h1 hH1) (re35RedEq_indiff hE h3 hH3 h1 hH1) hB

/-- Pooling at `p` against the rival mean price `m` is a reduced equilibrium for some beliefs
iff it is one for the pessimistic beliefs iff `b (p − BR_t(m))² ≤ δ (G_t(c̄) − G_t(c_L))` for
both types (`review_exercise_35_ii_pool_iff` with `m` exogenous). -/
theorem re35RedEq_pool_iff (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL ≤ cH) (hδ : 0 ≤ δ)
    (hm : 0 ≤ re35X a b d cL cH cL cH) (m p : ℝ) :
    ((∃ μ, RE35RedEq a b d cL cH δ m {p} (fun _ _ => 1) μ) ↔
      ∀ t, b * (p - saiBR a b d (saiCost cL cH t) m) ^ 2 ≤
        δ * (re35G a b d (saiCost cL cH t) ((cL + cH) / 2) ((cL + cH) / 2) -
          re35G a b d (saiCost cL cH t) cL ((cL + cH) / 2))) ∧
    (RE35RedEq a b d cL cH δ m {p} (fun _ _ => 1) (re35PoolBel p) ↔
      ∀ t, b * (p - saiBR a b d (saiCost cL cH t) m) ^ 2 ≤
        δ * (re35G a b d (saiCost cL cH t) ((cL + cH) / 2) ((cL + cH) / 2) -
          re35G a b d (saiCost cL cH t) cL ((cL + cH) / 2))) := by
  have nec : ∀ μ, RE35RedEq a b d cL cH δ m {p} (fun _ _ => 1) μ →
      ∀ t, b * (p - saiBR a b d (saiCost cL cH t) m) ^ 2 ≤
        δ * (re35G a b d (saiCost cL cH t) ((cL + cH) / 2) ((cL + cH) / 2) -
          re35G a b d (saiCost cL cH t) cL ((cL + cH) / 2)) := by
    intro μ hE t
    have h := re35RedEq_dev_bound (t := t) hb hd hc hδ hm hE (Finset.mem_singleton_self p)
      zero_lt_one
    rwa [re35Pool_mu hE.1, re35ExpCost_half] at h
  have suf : (∀ t, b * (p - saiBR a b d (saiCost cL cH t) m) ^ 2 ≤
        δ * (re35G a b d (saiCost cL cH t) ((cL + cH) / 2) ((cL + cH) / 2) -
          re35G a b d (saiCost cL cH t) cL ((cL + cH) / 2))) →
      RE35RedEq a b d cL cH δ m {p} (fun _ _ => 1) (re35PoolBel p) := by
    intro h
    have hp : re35PoolBel p p = 1 / 2 := by simp [re35PoolBel]
    refine ⟨⟨fun _ _ => zero_le_one, fun t => by simp, fun q => ?_, fun q hq => ?_⟩, ?_⟩
    · simp only [re35PoolBel]
      split_ifs <;> norm_num
    · rw [Finset.mem_singleton.1 hq, hp]
      norm_num
    · intro t p' hp' _ q
      rw [Finset.mem_singleton.1 hp', hp, re35ExpCost_half]
      by_cases hq : q = p
      · rw [hq, hp, re35ExpCost_half]
      · have h1 : re35PoolBel p q = 1 := by simp [re35PoolBel, hq]
        rw [h1, re35ExpCost_one, re35R_sq' hb, re35R_sq' hb]
        have := h t
        nlinarith [sq_nonneg (q - saiBR a b d (saiCost cL cH t) m)]
  exact ⟨⟨fun ⟨μ, hE⟩ => nec μ hE, fun h => ⟨_, suf h⟩⟩, ⟨nec _, suf⟩⟩

/-- The pure separating strategies: the low type charges `qL`, the high type `qH`. -/
noncomputable def re35SepSigma (qL qH : ℝ) : Bool → ℝ → ℝ := fun t p =>
  if t then (if p = qL then 1 else 0) else (if p = qH then 1 else 0)

/-- Pessimistic separating beliefs: high cost after `qH`, low cost otherwise. -/
noncomputable def re35SepBel (qH : ℝ) : ℝ → ℝ := fun p => if p = qH then 0 else 1

/-- Pure separation at `qL ≠ qH` against the rival mean price `m` is a reduced equilibrium for
some beliefs iff it is one for the pessimistic beliefs iff the low type is undistorted
(`qL = BR_L(m)`), does not mimic, and the high type prefers `qH` to its best response with the
worst reputation. -/
theorem re35RedEq_sep_iff (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL ≤ cH) (hδ : 0 ≤ δ)
    (hm : 0 ≤ re35X a b d cL cH cL cH) (m : ℝ) {qL qH : ℝ} (hne : qL ≠ qH) :
    ((∃ μ, RE35RedEq a b d cL cH δ m {qL, qH} (re35SepSigma qL qH) μ) ↔
      qL = saiBR a b d cL m ∧ re35R a b d cL cH δ m true qH cH ≤ re35R a b d cL cH δ m true qL cL ∧
        re35R a b d cL cH δ m false (saiBR a b d cH m) cL ≤ re35R a b d cL cH δ m false qH cH) ∧
    ((qL = saiBR a b d cL m ∧
        re35R a b d cL cH δ m true qH cH ≤ re35R a b d cL cH δ m true qL cL ∧
        re35R a b d cL cH δ m false (saiBR a b d cH m) cL ≤ re35R a b d cL cH δ m false qH cH) →
      RE35RedEq a b d cL cH δ m {qL, qH} (re35SepSigma qL qH) (re35SepBel qH)) := by
  have hne' : qH ≠ qL := fun e => hne e.symm
  have hσL : 0 < re35SepSigma qL qH true qL := by simp [re35SepSigma]
  have hσH : 0 < re35SepSigma qL qH false qH := by simp [re35SepSigma]
  have hHL : re35SepSigma qL qH false qL = 0 := by simp [re35SepSigma, hne]
  have hLH : re35SepSigma qL qH true qH = 0 := by simp [re35SepSigma, hne']
  have hqL : qL ∈ ({qL, qH} : Finset ℝ) := by simp
  have hqH : qH ∈ ({qL, qH} : Finset ℝ) := by simp
  have suf : (qL = saiBR a b d cL m ∧
        re35R a b d cL cH δ m true qH cH ≤ re35R a b d cL cH δ m true qL cL ∧
        re35R a b d cL cH δ m false (saiBR a b d cH m) cL ≤ re35R a b d cL cH δ m false qH cH) →
      RE35RedEq a b d cL cH δ m {qL, qH} (re35SepSigma qL qH) (re35SepBel qH) := by
    rintro ⟨h1, h2, h3⟩
    have hbel : ∀ q, q ≠ qH → saiExpCost (re35SepBel qH q) cL cH = cL := by
      intro q hq; simp [re35SepBel, hq, re35ExpCost_one]
    have hbelH : saiExpCost (re35SepBel qH qH) cL cH = cH := by
      simp [re35SepBel, re35ExpCost_zero]
    refine ⟨⟨fun t p => ?_, fun t => ?_, fun p => ?_, fun p hp => ?_⟩, fun t p hp hσ q => ?_⟩
    · cases t <;> simp only [re35SepSigma, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;>
        norm_num
    · rw [Finset.sum_pair hne]
      cases t <;> simp [re35SepSigma, hne, hne']
    · simp only [re35SepBel]
      split_ifs <;> norm_num
    · rcases Finset.mem_insert.1 hp with rfl | hp
      · simp [re35SepBel, re35SepSigma, hne]
      · rw [Finset.mem_singleton.1 hp]
        simp [re35SepBel, re35SepSigma, hne']
    · cases t
      · have hp' : p = qH := by
          by_contra hpne
          simp [re35SepSigma, hpne] at hσ
        rw [hp', hbelH]
        by_cases hq : q = qH
        · rw [hq, hbelH]
        · rw [hbel q hq]
          exact (re35R_le_BR hb m false q cL).trans h3
      · have hp' : p = qL := by
          by_contra hpne
          simp [re35SepSigma, hpne] at hσ
        rw [hp', hbel qL hne]
        by_cases hq : q = qH
        · rw [hq, hbelH]; exact h2
        · rw [hbel q hq]
          have := re35R_le_BR (δ := δ) (cL := cL) (cH := cH) (a := a) (d := d) hb m true q cL
          simp only [saiCost, ↓reduceIte] at this
          rwa [← h1] at this
  refine ⟨⟨fun ⟨μ, hE⟩ => ?_, fun h => ⟨_, suf h⟩⟩, suf⟩
  have hμL := re35Mix_low_only_mu hE.1 hqL hσL hHL
  have hμH := re35Mix_high_only_mu hE.1 hqH hLH hσH
  refine ⟨re35RedEq_low_only hb hd hc hδ hm hE hqL hσL hHL, ?_, ?_⟩
  · have := hE.2 true qL hqL hσL qH
    rwa [hμL, hμH, re35ExpCost_one, re35ExpCost_zero] at this
  · have h1 := hE.2 false qH hqH hσH (saiBR a b d cH m)
    have hmem := re35ExpCost_mem hc (hE.1.2.2.1 (saiBR a b d cH m)).1
      (hE.1.2.2.1 (saiBR a b d cH m)).2
    have h2 := re35R_mono (δ := δ) hb hd hc hδ hm m false (saiBR a b d cH m) le_rfl hmem.1
    rw [hμH, re35ExpCost_zero] at h1
    exact h2.trans h1

/-! ### Translation invariance and the characterisation -/

/-- Shifting the rival's mean price from `m` to `m'` shifts every reduced equilibrium by
`k = BR_H(m') − BR_H(m)` (the same shift for both types' best responses). -/
theorem re35RedEq_shift (hb : 0 < b) {m m' : ℝ} {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (hE : RE35RedEq a b d cL cH δ m S σ μ) :
    RE35RedEq a b d cL cH δ m'
      (S.map (Equiv.addRight (saiBR a b d cH m' - saiBR a b d cH m)).toEmbedding)
      (fun t p => σ t (p - (saiBR a b d cH m' - saiBR a b d cH m)))
      (fun p => μ (p - (saiBR a b d cH m' - saiBR a b d cH m))) := by
  set k := saiBR a b d cH m' - saiBR a b d cH m with hk
  have hkL : saiBR a b d cL m' - saiBR a b d cL m = k := by
    have e1 := re35BR_sub (a := a) (d := d) (cL := cL) (cH := cH) hb m'
    have e2 := re35BR_sub (a := a) (d := d) (cL := cL) (cH := cH) hb m
    rw [hk]; linarith
  have hR : ∀ t q c, re35R a b d cL cH δ m' t (q + k) c =
      re35R a b d cL cH δ m t q c + ((a + d * m' - b * saiCost cL cH t) ^ 2 / (4 * b) -
        (a + d * m - b * saiCost cL cH t) ^ 2 / (4 * b)) := by
    intro t q c
    rw [re35R_sq' hb, re35R_sq' hb]
    have : saiBR a b d (saiCost cL cH t) m' = saiBR a b d (saiCost cL cH t) m + k := by
      cases t
      · simp only [saiCost, Bool.false_eq_true, ↓reduceIte]; rw [hk]; ring
      · simp only [saiCost, ↓reduceIte]; linarith
    rw [this]
    ring
  obtain ⟨⟨h1, h2, h3, h4⟩, hIC⟩ := hE
  refine ⟨⟨fun t p => h1 t _, fun t => ?_, fun p => h3 _, fun p hp => ?_⟩,
    fun t p hp hσ q => ?_⟩
  · rw [Finset.sum_map]
    simpa using h2 t
  · obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_map.1 hp
    simpa using h4 p₀ hp₀
  · obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_map.1 hp
    simp only [Equiv.coe_toEmbedding, Equiv.coe_addRight, add_sub_cancel_right] at hσ ⊢
    have := hIC t p₀ hp₀ hσ (q - k)
    have e1 := hR t (q - k) (saiExpCost (μ (q - k)) cL cH)
    have e2 := hR t p₀ (saiExpCost (μ p₀) cL cH)
    rw [sub_add_cancel] at e1
    linarith

/-- For any offsets `o₁ o₂` of the two firms' mean prices from their high types' best
responses, the mean prices are uniquely determined: `m₁ = BR_H(m₂) + o₁`,
`m₂ = BR_H(m₁) + o₂` has exactly one solution (`|d| ≤ b`). -/
theorem re35_asym_means (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b) (o₁ o₂ : ℝ) :
    ∃! mm : ℝ × ℝ, mm.1 = saiBR a b d cH mm.2 + o₁ ∧ mm.2 = saiBR a b d cH mm.1 + o₂ := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  obtain ⟨D, hD⟩ : ∃ D, D = 4 * b ^ 2 - d ^ 2 := ⟨_, rfl⟩
  have hD0 : D ≠ 0 := by rw [hD]; linarith
  set A := (a + b * cH) / (2 * b)
  have hBR : ∀ m, saiBR a b d cH m = A + d / (2 * b) * m := by
    intro m; unfold saiBR; simp only [A]; field_simp; ring
  set k := d / (2 * b)
  have hk : 1 - k ^ 2 ≠ 0 := by
    have : k ^ 2 < 1 := by
      simp only [k]; rw [div_pow, div_lt_one (by positivity)]; nlinarith
    linarith
  refine ⟨((A + o₁ + k * (A + o₂)) / (1 - k ^ 2), (A + o₂ + k * (A + o₁)) / (1 - k ^ 2)),
    ⟨?_, ?_⟩, ?_⟩
  · simp only [hBR]; field_simp; ring
  · simp only [hBR]; field_simp; ring
  · rintro ⟨x, y⟩ ⟨h1, h2⟩
    simp only [hBR] at h1 h2
    simp only [Prod.mk.injEq]
    constructor
    · rw [eq_div_iff hk]; linear_combination h1 + k * h2
    · rw [eq_div_iff hk]; linear_combination h2 + k * h1

/-! ### An asymmetric equilibrium with a new outcome -/

/-- **Review Exercise 35(ii)**, asymmetric equilibria with outcomes no symmetric equilibrium
has: `a = b = 1`, `d = 1/2`, `c_L = 0`, `c_H = 1/10`, `δ = 1`. Firm 1 SEPARATES (low type
`203/300`, high type `233/300`, mean `109/150`) while firm 2 POOLS at `53/75`; in a symmetric
equilibrium both firms would reveal the same information. -/
theorem review_exercise_35_ii_asym_instance :
    IsRE35AsymPBE 1 1 (1 / 2) 0 (1 / 10) 1 {203 / 300, 233 / 300}
        (re35SepSigma (203 / 300) (233 / 300)) (re35SepBel (233 / 300)) {53 / 75}
        (fun _ _ => 1) (re35PoolBel (53 / 75)) ∧ (203 / 300 : ℝ) ≠ 233 / 300 := by
  have hne : (203 / 300 : ℝ) ≠ 233 / 300 := by norm_num
  refine ⟨(isRE35AsymPBE_iff (by norm_num) (by norm_num) _ _ _ _ _ _).2 ⟨?_, ?_⟩, hne⟩
  · rw [re35Pool_mean]
    refine (re35RedEq_sep_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [re35X, re35P2]) _ hne).2 ⟨?_, ?_, ?_⟩
    · norm_num [saiBR]
    · norm_num [re35R, re35G, saiProfit, saiBR, re35P2, saiCost]
    · norm_num [re35R, re35G, saiProfit, saiBR, re35P2, saiCost]
  · have hm : re35MixMean {203 / 300, 233 / 300} (re35SepSigma (203 / 300) (233 / 300)) =
        109 / 150 := by
      unfold re35MixMean re35SepSigma
      rw [Finset.sum_pair hne, Finset.sum_pair hne]
      norm_num
    rw [hm]
    refine (re35RedEq_pool_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [re35X, re35P2]) _ _).2.2 (fun t => ?_)
    cases t <;> norm_num [re35G, saiProfit, saiBR, re35P2, saiCost]

end TIO.InformationStrategicBehavior

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Review Exercise 35(ii): first-period strategies that are arbitrary probability measures

Tirole, Review Exercise 35(ii), p. 470. The symmetric dynamic game with first-period strategies
given by arbitrary probability measures on prices (`RE35MeasProfile`, `IsRE35MeasPBE`):
type `t` draws its price from `σ t`, and the belief `μ` after a price is a version of the
conditional probability of low cost (Bayes' rule as a density,
`σ L = (σ L + σ H).withDensity μ`). Optimality is required for almost every price of each
type.

* **Reduction.** Posterior means average to the prior also here (`re35Meas_expCost_sum`), so the
  continuation is `re35G` against the prior mean plus a constant (`re35MeasCont_eq`,
  `re35MeasPay_eq`), and an equilibrium is an a.e. solution of the reduced problem `re35R`
  (`isRE35MeasPBE_iff`).
* **Finite support.** Every such equilibrium is concentrated on at most five prices
  (`review_exercise_35_ii_measure_finite`): at most one price at which the low type is
  revealed, at most two at which the high type is, and at most two that are optimal for both
  types (`re35_three_shared`); prices optimal for one type only but with an interior posterior
  are null by Bayes' rule (`re35Meas_null_low`, `re35Meas_null_high`).
* **Reduction to finite support.** Its atoms then form a finitely supported equilibrium
  `IsRE35MixPBE` with the same mean price and the same payoffs
  (`review_exercise_35_ii_measure_to_finite`), and conversely every finitely supported
  equilibrium, as a sum of Dirac masses, is one (`review_exercise_35_ii_finite_to_measure`). So
  allowing infinite support adds no equilibria.
-/

namespace TIO.InformationStrategicBehavior

open TIO.ShortRunPriceCompetition MeasureTheory

variable {a b d cL cH δ : ℝ}

/-- A first-period profile with general probability measures: `σ t` is type `t`'s distribution
of first-period prices (`true` = low cost), with a finite mean; `μ` is a measurable belief with
values in `[0, 1]` that satisfies Bayes' rule in density form,
`σ L = (σ L + σ H).withDensity μ` (the prior is `1/2`). -/
def RE35MeasProfile (σ : Bool → Measure ℝ) (μ : ℝ → ℝ) : Prop :=
  (∀ t, IsProbabilityMeasure (σ t)) ∧ (∀ t, Integrable (fun p : ℝ => p) (σ t)) ∧
    Measurable μ ∧ (∀ p, 0 ≤ μ p ∧ μ p ≤ 1) ∧
    σ true = (σ true + σ false).withDensity (fun p => ENNReal.ofReal (μ p))

/-- The rival's expected first-period price. -/
noncomputable def re35MeasMean (σ : Bool → Measure ℝ) : ℝ :=
  (∫ p, p ∂σ true + ∫ p, p ∂σ false) / 2

/-- The expected second-period payoff of a firm with cost `c` believed to have mean cost `ci`,
averaged over the rival's type and first-period price. -/
noncomputable def re35MeasCont (a b d cL cH : ℝ) (σ : Bool → Measure ℝ) (μ : ℝ → ℝ)
    (c ci : ℝ) : ℝ :=
  (∫ p, re35G a b d c ci (saiExpCost (μ p) cL cH) ∂σ true +
    ∫ p, re35G a b d c ci (saiExpCost (μ p) cL cH) ∂σ false) / 2

/-- The variance of the rival's posterior mean cost. -/
noncomputable def re35MeasVar (cL cH : ℝ) (σ : Bool → Measure ℝ) (μ : ℝ → ℝ) : ℝ :=
  (∫ p, (saiExpCost (μ p) cL cH - (cL + cH) / 2) ^ 2 ∂σ true +
    ∫ p, (saiExpCost (μ p) cL cH - (cL + cH) / 2) ^ 2 ∂σ false) / 2

/-- The two-period payoff of type `t` charging `q` when the rival then believes it has low cost
with probability `ν`. -/
noncomputable def re35MeasPay (a b d cL cH δ : ℝ) (σ : Bool → Measure ℝ) (μ : ℝ → ℝ) (t : Bool)
    (q ν : ℝ) : ℝ :=
  saiProfit a b d (saiCost cL cH t) q (re35MeasMean σ) +
    δ * re35MeasCont a b d cL cH σ μ (saiCost cL cH t) (saiExpCost ν cL cH)

/-- **Review Exercise 35(ii)** (Tirole, p. 470) with first-period strategies that are arbitrary
probability measures: a symmetric perfect Bayesian equilibrium. The profile is consistent
(`RE35MeasProfile`), the continuation equilibrium is played after every pair of prices, and for
each type almost every price it charges is optimal against every deviation `q` (evaluated at
the belief `μ q`). -/
def IsRE35MeasPBE (a b d cL cH δ : ℝ) (σ : Bool → Measure ℝ) (μ : ℝ → ℝ) : Prop :=
  RE35MeasProfile σ μ ∧ ∀ t, ∀ᵐ p ∂σ t, ∀ q,
    re35MeasPay a b d cL cH δ σ μ t q (μ q) ≤ re35MeasPay a b d cL cH δ σ μ t p (μ p)

/-! ### Reduction -/

/-- Every continuous function of the belief is integrable. -/
theorem re35Meas_integrable {σ : Bool → Measure ℝ} {μ : ℝ → ℝ} (h : RE35MeasProfile σ μ)
    (t : Bool) {F : ℝ → ℝ} (hF : Continuous F) : Integrable (fun p => F (μ p)) (σ t) := by
  have := h.1 t
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hF.continuousOn
  exact Integrable.of_bound (hF.measurable.comp h.2.2.1).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun p => hC _ ⟨(h.2.2.2.1 p).1, (h.2.2.2.1 p).2⟩)

/-- Integrals of quadratic functions of the belief. -/
theorem re35Meas_integral_poly {σ : Bool → Measure ℝ} {μ : ℝ → ℝ} (h : RE35MeasProfile σ μ)
    (t : Bool) (A B C : ℝ) :
    ∫ p, (A + B * μ p + C * μ p ^ 2) ∂σ t =
      A + B * ∫ p, μ p ∂σ t + C * ∫ p, μ p ^ 2 ∂σ t := by
  have := h.1 t
  have i1 := re35Meas_integrable h t (F := fun x => x) continuous_id
  have i2 := re35Meas_integrable h t (F := fun x => x ^ 2) (continuous_pow 2)
  have j0 : Integrable (fun _ : ℝ => A) (σ t) := integrable_const A
  have j1 : Integrable (fun p => B * μ p) (σ t) := i1.const_mul B
  have j2 : Integrable (fun p => C * μ p ^ 2) (σ t) := i2.const_mul C
  have j01 : Integrable (fun p => A + B * μ p) (σ t) := j0.add j1
  rw [integral_add j01 j2, integral_add j0 j1, integral_const, integral_const_mul,
    integral_const_mul]
  simp

/-- Bayes' rule integrates to one: the expected posterior probability of low cost, summed over
the two types, is `1`. -/
theorem re35Meas_mu_sum {σ : Bool → Measure ℝ} {μ : ℝ → ℝ} (h : RE35MeasProfile σ μ) :
    ∫ p, μ p ∂σ true + ∫ p, μ p ∂σ false = 1 := by
  have := h.1 true
  have := h.1 false
  have i1 := re35Meas_integrable h true (F := fun x => x) continuous_id
  have i2 := re35Meas_integrable h false (F := fun x => x) continuous_id
  rw [← integral_add_measure i1 i2, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun p => (h.2.2.2.1 p).1) h.2.2.1.aestronglyMeasurable]
  have hB := congrArg (fun ν : Measure ℝ => ν Set.univ) h.2.2.2.2
  simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ] at hB
  rw [← hB]
  simp

/-- Posterior means average to the prior mean. -/
theorem re35Meas_expCost_sum {σ : Bool → Measure ℝ} {μ : ℝ → ℝ} (h : RE35MeasProfile σ μ) :
    ∫ p, saiExpCost (μ p) cL cH ∂σ true + ∫ p, saiExpCost (μ p) cL cH ∂σ false = cL + cH := by
  have e : ∀ p, saiExpCost (μ p) cL cH = cH + (cL - cH) * μ p + 0 * μ p ^ 2 := by
    intro p; unfold saiExpCost; ring
  simp only [e, re35Meas_integral_poly h]
  have := re35Meas_mu_sum h
  linear_combination (cL - cH) * this

/-- The continuation payoff is the payoff against a rival believed to have the prior mean cost
plus a term proportional to the variance of the rival's posterior mean. -/
theorem re35MeasCont_eq (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) {σ : Bool → Measure ℝ}
    {μ : ℝ → ℝ} (h : RE35MeasProfile σ μ) (c ci : ℝ) :
    re35MeasCont a b d cL cH σ μ c ci = re35G a b d c ci ((cL + cH) / 2) +
      (2 * b ^ 2 * d / (4 * b ^ 2 - d ^ 2)) ^ 2 / (4 * b) * re35MeasVar cL cH σ μ := by
  set G₀ := re35G a b d c ci ((cL + cH) / 2)
  set k₁ := 2 * (a + d * re35P2 a b d ((cL + cH) / 2) ci - b * c) *
    (2 * b ^ 2 * d / (4 * b ^ 2 - d ^ 2)) / (4 * b)
  set k₂ := (2 * b ^ 2 * d / (4 * b ^ 2 - d ^ 2)) ^ 2 / (4 * b)
  set β := cL - cH
  set γ := cH - (cL + cH) / 2
  have eG : ∀ p, re35G a b d c ci (saiExpCost (μ p) cL cH) =
      (G₀ + k₁ * γ + k₂ * γ ^ 2) + (k₁ * β + 2 * k₂ * β * γ) * μ p + (k₂ * β ^ 2) * μ p ^ 2 := by
    intro p
    rw [re35G_expand hb hd c ci _ ((cL + cH) / 2)]
    unfold saiExpCost
    simp only [G₀, k₁, k₂, β, γ]
    ring
  have eV : ∀ p, (saiExpCost (μ p) cL cH - (cL + cH) / 2) ^ 2 =
      γ ^ 2 + (2 * β * γ) * μ p + β ^ 2 * μ p ^ 2 := by
    intro p
    unfold saiExpCost
    simp only [β, γ]
    ring
  unfold re35MeasCont re35MeasVar
  simp only [eG, eV, re35Meas_integral_poly h]
  have hs := re35Meas_mu_sum h
  have hγ : γ + β / 2 = 0 := by simp only [β, γ]; ring
  linear_combination (k₁ * β / 2) * hs + k₁ * hγ

/-- **Reduction.** The two-period payoff is the reduced payoff `re35R` at the rival's mean price
plus a constant. -/
theorem re35MeasPay_eq (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) {σ : Bool → Measure ℝ}
    {μ : ℝ → ℝ} (h : RE35MeasProfile σ μ) (t : Bool) (q ν : ℝ) :
    re35MeasPay a b d cL cH δ σ μ t q ν =
      re35R a b d cL cH δ (re35MeasMean σ) t q (saiExpCost ν cL cH) +
        δ * ((2 * b ^ 2 * d / (4 * b ^ 2 - d ^ 2)) ^ 2 / (4 * b) * re35MeasVar cL cH σ μ) := by
  unfold re35MeasPay re35R
  rw [re35MeasCont_eq hb hd h]
  ring

/-- **Review Exercise 35(ii)**, reduction for measure strategies: a profile is an equilibrium
iff it is consistent and, for each type, almost every price it charges solves the reduced
problem `re35R` at the rival's mean price. -/
theorem isRE35MeasPBE_iff (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (σ : Bool → Measure ℝ)
    (μ : ℝ → ℝ) :
    IsRE35MeasPBE a b d cL cH δ σ μ ↔ RE35MeasProfile σ μ ∧ ∀ t, ∀ᵐ p ∂σ t, ∀ q,
      re35R a b d cL cH δ (re35MeasMean σ) t q (saiExpCost (μ q) cL cH) ≤
        re35R a b d cL cH δ (re35MeasMean σ) t p (saiExpCost (μ p) cL cH) := by
  constructor
  · rintro ⟨h, hIC⟩
    refine ⟨h, fun t => (hIC t).mono fun p hp q => ?_⟩
    have := hp q
    rw [re35MeasPay_eq hb hd h, re35MeasPay_eq hb hd h] at this
    linarith
  · rintro ⟨h, hIC⟩
    refine ⟨h, fun t => (hIC t).mono fun p hp q => ?_⟩
    rw [re35MeasPay_eq hb hd h, re35MeasPay_eq hb hd h]
    linarith [hp q]

/-! ### Finite support -/

/-- Bayes' rule, high side: a set that is null for the low type carries no mass of the high type
where the posterior of low cost is positive. -/
theorem re35Meas_null_high {σ : Bool → Measure ℝ} {μ : ℝ → ℝ} (h : RE35MeasProfile σ μ)
    {N : Set ℝ} (hN : σ true N = 0) : σ false (N ∩ {p | 0 < μ p}) = 0 := by
  set N' := toMeasurable (σ true) N
  have hN'm : MeasurableSet N' := measurableSet_toMeasurable _ _
  have hN'0 : σ true N' = 0 := by rw [measure_toMeasurable]; exact hN
  have hB := congrArg (fun ν : Measure ℝ => ν N') h.2.2.2.2
  simp only [withDensity_apply _ hN'm] at hB
  rw [hN'0, eq_comm] at hB
  have hμm : Measurable fun p => ENNReal.ofReal (μ p) := ENNReal.measurable_ofReal.comp h.2.2.1
  have hB' := (setLIntegral_eq_zero_iff hN'm hμm).1 hB
  have hz : ∀ᵐ x ∂σ false, x ∈ N' → ENNReal.ofReal (μ x) = 0 :=
    hB'.filter_mono (ae_mono (Measure.le_add_left le_rfl))
  rw [ae_iff] at hz
  refine measure_mono_null (fun x hx => ?_) hz
  simp only [Set.mem_ofPred_eq, not_imp, ENNReal.ofReal_eq_zero, not_le]
  exact ⟨subset_toMeasurable _ _ hx.1, hx.2⟩

/-- Bayes' rule, low side: a set that is null for the high type carries no mass of the low type
where the posterior of low cost is below one. -/
theorem re35Meas_null_low {σ : Bool → Measure ℝ} {μ : ℝ → ℝ} (h : RE35MeasProfile σ μ)
    {N : Set ℝ} (hN : σ false N = 0) : σ true (N ∩ {p | μ p < 1}) = 0 := by
  have := h.1 true
  set N' := toMeasurable (σ false) N
  have hN'm : MeasurableSet N' := measurableSet_toMeasurable _ _
  have hN'0 : σ false N' = 0 := by rw [measure_toMeasurable]; exact hN
  set ν := σ true + σ false
  have hμm : Measurable fun p => ENNReal.ofReal (μ p) := ENNReal.measurable_ofReal.comp h.2.2.1
  have hB : σ true N' = ∫⁻ p in N', ENNReal.ofReal (μ p) ∂ν := by
    have := congrArg (fun ν : Measure ℝ => ν N') h.2.2.2.2
    simpa only [withDensity_apply _ hN'm] using this
  have e2 : ν N' = ∫⁻ p in N', ENNReal.ofReal (μ p) ∂ν +
      ∫⁻ p in N', ENNReal.ofReal (1 - μ p) ∂ν := by
    rw [← lintegral_add_left hμm, ← setLIntegral_one]
    congr 1
    funext p
    rw [← ENNReal.ofReal_add (h.2.2.2.1 p).1 (by linarith [(h.2.2.2.1 p).2])]
    simp
  have e3 : σ false N' = ∫⁻ p in N', ENNReal.ofReal (1 - μ p) ∂ν := by
    have e4 : ν N' = σ true N' + σ false N' := Measure.add_apply _ _ _
    rw [e4, hB] at e2
    exact (ENNReal.add_right_inj (by rw [← hB]; exact measure_ne_top _ _)).1 e2
  rw [hN'0, eq_comm] at e3
  have hm1 : Measurable fun p => ENNReal.ofReal (1 - μ p) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub h.2.2.1)
  have e3' := (setLIntegral_eq_zero_iff hN'm hm1).1 e3
  have hz : ∀ᵐ x ∂σ true, x ∈ N' → ENNReal.ofReal (1 - μ x) = 0 :=
    e3'.filter_mono (ae_mono (Measure.le_add_right le_rfl))
  rw [ae_iff] at hz
  refine measure_mono_null (fun x hx => ?_) hz
  simp only [Set.mem_ofPred_eq, not_imp, ENNReal.ofReal_eq_zero, not_le]
  exact ⟨subset_toMeasurable _ _ hx.1, by linarith [hx.2.out]⟩

/-- **Review Exercise 35(ii)**, infinite support adds nothing: every equilibrium with first-period
strategies that are arbitrary probability measures is concentrated on a finite set of at most
five prices (for both types). -/
theorem review_exercise_35_ii_measure_finite (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH) {σ : Bool → Measure ℝ}
    {μ : ℝ → ℝ} (hE : IsRE35MeasPBE a b d cL cH δ σ μ) :
    ∃ F : Finset ℝ, F.card ≤ 5 ∧ σ true (↑F)ᶜ = 0 ∧ σ false (↑F)ᶜ = 0 := by
  classical
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  obtain ⟨h, hIC⟩ := (isRE35MeasPBE_iff hb hd σ μ).1 hE
  set m := re35MeasMean σ
  set A : Bool → Set ℝ := fun t => {p | ∀ q,
    re35R a b d cL cH δ m t q (saiExpCost (μ q) cL cH) ≤
      re35R a b d cL cH δ m t p (saiExpCost (μ p) cL cH)} with hAdef
  have hA : ∀ t, σ t (A t)ᶜ = 0 := fun t => ae_iff.1 (hIC t)
  have hmem : ∀ q, cL ≤ saiExpCost (μ q) cL cH :=
    fun q => (re35ExpCost_mem hc.le (h.2.2.2.1 q).1 (h.2.2.2.1 q).2).1
  have hval : ∀ t p p', p ∈ A t → p' ∈ A t →
      re35R a b d cL cH δ m t p (saiExpCost (μ p) cL cH) =
        re35R a b d cL cH δ m t p' (saiExpCost (μ p') cL cH) :=
    fun t p p' hp hp' => le_antisymm (hp' p) (hp p')
  have hBR : ∀ p ∈ A true, re35R a b d cL cH δ m true (saiBR a b d cL m) cL ≤
      re35R a b d cL cH δ m true p (saiExpCost (μ p) cL cH) := fun p hp =>
    (re35R_mono hb hd hc.le hδ hm m true _ le_rfl (hmem _)).trans (hp _)
  -- revealed low type
  obtain ⟨FL, hFL, hFLs⟩ := re35_set_le_one (T := {p | p ∈ A true ∧ μ p = 1})
    (x₀ := saiBR a b d cL m) (fun p hp => by
      have hh := hBR p hp.1
      rw [hp.2, re35ExpCost_one, re35R_sq' hb, re35R_sq' hb] at hh
      simp only [saiCost, ↓reduceIte, sub_self] at hh
      have : (p - saiBR a b d cL m) ^ 2 = 0 := by
        nlinarith [sq_nonneg (p - saiBR a b d cL m)]
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      linarith)
  -- revealed high type
  have hHeq : ∀ x y, x ∈ {p | p ∈ A false ∧ μ p = 0} → y ∈ {p | p ∈ A false ∧ μ p = 0} →
      (y - saiBR a b d cH m) ^ 2 = (x - saiBR a b d cH m) ^ 2 := by
    intro x y hx hy
    have e := hval false y x hy.1 hx.1
    rw [hx.2, hy.2, re35ExpCost_zero, re35R_sq' hb, re35R_sq' hb] at e
    simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at e
    have : b * (y - saiBR a b d cH m) ^ 2 = b * (x - saiBR a b d cH m) ^ 2 := by linarith
    exact mul_left_cancel₀ hb.ne' this
  obtain ⟨FH, hFH, hFHs⟩ := re35_set_le_two (T := {p | p ∈ A false ∧ μ p = 0})
    (fun x hx y hy z hz hxy hxz hyz =>
      re35_three_equidist hxy hxz hyz (hHeq x y hx hy) (hHeq x z hx hz))
  -- shared
  obtain ⟨FS, hFS, hFSs⟩ := re35_set_le_two (T := A true ∩ A false)
    (fun x hx y hy z hz hxy hxz hyz =>
      re35_three_shared hb hc hm m hxy hxz hyz (hval true y x hy.1 hx.1)
        (hval true z x hz.1 hx.1) (hval false y x hy.2 hx.2) (hval false z x hz.2 hx.2)
        (hBR x hx.1))
  refine ⟨FL ∪ FH ∪ FS, ?_, ?_, ?_⟩
  · have h1 := Finset.card_union_le (FL ∪ FH) FS
    have h2 := Finset.card_union_le FL FH
    omega
  · have hsub : (↑(FL ∪ FH ∪ FS) : Set ℝ)ᶜ ⊆ (A true)ᶜ ∪ ((A false)ᶜ ∩ {p | μ p < 1}) := by
      intro p hp
      simp only [Finset.coe_union, Set.compl_union, Set.mem_inter_iff, Set.mem_compl_iff,
        Finset.mem_coe] at hp
      by_cases hpA : p ∈ A true
      · refine Or.inr ⟨fun hpH => hp.2 (hFSs ⟨hpA, hpH⟩), ?_⟩
        exact lt_of_le_of_ne (h.2.2.2.1 p).2 (fun h1 => hp.1.1 (hFLs ⟨hpA, h1⟩))
      · exact Or.inl hpA
    exact measure_mono_null hsub (measure_union_null (hA true) (re35Meas_null_low h (hA false)))
  · have hsub : (↑(FL ∪ FH ∪ FS) : Set ℝ)ᶜ ⊆ (A false)ᶜ ∪ ((A true)ᶜ ∩ {p | 0 < μ p}) := by
      intro p hp
      simp only [Finset.coe_union, Set.compl_union, Set.mem_inter_iff, Set.mem_compl_iff,
        Finset.mem_coe] at hp
      by_cases hpA : p ∈ A false
      · refine Or.inr ⟨fun hpL => hp.2 (hFSs ⟨hpL, hpA⟩), ?_⟩
        exact lt_of_le_of_ne (h.2.2.2.1 p).1 (fun h1 => hp.1.2 (hFHs ⟨hpA, h1.symm⟩))
      · exact Or.inl hpA
    exact measure_mono_null hsub
      (measure_union_null (hA false) (re35Meas_null_high h (hA true)))

/-! ### Reduction to finite support -/

/-- The integral against a measure concentrated on a finite set is the sum over its atoms. -/
theorem re35Meas_integral_finset {ν : Measure ℝ} {F : Finset ℝ} (hF : ν (↑F)ᶜ = 0)
    {f : ℝ → ℝ} (hf : Integrable f ν) : ∫ p, f p ∂ν = ∑ p ∈ F, ν.real {p} * f p := by
  have hr : ν.restrict ↑F = ν := Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hF)
  calc ∫ p, f p ∂ν = ∫ p in ↑F, f p ∂ν := by rw [hr]
    _ = ∑ p ∈ F, ν.real {p} • f p := setIntegral_finset F hf.integrableOn
    _ = ∑ p ∈ F, ν.real {p} * f p := by simp only [smul_eq_mul]

/-- The second-period payoff is a continuous function of the belief. -/
theorem re35G_continuous_belief (c ci : ℝ) :
    Continuous fun x => re35G a b d c ci (saiExpCost x cL cH) := by
  unfold re35G saiProfit saiBR re35P2 saiExpCost
  fun_prop

/-- **Review Exercise 35(ii)**, infinite support reduces to finite support: every equilibrium with
measure strategies is concentrated on at most five prices, and its atoms (with the same beliefs)
form a finitely supported equilibrium `IsRE35MixPBE` with the same mean price and the same
two-period payoffs at every price and belief. -/
theorem review_exercise_35_ii_measure_to_finite (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH) {σ : Bool → Measure ℝ}
    {μ : ℝ → ℝ} (hE : IsRE35MeasPBE a b d cL cH δ σ μ) :
    ∃ F : Finset ℝ, F.card ≤ 5 ∧ (∀ t, σ t (↑F)ᶜ = 0) ∧
      IsRE35MixPBE a b d cL cH δ F (fun t p => (σ t).real {p}) μ ∧
      re35MixMean F (fun t p => (σ t).real {p}) = re35MeasMean σ ∧
      ∀ t q ν, re35MixPay a b d cL cH δ F (fun t p => (σ t).real {p}) μ t q ν =
        re35MeasPay a b d cL cH δ σ μ t q ν := by
  obtain ⟨F, hcard, hT, hF⟩ := review_exercise_35_ii_measure_finite hb hd1 hd2 hc hδ hm hE
  have h := hE.1
  have hFt : ∀ t, σ t (↑F)ᶜ = 0 := by
    intro t
    cases t
    · exact hF
    · exact hT
  have hmean : re35MixMean F (fun t p => (σ t).real {p}) = re35MeasMean σ := by
    unfold re35MixMean re35MeasMean
    rw [re35Meas_integral_finset (hFt true) (h.2.1 true),
      re35Meas_integral_finset (hFt false) (h.2.1 false)]
  have hcont : ∀ c ci, re35MixCont a b d cL cH F (fun t p => (σ t).real {p}) μ c ci =
      re35MeasCont a b d cL cH σ μ c ci := by
    intro c ci
    unfold re35MixCont re35MeasCont
    rw [re35Meas_integral_finset (hFt true)
        (re35Meas_integrable h true (re35G_continuous_belief c ci)),
      re35Meas_integral_finset (hFt false)
        (re35Meas_integrable h false (re35G_continuous_belief c ci))]
  have hpay : ∀ t q ν, re35MixPay a b d cL cH δ F (fun t p => (σ t).real {p}) μ t q ν =
      re35MeasPay a b d cL cH δ σ μ t q ν := by
    intro t q ν
    unfold re35MixPay re35MeasPay
    rw [hmean, hcont]
  refine ⟨F, hcard, hFt, ⟨⟨fun t p => measureReal_nonneg, fun t => ?_, h.2.2.2.1,
    fun p _ => ?_⟩, fun t p _ hσ q => ?_⟩, hmean, hpay⟩
  · have := h.1 t
    have e := re35Meas_integral_finset (hFt t) (integrable_const (1 : ℝ))
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at e
    exact e.symm
  · have hB := congrArg (fun ν : Measure ℝ => ν {p}) h.2.2.2.2
    simp only [withDensity_apply _ (measurableSet_singleton p), lintegral_singleton,
      Measure.add_apply] at hB
    have := h.1 true
    have := h.1 false
    have hr : (σ true {p}).toReal =
        μ p * ((σ true {p}).toReal + (σ false {p}).toReal) := by
      conv_lhs => rw [hB]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (h.2.2.2.1 p).1,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    simp only [measureReal_def]
    exact hr.symm
  · have hP : ∀ q, re35MeasPay a b d cL cH δ σ μ t q (μ q) ≤
        re35MeasPay a b d cL cH δ σ μ t p (μ p) := by
      by_contra hneg
      have h0 := ae_iff.1 (hE.2 t)
      have : σ t {p} = 0 := measure_mono_null (fun x hx => by
        rw [Set.mem_singleton_iff.1 hx]; exact hneg) h0
      have : (σ t).real {p} = 0 := by simp [measureReal_def, this]
      linarith
    rw [hpay, hpay]
    exact hP q

/-- A finitely supported strategy as a measure: `∑_{p ∈ S} σ t p · δ_p`. -/
noncomputable def re35DiracMeas (S : Finset ℝ) (σ : Bool → ℝ → ℝ) : Bool → Measure ℝ :=
  fun t => ∑ p ∈ S, ENNReal.ofReal (σ t p) • Measure.dirac p

/-- The beliefs `μ` on `S`, made measurable by setting them to `1` (low cost, the pessimistic
belief) off `S`. -/
noncomputable def re35PessBel (S : Finset ℝ) (μ : ℝ → ℝ) : ℝ → ℝ :=
  fun x => 1 + ∑ p ∈ S, (μ p - 1) * Set.indicator {p} (fun _ => (1 : ℝ)) x

/-- `re35PessBel` agrees with `μ` on `S`. -/
theorem re35PessBel_mem {S : Finset ℝ} {μ : ℝ → ℝ} {x : ℝ} (hx : x ∈ S) :
    re35PessBel S μ x = μ x := by
  unfold re35PessBel
  rw [Finset.sum_eq_single x (fun p _ hpx => by
    rw [Set.indicator_of_notMem (by simpa using (Ne.symm hpx)), mul_zero])
    (fun h => absurd hx h)]
  simp

/-- `re35PessBel` is `1` off `S`. -/
theorem re35PessBel_not_mem {S : Finset ℝ} {μ : ℝ → ℝ} {x : ℝ} (hx : x ∉ S) :
    re35PessBel S μ x = 1 := by
  unfold re35PessBel
  rw [Finset.sum_eq_zero (fun p hp => by
    rw [Set.indicator_of_notMem (by
      simp only [Set.mem_singleton_iff]; exact fun e => hx (e ▸ hp)), mul_zero])]
  simp

/-- Integrals against `re35DiracMeas` are weighted sums. -/
theorem re35DiracMeas_integral {S : Finset ℝ} {σ : Bool → ℝ → ℝ} (hσ : ∀ t p, 0 ≤ σ t p)
    (t : Bool) (f : ℝ → ℝ) : ∫ p, f p ∂re35DiracMeas S σ t = ∑ p ∈ S, σ t p * f p := by
  unfold re35DiracMeas
  rw [integral_finsetSum_measure (fun p _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hσ t p), smul_eq_mul]

/-- `withDensity` commutes with finite sums of measures. -/
theorem re35_withDensity_finsetSum (S : Finset ℝ) (ν : ℝ → Measure ℝ) (f : ℝ → ENNReal) :
    (∑ p ∈ S, ν p).withDensity f = ∑ p ∈ S, (ν p).withDensity f := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx,
      withDensity_add_measure, ih]

/-- **Review Exercise 35(ii)**, the converse of `review_exercise_35_ii_measure_to_finite`: every
finitely supported equilibrium, written as sums of Dirac masses with the beliefs made
pessimistic off its support, is an equilibrium with measure strategies, with the same mean
price. -/
theorem review_exercise_35_ii_finite_to_measure (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH) {S : Finset ℝ}
    {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ} (hE : IsRE35MixPBE a b d cL cH δ S σ μ) :
    IsRE35MeasPBE a b d cL cH δ (re35DiracMeas S σ) (re35PessBel S μ) ∧
      re35MeasMean (re35DiracMeas S σ) = re35MixMean S σ := by
  classical
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  obtain ⟨h, hIC⟩ := (isRE35MixPBE_iff hb hd S σ μ).1 hE
  have hint := re35DiracMeas_integral (S := S) h.1
  have hmean : re35MeasMean (re35DiracMeas S σ) = re35MixMean S σ := by
    unfold re35MeasMean re35MixMean
    rw [hint, hint]
  have hcont : ∀ c ci, re35MeasCont a b d cL cH (re35DiracMeas S σ) (re35PessBel S μ) c ci =
      re35MixCont a b d cL cH S σ μ c ci := by
    intro c ci
    unfold re35MeasCont re35MixCont
    rw [hint, hint]
    congr 2 <;> refine Finset.sum_congr rfl fun p hp => ?_ <;> rw [re35PessBel_mem hp]
  have hpay : ∀ t q ν, re35MeasPay a b d cL cH δ (re35DiracMeas S σ) (re35PessBel S μ) t q ν =
      re35MixPay a b d cL cH δ S σ μ t q ν := by
    intro t q ν
    unfold re35MeasPay re35MixPay
    rw [hmean, hcont]
  have hbel : ∀ q, 0 ≤ re35PessBel S μ q ∧ re35PessBel S μ q ≤ 1 := by
    intro q
    by_cases hq : q ∈ S
    · rw [re35PessBel_mem hq]; exact h.2.2.1 q
    · rw [re35PessBel_not_mem hq]; norm_num
  have hmeas : Measurable (re35PessBel S μ) :=
    measurable_const.add (Finset.measurable_sum _ fun p _ =>
      measurable_const.mul (measurable_const.indicator (measurableSet_singleton p)))
  have hprob : ∀ t, IsProbabilityMeasure (re35DiracMeas S σ t) := by
    intro t
    constructor
    unfold re35DiracMeas
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => h.1 t p), h.2.1 t, ENNReal.ofReal_one]
  have hBayes : re35DiracMeas S σ true =
      (re35DiracMeas S σ true + re35DiracMeas S σ false).withDensity
        (fun p => ENNReal.ofReal (re35PessBel S μ p)) := by
    unfold re35DiracMeas
    rw [withDensity_add_measure, re35_withDensity_finsetSum, re35_withDensity_finsetSum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [withDensity_smul_measure, withDensity_smul_measure, dirac_withDensity, smul_smul,
      smul_smul, ← add_smul, re35PessBel_mem hp]
    congr 1
    rw [← ENNReal.ofReal_mul (h.1 true p), ← ENNReal.ofReal_mul (h.1 false p),
      ← ENNReal.ofReal_add (mul_nonneg (h.1 true p) (h.2.2.1 p).1)
        (mul_nonneg (h.1 false p) (h.2.2.1 p).1)]
    congr 1
    linear_combination -(h.2.2.2 p hp)
  refine ⟨⟨⟨hprob, fun t => ?_, hmeas, hbel, hBayes⟩, fun t => ?_⟩, hmean⟩
  · unfold re35DiracMeas
    exact integrable_finsetSum_measure.2 (fun p _ =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
  · rw [ae_iff]
    unfold re35DiracMeas
    rw [Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Measure.smul_apply, Measure.dirac_apply, smul_eq_mul]
    rcases (h.1 t p).lt_or_eq with hσ | hσ
    · have hP : ∀ q, re35MeasPay a b d cL cH δ (re35DiracMeas S σ) (re35PessBel S μ) t q
          (re35PessBel S μ q) ≤
          re35MeasPay a b d cL cH δ (re35DiracMeas S σ) (re35PessBel S μ) t p
            (re35PessBel S μ p) := by
        intro q
        rw [hpay, hpay, re35PessBel_mem hp, re35MixPay_eq hb hd h, re35MixPay_eq hb hd h]
        have hq' := hIC t p hp hσ q
        have hmon : re35R a b d cL cH δ (re35MixMean S σ) t q
            (saiExpCost (re35PessBel S μ q) cL cH) ≤
            re35R a b d cL cH δ (re35MixMean S σ) t q (saiExpCost (μ q) cL cH) := by
          by_cases hq : q ∈ S
          · rw [re35PessBel_mem hq]
          · rw [re35PessBel_not_mem hq, re35ExpCost_one]
            exact re35R_mono hb hd hc.le hδ hm _ t q le_rfl
              (re35ExpCost_mem hc.le (h.2.2.1 q).1 (h.2.2.1 q).2).1
        linarith
      rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq, not_not]; exact hP),
        mul_zero]
    · rw [← hσ, ENNReal.ofReal_zero, zero_mul]

end TIO.InformationStrategicBehavior

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Review Exercise 35(ii): the intuitive criterion in the asymmetric game

Tirole, Review Exercise 35(ii), p. 470. The Cho-Kreps criterion applied to each firm's off-path
prices, given the rival's strategy (`RE35FirmIntuitive`, `RE35AsymIntuitive`); for a symmetric
profile it is `RE35Intuitive` (`re35AsymIntuitive_iff_sym`). In reduced form it is the criterion
of the reduced problem at the rival's mean price (`RE35RedIntuitive`, `re35FirmIntuitive_iff`).

* **Per-firm selection.** All the selection results hold in the reduced problem at an ARBITRARY
  mean price `m`: a shared price needs `Y(c) ≤ 2x + κ(c)` (`re35RedEq_shared_intuitive`); without
  shared prices the low type plays `BR_L(m)` and the high type `BR_L(m) + gap`, each for sure,
  and `RE35HIC` holds (`re35RedEq_intuitive_sep`); under `RE35SC` that is the only possibility
  (`re35RedEq_intuitive`).
* **No shifted condition is needed.** `RE35SC`, `re35Gap` and `RE35HIC` involve only distances to
  the best responses and reputations, never the mean price, so the translation
  `re35RedEq_shift` leaves them unchanged: the same `RE35SC` works at every rival mean, and the
  selection cannot fail asymmetrically when it holds symmetrically.
* **Asymmetric selection.** Under `RE35SC`, every asymmetric equilibrium passing the criterion has
  both firms playing the least-cost separating profile `re35LCL`, `re35LCH`: it is the symmetric
  least-cost equilibrium (`review_exercise_35_ii_asym_intuitive`; the two mean prices coincide,
  `re35_asym_sym_means`). Without single crossing, among equilibria where neither firm has a
  shared price the same conclusion holds (`review_exercise_35_ii_asym_intuitive_sep`). The
  least-cost profile passes the criterion iff `RE35HIC` (`review_exercise_35_ii_asym_least_cost`).
* The asymmetric equilibrium of `review_exercise_35_ii_asym_instance` (firm 2 pools) FAILS the
  criterion (`review_exercise_35_ii_asym_instance_not_intuitive`).
-/

namespace TIO.InformationStrategicBehavior

open TIO.ShortRunPriceCompetition Finset

variable {a b d cL cH δ : ℝ}

/-- **The intuitive criterion for one firm** (two-type Cho-Kreps, as `RE35Intuitive`): the firm
uses `(S, σ)` with beliefs `μ` about it; its payoffs are evaluated against the rival's profile
`(S', σ', μ')`. At an off-path price `q` of the firm: if `q` is equilibrium-dominated for the low
type, the high type must not gain with belief "high cost", and symmetrically. -/
def RE35FirmIntuitive (a b d cL cH δ : ℝ) (S : Finset ℝ) (σ : Bool → ℝ → ℝ) (μ : ℝ → ℝ)
    (S' : Finset ℝ) (σ' : Bool → ℝ → ℝ) (μ' : ℝ → ℝ) : Prop :=
  ∀ q, (∀ t, q ∈ S → σ t q = 0) → ∀ pL ∈ S, 0 < σ true pL → ∀ pH ∈ S, 0 < σ false pH →
    ((∀ ν, 0 ≤ ν → ν ≤ 1 → re35MixPay a b d cL cH δ S' σ' μ' true q ν <
        re35MixPay a b d cL cH δ S' σ' μ' true pL (μ pL)) →
      re35MixPay a b d cL cH δ S' σ' μ' false q 0 ≤
        re35MixPay a b d cL cH δ S' σ' μ' false pH (μ pH)) ∧
    ((∀ ν, 0 ≤ ν → ν ≤ 1 → re35MixPay a b d cL cH δ S' σ' μ' false q ν <
        re35MixPay a b d cL cH δ S' σ' μ' false pH (μ pH)) →
      re35MixPay a b d cL cH δ S' σ' μ' true q 1 ≤
        re35MixPay a b d cL cH δ S' σ' μ' true pL (μ pL))

/-- **The intuitive criterion in the asymmetric game**: each firm passes it given the rival's
strategy. -/
def RE35AsymIntuitive (a b d cL cH δ : ℝ) (S₁ : Finset ℝ) (σ₁ : Bool → ℝ → ℝ) (μ₁ : ℝ → ℝ)
    (S₂ : Finset ℝ) (σ₂ : Bool → ℝ → ℝ) (μ₂ : ℝ → ℝ) : Prop :=
  RE35FirmIntuitive a b d cL cH δ S₁ σ₁ μ₁ S₂ σ₂ μ₂ ∧
    RE35FirmIntuitive a b d cL cH δ S₂ σ₂ μ₂ S₁ σ₁ μ₁

/-- For a symmetric profile the asymmetric criterion is `RE35Intuitive`. -/
theorem re35AsymIntuitive_iff_sym (S : Finset ℝ) (σ : Bool → ℝ → ℝ) (μ : ℝ → ℝ) :
    RE35AsymIntuitive a b d cL cH δ S σ μ S σ μ ↔ RE35Intuitive a b d cL cH δ S σ μ :=
  ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

/-- The intuitive criterion in the reduced problem at an exogenous rival mean price `m`. -/
def RE35RedIntuitive (a b d cL cH δ m : ℝ) (S : Finset ℝ) (σ : Bool → ℝ → ℝ) (μ : ℝ → ℝ) :
    Prop :=
  ∀ q, (∀ t, q ∈ S → σ t q = 0) → ∀ pL ∈ S, 0 < σ true pL → ∀ pH ∈ S, 0 < σ false pH →
    (re35R a b d cL cH δ m true q cH < re35R a b d cL cH δ m true pL (saiExpCost (μ pL) cL cH) →
      re35R a b d cL cH δ m false q cH ≤ re35R a b d cL cH δ m false pH (saiExpCost (μ pH) cL cH)) ∧
    (re35R a b d cL cH δ m false q cH < re35R a b d cL cH δ m false pH (saiExpCost (μ pH) cL cH) →
      re35R a b d cL cH δ m true q cL ≤ re35R a b d cL cH δ m true pL (saiExpCost (μ pL) cL cH))

/-- The firm's criterion is the reduced criterion at the rival's mean price. -/
theorem re35FirmIntuitive_iff (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL ≤ cH) (hδ : 0 ≤ δ)
    (hm : 0 ≤ re35X a b d cL cH cL cH) {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    {S' : Finset ℝ} {σ' : Bool → ℝ → ℝ} {μ' : ℝ → ℝ} (h' : RE35MixProfile S' σ' μ') :
    RE35FirmIntuitive a b d cL cH δ S σ μ S' σ' μ' ↔
      RE35RedIntuitive a b d cL cH δ (re35MixMean S' σ') S σ μ := by
  have hdom : ∀ t q p, (∀ ν, 0 ≤ ν → ν ≤ 1 → re35MixPay a b d cL cH δ S' σ' μ' t q ν <
      re35MixPay a b d cL cH δ S' σ' μ' t p (μ p)) ↔
      re35R a b d cL cH δ (re35MixMean S' σ') t q cH <
        re35R a b d cL cH δ (re35MixMean S' σ') t p (saiExpCost (μ p) cL cH) := by
    intro t q p
    simp only [re35MixPay_eq hb hd h']
    constructor
    · intro H
      have := H 0 le_rfl zero_le_one
      rw [re35ExpCost_zero] at this
      linarith
    · intro H ν h0 h1
      have hmem := re35ExpCost_mem hc h0 h1
      have := re35R_mono (δ := δ) hb hd hc hδ hm (re35MixMean S' σ') t q hmem.1 hmem.2
      linarith
  have e0 : ∀ t q p, re35MixPay a b d cL cH δ S' σ' μ' t q 0 ≤
      re35MixPay a b d cL cH δ S' σ' μ' t p (μ p) ↔
      re35R a b d cL cH δ (re35MixMean S' σ') t q cH ≤
        re35R a b d cL cH δ (re35MixMean S' σ') t p (saiExpCost (μ p) cL cH) := by
    intro t q p
    rw [re35MixPay_eq hb hd h', re35MixPay_eq hb hd h', re35ExpCost_zero]
    constructor <;> intro H <;> linarith
  have e1 : ∀ t q p, re35MixPay a b d cL cH δ S' σ' μ' t q 1 ≤
      re35MixPay a b d cL cH δ S' σ' μ' t p (μ p) ↔
      re35R a b d cL cH δ (re35MixMean S' σ') t q cL ≤
        re35R a b d cL cH δ (re35MixMean S' σ') t p (saiExpCost (μ p) cL cH) := by
    intro t q p
    rw [re35MixPay_eq hb hd h', re35MixPay_eq hb hd h', re35ExpCost_one]
    constructor <;> intro H <;> linarith
  unfold RE35FirmIntuitive RE35RedIntuitive
  simp only [hdom, e0, e1]


/-- **The intuitive criterion against shared prices, at any rival mean price `m`**
(`review_exercise_35_ii_shared_intuitive` for the reduced problem). -/
theorem re35RedEq_shared_intuitive (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 < δ) (hd0 : d ≠ 0) (hm : 0 ≤ re35X a b d cL cH cL cH)
    {m : ℝ} {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (hE : RE35RedEq a b d cL cH δ m S σ μ) (hI : RE35RedIntuitive a b d cL cH δ m S σ μ)
    {p : ℝ} (hp : p ∈ S) (hL : 0 < σ true p)
    (hH : 0 < σ false p) :
    re35Y a b d cL cH (saiExpCost (μ p) cL cH) ≤
      2 * (p - saiBR a b d cH m) + re35Kap b d cH δ (saiExpCost (μ p) cL cH) := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  have h := hE.1
  set c := saiExpCost (μ p) cL cH with hcdef
  by_contra hlt
  push Not at hlt
  have hμ := re35Mix_shared_mu h hp hL hH
  have hcL : cL ≤ c := (re35ExpCost_mem hc.le (h.2.2.1 p).1 (h.2.2.1 p).2).1
  have hcH : c < cH := by rw [hcdef]; unfold saiExpCost; nlinarith
  have he := re35E_pos hb hd hd0
  have hκ : 0 < re35Kap b d cH δ c := by
    unfold re35Kap; exact div_pos (mul_pos (mul_pos hδ he) (by linarith)) (by linarith)
  have hY : 0 ≤ re35Y a b d cL cH c := by
    unfold re35Y
    have h1 := re35X_nonneg hb hd hc.le hm hc.le false
    have h2 := re35X_nonneg hb hd hc.le hm hcL false
    simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at h1 h2
    positivity
  set x := p - saiBR a b d cH m
  set κ := re35Kap b d cH δ c
  set Y := re35Y a b d cL cH c
  set ρ := √(x ^ 2 + κ * Y)
  have hρ2 : ρ ^ 2 = x ^ 2 + κ * Y := Real.sq_sqrt (by positivity)
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hxk : (x + κ) ^ 2 < ρ ^ 2 := by rw [hρ2]; nlinarith
  have hxρ : |x + κ| < ρ := abs_lt_of_sq_lt_sq hxk hρ0
  have hρpos : 0 < ρ := lt_of_le_of_lt (abs_nonneg _) hxρ
  have hγ : 0 < ρ - (x + κ) := by linarith [le_abs_self (x + κ)]
  set γ := ρ - (x + κ)
  set Δ := cH - cL
  have hΔ : 0 < Δ := by simp only [Δ]; linarith
  have hden : 0 < 2 * ρ + Δ := by linarith
  set ε := min ρ (Δ * γ / (2 * ρ + Δ)) / 2
  have hε0 : 0 < ε := by
    have : 0 < min ρ (Δ * γ / (2 * ρ + Δ)) := lt_min hρpos (div_pos (mul_pos hΔ hγ) hden)
    simp only [ε]; linarith
  have hερ : ε ≤ ρ / 2 := by
    have := min_le_left ρ (Δ * γ / (2 * ρ + Δ)); simp only [ε]; linarith
  have hεγ : ε * (2 * ρ + Δ) ≤ Δ * γ / 2 := by
    have h1 := min_le_right ρ (Δ * γ / (2 * ρ + Δ))
    have h2 : Δ * γ / (2 * ρ + Δ) * (2 * ρ + Δ) = Δ * γ := div_mul_cancel₀ _ hden.ne'
    have h3 : ε ≤ Δ * γ / (2 * ρ + Δ) / 2 := by simp only [ε]; linarith
    nlinarith
  set q := saiBR a b d cH m + (ρ - ε)
  obtain ⟨eH, eL⟩ := re35R_shared_eq (δ := δ) (a := a) (cL := cL) (cH := cH) hb hd m p q c
  have hqy : q - saiBR a b d cH m = ρ - ε := by simp only [q]; ring
  rw [hqy] at eH eL
  have hRH : re35R a b d cL cH δ m false p c < re35R a b d cL cH δ m false q cH := by
    have : 0 < b * ((p - saiBR a b d cH m) ^ 2 + κ * Y - (ρ - ε) ^ 2) := by
      apply mul_pos hb
      have : (p - saiBR a b d cH m) ^ 2 + κ * Y = ρ ^ 2 := hρ2.symm
      rw [this]
      have e : ρ ^ 2 - (ρ - ε) ^ 2 = ε * (2 * ρ - ε) := by ring
      rw [e]
      exact mul_pos hε0 (by linarith)
    linarith
  have hRL : re35R a b d cL cH δ m true q cH < re35R a b d cL cH δ m true p c := by
    have : b * ((p - saiBR a b d cH m) ^ 2 + κ * Y - (ρ - ε) ^ 2 +
        Δ * ((p - saiBR a b d cH m) + κ - (ρ - ε))) < 0 := by
      apply mul_neg_of_pos_of_neg hb
      have : (p - saiBR a b d cH m) ^ 2 + κ * Y = ρ ^ 2 := hρ2.symm
      rw [this]
      have : (p - saiBR a b d cH m) + κ = ρ - γ := by simp only [γ, x]; ring
      rw [this]
      have e : ρ ^ 2 - (ρ - ε) ^ 2 + Δ * (ρ - γ - (ρ - ε)) = ε * (2 * ρ + Δ) - ε ^ 2 - Δ * γ := by
        ring
      rw [e]
      have h1 := sq_nonneg ε
      have h2 := mul_pos hΔ hγ
      linarith
    linarith
  have hLq : q ∈ S → σ true q = 0 := by
    intro hqS
    by_contra hne
    have hpos : 0 < σ true q := lt_of_le_of_ne (h.1 true q) (Ne.symm hne)
    have hind := re35RedEq_indiff hE hqS hpos hp hL
    have hmem := re35ExpCost_mem hc.le (h.2.2.1 q).1 (h.2.2.1 q).2
    have := re35R_mono (δ := δ) hb hd hc.le hδ.le hm m true q hmem.1 hmem.2
    linarith
  have hoff : ∀ t, q ∈ S → σ t q = 0 := by
    intro t hqS
    cases t
    · by_contra hne
      have hpos : 0 < σ false q := lt_of_le_of_ne (h.1 false q) (Ne.symm hne)
      have hind := re35RedEq_indiff hE hqS hpos hp hH
      rw [re35Mix_high_only_mu h hqS (hLq hqS) hpos, re35ExpCost_zero] at hind
      linarith
    · exact hLq hqS
  have := (hI q hoff p hp hL p hp hH).1 hRL
  linarith

/-- **The intuitive criterion among separating outcomes, at any rival mean price `m`**: if no
price is shared, the low type plays `BR_L(m)` and the high type `BR_L(m) + gap`, each for sure,
the firm's mean price is `BR_L(m) + gap/2`, and `RE35HIC` holds. -/
theorem re35RedEq_intuitive_sep (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH)
    {m : ℝ} {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (hE : RE35RedEq a b d cL cH δ m S σ μ) (hI : RE35RedIntuitive a b d cL cH δ m S σ μ)
    (hns : ∀ p ∈ S, 0 < σ true p → σ false p = 0) :
    saiBR a b d cL m ∈ S ∧ saiBR a b d cL m + re35Gap a b d cL cH δ ∈ S ∧
      σ true (saiBR a b d cL m) = 1 ∧ σ false (saiBR a b d cL m + re35Gap a b d cL cH δ) = 1 ∧
      re35MixMean S σ = saiBR a b d cL m + re35Gap a b d cL cH δ / 2 ∧
      RE35HIC a b d cL cH δ := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  have h := hE.1
  have hIC := hE.2
  have hpos : ∀ t p, σ t p ≠ 0 → 0 < σ t p := fun t p hne =>
    lt_of_le_of_ne (h.1 t p) (Ne.symm hne)
  have hLp : ∀ p ∈ S, 0 < σ true p → p = saiBR a b d cL m := fun p hp hL =>
    re35RedEq_low_only hb hd hc.le hδ hm hE hp hL (hns p hp hL)
  set qL := saiBR a b d cL m with hqLdef
  -- the low type plays `qL` for sure
  have hL0 : ∀ p ∈ S, p ≠ qL → σ true p = 0 := fun p hp hne => by
    by_contra h0
    exact hne (hLp p hp (hpos true p h0))
  have hqLS : qL ∈ S := by
    by_contra hq
    have := h.2.1 true
    rw [Finset.sum_eq_zero (fun p hp => hL0 p hp (fun e => hq (e ▸ hp)))] at this
    norm_num at this
  have hσL : σ true qL = 1 := by
    have := h.2.1 true
    rwa [Finset.sum_eq_single_of_mem qL hqLS (fun p hp hne => hL0 p hp hne)] at this
  have hσLpos : 0 < σ true qL := by rw [hσL]; norm_num
  have hμL : μ qL = 1 := re35Mix_low_only_mu h hqLS hσLpos (hns qL hqLS hσLpos)
  -- the high type plays `qL + gap` for sure
  have hBRH : saiBR a b d cH m = qL + (cH - cL) / 2 := re35BR_sub hb m
  have hGL := re35G_mono hb hd hc.le hm true le_rfl hc.le
  simp only [saiCost, ↓reduceIte] at hGL
  set s := √(δ * (re35G a b d cL cH ((cL + cH) / 2) - re35G a b d cL cL ((cL + cH) / 2)) / b)
    with hsdef
  have hs2 : s ^ 2 =
      δ * (re35G a b d cL cH ((cL + cH) / 2) - re35G a b d cL cL ((cL + cH) / 2)) / b :=
    Real.sq_sqrt (div_nonneg (mul_nonneg hδ (by linarith)) hb.le)
  have eL : ∀ q, re35R a b d cL cH δ m true q cH - re35R a b d cL cH δ m true qL cL =
      b * (s ^ 2 - (q - qL) ^ 2) := by
    intro q
    rw [hs2]
    exact re35_low_eq hb m q
  have hgapS : ∀ p ∈ S, 0 < σ false p → p = qL + re35Gap a b d cL cH δ := by
    intro p hp hH
    have hLp0 : σ true p = 0 := by
      by_contra h0
      have := hns p hp (hpos true p h0)
      linarith
    have hμp := re35Mix_high_only_mu h hp hLp0 hH
    have hf := hIC true qL hqLS hσLpos p
    rw [hμp, hμL, re35ExpCost_zero, re35ExpCost_one] at hf
    have hic : ∀ q, re35R a b d cL cH δ m true q cH < re35R a b d cL cH δ m true qL cL →
        re35R a b d cL cH δ m false q cH ≤ re35R a b d cL cH δ m false p cH := by
      intro q hq
      by_cases hoff : ∀ t, q ∈ S → σ t q = 0
      · have := (hI q hoff qL hqLS hσLpos p hp
          hH).1
        rw [hμL, hμp, re35ExpCost_one, re35ExpCost_zero] at this
        exact this hq
      · push Not at hoff
        obtain ⟨t, hqS, hne⟩ := hoff
        cases t
        · have hHq := hpos false q hne
          have hLq0 : σ true q = 0 := by
            by_contra h0
            have := hns q hqS (hpos true q h0)
            linarith
          have hμq := re35Mix_high_only_mu h hqS hLq0 hHq
          have := re35RedEq_indiff hE hqS hHq hp hH
          rw [hμq, hμp, re35ExpCost_zero] at this
          exact this.le
        · have := hLp q hqS (hpos true q hne)
          rw [this] at hq
          have := re35R_mono (δ := δ) hb hd hc.le hδ hm m true qL le_rfl hc.le
          linarith
    have hz : s ^ 2 ≤ (p - qL) ^ 2 := by
      have := eL p
      have : b * (s ^ 2 - (p - qL) ^ 2) ≤ b * 0 := by linarith
      have := le_of_mul_le_mul_left this hb
      linarith
    have hw : ∀ w, s ^ 2 < w ^ 2 → (p - qL - (cH - cL) / 2) ^ 2 ≤ (w - (cH - cL) / 2) ^ 2 := by
      intro w hw
      have h1 := eL (qL + w)
      have h2 := hic (qL + w) (by
        have : b * (s ^ 2 - (qL + w - qL) ^ 2) < 0 :=
          mul_neg_of_pos_of_neg hb (by ring_nf; nlinarith)
        linarith)
      rw [re35R_sq' hb, re35R_sq' hb] at h2
      simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at h2
      rw [hBRH] at h2
      have h3 : b * (p - (qL + (cH - cL) / 2)) ^ 2 ≤ b * (qL + w - (qL + (cH - cL) / 2)) ^ 2 := by
        linarith
      have h4 := le_of_mul_le_mul_left h3 hb
      have e1 : (p - (qL + (cH - cL) / 2)) ^ 2 = (p - qL - (cH - cL) / 2) ^ 2 := by ring
      have e2 : (qL + w - (qL + (cH - cL) / 2)) ^ 2 = (w - (cH - cL) / 2) ^ 2 := by ring
      linarith
    have := re35_gap_eq (by linarith) (Real.sqrt_nonneg _) hz hw
    unfold re35Gap
    rw [← hsdef]
    linarith
  set gap := re35Gap a b d cL cH δ with hgapdef
  have hgap0 : 0 < gap := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  set qH := qL + gap with hqHdef
  have hH0 : ∀ p ∈ S, p ≠ qH → σ false p = 0 := fun p hp hne => by
    by_contra h0
    exact hne (hgapS p hp (hpos false p h0))
  have hqHS : qH ∈ S := by
    by_contra hq
    have := h.2.1 false
    rw [Finset.sum_eq_zero (fun p hp => hH0 p hp (fun e => hq (e ▸ hp)))] at this
    norm_num at this
  have hσH : σ false qH = 1 := by
    have := h.2.1 false
    rwa [Finset.sum_eq_single_of_mem qH hqHS (fun p hp hne => hH0 p hp hne)] at this
  have hσHpos : 0 < σ false qH := by rw [hσH]; norm_num
  -- the mean price
  have hmean : re35MixMean S σ = qL + gap / 2 := by
    have e1 : ∑ p ∈ S, σ true p * p = qL := by
      rw [Finset.sum_eq_single_of_mem qL hqLS (fun p hp hne => by rw [hL0 p hp hne, zero_mul]),
        hσL, one_mul]
    have e2 : ∑ p ∈ S, σ false p * p = qH := by
      rw [Finset.sum_eq_single_of_mem qH hqHS (fun p hp hne => by rw [hH0 p hp hne, zero_mul]),
        hσH, one_mul]
    unfold re35MixMean
    rw [e1, e2]
    simp only [qH]
    ring
  -- the high type's incentive constraint
  have hLqH : σ true qH = 0 := hL0 qH hqHS (by simp only [qH]; linarith)
  have hx := re35RedEq_dev_bound (t := false) hb hd hc.le hδ hm hE hqHS hσHpos
  rw [re35Mix_high_only_mu h hqHS hLqH hσHpos, re35ExpCost_zero] at hx
  simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at hx
  rw [hBRH] at hx
  refine ⟨hqLS, hqHS, hσL, hσH, hmean, ?_⟩
  unfold RE35HIC
  rw [← hgapdef]
  have e : qH - (qL + (cH - cL) / 2) = gap - (cH - cL) / 2 := by simp only [qH]; ring
  rwa [e] at hx

/-- **The selection at any rival mean price `m`** under `RE35SC` (which does not depend on `m`):
the conclusion of `re35RedEq_intuitive_sep`. -/
theorem re35RedEq_intuitive (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 < δ) (hd0 : d ≠ 0) (hm : 0 ≤ re35X a b d cL cH cL cH)
    (hSC : RE35SC a b d cL cH δ) {m : ℝ} {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (hE : RE35RedEq a b d cL cH δ m S σ μ) (hI : RE35RedIntuitive a b d cL cH δ m S σ μ) :
    saiBR a b d cL m ∈ S ∧ saiBR a b d cL m + re35Gap a b d cL cH δ ∈ S ∧
      σ true (saiBR a b d cL m) = 1 ∧ σ false (saiBR a b d cL m + re35Gap a b d cL cH δ) = 1 ∧
      re35MixMean S σ = saiBR a b d cL m + re35Gap a b d cL cH δ / 2 ∧
      RE35HIC a b d cL cH δ := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  have h := hE.1
  have hpos : ∀ t p, σ t p ≠ 0 → 0 < σ t p := fun t p hne =>
    lt_of_le_of_ne (h.1 t p) (Ne.symm hne)
  -- no price is played by both types
  have hns : ∀ p ∈ S, 0 < σ true p → σ false p = 0 := by
    intro p hp hL
    by_contra hne
    have hH := hpos false p hne
    have h1 := re35RedEq_shared_intuitive hb hd1 hd2 hc hδ hd0 hm hE hI hp hL hH
    have hμ := re35Mix_shared_mu h hp hL hH
    have hmem := re35ExpCost_mem hc.le (h.2.2.1 p).1 (h.2.2.1 p).2
    have hcH : saiExpCost (μ p) cL cH < cH := by unfold saiExpCost; nlinarith
    have hx := re35RedEq_dev_bound (t := false) hb hd hc.le hδ.le hm hE hp hH
    simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at hx
    have := hSC _ hmem.1 hcH _ hx
    linarith
  exact re35RedEq_intuitive_sep hb hd1 hd2 hc hδ.le hm hE hI hns

/-- Two firms whose mean prices are both `BR_L(rival mean) + gap/2` have equal mean prices, and
the low type's best response is `re35LCL`. -/
theorem re35_asym_sym_means (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b) {m₁ m₂ g : ℝ}
    (h1 : m₁ = saiBR a b d cL m₂ + g / 2) (h2 : m₂ = saiBR a b d cL m₁ + g / 2) :
    m₁ = m₂ ∧ saiBR a b d cL m₁ = (a + b * cL + d * g / 2) / (2 * b - d) := by
  have h2b : (2 * b) ≠ 0 := by positivity
  unfold saiBR at h1 h2 ⊢
  have e : (m₁ - m₂) * (2 * b + d) = 0 := by
    field_simp at h1 h2
    linear_combination h1 - h2
  have hm : m₁ = m₂ := by
    rcases mul_eq_zero.1 e with h | h
    · linarith
    · exact absurd h (by linarith)
  refine ⟨hm, ?_⟩
  rw [eq_div_iff (by linarith)]
  rw [← hm] at h1
  have hx : (a + d * m₁ + b * cL) / (2 * b) = m₁ - g / 2 := by linarith
  rw [hx]
  have h1' : m₁ * (2 * b) = a + d * m₁ + b * cL + b * g := by
    have := congrArg (· * (2 * b)) hx
    rw [div_mul_cancel₀ _ h2b] at this
    linarith
  linear_combination h1'

/-- **Review Exercise 35(ii)**, the intuitive criterion in the asymmetric game, among outcomes in
which no firm has a shared price (no single-crossing condition): both firms play the least-cost
separating profile, so the equilibrium is the symmetric least-cost one. -/
theorem review_exercise_35_ii_asym_intuitive_sep (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH)
    {S₁ : Finset ℝ} {σ₁ : Bool → ℝ → ℝ} {μ₁ : ℝ → ℝ} {S₂ : Finset ℝ} {σ₂ : Bool → ℝ → ℝ}
    {μ₂ : ℝ → ℝ} (hE : IsRE35AsymPBE a b d cL cH δ S₁ σ₁ μ₁ S₂ σ₂ μ₂)
    (hI : RE35AsymIntuitive a b d cL cH δ S₁ σ₁ μ₁ S₂ σ₂ μ₂)
    (hns₁ : ∀ p ∈ S₁, 0 < σ₁ true p → σ₁ false p = 0)
    (hns₂ : ∀ p ∈ S₂, 0 < σ₂ true p → σ₂ false p = 0) :
    re35LCL a b d cL cH δ ∈ S₁ ∧ re35LCH a b d cL cH δ ∈ S₁ ∧
      σ₁ true (re35LCL a b d cL cH δ) = 1 ∧ σ₁ false (re35LCH a b d cL cH δ) = 1 ∧
      re35LCL a b d cL cH δ ∈ S₂ ∧ re35LCH a b d cL cH δ ∈ S₂ ∧
      σ₂ true (re35LCL a b d cL cH δ) = 1 ∧ σ₂ false (re35LCH a b d cL cH δ) = 1 ∧
      RE35HIC a b d cL cH δ := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  obtain ⟨R₁, R₂⟩ := (isRE35AsymPBE_iff hb hd _ _ _ _ _ _).1 hE
  have I₁ := (re35FirmIntuitive_iff hb hd hc.le hδ hm R₂.1).1 hI.1
  have I₂ := (re35FirmIntuitive_iff hb hd hc.le hδ hm R₁.1).1 hI.2
  obtain ⟨a1, a2, a3, a4, a5, hH⟩ := re35RedEq_intuitive_sep hb hd1 hd2 hc hδ hm R₁ I₁ hns₁
  obtain ⟨b1, b2, b3, b4, b5, -⟩ := re35RedEq_intuitive_sep hb hd1 hd2 hc hδ hm R₂ I₂ hns₂
  obtain ⟨hmm, hL⟩ := re35_asym_sym_means hb hd1 hd2 a5 b5
  have hL₁ : saiBR a b d cL (re35MixMean S₂ σ₂) = re35LCL a b d cL cH δ := by
    rw [← hmm]; exact hL
  have hL₂ : saiBR a b d cL (re35MixMean S₁ σ₁) = re35LCL a b d cL cH δ := hL
  rw [hL₁] at a1 a2 a3 a4
  rw [hL₂] at b1 b2 b3 b4
  exact ⟨a1, a2, a3, a4, b1, b2, b3, b4, hH⟩

/-- **Review Exercise 35(ii)**, the selection in the asymmetric game. Under the same
single-crossing condition `RE35SC` as in the symmetric game (with `d ≠ 0`, `δ > 0`,
`c_L < c_H`), every asymmetric equilibrium passing the intuitive criterion has both firms playing
the least-cost separating profile `re35LCL`, `re35LCH` for sure (so it is the symmetric
least-cost equilibrium), and `RE35HIC` holds. -/
theorem review_exercise_35_ii_asym_intuitive (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 < δ) (hd0 : d ≠ 0) (hm : 0 ≤ re35X a b d cL cH cL cH)
    (hSC : RE35SC a b d cL cH δ)
    {S₁ : Finset ℝ} {σ₁ : Bool → ℝ → ℝ} {μ₁ : ℝ → ℝ} {S₂ : Finset ℝ} {σ₂ : Bool → ℝ → ℝ}
    {μ₂ : ℝ → ℝ} (hE : IsRE35AsymPBE a b d cL cH δ S₁ σ₁ μ₁ S₂ σ₂ μ₂)
    (hI : RE35AsymIntuitive a b d cL cH δ S₁ σ₁ μ₁ S₂ σ₂ μ₂) :
    re35LCL a b d cL cH δ ∈ S₁ ∧ re35LCH a b d cL cH δ ∈ S₁ ∧
      σ₁ true (re35LCL a b d cL cH δ) = 1 ∧ σ₁ false (re35LCH a b d cL cH δ) = 1 ∧
      re35LCL a b d cL cH δ ∈ S₂ ∧ re35LCH a b d cL cH δ ∈ S₂ ∧
      σ₂ true (re35LCL a b d cL cH δ) = 1 ∧ σ₂ false (re35LCH a b d cL cH δ) = 1 ∧
      RE35HIC a b d cL cH δ := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  obtain ⟨R₁, R₂⟩ := (isRE35AsymPBE_iff hb hd _ _ _ _ _ _).1 hE
  have I₁ := (re35FirmIntuitive_iff hb hd hc.le hδ.le hm R₂.1).1 hI.1
  have I₂ := (re35FirmIntuitive_iff hb hd hc.le hδ.le hm R₁.1).1 hI.2
  have ns : ∀ {m : ℝ} {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ},
      RE35RedEq a b d cL cH δ m S σ μ → RE35RedIntuitive a b d cL cH δ m S σ μ →
      ∀ p ∈ S, 0 < σ true p → σ false p = 0 := by
    intro m S σ μ hR hRI p hp hL
    by_contra hne
    have hH : 0 < σ false p := lt_of_le_of_ne (hR.1.1 false p) (Ne.symm hne)
    have h1 := re35RedEq_shared_intuitive hb hd1 hd2 hc hδ hd0 hm hR hRI hp hL hH
    have hμ := re35Mix_shared_mu hR.1 hp hL hH
    have hmem := re35ExpCost_mem hc.le (hR.1.2.2.1 p).1 (hR.1.2.2.1 p).2
    have hcH : saiExpCost (μ p) cL cH < cH := by unfold saiExpCost; nlinarith
    have hx := re35RedEq_dev_bound (t := false) hb hd hc.le hδ.le hm hR hp hH
    simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at hx
    have := hSC _ hmem.1 hcH _ hx
    linarith
  exact review_exercise_35_ii_asym_intuitive_sep hb hd1 hd2 hc hδ.le hm hE hI (ns R₁ I₁)
    (ns R₂ I₂)

/-- **Review Exercise 35(ii)**, the symmetric least-cost profile, used by both firms, is an
asymmetric equilibrium passing the criterion iff `RE35HIC` holds. -/
theorem review_exercise_35_ii_asym_least_cost (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH) :
    (IsRE35AsymPBE a b d cL cH δ {re35LCL a b d cL cH δ, re35LCH a b d cL cH δ}
        (re35LCSigma a b d cL cH δ) (re35LCBel a b d cL cH δ)
        {re35LCL a b d cL cH δ, re35LCH a b d cL cH δ}
        (re35LCSigma a b d cL cH δ) (re35LCBel a b d cL cH δ) ∧
      RE35AsymIntuitive a b d cL cH δ {re35LCL a b d cL cH δ, re35LCH a b d cL cH δ}
        (re35LCSigma a b d cL cH δ) (re35LCBel a b d cL cH δ)
        {re35LCL a b d cL cH δ, re35LCH a b d cL cH δ}
        (re35LCSigma a b d cL cH δ) (re35LCBel a b d cL cH δ)) ↔ RE35HIC a b d cL cH δ := by
  rw [← isRE35MixPBE_iff_asym, re35AsymIntuitive_iff_sym]
  exact review_exercise_35_ii_least_cost hb hd1 hd2 hc hδ hm

/-- **Review Exercise 35(ii)**, the asymmetric equilibrium of `review_exercise_35_ii_asym_instance`
(firm 1 separates, firm 2 pools) fails the intuitive criterion: `RE35SC` holds at these
parameters, so a passing equilibrium would have firm 2 use two prices. -/
theorem review_exercise_35_ii_asym_instance_not_intuitive :
    RE35SC 1 1 (1 / 2) 0 (1 / 10) 1 ∧
      ¬ RE35AsymIntuitive 1 1 (1 / 2) 0 (1 / 10) 1 {203 / 300, 233 / 300}
        (re35SepSigma (203 / 300) (233 / 300)) (re35SepBel (233 / 300)) {53 / 75}
        (fun _ _ => 1) (re35PoolBel (53 / 75)) := by
  have hSC : RE35SC 1 1 (1 / 2) 0 (1 / 10) 1 :=
    re35SC_of (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [re35X, re35P2])
      (by norm_num [re35Kap, re35Y, re35E, re35X, re35P2])
      (by norm_num [re35G, saiProfit, saiBR, re35P2, re35Y, re35Kap, re35E, re35X])
  refine ⟨hSC, fun hI => ?_⟩
  obtain ⟨-, -, -, -, h1, h2, -, -, -⟩ := review_exercise_35_ii_asym_intuitive (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [re35X, re35P2]) hSC review_exercise_35_ii_asym_instance.1 hI
  rw [Finset.mem_singleton] at h1 h2
  have hg : (0 : ℝ) < re35Gap 1 1 (1 / 2) 0 (1 / 10) 1 :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  unfold re35LCH at h2
  linarith

end TIO.InformationStrategicBehavior

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exercise 9.2(ii): how Riley's war of attrition differs from §9.9's

Tirole, Exercise 9.2(ii), p. 384 ("How does this differ from the war of attrition of the
section?") and Answer 9.2(ii), p. 385: the exponential case has `g/(1 − G) = 1`, so the system
becomes `V_jV_i' = 1`; economically the industry is a natural monopoly with probability one
(`G_i(Πᵈ) = 0`: every type eventually leaves); technically a boundary condition at infinity is
lost.

Both systems have the form `L₁' = α(L₂)`, `L₂' = β(L₁)` for the rivals' integrated exit hazards
`L_j = −log S_j`. In §9.9, (9.19) says the rival's hazard is `r(F_i − Πᵈ)/(Πᵐ − F_i)`, and
`S_i = G_i ∘ F_i`. In Exercise 9.2 it is `L_j = V_j` with `α(x) = β(x) = 1/x`. Such a system has
the conserved quantity `A(L₂) − B(L₁)` (`A' = α`, `B' = β`).

* **The boundary condition at infinity pins the conserved quantity** (`woa_orbit_pinned`). If
  `G_j(Πᵈ) > 0`, `L_j(t) → −log G_j(Πᵈ) < ∞`, and then the conserved quantity equals its
  endpoint value. So all equilibria reaching the same endpoint lie on one orbit
  (`woa_orbit_same`).
* **Without it, there is a continuum.**
  - In Exercise 9.2, `L₁ = K√t` and `L₂ = (2/K)√t` solve the system for every `K > 0`
    (`exercise_9_2_ii_orbit`). They are equilibria (`exercise_9_2_ii_eqm`). Their conserved
    quantity `log(2/K²)` takes a different value for each `K`, and `L_j → ∞`: the rival surely
    leaves, `S_j → 0 = G(0)`.
  - The same happens in the section's own model when `G_i(Πᵈ) = 0`
    (`exercise_9_2_ii_section_continuum`). For fixed cost distributions `selAsymG M k s`, every
    `λ > 0` gives an equilibrium with exit functions `F_λ`, `F_{k/λ}`. Distinct `λ` give distinct
    equilibria, and the survival functions tend to `0`.
* `exercise_9_2_ii_difference` states the two cases side by side.

Existence and uniqueness of the equilibrium of §9.9 itself (Fudenberg-Tirole) remains OPEN
(claim_9_9_l). What is proved here is the precise role of the boundary condition: it removes the
free constant that indexes the Riley family.
-/

namespace TIO.InformationStrategicBehavior

open Filter Topology

/-- The conserved quantity of `L₁' = α(L₂)`, `L₂' = β(L₁)` is constant on `(0, ∞)`. -/
theorem woa_orbit_const {α β A B L₁ L₂ : ℝ → ℝ}
    (hL1 : ∀ t, 0 < t → HasDerivAt L₁ (α (L₂ t)) t)
    (hL2 : ∀ t, 0 < t → HasDerivAt L₂ (β (L₁ t)) t)
    (hA : ∀ t, 0 < t → HasDerivAt A (α (L₂ t)) (L₂ t))
    (hB : ∀ t, 0 < t → HasDerivAt B (β (L₁ t)) (L₁ t)) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    A (L₂ t) - B (L₁ t) = A (L₂ s) - B (L₁ s) := by
  have hQ : ∀ u, 0 < u → HasDerivAt (fun u => A (L₂ u) - B (L₁ u)) 0 u := by
    intro u hu
    have h1 := (hA u hu).comp u (hL2 u hu)
    have h2 := (hB u hu).comp u (hL1 u hu)
    have := h1.sub h2
    rw [show α (L₂ u) * β (L₁ u) - β (L₁ u) * α (L₂ u) = 0 by ring] at this
    exact this
  have key : ∀ x y, 0 < x → x < y →
      A (L₂ y) - B (L₁ y) = A (L₂ x) - B (L₁ x) := by
    intro x y hx hxy
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (fun u => A (L₂ u) - B (L₁ u))
      (fun _ => (0 : ℝ)) hxy
      (fun u hu => (hQ u (lt_of_lt_of_le hx hu.1)).continuousAt.continuousWithinAt)
      (fun u hu => hQ u (lt_trans hx hu.1))
    have hne : y - x ≠ 0 := by linarith
    have := hc'.symm
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · linarith
    · exact absurd h hne
  rcases lt_trichotomy s t with h | h | h
  · exact key s t hs h
  · rw [h]
  · exact (key t s ht h).symm

/-- **Answer 9.2(ii)** (Tirole, p. 385), the role of the boundary condition at infinity. If the
integrated hazards have finite limits `U₁`, `U₂` (in §9.9, `U_j = −log G_j(Πᵈ)`, finite iff
`G_j(Πᵈ) > 0`), the conserved quantity `A(L₂) − B(L₁)` equals its endpoint value
`A(U₂) − B(U₁)` at every date. -/
theorem woa_orbit_pinned {α β A B L₁ L₂ : ℝ → ℝ} {U₁ U₂ : ℝ}
    (hL1 : ∀ t, 0 < t → HasDerivAt L₁ (α (L₂ t)) t)
    (hL2 : ∀ t, 0 < t → HasDerivAt L₂ (β (L₁ t)) t)
    (hA : ∀ t, 0 < t → HasDerivAt A (α (L₂ t)) (L₂ t))
    (hB : ∀ t, 0 < t → HasDerivAt B (β (L₁ t)) (L₁ t))
    (lim1 : Tendsto L₁ atTop (𝓝 U₁)) (lim2 : Tendsto L₂ atTop (𝓝 U₂))
    (cA : ContinuousAt A U₂) (cB : ContinuousAt B U₁) {t : ℝ} (ht : 0 < t) :
    A (L₂ t) - B (L₁ t) = A U₂ - B U₁ := by
  have hlim : Tendsto (fun u => A (L₂ u) - B (L₁ u)) atTop (𝓝 (A U₂ - B U₁)) :=
    (cA.tendsto.comp lim2).sub (cB.tendsto.comp lim1)
  have hev : (fun u => A (L₂ u) - B (L₁ u)) =ᶠ[atTop] fun _ => A (L₂ t) - B (L₁ t) := by
    filter_upwards [eventually_gt_atTop 0] with u hu
    exact woa_orbit_const hL1 hL2 hA hB ht hu
  have h2 : Tendsto (fun u => A (L₂ u) - B (L₁ u)) atTop (𝓝 (A (L₂ t) - B (L₁ t))) :=
    tendsto_const_nhds.congr' hev.symm
  exact tendsto_nhds_unique h2 hlim

/-- Two solutions of the same system with the same finite endpoint lie on the same orbit: their
conserved quantities agree at every date. -/
theorem woa_orbit_same {α β A B L₁ L₂ M₁ M₂ : ℝ → ℝ} {U₁ U₂ : ℝ}
    (hL1 : ∀ t, 0 < t → HasDerivAt L₁ (α (L₂ t)) t)
    (hL2 : ∀ t, 0 < t → HasDerivAt L₂ (β (L₁ t)) t)
    (hA : ∀ t, 0 < t → HasDerivAt A (α (L₂ t)) (L₂ t))
    (hB : ∀ t, 0 < t → HasDerivAt B (β (L₁ t)) (L₁ t))
    (hM1 : ∀ t, 0 < t → HasDerivAt M₁ (α (M₂ t)) t)
    (hM2 : ∀ t, 0 < t → HasDerivAt M₂ (β (M₁ t)) t)
    (hA' : ∀ t, 0 < t → HasDerivAt A (α (M₂ t)) (M₂ t))
    (hB' : ∀ t, 0 < t → HasDerivAt B (β (M₁ t)) (M₁ t))
    (lim1 : Tendsto L₁ atTop (𝓝 U₁)) (lim2 : Tendsto L₂ atTop (𝓝 U₂))
    (lim1' : Tendsto M₁ atTop (𝓝 U₁)) (lim2' : Tendsto M₂ atTop (𝓝 U₂))
    (cA : ContinuousAt A U₂) (cB : ContinuousAt B U₁) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    A (L₂ t) - B (L₁ t) = A (M₂ s) - B (M₁ s) := by
  rw [woa_orbit_pinned hL1 hL2 hA hB lim1 lim2 cA cB ht,
    woa_orbit_pinned hM1 hM2 hA' hB' lim1' lim2' cA cB hs]

/-- `s e^{−c√t} → 0` as `t → ∞` for `c > 0`: the rival surely leaves. -/
theorem woa_exp_sqrt_tendsto {c : ℝ} (hc : 0 < c) (s : ℝ) :
    Tendsto (fun t => s * Real.exp (-c * Real.sqrt t)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t => c * Real.sqrt t) atTop atTop :=
    Real.tendsto_sqrt_atTop.const_mul_atTop hc
  have h2 : Tendsto (fun t => Real.exp (-(c * Real.sqrt t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
  have := h2.const_mul s
  simp only [mul_zero] at this
  refine this.congr (fun t => ?_)
  ring_nf

/-- **Exercise 9.2(ii)** in the form of the system: for every `K > 0`, `L₁ = K√t` and
`L₂ = (2/K)√t` solve `L₁' = 1/L₂`, `L₂' = 1/L₁` on `(0, ∞)` (the `V_jV_i' = 1` of Answer 9.2(ii)).
The conserved quantity `log L₂ − log L₁` equals `log(2/K²)`, which is different for different
`K`. Both `L_j → ∞` (no finite endpoint), and the survival functions `e^{−L_j}` tend to `0`. -/
theorem exercise_9_2_ii_orbit {K : ℝ} (hK : 0 < K) :
    (∀ t, 0 < t → HasDerivAt (fun s => K * Real.sqrt s) (1 / (2 / K * Real.sqrt t)) t ∧
      HasDerivAt (fun s => 2 / K * Real.sqrt s) (1 / (K * Real.sqrt t)) t) ∧
    (∀ t, 0 < t → Real.log (2 / K * Real.sqrt t) - Real.log (K * Real.sqrt t) =
      Real.log (2 / K ^ 2)) ∧
    Tendsto (fun t => K * Real.sqrt t) atTop atTop ∧
    Tendsto (fun t => 2 / K * Real.sqrt t) atTop atTop ∧
    Tendsto (fun t => Real.exp (-(K * Real.sqrt t))) atTop (𝓝 0) ∧
    Tendsto (fun t => Real.exp (-(2 / K * Real.sqrt t))) atTop (𝓝 0) := by
  have hK2 : 0 < 2 / K := div_pos two_pos hK
  refine ⟨fun t ht => ?_, fun t ht => ?_, Real.tendsto_sqrt_atTop.const_mul_atTop hK,
    Real.tendsto_sqrt_atTop.const_mul_atTop hK2,
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_sqrt_atTop.const_mul_atTop hK),
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_sqrt_atTop.const_mul_atTop hK2)⟩
  · obtain ⟨h1, h2, -, -⟩ := exercise_9_2_ii hK ht
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    refine ⟨h1.congr_deriv (by field_simp), h2⟩
  · have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp

/-- The conserved quantities `log(2/K²)` of the Riley family are pairwise distinct. -/
theorem exercise_9_2_ii_orbit_injective {K K' : ℝ} (hK : 0 < K) (hK' : 0 < K')
    (h : Real.log (2 / K ^ 2) = Real.log (2 / K' ^ 2)) : K = K' := by
  have e := Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) h
  have : K ^ 2 = K' ^ 2 := by
    field_simp at e
    linarith
  nlinarith [sq_nonneg (K - K'), sq_nonneg (K + K')]

/-- **Exercise 9.2(ii)**, the section's own model with `G_i(Πᵈ) = 0`: a continuum of equilibria
for the same cost distributions. Fix `k > 0` and `s₁, s₂ ∈ (0, 1]`, and give firm `i` the cost
distribution `selAsymG M k sᵢ` (no mass below `Πᵈ`). Then for every `λ > 0` the exit functions
`F_λ` (firm 1) and `F_{k/λ}` (firm 2) form an equilibrium (`claim_9_9_o_asym` with `c₁ = λ`,
`c₂ = k/λ`). Different `λ` give different exit functions, and the survival functions tend to `0`
(the boundary condition at infinity is lost). -/
theorem exercise_9_2_ii_section_continuum (M : SelModel) {k s₁ s₂ : ℝ} (hk : 0 < k)
    (hs₁ : 0 < s₁) (hs₁' : s₁ ≤ 1) (hs₂ : 0 < s₂) (hs₂' : s₂ ≤ 1) :
    (∀ l (hl : 0 < l),
      (∀ t, 0 < t → selInstS (M.r / (k / l)) s₁ t = selAsymG M k s₁ (selAsymF M l t)) ∧
      (∀ t, 0 < t → selInstS (M.r / l) s₂ t = selAsymG M k s₂ (selAsymF M (k / l) t)) ∧
      (∀ f, M.pd < f → f < M.pm → 0 < selAsymT M l f ∧ selAsymF M l (selAsymT M l f) = f ∧
        SelIsBest M (selInst (div_nonneg M.r_pos.le hl.le) hs₂.le hs₂') f
          ((selAsymT M l f : ℝ) : WithTop ℝ)) ∧
      (∀ f, M.pd < f → f < M.pm → 0 < selAsymT M (k / l) f ∧
        selAsymF M (k / l) (selAsymT M (k / l) f) = f ∧
        SelIsBest M (selInst (div_nonneg M.r_pos.le (div_pos hk hl).le) hs₁.le hs₁') f
          ((selAsymT M (k / l) f : ℝ) : WithTop ℝ)) ∧
      Tendsto (selInstS (M.r / (k / l)) s₁) atTop (𝓝 0) ∧
      Tendsto (selInstS (M.r / l) s₂) atTop (𝓝 0)) ∧
    ∀ l l', 0 < l → 0 < l' → l ≠ l' → selAsymF M l 1 ≠ selAsymF M l' 1 := by
  refine ⟨fun l hl => ?_, fun l l' hl hl' hne => ?_⟩
  · have hkl : 0 < k / l := div_pos hk hl
    obtain ⟨h1, h2, h3, h4⟩ := claim_9_9_o_asym M hl hkl hs₁ hs₁' hs₂ hs₂'
    have e : l * (k / l) = k := by field_simp
    rw [e] at h1 h2
    have lim : ∀ {c : ℝ}, 0 < c → ∀ s₀ : ℝ, Tendsto (selInstS c s₀) atTop (𝓝 0) := by
      intro c hc s₀
      have := woa_exp_sqrt_tendsto (c := 2 * c) (by linarith) s₀
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      simp only [selInstS, not_le.mpr ht, ↓reduceIte]
      ring_nf
    exact ⟨h1, h2, h3, h4, lim (div_pos M.r_pos hkl) s₁, lim (div_pos M.r_pos hl) s₂⟩
  · intro h
    unfold selAsymF at h
    simp only [Real.sqrt_one, mul_one] at h
    have hD : 0 < M.pm - M.pd := by linarith [M.pd_lt_pm]
    have h' : (M.pm - M.pd) / (1 + l) = (M.pm - M.pd) / (1 + l') := by linarith
    rw [div_eq_div_iff (by linarith) (by linarith)] at h'
    exact hne (by nlinarith)

/-- **Exercise 9.2(ii)** (Tirole, p. 384; Answer p. 385): how Riley's war of attrition differs from
the section's, side by side.

(i) **With the boundary condition at infinity** (§9.9, `G_j(Πᵈ) > 0`, so the integrated hazards
have finite limits): every solution of the system has its conserved quantity fixed by the
endpoint, so the free constant is pinned.

(ii) **Without it** (Exercise 9.2, natural monopoly with probability one, `G(0) = 0`): for every
`K > 0` the profile `V₁ = K√t`, `V₂ = (2/K)√t` is an equilibrium. It solves the system with the
conserved quantity `log(2/K²)`, distinct `K` give distinct conserved quantities, and both
integrated hazards diverge (survival tends to `0`). -/
theorem exercise_9_2_ii_difference :
    (∀ {α β A B L₁ L₂ : ℝ → ℝ} {U₁ U₂ : ℝ},
      (∀ t, 0 < t → HasDerivAt L₁ (α (L₂ t)) t) → (∀ t, 0 < t → HasDerivAt L₂ (β (L₁ t)) t) →
      (∀ t, 0 < t → HasDerivAt A (α (L₂ t)) (L₂ t)) →
      (∀ t, 0 < t → HasDerivAt B (β (L₁ t)) (L₁ t)) →
      Tendsto L₁ atTop (𝓝 U₁) → Tendsto L₂ atTop (𝓝 U₂) → ContinuousAt A U₂ →
      ContinuousAt B U₁ → ∀ t, 0 < t → A (L₂ t) - B (L₁ t) = A U₂ - B U₁) ∧
    (∀ K (hK : 0 < K),
      (∀ v, 0 ≤ v → ∀ T, 0 ≤ T → rileyPayoff (rileyExpS (div_pos two_pos hK).le) v T ≤
        rileyPayoff (rileyExpS (div_pos two_pos hK).le) v ((v / K) ^ 2)) ∧
      (∀ v, 0 ≤ v → ∀ T, 0 ≤ T → rileyPayoff (rileyExpS hK.le) v T ≤
        rileyPayoff (rileyExpS hK.le) v ((v * K / 2) ^ 2)) ∧
      (∀ t, 0 < t → Real.log (2 / K * Real.sqrt t) - Real.log (K * Real.sqrt t) =
        Real.log (2 / K ^ 2)) ∧
      Tendsto (fun t => K * Real.sqrt t) atTop atTop ∧
      Tendsto (fun t => 2 / K * Real.sqrt t) atTop atTop) ∧
    (∀ K K', 0 < K → 0 < K' → Real.log (2 / K ^ 2) = Real.log (2 / K' ^ 2) → K = K') :=
  ⟨fun h1 h2 h3 h4 l1 l2 c1 c2 _ ht => woa_orbit_pinned h1 h2 h3 h4 l1 l2 c1 c2 ht,
    fun _ hK => ⟨fun v hv => ((exercise_9_2_ii_eqm hK).1 v hv).2.2.1,
      fun v hv => ((exercise_9_2_ii_eqm hK).2 v hv).2.1,
      (exercise_9_2_ii_orbit hK).2.1, (exercise_9_2_ii_orbit hK).2.2.1,
      (exercise_9_2_ii_orbit hK).2.2.2.1⟩,
    fun _ _ hK hK' h => exercise_9_2_ii_orbit_injective hK hK' h⟩

end TIO.InformationStrategicBehavior

set_option linter.style.longLine false
#print axioms TIO.InformationStrategicBehavior.saiProfit
#print axioms TIO.InformationStrategicBehavior.saiBR
#print axioms TIO.InformationStrategicBehavior.saiExpCost
#print axioms TIO.InformationStrategicBehavior.saiExpProfit2
#print axioms TIO.InformationStrategicBehavior.IsSAIBayesEqm
#print axioms TIO.InformationStrategicBehavior.saiP2Star
#print axioms TIO.InformationStrategicBehavior.saiProfit_eq_sub_sq
#print axioms TIO.InformationStrategicBehavior.claim_9_1_a
#print axioms TIO.InformationStrategicBehavior.claim_9_1_a_foc
#print axioms TIO.InformationStrategicBehavior.eq_9_1
#print axioms TIO.InformationStrategicBehavior.eq_9_1_strictMono
#print axioms TIO.InformationStrategicBehavior.eq_9_2
#print axioms TIO.InformationStrategicBehavior.claim_9_1_b
#print axioms TIO.InformationStrategicBehavior.eq_9_3
#print axioms TIO.InformationStrategicBehavior.footnote_9_4
#print axioms TIO.InformationStrategicBehavior.eq_9_4
#print axioms TIO.InformationStrategicBehavior.claim_9_1_c
#print axioms TIO.InformationStrategicBehavior.claim_9_1_d
#print axioms TIO.InformationStrategicBehavior.claim_9_1_d_prob
#print axioms TIO.InformationStrategicBehavior.footnote_9_5
#print axioms TIO.InformationStrategicBehavior.figure_9_1_full_info
#print axioms TIO.InformationStrategicBehavior.figure_9_1
#print axioms TIO.InformationStrategicBehavior.saiCost
#print axioms TIO.InformationStrategicBehavior.saiBayesGame
#print axioms TIO.InformationStrategicBehavior.saiStrat
#print axioms TIO.InformationStrategicBehavior.saiBayesGame_isPrior
#print axioms TIO.InformationStrategicBehavior.saiBayesGame_expectedPayoff_zero
#print axioms TIO.InformationStrategicBehavior.saiBayesGame_expectedPayoff_one
#print axioms TIO.InformationStrategicBehavior.isSAIBayesEqm_iff_isBNE
#print axioms TIO.InformationStrategicBehavior.saiProfit_saiBR
#print axioms TIO.InformationStrategicBehavior.saiPostMean
#print axioms TIO.InformationStrategicBehavior.IsDisclosureEqm
#print axioms TIO.InformationStrategicBehavior.saiPostMean_le
#print axioms TIO.InformationStrategicBehavior.footnote_9_6
#print axioms TIO.InformationStrategicBehavior.footnote_9_6_card
#print axioms TIO.InformationStrategicBehavior.footnote_9_6_exists
#print axioms TIO.InformationStrategicBehavior.saiRevealPayoff
#print axioms TIO.InformationStrategicBehavior.saiRevealPayoff_strictMonoOn
#print axioms TIO.InformationStrategicBehavior.claim_9_1_e
#print axioms TIO.InformationStrategicBehavior.fpaPayoff
#print axioms TIO.InformationStrategicBehavior.claim_9_1_f
#print axioms TIO.InformationStrategicBehavior.claim_9_1_d_strategic_complements
#print axioms TIO.InformationStrategicBehavior.footnote_9_10
#print axioms TIO.InformationStrategicBehavior.claim_9_1_g
#print axioms TIO.InformationStrategicBehavior.sai_margin_instances
#print axioms TIO.InformationStrategicBehavior.claim_9_1_h
#print axioms TIO.InformationStrategicBehavior.footnote_9_12_d
#print axioms TIO.InformationStrategicBehavior.footnote_9_12_b
#print axioms TIO.InformationStrategicBehavior.cqProfit
#print axioms TIO.InformationStrategicBehavior.cqBR
#print axioms TIO.InformationStrategicBehavior.IsCQBayesEqm
#print axioms TIO.InformationStrategicBehavior.cqProfit_eq_sub_sq
#print axioms TIO.InformationStrategicBehavior.cq_bestResp_iff
#print axioms TIO.InformationStrategicBehavior.claim_9_1_i
#print axioms TIO.InformationStrategicBehavior.footnote_9_13
#print axioms TIO.InformationStrategicBehavior.Ex91Costs
#print axioms TIO.InformationStrategicBehavior.Ex91Costs.mk
#print axioms TIO.InformationStrategicBehavior.Ex91Costs.memLp₁
#print axioms TIO.InformationStrategicBehavior.Ex91Costs.memLp₂
#print axioms TIO.InformationStrategicBehavior.Ex91Costs.indep
#print axioms TIO.InformationStrategicBehavior.Ex91Costs.mean₁
#print axioms TIO.InformationStrategicBehavior.Ex91Costs.mean₂
#print axioms TIO.InformationStrategicBehavior.Ex91Costs.var₁
#print axioms TIO.InformationStrategicBehavior.Ex91Costs.var₂
#print axioms TIO.InformationStrategicBehavior.ex91Interim
#print axioms TIO.InformationStrategicBehavior.IsEx91BayesEqm
#print axioms TIO.InformationStrategicBehavior.ex91Strat
#print axioms TIO.InformationStrategicBehavior.ex91SharePrice
#print axioms TIO.InformationStrategicBehavior.ex91Interim_eq
#print axioms TIO.InformationStrategicBehavior.ex91_integral_affine
#print axioms TIO.InformationStrategicBehavior.ex91_moments
#print axioms TIO.InformationStrategicBehavior.exercise_9_1_i
#print axioms TIO.InformationStrategicBehavior.exercise_9_1_i_unique
#print axioms TIO.InformationStrategicBehavior.exercise_9_1_ii
#print axioms TIO.InformationStrategicBehavior.exercise_9_1_iii
#print axioms TIO.InformationStrategicBehavior.ex91Coin
#print axioms TIO.InformationStrategicBehavior.ex91CoinCost
#print axioms TIO.InformationStrategicBehavior.ex91Coin_isProbabilityMeasure
#print axioms TIO.InformationStrategicBehavior.ex91Coin_integral
#print axioms TIO.InformationStrategicBehavior.ex91Costs_coin
#print axioms TIO.InformationStrategicBehavior.footnote_9_14
#print axioms TIO.InformationStrategicBehavior.footnote_9_14_linear
#print axioms TIO.InformationStrategicBehavior.rjDemand
#print axioms TIO.InformationStrategicBehavior.claim_9_2_a
#print axioms TIO.InformationStrategicBehavior.IsFOSDParam
#print axioms TIO.InformationStrategicBehavior.orExpCDF
#print axioms TIO.InformationStrategicBehavior.orExpDens
#print axioms TIO.InformationStrategicBehavior.orGammaDens
#print axioms TIO.InformationStrategicBehavior.footnote_9_18_density
#print axioms TIO.InformationStrategicBehavior.footnote_9_18_fosd
#print axioms TIO.InformationStrategicBehavior.footnote_9_17_mlrp
#print axioms TIO.InformationStrategicBehavior.orGammaDens_eq_gammaPDFReal
#print axioms TIO.InformationStrategicBehavior.footnote_9_18_gamma
#print axioms TIO.InformationStrategicBehavior.orExp_mul_gamma
#print axioms TIO.InformationStrategicBehavior.orGamma_mean
#print axioms TIO.InformationStrategicBehavior.footnote_9_17_posterior
#print axioms TIO.InformationStrategicBehavior.rjProfit_eq
#print axioms TIO.InformationStrategicBehavior.RjIntercept
#print axioms TIO.InformationStrategicBehavior.RjIntercept.mk
#print axioms TIO.InformationStrategicBehavior.RjIntercept.isProb
#print axioms TIO.InformationStrategicBehavior.RjIntercept.int1
#print axioms TIO.InformationStrategicBehavior.RjIntercept.int2
#print axioms TIO.InformationStrategicBehavior.rjIntercept_gaussian
#print axioms TIO.InformationStrategicBehavior.rjExpProfit
#print axioms TIO.InformationStrategicBehavior.rj_bestResp_iff
#print axioms TIO.InformationStrategicBehavior.footnote_9_21
#print axioms TIO.InformationStrategicBehavior.claim_9_3_c
#print axioms TIO.InformationStrategicBehavior.claim_9_3_d
#print axioms TIO.InformationStrategicBehavior.claim_9_3_e
#print axioms TIO.InformationStrategicBehavior.rjPerceived
#print axioms TIO.InformationStrategicBehavior.claim_9_3_f
#print axioms TIO.InformationStrategicBehavior.eq_9_5
#print axioms TIO.InformationStrategicBehavior.claim_9_3_g
#print axioms TIO.InformationStrategicBehavior.rjBR2
#print axioms TIO.InformationStrategicBehavior.claim_9_3_h
#print axioms TIO.InformationStrategicBehavior.rjValue2
#print axioms TIO.InformationStrategicBehavior.rjValue2_eq
#print axioms TIO.InformationStrategicBehavior.claim_9_3_i
#print axioms TIO.InformationStrategicBehavior.rjPayoff
#print axioms TIO.InformationStrategicBehavior.rjValue2_integrable
#print axioms TIO.InformationStrategicBehavior.rjPayoff_sub
#print axioms TIO.InformationStrategicBehavior.eq_9_6
#print axioms TIO.InformationStrategicBehavior.footnote_9_22
#print axioms TIO.InformationStrategicBehavior.eq_9_7
#print axioms TIO.InformationStrategicBehavior.eq_9_7_eqm
#print axioms TIO.InformationStrategicBehavior.footnote_9_22_counter
#print axioms TIO.InformationStrategicBehavior.IsRjSymEqm
#print axioms TIO.InformationStrategicBehavior.rj_plan_le
#print axioms TIO.InformationStrategicBehavior.rj_symmetric_eqm_iff
#print axioms TIO.InformationStrategicBehavior.claim_9_3_j
#print axioms TIO.InformationStrategicBehavior.rj_eqm_instance
#print axioms TIO.InformationStrategicBehavior.rjqPerceived
#print axioms TIO.InformationStrategicBehavior.footnote_9_23
#print axioms TIO.InformationStrategicBehavior.LPModel
#print axioms TIO.InformationStrategicBehavior.LPModel.mk
#print axioms TIO.InformationStrategicBehavior.LPModel.M
#print axioms TIO.InformationStrategicBehavior.LPModel.pm
#print axioms TIO.InformationStrategicBehavior.LPModel.D1
#print axioms TIO.InformationStrategicBehavior.LPModel.D2
#print axioms TIO.InformationStrategicBehavior.LPModel.δ
#print axioms TIO.InformationStrategicBehavior.LPModel.Mm
#print axioms TIO.InformationStrategicBehavior.LPModel.pay
#print axioms TIO.InformationStrategicBehavior.LPModel.entProfit
#print axioms TIO.InformationStrategicBehavior.LPModel.loss
#print axioms TIO.InformationStrategicBehavior.LPModel.gain
#print axioms TIO.InformationStrategicBehavior.LPModel.IsLPPBE
#print axioms TIO.InformationStrategicBehavior.LPModel.IsSeparating
#print axioms TIO.InformationStrategicBehavior.LPModel.IsPooling
#print axioms TIO.InformationStrategicBehavior.LPModel.Hyp
#print axioms TIO.InformationStrategicBehavior.LPModel.Hyp.mk
#print axioms TIO.InformationStrategicBehavior.LPModel.Hyp.δ_pos
#print axioms TIO.InformationStrategicBehavior.LPModel.Hyp.conc
#print axioms TIO.InformationStrategicBehavior.LPModel.Hyp.cont
#print axioms TIO.InformationStrategicBehavior.LPModel.Hyp.max
#print axioms TIO.InformationStrategicBehavior.LPModel.Hyp.pm_lt
#print axioms TIO.InformationStrategicBehavior.LPModel.Hyp.sc
#print axioms TIO.InformationStrategicBehavior.LPModel.Hyp.d2L
#print axioms TIO.InformationStrategicBehavior.LPModel.Hyp.d2H
#print axioms TIO.InformationStrategicBehavior.LPModel.Hyp.mono
#print axioms TIO.InformationStrategicBehavior.LPModel.Interval
#print axioms TIO.InformationStrategicBehavior.LPModel.Interval.mk
#print axioms TIO.InformationStrategicBehavior.LPModel.Interval.hyp
#print axioms TIO.InformationStrategicBehavior.LPModel.Interval.gain_lt
#print axioms TIO.InformationStrategicBehavior.LPModel.Interval.eq911
#print axioms TIO.InformationStrategicBehavior.LPModel.Interval.low
#print axioms TIO.InformationStrategicBehavior.lp_lt_max
#print axioms TIO.InformationStrategicBehavior.lp_strictMonoOn_Iic
#print axioms TIO.InformationStrategicBehavior.lp_strictAntiOn_Ici
#print axioms TIO.InformationStrategicBehavior.LPModel.Hyp.loss_nonneg
#print axioms TIO.InformationStrategicBehavior.LPModel.Hyp.loss_self
#print axioms TIO.InformationStrategicBehavior.LPModel.Hyp.loss_pos
#print axioms TIO.InformationStrategicBehavior.LPModel.Hyp.lossAnti
#print axioms TIO.InformationStrategicBehavior.LPModel.Hyp.lossMono
#print axioms TIO.InformationStrategicBehavior.LPModel.Hyp.gain_pos
#print axioms TIO.InformationStrategicBehavior.LPModel.Hyp.continuous_loss
#print axioms TIO.InformationStrategicBehavior.LPModel.Hyp.pay_ge
#print axioms TIO.InformationStrategicBehavior.LPModel.Hyp.pay_le
#print axioms TIO.InformationStrategicBehavior.LPModel.entProfit_one
#print axioms TIO.InformationStrategicBehavior.LPModel.entProfit_zero
#print axioms TIO.InformationStrategicBehavior.LPModel.IsLPPBE.stay_of_one
#print axioms TIO.InformationStrategicBehavior.LPModel.IsLPPBE.enter_of_zero
#print axioms TIO.InformationStrategicBehavior.eq_9_8
#print axioms TIO.InformationStrategicBehavior.footnote_9_26
#print axioms TIO.InformationStrategicBehavior.LPModel.claim_9_4_c
#print axioms TIO.InformationStrategicBehavior.LPModel.claim_9_4_d
#print axioms TIO.InformationStrategicBehavior.eq_9_9
#print axioms TIO.InformationStrategicBehavior.eq_9_10
#print axioms TIO.InformationStrategicBehavior.LPModel.sepStrat
#print axioms TIO.InformationStrategicBehavior.LPModel.sepBel
#print axioms TIO.InformationStrategicBehavior.LPModel.sepEntry
#print axioms TIO.InformationStrategicBehavior.LPModel.claim_9_4_k
#print axioms TIO.InformationStrategicBehavior.eq_9_11
#print axioms TIO.InformationStrategicBehavior.lpGame
#print axioms TIO.InformationStrategicBehavior.lpPrior
#print axioms TIO.InformationStrategicBehavior.lpBel
#print axioms TIO.InformationStrategicBehavior.lp_nash_iff
#print axioms TIO.InformationStrategicBehavior.isLPPBE_iff_isPBE
#print axioms TIO.InformationStrategicBehavior.claim_9_4_f
#print axioms TIO.InformationStrategicBehavior.claim_9_4_f_strictMono
#print axioms TIO.InformationStrategicBehavior.claim_9_4_g
#print axioms TIO.InformationStrategicBehavior.lp_loss_le
#print axioms TIO.InformationStrategicBehavior.claim_9_4_e
#print axioms TIO.InformationStrategicBehavior.lp_low_lt_pbar
#print axioms TIO.InformationStrategicBehavior.claim_9_4_j
#print axioms TIO.InformationStrategicBehavior.figure_9_2
#print axioms TIO.InformationStrategicBehavior.claim_9_4_h
#print axioms TIO.InformationStrategicBehavior.claim_9_4_i
#print axioms TIO.InformationStrategicBehavior.claim_9_4_i_instance
#print axioms TIO.InformationStrategicBehavior.lp_dominatedFor_iff
#print axioms TIO.InformationStrategicBehavior.claim_9_4_l
#print axioms TIO.InformationStrategicBehavior.claim_9_4_m
#print axioms TIO.InformationStrategicBehavior.LPModel.reasBel
#print axioms TIO.InformationStrategicBehavior.LPModel.reasEntry
#print axioms TIO.InformationStrategicBehavior.claim_9_4_m_exists
#print axioms TIO.InformationStrategicBehavior.claim_9_4_n
#print axioms TIO.InformationStrategicBehavior.claim_9_4_o
#print axioms TIO.InformationStrategicBehavior.lp_welfare_strictAntiOn
#print axioms TIO.InformationStrategicBehavior.claim_9_4_p
#print axioms TIO.InformationStrategicBehavior.footnote_9_31
#print axioms TIO.InformationStrategicBehavior.footnote_9_28
#print axioms TIO.InformationStrategicBehavior.LPModel.poolBel
#print axioms TIO.InformationStrategicBehavior.LPModel.poolEntry
#print axioms TIO.InformationStrategicBehavior.lp_pool_stay
#print axioms TIO.InformationStrategicBehavior.eq_9_12
#print axioms TIO.InformationStrategicBehavior.claim_9_4_q
#print axioms TIO.InformationStrategicBehavior.claim_9_4_r
#print axioms TIO.InformationStrategicBehavior.eq_9_13
#print axioms TIO.InformationStrategicBehavior.claim_9_4_s
#print axioms TIO.InformationStrategicBehavior.claim_9_4_t
#print axioms TIO.InformationStrategicBehavior.claim_9_4_u
#print axioms TIO.InformationStrategicBehavior.claim_9_4_u_welfare
#print axioms TIO.InformationStrategicBehavior.lpExCost
#print axioms TIO.InformationStrategicBehavior.lpExModel
#print axioms TIO.InformationStrategicBehavior.lpEx_strictConcave
#print axioms TIO.InformationStrategicBehavior.lpEx_loss
#print axioms TIO.InformationStrategicBehavior.lpEx_hyp
#print axioms TIO.InformationStrategicBehavior.lpEx
#print axioms TIO.InformationStrategicBehavior.lpEx_gain
#print axioms TIO.InformationStrategicBehavior.lpEx_interval
#print axioms TIO.InformationStrategicBehavior.lpEx_sepSet
#print axioms TIO.InformationStrategicBehavior.lpEx_reasonable
#print axioms TIO.InformationStrategicBehavior.lpEx_pooling
#print axioms TIO.InformationStrategicBehavior.lp_sep_above_counter
#print axioms TIO.InformationStrategicBehavior.lpEx_welfare
#print axioms TIO.InformationStrategicBehavior.lp_exists_lt_left
#print axioms TIO.InformationStrategicBehavior.lp_noEntry_mem
#print axioms TIO.InformationStrategicBehavior.lp_entry_mem
#print axioms TIO.InformationStrategicBehavior.lp_eqResponses_low
#print axioms TIO.InformationStrategicBehavior.lp_eqDominated_iff
#print axioms TIO.InformationStrategicBehavior.lp_pool_deviation
#print axioms TIO.InformationStrategicBehavior.footnote_9_32
#print axioms TIO.InformationStrategicBehavior.footnote_9_32_all
#print axioms TIO.InformationStrategicBehavior.footnote_9_32_some
#print axioms TIO.InformationStrategicBehavior.lpEx2
#print axioms TIO.InformationStrategicBehavior.lpEx2_hyp
#print axioms TIO.InformationStrategicBehavior.footnote_9_32_all_instance
#print axioms TIO.InformationStrategicBehavior.BayesRule
#print axioms TIO.InformationStrategicBehavior.bayesRule_existsUnique
#print axioms TIO.InformationStrategicBehavior.footnote_9_37
#print axioms TIO.InformationStrategicBehavior.footnote_9_37_degenerate
#print axioms TIO.InformationStrategicBehavior.claim_9_4_z
#print axioms TIO.InformationStrategicBehavior.claim_9_4_aa
#print axioms TIO.InformationStrategicBehavior.hrModel
#print axioms TIO.InformationStrategicBehavior.HarringtonHyp
#print axioms TIO.InformationStrategicBehavior.HarringtonHyp.mk
#print axioms TIO.InformationStrategicBehavior.HarringtonHyp.δ_pos
#print axioms TIO.InformationStrategicBehavior.HarringtonHyp.conc
#print axioms TIO.InformationStrategicBehavior.HarringtonHyp.cont
#print axioms TIO.InformationStrategicBehavior.HarringtonHyp.max
#print axioms TIO.InformationStrategicBehavior.HarringtonHyp.pm_lt
#print axioms TIO.InformationStrategicBehavior.HarringtonHyp.sc
#print axioms TIO.InformationStrategicBehavior.HarringtonHyp.d2L
#print axioms TIO.InformationStrategicBehavior.HarringtonHyp.d2H
#print axioms TIO.InformationStrategicBehavior.HarringtonHyp.mono
#print axioms TIO.InformationStrategicBehavior.hr_strictConcave_neg
#print axioms TIO.InformationStrategicBehavior.hrModel_hyp
#print axioms TIO.InformationStrategicBehavior.claim_9_4_v
#print axioms TIO.InformationStrategicBehavior.hrExBase
#print axioms TIO.InformationStrategicBehavior.hrExBase_hyp
#print axioms TIO.InformationStrategicBehavior.hrEx_interval
#print axioms TIO.InformationStrategicBehavior.claim_9_4_v_instance
#print axioms TIO.InformationStrategicBehavior.claim_9_4_x
#print axioms TIO.InformationStrategicBehavior.claim_9_4_y
#print axioms TIO.InformationStrategicBehavior.claim_9_4_y_bound
#print axioms TIO.InformationStrategicBehavior.lpBelowCost
#print axioms TIO.InformationStrategicBehavior.lpBelow
#print axioms TIO.InformationStrategicBehavior.lpBelow_loss
#print axioms TIO.InformationStrategicBehavior.lpBelow_hyp
#print axioms TIO.InformationStrategicBehavior.claim_9_4_y_below
#print axioms TIO.InformationStrategicBehavior.MergerModel
#print axioms TIO.InformationStrategicBehavior.MergerModel.mk
#print axioms TIO.InformationStrategicBehavior.MergerModel.lp
#print axioms TIO.InformationStrategicBehavior.MergerModel.Mt
#print axioms TIO.InformationStrategicBehavior.bayesInd
#print axioms TIO.InformationStrategicBehavior.MergerModel.reserv
#print axioms TIO.InformationStrategicBehavior.MergerModel.contVal
#print axioms TIO.InformationStrategicBehavior.MergerModel.total
#print axioms TIO.InformationStrategicBehavior.MergerModel.IsMPBE
#print axioms TIO.InformationStrategicBehavior.MergerModel.Passive
#print axioms TIO.InformationStrategicBehavior.MergerModel.Hyp
#print axioms TIO.InformationStrategicBehavior.MergerModel.Hyp.mk
#print axioms TIO.InformationStrategicBehavior.MergerModel.Hyp.δ_pos
#print axioms TIO.InformationStrategicBehavior.MergerModel.Hyp.conc
#print axioms TIO.InformationStrategicBehavior.MergerModel.Hyp.cont
#print axioms TIO.InformationStrategicBehavior.MergerModel.Hyp.max
#print axioms TIO.InformationStrategicBehavior.MergerModel.Hyp.pm_lt
#print axioms TIO.InformationStrategicBehavior.MergerModel.Hyp.sc
#print axioms TIO.InformationStrategicBehavior.MergerModel.Hyp.d2L
#print axioms TIO.InformationStrategicBehavior.MergerModel.Hyp.d2LH
#print axioms TIO.InformationStrategicBehavior.MergerModel.Hyp.mt_ge
#print axioms TIO.InformationStrategicBehavior.MergerModel.Hyp.fn41
#print axioms TIO.InformationStrategicBehavior.MergerModel.Hyp.mergeL
#print axioms TIO.InformationStrategicBehavior.MergerModel.gap
#print axioms TIO.InformationStrategicBehavior.MergerModel.aux
#print axioms TIO.InformationStrategicBehavior.MergerModel.Hyp.gap_pos
#print axioms TIO.InformationStrategicBehavior.MergerModel.Hyp.aux_hyp
#print axioms TIO.InformationStrategicBehavior.MergerModel.aux_loss
#print axioms TIO.InformationStrategicBehavior.MergerModel.aux_gain_false
#print axioms TIO.InformationStrategicBehavior.MergerModel.reserv_one
#print axioms TIO.InformationStrategicBehavior.MergerModel.reserv_zero
#print axioms TIO.InformationStrategicBehavior.MergerModel.Hyp.reserv_le
#print axioms TIO.InformationStrategicBehavior.MergerModel.Hyp.reserv_ge
#print axioms TIO.InformationStrategicBehavior.MergerModel.Hyp.merge_ok
#print axioms TIO.InformationStrategicBehavior.eq_9_14
#print axioms TIO.InformationStrategicBehavior.footnote_9_41
#print axioms TIO.InformationStrategicBehavior.claim_9_5_a
#print axioms TIO.InformationStrategicBehavior.MergerModel.IsMPBE.cont_eq
#print axioms TIO.InformationStrategicBehavior.MergerModel.IsMPBE.total_eq
#print axioms TIO.InformationStrategicBehavior.MergerModel.IsMPBE.bel_sep
#print axioms TIO.InformationStrategicBehavior.MergerModel.mgOffer
#print axioms TIO.InformationStrategicBehavior.MergerModel.mgAcc
#print axioms TIO.InformationStrategicBehavior.MergerModel.mgAcc_offer
#print axioms TIO.InformationStrategicBehavior.MergerModel.mg_stage2
#print axioms TIO.InformationStrategicBehavior.footnote_9_42
#print axioms TIO.InformationStrategicBehavior.eq_9_15
#print axioms TIO.InformationStrategicBehavior.claim_9_5_b
#print axioms TIO.InformationStrategicBehavior.claim_9_5_c
#print axioms TIO.InformationStrategicBehavior.claim_9_5_c_nec
#print axioms TIO.InformationStrategicBehavior.claim_9_5_c_leastcost
#print axioms TIO.InformationStrategicBehavior.claim_9_5_d
#print axioms TIO.InformationStrategicBehavior.claim_9_5_e
#print axioms TIO.InformationStrategicBehavior.claim_9_5_f
#print axioms TIO.InformationStrategicBehavior.claim_9_5_g
#print axioms TIO.InformationStrategicBehavior.claim_9_5_g_every
#print axioms TIO.InformationStrategicBehavior.mgEx
#print axioms TIO.InformationStrategicBehavior.mgEx_loss
#print axioms TIO.InformationStrategicBehavior.mgEx_hyp
#print axioms TIO.InformationStrategicBehavior.mgEx_gap
#print axioms TIO.InformationStrategicBehavior.mgEx_eqm
#print axioms TIO.InformationStrategicBehavior.TwoMarket
#print axioms TIO.InformationStrategicBehavior.TwoMarket.mk
#print axioms TIO.InformationStrategicBehavior.TwoMarket.q
#print axioms TIO.InformationStrategicBehavior.TwoMarket.a
#print axioms TIO.InformationStrategicBehavior.TwoMarket.c
#print axioms TIO.InformationStrategicBehavior.TwoMarket.mon
#print axioms TIO.InformationStrategicBehavior.TwoMarket.duo
#print axioms TIO.InformationStrategicBehavior.TwoMarket.f
#print axioms TIO.InformationStrategicBehavior.TwoMarket.Hyp
#print axioms TIO.InformationStrategicBehavior.TwoMarket.Hyp.mk
#print axioms TIO.InformationStrategicBehavior.TwoMarket.Hyp.q_pos
#print axioms TIO.InformationStrategicBehavior.TwoMarket.Hyp.q_lt
#print axioms TIO.InformationStrategicBehavior.TwoMarket.Hyp.a_pos
#print axioms TIO.InformationStrategicBehavior.TwoMarket.Hyp.c_pos
#print axioms TIO.InformationStrategicBehavior.TwoMarket.Hyp.duo_lt
#print axioms TIO.InformationStrategicBehavior.TwoMarket.Hyp.f_pos
#print axioms TIO.InformationStrategicBehavior.TMProfile
#print axioms TIO.InformationStrategicBehavior.TMProfile.mk
#print axioms TIO.InformationStrategicBehavior.TMProfile.e1
#print axioms TIO.InformationStrategicBehavior.TMProfile.σ1
#print axioms TIO.InformationStrategicBehavior.TMProfile.e2
#print axioms TIO.InformationStrategicBehavior.TMProfile.σ2
#print axioms TIO.InformationStrategicBehavior.TMProfile.μ
#print axioms TIO.InformationStrategicBehavior.IsBR
#print axioms TIO.InformationStrategicBehavior.TwoMarket.ent2Profit
#print axioms TIO.InformationStrategicBehavior.TwoMarket.weak2
#print axioms TIO.InformationStrategicBehavior.TwoMarket.ent1Profit
#print axioms TIO.InformationStrategicBehavior.TwoMarket.IsTMPBE
#print axioms TIO.InformationStrategicBehavior.TwoMarket.claim_9_6_a_market2
#print axioms TIO.InformationStrategicBehavior.TwoMarket.claim_9_6_a_reveal
#print axioms TIO.InformationStrategicBehavior.TwoMarket.tm_after_acq
#print axioms TIO.InformationStrategicBehavior.TwoMarket.claim_9_6_a
#print axioms TIO.InformationStrategicBehavior.TwoMarket.claim_9_6_a_converse
#print axioms TIO.InformationStrategicBehavior.TwoMarket.claim_9_6_a_exists
#print axioms TIO.InformationStrategicBehavior.ChainStore
#print axioms TIO.InformationStrategicBehavior.ChainStore.mk
#print axioms TIO.InformationStrategicBehavior.ChainStore.a
#print axioms TIO.InformationStrategicBehavior.ChainStore.c
#print axioms TIO.InformationStrategicBehavior.ChainStore.mon
#print axioms TIO.InformationStrategicBehavior.ChainStore.duo
#print axioms TIO.InformationStrategicBehavior.ChainStore.f
#print axioms TIO.InformationStrategicBehavior.ChainStore.incVal
#print axioms TIO.InformationStrategicBehavior.ChainStore.postVal
#print axioms TIO.InformationStrategicBehavior.ChainStore.entPay
#print axioms TIO.InformationStrategicBehavior.ChainStore.IsSPE
#print axioms TIO.InformationStrategicBehavior.ChainStore.incVal_congr
#print axioms TIO.InformationStrategicBehavior.ChainStore.footnote_9_47
#print axioms TIO.InformationStrategicBehavior.ChainStore.incVal_le
#print axioms TIO.InformationStrategicBehavior.ChainStore.incVal_acq
#print axioms TIO.InformationStrategicBehavior.ChainStore.footnote_9_47_exists
#print axioms TIO.InformationStrategicBehavior.telserPayoff
#print axioms TIO.InformationStrategicBehavior.claim_9_7_a
#print axioms TIO.InformationStrategicBehavior.DebtModel
#print axioms TIO.InformationStrategicBehavior.DebtModel.mk
#print axioms TIO.InformationStrategicBehavior.DebtModel.lo
#print axioms TIO.InformationStrategicBehavior.DebtModel.hi
#print axioms TIO.InformationStrategicBehavior.DebtModel.F
#print axioms TIO.InformationStrategicBehavior.DebtModel.f
#print axioms TIO.InformationStrategicBehavior.DebtModel.lo_lt_hi
#print axioms TIO.InformationStrategicBehavior.DebtModel.hasDeriv
#print axioms TIO.InformationStrategicBehavior.DebtModel.cont
#print axioms TIO.InformationStrategicBehavior.DebtModel.F_lo
#print axioms TIO.InformationStrategicBehavior.DebtModel.F_hi
#print axioms TIO.InformationStrategicBehavior.DebtModel.f_nonneg
#print axioms TIO.InformationStrategicBehavior.DebtModel.U
#print axioms TIO.InformationStrategicBehavior.DebtModel.V
#print axioms TIO.InformationStrategicBehavior.DebtModel.EProfit
#print axioms TIO.InformationStrategicBehavior.DebtModel.W
#print axioms TIO.InformationStrategicBehavior.DebtModel.integral_f
#print axioms TIO.InformationStrategicBehavior.DebtModel.integral_sub_mul
#print axioms TIO.InformationStrategicBehavior.DebtModel.integral_const_sub_mul
#print axioms TIO.InformationStrategicBehavior.DebtModel.U_add_V
#print axioms TIO.InformationStrategicBehavior.DebtModel.claim_9_7_b
#print axioms TIO.InformationStrategicBehavior.DebtModel.eq_9_16
#print axioms TIO.InformationStrategicBehavior.DebtModel.V_eq_sub
#print axioms TIO.InformationStrategicBehavior.DebtModel.footnote_9_51_rate_le
#print axioms TIO.InformationStrategicBehavior.DebtModel.footnote_9_51_rate
#print axioms TIO.InformationStrategicBehavior.DebtModel.footnote_9_51_deriv
#print axioms TIO.InformationStrategicBehavior.DebtModel.footnote_9_51_derivD
#print axioms TIO.InformationStrategicBehavior.DebtModel.footnote_9_51_derivD_zero_profit
#print axioms TIO.InformationStrategicBehavior.DebtModel.footnote_9_51_derivD_neg
#print axioms TIO.InformationStrategicBehavior.DebtModel.footnote_9_51_decreasing
#print axioms TIO.InformationStrategicBehavior.DebtModel.claim_9_7_c
#print axioms TIO.InformationStrategicBehavior.DebtModel.eq_9_18
#print axioms TIO.InformationStrategicBehavior.DebtModel.footnote_9_53
#print axioms TIO.InformationStrategicBehavior.ZeroProfitRate
#print axioms TIO.InformationStrategicBehavior.ZeroProfitRate.mk
#print axioms TIO.InformationStrategicBehavior.ZeroProfitRate.r
#print axioms TIO.InformationStrategicBehavior.ZeroProfitRate.r'
#print axioms TIO.InformationStrategicBehavior.ZeroProfitRate.d₀_nonneg
#print axioms TIO.InformationStrategicBehavior.ZeroProfitRate.zeroProfit
#print axioms TIO.InformationStrategicBehavior.ZeroProfitRate.inRange
#print axioms TIO.InformationStrategicBehavior.ZeroProfitRate.relevant
#print axioms TIO.InformationStrategicBehavior.ZeroProfitRate.unique
#print axioms TIO.InformationStrategicBehavior.ZeroProfitRate.hasDeriv
#print axioms TIO.InformationStrategicBehavior.ZeroProfitRate.r'_pos
#print axioms TIO.InformationStrategicBehavior.ZeroProfitRate.hasDerivAt_repay
#print axioms TIO.InformationStrategicBehavior.footnote_9_51_implicit
#print axioms TIO.InformationStrategicBehavior.repay_deriv_pos
#print axioms TIO.InformationStrategicBehavior.ZeroProfitRate.Wfun
#print axioms TIO.InformationStrategicBehavior.wfun_eventually
#print axioms TIO.InformationStrategicBehavior.claim_9_7_d
#print axioms TIO.InformationStrategicBehavior.claim_9_7_d_rate
#print axioms TIO.InformationStrategicBehavior.claim_9_7_f
#print axioms TIO.InformationStrategicBehavior.claim_9_7_f_worthwhile
#print axioms TIO.InformationStrategicBehavior.uniformDebtModel
#print axioms TIO.InformationStrategicBehavior.uniform_V
#print axioms TIO.InformationStrategicBehavior.uniformRateFn
#print axioms TIO.InformationStrategicBehavior.uniformRateDeriv
#print axioms TIO.InformationStrategicBehavior.uniform_repay
#print axioms TIO.InformationStrategicBehavior.uniformRate
#print axioms TIO.InformationStrategicBehavior.eq_9_17
#print axioms TIO.InformationStrategicBehavior.footnote_9_51_nonexistence
#print axioms TIO.InformationStrategicBehavior.claim_9_7_d_instance
#print axioms TIO.InformationStrategicBehavior.claim_9_7_d_counterexample
#print axioms TIO.InformationStrategicBehavior.SelModel
#print axioms TIO.InformationStrategicBehavior.SelModel.mk
#print axioms TIO.InformationStrategicBehavior.SelModel.pd
#print axioms TIO.InformationStrategicBehavior.SelModel.pm
#print axioms TIO.InformationStrategicBehavior.SelModel.r
#print axioms TIO.InformationStrategicBehavior.SelModel.pd_pos
#print axioms TIO.InformationStrategicBehavior.SelModel.pd_lt_pm
#print axioms TIO.InformationStrategicBehavior.SelModel.r_pos
#print axioms TIO.InformationStrategicBehavior.selExample
#print axioms TIO.InformationStrategicBehavior.selV1
#print axioms TIO.InformationStrategicBehavior.selV2
#print axioms TIO.InformationStrategicBehavior.claim_9_9_a
#print axioms TIO.InformationStrategicBehavior.SelSurvival
#print axioms TIO.InformationStrategicBehavior.SelSurvival.mk
#print axioms TIO.InformationStrategicBehavior.SelSurvival.S
#print axioms TIO.InformationStrategicBehavior.SelSurvival.anti
#print axioms TIO.InformationStrategicBehavior.SelSurvival.nonneg
#print axioms TIO.InformationStrategicBehavior.SelSurvival.le_one
#print axioms TIO.InformationStrategicBehavior.SelSurvival.zero
#print axioms TIO.InformationStrategicBehavior.selW
#print axioms TIO.InformationStrategicBehavior.selPayoff
#print axioms TIO.InformationStrategicBehavior.selPayoffNever
#print axioms TIO.InformationStrategicBehavior.selPay
#print axioms TIO.InformationStrategicBehavior.SelIsBest
#print axioms TIO.InformationStrategicBehavior.selB
#print axioms TIO.InformationStrategicBehavior.sel_exp_integral
#print axioms TIO.InformationStrategicBehavior.selW_measurable
#print axioms TIO.InformationStrategicBehavior.selW_nonneg
#print axioms TIO.InformationStrategicBehavior.selW_le
#print axioms TIO.InformationStrategicBehavior.selW_integrableOn
#print axioms TIO.InformationStrategicBehavior.selW_intervalIntegrable
#print axioms TIO.InformationStrategicBehavior.selW_split
#print axioms TIO.InformationStrategicBehavior.sel_exp_integral_Ioi
#print axioms TIO.InformationStrategicBehavior.selW_tail_bounds
#print axioms TIO.InformationStrategicBehavior.selW_interval_le
#print axioms TIO.InformationStrategicBehavior.selW_interval_nonneg
#print axioms TIO.InformationStrategicBehavior.selPay_coe
#print axioms TIO.InformationStrategicBehavior.selPay_top
#print axioms TIO.InformationStrategicBehavior.selB_coe
#print axioms TIO.InformationStrategicBehavior.selB_top
#print axioms TIO.InformationStrategicBehavior.selPay_affine
#print axioms TIO.InformationStrategicBehavior.selB_mono
#print axioms TIO.InformationStrategicBehavior.selB_strictMono
#print axioms TIO.InformationStrategicBehavior.footnote_9_62
#print axioms TIO.InformationStrategicBehavior.claim_9_9_e
#print axioms TIO.InformationStrategicBehavior.selPayoffNever_sub
#print axioms TIO.InformationStrategicBehavior.claim_9_9_b
#print axioms TIO.InformationStrategicBehavior.selDirac
#print axioms TIO.InformationStrategicBehavior.selDirac_integral_zero
#print axioms TIO.InformationStrategicBehavior.selDirac_integral_win
#print axioms TIO.InformationStrategicBehavior.selPayoff_dirac_win
#print axioms TIO.InformationStrategicBehavior.selPayoff_dirac_lose
#print axioms TIO.InformationStrategicBehavior.selPayoffNever_dirac_zero
#print axioms TIO.InformationStrategicBehavior.footnote_9_62_counterexample
#print axioms TIO.InformationStrategicBehavior.selPayoff_hasDerivAt
#print axioms TIO.InformationStrategicBehavior.eq_9_19_foc
#print axioms TIO.InformationStrategicBehavior.claim_9_9_h
#print axioms TIO.InformationStrategicBehavior.eq_9_19
#print axioms TIO.InformationStrategicBehavior.selPayoff_lower
#print axioms TIO.InformationStrategicBehavior.selPayoffNever_sub_le
#print axioms TIO.InformationStrategicBehavior.eq_9_19_best_response
#print axioms TIO.InformationStrategicBehavior.selInstS
#print axioms TIO.InformationStrategicBehavior.selInst
#print axioms TIO.InformationStrategicBehavior.selInstF
#print axioms TIO.InformationStrategicBehavior.figure_9_3
#print axioms TIO.InformationStrategicBehavior.selInstS_hasDerivAt
#print axioms TIO.InformationStrategicBehavior.eq_9_19_instance
#print axioms TIO.InformationStrategicBehavior.claim_9_9_f
#print axioms TIO.InformationStrategicBehavior.claim_9_9_g
#print axioms TIO.InformationStrategicBehavior.footnote_9_64
#print axioms TIO.InformationStrategicBehavior.claim_9_9_i
#print axioms TIO.InformationStrategicBehavior.claim_9_9_i_instance
#print axioms TIO.InformationStrategicBehavior.claim_9_9_j
#print axioms TIO.InformationStrategicBehavior.selAvg
#print axioms TIO.InformationStrategicBehavior.sel_kernel_integral
#print axioms TIO.InformationStrategicBehavior.claim_9_9_k
#print axioms TIO.InformationStrategicBehavior.selAvg_const
#print axioms TIO.InformationStrategicBehavior.footnote_9_65
#print axioms TIO.InformationStrategicBehavior.eq_9_19_exit_time
#print axioms TIO.InformationStrategicBehavior.claim_9_9_m
#print axioms TIO.InformationStrategicBehavior.claim_9_9_m_instance
#print axioms TIO.InformationStrategicBehavior.claim_9_9_o
#print axioms TIO.InformationStrategicBehavior.selAsymF
#print axioms TIO.InformationStrategicBehavior.selAsymT
#print axioms TIO.InformationStrategicBehavior.selAsymG
#print axioms TIO.InformationStrategicBehavior.selAsymF_props
#print axioms TIO.InformationStrategicBehavior.selAsym_ode
#print axioms TIO.InformationStrategicBehavior.selAsym_best
#print axioms TIO.InformationStrategicBehavior.selAsymG_lt
#print axioms TIO.InformationStrategicBehavior.claim_9_9_o_asym
#print axioms TIO.InformationStrategicBehavior.claim_9_9_o_wrong
#print axioms TIO.InformationStrategicBehavior.claim_9_9_o_wrong_instance
#print axioms TIO.InformationStrategicBehavior.claim_9_9_q
#print axioms TIO.InformationStrategicBehavior.claim_9_9_p
#print axioms TIO.InformationStrategicBehavior.footnote_9_58
#print axioms TIO.InformationStrategicBehavior.footnote_9_59
#print axioms TIO.InformationStrategicBehavior.rileyPayoff
#print axioms TIO.InformationStrategicBehavior.rileyNever
#print axioms TIO.InformationStrategicBehavior.rileyPayoff_hasDerivAt
#print axioms TIO.InformationStrategicBehavior.exercise_9_2_i
#print axioms TIO.InformationStrategicBehavior.rileyExpS
#print axioms TIO.InformationStrategicBehavior.rileyPhi
#print axioms TIO.InformationStrategicBehavior.rileyPhi_hasDerivAt
#print axioms TIO.InformationStrategicBehavior.rileyPhi_continuous
#print axioms TIO.InformationStrategicBehavior.rileyPhi_tendsto
#print axioms TIO.InformationStrategicBehavior.rileyExpS_integral
#print axioms TIO.InformationStrategicBehavior.rileyExpS_integral_Ioi
#print axioms TIO.InformationStrategicBehavior.riley_best_response
#print axioms TIO.InformationStrategicBehavior.exercise_9_2_ii
#print axioms TIO.InformationStrategicBehavior.exercise_9_2_ii_eqm
#print axioms TIO.InformationStrategicBehavior.exercise_9_2_ii_K_zero
#print axioms TIO.InformationStrategicBehavior.footnote_9_67
#print axioms TIO.InformationStrategicBehavior.exercise_9_3_i_hazard
#print axioms TIO.InformationStrategicBehavior.exercise_9_3_i
#print axioms TIO.InformationStrategicBehavior.exercise_9_3_i_k
#print axioms TIO.InformationStrategicBehavior.exercise_9_3_i_path
#print axioms TIO.InformationStrategicBehavior.kwBayes
#print axioms TIO.InformationStrategicBehavior.kwBayes_zero
#print axioms TIO.InformationStrategicBehavior.exercise_9_3_ii_atom
#print axioms TIO.InformationStrategicBehavior.exercise_9_3_ii
#print axioms TIO.InformationStrategicBehavior.kwWeak2Payoff
#print axioms TIO.InformationStrategicBehavior.exercise_9_3_ii_payoff
#print axioms TIO.InformationStrategicBehavior.re35Interim
#print axioms TIO.InformationStrategicBehavior.IsRE35Eqm
#print axioms TIO.InformationStrategicBehavior.re35Pe
#print axioms TIO.InformationStrategicBehavior.re35Strat
#print axioms TIO.InformationStrategicBehavior.re35Interim_eq
#print axioms TIO.InformationStrategicBehavior.re35_bestResp_iff
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_i
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_i_exists
#print axioms TIO.InformationStrategicBehavior.re35BayesGame
#print axioms TIO.InformationStrategicBehavior.re35BayesGame_isPrior
#print axioms TIO.InformationStrategicBehavior.re35BayesGame_expectedPayoff_zero
#print axioms TIO.InformationStrategicBehavior.re35BayesGame_expectedPayoff_one
#print axioms TIO.InformationStrategicBehavior.re35_isBNE_iff
#print axioms TIO.InformationStrategicBehavior.saiProfit_d_zero
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_d_zero
#print axioms TIO.InformationStrategicBehavior.re35Strat_d_zero
#print axioms TIO.InformationStrategicBehavior.re35Total
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_signal
#print axioms TIO.InformationStrategicBehavior.re35P2
#print axioms TIO.InformationStrategicBehavior.re35P2_fix
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_stage2
#print axioms TIO.InformationStrategicBehavior.re35W
#print axioms TIO.InformationStrategicBehavior.IsRE35SepPBE
#print axioms TIO.InformationStrategicBehavior.RE35NoMimic
#print axioms TIO.InformationStrategicBehavior.re35Bel
#print axioms TIO.InformationStrategicBehavior.re35W_le
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_suff
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_one_period
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_distort
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_one_period_instance
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_distort_instance
#print axioms TIO.InformationStrategicBehavior.re37MonoDemand
#print axioms TIO.InformationStrategicBehavior.re37Mono
#print axioms TIO.InformationStrategicBehavior.re37Profit1
#print axioms TIO.InformationStrategicBehavior.re37Profit2
#print axioms TIO.InformationStrategicBehavior.re37Q
#print axioms TIO.InformationStrategicBehavior.re37Duo
#print axioms TIO.InformationStrategicBehavior.re37MonoDemand_eq
#print axioms TIO.InformationStrategicBehavior.re37Demand1_eq
#print axioms TIO.InformationStrategicBehavior.re37Demand2_eq
#print axioms TIO.InformationStrategicBehavior.re37_mul_clamp_le
#print axioms TIO.InformationStrategicBehavior.re37Mono_eq
#print axioms TIO.InformationStrategicBehavior.re37Mono_mid
#print axioms TIO.InformationStrategicBehavior.re37Mono_high
#print axioms TIO.InformationStrategicBehavior.re37Mono_low
#print axioms TIO.InformationStrategicBehavior.re37Mono_half
#print axioms TIO.InformationStrategicBehavior.re37Mono_lt
#print axioms TIO.InformationStrategicBehavior.re37Mono_le
#print axioms TIO.InformationStrategicBehavior.review_exercise_37_i_monopoly
#print axioms TIO.InformationStrategicBehavior.re37_kink_br
#print axioms TIO.InformationStrategicBehavior.re37_kink_nash
#print axioms TIO.InformationStrategicBehavior.review_exercise_37_i_duopoly
#print axioms TIO.InformationStrategicBehavior.review_exercise_37_i_symm_unique
#print axioms TIO.InformationStrategicBehavior.review_exercise_37_i_asymm
#print axioms TIO.InformationStrategicBehavior.re37Val
#print axioms TIO.InformationStrategicBehavior.re37LP
#print axioms TIO.InformationStrategicBehavior.RE37Hyp
#print axioms TIO.InformationStrategicBehavior.RE37Hyp.mk
#print axioms TIO.InformationStrategicBehavior.RE37Hyp.t_pos
#print axioms TIO.InformationStrategicBehavior.RE37Hyp.t_le
#print axioms TIO.InformationStrategicBehavior.RE37Hyp.le_vh
#print axioms TIO.InformationStrategicBehavior.RE37Hyp.f_lo
#print axioms TIO.InformationStrategicBehavior.RE37Hyp.f_hi
#print axioms TIO.InformationStrategicBehavior.RE37Hyp.δ_pos
#print axioms TIO.InformationStrategicBehavior.re37Hyp_instance
#print axioms TIO.InformationStrategicBehavior.RE37Hyp.lt
#print axioms TIO.InformationStrategicBehavior.re37_gap
#print axioms TIO.InformationStrategicBehavior.re37_poly
#print axioms TIO.InformationStrategicBehavior.RE37Hyp.val_ge
#print axioms TIO.InformationStrategicBehavior.RE37Hyp.val_le
#print axioms TIO.InformationStrategicBehavior.re37LP_Mm
#print axioms TIO.InformationStrategicBehavior.re37LP_pay
#print axioms TIO.InformationStrategicBehavior.re37LP_entProfit
#print axioms TIO.InformationStrategicBehavior.re37_nec
#print axioms TIO.InformationStrategicBehavior.review_exercise_37_ii_a
#print axioms TIO.InformationStrategicBehavior.review_exercise_37_ii_b
#print axioms TIO.InformationStrategicBehavior.review_exercise_37_ii_b_suff
#print axioms TIO.InformationStrategicBehavior.review_exercise_37_ii_b_lt
#print axioms TIO.InformationStrategicBehavior.review_exercise_37_ii_b_ge
#print axioms TIO.InformationStrategicBehavior.review_exercise_37_ii_c
#print axioms TIO.InformationStrategicBehavior.review_exercise_37_ii_c_counter
#print axioms TIO.InformationStrategicBehavior.review_exercise_37_ii_c_isPBE
#print axioms TIO.InformationStrategicBehavior.re38Chain
#print axioms TIO.InformationStrategicBehavior.review_exercise_38_i
#print axioms TIO.InformationStrategicBehavior.review_exercise_38_ii
#print axioms TIO.InformationStrategicBehavior.re38TM
#print axioms TIO.InformationStrategicBehavior.re38TM_hyp
#print axioms TIO.InformationStrategicBehavior.review_exercise_38_iii_strong
#print axioms TIO.InformationStrategicBehavior.review_exercise_38_iii
#print axioms TIO.InformationStrategicBehavior.re38_interior
#print axioms TIO.InformationStrategicBehavior.re38_none
#print axioms TIO.InformationStrategicBehavior.review_exercise_38_iv_le
#print axioms TIO.InformationStrategicBehavior.review_exercise_38_iv_gt
#print axioms TIO.InformationStrategicBehavior.review_exercise_38_iv_exists
#print axioms TIO.InformationStrategicBehavior.re35X
#print axioms TIO.InformationStrategicBehavior.re35E
#print axioms TIO.InformationStrategicBehavior.re35G
#print axioms TIO.InformationStrategicBehavior.re35G_eq
#print axioms TIO.InformationStrategicBehavior.re35X_sub
#print axioms TIO.InformationStrategicBehavior.re35E_nonneg
#print axioms TIO.InformationStrategicBehavior.re35E_pos
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_stage2_beliefs
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_stage2_payoff
#print axioms TIO.InformationStrategicBehavior.re35R
#print axioms TIO.InformationStrategicBehavior.re35R_sq
#print axioms TIO.InformationStrategicBehavior.re35X_true_false
#print axioms TIO.InformationStrategicBehavior.re35X_nonneg
#print axioms TIO.InformationStrategicBehavior.re35R_mono
#print axioms TIO.InformationStrategicBehavior.re35ExpCost_mem
#print axioms TIO.InformationStrategicBehavior.re35Psi
#print axioms TIO.InformationStrategicBehavior.re35R_diff
#print axioms TIO.InformationStrategicBehavior.re35G_eq_X
#print axioms TIO.InformationStrategicBehavior.re35G_mono
#print axioms TIO.InformationStrategicBehavior.re35R_sq'
#print axioms TIO.InformationStrategicBehavior.re35R_le_BR
#print axioms TIO.InformationStrategicBehavior.re35ExpCost_one
#print axioms TIO.InformationStrategicBehavior.re35ExpCost_zero
#print axioms TIO.InformationStrategicBehavior.re35ExpCost_half
#print axioms TIO.InformationStrategicBehavior.re35BR_sub
#print axioms TIO.InformationStrategicBehavior.RE35MixProfile
#print axioms TIO.InformationStrategicBehavior.re35MixMean
#print axioms TIO.InformationStrategicBehavior.re35MixCont
#print axioms TIO.InformationStrategicBehavior.re35MixVar
#print axioms TIO.InformationStrategicBehavior.re35MixPay
#print axioms TIO.InformationStrategicBehavior.IsRE35MixPBE
#print axioms TIO.InformationStrategicBehavior.re35Mix_martingale
#print axioms TIO.InformationStrategicBehavior.re35G_expand
#print axioms TIO.InformationStrategicBehavior.re35MixCont_eq
#print axioms TIO.InformationStrategicBehavior.re35MixPay_eq
#print axioms TIO.InformationStrategicBehavior.isRE35MixPBE_iff
#print axioms TIO.InformationStrategicBehavior.re35Mix_low_only_mu
#print axioms TIO.InformationStrategicBehavior.re35Mix_high_only_mu
#print axioms TIO.InformationStrategicBehavior.re35Mix_shared_mu
#print axioms TIO.InformationStrategicBehavior.re35Mix_indiff
#print axioms TIO.InformationStrategicBehavior.re35Mix_dev_bound
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_sorting
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_shared_psi
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_low_only
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_high_only
#print axioms TIO.InformationStrategicBehavior.re35HybSigma
#print axioms TIO.InformationStrategicBehavior.re35HybBel
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_hybrid_suff
#print axioms TIO.InformationStrategicBehavior.re35PoolBel
#print axioms TIO.InformationStrategicBehavior.re35Pool_mean
#print axioms TIO.InformationStrategicBehavior.re35Pool_mu
#print axioms TIO.InformationStrategicBehavior.RE35PoolCond
#print axioms TIO.InformationStrategicBehavior.re35Pool_necessary
#print axioms TIO.InformationStrategicBehavior.re35Pool_sufficient
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_pool_iff
#print axioms TIO.InformationStrategicBehavior.re35Pool_u_iff
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_pool_exists_iff
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_pool_instance
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_no_pool_instance
#print axioms TIO.InformationStrategicBehavior.RE35Intuitive
#print axioms TIO.InformationStrategicBehavior.re35Intuitive_iff
#print axioms TIO.InformationStrategicBehavior.re35Mix_clause2
#print axioms TIO.InformationStrategicBehavior.re35Kap
#print axioms TIO.InformationStrategicBehavior.re35Y
#print axioms TIO.InformationStrategicBehavior.re35R_shared_eq
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_shared_intuitive
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_pool_intuitive_iff
#print axioms TIO.InformationStrategicBehavior.RE35SC
#print axioms TIO.InformationStrategicBehavior.re35SC_of
#print axioms TIO.InformationStrategicBehavior.re35Gap
#print axioms TIO.InformationStrategicBehavior.re35LCL
#print axioms TIO.InformationStrategicBehavior.re35LCH
#print axioms TIO.InformationStrategicBehavior.RE35HIC
#print axioms TIO.InformationStrategicBehavior.re35_gap_eq
#print axioms TIO.InformationStrategicBehavior.re35_gap_le
#print axioms TIO.InformationStrategicBehavior.re35_low_eq
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_intuitive_sep
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_intuitive
#print axioms TIO.InformationStrategicBehavior.re35LCSigma
#print axioms TIO.InformationStrategicBehavior.re35LCBel
#print axioms TIO.InformationStrategicBehavior.re35LC_facts
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_least_cost
#print axioms TIO.InformationStrategicBehavior.re35W_eq
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_least_cost_sep
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_hybrid_instance
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_intuitive_instance
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_intuitive_counter
#print axioms TIO.InformationStrategicBehavior.re35_shared_psi_X
#print axioms TIO.InformationStrategicBehavior.re35_low_indiff_X
#print axioms TIO.InformationStrategicBehavior.re35_shared_pair
#print axioms TIO.InformationStrategicBehavior.re35_three_shared
#print axioms TIO.InformationStrategicBehavior.re35_three_equidist
#print axioms TIO.InformationStrategicBehavior.re35_set_le_two
#print axioms TIO.InformationStrategicBehavior.re35_set_le_one
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_shared_le_two
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_high_only_le_two
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_support_card
#print axioms TIO.InformationStrategicBehavior.IsRE35Hybrid
#print axioms TIO.InformationStrategicBehavior.re35GL
#print axioms TIO.InformationStrategicBehavior.re35GH
#print axioms TIO.InformationStrategicBehavior.re35HybEL
#print axioms TIO.InformationStrategicBehavior.re35HybHO
#print axioms TIO.InformationStrategicBehavior.RE35HybCond
#print axioms TIO.InformationStrategicBehavior.re35R_offsets
#print axioms TIO.InformationStrategicBehavior.re35G_strict_mono
#print axioms TIO.InformationStrategicBehavior.re35Hyb_shared_bounds
#print axioms TIO.InformationStrategicBehavior.re35Hyb_EL_of
#print axioms TIO.InformationStrategicBehavior.re35Hyb_HO_of
#print axioms TIO.InformationStrategicBehavior.re35Hybrid_necessary
#print axioms TIO.InformationStrategicBehavior.re35Hyb3Sigma
#print axioms TIO.InformationStrategicBehavior.re35Hyb3Bel
#print axioms TIO.InformationStrategicBehavior.re35_hyb3_pbe
#print axioms TIO.InformationStrategicBehavior.re35_hyb_build
#print axioms TIO.InformationStrategicBehavior.re35Hybrid_sufficient
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_hybrid_iff
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_no_shared
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_hybrid_exists_instance
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_no_hybrid_instance
#print axioms TIO.InformationStrategicBehavior.IsRE35AsymPBE
#print axioms TIO.InformationStrategicBehavior.isRE35MixPBE_iff_asym
#print axioms TIO.InformationStrategicBehavior.RE35RedEq
#print axioms TIO.InformationStrategicBehavior.isRE35MixPBE_iff_redEq
#print axioms TIO.InformationStrategicBehavior.isRE35AsymPBE_iff
#print axioms TIO.InformationStrategicBehavior.re35RedEq_indiff
#print axioms TIO.InformationStrategicBehavior.re35RedEq_dev_bound
#print axioms TIO.InformationStrategicBehavior.re35RedEq_sorting
#print axioms TIO.InformationStrategicBehavior.re35RedEq_low_only
#print axioms TIO.InformationStrategicBehavior.re35RedEq_high_only
#print axioms TIO.InformationStrategicBehavior.re35RedEq_shared_le_two
#print axioms TIO.InformationStrategicBehavior.re35RedEq_pool_iff
#print axioms TIO.InformationStrategicBehavior.re35SepSigma
#print axioms TIO.InformationStrategicBehavior.re35SepBel
#print axioms TIO.InformationStrategicBehavior.re35RedEq_sep_iff
#print axioms TIO.InformationStrategicBehavior.re35RedEq_shift
#print axioms TIO.InformationStrategicBehavior.re35_asym_means
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_asym_instance
#print axioms TIO.InformationStrategicBehavior.RE35MeasProfile
#print axioms TIO.InformationStrategicBehavior.re35MeasMean
#print axioms TIO.InformationStrategicBehavior.re35MeasCont
#print axioms TIO.InformationStrategicBehavior.re35MeasVar
#print axioms TIO.InformationStrategicBehavior.re35MeasPay
#print axioms TIO.InformationStrategicBehavior.IsRE35MeasPBE
#print axioms TIO.InformationStrategicBehavior.re35Meas_integrable
#print axioms TIO.InformationStrategicBehavior.re35Meas_integral_poly
#print axioms TIO.InformationStrategicBehavior.re35Meas_mu_sum
#print axioms TIO.InformationStrategicBehavior.re35Meas_expCost_sum
#print axioms TIO.InformationStrategicBehavior.re35MeasCont_eq
#print axioms TIO.InformationStrategicBehavior.re35MeasPay_eq
#print axioms TIO.InformationStrategicBehavior.isRE35MeasPBE_iff
#print axioms TIO.InformationStrategicBehavior.re35Meas_null_high
#print axioms TIO.InformationStrategicBehavior.re35Meas_null_low
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_measure_finite
#print axioms TIO.InformationStrategicBehavior.re35Meas_integral_finset
#print axioms TIO.InformationStrategicBehavior.re35G_continuous_belief
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_measure_to_finite
#print axioms TIO.InformationStrategicBehavior.re35DiracMeas
#print axioms TIO.InformationStrategicBehavior.re35PessBel
#print axioms TIO.InformationStrategicBehavior.re35PessBel_mem
#print axioms TIO.InformationStrategicBehavior.re35PessBel_not_mem
#print axioms TIO.InformationStrategicBehavior.re35DiracMeas_integral
#print axioms TIO.InformationStrategicBehavior.re35_withDensity_finsetSum
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_finite_to_measure
#print axioms TIO.InformationStrategicBehavior.RE35FirmIntuitive
#print axioms TIO.InformationStrategicBehavior.RE35AsymIntuitive
#print axioms TIO.InformationStrategicBehavior.re35AsymIntuitive_iff_sym
#print axioms TIO.InformationStrategicBehavior.RE35RedIntuitive
#print axioms TIO.InformationStrategicBehavior.re35FirmIntuitive_iff
#print axioms TIO.InformationStrategicBehavior.re35RedEq_shared_intuitive
#print axioms TIO.InformationStrategicBehavior.re35RedEq_intuitive_sep
#print axioms TIO.InformationStrategicBehavior.re35RedEq_intuitive
#print axioms TIO.InformationStrategicBehavior.re35_asym_sym_means
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_asym_intuitive_sep
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_asym_intuitive
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_asym_least_cost
#print axioms TIO.InformationStrategicBehavior.review_exercise_35_ii_asym_instance_not_intuitive
#print axioms TIO.InformationStrategicBehavior.woa_orbit_const
#print axioms TIO.InformationStrategicBehavior.woa_orbit_pinned
#print axioms TIO.InformationStrategicBehavior.woa_orbit_same
#print axioms TIO.InformationStrategicBehavior.woa_exp_sqrt_tendsto
#print axioms TIO.InformationStrategicBehavior.exercise_9_2_ii_orbit
#print axioms TIO.InformationStrategicBehavior.exercise_9_2_ii_orbit_injective
#print axioms TIO.InformationStrategicBehavior.exercise_9_2_ii_section_continuum
#print axioms TIO.InformationStrategicBehavior.exercise_9_2_ii_difference
