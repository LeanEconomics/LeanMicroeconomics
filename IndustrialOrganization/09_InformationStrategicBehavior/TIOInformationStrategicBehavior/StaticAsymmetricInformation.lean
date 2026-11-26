/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOShortRunPriceCompetition.BertrandParadox
import MWGSimultaneousMoveGames.Bayesian
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Integration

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
