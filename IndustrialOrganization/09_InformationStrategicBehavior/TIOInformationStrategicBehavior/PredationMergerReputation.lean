/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOInformationStrategicBehavior.LimitPricing
import TIOEntryAccommodationExit.ReviewExercises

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
