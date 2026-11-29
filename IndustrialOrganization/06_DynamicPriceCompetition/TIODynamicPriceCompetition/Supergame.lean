/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIODynamicPriceCompetition.StaticApproaches
import MWGMarketPower.FolkTheorem
import MWGMarketPower.RepeatedBertrand2
import MWGMarketPower.FiniteRepeatedBertrand
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Ring.GeomSum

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
