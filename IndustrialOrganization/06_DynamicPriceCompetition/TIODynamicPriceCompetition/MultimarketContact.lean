/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIODynamicPriceCompetition.SupergameApplications
import TIODynamicPriceCompetition.MarketSharing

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
