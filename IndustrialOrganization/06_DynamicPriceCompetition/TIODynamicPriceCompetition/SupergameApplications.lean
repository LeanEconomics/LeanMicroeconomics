/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIODynamicPriceCompetition.Supergame
import MWGMarketPower.RepeatedBertrandExercises
import MWGMarketPower.BertrandCosts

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
