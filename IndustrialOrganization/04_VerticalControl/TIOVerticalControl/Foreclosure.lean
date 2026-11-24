/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Market foreclosure: contracts as barriers to entry (Aghion-Bolton)

Tirole, §4.6.2 "Market Foreclosure", pp. 193-198: §4.6.2.1 (generalities, verbal) and §4.6.2.2
"Contracts as Barriers to Entry" (Aghion and Bolton 1987), with footnotes 60-62.

**Model.** An incumbent seller with unit cost `1/2` and a buyer with unit demand and valuation
`1`; after contracting, an entrant appears with cost `c` uniformly distributed on `[0, 1]`,
known only to the entrant. Expectations over `c` are the real integrals `∫₀¹ g(c) dc`
(`fcUnifExp`); `fcProb` is the probability of an event and `fcCdf t = max 0 (min t 1)` the
uniform cdf. A contract is a price `P` and liquidated damages `d`; the buyer accepts an
entrant's offer `q` iff `q + d ≤ P` (`fcEntrantProfit`). In the continuation the entrant offers
`P − d` iff `c < P − d`; the realised payment of the buyer, the incumbent's and the entrant's
profits are `fcBuyerPay`, `fcIncProfit`, `fcEntProfit`. Without a contract, entry and Bertrand
competition (`fcBertEntrant`, `fcBertIncumbent`, `IsFCBertrandNash`) give price `1/2` when
`c < 1/2`, otherwise the incumbent's monopoly price `1` (`fcMonopolyProfit`).

**Results.**
* `claim_4_6_2_a`: the integrated structure's expected cost of offering `p` to the entrant is
  `p Prob(c ≤ p) + ½ Prob(c > p) = p² + (1 − p)/2` on `[0, 1]`, uniquely minimised over all real
  `p` at `p = 1/4` (value `7/16`); `claim_4_6_2_a_strict`: acceptance iff `c < p` gives the
  same cost.
* `claim_4_6_2_b`: for `c ∈ (1/4, 1/2)` the incumbent supplies although `c < 1/2`; the social
  production cost is `13/32` against the efficient `3/8`.
* `fc_entrant_best`, `claim_4_6_2_c`: under the contract `(3/4, 1/2)` the buyer accepts iff the
  offer is at most `1/4`; the entrant offers exactly `1/4` iff `c < 1/4`; same allocation (up to
  the null event `c = 1/4`) and expected joint profit `1 − 7/16` as the integrated structure.
* `claim_4_6_2_d`: Bertrand price `1/2` after entry, monopoly price `1`, expected price `3/4`.
* `claim_4_6_2_e`: with the contract the buyer pays `3/4` whatever `c`, the same in expectation
  as without; `footnote_4_60`: integrated surplus `9/16`, incumbent's profit `5/16`, buyer `1/4`,
  entrant `1/32`, and no acceptable contract gives the incumbent more than `5/16`.
* `claim_4_6_2_f`: entry probability `1/4` against the efficient `1/2`; the threshold `1/2`
  uniquely minimises social cost, while among ALL contracts `(P, d)` the incumbent-buyer pair's
  expected payoff is maximised iff `P − d = 1/4`, and the incumbent's best contract that the
  buyer accepts is uniquely `(3/4, 1/2)`.
* `claim_4_6_2_g`: with a fixed entry cost `F > 1`, supplying one buyer is never profitable and
  the incumbent's monopoly price is `1`.

**Departures.** The post-entry Bertrand game is modelled directly (unit demand is
discontinuous, so MWG's Exercise 12.C.4(a) does not apply); ties go to the low-cost entrant and
the selection "the incumbent does not price below cost" pins down the price `1/2`. At `c = 1/4`
the indifferent entrant is taken not to offer, as in the book. Contracts in `claim_4_6_2_f`
range over all real `(P, d)`; the buyer's contract payoff `1 − P` is compared with his
no-contract expected payoff `1/4`.
-/

namespace TIO.VerticalControl

/-- Expectation over the entrant's cost `c ∼ U[0, 1]` (Tirole, §4.6.2.2, p. 196):
`E g = ∫₀¹ g(c) dc`. -/
noncomputable def fcUnifExp (g : ℝ → ℝ) : ℝ := ∫ c in (0 : ℝ)..1, g c

/-- Probability of an event `E` under `c ∼ U[0, 1]` (Tirole, §4.6.2.2, p. 196). -/
noncomputable def fcProb (E : ℝ → Prop) [DecidablePred E] : ℝ :=
  fcUnifExp (fun c => if E c then 1 else 0)

/-- The uniform cdf on `[0, 1]`, `F(t) = max 0 (min t 1)`. -/
noncomputable def fcCdf (t : ℝ) : ℝ := max 0 (min t 1)

theorem fcCdf_of_nonpos {t : ℝ} (ht : t ≤ 0) : fcCdf t = 0 := by
  unfold fcCdf; exact max_eq_left (le_trans (min_le_left _ _) ht)

theorem fcCdf_of_one_le {t : ℝ} (ht : 1 ≤ t) : fcCdf t = 1 := by
  unfold fcCdf; rw [min_eq_right ht]; norm_num

theorem fcCdf_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : fcCdf t = t := by
  unfold fcCdf; rw [min_eq_left h1, max_eq_right h0]

/-- Splitting the uniform expectation of a function that switches from `f` to `g` at `t`. -/
theorem fc_unifExp_split {E : ℝ → Prop} [DecidablePred E] {f g : ℝ → ℝ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hf : Continuous f) (hg : Continuous g)
    (hlt : ∀ c, c < t → E c) (hgt : ∀ c, t < c → ¬ E c) :
    fcUnifExp (fun c => if E c then f c else g c) =
      (∫ c in (0 : ℝ)..t, f c) + ∫ c in t..1, g c := by
  have h1 : Set.EqOn f (fun c => if E c then f c else g c) (Set.Ioo 0 t) := fun c hc => by
    simp only [hlt c hc.2, ↓reduceIte]
  have h2 : Set.EqOn g (fun c => if E c then f c else g c) (Set.Ioo t 1) := fun c hc => by
    simp only [hgt c hc.1, ↓reduceIte]
  have i1 : IntervalIntegrable (fun c => if E c then f c else g c) MeasureTheory.volume 0 t :=
    (hf.intervalIntegrable 0 t).congr_uIoo (by rwa [Set.uIoo_of_le ht0])
  have i2 : IntervalIntegrable (fun c => if E c then f c else g c) MeasureTheory.volume t 1 :=
    (hg.intervalIntegrable t 1).congr_uIoo (by rwa [Set.uIoo_of_le ht1])
  unfold fcUnifExp
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_congr_Ioo_of_le ht0 h1.symm,
    intervalIntegral.integral_congr_Ioo_of_le ht1 h2.symm]

/-- Uniform expectation of a two-valued function switching at an arbitrary real `t`:
`a F(t) + b (1 − F(t))`. -/
theorem fc_exp_ite {E : ℝ → Prop} [DecidablePred E] {t : ℝ} (a b : ℝ)
    (hlt : ∀ c, c < t → E c) (hgt : ∀ c, t < c → ¬ E c) :
    fcUnifExp (fun c => if E c then a else b) = a * fcCdf t + b * (1 - fcCdf t) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [fcCdf_of_nonpos ht]
    unfold fcUnifExp
    rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one (g := fun _ => b) (fun c hc => by
      simp only [hgt c (by linarith [hc.1]), ↓reduceIte])]
    simp
  rcases le_or_gt 1 t with ht1 | ht1
  · rw [fcCdf_of_one_le ht1]
    unfold fcUnifExp
    rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one (g := fun _ => a) (fun c hc => by
      simp only [hlt c (by linarith [hc.2]), ↓reduceIte])]
    simp
  · rw [fcCdf_of_mem ht.le ht1.le,
      fc_unifExp_split (f := fun _ => a) (g := fun _ => b) ht.le ht1.le continuous_const
        continuous_const hlt hgt]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring

/-- `Prob(c ≤ p) = F(p)`, `Prob(c < p) = F(p)` and `Prob(c > p) = 1 − F(p)` for `c ∼ U[0, 1]`
(Tirole, §4.6.2.2, p. 196). -/
theorem fc_prob (p : ℝ) :
    fcProb (fun c => c ≤ p) = fcCdf p ∧ fcProb (fun c => c < p) = fcCdf p ∧
      fcProb (fun c => p < c) = 1 - fcCdf p := by
  refine ⟨?_, ?_, ?_⟩
  · unfold fcProb
    rw [fc_exp_ite (t := p) 1 0 (fun c h => h.le) (fun c h => not_le.mpr h)]; ring
  · unfold fcProb
    rw [fc_exp_ite (t := p) 1 0 (fun c h => h) (fun c h => not_lt.mpr h.le)]; ring
  · unfold fcProb
    have hfun : (fun c : ℝ => if p < c then (1 : ℝ) else 0) =
        fun c => if c ≤ p then 0 else 1 := by
      funext c
      by_cases h : c ≤ p
      · simp [h, not_lt.mpr h]
      · simp [h, not_le.mp h]
    rw [hfun, fc_exp_ite (t := p) 0 1 (fun c h => h.le) (fun c h => not_le.mpr h)]; ring

/-! ## The integrated structure -/

/-- The incumbent-buyer structure's expected procurement cost when it offers the price `p` to
the entrant, who accepts iff `c ≤ p`, the incumbent producing at `1/2` otherwise (Tirole,
§4.6.2.2, p. 196). -/
noncomputable def fcIntegratedCost (p : ℝ) : ℝ :=
  fcUnifExp (fun c => if c ≤ p then p else 1 / 2)

theorem fcIntegratedCost_cdf (p : ℝ) :
    fcIntegratedCost p = p * fcCdf p + 1 / 2 * (1 - fcCdf p) :=
  fc_exp_ite p (1 / 2) (fun _ h => h.le) (fun _ h => not_le.mpr h)

theorem fcIntegratedCost_eq {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    fcIntegratedCost p = p ^ 2 + (1 - p) / 2 := by
  rw [fcIntegratedCost_cdf, fcCdf_of_mem h0 h1]; ring

/-- The cost `p² + (1 − p)/2` exceeds its minimum `7/16` by `(p − 1/4)²` on `[0, 1]`, and by
more outside. -/
theorem fcIntegratedCost_ge (p : ℝ) :
    7 / 16 + (if 0 ≤ p ∧ p ≤ 1 then (p - 1 / 4) ^ 2 else 1 / 16) ≤ fcIntegratedCost p := by
  rw [fcIntegratedCost_cdf]
  rcases le_or_gt p 0 with h | h
  · have hn : ¬ (0 ≤ p ∧ p ≤ 1) ∨ p = 0 := by
      rcases eq_or_lt_of_le h with h' | h'
      · exact Or.inr h'
      · exact Or.inl fun hh => absurd hh.1 (not_le.mpr h')
    rw [fcCdf_of_nonpos h]
    rcases hn with hn | hn
    · simp only [hn, ↓reduceIte]; norm_num
    · subst hn; norm_num
  rcases le_or_gt 1 p with h1 | h1
  · rw [fcCdf_of_one_le h1]
    split_ifs with hh
    · have : p = 1 := le_antisymm hh.2 h1
      subst this; norm_num
    · linarith
  · rw [fcCdf_of_mem h.le h1.le]
    simp only [h.le, h1.le, and_self, ↓reduceIte]
    nlinarith [sq_nonneg (p - 1 / 4)]

/-- **Claim** (Tirole, §4.6.2.2, p. 196). The integrated incumbent-buyer structure minimises
`p Prob(c ≤ p) + ½ Prob(c > p) = p² + ½(1 − p)` (on `[0, 1]`); over all real offers `p` the
unique minimiser is `p = 1/4`, with expected cost `7/16`. -/
theorem claim_4_6_2_a :
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      fcIntegratedCost p = p * fcProb (fun c => c ≤ p) + 1 / 2 * fcProb (fun c => p < c) ∧
      fcIntegratedCost p = p ^ 2 + 1 / 2 * (1 - p)) ∧
    fcIntegratedCost (1 / 4) = 7 / 16 ∧
    ∀ p : ℝ, fcIntegratedCost (1 / 4) ≤ fcIntegratedCost p ∧
      (fcIntegratedCost p = fcIntegratedCost (1 / 4) → p = 1 / 4) := by
  have h14 : fcIntegratedCost (1 / 4) = 7 / 16 := by
    rw [fcIntegratedCost_eq (by norm_num) (by norm_num)]; norm_num
  refine ⟨fun p h0 h1 => ⟨?_, ?_⟩, h14, fun p => ⟨?_, fun hp => ?_⟩⟩
  · obtain ⟨ha, -, hc⟩ := fc_prob p
    rw [ha, hc, fcIntegratedCost_cdf]
  · rw [fcIntegratedCost_eq h0 h1]; ring
  · have := fcIntegratedCost_ge p
    rw [h14]
    split_ifs at this <;> nlinarith [sq_nonneg (p - 1 / 4)]
  · have := fcIntegratedCost_ge p
    rw [hp, h14] at this
    split_ifs at this
    · nlinarith [sq_nonneg (p - 1 / 4)]
    · linarith

/-- **Claim** (Tirole, §4.6.2.2, p. 196). The text says the offer is accepted iff it EXCEEDS
`c`; the displayed formula uses `c ≤ p`. On `[0, 1]` both give the same expected cost. -/
theorem claim_4_6_2_a_strict {p : ℝ} :
    fcUnifExp (fun c => if c < p then p else 1 / 2) = fcIntegratedCost p := by
  rw [fcIntegratedCost_cdf]
  exact fc_exp_ite p (1 / 2) (fun _ h => h) (fun _ h => not_lt.mpr h.le)

/-- Social (resource) production cost when the entrant produces iff `c < t`:
`E[c 1{c < t} + ½ 1{c ≥ t}]` (Tirole, §4.6.2.2, pp. 196-197). -/
noncomputable def fcSocialCost (t : ℝ) : ℝ := fcUnifExp (fun c => if c < t then c else 1 / 2)

theorem fcSocialCost_eq {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    fcSocialCost t = t ^ 2 / 2 + (1 - t) / 2 := by
  unfold fcSocialCost
  rw [fc_unifExp_split (f := fun c => c) (g := fun _ => 1 / 2) h0 h1 continuous_id
    continuous_const (fun _ h => h) (fun _ h => not_lt.mpr h.le)]
  simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **Claim** (Tirole, §4.6.2.2, p. 196). The integrated structure's offer `1/4` yields an
inefficient production structure: when `c ∈ (1/4, 1/2)` the entrant's offer is refused and the
incumbent supplies at cost `1/2 > c`; the social production cost is `13/32`, above the efficient
`E min(c, 1/2) = 3/8`. -/
theorem claim_4_6_2_b :
    (∀ c : ℝ, 1 / 4 < c → c < 1 / 2 → ¬ (c ≤ 1 / 4) ∧ c < 1 / 2) ∧
    fcSocialCost (1 / 4) = 13 / 32 ∧ fcSocialCost (1 / 2) = 3 / 8 ∧
    fcUnifExp (fun c => min c (1 / 2)) = 3 / 8 := by
  refine ⟨fun c h1 h2 => ⟨not_le.mpr h1, h2⟩, ?_, ?_, ?_⟩
  · rw [fcSocialCost_eq (by norm_num) (by norm_num)]; norm_num
  · rw [fcSocialCost_eq (by norm_num) (by norm_num)]; norm_num
  · have hfun : (fun c : ℝ => min c (1 / 2)) = fun c => if c ≤ 1 / 2 then c else 1 / 2 := by
      funext c
      by_cases h : c ≤ 1 / 2
      · simp only [h, ↓reduceIte, min_eq_left]
      · simp only [h, ↓reduceIte]; exact min_eq_right (not_le.mp h).le
    rw [hfun, fc_unifExp_split (f := fun c => c) (g := fun _ => 1 / 2) (by norm_num)
      (by norm_num) continuous_id continuous_const (fun _ h => h.le) (fun _ h => not_le.mpr h)]
    simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul]
    norm_num

/-! ## The exclusionary contract -/

/-- The entrant's profit from a take-it-or-leave-it offer `q` to a buyer bound by the contract
`(P, d)` (price `P`, liquidated damages `d`): the buyer accepts iff `q + d ≤ P` (Tirole,
§4.6.2.2, pp. 196-197). A refused offer, or no offer, earns `0`. -/
noncomputable def fcEntrantProfit (P d c q : ℝ) : ℝ := if q + d ≤ P then q - c else 0

/-- The entrant's best offer under any contract `(P, d)`, threshold `t = P − d`: if `c < t`
the offer `t` is the unique best offer and is profitable; if `c ≥ t` no offer is profitable,
and if `c > t` every accepted offer loses money (Tirole, §4.6.2.2, p. 197). -/
theorem fc_entrant_best (P d c : ℝ) :
    (c < P - d → (∀ q, fcEntrantProfit P d c q ≤ fcEntrantProfit P d c (P - d)) ∧
      0 < fcEntrantProfit P d c (P - d) ∧
      ∀ q, fcEntrantProfit P d c q = fcEntrantProfit P d c (P - d) → q = P - d) ∧
    (P - d ≤ c → ∀ q, fcEntrantProfit P d c q ≤ 0) ∧
    (P - d < c → ∀ q, q + d ≤ P → fcEntrantProfit P d c q < 0) := by
  have hself : fcEntrantProfit P d c (P - d) = P - d - c := by
    unfold fcEntrantProfit; simp only [sub_add_cancel, le_refl, ↓reduceIte]
  refine ⟨fun hc => ⟨fun q => ?_, ?_, fun q hq => ?_⟩, fun hc q => ?_, fun hc q hq => ?_⟩
  · rw [hself]; unfold fcEntrantProfit; split_ifs <;> linarith
  · rw [hself]; linarith
  · rw [hself] at hq; unfold fcEntrantProfit at hq; split_ifs at hq <;> linarith
  · unfold fcEntrantProfit; split_ifs <;> linarith
  · unfold fcEntrantProfit; simp only [hq, ↓reduceIte]; linarith

/-- The buyer's realised payment under the contract `(P, d)` when the entrant offers `P − d`
iff `c < P − d` (Tirole, §4.6.2.2, p. 197): the entrant's price plus damages, or `P`. -/
noncomputable def fcBuyerPay (P d c : ℝ) : ℝ := if c < P - d then (P - d) + d else P

/-- The incumbent's realised profit under the contract `(P, d)`: damages `d` on entry,
otherwise `P − 1/2` (Tirole, §4.6.2.2, p. 197). -/
noncomputable def fcIncProfit (P d c : ℝ) : ℝ := if c < P - d then d else P - 1 / 2

/-- The entrant's realised profit under the contract `(P, d)` (Tirole, §4.6.2.2, p. 197). -/
noncomputable def fcEntProfit (P d c : ℝ) : ℝ := if c < P - d then (P - d) - c else 0

/-- The buyer pays `P` whatever `c`. -/
theorem fcBuyerPay_eq (P d c : ℝ) : fcBuyerPay P d c = P := by
  unfold fcBuyerPay; split_ifs <;> ring

/-- Expected joint payoff of the incumbent-buyer pair under ANY contract `(P, d)` equals the
integrated structure's surplus `1 − fcIntegratedCost (P − d)`. -/
theorem fc_pair_exp (P d : ℝ) :
    fcUnifExp (fun c => 1 - fcBuyerPay P d c + fcIncProfit P d c) =
      1 - fcIntegratedCost (P - d) := by
  have hfun : (fun c => 1 - fcBuyerPay P d c + fcIncProfit P d c) =
      fun c => if c < P - d then 1 - P + d else 1 / 2 := by
    funext c; unfold fcBuyerPay fcIncProfit; split_ifs <;> ring
  rw [hfun, fc_exp_ite (t := P - d) (1 - P + d) (1 / 2) (fun _ h => h)
    (fun _ h => not_lt.mpr h.le), fcIntegratedCost_cdf]
  ring

/-- Expected profit of the incumbent under the contract `(P, d)`. -/
theorem fc_inc_exp (P d : ℝ) :
    fcUnifExp (fcIncProfit P d) = d * fcCdf (P - d) + (P - 1 / 2) * (1 - fcCdf (P - d)) :=
  fc_exp_ite d (P - 1 / 2) (fun _ h => h) (fun _ h => not_lt.mpr h.le)

/-- **Claim** (Tirole, §4.6.2.2, pp. 196-197). Under the contract "price `3/4`, damages `1/2`"
the buyer accepts the entrant's offer iff it does not exceed `3/4 − 1/2 = 1/4`; the
profit-maximising entrant offers exactly `1/4` iff `c < 1/4` (no profitable offer otherwise);
the allocation is that of the integrated structure (entry iff `c < 1/4` vs `c ≤ 1/4`, the same
probability) and the vertical structure's expected joint profit is the integrated one,
`1 − 7/16`. -/
theorem claim_4_6_2_c :
    (∀ q : ℝ, q + 1 / 2 ≤ 3 / 4 ↔ q ≤ 1 / 4) ∧
    (∀ c : ℝ, c < 1 / 4 →
      (∀ q, fcEntrantProfit (3 / 4) (1 / 2) c q ≤ fcEntrantProfit (3 / 4) (1 / 2) c (1 / 4)) ∧
      0 < fcEntrantProfit (3 / 4) (1 / 2) c (1 / 4) ∧
      ∀ q, fcEntrantProfit (3 / 4) (1 / 2) c q = fcEntrantProfit (3 / 4) (1 / 2) c (1 / 4) →
        q = 1 / 4) ∧
    (∀ c : ℝ, 1 / 4 ≤ c → ∀ q, fcEntrantProfit (3 / 4) (1 / 2) c q ≤ 0) ∧
    fcProb (fun c => c < 1 / 4) = fcProb (fun c => c ≤ 1 / 4) ∧
    fcUnifExp (fun c => 1 - fcBuyerPay (3 / 4) (1 / 2) c + fcIncProfit (3 / 4) (1 / 2) c) =
      1 - fcIntegratedCost (1 / 4) ∧
    1 - fcIntegratedCost (1 / 4) = 9 / 16 := by
  have ht : (3 / 4 : ℝ) - 1 / 2 = 1 / 4 := by norm_num
  have hlow := fun c => (fc_entrant_best (3 / 4) (1 / 2) c).1
  have hhigh := fun c => (fc_entrant_best (3 / 4) (1 / 2) c).2.1
  refine ⟨fun q => ⟨fun h => by linarith, fun h => by linarith⟩, fun c hc => ?_,
    fun c hc => ?_, ?_, ?_, ?_⟩
  · have := (hlow c) (by rw [ht]; exact hc)
    rw [ht] at this; exact this
  · exact (hhigh c) (by rw [ht]; exact hc)
  · rw [(fc_prob (1 / 4)).1, (fc_prob (1 / 4)).2.1]
  · rw [fc_pair_exp, ht]
  · rw [(claim_4_6_2_a).2.1]; norm_num

/-! ## No contract: Bertrand competition or monopoly -/

/-- The entrant's profit in post-entry price competition for the unit-demand buyer: it sells
iff its price is at most the incumbent's (ties to the low-cost entrant) and at most the
valuation `1` (Tirole, §4.6.2.2, p. 197). -/
noncomputable def fcBertEntrant (c pE pI : ℝ) : ℝ := if pE ≤ pI ∧ pE ≤ 1 then pE - c else 0

/-- The incumbent's profit (cost `1/2`) in post-entry price competition. -/
noncomputable def fcBertIncumbent (pE pI : ℝ) : ℝ := if pI < pE ∧ pI ≤ 1 then pI - 1 / 2 else 0

/-- Pure-strategy Nash equilibrium `(pE, pI)` of the post-entry price game. -/
def IsFCBertrandNash (c pE pI : ℝ) : Prop :=
  (∀ q, fcBertEntrant c q pI ≤ fcBertEntrant c pE pI) ∧
    ∀ q, fcBertIncumbent pE q ≤ fcBertIncumbent pE pI

/-- The incumbent's profit as a monopolist (no entry): the buyer buys iff `p ≤ 1`. -/
noncomputable def fcMonopolyProfit (p : ℝ) : ℝ := if p ≤ 1 then p - 1 / 2 else 0

/-- The price paid by a buyer who signs no contract: Bertrand price `1/2` if `c < 1/2`,
otherwise the monopoly price `1` (Tirole, §4.6.2.2, p. 197). -/
noncomputable def fcNoContractPrice (c : ℝ) : ℝ := if c < 1 / 2 then 1 / 2 else 1

/-- **Claim** (Tirole, §4.6.2.2, p. 197). Without a contract: if `c < 1/2` the entrant enters
and Bertrand competition drives the price to `1/2` (`(1/2, 1/2)` is an equilibrium, and in every
equilibrium in which the incumbent does not price below cost the entrant sells at `1/2`); if
`c ≥ 1/2` the incumbent charges the monopoly price `1` (unique maximiser); the expected price
is `Prob(c < ½)·½ + Prob(c ≥ ½)·1 = 3/4`. -/
theorem claim_4_6_2_d :
    (∀ c : ℝ, c < 1 / 2 → IsFCBertrandNash c (1 / 2) (1 / 2) ∧
      ∀ pE pI, IsFCBertrandNash c pE pI → 1 / 2 ≤ pI →
        pE = 1 / 2 ∧ pE ≤ pI ∧ pE ≤ 1) ∧
    (∀ p : ℝ, fcMonopolyProfit p ≤ fcMonopolyProfit 1 ∧
      (fcMonopolyProfit p = fcMonopolyProfit 1 → p = 1)) ∧
    fcUnifExp fcNoContractPrice =
      fcProb (fun c => c < 1 / 2) * (1 / 2) + fcProb (fun c => 1 / 2 ≤ c) * 1 ∧
    fcUnifExp fcNoContractPrice = 3 / 4 := by
  have hF : fcCdf (1 / 2) = 1 / 2 := fcCdf_of_mem (by norm_num) (by norm_num)
  have hE : fcUnifExp fcNoContractPrice = 3 / 4 := by
    unfold fcNoContractPrice
    rw [fc_exp_ite (t := 1 / 2) (1 / 2) 1 (fun _ h => h) (fun _ h => not_lt.mpr h.le), hF]
    norm_num
  refine ⟨fun c hc => ⟨⟨fun q => ?_, fun q => ?_⟩, fun pE pI hN hpI => ?_⟩,
    fun p => ⟨?_, fun hp => ?_⟩, ?_, hE⟩
  · unfold fcBertEntrant
    simp only [le_refl, true_and, show (1 / 2 : ℝ) ≤ 1 by norm_num, ↓reduceIte]
    split_ifs with h
    · linarith [h.1]
    · linarith
  · unfold fcBertIncumbent
    simp only [lt_self_iff_false, false_and, ↓reduceIte]
    split_ifs with h
    · linarith [h.1]
    · linarith
  · obtain ⟨hNE, hNI⟩ := hN
    set m := min pI 1 with hm
    have hm1 : m ≤ pI := min_le_left _ _
    have hm2 : m ≤ 1 := min_le_right _ _
    have hm3 : 1 / 2 ≤ m := le_min hpI (by norm_num)
    have hdev := hNE m
    have hdevv : fcBertEntrant c m pI = m - c := by
      unfold fcBertEntrant; simp only [hm1, hm2, and_self, ↓reduceIte]
    rw [hdevv] at hdev
    unfold fcBertEntrant at hdev
    split_ifs at hdev with hs
    swap
    · linarith
    have hpE : pE = m := le_antisymm (le_min hs.1 hs.2) (by linarith)
    refine ⟨le_antisymm ?_ (by linarith), hs.1, hs.2⟩
    by_contra hgt'
    have hgt : 1 / 2 < pE := not_le.mp hgt'
    have hdevI := hNI ((1 / 2 + pE) / 2)
    unfold fcBertIncumbent at hdevI
    simp only [show ¬ (pI < pE) from not_lt.mpr hs.1, false_and, ↓reduceIte,
      show (1 / 2 + pE) / 2 < pE by linarith, show (1 / 2 + pE) / 2 ≤ 1 by linarith [hs.2],
      and_self] at hdevI
    linarith
  · unfold fcMonopolyProfit; norm_num; split_ifs <;> linarith
  · unfold fcMonopolyProfit at hp; norm_num at hp; split_ifs at hp <;> linarith
  · have hfun : (fun c : ℝ => if 1 / 2 ≤ c then (1 : ℝ) else 0) =
        fun c => if c < 1 / 2 then 0 else 1 := by
      funext c
      by_cases h : c < 1 / 2
      · simp only [h, not_le.mpr h, ↓reduceIte]
      · simp only [h, not_lt.mp h, ↓reduceIte]
    unfold fcProb
    rw [hfun, fc_exp_ite (t := 1 / 2) 1 0 (fun _ h => h) (fun _ h => not_lt.mpr h.le),
      fc_exp_ite (t := 1 / 2) 0 1 (fun _ h => h) (fun _ h => not_lt.mpr h.le), hF, hE]
    norm_num

/-- **Claim** (Tirole, §4.6.2.2, p. 197). Accepting the contract `(3/4, 1/2)` the buyer pays
`3/4` whatever `c` once the penalty for breach is included (`1/4 + 1/2` on entry, `3/4`
otherwise), exactly his expected payment `3/4` without the contract: he (weakly) accepts the
exclusionary contract. -/
theorem claim_4_6_2_e :
    (∀ c : ℝ, c < 1 / 4 → fcBuyerPay (3 / 4) (1 / 2) c = 1 / 4 + 1 / 2) ∧
    (∀ c : ℝ, fcBuyerPay (3 / 4) (1 / 2) c = 3 / 4) ∧
    fcUnifExp (fcBuyerPay (3 / 4) (1 / 2)) = fcUnifExp fcNoContractPrice ∧
    1 - fcUnifExp fcNoContractPrice ≤ 1 - fcUnifExp (fcBuyerPay (3 / 4) (1 / 2)) := by
  have hc : ∀ c : ℝ, fcBuyerPay (3 / 4) (1 / 2) c = 3 / 4 := fun c => fcBuyerPay_eq _ _ c
  have hexp : fcUnifExp (fcBuyerPay (3 / 4) (1 / 2)) = 3 / 4 := by
    unfold fcUnifExp; simp only [hc, intervalIntegral.integral_const, smul_eq_mul]; norm_num
  refine ⟨fun c h => ?_, hc, ?_, ?_⟩
  · unfold fcBuyerPay; simp only [show c < (3 : ℝ) / 4 - 1 / 2 by linarith, ↓reduceIte]; norm_num
  · rw [hexp, claim_4_6_2_d.2.2.2]
  · rw [hexp, claim_4_6_2_d.2.2.2]

/-- **Footnote 60** (Tirole, p. 197). Even with all the bargaining power vis-à-vis the buyer,
the incumbent cannot obtain the integrated structure's whole profit `9/16`: under `(3/4, 1/2)`
his expected profit is only `5/16 = 9/16 − 1/4`, because the buyer can get `1/4` by rejecting
(the entrant gets `1/32`); and no contract the buyer accepts gives the incumbent more. -/
theorem footnote_4_60 :
    1 - fcIntegratedCost (1 / 4) = 9 / 16 ∧
    1 - fcUnifExp fcNoContractPrice = 1 / 4 ∧
    fcUnifExp (fcIncProfit (3 / 4) (1 / 2)) = 5 / 16 ∧
    fcUnifExp (fcIncProfit (3 / 4) (1 / 2)) =
      (1 - fcIntegratedCost (1 / 4)) - (1 - fcUnifExp fcNoContractPrice) ∧
    fcUnifExp (fcEntProfit (3 / 4) (1 / 2)) = 1 / 32 ∧
    ∀ P d : ℝ, 1 - fcUnifExp fcNoContractPrice ≤ 1 - P →
      fcUnifExp (fcIncProfit P d) ≤ 5 / 16 := by
  have h9 : 1 - fcIntegratedCost (1 / 4) = 9 / 16 := claim_4_6_2_c.2.2.2.2.2
  have h3 := claim_4_6_2_d.2.2.2
  have h5 : fcUnifExp (fcIncProfit (3 / 4) (1 / 2)) = 5 / 16 := by
    rw [fc_inc_exp, fcCdf_of_mem (by norm_num) (by norm_num)]; norm_num
  refine ⟨h9, by rw [h3]; norm_num, h5, by rw [h5, h9, h3]; norm_num, ?_, fun P d hP => ?_⟩
  · unfold fcEntProfit
    rw [show (3 / 4 : ℝ) - 1 / 2 = 1 / 4 by norm_num,
      fc_unifExp_split (f := fun c => 1 / 4 - c) (g := fun _ => 0) (by norm_num)
        (by norm_num) (continuous_const.sub continuous_id) continuous_const (fun _ h => h)
        (fun _ h => not_lt.mpr h.le),
      intervalIntegral.integral_sub intervalIntegrable_const
        (continuous_id'.intervalIntegrable (0 : ℝ) (1 / 4))]
    simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  · rw [h3] at hP
    have hpair := fc_pair_exp P d
    have hmin := (claim_4_6_2_a.2.2 (P - d)).1
    have hsplit : fcUnifExp (fun c => 1 - fcBuyerPay P d c + fcIncProfit P d c) =
        (1 - P) + fcUnifExp (fcIncProfit P d) := by
      rw [fc_inc_exp, fc_pair_exp, fcIntegratedCost_cdf]; ring
    linarith

/-- **Claim** (Tirole, §4.6.2.2, p. 197). The contract creates an inefficiently low probability
of entry: `Prob(c < 1/4) = 1/4` against the efficient `Prob(c < 1/2) = 1/2` (the threshold
`1/2` uniquely minimises social production cost among thresholds in `[0, 1]`, and `1/4` costs
strictly more): too much foreclosure. Yet it is the private optimum of the incumbent-buyer
pair: for EVERY contract `(P, d)` their expected joint payoff is at most `9/16`, with equality
iff the entry threshold `P − d` is `1/4`; and the incumbent's best contract among those the
buyer accepts is uniquely `(3/4, 1/2)`, giving `5/16`. -/
theorem claim_4_6_2_f :
    fcProb (fun c => c < 1 / 4) = 1 / 4 ∧ fcProb (fun c => c < 1 / 2) = 1 / 2 ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → fcSocialCost (1 / 2) ≤ fcSocialCost t ∧
      (fcSocialCost t = fcSocialCost (1 / 2) → t = 1 / 2)) ∧
    fcSocialCost (1 / 2) < fcSocialCost (1 / 4) ∧
    (∀ P d : ℝ,
      fcUnifExp (fun c => 1 - fcBuyerPay P d c + fcIncProfit P d c) ≤
        fcUnifExp (fun c => 1 - fcBuyerPay (3 / 4) (1 / 2) c + fcIncProfit (3 / 4) (1 / 2) c) ∧
      (fcUnifExp (fun c => 1 - fcBuyerPay P d c + fcIncProfit P d c) =
        fcUnifExp (fun c => 1 - fcBuyerPay (3 / 4) (1 / 2) c + fcIncProfit (3 / 4) (1 / 2) c)
        ↔ P - d = 1 / 4)) ∧
    ∀ P d : ℝ, 1 - fcUnifExp fcNoContractPrice ≤ 1 - P →
      fcUnifExp (fcIncProfit P d) ≤ fcUnifExp (fcIncProfit (3 / 4) (1 / 2)) ∧
      (fcUnifExp (fcIncProfit P d) = fcUnifExp (fcIncProfit (3 / 4) (1 / 2)) →
        P = 3 / 4 ∧ d = 1 / 2) := by
  have ht : (3 / 4 : ℝ) - 1 / 2 = 1 / 4 := by norm_num
  have hpair34 : fcUnifExp (fun c => 1 - fcBuyerPay (3 / 4) (1 / 2) c +
      fcIncProfit (3 / 4) (1 / 2) c) = 1 - fcIntegratedCost (1 / 4) := by
    rw [fc_pair_exp, ht]
  have hA := claim_4_6_2_a
  obtain ⟨-, -, h5, -, -, hbound⟩ := footnote_4_60
  have h3 := claim_4_6_2_d.2.2.2
  refine ⟨?_, ?_, fun t h0 h1 => ⟨?_, fun h => ?_⟩, ?_, fun P d => ⟨?_, ⟨fun h => ?_, fun h => ?_⟩⟩,
    fun P d hP => ⟨by rw [h5]; exact hbound P d hP, fun h => ?_⟩⟩
  · rw [(fc_prob _).2.1, fcCdf_of_mem (by norm_num) (by norm_num)]
  · rw [(fc_prob _).2.1, fcCdf_of_mem (by norm_num) (by norm_num)]
  · rw [fcSocialCost_eq h0 h1, fcSocialCost_eq (by norm_num) (by norm_num)]
    nlinarith [sq_nonneg (t - 1 / 2)]
  · rw [fcSocialCost_eq h0 h1, fcSocialCost_eq (by norm_num) (by norm_num)] at h
    nlinarith [sq_nonneg (t - 1 / 2)]
  · rw [fcSocialCost_eq (by norm_num) (by norm_num),
      fcSocialCost_eq (by norm_num) (by norm_num)]
    norm_num
  · rw [fc_pair_exp, hpair34]; linarith [(hA.2.2 (P - d)).1]
  · rw [fc_pair_exp, hpair34] at h
    exact (hA.2.2 (P - d)).2 (by linarith)
  · rw [fc_pair_exp, hpair34, h]
  · rw [h5] at h
    rw [h3] at hP
    have hpair := fc_pair_exp P d
    have hmin := (hA.2.2 (P - d)).1
    have hsplit : fcUnifExp (fun c => 1 - fcBuyerPay P d c + fcIncProfit P d c) =
        (1 - P) + fcUnifExp (fcIncProfit P d) := by
      rw [fc_inc_exp, fc_pair_exp, fcIntegratedCost_cdf]; ring
    have h14 : fcIntegratedCost (1 / 4) = 7 / 16 := hA.2.1
    have hP34 : P = 3 / 4 := by linarith
    have hcost : fcIntegratedCost (P - d) = fcIntegratedCost (1 / 4) := by linarith
    have hpd := (hA.2.2 (P - d)).2 hcost
    exact ⟨hP34, by linarith⟩

/-- **Claim** (Tirole, §4.6.2.2, p. 197), precise small version of the many-buyers remark: if
the entrant's fixed cost `F` exceeds `1`, supplying a single uncommitted buyer is never
profitable (any price the buyer pays is at most his valuation `1`), so that buyer has no threat
to turn to the entrant and the incumbent obtains the natural-monopoly price `1`. -/
theorem claim_4_6_2_g {F : ℝ} (hF : 1 < F) :
    (∀ c q : ℝ, 0 ≤ c → q ≤ 1 → q - c - F < 0) ∧
    ∀ p : ℝ, fcMonopolyProfit p ≤ fcMonopolyProfit 1 ∧
      (fcMonopolyProfit p = fcMonopolyProfit 1 → p = 1) :=
  ⟨fun _ _ hc hq => by linarith, claim_4_6_2_d.2.1⟩

end TIO.VerticalControl
