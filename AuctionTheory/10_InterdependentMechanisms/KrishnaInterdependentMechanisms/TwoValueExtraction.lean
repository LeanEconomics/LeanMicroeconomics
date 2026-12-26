/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentMechanisms.TwoValueEnvironment

/-!
# What full extraction costs with two values

Krishna, *Auction Theory*, p. 153 and Problems 10.3 and 10.4.

* `problem_10_3`: the Crémer-McLean mechanism for `q = 2/5`. The additional payments are `18` if the
  other buyer reports `10` and `-12` if he reports `20`; the revenue is `18`.
* `problem_10_3_exPost_loss`: both buyers lose when both values are `10`.
* `claim_10_large_payments`: whatever the mechanism, full extraction requires that some buyer's
  payoff varies by at least `5 (1 - q) / |1 - 2 q|` with the value of the other.
  `claim_10_unbounded_payments`: payoffs become arbitrarily large, in absolute value, as the values
  become almost independent.
* `problem_10_4`: no mechanism with nonnegative payoffs at all realizations extracts all surplus.
-/

namespace Krishna.InterdependentMechanisms

open Krishna.Foundations Krishna.MechanismDesign

variable {q : ℝ} {h0 : 0 ≤ q} {h1 : q ≤ 1}

/-- The two additional payments of Problem 10.3: `18` against the report `10`, and `-12` against the
report `20`. -/
noncomputable def problemPayments (i : Fin 2) (y : OthersSignals TwoTypes i) : ℝ :=
  if ∀ j, y j = 0 then 18 else -12

/-- **Problem 10.3** (Krishna, p. 154). For `q = 2/5` the Crémer-McLean mechanism adds to the
generalized VCG mechanism the payments `c_i(10) = 18` and `c_i(20) = -12`. Truth-telling is an ex
post equilibrium, the allocation is efficient, all expected payoffs are zero, and the expected
revenue is `18`. No other payments `c_i(x_{-i})` make all expected payoffs zero. -/
theorem problem_10_3 (h0 : 0 ≤ (2 / 5 : ℝ)) (h1 : (2 / 5 : ℝ) ≤ 1) :
    IsExPostEq (withLottery twoValueVCG problemPayments) twoValues (truthful TwoTypes) ∧
      EfficientRule twoValues (withLottery twoValueVCG problemPayments).alloc ∧
      (∀ i s, interimPayoff (sameLaw (2 / 5) h0 h1) (withLottery twoValueVCG problemPayments)
        twoValues (truthful TwoTypes) i s s = 0) ∧
      revenue (sameLaw (2 / 5) h0 h1) (withLottery twoValueVCG problemPayments)
        (truthful TwoTypes) = 18 ∧
      ∀ c : ∀ i, OthersSignals TwoTypes i → ℝ,
        (∀ i s, interimPayoff (sameLaw (2 / 5) h0 h1) (withLottery twoValueVCG c) twoValues
          (truthful TwoTypes) i s s = 0) →
        ∀ i, c i (fun _ => (0 : Fin 2)) = 18 ∧ c i (fun _ => (1 : Fin 2)) = -12 := by
  have hz : ∀ i s, interimPayoff (sameLaw (2 / 5) h0 h1) (withLottery twoValueVCG problemPayments)
      twoValues (truthful TwoTypes) i s s = 0 := by
    refine (cremer_mcLean_payments (by norm_num) _).2 fun i => ⟨?_, ?_⟩
    · rw [problemPayments, ite_eq_left fun _ => rfl]
      norm_num
    · rw [problemPayments, ite_eq_right fun h =>
        one_ne_zero (h ⟨1 - i, by omega⟩ : (1 : Fin 2) = 0)]
      norm_num
  refine ⟨withLottery_exPost problem_10_1_exPost.1 _, problem_10_1_exPost.2, hz, ?_,
    fun c hc i => ?_⟩
  · rw [revenue_eq_surplus problem_10_1_exPost.2 hz, sameLaw_surplus]
    norm_num
  · have h := (cremer_mcLean_payments (by norm_num) c).1 hc i
    norm_num at h
    exact h

/-- **The Crémer-McLean mechanism is not individually rational ex post** (Krishna, p. 153): when
both values are `10`, each buyer has the payoff `-18`. -/
theorem problem_10_3_exPost_loss (i : Fin 2) :
    outcomePayoff (withLottery twoValueVCG problemPayments) twoValues i (profileOf i 0 0)
      (profileOf i 0 0) = -18 := by
  have h2 : (fun j : {j // j ≠ i} => profileOf i 0 0 j) = fun _ => (0 : Fin 2) :=
    funext fun j => ite_eq_right j.2
  have h3 : (withLottery twoValueVCG problemPayments).pay (profileOf i 0 0) i =
      twoValueVCG.pay (profileOf i 0 0) i + 18 := by
    change _ + problemPayments i _ = _
    rw [h2, problemPayments, ite_eq_left fun _ => rfl]
  have h4 := twoValueVCG_payoff i 0 0
  rw [outcomePayoff] at h4
  rw [outcomePayoff, h3]
  simp only [withLottery]
  norm_num at h4
  linarith

/-- **Full extraction and the payoffs of the low type.** Let a mechanism with feasible allocations
have a Bayesian-Nash equilibrium in which no expected payoff is negative and the revenue is the
expected highest value. Then for some buyer `i` the payoffs `g_i(t)` with the value `10`, when the
other buyer has the value `t`, satisfy `5 (1 - q) ≤ (1 - 2 q) (g_i(20) - g_i(10))`, and
`q g_i(10) + (1 - q) g_i(20) = 0`. -/
theorem extraction_low_type (hq0 : 0 < q) (hq1 : q < 1) {B : Fin 2 → Type*} {Γ : Mechanism B}
    {β : ∀ i, Fin 2 → B i} (hf : ∀ b, Γ.alloc b ∈ saleAlloc (Fin 2))
    (h : IsBayesEq (sameLaw q h0 h1) Γ twoValues β)
    (hir : ∀ i s, 0 ≤ interimPayoff (sameLaw q h0 h1) Γ twoValues β i s (β i s))
    (hrev : revenue (sameLaw q h0 h1) Γ β = surplus (sameLaw q h0 h1) twoValues) :
    ∃ i, 5 * (1 - q) ≤ (1 - 2 * q) *
        (outcomePayoff Γ twoValues i (playAt β (profileOf i 0 1)) (profileOf i 0 1) -
          outcomePayoff Γ twoValues i (playAt β (profileOf i 0 0)) (profileOf i 0 0)) ∧
      q * outcomePayoff Γ twoValues i (playAt β (profileOf i 0 0)) (profileOf i 0 0) +
        (1 - q) * outcomePayoff Γ twoValues i (playAt β (profileOf i 0 1)) (profileOf i 0 1) =
          0 := by
  obtain ⟨hz, he⟩ := extraction_consequences twoValues_nonneg hf hir hrev
  have hp : ∀ i s t, 0 < (sameLaw q h0 h1).p (profileOf i s t) := by
    intro i s t
    rw [sameLaw_profileOf]
    split_ifs <;> linarith
  -- a buyer with `10` whose rival has `20` gets nothing
  have ha1 : ∀ i, Γ.alloc (playAt β (profileOf i 0 1)) i = 0 := by
    intro i
    have h2 := he _ (hp i 0 1)
    have h3 := hf (playAt β (profileOf i 0 1))
    have h4 := h3.1
    have h5 := h3.2
    rw [iSup_twoValues, Fin.sum_univ_two] at h2
    rw [Fin.sum_univ_two] at h5
    have h01 : i = 0 ∨ i = 1 := by omega
    rcases h01 with rfl | rfl
    · have e0 : profileOf 0 0 1 0 = 0 := rfl
      have e1 : profileOf 0 0 1 1 = 1 := rfl
      simp only [twoValues, e0, e1, tenTwenty, ↓reduceIte, one_ne_zero] at h2
      norm_num at h2
      linarith [h4 0]
    · have e0 : profileOf 1 0 1 0 = 1 := rfl
      have e1 : profileOf 1 0 1 1 = 0 := rfl
      simp only [twoValues, e0, e1, tenTwenty, ↓reduceIte, one_ne_zero] at h2
      norm_num at h2
      linarith [h4 1]
  -- if both have `10`, somebody gets the object
  have ha0 : Γ.alloc (playAt β (profileOf 0 0 0)) 0 +
      Γ.alloc (playAt β (profileOf 1 0 0)) 1 = 1 := by
    have e : profileOf 1 0 0 = profileOf 0 0 0 := by decide
    have h2 := he _ (hp 0 0 0)
    have e0 : profileOf 0 0 0 0 = 0 := rfl
    have e1 : profileOf 0 0 0 1 = 0 := rfl
    rw [iSup_twoValues, Fin.sum_univ_two] at h2
    simp only [twoValues, e0, e1, tenTwenty, ↓reduceIte, max_self] at h2
    rw [e]
    linarith
  -- the zero expected payoff of `10`, and the incentive of `20` to report `10`
  have hzero : ∀ i, q * outcomePayoff Γ twoValues i (playAt β (profileOf i 0 0)) (profileOf i 0 0) +
      (1 - q) * outcomePayoff Γ twoValues i (playAt β (profileOf i 0 1)) (profileOf i 0 1) = 0 := by
    intro i
    have h2 := hz i 0 (by rw [sameLaw_marginal]; norm_num)
    rw [interimPayoff_self, sameLaw_belief_sum i 0 fun x =>
      outcomePayoff Γ twoValues i (playAt β x) x] at h2
    simpa only [Fin.sum_univ_two, ↓reduceIte, zero_ne_one] using h2
  have hdev : ∀ i, (1 - q) * (outcomePayoff Γ twoValues i (playAt β (profileOf i 0 0))
        (profileOf i 0 0) + 10 * Γ.alloc (playAt β (profileOf i 0 0)) i) +
      q * outcomePayoff Γ twoValues i (playAt β (profileOf i 0 1)) (profileOf i 0 1) ≤ 0 := by
    intro i
    have h2 := h i 1 (β i 0)
    rw [hz i 1 (by rw [sameLaw_marginal]; norm_num), sameLaw_interim] at h2
    have h3 : ∀ t, outcomePayoff Γ twoValues i
        (Function.update (playAt β (profileOf i 1 t)) i (β i 0)) (profileOf i 1 t) =
        outcomePayoff Γ twoValues i (playAt β (profileOf i 0 t)) (profileOf i 0 t) +
          10 * Γ.alloc (playAt β (profileOf i 0 t)) i := by
      intro t
      rw [← playAt_update_signal, update_profileOf, outcomePayoff, outcomePayoff,
        twoValues_profileOf, twoValues_profileOf, ite_eq_left rfl, ite_eq_left rfl, tenTwenty,
        tenTwenty, ite_eq_left rfl, ite_eq_right one_ne_zero]
      ring
    simp only [h3, Fin.sum_univ_two, ↓reduceIte, one_ne_zero, ha1, mul_zero, add_zero] at h2
    exact h2
  have key : ∀ i, 10 * (1 - q) * Γ.alloc (playAt β (profileOf i 0 0)) i ≤ (1 - 2 * q) *
      (outcomePayoff Γ twoValues i (playAt β (profileOf i 0 1)) (profileOf i 0 1) -
        outcomePayoff Γ twoValues i (playAt β (profileOf i 0 0)) (profileOf i 0 0)) := by
    intro i
    linarith [hzero i, hdev i]
  by_cases hhalf : 1 / 2 ≤ Γ.alloc (playAt β (profileOf 0 0 0)) 0
  · refine ⟨0, le_trans ?_ (key 0), hzero 0⟩
    nlinarith
  · refine ⟨1, le_trans ?_ (key 1), hzero 1⟩
    have : 1 / 2 ≤ Γ.alloc (playAt β (profileOf 1 0 0)) 1 := by linarith
    nlinarith

/-- **Almost independent values make the payments large** (Krishna, p. 153). In every mechanism that
extracts all surplus, some buyer with the value `10` has payoffs against the other's values `10` and
`20` that differ by at least `5 (1 - q) / |1 - 2 q|`. In particular, extraction is impossible if
`q = 1/2`. -/
theorem claim_10_large_payments (hq0 : 0 < q) (hq1 : q < 1) {B : Fin 2 → Type*} {Γ : Mechanism B}
    {β : ∀ i, Fin 2 → B i} (hf : ∀ b, Γ.alloc b ∈ saleAlloc (Fin 2))
    (h : IsBayesEq (sameLaw q h0 h1) Γ twoValues β)
    (hir : ∀ i s, 0 ≤ interimPayoff (sameLaw q h0 h1) Γ twoValues β i s (β i s))
    (hrev : revenue (sameLaw q h0 h1) Γ β = surplus (sameLaw q h0 h1) twoValues) :
    q ≠ 1 / 2 ∧ ∃ i, 5 * (1 - q) / |1 - 2 * q| ≤
      |outcomePayoff Γ twoValues i (playAt β (profileOf i 0 1)) (profileOf i 0 1) -
        outcomePayoff Γ twoValues i (playAt β (profileOf i 0 0)) (profileOf i 0 0)| := by
  obtain ⟨i, hi, -⟩ := extraction_low_type hq0 hq1 hf h hir hrev
  have hq : q ≠ 1 / 2 := by
    intro hq
    rw [hq] at hi
    norm_num at hi
  refine ⟨hq, i, ?_⟩
  have hd : 0 < |1 - 2 * q| := abs_pos.2 fun h => hq (by linarith)
  rw [div_le_iff₀ hd, ← abs_mul]
  refine hi.trans (le_trans (le_of_eq ?_) (le_abs_self _))
  ring

/-- **The payments grow without bound** (Krishna, p. 153: the necessary payments "may be very
large"). For every `C` there is `δ > 0` such that, if `q` is within `δ` of `1/2`, every mechanism
that extracts all surplus gives some buyer, at some pair of values, a payoff above `C` or below
`-C`. -/
theorem claim_10_unbounded_payments (C : ℝ) : ∃ δ > 0, ∀ (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1),
    |q - 1 / 2| < δ → ∀ (B : Fin 2 → Type*) (Γ : Mechanism B) (β : ∀ i, Fin 2 → B i),
      (∀ b, Γ.alloc b ∈ saleAlloc (Fin 2)) → IsBayesEq (sameLaw q h0 h1) Γ twoValues β →
      (∀ i s, 0 ≤ interimPayoff (sameLaw q h0 h1) Γ twoValues β i s (β i s)) →
      revenue (sameLaw q h0 h1) Γ β = surplus (sameLaw q h0 h1) twoValues →
      ∃ i x, C < |outcomePayoff Γ twoValues i (playAt β x) x| := by
  have hC : 0 < |C| + 1 := by positivity
  refine ⟨min (1 / 4) (1 / (4 * (|C| + 1))), by positivity, ?_⟩
  intro q h0 h1 hq B Γ β hf h hir hrev
  have hq4 := abs_lt.1 (hq.trans_le (min_le_left _ _))
  obtain ⟨hne, i, hi⟩ := claim_10_large_payments (by linarith) (by linarith) hf h hir hrev
  have hd : 0 < |1 - 2 * q| := abs_pos.2 fun h => hne (by linarith)
  have hd2 : |1 - 2 * q| = 2 * |q - 1 / 2| := by
    rw [show 1 - 2 * q = -(2 * (q - 1 / 2)) by ring, abs_neg, abs_mul, abs_two]
  have h3 : |1 - 2 * q| * (2 * (|C| + 1)) < 1 := by
    have h4 := hq.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h4
    rw [hd2]
    linarith
  rw [div_le_iff₀ hd] at hi
  set a := outcomePayoff Γ twoValues i (playAt β (profileOf i 0 1)) (profileOf i 0 1) with ha
  set b := outcomePayoff Γ twoValues i (playAt β (profileOf i 0 0)) (profileOf i 0 0) with hb
  have h5 : 2 * (|C| + 1) < |a - b| := by
    by_contra hc
    have := mul_le_mul_of_nonneg_right (not_lt.1 hc) hd.le
    linarith
  have h6 := abs_sub a b
  by_cases h7 : C < |a|
  · exact ⟨i, _, h7⟩
  · refine ⟨i, _, (?_ : C < |b|)⟩
    linarith [le_abs_self C]

/-- **Problem 10.4** (Krishna, p. 154): no. For `q = 2/5`, take any mechanism with feasible
allocations, with any messages, and a Bayesian-Nash equilibrium of it in which every buyer has a
nonnegative payoff at every realization of the values. Its expected revenue is less than `18`, the
expected highest value. So no incentive compatible mechanism of this kind extracts all surplus. -/
theorem problem_10_4 (h0 : 0 ≤ (2 / 5 : ℝ)) (h1 : (2 / 5 : ℝ) ≤ 1) {B : Fin 2 → Type*}
    {Γ : Mechanism B} {β : ∀ i, Fin 2 → B i} (hf : ∀ b, Γ.alloc b ∈ saleAlloc (Fin 2))
    (h : IsBayesEq (sameLaw (2 / 5) h0 h1) Γ twoValues β)
    (hpos : ∀ i x, 0 ≤ outcomePayoff Γ twoValues i (playAt β x) x) :
    revenue (sameLaw (2 / 5) h0 h1) Γ β < 18 := by
  have hir : ∀ i s, 0 ≤ interimPayoff (sameLaw (2 / 5) h0 h1) Γ twoValues β i s (β i s) := by
    intro i s
    rw [interimPayoff_self]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (SignalLaw.beliefs_nonneg i s y) (hpos i _)
  have hsur : surplus (sameLaw (2 / 5) h0 h1) twoValues = 18 := by
    rw [sameLaw_surplus]; norm_num
  refine lt_of_le_of_ne (hsur ▸ revenue_le_surplus twoValues_nonneg hf hir) fun he => ?_
  obtain ⟨i, h2, h3⟩ := extraction_low_type (by norm_num) (by norm_num) hf h hir
    (he.trans hsur.symm)
  have h4 := hpos i (profileOf i 0 0)
  have h5 := hpos i (profileOf i 0 1)
  norm_num at h2 h3
  linarith

end Krishna.InterdependentMechanisms
