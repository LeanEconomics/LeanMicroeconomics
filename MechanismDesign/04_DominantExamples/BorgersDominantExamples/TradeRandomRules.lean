/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDominantExamples.TradeFixedPrice

/-!
# Random trading rules with an exactly balanced budget

An extension of Börgers, *An Introduction to the Theory of Mechanism Design*, Proposition 4.12
(p. 93), to random trading rules; the book considers deterministic rules only. This module contains
the structure of the trading rule, the next one, `TradeRandomPrices`, the characterisation.

Let a mechanism with a random rule `q` be dominant strategy incentive-compatible, ex post
individually rational and ex post exactly budget balanced (`IsBalancedTrade`).

* There is no trade and no transfer if `θ_B < θ_S` (`IsBalancedTrade.no_trade`).
* `claim_4_4_random_additive`: for `s ≤ s' < b ≤ b'` the rule satisfies
  `q(s, b') - q(s, b) = q(s', b') - q(s', b)`: the additional probability of trade with a higher
  type of the buyer does not depend on the type of the seller. No regularity of `q` is assumed.
* `IsBalancedTrade.disjoint_le`: for `x < s` the probabilities `q(lo_S, x)` and `q(s, b)` add up to
  at most `q(lo_S, b)`, as for probabilities of disjoint sets of prices.
-/

namespace Borgers.DominantExamples

open MeasureTheory
open Borgers.BayesianExamples (TradeMechanism tradePostedPrice)

variable {lo hi : Fin 2 → ℝ} {M : TradeMechanism}

/-- The mechanisms of Section 4.4.4 with random trading rules: dominant strategy
incentive-compatible, ex post individually rational and ex post exactly budget balanced. -/
structure IsBalancedTrade (lo hi : Fin 2 → ℝ) (M : TradeMechanism) : Prop where
  random : IsRandomTrade lo hi M
  dsic : IsDSIC lo hi M.toDirect
  rational : IsExPostIR lo hi M.toDirect
  balanced : IsExactlyBalanced lo hi M.toDirect fun _ => 0

/-- Instances of `IsBalancedTrade`: the posted prices, for all intervals of types. -/
theorem tradePostedPrice_isBalancedTrade (lo hi : Fin 2 → ℝ) (p : ℝ) :
    IsBalancedTrade lo hi (tradePostedPrice p) := by
  obtain ⟨h1, -, -, h2, h3, h4⟩ := tradePostedPrice_fixedPrice lo hi p
  exact ⟨h1.isRandomTrade, h2, h3, h4⟩

/-- A function on `[a, c]` that is constant on short intervals is constant. -/
theorem eq_of_locally_constant {f : ℝ → ℝ} {a c ε : ℝ} (hac : a ≤ c) (hε : 0 < ε)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ c → y - x ≤ ε → f x = f y) : f a = f c := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((c - a) / ε)
  have hn0 : (0 : ℝ) < n := (div_nonneg (sub_nonneg.2 hac) hε.le).trans_lt hn
  have hstep : 0 ≤ (c - a) / n := div_nonneg (sub_nonneg.2 hac) hn0.le
  have hle : (c - a) / n ≤ ε := by
    rw [div_le_iff₀ hn0]
    rw [div_lt_iff₀ hε] at hn
    linarith
  have hmul : (n : ℝ) * ((c - a) / n) = c - a := mul_div_cancel₀ _ hn0.ne'
  have key : ∀ k : ℕ, k ≤ n → f a = f (a + k * ((c - a) / n)) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [ih (Nat.le_of_succ_le hk)]
      have h1 : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
      have h2 := mul_le_mul_of_nonneg_right h1 hstep
      have h3 : (0 : ℝ) ≤ k * ((c - a) / n) := mul_nonneg k.cast_nonneg hstep
      push_cast at h2 ⊢
      refine h _ _ (by linarith) (by linarith) (by linarith) (by linarith)
  have := key n le_rfl
  rwa [hmul, add_sub_cancel] at this

namespace IsBalancedTrade

variable (h : IsBalancedTrade lo hi M)
include h

theorem bounds {s b : ℝ} (hs : s ∈ Set.Icc (lo 0) (hi 0)) (hb : b ∈ Set.Icc (lo 1) (hi 1)) :
    M.tB ![s, b] = M.tS ![s, b] ∧ s * M.q ![s, b] ≤ M.tS ![s, b] ∧
      M.tS ![s, b] ≤ b * M.q ![s, b] ∧ 0 ≤ M.q ![s, b] ∧ M.q ![s, b] ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := trade_transfer_bounds h.rational (isBalanced_trade_iff.1 h.balanced) hs hb
  exact ⟨h1, h2, h3, h.random _ (trade_isTypeProfile_mk.2 ⟨hs, hb⟩)⟩

/-- There is no trade and no transfer if the buyer values the good less than the seller. -/
theorem no_trade {s b : ℝ} (hs : s ∈ Set.Icc (lo 0) (hi 0)) (hb : b ∈ Set.Icc (lo 1) (hi 1))
    (hlt : b < s) : M.q ![s, b] = 0 ∧ M.tS ![s, b] = 0 := by
  obtain ⟨-, h2, h3, h4, -⟩ := h.bounds hs hb
  have h5 : M.q ![s, b] = 0 := by
    refine le_antisymm (not_lt.1 fun h6 => ?_) h4
    linarith [mul_pos (sub_pos.2 hlt) h6]
  rw [h5] at h2 h3
  exact ⟨h5, le_antisymm (by linarith) (by linarith)⟩

theorem antitone {b : ℝ} (hb : b ∈ Set.Icc (lo 1) (hi 1)) :
    AntitoneOn (fun s => M.q ![s, b]) (Set.Icc (lo 0) (hi 0)) := fun x hx y hy hxy =>
  (((claim_4_4_random_rules fun i => by
    fin_cases i
    · exact hx.1.trans hx.2
    · exact hb.1.trans hb.2).1 h.dsic).1 b hb).1 hx hy hxy

theorem monotone {s : ℝ} (hs : s ∈ Set.Icc (lo 0) (hi 0)) :
    MonotoneOn (fun b => M.q ![s, b]) (Set.Icc (lo 1) (hi 1)) := fun x hx y hy hxy =>
  (((claim_4_4_random_rules fun i => by
    fin_cases i
    · exact hs.1.trans hs.2
    · exact hx.1.trans hx.2).1 h.dsic).2 s hs).1 hx hy hxy

theorem integrable_seller {b x y : ℝ} (hb : b ∈ Set.Icc (lo 1) (hi 1))
    (hx : x ∈ Set.Icc (lo 0) (hi 0)) (hy : y ∈ Set.Icc (lo 0) (hi 0)) :
    IntervalIntegrable (fun s => M.q ![s, b]) volume x y :=
  ((h.antitone hb).mono (Set.uIcc_subset_Icc hx hy)).intervalIntegrable

theorem integrable_buyer {s x y : ℝ} (hs : s ∈ Set.Icc (lo 0) (hi 0))
    (hx : x ∈ Set.Icc (lo 1) (hi 1)) (hy : y ∈ Set.Icc (lo 1) (hi 1)) :
    IntervalIntegrable (fun b => M.q ![s, b]) volume x y :=
  ((h.monotone hs).mono (Set.uIcc_subset_Icc hx hy)).intervalIntegrable

/-- The utilities of the seller differ by integrals of the probability of trade. -/
theorem seller_diff {b x y : ℝ} (hb : b ∈ Set.Icc (lo 1) (hi 1))
    (hx : x ∈ Set.Icc (lo 0) (hi 0)) (hy : y ∈ Set.Icc (lo 0) (hi 0)) :
    M.tS ![x, b] - x * M.q ![x, b] =
      M.tS ![y, b] - y * M.q ![y, b] + ∫ s in x..y, M.q ![s, b] := by
  have hl : ∀ i, lo i ≤ hi i := fun i => by
    fin_cases i
    · exact hx.1.trans hx.2
    · exact hb.1.trans hb.2
  have h1 := (((claim_4_4_random_rules hl).1 h.dsic).1 b hb).2
  have h2 := intervalIntegral.integral_add_adjacent_intervals (h.integrable_seller hb hx hy)
    (h.integrable_seller hb hy ⟨hl 0, le_rfl⟩)
  rw [h1 x hx, h1 y hy, ← h2]
  ring

/-- The utilities of the buyer differ by integrals of the probability of trade. -/
theorem buyer_diff {s x y : ℝ} (hs : s ∈ Set.Icc (lo 0) (hi 0))
    (hx : x ∈ Set.Icc (lo 1) (hi 1)) (hy : y ∈ Set.Icc (lo 1) (hi 1)) :
    y * M.q ![s, y] - M.tS ![s, y] =
      x * M.q ![s, x] - M.tS ![s, x] + ∫ b in x..y, M.q ![s, b] := by
  have hl : ∀ i, lo i ≤ hi i := fun i => by
    fin_cases i
    · exact hs.1.trans hs.2
    · exact hx.1.trans hx.2
  have h1 := (((claim_4_4_random_rules hl).1 h.dsic).2 s hs).2
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (h.integrable_buyer hs ⟨le_rfl, hl 1⟩ hx) (h.integrable_buyer hs hx hy)
  rw [← (h.bounds hs hy).1, ← (h.bounds hs hx).1, h1 x hx, h1 y hy, ← h2]
  ring

/-- The basic identity: the sum of the traders' utilities is `(θ_B - θ_S) q(θ)`, because the budget
is balanced. For the second differences on a rectangle of types this gives an equation for `q`. -/
theorem rectangle {s s' b b' : ℝ} (hs : s ∈ Set.Icc (lo 0) (hi 0))
    (hs' : s' ∈ Set.Icc (lo 0) (hi 0)) (hb : b ∈ Set.Icc (lo 1) (hi 1))
    (hb' : b' ∈ Set.Icc (lo 1) (hi 1)) :
    (∫ x in s..s', ((M.q ![x, b'] - M.q ![x, b]) - (M.q ![s', b'] - M.q ![s', b]))) +
        ∫ y in b..b', ((M.q ![s, y] - M.q ![s', y]) - (M.q ![s, b'] - M.q ![s', b'])) =
      (b - s) * ((M.q ![s, b'] - M.q ![s, b]) - (M.q ![s', b'] - M.q ![s', b])) := by
  rw [intervalIntegral.integral_sub ((h.integrable_seller hb' hs hs').sub
      (h.integrable_seller hb hs hs')) intervalIntegrable_const,
    intervalIntegral.integral_sub (h.integrable_seller hb' hs hs') (h.integrable_seller hb hs hs'),
    intervalIntegral.integral_sub ((h.integrable_buyer hs hb hb').sub
      (h.integrable_buyer hs' hb hb')) intervalIntegrable_const,
    intervalIntegral.integral_sub (h.integrable_buyer hs hb hb') (h.integrable_buyer hs' hb hb'),
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  have e1 := h.seller_diff hb hs hs'
  have e2 := h.seller_diff hb' hs hs'
  have e3 := h.buyer_diff hs hb hb'
  have e4 := h.buyer_diff hs' hb hb'
  linear_combination e1 - e2 - e3 + e4

/-- On a rectangle of types that is small relative to the gains from trade the second difference of
`q` is zero: by `rectangle` it is at most half of a bound for the second differences on all smaller
rectangles, so it is at most `2 / 2^n` for every `n`. -/
theorem additive_small {s s' b b' : ℝ} (hs : s ∈ Set.Icc (lo 0) (hi 0))
    (hs' : s' ∈ Set.Icc (lo 0) (hi 0)) (hb : b ∈ Set.Icc (lo 1) (hi 1))
    (hb' : b' ∈ Set.Icc (lo 1) (hi 1)) (hss : s ≤ s') (hbb : b ≤ b') (hlt : s' < b)
    (h1 : 4 * (s' - s) ≤ b - s') (h2 : 4 * (b' - b) ≤ b - s') :
    (M.q ![s, b'] - M.q ![s, b]) - (M.q ![s', b'] - M.q ![s', b]) = 0 := by
  have mS : ∀ {x}, s ≤ x → x ≤ s' → x ∈ Set.Icc (lo 0) (hi 0) := fun a1 a2 =>
    ⟨hs.1.trans a1, a2.trans hs'.2⟩
  have mB : ∀ {x}, b ≤ x → x ≤ b' → x ∈ Set.Icc (lo 1) (hi 1) := fun a1 a2 =>
    ⟨hb.1.trans a1, a2.trans hb'.2⟩
  have key : ∀ n : ℕ, ∀ u u' v v', s ≤ u → u ≤ u' → u' ≤ s' → b ≤ v → v ≤ v' → v' ≤ b' →
      |(M.q ![u, v'] - M.q ![u, v]) - (M.q ![u', v'] - M.q ![u', v])| ≤ 2 * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero =>
      intro u u' v v' a1 a2 a3 a4 a5 a6
      obtain ⟨-, -, -, c1, c2⟩ := h.bounds (mS a1 (a2.trans a3)) (mB (a4.trans a5) a6)
      obtain ⟨-, -, -, c3, c4⟩ := h.bounds (mS a1 (a2.trans a3)) (mB a4 (a5.trans a6))
      obtain ⟨-, -, -, c5, c6⟩ := h.bounds (mS (a1.trans a2) a3) (mB (a4.trans a5) a6)
      obtain ⟨-, -, -, c7, c8⟩ := h.bounds (mS (a1.trans a2) a3) (mB a4 (a5.trans a6))
      rw [pow_zero, mul_one, abs_le]
      constructor <;> linarith
    | succ n ih =>
      intro u u' v v' a1 a2 a3 a4 a5 a6
      set B : ℝ := 2 * (1 / 2) ^ n with hB
      have hB0 : 0 ≤ B := by positivity
      have e := h.rectangle (mS a1 (a2.trans a3)) (mS (a1.trans a2) a3) (mB a4 (a5.trans a6))
        (mB (a4.trans a5) a6)
      have i1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := u') (C := B)
        (f := fun x => (M.q ![x, v'] - M.q ![x, v]) - (M.q ![u', v'] - M.q ![u', v]))
        fun x hx => by
          rw [Set.uIoc_of_le a2] at hx
          exact ih x u' v v' (a1.trans hx.1.le) hx.2 a3 a4 a5 a6
      have i2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := v) (b := v') (C := B)
        (f := fun y => (M.q ![u, y] - M.q ![u', y]) - (M.q ![u, v'] - M.q ![u', v']))
        fun y hy => by
          rw [Set.uIoc_of_le a5] at hy
          have := ih u u' y v' a1 a2 a3 (a4.trans hy.1.le) hy.2 a6
          rw [Real.norm_eq_abs, ← abs_neg]
          convert this using 2
          ring
      rw [Real.norm_eq_abs] at i1 i2
      rw [abs_of_nonneg (sub_nonneg.2 a2)] at i1
      rw [abs_of_nonneg (sub_nonneg.2 a5)] at i2
      set R := (M.q ![u, v'] - M.q ![u, v]) - (M.q ![u', v'] - M.q ![u', v])
      have hd : 0 < b - s' := sub_pos.2 hlt
      have i3 : (v - u) * |R| ≤ B * (u' - u) + B * (v' - v) := by
        rw [← abs_of_nonneg (by linarith : 0 ≤ v - u), ← abs_mul, ← e]
        exact (abs_add_le _ _).trans (add_le_add i1 i2)
      have i4 : (b - s') * |R| ≤ (v - u) * |R| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg R)
      have i5 : B * (u' - u) + B * (v' - v) ≤ B * ((b - s') / 2) := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (by linarith) hB0
      have i6 : (b - s') * |R| ≤ (b - s') * (B / 2) := by linarith
      have i7 := le_of_mul_le_mul_left i6 hd
      have : B / 2 = 2 * (1 / 2) ^ (n + 1) := by rw [hB, pow_succ]; ring
      rwa [this] at i7
  refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (abs_nonneg _))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  have := key n s s' b b' le_rfl hss le_rfl le_rfl hbb le_rfl
  linarith

end IsBalancedTrade

/-- **The rule of a balanced mechanism is additive.** For `s ≤ s' < b ≤ b'` the additional
probability of trade that seller `s` has with buyer `b'` instead of `b` is the same as for seller
`s'`: `q(s, b') - q(s, b) = q(s', b') - q(s', b)`. The trading rule may be random and need not be
continuous. For differentiable rules this is `∂²q / ∂θ_S ∂θ_B = 0`. -/
theorem claim_4_4_random_additive (h : IsBalancedTrade lo hi M) {s s' b b' : ℝ}
    (hs : s ∈ Set.Icc (lo 0) (hi 0)) (hs' : s' ∈ Set.Icc (lo 0) (hi 0))
    (hb : b ∈ Set.Icc (lo 1) (hi 1)) (hb' : b' ∈ Set.Icc (lo 1) (hi 1)) (hss : s ≤ s')
    (hbb : b ≤ b') (hlt : s' < b) :
    M.q ![s, b'] - M.q ![s, b] = M.q ![s', b'] - M.q ![s', b] := by
  have mS : ∀ {x}, s ≤ x → x ≤ s' → x ∈ Set.Icc (lo 0) (hi 0) := fun a1 a2 =>
    ⟨hs.1.trans a1, a2.trans hs'.2⟩
  have mB : ∀ {x}, b ≤ x → x ≤ b' → x ∈ Set.Icc (lo 1) (hi 1) := fun a1 a2 =>
    ⟨hb.1.trans a1, a2.trans hb'.2⟩
  have hε : 0 < (b - s') / 4 := by linarith
  -- first for a short interval of types of the buyer
  have step : ∀ v v', b ≤ v → v ≤ v' → v' ≤ b' → v' - v ≤ (b - s') / 4 →
      M.q ![s, v'] - M.q ![s, v] = M.q ![s', v'] - M.q ![s', v] := by
    intro v v' a1 a2 a3 a4
    refine eq_of_locally_constant (f := fun x => M.q ![x, v'] - M.q ![x, v]) hss hε
      fun x y c1 c2 c3 c4 => ?_
    exact sub_eq_zero.1 (h.additive_small (mS c1 (c2.trans c3)) (mS (c1.trans c2) c3)
      (mB a1 (a2.trans a3)) (mB (a1.trans a2) a3) c2 a2 (by linarith) (by linarith) (by linarith))
  have := eq_of_locally_constant (f := fun y => M.q ![s, y] - M.q ![s', y]) hbb hε
    fun x y c1 c2 c3 c4 => by
      have := step x y c1 c2 c3 c4
      linarith
  linarith

/-- For `x < s ≤ b` the probability of trade of the types `(lo_S, x)` and that of the types `(s, b)`
add up to at most that of `(lo_S, b)`. If the good is sold at a random price, these are the
probabilities of the disjoint sets of prices `[lo_S, x]` and `[s, b]`. -/
theorem IsBalancedTrade.disjoint_le (h : IsBalancedTrade lo hi M) {x s b : ℝ}
    (hx : x ∈ Set.Icc (lo 1) (hi 1)) (hs : s ∈ Set.Icc (lo 0) (hi 0))
    (hb : b ∈ Set.Icc (lo 1) (hi 1)) (hxs : x < s) (hsb : s ≤ b) :
    M.q ![lo 0, x] + M.q ![s, b] ≤ M.q ![lo 0, b] := by
  have ha : lo 0 ∈ Set.Icc (lo 0) (hi 0) := ⟨le_rfl, hs.1.trans hs.2⟩
  rcases lt_or_ge x (lo 0) with hxa | hxa
  · rw [(h.no_trade ha hx hxa).1, zero_add]
    exact h.antitone hb ha hs hs.1
  by_contra hcon
  rw [not_le] at hcon
  -- all numbers in `(x, s)` are types of both agents
  obtain ⟨u, hu1, hu2⟩ := exists_between hxs
  obtain ⟨v, hv1, hv2⟩ := exists_between hu2
  have m0 : ∀ {y}, x < y → y < s → y ∈ Set.Icc (lo 0) (hi 0) := fun a1 a2 =>
    ⟨hxa.trans a1.le, a2.le.trans hs.2⟩
  have m1 : ∀ {y}, x < y → y < s → y ∈ Set.Icc (lo 1) (hi 1) := fun a1 a2 =>
    ⟨hx.1.trans a1.le, (a2.le.trans hsb).trans hb.2⟩
  have hu := m0 hu1 hu2
  have hv := m1 (hu1.trans hv1) hv2
  have e1 := h.seller_diff hv hu (m0 (hu1.trans hv1) hv2)
  have e2 := h.buyer_diff hu (m1 hu1 hu2) hv
  have p1 := (h.bounds (m0 (hu1.trans hv1) hv2) hv).2.1
  have p2 := (h.bounds hu (m1 hu1 hu2)).2.2.1
  have i1 := h.integrable_seller hv hu (m0 (hu1.trans hv1) hv2)
  have i2 := h.integrable_buyer hu (m1 hu1 hu2) hv
  set δ := M.q ![lo 0, x] + M.q ![s, b] - M.q ![lo 0, b] with hδ
  have i3 : ∫ _ in u..v, (M.q ![u, v] + δ) ≤ ∫ y in u..v, (M.q ![y, v] + M.q ![u, y]) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hv1.le intervalIntegrable_const (i1.add i2)
      fun y hy => ?_
    have my0 := m0 (hu1.trans hy.1) (hy.2.trans hv2)
    have my1 := m1 (hu1.trans hy.1) (hy.2.trans hv2)
    have c1 := claim_4_4_random_additive h ha my0 hv hb my0.1 (hv2.le.trans hsb) hy.2
    have c2 := claim_4_4_random_additive h ha hu hv hb hu.1 (hv2.le.trans hsb) hv1
    have c3 := claim_4_4_random_additive h ha hu my1 hb hu.1 ((hy.2.trans hv2).le.trans hsb) hy.1
    have c4 : M.q ![lo 0, x] ≤ M.q ![lo 0, y] := h.monotone ha hx my1 (hu1.trans hy.1).le
    have c5 : M.q ![s, b] ≤ M.q ![y, b] := h.antitone hb my0 hs (hy.2.trans hv2).le
    linarith
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const, smul_eq_mul] at i3
  have p3 := mul_pos (sub_pos.2 hv1) (sub_pos.2 hcon)
  have p4 : (v - u) * (M.q ![u, v] + δ) = v * M.q ![u, v] - u * M.q ![u, v] + (v - u) * δ := by ring
  rw [p4] at i3
  linarith

end Borgers.DominantExamples
