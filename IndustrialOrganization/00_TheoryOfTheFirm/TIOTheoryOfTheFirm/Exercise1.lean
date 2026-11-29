/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exercise 1: quality-enhancing specific investment

Tirole, *The Theory of the Firm*, Exercise 1, pp. 26-27 (answer p. 55).

The supplier's ex ante investment `I ≥ 0` raises the buyer's value to `v(I) = 3I - I²/2`. The
production cost is a constant `c < 1/2`; the supplier's surplus is `p - c - I`.

* `exercise_1_i`: the efficient investment is `I* = 2` (unique).
* `exercise_1_ii`: with ex post Nash bargaining the supplier invests `I = 1` (unique optimum,
  profitable since `c < 1/2`), which is suboptimal; the investment confers on the buyer a positive
  externality (half of the marginal gains).
* `exercise_1_iii`, `exercise_1_iii_sell`: if the buyer has the right to buy at a given price
  `p`, the supplier invests efficiently if and only if `p = v(2) = 4`; if the supplier has the
  right (obligation-free option) to sell at a given price, investment is nil.
* `exercise_1_iv`: if the supplier chooses the price ex post, investment is efficient.
-/

namespace TIO.TheoryOfTheFirm

/-- The buyer's ex post value `v(I) = 3I - I²/2` in Exercise 1 (Tirole, p. 26). -/
noncomputable def ex1Value (I : ℝ) : ℝ := 3 * I - I ^ 2 / 2

/-- **Exercise 1(i)** (Tirole, p. 26). The efficient investment maximizes `v(I) - c - I`; it is
`I* = 2`, the unique maximizer. -/
theorem exercise_1_i (c : ℝ) :
    (∀ I, ex1Value I - c - I ≤ ex1Value 2 - c - 2) ∧
      ∀ I, ex1Value I - c - I = ex1Value 2 - c - 2 → I = 2 := by
  have key : ∀ I, ex1Value I - c - I = ex1Value 2 - c - 2 - (I - 2) ^ 2 / 2 := by
    intro I; unfold ex1Value; ring
  refine ⟨fun I => by rw [key I]; nlinarith [sq_nonneg (I - 2)], fun I h => ?_⟩
  rw [key I] at h
  have : (I - 2) ^ 2 = 0 := by linarith
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith

/-- The supplier's payoff under ex post Nash bargaining (Tirole, Exercise 1(ii)): if
`v(I) ≥ c` the parties trade at `p = [v(I) + c]/2`, otherwise there is no trade; the investment
`I` is sunk. -/
noncomputable def ex1NashPayoff (c I : ℝ) : ℝ :=
  if c ≤ ex1Value I then (ex1Value I + c) / 2 - c - I else -I

/-- **Exercise 1(ii)** (Tirole, pp. 26, 55). Under ex post Nash bargaining the supplier's unique
optimal investment on `I ≥ 0` is `I = 1 < I* = 2`, with profit `1/4 - c/2 > 0` (investing is
profitable because `c < 1/2`). The investment confers a positive externality on the buyer, whose
surplus `v(I) - p(I) = [v(I) - c]/2` rises by half of the marginal value: it is strictly
increasing in `I` on `[0, 3]`. -/
theorem exercise_1_ii {c : ℝ} (hc : c < 1 / 2) :
    (∀ I, 0 ≤ I → ex1NashPayoff c I ≤ ex1NashPayoff c 1) ∧
      (∀ I, 0 ≤ I → ex1NashPayoff c I = ex1NashPayoff c 1 → I = 1) ∧
      ex1NashPayoff c 1 = 1 / 4 - c / 2 ∧ 0 < ex1NashPayoff c 1 ∧ (1 : ℝ) < 2 ∧
      StrictMonoOn (fun I => ex1Value I - (ex1Value I + c) / 2) (Set.Icc 0 3) := by
  have h1 : ex1NashPayoff c 1 = 1 / 4 - c / 2 := by
    have hle : c ≤ 3 * 1 - 1 ^ 2 / 2 := by norm_num; linarith
    unfold ex1NashPayoff ex1Value
    simp only [hle, ↓reduceIte]
    ring
  have key : ∀ I, (ex1Value I + c) / 2 - c - I = 1 / 4 - c / 2 - (I - 1) ^ 2 / 4 := by
    intro I; unfold ex1Value; ring
  refine ⟨fun I hI => ?_, fun I hI h => ?_, h1, by rw [h1]; linarith, by norm_num, ?_⟩
  · rw [h1]
    unfold ex1NashPayoff
    split_ifs
    · rw [key]; nlinarith [sq_nonneg (I - 1)]
    · linarith
  · rw [h1] at h
    unfold ex1NashPayoff at h
    split_ifs at h
    · rw [key] at h
      have : (I - 1) ^ 2 = 0 := by linarith
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      linarith
    · linarith
  · intro x hx y hy hxy
    simp only [ex1Value]
    nlinarith [hx.1, hy.2]

/-- The supplier's payoff when the buyer has the right to buy at the price `p` fixed ex ante
(Tirole, Exercise 1(iii)): the buyer buys iff `v(I) ≥ p`. -/
noncomputable def ex1OptionPayoff (p c I : ℝ) : ℝ := if p ≤ ex1Value I then p - c - I else -I

/-- **Exercise 1(iii)** (Tirole, pp. 26-27, 55). If the buyer has the right to buy at a given
price `p > c`, the efficient investment `I* = 2` is an optimal choice of the supplier (over
`I ≥ 0`) if and only if `p = v(2) = 4`; it then yields the supplier `2 - c > 0`. (For `p < 4`
the supplier invests less than `2` or nothing; Tirole's answer omits the case `p > 4`, in which
`I = 2` is not optimal either.) -/
theorem exercise_1_iii {p c : ℝ} (hpc : c < p) (hc : c < 1 / 2) :
    (∀ I, 0 ≤ I → ex1OptionPayoff p c I ≤ ex1OptionPayoff p c 2) ↔ p = 4 := by
  have hv2 : ex1Value 2 = 4 := by norm_num [ex1Value]
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- an investment slightly below `2` already triggers the purchase
      set δ := min 1 ((4 - p) / 2) with hδ
      have hδpos : 0 < δ := lt_min one_pos (by linarith)
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have hδ2 : δ ≤ (4 - p) / 2 := min_le_right _ _
      have hbuy : p ≤ ex1Value (2 - δ) := by
        unfold ex1Value; nlinarith
      have := h (2 - δ) (by linarith)
      unfold ex1OptionPayoff at this
      rw [hv2] at this
      simp only [hbuy, hlt.le, ↓reduceIte] at this
      linarith
    · have := h 0 le_rfl
      unfold ex1OptionPayoff at this
      rw [hv2] at this
      simp only [not_le.mpr hgt, ↓reduceIte] at this
      have h0 : ex1Value 0 = 0 := by norm_num [ex1Value]
      rw [h0] at this
      split_ifs at this <;> linarith
  · rintro rfl I hI
    unfold ex1OptionPayoff
    rw [hv2]
    simp only [le_refl, ↓reduceIte]
    split_ifs with h
    · -- buying requires `v(I) ≥ 4`, which forces `I ≥ 2`
      have : 2 ≤ I := by
        unfold ex1Value at h; nlinarith [sq_nonneg (I - 2)]
      linarith
    · linarith

/-- **Exercise 1(iii)** (Tirole, pp. 27, 55), second part. If the supplier has the right to sell
at a given price `p` (the buyer must buy), the supplier's payoff `p - c - I` does not depend on
the value created, and investment is nil: `I = 0` is the unique optimum on `I ≥ 0`. -/
theorem exercise_1_iii_sell (p c : ℝ) :
    (∀ I, 0 ≤ I → p - c - I ≤ p - c - 0) ∧ ∀ I, 0 ≤ I → p - c - I = p - c - 0 → I = 0 :=
  ⟨fun I hI => by linarith, fun I _ h => by linarith⟩

/-- **Exercise 1(iv)** (Tirole, pp. 27, 55). If the supplier chooses the price ex post, he offers
`p = v(I)` (optimal against a buyer who accepts iff `p ≤ v(I)`) and his payoff is
`v(I) - c - I`, so he chooses the efficient investment `I* = 2`. -/
theorem exercise_1_iv (c : ℝ) :
    (∀ I q, (if q ≤ ex1Value I then q - c else 0) ≤ max (ex1Value I - c) 0) ∧
      ∀ I, ex1Value I - c - I ≤ ex1Value 2 - c - 2 := by
  refine ⟨fun I q => ?_, (exercise_1_i c).1⟩
  split_ifs with h
  · exact le_max_of_le_left (by linarith)
  · exact le_max_right _ _

end TIO.TheoryOfTheFirm
