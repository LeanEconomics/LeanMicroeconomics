/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Review Exercises 1 [0] and 2 [0, 4]

Tirole, *The Theory of Industrial Organization*, Review Exercises, p. 461.

* Review Exercise 1 [0]: (i) and (iv) are verbal (definition; discussion of alternative
  rationales and empirical tests); `review_exercise_1_ii` (with ex post bargaining over the
  gains from trade, a relationship-specific investment is below the efficient level),
  `review_exercise_1_iii` (when both parties invest, both underinvest).
* Review Exercise 2 [0, 4]: monopoly manufacturer with cost `q²/2`, monopoly retailer facing
  `q = a - p` (`a = 1`; `a = 2` after the retailer's investment). `review_exercise_2_i`
  (integrated profit `1/6`), `review_exercise_2_ii` (linear tariff: `p_w = 3/5`, `Πᵐ = 1/10`,
  `Πʳ = 1/25`), `review_exercise_2_iii` (two-part tariff: `Πᵐ = 1/6`, `Πʳ = 0`),
  `review_exercise_2_iv` (the retailer invests under a linear tariff iff `ε < 3/25`),
  `review_exercise_2_v` (it does not invest under a two-part tariff, and the manufacturer then
  earns less, `1/6 < 2/5`, than under a linear tariff).
-/

namespace TIO.TheoryOfTheFirm

/-- **Review Exercise 1(ii)** (Tirole, p. 461). A two-period model: the supplier invests `I ∈ D`
ex ante, creating ex post gains from trade `S(I)`; with no ex ante price, the ex post price splits
the gains, giving the supplier a share `α ∈ (0, 1)`. Every private optimum `I_p` (maximizing
`αS(I) - I`) is at most every efficient investment `I_s` (maximizing `S(I) - I`); if moreover `D` is
open and `S` is differentiable at `I_p`, then `I_p < I_s`: underinvestment. -/
theorem review_exercise_1_ii {S : ℝ → ℝ} {D : Set ℝ} {α Ip Is : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hIp : Ip ∈ D) (hIs : Is ∈ D) (hp : ∀ J ∈ D, α * S J - J ≤ α * S Ip - Ip)
    (hs : ∀ J ∈ D, S J - J ≤ S Is - Is) :
    Ip ≤ Is ∧ (IsOpen D → ∀ dS, HasDerivAt S dS Ip → Ip < Is) := by
  have hle : Ip ≤ Is := by
    by_contra h
    replace h := not_le.mp h
    have a1 := hp Is hIs
    have a2 := hs Ip hIp
    have hpos : 0 < S Ip - S Is := by nlinarith
    nlinarith
  refine ⟨hle, fun hD dS hd => lt_of_le_of_ne hle fun heq => ?_⟩
  have hloc1 : IsLocalMax (fun J => α * S J - J) Ip :=
    Filter.eventually_of_mem (hD.mem_nhds hIp) hp
  have hloc2 : IsLocalMax (fun J => S J - J) Ip :=
    Filter.eventually_of_mem (hD.mem_nhds hIp) (fun J hJ => heq ▸ hs J hJ)
  have h1 := hloc1.hasDerivAt_eq_zero ((hd.const_mul α).sub (hasDerivAt_id Ip))
  have h2 := hloc2.hasDerivAt_eq_zero (hd.sub (hasDerivAt_id Ip))
  have : dS = 1 := by linarith
  rw [this] at h1
  linarith

/-- **Review Exercise 1(iii)** (Tirole, p. 461). Both parties invest: the supplier's investment
`I` lowers cost `C(I)`, the buyer's `J` raises value `V(J)`, and ex post bargaining gives the
supplier a share `α ∈ (0, 1)` of `V(J) - C(I)` and the buyer `1 - α`. At any equilibrium `(I*, J*)`
of the investment game (each investment a best response) and any efficient pair `(I_s, J_s)`
(maximizing `V(J) - C(I) - I - J`), both parties underinvest weakly: `I* ≤ I_s`, `J* ≤ J_s`. -/
theorem review_exercise_1_iii {C V : ℝ → ℝ} {α Ie Je Is Js : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hI : ∀ I, α * (V Je - C I) - I ≤ α * (V Je - C Ie) - Ie)
    (hJ : ∀ J, (1 - α) * (V J - C Ie) - J ≤ (1 - α) * (V Je - C Ie) - Je)
    (hs : ∀ I J, V J - C I - I - J ≤ V Js - C Is - Is - Js) : Ie ≤ Is ∧ Je ≤ Js := by
  constructor
  · have := (review_exercise_1_ii (S := fun I => -C I) (D := Set.univ) hα0 hα1 (Set.mem_univ Ie)
      (Set.mem_univ Is) (fun I _ => by have := hI I; nlinarith)
      (fun I _ => by have := hs I Js; linarith)).1
    exact this
  · exact (review_exercise_1_ii (S := fun J => V J) (D := Set.univ) (α := 1 - α)
      (by linarith) (by linarith) (Set.mem_univ Je) (Set.mem_univ Js)
      (fun J _ => by have := hJ J; nlinarith)
      (fun J _ => by have := hs Is J; linarith)).1

/-- **Review Exercise 2(i)** (Tirole, p. 461). Under vertical integration the aggregate profit
`(1 - q)q - q²/2` is maximized at `q = 1/3`, where it equals `1/6`. -/
theorem review_exercise_2_i :
    (∀ q : ℝ, (1 - q) * q - q ^ 2 / 2 ≤ 1 / 6) ∧
      (1 - 1 / 3) * (1 / 3 : ℝ) - (1 / 3) ^ 2 / 2 = 1 / 6 :=
  ⟨fun q => by nlinarith [sq_nonneg (q - 1 / 3)], by norm_num⟩

/-- **Review Exercise 2(ii)** (Tirole, p. 461), for demand `q = a - p`. Under a linear tariff
`T(q) = p_w q` the retailer's unique best response is `q = (a - p_w)/2`; the manufacturer's profit
`p_w(a - p_w)/2 - (a - p_w)²/8` is uniquely maximized at `p_w = 3a/5`, with `Πᵐ = a²/10` and
`Πʳ = a²/25` (with `a = 1`: `1/10` and `1/25`). -/
theorem review_exercise_2_ii (a pw : ℝ) :
    (∀ q, (a - q - pw) * q ≤ (a - (a - pw) / 2 - pw) * ((a - pw) / 2)) ∧
      (∀ p, p * ((a - p) / 2) - ((a - p) / 2) ^ 2 / 2 ≤ a ^ 2 / 10) ∧
      (∀ p, p * ((a - p) / 2) - ((a - p) / 2) ^ 2 / 2 = a ^ 2 / 10 → p = 3 * a / 5) ∧
      3 * a / 5 * ((a - 3 * a / 5) / 2) - ((a - 3 * a / 5) / 2) ^ 2 / 2 = a ^ 2 / 10 ∧
      (a - (a - 3 * a / 5) / 2 - 3 * a / 5) * ((a - 3 * a / 5) / 2) = a ^ 2 / 25 := by
  have key : ∀ p, p * ((a - p) / 2) - ((a - p) / 2) ^ 2 / 2 =
      a ^ 2 / 10 - 5 / 8 * (p - 3 * a / 5) ^ 2 := fun p => by ring
  refine ⟨fun q => by nlinarith [sq_nonneg (q - (a - pw) / 2)],
    fun p => by rw [key]; nlinarith [sq_nonneg (p - 3 * a / 5)], fun p h => ?_,
    by ring, by ring⟩
  rw [key] at h
  have : (p - 3 * a / 5) ^ 2 = 0 := by linarith
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith

/-- **Review Exercise 2(iii)** (Tirole, p. 461), for demand `q = a - p`. With a two-part tariff
`T(q) = A + p_w q`, `p_w = a/3` and `A = a²/9`, the retailer chooses `q = a/3`, earns zero, and the
manufacturer earns the integrated profit `a²/6`; no tariff accepted by the retailer (retailer
profit `≥ 0`) gives the manufacturer more (with `a = 1`: `Πᵐ = 1/6`, `Πʳ = 0`). -/
theorem review_exercise_2_iii (a : ℝ) :
    (∀ q, (a - q - a / 3) * q ≤ (a - a / 3 - a / 3) * (a / 3)) ∧
      (a - a / 3 - a / 3) * (a / 3) - a ^ 2 / 9 = 0 ∧
      a ^ 2 / 9 + a / 3 * (a / 3) - (a / 3) ^ 2 / 2 = a ^ 2 / 6 ∧
      ∀ A pw q, 0 ≤ (a - q - pw) * q - A → A + pw * q - q ^ 2 / 2 ≤ a ^ 2 / 6 := by
  refine ⟨fun q => by nlinarith [sq_nonneg (q - a / 3)], by ring, by ring,
    fun A pw q h => by nlinarith [sq_nonneg (q - a / 3)]⟩

/-- **Review Exercise 2(iv)** (Tirole, p. 461). Under a linear tariff chosen after the investment
is observed, the retailer earns `a²/25`: `1/25` without investment and `4/25 - ε` with it (demand
`2 - p`). It invests iff `ε < 3/25`, in particular for `ε` small. -/
theorem review_exercise_2_iv (ε : ℝ) : (1 : ℝ) ^ 2 / 25 < 2 ^ 2 / 25 - ε ↔ ε < 3 / 25 := by
  constructor <;> intro h <;> norm_num at h ⊢ <;> linarith

/-- **Review Exercise 2(v)** (Tirole, p. 461). Under a two-part tariff the retailer earns zero
whatever the demand, so with `ε > 0` it does not invest (`0 - ε < 0`); the manufacturer then earns
`1/6`, less than the `2²/10 = 2/5` it earns under a linear tariff when the retailer invests
(`ε < 3/25`). The manufacturer prefers to be unable to extract the retailer's investment rent. -/
theorem review_exercise_2_v {ε : ℝ} (hε : 0 < ε) : 0 - ε < 0 ∧ (1 : ℝ) ^ 2 / 6 < 2 ^ 2 / 10 :=
  ⟨by linarith, by norm_num⟩

end TIO.TheoryOfTheFirm
