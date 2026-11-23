/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The firm as an incomplete contract: authority

Tirole, *The Theory of the Firm*, §1.4, pp. 30-33 (the Grossman-Hart-Moore analysis).

* `claim_1_4_a`: authority changes the status quo of renegotiation. With Nash bargaining over
  the gains from moving from party 1's preferred decision `d₁*` to the efficient decision `d*`,
  the final payoffs are `Bᵢ = Bᵢ(d₁*) + ½[B₁(d*) + B₂(d*) - B₁(d₁*) - B₂(d₁*)]`.
* `claim_1_4_b`: party 1 benefits from having authority: `B₁(d₁*) - B₂(d₁*) ≥ B₁(d₂*) - B₂(d₂*)`,
  and hence party 1's final payoff is at least as high under its own authority.
* The example (pp. 31-33): the buyer invests `x` (the probability that a quality improvement worth
  `v` to him is valuable, at cost `x²/2`); the supplier's cost of the improvement is `c > 0`.
  `claim_1_4_c` (social optimum `x* = v - c`, `W* = (v - c)²/2`), `claim_1_4_d` (unconstrained
  bargaining: `x^B = x*/2`, `W^B = 3W*/4`), `claim_1_4_e` (supplier control is equivalent to
  bargaining), `claim_1_4_f` (buyer control: `x^BC = v - c/2 > x*`,
  `W^BC = ½(v - c/2)(v - 3c/2)`; the buyer overinvests), and `claim_1_4_g` (with `c = 0` buyer
  control is efficient and supplier control is not; with `v = c > 0` supplier control is optimal
  and buyer control yields a negative joint surplus).
-/

namespace TIO.TheoryOfTheFirm

/-- **Claim** (Tirole, §1.4, pp. 30-31). With authority to party 1, the transfer `t` from party 2
to party 1 that splits the renegotiation gains evenly,
`[B₁(d*) + t] - B₁(d₁*) = [B₂(d*) - t] - B₂(d₁*)`, gives the final payoffs
`B₁(d*) + t = B₁(d₁*) + ½[…]` and `B₂(d*) - t = B₂(d₁*) + ½[…]`. Decisions range over an
arbitrary type `δ` (Tirole's set `D`). -/
theorem claim_1_4_a {δ : Type*} (B₁ B₂ : δ → ℝ) (d1 dstar : δ) (t : ℝ)
    (ht : (B₁ dstar + t) - B₁ d1 = (B₂ dstar - t) - B₂ d1) :
    B₁ dstar + t = B₁ d1 + (B₁ dstar + B₂ dstar - B₁ d1 - B₂ d1) / 2 ∧
      B₂ dstar - t = B₂ d1 + (B₁ dstar + B₂ dstar - B₁ d1 - B₂ d1) / 2 := by
  constructor <;> linarith

/-- **Claim** (Tirole, §1.4, p. 31). "Party 1 benefits from having authority": if `d₁*`
maximizes `B₁` and `d₂*` maximizes `B₂`, then `B₁(d₁*) - B₂(d₁*) ≥ B₁(d₂*) - B₂(d₂*)`; therefore,
for any efficient `d*`, party 1's final payoff after renegotiation is at least as high when it
holds authority (status quo `d₁*`) as when party 2 does (status quo `d₂*`). -/
theorem claim_1_4_b {δ : Type*} (B₁ B₂ : δ → ℝ) {d1 d2 : δ} (h1 : ∀ d, B₁ d ≤ B₁ d1)
    (h2 : ∀ d, B₂ d ≤ B₂ d2) (dstar : δ) :
    B₁ d2 - B₂ d2 ≤ B₁ d1 - B₂ d1 ∧
      B₁ d2 + (B₁ dstar + B₂ dstar - B₁ d2 - B₂ d2) / 2 ≤
        B₁ d1 + (B₁ dstar + B₂ dstar - B₁ d1 - B₂ d1) / 2 := by
  have a := h1 d2
  have b := h2 d1
  constructor <;> linarith

/-- The expected joint surplus `W(x) = x(v - c) - x²/2` when the buyer invests `x` and the
improvement is made exactly when it is efficient (Tirole, p. 32). -/
noncomputable def ghmSurplus (v c x : ℝ) : ℝ := x * (v - c) - x ^ 2 / 2

/-- **Claim** (Tirole, §1.4, p. 32). The social optimum: `x* = v - c` uniquely maximizes
`W(x) = x(v - c) - x²/2`, and `W* = (v - c)²/2`. -/
theorem claim_1_4_c (v c : ℝ) :
    (∀ x, ghmSurplus v c x ≤ ghmSurplus v c (v - c)) ∧
      (∀ x, ghmSurplus v c x = ghmSurplus v c (v - c) → x = v - c) ∧
      ghmSurplus v c (v - c) = (v - c) ^ 2 / 2 := by
  have key : ∀ x, ghmSurplus v c x = (v - c) ^ 2 / 2 - (x - (v - c)) ^ 2 / 2 := by
    intro x; unfold ghmSurplus; ring
  have hstar : ghmSurplus v c (v - c) = (v - c) ^ 2 / 2 := by rw [key]; ring
  refine ⟨fun x => by rw [key x, hstar]; nlinarith [sq_nonneg (x - (v - c))], fun x h => ?_,
    hstar⟩
  rw [key x, hstar] at h
  have : (x - (v - c)) ^ 2 = 0 := by linarith
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith

/-- The buyer's expected payoff under unconstrained bargaining (Tirole, p. 32): trade iff
`v > c`, each party gets `(v - c)/2`. -/
noncomputable def ghmBargainPayoff (v c x : ℝ) : ℝ := x * (v - c) / 2 - x ^ 2 / 2

/-- **Claim** (Tirole, §1.4, p. 32). Under unconstrained bargaining the buyer's unique optimal
investment is `x^B = (v - c)/2 = x*/2`, and the joint surplus is
`W^B = 3(v - c)²/8 = 3W*/4`: underinvestment. -/
theorem claim_1_4_d (v c : ℝ) :
    (∀ x, ghmBargainPayoff v c x ≤ ghmBargainPayoff v c ((v - c) / 2)) ∧
      (∀ x, ghmBargainPayoff v c x = ghmBargainPayoff v c ((v - c) / 2) → x = (v - c) / 2) ∧
      ghmSurplus v c ((v - c) / 2) = 3 * (v - c) ^ 2 / 8 ∧
      ghmSurplus v c ((v - c) / 2) = 3 / 4 * ghmSurplus v c (v - c) := by
  have key : ∀ x, ghmBargainPayoff v c x = (v - c) ^ 2 / 8 - (x - (v - c) / 2) ^ 2 / 2 := by
    intro x; unfold ghmBargainPayoff; ring
  have hB : ghmBargainPayoff v c ((v - c) / 2) = (v - c) ^ 2 / 8 := by rw [key]; ring
  refine ⟨fun x => by rw [key x, hB]; nlinarith [sq_nonneg (x - (v - c) / 2)],
    fun x h => ?_, by unfold ghmSurplus; ring, by unfold ghmSurplus; ring⟩
  rw [key x, hB] at h
  have : (x - (v - c) / 2) ^ 2 = 0 := by linarith
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith

/-- The buyer's ex post payoff in the state where the improvement is worth `val ∈ {0, v}` to him
under supplier control (Tirole, p. 32): the status quo is "no improvement" (the less costly
action for the supplier); if `val > c` the parties renegotiate and split `val - c` evenly. -/
noncomputable def ghmSCExPost (c val : ℝ) : ℝ := if c < val then (val - c) / 2 else 0

/-- The buyer's ex post payoff under unconstrained bargaining: trade (the improvement) iff
`val > c`, with an even split. -/
noncomputable def ghmBargainExPost (c val : ℝ) : ℝ := if c < val then (val - c) / 2 else 0

/-- **Claim** (Tirole, §1.4, p. 32). Supplier control is equivalent to unconstrained bargaining:
the status quo is the same, so the buyer's ex post payoff, and hence his investment and the joint
surplus, are the same (`x^SC = x^B`, `W^SC = W^B`). With `v > c` the buyer's expected payoff is
the bargaining payoff `x(v - c)/2 - x²/2`. -/
theorem claim_1_4_e {v c : ℝ} (hvc : c < v) (hc : 0 < c) (x : ℝ) :
    ghmSCExPost c = ghmBargainExPost c ∧
      x * ghmSCExPost c v + (1 - x) * ghmSCExPost c 0 - x ^ 2 / 2 = ghmBargainPayoff v c x := by
  refine ⟨rfl, ?_⟩
  unfold ghmSCExPost ghmBargainPayoff
  simp only [hvc, ↓reduceIte, not_lt.mpr hc.le]
  ring

/-- The buyer's expected payoff under buyer control (Tirole, p. 32): with value `v` he imposes the
improvement and gets `v`; with value `0` the status quo (improvement) is inefficient and
renegotiation splits the saving `c`, so he gets `c/2`. -/
noncomputable def ghmBCPayoff (v c x : ℝ) : ℝ := x * v + (1 - x) * (c / 2) - x ^ 2 / 2

/-- **Claim** (Tirole, §1.4, pp. 32-33). Under buyer control the buyer's unique optimal
investment is `x^BC = v - c/2`, which exceeds `x* = v - c` when `c > 0` (overinvestment: he does
not internalize the production cost), and the joint surplus is
`W^BC = ½(v - c/2)(v - 3c/2)`. -/
theorem claim_1_4_f (v c : ℝ) :
    (∀ x, ghmBCPayoff v c x ≤ ghmBCPayoff v c (v - c / 2)) ∧
      (∀ x, ghmBCPayoff v c x = ghmBCPayoff v c (v - c / 2) → x = v - c / 2) ∧
      (0 < c → v - c < v - c / 2) ∧
      ghmSurplus v c (v - c / 2) = (v - c / 2) * (v - 3 * c / 2) / 2 := by
  have key : ∀ x, ghmBCPayoff v c x =
      ghmBCPayoff v c (v - c / 2) - (x - (v - c / 2)) ^ 2 / 2 := by
    intro x; unfold ghmBCPayoff; ring
  refine ⟨fun x => by rw [key x]; nlinarith [sq_nonneg (x - (v - c / 2))], fun x h => ?_,
    fun hc => by linarith, by unfold ghmSurplus; ring⟩
  rw [key x] at h
  have : (x - (v - c / 2)) ^ 2 = 0 := by linarith
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith

/-- **Claim** (Tirole, §1.4, p. 33). "It may be optimal to give the authority to the buyer or to
the supplier." When `c = 0` (and `v > 0`) buyer control is socially efficient (`x^BC = x*`) while
supplier control is not (`W^SC < W*`). When `v = c > 0` no investment is optimal and supplier
control (or bargaining) attains it (`W^SC = W* = 0`), whereas buyer control encourages investment
and yields a negative joint surplus. -/
theorem claim_1_4_g :
    (∀ v : ℝ, 0 < v → v - 0 / 2 = v - 0 ∧
        ghmSurplus v 0 ((v - 0) / 2) < ghmSurplus v 0 (v - 0)) ∧
      ∀ c : ℝ, 0 < c → ghmSurplus c c (c - c) = 0 ∧ ghmSurplus c c ((c - c) / 2) = 0 ∧
        0 < c - c / 2 ∧ ghmSurplus c c (c - c / 2) < 0 := by
  refine ⟨fun v hv => ⟨by ring, ?_⟩, fun c hc => ⟨by simp [ghmSurplus], by simp [ghmSurplus],
    by linarith, ?_⟩⟩
  · unfold ghmSurplus; nlinarith
  · unfold ghmSurplus; nlinarith

end TIO.TheoryOfTheFirm
