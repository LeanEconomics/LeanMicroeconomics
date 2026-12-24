/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesFullCommitment.LongRunLimit

/-!
# Is high effort in every period optimal? Appendix 8.1

Laffont and Martimort, Appendix 8.1 (p. 320) and footnote 11. The appendix compares high effort with
one period without effort, and concludes that effort is optimal at every date and promise as soon as
it is optimal in the static relationship. This is false; the module contains the correct statements.

* `equation_8_77`: the condition (8.77), simplified correctly; it depends on the promise.
  `equation_8_77_printed_false`: the printed simplification.
* `claim_8_no_effort_best`, `appendix_8_1`: the best period without effort, which keeps the promise
  `U - ψ` and not `U`, and the exact condition for effort to be better.
* `appendix_8_1_printed_false`: effort is optimal in the static relationship, but a contract that
  asks for no effort in the first period beats the optimal contract with effort in every period.
* `claim_8_effort_not_always`: whatever the returns, high effort after **every** history is never
  optimal when the principal can choose the effort strategy.
* `claim_8_free_effort_bound`, `proposition_8_5_free_effort`: with a free choice of effort,
  Proposition 8.5 holds when `Δπ (S̄ - S̲) ≥ ψ h'(ψ)`.
-/

namespace Incentives.FullCommitment

open Incentives.MoralHazard Incentives.MoralHazardConstraints

variable (B : Binary) (r δ : ℝ)

/-- The value function (8.73), corrected. -/
noncomputable def quadValue (S : Pair) (U : ℝ) : ℝ := S.mean B.p1 / (1 - δ) - quadCost B r δ U

/-- The principal's value of one period without effort followed by the value `quadValue`, when the
current levels are `x` and the promises are `YH`, `YL`. -/
noncomputable def shirkValue (S x : Pair) (YH YL : ℝ) : ℝ :=
  S.mean B.p0 - (x.map fun u => u + r * u ^ 2 / 2).mean B.p0 +
    δ * (B.p0 * quadValue B r δ S YH + (1 - B.p0) * quadValue B r δ S YL)

variable {B r δ} {hr : 0 < r} {h0 : 0 < δ} {h1 : δ < 1} {S : Pair} {U : ℝ} {v : Contract}

/-- The value function is the largest profit of the sequence problem. -/
theorem quadValue_eq (hU : 0 ≤ 1 + r * (B.psi + (1 - δ) * U))
    (hv : (quadRun B r δ hr h0 h1).IsOptimal S U v) :
    (quadRun B r δ hr h0 h1).profit S v always = quadValue B r δ S U := by
  obtain ⟨-, h2, -⟩ := equation_8_73 (hr := hr) (h0 := h0) (h1 := h1) hU S
  obtain ⟨-, -, a3, -, a5⟩ := optimalContract_spec (B := B) (hr := hr) (h0 := h0) (h1 := h1) U
  rw [(h2 v).1 hv]
  exact (LongRun.profit_always (M := quadRun B r δ hr h0 h1) (S := S) a3).trans
    (congrArg (fun x => S.mean B.p1 / (1 - δ) - x) a5)

theorem quadValue_scaled (h1 : δ < 1) (S : Pair) (U : ℝ) : (1 - δ) * quadValue B r δ S U =
    S.mean B.p1 - (B.psi + (1 - δ) * U + r * (B.psi + (1 - δ) * U) ^ 2 / 2) -
      (1 - δ) * (r * (B.p1 * (1 - B.p1)) * (B.psi / B.dp) ^ 2 / 2) := by
  have := (sub_pos.2 h1).ne'
  unfold quadValue quadCost
  field_simp
  ring

/-- **(8.77), corrected** (Laffont-Martimort, p. 320). With the continuation of the book (levels
`(1 - δ) U` and the promise `U` again after a period without effort), high effort is strictly better
iff `Δπ ΔS > ψ + rψ²/2 + (1 - δ) r π₁(1 - π₁)ψ²/(2Δπ²) + (1 - δ) r ψ U`. The condition depends on
`U`. -/
theorem equation_8_77 (h1 : δ < 1) (S : Pair) (U : ℝ) :
    shirkValue B r δ S (Pair.const ((1 - δ) * U)) U U < quadValue B r δ S U ↔
      B.psi + r * B.psi ^ 2 / 2 +
          (1 - δ) * (r * (B.p1 * (1 - B.p1)) * (B.psi / B.dp) ^ 2 / 2) +
          (1 - δ) * (r * B.psi * U) < B.dp * (S.hi - S.lo) := by
  have h := quadValue_scaled (B := B) (r := r) h1 S U
  have e : shirkValue B r δ S (Pair.const ((1 - δ) * U)) U U = S.mean B.p1 -
      B.dp * (S.hi - S.lo) - ((1 - δ) * U + r * ((1 - δ) * U) ^ 2 / 2) +
      δ * quadValue B r δ S U := by
    simp only [shirkValue, Pair.mean, Pair.map, Pair.const, Binary.dp]; ring
  rw [e]
  constructor <;> intro h2 <;> linarith

/-- **The printed simplification of (8.77) is false** (Laffont-Martimort, p. 320), which replaces
the factor `1 - δ` by `(1 + δ)(1 - δ)²` and "is independent of `U`". For every technology and
discount factor there are returns that satisfy the printed condition and violate (8.77) at `U = 0`;
and whatever the returns, (8.77) is violated at every large promise. -/
theorem equation_8_77_printed_false (hr : 0 < r) (h0 : 0 < δ) (h1 : δ < 1) :
    (∃ S : Pair, B.psi + r * B.psi ^ 2 / 2 + r * (B.p1 * (1 - B.p1)) *
          (B.psi ^ 2 / (2 * B.dp ^ 2)) * (1 + δ) * (1 - δ) ^ 2 < B.dp * (S.hi - S.lo) ∧
        ¬ shirkValue B r δ S (Pair.const ((1 - δ) * 0)) 0 0 < quadValue B r δ S 0) ∧
      ∀ S : Pair, ∃ U0, ∀ U, U0 ≤ U →
        ¬ shirkValue B r δ S (Pair.const ((1 - δ) * U)) U U < quadValue B r δ S U := by
  have hd := B.dp_pos
  have h1' := sub_pos.2 h1
  have hpq := mul_pos B.p1_pos (sub_pos.2 B.p1_lt_one)
  have hψ := B.psi_pos
  set A := r * (B.p1 * (1 - B.p1)) * (B.psi / B.dp) ^ 2 / 2 with hA
  have hA0 : 0 < A := half_pos (mul_pos (mul_pos hr hpq) (pow_pos B.spread_pos 2))
  constructor
  · refine ⟨⟨(B.psi + r * B.psi ^ 2 / 2 + (1 - δ) * A) / B.dp, 0⟩, ?_, ?_⟩
    · have e : r * (B.p1 * (1 - B.p1)) * (B.psi ^ 2 / (2 * B.dp ^ 2)) = A := by
        rw [hA]; field_simp
      rw [e, sub_zero, mul_div_cancel₀ _ hd.ne']
      have k : (1 - δ) * A - A * (1 + δ) * (1 - δ) ^ 2 = A * (1 - δ) * δ ^ 2 := by ring
      have := mul_pos (mul_pos hA0 h1') (pow_pos h0 2)
      linarith
    · rw [equation_8_77 h1, sub_zero, mul_div_cancel₀ _ hd.ne']
      simp only [mul_zero, add_zero]
      exact lt_irrefl _
  · intro S
    have hc : 0 < (1 - δ) * (r * B.psi) := mul_pos h1' (mul_pos hr hψ)
    refine ⟨B.dp * (S.hi - S.lo) / ((1 - δ) * (r * B.psi)), fun U hU => ?_⟩
    rw [equation_8_77 h1, not_lt, ← hA]
    rw [div_le_iff₀ hc] at hU
    have := mul_pos h1' hA0
    have : 0 < r * B.psi ^ 2 / 2 := by positivity
    linarith

/-- **The best period without effort.** Among all current levels and continuation promises that give
the agent `U` without effort, the best for the principal are the constant level
`(1 - δ) U + δ ψ` and the constant promise `U - ψ`: they equalise the marginal costs of the two
periods. The book keeps the promise `U`, which does not. -/
theorem claim_8_no_effort_best (hr : 0 < r) (h0 : 0 < δ) (h1 : δ < 1) (S : Pair) {x : Pair}
    {YH YL : ℝ} (hU : B.p0 * (x.hi + δ * YH) + (1 - B.p0) * (x.lo + δ * YL) = U) :
    shirkValue B r δ S x YH YL ≤
      shirkValue B r δ S (Pair.const ((1 - δ) * U + δ * B.psi)) (U - B.psi) (U - B.psi) := by
  have hp := B.p0_nonneg
  have hq : 0 < 1 - B.p0 := by have := B.p0_lt_p1; have := B.p1_lt_one; linarith
  have h1' := sub_pos.2 h1
  subst hU
  have e : ∀ u, shirkValue B r δ S (Pair.const ((1 - δ) * u + δ * B.psi)) (u - B.psi)
        (u - B.psi) - shirkValue B r δ S x YH YL =
      (1 + r * ((1 - δ) * u + δ * B.psi)) *
        (B.p0 * (x.hi + δ * YH) + (1 - B.p0) * (x.lo + δ * YL) - u) +
      r / 2 * (B.p0 * (x.hi - ((1 - δ) * u + δ * B.psi)) ^ 2 +
        (1 - B.p0) * (x.lo - ((1 - δ) * u + δ * B.psi)) ^ 2) +
      δ * (r * (1 - δ)) / 2 * (B.p0 * (YH - (u - B.psi)) ^ 2 +
        (1 - B.p0) * (YL - (u - B.psi)) ^ 2) := by
    intro u
    simp only [shirkValue, quadValue, quadCost, Pair.mean, Pair.map, Pair.const]
    ring
  have := e (B.p0 * (x.hi + δ * YH) + (1 - B.p0) * (x.lo + δ * YL))
  rw [sub_self, mul_zero, zero_add] at this
  have k1 := mul_nonneg (half_pos hr).le (add_nonneg
    (mul_nonneg hp (sq_nonneg (x.hi - ((1 - δ) * (B.p0 * (x.hi + δ * YH) +
      (1 - B.p0) * (x.lo + δ * YL)) + δ * B.psi))))
    (mul_nonneg hq.le (sq_nonneg (x.lo - ((1 - δ) * (B.p0 * (x.hi + δ * YH) +
      (1 - B.p0) * (x.lo + δ * YL)) + δ * B.psi)))))
  have k2 := mul_nonneg (half_pos (mul_pos h0 (mul_pos hr h1'))).le (add_nonneg
    (mul_nonneg hp (sq_nonneg (YH - (B.p0 * (x.hi + δ * YH) +
      (1 - B.p0) * (x.lo + δ * YL) - B.psi))))
    (mul_nonneg hq.le (sq_nonneg (YL - (B.p0 * (x.hi + δ * YH) +
      (1 - B.p0) * (x.lo + δ * YL) - B.psi)))))
  linarith

/-- The threshold of `Δπ ΔS` above which effort in the current period is better at the promise `U`.
-/
noncomputable def effortThreshold (B : Binary) (r δ U : ℝ) : ℝ :=
  (1 + r * B.psi) * B.psi - (1 - δ) * (r * B.psi ^ 2 / 2) + (1 - δ) * (r * B.psi * U) +
    (1 - δ) * (r * (B.p1 * (1 - B.p1)) * (B.psi / B.dp) ^ 2 / 2)

theorem shirk_gain (h1 : δ < 1) (S : Pair) (U : ℝ) :
    shirkValue B r δ S (Pair.const ((1 - δ) * U + δ * B.psi)) (U - B.psi) (U - B.psi) -
      quadValue B r δ S U = effortThreshold B r δ U - B.dp * (S.hi - S.lo) := by
  have h2 := quadValue_scaled (B := B) (r := r) h1 S (U - B.psi)
  have e : shirkValue B r δ S (Pair.const ((1 - δ) * U + δ * B.psi)) (U - B.psi) (U - B.psi) =
      S.mean B.p1 - B.dp * (S.hi - S.lo) -
      (((1 - δ) * U + δ * B.psi) + r * ((1 - δ) * U + δ * B.psi) ^ 2 / 2) +
      δ * quadValue B r δ S (U - B.psi) := by
    simp only [shirkValue, Pair.mean, Pair.map, Pair.const, Binary.dp]; ring
  have e2 : quadValue B r δ S U = quadValue B r δ S (U - B.psi) -
      ((1 + r * B.psi) * B.psi + r * (1 - δ) * (U * B.psi - B.psi ^ 2 / 2)) := by
    unfold quadValue quadCost; ring
  rw [e, e2]
  unfold effortThreshold
  linarith

/-- **Appendix 8.1, corrected** (Laffont-Martimort, p. 320). At the promise `U`, high effort now is
at least as good as **every** way to give the agent `U` without effort in the current period, when
the continuation has the value function (8.73), iff `Δπ ΔS` is at least `effortThreshold`. The
threshold increases without bound in `U`. -/
theorem appendix_8_1 (hr : 0 < r) (h0 : 0 < δ) (h1 : δ < 1) (S : Pair) (U : ℝ) :
    (∀ (x : Pair) (YH YL : ℝ), B.p0 * (x.hi + δ * YH) + (1 - B.p0) * (x.lo + δ * YL) = U →
      shirkValue B r δ S x YH YL ≤ quadValue B r δ S U) ↔
      effortThreshold B r δ U ≤ B.dp * (S.hi - S.lo) := by
  have h := shirk_gain (B := B) (r := r) h1 S U
  constructor
  · intro h2
    have := h2 (Pair.const ((1 - δ) * U + δ * B.psi)) (U - B.psi) (U - B.psi) (by
      simp only [Pair.const]; ring)
    linarith
  · intro h2 x YH YL hx
    have := claim_8_no_effort_best (B := B) hr h0 h1 S hx
    linarith

/-! ### Contracts with a chosen effort strategy -/

/-- **Joining a first period and two continuations.** If the continuations implement `e1` and `e2`,
and the first effort `b` is best given the values that they promise, then the joined contract
implements the joined strategy, against all strategies. -/
theorem implements_glue {M : LongRun} {x : Pair} {b : Bool} {v1 v2 : Contract} {e1 e2 : Effort}
    (h1 : M.Implements v1 e1) (h2 : M.Implements v2 e2)
    (hb : ∀ b', x.mean (M.B.prob b') - M.B.disutility b' + M.δ * (M.B.prob b' * M.value v1 e1 +
        (1 - M.B.prob b') * M.value v2 e2) ≤
      x.mean (M.B.prob b) - M.B.disutility b + M.δ * (M.B.prob b * M.value v1 e1 +
        (1 - M.B.prob b) * M.value v2 e2)) :
    M.Implements (glue x v1 v2) (glue b e1 e2) ∧
      M.value (glue x v1 v2) (glue b e1 e2) = x.mean (M.B.prob b) - M.B.disutility b +
        M.δ * (M.B.prob b * M.value v1 e1 + (1 - M.B.prob b) * M.value v2 e2) := by
  obtain ⟨hA, hv⟩ := LongRun.value_glue (M := M) (v := glue x v1 v2) (b := b) h1.1 h2.1
  have hv' : M.value (glue x v1 v2) (glue b e1 e2) = x.mean (M.B.prob b) - M.B.disutility b +
      M.δ * (M.B.prob b * M.value v1 e1 + (1 - M.B.prob b) * M.value v2 e2) := hv
  refine ⟨⟨hA, fun e' he' => ?_⟩, hv'⟩
  rw [hv']
  refine le_trans ?_ (hb (e' []))
  have h3 := LongRun.value_succ (M := M) (v := glue x v1 v2) (e := e') he'
  have hpr := M.B.prob_mem (e' [])
  have h4 : M.value (glue x v1 v2) e' = x.mean (M.B.prob (e' [])) - M.B.disutility (e' []) +
      M.δ * (M.B.prob (e' []) * M.value v1 (after true e') +
        (1 - M.B.prob (e' [])) * M.value v2 (after false e')) := h3
  rw [h4]
  have f2 : Abs M.δ (M.pr (after false e')) (M.flow v2 (after false e')) :=
    Abs.after_false (p := M.pr e') (f := M.flow (glue x v1 v2) e') M.δ_pos (LongRun.pr_isProb e')
      he' hpr.2
  have k2 : M.value v2 (after false e') ≤ M.value v2 e2 := h2.2 _ f2
  have k1 : M.B.prob (e' []) * M.value v1 (after true e') ≤ M.B.prob (e' []) * M.value v1 e1 := by
    rcases hpr.1.eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · have f1 : Abs M.δ (M.pr (after true e')) (M.flow v1 (after true e')) :=
        Abs.after_true (p := M.pr e') (f := M.flow (glue x v1 v2) e') M.δ_pos
          (LongRun.pr_isProb e') he' h
      exact mul_le_mul_of_nonneg_left (h1.2 _ f1) hpr.1
  have k3 := mul_le_mul_of_nonneg_left k2 (sub_pos.2 hpr.2).le
  have k4 := mul_le_mul_of_nonneg_left (add_le_add k1 k3) M.δ_pos.le
  linarith

/-- The profit of a joined contract. -/
theorem profit_glue {M : LongRun} {x : Pair} {b : Bool} {v1 v2 : Contract} {e1 e2 : Effort}
    (h1 : Abs M.δ (M.pr e1) (M.pay v1 e1)) (h2 : Abs M.δ (M.pr e2) (M.pay v2 e2)) (S : Pair) :
    Abs M.δ (M.pr (glue b e1 e2)) (M.pay (glue x v1 v2) (glue b e1 e2)) ∧
      M.profit S (glue x v1 v2) (glue b e1 e2) = S.mean (M.B.prob b) -
        (x.map M.h).mean (M.B.prob b) + M.δ * (M.B.prob b * M.profit S v1 e1 +
          (1 - M.B.prob b) * M.profit S v2 e2) := by
  have hbd : ∀ e : Effort, Abs M.δ (M.pr e) fun k => S.mean (M.B.prob (e k)) := by
    intro e
    refine abs_of_linear M.δ_pos.le M.δ_lt_one (LongRun.pr_isProb e)
      (a := max |S.mean (M.B.prob true)| |S.mean (M.B.prob false)|) (b := 0) fun k => ?_
    rw [zero_mul, add_zero]
    cases e k
    · exact le_max_right _ _
    · exact le_max_left _ _
  have a1 := (hbd e1).sub M.δ_pos.le (LongRun.pr_isProb e1) h1
  have a2 := (hbd e2).sub M.δ_pos.le (LongRun.pr_isProb e2) h2
  have hA : Abs M.δ (M.pr (glue b e1 e2)) fun k => S.mean (M.B.prob (glue b e1 e2 k)) -
      M.pay (glue x v1 v2) (glue b e1 e2) k :=
    Abs.of_after (p := M.pr (glue b e1 e2)) (f := fun k => S.mean (M.B.prob (glue b e1 e2 k)) -
      M.pay (glue x v1 v2) (glue b e1 e2) k) a1 a2
  exact ⟨Abs.of_after (p := M.pr (glue b e1 e2)) (f := M.pay (glue x v1 v2) (glue b e1 e2)) h1 h2,
    disc_succ M.δ_pos (LongRun.pr_isProb _) hA⟩

/-- The contract without effort in the first period, and with the optimal contract for the promise
`U - ψ` afterwards. -/
noncomputable def shirkFirst (B : Binary) (δ U : ℝ) : Contract :=
  glue (Pair.const ((1 - δ) * U + δ * B.psi)) (optimalContract B δ (U - B.psi))
    (optimalContract B δ (U - B.psi))

/-- The contract `shirkFirst` implements no effort in the first period and high effort afterwards,
against all strategies, gives the agent exactly `U`, and its profit differs from the value function
(8.73) by `effortThreshold - Δπ ΔS`. -/
theorem shirkFirst_spec (S : Pair) (U : ℝ) :
    let M := quadRun B r δ hr h0 h1
    M.Feasible U (shirkFirst B δ U) (glue false always always) ∧
      M.value (shirkFirst B δ U) (glue false always always) = U ∧
      M.profit S (shirkFirst B δ U) (glue false always always) =
        quadValue B r δ S U + (effortThreshold B r δ U - B.dp * (S.hi - S.lo)) := by
  intro M
  obtain ⟨a1, -, a3, a4, a5⟩ := optimalContract_spec (B := B) (hr := hr) (h0 := h0) (h1 := h1)
    (U - B.psi)
  have hglue := implements_glue (M := M) (x := Pair.const ((1 - δ) * U + δ * B.psi)) (b := false)
    a1 a1 (fun b' => by
      have e1 : M.value (optimalContract B δ (U - B.psi)) always = U - B.psi := a4
      rw [e1, Pair.mean_const, Pair.mean_const]
      have hψ := B.psi_pos
      change (1 - δ) * U + δ * B.psi - B.disutility b' + δ * (B.prob b' * (U - B.psi) +
        (1 - B.prob b') * (U - B.psi)) ≤ (1 - δ) * U + δ * B.psi - B.disutility false +
        δ * (B.prob false * (U - B.psi) + (1 - B.prob false) * (U - B.psi))
      cases b' <;> simp only [Binary.prob, Binary.disutility, Bool.false_eq_true, ↓reduceIte] <;>
        linarith)
  have hval : M.value (shirkFirst B δ U) (glue false always always) = U := by
    refine hglue.2.trans ?_
    have e1 : M.value (optimalContract B δ (U - B.psi)) always = U - B.psi := a4
    rw [e1, Pair.mean_const]
    change (1 - δ) * U + δ * B.psi - B.disutility false +
        δ * (B.prob false * (U - B.psi) + (1 - B.prob false) * (U - B.psi)) = U
    simp only [Binary.disutility, Bool.false_eq_true, ↓reduceIte]; ring
  obtain ⟨p1, p2⟩ := profit_glue (M := M) (x := Pair.const ((1 - δ) * U + δ * B.psi)) (b := false)
    a3 a3 S
  refine ⟨⟨fun k => ⟨Set.mem_univ _, Set.mem_univ _⟩, hglue.1, p1, hval.ge⟩, hval, ?_⟩
  have e2 : M.profit S (optimalContract B δ (U - B.psi)) always =
      quadValue B r δ S (U - B.psi) :=
    (LongRun.profit_always (M := M) (S := S) a3).trans
      (congrArg (fun x => S.mean B.p1 / (1 - δ) - x) a5)
  have e3 := shirk_gain (B := B) (r := r) h1 S U
  have e4 : M.profit S (shirkFirst B δ U) (glue false always always) =
      shirkValue B r δ S (Pair.const ((1 - δ) * U + δ * B.psi)) (U - B.psi) (U - B.psi) := by
    refine p2.trans ?_
    rw [e2]; rfl
  rw [e4]; linarith

/-- **Appendix 8.1 and footnote 11 are false as printed** (Laffont-Martimort, pp. 314 and 320: "as
soon as inducing effort in a static relationship is optimal under moral hazard, it remains optimal
at any period in an infinitely repeated relationship"). There are a technology, returns and a
quadratic utility for which inducing effort is strictly optimal in the static relationship, since
`Δπ ΔS` exceeds the static second-best cost of effort, but already at the start, with the
reservation utility zero, asking for no effort in the first period gives strictly more than the
optimal contract with high effort in every period. -/
theorem appendix_8_1_printed_false : ∃ (B : Binary) (S : Pair) (r δ : ℝ) (hr : 0 < r) (h0 : 0 < δ)
    (h1 : δ < 1), B.secondBestCost (quadUtility r hr) 0 - (quadUtility r hr).h 0 <
        B.dp * (S.hi - S.lo) ∧ (B.binding 0).InSet (quadUtility r hr).levels ∧
      ∃ v e, (quadRun B r δ hr h0 h1).Feasible 0 v e ∧
        ∀ w, (quadRun B r δ hr h0 h1).Feasible 0 w always →
          (quadRun B r δ hr h0 h1).profit S w always < (quadRun B r δ hr h0 h1).profit S v e := by
  let B : Binary := ⟨1 / 10, 9 / 10, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- the static cost is `1 + 1/2 + 9/128`, the dynamic threshold `1 + 1 - 1/4 + 9/256`
  let S : Pair := ⟨2, 0⟩
  have hdp : B.dp = 4 / 5 := by simp only [B, Binary.dp]; norm_num
  refine ⟨B, S, 1, 1 / 2, one_pos, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [hdp]
    simp only [Binary.secondBestCost, hdp, B, S, quadUtility]
    norm_num
  · simp only [Binary.binding, hdp, B, quadUtility, Pair.InSet, Set.mem_Ici]
    norm_num
  · obtain ⟨s1, -, s3⟩ := shirkFirst_spec (B := B) (r := 1) (δ := 1 / 2) (hr := one_pos)
      (h0 := by norm_num) (h1 := by norm_num) S 0
    refine ⟨_, _, s1, fun w hw => ?_⟩
    have hU : (0 : ℝ) ≤ 1 + 1 * (B.psi + (1 - 1 / 2) * 0) := by simp only [B]; norm_num
    obtain ⟨o1, -, -⟩ := equation_8_73 (B := B) (r := 1) (δ := 1 / 2) (hr := one_pos)
      (h0 := by norm_num) (h1 := by norm_num) hU S
    refine (o1.2 w hw).trans_lt ?_
    rw [quadValue_eq hU o1, s3]
    have : 0 < effortThreshold B 1 (1 / 2) 0 - B.dp * (S.hi - S.lo) := by
      rw [hdp]
      simp only [effortThreshold, hdp, B, S]
      norm_num
    linarith

/-- **High effort after every history is never optimal with a free choice of effort.** Whatever the
returns, the technology and the discount factor, some contract, with its effort strategy a best
reply, gives the agent `U` and the principal strictly more than the optimal contract with high
effort in every period: after enough successes the promise is so high that a period without effort
is better. -/
theorem claim_8_effort_not_always (S : Pair) (U : ℝ) :
    ∃ v e, (quadRun B r δ hr h0 h1).Feasible U v e ∧
      quadValue B r δ S U < (quadRun B r δ hr h0 h1).profit S v e := by
  set M := quadRun B r δ hr h0 h1 with hM
  have h1' := sub_pos.2 h1
  have hψ := B.psi_pos
  have hstep : 0 < shock B true := by
    simp only [shock, ↓reduceIte]; exact mul_pos (sub_pos.2 B.p1_lt_one) B.spread_pos
  -- replace the continuation after `n` successes
  have key : ∀ n : ℕ, ∀ U, B.dp * (S.hi - S.lo) < effortThreshold B r δ (U + n * shock B true) →
      ∃ v e, M.Implements v e ∧ Abs M.δ (M.pr e) (M.pay v e) ∧ M.value v e = U ∧
        quadValue B r δ S U < M.profit S v e := by
    intro n
    induction n with
    | zero =>
      intro U hU
      obtain ⟨s1, s2, s3⟩ := shirkFirst_spec (B := B) (hr := hr) (h0 := h0) (h1 := h1) S U
      refine ⟨_, _, s1.2.1, s1.2.2.1, s2, ?_⟩
      rw [Nat.cast_zero, zero_mul, add_zero] at hU
      rw [s3]; linarith
    | succ n ih =>
      intro U hU
      obtain ⟨v1, e1, i1, i2, i3, i4⟩ := ih (U + shock B true) (by
        rw [Nat.cast_succ] at hU
        have : U + shock B true + n * shock B true = U + (n + 1) * shock B true := by ring
        rw [this]; exact hU)
      obtain ⟨a1, -, a3, a4, a5⟩ := optimalContract_spec (B := B) (hr := hr) (h0 := h0) (h1 := h1)
        (U + shock B false)
      obtain ⟨sp1, sp2⟩ := optimalLevels_spec (B := B) (δ := δ) U
      have hd := B.dp_pos
      have hglue := implements_glue (M := M) (x := optimalLevels B δ U) (b := true) i1 a1
        (fun b' => by
          have e2 : M.value (optimalContract B δ (U + shock B false)) always =
              U + shock B false := a4
          rw [i3, e2]
          rw [eq_div_iff hd.ne'] at sp2
          change (optimalLevels B δ U).mean (B.prob b') - B.disutility b' +
              δ * (B.prob b' * (U + shock B true) + (1 - B.prob b') * (U + shock B false)) ≤
            (optimalLevels B δ U).mean (B.prob true) - B.disutility true +
              δ * (B.prob true * (U + shock B true) + (1 - B.prob true) * (U + shock B false))
          cases b' <;> simp only [Binary.prob, Binary.disutility, Bool.false_eq_true, ↓reduceIte,
            Pair.mean, le_refl]
          simp only [Binary.dp] at sp2
          linarith)
      obtain ⟨p1, p2⟩ := profit_glue (M := M) (x := optimalLevels B δ U) (b := true) i2 a3 S
      refine ⟨_, _, hglue.1, p1, ?_, ?_⟩
      · refine hglue.2.trans ?_
        have e2 : M.value (optimalContract B δ (U + shock B false)) always = U + shock B false := a4
        rw [i3, e2]
        change (optimalLevels B δ U).mean (B.prob true) - B.disutility true +
          δ * (B.prob true * (U + shock B true) + (1 - B.prob true) * (U + shock B false)) = U
        simp only [Binary.prob, Binary.disutility, ↓reduceIte, Pair.mean]
        linarith
      · rw [p2]
        have e2 : M.profit S (optimalContract B δ (U + shock B false)) always =
            quadValue B r δ S (U + shock B false) :=
          (LongRun.profit_always (M := M) (S := S) a3).trans
            (congrArg (fun x => S.mean B.p1 / (1 - δ) - x) a5)
        rw [e2]
        have b := quad_bellman (B := B) (r := r) h1 sp1
        rw [sp2] at b
        change _ < S.mean (B.prob true) - ((optimalLevels B δ U).map fun u =>
          u + r * u ^ 2 / 2).mean (B.prob true) + δ * (B.prob true * M.profit S v1 e1 +
            (1 - B.prob true) * quadValue B r δ S (U + shock B false))
        simp only [Binary.prob, ↓reduceIte]
        have k := mul_lt_mul_of_pos_left i4 (mul_pos h0 B.p1_pos)
        have e3 : ∀ W, quadValue B r δ S W = S.mean B.p1 / (1 - δ) - quadCost B r δ W :=
          fun _ => rfl
        have e4 : S.mean B.p1 / (1 - δ) = S.mean B.p1 + δ * (S.mean B.p1 / (1 - δ)) := by
          field_simp; ring
        rw [e3] at k
        rw [e3, e3]
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          add_zero] at b
        linarith
  -- the threshold is exceeded after enough successes
  have hc : 0 < (1 - δ) * (r * B.psi) * shock B true := mul_pos (mul_pos h1' (mul_pos hr hψ)) hstep
  obtain ⟨n, hn⟩ := exists_nat_gt ((B.dp * (S.hi - S.lo) - effortThreshold B r δ U) /
    ((1 - δ) * (r * B.psi) * shock B true))
  rw [div_lt_iff₀ hc] at hn
  obtain ⟨v, e, i1, i2, i3, i4⟩ := key n U (by
    have : effortThreshold B r δ (U + n * shock B true) = effortThreshold B r δ U +
        n * ((1 - δ) * (r * B.psi) * shock B true) := by unfold effortThreshold; ring
    rw [this]; linarith)
  exact ⟨v, e, ⟨fun k => ⟨Set.mem_univ _, Set.mem_univ _⟩, i1, i2, i3.ge⟩, i4⟩

/-! ### Proposition 8.5 with a free choice of effort -/

variable {h : ℝ → ℝ} {L : Set ℝ} {hc : ConvexOn ℝ L h} {m : ℝ}

/-- **An upper bound for every contract and every effort strategy.** If `h` lies above the line
through `h(ψ)` with slope `m ≥ 0`, the per-period profit is at most
`W* - (1 - δ) m U + max(0, m ψ - Δπ ΔS)`. -/
theorem claim_8_free_effort_bound (hm0 : 0 ≤ m) (hline : ∀ w ∈ L, h B.psi + m * (w - B.psi) ≤ h w)
    {e : Effort} (hv : (longRun B h L hc δ h0 h1).Feasible U v e) (S : Pair) :
    (1 - δ) * (longRun B h L hc δ h0 h1).profit S v e ≤ S.mean B.p1 - h B.psi -
      (1 - δ) * (m * U) + max 0 (m * B.psi - B.dp * (S.hi - S.lo)) := by
  set M := longRun B h L hc δ h0 h1 with hM
  obtain ⟨hL, ⟨hF, -⟩, hP, hU⟩ := hv
  have hp := LongRun.pr_isProb (M := M) e
  have h1' := sub_pos.2 h1
  set c := S.mean B.p1 - h B.psi + max 0 (m * B.psi - B.dp * (S.hi - S.lo)) with hcdef
  have a1 := abs_const h0.le h1 (M.pr e) c
  have a2 := hF.const_mul (-m)
  have a3 : Abs δ (M.pr e) fun k => S.mean (B.prob (e k)) := by
    refine abs_of_linear h0.le h1 hp (a := max |S.mean (B.prob true)| |S.mean (B.prob false)|)
      (b := 0) fun k => ?_
    rw [zero_mul, add_zero]
    cases e k
    · exact le_max_right _ _
    · exact le_max_left _ _
  have hmono := disc_mono h0.le hp (a3.sub h0.le hp hP) (a1.add h0.le hp a2) fun k => by
    have hpr := B.prob_mem (e k)
    have k1 := mul_le_mul_of_nonneg_left (hline _ (hL k).1) hpr.1
    have k2 := mul_le_mul_of_nonneg_left (hline _ (hL k).2) (sub_pos.2 hpr.2).le
    have e1 : M.pay v e k = B.prob (e k) * h (v k).hi + (1 - B.prob (e k)) * h (v k).lo := rfl
    have e2 : M.flow v e k = B.prob (e k) * (v k).hi + (1 - B.prob (e k)) * (v k).lo -
        B.disutility (e k) := rfl
    have g1 := le_max_left 0 (m * B.psi - B.dp * (S.hi - S.lo))
    have g2 := le_max_right 0 (m * B.psi - B.dp * (S.hi - S.lo))
    have e3 : S.mean (B.prob (e k)) + m * (B.psi - B.disutility (e k)) ≤
        S.mean B.p1 + max 0 (m * B.psi - B.dp * (S.hi - S.lo)) := by
      cases e k <;> simp only [Binary.prob, Binary.disutility, Bool.false_eq_true, ↓reduceIte]
      · have : S.mean B.p0 = S.mean B.p1 - B.dp * (S.hi - S.lo) := by
          simp only [Pair.mean, Binary.dp]; ring
        rw [this]; linarith
      · linarith
    rw [e1, e2, hcdef]
    linarith
  rw [disc_add h0.le hp a1 a2, disc_const h0.le h1, disc_const_mul] at hmono
  have e1 : disc δ (M.pr e) (M.flow v e) = M.value v e := rfl
  have e2 : disc δ (M.pr e) (fun k => S.mean (B.prob (e k)) - M.pay v e k) = M.profit S v e := rfl
  rw [e1, e2] at hmono
  have k1 := mul_le_mul_of_nonneg_left hmono h1'.le
  have k2 := mul_le_mul_of_nonneg_left hU (mul_nonneg h1'.le hm0)
  have k3 : (1 - δ) * (c / (1 - δ) + -m * M.value v e) = c - (1 - δ) * m * M.value v e := by
    rw [mul_add, mul_div_cancel₀ _ h1'.ne']; ring
  rw [k3] at k1
  linarith

/-- **Proposition 8.5 when the principal also chooses the effort strategy.** If
`Δπ (S̄ - S̲) ≥ ψ h'(ψ)`, then as `δ` goes to one the largest per-period profit over **all**
contracts and all effort strategies that they implement converges to the first best `W*` with high
effort, uniformly over bounded promises, and contracts with high effort in every period come
arbitrarily close to it. -/
theorem proposition_8_5_free_effort (B : Binary) (hc : ConvexOn ℝ L h) (hm : HasDerivAt h m B.psi)
    (hm0 : 0 ≤ m) (hi : (B.binding 0).InSet (interior L)) (S : Pair)
    (hS : B.psi * m ≤ B.dp * (S.hi - S.lo)) {ε : ℝ} (hε : 0 < ε) {K : ℝ} (hK : 0 ≤ K) :
    ∃ d, 0 < d ∧ ∀ δ (h0 : 0 < δ) (h1 : δ < 1), 1 - d < δ → ∀ U, |U| ≤ K →
      (∀ v e, (longRun B h L hc δ h0 h1).Feasible U v e →
        (1 - δ) * (longRun B h L hc δ h0 h1).profit S v e ≤ S.mean B.p1 - h B.psi + ε) ∧
      ∃ v, (longRun B h L hc δ h0 h1).Feasible U v always ∧
        S.mean B.p1 - h B.psi - ε ≤ (1 - δ) * (longRun B h L hc δ h0 h1).profit S v always := by
  obtain ⟨d, hd, H⟩ := proposition_8_5 B hc hm hm0 hi S hε hK
  have a1 := mul_pos B.p1_pos B.spread_pos
  have a2 := mul_pos (sub_pos.2 B.p1_lt_one) B.spread_pos
  have hψ : B.psi ∈ L := by
    refine hc.1.ordConnected.out (interior_subset hi.2) (interior_subset hi.1) ⟨?_, ?_⟩ <;>
      simp only [Binary.binding] <;> linarith
  have hline := line_le hc hψ hm
  have hmK := mul_nonneg hm0 hK
  refine ⟨min d (ε / (m * K + 1)), lt_min hd (div_pos hε (by linarith)),
    fun δ h0 h1 hδ U hU => ⟨fun v e hv => ?_, (H δ h0 h1 ?_ U hU).2.1⟩⟩
  · have h1' := sub_pos.2 h1
    have k := claim_8_free_effort_bound hm0 hline hv S
    rw [max_eq_left (by linarith)] at k
    have k1 : 1 - δ ≤ ε / (m * K + 1) := by
      have := min_le_right d (ε / (m * K + 1)); linarith
    rw [le_div_iff₀ (by linarith)] at k1
    have k2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_le.1 hU).1 hm0) h1'.le
    linarith
  · have := min_le_left d (ε / (m * K + 1)); linarith

end Incentives.FullCommitment
