/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMixedModels.EffortThenScreening
import IncentivesNonVerifiability.ExPostBargaining

/-!
# The hold-up problem with a nonverifiable state (Section 9.5.2)

Laffont and Martimort, pp. 344-346. Principal and agent both learn the state before they bargain
over the gains from trade; nothing is contracted before the agent invests.

* `claim_9_bargained_shares`: with the Nash solution each party gets half of the first-best surplus.
* `equation_9_41`: when the agent invests, for any bargaining share `s`.
* `proposition_9_5`: under-investment, and for which disutilities it occurs.
* `claim_9_residual_agent`: no under-investment if the agent has all the bargaining power.
* `equation_9_42`, `claim_9_status_quo`: the contract `(t₀, q₀)` that solves the hold-up problem.
* `claim_9_principal_investment_printed_false`: this contract does not induce the principal to
  invest efficiently.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction Incentives.MoralHazard Incentives.NonVerifiability
open Incentives.MixedModels (sqrtMixed)

namespace MixedModel

variable (M : Incentives.MixedModels.MixedModel)

/-- The first-best surplus `W*` at the low cost. -/
noncomputable def bestL : ℝ := M.surplusL M.qL

/-- The first-best surplus `W̄*` at the high cost. -/
noncomputable def bestH : ℝ := M.surplusH M.qH

/-- The expected first-best surplus at the effort `e`. -/
noncomputable def expectedBest (e : Bool) : ℝ :=
  M.effort.prob e * bestL M + (1 - M.effort.prob e) * bestH M

/-- The agent's expected utility at the effort `e` when he gets the share `s` of the surplus in the
ex post bargaining (Laffont-Martimort, p. 345, with `s = 1/2`). -/
noncomputable def bargainValue (s : ℝ) (e : Bool) : ℝ :=
  s * expectedBest M e - M.effort.disutility e

/-- Effort is undersupplied: it is socially optimal, but the agent prefers not to exert it. -/
def UnderInvestment (s : ℝ) : Prop :=
  M.EffortEfficient ∧ bargainValue M s true < bargainValue M s false

/-- The same model with the disutility `ψ` of effort. -/
def withPsi (ψ : ℝ) (h : 0 < ψ) : Incentives.MixedModels.MixedModel :=
  { M with effort := { M.effort with psi := ψ, psi_pos := h } }

variable {M}

/-- **p. 345** (Laffont-Martimort): with the Nash bargaining solution (6.1)-(6.3) the agent gets
half of the first-best surplus in each state, so his expected utility is `bargainValue M (1/2)`. -/
theorem claim_9_bargained_shares {tL qL' tH qH' : ℝ}
    (hL : IsRational M.base M.θL qL' tL ∧ ∀ q t, IsRational M.base M.θL q t →
      (M.S q - t) * (t - M.θL * q) ≤ (M.S qL' - tL) * (tL - M.θL * qL'))
    (hH : IsRational M.base M.θH qH' tH ∧ ∀ q t, IsRational M.base M.θH q t →
      (M.S q - t) * (t - M.θH * q) ≤ (M.S qH' - tH) * (tH - M.θH * qH')) (e : Bool) :
    M.effort.prob e * (tL - M.θL * qL') + (1 - M.effort.prob e) * (tH - M.θH * qH') -
        M.effort.disutility e = bargainValue M (1 / 2) e ∧
      M.effort.prob e * (M.S qL' - tL) + (1 - M.effort.prob e) * (M.S qH' - tH) =
        1 / 2 * expectedBest M e := by
  obtain ⟨a1, a2⟩ := (equation_6_1_2 (M := M.base) (θ := M.θL) le_rfl).1 hL
  obtain ⟨b1, b2⟩ := (equation_6_1_2 (M := M.base) (θ := M.θH) M.θ_lt.le).1 hH
  have e1 : qL' = M.qL := a1
  have e2 : qH' = M.qH := b1
  have e3 : tL = (M.S M.qL + M.θL * M.qL) / 2 := a2
  have e4 : tH = (M.S M.qH + M.θH * M.qH) / 2 := b2
  simp only [bargainValue, expectedBest, bestL, bestH, Incentives.MixedModels.MixedModel.surplusL,
    Incentives.MixedModels.MixedModel.surplusH, e1, e2, e3, e4]
  constructor <;> ring

theorem bargainValue_diff (s : ℝ) : bargainValue M s true - bargainValue M s false =
    s * (M.effort.dp * (bestL M - bestH M)) - M.effort.psi := by
  simp only [bargainValue, expectedBest, Binary.prob, Binary.disutility, Binary.dp, ↓reduceIte,
    Bool.false_eq_true]
  ring

/-- **(9.41)** (Laffont-Martimort, p. 345): with the share `s` the agent strictly prefers to invest
iff `s Δν (W* - W̄*) > ψ`. The book has `s = 1/2`. -/
theorem equation_9_41 (s : ℝ) : (bargainValue M s false < bargainValue M s true ↔
      M.effort.psi < s * (M.effort.dp * (bestL M - bestH M))) ∧
    (bargainValue M s true < bargainValue M s false ↔
      s * (M.effort.dp * (bestL M - bestH M)) < M.effort.psi) := by
  have h := bargainValue_diff (M := M) s
  constructor <;> constructor <;> intro h1 <;> linarith

/-- **Proposition 9.5** (Laffont-Martimort, p. 345). The agent under-invests iff
`s Δν (W* - W̄*) < ψ < Δν (W* - W̄*)`. For every share `s < 1` there are disutilities `ψ` with this
property whenever `W* > W̄*`; for the Nash solution, `s = 1/2`, for example. -/
theorem proposition_9_5 {s : ℝ} (hs : s < 1) :
    (UnderInvestment M s ↔ s * (M.effort.dp * (bestL M - bestH M)) < M.effort.psi ∧
      M.effort.psi < M.effort.dp * (bestL M - bestH M)) ∧
    (bestH M < bestL M → ∃ ψ, ∃ h : 0 < ψ, UnderInvestment (withPsi M ψ h) s) := by
  have key : ∀ N : Incentives.MixedModels.MixedModel, UnderInvestment N s ↔
      s * (N.effort.dp * (bestL N - bestH N)) < N.effort.psi ∧
        N.effort.psi < N.effort.dp * (bestL N - bestH N) := fun N => by
    rw [UnderInvestment, (equation_9_41 (M := N) s).2, and_comm]; rfl
  refine ⟨key M, fun hW => ?_⟩
  have h1 := mul_pos M.effort.dp_pos (sub_pos.2 hW)
  set G := M.effort.dp * (bestL M - bestH M) with hG
  have h2 : max 0 (s * G) < G := max_lt h1 (by nlinarith)
  have h3 : 0 < (max 0 (s * G) + G) / 2 := by linarith [le_max_left 0 (s * G)]
  refine ⟨_, h3, (key _).2 ⟨?_, ?_⟩⟩
  · change s * G < (max 0 (s * G) + G) / 2
    linarith [le_max_right 0 (s * G)]
  · change (max 0 (s * G) + G) / 2 < G
    linarith

/-- **Remark, first solution** (Laffont-Martimort, p. 345): if the agent has all the bargaining
power, his incentives are the social ones, and he invests iff this is efficient. -/
theorem claim_9_residual_agent : ¬ UnderInvestment M 1 ∧
    (bargainValue M 1 false < bargainValue M 1 true ↔ M.EffortEfficient) := by
  have h : bargainValue M 1 false < bargainValue M 1 true ↔ M.EffortEfficient := by
    rw [(equation_9_41 (M := M) 1).1, one_mul]; rfl
  exact ⟨fun ⟨h1, h2⟩ => absurd (h.2 h1) h2.not_gt, h⟩

/-- **(9.42)** (Laffont-Martimort, pp. 345-346). In the state `θ`, given the status quo `(t₀, q₀)`,
the principal's problem has exactly one solution: the first-best output with a payment that makes
(9.42) bind. The agent's payoff is that of the status quo. -/
theorem equation_9_42 {θ t0 q0 : ℝ} (hθ : M.θL ≤ θ) (o : ℝ × ℝ) :
    IsBest (fun o : ℝ × ℝ => 0 ≤ o.1 ∧ o.2 - θ * o.1 ≥ t0 - θ * q0) (fun o => M.S o.1 - o.2) o ↔
      o = (output M.S θ, θ * output M.S θ + (t0 - θ * q0)) := by
  have hs : OutputMax (fun x => M.S x - θ * x) (output M.S θ) := firstBest_spec (M := M.base) hθ
  have hf : (fun o : ℝ × ℝ => 0 ≤ o.1 ∧ o.2 - θ * o.1 ≥ t0 - θ * q0)
      (output M.S θ, θ * output M.S θ + (t0 - θ * q0)) := ⟨hs.1, by simp only; linarith⟩
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h4 := h3 _ hf
    have h5 := hs.2 _ h1
    simp only at h4 h5
    have h6 : o.1 = output M.S θ := by
      by_contra hne
      have := (M.surplus.net θ).max_strict hs h1 hne
      linarith
    rw [h6] at h2 h4
    exact Prod.ext h6 (by simp only; linarith)
  · rintro rfl
    refine ⟨hf, fun o ho => ?_⟩
    have := hs.2 _ ho.1
    simp only at this ⊢
    linarith [ho.2]

variable (M)

/-- The status quo output of p. 346: `Δν Δθ q₀ = ψ`. -/
noncomputable def statusOutput : ℝ := M.reward / M.Δθ

/-- The status quo transfer of p. 346: `t₀ = (ν₁ θL + (1 - ν₁) θH) q₀ + ψ`. -/
noncomputable def statusTransfer : ℝ :=
  (M.effort.p1 * M.θL + (1 - M.effort.p1) * M.θH) * statusOutput M + M.effort.psi

/-- The agent's expected utility when the status quo `(t₀, q₀)` is renegotiated ex post by a
principal with all the bargaining power. -/
def statusAgent (t0 q0 : ℝ) (e : Bool) : ℝ :=
  M.effort.prob e * (t0 - M.θL * q0) + (1 - M.effort.prob e) * (t0 - M.θH * q0) -
    M.effort.disutility e

/-- The principal's expected payoff in the same situation when the probability of the low cost is
`b`. -/
noncomputable def statusPrincipal (t0 q0 b : ℝ) : ℝ :=
  b * (bestL M - (t0 - M.θL * q0)) + (1 - b) * (bestH M - (t0 - M.θH * q0))

variable {M}

/-- **Remark, second solution** (Laffont-Martimort, pp. 345-346). The agent's gain from effort is
`Δν Δθ q₀ - ψ`, whatever `t₀`. At the status quo of the book he is indifferent, so that exerting
effort is optimal for him, his expected utility is zero, and the principal gets the first-best
payoff `ν₁ W* + (1 - ν₁) W̄* - ψ`. With a slightly larger `q₀` effort is strictly optimal. -/
theorem claim_9_status_quo :
    (∀ t0 q0, statusAgent M t0 q0 true - statusAgent M t0 q0 false =
      M.effort.dp * (M.Δθ * q0) - M.effort.psi) ∧
    M.effort.dp * (M.Δθ * statusOutput M) = M.effort.psi ∧
    statusAgent M (statusTransfer M) (statusOutput M) true = 0 ∧
    statusAgent M (statusTransfer M) (statusOutput M) false = 0 ∧
    statusPrincipal M (statusTransfer M) (statusOutput M) M.effort.p1 = M.firstBestValue ∧
    ∀ t0 q0, statusOutput M < q0 → statusAgent M t0 q0 false < statusAgent M t0 q0 true := by
  have h1 : ∀ t0 q0, statusAgent M t0 q0 true - statusAgent M t0 q0 false =
      M.effort.dp * (M.Δθ * q0) - M.effort.psi := by
    intro t0 q0
    simp only [statusAgent, Binary.prob, Binary.disutility, Binary.dp, ↓reduceIte,
      Bool.false_eq_true, Incentives.MixedModels.MixedModel.Δθ]
    ring
  have h2 : M.effort.dp * (M.Δθ * statusOutput M) = M.effort.psi := by
    rw [statusOutput, mul_div_cancel₀ _ M.Δθ_pos.ne', M.dp_mul_reward]
  have h3 : statusAgent M (statusTransfer M) (statusOutput M) true = 0 := by
    simp only [statusAgent, statusTransfer, Binary.prob, Binary.disutility, ↓reduceIte]
    ring
  refine ⟨h1, h2, h3, ?_, ?_, fun t0 q0 h => ?_⟩
  · have := h1 (statusTransfer M) (statusOutput M)
    linarith
  · simp only [statusPrincipal, statusTransfer, Incentives.MixedModels.MixedModel.firstBestValue,
      bestL, bestH]
    ring
  · have h4 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h M.Δθ_pos) M.effort.dp_pos
    linarith [h1 t0 q0]

/-- **"This procedure would also induce him to invest efficiently" is false** (Laffont-Martimort,
p. 346) once `(t₀, q₀)` is fixed before the principal invests. If his investment raises the
probability of the low cost by `x`, the social gain is `x (W* - W̄*)`, but he gains only
`x (W* - W̄* - Δθ q₀)`, since the agent's status quo payoff rises as well. So whenever `W* > W̄*`
and `q₀ > 0`, there are costs of investment at which investing is efficient but unprofitable for
the principal. -/
theorem claim_9_principal_investment_printed_false {t0 q0 : ℝ} (hq : 0 < q0)
    (hW : bestH M < bestL M) :
    (∀ b x, statusPrincipal M t0 q0 (b + x) - statusPrincipal M t0 q0 b =
      x * (bestL M - bestH M - M.Δθ * q0)) ∧
    ∀ b x, 0 < x → ∃ k, 0 < k ∧ k < x * (bestL M - bestH M) ∧
      statusPrincipal M t0 q0 (b + x) - k < statusPrincipal M t0 q0 b := by
  have h : ∀ b x, statusPrincipal M t0 q0 (b + x) - statusPrincipal M t0 q0 b =
      x * (bestL M - bestH M - M.Δθ * q0) := by
    intro b x
    simp only [statusPrincipal, Incentives.MixedModels.MixedModel.Δθ]
    ring
  refine ⟨h, fun b x hx => ?_⟩
  have h1 := mul_pos hx (sub_pos.2 hW)
  have h2 := mul_pos hx (mul_pos M.Δθ_pos hq)
  set G := x * (bestL M - bestH M) with hG
  set L := x * (M.Δθ * q0) with hL
  have h3 : max 0 (G - L) < G := max_lt h1 (by linarith)
  refine ⟨(max 0 (G - L) + G) / 2, by linarith [le_max_left 0 (G - L)], by linarith, ?_⟩
  have h4 := h b x
  have h5 : x * (bestL M - bestH M - M.Δθ * q0) = G - L := by rw [hG, hL]; ring
  linarith [le_max_right 0 (G - L)]

/-- In the example of Section 7.3.3 `W* = 1 > W̄* = 1/2`, so the hypothesis of `proposition_9_5` and
`claim_9_principal_investment_printed_false` holds. With `ψ = 1/10` the agent under-invests at the
Nash solution. -/
theorem underInvestment_instance (ψ : ℝ) (h : 0 < ψ) :
    bestL (sqrtMixed ψ h) = 1 ∧ bestH (sqrtMixed ψ h) = 1 / 2 ∧
      UnderInvestment (sqrtMixed (1 / 10) (by norm_num)) (1 / 2) := by
  have key : ∀ (ψ : ℝ) (h : 0 < ψ), bestL (sqrtMixed ψ h) = 1 ∧ bestH (sqrtMixed ψ h) = 1 / 2 := by
    intro ψ h
    obtain ⟨v1, v2, -, -, -, v6, v7, -⟩ := Incentives.MixedModels.MixedModel.sqrtMixed_values h
    exact ⟨by rw [bestL, v1, v6], by rw [bestH, v2, v7]⟩
  refine ⟨(key ψ h).1, (key ψ h).2, (proposition_9_5 (by norm_num)).1.2 ?_⟩
  rw [(key _ _).1, (key _ _).2]
  simp only [sqrtMixed, Binary.dp]
  norm_num

end MixedModel

end Incentives.LimitsExtensions
