/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazard.Model

/-!
# Risk neutrality and first-best implementation

Laffont and Martimort, Section 4.3 (pp. 154-156). With a risk-neutral agent and unrestricted
transfers moral hazard costs nothing.

* `Binary.binding`: the utility levels at which the incentive and participation constraints both
  bind; for a risk-neutral agent these are the transfers (4.12)-(4.13), and Section 4.5 uses the
  same levels.
* `rn_cost_min_iff`: **all** optimal contracts: expected payment `ψ` and spread at least `ψ / Δπ`.
* `proposition_4_1`: the first-best effort is implemented at the first-best payoff.
* `remark_4_2_residual_claimant`: selling the firm to the agent is optimal, with strict incentives.

Remark 1 (p. 155) compares with Section 2.12 and is verbal.
-/

namespace Incentives.MoralHazard

namespace Binary

variable {B : Binary}

/-- The pair of utility levels at which the incentive constraint and the participation constraint
(with reservation utility `U0`) both bind (pp. 154 and 160-161). -/
noncomputable def binding (B : Binary) (U0 : ℝ) : Pair :=
  ⟨U0 + B.psi + (1 - B.p1) * (B.psi / B.dp), U0 + B.psi - B.p1 * (B.psi / B.dp)⟩

/-- `ψ / Δπ > 0`: the utility spread needed to induce effort. -/
theorem spread_pos (B : Binary) : 0 < B.psi / B.dp := div_pos B.psi_pos B.dp_pos

theorem binding_mean (B : Binary) (U0 : ℝ) : (B.binding U0).mean B.p1 = U0 + B.psi := by
  simp only [binding, Pair.mean]; ring

theorem binding_spread (B : Binary) (U0 : ℝ) :
    (B.binding U0).hi - (B.binding U0).lo = B.psi / B.dp := by
  simp only [binding]; ring

theorem dp_mul_spread (B : Binary) : B.dp * (B.psi / B.dp) = B.psi :=
  mul_div_cancel₀ _ B.dp_pos.ne'

/-- **(4.12)-(4.13)** (pp. 154-155) in the book's form: `(1 - π₀) ψ / Δπ` after the high output
and `-π₀ ψ / Δπ` after the low one (plus `U₀`). -/
theorem binding_eq (B : Binary) (U0 : ℝ) :
    B.binding U0 = ⟨U0 + (1 - B.p0) / B.dp * B.psi, U0 + -(B.p0 / B.dp) * B.psi⟩ := by
  have h : (B.p1 - B.p0) * (B.psi / B.dp) = B.psi := B.dp_mul_spread
  have e1 : (1 - B.p0) / B.dp * B.psi = (1 - B.p0) * (B.psi / B.dp) := by ring
  have e2 : -(B.p0 / B.dp) * B.psi = -B.p0 * (B.psi / B.dp) := by ring
  rw [e1, e2]
  ext
  · simp only [binding]; linear_combination -h
  · simp only [binding]; linear_combination -h

/-- **The two constraints with equality have exactly one solution** (p. 154, "solving (4.10) and
(4.11) with equalities"). -/
theorem binding_unique {U0 : ℝ} {v : Pair} (h1 : v.mean B.p0 = v.mean B.p1 - B.psi)
    (h2 : v.mean B.p1 - B.psi = U0) : v = B.binding U0 := by
  have hs : B.dp * (v.hi - v.lo) = B.psi := by
    have := v.mean_sub_mean B.p1 B.p0; unfold dp; linarith
  have hsp : v.hi - v.lo = B.psi / B.dp := by
    rw [eq_div_iff B.dp_pos.ne']; linarith
  have hm : v.mean B.p1 = v.lo + B.p1 * (v.hi - v.lo) := by unfold Pair.mean; ring
  ext
  · simp only [binding]; rw [← hsp]; linarith
  · simp only [binding]; rw [← hsp]; linarith

/-- The binding levels satisfy both constraints with equality. -/
theorem binding_constraints (B : Binary) (U0 : ℝ) :
    (B.binding U0).mean B.p0 = (B.binding U0).mean B.p1 - B.psi ∧
      (B.binding U0).mean B.p1 - B.psi = U0 := by
  have h1 := (B.binding U0).mean_sub_mean B.p1 B.p0
  have h2 := B.dp_mul_spread
  rw [binding_spread] at h1
  unfold dp at h2
  refine ⟨by unfold dp at h1; linarith, by rw [binding_mean]; ring⟩

end Binary

open Binary in
/-- The constraints (4.10)-(4.11) (p. 154) of the risk-neutral agent: a spread of at least
`ψ / Δπ` and an expected payment of at least `U₀ + ψ`. -/
theorem rn_feasible_iff {B : Binary} {U0 : ℝ} {c : Pair} :
    B.IncentiveFeasible riskNeutral U0 c ↔
      B.psi / B.dp ≤ c.hi - c.lo ∧ U0 + B.psi ≤ c.mean B.p1 := by
  have h : c.map riskNeutral.u = c := rfl
  unfold IncentiveFeasible IC PC
  rw [h, level_ic_iff]
  exact ⟨fun hc => ⟨hc.2.1, by linarith [hc.2.2]⟩,
    fun hc => ⟨⟨Set.mem_univ _, Set.mem_univ _⟩, hc.1, by linarith [hc.2]⟩⟩

/-- **The transfers (4.12)-(4.13) are optimal** (p. 155): among all contracts inducing effort
from a risk-neutral agent they have the least expected payment, which is the disutility of effort
(plus `U₀`). -/
theorem rn_binding_cost_min (B : Binary) (U0 : ℝ) :
    B.IsCostMin riskNeutral U0 (B.binding U0) ∧ (B.binding U0).mean B.p1 = U0 + B.psi := by
  refine ⟨⟨rn_feasible_iff.2 ⟨(B.binding_spread U0).ge, (B.binding_mean U0).ge⟩, fun c' hc' => ?_⟩,
    B.binding_mean U0⟩
  rw [Binary.binding_mean]
  exact (rn_feasible_iff.1 hc').2

/-- **All optimal contracts with a risk-neutral agent** (pp. 154-156): the participation constraint
binds and the spread is at least `ψ / Δπ`. The optimum is not unique (Remark 2). -/
theorem rn_cost_min_iff {B : Binary} {U0 : ℝ} {c : Pair} :
    B.IsCostMin riskNeutral U0 c ↔
      B.psi / B.dp ≤ c.hi - c.lo ∧ c.mean B.p1 = U0 + B.psi := by
  obtain ⟨h1, h2⟩ := rn_binding_cost_min B U0
  constructor
  · intro h
    have hf := rn_feasible_iff.1 h.1
    exact ⟨hf.1, le_antisymm (h2 ▸ h.2 _ h1.1) hf.2⟩
  · intro h
    refine ⟨rn_feasible_iff.2 ⟨h.1, h.2.ge⟩, fun c' hc' => ?_⟩
    rw [h.2]; exact (rn_feasible_iff.1 hc').2

/-- **The transfers (4.12)-(4.13)** (pp. 154-155) and the net utilities of p. 155: the agent is
rewarded, `t̄* - ψ = (1 - π₁) ψ / Δπ > 0`, after the high output, and punished,
`t̲* - ψ = -π₁ ψ / Δπ < 0`, after the low one; the gain from effort `Δπ (t̄* - t̲*)` is `ψ`. -/
theorem equation_4_12_4_13 (B : Binary) :
    (B.binding 0).lo = -(B.p0 / B.dp) * B.psi ∧ (B.binding 0).hi = (1 - B.p0) / B.dp * B.psi ∧
    (B.binding 0).hi - B.psi = (1 - B.p1) / B.dp * B.psi ∧ 0 < (B.binding 0).hi - B.psi ∧
    (B.binding 0).lo - B.psi = -(B.p1 / B.dp) * B.psi ∧ (B.binding 0).lo - B.psi < 0 ∧
    B.dp * ((B.binding 0).hi - (B.binding 0).lo) = B.psi := by
  have h := B.binding_eq 0
  have hs := B.spread_pos
  have e1 : (B.binding 0).hi - B.psi = (1 - B.p1) / B.dp * B.psi := by
    simp only [Binary.binding]; ring
  have e2 : (B.binding 0).lo - B.psi = -(B.p1 / B.dp) * B.psi := by
    simp only [Binary.binding]; ring
  refine ⟨by rw [h]; simp, by rw [h]; simp, e1, ?_, e2, ?_, by
    rw [B.binding_spread, B.dp_mul_spread]⟩
  · rw [e1, show (1 - B.p1) / B.dp * B.psi = (1 - B.p1) * (B.psi / B.dp) by ring]
    exact mul_pos (sub_pos.2 B.p1_lt_one) hs
  · rw [e2, show -(B.p1 / B.dp) * B.psi = -(B.p1 * (B.psi / B.dp)) by ring]
    exact neg_neg_of_pos (mul_pos B.p1_pos hs)

/-- **Proposition 4.1** (Laffont-Martimort, p. 155). With a risk-neutral agent moral hazard has no
cost. For all returns `S`, an effort level is optimal when effort is unobservable exactly when it is
optimal when effort is verifiable; an optimal effort and contract exist; and the principal's payoff
is the same in the two cases. -/
theorem proposition_4_1 (B : Binary) (U0 : ℝ) (S : Pair) :
    (∀ e, (∃ c, B.IsSecondBest riskNeutral U0 S e c) ↔ ∃ c, B.IsFirstBest riskNeutral U0 S e c) ∧
    (∃ e c, B.IsSecondBest riskNeutral U0 S e c) ∧
    ∀ e c e' c', B.IsSecondBest riskNeutral U0 S e c → B.IsFirstBest riskNeutral U0 S e' c' →
      B.profit S e c = B.profit S e' c' := by
  have m0 : U0 ∈ riskNeutral.levels := Set.mem_univ _
  have m1 : U0 + B.psi ∈ riskNeutral.levels := Set.mem_univ _
  obtain ⟨hmin, hcost⟩ := rn_binding_cost_min B U0
  obtain ⟨s1, s2, s3, s4⟩ := Binary.second_best_effort m0 hmin S
  obtain ⟨-, -, f1, f2⟩ := Binary.first_best_effort (B := B) m0 m1 S
  rw [hcost] at s1 s2 s3 s4
  have key : ∀ e, (∃ c, B.IsSecondBest riskNeutral U0 S e c) ↔
      ∃ c, B.IsFirstBest riskNeutral U0 S e c := by
    intro e; cases e
    · exact s2.trans f2.symm
    · exact s1.trans f1.symm
  refine ⟨key, ?_, fun e c e' c' h h' => ?_⟩
  · rcases le_total (U0 + B.psi - riskNeutral.h U0) (B.benefit S) with h | h
    · exact ⟨true, _, s3 h⟩
    · exact ⟨false, _, s4 h⟩
  · refine le_antisymm (h'.2 e c ⟨h.1.1, h.1.2.2⟩) ?_
    obtain ⟨c'', hc''⟩ := (key e').2 ⟨c', h'⟩
    have e1 := hc''.cost_min
    refine le_trans ?_ (h.2 e' c'' hc''.1)
    -- the unobservable-effort contract for `e'` costs no more than the verifiable one
    rw [Binary.profit_eq, Binary.profit_eq]
    have h2 : c''.mean (B.prob e') ≤ U0 + B.disutility e' := by
      cases e'
      · have := e1 _ (Binary.induces_false_cost (B := B) m0).1
        simpa [Binary.disutility, riskNeutral] using this
      · have := e1 _ ((B.induces_true_iff _ _ _).2 hmin.1)
        change _ ≤ (B.binding U0).mean B.p1 at this
        rw [hcost] at this
        simpa [Binary.disutility] using this
    have h3 : U0 + B.disutility e' ≤ c'.mean (B.prob e') :=
      (Binary.accepts_cost (B := B) (U := riskNeutral) (Set.mem_univ _)).2 c' h'.1
    linarith

/-- The up-front payment `T* = π₁ S̄ + (1 - π₁) S̲ - ψ` of p. 156. -/
def Binary.salePrice (B : Binary) (S : Pair) : ℝ := S.mean B.p1 - B.psi

/-- **Remark 2 and (4.14)** (pp. 155-156). If effort is strictly valuable in the first best,
`Δπ ΔS > ψ`, the contract that makes the agent residual claimant, `t = S - T*`, gives strict
incentives, leaves the agent no rent, and is optimal among all contracts inducing effort. The
principal's payoff is the sale price `T*` whatever the output. -/
theorem remark_4_2_residual_claimant (B : Binary) (S : Pair) (hS : B.psi < B.benefit S) :
    let c : Pair := ⟨S.hi - B.salePrice S, S.lo - B.salePrice S⟩
    B.dp * (c.hi - c.lo) = B.benefit S ∧ c.mean B.p0 < c.mean B.p1 - B.psi ∧
      c.mean B.p1 - B.psi = 0 ∧ B.IsCostMin riskNeutral 0 c ∧
      B.IsSecondBest riskNeutral 0 S true c ∧
      S.hi - c.hi = B.salePrice S ∧ S.lo - c.lo = B.salePrice S := by
  intro c
  have hsp : c.hi - c.lo = S.hi - S.lo := by simp only [c]; ring
  have hd : B.dp * (c.hi - c.lo) = B.benefit S := by rw [hsp]; rfl
  have hm : c.mean B.p1 = B.psi := by
    simp only [c, Pair.mean, Binary.salePrice]; ring
  have hmin : B.IsCostMin riskNeutral 0 c := by
    refine rn_cost_min_iff.2 ⟨?_, by rw [hm]; ring⟩
    rw [div_le_iff₀ B.dp_pos]; linarith
  refine ⟨hd, ?_, by linarith, hmin, ?_, by simp only [c]; ring, by simp only [c]; ring⟩
  · have := c.mean_sub_mean B.p1 B.p0
    unfold Binary.dp at hd; linarith
  · refine (Binary.second_best_effort (Set.mem_univ _) hmin S).2.2.1 ?_
    rw [hm]; simp only [riskNeutral, id]; linarith

end Incentives.MoralHazard
