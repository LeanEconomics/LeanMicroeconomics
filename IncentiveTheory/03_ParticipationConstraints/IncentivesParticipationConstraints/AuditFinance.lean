/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesParticipationConstraints.Audits

/-!
# Financial contracting and the threat of termination

Laffont and Martimort, Sections 3.7.3 and 3.7.4 (pp. 131-135). A cashless borrower privately
observes a profit `θ̄` (probability `ν`) or `θ < θ̄`.

* `claim_3_financial_optimal_iff`: the optimal contract with costly state verification and
  endogenous punishments (3.98)-(3.100).
* `RefinanceFeasible`: (3.101)-(3.106). `claim_3_termination_bound`: the reduced program (P');
  `claim_3_termination_optimal_iff`: under (3.107) the optimal contract is unique, the project is
  always refinanced after a high profit and never after a low profit.
  `claim_3_termination_refinance`: with the reverse strict inequality it is always refinanced.
* `claim_3_termination_firstBest`, `claim_3_termination_values`: comparison with the verifiable case
  and with asking for `θ` in each period.

Corrections. On p. 132 the high-profit borrower is not audited, so `p̄ = 0`, not 1. On p. 134 more
constraints bind than the two mentioned: (3.102) always binds with (3.101), and under (3.107) also
(3.104) (`claim_3_termination_binding`). The lender's payoff is `(θ - F) + ν (ν θ̄ + (1 - ν) θ -
F)`; the printed formula lacks the factor `ν` (`claim_3_termination_value_printed_false`), since the
project is refinanced only after a high profit. With the corrected value the comparison on p. 135
holds.
-/

namespace Incentives.ParticipationConstraints

open Incentives.RentExtraction

/-! ## Costly state verification -/

/-- A debt contract with audit: repayment `tH`, `tL` and audit probability `pH`, `pL` after each
report, and the punishments `PH`, `PL` of a high- or low-profit borrower who is found to have lied.
-/
structure DebtContract where
  tH : ℝ
  pH : ℝ
  PH : ℝ
  tL : ℝ
  pL : ℝ
  PL : ℝ

/-- (3.98), the low-profit borrower's incentive constraint, (3.99), the high-profit borrower's
participation constraint, (3.100) and its analogue for the low-profit borrower. -/
def DebtFeasible (θL θH : ℝ) (K : DebtContract) : Prop :=
  ((0 ≤ K.pH ∧ K.pH ≤ 1) ∧ 0 ≤ K.pL ∧ K.pL ≤ 1) ∧
    (θH - K.tL - K.pL * K.PH ≤ θH - K.tH ∧ θL - K.tH - K.pH * K.PL ≤ θL - K.tL) ∧
    (0 ≤ θL - K.tL ∧ 0 ≤ θH - K.tH) ∧ K.PH ≤ θH - K.tL ∧ K.PL ≤ θL - K.tH

/-- The lender's payoff, p. 132. -/
def debtPayoff (ν : ℝ) (c : ℝ → ℝ) (K : DebtContract) : ℝ :=
  ν * (K.tH - c K.pH) + (1 - ν) * (K.tL - c K.pL)

/-- **The optimal financial contract** (Laffont-Martimort, p. 132). Let `p` be the solution of
`c'(p) = ν/(1 - ν) (θ̄ - θ)`; it exists and lies in `(0, 1)`. A contract is optimal iff it is
feasible and `t = θ`, `t̄ = θ̄ - (1 - p) Δθ`, `P = Δθ`, the low-profit borrower is audited with
probability `p` and the high-profit borrower is not audited; such a contract exists. -/
theorem claim_3_financial_optimal_iff {θL θH ν : ℝ} {c c' : ℝ → ℝ} (hc : AuditCost c c')
    (hθ : θL < θH) (h0 : 0 < ν) (h1 : ν < 1) :
    ∃ p, (0 < p ∧ p < 1 ∧ c' p = ν / (1 - ν) * (θH - θL)) ∧
      (∀ K, IsBest (DebtFeasible θL θH) (debtPayoff ν c) K ↔ DebtFeasible θL θH K ∧
        K.tL = θL ∧ K.tH = θH - (1 - p) * (θH - θL) ∧ K.PH = θH - θL ∧ K.pL = p ∧ K.pH = 0) ∧
      ∃ K, IsBest (DebtFeasible θL θH) (debtPayoff ν c) K := by
  have hn : 0 < 1 - ν := sub_pos.2 h1
  have hD : 0 < θH - θL := sub_pos.2 hθ
  obtain ⟨p, p0, p1, hp⟩ := hc.exists_foc (mul_pos (div_pos h0 hn) hD)
  set V := ν * (θH - (1 - p) * (θH - θL)) + (1 - ν) * (θL - c p) with hV
  have e : ∀ x, (1 - ν) * (ν / (1 - ν) * (θH - θL) * x - c x) =
      ν * (x * (θH - θL)) - (1 - ν) * c x := by intro x; field_simp
  have bound : ∀ K, DebtFeasible θL θH K → debtPayoff ν c K ≤ V ∧ (V ≤ debtPayoff ν c K →
      K.tL = θL ∧ K.tH = θH - (1 - p) * (θH - θL) ∧ K.PH = θH - θL ∧ K.pL = p ∧ K.pH = 0) := by
    rintro K ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨b1, -⟩, ⟨b2, -⟩, b3, -⟩
    have r1 := mul_le_mul_of_nonneg_left b3 a3
    have r2 := mul_nonneg (sub_nonneg.2 a4) b2
    have r3 : K.tH ≤ θL + K.pL * (θH - θL) := by linarith
    have r4 := mul_le_mul_of_nonneg_left r3 h0.le
    have r5 := mul_le_mul_of_nonneg_left (hc.le_max p0 p1 hp a3 a4) hn.le
    have r6 := mul_nonneg h0.le (hc.nonneg a1 a2)
    have r7 := mul_nonneg hn.le b2
    rw [e, e] at r5
    unfold debtPayoff
    refine ⟨by linarith, fun he => ?_⟩
    have c1 : K.tL = θL := by
      by_contra hne
      have := mul_pos hn (lt_of_le_of_ne b2 fun h => hne (by linarith))
      linarith
    have c2 : K.pH = 0 := by
      by_contra hne
      have := mul_pos h0 (hc.pos (lt_of_le_of_ne a1 (Ne.symm hne)) a2)
      linarith
    have c3 : K.pL = p := by
      by_contra hne
      have := mul_lt_mul_of_pos_left (hc.strict_max p0 p1 hp a3 a4 hne) hn
      rw [e, e] at this
      linarith
    rw [c1, c2, c3, hc.zero] at he
    rw [c3] at r3
    have c4 : K.tH = θH - (1 - p) * (θH - θL) :=
      le_antisymm (by linarith) (le_of_mul_le_mul_left (by linarith) h0)
    rw [c1, c3, c4] at b1
    rw [c1] at b3
    exact ⟨c1, c4, le_antisymm b3 (le_of_mul_le_mul_left (by linarith) p0), c3, c2⟩
  let K₀ : DebtContract := ⟨θH - (1 - p) * (θH - θL), 0, θH - θL, θL, p,
    θL - (θH - (1 - p) * (θH - θL))⟩
  have hf : DebtFeasible θL θH K₀ := by
    have m1 := mul_pos p0 hD
    have m2 := mul_pos (sub_pos.2 p1) hD
    refine ⟨⟨⟨le_rfl, zero_le_one⟩, p0.le, p1.le⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
      simp only [K₀] <;> linarith
  have hv : debtPayoff ν c K₀ = V := by unfold debtPayoff; simp only [K₀, hc.zero]; rw [hV]; ring
  refine ⟨p, ⟨p0, p1, hp⟩, fun K => ⟨fun hK => ?_, ?_⟩, K₀, hf, fun K' hK' => ?_⟩
  · have := hK.2 _ hf
    rw [hv] at this
    exact ⟨hK.1, (bound K hK.1).2 this⟩
  · rintro ⟨h2, h3, h4, -, h5, h6⟩
    refine ⟨h2, fun K' hK' => (bound K' hK').1.trans (le_of_eq ?_)⟩
    unfold debtPayoff; rw [h3, h4, h5, h6, hc.zero, hV]; ring
  · rw [hv]; exact (bound K' hK').1

/-! ## The threat of termination -/

/-- The data of the refinancing model, p. 133: profits `θL < θH`, probability `ν` of the high
profit, and the investment `F < θL` needed in each of the two periods. -/
structure RefinanceModel where
  θL : ℝ
  θH : ℝ
  ν : ℝ
  F : ℝ
  θ_lt : θL < θH
  ν_pos : 0 < ν
  ν_lt : ν < 1
  F_lt : F < θL

/-- First-period repayments and probabilities of **not** refinancing after each report. -/
structure RefinanceContract where
  tH : ℝ
  pH : ℝ
  tL : ℝ
  pL : ℝ

namespace RefinanceModel

variable (A : RefinanceModel)

/-- `Δθ = θ̄ - θ`. -/
def Δ : ℝ := A.θH - A.θL

/-- The expected profit `ν θ̄ + (1 - ν) θ`. -/
def mean : ℝ := A.ν * A.θH + (1 - A.ν) * A.θL

/-- (3.101)-(3.106), with probabilities in `[0, 1]`. -/
def Feasible (K : RefinanceContract) : Prop :=
  ((0 ≤ K.pH ∧ K.pH ≤ 1) ∧ 0 ≤ K.pL ∧ K.pL ≤ 1) ∧
    (A.θH - K.tL + (1 - K.pL) * (A.ν * A.Δ) ≤ A.θH - K.tH + (1 - K.pH) * (A.ν * A.Δ) ∧
      A.θL - K.tH + (1 - K.pH) * (A.ν * A.Δ) ≤ A.θL - K.tL + (1 - K.pL) * (A.ν * A.Δ)) ∧
    (0 ≤ A.θH - K.tH + (1 - K.pH) * (A.ν * A.Δ) ∧
      0 ≤ A.θL - K.tL + (1 - K.pL) * (A.ν * A.Δ)) ∧
    0 ≤ A.θH - K.tH ∧ 0 ≤ A.θL - K.tL

/-- The lender's payoff, p. 134. -/
def payoff (K : RefinanceContract) : ℝ :=
  A.ν * (K.tH + (1 - K.pH) * (A.θL - A.F)) + (1 - A.ν) * (K.tL + (1 - K.pL) * (A.θL - A.F)) - A.F

/-- The objective of the reduced program (P'), p. 134. -/
def reducedPayoff (pH pL : ℝ) : ℝ :=
  A.ν * (A.θL + (1 - pH) * (A.mean - A.F) - (1 - pL) * (A.ν * A.Δ)) +
    (1 - A.ν) * (A.θL + (1 - pL) * (A.θL - A.F)) - A.F

theorem Δ_pos : 0 < A.Δ := sub_pos.2 A.θ_lt

theorem mean_gt : A.F < A.mean ∧ A.mean = A.θL + A.ν * A.Δ := by
  have e : A.mean = A.θL + A.ν * A.Δ := by unfold mean Δ; ring
  have := mul_pos A.ν_pos A.Δ_pos
  exact ⟨by rw [e]; linarith [A.F_lt], e⟩

/-- **The second period** (Laffont-Martimort, p. 133). Without a further period no information can
be elicited: truthful repayments are equal, at most `θ`, and the borrower's expected rent is at
least `ν Δθ`, with equality when he repays `θ`. -/
theorem claim_3_last_period {tH tL : ℝ} (h1 : A.θH - tL ≤ A.θH - tH) (h2 : A.θL - tH ≤ A.θL - tL)
    (h3 : 0 ≤ A.θL - tL) : tH = tL ∧ tL ≤ A.θL ∧
      A.ν * A.Δ ≤ A.ν * (A.θH - tH) + (1 - A.ν) * (A.θL - tL) ∧
      (tL = A.θL → A.ν * (A.θH - tH) + (1 - A.ν) * (A.θL - tL) = A.ν * A.Δ) := by
  have e : tH = tL := by linarith
  subst e
  refine ⟨rfl, by linarith, ?_, fun h => ?_⟩
  · unfold Δ; linarith
  · unfold Δ; rw [h]; ring

/-- **The reduced program (P')** (Laffont-Martimort, p. 134): the payoff is at most the reduced
payoff, with equality iff (3.101) and (3.106) bind; and for all probabilities with `pH ≤ pL` the
repayments `t = θ`, `t̄ = θ + (p - p̄) ν Δθ` are feasible. -/
theorem claim_3_termination_bound :
    (∀ K, A.Feasible K → A.payoff K ≤ A.reducedPayoff K.pH K.pL ∧
      (A.payoff K = A.reducedPayoff K.pH K.pL ↔
        K.tL = A.θL ∧ K.tH = A.θL + (K.pL - K.pH) * (A.ν * A.Δ))) ∧
    ∀ pH pL, 0 ≤ pH → pH ≤ pL → pL ≤ 1 →
      A.Feasible ⟨A.θL + (pL - pH) * (A.ν * A.Δ), pH, A.θL, pL⟩ := by
  have hD := A.Δ_pos
  have hνD := mul_pos A.ν_pos hD
  have hn : 0 < 1 - A.ν := sub_pos.2 A.ν_lt
  have em := A.mean_gt.2
  constructor
  · rintro K ⟨-, ⟨b1, -⟩, -, -, b2⟩
    have r1 : K.tH ≤ K.tL + (K.pL - K.pH) * (A.ν * A.Δ) := by linarith
    have r2 := mul_le_mul_of_nonneg_left r1 A.ν_pos.le
    have r3 := mul_nonneg hn.le b2
    have r4 : A.payoff K = A.reducedPayoff K.pH K.pL - (A.θL - K.tL) -
        A.ν * (K.tL + (K.pL - K.pH) * (A.ν * A.Δ) - K.tH) := by
      unfold payoff reducedPayoff; rw [em]; ring
    refine ⟨by rw [r4]; linarith, fun h => ?_, ?_⟩
    · rw [r4] at h
      have c1 : K.tL = A.θL := by linarith
      refine ⟨c1, ?_⟩
      rw [c1] at h r1
      exact le_antisymm r1 (le_of_mul_le_mul_left (by linarith) A.ν_pos)
    · rintro ⟨c1, c2⟩
      rw [r4, c1, c2]; ring
  · intro pH pL h1 h2 h3
    have m1 : (pL - pH) * (A.ν * A.Δ) ≤ 1 * (A.ν * A.Δ) :=
      mul_le_mul_of_nonneg_right (by linarith) hνD.le
    have m2 : A.ν * A.Δ ≤ 1 * A.Δ := mul_le_mul_of_nonneg_right A.ν_lt.le hD.le
    have m3 := mul_nonneg (sub_nonneg.2 (h2.trans h3)) hνD.le
    have m4 := mul_nonneg (sub_nonneg.2 h3) hνD.le
    have m5 : A.Δ = A.θH - A.θL := rfl
    refine ⟨⟨⟨h1, h2.trans h3⟩, h1.trans h2, h3⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
      simp only <;> linarith

/-- The reduced payoff as a function of the two probabilities. -/
theorem reducedPayoff_eq (pH pL : ℝ) : A.reducedPayoff pH pL =
    A.θL - A.F + A.ν * (A.mean - A.F) - pH * (A.ν * (A.mean - A.F)) -
      (1 - pL) * ((1 - A.ν) * (A.ν ^ 2 / (1 - A.ν) * A.Δ - (A.θL - A.F))) := by
  have hn : 1 - A.ν ≠ 0 := (sub_pos.2 A.ν_lt).ne'
  have e : (1 - A.ν) * (A.ν ^ 2 / (1 - A.ν) * A.Δ - (A.θL - A.F)) =
      A.ν ^ 2 * A.Δ - (1 - A.ν) * (A.θL - A.F) := by field_simp
  rw [e]; unfold reducedPayoff; ring

/-- **The optimal contract under (3.107)** (Laffont-Martimort, p. 134). If `θ - ν²/(1 - ν) Δθ - F <
0`, the optimal contract is unique: after a high profit the project is always refinanced (`p̄ = 0`),
after a low profit never (`p = 1`), with `t = θ` and `t̄ = θ + ν Δθ`. -/
theorem claim_3_termination_optimal_iff (h : A.θL - A.ν ^ 2 / (1 - A.ν) * A.Δ - A.F < 0)
    {K : RefinanceContract} : IsBest A.Feasible A.payoff K ↔
      K = ⟨A.θL + A.ν * A.Δ, 0, A.θL, 1⟩ := by
  have hn : 0 < 1 - A.ν := sub_pos.2 A.ν_lt
  obtain ⟨hb, hf⟩ := A.claim_3_termination_bound
  have hf0 := hf 0 1 le_rfl zero_le_one le_rfl
  rw [sub_zero, one_mul] at hf0
  have hv : A.payoff ⟨A.θL + A.ν * A.Δ, 0, A.θL, 1⟩ = A.reducedPayoff 0 1 :=
    (hb _ hf0).2.2 ⟨rfl, by simp only; ring⟩
  have k1 : 0 < A.ν * (A.mean - A.F) := mul_pos A.ν_pos (sub_pos.2 A.mean_gt.1)
  have k2 : 0 < (1 - A.ν) * (A.ν ^ 2 / (1 - A.ν) * A.Δ - (A.θL - A.F)) :=
    mul_pos hn (by linarith)
  have hr : ∀ K, A.Feasible K → A.reducedPayoff K.pH K.pL ≤ A.reducedPayoff 0 1 ∧
      (A.reducedPayoff 0 1 ≤ A.reducedPayoff K.pH K.pL → K.pH = 0 ∧ K.pL = 1) := by
    rintro K ⟨⟨⟨a1, -⟩, -, a2⟩, -⟩
    rw [reducedPayoff_eq, reducedPayoff_eq]
    have m1 := mul_nonneg a1 k1.le
    have m2 := mul_nonneg (sub_nonneg.2 a2) k2.le
    refine ⟨by linarith, fun he => ⟨?_, ?_⟩⟩
    · by_contra hne
      have := mul_pos (lt_of_le_of_ne a1 (Ne.symm hne)) k1
      linarith
    · by_contra hne
      have := mul_pos (sub_pos.2 (lt_of_le_of_ne a2 hne)) k2
      linarith
  constructor
  · intro hK
    have h1 := hK.2 _ hf0
    rw [hv] at h1
    obtain ⟨b1, b2⟩ := hb K hK.1
    obtain ⟨c1, c2⟩ := hr K hK.1
    obtain ⟨d1, d2⟩ := c2 (h1.trans b1)
    obtain ⟨d3, d4⟩ := b2.1 (le_antisymm b1 (c1.trans h1))
    rw [d1, d2, sub_zero, one_mul] at d4
    obtain ⟨a, b, c, d⟩ := K
    simp only at d1 d2 d3 d4
    rw [d1, d2, d3, d4]
  · rintro rfl
    refine ⟨hf0, fun K' hK' => ?_⟩
    rw [hv]; exact (hb K' hK').1.trans (hr K' hK').1

/-- If (3.107) holds with the reverse strict inequality, the project is always refinanced and the
repayment is `θ` after both reports: termination is then too costly for the lender. -/
theorem claim_3_termination_refinance (h : 0 < A.θL - A.ν ^ 2 / (1 - A.ν) * A.Δ - A.F)
    {K : RefinanceContract} : IsBest A.Feasible A.payoff K ↔ K = ⟨A.θL, 0, A.θL, 0⟩ := by
  have hn : 0 < 1 - A.ν := sub_pos.2 A.ν_lt
  obtain ⟨hb, hf⟩ := A.claim_3_termination_bound
  have hf0 := hf 0 0 le_rfl le_rfl zero_le_one
  rw [sub_zero, zero_mul, add_zero] at hf0
  have hv : A.payoff ⟨A.θL, 0, A.θL, 0⟩ = A.reducedPayoff 0 0 :=
    (hb _ hf0).2.2 ⟨rfl, by simp only; ring⟩
  have k1 : 0 < A.ν * (A.mean - A.F) := mul_pos A.ν_pos (sub_pos.2 A.mean_gt.1)
  have k2 : 0 < (1 - A.ν) * ((A.θL - A.F) - A.ν ^ 2 / (1 - A.ν) * A.Δ) :=
    mul_pos hn (by linarith)
  have hr : ∀ K, A.Feasible K → A.reducedPayoff K.pH K.pL ≤ A.reducedPayoff 0 0 ∧
      (A.reducedPayoff 0 0 ≤ A.reducedPayoff K.pH K.pL → K.pH = 0 ∧ K.pL = 0) := by
    rintro K ⟨⟨⟨a1, -⟩, a2, -⟩, -⟩
    rw [reducedPayoff_eq, reducedPayoff_eq]
    have m1 := mul_nonneg a1 k1.le
    have m2 := mul_nonneg a2 k2.le
    refine ⟨by linarith, fun he => ⟨?_, ?_⟩⟩
    · by_contra hne
      have := mul_pos (lt_of_le_of_ne a1 (Ne.symm hne)) k1
      linarith
    · by_contra hne
      have := mul_pos (lt_of_le_of_ne a2 (Ne.symm hne)) k2
      linarith
  constructor
  · intro hK
    have h1 := hK.2 _ hf0
    rw [hv] at h1
    obtain ⟨b1, b2⟩ := hb K hK.1
    obtain ⟨c1, c2⟩ := hr K hK.1
    obtain ⟨d1, d2⟩ := c2 (h1.trans b1)
    obtain ⟨d3, d4⟩ := b2.1 (le_antisymm b1 (c1.trans h1))
    rw [d1, d2, sub_zero, zero_mul, add_zero] at d4
    obtain ⟨a, b, c, d⟩ := K
    simp only at d1 d2 d3 d4
    rw [d1, d2, d3, d4]
  · rintro rfl
    refine ⟨hf0, fun K' hK' => ?_⟩
    rw [hv]; exact (hb K' hK').1.trans (hr K' hK').1

/-- **Which constraints bind** (Laffont-Martimort, p. 134), corrected. At the optimal contract under
(3.107) the constraints (3.101), (3.106) bind, but so do (3.102) and (3.104); (3.103) and (3.105)
are slack. -/
theorem claim_3_termination_binding : let K : RefinanceContract := ⟨A.θL + A.ν * A.Δ, 0, A.θL, 1⟩
    (A.θH - K.tH + (1 - K.pH) * (A.ν * A.Δ) = A.θH - K.tL + (1 - K.pL) * (A.ν * A.Δ) ∧
      A.θL - K.tL + (1 - K.pL) * (A.ν * A.Δ) = A.θL - K.tH + (1 - K.pH) * (A.ν * A.Δ)) ∧
    (A.θL - K.tL + (1 - K.pL) * (A.ν * A.Δ) = 0 ∧ A.θL - K.tL = 0) ∧
    0 < A.θH - K.tH + (1 - K.pH) * (A.ν * A.Δ) ∧ 0 < A.θH - K.tH := by
  have hD := A.Δ_pos
  have hνD := mul_pos A.ν_pos hD
  have m2 : A.ν * A.Δ < 1 * A.Δ := mul_lt_mul_of_pos_right A.ν_lt hD
  have m5 : A.Δ = A.θH - A.θL := rfl
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> linarith

/-- **Verifiable profits** (Laffont-Martimort, p. 135). If the lender observes the profits and can
only take what the borrower has, `t̄ ≤ θ̄`, `t ≤ θ`, so that a refinanced project yields the
expected profit in the second period, his payoff is at most `V^FB = 2 (ν θ̄ + (1 - ν) θ - F)`, which
is attained. -/
theorem claim_3_termination_firstBest :
    (∀ K : RefinanceContract, 0 ≤ K.pH → 0 ≤ K.pL → K.tH ≤ A.θH → K.tL ≤ A.θL →
      A.ν * (K.tH + (1 - K.pH) * (A.mean - A.F)) +
        (1 - A.ν) * (K.tL + (1 - K.pL) * (A.mean - A.F)) - A.F ≤ 2 * (A.mean - A.F)) ∧
    A.ν * (A.θH + (1 - 0) * (A.mean - A.F)) +
        (1 - A.ν) * (A.θL + (1 - 0) * (A.mean - A.F)) - A.F = 2 * (A.mean - A.F) := by
  have hn : 0 < 1 - A.ν := sub_pos.2 A.ν_lt
  have hm := sub_pos.2 A.mean_gt.1
  have e : A.mean = A.ν * A.θH + (1 - A.ν) * A.θL := rfl
  refine ⟨fun K h1 h2 h3 h4 => ?_, by rw [e]; ring⟩
  have a1 := mul_le_mul_of_nonneg_left h3 A.ν_pos.le
  have a2 := mul_le_mul_of_nonneg_left h4 hn.le
  have a3 := mul_nonneg A.ν_pos.le (mul_nonneg h1 hm.le)
  have a4 := mul_nonneg hn.le (mul_nonneg h2 hm.le)
  linarith

/-- **The value of the relationship** (Laffont-Martimort, pp. 134-135), corrected. Under (3.107) the
lender's payoff is `V^SB = (θ - F) + ν (ν θ̄ + (1 - ν) θ - F)`. It is lower than `V^FB` and higher
than `2 (θ - F)`, the payoff from asking for `θ` in both periods. -/
theorem claim_3_termination_values (h : A.θL - A.ν ^ 2 / (1 - A.ν) * A.Δ - A.F < 0) :
    A.payoff ⟨A.θL + A.ν * A.Δ, 0, A.θL, 1⟩ = A.θL - A.F + A.ν * (A.mean - A.F) ∧
    A.payoff ⟨A.θL, 0, A.θL, 0⟩ = 2 * (A.θL - A.F) ∧
    A.payoff ⟨A.θL + A.ν * A.Δ, 0, A.θL, 1⟩ < 2 * (A.mean - A.F) ∧
    2 * (A.θL - A.F) < A.payoff ⟨A.θL + A.ν * A.Δ, 0, A.θL, 1⟩ := by
  have hn : 0 < 1 - A.ν := sub_pos.2 A.ν_lt
  obtain ⟨m1, m2⟩ := A.mean_gt
  have hνD := mul_pos A.ν_pos A.Δ_pos
  have e1 : A.payoff ⟨A.θL + A.ν * A.Δ, 0, A.θL, 1⟩ = A.θL - A.F + A.ν * (A.mean - A.F) := by
    unfold payoff; simp only; rw [m2]; ring
  have k2 := mul_pos hn (show 0 < A.ν ^ 2 / (1 - A.ν) * A.Δ - (A.θL - A.F) by linarith)
  have e : (1 - A.ν) * (A.ν ^ 2 / (1 - A.ν) * A.Δ - (A.θL - A.F)) =
      A.ν ^ 2 * A.Δ - (1 - A.ν) * (A.θL - A.F) := by field_simp
  have k3 := mul_lt_mul_of_pos_right A.ν_lt (sub_pos.2 m1)
  refine ⟨e1, ?_, ?_, ?_⟩
  · unfold payoff; ring
  · rw [e1]; linarith
  · rw [e1, m2]; rw [e] at k2; linarith

/-- **The printed value of `V^SB` is false** (Laffont-Martimort, p. 134): with profits 2 and 6,
`ν = 1/2` and `F = 1`, (3.107) holds and the optimal payoff is `5/2`, not
`ν θ̄ + (1 - ν) θ - F + θ - F = 4`. -/
theorem claim_3_termination_value_printed_false : ∃ A : RefinanceModel,
    A.θL - A.ν ^ 2 / (1 - A.ν) * A.Δ - A.F < 0 ∧
    (∃ K, IsBest A.Feasible A.payoff K) ∧
    ∀ K, IsBest A.Feasible A.payoff K → A.payoff K = 5 / 2 ∧ A.mean - A.F + (A.θL - A.F) = 4 := by
  let A : RefinanceModel := ⟨2, 6, 1 / 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have h : A.θL - A.ν ^ 2 / (1 - A.ν) * A.Δ - A.F < 0 := by norm_num [A, Δ]
  refine ⟨A, h, ⟨_, (A.claim_3_termination_optimal_iff h).2 rfl⟩, fun K hK => ?_⟩
  rw [(A.claim_3_termination_optimal_iff h).1 hK, (A.claim_3_termination_values h).1]
  constructor <;> norm_num [A, mean]

end RefinanceModel

end Incentives.ParticipationConstraints
