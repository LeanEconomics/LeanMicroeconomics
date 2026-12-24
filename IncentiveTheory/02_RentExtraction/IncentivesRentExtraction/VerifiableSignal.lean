/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesRentExtraction.ExAnte
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination

/-!
# An ex post verifiable signal

Laffont and Martimort, Section 2.15.1 (pp. 75-76), (2.83)-(2.87), footnote 25.

A binary signal realises after the report; the efficient type gets `σ1` with probability `m1`, the
inefficient type gets `σ2` with probability `m2`. Rents and outputs depend on the report and the
signal.

* `claim_2_signal_determinant`: the determinant of the system (2.83)-(2.86) is
  `-(m1 + m2 - 1)²`.
* `equation_2_87`: if `m1 + m2 ≠ 1`, any outputs can be implemented with both participation
  constraints binding and both incentive constraints slack by any prescribed amount `s ≥ 0`
  (binding for `s = 0`; footnote 25 for `s > 0`).
* `claim_2_signal_firstBest`: then the first best is the optimum among all contracts.
* `claim_2_signal_uninformative`: if `m1 + m2 = 1`, the principal gets exactly the payoff of
  Proposition 2.1.
-/

namespace Incentives.RentExtraction

/-- Rents `u` and outputs `q` contingent on the report (first index, `1` the efficient type) and on
the signal (second index). -/
structure SignalContract where
  u11 : ℝ
  u12 : ℝ
  u21 : ℝ
  u22 : ℝ
  q11 : ℝ
  q12 : ℝ
  q21 : ℝ
  q22 : ℝ

/-- **(2.83)-(2.86)** (Laffont-Martimort, p. 75) as a linear system in `(u11, u12, u21, u22)`, and
its determinant: it is nonzero iff `1 - m1 - m2 ≠ 0`, condition (2.87). -/
theorem claim_2_signal_determinant (m1 m2 : ℝ) :
    Matrix.det !![m1, 1 - m1, -m1, -(1 - m1); -(1 - m2), -m2, 1 - m2, m2;
      m1, 1 - m1, 0, 0; 0, 0, 1 - m2, m2] = -(m1 + m2 - 1) ^ 2 ∧
    (Matrix.det !![m1, 1 - m1, -m1, -(1 - m1); -(1 - m2), -m2, 1 - m2, m2;
      m1, 1 - m1, 0, 0; 0, 0, 1 - m2, m2] ≠ 0 ↔ 1 - m1 - m2 ≠ 0) := by
  have h : Matrix.det !![m1, 1 - m1, -m1, -(1 - m1); -(1 - m2), -m2, 1 - m2, m2;
      m1, 1 - m1, 0, 0; 0, 0, 1 - m2, m2] = -(m1 + m2 - 1) ^ 2 := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  refine ⟨h, ?_⟩
  rw [h, neg_ne_zero, pow_ne_zero_iff two_ne_zero, ← neg_ne_zero]
  rw [show -(m1 + m2 - 1) = 1 - m1 - m2 by ring]

/-- Two lotteries over the signal with different likelihoods span all pairs of expected values. -/
theorem signal_span {m1 m2 : ℝ} (h : m1 + m2 ≠ 1) (a b : ℝ) :
    ∃ x y : ℝ, m1 * x + (1 - m1) * y = a ∧ (1 - m2) * x + m2 * y = b := by
  have hk : m1 + m2 - 1 ≠ 0 := sub_ne_zero.2 h
  refine ⟨(m2 * a - (1 - m1) * b) / (m1 + m2 - 1), (m1 * b - (1 - m2) * a) / (m1 + m2 - 1), ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring

namespace BasicModel

variable (M : BasicModel)

/-- Incentive feasibility with a verifiable signal: nonnegative outputs and (2.83)-(2.86). -/
def SignalFeasible (m1 m2 : ℝ) (c : SignalContract) : Prop :=
  (0 ≤ c.q11 ∧ 0 ≤ c.q12 ∧ 0 ≤ c.q21 ∧ 0 ≤ c.q22) ∧
    (m1 * c.u11 + (1 - m1) * c.u12 ≥
        m1 * (c.u21 + M.Δθ * c.q21) + (1 - m1) * (c.u22 + M.Δθ * c.q22) ∧
      (1 - m2) * c.u21 + m2 * c.u22 ≥
        (1 - m2) * (c.u11 - M.Δθ * c.q11) + m2 * (c.u12 - M.Δθ * c.q12)) ∧
    m1 * c.u11 + (1 - m1) * c.u12 ≥ 0 ∧ (1 - m2) * c.u21 + m2 * c.u22 ≥ 0

/-- The principal's expected payoff with a verifiable signal. -/
def signalPayoff (m1 m2 : ℝ) (c : SignalContract) : ℝ :=
  M.ν * (m1 * (M.S c.q11 - M.θL * c.q11 - c.u11) + (1 - m1) * (M.S c.q12 - M.θL * c.q12 - c.u12)) +
    (1 - M.ν) * ((1 - m2) * (M.S c.q21 - M.θH * c.q21 - c.u21) +
      m2 * (M.S c.q22 - M.θH * c.q22 - c.u22))

variable {M}

/-- **(2.87) and footnote 25** (Laffont-Martimort, p. 76). If the signal is informative,
`m1 + m2 ≠ 1`, then for all outputs and every `s` there are rents such that both participation
constraints bind and both incentive constraints are slack by exactly `s`. With `s = 0` all four
constraints bind; with `s > 0` the incentive constraints are strict. -/
theorem equation_2_87 {m1 m2 : ℝ} (h : m1 + m2 ≠ 1) (q11 q12 q21 q22 s : ℝ) :
    ∃ u11 u12 u21 u22 : ℝ,
      m1 * u11 + (1 - m1) * u12 =
        m1 * (u21 + M.Δθ * q21) + (1 - m1) * (u22 + M.Δθ * q22) + s ∧
      (1 - m2) * u21 + m2 * u22 =
        (1 - m2) * (u11 - M.Δθ * q11) + m2 * (u12 - M.Δθ * q12) + s ∧
      m1 * u11 + (1 - m1) * u12 = 0 ∧ (1 - m2) * u21 + m2 * u22 = 0 := by
  obtain ⟨u11, u12, a1, a2⟩ := signal_span h 0 (M.Δθ * ((1 - m2) * q11 + m2 * q12) - s)
  obtain ⟨u21, u22, b1, b2⟩ := signal_span h (-(M.Δθ * (m1 * q21 + (1 - m1) * q22)) - s) 0
  refine ⟨u11, u12, u21, u22, ?_, ?_, a1, b2⟩
  · linear_combination a1 - b1
  · linear_combination b2 - a2

/-- The payoff of every incentive feasible contract is at most the first-best expected surplus. -/
theorem signalPayoff_le {m1 m2 : ℝ} (h1 : 0 ≤ m1) (h1' : m1 ≤ 1) (h2 : 0 ≤ m2) (h2' : m2 ≤ 1)
    {c : SignalContract} (hc : M.SignalFeasible m1 m2 c) :
    M.signalPayoff m1 m2 c ≤ M.firstBestValue := by
  obtain ⟨⟨q1, q2, q3, q4⟩, -, r1, r2⟩ := hc
  have a1 := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ q1) h1
  have a2 := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ q2) (sub_nonneg.2 h1')
  have a3 := mul_le_mul_of_nonneg_left (M.qH_spec.2 _ q3) (sub_nonneg.2 h2')
  have a4 := mul_le_mul_of_nonneg_left (M.qH_spec.2 _ q4) h2
  simp only at a1 a2 a3 a4
  have b1 := mul_le_mul_of_nonneg_left (show m1 * (M.S c.q11 - M.θL * c.q11 - c.u11) +
    (1 - m1) * (M.S c.q12 - M.θL * c.q12 - c.u12) ≤ M.S M.qL - M.θL * M.qL by linarith) M.ν_pos.le
  have b2 := mul_le_mul_of_nonneg_left (show (1 - m2) * (M.S c.q21 - M.θH * c.q21 - c.u21) +
    m2 * (M.S c.q22 - M.θH * c.q22 - c.u22) ≤ M.S M.qH - M.θH * M.qH by linarith)
    M.one_sub_ν_pos.le
  unfold signalPayoff firstBestValue; linarith

/-- **p. 76** (Laffont-Martimort). With an informative verifiable signal the first best is
attained: there is a contract with outputs `qL`, `qH` for every signal, no expected rent for either
type, and (2.83)-(2.86) binding, which is optimal among all incentive feasible contracts and
gives the first-best expected surplus. -/
theorem claim_2_signal_firstBest {m1 m2 : ℝ} (h1 : 0 ≤ m1) (h1' : m1 ≤ 1) (h2 : 0 ≤ m2)
    (h2' : m2 ≤ 1) (h : m1 + m2 ≠ 1) :
    ∃ u11 u12 u21 u22 : ℝ,
      IsBest (M.SignalFeasible m1 m2) (M.signalPayoff m1 m2)
        ⟨u11, u12, u21, u22, M.qL, M.qL, M.qH, M.qH⟩ ∧
      M.signalPayoff m1 m2 ⟨u11, u12, u21, u22, M.qL, M.qL, M.qH, M.qH⟩ = M.firstBestValue ∧
      m1 * u11 + (1 - m1) * u12 = 0 ∧ (1 - m2) * u21 + m2 * u22 = 0 := by
  obtain ⟨u11, u12, u21, u22, a, b, c, d⟩ := equation_2_87 (M := M) h M.qL M.qL M.qH M.qH 0
  rw [add_zero] at a b
  have hv : M.signalPayoff m1 m2 ⟨u11, u12, u21, u22, M.qL, M.qL, M.qH, M.qH⟩ =
      M.firstBestValue := by
    unfold signalPayoff firstBestValue
    linear_combination -M.ν * c - (1 - M.ν) * d
  refine ⟨u11, u12, u21, u22, ⟨⟨⟨M.qL_nonneg, M.qL_nonneg, M.qH_nonneg, M.qH_nonneg⟩,
    ⟨a.ge, b.ge⟩, c.ge, d.ge⟩, fun c' hc' => ?_⟩, hv, c, d⟩
  rw [hv]; exact signalPayoff_le h1 h1' h2 h2' hc'

/-- **p. 76** (Laffont-Martimort): the uninformative case `m1 + m2 = 1`, in which both types face
the same distribution of the signal. No contract does better than the contract of Proposition 2.1
without signal, and that contract is still feasible. -/
theorem claim_2_signal_uninformative {m1 m2 : ℝ} (h1 : 0 ≤ m1) (h1' : m1 ≤ 1) (h : m1 + m2 = 1) :
    IsBest (M.SignalFeasible m1 m2) (M.signalPayoff m1 m2)
        ⟨M.Δθ * M.qSB, M.Δθ * M.qSB, 0, 0, M.qL, M.qL, M.qSB, M.qSB⟩ ∧
      M.signalPayoff m1 m2 ⟨M.Δθ * M.qSB, M.Δθ * M.qSB, 0, 0, M.qL, M.qL, M.qSB, M.qSB⟩ =
        M.payoff M.sbMenu := by
  obtain rfl : m2 = 1 - m1 := by linarith
  have hnn := mul_nonneg M.Δθ_pos.le M.qSB_nonneg
  have hle := mul_le_mul_of_nonneg_left (qSB_lt_qL (M := M)).1 M.Δθ_pos.le
  have hv : M.signalPayoff m1 (1 - m1)
      ⟨M.Δθ * M.qSB, M.Δθ * M.qSB, 0, 0, M.qL, M.qL, M.qSB, M.qSB⟩ = M.payoff M.sbMenu := by
    simp only [signalPayoff, payoff, Menu.payoff, sbMenu]; ring
  refine ⟨⟨⟨⟨M.qL_nonneg, M.qL_nonneg, M.qSB_nonneg, M.qSB_nonneg⟩, ⟨?_, ?_⟩, ?_, ?_⟩,
    fun c hc => ?_⟩, hv⟩
  · simp only; linarith
  · simp only; linarith
  · simp only; linarith
  · simp only; linarith
  · rw [hv]
    obtain ⟨⟨q1, q2, q3, q4⟩, ⟨i1, -⟩, -, r2⟩ := hc
    have g1 := sub_nonneg.2 h1'
    have a1 := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ q1) h1
    have a2 := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ q2) g1
    have a3 := mul_le_mul_of_nonneg_left (M.qSB_spec.2 _ q3) h1
    have a4 := mul_le_mul_of_nonneg_left (M.qSB_spec.2 _ q4) g1
    simp only at a1 a2 a3 a4
    have b1 := mul_le_mul_of_nonneg_left (show m1 * (M.S c.q11 - M.θL * c.q11) +
      (1 - m1) * (M.S c.q12 - M.θL * c.q12) ≤ M.S M.qL - M.θL * M.qL by linarith) M.ν_pos.le
    have b2 := mul_le_mul_of_nonneg_left (show m1 * (M.S c.q21 - M.cV * c.q21) +
      (1 - m1) * (M.S c.q22 - M.cV * c.q22) ≤ M.S M.qSB - M.cV * M.qSB by linarith)
      M.one_sub_ν_pos.le
    have b3 := mul_le_mul_of_nonneg_left i1.le M.ν_pos.le
    have hcV : ∀ q, (1 - M.ν) * (M.cV * q) = (1 - M.ν) * (M.θH * q) + M.ν * (M.Δθ * q) :=
      fun q => by
        have := M.one_sub_ν_pos.ne'
        unfold cV; field_simp
    have e1 := hcV c.q21
    have e2 := hcV c.q22
    have e3 := hcV M.qSB
    have b2' : m1 * ((1 - M.ν) * M.S c.q21 - (1 - M.ν) * (M.cV * c.q21)) +
        (1 - m1) * ((1 - M.ν) * M.S c.q22 - (1 - M.ν) * (M.cV * c.q22)) ≤
        (1 - M.ν) * M.S M.qSB - (1 - M.ν) * (M.cV * M.qSB) := by linarith
    rw [e1, e2, e3] at b2'
    have p : M.payoff M.sbMenu = M.ν * (M.S M.qL - M.θL * M.qL - M.Δθ * M.qSB) +
        (1 - M.ν) * (M.S M.qSB - M.θH * M.qSB) := by
      simp only [payoff, Menu.payoff, sbMenu]; ring
    rw [p]
    have r2' : 0 ≤ m1 * c.u21 + (1 - m1) * c.u22 := by linarith
    unfold signalPayoff
    linarith

/-- With an informative signal the principal gains strictly, whenever `qH > 0`. -/
theorem claim_2_signal_gain (hH : 0 < M.qH) : M.payoff M.sbMenu < M.firstBestValue := by
  have h1 := (M.surplus.net M.θH).max_strict M.qH_spec M.qSB_nonneg (claim_2_downward.2 hH).ne
  have h2 := mul_lt_mul_of_pos_left h1 M.one_sub_ν_pos
  have h3 := mul_nonneg M.ν_pos.le (mul_nonneg M.Δθ_pos.le M.qSB_nonneg)
  simp only [payoff, Menu.payoff, sbMenu, firstBestValue] at h2 ⊢
  linarith

end BasicModel

end Incentives.RentExtraction
