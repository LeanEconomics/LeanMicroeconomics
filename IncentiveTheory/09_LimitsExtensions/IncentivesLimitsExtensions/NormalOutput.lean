/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazardConstraints.MonetaryCost
import IncentivesRentExtraction.TwoTypeProgram
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Normal output and linear contracts (Section 9.6.2, the model of Holmström and Milgrom)

Laffont and Martimort, pp. 353-354. Aggregate output is normal with mean `e` and variance `σ²`, the
contract is linear, `t(q) = a + b q`, the agent has constant absolute risk aversion `r` and the cost
of effort is `e²/2`.

* `equation_9_60`, `equation_9_60_printed_false`: the coefficient of the Brownian motion is `σ`.
* `equation_9_61`: the certainty equivalent, for any cost of effort.
* `claim_9_effort_choice`, `claim_9_zero_wealth`: `e = b` and `a = (r σ² - 1) e²/2`.
* `equation_9_62`: the principal's payoff.
* `equation_9_63`: the optimal linear contract, among all slopes, fees and incentive compatible
  efforts; `claim_9_normal_statics`: comparative statics.

That a linear contract is optimal among all contracts of the continuous-time model is cited by the
book from Holmström and Milgrom (1987) and is not proved here.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction Incentives.MoralHazardConstraints MeasureTheory ProbabilityTheory

/-- The variance `σ²` as a nonnegative real number. -/
def normalVar (σ : ℝ) : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩

/-- **(9.60), corrected** (Laffont-Martimort, p. 353): with `dq = e dt + σ dB` the output at the end
of the unit interval is `e + σ B(1)`, where `B(1)` is standard normal; it is normal with mean `e`
and variance `σ²`, as the text says. -/
theorem equation_9_60 (e σ : ℝ) :
    (gaussianReal 0 1).map (fun z => e + σ * z) = gaussianReal e (normalVar σ) := by
  have h : (fun z => e + σ * z) = (fun x => e + x) ∘ fun z => σ * z := rfl
  rw [h, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  congr 1
  · ring
  · rw [mul_one]; rfl

/-- **(9.60) as printed**, `dq = e dt + σ² dB`, gives the variance `σ⁴`, which is not `σ²` unless
`σ² ∈ {0, 1}` (Laffont-Martimort, p. 353). -/
theorem equation_9_60_printed_false {σ : ℝ} (h0 : σ ≠ 0) (h1 : σ ^ 2 ≠ 1) (e : ℝ) :
    (gaussianReal 0 1).map (fun z => e + σ ^ 2 * z) ≠ gaussianReal e (normalVar σ) := by
  rw [equation_9_60]
  intro h
  have h2 := (gaussianReal_ext_iff.1 h).2
  have h3 : (σ ^ 2) ^ 2 = σ ^ 2 := congrArg NNReal.toReal h2
  have h4 : σ ^ 2 * (σ ^ 2 - 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact h0 (pow_eq_zero_iff two_ne_zero |>.1 h5)
  · exact h1 (by linarith)

/-- The certainty equivalent of the final wealth. -/
noncomputable def normalWealth (r σ a b c e : ℝ) : ℝ := a + b * e - c - r * b ^ 2 * σ ^ 2 / 2

/-- **(9.61)** (Laffont-Martimort, pp. 353-354). For `σ ≠ 0` and effort `e` with the cost `c =
ψ(e)`, the expected utility of the linear contract `a + b q` is `-exp(-r wₑ)`, with
`wₑ = a + b e - ψ(e) - r b² σ²/2`. The integral is written with the normal density, as in the book.
The book calls the utility function one of constant relative risk aversion; it is absolute. -/
theorem equation_9_61 {σ : ℝ} (hσ : σ ≠ 0) (r a b c e : ℝ) :
    ∫ q, caraU r (a + b * q - c) *
        ((√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(q - e) ^ 2 / (2 * σ ^ 2))) =
      caraU r (normalWealth r σ a b c e) := by
  have hv : normalVar σ ≠ 0 := by
    intro h
    exact hσ (pow_eq_zero_iff two_ne_zero |>.1 (congrArg NNReal.toReal h))
  have h1 : ∫ q, caraU r (a + b * q - c) *
      ((√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(q - e) ^ 2 / (2 * σ ^ 2))) =
      ∫ q, caraU r (a + b * q - c) ∂gaussianReal e (normalVar σ) := by
    rw [integral_gaussianReal_eq_integral_smul hv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [gaussianPDFReal, smul_eq_mul]
    rw [mul_comm]
    rfl
  have h2 : ∀ q, caraU r (a + b * q - c) =
      -Real.exp (-(r * (a - c))) * Real.exp (-(r * b) * q) := by
    intro q
    rw [caraU, neg_mul, ← Real.exp_add]
    congr 2
    ring
  have h3 : ∫ q, Real.exp (-(r * b) * q) ∂gaussianReal e (normalVar σ) =
      Real.exp (e * -(r * b) + σ ^ 2 * (-(r * b)) ^ 2 / 2) :=
    congrFun (mgf_id_gaussianReal (μ := e) (v := normalVar σ)) (-(r * b))
  rw [h1]
  simp only [h2]
  rw [integral_const_mul, h3, caraU, neg_mul, ← Real.exp_add]
  congr 2
  unfold normalWealth
  ring

/-- **The choice of effort** (Laffont-Martimort, p. 354). With the cost `e²/2`, the effort `e ≥ 0`
is best for the agent iff `e = max 0 b`; so `e = b` is necessary and sufficient when `b ≥ 0`. -/
theorem claim_9_effort_choice (r σ a b : ℝ) {e : ℝ} (he : 0 ≤ e) :
    ((∀ x, 0 ≤ x → normalWealth r σ a b (x ^ 2 / 2) x ≤ normalWealth r σ a b (e ^ 2 / 2) e) ↔
      e = max 0 b) ∧ (0 ≤ b → (max 0 b = b)) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => max_eq_right h⟩
  · have h1 := h (max 0 b) (le_max_left _ _)
    unfold normalWealth at h1
    rcases le_total 0 b with hb | hb
    · rw [max_eq_right hb] at h1 ⊢
      nlinarith [sq_nonneg (e - b)]
    · rw [max_eq_left hb] at h1 ⊢
      nlinarith [mul_nonneg he (neg_nonneg.2 hb), sq_nonneg e]
  · intro x hx
    unfold normalWealth
    rcases le_total 0 b with hb | hb
    · rw [max_eq_right hb] at h
      rw [h]
      nlinarith [sq_nonneg (x - b)]
    · rw [max_eq_left hb] at h
      rw [h]
      nlinarith [mul_nonneg hx (neg_nonneg.2 hb), sq_nonneg x]

/-- **The fixed fee** (Laffont-Martimort, p. 354): with `b = e` the certainty equivalent of the
agent's wealth is zero iff `a = (r σ² - 1) e²/2`. -/
theorem claim_9_zero_wealth (r σ a e : ℝ) :
    normalWealth r σ a e (e ^ 2 / 2) e = 0 ↔ a = (r * σ ^ 2 - 1) * (e ^ 2 / 2) := by
  unfold normalWealth
  constructor <;> intro h <;> linarith

/-- **(9.62)** (Laffont-Martimort, p. 354): the principal's expected payoff is `(1 - b) e - a`. -/
theorem equation_9_62 {σ : ℝ} (hσ : σ ≠ 0) (a b e : ℝ) :
    ∫ q, (q - (a + b * q)) *
        ((√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(q - e) ^ 2 / (2 * σ ^ 2))) =
      (1 - b) * e - a := by
  have hv : normalVar σ ≠ 0 := by
    intro h
    exact hσ (pow_eq_zero_iff two_ne_zero |>.1 (congrArg NNReal.toReal h))
  have h1 : ∫ q, (q - (a + b * q)) *
      ((√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(q - e) ^ 2 / (2 * σ ^ 2))) =
      ∫ q, ((1 - b) * q - a) ∂gaussianReal e (normalVar σ) := by
    rw [integral_gaussianReal_eq_integral_smul hv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    have e1 : q - (a + b * q) = (1 - b) * q - a := by ring
    simp only [gaussianPDFReal, smul_eq_mul, e1]
    rw [mul_comm]
    rfl
  have hint : Integrable (fun q : ℝ => (1 - b) * q) (gaussianReal e (normalVar σ)) :=
    ((memLp_id_gaussianReal (μ := e) (v := normalVar σ) 1).integrable (by norm_num)).const_mul _
  rw [h1, integral_sub hint (integrable_const a), integral_const_mul, integral_id_gaussianReal]
  simp

/-- A linear contract `(a, b)` with a recommended effort `e`. -/
structure NormalContract where
  /-- The fixed fee. -/
  a : ℝ
  /-- The slope. -/
  b : ℝ
  /-- The effort. -/
  e : ℝ

/-- **The principal's problem (P)** (Laffont-Martimort, p. 354): the effort is best for the agent,
whose certainty equivalent is at least zero. -/
def NormalFeasible (r σ : ℝ) (K : NormalContract) : Prop :=
  0 ≤ K.e ∧ (∀ x, 0 ≤ x →
    normalWealth r σ K.a K.b (x ^ 2 / 2) x ≤ normalWealth r σ K.a K.b (K.e ^ 2 / 2) K.e) ∧
    0 ≤ normalWealth r σ K.a K.b (K.e ^ 2 / 2) K.e

/-- **(9.63)** (Laffont-Martimort, p. 354). Among all linear contracts exactly one is optimal: its
slope and effort are `e^SB = 1/(1 + r σ²)` and its fixed fee is `(r σ² - 1) (e^SB)²/2`. The effort
is below the first-best effort `1`, the maximiser of `e - e²/2`; the principal's payoff is `e^SB/2`.
-/
theorem equation_9_63 {r σ : ℝ} (hr : 0 < r) (hσ : σ ≠ 0) :
    let eSB := 1 / (1 + r * σ ^ 2)
    (∀ K, IsBest (NormalFeasible r σ) (fun K => (1 - K.b) * K.e - K.a) K ↔
      K = ⟨(r * σ ^ 2 - 1) * (eSB ^ 2 / 2), eSB, eSB⟩) ∧
    (1 - eSB) * eSB - (r * σ ^ 2 - 1) * (eSB ^ 2 / 2) = eSB / 2 ∧
    0 < eSB ∧ eSB < 1 ∧ ∀ e : ℝ, e ≠ 1 → e - e ^ 2 / 2 < 1 - 1 ^ 2 / 2 := by
  intro s
  have hk : 0 < r * σ ^ 2 := mul_pos hr (sq_pos_of_ne_zero hσ)
  have hs : s * (1 + r * σ ^ 2) = 1 := one_div_mul_cancel (by linarith)
  have hs0 : 0 < s := one_div_pos.2 (by linarith)
  have hval : (1 - s) * s - (r * σ ^ 2 - 1) * (s ^ 2 / 2) = s / 2 := by
    linear_combination (-(s / 2)) * hs
  have hf : NormalFeasible r σ ⟨(r * σ ^ 2 - 1) * (s ^ 2 / 2), s, s⟩ :=
    ⟨hs0.le, (claim_9_effort_choice r σ _ s hs0.le).1.2 (max_eq_right hs0.le).symm,
      ((claim_9_zero_wealth r σ _ s).2 rfl).ge⟩
  have hbound : ∀ K, NormalFeasible r σ K → (1 - K.b) * K.e - K.a ≤ s / 2 ∧
      (s / 2 ≤ (1 - K.b) * K.e - K.a → K = ⟨(r * σ ^ 2 - 1) * (s ^ 2 / 2), s, s⟩) := by
    rintro ⟨a, b, e⟩ ⟨h0, h1, h2⟩
    simp only at h0 h1 h2 ⊢
    have he := (claim_9_effort_choice r σ a b h0).1.1 h1
    unfold normalWealth at h2
    rcases le_total 0 b with hb | hb
    · rw [max_eq_right hb] at he
      subst he
      have h3 : s / 2 - (e - (1 + r * σ ^ 2) * (e ^ 2 / 2)) =
          (1 + r * σ ^ 2) / 2 * (e - s) ^ 2 := by
        linear_combination (e - s / 2) * hs
      have h4 : 0 ≤ (1 + r * σ ^ 2) / 2 * (e - s) ^ 2 := by positivity
      refine ⟨by linarith, fun h5 => ?_⟩
      have h6 : (1 + r * σ ^ 2) / 2 * (e - s) ^ 2 = 0 := by linarith
      have h7 : e = s := by
        have := (mul_eq_zero.1 h6).resolve_left (by positivity)
        linarith [pow_eq_zero_iff two_ne_zero |>.1 this]
      subst h7
      have h8 : a = (r * σ ^ 2 - 1) * (s ^ 2 / 2) := by linarith
      rw [h8]
    · rw [max_eq_left hb] at he
      subst he
      have : 0 ≤ r * b ^ 2 * σ ^ 2 := by positivity
      have h3 : (1 - b) * 0 - a ≤ 0 := by linarith
      exact ⟨by linarith, fun h => by linarith⟩
  refine ⟨fun K => ⟨fun h => (hbound K h.1).2 ?_, ?_⟩, hval, hs0, ?_, fun e he => ?_⟩
  · have := h.2 _ hf
    simp only at this
    linarith
  · rintro rfl
    refine ⟨hf, fun K hK => ?_⟩
    simp only
    rw [hval]
    exact (hbound K hK).1
  · nlinarith
  · have := sq_pos_of_ne_zero (sub_ne_zero.2 he)
    nlinarith

/-- **Comparative statics** (Laffont-Martimort, p. 354): the second-best effort decreases strictly
with the risk aversion `r` and with the variance `σ²`. -/
theorem claim_9_normal_statics {r r' v v' : ℝ} (hr : 0 < r) (hv : 0 < v) :
    (r < r' → 1 / (1 + r' * v) < 1 / (1 + r * v)) ∧
      (v < v' → 1 / (1 + r * v') < 1 / (1 + r * v)) := by
  have h := mul_pos hr hv
  constructor <;> intro hlt <;> refine one_div_lt_one_div_of_lt (by linarith) ?_
  · linarith [mul_lt_mul_of_pos_right hlt hv]
  · linarith [mul_lt_mul_of_pos_left hlt hr]

end Incentives.LimitsExtensions
