/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import StrzaleckiBayesianChoice.Experiments

/-!
# Relative entropy on finite sets

Strzalecki, *Stochastic Choice Theory*, p. 92. `relEntropy a b = ∑ x, a x log (a x / b x)` is the
relative entropy, or Kullback-Leibler divergence, of two finite distributions, with the natural
logarithm and the convention `0 log 0 = 0`. It is a real number, and it is the divergence if `a` is
absolutely continuous with respect to `b`; `Divergences.lean` has the version with the value `∞`.
The main result is Gibbs' inequality with its case of equality.
-/

namespace Strzalecki.RationalInattention

open BayesianChoice

variable {K : Type*} [Fintype K]

/-- The relative entropy `∑ x, a x log (a x / b x)`. -/
noncomputable def relEntropy (a b : K → ℝ) : ℝ := ∑ x, a x * Real.log (a x / b x)

/-- One term of Gibbs' inequality. -/
theorem sub_le_mul_log_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b = 0 → a = 0) :
    a - b ≤ a * Real.log (a / b) := by
  rcases ha.eq_or_lt with h1 | h1
  · rw [← h1, zero_mul, zero_sub]
    exact neg_nonpos.2 hb
  have h2 : 0 < b := lt_of_le_of_ne hb fun h3 => h1.ne' (h h3.symm)
  have h3 := Real.log_le_sub_one_of_pos (div_pos h2 h1)
  rw [← inv_div, Real.log_inv]
  have h4 : a * (b / a) = b := mul_div_cancel₀ b h1.ne'
  nlinarith [mul_le_mul_of_nonneg_left h3 h1.le]

/-- Equality in one term of Gibbs' inequality. -/
theorem eq_of_mul_log_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b = 0 → a = 0)
    (he : a * Real.log (a / b) = a - b) : a = b := by
  rcases ha.eq_or_lt with h1 | h1
  · rw [← h1, zero_mul, zero_sub] at he
    linarith
  have h2 : 0 < b := lt_of_le_of_ne hb fun h3 => h1.ne' (h h3.symm)
  by_contra hne
  have h3 := Real.log_lt_sub_one_of_pos (div_pos h2 h1) fun h4 =>
    hne ((div_eq_one_iff_eq h1.ne').1 h4).symm
  rw [← inv_div, Real.log_inv] at he
  have h4 : a * (b / a) = b := mul_div_cancel₀ b h1.ne'
  nlinarith [mul_lt_mul_of_pos_left h3 h1]

/-- **Gibbs' inequality**: relative entropy is nonnegative. -/
theorem relEntropy_nonneg {a b : K → ℝ} (ha : a ∈ beliefSet K) (hb : b ∈ beliefSet K)
    (h : ∀ x, b x = 0 → a x = 0) : 0 ≤ relEntropy a b := by
  have h1 : ∑ x, (a x - b x) ≤ relEntropy a b :=
    Finset.sum_le_sum fun x _ => sub_le_mul_log_div (ha.1 x) (hb.1 x) (h x)
  rwa [Finset.sum_sub_distrib, ha.2, hb.2, sub_self] at h1

/-- **Equality in Gibbs' inequality**: relative entropy is zero only for equal distributions. -/
theorem eq_of_relEntropy_eq_zero {a b : K → ℝ} (ha : a ∈ beliefSet K) (hb : b ∈ beliefSet K)
    (h : ∀ x, b x = 0 → a x = 0) (h0 : relEntropy a b = 0) : a = b := by
  have h1 : ∑ x, (a x - b x) = relEntropy a b := by
    rw [Finset.sum_sub_distrib, ha.2, hb.2, sub_self, h0]
  have h2 := (Finset.sum_eq_sum_iff_of_le fun x _ =>
    sub_le_mul_log_div (ha.1 x) (hb.1 x) (h x)).1 h1
  exact funext fun x => eq_of_mul_log_div (ha.1 x) (hb.1 x) (h x) (h2 x (Finset.mem_univ x)).symm

theorem relEntropy_self (a : K → ℝ) : relEntropy a a = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases h : a x = 0
  · rw [h, zero_mul]
  · rw [div_self h, Real.log_one, mul_zero]

end Strzalecki.RationalInattention
