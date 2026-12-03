/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Fair binary histories and finite expectation identities

Kreps I, Appendix 6, Example 2, pp. 486 and 521–523. Histories record every observed
return, with the most recent signal first. Repeated fair branching defines the exact
expectation at every finite future date. The telescoping value bound applies to arbitrary
history-dependent rewards and candidate values, without stationarity of the policy.
-/

namespace Kreps.DynamicChoice

open Filter
open scoped Topology BigOperators

/-- Expected value after `n` independent fair binary observations, starting at history `h`. -/
noncomputable def binaryExpectation : ℕ → (List Bool → ℝ) → List Bool → ℝ
  | 0, f, h => f h
  | n + 1, f, h => (binaryExpectation n f (false :: h) +
      binaryExpectation n f (true :: h)) / 2

/-- Fair binary expectation preserves constants at every horizon. -/
theorem binaryExpectation_const (n : ℕ) (c : ℝ) (h : List Bool) :
    binaryExpectation n (fun _ => c) h = c := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [binaryExpectation, ih]; ring

/-- Finite binary expectation is additive. -/
theorem binaryExpectation_add (n : ℕ) (f g : List Bool → ℝ) (h : List Bool) :
    binaryExpectation n (fun k => f k + g k) h =
      binaryExpectation n f h + binaryExpectation n g h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [binaryExpectation, ih]; ring

/-- Multiplication by a real constant commutes with binary expectation. -/
theorem binaryExpectation_mul (n : ℕ) (c : ℝ) (f : List Bool → ℝ) (h : List Bool) :
    binaryExpectation n (fun k => c * f k) h = c * binaryExpectation n f h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [binaryExpectation, ih]; ring

/-- Pointwise order is preserved by every finite sequence of fair observations. -/
theorem binaryExpectation_mono (n : ℕ) {f g : List Bool → ℝ} (hfg : ∀ h, f h ≤ g h)
    (h : List Bool) : binaryExpectation n f h ≤ binaryExpectation n g h := by
  induction n generalizing h with
  | zero => exact hfg h
  | succ n ih =>
      simp only [binaryExpectation]
      linarith [ih (false :: h), ih (true :: h)]

/-- Nonnegative rewards have nonnegative finite expected values. -/
theorem binaryExpectation_nonneg (n : ℕ) {f : List Bool → ℝ} (hf : ∀ h, 0 ≤ f h)
    (h : List Bool) : 0 ≤ binaryExpectation n f h := by
  simpa only [binaryExpectation_const] using binaryExpectation_mono n hf h

/-- The final fair observation may be integrated after all preceding observations. -/
theorem binaryExpectation_succ_end (n : ℕ) (f : List Bool → ℝ) (h : List Bool) :
    binaryExpectation n (fun k => (f (false :: k) + f (true :: k)) / 2) h =
      binaryExpectation (n + 1) f h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [binaryExpectation, ih]

/-- Expected utility received before a finite horizon. -/
noncomputable def binaryDiscountedTruncation (δ : ℝ) (r : List Bool → ℝ)
    (N : ℕ) (h : List Bool) : ℝ :=
  ∑ n ∈ Finset.range N, δ ^ n * binaryExpectation n r h

/-- A one-period Bellman bound survives taking any finite preceding expectation. -/
theorem binaryExpectation_bellman_bound (δ : ℝ) (r V : List Bool → ℝ)
    (hb : ∀ h, r h + δ * ((V (false :: h) + V (true :: h)) / 2) ≤ V h)
    (n : ℕ) (h : List Bool) :
    binaryExpectation n r h + δ * binaryExpectation (n + 1) V h ≤ binaryExpectation n V h := by
  have he := binaryExpectation_mono n hb h
  simpa only [binaryExpectation_add, binaryExpectation_mul, binaryExpectation_succ_end] using he

/-- Finite expected rewards plus the remaining discounted value never exceed the initial value. -/
theorem binaryDiscountedTruncation_bound {δ : ℝ} (hδ : 0 ≤ δ) (r V : List Bool → ℝ)
    (hb : ∀ h, r h + δ * ((V (false :: h) + V (true :: h)) / 2) ≤ V h)
    (N : ℕ) (h : List Bool) :
    binaryDiscountedTruncation δ r N h + δ ^ N * binaryExpectation N V h ≤ V h := by
  induction N with
  | zero => simp [binaryDiscountedTruncation, binaryExpectation]
  | succ N ih =>
      have he := mul_le_mul_of_nonneg_left (binaryExpectation_bellman_bound δ r V hb N h)
        (pow_nonneg hδ N)
      simp only [binaryDiscountedTruncation, Finset.sum_range_succ, pow_succ] at *
      nlinarith

/-- A nonnegative candidate value bounds total finite expected rewards. -/
theorem binaryDiscountedTruncation_le {δ : ℝ} (hδ : 0 ≤ δ) (r V : List Bool → ℝ)
    (hV : ∀ h, 0 ≤ V h)
    (hb : ∀ h, r h + δ * ((V (false :: h) + V (true :: h)) / 2) ≤ V h)
    (N : ℕ) (h : List Bool) : binaryDiscountedTruncation δ r N h ≤ V h := by
  have ht := binaryDiscountedTruncation_bound hδ r V hb N h
  have hn := mul_nonneg (pow_nonneg hδ N) (binaryExpectation_nonneg N hV h)
  linarith

/-- The Bellman bound proves summability of nonnegative expected rewards for every history. -/
theorem binary_rewards_summable {δ : ℝ} (hδ : 0 ≤ δ) (r V : List Bool → ℝ)
    (hr : ∀ h, 0 ≤ r h) (hV : ∀ h, 0 ≤ V h)
    (hb : ∀ h, r h + δ * ((V (false :: h) + V (true :: h)) / 2) ≤ V h)
    (h : List Bool) : Summable (fun n => δ ^ n * binaryExpectation n r h) :=
  summable_of_sum_range_le
    (fun n => mul_nonneg (pow_nonneg hδ n) (binaryExpectation_nonneg n hr h))
    (fun N => binaryDiscountedTruncation_le hδ r V hV hb N h)

/-- Every feasible contingent reward process satisfies the infinite expected-utility bound. -/
theorem binary_total_reward_le {δ : ℝ} (hδ : 0 ≤ δ) (r V : List Bool → ℝ)
    (hr : ∀ h, 0 ≤ r h) (hV : ∀ h, 0 ≤ V h)
    (hb : ∀ h, r h + δ * ((V (false :: h) + V (true :: h)) / 2) ≤ V h)
    (h : List Bool) : (∑' n, δ ^ n * binaryExpectation n r h) ≤ V h :=
  (binary_rewards_summable hδ r V hr hV hb h).tsum_le_of_sum_range_le
    (fun N => binaryDiscountedTruncation_le hδ r V hV hb N h)

end Kreps.DynamicChoice
