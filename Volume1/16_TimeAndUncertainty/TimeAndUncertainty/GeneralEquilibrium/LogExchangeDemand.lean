/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.GeneralEquilibrium.PriceProperties
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
Attributed whole-file copy of
Volume1/14_GeneralEquilibrium/GeneralEquilibrium/LogExchangeDemand.lean
at repository commit `da61bce18850eb36f97079feef283b1570dfd0da`.

# Logarithmic demands for the literal exchange exercises

Kreps I, Problem 14.2, p. 355. Logarithms are evaluated on the strictly positive
consumption domain. The elementary tangent inequalities adapt the four lemmas in
Chapter 15's `LogSupport.lean`, revision `6bc0e45b7758f02d56449ad9ebf6c6b8572b4ddd`.
The expenditure-share calculation agrees with Chapter 3's positive logarithmic
demand formula; here it is expressed in the ambient coordinates of `Economy`.
-/

namespace Kreps.TimeAndUncertainty.GeneralEquilibrium

variable {k : ℕ}

/-- The domain of the ordinary unshifted logarithmic utility in the exercise. -/
def positiveLogDomain (k : ℕ) : Set (Fin k → ℝ) := {x | ∀ i, 0 < x i}

/-- A weighted sum of ordinary logarithms, restricted to `positiveLogDomain`. -/
noncomputable def logExchangeUtility (a x : Fin k → ℝ) : ℝ :=
  ∑ i, a i * Real.log (x i)

/-- A positive logarithm lies below its tangent line. -/
theorem logExchange_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log b - Real.log a ≤ (b - a) / a := by
  have hh := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hh
  have he : b / a - 1 = (b - a) / a := by field_simp
  rwa [he] at hh

/-- The logarithmic tangent bound is strict away from its contact point. -/
theorem logExchange_tangent_strict {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : b ≠ a) :
    Real.log b - Real.log a < (b - a) / a := by
  have hdiv : b / a ≠ 1 := fun he => hne ((div_eq_one_iff_eq ha.ne').mp he)
  have hh := Real.log_lt_sub_one_of_pos (div_pos hb ha) hdiv
  rw [Real.log_div hb.ne' ha.ne'] at hh
  have he : b / a - 1 = (b - a) / a := by field_simp
  rwa [he] at hh

/-- Weighted supporting inequalities prove global logarithmic optimality. -/
theorem logExchange_support {a x y : Fin k → ℝ} (ha : ∀ i, 0 < a i)
    (hx : x ∈ positiveLogDomain k) (hy : y ∈ positiveLogDomain k)
    (hb : ∑ i, (a i / x i) * (y i - x i) ≤ 0) :
    logExchangeUtility a y ≤ logExchangeUtility a x := by
  have hh : ∑ i, a i * (Real.log (y i) - Real.log (x i)) ≤
      ∑ i, (a i / x i) * (y i - x i) := by
    apply Finset.sum_le_sum
    intro i _
    convert mul_le_mul_of_nonneg_left (logExchange_tangent (hx i) (hy i)) (ha i).le using 1
    ring
  simp only [mul_sub, Finset.sum_sub_distrib] at hh hb
  exact hh.trans hb |> sub_nonpos.mp

/-- The support is strict whenever a positive-weight coordinate differs. -/
theorem logExchange_support_strict {a x y : Fin k → ℝ} (ha : ∀ i, 0 < a i)
    (hx : x ∈ positiveLogDomain k) (hy : y ∈ positiveLogDomain k)
    (hb : ∑ i, (a i / x i) * (y i - x i) ≤ 0) (hne : y ≠ x) :
    logExchangeUtility a y < logExchangeUtility a x := by
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ x j := Function.ne_iff.mp hne
  have hh : ∑ i, a i * (Real.log (y i) - Real.log (x i)) <
      ∑ i, (a i / x i) * (y i - x i) := by
    apply Finset.sum_lt_sum
    · intro i _
      convert mul_le_mul_of_nonneg_left (logExchange_tangent (hx i) (hy i)) (ha i).le using 1
      ring
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      convert mul_lt_mul_of_pos_left (logExchange_tangent_strict (hx j) (hy j) hj)
        (ha j) using 1
      ring
  simp only [mul_sub, Finset.sum_sub_distrib] at hh hb
  exact sub_neg.mp (hh.trans_le hb)

/-- Raising any positive-weight good raises logarithmic utility. -/
theorem logExchange_desirable {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) (j : Fin k) :
    StrictlyDesirableGood (positiveLogDomain k) (logExchangeUtility a) j := by
  intro y hy t ht
  refine ⟨?_, ?_⟩
  · intro i
    change 0 < y i + t * (Pi.single j (1 : ℝ) : Fin k → ℝ) i
    exact add_pos_of_pos_of_nonneg (hy i)
      (mul_nonneg ht.le (by by_cases hi : i = j <;> simp [hi]))
  · apply Finset.sum_lt_sum
    · intro i _
      by_cases hi : i = j
      · subst i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (hy j) (le_add_of_nonneg_right ht.le)) (ha j).le
      · simp [hi]
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      exact mul_lt_mul_of_pos_left (Real.log_lt_log (hy j) (lt_add_of_pos_right _ ht)) (ha j)

/-- The normalized expenditure-share bundle. -/
noncomputable def logShareBundle (a p : Fin k → ℝ) (w : ℝ) : Fin k → ℝ :=
  fun i => a i * w / p i

/-- Positive weights, wealth and prices put the share bundle in the logarithmic domain. -/
theorem logShareBundle_positive {a p : Fin k → ℝ} {w : ℝ}
    (ha : ∀ i, 0 < a i) (hp : ∀ i, 0 < p i) (hw : 0 < w) :
    logShareBundle a p w ∈ positiveLogDomain k :=
  fun i => div_pos (mul_pos (ha i) hw) (hp i)

/-- Each coordinate receives exactly its utility weight's share of wealth. -/
theorem logShareBundle_value {a p : Fin k → ℝ} {w : ℝ} (hp : ∀ i, 0 < p i) (i : Fin k) :
    p i * logShareBundle a p w i = a i * w := by
  exact mul_div_cancel₀ _ (hp i).ne'

/-- Weights summing to one make the share bundle exhaust wealth. -/
theorem logShareBundle_budget {a p : Fin k → ℝ} {w : ℝ}
    (hp : ∀ i, 0 < p i) (hs : ∑ i, a i = 1) : p ⬝ᵥ logShareBundle a p w = w := by
  simp only [dotProduct, logShareBundle_value hp, ← Finset.sum_mul, hs, one_mul]

/-- The gradient at the share bundle is price divided by wealth. -/
theorem logShareBundle_gradient {a p : Fin k → ℝ} {w : ℝ}
    (ha : ∀ i, 0 < a i) (hp : ∀ i, 0 < p i) (hw : 0 < w) (i : Fin k) :
    a i / logShareBundle a p w i = p i / w := by
  dsimp [logShareBundle]
  field_simp [(ha i).ne', (hp i).ne', hw.ne']

/-- Any affordable positive bundle lies below the share bundle's supporting hyperplane. -/
theorem logShareBundle_support {a p y : Fin k → ℝ} {w : ℝ}
    (ha : ∀ i, 0 < a i) (hp : ∀ i, 0 < p i) (hw : 0 < w)
    (hs : ∑ i, a i = 1) (hb : p ⬝ᵥ y ≤ w) :
    ∑ i, (a i / logShareBundle a p w i) * (y i - logShareBundle a p w i) ≤ 0 := by
  simp only [logShareBundle_gradient ha hp hw]
  have he : (∑ i, (p i / w) * (y i - logShareBundle a p w i)) =
      (p ⬝ᵥ y - p ⬝ᵥ logShareBundle a p w) / w := by
    simp only [dotProduct, ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he, logShareBundle_budget hp hs]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb) hw.le

/-- The share bundle maximizes utility over the complete positive budget. -/
theorem logShareBundle_optimal {a p y : Fin k → ℝ} {w : ℝ}
    (ha : ∀ i, 0 < a i) (hp : ∀ i, 0 < p i) (hw : 0 < w)
    (hs : ∑ i, a i = 1) (hy : y ∈ positiveLogDomain k) (hb : p ⬝ᵥ y ≤ w) :
    logExchangeUtility a y ≤ logExchangeUtility a (logShareBundle a p w) :=
  logExchange_support ha (logShareBundle_positive ha hp hw) hy
    (logShareBundle_support ha hp hw hs hb)

/-- Every global optimizer is the explicit share bundle; no first-order condition is assumed. -/
theorem logShareBundle_unique {a p x : Fin k → ℝ} {w : ℝ}
    (ha : ∀ i, 0 < a i) (hp : ∀ i, 0 < p i) (hw : 0 < w)
    (hs : ∑ i, a i = 1) (hx : x ∈ positiveLogDomain k) (hb : p ⬝ᵥ x ≤ w)
    (ho : ∀ y ∈ positiveLogDomain k, p ⬝ᵥ y ≤ w →
      logExchangeUtility a y ≤ logExchangeUtility a x) : x = logShareBundle a p w := by
  by_contra hn
  have hstrict := logExchange_support_strict ha (logShareBundle_positive ha hp hw) hx
    (logShareBundle_support ha hp hw hs hb) hn
  exact not_lt_of_ge
    (ho _ (logShareBundle_positive ha hp hw) (logShareBundle_budget hp hs).le) hstrict

end Kreps.TimeAndUncertainty.GeneralEquilibrium
