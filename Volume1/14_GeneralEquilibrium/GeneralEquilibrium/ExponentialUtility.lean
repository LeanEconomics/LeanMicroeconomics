/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.ExchangeWelfare
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Strictly concave preferences for the Edgeworth examples

Kreps I, Problem 14.1(a), p. 355. Two negative exponential terms give continuous,
strictly increasing and strictly concave utilities when the nonnegative linear
features jointly distinguish bundles. These general supporting inequalities are
used to certify the literal boundary and interior efficiency constructions.
-/

namespace Kreps.GeneralEquilibrium

variable {k : ℕ}

/-- A positive weighted sum of two negative exponentials of linear consumption features. -/
noncomputable def twoExpUtility (a b : Fin k → ℝ) (c : ℝ) (x : Fin k → ℝ) : ℝ :=
  -Real.exp (-(a ⬝ᵥ x)) - c * Real.exp (-(b ⬝ᵥ x))

/-- The two-feature utility is continuous on the entire commodity space. -/
theorem twoExpUtility_continuous (a b : Fin k → ℝ) (c : ℝ) :
    Continuous (twoExpUtility a b c) := by unfold twoExpUtility; fun_prop

/-- An exponential term obeys its global supporting-line inequality. -/
theorem negativeExp_support (s t : ℝ) :
    -Real.exp (-s) + Real.exp (-t) ≤ Real.exp (-t) * (s - t) := by
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t - s))
    (Real.exp_pos (-t)).le
  have he : Real.exp (-t) * Real.exp (t - s) = Real.exp (-s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he] at hh
  nlinarith

/-- Both feature gradients support the complete utility, without a local approximation. -/
theorem twoExpUtility_support (a b : Fin k → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (x y : Fin k → ℝ) :
    twoExpUtility a b c y - twoExpUtility a b c x ≤
      Real.exp (-(a ⬝ᵥ x)) * (a ⬝ᵥ (y - x)) +
        c * Real.exp (-(b ⬝ᵥ x)) * (b ⬝ᵥ (y - x)) := by
  have ha := negativeExp_support (a ⬝ᵥ y) (a ⬝ᵥ x)
  have hb := mul_le_mul_of_nonneg_left (negativeExp_support (b ⬝ᵥ y) (b ⬝ᵥ x)) hc
  simp only [twoExpUtility, dotProduct_sub]
  nlinarith

/-- Distinguishing linear features make the utility strictly concave. -/
theorem twoExpUtility_strictConcave (a b : Fin k → ℝ) {c : ℝ} (hc : 0 < c)
    (hsep : ∀ x y : Fin k → ℝ, a ⬝ᵥ x = a ⬝ᵥ y → b ⬝ᵥ x = b ⬝ᵥ y → x = y) :
    StrictConcaveOn ℝ Set.univ (twoExpUtility a b c) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy s t hs ht hst
  have ha := convexOn_exp.2 (Set.mem_univ (-(a ⬝ᵥ x)))
    (Set.mem_univ (-(a ⬝ᵥ y))) hs.le ht.le hst
  have hb := convexOn_exp.2 (Set.mem_univ (-(b ⬝ᵥ x)))
    (Set.mem_univ (-(b ⬝ᵥ y))) hs.le ht.le hst
  have hlin (v : Fin k → ℝ) : -(v ⬝ᵥ (s • x + t • y)) =
      s * -(v ⬝ᵥ x) + t * -(v ⬝ᵥ y) := by
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  simp only [smul_eq_mul] at ha hb
  simp only [twoExpUtility, hlin, smul_eq_mul]
  by_cases he : a ⬝ᵥ x = a ⬝ᵥ y
  · have hn : -(b ⬝ᵥ x) ≠ -(b ⬝ᵥ y) := by
      intro hh
      exact hxy (hsep x y he (neg_injective hh))
    have hh := strictConvexOn_exp.2 (Set.mem_univ (-(b ⬝ᵥ x)))
      (Set.mem_univ (-(b ⬝ᵥ y))) hn hs ht hst
    simp only [smul_eq_mul] at hh
    have hh' := mul_lt_mul_of_pos_left hh hc
    nlinarith
  · have hh := strictConvexOn_exp.2 (Set.mem_univ (-(a ⬝ᵥ x)))
      (Set.mem_univ (-(a ⬝ᵥ y))) (fun hh => he (neg_injective hh)) hs ht hst
    simp only [smul_eq_mul] at hh
    have hb' := mul_le_mul_of_nonneg_left hb hc.le
    nlinarith

/-- Nonnegative features preserve the bundle order in their utility values. -/
theorem twoExpUtility_monotone {a b : Fin k → ℝ} {c : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : 0 ≤ c) :
    Monotone (twoExpUtility a b c) := by
  intro x y hxy
  have ha' : a ⬝ᵥ x ≤ a ⬝ᵥ y :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hxy i) (ha i))
  have hb' : b ⬝ᵥ x ≤ b ⬝ᵥ y :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hxy i) (hb i))
  have hea := Real.exp_le_exp.mpr (neg_le_neg ha')
  have heb := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hb')) hc
  dsimp [twoExpUtility]
  linarith

/-- Strict bundle improvement strictly raises utility when the nonnegative features
assign a positive coefficient to every good. -/
theorem twoExpUtility_strictMono {a b : Fin k → ℝ} {c : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : 0 < c)
    (hcover : ∀ i, 0 < a i ∨ 0 < b i) : StrictMono (twoExpUtility a b c) := by
  intro x y hxy
  have hle : x ≤ y := hxy.le
  obtain ⟨j, hj⟩ : ∃ j, x j < y j := by
    by_contra hn
    push Not at hn
    exact hxy.ne (le_antisymm hle hn)
  have ha' : a ⬝ᵥ x ≤ a ⬝ᵥ y :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hle i) (ha i))
  have hb' : b ⬝ᵥ x ≤ b ⬝ᵥ y :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hle i) (hb i))
  rcases hcover j with haj | hbj
  · have hs : a ⬝ᵥ x < a ⬝ᵥ y := Finset.sum_lt_sum
      (fun i _ => mul_le_mul_of_nonneg_left (hle i) (ha i))
      ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left hj haj⟩
    have hea := Real.exp_lt_exp.mpr (neg_lt_neg hs)
    have heb := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hb')) hc.le
    dsimp [twoExpUtility]
    linarith
  · have hs : b ⬝ᵥ x < b ⬝ᵥ y := Finset.sum_lt_sum
      (fun i _ => mul_le_mul_of_nonneg_left (hle i) (hb i))
      ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left hj hbj⟩
    have hea := Real.exp_le_exp.mpr (neg_le_neg ha')
    have heb := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg hs)) hc
    dsimp [twoExpUtility]
    linarith

/-- Strict concavity yields the exact strict quasi-concavity inequality for preferences. -/
theorem strictConcave_strictPreferenceMix {u : (Fin k → ℝ) → ℝ}
    (hu : StrictConcaveOn ℝ Set.univ u) {x y : Fin k → ℝ} (hxy : x ≠ y)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    min (u x) (u y) < u (t • x + (1 - t) • y) := by
  have hh : t • u x + (1 - t) • u y < u (t • x + (1 - t) • y) :=
    hu.2 (Set.mem_univ x) (Set.mem_univ y) hxy ht (by linarith) (by ring)
  have hm0 := mul_le_mul_of_nonneg_left (min_le_left (u x) (u y)) ht.le
  have hm1 := mul_le_mul_of_nonneg_left (min_le_right (u x) (u y))
    (show 0 ≤ 1 - t by linarith)
  simp only [smul_eq_mul] at hh
  nlinarith

end Kreps.GeneralEquilibrium
