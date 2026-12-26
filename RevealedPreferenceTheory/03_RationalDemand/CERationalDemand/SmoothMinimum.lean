/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CERationalDemand.StrongConcave
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Smoothing the minimum of finitely many affine functions

An auxiliary result for Theorem 3.13 of Chambers and Echenique, *Revealed Preference Theory*,
p. 50, whose proof the book leaves to Chiappori and Rochet (1987).

The convolution of a concave function with a symmetric smooth bump function is concave and
infinitely differentiable. It stays below every affine function that lies above the original
function, and it does not change the value at a point around which the original function is affine.
`smooth_min_affine` states this for the minimum of finitely many affine functions.
-/

namespace CE.RationalDemand

open MeasureTheory
open scoped Convolution ContDiff

variable {ι : Type*} [Fintype ι]

/-- The average of `g (y - ·)` for the weight of the bump function `φ`. -/
noncomputable def smoothAverage (φ : ContDiffBump (0 : ι → ℝ)) (g : (ι → ℝ) → ℝ) (y : ι → ℝ) : ℝ :=
  ∫ t, φ.normed volume t * g (y - t)

theorem smoothAverage_contDiff (φ : ContDiffBump (0 : ι → ℝ)) {g : (ι → ℝ) → ℝ}
    (hg : Continuous g) : ContDiff ℝ ∞ (smoothAverage φ g) := by
  have h : ContDiff ℝ ∞ (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hg.locallyIntegrable
  exact h

theorem smoothAverage_integrable (φ : ContDiffBump (0 : ι → ℝ)) {g : (ι → ℝ) → ℝ}
    (hg : Continuous g) (y : ι → ℝ) :
    Integrable fun t => φ.normed volume t * g (y - t) :=
  Continuous.integrable_of_hasCompactSupport
    (φ.continuous_normed.mul (hg.comp (continuous_const.sub continuous_id)))
    φ.hasCompactSupport_normed.mul_right

/-- The average of an affine function is the function itself. -/
theorem smoothAverage_affine (φ : ContDiffBump (0 : ι → ℝ)) (c : ℝ) (q y : ι → ℝ) :
    ∫ t, φ.normed volume t * (c + q ⬝ᵥ (y - t)) = c + q ⬝ᵥ y := by
  have hq : Continuous fun t : ι → ℝ => q ⬝ᵥ t :=
    Continuous.dotProduct continuous_const continuous_id
  have hodd : ∫ t, φ.normed volume t * (q ⬝ᵥ t) = 0 := by
    have h := integral_neg_eq_self (fun t : ι → ℝ => φ.normed volume t * (q ⬝ᵥ t)) volume
    simp only [φ.normed_neg, dotProduct_neg, mul_neg, integral_neg] at h
    linarith
  have h1 : Integrable fun t => φ.normed volume t * (c + q ⬝ᵥ y) :=
    φ.integrable_normed.mul_const _
  have h2 : Integrable fun t => φ.normed volume t * (q ⬝ᵥ t) :=
    (φ.continuous_normed.mul hq).integrable_of_hasCompactSupport
      φ.hasCompactSupport_normed.mul_right
  have he : (fun t => φ.normed volume t * (c + q ⬝ᵥ (y - t))) =
      fun t => φ.normed volume t * (c + q ⬝ᵥ y) - φ.normed volume t * (q ⬝ᵥ t) := by
    ext t
    rw [dotProduct_sub]
    ring
  rw [he, integral_sub h1 h2, hodd, integral_mul_const, φ.integral_normed, one_mul, sub_zero]

theorem smoothAverage_mono (φ : ContDiffBump (0 : ι → ℝ)) {f g : (ι → ℝ) → ℝ}
    (hf : Integrable fun t => φ.normed volume t * f t)
    (hg : Integrable fun t => φ.normed volume t * g t) (h : ∀ t, f t ≤ g t) :
    ∫ t, φ.normed volume t * f t ≤ ∫ t, φ.normed volume t * g t :=
  integral_mono hf hg fun t => mul_le_mul_of_nonneg_left (h t) (φ.nonneg_normed t)

/-- Smoothing the minimum of the affine functions `V k + q k · (y - x k)`. The result `S` is
infinitely differentiable, concave, below every one of the functions, increases at least at the rate
`m` if all slopes are at least `m`, and `S (x k) = V k` if the `k`-th function is the smallest one
in a ball around `x k`. -/
theorem smooth_min_affine {κ : Type*} [Finite κ] [Nonempty κ] (x q : κ → ι → ℝ) (V : κ → ℝ)
    {m R : ℝ} (hR : 0 < R) (hq : ∀ k i, m ≤ q k i)
    (hmin : ∀ k, ∀ y ∈ Metric.ball (x k) R, ∀ l,
      V k + q k ⬝ᵥ (y - x k) ≤ V l + q l ⬝ᵥ (y - x l)) :
    ∃ S : (ι → ℝ) → ℝ, ContDiff ℝ ∞ S ∧ ConcaveOn ℝ Set.univ S ∧
      (∀ k y, S y ≤ V k + q k ⬝ᵥ (y - x k)) ∧ (∀ k, S (x k) = V k) ∧
      ∀ y z, y ≤ z → m * ∑ i, (z i - y i) ≤ S z - S y := by
  cases nonempty_fintype κ
  let a : κ → (ι → ℝ) → ℝ := fun k y => V k + q k ⬝ᵥ (y - x k)
  have hac : ∀ k, Continuous (a k) := fun k => continuous_const.add
    (Continuous.dotProduct continuous_const (continuous_id.sub continuous_const))
  let G : (ι → ℝ) → ℝ := fun y => Finset.univ.inf' Finset.univ_nonempty fun k => a k y
  have hGle : ∀ k y, G y ≤ a k y := fun k y => Finset.inf'_le _ (Finset.mem_univ k)
  have hGex : ∀ y, ∃ k, G y = a k y := fun y =>
    let ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun k => a k y
    ⟨k, hk⟩
  have hGc : Continuous G := Continuous.finset_inf'_apply _ fun k _ => hac k
  have hGconc : ∀ y z : ι → ℝ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t = 1 →
      s * G y + t * G z ≤ G (s • y + t • z) := by
    intro y z s t hs ht hst
    obtain ⟨k, hk⟩ := hGex (s • y + t • z)
    have h1 := mul_le_mul_of_nonneg_left (hGle k y) hs
    have h2 := mul_le_mul_of_nonneg_left (hGle k z) ht
    obtain rfl : t = 1 - s := by linarith
    have h3 : s * a k y + (1 - s) * a k z = a k (s • y + (1 - s) • z) := by
      simp only [a, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    linarith
  have hGm : ∀ y z, y ≤ z → m * ∑ i, (z i - y i) ≤ G z - G y := by
    intro y z hyz
    obtain ⟨k, hk⟩ := hGex z
    have h1 : a k z - a k y = ∑ i, q k i * (z i - y i) := by
      simp only [a, dotProduct_sub]
      rw [add_sub_add_left_eq_sub, sub_sub_sub_cancel_right, dotProduct, dotProduct,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : m * ∑ i, (z i - y i) ≤ ∑ i, q k i * (z i - y i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hq k i) (sub_nonneg.2 (hyz i))
    linarith [hGle k y]
  let φ : ContDiffBump (0 : ι → ℝ) := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  have hint := fun y => smoothAverage_integrable φ hGc y
  have haff : ∀ k y, ∫ t, φ.normed volume t * a k (y - t) = a k y := by
    intro k y
    have h := smoothAverage_affine φ (V k) (q k) (y - x k)
    simp only [a]
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only
    rw [sub_right_comm]
  refine ⟨smoothAverage φ G, smoothAverage_contDiff φ hGc, ⟨convex_univ, ?_⟩, ?_, ?_, ?_⟩
  · intro y _ z _ s t hs ht hst
    simp only [smoothAverage, smul_eq_mul]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint y).const_mul s) ((hint z).const_mul t)]
    refine integral_mono (((hint y).const_mul s).add ((hint z).const_mul t)) (hint _) fun v => ?_
    have h1 := hGconc (y - v) (z - v) s t hs ht hst
    have h2 : s • (y - v) + t • (z - v) = s • y + t • z - v := by
      obtain rfl : t = 1 - s := by linarith
      module
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 (φ.nonneg_normed (μ := volume) v)
    simp only
    linarith
  · intro k y
    change _ ≤ a k y
    rw [← haff k y]
    exact smoothAverage_mono φ (hint y) (smoothAverage_integrable φ (hac k) y)
      fun t => hGle k (y - t)
  · intro k
    have h1 : a k (x k) = V k := by simp [a]
    rw [← h1, ← haff k (x k)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only
    by_cases ht : t ∈ Metric.ball (0 : ι → ℝ) R
    · have hy : x k - t ∈ Metric.ball (x k) R := by
        simpa [Metric.mem_ball, dist_eq_norm] using ht
      have : G (x k - t) = a k (x k - t) :=
        le_antisymm (hGle k _) (Finset.le_inf' _ _ fun l _ => hmin k _ hy l)
      rw [this]
    · have h0 : φ.normed volume t = 0 := by
        rw [← Function.notMem_support, φ.support_normed_eq]
        exact ht
      rw [h0, zero_mul, zero_mul]
  · intro y z hyz
    simp only [smoothAverage]
    rw [← integral_sub (hint z) (hint y)]
    have h1 : m * ∑ i, (z i - y i) = ∫ t, φ.normed volume t * (m * ∑ i, (z i - y i)) := by
      rw [integral_mul_const, φ.integral_normed, one_mul]
    rw [h1]
    refine integral_mono (φ.integrable_normed.mul_const _) ((hint z).sub (hint y)) fun t => ?_
    have h2 := hGm (y - t) (z - t) (sub_le_sub_right hyz t)
    simp only [Pi.sub_apply, sub_sub_sub_cancel_right] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (φ.nonneg_normed (μ := volume) t)
    simp only
    linarith

end CE.RationalDemand
