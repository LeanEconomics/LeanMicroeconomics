/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.ExcessDemandExistence

/-!
# The literal Brouwer price update

Kreps I, Problem 14.8, p. 356. The unnormalized coordinate is
`max {pᵢ, ζᵢ(p) + pᵢ}` and division by the sum of these coordinates normalizes prices.
The map is continuous on the closed simplex, maps that simplex into itself, and every fixed
point has nonpositive excess demand under the weak Walras inequality. Brouwer supplies one.
-/

namespace Kreps.GeneralEquilibrium

open scoped BigOperators

/-- The literal unnormalized coordinate in Problem 14.8. -/
noncomputable def priceUpdateWeights {k : ℕ} (z : (Fin k → ℝ) → Fin k → ℝ)
    (p : Fin k → ℝ) : Fin k → ℝ := fun i => max (p i) (z p i + p i)

/-- The price update of Problem 14.8, divided by its sum of coordinates. -/
noncomputable def brouwerPriceUpdate {k : ℕ} (z : (Fin k → ℝ) → Fin k → ℝ)
    (p : Fin k → ℝ) : Fin k → ℝ :=
  (∑ i, priceUpdateWeights z p i)⁻¹ • priceUpdateWeights z p

/-- The maximum formula equals the old price plus the positive part of excess demand. -/
theorem priceUpdateWeights_eq {k : ℕ} (z : (Fin k → ℝ) → Fin k → ℝ)
    (p : Fin k → ℝ) : priceUpdateWeights z p = p + fun i => max (z p i) 0 := by
  ext i
  change max (p i) (z p i + p i) = p i + max (z p i) 0
  by_cases h : z p i ≤ 0
  · rw [max_eq_left (by linarith), max_eq_right h, add_zero]
  · have hp : 0 ≤ z p i := (lt_of_not_ge h).le
    rw [max_eq_right (by linarith), max_eq_left hp]
    ring

/-- The normalizing denominator is at least one, including simplex boundary prices. -/
theorem priceUpdateWeights_sum_ge_one {k : ℕ} (z : (Fin k → ℝ) → Fin k → ℝ)
    {p : Fin k → ℝ} (hp : p ∈ priceSimplex k) : 1 ≤ ∑ i, priceUpdateWeights z p i := by
  rw [← hp.2]
  exact Finset.sum_le_sum fun i _ => le_max_left _ _

/-- The literal update maps every nonnegative normalized price to another such price. -/
theorem brouwerPriceUpdate_mapsTo {k : ℕ} (z : (Fin k → ℝ) → Fin k → ℝ) :
    Set.MapsTo (brouwerPriceUpdate z) (priceSimplex k) (priceSimplex k) := by
  intro p hp
  have hpos : 0 < ∑ i, priceUpdateWeights z p i :=
    zero_lt_one.trans_le (priceUpdateWeights_sum_ge_one z hp)
  refine ⟨fun i => ?_, ?_⟩
  · exact mul_nonneg (inv_nonneg.mpr hpos.le)
      ((hp.1 i).trans (le_max_left _ _))
  · simp only [brouwerPriceUpdate, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hpos.ne'

/-- Continuity of the book's update requires continuity only on the closed simplex. -/
theorem brouwerPriceUpdate_continuous {k : ℕ} {z : (Fin k → ℝ) → Fin k → ℝ}
    (hz : ContinuousOn z (priceSimplex k)) :
    ContinuousOn (brouwerPriceUpdate z) (priceSimplex k) := by
  have hw : ContinuousOn (priceUpdateWeights z) (priceSimplex k) := by
    apply continuousOn_pi.mpr
    intro i
    exact (continuous_apply i).continuousOn.sup
      (((continuous_apply i).comp_continuousOn hz).add (continuous_apply i).continuousOn)
  have hs : ContinuousOn (fun p => ∑ i, priceUpdateWeights z p i) (priceSimplex k) :=
    continuousOn_finsetSum _ fun i _ => (continuous_apply i).comp_continuousOn hw
  exact (hs.inv₀ (fun p hp =>
    (zero_lt_one.trans_le (priceUpdateWeights_sum_ge_one z hp)).ne')).smul hw

/-- Nonpositive positive-part-weighted excess demand forces every coordinate to be
nonpositive: the positive summands would otherwise include a strictly positive square. -/
theorem nonpositive_of_positivePart_value_nonpositive {k : ℕ} (v : Fin k → ℝ)
    (hv : (fun i => max (v i) 0) ⬝ᵥ v ≤ 0) : ∀ i, v i ≤ 0 := by
  have hnon : ∀ i ∈ Finset.univ, 0 ≤ max (v i) 0 * v i := by
    intro i _
    rcases le_total (v i) 0 with hi | hi
    · rw [max_eq_right hi, zero_mul]
    · rw [max_eq_left hi]; exact mul_self_nonneg _
  intro i
  have hi := Finset.single_le_sum hnon (Finset.mem_univ i)
  have hterm : max (v i) 0 * v i ≤ 0 := hi.trans hv
  by_contra hn
  have hip : 0 < v i := lt_of_not_ge hn
  rw [max_eq_left hip.le] at hterm
  exact not_le_of_gt (mul_pos hip hip) hterm

/-- Every fixed point of the literal map clears excess demand weakly; equality in Walras'
law is not required. -/
theorem brouwerPriceUpdate_fixedPoint {k : ℕ} {z : (Fin k → ℝ) → Fin k → ℝ}
    {p : Fin k → ℝ} (hp : p ∈ priceSimplex k) (hw : p ⬝ᵥ z p ≤ 0)
    (hfix : brouwerPriceUpdate z p = p) : ∀ i, z p i ≤ 0 := by
  have hs := priceUpdateWeights_sum_ge_one z hp
  have hpos : 0 < ∑ i, priceUpdateWeights z p i := zero_lt_one.trans_le hs
  have heq := congrArg (fun q => q ⬝ᵥ z p) hfix
  simp only [brouwerPriceUpdate, smul_dotProduct, smul_eq_mul] at heq
  rw [inv_mul_eq_iff_eq_mul₀ hpos.ne', priceUpdateWeights_eq, add_dotProduct] at heq
  have hmul := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs) hw
  rw [priceUpdateWeights_eq] at hmul
  apply nonpositive_of_positivePart_value_nonpositive
  nlinarith

/-- Problem 14.8: Brouwer applied to the literal normalized-maximum map gives a price
with nonpositive excess demand for every continuous function obeying weak Walras' law. -/
theorem problem_14_8 {k : ℕ} (hk : 0 < k) {z : (Fin k → ℝ) → Fin k → ℝ}
    (hz : ContinuousOn z (priceSimplex k))
    (hw : ∀ p ∈ priceSimplex k, p ⬝ᵥ z p ≤ 0) :
    ∃ p ∈ priceSimplex k, ∀ i, z p i ≤ 0 := by
  obtain ⟨p, hp, hfix⟩ := FixedPoint.brouwer (priceSimplex_isCompact k)
    (priceSimplex_convex k) (priceSimplex_nonempty hk)
    (brouwerPriceUpdate_continuous hz) (brouwerPriceUpdate_mapsTo z)
  exact ⟨p, hp, brouwerPriceUpdate_fixedPoint hp (hw p hp) hfix⟩

/-- Zero excess demand supplies a concrete instance: the update is the identity on the simplex. -/
theorem brouwerPriceUpdate_zero {k : ℕ} {p : Fin k → ℝ} (hp : p ∈ priceSimplex k) :
    brouwerPriceUpdate (fun _ => 0) p = p := by
  have hw : priceUpdateWeights (fun _ => 0) p = p := by
    ext i
    simp [priceUpdateWeights]
  simp only [brouwerPriceUpdate, hw, hp.2, inv_one, one_smul]

end Kreps.GeneralEquilibrium
