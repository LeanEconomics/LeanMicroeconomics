/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Aggregation.ConvexificationSupport
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

/-!
# Minkowski aggregation and convexification

Kreps, Proposition 13.10(a,b), pp. 320–324. The finite-dimensional Shapley–Folkman
proof is copied from the repository's MWG Chapter 17 and applied to Minkowski sums.
The statements also cover empty component sets and an empty index type.
-/

namespace Kreps.Aggregation

open scoped Pointwise

/-- **Proposition 13.10(a)** (Kreps, p. 320): convex hull commutes with finite
Minkowski summation. -/
theorem proposition_13_10_a {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    (X : ι → Set E) :
    convexHull ℝ (∑ i, X i) = ∑ i, convexHull ℝ (X i) :=
  convexHull_sum Finset.univ X

open Classical in
/-- **Proposition 13.10(b)** (Kreps, p. 320): at most the ambient dimension many
summands of a convexified aggregate need to be drawn outside their original sets. -/
theorem proposition_13_10_b {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (X : ι → Set E) {x : E}
    (hx : x ∈ convexHull ℝ (∑ i, X i)) :
    ∃ y : ι → E, (∀ i, y i ∈ convexHull ℝ (X i)) ∧ ∑ i, y i = x ∧
      (Finset.univ.filter fun i => y i ∉ X i).card ≤ Module.finrank ℝ E := by
  rw [proposition_13_10_a] at hx
  obtain ⟨z, hz, rfl⟩ := (Set.mem_finsetSum _ _ _).mp hx
  exact Convexification.shapley_folkman X z (fun i => hz (Finset.mem_univ i))

/-- A radius certificate in **Definition 13.9** (Kreps, p. 320). Every point of the
convex hull is a convex combination of original points within radius `r`. Keeping
certificates explicit avoids presupposing that an infimum radius is attained. -/
def InnerRadiusBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Set E) (r : ℝ) : Prop :=
  ∀ x ∈ convexHull ℝ X, x ∈ convexHull ℝ (X ∩ Metric.closedBall x r)

/-- Convex sets have inner-radius certificate zero (Kreps, p. 320). -/
theorem innerRadiusBound_zero_of_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : Set E} (hX : Convex ℝ X) : InnerRadiusBound X 0 := by
  intro x hx
  apply subset_convexHull ℝ
  exact ⟨(hX.convexHull_eq ▸ hx), by simp⟩

/-- **Proposition 13.10(c)** (Kreps, p. 320), in radius-certificate form. Any bound
for sums of at most `dim E` individual radii bounds the aggregate radius. Taking the
sum of the largest such radii gives the book's order-statistic formulation. -/
theorem proposition_13_10_c {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (X : ι → Set E) (r : ι → ℝ) (R : ℝ)
    (hr : ∀ i, InnerRadiusBound (X i) (r i))
    (hR : ∀ t : Finset ι, t.card ≤ Module.finrank ℝ E → ∑ i ∈ t, r i ≤ R) :
    InnerRadiusBound (∑ i, X i) R := by
  classical
  intro x hx
  obtain ⟨y, hy, hsum, hcard⟩ := proposition_13_10_b X hx
  let T : ι → Set E := fun i => if y i ∈ X i then {y i} else X i ∩ Metric.closedBall (y i) (r i)
  have hyT : ∀ i, y i ∈ convexHull ℝ (T i) := by
    intro i
    by_cases hi : y i ∈ X i
    · simp [T, hi]
    · simpa [T, hi] using hr i (y i) (hy i)
  have hsumT : x ∈ convexHull ℝ (∑ i, T i) := by
    rw [proposition_13_10_a]
    exact (Set.mem_finsetSum _ _ _).mpr ⟨y, fun _ => hyT _, hsum⟩
  apply convexHull_mono (s := ∑ i, T i) (t := (∑ i, X i) ∩ Metric.closedBall x R) ?_ hsumT
  intro z hz
  obtain ⟨w, hw, rfl⟩ := (Set.mem_finsetSum _ _ _).mp hz
  have hwT : ∀ i, w i ∈ T i := fun i => hw (Finset.mem_univ i)
  have hwX : ∀ i, w i ∈ X i := by
    intro i
    by_cases hi : y i ∈ X i
    · have hwi : w i = y i := by simpa [T, hi] using hwT i
      rwa [hwi]
    · exact (show w i ∈ X i ∩ Metric.closedBall (y i) (r i) by
        simpa [T, hi] using hwT i).1
  refine ⟨(Set.mem_finsetSum _ _ _).mpr ⟨w, fun _ => hwX _, rfl⟩, ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm, ← hsum, ← Finset.sum_sub_distrib]
  calc
    ‖∑ i, (w i - y i)‖ ≤ ∑ i, ‖w i - y i‖ := norm_sum_le _ _
    _ ≤ ∑ i, if y i ∉ X i then r i else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : y i ∈ X i
      · have hwi : w i = y i := by simpa [T, hi] using hwT i
        simp [hwi, hi]
      · have hwi := (show w i ∈ X i ∩ Metric.closedBall (y i) (r i) by
          simpa [T, hi] using hwT i).2
        simpa [hi, Metric.mem_closedBall, dist_eq_norm] using hwi
    _ = ∑ i ∈ Finset.univ.filter (fun i => y i ∉ X i), r i := by rw [Finset.sum_filter]
    _ ≤ R := hR _ hcard

/-- **Corollary 13.11**, unscaled part (Kreps, p. 320). A common radius bound `B`
gives the dimension-times-`B` bound for every finite heterogeneous aggregate. -/
theorem corollary_13_11_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (X : ι → Set E) {B : ℝ} (hB : 0 ≤ B)
    (hX : ∀ i, InnerRadiusBound (X i) B) :
    InnerRadiusBound (∑ i, X i) (Module.finrank ℝ E * B) := by
  apply proposition_13_10_c X (fun _ => B) _ hX
  intro t ht
  simpa using mul_le_mul_of_nonneg_right (show (t.card : ℝ) ≤ Module.finrank ℝ E by
    exact_mod_cast ht) hB

/-- Scaling a radius certificate scales its bound by the nonnegative scalar
(Kreps, the justification following Corollary 13.11, p. 320). -/
theorem innerRadiusBound_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {r c : ℝ} (hc : 0 ≤ c) (hX : InnerRadiusBound X r) :
    InnerRadiusBound (c • X) (c * r) := by
  intro x hx
  rw [convexHull_smul] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hcy : c • y ∈ convexHull ℝ (c • (X ∩ Metric.closedBall y r)) := by
    rw [convexHull_smul]
    exact ⟨y, hX y hy, rfl⟩
  apply convexHull_mono (s := c • (X ∩ Metric.closedBall y r)) ?_ hcy
  rintro z ⟨w, hw, rfl⟩
  refine ⟨⟨w, hw.1, rfl⟩, ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw.2) hc

/-- **Corollary 13.11**, per-capita part (Kreps, p. 320). Finite heterogeneous sums
with uniform radius bound `B` have averaged radius at most `dim E * B / n`. -/
theorem corollary_13_11_average {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (X : Fin n → Set E) {B : ℝ} (hB : 0 ≤ B)
    (hX : ∀ i, InnerRadiusBound (X i) B) :
    InnerRadiusBound ((n : ℝ)⁻¹ • ∑ i, X i) (Module.finrank ℝ E * B / n) := by
  simpa [div_eq_mul_inv, mul_comm] using
    innerRadiusBound_smul (inv_nonneg.mpr (Nat.cast_nonneg n)) (corollary_13_11_sum X hB hX)

end Kreps.Aggregation
