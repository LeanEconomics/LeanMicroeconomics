/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Aggregation.Convexification

/-!
# Scalar inner radius

Kreps, Definition 13.9 and Proposition 13.10(c), p. 320. The scalar is the infimum
of nonnegative radius certificates, in the extended nonnegative reals. An empty set
of finite certificates has infimum infinity. No attainment is built into this definition.
-/

namespace Kreps.Aggregation

open scoped Pointwise NNReal ENNReal

/-- **Definition 13.9** (Kreps, p. 320), with an infimum convention that is meaningful
for arbitrary sets. Finite certificates retain exactly the book's convex-combination
condition; a set without any finite certificate has infinite inner radius. -/
noncomputable def innerRadius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Set E) : ℝ≥0∞ := ⨅ r : ℝ≥0, ⨅ (_ : InnerRadiusBound X r), (r : ℝ≥0∞)

/-- Increasing the allowed radius preserves a radius certificate. -/
theorem InnerRadiusBound.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {r s : ℝ} (h : InnerRadiusBound X r) (hrs : r ≤ s) :
    InnerRadiusBound X s := by
  intro x hx
  exact convexHull_mono (Set.inter_subset_inter_right _
    (Metric.closedBall_subset_closedBall hrs)) (h x hx)

/-- Every nonnegative certificate bounds the scalar inner radius. -/
theorem innerRadius_le_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {r : ℝ} (hr : 0 ≤ r) (h : InnerRadiusBound X r) :
    innerRadius X ≤ ENNReal.ofReal r := by
  unfold innerRadius
  refine iInf_le_of_le (⟨r, hr⟩ : ℝ≥0) (iInf_le_of_le h ?_)
  exact le_of_eq (ENNReal.ofReal_eq_coe_nnreal hr).symm

/-- Every finite radius strictly above the scalar inner radius is a certificate.
This assertion does not assume the infimum is attained. -/
theorem innerRadiusBound_of_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {r : ℝ≥0} (hr : innerRadius X < r) : InnerRadiusBound X r := by
  simp only [innerRadius, iInf_lt_iff] at hr
  obtain ⟨s, hs, hsr⟩ := hr
  exact hs.mono (by exact_mod_cast hsr.le)

/-- A positive enlargement of a finite scalar inner radius is a radius certificate. -/
theorem innerRadiusBound_toReal_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} (hX : innerRadius X ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    InnerRadiusBound X ((innerRadius X).toReal + ε) := by
  let r : ℝ≥0 := ⟨(innerRadius X).toReal + ε, add_nonneg ENNReal.toReal_nonneg hε.le⟩
  have hr : innerRadius X < (r : ℝ≥0∞) := by
    apply (ENNReal.toReal_lt_toReal hX ENNReal.coe_ne_top).mp
    change (innerRadius X).toReal < (innerRadius X).toReal + ε
    linarith
  exact innerRadiusBound_of_lt hr

/-- Convex sets have scalar inner radius zero, as stated after Definition 13.9. -/
theorem innerRadius_eq_zero_of_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : Set E} (hX : Convex ℝ X) : innerRadius X = 0 := by
  apply le_antisymm _ bot_le
  simpa using innerRadius_le_of_bound (le_refl 0) (innerRadiusBound_zero_of_convex hX)

/-- A bounded set has its diameter as a finite radius certificate. -/
theorem innerRadiusBound_diam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} (hX : Bornology.IsBounded X) : InnerRadiusBound X (Metric.diam X) := by
  intro x hx
  apply convexHull_mono (s := X) ?_ hx
  intro y hy
  refine ⟨hy, ?_⟩
  obtain ⟨z, hz, hdist⟩ := convexHull_exists_dist_ge hx y
  exact (Metric.mem_closedBall).mpr (by
    rw [dist_comm]
    exact hdist.trans (Metric.dist_le_diam_of_mem hX hz hy))

/-- Bounded sets have finite inner radius (Kreps, p. 320). -/
theorem innerRadius_lt_top_of_isBounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : Set E} (hX : Bornology.IsBounded X) : innerRadius X < ∞ :=
  lt_of_le_of_lt (innerRadius_le_of_bound Metric.diam_nonneg (innerRadiusBound_diam hX))
    ENNReal.ofReal_lt_top

/-- For a finite set the infimum is attained: every nonnegative scalar upper bound
for its inner radius is already a radius certificate. -/
theorem innerRadiusBound_iff_of_finite {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : Set E} (hX : X.Finite) {r : ℝ} (hr : 0 ≤ r) :
    InnerRadiusBound X r ↔ innerRadius X ≤ ENNReal.ofReal r := by
  refine ⟨innerRadius_le_of_bound hr, ?_⟩
  intro h x hx
  have hfinite : innerRadius X ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hreal : (innerRadius X).toReal ≤ r := by
    simpa [ENNReal.toReal_ofReal hr] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  let S : Set E := {y | y ∈ X ∧ r < dist y x}
  by_cases hS : S.Nonempty
  · obtain ⟨z, hz, hmin⟩ := Set.exists_min_image S (fun y => dist y x)
      (hX.subset fun _ hy => hy.1) hS
    let ε : ℝ := (dist z x - r) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith [hz.2]
    have hcert : InnerRadiusBound X (r + ε) :=
      (innerRadiusBound_toReal_add hfinite hε).mono (by linarith)
    apply convexHull_mono (s := X ∩ Metric.closedBall x (r + ε)) ?_ (hcert x hx)
    rintro y ⟨hy, hyr⟩
    refine ⟨hy, ?_⟩
    rw [Metric.mem_closedBall] at hyr ⊢
    by_contra hybad
    have hzy := hmin y ⟨hy, lt_of_not_ge hybad⟩
    dsimp [ε] at hyr
    linarith [hz.2]
  · apply convexHull_mono (s := X) ?_ hx
    intro y hy
    refine ⟨hy, ?_⟩
    rw [Metric.mem_closedBall]
    by_contra hbad
    exact hS ⟨y, hy, lt_of_not_ge hbad⟩

/-- Finite sets attain their scalar inner radius in Definition 13.9's original sense. -/
theorem innerRadius_attained_of_finite {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : Set E} (hX : X.Finite) :
    InnerRadiusBound X (innerRadius X).toReal := by
  apply (innerRadiusBound_iff_of_finite hX ENNReal.toReal_nonneg).mpr
  rw [ENNReal.ofReal_toReal (innerRadius_lt_top_of_isBounded hX.isBounded).ne]

/-- The sum of the `k` largest entries of a finite nonnegative family, with all entries
taken if fewer than `k` exist. The finite maximum formulation handles ties and infinity. -/
noncomputable def largestRadiusSum {ι : Type*} [Fintype ι] (k : ℕ) (r : ι → ℝ≥0∞) :
    ℝ≥0∞ := (Finset.univ.powerset.filter fun t => t.card ≤ k).sup fun t => ∑ i ∈ t, r i

/-- Every subfamily of size at most `k` has sum at most the sum of the `k` largest entries. -/
theorem sum_le_largestRadiusSum {ι : Type*} [Fintype ι] (k : ℕ) (r : ι → ℝ≥0∞)
    (t : Finset ι) (ht : t.card ≤ k) : ∑ i ∈ t, r i ≤ largestRadiusSum k r := by
  classical
  exact Finset.le_sup (f := fun t : Finset ι => ∑ i ∈ t, r i)
    (by simp [ht])

/-- The finite maximum defining the largest-radii sum is attained by a subfamily. -/
theorem largestRadiusSum_attained {ι : Type*} [Fintype ι] (k : ℕ) (r : ι → ℝ≥0∞) :
    ∃ t : Finset ι, t.card ≤ k ∧ largestRadiusSum k r = ∑ i ∈ t, r i := by
  classical
  have hne : (Finset.univ.powerset.filter fun t : Finset ι => t.card ≤ k).Nonempty :=
    ⟨∅, by simp⟩
  obtain ⟨t, ht, he⟩ := Finset.exists_mem_eq_sup _ hne (fun t : Finset ι => ∑ i ∈ t, r i)
  exact ⟨t, (Finset.mem_filter.mp ht).2, he⟩

/-- Scalar Shapley–Folkman bound: bounding the sums of individual inner radii over
all subfamilies of size at most dimension bounds the aggregate inner radius. No
individual radius is assumed attained, finite, or to bound the diameter. -/
theorem innerRadius_minkowski_le {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (X : ι → Set E) (R : ℝ≥0∞)
    (hR : ∀ t : Finset ι, t.card ≤ Module.finrank ℝ E → ∑ i ∈ t, innerRadius (X i) ≤ R) :
    innerRadius (∑ i, X i) ≤ R := by
  classical
  by_cases hdim : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hdim
    have hconv : Convex ℝ (∑ i, X i) := by
      intro x hx y _ a b _ _ _
      simpa only [Subsingleton.elim (a • x + b • y) x] using hx
    rw [innerRadius_eq_zero_of_convex hconv]
    exact bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hRfin => ?_
  have hfinite : ∀ i, innerRadius (X i) ≠ ∞ := by
    intro i
    have hi : innerRadius (X i) ≤ R := by
      simpa using hR {i} (by simp; omega)
    exact ne_top_of_le_ne_top hRfin.ne hi
  let N := Fintype.card ι
  let δ : ℝ := (ε : ℝ) / (N + 1)
  have hεr : 0 < (ε : ℝ) := by exact_mod_cast hε
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδbound : (N : ℝ) * δ ≤ ε := by
    have heq : δ * (N + 1) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have hcert : InnerRadiusBound (∑ i, X i) (R.toReal + N * δ) := by
    apply proposition_13_10_c X (fun i => (innerRadius (X i)).toReal + δ)
    · exact fun i => innerRadiusBound_toReal_add (hfinite i) hδ
    · intro t ht
      have hsum : ∑ i ∈ t, (innerRadius (X i)).toReal ≤ R.toReal := by
        rw [← ENNReal.toReal_sum (fun i _ => hfinite i)]
        exact ENNReal.toReal_mono hRfin.ne (hR t ht)
      have hcard : (t.card : ℝ) ≤ N := by exact_mod_cast t.card_le_univ
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      exact add_le_add hsum (mul_le_mul_of_nonneg_right hcard hδ.le)
  calc
    innerRadius (∑ i, X i) ≤ ENNReal.ofReal (R.toReal + N * δ) :=
      innerRadius_le_of_bound (by positivity) hcert
    _ ≤ ENNReal.ofReal (R.toReal + ε) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = R + ε := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ε.coe_nonneg,
        ENNReal.ofReal_toReal hRfin.ne, ENNReal.ofReal_coe_nnreal]

/-- **Proposition 13.10(c)** (Kreps, p. 320), for the scalar inner radius with the
infimum convention. The right side is the sum of the dimension-many largest radii,
including infinite radii and the case of fewer sets than dimensions. -/
theorem proposition_13_10_c_scalar {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (X : ι → Set E) :
    innerRadius (∑ i, X i) ≤
      largestRadiusSum (Module.finrank ℝ E) (fun i => innerRadius (X i)) :=
  innerRadius_minkowski_le X _ (sum_le_largestRadiusSum _ _)

/-- Positive scaling gives the corresponding scalar inner-radius upper bound,
including sets with infinite inner radius. -/
theorem innerRadius_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Set E) {c : ℝ} (hc : 0 < c) :
    innerRadius (c • X) ≤ ENNReal.ofReal c * innerRadius X := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  change innerRadius (c • X) ≤
    ENNReal.ofReal c * ⨅ r : ℝ≥0, ⨅ (_ : InnerRadiusBound X r), (r : ℝ≥0∞)
  simp_rw [ENNReal.mul_iInf_of_ne hc0 ENNReal.ofReal_ne_top]
  refine le_iInf fun r => le_iInf fun hr => ?_
  have h := innerRadius_le_of_bound (mul_nonneg hc.le r.coe_nonneg)
    (innerRadiusBound_smul hc.le hr)
  simpa [ENNReal.ofReal_mul hc.le] using h

/-- Positive scaling multiplies the scalar inner radius exactly (Kreps, p. 320).
The result includes nonattained and infinite radii. -/
theorem innerRadius_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Set E) {c : ℝ} (hc : 0 < c) :
    innerRadius (c • X) = ENNReal.ofReal c * innerRadius X := by
  apply le_antisymm (innerRadius_smul_le X hc)
  have h := innerRadius_smul_le (c • X) (inv_pos.mpr hc)
  rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h
  have hm : ENNReal.ofReal c * innerRadius X ≤
      ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * innerRadius (c • X)) := by gcongr
  simpa [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne'] using hm

/-- **Corollary 13.11**, scalar finite-sum form (Kreps, p. 320). A common scalar
inner-radius bound gives a bound independent of the number of heterogeneous summands. -/
theorem corollary_13_11_sum_scalar {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] (X : ι → Set E)
    (B : ℝ≥0∞) (hX : ∀ i, innerRadius (X i) ≤ B) :
    innerRadius (∑ i, X i) ≤ Module.finrank ℝ E * B := by
  apply innerRadius_minkowski_le
  intro t ht
  calc
    ∑ i ∈ t, innerRadius (X i) ≤ ∑ _i ∈ t, B := Finset.sum_le_sum fun i _ => hX i
    _ = t.card * B := by simp
    _ ≤ Module.finrank ℝ E * B := by gcongr

/-- **Corollary 13.11**, scalar per-capita form (Kreps, p. 320). -/
theorem corollary_13_11_average_scalar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hn : 0 < n) (X : Fin n → Set E)
    (B : ℝ≥0∞) (hX : ∀ i, innerRadius (X i) ≤ B) :
    innerRadius ((n : ℝ)⁻¹ • ∑ i, X i) ≤ (Module.finrank ℝ E * B) / n := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [innerRadius_smul _ (inv_pos.mpr hnR)]
  calc
    ENNReal.ofReal (n : ℝ)⁻¹ * innerRadius (∑ i, X i) ≤
        ENNReal.ofReal (n : ℝ)⁻¹ * (Module.finrank ℝ E * B) := by
      gcongr
      exact corollary_13_11_sum_scalar X B hX
    _ = (Module.finrank ℝ E * B) / n := by
      rw [ENNReal.ofReal_inv_of_pos hnR]
      simp [div_eq_mul_inv, mul_comm]

/-- **Corollary 13.11** for a sequence and every positive partial-sum length, exactly
the quantification used in Kreps, p. 320. No radius certificate is assumed at `B`. -/
theorem corollary_13_11 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ℕ → Set E) (B : ℝ≥0∞)
    (hX : ∀ i, innerRadius (X i) ≤ B) (n : ℕ) (hn : 0 < n) :
    innerRadius (∑ i : Fin n, X i) ≤ Module.finrank ℝ E * B ∧
      innerRadius ((n : ℝ)⁻¹ • ∑ i : Fin n, X i) ≤ (Module.finrank ℝ E * B) / n :=
  ⟨corollary_13_11_sum_scalar (fun i : Fin n => X i) B (fun i => hX i),
    corollary_13_11_average_scalar hn (fun i : Fin n => X i) B (fun i => hX i)⟩

end Kreps.Aggregation
