/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Aggregation.InnerRadius
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The largest-radii interface

The finite-maximum formulation of Proposition 13.10(c) equals the sum of the first
`k` entries of any descending ordering of the individual radii. Ties and infinity
are allowed. This connects the scalar bound to the book's order-statistic wording.
-/

namespace Kreps.Aggregation

open scoped Pointwise ENNReal

/-- An increasing enumeration of a subset of `Fin n` places its `j`th element at
an index no smaller than `j`. -/
theorem orderEmbOfFin_index_le {n : ℕ} (s : Finset (Fin n)) (j : Fin s.card) :
    (j : ℕ) ≤ (s.orderEmbOfFin rfl j : ℕ) := by
  have h : ∀ m : ℕ, ∀ j : Fin s.card, (j : ℕ) = m →
      (j : ℕ) ≤ (s.orderEmbOfFin rfl j : ℕ) := by
    intro m
    induction m with
    | zero => intro j hj; simp [hj]
    | succ m ih =>
      intro j hj
      have hm : m < s.card := by omega
      have hprev := ih ⟨m, hm⟩ rfl
      change m ≤ (s.orderEmbOfFin rfl ⟨m, hm⟩).val at hprev
      have hlt := (s.orderEmbOfFin rfl).strictMono (show (⟨m, hm⟩ : Fin s.card) < j by
        change m < j.val; omega)
      change (s.orderEmbOfFin rfl ⟨m, hm⟩).val < (s.orderEmbOfFin rfl j).val at hlt
      omega
  exact h j.val j rfl

/-- A subfamily of a descending nonnegative list has sum no greater than the equally
long initial segment, and hence no greater than any longer initial segment. -/
theorem sum_antitone_le_initial {n k : ℕ} (hk : k ≤ n) (r : Fin n → ℝ≥0∞)
    (hr : Antitone r) (s : Finset (Fin n)) (hs : s.card ≤ k) :
    ∑ i ∈ s, r i ≤ ∑ j : Fin k, r (j.castLE hk) := by
  classical
  let e := s.orderEmbOfFin rfl
  have heq : ∑ j : Fin s.card, r (e j) = ∑ i ∈ s, r i := by
    calc
      ∑ j : Fin s.card, r (e j) = ∑ i ∈ Finset.univ.image e, r i :=
        (Finset.sum_image (fun _ _ _ _ h => e.injective h)).symm
      _ = ∑ i ∈ s, r i := by rw [Finset.image_orderEmbOfFin_univ]
  rw [← heq]
  apply Finset.sum_le_sum_of_injOn (Fin.castLE hs)
  · intro i _ j _ hij
    exact Fin.castLE_injective hs hij
  · exact Finset.subset_univ _
  · intro j _
    apply hr
    exact orderEmbOfFin_index_le s j
  · intro _ _ _
    exact bot_le

/-- For a descending list, `largestRadiusSum` is literally the sum of its first `k`
entries. Thus the finite maximum used in Proposition 13.10(c) is an order statistic. -/
theorem largestRadiusSum_eq_initial {n k : ℕ} (hk : k ≤ n) (r : Fin n → ℝ≥0∞)
    (hr : Antitone r) :
    largestRadiusSum k r = ∑ j : Fin k, r (j.castLE hk) := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    intro s hs
    exact sum_antitone_le_initial hk r hr s (Finset.mem_filter.mp hs).2
  · let t : Finset (Fin n) := Finset.univ.image (Fin.castLE hk)
    have ht : t.card ≤ k := by
      simp [t, Finset.card_image_of_injective _ (Fin.castLE_injective hk)]
    have h := sum_le_largestRadiusSum k r t ht
    simpa [t, Finset.sum_image, Fin.castLE_injective] using h

/-- Proposition 13.10(c) for sets indexed in descending order of inner radius. -/
theorem proposition_13_10_c_sorted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (X : Fin n → Set E)
    (hX : Antitone fun i => innerRadius (X i)) (hdim : Module.finrank ℝ E ≤ n) :
    innerRadius (∑ i, X i) ≤
      ∑ j : Fin (Module.finrank ℝ E), innerRadius (X (j.castLE hdim)) := by
  simpa only [largestRadiusSum_eq_initial hdim _ hX] using proposition_13_10_c_scalar X

/-- **Proposition 13.10(c)** in exactly `k` Euclidean dimensions. -/
theorem proposition_13_10_c_euclidean {k n : ℕ}
    (X : Fin n → Set (EuclideanSpace ℝ (Fin k))) :
    innerRadius (∑ i, X i) ≤ largestRadiusSum k (fun i => innerRadius (X i)) := by
  simpa using proposition_13_10_c_scalar X

/-- **Corollary 13.11** with a scalar bound and the book's Euclidean metric.
The estimates hold for every positive partial-sum length of the heterogeneous sequence. -/
theorem corollary_13_11_euclidean {k : ℕ} (X : ℕ → Set (EuclideanSpace ℝ (Fin k)))
    (B : ℝ≥0∞) (hX : ∀ i, innerRadius (X i) ≤ B) (n : ℕ) (hn : 0 < n) :
    innerRadius (∑ i : Fin n, X i) ≤ k * B ∧
      innerRadius ((n : ℝ)⁻¹ • ∑ i : Fin n, X i) ≤ (k * B) / n := by
  simpa using corollary_13_11 X B hX n hn

end Kreps.Aggregation
