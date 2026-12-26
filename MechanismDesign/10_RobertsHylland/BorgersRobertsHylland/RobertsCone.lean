/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Fintype.Lattice
import Mathlib.LinearAlgebra.Pi
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Roberts' theorem: weights from an additive set of vectors

A step in the proof of Börgers, Proposition 7.7 (p. 136), which the book cites without proof.

Let `S` be a set of vectors in `ℝ^ι` which does not contain zero, is upward closed, open and closed
under addition, and contains `ε - x` for every `x ∉ S` and `ε > 0`. Then `S` is a convex cone
(`robertsCone_smul_mem`), and a hyperplane that separates it from zero gives weights `kᵢ ≥ 0`,
not all zero, with `∑ᵢ kᵢ xᵢ > 0` on `S` (`robertsCone_exists_weights`).
-/

namespace Borgers.RobertsHylland

variable {ι : Type*}

/-- Multiples `n x` with `n ≥ 1` of a vector `x` in an additively closed set are in the set. -/
theorem robertsCone_nat_mul_mem {S : Set (ι → ℝ)} (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    {x : ι → ℝ} (hx : x ∈ S) (n : ℕ) : (fun i => ((n + 1 : ℕ) : ℝ) * x i) ∈ S := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have := hadd _ ih x hx
    convert this using 1
    funext i
    simp only [Pi.add_apply]
    push_cast
    ring

/-- The set `S` is a cone. If `x ∈ S` and `t x ∉ S`, then `S` contains `ε - t x` for all `ε > 0`,
and a sum of multiples of `ε - t x` and of a vector slightly below `x` is negative. -/
theorem robertsCone_smul_mem [Finite ι] {S : Set (ι → ℝ)} (h0 : (0 : ι → ℝ) ∉ S)
    (hup : ∀ x ∈ S, ∀ y : ι → ℝ, (∀ i, x i ≤ y i) → y ∈ S)
    (hop : ∀ x ∈ S, ∃ δ > 0, (fun i => x i - δ) ∈ S) (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (hcompl : ∀ x, x ∉ S → ∀ ε > 0, (fun i => ε - x i) ∈ S) {x : ι → ℝ} (hx : x ∈ S) {t : ℝ}
    (ht : 0 < t) : t • x ∈ S := by
  by_contra h
  obtain ⟨δ, hδ, hxδ⟩ := hop x hx
  obtain ⟨M, hM⟩ := (Set.finite_range fun i => |x i|).bddAbove
  have hM' : ∀ i, |x i| ≤ M := fun i => hM ⟨i, rfl⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((M + 1) / (t * δ))
  have htδ : 0 < t * δ := mul_pos ht hδ
  rw [div_lt_iff₀ htδ] at hn
  -- `N = n + 1` multiples of `1 / N - t x`, and `m + 1` multiples of `x - δ`, `m = ⌊N t⌋`
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h1 := robertsCone_nat_mul_mem hadd (hcompl _ h (1 / ((n + 1 : ℕ) : ℝ)) (by positivity)) n
  set m := ⌊((n + 1 : ℕ) : ℝ) * t⌋₊ with hm
  have hm1 : (m : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * t := Nat.floor_le (by positivity)
  have hm2 : ((n + 1 : ℕ) : ℝ) * t < m + 1 := Nat.lt_floor_add_one _
  have h2 := robertsCone_nat_mul_mem hadd hxδ m
  refine h0 (hup _ (hadd _ h1 _ h2) 0 fun i => ?_)
  have e : ((n + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) - (t • x) i) =
      1 - ((n + 1 : ℕ) : ℝ) * t * x i := by
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  simp only [Pi.add_apply, Pi.zero_apply]
  rw [e]
  push_cast at hm1 hm2 ⊢
  have hx1 := (le_abs_self (x i)).trans (hM' i)
  have hM0 := (abs_nonneg (x i)).trans (hM' i)
  have h3 : ((m : ℝ) + 1 - (n + 1) * t) * x i ≤ 1 * M :=
    (mul_le_mul_of_nonneg_left hx1 (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hM0)
  have h4 : (n + 1) * t * δ ≤ ((m : ℝ) + 1) * δ := mul_le_mul_of_nonneg_right hm2.le hδ.le
  nlinarith

/-- **Weights by separation.** The set `S` is an open convex cone without zero, and the normal
vector of a hyperplane which separates it from zero is nonnegative because `S` is upward closed. -/
theorem robertsCone_exists_weights [Fintype ι] {S : Set (ι → ℝ)} (h0 : (0 : ι → ℝ) ∉ S)
    (hup : ∀ x ∈ S, ∀ y : ι → ℝ, (∀ i, x i ≤ y i) → y ∈ S)
    (hop : ∀ x ∈ S, ∃ δ > 0, (fun i => x i - δ) ∈ S) (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (hcompl : ∀ x, x ∉ S → ∀ ε > 0, (fun i => ε - x i) ∈ S) :
    ∃ k : ι → ℝ, (∀ i, 0 ≤ k i) ∧ (∃ i, 0 < k i) ∧ ∀ x ∈ S, 0 < ∑ i, k i * x i := by
  classical
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha
    · obtain rfl : b = 1 := by linarith
      simpa using hy
    rcases hb.eq_or_lt with rfl | hb
    · obtain rfl : a = 1 := by linarith
      simpa using hx
    exact hadd _ (robertsCone_smul_mem h0 hup hop hadd hcompl hx ha) _
      (robertsCone_smul_mem h0 hup hop hadd hcompl hy hb)
  have hopen : IsOpen S := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨δ, hδ, hxδ⟩ := hop x hx
    refine Filter.mem_of_superset ((isOpen_set_pi (s := fun i => Set.Ioi (x i - δ))
      Set.finite_univ fun i _ => isOpen_Ioi).mem_nhds fun i _ => ?_) fun y hy => ?_
    · exact sub_lt_self _ hδ
    · exact hup _ hxδ y fun i => (hy i (Set.mem_univ i)).le
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv hopen h0
  let k : ι → ℝ := fun i => -f fun j => if i = j then 1 else 0
  have hk : ∀ x, ∑ i, k i * x i = -f x := fun x => by
    have := LinearMap.pi_apply_eq_sum_univ (f : (ι → ℝ) →ₗ[ℝ] ℝ) x
    simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at this
    rw [this, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [k]; ring
  have hpos : ∀ x ∈ S, 0 < ∑ i, k i * x i := fun x hx => by
    have := hf x hx
    rw [map_zero] at this
    rw [hk]
    linarith
  have hone : (fun _ => 1 : ι → ℝ) ∈ S := by simpa using hcompl 0 h0 1 one_pos
  have hk0 : ∀ i, 0 ≤ k i := by
    intro i
    by_contra hi
    rw [not_le] at hi
    let L : ℝ := (∑ j, k j) / (-k i)
    have hL : 0 ≤ L := div_nonneg (by simpa using (hpos _ hone).le) (by linarith)
    have h1 := hpos _ (hup _ hone (fun j => 1 + if j = i then L else 0) fun j => by
      split_ifs <;> linarith)
    simp only [mul_add, mul_one, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at h1
    have h2 : k i * L = -∑ j, k j := by
      have hi' := hi.ne
      simp only [L]
      field_simp
    linarith
  refine ⟨k, hk0, ?_, hpos⟩
  by_contra hne
  have hz : ∀ i, k i = 0 := fun i =>
    le_antisymm (not_lt.1 fun hi => hne ⟨i, hi⟩) (hk0 i)
  have := hpos _ hone
  simp [hz] at this

end Borgers.RobertsHylland
