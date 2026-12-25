/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.IntegerAlternative
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Integer certificates for rational systems with real constants

A system `B θ ≥ c` with a rational matrix `B` and *real* constants `c` has a real solution unless
there are natural numbers `z` with `z B = 0` and `z · c > 0`. The integer certificates of Chapter 1
need rational constants. The proof of Theorem 8.6 (Chambers and Echenique, *Revealed Preference
Theory*, p. 123) needs real ones, namely logarithms of prices, and with this result the
approximation of prices by prices with rational logarithms, which the book mentions, is not needed.

Proof: real multipliers `μ` exist by the theorem of the alternative. Write them in a basis `b` over
`ℚ` of the rational vector space they span, `μ_j = ∑ q_{jt} b_t`. As `B` is rational, each column
of `q` satisfies `q B = 0`. Replacing `b` by a close rational vector preserves `μ B = 0`, the zero
multipliers, the signs of the positive ones, and the strict inequality.
-/

namespace CE.Uncertainty

open CE.Foundations

variable {ι κ : Type*} [Fintype ι]

/-- Real multipliers of a rational matrix can be replaced by natural numbers, preserving a strict
inequality with real coefficients. -/
theorem exists_nat_multipliers {B : ι → κ → ℚ} {c η : ι → ℝ} (hη : ∀ i, 0 ≤ η i)
    (hB : ∀ k, ∑ i, η i * (B i k : ℝ) = 0) (hc : 0 < ∑ i, η i * c i) :
    ∃ z : ι → ℕ, (∀ k, ∑ i, (z i : ℚ) * B i k = 0) ∧ 0 < ∑ i, (z i : ℝ) * c i := by
  classical
  let W : Submodule ℚ ℝ := Submodule.span ℚ (Set.range η)
  have : Module.Finite ℚ W := Module.Finite.span_of_finite ℚ (Set.finite_range η)
  let b := Module.finBasis ℚ W
  let w : ι → W := fun i => ⟨η i, Submodule.subset_span ⟨i, rfl⟩⟩
  let q : ι → Fin (Module.finrank ℚ W) → ℚ := fun i t => b.repr (w i) t
  have hq : ∀ i, η i = ∑ t, (q i t : ℝ) * (b t : ℝ) := by
    intro i
    have h1 := congrArg (Subtype.val) (b.sum_repr (w i))
    rw [Submodule.coe_sum] at h1
    simp only [Submodule.coe_smul, Rat.smul_def] at h1
    exact h1.symm
  have hcol : ∀ k t, ∑ i, q i t * B i k = 0 := by
    intro k t
    have h1 : ∑ i, B i k • w i = 0 := by
      refine Subtype.ext ?_
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul, Rat.smul_def, Submodule.coe_zero]
      rw [← hB k]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h2 := congrArg (fun x => b.repr x t) h1
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  let F : (Fin (Module.finrank ℚ W) → ℝ) → ι → ℝ := fun r i => ∑ t, (q i t : ℝ) * r t
  have hF : ∀ i, Continuous fun r => F r i := fun i => by fun_prop
  let O : Set (Fin (Module.finrank ℚ W) → ℝ) :=
    {r | (∀ i, 0 < η i → 0 < F r i) ∧ 0 < ∑ i, F r i * c i}
  have hO : IsOpen O := by
    have h1 : O = (⋂ i, {r | 0 < η i → 0 < F r i}) ∩ {r | 0 < ∑ i, F r i * c i} := by
      ext r
      simp [O]
    rw [h1]
    refine (isOpen_iInter_of_finite fun i => ?_).inter
      (isOpen_lt continuous_const (continuous_finsetSum _ fun i _ =>
        (hF i).mul continuous_const))
    by_cases hi : 0 < η i
    · simpa [hi] using isOpen_lt continuous_const (hF i)
    · simp [hi]
  have hbO : (fun t => (b t : ℝ)) ∈ O := by
    refine ⟨fun i hi => ?_, ?_⟩
    · simp only [F]
      rwa [← hq]
    · simp only [F, ← hq]
      exact hc
  obtain ⟨r, hr⟩ := (DenseRange.piMap fun _ : Fin (Module.finrank ℚ W) =>
    Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open hO ⟨_, hbO⟩
  let y : ι → ℚ := fun i => ∑ t, q i t * r t
  have hy : ∀ i, (y i : ℝ) = F (Pi.map (fun _ => ((↑) : ℚ → ℝ)) r) i := by
    intro i
    simp [y, F]
  have hy0 : ∀ i, 0 ≤ y i := by
    intro i
    rcases (hη i).eq_or_lt with h0 | h0
    · have h1 : w i = 0 := Subtype.ext h0.symm
      have h2 : ∀ t, q i t = 0 := fun t => by simp [q, h1]
      simp [y, h2]
    · have h1 := hr.1 i h0
      rw [← hy] at h1
      exact_mod_cast h1.le
  obtain ⟨N, m, hN, hm⟩ := exists_int_scaling y
  have hN' : (0 : ℚ) < N := Nat.cast_pos.2 hN
  have hz : ∀ i, (((m i).toNat : ℕ) : ℚ) = N * y i := by
    intro i
    have h1 : 0 ≤ m i := by
      have : (0 : ℚ) ≤ m i := hm i ▸ mul_nonneg hN'.le (hy0 i)
      exact_mod_cast this
    rw [← hm i]
    exact_mod_cast Int.toNat_of_nonneg h1
  refine ⟨fun i => (m i).toNat, fun k => ?_, ?_⟩
  · simp only [hz, mul_assoc, ← Finset.mul_sum]
    refine mul_eq_zero_of_right _ ?_
    simp only [y, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    calc ∑ i, q i t * r t * B i k = r t * ∑ i, q i t * B i k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hcol, mul_zero]
  · have h1 : ∀ i, (((m i).toNat : ℕ) : ℝ) = N * F (Pi.map (fun _ => ((↑) : ℚ → ℝ)) r) i := by
      intro i
      rw [← hy]
      exact_mod_cast hz i
    simp only [h1, mul_assoc, ← Finset.mul_sum]
    exact mul_pos (Nat.cast_pos.2 hN) hr.2

/-- **Integer certificates with real constants**: `B θ ≥ c` with rational `B` and real `c` has a
real solution iff no natural numbers `z` have `z B = 0` and `z · c > 0`. -/
theorem integer_real_affine [Fintype κ] (B : ι → κ → ℚ) (c : ι → ℝ) :
    (∃ θ : κ → ℝ, ∀ i, c i ≤ (fun k => (B i k : ℝ)) ⬝ᵥ θ) ↔
      ¬ ∃ z : ι → ℕ, (∀ k, ∑ i, (z i : ℚ) * B i k = 0) ∧ 0 < ∑ i, (z i : ℝ) * c i := by
  have key := motzkin_affine (K := ℝ) (ι := Empty) (ι'' := Empty) (fun i => i.elim)
    (fun i k => (B i k : ℝ)) (fun i => i.elim) (fun i => i.elim) c fun i => i.elim
  simp only [IsEmpty.forall_iff, true_and, and_true, Finset.univ_eq_empty, Finset.sum_empty,
    zero_add, add_zero, IsEmpty.exists_iff, false_and, or_false] at key
  rw [key, not_iff_not]
  constructor
  · rintro ⟨-, η, -, hη, hB, hc⟩
    exact exists_nat_multipliers hη hB hc
  · rintro ⟨z, hz, hc⟩
    refine ⟨fun i => i.elim, fun i => z i, fun i => i.elim, fun i => Nat.cast_nonneg _,
      fun k => ?_, hc⟩
    have := congrArg (Rat.cast : ℚ → ℝ) (hz k)
    push_cast at this
    exact this

/-- A sequence in which every index `j` occurs `z j` times. -/
theorem exists_seq_of_weights (z : ι → ℕ) :
    ∃ (n : ℕ) (s : Fin n → ι), ∀ f : ι → ℝ, ∑ i, f (s i) = ∑ j, (z j : ℝ) * f j := by
  let e := (Fintype.equivFin (Σ j, Fin (z j))).symm
  refine ⟨_, fun i => (e i).1, fun f => ?_⟩
  rw [e.sum_comp fun a => f a.1, Fintype.sum_sigma]
  simp

end CE.Uncertainty
