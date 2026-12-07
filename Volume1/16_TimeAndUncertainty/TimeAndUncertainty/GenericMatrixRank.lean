/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.PolynomialNull
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Generic full rank of block-sum matrices

Kreps I, Problem 16.8, pp. 433–434. Matrix entries are independently drawn;
columns are grouped in nonempty disjoint fibers. Each minor determinant is a
nonzero polynomial: assign one entry in each selected fiber to obtain the identity.
The polynomial null-set theorem and a countable intersection prove simultaneously
that every square minor has full Mathlib rank. The selected-fiber theorem also
allows an unused outside block, needed for subtrees that omit some terminal states.
-/

namespace Kreps.TimeAndUncertainty

open MeasureTheory MeasureTheory.Measure

open Classical in
/-- The determinant polynomial of a selected minor after summing original matrix columns in
prescribed blocks. -/
noncomputable def blockMinorPolynomial {M N K J : Type*}
    [Fintype N] [Fintype J] [DecidableEq J] (b : N → K) (r : J → M) (c : J → K) :
    MvPolynomial (M × N) ℝ :=
  Matrix.det (fun i j => ∑ k : N, if b k = c j then MvPolynomial.X (r i, k) else 0)

open Classical in
/-- Evaluating the determinant polynomial gives exactly the selected block-sum minor. -/
theorem blockMinorPolynomial_eval {M N K J : Type*} [Fintype N] [Fintype J] [DecidableEq J]
    (b : N → K) (r : J → M) (c : J → K) (x : M × N → ℝ) :
    MvPolynomial.eval x (blockMinorPolynomial b r c) =
      Matrix.det (fun i j => ∑ k : N, if b k = c j then x (r i, k) else 0) := by
  refine ((MvPolynomial.eval x).map_det
    (fun i j => ∑ k : N, if b k = c j then MvPolynomial.X (r i, k) else 0)).trans ?_
  apply congrArg Matrix.det
  ext i j
  change MvPolynomial.eval x (∑ k : N,
    if b k = c j then MvPolynomial.X (r i, k) else 0) = _
  rw [_root_.map_sum]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp

open Classical in
/-- One representative from each selected nonempty block yields an explicit identity-matrix
evaluation, proving the determinant polynomial is nonzero. -/
theorem blockMinorPolynomial_ne_zero {M N K J : Type*} [Fintype N] [Fintype J] [DecidableEq J]
    (b : N → K) (r : J → M) (hr : Function.Injective r)
    (c : J → K) (hc : Function.Injective c)
    (hb : ∀ j, ∃ k, b k = c j) : blockMinorPolynomial b r c ≠ 0 := by
  choose q hq using hb
  let x : M × N → ℝ := fun w =>
    if h : ∃ i, r i = w.1 then if w.2 = q h.choose then 1 else 0 else 0
  have hx (i : J) (k : N) : x (r i, k) = if k = q i then 1 else 0 := by
    have hi : ∃ j, r j = r i := ⟨i, rfl⟩
    have he : hi.choose = i := hr hi.choose_spec
    simp [x, hi, he]
  have hm : (fun i j => ∑ k : N, if b k = c j then x (r i, k) else 0) =
      (1 : Matrix J J ℝ) := by
    ext i j
    rw [Finset.sum_eq_single (q i)]
    · simp [hx, hq, hc.eq_iff, Matrix.one_apply]
    · intro k _ hk
      simp [hx, hk]
    · simp
  intro hp
  have hz := congrArg (MvPolynomial.eval x) hp
  rw [blockMinorPolynomial_eval, hm, Matrix.det_one, map_zero] at hz
  exact one_ne_zero hz

open Classical in
/-- Every specified block-sum minor has nonzero determinant almost surely under independent laws
with null singletons. -/
theorem block_minor_ae_nonsingular {M N K J : Type*}
    [Fintype M] [Fintype N] [Fintype J] [DecidableEq J]
    (μ : M × N → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    [∀ i, NullSingletonClass (μ i)]
    (b : N → K) (r : J → M) (hr : Function.Injective r)
    (c : J → K) (hc : Function.Injective c) (hb : ∀ j, ∃ k, b k = c j) :
    ∀ᵐ x ∂Measure.pi μ,
      Matrix.det (fun i j => ∑ k : N, if b k = c j then x (r i, k) else 0) ≠ 0 := by
  simpa only [blockMinorPolynomial_eval] using
    mvPolynomial_ae_ne_zero μ _ (blockMinorPolynomial_ne_zero b r hr c hc hb)

open Classical in
/-- Problem 16.8 mathematical fact, pp. 433–434: all square submatrices have full Mathlib matrix
rank simultaneously almost surely, including arbitrary finite labels and nonempty blocks. -/
theorem block_minors_ae_full_rank {M N K : Type*}
    [Fintype M] [Fintype N] [Finite K]
    (μ : M × N → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    [∀ i, NullSingletonClass (μ i)] (b : N → K) (hb : Function.Surjective b) :
    ∀ᵐ x ∂Measure.pi μ, ∀ j : ℕ, ∀ r : Fin j ↪ M, ∀ c : Fin j ↪ K,
      Matrix.rank (fun i l => ∑ k : N, if b k = c l then x (r i, k) else 0) = j := by
  classical
  let := Fintype.ofFinite K
  apply ae_all_iff.mpr
  intro j
  apply ae_all_iff.mpr
  intro r
  apply ae_all_iff.mpr
  intro c
  filter_upwards [block_minor_ae_nonsingular μ b r r.injective c c.injective
    (fun l => hb (c l))] with x hx
  simpa using Matrix.rank_of_det_ne_zero hx

end Kreps.TimeAndUncertainty
