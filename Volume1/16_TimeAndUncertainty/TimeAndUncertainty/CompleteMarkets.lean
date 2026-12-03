/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.StatePrices
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Complete markets and the consolidated budget

Kreps I, Proposition 16.8(c), Proposition 16.9(a), and Lemma 16.10, pp. 406–411.
Completeness is the book's dimension condition, not an assumption of budget equivalence.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators
open Module

variable {N : Type*} [Fintype N]

/-- The state-price valuation as a linear functional. -/
def dotLinear (π : N → ℝ) : (N → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun x => π ⬝ᵥ x
  map_add' := dotProduct_add π
  map_smul' a x := by simp [dotProduct_smul]

/-- A nonzero coordinate makes the state-price functional surjective. -/
theorem dotLinear_surjective {π : N → ℝ} (n : N) (hn : π n ≠ 0) :
    Function.Surjective (dotLinear π) := by
  classical
  intro a
  refine ⟨Pi.single n (a / π n), ?_⟩
  simp [dotLinear, dotProduct_single, mul_div_cancel₀ _ hn]

/-- The hyperplane orthogonal to a nonzero state-price vector has codimension one. -/
theorem pricing_kernel_dimension {π : N → ℝ} (n : N) (hn : π n ≠ 0) :
    finrank ℝ (LinearMap.ker (dotLinear π)) + 1 = Fintype.card N := by
  have h := (dotLinear π).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (dotLinear_surjective n hn), finrank_top,
    Module.finrank_self, Module.finrank_pi] at h
  omega

/-- **Proposition 16.8(c), complete case:** with dimension `N-1`, a transfer is
attainable precisely when its value is zero at any strictly positive state-price vector. -/
theorem complete_mem_iff [Nonempty N] {M : Submodule ℝ (N → ℝ)} {π : N → ℝ}
    (hπ : π ∈ PricingVectors M) (hd : finrank ℝ M = Fintype.card N - 1) (x : N → ℝ) :
    x ∈ M ↔ π ⬝ᵥ x = 0 := by
  obtain ⟨n⟩ := ‹Nonempty N›
  have he : M = LinearMap.ker (dotLinear π) := by
    apply Submodule.eq_of_le_of_finrank_eq (fun y hy => hπ.2 y hy)
    have hk := pricing_kernel_dimension n (hπ.1 n).ne'
    omega
  rw [he]
  rfl

/-- **Proposition 16.9(a):** contingency-by-contingency financing is equivalent
to the single state-price budget under the primitive dimension condition. Here `c n`
is the spot-market value of net consumption in contingency `n`. -/
theorem proposition_16_9a [Nonempty N] {M : Submodule ℝ (N → ℝ)} {π : N → ℝ}
    (hπ : π ∈ PricingVectors M) (hd : finrank ℝ M = Fintype.card N - 1) (c : N → ℝ) :
    (∃ m ∈ M, ∀ n, c n ≤ m n) ↔ π ⬝ᵥ c ≤ 0 := by
  classical
  constructor
  · rintro ⟨m, hm, hc⟩
    calc
      π ⬝ᵥ c ≤ π ⬝ᵥ m :=
        Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hc n) (hπ.1 n).le
      _ = 0 := hπ.2 m hm
  · intro hc
    obtain ⟨n⟩ := ‹Nonempty N›
    let a := -(π ⬝ᵥ c) / π n
    have ha : 0 ≤ a := div_nonneg (neg_nonneg.mpr hc) (hπ.1 n).le
    refine ⟨c + Pi.single n a, (complete_mem_iff hπ hd _).mpr ?_, fun j => ?_⟩
    · simp only [dotProduct_add, dotProduct_single]
      dsimp [a]
      rw [mul_div_cancel₀ _ (hπ.1 n).ne']
      ring
    · simp only [Pi.add_apply, Pi.single_apply]
      split_ifs <;> linarith

/-- A unit transfer from the root to another contingency, with its uniquely priced cost. -/
noncomputable def arrowTransfer [DecidableEq N] (π : N → ℝ) (root n : N) : N → ℝ :=
  Pi.single n 1 - (π n / π root) • Pi.single root 1

omit [Fintype N] in
/-- The root cost in Lemma 16.10 is strictly negative. -/
theorem arrowTransfer_root [DecidableEq N] {π : N → ℝ} (hπ : ∀ n, 0 < π n)
    {root n : N} (hn : n ≠ root) : arrowTransfer π root n root < 0 := by
  simp [arrowTransfer, Ne.symm hn, div_pos (hπ n) (hπ root)]

/-- **Lemma 16.10, necessity:** completeness supplies every required root-to-node claim. -/
theorem lemma_16_10_necessary [DecidableEq N] {M : Submodule ℝ (N → ℝ)} {π : N → ℝ}
    (hπ : π ∈ PricingVectors M) (hd : finrank ℝ M = Fintype.card N - 1)
    (root n : N) : arrowTransfer π root n ∈ M := by
  let : Nonempty N := ⟨root⟩
  apply (complete_mem_iff hπ hd _).mpr
  simp [arrowTransfer, dotProduct_sub, dotProduct_smul, dotProduct_single,
    div_mul_cancel₀ _ (hπ.1 root).ne']

/-- Every zero-value transfer is a linear combination of root-to-node claims. -/
theorem arrowTransfer_spans [DecidableEq N] {π : N → ℝ} {root : N}
    {x : N → ℝ} (hx : π ⬝ᵥ x = 0) :
    ∑ n, x n • arrowTransfer π root n = x := by
  have hs : ∑ n, x n * (π n / π root) = 0 := by
    calc
      ∑ n, x n * (π n / π root) = (π ⬝ᵥ x) / π root := by
        simp only [dotProduct, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro n _
        ring
      _ = 0 := by rw [hx, zero_div]
  funext j
  simp only [arrowTransfer, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ n, x n * (Pi.single n (1 : ℝ) : N → ℝ) j = x j := by
    simp [Pi.single_apply]
  rw [h1]
  have h2 : ∑ n, x n * (π n / π root * (Pi.single root (1 : ℝ) : N → ℝ) j) = 0 := by
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, hs, zero_mul]
  rw [h2, sub_zero]

/-- **Lemma 16.10, sufficiency:** all root-to-node claims force the transfer space
to be the state-price hyperplane; the root claim is automatically zero. -/
theorem lemma_16_10_sufficient [DecidableEq N] {M : Submodule ℝ (N → ℝ)} {π : N → ℝ}
    (hπ : π ∈ PricingVectors M) (root : N)
    (hclaim : ∀ n, n ≠ root → arrowTransfer π root n ∈ M) :
    finrank ℝ M = Fintype.card N - 1 := by
  have he : M = LinearMap.ker (dotLinear π) := by
    apply le_antisymm (fun x hx => hπ.2 x hx)
    intro x hx
    have hx' : π ⬝ᵥ x = 0 := hx
    rw [← arrowTransfer_spans (root := root) hx']
    apply M.sum_mem
    intro n _
    apply M.smul_mem
    by_cases hn : n = root
    · subst n
      simp [arrowTransfer, div_self (hπ.1 root).ne']
    · exact hclaim n hn
  have hk := pricing_kernel_dimension root (hπ.1 root).ne'
  rw [he]
  omega

end Kreps.TimeAndUncertainty
