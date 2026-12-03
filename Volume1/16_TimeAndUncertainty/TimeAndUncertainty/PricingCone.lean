/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.CompleteMarkets
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The dimension and separating power of strictly positive state prices

Kreps I, Proposition 16.8(c), pp.407–408. The dimension of a cone means the dimension
of its linear span. A positive pricing vector allows any annihilating functional to be
shifted into the positive cone, proving that the positive part spans the whole annihilator.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators
open Module

variable {N : Type*} [Fintype N]

/-- The dot-product annihilator of a transfer subspace. -/
def dotAnnihilator (M : Submodule ℝ (N → ℝ)) : Submodule ℝ (N → ℝ) where
  carrier := {ρ | ∀ x ∈ M, ρ ⬝ᵥ x = 0}
  zero_mem' := by simp
  add_mem' := by intro ρ σ hρ hσ x hx; simp [add_dotProduct, hρ x hx, hσ x hx]
  smul_mem' := by intro a ρ hρ x hx; simp [smul_dotProduct, hρ x hx]

/-- Any annihilating vector can be shifted into the strictly positive pricing cone. -/
theorem pricing_shift {M : Submodule ℝ (N → ℝ)} {π ρ : N → ℝ}
    (hπ : π ∈ PricingVectors M) (hρ : ρ ∈ dotAnnihilator M) :
    ∃ a : ℝ, a • π + ρ ∈ PricingVectors M := by
  let a := 1 + ∑ n, |ρ n / π n|
  refine ⟨a, fun n => ?_, fun x hx => ?_⟩
  · have hb : |ρ n / π n| ≤ ∑ j, |ρ j / π j| :=
      Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => abs_nonneg (ρ j / π j))
        (Finset.mem_univ n)
    have hr : -ρ n / π n < a := by
      have hh := neg_le_abs (ρ n / π n)
      rw [← neg_div] at hh
      dsimp [a]
      linarith
    have := (div_lt_iff₀ (hπ.1 n)).mp hr
    change 0 < a * π n + ρ n
    linarith
  · simp [add_dotProduct, smul_dotProduct, hπ.2 x hx, hρ x hx]

/-- The strictly positive state prices span the full annihilator. -/
theorem pricing_span_eq {M : Submodule ℝ (N → ℝ)}
    (hne : (PricingVectors M).Nonempty) :
    Submodule.span ℝ (PricingVectors M) = dotAnnihilator M := by
  obtain ⟨π, hπ⟩ := hne
  apply le_antisymm
  · exact Submodule.span_le.mpr fun ρ hρ => hρ.2
  · intro ρ hρ
    obtain ⟨a, ha⟩ := pricing_shift hπ hρ
    have hs := (Submodule.span ℝ (PricingVectors M)).sub_mem (Submodule.subset_span ha)
      ((Submodule.span ℝ (PricingVectors M)).smul_mem a (Submodule.subset_span hπ))
    simpa using hs

/-- Coordinate dot-product annihilators agree linearly with Mathlib's dual annihilator. -/
noncomputable def dotAnnihilatorEquiv (M : Submodule ℝ (N → ℝ)) :
    dotAnnihilator M ≃ₗ[ℝ] M.dualAnnihilator := by
  classical
  exact
    { toFun := fun ρ => ⟨dotLinear ρ, (M.mem_dualAnnihilator _).mpr ρ.property⟩
      invFun := fun f => ⟨fun n => f.val (Pi.single n 1), by
        intro x hx
        exact (linear_eq_dot f.val x).symm.trans
          ((M.mem_dualAnnihilator _).mp f.property x hx)⟩
      left_inv := by
        intro ρ
        apply Subtype.ext
        funext n
        simp [dotLinear, dotProduct_single]
      right_inv := by
        intro f
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        exact (linear_eq_dot f.val x).symm
      map_add' := by
        intro ρ σ
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        exact add_dotProduct _ _ _
      map_smul' := by
        intro a ρ
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        exact smul_dotProduct _ _ _ }

/-- **Proposition 16.8(c), dimension:** the positive cone has dimension `N−dim M`. -/
theorem proposition_16_8c_dimension {M : Submodule ℝ (N → ℝ)}
    (hne : (PricingVectors M).Nonempty) :
    finrank ℝ (Submodule.span ℝ (PricingVectors M)) = Fintype.card N - finrank ℝ M := by
  rw [pricing_span_eq hne, (dotAnnihilatorEquiv M).finrank_eq]
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq M
  rw [Module.finrank_pi] at h
  omega

/-- **Proposition 16.8(c), transfer characterization:** positive pricing vectors alone
separate every unattainable wealth transfer, not only those of positive value. -/
theorem proposition_16_8c_membership {M : Submodule ℝ (N → ℝ)}
    (hne : (PricingVectors M).Nonempty) (x : N → ℝ) :
    x ∈ M ↔ ∀ π ∈ PricingVectors M, π ⬝ᵥ x = 0 := by
  classical
  constructor
  · intro hx π hπ
    exact hπ.2 x hx
  · intro hx
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff M x).mp
    intro f hf
    let ρ : N → ℝ := fun n => f (Pi.single n 1)
    have hρ : ρ ∈ dotAnnihilator M := by
      intro y hy
      exact (linear_eq_dot f y).symm.trans ((M.mem_dualAnnihilator f).mp hf y hy)
    obtain ⟨π, hπ⟩ := hne
    obtain ⟨a, ha⟩ := pricing_shift hπ hρ
    have hax := hx _ ha
    have hpx := hx _ hπ
    rw [add_dotProduct, smul_dotProduct, hpx, smul_zero, zero_add] at hax
    exact (linear_eq_dot f x).trans hax

/-- Under viability, a one-dimensional pricing cone is equivalent to complete markets. -/
theorem pricing_dimension_one_iff {M : Submodule ℝ (N → ℝ)}
    (hne : (PricingVectors M).Nonempty) (hN : 0 < Fintype.card N) :
    finrank ℝ (Submodule.span ℝ (PricingVectors M)) = 1 ↔
      finrank ℝ M = Fintype.card N - 1 := by
  rw [proposition_16_8c_dimension hne]
  have hbound : finrank ℝ M ≤ Fintype.card N := by
    simpa using Submodule.finrank_le M
  omega

end Kreps.TimeAndUncertainty
