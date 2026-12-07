/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.Welfare
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Finite-dimensional weak separation

Selected prerequisite proofs from MWG Chapter 3 `AppendixMG.lean`, commit
`1d3b13bce9f3aa3e46f1499167cfcfe5708b1d83`. These separation statements retain
nonempty-set and positive-dimension hypotheses and produce a nonzero normal vector.
-/

namespace Kreps.EfficiencyAndCore.SeparationSupport

variable {N : ℕ}

/-- Coordinate expansion of a continuous linear functional. -/
theorem duality_exists_dot_of_clm (f : (Fin N → ℝ) →L[ℝ] ℝ) :
    ∃ p : Fin N → ℝ, ∀ x, f x = p ⬝ᵥ x := by
  refine ⟨fun i => f (Pi.single i 1), fun x => ?_⟩
  conv_lhs => rw [show x = ∑ i, x i • (Pi.single i 1 : Fin N → ℝ) by
    funext j; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-- A nonzero vector of `ℝ^N` for `N ≥ 1`. -/
theorem appendixMG_exists_ne_zero_vec (hN : 0 < N) : ∃ p : Fin N → ℝ, p ≠ 0 :=
  ⟨Pi.single ⟨0, hN⟩ 1, fun h => by simpa using congrFun h ⟨0, hN⟩⟩

/-- **Theorem M.G.3 (supporting hyperplane theorem)** (MWG, p. 949), for `N ≥ 1`: if `B` is
convex and `x ∉ Int B`, there is `p ≠ 0` with `p·x ≥ p·y` for every `y ∈ B`. -/
theorem theorem_M_G_3 (hN : 0 < N) {B : Set (Fin N → ℝ)} (hB : Convex ℝ B) {x : Fin N → ℝ}
    (hx : x ∉ interior B) : ∃ p : Fin N → ℝ, p ≠ 0 ∧ ∀ y ∈ B, p ⬝ᵥ y ≤ p ⬝ᵥ x := by
  rcases B.eq_empty_or_nonempty with hB0 | ⟨y0, hy0⟩
  · obtain ⟨q, hq⟩ := appendixMG_exists_ne_zero_vec hN
    exact ⟨q, hq, fun y hy => by rw [hB0] at hy; exact absurd hy (Set.notMem_empty y)⟩
  by_cases hint : (interior B).Nonempty
  · obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hB.interior isOpen_interior hx
    obtain ⟨p, hp⟩ := duality_exists_dot_of_clm f
    obtain ⟨a, ha⟩ := hint
    refine ⟨p, ?_, fun y hy => ?_⟩
    · rintro rfl
      have := hf a ha
      rw [hp, hp, zero_dotProduct, zero_dotProduct] at this
      exact lt_irrefl _ this
    · have hcl : y ∈ closure (interior B) := by
        rw [hB.closure_interior_eq_closure_of_nonempty_interior ⟨a, ha⟩]
        exact subset_closure hy
      have hsub : closure (interior B) ⊆ {z | p ⬝ᵥ z ≤ p ⬝ᵥ x} :=
        closure_minimal (fun z hz => by rw [Set.mem_ofPred_eq, ← hp, ← hp]; exact (hf z hz).le)
          (isClosed_le (by fun_prop) continuous_const)
      exact hsub hcl
  · have hspan : affineSpan ℝ B ≠ ⊤ := by
      intro h
      exact hint ((hB.interior_nonempty_iff_affineSpan_eq_top).mpr h)
    have hdir : (affineSpan ℝ B).direction < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro h
      exact hspan ((AffineSubspace.direction_eq_top_iff_of_nonempty
        ⟨y0, subset_affineSpan ℝ B hy0⟩).mp h)
    obtain ⟨f, hf0, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hdir inferInstance
    obtain ⟨p, hp⟩ := duality_exists_dot_of_clm (LinearMap.toContinuousLinearMap f)
    have hp' : ∀ z, f z = p ⬝ᵥ z := fun z => hp z
    have hpne : p ≠ 0 := by
      rintro rfl
      exact hf0 (LinearMap.ext fun z => by rw [hp', zero_dotProduct, LinearMap.zero_apply])
    have hconst : ∀ y ∈ B, p ⬝ᵥ y = p ⬝ᵥ y0 := by
      intro y hy
      have hmem : y -ᵥ y0 ∈ (affineSpan ℝ B).direction := by
        rw [direction_affineSpan]
        exact vsub_mem_vectorSpan ℝ hy hy0
      have : f (y -ᵥ y0) = 0 := by
        have := Submodule.mem_map_of_mem (f := f) hmem
        rw [hmap, Submodule.mem_bot] at this
        exact this
      rw [hp', vsub_eq_sub, dotProduct_sub, sub_eq_zero] at this
      exact this
    by_cases hsign : p ⬝ᵥ y0 ≤ p ⬝ᵥ x
    · exact ⟨p, hpne, fun y hy => (hconst y hy).trans_le hsign⟩
    · refine ⟨-p, neg_ne_zero.mpr hpne, fun y hy => ?_⟩
      rw [neg_dotProduct, neg_dotProduct, neg_le_neg_iff, hconst y hy]
      exact (not_le.mp hsign).le

open scoped Pointwise in
/-- **Theorem M.G.2** (MWG, p. 948), second part, for nonempty disjoint convex `A, B ⊆ ℝ^N`
(`N ≥ 1`): there are `p ≠ 0` and `c` with `p·x ≥ c` on `A` and `p·y ≤ c` on `B`. -/
theorem theorem_M_G_2_ii (hN : 0 < N) {A B : Set (Fin N → ℝ)} (hA : Convex ℝ A)
    (hB : Convex ℝ B) (hAne : A.Nonempty) (hBne : B.Nonempty) (hdisj : Disjoint A B) :
    ∃ p : Fin N → ℝ, p ≠ 0 ∧ ∃ c : ℝ, (∀ x ∈ A, c ≤ p ⬝ᵥ x) ∧ ∀ y ∈ B, p ⬝ᵥ y ≤ c := by
  have hD : Convex ℝ (A - B) := hA.sub hB
  have h0 : (0 : Fin N → ℝ) ∉ interior (A - B) := by
    intro h
    obtain ⟨a, ha, b, hb, hab⟩ := interior_subset h
    exact Set.disjoint_left.mp hdisj ha (by rw [sub_eq_zero.mp hab]; exact hb)
  obtain ⟨p, hp, hsup⟩ := theorem_M_G_3 hN hD h0
  have hab : ∀ a ∈ A, ∀ b ∈ B, p ⬝ᵥ a ≤ p ⬝ᵥ b := by
    intro a ha b hb
    have := hsup (a - b) ⟨a, ha, b, hb, rfl⟩
    rw [dotProduct_zero, dotProduct_sub] at this
    linarith
  obtain ⟨b0, hb0⟩ := hBne
  refine ⟨-p, neg_ne_zero.mpr hp, sInf ((fun a => -p ⬝ᵥ a) '' A), fun x hx => ?_, fun y hy => ?_⟩
  · apply csInf_le
    · refine ⟨-p ⬝ᵥ b0, ?_⟩
      rintro _ ⟨a, ha, rfl⟩
      simp only [neg_dotProduct, neg_le_neg_iff]
      exact hab a ha b0 hb0
    · exact ⟨x, hx, rfl⟩
  · apply le_csInf (hAne.image _)
    rintro _ ⟨a, ha, rfl⟩
    simp only [neg_dotProduct, neg_le_neg_iff]
    exact hab a ha y hy

end Kreps.EfficiencyAndCore.SeparationSupport
