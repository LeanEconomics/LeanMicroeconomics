/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CESocialChoice.EuclideanProfiles
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The inversion behind the proof of Theorem 11.6

Chambers and Echenique, *Revealed Preference Theory*, §11.2.1, pp. 166-167: the properties of the
inversion `ψ x = x / ‖x‖²` listed in the text, and footnotes 2 and 3 on affine hulls. The book uses
them to show that the profile of p. 166 is not Euclidean rationalizable; our proof of that fact
(`CESocialChoice.EuclideanRefutation`) does not need them.

The statements about spheres and hyperplanes hold in every real inner product space. "Sphere
containing the origin" is a sphere with centre `c ≠ 0` and radius `‖c‖`, and the origin itself is
removed before `ψ` is applied.
-/

namespace CE.SocialChoice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inversion `ψ x = x / ‖x‖²` of p. 166. At the origin, where the book leaves it undefined, the
value is `0`. -/
noncomputable def policyInversion (x : E) : E := (‖x‖ ^ 2)⁻¹ • x

/-- The inversion is an involution, p. 166. -/
theorem claim_11_2_inversion_involutive (x : E) : policyInversion (policyInversion x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [policyInversion]
  have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  simp only [policyInversion, norm_smul, norm_inv, norm_pow, norm_norm, smul_smul]
  have : ((‖x‖ ^ 2)⁻¹ * ‖x‖) ^ 2 = (‖x‖ ^ 2)⁻¹ := by field_simp
  rw [this, inv_inv, mul_inv_cancel₀ (pow_ne_zero 2 h), one_smul]

/-- Only the origin is mapped to the origin. -/
theorem policyInversion_eq_zero {x : E} : policyInversion x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [← claim_11_2_inversion_involutive x, h]
    simp [policyInversion]
  · rintro rfl
    simp [policyInversion]

/-- Images under the inversion are preimages. -/
theorem policyInversion_image (S : Set E) : policyInversion '' S = policyInversion ⁻¹' S :=
  congrFun (Set.image_eq_preimage_of_inverse claim_11_2_inversion_involutive
    claim_11_2_inversion_involutive) S

/-- Membership in a ball bounded by a sphere through the origin, in terms of the inversion. -/
theorem policyInversion_ball_iff {x : E} (hx : x ≠ 0) (c : E) :
    (‖x - c‖ = ‖c‖ ↔ inner ℝ ((2 : ℝ) • c) (policyInversion x) = 1) ∧
      (‖x - c‖ < ‖c‖ ↔ 1 < inner ℝ ((2 : ℝ) • c) (policyInversion x)) := by
  have h : 0 < ‖x‖ ^ 2 := by positivity
  have e : inner ℝ ((2 : ℝ) • c) (policyInversion x) = (2 * inner ℝ x c) / ‖x‖ ^ 2 := by
    rw [policyInversion, inner_smul_left, inner_smul_right, real_inner_comm, conj_trivial]
    field_simp
  have hs : ‖x - c‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x c + ‖c‖ ^ 2 := norm_sub_sq_real x c
  rw [e, div_eq_one_iff_eq h.ne', one_lt_div h]
  constructor
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hs]
    constructor <;> intro h <;> linarith
  · rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), hs]
    constructor <;> intro h <;> linarith

/-- The inversion maps a sphere through the origin (without the origin) onto a hyperplane that does
not contain the origin, p. 166. -/
theorem claim_11_2_inversion_sphere (c : E) :
    policyInversion '' ({x | ‖x - c‖ = ‖c‖} \ {0}) = {z | inner ℝ ((2 : ℝ) • c) z = 1} ∧
      (0 : E) ∉ {z : E | inner ℝ ((2 : ℝ) • c) z = 1} := by
  refine ⟨?_, by simp⟩
  rw [policyInversion_image]
  ext z
  simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, h0⟩
    rw [(policyInversion_ball_iff h0 c).1, claim_11_2_inversion_involutive] at h
    exact h
  · intro h
    have h0 : policyInversion z ≠ 0 := fun hz => by
      rw [policyInversion_eq_zero.1 hz, inner_zero_right] at h
      exact zero_ne_one h
    refine ⟨?_, h0⟩
    rw [(policyInversion_ball_iff h0 c).1, claim_11_2_inversion_involutive]
    exact h

/-- The inversion maps a hyperplane that does not contain the origin onto a sphere through the
origin (without the origin), p. 166. -/
theorem claim_11_2_inversion_hyperplane (p : E) {α : ℝ} (hα : α ≠ 0) :
    policyInversion '' {z | inner ℝ p z = α} =
      {x | ‖x - (2 * α)⁻¹ • p‖ = ‖(2 * α)⁻¹ • p‖} \ {0} := by
  have h : {z : E | inner ℝ p z = α} =
      {z | inner ℝ ((2 : ℝ) • (2 * α)⁻¹ • p) z = 1} := by
    ext z
    simp only [Set.mem_ofPred_eq, inner_smul_left, conj_trivial]
    constructor
    · intro h
      rw [h]
      field_simp
    · intro h
      field_simp at h
      exact h
  rw [h, ← (claim_11_2_inversion_sphere _).1, Set.image_image]
  simp only [claim_11_2_inversion_involutive, Set.image_id']

/-- The inversion maps a hyperplane through the origin (without the origin) to itself, p. 166. -/
theorem claim_11_2_inversion_hyperplane_origin (p : E) :
    policyInversion '' ({z | inner ℝ p z = 0} \ {0}) = {z | inner ℝ p z = 0} \ {0} := by
  rw [policyInversion_image]
  ext z
  simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    policyInversion_eq_zero, and_congr_left_iff]
  intro hz
  rw [policyInversion, inner_smul_right, mul_eq_zero, or_iff_right (by simpa using hz)]

/-- A point inside a sphere through the origin is mapped beyond the image hyperplane, seen from the
origin, p. 166. -/
theorem claim_11_2_inversion_interior {x c : E} (hx : x ≠ 0) (h : ‖x - c‖ < ‖c‖) :
    inner ℝ ((2 : ℝ) • c) (0 : E) < 1 ∧ 1 < inner ℝ ((2 : ℝ) • c) (policyInversion x) :=
  ⟨by simp, (policyInversion_ball_iff hx c).2.1 h⟩

/-- A concrete sphere, plane and inner point on the line: centre `1`, radius `1`, point `1/2`. -/
theorem claim_11_2_inversion_instance :
    ‖(1 / 2 : ℝ) - 1‖ < ‖(1 : ℝ)‖ ∧ policyInversion (1 / 2 : ℝ) = 2 := by
  constructor
  · norm_num
  · norm_num [policyInversion]

/-- Footnote 2, p. 167: the points contained in all hyperplanes through `v₁, …, v_m` are the affine
combinations of `v₁, …, v_m`. -/
theorem claim_11_2_affine_hull {ι : Type*} [Fintype ι] [FiniteDimensional ℝ E] (v : ι → E)
    (w : E) : (∃ lam : ι → ℝ, ∑ i, lam i = 1 ∧ w = ∑ i, lam i • v i) ↔
      ∀ (p : E) (α : ℝ), (∀ i, inner ℝ p (v i) = α) → inner ℝ p w = α := by
  constructor
  · rintro ⟨lam, h1, rfl⟩ p α h
    simp only [inner_sum, inner_smul_right, h, ← Finset.sum_mul, h1, one_mul]
  · intro h
    by_contra hn
    have hw : ((w, 1) : E × ℝ) ∉ Submodule.span ℝ (Set.range fun i => ((v i, 1) : E × ℝ)) := by
      intro hm
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hm
      refine hn ⟨c, ?_, ?_⟩
      · simpa [Prod.snd_sum] using congrArg Prod.snd hc
      · simpa [Prod.fst_sum] using (congrArg Prod.fst hc).symm
    obtain ⟨f, hf, hS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hw inferInstance
    have h0 : ∀ i, f (v i, 1) = 0 := fun i => by
      have : f (v i, 1) ∈ (Submodule.span ℝ (Set.range fun i => ((v i, 1) : E × ℝ))).map f :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)
      rw [hS] at this
      exact this
    let g : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (f ∘ₗ LinearMap.inl ℝ E ℝ)
    let p : E := (InnerProductSpace.toDual ℝ E).symm g
    have hp : ∀ x, inner ℝ p x = f (x, 1) - f (0, 1) := fun x => by
      have h1 : inner ℝ p x = f (x, 0) := InnerProductSpace.toDual_symm_apply
      rw [h1, ← map_sub]
      simp
    have := h p (-f (0, 1)) fun i => by rw [hp, h0, zero_sub]
    rw [hp] at this
    exact hf (by linarith)

/-- Footnote 3, p. 167: `d + 1` vectors of `ℝᵈ` are linearly dependent, and if no vector is an
affine combination of the others, then every nontrivial dependence has weights with nonzero sum;
hence the origin is an affine combination of the vectors. -/
theorem claim_11_2_origin_in_hull {d : ℕ} (v : Fin (d + 1) → PolicySpace d)
    (h : ∀ i, ¬ ∃ lam : Fin (d + 1) → ℝ, lam i = 0 ∧ ∑ j, lam j = 1 ∧ v i = ∑ j, lam j • v j) :
    (∃ μ : Fin (d + 1) → ℝ, μ ≠ 0 ∧ ∑ j, μ j • v j = 0) ∧
      (∀ μ : Fin (d + 1) → ℝ, μ ≠ 0 → ∑ j, μ j • v j = 0 → ∑ j, μ j ≠ 0) ∧
      ∃ lam : Fin (d + 1) → ℝ, ∑ j, lam j = 1 ∧ ∑ j, lam j • v j = 0 := by
  have h1 : ∃ μ : Fin (d + 1) → ℝ, μ ≠ 0 ∧ ∑ j, μ j • v j = 0 := by
    have hn : ¬ LinearIndependent ℝ v := fun hl => by
      have := hl.fintype_card_le_finrank
      simp at this
    obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hn
    exact ⟨g, fun h => hi (congrFun h i), hg⟩
  have h2 : ∀ μ : Fin (d + 1) → ℝ, μ ≠ 0 → ∑ j, μ j • v j = 0 → ∑ j, μ j ≠ 0 := by
    intro μ hne h0 hs
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    rw [Pi.zero_apply] at hi
    refine h i ⟨fun j => if j = i then 0 else -(μ i)⁻¹ * μ j, by simp, ?_, ?_⟩
    · have : ∀ j, (if j = i then 0 else -(μ i)⁻¹ * μ j) =
          -(μ i)⁻¹ * μ j + if j = i then 1 else 0 := fun j => by
        split_ifs with hj
        · rw [hj]
          field_simp
          ring
        · ring
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
      simp
    · have : ∀ j, (if j = i then 0 else -(μ i)⁻¹ * μ j) • v j =
          -(μ i)⁻¹ • μ j • v j + if j = i then v j else 0 := fun j => by
        split_ifs with hj
        · rw [hj, smul_smul, neg_mul, inv_mul_cancel₀ hi]
          simp
        · rw [smul_smul, add_zero]
      simp only [this, Finset.sum_add_distrib, ← Finset.smul_sum, h0]
      simp
  obtain ⟨μ, hμ, h0⟩ := h1
  refine ⟨⟨μ, hμ, h0⟩, h2, fun j => (∑ j, μ j)⁻¹ * μ j, ?_, ?_⟩
  · rw [← Finset.mul_sum, inv_mul_cancel₀ (h2 μ hμ h0)]
  · simp only [mul_smul, ← Finset.smul_sum, h0, smul_zero]

end CE.SocialChoice
