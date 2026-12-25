/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaLotteriesBets.RadialTopology
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Gauge

/-!
# Separation of convex sets without a vector topology

Gilboa, p. 123, separates two convex sets, one of them open in the ray topology. Since that
topology is not a vector topology, the usual Hahn-Banach separation theorem does not apply. The
theorem here needs no topology on the space: a convex set that contains an initial segment from
each of its points in every direction can be separated by a linear functional from every disjoint
convex set. The proof applies the algebraic Hahn-Banach theorem to the gauge of a translate of
the difference of the two sets.
-/

namespace Gilboa.LotteriesBets

open Pointwise

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A ray-open set that contains the origin is absorbent. -/
theorem separation_absorbent {C : Set E} (h0 : (0 : E) ∈ C) (hC : RayOpen C) :
    Absorbent ℝ C := by
  rw [absorbent_iff_eventually_nhdsNE_zero]
  intro x
  obtain ⟨e, he, h1⟩ := hC 0 h0 x
  obtain ⟨d, hd, h2⟩ := hC 0 h0 (-x)
  have h3 : Set.Ioo (-d) e ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by linarith) he
  refine Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds h3) fun t ht => ?_
  change t • x ∈ C
  rcases le_total 0 t with h4 | h4
  · simpa using h1 t h4 ht.2
  · have h5 := h2 (-t) (by linarith) (by linarith [ht.1])
    simpa using h5

/-- The gauge is below one on a ray-open set. -/
theorem separation_gauge_lt_one {C : Set E} (hC : RayOpen C) {x : E} (hx : x ∈ C) :
    gauge C x < 1 := by
  obtain ⟨e, he, h1⟩ := hC x hx x
  have h2 := h1 (e / 2) (by linarith) (by linarith)
  have h3 : 0 < 1 + e / 2 := by linarith
  have h4 : x ∈ (1 + e / 2)⁻¹ • C := by
    refine ⟨x + (e / 2) • x, h2, ?_⟩
    change (1 + e / 2)⁻¹ • (x + (e / 2) • x) = x
    rw [show x + (e / 2) • x = (1 + e / 2) • x by module, inv_smul_smul₀ h3.ne']
  refine (gauge_le_of_mem (inv_nonneg.mpr h3.le) h4).trans_lt ?_
  exact inv_lt_one_of_one_lt₀ (by linarith)

/-- A point outside a convex ray-open set around the origin is separated from it. -/
theorem separation_point {C : Set E} (h0 : (0 : E) ∈ C) (hc : Convex ℝ C) (hC : RayOpen C)
    {z : E} (hz : z ∉ C) : ∃ f : E →ₗ[ℝ] ℝ, f z = 1 ∧ ∀ x ∈ C, f x < 1 := by
  have habs := separation_absorbent h0 hC
  have hz0 : z ≠ 0 := fun h => hz (h ▸ h0)
  let f : E →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton z 1 hz0
  have hf : ∀ x : f.domain, f x ≤ gauge C x := by
    rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [LinearPMap.mkSpanSingleton'_apply]
    simp only [mul_one, smul_eq_mul]
    obtain h | h := le_or_gt y 0
    · exact h.trans (gauge_nonneg _)
    · rw [gauge_smul_of_nonneg h.le, smul_eq_mul, RingHom.id_apply, le_mul_iff_one_le_right h]
      exact one_le_gauge_of_notMem (hc.starConvex h0) habs.absorbs hz
  obtain ⟨g, h1, h2⟩ := exists_extension_of_le_sublinear f (gauge C)
    (fun c hc => gauge_smul_of_nonneg hc.le) (gauge_add_le hc habs) hf
  refine ⟨g, ?_, fun x hx => (h2 x).trans_lt (separation_gauge_lt_one hC hx)⟩
  exact (h1 ⟨z, Submodule.mem_span_singleton_self z⟩).trans
    (LinearPMap.mkSpanSingleton'_apply_self _ _ _ _)

/-- **Separation in the ray topology** (for Gilboa, p. 123). In any real vector space, a convex
set `B` that is open along rays and a disjoint convex set `A` are separated by a linear
functional: it is below some number on `B` and at least that number on `A`. -/
theorem claim_9_3_3_separation {A B : Set E} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hBo : RayOpen B) (hd : Disjoint A B) (hAn : A.Nonempty) (hBn : B.Nonempty) :
    ∃ (f : E →ₗ[ℝ] ℝ) (c : ℝ), (∀ b ∈ B, f b < c) ∧ ∀ a ∈ A, c ≤ f a := by
  obtain ⟨a₀, ha₀⟩ := hAn
  obtain ⟨b₀, hb₀⟩ := hBn
  let z := a₀ - b₀
  let C := z +ᵥ (B - A)
  have hmem {b a : E} (hb : b ∈ B) (ha : a ∈ A) : z + (b - a) ∈ C :=
    Set.vadd_mem_vadd_set (Set.sub_mem_sub hb ha)
  have h0 : (0 : E) ∈ C := by
    have h := hmem hb₀ ha₀
    rwa [show z + (b₀ - a₀) = 0 by simp [z]] at h
  have hc : Convex ℝ C := (hB.sub hA).vadd _
  have hCo : RayOpen C := by
    rintro _ ⟨_, ⟨b, hb, a, ha, rfl⟩, rfl⟩ v
    obtain ⟨e, he, h1⟩ := hBo b hb v
    refine ⟨e, he, fun t h2 h3 => ?_⟩
    have h4 := hmem (h1 t h2 h3) ha
    change z + (b - a) + t • v ∈ C
    rwa [show z + (b - a) + t • v = z + (b + t • v - a) by abel]
  have hz : z ∉ C := by
    rintro ⟨_, ⟨b, hb, a, ha, rfl⟩, h⟩
    have h1 : z + (b - a) = z := h
    have h2 : b = a := sub_eq_zero.mp (by simpa using h1)
    exact Set.disjoint_left.mp hd ha (h2 ▸ hb)
  obtain ⟨f, hf1, hf2⟩ := separation_point h0 hc hCo hz
  have hle {b a : E} (hb : b ∈ B) (ha : a ∈ A) : f b < f a := by
    have h1 := hf2 _ (hmem hb ha)
    rw [map_add, hf1, map_sub] at h1
    linarith
  have hbdd : BddBelow (f '' A) := by
    refine ⟨f b₀, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact (hle hb₀ ha).le
  refine ⟨f, sInf (f '' A), fun b hb => ?_, fun a ha => csInf_le hbdd ⟨a, ha, rfl⟩⟩
  obtain ⟨e, he, h1⟩ := hBo b hb z
  have h2 : f b + e / 2 ≤ sInf (f '' A) := by
    refine le_csInf ⟨_, a₀, ha₀, rfl⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    have h3 := hle (h1 (e / 2) (by linarith) (by linarith)) ha
    rw [map_add, map_smul, hf1, smul_eq_mul, mul_one] at h3
    exact h3.le
  linarith

end Gilboa.LotteriesBets
