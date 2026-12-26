/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import TopkisConvexGames.StructureOrder

/-!
# Adjacent extreme points of a polyhedron

Topkis, *Supermodularity and Complementarity*, Section 5.2.3 (pp. 232-233).

* `IsAdjacent P x x'`: the book's first definition. No point of the line segment joining the two
  extreme points is on a line segment between two points of `P` outside of that line segment. Here
  both of the two points are outside: every point `z` of `P` is on the line segments from `z`.
* `isAdjacent_iff_isExtreme`: in a convex set this means that the line segment is a face.
* `claim_5_2_adjacent_iff_rank`: for a polyhedron in `ℝⁿ` this is equivalent to the book's second
  definition, that the coefficient vectors of the inequalities that are equalities at both points
  have rank `n - 1`.
* `core_eq_polyhedron`, `claim_5_2_core_adjacent_iff_rank`: the core is a polyhedron, and the
  coefficient vectors can be restricted to the sets that are tight for both points.
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

/-! ### Adjacency by line segments -/

/-- Two extreme points `x ≠ x'` of `P` are **adjacent** (Topkis, p. 232) if no point of the line
segment joining them is on a line segment between two points of `P` that are not on it. -/
def IsAdjacent {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E) (x x' : E) : Prop :=
  x ∈ P.extremePoints ℝ ∧ x' ∈ P.extremePoints ℝ ∧ x ≠ x' ∧
    ∀ z ∈ segment ℝ x x', ∀ a ∈ P, ∀ b ∈ P, a ∉ segment ℝ x x' → b ∉ segment ℝ x x' →
      z ∉ segment ℝ a b

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Adjacency is symmetric. -/
theorem isAdjacent_symm {P : Set E} {x x' : E} (h : IsAdjacent P x x') : IsAdjacent P x' x :=
  ⟨h.2.1, h.1, h.2.2.1.symm, by rw [segment_symm]; exact h.2.2.2⟩

/-- On the line through two extreme points, `P` contains only points of the line segment. -/
theorem mem_segment_of_line {P : Set E} {x x' a : E} (hx : x ∈ P.extremePoints ℝ)
    (hx' : x' ∈ P.extremePoints ℝ) (hne : x ≠ x') (ha : a ∈ P) {s : ℝ}
    (hs : a = x + s • (x' - x)) : a ∈ segment ℝ x x' := by
  have hd : x' - x ≠ 0 := sub_ne_zero.2 hne.symm
  have h0 : 0 ≤ s := by
    by_contra hneg
    have hs1 : 0 < 1 - s := by linarith
    have h1 := (mem_extremePoints_iff_left.1 hx).2 a ha x' hx'.1 ⟨1 / (1 - s), -s / (1 - s),
      by positivity, div_pos (by linarith) hs1, by field_simp; ring, by
        have h2 : (1 - s) • ((1 / (1 - s)) • a + (-s / (1 - s)) • x') = (1 - s) • x := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs1.ne',
            mul_div_cancel₀ _ hs1.ne', hs]
          module
        exact smul_right_injective E hs1.ne' h2⟩
    rw [hs, add_eq_left, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · linarith
    · exact hd h1
  have h1 : s ≤ 1 := by
    by_contra hgt
    have hs1 : 0 < s := by linarith
    have h1 := (mem_extremePoints_iff_left.1 hx').2 a ha x hx.1 ⟨1 / s, (s - 1) / s,
      by positivity, div_pos (by linarith) hs1, by field_simp; ring, by
        have h2 : s • ((1 / s) • a + ((s - 1) / s) • x) = s • x' := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs1.ne',
            mul_div_cancel₀ _ hs1.ne', hs]
          module
        exact smul_right_injective E hs1.ne' h2⟩
    have h3 : (s - 1) • (x' - x) = 0 := by
      rw [← sub_eq_zero.2 h1, hs]; module
    rcases smul_eq_zero.1 h3 with h4 | h4
    · linarith
    · exact hd h4
  exact ⟨1 - s, s, by linarith, h0, by ring, by rw [hs]; module⟩

/-- If `P` contains no line segment through a point of `[x, x']` with an end point off the line
through `x` and `x'`, then `x` and `x'` are adjacent. -/
theorem isAdjacent_of_line {P : Set E} {x x' : E} (hx : x ∈ P.extremePoints ℝ)
    (hx' : x' ∈ P.extremePoints ℝ) (hne : x ≠ x')
    (h : ∀ z ∈ segment ℝ x x', ∀ a ∈ P, ∀ b ∈ P, z ∈ openSegment ℝ a b →
      ∃ s : ℝ, a = x + s • (x' - x)) : IsAdjacent P x x' := by
  refine ⟨hx, hx', hne, fun z hz a ha b hb ha' hb' hzab => ?_⟩
  have h1 : z ∈ openSegment ℝ a b := mem_openSegment_of_ne_left_right (fun e => ha' (e ▸ hz))
    (fun e => hb' (e ▸ hz)) hzab
  obtain ⟨s, hs⟩ := h z hz a ha b hb h1
  exact ha' (mem_segment_of_line hx hx' hne ha hs)

/-- Two extreme points of a convex set are adjacent exactly when the line segment joining them is an
extreme subset (a face). -/
theorem isAdjacent_iff_isExtreme {P : Set E} (hP : Convex ℝ P) {x x' : E}
    (hx : x ∈ P.extremePoints ℝ) (hx' : x' ∈ P.extremePoints ℝ) (hne : x ≠ x') :
    IsAdjacent P x x' ↔ IsExtreme ℝ P (segment ℝ x x') := by
  constructor
  · intro h
    refine ⟨hP.segment_subset hx.1 hx'.1, fun a ha b hb z hz hzab => ?_⟩
    by_contra ha'
    have hb' : b ∈ segment ℝ x x' := by
      by_contra hb'
      exact h.2.2.2 z hz a ha b hb ha' hb' (openSegment_subset_segment ℝ a b hzab)
    obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hzab
    obtain ⟨u, v, _, _, huv, hu⟩ := hz
    obtain ⟨u', v', _, _, huv', rfl⟩ := hb'
    refine ha' (mem_segment_of_line hx hx' hne ha (s := (v - q * v') / p) ?_)
    have h1 : p • a = p • (x + ((v - q * v') / p) • (x' - x)) := by
      have h2 : p • a = u • x + v • x' - q • (u' • x + v' • x') := by rw [hu]; abel
      rw [h2, smul_add p x, smul_smul p, mul_div_cancel₀ _ hp.ne']
      have e1 : u = 1 - v := by linarith
      have e2 : u' = 1 - v' := by linarith
      have e3 : p = 1 - q := by linarith
      rw [e1, e2, e3]
      module
    exact smul_right_injective E hp.ne' h1
  · intro h
    refine isAdjacent_of_line hx hx' hne fun z hz a ha b hb hzab => ?_
    obtain ⟨u, v, _, _, huv, rfl⟩ := h.left_mem_of_mem_openSegment ha hb hz hzab
    refine ⟨v, ?_⟩
    have e1 : u = 1 - v := by linarith
    rw [e1]; module

/-- If `x` and `x'` are adjacent and `P` contains a line segment with the midpoint of `x` and `x'`
as its midpoint, then this line segment has the direction of `x' - x`. -/
theorem isAdjacent_midpoint {P : Set E} {x x' : E} (h : IsAdjacent P x x') {v : E}
    (h1 : (1 / 2 : ℝ) • (x + x') + v ∈ P) (h2 : (1 / 2 : ℝ) • (x + x') - v ∈ P) :
    ∃ c : ℝ, v = c • (x' - x) := by
  have hm : (1 / 2 : ℝ) • (x + x') ∈ segment ℝ x x' :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have hv : (1 / 2 : ℝ) • (x + x') ∈
      segment ℝ ((1 / 2 : ℝ) • (x + x') + v) ((1 / 2 : ℝ) • (x + x') - v) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  by_cases h3 : (1 / 2 : ℝ) • (x + x') + v ∈ segment ℝ x x'
  · obtain ⟨p, q, _, _, hpq, he⟩ := h3
    refine ⟨q - 1 / 2, ?_⟩
    have e1 : p = 1 - q := by linarith
    have e2 : v = p • x + q • x' - (1 / 2 : ℝ) • (x + x') := by rw [he]; abel
    rw [e2, e1]; module
  · by_cases h4 : (1 / 2 : ℝ) • (x + x') - v ∈ segment ℝ x x'
    · obtain ⟨p, q, _, _, hpq, he⟩ := h4
      refine ⟨1 / 2 - q, ?_⟩
      have e1 : p = 1 - q := by linarith
      have e2 : v = (1 / 2 : ℝ) • (x + x') - (p • x + q • x') := by rw [he]; abel
      rw [e2, e1]; module
    · exact absurd hv (h.2.2.2 _ hm _ h1 _ h2 h3 h4)

/-! ### Polyhedra -/

/-- A **polyhedron** (Topkis, p. 232): the solutions of the linear inequalities
`b k ≤ ∑ i, a k i * x i`. -/
def polyhedron {ι κ : Type*} [Fintype ι] (a : κ → ι → ℝ) (b : κ → ℝ) : Set (ι → ℝ) :=
  {x | ∀ k, b k ≤ ∑ i, a k i * x i}

/-- The inequalities that are equalities at both points. -/
def commonTight {ι κ : Type*} [Fintype ι] (a : κ → ι → ℝ) (b : κ → ℝ) (x x' : ι → ℝ) : Set κ :=
  {k | ∑ i, a k i * x i = b k ∧ ∑ i, a k i * x' i = b k}

variable {ι κ : Type*} [Fintype ι]

/-- Two extreme points of a polyhedron are adjacent exactly when the vectors orthogonal to the
coefficients of all common equalities are the multiples of `x' - x`. -/
theorem isAdjacent_iff_orthogonal [Finite κ] {a : κ → ι → ℝ} {b : κ → ℝ} {x x' : ι → ℝ}
    (hx : x ∈ (polyhedron a b).extremePoints ℝ) (hx' : x' ∈ (polyhedron a b).extremePoints ℝ)
    (hne : x ≠ x') : IsAdjacent (polyhedron a b) x x' ↔
      ∀ v : ι → ℝ, (∀ k ∈ commonTight a b x x', ∑ i, a k i * v i = 0) →
        ∃ c : ℝ, v = c • (x' - x) := by
  have hadd : ∀ (k : κ) (u v : ι → ℝ) (s t : ℝ), ∑ i, a k i * (s • u + t • v) i =
      s * ∑ i, a k i * u i + t * ∑ i, a k i * v i := fun k u v s t => by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  constructor
  · intro h v hv
    let m : ι → ℝ := (1 / 2 : ℝ) • (x + x')
    have hm : ∀ k, ∑ i, a k i * m i =
        1 / 2 * ∑ i, a k i * x i + 1 / 2 * ∑ i, a k i * x' i := fun k => by
      rw [← hadd]; simp only [m, smul_add]
    obtain ⟨δ, hδ, hle⟩ := exists_pos_le_of_finite
      (g := fun k : {k // k ∉ commonTight a b x x'} =>
        (∑ i, a k.1 i * m i - b k.1) / (1 + |∑ i, a k.1 i * v i|)) fun k => by
          refine div_pos ?_ (by positivity)
          have h1 := hx.1 k.1
          have h2 := hx'.1 k.1
          rw [hm]
          rcases h1.lt_or_eq with h3 | h3
          · linarith
          · rcases h2.lt_or_eq with h4 | h4
            · linarith
            · exact absurd ⟨h3.symm, h4.symm⟩ k.2
    have key : ∀ s : ℝ, |s| = δ → m + s • v ∈ polyhedron a b := fun s hs k => by
      have h1 : ∑ i, a k i * (m + s • v) i = ∑ i, a k i * m i + s * ∑ i, a k i * v i := by
        have := hadd k m v 1 s
        rwa [one_smul, one_mul] at this
      rw [h1]
      by_cases hk : k ∈ commonTight a b x x'
      · rw [hv k hk, hm, hk.1, hk.2]; linarith
      · have h2 := hle ⟨k, hk⟩
        simp only at h2
        rw [le_div_iff₀ (by positivity), mul_add, mul_one] at h2
        have h3 : -(δ * |∑ i, a k i * v i|) ≤ s * ∑ i, a k i * v i := by
          rw [← hs, ← abs_mul]; exact neg_abs_le _
        linarith
    obtain ⟨c, hc⟩ := isAdjacent_midpoint h (key δ (abs_of_pos hδ)) (by
      have := key (-δ) (by rw [abs_neg, abs_of_pos hδ])
      rwa [neg_smul, ← sub_eq_add_neg] at this)
    refine ⟨c / δ, smul_right_injective (ι → ℝ) hδ.ne' ?_⟩
    simp only
    rw [hc, smul_smul, mul_div_cancel₀ _ hδ.ne']
  · intro h
    refine isAdjacent_of_line hx hx' hne fun z hz u hu w hw hzuw => ?_
    have horth : ∀ k ∈ commonTight a b x x', ∑ i, a k i * (u - x) i = 0 := by
      intro k hk
      obtain ⟨p, q, _, _, hpq, rfl⟩ := hz
      obtain ⟨p', q', hp', hq', hpq', he⟩ := hzuw
      have h1 := hadd k x x' p q
      have h2 := hadd k u w p' q'
      rw [he, h1, hk.1, hk.2, ← add_mul, hpq, one_mul] at h2
      have h3 := mul_le_mul_of_nonneg_left (hw k) hq'.le
      have h4 : p' * b k + q' * b k = b k := by rw [← add_mul, hpq', one_mul]
      have h5 : ∑ i, a k i * u i ≤ b k := by
        by_contra hlt
        have := mul_lt_mul_of_pos_left (not_le.1 hlt) hp'
        linarith
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hk.1, le_antisymm h5 (hu k), sub_self]
    obtain ⟨c, hc⟩ := h (u - x) horth
    exact ⟨c, by rw [← hc]; abel⟩

/-- **Topkis, p. 233**: the two definitions of adjacency agree. Two distinct extreme points of a
polyhedron in `ℝⁿ` are adjacent if and only if the coefficient vectors of the inequalities that are
equalities at both points have rank `n - 1`. -/
theorem claim_5_2_adjacent_iff_rank [Finite κ] {a : κ → ι → ℝ} {b : κ → ℝ} {x x' : ι → ℝ}
    (hx : x ∈ (polyhedron a b).extremePoints ℝ) (hx' : x' ∈ (polyhedron a b).extremePoints ℝ)
    (hne : x ≠ x') : IsAdjacent (polyhedron a b) x x' ↔
      Module.finrank ℝ (Submodule.span ℝ (a '' commonTight a b x x')) = Fintype.card ι - 1 := by
  rw [isAdjacent_iff_orthogonal hx hx' hne]
  let M : Matrix (commonTight a b x x') ι ℝ := Matrix.of fun k => a k.1
  have hrow : M.rank = Module.finrank ℝ (Submodule.span ℝ (a '' commonTight a b x x')) := by
    rw [Matrix.rank_eq_finrank_span_row, Set.image_eq_range]
    rfl
  have hdim := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  have hker : ∀ v, v ∈ LinearMap.ker M.mulVecLin ↔
      ∀ k ∈ commonTight a b x x', ∑ i, a k i * v i = 0 := fun v => by
    rw [LinearMap.mem_ker, funext_iff]
    exact ⟨fun h k hk => h ⟨k, hk⟩, fun h k => h k.1 k.2⟩
  have hd : x' - x ∈ LinearMap.ker M.mulVecLin := (hker _).2 fun k hk => by
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hk.1, hk.2, sub_self]
  have hd0 : (⟨x' - x, hd⟩ : LinearMap.ker M.mulVecLin) ≠ 0 := fun h =>
    hne (sub_eq_zero.1 (congrArg Subtype.val h)).symm
  have hone := finrank_eq_one_iff_of_nonzero' (K := ℝ) _ hd0
  have hn : 0 < Fintype.card ι := by
    rw [Fintype.card_pos_iff]
    by_contra hι
    have := not_nonempty_iff.1 hι
    exact hne (Subsingleton.elim x x')
  have hrank : M.rank = Module.finrank ℝ (LinearMap.range M.mulVecLin) := rfl
  rw [← hrow, hrank]
  have h1 : Module.finrank ℝ (LinearMap.range M.mulVecLin) = Fintype.card ι - 1 ↔
      Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 1 := by omega
  rw [h1, hone]
  constructor
  · intro h w
    obtain ⟨c, hc⟩ := h w.1 ((hker _).1 w.2)
    exact ⟨c, Subtype.ext hc.symm⟩
  · intro h v hv
    obtain ⟨c, hc⟩ := h ⟨v, (hker v).2 hv⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-! ### The core as a polyhedron -/

/-- The coefficients of the inequalities of the core: the indicator vectors of the coalitions, and
minus the indicator vector of the set of all players. -/
def coreCoeff [DecidableEq ι] : Option (Finset ι) → ι → ℝ
  | none, _ => -1
  | some S, i => if i ∈ S then 1 else 0

/-- The constants of the inequalities of the core. -/
def coreConst (f : Finset ι → ℝ) : Option (Finset ι) → ℝ
  | none => -f Finset.univ
  | some S => f S

/-- The inequality of a coalition. -/
theorem coreCoeff_sum [DecidableEq ι] (y : ι → ℝ) (S : Finset ι) :
    ∑ i, coreCoeff (some S) i * y i = ∑ i ∈ S, y i := by
  simp [coreCoeff, Finset.sum_ite_mem]

/-- The inequality `-∑ yᵢ ≥ -f N`. -/
theorem coreCoeff_sum_none [DecidableEq ι] (y : ι → ℝ) :
    ∑ i, coreCoeff none i * y i = -∑ i, y i := by
  simp [coreCoeff]

/-- The core is a polyhedron. -/
theorem core_eq_polyhedron [DecidableEq ι] (f : Finset ι → ℝ) :
    core f = polyhedron coreCoeff (coreConst f) := by
  ext y
  rw [mem_core]
  constructor
  · rintro ⟨h1, h2⟩ (_ | S)
    · rw [coreCoeff_sum_none, h1]; exact le_rfl
    · rw [coreCoeff_sum]; exact h2 S
  · intro h
    have h1 := h none
    have h2 : ∀ S, f S ≤ ∑ i ∈ S, y i := fun S => by
      have := h (some S)
      rwa [coreCoeff_sum] at this
    rw [coreCoeff_sum_none] at h1
    exact ⟨le_antisymm (neg_le_neg_iff.1 h1) (h2 _), h2⟩

/-- **Topkis, p. 233**, for the core: two distinct extreme points are adjacent if and only if the
indicator vectors of the coalitions that are tight for both have rank `n - 1`. -/
theorem claim_5_2_core_adjacent_iff_rank [DecidableEq ι] {f : Finset ι → ℝ} {y' y'' : ι → ℝ}
    (hy' : y' ∈ (core f).extremePoints ℝ) (hy'' : y'' ∈ (core f).extremePoints ℝ)
    (hne : y' ≠ y'') : IsAdjacent (core f) y' y'' ↔
      Module.finrank ℝ (Submodule.span ℝ ((fun (S : Finset ι) (i : ι) => if i ∈ S then (1 : ℝ)
        else 0) '' {S | IsTight f y' S ∧ IsTight f y'' S})) = Fintype.card ι - 1 := by
  have h1 := isTight_univ hy'.1
  have h2 := isTight_univ hy''.1
  rw [core_eq_polyhedron] at hy' hy'' ⊢
  rw [claim_5_2_adjacent_iff_rank hy' hy'' hne]
  have key : Submodule.span ℝ (coreCoeff '' commonTight coreCoeff (coreConst f) y' y'') =
      Submodule.span ℝ ((fun (S : Finset ι) (i : ι) => if i ∈ S then (1 : ℝ) else 0) ''
        {S | IsTight f y' S ∧ IsTight f y'' S}) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨_ | S, hS, rfl⟩
      · have h3 : (coreCoeff none : ι → ℝ) =
            -(fun i : ι => if i ∈ (Finset.univ : Finset ι) then (1 : ℝ) else 0) := by
          funext i; simp [coreCoeff]
        rw [h3]
        exact Submodule.neg_mem _ (Submodule.subset_span ⟨Finset.univ, ⟨h1, h2⟩, rfl⟩)
      · obtain ⟨h3, h4⟩ := hS
        rw [coreCoeff_sum] at h3 h4
        exact Submodule.subset_span ⟨S, ⟨h3, h4⟩, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨S, ⟨h3, h4⟩, rfl⟩
      refine Submodule.subset_span ⟨some S, ⟨?_, ?_⟩, rfl⟩ <;> rw [coreCoeff_sum]
      · exact h3
      · exact h4
  rw [key]

end Topkis.ConvexGames
