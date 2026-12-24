/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisSupermodularFunctions.Definitions
import TopkisLattices.IntervalTopology
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Order.Preorder.Chain

/-!
# Sets of maximizers of a supermodular function

Topkis, *Supermodularity and Complementarity*, Section 2.7.1, pp. 66-70, apart from the converses
in `MaximizerConverses`: the maximizers of a supermodular or quasisupermodular function form a
sublattice (Theorems 2.7.1, 2.7.2), which has a greatest and a least element when the domain is
finite, or compact in `ℝⁿ` with an upper semicontinuous objective (Corollary 2.7.1); the maximizers
of a strictly supermodular function form a chain (Theorem 2.7.5).

The domain is a sublattice `S` of a lattice. A sublattice may be empty, so no existence of a
maximizer is assumed or concluded in the three theorems. Each result has a version for the
minimizers of a submodular function, written `argmaxOn (fun x => -f x) S`. The analogous facts
about concave functions that the book mentions are included.
-/

namespace Topkis.SupermodularFunctions

open Topkis.Lattices

/-- The minimizers of `f` are the maximizers of `-f`. -/
theorem maximizers_mem_argmaxOn_neg {α : Type*} {f : α → ℝ} {S : Set α} {x : α} :
    x ∈ argmaxOn (fun x => -f x) S ↔ x ∈ S ∧ ∀ y ∈ S, f x ≤ f y :=
  and_congr_right fun _ => forall₂_congr fun _ _ => neg_le_neg_iff

/-- The set of maximizers is contained in the feasible set. -/
theorem maximizers_subset {α β : Type*} [Preorder β] {f : α → β} {S : Set α} :
    argmaxOn f S ⊆ S := fun _ hx => hx.1

/-! ### Theorems 2.7.1, 2.7.2 and 2.7.5 -/

/-- **Theorem 2.7.2** (Topkis, p. 67): the maximizers of a quasisupermodular function from a
lattice into a chain form a sublattice. The domain is a sublattice `S`. -/
theorem theorem_2_7_2 {α β : Type*} [Lattice α] [LinearOrder β] {f : α → β} {S : Set α}
    (hS : IsSublattice S) (hf : QuasisupermodularOn f S) : IsSublattice (argmaxOn f S) := by
  have key : ∀ x ∈ argmaxOn f S, ∀ y ∈ argmaxOn f S, x ⊔ y ∈ argmaxOn f S ∧
      x ⊓ y ∈ argmaxOn f S := by
    intro x hx y hy
    have hsup := hS.supClosed hx.1 hy.1
    have hinf := hS.infClosed hx.1 hy.1
    have h := hf hx.1 hy.1
    have h1 : f x ≤ f (x ⊓ y) := not_lt.1 fun hlt => (h.2 hlt).not_ge (hy.2 _ hsup)
    have h2 : f y ≤ f (x ⊔ y) := h.1 (hx.2 _ hinf)
    exact ⟨⟨hsup, fun z hz => (hy.2 z hz).trans h2⟩, ⟨hinf, fun z hz => (hx.2 z hz).trans h1⟩⟩
  exact ⟨fun x hx y hy => (key x hx y hy).1, fun x hx y hy => (key x hx y hy).2⟩

/-- **Theorem 2.7.1** (Topkis, p. 66): the maximizers of a supermodular function on a lattice form
a sublattice. The domain is a sublattice `S`. -/
theorem theorem_2_7_1 {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α} (hS : IsSublattice S)
    (hf : SupermodularOn f S) : IsSublattice (argmaxOn f S) :=
  theorem_2_7_2 hS fun x hx y hy =>
    ⟨fun h => by linarith [hf hx hy], fun h => by linarith [hf hx hy]⟩

/-- **Theorem 2.7.1** (Topkis, p. 66) for a function that is supermodular on the whole lattice. -/
theorem theorem_2_7_1_univ {α : Type*} [Lattice α] {f : α → ℝ}
    (hf : SupermodularOn f Set.univ) : IsSublattice (argmaxOn f Set.univ) :=
  theorem_2_7_1 ⟨fun _ _ _ _ => Set.mem_univ _, fun _ _ _ _ => Set.mem_univ _⟩ hf

/-- **Theorem 2.7.1** (Topkis, p. 66), dual version: the minimizers of a submodular function on a
sublattice form a sublattice. -/
theorem theorem_2_7_1_min {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α} (hS : IsSublattice S)
    (hf : SubmodularOn f S) : IsSublattice {x | x ∈ S ∧ ∀ y ∈ S, f x ≤ f y} := by
  have h := theorem_2_7_1 hS hf
  rwa [show argmaxOn (fun x => -f x) S = {x | x ∈ S ∧ ∀ y ∈ S, f x ≤ f y} from
    Set.ext fun _ => maximizers_mem_argmaxOn_neg] at h

/-- **Theorem 2.7.5** (Topkis, p. 69): the maximizers of a strictly supermodular function on a
lattice form a chain. -/
theorem theorem_2_7_5 {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α} (hS : IsSublattice S)
    (hf : StrictSupermodularOn f S) : IsChain (· ≤ ·) (argmaxOn f S) := by
  intro x hx y hy _
  by_contra h
  rw [not_or] at h
  linarith [hf hx.1 hy.1 h.1 h.2, hy.2 _ (hS.supClosed hx.1 hy.1),
    hx.2 _ (hS.infClosed hx.1 hy.1)]

/-- **Theorem 2.7.5** (Topkis, p. 69), dual version: the minimizers of a strictly submodular
function on a sublattice form a chain. -/
theorem theorem_2_7_5_min {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α} (hS : IsSublattice S)
    (hf : StrictSubmodularOn f S) : IsChain (· ≤ ·) {x | x ∈ S ∧ ∀ y ∈ S, f x ≤ f y} := by
  have h := theorem_2_7_5 hS hf
  rwa [show argmaxOn (fun x => -f x) S = {x | x ∈ S ∧ ∀ y ∈ S, f x ≤ f y} from
    Set.ext fun _ => maximizers_mem_argmaxOn_neg] at h

/-! ### Corollary 2.7.1 -/

/-- A real-valued function attains its maximum on a nonempty finite set. -/
theorem maximizers_nonempty_of_finite {α : Type*} {f : α → ℝ} {S : Set α} (hfin : S.Finite)
    (hne : S.Nonempty) : (argmaxOn f S).Nonempty := by
  obtain ⟨x, hx, h⟩ := hfin.exists_maximalFor f S hne
  exact ⟨x, hx, fun y hy => (le_total (f y) (f x)).elim id fun h' => h hy h'⟩

/-- **Corollary 2.7.1(a)** (Topkis, p. 67): the maximizers of a supermodular function on a nonempty
finite lattice `S` form a nonempty subcomplete sublattice. -/
theorem corollary_2_7_1_a {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α} (hS : IsSublattice S)
    (hf : SupermodularOn f S) (hfin : S.Finite) (hne : S.Nonempty) :
    (argmaxOn f S).Nonempty ∧ IsSubcomplete (argmaxOn f S) :=
  ⟨maximizers_nonempty_of_finite hfin hne,
    claim_2_3_finite_subcomplete (theorem_2_7_1 hS hf) (hfin.subset maximizers_subset)⟩

/-- **Corollary 2.7.1(b)** (Topkis, p. 67): the maximizers of an upper semicontinuous supermodular
function on a nonempty compact sublattice of `ℝⁿ` form a nonempty compact and subcomplete
sublattice of `ℝⁿ`. -/
theorem corollary_2_7_1_b {ι : Type*} {f : (ι → ℝ) → ℝ} {S : Set (ι → ℝ)} (hS : IsSublattice S)
    (hf : SupermodularOn f S) (hc : IsCompact S) (hne : S.Nonempty)
    (husc : UpperSemicontinuousOn f S) :
    (argmaxOn f S).Nonempty ∧ IsCompact (argmaxOn f S) ∧ IsSubcomplete (argmaxOn f S) := by
  obtain ⟨x, hx, hmax⟩ := husc.exists_isMaxOn hne hc
  have heq : argmaxOn f S = S ∩ f ⁻¹' Set.Ici (f x) := Set.ext fun y =>
    ⟨fun hy => ⟨hy.1, hy.2 x hx⟩, fun hy => ⟨hy.1, fun z hz => (hmax hz).trans hy.2⟩⟩
  have hcomp : IsCompact (argmaxOn f S) := by
    rw [heq]
    exact husc.isCompact_inter_preimage_Ici hc _
  exact ⟨⟨x, hx, fun y hy => hmax hy⟩, hcomp, (theorem_2_3_1 (theorem_2_7_1 hS hf)).2 hcomp⟩

/-- **Corollary 2.7.1**, last statement (Topkis, p. 67), under the conditions of part (a): there
are a greatest and a least maximizer. -/
theorem corollary_2_7_1_a_greatest_least {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α}
    (hS : IsSublattice S) (hf : SupermodularOn f S) (hfin : S.Finite) (hne : S.Nonempty) :
    (∃ g, IsGreatest (argmaxOn f S) g) ∧ ∃ l, IsLeast (argmaxOn f S) l :=
  have h := corollary_2_7_1_a hS hf hfin hne
  ⟨h.2.exists_isGreatest h.1, h.2.exists_isLeast h.1⟩

/-- **Corollary 2.7.1**, last statement (Topkis, p. 67), under the conditions of part (b): there
are a greatest and a least maximizer. -/
theorem corollary_2_7_1_b_greatest_least {ι : Type*} {f : (ι → ℝ) → ℝ} {S : Set (ι → ℝ)}
    (hS : IsSublattice S) (hf : SupermodularOn f S) (hc : IsCompact S) (hne : S.Nonempty)
    (husc : UpperSemicontinuousOn f S) :
    (∃ g, IsGreatest (argmaxOn f S) g) ∧ ∃ l, IsLeast (argmaxOn f S) l :=
  have h := corollary_2_7_1_b hS hf hc hne husc
  ⟨h.2.2.exists_isGreatest h.1, h.2.2.exists_isLeast h.1⟩

/-! ### The analogous properties of concave functions -/

/-- **The analogue of Theorem 2.7.1** (Topkis, p. 66): the maximizers of a concave function on a
convex set form a convex set. -/
theorem claim_2_7_concave_argmax_convex {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ}
    {S : Set E} (hf : ConcaveOn ℝ S f) : Convex ℝ (argmaxOn f S) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hf.1 hx.1 hy.1 ha hb hab, fun z hz => ?_⟩
  have h := hf.2 hx.1 hy.1 ha hb hab
  simp only [smul_eq_mul] at h
  calc f z = a * f z + b * f z := by rw [← add_mul, hab, one_mul]
    _ ≤ a * f x + b * f y :=
      add_le_add (mul_le_mul_of_nonneg_left (hx.2 z hz) ha)
        (mul_le_mul_of_nonneg_left (hy.2 z hz) hb)
    _ ≤ _ := h

/-- **The analogue of Theorem 2.7.5** (Topkis, p. 69): a strictly concave function on a convex set
has at most one maximizer. -/
theorem claim_2_7_strictConcave_argmax_subsingleton {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} {S : Set E} (hf : StrictConcaveOn ℝ S f) : (argmaxOn f S).Subsingleton := by
  intro x hx y hy
  by_contra hxy
  have h := hf.2 hx.1 hy.1 hxy (half_pos one_pos) (half_pos one_pos) (add_halves (1 : ℝ))
  have h1 := hx.2 _ (hf.1 hx.1 hy.1 (half_pos one_pos).le (half_pos one_pos).le
    (add_halves (1 : ℝ)))
  have h2 := hx.2 y hy.1
  have h3 := hy.2 x hx.1
  simp only [smul_eq_mul] at h
  linarith

end Topkis.SupermodularFunctions
