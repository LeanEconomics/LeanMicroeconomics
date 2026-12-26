/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisLattices.Basics
import Mathlib.Data.Fintype.Lattice
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Tactic.Linarith

/-!
# Complete lattices and subcomplete sublattices

Topkis, *Supermodularity and Complementarity*, Section 2.3, p. 29, the text before the interval
topology, and the remark on intersections with closed intervals on p. 40.

The book calls a lattice complete when each *nonempty* subset has a supremum and an infimum, so the
empty lattice is complete. Two forms are used here.

* `IsCompleteLatticeOn S`: the subset `S` of a partially ordered set is a complete lattice in its
  own order, suprema and infima being taken within `S`.
* `IsSubcomplete S` (module `Basics`): suprema and infima are those of the ambient lattice.
  `IsSubcomplete (Set.univ : Set α)` says that the lattice `α` itself is complete.

For a nonempty lattice the second notion with `S = Set.univ` is the same as carrying a Mathlib
`CompleteLattice` structure (`claim_2_3_complete_iff_completeLattice`).
-/

namespace Topkis.Lattices

/-- The subset `S` of a partially ordered set is a **complete lattice** in the order it inherits
(Topkis, p. 29): each nonempty subset of `S` has a least upper bound within `S` and a greatest lower
bound within `S`. They may differ from the bounds in the whole space. -/
structure IsCompleteLatticeOn {α : Type*} [PartialOrder α] (S : Set α) : Prop where
  exists_sup : ∀ A ⊆ S, A.Nonempty → ∃ s, IsLeast (upperBounds A ∩ S) s
  exists_inf : ∀ A ⊆ S, A.Nonempty → ∃ s, IsGreatest (lowerBounds A ∩ S) s

/-- A nonempty subset that is a complete lattice in its own order has a greatest element
(Topkis, p. 29). -/
theorem IsCompleteLatticeOn.exists_isGreatest {α : Type*} [PartialOrder α] {S : Set α}
    (h : IsCompleteLatticeOn S) (hne : S.Nonempty) : ∃ g, IsGreatest S g := by
  obtain ⟨g, hg, -⟩ := h.exists_sup S subset_rfl hne
  exact ⟨g, hg.2, hg.1⟩

/-- A nonempty subset that is a complete lattice in its own order has a least element
(Topkis, p. 29). -/
theorem IsCompleteLatticeOn.exists_isLeast {α : Type*} [PartialOrder α] {S : Set α}
    (h : IsCompleteLatticeOn S) (hne : S.Nonempty) : ∃ g, IsLeast S g := by
  obtain ⟨g, hg, -⟩ := h.exists_inf S subset_rfl hne
  exact ⟨g, hg.2, hg.1⟩

/-- A nonempty subcomplete sublattice has a greatest element (Topkis, p. 29). -/
theorem IsSubcomplete.exists_isGreatest {α : Type*} [Lattice α] {S : Set α}
    (h : IsSubcomplete S) (hne : S.Nonempty) : ∃ g, IsGreatest S g := by
  obtain ⟨g, hg, hl⟩ := h.exists_isLUB S subset_rfl hne
  exact ⟨g, hg, hl.1⟩

/-- A nonempty subcomplete sublattice has a least element (Topkis, p. 29). -/
theorem IsSubcomplete.exists_isLeast {α : Type*} [Lattice α] {S : Set α}
    (h : IsSubcomplete S) (hne : S.Nonempty) : ∃ g, IsLeast S g := by
  obtain ⟨g, hg, hl⟩ := h.exists_isGLB S subset_rfl hne
  exact ⟨g, hg, hl.1⟩

/-- A least upper bound of a nonempty subset of a subcomplete sublattice lies in it. -/
theorem IsSubcomplete.isLUB_mem {α : Type*} [Lattice α] {S A : Set α} (h : IsSubcomplete S)
    (hA : A ⊆ S) (hne : A.Nonempty) {s : α} (hs : IsLUB A s) : s ∈ S := by
  obtain ⟨g, hg, hl⟩ := h.exists_isLUB A hA hne
  exact hs.unique hl ▸ hg

/-- A greatest lower bound of a nonempty subset of a subcomplete sublattice lies in it. -/
theorem IsSubcomplete.isGLB_mem {α : Type*} [Lattice α] {S A : Set α} (h : IsSubcomplete S)
    (hA : A ⊆ S) (hne : A.Nonempty) {s : α} (hs : IsGLB A s) : s ∈ S := by
  obtain ⟨g, hg, hl⟩ := h.exists_isGLB A hA hne
  exact hs.unique hl ▸ hg

/-- The empty set is (vacuously) subcomplete. -/
theorem completeness_empty {α : Type*} [Lattice α] : IsSubcomplete (∅ : Set α) :=
  ⟨⟨fun _ h => h.elim, fun _ h => h.elim⟩,
    fun _ hA hne => (hne.mono hA).elim fun _ h => h.elim,
    fun _ hA hne => (hne.mono hA).elim fun _ h => h.elim⟩

/-- A one-point set is a subcomplete sublattice. -/
theorem completeness_singleton {α : Type*} [Lattice α] (a : α) : IsSubcomplete ({a} : Set α) := by
  refine ⟨⟨supClosed_singleton, infClosed_singleton⟩, fun A hA hne => ⟨a, rfl, ?_⟩,
    fun A hA hne => ⟨a, rfl, ?_⟩⟩
  · rw [(Set.Nonempty.subset_singleton_iff hne).1 hA]; exact isLUB_singleton
  · rw [(Set.Nonempty.subset_singleton_iff hne).1 hA]; exact isGLB_singleton

/-- The intersection of two subcomplete sublattices is a subcomplete sublattice. -/
theorem IsSubcomplete.inter {α : Type*} [Lattice α] {S T : Set α} (hS : IsSubcomplete S)
    (hT : IsSubcomplete T) : IsSubcomplete (S ∩ T) := by
  refine ⟨⟨hS.isSublattice.supClosed.inter hT.isSublattice.supClosed,
    hS.isSublattice.infClosed.inter hT.isSublattice.infClosed⟩, fun A hA hne => ?_,
    fun A hA hne => ?_⟩
  · obtain ⟨s, hs, hl⟩ := hS.exists_isLUB A (fun x hx => (hA hx).1) hne
    exact ⟨s, ⟨hs, hT.isLUB_mem (fun x hx => (hA hx).2) hne hl⟩, hl⟩
  · obtain ⟨s, hs, hl⟩ := hS.exists_isGLB A (fun x hx => (hA hx).1) hne
    exact ⟨s, ⟨hs, hT.isGLB_mem (fun x hx => (hA hx).2) hne hl⟩, hl⟩

/-- The direct product of subcomplete sublattices is a subcomplete sublattice of the direct product
of the lattices. -/
theorem completeness_pi {ι : Type*} {X : ι → Type*} [∀ i, Lattice (X i)] {S : ∀ i, Set (X i)}
    (h : ∀ i, IsSubcomplete (S i)) : IsSubcomplete (Set.univ.pi S) := by
  refine ⟨⟨fun x hx y hy i hi => (h i).isSublattice.supClosed (hx i hi) (hy i hi),
    fun x hx y hy i hi => (h i).isSublattice.infClosed (hx i hi) (hy i hi)⟩,
    fun A hA hne => ?_, fun A hA hne => ?_⟩
  · have key : ∀ i, ∃ s ∈ S i, IsLUB (Function.eval i '' A) s := fun i =>
      (h i).exists_isLUB _ (by rintro _ ⟨x, hx, rfl⟩; exact hA hx i trivial) (hne.image _)
    choose s hs hl using key
    exact ⟨s, fun i _ => hs i, isLUB_pi.2 hl⟩
  · have key : ∀ i, ∃ s ∈ S i, IsGLB (Function.eval i '' A) s := fun i =>
      (h i).exists_isGLB _ (by rintro _ ⟨x, hx, rfl⟩; exact hA hx i trivial) (hne.image _)
    choose s hs hl using key
    exact ⟨s, fun i _ => hs i, isGLB_pi.2 hl⟩

/-- A finite sublattice of a lattice is subcomplete (Topkis, p. 29, from Lemma 2.2.1). -/
theorem claim_2_3_finite_subcomplete {α : Type*} [Lattice α] {S : Set α} (hS : IsSublattice S)
    (hfin : S.Finite) : IsSubcomplete S := by
  refine ⟨hS, fun A hA hne => ?_, fun A hA hne => ?_⟩
  · obtain ⟨F, rfl⟩ := (hfin.subset hA).exists_finset_coe
    have hF : F.Nonempty := by simpa using hne
    exact ⟨F.sup' hF id, hS.supClosed.finsetSup'_mem hF fun i hi => hA hi, F.isLUB_sup' hF⟩
  · obtain ⟨F, rfl⟩ := (hfin.subset hA).exists_finset_coe
    have hF : F.Nonempty := by simpa using hne
    exact ⟨F.inf' hF id, hS.infClosed.finsetInf'_mem hF fun i hi => hA hi, F.isGLB_inf' hF⟩

/-- Every sublattice of a finite lattice is subcomplete (Topkis, p. 29). -/
theorem claim_2_3_sublattice_of_finite {α : Type*} [Lattice α] [Finite α] {S : Set α}
    (hS : IsSublattice S) : IsSubcomplete S :=
  claim_2_3_finite_subcomplete hS S.toFinite

/-- A finite lattice is complete (Topkis, p. 29, from Lemma 2.2.1). -/
theorem claim_2_3_finite_complete {α : Type*} [Lattice α] [Finite α] :
    IsSubcomplete (Set.univ : Set α) :=
  claim_2_3_sublattice_of_finite isSublattice_univ

/-- In a Mathlib complete lattice the whole space is subcomplete, so every theorem of this project
about a nonempty subcomplete sublattice applies to a `CompleteLattice` type. -/
theorem completeness_univ {α : Type*} [CompleteLattice α] : IsSubcomplete (Set.univ : Set α) :=
  ⟨isSublattice_univ, fun A _ _ => ⟨sSup A, trivial, isLUB_sSup A⟩,
    fun A _ _ => ⟨sInf A, trivial, isGLB_sInf A⟩⟩

/-- For the whole lattice, being complete in its own order and being subcomplete are the same. -/
theorem completeness_univ_iff {α : Type*} [Lattice α] :
    IsCompleteLatticeOn (Set.univ : Set α) ↔ IsSubcomplete (Set.univ : Set α) := by
  constructor
  · intro h
    refine ⟨isSublattice_univ, fun A hA hne => ?_, fun A hA hne => ?_⟩
    · obtain ⟨s, hs⟩ := h.exists_sup A hA hne
      exact ⟨s, trivial, by simpa [IsLUB] using hs⟩
    · obtain ⟨s, hs⟩ := h.exists_inf A hA hne
      exact ⟨s, trivial, by simpa [IsGLB] using hs⟩
  · intro h
    refine ⟨fun A hA hne => ?_, fun A hA hne => ?_⟩
    · obtain ⟨s, -, hs⟩ := h.exists_isLUB A hA hne
      exact ⟨s, by simpa [IsLUB] using hs⟩
    · obtain ⟨s, -, hs⟩ := h.exists_isGLB A hA hne
      exact ⟨s, by simpa [IsGLB] using hs⟩

/-- The book's completeness (each nonempty subset has a supremum and an infimum, Topkis p. 29) is,
for a nonempty lattice, the same as Mathlib's: there is a `CompleteLattice` structure with the same
order. -/
theorem claim_2_3_complete_iff_completeLattice {α : Type*} [L : Lattice α] [Nonempty α] :
    IsSubcomplete (Set.univ : Set α) ↔
      ∃ c : CompleteLattice α, c.toPartialOrder = L.toPartialOrder := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h.exists_isLeast Set.univ_nonempty
    have key : ∀ A : Set α, ∃ s, IsLUB A s := by
      intro A
      rcases A.eq_empty_or_nonempty with rfl | hne
      · exact ⟨b, by simp, fun x _ => hb.2 trivial⟩
      · obtain ⟨s, -, hs⟩ := h.exists_isLUB A (Set.subset_univ A) hne
        exact ⟨s, hs⟩
    choose f hf using key
    let : SupSet α := ⟨f⟩
    exact ⟨completeLatticeOfSup α hf, rfl⟩
  · rintro ⟨c, hc⟩
    have hle : ∀ x y : α, c.le x y ↔ L.le x y := fun x y =>
      iff_of_eq (congrArg (fun p : PartialOrder α => p.le x y) hc)
    refine ⟨isSublattice_univ, fun A _ _ => ⟨c.sSup A, trivial, ?_⟩,
      fun A _ _ => ⟨c.sInf A, trivial, ?_⟩⟩
    · exact ⟨fun x hx => (hle _ _).1 ((c.isLUB_sSup A).1 hx),
        fun y hy => (hle _ _).1 ((c.isLUB_sSup A).2 fun x hx => (hle _ _).2 (hy hx))⟩
    · exact ⟨fun x hx => (hle _ _).1 ((c.isGLB_sInf A).1 hx),
        fun y hy => (hle _ _).1 ((c.isGLB_sInf A).2 fun x hx => (hle _ _).2 (hy hx))⟩

/-- A subset `S` is a complete lattice in its own order exactly when each nonempty set of the
subtype `↥S` has a least upper bound and a greatest lower bound there. -/
theorem completeness_on_iff_subtype {α : Type*} [PartialOrder α] {S : Set α} :
    IsCompleteLatticeOn S ↔
      ∀ A : Set S, A.Nonempty → (∃ s, IsLUB A s) ∧ ∃ s, IsGLB A s := by
  constructor
  · intro h A hne
    have hsub : Subtype.val '' A ⊆ S := by rintro _ ⟨x, -, rfl⟩; exact x.2
    obtain ⟨s, ⟨hs, hsS⟩, hl⟩ := h.exists_sup _ hsub (hne.image _)
    obtain ⟨t, ⟨ht, htS⟩, hg⟩ := h.exists_inf _ hsub (hne.image _)
    exact ⟨⟨⟨s, hsS⟩, fun x hx => hs ⟨x, hx, rfl⟩,
      fun y hy => hl ⟨by rintro _ ⟨x, hx, rfl⟩; exact hy hx, y.2⟩⟩,
      ⟨⟨t, htS⟩, fun x hx => ht ⟨x, hx, rfl⟩,
      fun y hy => hg ⟨by rintro _ ⟨x, hx, rfl⟩; exact hy hx, y.2⟩⟩⟩
  · intro h
    refine ⟨fun A hA ⟨a, ha⟩ => ?_, fun A hA ⟨a, ha⟩ => ?_⟩
    · obtain ⟨s, hs⟩ := (h {x : S | x.1 ∈ A} ⟨⟨a, hA ha⟩, ha⟩).1
      exact ⟨s, ⟨fun x hx => hs.1 (show (⟨x, hA hx⟩ : S) ∈ _ from hx), s.2⟩,
        fun y hy => hs.2 (show (⟨y, hy.2⟩ : S) ∈ _ from fun x hx => hy.1 hx)⟩
    · obtain ⟨s, hs⟩ := (h {x : S | x.1 ∈ A} ⟨⟨a, hA ha⟩, ha⟩).2
      exact ⟨s, ⟨fun x hx => hs.1 (show (⟨x, hA hx⟩ : S) ∈ _ from hx), s.2⟩,
        fun y hy => hs.2 (show (⟨y, hy.2⟩ : S) ∈ _ from fun x hx => hy.1 hx)⟩

/-- A nonempty complete lattice has a greatest element and a least element (Topkis, p. 29). -/
theorem claim_2_3_complete_greatest_least {α : Type*} [Lattice α] [Nonempty α]
    (h : IsSubcomplete (Set.univ : Set α)) : (∃ g : α, IsTop g) ∧ ∃ l : α, IsBot l := by
  obtain ⟨g, hg⟩ := h.exists_isGreatest Set.univ_nonempty
  obtain ⟨l, hl⟩ := h.exists_isLeast Set.univ_nonempty
  exact ⟨⟨g, fun x => hg.2 trivial⟩, ⟨l, fun x => hl.2 trivial⟩⟩

/-- In a subcomplete sublattice `S` the supremum of a nonempty subset taken in the whole lattice and
the one taken within `S` are the same (Topkis, p. 29). -/
theorem claim_2_3_sup_eq {α : Type*} [Lattice α] {S A : Set α} (h : IsSubcomplete S)
    (hA : A ⊆ S) (hne : A.Nonempty) (s : α) :
    IsLUB A s ↔ IsLeast (upperBounds A ∩ S) s := by
  constructor
  · intro hs
    exact ⟨⟨hs.1, h.isLUB_mem hA hne hs⟩, fun y hy => hs.2 hy.1⟩
  · intro hs
    obtain ⟨g, hg, hl⟩ := h.exists_isLUB A hA hne
    have : s = g := le_antisymm (hs.2 ⟨hl.1, hg⟩) (hl.2 hs.1.1)
    exact this ▸ hl

/-- In a subcomplete sublattice `S` the infimum of a nonempty subset taken in the whole lattice and
the one taken within `S` are the same (Topkis, p. 29). -/
theorem claim_2_3_inf_eq {α : Type*} [Lattice α] {S A : Set α} (h : IsSubcomplete S)
    (hA : A ⊆ S) (hne : A.Nonempty) (s : α) :
    IsGLB A s ↔ IsGreatest (lowerBounds A ∩ S) s := by
  constructor
  · intro hs
    exact ⟨⟨hs.1, h.isGLB_mem hA hne hs⟩, fun y hy => hs.2 hy.1⟩
  · intro hs
    obtain ⟨g, hg, hl⟩ := h.exists_isGLB A hA hne
    have : s = g := le_antisymm (hl.2 hs.1.1) (hs.2 ⟨hl.1, hg⟩)
    exact this ▸ hl

/-- A subcomplete sublattice is itself a complete lattice (Topkis, p. 29). -/
theorem claim_2_3_subcomplete_complete {α : Type*} [Lattice α] {S : Set α}
    (h : IsSubcomplete S) : IsCompleteLatticeOn S := by
  refine ⟨fun A hA hne => ?_, fun A hA hne => ?_⟩
  · obtain ⟨s, -, hs⟩ := h.exists_isLUB A hA hne
    exact ⟨s, (claim_2_3_sup_eq h hA hne s).1 hs⟩
  · obtain ⟨s, -, hs⟩ := h.exists_isGLB A hA hne
    exact ⟨s, (claim_2_3_inf_eq h hA hne s).1 hs⟩

/-- The part of a subcomplete sublattice above a given element of the lattice is a subcomplete
sublattice (Topkis, p. 40). -/
theorem claim_2_5_inter_Ici {α : Type*} [Lattice α] {S : Set α} (h : IsSubcomplete S) (a : α) :
    IsSubcomplete (S ∩ Set.Ici a) := by
  refine ⟨⟨fun x hx y hy => ⟨h.isSublattice.supClosed hx.1 hy.1, le_sup_of_le_left hx.2⟩,
    fun x hx y hy => ⟨h.isSublattice.infClosed hx.1 hy.1, le_inf hx.2 hy.2⟩⟩,
    fun A hA hne => ?_, fun A hA hne => ?_⟩
  · obtain ⟨s, hs, hl⟩ := h.exists_isLUB A (fun x hx => (hA hx).1) hne
    obtain ⟨x, hx⟩ := hne
    exact ⟨s, ⟨hs, le_trans (hA hx).2 (hl.1 hx)⟩, hl⟩
  · obtain ⟨s, hs, hl⟩ := h.exists_isGLB A (fun x hx => (hA hx).1) hne
    exact ⟨s, ⟨hs, hl.2 fun x hx => (hA hx).2⟩, hl⟩

/-- The part of a subcomplete sublattice below a given element of the lattice is a subcomplete
sublattice (Topkis, p. 40). -/
theorem claim_2_5_inter_Iic {α : Type*} [Lattice α] {S : Set α} (h : IsSubcomplete S) (a : α) :
    IsSubcomplete (S ∩ Set.Iic a) := by
  refine ⟨⟨fun x hx y hy => ⟨h.isSublattice.supClosed hx.1 hy.1, sup_le hx.2 hy.2⟩,
    fun x hx y hy => ⟨h.isSublattice.infClosed hx.1 hy.1, inf_le_of_left_le hx.2⟩⟩,
    fun A hA hne => ?_, fun A hA hne => ?_⟩
  · obtain ⟨s, hs, hl⟩ := h.exists_isLUB A (fun x hx => (hA hx).1) hne
    exact ⟨s, ⟨hs, hl.2 fun x hx => (hA hx).2⟩, hl⟩
  · obtain ⟨s, hs, hl⟩ := h.exists_isGLB A (fun x hx => (hA hx).1) hne
    obtain ⟨x, hx⟩ := hne
    exact ⟨s, ⟨hs, le_trans (hl.1 hx) (hA hx).2⟩, hl⟩

/-- The part of a subcomplete sublattice in a closed interval of the lattice is a subcomplete
sublattice (Topkis, p. 40). -/
theorem claim_2_5_inter_Icc {α : Type*} [Lattice α] {S : Set α} (h : IsSubcomplete S) (a b : α) :
    IsSubcomplete (S ∩ Set.Icc a b) := by
  rw [← Set.Ici_inter_Iic, ← Set.inter_assoc]
  exact claim_2_5_inter_Iic (claim_2_5_inter_Ici h a) b

/-- Each closed interval of a complete lattice, of any of the three forms, is a subcomplete
sublattice (Topkis, p. 29). By `claim_2_3_sup_eq` and `claim_2_3_inf_eq` the suprema and infima of
its nonempty subsets are therefore the same within the interval as in the whole lattice. -/
theorem claim_2_3_closed_interval {α : Type*} [Lattice α]
    (h : IsSubcomplete (Set.univ : Set α)) (a b : α) :
    IsSubcomplete (Set.Icc a b) ∧ IsSubcomplete (Set.Ici a) ∧ IsSubcomplete (Set.Iic b) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using claim_2_5_inter_Icc h a b
  · simpa using claim_2_5_inter_Ici h a
  · simpa using claim_2_5_inter_Iic h b

/-- For the *empty* subset the suprema can differ: in the complete lattice `{0, 1}` the interval
`[1, 1]` has least element `1`, which is the supremum of the empty set within the interval, while
the supremum of the empty set in the whole lattice is `0`. So "any subset" on p. 29 has to be read
as "any nonempty subset", as in the definition of completeness. -/
theorem claim_2_3_closed_interval_empty_printed_false :
    IsLUB (∅ : Set (Fin 2)) 0 ∧
      IsLeast (upperBounds (∅ : Set (Fin 2)) ∩ Set.Icc 1 1) 1 := by
  exact ⟨isLUB_empty, ⟨by simp, fun x hx => hx.2.1⟩⟩

/-- **A complete lattice inside a complete lattice need not be subcomplete** (Topkis, p. 29). In
`X = [0, 2]` the subset `X' = [0, 1) ∪ {2}` is a sublattice and a complete lattice in its own order,
but the supremum in `X` of `X'' = [0, 1)` is `1`, which is not in `X'`; so `X'` is not
subcomplete. -/
theorem claim_2_3_complete_not_subcomplete :
    IsSubcomplete (Set.univ : Set (Set.Icc (0 : ℝ) 2)) ∧
      IsSublattice {x : Set.Icc (0 : ℝ) 2 | x.1 < 1 ∨ x.1 = 2} ∧
      IsCompleteLatticeOn {x : Set.Icc (0 : ℝ) 2 | x.1 < 1 ∨ x.1 = 2} ∧
      IsLUB {x : Set.Icc (0 : ℝ) 2 | x.1 < 1} ⟨1, by norm_num, by norm_num⟩ ∧
      ¬ IsSubcomplete {x : Set.Icc (0 : ℝ) 2 | x.1 < 1 ∨ x.1 = 2} := by
  have hlub : IsLUB {x : Set.Icc (0 : ℝ) 2 | x.1 < 1} ⟨1, by norm_num, by norm_num⟩ := by
    refine ⟨fun x hx => le_of_lt (show x.1 < 1 from hx), fun y hy => ?_⟩
    change (1 : ℝ) ≤ y.1
    refine le_of_forall_lt fun c hc => ?_
    have h0 : (0 : ℝ) ≤ max c 0 := le_max_right _ _
    have h1 : max c 0 < 1 := max_lt hc one_pos
    have hm : (max c 0 + 1) / 2 ≤ y.1 :=
      hy (show (⟨(max c 0 + 1) / 2, by constructor <;> linarith⟩ : Set.Icc (0 : ℝ) 2) ∈ _ from by
        change (max c 0 + 1) / 2 < 1; linarith)
    have := le_max_left c 0
    linarith
  have hcomp : IsSubcomplete (Set.univ : Set (Set.Icc (0 : ℝ) 2)) := by
    have : Fact ((0 : ℝ) ≤ 2) := ⟨by norm_num⟩
    refine ⟨isSublattice_univ, fun A _ _ => ⟨sSup A, trivial, isLUB_sSup A⟩,
      fun A _ _ => ⟨sInf A, trivial, isGLB_sInf A⟩⟩
  have hsub : IsSublattice {x : Set.Icc (0 : ℝ) 2 | x.1 < 1 ∨ x.1 = 2} := by
    refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_⟩
    · rcases le_total x y with h | h
      · rwa [sup_eq_right.2 h]
      · rwa [sup_eq_left.2 h]
    · rcases le_total x y with h | h
      · rwa [inf_eq_left.2 h]
      · rwa [inf_eq_right.2 h]
  refine ⟨hcomp, hsub, ⟨fun A hA hne => ?_, fun A hA hne => ?_⟩, hlub, fun h => ?_⟩
  · obtain ⟨s, -, hs⟩ := hcomp.exists_isLUB A (Set.subset_univ A) hne
    by_cases h1 : s.1 < 1
    · exact ⟨s, ⟨hs.1, Or.inl h1⟩, fun y hy => hs.2 hy.1⟩
    by_cases hmem : s ∈ A
    · exact ⟨s, ⟨hs.1, hA hmem⟩, fun y hy => hs.2 hy.1⟩
    · refine ⟨⟨2, by norm_num, le_rfl⟩, ⟨fun x _ => x.2.2, Or.inr rfl⟩, fun y hy => ?_⟩
      rcases hy.2 with hy1 | hy2
      · have : s.1 ≤ y.1 := hs.2 hy.1
        exact absurd (lt_of_le_of_lt this hy1) h1
      · exact (show (2 : ℝ) ≤ y.1 from hy2.ge)
  · obtain ⟨s, -, hs⟩ := hcomp.exists_isGLB A (Set.subset_univ A) hne
    refine ⟨s, ⟨hs.1, ?_⟩, fun y hy => hs.2 hy.1⟩
    by_cases hex : ∃ x ∈ A, x.1 < 1
    · obtain ⟨x, hx, hx1⟩ := hex
      exact Or.inl (lt_of_le_of_lt (show s.1 ≤ x.1 from hs.1 hx) hx1)
    · right
      have : (⟨2, by norm_num, le_rfl⟩ : Set.Icc (0 : ℝ) 2) ≤ s := hs.2 fun x hx => by
        rcases hA hx with h | h
        · exact absurd ⟨x, hx, h⟩ hex
        · exact (show (2 : ℝ) ≤ x.1 from h.ge)
      exact le_antisymm s.2.2 this
  · have := h.isLUB_mem (fun x hx => Or.inl hx) ⟨⟨0, by norm_num, by norm_num⟩,
      show (0 : ℝ) < 1 from one_pos⟩ hlub
    rcases this with h | h
    · exact lt_irrefl _ h
    · norm_num at h

end Topkis.Lattices
