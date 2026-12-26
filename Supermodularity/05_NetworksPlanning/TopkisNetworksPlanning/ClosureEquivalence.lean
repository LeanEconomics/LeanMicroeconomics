/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisNetworksPlanning.ClosureProblem
import TopkisSupermodularFunctions.Maximizers

/-!
# Equivalent combinatorial structures

Topkis, *Supermodularity and Complementarity*, Section 3.7.4, pp. 150-151 (Monma and Topkis):
`theorem_3_7_7`. Nonempty sublattices of the power set of a finite set, sets of maximizers of
supermodular functions, collections of minimum cuts and collections of maximum closures are the same
collections of sets.
-/

namespace Topkis.NetworksPlanning

open Topkis.Lattices Topkis.SupermodularFunctions

variable {V : Type*}

/-- `X ↦ X ∪ {s}` preserves unions. -/
theorem addSource_union [DecidableEq V] (X Y : Finset V) :
    addSource (X ∪ Y) = addSource X ∪ addSource Y := by
  ext z
  rcases z with x | (_ | _)
  · simp only [Finset.mem_union, inl_mem_addSource]
  · simp only [Finset.mem_union, source_mem_addSource, or_self]
  · simp only [Finset.mem_union, sink_notMem_addSource, or_self]

/-- `X ↦ X ∪ {s}` preserves intersections. -/
theorem addSource_inter [DecidableEq V] (X Y : Finset V) :
    addSource (X ∩ Y) = addSource X ∩ addSource Y := by
  ext z
  rcases z with x | (_ | _)
  · simp only [Finset.mem_inter, inl_mem_addSource]
  · simp only [Finset.mem_inter, source_mem_addSource, and_self]
  · simp only [Finset.mem_inter, sink_notMem_addSource, and_self]

/-- A nonempty collection of subsets of a finite set that contains the intersection of any two of
its members has a least member. -/
theorem exists_least_member [Finite V] [DecidableEq V] {L : Set (Finset V)} (hne : L.Nonempty)
    (hL : InfClosed L) : ∃ m ∈ L, ∀ X ∈ L, m ⊆ X := by
  have := Fintype.ofFinite V
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image L Finset.card (Set.toFinite L) hne
  refine ⟨m, hm, fun X hX => ?_⟩
  have h1 : m ∩ X ∈ L := hL hm hX
  exact Finset.inter_eq_left.1 (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hmin _ h1))

/-- A nonempty collection of subsets of a finite set that contains the union of any two of its
members has a greatest member. -/
theorem exists_greatest_member [Finite V] [DecidableEq V] {L : Set (Finset V)} (hne : L.Nonempty)
    (hL : SupClosed L) : ∃ m ∈ L, ∀ X ∈ L, X ⊆ m := by
  have := Fintype.ofFinite V
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image L Finset.card (Set.toFinite L) hne
  refine ⟨m, hm, fun X hX => ?_⟩
  have h1 : m ∪ X ∈ L := hL hm hX
  exact Finset.union_eq_left.1
    (Finset.eq_of_subset_of_card_le Finset.subset_union_left (hmax _ h1)).symm

/-- **Theorem 3.7.7, (a) implies (d)** (Topkis, p. 151): the closure problem that represents a
nonempty sublattice `L`. There is an edge from `x` to `y ≠ x` if some member of `L` contains `x` and
each member that contains `x` contains `y`. The weight is `1` on the intersection of all members,
`-1` outside their union, and `0` elsewhere. -/
theorem sublattice_eq_maxClosures [Finite V] [DecidableEq V] {L : Set (Finset V)}
    (hne : L.Nonempty) (hL : IsSublattice L) :
    ∃ (A : V → V → Prop) (w : V → ℝ), L = maxClosures A w := by
  obtain ⟨m, hm, hmle⟩ := exists_least_member hne hL.infClosed
  obtain ⟨M, hM, hleM⟩ := exists_greatest_member hne hL.supClosed
  have hw : ∀ X : Finset V, closureWeight
      (fun x => (if x ∈ m then 1 else 0) - if x ∈ M then (0 : ℝ) else 1) X =
        ((X ∩ m).card : ℝ) - ((X \ M).card : ℝ) := fun X => by
    rw [closureWeight, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
    · have : ∀ x, (if x ∈ M then (0 : ℝ) else 1) = if x ∉ M then 1 else 0 := fun x => by
        by_cases h : x ∈ M <;> simp [h]
      simp only [this]
      rw [Finset.sum_boole, Finset.sdiff_eq_filter]
  have hle : ∀ X : Finset V, closureWeight
      (fun x => (if x ∈ m then 1 else 0) - if x ∈ M then (0 : ℝ) else 1) X ≤ m.card := fun X => by
    rw [hw]
    have h1 : ((X ∩ m).card : ℝ) ≤ m.card :=
      Nat.cast_le.2 (Finset.card_le_card Finset.inter_subset_right)
    have h2 : (0 : ℝ) ≤ (X \ M).card := Nat.cast_nonneg _
    linarith
  have heq : ∀ X ∈ L, closureWeight
      (fun x => (if x ∈ m then 1 else 0) - if x ∈ M then (0 : ℝ) else 1) X = m.card :=
    fun X hX => by
      rw [hw, Finset.inter_eq_right.2 (hmle X hX), Finset.sdiff_eq_empty_iff_subset.2 (hleM X hX)]
      simp
  have hcl : ∀ X ∈ L, IsClosure
      (fun x y => y ≠ x ∧ (∃ Z ∈ L, x ∈ Z) ∧ ∀ Z ∈ L, x ∈ Z → y ∈ Z) X :=
    fun X hX x hx y hxy => hxy.2.2 X hX hx
  refine ⟨fun x y => y ≠ x ∧ (∃ Z ∈ L, x ∈ Z) ∧ ∀ Z ∈ L, x ∈ Z → y ∈ Z,
    fun x => (if x ∈ m then 1 else 0) - if x ∈ M then (0 : ℝ) else 1, Set.ext fun X => ⟨?_, ?_⟩⟩
  · exact fun hX => ⟨hcl X hX, fun Y _ => (hle Y).trans (heq X hX).ge⟩
  · rintro ⟨hX, hmax⟩
    have h1 := hmax m (hcl m hm)
    rw [heq m hm, hw] at h1
    have h2 : ((X ∩ m).card : ℝ) ≤ m.card :=
      Nat.cast_le.2 (Finset.card_le_card Finset.inter_subset_right)
    have h3 : (0 : ℝ) ≤ (X \ M).card := Nat.cast_nonneg _
    have h4 : X \ M = ∅ := Finset.card_eq_zero.1 (Nat.cast_eq_zero.1 (le_antisymm (by linarith) h3))
    have hXM : X ⊆ M := Finset.sdiff_eq_empty_iff_subset.1 h4
    have hmX : m ⊆ X := by
      have h5 : m.card ≤ (X ∩ m).card := Nat.cast_le.1 (by linarith : (m.card : ℝ) ≤ _)
      exact Finset.inter_eq_right.1 (Finset.eq_of_subset_of_card_le Finset.inter_subset_right h5)
    have key : ∀ S : Finset V, S ⊆ X → ∃ Z ∈ L, S ⊆ Z ∧ Z ⊆ X := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact fun _ => ⟨m, hm, Finset.empty_subset _, hmX⟩
      | insert x S _ ih =>
        intro hS
        obtain ⟨Z, hZ, h5, h6⟩ := ih ((Finset.subset_insert x S).trans hS)
        have hxX := hS (Finset.mem_insert_self x S)
        obtain ⟨B, ⟨hB, hxB⟩, hBle⟩ := exists_least_member (L := {Z | Z ∈ L ∧ x ∈ Z})
          ⟨M, hM, hXM hxX⟩ fun Y hY Y' hY' =>
            ⟨hL.infClosed hY.1 hY'.1, Finset.mem_inter.2 ⟨hY.2, hY'.2⟩⟩
        refine ⟨Z ∪ B, hL.supClosed hZ hB, ?_, Finset.union_subset h6 fun y hy => ?_⟩
        · exact Finset.insert_subset (Finset.mem_union_right _ hxB)
            (h5.trans Finset.subset_union_left)
        · rcases eq_or_ne y x with rfl | hyx
          · exact hxX
          · exact hX x hxX y ⟨hyx, ⟨M, hM, hXM hxX⟩, fun Z' hZ' hxZ' => hBle Z' ⟨hZ', hxZ'⟩ hy⟩
    obtain ⟨Z, hZ, h5, h6⟩ := key X subset_rfl
    exact Finset.Subset.antisymm h5 h6 ▸ hZ

/-- **Theorem 3.7.7** (Monma and Topkis; Topkis, pp. 150-151): for a collection `L` of subsets of a
finite set, the following are equivalent.
(a) `L` is a nonempty sublattice of the power set.
(b) `L` is the set of maximizers of a supermodular function on the power set.
(c) `L` is the collection of all minimum cuts, with the source deleted from each, in a capacitated
network whose nodes are the elements of the set, a source and a sink.
(d) `L` is the collection of maximum closures of a network whose nodes are the elements of the set.
The book assumes that the set has at least two elements, which is not needed. -/
theorem theorem_3_7_7 [Fintype V] [DecidableEq V] (L : Set (Finset V)) :
    List.TFAE [L.Nonempty ∧ IsSublattice L,
      ∃ f : Finset V → ℝ, SupermodularOn f Set.univ ∧ L = argmaxOn f Set.univ,
      ∃ c : V ⊕ Bool → V ⊕ Bool → ℝ, (∀ x y, 0 ≤ c x y) ∧
        L = {X | addSource X ∈ minCuts c (Sum.inr false) (Sum.inr true)},
      ∃ (A : V → V → Prop) (w : V → ℝ), L = maxClosures A w] := by
  tfae_have 1 → 4 := fun h => sublattice_eq_maxClosures h.1 h.2
  tfae_have 4 → 3 := by
    rintro ⟨A, w, rfl⟩
    have hγ : ∑ x, |w x| < ∑ x, |w x| + 1 := lt_add_one _
    have hγ0 : (0 : ℝ) ≤ ∑ x, |w x| + 1 :=
      add_nonneg (Finset.sum_nonneg fun x _ => abs_nonneg (w x)) zero_le_one
    exact ⟨_, selectionNetwork_nonneg (r := w) (closureCost_nonneg A hγ0),
      Set.ext fun X => lemma_3_7_3_c A hγ X⟩
  tfae_have 3 → 2 := by
    rintro ⟨c, hc, rfl⟩
    refine ⟨fun X => -cutCapacity c (addSource X), fun X _ Y _ => ?_, Set.ext fun X => ?_⟩
    · have h := submodularOn_iff.1 (lemma_3_7_1_univ hc) (Set.mem_univ (addSource X))
        (Set.mem_univ (addSource Y))
      simp only [Finset.sup_eq_union, Finset.inf_eq_inter, addSource_union, addSource_inter] at h ⊢
      linarith
    · constructor
      · exact fun h => ⟨Set.mem_univ X, fun Y _ => neg_le_neg (h.2 _ (addSource_isCut Y))⟩
      · rintro ⟨-, h⟩
        refine ⟨addSource_isCut X, fun Z hZ => ?_⟩
        obtain ⟨Y, rfl⟩ := cut_eq_addSource hZ
        exact neg_le_neg_iff.1 (h Y (Set.mem_univ Y))
  tfae_have 2 → 1 := by
    rintro ⟨f, hf, rfl⟩
    refine ⟨?_, theorem_2_7_1_univ hf⟩
    obtain ⟨X, hX, h⟩ := Set.exists_max_image Set.univ f (Set.toFinite _) ⟨∅, Set.mem_univ _⟩
    exact ⟨X, hX, h⟩
  tfae_finish

/-- Maximizers on a sublattice (Topkis, pp. 143 and 150): nothing new arises if the supermodular
function in part (b) of Theorem 3.7.7 is maximized on a nonempty sublattice of the power set
instead of the whole power set. -/
theorem claim_3_7_maximizers_on_sublattice [Finite V] [DecidableEq V] (L : Set (Finset V)) :
    (∃ (S : Set (Finset V)) (f : Finset V → ℝ), S.Nonempty ∧ IsSublattice S ∧
      SupermodularOn f S ∧ L = argmaxOn f S) ↔ L.Nonempty ∧ IsSublattice L := by
  have := Fintype.ofFinite V
  constructor
  · rintro ⟨S, f, hne, hS, hf, rfl⟩
    refine ⟨?_, theorem_2_7_1 hS hf⟩
    obtain ⟨X, hX, h⟩ := Set.exists_max_image S f (Set.toFinite _) hne
    exact ⟨X, hX, h⟩
  · intro h
    obtain ⟨f, hf, hL⟩ := ((theorem_3_7_7 L).out 1 2).1 h
    exact ⟨Set.univ, f, ⟨∅, Set.mem_univ _⟩, ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩,
      hf, hL⟩

end Topkis.NetworksPlanning
