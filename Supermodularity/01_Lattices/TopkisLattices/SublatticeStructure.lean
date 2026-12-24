/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisLattices.Sublattices
import Mathlib.Data.Sym.Card

/-!
# The structure of sublattices of a finite direct product

Topkis, *Supermodularity and Complementarity*, Section 2.2.2, pp. 17-21: bivariate sets and their
generators, Lemma 2.2.4, bimonotone hulls and bimonotone sets, Lemma 2.2.5, Theorem 2.2.1.

The direct product of `X₁, …, Xₙ` is `∀ i, X i` over a finite index type `ι`, with
`n = Fintype.card ι`. A representation by `n(n-1)/2` or `n(n-1)` sets is a family indexed by
`Fin (n * (n - 1) / 2)` or `Fin (n * (n - 1))`; repetitions are allowed, as in the book, where the
sets of a family need not be distinct. The explicit forms `mem_iff_forall_pair` and
`mem_iff_forall_hull` say when a point belongs to a sublattice, and are the forms to use later.
-/

namespace Topkis.Lattices

/-! ### Bivariate sets -/

/-- The bivariate subset of a product with **`ij`-generator** `L` (Topkis, p. 18): the points whose
components `i` and `j` form a pair in `L`. -/
def bivariateSet {ι : Type*} {X : ι → Type*} (i j : ι) (L : Set (X i × X j)) : Set (∀ k, X k) :=
  {x | (x i, x j) ∈ L}

/-- A **bivariate** subset of a product (Topkis, p. 18): one with an `ij`-generator for some
distinct indices `i` and `j`. -/
def IsBivariateSet {ι : Type*} {X : ι → Type*} (S : Set (∀ k, X k)) : Prop :=
  ∃ i j, i ≠ j ∧ ∃ L : Set (X i × X j), S = bivariateSet i j L

/-- A bivariate set with a sublattice as generator is a sublattice (Topkis, p. 18). -/
theorem isSublattice_bivariateSet {ι : Type*} {X : ι → Type*} [∀ i, Lattice (X i)] {i j : ι}
    {L : Set (X i × X j)} (hL : IsSublattice L) : IsSublattice (bivariateSet i j L) :=
  ⟨fun _ hx _ hy => hL.supClosed hx hy, fun _ hx _ hy => hL.infClosed hx hy⟩

/-- Two distinct components of a point of a product of nonempty sets can be prescribed. -/
theorem exists_apply_eq_pair {ι : Type*} {X : ι → Type*} [∀ i, Nonempty (X i)] {i j : ι}
    (hij : i ≠ j) (a : X i) (b : X j) : ∃ x : ∀ k, X k, x i = a ∧ x j = b := by
  classical
  refine ⟨Function.update (Function.update (fun k => Classical.arbitrary (X k)) i a) j b, ?_, ?_⟩
  · rw [Function.update_of_ne hij, Function.update_self]
  · rw [Function.update_self]

/-- **Bivariate sublattices** (Topkis, p. 18): for nonempty lattices, a bivariate set is a
sublattice exactly when its generator is a sublattice. -/
theorem claim_2_2_bivariate_sublattice_iff {ι : Type*} {X : ι → Type*} [∀ i, Lattice (X i)]
    [∀ i, Nonempty (X i)] {i j : ι} (hij : i ≠ j) (L : Set (X i × X j)) :
    IsSublattice (bivariateSet i j L) ↔ IsSublattice L := by
  refine ⟨fun h => ?_, isSublattice_bivariateSet⟩
  rw [claim_2_2_isSublattice_iff]
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd
  obtain ⟨x, rfl, rfl⟩ := exists_apply_eq_pair hij a b
  obtain ⟨y, rfl, rfl⟩ := exists_apply_eq_pair hij c d
  exact ⟨h.supClosed (a := x) hab (b := y) hcd, h.infClosed (a := x) hab (b := y) hcd⟩

/-! ### Lemma 2.2.4 -/

/-- **The core of Lemma 2.2.4** (Topkis, p. 18): a point belongs to a sublattice of a finite
product as soon as, for each pair of indices, some element of the sublattice agrees with it at
those two indices. -/
theorem mem_of_forall_pair {ι : Type*} [Finite ι] [Nonempty ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {S : Set (∀ i, X i)} (hS : IsSublattice S) {x : ∀ i, X i}
    (h : ∀ i j, ∃ y ∈ S, y i = x i ∧ y j = x j) : x ∈ S := by
  classical
  have := Fintype.ofFinite ι
  choose y hyS hyi hyj using h
  have huniv : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  have hz : ∀ i, ∃ z ∈ S, z ≤ x ∧ z i = x i := by
    intro i
    have hle : Finset.univ.inf' huniv (y i) ≤ x := fun k =>
      (Finset.inf'_le (y i) (Finset.mem_univ k) k).trans_eq (hyj i k)
    refine ⟨Finset.univ.inf' huniv (y i), hS.infClosed.finsetInf'_mem huniv fun j _ => hyS i j, hle,
      (hle i).antisymm ?_⟩
    rw [Finset.inf'_apply]
    exact Finset.le_inf' _ _ fun j _ => (hyi i j).ge
  choose z hzS hzx hzi using hz
  have hx : x = Finset.univ.sup' huniv z := by
    refine le_antisymm (fun k => ?_) (Finset.sup'_le _ _ fun i _ => hzx i)
    exact (hzi k).symm.trans_le (Finset.le_sup' z (Finset.mem_univ k) k)
  rw [hx]
  exact hS.supClosed.finsetSup'_mem huniv fun i _ => hzS i

/-- **Lemma 2.2.4**, pointwise form (Topkis, p. 18): with at least two indices, a point belongs to
a sublattice exactly when its projection on each pair of distinct factors belongs to the projection
of the sublattice. -/
theorem mem_iff_forall_pair {ι : Type*} [Finite ι] [Nontrivial ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {S : Set (∀ i, X i)} (hS : IsSublattice S) (x : ∀ i, X i) :
    x ∈ S ↔ ∀ i j, i ≠ j → ∃ y ∈ S, y i = x i ∧ y j = x j := by
  refine ⟨fun hx i j _ => ⟨x, hx, rfl, rfl⟩, fun h => mem_of_forall_pair hS fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij
    obtain ⟨k, hk⟩ := exists_ne i
    obtain ⟨y, hy, hyi, -⟩ := h i k hk.symm
    exact ⟨y, hy, hyi, hyi⟩
  · exact h i j hij

/-- **Lemma 2.2.4**, with the sets of the proof (Topkis, p. 18): with at least two indices, a
sublattice is the intersection, over the pairs of distinct indices, of the bivariate sublattices
generated by its projections on two factors. -/
theorem lemma_2_2_4_projections {ι : Type*} [Finite ι] [Nontrivial ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {S : Set (∀ i, X i)} (hS : IsSublattice S) :
    S = ⋂ (i) (j) (_ : i ≠ j), bivariateSet i j ((fun x : ∀ i, X i => (x i, x j)) '' S) := by
  ext x
  rw [mem_iff_forall_pair hS]
  simp only [Set.mem_iInter]
  exact forall₃_congr fun i j _ =>
    ⟨fun ⟨y, hy, h1, h2⟩ => ⟨y, hy, Prod.ext h1 h2⟩,
      fun ⟨y, hy, h⟩ => ⟨y, hy, congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

/-- The number of unordered pairs of distinct indices is `n(n-1)/2`. -/
theorem card_unordered_pairs (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Fintype.card {s : Sym2 ι // ¬s.IsDiag} = Fintype.card ι * (Fintype.card ι - 1) / 2 := by
  rw [Sym2.card_subtype_not_diag, Nat.choose_two_right]

/-- The number of ordered pairs of distinct indices is `n(n-1)`. -/
theorem card_ordered_pairs (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Fintype.card {p : ι × ι // p.1 ≠ p.2} = Fintype.card ι * (Fintype.card ι - 1) := by
  have h := Finset.offDiag_card (Finset.univ : Finset ι)
  rw [Finset.card_univ] at h
  rw [Fintype.card_subtype, Nat.mul_sub_one, ← h]
  congr 1
  ext p
  simp

/-- The two members of a chosen ordering of an unordered pair of distinct indices are distinct. -/
theorem out_fst_ne_out_snd {ι : Type*} (s : {s : Sym2 ι // ¬s.IsDiag}) :
    s.1.out.1 ≠ s.1.out.2 := by
  intro h
  have h2 : s(s.1.out.1, s.1.out.2) = s.1 := Quot.out_eq _
  exact s.2 (h2 ▸ h)

/-- A symmetric relation holds for all pairs of distinct indices when it holds for one ordering of
each unordered pair. -/
theorem forall_unordered_pairs_iff {ι : Type*} {P : ι → ι → Prop} (hP : ∀ i j, P i j → P j i) :
    (∀ s : {s : Sym2 ι // ¬s.IsDiag}, P s.1.out.1 s.1.out.2) ↔ ∀ i j, i ≠ j → P i j := by
  constructor
  · intro h i j hij
    have h1 := h ⟨s(i, j), hij⟩
    have h2 : s((s(i, j)).out.1, (s(i, j)).out.2) = s(i, j) := Quot.out_eq _
    rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rwa [h3, h4] at h1
    · rw [h3, h4] at h1
      exact hP _ _ h1
  · intro h s
    exact h _ _ (out_fst_ne_out_snd s)

/-- **Lemma 2.2.4** (Topkis, p. 18): for lattices `X₁, …, Xₙ` with `n ≥ 2`, a set is a sublattice
of the direct product exactly when it is the intersection of `n(n-1)/2` bivariate sublattices. -/
theorem lemma_2_2_4 {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, Lattice (X i)]
    (hn : 2 ≤ Fintype.card ι) (S : Set (∀ i, X i)) :
    IsSublattice S ↔ ∃ B : Fin (Fintype.card ι * (Fintype.card ι - 1) / 2) → Set (∀ i, X i),
      (∀ k, IsBivariateSet (B k) ∧ IsSublattice (B k)) ∧ S = ⋂ k, B k := by
  classical
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 hn
  constructor
  · intro hS
    let e := Fintype.equivFinOfCardEq (card_unordered_pairs ι)
    let C : {s : Sym2 ι // ¬s.IsDiag} → Set (∀ i, X i) := fun s =>
      bivariateSet s.1.out.1 s.1.out.2
        ((fun x : ∀ i, X i => (x s.1.out.1, x s.1.out.2)) '' S)
    refine ⟨fun k => C (e.symm k), fun k => ⟨⟨_, _, ?_, _, rfl⟩,
      isSublattice_bivariateSet (isSublattice_image_pair hS _ _)⟩, ?_⟩
    · exact out_fst_ne_out_snd _
    · rw [e.symm.surjective.iInter_comp C]
      ext x
      rw [mem_iff_forall_pair hS, ← forall_unordered_pairs_iff
        fun i j ⟨y, hy, h1, h2⟩ => ⟨y, hy, h2, h1⟩, Set.mem_iInter]
      exact forall_congr' fun s =>
        ⟨fun ⟨y, hy, h1, h2⟩ => ⟨y, hy, Prod.ext h1 h2⟩,
          fun ⟨y, hy, h⟩ => ⟨y, hy, congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
  · rintro ⟨B, hB, rfl⟩
    exact lemma_2_2_2 fun k => (hB k).2

/-! ### Bimonotone hulls and bimonotone sets -/

/-- The first **bimonotone hull** `H₁(S)`, the union of the sets `[x₁, ∞) × (-∞, x₂]` over the
points `(x₁, x₂)` of `S` (Topkis, p. 18). -/
def bimonotoneHull₁ {X Y : Type*} [Preorder X] [Preorder Y] (S : Set (X × Y)) : Set (X × Y) :=
  ⋃ s ∈ S, Set.Ici s.1 ×ˢ Set.Iic s.2

/-- The second **bimonotone hull** `H₂(S)`, the union of the sets `(-∞, x₁] × [x₂, ∞)` over the
points `(x₁, x₂)` of `S` (Topkis, p. 19). -/
def bimonotoneHull₂ {X Y : Type*} [Preorder X] [Preorder Y] (S : Set (X × Y)) : Set (X × Y) :=
  ⋃ s ∈ S, Set.Iic s.1 ×ˢ Set.Ici s.2

/-- Membership in the first bimonotone hull. -/
theorem mem_bimonotoneHull₁ {X Y : Type*} [Preorder X] [Preorder Y] {S : Set (X × Y)} {z : X × Y} :
    z ∈ bimonotoneHull₁ S ↔ ∃ s ∈ S, s.1 ≤ z.1 ∧ z.2 ≤ s.2 := by
  simp only [bimonotoneHull₁, Set.mem_iUnion, Set.mem_prod, Set.mem_Ici, Set.mem_Iic, exists_prop]

/-- Membership in the second bimonotone hull. -/
theorem mem_bimonotoneHull₂ {X Y : Type*} [Preorder X] [Preorder Y] {S : Set (X × Y)} {z : X × Y} :
    z ∈ bimonotoneHull₂ S ↔ ∃ s ∈ S, z.1 ≤ s.1 ∧ s.2 ≤ z.2 := by
  simp only [bimonotoneHull₂, Set.mem_iUnion, Set.mem_prod, Set.mem_Ici, Set.mem_Iic, exists_prop]

/-- A set is contained in both of its bimonotone hulls. -/
theorem subset_bimonotoneHull {X Y : Type*} [Preorder X] [Preorder Y] (S : Set (X × Y)) :
    S ⊆ bimonotoneHull₁ S ∧ S ⊆ bimonotoneHull₂ S :=
  ⟨fun z hz => mem_bimonotoneHull₁.2 ⟨z, hz, le_rfl, le_rfl⟩,
    fun z hz => mem_bimonotoneHull₂.2 ⟨z, hz, le_rfl, le_rfl⟩⟩

/-- A **bimonotone** subset of a product of two partially ordered sets (Topkis, p. 20): either
`[x₁, ∞) × (-∞, x₂] ⊆ S` for each point of `S`, or `(-∞, x₁] × [x₂, ∞) ⊆ S` for each point
of `S`. -/
def IsBimonotone {X Y : Type*} [Preorder X] [Preorder Y] (S : Set (X × Y)) : Prop :=
  (∀ s ∈ S, Set.Ici s.1 ×ˢ Set.Iic s.2 ⊆ S) ∨ ∀ s ∈ S, Set.Iic s.1 ×ˢ Set.Ici s.2 ⊆ S

/-- **Bimonotone sets and hulls** (Topkis, p. 20): a set is bimonotone exactly when it equals one of
its bimonotone hulls. -/
theorem claim_2_2_bimonotone_iff_hull {X Y : Type*} [Preorder X] [Preorder Y] (S : Set (X × Y)) :
    IsBimonotone S ↔ S = bimonotoneHull₁ S ∨ S = bimonotoneHull₂ S := by
  refine or_congr ⟨fun h => ?_, fun h s hs => ?_⟩ ⟨fun h => ?_, fun h s hs => ?_⟩
  · exact (subset_bimonotoneHull S).1.antisymm (Set.iUnion₂_subset h)
  · conv_rhs => rw [h]
    exact Set.subset_biUnion_of_mem (u := fun s : X × Y => Set.Ici s.1 ×ˢ Set.Iic s.2) hs
  · exact (subset_bimonotoneHull S).2.antisymm (Set.iUnion₂_subset h)
  · conv_rhs => rw [h]
    exact Set.subset_biUnion_of_mem (u := fun s : X × Y => Set.Iic s.1 ×ˢ Set.Ici s.2) hs

/-- **Hulls are bimonotone** (Topkis, p. 20). -/
theorem claim_2_2_hull_bimonotone {X Y : Type*} [Preorder X] [Preorder Y] (S : Set (X × Y)) :
    IsBimonotone (bimonotoneHull₁ S) ∧ IsBimonotone (bimonotoneHull₂ S) := by
  refine ⟨Or.inl fun s hs z hz => ?_, Or.inr fun s hs z hz => ?_⟩
  · obtain ⟨t, ht, h1, h2⟩ := mem_bimonotoneHull₁.1 hs
    exact mem_bimonotoneHull₁.2 ⟨t, ht, h1.trans hz.1, le_trans hz.2 h2⟩
  · obtain ⟨t, ht, h1, h2⟩ := mem_bimonotoneHull₂.1 hs
    exact mem_bimonotoneHull₂.2 ⟨t, ht, le_trans hz.1 h1, h2.trans hz.2⟩

/-- **Hulls are smallest** (Topkis, p. 20): a bimonotone set that contains `S` contains at least one
of the two bimonotone hulls of `S`. -/
theorem claim_2_2_hull_minimal {X Y : Type*} [Preorder X] [Preorder Y] {S T : Set (X × Y)}
    (hT : IsBimonotone T) (hST : S ⊆ T) : bimonotoneHull₁ S ⊆ T ∨ bimonotoneHull₂ S ⊆ T :=
  hT.imp (fun h => Set.iUnion₂_subset fun s hs => h s (hST hs))
    fun h => Set.iUnion₂_subset fun s hs => h s (hST hs)

/-- **Bimonotone sets in chains** (Topkis, p. 20): every bimonotone subset of a product of two
chains is a sublattice. -/
theorem claim_2_2_bimonotone_chains {X Y : Type*} [LinearOrder X] [LinearOrder Y] {S : Set (X × Y)}
    (hS : IsBimonotone S) : IsSublattice S := by
  rw [claim_2_2_isSublattice_iff]
  rintro ⟨a, b⟩ hx ⟨c, d⟩ hy
  rw [Prod.mk_sup_mk, Prod.mk_inf_mk]
  rcases hS with h | h
  · refine ⟨?_, ?_⟩
    · rcases le_total b d with hbd | hbd
      · exact h _ hy ⟨le_sup_right, (sup_eq_right.2 hbd).le⟩
      · exact h _ hx ⟨le_sup_left, (sup_eq_left.2 hbd).le⟩
    · rcases le_total a c with hac | hac
      · exact h _ hx ⟨(inf_eq_left.2 hac).ge, inf_le_left⟩
      · exact h _ hy ⟨(inf_eq_right.2 hac).ge, inf_le_right⟩
  · refine ⟨?_, ?_⟩
    · rcases le_total a c with hac | hac
      · exact h _ hy ⟨(sup_eq_right.2 hac).le, le_sup_right⟩
      · exact h _ hx ⟨(sup_eq_left.2 hac).le, le_sup_left⟩
    · rcases le_total b d with hbd | hbd
      · exact h _ hx ⟨inf_le_left, (inf_eq_left.2 hbd).ge⟩
      · exact h _ hy ⟨inf_le_right, (inf_eq_right.2 hbd).ge⟩

/-- **Hulls in chains** (Topkis, p. 20): in a product of two chains the bimonotone hulls of any set
are sublattices. -/
theorem claim_2_2_hull_chains {X Y : Type*} [LinearOrder X] [LinearOrder Y] (S : Set (X × Y)) :
    IsSublattice (bimonotoneHull₁ S) ∧ IsSublattice (bimonotoneHull₂ S) :=
  ⟨claim_2_2_bimonotone_chains (claim_2_2_hull_bimonotone S).1,
    claim_2_2_bimonotone_chains (claim_2_2_hull_bimonotone S).2⟩

/-- **A hull that is not a sublattice** (Topkis, pp. 19-20): with `X₁ = X₂ = ℝ²` and
`S = {(0,1,0,1), (1,0,1,0)}`, both points are in both bimonotone hulls, their join `(1,1,1,1)` and
their meet `(0,0,0,0)` are in neither. Hence the hulls, which are bimonotone sets, are not
sublattices. -/
theorem claim_2_2_hull_not_sublattice :
    let p : (ℝ × ℝ) × (ℝ × ℝ) := ((0, 1), (0, 1))
    let q : (ℝ × ℝ) × (ℝ × ℝ) := ((1, 0), (1, 0))
    let S : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p, q}
    (p ⊔ q = ((1, 1), (1, 1)) ∧ p ⊓ q = ((0, 0), (0, 0))) ∧
    (p ⊔ q ∉ bimonotoneHull₁ S ∧ p ⊓ q ∉ bimonotoneHull₁ S) ∧
    (p ⊔ q ∉ bimonotoneHull₂ S ∧ p ⊓ q ∉ bimonotoneHull₂ S) ∧
    (IsBimonotone (bimonotoneHull₁ S) ∧ ¬IsSublattice (bimonotoneHull₁ S)) ∧
    IsBimonotone (bimonotoneHull₂ S) ∧ ¬IsSublattice (bimonotoneHull₂ S) := by
  intro p q S
  have hsup : p ⊔ q = ((1, 1), (1, 1)) := by
    simp only [p, q, Prod.mk_sup_mk]; norm_num
  have hinf : p ⊓ q = ((0, 0), (0, 0)) := by
    simp only [p, q, Prod.mk_inf_mk]; norm_num
  have h1 : p ⊔ q ∉ bimonotoneHull₁ S := by
    rw [hsup, mem_bimonotoneHull₁]
    rintro ⟨_, rfl | rfl, h1, h2⟩ <;> norm_num [p, q, Prod.mk_le_mk] at h1 h2
  have h2 : p ⊓ q ∉ bimonotoneHull₁ S := by
    rw [hinf, mem_bimonotoneHull₁]
    rintro ⟨_, rfl | rfl, h1, h2⟩ <;> norm_num [p, q, Prod.mk_le_mk] at h1
  have h3 : p ⊔ q ∉ bimonotoneHull₂ S := by
    rw [hsup, mem_bimonotoneHull₂]
    rintro ⟨_, rfl | rfl, h1, h2⟩ <;> norm_num [p, q, Prod.mk_le_mk] at h1
  have h4 : p ⊓ q ∉ bimonotoneHull₂ S := by
    rw [hinf, mem_bimonotoneHull₂]
    rintro ⟨_, rfl | rfl, h1, h2⟩ <;> norm_num [p, q, Prod.mk_le_mk] at h1 h2
  have hs := subset_bimonotoneHull S
  have hp : p ∈ S := Or.inl rfl
  have hq : q ∈ S := Or.inr rfl
  exact ⟨⟨hsup, hinf⟩, ⟨h1, h2⟩, ⟨h3, h4⟩,
    ⟨(claim_2_2_hull_bimonotone S).1, fun h => h1 (h.supClosed (hs.1 hp) (hs.1 hq))⟩,
    (claim_2_2_hull_bimonotone S).2, fun h => h3 (h.supClosed (hs.2 hp) (hs.2 hq))⟩

/-! ### Lemma 2.2.5 -/

/-- **Lemma 2.2.5(a)** (Topkis, p. 19): the bimonotone hulls of a sublattice of a product of two
lattices are sublattices. -/
theorem lemma_2_2_5_a {X Y : Type*} [Lattice X] [Lattice Y] {S : Set (X × Y)}
    (hS : IsSublattice S) :
    IsSublattice (bimonotoneHull₁ S) ∧ IsSublattice (bimonotoneHull₂ S) := by
  simp only [claim_2_2_isSublattice_iff, mem_bimonotoneHull₁, mem_bimonotoneHull₂]
  constructor
  · rintro x ⟨s, hs, h1, h2⟩ y ⟨t, ht, h3, h4⟩
    exact ⟨⟨s ⊔ t, hS.supClosed hs ht, sup_le_sup h1 h3, sup_le_sup h2 h4⟩,
      ⟨s ⊓ t, hS.infClosed hs ht, inf_le_inf h1 h3, inf_le_inf h2 h4⟩⟩
  · rintro x ⟨s, hs, h1, h2⟩ y ⟨t, ht, h3, h4⟩
    exact ⟨⟨s ⊔ t, hS.supClosed hs ht, sup_le_sup h1 h3, sup_le_sup h2 h4⟩,
      ⟨s ⊓ t, hS.infClosed hs ht, inf_le_inf h1 h3, inf_le_inf h2 h4⟩⟩

/-- **Lemma 2.2.5(b)** (Topkis, p. 19): a section of a sublattice `S` of `X₁ × X₂` contains each
element of the projection of `S` on `X₁` that lies between two elements of the section. -/
theorem lemma_2_2_5_b {X Y : Type*} [Lattice X] [Lattice Y] {S : Set (X × Y)}
    (hS : IsSublattice S) {y : Y} {a b : X} (ha : a ∈ sectionAt S y) (hb : b ∈ sectionAt S y) :
    Set.Icc a b ∩ Prod.fst '' S ⊆ sectionAt S y := by
  rintro _ ⟨⟨haz, hzb⟩, ⟨z, w⟩, hzw, rfl⟩
  have h := hS.infClosed hb (hS.supClosed ha hzw)
  rwa [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 haz, inf_eq_right.2 hzb,
    inf_eq_left.2 le_sup_left] at h

/-- **Lemma 2.2.5(b)**, second part (Topkis, p. 19): if the infimum `a` and the supremum `b` of the
section exist in `X₁` and are in the section, then the section is the part of the projection of `S`
in the closed interval `[a, b]`. -/
theorem lemma_2_2_5_b_interval {X Y : Type*} [Lattice X] [Lattice Y] {S : Set (X × Y)}
    (hS : IsSublattice S) {y : Y} {a b : X} (ha : IsGLB (sectionAt S y) a)
    (ha' : a ∈ sectionAt S y) (hb : IsLUB (sectionAt S y) b) (hb' : b ∈ sectionAt S y) :
    sectionAt S y = Set.Icc a b ∩ Prod.fst '' S :=
  Set.Subset.antisymm (fun x hx => ⟨⟨ha.1 hx, hb.1 hx⟩, (x, y), hx, rfl⟩) (lemma_2_2_5_b hS ha' hb')

/-- **Lemma 2.2.5(c)** (Topkis, p. 19): a sublattice of a product of two lattices is the
intersection of its two bimonotone hulls and the direct product of its two projections. -/
theorem lemma_2_2_5_c {X Y : Type*} [Lattice X] [Lattice Y] {S : Set (X × Y)}
    (hS : IsSublattice S) :
    S = bimonotoneHull₁ S ∩ bimonotoneHull₂ S ∩ (Prod.fst '' S) ×ˢ (Prod.snd '' S) := by
  refine Set.Subset.antisymm (fun z hz => ⟨⟨(subset_bimonotoneHull S).1 hz,
    (subset_bimonotoneHull S).2 hz⟩, ⟨z, hz, rfl⟩, ⟨z, hz, rfl⟩⟩) ?_
  rintro z ⟨⟨h1, h2⟩, ⟨u, hu, huz⟩, v, hv, hvz⟩
  obtain ⟨s, hs, hs1, hs2⟩ := mem_bimonotoneHull₁.1 h1
  obtain ⟨t, ht, ht1, ht2⟩ := mem_bimonotoneHull₂.1 h2
  have hz : z = (u ⊔ s) ⊓ (v ⊔ t) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_inf, Prod.fst_sup, Prod.fst_sup, huz, sup_eq_left.2 hs1,
        inf_eq_left.2 (ht1.trans le_sup_right)]
    · rw [Prod.snd_inf, Prod.snd_sup, Prod.snd_sup, hvz, sup_eq_left.2 ht2,
        inf_eq_right.2 (hs2.trans le_sup_right)]
  rw [hz]
  exact hS.infClosed (hS.supClosed hu hs) (hS.supClosed hv ht)

/-! ### Bimonotone subsets of a finite product and Theorem 2.2.1 -/

/-- A **bimonotone** subset of a product (Topkis, p. 20): a bivariate set whose generator is
bimonotone. -/
def IsBimonotoneSet {ι : Type*} {X : ι → Type*} [∀ i, Preorder (X i)] (S : Set (∀ i, X i)) : Prop :=
  ∃ i j, i ≠ j ∧ ∃ L : Set (X i × X j), IsBimonotone L ∧ S = bivariateSet i j L

/-- **Bimonotone sets, pointwise**: `S` is bimonotone exactly when, for some distinct `i` and `j`,
it contains with `x` each `y` that is no smaller at `i` and no larger at `j`. -/
theorem isBimonotoneSet_iff {ι : Type*} {X : ι → Type*} [∀ i, Preorder (X i)]
    (S : Set (∀ i, X i)) :
    IsBimonotoneSet S ↔ ∃ i j, i ≠ j ∧ ∀ x ∈ S, ∀ y : ∀ i, X i, x i ≤ y i → y j ≤ x j → y ∈ S := by
  classical
  constructor
  · rintro ⟨i, j, hij, L, hL | hL, rfl⟩
    · exact ⟨i, j, hij, fun x hx y h1 h2 => hL _ hx ⟨h1, h2⟩⟩
    · exact ⟨j, i, hij.symm, fun x hx y h1 h2 => hL _ hx ⟨h2, h1⟩⟩
  · rintro ⟨i, j, hij, h⟩
    refine ⟨i, j, hij, (fun x : ∀ i, X i => (x i, x j)) '' S, Or.inl ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ ⟨a, b⟩ ⟨ha, hb⟩
      refine ⟨Function.update (Function.update x i a) j b, h x hx _ ?_ ?_, ?_⟩
      · rw [Function.update_of_ne hij, Function.update_self]
        exact ha
      · rw [Function.update_self]
        exact hb
      · simp only [Function.update_of_ne hij, Function.update_self]
    · refine Set.Subset.antisymm (fun x hx => ⟨x, hx, rfl⟩) ?_
      rintro y ⟨x, hx, hxy⟩
      exact h x hx y (congrArg Prod.fst hxy).le (congrArg Prod.snd hxy).ge

/-- **Bimonotone subsets of a product of chains** (Topkis, pp. 20, 24) are sublattices. -/
theorem IsBimonotoneSet.isSublattice {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {S : Set (∀ i, X i)} (hS : IsBimonotoneSet S) : IsSublattice S := by
  obtain ⟨i, j, -, L, hL, rfl⟩ := hS
  exact isSublattice_bivariateSet (claim_2_2_bimonotone_chains hL)

/-- **Theorem 2.2.1**, pointwise form (Topkis, pp. 20-21): a point belongs to a sublattice of a
finite product exactly when each of its components belongs to the projection on that factor and,
for each ordered pair of distinct indices `i`, `j`, some element of the sublattice is no larger at
`i` and no smaller at `j`. -/
theorem mem_iff_forall_hull {ι : Type*} [Finite ι] [Nonempty ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {S : Set (∀ i, X i)} (hS : IsSublattice S) (x : ∀ i, X i) :
    x ∈ S ↔ (∀ i j, i ≠ j → ∃ y ∈ S, y i ≤ x i ∧ x j ≤ y j) ∧ ∀ i, ∃ y ∈ S, y i = x i := by
  refine ⟨fun hx => ⟨fun i j _ => ⟨x, hx, le_rfl, le_rfl⟩, fun i => ⟨x, hx, rfl⟩⟩, ?_⟩
  rintro ⟨h1, h2⟩
  refine mem_of_forall_pair hS fun i j => ?_
  obtain ⟨u, hu, hui⟩ := h2 i
  by_cases hij : i = j
  · subst hij
    exact ⟨u, hu, hui, hui⟩
  obtain ⟨v, hv, hvj⟩ := h2 j
  obtain ⟨s, hs, hs1, hs2⟩ := h1 i j hij
  obtain ⟨t, ht, ht1, ht2⟩ := h1 j i (Ne.symm hij)
  refine ⟨(u ⊔ s) ⊓ (v ⊔ t), hS.infClosed (hS.supClosed hu hs) (hS.supClosed hv ht), ?_, ?_⟩
  · rw [Pi.inf_apply, Pi.sup_apply, Pi.sup_apply, hui, sup_eq_left.2 hs1,
      inf_eq_left.2 (ht2.trans le_sup_right)]
  · rw [Pi.inf_apply, Pi.sup_apply, Pi.sup_apply, hvj, sup_eq_left.2 ht1,
      inf_eq_right.2 (hs2.trans le_sup_right)]

/-- The bimonotone set of **Theorem 2.2.1** that belongs to the ordered pair `i`, `j`: the points
that lie, in the factors `i` and `j`, in the first bimonotone hull of the projection of `S`. -/
def pairHull {ι : Type*} {X : ι → Type*} [∀ i, Preorder (X i)] (S : Set (∀ i, X i)) (i j : ι) :
    Set (∀ i, X i) :=
  bivariateSet i j (bimonotoneHull₁ ((fun x : ∀ i, X i => (x i, x j)) '' S))

/-- Membership in `pairHull`. -/
theorem mem_pairHull {ι : Type*} {X : ι → Type*} [∀ i, Preorder (X i)] {S : Set (∀ i, X i)}
    {i j : ι} {x : ∀ i, X i} : x ∈ pairHull S i j ↔ ∃ y ∈ S, y i ≤ x i ∧ x j ≤ y j := by
  rw [pairHull, bivariateSet, Set.mem_ofPred_eq, mem_bimonotoneHull₁, Set.exists_mem_image]

/-- For distinct indices `pairHull` is a bimonotone set, and it is a sublattice when `S` is. -/
theorem pairHull_spec {ι : Type*} {X : ι → Type*} [∀ i, Lattice (X i)] {S : Set (∀ i, X i)}
    (hS : IsSublattice S) {i j : ι} (hij : i ≠ j) :
    IsBimonotoneSet (pairHull S i j) ∧ IsSublattice (pairHull S i j) :=
  ⟨⟨i, j, hij, _, (claim_2_2_hull_bimonotone _).1, rfl⟩,
    isSublattice_bivariateSet (lemma_2_2_5_a (isSublattice_image_pair hS i j)).1⟩

/-- **Theorem 2.2.1**, with the sets of the proof (Topkis, pp. 20-21): a sublattice is the
intersection of the bimonotone sublattices of all ordered pairs of distinct indices together with
the direct product of its projections. -/
theorem theorem_2_2_1_hulls {ι : Type*} [Finite ι] [Nonempty ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {S : Set (∀ i, X i)} (hS : IsSublattice S) :
    S = (⋂ (i) (j) (_ : i ≠ j), pairHull S i j) ∩
      Set.univ.pi fun i => (fun x : ∀ i, X i => x i) '' S := by
  ext x
  rw [mem_iff_forall_hull hS]
  simp only [Set.mem_inter_iff, Set.mem_iInter, mem_pairHull, Set.mem_pi, Set.mem_univ,
    forall_true_left, Set.mem_image]

/-- **Theorem 2.2.1** (Topkis, pp. 20-21): for lattices `X₁, …, Xₙ` with `n ≥ 1`, a set `S` is a
sublattice of the direct product exactly when it is the intersection of `n(n-1)` bimonotone
sublattices together with the direct product of the projections of `S`, where each projection is a
sublattice. -/
theorem theorem_2_2_1 {ι : Type*} [Fintype ι] [Nonempty ι] {X : ι → Type*} [∀ i, Lattice (X i)]
    (S : Set (∀ i, X i)) :
    IsSublattice S ↔ ∃ B : Fin (Fintype.card ι * (Fintype.card ι - 1)) → Set (∀ i, X i),
      (∀ k, IsBimonotoneSet (B k) ∧ IsSublattice (B k)) ∧
      (∀ i, IsSublattice ((fun x : ∀ i, X i => x i) '' S)) ∧
      S = (⋂ k, B k) ∩ Set.univ.pi fun i => (fun x : ∀ i, X i => x i) '' S := by
  classical
  constructor
  · intro hS
    let e := Fintype.equivFinOfCardEq (card_ordered_pairs ι)
    let C : {p : ι × ι // p.1 ≠ p.2} → Set (∀ i, X i) := fun p => pairHull S p.1.1 p.1.2
    refine ⟨fun k => C (e.symm k), fun k => pairHull_spec hS (e.symm k).2,
      isSublattice_image_eval hS, ?_⟩
    rw [e.symm.surjective.iInter_comp C]
    conv_lhs => rw [theorem_2_2_1_hulls hS]
    congr 1
    ext x
    simp only [Set.mem_iInter, C, Subtype.forall, Prod.forall]
  · rintro ⟨B, hB, hP, hS⟩
    rw [hS]
    exact (lemma_2_2_2 fun k => (hB k).2).inter (example_2_2_5_d hP)

/-- **Theorem 2.2.1 for chains** (Topkis, pp. 20-21): for chains the bimonotone sets and the
projections are sublattices without further conditions, so `S` is a sublattice exactly when it is
the intersection of `n(n-1)` bimonotone sets and a direct product of subsets of the factors. -/
theorem theorem_2_2_1_chains {ι : Type*} [Fintype ι] [Nonempty ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] (S : Set (∀ i, X i)) :
    IsSublattice S ↔ ∃ B : Fin (Fintype.card ι * (Fintype.card ι - 1)) → Set (∀ i, X i),
      (∀ k, IsBimonotoneSet (B k)) ∧ ∃ P : ∀ i, Set (X i), S = (⋂ k, B k) ∩ Set.univ.pi P := by
  constructor
  · intro hS
    obtain ⟨B, hB, -, h⟩ := (theorem_2_2_1 S).1 hS
    exact ⟨B, fun k => (hB k).1, _, h⟩
  · rintro ⟨B, hB, P, rfl⟩
    exact (lemma_2_2_2 fun k => (hB k).isSublattice).inter
      (example_2_2_5_d fun i => example_2_2_5_b (P i))

end Topkis.Lattices
