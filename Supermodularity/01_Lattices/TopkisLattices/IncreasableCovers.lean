/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisLattices.Orders
import TopkisLattices.SublatticeStructure
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Increasable sets of indices and increasable covers

Topkis, *Supermodularity and Complementarity*, pp. 26-28: the sets of indices whose components can
strictly increase within a sublattice of a product of chains, the claims and examples about them,
and Theorem 2.2.3.

The product is `∀ i, X i` with each `X i` a linear order, and a set of indices is a `Set ι`.
`CorrespondsTo S x I y` says that `y` corresponds to the increasable set of indices `I` for `x`
in `S`. `exists_increasableCover_subset`, which the proof of Theorem 2.2.3(c) uses without comment,
finds an increasable cover inside any nonempty increasable set when there are finitely many indices.
-/

namespace Topkis.Lattices

/-! ### Definitions -/

/-- `y` **corresponds to** the set of indices `I` for `x` in `S` (Topkis, p. 27): `y` is in `S`,
`x ≤ y`, and the components at which `y` is strictly larger are those in `I`. -/
def CorrespondsTo {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)] (S : Set (∀ i, X i))
    (x : ∀ i, X i) (I : Set ι) (y : ∀ i, X i) : Prop :=
  y ∈ S ∧ x ≤ y ∧ ∀ i, x i < y i ↔ i ∈ I

/-- `I` is an **increasable set of indices** for `x` in `S` (Topkis, p. 27). -/
def IsIncreasable {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)] (S : Set (∀ i, X i))
    (x : ∀ i, X i) (I : Set ι) : Prop :=
  ∃ y, CorrespondsTo S x I y

/-- `I` is an **increasable cover** for `x` in `S` (Topkis, p. 27): a nonempty increasable set of
indices for which no nonempty proper subset is increasable. -/
def IsIncreasableCover {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)] (S : Set (∀ i, X i))
    (x : ∀ i, X i) (I : Set ι) : Prop :=
  I.Nonempty ∧ IsIncreasable S x I ∧ ¬∃ J, IsIncreasable S x J ∧ ∅ ⊂ J ∧ J ⊂ I

/-- An increasable cover equals each nonempty increasable set that it contains. -/
theorem IsIncreasableCover.eq_of_subset {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {S : Set (∀ i, X i)} {x : ∀ i, X i} {I J : Set ι} (hI : IsIncreasableCover S x I)
    (hJ : IsIncreasable S x J) (hne : J.Nonempty) (hJI : J ⊆ I) : J = I := by
  by_contra h
  exact hI.2.2 ⟨J, hJ, Set.empty_ssubset.2 hne, hJI.ssubset_of_ne h⟩

/-- A point that corresponds to `I` agrees with `x` off `I`. -/
theorem CorrespondsTo.apply_eq {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {S : Set (∀ i, X i)} {x y : ∀ i, X i} {I : Set ι} (h : CorrespondsTo S x I y) {i : ι}
    (hi : i ∉ I) : y i = x i :=
  ((h.2.1 i).eq_or_lt.resolve_right fun h' => hi ((h.2.2 i).1 h')).symm

/-- Each point `y ≥ x` of `S` corresponds to the set of indices at which it is strictly larger. -/
theorem correspondsTo_setOf_lt {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {S : Set (∀ i, X i)} {x y : ∀ i, X i} (hy : y ∈ S) (hxy : x ≤ y) :
    CorrespondsTo S x {i | x i < y i} y :=
  ⟨hy, hxy, fun _ => Iff.rfl⟩

/-- The empty set is increasable for each point of `S`. -/
theorem isIncreasable_empty {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {S : Set (∀ i, X i)} {x : ∀ i, X i} (hx : x ∈ S) : IsIncreasable S x ∅ :=
  ⟨x, hx, le_rfl, fun i => iff_of_false (lt_irrefl _) (Set.notMem_empty i)⟩

/-- **Increasable covers as covers** (Topkis, p. 27): for `x` in `S`, an increasable cover is a set
that covers the empty set in the collection of all increasable sets, ordered by inclusion. -/
theorem claim_2_2_increasableCover_iff_covBy {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {S : Set (∀ i, X i)} {x : ∀ i, X i} (hx : x ∈ S) {I : Set ι} (hI : IsIncreasable S x I) :
    IsIncreasableCover S x I ↔
      (⟨∅, isIncreasable_empty hx⟩ : {J // IsIncreasable S x J}) ⋖ ⟨I, hI⟩ := by
  rw [claim_2_2_covers_iff]
  constructor
  · rintro ⟨hne, -, h⟩
    exact ⟨Set.empty_ssubset.2 hne, fun ⟨J, h1, h2⟩ => h ⟨J.1, J.2, h1, h2⟩⟩
  · rintro ⟨hne, h⟩
    exact ⟨Set.empty_ssubset.1 hne, hI, fun ⟨J, hJ, h1, h2⟩ => h ⟨⟨J, hJ⟩, h1, h2⟩⟩

/-- **The collection of increasable sets** (Topkis, p. 27): for a sublattice `S` of a product of
chains it is closed under union and intersection, so it is a sublattice of the power set of the
indices. -/
theorem claim_2_2_increasable_sublattice {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {S : Set (∀ i, X i)} (hS : IsSublattice S) (x : ∀ i, X i) :
    IsSublattice {I | IsIncreasable S x I} := by
  constructor
  · rintro I ⟨y, hy, hxy, hI⟩ J ⟨z, hz, hxz, hJ⟩
    refine ⟨y ⊔ z, hS.supClosed hy hz, le_sup_of_le_left hxy, fun i => ?_⟩
    rw [Pi.sup_apply, lt_sup_iff, hI, hJ]
    exact Iff.rfl
  · rintro I ⟨y, hy, hxy, hI⟩ J ⟨z, hz, hxz, hJ⟩
    refine ⟨y ⊓ z, hS.infClosed hy hz, le_inf hxy hxz, fun i => ?_⟩
    rw [Pi.inf_apply, lt_inf_iff, hI, hJ]
    exact Iff.rfl

/-- With finitely many indices, each nonempty increasable set contains an increasable cover. -/
theorem exists_increasableCover_subset {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {S : Set (∀ i, X i)} {x : ∀ i, X i} {J : Set ι}
    (hJ : IsIncreasable S x J) (hne : J.Nonempty) : ∃ I ⊆ J, IsIncreasableCover S x I := by
  obtain ⟨I, hIJ, hI⟩ := (Set.toFinite {I : Set ι | IsIncreasable S x I ∧ I.Nonempty})
    |>.exists_le_minimal ⟨hJ, hne⟩
  exact ⟨I, hIJ, hI.prop.2, hI.prop.1, fun ⟨K, hK, h1, h2⟩ =>
    h2.not_subset (hI.2 ⟨hK, Set.empty_ssubset.1 h1⟩ h2.subset)⟩

/-- If a single index is increasable, each increasable cover that contains it is that singleton. -/
theorem IsIncreasableCover.eq_singleton {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {S : Set (∀ i, X i)} {x : ∀ i, X i} {I : Set ι} (hI : IsIncreasableCover S x I) {k : ι}
    (hk : IsIncreasable S x {k}) (hkI : k ∈ I) : I = {k} :=
  (hI.eq_of_subset hk (Set.singleton_nonempty k) (Set.singleton_subset_iff.2 hkI)).symm

/-- An increasable singleton is an increasable cover. -/
theorem isIncreasableCover_singleton {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {S : Set (∀ i, X i)} {x : ∀ i, X i} {k : ι} (hk : IsIncreasable S x {k}) :
    IsIncreasableCover S x {k} :=
  ⟨Set.singleton_nonempty k, hk, fun ⟨_, _, h1, h2⟩ =>
    h1.ne' (Set.ssubset_singleton_iff.1 h2)⟩

/-- A single index is increasable when the change of that component alone stays in the set. -/
theorem isIncreasable_singleton {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {S : Set (∀ i, X i)} {x : ∀ i, X i} {k : ι} {a : X k} (ha : x k < a)
    (hS : Function.update x k a ∈ S) : IsIncreasable S x {k} := by
  refine ⟨_, hS, le_update_self_iff.2 ha.le, fun i => ?_⟩
  by_cases hi : i = k
  · subst hi
    simp [ha]
  · simp [hi]

/-! ### Theorem 2.2.3 -/

/-- **Theorem 2.2.3(a)** (Topkis, p. 27): distinct increasable covers for a point in a sublattice
of a product of chains are disjoint. -/
theorem theorem_2_2_3_a {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)] {S : Set (∀ i, X i)}
    (hS : IsSublattice S) {x : ∀ i, X i} {I J : Set ι} (hI : IsIncreasableCover S x I)
    (hJ : IsIncreasableCover S x J) (hIJ : I ≠ J) : Disjoint I J := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra h
  have hne : (I ∩ J).Nonempty := Set.nonempty_iff_ne_empty.2 h
  have hinc : IsIncreasable S x (I ∩ J) :=
    (claim_2_2_increasable_sublattice hS x).infClosed hI.2.1 hJ.2.1
  exact hIJ ((hI.eq_of_subset hinc hne Set.inter_subset_left).symm.trans
    (hJ.eq_of_subset hinc hne Set.inter_subset_right))

/-- **Theorem 2.2.3(b)** (Topkis, p. 27): if `x` and `y` in a sublattice `S` of a product of chains
correspond to distinct increasable covers for `x ⊓ y` in `S`, then the only elements of `S` whose
components are all taken from `x` or `y` are `x`, `y`, `x ⊔ y` and `x ⊓ y`. -/
theorem theorem_2_2_3_b {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)] {S : Set (∀ i, X i)}
    (hS : IsSublattice S) {x y : ∀ i, X i} {I J : Set ι} (hI : IsIncreasableCover S (x ⊓ y) I)
    (hJ : IsIncreasableCover S (x ⊓ y) J) (hIJ : I ≠ J) (hx : CorrespondsTo S (x ⊓ y) I x)
    (hy : CorrespondsTo S (x ⊓ y) J y) :
    S ∩ Set.univ.pi (fun i => {x i, y i}) = {x, y, x ⊔ y, x ⊓ y} := by
  have hdisj := theorem_2_2_3_a hS hI hJ hIJ
  refine Set.Subset.antisymm ?_ ?_
  · rintro z ⟨hz, hzbox⟩
    have hzi : ∀ i, z i = x i ∨ z i = y i := fun i => hzbox i (Set.mem_univ i)
    have hmz : x ⊓ y ≤ z := fun i => by
      rcases hzi i with h | h <;> rw [h]
      · exact inf_le_left
      · exact inf_le_right
    have hzK := correspondsTo_setOf_lt hz hmz
    have hlat := claim_2_2_increasable_sublattice hS (x ⊓ y)
    have key : ∀ {L : Set ι}, IsIncreasableCover S (x ⊓ y) L →
        (∀ i ∈ L, ¬(x ⊓ y) i < z i) ∨ ∀ i ∈ L, (x ⊓ y) i < z i := by
      intro L hL
      by_cases h : ({i | (x ⊓ y) i < z i} ∩ L).Nonempty
      · right
        have h1 := hL.eq_of_subset (hlat.infClosed ⟨z, hzK⟩ hL.2.1) h Set.inter_subset_right
        exact fun i hi => ((Set.ext_iff.1 h1 i).2 hi).1
      · exact Or.inl fun i hi hlt => h ⟨i, hlt, hi⟩
    have hoff : ∀ i, i ∉ I → i ∉ J → x i = y i := fun i h1 h2 =>
      (hx.apply_eq h1).trans (hy.apply_eq h2).symm
    have hIx : ∀ i ∈ I, (x ⊓ y) i = y i ∧ y i < x i := fun i hi => by
      have h1 := hy.apply_eq (Set.disjoint_left.1 hdisj hi)
      have h2 := (hx.2.2 i).2 hi
      rw [← h1] at h2
      exact ⟨h1.symm, h2⟩
    have hJy : ∀ i ∈ J, (x ⊓ y) i = x i ∧ x i < y i := fun i hi => by
      have h1 := hx.apply_eq (Set.disjoint_right.1 hdisj hi)
      have h2 := (hy.2.2 i).2 hi
      rw [← h1] at h2
      exact ⟨h1.symm, h2⟩
    have hlow : ∀ i, ¬(x ⊓ y) i < z i → z i = (x ⊓ y) i := fun i h =>
      (not_lt.1 h).antisymm (hmz i)
    have hIup : ∀ i ∈ I, (x ⊓ y) i < z i → z i = x i := fun i hi h =>
      (hzi i).resolve_right fun h' => by rw [h', (hIx i hi).1] at h; exact lt_irrefl _ h
    have hJup : ∀ i ∈ J, (x ⊓ y) i < z i → z i = y i := fun i hi h =>
      (hzi i).resolve_left fun h' => by rw [h', (hJy i hi).1] at h; exact lt_irrefl _ h
    have hext : ∀ w : ∀ i, X i, (∀ i ∈ I, z i = w i) → (∀ i ∈ J, z i = w i) →
        (∀ i, i ∉ I → i ∉ J → z i = w i) → z = w := fun w h1 h2 h3 => funext fun i => by
      by_cases hi : i ∈ I
      · exact h1 i hi
      · by_cases hj : i ∈ J
        · exact h2 i hj
        · exact h3 i hi hj
    have hzoff : ∀ i, i ∉ I → i ∉ J → z i = x i := fun i h1 h2 =>
      (hzi i).elim id fun h => h.trans (hoff i h1 h2).symm
    rcases key hI with h1 | h1 <;> rcases key hJ with h2 | h2
    · refine Or.inr (Or.inr (Or.inr (hext _ (fun i hi => hlow i (h1 i hi))
        (fun i hi => hlow i (h2 i hi)) fun i hi hj => ?_)))
      rw [hzoff i hi hj, Pi.inf_apply, ← hoff i hi hj, inf_idem]
    · refine Or.inr (Or.inl (hext _ (fun i hi => ?_) (fun i hi => hJup i hi (h2 i hi))
        fun i hi hj => (hzoff i hi hj).trans (hoff i hi hj)))
      exact (hlow i (h1 i hi)).trans (hIx i hi).1
    · refine Or.inl (hext _ (fun i hi => hIup i hi (h1 i hi)) (fun i hi => ?_) hzoff)
      exact (hlow i (h2 i hi)).trans (hJy i hi).1
    · refine Or.inr (Or.inr (Or.inl (hext _ (fun i hi => ?_) (fun i hi => ?_)
        fun i hi hj => ?_)))
      · rw [hIup i hi (h1 i hi), Pi.sup_apply, sup_eq_left.2 (hIx i hi).2.le]
      · rw [hJup i hi (h2 i hi), Pi.sup_apply, sup_eq_right.2 (hJy i hi).2.le]
      · rw [hzoff i hi hj, Pi.sup_apply, ← hoff i hi hj, sup_idem]
  · rintro _ (rfl | rfl | rfl | rfl)
    · exact ⟨hx.1, fun i _ => Or.inl rfl⟩
    · exact ⟨hy.1, fun i _ => Or.inr rfl⟩
    · exact ⟨hS.supClosed hx.1 hy.1, fun i _ => max_choice (x i) (y i)⟩
    · exact ⟨hS.infClosed hx.1 hy.1, fun i _ => min_choice (x i) (y i)⟩

/-- **Theorem 2.2.3(c)** (Topkis, p. 28): let `x` and `y` be unordered elements of a sublattice `S`
of a finite product of chains, and let `B` be the set of elements of `S` whose components are all
taken from `x` or `y`. Then there are `z` and `w` in `B` that correspond to distinct increasable
covers for `x ⊓ y` in `B`, with `z ≤ x`, `w ≤ y`, `x < x ⊔ w`, `y < y ⊔ z`, and such that the
elements of `S` whose components are all taken from `z` or `w` are `z`, `w`, `z ⊔ w` and `z ⊓ w`.
The book also assumes that `B` is not `{x, y, x ⊔ y, x ⊓ y}`; this is not needed. -/
theorem theorem_2_2_3_c {ι : Type*} [Finite ι] {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {S : Set (∀ i, X i)} (hS : IsSublattice S) {x y : ∀ i, X i} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : ¬x ≤ y) (hyx : ¬y ≤ x) :
    ∃ z ∈ S ∩ Set.univ.pi (fun i => {x i, y i}), ∃ w ∈ S ∩ Set.univ.pi (fun i => {x i, y i}),
      S ∩ Set.univ.pi (fun i => {z i, w i}) = {z, w, z ⊔ w, z ⊓ w} ∧
      (∃ I J, I ≠ J ∧ IsIncreasableCover (S ∩ Set.univ.pi fun i => {x i, y i}) (x ⊓ y) I ∧
        IsIncreasableCover (S ∩ Set.univ.pi fun i => {x i, y i}) (x ⊓ y) J ∧
        CorrespondsTo (S ∩ Set.univ.pi fun i => {x i, y i}) (x ⊓ y) I z ∧
        CorrespondsTo (S ∩ Set.univ.pi fun i => {x i, y i}) (x ⊓ y) J w) ∧
      z ≤ x ∧ w ≤ y ∧ x < x ⊔ w ∧ y < y ⊔ z := by
  set B : Set (∀ i, X i) := S ∩ Set.univ.pi fun i => {x i, y i} with hBdef
  have hB : IsSublattice B := hS.inter (example_2_2_5_d fun i => example_2_2_5_b _)
  have hxB : x ∈ B := ⟨hx, fun i _ => Or.inl rfl⟩
  have hyB : y ∈ B := ⟨hy, fun i _ => Or.inr rfl⟩
  have hxK := correspondsTo_setOf_lt hxB (inf_le_left : x ⊓ y ≤ x)
  have hyK := correspondsTo_setOf_lt hyB (inf_le_right : x ⊓ y ≤ y)
  have hx1 : ∀ i, (x ⊓ y) i < x i ↔ y i < x i := fun i => by
    rw [Pi.inf_apply, inf_lt_left, not_le]
  have hy1 : ∀ i, (x ⊓ y) i < y i ↔ x i < y i := fun i => by
    rw [Pi.inf_apply, inf_lt_right, not_le]
  have hxne : {i | (x ⊓ y) i < x i}.Nonempty := by
    rw [Pi.le_def] at hxy
    push Not at hxy
    exact hxy.imp fun i hi => (hx1 i).2 hi
  have hyne : {i | (x ⊓ y) i < y i}.Nonempty := by
    rw [Pi.le_def] at hyx
    push Not at hyx
    exact hyx.imp fun i hi => (hy1 i).2 hi
  obtain ⟨I, hIx, hI⟩ := exists_increasableCover_subset ⟨x, hxK⟩ hxne
  obtain ⟨J, hJy, hJ⟩ := exists_increasableCover_subset ⟨y, hyK⟩ hyne
  have hdisj : Disjoint I J := Set.disjoint_left.2 fun i hi hj =>
    lt_asymm ((hx1 i).1 (hIx hi)) ((hy1 i).1 (hJy hj))
  have hIJ : I ≠ J := by
    rintro rfl
    exact hI.1.ne_empty (disjoint_self.1 hdisj)
  obtain ⟨z, hz⟩ := hI.2.1
  obtain ⟨w, hw⟩ := hJ.2.1
  have hzx : z ≤ x := fun i => by
    by_cases hi : i ∈ I
    · have h1 : y i < x i := (hx1 i).1 (hIx hi)
      rcases hz.1.2 i (Set.mem_univ i) with h | h
      · exact le_of_eq h
      · exact (le_of_eq h).trans h1.le
    · exact (hz.apply_eq hi).trans_le inf_le_left
  have hwy : w ≤ y := fun i => by
    by_cases hi : i ∈ J
    · have h1 : x i < y i := (hy1 i).1 (hJy hi)
      rcases hw.1.2 i (Set.mem_univ i) with h | h
      · exact (le_of_eq h).trans h1.le
      · exact le_of_eq h
    · exact (hw.apply_eq hi).trans_le inf_le_right
  have hzw : z ⊓ w = x ⊓ y := funext fun i => by
    by_cases hi : i ∈ I
    · have h1 := hw.apply_eq (Set.disjoint_left.1 hdisj hi)
      rw [Pi.inf_apply, h1, inf_eq_right.2 (hz.2.1 i)]
    · rw [Pi.inf_apply, hz.apply_eq hi, inf_eq_left.2 (hw.2.1 i)]
  have hbox : S ∩ Set.univ.pi (fun i => {z i, w i}) = B ∩ Set.univ.pi fun i => {z i, w i} := by
    refine Set.Subset.antisymm (fun v hv => ⟨⟨hv.1, fun i _ => ?_⟩, hv.2⟩) fun v hv =>
      ⟨hv.1.1, hv.2⟩
    rcases hv.2 i (Set.mem_univ i) with h | h
    · rw [h]
      exact hz.1.2 i (Set.mem_univ i)
    · rw [h]
      exact hw.1.2 i (Set.mem_univ i)
  refine ⟨z, hz.1, w, hw.1, ?_, ⟨I, J, hIJ, hI, hJ, hz, hw⟩, hzx, hwy, ?_, ?_⟩
  · rw [hbox]
    rw [← hzw] at hI hJ hz hw
    exact theorem_2_2_3_b hB hI hJ hIJ hz hw
  · refine left_lt_sup.2 fun h => ?_
    obtain ⟨i, hi⟩ := hJ.1
    exact ((hw.2.2 i).2 hi).not_ge (le_inf (h i) (hwy i))
  · refine left_lt_sup.2 fun h => ?_
    obtain ⟨i, hi⟩ := hI.1
    exact ((hz.2.2 i).2 hi).not_ge (le_inf (hzx i) (h i))

/-! ### Examples of increasable covers -/

/-- **The whole product** (Topkis, p. 27): for `S` the whole product of chains, an increasable cover
consists of one index, and a point that corresponds to it differs from `x` in exactly one
component. -/
theorem claim_2_2_cover_univ {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {x : ∀ i, X i} {I : Set ι} (hI : IsIncreasableCover (Set.univ : Set (∀ i, X i)) x I) :
    ∃ k, I = {k} ∧ ∀ y, CorrespondsTo Set.univ x I y → ∀ i, y i ≠ x i ↔ i = k := by
  classical
  obtain ⟨k, hk⟩ := hI.1
  obtain ⟨y, hy⟩ := hI.2.1
  have h := hI.eq_singleton (isIncreasable_singleton ((hy.2.2 k).2 hk) (Set.mem_univ _)) hk
  refine ⟨k, h, fun z hz i => ?_⟩
  rw [← Set.mem_singleton_iff, ← h, ← hz.2.2 i, lt_iff_le_and_ne, ne_comm]
  exact ⟨fun h => ⟨hz.2.1 i, h⟩, fun h => h.2⟩

/-- **Bivariate sets** (Topkis, p. 27): for a point `x` of a bivariate set, each increasable cover
consists of one or two indices, and at most one consists of two. -/
theorem claim_2_2_cover_bivariate {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {S : Set (∀ i, X i)} (hS : IsBivariateSet S) {x : ∀ i, X i} (hx : x ∈ S) :
    (∀ I, IsIncreasableCover S x I → I.ncard = 1 ∨ I.ncard = 2) ∧
      ∀ I J, IsIncreasableCover S x I → IsIncreasableCover S x J → I.ncard = 2 → J.ncard = 2 →
        I = J := by
  classical
  obtain ⟨i, j, hij, L, rfl⟩ := hS
  have key : ∀ I, IsIncreasableCover (bivariateSet i j L) x I → I.ncard = 1 ∨ I ⊆ {i, j} := by
    intro I hI
    by_cases h : I ⊆ {i, j}
    · exact Or.inr h
    · obtain ⟨k, hk, hk'⟩ := Set.not_subset.1 h
      obtain ⟨y, hy⟩ := hI.2.1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk'
      have hmem : Function.update x k (y k) ∈ bivariateSet i j L := by
        rw [bivariateSet, Set.mem_ofPred_eq, Function.update_of_ne (Ne.symm hk'.1),
          Function.update_of_ne (Ne.symm hk'.2)]
        exact hx
      rw [hI.eq_singleton (isIncreasable_singleton ((hy.2.2 k).2 hk) hmem) hk]
      exact Or.inl (Set.ncard_singleton k)
  have htwo : ∀ I : Set ι, I ⊆ {i, j} → I.ncard = 2 → I = {i, j} := fun I h h2 =>
    Set.eq_of_subset_of_ncard_le h (by rw [h2, Set.ncard_pair hij]) (Set.toFinite _)
  constructor
  · intro I hI
    refine (key I hI).elim Or.inl fun h => ?_
    have h3 : I.ncard ≤ 2 := (Set.ncard_le_ncard h (Set.toFinite _)).trans_eq (Set.ncard_pair hij)
    have h4 : 0 < I.ncard := (Set.ncard_pos ((Set.toFinite _).subset h)).2 hI.1
    omega
  · intro I J hI hJ h1 h2
    rw [htwo I ((key I hI).resolve_left (by omega)) h1,
      htwo J ((key J hJ).resolve_left (by omega)) h2]

/-- **Euclidean space** (Topkis, p. 27): for `S = ℝⁿ` each set of indices is increasable, the
increasable covers are the sets with one index, and `y` corresponds to an increasable cover exactly
when `y = x + ε uⁱ` for some `ε > 0` and some index `i`. -/
theorem claim_2_2_cover_real {ι : Type*} [DecidableEq ι] (x : ι → ℝ) :
    (∀ I, IsIncreasable (Set.univ : Set (ι → ℝ)) x I) ∧
    (∀ I, IsIncreasableCover (Set.univ : Set (ι → ℝ)) x I ↔ ∃ i, I = {i}) ∧
    ∀ y, (∃ I, IsIncreasableCover (Set.univ : Set (ι → ℝ)) x I ∧ CorrespondsTo Set.univ x I y) ↔
      ∃ ε > 0, ∃ i, y = x + Pi.single i ε := by
  classical
  have h1 : ∀ I, IsIncreasable (Set.univ : Set (ι → ℝ)) x I := fun I => by
    refine ⟨fun i => if i ∈ I then x i + 1 else x i, Set.mem_univ _, fun i => ?_, fun i => ?_⟩ <;>
      by_cases hi : i ∈ I <;> simp [hi]
  have h2 : ∀ I, IsIncreasableCover (Set.univ : Set (ι → ℝ)) x I ↔ ∃ i, I = {i} := by
    refine fun I => ⟨fun hI => ?_, ?_⟩
    · obtain ⟨k, hk, -⟩ := claim_2_2_cover_univ hI
      exact ⟨k, hk⟩
    · rintro ⟨i, rfl⟩
      exact isIncreasableCover_singleton (h1 _)
  refine ⟨h1, h2, fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨I, hI, hy⟩
    obtain ⟨i, rfl⟩ := (h2 I).1 hI
    refine ⟨y i - x i, sub_pos.2 ((hy.2.2 i).2 rfl), i, funext fun k => ?_⟩
    by_cases hk : k = i
    · subst hk
      simp
    · simp [hk, hy.apply_eq hk]
  · rintro ⟨ε, hε, i, rfl⟩
    refine ⟨{i}, (h2 _).2 ⟨i, rfl⟩, Set.mem_univ _, fun k => ?_, fun k => ?_⟩ <;>
      by_cases hk : k = i
    · subst hk
      simp [hε.le]
    · simp [hk]
    · subst hk
      simp [hε]
    · simp [hk]

/-- **Corresponding vectors** (Topkis, p. 27): a vector that corresponds to an increasable cover for
`x` need not cover `x`, and many vectors can correspond to one increasable cover. In `ℝⁿ` each
vector `x + ε uⁱ` with `ε > 0` corresponds to the cover `{i}`, distinct `ε` give distinct vectors,
and none of these vectors covers `x`. -/
theorem claim_2_2_corresponds_not_covBy {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (i : ι) :
    IsIncreasableCover (Set.univ : Set (ι → ℝ)) x {i} ∧
    (∀ ε > 0, CorrespondsTo (Set.univ : Set (ι → ℝ)) x {i} (x + Pi.single i ε) ∧
      ¬x ⋖ x + Pi.single i ε) ∧
    Function.Injective fun ε : ℝ => x + Pi.single i ε := by
  refine ⟨((claim_2_2_cover_real x).2.1 _).2 ⟨i, rfl⟩, fun ε hε => ⟨⟨Set.mem_univ _, ?_, ?_⟩, ?_⟩,
    fun a b h => ?_⟩
  · exact le_add_of_nonneg_right (Pi.single_nonneg.2 hε.le)
  · intro k
    by_cases hk : k = i
    · subst hk
      simp [hε]
    · simp [hk]
  · intro h
    have hhalf : (0 : ι → ℝ) < Pi.single i (ε / 2) := Pi.single_pos.2 (by linarith)
    refine h.2 (c := x + Pi.single i (ε / 2)) (lt_add_of_pos_right _ hhalf) ?_
    have hsum : (Pi.single i ε : ι → ℝ) = Pi.single i (ε / 2) + Pi.single i (ε / 2) := by
      rw [← Pi.single_add, add_halves]
    rw [hsum, ← add_assoc]
    exact lt_add_of_pos_right _ hhalf
  · exact Pi.single_injective i (add_left_cancel h)

/-- **The set `x₁ = x₂`** (Topkis, p. 27): let `S` be the set of vectors with equal components at
two distinct indices `i` and `j`, and let `x` be in `S`. The increasable sets are the sets that are
disjoint from `{i, j}` or contain it; the increasable covers are `{i, j}` and the singletons of the
other indices; and `y` corresponds to an increasable cover exactly when, for some `ε > 0`,
`y = x + ε uᵏ` with `k` another index, or `y = x + ε uⁱ + ε uʲ`. -/
theorem claim_2_2_cover_equal_components {ι : Type*} [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    {x : ι → ℝ} (hx : x i = x j) :
    let S : Set (ι → ℝ) := {x | x i = x j}
    (∀ I, IsIncreasable S x I ↔ Disjoint I {i, j} ∨ {i, j} ⊆ I) ∧
    (∀ I, IsIncreasableCover S x I ↔ I = {i, j} ∨ ∃ k, k ≠ i ∧ k ≠ j ∧ I = {k}) ∧
    ∀ y, (∃ I, IsIncreasableCover S x I ∧ CorrespondsTo S x I y) ↔
      ∃ ε > 0, (∃ k, k ≠ i ∧ k ≠ j ∧ y = x + Pi.single k ε) ∨
        y = x + Pi.single i ε + Pi.single j ε := by
  classical
  intro S
  have h1 : ∀ I, IsIncreasable S x I ↔ Disjoint I {i, j} ∨ {i, j} ⊆ I := by
    intro I
    constructor
    · rintro ⟨y, hy, -, hI⟩
      have h : i ∈ I ↔ j ∈ I := by
        rw [← hI, ← hI, hx, (hy : y i = y j)]
      by_cases hi : i ∈ I
      · right
        rintro _ (rfl | rfl)
        · exact hi
        · exact h.1 hi
      · left
        rw [Set.disjoint_right]
        rintro _ (rfl | rfl)
        · exact hi
        · exact fun hj => hi (h.2 hj)
    · intro h
      have h' : i ∈ I ↔ j ∈ I := by
        rcases h with h | h
        · exact iff_of_false (Set.disjoint_right.1 h (Or.inl rfl))
            (Set.disjoint_right.1 h (Or.inr rfl))
        · exact iff_of_true (h (Or.inl rfl)) (h (Or.inr rfl))
      refine ⟨fun k => if k ∈ I then x k + 1 else x k, ?_, fun k => ?_, fun k => ?_⟩
      · by_cases hi : i ∈ I
        · simp [S, hi, h'.1 hi, hx]
        · simp [S, hi, mt h'.2 hi, hx]
      · by_cases hk : k ∈ I <;> simp [hk]
      · by_cases hk : k ∈ I <;> simp [hk]
  have hsing : ∀ k, k ≠ i → k ≠ j → IsIncreasable S x {k} := fun k hi hj =>
    (h1 _).2 (Or.inl (by simp [hi, hj]))
  have h2 : ∀ I, IsIncreasableCover S x I ↔ I = {i, j} ∨ ∃ k, k ≠ i ∧ k ≠ j ∧ I = {k} := by
    intro I
    constructor
    · intro hI
      rcases (h1 I).1 hI.2.1 with h | h
      · obtain ⟨k, hk⟩ := hI.1
        have hk' := Set.disjoint_left.1 h hk
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk'
        exact Or.inr ⟨k, hk'.1, hk'.2, hI.eq_singleton (hsing k hk'.1 hk'.2) hk⟩
      · exact Or.inl (hI.eq_of_subset ((h1 _).2 (Or.inr subset_rfl)) ⟨i, Or.inl rfl⟩ h).symm
    · rintro (rfl | ⟨k, hi, hj, rfl⟩)
      · refine ⟨⟨i, Or.inl rfl⟩, (h1 _).2 (Or.inr subset_rfl), fun ⟨J, hJ, h3, h4⟩ => ?_⟩
        rcases (h1 J).1 hJ with h | h
        · exact h3.ne' (disjoint_self.1 (h.mono_right h4.subset))
        · exact h4.not_subset h
      · exact isIncreasableCover_singleton (hsing k hi hj)
  refine ⟨h1, h2, fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨I, hI, hy⟩
    rcases (h2 I).1 hI with rfl | ⟨k, hi, hj, rfl⟩
    · refine ⟨y i - x i, sub_pos.2 ((hy.2.2 i).2 (Or.inl rfl)), Or.inr (funext fun k => ?_)⟩
      by_cases hki : k = i
      · subst hki
        simp [hij]
      · by_cases hkj : k = j
        · subst hkj
          have h3 : y i = y k := hy.1
          simp [hki, h3, hx]
        · have h3 : k ∉ ({i, j} : Set ι) := by simp [hki, hkj]
          simp [hki, hkj, hy.apply_eq h3]
    · refine ⟨y k - x k, sub_pos.2 ((hy.2.2 k).2 rfl), Or.inl ⟨k, hi, hj, funext fun l => ?_⟩⟩
      by_cases hl : l = k
      · subst hl
        simp
      · simp [hl, hy.apply_eq hl]
  · rintro ⟨ε, hε, ⟨k, hi, hj, rfl⟩ | rfl⟩
    · refine ⟨{k}, (h2 _).2 (Or.inr ⟨k, hi, hj, rfl⟩), ?_, fun l => ?_, fun l => ?_⟩
      · simp [S, hi.symm, hj.symm, hx]
      · by_cases hl : l = k
        · subst hl
          simp [hε.le]
        · simp [hl]
      · by_cases hl : l = k
        · subst hl
          simp [hε]
        · simp [hl]
    · refine ⟨{i, j}, (h2 _).2 (Or.inl rfl), ?_, fun l => ?_, fun l => ?_⟩
      · simp [S, hij, hij.symm, hx]
      · by_cases hli : l = i
        · subst hli
          simp [hij, hε.le]
        · by_cases hlj : l = j
          · subst hlj
            simp [hli, hε.le]
          · simp [hli, hlj]
      · by_cases hli : l = i
        · subst hli
          simp [hij, hε]
        · by_cases hlj : l = j
          · subst hlj
            simp [hli, hε]
          · simp [hli, hlj]

/-- The sublattice of the plane in the last example of p. 27 (Topkis): the nonpositive quadrant
together with the positive part of the diagonal. -/
def quadrantAndDiagonal : Set (Fin 2 → ℝ) :=
  {x | x 0 ≤ 0 ∧ x 1 ≤ 0} ∪ {x | x 0 = x 1 ∧ 0 < x 1}

/-- **Covers depend on the point** (Topkis, p. 27): the set `quadrantAndDiagonal` is a sublattice of
the plane. For `x₁ = x₂ ≥ 0` the only nonempty increasable set, and so the only increasable cover,
is `{1, 2}`; for `x₁ < 0`, `x₂ = 0` the only increasable cover is `{1}`; for `x₁ = 0`, `x₂ < 0` it
is `{2}`; and for `x₁ < 0`, `x₂ < 0` the increasable covers are `{1}` and `{2}`. (The indices in
Lean are `0` and `1`.) -/
theorem claim_2_2_cover_depends_on_point :
    IsSublattice quadrantAndDiagonal ∧
    (∀ x : Fin 2 → ℝ, x 0 = x 1 → 0 ≤ x 1 → ∀ I,
      ((IsIncreasable quadrantAndDiagonal x I ∧ I.Nonempty) ↔ I = {0, 1}) ∧
      (IsIncreasableCover quadrantAndDiagonal x I ↔ I = {0, 1})) ∧
    (∀ x : Fin 2 → ℝ, x 0 < 0 → x 1 = 0 → ∀ I,
      IsIncreasableCover quadrantAndDiagonal x I ↔ I = {0}) ∧
    (∀ x : Fin 2 → ℝ, x 0 = 0 → x 1 < 0 → ∀ I,
      IsIncreasableCover quadrantAndDiagonal x I ↔ I = {1}) ∧
    ∀ x : Fin 2 → ℝ, x 0 < 0 → x 1 < 0 → ∀ I,
      IsIncreasableCover quadrantAndDiagonal x I ↔ I = {0} ∨ I = {1} := by
  have h0 : ∀ x : Fin 2 → ℝ, x 0 < 0 → x 1 ≤ 0 → IsIncreasable quadrantAndDiagonal x {0} := by
    intro x h1 h2
    refine isIncreasable_singleton h1 (Or.inl ⟨?_, ?_⟩)
    · rw [Function.update_self]
    · rwa [Function.update_of_ne (by decide)]
  have h1 : ∀ x : Fin 2 → ℝ, x 0 ≤ 0 → x 1 < 0 → IsIncreasable quadrantAndDiagonal x {1} := by
    intro x h1 h2
    refine isIncreasable_singleton h2 (Or.inl ⟨?_, ?_⟩)
    · rwa [Function.update_of_ne (by decide)]
    · rw [Function.update_self]
  refine ⟨?_, fun x hx hx1 I => ?_, fun x hx0 hx1 I => ⟨fun hI => ?_, ?_⟩,
    fun x hx0 hx1 I => ⟨fun hI => ?_, ?_⟩, fun x hx0 hx1 I => ⟨fun hI => ?_, ?_⟩⟩
  · rw [claim_2_2_isSublattice_iff]
    rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩) y (⟨h3, h4⟩ | ⟨h3, h4⟩)
    · exact ⟨Or.inl ⟨sup_le h1 h3, sup_le h2 h4⟩,
        Or.inl ⟨inf_le_of_left_le h1, inf_le_of_left_le h2⟩⟩
    · refine ⟨Or.inr ⟨?_, lt_sup_of_lt_right h4⟩,
        Or.inl ⟨inf_le_of_left_le h1, inf_le_of_left_le h2⟩⟩
      rw [Pi.sup_apply, Pi.sup_apply, sup_eq_right.2 (h1.trans (h3 ▸ h4.le)),
        sup_eq_right.2 (h2.trans h4.le), h3]
    · refine ⟨Or.inr ⟨?_, lt_sup_of_lt_left h2⟩,
        Or.inl ⟨inf_le_of_right_le h3, inf_le_of_right_le h4⟩⟩
      rw [Pi.sup_apply, Pi.sup_apply, sup_eq_left.2 (h3.trans (h1 ▸ h2.le)),
        sup_eq_left.2 (h4.trans h2.le), h1]
    · refine ⟨Or.inr ⟨?_, lt_sup_of_lt_left h2⟩, Or.inr ⟨?_, lt_inf_iff.2 ⟨h2, h4⟩⟩⟩
      · rw [Pi.sup_apply, Pi.sup_apply, h1, h3]
      · rw [Pi.inf_apply, Pi.inf_apply, h1, h3]
  · have key : ∀ I, IsIncreasable quadrantAndDiagonal x I → I.Nonempty → I = {0, 1} := by
      rintro I ⟨y, hy, hxy, hI⟩ ⟨k, hk⟩
      have hk' := (hI k).2 hk
      have h2 : ∀ l, x l < y l := by
        rcases hy with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · fin_cases k
          · exact absurd hk' (not_lt.2 (h3.trans (hx1.trans_eq hx.symm)))
          · exact absurd hk' (not_lt.2 (h4.trans hx1))
        · intro l
          fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one] at hk' ⊢ <;>
            linarith
      ext l
      refine ⟨fun _ => ?_, fun _ => (hI l).1 (h2 l)⟩
      fin_cases l <;> simp
    have hinc : IsIncreasable quadrantAndDiagonal x {0, 1} := by
      refine ⟨fun k => x k + 1, Or.inr ⟨congrArg (· + 1) hx, add_pos_of_nonneg_of_pos hx1 one_pos⟩,
        fun k => ?_, fun k => ?_⟩
      · linarith
      · refine iff_of_true (by linarith) ?_
        fin_cases k <;> simp
    refine ⟨⟨fun h => key I h.1 h.2, ?_⟩, fun h => key I h.2.1 h.1, ?_⟩
    · rintro rfl
      exact ⟨hinc, ⟨0, Or.inl rfl⟩⟩
    · rintro rfl
      exact ⟨⟨0, Or.inl rfl⟩, hinc, fun ⟨J, hJ, h1, h2⟩ =>
        h2.ne (key J hJ (Set.empty_ssubset.1 h1))⟩
  · refine hI.eq_singleton (h0 x hx0 hx1.le) ?_
    obtain ⟨k, hk⟩ := hI.1
    obtain ⟨y, hy, hxy, hI'⟩ := hI.2.1
    have hk' := (hI' k).2 hk
    fin_cases k
    · exact hk
    · refine (hI' 0).1 ?_
      simp only [Fin.mk_one] at hk'
      rcases hy with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
  · rintro rfl
    exact isIncreasableCover_singleton (h0 x hx0 hx1.le)
  · refine hI.eq_singleton (h1 x hx0.le hx1) ?_
    obtain ⟨k, hk⟩ := hI.1
    obtain ⟨y, hy, hxy, hI'⟩ := hI.2.1
    have hk' := (hI' k).2 hk
    fin_cases k
    · refine (hI' 1).1 ?_
      simp only [Fin.zero_eta] at hk'
      rcases hy with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
    · exact hk
  · rintro rfl
    exact isIncreasableCover_singleton (h1 x hx0.le hx1)
  · obtain ⟨k, hk⟩ := hI.1
    fin_cases k
    · exact Or.inl (hI.eq_singleton (h0 x hx0 hx1.le) hk)
    · exact Or.inr (hI.eq_singleton (h1 x hx0.le hx1) hk)
  · rintro (rfl | rfl)
    · exact isIncreasableCover_singleton (h0 x hx0 hx1.le)
    · exact isIncreasableCover_singleton (h1 x hx0.le hx1)

end Topkis.Lattices
