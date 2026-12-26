/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Order.SupClosed
import TopkisConvexGames.CoreGreedy

/-!
# Tight sets and the relation of a payoff vector

Topkis, *Supermodularity and Complementarity*, Section 5.2.3 (pp. 225-228).

* `claim_5_2_core_iff_max_excess`: a feasible payoff vector is in the core exactly when the maximum
  of the supermodular function `f S - ∑ i ∈ S, y i` is not positive.
* `claim_5_2_tight_iff_max`, `claim_5_2_tight_sublattice`: for `y` in the core the `y`-tight sets
  are the maximizers of this function, and they form a sublattice.
* `claim_5_2_tight_converse`: every sublattice that contains `∅` and `N` is the collection of
  tight sets of some convex game and some vector of its core.
* `tightHull f y i` is the book's `B(y, i)`, `TightLE f y` the relation `≼^y`, and
  `tightCovers f y i` the set `C(y, i)`. The last definition removes `i` itself; read literally,
  the formula on p. 228 puts `i` into `C(y, i)` (`claim_5_2_covers_printed_false`).
* `core_transfer`: if `i ∈ B(y, j)`, then a small amount can be moved from `j` to `i` without
  leaving the core.
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

variable {ι : Type*}

/-! ### The excess function and membership in the core -/

/-- The function `g S = f S - ∑ i ∈ S, y i` of p. 226. -/
def excess (f : Finset ι → ℝ) (y : ι → ℝ) (S : Finset ι) : ℝ :=
  f S - ∑ i ∈ S, y i

/-- **Topkis, p. 226**: the function `g` is supermodular. -/
theorem claim_5_2_excess_supermodular [DecidableEq ι] {f : Finset ι → ℝ}
    (h : SupermodularOn f Set.univ) (y : ι → ℝ) : SupermodularOn (excess f y) Set.univ := by
  intro S _ T _
  have h1 : f S + f T ≤ f (S ∪ T) + f (S ∩ T) := h (Set.mem_univ S) (Set.mem_univ T)
  have h2 := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := y)
  change f S - ∑ i ∈ S, y i + (f T - ∑ i ∈ T, y i) ≤
    f (S ∪ T) - ∑ i ∈ S ∪ T, y i + (f (S ∩ T) - ∑ i ∈ S ∩ T, y i)
  linarith

variable [Fintype ι]

/-- **Topkis, pp. 226-227**: let `y` be a feasible payoff vector and let `S'` maximize `g`. Then `y`
is in the core if and only if `g S' ≤ 0`; and if `g S' > 0`, then `S'` receives less than its own
value. -/
theorem claim_5_2_core_iff_max_excess {f : Finset ι → ℝ} {y : ι → ℝ}
    (hy : ∑ i, y i = f Finset.univ) {S' : Finset ι}
    (hS : S' ∈ argmaxOn (excess f y) Set.univ) :
    (y ∈ core f ↔ excess f y S' ≤ 0) ∧
      (0 < excess f y S' → ∑ i ∈ S', y i < f S' ∧ y ∉ core f) := by
  have key : y ∈ core f ↔ excess f y S' ≤ 0 := by
    rw [mem_core]
    constructor
    · exact fun h => sub_nonpos.2 (h.2 S')
    · exact fun h => ⟨hy, fun S => sub_nonpos.1 ((hS.2 S (Set.mem_univ S)).trans h)⟩
  exact ⟨key, fun h => ⟨sub_pos.1 h, fun h' => absurd (key.1 h') (not_le.2 h)⟩⟩

/-- **Topkis, p. 225**: a payoff vector is not in the core exactly when it is not feasible or some
coalition receives less than its own value. -/
theorem claim_5_2_not_mem_core_iff {f : Finset ι → ℝ} {y : ι → ℝ} :
    y ∉ core f ↔ ∑ i, y i ≠ f Finset.univ ∨ ∃ S : Finset ι, ∑ i ∈ S, y i < f S := by
  rw [mem_core, not_and_or]
  simp only [not_forall, not_le, ne_eq]

omit [Fintype ι] in
/-- **Topkis, pp. 223-224**: the core of a game with `n` players has `2ⁿ` inequalities, and for 40
players this number exceeds `10¹²`. -/
theorem claim_5_2_constraint_count :
    (∀ n : ℕ, Fintype.card (Finset (Fin n)) = 2 ^ n) ∧
      10 ^ 12 < Fintype.card (Finset (Fin 40)) := by
  have h : ∀ n : ℕ, Fintype.card (Finset (Fin n)) = 2 ^ n := fun n => by
    rw [Fintype.card_finset, Fintype.card_fin]
  exact ⟨h, by rw [h]; norm_num⟩

/-! ### Tight sets -/

omit [Fintype ι] in
/-- The empty set is tight. -/
theorem isTight_empty {f : Finset ι → ℝ} (h0 : f ∅ = 0) (y : ι → ℝ) : IsTight f y ∅ := by
  simp [IsTight, h0]

/-- The set of all players is tight for every vector of the core. -/
theorem isTight_univ {f : Finset ι → ℝ} {y : ι → ℝ} (hy : y ∈ core f) :
    IsTight f y Finset.univ :=
  (mem_core.1 hy).1

/-- **Topkis, p. 227**: for `y` in the core the `y`-tight sets are the maximizers of `g`. -/
theorem claim_5_2_tight_iff_max {f : Finset ι → ℝ} (h0 : f ∅ = 0) {y : ι → ℝ} (hy : y ∈ core f)
    (S : Finset ι) : IsTight f y S ↔ S ∈ argmaxOn (excess f y) Set.univ := by
  have h1 := (mem_core.1 hy).2
  refine ⟨fun h => ⟨Set.mem_univ S, fun T _ => ?_⟩, fun h => ?_⟩
  · have := h1 T
    unfold IsTight at h
    unfold excess
    linarith
  · have h2 := h.2 ∅ (Set.mem_univ _)
    have h3 := h1 S
    simp only [excess, h0, Finset.sum_empty, sub_zero] at h2
    unfold IsTight
    linarith

/-- The union and the intersection of tight sets are tight. -/
theorem isTight_union_inter [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) {y : ι → ℝ}
    (hy : y ∈ core f) {S T : Finset ι} (hS : IsTight f y S) (hT : IsTight f y T) :
    IsTight f y (S ∪ T) ∧ IsTight f y (S ∩ T) := by
  have h1 := convexGame_union_inter h S T
  have h2 := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := y)
  have h3 := (mem_core.1 hy).2 (S ∪ T)
  have h4 := (mem_core.1 hy).2 (S ∩ T)
  unfold IsTight at *
  constructor <;> linarith

/-- **Topkis, p. 227** (from Theorem 2.7.1): for `y` in the core of a convex game the `y`-tight sets
form a sublattice of the set of all coalitions. -/
theorem claim_5_2_tight_sublattice [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {y : ι → ℝ} (hy : y ∈ core f) : IsSublattice {S | IsTight f y S} where
  supClosed := fun _ hS _ hT => (isTight_union_inter h hy hS hT).1
  infClosed := fun _ hS _ hT => (isTight_union_inter h hy hS hT).2

/-- Unions of families of tight sets are tight. -/
theorem isTight_biUnion [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) {y : ι → ℝ}
    (hy : y ∈ core f) {κ : Type*} (s : Finset κ) (B : κ → Finset ι)
    (hB : ∀ k ∈ s, IsTight f y (B k)) : IsTight f y (s.biUnion B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTight_empty h.empty y
  | insert a s _ ih =>
    rw [Finset.biUnion_insert]
    exact (isTight_union_inter h hy (hB a (Finset.mem_insert_self a s))
      (ih fun k hk => hB k (Finset.mem_insert_of_mem hk))).1

/-! ### Every sublattice is a collection of tight sets -/

open Classical in
/-- The largest member of a family that is contained in `S`, as a union. -/
noncomputable def innerSet (L : Set (Finset ι)) (S : Finset ι) : Finset ι :=
  (Finset.univ.filter fun Z => Z ∈ L ∧ Z ⊆ S).biUnion id

/-- The members of a family inside `S` are contained in `innerSet L S`. -/
theorem subset_innerSet {L : Set (Finset ι)} {S Z : Finset ι} (hZ : Z ∈ L) (hZS : Z ⊆ S) :
    Z ⊆ innerSet L S := by
  classical
  exact Finset.subset_biUnion_of_mem id (Finset.mem_filter.2 ⟨Finset.mem_univ Z, hZ, hZS⟩)

/-- The set `innerSet L S` is contained in `S`. -/
theorem innerSet_subset (L : Set (Finset ι)) (S : Finset ι) : innerSet L S ⊆ S := by
  classical
  exact Finset.biUnion_subset.2 fun Z hZ => (Finset.mem_filter.1 hZ).2.2

/-- For a sublattice that contains the empty set, `innerSet L S` is a member. -/
theorem innerSet_mem [DecidableEq ι] {L : Set (Finset ι)} (hL : IsSublattice L) (h0 : ∅ ∈ L)
    (S : Finset ι) : innerSet L S ∈ L := by
  classical
  have key : ∀ s : Finset (Finset ι), (∀ Z ∈ s, Z ∈ L) → s.biUnion id ∈ L := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using h0
    | insert a s _ ih =>
      intro hs
      rw [Finset.biUnion_insert]
      exact hL.supClosed (hs a (Finset.mem_insert_self a s))
        (ih fun Z hZ => hs Z (Finset.mem_insert_of_mem hZ))
  have h := key (Finset.univ.filter fun Z => Z ∈ L ∧ Z ⊆ S) fun Z hZ =>
    (Finset.mem_filter.1 hZ).2.1
  unfold innerSet
  convert h

/-- The characteristic function `S ↦ max {|Z| : Z ∈ L, Z ⊆ S}` of p. 227. -/
noncomputable def sublatticeGame (L : Set (Finset ι)) (S : Finset ι) : ℝ :=
  ((innerSet L S).card : ℝ)

/-- The value of `sublatticeGame` is the maximum in the book. -/
theorem sublatticeGame_isGreatest [DecidableEq ι] {L : Set (Finset ι)} (hL : IsSublattice L)
    (h0 : ∅ ∈ L) (S : Finset ι) :
    IsGreatest {x : ℝ | ∃ Z ∈ L, Z ⊆ S ∧ x = (Z.card : ℝ)} (sublatticeGame L S) := by
  refine ⟨⟨_, innerSet_mem hL h0 S, innerSet_subset L S, rfl⟩, ?_⟩
  rintro _ ⟨Z, hZ, hZS, rfl⟩
  exact Nat.cast_le.2 (Finset.card_le_card (subset_innerSet hZ hZS))

/-- **Topkis, p. 227** (Bixby, Cunningham and Topkis; Monma and Topkis): let `L` be a sublattice of
the set of coalitions with `∅` and `N` as members. The game `S ↦ max {|Z| : Z ∈ L, Z ⊆ S}` is
convex, the vector with all payoffs `1` is in its core, and its tight sets are the members of
`L`. -/
theorem claim_5_2_tight_converse [DecidableEq ι] {L : Set (Finset ι)} (hL : IsSublattice L)
    (h0 : ∅ ∈ L) (h1 : Finset.univ ∈ L) :
    IsConvexGame (sublatticeGame L) ∧ (fun _ => 1) ∈ core (sublatticeGame L) ∧
      {S | IsTight (sublatticeGame L) (fun _ => 1) S} = L := by
  have huniv : innerSet L Finset.univ = Finset.univ :=
    Finset.univ_subset_iff.1 (subset_innerSet h1 subset_rfl)
  refine ⟨⟨?_, fun S _ T _ => ?_⟩, mem_core.2 ⟨?_, fun S => ?_⟩, Set.ext fun S => ?_⟩
  · have : innerSet L ∅ = ∅ := Finset.subset_empty.1 (innerSet_subset L ∅)
    simp [sublatticeGame, this]
  · have h2 : innerSet L S ∪ innerSet L T ⊆ innerSet L (S ∪ T) :=
      subset_innerSet (hL.supClosed (innerSet_mem hL h0 S) (innerSet_mem hL h0 T))
        (Finset.union_subset_union (innerSet_subset L S) (innerSet_subset L T))
    have h3 : innerSet L S ∩ innerSet L T ⊆ innerSet L (S ∩ T) :=
      subset_innerSet (hL.infClosed (innerSet_mem hL h0 S) (innerSet_mem hL h0 T))
        (Finset.inter_subset_inter (innerSet_subset L S) (innerSet_subset L T))
    have h4 := Finset.card_le_card h2
    have h5 := Finset.card_le_card h3
    have h6 := Finset.card_union_add_card_inter (innerSet L S) (innerSet L T)
    change sublatticeGame L S + sublatticeGame L T ≤
      sublatticeGame L (S ∪ T) + sublatticeGame L (S ∩ T)
    unfold sublatticeGame
    exact_mod_cast (by omega : (innerSet L S).card + (innerSet L T).card ≤
      (innerSet L (S ∪ T)).card + (innerSet L (S ∩ T)).card)
  · simp [sublatticeGame, huniv]
  · simpa [sublatticeGame] using Finset.card_le_card (innerSet_subset L S)
  · simp only [Set.mem_ofPred_eq, IsTight, sublatticeGame, Finset.sum_const, nsmul_eq_mul, mul_one,
      Nat.cast_inj]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← Finset.eq_of_subset_of_card_le (innerSet_subset L S) h.le]
      exact innerSet_mem hL h0 S
    · rw [(innerSet_subset L S).antisymm (subset_innerSet h subset_rfl)]

/-! ### The sets `B(y, i)` and the relation `≼^y` -/

open Classical in
/-- The set `B(y, i)` (Topkis, p. 227): the intersection of all `y`-tight sets that contain `i`. By
the convention on p. 228 it is empty if there is no such set. -/
noncomputable def tightHull (f : Finset ι → ℝ) (y : ι → ℝ) (i : ι) : Finset ι :=
  Finset.univ.filter fun j =>
    (∃ S, i ∈ S ∧ IsTight f y S) ∧ ∀ S, i ∈ S → IsTight f y S → j ∈ S

/-- Membership in `B(y, i)`. -/
theorem mem_tightHull {f : Finset ι → ℝ} {y : ι → ℝ} {i j : ι} : j ∈ tightHull f y i ↔
    (∃ S, i ∈ S ∧ IsTight f y S) ∧ ∀ S, i ∈ S → IsTight f y S → j ∈ S := by
  simp [tightHull]

/-- **Topkis, p. 228**: if `B(y, i)` is not empty, then `i` is a member. -/
theorem claim_5_2_self_mem_of_nonempty {f : Finset ι → ℝ} {y : ι → ℝ} {i : ι}
    (h : (tightHull f y i).Nonempty) : i ∈ tightHull f y i := by
  obtain ⟨j, hj⟩ := h
  exact mem_tightHull.2 ⟨(mem_tightHull.1 hj).1, fun _ hS _ => hS⟩

/-- **Topkis, p. 228**: for `y` in the core `i` is in `B(y, i)`, so `B(y, i)` is not empty. -/
theorem claim_5_2_self_mem {f : Finset ι → ℝ} {y : ι → ℝ} (hy : y ∈ core f) (i : ι) :
    i ∈ tightHull f y i :=
  mem_tightHull.2 ⟨⟨_, Finset.mem_univ i, isTight_univ hy⟩, fun _ hS _ => hS⟩

/-- The set `B(y, i)` is contained in each tight set that contains `i`. -/
theorem tightHull_subset {f : Finset ι → ℝ} {y : ι → ℝ} {i : ι} {S : Finset ι} (hi : i ∈ S)
    (hS : IsTight f y S) : tightHull f y i ⊆ S :=
  fun _ hj => (mem_tightHull.1 hj).2 S hi hS

/-- **Topkis, p. 228**: for `y` in the core of a convex game each `B(y, i)` is `y`-tight. -/
theorem claim_5_2_tightHull_tight [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {y : ι → ℝ} (hy : y ∈ core f) (i : ι) : IsTight f y (tightHull f y i) := by
  classical
  have key : ∀ s : Finset (Finset ι), (∀ S ∈ s, IsTight f y S) →
      IsTight f y (Finset.univ.filter fun j => ∀ S ∈ s, j ∈ S) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using isTight_univ hy
    | insert a s _ ih =>
      intro hs
      have h1 := (isTight_union_inter h hy (hs a (Finset.mem_insert_self a s))
        (ih fun S hS => hs S (Finset.mem_insert_of_mem hS))).2
      convert h1 using 1
      ext j
      simp
  have h1 := key (Finset.univ.filter fun S => i ∈ S ∧ IsTight f y S) fun S hS =>
    (Finset.mem_filter.1 hS).2.2
  convert h1 using 1
  ext j
  rw [mem_tightHull]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_imp]
  exact ⟨fun h => h.2, fun h => ⟨⟨_, Finset.mem_univ i, isTight_univ hy⟩, h⟩⟩

/-- The relation `i' ≼^y i''` (Topkis, p. 228): `B(y, i')` is a subset of `B(y, i'')`. -/
def TightLE (f : Finset ι → ℝ) (y : ι → ℝ) (i' i'' : ι) : Prop :=
  tightHull f y i' ⊆ tightHull f y i''

/-- **Topkis, p. 228**: when `B(y, i')` is not empty, `i' ≼^y i''` means that `i'` is in
`B(y, i'')`. -/
theorem claim_5_2_tightLE_iff {f : Finset ι → ℝ} {y : ι → ℝ} {i' i'' : ι}
    (h : (tightHull f y i').Nonempty) : TightLE f y i' i'' ↔ i' ∈ tightHull f y i'' := by
  refine ⟨fun h1 => h1 (claim_5_2_self_mem_of_nonempty h), fun h1 j hj => ?_⟩
  rw [mem_tightHull] at h1 hj ⊢
  exact ⟨h1.1, fun S hS hT => hj.2 S (h1.2 S hS hT) hT⟩

/-- For `y` in the core, `i' ≼^y i''` means that `i'` is in `B(y, i'')`. -/
theorem tightLE_iff_mem {f : Finset ι → ℝ} {y : ι → ℝ} (hy : y ∈ core f) {i' i'' : ι} :
    TightLE f y i' i'' ↔ i' ∈ tightHull f y i'' :=
  claim_5_2_tightLE_iff ⟨_, claim_5_2_self_mem hy i'⟩

/-- For `y` in the core, `i' ≼^y i''` means that each tight set with `i''` contains `i'`. -/
theorem tightLE_iff_forall {f : Finset ι → ℝ} {y : ι → ℝ} (hy : y ∈ core f) {i' i'' : ι} :
    TightLE f y i' i'' ↔ ∀ S, i'' ∈ S → IsTight f y S → i' ∈ S := by
  rw [tightLE_iff_mem hy, mem_tightHull]
  exact ⟨fun h => h.2, fun h => ⟨⟨_, Finset.mem_univ _, isTight_univ hy⟩, h⟩⟩

/-- **Topkis, p. 229** (first part of the proof of Theorem 5.2.9): the relation `≼^y` is reflexive
and transitive, for every payoff vector. -/
theorem claim_5_2_tightLE_preorder (f : Finset ι → ℝ) (y : ι → ℝ) : IsPreorder ι (TightLE f y) where
  refl _ := subset_rfl
  trans _ _ _ h1 h2 := subset_trans h1 h2

/-- For `y` in the core of a convex game a set is tight exactly when it contains `B(y, i)` for each
member `i`. -/
theorem isTight_iff_closed [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) {y : ι → ℝ}
    (hy : y ∈ core f) {S : Finset ι} : IsTight f y S ↔ ∀ i ∈ S, tightHull f y i ⊆ S := by
  refine ⟨fun hS i hi => tightHull_subset hi hS, fun hS => ?_⟩
  have h1 := isTight_biUnion h hy S (tightHull f y) fun i _ => claim_5_2_tightHull_tight h hy i
  rwa [(Finset.biUnion_subset.2 hS).antisymm fun i hi =>
    Finset.mem_biUnion.2 ⟨i, hi, claim_5_2_self_mem hy i⟩] at h1

/-! ### The sets `C(y, i)` -/

open Classical in
/-- The set `C(y, i)` (Topkis, p. 228) of the players that `i` covers for the relation `≼^y`: the
members `i'` of `B(y, i)` other than `i` for which there is no `i'' ∈ B(y, i) \ {i}` with
`i' ∈ B(y, i'') \ {i''}`. -/
noncomputable def tightCovers (f : Finset ι → ℝ) (y : ι → ℝ) (i : ι) : Finset ι :=
  Finset.univ.filter fun i' => (i' ∈ tightHull f y i ∧ i' ≠ i) ∧
    ¬ ∃ i'', (i'' ∈ tightHull f y i ∧ i'' ≠ i) ∧ i' ∈ tightHull f y i'' ∧ i' ≠ i''

/-- Membership in `C(y, i)`. -/
theorem mem_tightCovers {f : Finset ι → ℝ} {y : ι → ℝ} {i i' : ι} : i' ∈ tightCovers f y i ↔
    (i' ∈ tightHull f y i ∧ i' ≠ i) ∧
      ¬ ∃ i'', (i'' ∈ tightHull f y i ∧ i'' ≠ i) ∧ i' ∈ tightHull f y i'' ∧ i' ≠ i'' := by
  simp [tightCovers]

/-- **Topkis, p. 228**: for `y` in the core, `C(y, i)` consists of the players covered by `i`: those
strictly below `i` with no player strictly between. -/
theorem claim_5_2_covers_iff {f : Finset ι → ℝ} {y : ι → ℝ} (hy : y ∈ core f) {i i' : ι} :
    i' ∈ tightCovers f y i ↔ (TightLE f y i' i ∧ i' ≠ i) ∧
      ¬ ∃ i'', (TightLE f y i'' i ∧ i'' ≠ i) ∧ TightLE f y i' i'' ∧ i' ≠ i'' := by
  simp only [mem_tightCovers, tightLE_iff_mem hy]

/-! ### Moving a payoff from one player to another -/

/-- The payoff vector `y` after player `j` gives the amount `t` to player `i`. -/
def transfer [DecidableEq ι] (y : ι → ℝ) (i j : ι) (t : ℝ) (k : ι) : ℝ :=
  y k + t * ((if k = i then 1 else 0) - if k = j then 1 else 0)

omit [Fintype ι] in
/-- The payoff of a coalition after a transfer. -/
theorem sum_transfer [DecidableEq ι] (y : ι → ℝ) (i j : ι) (t : ℝ) (S : Finset ι) :
    ∑ k ∈ S, transfer y i j t k =
      ∑ k ∈ S, y k + t * ((if i ∈ S then 1 else 0) - if j ∈ S then 1 else 0) := by
  simp only [transfer, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_ite_eq']

omit [Fintype ι] in
/-- The receiver gets `t` more. -/
theorem transfer_fst [DecidableEq ι] {i j : ι} (h : i ≠ j) (y : ι → ℝ) (t : ℝ) :
    transfer y i j t i = y i + t := by
  simp [transfer, h]

omit [Fintype ι] in
/-- The giver gets `t` less. -/
theorem transfer_snd [DecidableEq ι] {i j : ι} (h : i ≠ j) (y : ι → ℝ) (t : ℝ) :
    transfer y i j t j = y j - t := by
  simp [transfer, h.symm]; ring

omit [Fintype ι] in
/-- The other players keep their payoffs. -/
theorem transfer_of_ne [DecidableEq ι] {i j k : ι} (hi : k ≠ i) (hj : k ≠ j) (y : ι → ℝ)
    (t : ℝ) : transfer y i j t k = y k := by
  simp [transfer, hi, hj]

/-- A linear function after a transfer. -/
theorem transfer_linear [DecidableEq ι] (r y : ι → ℝ) (i j : ι) (t : ℝ) :
    ∑ k, r k * transfer y i j t k = ∑ k, r k * y k + t * (r i - r j) := by
  have : ∀ k, r k * transfer y i j t k = r k * y k +
      ((if k = i then t * r k else 0) - if k = j then t * r k else 0) := fun k => by
    unfold transfer; split_ifs <;> ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_le_of_finite {κ : Type*} [Finite κ] {g : κ → ℝ} (h : ∀ k, 0 < g k) :
    ∃ δ, 0 < δ ∧ ∀ k, δ ≤ g k := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact ⟨1, one_pos, fun k => hκ.elim k⟩
  · obtain ⟨k, hk⟩ := Finite.exists_min g
    exact ⟨g k, h k, hk⟩

/-- If every tight set with `j` contains `i`, then `j` can give a small amount to `i` and the payoff
vector stays in the core. -/
theorem core_transfer [DecidableEq ι] {f : Finset ι → ℝ} {y : ι → ℝ} (hy : y ∈ core f) {i j : ι}
    (hij : TightLE f y i j) :
    ∃ δ, 0 < δ ∧ ∀ t, 0 ≤ t → t ≤ δ → transfer y i j t ∈ core f := by
  have h1 := mem_core.1 hy
  rw [tightLE_iff_forall hy] at hij
  obtain ⟨δ, hδ, hle⟩ := exists_pos_le_of_finite
    (g := fun S : {S // ¬ IsTight f y S} => ∑ k ∈ S.1, y k - f S.1) fun S =>
      sub_pos.2 (lt_of_le_of_ne (h1.2 S.1) fun e => S.2 e.symm)
  refine ⟨δ, hδ, fun t ht htδ => mem_core.2 ⟨?_, fun S => ?_⟩⟩
  · rw [sum_transfer]; simp [h1.1]
  · rw [sum_transfer]
    by_cases hS : IsTight f y S
    · have h2 := hij S
      unfold IsTight at hS h2
      by_cases hj : j ∈ S
      · simp [hj, h2 hj hS, hS]
      · simp only [hj, ↓reduceIte, sub_zero, hS]
        split_ifs <;> linarith
    · have h2 := hle ⟨S, hS⟩
      simp only at h2
      split_ifs <;> linarith

/-! ### The formula for `C(y, i)` as printed -/

/-- **Topkis, p. 228**, as printed: "`i'` is in `C(y, i)` if and only if `i'` is in `B(y, i)` and
there is no `i''` in `B(y, i) \ {i}` with `i'` in `B(y, i'') \ {i''}`". Read literally this puts `i`
itself into `C(y, i)`, here for one player and `f = 0`, although no element covers itself. -/
theorem claim_5_2_covers_printed_false :
    ¬ ∀ (f : Finset (Fin 1) → ℝ) (y : Fin 1 → ℝ), IsConvexGame f → y ∈ core f → ∀ i i' : Fin 1,
      (i' ∈ tightCovers f y i ↔ i' ∈ tightHull f y i ∧
        ¬ ∃ i'', (i'' ∈ tightHull f y i ∧ i'' ≠ i) ∧ i' ∈ tightHull f y i'' ∧ i' ≠ i'') := by
  intro h
  have h1 : (fun _ => 0 : Fin 1 → ℝ) ∈ core (fun _ => 0) := mem_core.2 (by simp)
  have h2 := (h (fun _ => 0) (fun _ => 0) ⟨rfl, fun _ _ _ _ => by simp⟩ h1 0 0).2
    ⟨claim_5_2_self_mem h1 0, fun ⟨i, hi, _⟩ => hi.2 (Subsingleton.elim i 0)⟩
  exact (mem_tightCovers.1 h2).1.2 rfl

end Topkis.ConvexGames
