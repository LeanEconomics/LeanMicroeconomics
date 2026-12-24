/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisLattices.Basics
import Mathlib.Analysis.Convex.Topology
import Mathlib.Order.Preorder.Finite
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice

/-!
# Lattices and sublattices

Topkis, *Supermodularity and Complementarity*, Section 2.2.1, pp. 13-17: Examples 2.2.3-2.2.6,
Lemmas 2.2.1-2.2.3, and the claims in the text about sublattices, closures, greatest elements,
closed intervals, sections, projections and the parallel facts for convex sets.

A sublattice is a set with Mathlib's `IsSublattice`; as in the book the empty set is one. The
projection of `S ⊆ X × T` on `T` is written as the image `Prod.snd '' S`, which is the book's set
of all `t` with a nonempty section (`claim_2_2_projection_eq`). For a product `∀ i, X i` the
projections are the images under evaluation at one or two indices.
-/

namespace Topkis.Lattices

/-! ### Example 2.2.3: lattices -/

/-- **Example 2.2.3(a)** (Topkis, p. 13): on the real line the join of two numbers is their maximum
and the meet is their minimum. -/
theorem example_2_2_3_a (x y : ℝ) : IsLUB {x, y} (max x y) ∧ IsGLB {x, y} (min x y) :=
  ⟨isLUB_pair, isGLB_pair⟩

/-- **Example 2.2.3(b)** (Topkis, p. 13): any chain is a lattice. In a totally ordered set each pair
of elements has a least upper bound and a greatest lower bound, one of the two elements. -/
theorem example_2_2_3_b {X : Type*} [PartialOrder X] (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) (x y : X) :
    (∃ z ∈ ({x, y} : Set X), IsLUB {x, y} z) ∧ ∃ z ∈ ({x, y} : Set X), IsGLB {x, y} z := by
  rcases htot x y with h | h
  · refine ⟨⟨y, by simp, ?_⟩, ⟨x, by simp, ?_⟩⟩
    · exact ⟨by simp [upperBounds, h], fun u hu => hu (by simp)⟩
    · exact ⟨by simp [lowerBounds, h], fun u hu => hu (by simp)⟩
  · refine ⟨⟨x, by simp, ?_⟩, ⟨y, by simp, ?_⟩⟩
    · exact ⟨by simp [upperBounds, h], fun u hu => hu (by simp)⟩
    · exact ⟨by simp [lowerBounds, h], fun u hu => hu (by simp)⟩

/-- **Example 2.2.3(d)** (Topkis, p. 13): in a direct product of partially ordered sets the vector
of componentwise joins is the join, and the vector of componentwise meets is the meet. -/
theorem example_2_2_3_d {A : Type*} {X : A → Type*} [∀ a, PartialOrder (X a)]
    {x y j m : ∀ a, X a} (hj : ∀ a, IsLUB {x a, y a} (j a)) (hm : ∀ a, IsGLB {x a, y a} (m a)) :
    IsLUB {x, y} j ∧ IsGLB {x, y} m := by
  refine ⟨⟨?_, fun u hu a => (hj a).2 ?_⟩, ⟨?_, fun u hu a => (hm a).2 ?_⟩⟩
  · rintro _ (rfl | rfl) a
    · exact (hj a).1 (by simp)
    · exact (hj a).1 (by simp)
  · rintro _ (rfl | rfl)
    · exact hu (by simp) a
    · exact hu (by simp) a
  · rintro _ (rfl | rfl) a
    · exact (hm a).1 (by simp)
    · exact (hm a).1 (by simp)
  · rintro _ (rfl | rfl)
    · exact hu (by simp) a
    · exact hu (by simp) a

/-- **Example 2.2.3(d)**, in terms of the lattice operations (Topkis, p. 13): the operations of a
direct product of lattices are componentwise. -/
theorem example_2_2_3_d_apply {A : Type*} {X : A → Type*} [∀ a, Lattice (X a)] (x y : ∀ a, X a) :
    x ⊔ y = (fun a => x a ⊔ y a) ∧ x ⊓ y = fun a => x a ⊓ y a :=
  ⟨rfl, rfl⟩

/-- **Example 2.2.3(c)** (Topkis, p. 13): in `ℝⁿ` the join and the meet are the componentwise
maximum and minimum. -/
theorem example_2_2_3_c {n : ℕ} (x y : Fin n → ℝ) :
    IsLUB {x, y} (fun i => max (x i) (y i)) ∧ IsGLB {x, y} (fun i => min (x i) (y i)) :=
  example_2_2_3_d (fun _ => isLUB_pair) (fun _ => isGLB_pair)

/-- **Example 2.2.3(e)** (Topkis, p. 13): in a power set the join is the union and the meet is the
intersection. -/
theorem example_2_2_3_e {X : Type*} (S T : Set X) :
    IsLUB {S, T} (S ∪ T) ∧ IsGLB {S, T} (S ∩ T) :=
  ⟨isLUB_pair, isGLB_pair⟩

/-! ### Sublattices -/

/-- **Sublattices** (Topkis, p. 13): `S` is a sublattice when it contains the join and the meet of
each pair of its elements. -/
theorem claim_2_2_isSublattice_iff {X : Type*} [Lattice X] (S : Set X) :
    IsSublattice S ↔ ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S ∧ x ⊓ y ∈ S :=
  ⟨fun h _ hx _ hy => ⟨h.supClosed hx hy, h.infClosed hx hy⟩,
    fun h => ⟨fun _ hx _ hy => (h _ hx _ hy).1, fun _ hx _ hy => (h _ hx _ hy).2⟩⟩

/-- **A sublattice is a lattice with the same operations** (Topkis, p. 13): in the partially
ordered set `S` the join and the meet of two elements exist and are those of `X`. -/
theorem claim_2_2_sublattice_is_lattice {X : Type*} [Lattice X] {S : Set X} (hS : IsSublattice S)
    (x y : S) : IsLUB {x, y} (⟨x.1 ⊔ y.1, hS.supClosed x.2 y.2⟩ : S) ∧
      IsGLB {x, y} (⟨x.1 ⊓ y.1, hS.infClosed x.2 y.2⟩ : S) := by
  refine ⟨⟨?_, fun u hu => ?_⟩, ⟨?_, fun u hu => ?_⟩⟩
  · rintro _ (rfl | rfl)
    · exact Subtype.coe_le_coe.1 le_sup_left
    · exact Subtype.coe_le_coe.1 le_sup_right
  · exact Subtype.coe_le_coe.1 (sup_le (hu (by simp) : x ≤ u) (hu (by simp) : y ≤ u))
  · rintro _ (rfl | rfl)
    · exact Subtype.coe_le_coe.1 inf_le_left
    · exact Subtype.coe_le_coe.1 inf_le_right
  · exact Subtype.coe_le_coe.1 (le_inf (hu (by simp) : u ≤ x) (hu (by simp) : u ≤ y))

/-- **Sublattices of sublattices** (Topkis, pp. 13-14): if `S` is a sublattice of `X` and `T ⊆ S`
contains the join and the meet, taken in the lattice `S`, of each pair of its elements, then `T` is
a sublattice of `X`. -/
theorem claim_2_2_sublattice_trans {X : Type*} [Lattice X] {S : Set X} (hS : IsSublattice S)
    {T : Set S} (hT : ∀ x ∈ T, ∀ y ∈ T, (∀ z : S, IsLUB {x, y} z → z ∈ T) ∧
      ∀ z : S, IsGLB {x, y} z → z ∈ T) : IsSublattice (Subtype.val '' T) := by
  rw [claim_2_2_isSublattice_iff]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have h := claim_2_2_sublattice_is_lattice hS x y
  exact ⟨⟨_, (hT x hx y hy).1 _ h.1, rfl⟩, ⟨_, (hT x hx y hy).2 _ h.2, rfl⟩⟩

/-- The four-point set of **Example 2.2.4** (Topkis, p. 14). -/
def fourPoints : Set (ℝ × ℝ) := {(0, 0), (2, 1), (1, 2), (3, 3)}

/-- The four points of **Example 2.2.4** are in the set. -/
theorem fourPoints_mem : (0, 0) ∈ fourPoints ∧ (2, 1) ∈ fourPoints ∧ (1, 2) ∈ fourPoints ∧
    (3, 3) ∈ fourPoints :=
  ⟨Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl))⟩

/-- **Example 2.2.4** (Topkis, p. 14): the set `{(0,0), (2,1), (1,2), (3,3)}` is a lattice in the
order of the plane, but it is not a sublattice of the plane. The join of `(2,1)` and `(1,2)` is
`(2,2)` in the plane and `(3,3)` in the set; their meet is `(1,1)` in the plane and `(0,0)` in the
set. -/
theorem example_2_2_4 :
    (∀ x y : fourPoints, (∃ z, IsLUB {x, y} z) ∧ ∃ z, IsGLB {x, y} z) ∧
    ¬IsSublattice fourPoints ∧
    ((2, 1) : ℝ × ℝ) ⊔ (1, 2) = (2, 2) ∧ ((2, 2) : ℝ × ℝ) ∉ fourPoints ∧
    ((2, 1) : ℝ × ℝ) ⊓ (1, 2) = (1, 1) ∧ ((1, 1) : ℝ × ℝ) ∉ fourPoints ∧
    IsLUB {(⟨(2, 1), fourPoints_mem.2.1⟩ : fourPoints), ⟨(1, 2), fourPoints_mem.2.2.1⟩}
      ⟨(3, 3), fourPoints_mem.2.2.2⟩ ∧
    IsGLB {(⟨(2, 1), fourPoints_mem.2.1⟩ : fourPoints), ⟨(1, 2), fourPoints_mem.2.2.1⟩}
      ⟨(0, 0), fourPoints_mem.1⟩ := by
  have hsup : ((2, 1) : ℝ × ℝ) ⊔ (1, 2) = (2, 2) := by
    rw [Prod.mk_sup_mk]; norm_num
  have hinf : ((2, 1) : ℝ × ℝ) ⊓ (1, 2) = (1, 1) := by
    rw [Prod.mk_inf_mk]; norm_num
  have h22 : ((2, 2) : ℝ × ℝ) ∉ fourPoints := by norm_num [fourPoints]
  have h11 : ((1, 1) : ℝ × ℝ) ∉ fourPoints := by norm_num [fourPoints]
  have hl : IsLUB {(⟨(2, 1), fourPoints_mem.2.1⟩ : fourPoints), ⟨(1, 2), fourPoints_mem.2.2.1⟩}
      ⟨(3, 3), fourPoints_mem.2.2.2⟩ := by
    constructor
    · rintro _ (rfl | rfl) <;>
        exact Subtype.mk_le_mk.2 (Prod.mk_le_mk.2 (by norm_num))
    · rintro ⟨u, hu⟩ hub
      have h1 : ((2, 1) : ℝ × ℝ) ≤ u := hub (Or.inl rfl)
      have h2 : ((1, 2) : ℝ × ℝ) ≤ u := hub (Or.inr rfl)
      rcases hu with rfl | rfl | rfl | rfl <;>
        solve
        | exact le_rfl
        | (refine absurd h1 ?_; norm_num [Prod.mk_le_mk])
        | (refine absurd h2 ?_; norm_num [Prod.mk_le_mk])
  have hg : IsGLB {(⟨(2, 1), fourPoints_mem.2.1⟩ : fourPoints), ⟨(1, 2), fourPoints_mem.2.2.1⟩}
      ⟨(0, 0), fourPoints_mem.1⟩ := by
    constructor
    · rintro _ (rfl | rfl) <;>
        exact Subtype.mk_le_mk.2 (Prod.mk_le_mk.2 (by norm_num))
    · rintro ⟨u, hu⟩ hub
      have h1 : u ≤ ((2, 1) : ℝ × ℝ) := hub (Or.inl rfl)
      have h2 : u ≤ ((1, 2) : ℝ × ℝ) := hub (Or.inr rfl)
      rcases hu with rfl | rfl | rfl | rfl <;>
        solve
        | exact le_rfl
        | (refine absurd h1 ?_; norm_num [Prod.mk_le_mk])
        | (refine absurd h2 ?_; norm_num [Prod.mk_le_mk])
  have hle : ∀ x y : fourPoints, x ≤ y → IsLUB {x, y} y ∧ IsGLB {x, y} x := fun x y h =>
    ⟨⟨by simp [upperBounds, h], fun u hu => hu (by simp)⟩,
      ⟨by simp [lowerBounds, h], fun u hu => hu (by simp)⟩⟩
  refine ⟨fun x y => ?_, fun h => h22 ?_, hsup, h22, hinf, h11, hl, hg⟩
  · by_cases hxy : x ≤ y
    · exact ⟨⟨_, (hle x y hxy).1⟩, ⟨_, (hle x y hxy).2⟩⟩
    by_cases hyx : y ≤ x
    · rw [Set.pair_comm]
      exact ⟨⟨_, (hle y x hyx).1⟩, ⟨_, (hle y x hyx).2⟩⟩
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    rw [Subtype.mk_le_mk] at hxy hyx
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      solve
      | exact ⟨⟨_, hl⟩, ⟨_, hg⟩⟩
      | exact ⟨⟨_, by rw [Set.pair_comm]; exact hl⟩, ⟨_, by rw [Set.pair_comm]; exact hg⟩⟩
      | exact absurd le_rfl hxy
      | (refine absurd (Prod.mk_le_mk.2 ?_) hxy; norm_num)
      | (refine absurd (Prod.mk_le_mk.2 ?_) hyx; norm_num)
  · rw [← hsup]
    exact h.supClosed fourPoints_mem.2.1 fourPoints_mem.2.2.1

/-! ### Example 2.2.5: common sublattices -/

/-- **Example 2.2.5(b)** (Topkis, p. 14): any subset of a chain is a sublattice. -/
theorem example_2_2_5_b {X : Type*} [LinearOrder X] (S : Set X) : IsSublattice S :=
  LinearOrder.isSublattice S

/-- **Example 2.2.5(a)** (Topkis, p. 14): any subset of the real line is a sublattice. -/
theorem example_2_2_5_a (S : Set ℝ) : IsSublattice S := example_2_2_5_b S

/-- **Example 2.2.5(c)** (Topkis, p. 14): a subset of `ℝⁿ` that is closed under componentwise
maxima and minima is a sublattice of `ℝⁿ` (and conversely). -/
theorem example_2_2_5_c {n : ℕ} (S : Set (Fin n → ℝ)) :
    IsSublattice S ↔ ∀ x ∈ S, ∀ y ∈ S,
      (fun i => max (x i) (y i)) ∈ S ∧ (fun i => min (x i) (y i)) ∈ S :=
  claim_2_2_isSublattice_iff S

/-- **Example 2.2.5(d)** (Topkis, p. 14): the direct product of sublattices is a sublattice of the
direct product. -/
theorem example_2_2_5_d {A : Type*} {X : A → Type*} [∀ a, Lattice (X a)] {S : ∀ a, Set (X a)}
    (hS : ∀ a, IsSublattice (S a)) : IsSublattice (Set.univ.pi S) :=
  isSublattice_pi fun a _ => hS a

/-- **Example 2.2.5(e)** (Topkis, p. 14): the closed intervals `[a, ∞)`, `(-∞, b]` and `[a, b]` of a
lattice are sublattices. -/
theorem example_2_2_5_e {X : Type*} [Lattice X] (a b : X) :
    IsSublattice (Set.Ici a) ∧ IsSublattice (Set.Iic b) ∧ IsSublattice (Set.Icc a b) := by
  have h1 : IsSublattice (Set.Ici a) :=
    ⟨fun _ hx _ _ => le_sup_of_le_left hx, fun _ hx _ hy => le_inf hx hy⟩
  have h2 : IsSublattice (Set.Iic b) :=
    ⟨fun _ hx _ hy => sup_le hx hy, fun _ hx _ _ => inf_le_of_left_le hx⟩
  exact ⟨h1, h2, h1.inter h2⟩

/-- **The closure of a sublattice** (Topkis, p. 14): in a lattice with continuous operations the
closure of a sublattice is a sublattice. -/
theorem claim_2_2_closure {X : Type*} [Lattice X] [TopologicalSpace X] [ContinuousSup X]
    [ContinuousInf X] {S : Set X} (hS : IsSublattice S) : IsSublattice (closure S) :=
  ⟨fun _ hx _ hy => map_mem_closure₂ continuous_sup hx hy fun _ ha _ hb => hS.supClosed ha hb,
    fun _ hx _ hy => map_mem_closure₂ continuous_inf hx hy fun _ ha _ hb => hS.infClosed ha hb⟩

/-- The join and the meet of a direct product of topological lattices are continuous. -/
theorem continuousSup_continuousInf_pi {A : Type*} {X : A → Type*} [∀ a, Lattice (X a)]
    [∀ a, TopologicalSpace (X a)] [∀ a, ContinuousSup (X a)] [∀ a, ContinuousInf (X a)] :
    ContinuousSup (∀ a, X a) ∧ ContinuousInf (∀ a, X a) :=
  ⟨⟨continuous_pi fun a =>
      ((continuous_apply a).comp continuous_fst).sup ((continuous_apply a).comp continuous_snd)⟩,
    ⟨continuous_pi fun a =>
      ((continuous_apply a).comp continuous_fst).inf ((continuous_apply a).comp continuous_snd)⟩⟩

/-- **The closure of a sublattice of `ℝⁿ`** is a sublattice (Topkis, p. 14), and the closure of a
convex subset of `ℝⁿ` is convex. -/
theorem claim_2_2_closure_real {n : ℕ} (S : Set (Fin n → ℝ)) :
    (IsSublattice S → IsSublattice (closure S)) ∧ (Convex ℝ S → Convex ℝ (closure S)) :=
  ⟨fun h =>
    have := (continuousSup_continuousInf_pi (X := fun _ : Fin n => ℝ)).1
    have := (continuousSup_continuousInf_pi (X := fun _ : Fin n => ℝ)).2
    claim_2_2_closure h, Convex.closure⟩

/-! ### Example 2.2.6: a budget constraint -/

/-- The budget set `{x ≥ 0, ∑ xᵢ ≤ B}` of **Example 2.2.6** (Topkis, p. 14). -/
def budgetSet (n : ℕ) (B : ℝ) : Set (Fin n → ℝ) := {x | 0 ≤ x ∧ ∑ i, x i ≤ B}

/-- The transformed budget set `{0 ≤ z₁ ≤ ⋯ ≤ zₙ ≤ B}` of **Example 2.2.6** (Topkis, p. 14). -/
def cumulativeBudgetSet (n : ℕ) (B : ℝ) : Set (Fin n → ℝ) :=
  {z | (∀ i, 0 ≤ z i) ∧ Monotone z ∧ ∀ i, z i ≤ B}

/-- The partial sums `zₖ = x₁ + ⋯ + xₖ` of **Example 2.2.6** (Topkis, p. 14). -/
def partialSums {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ := fun k => ∑ i ∈ Finset.Iic k, x i

/-- **Example 2.2.6**, first part (Topkis, p. 14): for `B > 0` and distinct `i`, `j` the vectors
`B uⁱ` and `B uʲ` are in the budget set, their join is `B uⁱ + B uʲ`, and it is not in the set. -/
theorem example_2_2_6_unit_vectors {n : ℕ} {B : ℝ} (hB : 0 < B) {i j : Fin n} (hij : i ≠ j) :
    Pi.single i B ∈ budgetSet n B ∧ Pi.single j B ∈ budgetSet n B ∧
      (Pi.single i B ⊔ Pi.single j B : Fin n → ℝ) = Pi.single i B + Pi.single j B ∧
      (Pi.single i B ⊔ Pi.single j B : Fin n → ℝ) ∉ budgetSet n B := by
  have hmem : ∀ k : Fin n, Pi.single k B ∈ budgetSet n B := fun k =>
    ⟨Pi.single_nonneg.2 hB.le, by rw [Finset.sum_pi_single']; simp⟩
  have hsup : (Pi.single i B ⊔ Pi.single j B : Fin n → ℝ) = Pi.single i B + Pi.single j B := by
    funext k
    rw [Pi.sup_apply, Pi.add_apply]
    by_cases hi : k = i
    · subst hi
      simp [hij, hB.le]
    · by_cases hj : k = j
      · subst hj
        simp [hi, hB.le]
      · simp [hi, hj]
  refine ⟨hmem i, hmem j, hsup, fun h => ?_⟩
  have h2 := h.2
  rw [hsup] at h2
  simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
    ite_true] at h2
  linarith

/-- **Example 2.2.6** (Topkis, p. 14): for `B > 0` and `n ≥ 2` the budget set is not a sublattice
of `ℝⁿ`. -/
theorem example_2_2_6_not_sublattice {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 0 < B) :
    ¬IsSublattice (budgetSet n B) := by
  intro h
  have hij : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  obtain ⟨h1, h2, -, h4⟩ := example_2_2_6_unit_vectors hB hij
  exact h4 (h.supClosed h1 h2)

/-- **Example 2.2.6** (Topkis, pp. 14-15): the transformed set `Z` is a sublattice of `ℝⁿ`. -/
theorem example_2_2_6_sublattice (n : ℕ) (B : ℝ) : IsSublattice (cumulativeBudgetSet n B) :=
  ⟨fun _ hx _ hy => ⟨fun i => le_sup_of_le_left (hx.1 i), hx.2.1.sup hy.2.1,
      fun i => sup_le (hx.2.2 i) (hy.2.2 i)⟩,
    fun _ hx _ hy => ⟨fun i => le_inf (hx.1 i) (hy.1 i), hx.2.1.inf hy.2.1,
      fun i => inf_le_of_left_le (hx.2.2 i)⟩⟩

/-- A partial sum is the previous partial sums plus one term. -/
theorem partialSums_eq_add {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    partialSums x k = ∑ i ∈ Finset.Iio k, x i + x k := by
  rw [partialSums, ← Finset.Iio_insert, Finset.sum_insert (by simp), add_comm]

/-- The sum of the terms before index `k + 1` is the partial sum at `k`. -/
theorem partialSums_pred {n : ℕ} (x : Fin n → ℝ) (k : ℕ) (hk : k + 1 < n) :
    ∑ i ∈ Finset.Iio (⟨k + 1, hk⟩ : Fin n), x i = partialSums x ⟨k, by omega⟩ := by
  refine Finset.sum_congr (Finset.ext fun i => ?_) fun _ _ => rfl
  simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def]
  omega

/-- **Example 2.2.6** (Topkis, p. 15): taking partial sums is a one-to-one correspondence between
the budget set and its transform. -/
theorem example_2_2_6_bijection (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    Set.BijOn partialSums (budgetSet n B) (cumulativeBudgetSet n B) := by
  refine ⟨fun x hx => ⟨fun k => ?_, fun k l hkl => ?_, fun k => ?_⟩, fun x _ y _ h => ?_,
    fun z hz => ?_⟩
  · exact Finset.sum_nonneg fun i _ => hx.1 i
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.2 hkl) fun i _ _ => hx.1 i
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hx.1 i).trans
      hx.2
  · funext ⟨k, hk⟩
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have h1 := congrFun h ⟨k, hk⟩
      rw [partialSums_eq_add, partialSums_eq_add, Finset.sum_congr rfl fun i hi =>
        ih i.1 (Fin.lt_def.1 (Finset.mem_Iio.1 hi)) i.2] at h1
      exact add_left_cancel h1
  · let x : Fin n → ℝ := fun k =>
      z k - if h : k.1 = 0 then 0 else z ⟨k.1 - 1, by omega⟩
    have hx : partialSums x = z := by
      funext ⟨k, hk⟩
      induction k with
      | zero =>
        rw [partialSums_eq_add]
        have : Finset.Iio (⟨0, hk⟩ : Fin n) = ∅ := by
          ext i; simp [Fin.lt_def]
        simp [this, x]
      | succ k ih =>
        rw [partialSums_eq_add, partialSums_pred, ih]
        simp [x]
    have hx0 : 0 ≤ x := by
      intro k
      by_cases h : k.1 = 0
      · simpa [x, h] using hz.1 k
      · have := hz.2.1 (show (⟨k.1 - 1, by omega⟩ : Fin n) ≤ k by rw [Fin.le_def]; simp)
        simpa [x, h] using this
    refine ⟨x, ⟨hx0, ?_⟩, hx⟩
    rcases n with _ | n
    · simpa using hB
    · have h1 : partialSums x (Fin.last n) = ∑ i, x i := by
        rw [partialSums, ← Fin.top_eq_last, Finset.Iic_top]
      rw [← h1, hx]
      exact hz.2.2 _

/-! ### Greatest elements and Lemma 2.2.1 -/

/-- **Maximal elements of a lattice** (Topkis, p. 16): a maximal element of a sublattice is its
greatest element, and a minimal element is its least element. -/
theorem claim_2_2_maximal_is_greatest {X : Type*} [Lattice X] {S : Set X} (hS : IsSublattice S)
    {x : X} : (Maximal (· ∈ S) x → IsGreatest S x) ∧ (Minimal (· ∈ S) x → IsLeast S x) :=
  ⟨fun h => ⟨h.prop, fun _ hy =>
      le_sup_right.trans (h.2 (hS.supClosed h.prop hy) le_sup_left)⟩,
    fun h => ⟨h.prop, fun _ hy =>
      (h.2 (hS.infClosed h.prop hy) inf_le_left).trans inf_le_right⟩⟩

/-- **Lemma 2.2.1** (Topkis, p. 16): a nonempty finite subset of a sublattice `S` of a lattice `X`
has a least upper bound and a greatest lower bound in `X`, and both are in `S`. -/
theorem lemma_2_2_1 {X : Type*} [Lattice X] {S T : Set X} (hS : IsSublattice S) (hTS : T ⊆ S)
    (hT : T.Finite) (hne : T.Nonempty) : (∃ s ∈ S, IsLUB T s) ∧ ∃ s ∈ S, IsGLB T s := by
  lift T to Finset X using hT
  have hne' : T.Nonempty := hne
  exact ⟨⟨T.sup' hne' id, hS.supClosed.finsetSup'_mem hne' fun _ hx => hTS hx, T.isLUB_sup' hne'⟩,
    ⟨T.inf' hne' id, hS.infClosed.finsetInf'_mem hne' fun _ hx => hTS hx, T.isGLB_inf' hne'⟩⟩

/-- **Lemma 2.2.1**, second part (Topkis, p. 16): a nonempty finite sublattice, in particular a
nonempty finite lattice, has a greatest element and a least element. -/
theorem lemma_2_2_1_greatest {X : Type*} [Lattice X] {S : Set X} (hS : IsSublattice S)
    (hfin : S.Finite) (hne : S.Nonempty) : (∃ s, IsGreatest S s) ∧ ∃ s, IsLeast S s := by
  obtain ⟨⟨s, hs, h⟩, t, ht, h'⟩ := lemma_2_2_1 hS subset_rfl hfin hne
  exact ⟨⟨s, hs, h.1⟩, ⟨t, ht, h'.1⟩⟩

/-- **Maximal elements of compact sets** (Topkis, p. 16): on a nonempty compact subset of `ℝⁿ` a
strictly increasing continuous function has a maximiser and a minimiser; every maximiser is a
maximal element and every minimiser is a minimal element. -/
theorem claim_2_2_compact_maximal_of_strictMono {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsCompact S)
    (hne : S.Nonempty) {f : (Fin n → ℝ) → ℝ} (hf : StrictMono f) (hc : Continuous f) :
    (∃ x ∈ S, IsMaxOn f S x) ∧ (∃ x ∈ S, IsMinOn f S x) ∧
      (∀ x ∈ S, IsMaxOn f S x → Maximal (· ∈ S) x) ∧
      ∀ x ∈ S, IsMinOn f S x → Minimal (· ∈ S) x := by
  refine ⟨hS.exists_isMaxOn hne hc.continuousOn, hS.exists_isMinOn hne hc.continuousOn,
    fun x hx hmax => ⟨hx, fun y hy hxy => ?_⟩, fun x hx hmin => ⟨hx, fun y hy hyx => ?_⟩⟩
  · by_contra h
    exact absurd (hmax hy) (not_le.2 (hf (lt_of_le_not_ge hxy h)))
  · by_contra h
    exact absurd (hmin hy) (not_le.2 (hf (lt_of_le_not_ge hyx h)))

/-- **Compact sets have maximal elements** (Topkis, p. 16): a nonempty compact subset of `ℝⁿ` has a
maximal element and a minimal element. -/
theorem claim_2_2_compact_maximal {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsCompact S)
    (hne : S.Nonempty) : (∃ x, Maximal (· ∈ S) x) ∧ ∃ x, Minimal (· ∈ S) x := by
  have hf : StrictMono fun x : Fin n → ℝ => ∑ i, x i := fun x y hxy => by
    obtain ⟨h1, i, hi⟩ := Pi.lt_def.1 hxy
    exact Finset.sum_lt_sum (fun j _ => h1 j) ⟨i, Finset.mem_univ i, hi⟩
  obtain ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩, h1, h2⟩ := claim_2_2_compact_maximal_of_strictMono hS hne hf
    (continuous_finsetSum _ fun i _ => continuous_apply i)
  exact ⟨⟨x, h1 x hx hx'⟩, ⟨y, h2 y hy hy'⟩⟩

/-- **Sublattices without greatest or least elements** (Topkis, p. 16): the open interval `(0, 1)`
and the whole real line are nonempty sublattices of the real line with neither. -/
theorem claim_2_2_no_greatest :
    (IsSublattice (Set.Ioo (0 : ℝ) 1) ∧ (Set.Ioo (0 : ℝ) 1).Nonempty ∧
      (¬∃ x, IsGreatest (Set.Ioo (0 : ℝ) 1) x) ∧ ¬∃ x, IsLeast (Set.Ioo (0 : ℝ) 1) x) ∧
    IsSublattice (Set.univ : Set ℝ) ∧ (Set.univ : Set ℝ).Nonempty ∧
      (¬∃ x, IsGreatest (Set.univ : Set ℝ) x) ∧ ¬∃ x, IsLeast (Set.univ : Set ℝ) x := by
  refine ⟨⟨example_2_2_5_a _, ⟨1 / 2, by norm_num⟩, ?_, ?_⟩, example_2_2_5_a _, ⟨0, trivial⟩,
    ?_, ?_⟩
  · rintro ⟨x, hx, h⟩
    have := h (show (x + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 from
      ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    linarith [hx.2]
  · rintro ⟨x, hx, h⟩
    have := h (show x / 2 ∈ Set.Ioo (0 : ℝ) 1 from ⟨by linarith [hx.1], by linarith [hx.2, hx.1]⟩)
    linarith [hx.1]
  · rintro ⟨x, -, h⟩
    linarith [h (Set.mem_univ (x + 1))]
  · rintro ⟨x, -, h⟩
    linarith [h (Set.mem_univ (x - 1))]

/-! ### Intersections, sections and projections -/

/-- **Lemma 2.2.2** (Topkis, p. 17): the intersection of any collection of sublattices is a
sublattice. -/
theorem lemma_2_2_2 {X A : Type*} [Lattice X] {S : A → Set X} (hS : ∀ a, IsSublattice (S a)) :
    IsSublattice (⋂ a, S a) :=
  isSublattice_iInter hS

/-- **The projection** (Topkis, p. 16): the set of all `t` at which the section of `S` is nonempty
is the image of `S` under the second coordinate map. -/
theorem claim_2_2_projection_eq {X T : Type*} (S : Set (X × T)) :
    {t | (sectionAt S t).Nonempty} = Prod.snd '' S := by
  ext t
  exact ⟨fun ⟨x, hx⟩ => ⟨(x, t), hx, rfl⟩, by rintro ⟨⟨x, t⟩, hx, rfl⟩; exact ⟨x, hx⟩⟩

/-- **Lemma 2.2.3(a)** (Topkis, p. 17): each section of a sublattice of `X × T` is a sublattice
of `X`. -/
theorem lemma_2_2_3_a {X T : Type*} [Lattice X] [Lattice T] {S : Set (X × T)} (hS : IsSublattice S)
    (t : T) : IsSublattice (sectionAt S t) := by
  constructor
  · intro x hx y hy
    have := hS.supClosed hx hy
    rwa [Prod.mk_sup_mk, sup_idem] at this
  · intro x hx y hy
    have := hS.infClosed hx hy
    rwa [Prod.mk_inf_mk, inf_idem] at this

/-- **Lemma 2.2.3(b)** (Topkis, p. 17): the projection on `T` of a sublattice of `X × T` is a
sublattice of `T`. -/
theorem lemma_2_2_3_b {X T : Type*} [Lattice X] [Lattice T] {S : Set (X × T)}
    (hS : IsSublattice S) : IsSublattice (Prod.snd '' S) :=
  hS.image (LatticeHom.snd : LatticeHom (X × T) T)

/-- **Lemma 2.2.3(b)**, for the first factor (Topkis, p. 17). -/
theorem lemma_2_2_3_b_fst {X T : Type*} [Lattice X] [Lattice T] {S : Set (X × T)}
    (hS : IsSublattice S) : IsSublattice (Prod.fst '' S) :=
  hS.image (LatticeHom.fst : LatticeHom (X × T) X)

/-- **Lemma 2.2.3(a)**, for sections at a point of the first factor (Topkis, p. 17). -/
theorem lemma_2_2_3_a_fst {X T : Type*} [Lattice X] [Lattice T] {S : Set (X × T)}
    (hS : IsSublattice S) (x : X) : IsSublattice {t | (x, t) ∈ S} := by
  constructor
  · intro s hs t ht
    have := hS.supClosed hs ht
    rwa [Prod.mk_sup_mk, sup_idem] at this
  · intro s hs t ht
    have := hS.infClosed hs ht
    rwa [Prod.mk_inf_mk, inf_idem] at this

/-- **Lemma 2.2.3(b)** in a general direct product (Topkis, p. 17): the projection of a sublattice
on one factor is a sublattice. -/
theorem isSublattice_image_eval {ι : Type*} {X : ι → Type*} [∀ i, Lattice (X i)]
    {S : Set (∀ i, X i)} (hS : IsSublattice S) (i : ι) :
    IsSublattice ((fun x : ∀ i, X i => x i) '' S) := by
  rw [claim_2_2_isSublattice_iff]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact ⟨⟨x ⊔ y, hS.supClosed hx hy, rfl⟩, ⟨x ⊓ y, hS.infClosed hx hy, rfl⟩⟩

/-- **Lemma 2.2.3(b)** in a general direct product (Topkis, pp. 17-18): the projection of a
sublattice on two factors is a sublattice. -/
theorem isSublattice_image_pair {ι : Type*} {X : ι → Type*} [∀ i, Lattice (X i)]
    {S : Set (∀ i, X i)} (hS : IsSublattice S) (i j : ι) :
    IsSublattice ((fun x : ∀ i, X i => (x i, x j)) '' S) := by
  rw [claim_2_2_isSublattice_iff]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact ⟨⟨x ⊔ y, hS.supClosed hx hy, rfl⟩, ⟨x ⊓ y, hS.infClosed hx hy, rfl⟩⟩

/-- **The parallel facts for convex sets** (Topkis, p. 16): intersections, sections and projections
of convex sets are convex, and so is a direct product of convex sets. -/
theorem claim_2_2_convex_analogues {E F A : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {V : A → Type*} [∀ a, AddCommGroup (V a)]
    [∀ a, Module ℝ (V a)] :
    (∀ C : A → Set E, (∀ a, Convex ℝ (C a)) → Convex ℝ (⋂ a, C a)) ∧
    (∀ C : Set (E × F), Convex ℝ C → ∀ t, Convex ℝ (sectionAt C t)) ∧
    (∀ C : Set (E × F), Convex ℝ C → Convex ℝ (Prod.snd '' C)) ∧
    ∀ C : ∀ a, Set (V a), (∀ a, Convex ℝ (C a)) → Convex ℝ (Set.univ.pi C) := by
  refine ⟨fun C h => convex_iInter h, fun C h t x hx y hy a b ha hb hab => ?_,
    fun C h => h.linear_image (LinearMap.snd ℝ E F), fun C h => convex_pi fun a _ => h a⟩
  have := h hx hy ha hb hab
  rwa [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, ← add_smul, hab, one_smul] at this

end Topkis.Lattices
