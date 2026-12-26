/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Data.Fintype.Powerset
import TopkisComparativeStatics.IncreasingSolutions
import TopkisSupermodularFunctions.IncreasingDifferences
import TopkisSupermodularFunctions.Preservation

/-!
# Minimum cuts in a capacitated network

Topkis, *Supermodularity and Complementarity*, Section 3.7.1, pp. 143-146.

A capacitated network is a finite type `N` of nodes, a function `c : N → N → ℝ` of nonnegative
capacities, a source `s` and a sink `t`. A cut is a finite set of nodes with `s` and without `t`.

* `edgeCapacity c X Y`, `cutCapacity c X`, `IsCut s t X`, `minCuts c s t`, `minCutValue c s t`: the
  model.
* `lemma_3_7_1`: the cut capacity function is submodular; `claim_3_7_cut_identity` is the identity
  in its proof.
* `paramCapacity c s t a b`: the network with capacities `a` on the edges that leave `s` and `b` on
  the edges that enter `t`. `lemma_3_7_2`, `theorem_3_7_1` and `theorem_3_7_2` concern this
  parametrized network. The edge from `s` to `t` belongs to both groups; its capacity is taken from
  `a`, as in the book's formula on p. 145.
* `minCutsIn M c s t`: minimum cuts after deleting the nodes outside `M`; `corollary_3_7_1_a`,
  `corollary_3_7_1_b`.
-/

namespace Topkis.NetworksPlanning

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

variable {N : Type*}

/-! ### The model -/

/-- The total capacity `c(X', X'')` of the edges from `X'` to `X''` (Topkis, p. 143). -/
def edgeCapacity (c : N → N → ℝ) (X Y : Finset N) : ℝ := ∑ x ∈ X, ∑ y ∈ Y, c x y

/-- A **cut**: a set of nodes that contains the source and not the sink (Topkis, p. 143). -/
def IsCut (s t : N) (X : Finset N) : Prop := s ∈ X ∧ t ∉ X

/-- The **cut capacity function** `f(X) = c(X, N \ X)` (Topkis, p. 143), defined for every set of
nodes. -/
def cutCapacity [Fintype N] [DecidableEq N] (c : N → N → ℝ) (X : Finset N) : ℝ :=
  edgeCapacity c X Xᶜ

/-- The collection of **minimum cuts** (Topkis, p. 143). -/
def minCuts [Fintype N] [DecidableEq N] (c : N → N → ℝ) (s t : N) : Set (Finset N) :=
  {X | IsCut s t X ∧ ∀ Y, IsCut s t Y → cutCapacity c X ≤ cutCapacity c Y}

/-- The minimum of the cut capacity function over all cuts. -/
noncomputable def minCutValue [Fintype N] [DecidableEq N] (c : N → N → ℝ) (s t : N) : ℝ :=
  sInf (cutCapacity c '' {X | IsCut s t X})

/-- The union and the intersection of two cuts are cuts: the cuts form a sublattice of the power
set (Topkis, p. 143). -/
theorem claim_3_7_cuts_sublattice [DecidableEq N] (s t : N) : IsSublattice {X | IsCut s t X} :=
  ⟨fun _ hX _ hY => ⟨Finset.mem_union_left _ hX.1, fun h =>
      (Finset.mem_union.1 h).elim hX.2 hY.2⟩,
    fun _ hX _ hY => ⟨Finset.mem_inter.2 ⟨hX.1, hY.1⟩, fun h => hX.2 (Finset.mem_inter.1 h).1⟩⟩

/-- There is a cut when the source and the sink are distinct. -/
theorem cuts_nonempty {s t : N} (hst : s ≠ t) : {X : Finset N | IsCut s t X}.Nonempty :=
  ⟨{s}, Finset.mem_singleton_self s, fun h => hst (Finset.mem_singleton.1 h).symm⟩

/-- The cut capacity as a sum over all edges. -/
theorem cutCapacity_eq_sum [Fintype N] [DecidableEq N] (c : N → N → ℝ) (X : Finset N) :
    cutCapacity c X = ∑ x, ∑ y, if x ∈ X ∧ y ∉ X then c x y else 0 := by
  have h : ∀ x, (∑ y, if x ∈ X ∧ y ∉ X then c x y else 0) =
      if x ∈ X then ∑ y ∈ Xᶜ, c x y else 0 := fun x => by
    by_cases hx : x ∈ X
    · simp only [hx, true_and, ↓reduceIte]
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
    · simp only [hx, false_and, ↓reduceIte, Finset.sum_const_zero]
  simp only [h]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rfl

/-- The capacity between two sets as a sum over all edges. -/
theorem edgeCapacity_eq_sum [Fintype N] [DecidableEq N] (c : N → N → ℝ) (X Y : Finset N) :
    edgeCapacity c X Y = ∑ x, ∑ y, if x ∈ X ∧ y ∈ Y then c x y else 0 := by
  have h : ∀ x, (∑ y, if x ∈ X ∧ y ∈ Y then c x y else 0) =
      if x ∈ X then ∑ y ∈ Y, c x y else 0 := fun x => by
    by_cases hx : x ∈ X
    · simp only [hx, true_and, ↓reduceIte]
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
    · simp only [hx, false_and, ↓reduceIte, Finset.sum_const_zero]
  simp only [h]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rfl

/-- The capacity between two sets is nonnegative. -/
theorem edgeCapacity_nonneg {c : N → N → ℝ} (hc : ∀ x y, 0 ≤ c x y) (X Y : Finset N) :
    0 ≤ edgeCapacity c X Y := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hc x y

/-- The set of minimum cuts as a set of maximizers. -/
theorem minCuts_eq_argmaxOn [Fintype N] [DecidableEq N] (c : N → N → ℝ) (s t : N) :
    minCuts c s t = argmaxOn (fun X => -cutCapacity c X) {X | IsCut s t X} :=
  Set.ext fun _ => and_congr_right fun _ => forall₂_congr fun _ _ => neg_le_neg_iff.symm

/-- There is a minimum cut. -/
theorem minCuts_nonempty [Fintype N] [DecidableEq N] (c : N → N → ℝ) {s t : N} (hst : s ≠ t) :
    (minCuts c s t).Nonempty := by
  obtain ⟨X, hX, h⟩ := Set.exists_min_image _ (cutCapacity c) (Set.toFinite _) (cuts_nonempty hst)
  exact ⟨X, hX, h⟩

/-- The minimum cut capacity is the capacity of each minimum cut. -/
theorem minCutValue_eq [Fintype N] [DecidableEq N] {c : N → N → ℝ} {s t : N} {X : Finset N}
    (hX : X ∈ minCuts c s t) : minCutValue c s t = cutCapacity c X :=
  IsLeast.csInf_eq ⟨⟨X, hX.1, rfl⟩, by rintro _ ⟨Y, hY, rfl⟩; exact hX.2 Y hY⟩

/-- The minimum cut capacity is the least capacity of a cut. -/
theorem minCutValue_isLeast [Fintype N] [DecidableEq N] (c : N → N → ℝ) {s t : N} (hst : s ≠ t) :
    IsLeast (cutCapacity c '' {X | IsCut s t X}) (minCutValue c s t) := by
  obtain ⟨X, hX⟩ := minCuts_nonempty c hst
  rw [minCutValue_eq hX]
  exact ⟨⟨X, hX.1, rfl⟩, by rintro _ ⟨Y, hY, rfl⟩; exact hX.2 Y hY⟩

/-! ### Lemma 3.7.1 -/

/-- The identity in the proof of Lemma 3.7.1 (Topkis, p. 144): for all sets of nodes `X`, `Y`,
`f(X) + f(Y) - f(X ∪ Y) - f(X ∩ Y) = c(X \ Y, Y \ X) + c(Y \ X, X \ Y)`. -/
theorem claim_3_7_cut_identity [Fintype N] [DecidableEq N] (c : N → N → ℝ) (X Y : Finset N) :
    cutCapacity c X + cutCapacity c Y - cutCapacity c (X ∪ Y) - cutCapacity c (X ∩ Y) =
      edgeCapacity c (X \ Y) (Y \ X) + edgeCapacity c (Y \ X) (X \ Y) := by
  simp only [cutCapacity_eq_sum, edgeCapacity_eq_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h1 : x ∈ X <;> by_cases h2 : x ∈ Y <;> by_cases h3 : y ∈ X <;> by_cases h4 : y ∈ Y <;>
    simp [h1, h2, h3, h4]

/-- **Lemma 3.7.1** (Topkis, p. 144): the cut capacity function is submodular. As noted on p. 143,
this holds on the collection of all subsets of nodes, not only on the cuts. -/
theorem lemma_3_7_1_univ [Fintype N] [DecidableEq N] {c : N → N → ℝ} (hc : ∀ x y, 0 ≤ c x y) :
    SubmodularOn (cutCapacity c) Set.univ := by
  rw [submodularOn_iff]
  intro X _ Y _
  have h := claim_3_7_cut_identity c X Y
  have h1 := edgeCapacity_nonneg hc (X \ Y) (Y \ X)
  have h2 := edgeCapacity_nonneg hc (Y \ X) (X \ Y)
  simp only [Finset.sup_eq_union, Finset.inf_eq_inter]
  linarith

/-- **Lemma 3.7.1** (Topkis, p. 144): the cut capacity function is submodular on the cuts. -/
theorem lemma_3_7_1 [Fintype N] [DecidableEq N] {c : N → N → ℝ} (hc : ∀ x y, 0 ≤ c x y)
    (s t : N) : SubmodularOn (cutCapacity c) {X | IsCut s t X} :=
  fun X _ Y _ => lemma_3_7_1_univ hc (Set.mem_univ X) (Set.mem_univ Y)

/-- The union and the intersection of two minimum cuts are minimum cuts (Ford and Fulkerson,
Shapley; Topkis, p. 144). -/
theorem claim_3_7_minCuts_sublattice [Fintype N] [DecidableEq N] {c : N → N → ℝ}
    (hc : ∀ x y, 0 ≤ c x y) (s t : N) : IsSublattice (minCuts c s t) := by
  rw [minCuts_eq_argmaxOn]
  exact theorem_2_7_1 (claim_3_7_cuts_sublattice s t) (lemma_3_7_1 hc s t)

/-- There are a greatest minimum cut and a least minimum cut (Topkis, p. 144). -/
theorem claim_3_7_minCuts_extremes [Fintype N] [DecidableEq N] {c : N → N → ℝ}
    (hc : ∀ x y, 0 ≤ c x y) {s t : N} (hst : s ≠ t) :
    (∃ X, IsGreatest (minCuts c s t) X) ∧ ∃ X, IsLeast (minCuts c s t) X := by
  rw [minCuts_eq_argmaxOn]
  exact corollary_2_7_1_a_greatest_least (claim_3_7_cuts_sublattice s t) (lemma_3_7_1 hc s t)
    (Set.toFinite _) (cuts_nonempty hst)

/-! ### Capacities at the source and at the sink as parameters -/

/-- The network with capacity `a y` on the edge from `s` to `y`, capacity `b x` on the edge from
`x ≠ s` to `t`, and the capacities `c` on all other edges (Topkis, p. 144: `a = c(s)`,
`b = c(t)`). -/
def paramCapacity [DecidableEq N] (c : N → N → ℝ) (s t : N) (a b : N → ℝ) (x y : N) : ℝ :=
  if x = s then a y else if y = t then b x else c x y

/-- The capacities of the parametrized network are nonnegative. -/
theorem paramCapacity_nonneg [DecidableEq N] {c : N → N → ℝ} (hc : ∀ x y, 0 ≤ c x y) (s t : N)
    {a b : N → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : N) : 0 ≤ paramCapacity c s t a b x y := by
  unfold paramCapacity
  split_ifs
  exacts [ha y, hb x, hc x y]

/-- Every network is of the parametrized form. -/
theorem paramCapacity_self [DecidableEq N] (c : N → N → ℝ) (s t : N) :
    paramCapacity c s t (c s) (fun x => c x t) = c := by
  ext x y
  unfold paramCapacity
  split_ifs with h1 h2
  · rw [h1]
  · rw [h2]
  · rfl

/-- The decomposition of the parametrized cut capacity in the proof of Lemma 3.7.2 (Topkis, p. 145):
`f(X, c(s), c(t)) = c({s}, N) - c({s}, X) + c(X \ {s}, N \ (X ∪ {t})) + c(X \ {s}, {t})`. -/
theorem claim_3_7_param_formula [Fintype N] [DecidableEq N] (c : N → N → ℝ) {s t : N}
    (a b : N → ℝ) {X : Finset N} (hX : IsCut s t X) :
    cutCapacity (paramCapacity c s t a b) X = ∑ y, a y - ∑ y ∈ X, a y +
      edgeCapacity c (X.erase s) (insert t X)ᶜ + ∑ x ∈ X.erase s, b x := by
  have h1 : cutCapacity (paramCapacity c s t a b) X = ∑ y ∈ Xᶜ, a y +
      ∑ x ∈ X.erase s, ∑ y ∈ Xᶜ, paramCapacity c s t a b x y := by
    rw [cutCapacity, edgeCapacity, ← Finset.add_sum_erase X _ hX.1]
    simp only [paramCapacity, ↓reduceIte]
  have h2 : ∀ x ∈ X.erase s, ∑ y ∈ Xᶜ, paramCapacity c s t a b x y =
      b x + ∑ y ∈ (insert t X)ᶜ, c x y := fun x hx => by
    have hxs := Finset.ne_of_mem_erase hx
    rw [Finset.compl_insert, ← Finset.add_sum_erase Xᶜ _ (Finset.mem_compl.2 hX.2)]
    simp only [paramCapacity, hxs, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun y hy => ?_
    simp only [Finset.ne_of_mem_erase hy, ↓reduceIte]
  have h3 := Finset.sum_add_sum_compl X a
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib, edgeCapacity]
  linarith

/-- **Lemma 3.7.2** (Topkis, p. 144): the parametrized cut capacity `f(X, c(s), c(t))` is submodular
in `(X, c(s), -c(t))` for `X` a cut. The variable is `p = (X, a, m)` with `c(s) = a` and
`c(t) = -m`. The signs of `a` and `m` are not needed. -/
theorem lemma_3_7_2 [Fintype N] [DecidableEq N] {c : N → N → ℝ} (hc : ∀ x y, 0 ≤ c x y)
    (s t : N) : SubmodularOn (fun p : Finset N × (N → ℝ) × (N → ℝ) =>
      cutCapacity (paramCapacity c s t p.2.1 (-p.2.2)) p.1) {p | IsCut s t p.1} := by
  rw [submodularOn_iff]
  rintro ⟨X, a, m⟩ hX ⟨Y, a', m'⟩ hY
  have hXs : s ∈ X := hX.1
  have hYs : s ∈ Y := hY.1
  have hXt : t ∉ X := hX.2
  have hYt : t ∉ Y := hY.2
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, cutCapacity_eq_sum, ← Finset.sum_add_distrib,
    Finset.sup_eq_union, Finset.inf_eq_inter]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  rcases eq_or_ne x s with rfl | hx
  · simp only [paramCapacity, ↓reduceIte, Finset.mem_union, Finset.mem_inter, hXs, hYs, true_or,
      true_and, Pi.sup_apply, Pi.inf_apply]
    by_cases h1 : y ∈ X <;> by_cases h2 : y ∈ Y <;>
      simp only [h1, h2, or_self, or_true, true_or, and_self, and_true, and_false,
        not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero, zero_add, le_refl,
        inf_le_left, inf_le_right]
    exact (max_add_min (a y) (a' y)).le
  · rcases eq_or_ne y t with rfl | hy
    · simp only [paramCapacity, hx, ↓reduceIte, Finset.mem_union, Finset.mem_inter, hXt, hYt,
        or_self, and_self, not_false_eq_true, and_true, Pi.neg_apply, Pi.sup_apply, Pi.inf_apply]
      by_cases h1 : x ∈ X <;> by_cases h2 : x ∈ Y <;>
        simp only [h1, h2, or_self, or_true, true_or, and_self, and_true, and_false, ↓reduceIte,
          add_zero, zero_add, le_refl, neg_le_neg_iff, le_sup_left, le_sup_right]
      have := max_add_min (m x) (m' x)
      linarith
    · simp only [paramCapacity, hx, hy, ↓reduceIte, Finset.mem_union, Finset.mem_inter]
      have := hc x y
      by_cases h1 : x ∈ X <;> by_cases h2 : x ∈ Y <;> by_cases h3 : y ∈ X <;>
        by_cases h4 : y ∈ Y <;> simp [h1, h2, h3, h4, this]

/-- The pairs of a cut and a parameter form a sublattice. -/
theorem cuts_param_sublattice [DecidableEq N] {Q : Type*} [Lattice Q] (s t : N) :
    IsSublattice {p : Finset N × Q | IsCut s t p.1} :=
  ⟨fun _ hp _ hq => (claim_3_7_cuts_sublattice s t).supClosed hp hq,
    fun _ hp _ hq => (claim_3_7_cuts_sublattice s t).infClosed hp hq⟩

/-- **Theorem 3.7.1** (Topkis, p. 145): the minimum cut capacity is submodular in `(c(s), -c(t))`.
The variable is `q = (a, m)` with `c(s) = a` and `c(t) = -m`. -/
theorem theorem_3_7_1 [Fintype N] [DecidableEq N] {c : N → N → ℝ} (hc : ∀ x y, 0 ≤ c x y)
    {s t : N} (hst : s ≠ t) : SubmodularOn (fun q : (N → ℝ) × (N → ℝ) =>
      minCutValue (paramCapacity c s t q.1 (-q.2)) s t) Set.univ := by
  rw [submodularOn_iff]
  rintro ⟨a, m⟩ - ⟨a', m'⟩ -
  obtain ⟨X, hX⟩ := minCuts_nonempty (paramCapacity c s t a (-m)) hst
  obtain ⟨Y, hY⟩ := minCuts_nonempty (paramCapacity c s t a' (-m')) hst
  have h := submodularOn_iff.1 (lemma_3_7_2 hc s t) (x := (X, a, m)) hX.1 (y := (Y, a', m')) hY.1
  have h1 := (minCutValue_isLeast (paramCapacity c s t (a ⊔ a') (-(m ⊔ m'))) hst).2
    ⟨X ⊔ Y, (claim_3_7_cuts_sublattice s t).supClosed hX.1 hY.1, rfl⟩
  have h2 := (minCutValue_isLeast (paramCapacity c s t (a ⊓ a') (-(m ⊓ m'))) hst).2
    ⟨X ⊓ Y, (claim_3_7_cuts_sublattice s t).infClosed hX.1 hY.1, rfl⟩
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk] at h ⊢
  rw [minCutValue_eq hX, minCutValue_eq hY]
  linarith

/-- Two edges that leave the source are substitutes (Topkis, p. 145): the minimum cut capacity,
which is the value of a maximum flow (`claim_3_7_max_flow_min_cut`), has decreasing differences in
each pair of distinct components of `c(s)`. -/
theorem claim_3_7_source_substitutes [Fintype N] [DecidableEq N] {c : N → N → ℝ}
    (hc : ∀ x y, 0 ≤ c x y) {s t : N} (hst : s ≠ t) (b : N → ℝ) :
    DecreasingDiffPiOn (fun a : N → ℝ => minCutValue (paramCapacity c s t a b) s t) Set.univ := by
  have h0 : SubmodularOn (fun a : N → ℝ => minCutValue (paramCapacity c s t a b) s t)
      Set.univ := by
    refine submodularOn_iff.2 fun a _ a' _ => ?_
    have h := submodularOn_iff.1 (theorem_3_7_1 hc hst) (Set.mem_univ (a, -b))
      (Set.mem_univ (a', -b))
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_idem, inf_idem, neg_neg] at h
    exact h
  exact theorem_2_6_1_submodular h0

/-- Two edges that enter the sink are substitutes (Topkis, p. 145): the minimum cut capacity has
decreasing differences in each pair of distinct components of `c(t)`. -/
theorem claim_3_7_sink_substitutes [Fintype N] [DecidableEq N] {c : N → N → ℝ}
    (hc : ∀ x y, 0 ≤ c x y) {s t : N} (hst : s ≠ t) (a : N → ℝ) :
    DecreasingDiffPiOn (fun b : N → ℝ => minCutValue (paramCapacity c s t a b) s t) Set.univ := by
  have h0 : SubmodularOn (fun b : N → ℝ => minCutValue (paramCapacity c s t a b) s t)
      Set.univ := by
    refine submodularOn_iff.2 fun b _ b' _ => ?_
    have h := submodularOn_iff.1 (theorem_3_7_1 hc hst) (Set.mem_univ (a, -b))
      (Set.mem_univ (a, -b'))
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_idem, inf_idem, neg_neg, neg_sup, neg_inf] at h
    linarith
  exact theorem_2_6_1_submodular h0

/-- An edge that leaves the source and an edge that enters the sink are complements (Topkis,
p. 145): the minimum cut capacity has increasing differences in `(c(s), c(t))`. -/
theorem claim_3_7_source_sink_complements [Fintype N] [DecidableEq N] {c : N → N → ℝ}
    (hc : ∀ x y, 0 ≤ c x y) {s t : N} (hst : s ≠ t) :
    IncreasingDiffOn (fun a b : N → ℝ => minCutValue (paramCapacity c s t a b) s t) Set.univ := by
  intro a a' b b' ha hb _ _ _ _
  have h := submodularOn_iff.1 (theorem_3_7_1 hc hst) (Set.mem_univ (a, -b))
    (Set.mem_univ (a', -b'))
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 ha, inf_eq_left.2 ha,
    sup_eq_left.2 (neg_le_neg hb), inf_eq_right.2 (neg_le_neg hb), neg_neg] at h
  linarith

/-- **Theorem 3.7.2** (Topkis, p. 145): the collection of minimum cuts is nonempty, increasing in
`c(s)` and decreasing in `c(t)`. The variable is `q = (a, m)` with `c(s) = a` and `c(t) = -m`. -/
theorem theorem_3_7_2 [Fintype N] [DecidableEq N] {c : N → N → ℝ} (hc : ∀ x y, 0 ≤ c x y)
    {s t : N} (hst : s ≠ t) :
    (∀ a b : N → ℝ, (minCuts (paramCapacity c s t a b) s t).Nonempty) ∧
      IncreasingCorrOn (fun q : (N → ℝ) × (N → ℝ) =>
        minCuts (paramCapacity c s t q.1 (-q.2)) s t) Set.univ := by
  refine ⟨fun a b => minCuts_nonempty _ hst, fun q _ q' _ hq => ?_⟩
  have h := theorem_2_8_2_min (f := fun (X : Finset N) (q : (N → ℝ) × (N → ℝ)) =>
    cutCapacity (paramCapacity c s t q.1 (-q.2)) X)
    (cuts_param_sublattice (Q := (N → ℝ) × (N → ℝ)) s t) (lemma_3_7_2 hc s t)
  exact h (minCuts_nonempty _ hst) (minCuts_nonempty _ hst) hq

/-- **Theorem 3.7.2** (Topkis, p. 145) for each group of capacities on its own. -/
theorem theorem_3_7_2_separate [Fintype N] [DecidableEq N] {c : N → N → ℝ}
    (hc : ∀ x y, 0 ≤ c x y) {s t : N} (hst : s ≠ t) (a b : N → ℝ) :
    IncreasingCorrOn (fun a' => minCuts (paramCapacity c s t a' b) s t) Set.univ ∧
      DecreasingCorrOn (fun b' => minCuts (paramCapacity c s t a b') s t) Set.univ := by
  constructor
  · intro a₁ _ a₂ _ h
    have := (theorem_3_7_2 hc hst).2 (Set.mem_univ (a₁, -b)) (Set.mem_univ (a₂, -b)) ⟨h, le_rfl⟩
    simpa only [neg_neg] using this
  · intro b₁ _ b₂ _ h
    have := (theorem_3_7_2 hc hst).2 (Set.mem_univ (a, -b₂)) (Set.mem_univ (a, -b₁))
      ⟨le_rfl, neg_le_neg h⟩
    simpa only [neg_neg] using this

/-- **Theorem 3.7.2** (Topkis, p. 145) for two networks: if the capacities of the edges that leave
the source are larger in the second network, those of the other edges that enter the sink are
smaller, and all other capacities agree, then the minimum cuts are larger. -/
theorem theorem_3_7_2_networks [Fintype N] [DecidableEq N] {c c' : N → N → ℝ}
    (hc : ∀ x y, 0 ≤ c x y) {s t : N} (hst : s ≠ t) (h1 : ∀ y, c s y ≤ c' s y)
    (h2 : ∀ x, x ≠ s → c' x t ≤ c x t) (h3 : ∀ x y, x ≠ s → y ≠ t → c' x y = c x y) :
    InducedLE (minCuts c s t) (minCuts c' s t) := by
  have e1 : paramCapacity c s t (c s) (- -fun x => if x = s then 0 else c x t) = c := by
    ext x y
    simp only [paramCapacity, neg_neg]
    split_ifs with h4 h5
    · rw [h4]
    · rw [h5]
    · rfl
  have e2 : paramCapacity c s t (c' s) (- -fun x => if x = s then 0 else c' x t) = c' := by
    ext x y
    simp only [paramCapacity, neg_neg]
    split_ifs with h4 h5
    · rw [h4]
    · rw [h5]
    · exact (h3 x y h4 h5).symm
  have h := (theorem_3_7_2 hc hst).2
    (Set.mem_univ (c s, -fun x => if x = s then 0 else c x t))
    (Set.mem_univ (c' s, -fun x => if x = s then 0 else c' x t)) ⟨h1, neg_le_neg fun x => by
      dsimp only
      split_ifs with h4
      · exact le_rfl
      · exact h2 x h4⟩
  dsimp only at h
  rwa [e1, e2] at h

/-! ### Deleting a node -/

/-- The minimum cuts of the network that is left when the nodes outside `M` are deleted (Topkis,
p. 146): the cuts `X ⊆ M` that minimize `c(X, M \ X)`. -/
def minCutsIn [DecidableEq N] (M : Finset N) (c : N → N → ℝ) (s t : N) : Set (Finset N) :=
  {X | (X ⊆ M ∧ IsCut s t X) ∧
    ∀ Y, Y ⊆ M → IsCut s t Y → edgeCapacity c X (M \ X) ≤ edgeCapacity c Y (M \ Y)}

/-- `minCutsIn M` describes the network whose set of nodes is the subtype `M`. -/
theorem claim_3_7_deleted_network [DecidableEq N] {M : Finset N} (c : N → N → ℝ) {s t : N}
    (hs : s ∈ M) (ht : t ∈ M) (X : Finset M) :
    X ∈ minCuts (fun x y : M => c x y) ⟨s, hs⟩ ⟨t, ht⟩ ↔
      X.map (Function.Embedding.subtype _) ∈ minCutsIn M c s t := by
  have hcap : ∀ X : Finset M, cutCapacity (fun x y : M => c x y) X =
      edgeCapacity c (X.map (Function.Embedding.subtype _))
        (M \ X.map (Function.Embedding.subtype _)) := fun X => by
    have h1 : M \ X.map (Function.Embedding.subtype _) =
        Xᶜ.map (Function.Embedding.subtype _) := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_map, Finset.mem_compl,
        Function.Embedding.subtype_apply, Subtype.exists, exists_and_right, exists_eq_right]
      constructor
      · rintro ⟨h2, h3⟩
        exact ⟨h2, fun h4 => h3 ⟨h2, h4⟩⟩
      · rintro ⟨h2, h3⟩
        exact ⟨h2, fun ⟨_, h4⟩ => h3 h4⟩
    rw [h1]
    simp only [cutCapacity, edgeCapacity, Finset.sum_map, Function.Embedding.subtype_apply]
  have hcut : ∀ X : Finset M, IsCut (⟨s, hs⟩ : M) ⟨t, ht⟩ X ↔
      IsCut s t (X.map (Function.Embedding.subtype _)) := fun X => by
    simp [IsCut, hs, ht]
  have hsub : ∀ X : Finset M, X.map (Function.Embedding.subtype _) ⊆ M := fun X y hy => by
    obtain ⟨z, -, rfl⟩ := Finset.mem_map.1 hy
    exact z.2
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨hsub X, (hcut X).1 h1⟩, fun Y hY hYc => ?_⟩
    obtain ⟨Z, rfl⟩ : ∃ Z : Finset M, Z.map (Function.Embedding.subtype _) = Y :=
      ⟨Y.subtype _, by
        rw [Finset.subtype_map]
        exact Finset.filter_true_of_mem fun y hy => hY hy⟩
    rw [← hcap, ← hcap]
    exact h2 Z ((hcut Z).2 hYc)
  · rintro ⟨⟨-, h1⟩, h2⟩
    refine ⟨(hcut X).2 h1, fun Y hY => ?_⟩
    rw [hcap, hcap]
    exact h2 _ (hsub Y) ((hcut Y).1 hY)

/-- With all nodes present there is no change. -/
theorem minCutsIn_univ [Fintype N] [DecidableEq N] (c : N → N → ℝ) (s t : N) :
    minCutsIn Finset.univ c s t = minCuts c s t := by
  ext X
  simp only [minCutsIn, minCuts, cutCapacity, Finset.subset_univ, true_and, true_implies,
    Set.mem_ofPred_eq, Finset.compl_eq_univ_sdiff]

/-- The capacity of a set without the node `z` before and after deleting `z`. -/
theorem cutCapacity_erase_notMem [Fintype N] [DecidableEq N] (c : N → N → ℝ) {z : N}
    {X : Finset N} (hz : z ∉ X) :
    cutCapacity c X = edgeCapacity c X (Finset.univ.erase z \ X) + ∑ x ∈ X, c x z := by
  have h : Xᶜ = insert z (Finset.univ.erase z \ X) := by
    ext y
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase,
      Finset.mem_univ, and_true]
    constructor
    · intro h
      rcases eq_or_ne y z with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨h1, h⟩
    · rintro (rfl | h)
      · exact hz
      · exact h.2
  rw [cutCapacity, edgeCapacity, h, edgeCapacity, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_insert (by simp), add_comm]

/-- The capacity of a set with the node `z` added, and of the set after deleting `z`. -/
theorem cutCapacity_insert [Fintype N] [DecidableEq N] (c : N → N → ℝ) {z : N} {X : Finset N}
    (hz : z ∉ X) :
    cutCapacity c (insert z X) =
      edgeCapacity c X (Finset.univ.erase z \ X) + ∑ y ∈ (insert z X)ᶜ, c z y := by
  have h : (insert z X)ᶜ = Finset.univ.erase z \ X := by
    ext y
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase,
      Finset.mem_univ, and_true, not_or]
  rw [cutCapacity, edgeCapacity, Finset.sum_insert hz, h, edgeCapacity, add_comm]

/-- **Corollary 3.7.1(a)** (Topkis, p. 146): if `z` is a node other than the source and the sink
into which only edges from the source have positive capacity, then the collection of minimum cuts
decreases as `z` is deleted from the network. -/
theorem corollary_3_7_1_a [Fintype N] [DecidableEq N] {c : N → N → ℝ} (hc : ∀ x y, 0 ≤ c x y)
    {s t z : N} (hz : ∀ x, x ≠ s → c x z = 0) :
    InducedLE (minCutsIn (Finset.univ.erase z) c s t) (minCuts c s t) := by
  have hcap : ∀ X, IsCut s t X → z ∉ X →
      cutCapacity c X = edgeCapacity c X (Finset.univ.erase z \ X) + c s z := fun X hX hzX => by
    rw [cutCapacity_erase_notMem c hzX,
      Finset.sum_eq_single_of_mem s hX.1 fun x _ hx => hz x hx]
  have hsub : ∀ X : Finset N, X ⊆ Finset.univ.erase z ↔ z ∉ X := fun X => by
    rw [Finset.subset_erase]
    exact and_iff_right (Finset.subset_univ X)
  rintro X ⟨⟨hXM, hX⟩, hXmin⟩ Y ⟨hY, hYmin⟩
  have hzX := (hsub X).1 hXM
  have hzI : z ∉ X ∩ Y := fun h => hzX (Finset.mem_inter.1 h).1
  have hI := (claim_3_7_cuts_sublattice s t).infClosed hX hY
  have hU := (claim_3_7_cuts_sublattice s t).supClosed hX hY
  have h1 := submodularOn_iff.1 (lemma_3_7_1_univ hc) (Set.mem_univ X) (Set.mem_univ Y)
  have h2 := hXmin _ ((hsub _).2 hzI) hI
  have h3 := hYmin _ hU
  have h4 := hcap X hX hzX
  have h5 := hcap _ hI hzI
  simp only [Finset.sup_eq_union, Finset.inf_eq_inter] at h1 h2 h3 h5 hI hU ⊢
  exact ⟨⟨⟨(hsub _).2 hzI, hI⟩, fun Z hZ hZc => by linarith [hXmin Z hZ hZc]⟩,
    hU, fun Z hZ => by linarith [hYmin Z hZ]⟩

/-- The comparison behind Corollary 3.7.1(b): if only the edge from `z` to the sink has positive
capacity among the edges that leave `z`, then the minimum cuts lie below the minimum cuts of the
network without `z` with the node `z` added to them. -/
theorem corollary_3_7_1_b_added [Fintype N] [DecidableEq N] {c : N → N → ℝ}
    (hc : ∀ x y, 0 ≤ c x y) {s t z : N} (hzs : z ≠ s) (hzt : z ≠ t)
    (hz : ∀ x, x ≠ t → c z x = 0) :
    InducedLE (minCuts c s t) (insert z '' minCutsIn (Finset.univ.erase z) c s t) := by
  have hcap : ∀ X, IsCut s t X → z ∉ X →
      cutCapacity c (insert z X) = edgeCapacity c X (Finset.univ.erase z \ X) + c z t :=
    fun X hX hzX => by
      rw [cutCapacity_insert c hzX, Finset.sum_eq_single_of_mem t (by
        simp only [Finset.mem_compl, Finset.mem_insert, not_or]
        exact ⟨hzt.symm, hX.2⟩) fun x _ hx => hz x hx]
  have hsub : ∀ X : Finset N, X ⊆ Finset.univ.erase z ↔ z ∉ X := fun X => by
    rw [Finset.subset_erase]
    exact and_iff_right (Finset.subset_univ X)
  have hins : ∀ X, IsCut s t X → IsCut s t (insert z X) := fun X hX =>
    ⟨Finset.mem_insert_of_mem hX.1, fun h => (Finset.mem_insert.1 h).elim hzt.symm hX.2⟩
  rintro Y ⟨hY, hYmin⟩ _ ⟨X, ⟨⟨hXM, hX⟩, hXmin⟩, rfl⟩
  have hzX := (hsub X).1 hXM
  have hI := (claim_3_7_cuts_sublattice s t).infClosed hY (hins X hX)
  have hU := (claim_3_7_cuts_sublattice s t).supClosed hY (hins X hX)
  have h1 := submodularOn_iff.1 (lemma_3_7_1_univ hc) (Set.mem_univ Y) (Set.mem_univ (insert z X))
  simp only [Finset.sup_eq_union, Finset.inf_eq_inter] at h1 hI hU ⊢
  have hzU : z ∈ Y ∪ insert z X := Finset.mem_union_right _ (Finset.mem_insert_self z X)
  have hE : IsCut s t ((Y ∪ insert z X).erase z) :=
    ⟨Finset.mem_erase.2 ⟨hzs.symm, hU.1⟩, fun h => hU.2 (Finset.mem_of_mem_erase h)⟩
  have h2 := hcap X hX hzX
  have h3 := hcap _ hE (Finset.notMem_erase z _)
  rw [Finset.insert_erase hzU] at h3
  have h4 := hXmin _ ((hsub _).2 (Finset.notMem_erase z _)) hE
  have h5 := hYmin _ hI
  exact ⟨⟨hI, fun Z hZ => by linarith [hYmin Z hZ]⟩, _, ⟨⟨(hsub _).2 (Finset.notMem_erase z _), hE⟩,
    fun Z hZ hZc => by linarith [hXmin Z hZ hZc]⟩, Finset.insert_erase hzU⟩

/-- **Corollary 3.7.1(b)** (Topkis, p. 146), corrected: if `z` is a node other than the source and
the sink such that only the edge from `z` to the sink has positive capacity among the edges that
leave `z`, then the collection of minimum cuts, with `z` removed from each, increases as `z` is
deleted from the network. Without the removal of `z` the statement is false:
`corollary_3_7_1_b_printed_false`. -/
theorem corollary_3_7_1_b [Fintype N] [DecidableEq N] {c : N → N → ℝ} (hc : ∀ x y, 0 ≤ c x y)
    {s t z : N} (hzs : z ≠ s) (hzt : z ≠ t) (hz : ∀ x, x ≠ t → c z x = 0) :
    InducedLE ((fun X => X.erase z) '' minCuts c s t)
      (minCutsIn (Finset.univ.erase z) c s t) := by
  rintro _ ⟨Y, hY, rfl⟩ X hX
  have hzX : z ∉ X := fun h => Finset.notMem_erase z _ (hX.1.1 h)
  obtain ⟨h1, Z, hZ, hZe⟩ := corollary_3_7_1_b_added hc hzs hzt hz hY ⟨X, hX, rfl⟩
  have hzZ : z ∉ Z := fun h => Finset.notMem_erase z _ (hZ.1.1 h)
  constructor
  · refine ⟨_, h1, ?_⟩
    ext y
    simp only [Finset.inf_eq_inter, Finset.mem_erase, Finset.mem_inter, Finset.mem_insert]
    tauto
  · have : Y.erase z ⊔ X = Z := by
      rw [← Finset.erase_insert hzZ, hZe]
      ext y
      simp only [Finset.sup_eq_union, Finset.mem_erase, Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact ⟨h.1, Or.inl h.2⟩
        · exact ⟨fun e => hzX (e ▸ h), Or.inr (Or.inr h)⟩
      · rintro ⟨h, h' | h' | h'⟩
        · exact Or.inl ⟨h, h'⟩
        · exact absurd h' h
        · exact Or.inr h'
    rwa [this]

/-- **Corollary 3.7.1(b) is false as printed** (Topkis, p. 146). In the network with nodes `0` (the
source), `1` and `2` (the sink) whose only edge of positive capacity goes from `0` to `1`, the only
minimum cut is `{0, 1}`. After node `1` is deleted the only cut is `{0}`, which is smaller. -/
theorem corollary_3_7_1_b_printed_false :
    ¬∀ (c : Fin 3 → Fin 3 → ℝ), (∀ x y, 0 ≤ c x y) → (∀ x, x ≠ 2 → c 1 x = 0) →
      InducedLE (minCuts c 0 2) (minCutsIn (Finset.univ.erase 1) c 0 2) := by
  intro h
  have h1 := h (fun x y => if x = 0 ∧ y = 1 then 1 else 0)
    (fun x y => by split_ifs <;> norm_num) (fun x _ => by simp)
  have hA : ({0, 1} : Finset (Fin 3)) ∈
      minCuts (fun x y : Fin 3 => if x = 0 ∧ y = 1 then (1 : ℝ) else 0) 0 2 := by
    refine ⟨⟨by decide, by decide⟩, fun Y _ => ?_⟩
    have : cutCapacity (fun x y : Fin 3 => if x = 0 ∧ y = 1 then (1 : ℝ) else 0) {0, 1} = 0 := by
      rw [cutCapacity_eq_sum]
      simp [Fin.sum_univ_three]
    rw [this]
    exact edgeCapacity_nonneg (fun x y => by split_ifs <;> norm_num) _ _
  have hB : ({0} : Finset (Fin 3)) ∈ minCutsIn (Finset.univ.erase 1)
      (fun x y : Fin 3 => if x = 0 ∧ y = 1 then (1 : ℝ) else 0) 0 2 := by
    refine ⟨⟨by decide, by decide, by decide⟩, fun Y hY hYc => ?_⟩
    have : Y = {0} := by
      ext y
      have h2 : (1 : Fin 3) ∉ Y := fun h => Finset.notMem_erase 1 _ (hY h)
      have h3 := hYc.1
      have h4 := hYc.2
      fin_cases y <;> simp_all
    rw [this]
  have h2 := (h1 hA hB).2.1.1 (Finset.mem_union_left _
    (by decide : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))))
  exact Finset.notMem_erase 1 _ h2

end Topkis.NetworksPlanning
