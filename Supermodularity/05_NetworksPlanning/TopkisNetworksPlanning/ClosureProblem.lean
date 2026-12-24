/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Data.Fintype.Sum
import TopkisNetworksPlanning.CutCapacity
import TopkisSupermodularFunctions.Algebra

/-!
# Maximum closures and the selection network

Topkis, *Supermodularity and Complementarity*, Section 3.7.2, pp. 146-148.

* `IsClosure A X`, `closureWeight w X`, `maxClosures A w`, `maxClosureWeight A w`: the maximum
  closure problem in a network with nodes `V`, edge relation `A` and node weights `w`.
* `addSource X`, `selectionNetwork r b`: the capacitated network on `V` with an additional source
  and an additional sink, used for closures (with `b = closureCost A γ`) and for the selection
  problem of Section 3.7.3 (with the costs `b` of that problem). The nodes are `V ⊕ Bool`; the
  source is `Sum.inr false` and the sink `Sum.inr true`.
* `selectionProfit r b X`: the profit `F(X)` of the selection problem; `selection_cut_capacity` is
  equation (3.7.1).
* `lemma_3_7_3_a`, `lemma_3_7_3_b`, `lemma_3_7_3_c`, `theorem_3_7_3`, `theorem_3_7_4`.
-/

namespace Topkis.NetworksPlanning

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

variable {V : Type*}

/-! ### Closures -/

/-- A **closure** in the network with edge relation `A`: a set of nodes that contains the end of
each edge that starts in it (Topkis, p. 146). -/
def IsClosure (A : V → V → Prop) (X : Finset V) : Prop := ∀ x ∈ X, ∀ y, A x y → y ∈ X

/-- The weight `w(X)` of a set of nodes (Topkis, p. 146). -/
def closureWeight (w : V → ℝ) (X : Finset V) : ℝ := ∑ x ∈ X, w x

/-- The collection of **maximum closures** (Topkis, p. 146). -/
def maxClosures (A : V → V → Prop) (w : V → ℝ) : Set (Finset V) :=
  argmaxOn (closureWeight w) {X | IsClosure A X}

/-- The maximum weight of a closure. -/
noncomputable def maxClosureWeight (A : V → V → Prop) (w : V → ℝ) : ℝ :=
  sSup (closureWeight w '' {X | IsClosure A X})

/-- The empty set is a closure. -/
theorem isClosure_empty (A : V → V → Prop) : IsClosure A ∅ := fun _ h =>
  absurd h (Finset.notMem_empty _)

/-- The union and the intersection of two closures are closures (Topkis, p. 146). -/
theorem claim_3_7_closures_sublattice [DecidableEq V] (A : V → V → Prop) :
    IsSublattice {X | IsClosure A X} := by
  constructor
  · intro X hX Y hY x hx y hxy
    rcases Finset.mem_union.1 hx with h | h
    · exact Finset.mem_union_left _ (hX x h y hxy)
    · exact Finset.mem_union_right _ (hY x h y hxy)
  · intro X hX Y hY x hx y hxy
    have h := Finset.mem_inter.1 hx
    exact Finset.mem_inter.2 ⟨hX x h.1 y hxy, hY x h.2 y hxy⟩

/-- There is a maximum closure. -/
theorem maxClosures_nonempty [Finite V] (A : V → V → Prop) (w : V → ℝ) :
    (maxClosures A w).Nonempty := by
  have := Fintype.ofFinite V
  obtain ⟨X, hX, h⟩ := Set.exists_max_image {X | IsClosure A X} (closureWeight w) (Set.toFinite _)
    ⟨∅, isClosure_empty A⟩
  exact ⟨X, hX, h⟩

/-- The maximum weight is the weight of each maximum closure. -/
theorem maxClosureWeight_eq {A : V → V → Prop} {w : V → ℝ} {X : Finset V}
    (hX : X ∈ maxClosures A w) : maxClosureWeight A w = closureWeight w X :=
  IsGreatest.csSup_eq ⟨⟨X, hX.1, rfl⟩, by rintro _ ⟨Y, hY, rfl⟩; exact hX.2 Y hY⟩

/-- The maximum weight of a closure is attained. -/
theorem maxClosureWeight_isGreatest [Finite V] (A : V → V → Prop) (w : V → ℝ) :
    IsGreatest (closureWeight w '' {X | IsClosure A X}) (maxClosureWeight A w) := by
  obtain ⟨X, hX⟩ := maxClosures_nonempty A w
  rw [maxClosureWeight_eq hX]
  exact ⟨⟨X, hX.1, rfl⟩, by rintro _ ⟨Y, hY, rfl⟩; exact hX.2 Y hY⟩

/-! ### The selection problem and its network -/

/-- The **profit** `F(X)` of the selection problem (Topkis, p. 148): the returns `r` of the selected
activities minus the costs `b x y` for `x` selected and `y` not selected. -/
def selectionProfit [Fintype V] [DecidableEq V] (r : V → ℝ) (b : V → V → ℝ) (X : Finset V) : ℝ :=
  ∑ x ∈ X, r x - edgeCapacity b X Xᶜ

/-- The **corresponding capacitated network** (Topkis, pp. 147-148): capacity `r x` from the source
to `x` if `r x > 0`, capacity `-r x` from `x` to the sink if `r x < 0`, capacity `b x y` between the
nodes of `V`, and capacity `0` on the other edges. -/
noncomputable def selectionNetwork (r : V → ℝ) (b : V → V → ℝ) : V ⊕ Bool → V ⊕ Bool → ℝ
  | Sum.inr false, Sum.inl x => if 0 < r x then r x else 0
  | Sum.inl x, Sum.inr true => if r x < 0 then -r x else 0
  | Sum.inl x, Sum.inl y => b x y
  | _, _ => 0

/-- The set `X ∪ {s}` of nodes of the corresponding network. -/
def addSource [DecidableEq V] (X : Finset V) : Finset (V ⊕ Bool) :=
  insert (Sum.inr false) (X.map Function.Embedding.inl)

/-- The nodes of `V` in `X ∪ {s}`. -/
theorem inl_mem_addSource [DecidableEq V] {X : Finset V} {x : V} :
    (Sum.inl x : V ⊕ Bool) ∈ addSource X ↔ x ∈ X := by
  simp [addSource]

/-- The source is in `X ∪ {s}`. -/
theorem source_mem_addSource [DecidableEq V] (X : Finset V) :
    (Sum.inr false : V ⊕ Bool) ∈ addSource X := Finset.mem_insert_self _ _

/-- The sink is not in `X ∪ {s}`. -/
theorem sink_notMem_addSource [DecidableEq V] (X : Finset V) :
    (Sum.inr true : V ⊕ Bool) ∉ addSource X := by
  simp [addSource]

/-- `X ∪ {s}` is a cut. -/
theorem addSource_isCut [DecidableEq V] (X : Finset V) :
    IsCut (Sum.inr false : V ⊕ Bool) (Sum.inr true) (addSource X) :=
  ⟨source_mem_addSource X, sink_notMem_addSource X⟩

/-- Each cut is `X ∪ {s}` for some set `X` of nodes of `V`. -/
theorem cut_eq_addSource [Finite V] [DecidableEq V] {Z : Finset (V ⊕ Bool)}
    (hZ : IsCut (Sum.inr false) (Sum.inr true) Z) : ∃ X : Finset V, Z = addSource X := by
  have := Fintype.ofFinite V
  refine ⟨Finset.univ.filter fun x => Sum.inl x ∈ Z, ?_⟩
  ext z
  rcases z with x | (_ | _)
  · rw [inl_mem_addSource, Finset.mem_filter]
    exact (and_iff_right (Finset.mem_univ x)).symm
  · exact iff_of_true hZ.1 (source_mem_addSource _)
  · exact iff_of_false hZ.2 (sink_notMem_addSource _)

/-- The capacities of the corresponding network are nonnegative. -/
theorem selectionNetwork_nonneg {r : V → ℝ} {b : V → V → ℝ} (hb : ∀ x y, 0 ≤ b x y) :
    ∀ x y, 0 ≤ selectionNetwork r b x y := by
  rintro (x | (_ | _)) (y | (_ | _)) <;> simp only [selectionNetwork, le_refl]
  · exact hb x y
  · split_ifs with h
    · linarith
    · exact le_rfl
  · split_ifs with h
    · exact h.le
    · exact le_rfl

/-- **Equation (3.7.1)** (Topkis, p. 148), first expression: the capacity of the cut `X ∪ {s}`. -/
theorem claim_3_7_equation_1_sums [Fintype V] [DecidableEq V] (r : V → ℝ) (b : V → V → ℝ)
    (X : Finset V) : cutCapacity (selectionNetwork r b) (addSource X) =
      ∑ x ∈ Xᶜ with 0 < r x, r x + ∑ x ∈ X with r x < 0, -r x + edgeCapacity b X Xᶜ := by
  have h1 : ∑ x ∈ Xᶜ with 0 < r x, r x = ∑ x, if x ∉ X then if 0 < r x then r x else 0 else 0 := by
    simp only [← Finset.mem_compl]
    rw [Finset.sum_filter, Finset.sum_ite_mem, Finset.univ_inter]
  have h2 : ∑ x ∈ X with r x < 0, -r x = ∑ x, if x ∈ X then if r x < 0 then -r x else 0 else 0 := by
    rw [Finset.sum_filter, Finset.sum_ite_mem, Finset.univ_inter]
  rw [h1, h2, edgeCapacity_eq_sum, cutCapacity_eq_sum, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, inl_mem_addSource, source_mem_addSource,
    sink_notMem_addSource, selectionNetwork, Finset.mem_compl, not_true_eq_false, not_false_eq_true,
    and_true, true_and, and_false, false_and, ↓reduceIte, Finset.sum_add_distrib,
    Finset.sum_const_zero, add_zero, zero_add, ite_self]
  ring

/-- **Equation (3.7.1)** (Topkis, p. 148): the capacity of the cut `X ∪ {s}` is the sum of the
positive returns minus the profit `F(X)`. -/
theorem claim_3_7_equation_1 [Fintype V] [DecidableEq V] (r : V → ℝ) (b : V → V → ℝ)
    (X : Finset V) : cutCapacity (selectionNetwork r b) (addSource X) =
      ∑ x with 0 < r x, r x - selectionProfit r b X := by
  rw [claim_3_7_equation_1_sums, selectionProfit]
  have h1 : ∑ x with 0 < r x, r x = ∑ x ∈ X with 0 < r x, r x + ∑ x ∈ Xᶜ with 0 < r x, r x := by
    simp only [Finset.sum_filter]
    exact (Finset.sum_add_sum_compl X _).symm
  have h2 : ∑ x ∈ X, r x = ∑ x ∈ X with 0 < r x, r x - ∑ x ∈ X with r x < 0, -r x := by
    simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases lt_trichotomy (r x) 0 with h | h | h
    · simp [h, h.le]
    · simp [h]
    · simp [h, not_lt.2 h.le]
  rw [h1, h2]
  ring

/-! ### Lemma 3.7.3 -/

open Classical in
/-- The capacities between the nodes of `V` in Picard's construction (Topkis, p. 147): `γ` on the
edges in `A` and `0` on the others. -/
noncomputable def closureCost (A : V → V → Prop) (γ : ℝ) (x y : V) : ℝ := if A x y then γ else 0

/-- The capacities `closureCost A γ` are nonnegative. -/
theorem closureCost_nonneg (A : V → V → Prop) {γ : ℝ} (hγ : 0 ≤ γ) (x y : V) :
    0 ≤ closureCost A γ x y := by
  unfold closureCost
  split_ifs
  exacts [hγ, le_rfl]

/-- No edge leaves a closure. -/
theorem closureCost_closure [Fintype V] [DecidableEq V] {A : V → V → Prop} (γ : ℝ) {X : Finset V}
    (hX : IsClosure A X) : edgeCapacity (closureCost A γ) X Xᶜ = 0 :=
  Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => by
    have : ¬A x y := fun h => Finset.mem_compl.1 hy (hX x hx y h)
    simp only [closureCost, this, ↓reduceIte]

/-- **Lemma 3.7.3(b)** (Topkis, p. 147): if `X` is a closure, then the capacity of the cut `X ∪ {s}`
in the corresponding network is the sum of the positive weights minus `w(X)`. -/
theorem lemma_3_7_3_b [Fintype V] [DecidableEq V] {A : V → V → Prop} (w : V → ℝ) (γ : ℝ)
    {X : Finset V} (hX : IsClosure A X) :
    cutCapacity (selectionNetwork w (closureCost A γ)) (addSource X) =
      ∑ x with 0 < w x, w x - closureWeight w X := by
  rw [claim_3_7_equation_1, selectionProfit, closureCost_closure γ hX, sub_zero, closureWeight]

/-- **Lemma 3.7.3(a)** (Topkis, p. 147): for `γ > ∑ abs (w x)`, a set `X` of nodes is a closure if
and only if the capacity of the cut `X ∪ {s}` in the corresponding network is less than `γ`. -/
theorem lemma_3_7_3_a [Fintype V] [DecidableEq V] (A : V → V → Prop) {w : V → ℝ} {γ : ℝ}
    (hγ : ∑ x, |w x| < γ) (X : Finset V) :
    IsClosure A X ↔ cutCapacity (selectionNetwork w (closureCost A γ)) (addSource X) < γ := by
  have hγ0 : 0 ≤ γ := (Finset.sum_nonneg fun x _ => abs_nonneg (w x)).trans hγ.le
  rw [claim_3_7_equation_1_sums]
  constructor
  · intro hX
    rw [closureCost_closure γ hX, add_zero]
    refine lt_of_le_of_lt ?_ hγ
    rw [← Finset.sum_add_sum_compl X, add_comm]
    refine add_le_add ?_ ?_
    · rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs
      exacts [neg_le_abs (w x), abs_nonneg _]
    · rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs
      exacts [le_abs_self (w x), abs_nonneg _]
  · intro h x hx y hxy
    by_contra hy
    have h1 : γ ≤ edgeCapacity (closureCost A γ) X Xᶜ := by
      have h2 : closureCost A γ x y = γ := by simp only [closureCost, hxy, ↓reduceIte]
      calc γ = closureCost A γ x y := h2.symm
        _ ≤ ∑ y ∈ Xᶜ, closureCost A γ x y :=
          Finset.single_le_sum (fun z _ => closureCost_nonneg A hγ0 x z) (Finset.mem_compl.2 hy)
        _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y ∈ Xᶜ, closureCost A γ x y)
          (fun z _ => Finset.sum_nonneg fun y _ => closureCost_nonneg A hγ0 z y) hx
    have h3 : 0 ≤ ∑ x ∈ Xᶜ with 0 < w x, w x :=
      Finset.sum_nonneg fun x hx => (Finset.mem_filter.1 hx).2.le
    have h4 : 0 ≤ ∑ x ∈ X with w x < 0, -w x :=
      Finset.sum_nonneg fun x hx => (neg_pos.2 (Finset.mem_filter.1 hx).2).le
    linarith

/-- **Lemma 3.7.3(c)** (Topkis, p. 147): for `γ > ∑ abs (w x)`, a set `X` is a maximum closure if
and only if `X ∪ {s}` is a minimum cut in the corresponding network. -/
theorem lemma_3_7_3_c [Fintype V] [DecidableEq V] (A : V → V → Prop) {w : V → ℝ} {γ : ℝ}
    (hγ : ∑ x, |w x| < γ) (X : Finset V) :
    X ∈ maxClosures A w ↔ addSource X ∈
      minCuts (selectionNetwork w (closureCost A γ)) (Sum.inr false) (Sum.inr true) := by
  constructor
  · rintro ⟨hX, hmax⟩
    refine ⟨addSource_isCut X, fun Z hZ => ?_⟩
    obtain ⟨Y, rfl⟩ := cut_eq_addSource hZ
    by_cases hY : IsClosure A Y
    · rw [lemma_3_7_3_b w γ hX, lemma_3_7_3_b w γ hY]
      linarith [hmax Y hY]
    · have h1 := (lemma_3_7_3_a A hγ X).1 hX
      have h2 := not_lt.1 ((lemma_3_7_3_a A hγ Y).not.1 hY)
      exact h1.le.trans h2
  · rintro ⟨-, hmin⟩
    have h1 := (lemma_3_7_3_a A hγ ∅).1 (isClosure_empty A)
    have hX : IsClosure A X :=
      (lemma_3_7_3_a A hγ X).2 ((hmin _ (addSource_isCut ∅)).trans_lt h1)
    refine ⟨hX, fun Y hY => ?_⟩
    have h2 := hmin _ (addSource_isCut Y)
    rw [lemma_3_7_3_b w γ hX, lemma_3_7_3_b w γ hY] at h2
    linarith

/-! ### Theorems 3.7.3 and 3.7.4 -/

/-- A sum of returns over a set is supermodular in the set and the vector of returns together. -/
theorem closureWeight_supermodular [Finite V] [DecidableEq V] (X Y : Finset V) (w w' : V → ℝ) :
    closureWeight w X + closureWeight w' Y ≤
      closureWeight (w ⊔ w') (X ∪ Y) + closureWeight (w ⊓ w') (X ∩ Y) := by
  have := Fintype.ofFinite V
  have h : ∀ (Z : Finset V) (u : V → ℝ), closureWeight u Z = ∑ x, if x ∈ Z then u x else 0 :=
    fun Z u => by rw [Finset.sum_ite_mem, Finset.univ_inter, closureWeight]
  simp only [h, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hX : x ∈ X <;> by_cases hY : x ∈ Y <;> simp [hX, hY]

/-- **Theorem 3.7.3** (Topkis, p. 148): the maximum weight of a closure is supermodular in the
vector of weights. -/
theorem theorem_3_7_3 [Finite V] (A : V → V → Prop) :
    SupermodularOn (maxClosureWeight A) Set.univ := by
  classical
  intro w _ w' _
  obtain ⟨X, hX⟩ := maxClosures_nonempty A w
  obtain ⟨Y, hY⟩ := maxClosures_nonempty A w'
  have h1 := (maxClosureWeight_isGreatest A (w ⊔ w')).2
    ⟨X ∪ Y, (claim_3_7_closures_sublattice A).supClosed hX.1 hY.1, rfl⟩
  have h2 := (maxClosureWeight_isGreatest A (w ⊓ w')).2
    ⟨X ∩ Y, (claim_3_7_closures_sublattice A).infClosed hX.1 hY.1, rfl⟩
  rw [maxClosureWeight_eq hX, maxClosureWeight_eq hY]
  linarith [closureWeight_supermodular X Y w w']

/-- The weights of the nodes are complements (Topkis, p. 147): the increase of the maximum weight of
a closure due to an increase of one weight is increasing in the other weights. -/
theorem claim_3_7_weights_complements [Finite V] [DecidableEq V] (A : V → V → Prop) :
    IncreasingDiffPiOn (maxClosureWeight A) Set.univ := theorem_2_6_1 (theorem_3_7_3 A)

/-- **Theorem 3.7.4** (Topkis, p. 148): the collection of maximum closures is nonempty and
increasing in the vector of weights. -/
theorem theorem_3_7_4 [Finite V] [DecidableEq V] (A : V → V → Prop) :
    (∀ w, (maxClosures A w).Nonempty) ∧ IncreasingCorrOn (maxClosures A) Set.univ := by
  refine ⟨maxClosures_nonempty A, fun w _ w' _ hw X hX Y hY => ?_⟩
  have h0 := closureWeight_supermodular Y X w' w
  rw [sup_eq_left.2 hw, inf_eq_right.2 hw, Finset.union_comm, Finset.inter_comm] at h0
  have hU := (claim_3_7_closures_sublattice A).supClosed hX.1 hY.1
  have hI := (claim_3_7_closures_sublattice A).infClosed hX.1 hY.1
  have h1 := hX.2 _ hI
  have h2 := hY.2 _ hU
  simp only [Finset.sup_eq_union, Finset.inf_eq_inter] at h1 h2 hU hI ⊢
  exact ⟨⟨hI, fun Z hZ => by linarith [hX.2 Z hZ]⟩, hU, fun Z hZ => by linarith [hY.2 Z hZ]⟩

end Topkis.NetworksPlanning
