/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisNetworksPlanning.ClosureProblem
import TopkisDynamicStochastic.MyopicGeneral

/-!
# The dynamic selection problem (Topkis, Subsection 3.8.2, pp. 155-158)

In each period `i = 1, …, m` a firm selects activities from `N_i` that were not selected before. The
decision variable is the set `X_i` of all activities selected in the first `i` periods. Selecting
`x` in period `i` gives the return `r_i(x)`, and requires that the activities `y` with
`(x, y) ∈ W` are selected no later than in period `i`.

* `SelectionProblem`: the data. `SelectionProblem.feasibleSets i` is the collection `𝒳_i` of the
  closures contained in `N_i`.
* `IsSelectionPlan`, `SelectionProblem.objective`: the problem (3.8.1).
* `SelectionProblem.adjusted`: the returns `r'_i(x)`; `claim_3_8_transformation` rewrites the
  objective in terms of the single-period selection problems with these returns.
* `theorem_3_8_2`: **Theorem 3.8.2**.
* `claim_3_8_maximum_closure`, `claim_3_8_minimum_cut`: each single-period problem is a maximum
  closure problem and a minimum cut problem.
-/

namespace Topkis.DynamicStochastic

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics
open Topkis.NetworksPlanning

/-- The data of the **dynamic selection problem** (Topkis, pp. 155-156): the sets `N_i` of available
activities, the requirements `W`, the returns `r_i(x)`, and the discount factor `γ`. -/
structure SelectionProblem (V : Type*) where
  N : ℕ → Finset V
  W : V → V → Prop
  r : ℕ → V → ℝ
  γ : ℝ

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- The collection `𝒳_i` of the feasible cumulative selections of period `i` (Topkis, p. 156). -/
def SelectionProblem.feasibleSets (P : SelectionProblem V) (i : ℕ) : Set (Finset V) :=
  {X | IsClosure P.W X ∧ X ⊆ P.N i}

omit [DecidableEq V] in
/-- The constraints of problem (3.8.1) (Topkis, p. 156), with `X_0 = ∅`. -/
structure IsSelectionPlan (P : SelectionProblem V) (m : ℕ) (X : ℕ → Finset V) : Prop where
  mem : ∀ i ∈ Set.Icc 1 m, X i ∈ P.feasibleSets i
  start : X 0 = ∅
  mono : ∀ i, i < m → X i ⊆ X (i + 1)

/-- The objective of problem (3.8.1) (Topkis, p. 156): the present value of the returns of the
activities selected in each period. -/
noncomputable def SelectionProblem.objective (P : SelectionProblem V) (m : ℕ) (X : ℕ → Finset V) :
    ℝ :=
  ∑ i ∈ Finset.Icc 1 m, P.γ ^ (i - 1) * ∑ x ∈ X i \ X (i - 1), P.r i x

omit [DecidableEq V] in
/-- The returns `r'_i(x)` (Topkis, p. 156): the return from selecting `x` in period `i` less the
discounted return from selecting it in the next period. -/
noncomputable def SelectionProblem.adjusted (P : SelectionProblem V) (m i : ℕ) (x : V) : ℝ :=
  if i < m then P.r i x - P.γ * P.r (i + 1) x else (1 - P.γ) * P.r i x

omit [DecidableEq V] in
/-- The dynamic selection problem in the form of Subsection 3.8.1 (Topkis, pp. 156-157): the
decision in period `i` is `X_i ∈ 𝒳_i`, the profit is `f_i(X) = ∑ x ∈ X, r'_i(x)`, and the lower
bound is the previous decision. -/
noncomputable def SelectionProblem.toMyopic (P : SelectionProblem V) (m : ℕ) :
    MyopicModel (Finset V) Unit where
  X := P.feasibleSets
  f X i := closureWeight (P.adjusted m i) X
  disc i := if i < m then P.γ ^ (i - 1) else P.γ ^ (i - 1) / (1 - P.γ)
  z₁ := ∅
  z _ X _ := X

/-! ### The collections of feasible selections -/

/-- **The feasible cumulative selections** (Topkis, p. 156): each `𝒳_i` is a finite sublattice of
the lattice of sets of activities, it contains the empty set, and `𝒳_i` is increasing in `i` when
the sets `N_i` are. -/
theorem claim_3_8_feasible_sets (P : SelectionProblem V) :
    (∀ i, IsSublattice (P.feasibleSets i) ∧ (P.feasibleSets i).Finite ∧ ∅ ∈ P.feasibleSets i) ∧
      ∀ D : Set ℕ, MonotoneOn P.N D → IncreasingCorrOn P.feasibleSets D := by
  have hinc : ∀ D : Set ℕ, MonotoneOn P.N D → IncreasingCorrOn P.feasibleSets D := by
    intro D hN
    refine theorem_2_4_2_inter (S := fun _ => {X | IsClosure P.W X})
      (S' := fun i => {X | X ⊆ P.N i})
      (fun _ _ _ _ _ X hX Y hY => ⟨(claim_3_7_closures_sublattice P.W).infClosed hX hY,
        (claim_3_7_closures_sublattice P.W).supClosed hX hY⟩) fun i hi j hj hij X hX Y hY => ?_
    exact ⟨Finset.inter_subset_left.trans hX,
      Finset.union_subset (Finset.Subset.trans hX (hN hi hj hij)) hY⟩
  refine ⟨fun i => ⟨?_, ?_, isClosure_empty _, Finset.empty_subset _⟩, hinc⟩
  · have h := hinc {i} (by rintro a rfl b rfl _; exact le_rfl)
    exact ⟨fun X hX Y hY => (h rfl rfl le_rfl hX hY).2, fun X hX Y hY => (h rfl rfl le_rfl hX hY).1⟩
  · exact (Finset.finite_toSet (P.N i).powerset).subset fun X hX => Finset.mem_coe.2
      (Finset.mem_powerset.2 hX.2)

omit [DecidableEq V] in
/-- **The assumption on the requirements** (Topkis, p. 156): the activities available in period `i`
can all be selected in period `i` exactly if each requirement of an available activity is
available. -/
theorem claim_3_8_requirements (P : SelectionProblem V) (i : ℕ) :
    P.N i ∈ P.feasibleSets i ↔ ∀ x ∈ P.N i, ∀ y, P.W x y → y ∈ P.N i :=
  ⟨fun h => h.1, fun h => ⟨h, Finset.Subset.refl _⟩⟩

/-! ### The transformation of the objective -/

/-- Summation by parts for the transformation on p. 157. -/
theorem selection_sum_by_parts (a b : ℕ → ℝ) (γ : ℝ) (hb : b 0 = 0) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), γ ^ i * (a (i + 1) - b i) =
      ∑ i ∈ Finset.range n, γ ^ i * (a (i + 1) - γ * b (i + 1)) + γ ^ n * a (n + 1) := by
  induction n with
  | zero => simp [hb]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ n]
    ring

/-- **The transformation of the objective** (Topkis, p. 157): for `m ≥ 1` and `γ ≠ 1` the objective
of (3.8.1) is the sum of the single-period profits `f_i(X_i)` with the weights `γ ^ (i - 1)` for
`i < m` and `γ ^ (m - 1) / (1 - γ)` for `i = m`. -/
theorem claim_3_8_transformation {P : SelectionProblem V} {m : ℕ} (hm : 1 ≤ m) (hγ : P.γ ≠ 1)
    {X : ℕ → Finset V} (hX : IsSelectionPlan P m X) :
    P.objective m X = (P.toMyopic m).profit m X := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hsum : ∀ g : ℕ → ℝ, ∑ i ∈ Finset.Icc 1 (n + 1), g i =
      ∑ i ∈ Finset.range (n + 1), g (i + 1) := fun g => by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [add_comm]
  rw [SelectionProblem.objective, MyopicModel.profit, hsum, hsum]
  have h1 := selection_sum_by_parts (fun i => ∑ x ∈ X i, P.r i x)
    (fun i => ∑ x ∈ X i, P.r (i + 1) x) P.γ (by simp only [hX.start, Finset.sum_empty]) n
  have h2 : ∀ i ∈ Finset.range (n + 1), P.γ ^ (i + 1 - 1) *
      ∑ x ∈ X (i + 1) \ X (i + 1 - 1), P.r (i + 1) x =
      P.γ ^ i * (∑ x ∈ X (i + 1), P.r (i + 1) x - ∑ x ∈ X i, P.r (i + 1) x) := fun i hi => by
    rw [Nat.add_sub_cancel, Finset.sum_sdiff_eq_sub (hX.mono i (Finset.mem_range.1 hi))]
  rw [Finset.sum_congr rfl h2, h1, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i + 1 < n + 1 := by have := Finset.mem_range.1 hi; omega
    simp only [SelectionProblem.toMyopic, closureWeight, SelectionProblem.adjusted, hi', ↓reduceIte,
      Finset.sum_sub_distrib, Finset.mul_sum, Nat.add_sub_cancel]
  · simp only [SelectionProblem.toMyopic, closureWeight, SelectionProblem.adjusted, lt_irrefl,
      ↓reduceIte, Nat.add_sub_cancel, ← Finset.mul_sum]
    have : 1 - P.γ ≠ 0 := sub_ne_zero.2 hγ.symm
    field_simp

omit [DecidableEq V] in
/-- The feasible sequences of the two problems agree (Topkis, p. 157). -/
theorem claim_3_8_same_constraints {P : SelectionProblem V} {m : ℕ}
    {X : ℕ → Finset V} (h0 : X 0 = ∅) (ω : ℕ → Unit) :
    IsSelectionPlan P m X ↔ IsFeasiblePath (P.toMyopic m) m ω X := by
  constructor
  · exact fun h => ⟨h.mem, Finset.empty_subset _, fun i _ h2 => h.mono i h2⟩
  · refine fun h => ⟨h.mem, h0, fun i hi => ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | h1
    · rw [h0]
      exact Finset.empty_subset _
    · exact h.lower i h1 hi

/-! ### Theorem 3.8.2 -/

omit [DecidableEq V] in
/-- The hypotheses of **Theorem 3.8.2** (Topkis, pp. 155-157): the sets of available activities grow
over time, `γ = 1 / (1 + β)` for a discount rate `β > 0`, and for each activity the return is
increasing and concave in the period over the periods in which the activity is available. -/
structure SelectionConditions (P : SelectionProblem V) (m : ℕ) : Prop where
  periods : 1 ≤ m
  discount : ∃ β : ℝ, 0 < β ∧ P.γ = 1 / (1 + β)
  available : MonotoneOn P.N (Set.Icc 1 m)
  increasing : ∀ i, 1 ≤ i → i < m → ∀ x ∈ P.N i, P.r i x ≤ P.r (i + 1) x
  concave : ∀ i, 1 ≤ i → i + 1 < m → ∀ x ∈ P.N i,
    P.r (i + 2) x - P.r (i + 1) x ≤ P.r (i + 1) x - P.r i x

omit [DecidableEq V] in
/-- The discount factor is in `(0, 1)`. -/
theorem SelectionConditions.discount_mem {P : SelectionProblem V} {m : ℕ}
    (h : SelectionConditions P m) : 0 < P.γ ∧ P.γ < 1 := by
  obtain ⟨β, hβ, he⟩ := h.discount
  rw [he]
  exact ⟨by positivity, (div_lt_one (by linarith)).2 (by linarith)⟩

omit [DecidableEq V] in
/-- **The returns `r'_i(x)` are increasing in the period** (Topkis, p. 158, (3.8.3) and (3.8.4)). -/
theorem claim_3_8_adjusted_increasing {P : SelectionProblem V} {m : ℕ}
    (h : SelectionConditions P m) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ m) {x : V}
    (hx : x ∈ P.N i) : P.adjusted m i x ≤ P.adjusted m j x := by
  obtain ⟨h0, h1⟩ := h.discount_mem
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    refine (ih (by omega)).trans ?_
    have hxj : x ∈ P.N j := h.available ⟨hi, by omega⟩ ⟨by omega, by omega⟩ hij hx
    have h2 := h.increasing j (by omega) (by omega) x hxj
    rcases hj.eq_or_lt with rfl | hj'
    · simp only [SelectionProblem.adjusted, lt_irrefl, Nat.lt_succ_self, ↓reduceIte]
      linarith
    · have h3 := h.concave j (by omega) hj' x hxj
      simp only [SelectionProblem.adjusted, hj', show j < m by omega, ↓reduceIte]
      nlinarith [mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 h2),
        mul_nonneg h0.le (sub_nonneg.2 h3)]

/-- **The profits are supermodular** in the set of activities and the period (Topkis, pp. 157-158,
(3.8.2)-(3.8.4)). -/
theorem claim_3_8_profit_supermodular {P : SelectionProblem V} {m : ℕ}
    (h : SelectionConditions P m) :
    SupermodularOn (fun p : Finset V × ℕ => closureWeight (P.adjusted m p.2) p.1)
      ((P.toMyopic m).graph m) := by
  have key : ∀ (X Y : Finset V) (i j : ℕ), 1 ≤ i → i ≤ j → j ≤ m → X ⊆ P.N i →
      closureWeight (P.adjusted m i) X + closureWeight (P.adjusted m j) Y ≤
        closureWeight (P.adjusted m j) (X ∪ Y) + closureWeight (P.adjusted m i) (X ∩ Y) := by
    intro X Y i j hi hij hj hX
    have h1 : closureWeight (P.adjusted m j) (X ∪ Y) = closureWeight (P.adjusted m j) (X \ Y) +
        closureWeight (P.adjusted m j) Y := by
      rw [← Finset.sdiff_union_self_eq_union]
      exact Finset.sum_union Finset.sdiff_disjoint
    have h2 : closureWeight (P.adjusted m i) X = closureWeight (P.adjusted m i) (X ∩ Y) +
        closureWeight (P.adjusted m i) (X \ Y) := (Finset.sum_inter_add_sum_sdiff X Y _).symm
    have h3 : closureWeight (P.adjusted m i) (X \ Y) ≤ closureWeight (P.adjusted m j) (X \ Y) :=
      Finset.sum_le_sum fun x hx =>
        claim_3_8_adjusted_increasing h hi hij hj (hX (Finset.mem_sdiff.1 hx).1)
    linarith
  rintro ⟨X, i⟩ ⟨⟨hi, hi'⟩, hX⟩ ⟨Y, j⟩ ⟨⟨hj, hj'⟩, hY⟩
  rcases le_total i j with hij | hij
  · simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hij, inf_eq_left.2 hij]
    exact key X Y i j hi hij hj' hX.2
  · simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hij, inf_eq_right.2 hij]
    have := key Y X j i hj hij hi' hY.2
    rw [Finset.union_comm, Finset.inter_comm] at this
    rw [add_comm]
    exact this

/-- The hypotheses of Theorem 3.8.1 hold for the dynamic selection problem. -/
theorem selection_myopicConditions {P : SelectionProblem V} {m : ℕ}
    (h : SelectionConditions P m) : MyopicConditions (P.toMyopic m) m := by
  obtain ⟨h0, h1⟩ := h.discount_mem
  obtain ⟨hsub, hinc⟩ := claim_3_8_feasible_sets P
  refine ⟨h.periods, fun i _ => ?_, ?_, fun _ _ _ _ _ _ => le_rfl,
    fun i _ => ⟨∅, (hsub i).2.2⟩, hinc _ h.available, claim_3_8_profit_supermodular h⟩
  · simp only [SelectionProblem.toMyopic]
    split_ifs
    · positivity
    · exact div_nonneg (by positivity) (by linarith)
  · obtain ⟨X, hX, hX'⟩ := Set.exists_max_image (P.feasibleSets 1)
      (closureWeight (P.adjusted m 1)) (hsub 1).2.1 ⟨∅, (hsub 1).2.2⟩
    exact ⟨X, Finset.empty_subset _, hX, hX'⟩

/-- **Theorem 3.8.2** (Topkis, p. 157): if the return from each activity is increasing and concave
in the period, a greatest myopic selection exists for each period, that is, a greatest maximizer
`X_i` of `f_i` over `𝒳_i`; these selections are increasing in the period, and they are optimal for
the dynamic selection problem (3.8.1). -/
theorem theorem_3_8_2 {P : SelectionProblem V} {m : ℕ} (h : SelectionConditions P m) :
    ∃ X : ℕ → Finset V, (∀ i ∈ Set.Icc 1 m,
        IsGreatest (argmaxOn (closureWeight (P.adjusted m i)) (P.feasibleSets i)) (X i)) ∧
      IsSelectionPlan P m X ∧
      ∀ Y, IsSelectionPlan P m Y → P.objective m Y ≤ P.objective m X := by
  obtain ⟨Z, hZ, -, hopt⟩ := theorem_3_8_1_finite (selection_myopicConditions h)
    fun i _ => ((claim_3_8_feasible_sets P).1 i).2.1
  -- put the empty set in period `0`
  let X : ℕ → Finset V := fun i => if i = 0 then ∅ else Z i
  have hX : ∀ i, 1 ≤ i → X i = Z i := fun i hi => by
    simp only [X, show i ≠ 0 by omega, ↓reduceIte]
  have hγ : P.γ ≠ 1 := h.discount_mem.2.ne
  have hf := (hopt fun _ => ()).1
  have hfX : IsFeasiblePath (P.toMyopic m) m (fun _ => ()) X :=
    ⟨fun i hi => by rw [hX i hi.1]; exact hf.mem i hi, Finset.empty_subset _, fun i h1 h2 => by
      rw [hX i h1, hX (i + 1) (by omega)]
      exact hf.lower i h1 h2⟩
  have hplan : IsSelectionPlan P m X :=
    (claim_3_8_same_constraints (by simp only [X, ↓reduceIte]) fun _ => ()).2 hfX
  refine ⟨X, fun i hi => by rw [hX i hi.1]; exact hZ i hi, hplan, fun Y hY => ?_⟩
  rw [claim_3_8_transformation h.periods hγ hY, claim_3_8_transformation h.periods hγ hplan]
  have he : (P.toMyopic m).profit m X = (P.toMyopic m).profit m Z :=
    Finset.sum_congr rfl fun i hi => by rw [hX i (Finset.mem_Icc.1 hi).1]
  rw [he]
  exact (hopt fun _ => ()).2 Y ((claim_3_8_same_constraints hY.start _).1 hY)

/-! ### Single-period problems -/

omit [DecidableEq V] in
/-- **Each single-period problem is a maximum closure problem** (Topkis, p. 158) in the network with
the nodes `N_i`: a set of activities available in period `i` maximizes `f_i` over `𝒳_i` if and
only if it is a maximum closure for the weights `r'_i(x)`. This uses the assumption of p. 156 that
the requirements of available activities are available. -/
theorem claim_3_8_maximum_closure {P : SelectionProblem V} {m i : ℕ}
    (hW : ∀ x ∈ P.N i, ∀ y, P.W x y → y ∈ P.N i) (X : Finset {x // x ∈ P.N i}) :
    X.map (Function.Embedding.subtype _) ∈
        argmaxOn (closureWeight (P.adjusted m i)) (P.feasibleSets i) ↔
      X ∈ maxClosures (fun x y : {x // x ∈ P.N i} => P.W x y) fun x => P.adjusted m i x := by
  have hw : ∀ Y : Finset {x // x ∈ P.N i}, closureWeight (P.adjusted m i)
      (Y.map (Function.Embedding.subtype _)) =
        closureWeight (fun x : {x // x ∈ P.N i} => P.adjusted m i x) Y := fun Y => by
    simp only [closureWeight, Finset.sum_map, Function.Embedding.subtype_apply]
  have hc : ∀ Y : Finset {x // x ∈ P.N i}, Y.map (Function.Embedding.subtype _) ∈
      P.feasibleSets i ↔ IsClosure (fun x y : {x // x ∈ P.N i} => P.W x y) Y := by
    intro Y
    constructor
    · intro h x hx y hxy
      have h1 := h.1 x (Finset.mem_map.2 ⟨x, hx, rfl⟩) y hxy
      obtain ⟨y', hy', he⟩ := Finset.mem_map.1 h1
      rwa [← Subtype.ext he]
    · intro h
      refine ⟨fun x hx y hxy => ?_, fun x hx => ?_⟩
      · obtain ⟨x', hx', rfl⟩ := Finset.mem_map.1 hx
        exact Finset.mem_map.2 ⟨⟨y, hW _ x'.2 y hxy⟩, h x' hx' _ hxy, rfl⟩
      · obtain ⟨x', -, rfl⟩ := Finset.mem_map.1 hx
        exact x'.2
  classical
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(hc X).1 h1, fun Y hY => ?_⟩
    rw [← hw, ← hw]
    exact h2 _ ((hc Y).2 hY)
  · rintro ⟨h1, h2⟩
    refine ⟨(hc X).2 h1, fun Y hY => ?_⟩
    have hmap : (Y.subtype (· ∈ P.N i)).map (Function.Embedding.subtype _) = Y :=
      Finset.subtype_map_of_mem fun x hx => hY.2 hx
    rw [← hmap, hw, hw]
    exact h2 _ ((hc _).1 (by rw [hmap]; exact hY))

/-- **Each single-period problem is a minimum cut problem** (Topkis, p. 158): with a capacity `c`
above the sum of the absolute weights on the edges of the requirements, the maximizers of `f_i` over
`𝒳_i` correspond to the minimum cuts of the network of Subsection 3.7.2. -/
theorem claim_3_8_minimum_cut {P : SelectionProblem V} {m i : ℕ}
    (hW : ∀ x ∈ P.N i, ∀ y, P.W x y → y ∈ P.N i) {c : ℝ}
    (hc : ∑ x : {x // x ∈ P.N i}, |P.adjusted m i x| < c) (X : Finset {x // x ∈ P.N i}) :
    X.map (Function.Embedding.subtype _) ∈
        argmaxOn (closureWeight (P.adjusted m i)) (P.feasibleSets i) ↔
      addSource X ∈ minCuts (selectionNetwork (fun x : {x // x ∈ P.N i} => P.adjusted m i x)
        (closureCost (fun x y : {x // x ∈ P.N i} => P.W x y) c)) (Sum.inr false) (Sum.inr true) :=
  (claim_3_8_maximum_closure hW X).trans (lemma_3_7_3_c _ hc X)

/-! ### Concrete data -/

/-- Two activities: a facility `0` with return `-1`, available from period `1`, and a project `1`
that needs the facility, is available from period `2`, and returns `i` in period `i`. The discount
factor is `1/2`. -/
noncomputable def selectionExample : SelectionProblem (Fin 2) where
  N i := if i ≤ 1 then {0} else {0, 1}
  W x y := x = 1 ∧ y = 0
  r i x := if x = 0 then -1 else i
  γ := 1 / 2

omit V in
/-- **An instance of Theorem 3.8.2** with each number `m ≥ 1` of periods. The requirements of the
available activities are available in each period. -/
theorem theorem_3_8_2_instance {m : ℕ} (hm : 1 ≤ m) : SelectionConditions selectionExample m ∧
    ∀ i, ∀ x ∈ selectionExample.N i, ∀ y, selectionExample.W x y → y ∈ selectionExample.N i := by
  refine ⟨⟨hm, ⟨1, one_pos, by norm_num [selectionExample]⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro i _ j _ hij
    simp only [selectionExample]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)
    · omega
    · exact le_rfl
  · intro i _ _ x _
    simp only [selectionExample]
    split_ifs
    · exact le_rfl
    · push_cast
      linarith
  · intro i _ _ x _
    simp only [selectionExample]
    split_ifs
    · exact le_rfl
    · push_cast
      linarith
  · rintro i x - y ⟨-, rfl⟩
    simp only [selectionExample]
    split_ifs <;> simp

end Topkis.DynamicStochastic
