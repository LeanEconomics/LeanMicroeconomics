/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisNetworksPlanning.LotSizePlans
import TopkisNetworksPlanning.NetworkPaths

/-!
# The dynamic economic lot size model: recursion and planning horizons

Topkis, *Supermodularity and Complementarity*, Section 3.5.2, pp. 134-138: Theorem 3.5.2, parts (c),
(d) and (e), and Corollary 3.5.1.

* `lotCost g h d i i'` is the cost `c(i', i'')` of (3.5.2), and `lotValue g h d i` is the minimum
  cost `f(i)` of the problem with the periods `1, ..., i - 1`.
* `gluePlan d y i k` follows the plan `y` before period `i` and produces in period `i` the demand of
  the periods `i, ..., k`. The recursion comes from the cost of such plans.
* `buildPlan d j k` is the production vector that the book constructs from the recursion.
* `lastPeriods g h d k`: the periods that are the last one with positive production in some optimal
  plan of the `k` period problem.
* `claim_3_5_lotCost_submodular`: the text's sufficient conditions for a submodular `lotCost`.
-/

namespace Topkis.NetworksPlanning

open Topkis.Lattices Topkis.SupermodularFunctions

/-! ### Definitions -/

/-- The cost `c(i', i'')` of (3.5.2) (Topkis, p. 135): the total cost in the periods
`i', ..., i'' - 1` when the whole demand of these periods is produced in period `i'` and there is no
inventory at the start of `i'`. -/
def lotCost (g h : ℕ → ℝ → ℝ) (d : ℕ → ℝ) (i i' : ℕ) : ℝ :=
  g i (∑ j ∈ Finset.Ico i i', d j) + ∑ t ∈ Finset.Ico (i + 1) i', g t 0 +
    ∑ t ∈ Finset.Ico i i', h t (∑ j ∈ Finset.Ico (t + 1) i', d j)

/-- The minimum total cost `f(i)` of the problem with `i - 1` periods (Topkis, p. 134). -/
noncomputable def lotValue (g h : ℕ → ℝ → ℝ) (d : ℕ → ℝ) (i : ℕ) : ℝ :=
  sInf (planCost g h d (i - 1) '' feasiblePlans d (i - 1))

/-- The plan that follows `y` before period `i`, produces the demand of the periods `i, ..., k` in
period `i`, and nothing later. -/
def gluePlan (d y : ℕ → ℝ) (i k : ℕ) : ℕ → ℝ :=
  fun t => if t < i then y t else if t = i then ∑ j ∈ Finset.Ico i (k + 1), d j else 0

/-- The production vector for the `k` period problem that is **constructed from the recursion**
(Topkis, p. 135), when `j i` is the chosen element of `J(i)`. -/
def buildPlan (d : ℕ → ℝ) (j : ℕ → ℕ) (k : ℕ) : ℕ → ℝ :=
  if _h : 1 ≤ j (k + 1) ∧ j (k + 1) ≤ k then
    gluePlan d (buildPlan d j (j (k + 1) - 1)) (j (k + 1)) k
  else 0
termination_by k
decreasing_by omega

/-- The periods `i` such that `i` is the last period with positive production in some optimal
production vector of the `k` period problem (Topkis, p. 135). -/
def lastPeriods (g h : ℕ → ℝ → ℝ) (d : ℕ → ℝ) (k : ℕ) : Set ℕ :=
  {i | ∃ x, IsOptimalPlan g h d k x ∧ 0 < x i ∧ ∀ t, i < t → x t = 0}

/-! ### Extending a plan by one lot -/

/-- The inventory of the extended plan before period `i`. -/
theorem inventory_glue_lt (d y : ℕ → ℝ) {i k m : ℕ} (hm : m < i) :
    inventory d (gluePlan d y i k) m = inventory d y m :=
  inventory_congr fun t ht => by
    have : t < i := ht.2.trans_lt hm
    simp only [gluePlan, this, ↓reduceIte]

/-- The inventory of the extended plan from period `i` on: the demand still to come. -/
theorem inventory_glue_ge {d y : ℕ → ℝ} {i k m : ℕ} (hy : inventory d y (i - 1) = 0) (hi : 1 ≤ i)
    (him : i ≤ m) (hmk : m ≤ k) :
    inventory d (gluePlan d y i k) m = ∑ j ∈ Finset.Ico (m + 1) (k + 1), d j := by
  rw [inventory_add d _ (show i - 1 ≤ m by omega), inventory_glue_lt d y (by omega), hy,
    show i - 1 + 1 = i by omega, Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem i (Finset.mem_Ico.2 (by omega)) fun j hj hne => by
      have := Finset.mem_Ico.1 hj
      simp only [gluePlan, show ¬j < i by omega, hne, ↓reduceIte]]
  have h := Finset.sum_Ico_consecutive d (show i ≤ m + 1 by omega) (show m + 1 ≤ k + 1 by omega)
  simp only [gluePlan, lt_irrefl, ↓reduceIte]
  linarith

/-- The extended plan is feasible. -/
theorem gluePlan_mem {d y : ℕ → ℝ} {i k : ℕ} (hd : ∀ t ∈ Set.Icc 1 k, 0 < d t)
    (hi : i ∈ Set.Icc 1 k) (hy : y ∈ feasiblePlans d (i - 1)) :
    gluePlan d y i k ∈ feasiblePlans d k := by
  obtain ⟨hi1, hik⟩ := hi
  have hsum : ∀ a b, 1 ≤ a → b ≤ k + 1 → 0 ≤ ∑ j ∈ Finset.Ico a b, d j := fun a b ha hb =>
    Finset.sum_nonneg fun j hj => by
      have := Finset.mem_Ico.1 hj
      exact (hd j ⟨by omega, by omega⟩).le
  refine ⟨fun t ht => ?_, fun t => ?_, fun m hm => ?_, ?_⟩
  · have ht' : ¬(1 ≤ t ∧ t ≤ k) := ht
    unfold gluePlan
    split_ifs with h1 h2
    · exact hy.1 t fun h => ht' ⟨h.1, by omega⟩
    · omega
    · rfl
  · unfold gluePlan
    split_ifs
    · exact hy.2.1 t
    · exact hsum _ _ hi1 le_rfl
    · exact le_rfl
  · rcases Nat.lt_or_ge m i with h | h
    · rw [inventory_glue_lt d y h]
      exact inventory_nonneg hy (by omega)
    · rw [inventory_glue_ge hy.2.2.2 hi1 h hm.2]
      exact hsum _ _ (by omega) le_rfl
  · rw [inventory_glue_ge hy.2.2.2 hi1 hik le_rfl, Finset.Ico_self, Finset.sum_empty]

/-- The cost of the extended plan. -/
theorem planCost_glue (g h : ℕ → ℝ → ℝ) {d y : ℕ → ℝ} {i k : ℕ} (hi : i ∈ Set.Icc 1 k)
    (hy : inventory d y (i - 1) = 0) :
    planCost g h d k (gluePlan d y i k) = planCost g h d (i - 1) y + lotCost g h d i (k + 1) := by
  obtain ⟨hi1, hik⟩ := hi
  have hI : ∀ m, Finset.Icc 1 m = Finset.Ico 1 (m + 1) := fun m => by
    ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hsplit : ∀ F : ℕ → ℝ, ∑ t ∈ Finset.Icc 1 k, F t =
      ∑ t ∈ Finset.Icc 1 (i - 1), F t + ∑ t ∈ Finset.Ico i (k + 1), F t := fun F => by
    rw [hI, hI, show i - 1 + 1 = i by omega, Finset.sum_Ico_consecutive F hi1 (by omega)]
  have h1 : ∑ t ∈ Finset.Icc 1 (i - 1), g t (gluePlan d y i k t) =
      ∑ t ∈ Finset.Icc 1 (i - 1), g t (y t) := Finset.sum_congr rfl fun t ht => by
    have := Finset.mem_Icc.1 ht
    simp only [gluePlan, show t < i by omega, ↓reduceIte]
  have h2 : ∑ t ∈ Finset.Icc 1 (i - 1), h t (inventory d (gluePlan d y i k) t) =
      ∑ t ∈ Finset.Icc 1 (i - 1), h t (inventory d y t) := Finset.sum_congr rfl fun t ht => by
    have := Finset.mem_Icc.1 ht
    rw [inventory_glue_lt d y (by omega)]
  have h3 : ∑ t ∈ Finset.Ico i (k + 1), h t (inventory d (gluePlan d y i k) t) =
      ∑ t ∈ Finset.Ico i (k + 1), h t (∑ j ∈ Finset.Ico (t + 1) (k + 1), d j) :=
    Finset.sum_congr rfl fun t ht => by
      have := Finset.mem_Ico.1 ht
      rw [inventory_glue_ge hy hi1 (by omega) (by omega)]
  have h4 : ∑ t ∈ Finset.Ico i (k + 1), g t (gluePlan d y i k t) =
      g i (∑ j ∈ Finset.Ico i (k + 1), d j) + ∑ t ∈ Finset.Ico (i + 1) (k + 1), g t 0 := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (show i < k + 1 by omega)]
    congr 1
    · simp only [gluePlan, lt_irrefl, ↓reduceIte]
    · refine Finset.sum_congr rfl fun t ht => ?_
      have := Finset.mem_Ico.1 ht
      simp only [gluePlan, show ¬t < i by omega, show t ≠ i by omega, ↓reduceIte]
  rw [planCost, hsplit, hsplit, h1, h2, h3, h4, planCost, lotCost]
  ring

/-- A plan whose last period with positive production is `i`, and which starts period `i` without
inventory, extends its own part before period `i`. -/
theorem eq_gluePlan {d x : ℕ → ℝ} {i k : ℕ} (hi : i ∈ Set.Icc 1 k) (hx : x ∈ feasiblePlans d k)
    (hz : inventory d x (i - 1) = 0) (hlast : ∀ t, i < t → x t = 0) :
    ∃ y ∈ feasiblePlans d (i - 1), x = gluePlan d y i k ∧ ∀ t < i, y t = x t := by
  obtain ⟨hi1, hik⟩ := hi
  have hy : ∀ t < i, (if t < i then x t else 0) = x t := fun t ht => by simp only [ht, ↓reduceIte]
  have hinv : ∀ m ≤ i - 1, inventory d (fun t => if t < i then x t else 0) m = inventory d x m :=
    fun m hm => inventory_congr fun t ht => hy t (by have := ht.2; omega)
  refine ⟨fun t => if t < i then x t else 0, ⟨fun t ht => ?_, fun t => ?_, fun m hm => ?_, ?_⟩,
    ?_, hy⟩
  · have ht' : ¬(1 ≤ t ∧ t ≤ i - 1) := ht
    dsimp only
    split_ifs with h
    · exact hx.1 t fun h' => ht' ⟨h'.1, by omega⟩
    · rfl
  · dsimp only
    split_ifs
    · exact hx.2.1 t
    · exact le_rfl
  · rw [hinv m hm.2]
    exact inventory_nonneg hx (by have := hm.2; omega)
  · rw [hinv _ le_rfl, hz]
  · ext t
    unfold gluePlan
    split_ifs with h1 h2
    · exact (hy t h1).symm
    · subst h2
      rw [lot_eq_demand hi1 hik hz hx.2.2.2 fun s hs => hlast s hs.1]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    · exact hlast t (by omega)

/-- A plan for at least one period has a last period with positive production. -/
theorem exists_lastPeriod {d x : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hd : ∀ t ∈ Set.Icc 1 k, 0 < d t)
    (hx : x ∈ feasiblePlans d k) :
    ∃ i ∈ Set.Icc 1 k, 0 < x i ∧ ∀ t, i < t → x t = 0 := by
  classical
  have hne : ((Finset.Icc 1 k).filter fun t => 0 < x t).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hem
    have h1 : inventory d x k < 0 := Finset.sum_neg (fun j hj => by
      have := (hx.2.1 j).eq_of_not_lt (hem hj)
      linarith [hd j (Finset.mem_Icc.1 hj)]) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hk⟩⟩
    linarith [hx.2.2.2]
  obtain ⟨M, hM⟩ : ∃ M, M = Finset.max' _ hne := ⟨_, rfl⟩
  have hmem := Finset.max'_mem _ hne
  rw [← hM, Finset.mem_filter, Finset.mem_Icc] at hmem
  refine ⟨M, hmem.1, hmem.2, fun t ht => ?_⟩
  by_cases htk : t ∈ Set.Icc 1 k
  · by_contra hxt
    have hmt : t ∈ (Finset.Icc 1 k).filter fun t => 0 < x t :=
      Finset.mem_filter.2 ⟨Finset.mem_Icc.2 htk, (hx.2.1 t).lt_of_ne' hxt⟩
    have := Finset.le_max' _ t hmt
    omega
  · exact hx.1 t htk

/-! ### Theorem 3.5.2, parts (c), (d) and (e)

The cost functions `g i`, `h i` and the demands `d i` concern the periods `1, ..., n`. -/

/-- The assumptions of Theorem 3.5.2 (Topkis, pp. 134-135): positive demands and concave cost
functions on `[0, ∞)`, in the periods `1, ..., n`. -/
structure LotModel (g h : ℕ → ℝ → ℝ) (d : ℕ → ℝ) (n : ℕ) : Prop where
  demand_pos : ∀ i ∈ Set.Icc 1 n, 0 < d i
  production_concave : ∀ i ∈ Set.Icc 1 n, ConcaveOn ℝ (Set.Ici 0) (g i)
  holding_concave : ∀ i ∈ Set.Icc 1 n, ConcaveOn ℝ (Set.Ici 0) (h i)

/-- The assumptions for fewer periods. -/
theorem LotModel.mono {g h : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {n k : ℕ} (H : LotModel g h d n)
    (hk : k ≤ n) : LotModel g h d k :=
  ⟨fun i hi => H.1 i ⟨hi.1, hi.2.trans hk⟩, fun i hi => H.2 i ⟨hi.1, hi.2.trans hk⟩,
    fun i hi => H.3 i ⟨hi.1, hi.2.trans hk⟩⟩

/-- `f(i)` is the cost of an optimal plan of the `i - 1` period problem. -/
theorem lotValue_eq {g h : ℕ → ℝ → ℝ} {d x : ℕ → ℝ} {k : ℕ} (hx : IsOptimalPlan g h d k x) :
    lotValue g h d (k + 1) = planCost g h d k x :=
  IsLeast.csInf_eq ⟨⟨x, hx.1, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hx.2 y hy⟩

/-- `f(i)` is attained by an optimal plan that is an extreme point. -/
theorem lotValue_attained {g h : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {n k : ℕ} (H : LotModel g h d n)
    (hk : k ≤ n) : ∃ x, IsOptimalPlan g h d k x ∧ x ∈ (feasiblePlans d k).extremePoints ℝ ∧
      lotValue g h d (k + 1) = planCost g h d k x := by
  obtain ⟨x, h1, h2⟩ := theorem_3_5_2_b (H.mono hk).1 (H.mono hk).2 (H.mono hk).3
  exact ⟨x, h1, h2, lotValue_eq h1⟩

/-- The minimum cost is at most the cost of an optimal plan extended by one lot. -/
theorem lotValue_le {g h : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {n i k : ℕ} (H : LotModel g h d n)
    (hk : k ≤ n) (hi : i ∈ Set.Icc 1 k) :
    lotValue g h d (k + 1) ≤ lotValue g h d i + lotCost g h d i (k + 1) := by
  have hi' := hi
  obtain ⟨hi1, hik⟩ := hi'
  obtain ⟨y, hy, -, hyv⟩ := lotValue_attained H (show i - 1 ≤ n by omega)
  obtain ⟨x, hx, -, hxv⟩ := lotValue_attained H hk
  rw [show i - 1 + 1 = i by omega] at hyv
  rw [hyv, hxv, ← planCost_glue g h hi hy.1.2.2.2]
  exact hx.2 _ (gluePlan_mem (H.mono hk).1 hi hy.1)

/-- Extending an optimal plan by one lot gives an optimal plan when the minimum is attained. -/
theorem gluePlan_optimal {g h : ℕ → ℝ → ℝ} {d y : ℕ → ℝ} {n i k : ℕ} (H : LotModel g h d n)
    (hk : k ≤ n) (hi : i ∈ Set.Icc 1 k) (hy : IsOptimalPlan g h d (i - 1) y)
    (hv : lotValue g h d i + lotCost g h d i (k + 1) = lotValue g h d (k + 1)) :
    IsOptimalPlan g h d k (gluePlan d y i k) := by
  refine ⟨gluePlan_mem (H.mono hk).1 hi hy.1, fun z hz => ?_⟩
  obtain ⟨x, hx, -, hxv⟩ := lotValue_attained H hk
  have h1 := lotValue_eq hy
  rw [show i - 1 + 1 = i by have := hi.1; omega] at h1
  rw [planCost_glue g h hi hy.1.2.2.2, ← h1, hv, hxv]
  exact hx.2 z hz

/-- In an optimal extreme plan the last lot attains the minimum in the recursion. -/
theorem lotValue_last {g h : ℕ → ℝ → ℝ} {d x : ℕ → ℝ} {n i k : ℕ} (H : LotModel g h d n)
    (hk : k ≤ n) (hx : IsOptimalPlan g h d k x)
    (hext : x ∈ (feasiblePlans d k).extremePoints ℝ) (hpos : 0 < x i)
    (hlast : ∀ t, i < t → x t = 0) :
    i ∈ Set.Icc 1 k ∧
      lotValue g h d i + lotCost g h d i (k + 1) = lotValue g h d (k + 1) := by
  have hi : i ∈ Set.Icc 1 k := by
    by_contra hcon
    exact hpos.ne' (hx.1.1 i hcon)
  have hz := lotForm_of_extreme (H.mono hk).1 hext hi hpos
  obtain ⟨y, hy, hxy, -⟩ := eq_gluePlan hi hx.1 hz hlast
  refine ⟨hi, le_antisymm ?_ (lotValue_le H hk hi)⟩
  have hi' := hi
  obtain ⟨hi1, hik⟩ := hi'
  obtain ⟨y', hy', -, hyv⟩ := lotValue_attained H (show i - 1 ≤ n by omega)
  rw [show i - 1 + 1 = i by omega] at hyv
  rw [lotValue_eq hx, hxy, planCost_glue g h hi hy.2.2.2, hyv]
  linarith [hy'.2 y hy]

/-- **Theorem 3.5.2(c)** (Topkis, p. 135): the minimum costs `f(i)` of the problems with `i - 1`
periods, `1 ≤ i ≤ n + 1`, satisfy the recursion (3.5.1) with the edge costs `c(i', i'')` of
(3.5.2). By `claim_3_5_recursion_unique` they are the values computed from (3.5.1). -/
theorem theorem_3_5_2_c {g h : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {n : ℕ} (H : LotModel g h d n) :
    PathRecursion (lotCost g h d) (n + 1) (lotValue g h d) := by
  constructor
  · obtain ⟨x, -, -, hv⟩ := lotValue_attained H (Nat.zero_le n)
    rw [zero_add] at hv
    rw [hv]
    simp [planCost]
  · intro i hi1 hin
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hk : k ≤ n := by omega
    constructor
    · obtain ⟨x, hx, hext, -⟩ := lotValue_attained H hk
      obtain ⟨m, hm, hpos, hlast⟩ := exists_lastPeriod (by omega) (H.mono hk).1 hx.1
      exact ⟨m, ⟨hm.1, by have := hm.2; omega⟩, (lotValue_last H hk hx hext hpos hlast).2⟩
    · rintro _ ⟨m, hm, rfl⟩
      exact lotValue_le H hk ⟨hm.1, by have := hm.2; omega⟩

/-- **Theorem 3.5.2(c)** (Topkis, p. 135) in terms of the network: `f(i)` is the cost of a minimum
cost path from node `1` to node `i` in the acyclic network with `n + 1` nodes. -/
theorem theorem_3_5_2_c_path {g h : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {n i : ℕ} (H : LotModel g h d n)
    (hi : i ∈ Set.Icc 1 (n + 1)) :
    lotValue g h d i = minPathCost (lotCost g h d) (n + 1) i :=
  claim_3_5_recursion_unique (theorem_3_5_2_c H) hi.1 hi.2

/-- Membership in `J(k + 1)` in terms of the minimum costs. -/
theorem mem_lotPredecessors {g h : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {n i k : ℕ} (H : LotModel g h d n)
    (hk : k ≤ n) :
    i ∈ optimalPredecessors (lotCost g h d) (lotValue g h d) (k + 1) ↔ i ∈ Set.Icc 1 k ∧
      lotValue g h d i + lotCost g h d i (k + 1) = lotValue g h d (k + 1) := by
  rw [mem_optimalPredecessors_iff (theorem_3_5_2_c H) (by omega)]
  simp only [Set.mem_Ico, Set.mem_Icc, Nat.lt_succ_iff]

/-- **Theorem 3.5.2(d)** (Topkis, p. 135): if `j i` is any element of `J(i)` for each `i ≥ 2`, then
the production vector constructed from the recursion is optimal for the `k` period problem. -/
theorem theorem_3_5_2_d {g h : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {n : ℕ} (H : LotModel g h d n) {j : ℕ → ℕ}
    (hj : ∀ i ∈ Set.Icc 2 (n + 1),
      j i ∈ optimalPredecessors (lotCost g h d) (lotValue g h d) i) {k : ℕ} (hk : k ≤ n) :
    IsOptimalPlan g h d k (buildPlan d j k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [buildPlan]
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · split_ifs with h1
      · omega
      · have h0 : (0 : ℕ → ℝ) ∈ feasiblePlans d 0 :=
          ⟨fun _ _ => rfl, fun _ => le_rfl, fun i hi => by have := hi.1; have := hi.2; omega,
            inventory_zero d 0⟩
        exact ⟨h0, fun y _ => by simp [planCost]⟩
    · obtain ⟨h1, h2⟩ := (mem_lotPredecessors H hk).1 (hj (k + 1) ⟨by omega, by omega⟩)
      have h3 : 1 ≤ j (k + 1) ∧ j (k + 1) ≤ k := h1
      split_ifs
      exact gluePlan_optimal H hk h1 (ih _ (by omega) (by omega)) h2

/-- **Theorem 3.5.2(e)** (Topkis, p. 135): for `1 ≤ k ≤ n`, the set `J(k + 1)` consists of the
periods `i` that are the last period with positive production in some optimal production vector of
the `k` period problem. -/
theorem theorem_3_5_2_e_extreme {g h : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {n k i : ℕ} (H : LotModel g h d n)
    (hk : k ≤ n) :
    i ∈ optimalPredecessors (lotCost g h d) (lotValue g h d) (k + 1) ↔
      ∃ x, IsOptimalPlan g h d k x ∧ x ∈ (feasiblePlans d k).extremePoints ℝ ∧ 0 < x i ∧
        ∀ t, i < t → x t = 0 := by
  rw [mem_lotPredecessors H hk]
  constructor
  · rintro ⟨hi, hv⟩
    have hi' := hi
    obtain ⟨hi1, hik⟩ := hi'
    obtain ⟨y, hy, hyext, -⟩ := lotValue_attained H (show i - 1 ≤ n by omega)
    have hopt := gluePlan_optimal H hk hi hy hv
    refine ⟨_, hopt, (theorem_3_5_2_a (H.mono hk).1 hopt.1).2 ((lotForm_iff hopt.1).2 ?_), ?_, ?_⟩
    · intro m hm hpos
      rw [inventory_glue_lt d y (by
        by_contra hcon
        simp only [gluePlan, show ¬m < i by omega, show m ≠ i by omega, ↓reduceIte,
          lt_irrefl] at hpos)]
      rcases Nat.lt_or_ge m i with h1 | h1
      · refine lotForm_of_extreme (H.mono (show i - 1 ≤ n by omega)).1 hyext ⟨hm.1, by omega⟩ ?_
        simpa only [gluePlan, h1, ↓reduceIte] using hpos
      · obtain rfl : m = i := by
          by_contra hcon
          simp only [gluePlan, show ¬m < i by omega, hcon, ↓reduceIte, lt_irrefl] at hpos
        exact hy.1.2.2.2
    · simp only [gluePlan, lt_irrefl, ↓reduceIte]
      exact Finset.sum_pos (fun j hj => by
        have := Finset.mem_Ico.1 hj
        exact (H.mono hk).1 j ⟨by omega, by omega⟩) ⟨i, Finset.mem_Ico.2 ⟨le_rfl, by omega⟩⟩
    · intro t ht
      simp only [gluePlan, show ¬t < i by omega, show t ≠ i by omega, ↓reduceIte]
  · rintro ⟨x, hx, hext, hpos, hlast⟩
    exact lotValue_last H hk hx hext hpos hlast

/-- **Theorem 3.5.2(e)** (Topkis, p. 135): `J(k + 1)` is the set of the last periods with positive
production in the optimal production vectors of the `k` period problem, extreme points or not. -/
theorem theorem_3_5_2_e {g h : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {n k : ℕ} (H : LotModel g h d n)
    (hk : k ≤ n) :
    optimalPredecessors (lotCost g h d) (lotValue g h d) (k + 1) = lastPeriods g h d k := by
  ext i
  rw [theorem_3_5_2_e_extreme H hk]
  constructor
  · rintro ⟨x, hx, -, h1, h2⟩
    exact ⟨x, hx, h1, h2⟩
  · rintro ⟨x, hx, h1, h2⟩
    exact optimal_extreme_last (H.mono hk).1 (H.mono hk).2 (H.mono hk).3 hx h1 h2

/-! ### Corollary 3.5.1 -/

/-- **Corollary 3.5.1(a)** (Topkis, p. 138): if moreover `c(i', i'')` is submodular, then the set of
the last periods with positive production in the optimal plans of the `k` period problem is nonempty
and increasing in `k` on `{1, ..., n}`. -/
theorem corollary_3_5_1_a {g h : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {n : ℕ} (H : LotModel g h d n)
    (hc : SubmodularOn (fun p : ℕ × ℕ => lotCost g h d p.1 p.2) (acyclicEdges (n + 1))) :
    (∀ k ∈ Set.Icc 1 n, (lastPeriods g h d k).Nonempty) ∧
      IncreasingCorrOn (lastPeriods g h d) (Set.Icc 1 n) := by
  obtain ⟨h1, h2⟩ := theorem_3_5_1_a hc (lotValue g h d)
  constructor
  · intro k hk
    rw [← theorem_3_5_2_e H hk.2]
    exact h1 _ ⟨Nat.succ_le_succ hk.1, Nat.succ_le_succ hk.2⟩
  · intro k hk k' hk' hkk
    rw [← theorem_3_5_2_e H hk.2, ← theorem_3_5_2_e H hk'.2]
    exact h2 ⟨Nat.succ_le_succ hk.1, Nat.succ_le_succ hk.2⟩
      ⟨Nat.succ_le_succ hk'.1, Nat.succ_le_succ hk'.2⟩ (Nat.succ_le_succ hkk)

/-- **Corollary 3.5.1(b)** (Topkis, p. 138): if `j` is the last period with positive production in
an optimal plan of the `i - 2` period problem, then in the recursion for the `i - 1` period problem
it is enough to minimize over `j ≤ k ≤ i - 1`, and some element of `J(i)` is at least `j`. -/
theorem corollary_3_5_1_b {g h : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {n i j : ℕ} (H : LotModel g h d n)
    (hc : SubmodularOn (fun p : ℕ × ℕ => lotCost g h d p.1 p.2) (acyclicEdges (n + 1)))
    (hi : i ∈ Set.Icc 3 (n + 1)) (hj : j ∈ lastPeriods g h d (i - 2)) :
    IsLeast ((fun k => lotValue g h d k + lotCost g h d k i) '' Set.Icc j (i - 1))
      (lotValue g h d i) ∧
      ∃ j' ∈ optimalPredecessors (lotCost g h d) (lotValue g h d) i, j ≤ j' := by
  have hi' := hi
  obtain ⟨hi3, hin⟩ := hi'
  rw [← theorem_3_5_2_e H (show i - 2 ≤ n by omega), show i - 2 + 1 = i - 1 by omega] at hj
  have h1 := theorem_3_5_1_b hc (theorem_3_5_2_c H) hi hj
  refine ⟨h1, ?_⟩
  obtain ⟨k, hk, hkv⟩ := h1.1
  exact ⟨k, (mem_optimalPredecessors_iff (theorem_3_5_2_c H) hin).2
    ⟨⟨hj.1.1.trans hk.1, by have := hk.2; omega⟩, hkv⟩, hk.1⟩

/-- **Corollary 3.5.1(c)** (Topkis, p. 138): the latest period in which it is ever optimal to
produce for the last time in the `k` period problem is increasing in `k`. -/
theorem corollary_3_5_1_c_latest {g h : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {n : ℕ} (H : LotModel g h d n)
    (hc : SubmodularOn (fun p : ℕ × ℕ => lotCost g h d p.1 p.2) (acyclicEdges (n + 1)))
    {j : ℕ → ℕ} (hj : ∀ k ∈ Set.Icc 1 n, IsGreatest (lastPeriods g h d k) (j k)) :
    MonotoneOn j (Set.Icc 1 n) := fun k hk k' hk' hkk =>
  le_sup_left.trans
    ((hj k' hk').2 ((corollary_3_5_1_a H hc).2 hk hk' hkk (hj k hk).1 (hj k' hk').1).2)

/-- **Corollary 3.5.1(c)** (Topkis, p. 138): the earliest period in which it is ever optimal to
produce for the last time in the `k` period problem is increasing in `k`. -/
theorem corollary_3_5_1_c_earliest {g h : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {n : ℕ} (H : LotModel g h d n)
    (hc : SubmodularOn (fun p : ℕ × ℕ => lotCost g h d p.1 p.2) (acyclicEdges (n + 1)))
    {j : ℕ → ℕ} (hj : ∀ k ∈ Set.Icc 1 n, IsLeast (lastPeriods g h d k) (j k)) :
    MonotoneOn j (Set.Icc 1 n) := fun k hk k' hk' hkk =>
  ((hj k hk).2 ((corollary_3_5_1_a H hc).2 hk hk' hkk (hj k hk).1 (hj k' hk').1).1).trans
    inf_le_right

/-- **Corollary 3.5.1(d)** (Topkis, p. 138), the planning horizon: suppose some optimal plan of the
`i` period problem has positive production in period `i`. Then for each `i'` with `i < i' ≤ n` and
each optimal plan `y` of the `i - 1` period problem there is an optimal plan of the `i'` period
problem with the same production levels as `y` in the periods `1, ..., i - 1`. -/
theorem corollary_3_5_1_d {g h : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {n i i' : ℕ} (H : LotModel g h d n)
    (hc : SubmodularOn (fun p : ℕ × ℕ => lotCost g h d p.1 p.2) (acyclicEdges (n + 1)))
    (hi : ∃ x, IsOptimalPlan g h d i x ∧ 0 < x i) (hii : i < i') (hn : i' ≤ n) {y : ℕ → ℝ}
    (hy : IsOptimalPlan g h d (i - 1) y) :
    ∃ x, IsOptimalPlan g h d i' x ∧ ∀ t ∈ Set.Icc 1 (i - 1), x t = y t := by
  obtain ⟨x, hx, hpos⟩ := hi
  have hmem : i ∈ optimalPredecessors (lotCost g h d) (lotValue g h d) (i + 1) := by
    rw [theorem_3_5_2_e H (by omega)]
    exact ⟨x, hx, hpos, fun t ht => hx.1.1 t fun h => by have := h.2; omega⟩
  have hi1 : 1 ≤ i := hmem.1.1
  have key : ∀ m, i ≤ m → m ≤ n →
      ∃ x, IsOptimalPlan g h d m x ∧ ∀ t ∈ Set.Icc 1 (i - 1), x t = y t := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro him hmn
      obtain ⟨k, hk, hik⟩ := horizon_exists_predecessor (i := i + 1) (i' := m + 1) hc
        (lotValue g h d) (by simpa using hmem) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at hik
      obtain ⟨hk1, hkv⟩ := (mem_lotPredecessors H hmn).1 hk
      have hkm := hk1.2
      have hz : ∃ z, IsOptimalPlan g h d (k - 1) z ∧ ∀ t ∈ Set.Icc 1 (i - 1), z t = y t := by
        rcases hik.eq_or_lt with rfl | hlt
        · exact ⟨y, hy, fun _ _ => rfl⟩
        · exact ih (k - 1) (by omega) (by omega) (by omega)
      obtain ⟨z, hz1, hz2⟩ := hz
      refine ⟨_, gluePlan_optimal H hmn hk1 hz1 hkv, fun t ht => ?_⟩
      have := ht.2
      have := ht.1
      rw [← hz2 t ht]
      simp only [gluePlan, show t < k by omega, ↓reduceIte]
  exact key i' hii.le hn

/-! ### Costs that satisfy the assumptions -/

/-- A production cost with a fixed set-up cost `a` and a unit cost `b` (Topkis, p. 137). -/
noncomputable def setupCost (a b x : ℝ) : ℝ := if 0 < x then a + b * x else 0

/-- With a nonnegative set-up cost this production cost is concave on `[0, ∞)`. -/
theorem claim_3_5_setupCost_concave {a : ℝ} (b : ℝ) (ha : 0 ≤ a) :
    ConcaveOn ℝ (Set.Ici 0) (setupCost a b) := by
  refine ⟨convex_Ici 0, fun x hx y hy s t hs ht hst => ?_⟩
  have hx' : (0 : ℝ) ≤ x := hx
  have hy' : (0 : ℝ) ≤ y := hy
  have h1 : ∀ z : ℝ, 0 ≤ z → setupCost a b z ≤ a + b * z := fun z hz => by
    unfold setupCost
    split_ifs with h
    · exact le_rfl
    · obtain rfl : z = 0 := le_antisymm (not_lt.1 h) hz
      simpa using ha
  simp only [smul_eq_mul]
  by_cases hpos : 0 < s * x + t * y
  · have h2 : setupCost a b (s * x + t * y) = a + b * (s * x + t * y) := by
      simp only [setupCost, hpos, ↓reduceIte]
    have h3 : a = s * a + t * a := by rw [← add_mul, hst, one_mul]
    rw [h2]
    nlinarith [mul_le_mul_of_nonneg_left (h1 x hx') hs, mul_le_mul_of_nonneg_left (h1 y hy') ht]
  · have hsx := mul_nonneg hs hx'
    have hty := mul_nonneg ht hy'
    have h2 : ∀ r z : ℝ, r * z = 0 → 0 ≤ z → r * setupCost a b z = 0 := fun r z h hz => by
      rcases mul_eq_zero.1 h with rfl | rfl
      · simp
      · simp [setupCost]
    rw [h2 s x (by linarith) hx', h2 t y (by linarith) hy']
    simp only [setupCost, hpos, ↓reduceIte, add_zero, le_refl]

/-- The inequality behind `claim_3_5_lotCost_submodular`, for nodes `i ≤ k < l ≤ j`. -/
theorem lotCost_exchange {h : ℕ → ℝ → ℝ} {a b d : ℕ → ℝ} {n : ℕ}
    (hd : ∀ i ∈ Set.Icc 1 n, 0 < d i) (hh : ∀ i ∈ Set.Icc 1 n, MonotoneOn (h i) (Set.Ici 0))
    (hb : AntitoneOn b (Set.Icc 1 n)) {i k l j : ℕ} (h1 : 1 ≤ i) (hik : i ≤ k) (hkl : k < l)
    (hlj : l ≤ j) (hjn : j ≤ n + 1) :
    lotCost (fun t => setupCost (a t) (b t)) h d k j +
      lotCost (fun t => setupCost (a t) (b t)) h d i l ≤
    lotCost (fun t => setupCost (a t) (b t)) h d i j +
      lotCost (fun t => setupCost (a t) (b t)) h d k l := by
  have hpos : ∀ u v, 1 ≤ u → u < v → v ≤ n + 1 → 0 < ∑ t ∈ Finset.Ico u v, d t :=
      fun u v hu huv _ =>
    Finset.sum_pos (fun t ht => by
      have := Finset.mem_Ico.1 ht
      exact hd t ⟨by omega, by omega⟩) ⟨u, Finset.mem_Ico.2 ⟨le_rfl, huv⟩⟩
  have hnn : ∀ u v, 1 ≤ u → v ≤ n + 1 → 0 ≤ ∑ t ∈ Finset.Ico u v, d t := fun u v hu hv =>
    Finset.sum_nonneg fun t ht => by
      have := Finset.mem_Ico.1 ht
      exact (hd t ⟨by omega, by omega⟩).le
  have hcost : ∀ u v, 1 ≤ u → u < v → v ≤ n + 1 →
      lotCost (fun t => setupCost (a t) (b t)) h d u v = a u + b u * ∑ t ∈ Finset.Ico u v, d t +
        ∑ t ∈ Finset.Ico u v, h t (∑ s ∈ Finset.Ico (t + 1) v, d s) := fun u v hu huv hv => by
    simp only [lotCost, setupCost, hpos u v hu huv hv, ↓reduceIte, lt_irrefl,
      Finset.sum_const_zero, add_zero]
  rw [hcost k j (by omega) (by omega) hjn, hcost i l h1 (by omega) (by omega),
    hcost i j h1 (by omega) hjn, hcost k l (by omega) hkl (by omega)]
  have e1 := Finset.sum_Ico_consecutive d (show i ≤ l by omega) hlj
  have e2 := Finset.sum_Ico_consecutive d hkl.le hlj
  have e3 := Finset.sum_Ico_consecutive (fun t => h t (∑ s ∈ Finset.Ico (t + 1) j, d s)) hik
    (show k ≤ j by omega)
  have e4 := Finset.sum_Ico_consecutive (fun t => h t (∑ s ∈ Finset.Ico (t + 1) l, d s)) hik hkl.le
  have e5 : ∑ t ∈ Finset.Ico i k, h t (∑ s ∈ Finset.Ico (t + 1) l, d s) ≤
      ∑ t ∈ Finset.Ico i k, h t (∑ s ∈ Finset.Ico (t + 1) j, d s) :=
    Finset.sum_le_sum fun t ht => by
      have ht' := Finset.mem_Ico.1 ht
      refine hh t ⟨by omega, by omega⟩ (hnn _ _ (by omega) (by omega))
        (hnn _ _ (by omega) hjn) ?_
      rw [← Finset.sum_Ico_consecutive d (show t + 1 ≤ l by omega) hlj]
      linarith [hnn l j (by omega) hjn]
  have e6 : b k ≤ b i := hb ⟨h1, by omega⟩ ⟨by omega, by omega⟩ hik
  have e7 := mul_le_mul_of_nonneg_right e6 (hnn l j (by omega) hjn)
  rw [← e1, ← e2, ← e3, ← e4]
  linarith

/-- **Sufficient conditions for Corollary 3.5.1** (Topkis, p. 137): if the holding costs are
increasing and the production cost consists of a fixed set-up cost `a i` and a linear term `b i * x`
with `b i` decreasing in `i`, then `c(i', i'')` is submodular on the set of edges. (Concave holding
costs and `a i ≥ 0` are needed for Theorem 3.5.2, not for this statement.) -/
theorem claim_3_5_lotCost_submodular {h : ℕ → ℝ → ℝ} {a b d : ℕ → ℝ} {n : ℕ}
    (hd : ∀ i ∈ Set.Icc 1 n, 0 < d i) (hh : ∀ i ∈ Set.Icc 1 n, MonotoneOn (h i) (Set.Ici 0))
    (hb : AntitoneOn b (Set.Icc 1 n)) :
    SubmodularOn (fun p : ℕ × ℕ => lotCost (fun t => setupCost (a t) (b t)) h d p.1 p.2)
      (acyclicEdges (n + 1)) := by
  rintro ⟨i, j⟩ ⟨h1, h2, h3⟩ ⟨k, l⟩ ⟨h4, h5, h6⟩
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk] at *
  rcases le_total i k with h | h <;> rcases le_total j l with h' | h' <;>
    simp only [h, h', sup_of_le_left, sup_of_le_right, inf_of_le_left, inf_of_le_right]
  · linarith
  · linarith [lotCost_exchange (a := a) hd hh hb h1 h h5 h' h3]
  · linarith [lotCost_exchange (a := a) hd hh hb h4 h h2 h' h6]
  · linarith

/-- The two sets of conditions together (Topkis, p. 137): with nonnegative set-up costs, decreasing
unit costs, and concave increasing holding costs, all assumptions of Corollary 3.5.1 hold. -/
theorem claim_3_5_corollary_conditions {h : ℕ → ℝ → ℝ} {a b d : ℕ → ℝ} {n : ℕ}
    (hd : ∀ i ∈ Set.Icc 1 n, 0 < d i) (hh : ∀ i ∈ Set.Icc 1 n, MonotoneOn (h i) (Set.Ici 0))
    (hhc : ∀ i ∈ Set.Icc 1 n, ConcaveOn ℝ (Set.Ici 0) (h i)) (ha : ∀ i ∈ Set.Icc 1 n, 0 ≤ a i)
    (hb : AntitoneOn b (Set.Icc 1 n)) :
    LotModel (fun t => setupCost (a t) (b t)) h d n ∧
      SubmodularOn (fun p : ℕ × ℕ => lotCost (fun t => setupCost (a t) (b t)) h d p.1 p.2)
        (acyclicEdges (n + 1)) :=
  ⟨⟨hd, fun i hi => claim_3_5_setupCost_concave (b i) (ha i hi), hhc⟩,
    claim_3_5_lotCost_submodular hd hh hb⟩

/-- A concrete model: unit demands, set-up cost `3`, unit production cost `1` and unit holding cost
`1`. -/
theorem lotModel_instance (n : ℕ) :
    LotModel (fun _ => setupCost 3 1) (fun _ z => z) (fun _ => 1) n ∧
      SubmodularOn (fun p : ℕ × ℕ =>
        lotCost (fun _ => setupCost 3 1) (fun _ z => z) (fun _ => 1) p.1 p.2)
        (acyclicEdges (n + 1)) :=
  claim_3_5_corollary_conditions (a := fun _ => 3) (b := fun _ => 1) (fun _ _ => one_pos)
    (fun _ _ => monotoneOn_id) (fun _ _ => concaveOn_id (convex_Ici 0)) (fun _ _ => by norm_num)
    fun _ _ _ _ _ => le_rfl

end Topkis.NetworksPlanning
