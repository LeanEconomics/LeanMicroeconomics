/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Data.List.Chain
import TopkisComparativeStatics.IncreasingSelections

/-!
# Minimum cost paths in an acyclic network

Topkis, *Supermodularity and Complementarity*, Section 3.5.1, pp. 132-134.

* `IsPath`, `pathCost`: directed paths, as lists of nodes, and their costs, for any set of nodes.
* `acyclicEdge n`: the acyclic network of the book, with nodes `1, ..., n` and an edge from `i`
  to `j` exactly when `i < j`. `minPathCost c n i` is the infimum of the costs of the paths from
  node `1` to node `i`; `claim_3_5_minPathCost` shows that it is attained.
* `PathRecursion c n f`: the dynamic programming recursion (3.5.1). It has the unique solution
  `minPathCost c n` (`claim_3_5_recursion`, `claim_3_5_recursion_unique`), so the theorems below
  are stated for any `f` with `PathRecursion c n f`.
* `optimalPredecessors c f i`: the set `J(i)`.
* `theorem_3_5_1_a` to `theorem_3_5_1_d`: Theorem 3.5.1.
-/

namespace Topkis.NetworksPlanning

open Topkis.Lattices Topkis.SupermodularFunctions

/-! ### Directed networks -/

/-- A **path** from node `a` to node `b` in the network with edge relation `E` (Topkis, p. 132): a
finite sequence of nodes from `a` to `b` in which consecutive nodes are joined by edges. -/
def IsPath {V : Type*} (E : V → V → Prop) (a b : V) (l : List V) : Prop :=
  l.IsChain E ∧ l.head? = some a ∧ l.getLast? = some b

/-- The **cost of a path** (Topkis, p. 132): the sum of the costs of its edges. -/
def pathCost {V : Type*} (c : V → V → ℝ) : List V → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: l => c a b + pathCost c (b :: l)

/-- Adding a last node to a path adds the cost of the last edge. -/
theorem pathCost_concat {V : Type*} (c : V → V → ℝ) {k : V} (i : V) :
    ∀ {l : List V}, l.getLast? = some k → pathCost c (l ++ [i]) = pathCost c l + c k i
  | [], h => by simp at h
  | [a], h => by
    have h1 : a = k := by simpa using h
    subst h1
    simp [pathCost]
  | a :: b :: l, h => by
    have h1 := pathCost_concat c i (l := b :: l) (by simpa using h)
    simp only [List.cons_append] at h1 ⊢
    simp only [pathCost, h1]
    ring

/-- A path followed by an edge is a path. -/
theorem IsPath.concat {V : Type*} {E : V → V → Prop} {a k i : V} {l : List V}
    (h : IsPath E a k l) (hE : E k i) : IsPath E a i (l ++ [i]) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨List.isChain_append.2 ⟨h1, List.isChain_singleton _, ?_⟩, ?_, by simp⟩
  · intro x hx y hy
    have hx' : k = x := by simpa [h3] using hx
    have hy' : i = y := by simpa using hy
    exact hx' ▸ hy' ▸ hE
  · cases l with
    | nil => simp at h2
    | cons b l => simpa using h2

/-- A path is a single node or a path followed by an edge. -/
theorem IsPath.eq_or_concat {V : Type*} {E : V → V → Prop} {a i : V} {l : List V}
    (h : IsPath E a i l) :
    (l = [a] ∧ a = i) ∨ ∃ l' k, l = l' ++ [i] ∧ IsPath E a k l' ∧ E k i := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases List.eq_nil_or_concat l with rfl | ⟨l', b, rfl⟩
  · simp at h2
  rw [List.concat_eq_append] at *
  have hb : b = i := by simpa using h3
  subst hb
  cases l' with
  | nil =>
    have : b = a := by simpa using h2
    subst this
    exact Or.inl ⟨rfl, rfl⟩
  | cons d l =>
    obtain ⟨k, hk⟩ : ∃ k, (d :: l).getLast? = some k :=
      ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil d l)⟩
    obtain ⟨h4, -, h5⟩ := List.isChain_append.1 h1
    exact Or.inr ⟨d :: l, k, rfl, ⟨h4, by simpa using h2, hk⟩, h5 k (by simp [hk]) b (by simp)⟩

/-! ### The acyclic network -/

/-- The edges of the **acyclic network** with nodes `1, ..., n` (Topkis, p. 132). -/
def acyclicEdge (n i j : ℕ) : Prop := 1 ≤ i ∧ i < j ∧ j ≤ n

/-- The set of edges of the acyclic network, as a set of ordered pairs. -/
def acyclicEdges (n : ℕ) : Set (ℕ × ℕ) := {p | 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n}

/-- The set of edges of the acyclic network is a sublattice (Topkis, p. 132). The corresponding
subset of the plane is treated in Example 2.2.7(d). -/
theorem claim_3_5_edges_sublattice (n : ℕ) : IsSublattice (acyclicEdges n) := by
  constructor
  · rintro ⟨i, j⟩ ⟨h1, h2, h3⟩ ⟨k, l⟩ ⟨h4, h5, h6⟩
    simp only [acyclicEdges, Set.mem_ofPred_eq, Prod.mk_sup_mk] at *
    omega
  · rintro ⟨i, j⟩ ⟨h1, h2, h3⟩ ⟨k, l⟩ ⟨h4, h5, h6⟩
    simp only [acyclicEdges, Set.mem_ofPred_eq, Prod.mk_inf_mk] at *
    omega

/-- The paths from node `1` to node `i` in the acyclic network. -/
def pathsTo (n i : ℕ) : Set (List ℕ) := {l | IsPath (acyclicEdge n) 1 i l}

/-- The cost of a minimum cost path from node `1` to node `i` (Topkis, p. 132). -/
noncomputable def minPathCost (c : ℕ → ℕ → ℝ) (n i : ℕ) : ℝ := sInf (pathCost c '' pathsTo n i)

/-- `l` is a **minimum cost path** from node `1` to node `i` (Topkis, p. 132). -/
def IsMinPath (c : ℕ → ℕ → ℝ) (n i : ℕ) (l : List ℕ) : Prop :=
  l ∈ pathsTo n i ∧ ∀ l' ∈ pathsTo n i, pathCost c l ≤ pathCost c l'

/-- The dynamic programming **recursion (3.5.1)** (Topkis, p. 132): `f 1 = 0`, and `f i` is the
minimum of `f k + c k i` over `1 ≤ k ≤ i - 1` for `1 < i ≤ n`. -/
def PathRecursion (c : ℕ → ℕ → ℝ) (n : ℕ) (f : ℕ → ℝ) : Prop :=
  f 1 = 0 ∧ ∀ i, 1 < i → i ≤ n → IsLeast ((fun k => f k + c k i) '' Set.Ico 1 i) (f i)

/-- The set `J(i)` of the nodes that are optimal in (3.5.1) given `i` (Topkis, p. 132). -/
def optimalPredecessors (c : ℕ → ℕ → ℝ) (f : ℕ → ℝ) (i : ℕ) : Set ℕ :=
  {k | k ∈ Set.Ico 1 i ∧ ∀ m ∈ Set.Ico 1 i, f k + c k i ≤ f m + c m i}

/-- The end of a path that starts at node `1` is a node, and only the one-node path ends at `1`. -/
theorem path_end {n i : ℕ} {l : List ℕ} (h : l ∈ pathsTo n i) :
    (l = [1] ∧ i = 1) ∨ (1 < i ∧ i ≤ n ∧ ∃ l' k, l = l' ++ [i] ∧ l' ∈ pathsTo n k ∧
      k ∈ Set.Ico 1 i) := by
  rcases h.eq_or_concat with ⟨h1, h2⟩ | ⟨l', k, h1, h2, h3, h4, h5⟩
  · exact Or.inl ⟨h1, h2.symm⟩
  · exact Or.inr ⟨by omega, h5, l', k, h1, h2, h3, h4⟩

/-- The one-node path. -/
theorem path_one (n : ℕ) : [1] ∈ pathsTo n 1 := ⟨List.isChain_singleton _, rfl, rfl⟩

/-- A path to `k` followed by the edge from `k` to `i`. -/
theorem path_concat {n i k : ℕ} {l : List ℕ} (h : l ∈ pathsTo n k) (hk : k ∈ Set.Ico 1 i)
    (hi : i ≤ n) : l ++ [i] ∈ pathsTo n i := IsPath.concat h ⟨hk.1, hk.2, hi⟩

/-- The least of finitely many numbers is attained. -/
theorem path_exists_min (F : ℕ → ℝ) {i : ℕ} (hi : 1 < i) :
    ∃ k ∈ Set.Ico 1 i, ∀ m ∈ Set.Ico 1 i, F k ≤ F m := by
  obtain ⟨k, hk, h⟩ := Set.exists_min_image (Set.Ico 1 i) F (Set.finite_Ico 1 i) ⟨1, le_rfl, hi⟩
  exact ⟨k, hk, h⟩

/-- In a solution of (3.5.1) the values are the lengths of the shortest paths. -/
theorem path_isLeast {c : ℕ → ℕ → ℝ} {n : ℕ} {f : ℕ → ℝ} (hf : PathRecursion c n f) {i : ℕ}
    (h1 : 1 ≤ i) (hn : i ≤ n) : IsLeast (pathCost c '' pathsTo n i) (f i) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases h1.eq_or_lt with rfl | h1
    · refine ⟨⟨[1], path_one n, by simp [pathCost, hf.1]⟩, ?_⟩
      rintro _ ⟨l, hl, rfl⟩
      rcases path_end hl with ⟨rfl, -⟩ | ⟨h, -⟩
      · simp [pathCost, hf.1]
      · omega
    · obtain ⟨⟨k, hk, hfk⟩, hle⟩ := hf.2 i h1 hn
      dsimp only at hfk
      refine ⟨?_, ?_⟩
      · obtain ⟨l, hl, hc⟩ := (ih k hk.2 hk.1 (by have := hk.2; omega)).1
        exact ⟨l ++ [i], path_concat hl hk hn, by rw [pathCost_concat c i hl.2.2, hc, hfk]⟩
      · rintro _ ⟨l, hl, rfl⟩
        rcases path_end hl with ⟨-, h⟩ | ⟨-, -, l', m, rfl, hl', hm⟩
        · omega
        · rw [pathCost_concat c i hl'.2.2]
          have h2 := (ih m hm.2 hm.1 (by have := hm.2; omega)).2 ⟨l', hl', rfl⟩
          have h3 := hle ⟨m, hm, rfl⟩
          dsimp only at h3
          linarith

/-- A solution of the recursion (3.5.1) is unique on the nodes (Topkis, p. 132: the values are
computed one after the other), and its values are the minimum costs of the paths from node `1`. -/
theorem claim_3_5_recursion_unique {c : ℕ → ℕ → ℝ} {n : ℕ} {f : ℕ → ℝ}
    (hf : PathRecursion c n f) {i : ℕ} (h1 : 1 ≤ i) (hn : i ≤ n) : f i = minPathCost c n i :=
  (path_isLeast hf h1 hn).csInf_eq.symm

/-- The recursion (3.5.1) has a solution. -/
theorem path_exists_recursion (c : ℕ → ℕ → ℝ) (n : ℕ) : ∃ f, PathRecursion c n f := by
  induction n with
  | zero => exact ⟨fun _ => 0, rfl, fun i h1 h2 => by omega⟩
  | succ n ih =>
    obtain ⟨f, hf1, hf⟩ := ih
    rcases Nat.lt_or_ge n 1 with hn | hn
    · exact ⟨f, hf1, fun i h1 h2 => by omega⟩
    obtain ⟨k, hk, hmin⟩ := path_exists_min (fun k => f k + c k (n + 1)) (i := n + 1) (by omega)
    have hne : ∀ m, m ∈ Set.Ico 1 (n + 1) → m ≠ n + 1 := fun m hm => hm.2.ne
    refine ⟨Function.update f (n + 1) (f k + c k (n + 1)), ?_, fun i h1 h2 => ?_⟩
    · rw [Function.update_of_ne (by omega), hf1]
    · rcases Nat.lt_or_ge n i with h3 | h3
      · obtain rfl : i = n + 1 := by omega
        rw [Function.update_self]
        refine ⟨⟨k, hk, by simp only [Function.update_of_ne (hne k hk)]⟩, ?_⟩
        rintro _ ⟨m, hm, rfl⟩
        simp only [Function.update_of_ne (hne m hm)]
        exact hmin m hm
      · rw [Function.update_of_ne (by omega)]
        have h4 := hf i h1 h3
        rwa [Set.image_congr (g := fun k => f k + c k i) fun m hm => by
          rw [Function.update_of_ne (by have := hm.2; omega)]]

/-- **Recursion (3.5.1)** (Topkis, p. 132): the costs of the minimum cost paths from node `1`
satisfy the dynamic programming recursion. -/
theorem claim_3_5_recursion (c : ℕ → ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    PathRecursion c n (minPathCost c n) := by
  obtain ⟨f, hf⟩ := path_exists_recursion c n
  have h := fun i h1 hi => claim_3_5_recursion_unique hf (i := i) h1 hi
  refine ⟨(h 1 le_rfl hn).symm.trans hf.1, fun i h1 hi => ?_⟩
  have h2 := hf.2 i h1 hi
  rw [← h i h1.le hi]
  rwa [Set.image_congr (g := fun k => f k + c k i) fun m hm => by
    rw [← h m hm.1 (by have := hm.2; omega)]]

/-- For each node there is a minimum cost path from node `1`, with cost `minPathCost c n i`. -/
theorem claim_3_5_minPathCost (c : ℕ → ℕ → ℝ) {n i : ℕ} (h1 : 1 ≤ i) (hn : i ≤ n) :
    IsLeast (pathCost c '' pathsTo n i) (minPathCost c n i) :=
  path_isLeast (claim_3_5_recursion c (h1.trans hn)) h1 hn

/-- A path is a minimum cost path exactly when its cost is the value of the recursion. -/
theorem isMinPath_iff {c : ℕ → ℕ → ℝ} {n : ℕ} {f : ℕ → ℝ} (hf : PathRecursion c n f) {i : ℕ}
    (h1 : 1 ≤ i) (hn : i ≤ n) {l : List ℕ} :
    IsMinPath c n i l ↔ l ∈ pathsTo n i ∧ pathCost c l = f i := by
  have h := path_isLeast hf h1 hn
  constructor
  · rintro ⟨hl, hmin⟩
    obtain ⟨l', hl', hc⟩ := h.1
    exact ⟨hl, le_antisymm (hc ▸ hmin l' hl') (h.2 ⟨l, hl, rfl⟩)⟩
  · rintro ⟨hl, hc⟩
    exact ⟨hl, fun l' hl' => hc ▸ h.2 ⟨l', hl', rfl⟩⟩

/-- `k` is in `J(i)` exactly when it attains the minimum in (3.5.1). -/
theorem mem_optimalPredecessors_iff {c : ℕ → ℕ → ℝ} {n : ℕ} {f : ℕ → ℝ}
    (hf : PathRecursion c n f) {i k : ℕ} (hn : i ≤ n) :
    k ∈ optimalPredecessors c f i ↔ k ∈ Set.Ico 1 i ∧ f k + c k i = f i := by
  constructor
  · rintro ⟨hk, h⟩
    obtain ⟨⟨m, hm, hfm⟩, hle⟩ := hf.2 i (hk.1.trans_lt hk.2) hn
    exact ⟨hk, le_antisymm (hfm ▸ h m hm) (hle ⟨k, hk, rfl⟩)⟩
  · rintro ⟨hk, h⟩
    exact ⟨hk, fun m hm => h ▸ (hf.2 i (hk.1.trans_lt hk.2) hn).2 ⟨m, hm, rfl⟩⟩

/-- `J(i)` is nonempty for `i ≥ 2`. -/
theorem optimalPredecessors_nonempty (c : ℕ → ℕ → ℝ) (f : ℕ → ℝ) {i : ℕ} (hi : 1 < i) :
    (optimalPredecessors c f i).Nonempty := path_exists_min (fun k => f k + c k i) hi

/-- **Construction of the minimum cost paths** (Topkis, p. 132): a minimum cost path to a node of
`J(i)` followed by the edge to `i` is a minimum cost path to `i`, and every minimum cost path to a
node `i > 1` arises in this way. -/
theorem claim_3_5_minPath_iff {c : ℕ → ℕ → ℝ} {n : ℕ} {f : ℕ → ℝ} (hf : PathRecursion c n f)
    {i : ℕ} (h1 : 1 < i) (hn : i ≤ n) (l : List ℕ) :
    IsMinPath c n i l ↔ ∃ k ∈ optimalPredecessors c f i, ∃ l', IsMinPath c n k l' ∧
      l = l' ++ [i] := by
  constructor
  · intro h
    obtain ⟨hl, hc⟩ := (isMinPath_iff hf h1.le hn).1 h
    rcases path_end hl with ⟨-, h2⟩ | ⟨-, -, l', k, rfl, hl', hk⟩
    · omega
    have hkn : k ≤ n := by have := hk.2; omega
    rw [pathCost_concat c i hl'.2.2] at hc
    have h2 := (path_isLeast hf hk.1 hkn).2 ⟨l', hl', rfl⟩
    have h3 := (hf.2 i h1 hn).2 ⟨k, hk, rfl⟩
    dsimp only at h3
    exact ⟨k, (mem_optimalPredecessors_iff hf hn).2 ⟨hk, by linarith⟩, l',
      (isMinPath_iff hf hk.1 hkn).2 ⟨hl', by linarith⟩, rfl⟩
  · rintro ⟨k, hk, l', hl', rfl⟩
    obtain ⟨hk1, hk2⟩ := (mem_optimalPredecessors_iff hf hn).1 hk
    have hkn : k ≤ n := by have := hk1.2; omega
    obtain ⟨h2, h3⟩ := (isMinPath_iff hf hk1.1 hkn).1 hl'
    exact (isMinPath_iff hf h1.le hn).2 ⟨path_concat h2 hk1 hn, by
      rw [pathCost_concat c i h2.2.2, h3, hk2]⟩

/-- The one-node path is a minimum cost path from node `1` to itself. -/
theorem isMinPath_one (c : ℕ → ℕ → ℝ) (n : ℕ) : IsMinPath c n 1 [1] := by
  refine ⟨path_one n, fun l hl => ?_⟩
  rcases path_end hl with ⟨rfl, -⟩ | ⟨h, -⟩
  · exact le_rfl
  · omega

/-- The path traced backwards from node `i` (Topkis, pp. 132-133): the node before `i` is `j i`,
the node before that is `j (j i)`, and so on until node `1` is reached. -/
def backwardPath (j : ℕ → ℕ) (i : ℕ) : List ℕ :=
  if _h : 1 ≤ j i ∧ j i < i then backwardPath j (j i) ++ [i] else [i]
termination_by i
decreasing_by omega

/-- **Tracing backwards** (Topkis, pp. 132-133): if `j k` is an element of `J(k)` for each node
`k > 1`, then the path traced backwards from node `i` is a minimum cost path from node `1`. -/
theorem claim_3_5_backwardPath {c : ℕ → ℕ → ℝ} {n : ℕ} {f : ℕ → ℝ} (hf : PathRecursion c n f)
    {j : ℕ → ℕ} (hj : ∀ k, 1 < k → k ≤ n → j k ∈ optimalPredecessors c f k) {i : ℕ}
    (h1 : 1 ≤ i) (hn : i ≤ n) : IsMinPath c n i (backwardPath j i) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rw [backwardPath]
    rcases h1.eq_or_lt with rfl | h1
    · split_ifs
      · omega
      · exact isMinPath_one c n
    · have h2 := hj i h1 hn
      have h3 := h2.1.2
      split_ifs with h
      · exact (claim_3_5_minPath_iff hf h1 hn _).2
          ⟨j i, h2, _, ih (j i) h.2 h.1 (by omega), rfl⟩
      · exact absurd h2.1 h

/-! ### Theorem 3.5.1 -/

/-- **Theorem 3.5.1(a)** (Topkis, p. 133): if the edge cost is submodular on the set of edges, then
the set `J(i)` of optimal penultimate nodes is nonempty and increasing in `i` on `{2, ..., n}`. -/
theorem theorem_3_5_1_a {c : ℕ → ℕ → ℝ} {n : ℕ}
    (hc : SubmodularOn (fun p : ℕ × ℕ => c p.1 p.2) (acyclicEdges n)) (f : ℕ → ℝ) :
    (∀ i ∈ Set.Icc 2 n, (optimalPredecessors c f i).Nonempty) ∧
      IncreasingCorrOn (optimalPredecessors c f) (Set.Icc 2 n) := by
  refine ⟨fun i hi => optimalPredecessors_nonempty c f hi.1, ?_⟩
  rintro i hi i' hi' hii k ⟨hk, hkm⟩ k' ⟨hk', hkm'⟩
  rcases le_total k k' with h | h
  · rw [inf_eq_left.2 h, sup_eq_right.2 h]
    exact ⟨⟨hk, hkm⟩, hk', hkm'⟩
  · rw [inf_eq_right.2 h, sup_eq_left.2 h]
    have h1 : k' ∈ Set.Ico 1 i := ⟨hk'.1, h.trans_lt hk.2⟩
    have h2 : k ∈ Set.Ico 1 i' := ⟨hk.1, hk.2.trans_le hii⟩
    have h3 := hc (x := (k, i)) ⟨hk.1, hk.2, hi.2⟩ (y := (k', i')) ⟨hk'.1, hk'.2, hi'.2⟩
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 h, inf_eq_right.2 h,
      sup_eq_right.2 hii, inf_eq_left.2 hii] at h3
    have h4 := hkm k' h1
    have h5 := hkm' k h2
    exact ⟨⟨h1, fun m hm => by linarith [hkm m hm]⟩, h2, fun m hm => by linarith [hkm' m hm]⟩

/-- **Theorem 3.5.1(b)** (Topkis, p. 133): for `i` in `{3, ..., n}` and any `j` in `J(i - 1)`, the
minimum in (3.5.1) may be taken over `j ≤ k ≤ i - 1` only. -/
theorem theorem_3_5_1_b {c : ℕ → ℕ → ℝ} {n : ℕ}
    (hc : SubmodularOn (fun p : ℕ × ℕ => c p.1 p.2) (acyclicEdges n)) {f : ℕ → ℝ}
    (hf : PathRecursion c n f) {i j : ℕ} (hi : i ∈ Set.Icc 3 n)
    (hj : j ∈ optimalPredecessors c f (i - 1)) :
    IsLeast ((fun k => f k + c k i) '' Set.Icc j (i - 1)) (f i) := by
  obtain ⟨hi3, hin⟩ := hi
  obtain ⟨k, hk⟩ := optimalPredecessors_nonempty c f (i := i) (by omega)
  have h1 := ((theorem_3_5_1_a hc f).2 (s := i - 1) ⟨by omega, by omega⟩ (t := i) ⟨by omega, hin⟩
    (by omega) hj hk).2
  obtain ⟨h2, h3⟩ := (mem_optimalPredecessors_iff hf hin).1 h1
  refine ⟨⟨j ⊔ k, ⟨le_sup_left, by have := h2.2; omega⟩, h3⟩, ?_⟩
  rintro _ ⟨m, hm, rfl⟩
  exact (hf.2 i (by omega) hin).2 ⟨m, ⟨hj.1.1.trans hm.1, by have := hm.2; omega⟩, rfl⟩

/-- **Theorem 3.5.1(b)** (Topkis, p. 133), "can replace (3.5.1)": the recursion with the reduced
ranges of minimization determines the same values. -/
theorem theorem_3_5_1_b_replaces {c : ℕ → ℕ → ℝ} {n : ℕ}
    (hc : SubmodularOn (fun p : ℕ × ℕ => c p.1 p.2) (acyclicEdges n)) {f g : ℕ → ℝ}
    (hf : PathRecursion c n f) {j : ℕ → ℕ}
    (hj : ∀ i ∈ Set.Icc 2 n, j i ∈ optimalPredecessors c f i) (hg1 : g 1 = 0)
    (hg2 : g 2 = g 1 + c 1 2)
    (hg : ∀ i ∈ Set.Icc 3 n,
      IsLeast ((fun k => g k + c k i) '' Set.Icc (j (i - 1)) (i - 1)) (g i)) :
    ∀ i ∈ Set.Icc 1 n, g i = f i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rintro ⟨h1, hn⟩
    rcases Nat.lt_or_ge i 3 with h3 | h3
    · obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
      · rw [hg1, hf.1]
      · obtain ⟨⟨k, hk, hfk⟩, -⟩ := hf.2 2 one_lt_two hn
        obtain rfl : k = 1 := by have := hk.1; have := hk.2; omega
        rw [hg2, hg1, ← hf.1]
        exact hfk
    · have h4 := hj (i - 1) ⟨by omega, by omega⟩
      have h5 := hg i ⟨h3, hn⟩
      rw [Set.image_congr (g := fun k => f k + c k i) fun m hm => by
        rw [ih m (by have := hm.2; omega) ⟨h4.1.1.trans hm.1, by have := hm.2; omega⟩]] at h5
      exact h5.unique (theorem_3_5_1_b hc hf ⟨h3, hn⟩ h4)

/-- **Theorem 3.5.1(c)** (Topkis, p. 133): the greatest element of `J(i)` is increasing in `i`. -/
theorem theorem_3_5_1_c_greatest {c : ℕ → ℕ → ℝ} {n : ℕ}
    (hc : SubmodularOn (fun p : ℕ × ℕ => c p.1 p.2) (acyclicEdges n)) (f : ℕ → ℝ) {j : ℕ → ℕ}
    (hj : ∀ i ∈ Set.Icc 2 n, IsGreatest (optimalPredecessors c f i) (j i)) :
    MonotoneOn j (Set.Icc 2 n) := fun i hi i' hi' h =>
  le_sup_left.trans
    ((hj i' hi').2 ((theorem_3_5_1_a hc f).2 hi hi' h (hj i hi).1 (hj i' hi').1).2)

/-- **Theorem 3.5.1(c)** (Topkis, p. 133): the least element of `J(i)` is increasing in `i`. -/
theorem theorem_3_5_1_c_least {c : ℕ → ℕ → ℝ} {n : ℕ}
    (hc : SubmodularOn (fun p : ℕ × ℕ => c p.1 p.2) (acyclicEdges n)) (f : ℕ → ℝ) {j : ℕ → ℕ}
    (hj : ∀ i ∈ Set.Icc 2 n, IsLeast (optimalPredecessors c f i) (j i)) :
    MonotoneOn j (Set.Icc 2 n) := fun i hi i' hi' h =>
  ((hj i hi).2 ((theorem_3_5_1_a hc f).2 hi hi' h (hj i hi).1 (hj i' hi').1).1).trans
    inf_le_right

/-- `J(i)` has a greatest and a least element for `i ≥ 2`. -/
theorem optimalPredecessors_extremes (c : ℕ → ℕ → ℝ) (f : ℕ → ℝ) {i : ℕ} (hi : 1 < i) :
    (∃ k, IsGreatest (optimalPredecessors c f i) k) ∧ ∃ k, IsLeast (optimalPredecessors c f i) k :=
  have hne := optimalPredecessors_nonempty c f hi
  have hfin : (optimalPredecessors c f i).Finite := (Set.finite_Ico 1 i).subset fun _ h => h.1
  ⟨⟨_, hne.csSup_mem hfin, fun _ h => le_csSup hfin.bddAbove h⟩,
    ⟨_, hne.csInf_mem hfin, fun _ h => csInf_le hfin.bddBelow h⟩⟩

/-- If `i - 1` is in `J(i)`, then each later node has an optimal penultimate node that is at least
`i - 1`. This drives the planning horizon results. -/
theorem horizon_exists_predecessor {c : ℕ → ℕ → ℝ} {n : ℕ}
    (hc : SubmodularOn (fun p : ℕ × ℕ => c p.1 p.2) (acyclicEdges n)) (f : ℕ → ℝ) {i i' : ℕ}
    (hi : i - 1 ∈ optimalPredecessors c f i) (hii : i ≤ i') (hn : i' ≤ n) :
    ∃ k ∈ optimalPredecessors c f i', i - 1 ≤ k := by
  have h1 : 1 < i := hi.1.1.trans_lt hi.1.2
  obtain ⟨k, hk⟩ := optimalPredecessors_nonempty c f (h1.trans_le hii)
  exact ⟨_, ((theorem_3_5_1_a hc f).2 ⟨h1, hii.trans hn⟩ ⟨h1.trans_le hii, hn⟩ hii hi hk).2,
    le_sup_left⟩

/-- **Planning horizon** (Topkis, p. 133): if `i - 1` is in `J(i)`, then any minimum cost path to
node `i - 1` is the initial part of a minimum cost path to each node `i' ≥ i`. The initial part
depends only on the costs of the edges between the nodes `1, ..., i`. -/
theorem claim_3_5_planning_horizon {c : ℕ → ℕ → ℝ} {n : ℕ}
    (hc : SubmodularOn (fun p : ℕ × ℕ => c p.1 p.2) (acyclicEdges n)) {f : ℕ → ℝ}
    (hf : PathRecursion c n f) {i : ℕ} (hi : i - 1 ∈ optimalPredecessors c f i) {l : List ℕ}
    (hl : IsMinPath c n (i - 1) l) {i' : ℕ} (hii : i ≤ i') (hn : i' ≤ n) :
    ∃ l', IsMinPath c n i' l' ∧ l <+: l' := by
  have h0 : 1 < i := hi.1.1.trans_lt hi.1.2
  induction i' using Nat.strong_induction_on with
  | _ m ih =>
    obtain ⟨k, hk, hik⟩ := horizon_exists_predecessor hc f hi hii hn
    have hkm := hk.1.2
    have h : ∃ l', IsMinPath c n k l' ∧ l <+: l' := by
      rcases hik.eq_or_lt with rfl | h2
      · exact ⟨l, hl, List.prefix_rfl⟩
      · exact ih k hkm (by omega) (by omega)
    obtain ⟨l', h1, h2⟩ := h
    exact ⟨l' ++ [m], (claim_3_5_minPath_iff hf (by omega) hn _).2 ⟨k, hk, l', h1, rfl⟩,
      h2.trans (List.prefix_append l' [m])⟩

/-- **Theorem 3.5.1(d)** (Topkis, p. 133): if `i - 1` is in `J(i)` for some node `i`, then for each
`i'` with `i ≤ i' ≤ n` there is a minimum cost path from node `1` to node `i'` that passes through
node `i - 1`. -/
theorem theorem_3_5_1_d {c : ℕ → ℕ → ℝ} {n : ℕ}
    (hc : SubmodularOn (fun p : ℕ × ℕ => c p.1 p.2) (acyclicEdges n)) {f : ℕ → ℝ}
    (hf : PathRecursion c n f) {i : ℕ} (hi : i - 1 ∈ optimalPredecessors c f i) {i' : ℕ}
    (hii : i ≤ i') (hn : i' ≤ n) : ∃ l, IsMinPath c n i' l ∧ i - 1 ∈ l := by
  have h1 : i - 1 ≤ n := by omega
  obtain ⟨l, hl, hc'⟩ := (path_isLeast hf hi.1.1 h1).1
  obtain ⟨l', h2, h3⟩ := claim_3_5_planning_horizon hc hf hi
    ((isMinPath_iff hf hi.1.1 h1).2 ⟨hl, hc'⟩) hii hn
  exact ⟨l', h2, h3.subset (List.mem_of_getLast? hl.2.2)⟩

/-- A concrete cost function for Theorem 3.5.1: `c i j = (j - i)²` is submodular on the edges. -/
theorem network_instance (n : ℕ) :
    SubmodularOn (fun p : ℕ × ℕ => ((p.2 : ℝ) - p.1) ^ 2) (acyclicEdges n) := by
  rintro ⟨i, j⟩ - ⟨k, l⟩ -
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
  rcases le_total i k with h | h <;> rcases le_total j l with h' | h' <;>
    simp only [h, h', sup_of_le_left, sup_of_le_right, inf_of_le_left, inf_of_le_right] <;>
    have h1 : (_ : ℝ) ≤ _ := Nat.cast_le.2 h <;> have h2 : (_ : ℝ) ≤ _ := Nat.cast_le.2 h' <;>
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

end Topkis.NetworksPlanning
