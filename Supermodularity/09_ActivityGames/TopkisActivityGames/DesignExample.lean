/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TopkisActivityGames.DesignComparison
import TopkisActivityGames.DesignModel

/-!
# The network design game need not be convex and its core may be empty

Topkis, *Supermodularity and Complementarity*, Example 5.6.1 (pp. 260-261).

The nodes `1, …, 7` of the book are `0, …, 6 : Fin 7`, and the players `1, 2, 3` are
`0, 1, 2 : Fin 3`. The outer nodes form a ring; the hub (node `7`) is joined with nodes `2`, `4` and
`6`. The returns `r_i` are arbitrary.

* `hubNetwork_isNetworkDesign`: the example satisfies the assumptions of the model.
* `example_5_6_1_costs`: the eight values of `C(S)`. The lower bounds hold since each path uses an
  edge out of each set of nodes that contains its origin but not the hub.
* `example_5_6_1_not_convex`, `example_5_6_1_core_empty`: the conclusions of the example.
* `example_5_6_1_no_activity_form`: the game is not an activity optimization game with
  complementarity.
-/

namespace Topkis.ActivityGames

open Topkis.SupermodularFunctions Topkis.ConvexGames

/-- The directed edges of Example 5.6.1: both directions of the nine pairs of nodes. -/
def hubEdges : Finset (Fin 7 × Fin 7) :=
  {(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3), (4, 5), (5, 4), (5, 0), (0, 5),
    (1, 6), (6, 1), (3, 6), (6, 3), (5, 6), (6, 5)}

/-- The type of the edges of Example 5.6.1. -/
abbrev HubEdge : Type := {e : Fin 7 × Fin 7 // e ∈ hubEdges}

/-- The origins of the three shipments: nodes `1`, `3` and `5` of the book. -/
def hubOrigin : Fin 3 → Fin 7 := ![0, 2, 4]

/-- The network design game of **Example 5.6.1** (Topkis, p. 260), with returns `r`. -/
noncomputable def hubNetwork (α : ℝ) (r : Fin 3 → ℝ) : NetworkDesign (Fin 3) (Fin 7) HubEdge where
  tail e := e.1.1
  head e := e.1.2
  origin := hubOrigin
  dest _ := 6
  demand _ := 1
  ret := r
  cost _ x := x ^ α

/-- The path of player `i` through node `2`, `4` or `6` of the book, for the two such nodes that
are next to its origin; the entry `false` is the next node and `true` the one before. -/
def hubPath : Fin 3 → Bool → List HubEdge
  | 0, false => [⟨(0, 1), by decide⟩, ⟨(1, 6), by decide⟩]
  | 0, true => [⟨(0, 5), by decide⟩, ⟨(5, 6), by decide⟩]
  | 1, false => [⟨(2, 3), by decide⟩, ⟨(3, 6), by decide⟩]
  | 1, true => [⟨(2, 1), by decide⟩, ⟨(1, 6), by decide⟩]
  | 2, false => [⟨(4, 5), by decide⟩, ⟨(5, 6), by decide⟩]
  | 2, true => [⟨(4, 3), by decide⟩, ⟨(3, 6), by decide⟩]

variable {α : ℝ} {r : Fin 3 → ℝ}

/-- The paths through one node next to the origin are paths of the network. -/
theorem hubPath_mem (α : ℝ) (r : Fin 3 → ℝ) (i : Fin 3) (b : Bool) :
    hubPath i b ∈ (hubNetwork α r).paths i := by
  refine ⟨?_, ?_⟩
  · fin_cases i <;> cases b <;> exact ⟨rfl, rfl, rfl⟩
  · change (hubOrigin i :: (hubPath i b).map fun e => e.1.2).Nodup
    revert i b
    decide

/-- Example 5.6.1 satisfies the assumptions of the network design game, for `0 < α < 1`. -/
theorem hubNetwork_isNetworkDesign (h0 : 0 < α) (h1 : α < 1) (r : Fin 3 → ℝ) :
    IsNetworkDesign (hubNetwork α r) where
  demand_pos _ := one_pos
  cost_concave _ := Real.concaveOn_rpow h0.le h1.le
  cost_mono _ := fun _ hx _ _ hxy => Real.rpow_le_rpow hx hxy h0.le
  cost_zero _ := Real.zero_rpow h0.ne'
  paths_nonempty i := ⟨_, hubPath_mem α r i false⟩

/-! ### Lower bounds -/

/-- A route uses an edge out of each set of nodes that contains its first and not its last node. -/
theorem route_cut {V E : Type*} {tail head : E → V} {t : V} (W : V → Prop) (l : List E) :
    ∀ {s : V}, IsRoute tail head s l t → W s → ¬ W t →
      ∃ e ∈ l, W (tail e) ∧ ¬ W (head e) := by
  induction l with
  | nil =>
    intro s h hs ht
    have h1 : s = t := h
    exact absurd (h1 ▸ hs) ht
  | cons e l ih =>
    intro s h hs ht
    by_cases he : W (head e)
    · obtain ⟨f, hf, hf'⟩ := ih h.2 he ht
      exact ⟨f, List.mem_cons_of_mem _ hf, hf'⟩
    · exact ⟨e, List.mem_cons_self, h.1 ▸ hs, he⟩

/-- An edge used by the players in `T` has load at least the number of these players. -/
theorem hub_cost_ge (h0 : 0 < α) {S T : Finset (Fin 3)} (hT : T ⊆ S) {p : Fin 3 → List HubEdge}
    {j : HubEdge} (hj : ∀ i ∈ T, j ∈ p i) :
    (T.card : ℝ) ^ α ≤ (hubNetwork α r).cost j (edgeLoad (hubNetwork α r) S p j) := by
  refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ h0.le
  have h1 : edgeLoad (hubNetwork α r) S p j = ((S.filter fun i => j ∈ p i).card : ℝ) := by
    simp only [edgeLoad, hubNetwork, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr!
  rw [h1]
  exact_mod_cast Finset.card_le_card fun i hi => Finset.mem_filter.2 ⟨hT hi, hj i hi⟩

/-- The cost of the paths is at least the cost of the edges in a set `K`. -/
theorem hub_pathCost_ge (h0 : 0 < α) {S : Finset (Fin 3)} {p : Fin 3 → List HubEdge}
    (K : Finset HubEdge) :
    ∑ j ∈ K, (hubNetwork α r).cost j (edgeLoad (hubNetwork α r) S p j) ≤
      pathCost (hubNetwork α r) S p :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K) fun j _ _ => by
    have h := hub_cost_ge (r := r) (S := S) (p := p) (j := j) h0 (Finset.empty_subset S)
      (fun i hi => absurd hi (Finset.notMem_empty i))
    rw [Finset.card_empty, Nat.cast_zero, Real.zero_rpow h0.ne'] at h
    exact h

/-- An edge used by one player of the coalition costs at least `1`. -/
theorem hub_cost_one (h0 : 0 < α) {S : Finset (Fin 3)} {p : Fin 3 → List HubEdge}
    {j : HubEdge} {i : Fin 3} (hi : i ∈ S) (hj : j ∈ p i) :
    1 ≤ (hubNetwork α r).cost j (edgeLoad (hubNetwork α r) S p j) := by
  have h := hub_cost_ge (r := r) (p := p) (j := j) h0 (Finset.singleton_subset_iff.2 hi)
    (fun k hk => (Finset.mem_singleton.1 hk) ▸ hj)
  simpa using h

/-- An edge used by two players of the coalition costs at least `2 ^ α`. -/
theorem hub_cost_two (h0 : 0 < α) {S : Finset (Fin 3)} {p : Fin 3 → List HubEdge}
    {j : HubEdge} {i k : Fin 3} (hik : i ≠ k) (hi : i ∈ S) (hk : k ∈ S) (hj : j ∈ p i)
    (hj' : j ∈ p k) :
    (2 : ℝ) ^ α ≤ (hubNetwork α r).cost j (edgeLoad (hubNetwork α r) S p j) := by
  have h := hub_cost_ge (r := r) (S := S) (T := {i, k}) (p := p) (j := j) h0
    (Finset.insert_subset hi (Finset.singleton_subset_iff.2 hk)) (fun m hm => by
      rcases Finset.mem_insert.1 hm with hm | hm
      · exact hm ▸ hj
      · exact Finset.mem_singleton.1 hm ▸ hj')
  rw [Finset.card_pair hik] at h
  exact_mod_cast h

/-- Each path uses an edge out of its origin and an edge into the hub. -/
theorem hub_path_edges {i : Fin 3} {l : List HubEdge} (hl : l ∈ (hubNetwork α r).paths i) :
    ∃ e ∈ l, ∃ b ∈ l, e.1.1 = hubOrigin i ∧ b.1.2 = 6 := by
  have h6 : (6 : Fin 7) ≠ hubOrigin i := by
    exact (show ∀ i, (6 : Fin 7) ≠ hubOrigin i by decide) i
  obtain ⟨e, he, he', _⟩ := route_cut (fun v => v = hubOrigin i) l hl.1 rfl h6
  obtain ⟨b, hb, _, hb'⟩ := route_cut (fun v => v ≠ 6) l hl.1 h6.symm (by simp [hubNetwork])
  exact ⟨e, he, b, hb, he', not_not.1 hb'⟩

/-- An edge out of an origin is not an edge into the hub. -/
theorem hub_edge_ne : ∀ (i : Fin 3) (e b : HubEdge), e.1.1 = hubOrigin i → b.1.2 = 6 → e ≠ b := by
  decide

/-- Edges out of different origins are different. -/
theorem hub_origin_ne {i k : Fin 3} (hik : i ≠ k) {e f : HubEdge} (he : e.1.1 = hubOrigin i)
    (hf : f.1.1 = hubOrigin k) : e ≠ f := fun h => by
  have h1 : hubOrigin i = hubOrigin k := by rw [← he, ← hf, h]
  exact (show ∀ i k, i ≠ k → hubOrigin i ≠ hubOrigin k by decide) i k hik h1

/-- `2 ^ α < 2` for `α < 1`. -/
theorem hub_two_le (h1 : α < 1) : (2 : ℝ) ^ α < 2 := by
  have h := Real.rpow_lt_rpow_of_exponent_lt (x := 2) one_lt_two h1
  rwa [Real.rpow_one] at h

/-- A coalition of one player pays at least `2`. -/
theorem hub_cost_single_ge (h0 : 0 < α) {i : Fin 3} {p : Fin 3 → List HubEdge}
    (hp : p i ∈ (hubNetwork α r).paths i) : 2 ≤ pathCost (hubNetwork α r) {i} p := by
  obtain ⟨e, he, b, hb, he', hb'⟩ := hub_path_edges hp
  have h1 := hub_pathCost_ge (r := r) (S := {i}) (p := p) h0 {e, b}
  rw [Finset.sum_pair (hub_edge_ne i e b he' hb')] at h1
  have h2 := hub_cost_one (r := r) h0 (Finset.mem_singleton_self i) he
  have h3 := hub_cost_one (r := r) h0 (Finset.mem_singleton_self i) hb
  linarith

/-- A coalition of two players pays at least `2 + 2 ^ α`. -/
theorem hub_cost_pair_ge (h0 : 0 < α) (h1 : α < 1) {i k : Fin 3} (hik : i ≠ k)
    {p : Fin 3 → List HubEdge} (hp : ∀ m ∈ ({i, k} : Finset (Fin 3)),
      p m ∈ (hubNetwork α r).paths m) :
    2 + (2 : ℝ) ^ α ≤ pathCost (hubNetwork α r) {i, k} p := by
  have hi : i ∈ ({i, k} : Finset (Fin 3)) := Finset.mem_insert_self _ _
  have hk : k ∈ ({i, k} : Finset (Fin 3)) := Finset.mem_insert_of_mem (Finset.mem_singleton_self k)
  obtain ⟨e, he, b, hb, he', hb'⟩ := hub_path_edges (hp i hi)
  obtain ⟨f, hf, d, hd, hf', hd'⟩ := hub_path_edges (hp k hk)
  have h2 := hub_cost_one (r := r) h0 hi he
  have h3 := hub_cost_one (r := r) h0 hk hf
  by_cases hbd : b = d
  · subst hbd
    have h4 := hub_pathCost_ge (r := r) (S := {i, k}) (p := p) h0 {e, f, b}
    rw [Finset.sum_insert (by simp [hub_origin_ne hik he' hf', hub_edge_ne i e b he' hb']),
      Finset.sum_pair (hub_edge_ne k f b hf' hb')] at h4
    have h5 := hub_cost_two (r := r) h0 hik hi hk hb hd
    linarith
  · have h4 := hub_pathCost_ge (r := r) (S := {i, k}) (p := p) h0 {e, f, b, d}
    rw [Finset.sum_insert (by simp [hub_origin_ne hik he' hf', hub_edge_ne i e b he' hb',
        hub_edge_ne i e d he' hd']),
      Finset.sum_insert (by simp [hub_edge_ne k f b hf' hb', hub_edge_ne k f d hf' hd']),
      Finset.sum_pair hbd] at h4
    have h5 := hub_cost_one (r := r) h0 hi hb
    have h6 := hub_cost_one (r := r) h0 hk hd
    have h7 := hub_two_le h1
    linarith

/-- If all players enter the hub by the same edge `b`, some player uses another edge that does not
leave an origin. -/
theorem hub_extra_edge {p : Fin 3 → List HubEdge} (hp : ∀ i, p i ∈ (hubNetwork α r).paths i)
    {b : HubEdge} (hb : b.1.2 = 6) :
    ∃ i, ∃ d ∈ p i, d ≠ b ∧ ∀ k, d.1.1 ≠ hubOrigin k := by
  have key : ∀ b : HubEdge, b.1.2 = 6 → ∃ i : Fin 3, ∃ W : Finset (Fin 7), hubOrigin i ∈ W ∧
      6 ∉ W ∧ ∀ d : HubEdge, d.1.1 ∈ W → d.1.2 ∉ W → d ≠ b ∧ ∀ k, d.1.1 ≠ hubOrigin k := by
    have h1 : ∀ b : HubEdge, b.1.2 = 6 → b.1.1 = 1 ∨ b.1.1 = 3 ∨ b.1.1 = 5 := by decide
    intro b hb
    rcases h1 b hb with h | h | h
    · refine ⟨2, {3, 4, 5}, by decide, by decide, fun d hd hd' => ⟨fun h' => ?_, ?_⟩⟩
      · rw [h', h] at hd
        revert hd
        decide
      · revert d
        decide
    · refine ⟨0, {5, 0, 1}, by decide, by decide, fun d hd hd' => ⟨fun h' => ?_, ?_⟩⟩
      · rw [h', h] at hd
        revert hd
        decide
      · revert d
        decide
    · refine ⟨1, {1, 2, 3}, by decide, by decide, fun d hd hd' => ⟨fun h' => ?_, ?_⟩⟩
      · rw [h', h] at hd
        revert hd
        decide
      · revert d
        decide
  obtain ⟨i, W, hi, h6, hW⟩ := key b hb
  obtain ⟨d, hd, hd1, hd2⟩ := route_cut (fun v => v ∈ W) (p i) (hp i).1 hi h6
  exact ⟨i, d, hd, hW d hd1 hd2⟩

/-- The coalition of all players pays at least `4 + 2 ^ α`. -/
theorem hub_cost_all_ge (h0 : 0 < α) (h1 : α < 1) {p : Fin 3 → List HubEdge}
    (hp : ∀ i, p i ∈ (hubNetwork α r).paths i) :
    4 + (2 : ℝ) ^ α ≤ pathCost (hubNetwork α r) Finset.univ p := by
  choose e he b hb he' hb' using fun i => hub_path_edges (hp i)
  have hu : ∀ i : Fin 3, i ∈ (Finset.univ : Finset (Fin 3)) := Finset.mem_univ
  have h01 : e 0 ≠ e 1 := hub_origin_ne (by decide) (he' 0) (he' 1)
  have h02 : e 0 ≠ e 2 := hub_origin_ne (by decide) (he' 0) (he' 2)
  have h12 : e 1 ≠ e 2 := hub_origin_ne (by decide) (he' 1) (he' 2)
  have heb : ∀ i k, e i ≠ b k := fun i k => hub_edge_ne i _ _ (he' i) (hb' k)
  have hc : ∀ i, 1 ≤ (hubNetwork α r).cost (e i) (edgeLoad (hubNetwork α r) Finset.univ p (e i)) :=
    fun i => hub_cost_one h0 (hu i) (he i)
  have h2 := hub_two_le h1
  have key : ∀ c d : HubEdge, c ≠ d → (∀ i, e i ≠ c) → (∀ i, e i ≠ d) → ∀ i k m : Fin 3, i ≠ k →
      c ∈ p i → c ∈ p k → d ∈ p m →
      4 + (2 : ℝ) ^ α ≤ pathCost (hubNetwork α r) Finset.univ p := by
    intro c d hcd hec hed i k m hik hci hck hdm
    have h4 := hub_pathCost_ge (r := r) (S := Finset.univ) (p := p) h0 {e 0, e 1, e 2, c, d}
    rw [Finset.sum_insert (by simp [h01, h02, hec, hed]),
      Finset.sum_insert (by simp [h12, hec, hed]), Finset.sum_insert (by simp [hec, hed]),
      Finset.sum_pair hcd] at h4
    have h5 := hub_cost_two (r := r) h0 hik (hu i) (hu k) hci hck
    have h6 := hub_cost_one (r := r) h0 (hu m) hdm
    linarith [hc 0, hc 1, hc 2]
  by_cases hb01 : b 0 = b 1
  · by_cases hb02 : b 0 = b 2
    · obtain ⟨m, d, hd, hdb, hdo⟩ := hub_extra_edge hp (hb' 0)
      refine key (b 0) d hdb.symm (fun i => heb i 0) (fun i h => hdo i ?_) 0 1 m (by decide)
        (hb 0) (hb01 ▸ hb 1) hd
      rw [← h, he' i]
    · exact key (b 0) (b 2) hb02 (fun i => heb i 0) (fun i => heb i 2) 0 1 2 (by decide)
        (hb 0) (hb01 ▸ hb 1) (hb 2)
  · by_cases hb02 : b 0 = b 2
    · exact key (b 0) (b 1) hb01 (fun i => heb i 0) (fun i => heb i 1) 0 2 1 (by decide)
        (hb 0) (hb02 ▸ hb 2) (hb 1)
    · by_cases hb12 : b 1 = b 2
      · exact key (b 1) (b 0) (Ne.symm hb01) (fun i => heb i 1) (fun i => heb i 0) 1 2 0
          (by decide) (hb 1) (hb12 ▸ hb 2) (hb 0)
      · have h4 := hub_pathCost_ge (r := r) (S := Finset.univ) (p := p) h0
          {e 0, e 1, e 2, b 0, b 1, b 2}
        rw [Finset.sum_insert (by simp [h01, h02, heb]), Finset.sum_insert (by simp [h12, heb]),
          Finset.sum_insert (by simp [heb]), Finset.sum_insert (by simp [hb01, hb02]),
          Finset.sum_pair hb12] at h4
        have h5 := fun i => hub_cost_one (r := r) h0 (hu i) (hb i)
        linarith [hc 0, hc 1, hc 2, h5 0, h5 1, h5 2]

/-! ### The minimum costs -/

/-- The cost of a choice of paths, by the number of the edges with load `1`, `2` and `3`. -/
theorem hub_pathCost_eq (h0 : 0 < α) (S : Finset (Fin 3)) (p : Fin 3 → List HubEdge) :
    pathCost (hubNetwork α r) S p =
      ((Finset.univ.filter fun j => (S.filter fun i => j ∈ p i).card = 1).card : ℝ) +
      ((Finset.univ.filter fun j => (S.filter fun i => j ∈ p i).card = 2).card : ℝ) * 2 ^ α +
      ((Finset.univ.filter fun j => (S.filter fun i => j ∈ p i).card = 3).card : ℝ) * 3 ^ α := by
  have h1 : ∀ j ∈ (Finset.univ : Finset HubEdge),
      (S.filter fun i => j ∈ p i).card ∈ Finset.range 4 := fun j _ => by
    have h2 := (S.filter fun i => j ∈ p i).card_le_univ
    rw [Fintype.card_fin] at h2
    exact Finset.mem_range.2 (by omega)
  have h3 : ∀ j, (hubNetwork α r).cost j (edgeLoad (hubNetwork α r) S p j) =
      ((S.filter fun i => j ∈ p i).card : ℝ) ^ α := fun j => by
    simp only [edgeLoad, hubNetwork, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr!
  unfold pathCost
  simp only [h3]
  rw [← Finset.sum_fiberwise_of_maps_to h1]
  have h4 : ∀ k : ℕ, ∑ j with (S.filter fun i => j ∈ p i).card = k,
      ((S.filter fun i => j ∈ p i).card : ℝ) ^ α =
      ((Finset.univ.filter fun j => (S.filter fun i => j ∈ p i).card = k).card : ℝ) *
        (k : ℝ) ^ α := fun k => by
    rw [Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2], Finset.sum_const,
      nsmul_eq_mul]
  simp only [h4, Finset.sum_range_succ, Finset.sum_range_zero]
  simp [Real.zero_rpow h0.ne']

/-- The minimum cost equals `c` if some choice of paths costs `c` and none costs less. -/
theorem hub_minCost_eq {S : Finset (Fin 3)} {c : ℝ} (q : Fin 3 → Bool)
    (hq : pathCost (hubNetwork α r) S (fun i => hubPath i (q i)) = c)
    (hc : ∀ p ∈ pathChoices (hubNetwork α r).paths S, c ≤ pathCost (hubNetwork α r) S p) :
    minCost (hubNetwork α r) (hubNetwork α r).paths S = c := by
  refine IsLeast.csInf_eq ⟨⟨_, fun i _ => hubPath_mem α r i (q i), hq⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact hc p hp

/-- **Example 5.6.1** (Topkis, p. 260): the minimum costs of all coalitions. -/
theorem example_5_6_1_costs (h0 : 0 < α) (h1 : α < 1) (r : Fin 3 → ℝ) :
    let C := minCost (hubNetwork α r) (hubNetwork α r).paths
    C ∅ = 0 ∧ C {0} = 2 ∧ C {1} = 2 ∧ C {2} = 2 ∧ C {0, 1} = 2 + 2 ^ α ∧ C {0, 2} = 2 + 2 ^ α ∧
      C {1, 2} = 2 + 2 ^ α ∧ C {0, 1, 2} = 4 + 2 ^ α := by
  have hs : ∀ i : Fin 3, minCost (hubNetwork α r) (hubNetwork α r).paths {i} = 2 := fun i => by
    refine hub_minCost_eq (fun _ => false) ?_ fun p hp =>
      hub_cost_single_ge h0 (hp i (Finset.mem_singleton_self i))
    have e1 : (Finset.univ.filter fun j => (({i} : Finset (Fin 3)).filter fun i =>
        j ∈ hubPath i false).card = 1).card = 2 := by revert i; decide
    have e2 : (Finset.univ.filter fun j => (({i} : Finset (Fin 3)).filter fun i =>
        j ∈ hubPath i false).card = 2).card = 0 := by revert i; decide
    have e3 : (Finset.univ.filter fun j => (({i} : Finset (Fin 3)).filter fun i =>
        j ∈ hubPath i false).card = 3).card = 0 := by revert i; decide
    rw [hub_pathCost_eq h0, e1, e2, e3]
    norm_num
  have hd : ∀ (i k : Fin 3) (q : Fin 3 → Bool), i ≠ k →
      (Finset.univ.filter fun j => (({i, k} : Finset (Fin 3)).filter fun i =>
        j ∈ hubPath i (q i)).card = 1).card = 2 →
      (Finset.univ.filter fun j => (({i, k} : Finset (Fin 3)).filter fun i =>
        j ∈ hubPath i (q i)).card = 2).card = 1 →
      (Finset.univ.filter fun j => (({i, k} : Finset (Fin 3)).filter fun i =>
        j ∈ hubPath i (q i)).card = 3).card = 0 →
      minCost (hubNetwork α r) (hubNetwork α r).paths {i, k} = 2 + 2 ^ α := by
    intro i k q hik e1 e2 e3
    refine hub_minCost_eq q ?_ fun p hp => hub_cost_pair_ge h0 h1 hik hp
    rw [hub_pathCost_eq h0, e1, e2, e3]
    norm_num
  refine ⟨minCost_empty (hubNetwork_isNetworkDesign h0 h1 r), hs 0, hs 1, hs 2,
    hd 0 1 ![false, true, false] (by decide) (by decide) (by decide) (by decide),
    hd 0 2 ![true, false, false] (by decide) (by decide) (by decide) (by decide),
    hd 1 2 ![false, false, true] (by decide) (by decide) (by decide) (by decide), ?_⟩
  refine hub_minCost_eq ![false, true, false] ?_ fun p hp =>
    hub_cost_all_ge h0 h1 fun i => hp i (by revert i; decide)
  have e1 : (Finset.univ.filter fun j => (({0, 1, 2} : Finset (Fin 3)).filter fun i =>
      j ∈ hubPath i ((![false, true, false] : Fin 3 → Bool) i)).card = 1).card = 4 := by decide
  have e2 : (Finset.univ.filter fun j => (({0, 1, 2} : Finset (Fin 3)).filter fun i =>
      j ∈ hubPath i ((![false, true, false] : Fin 3 → Bool) i)).card = 2).card = 1 := by decide
  have e3 : (Finset.univ.filter fun j => (({0, 1, 2} : Finset (Fin 3)).filter fun i =>
      j ∈ hubPath i ((![false, true, false] : Fin 3 → Bool) i)).card = 3).card = 0 := by decide
  rw [hub_pathCost_eq h0, e1, e2, e3]
  norm_num

/-! ### The conclusions of the example -/

/-- The characteristic function of Example 5.6.1. -/
noncomputable abbrev hubGame (α : ℝ) (r : Fin 3 → ℝ) : Finset (Fin 3) → ℝ :=
  designGame (hubNetwork α r) (hubNetwork α r).paths

/-- **Example 5.6.1** (Topkis, p. 260):
`f({1, 2, 3}) + f({1}) - f({1, 2}) - f({1, 3}) = 2 ^ α - 2 < 0`. -/
theorem example_5_6_1_difference (h0 : 0 < α) (h1 : α < 1) (r : Fin 3 → ℝ) :
    hubGame α r {0, 1, 2} + hubGame α r {0} - hubGame α r {0, 1} - hubGame α r {0, 2} = 2 ^ α - 2 ∧
      (2 : ℝ) ^ α - 2 < 0 := by
  obtain ⟨_, c0, _, _, c01, c02, _, c⟩ := example_5_6_1_costs h0 h1 r
  refine ⟨?_, by linarith [hub_two_le h1]⟩
  simp only [designGame, c0, c01, c02, c]
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide),
    Finset.sum_pair (by decide), Finset.sum_singleton]
  ring

/-- **Example 5.6.1** (Topkis, p. 260): the characteristic function is not supermodular. -/
theorem example_5_6_1_not_supermodular (h0 : 0 < α) (h1 : α < 1) (r : Fin 3 → ℝ) :
    ¬ SupermodularOn (hubGame α r) Set.univ := fun h => by
  have h2 := h (Set.mem_univ {0, 1}) (Set.mem_univ {0, 2})
  have e1 : (({0, 1} : Finset (Fin 3)) ⊔ {0, 2}) = {0, 1, 2} := by decide
  have e2 : (({0, 1} : Finset (Fin 3)) ⊓ {0, 2}) = {0} := by decide
  rw [e1, e2] at h2
  obtain ⟨h3, h4⟩ := example_5_6_1_difference h0 h1 r
  linarith

/-- **Example 5.6.1** (Topkis, p. 260): the network design game need not be a convex game. It is a
cooperative game. -/
theorem example_5_6_1_not_convex (h0 : 0 < α) (h1 : α < 1) (r : Fin 3 → ℝ) :
    IsCooperativeGame (hubGame α r) ∧ ¬ IsConvexGame (hubGame α r) :=
  ⟨claim_5_6_design_cooperative (hubNetwork_isNetworkDesign h0 h1 r) (fun _ => subset_rfl)
    (hubNetwork_isNetworkDesign h0 h1 r).paths_nonempty,
    fun h => example_5_6_1_not_supermodular h0 h1 r h.supermodular⟩

/-- **Example 5.6.1** (Topkis, pp. 260-261): the core is empty. -/
theorem example_5_6_1_core_empty (h0 : 0 < α) (h1 : α < 1) (r : Fin 3 → ℝ) :
    core (hubGame α r) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_
  obtain ⟨_, _, _, _, c01, c02, c12, c⟩ := example_5_6_1_costs h0 h1 r
  have h2 := hy.2 {0, 1} (Finset.subset_univ _)
  have h3 := hy.2 {0, 2} (Finset.subset_univ _)
  have h4 := hy.2 {1, 2} (Finset.subset_univ _)
  have h5 := hy.1
  have e : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have s3 : ∀ u : Fin 3 → ℝ, ∑ i ∈ ({0, 1, 2} : Finset (Fin 3)), u i = u 0 + (u 1 + u 2) :=
    fun u => by rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  rw [e] at h5
  simp only [designGame, c01, c02, c12, c] at h2 h3 h4 h5
  rw [s3, s3] at h5
  rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)] at h2 h3 h4
  linarith [hub_two_le h1]

/-- **Topkis, p. 258**, for Example 5.6.1: the network design game is not an activity optimization
game with complementarity, for any lattice of activity vectors. -/
theorem example_5_6_1_no_activity_form (h0 : 0 < α) (h1 : α < 1) (r : Fin 3 → ℝ)
    {A : Type*} [Lattice A] (g : A × Finset (Fin 3) → ℝ) (X : Set (A × Finset (Fin 3))) :
    ¬ HasComplementaryForm (hubGame α r) g X :=
  claim_5_6_no_activity_form (example_5_6_1_not_convex h0 h1 r).1.empty
    (example_5_6_1_not_supermodular h0 h1 r) g X

/-- An instance of the extension of p. 261 on the same network: if each player may use only its path
through the next node, the game is convex. -/
theorem claim_5_6_design_single_instance (h0 : 0 < α) (h1 : α < 1) (r : Fin 3 → ℝ) :
    IsConvexGame (designGame (hubNetwork α r) fun i => {hubPath i false}) :=
  claim_5_6_design_single_path (hubNetwork_isNetworkDesign h0 h1 r) _

end Topkis.ActivityGames
