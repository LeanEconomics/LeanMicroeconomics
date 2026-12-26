/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Jensen
import TopkisActivityGames.DesignModel

/-!
# The network design game: capacities, flows and paths

Topkis, *Supermodularity and Complementarity*, Section 5.6.1 (p. 259).

A coalition builds capacities so that all shipments of its members can be sent at the same time.
The book argues that this multicommodity flow problem has an optimal solution that is an extreme
point flow, so that each player ships all units on one path. This module proves it.

* `IsShipment D i y`: the flow `y` ships the units of player `i` from its origin to its destination.
* `Accommodates D S x`: the capacities `x` allow the shipments of all members of `S` at once.
* `claim_5_6_design_problem`: the minimum cost of such capacities is `C(S)`, and it is attained.
* `claim_5_6_design_extreme`: the extreme points of the set of the multicommodity flows are the
  flows with a single path for each player.
* `claim_5_6_design_extreme_optimal`: some optimal flow is an extreme point.
-/

namespace Topkis.ActivityGames

variable {ι V E : Type*}

/-! ### Routes -/

/-- A simple route contains a simple route from each of its nodes. -/
theorem route_suffix {tail head : E → V} {t s : V} (p : List E) : ∀ {a : V},
    IsRoute tail head a p t → (a :: p.map head).Nodup → s ∈ a :: p.map head →
      ∃ q, q ⊆ p ∧ IsRoute tail head s q t ∧ (s :: q.map head).Nodup := by
  induction p with
  | nil =>
    intro a h1 h2 h3
    have h4 : s = a := by simpa using h3
    subst h4
    exact ⟨[], List.Subset.refl _, h1, h2⟩
  | cons e p ih =>
    intro a h1 h2 h3
    rcases List.mem_cons.1 h3 with h4 | h4
    · subst h4
      exact ⟨e :: p, List.Subset.refl _, h1, h2⟩
    · obtain ⟨q, hq, hr⟩ := ih h1.2 (List.nodup_cons.1 h2).2 h4
      exact ⟨q, fun x hx => List.mem_cons_of_mem _ (hq hx), hr⟩

/-- Each route contains a simple route with the same ends. -/
theorem route_simple {tail head : E → V} {t : V} (l : List E) : ∀ {s : V},
    IsRoute tail head s l t →
      ∃ p, p ⊆ l ∧ IsRoute tail head s p t ∧ (s :: p.map head).Nodup := by
  induction l with
  | nil => exact fun h => ⟨[], List.Subset.refl _, h, by simp⟩
  | cons e l ih =>
    intro s h
    obtain ⟨p, hp, hr, hn⟩ := ih h.2
    by_cases hs : s ∈ head e :: p.map head
    · obtain ⟨q, hq, hq'⟩ := route_suffix p hr hn hs
      exact ⟨q, fun x hx => List.mem_cons_of_mem _ (hp (hq hx)), hq'⟩
    · refine ⟨e :: p, fun x hx => ?_, ⟨h.1, hr⟩, List.nodup_cons.2 ⟨hs, hn⟩⟩
      rcases List.mem_cons.1 hx with hx | hx
      · exact hx ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hp hx)

/-- A route may be extended by an edge at its end. -/
theorem route_concat {tail head : E → V} (e : E) (l : List E) : ∀ {s : V},
    IsRoute tail head s l (tail e) → IsRoute tail head s (l ++ [e]) (head e) := by
  induction l with
  | nil => exact fun h => ⟨Eq.symm h, rfl⟩
  | cons f l ih => exact fun h => ⟨h.1, ih h.2⟩

/-- In a simple route the first edge does not appear again. -/
theorem route_head_notMem {head : E → V} {s : V} {e : E} {l : List E}
    (h : (s :: (e :: l).map head).Nodup) : e ∉ l := fun he => by
  have h1 := (List.nodup_cons.1 h).2
  exact (List.nodup_cons.1 h1).1 (List.mem_map_of_mem he)

/-! ### Net outflow -/

variable [Fintype E] [DecidableEq V]

/-- The net outflow of `y` at node `v`: the units on edges out of `v` less the units on edges into
`v`. -/
def netOut (tail head : E → V) (y : E → ℝ) (v : V) : ℝ :=
  ∑ j, ((if tail j = v then y j else 0) - if head j = v then y j else 0)

theorem netOut_add (tail head : E → V) (y z : E → ℝ) (v : V) :
    netOut tail head (y + z) v = netOut tail head y v + netOut tail head z v := by
  unfold netOut
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply]
  split_ifs <;> ring

theorem netOut_smul (tail head : E → V) (a : ℝ) (y : E → ℝ) (v : V) :
    netOut tail head (a • y) v = a * netOut tail head y v := by
  unfold netOut
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem netOut_sub (tail head : E → V) (y z : E → ℝ) (v : V) :
    netOut tail head (y - z) v = netOut tail head y v - netOut tail head z v := by
  have h := netOut_add tail head (y - z) z v
  rw [sub_add_cancel] at h
  linarith

variable [DecidableEq E]

/-- The vector with entry `1` for the edges of the path `l` and `0` for the others. -/
def pathVector (l : List E) (j : E) : ℝ := if j ∈ l then 1 else 0

omit [Fintype E] in
theorem pathVector_nonneg (l : List E) (j : E) : 0 ≤ pathVector l j := by
  unfold pathVector
  split_ifs
  exacts [zero_le_one, le_rfl]

theorem netOut_single (tail head : E → V) (e : E) (v : V) :
    netOut tail head (Pi.single e 1) v =
      (if tail e = v then 1 else 0) - if head e = v then 1 else 0 := by
  unfold netOut
  rw [Finset.sum_eq_single e]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · exact fun h => absurd (Finset.mem_univ e) h

/-- One unit on a simple route leaves the first node and arrives at the last one. -/
theorem netOut_pathVector {tail head : E → V} {t : V} (l : List E) : ∀ {s : V},
    IsRoute tail head s l t → (s :: l.map head).Nodup → ∀ v,
      netOut tail head (pathVector l) v = (if s = v then 1 else 0) - if t = v then 1 else 0 := by
  induction l with
  | nil =>
    intro s h _ v
    have h1 : s = t := h
    subst h1
    simp [netOut, pathVector]
  | cons e l ih =>
    intro s h hn v
    have h1 : pathVector (e :: l) = Pi.single e 1 + pathVector l := by
      funext j
      have he := route_head_notMem hn
      by_cases hj : j = e
      · subst hj
        simp [pathVector, he]
      · simp [pathVector, hj]
    rw [h1, netOut_add, netOut_single, ih h.2 (List.nodup_cons.1 hn).2, h.1]
    ring

omit [DecidableEq E] in
/-- A circulation that vanishes outside a simple route is zero. -/
theorem circulation_eq_zero {tail head : E → V} {t : V} (l : List E) : ∀ {s : V} {d : E → ℝ},
    IsRoute tail head s l t → (s :: l.map head).Nodup → (∀ j, j ∉ l → d j = 0) →
      (∀ v, netOut tail head d v = 0) → d = 0 := by
  induction l with
  | nil => exact fun _ _ h _ => funext fun j => h j (by simp)
  | cons e l ih =>
    intro s d h hn hd hv
    have hs : ∀ (l' : List E) (a : V), IsRoute tail head a l' t → s ∉ a :: l'.map head →
        ∀ j ∈ l', tail j ≠ s := by
      intro l'
      induction l' with
      | nil => exact fun _ _ _ j hj => absurd hj (by simp)
      | cons f l' ih' =>
        intro a hr ha j hj
        rcases List.mem_cons.1 hj with hj | hj
        · rw [hj, hr.1]
          exact fun h' => ha (h' ▸ List.mem_cons_self)
        · exact ih' (head f) hr.2 (fun h' => ha (List.mem_cons_of_mem _ h')) j hj
    have hn' := List.nodup_cons.1 hn
    have h1 : d e = 0 := by
      have h2 := hv s
      unfold netOut at h2
      rw [Finset.sum_eq_single e] at h2
      · have h3 : head e ≠ s := fun h' => hn'.1 (h' ▸ List.mem_cons_self)
        simpa [h.1, h3] using h2
      · intro j _ hj
        by_cases hjl : j ∈ l
        · have h3 : head j ≠ s := fun h' =>
            hn'.1 (h' ▸ List.mem_map_of_mem (List.mem_cons_of_mem _ hjl))
          simp [hs l (head e) h.2 hn'.1 j hjl, h3]
        · have h3 : j ∉ e :: l := by simp [hj, hjl]
          simp [hd j h3]
      · exact fun h' => absurd (Finset.mem_univ e) h'
    refine ih h.2 hn'.2 (fun j hj => ?_) hv
    by_cases hje : j = e
    · rw [hje, h1]
    · exact hd j (by simp [hje, hj])

/-! ### Decomposition of a flow -/

omit [DecidableEq E] in
/-- A flow of a positive amount from `s` to `t` uses only edges with positive flow on some simple
route from `s` to `t`. -/
theorem flow_support_route [Finite V] {tail head : E → V} {s t : V} {y : E → ℝ} {a : ℝ}
    (hy : ∀ j, 0 ≤ y j) (ha : 0 < a)
    (hn : ∀ v, netOut tail head y v = a * ((if s = v then 1 else 0) - if t = v then 1 else 0)) :
    ∃ p, IsRoute tail head s p t ∧ (s :: p.map head).Nodup ∧ ∀ j ∈ p, 0 < y j := by
  classical
  have := Fintype.ofFinite V
  let R : Finset V :=
    Finset.univ.filter fun v => ∃ l, IsRoute tail head s l v ∧ ∀ j ∈ l, 0 < y j
  have hR : ∀ v, v ∈ R ↔ ∃ l, IsRoute tail head s l v ∧ ∀ j ∈ l, 0 < y j := fun v => by simp [R]
  by_cases ht : t ∈ R
  · obtain ⟨l, hl, hpos⟩ := (hR t).1 ht
    obtain ⟨p, hp, hr, hd⟩ := route_simple l hl
    exact ⟨p, hr, hd, fun j hj => hpos j (hp hj)⟩
  · exfalso
    have hs : s ∈ R := (hR s).2 ⟨[], rfl, by simp⟩
    have h1 : ∑ v ∈ R, netOut tail head y v = a := by
      simp only [hn]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
      simp [hs, ht]
    have h2 : ∑ v ∈ R, netOut tail head y v ≤ 0 := by
      unfold netOut
      rw [Finset.sum_comm]
      refine Finset.sum_nonpos fun j _ => ?_
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
      by_cases h3 : tail j ∈ R
      · rcases (hy j).eq_or_lt with h4 | h4
        · simp [← h4]
        · obtain ⟨l, hl, hpos⟩ := (hR _).1 h3
          have h5 : head j ∈ R := (hR _).2 ⟨l ++ [j], route_concat j l hl, fun i hi => by
            rcases List.mem_append.1 hi with hi | hi
            · exact hpos i hi
            · rw [List.mem_singleton.1 hi]
              exact h4⟩
          simp [h3, h5]
      · simp only [h3, ↓reduceIte, zero_sub, neg_nonpos]
        split_ifs
        exacts [hy j, le_rfl]
    linarith

/-- **Decomposition**: a flow of the amount `a > 0` from `s` to `t` is at least `a` times a convex
combination of the vectors of the simple routes from `s` to `t`. -/
theorem flow_decomposition [Finite V] {tail head : E → V} {s t : V} (n : ℕ) :
    ∀ {y : E → ℝ} {a : ℝ}, (∀ j, 0 ≤ y j) → 0 < a →
    (∀ v, netOut tail head y v = a * ((if s = v then 1 else 0) - if t = v then 1 else 0)) →
    (Finset.univ.filter fun j => 0 < y j).card ≤ n →
    ∃ z ∈ convexHull ℝ (pathVector '' {l | IsRoute tail head s l t ∧ (s :: l.map head).Nodup}),
      ∀ j, a * z j ≤ y j := by
  induction n with
  | zero =>
    intro y a hy ha hv hc
    obtain ⟨p, hr, hd, hp⟩ := flow_support_route hy ha hv
    refine ⟨pathVector p, subset_convexHull _ _ ⟨p, ⟨hr, hd⟩, rfl⟩, fun j => ?_⟩
    have h1 : j ∉ p := fun hj => by
      have h2 := Finset.card_eq_zero.1 (Nat.le_zero.1 hc)
      exact Finset.notMem_empty j (h2 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ j, hp j hj⟩)
    simpa [pathVector, h1] using hy j
  | succ n ih =>
    intro y a hy ha hv hc
    obtain ⟨p, hr, hd, hp⟩ := flow_support_route hy ha hv
    have hmem : pathVector p ∈ convexHull ℝ
        (pathVector '' {l | IsRoute tail head s l t ∧ (s :: l.map head).Nodup}) :=
      subset_convexHull _ _ ⟨p, ⟨hr, hd⟩, rfl⟩
    by_cases hall : ∀ j ∈ p, a ≤ y j
    · refine ⟨pathVector p, hmem, fun j => ?_⟩
      by_cases hj : j ∈ p
      · simpa [pathVector, hj] using hall j hj
      · simpa [pathVector, hj] using hy j
    · push Not at hall
      obtain ⟨j₁, hj₁, hlt⟩ := hall
      obtain ⟨k, hk, hmin⟩ := p.toFinset.exists_min_image y ⟨j₁, List.mem_toFinset.2 hj₁⟩
      have hk' := List.mem_toFinset.1 hk
      have hka : y k < a := (hmin j₁ (List.mem_toFinset.2 hj₁)).trans_lt hlt
      have hy' : ∀ j, 0 ≤ (y - y k • pathVector p) j := fun j => by
        by_cases hj : j ∈ p
        · simpa [pathVector, hj] using hmin j (List.mem_toFinset.2 hj)
        · simpa [pathVector, hj] using hy j
      have hv' : ∀ v, netOut tail head (y - y k • pathVector p) v =
          (a - y k) * ((if s = v then 1 else 0) - if t = v then 1 else 0) := fun v => by
        rw [netOut_sub, netOut_smul, hv, netOut_pathVector p hr hd]
        ring
      have hc' : (Finset.univ.filter fun j => 0 < (y - y k • pathVector p) j).card ≤ n := by
        refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ?_) hc)
        refine Finset.ssubset_iff_of_subset (fun j hj => ?_) |>.2 ⟨k, ?_, ?_⟩
        · have h1 := (Finset.mem_filter.1 hj).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ j, h1.trans_le ?_⟩
          have h2 := mul_nonneg (hy k) (pathVector_nonneg p j)
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          linarith
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ k, hp k hk'⟩
        · simp [pathVector, hk']
      obtain ⟨z, hz, hle⟩ := ih hy' (sub_pos.2 hka) hv' hc'
      refine ⟨(y k / a) • pathVector p + ((a - y k) / a) • z,
        convex_convexHull ℝ _ hmem hz (div_nonneg (hy k) ha.le)
          (div_nonneg (sub_pos.2 hka).le ha.le) ?_, fun j => ?_⟩
      · rw [← add_div, add_sub_cancel, div_self ha.ne']
      · have h1 := hle j
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
        have h2 : a * (y k / a * pathVector p j + (a - y k) / a * z j) =
            y k * pathVector p j + (a - y k) * z j := by
          field_simp
        rw [h2]
        linarith

/-! ### Shipments -/

/-- The flow `y` **ships the commodity of player `i`** (Topkis, p. 259): it is nonnegative,
`demand i` units leave the origin and arrive at the destination, and inflow equals outflow at other
nodes. -/
structure IsShipment (D : NetworkDesign ι V E) (i : ι) (y : E → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ y j
  balance : ∀ v, netOut D.tail D.head y v =
    D.demand i * ((if D.origin i = v then 1 else 0) - if D.dest i = v then 1 else 0)

/-- The capacities `x` **accommodate** coalition `S` (Topkis, p. 259): all shipments of the members
are possible at the same time. -/
def Accommodates (D : NetworkDesign ι V E) (S : Finset ι) (x : E → ℝ) : Prop :=
  ∃ y : ι → E → ℝ, (∀ i ∈ S, IsShipment D i (y i)) ∧ ∀ j, ∑ i ∈ S, y i j ≤ x j

/-- The multicommodity flows of coalition `S`; players outside `S` ship nothing. -/
def coalitionFlows (D : NetworkDesign ι V E) (S : Finset ι) : Set (ι → E → ℝ) :=
  {y | (∀ i ∈ S, IsShipment D i (y i)) ∧ ∀ i ∉ S, y i = 0}

/-- The cost of the capacities that a multicommodity flow of coalition `S` needs. -/
def flowCost (D : NetworkDesign ι V E) (S : Finset ι) (y : ι → E → ℝ) : ℝ :=
  ∑ j, D.cost j (∑ i ∈ S, y i j)

variable {D : NetworkDesign ι V E}

/-- All units of player `i` on one path are a shipment. -/
theorem isShipment_path (hD : IsNetworkDesign D) {i : ι} {l : List E} (hl : l ∈ D.paths i) :
    IsShipment D i (D.demand i • pathVector l) where
  nonneg j := mul_nonneg (hD.demand_pos i).le (pathVector_nonneg l j)
  balance v := by rw [netOut_smul, netOut_pathVector l hl.1 hl.2]

omit [DecidableEq E] in
/-- The shipments of a player are a convex set. -/
theorem isShipment_convex (D : NetworkDesign ι V E) (i : ι) :
    Convex ℝ {y | IsShipment D i y} := by
  intro y hy z hz a b ha hb hab
  refine ⟨fun j => add_nonneg (mul_nonneg ha (hy.nonneg j)) (mul_nonneg hb (hz.nonneg j)),
    fun v => ?_⟩
  rw [netOut_add, netOut_smul, netOut_smul, hy.balance, hz.balance, ← add_mul, hab, one_mul]

/-- Each shipment is at least a convex combination of shipments on single paths. -/
theorem isShipment_decomposition [Finite V] (hD : IsNetworkDesign D) {i : ι} {y : E → ℝ}
    (hy : IsShipment D i y) :
    ∃ z ∈ convexHull ℝ (pathVector '' D.paths i), ∀ j, D.demand i * z j ≤ y j :=
  flow_decomposition _ hy.nonneg (hD.demand_pos i) hy.balance le_rfl

omit [DecidableEq V] in
/-- The path cost is the cost of the flow with these paths. -/
theorem pathCost_eq_flowCost (D : NetworkDesign ι V E) (S : Finset ι) (p : ι → List E) :
    pathCost D S p = flowCost D S fun i => D.demand i • pathVector (p i) := by
  unfold pathCost flowCost edgeLoad
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_filter]
  simp [pathVector]

omit [DecidableEq V] [DecidableEq E] in
/-- The cost of a flow is a concave function of the flow. -/
theorem flowCost_concaveOn (hD : IsNetworkDesign D) (S : Finset ι) :
    ConcaveOn ℝ {z : ι → E → ℝ | ∀ i j, 0 ≤ z i j}
      fun z => flowCost D S fun i => D.demand i • z i := by
  have hn : ∀ z : ι → E → ℝ, (∀ i j, 0 ≤ z i j) → ∀ j,
      ∑ i ∈ S, (D.demand i • z i) j ∈ Set.Ici (0 : ℝ) := fun z hz j =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hD.demand_pos i).le (hz i j)
  refine ⟨fun y hy z hz a b ha hb _ i j =>
    add_nonneg (mul_nonneg ha (hy i j)) (mul_nonneg hb (hz i j)), fun y hy z hz a b ha hb hab => ?_⟩
  simp only [flowCost, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := (hD.cost_concave j).2 (hn y hy j) (hn z hz j) ha hb hab
  simp only [smul_eq_mul] at h
  refine h.trans (le_of_eq (congrArg _ ?_))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- For each multicommodity flow some choice of a single path for each player is not more
expensive. -/
theorem exists_paths_le_flow [Finite V] [Finite ι] (hD : IsNetworkDesign D) {S : Finset ι}
    {y : ι → E → ℝ} (hy : ∀ i ∈ S, IsShipment D i (y i)) :
    ∃ p ∈ pathChoices D.paths S, pathCost D S p ≤ flowCost D S y := by
  classical
  have h1 : ∀ i, ∃ z ∈ convexHull ℝ (pathVector '' D.paths i),
      i ∈ S → ∀ j, D.demand i * z j ≤ y i j := fun i => by
    by_cases hi : i ∈ S
    · obtain ⟨z, hz, hle⟩ := isShipment_decomposition hD (hy i hi)
      exact ⟨z, hz, fun _ => hle⟩
    · obtain ⟨l, hl⟩ := hD.paths_nonempty i
      exact ⟨_, subset_convexHull _ _ ⟨l, hl, rfl⟩, fun h => absurd h hi⟩
  choose z hz hle using h1
  have h2 : z ∈ convexHull ℝ (Set.univ.pi fun i => pathVector '' D.paths i) :=
    mem_convexHull_pi fun i _ => hz i
  have h3 : (Set.univ.pi fun i => (pathVector '' D.paths i : Set (E → ℝ))) ⊆
      {z : ι → E → ℝ | ∀ i j, 0 ≤ z i j} := fun w hw i j => by
    obtain ⟨l, _, hl⟩ := hw i (Set.mem_univ i)
    rw [← hl]
    exact pathVector_nonneg l j
  have hz0 : ∀ i j, 0 ≤ z i j :=
    convexHull_min h3 (flowCost_concaveOn hD S).1 h2
  obtain ⟨w, hw, hwz⟩ := (flowCost_concaveOn hD S).exists_le_of_mem_convexHull h3 h2
  choose p hp hpw using fun i => hw i (Set.mem_univ i)
  refine ⟨p, fun i _ => hp i, ?_⟩
  rw [pathCost_eq_flowCost]
  simp only [hpw]
  refine hwz.trans (Finset.sum_le_sum fun j _ => ?_)
  have h4 : 0 ≤ ∑ i ∈ S, (D.demand i • z i) j :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hD.demand_pos i).le (hz0 i j)
  have h5 : ∑ i ∈ S, (D.demand i • z i) j ≤ ∑ i ∈ S, y i j :=
    Finset.sum_le_sum fun i hi => hle i hi j
  exact hD.cost_mono j h4 (h4.trans h5) h5

/-- **Topkis, p. 259**: `C(S)` is the minimum cost of capacities that accommodate coalition `S`, and
some capacities attain it. So it is enough to choose a single path for each player. -/
theorem claim_5_6_design_problem [Finite V] [Finite ι] (hD : IsNetworkDesign D) (S : Finset ι) :
    IsLeast ((fun x : E → ℝ => ∑ j, D.cost j (x j)) '' {x | Accommodates D S x})
      (minCost D D.paths S) := by
  have h := claim_5_6_design_attained (D := D) (fun i => subset_rfl) hD.paths_nonempty S
  constructor
  · obtain ⟨p, hp, hpS⟩ := h.1
    refine ⟨fun j => ∑ i ∈ S, (D.demand i • pathVector (p i)) j,
      ⟨fun i => D.demand i • pathVector (p i), fun i hi => isShipment_path hD (hp i hi),
        fun j => le_rfl⟩, ?_⟩
    rw [← hpS, pathCost_eq_flowCost]
    rfl
  · rintro _ ⟨x, ⟨y, hy, hx⟩, rfl⟩
    obtain ⟨p, hp, hle⟩ := exists_paths_le_flow hD hy
    refine (h.2 ⟨p, hp, rfl⟩).trans (hle.trans (Finset.sum_le_sum fun j _ => ?_))
    have h4 : 0 ≤ ∑ i ∈ S, y i j := Finset.sum_nonneg fun i hi => (hy i hi).nonneg j
    exact hD.cost_mono j h4 (h4.trans (hx j)) (hx j)

/-! ### Extreme point flows -/

/-- The extreme points of the set of the shipments of one player are the shipments of all units on
one path (Topkis, p. 259). -/
theorem isShipment_extremePoints [Finite V] (hD : IsNetworkDesign D) (i : ι) :
    Set.extremePoints ℝ {y | IsShipment D i y} =
      (fun l => D.demand i • pathVector l) '' D.paths i := by
  have hsub : (fun l => D.demand i • pathVector l) '' D.paths i ⊆ {y | IsShipment D i y} := by
    rintro _ ⟨l, hl, rfl⟩
    exact isShipment_path hD hl
  apply Set.Subset.antisymm
  · intro y hy
    have hyS : IsShipment D i y := hy.1
    obtain ⟨z, hz, hle⟩ := isShipment_decomposition hD hyS
    have h1 : D.demand i • z ∈
        convexHull ℝ ((fun l => D.demand i • pathVector l) '' D.paths i) := by
      have h2 := convexHull_smul (D.demand i) (pathVector '' D.paths i)
      rw [← Set.image_smul, ← Set.image_smul, Set.image_image] at h2
      rw [h2]
      exact ⟨z, hz, rfl⟩
    have h3 : IsShipment D i (D.demand i • z) :=
      convexHull_min hsub (isShipment_convex D i) h1
    have h4 : IsShipment D i ((2 : ℝ) • y - D.demand i • z) := by
      refine ⟨fun j => ?_, fun v => ?_⟩
      · have h5 := hle j
        have h6 := hyS.nonneg j
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      · rw [netOut_sub, netOut_smul, hyS.balance, h3.balance]
        ring
    have h5 : D.demand i • z = y := by
      refine (mem_extremePoints_iff_left.1 hy).2 _ h3 _ h4
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      funext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h5] at h1
    exact extremePoints_convexHull_subset
      (inter_extremePoints_subset_extremePoints_of_subset
        (convexHull_min hsub (isShipment_convex D i)) ⟨h1, hy⟩)
  · rintro _ ⟨l, hl, rfl⟩
    refine mem_extremePoints_iff_left.2 ⟨isShipment_path hD hl, fun x hx z hz hseg => ?_⟩
    obtain ⟨a, b, ha, hb, hab, h1⟩ := hseg
    refine sub_eq_zero.1 (circulation_eq_zero l hl.1 hl.2 (fun j hj => ?_) fun v => ?_)
    · have h2 := congrFun h1 j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pathVector, hj, ↓reduceIte,
        mul_zero] at h2
      have h3 := mul_nonneg ha.le (hx.nonneg j)
      have h4 := mul_nonneg hb.le (hz.nonneg j)
      have h5 : a * x j = 0 := by linarith
      simpa [pathVector, hj, ha.ne'] using h5
    · rw [netOut_sub, hx.balance, (isShipment_path hD hl).balance, sub_self]

/-- **Topkis, p. 259**: the extreme points of the set of the multicommodity flows of coalition `S`
are the flows for which all units of each player in `S` travel on the same path. -/
theorem claim_5_6_design_extreme [Finite V] (hD : IsNetworkDesign D) (S : Finset ι)
    (y : ι → E → ℝ) : y ∈ Set.extremePoints ℝ (coalitionFlows D S) ↔
      (∀ i ∈ S, ∃ l ∈ D.paths i, y i = D.demand i • pathVector l) ∧ ∀ i ∉ S, y i = 0 := by
  classical
  have h1 : coalitionFlows D S =
      Set.univ.pi fun i => if i ∈ S then {z | IsShipment D i z} else {0} := by
    ext z
    simp only [coalitionFlows, Set.mem_ofPred_eq, Set.mem_univ_pi]
    refine ⟨fun h i => ?_, fun h => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
    · split_ifs with hi
      exacts [h.1 i hi, h.2 i hi]
    · have h2 := h i
      simp only [hi, ↓reduceIte] at h2
      exact h2
    · have h2 := h i
      simp only [hi, ↓reduceIte] at h2
      exact h2
  rw [h1, extremePoints_pi, Set.mem_univ_pi]
  refine ⟨fun h => ⟨fun i hi => ?_, fun i hi => ?_⟩, fun h i => ?_⟩
  · have h2 := h i
    simp only [hi, ↓reduceIte] at h2
    rw [isShipment_extremePoints hD i] at h2
    obtain ⟨l, hl, hl'⟩ := h2
    exact ⟨l, hl, hl'.symm⟩
  · have h2 := h i
    simp only [hi, ↓reduceIte] at h2
    exact h2.1
  · split_ifs with hi
    · rw [isShipment_extremePoints hD i]
      obtain ⟨l, hl, hl'⟩ := h.1 i hi
      exact ⟨l, hl, hl'.symm⟩
    · rw [extremePoints_singleton, h.2 i hi]
      rfl

/-- **Topkis, p. 259**: among the multicommodity flows of coalition `S` with minimum cost there is
an extreme point, and its cost is `C(S)`. -/
theorem claim_5_6_design_extreme_optimal [Finite V] [Finite ι] (hD : IsNetworkDesign D)
    (S : Finset ι) : ∃ y ∈ Set.extremePoints ℝ (coalitionFlows D S),
      flowCost D S y = minCost D D.paths S ∧
        ∀ z ∈ coalitionFlows D S, flowCost D S y ≤ flowCost D S z := by
  classical
  have h := claim_5_6_design_attained (D := D) (fun i => subset_rfl) hD.paths_nonempty S
  obtain ⟨p, hp, hpS⟩ := h.1
  have h1 : flowCost D S (fun i => if i ∈ S then D.demand i • pathVector (p i) else 0) =
      minCost D D.paths S := by
    rw [← hpS, pathCost_eq_flowCost]
    unfold flowCost
    refine Finset.sum_congr rfl fun j _ => congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
    simp only [hi, ↓reduceIte]
  refine ⟨_, (claim_5_6_design_extreme hD S _).2 ⟨fun i hi => ⟨p i, hp i hi, ?_⟩, fun i hi => ?_⟩,
    h1, fun z hz => ?_⟩
  · simp only [hi, ↓reduceIte]
  · simp only [hi, ↓reduceIte]
  · obtain ⟨q, hq, hle⟩ := exists_paths_le_flow hD hz.1
    rw [h1]
    exact (h.2 ⟨q, hq, rfl⟩).trans hle

end Topkis.ActivityGames
