/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Fintype.List
import Mathlib.Data.Set.Finite.Lattice
import TopkisConvexGames.CoreBasics

/-!
# The network design game

Topkis, *Supermodularity and Complementarity*, Section 5.6.1 (pp. 258-261).

`V` is the set of nodes and `E` the finite set of directed edges; edge `j` goes from `tail j` to
`head j`. Player `i` ships `demand i` units of commodity `i` from `origin i` to `dest i` and
receives `ret i`. Installing `x` units of capacity on edge `j` costs `cost j x`.

A path is the list of its edges (`IsRoute`), and `D.paths i` is the book's `P_i`: the paths for
commodity `i` that visit no node twice. The book's `Q_j` is the set of the paths `p` with `j ∈ p`.

* `minCost D P S`: the book's `C(S)`, for paths restricted to the sets `P i`. The game of p. 259 has
  `P = D.paths`, and the extension of p. 261 has any nonempty subsets `P i` of `D.paths i`.
* `claim_5_6_design_attained`: the minimum is attained.
* `claim_5_6_design_cooperative`: the game is a cooperative game, that is, superadditive.
* `claim_5_6_design_marginal_cost`: the marginal cost of capacity decreases.
* `claim_5_6_design_single_path`: with a single path for each player the game is convex.
-/

namespace Topkis.ActivityGames

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ConvexGames

variable {ι V E : Type*}

variable (ι V E) in
/-- The data of the **network design game** (Topkis, p. 259). -/
structure NetworkDesign where
  tail : E → V
  head : E → V
  origin : ι → V
  dest : ι → V
  demand : ι → ℝ
  ret : ι → ℝ
  cost : E → ℝ → ℝ

/-- The edges in the list `l`, in this order, lead from node `s` to node `t`. -/
def IsRoute (tail head : E → V) : V → List E → V → Prop
  | s, [], t => s = t
  | s, e :: l, t => tail e = s ∧ IsRoute tail head (head e) l t

/-- The set `P_i` of the paths for commodity `i` (Topkis, p. 259): the routes from its origin to its
destination without repeated nodes. -/
def NetworkDesign.paths (D : NetworkDesign ι V E) (i : ι) : Set (List E) :=
  {l | IsRoute D.tail D.head (D.origin i) l (D.dest i) ∧ (D.origin i :: l.map D.head).Nodup}

/-- The assumptions of the network design game (Topkis, p. 259): positive shipments, capacity costs
that are concave and increasing on `[0, ∞)` with value `0` at `0`, and a path for each player. -/
structure IsNetworkDesign (D : NetworkDesign ι V E) : Prop where
  demand_pos : ∀ i, 0 < D.demand i
  cost_concave : ∀ j, ConcaveOn ℝ (Set.Ici 0) (D.cost j)
  cost_mono : ∀ j, MonotoneOn (D.cost j) (Set.Ici 0)
  cost_zero : ∀ j, D.cost j 0 = 0
  paths_nonempty : ∀ i, (D.paths i).Nonempty

variable [DecidableEq E]

/-- The units shipped on edge `j` when each player `i` in `S` uses the path `p i`. -/
def edgeLoad (D : NetworkDesign ι V E) (S : Finset ι) (p : ι → List E) (j : E) : ℝ :=
  ∑ i ∈ S with j ∈ p i, D.demand i

variable [Fintype E]

/-- The cost of the capacities when each player `i` in `S` uses the path `p i` (Topkis, p. 259). -/
def pathCost (D : NetworkDesign ι V E) (S : Finset ι) (p : ι → List E) : ℝ :=
  ∑ j, D.cost j (edgeLoad D S p j)

/-- The choices of paths for the players in `S` from the sets `P i`. -/
def pathChoices (P : ι → Set (List E)) (S : Finset ι) : Set (ι → List E) :=
  {p | ∀ i ∈ S, p i ∈ P i}

/-- The minimum cost `C(S)` of coalition `S` with paths from the sets `P i` (Topkis, pp. 259, 261);
it is a minimum by `claim_5_6_design_attained`. -/
noncomputable def minCost (D : NetworkDesign ι V E) (P : ι → Set (List E)) (S : Finset ι) : ℝ :=
  sInf (pathCost D S '' pathChoices P S)

/-- The characteristic function `f(S) = ∑_{i ∈ S} r_i - C(S)` (Topkis, pp. 259, 261). -/
noncomputable def designGame (D : NetworkDesign ι V E) (P : ι → Set (List E)) (S : Finset ι) : ℝ :=
  ∑ i ∈ S, D.ret i - minCost D P S

variable {D : NetworkDesign ι V E} {P : ι → Set (List E)}

omit [DecidableEq E] [Fintype E] in
/-- A network with finitely many edges has finitely many paths for each commodity. -/
theorem design_paths_finite [Finite E] (D : NetworkDesign ι V E) (i : ι) : (D.paths i).Finite := by
  classical
  have := Fintype.ofFinite E
  have h : {l : List E | l.Nodup}.Finite :=
    Set.finite_coe_iff.1 (inferInstanceAs (Finite {l : List E // l.Nodup}))
  exact h.subset fun l hl => (List.nodup_cons.1 hl.2).2.of_map _

omit [DecidableEq E] [Fintype E] in
/-- The path cost depends only on the paths of the players in the coalition. -/
theorem edgeLoad_congr [DecidableEq E] {S : Finset ι} {p q : ι → List E} (h : ∀ i ∈ S, p i = q i)
    (j : E) : edgeLoad D S p j = edgeLoad D S q j := by
  unfold edgeLoad
  congr 1
  exact Finset.filter_congr fun i hi => by rw [h i hi]

/-- The path cost depends only on the paths of the players in the coalition. -/
theorem pathCost_congr {S : Finset ι} {p q : ι → List E} (h : ∀ i ∈ S, p i = q i) :
    pathCost D S p = pathCost D S q :=
  Finset.sum_congr rfl fun j _ => by rw [edgeLoad_congr h]

/-- **Topkis, pp. 259, 261**: the minimum in the definition of `C(S)` is attained, for any nonempty
sets of paths. -/
theorem claim_5_6_design_attained [Finite ι] (hP : ∀ i, P i ⊆ D.paths i)
    (hne : ∀ i, (P i).Nonempty) (S : Finset ι) :
    IsLeast (pathCost D S '' pathChoices P S) (minCost D P S) := by
  classical
  have hfin : (pathCost D S '' pathChoices P S).Finite := by
    have h1 : (Set.univ.pi P).Finite :=
      Set.Finite.pi fun i => (design_paths_finite D i).subset (hP i)
    refine (h1.image (pathCost D S)).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    choose q hq using hne
    refine ⟨fun i => if i ∈ S then p i else q i, fun i _ => ?_, pathCost_congr fun i hi => ?_⟩
    · by_cases hi : i ∈ S
      · simpa only [hi, ↓reduceIte] using hp i hi
      · simpa only [hi, ↓reduceIte] using hq i
    · simp only [hi, ↓reduceIte]
  choose q hq using hne
  have h2 : (pathCost D S '' pathChoices P S).Nonempty := ⟨_, q, fun i _ => hq i, rfl⟩
  exact ⟨h2.csInf_mem hfin, fun _ hx => csInf_le hfin.bddBelow hx⟩

/-! ### Concave costs -/

/-- A concave function on `[0, ∞)` has decreasing increments. -/
theorem design_concave_increment {c : ℝ → ℝ} (hc : ConcaveOn ℝ (Set.Ici 0) c) {a b d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) : c a + c (a + b + d) ≤ c (a + b) + c (a + d) := by
  rcases (add_nonneg hb hd).eq_or_lt with h | h
  · have h1 : b = 0 := by linarith
    have h2 : d = 0 := by linarith
    simp [h1, h2]
  · have hs : a + b + d ∈ Set.Ici (0 : ℝ) := by
      simp only [Set.mem_Ici]
      linarith
    have h3 := hc.2 (show a ∈ Set.Ici (0 : ℝ) from ha) hs (div_nonneg hd h.le) (div_nonneg hb h.le)
      (by rw [← add_div, add_comm d b, div_self h.ne'])
    have h4 := hc.2 (show a ∈ Set.Ici (0 : ℝ) from ha) hs (div_nonneg hb h.le) (div_nonneg hd h.le)
      (by rw [← add_div, div_self h.ne'])
    have e1 : (d / (b + d)) • a + (b / (b + d)) • (a + b + d) = a + b := by
      simp only [smul_eq_mul]
      field_simp
      ring
    have e2 : (b / (b + d)) • a + (d / (b + d)) • (a + b + d) = a + d := by
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [e1] at h3
    rw [e2] at h4
    simp only [smul_eq_mul] at h3 h4
    have e3 : d / (b + d) = 1 - b / (b + d) := by
      field_simp
      ring
    rw [e3] at h3 h4
    linarith

omit [DecidableEq E] [Fintype E] in
/-- **Topkis, p. 259**: the marginal cost of capacity on each edge decreases, a kind of increasing
returns to scale. -/
theorem claim_5_6_design_marginal_cost (hD : IsNetworkDesign D) (j : E) {x y d : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (hd : 0 ≤ d) :
    D.cost j (y + d) - D.cost j y ≤ D.cost j (x + d) - D.cost j x := by
  have h := design_concave_increment (hD.cost_concave j) hx (sub_nonneg.2 hxy) hd
  rw [add_sub_cancel] at h
  linarith

/-- For a concave function `c` and weights `w ≥ 0` the function `S ↦ c (∑_{i ∈ S} w i)` is
submodular. -/
theorem design_concave_submodular [DecidableEq ι] {c : ℝ → ℝ} (hc : ConcaveOn ℝ (Set.Ici 0) c)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (S T : Finset ι) :
    c (∑ i ∈ S ∪ T, w i) + c (∑ i ∈ S ∩ T, w i) ≤ c (∑ i ∈ S, w i) + c (∑ i ∈ T, w i) := by
  have hn : ∀ R : Finset ι, 0 ≤ ∑ i ∈ R, w i := fun R => Finset.sum_nonneg fun i _ => hw i
  have h := design_concave_increment hc (hn (S ∩ T)) (hn (S \ T)) (hn (T \ S))
  have h1 : ∑ i ∈ S ∩ T, w i + ∑ i ∈ S \ T, w i = ∑ i ∈ S, w i :=
    Finset.sum_inter_add_sum_sdiff S T w
  have h2 : ∑ i ∈ S ∩ T, w i + ∑ i ∈ T \ S, w i = ∑ i ∈ T, w i := by
    rw [Finset.inter_comm]
    exact Finset.sum_inter_add_sum_sdiff T S w
  have h3 : ∑ i ∈ S ∪ T, w i = ∑ i ∈ S, w i + ∑ i ∈ T \ S, w i := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
  rw [h1, h2, ← h3] at h
  linarith

/-- With fixed paths the cost is submodular in the coalition. -/
theorem pathCost_submodular [DecidableEq ι] (hD : IsNetworkDesign D) (p : ι → List E)
    (S T : Finset ι) :
    pathCost D (S ∪ T) p + pathCost D (S ∩ T) p ≤ pathCost D S p + pathCost D T p := by
  unfold pathCost
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [edgeLoad, Finset.sum_filter]
  refine design_concave_submodular (hD.cost_concave j) (fun i => ?_) S T
  split_ifs
  exacts [(hD.demand_pos i).le, le_rfl]

/-- The empty coalition has cost `0` with any paths. -/
theorem pathCost_empty (hD : IsNetworkDesign D) (p : ι → List E) : pathCost D ∅ p = 0 := by
  simp [pathCost, edgeLoad, hD.cost_zero]

/-- The cost of the empty coalition is `0`. -/
theorem minCost_empty (hD : IsNetworkDesign D) : minCost D P ∅ = 0 := by
  have h : pathCost D ∅ '' pathChoices P ∅ = {0} := by
    ext x
    refine ⟨?_, fun hx => ⟨fun _ => [], by simp [pathChoices], ?_⟩⟩
    · rintro ⟨p, _, rfl⟩
      exact pathCost_empty hD p
    · rw [pathCost_empty hD]
      exact (Set.mem_singleton_iff.1 hx).symm
  rw [minCost, h, csInf_singleton]

/-- Two disjoint coalitions together need not pay more than separately. -/
theorem minCost_union_le [Finite ι] [DecidableEq ι] (hD : IsNetworkDesign D)
    (hP : ∀ i, P i ⊆ D.paths i) (hne : ∀ i, (P i).Nonempty) {S T : Finset ι} (hST : Disjoint S T) :
    minCost D P (S ∪ T) ≤ minCost D P S + minCost D P T := by
  obtain ⟨p, hp, hpS⟩ := (claim_5_6_design_attained hP hne S).1
  obtain ⟨q, hq, hqT⟩ := (claim_5_6_design_attained hP hne T).1
  let u : ι → List E := fun i => if i ∈ S then p i else q i
  have h1 : ∀ i ∈ S, u i = p i := fun i hi => by simp only [u, hi, ↓reduceIte]
  have h2 : ∀ i ∈ T, u i = q i := fun i hi => by
    have hi' : i ∉ S := fun h => Finset.disjoint_left.1 hST h hi
    simp only [u, hi', ↓reduceIte]
  have h3 : u ∈ pathChoices P (S ∪ T) := fun i hi => by
    rcases Finset.mem_union.1 hi with hi | hi
    · rw [h1 i hi]
      exact hp i hi
    · rw [h2 i hi]
      exact hq i hi
  have h4 := (claim_5_6_design_attained (D := D) hP hne (S ∪ T)).2 ⟨u, h3, rfl⟩
  have h5 := pathCost_submodular hD u S T
  rw [Finset.disjoint_iff_inter_eq_empty.1 hST, pathCost_empty hD, pathCost_congr h1,
    pathCost_congr h2, hpS, hqT] at h5
  linarith

/-- **Topkis, pp. 259, 261**: the network design game is a cooperative game: `f ∅ = 0` and `f` is
superadditive. The sets of paths may be restricted. -/
theorem claim_5_6_design_cooperative [Finite ι] [DecidableEq ι] (hD : IsNetworkDesign D)
    (hP : ∀ i, P i ⊆ D.paths i) (hne : ∀ i, (P i).Nonempty) :
    IsCooperativeGame (designGame D P) where
  empty := by simp [designGame, minCost_empty hD]
  superadditive S T hST := by
    have h := minCost_union_le hD hP hne hST
    simp only [designGame, Finset.sum_union hST]
    linarith

/-- With a single path for each player the minimum cost is the cost of these paths (Topkis,
p. 261). -/
theorem minCost_single (D : NetworkDesign ι V E) (p : ι → List E) (S : Finset ι) :
    minCost D (fun i => {p i}) S = pathCost D S p := by
  have h : pathCost D S '' pathChoices (fun i => {p i}) S = {pathCost D S p} := by
    ext x
    refine ⟨?_, fun hx => ⟨p, fun i _ => rfl, (Set.mem_singleton_iff.1 hx).symm⟩⟩
    rintro ⟨q, hq, rfl⟩
    exact pathCost_congr hq
  rw [minCost, h, csInf_singleton]

/-- The characteristic function with a single path for each player (Topkis, p. 261). -/
theorem claim_5_6_design_single_formula (D : NetworkDesign ι V E) (p : ι → List E)
    (S : Finset ι) : designGame D (fun i => {p i}) S =
      ∑ i ∈ S, D.ret i - ∑ j, D.cost j (∑ i ∈ S with j ∈ p i, D.demand i) := by
  rw [designGame, minCost_single]
  rfl

/-- **Topkis, p. 261**: if the set of paths of each player consists of a single path, then the
network design game is a convex game. -/
theorem claim_5_6_design_single_path [DecidableEq ι] (hD : IsNetworkDesign D) (p : ι → List E) :
    IsConvexGame (designGame D fun i => {p i}) where
  empty := by simp [designGame, minCost_empty hD]
  supermodular := by
    intro S _ T _
    have h := pathCost_submodular hD p S T
    have h1 : ∑ i ∈ S ∪ T, D.ret i + ∑ i ∈ S ∩ T, D.ret i = ∑ i ∈ S, D.ret i + ∑ i ∈ T, D.ret i :=
      Finset.sum_union_inter
    simp only [designGame, minCost_single, Finset.sup_eq_union, Finset.inf_eq_inter]
    linarith

end Topkis.ActivityGames
