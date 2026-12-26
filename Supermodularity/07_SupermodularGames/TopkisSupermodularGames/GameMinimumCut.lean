/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import TopkisSupermodularGames.GameTools

/-!
# The minimum cut game

Topkis, *Supermodularity and Complementarity*, Section 4.4.8 (pp. 204-206).

`M` is the finite set of nodes other than the source and the sink, and `own x` is the player who
decides on node `x`, so that `Mᵢ = {x | own x = i}`. A strategy of player `i` is a subset of `Mᵢ`,
and `jointCut own X` is the union of the strategies. The nodes of the network are `CutNode M`, with
the source `cutSource` and the sink `cutSink`.

* `networkCut c X` is the capacity of the cut `X ∪ {s}`; `networkCut_supermodular` is the case of
  Lemma 3.7.1 that is needed here.
* `claim_4_4_8_supermodular`, `claim_4_4_8_equilibria`: the game.
* `claim_4_4_8_reduced`: the problem of player `i` as a minimum cut problem with the nodes `Mᵢ`.
* `selectionGame`, `claim_4_4_8_selection_cut`, `claim_4_4_8_selection_parametric`: the game version
  of the selection problem.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

/-! ### Networks -/

/-- The nodes of the network: the nodes in `M`, the source and the sink (Topkis, p. 204). -/
abbrev CutNode (M : Type*) := M ⊕ Bool

/-- The source `s`. -/
abbrev cutSource {M : Type*} : CutNode M := Sum.inr false

/-- The sink `t`. -/
abbrev cutSink {M : Type*} : CutNode M := Sum.inr true

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- The capacity of the cut `X ∪ {s}` (Topkis, p. 204): the sum of `c(x', x'')` over `x'` in
`X ∪ {s}` and `x''` in `(M \ X) ∪ {t}`. -/
def networkCut (c : CutNode M → CutNode M → ℝ) (X : Finset M) : ℝ :=
  ∑ u ∈ insert cutSource (X.map Function.Embedding.inl),
    ∑ v ∈ insert cutSink (Xᶜ.map Function.Embedding.inl), c u v

/-- The capacity of a cut as a sum over nodes and over pairs of nodes. -/
theorem networkCut_eq (c : CutNode M → CutNode M → ℝ) (X : Finset M) :
    networkCut c X = c cutSource cutSink +
      (∑ v, if v ∈ X then 0 else c cutSource (Sum.inl v)) +
      (∑ u, if u ∈ X then c (Sum.inl u) cutSink else 0) +
      ∑ u, ∑ v, if u ∈ X ∧ v ∉ X then c (Sum.inl u) (Sum.inl v) else 0 := by
  have h1 : ∀ f : M → ℝ, ∑ v ∈ Xᶜ, f v = ∑ v, if v ∈ X then 0 else f v := fun f => by
    have e : Xᶜ = Finset.univ.filter fun v => v ∉ X := by ext; simp
    rw [e, Finset.sum_filter]
    exact Finset.sum_congr rfl fun v _ => by by_cases a : v ∈ X <;> simp [a]
  have h2 : ∀ f : M → ℝ, ∑ u ∈ X, f u = ∑ u, if u ∈ X then f u else 0 := fun f => by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  have h3 : ∀ u, (if u ∈ X then ∑ v, (if v ∈ X then 0 else c (Sum.inl u) (Sum.inl v)) else 0) =
      ∑ v, if u ∈ X ∧ v ∉ X then c (Sum.inl u) (Sum.inl v) else 0 := fun u => by
    by_cases hu : u ∈ X
    · simp only [hu, ↓reduceIte, true_and]
      exact Finset.sum_congr rfl fun v _ => by by_cases hv : v ∈ X <;> simp [hv]
    · simp [hu]
  simp only [networkCut]
  rw [Finset.sum_insert (by simp)]
  simp only [Finset.sum_insert (s := Xᶜ.map Function.Embedding.inl) (a := cutSink) (by simp),
    Finset.sum_map, Function.Embedding.inl_apply, Finset.sum_add_distrib]
  simp only [h1, h2, h3]
  ring

/-- The negative of the cut capacity is supermodular on the subsets of `M`, if the capacities of the
edges between the nodes in `M` are nonnegative (a case of Lemma 3.7.1). -/
theorem networkCut_supermodular {c : CutNode M → CutNode M → ℝ}
    (hc : ∀ u v : M, 0 ≤ c (Sum.inl u) (Sum.inl v)) :
    SupermodularOn (fun X : Finset M => -networkCut c X) Set.univ := by
  intro X _ Y _
  have h1 : ∀ f : M → ℝ, (∑ v, if v ∈ X ⊔ Y then 0 else f v) + (∑ v, if v ∈ X ⊓ Y then 0 else f v) =
      (∑ v, if v ∈ X then 0 else f v) + ∑ v, if v ∈ Y then 0 else f v := fun f => by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases a : v ∈ X <;> by_cases b : v ∈ Y <;> simp [a, b]
  have h2 : ∀ f : M → ℝ, (∑ v, if v ∈ X ⊔ Y then f v else 0) + (∑ v, if v ∈ X ⊓ Y then f v else 0) =
      (∑ v, if v ∈ X then f v else 0) + ∑ v, if v ∈ Y then f v else 0 := fun f => by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases a : v ∈ X <;> by_cases b : v ∈ Y <;> simp [a, b]
  have h3 : (∑ u, ∑ v, if u ∈ X ⊔ Y ∧ v ∉ X ⊔ Y then c (Sum.inl u) (Sum.inl v) else 0) +
      (∑ u, ∑ v, if u ∈ X ⊓ Y ∧ v ∉ X ⊓ Y then c (Sum.inl u) (Sum.inl v) else 0) ≤
      (∑ u, ∑ v, if u ∈ X ∧ v ∉ X then c (Sum.inl u) (Sum.inl v) else 0) +
      ∑ u, ∑ v, if u ∈ Y ∧ v ∉ Y then c (Sum.inl u) (Sum.inl v) else 0 := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    have := hc u v
    by_cases a : u ∈ X <;> by_cases b : u ∈ Y <;> by_cases a' : v ∈ X <;> by_cases b' : v ∈ Y <;>
      simp [a, b, a', b', this]
  simp only [networkCut_eq]
  linarith [h1 fun v => c cutSource (Sum.inl v), h2 fun u => c (Sum.inl u) cutSink]

/-! ### The game -/

variable {ι : Type*} [DecidableEq ι] (own : M → ι)

/-- The union `∪ᵢ Xᵢ` of the strategies (Topkis, p. 204). -/
def jointCut (X : ∀ i, Finset {x // own x = i}) : Finset M :=
  Finset.univ.filter fun x => (⟨x, rfl⟩ : {y // own y = own x}) ∈ X (own x)

/-- **Minimum cut game** (Topkis, p. 204): player `i` has the capacity function `c i` and the payoff
`-gᵢ(X)`, where `gᵢ(X)` is the capacity of the cut `X ∪ {s}`. All joint strategies are feasible. -/
def cutGame (c : ι → CutNode M → CutNode M → ℝ) : Game ι fun i => Finset {x // own x = i} :=
  ⟨Set.univ, fun i X => -networkCut (c i) (jointCut own X)⟩

omit [DecidableEq ι] in
/-- The joint strategies correspond to the subsets of `M`: `S = 𝒫(M)`, with the same order
(Topkis, p. 204). -/
theorem claim_4_4_8_strategies : Function.Bijective (jointCut own) ∧
    ∀ X Y : ∀ i, Finset {x // own x = i}, X ≤ Y ↔ jointCut own X ⊆ jointCut own Y := by
  classical
  have hmem : ∀ (X : ∀ i, Finset {x // own x = i}) (i : ι) (x : {x // own x = i}),
      x ∈ X i ↔ x.1 ∈ jointCut own X := by
    rintro X i ⟨x, rfl⟩
    simp [jointCut]
  have hle : ∀ X Y : ∀ i, Finset {x // own x = i},
      X ≤ Y ↔ jointCut own X ⊆ jointCut own Y := by
    intro X Y
    refine ⟨fun h x hx => ?_, fun h i x hx => ?_⟩
    · exact (hmem Y _ ⟨x, rfl⟩).1 (h (own x) ((hmem X _ ⟨x, rfl⟩).2 hx))
    · exact (hmem Y i x).2 (h ((hmem X i x).1 hx))
  refine ⟨⟨fun X Y h => le_antisymm ((hle X Y).2 h.le) ((hle Y X).2 h.ge), fun A => ?_⟩, hle⟩
  refine ⟨fun i => Finset.univ.filter fun x => x.1 ∈ A, ?_⟩
  ext x
  simp [jointCut]

omit [DecidableEq ι] in
/-- The union of the strategies preserves joins and meets. -/
theorem jointCut_lattice (X Y : ∀ i, Finset {x // own x = i}) :
    jointCut own (X ⊔ Y) = jointCut own X ⊔ jointCut own Y ∧
      jointCut own (X ⊓ Y) = jointCut own X ⊓ jointCut own Y := by
  constructor <;> ext x <;> simp [jointCut]

omit [DecidableEq ι] in
/-- A payoff that is supermodular in the union of the strategies is supermodular in the joint
strategy. -/
theorem jointCut_supermodular {f : Finset M → ℝ} (hf : SupermodularOn f Set.univ) :
    SupermodularOn (fun X => f (jointCut own X)) Set.univ := by
  intro X _ Y _
  have := hf (Set.mem_univ (jointCut own X)) (Set.mem_univ (jointCut own Y))
  rwa [← (jointCut_lattice own X Y).1, ← (jointCut_lattice own X Y).2] at this

/-- **Minimum cut game** (Topkis, p. 205): the payoff `fᵢ` is supermodular in the set `X`, and the
game is supermodular. -/
theorem claim_4_4_8_supermodular {c : ι → CutNode M → CutNode M → ℝ}
    (hc : ∀ i u v, 0 ≤ c i u v) :
    (∀ i, SupermodularOn (fun X : Finset M => -networkCut (c i) X) Set.univ) ∧
      (cutGame own c).IsSupermodular := by
  have h := fun i => networkCut_supermodular (c := c i) fun u v => hc i _ _
  exact ⟨h, supermodular_of_joint isSublattice_univ fun i => jointCut_supermodular own (h i)⟩

/-- A minimum cut game with finitely many players has a greatest and a least equilibrium point
(Topkis, p. 206, with Theorem 4.2.1). -/
theorem claim_4_4_8_equilibria [Finite ι] {c : ι → CutNode M → CutNode M → ℝ}
    (hc : ∀ i u v, 0 ≤ c i u v) : (cutGame own c).HasExtremeEquilibria :=
  (theorem_4_2_1_finite (claim_4_4_8_supermodular own hc).2 Set.univ_nonempty
    (Set.toFinite _)).2.2

/-! ### The problem of one player -/

/-- The capacities of the reduced network of player `i` with the nodes `Mᵢ`, a source and a sink,
given the strategies `X` of the other players (Topkis, p. 205). -/
def reducedCapacity (c : CutNode M → CutNode M → ℝ) (i : ι) (X : ∀ i, Finset {x // own x = i}) :
    CutNode {x // own x = i} → CutNode {x // own x = i} → ℝ
  | Sum.inl u, Sum.inl v => c (Sum.inl u.1) (Sum.inl v.1)
  | Sum.inr false, Sum.inl v => c cutSource (Sum.inl v.1) +
      ∑ u ∈ jointCut own X with own u ≠ i, c (Sum.inl u) (Sum.inl v.1)
  | Sum.inl u, Sum.inr true => c (Sum.inl u.1) cutSink +
      ∑ v ∈ (jointCut own X)ᶜ with own v ≠ i, c (Sum.inl u.1) (Sum.inl v)
  | _, _ => 0

/-- The capacities of the reduced network are nonnegative. -/
theorem reducedCapacity_nonneg {c : CutNode M → CutNode M → ℝ} (hc : ∀ u v, 0 ≤ c u v) (i : ι)
    (X : ∀ i, Finset {x // own x = i}) (u v) : 0 ≤ reducedCapacity own c i X u v := by
  rcases u with u | u | u <;> rcases v with v | v | v <;> simp only [reducedCapacity] <;>
    first
    | exact le_rfl
    | exact hc _ _
    | exact add_nonneg (hc _ _) (Finset.sum_nonneg fun _ _ => hc _ _)

/-- Membership in the union of the strategies after a change of the strategy of player `i`. -/
theorem mem_jointCut_update (X : ∀ i, Finset {x // own x = i}) (i : ι)
    (Y : Finset {x // own x = i}) :
    (∀ x : {x // own x = i}, x.1 ∈ jointCut own (Function.update X i Y) ↔ x ∈ Y) ∧
    ∀ x : {x // ¬ own x = i},
      x.1 ∈ jointCut own (Function.update X i Y) ↔ x.1 ∈ jointCut own X := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    simp [jointCut]
  · rintro ⟨x, hx⟩
    simp [jointCut, Function.update_of_ne hx]

/-- **The problem of player `i` is a minimum cut problem** (Topkis, p. 205): for given strategies
of the other players, the cut capacity `gᵢ(Xᵢ ∪ (∪_{k ≠ i} X_k))` and the capacity of the cut `Xᵢ`
in the reduced network differ by a constant. So the best responses are the minimum cuts of the
reduced network. -/
theorem claim_4_4_8_reduced (c : ι → CutNode M → CutNode M → ℝ) (i : ι)
    (X : ∀ i, Finset {x // own x = i}) :
    (∃ K : ℝ, ∀ Y, networkCut (c i) (jointCut own (Function.update X i Y)) =
      networkCut (reducedCapacity own (c i) i X) Y + K) ∧
    (cutGame own c).bestResponse i X =
      {Y | ∀ Z, networkCut (reducedCapacity own (c i) i X) Y ≤
        networkCut (reducedCapacity own (c i) i X) Z} := by
  have key : ∃ K : ℝ, ∀ Y, networkCut (c i) (jointCut own (Function.update X i Y)) =
      networkCut (reducedCapacity own (c i) i X) Y + K := by
    set C := c i
    have hsplit : ∀ f : M → ℝ, ∑ x, f x =
        ∑ x : {x // own x = i}, f x + ∑ x : {x // ¬ own x = i}, f x := fun f =>
      (Fintype.sum_subtype_add_sum_subtype (fun x => own x = i) f).symm
    have hin : ∀ f : M → ℝ, ∑ u ∈ jointCut own X with own u ≠ i, f u =
        ∑ u : {x // ¬ own x = i}, if u.1 ∈ jointCut own X then f u else 0 := fun f => by
      have h1 : (∑ u ∈ jointCut own X with own u ≠ i, f u) =
          ∑ u, if own u = i then 0 else if u ∈ jointCut own X then f u else 0 := by
        have h2 : (jointCut own X).filter (fun u => own u ≠ i) =
            Finset.univ.filter fun u => own u ≠ i ∧ u ∈ jointCut own X := by
          ext; simp [and_comm]
        rw [h2, Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases a : own u = i <;> by_cases b : u ∈ jointCut own X <;> simp [a, b]
      rw [h1, hsplit, Finset.sum_eq_zero fun u _ => by simp [u.2], zero_add]
      exact Finset.sum_congr rfl fun u _ => by simp [u.2]
    have hout : ∀ f : M → ℝ, ∑ v ∈ (jointCut own X)ᶜ with own v ≠ i, f v =
        ∑ v : {x // ¬ own x = i}, if v.1 ∈ jointCut own X then 0 else f v := fun f => by
      have h1 : (∑ v ∈ (jointCut own X)ᶜ with own v ≠ i, f v) =
          ∑ v, if own v = i then 0 else if v ∈ jointCut own X then 0 else f v := by
        have h2 : ((jointCut own X)ᶜ).filter (fun u => own u ≠ i) =
            Finset.univ.filter fun u => own u ≠ i ∧ u ∉ jointCut own X := by
          ext; simp [and_comm]
        rw [h2, Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases a : own u = i <;> by_cases b : u ∈ jointCut own X <;> simp [a, b]
      rw [h1, hsplit, Finset.sum_eq_zero fun u _ => by simp [u.2], zero_add]
      exact Finset.sum_congr rfl fun u _ => by simp [u.2]
    refine ⟨C cutSource cutSink +
      (∑ v : {x // ¬ own x = i}, if v.1 ∈ jointCut own X then 0 else C cutSource (Sum.inl v)) +
      (∑ u : {x // ¬ own x = i}, if u.1 ∈ jointCut own X then C (Sum.inl u) cutSink else 0) +
      ∑ u : {x // ¬ own x = i}, ∑ v : {x // ¬ own x = i},
        if u.1 ∈ jointCut own X ∧ v.1 ∉ jointCut own X then C (Sum.inl u) (Sum.inl v) else 0,
      fun Y => ?_⟩
    have e1 : ∀ v : {x // own x = i}, (if v ∈ Y then 0 else C cutSource (Sum.inl v.1) +
        ∑ u : {x // ¬ own x = i},
          if u.1 ∈ jointCut own X then C (Sum.inl u) (Sum.inl v.1) else 0) =
        (if v ∈ Y then 0 else C cutSource (Sum.inl v.1)) + ∑ u : {x // ¬ own x = i},
          if u.1 ∈ jointCut own X ∧ v ∉ Y then C (Sum.inl u) (Sum.inl v.1) else 0 := fun v => by
      by_cases a : v ∈ Y <;> simp [a]
    have e2 : ∀ u : {x // own x = i}, (if u ∈ Y then C (Sum.inl u.1) cutSink +
        (∑ v : {x // ¬ own x = i},
          if v.1 ∈ jointCut own X then 0 else C (Sum.inl u.1) (Sum.inl v)) else 0) =
        (if u ∈ Y then C (Sum.inl u.1) cutSink else 0) + ∑ v : {x // ¬ own x = i},
          if u ∈ Y ∧ v.1 ∉ jointCut own X then C (Sum.inl u.1) (Sum.inl v) else 0 := fun u => by
      by_cases a : u ∈ Y
      · simp only [a, ↓reduceIte, true_and]
        congr 1
        exact Finset.sum_congr rfl fun v _ => by by_cases b : v.1 ∈ jointCut own X <;> simp [b]
      · simp [a]
    rw [networkCut_eq, networkCut_eq]
    simp only [hsplit, (mem_jointCut_update own X i Y).1, (mem_jointCut_update own X i Y).2,
      reducedCapacity, hin, hout, e1, e2, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := (Finset.univ : Finset {x // ¬ own x = i}))
      (t := (Finset.univ : Finset {x // own x = i}))]
    ring
  refine ⟨key, ?_⟩
  obtain ⟨K, hK⟩ := key
  ext Y
  constructor
  · rintro ⟨-, h⟩ Z
    have h1 : -networkCut (c i) (jointCut own (Function.update X i Z)) ≤
        -networkCut (c i) (jointCut own (Function.update X i Y)) := h Z trivial
    rw [hK, hK] at h1
    linarith
  · intro h
    refine ⟨trivial, fun Z _ => ?_⟩
    change -networkCut (c i) (jointCut own (Function.update X i Z)) ≤
      -networkCut (c i) (jointCut own (Function.update X i Y))
    rw [hK, hK]
    linarith [h Z]

/-! ### The game version of the selection problem -/

/-- The cost `dᵢ(X)` of player `i` (Topkis, p. 205). The activities in `P` are profitable (the set
`T` of the book), with return `r x`; the other activities have the cost `κ x`; and player `i` has
the cost `b x' x''` if `i` chooses `x'` and no player chooses `x''`. -/
def selectionCost (P : Finset M) (κ r : M → ℝ) (b : M → M → ℝ) (i : ι) (X : Finset M) : ℝ :=
  (∑ x ∈ X with own x = i ∧ x ∉ P, κ x) - (∑ x ∈ X with own x = i ∧ x ∈ P, r x) +
    ∑ x ∈ X with own x = i, ∑ y ∈ Xᶜ, b x y

omit [Fintype M] in
/-- The capacities of the network of player `i` for the selection problem (Topkis, pp. 205-206). -/
def selectionCapacity (P : Finset M) (κ r : M → ℝ) (b : M → M → ℝ) (i : ι) :
    CutNode M → CutNode M → ℝ
  | Sum.inr false, Sum.inl x => if own x = i ∧ x ∈ P then r x else 0
  | Sum.inl x, Sum.inr true => if own x = i ∧ x ∉ P then κ x else 0
  | Sum.inl x, Sum.inl y => if own x = i then b x y else 0
  | _, _ => 0

/-- The game version of the selection problem (Topkis, p. 205): player `i` chooses a subset of `Mᵢ`
to minimize `dᵢ(X)`. -/
def selectionGame (P : Finset M) (κ r : M → ℝ) (b : M → M → ℝ) :
    Game ι fun i => Finset {x // own x = i} :=
  ⟨Set.univ, fun i X => -selectionCost own P κ r b i (jointCut own X)⟩

/-- The cost `dᵢ(X)` as a sum over activities and pairs of activities. -/
theorem selectionCost_eq (P : Finset M) (κ r : M → ℝ) (b : M → M → ℝ) (i : ι) (X : Finset M) :
    selectionCost own P κ r b i X =
      (∑ x, if x ∈ X ∧ own x = i then (if x ∈ P then -r x else κ x) else 0) +
      ∑ x, ∑ y, if x ∈ X ∧ y ∉ X then (if own x = i then b x y else 0) else 0 := by
  have h1 : (∑ x ∈ X with own x = i ∧ x ∉ P, κ x) - (∑ x ∈ X with own x = i ∧ x ∈ P, r x) =
      ∑ x, if x ∈ X ∧ own x = i then (if x ∈ P then -r x else κ x) else 0 := by
    have e : ∀ (p : M → Prop) [DecidablePred p], X.filter p =
        Finset.univ.filter fun x => x ∈ X ∧ p x := fun p _ => by ext; simp
    rw [e, e, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases a : x ∈ X <;> by_cases h : own x = i <;> by_cases k : x ∈ P <;> simp [a, h, k]
  have h2 : (∑ x ∈ X with own x = i, ∑ y ∈ Xᶜ, b x y) =
      ∑ x, ∑ y, if x ∈ X ∧ y ∉ X then (if own x = i then b x y else 0) else 0 := by
    have e : X.filter (fun x => own x = i) = Finset.univ.filter fun x => x ∈ X ∧ own x = i := by
      ext; simp
    have e' : Xᶜ = Finset.univ.filter fun y => y ∉ X := by ext; simp
    rw [e, e', Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases a : x ∈ X <;> by_cases h : own x = i <;> simp [a, h, Finset.sum_filter]
  rw [selectionCost, h1, h2]

/-- **The selection game is a minimum cut game** (Topkis, p. 206): the cut capacity of player `i` is
`gᵢ(X) = dᵢ(X) + ∑_{x ∈ Mᵢ ∩ T} r x`, so the two games have the same equilibrium points. The
capacities are nonnegative if `κ`, `r` and `b` are. -/
theorem claim_4_4_8_selection_cut (P : Finset M) (κ r : M → ℝ) (b : M → M → ℝ) :
    (∀ i X, networkCut (selectionCapacity own P κ r b i) X =
      selectionCost own P κ r b i X + ∑ x with own x = i ∧ x ∈ P, r x) ∧
    (∀ i X, (cutGame own (selectionCapacity own P κ r b)).f i X =
      -selectionCost own P κ r b i (jointCut own X) - ∑ x with own x = i ∧ x ∈ P, r x) ∧
    (∀ X, (selectionGame own P κ r b).IsEquilibrium X ↔
      (cutGame own (selectionCapacity own P κ r b)).IsEquilibrium X) ∧
    ((∀ x ∉ P, 0 ≤ κ x) → (∀ x ∈ P, 0 ≤ r x) → (∀ x y, 0 ≤ b x y) →
      ∀ i u v, 0 ≤ selectionCapacity own P κ r b i u v) := by
  have h1 : ∀ i X, networkCut (selectionCapacity own P κ r b i) X =
      selectionCost own P κ r b i X + ∑ x with own x = i ∧ x ∈ P, r x := by
    intro i X
    rw [networkCut_eq, selectionCost_eq, Finset.sum_filter]
    have e : (∑ v, if v ∈ X then 0 else selectionCapacity own P κ r b i cutSource (Sum.inl v)) +
        (∑ u, if u ∈ X then selectionCapacity own P κ r b i (Sum.inl u) cutSink else 0) =
        (∑ x, if x ∈ X ∧ own x = i then (if x ∈ P then -r x else κ x) else 0) +
          ∑ x, if own x = i ∧ x ∈ P then r x else 0 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases a : x ∈ X <;> by_cases h : own x = i <;> by_cases k : x ∈ P <;>
        simp [selectionCapacity, a, h, k]
    have e0 : selectionCapacity own P κ r b i cutSource cutSink = 0 := rfl
    have e1 : ∀ u v, selectionCapacity own P κ r b i (Sum.inl u) (Sum.inl v) =
        if own u = i then b u v else 0 := fun _ _ => rfl
    simp only [e0, e1]
    linarith
  have h2 : ∀ i X, (cutGame own (selectionCapacity own P κ r b)).f i X =
      -selectionCost own P κ r b i (jointCut own X) - ∑ x with own x = i ∧ x ∈ P, r x := by
    intro i X
    change -networkCut _ _ = _
    rw [h1]
    ring
  refine ⟨h1, h2, equilibrium_transform rfl fun i p _ q _ => ?_, fun hκ hr hb i u v => ?_⟩
  · rw [h2, h2]
    change -selectionCost own P κ r b i (jointCut own p) ≤
      -selectionCost own P κ r b i (jointCut own q) ↔ _
    rw [sub_le_sub_iff_right]
  · rcases u with u | u | u <;> rcases v with v | v | v <;> simp only [selectionCapacity] <;>
      first
      | exact le_rfl
      | split_ifs with h
        · first
          | exact hb _ _
          | exact hr _ h.2
          | exact hκ _ h.2
        · exact le_rfl

/-- The first line of the display on p. 206: in the cut capacity of player `i` only the nodes of
`Xᵢ ∪ {s}` matter as origins of edges. -/
theorem claim_4_4_8_selection_display (P : Finset M) (κ r : M → ℝ) (b : M → M → ℝ) (i : ι)
    (X : Finset M) : networkCut (selectionCapacity own P κ r b i) X =
      ∑ u ∈ insert cutSource ((X.filter fun x => own x = i).map Function.Embedding.inl),
        ∑ v ∈ insert cutSink (Xᶜ.map Function.Embedding.inl),
          selectionCapacity own P κ r b i u v := by
  refine (Finset.sum_subset (Finset.insert_subset_insert _
    (Finset.map_subset_map.2 (Finset.filter_subset _ _))) fun u hu hu' => ?_).symm
  simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.inl_apply, not_or] at hu hu'
  rcases hu with rfl | ⟨x, hx, rfl⟩
  · exact absurd rfl hu'.1
  · have h : own x ≠ i := fun h => hu'.2 ⟨x, Finset.mem_filter.2 ⟨hx, h⟩, rfl⟩
    refine Finset.sum_eq_zero fun v _ => ?_
    rcases v with v | v | v <;> simp [selectionCapacity, h]

/-- The selection game is supermodular (Topkis, p. 206); only the costs `b` have to be
nonnegative. -/
theorem claim_4_4_8_selection_supermodular (P : Finset M) (κ r : M → ℝ) {b : M → M → ℝ}
    (hb : ∀ x y, 0 ≤ b x y) : (selectionGame own P κ r b).IsSupermodular := by
  refine supermodular_of_joint isSublattice_univ fun i =>
    jointCut_supermodular own (f := fun X => -selectionCost own P κ r b i X) fun X _ Y _ => ?_
  have h := networkCut_supermodular (c := selectionCapacity own P κ r b i) (fun u v => by
    simp only [selectionCapacity]
    split_ifs
    · exact hb u v
    · exact le_rfl) (Set.mem_univ X) (Set.mem_univ Y)
  simp only [(claim_4_4_8_selection_cut own P κ r b).1] at h ⊢
  linarith

/-- **Costs and returns as parameters** (Topkis, p. 206): the selection game has a greatest and a
least equilibrium point, and both increase with the returns `r` and decrease with the costs `κ`. The
parameter is the pair `(κ, r)`, with the dual order for `κ`. -/
theorem claim_4_4_8_selection_parametric [Finite ι] (P : Finset M) {b : M → M → ℝ}
    (hb : ∀ x y, 0 ≤ b x y) : EquilibriaMonotone fun p : (M → ℝ)ᵒᵈ × (M → ℝ) =>
      selectionGame own P (OrderDual.ofDual p.1) p.2 b := by
  refine parametric_finite (S := Set.univ) (fun p =>
    claim_4_4_8_selection_supermodular own P (OrderDual.ofDual p.1) p.2 hb) Set.univ_nonempty
    (Set.toFinite _) fun i X Y Z p q hYZ hpq _ _ _ _ => ?_
  have hsub : jointCut own (Function.update X i Y) ⊆ jointCut own (Function.update X i Z) :=
    ((claim_4_4_8_strategies own).2 _ _).1 (update_le_update_iff.2 ⟨hYZ, fun _ _ => le_rfl⟩)
  have hκ : ∀ x, OrderDual.ofDual q.1 x ≤ OrderDual.ofDual p.1 x := fun x => hpq.1 x
  have hr : ∀ x, p.2 x ≤ q.2 x := fun x => hpq.2 x
  simp only [selectionCost_eq]
  set A := jointCut own (Function.update X i Y)
  set B := jointCut own (Function.update X i Z)
  have key : (∑ x, if x ∈ A ∧ own x = i then
        (if x ∈ P then -p.2 x else OrderDual.ofDual p.1 x) else 0) +
      (∑ x, if x ∈ B ∧ own x = i then
        (if x ∈ P then -q.2 x else OrderDual.ofDual q.1 x) else 0) ≤
      (∑ x, if x ∈ A ∧ own x = i then
        (if x ∈ P then -q.2 x else OrderDual.ofDual q.1 x) else 0) +
      ∑ x, if x ∈ B ∧ own x = i then
        (if x ∈ P then -p.2 x else OrderDual.ofDual p.1 x) else 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 := hκ x
    have h2 := hr x
    by_cases a : x ∈ A
    · have a' := hsub a
      by_cases h : own x = i
      · simp only [a, a', h, and_self, ↓reduceIte]; linarith
      · simp [h]
    · by_cases h : x ∈ B ∧ own x = i
      · by_cases k : x ∈ P
        · simp only [a, h, k, false_and, and_self, ↓reduceIte]; linarith
        · simp only [a, h, k, false_and, and_self, ↓reduceIte]; linarith
      · simp [a, h]
  linarith

/-- An instance of the selection game with two equilibrium points: two players with one activity
each, `M = {0, 1}`; both activities are profitable with return `1`, and a player who chooses an
activity alone has the cost `2`. The least equilibrium point is the empty selection, the greatest
one is the selection of both activities. -/
theorem claim_4_4_8_instance :
    let G := selectionGame (id : Fin 2 → Fin 2) Finset.univ (fun _ => 0) (fun _ => 1) fun _ _ => 2
    G.IsSupermodular ∧ IsLeast {X | G.IsEquilibrium X} (fun _ => ∅) ∧
      IsGreatest {X | G.IsEquilibrium X} fun _ => Finset.univ := by
  intro G
  have hf : ∀ i X, G.f i X = (if i ∈ jointCut id X then 1 else 0) -
      if i ∈ jointCut id X ∧ 1 - i ∉ jointCut id X then 2 else 0 := by
    intro i X
    change -selectionCost id _ _ _ _ i (jointCut id X) = _
    rw [selectionCost_eq]
    simp only [Fin.sum_univ_two, id]
    fin_cases i <;> by_cases a : (0 : Fin 2) ∈ jointCut id X <;>
      by_cases b : (1 : Fin 2) ∈ jointCut id X <;> simp [a, b] <;> norm_num
  refine ⟨claim_4_4_8_selection_supermodular _ _ _ _ fun _ _ => zero_le_two,
    ⟨⟨trivial, fun i Y _ => ?_⟩, fun X _ i => Finset.empty_subset _⟩,
    ⟨⟨trivial, fun i Y _ => ?_⟩, fun X _ i => Finset.subset_univ _⟩⟩
  · have hi : (1 - i : Fin 2) ≠ i := by fin_cases i <;> decide
    have h1 : 1 - i ∉ jointCut id (Function.update
        (fun _ => ∅ : ∀ i : Fin 2, Finset {x : Fin 2 // id x = i}) i Y) := by
      simp [jointCut, Function.update_of_ne hi]
    have h2 : i ∉ jointCut id (fun _ => ∅ : ∀ i : Fin 2, Finset {x : Fin 2 // id x = i}) := by
      simp [jointCut]
    rw [hf, hf]
    by_cases h : i ∈ jointCut id (Function.update
      (fun _ => ∅ : ∀ i : Fin 2, Finset {x : Fin 2 // id x = i}) i Y) <;>
      simp [h, h1, h2]
  · have h2 : ∀ j, j ∈ jointCut id
        (fun _ => Finset.univ : ∀ i : Fin 2, Finset {x : Fin 2 // id x = i}) := fun j =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    rw [hf, hf]
    by_cases h : i ∈ jointCut id (Function.update
      (fun _ => Finset.univ : ∀ i : Fin 2, Finset {x : Fin 2 // id x = i}) i Y) <;>
      by_cases h' : 1 - i ∈ jointCut id (Function.update
        (fun _ => Finset.univ : ∀ i : Fin 2, Finset {x : Fin 2 // id x = i}) i Y) <;>
      simp [-Finset.univ_unique, h, h', h2]

end Topkis.SupermodularGames
