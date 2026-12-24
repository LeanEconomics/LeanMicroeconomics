/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Real.Lemmas
import TopkisSupermodularFunctions.IncreasingDifferences
import TopkisSupermodularFunctions.OrdinalGeneralizations
import TopkisSupermodularGames.Definitions

/-!
# Noncooperative games: the text of Section 4.1 and Lemma 4.2.1

Topkis, *Supermodularity and Complementarity*, pp. 176-179: the sets `S₋ᵢ` and `Sᵢ` as projections,
the case in which `S` is the product of the sets `Sᵢ`, the best joint responses as a product of the
best responses, equilibrium points as fixed points (Lemma 4.2.1), and the complementarities in a
supermodular game.

`S = ×ᵢ Sᵢ` is `G.IsProduct`. The remark that this holds if and only if `S(x) = S` for each `x` in
`S` needs a finite set of players: `claim_4_1_product_infinite_false`.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

namespace Game

variable {ι : Type*} {X : ι → Type*}

/-- The set of feasible joint strategies is the direct product `×ᵢ Sᵢ` (Topkis, p. 177). -/
def IsProduct (G : Game ι X) : Prop :=
  G.S = Set.univ.pi G.strategies

variable [DecidableEq ι]

/-- The own strategy in a feasible joint strategy is feasible given the others. -/
theorem self_mem_feasible {G : Game ι X} {x : ∀ i, X i} (hx : x ∈ G.S) (i : ι) :
    x i ∈ G.feasible i x := by
  simpa [feasible] using hx

/-- `x₋ᵢ` is in `S₋ᵢ` for `x` in `S`. -/
theorem mem_others {G : Game ι X} {x : ∀ i, X i} (hx : x ∈ G.S) (i : ι) : x ∈ G.others i :=
  ⟨x i, self_mem_feasible hx i⟩

/-- `Sᵢ(x₋ᵢ)` is contained in `Sᵢ`. -/
theorem feasible_subset (G : Game ι X) (i : ι) (x : ∀ i, X i) :
    G.feasible i x ⊆ G.strategies i := fun y hy => ⟨Function.update x i y, hy, by simp⟩

/-- Two joint strategies that agree except for player `i` have the same updates at `i`. -/
theorem update_congr {i : ι} {x z : ∀ i, X i} (h : ∀ j, j ≠ i → x j = z j) (y : X i) :
    Function.update x i y = Function.update z i y := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj, h j hj]

/-- `Sᵢ(x₋ᵢ)` depends on the strategies of the other players only. -/
theorem feasible_congr (G : Game ι X) {i : ι} {x z : ∀ i, X i} (h : ∀ j, j ≠ i → x j = z j) :
    G.feasible i x = G.feasible i z := by
  ext y
  simp only [feasible, Set.mem_ofPred_eq, update_congr h]

/-- `Yᵢ(x₋ᵢ)` depends on the strategies of the other players only. -/
theorem bestResponse_congr (G : Game ι X) {i : ι} {x z : ∀ i, X i}
    (h : ∀ j, j ≠ i → x j = z j) : G.bestResponse i x = G.bestResponse i z := by
  simp only [bestResponse, feasible_congr G h, update_congr h]

/-- `S(x)` is a subset of `S`. -/
theorem responses_subset (G : Game ι X) (x : ∀ i, X i) : G.responses x ⊆ G.S := fun _ h => h.1

/-- A feasible joint strategy `x` is in `S(x)`. -/
theorem self_mem_responses {G : Game ι X} {x : ∀ i, X i} (hx : x ∈ G.S) : x ∈ G.responses x :=
  ⟨hx, self_mem_feasible hx⟩

/-- A change of the strategy of one player is in `S(x)`. -/
theorem update_mem_responses {G : Game ι X} {x : ∀ i, X i} (hx : x ∈ G.S) {i : ι} {y : X i}
    (hy : y ∈ G.feasible i x) : Function.update x i y ∈ G.responses x := by
  refine ⟨hy, fun j => ?_⟩
  by_cases hj : j = i
  · subst hj; simpa using hy
  · simpa [hj] using self_mem_feasible hx j

/-- If `S = ×ᵢ Sᵢ`, then `Sᵢ(x₋ᵢ) = Sᵢ` for each `x₋ᵢ` in `S₋ᵢ`. -/
theorem IsProduct.feasible_eq {G : Game ι X} (hG : G.IsProduct) {i : ι} {x : ∀ i, X i}
    (hx : x ∈ G.others i) : G.feasible i x = G.strategies i := by
  refine (feasible_subset G i x).antisymm fun y hy => ?_
  obtain ⟨w, hw⟩ := hx
  have hw' : Function.update x i w ∈ Set.univ.pi G.strategies := by rw [← hG]; exact hw
  have : Function.update x i y ∈ Set.univ.pi G.strategies := by
    intro j _
    by_cases hj : j = i
    · subst hj; simpa using hy
    · simpa [hj] using hw' j trivial
  rw [← hG] at this
  exact this

/-- If `S = ×ᵢ Sᵢ`, then `S(x) = S` for each `x` in `S`; the set of players is arbitrary. -/
theorem IsProduct.responses_eq {G : Game ι X} (hG : G.IsProduct) {x : ∀ i, X i} (hx : x ∈ G.S) :
    G.responses x = G.S := by
  refine (responses_subset G x).antisymm fun y hy => ⟨hy, fun i => ?_⟩
  rw [hG.feasible_eq (mem_others hx i)]
  exact ⟨y, hy, rfl⟩

/-- The effect on `g(y, x)` of a change of the strategy of one player in `y`. -/
theorem jointPayoff_update [Fintype ι] (G : Game ι X) (x y : ∀ i, X i) (i : ι) (b : X i) :
    G.jointPayoff (Function.update y i b) x + G.f i (Function.update x i (y i)) =
      G.jointPayoff y x + G.f i (Function.update x i b) := by
  unfold jointPayoff
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (a := i) Finset.univ (fun i => G.f i (Function.update x i (y i)))
      (Finset.mem_univ i)]
  have : ∑ j ∈ Finset.univ.erase i, G.f j (Function.update x j (Function.update y i b j)) =
      ∑ j ∈ Finset.univ.erase i, G.f j (Function.update x j (y j)) :=
    Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [this]
  simp only [Function.update_self]
  ring

end Game

/-- `Sᵢ` is the union of the sets `Sᵢ(x₋ᵢ)` over `x₋ᵢ` in `S₋ᵢ` (Topkis, p. 177). -/
theorem claim_4_1_strategies_union {ι : Type*} [DecidableEq ι] {X : ι → Type*} (G : Game ι X)
    (i : ι) : G.strategies i = ⋃ x ∈ G.others i, G.feasible i x := by
  ext y
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, Game.mem_others hx i, Game.self_mem_feasible hx i⟩
  · rintro ⟨x, -, hy⟩
    exact Game.feasible_subset G i x hy

/-- `S₋ᵢ` is the projection of `S` on the strategies of the players except `i`
(Topkis, pp. 176-177). -/
theorem claim_4_1_others_projection {ι : Type*} [DecidableEq ι] {X : ι → Type*} (G : Game ι X)
    (i : ι) (x : ∀ i, X i) : x ∈ G.others i ↔ ∃ z ∈ G.S, ∀ j, j ≠ i → z j = x j := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨_, hy, fun j hj => by simp [hj]⟩
  · rintro ⟨z, hz, h⟩
    refine ⟨z i, ?_⟩
    rw [Game.feasible_congr G fun j hj => (h j hj).symm]
    exact Game.self_mem_feasible hz i

/-- For a finite nonempty set of players, `S = ×ᵢ Sᵢ` if and only if `S(x) = S` for each `x` in `S`
(Topkis, p. 177). -/
theorem claim_4_1_product_iff {ι : Type*} [DecidableEq ι] [Finite ι] [Nonempty ι]
    {X : ι → Type*} (G : Game ι X) : G.IsProduct ↔ ∀ x ∈ G.S, G.responses x = G.S := by
  refine ⟨fun h x hx => h.responses_eq hx, fun h => ?_⟩
  refine Set.Subset.antisymm (fun x hx i _ => ⟨x, hx, rfl⟩) fun z hz => ?_
  cases nonempty_fintype ι
  obtain ⟨x, hx, -⟩ := hz (Classical.arbitrary ι) trivial
  have key : ∀ s : Finset ι, (fun j => if j ∈ s then z j else x j) ∈ G.S := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hx
    | insert a s ha ih =>
      obtain ⟨w, hw, hwa⟩ := hz a trivial
      have h1 : w ∈ G.responses fun j => if j ∈ s then z j else x j := by rw [h _ ih]; exact hw
      have h2 := h1.2 a
      have h3 : w a = z a := hwa
      rw [h3] at h2
      have h4 : (fun j => if j ∈ insert a s then z j else x j) =
          Function.update (fun j => if j ∈ s then z j else x j) a (z a) := by
        funext j
        by_cases hj : j = a
        · subst hj; simp
        · simp [hj]
      rw [h4]
      exact h2
  simpa using key Finset.univ

/-- The remark on p. 177 fails for infinitely many players: if `S` consists of the sequences in
`{0, 1}` with finitely many ones, then `S(x) = S` for each `x` in `S`, but `S` is not a product. -/
theorem claim_4_1_product_infinite_false : ∃ G : Game ℕ fun _ => ℝ, G.S.Nonempty ∧
    (∀ x ∈ G.S, G.responses x = G.S) ∧ ¬ G.IsProduct := by
  let S : Set (ℕ → ℝ) := {x | (∀ i, x i = 0 ∨ x i = 1) ∧ {i | x i ≠ 0}.Finite}
  have hupd : ∀ x ∈ S, ∀ i, ∀ c : ℝ, (c = 0 ∨ c = 1) → Function.update x i c ∈ S := by
    intro x hx i c hc
    refine ⟨fun j => ?_, (hx.2.union (Set.finite_singleton i)).subset fun j hj => ?_⟩
    · by_cases hj : j = i
      · subst hj; simpa using hc
      · simpa [hj] using hx.1 j
    · by_cases hji : j = i
      · exact Or.inr hji
      · refine Or.inl ?_
        have hj' : Function.update x i c j ≠ 0 := hj
        rw [Function.update_of_ne hji] at hj'
        exact hj'
  have h0 : (fun _ => 0 : ℕ → ℝ) ∈ S := ⟨fun _ => Or.inl rfl, by simp⟩
  refine ⟨⟨S, fun _ _ => 0⟩, ⟨_, h0⟩, fun x hx => ?_, fun h => ?_⟩
  · exact (Game.responses_subset _ x).antisymm fun y hy => ⟨hy, fun i => hupd x hx i _ (hy.1 i)⟩
  · have h1 : (fun _ => 1 : ℕ → ℝ) ∈ S := by
      have h' : S = Set.univ.pi (Game.strategies ⟨S, fun _ _ => 0⟩) := h
      rw [h']
      intro i _
      exact ⟨_, hupd _ h0 i 1 (Or.inr rfl), by simp⟩
    have h2 := h1.2
    simp only [ne_eq, one_ne_zero, not_false_eq_true, Set.ofPred_true] at h2
    exact Set.infinite_univ h2

/-- If `S = ×ᵢ Sᵢ`, then a best response maximizes `fᵢ(yᵢ, x₋ᵢ)` over all of `Sᵢ`
(Topkis, p. 177). -/
theorem claim_4_1_bestResponse_product {ι : Type*} [DecidableEq ι] {X : ι → Type*} {G : Game ι X}
    (hG : G.IsProduct) {x : ∀ i, X i} (hx : x ∈ G.S) (i : ι) :
    G.bestResponse i x = argmaxOn (fun y => G.f i (Function.update x i y)) (G.strategies i) := by
  rw [Game.bestResponse, hG.feasible_eq (Game.mem_others hx i)]

/-- If `S = ×ᵢ Sᵢ` and the set of players is finite, then the set `Y(x)` of best joint responses is
the direct product of the sets `Yᵢ(x₋ᵢ)` of best responses (Topkis, pp. 177-178). -/
theorem claim_4_1_bestJointResponse_product {ι : Type*} [DecidableEq ι] [Fintype ι]
    {X : ι → Type*} {G : Game ι X} (hG : G.IsProduct) {x : ∀ i, X i} (hx : x ∈ G.S) :
    G.bestJointResponse x = Set.univ.pi fun i => G.bestResponse i x := by
  ext y
  constructor
  · rintro ⟨hy, hmax⟩ i -
    refine ⟨hy.2 i, fun b hb => ?_⟩
    have h1 : Function.update y i b ∈ G.responses x := by
      rw [hG.responses_eq hx] at hy ⊢
      change b ∈ G.feasible i y
      rw [hG.feasible_eq (Game.mem_others hy i)]
      exact Game.feasible_subset G i x hb
    have h2 : G.jointPayoff (Function.update y i b) x ≤ G.jointPayoff y x := hmax _ h1
    have h3 := G.jointPayoff_update x y i b
    change G.f i (Function.update x i b) ≤ G.f i (Function.update x i (y i))
    linarith
  · intro hy
    have hyS : y ∈ G.S := by
      rw [hG]
      exact fun i _ => Game.feasible_subset G i x (hy i trivial).1
    exact ⟨⟨hyS, fun i => (hy i trivial).1⟩, fun z hz =>
      Finset.sum_le_sum fun i _ => (hy i trivial).2 _ (hz.2 i)⟩

/-- An equilibrium point is a feasible joint strategy `x` such that `xᵢ` is a best response to `x₋ᵢ`
for each player `i` (Topkis, p. 178). The set of players is arbitrary. -/
theorem claim_4_1_equilibrium_iff {ι : Type*} [DecidableEq ι] {X : ι → Type*} {G : Game ι X}
    {x : ∀ i, X i} : G.IsEquilibrium x ↔ x ∈ G.S ∧ ∀ i, x i ∈ G.bestResponse i x := by
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun i => ⟨Game.self_mem_feasible hx i, fun y hy => ?_⟩⟩
    simpa using h i y hy
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun i y hy => ?_⟩
    simpa using (h i).2 y hy

/-- With infinitely many players the sum in the definition of `g(y, x)` can diverge, also if `S` is
a product and the payoff functions are constant (Topkis, p. 178). -/
theorem claim_4_1_infinite_sum : ∃ G : Game ℕ fun _ => ℝ, G.S.Nonempty ∧ G.IsProduct ∧
    ∀ x y : ℕ → ℝ, ¬ Summable fun i => G.f i (Function.update x i (y i)) := by
  refine ⟨⟨Set.univ, fun _ _ => 1⟩, ⟨0, trivial⟩, ?_, fun x y h => ?_⟩
  · refine (Set.eq_univ_of_forall fun x i _ => ⟨x, trivial, rfl⟩).symm
  · have h1 := h.tendsto_atTop_zero
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-- **Lemma 4.2.1** (Topkis, p. 179). The equilibrium points are the fixed points of the best joint
response correspondence `Y(x)` on `S`. -/
theorem lemma_4_2_1 {ι : Type*} [DecidableEq ι] [Fintype ι] {X : ι → Type*} (G : Game ι X) :
    {x | G.IsEquilibrium x} = {x | x ∈ G.S ∧ x ∈ G.bestJointResponse x} := by
  ext x
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, Game.self_mem_responses hx, fun y hy => ?_⟩
    refine Finset.sum_le_sum fun i _ => ?_
    simpa using h i _ (hy.2 i)
  · rintro ⟨hx, -, h⟩
    refine ⟨hx, fun i y hy => ?_⟩
    have h1 : G.jointPayoff (Function.update x i y) x ≤ G.jointPayoff x x :=
      h _ (Game.update_mem_responses hx hy)
    have h2 := G.jointPayoff_update x x i y
    rw [Function.update_eq_self] at h2
    linarith

/-- Lemma 4.2.1 for an arbitrary set of players and `S = ×ᵢ Sᵢ`, where the best joint response
correspondence is the product of the best response correspondences (Topkis, pp. 177 and 184). -/
theorem lemma_4_2_1_product {ι : Type*} [DecidableEq ι] {X : ι → Type*} (G : Game ι X) :
    {x | G.IsEquilibrium x} =
      {x | x ∈ G.S ∧ x ∈ Set.univ.pi fun i => G.bestResponse i x} := by
  ext x
  exact claim_4_1_equilibrium_iff.trans (and_congr_right fun _ => by simp [Set.mem_pi])

/-- In a supermodular game with `Xᵢ = ℝ^{mᵢ}`, for the payoff function of player `i` each pair of
components of the strategy of player `i` are complements, and each component is complementary with
each component of the strategy of each other player (Topkis, pp. 178-179): increasing differences
in each such pair of components. -/
theorem claim_4_1_complements {ι : Type*} [DecidableEq ι] {κ : ι → Type*}
    [∀ i, DecidableEq (κ i)] {G : Game ι fun i => κ i → ℝ} (hG : G.IsSupermodular) (i : ι) :
    (∀ x ∈ G.others i,
      IncreasingDiffPiOn (fun y => G.f i (Function.update x i y)) (G.strategies i)) ∧
    ∀ j, j ≠ i → ∀ (a : κ i) (b : κ j) (x : ∀ i, κ i → ℝ),
      IncreasingDiffOn (fun r s => G.f i (Function.update
          (Function.update x j (Function.update (x j) b s)) i (Function.update (x i) a r)))
        {p | Function.update (x i) a p.1 ∈ G.strategies i ∧
          Function.update x j (Function.update (x j) b p.2) ∈ G.others i} := by
  refine ⟨fun x hx => theorem_2_6_1 (hG.supermodular i x hx), ?_⟩
  intro j hj a b x r r' s s' hr hs h1 h2 h3 _
  have := hG.increasingDiff i _ h1.1 _ h2.1 (update_le_update_iff.2 ⟨hr, fun _ _ => le_rfl⟩)
    _ h1.2 _ h3.2 fun l _ => by
      by_cases hl : l = j
      · subst hl
        simpa using (update_le_update_iff.2 ⟨hs, fun _ _ => le_rfl⟩ :
          Function.update (x l) b s ≤ Function.update (x l) b s')
      · simp [hl]
  simp only at this ⊢
  linarith

end Topkis.SupermodularGames
