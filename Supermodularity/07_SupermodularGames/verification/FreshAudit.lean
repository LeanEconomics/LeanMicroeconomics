import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import TopkisSupermodularFunctions.Definitions
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Real.Lemmas
import TopkisSupermodularFunctions.IncreasingDifferences
import TopkisSupermodularFunctions.OrdinalGeneralizations
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Order.Archimedean
import TopkisComparativeStatics.IncreasingSelections
import Mathlib.Topology.Sequences
import TopkisLattices.FixedPoints
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.Order.Height
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Data.Nat.ModEq
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Semicontinuity.Basic
import TopkisLattices.Basics
import TopkisSupermodularFunctions.LogSupermodular
import TopkisSupermodularFunctions.GeneralizedComposition
import TopkisSupermodularFunctions.ConvexComposition
import Mathlib.Analysis.Convex.Slope
import TopkisSupermodularFunctions.SupermodularExamples
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Noncooperative games: definitions

Topkis, *Supermodularity and Complementarity*, Section 4.1 (pp. 175-179).

A joint strategy is `x : ∀ i, X i`, where the strategies of player `i` form a lattice `X i`; in the
book `X i = ℝ^{mᵢ}`. The book's `(yᵢ, x₋ᵢ)` is `Function.update x i y`, and `x₋ᵢ` is represented by
any joint strategy `x`, whose own component `x i` plays no role.

Departure: the book defines the payoff functions on the set `S` of feasible joint strategies only,
but the conditions of a supermodular game (p. 178) concern `fᵢ` on the possibly larger set
`Sᵢ × S₋ᵢ`. Here the payoff functions are defined for all joint strategies, and every condition
says where it is imposed.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

/-- A **noncooperative game** (Topkis, p. 176): the set `S` of feasible joint strategies and the
payoff function `f i` of each player `i`. -/
structure Game (ι : Type*) (X : ι → Type*) where
  /-- the feasible joint strategies -/
  S : Set (∀ i, X i)
  /-- the payoff functions -/
  f : ι → (∀ i, X i) → ℝ

namespace Game

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*}

/-- `Sᵢ(x₋ᵢ)` (Topkis, p. 176): the feasible strategies of player `i` given `x₋ᵢ`. -/
def feasible (G : Game ι X) (i : ι) (x : ∀ i, X i) : Set (X i) :=
  {y | Function.update x i y ∈ G.S}

/-- `S₋ᵢ` (Topkis, p. 176): the joint strategies of the other players that are feasible with some
strategy of player `i`. -/
def others (G : Game ι X) (i : ι) : Set (∀ i, X i) :=
  {x | (G.feasible i x).Nonempty}

omit [DecidableEq ι] in
/-- `Sᵢ` (Topkis, p. 177): the strategies of player `i` that occur in a feasible joint strategy. -/
def strategies (G : Game ι X) (i : ι) : Set (X i) :=
  (fun x => x i) '' G.S

/-- `S(x)` (Topkis, p. 177): the feasible joint strategies `y` such that each `y i` is feasible
given `x₋ᵢ`. -/
def responses (G : Game ι X) (x : ∀ i, X i) : Set (∀ i, X i) :=
  {y | y ∈ G.S ∧ ∀ i, y i ∈ G.feasible i x}

/-- `Yᵢ(x₋ᵢ)` (Topkis, p. 177): the best responses of player `i`. -/
def bestResponse (G : Game ι X) (i : ι) (x : ∀ i, X i) : Set (X i) :=
  argmaxOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)

/-- `g(y, x) = ∑ᵢ fᵢ(yᵢ, x₋ᵢ)` (Topkis, p. 177). -/
def jointPayoff [Fintype ι] (G : Game ι X) (y x : ∀ i, X i) : ℝ :=
  ∑ i, G.f i (Function.update x i (y i))

/-- `Y(x)` (Topkis, p. 177): the best joint responses to `x`. -/
def bestJointResponse [Fintype ι] (G : Game ι X) (x : ∀ i, X i) : Set (∀ i, X i) :=
  argmaxOn (fun y => G.jointPayoff y x) (G.responses x)

/-- An **equilibrium point** (Topkis, p. 178). -/
def IsEquilibrium (G : Game ι X) (x : ∀ i, X i) : Prop :=
  x ∈ G.S ∧ ∀ i, ∀ y ∈ G.feasible i x, G.f i (Function.update x i y) ≤ G.f i x

/-- A **supermodular game** (Topkis, p. 178): `S` is a sublattice, `fᵢ(yᵢ, x₋ᵢ)` is supermodular in
`yᵢ` on `Sᵢ` for each `x₋ᵢ` in `S₋ᵢ`, and has increasing differences in `(yᵢ, x₋ᵢ)` on
`Sᵢ × S₋ᵢ`. -/
structure IsSupermodular [∀ i, Lattice (X i)] (G : Game ι X) : Prop where
  sublattice : IsSublattice G.S
  supermodular : ∀ i, ∀ x ∈ G.others i,
    SupermodularOn (fun y => G.f i (Function.update x i y)) (G.strategies i)
  increasingDiff : ∀ i, ∀ a ∈ G.strategies i, ∀ b ∈ G.strategies i, a ≤ b →
    ∀ x ∈ G.others i, ∀ z ∈ G.others i, (∀ j, j ≠ i → x j ≤ z j) →
      G.f i (Function.update x i b) - G.f i (Function.update x i a) ≤
        G.f i (Function.update z i b) - G.f i (Function.update z i a)

/-- A **quasisupermodular game** (Topkis, p. 179). The second condition is the single crossing
property in `(yᵢ, x₋ᵢ)` on `Sᵢ × S₋ᵢ`. -/
structure IsQuasisupermodular [∀ i, Lattice (X i)] (G : Game ι X) : Prop where
  sublattice : IsSublattice G.S
  quasisupermodular : ∀ i, ∀ x ∈ G.others i,
    QuasisupermodularOn (fun y => G.f i (Function.update x i y)) (G.strategies i)
  singleCrossing : ∀ i, ∀ a ∈ G.strategies i, ∀ b ∈ G.strategies i, a ≤ b →
    ∀ x ∈ G.others i, ∀ z ∈ G.others i, (∀ j, j ≠ i → x j ≤ z j) →
      (G.f i (Function.update x i a) ≤ G.f i (Function.update x i b) →
        G.f i (Function.update z i a) ≤ G.f i (Function.update z i b)) ∧
      (G.f i (Function.update x i a) < G.f i (Function.update x i b) →
        G.f i (Function.update z i a) < G.f i (Function.update z i b))

/-- The strategies of the other players are irrelevant in the own component: `Sᵢ(x₋ᵢ)` does not
depend on `x i`. -/
theorem feasible_update (G : Game ι X) (i : ι) (x : ∀ i, X i) (y : X i) :
    G.feasible i (Function.update x i y) = G.feasible i x := by
  simp [feasible]

end Game

end Topkis.SupermodularGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Conditions on the payoffs at feasible joint strategies

Topkis, *Supermodularity and Complementarity*, pp. 178-179. A supermodular game has conditions on
`fᵢ` on the set `Sᵢ × S₋ᵢ`, which can contain points outside `S`, where the book does not define
`fᵢ`. This module has conditions that use feasible joint strategies only and that are enough for the
results of Section 4.2.

* `IsCrossSupermodular G H` compares two games: `S^G` is below `S^H` in the induced set order, and
  `f^G(p) + f^H(q) ≤ f^G(p ⊓ q) + f^H(p ⊔ q)` for `p` in `S^G` and `q` in `S^H` with
  `p₋ᵢ ≤ q₋ᵢ`. All points are feasible.
* `IsCrossQuasisupermodular G H` is the ordinal form.

A supermodular game satisfies `IsCrossSupermodular G G`, and this is the hypothesis used later. It
is not enough to restrict the two conditions of the book to the points of `S`
(`claim_4_1_restricted_conditions_false`).
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

namespace Game

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, Lattice (X i)]

omit [DecidableEq ι] in
/-- The game `G` is below the game `H`: the feasible sets are ordered by the induced set order, and
the payoffs satisfy the inequality of Lemma 2.8.1 for each player, at feasible points. -/
structure IsCrossSupermodular (G H : Game ι X) : Prop where
  inducedLE : InducedLE G.S H.S
  payoff : ∀ i, ∀ p ∈ G.S, ∀ q ∈ H.S, (∀ j, j ≠ i → p j ≤ q j) →
    G.f i p + H.f i q ≤ G.f i (p ⊓ q) + H.f i (p ⊔ q)

omit [DecidableEq ι] in
/-- The ordinal form of `IsCrossSupermodular`. -/
structure IsCrossQuasisupermodular (G H : Game ι X) : Prop where
  inducedLE : InducedLE G.S H.S
  payoff : ∀ i, ∀ p ∈ G.S, ∀ q ∈ H.S, (∀ j, j ≠ i → p j ≤ q j) →
    (G.f i (p ⊓ q) ≤ G.f i p → H.f i q ≤ H.f i (p ⊔ q)) ∧
    (G.f i (p ⊓ q) < G.f i p → H.f i q < H.f i (p ⊔ q))

/-- The meet of two joint strategies that are ordered except for player `i`. -/
theorem inf_eq_update {i : ι} {p q : ∀ i, X i} (h : ∀ j, j ≠ i → p j ≤ q j) :
    p ⊓ q = Function.update p i (p i ⊓ q i) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj, h j hj]

/-- The join of two joint strategies that are ordered except for player `i`. -/
theorem sup_eq_update {i : ι} {p q : ∀ i, X i} (h : ∀ j, j ≠ i → p j ≤ q j) :
    p ⊔ q = Function.update q i (p i ⊔ q i) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj, h j hj]

omit [DecidableEq ι] in
/-- The cardinal condition implies the ordinal one. -/
theorem IsCrossSupermodular.quasi {G H : Game ι X} (h : G.IsCrossSupermodular H) :
    G.IsCrossQuasisupermodular H :=
  ⟨h.inducedLE, fun i p hp q hq hpq =>
    ⟨fun h1 => by linarith [h.payoff i p hp q hq hpq],
      fun h1 => by linarith [h.payoff i p hp q hq hpq]⟩⟩

/-- Conditions like those of the book that imply `IsCrossSupermodular`: in the game `H` the payoffs
are supermodular in the own strategy on a set `U i` that contains the strategies of player `i` in
both games, and the payoffs have increasing differences in the own strategy and the pair of the
strategies of the others and the game. -/
theorem isCrossSupermodular_of {G H : Game ι X} {U : ∀ i, Set (X i)}
    (hS : InducedLE G.S H.S) (hG : ∀ i, G.strategies i ⊆ U i) (hH : ∀ i, H.strategies i ⊆ U i)
    (hsm : ∀ i, ∀ x ∈ H.others i,
      SupermodularOn (fun y => H.f i (Function.update x i y)) (U i))
    (hd : ∀ i, ∀ a ∈ U i, ∀ b ∈ U i, a ≤ b → ∀ x ∈ G.others i, ∀ z ∈ H.others i,
      (∀ j, j ≠ i → x j ≤ z j) →
      G.f i (Function.update x i b) - G.f i (Function.update x i a) ≤
        H.f i (Function.update z i b) - H.f i (Function.update z i a)) :
    G.IsCrossSupermodular H := by
  refine ⟨hS, fun i p hp q hq hpq => ?_⟩
  have h1 := hsm i q (mem_others hq i) (hG i ⟨p, hp, rfl⟩) (hH i ⟨q, hq, rfl⟩)
  have h2 := hd i (p i ⊓ q i) (hG i ⟨_, (hS hp hq).1, rfl⟩) (p i) (hG i ⟨p, hp, rfl⟩) inf_le_left
    p (mem_others hp i) q (mem_others hq i) hpq
  rw [inf_eq_update hpq, sup_eq_update hpq]
  simp only [Function.update_eq_self] at h1 h2
  linarith

/-- The ordinal form of `isCrossSupermodular_of`, with quasisupermodularity and the single crossing
property. -/
theorem isCrossQuasisupermodular_of {G H : Game ι X} {U : ∀ i, Set (X i)}
    (hS : InducedLE G.S H.S) (hG : ∀ i, G.strategies i ⊆ U i) (hH : ∀ i, H.strategies i ⊆ U i)
    (hsm : ∀ i, ∀ x ∈ H.others i,
      QuasisupermodularOn (fun y => H.f i (Function.update x i y)) (U i))
    (hd : ∀ i, ∀ a ∈ U i, ∀ b ∈ U i, a ≤ b → ∀ x ∈ G.others i, ∀ z ∈ H.others i,
      (∀ j, j ≠ i → x j ≤ z j) →
      (G.f i (Function.update x i a) ≤ G.f i (Function.update x i b) →
        H.f i (Function.update z i a) ≤ H.f i (Function.update z i b)) ∧
      (G.f i (Function.update x i a) < G.f i (Function.update x i b) →
        H.f i (Function.update z i a) < H.f i (Function.update z i b))) :
    G.IsCrossQuasisupermodular H := by
  refine ⟨hS, fun i p hp q hq hpq => ?_⟩
  have h1 := hsm i q (mem_others hq i) (hG i ⟨p, hp, rfl⟩) (hH i ⟨q, hq, rfl⟩)
  have h2 := hd i (p i ⊓ q i) (hG i ⟨_, (hS hp hq).1, rfl⟩) (p i) (hG i ⟨p, hp, rfl⟩) inf_le_left
    p (mem_others hp i) q (mem_others hq i) hpq
  rw [inf_eq_update hpq, sup_eq_update hpq]
  simp only [Function.update_eq_self] at h1 h2
  exact ⟨fun h => h1.1 (h2.1 h), fun h => h1.2 (h2.2 h)⟩

/-- A supermodular game satisfies the condition at feasible points. -/
theorem IsSupermodular.cross {G : Game ι X} (h : G.IsSupermodular) : G.IsCrossSupermodular G :=
  isCrossSupermodular_of (inducedLE_self_iff.2 h.sublattice) (fun _ => subset_rfl)
    (fun _ => subset_rfl) h.supermodular h.increasingDiff

/-- A quasisupermodular game satisfies the ordinal condition at feasible points. -/
theorem IsQuasisupermodular.cross {G : Game ι X} (h : G.IsQuasisupermodular) :
    G.IsCrossQuasisupermodular G :=
  isCrossQuasisupermodular_of (inducedLE_self_iff.2 h.sublattice) (fun _ => subset_rfl)
    (fun _ => subset_rfl) h.quasisupermodular h.singleCrossing

/-- A supermodular game is a quasisupermodular game (Topkis, pp. 178-179, with Lemma 2.6.5). -/
theorem IsSupermodular.isQuasisupermodular {G : Game ι X} (h : G.IsSupermodular) :
    G.IsQuasisupermodular where
  sublattice := h.sublattice
  quasisupermodular i x hx := lemma_2_6_5_b (h.supermodular i x hx)
  singleCrossing i a ha b hb hab x hx z hz hxz :=
    ⟨fun h1 => by linarith [h.increasingDiff i a ha b hb hab x hx z hz hxz],
      fun h1 => by linarith [h.increasingDiff i a ha b hb hab x hx z hz hxz]⟩

end Game

/-- A quasisupermodular game that is not supermodular: `S = {0, 1}²`, `f₁(x) = x₁ (3 - 2 x₂)` and
`f₂ = 0`. The payoff of player 1 increases with `x₁`, but less so if `x₂` is larger. -/
theorem claim_4_1_quasi_not_supermodular : ∃ G : Game (Fin 2) fun _ => ℝ,
    G.IsQuasisupermodular ∧ G.IsProduct ∧ G.S.Finite ∧ G.S.Nonempty ∧ ¬ G.IsSupermodular := by
  let G : Game (Fin 2) fun _ => ℝ :=
    ⟨{x | ∀ i, x i = 0 ∨ x i = 1}, fun i x => if i = 0 then x 0 * (3 - 2 * x 1) else 0⟩
  have hoth : ∀ x ∈ G.others 0, x 1 = 0 ∨ x 1 = 1 := by
    rintro x ⟨y, hy⟩
    simpa using hy 1
  have hmem : ∀ x : Fin 2 → ℝ, x 0 = 0 ∨ x 0 = 1 → x 1 = 0 ∨ x 1 = 1 → x ∈ G.S :=
    fun x h0 h1 => Fin.forall_fin_two.2 ⟨h0, h1⟩
  refine ⟨G, ⟨⟨fun p hp q hq i => ?_, fun p hp q hq i => ?_⟩, fun i x _ => ?_, ?_⟩, ?_, ?_,
    ⟨fun _ => 0, fun _ => Or.inl rfl⟩, fun h => ?_⟩
  · rcases hp i with h | h <;> rcases hq i with k | k <;> simp [h, k]
  · rcases hp i with h | h <;> rcases hq i with k | k <;> simp [h, k]
  · exact lemma_2_6_5_a _ _
  · rw [Fin.forall_fin_two]
    refine ⟨fun a _ b _ hab x hx z hz _ => ?_, fun a _ b _ _ x _ z _ _ => by simp [G]⟩
    have hx0 : 0 < 3 - 2 * x 1 := by rcases hoth x hx with h | h <;> norm_num [h]
    have hz0 : 0 < 3 - 2 * z 1 := by rcases hoth z hz with h | h <;> norm_num [h]
    have h1 : G.f 0 (Function.update x 0 a) < G.f 0 (Function.update x 0 b) →
        a < b := fun h => by
      simp only [G, ↓reduceIte, Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
        Function.update_of_ne] at h
      exact lt_of_mul_lt_mul_right h hx0.le
    refine ⟨fun _ => ?_, fun h => ?_⟩
    · simpa [G] using mul_le_mul_of_nonneg_right hab hz0.le
    · simpa [G] using mul_lt_mul_of_pos_right (h1 h) hz0
  · refine Set.Subset.antisymm (fun x hx i _ => ⟨x, hx, rfl⟩) fun x hx i => ?_
    obtain ⟨w, hw, hwi⟩ := hx i trivial
    have hwi' : w i = x i := hwi
    rw [← hwi']
    exact hw i
  · have hS : G.S = Set.univ.pi fun _ => {0, 1} := by
      ext x
      simp [G, Set.mem_pi]
    rw [hS]
    exact Set.Finite.pi fun _ => (Set.finite_singleton (1 : ℝ)).insert 0
  · have h0 : (fun _ => 0 : Fin 2 → ℝ) ∈ G.S := fun _ => Or.inl rfl
    have h1 : (fun _ => 1 : Fin 2 → ℝ) ∈ G.S := fun _ => Or.inr rfl
    have := h.increasingDiff 0 0 ⟨_, h0, rfl⟩ 1 ⟨_, h1, rfl⟩ zero_le_one _ (Game.mem_others h0 0)
      _ (Game.mem_others h1 0) fun _ _ => zero_le_one
    norm_num [G] at this

/-- If each strategy space is a chain, then the condition at feasible points follows from
increasing differences at the points of `S` alone: `S` is a sublattice and the difference inequality
holds whenever the four joint strategies are feasible. -/
theorem claim_4_1_feasible_chains {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {G : Game ι X} (hS : IsSublattice G.S)
    (hd : ∀ i, ∀ a b : X i, a ≤ b → ∀ x z : ∀ i, X i, (∀ j, j ≠ i → x j ≤ z j) →
      Function.update x i a ∈ G.S → Function.update x i b ∈ G.S →
      Function.update z i a ∈ G.S → Function.update z i b ∈ G.S →
      G.f i (Function.update x i b) - G.f i (Function.update x i a) ≤
        G.f i (Function.update z i b) - G.f i (Function.update z i a)) :
    G.IsCrossSupermodular G := by
  refine ⟨inducedLE_self_iff.2 hS, fun i p hp q hq hpq => ?_⟩
  rcases le_total (p i) (q i) with h | h
  · have hle : p ≤ q := fun j => by
      by_cases hj : j = i
      · subst hj; exact h
      · exact hpq j hj
    rw [inf_eq_left.2 hle, sup_eq_right.2 hle]
  · have hi : p ⊓ q = Function.update p i (q i) := by
      rw [Game.inf_eq_update hpq, inf_eq_right.2 h]
    have hs : p ⊔ q = Function.update q i (p i) := by
      rw [Game.sup_eq_update hpq, sup_eq_left.2 h]
    have h1 := hS.infClosed hp hq
    have h2 := hS.supClosed hp hq
    rw [hi] at h1 ⊢
    rw [hs] at h2 ⊢
    have := hd i (q i) (p i) h p q hpq h1 (by simpa using hp) (by simpa using hq) h2
    simp only [Function.update_eq_self] at this
    linarith

/-- The game used in `claim_4_1_restricted_conditions_false`: `m₁ = m₂ = 2`, the strategies are
`((a, s), (s, 0))` with `a` and `s` in `{0, 1}`, `f₁(x) = a + s - 2as` and `f₂ = 0`. -/
abbrev restrictedGame : Game (Fin 2) fun _ => Fin 2 → ℝ where
  S := {p | (p 0 0 = 0 ∨ p 0 0 = 1) ∧ (p 0 1 = 0 ∨ p 0 1 = 1) ∧ p 1 0 = p 0 1 ∧ p 1 1 = 0}
  f i p := if i = 0 then p 0 0 + p 0 1 - 2 * p 0 0 * p 0 1 else 0

/-- It is not enough to require the two conditions of a supermodular game at the points of `S` only
(Topkis, p. 178). In this game `S` is a finite sublattice, `fᵢ(yᵢ, x₋ᵢ)` is supermodular in `yᵢ` on
`Sᵢ(x₋ᵢ)` for each `x₋ᵢ` in `S₋ᵢ`, and the inequality of increasing differences holds whenever the
four joint strategies are feasible, but there is no greatest and no least equilibrium point. -/
theorem claim_4_1_restricted_conditions_false :
    IsSublattice restrictedGame.S ∧ restrictedGame.S.Nonempty ∧ restrictedGame.S.Finite ∧
    (∀ i, ∀ x ∈ restrictedGame.others i, SupermodularOn
      (fun y => restrictedGame.f i (Function.update x i y)) (restrictedGame.feasible i x)) ∧
    (∀ i, ∀ a b : Fin 2 → ℝ, a ≤ b → ∀ x z : Fin 2 → Fin 2 → ℝ, (∀ j, j ≠ i → x j ≤ z j) →
      Function.update x i a ∈ restrictedGame.S → Function.update x i b ∈ restrictedGame.S →
      Function.update z i a ∈ restrictedGame.S → Function.update z i b ∈ restrictedGame.S →
      restrictedGame.f i (Function.update x i b) - restrictedGame.f i (Function.update x i a) ≤
        restrictedGame.f i (Function.update z i b) -
          restrictedGame.f i (Function.update z i a)) ∧
    {x | restrictedGame.IsEquilibrium x} = {![![1, 0], ![0, 0]], ![![0, 1], ![1, 0]]} ∧
    (¬ ∃ g, IsGreatest {x | restrictedGame.IsEquilibrium x} g) ∧
    ¬ ∃ l, IsLeast {x | restrictedGame.IsEquilibrium x} l := by
  have hE : {x | restrictedGame.IsEquilibrium x} =
      {![![1, 0], ![0, 0]], ![![0, 1], ![1, 0]]} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, Game.IsEquilibrium,
      Game.feasible, Fin.forall_fin_two, Fin.isValue]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5, -⟩
      have ha := h5 ![1 - x 0 0, x 0 1] (by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rcases h1 with h | h <;> simp [h]
        · simpa using h2
        · simpa using h3
        · simpa using h4)
      simp only [↓reduceIte, Function.update_self, Matrix.cons_val_zero, Matrix.cons_val_one] at ha
      rcases h2 with h2 | h2
      · left
        rcases h1 with h1 | h1
        · norm_num [h1, h2] at ha
        · funext i j
          fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4]
      · right
        rcases h1 with h1 | h1
        · funext i j
          fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4]
        · norm_num [h1, h2] at ha
    · rintro (rfl | rfl)
      · refine ⟨by simp, fun y hy => ?_, fun y _ => by simp⟩
        obtain ⟨h1, h2, h3, h4⟩ := hy
        simp only [Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
          Function.update_of_ne, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.isValue] at h1 h3
        rcases h1 with h1 | h1 <;> simp [h1, ← h3]
      · refine ⟨by simp, fun y hy => ?_, fun y _ => by simp⟩
        obtain ⟨h1, h2, h3, h4⟩ := hy
        simp only [Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
          Function.update_of_ne, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.isValue] at h1 h3
        rcases h1 with h1 | h1 <;> norm_num [h1, ← h3]
  have hne1 : ¬ (![![1, 0], ![0, 0]] : Fin 2 → Fin 2 → ℝ) ≤ ![![0, 1], ![1, 0]] := fun h => by
    have := h 0 0
    norm_num at this
  have hne2 : ¬ (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → ℝ) ≤ ![![1, 0], ![0, 0]] := fun h => by
    have := h 0 1
    norm_num at this
  refine ⟨⟨?_, ?_⟩, ⟨0, by simp⟩, ?_, ?_, ?_, hE, ?_, ?_⟩
  · rintro p ⟨h1, h2, h3, h4⟩ q ⟨k1, k2, k3, k4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases h1 with h | h <;> rcases k1 with k | k <;> simp [h, k]
    · rcases h2 with h | h <;> rcases k2 with k | k <;> simp [h, k]
    · simp [h3, k3]
    · simp [h4, k4]
  · rintro p ⟨h1, h2, h3, h4⟩ q ⟨k1, k2, k3, k4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases h1 with h | h <;> rcases k1 with k | k <;> simp [h, k]
    · rcases h2 with h | h <;> rcases k2 with k | k <;> simp [h, k]
    · simp [h3, k3]
    · simp [h4, k4]
  · refine Set.Finite.subset (Set.toFinite ((fun c : ℝ × ℝ =>
      (![![c.1, c.2], ![c.2, 0]] : Fin 2 → Fin 2 → ℝ)) '' (({0, 1} : Set ℝ) ×ˢ {0, 1}))) ?_
    rintro p ⟨h1, h2, h3, h4⟩
    refine ⟨(p 0 0, p 0 1), ⟨h1, h2⟩, ?_⟩
    funext i j
    fin_cases i <;> fin_cases j <;> simp [h3, h4]
  · rw [Fin.forall_fin_two]
    refine ⟨fun x _ a ha b hb => ?_, fun x _ a _ b _ => by simp⟩
    have h1 : x 1 0 = a 1 := by simpa using ha.2.2.1
    have h2 : x 1 0 = b 1 := by simpa using hb.2.2.1
    have h3 : a 1 = b 1 := h1.symm.trans h2
    simp only [↓reduceIte, Function.update_self, Pi.sup_apply, Pi.inf_apply, h3, sup_idem, inf_idem]
    rcases le_total (a 0) (b 0) with h | h
    · rw [sup_eq_right.2 h, inf_eq_left.2 h]; linarith
    · rw [sup_eq_left.2 h, inf_eq_right.2 h]
  · rw [Fin.forall_fin_two]
    refine ⟨fun a b _ x z _ h1 _ h3 _ => ?_, fun a b _ x z _ _ _ _ _ => by simp⟩
    have k1 : x 1 0 = a 1 := by simpa using h1.2.2.1
    have k3 : z 1 0 = a 1 := by simpa using h3.2.2.1
    simp
  · rw [hE]
    rintro ⟨g, hg, hub⟩
    rcases hg with rfl | rfl
    · exact hne2 (hub (Or.inr rfl))
    · exact hne1 (hub (Or.inl rfl))
  · rw [hE]
    rintro ⟨g, hg, hlb⟩
    rcases hg with rfl | rfl
    · exact hne1 (hlb (Or.inr rfl))
    · exact hne2 (hlb (Or.inl rfl))

end Topkis.SupermodularGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Best responses in supermodular games: Lemma 4.2.2

Topkis, *Supermodularity and Complementarity*, pp. 180-181 and the extensions of p. 184.

The strategy spaces `X i` are lattices with a topology for which the order is closed; the book has
`X i = ℝ^{mᵢ}` (`lemma_4_2_2`, all parts for that case). For each part there are up to three forms:

* `lemma_4_2_2_a`, ... for supermodular games with finitely many players;
* names ending in `_feasible`, with the weaker conditions of `FeasibleConditions` at feasible joint
  strategies only; the parts on monotonicity also compare two different games;
* names ending in `_quasi` for quasisupermodular games with an arbitrary set of players. For the
  best joint responses `S` is then a product, and the best joint response correspondence is the
  product of the best response correspondences.

"Increasing in `x₋ᵢ`" is stated for `x` and `z` with `x j ≤ z j` for each `j ≠ i`.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, Lattice (X i)]

/-! ### Monotonicity without topology -/

/-- The set `Sᵢ(x₋ᵢ)` is increasing in `x₋ᵢ` and in the feasible set (Topkis, p. 181). -/
theorem claim_4_2_feasible_increasing {G H : Game ι X} (hS : InducedLE G.S H.S) {i : ι}
    {x z : ∀ i, X i} (hxz : ∀ j, j ≠ i → x j ≤ z j) :
    InducedLE (G.feasible i x) (H.feasible i z) := by
  intro a ha b hb
  have hp : ∀ j, j ≠ i → Function.update x i a j ≤ Function.update z i b j := fun j hj => by
    simpa [hj] using hxz j hj
  have h := hS ha hb
  rw [Game.inf_eq_update hp, Game.sup_eq_update hp] at h
  simpa [Game.feasible] using h

/-- The set `S(x)` is increasing in `x` and in the feasible set (Topkis, p. 181). -/
theorem claim_4_2_responses_increasing {G H : Game ι X} (hS : InducedLE G.S H.S)
    {x z : ∀ i, X i} (hxz : x ≤ z) : InducedLE (G.responses x) (H.responses z) := by
  intro a ha b hb
  have h := hS ha.1 hb.1
  have h' := fun i => claim_4_2_feasible_increasing hS (fun j (_ : j ≠ i) => hxz j) (ha.2 i)
    (hb.2 i)
  exact ⟨⟨h.1, fun i => (h' i).1⟩, ⟨h.2, fun i => (h' i).2⟩⟩

/-- **Lemma 4.2.2(e)** at feasible points, for two games: best responses increase. -/
theorem lemma_4_2_2_e_feasible {G H : Game ι X} (h : G.IsCrossQuasisupermodular H) {i : ι}
    {x z : ∀ i, X i} (hxz : ∀ j, j ≠ i → x j ≤ z j) :
    InducedLE (G.bestResponse i x) (H.bestResponse i z) := by
  refine problems_inducedLE (claim_4_2_feasible_increasing h.inducedLE hxz) fun a ha b hb => ?_
  have hp : ∀ j, j ≠ i → Function.update x i a j ≤ Function.update z i b j := fun j hj => by
    simpa [hj] using hxz j hj
  have h1 := h.payoff i _ ha _ hb hp
  rw [Game.inf_eq_update hp, Game.sup_eq_update hp] at h1
  simpa using h1

/-- **Lemma 4.2.2(f)** at feasible points, for two games: best joint responses increase. -/
theorem lemma_4_2_2_f_feasible [Fintype ι] {G H : Game ι X} (h : G.IsCrossSupermodular H)
    {x z : ∀ i, X i} (hxz : x ≤ z) :
    InducedLE (G.bestJointResponse x) (H.bestJointResponse z) := by
  refine problems_inducedLE (claim_4_2_responses_increasing h.inducedLE hxz) fun a ha b hb => ?_
  have key : G.jointPayoff a x + H.jointPayoff b z ≤
      G.jointPayoff (a ⊓ b) x + H.jointPayoff (a ⊔ b) z := by
    unfold Game.jointPayoff
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hp : ∀ j, j ≠ i → Function.update x i (a i) j ≤ Function.update z i (b i) j :=
      fun j hj => by simpa [hj] using hxz j
    have h1 := h.payoff i _ (ha.2 i) _ (hb.2 i) hp
    rw [Game.inf_eq_update hp, Game.sup_eq_update hp] at h1
    simpa using h1
  exact ⟨fun _ => by linarith, fun _ => by linarith⟩

/-- **Lemma 4.2.2(f)** for the product of the best responses, for two games. -/
theorem lemma_4_2_2_f_product {G H : Game ι X} (h : G.IsCrossQuasisupermodular H)
    {x z : ∀ i, X i} (hxz : x ≤ z) :
    InducedLE (Set.univ.pi fun i => G.bestResponse i x)
      (Set.univ.pi fun i => H.bestResponse i z) := by
  intro a ha b hb
  have h' := fun i => lemma_4_2_2_e_feasible h (fun j (_ : j ≠ i) => hxz j) (ha i trivial)
    (hb i trivial)
  exact ⟨fun i _ => (h' i).1, fun i _ => (h' i).2⟩

/-- **Lemma 4.2.2(g)** at feasible points, for two games: the greatest and the least best responses
increase. -/
theorem lemma_4_2_2_g_feasible {G H : Game ι X} (h : G.IsCrossQuasisupermodular H) {i : ι}
    {x z : ∀ i, X i} (hxz : ∀ j, j ≠ i → x j ≤ z j) {a b : X i} :
    (IsGreatest (G.bestResponse i x) a → IsGreatest (H.bestResponse i z) b → a ≤ b) ∧
      (IsLeast (G.bestResponse i x) a → IsLeast (H.bestResponse i z) b → a ≤ b) :=
  ⟨extremes_greatest_le (lemma_4_2_2_e_feasible h hxz),
    extremes_least_le (lemma_4_2_2_e_feasible h hxz)⟩

/-- **Lemma 4.2.2(h)** at feasible points, for two games: the greatest and the least best joint
responses increase. -/
theorem lemma_4_2_2_h_feasible [Fintype ι] {G H : Game ι X} (h : G.IsCrossSupermodular H)
    {x z a b : ∀ i, X i} (hxz : x ≤ z) :
    (IsGreatest (G.bestJointResponse x) a → IsGreatest (H.bestJointResponse z) b → a ≤ b) ∧
      (IsLeast (G.bestJointResponse x) a → IsLeast (H.bestJointResponse z) b → a ≤ b) :=
  ⟨extremes_greatest_le (lemma_4_2_2_f_feasible h hxz),
    extremes_least_le (lemma_4_2_2_f_feasible h hxz)⟩

/-! ### Compactness -/

variable [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)]

/-- If `S` is compact, then `Sᵢ(x₋ᵢ)` is compact (Topkis, p. 180). -/
theorem claim_4_2_feasible_compact {G : Game ι X} (hc : IsCompact G.S) (i : ι) (x : ∀ i, X i) :
    IsCompact (G.feasible i x) := by
  have h1 : IsClosed {z : ∀ i, X i | ∀ j, j ≠ i → z j = x j} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply j) continuous_const
  have h2 : G.feasible i x = (fun z => z i) '' (G.S ∩ {z | ∀ j, j ≠ i → z j = x j}) := by
    ext y
    constructor
    · intro hy
      exact ⟨_, ⟨hy, fun j hj => by simp [hj]⟩, by simp⟩
    · rintro ⟨z, ⟨hz, hzx⟩, rfl⟩
      rw [Game.feasible_congr G fun j hj => (hzx j hj).symm]
      exact Game.self_mem_feasible hz i
  rw [h2]
  exact (hc.inter_right h1).image (continuous_apply i)

/-- If `S` is compact, then `S(x)` is compact (Topkis, p. 180). -/
theorem claim_4_2_responses_compact {G : Game ι X} (hc : IsCompact G.S) (x : ∀ i, X i) :
    IsCompact (G.responses x) := by
  have h : G.responses x = G.S ∩ ⋂ i, (fun z : ∀ i, X i => z i) ⁻¹' G.feasible i x := by
    ext y; simp [Game.responses]
  rw [h]
  exact hc.inter_right (isClosed_iInter fun i =>
    (claim_4_2_feasible_compact hc i x).isClosed.preimage (continuous_apply i))

/-- The set of best responses is nonempty and compact. No supermodularity is needed. -/
theorem bestResponse_nonempty_compact {G : Game ι X} (hc : IsCompact G.S) {i : ι} {x : ∀ i, X i}
    (hx : x ∈ G.others i)
    (husc : UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    (G.bestResponse i x).Nonempty ∧ IsCompact (G.bestResponse i x) :=
  extremes_argmax_compact (claim_4_2_feasible_compact hc i x) hx husc

/-- The set of best joint responses is nonempty and compact. No supermodularity is needed. -/
theorem bestJointResponse_nonempty_compact [Fintype ι] {G : Game ι X} (hc : IsCompact G.S)
    {x : ∀ i, X i} (hx : x ∈ G.S)
    (husc : ∀ i, UpperSemicontinuousOn (fun y => G.f i (Function.update x i y))
      (G.feasible i x)) :
    (G.bestJointResponse x).Nonempty ∧ IsCompact (G.bestJointResponse x) := by
  refine extremes_argmax_compact (claim_4_2_responses_compact hc x)
    ⟨x, Game.self_mem_responses hx⟩ ?_
  refine upperSemicontinuousOn_sum fun i _ => ?_
  exact (husc i).comp (continuous_apply i).continuousOn fun y hy => hy.2 i

/-- The product of the sets of best responses is nonempty and compact. -/
theorem productResponse_nonempty_compact {G : Game ι X} (hc : IsCompact G.S)
    {x : ∀ i, X i} (hx : x ∈ G.S)
    (husc : ∀ i, UpperSemicontinuousOn (fun y => G.f i (Function.update x i y))
      (G.feasible i x)) :
    (Set.univ.pi fun i => G.bestResponse i x).Nonempty ∧
      IsCompact (Set.univ.pi fun i => G.bestResponse i x) := by
  have h := fun i => bestResponse_nonempty_compact hc (Game.mem_others hx i) (husc i)
  exact ⟨Set.univ_pi_nonempty_iff.2 fun i => (h i).1, isCompact_univ_pi fun i => (h i).2⟩

/-! ### Parts (a) and (c): the sets of best responses -/

/-- **Lemma 4.2.2(a)** at feasible points: the set of best responses is a nonempty compact
sublattice; it is also subcomplete. -/
theorem lemma_4_2_2_a_feasible {G : Game ι X} (h : G.IsCrossQuasisupermodular G)
    (hc : IsCompact G.S) {i : ι} {x : ∀ i, X i} (hx : x ∈ G.others i)
    (husc : UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    (G.bestResponse i x).Nonempty ∧ IsCompact (G.bestResponse i x) ∧
      IsSublattice (G.bestResponse i x) ∧ IsSubcomplete (G.bestResponse i x) := by
  have h1 := bestResponse_nonempty_compact hc hx husc
  have h2 : IsSublattice (G.bestResponse i x) :=
    inducedLE_self_iff.1 (lemma_4_2_2_e_feasible h fun _ _ => le_rfl)
  exact ⟨h1.1, h1.2, h2, topology_isSubcomplete_of_isCompact h2 h1.2⟩

/-- **Lemma 4.2.2(a)** for quasisupermodular games with an arbitrary set of players
(Topkis, p. 184). -/
theorem lemma_4_2_2_a_quasi {G : Game ι X} (hG : G.IsQuasisupermodular)
    (hc : IsCompact G.S) {i : ι} {x : ∀ i, X i} (hx : x ∈ G.others i)
    (husc : UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    (G.bestResponse i x).Nonempty ∧ IsCompact (G.bestResponse i x) ∧
      IsSublattice (G.bestResponse i x) :=
  let h := lemma_4_2_2_a_feasible hG.cross hc hx husc
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- **Lemma 4.2.2(a)** (Topkis, p. 180). In a supermodular game with `S` compact and each payoff
function upper semicontinuous in the own strategy, the set `Yᵢ(x₋ᵢ)` of best responses is a nonempty
compact sublattice for each `x₋ᵢ` in `S₋ᵢ`. -/
theorem lemma_4_2_2_a {G : Game ι X} (hG : G.IsSupermodular)
    (hc : IsCompact G.S) {i : ι} {x : ∀ i, X i} (hx : x ∈ G.others i)
    (husc : UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    (G.bestResponse i x).Nonempty ∧ IsCompact (G.bestResponse i x) ∧
      IsSublattice (G.bestResponse i x) :=
  lemma_4_2_2_a_quasi hG.isQuasisupermodular hc hx husc

/-- **Lemma 4.2.2(c)** at feasible points: there is a greatest and a least best response. -/
theorem lemma_4_2_2_c_feasible {G : Game ι X} (h : G.IsCrossQuasisupermodular G)
    (hc : IsCompact G.S) {i : ι} {x : ∀ i, X i} (hx : x ∈ G.others i)
    (husc : UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    (∃ g, IsGreatest (G.bestResponse i x) g) ∧ ∃ l, IsLeast (G.bestResponse i x) l :=
  let h := lemma_4_2_2_a_feasible h hc hx husc
  ⟨h.2.2.2.exists_isGreatest h.1, h.2.2.2.exists_isLeast h.1⟩

/-- **Lemma 4.2.2(c)** for quasisupermodular games with an arbitrary set of players
(Topkis, p. 184). -/
theorem lemma_4_2_2_c_quasi {G : Game ι X} (hG : G.IsQuasisupermodular)
    (hc : IsCompact G.S) {i : ι} {x : ∀ i, X i} (hx : x ∈ G.others i)
    (husc : UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    (∃ g, IsGreatest (G.bestResponse i x) g) ∧ ∃ l, IsLeast (G.bestResponse i x) l :=
  lemma_4_2_2_c_feasible hG.cross hc hx husc

/-- **Lemma 4.2.2(c)** (Topkis, p. 180). There exist a greatest and a least best response for each
player `i` and each `x₋ᵢ` in `S₋ᵢ`. -/
theorem lemma_4_2_2_c {G : Game ι X} (hG : G.IsSupermodular)
    (hc : IsCompact G.S) {i : ι} {x : ∀ i, X i} (hx : x ∈ G.others i)
    (husc : UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    (∃ g, IsGreatest (G.bestResponse i x) g) ∧ ∃ l, IsLeast (G.bestResponse i x) l :=
  lemma_4_2_2_c_feasible hG.cross.quasi hc hx husc

/-! ### Parts (b) and (d): the sets of best joint responses -/

/-- **Lemma 4.2.2(b)** at feasible points: the set of best joint responses is a nonempty compact
sublattice; it is also subcomplete. -/
theorem lemma_4_2_2_b_feasible [Fintype ι] {G : Game ι X} (h : G.IsCrossSupermodular G)
    (hc : IsCompact G.S) {x : ∀ i, X i} (hx : x ∈ G.S)
    (husc : ∀ i, UpperSemicontinuousOn (fun y => G.f i (Function.update x i y))
      (G.feasible i x)) :
    (G.bestJointResponse x).Nonempty ∧ IsCompact (G.bestJointResponse x) ∧
      IsSublattice (G.bestJointResponse x) ∧ IsSubcomplete (G.bestJointResponse x) := by
  have h1 := bestJointResponse_nonempty_compact hc hx husc
  have h2 : IsSublattice (G.bestJointResponse x) :=
    inducedLE_self_iff.1 (lemma_4_2_2_f_feasible h le_rfl)
  exact ⟨h1.1, h1.2, h2, topology_isSubcomplete_of_isCompact h2 h1.2⟩

/-- **Lemma 4.2.2(b)** for the product of the best responses, at feasible points. -/
theorem lemma_4_2_2_b_product {G : Game ι X} (h : G.IsCrossQuasisupermodular G)
    (hc : IsCompact G.S) {x : ∀ i, X i} (hx : x ∈ G.S)
    (husc : ∀ i, UpperSemicontinuousOn (fun y => G.f i (Function.update x i y))
      (G.feasible i x)) :
    (Set.univ.pi fun i => G.bestResponse i x).Nonempty ∧
      IsCompact (Set.univ.pi fun i => G.bestResponse i x) ∧
      IsSublattice (Set.univ.pi fun i => G.bestResponse i x) ∧
      IsSubcomplete (Set.univ.pi fun i => G.bestResponse i x) := by
  have h1 := productResponse_nonempty_compact hc hx husc
  have h2 : IsSublattice (Set.univ.pi fun i => G.bestResponse i x) :=
    inducedLE_self_iff.1 (lemma_4_2_2_f_product h le_rfl)
  exact ⟨h1.1, h1.2, h2, topology_isSubcomplete_of_isCompact h2 h1.2⟩

/-- **Lemma 4.2.2(b)** (Topkis, p. 180). The set `Y(x)` of best joint responses is a nonempty
compact sublattice for each `x` in `S`. -/
theorem lemma_4_2_2_b [Fintype ι] {G : Game ι X} (hG : G.IsSupermodular)
    (hc : IsCompact G.S) {x : ∀ i, X i} (hx : x ∈ G.S)
    (husc : ∀ i, UpperSemicontinuousOn (fun y => G.f i (Function.update x i y))
      (G.feasible i x)) :
    (G.bestJointResponse x).Nonempty ∧ IsCompact (G.bestJointResponse x) ∧
      IsSublattice (G.bestJointResponse x) :=
  let h := lemma_4_2_2_b_feasible hG.cross hc hx husc
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- **Lemma 4.2.2(b)** for quasisupermodular games with an arbitrary set of players
(Topkis, p. 184). If `S` is a product, then the product of the sets of best responses is the best
joint response correspondence. -/
theorem lemma_4_2_2_b_quasi {G : Game ι X} (hG : G.IsQuasisupermodular)
    (hc : IsCompact G.S) {x : ∀ i, X i} (hx : x ∈ G.S)
    (husc : ∀ i, UpperSemicontinuousOn (fun y => G.f i (Function.update x i y))
      (G.feasible i x)) :
    (Set.univ.pi fun i => G.bestResponse i x).Nonempty ∧
      IsCompact (Set.univ.pi fun i => G.bestResponse i x) ∧
      IsSublattice (Set.univ.pi fun i => G.bestResponse i x) :=
  let h := lemma_4_2_2_b_product hG.cross hc hx husc
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- **Lemma 4.2.2(d)** at feasible points: there is a greatest and a least best joint response. -/
theorem lemma_4_2_2_d_feasible [Fintype ι] {G : Game ι X} (h : G.IsCrossSupermodular G)
    (hc : IsCompact G.S) {x : ∀ i, X i} (hx : x ∈ G.S)
    (husc : ∀ i, UpperSemicontinuousOn (fun y => G.f i (Function.update x i y))
      (G.feasible i x)) :
    (∃ g, IsGreatest (G.bestJointResponse x) g) ∧ ∃ l, IsLeast (G.bestJointResponse x) l :=
  let h := lemma_4_2_2_b_feasible h hc hx husc
  ⟨h.2.2.2.exists_isGreatest h.1, h.2.2.2.exists_isLeast h.1⟩

/-- **Lemma 4.2.2(d)** (Topkis, p. 180). There exist a greatest and a least best joint response for
each `x` in `S`. -/
theorem lemma_4_2_2_d [Fintype ι] {G : Game ι X} (hG : G.IsSupermodular)
    (hc : IsCompact G.S) {x : ∀ i, X i} (hx : x ∈ G.S)
    (husc : ∀ i, UpperSemicontinuousOn (fun y => G.f i (Function.update x i y))
      (G.feasible i x)) :
    (∃ g, IsGreatest (G.bestJointResponse x) g) ∧ ∃ l, IsLeast (G.bestJointResponse x) l :=
  lemma_4_2_2_d_feasible hG.cross hc hx husc

/-- **Lemma 4.2.2(d)** for quasisupermodular games with an arbitrary set of players
(Topkis, p. 184). -/
theorem lemma_4_2_2_d_quasi {G : Game ι X} (hG : G.IsQuasisupermodular)
    (hc : IsCompact G.S) {x : ∀ i, X i} (hx : x ∈ G.S)
    (husc : ∀ i, UpperSemicontinuousOn (fun y => G.f i (Function.update x i y))
      (G.feasible i x)) :
    (∃ g, IsGreatest (Set.univ.pi fun i => G.bestResponse i x) g) ∧
      ∃ l, IsLeast (Set.univ.pi fun i => G.bestResponse i x) l :=
  let h := lemma_4_2_2_b_product hG.cross hc hx husc
  ⟨h.2.2.2.exists_isGreatest h.1, h.2.2.2.exists_isLeast h.1⟩

/-! ### Parts (e)-(h): monotonicity -/

omit [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- **Lemma 4.2.2(e)** (Topkis, p. 180). The best response correspondence `Yᵢ(x₋ᵢ)` is increasing in
`x₋ᵢ` on `S₋ᵢ`. Compactness and semicontinuity are not needed. -/
theorem lemma_4_2_2_e {G : Game ι X} (hG : G.IsSupermodular) (i : ι) :
    ∀ x ∈ G.others i, ∀ z ∈ G.others i, (∀ j, j ≠ i → x j ≤ z j) →
      InducedLE (G.bestResponse i x) (G.bestResponse i z) :=
  fun _ _ _ _ hxz => lemma_4_2_2_e_feasible hG.cross.quasi hxz

omit [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- **Lemma 4.2.2(e)** for quasisupermodular games with an arbitrary set of players
(Topkis, p. 184). -/
theorem lemma_4_2_2_e_quasi {G : Game ι X} (hG : G.IsQuasisupermodular) (i : ι) :
    ∀ x ∈ G.others i, ∀ z ∈ G.others i, (∀ j, j ≠ i → x j ≤ z j) →
      InducedLE (G.bestResponse i x) (G.bestResponse i z) :=
  fun _ _ _ _ hxz => lemma_4_2_2_e_feasible hG.cross hxz

omit [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- **Lemma 4.2.2(f)** (Topkis, p. 180). The best joint response correspondence `Y(x)` is increasing
in `x` on `S`. -/
theorem lemma_4_2_2_f [Fintype ι] {G : Game ι X} (hG : G.IsSupermodular) :
    IncreasingCorrOn G.bestJointResponse G.S :=
  fun _ _ _ _ hxz => lemma_4_2_2_f_feasible hG.cross hxz

omit [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- **Lemma 4.2.2(f)** for quasisupermodular games with an arbitrary set of players
(Topkis, p. 184). -/
theorem lemma_4_2_2_f_quasi {G : Game ι X} (hG : G.IsQuasisupermodular) :
    IncreasingCorrOn (fun x => Set.univ.pi fun i => G.bestResponse i x) G.S :=
  fun _ _ _ _ hxz => lemma_4_2_2_f_product hG.cross hxz

omit [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- **Lemma 4.2.2(g)** for quasisupermodular games with an arbitrary set of players
(Topkis, p. 184). -/
theorem lemma_4_2_2_g_quasi {G : Game ι X} (hG : G.IsQuasisupermodular) (i : ι)
    (r : (∀ i, X i) → X i)
    (hr : (∀ x ∈ G.others i, IsGreatest (G.bestResponse i x) (r x)) ∨
      ∀ x ∈ G.others i, IsLeast (G.bestResponse i x) (r x)) :
    (∀ x ∈ G.others i, r x ∈ G.strategies i) ∧
      ∀ x ∈ G.others i, ∀ z ∈ G.others i, (∀ j, j ≠ i → x j ≤ z j) → r x ≤ r z := by
  rcases hr with hr | hr
  · exact ⟨fun x hx => Game.feasible_subset G i x (hr x hx).1.1, fun x hx z hz hxz =>
      (lemma_4_2_2_g_feasible hG.cross hxz).1 (hr x hx) (hr z hz)⟩
  · exact ⟨fun x hx => Game.feasible_subset G i x (hr x hx).1.1, fun x hx z hz hxz =>
      (lemma_4_2_2_g_feasible hG.cross hxz).2 (hr x hx) (hr z hz)⟩

omit [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- **Lemma 4.2.2(g)** (Topkis, p. 180). The greatest (least) best response is an increasing
function from `S₋ᵢ` into `Sᵢ`. The function exists by part (c). -/
theorem lemma_4_2_2_g {G : Game ι X} (hG : G.IsSupermodular) (i : ι) (r : (∀ i, X i) → X i)
    (hr : (∀ x ∈ G.others i, IsGreatest (G.bestResponse i x) (r x)) ∨
      ∀ x ∈ G.others i, IsLeast (G.bestResponse i x) (r x)) :
    (∀ x ∈ G.others i, r x ∈ G.strategies i) ∧
      ∀ x ∈ G.others i, ∀ z ∈ G.others i, (∀ j, j ≠ i → x j ≤ z j) → r x ≤ r z :=
  lemma_4_2_2_g_quasi hG.isQuasisupermodular i r hr

omit [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- **Lemma 4.2.2(h)** (Topkis, p. 180). The greatest (least) best joint response is an increasing
function from `S` into `S`. The function exists by part (d). -/
theorem lemma_4_2_2_h [Fintype ι] {G : Game ι X} (hG : G.IsSupermodular)
    (r : (∀ i, X i) → ∀ i, X i)
    (hr : (∀ x ∈ G.S, IsGreatest (G.bestJointResponse x) (r x)) ∨
      ∀ x ∈ G.S, IsLeast (G.bestJointResponse x) (r x)) :
    Set.MapsTo r G.S G.S ∧ MonotoneOn r G.S := by
  rcases hr with hr | hr
  · exact ⟨fun x hx => (hr x hx).1.1.1, (theorem_2_4_3_greatest (lemma_4_2_2_f hG) hr).2⟩
  · exact ⟨fun x hx => (hr x hx).1.1.1, (theorem_2_4_3_least (lemma_4_2_2_f hG) hr).2⟩

/-- If `S` is a product, the product of the sets of best responses is contained in `S`. -/
theorem productResponse_subset {ι : Type*} [DecidableEq ι] {X : ι → Type*} {G : Game ι X}
    (hP : G.IsProduct) (x : ∀ i, X i) : (Set.univ.pi fun i => G.bestResponse i x) ⊆ G.S := by
  intro y hy
  rw [hP]
  exact fun i _ => Game.feasible_subset G i x (hy i trivial).1

omit [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- **Lemma 4.2.2(h)** for quasisupermodular games with an arbitrary set of players, where `S` is a
product (Topkis, p. 184). -/
theorem lemma_4_2_2_h_quasi {G : Game ι X} (hG : G.IsQuasisupermodular) (hP : G.IsProduct)
    (r : (∀ i, X i) → ∀ i, X i)
    (hr : (∀ x ∈ G.S, IsGreatest (Set.univ.pi fun i => G.bestResponse i x) (r x)) ∨
      ∀ x ∈ G.S, IsLeast (Set.univ.pi fun i => G.bestResponse i x) (r x)) :
    Set.MapsTo r G.S G.S ∧ MonotoneOn r G.S := by
  rcases hr with hr | hr
  · exact ⟨fun x hx => productResponse_subset hP x (hr x hx).1,
      (theorem_2_4_3_greatest (lemma_4_2_2_f_quasi hG) hr).2⟩
  · exact ⟨fun x hx => productResponse_subset hP x (hr x hx).1,
      (theorem_2_4_3_least (lemma_4_2_2_f_quasi hG) hr).2⟩

/-- **Lemma 4.2.2**, all parts, in the book's setting: finitely many players and strategies in
`ℝ^{mᵢ}` (Topkis, p. 180). That the numbers `mᵢ` are finite is not needed, and that `S` is nonempty
is not needed because the statements are for `x` in `S` or `x₋ᵢ` in `S₋ᵢ`. -/
theorem lemma_4_2_2 {ι : Type*} [DecidableEq ι] [Fintype ι] {κ : ι → Type*}
    {G : Game ι fun i => κ i → ℝ} (hG : G.IsSupermodular) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    (∀ i, ∀ x ∈ G.others i, (G.bestResponse i x).Nonempty ∧ IsCompact (G.bestResponse i x) ∧
      IsSublattice (G.bestResponse i x)) ∧
    (∀ x ∈ G.S, (G.bestJointResponse x).Nonempty ∧ IsCompact (G.bestJointResponse x) ∧
      IsSublattice (G.bestJointResponse x)) ∧
    (∀ i, ∀ x ∈ G.others i, (∃ g, IsGreatest (G.bestResponse i x) g) ∧
      ∃ l, IsLeast (G.bestResponse i x) l) ∧
    (∀ x ∈ G.S, (∃ g, IsGreatest (G.bestJointResponse x) g) ∧
      ∃ l, IsLeast (G.bestJointResponse x) l) ∧
    (∀ i, ∀ x ∈ G.others i, ∀ z ∈ G.others i, (∀ j, j ≠ i → x j ≤ z j) →
      InducedLE (G.bestResponse i x) (G.bestResponse i z)) ∧
    IncreasingCorrOn G.bestJointResponse G.S ∧
    (∀ i, ∀ r : (∀ i, κ i → ℝ) → κ i → ℝ,
      ((∀ x ∈ G.others i, IsGreatest (G.bestResponse i x) (r x)) ∨
        ∀ x ∈ G.others i, IsLeast (G.bestResponse i x) (r x)) →
      (∀ x ∈ G.others i, r x ∈ G.strategies i) ∧
        ∀ x ∈ G.others i, ∀ z ∈ G.others i, (∀ j, j ≠ i → x j ≤ z j) → r x ≤ r z) ∧
    ∀ r : (∀ i, κ i → ℝ) → ∀ i, κ i → ℝ,
      ((∀ x ∈ G.S, IsGreatest (G.bestJointResponse x) (r x)) ∨
        ∀ x ∈ G.S, IsLeast (G.bestJointResponse x) (r x)) →
      Set.MapsTo r G.S G.S ∧ MonotoneOn r G.S :=
  ⟨fun i x hx => lemma_4_2_2_a hG hc hx (husc i x hx),
    fun x hx => lemma_4_2_2_b hG hc hx fun i => husc i x (Game.mem_others hx i),
    fun i x hx => lemma_4_2_2_c hG hc hx (husc i x hx),
    fun x hx => lemma_4_2_2_d hG hc hx fun i => husc i x (Game.mem_others hx i),
    lemma_4_2_2_e hG, lemma_4_2_2_f hG, lemma_4_2_2_g hG, lemma_4_2_2_h hG⟩

/-- **Lemma 4.2.2(a)-(d)** when `S` is finite: no topology on the strategy spaces and no
semicontinuity are needed. The other parts never need them. -/
theorem lemma_4_2_2_finite {ι : Type*} [DecidableEq ι] [Fintype ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {G : Game ι X} (hG : G.IsSupermodular) (hfin : G.S.Finite) :
    (∀ i, ∀ x ∈ G.others i, (G.bestResponse i x).Nonempty ∧ IsSublattice (G.bestResponse i x) ∧
      (∃ g, IsGreatest (G.bestResponse i x) g) ∧ ∃ l, IsLeast (G.bestResponse i x) l) ∧
    ∀ x ∈ G.S, (G.bestJointResponse x).Nonempty ∧ IsSublattice (G.bestJointResponse x) ∧
      (∃ g, IsGreatest (G.bestJointResponse x) g) ∧ ∃ l, IsLeast (G.bestJointResponse x) l := by
  let _ : ∀ i, TopologicalSpace (X i) := fun _ => ⊥
  have _ : ∀ i, DiscreteTopology (X i) := fun _ => ⟨rfl⟩
  have _ : ∀ i, OrderClosedTopology (X i) := fun _ => ⟨isClosed_discrete _⟩
  have husc : ∀ i, ∀ x : ∀ i, X i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x) :=
    fun i x => (continuous_of_discreteTopology.continuousOn).upperSemicontinuousOn
  refine ⟨fun i x hx => ?_, fun x hx => ?_⟩
  · have h1 := lemma_4_2_2_a hG hfin.isCompact hx (husc i x)
    exact ⟨h1.1, h1.2.2, lemma_4_2_2_c hG hfin.isCompact hx (husc i x)⟩
  · have h1 := lemma_4_2_2_b hG hfin.isCompact hx fun i => husc i x
    exact ⟨h1.1, h1.2.2, lemma_4_2_2_d hG hfin.isCompact hx fun i => husc i x⟩

end Topkis.SupermodularGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Existence of equilibrium points: Theorem 4.2.1

Topkis, *Supermodularity and Complementarity*, pp. 181-182 and 184.

The equilibrium points of a supermodular game form a nonempty complete lattice (`theorem_4_2_1`;
`theorem_4_2_1_euclidean` for strategies in `ℝ^{mᵢ}`), also under conditions at feasible points only
(`theorem_4_2_1_feasible`), for finite `S` without topology (`theorem_4_2_1_finite`), and for
quasisupermodular games with an arbitrary set of players when `S` is a product
(`theorem_4_2_1_quasi`).

The module starts with a comparison of the fixed points of two increasing correspondences with
different domains (`fixedPoint_above`, `fixedPoint_below`). The book uses Theorem 2.5.2 for
parameterized games, but that theorem has one domain for all parameters, while the sets `S^t` vary.

The last part has the case of one player and the claim that the set of equilibrium points is compact
if the payoffs are continuous and `Sᵢ(x₋ᵢ)` is lower semicontinuous.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-! ### Fixed points on two domains -/

/-- If `S` has an element above `a`, and the values of `Y` at the points of `S` above `a` are closed
under join with `a`, then `Y` has a fixed point above `a`. The point `a` need not be in `S`. -/
theorem fixedPoint_above {α : Type*} [Lattice α] {S : Set α} {Y : α → Set α}
    (hS : IsSubcomplete S) (hY : IncreasingCorrOn Y S) (hYS : ∀ x ∈ S, Y x ⊆ S)
    (hYne : ∀ x ∈ S, (Y x).Nonempty) (hYc : ∀ x ∈ S, IsSubcomplete (Y x)) {a : α}
    (hne : (S ∩ Set.Ici a).Nonempty) (ha : ∀ x ∈ S, a ≤ x → ∀ y ∈ Y x, a ⊔ y ∈ Y x) :
    ∃ b, a ≤ b ∧ b ∈ S ∧ b ∈ Y b := by
  have h := theorem_2_5_1_a_greatest_on (S := S ∩ Set.Ici a) (Y := fun x => Y x ∩ Set.Ici a)
    (claim_2_5_inter_Ici hS a) hne
    (fun x hx z hz hxz => induced_inter (hY hx.1 hz.1 hxz)
      (claim_2_4_Ici_increasing (Set.mem_univ a) (Set.mem_univ a) le_rfl))
    (fun x hx y hy => ⟨hYS x hx.1 hy.1, hy.2⟩)
    (fun x hx => (hYne x hx.1).elim fun y hy => ⟨a ⊔ y, ha x hx.1 hx.2 y hy, le_sup_left⟩)
    (fun x hx => claim_2_5_inter_Ici (hYc x hx.1) a)
  obtain ⟨b, -, hb, -⟩ := h
  exact ⟨b, hb.1.2, hb.1.1, hb.2.1⟩

/-- The dual of `fixedPoint_above`. -/
theorem fixedPoint_below {α : Type*} [Lattice α] {S : Set α} {Y : α → Set α}
    (hS : IsSubcomplete S) (hY : IncreasingCorrOn Y S) (hYS : ∀ x ∈ S, Y x ⊆ S)
    (hYne : ∀ x ∈ S, (Y x).Nonempty) (hYc : ∀ x ∈ S, IsSubcomplete (Y x)) {a : α}
    (hne : (S ∩ Set.Iic a).Nonempty) (ha : ∀ x ∈ S, x ≤ a → ∀ y ∈ Y x, y ⊓ a ∈ Y x) :
    ∃ b, b ≤ a ∧ b ∈ S ∧ b ∈ Y b := by
  have h := theorem_2_5_1_a_least_on (S := S ∩ Set.Iic a) (Y := fun x => Y x ∩ Set.Iic a)
    (claim_2_5_inter_Iic hS a) hne
    (fun x hx z hz hxz => induced_inter (hY hx.1 hz.1 hxz)
      (claim_2_4_Iic_increasing (Set.mem_univ a) (Set.mem_univ a) le_rfl))
    (fun x hx y hy => ⟨hYS x hx.1 hy.1, hy.2⟩)
    (fun x hx => (hYne x hx.1).elim fun y hy => ⟨y ⊓ a, ha x hx.1 hx.2 y hy, inf_le_right⟩)
    (fun x hx => claim_2_5_inter_Iic (hYc x hx.1) a)
  obtain ⟨b, -, hb, -⟩ := h
  exact ⟨b, hb.1.2, hb.1.1, hb.2.1⟩

/-- **Theorem 2.5.2(a), (b)** (Topkis, p. 41) with a domain `S t` that varies with the parameter.
Let `S t` be nonempty, subcomplete and increasing in `t`, and let `Y t x` be a nonempty subcomplete
subset of `S t` that is increasing in `(x, t)` for `x` in `S t`. Then the fixed points for each `t`
form a nonempty complete lattice, and for `s ≤ t` each fixed point for `s` is below some fixed point
for `t` and each fixed point for `t` is above some fixed point for `s`. -/
theorem fixedPoint_family {α τ : Type*} [Lattice α] [Preorder τ] {S : τ → Set α}
    {Y : τ → α → Set α} (hS : ∀ t, IsSubcomplete (S t)) (hne : ∀ t, (S t).Nonempty)
    (hST : ∀ ⦃s t⦄, s ≤ t → InducedLE (S s) (S t)) (hYS : ∀ t, ∀ x ∈ S t, Y t x ⊆ S t)
    (hYne : ∀ t, ∀ x ∈ S t, (Y t x).Nonempty) (hYc : ∀ t, ∀ x ∈ S t, IsSubcomplete (Y t x))
    (hY : ∀ ⦃s t⦄, s ≤ t → ∀ x ∈ S s, ∀ z ∈ S t, x ≤ z → InducedLE (Y s x) (Y t z)) :
    (∀ t, {x | x ∈ S t ∧ x ∈ Y t x}.Nonempty ∧ IsCompleteLatticeOn {x | x ∈ S t ∧ x ∈ Y t x}) ∧
      ∀ ⦃s t⦄, s ≤ t →
        WeakInducedLE {x | x ∈ S s ∧ x ∈ Y s x} {x | x ∈ S t ∧ x ∈ Y t x} := by
  have hY' : ∀ t, IncreasingCorrOn (Y t) (S t) := fun t x hx z hz hxz => hY le_rfl x hx z hz hxz
  refine ⟨fun t => theorem_2_5_1_b_on (hS t) (hne t) (hY' t) (hYS t) (hYne t) (hYc t), ?_⟩
  refine fun s t hst => ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨b, hab, hb, hb'⟩ := fixedPoint_above (hS t) (hY' t) (hYS t) (hYne t) (hYc t) (a := a)
      ((hne t).elim fun z hz => ⟨a ⊔ z, (hST hst ha.1 hz).2, le_sup_left⟩)
      fun x hx hax y hy => (hY hst a ha.1 x hx hax ha.2 hy).2
    exact ⟨b, ⟨hb, hb'⟩, hab⟩
  · obtain ⟨b, hab, hb, hb'⟩ := fixedPoint_below (hS s) (hY' s) (hYS s) (hYne s) (hYc s) (a := a)
      ((hne s).elim fun z hz => ⟨z ⊓ a, (hST hst hz ha.1).1, inf_le_right⟩)
      fun x hx hax y hy => (hY hst x hx a ha.1 hax hy ha.2).1
    exact ⟨b, ⟨hb, hb'⟩, hab⟩

/-- Greatest elements, and least elements, of sets in the weak order are ordered. -/
theorem weakInducedLE_extremes {α : Type*} [Preorder α] {E F : Set α} (h : WeakInducedLE E F)
    {a b : α} : (IsGreatest E a → IsGreatest F b → a ≤ b) ∧
      (IsLeast E a → IsLeast F b → a ≤ b) := by
  refine ⟨fun ha hb => ?_, fun ha hb => ?_⟩
  · obtain ⟨c, hc, hac⟩ := h.1 a ha.1
    exact hac.trans (hb.2 hc)
  · obtain ⟨c, hc, hcb⟩ := h.2 b hb.1
    exact (ha.2 hc).trans hcb

/-! ### Families of games -/

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, Lattice (X i)]
  [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)]

/-- Theorem 4.2.1 and the core of Theorem 4.2.2: a family of games with conditions at feasible
points only. For `s ≤ t` the equilibrium points of game `s` are below those of game `t` in the weak
order. -/
theorem equilibria_family [Finite ι] {τ : Type*} [Preorder τ] {G : τ → Game ι X}
    (hG : ∀ ⦃s t⦄, s ≤ t → (G s).IsCrossSupermodular (G t)) (hne : ∀ t, (G t).S.Nonempty)
    (hc : ∀ t, IsCompact (G t).S)
    (husc : ∀ t i, ∀ x ∈ (G t).others i, UpperSemicontinuousOn
      (fun y => (G t).f i (Function.update x i y)) ((G t).feasible i x)) :
    (∀ t, {x | (G t).IsEquilibrium x}.Nonempty ∧
        IsCompleteLatticeOn {x | (G t).IsEquilibrium x}) ∧
      ∀ ⦃s t⦄, s ≤ t →
        WeakInducedLE {x | (G s).IsEquilibrium x} {x | (G t).IsEquilibrium x} := by
  cases nonempty_fintype ι
  simp only [lemma_4_2_1]
  have hb := fun t x (hx : x ∈ (G t).S) => lemma_4_2_2_b_feasible (hG (le_refl t)) (hc t) hx
    fun i => husc t i x (Game.mem_others hx i)
  exact fixedPoint_family (S := fun t => (G t).S) (Y := fun t => (G t).bestJointResponse)
    (fun t => topology_isSubcomplete_of_isCompact
      (inducedLE_self_iff.1 (hG (le_refl t)).inducedLE) (hc t)) hne
    (fun s t hst => (hG hst).inducedLE) (fun t x _ y hy => hy.1.1) (fun t x hx => (hb t x hx).1)
    (fun t x hx => (hb t x hx).2.2.2) fun s t hst x _ z _ hxz =>
      lemma_4_2_2_f_feasible (hG hst) hxz

/-- The ordinal form of `equilibria_family`: quasisupermodular conditions, an arbitrary set of
players, and feasible sets that are products. -/
theorem equilibria_family_quasi {τ : Type*} [Preorder τ] {G : τ → Game ι X}
    (hG : ∀ ⦃s t⦄, s ≤ t → (G s).IsCrossQuasisupermodular (G t)) (hP : ∀ t, (G t).IsProduct)
    (hne : ∀ t, (G t).S.Nonempty) (hc : ∀ t, IsCompact (G t).S)
    (husc : ∀ t i, ∀ x ∈ (G t).others i, UpperSemicontinuousOn
      (fun y => (G t).f i (Function.update x i y)) ((G t).feasible i x)) :
    (∀ t, {x | (G t).IsEquilibrium x}.Nonempty ∧
        IsCompleteLatticeOn {x | (G t).IsEquilibrium x}) ∧
      ∀ ⦃s t⦄, s ≤ t →
        WeakInducedLE {x | (G s).IsEquilibrium x} {x | (G t).IsEquilibrium x} := by
  simp only [lemma_4_2_1_product]
  have hb := fun t x (hx : x ∈ (G t).S) => lemma_4_2_2_b_product (hG (le_refl t)) (hc t) hx
    fun i => husc t i x (Game.mem_others hx i)
  exact fixedPoint_family (S := fun t => (G t).S)
    (Y := fun t x => Set.univ.pi fun i => (G t).bestResponse i x)
    (fun t => topology_isSubcomplete_of_isCompact
      (inducedLE_self_iff.1 (hG (le_refl t)).inducedLE) (hc t)) hne
    (fun s t hst => (hG hst).inducedLE) (fun t x _ => productResponse_subset (hP t) x)
    (fun t x hx => (hb t x hx).1)
    (fun t x hx => (hb t x hx).2.2.2) fun s t hst x _ z _ hxz =>
      lemma_4_2_2_f_product (hG hst) hxz

/-! ### Theorem 4.2.1 -/

/-- **Theorem 4.2.1** with conditions at feasible joint strategies only. -/
theorem theorem_4_2_1_feasible [Finite ι] {G : Game ι X} (hG : G.IsCrossSupermodular G)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    {x | G.IsEquilibrium x}.Nonempty ∧ IsCompleteLatticeOn {x | G.IsEquilibrium x} ∧
      (∃ g, IsGreatest {x | G.IsEquilibrium x} g) ∧ ∃ l, IsLeast {x | G.IsEquilibrium x} l := by
  have h := (equilibria_family (τ := Unit) (G := fun _ => G) (fun _ _ _ => hG) (fun _ => hne)
    (fun _ => hc) (fun _ => husc)).1 ()
  exact ⟨h.1, h.2, h.2.exists_isGreatest h.1, h.2.exists_isLeast h.1⟩

/-- **Theorem 4.2.1** (Topkis, p. 181). In a supermodular game with `S` nonempty and compact and
each payoff function upper semicontinuous in the own strategy, the set of equilibrium points is a
nonempty complete lattice, and a greatest and a least equilibrium point exist. The strategy spaces
are lattices with a topology for which the order is closed. -/
theorem theorem_4_2_1 [Finite ι] {G : Game ι X} (hG : G.IsSupermodular)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    {x | G.IsEquilibrium x}.Nonempty ∧ IsCompleteLatticeOn {x | G.IsEquilibrium x} ∧
      (∃ g, IsGreatest {x | G.IsEquilibrium x} g) ∧ ∃ l, IsLeast {x | G.IsEquilibrium x} l :=
  theorem_4_2_1_feasible hG.cross hne hc husc

/-- **Theorem 4.2.1** for quasisupermodular games with an arbitrary set of players, where `S` is a
product (Topkis, p. 184; Milgrom and Roberts 1990, Milgrom and Shannon 1994). -/
theorem theorem_4_2_1_quasi {G : Game ι X} (hG : G.IsQuasisupermodular) (hP : G.IsProduct)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    {x | G.IsEquilibrium x}.Nonempty ∧ IsCompleteLatticeOn {x | G.IsEquilibrium x} ∧
      (∃ g, IsGreatest {x | G.IsEquilibrium x} g) ∧ ∃ l, IsLeast {x | G.IsEquilibrium x} l := by
  have h := (equilibria_family_quasi (τ := Unit) (G := fun _ => G) (fun _ _ _ => hG.cross)
    (fun _ => hP) (fun _ => hne) (fun _ => hc) (fun _ => husc)).1 ()
  exact ⟨h.1, h.2, h.2.exists_isGreatest h.1, h.2.exists_isLeast h.1⟩

/-- **Theorem 4.2.1** in the book's setting: strategies in `ℝ^{mᵢ}` (Topkis, p. 181). -/
theorem theorem_4_2_1_euclidean {ι : Type*} [DecidableEq ι] [Finite ι] {κ : ι → Type*}
    {G : Game ι fun i => κ i → ℝ} (hG : G.IsSupermodular) (hne : G.S.Nonempty)
    (hc : IsCompact G.S) (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    {x | G.IsEquilibrium x}.Nonempty ∧ IsCompleteLatticeOn {x | G.IsEquilibrium x} ∧
      (∃ g, IsGreatest {x | G.IsEquilibrium x} g) ∧ ∃ l, IsLeast {x | G.IsEquilibrium x} l :=
  theorem_4_2_1 hG hne hc husc

/-- **Theorem 4.2.1** for a finite set `S`, without topology or semicontinuity. -/
theorem theorem_4_2_1_finite {ι : Type*} [DecidableEq ι] [Finite ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {G : Game ι X} (hG : G.IsSupermodular) (hne : G.S.Nonempty)
    (hfin : G.S.Finite) :
    {x | G.IsEquilibrium x}.Nonempty ∧ IsCompleteLatticeOn {x | G.IsEquilibrium x} ∧
      (∃ g, IsGreatest {x | G.IsEquilibrium x} g) ∧ ∃ l, IsLeast {x | G.IsEquilibrium x} l := by
  let _ : ∀ i, TopologicalSpace (X i) := fun _ => ⊥
  have _ : ∀ i, DiscreteTopology (X i) := fun _ => ⟨rfl⟩
  have _ : ∀ i, OrderClosedTopology (X i) := fun _ => ⟨isClosed_discrete _⟩
  exact theorem_4_2_1 hG hne hfin.isCompact fun i x _ =>
    (continuous_of_discreteTopology.continuousOn).upperSemicontinuousOn

/-! ### One player -/

omit [∀ i, Lattice (X i)] [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- With one player the equilibrium points are the maxima of `f₁` on `S` (Topkis, p. 182). -/
theorem claim_4_2_one_player [Unique ι] (G : Game ι X) :
    {x | G.IsEquilibrium x} = argmaxOn (G.f default) G.S := by
  have hu : ∀ x y : ∀ i, X i, Function.update x default (y default) = y := fun x y => by
    funext j
    obtain rfl := Unique.eq_default j
    simp
  ext x
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun y hy => ?_⟩
    have := h default (y default) (by simpa [Game.feasible, hu] using hy)
    rwa [hu] at this
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun i y hy => ?_⟩
    obtain rfl := Unique.eq_default i
    exact h _ hy

/-- With one player and the hypotheses of Theorem 4.2.1 the set of equilibrium points is a compact
sublattice (Topkis, p. 182). -/
theorem claim_4_2_one_player_compact_sublattice [Unique ι] {G : Game ι X}
    (hG : G.IsSupermodular) (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    {x | G.IsEquilibrium x}.Nonempty ∧ IsCompact {x | G.IsEquilibrium x} ∧
      IsSublattice {x | G.IsEquilibrium x} := by
  obtain ⟨x, hx⟩ := hne
  have hu : ∀ x y : ∀ i, X i, Function.update x default (y default) = y := fun x y => by
    funext j
    obtain rfl := Unique.eq_default j
    simp
  have h1 : {x | G.IsEquilibrium x} = G.bestJointResponse x := by
    rw [claim_4_2_one_player]
    have h2 : G.responses x = G.S := by
      refine (Game.responses_subset G x).antisymm fun y hy => ⟨hy, fun i => ?_⟩
      obtain rfl := Unique.eq_default i
      simpa [Game.feasible, hu] using hy
    have h3 : (fun y => G.jointPayoff y x) = G.f default := by
      funext y
      simp [Game.jointPayoff, hu]
    rw [Game.bestJointResponse, h2, h3]
  rw [h1]
  exact lemma_4_2_2_b hG hc hx fun i => husc i x (Game.mem_others hx i)

/-! ### Compactness of the set of equilibrium points -/

/-- A correspondence `Z` on a set `D` is **lower semicontinuous** (Topkis, p. 188) if for each
sequence `u k` in `D` with limit `x` in `D` and each `z` in `Z x` there are `w k` in `Z (u k)` with
limit `z`. -/
def IsLscCorrOn {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] (Z : α → Set β)
    (D : Set α) : Prop :=
  ∀ u : ℕ → α, (∀ k, u k ∈ D) → ∀ x ∈ D, Filter.Tendsto u Filter.atTop (nhds x) →
    ∀ z ∈ Z x, ∃ w : ℕ → β, (∀ k, w k ∈ Z (u k)) ∧ Filter.Tendsto w Filter.atTop (nhds z)

/-- The set of equilibrium points is compact if `S` is compact, the payoff functions are continuous
on `S` and each correspondence `Sᵢ(x₋ᵢ)` is lower semicontinuous on `S₋ᵢ`; the game need not be
supermodular (Topkis, p. 182). -/
theorem claim_4_2_equilibria_compact {ι : Type*} [DecidableEq ι] [Countable ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)] [∀ i, FirstCountableTopology (X i)]
    {G : Game ι X} (hc : IsCompact G.S) (hlsc : ∀ i, IsLscCorrOn (G.feasible i) (G.others i))
    (hf : ∀ i, ContinuousOn (G.f i) G.S) : IsCompact {x | G.IsEquilibrium x} := by
  refine hc.of_isClosed_subset (IsSeqClosed.isClosed fun u x hu hux => ?_) fun x hx => hx.1
  have hx : x ∈ G.S := hc.isClosed.isSeqClosed (fun k => (hu k).1) hux
  refine ⟨hx, fun i y hy => ?_⟩
  obtain ⟨w, hw, hwy⟩ := hlsc i u (fun k => Game.mem_others (hu k).1 i) x (Game.mem_others hx i)
    hux y hy
  have h1 : Filter.Tendsto (fun k => Function.update (u k) i (w k)) Filter.atTop
      (nhds (Function.update x i y)) := hux.update i hwy
  have h2 : Filter.Tendsto (fun k => G.f i (Function.update (u k) i (w k))) Filter.atTop
      (nhds (G.f i (Function.update x i y))) :=
    (hf i _ hy).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, Filter.Eventually.of_forall hw⟩)
  have h3 : Filter.Tendsto (fun k => G.f i (u k)) Filter.atTop (nhds (G.f i x)) :=
    (hf i _ hx).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hux, Filter.Eventually.of_forall fun k => (hu k).1⟩)
  exact le_of_tendsto_of_tendsto' h2 h3 fun k => (hu k).2 i _ (hw k)

/-- If `S` is a product, then each correspondence `Sᵢ(x₋ᵢ) = Sᵢ` is lower semicontinuous
(Topkis, p. 188). -/
theorem claim_4_2_product_lsc {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {G : Game ι X} (hP : G.IsProduct) (i : ι) :
    IsLscCorrOn (G.feasible i) (G.others i) := by
  intro u hu x hx _ z hz
  refine ⟨fun _ => z, fun k => ?_, tendsto_const_nhds⟩
  rw [hP.feasible_eq (hu k)]
  rwa [hP.feasible_eq hx] at hz

end Topkis.SupermodularGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Examples 4.2.1-4.2.3

Topkis, *Supermodularity and Complementarity*, pp. 182-183: supermodular games in which the set of
equilibrium points is not closed (Example 4.2.1), is not a sublattice (Example 4.2.2), and in which
there is no strong equilibrium point (Example 4.2.3). In each game `mᵢ = 1`.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

/-! ### Example 4.2.1 -/

/-- The game of Example 4.2.1: `S` is the union of the diagonal of `[0, 1)²` and `[1, 2]²`, and each
player maximizes the own strategy. -/
abbrev game421 : Game (Fin 2) fun _ => ℝ where
  S := {x | (x 0 = x 1 ∧ 0 ≤ x 1 ∧ x 1 < 1) ∨ ((1 ≤ x 0 ∧ x 0 ≤ 2) ∧ 1 ≤ x 1 ∧ x 1 ≤ 2)}
  f i x := x i

/-- The game of Example 4.2.1 is supermodular. -/
theorem example_4_2_1_supermodular : game421.IsSupermodular := by
  refine ⟨⟨?_, ?_⟩, fun i x _ a _ b _ => ?_, fun i a _ b _ _ x _ z _ _ => by simp⟩
  · rintro p (⟨h1, h2, h3⟩ | ⟨h1, h2⟩) q (⟨k1, k2, k3⟩ | ⟨k1, k2⟩)
    · exact Or.inl ⟨by simp [h1, k1], le_sup_of_le_left h2, sup_lt_iff.2 ⟨h3, k3⟩⟩
    · have : p ⊔ q = q := sup_eq_right.2 (Fin.forall_fin_two.2 ⟨by linarith, by linarith⟩)
      rw [this]; exact Or.inr ⟨k1, k2⟩
    · have : p ⊔ q = p := sup_eq_left.2 (Fin.forall_fin_two.2 ⟨by linarith, by linarith⟩)
      rw [this]; exact Or.inr ⟨h1, h2⟩
    · exact Or.inr ⟨⟨le_sup_of_le_left h1.1, sup_le h1.2 k1.2⟩,
        le_sup_of_le_left h2.1, sup_le h2.2 k2.2⟩
  · rintro p (⟨h1, h2, h3⟩ | ⟨h1, h2⟩) q (⟨k1, k2, k3⟩ | ⟨k1, k2⟩)
    · exact Or.inl ⟨by simp [h1, k1], le_inf h2 k2, inf_lt_of_left_lt h3⟩
    · have : p ⊓ q = p := inf_eq_left.2 (Fin.forall_fin_two.2 ⟨by linarith, by linarith⟩)
      rw [this]; exact Or.inl ⟨h1, h2, h3⟩
    · have : p ⊓ q = q := inf_eq_right.2 (Fin.forall_fin_two.2 ⟨by linarith, by linarith⟩)
      rw [this]; exact Or.inl ⟨k1, k2, k3⟩
    · exact Or.inr ⟨⟨le_inf h1.1 k1.1, inf_le_of_left_le h1.2⟩,
        le_inf h2.1 k2.1, inf_le_of_left_le h2.2⟩
  · simp only [Function.update_self]
    exact (max_add_min a b).ge

/-- The other hypotheses of Theorem 4.2.1 hold in Example 4.2.1. -/
theorem example_4_2_1_regular : game421.S.Nonempty ∧ IsCompact game421.S ∧
    ∀ i, ∀ x ∈ game421.others i,
      UpperSemicontinuousOn (fun y => game421.f i (Function.update x i y))
        (game421.feasible i x) := by
  refine ⟨⟨fun _ => 0, Or.inl ⟨rfl, le_rfl, one_pos⟩⟩, ?_, fun i x _ => ?_⟩
  · have hS : game421.S = {x : Fin 2 → ℝ | x 0 = x 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1} ∪
        {x : Fin 2 → ℝ | (1 ≤ x 0 ∧ x 0 ≤ 2) ∧ 1 ≤ x 1 ∧ x 1 ≤ 2} := by
      ext x
      constructor
      · rintro (⟨h1, h2, h3⟩ | h)
        · exact Or.inl ⟨h1, h2, h3.le⟩
        · exact Or.inr h
      · rintro (⟨h1, h2, h3⟩ | h)
        · rcases h3.lt_or_eq with h3 | h3
          · exact Or.inl ⟨h1, h2, h3⟩
          · exact Or.inr ⟨by constructor <;> linarith, by constructor <;> linarith⟩
        · exact Or.inr h
    have c0 : Continuous fun x : Fin 2 → ℝ => x 0 := continuous_apply 0
    have c1 : Continuous fun x : Fin 2 → ℝ => x 1 := continuous_apply 1
    refine (isCompact_Icc (a := (fun _ => 0 : Fin 2 → ℝ)) (b := fun _ => 2)).of_isClosed_subset
      ?_ ?_
    · rw [hS]
      refine IsClosed.union ?_ ?_
      · exact (isClosed_eq c0 c1).inter
          ((isClosed_le continuous_const c1).inter (isClosed_le c1 continuous_const))
      · exact ((isClosed_le continuous_const c0).inter (isClosed_le c0 continuous_const)).inter
          ((isClosed_le continuous_const c1).inter (isClosed_le c1 continuous_const))
    · rintro x (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
      · exact ⟨Fin.forall_fin_two.2 ⟨by linarith, by linarith⟩,
          Fin.forall_fin_two.2 ⟨by linarith, by linarith⟩⟩
      · exact ⟨Fin.forall_fin_two.2 ⟨by linarith, by linarith⟩,
          Fin.forall_fin_two.2 ⟨by linarith, by linarith⟩⟩
  · simp only [Function.update_self]
    exact continuous_id.continuousOn.upperSemicontinuousOn

/-- The equilibrium points of Example 4.2.1 are the points `(z, z)` with `z` in `[0, 1) ∪ {2}`. -/
theorem example_4_2_1_equilibria :
    {x | game421.IsEquilibrium x} = (fun z : ℝ => (fun _ => z : Fin 2 → ℝ)) ''
      (Set.Ico 0 1 ∪ {2}) := by
  ext x
  constructor
  · rintro ⟨hx | ⟨h1, h2⟩, h⟩
    · refine ⟨x 1, Or.inl hx.2, ?_⟩
      funext i
      fin_cases i
      · exact hx.1.symm
      · rfl
    · have h3 := h 0 2 (Or.inr (by simpa using h2))
      have h4 := h 1 2 (Or.inr (by simpa using h1))
      simp only [Function.update_self] at h3 h4
      refine ⟨2, Or.inr rfl, ?_⟩
      funext i
      fin_cases i
      · exact le_antisymm h3 h1.2
      · exact le_antisymm h4 h2.2
  · rintro ⟨z, hz | hz, rfl⟩
    · refine ⟨Or.inl ⟨rfl, hz.1, hz.2⟩, Fin.forall_fin_two.2 ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
      · rcases hy with ⟨h1, -⟩ | ⟨-, h2, -⟩
        · simpa using h1.le
        · exact absurd hz.2 (not_lt.2 (by simpa using h2))
      · rcases hy with ⟨h1, -⟩ | ⟨⟨h2, -⟩, -⟩
        · simpa using h1.ge
        · exact absurd hz.2 (not_lt.2 (by simpa using h2))
    · obtain rfl : z = 2 := hz
      refine ⟨Or.inr (by norm_num), Fin.forall_fin_two.2 ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
      · rcases hy with ⟨h1, -, h2⟩ | ⟨⟨-, h2⟩, -⟩
        · norm_num at h2
        · simpa using h2
      · rcases hy with ⟨h1, -, h2⟩ | ⟨-, -, h2⟩
        · simp only [Function.update_self] at h2 ⊢
          linarith
        · simpa using h2

/-- **Example 4.2.1** (Topkis, p. 182). The hypotheses of Theorem 4.2.1 hold and the set of
equilibrium points is `{(z, z) : z ∈ [0, 1) ∪ {2}}`. This set is not closed. It is a complete
lattice and a sublattice of `ℝ²`, but it is not subcomplete. -/
theorem example_4_2_1 :
    game421.IsSupermodular ∧ game421.S.Nonempty ∧ IsCompact game421.S ∧
    (∀ i, ∀ x ∈ game421.others i,
      UpperSemicontinuousOn (fun y => game421.f i (Function.update x i y))
        (game421.feasible i x)) ∧
    {x | game421.IsEquilibrium x} = (fun z : ℝ => (fun _ => z : Fin 2 → ℝ)) ''
      (Set.Ico 0 1 ∪ {2}) ∧
    ¬ IsClosed {x | game421.IsEquilibrium x} ∧
    IsCompleteLatticeOn {x | game421.IsEquilibrium x} ∧
    IsSublattice {x | game421.IsEquilibrium x} ∧ ¬ IsSubcomplete {x | game421.IsEquilibrium x} := by
  obtain ⟨h1, h2, h3⟩ := example_4_2_1_regular
  have hcl : ¬ IsClosed {x | game421.IsEquilibrium x} := by
    intro h
    have hc : Continuous fun z : ℝ => (fun _ => z : Fin 2 → ℝ) :=
      continuous_pi fun _ => continuous_id
    have h4 := h.preimage hc
    have hinj : Function.Injective fun z : ℝ => (fun _ => z : Fin 2 → ℝ) :=
      fun a b hab => congrFun hab 0
    rw [example_4_2_1_equilibria, Set.preimage_image_eq _ hinj] at h4
    have h5 : closure (Set.Ico (0 : ℝ) 1) ⊆ Set.Ico 0 1 ∪ {2} :=
      closure_minimal Set.subset_union_left h4
    rw [closure_Ico zero_ne_one] at h5
    rcases h5 (Set.right_mem_Icc.2 zero_le_one) with h6 | h6
    · exact lt_irrefl _ h6.2
    · norm_num at h6
  have hsub : IsSublattice {x | game421.IsEquilibrium x} := by
    rw [example_4_2_1_equilibria]
    constructor
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rcases le_total a b with h | h
      · exact ⟨b, hb, by funext i; simp [h]⟩
      · exact ⟨a, ha, by funext i; simp [h]⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rcases le_total a b with h | h
      · exact ⟨a, ha, by funext i; simp [h]⟩
      · exact ⟨b, hb, by funext i; simp [h]⟩
  refine ⟨example_4_2_1_supermodular, h1, h2, h3, example_4_2_1_equilibria, hcl,
    (theorem_4_2_1 example_4_2_1_supermodular h1 h2 h3).2.1, hsub, fun h => hcl ?_⟩
  exact ((theorem_2_3_1 hsub).1 h).isClosed

/-- In Example 4.2.1 the correspondence `S₁(x₋₁)` is not lower semicontinuous, so the condition of
`claim_4_2_equilibria_compact` that fails is this one (Topkis, p. 182). -/
theorem claim_4_2_example_not_lsc :
    ¬ IsLscCorrOn (game421.feasible 0) (game421.others 0) ∧
      ∀ i, Continuous (game421.f i) := by
  refine ⟨fun h => ?_, fun i => continuous_apply i⟩
  have hlt : ∀ k : ℕ, 1 - 1 / ((k : ℝ) + 1) < 1 := fun k => by
    have : 0 < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hnn : ∀ k : ℕ, 0 ≤ 1 - 1 / ((k : ℝ) + 1) := fun k => by
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [k.cast_nonneg (α := ℝ)]
    linarith
  have hlim : Filter.Tendsto (fun k : ℕ => 1 - 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 1) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1 : ℝ)
  obtain ⟨w, hw, hw2⟩ := h (fun k _ => 1 - 1 / ((k : ℝ) + 1))
    (fun k => ⟨1 - 1 / ((k : ℝ) + 1), Or.inl ⟨by simp, by simpa using hnn k,
      by simpa using hlt k⟩⟩) (fun _ => 1) ⟨1, Or.inr (by norm_num)⟩
    (tendsto_pi_nhds.2 fun _ => hlim) 2 (Or.inr (by norm_num))
  have hw3 : ∀ k, w k ≤ 1 := fun k => by
    rcases hw k with ⟨h1, -, h2⟩ | ⟨-, h2, -⟩
    · have h1' : w k = 1 - 1 / ((k : ℝ) + 1) := by simpa using h1
      rw [h1']; exact (hlt k).le
    · exact absurd (hlt k) (not_lt.2 (by simpa using h2))
  have := le_of_tendsto' hw2 hw3
  norm_num at this

/-! ### Example 4.2.2 -/

/-- The game of Example 4.2.2: three players, `S = [0, 1]³` and `fᵢ(x) = x₁ x₂ x₃` for each `i`. -/
abbrev game422 : Game (Fin 3) fun _ => ℝ where
  S := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}
  f _ x := x 0 * x 1 * x 2

/-- In Example 4.2.2 the strategies of the players other than `i` lie in `[0, 1]`. -/
theorem example_4_2_2_others {i j : Fin 3} {x : Fin 3 → ℝ} (hx : x ∈ game422.others i)
    (hj : j ≠ i) : 0 ≤ x j ∧ x j ≤ 1 := by
  obtain ⟨y, hy⟩ := hx
  have h : 0 ≤ Function.update x i y j ∧ Function.update x i y j ≤ 1 := hy j
  rwa [Function.update_of_ne hj] at h

/-- The game of Example 4.2.2 is supermodular. -/
theorem example_4_2_2_supermodular : game422.IsSupermodular := by
  refine ⟨⟨fun p hp q hq i => ⟨le_sup_of_le_left (hp i).1, sup_le (hp i).2 (hq i).2⟩,
    fun p hp q hq i => ⟨le_inf (hp i).1 (hq i).1, inf_le_of_left_le (hp i).2⟩⟩, ?_, ?_⟩
  · intro i x _ a _ b _
    rcases le_total a b with h | h
    · rw [sup_eq_right.2 h, inf_eq_left.2 h]; linarith
    · rw [sup_eq_left.2 h, inf_eq_right.2 h]
  · intro i a _ b _ hab x hx z hz hxz
    have key : ∀ j k : Fin 3, j ≠ i → k ≠ i → (b - a) * (x j * x k) ≤ (b - a) * (z j * z k) :=
      fun j k hj hk => mul_le_mul_of_nonneg_left (mul_le_mul (hxz j hj) (hxz k hk)
        (example_4_2_2_others hx hk).1 (example_4_2_2_others hz hj).1) (sub_nonneg.2 hab)
    fin_cases i
    · have := key 1 2 (by decide) (by decide)
      simp [Function.update]
      linarith
    · have := key 0 2 (by decide) (by decide)
      simp [Function.update]
      linarith
    · have := key 0 1 (by decide) (by decide)
      simp [Function.update]
      linarith

/-- The other hypotheses of Theorem 4.2.1 hold in Example 4.2.2; `S` is a product. -/
theorem example_4_2_2_regular : game422.S.Nonempty ∧ IsCompact game422.S ∧ game422.IsProduct ∧
    ∀ i, ∀ x ∈ game422.others i,
      UpperSemicontinuousOn (fun y => game422.f i (Function.update x i y))
        (game422.feasible i x) := by
  refine ⟨⟨fun _ => 0, fun i => ⟨le_rfl, zero_le_one⟩⟩, ?_, ?_, fun i x _ => ?_⟩
  · have : game422.S = Set.Icc (fun _ => 0) fun _ => 1 := by
      ext x
      exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩
    rw [this]
    exact isCompact_Icc
  · refine Set.Subset.antisymm (fun x hx i _ => ⟨x, hx, rfl⟩) fun x hx i => ?_
    obtain ⟨w, hw, hwi⟩ := hx i trivial
    have hwi' : w i = x i := hwi
    rw [← hwi']
    exact hw i
  · have hc : Continuous fun y : ℝ => Function.update x i y :=
      continuous_const.update i continuous_id
    exact ((((continuous_apply 0).comp hc).mul ((continuous_apply 1).comp hc)).mul
      ((continuous_apply 2).comp hc)).continuousOn.upperSemicontinuousOn

/-- The equilibrium points of Example 4.2.2. -/
theorem example_4_2_2_equilibria :
    {x | game422.IsEquilibrium x} = {x | ∃ z ∈ Set.Icc (0 : ℝ) 1, x = ![z, 0, 0]} ∪
      {x | ∃ z ∈ Set.Icc (0 : ℝ) 1, x = ![0, z, 0]} ∪
      {x | ∃ z ∈ Set.Icc (0 : ℝ) 1, x = ![0, 0, z]} ∪ {![1, 1, 1]} := by
  ext x
  constructor
  · rintro ⟨hx, h⟩
    have hf : ∀ i, (1 : ℝ) ∈ game422.feasible i x := fun i j => by
      by_cases hj : j = i
      · subst hj; simp
      · simpa [hj] using hx j
    have h0 : 1 * x 1 * x 2 ≤ x 0 * x 1 * x 2 := h 0 1 (hf 0)
    have h1 : x 0 * 1 * x 2 ≤ x 0 * x 1 * x 2 := h 1 1 (hf 1)
    have h2 : x 0 * x 1 * 1 ≤ x 0 * x 1 * x 2 := h 2 1 (hf 2)
    have ext3 : ∀ a b c : ℝ, x 0 = a → x 1 = b → x 2 = c → x = ![a, b, c] := by
      intro a b c ha hb hc
      funext i
      fin_cases i
      · exact ha
      · exact hb
      · exact hc
    rcases (hx 0).1.eq_or_lt with e0 | e0
    · rcases (hx 1).1.eq_or_lt with e1 | e1
      · exact Or.inl (Or.inr ⟨x 2, hx 2, ext3 _ _ _ e0.symm e1.symm rfl⟩)
      · rcases (hx 2).1.eq_or_lt with e2 | e2
        · exact Or.inl (Or.inl (Or.inr ⟨x 1, hx 1, ext3 _ _ _ e0.symm rfl e2.symm⟩))
        · rw [← e0] at h0
          have := mul_pos e1 e2
          linarith
    · rcases (hx 1).1.eq_or_lt with e1 | e1
      · rcases (hx 2).1.eq_or_lt with e2 | e2
        · exact Or.inl (Or.inl (Or.inl ⟨x 0, hx 0, ext3 _ _ _ rfl e1.symm e2.symm⟩))
        · rw [← e1] at h1
          have := mul_pos e0 e2
          linarith
      · rcases (hx 2).1.eq_or_lt with e2 | e2
        · rw [← e2] at h2
          have := mul_pos e0 e1
          linarith
        · refine Or.inr (ext3 _ _ _ ?_ ?_ ?_)
          · refine le_antisymm (hx 0).2 (le_of_mul_le_mul_right ?_ (mul_pos e1 e2))
            linarith
          · refine le_antisymm (hx 1).2 (le_of_mul_le_mul_right ?_ (mul_pos e0 e2))
            linarith
          · refine le_antisymm (hx 2).2 (le_of_mul_le_mul_right ?_ (mul_pos e0 e1))
            linarith
  · rintro (((⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩) | rfl)
    · refine ⟨fun i => by fin_cases i <;> simp [hz.1, hz.2], fun i y _ => ?_⟩
      fin_cases i <;> simp [Function.update]
    · refine ⟨fun i => by fin_cases i <;> simp [hz.1, hz.2], fun i y _ => ?_⟩
      fin_cases i <;> simp [Function.update]
    · refine ⟨fun i => by fin_cases i <;> simp [hz.1, hz.2], fun i y _ => ?_⟩
      fin_cases i <;> simp [Function.update]
    · refine ⟨fun i => by fin_cases i <;> simp, fun i y hy => ?_⟩
      have h1 : y ≤ 1 := by simpa using (hy i).2
      fin_cases i <;> simpa [Function.update] using h1

/-- **Example 4.2.2** (Topkis, p. 182). The hypotheses of Theorem 4.2.1 hold. The set of equilibrium
points is a (complete) lattice, but not a sublattice of `ℝ³`: `(1, 0, 0)` and `(0, 1, 0)` are
equilibrium points and `(1, 1, 0)` is not. -/
theorem example_4_2_2 :
    game422.IsSupermodular ∧ game422.S.Nonempty ∧ IsCompact game422.S ∧
    (∀ i, ∀ x ∈ game422.others i,
      UpperSemicontinuousOn (fun y => game422.f i (Function.update x i y))
        (game422.feasible i x)) ∧
    {x | game422.IsEquilibrium x} = {x | ∃ z ∈ Set.Icc (0 : ℝ) 1, x = ![z, 0, 0]} ∪
      {x | ∃ z ∈ Set.Icc (0 : ℝ) 1, x = ![0, z, 0]} ∪
      {x | ∃ z ∈ Set.Icc (0 : ℝ) 1, x = ![0, 0, z]} ∪ {![1, 1, 1]} ∧
    IsCompleteLatticeOn {x | game422.IsEquilibrium x} ∧
    game422.IsEquilibrium ![1, 0, 0] ∧ game422.IsEquilibrium ![0, 1, 0] ∧
    (![1, 0, 0] ⊔ ![0, 1, 0] : Fin 3 → ℝ) = ![1, 1, 0] ∧ ¬ game422.IsEquilibrium ![1, 1, 0] ∧
    ¬ IsSublattice {x | game422.IsEquilibrium x} := by
  obtain ⟨h1, h2, -, h3⟩ := example_4_2_2_regular
  have ha : (![1, 0, 0] : Fin 3 → ℝ) ∈ {x | game422.IsEquilibrium x} := by
    rw [example_4_2_2_equilibria]
    exact Or.inl (Or.inl (Or.inl ⟨1, by simp, rfl⟩))
  have hb : (![0, 1, 0] : Fin 3 → ℝ) ∈ {x | game422.IsEquilibrium x} := by
    rw [example_4_2_2_equilibria]
    exact Or.inl (Or.inl (Or.inr ⟨1, by simp, rfl⟩))
  have hs : (![1, 0, 0] ⊔ ![0, 1, 0] : Fin 3 → ℝ) = ![1, 1, 0] := by
    funext i
    fin_cases i <;> simp
  have hn : ¬ game422.IsEquilibrium ![1, 1, 0] := by
    rintro ⟨-, h⟩
    have := h 2 1 fun j => by fin_cases j <;> simp [Function.update]
    norm_num [Function.update] at this
  refine ⟨example_4_2_2_supermodular, h1, h2, h3, example_4_2_2_equilibria,
    (theorem_4_2_1 example_4_2_2_supermodular h1 h2 h3).2.1, ha, hb, hs, hn, fun h => hn ?_⟩
  have := h.supClosed ha hb
  rwa [hs] at this

/-! ### Strong equilibrium points and Example 4.2.3 -/

/-- A **strong equilibrium point** (Topkis, pp. 182-183): no set `N'` of players can strictly
increase the sum of their payoffs with another feasible joint strategy that leaves the strategies of
the other players unchanged. -/
def Game.IsStrongEquilibrium {ι : Type*} {X : ι → Type*} (G : Game ι X) (x : ∀ i, X i) : Prop :=
  x ∈ G.S ∧ ¬ ∃ N' : Finset ι, ∃ y ∈ G.S, (∀ j, j ∉ N' → y j = x j) ∧
    ∑ i ∈ N', G.f i x < ∑ i ∈ N', G.f i y

/-- A strong equilibrium point is an equilibrium point. -/
theorem claim_4_2_strong_equilibrium {ι : Type*} [DecidableEq ι] {X : ι → Type*} {G : Game ι X}
    {x : ∀ i, X i} (h : G.IsStrongEquilibrium x) : G.IsEquilibrium x := by
  refine ⟨h.1, fun i y hy => ?_⟩
  by_contra hlt
  refine h.2 ⟨{i}, _, hy, fun j hj => ?_, by simpa using hlt⟩
  exact Function.update_of_ne (by simpa using hj) _ _

/-- The game of Example 4.2.3: `S = [0, 1]²`, `f₁(x) = -x₁² + x₂` and `f₂(x) = -x₂² + x₁`. -/
abbrev game423 : Game (Fin 2) fun _ => ℝ where
  S := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}
  f i x := -(x i) ^ 2 + x (1 - i)

/-- **Example 4.2.3** (Topkis, p. 183). The game is supermodular with concave payoff functions, and
`(0, 0)` is the unique equilibrium point. The joint strategy `(1/2, 1/2)` gives players 1 and 2 a
strictly larger sum of payoffs, so there is no strong equilibrium point. -/
theorem example_4_2_3 :
    game423.IsSupermodular ∧ (∀ i, ConcaveOn ℝ game423.S (game423.f i)) ∧
    {x | game423.IsEquilibrium x} = {fun _ => 0} ∧
    (fun _ => 1 / 2) ∈ game423.S ∧
    ∑ i, game423.f i (fun _ => 0) < ∑ i, game423.f i (fun _ => 1 / 2) ∧
    ¬ ∃ x, game423.IsStrongEquilibrium x := by
  have hne : ∀ i : Fin 2, 1 - i ≠ i := by decide
  have hE : {x | game423.IsEquilibrium x} = {fun _ => 0} := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      funext i
      have h1 := h i 0 fun j => by
        by_cases hj : j = i
        · subst hj; simp
        · simpa [hj] using hx j
      simp only [Function.update_self, Function.update_of_ne (hne i)] at h1
      have h2 : x i ^ 2 ≤ 0 := by linarith
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))
    · rintro rfl
      refine ⟨fun _ => ⟨le_rfl, zero_le_one⟩, fun i y _ => ?_⟩
      simp only [Function.update_self, Function.update_of_ne (hne i)]
      nlinarith [sq_nonneg y]
  have hhalf : (fun _ => 1 / 2 : Fin 2 → ℝ) ∈ game423.S := fun _ => by norm_num
  have hsum : ∑ i, game423.f i (fun _ => 0) < ∑ i, game423.f i (fun _ => 1 / 2) := by
    norm_num [Fin.sum_univ_two]
  refine ⟨⟨⟨fun p hp q hq i => ⟨le_sup_of_le_left (hp i).1, sup_le (hp i).2 (hq i).2⟩,
    fun p hp q hq i => ⟨le_inf (hp i).1 (hq i).1, inf_le_of_left_le (hp i).2⟩⟩, ?_, ?_⟩,
    ?_, hE, hhalf, hsum, ?_⟩
  · intro i x _ a _ b _
    rcases le_total a b with h | h
    · rw [sup_eq_right.2 h, inf_eq_left.2 h]; linarith
    · rw [sup_eq_left.2 h, inf_eq_right.2 h]
  · intro i a _ b _ _ x _ z _ _
    simp only [Function.update_self, Function.update_of_ne (hne i)]
    linarith
  · intro i
    refine ⟨fun x hx y hy a b ha hb hab j => ⟨?_, ?_⟩, fun x _ y _ a b ha hb hab => ?_⟩
    · exact add_nonneg (mul_nonneg ha (hx j).1) (mul_nonneg hb (hy j).1)
    · have h1 := mul_le_mul_of_nonneg_left (hx j).2 ha
      have h2 := mul_le_mul_of_nonneg_left (hy j).2 hb
      change a * x j + b * y j ≤ 1
      linarith
    · change a * (-(x i) ^ 2 + x (1 - i)) + b * (-(y i) ^ 2 + y (1 - i)) ≤
        -(a * x i + b * y i) ^ 2 + (a * x (1 - i) + b * y (1 - i))
      obtain rfl : b = 1 - a := by linarith
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x i - y i))]
  · rintro ⟨x, hx⟩
    have h1 : x ∈ {x | game423.IsEquilibrium x} := claim_4_2_strong_equilibrium hx
    rw [hE] at h1
    obtain rfl : x = fun _ => 0 := h1
    exact hx.2 ⟨Finset.univ, _, hhalf, fun j hj => absurd (Finset.mem_univ j) hj, hsum⟩

end Topkis.SupermodularGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Parameterized supermodular games: Theorem 4.2.2

Topkis, *Supermodularity and Complementarity*, pp. 183-184.

The theorem as printed is false. Its conditions on the payoffs are too weak when the feasible sets
`S^t` differ, for two separate reasons:

* the increasing differences in `(yᵢ, x₋ᵢ)` hold within each game only
  (`theorem_4_2_2_printed_false`);
* the supermodularity in `yᵢ` holds on `Sᵢ^t` only, not on the union of these sets
  (`theorem_4_2_2_printed_false_one_player`, with a single player).

Correct versions, all with greatest and least equilibrium points that increase with `t`:

* `theorem_4_2_2`: for each `t` supermodularity in `yᵢ` on `⋃ₜ Sᵢ^t`, and increasing differences in
  `yᵢ` and the pair `(x₋ᵢ, t)`;
* `theorem_4_2_2_union`: the printed conditions, imposed on the unions of the sets `Sᵢ^t` and
  `S₋ᵢ^t`;
* `theorem_4_2_2_common`: the printed conditions, if `S` does not depend on `t`;
* `theorem_4_2_2_feasible`: conditions at feasible joint strategies only (the weakest);
* `theorem_4_2_2_quasi`: quasisupermodular games with an arbitrary set of players.

The proof in the book applies Theorem 2.5.2, which has one domain for all `t`. Here
`fixedPoint_family` is used, which allows the domain `S^t` to vary.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, Lattice (X i)]
  [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] {τ : Type*} [Preorder τ]

omit [DecidableEq ι] [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- From nonempty complete lattices in the weak order to increasing greatest and least elements. -/
theorem parametric_extremes {E : τ → Set (∀ i, X i)}
    (h : (∀ t, (E t).Nonempty ∧ IsCompleteLatticeOn (E t)) ∧
      ∀ ⦃s t⦄, s ≤ t → WeakInducedLE (E s) (E t)) :
    (∀ t, (∃ g, IsGreatest (E t) g) ∧ ∃ l, IsLeast (E t) l) ∧
      (∀ g : τ → ∀ i, X i, (∀ t, IsGreatest (E t) (g t)) → Monotone g) ∧
      ∀ l : τ → ∀ i, X i, (∀ t, IsLeast (E t) (l t)) → Monotone l :=
  ⟨fun t => ⟨(h.1 t).2.exists_isGreatest (h.1 t).1, (h.1 t).2.exists_isLeast (h.1 t).1⟩,
    fun _ hg _ _ hst => (weakInducedLE_extremes (h.2 hst)).1 (hg _) (hg _),
    fun _ hl _ _ hst => (weakInducedLE_extremes (h.2 hst)).2 (hl _) (hl _)⟩

/-- **Theorem 4.2.2** with conditions at feasible joint strategies only. -/
theorem theorem_4_2_2_feasible [Finite ι] {G : τ → Game ι X}
    (hG : ∀ ⦃s t⦄, s ≤ t → (G s).IsCrossSupermodular (G t)) (hne : ∀ t, (G t).S.Nonempty)
    (hc : ∀ t, IsCompact (G t).S)
    (husc : ∀ t i, ∀ x ∈ (G t).others i, UpperSemicontinuousOn
      (fun y => (G t).f i (Function.update x i y)) ((G t).feasible i x)) :
    (∀ t, (∃ g, IsGreatest {x | (G t).IsEquilibrium x} g) ∧
      ∃ l, IsLeast {x | (G t).IsEquilibrium x} l) ∧
    (∀ g : τ → ∀ i, X i, (∀ t, IsGreatest {x | (G t).IsEquilibrium x} (g t)) → Monotone g) ∧
    ∀ l : τ → ∀ i, X i, (∀ t, IsLeast {x | (G t).IsEquilibrium x} (l t)) → Monotone l :=
  parametric_extremes (equilibria_family hG hne hc husc)

/-- **Theorem 4.2.2, corrected** (Topkis, p. 183). Let `S^t` be nonempty, compact and increasing in
`t`, and let each payoff function be upper semicontinuous in the own strategy. For each `t` and each
`x₋ᵢ` in `S₋ᵢ^t` let `fᵢ^t(yᵢ, x₋ᵢ)` be supermodular in `yᵢ` on `⋃ₜ Sᵢ^t`, and let `fᵢ^t(yᵢ, x₋ᵢ)`
have increasing differences in `yᵢ` in that union and the pair `(x₋ᵢ, t)` with `x₋ᵢ` in `S₋ᵢ^t`.
Then each game has a greatest and a least equilibrium point and both increase with `t`. -/
theorem theorem_4_2_2 [Finite ι] {G : τ → Game ι X}
    (hS : IncreasingCorrOn (fun t => (G t).S) Set.univ) (hne : ∀ t, (G t).S.Nonempty)
    (hc : ∀ t, IsCompact (G t).S)
    (husc : ∀ t i, ∀ x ∈ (G t).others i, UpperSemicontinuousOn
      (fun y => (G t).f i (Function.update x i y)) ((G t).feasible i x))
    (hsm : ∀ t i, ∀ x ∈ (G t).others i, SupermodularOn
      (fun y => (G t).f i (Function.update x i y)) (⋃ s, (G s).strategies i))
    (hd : ∀ i, ∀ a ∈ ⋃ s, (G s).strategies i, ∀ b ∈ ⋃ s, (G s).strategies i, a ≤ b →
      ∀ ⦃s t⦄, s ≤ t → ∀ x ∈ (G s).others i, ∀ z ∈ (G t).others i, (∀ j, j ≠ i → x j ≤ z j) →
        (G s).f i (Function.update x i b) - (G s).f i (Function.update x i a) ≤
          (G t).f i (Function.update z i b) - (G t).f i (Function.update z i a)) :
    (∀ t, (∃ g, IsGreatest {x | (G t).IsEquilibrium x} g) ∧
      ∃ l, IsLeast {x | (G t).IsEquilibrium x} l) ∧
    (∀ g : τ → ∀ i, X i, (∀ t, IsGreatest {x | (G t).IsEquilibrium x} (g t)) → Monotone g) ∧
    ∀ l : τ → ∀ i, X i, (∀ t, IsLeast {x | (G t).IsEquilibrium x} (l t)) → Monotone l :=
  theorem_4_2_2_feasible (fun s t hst => Game.isCrossSupermodular_of
    (U := fun i => ⋃ s, (G s).strategies i) (hS trivial trivial hst)
    (fun i => Set.subset_iUnion (fun s => (G s).strategies i) s)
    (fun i => Set.subset_iUnion (fun s => (G s).strategies i) t) (hsm t)
    fun i a ha b hb hab => hd i a ha b hb hab hst) hne hc husc

omit [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- Under the conditions of `theorem_4_2_2` each game is a supermodular game. -/
theorem claim_4_2_2_supermodular {G : τ → Game ι X}
    (hS : IncreasingCorrOn (fun t => (G t).S) Set.univ)
    (hsm : ∀ t i, ∀ x ∈ (G t).others i, SupermodularOn
      (fun y => (G t).f i (Function.update x i y)) (⋃ s, (G s).strategies i))
    (hd : ∀ i, ∀ a ∈ ⋃ s, (G s).strategies i, ∀ b ∈ ⋃ s, (G s).strategies i, a ≤ b →
      ∀ ⦃s t⦄, s ≤ t → ∀ x ∈ (G s).others i, ∀ z ∈ (G t).others i, (∀ j, j ≠ i → x j ≤ z j) →
        (G s).f i (Function.update x i b) - (G s).f i (Function.update x i a) ≤
          (G t).f i (Function.update z i b) - (G t).f i (Function.update z i a)) (t : τ) :
    (G t).IsSupermodular :=
  have hU := fun i => Set.subset_iUnion (fun s => (G s).strategies i) t
  ⟨hS.isSublattice trivial, fun i x hx _ ha _ hb => hsm t i x hx (hU i ha) (hU i hb),
    fun i a ha b hb hab => hd i a (hU i ha) b (hU i hb) hab le_rfl⟩

/-- **Theorem 4.2.2** with the printed conditions imposed on the unions: for each `t`, `fᵢ^t` is
supermodular in `yᵢ` on `⋃ₜ Sᵢ^t` and has increasing differences in `(yᵢ, x₋ᵢ)` on
`(⋃ₜ Sᵢ^t) × (⋃ₜ S₋ᵢ^t)`, and `fᵢ^t(yᵢ, x₋ᵢ)` has increasing differences in `(yᵢ, t)` on
`(⋃ₜ Sᵢ^t) × T` for each `x₋ᵢ` in `⋃ₜ S₋ᵢ^t`. -/
theorem theorem_4_2_2_union [Finite ι] {G : τ → Game ι X}
    (hS : IncreasingCorrOn (fun t => (G t).S) Set.univ) (hne : ∀ t, (G t).S.Nonempty)
    (hc : ∀ t, IsCompact (G t).S)
    (husc : ∀ t i, ∀ x ∈ (G t).others i, UpperSemicontinuousOn
      (fun y => (G t).f i (Function.update x i y)) ((G t).feasible i x))
    (hsm : ∀ t i, ∀ x ∈ ⋃ s, (G s).others i, SupermodularOn
      (fun y => (G t).f i (Function.update x i y)) (⋃ s, (G s).strategies i))
    (hd : ∀ t i, ∀ a ∈ ⋃ s, (G s).strategies i, ∀ b ∈ ⋃ s, (G s).strategies i, a ≤ b →
      ∀ x ∈ ⋃ s, (G s).others i, ∀ z ∈ ⋃ s, (G s).others i, (∀ j, j ≠ i → x j ≤ z j) →
        (G t).f i (Function.update x i b) - (G t).f i (Function.update x i a) ≤
          (G t).f i (Function.update z i b) - (G t).f i (Function.update z i a))
    (hdt : ∀ i, ∀ x ∈ ⋃ s, (G s).others i, IncreasingDiffOn
      (fun y t => (G t).f i (Function.update x i y)) ((⋃ s, (G s).strategies i) ×ˢ Set.univ)) :
    (∀ t, (∃ g, IsGreatest {x | (G t).IsEquilibrium x} g) ∧
      ∃ l, IsLeast {x | (G t).IsEquilibrium x} l) ∧
    (∀ g : τ → ∀ i, X i, (∀ t, IsGreatest {x | (G t).IsEquilibrium x} (g t)) → Monotone g) ∧
    ∀ l : τ → ∀ i, X i, (∀ t, IsLeast {x | (G t).IsEquilibrium x} (l t)) → Monotone l := by
  have hV := fun t i => Set.subset_iUnion (fun s => (G s).others i) t
  refine theorem_4_2_2 hS hne hc husc (fun t i x hx => hsm t i x (hV t i hx)) ?_
  intro i a ha b hb hab s t hst x hx z hz hxz
  have h1 := hd s i a ha b hb hab x (hV s i hx) z (hV t i hz) hxz
  have h2 := hdt i z (hV t i hz) hab hst ⟨ha, trivial⟩ ⟨hb, trivial⟩ ⟨ha, trivial⟩ ⟨hb, trivial⟩
  simp only at h2
  linarith

/-- **Theorem 4.2.2** as printed, for a set `S` of feasible joint strategies that is the same for
all `t` (Topkis, p. 183): each game is supermodular, `S` is nonempty and compact, and
`fᵢ^t(yᵢ, x₋ᵢ)` is upper semicontinuous in `yᵢ` and has increasing differences in `(yᵢ, t)` on
`Sᵢ × T`. -/
theorem theorem_4_2_2_common [Finite ι] {S : Set (∀ i, X i)} {f : τ → ι → (∀ i, X i) → ℝ}
    (hG : ∀ t, (Game.mk S (f t)).IsSupermodular) (hne : S.Nonempty) (hc : IsCompact S)
    (husc : ∀ t i, ∀ x ∈ (Game.mk S (f t)).others i, UpperSemicontinuousOn
      (fun y => f t i (Function.update x i y)) ((Game.mk S (f t)).feasible i x))
    (hdt : ∀ t i, ∀ x ∈ (Game.mk S (f t)).others i, IncreasingDiffOn
      (fun y t => f t i (Function.update x i y))
      ((Game.mk S (f t)).strategies i ×ˢ Set.univ)) :
    (∀ t, (∃ g, IsGreatest {x | (Game.mk S (f t)).IsEquilibrium x} g) ∧
      ∃ l, IsLeast {x | (Game.mk S (f t)).IsEquilibrium x} l) ∧
    (∀ g : τ → ∀ i, X i, (∀ t, IsGreatest {x | (Game.mk S (f t)).IsEquilibrium x} (g t)) →
      Monotone g) ∧
    ∀ l : τ → ∀ i, X i, (∀ t, IsLeast {x | (Game.mk S (f t)).IsEquilibrium x} (l t)) →
      Monotone l := by
  refine theorem_4_2_2_feasible (G := fun t => Game.mk S (f t)) (fun s t hst => ?_)
    (fun _ => hne) (fun _ => hc) husc
  refine Game.isCrossSupermodular_of (U := (Game.mk S (f t)).strategies)
    (inducedLE_self_iff.2 (hG t).sublattice) (fun _ => subset_rfl) (fun _ => subset_rfl)
    (hG t).supermodular ?_
  intro i a ha b hb hab x hx z hz hxz
  have h1 := (hG s).increasingDiff i a ha b hb hab x hx z hz hxz
  have h2 := hdt t i z hz hab hst ⟨ha, trivial⟩ ⟨hb, trivial⟩ ⟨ha, trivial⟩ ⟨hb, trivial⟩
  simp only at h1 h2 ⊢
  linarith

/-- **Theorem 4.2.2, corrected**, for quasisupermodular games with an arbitrary set of players,
where each `S^t` is a product (Topkis, p. 184): `fᵢ^t(yᵢ, x₋ᵢ)` is quasisupermodular in `yᵢ` on
`⋃ₜ Sᵢ^t` and has the single crossing property in `yᵢ` and the pair `(x₋ᵢ, t)`. -/
theorem theorem_4_2_2_quasi {G : τ → Game ι X}
    (hS : IncreasingCorrOn (fun t => (G t).S) Set.univ) (hP : ∀ t, (G t).IsProduct)
    (hne : ∀ t, (G t).S.Nonempty) (hc : ∀ t, IsCompact (G t).S)
    (husc : ∀ t i, ∀ x ∈ (G t).others i, UpperSemicontinuousOn
      (fun y => (G t).f i (Function.update x i y)) ((G t).feasible i x))
    (hsm : ∀ t i, ∀ x ∈ (G t).others i, QuasisupermodularOn
      (fun y => (G t).f i (Function.update x i y)) (⋃ s, (G s).strategies i))
    (hd : ∀ i, ∀ a ∈ ⋃ s, (G s).strategies i, ∀ b ∈ ⋃ s, (G s).strategies i, a ≤ b →
      ∀ ⦃s t⦄, s ≤ t → ∀ x ∈ (G s).others i, ∀ z ∈ (G t).others i, (∀ j, j ≠ i → x j ≤ z j) →
        ((G s).f i (Function.update x i a) ≤ (G s).f i (Function.update x i b) →
          (G t).f i (Function.update z i a) ≤ (G t).f i (Function.update z i b)) ∧
        ((G s).f i (Function.update x i a) < (G s).f i (Function.update x i b) →
          (G t).f i (Function.update z i a) < (G t).f i (Function.update z i b))) :
    (∀ t, (∃ g, IsGreatest {x | (G t).IsEquilibrium x} g) ∧
      ∃ l, IsLeast {x | (G t).IsEquilibrium x} l) ∧
    (∀ g : τ → ∀ i, X i, (∀ t, IsGreatest {x | (G t).IsEquilibrium x} (g t)) → Monotone g) ∧
    ∀ l : τ → ∀ i, X i, (∀ t, IsLeast {x | (G t).IsEquilibrium x} (l t)) → Monotone l :=
  parametric_extremes (equilibria_family_quasi (fun s t hst =>
    Game.isCrossQuasisupermodular_of (U := fun i => ⋃ s, (G s).strategies i)
    (hS trivial trivial hst) (fun i => Set.subset_iUnion (fun s => (G s).strategies i) s)
    (fun i => Set.subset_iUnion (fun s => (G s).strategies i) t) (hsm t)
    fun i a ha b hb hab => hd i a ha b hb hab hst) hP hne hc husc)

/-- **Theorem 4.2.2, corrected**, in the book's setting: finitely many players, strategies in
`ℝ^{mᵢ}` and a partially ordered set of parameters (Topkis, p. 183). -/
theorem theorem_4_2_2_euclidean {ι τ : Type*} [DecidableEq ι] [Finite ι] [PartialOrder τ]
    {κ : ι → Type*} {G : τ → Game ι fun i => κ i → ℝ}
    (hS : IncreasingCorrOn (fun t => (G t).S) Set.univ) (hne : ∀ t, (G t).S.Nonempty)
    (hc : ∀ t, IsCompact (G t).S)
    (husc : ∀ t i, ∀ x ∈ (G t).others i, UpperSemicontinuousOn
      (fun y => (G t).f i (Function.update x i y)) ((G t).feasible i x))
    (hsm : ∀ t i, ∀ x ∈ (G t).others i, SupermodularOn
      (fun y => (G t).f i (Function.update x i y)) (⋃ s, (G s).strategies i))
    (hd : ∀ i, ∀ a ∈ ⋃ s, (G s).strategies i, ∀ b ∈ ⋃ s, (G s).strategies i, a ≤ b →
      ∀ ⦃s t⦄, s ≤ t → ∀ x ∈ (G s).others i, ∀ z ∈ (G t).others i, (∀ j, j ≠ i → x j ≤ z j) →
        (G s).f i (Function.update x i b) - (G s).f i (Function.update x i a) ≤
          (G t).f i (Function.update z i b) - (G t).f i (Function.update z i a)) :
    (∀ t, (∃ g, IsGreatest {x | (G t).IsEquilibrium x} g) ∧
      ∃ l, IsLeast {x | (G t).IsEquilibrium x} l) ∧
    (∀ g : τ → ∀ i, κ i → ℝ, (∀ t, IsGreatest {x | (G t).IsEquilibrium x} (g t)) →
      Monotone g) ∧
    ∀ l : τ → ∀ i, κ i → ℝ, (∀ t, IsLeast {x | (G t).IsEquilibrium x} (l t)) → Monotone l :=
  theorem_4_2_2 hS hne hc husc hsm hd

/-! ### Counterexamples to the printed statement -/

/-- The games of `theorem_4_2_2_printed_false`: `S^t = {0, 1} × {t}`, `f₁(x) = x₁ (1 - 2 x₂)` and
`f₂ = 0`, for `t = 0, 1`. -/
abbrev printedGame (t : Fin 2) : Game (Fin 2) fun _ => ℝ where
  S := {x | (x 0 = 0 ∨ x 0 = 1) ∧ x 1 = (t : ℝ)}
  f i x := if i = 0 then x 0 * (1 - 2 * x 1) else 0

/-- **Theorem 4.2.2 is false as printed** (Topkis, p. 183). Two players with `m₁ = m₂ = 1` and
`T = {0, 1}`. Each game is supermodular, `S^t` is nonempty, compact and increasing in `t`, the
payoffs are continuous, and they do not depend on `t`, so they have increasing differences in
`(yᵢ, t)` for every `x₋ᵢ`. The unique equilibrium points are `(1, 0)` for `t = 0` and `(0, 1)`
for `t = 1`. -/
theorem theorem_4_2_2_printed_false :
    (∀ t, (printedGame t).IsSupermodular) ∧ (∀ t, (printedGame t).S.Nonempty) ∧
    (∀ t, IsCompact (printedGame t).S) ∧
    IncreasingCorrOn (fun t => (printedGame t).S) Set.univ ∧
    (∀ t i, Continuous ((printedGame t).f i)) ∧
    (∀ i, ∀ x : Fin 2 → ℝ, IncreasingDiffOn
      (fun y t => (printedGame t).f i (Function.update x i y)) Set.univ) ∧
    {x | (printedGame 0).IsEquilibrium x} = {![1, 0]} ∧
    {x | (printedGame 1).IsEquilibrium x} = {![0, 1]} ∧
    ¬ (![1, 0] : Fin 2 → ℝ) ≤ ![0, 1] := by
  have hS : IncreasingCorrOn (fun t => (printedGame t).S) Set.univ := by
    rintro s - t - hst p ⟨h1, h2⟩ q ⟨k1, k2⟩
    have hst' : ((s : ℕ) : ℝ) ≤ ((t : ℕ) : ℝ) := Nat.cast_le.2 hst
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rcases h1 with h | h <;> rcases k1 with k | k <;> simp [h, k]
    · simpa [h2, k2] using hst'
    · rcases h1 with h | h <;> rcases k1 with k | k <;> simp [h, k]
    · simpa [h2, k2] using hst'
  have hf : ∀ t i, Continuous ((printedGame t).f i) := by
    intro t i
    fin_cases i
    · exact (continuous_apply 0).mul (continuous_const.sub
        (continuous_const.mul (continuous_apply 1)))
    · exact continuous_const
  refine ⟨fun t => ⟨hS.isSublattice trivial, ?_, ?_⟩, fun t => ⟨![0, t], by simp⟩, fun t => ?_,
    hS, hf, fun i x a b s t _ _ _ _ _ _ => by simp, ?_, ?_, fun h => ?_⟩
  · intro i x _ a _ b _
    rcases le_total a b with h | h
    · rw [sup_eq_right.2 h, inf_eq_left.2 h]; linarith
    · rw [sup_eq_left.2 h, inf_eq_right.2 h]
  · rw [Fin.forall_fin_two]
    refine ⟨fun a _ b _ _ x hx z hz _ => ?_, fun a _ b _ _ x _ z _ _ => by simp⟩
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hz
    have h1 : x 1 = t := by simpa using hu.2
    have h2 : z 1 = t := by simpa using hv.2
    simp [h1, h2]
  · refine (Set.toFinite {![0, (t : ℝ)], ![1, (t : ℝ)]}).isCompact.of_isClosed_subset ?_ ?_
    · exact ((isClosed_eq (continuous_apply 0) continuous_const).union
        (isClosed_eq (continuous_apply 0) continuous_const)).inter
          (isClosed_eq (continuous_apply 1) continuous_const)
    · rintro x ⟨h1 | h1, h2⟩
      · refine Or.inl ?_
        funext i
        fin_cases i
        · exact h1
        · exact h2
      · refine Or.inr ?_
        funext i
        fin_cases i
        · exact h1
        · exact h2
  · ext x
    constructor
    · rintro ⟨⟨h1, h2⟩, h⟩
      have h3 := h 0 1 (by simpa [Game.feasible] using h2)
      have h2' : x 1 = 0 := by simpa using h2
      simp only [↓reduceIte, Function.update_self, h2', ne_eq, one_ne_zero, not_false_eq_true,
        Function.update_of_ne] at h3
      funext i
      fin_cases i
      · rcases h1 with h1 | h1
        · norm_num [h1] at h3
        · exact h1
      · exact h2'
    · rintro rfl
      refine ⟨by simp, Fin.forall_fin_two.2 ⟨fun y hy => ?_, fun y _ => by simp⟩⟩
      rcases hy.1 with h | h
      · have h' : y = 0 := by simpa using h
        simp [h']
      · have h' : y = 1 := by simpa using h
        simp [h']
  · ext x
    constructor
    · rintro ⟨⟨h1, h2⟩, h⟩
      have h3 := h 0 0 (by simpa [Game.feasible] using h2)
      have h2' : x 1 = 1 := by simpa using h2
      simp only [↓reduceIte, Function.update_self, h2', ne_eq, one_ne_zero, not_false_eq_true,
        Function.update_of_ne] at h3
      funext i
      fin_cases i
      · rcases h1 with h1 | h1
        · exact h1
        · norm_num [h1] at h3
      · exact h2'
    · rintro rfl
      refine ⟨by simp, Fin.forall_fin_two.2 ⟨fun y hy => ?_, fun y _ => by simp⟩⟩
      rcases hy.1 with h | h
      · have h' : y = 0 := by simpa using h
        simp [h']
      · have h' : y = 1 := by simpa using h
        norm_num [h']
  · have := h 0
    norm_num at this

/-- The games of `theorem_4_2_2_printed_false_one_player`: one player with `m₁ = 2`,
`S^t = {0, 1} × {t}` and `f(a, s) = a + s - 2as`, for `t = 0, 1`. -/
abbrev printedGameOne (t : Fin 2) : Game (Fin 1) fun _ => Fin 2 → ℝ where
  S := {x | (x 0 0 = 0 ∨ x 0 0 = 1) ∧ x 0 1 = (t : ℝ)}
  f _ x := x 0 0 + x 0 1 - 2 * x 0 0 * x 0 1

/-- Theorem 4.2.2 as printed is false also for a single player, where the condition of increasing
differences in `(yᵢ, x₋ᵢ)` is empty (Topkis, p. 183): each game is supermodular because `S^t` is a
chain, but `f` is not supermodular on the union of the sets `S^t`. The payoff function does not
depend on `t`, and the maximizer is `(1, 0)` for `t = 0` and `(0, 1)` for `t = 1`. -/
theorem theorem_4_2_2_printed_false_one_player :
    (∀ t, (printedGameOne t).IsSupermodular) ∧ (∀ t, (printedGameOne t).S.Nonempty) ∧
    (∀ t, IsCompact (printedGameOne t).S) ∧
    IncreasingCorrOn (fun t => (printedGameOne t).S) Set.univ ∧
    (∀ t i, Continuous ((printedGameOne t).f i)) ∧
    (∀ i, ∀ x : Fin 1 → Fin 2 → ℝ, IncreasingDiffOn
      (fun y t => (printedGameOne t).f i (Function.update x i y)) Set.univ) ∧
    {x | (printedGameOne 0).IsEquilibrium x} = {![![1, 0]]} ∧
    {x | (printedGameOne 1).IsEquilibrium x} = {![![0, 1]]} ∧
    ¬ (![![1, 0]] : Fin 1 → Fin 2 → ℝ) ≤ ![![0, 1]] := by
  have hS : IncreasingCorrOn (fun t => (printedGameOne t).S) Set.univ := by
    rintro s - t - hst p ⟨h1, h2⟩ q ⟨k1, k2⟩
    have hst' : ((s : ℕ) : ℝ) ≤ ((t : ℕ) : ℝ) := Nat.cast_le.2 hst
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rcases h1 with h | h <;> rcases k1 with k | k <;> simp [h, k]
    · simpa [h2, k2] using hst'
    · rcases h1 with h | h <;> rcases k1 with k | k <;> simp [h, k]
    · simpa [h2, k2] using hst'
  have c0 : Continuous fun x : Fin 1 → Fin 2 → ℝ => x 0 0 :=
    (continuous_apply 0).comp (continuous_apply 0)
  have c1 : Continuous fun x : Fin 1 → Fin 2 → ℝ => x 0 1 :=
    (continuous_apply 1).comp (continuous_apply 0)
  have hext : ∀ (x : Fin 1 → Fin 2 → ℝ) (a b : ℝ), x 0 0 = a → x 0 1 = b → x = ![![a, b]] := by
    intro x a b ha hb
    funext i j
    obtain rfl := Subsingleton.elim 0 i
    fin_cases j
    · exact ha
    · exact hb
  refine ⟨fun t => ⟨hS.isSublattice trivial, ?_, ?_⟩, fun t => ⟨![![0, t]], by simp⟩, fun t => ?_,
    hS, fun t i => (c0.add c1).sub ((continuous_const.mul c0).mul c1),
    fun i x a b s t _ _ _ _ _ _ => by simp, ?_, ?_, fun h => ?_⟩
  · intro i x _ a ha b hb
    obtain rfl := Subsingleton.elim 0 i
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    simp only [Function.update_self, Pi.sup_apply, Pi.inf_apply, hu.2, hv.2, sup_idem, inf_idem]
    rcases le_total (u 0 0) (v 0 0) with h | h
    · rw [sup_eq_right.2 h, inf_eq_left.2 h]; linarith
    · rw [sup_eq_left.2 h, inf_eq_right.2 h]
  · intro i a _ b _ _ x _ z _ _
    obtain rfl := Subsingleton.elim 0 i
    simp
  · refine (Set.toFinite {![![0, (t : ℝ)]], ![![1, (t : ℝ)]]}).isCompact.of_isClosed_subset ?_ ?_
    · exact ((isClosed_eq c0 continuous_const).union
        (isClosed_eq c0 continuous_const)).inter (isClosed_eq c1 continuous_const)
    · rintro x ⟨h1 | h1, h2⟩
      · exact Or.inl (hext x _ _ h1 h2)
      · exact Or.inr (hext x _ _ h1 h2)
  · rw [claim_4_2_one_player]
    ext x
    constructor
    · rintro ⟨⟨h1, h2⟩, h⟩
      have h3 := h ![![1, 0]] (by simp)
      have h2' : x 0 1 = 0 := by simpa using h2
      rcases h1 with h1 | h1
      · norm_num [h1, h2'] at h3
      · exact hext x _ _ h1 h2'
    · rintro rfl
      refine ⟨by simp, fun y hy => ?_⟩
      have h2' : y 0 1 = 0 := by simpa using hy.2
      rcases hy.1 with h | h <;> simp [h, h2']
  · rw [claim_4_2_one_player]
    ext x
    constructor
    · rintro ⟨⟨h1, h2⟩, h⟩
      have h3 := h ![![0, 1]] (by simp)
      have h2' : x 0 1 = 1 := by simpa using h2
      rcases h1 with h1 | h1
      · exact hext x _ _ h1 h2'
      · norm_num [h1, h2'] at h3
    · rintro rfl
      refine ⟨by simp, fun y hy => ?_⟩
      have h2' : y 0 1 = 1 := by simpa using hy.2
      rcases hy.1 with h | h <;> norm_num [h, h2']
  · have := h 0 0
    norm_num at this

end Topkis.SupermodularGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Games with additional players: Theorem 4.2.3

Topkis, *Supermodularity and Complementarity*, p. 184. In the game `N'` the players of `N \ N'` keep
their strategies in the least element `x'` of `S`. If more players are included, then the greatest
and the least equilibrium points increase, for the players of the smaller game.

* `Game.subgame G M x'` is the game `(N', S^{N'}, {fᵢ^{N'}})` with the set of players `N' = M`.
* `Game.frozen G M x'` is the game of the book's proof with all players of `N`, in which the players
  outside `M` have the single strategy `x'ᵢ`.

The theorem holds as printed, also under conditions at feasible points only
(`theorem_4_2_3_feasible`), and for quasisupermodular games with an arbitrary set of players when
`S` is a product (`theorem_4_2_3_quasi`). The set `N'` may be empty.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

namespace Game

variable {ι : Type*} {X : ι → Type*}

open Classical in
/-- The joint strategy `(x_{N'}, x'_{N \ N'})`. -/
noncomputable def extend (M : Set ι) (x' : ∀ i, X i) (x : ∀ i : M, X i) : ∀ i, X i :=
  fun i => if h : i ∈ M then x ⟨i, h⟩ else x' i

/-- The components of `extend M x' x` in `M`. -/
theorem extend_mem (M : Set ι) (x' : ∀ i, X i) (x : ∀ i : M, X i) (i : M) :
    extend M x' x i = x i := by simp [extend]

/-- The components of `extend M x' x` outside `M`. -/
theorem extend_notMem (M : Set ι) (x' : ∀ i, X i) (x : ∀ i : M, X i) {i : ι} (h : i ∉ M) :
    extend M x' x i = x' i := by simp [extend, h]

/-- A joint strategy that agrees with `x'` outside `M` is the extension of its restriction. -/
theorem extend_restrict {M : Set ι} {x' x : ∀ i, X i} (h : ∀ i, i ∉ M → x i = x' i) :
    extend M x' (fun i : M => x i) = x := by
  funext i
  by_cases hi : i ∈ M
  · exact extend_mem M x' _ ⟨i, hi⟩
  · rw [extend_notMem M x' _ hi, h i hi]

/-- Extension commutes with a change of the strategy of one player. -/
theorem extend_update [DecidableEq ι] (M : Set ι) (x' : ∀ i, X i) (x : ∀ i : M, X i) (i : M)
    (y : X i) : extend M x' (Function.update x i y) =
      Function.update (extend M x' x) (i : ι) y := by
  funext j
  by_cases hj : j ∈ M
  · by_cases hji : (⟨j, hj⟩ : M) = i
    · subst hji
      rw [extend_mem M x' _ ⟨j, hj⟩]
      simp
    · have hji' : j ≠ i := fun h => hji (Subtype.ext h)
      rw [extend_mem M x' _ ⟨j, hj⟩, Function.update_of_ne hji, Function.update_of_ne hji',
        extend_mem M x' _ ⟨j, hj⟩]
  · have hji' : j ≠ i := fun h => hj (h ▸ i.2)
    rw [extend_notMem M x' _ hj, Function.update_of_ne hji', extend_notMem M x' _ hj]

/-- The game `(N', S^{N'}, {fᵢ^{N'} : i ∈ N'})` with the players in `N' = M` (Topkis, p. 184): the
other players have the strategies `x'`. -/
noncomputable def subgame (G : Game ι X) (M : Set ι) (x' : ∀ i, X i) : Game M fun i => X i where
  S := {x | extend M x' x ∈ G.S}
  f i x := G.f i (extend M x' x)

/-- The game with all players in which the players outside `M` can only use `x'`: the set of
feasible joint strategies is `{x ∈ S : x_{N \ N'} = x'_{N \ N'}}` (Topkis, p. 184, proof). -/
def frozen (G : Game ι X) (M : Set ι) (x' : ∀ i, X i) : Game ι X where
  S := {x | x ∈ G.S ∧ ∀ i, i ∉ M → x i = x' i}
  f := G.f

variable [DecidableEq ι]

/-- The feasible strategies in the game `N'` are those in `G` given the extension. -/
theorem subgame_feasible (G : Game ι X) (M : Set ι) (x' : ∀ i, X i) (i : M) (x : ∀ i : M, X i) :
    (G.subgame M x').feasible i x = G.feasible (i : ι) (extend M x' x) := by
  ext y
  simp only [feasible, subgame, Set.mem_ofPred_eq, extend_update]

/-- The payoff in the game `N'` after a change of one strategy. -/
theorem subgame_payoff (G : Game ι X) (M : Set ι) (x' : ∀ i, X i) (i : M) (x : ∀ i : M, X i)
    (y : X i) : (G.subgame M x').f i (Function.update x i y) =
      G.f i (Function.update (extend M x' x) (i : ι) y) := by
  simp only [subgame, extend_update]

/-- `S₋ᵢ` in the game `N'`. -/
theorem subgame_others {G : Game ι X} {M : Set ι} {x' : ∀ i, X i} {i : M} {x : ∀ i : M, X i}
    (hx : x ∈ (G.subgame M x').others i) : extend M x' x ∈ G.others (i : ι) := by
  rw [others, Set.mem_ofPred_eq, subgame_feasible] at hx
  exact hx

omit [DecidableEq ι] in
/-- `Sᵢ` in the game `N'`. -/
theorem subgame_strategies {G : Game ι X} {M : Set ι} {x' : ∀ i, X i} (i : M) :
    (G.subgame M x').strategies i ⊆ G.strategies (i : ι) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, hx, extend_mem M x' x i⟩

/-- For the players in `M` the feasible strategies in the frozen game are those in `G`. -/
theorem frozen_feasible_subset (G : Game ι X) (M : Set ι) (x' : ∀ i, X i) (i : ι)
    (x : ∀ i, X i) : (G.frozen M x').feasible i x ⊆ G.feasible i x := fun _ hy => hy.1

/-- A joint strategy is an equilibrium point of the game `N'` if and only if its extension is an
equilibrium point of the game in which the players outside `N'` are frozen (Topkis, p. 184,
proof). -/
theorem subgame_equilibrium_iff (G : Game ι X) (M : Set ι) (x' : ∀ i, X i) (x : ∀ i : M, X i) :
    (G.subgame M x').IsEquilibrium x ↔ (G.frozen M x').IsEquilibrium (extend M x' x) := by
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨⟨hx, fun i hi => extend_notMem M x' x hi⟩, fun i y hy => ?_⟩
    by_cases hi : i ∈ M
    · have h1 := h ⟨i, hi⟩ y (by rw [subgame_feasible]; exact hy.1)
      rwa [subgame_payoff] at h1
    · have h1 : y = x' i := by simpa using hy.2 i hi
      have h2 : y = extend M x' x i := by rw [h1, extend_notMem M x' x hi]
      rw [h2, Function.update_eq_self]
  · rintro ⟨⟨hx, -⟩, h⟩
    refine ⟨hx, fun i y hy => ?_⟩
    rw [subgame_feasible] at hy
    rw [subgame_payoff]
    refine h i y ⟨hy, fun j hj => ?_⟩
    have hji : j ≠ i := fun h => hj (h ▸ i.2)
    rw [Function.update_of_ne hji, extend_notMem M x' x hj]

variable [∀ i, Lattice (X i)]

/-- The greatest (least) equilibrium point of the game `N'` extends to the greatest (least)
equilibrium point of the frozen game. -/
theorem subgame_extremes (G : Game ι X) (M : Set ι) (x' : ∀ i, X i) (g : ∀ i : M, X i) :
    (IsGreatest {x | (G.subgame M x').IsEquilibrium x} g →
      IsGreatest {x | (G.frozen M x').IsEquilibrium x} (extend M x' g)) ∧
    (IsLeast {x | (G.subgame M x').IsEquilibrium x} g →
      IsLeast {x | (G.frozen M x').IsEquilibrium x} (extend M x' g)) := by
  have key : ∀ z, (G.frozen M x').IsEquilibrium z →
      (G.subgame M x').IsEquilibrium fun i : M => z i := fun z hz => by
    rw [subgame_equilibrium_iff, extend_restrict hz.1.2]
    exact hz
  refine ⟨fun hg => ⟨(subgame_equilibrium_iff G M x' g).1 hg.1, fun z hz i => ?_⟩,
    fun hg => ⟨(subgame_equilibrium_iff G M x' g).1 hg.1, fun z hz i => ?_⟩⟩
  · by_cases hi : i ∈ M
    · rw [extend_mem M x' g ⟨i, hi⟩]
      exact hg.2 (key z hz) ⟨i, hi⟩
    · rw [extend_notMem M x' g hi, hz.1.2 i hi]
  · by_cases hi : i ∈ M
    · rw [extend_mem M x' g ⟨i, hi⟩]
      exact hg.2 (key z hz) ⟨i, hi⟩
    · rw [extend_notMem M x' g hi, hz.1.2 i hi]

omit [DecidableEq ι] in
/-- The feasible set of the game `N'` is a sublattice. -/
theorem subgame_sublattice {G : Game ι X} (hS : IsSublattice G.S) (M : Set ι) (x' : ∀ i, X i) :
    IsSublattice (G.subgame M x').S := by
  have hsup : ∀ p q : ∀ i : M, X i, extend M x' (p ⊔ q) = extend M x' p ⊔ extend M x' q := by
    intro p q
    funext i
    by_cases hi : i ∈ M <;> simp [extend, hi]
  have hinf : ∀ p q : ∀ i : M, X i, extend M x' (p ⊓ q) = extend M x' p ⊓ extend M x' q := by
    intro p q
    funext i
    by_cases hi : i ∈ M <;> simp [extend, hi]
  refine ⟨fun p hp q hq => ?_, fun p hp q hq => ?_⟩
  · change extend M x' (p ⊔ q) ∈ G.S
    rw [hsup]; exact hS.supClosed hp hq
  · change extend M x' (p ⊓ q) ∈ G.S
    rw [hinf]; exact hS.infClosed hp hq

omit [DecidableEq ι] in
/-- Extensions of joint strategies that are ordered except for player `i`. -/
theorem extend_le_extend {M : Set ι} (x' : ∀ i, X i) {i : M} {x z : ∀ i : M, X i}
    (h : ∀ j, j ≠ i → x j ≤ z j) : ∀ j, j ≠ (i : ι) → extend M x' x j ≤ extend M x' z j := by
  intro j hj
  by_cases hjM : j ∈ M
  · rw [extend_mem M x' x ⟨j, hjM⟩, extend_mem M x' z ⟨j, hjM⟩]
    exact h ⟨j, hjM⟩ fun h' => hj (congrArg Subtype.val h')
  · rw [extend_notMem M x' x hjM, extend_notMem M x' z hjM]

end Game

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, Lattice (X i)]

/-- **Theorem 4.2.3**, first claim (Topkis, p. 184): the games `(N', S^{N'}, {fᵢ^{N'}})` are
supermodular games. The strategies `x'` of the other players are arbitrary here. -/
theorem claim_4_2_3_supermodular {G : Game ι X} (hG : G.IsSupermodular) (M : Set ι)
    (x' : ∀ i, X i) : (G.subgame M x').IsSupermodular := by
  refine ⟨Game.subgame_sublattice hG.sublattice M x', fun i x hx a ha b hb => ?_,
    fun i a ha b hb hab x hx z hz hxz => ?_⟩
  · simp only [Game.subgame_payoff]
    exact hG.supermodular i _ (Game.subgame_others hx) (Game.subgame_strategies i ha)
      (Game.subgame_strategies i hb)
  · simp only [Game.subgame_payoff]
    exact hG.increasingDiff i a (Game.subgame_strategies i ha) b (Game.subgame_strategies i hb) hab
      _ (Game.subgame_others hx) _ (Game.subgame_others hz) (Game.extend_le_extend x' hxz)

/-- The first claim of Theorem 4.2.3 for quasisupermodular games (Topkis, p. 184). -/
theorem claim_4_2_3_quasisupermodular {G : Game ι X} (hG : G.IsQuasisupermodular) (M : Set ι)
    (x' : ∀ i, X i) : (G.subgame M x').IsQuasisupermodular := by
  refine ⟨Game.subgame_sublattice hG.sublattice M x', fun i x hx a ha b hb => ?_,
    fun i a ha b hb hab x hx z hz hxz => ?_⟩
  · simp only [Game.subgame_payoff]
    exact hG.quasisupermodular i _ (Game.subgame_others hx) (Game.subgame_strategies i ha)
      (Game.subgame_strategies i hb)
  · simp only [Game.subgame_payoff]
    exact hG.singleCrossing i a (Game.subgame_strategies i ha) b (Game.subgame_strategies i hb) hab
      _ (Game.subgame_others hx) _ (Game.subgame_others hz) (Game.extend_le_extend x' hxz)

omit [DecidableEq ι] in
/-- The set `{x ∈ S : x_{N \ N'} = x'_{N \ N'}}` increases with `N'` if `x'` is the least element of
`S` (Topkis, p. 184, proof). -/
theorem claim_4_2_3_feasible_increasing {G : Game ι X} (hS : IsSublattice G.S) {x' : ∀ i, X i}
    (hx' : IsLeast G.S x') : IncreasingCorrOn (fun M : Set ι => (G.frozen M x').S) Set.univ := by
  rintro M - M' - hM p ⟨hp, hp'⟩ q ⟨hq, hq'⟩
  refine ⟨⟨hS.infClosed hp hq, fun i hi => ?_⟩, hS.supClosed hp hq, fun i hi => ?_⟩
  · rw [Pi.inf_apply, hp' i hi]
    exact inf_eq_left.2 (hx'.2 hq i)
  · rw [Pi.sup_apply, hp' i fun h => hi (hM h), hq' i hi, sup_idem]

omit [DecidableEq ι] in
/-- The frozen games form a family as in Theorem 4.2.2, with one payoff function for all `N'`. -/
theorem frozen_cross {G : Game ι X} (hG : G.IsCrossSupermodular G) {x' : ∀ i, X i}
    (hx' : IsLeast G.S x') ⦃M M' : Set ι⦄ (hM : M ≤ M') :
    (G.frozen M x').IsCrossSupermodular (G.frozen M' x') :=
  ⟨claim_4_2_3_feasible_increasing (inducedLE_self_iff.1 hG.inducedLE) hx' trivial trivial hM,
    fun i p hp q hq hpq => hG.payoff i p hp.1 q hq.1 hpq⟩

omit [DecidableEq ι] in
/-- The ordinal form of `frozen_cross`. -/
theorem frozen_cross_quasi {G : Game ι X} (hG : G.IsCrossQuasisupermodular G) {x' : ∀ i, X i}
    (hx' : IsLeast G.S x') ⦃M M' : Set ι⦄ (hM : M ≤ M') :
    (G.frozen M x').IsCrossQuasisupermodular (G.frozen M' x') :=
  ⟨claim_4_2_3_feasible_increasing (inducedLE_self_iff.1 hG.inducedLE) hx' trivial trivial hM,
    fun i p hp q hq hpq => hG.payoff i p hp.1 q hq.1 hpq⟩

/-- If `S` is a product, then the feasible set of the frozen game is a product. -/
theorem frozen_product {ι : Type*} {X : ι → Type*} {G : Game ι X} (hP : G.IsProduct) (M : Set ι)
    (x' : ∀ i, X i) : (G.frozen M x').IsProduct := by
  refine Set.Subset.antisymm (fun x hx i _ => ⟨x, hx, rfl⟩) fun x hx => ⟨?_, fun i hi => ?_⟩
  · rw [hP]
    intro i _
    obtain ⟨w, hw, hwi⟩ := hx i trivial
    exact ⟨w, hw.1, hwi⟩
  · obtain ⟨w, hw, hwi⟩ := hx i trivial
    exact hwi.symm.trans (hw.2 i hi)

/-- From the frozen games to the games `N'`: the conclusion of Theorem 4.2.3. -/
theorem additionalPlayers_transfer {G : Game ι X} {x' : ∀ i, X i}
    (h : (∀ M : Set ι, {x | (G.frozen M x').IsEquilibrium x}.Nonempty ∧
        IsCompleteLatticeOn {x | (G.frozen M x').IsEquilibrium x}) ∧
      ∀ ⦃M M' : Set ι⦄, M ≤ M' →
        WeakInducedLE {x | (G.frozen M x').IsEquilibrium x}
          {x | (G.frozen M' x').IsEquilibrium x}) :
    (∀ M : Set ι, (∃ g, IsGreatest {x | (G.subgame M x').IsEquilibrium x} g) ∧
      ∃ l, IsLeast {x | (G.subgame M x').IsEquilibrium x} l) ∧
    ∀ (M M' : Set ι) (hM : M ⊆ M') (g : ∀ i : M, X i) (g' : ∀ i : M', X i),
      (IsGreatest {x | (G.subgame M x').IsEquilibrium x} g →
        IsGreatest {x | (G.subgame M' x').IsEquilibrium x} g' →
        ∀ (i : ι) (hi : i ∈ M), g ⟨i, hi⟩ ≤ g' ⟨i, hM hi⟩) ∧
      (IsLeast {x | (G.subgame M x').IsEquilibrium x} g →
        IsLeast {x | (G.subgame M' x').IsEquilibrium x} g' →
        ∀ (i : ι) (hi : i ∈ M), g ⟨i, hi⟩ ≤ g' ⟨i, hM hi⟩) := by
  have key : ∀ M z, (G.frozen M x').IsEquilibrium z →
      (G.subgame M x').IsEquilibrium fun i : M => z i := fun M z hz => by
    rw [Game.subgame_equilibrium_iff, Game.extend_restrict hz.1.2]
    exact hz
  refine ⟨fun M => ⟨?_, ?_⟩, fun M M' hM g g' => ⟨fun hg hg' i hi => ?_, fun hg hg' i hi => ?_⟩⟩
  · obtain ⟨g, hg⟩ := (h.1 M).2.exists_isGreatest (h.1 M).1
    refine ⟨_, key M g hg.1, fun x hx i => ?_⟩
    have := hg.2 ((Game.subgame_equilibrium_iff G M x' x).1 hx) i
    rwa [Game.extend_mem M x' x i] at this
  · obtain ⟨g, hg⟩ := (h.1 M).2.exists_isLeast (h.1 M).1
    refine ⟨_, key M g hg.1, fun x hx i => ?_⟩
    have := hg.2 ((Game.subgame_equilibrium_iff G M x' x).1 hx) i
    rwa [Game.extend_mem M x' x i] at this
  · have := (weakInducedLE_extremes (h.2 hM)).1 ((G.subgame_extremes M x' g).1 hg)
      ((G.subgame_extremes M' x' g').1 hg') i
    rwa [Game.extend_mem M x' g ⟨i, hi⟩, Game.extend_mem M' x' g' ⟨i, hM hi⟩] at this
  · have := (weakInducedLE_extremes (h.2 hM)).2 ((G.subgame_extremes M x' g).2 hg)
      ((G.subgame_extremes M' x' g').2 hg') i
    rwa [Game.extend_mem M x' g ⟨i, hi⟩, Game.extend_mem M' x' g' ⟨i, hM hi⟩] at this

variable [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)]

omit [DecidableEq ι] in
/-- The feasible set of the frozen game is compact if `S` is. -/
theorem frozen_compact {G : Game ι X} (hc : IsCompact G.S) (M : Set ι) (x' : ∀ i, X i) :
    IsCompact (G.frozen M x').S := by
  refine hc.inter_right (t := {x : ∀ i, X i | ∀ i, i ∉ M → x i = x' i}) ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply i) continuous_const

/-- **Theorem 4.2.3** with conditions at feasible joint strategies only. -/
theorem theorem_4_2_3_feasible [Finite ι] {G : Game ι X} (hG : G.IsCrossSupermodular G)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    ∃ x', IsLeast G.S x' ∧
    (∀ M : Set ι, (∃ g, IsGreatest {x | (G.subgame M x').IsEquilibrium x} g) ∧
      ∃ l, IsLeast {x | (G.subgame M x').IsEquilibrium x} l) ∧
    ∀ (M M' : Set ι) (hM : M ⊆ M') (g : ∀ i : M, X i) (g' : ∀ i : M', X i),
      (IsGreatest {x | (G.subgame M x').IsEquilibrium x} g →
        IsGreatest {x | (G.subgame M' x').IsEquilibrium x} g' →
        ∀ (i : ι) (hi : i ∈ M), g ⟨i, hi⟩ ≤ g' ⟨i, hM hi⟩) ∧
      (IsLeast {x | (G.subgame M x').IsEquilibrium x} g →
        IsLeast {x | (G.subgame M' x').IsEquilibrium x} g' →
        ∀ (i : ι) (hi : i ∈ M), g ⟨i, hi⟩ ≤ g' ⟨i, hM hi⟩) := by
  obtain ⟨x', hx'⟩ := (topology_isSubcomplete_of_isCompact
    (inducedLE_self_iff.1 hG.inducedLE) hc).exists_isLeast hne
  refine ⟨x', hx', additionalPlayers_transfer (equilibria_family
    (G := fun M : Set ι => G.frozen M x') (frozen_cross hG hx')
    (fun M => ⟨x', hx'.1, fun _ _ => rfl⟩)
    (fun M => frozen_compact hc M x') fun M i x hx => ?_)⟩
  exact (husc i x (hx.mono (Game.frozen_feasible_subset G M x' i x))).mono
    (Game.frozen_feasible_subset G M x' i x)

/-- **Theorem 4.2.3** (Topkis, p. 184). Let the game be supermodular with `S` nonempty and compact
and each payoff function upper semicontinuous in the own strategy, and let `x'` be the least element
of `S`, which exists. For each set `N'` of players the game with players `N'`, in which the others
have the strategies of `x'`, is a supermodular game with a greatest and a least equilibrium point,
and for each player `i` the strategy of player `i` in the greatest (least) equilibrium point
increases with `N'`, for the sets `N'` that contain `i`. -/
theorem theorem_4_2_3 [Finite ι] {G : Game ι X} (hG : G.IsSupermodular)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    ∃ x', IsLeast G.S x' ∧ (∀ M : Set ι, (G.subgame M x').IsSupermodular) ∧
    (∀ M : Set ι, (∃ g, IsGreatest {x | (G.subgame M x').IsEquilibrium x} g) ∧
      ∃ l, IsLeast {x | (G.subgame M x').IsEquilibrium x} l) ∧
    ∀ (M M' : Set ι) (hM : M ⊆ M') (g : ∀ i : M, X i) (g' : ∀ i : M', X i),
      (IsGreatest {x | (G.subgame M x').IsEquilibrium x} g →
        IsGreatest {x | (G.subgame M' x').IsEquilibrium x} g' →
        ∀ (i : ι) (hi : i ∈ M), g ⟨i, hi⟩ ≤ g' ⟨i, hM hi⟩) ∧
      (IsLeast {x | (G.subgame M x').IsEquilibrium x} g →
        IsLeast {x | (G.subgame M' x').IsEquilibrium x} g' →
        ∀ (i : ι) (hi : i ∈ M), g ⟨i, hi⟩ ≤ g' ⟨i, hM hi⟩) := by
  obtain ⟨x', hx', h⟩ := theorem_4_2_3_feasible hG.cross hne hc husc
  exact ⟨x', hx', fun M => claim_4_2_3_supermodular hG M x', h⟩

/-- **Theorem 4.2.3** for quasisupermodular games with an arbitrary set of players, where `S` is a
product (Topkis, p. 184). -/
theorem theorem_4_2_3_quasi {G : Game ι X} (hG : G.IsQuasisupermodular) (hP : G.IsProduct)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    ∃ x', IsLeast G.S x' ∧ (∀ M : Set ι, (G.subgame M x').IsQuasisupermodular) ∧
    (∀ M : Set ι, (∃ g, IsGreatest {x | (G.subgame M x').IsEquilibrium x} g) ∧
      ∃ l, IsLeast {x | (G.subgame M x').IsEquilibrium x} l) ∧
    ∀ (M M' : Set ι) (hM : M ⊆ M') (g : ∀ i : M, X i) (g' : ∀ i : M', X i),
      (IsGreatest {x | (G.subgame M x').IsEquilibrium x} g →
        IsGreatest {x | (G.subgame M' x').IsEquilibrium x} g' →
        ∀ (i : ι) (hi : i ∈ M), g ⟨i, hi⟩ ≤ g' ⟨i, hM hi⟩) ∧
      (IsLeast {x | (G.subgame M x').IsEquilibrium x} g →
        IsLeast {x | (G.subgame M' x').IsEquilibrium x} g' →
        ∀ (i : ι) (hi : i ∈ M), g ⟨i, hi⟩ ≤ g' ⟨i, hM hi⟩) := by
  obtain ⟨x', hx'⟩ := (topology_isSubcomplete_of_isCompact hG.sublattice hc).exists_isLeast hne
  refine ⟨x', hx', fun M => claim_4_2_3_quasisupermodular hG M x',
    additionalPlayers_transfer (equilibria_family_quasi
      (G := fun M : Set ι => G.frozen M x') (frozen_cross_quasi hG.cross hx')
      (fun M => frozen_product hP M x') (fun M => ⟨x', hx'.1, fun _ _ => rfl⟩)
      (fun M => frozen_compact hc M x') fun M i x hx => ?_)⟩
  exact (husc i x (hx.mono (Game.frozen_feasible_subset G M x' i x))).mono
    (Game.frozen_feasible_subset G M x' i x)

/-- **Theorem 4.2.3** in the book's setting: strategies in `ℝ^{mᵢ}` (Topkis, p. 184). -/
theorem theorem_4_2_3_euclidean {ι : Type*} [DecidableEq ι] [Finite ι] {κ : ι → Type*}
    {G : Game ι fun i => κ i → ℝ} (hG : G.IsSupermodular) (hne : G.S.Nonempty)
    (hc : IsCompact G.S) (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    ∃ x', IsLeast G.S x' ∧ (∀ M : Set ι, (G.subgame M x').IsSupermodular) ∧
    (∀ M : Set ι, (∃ g, IsGreatest {x | (G.subgame M x').IsEquilibrium x} g) ∧
      ∃ l, IsLeast {x | (G.subgame M x').IsEquilibrium x} l) ∧
    ∀ (M M' : Set ι) (hM : M ⊆ M') (g : ∀ i : M, κ i → ℝ) (g' : ∀ i : M', κ i → ℝ),
      (IsGreatest {x | (G.subgame M x').IsEquilibrium x} g →
        IsGreatest {x | (G.subgame M' x').IsEquilibrium x} g' →
        ∀ (i : ι) (hi : i ∈ M), g ⟨i, hi⟩ ≤ g' ⟨i, hM hi⟩) ∧
      (IsLeast {x | (G.subgame M x').IsEquilibrium x} g →
        IsLeast {x | (G.subgame M' x').IsEquilibrium x} g' →
        ∀ (i : ι) (hi : i ∈ M), g ⟨i, hi⟩ ≤ g' ⟨i, hM hi⟩) :=
  theorem_4_2_3 hG hne hc husc

end Topkis.SupermodularGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The number of elements of a chain, and the iteration bounds of Section 4.3

Topkis, *Supermodularity and Complementarity*, pp. 187-188 and 193. The bounds on the number of
iterations of Algorithms 4.3.1 and 4.3.2 use an upper bound `q` on the number of elements of the
chains in a set (`ChainBound`); the smallest such `q` is `IsChainNumber`.

* The chains in a product: `claim_4_3_product_chainBound`, `claim_4_3_product_chainNumber`.
* The bounds and what happens to them when one element is added to `Sᵢ`.
* The remark on p. 188 that `q ^ n` bounds the number of feasible joint strategies is false if `q`
  bounds the chains in `Sᵢ` only: `claim_4_3_1_strategies_bound_printed_false`.
-/

namespace Topkis.SupermodularGames

/-- `q` is an upper bound on the number of elements in any chain contained in `A`. -/
def ChainBound {α : Type*} [LE α] (A : Set α) (q : ℕ) : Prop :=
  ∀ C ⊆ A, IsChain (· ≤ ·) C → C.encard ≤ q

/-- `q` is the largest number of elements of a chain contained in `A`. -/
def IsChainNumber {α : Type*} [LE α] (A : Set α) (q : ℕ) : Prop :=
  ChainBound A q ∧ ∃ C ⊆ A, IsChain (· ≤ ·) C ∧ C.encard = q

/-- A chain bound holds for subsets. -/
theorem ChainBound.mono {α : Type*} [LE α] {A B : Set α} {q : ℕ} (h : ChainBound B q)
    (hAB : A ⊆ B) : ChainBound A q := fun C hC => h C (hC.trans hAB)

/-- The number of elements of a set bounds the number of elements of its chains. -/
theorem chainBound_of_encard_le {α : Type*} [LE α] {A : Set α} {q : ℕ} (h : A.encard ≤ q) :
    ChainBound A q := fun _ hC _ => (Set.encard_le_encard hC).trans h

/-- A chain bound of a nonempty set is positive. -/
theorem ChainBound.pos {α : Type*} [Preorder α] {A : Set α} {q : ℕ} (h : ChainBound A q)
    (hA : A.Nonempty) : 1 ≤ q := by
  obtain ⟨a, ha⟩ := hA
  have := h {a} (Set.singleton_subset_iff.2 ha) (Set.subsingleton_singleton.isChain)
  rw [Set.encard_singleton] at this
  exact_mod_cast this

/-- A finite set has a chain number. -/
theorem exists_isChainNumber {α : Type*} [LE α] {A : Set α} (hA : A.Finite) :
    ∃ q, IsChainNumber A q := by
  obtain ⟨C, hC, h1, h2⟩ := Set.exists_eq_chainHeight_of_finite A (· ≤ ·) hA
  have h3 := (hA.subset hC).cast_ncard_eq
  refine ⟨C.ncard, fun D hD hD' => ?_, C, hC, h2, h3.symm⟩
  rw [h3, h1]
  exact Set.encard_le_chainHeight_of_isChain A D hD hD'

/-- The chain number is the least chain bound. -/
theorem IsChainNumber.le {α : Type*} [LE α] {A : Set α} {q r : ℕ} (h : IsChainNumber A q)
    (hr : ChainBound A r) : q ≤ r := by
  obtain ⟨C, hC, h1, h2⟩ := h.2
  have := hr C hC h1
  rw [h2] at this
  exact_mod_cast this

/-- If the chains in each `Aᵢ` have at most `qᵢ` elements, then the chains in the direct product
have at most `∑ᵢ (qᵢ - 1) + 1` elements (Topkis, p. 193). -/
theorem claim_4_3_product_chainBound {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PartialOrder (X i)] {A : ∀ i, Set (X i)} {q : ι → ℕ} (h : ∀ i, ChainBound (A i) (q i)) :
    ChainBound (Set.univ.pi A) (∑ i, (q i - 1) + 1) := by
  classical
  intro C hC hch
  rcases C.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · simp
  let P : ∀ i, Set (X i) := fun i => (fun x => x i) '' C
  have hP : ∀ i, (P i).Finite ∧ (P i).ncard ≤ q i := fun i => by
    refine Set.encard_le_coe_iff_finite_ncard_le.1 (h i _ ?_ ?_)
    · rintro _ ⟨x, hx, rfl⟩
      exact hC hx i trivial
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _
      rcases hch.total hx hy with h | h
      · exact Or.inl (h i)
      · exact Or.inr (h i)
  let r : (∀ i, X i) → ℕ := fun x => ∑ i, (P i ∩ {b | b < x i}).ncard
  have hlt : ∀ x ∈ C, ∀ y ∈ C, x < y → r x < r y := by
    intro x hx y _ hxy
    obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 hxy
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · exact Set.ncard_le_ncard (fun b hb => ⟨hb.1, lt_of_lt_of_le hb.2 (hle j)⟩)
        ((hP j).1.subset Set.inter_subset_left)
    · refine Set.ncard_lt_ncard ⟨fun b hb => ⟨hb.1, lt_trans hb.2 hi⟩, fun hs => ?_⟩
        ((hP i).1.subset Set.inter_subset_left)
      exact lt_irrefl _ (hs (⟨⟨x, hx, rfl⟩, hi⟩ : x i ∈ P i ∩ {b | b < y i})).2
  have hr : ∀ x ∈ C, r x ≤ ∑ i, (q i - 1) := fun x hx => by
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : (P i ∩ {b | b < x i}).ncard < (P i).ncard := by
      refine Set.ncard_lt_ncard ⟨Set.inter_subset_left, fun hs => ?_⟩ (hP i).1
      exact lt_irrefl _ (hs (⟨x, hx, rfl⟩ : x i ∈ P i)).2
    have h2 := (hP i).2
    omega
  have hinj : Set.InjOn r C := by
    intro x hx y hy hxy
    by_contra hne
    rcases hch.total hx hy with h | h
    · exact (hlt x hx y hy (lt_of_le_of_ne h hne)).ne hxy
    · exact (hlt y hy x hx (lt_of_le_of_ne h (Ne.symm hne))).ne' hxy
  have := Set.encard_le_encard_of_injOn (t := ↑(Finset.range (∑ i, (q i - 1) + 1)))
    (fun x hx => by simpa [Nat.lt_succ_iff] using hr x hx) hinj
  rwa [Set.encard_coe_eq_coe_finsetCard, Finset.card_range] at this

/-- Finite nonempty chains `Cᵢ` give a chain with `∑ᵢ (|Cᵢ| - 1) + 1` elements in their product. -/
theorem chain_exists_product {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, PartialOrder (X i)]
    (n : ℕ) : ∀ C : ∀ i, Finset (X i), (∀ i, (C i).Nonempty) →
      (∀ i, IsChain (· ≤ ·) (C i : Set (X i))) → ∑ i, ((C i).card - 1) = n →
      ∃ D : Finset (∀ i, X i), (∀ x ∈ D, ∀ i, x i ∈ C i) ∧
        IsChain (· ≤ ·) (D : Set (∀ i, X i)) ∧ D.card = n + 1 := by
  classical
  induction n with
  | zero =>
    intro C hne _ _
    choose c hc using hne
    refine ⟨{c}, fun x hx => ?_, ?_, by simp⟩
    · rw [Finset.mem_singleton.1 hx]; exact hc
    · rw [Finset.coe_singleton]; exact Set.subsingleton_singleton.isChain
  | succ n ih =>
    intro C hne hch hsum
    have htop : ∀ i, ∃ t ∈ C i, ∀ x ∈ C i, x ≤ t := fun i => by
      obtain ⟨t, ht⟩ := (C i).exists_maximal (hne i)
      refine ⟨t, ht.1, fun x hx => ?_⟩
      rcases (hch i).total (Finset.mem_coe.2 hx) (Finset.mem_coe.2 ht.1) with h | h
      · exact h
      · exact ht.2 hx h
    choose t ht htop using htop
    obtain ⟨i, hi⟩ : ∃ i, 0 < (C i).card - 1 := by
      by_contra hcon
      push Not at hcon
      have : ∑ i, ((C i).card - 1) = 0 :=
        Finset.sum_eq_zero fun i _ => Nat.le_zero.1 (hcon i)
      omega
    have hcard : ((C i).erase (t i)).card = (C i).card - 1 := Finset.card_erase_of_mem (ht i)
    have hsub : ∀ j, Function.update C i ((C i).erase (t i)) j ⊆ C j := fun j => by
      by_cases hj : j = i
      · subst hj; simpa using Finset.erase_subset _ _
      · simp [hj]
    obtain ⟨D, hD, hDch, hDcard⟩ := ih (Function.update C i ((C i).erase (t i))) (fun j => by
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self, ← Finset.card_pos]
          omega
        · simpa [hj] using hne j) (fun j => (hch j).mono (Finset.coe_subset.2 (hsub j))) (by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum ⊢
        have : ∑ j ∈ Finset.univ.erase i,
            ((Function.update C i ((C i).erase (t i)) j).card - 1) =
            ∑ j ∈ Finset.univ.erase i, ((C j).card - 1) :=
          Finset.sum_congr rfl fun j hj => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [this, Function.update_self]
        omega)
    have hle : ∀ x ∈ D, x ≤ t := fun x hx j => htop j _ (hsub j (hD x hx j))
    have hnot : t ∉ D := fun h => by simpa using hD t h i
    refine ⟨insert t D, fun x hx j => ?_, ?_, by rw [Finset.card_insert_of_notMem hnot, hDcard]⟩
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ht j
      · exact hsub j (hD x hx j)
    · rw [Finset.coe_insert]
      exact hDch.insert fun x hx _ => Or.inr (hle x hx)

/-- The bound `∑ᵢ (qᵢ - 1) + 1` is attained: it is the largest number of elements of a chain in the
direct product if each `qᵢ` is that of the nonempty set `Aᵢ`. -/
theorem claim_4_3_product_chainNumber {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PartialOrder (X i)] {A : ∀ i, Set (X i)} {q : ι → ℕ} (hA : ∀ i, (A i).Nonempty)
    (h : ∀ i, IsChainNumber (A i) (q i)) :
    IsChainNumber (Set.univ.pi A) (∑ i, (q i - 1) + 1) := by
  classical
  refine ⟨claim_4_3_product_chainBound fun i => (h i).1, ?_⟩
  choose C hC hch hq using fun i => (h i).2
  have hfin : ∀ i, (C i).Finite := fun i => Set.finite_of_encard_eq_coe (hq i)
  have hcard : ∀ i, (hfin i).toFinset.card = q i := fun i => by
    have := (hfin i).encard_eq_coe_toFinset_card
    rw [hq i] at this
    exact_mod_cast this.symm
  obtain ⟨D, hD, hDch, hDcard⟩ := chain_exists_product (∑ i, (q i - 1))
    (fun i => (hfin i).toFinset) (fun i => by
      rw [← Finset.card_pos, hcard i]
      exact (h i).1.pos (hA i))
    (fun i => by simpa using hch i) (by simp only [hcard])
  refine ⟨D, fun x hx i _ => hC i ((hfin i).mem_toFinset.1 (hD x hx i)), hDch, ?_⟩
  rw [Set.encard_coe_eq_coe_finsetCard, hDcard]

/-- Adding one element to a set increases its chain number by `0` or `1`. -/
theorem claim_4_3_chainNumber_insert {α : Type*} [LE α] {A : Set α} {a : α} {q r : ℕ}
    (hq : IsChainNumber A q) (hr : IsChainNumber (insert a A) r) : r = q ∨ r = q + 1 := by
  have h1 : q ≤ r := hq.le (hr.1.mono (Set.subset_insert a A))
  have h2 : r ≤ q + 1 := by
    obtain ⟨C, hC, hch, hc⟩ := hr.2
    have h3 := hq.1 (C \ {a}) (fun x hx => (hC hx.1).resolve_left hx.2) (hch.mono Set.sdiff_subset)
    have h4 : C.encard ≤ (C \ {a}).encard + 1 :=
      (Set.encard_le_encard fun x hx => (em (x = a)).imp id fun h => ⟨hx, h⟩).trans
        (Set.encard_insert_le _ a)
    rw [hc] at h4
    have h5 := h4.trans (add_le_add_left h3 1)
    exact_mod_cast h5
  omega

/-- The bound of Theorem 4.3.1(d) on the number of iterations of step (b) of Algorithm 4.3.1. -/
def roundRobinBound (n : ℕ) (q : Fin n → ℕ) : ℤ :=
  ((n : ℤ) - 1) * (∑ i, (q i : ℤ)) - (n : ℤ) ^ 2 + n + 1

/-- The two forms of the bound: `(n - 1) ∑ᵢ (qᵢ - 1) + 1` (Topkis, p. 188). -/
theorem claim_4_3_1_bound_forms (n : ℕ) (q : Fin n → ℕ) :
    roundRobinBound n q = ((n : ℤ) - 1) * (∑ i, ((q i : ℤ) - 1)) + 1 := by
  rw [roundRobinBound, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- If `qᵢ = q` for each player, then the bound is `(n² - n) (q - 1) + 1` (Topkis, p. 188). -/
theorem claim_4_3_1_bound_const (n q : ℕ) :
    roundRobinBound n (fun _ => q) = ((n : ℤ) ^ 2 - n) * ((q : ℤ) - 1) + 1 := by
  rw [claim_4_3_1_bound_forms]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Adding one element to `Sₕ` adds `∏_{i ≠ h} |Sᵢ|` elements to the finite set `S = ×ᵢ Sᵢ`
(Topkis, pp. 188 and 193). -/
theorem claim_4_3_add_element_card {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    {A : ∀ i, Set (X i)} (hA : ∀ i, (A i).Finite) {h : ι} {a : X h} (ha : a ∉ A h) :
    (Set.univ.pi (Function.update A h (insert a (A h)))).ncard =
      (Set.univ.pi A).ncard + ∏ i ∈ Finset.univ.erase h, (A i).ncard := by
  have key : ∀ B : ∀ i, Set (X i), (Set.univ.pi B).ncard = ∏ i, (B i).ncard := fun B => by
    simp only [Set.ncard_def, Set.encard_pi_eq_prod_encard]
    exact map_prod ENat.toNatHom _ _
  rw [key, key, ← Finset.mul_prod_erase _ _ (Finset.mem_univ h),
    ← Finset.mul_prod_erase (a := h) Finset.univ (fun i => (A i).ncard) (Finset.mem_univ h)]
  have : ∏ i ∈ Finset.univ.erase h, (Function.update A h (insert a (A h)) i).ncard =
      ∏ i ∈ Finset.univ.erase h, (A i).ncard :=
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [this, Function.update_self, Set.ncard_insert_of_notMem ha (hA h)]
  ring

/-- Adding one element to `Sₕ` increases the bound of Theorem 4.3.1(d) by `n - 1` or by `0`
(Topkis, p. 188). Here `qᵢ` is the largest number of elements of a chain in `Sᵢ`. -/
theorem claim_4_3_1_bound_add_element {n : ℕ} {X : Fin n → Type*} [∀ i, LE (X i)]
    {A : ∀ i, Set (X i)} {q : Fin n → ℕ} {h : Fin n} {a : X h} {r : ℕ}
    (hq : IsChainNumber (A h) (q h)) (hr : IsChainNumber (insert a (A h)) r) :
    roundRobinBound n (Function.update q h r) = roundRobinBound n q + ((n : ℤ) - 1) ∨
      roundRobinBound n (Function.update q h r) = roundRobinBound n q := by
  have hs : ∑ i, ((Function.update q h r i : ℕ) : ℤ) = (∑ i, (q i : ℤ)) - q h + r := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h),
      ← Finset.add_sum_erase (a := h) Finset.univ (fun i => (q i : ℤ)) (Finset.mem_univ h)]
    have : ∑ i ∈ Finset.univ.erase h, ((Function.update q h r i : ℕ) : ℤ) =
        ∑ i ∈ Finset.univ.erase h, (q i : ℤ) :=
      Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [this, Function.update_self]
    ring
  unfold roundRobinBound
  rw [hs]
  rcases claim_4_3_chainNumber_insert hq hr with h1 | h1
  · right; rw [h1]; ring
  · left; rw [h1]; push_cast; ring

/-- Adding one element to `Sₕ` increases the bound `q - 1` of Theorem 4.3.3(d) by `0` or by `1`
(Topkis, p. 193). Here `q` is the largest number of elements of a chain in `S = ×ᵢ Sᵢ`. -/
theorem claim_4_3_3_bound_add_element {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, PartialOrder (X i)] {A : ∀ i, Set (X i)} (hA : ∀ i, (A i).Finite)
    (hne : ∀ i, (A i).Nonempty) {h : ι} {a : X h} {q r : ℕ}
    (hq : IsChainNumber (Set.univ.pi A) q)
    (hr : IsChainNumber (Set.univ.pi (Function.update A h (insert a (A h)))) r) :
    r - 1 = q - 1 ∨ r - 1 = q - 1 + 1 := by
  cases nonempty_fintype ι
  choose c hc using fun i => exists_isChainNumber (hA i)
  obtain ⟨d, hd⟩ := exists_isChainNumber ((hA h).insert a)
  have h1 := claim_4_3_product_chainNumber hne hc
  have h2 : IsChainNumber (Set.univ.pi (Function.update A h (insert a (A h))))
      (∑ i, (Function.update c h d i - 1) + 1) := by
    refine claim_4_3_product_chainNumber (fun i => ?_) fun i => ?_
    · by_cases hi : i = h
      · subst hi; simp
      · simpa [hi] using hne i
    · by_cases hi : i = h
      · subst hi; simpa using hd
      · simpa [hi] using hc i
  have h3 : q = ∑ i, (c i - 1) + 1 := le_antisymm (hq.le h1.1) (h1.le hq.1)
  have h4 : r = ∑ i, (Function.update c h d i - 1) + 1 := le_antisymm (hr.le h2.1) (h2.le hr.1)
  have h5 : ∑ i ∈ Finset.univ.erase h, (Function.update c h d i - 1) =
      ∑ i ∈ Finset.univ.erase h, (c i - 1) :=
    Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h), h5, Function.update_self] at h4
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h)] at h3
  have h6 := (hc h).1.pos (hne h)
  rcases claim_4_3_chainNumber_insert (hc h) hd with h7 | h7 <;> omega

/-- Both cases occur: adding `1` to `{0}` increases the largest number of elements of a chain, and
adding `(0, 1)` to `{(0, 0), (1, 0), (1, 1)}` does not. All four sets are sublattices. -/
theorem claim_4_3_add_element_cases :
    (IsChainNumber ({0} : Set ℝ) 1 ∧ IsChainNumber (insert 1 {0} : Set ℝ) 2) ∧
    IsChainNumber ({(0, 0), (1, 0), (1, 1)} : Set (ℝ × ℝ)) 3 ∧
      IsChainNumber (insert (0, 1) {(0, 0), (1, 0), (1, 1)} : Set (ℝ × ℝ)) 3 := by
  have hch : IsChain (· ≤ ·) ({(0, 0), (1, 0), (1, 1)} : Set (ℝ × ℝ)) := by
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) _ <;> simp
  have hcard : ({(0, 0), (1, 0), (1, 1)} : Set (ℝ × ℝ)).encard = 3 := by
    rw [Set.encard_insert_of_notMem (by simp), Set.encard_pair (by simp)]
    norm_num
  have h01 : ((insert 1 {0} : Set ℝ)).encard = 2 := Set.encard_pair one_ne_zero
  refine ⟨⟨⟨chainBound_of_encard_le (by simp), _, subset_rfl,
    Set.subsingleton_singleton.isChain, by simp⟩, chainBound_of_encard_le h01.le, _, subset_rfl,
    fun x _ y _ _ => le_total x y, h01⟩, ⟨chainBound_of_encard_le hcard.le, _, subset_rfl, hch,
    hcard⟩, fun C hC hC' => ?_, _, Set.subset_insert _ _, hch, hcard⟩
  by_cases h : ((0, 1) : ℝ × ℝ) ∈ C
  · have h2 : C ⊆ {(0, 1), (0, 0), (1, 1)} := fun x hx => by
      rcases hC hx with rfl | rfl | rfl | rfl
      · simp
      · simp
      · exfalso
        rcases hC'.total h hx with h3 | h3
        · exact absurd h3.2 (by norm_num)
        · exact absurd h3.1 (by norm_num)
      · simp
    refine (Set.encard_le_encard h2).trans ?_
    rw [Set.encard_insert_of_notMem (by simp), Set.encard_pair (by simp)]
    norm_num
  · exact (Set.encard_le_encard fun x hx => (hC hx).resolve_left fun h' => h (h' ▸ hx)).trans
      hcard.le

/-- If each `Sᵢ` has at most `q` elements, then `S` has at most `q ^ n` elements: the corrected
remark on p. 188 of Topkis. -/
theorem claim_4_3_1_strategies_bound {n : ℕ} {X : Fin n → Type*} {S : Set (∀ i, X i)} {q : ℕ}
    (h : ∀ i, ((fun x : ∀ i, X i => x i) '' S).encard ≤ q) : S.encard ≤ q ^ n := by
  have h1 : S ⊆ Set.univ.pi fun i => (fun x : ∀ i, X i => x i) '' S := fun x hx i _ => ⟨x, hx, rfl⟩
  refine (Set.encard_le_encard h1).trans ?_
  rw [Set.encard_pi_eq_prod_encard]
  refine (Finset.prod_le_prod fun i _ => h i).trans ?_
  simp

/-- The two-element set `{0, 1}` has chain number `2`. -/
theorem chain_zero_one : IsChainNumber ({0, 1} : Set ℝ) 2 :=
  ⟨chainBound_of_encard_le (Set.encard_pair zero_ne_one).le, _, subset_rfl,
    fun x _ y _ _ => le_total x y, Set.encard_pair zero_ne_one⟩

/-- On p. 188 `q ^ n` is called an upper bound on the number of feasible joint strategies when `q`
bounds the number of elements of the chains in each `Sᵢ` and `S = ×ᵢ Sᵢ` is finite. This is false:
for `Sᵢ = {0, 1}²` the chains have at most `q = 3` elements, but `S` has `4 ^ n` elements. -/
theorem claim_4_3_1_strategies_bound_printed_false (n : ℕ) (hn : 1 ≤ n) :
    ∃ A : Fin n → Set (Fin 2 → ℝ), (∀ i, ChainBound (A i) 3) ∧ (Set.univ.pi A).encard = 4 ^ n ∧
      (3 : ℕ∞) ^ n < (Set.univ.pi A).encard := by
  have h1 : (Set.univ.pi fun _ : Fin 2 => ({0, 1} : Set ℝ)).encard = 4 := by
    rw [Set.encard_pi_eq_prod_encard, Fin.prod_univ_two, Set.encard_pair zero_ne_one]
    norm_num
  have h2 : (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin 2 => ({0, 1} : Set ℝ)).encard =
      4 ^ n := by
    rw [Set.encard_pi_eq_prod_encard]
    simp [h1]
  refine ⟨fun _ => Set.univ.pi fun _ : Fin 2 => {0, 1}, fun _ => ?_, h2, ?_⟩
  · simpa using claim_4_3_product_chainBound (ι := Fin 2) fun _ => chain_zero_one.1
  · rw [h2]
    exact_mod_cast Nat.pow_lt_pow_left (by norm_num : 3 < 4) (by omega)

/-- The bound `∑ᵢ (qᵢ - 1)` on the number of iterations of Algorithm 4.3.2 is proportional to the
number of players if `qᵢ = q` for each `i` (Topkis, p. 193). -/
theorem claim_4_3_3_bound_const (n q : ℕ) : ∑ _i : Fin n, (q - 1) = n * (q - 1) := by simp

/-- If `S` is a set of integer vectors `z` with `aⱼ ≤ zⱼ ≤ bⱼ`, then each chain in `S` has at most
`∑ⱼ (bⱼ - aⱼ) + 1` elements, and `S` can have as many as `∏ⱼ (bⱼ - aⱼ + 1)` elements: the set of all
such vectors does, and no other such `S` has more (Topkis, p. 193). -/
theorem claim_4_3_integer_box {m : ℕ} {a b : Fin m → ℤ} (hab : a ≤ b) :
    let B : Set (Fin m → ℝ) := {z | ∀ j, ∃ w : ℤ, z j = w ∧ a j ≤ w ∧ w ≤ b j}
    (∀ S ⊆ B, ∀ C ⊆ S, IsChain (· ≤ ·) C →
      C.Finite ∧ (C.ncard : ℤ) ≤ ∑ j, (b j - a j) + 1) ∧
    (B.ncard : ℤ) = ∏ j, (b j - a j + 1) ∧ ∀ S ⊆ B, S.ncard ≤ B.ncard := by
  intro B
  let A : Fin m → Set ℝ := fun j => (fun w : ℤ => (w : ℝ)) '' (Finset.Icc (a j) (b j) : Set ℤ)
  have hB : B = Set.univ.pi A := by
    ext z
    simp only [B, A, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_image, Finset.coe_Icc,
      Set.mem_Icc]
    exact forall_congr' fun j => exists_congr fun w =>
      ⟨fun h => ⟨h.2, h.1.symm⟩, fun h => ⟨h.2.symm, h.1⟩⟩
  have hA : ∀ j, (A j).encard = ((b j + 1 - a j).toNat : ℕ) := fun j => by
    rw [Set.InjOn.encard_image Int.cast_injective.injOn, Set.encard_coe_eq_coe_finsetCard,
      Int.card_Icc]
  have hz : ∀ j, (((b j + 1 - a j).toNat : ℕ) : ℤ) = b j - a j + 1 := fun j => by
    have := hab j
    rw [Int.toNat_of_nonneg (by linarith)]
    ring
  have hcard : B.encard = ((∏ j, (b j + 1 - a j).toNat : ℕ) : ℕ∞) := by
    rw [hB, Set.encard_pi_eq_prod_encard]
    simp only [hA]
    exact (map_prod (Nat.castRingHom ℕ∞) _ _).symm
  have hfin : B.Finite := Set.finite_of_encard_eq_coe hcard
  refine ⟨fun S hS C hC hch => ⟨hfin.subset (hC.trans hS), ?_⟩, ?_, fun S hS =>
    Set.ncard_le_ncard hS hfin⟩
  · have h1 := claim_4_3_product_chainBound (fun j => chainBound_of_encard_le (hA j).le) C
      (by rw [← hB]; exact hC.trans hS) hch
    have h2 := (Set.encard_le_coe_iff_finite_ncard_le.1 h1).2
    have h3 : ((∑ j, ((b j + 1 - a j).toNat - 1) + 1 : ℕ) : ℤ) = ∑ j, (b j - a j) + 1 := by
      rw [Nat.cast_add, Nat.cast_sum, Nat.cast_one]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have h4 : a j ≤ b j := hab j
      omega
    rw [← h3]
    exact_mod_cast h2
  · rw [Set.ncard_def, hcard, ENat.toNat_natCast, Nat.cast_prod]
    exact Finset.prod_congr rfl fun j _ => hz j

end Topkis.SupermodularGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Tools for the algorithms of Section 4.3

Topkis, *Supermodularity and Complementarity*, pp. 186-189 and 195.

* `leastOf`: the least element of a set, if there is one. "Otherwise, stop" is the value `none`.
* `Game.reversed`: the same game with the reversed order on the strategies, used for the algorithms
  that start at the greatest element of `S`.
* `algorithm_monotone_limit`: an increasing sequence in a compact set converges.
* The remark on p. 188 that `Sᵢ(x₋ᵢ)` and `S(x)` are lower semicontinuous if `S` is finite or a
  product.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

/-! ### Least elements -/

open Classical in
/-- The least element of `A`, or `none` if `A` has no least element. -/
noncomputable def leastOf {α : Type*} [LE α] (A : Set α) : Option α :=
  if h : ∃ a, IsLeast A a then some h.choose else none

/-- The value of `leastOf` is the least element. -/
theorem leastOf_eq_some {α : Type*} [PartialOrder α] {A : Set α} {a : α} :
    leastOf A = some a ↔ IsLeast A a := by
  unfold leastOf
  split_ifs with h
  · rw [Option.some_inj]
    exact ⟨fun h1 => h1 ▸ h.choose_spec, fun h1 => h.choose_spec.unique h1⟩
  · exact ⟨fun h1 => by simp at h1, fun h1 => (h ⟨a, h1⟩).elim⟩

/-- `leastOf` is `none` exactly when there is no least element. -/
theorem leastOf_eq_none {α : Type*} [LE α] {A : Set α} :
    leastOf A = none ↔ ¬ ∃ a, IsLeast A a := by
  unfold leastOf
  split_ifs with h <;> simp [h]

/-- If `a` is the only maximizer of `f` on `A`, then it is the least maximizer. -/
theorem isLeast_argmaxOn_of_greatest {α : Type*} [PartialOrder α] {f : α → ℝ} {A : Set α} {a : α}
    (ha : a ∈ A) (h : ∀ y ∈ A, y ≠ a → f y < f a) : IsLeast (argmaxOn f A) a := by
  refine ⟨⟨ha, fun y hy => ?_⟩, fun y hy => ?_⟩
  · by_cases hya : y = a
    · rw [hya]
    · exact (h y hy hya).le
  · by_cases hya : y = a
    · exact hya.ge
    · exact absurd (hy.2 a ha) (not_le.2 (h y hy.1 hya))

/-! ### The game with the reversed order -/

/-- The game with the reversed order on the strategies of each player. -/
def Game.reversed {ι : Type*} {X : ι → Type*} (G : Game ι X) : Game ι fun i => (X i)ᵒᵈ :=
  ⟨G.S, G.f⟩

/-- The ordinal condition at feasible points is preserved when the order is reversed. -/
theorem Game.IsCrossQuasisupermodular.reversed {ι : Type*} {X : ι → Type*}
    [∀ i, Lattice (X i)] {G : Game ι X} (h : G.IsCrossQuasisupermodular G) :
    G.reversed.IsCrossQuasisupermodular G.reversed := by
  refine ⟨fun a ha b hb => ⟨(h.inducedLE ha hb).2, (h.inducedLE ha hb).1⟩,
    fun i (p : ∀ i, X i) hp (q : ∀ i, X i) hq hpq => ?_⟩
  have h1 := h.payoff i q hq p hp hpq
  have e1 : (q ⊓ p : ∀ i, X i) = p ⊓ q := inf_comm _ _
  have e2 : (q ⊔ p : ∀ i, X i) = p ⊔ q := sup_comm _ _
  rw [e1, e2] at h1
  change (G.f i (p ⊔ q : ∀ i, X i) ≤ G.f i p → G.f i q ≤ G.f i (p ⊓ q : ∀ i, X i)) ∧
    (G.f i (p ⊔ q : ∀ i, X i) < G.f i p → G.f i q < G.f i (p ⊓ q : ∀ i, X i))
  exact ⟨fun h2 => not_lt.1 fun h3 => absurd h2 (not_le.2 (h1.2 h3)),
    fun h2 => not_le.1 fun h3 => absurd h2 (not_lt.2 (h1.1 h3))⟩

/-- The condition of a supermodular game at feasible points is preserved when the order is
reversed. -/
theorem Game.IsCrossSupermodular.reversed {ι : Type*} {X : ι → Type*}
    [∀ i, Lattice (X i)] {G : Game ι X} (h : G.IsCrossSupermodular G) :
    G.reversed.IsCrossSupermodular G.reversed := by
  refine ⟨fun a ha b hb => ⟨(h.inducedLE ha hb).2, (h.inducedLE ha hb).1⟩,
    fun i (p : ∀ i, X i) hp (q : ∀ i, X i) hq hpq => ?_⟩
  have h1 := h.payoff i q hq p hp hpq
  have e1 : (q ⊓ p : ∀ i, X i) = p ⊓ q := inf_comm _ _
  have e2 : (q ⊔ p : ∀ i, X i) = p ⊔ q := sup_comm _ _
  rw [e1, e2] at h1
  change G.f i p + G.f i q ≤ G.f i (p ⊔ q : ∀ i, X i) + G.f i (p ⊓ q : ∀ i, X i)
  linarith

/-! ### Limits and semicontinuity -/

/-- An increasing sequence in a compact set converges to a point of the set, which is its least
upper bound (Topkis, p. 187). -/
theorem algorithm_monotone_limit {α : Type*} [PartialOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] {S : Set α} (hS : IsCompact S) {u : ℕ → α} (hu : Monotone u)
    (huS : ∀ k, u k ∈ S) :
    ∃ x ∈ S, Filter.Tendsto u Filter.atTop (nhds x) ∧ IsLUB (Set.range u) x := by
  have key : ∀ x, MapClusterPt x Filter.atTop u → IsLUB (Set.range u) x := by
    intro x hx
    refine ⟨?_, fun b hb => ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact isClosed_Ici.mem_of_mapClusterPt hx
        ((Filter.eventually_ge_atTop k).mono fun m hm => hu hm)
    · exact isClosed_Iic.mem_of_mapClusterPt hx (Filter.Eventually.of_forall fun m => hb ⟨m, rfl⟩)
  obtain ⟨x, hx, hxc⟩ := hS.exists_mapClusterPt (f := Filter.atTop) (u := u)
    (Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.Eventually.of_forall huS)))
  exact ⟨x, hx, hS.tendsto_nhds_of_unique_mapClusterPt (Filter.Eventually.of_forall huS)
    fun y _ hy => (key y hy).unique (key x hxc), key x hxc⟩

/-- Continuity of `fᵢ` on `S` gives upper semicontinuity in the own strategy, so the hypotheses of
Theorems 4.3.2 and 4.3.4 are stronger than those of Theorems 4.2.1, 4.3.1 and 4.3.3
(Topkis, pp. 189 and 193). -/
theorem claim_4_3_continuous_usc {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {G : Game ι X} (hf : ∀ i, ContinuousOn (G.f i) G.S) (i : ι)
    (x : ∀ i, X i) :
    UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x) :=
  ((hf i).comp (continuous_const.update i continuous_id).continuousOn
    fun _ hy => hy).upperSemicontinuousOn

/-- If `S` is finite, then each `Sᵢ(x₋ᵢ)` is a lower semicontinuous correspondence on `S₋ᵢ` and
`S(x)` is a lower semicontinuous correspondence on `S` (Topkis, pp. 188-189). -/
theorem claim_4_3_finite_lsc {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, T1Space (X i)] {G : Game ι X} (hfin : G.S.Finite) :
    (∀ i, IsLscCorrOn (G.feasible i) (G.others i)) ∧ IsLscCorrOn G.responses G.S := by
  classical
  refine ⟨fun i u hu x hx hux z hz => ?_, fun u hu x hx hux z hz => ?_⟩
  · let r : (∀ i, X i) → ∀ j : {j // j ≠ i}, X j := fun y j => y j
    have hr : Continuous r := continuous_pi fun j => continuous_apply _
    have hF : (r '' G.S).Finite := hfin.image r
    have hmem : ∀ k, r (u k) ∈ r '' G.S := fun k => by
      obtain ⟨y, hy, h⟩ := (claim_4_1_others_projection G i (u k)).1 (hu k)
      exact ⟨y, hy, funext fun j => h j j.2⟩
    have h1 : ∀ᶠ k in Filter.atTop, r (u k) ∉ r '' G.S \ {r x} :=
      ((hr.tendsto x).comp hux).eventually
        ((hF.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds
          fun h => h.2 (Set.mem_singleton _))
    have h2 : ∀ᶠ k in Filter.atTop, G.feasible i (u k) = G.feasible i x := h1.mono fun k hk => by
      have h3 : r (u k) = r x := by
        by_contra h
        exact hk ⟨hmem k, h⟩
      exact Game.feasible_congr G fun j hj => congrFun h3 ⟨j, hj⟩
    choose c hc using hu
    refine ⟨fun k => if G.feasible i (u k) = G.feasible i x then z else c k, fun k => ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · rw [h]; exact hz
      · exact hc k
    · refine tendsto_const_nhds.congr' (h2.mono fun k hk => ?_)
      simp [hk]
  · have h1 : ∀ᶠ k in Filter.atTop, u k ∉ G.S \ {x} := hux.eventually
      ((hfin.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds
        fun h => h.2 (Set.mem_singleton _))
    refine ⟨fun k => if u k = x then z else u k, fun k => ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · rw [h]; exact hz
      · exact Game.self_mem_responses (hu k)
    · refine tendsto_const_nhds.congr' (h1.mono fun k hk => ?_)
      have : u k = x := by
        by_contra h
        exact hk ⟨hu k, h⟩
      simp [this]

/-- If `S = ×ᵢ Sᵢ`, then `S(x)` is a lower semicontinuous correspondence on `S`
(Topkis, pp. 188-189). For `Sᵢ(x₋ᵢ)` see `claim_4_2_product_lsc`. -/
theorem claim_4_3_product_responses_lsc {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {G : Game ι X} (hP : G.IsProduct) :
    IsLscCorrOn G.responses G.S := by
  intro u hu x hx _ z hz
  refine ⟨fun _ => z, fun k => ?_, tendsto_const_nhds⟩
  rw [hP.responses_eq (hu k)]
  rwa [hP.responses_eq hx] at hz

/-- A continuous function on a finite set: the payoff functions are continuous on a finite `S`. -/
theorem claim_4_3_finite_continuous {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, T1Space (X i)] {G : Game ι X} (hfin : G.S.Finite) (i : ι) :
    ContinuousOn (G.f i) G.S := hfin.continuousOn _

end Topkis.SupermodularGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Algorithm 4.3.1 (round-robin optimization): definition and general facts

Topkis, *Supermodularity and Complementarity*, pp. 185-188.

`G.roundRobin k i` is the joint strategy `x^{k,i}` of Algorithm 4.3.1, or `none` if the algorithm
has stopped. The players are `Fin n`, so player `i + 1` of the book is `⟨i, _⟩`. The step from
`x^{k,i}` to `x^{k,i+1}` is iteration `k n + i + 1` of step (b).

* `Game.GeneratesRoundRobin G x`: the algorithm does not stop and generates `x`.
* `roundRobinIterate x t`: the joint strategy after `t` iterations of step (b).
* `Game.IsBestReplyRun G x`: like the algorithm, but with any feasible start and any best response.

Several facts hold for each run in which the joint strategies increase, whatever best responses are
chosen; this is used for the remark on p. 195.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

variable {n : ℕ} {X : Fin n → Type*}

namespace Game

/-- **Algorithm 4.3.1** (Topkis, p. 186). Step (a): `x^{0,0}` is the least element of `S`. Step (b):
`x^{k,i+1}` is `x^{k,i}` with the strategy of the next player replaced by the least best response.
Step (c): `x^{k+1,0} = x^{k,n}`. The value is `none` once the algorithm has stopped, and for
`i > n`. -/
noncomputable def roundRobin [∀ i, PartialOrder (X i)] (G : Game (Fin n) X) :
    ℕ → ℕ → Option (∀ i, X i)
  | 0, 0 => leastOf G.S
  | k + 1, 0 => G.roundRobin k n
  | k, i + 1 =>
    if h : i < n then
      (G.roundRobin k i).bind fun x =>
        (leastOf (G.bestResponse ⟨i, h⟩ x)).map (Function.update x ⟨i, h⟩)
    else none
termination_by k i => (k, i)

/-- Algorithm 4.3.1 does not stop and generates the joint strategies `x k i`, `0 ≤ i ≤ n`. -/
def GeneratesRoundRobin [∀ i, PartialOrder (X i)] (G : Game (Fin n) X)
    (x : ℕ → ℕ → ∀ i, X i) : Prop :=
  ∀ k i, i ≤ n → G.roundRobin k i = some (x k i)

/-- A run of round-robin optimization with any feasible start and any best responses. -/
structure IsBestReplyRun (G : Game (Fin n) X) (x : ℕ → ℕ → ∀ i, X i) : Prop where
  start : x 0 0 ∈ G.S
  best : ∀ k i, ∀ h : i < n, x k (i + 1) ⟨i, h⟩ ∈ G.bestResponse ⟨i, h⟩ (x k i)
  same : ∀ k i, i < n → ∀ j : Fin n, (j : ℕ) ≠ i → x k (i + 1) j = x k i j
  turn : ∀ k, x (k + 1) 0 = x k n

end Game

/-- The joint strategy after `t` iterations of step (b) of Algorithm 4.3.1. -/
def roundRobinIterate (x : ℕ → ℕ → ∀ i, X i) (t : ℕ) : ∀ i, X i := x (t / n) (t % n)

/-- Step (b) of Algorithm 4.3.1. -/
theorem roundRobin_succ [∀ i, PartialOrder (X i)] (G : Game (Fin n) X) (k i : ℕ) (h : i < n) :
    G.roundRobin k (i + 1) = (G.roundRobin k i).bind fun x =>
      (leastOf (G.bestResponse ⟨i, h⟩ x)).map (Function.update x ⟨i, h⟩) := by
  cases k <;> simp [Game.roundRobin, h]

/-- The steps of **Algorithm 4.3.1** (Topkis, p. 186) for a sequence that it generates. -/
theorem algorithm_4_3_1 [∀ i, PartialOrder (X i)] {G : Game (Fin n) X}
    {x : ℕ → ℕ → ∀ i, X i} : G.GeneratesRoundRobin x ↔
      IsLeast G.S (x 0 0) ∧
      (∀ k i, ∀ h : i < n, IsLeast (G.bestResponse ⟨i, h⟩ (x k i)) (x k (i + 1) ⟨i, h⟩) ∧
        ∀ j : Fin n, (j : ℕ) ≠ i → x k (i + 1) j = x k i j) ∧
      ∀ k, x (k + 1) 0 = x k n := by
  constructor
  · intro hx
    refine ⟨?_, fun k i h => ?_, fun k => ?_⟩
    · have := hx 0 0 (Nat.zero_le n)
      rw [Game.roundRobin] at this
      exact leastOf_eq_some.1 this
    · have h1 := hx k (i + 1) h
      rw [roundRobin_succ G k i h, hx k i h.le, Option.bind_some, Option.map_eq_some_iff] at h1
      obtain ⟨a, ha, h2⟩ := h1
      rw [← h2]
      refine ⟨by simpa using leastOf_eq_some.1 ha, fun j hj => ?_⟩
      rw [Function.update_of_ne]
      exact fun h' => hj (congrArg Fin.val h')
    · have h1 := hx (k + 1) 0 (Nat.zero_le n)
      rw [Game.roundRobin, hx k n le_rfl] at h1
      exact (Option.some_inj.1 h1).symm
  · rintro ⟨h0, hs, ht⟩ k
    induction k with
    | zero =>
      intro i
      induction i with
      | zero => intro _; rw [Game.roundRobin]; exact leastOf_eq_some.2 h0
      | succ i ih =>
        intro hi
        rw [roundRobin_succ G 0 i hi, ih (Nat.le_of_lt hi), Option.bind_some,
          leastOf_eq_some.2 (hs 0 i hi).1, Option.map_some, Option.some_inj]
        funext j
        by_cases hj : j = ⟨i, hi⟩
        · subst hj; simp
        · rw [Function.update_of_ne hj, (hs 0 i hi).2 j fun h => hj (Fin.ext h)]
    | succ k ihk =>
      intro i
      induction i with
      | zero => intro _; rw [Game.roundRobin, ihk n le_rfl, ht k]
      | succ i ih =>
        intro hi
        rw [roundRobin_succ G (k + 1) i hi, ih (Nat.le_of_lt hi), Option.bind_some,
          leastOf_eq_some.2 (hs (k + 1) i hi).1, Option.map_some, Option.some_inj]
        funext j
        by_cases hj : j = ⟨i, hi⟩
        · subst hj; simp
        · rw [Function.update_of_ne hj, (hs (k + 1) i hi).2 j fun h => hj (Fin.ext h)]

/-- When **Algorithm 4.3.1** stops (Topkis, p. 186): at step (a) if `S` has no least element, and
at step (b) if there is no least best response. -/
theorem algorithm_4_3_1_stops [∀ i, PartialOrder (X i)] {G : Game (Fin n) X} :
    (G.roundRobin 0 0 = none ↔ ¬ ∃ a, IsLeast G.S a) ∧
      ∀ k i, ∀ h : i < n, ∀ x, G.roundRobin k i = some x →
        (G.roundRobin k (i + 1) = none ↔ ¬ ∃ a, IsLeast (G.bestResponse ⟨i, h⟩ x) a) := by
  refine ⟨by rw [Game.roundRobin]; exact leastOf_eq_none, fun k i h x hx => ?_⟩
  rw [roundRobin_succ G k i h, hx, Option.bind_some, Option.map_eq_none_iff, leastOf_eq_none]

/-- A sequence generated by Algorithm 4.3.1 is a run with best responses. -/
theorem Game.GeneratesRoundRobin.run [∀ i, PartialOrder (X i)] {G : Game (Fin n) X}
    {x : ℕ → ℕ → ∀ i, X i} (hx : G.GeneratesRoundRobin x) : G.IsBestReplyRun x :=
  let h := algorithm_4_3_1.1 hx
  ⟨h.1.1, fun k i hi => (h.2.1 k i hi).1.1, fun k i hi => (h.2.1 k i hi).2, h.2.2⟩

/-- If there is a least feasible joint strategy and there are least best responses, then
Algorithm 4.3.1 does not stop. -/
theorem roundRobin_exists [∀ i, PartialOrder (X i)] {G : Game (Fin n) X}
    (h0 : ∃ a, IsLeast G.S a) (hl : ∀ i, ∀ x ∈ G.S, ∃ l, IsLeast (G.bestResponse i x) l) :
    ∃ x, G.GeneratesRoundRobin x := by
  have key : ∀ k i, i ≤ n → ∃ y ∈ G.S, G.roundRobin k i = some y := by
    have hstep : ∀ k i, i < n → (∃ y ∈ G.S, G.roundRobin k i = some y) →
        ∃ y ∈ G.S, G.roundRobin k (i + 1) = some y := by
      rintro k i hi ⟨y, hy, h⟩
      obtain ⟨l, hl'⟩ := hl ⟨i, hi⟩ y hy
      refine ⟨Function.update y ⟨i, hi⟩ l, hl'.1.1, ?_⟩
      rw [roundRobin_succ G k i hi, h, Option.bind_some, leastOf_eq_some.2 hl', Option.map_some]
    intro k
    induction k with
    | zero =>
      intro i
      induction i with
      | zero =>
        obtain ⟨a, ha⟩ := h0
        exact fun _ => ⟨a, ha.1, by rw [Game.roundRobin]; exact leastOf_eq_some.2 ha⟩
      | succ i ih => exact fun hi => hstep 0 i hi (ih (Nat.le_of_lt hi))
    | succ k ihk =>
      intro i
      induction i with
      | zero =>
        intro _
        obtain ⟨y, hy, h⟩ := ihk n le_rfl
        exact ⟨y, hy, by rw [Game.roundRobin, h]⟩
      | succ i ih => exact fun hi => hstep (k + 1) i hi (ih (Nat.le_of_lt hi))
  choose x _ hx using key
  obtain ⟨a, _⟩ := h0
  refine ⟨fun k i => if h : i ≤ n then x k i h else a, fun k i hi => ?_⟩
  simp only [hi, ↓reduceDIte]
  exact hx k i hi

/-! ### The iterations of step (b) as one sequence -/

/-- `x^{k,i}` is the joint strategy after `k n + i` iterations of step (b). -/
theorem roundRobinIterate_eq [NeZero n] {x : ℕ → ℕ → ∀ i, X i} (ht : ∀ k, x (k + 1) 0 = x k n)
    (k i : ℕ) (hi : i ≤ n) : roundRobinIterate x (k * n + i) = x k i := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  unfold roundRobinIterate
  rcases hi.eq_or_lt with rfl | hi
  · have h1 : k * i + i = i * (k + 1) := by ring
    rw [h1, Nat.mul_div_cancel_left _ hn, Nat.mul_mod_right, ht k]
  · have h1 : k * n + i = i + n * k := by ring
    rw [h1, Nat.add_mul_div_left _ _ hn, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hi,
      Nat.mod_eq_of_lt hi, Nat.zero_add]

/-- Iteration `t + 1` of step (b) goes from `x^{k,i}` to `x^{k,i+1}` with `k = t / n`,
`i = t % n`. -/
theorem roundRobinIterate_succ [NeZero n] {x : ℕ → ℕ → ∀ i, X i}
    (ht : ∀ k, x (k + 1) 0 = x k n) (t : ℕ) :
    roundRobinIterate x (t + 1) = x (t / n) (t % n + 1) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have h1 : t + 1 = t / n * n + (t % n + 1) := by
    have := Nat.div_add_mod t n
    rw [mul_comm] at this
    omega
  conv_lhs => rw [h1]
  exact roundRobinIterate_eq ht _ _ (Nat.mod_lt t hn)

/-- The iterations of step (b) in a run with best responses: iteration `t + 1` is for the player
with index `t % n`. -/
theorem roundRobinIterate_step [NeZero n] {G : Game (Fin n) X} {x : ℕ → ℕ → ∀ i, X i}
    (hx : G.IsBestReplyRun x) (t : ℕ) (i : Fin n) :
    ((i : ℕ) = t % n → roundRobinIterate x (t + 1) i ∈
        G.bestResponse i (roundRobinIterate x t)) ∧
      ((i : ℕ) ≠ t % n → roundRobinIterate x (t + 1) i = roundRobinIterate x t i) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [roundRobinIterate_succ hx.turn]
  refine ⟨fun h => ?_, fun h => hx.same _ _ (Nat.mod_lt t hn) i h⟩
  obtain rfl : i = ⟨t % n, Nat.mod_lt t hn⟩ := Fin.ext h
  exact hx.best _ _ _

/-- The iterations of step (b) of Algorithm 4.3.1 choose the least best response. -/
theorem roundRobinIterate_least [NeZero n] [∀ i, PartialOrder (X i)] {G : Game (Fin n) X}
    {x : ℕ → ℕ → ∀ i, X i} (hx : G.GeneratesRoundRobin x) (t : ℕ) (i : Fin n)
    (hi : (i : ℕ) = t % n) :
    IsLeast (G.bestResponse i (roundRobinIterate x t)) (roundRobinIterate x (t + 1) i) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [roundRobinIterate_succ hx.run.turn]
  obtain rfl : i = ⟨t % n, Nat.mod_lt t hn⟩ := Fin.ext hi
  exact ((algorithm_4_3_1.1 hx).2.1 _ _ (Nat.mod_lt t hn)).1

/-- All joint strategies in a run are feasible. -/
theorem roundRobinIterate_mem [NeZero n] {G : Game (Fin n) X} {x : ℕ → ℕ → ∀ i, X i}
    (hx : G.IsBestReplyRun x) (t : ℕ) : roundRobinIterate x t ∈ G.S := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  induction t with
  | zero =>
    have : roundRobinIterate x 0 = x 0 0 := by simp [roundRobinIterate]
    rw [this]; exact hx.start
  | succ t _ =>
    have h1 := (roundRobinIterate_step hx t ⟨t % n, Nat.mod_lt t hn⟩).1 rfl
    have h2 : roundRobinIterate x (t + 1) = Function.update (roundRobinIterate x t)
        ⟨t % n, Nat.mod_lt t hn⟩ (roundRobinIterate x (t + 1) ⟨t % n, Nat.mod_lt t hn⟩) := by
      funext j
      by_cases hj : j = ⟨t % n, Nat.mod_lt t hn⟩
      · subst hj; simp
      · rw [Function.update_of_ne hj]
        exact (roundRobinIterate_step hx t j).2 fun h => hj (Fin.ext h)
    rw [h2]
    exact h1.1

/-- Between two turns of a player the strategy of this player does not change. -/
theorem roundRobin_unmodified {y : ℕ → ∀ i, X i} {T : ℕ}
    (hsame : ∀ t < T, ∀ j : Fin n, (j : ℕ) ≠ t % n → y (t + 1) j = y t j) {i : Fin n}
    (hi : (i : ℕ) = T % n) (d : ℕ) (hd : d < n) (hT : d ≤ T) : y (T - d) i = y T i := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← ih (by omega) (by omega)]
    have h1 : T - d = T - (d + 1) + 1 := by omega
    rw [h1]
    refine (hsame _ (by omega) i fun h => ?_).symm
    have h2 : T - (d + 1) ≡ T [MOD n] := by
      unfold Nat.ModEq
      rw [← h, hi]
    have h3 := (Nat.modEq_iff_dvd' (Nat.sub_le T (d + 1))).1 h2
    have h4 := Nat.le_of_dvd (by omega) h3
    omega

/-- A set of `n` successive iterations has one iteration for each player. -/
theorem roundRobin_exists_turn (a : ℕ) (i : Fin n) : ∃ t, a ≤ t ∧ t < a + n ∧ (i : ℕ) = t % n := by
  have hn : 0 < n := i.pos
  have h1 := Nat.div_add_mod a n
  have h2 := Nat.mod_lt a hn
  have h3 := i.2
  by_cases h : a % n ≤ i
  · refine ⟨n * (a / n) + i, by omega, by omega, ?_⟩
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h3]
  · refine ⟨n * (a / n + 1) + i, ?_, ?_, ?_⟩
    · rw [mul_add]; omega
    · rw [mul_add]; omega
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h3]

/-! ### Facts for each run with best responses -/

/-- **Theorem 4.3.1(b)** for any run with best responses: a joint strategy that is generated in `n`
successive iterations of step (b) is an equilibrium point. No condition on the game is needed. -/
theorem theorem_4_3_1_b_run [NeZero n] {G : Game (Fin n) X} {x : ℕ → ℕ → ∀ i, X i}
    (hx : G.IsBestReplyRun x) {s : ℕ} (hs : 1 ≤ s) {z : ∀ i, X i}
    (h : ∀ m < n, roundRobinIterate x (s + m) = z) : G.IsEquilibrium z := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  refine claim_4_1_equilibrium_iff.2 ⟨?_, fun i => ?_⟩
  · rw [← h 0 hn]; exact roundRobinIterate_mem hx _
  · obtain ⟨t, h1, h2, h3⟩ := roundRobin_exists_turn (s - 1) i
    have h4 : roundRobinIterate x (t + 1) = z := by
      have := h (t + 1 - s) (by omega)
      rwa [show s + (t + 1 - s) = t + 1 by omega] at this
    have h5 := (roundRobinIterate_step hx t i).1 h3
    rw [Game.bestResponse_congr G (z := z) fun j hj => ?_] at h5
    · rwa [h4] at h5
    · rw [← h4]
      exact ((roundRobinIterate_step hx t j).2 fun hj' => hj (Fin.ext (hj'.trans h3.symm))).symm

/-- The iteration bound of **Theorem 4.3.1(d)** for any increasing run with best responses: an
equilibrium point is generated in at most `(n - 1) ∑ᵢ (qᵢ - 1) + 1` iterations of step (b). -/
theorem theorem_4_3_1_d_run [NeZero n] [∀ i, PartialOrder (X i)] {G : Game (Fin n) X}
    {x : ℕ → ℕ → ∀ i, X i} (hx : G.IsBestReplyRun x) (hmono : Monotone (roundRobinIterate x))
    {q : Fin n → ℕ} (hq : ∀ i, ChainBound (G.strategies i) (q i)) :
    ∃ t : ℕ, 1 ≤ t ∧ (t : ℤ) ≤ roundRobinBound n q ∧ G.IsEquilibrium (roundRobinIterate x t) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hq1 : ∀ i, 1 ≤ q i := fun i => (hq i).pos ⟨_, _, hx.start, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, ∑ i, (q i - 1) = D := ⟨_, rfl⟩
  have hB : roundRobinBound n q = (((n - 1) * D + 1 : ℕ) : ℤ) := by
    rw [claim_4_3_1_bound_forms, ← hD]
    push_cast [Nat.cast_sub (show 1 ≤ n from hn)]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by rw [Nat.cast_sub (hq1 i), Nat.cast_one]
  by_contra hcon
  push Not at hcon
  rw [hB] at hcon
  have hlt : ∀ j ≤ D, roundRobinIterate x (1 + j * (n - 1)) <
      roundRobinIterate x (1 + (j + 1) * (n - 1)) := by
    intro j hj
    have h1 : 1 + (j + 1) * (n - 1) = 1 + j * (n - 1) + (n - 1) := by ring
    rw [h1]
    refine lt_of_le_of_ne (hmono (Nat.le_add_right _ _)) fun h2 => ?_
    refine hcon (1 + j * (n - 1)) (Nat.le_add_right _ _) ?_
      (theorem_4_3_1_b_run hx (s := 1 + j * (n - 1)) (Nat.le_add_right _ _) fun m hm => ?_)
    · have := Nat.mul_le_mul_right (n - 1) hj
      have h3 : (n - 1) * D = D * (n - 1) := mul_comm _ _
      exact_mod_cast (by omega : 1 + j * (n - 1) ≤ (n - 1) * D + 1)
    · refine le_antisymm ?_ (hmono (Nat.le_add_right _ _))
      rw [h2]
      exact hmono (by omega)
  have hlt' : ∀ a b, a < b → b ≤ D + 1 → roundRobinIterate x (1 + a * (n - 1)) <
      roundRobinIterate x (1 + b * (n - 1)) := by
    intro a b hab hb
    refine lt_of_lt_of_le (hlt a (by omega)) (hmono ?_)
    have := Nat.mul_le_mul_right (n - 1) (show a + 1 ≤ b from hab)
    omega
  have hinj : Set.InjOn (fun j => roundRobinIterate x (1 + j * (n - 1)))
      (Finset.range (D + 2) : Set ℕ) := by
    intro a ha b hb hab
    have ha' := Finset.mem_range.1 (Finset.mem_coe.1 ha)
    have hb' := Finset.mem_range.1 (Finset.mem_coe.1 hb)
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab (hlt' a b h (by omega)).ne
    · exact h
    · exact absurd hab (hlt' b a h (by omega)).ne'
  have h1 := claim_4_3_product_chainBound hq
    ((fun j => roundRobinIterate x (1 + j * (n - 1))) '' (Finset.range (D + 2) : Set ℕ)) (by
      rintro _ ⟨j, _, rfl⟩ i _
      exact ⟨_, roundRobinIterate_mem hx _, rfl⟩) (by
      rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ _
      rcases le_total (1 + a * (n - 1)) (1 + b * (n - 1)) with h | h
      · exact Or.inl (hmono h)
      · exact Or.inr (hmono h))
  rw [hinj.encard_image, Set.encard_coe_eq_coe_finsetCard, Finset.card_range, hD] at h1
  have h2 : D + 2 ≤ D + 1 := by exact_mod_cast h1
  omega

/-- The number of distinct joint strategies in an increasing run is at most `∑ᵢ (qᵢ - 1) + 1`
(Topkis, p. 187, proof of Theorem 4.3.1(d)). -/
theorem claim_4_3_1_distinct [NeZero n] [∀ i, PartialOrder (X i)] {G : Game (Fin n) X}
    {x : ℕ → ℕ → ∀ i, X i} (hx : G.IsBestReplyRun x) (hmono : Monotone (roundRobinIterate x))
    {q : Fin n → ℕ} (hq : ∀ i, ChainBound (G.strategies i) (q i)) :
    (Set.range (roundRobinIterate x)).encard ≤ (∑ i, (q i - 1) + 1 : ℕ) := by
  refine claim_4_3_product_chainBound hq _ ?_ ?_
  · rintro _ ⟨t, rfl⟩ i _
    exact ⟨_, roundRobinIterate_mem hx t, rfl⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    rcases le_total a b with h | h
    · exact Or.inl (hmono h)
    · exact Or.inr (hmono h)

/-- An increasing run in a compact set `S` converges, and the limit is an equilibrium point if each
`Sᵢ(x₋ᵢ)` is lower semicontinuous and the payoff functions are continuous on `S`. The best responses
in the run are arbitrary, and the game need not be supermodular. -/
theorem theorem_4_3_2_run [NeZero n] [∀ i, TopologicalSpace (X i)]
    {G : Game (Fin n) X} (hlsc : ∀ i, IsLscCorrOn (G.feasible i) (G.others i))
    (hf : ∀ i, ContinuousOn (G.f i) G.S) {x : ℕ → ℕ → ∀ i, X i} (hx : G.IsBestReplyRun x)
    {z : ∀ i, X i} (hz : z ∈ G.S)
    (hlim : Filter.Tendsto (roundRobinIterate x) Filter.atTop (nhds z)) : G.IsEquilibrium z := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  refine ⟨hz, fun i w hw => ?_⟩
  have h1 : Filter.Tendsto (fun k => k * n + (i : ℕ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k => le_trans (Nat.le_mul_of_pos_right k hn)
      (Nat.le_add_right _ _)) Filter.tendsto_id
  have hu := hlim.comp h1
  have hmem := roundRobinIterate_mem hx
  obtain ⟨v, hv, hvw⟩ := hlsc i _ (fun k => Game.mem_others (hmem (k * n + i)) i) z
    (Game.mem_others hz i) hu w hw
  have h2 : Filter.Tendsto (fun k => G.f i (Function.update (roundRobinIterate x (k * n + i)) i
      (v k))) Filter.atTop (nhds (G.f i (Function.update z i w))) :=
    (hf i _ hw).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hu.update i hvw, Filter.Eventually.of_forall hv⟩)
  have h3 : Filter.Tendsto (fun k => G.f i (roundRobinIterate x (k * n + i + 1))) Filter.atTop
      (nhds (G.f i z)) :=
    (hf i _ hz).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hlim.comp ((Filter.tendsto_add_atTop_nat 1).comp h1),
        Filter.Eventually.of_forall fun k => hmem _⟩)
  refine le_of_tendsto_of_tendsto' h2 h3 fun k => ?_
  have hi : (i : ℕ) = (k * n + i) % n := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
  have h4 := ((roundRobinIterate_step hx (k * n + i) i).1 hi).2 (v k) (hv k)
  have h5 : Function.update (roundRobinIterate x (k * n + i)) i
      (roundRobinIterate x (k * n + i + 1) i) = roundRobinIterate x (k * n + i + 1) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj]
      exact ((roundRobinIterate_step hx (k * n + i) j).2
        fun h => hj (Fin.ext (h.trans hi.symm))).symm
  simp only [h5] at h4
  exact h4

end Topkis.SupermodularGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Round-robin optimization in supermodular games: Theorems 4.3.1 and 4.3.2

Topkis, *Supermodularity and Complementarity*, pp. 186-190 and 195.

* `theorem_4_3_1_a`, ..., `theorem_4_3_1_d` and `theorem_4_3_2` for supermodular games.
* `theorem_4_3_1_feasible`, `theorem_4_3_2_feasible`: all parts under the ordinal condition at
  feasible points of `FeasibleConditions`. They give the versions for quasisupermodular games
  (`_quasi`, p. 190) and for the algorithm that starts at the greatest element of `S` and chooses
  greatest best responses (`_greatest`, p. 195).
* `claim_4_3_1_any_optimal` and others: the best responses may be chosen freely as long as the joint
  strategies increase (p. 195). Part (c) and "least" in Theorem 4.3.2 are then lost; see
  `AlgorithmExamples`.

There is at least one player (`NeZero n`). The strategy spaces are lattices with a topology for
which the order is closed. A finite `S` needs no topology: `theorem_4_3_1_finite`.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

variable {n : ℕ} [NeZero n] {X : Fin n → Type*} [∀ i, Lattice (X i)]

/-! ### Monotonicity -/

/-- Let `y 0, ..., y T` be increasing joint strategies, obtained from the least element of `S` by
round-robin optimization with any best responses. Then each best response of the next player can be
replaced by a best response that is at least the present strategy. -/
theorem roundRobin_extend {G : Game (Fin n) X} (hG : G.IsCrossQuasisupermodular G)
    {y : ℕ → ∀ i, X i} {T : ℕ} (h0 : IsLeast G.S (y 0))
    (hstep : ∀ t < T, ∀ i : Fin n, (i : ℕ) = t % n → y (t + 1) i ∈ G.bestResponse i (y t))
    (hsame : ∀ t < T, ∀ j : Fin n, (j : ℕ) ≠ t % n → y (t + 1) j = y t j)
    (hle : ∀ t < T, y t ≤ y (t + 1)) {i : Fin n} (hi : (i : ℕ) = T % n) {z : X i}
    (hz : z ∈ G.bestResponse i (y T)) : y T i ⊔ z ∈ G.bestResponse i (y T) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  by_cases hT : T < n
  · have h1 := roundRobin_unmodified hsame hi T hT le_rfl
    rw [Nat.sub_self] at h1
    have h2 : y 0 i ≤ z := by simpa using h0.2 hz.1 i
    rwa [← h1, sup_eq_right.2 h2]
  · have hT' : n ≤ T := not_lt.1 hT
    have h1 := roundRobin_unmodified hsame hi (n - 1) (by omega) (by omega)
    rw [show T - (n - 1) = T - n + 1 by omega] at h1
    have h2 := hstep (T - n) (by omega) i (by rw [hi, Nat.mod_eq_sub_mod hT'])
    rw [h1] at h2
    have h3 : ∀ d ≤ T, y (T - d) ≤ y T := by
      intro d
      induction d with
      | zero => exact fun _ => le_rfl
      | succ d ih =>
        intro hd
        refine le_trans ?_ (ih (by omega))
        have := hle (T - (d + 1)) (by omega)
        rwa [show T - (d + 1) + 1 = T - d by omega] at this
    exact (lemma_4_2_2_e_feasible hG (fun j _ => h3 n hT' j) h2 hz).2

/-- The joint strategies generated by Algorithm 4.3.1 increase with the iterations. -/
theorem roundRobin_monotone {G : Game (Fin n) X} (hG : G.IsCrossQuasisupermodular G)
    {x : ℕ → ℕ → ∀ i, X i} (hx : G.GeneratesRoundRobin x) : Monotone (roundRobinIterate x) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  refine monotone_nat_of_le_succ fun T => ?_
  induction T using Nat.strong_induction_on with
  | _ T ih =>
    intro j
    by_cases hj : (j : ℕ) = T % n
    · have h0 : IsLeast G.S (roundRobinIterate x 0) := by
        simpa [roundRobinIterate] using (algorithm_4_3_1.1 hx).1
      -- the least best response in the preceding turn of the player is the present strategy
      by_cases hT : T < n
      · have h1 := roundRobin_unmodified (y := roundRobinIterate x)
          (fun t _ j hj => (roundRobinIterate_step hx.run t j).2 hj) hj T hT le_rfl
        rw [Nat.sub_self] at h1
        rw [← h1]
        exact h0.2 (roundRobinIterate_mem hx.run _) j
      · have hT' : n ≤ T := not_lt.1 hT
        have h1 := roundRobin_unmodified (y := roundRobinIterate x)
          (fun t _ j hj => (roundRobinIterate_step hx.run t j).2 hj) hj (n - 1) (by omega)
          (by omega)
        rw [show T - (n - 1) = T - n + 1 by omega] at h1
        have h2 := roundRobinIterate_least hx (T - n) j (by rw [hj, Nat.mod_eq_sub_mod hT'])
        rw [h1] at h2
        have h3 : ∀ d ≤ T, roundRobinIterate x (T - d) ≤ roundRobinIterate x T := by
          intro d
          induction d with
          | zero => exact fun _ => le_rfl
          | succ d ihd =>
            intro hd
            refine le_trans ?_ (ihd (by omega))
            have := ih (T - (d + 1)) (by omega)
            rwa [show T - (d + 1) + 1 = T - d by omega] at this
        exact (lemma_4_2_2_g_feasible hG fun l _ => h3 n hT' l).2 h2
          (roundRobinIterate_least hx T j hj)
    · exact ((roundRobinIterate_step hx.run T j).2 hj).ge

/-- The joint strategies generated by Algorithm 4.3.1 are below each equilibrium point
(Topkis, p. 189). -/
theorem roundRobin_le_equilibrium {G : Game (Fin n) X} (hG : G.IsCrossQuasisupermodular G)
    {x : ℕ → ℕ → ∀ i, X i} (hx : G.GeneratesRoundRobin x) {e : ∀ i, X i}
    (he : G.IsEquilibrium e) (t : ℕ) : roundRobinIterate x t ≤ e := by
  induction t with
  | zero =>
    have : roundRobinIterate x 0 = x 0 0 := by simp [roundRobinIterate]
    rw [this]
    exact (algorithm_4_3_1.1 hx).1.2 he.1
  | succ t ih =>
    intro j
    by_cases hj : (j : ℕ) = t % n
    · have h1 := (claim_4_1_equilibrium_iff.1 he).2 j
      have h2 := roundRobinIterate_least hx t j hj
      have h3 := lemma_4_2_2_e_feasible hG (fun l _ => ih l) h2.1 h1
      exact (h2.2 h3.1).trans inf_le_right
    · rw [(roundRobinIterate_step hx.run t j).2 hj]
      exact ih j

/-- Once Algorithm 4.3.1 generates an equilibrium point, the joint strategy does not change. -/
theorem roundRobin_equilibrium_stays {G : Game (Fin n) X} (hG : G.IsCrossQuasisupermodular G)
    {x : ℕ → ℕ → ∀ i, X i} (hx : G.GeneratesRoundRobin x) {s t : ℕ} (hst : s ≤ t)
    (he : G.IsEquilibrium (roundRobinIterate x s)) :
    roundRobinIterate x t = roundRobinIterate x s :=
  le_antisymm (roundRobin_le_equilibrium hG hx he t) (roundRobin_monotone hG hx hst)

/-! ### Theorem 4.3.1 at feasible points -/

/-- "Increasing in `k` and `i`" for `x^{k,i}` with `0 ≤ i ≤ n`, from the order of the iterations. -/
theorem roundRobin_monotoneOn {Y : Fin n → Type*} [∀ i, Preorder (Y i)]
    {x : ℕ → ℕ → ∀ i, Y i} (ht : ∀ k, x (k + 1) 0 = x k n)
    (hmono : Monotone (roundRobinIterate x)) :
    MonotoneOn (fun p : ℕ × ℕ => x p.1 p.2) {p | p.2 ≤ n} := by
  rintro ⟨k, i⟩ hi ⟨l, j⟩ hj ⟨h1, h2⟩
  have h3 := hmono (add_le_add (Nat.mul_le_mul_right n h1) h2)
  rwa [roundRobinIterate_eq ht k i hi, roundRobinIterate_eq ht l j hj] at h3

/-- **Theorem 4.3.1**, all parts that need no topology, under the ordinal condition at feasible
points, for a sequence generated by Algorithm 4.3.1. -/
theorem theorem_4_3_1_generated {G : Game (Fin n) X} (hG : G.IsCrossQuasisupermodular G)
    {x : ℕ → ℕ → ∀ i, X i} (hx : G.GeneratesRoundRobin x) :
    (∀ k i, i ≤ n → x k i ∈ G.S) ∧
    MonotoneOn (fun p : ℕ × ℕ => x p.1 p.2) {p | p.2 ≤ n} ∧
    (∀ s z, 1 ≤ s → (∀ m < n, roundRobinIterate x (s + m) = z) → G.IsEquilibrium z) ∧
    (∀ k i l j, i ≤ n → j ≤ n → k * n + i ≤ l * n + j → G.IsEquilibrium (x k i) →
      x l j = x k i) ∧
    ∀ q : Fin n → ℕ, (∀ i, ChainBound (G.strategies i) (q i)) →
      ∃ k i, 1 ≤ i ∧ i ≤ n ∧ ((k * n + i : ℕ) : ℤ) ≤ roundRobinBound n q ∧
        G.IsEquilibrium (x k i) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hm := roundRobin_monotone hG hx
  have ht := hx.run.turn
  refine ⟨fun k i hi => ?_, roundRobin_monotoneOn ht hm,
    fun s z hs h => theorem_4_3_1_b_run hx.run hs h, fun k i l j hi hj h he => ?_, fun q hq => ?_⟩
  · rw [← roundRobinIterate_eq ht k i hi]
    exact roundRobinIterate_mem hx.run _
  · rw [← roundRobinIterate_eq ht k i hi] at he ⊢
    rw [← roundRobinIterate_eq ht l j hj]
    exact roundRobin_equilibrium_stays hG hx h he
  · obtain ⟨t, h1, h2, h3⟩ := theorem_4_3_1_d_run hx.run hm hq
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [roundRobinIterate_succ ht] at h3
    refine ⟨s / n, s % n + 1, by omega, Nat.mod_lt s hn, ?_, h3⟩
    have h4 := Nat.div_add_mod s n
    rw [mul_comm] at h4
    rwa [← add_assoc, h4]

/-- An equilibrium point generated by Algorithm 4.3.1 is the least equilibrium point. -/
theorem claim_4_3_1_least {G : Game (Fin n) X} (hG : G.IsCrossQuasisupermodular G)
    {x : ℕ → ℕ → ∀ i, X i} (hx : G.GeneratesRoundRobin x) {k i : ℕ} (hi : i ≤ n)
    (he : G.IsEquilibrium (x k i)) : IsLeast {e | G.IsEquilibrium e} (x k i) := by
  refine ⟨he, fun e he' => ?_⟩
  rw [← roundRobinIterate_eq hx.run.turn k i hi]
  exact roundRobin_le_equilibrium hG hx he' _

/-- The step (b) problem can be restricted to strategies that are at least the present one: the
best responses do not change (Topkis, p. 186). -/
theorem claim_4_3_1_restricted {G : Game (Fin n) X} (hG : G.IsCrossQuasisupermodular G)
    {x : ℕ → ℕ → ∀ i, X i} (hx : G.GeneratesRoundRobin x) (k i : ℕ) (hi : i < n) :
    argmaxOn (fun y => G.f ⟨i, hi⟩ (Function.update (x k i) ⟨i, hi⟩ y))
      (G.feasible ⟨i, hi⟩ (x k i) ∩ Set.Ici (x k i ⟨i, hi⟩)) =
        G.bestResponse ⟨i, hi⟩ (x k i) := by
  have h1 := ((algorithm_4_3_1.1 hx).2.1 k i hi).1
  have h2 : x k i ≤ x k (i + 1) :=
    (theorem_4_3_1_generated hG hx).2.1 (show (k, i) ∈ {p : ℕ × ℕ | p.2 ≤ n} from hi.le)
      (show (k, i + 1) ∈ {p : ℕ × ℕ | p.2 ≤ n} from hi) ⟨le_rfl, Nat.le_succ i⟩
  ext y
  constructor
  · exact fun hy => ⟨hy.1.1, fun w hw =>
      (h1.1.2 w hw).trans (hy.2 _ ⟨h1.1.1, h2 ⟨i, hi⟩⟩)⟩
  · exact fun hy => ⟨⟨hy.1, (h2 ⟨i, hi⟩).trans (h1.2 hy)⟩, fun w hw => hy.2 w hw.1⟩

/-- The stopping rule (Topkis, p. 186). A joint strategy generated in iteration `s ≥ 1` of step (b)
is an equilibrium point if and only if it is generated in the `n` successive iterations
`s, ..., s + n - 1`. If `qᵢ` bounds the chains in `Sᵢ`, this happens for some `s` that is at most
the bound of Theorem 4.3.1(d). -/
theorem claim_4_3_1_stopping_rule {G : Game (Fin n) X} (hG : G.IsCrossQuasisupermodular G)
    {x : ℕ → ℕ → ∀ i, X i} (hx : G.GeneratesRoundRobin x) :
    (∀ s, 1 ≤ s → (G.IsEquilibrium (roundRobinIterate x s) ↔
      ∀ m < n, roundRobinIterate x (s + m) = roundRobinIterate x s)) ∧
    ∀ q : Fin n → ℕ, (∀ i, ChainBound (G.strategies i) (q i)) →
      ∃ s : ℕ, 1 ≤ s ∧ (s : ℤ) ≤ roundRobinBound n q ∧
        ∀ m < n, roundRobinIterate x (s + m) = roundRobinIterate x s := by
  have h1 : ∀ s, 1 ≤ s → (G.IsEquilibrium (roundRobinIterate x s) ↔
      ∀ m < n, roundRobinIterate x (s + m) = roundRobinIterate x s) := fun s hs =>
    ⟨fun he m _ => roundRobin_equilibrium_stays hG hx (Nat.le_add_right s m) he,
      fun h => theorem_4_3_1_b_run hx.run hs h⟩
  refine ⟨h1, fun q hq => ?_⟩
  obtain ⟨t, h2, h3, h4⟩ := theorem_4_3_1_d_run hx.run (roundRobin_monotone hG hx) hq
  exact ⟨t, h2, h3, (h1 t h2).1 h4⟩

/-! ### Theorem 4.3.1 -/

variable [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)]

omit [NeZero n] in
/-- Algorithm 4.3.1 does not stop: the ordinal condition at feasible points. -/
theorem roundRobin_generates {G : Game (Fin n) X} (hG : G.IsCrossQuasisupermodular G)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    ∃ x, G.GeneratesRoundRobin x :=
  roundRobin_exists ((topology_isSubcomplete_of_isCompact
    (inducedLE_self_iff.1 hG.inducedLE) hc).exists_isLeast hne) fun i x hx =>
    (lemma_4_2_2_c_feasible hG hc (Game.mem_others hx i) (husc i x (Game.mem_others hx i))).2

/-- The sequence generated by Algorithm 4.3.1 converges in a compact set `S`. -/
theorem roundRobin_converges {G : Game (Fin n) X} (hG : G.IsCrossQuasisupermodular G)
    (hc : IsCompact G.S) {x : ℕ → ℕ → ∀ i, X i} (hx : G.GeneratesRoundRobin x) :
    ∃ x' ∈ G.S, Filter.Tendsto (roundRobinIterate x) Filter.atTop (nhds x') ∧
      ∀ i ≤ n, Filter.Tendsto (fun k => x k i) Filter.atTop (nhds x') := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨x', h1, h2, -⟩ := algorithm_monotone_limit hc (roundRobin_monotone hG hx)
    (roundRobinIterate_mem hx.run)
  refine ⟨x', h1, h2, fun i hi => ?_⟩
  have h3 : Filter.Tendsto (fun k => k * n + i) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k => le_trans (Nat.le_mul_of_pos_right k hn)
      (Nat.le_add_right _ _)) Filter.tendsto_id
  exact (h2.comp h3).congr fun k => roundRobinIterate_eq hx.run.turn k i hi

/-- **Theorem 4.3.1**, all parts, under the ordinal condition at feasible points. -/
theorem theorem_4_3_1_feasible {G : Game (Fin n) X} (hG : G.IsCrossQuasisupermodular G)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    ∃ x, G.GeneratesRoundRobin x ∧
      (∀ k i, i ≤ n → x k i ∈ G.S) ∧
      MonotoneOn (fun p : ℕ × ℕ => x p.1 p.2) {p | p.2 ≤ n} ∧
      (∃ x' ∈ G.S, ∀ i ≤ n, Filter.Tendsto (fun k => x k i) Filter.atTop (nhds x')) ∧
      (∀ s z, 1 ≤ s → (∀ m < n, roundRobinIterate x (s + m) = z) → G.IsEquilibrium z) ∧
      (∀ k i l j, i ≤ n → j ≤ n → k * n + i ≤ l * n + j → G.IsEquilibrium (x k i) →
        x l j = x k i) ∧
      ∀ q : Fin n → ℕ, (∀ i, ChainBound (G.strategies i) (q i)) →
        ∃ k i, 1 ≤ i ∧ i ≤ n ∧ ((k * n + i : ℕ) : ℤ) ≤ roundRobinBound n q ∧
          G.IsEquilibrium (x k i) := by
  obtain ⟨x, hx⟩ := roundRobin_generates hG hne hc husc
  obtain ⟨h1, h2, h3, h4, h5⟩ := theorem_4_3_1_generated hG hx
  obtain ⟨x', h6, -, h7⟩ := roundRobin_converges hG hc hx
  exact ⟨x, hx, h1, h2, ⟨x', h6, h7⟩, h3, h4, h5⟩

/-- **Theorem 4.3.1(a)** (Topkis, p. 186). In a supermodular game with `S` nonempty and compact and
each payoff function upper semicontinuous in the own strategy, Algorithm 4.3.1 never stops, the
joint strategies `x^{k,i}` increase in `k` and `i`, and there is `x'` in `S` with
`lim_k x^{k,i} = x'` for `i = 0, ..., n`. -/
theorem theorem_4_3_1_a {G : Game (Fin n) X} (hG : G.IsSupermodular)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    ∃ x, G.GeneratesRoundRobin x ∧ (∀ k i, i ≤ n → x k i ∈ G.S) ∧
      MonotoneOn (fun p : ℕ × ℕ => x p.1 p.2) {p | p.2 ≤ n} ∧
      ∃ x' ∈ G.S, ∀ i ≤ n, Filter.Tendsto (fun k => x k i) Filter.atTop (nhds x') :=
  let ⟨x, h1, h2, h3, h4, _⟩ := theorem_4_3_1_feasible hG.cross.quasi hne hc husc
  ⟨x, h1, h2, h3, h4⟩

omit [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- **Theorem 4.3.1(b)** (Topkis, p. 186). A joint strategy `z` that is generated in `n` successive
iterations `s, ..., s + n - 1` of step (b) is an equilibrium point. This holds in every game for
which the algorithm does not stop. -/
theorem theorem_4_3_1_b {G : Game (Fin n) X} {x : ℕ → ℕ → ∀ i, X i}
    (hx : G.GeneratesRoundRobin x) {s : ℕ} (hs : 1 ≤ s) {z : ∀ i, X i}
    (h : ∀ m < n, roundRobinIterate x (s + m) = z) : G.IsEquilibrium z :=
  theorem_4_3_1_b_run hx.run hs h

omit [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- **Theorem 4.3.1(c)** (Topkis, p. 187). If Algorithm 4.3.1 generates an equilibrium point, then
it generates the same equilibrium point at each subsequent iteration. -/
theorem theorem_4_3_1_c {G : Game (Fin n) X} (hG : G.IsSupermodular) {x : ℕ → ℕ → ∀ i, X i}
    (hx : G.GeneratesRoundRobin x) {k i l j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (h : k * n + i ≤ l * n + j) (he : G.IsEquilibrium (x k i)) : x l j = x k i :=
  (theorem_4_3_1_generated hG.cross.quasi hx).2.2.2.1 k i l j hi hj h he

omit [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- **Theorem 4.3.1(d)** (Topkis, p. 187). If `qᵢ` is an upper bound on the number of elements in
any chain contained in `Sᵢ`, then Algorithm 4.3.1 generates an equilibrium point in at most
`(n - 1) ∑ᵢ qᵢ - n² + n + 1` iterations of step (b). The book has a finite set `S`; the bounds `qᵢ`
are enough here. -/
theorem theorem_4_3_1_d {G : Game (Fin n) X} (hG : G.IsSupermodular) {x : ℕ → ℕ → ∀ i, X i}
    (hx : G.GeneratesRoundRobin x) {q : Fin n → ℕ}
    (hq : ∀ i, ChainBound (G.strategies i) (q i)) :
    ∃ k i, 1 ≤ i ∧ i ≤ n ∧
      ((k * n + i : ℕ) : ℤ) ≤ ((n : ℤ) - 1) * (∑ i, (q i : ℤ)) - (n : ℤ) ^ 2 + n + 1 ∧
      G.IsEquilibrium (x k i) :=
  (theorem_4_3_1_generated hG.cross.quasi hx).2.2.2.2 q hq

/-- **Theorem 4.3.1** for quasisupermodular games, all parts (Topkis, p. 190). -/
theorem theorem_4_3_1_quasi {G : Game (Fin n) X} (hG : G.IsQuasisupermodular)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    ∃ x, G.GeneratesRoundRobin x ∧
      (∀ k i, i ≤ n → x k i ∈ G.S) ∧
      MonotoneOn (fun p : ℕ × ℕ => x p.1 p.2) {p | p.2 ≤ n} ∧
      (∃ x' ∈ G.S, ∀ i ≤ n, Filter.Tendsto (fun k => x k i) Filter.atTop (nhds x')) ∧
      (∀ s z, 1 ≤ s → (∀ m < n, roundRobinIterate x (s + m) = z) → G.IsEquilibrium z) ∧
      (∀ k i l j, i ≤ n → j ≤ n → k * n + i ≤ l * n + j → G.IsEquilibrium (x k i) →
        x l j = x k i) ∧
      ∀ q : Fin n → ℕ, (∀ i, ChainBound (G.strategies i) (q i)) →
        ∃ k i, 1 ≤ i ∧ i ≤ n ∧ ((k * n + i : ℕ) : ℤ) ≤ roundRobinBound n q ∧
          G.IsEquilibrium (x k i) :=
  theorem_4_3_1_feasible hG.cross hne hc husc

/-- **Theorem 4.3.1** in the book's setting, all parts: strategies in `ℝ^{mᵢ}`
(Topkis, pp. 186-187). -/
theorem theorem_4_3_1_euclidean {κ : Fin n → Type*} {G : Game (Fin n) fun i => κ i → ℝ}
    (hG : G.IsSupermodular) (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    ∃ x, G.GeneratesRoundRobin x ∧
      (∀ k i, i ≤ n → x k i ∈ G.S) ∧
      MonotoneOn (fun p : ℕ × ℕ => x p.1 p.2) {p | p.2 ≤ n} ∧
      (∃ x' ∈ G.S, ∀ i ≤ n, Filter.Tendsto (fun k => x k i) Filter.atTop (nhds x')) ∧
      (∀ s z, 1 ≤ s → (∀ m < n, roundRobinIterate x (s + m) = z) → G.IsEquilibrium z) ∧
      (∀ k i l j, i ≤ n → j ≤ n → k * n + i ≤ l * n + j → G.IsEquilibrium (x k i) →
        x l j = x k i) ∧
      ∀ q : Fin n → ℕ, (∀ i, ChainBound (G.strategies i) (q i)) →
        ∃ k i, 1 ≤ i ∧ i ≤ n ∧ ((k * n + i : ℕ) : ℤ) ≤ roundRobinBound n q ∧
          G.IsEquilibrium (x k i) :=
  theorem_4_3_1_feasible hG.cross.quasi hne hc husc

/-- **Theorem 4.3.1** for a finite set `S`, without topology or semicontinuity: Algorithm 4.3.1 does
not stop, and it generates the least equilibrium point within the bound of part (d). -/
theorem theorem_4_3_1_finite {Y : Fin n → Type*} [∀ i, Lattice (Y i)] {G : Game (Fin n) Y}
    (hG : G.IsQuasisupermodular) (hne : G.S.Nonempty) (hfin : G.S.Finite) :
    ∃ x, G.GeneratesRoundRobin x ∧
      ∀ q : Fin n → ℕ, (∀ i, ChainBound (G.strategies i) (q i)) →
        ∃ k i, 1 ≤ i ∧ i ≤ n ∧ ((k * n + i : ℕ) : ℤ) ≤ roundRobinBound n q ∧
          IsLeast {e | G.IsEquilibrium e} (x k i) := by
  let _ : ∀ i, TopologicalSpace (Y i) := fun _ => ⊥
  have _ : ∀ i, DiscreteTopology (Y i) := fun _ => ⟨rfl⟩
  have _ : ∀ i, OrderClosedTopology (Y i) := fun _ => ⟨isClosed_discrete _⟩
  obtain ⟨x, hx⟩ := roundRobin_generates hG.cross hne hfin.isCompact fun i x _ =>
    (continuous_of_discreteTopology.continuousOn).upperSemicontinuousOn
  refine ⟨x, hx, fun q hq => ?_⟩
  obtain ⟨k, i, h1, h2, h3, h4⟩ := (theorem_4_3_1_generated hG.cross hx).2.2.2.2 q hq
  exact ⟨k, i, h1, h2, h3, claim_4_3_1_least hG.cross hx h2 h4⟩

/-! ### Theorem 4.3.2 -/

/-- **Theorem 4.3.2** under the ordinal condition at feasible points. -/
theorem theorem_4_3_2_feasible {G : Game (Fin n) X} (hG : G.IsCrossQuasisupermodular G)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (hlsc : ∀ i, IsLscCorrOn (G.feasible i) (G.others i)) (hf : ∀ i, ContinuousOn (G.f i) G.S) :
    ∃ x x', G.GeneratesRoundRobin x ∧
      MonotoneOn (fun p : ℕ × ℕ => x p.1 p.2) {p | p.2 ≤ n} ∧
      (∀ i ≤ n, Filter.Tendsto (fun k => x k i) Filter.atTop (nhds x')) ∧
      G.IsEquilibrium x' ∧ IsLeast {e | G.IsEquilibrium e} x' := by
  obtain ⟨x, hx⟩ := roundRobin_generates hG hne hc fun i x _ => claim_4_3_continuous_usc hf i x
  obtain ⟨x', h1, h2, h3⟩ := roundRobin_converges hG hc hx
  have he := theorem_4_3_2_run hlsc hf hx.run h1 h2
  exact ⟨x, x', hx, (theorem_4_3_1_generated hG hx).2.1, h3, he, he, fun e he' =>
    le_of_tendsto' h2 (roundRobin_le_equilibrium hG hx he')⟩

/-- **Theorem 4.3.2** (Topkis, p. 189). In a supermodular game with `S` nonempty and compact, each
`Sᵢ(x₋ᵢ)` a lower semicontinuous correspondence on `S₋ᵢ`, and each payoff function continuous on
`S`, the limit of the increasing sequence generated by Algorithm 4.3.1 is an equilibrium point,
and it is the least equilibrium point. -/
theorem theorem_4_3_2 {G : Game (Fin n) X} (hG : G.IsSupermodular)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (hlsc : ∀ i, IsLscCorrOn (G.feasible i) (G.others i)) (hf : ∀ i, ContinuousOn (G.f i) G.S) :
    ∃ x x', G.GeneratesRoundRobin x ∧
      MonotoneOn (fun p : ℕ × ℕ => x p.1 p.2) {p | p.2 ≤ n} ∧
      (∀ i ≤ n, Filter.Tendsto (fun k => x k i) Filter.atTop (nhds x')) ∧
      G.IsEquilibrium x' ∧ IsLeast {e | G.IsEquilibrium e} x' :=
  theorem_4_3_2_feasible hG.cross.quasi hne hc hlsc hf

/-- **Theorem 4.3.2** for quasisupermodular games (Topkis, p. 190). -/
theorem theorem_4_3_2_quasi {G : Game (Fin n) X} (hG : G.IsQuasisupermodular)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (hlsc : ∀ i, IsLscCorrOn (G.feasible i) (G.others i)) (hf : ∀ i, ContinuousOn (G.f i) G.S) :
    ∃ x x', G.GeneratesRoundRobin x ∧
      MonotoneOn (fun p : ℕ × ℕ => x p.1 p.2) {p | p.2 ≤ n} ∧
      (∀ i ≤ n, Filter.Tendsto (fun k => x k i) Filter.atTop (nhds x')) ∧
      G.IsEquilibrium x' ∧ IsLeast {e | G.IsEquilibrium e} x' :=
  theorem_4_3_2_feasible hG.cross hne hc hlsc hf

/-- **Theorem 4.3.2** in the book's setting: strategies in `ℝ^{mᵢ}` (Topkis, p. 189). -/
theorem theorem_4_3_2_euclidean {κ : Fin n → Type*} {G : Game (Fin n) fun i => κ i → ℝ}
    (hG : G.IsSupermodular) (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (hlsc : ∀ i, IsLscCorrOn (G.feasible i) (G.others i)) (hf : ∀ i, ContinuousOn (G.f i) G.S) :
    ∃ x x', G.GeneratesRoundRobin x ∧
      MonotoneOn (fun p : ℕ × ℕ => x p.1 p.2) {p | p.2 ≤ n} ∧
      (∀ i ≤ n, Filter.Tendsto (fun k => x k i) Filter.atTop (nhds x')) ∧
      G.IsEquilibrium x' ∧ IsLeast {e | G.IsEquilibrium e} x' :=
  theorem_4_3_2_feasible hG.cross.quasi hne hc hlsc hf

/-! ### The algorithm that starts at the greatest element -/

omit [NeZero n] [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- **Algorithm 4.3.1** modified as on p. 195 of Topkis: it starts at the greatest element of `S`,
and step (b) chooses the greatest best response. -/
def Game.GeneratesRoundRobinGreatest (G : Game (Fin n) X) (x : ℕ → ℕ → ∀ i, X i) : Prop :=
  G.reversed.GeneratesRoundRobin x

omit [NeZero n] [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- The steps of the modified algorithm in terms of the original order. -/
theorem algorithm_4_3_1_greatest {G : Game (Fin n) X} {x : ℕ → ℕ → ∀ i, X i} :
    G.GeneratesRoundRobinGreatest x ↔
      IsGreatest G.S (x 0 0) ∧
      (∀ k i, ∀ h : i < n, IsGreatest (G.bestResponse ⟨i, h⟩ (x k i)) (x k (i + 1) ⟨i, h⟩) ∧
        ∀ j : Fin n, (j : ℕ) ≠ i → x k (i + 1) j = x k i j) ∧
      ∀ k, x (k + 1) 0 = x k n :=
  algorithm_4_3_1 (G := G.reversed)

/-- A chain bound does not depend on the direction of the order. -/
theorem chainBound_dual {α : Type*} [LE α] {A : Set α} {q : ℕ} (h : ChainBound A q) :
    ChainBound (α := αᵒᵈ) A q :=
  fun C hC hch => h C hC hch.symm

/-- **Theorem 4.3.1** for the algorithm that starts at the greatest element of `S` and chooses
greatest best responses, for quasisupermodular (and so for supermodular) games: the joint strategies
decrease (Topkis, p. 195). -/
theorem theorem_4_3_1_greatest {G : Game (Fin n) X} (hG : G.IsQuasisupermodular)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    ∃ x, G.GeneratesRoundRobinGreatest x ∧
      (∀ k i, i ≤ n → x k i ∈ G.S) ∧
      AntitoneOn (fun p : ℕ × ℕ => x p.1 p.2) {p | p.2 ≤ n} ∧
      (∃ x' ∈ G.S, ∀ i ≤ n, Filter.Tendsto (fun k => x k i) Filter.atTop (nhds x')) ∧
      (∀ s z, 1 ≤ s → (∀ m < n, roundRobinIterate x (s + m) = z) → G.IsEquilibrium z) ∧
      (∀ k i l j, i ≤ n → j ≤ n → k * n + i ≤ l * n + j → G.IsEquilibrium (x k i) →
        x l j = x k i) ∧
      ∀ q : Fin n → ℕ, (∀ i, ChainBound (G.strategies i) (q i)) →
        ∃ k i, 1 ≤ i ∧ i ≤ n ∧ ((k * n + i : ℕ) : ℤ) ≤ roundRobinBound n q ∧
          G.IsEquilibrium (x k i) := by
  obtain ⟨x, h1, h2, h3, h4, h5, h6, h7⟩ :=
    theorem_4_3_1_feasible (G := G.reversed) hG.cross.reversed hne hc husc
  exact ⟨x, h1, h2, fun p hp q hq hpq => h3 hp hq hpq, h4, h5, h6,
    fun q hq => h7 q fun i => by exact chainBound_dual (α := X i) (hq i)⟩

/-- **Theorem 4.3.2** for the algorithm that starts at the greatest element of `S` and chooses
greatest best responses, for quasisupermodular (and so for supermodular) games: the joint strategies
decrease to the greatest equilibrium point (Topkis, p. 195). -/
theorem theorem_4_3_2_greatest {G : Game (Fin n) X} (hG : G.IsQuasisupermodular)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (hlsc : ∀ i, IsLscCorrOn (G.feasible i) (G.others i)) (hf : ∀ i, ContinuousOn (G.f i) G.S) :
    ∃ x x', G.GeneratesRoundRobinGreatest x ∧
      AntitoneOn (fun p : ℕ × ℕ => x p.1 p.2) {p | p.2 ≤ n} ∧
      (∀ i ≤ n, Filter.Tendsto (fun k => x k i) Filter.atTop (nhds x')) ∧
      G.IsEquilibrium x' ∧ IsGreatest {e | G.IsEquilibrium e} x' := by
  obtain ⟨x, x', h1, h2, h3, h4, h5⟩ :=
    theorem_4_3_2_feasible (G := G.reversed) hG.cross.reversed hne hc hlsc hf
  exact ⟨x, x', h1, fun p hp q hq hpq => h2 hp hq hpq, h3, h4, h5⟩

/-! ### Any best responses that keep the sequence increasing -/

omit [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- Suppose that iterations `1, ..., T` of step (b) chose any best responses for which the joint
strategies increase, starting at the least element of `S`. If the next player has a best response,
then this player has one for which the joint strategies continue to increase (Topkis, p. 195). -/
theorem claim_4_3_1_any_optimal_step {G : Game (Fin n) X} (hG : G.IsQuasisupermodular)
    {y : ℕ → ∀ i, X i} {T : ℕ} (h0 : IsLeast G.S (y 0))
    (hstep : ∀ t < T, ∀ i : Fin n, (i : ℕ) = t % n → y (t + 1) i ∈ G.bestResponse i (y t))
    (hsame : ∀ t < T, ∀ j : Fin n, (j : ℕ) ≠ t % n → y (t + 1) j = y t j)
    (hle : ∀ t < T, y t ≤ y (t + 1)) {i : Fin n} (hi : (i : ℕ) = T % n)
    (hne : (G.bestResponse i (y T)).Nonempty) :
    ∃ z ∈ G.bestResponse i (y T), y T i ≤ z :=
  let ⟨_, hz⟩ := hne
  ⟨_, roundRobin_extend hG.cross h0 hstep hsame hle hi hz, le_sup_left⟩

/-- Algorithm 4.3.1 with any best responses for which the joint strategies increase
(Topkis, p. 195): parts (a), (b) and (d) of Theorem 4.3.1 hold, and under the hypotheses of
Theorem 4.3.2 the limit is an equilibrium point. The start may be any feasible joint strategy, and
the game need not be supermodular. -/
theorem claim_4_3_1_any_optimal {G : Game (Fin n) X} (hc : IsCompact G.S)
    {x : ℕ → ℕ → ∀ i, X i} (hx : G.IsBestReplyRun x) (hmono : Monotone (roundRobinIterate x)) :
    MonotoneOn (fun p : ℕ × ℕ => x p.1 p.2) {p | p.2 ≤ n} ∧
    (∀ s z, 1 ≤ s → (∀ m < n, roundRobinIterate x (s + m) = z) → G.IsEquilibrium z) ∧
    (∀ q : Fin n → ℕ, (∀ i, ChainBound (G.strategies i) (q i)) →
      ∃ t : ℕ, 1 ≤ t ∧ (t : ℤ) ≤ roundRobinBound n q ∧
        G.IsEquilibrium (roundRobinIterate x t)) ∧
    ∃ x' ∈ G.S, Filter.Tendsto (roundRobinIterate x) Filter.atTop (nhds x') ∧
      ((∀ i, IsLscCorrOn (G.feasible i) (G.others i)) → (∀ i, ContinuousOn (G.f i) G.S) →
        G.IsEquilibrium x') := by
  obtain ⟨x', h1, h2, -⟩ := algorithm_monotone_limit hc hmono (roundRobinIterate_mem hx)
  exact ⟨roundRobin_monotoneOn hx.turn hmono, fun s z hs h => theorem_4_3_1_b_run hx hs h,
    fun q hq => theorem_4_3_1_d_run hx hmono hq, x', h1, h2,
    fun hlsc hf => theorem_4_3_2_run hlsc hf hx h1 h2⟩

end Topkis.SupermodularGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Simultaneous optimization: Algorithm 4.3.2 and Theorems 4.3.3 and 4.3.4

Topkis, *Supermodularity and Complementarity*, pp. 190-195.

* `leastIteration S Y`: start at the least element of `S`, then take the least element of `Y x` in
  each step. This is Algorithm 4.3.2 if `Y` is the best joint response correspondence.
* `theorem_4_3_3_a`, ..., `theorem_4_3_3_d` and `theorem_4_3_4` for supermodular games with finitely
  many players; `_feasible` has the condition at feasible points of `FeasibleConditions`.
* `theorem_4_3_3_quasi`, `theorem_4_3_4_quasi`: quasisupermodular games with an arbitrary set of
  players and `S = ×ᵢ Sᵢ` (p. 195). The best joint responses are then the product of the sets of
  best responses.
* Names with `_greatest`: the algorithm that starts at the greatest element of `S` (p. 195).
* `claim_4_3_3_any_optimal`: any best joint responses for which the sequence increases (p. 195).
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-! ### The iteration of a correspondence -/

/-- Start at the least element of `S`, and go from `x` to the least element of `Y x`. The value is
`none` once such an element does not exist. -/
noncomputable def leastIteration {α : Type*} [LE α] (S : Set α) (Y : α → Set α) : ℕ → Option α
  | 0 => leastOf S
  | k + 1 => (leastIteration S Y k).bind fun x => leastOf (Y x)

/-- The steps of `leastIteration`. -/
theorem leastIteration_iff {α : Type*} [PartialOrder α] {S : Set α} {Y : α → Set α} {x : ℕ → α} :
    (∀ k, leastIteration S Y k = some (x k)) ↔
      IsLeast S (x 0) ∧ ∀ k, IsLeast (Y (x k)) (x (k + 1)) := by
  constructor
  · intro h
    refine ⟨leastOf_eq_some.1 (h 0), fun k => leastOf_eq_some.1 ?_⟩
    have h1 := h (k + 1)
    rwa [leastIteration, h k, Option.bind_some] at h1
  · rintro ⟨h0, hs⟩ k
    induction k with
    | zero => exact leastOf_eq_some.2 h0
    | succ k ih => rw [leastIteration, ih, Option.bind_some, leastOf_eq_some.2 (hs k)]

/-- The iteration does not stop if the least elements exist. -/
theorem leastIteration_exists {α : Type*} [PartialOrder α] {S : Set α} {Y : α → Set α}
    (h0 : ∃ a, IsLeast S a) (hY : ∀ x ∈ S, Y x ⊆ S) (hl : ∀ x ∈ S, ∃ a, IsLeast (Y x) a) :
    ∃ x : ℕ → α, ∀ k, leastIteration S Y k = some (x k) := by
  have key : ∀ k, ∃ y ∈ S, leastIteration S Y k = some y := by
    intro k
    induction k with
    | zero =>
      obtain ⟨a, ha⟩ := h0
      exact ⟨a, ha.1, leastOf_eq_some.2 ha⟩
    | succ k ih =>
      obtain ⟨y, hy, h⟩ := ih
      obtain ⟨a, ha⟩ := hl y hy
      exact ⟨a, hY y hy ha.1, by rw [leastIteration, h, Option.bind_some, leastOf_eq_some.2 ha]⟩
  choose x _ hx using key
  exact ⟨x, hx⟩

/-- An increasing sequence with `x (k + 1)` in `Y (x k)` reaches a fixed point of `Y` in at most
`q - 1` steps if the chains in `S` have at most `q` elements. -/
theorem iteration_bound {α : Type*} [PartialOrder α] {S : Set α} {Y : α → Set α} {x : ℕ → α}
    (hS : ∀ k, x k ∈ S) (hY : ∀ k, x (k + 1) ∈ Y (x k)) (hmono : Monotone x) {q : ℕ}
    (hq : ChainBound S q) : ∃ k ≤ q - 1, x k ∈ Y (x k) := by
  by_contra hcon
  push Not at hcon
  have hq1 := hq.pos ⟨_, hS 0⟩
  have hlt : ∀ a b, a < b → b ≤ q → x a < x b := fun a b hab hb => by
    refine lt_of_lt_of_le (lt_of_le_of_ne (hmono (Nat.le_succ a)) fun h => ?_) (hmono hab)
    have h1 := hY a
    rw [← Nat.succ_eq_add_one, ← h] at h1
    exact hcon a (by omega) h1
  have hinj : Set.InjOn x (Finset.range (q + 1) : Set ℕ) := by
    intro a ha b hb hab
    have ha' := Finset.mem_range.1 (Finset.mem_coe.1 ha)
    have hb' := Finset.mem_range.1 (Finset.mem_coe.1 hb)
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab (hlt a b h (by omega)).ne
    · exact h
    · exact absurd hab (hlt b a h (by omega)).ne'
  have h1 := hq (x '' (Finset.range (q + 1) : Set ℕ)) (by rintro _ ⟨k, _, rfl⟩; exact hS k) (by
    rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ _
    rcases le_total a b with h | h
    · exact Or.inl (hmono h)
    · exact Or.inr (hmono h))
  rw [hinj.encard_image, Set.encard_coe_eq_coe_finsetCard, Finset.card_range] at h1
  have h2 : q + 1 ≤ q := by exact_mod_cast h1
  omega

/-- The iteration of an increasing correspondence: the sequence is increasing, a point that is
repeated is a fixed point, a fixed point is repeated for ever, a fixed point is reached in at most
`q - 1` steps, and the sequence stays below each fixed point. -/
theorem leastIteration_generated {α : Type*} [Lattice α] {S : Set α} {Y : α → Set α} {x : ℕ → α}
    (hY : ∀ x ∈ S, Y x ⊆ S) (hinc : IncreasingCorrOn Y S)
    (hx : ∀ k, leastIteration S Y k = some (x k)) :
    (∀ k, x k ∈ S) ∧ Monotone x ∧ (∀ k, x (k + 1) = x k → x k ∈ Y (x k)) ∧
    (∀ k l, k ≤ l → x k ∈ Y (x k) → x l = x k) ∧
    (∀ q, ChainBound S q → ∃ k ≤ q - 1, x k ∈ Y (x k)) ∧
    ∀ e ∈ S, e ∈ Y e → ∀ k, x k ≤ e := by
  obtain ⟨h0, hs⟩ := leastIteration_iff.1 hx
  have hS : ∀ k, x k ∈ S := fun k => by
    induction k with
    | zero => exact h0.1
    | succ k ih => exact hY _ ih (hs k).1
  have hmono : Monotone x := monotone_nat_of_le_succ fun k => by
    induction k with
    | zero => exact h0.2 (hS 1)
    | succ k ih => exact extremes_least_le (hinc (hS k) (hS (k + 1)) ih) (hs k) (hs (k + 1))
  have hle : ∀ e ∈ S, e ∈ Y e → ∀ k, x k ≤ e := fun e he he' k => by
    induction k with
    | zero => exact h0.2 he
    | succ k ih => exact ((hs k).2 (hinc (hS k) he ih (hs k).1 he').1).trans inf_le_right
  refine ⟨hS, hmono, fun k h => ?_, fun k l hkl h => ?_, fun q hq =>
    iteration_bound hS (fun k => (hs k).1) hmono hq, hle⟩
  · have := (hs k).1
    rwa [h] at this
  · exact le_antisymm (hle _ (hS k) h l) (hmono hkl)

/-! ### Algorithm 4.3.2 -/

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*}

namespace Game

/-- **Algorithm 4.3.2** (Topkis, pp. 190-191). Step (a): `x⁰` is the least element of `S`. Step (b):
`x^{k+1}` is the least element of the set `Y(x^k)` of best joint responses. The value is `none` once
the algorithm has stopped. -/
noncomputable def simultaneous [Fintype ι] [∀ i, PartialOrder (X i)] (G : Game ι X) :
    ℕ → Option (∀ i, X i) :=
  leastIteration G.S G.bestJointResponse

/-- Algorithm 4.3.2 does not stop and generates the sequence `x`. -/
def GeneratesSimultaneous [Fintype ι] [∀ i, PartialOrder (X i)] (G : Game ι X)
    (x : ℕ → ∀ i, X i) : Prop :=
  ∀ k, G.simultaneous k = some (x k)

/-- The form of Algorithm 4.3.2 for an arbitrary set of players and `S = ×ᵢ Sᵢ`: the best joint
responses are the products of best responses (Topkis, pp. 177, 191 and 195). -/
noncomputable def simultaneousProduct [∀ i, PartialOrder (X i)] (G : Game ι X) :
    ℕ → Option (∀ i, X i) :=
  leastIteration G.S fun x => Set.univ.pi fun i => G.bestResponse i x

/-- The product form of Algorithm 4.3.2 does not stop and generates the sequence `x`. -/
def GeneratesSimultaneousProduct [∀ i, PartialOrder (X i)] (G : Game ι X)
    (x : ℕ → ∀ i, X i) : Prop :=
  ∀ k, G.simultaneousProduct k = some (x k)

end Game

/-- The steps of **Algorithm 4.3.2** (Topkis, p. 191) for a sequence that it generates. -/
theorem algorithm_4_3_2 [Fintype ι] [∀ i, PartialOrder (X i)] {G : Game ι X}
    {x : ℕ → ∀ i, X i} : G.GeneratesSimultaneous x ↔
      IsLeast G.S (x 0) ∧ ∀ k, IsLeast (G.bestJointResponse (x k)) (x (k + 1)) :=
  leastIteration_iff

/-- When **Algorithm 4.3.2** stops (Topkis, p. 191): at step (a) if `S` has no least element, and at
step (b) if there is no least best joint response. -/
theorem algorithm_4_3_2_stops [Fintype ι] [∀ i, PartialOrder (X i)] {G : Game ι X} :
    (G.simultaneous 0 = none ↔ ¬ ∃ a, IsLeast G.S a) ∧
      ∀ k x, G.simultaneous k = some x →
        (G.simultaneous (k + 1) = none ↔ ¬ ∃ a, IsLeast (G.bestJointResponse x) a) := by
  refine ⟨leastOf_eq_none, fun k x hx => ?_⟩
  have h : G.simultaneous (k + 1) =
      (G.simultaneous k).bind fun x => leastOf (G.bestJointResponse x) := rfl
  rw [h, hx, Option.bind_some, leastOf_eq_none]

omit [DecidableEq ι] in
/-- The least element of a product consists of the least elements of the factors. -/
theorem isLeast_univ_pi {Y : ι → Type*} [∀ i, Preorder (Y i)] {A : ∀ i, Set (Y i)}
    {y : ∀ i, Y i} : IsLeast (Set.univ.pi A) y ↔ ∀ i, IsLeast (A i) (y i) := by
  refine ⟨fun h i => ⟨h.1 i trivial, fun b hb => ?_⟩,
    fun h => ⟨fun i _ => (h i).1, fun z hz i => (h i).2 (hz i trivial)⟩⟩
  classical
  have h1 : Function.update y i b ∈ Set.univ.pi A := fun j _ => by
    by_cases hj : j = i
    · subst hj; simpa using hb
    · simpa [hj] using h.1 j trivial
  simpa using h.2 h1 i

/-- The steps of the product form of Algorithm 4.3.2: each player selects a least best response to
the preceding joint strategy. -/
theorem algorithm_4_3_2_product [∀ i, PartialOrder (X i)] {G : Game ι X}
    {x : ℕ → ∀ i, X i} : G.GeneratesSimultaneousProduct x ↔
      IsLeast G.S (x 0) ∧ ∀ k i, IsLeast (G.bestResponse i (x k)) (x (k + 1) i) :=
  leastIteration_iff.trans (and_congr_right fun _ => forall_congr' fun _ => isLeast_univ_pi)

/-- If `S = ×ᵢ Sᵢ`, then in Algorithm 4.3.2 each player individually selects the least best response
to the preceding joint strategy (Topkis, pp. 185 and 191). -/
theorem claim_4_3_simultaneous_product [Fintype ι] [∀ i, PartialOrder (X i)] {G : Game ι X}
    (hP : G.IsProduct) {x : ℕ → ∀ i, X i} :
    G.GeneratesSimultaneous x ↔ G.GeneratesSimultaneousProduct x := by
  rw [algorithm_4_3_2, algorithm_4_3_2_product]
  constructor
  · rintro ⟨h0, hs⟩
    have hS : ∀ k, x k ∈ G.S := fun k => by
      cases k with
      | zero => exact h0.1
      | succ k => exact (hs k).1.1.1
    refine ⟨h0, fun k => isLeast_univ_pi.1 ?_⟩
    rw [← claim_4_1_bestJointResponse_product hP (hS k)]
    exact hs k
  · rintro ⟨h0, hs⟩
    have hS : ∀ k, x k ∈ G.S := fun k => by
      cases k with
      | zero => exact h0.1
      | succ k => rw [hP]; exact fun i _ => Game.feasible_subset G i (x k) (hs k i).1.1
    refine ⟨h0, fun k => ?_⟩
    rw [claim_4_1_bestJointResponse_product hP (hS k)]
    exact isLeast_univ_pi.2 (hs k)

/-- Equilibrium points as fixed points, for a feasible joint strategy. -/
theorem equilibrium_iff_fixed [Fintype ι] {G : Game ι X} {x : ∀ i, X i} (hx : x ∈ G.S) :
    G.IsEquilibrium x ↔ x ∈ G.bestJointResponse x :=
  (Set.ext_iff.1 (lemma_4_2_1 G) x).trans (and_iff_right hx)

/-- Equilibrium points as fixed points of the product of the best responses. -/
theorem equilibrium_iff_fixed_product {G : Game ι X} {x : ∀ i, X i} (hx : x ∈ G.S) :
    G.IsEquilibrium x ↔ x ∈ Set.univ.pi fun i => G.bestResponse i x :=
  (Set.ext_iff.1 (lemma_4_2_1_product G) x).trans (and_iff_right hx)

variable [∀ i, Lattice (X i)]

/-! ### Theorem 4.3.3 for a generated sequence -/

/-- **Theorem 4.3.3**, all parts that need no topology, with the condition at feasible points, for a
sequence generated by Algorithm 4.3.2. The last part is used for Theorem 4.3.4. -/
theorem theorem_4_3_3_generated [Fintype ι] {G : Game ι X} (hG : G.IsCrossSupermodular G)
    {x : ℕ → ∀ i, X i} (hx : G.GeneratesSimultaneous x) :
    (∀ k, x k ∈ G.S) ∧ Monotone x ∧ (∀ k, x (k + 1) = x k → G.IsEquilibrium (x k)) ∧
    (∀ k l, k ≤ l → G.IsEquilibrium (x k) → x l = x k) ∧
    (∀ q, ChainBound G.S q → ∃ k ≤ q - 1, G.IsEquilibrium (x k)) ∧
    ∀ e, G.IsEquilibrium e → ∀ k, x k ≤ e := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := leastIteration_generated (fun _ _ _ hy => hy.1.1)
    (fun _ _ _ _ hxz => lemma_4_2_2_f_feasible hG hxz) hx
  refine ⟨h1, h2, fun k h => (equilibrium_iff_fixed (h1 k)).2 (h3 k h),
    fun k l hkl h => h4 k l hkl ((equilibrium_iff_fixed (h1 k)).1 h), fun q hq => ?_,
    fun e he => h6 e he.1 ((equilibrium_iff_fixed he.1).1 he)⟩
  obtain ⟨k, hk, h⟩ := h5 q hq
  exact ⟨k, hk, (equilibrium_iff_fixed (h1 k)).2 h⟩

/-- The product form of `theorem_4_3_3_generated`: an arbitrary set of players, `S = ×ᵢ Sᵢ`, and the
ordinal condition at feasible points. -/
theorem theorem_4_3_3_generated_product {G : Game ι X} (hG : G.IsCrossQuasisupermodular G)
    (hP : G.IsProduct) {x : ℕ → ∀ i, X i} (hx : G.GeneratesSimultaneousProduct x) :
    (∀ k, x k ∈ G.S) ∧ Monotone x ∧ (∀ k, x (k + 1) = x k → G.IsEquilibrium (x k)) ∧
    (∀ k l, k ≤ l → G.IsEquilibrium (x k) → x l = x k) ∧
    (∀ q, ChainBound G.S q → ∃ k ≤ q - 1, G.IsEquilibrium (x k)) ∧
    ∀ e, G.IsEquilibrium e → ∀ k, x k ≤ e := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := leastIteration_generated
    (fun x _ => productResponse_subset hP x)
    (fun _ _ _ _ hxz => lemma_4_2_2_f_product hG hxz) hx
  refine ⟨h1, h2, fun k h => (equilibrium_iff_fixed_product (h1 k)).2 (h3 k h),
    fun k l hkl h => h4 k l hkl ((equilibrium_iff_fixed_product (h1 k)).1 h), fun q hq => ?_,
    fun e he => h6 e he.1 ((equilibrium_iff_fixed_product he.1).1 he)⟩
  obtain ⟨k, hk, h⟩ := h5 q hq
  exact ⟨k, hk, (equilibrium_iff_fixed_product (h1 k)).2 h⟩

/-- The stopping rule (Topkis, p. 191): `x^k` is an equilibrium point if and only if step (b) leaves
it unchanged, and this happens for some `k ≤ q - 1` if the chains in `S` have at most `q`
elements. (The printed version compares with the preceding joint strategy, see
`claim_4_3_3_stopping_printed_false`.) -/
theorem claim_4_3_3_stopping_rule [Fintype ι] {G : Game ι X} (hG : G.IsCrossSupermodular G)
    {x : ℕ → ∀ i, X i} (hx : G.GeneratesSimultaneous x) :
    (∀ k, G.IsEquilibrium (x k) ↔ x (k + 1) = x k) ∧
      ∀ q, ChainBound G.S q → ∃ k ≤ q - 1, x (k + 1) = x k := by
  obtain ⟨-, -, h1, h2, h3, -⟩ := theorem_4_3_3_generated hG hx
  refine ⟨fun k => ⟨h2 k (k + 1) (Nat.le_succ k), h1 k⟩, fun q hq => ?_⟩
  obtain ⟨k, hk, h⟩ := h3 q hq
  exact ⟨k, hk, h2 k (k + 1) (Nat.le_succ k) h⟩

/-- The step (b) problem can be restricted to joint strategies that are at least `x^k`: the best
joint responses do not change (Topkis, p. 191). -/
theorem claim_4_3_3_restricted [Fintype ι] {G : Game ι X} (hG : G.IsCrossSupermodular G)
    {x : ℕ → ∀ i, X i} (hx : G.GeneratesSimultaneous x) (k : ℕ) :
    argmaxOn (fun y => G.jointPayoff y (x k)) (G.responses (x k) ∩ Set.Ici (x k)) =
      G.bestJointResponse (x k) := by
  have h1 := (algorithm_4_3_2.1 hx).2 k
  have h2 : x k ≤ x (k + 1) := (theorem_4_3_3_generated hG hx).2.1 (Nat.le_succ k)
  ext y
  constructor
  · exact fun hy => ⟨hy.1.1, fun w hw => (h1.1.2 w hw).trans (hy.2 _ ⟨h1.1.1, h2⟩)⟩
  · exact fun hy => ⟨⟨hy.1, h2.trans (h1.2 hy)⟩, fun w hw => hy.2 w hw.1⟩

/-- An equilibrium point generated by Algorithm 4.3.2 is the least equilibrium point. -/
theorem claim_4_3_3_least [Fintype ι] {G : Game ι X} (hG : G.IsCrossSupermodular G)
    {x : ℕ → ∀ i, X i} (hx : G.GeneratesSimultaneous x) {k : ℕ} (he : G.IsEquilibrium (x k)) :
    IsLeast {e | G.IsEquilibrium e} (x k) :=
  ⟨he, fun e he' => (theorem_4_3_3_generated hG hx).2.2.2.2.2 e he' k⟩

/-- If `qᵢ` bounds the number of elements of the chains in `Sᵢ`, then Algorithm 4.3.2 generates an
equilibrium point in at most `∑ᵢ (qᵢ - 1)` iterations of step (b) (Topkis, p. 193). -/
theorem claim_4_3_3_strategy_bound [Fintype ι] {G : Game ι X} (hG : G.IsCrossSupermodular G)
    {x : ℕ → ∀ i, X i} (hx : G.GeneratesSimultaneous x) {q : ι → ℕ}
    (hq : ∀ i, ChainBound (G.strategies i) (q i)) :
    ∃ k ≤ ∑ i, (q i - 1), G.IsEquilibrium (x k) := by
  have h1 : ChainBound G.S (∑ i, (q i - 1) + 1) :=
    (claim_4_3_product_chainBound hq).mono fun x hx i _ => ⟨x, hx, rfl⟩
  exact (theorem_4_3_3_generated hG hx).2.2.2.2.1 _ h1

/-! ### Theorem 4.3.3 -/

/-- **Theorem 4.3.3(b)** (Topkis, p. 192). A joint strategy that appears two successive times in the
sequence generated by Algorithm 4.3.2 is an equilibrium point. -/
theorem theorem_4_3_3_b [Fintype ι] {G : Game ι X} (hG : G.IsSupermodular)
    {x : ℕ → ∀ i, X i} (hx : G.GeneratesSimultaneous x) {k : ℕ} (h : x (k + 1) = x k) :
    G.IsEquilibrium (x k) :=
  (theorem_4_3_3_generated hG.cross hx).2.2.1 k h

/-- **Theorem 4.3.3(c)** (Topkis, p. 192). If Algorithm 4.3.2 generates an equilibrium point, then
it generates the same equilibrium point at each subsequent iteration. -/
theorem theorem_4_3_3_c [Fintype ι] {G : Game ι X} (hG : G.IsSupermodular)
    {x : ℕ → ∀ i, X i} (hx : G.GeneratesSimultaneous x) {k l : ℕ} (hkl : k ≤ l)
    (he : G.IsEquilibrium (x k)) : x l = x k :=
  (theorem_4_3_3_generated hG.cross hx).2.2.2.1 k l hkl he

/-- **Theorem 4.3.3(d)** (Topkis, p. 192). If `q` is an upper bound on the number of elements in any
chain contained in `S`, then Algorithm 4.3.2 generates an equilibrium point in at most `q - 1`
iterations of step (b). The book has a finite set `S`; the bound `q` is enough here. -/
theorem theorem_4_3_3_d [Fintype ι] {G : Game ι X} (hG : G.IsSupermodular)
    {x : ℕ → ∀ i, X i} (hx : G.GeneratesSimultaneous x) {q : ℕ} (hq : ChainBound G.S q) :
    ∃ k ≤ q - 1, G.IsEquilibrium (x k) :=
  (theorem_4_3_3_generated hG.cross hx).2.2.2.2.1 q hq

variable [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)]

/-- Algorithm 4.3.2 does not stop: the condition at feasible points. -/
theorem simultaneous_generates [Fintype ι] {G : Game ι X} (hG : G.IsCrossSupermodular G)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    ∃ x, G.GeneratesSimultaneous x :=
  leastIteration_exists ((topology_isSubcomplete_of_isCompact
    (inducedLE_self_iff.1 hG.inducedLE) hc).exists_isLeast hne) (fun _ _ _ hy => hy.1.1)
    fun x hx => (lemma_4_2_2_d_feasible hG hc hx fun i => husc i x (Game.mem_others hx i)).2

/-- The product form of Algorithm 4.3.2 does not stop. -/
theorem simultaneousProduct_generates {G : Game ι X} (hG : G.IsCrossQuasisupermodular G)
    (hP : G.IsProduct) (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    ∃ x, G.GeneratesSimultaneousProduct x :=
  leastIteration_exists ((topology_isSubcomplete_of_isCompact
    (inducedLE_self_iff.1 hG.inducedLE) hc).exists_isLeast hne)
    (fun x _ => productResponse_subset hP x) fun x hx =>
      let h := lemma_4_2_2_b_product hG hc hx fun i => husc i x (Game.mem_others hx i)
      h.2.2.2.exists_isLeast h.1

/-- **Theorem 4.3.3**, all parts, with the condition at feasible points. -/
theorem theorem_4_3_3_feasible [Fintype ι] {G : Game ι X} (hG : G.IsCrossSupermodular G)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    ∃ x, G.GeneratesSimultaneous x ∧ (∀ k, x k ∈ G.S) ∧ Monotone x ∧
      (∃ x' ∈ G.S, Filter.Tendsto x Filter.atTop (nhds x')) ∧
      (∀ k, x (k + 1) = x k → G.IsEquilibrium (x k)) ∧
      (∀ k l, k ≤ l → G.IsEquilibrium (x k) → x l = x k) ∧
      ∀ q, ChainBound G.S q → ∃ k ≤ q - 1, G.IsEquilibrium (x k) := by
  obtain ⟨x, hx⟩ := simultaneous_generates hG hne hc husc
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := theorem_4_3_3_generated hG hx
  obtain ⟨x', h6, h7, -⟩ := algorithm_monotone_limit hc h2 h1
  exact ⟨x, hx, h1, h2, ⟨x', h6, h7⟩, h3, h4, h5⟩

/-- **Theorem 4.3.3(a)** (Topkis, p. 191). In a supermodular game with `S` nonempty and compact and
each payoff function upper semicontinuous in the own strategy, Algorithm 4.3.2 never stops, the
sequence `x^k` is increasing, and it converges to a point of `S`. -/
theorem theorem_4_3_3_a [Fintype ι] {G : Game ι X} (hG : G.IsSupermodular)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    ∃ x, G.GeneratesSimultaneous x ∧ (∀ k, x k ∈ G.S) ∧ Monotone x ∧
      ∃ x' ∈ G.S, Filter.Tendsto x Filter.atTop (nhds x') :=
  let ⟨x, h1, h2, h3, h4, _⟩ := theorem_4_3_3_feasible hG.cross hne hc husc
  ⟨x, h1, h2, h3, h4⟩

/-- **Theorem 4.3.3** in the book's setting, all parts: finitely many players and strategies in
`ℝ^{mᵢ}` (Topkis, pp. 191-192). -/
theorem theorem_4_3_3_euclidean {ι : Type*} [DecidableEq ι] [Fintype ι] {κ : ι → Type*}
    {G : Game ι fun i => κ i → ℝ} (hG : G.IsSupermodular) (hne : G.S.Nonempty)
    (hc : IsCompact G.S) (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    ∃ x, G.GeneratesSimultaneous x ∧ (∀ k, x k ∈ G.S) ∧ Monotone x ∧
      (∃ x' ∈ G.S, Filter.Tendsto x Filter.atTop (nhds x')) ∧
      (∀ k, x (k + 1) = x k → G.IsEquilibrium (x k)) ∧
      (∀ k l, k ≤ l → G.IsEquilibrium (x k) → x l = x k) ∧
      ∀ q, ChainBound G.S q → ∃ k ≤ q - 1, G.IsEquilibrium (x k) :=
  theorem_4_3_3_feasible hG.cross hne hc husc

/-- **Theorem 4.3.3**, all parts, for an arbitrary set of players and `S = ×ᵢ Sᵢ`, with the ordinal
condition at feasible points. -/
theorem theorem_4_3_3_product_feasible {G : Game ι X} (hG : G.IsCrossQuasisupermodular G)
    (hP : G.IsProduct)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    ∃ x, G.GeneratesSimultaneousProduct x ∧ (∀ k, x k ∈ G.S) ∧ Monotone x ∧
      (∃ x' ∈ G.S, Filter.Tendsto x Filter.atTop (nhds x')) ∧
      (∀ k, x (k + 1) = x k → G.IsEquilibrium (x k)) ∧
      (∀ k l, k ≤ l → G.IsEquilibrium (x k) → x l = x k) ∧
      ∀ q, ChainBound G.S q → ∃ k ≤ q - 1, G.IsEquilibrium (x k) := by
  obtain ⟨x, hx⟩ := simultaneousProduct_generates hG hP hne hc husc
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := theorem_4_3_3_generated_product hG hP hx
  obtain ⟨x', h6, h7, -⟩ := algorithm_monotone_limit hc h2 h1
  exact ⟨x, hx, h1, h2, ⟨x', h6, h7⟩, h3, h4, h5⟩

/-- **Theorem 4.3.3** for quasisupermodular games with an arbitrary set of players and
`S = ×ᵢ Sᵢ`, all parts (Topkis, p. 195). -/
theorem theorem_4_3_3_quasi {G : Game ι X} (hG : G.IsQuasisupermodular) (hP : G.IsProduct)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    ∃ x, G.GeneratesSimultaneousProduct x ∧ (∀ k, x k ∈ G.S) ∧ Monotone x ∧
      (∃ x' ∈ G.S, Filter.Tendsto x Filter.atTop (nhds x')) ∧
      (∀ k, x (k + 1) = x k → G.IsEquilibrium (x k)) ∧
      (∀ k l, k ≤ l → G.IsEquilibrium (x k) → x l = x k) ∧
      ∀ q, ChainBound G.S q → ∃ k ≤ q - 1, G.IsEquilibrium (x k) :=
  theorem_4_3_3_product_feasible hG.cross hP hne hc husc

/-- **Theorem 4.3.3** for a finite set `S`, without topology or semicontinuity: Algorithm 4.3.2 does
not stop, and it generates the least equilibrium point within the bound of part (d). -/
theorem theorem_4_3_3_finite {ι : Type*} [DecidableEq ι] [Fintype ι] {Y : ι → Type*}
    [∀ i, Lattice (Y i)] {G : Game ι Y} (hG : G.IsSupermodular) (hne : G.S.Nonempty)
    (hfin : G.S.Finite) :
    ∃ x, G.GeneratesSimultaneous x ∧
      ∀ q, ChainBound G.S q → ∃ k ≤ q - 1, IsLeast {e | G.IsEquilibrium e} (x k) := by
  let _ : ∀ i, TopologicalSpace (Y i) := fun _ => ⊥
  have _ : ∀ i, DiscreteTopology (Y i) := fun _ => ⟨rfl⟩
  have _ : ∀ i, OrderClosedTopology (Y i) := fun _ => ⟨isClosed_discrete _⟩
  obtain ⟨x, hx⟩ := simultaneous_generates hG.cross hne hfin.isCompact fun i x _ =>
    (continuous_of_discreteTopology.continuousOn).upperSemicontinuousOn
  refine ⟨x, hx, fun q hq => ?_⟩
  obtain ⟨k, h1, h2⟩ := theorem_4_3_3_d hG hx hq
  exact ⟨k, h1, claim_4_3_3_least hG.cross hx h2⟩

/-! ### Theorem 4.3.4 -/

omit [∀ i, Lattice (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- The first part of the proof of **Theorem 4.3.4** (Topkis, p. 194): if `x (k + 1)` is any best
joint response to `x k`, then a limit of the sequence in `S` is an equilibrium point. The game need
not be supermodular. -/
theorem theorem_4_3_4_run [Fintype ι] {G : Game ι X} (hlsc : IsLscCorrOn G.responses G.S)
    (hf : ∀ i, ContinuousOn (G.f i) G.S) {x : ℕ → ∀ i, X i} (hS : ∀ k, x k ∈ G.S)
    (hx : ∀ k, x (k + 1) ∈ G.bestJointResponse (x k)) {z : ∀ i, X i} (hz : z ∈ G.S)
    (hlim : Filter.Tendsto x Filter.atTop (nhds z)) : G.IsEquilibrium z := by
  refine (equilibrium_iff_fixed hz).2 ⟨Game.self_mem_responses hz, fun w hw => ?_⟩
  obtain ⟨v, hv, hvw⟩ := hlsc x hS z hz hlim w hw
  have key : ∀ (u : ℕ → ∀ i, X i) (b : ∀ i, X i), (∀ k, u k ∈ G.responses (x k)) →
      b ∈ G.responses z → Filter.Tendsto u Filter.atTop (nhds b) →
      Filter.Tendsto (fun k => G.jointPayoff (u k) (x k)) Filter.atTop
        (nhds (G.jointPayoff b z)) := by
    intro u b hu hb hub
    refine tendsto_finsetSum _ fun i _ => ?_
    exact (hf i _ (hb.2 i)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hlim.update i (tendsto_pi_nhds.1 hub i),
        Filter.Eventually.of_forall fun k => (hu k).2 i⟩)
  exact le_of_tendsto_of_tendsto' (key v w hv hw hvw)
    (key (fun k => x (k + 1)) z (fun k => (hx k).1) (Game.self_mem_responses hz)
      (hlim.comp (Filter.tendsto_add_atTop_nat 1))) fun k => (hx k).2 _ (hv k)

omit [∀ i, Lattice (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- The product form of `theorem_4_3_4_run`, for an arbitrary set of players (Topkis, p. 195). -/
theorem theorem_4_3_4_run_product {G : Game ι X} (hP : G.IsProduct)
    (hf : ∀ i, ContinuousOn (G.f i) G.S) {x : ℕ → ∀ i, X i} (hS : ∀ k, x k ∈ G.S)
    (hx : ∀ k i, x (k + 1) i ∈ G.bestResponse i (x k)) {z : ∀ i, X i} (hz : z ∈ G.S)
    (hlim : Filter.Tendsto x Filter.atTop (nhds z)) : G.IsEquilibrium z := by
  refine claim_4_1_equilibrium_iff.2 ⟨hz, fun i => ⟨Game.self_mem_feasible hz i, fun w hw => ?_⟩⟩
  have hw' : ∀ k, w ∈ G.feasible i (x k) := fun k => by
    rw [hP.feasible_eq (Game.mem_others (hS k) i)]
    exact Game.feasible_subset G i z hw
  have key : ∀ (u : ℕ → X i) (b : X i), (∀ k, u k ∈ G.feasible i (x k)) → b ∈ G.feasible i z →
      Filter.Tendsto u Filter.atTop (nhds b) →
      Filter.Tendsto (fun k => G.f i (Function.update (x k) i (u k))) Filter.atTop
        (nhds (G.f i (Function.update z i b))) := fun u b hu hb hub =>
    (hf i _ hb).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hlim.update i hub, Filter.Eventually.of_forall hu⟩)
  exact le_of_tendsto_of_tendsto' (key (fun _ => w) w hw' hw tendsto_const_nhds)
    (key (fun k => x (k + 1) i) (z i) (fun k => (hx k i).1) (Game.self_mem_feasible hz i)
      (tendsto_pi_nhds.1 (hlim.comp (Filter.tendsto_add_atTop_nat 1)) i))
    fun k => (hx k i).2 _ (hw' k)

/-- **Theorem 4.3.4** with the condition at feasible points. -/
theorem theorem_4_3_4_feasible [Fintype ι] {G : Game ι X} (hG : G.IsCrossSupermodular G)
    (hne : G.S.Nonempty) (hc : IsCompact G.S) (hlsc : IsLscCorrOn G.responses G.S)
    (hf : ∀ i, ContinuousOn (G.f i) G.S) :
    ∃ x x', G.GeneratesSimultaneous x ∧ Monotone x ∧
      Filter.Tendsto x Filter.atTop (nhds x') ∧ G.IsEquilibrium x' ∧
      IsLeast {e | G.IsEquilibrium e} x' := by
  obtain ⟨x, hx⟩ := simultaneous_generates hG hne hc fun i x _ => claim_4_3_continuous_usc hf i x
  obtain ⟨h1, h2, -, -, -, h3⟩ := theorem_4_3_3_generated hG hx
  obtain ⟨x', h4, h5, -⟩ := algorithm_monotone_limit hc h2 h1
  have he := theorem_4_3_4_run hlsc hf h1 (fun k => ((algorithm_4_3_2.1 hx).2 k).1) h4 h5
  exact ⟨x, x', hx, h2, h5, he, he, fun e he' => le_of_tendsto' h5 (h3 e he')⟩

/-- **Theorem 4.3.4** (Topkis, p. 194). In a supermodular game with `S` nonempty and compact, `S(x)`
a lower semicontinuous correspondence on `S`, and each payoff function continuous on `S`, the limit
of the increasing sequence generated by Algorithm 4.3.2 is an equilibrium point, and it is the least
equilibrium point. -/
theorem theorem_4_3_4 [Fintype ι] {G : Game ι X} (hG : G.IsSupermodular)
    (hne : G.S.Nonempty) (hc : IsCompact G.S) (hlsc : IsLscCorrOn G.responses G.S)
    (hf : ∀ i, ContinuousOn (G.f i) G.S) :
    ∃ x x', G.GeneratesSimultaneous x ∧ Monotone x ∧
      Filter.Tendsto x Filter.atTop (nhds x') ∧ G.IsEquilibrium x' ∧
      IsLeast {e | G.IsEquilibrium e} x' :=
  theorem_4_3_4_feasible hG.cross hne hc hlsc hf

/-- **Theorem 4.3.4** in the book's setting: strategies in `ℝ^{mᵢ}` (Topkis, p. 194). -/
theorem theorem_4_3_4_euclidean {ι : Type*} [DecidableEq ι] [Fintype ι] {κ : ι → Type*}
    {G : Game ι fun i => κ i → ℝ} (hG : G.IsSupermodular) (hne : G.S.Nonempty)
    (hc : IsCompact G.S) (hlsc : IsLscCorrOn G.responses G.S)
    (hf : ∀ i, ContinuousOn (G.f i) G.S) :
    ∃ x x', G.GeneratesSimultaneous x ∧ Monotone x ∧
      Filter.Tendsto x Filter.atTop (nhds x') ∧ G.IsEquilibrium x' ∧
      IsLeast {e | G.IsEquilibrium e} x' :=
  theorem_4_3_4_feasible hG.cross hne hc hlsc hf

/-- **Theorem 4.3.4** for an arbitrary set of players and `S = ×ᵢ Sᵢ`, with the ordinal condition at
feasible points. Lower semicontinuity of `S(x) = S` holds automatically. -/
theorem theorem_4_3_4_product_feasible {G : Game ι X} (hG : G.IsCrossQuasisupermodular G)
    (hP : G.IsProduct)
    (hne : G.S.Nonempty) (hc : IsCompact G.S) (hf : ∀ i, ContinuousOn (G.f i) G.S) :
    ∃ x x', G.GeneratesSimultaneousProduct x ∧ Monotone x ∧
      Filter.Tendsto x Filter.atTop (nhds x') ∧ G.IsEquilibrium x' ∧
      IsLeast {e | G.IsEquilibrium e} x' := by
  obtain ⟨x, hx⟩ := simultaneousProduct_generates hG hP hne hc
    fun i x _ => claim_4_3_continuous_usc hf i x
  obtain ⟨h1, h2, -, -, -, h3⟩ := theorem_4_3_3_generated_product hG hP hx
  obtain ⟨x', h4, h5, -⟩ := algorithm_monotone_limit hc h2 h1
  have he := theorem_4_3_4_run_product hP hf h1
    (fun k i => ((algorithm_4_3_2_product.1 hx).2 k i).1) h4 h5
  exact ⟨x, x', hx, h2, h5, he, he, fun e he' => le_of_tendsto' h5 (h3 e he')⟩

/-- **Theorem 4.3.4** for quasisupermodular games with an arbitrary set of players and
`S = ×ᵢ Sᵢ` (Topkis, p. 195). Lower semicontinuity of `S(x) = S` holds automatically. -/
theorem theorem_4_3_4_quasi {G : Game ι X} (hG : G.IsQuasisupermodular) (hP : G.IsProduct)
    (hne : G.S.Nonempty) (hc : IsCompact G.S) (hf : ∀ i, ContinuousOn (G.f i) G.S) :
    ∃ x x', G.GeneratesSimultaneousProduct x ∧ Monotone x ∧
      Filter.Tendsto x Filter.atTop (nhds x') ∧ G.IsEquilibrium x' ∧
      IsLeast {e | G.IsEquilibrium e} x' :=
  theorem_4_3_4_product_feasible hG.cross hP hne hc hf

/-! ### The algorithm that starts at the greatest element -/

omit [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- **Algorithm 4.3.2** modified as on p. 195 of Topkis: it starts at the greatest element of `S`,
and step (b) chooses the greatest best joint response. -/
def Game.GeneratesSimultaneousGreatest [Fintype ι] (G : Game ι X) (x : ℕ → ∀ i, X i) : Prop :=
  G.reversed.GeneratesSimultaneous x

omit [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- The steps of the modified algorithm in terms of the original order. -/
theorem algorithm_4_3_2_greatest [Fintype ι] {G : Game ι X} {x : ℕ → ∀ i, X i} :
    G.GeneratesSimultaneousGreatest x ↔
      IsGreatest G.S (x 0) ∧ ∀ k, IsGreatest (G.bestJointResponse (x k)) (x (k + 1)) :=
  algorithm_4_3_2 (G := G.reversed)

/-- **Theorem 4.3.3** for the algorithm that starts at the greatest element of `S` and chooses
greatest best joint responses: the sequence decreases (Topkis, p. 195). -/
theorem theorem_4_3_3_greatest [Fintype ι] {G : Game ι X} (hG : G.IsSupermodular)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    ∃ x, G.GeneratesSimultaneousGreatest x ∧ (∀ k, x k ∈ G.S) ∧ Antitone x ∧
      (∃ x' ∈ G.S, Filter.Tendsto x Filter.atTop (nhds x')) ∧
      (∀ k, x (k + 1) = x k → G.IsEquilibrium (x k)) ∧
      (∀ k l, k ≤ l → G.IsEquilibrium (x k) → x l = x k) ∧
      ∀ q, ChainBound G.S q → ∃ k ≤ q - 1, G.IsEquilibrium (x k) := by
  obtain ⟨x, h1, h2, h3, h4, h5, h6, h7⟩ :=
    theorem_4_3_3_feasible (G := G.reversed) hG.cross.reversed hne hc husc
  exact ⟨x, h1, h2, fun k l hkl => h3 hkl, h4, h5, h6,
    fun q hq => h7 q fun C hC hch => hq C hC hch.symm⟩

/-- **Theorem 4.3.4** for the algorithm that starts at the greatest element of `S` and chooses
greatest best joint responses: the sequence decreases to the greatest equilibrium point
(Topkis, p. 195). -/
theorem theorem_4_3_4_greatest [Fintype ι] {G : Game ι X} (hG : G.IsSupermodular)
    (hne : G.S.Nonempty) (hc : IsCompact G.S) (hlsc : IsLscCorrOn G.responses G.S)
    (hf : ∀ i, ContinuousOn (G.f i) G.S) :
    ∃ x x', G.GeneratesSimultaneousGreatest x ∧ Antitone x ∧
      Filter.Tendsto x Filter.atTop (nhds x') ∧ G.IsEquilibrium x' ∧
      IsGreatest {e | G.IsEquilibrium e} x' := by
  obtain ⟨x, x', h1, h2, h3, h4, h5⟩ :=
    theorem_4_3_4_feasible (G := G.reversed) hG.cross.reversed hne hc hlsc hf
  exact ⟨x, x', h1, fun k l hkl => h2 hkl, h3, h4, h5⟩

omit [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- The product form of Algorithm 4.3.2, started at the greatest element of `S` and with greatest
best responses. -/
def Game.GeneratesSimultaneousProductGreatest (G : Game ι X) (x : ℕ → ∀ i, X i) : Prop :=
  G.reversed.GeneratesSimultaneousProduct x

omit [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- The steps of the modified product form in terms of the original order. -/
theorem algorithm_4_3_2_product_greatest {G : Game ι X} {x : ℕ → ∀ i, X i} :
    G.GeneratesSimultaneousProductGreatest x ↔
      IsGreatest G.S (x 0) ∧ ∀ k i, IsGreatest (G.bestResponse i (x k)) (x (k + 1) i) :=
  algorithm_4_3_2_product (G := G.reversed)

/-- Quasisupermodular games with an arbitrary set of players and `S = ×ᵢ Sᵢ`: started at the
greatest element of `S`, the algorithm decreases to the greatest equilibrium point
(Topkis, p. 195). -/
theorem theorem_4_3_4_quasi_greatest {G : Game ι X} (hG : G.IsQuasisupermodular)
    (hP : G.IsProduct) (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (hf : ∀ i, ContinuousOn (G.f i) G.S) :
    ∃ x x', G.GeneratesSimultaneousProductGreatest x ∧ Antitone x ∧
      Filter.Tendsto x Filter.atTop (nhds x') ∧ G.IsEquilibrium x' ∧
      IsGreatest {e | G.IsEquilibrium e} x' := by
  obtain ⟨x, x', h1, h2, h3, h4, h5⟩ :=
    theorem_4_3_4_product_feasible (G := G.reversed) hG.cross.reversed hP hne hc hf
  exact ⟨x, x', h1, fun k l hkl => h2 hkl, h3, h4, h5⟩

/-- **Theorem 4.3.3** for quasisupermodular games with an arbitrary set of players and
`S = ×ᵢ Sᵢ`, for the algorithm that starts at the greatest element of `S` (Topkis, p. 195). -/
theorem theorem_4_3_3_quasi_greatest {G : Game ι X} (hG : G.IsQuasisupermodular)
    (hP : G.IsProduct) (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    ∃ x, G.GeneratesSimultaneousProductGreatest x ∧ (∀ k, x k ∈ G.S) ∧ Antitone x ∧
      (∃ x' ∈ G.S, Filter.Tendsto x Filter.atTop (nhds x')) ∧
      (∀ k, x (k + 1) = x k → G.IsEquilibrium (x k)) ∧
      (∀ k l, k ≤ l → G.IsEquilibrium (x k) → x l = x k) ∧
      ∀ q, ChainBound G.S q → ∃ k ≤ q - 1, G.IsEquilibrium (x k) := by
  obtain ⟨x, h1, h2, h3, h4, h5, h6, h7⟩ :=
    theorem_4_3_3_product_feasible (G := G.reversed) hG.cross.reversed hP hne hc husc
  exact ⟨x, h1, h2, fun k l hkl => h3 hkl, h4, h5, h6,
    fun q hq => h7 q fun C hC hch => hq C hC hch.symm⟩

/-! ### Any best joint responses that keep the sequence increasing -/

omit [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- Suppose that `x 0` is the least element of `S` and that `x (k + 1)` is any best joint response
to `x k` with `x k ≤ x (k + 1)`, for `k < T`. If `x T` has a best joint response, then it has one
that is at least `x T` (Topkis, p. 195). -/
theorem claim_4_3_3_any_optimal_step [Fintype ι] {G : Game ι X} (hG : G.IsSupermodular)
    {x : ℕ → ∀ i, X i} {T : ℕ} (h0 : IsLeast G.S (x 0))
    (hs : ∀ k < T, x (k + 1) ∈ G.bestJointResponse (x k) ∧ x k ≤ x (k + 1))
    (hne : (G.bestJointResponse (x T)).Nonempty) :
    ∃ z ∈ G.bestJointResponse (x T), x T ≤ z := by
  obtain ⟨z, hz⟩ := hne
  cases T with
  | zero => exact ⟨z, hz, h0.2 hz.1.1⟩
  | succ T =>
    obtain ⟨h1, h2⟩ := hs T (Nat.lt_succ_self T)
    exact ⟨_, (lemma_4_2_2_f_feasible hG.cross h2 h1 hz).2, le_sup_left⟩

/-- Algorithm 4.3.2 with any best joint responses for which the sequence increases (Topkis, p. 195):
the sequence converges, parts (b) and (d) of Theorem 4.3.3 hold, and under the hypotheses of
Theorem 4.3.4 the limit is an equilibrium point. The start may be any feasible joint strategy, and
the game need not be supermodular. -/
theorem claim_4_3_3_any_optimal [Fintype ι] {G : Game ι X} (hc : IsCompact G.S)
    {x : ℕ → ∀ i, X i} (h0 : x 0 ∈ G.S) (hx : ∀ k, x (k + 1) ∈ G.bestJointResponse (x k))
    (hmono : Monotone x) :
    (∀ k, x (k + 1) = x k → G.IsEquilibrium (x k)) ∧
    (∀ q, ChainBound G.S q → ∃ k ≤ q - 1, G.IsEquilibrium (x k)) ∧
    ∃ x' ∈ G.S, Filter.Tendsto x Filter.atTop (nhds x') ∧
      (IsLscCorrOn G.responses G.S → (∀ i, ContinuousOn (G.f i) G.S) → G.IsEquilibrium x') := by
  have hS : ∀ k, x k ∈ G.S := fun k => by
    cases k with
    | zero => exact h0
    | succ k => exact (hx k).1.1
  obtain ⟨x', h1, h2, -⟩ := algorithm_monotone_limit hc hmono hS
  refine ⟨fun k h => (equilibrium_iff_fixed (hS k)).2 ?_, fun q hq => ?_, x', h1, h2,
    fun hlsc hf => theorem_4_3_4_run hlsc hf hS hx h1 h2⟩
  · have := hx k
    rwa [h] at this
  · obtain ⟨k, hk, h⟩ := iteration_bound hS hx hmono hq
    exact ⟨k, hk, (equilibrium_iff_fixed (hS k)).2 h⟩

end Topkis.SupermodularGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Examples 4.3.1 and 4.3.4, and limits of the statements on the algorithms

Topkis, *Supermodularity and Complementarity*, pp. 188, 191, 193 and 195.

* Examples 4.3.1 and 4.3.4: 20 players with 10 strategies each, `10 ^ 20` feasible joint strategies,
  and at most 3421 and 180 iterations.
* `claim_4_3_3_stopping_printed_false`: an equilibrium point generated by Algorithm 4.3.2 need not
  be the same as the preceding joint strategy (p. 191).
* `claim_4_3_1_any_optimal_not_least`, `claim_4_3_3_any_optimal_not_least`: if any best responses
  are allowed, then the algorithm can leave an equilibrium point, and the limit need not be the
  least equilibrium point.
* `claim_4_3_no_convergence`: a finite two-player zero-sum game in which no sequence of alternating
  best responses converges (p. 185).
* `claim_4_3_infinite_instance`: a game with an infinite `S` that satisfies all hypotheses of
  Theorems 4.3.2 and 4.3.4.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

/-! ### Examples 4.3.1 and 4.3.4 -/

/-- The set `S = {1, ..., 10} ^ 20` of Examples 4.3.1 and 4.3.4. -/
def strategies431 : Set (Fin 20 → ℝ) := {x | ∀ i, ∃ m : ℕ, 1 ≤ m ∧ m ≤ 10 ∧ x i = m}

/-- `S` is the product of 20 sets with 10 elements. -/
theorem example_4_3_1_card :
    strategies431.ncard = 10 ^ 20 ∧ strategies431.Finite ∧ strategies431.Nonempty ∧
      ∀ i, ((fun x : Fin 20 → ℝ => x i) '' strategies431).encard ≤ (10 : ℕ) := by
  let A : Set ℝ := (fun m : ℕ => (m : ℝ)) '' (Finset.Icc 1 10 : Set ℕ)
  have hA : A.encard = (10 : ℕ) := by
    rw [Set.InjOn.encard_image Nat.cast_injective.injOn, Set.encard_coe_eq_coe_finsetCard,
      Nat.card_Icc]
  have hS : strategies431 = Set.univ.pi fun _ => A := by
    ext x
    simp only [strategies431, A, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_image,
      Finset.coe_Icc, Set.mem_Icc]
    exact forall_congr' fun i => exists_congr fun m =>
      ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2.symm⟩, fun h => ⟨h.1.1, h.1.2, h.2.symm⟩⟩
  have hc : strategies431.encard = ((10 ^ 20 : ℕ) : ℕ∞) := by
    rw [hS, Set.encard_pi_eq_prod_encard]
    simp only [hA, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_cast
  refine ⟨by rw [Set.ncard_def, hc, ENat.toNat_natCast], Set.finite_of_encard_eq_coe hc,
    ⟨fun _ => 1, fun _ => ⟨1, le_rfl, by norm_num, by simp⟩⟩, fun i => ?_⟩
  rw [← hA]
  refine Set.encard_le_encard ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [hS] at hx
  exact hx i trivial

/-- **Example 4.3.1** (Topkis, p. 188). In each supermodular game with 20 players and
`S = {1, ..., 10} ^ 20` there are `10 ^ 20` feasible joint strategies, but Algorithm 4.3.1 generates
an equilibrium point, the least one, in at most
`(n - 1) ∑ᵢ qᵢ - n² + n + 1 = 19 · 200 - 400 + 20 + 1 = 3421` iterations of step (b). -/
theorem example_4_3_1 {G : Game (Fin 20) fun _ => ℝ} (hG : G.IsSupermodular)
    (hS : G.S = strategies431) :
    G.S.ncard = 10 ^ 20 ∧ (∀ i, ChainBound (G.strategies i) 10) ∧
    roundRobinBound 20 (fun _ => 10) = 3421 ∧
    ∃ x, G.GeneratesRoundRobin x ∧ ∃ k i, 1 ≤ i ∧ i ≤ 20 ∧ k * 20 + i ≤ 3421 ∧
      IsLeast {e | G.IsEquilibrium e} (x k i) := by
  obtain ⟨h1, h2, h3, h4⟩ := example_4_3_1_card
  rw [← hS] at h1 h2 h3 h4
  have h5 : ∀ i, ChainBound (G.strategies i) 10 := fun i => chainBound_of_encard_le (h4 i)
  have h6 : roundRobinBound 20 (fun _ => 10) = 3421 := by
    rw [claim_4_3_1_bound_const]; norm_num
  obtain ⟨x, hx, h7⟩ := theorem_4_3_1_finite hG.isQuasisupermodular h3 h2
  obtain ⟨k, i, h8, h9, h10, h11⟩ := h7 _ h5
  rw [h6] at h10
  exact ⟨h1, h5, h6, x, hx, k, i, h8, h9, by exact_mod_cast h10, h11⟩

/-- **Example 4.3.4** (Topkis, p. 193). In the games of Example 4.3.1 the chains in `S` have at most
`q = 20 · 9 + 1 = 181` elements, and Algorithm 4.3.2 generates an equilibrium point, the least one,
in at most `180` iterations of step (b). -/
theorem example_4_3_4 {G : Game (Fin 20) fun _ => ℝ} (hG : G.IsSupermodular)
    (hS : G.S = strategies431) :
    G.S.ncard = 10 ^ 20 ∧ ChainBound G.S 181 ∧
    ∃ x, G.GeneratesSimultaneous x ∧ ∃ k ≤ 180, IsLeast {e | G.IsEquilibrium e} (x k) := by
  obtain ⟨h1, h5, -⟩ := example_4_3_1 hG hS
  obtain ⟨-, h2, h3, -⟩ := example_4_3_1_card
  rw [← hS] at h2 h3
  have h6 : ChainBound G.S 181 := by
    have h7 := (claim_4_3_product_chainBound h5).mono
      (show G.S ⊆ Set.univ.pi G.strategies from fun x hx i _ => ⟨x, hx, rfl⟩)
    simpa using h7
  obtain ⟨x, hx, h7⟩ := theorem_4_3_3_finite hG h3 h2
  exact ⟨h1, h6, x, hx, h7 181 h6⟩

/-- A game to which Examples 4.3.1 and 4.3.4 apply: `fᵢ(x) = xᵢ ∑_{j ≠ i} xⱼ`. -/
theorem example_4_3_1_instance : ∃ G : Game (Fin 20) fun _ => ℝ, G.S = strategies431 ∧
    G.IsSupermodular ∧ ∀ i, G.f i = fun x => x i * ∑ j ∈ Finset.univ.erase i, x j := by
  refine ⟨⟨strategies431, fun i x => x i * ∑ j ∈ Finset.univ.erase i, x j⟩, rfl, ?_, fun _ => rfl⟩
  refine ⟨⟨fun p hp q hq i => ?_, fun p hp q hq i => ?_⟩, fun i x _ a _ b _ => ?_, ?_⟩
  · rcases le_total (p i) (q i) with h | h
    · simpa [h] using hq i
    · simpa [h] using hp i
  · rcases le_total (p i) (q i) with h | h
    · simpa [h] using hp i
    · simpa [h] using hq i
  · rcases le_total a b with h | h
    · rw [sup_eq_right.2 h, inf_eq_left.2 h]; linarith
    · rw [sup_eq_left.2 h, inf_eq_right.2 h]
  · intro i a _ b _ hab x _ z _ hxz
    have key : ∀ (w : Fin 20 → ℝ) (c : ℝ), ∑ j ∈ Finset.univ.erase i, Function.update w i c j =
        ∑ j ∈ Finset.univ.erase i, w j := fun w c =>
      Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
    have h1 : ∑ j ∈ Finset.univ.erase i, x j ≤ ∑ j ∈ Finset.univ.erase i, z j :=
      Finset.sum_le_sum fun j hj => hxz j (Finset.ne_of_mem_erase hj)
    simp only [key, Function.update_self]
    have := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hab)
    linarith

/-! ### A game in which best responses do not converge -/

/-- Joint strategies generated by successive best responses need not converge, even in a very simple
game (Topkis, p. 185): in the zero-sum game with `S = {0, 1}²`, `f₁(x) = -(x₁ - x₂)²` and `f₂ = -f₁`
Algorithm 4.3.1 does not stop, and no run of round-robin optimization converges, whatever the start
and the best responses. The game is not supermodular. -/
theorem claim_4_3_no_convergence : ∃ G : Game (Fin 2) fun _ => ℝ, G.S.Finite ∧ G.S.Nonempty ∧
    (∀ x, G.f 0 x + G.f 1 x = 0) ∧ (∃ x, G.GeneratesRoundRobin x) ∧
    (∀ x, G.IsBestReplyRun x → ¬ ∃ z, Filter.Tendsto (roundRobinIterate x) Filter.atTop (nhds z)) ∧
    ¬ G.IsSupermodular := by
  let G : Game (Fin 2) fun _ => ℝ := ⟨{x | ∀ i, x i = 0 ∨ x i = 1},
    fun i x => if i = 0 then -(x 0 - x 1) ^ 2 else (x 0 - x 1) ^ 2⟩
  have hfeas : ∀ i, ∀ x ∈ G.S, ∀ y, y ∈ G.feasible i x ↔ y = 0 ∨ y = 1 := by
    intro i x hx y
    refine ⟨fun h => by simpa using h i, fun h j => ?_⟩
    by_cases hj : j = i
    · subst hj; simpa using h
    · simpa [hj] using hx j
  have hb0 : ∀ x ∈ G.S, G.bestResponse 0 x = {x 1} := by
    intro x hx
    have hf : ∀ y, G.f 0 (Function.update x 0 y) = -(y - x 1) ^ 2 := fun y => by simp [G]
    ext y
    constructor
    · intro hy
      have h1 : G.f 0 (Function.update x 0 (x 1)) ≤ G.f 0 (Function.update x 0 y) :=
        hy.2 _ ((hfeas 0 x hx _).2 (hx 1))
      rw [hf, hf] at h1
      have h2 : (y - x 1) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
    · rintro rfl
      refine ⟨(hfeas 0 x hx _).2 (hx 1), fun y _ => ?_⟩
      change G.f 0 (Function.update x 0 y) ≤ G.f 0 (Function.update x 0 (x 1))
      rw [hf, hf]
      linarith [sq_nonneg (y - x 1)]
  have hb1 : ∀ x ∈ G.S, G.bestResponse 1 x = {1 - x 0} := by
    intro x hx
    have hf : ∀ y, G.f 1 (Function.update x 1 y) = (x 0 - y) ^ 2 := fun y => by simp [G]
    have hmem : 1 - x 0 ∈ G.feasible 1 x := (hfeas 1 x hx _).2 (by
      rcases hx 0 with h | h <;> simp [h])
    ext y
    constructor
    · intro hy
      have h1 : G.f 1 (Function.update x 1 (1 - x 0)) ≤ G.f 1 (Function.update x 1 y) :=
        hy.2 _ hmem
      rw [hf, hf] at h1
      change y = 1 - x 0
      rcases hx 0 with h | h <;> rcases (hfeas 1 x hx y).1 hy.1 with k | k <;>
        first
        | (norm_num [h, k]; done)
        | (exfalso; norm_num [h, k] at h1)
    · rintro rfl
      refine ⟨hmem, fun y hy => ?_⟩
      change G.f 1 (Function.update x 1 y) ≤ G.f 1 (Function.update x 1 (1 - x 0))
      rw [hf, hf]
      rcases hx 0 with h | h <;> rcases (hfeas 1 x hx y).1 hy with k | k <;>
        norm_num [h, k]
  have h0 : IsLeast G.S fun _ => 0 := ⟨fun _ => Or.inl rfl, fun y hy i => by
    rcases hy i with h | h <;> rw [h]
    exact zero_le_one⟩
  have hfin : G.S.Finite := by
    have hS : G.S = Set.univ.pi fun _ => {0, 1} := by
      ext x
      simp [G, Set.mem_pi]
    rw [hS]
    exact Set.Finite.pi fun _ => (Set.finite_singleton (1 : ℝ)).insert 0
  have hdiv : ∀ x, G.IsBestReplyRun x →
      ¬ ∃ z, Filter.Tendsto (roundRobinIterate x) Filter.atTop (nhds z) := by
    rintro x hx ⟨z, hz⟩
    have hmem : ∀ k i, i ≤ 2 → x k i ∈ G.S := fun k i hi => by
      rw [← roundRobinIterate_eq hx.turn k i hi]
      exact roundRobinIterate_mem hx _
    have h1 : ∀ k, x k 1 0 - x k 1 1 = 0 := fun k => by
      have h2 : x k 1 0 ∈ G.bestResponse 0 (x k 0) := hx.best k 0 (by norm_num)
      rw [hb0 _ (hmem k 0 (by norm_num)), Set.mem_singleton_iff] at h2
      have h3 : x k 1 1 = x k 0 1 := hx.same k 0 (by norm_num) 1 (by norm_num)
      rw [h2, h3, sub_self]
    have h2 : ∀ k, x k 2 0 + x k 2 1 = 1 := fun k => by
      have h3 : x k 2 1 ∈ G.bestResponse 1 (x k 1) := hx.best k 1 (by norm_num)
      rw [hb1 _ (hmem k 1 (by norm_num)), Set.mem_singleton_iff] at h3
      have h4 : x k 2 0 = x k 1 0 := hx.same k 1 (by norm_num) 0 (by norm_num)
      rw [h3, h4]
      ring
    have hlim : ∀ i ≤ 2, ∀ j, Filter.Tendsto (fun k => x k i j) Filter.atTop (nhds (z j)) := by
      intro i hi j
      have h3 : Filter.Tendsto (fun k => k * 2 + i) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_mono (fun k => show k ≤ k * 2 + i by omega) Filter.tendsto_id
      exact ((tendsto_pi_nhds.1 hz j).comp h3).congr fun k =>
        congrFun (roundRobinIterate_eq hx.turn k i hi) j
    have h3 : z 0 - z 1 = 0 := tendsto_nhds_unique
      ((hlim 1 (by norm_num) 0).sub (hlim 1 (by norm_num) 1))
      (by simp only [h1]; exact tendsto_const_nhds)
    have h4 : z 0 + z 1 = 1 := tendsto_nhds_unique
      ((hlim 2 le_rfl 0).add (hlim 2 le_rfl 1)) (by simp only [h2]; exact tendsto_const_nhds)
    have hcl : z ∈ G.S := hfin.isClosed.mem_of_tendsto hz
      (Filter.Eventually.of_forall fun t => roundRobinIterate_mem hx t)
    rcases hcl 0 with h | h <;> linarith
  refine ⟨G, hfin, ⟨_, h0.1⟩, fun x => by simp [G], ?_, hdiv, fun h => ?_⟩
  · refine roundRobin_exists ⟨_, h0⟩ (Fin.forall_fin_two.2 ⟨fun x hx => ?_, fun x hx => ?_⟩)
    · rw [hb0 x hx]; exact ⟨_, isLeast_singleton⟩
    · rw [hb1 x hx]; exact ⟨_, isLeast_singleton⟩
  · obtain ⟨x, hx, -⟩ := theorem_4_3_1_finite h.isQuasisupermodular ⟨_, h0.1⟩ hfin
    obtain ⟨x', -, h1, -⟩ := roundRobin_converges h.cross.quasi hfin.isCompact hx
    exact hdiv x hx.run ⟨x', h1⟩

/-! ### The stopping rule of Algorithm 4.3.2 -/

/-- On p. 191 it is said that a joint strategy generated in step (b) of Algorithm 4.3.2 is an
equilibrium point if and only if it is the same as the previous joint strategy. "Only if" is false:
with one player, `S = {0, 1}` and `f(x) = x` the algorithm generates `0, 1, 1, ...`, and the
equilibrium point `1` generated in the first iteration differs from `0`. The next joint strategy is
the one to compare with: `claim_4_3_3_stopping_rule`. -/
theorem claim_4_3_3_stopping_printed_false : ∃ (G : Game (Fin 1) fun _ => ℝ) (x : ℕ → Fin 1 → ℝ),
    G.IsSupermodular ∧ G.S.Finite ∧ G.S.Nonempty ∧ G.GeneratesSimultaneous x ∧
      G.IsEquilibrium (x 1) ∧ x 1 ≠ x 0 := by
  let G : Game (Fin 1) fun _ => ℝ := ⟨{x | x 0 = 0 ∨ x 0 = 1}, fun _ x => x 0⟩
  have hmem : ∀ c : ℝ, c = 0 ∨ c = 1 → (fun _ => c : Fin 1 → ℝ) ∈ G.S := fun c hc => hc
  have hle : ∀ y ∈ G.S, 0 ≤ y 0 ∧ y 0 ≤ 1 := by
    rintro y (h | h) <;> rw [h] <;> norm_num
  have hG : G.IsSupermodular := by
    refine ⟨⟨fun p hp q hq => ?_, fun p hp q hq => ?_⟩, fun i x _ a _ b _ => ?_, ?_⟩
    · change (p ⊔ q) 0 = 0 ∨ (p ⊔ q) 0 = 1
      rcases hp with h | h <;> rcases hq with k | k <;> simp [h, k]
    · change (p ⊓ q) 0 = 0 ∨ (p ⊓ q) 0 = 1
      rcases hp with h | h <;> rcases hq with k | k <;> simp [h, k]
    · rcases le_total a b with h | h
      · rw [sup_eq_right.2 h, inf_eq_left.2 h]; linarith
      · rw [sup_eq_left.2 h, inf_eq_right.2 h]
    · intro i a _ b _ _ x _ z _ _
      obtain rfl := Subsingleton.elim i 0
      simp [G]
  have hx : G.GeneratesSimultaneous fun k _ => if k = 0 then 0 else 1 := by
    refine algorithm_4_3_2.2 ⟨⟨hmem _ (Or.inl rfl), fun y hy j => ?_⟩, fun k => ?_⟩
    · obtain rfl := Subsingleton.elim j 0
      exact (hle y hy).1
    · refine isLeast_argmaxOn_of_greatest ⟨hmem _ (Or.inr rfl), fun j => ?_⟩ fun y hy hne => ?_
      · obtain rfl := Subsingleton.elim j 0
        exact Or.inr (by simp)
      · have h1 : y 0 ≠ 1 := fun h => hne (by
          funext j
          obtain rfl := Subsingleton.elim j 0
          simpa using h)
        have h2 := lt_of_le_of_ne (hle y hy.1).2 h1
        simpa [Game.jointPayoff, G] using h2
  refine ⟨G, _, hG, ?_, ⟨_, hmem 0 (Or.inl rfl)⟩, hx, ⟨hmem _ (Or.inr rfl), fun i y hy => ?_⟩, ?_⟩
  · refine (Set.toFinite {(fun _ => 0 : Fin 1 → ℝ), fun _ => 1}).subset ?_
    rintro y (h | h)
    · left
      funext j
      obtain rfl := Subsingleton.elim j 0
      exact h
    · right
      funext j
      obtain rfl := Subsingleton.elim j 0
      exact h
  · obtain rfl := Subsingleton.elim i 0
    simpa [G] using (hle _ hy).2
  · intro h
    have := congrFun h 0
    norm_num at this

/-! ### Arbitrary best responses, and an instance of the convergence theorems -/

/-- The game of Example 4.2.2, with `S = [0, 1]³` and `fᵢ(x) = x₁ x₂ x₃`, satisfies all hypotheses
of Theorems 4.3.2 and 4.3.4. Its least equilibrium point is `0`. -/
theorem claim_4_3_infinite_instance : game422.IsSupermodular ∧ game422.S.Nonempty ∧
    game422.S.Infinite ∧ IsCompact game422.S ∧
    (∀ i, IsLscCorrOn (game422.feasible i) (game422.others i)) ∧
    IsLscCorrOn game422.responses game422.S ∧ (∀ i, ContinuousOn (game422.f i) game422.S) ∧
    IsLeast {e | game422.IsEquilibrium e} fun _ => 0 := by
  obtain ⟨h1, h2, h3, -⟩ := example_4_2_2_regular
  refine ⟨example_4_2_2_supermodular, h1, ?_, h2, claim_4_2_product_lsc h3,
    claim_4_3_product_responses_lsc h3, fun i => ?_, ⟨⟨fun i => ⟨le_rfl, zero_le_one⟩,
      fun i y _ => ?_⟩, fun e he i => (he.1 i).1⟩⟩
  · refine ((Set.Icc_infinite (zero_lt_one (α := ℝ))).image
      (f := fun c : ℝ => (fun _ => c : Fin 3 → ℝ))
      fun a _ b _ h => congrFun h 0).mono ?_
    rintro _ ⟨c, hc, rfl⟩ i
    exact hc
  · exact (((continuous_apply 0).mul (continuous_apply 1)).mul (continuous_apply 2)).continuousOn
  · fin_cases i <;> simp [Function.update]

/-- With arbitrary best responses for which the joint strategies increase, Algorithm 4.3.1 can leave
an equilibrium point, so that Theorem 4.3.1(c) fails, and its limit need not be the least
equilibrium point (remark on p. 195 of Topkis). In the game of Example 4.2.2 the run is
`(0, 0, 0), (1, 0, 0), (1, 1, 0), (1, 1, 1), (1, 1, 1), ...`. -/
theorem claim_4_3_1_any_optimal_not_least : ∃ x : ℕ → ℕ → Fin 3 → ℝ,
    IsLeast game422.S (x 0 0) ∧ game422.IsBestReplyRun x ∧ Monotone (roundRobinIterate x) ∧
    game422.IsEquilibrium (x 0 0) ∧ x 0 1 ≠ x 0 0 ∧
    Filter.Tendsto (roundRobinIterate x) Filter.atTop (nhds fun _ => 1) ∧
    ¬ IsLeast {e | game422.IsEquilibrium e} fun _ => 1 := by
  let x : ℕ → ℕ → Fin 3 → ℝ := fun k i j => if 3 * k + i ≤ (j : ℕ) then 0 else 1
  have h01 : ∀ k i j, 0 ≤ x k i j ∧ x k i j ≤ 1 := fun k i j => by
    simp only [x]; split_ifs <;> norm_num
  have h0 : x 0 0 = fun _ => 0 := by funext j; simp [x]
  have hit : ∀ t j, roundRobinIterate x t j = if t ≤ (j : ℕ) then 0 else 1 := fun t j => by
    have : 3 * (t / 3) + t % 3 = t := Nat.div_add_mod t 3
    simp only [roundRobinIterate, x, this]
  have heq := claim_4_3_infinite_instance.2.2.2.2.2.2.2
  refine ⟨x, ?_, ⟨h01 0 0, fun k i h => ⟨?_, fun y hy => ?_⟩, fun k i _ j hj => ?_, fun k => ?_⟩,
    fun s t hst j => ?_, ?_, fun h => ?_, ?_, fun h => ?_⟩
  · rw [h0]
    exact ⟨fun _ => ⟨le_rfl, zero_le_one⟩, fun y hy j => (hy j).1⟩
  · intro j
    by_cases hj : j = ⟨i, h⟩
    · subst hj; simpa using h01 k (i + 1) _
    · simpa [hj] using h01 k i j
  · have hy' : 0 ≤ y ∧ y ≤ 1 := by simpa using hy ⟨i, h⟩
    have h1 : x k (i + 1) ⟨i, h⟩ = 1 := by
      simp only [x]
      rw [ite_eq_right_iff]
      intro h2
      omega
    rw [h1]
    have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → y * (a * b) ≤ 1 * (a * b) := fun a b ha hb =>
      mul_le_mul_of_nonneg_right hy'.2 (mul_nonneg ha hb)
    have hk := fun j => (h01 k i j).1
    interval_cases i
    · have := key _ _ (hk 1) (hk 2)
      simp [Function.update]
      linarith
    · have := key _ _ (hk 0) (hk 2)
      simp [Function.update]
      linarith
    · have := key _ _ (hk 0) (hk 1)
      simp [Function.update]
      linarith
  · simp only [x]
    refine if_congr ?_ rfl rfl
    omega
  · funext j
    simp only [x]
    refine if_congr ?_ rfl rfl
    omega
  · rw [hit, hit]
    split_ifs with h1 h2
    · exact le_rfl
    · exact zero_le_one
    · omega
    · exact le_rfl
  · rw [h0]; exact heq.1
  · have := congrFun h 0
    simp [x] at this
  · refine tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop 3).mono fun t ht => ?_)
    funext j
    rw [hit]
    have := j.2
    simp only [show ¬ t ≤ (j : ℕ) by omega, ↓reduceIte]
  · have := h.2 heq.1 0
    norm_num at this

/-- With arbitrary best joint responses for which the sequence increases, Algorithm 4.3.2 can leave
an equilibrium point, and its limit need not be the least equilibrium point (remark on p. 195 of
Topkis). In the game of Example 4.2.2 the sequence `(0, 0, 0), (1, 1, 1), (1, 1, 1), ...` is
possible. -/
theorem claim_4_3_3_any_optimal_not_least : ∃ x : ℕ → Fin 3 → ℝ,
    IsLeast game422.S (x 0) ∧ (∀ k, x (k + 1) ∈ game422.bestJointResponse (x k)) ∧ Monotone x ∧
    game422.IsEquilibrium (x 0) ∧ x 1 ≠ x 0 ∧
    Filter.Tendsto x Filter.atTop (nhds fun _ => 1) ∧
    ¬ IsLeast {e | game422.IsEquilibrium e} fun _ => 1 := by
  have heq := claim_4_3_infinite_instance.2.2.2.2.2.2.2
  have h1S : (fun _ => 1 : Fin 3 → ℝ) ∈ game422.S := fun _ => ⟨zero_le_one, le_rfl⟩
  refine ⟨fun k _ => if k = 0 then 0 else 1, ⟨heq.1.1, fun y hy j => (hy j).1⟩, fun k => ?_,
    fun s t hst j => ?_, heq.1, fun h => ?_, ?_, fun h => ?_⟩
  · have hS : (fun _ => if k = 0 then 0 else 1 : Fin 3 → ℝ) ∈ game422.S := fun _ => by
      split_ifs <;> norm_num
    rw [claim_4_1_bestJointResponse_product example_4_2_2_regular.2.2.1 hS]
    intro i _
    refine ⟨fun j => ?_, fun y hy => ?_⟩
    · by_cases hj : j = i
      · subst hj; simp
      · simpa [hj] using hS j
    · have hy' : 0 ≤ y ∧ y ≤ 1 := by simpa using hy i
      fin_cases i <;> by_cases hk : k = 0 <;> simp [Function.update, hk, hy'.2]
  · dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact zero_le_one
    · omega
    · exact le_rfl
  · have := congrFun h 0
    norm_num at this
  · refine tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop 1).mono fun t ht => ?_)
    funext j
    simp only [show ¬ t = 0 by omega, ↓reduceIte]
  · have := h.2 heq.1 0
    norm_num at this

end Topkis.SupermodularGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Examples 4.3.2 and 4.3.5: feasible sets that are not lower semicontinuous

Topkis, *Supermodularity and Complementarity*, pp. 190 and 194.

* `game432`: all hypotheses of Theorems 4.3.2 and 4.3.4 hold, except that `S₂(x₋₂)` and `S(x)` are
  not lower semicontinuous. Both algorithms converge to `(1, 1)`, and the unique equilibrium point
  is `(1, 2)`.

The sequences generated by the algorithms are computed exactly.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

/-! ### The game of Examples 4.3.2 and 4.3.5 -/

/-- The numbers `1 - 1 / (k + 1)`, `k = 0, 1, ...`. -/
noncomputable def approachOne (k : ℕ) : ℝ := 1 - 1 / ((k : ℝ) + 1)

/-- `approachOne` is strictly increasing. -/
theorem approachOne_strictMono : StrictMono approachOne := by
  intro a b hab
  have h1 : (a : ℝ) + 1 < b + 1 := by exact_mod_cast Nat.add_lt_add_right hab 1
  have h2 : 1 / ((b : ℝ) + 1) < 1 / ((a : ℝ) + 1) := one_div_lt_one_div_of_lt (by positivity) h1
  unfold approachOne
  linarith

/-- `approachOne` is less than `1`. -/
theorem approachOne_lt (k : ℕ) : approachOne k < 1 := by
  have : 0 < 1 / ((k : ℝ) + 1) := by positivity
  unfold approachOne
  linarith

/-- The first value of `approachOne` is `0`. -/
theorem approachOne_zero : approachOne 0 = 0 := by simp [approachOne]

/-- The values of `approachOne` are nonnegative. -/
theorem approachOne_nonneg (k : ℕ) : 0 ≤ approachOne k := by
  rw [← approachOne_zero]
  exact approachOne_strictMono.monotone (Nat.zero_le k)

/-- `approachOne` converges to `1`. -/
theorem approachOne_tendsto : Filter.Tendsto approachOne Filter.atTop (nhds 1) := by
  have := tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1 : ℝ)
  exact (sub_zero (1 : ℝ)) ▸ this

/-- The game of Examples 4.3.2 and 4.3.5 (Topkis, p. 190): `S` consists of the points
`(1 - 1/k, 1 - 1/k)` and `(1 - 1/(k+1), 1 - 1/k)` for `k = 1, 2, ...` and of `(1, 1)` and `(1, 2)`;
`fᵢ(x) = xᵢ`. -/
abbrev game432 : Game (Fin 2) fun _ => ℝ where
  S := Set.range (fun k => ![approachOne k, approachOne k]) ∪
    Set.range (fun k => ![approachOne (k + 1), approachOne k]) ∪ {![1, 1], ![1, 2]}
  f i x := x i

/-- Membership in `S` in Example 4.3.2, in terms of the components. -/
theorem game432_mem {x : Fin 2 → ℝ} : x ∈ game432.S ↔
    (∃ k, x 0 = approachOne k ∧ x 1 = approachOne k) ∨
    (∃ k, x 0 = approachOne (k + 1) ∧ x 1 = approachOne k) ∨
    (x 0 = 1 ∧ x 1 = 1) ∨ (x 0 = 1 ∧ x 1 = 2) := by
  have key : ∀ a b : ℝ, ![a, b] = x ↔ x 0 = a ∧ x 1 = b := fun a b =>
    ⟨fun h => by rw [← h]; simp, fun h => by
      funext i
      fin_cases i
      · exact h.1.symm
      · exact h.2.symm⟩
  simp only [Set.mem_union, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, key,
    eq_comm (a := x), or_assoc]

/-- In Example 4.3.2 the set `S` is a chain. -/
theorem game432_chain {p q : Fin 2 → ℝ} (hp : p ∈ game432.S) (hq : q ∈ game432.S) :
    p ≤ q ∨ q ≤ p := by
  have hm := approachOne_strictMono
  have key : ∀ p ∈ game432.S, ∀ q ∈ game432.S, p 0 < q 0 → p 1 ≤ q 1 := by
    intro p hp q hq h
    rw [game432_mem] at hp hq
    have h1 : p 0 < 1 → ∃ k, p 0 = approachOne k ∧ p 1 ≤ approachOne k := fun h1 => by
      rcases hp with ⟨k, h2, h3⟩ | ⟨k, h2, h3⟩ | ⟨h2, -⟩ | ⟨h2, -⟩
      · exact ⟨k, h2, h3.le⟩
      · exact ⟨k + 1, h2, h3.trans_le (hm.monotone (Nat.le_succ k))⟩
      · exact absurd h1 h2.ge.not_gt
      · exact absurd h1 h2.ge.not_gt
    have h2 : q 0 ≤ 1 := by
      rcases hq with ⟨k, h2, -⟩ | ⟨k, h2, -⟩ | ⟨h2, -⟩ | ⟨h2, -⟩
      · rw [h2]; exact (approachOne_lt _).le
      · rw [h2]; exact (approachOne_lt _).le
      · exact h2.le
      · exact h2.le
    obtain ⟨k, h3, h4⟩ := h1 (h.trans_le h2)
    refine h4.trans ?_
    rw [h3] at h
    rcases hq with ⟨l, h5, h6⟩ | ⟨l, h5, h6⟩ | ⟨-, h6⟩ | ⟨-, h6⟩
    · rw [h6]; rw [h5] at h; exact h.le
    · rw [h6]; rw [h5] at h
      exact hm.monotone (Nat.lt_succ_iff.1 (hm.lt_iff_lt.1 h))
    · rw [h6]; exact (approachOne_lt k).le
    · rw [h6]; linarith [approachOne_lt k]
  rcases lt_trichotomy (p 0) (q 0) with h | h | h
  · exact Or.inl (Fin.forall_fin_two.2 ⟨h.le, key p hp q hq h⟩)
  · rcases le_total (p 1) (q 1) with h' | h'
    · exact Or.inl (Fin.forall_fin_two.2 ⟨h.le, h'⟩)
    · exact Or.inr (Fin.forall_fin_two.2 ⟨h.ge, h'⟩)
  · exact Or.inr (Fin.forall_fin_two.2 ⟨h.le, key q hq p hp h⟩)

/-- The game of Example 4.3.2 is supermodular. -/
theorem example_4_3_2_supermodular : game432.IsSupermodular := by
  refine ⟨⟨fun p hp q hq => ?_, fun p hp q hq => ?_⟩, fun i x _ a _ b _ => ?_, ?_⟩
  · rcases game432_chain hp hq with h | h
    · rwa [sup_eq_right.2 h]
    · rwa [sup_eq_left.2 h]
  · rcases game432_chain hp hq with h | h
    · rwa [inf_eq_left.2 h]
    · rwa [inf_eq_right.2 h]
  · rcases le_total a b with h | h
    · rw [sup_eq_right.2 h, inf_eq_left.2 h]; linarith
    · rw [sup_eq_left.2 h, inf_eq_right.2 h]
  · intro i a _ b _ _ x _ z _ _
    simp

/-- In Example 4.3.2 the set `S` is compact. -/
theorem example_4_3_2_compact : IsCompact game432.S := by
  have h1 : Filter.Tendsto (fun k => ![approachOne k, approachOne k]) Filter.atTop
      (nhds ![1, 1]) := by
    refine tendsto_pi_nhds.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simpa using approachOne_tendsto
    · simpa using approachOne_tendsto
  have h2 : Filter.Tendsto (fun k => ![approachOne (k + 1), approachOne k]) Filter.atTop
      (nhds ![1, 1]) := by
    refine tendsto_pi_nhds.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simpa [Function.comp_def] using approachOne_tendsto.comp (Filter.tendsto_add_atTop_nat 1)
    · simpa using approachOne_tendsto
  have h3 := (h1.isCompact_insert_range.union h2.isCompact_insert_range).union
    (isCompact_singleton (x := (![1, 2] : Fin 2 → ℝ)))
  convert h3 using 1
  ext x
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- The feasible strategies of player 1 in Example 4.3.2. -/
theorem game432_feasible_zero (k : ℕ) {x : Fin 2 → ℝ} (hx : x 1 = approachOne k) (y : ℝ) :
    y ∈ game432.feasible 0 x ↔ y = approachOne k ∨ y = approachOne (k + 1) := by
  change Function.update x 0 y ∈ game432.S ↔ _
  rw [game432_mem]
  simp only [Function.update_self, ne_eq, one_ne_zero, not_false_eq_true, Function.update_of_ne, hx]
  constructor
  · rintro (⟨l, h1, h2⟩ | ⟨l, h1, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩)
    · rw [approachOne_strictMono.injective h2]; exact Or.inl h1
    · rw [approachOne_strictMono.injective h2]; exact Or.inr h1
    · exact absurd h2 (approachOne_lt k).ne
    · linarith [approachOne_lt k]
  · rintro (h | h)
    · exact Or.inl ⟨k, h, rfl⟩
    · exact Or.inr (Or.inl ⟨k, h, rfl⟩)

/-- The feasible strategies of player 2 in Example 4.3.2, if `x₁ < 1`. -/
theorem game432_feasible_one (k : ℕ) {x : Fin 2 → ℝ} (hx : x 0 = approachOne k) (y : ℝ) :
    y ∈ game432.feasible 1 x ↔ y = approachOne k ∨ ∃ l, k = l + 1 ∧ y = approachOne l := by
  change Function.update x 1 y ∈ game432.S ↔ _
  rw [game432_mem]
  simp only [Function.update_self, ne_eq, zero_ne_one, not_false_eq_true, Function.update_of_ne, hx]
  constructor
  · rintro (⟨l, h1, h2⟩ | ⟨l, h1, h2⟩ | ⟨h2, -⟩ | ⟨h2, -⟩)
    · rw [approachOne_strictMono.injective h1]; exact Or.inl h2
    · exact Or.inr ⟨l, approachOne_strictMono.injective h1, h2⟩
    · exact absurd h2 (approachOne_lt k).ne
    · exact absurd h2 (approachOne_lt k).ne
  · rintro (h | ⟨l, rfl, h⟩)
    · exact Or.inl ⟨k, rfl, h⟩
    · exact Or.inr (Or.inl ⟨l, rfl, h⟩)

/-- The unique equilibrium point in Example 4.3.2 is `(1, 2)`. -/
theorem example_4_3_2_equilibria : {x | game432.IsEquilibrium x} = {![1, 2]} := by
  ext x
  constructor
  · rintro ⟨hx, h⟩
    have h0 : ∀ y ∈ game432.feasible 0 x, y ≤ x 0 := fun y hy => by simpa using h 0 y hy
    have h1 : ∀ y ∈ game432.feasible 1 x, y ≤ x 1 := fun y hy => by simpa using h 1 y hy
    have hm := approachOne_strictMono
    rcases game432_mem.1 hx with ⟨k, h2, h3⟩ | ⟨k, h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
    · have := h0 _ ((game432_feasible_zero k h3 _).2 (Or.inr rfl))
      rw [h2] at this
      exact absurd this (not_le.2 (hm (Nat.lt_succ_self k)))
    · have := h1 _ ((game432_feasible_one (k + 1) h2 _).2 (Or.inl rfl))
      rw [h3] at this
      exact absurd this (not_le.2 (hm (Nat.lt_succ_self k)))
    · have := h1 2 (game432_mem.2 (by simp [h2]))
      rw [h3] at this
      norm_num at this
    · funext i
      fin_cases i
      · exact h2
      · exact h3
  · rintro rfl
    refine ⟨game432_mem.2 (by simp), Fin.forall_fin_two.2 ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
    · have h1 := game432_mem.1 hy
      simp only [Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
        Function.update_of_ne, Matrix.cons_val_one, Fin.isValue] at h1
      have h2 : y ≤ 1 := by
        rcases h1 with ⟨k, h1, -⟩ | ⟨k, h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
        · rw [h1]; exact (approachOne_lt _).le
        · rw [h1]; exact (approachOne_lt _).le
        · exact h1.le
        · exact h1.le
      simpa using h2
    · have h1 := game432_mem.1 hy
      simp only [Function.update_self, ne_eq, zero_ne_one, not_false_eq_true,
        Function.update_of_ne, Matrix.cons_val_zero, Fin.isValue] at h1
      have h2 : y ≤ 2 := by
        rcases h1 with ⟨k, -, h1⟩ | ⟨k, -, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩
        · rw [h1]; linarith [approachOne_lt k]
        · rw [h1]; linarith [approachOne_lt k]
        · rw [h1]; norm_num
        · exact h1.le
      simpa using h2

/-- In Example 4.3.2 the correspondence `S₂(x₋₂)` is not lower semicontinuous (Topkis, p. 190), and
neither is `S(x)` (p. 194). -/
theorem example_4_3_2_not_lsc : ¬ IsLscCorrOn (game432.feasible 1) (game432.others 1) ∧
    ¬ IsLscCorrOn game432.responses game432.S := by
  have hu : ∀ k, ![approachOne k, approachOne k] ∈ game432.S := fun k => Or.inl (Or.inl ⟨k, rfl⟩)
  have h1 : (![1, 1] : Fin 2 → ℝ) ∈ game432.S := game432_mem.2 (by simp)
  have hlim : Filter.Tendsto (fun k => ![approachOne k, approachOne k]) Filter.atTop
      (nhds ![1, 1]) :=
    tendsto_pi_nhds.2 (Fin.forall_fin_two.2
      ⟨by simpa using approachOne_tendsto, by simpa using approachOne_tendsto⟩)
  have h2 : (2 : ℝ) ∈ game432.feasible 1 ![1, 1] := game432_mem.2 (by simp)
  have hle : ∀ k, ∀ y ∈ game432.feasible 1 ![approachOne k, approachOne k], y ≤ 1 := by
    intro k y hy
    rcases (game432_feasible_one k (by simp) y).1 hy with h | ⟨l, -, h⟩ <;>
      rw [h] <;> exact (approachOne_lt _).le
  constructor
  · intro h
    obtain ⟨w, hw, hwl⟩ := h _ (fun k => Game.mem_others (hu k) 1) _ (Game.mem_others h1 1) hlim
      2 h2
    have := le_of_tendsto' hwl fun k => hle k _ (hw k)
    norm_num at this
  · intro h
    obtain ⟨w, hw, hwl⟩ := h _ hu _ h1 hlim ![1, 2] ⟨game432_mem.2 (by simp),
      Fin.forall_fin_two.2 ⟨by simpa using Game.self_mem_feasible h1 0, h2⟩⟩
    have := le_of_tendsto' (tendsto_pi_nhds.1 hwl 1) fun k => hle k _ ((hw k).2 1)
    norm_num at this

/-- In Example 4.3.2 the correspondence `S₁(x₋₁)` is lower semicontinuous. -/
theorem example_4_3_2_lsc : IsLscCorrOn (game432.feasible 0) (game432.others 0) := by
  -- the two feasible strategies are continuous functions of the strategy of player 2
  let g : ℝ → ℝ := fun b => 1 - (1 - min b 1) / (2 - min b 1)
  have hg : Continuous g := by
    refine continuous_const.sub (Continuous.div (by fun_prop) (by fun_prop) fun b => ?_)
    have := min_le_right b 1
    linarith
  have hgk : ∀ k, g (approachOne k) = approachOne (k + 1) := fun k => by
    have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (k : ℝ) + 1 + 1 := by positivity
    have h3 : 2 - (1 - 1 / ((k : ℝ) + 1)) = ((k : ℝ) + 1 + 1) / (k + 1) := by
      field_simp
      ring
    simp only [g, min_eq_left (approachOne_lt k).le]
    unfold approachOne
    rw [h3]
    push_cast
    field_simp
    ring
  have hg1 : ∀ b, 1 ≤ b → g b = 1 := fun b hb => by simp [g, min_eq_right hb]
  have key : ∀ x ∈ game432.others 0, ∀ y, y ∈ game432.feasible 0 x ↔
      y = min (x 1) 1 ∨ y = g (x 1) := by
    rintro x ⟨w, hw⟩ y
    have h1 := game432_mem.1 hw
    simp only [Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
      Function.update_of_ne] at h1
    have h2 : (∃ k, x 1 = approachOne k) ∨ x 1 = 1 ∨ x 1 = 2 := by
      rcases h1 with ⟨k, -, h⟩ | ⟨k, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · exact Or.inl ⟨k, h⟩
      · exact Or.inl ⟨k, h⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have h3 : ∀ b, 1 ≤ b → b = 1 ∨ b = 2 → x 1 = b → (y ∈ game432.feasible 0 x ↔ y = 1) := by
      intro b hb hb' hxb
      change Function.update x 0 y ∈ game432.S ↔ _
      rw [game432_mem]
      simp only [Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
        Function.update_of_ne, hxb]
      constructor
      · rintro (⟨l, -, h⟩ | ⟨l, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
        · linarith [approachOne_lt l]
        · linarith [approachOne_lt l]
        · exact h
        · exact h
      · intro h
        rcases hb' with h' | h'
        · exact Or.inr (Or.inr (Or.inl ⟨h, h'⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h, h'⟩))
    rcases h2 with ⟨k, h⟩ | h | h
    · rw [game432_feasible_zero k h, h, hgk, min_eq_left (approachOne_lt k).le]
    · rw [h3 1 le_rfl (Or.inl rfl) h, h, hg1 1 le_rfl]; simp
    · rw [h3 2 one_le_two (Or.inr rfl) h, h, hg1 2 one_le_two]; simp
  intro u hu x hx hux z hz
  have hu1 := tendsto_pi_nhds.1 hux 1
  rcases (key x hx z).1 hz with rfl | rfl
  · exact ⟨fun k => min (u k 1) 1, fun k => (key _ (hu k) _).2 (Or.inl rfl),
      hu1.min tendsto_const_nhds⟩
  · exact ⟨fun k => g (u k 1), fun k => (key _ (hu k) _).2 (Or.inr rfl),
      (hg.tendsto _).comp hu1⟩

/-- The least best response of player 1 in Example 4.3.2. -/
theorem game432_best_zero (k : ℕ) {x : Fin 2 → ℝ} (hx : x 1 = approachOne k) :
    IsLeast (game432.bestResponse 0 x) (approachOne (k + 1)) := by
  refine isLeast_argmaxOn_of_greatest ((game432_feasible_zero k hx _).2 (Or.inr rfl))
    fun y hy hne => ?_
  rcases (game432_feasible_zero k hx y).1 hy with h | h
  · simpa [h] using approachOne_strictMono (Nat.lt_succ_self k)
  · exact absurd h hne

/-- The least best response of player 2 in Example 4.3.2, if `x₁ < 1`. -/
theorem game432_best_one (k : ℕ) {x : Fin 2 → ℝ} (hx : x 0 = approachOne k) :
    IsLeast (game432.bestResponse 1 x) (approachOne k) := by
  refine isLeast_argmaxOn_of_greatest ((game432_feasible_one k hx _).2 (Or.inl rfl))
    fun y hy hne => ?_
  rcases (game432_feasible_one k hx y).1 hy with h | ⟨l, rfl, h⟩
  · exact absurd h hne
  · simpa [h] using approachOne_strictMono (Nat.lt_succ_self l)

/-- **Example 4.3.2** (Topkis, p. 190). All hypotheses of Theorem 4.3.2 hold except that `S₂(x₋₂)`
is not lower semicontinuous. Algorithm 4.3.1 generates `x^{k,0} = (1 - 1/(k+1), 1 - 1/(k+1))` and
`x^{k,1} = (1 - 1/(k+2), 1 - 1/(k+1))`, which converge to `(1, 1)`, but the unique equilibrium point
is `(1, 2)`. -/
theorem example_4_3_2 :
    (game432.IsSupermodular ∧ game432.S.Nonempty ∧ IsCompact game432.S ∧
      (∀ i, Continuous (game432.f i)) ∧
      IsLscCorrOn (game432.feasible 0) (game432.others 0) ∧
      ¬ IsLscCorrOn (game432.feasible 1) (game432.others 1)) ∧
    {x | game432.IsEquilibrium x} = {![1, 2]} ∧
    ∃ x, game432.GeneratesRoundRobin x ∧
      (∀ k : ℕ, x k 0 = ![1 - 1 / ((k : ℝ) + 1), 1 - 1 / ((k : ℝ) + 1)]) ∧
      (∀ k : ℕ, x k 1 = ![1 - 1 / ((k : ℝ) + 2), 1 - 1 / ((k : ℝ) + 1)]) ∧
      (∀ i ≤ 2, Filter.Tendsto (fun k => x k i) Filter.atTop (nhds ![1, 1])) ∧
      ¬ game432.IsEquilibrium ![1, 1] := by
  have hsucc : ∀ k, approachOne (k + 1) = 1 - 1 / ((k : ℝ) + 2) := fun k => by
    unfold approachOne
    push_cast
    rw [add_assoc, one_add_one_eq_two]
  refine ⟨⟨example_4_3_2_supermodular, ⟨_, Or.inl (Or.inl ⟨0, rfl⟩)⟩, example_4_3_2_compact,
    fun i => continuous_apply i, example_4_3_2_lsc, example_4_3_2_not_lsc.1⟩,
    example_4_3_2_equilibria,
    fun k i => ![approachOne (k + min i 1), approachOne (k + (i - 1))], ?_, fun k => ?_,
    fun k => ?_, fun i hi => ?_, fun h => ?_⟩
  · refine algorithm_4_3_1.2 ⟨⟨Or.inl (Or.inl ⟨0, rfl⟩), fun y hy => ?_⟩, fun k i hi => ?_,
      fun k => by simp⟩
    · have h1 : 0 ≤ y 0 ∧ 0 ≤ y 1 := by
        rcases game432_mem.1 hy with ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact ⟨approachOne_nonneg _, approachOne_nonneg _⟩
        · rw [h1, h2]; exact ⟨approachOne_nonneg _, approachOne_nonneg _⟩
        · rw [h1, h2]; norm_num
        · rw [h1, h2]; norm_num
      exact Fin.forall_fin_two.2 ⟨by simpa [approachOne_zero] using h1.1,
        by simpa [approachOne_zero] using h1.2⟩
    · interval_cases i
      · refine ⟨game432_best_zero k (by simp), Fin.forall_fin_two.2 ⟨by simp, by simp⟩⟩
      · refine ⟨game432_best_one (k + 1) (by simp), Fin.forall_fin_two.2 ⟨by simp, by simp⟩⟩
  · simp [approachOne]
  · rw [← hsucc]
    simp [approachOne]
  · refine tendsto_pi_nhds.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simpa [Function.comp_def] using
        approachOne_tendsto.comp (Filter.tendsto_add_atTop_nat (min i 1))
    · simpa [Function.comp_def] using
        approachOne_tendsto.comp (Filter.tendsto_add_atTop_nat (i - 1))
  · have h1 : (![1, 1] : Fin 2 → ℝ) ∈ ({![1, 2]} : Set (Fin 2 → ℝ)) :=
      example_4_3_2_equilibria ▸ h
    have := congrFun (Set.mem_singleton_iff.1 h1) 1
    norm_num at this

/-- **Example 4.3.5** (Topkis, p. 194). In the game of Example 4.3.2 all hypotheses of Theorem 4.3.4
hold except that `S(x)` is not lower semicontinuous. Algorithm 4.3.2 generates
`x^k = (1 - 1/(k/2+1), 1 - 1/(k/2+1))` for even `k` and
`x^k = (1 - 1/((k-1)/2+2), 1 - 1/((k-1)/2+1))` for odd `k`, which converge to `(1, 1)`, but the
unique equilibrium point is `(1, 2)`. -/
theorem example_4_3_5 :
    (game432.IsSupermodular ∧ game432.S.Nonempty ∧ IsCompact game432.S ∧
      (∀ i, Continuous (game432.f i)) ∧ ¬ IsLscCorrOn game432.responses game432.S) ∧
    {x | game432.IsEquilibrium x} = {![1, 2]} ∧
    ∃ x, game432.GeneratesSimultaneous x ∧
      (∀ k : ℕ, Even k → x k = ![1 - 1 / ((k : ℝ) / 2 + 1), 1 - 1 / ((k : ℝ) / 2 + 1)]) ∧
      (∀ k : ℕ, Odd k →
        x k = ![1 - 1 / (((k : ℝ) - 1) / 2 + 2), 1 - 1 / (((k : ℝ) - 1) / 2 + 1)]) ∧
      Filter.Tendsto x Filter.atTop (nhds ![1, 1]) ∧ ¬ game432.IsEquilibrium ![1, 1] := by
  obtain ⟨⟨h1, h2, h3, h4, -, -⟩, h5, -, -, -, -, -, h6⟩ := example_4_3_2
  have hm := approachOne_strictMono.monotone
  have hS : ∀ k, ![approachOne ((k + 1) / 2), approachOne (k / 2)] ∈ game432.S := fun k => by
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · refine Or.inl (Or.inl ⟨j, ?_⟩)
      rw [show (2 * j + 1) / 2 = j by omega, show 2 * j / 2 = j by omega]
    · refine Or.inl (Or.inr ⟨j, ?_⟩)
      rw [show (2 * j + 1 + 1) / 2 = j + 1 by omega, show (2 * j + 1) / 2 = j by omega]
  have hdiv : ∀ a, Filter.Tendsto (fun k => (k + a) / 2) Filter.atTop Filter.atTop := fun a =>
    Filter.tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun k hk => by omega⟩
  refine ⟨⟨h1, h2, h3, h4, example_4_3_2_not_lsc.2⟩, h5,
    fun k => ![approachOne ((k + 1) / 2), approachOne (k / 2)], ?_, ?_, ?_, ?_, h6⟩
  · refine algorithm_4_3_2.2 ⟨⟨hS 0, fun y hy => ?_⟩, fun k => ?_⟩
    · have h7 : 0 ≤ y 0 ∧ 0 ≤ y 1 := by
        rcases game432_mem.1 hy with ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact ⟨approachOne_nonneg _, approachOne_nonneg _⟩
        · rw [h1, h2]; exact ⟨approachOne_nonneg _, approachOne_nonneg _⟩
        · rw [h1, h2]; norm_num
        · rw [h1, h2]; norm_num
      exact Fin.forall_fin_two.2 ⟨by simpa [approachOne_zero] using h7.1,
        by simpa [approachOne_zero] using h7.2⟩
    · have hk : (k + 1 + 1) / 2 = k / 2 + 1 := by omega
      have e0 := game432_feasible_zero (k / 2)
        (x := ![approachOne ((k + 1) / 2), approachOne (k / 2)]) (by simp)
      have e1 := game432_feasible_one ((k + 1) / 2)
        (x := ![approachOne ((k + 1) / 2), approachOne (k / 2)]) (by simp)
      refine isLeast_argmaxOn_of_greatest ⟨hS (k + 1), Fin.forall_fin_two.2
        ⟨(e0 _).2 (Or.inr (by simp [hk])), (e1 _).2 (Or.inl (by simp))⟩⟩ fun y hy hne => ?_
      have h8 : y 0 ≤ approachOne (k / 2 + 1) := by
        rcases (e0 _).1 (hy.2 0) with h | h
        · rw [h]; exact hm (Nat.le_succ _)
        · exact h.le
      have h9 : y 1 ≤ approachOne ((k + 1) / 2) := by
        rcases (e1 _).1 (hy.2 1) with h | ⟨l, hl, h⟩
        · exact h.le
        · rw [h, hl]; exact hm (Nat.le_succ _)
      have h10 : y 0 + y 1 < approachOne (k / 2 + 1) + approachOne ((k + 1) / 2) := by
        refine lt_of_le_of_ne (add_le_add h8 h9) fun h => hne ?_
        funext i
        fin_cases i
        · change y 0 = approachOne ((k + 1 + 1) / 2)
          rw [hk]; linarith
        · change y 1 = approachOne ((k + 1) / 2)
          linarith
      simpa [Game.jointPayoff, Fin.sum_univ_two, hk] using h10
  · rintro k ⟨j, rfl⟩
    have h7 : ((j + j : ℕ) : ℝ) / 2 = j := by push_cast; ring
    dsimp only
    rw [h7, show (j + j + 1) / 2 = j by omega, show (j + j) / 2 = j by omega]
    rfl
  · rintro k ⟨j, rfl⟩
    have h7 : (((2 * j + 1 : ℕ) : ℝ) - 1) / 2 = j := by push_cast; ring
    have h8 : approachOne (j + 1) = 1 - 1 / ((j : ℝ) + 2) := by
      unfold approachOne
      push_cast
      rw [add_assoc, one_add_one_eq_two]
    dsimp only
    rw [h7, show (2 * j + 1 + 1) / 2 = j + 1 by omega, show (2 * j + 1) / 2 = j by omega, h8]
    rfl
  · refine tendsto_pi_nhds.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simpa [Function.comp_def] using approachOne_tendsto.comp (hdiv 1)
    · simpa [Function.comp_def] using approachOne_tendsto.comp (hdiv 0)

end Topkis.SupermodularGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Examples 4.3.3 and 4.3.6: a payoff function that is not continuous

Topkis, *Supermodularity and Complementarity*, pp. 190 and 194-195.

In `game433` all hypotheses of Theorems 4.3.2 and 4.3.4 hold, except that `f₂(x)` is not continuous
in `x₁`; it is continuous in `x₂` and upper semicontinuous in `x`. Both algorithms converge to
`(0, 0)`, and the unique equilibrium point is `(0, 1)`. The sequences generated by the algorithms
are computed exactly.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

/-- The payoff function `f₂(a, b)` of Example 4.3.3 (Topkis, p. 190): `b²` if `a = 0` and `0 ≤ b`,
and `-(2b - a)²` otherwise. -/
noncomputable def payoff433 (a b : ℝ) : ℝ := if a = 0 ∧ 0 ≤ b then b ^ 2 else -(2 * b - a) ^ 2

/-- The game of Examples 4.3.3 and 4.3.6 (Topkis, p. 190): `S = [-1, 0] × [-1, 1]` and
`f₁(x) = -(2x₁ - x₂)²`. -/
noncomputable abbrev game433 : Game (Fin 2) fun _ => ℝ where
  S := {x | (-1 ≤ x 0 ∧ x 0 ≤ 0) ∧ -1 ≤ x 1 ∧ x 1 ≤ 1}
  f i x := if i = 0 then -(2 * x 0 - x 1) ^ 2 else payoff433 (x 0) (x 1)

/-- `payoff433` if `a = 0` and `0 ≤ b`. -/
theorem payoff433_pos {b : ℝ} (hb : 0 ≤ b) : payoff433 0 b = b ^ 2 := by simp [payoff433, hb]

/-- `payoff433` if `b < 0`. -/
theorem payoff433_neg {a b : ℝ} (hb : b < 0) : payoff433 a b = -(2 * b - a) ^ 2 := by
  simp [payoff433, hb.not_ge]

/-- `payoff433` if `a ≠ 0`. -/
theorem payoff433_ne {a : ℝ} (ha : a ≠ 0) (b : ℝ) : payoff433 a b = -(2 * b - a) ^ 2 := by
  simp [payoff433, ha]

/-- `f₂` has increasing differences in `(x₂, x₁)` for `x₁ ≤ 0`. -/
theorem payoff433_increasingDiff {a b x z : ℝ} (hab : a ≤ b) (hxz : x ≤ z) (hz : z ≤ 0) :
    payoff433 x b - payoff433 x a ≤ payoff433 z b - payoff433 z a := by
  rcases hxz.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hx : x < 0 := hlt.trans_le hz
    rw [payoff433_ne hx.ne, payoff433_ne hx.ne]
    rcases hz.eq_or_lt with rfl | hz
    · have h1 : x * (b - a) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx.le (sub_nonneg.2 hab)
      rcases lt_or_ge b 0 with hb | hb
      · rw [payoff433_neg hb, payoff433_neg (hab.trans_lt hb)]
        nlinarith
      · rcases lt_or_ge a 0 with ha | ha
        · rw [payoff433_pos hb, payoff433_neg ha]
          nlinarith [sq_nonneg b]
        · rw [payoff433_pos hb, payoff433_pos ha]
          nlinarith [mul_nonneg (sub_nonneg.2 hab) (add_nonneg ha hb)]
    · rw [payoff433_ne hz.ne, payoff433_ne hz.ne]
      nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hxz)]

/-- `f₂` is continuous in the own strategy `x₂`. -/
theorem payoff433_continuous (a : ℝ) : Continuous (payoff433 a) := by
  by_cases ha : a = 0
  · subst ha
    have h : payoff433 0 = fun b => if 0 ≤ b then b ^ 2 else -(2 * b - 0) ^ 2 := by
      funext b
      simp [payoff433]
    rw [h]
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_const continuous_id
      fun b hb => ?_
    rw [← hb]
    norm_num
  · have h : payoff433 a = fun b => -(2 * b - a) ^ 2 := funext (payoff433_ne ha)
    rw [h]
    fun_prop

/-- The derivatives of `f₁` and `f₂` with respect to `x₂` exist and are increasing functions of `x₁`
in `[-1, 0]` (Topkis, p. 190). -/
theorem example_4_3_3_derivatives :
    ∃ d₁ d₂ : ℝ → ℝ → ℝ,
      (∀ a b, HasDerivAt (fun y => -(2 * a - y) ^ 2) (d₁ a b) b) ∧
      (∀ a b, HasDerivAt (payoff433 a) (d₂ a b) b) ∧
      ∀ b, MonotoneOn (fun a => d₁ a b) (Set.Icc (-1) 0) ∧
        MonotoneOn (fun a => d₂ a b) (Set.Icc (-1) 0) := by
  have hq : ∀ a b, HasDerivAt (fun y : ℝ => -(2 * y - a) ^ 2) (-4 * (2 * b - a)) b := fun a b => by
    have h := ((((hasDerivAt_id b).const_mul 2).sub_const a).pow 2).neg
    simp only [id] at h
    convert h using 1
    push_cast
    ring
  refine ⟨fun a b => 2 * (2 * a - b), fun a b => if a = 0 ∧ 0 ≤ b then 2 * b else -4 * (2 * b - a),
    fun a b => ?_, fun a b => ?_, fun b => ⟨fun a _ c _ hac => ?_, fun a ha c hc hac => ?_⟩⟩
  · have h := (((hasDerivAt_id b).const_sub (2 * a)).pow 2).neg
    simp only [id] at h
    convert h using 1
    push_cast
    ring
  · by_cases ha : a = 0
    · subst ha
      rcases lt_trichotomy b 0 with hb | rfl | hb
      · simp only [hb.not_ge, and_false, ↓reduceIte]
        refine (hq 0 b).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds hb] with y hy using payoff433_neg hy
      · simp only [le_refl, and_self, ↓reduceIte, mul_zero]
        -- the difference quotient at `0` is `y` or `-4 y`
        have hc : Filter.Tendsto (fun y : ℝ => 4 * |y|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
          have : Continuous fun y : ℝ => 4 * |y| := by fun_prop
          simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
        refine hasDerivAt_iff_tendsto_slope.2 (squeeze_zero_norm (fun y => ?_) hc)
        rw [slope_def_field, payoff433_pos le_rfl, Real.norm_eq_abs]
        rcases lt_trichotomy y 0 with hy | rfl | hy
        · rw [payoff433_neg hy]
          have : (-(2 * y - 0) ^ 2 - 0 ^ 2) / (y - 0) = -4 * y := by
            have := hy.ne
            field_simp
            ring
          rw [this, abs_mul]
          norm_num
        · simp
        · rw [payoff433_pos hy.le]
          have : (y ^ 2 - 0 ^ 2) / (y - 0) = y := by
            have := hy.ne'
            field_simp
            ring
          rw [this]
          linarith [abs_nonneg y]
      · simp only [hb.le, and_self, ↓reduceIte]
        have h : HasDerivAt (fun y : ℝ => y ^ 2) (2 * b) b := by simpa using hasDerivAt_pow 2 b
        refine h.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hb] with y hy using payoff433_pos (le_of_lt hy)
    · simp only [ha, false_and, ↓reduceIte]
      rw [show payoff433 a = fun y => -(2 * y - a) ^ 2 from funext (payoff433_ne ha)]
      exact hq a b
  · dsimp only
    linarith
  · dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd ⟨le_antisymm hc.2 (h1.1 ▸ hac), h1.2⟩ h2
    · linarith [ha.2, h2.2]
    · linarith

/-- `f₂` is upper semicontinuous in `x`. -/
theorem example_4_3_3_usc : UpperSemicontinuous (game433.f 1) := by
  have hf : ∀ x, game433.f 1 x = payoff433 (x 0) (x 1) := fun x => by simp
  intro x c hc
  rw [hf] at hc
  by_cases hx : x 0 = 0 ∧ 0 ≤ x 1
  · rw [hx.1, payoff433_pos hx.2] at hc
    have h1 : Continuous fun y : Fin 2 → ℝ => y 1 ^ 2 := by fun_prop
    filter_upwards [(h1.tendsto x).eventually (Iio_mem_nhds hc)] with y hy
    change game433.f 1 y < c
    rw [hf]
    refine lt_of_le_of_lt ?_ hy
    unfold payoff433
    split_ifs
    · exact le_rfl
    · nlinarith [sq_nonneg (2 * y 1 - y 0), sq_nonneg (y 1)]
  · have h1 : Continuous fun y : Fin 2 → ℝ => -(2 * y 1 - y 0) ^ 2 := by fun_prop
    have h2 : IsOpen {y : Fin 2 → ℝ | ¬ (y 0 = 0 ∧ 0 ≤ y 1)} :=
      ((isClosed_eq (continuous_apply 0) continuous_const).inter
        (isClosed_le continuous_const (continuous_apply 1))).isOpen_compl
    have h3 : -(2 * x 1 - x 0) ^ 2 < c := by
      simpa only [payoff433, hx, ↓reduceIte] using hc
    filter_upwards [(h1.tendsto x).eventually (Iio_mem_nhds h3), h2.mem_nhds hx] with y hy hy'
    have hy'' : ¬ (y 0 = 0 ∧ 0 ≤ y 1) := hy'
    change game433.f 1 y < c
    rw [hf]
    simpa only [payoff433, hy'', ↓reduceIte] using hy

/-- `f₂` is not continuous in `x₁` at `(0, 1)`, and so not continuous on `S`. -/
theorem example_4_3_3_not_continuous :
    ¬ ContinuousOn (fun a => game433.f 1 ![a, 1]) (Set.Icc (-1) 0) ∧
      ¬ ContinuousOn (game433.f 1) game433.S := by
  have h1 : ¬ ContinuousOn (fun a => game433.f 1 ![a, 1]) (Set.Icc (-1) 0) := by
    intro h
    have hu : Filter.Tendsto (fun k : ℕ => -(1 / ((k : ℝ) + 1))) Filter.atTop (nhds 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    have hpos : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) := fun k => by positivity
    have hle : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => by
      rw [div_le_one (by positivity)]
      linarith [k.cast_nonneg (α := ℝ)]
    have h2 := (h 0 ⟨by norm_num, le_rfl⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hu, Filter.Eventually.of_forall fun k =>
        ⟨by linarith [hle k], by linarith [hpos k]⟩⟩)
    have h3 : ∀ k : ℕ, ((fun a => game433.f 1 ![a, 1]) ∘ fun k : ℕ => -(1 / ((k : ℝ) + 1))) k ≤ 0 :=
      fun k => by
        have h4 : -(1 / ((k : ℝ) + 1)) ≠ 0 := by linarith [hpos k] |> ne_of_lt
        simp only [Function.comp_apply, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero,
          Matrix.cons_val_one, payoff433_ne h4]
        nlinarith [sq_nonneg (2 * 1 - -(1 / ((k : ℝ) + 1)))]
    have h5 := le_of_tendsto' h2 h3
    norm_num [payoff433] at h5
  refine ⟨h1, fun h => h1 (h.comp ?_ fun a ha => ?_)⟩
  · exact (continuous_pi (Fin.forall_fin_two.2
      ⟨by simpa using continuous_id', by simpa using continuous_const⟩)).continuousOn
  · exact ⟨by simpa using ha, by norm_num⟩

/-- The game of Example 4.3.3 is supermodular. -/
theorem example_4_3_3_supermodular : game433.IsSupermodular := by
  refine ⟨⟨fun p hp q hq => ?_, fun p hp q hq => ?_⟩, fun i x _ a _ b _ => ?_, ?_⟩
  · exact ⟨⟨le_sup_of_le_left hp.1.1, sup_le hp.1.2 hq.1.2⟩,
      ⟨le_sup_of_le_left hp.2.1, sup_le hp.2.2 hq.2.2⟩⟩
  · exact ⟨⟨le_inf hp.1.1 hq.1.1, inf_le_of_left_le hp.1.2⟩,
      ⟨le_inf hp.2.1 hq.2.1, inf_le_of_left_le hp.2.2⟩⟩
  · rcases le_total a b with h | h
    · rw [sup_eq_right.2 h, inf_eq_left.2 h]; linarith
    · rw [sup_eq_left.2 h, inf_eq_right.2 h]
  · rw [Fin.forall_fin_two]
    refine ⟨fun a _ b _ hab x _ z _ hxz => ?_, fun a _ b _ hab x _ z hz hxz => ?_⟩
    · have h1 : x 1 ≤ z 1 := hxz 1 (by decide)
      simp only [↓reduceIte, Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
        Function.update_of_ne]
      nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 h1)]
    · have h1 : x 0 ≤ z 0 := hxz 0 (by decide)
      obtain ⟨w, hw⟩ := hz
      have h2 : z 0 ≤ 0 := by simpa using hw.1.2
      simpa using payoff433_increasingDiff hab h1 h2

/-- The other hypotheses of Theorems 4.2.1, 4.3.1 and 4.3.3 in Example 4.3.3; `S` is a product. -/
theorem example_4_3_3_regular : game433.S.Nonempty ∧ IsCompact game433.S ∧ game433.IsProduct ∧
    Continuous (game433.f 0) ∧
    ∀ i, ∀ x ∈ game433.others i,
      UpperSemicontinuousOn (fun y => game433.f i (Function.update x i y))
        (game433.feasible i x) := by
  refine ⟨⟨0, by norm_num⟩, ?_, ?_, ?_, Fin.forall_fin_two.2 ⟨fun x _ => ?_, fun x _ => ?_⟩⟩
  · have : game433.S = Set.Icc ![-1, -1] ![0, 1] := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      tauto
    rw [this]
    exact isCompact_Icc
  · refine Set.Subset.antisymm (fun x hx i _ => ⟨x, hx, rfl⟩) fun x hx => ?_
    obtain ⟨w, hw, hw'⟩ := hx 0 trivial
    obtain ⟨v, hv, hv'⟩ := hx 1 trivial
    have hw'' : w 0 = x 0 := hw'
    have hv'' : v 1 = x 1 := hv'
    exact ⟨hw'' ▸ hw.1, hv'' ▸ hv.2⟩
  · simp only [↓reduceIte]
    fun_prop
  · have : Continuous fun y : ℝ => game433.f 0 (Function.update x 0 y) := by
      simp only [↓reduceIte, Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
        Function.update_of_ne]
      fun_prop
    exact this.continuousOn.upperSemicontinuousOn
  · have : (fun y : ℝ => game433.f 1 (Function.update x 1 y)) = payoff433 (x 0) := by
      funext y
      simp
    rw [this]
    exact (payoff433_continuous _).continuousOn.upperSemicontinuousOn

/-- The best response of player 1 in Example 4.3.3 to `x₂ ≤ 0` is `x₂ / 2`. -/
theorem game433_best_zero {x : Fin 2 → ℝ} (hx : -1 ≤ x 1 ∧ x 1 ≤ 0) :
    game433.bestResponse 0 x = {x 1 / 2} := by
  have hf : ∀ y, game433.f 0 (Function.update x 0 y) = -(2 * y - x 1) ^ 2 := fun y => by simp
  have hmem : x 1 / 2 ∈ game433.feasible 0 x := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith [hx.1, hx.2]
  ext y
  rw [Set.mem_singleton_iff]
  constructor
  · intro hy
    have h1 : game433.f 0 (Function.update x 0 (x 1 / 2)) ≤ game433.f 0 (Function.update x 0 y) :=
      hy.2 _ hmem
    rw [hf, hf] at h1
    have h2 : (2 * y - x 1) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    have h3 := pow_eq_zero_iff (two_ne_zero) |>.1 h2
    linarith
  · rintro rfl
    refine ⟨hmem, fun y _ => ?_⟩
    change game433.f 0 (Function.update x 0 y) ≤ game433.f 0 (Function.update x 0 (x 1 / 2))
    rw [hf, hf]
    nlinarith [sq_nonneg (2 * y - x 1)]

/-- The best response of player 2 in Example 4.3.3 to `x₁ < 0` is `x₁ / 2`. -/
theorem game433_best_one {x : Fin 2 → ℝ} (hx : -1 ≤ x 0 ∧ x 0 < 0) :
    game433.bestResponse 1 x = {x 0 / 2} := by
  have hf : ∀ y, game433.f 1 (Function.update x 1 y) = -(2 * y - x 0) ^ 2 := fun y => by
    simp [payoff433_ne hx.2.ne]
  have hmem : x 0 / 2 ∈ game433.feasible 1 x := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith [hx.1, hx.2]
  ext y
  rw [Set.mem_singleton_iff]
  constructor
  · intro hy
    have h1 : game433.f 1 (Function.update x 1 (x 0 / 2)) ≤ game433.f 1 (Function.update x 1 y) :=
      hy.2 _ hmem
    rw [hf, hf] at h1
    have h2 : (2 * y - x 0) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    have h3 := pow_eq_zero_iff (two_ne_zero) |>.1 h2
    linarith
  · rintro rfl
    refine ⟨hmem, fun y _ => ?_⟩
    change game433.f 1 (Function.update x 1 y) ≤ game433.f 1 (Function.update x 1 (x 0 / 2))
    rw [hf, hf]
    nlinarith [sq_nonneg (2 * y - x 0)]

/-- The unique equilibrium point in Example 4.3.3 is `(0, 1)`. -/
theorem example_4_3_3_equilibria : {x | game433.IsEquilibrium x} = {![0, 1]} := by
  ext x
  constructor
  · intro hx
    obtain ⟨hS, hb⟩ := claim_4_1_equilibrium_iff.1 hx
    have h0 : x 0 = 0 := by
      by_contra hne
      have h1 : x 0 < 0 := lt_of_le_of_ne hS.1.2 hne
      have h2 := hb 1
      rw [game433_best_one ⟨hS.1.1, h1⟩, Set.mem_singleton_iff] at h2
      have h3 := hb 0
      rw [game433_best_zero ⟨hS.2.1, by linarith⟩, Set.mem_singleton_iff] at h3
      linarith
    have h1 : game433.f 1 (Function.update x 1 1) ≤ game433.f 1 x :=
      hx.2 1 1 ⟨by simpa using hS.1, by simp⟩
    simp only [one_ne_zero, ↓reduceIte, ne_eq, zero_ne_one, not_false_eq_true,
      Function.update_of_ne, Function.update_self, h0, payoff433_pos zero_le_one] at h1
    have h2 : x 1 = 1 := by
      rcases lt_or_ge (x 1) 0 with h | h
      · rw [payoff433_neg h] at h1
        nlinarith [sq_nonneg (2 * x 1 - 0)]
      · rw [payoff433_pos h] at h1
        nlinarith [hS.2.2]
    funext i
    fin_cases i
    · exact h0
    · exact h2
  · rintro rfl
    refine ⟨by norm_num, Fin.forall_fin_two.2 ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
    · have h1 : y ≤ 0 := by simpa using hy.1.2
      simp only [↓reduceIte, Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
        Function.update_of_ne, Matrix.cons_val_one, Matrix.cons_val_zero]
      nlinarith
    · have h1 : -1 ≤ y ∧ y ≤ 1 := by simpa using hy.2
      simp only [one_ne_zero, ↓reduceIte, ne_eq, zero_ne_one, not_false_eq_true,
        Function.update_of_ne, Function.update_self, Matrix.cons_val_zero, Matrix.cons_val_one,
        payoff433_pos zero_le_one]
      rcases lt_or_ge y 0 with h | h
      · rw [payoff433_neg h]
        nlinarith [sq_nonneg (2 * y - 0)]
      · rw [payoff433_pos h]
        nlinarith

/-- The numbers `-(1/2)^k` lie in `[-1, 0)`, and halving gives the next one. -/
theorem halving433 (k : ℕ) : -1 ≤ -(1 / 2 : ℝ) ^ k ∧ -(1 / 2 : ℝ) ^ k < 0 ∧
    -(1 / 2 : ℝ) ^ k / 2 = -(1 / 2 : ℝ) ^ (k + 1) := by
  have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : 0 < (1 / 2 : ℝ) ^ k := by positivity
  refine ⟨by linarith, by linarith, by ring⟩

/-- `(0, 0)` is not an equilibrium point in Example 4.3.3. -/
theorem example_4_3_3_zero : ¬ game433.IsEquilibrium ![0, 0] := fun h => by
  have h1 : (![0, 0] : Fin 2 → ℝ) ∈ ({![0, 1]} : Set (Fin 2 → ℝ)) := example_4_3_3_equilibria ▸ h
  have := congrFun (Set.mem_singleton_iff.1 h1) 1
  norm_num at this

/-- The least feasible joint strategy in Example 4.3.3. -/
theorem game433_least : IsLeast game433.S ![-1, -1] :=
  ⟨by norm_num, fun y hy => Fin.forall_fin_two.2 ⟨hy.1.1, hy.2.1⟩⟩

/-- **Example 4.3.3** (Topkis, p. 190). All hypotheses of Theorem 4.3.2 hold except that `f₂` is not
continuous; it is continuous in `x₂` and upper semicontinuous in `x`, but not continuous in `x₁`.
Algorithm 4.3.1 generates `x^{0,0} = (-1, -1)`, `x^{k,0} = (-(1/2)^{2k-1}, -(1/2)^{2k})` for
`k ≥ 1` and `x^{k,1} = (-(1/2)^{2k+1}, -(1/2)^{2k})`, which converge to `(0, 0)`, but the unique
equilibrium point is `(0, 1)`. -/
theorem example_4_3_3 :
    (game433.IsSupermodular ∧ game433.S.Nonempty ∧ IsCompact game433.S ∧
      (∀ i, IsLscCorrOn (game433.feasible i) (game433.others i)) ∧
      (∀ i, ∀ x ∈ game433.others i,
        UpperSemicontinuousOn (fun y => game433.f i (Function.update x i y))
          (game433.feasible i x)) ∧
      Continuous (game433.f 0) ∧ (∀ a, Continuous fun b => game433.f 1 ![a, b]) ∧
      UpperSemicontinuous (game433.f 1) ∧
      ¬ ContinuousOn (fun a => game433.f 1 ![a, 1]) (Set.Icc (-1) 0) ∧
      ¬ ContinuousOn (game433.f 1) game433.S) ∧
    {x | game433.IsEquilibrium x} = {![0, 1]} ∧
    ∃ x, game433.GeneratesRoundRobin x ∧ x 0 0 = ![-1, -1] ∧
      (∀ k, 1 ≤ k → x k 0 = ![-(1 / 2) ^ (2 * k - 1), -(1 / 2) ^ (2 * k)]) ∧
      (∀ k, x k 1 = ![-(1 / 2) ^ (2 * k + 1), -(1 / 2) ^ (2 * k)]) ∧
      (∀ i ≤ 2, Filter.Tendsto (fun k => x k i) Filter.atTop (nhds ![0, 0])) ∧
      ¬ game433.IsEquilibrium ![0, 0] := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := example_4_3_3_regular
  let x : ℕ → ℕ → Fin 2 → ℝ := fun k i =>
    ![if i = 0 then if k = 0 then -1 else -(1 / 2) ^ (2 * k - 1) else -(1 / 2) ^ (2 * k + 1),
      if i ≤ 1 then -(1 / 2) ^ (2 * k) else -(1 / 2) ^ (2 * k + 2)]
  have hgen : game433.GeneratesRoundRobin x := by
    refine algorithm_4_3_1.2 ⟨?_, fun k i hi => ?_, fun k => ?_⟩
    · have : x 0 0 = ![-1, -1] := by simp [x]
      rw [this]
      exact game433_least
    · interval_cases i
      · have h6 := halving433 (2 * k)
        have h7 : x k 0 1 = -(1 / 2) ^ (2 * k) := by simp [x]
        have h8 : x k 1 0 = -(1 / 2) ^ (2 * k + 1) := by simp [x]
        refine ⟨?_, Fin.forall_fin_two.2 ⟨by simp, fun _ => by simp [x]⟩⟩
        change IsLeast (game433.bestResponse 0 (x k 0)) (x k 1 0)
        rw [game433_best_zero (by rw [h7]; exact ⟨h6.1, h6.2.1.le⟩), h7, h8, h6.2.2]
        exact isLeast_singleton
      · have h6 := halving433 (2 * k + 1)
        have h7 : x k 1 0 = -(1 / 2) ^ (2 * k + 1) := by simp [x]
        have h8 : x k 2 1 = -(1 / 2) ^ (2 * k + 1 + 1) := by simp [x]
        refine ⟨?_, Fin.forall_fin_two.2 ⟨fun _ => by simp [x], by simp⟩⟩
        change IsLeast (game433.bestResponse 1 (x k 1)) (x k 2 1)
        rw [game433_best_one (by rw [h7]; exact ⟨h6.1, h6.2.1⟩), h7, h8, h6.2.2]
        exact isLeast_singleton
    · have e2 : 2 * (k + 1) = 2 * k + 2 := by ring
      simp [x, e2]
  have hpow : ∀ e : ℕ → ℕ, (∀ k, k ≤ e k + 1) →
      Filter.Tendsto (fun k => -(1 / 2 : ℝ) ^ e k) Filter.atTop (nhds 0) := fun e he => by
    have h6 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).comp (Filter.tendsto_atTop_atTop.2 fun b => ⟨b + 1, fun k hk => by
        have := he k
        omega⟩ : Filter.Tendsto e Filter.atTop Filter.atTop)
    simpa [Function.comp_def] using h6.neg
  refine ⟨⟨example_4_3_3_supermodular, h1, h2, claim_4_2_product_lsc h3, h5, h4, fun a => ?_,
    example_4_3_3_usc, example_4_3_3_not_continuous⟩, example_4_3_3_equilibria, x, hgen,
    by simp [x], fun k hk => ?_, fun k => by simp [x], fun i hi => ?_, example_4_3_3_zero⟩
  · simpa using payoff433_continuous a
  · have : k ≠ 0 := by omega
    simp [x, this]
  · refine tendsto_pi_nhds.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · by_cases h : i = 0
      · refine (hpow (fun k => 2 * k - 1) fun k => by omega).congr'
          ((Filter.eventually_ge_atTop 1).mono fun k hk => ?_)
        have : k ≠ 0 := by omega
        simp [x, h, this]
      · refine (hpow (fun k => 2 * k + 1) fun k => by omega).congr fun k => ?_
        simp [x, h]
    · by_cases h : i ≤ 1
      · refine (hpow (fun k => 2 * k) fun k => by omega).congr fun k => ?_
        simp [x, h]
      · refine (hpow (fun k => 2 * k + 2) fun k => by omega).congr fun k => ?_
        simp [x, h]

/-- **Example 4.3.6** (Topkis, pp. 194-195). In the game of Example 4.3.3 all hypotheses of
Theorem 4.3.4 hold except that `f₂` is not continuous. Algorithm 4.3.2 generates
`x^k = (-(1/2)^k, -(1/2)^k)`, which converges to `(0, 0)`, but the unique equilibrium point is
`(0, 1)`. -/
theorem example_4_3_6 :
    (game433.IsSupermodular ∧ game433.S.Nonempty ∧ IsCompact game433.S ∧
      IsLscCorrOn game433.responses game433.S ∧
      Continuous (game433.f 0) ∧ (∀ a, Continuous fun b => game433.f 1 ![a, b]) ∧
      UpperSemicontinuous (game433.f 1) ∧
      ¬ ContinuousOn (fun a => game433.f 1 ![a, 1]) (Set.Icc (-1) 0) ∧
      ¬ ContinuousOn (game433.f 1) game433.S) ∧
    {x | game433.IsEquilibrium x} = {![0, 1]} ∧
    ∃ x, game433.GeneratesSimultaneous x ∧ (∀ k, x k = ![-(1 / 2) ^ k, -(1 / 2) ^ k]) ∧
      Filter.Tendsto x Filter.atTop (nhds ![0, 0]) ∧ ¬ game433.IsEquilibrium ![0, 0] := by
  obtain ⟨⟨h1, h2, h3, -, -, h4, h5, h6⟩, h7, -⟩ := example_4_3_3
  have hP := example_4_3_3_regular.2.2.1
  refine ⟨⟨h1, h2, h3, claim_4_3_product_responses_lsc hP, h4, h5, h6⟩, h7,
    fun k => ![-(1 / 2) ^ k, -(1 / 2) ^ k], ?_, fun _ => rfl, ?_, example_4_3_3_zero⟩
  · rw [claim_4_3_simultaneous_product hP]
    refine algorithm_4_3_2_product.2 ⟨by simpa using game433_least, fun k => ?_⟩
    have h8 := halving433 k
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [game433_best_zero ⟨h8.1, h8.2.1.le⟩]
      change IsLeast {-(1 / 2 : ℝ) ^ k / 2} (-(1 / 2 : ℝ) ^ (k + 1))
      rw [h8.2.2]
      exact isLeast_singleton
    · rw [game433_best_one ⟨h8.1, h8.2.1⟩]
      change IsLeast {-(1 / 2 : ℝ) ^ k / 2} (-(1 / 2 : ℝ) ^ (k + 1))
      rw [h8.2.2]
      exact isLeast_singleton
  · have h8 : Filter.Tendsto (fun k => -(1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).neg
    exact tendsto_pi_nhds.2 (Fin.forall_fin_two.2 ⟨by simpa using h8, by simpa using h8⟩)

end Topkis.SupermodularGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Tools for the example games

Topkis, *Supermodularity and Complementarity*, Section 4.4 (pp. 195-206). The eight example games
use the same few steps, which are collected here.

* `Game.HasExtremeEquilibria`, `EquilibriaMonotone` and `Game.EntryMonotone` name the conclusions of
  Theorem 4.2.1, of Theorem 4.2.2 and of Theorem 4.2.3.
* `Game.box T f` is the game with `S = ×ᵢ Tᵢ`, the case of all examples except the pricing game;
  `box_supermodular`, `box_equilibria`, `box_parametric` and `box_entry` apply the theory to it. The
  set `S` does not depend on the parameter, so the printed hypotheses of Theorem 4.2.2 are enough.
* `pairwise_increasingDiff`: increasing differences in `(xᵢ, xⱼ)` for each `j ≠ i` on a product give
  increasing differences in `(xᵢ, x₋ᵢ)`.
* `supermodular_of_joint`: payoffs that are supermodular in the joint strategy.
* `Game.dual` and `entry_dual`: Theorem 4.2.3 for the dual order, with the greatest element of `S`.
* `equilibrium_transform`: strictly increasing transformations of the payoffs.
* `equilibrium_preferred`: comparison of the payoffs at ordered equilibrium points.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*}

/-! ### Names for the conclusions of the theory -/

/-- A greatest and a least equilibrium point exist (the conclusion of Theorem 4.2.1). -/
def Game.HasExtremeEquilibria [∀ i, Preorder (X i)] (G : Game ι X) : Prop :=
  (∃ g, IsGreatest {x | G.IsEquilibrium x} g) ∧ ∃ l, IsLeast {x | G.IsEquilibrium x} l

/-- The conclusion of Theorem 4.2.2: for each `t` a greatest and a least equilibrium point exist,
and both increase with `t`. -/
def EquilibriaMonotone [∀ i, Preorder (X i)] {τ : Type*} [Preorder τ] (G : τ → Game ι X) : Prop :=
  (∀ t, (G t).HasExtremeEquilibria) ∧
  (∀ g : τ → ∀ i, X i, (∀ t, IsGreatest {x | (G t).IsEquilibrium x} (g t)) → Monotone g) ∧
  ∀ l : τ → ∀ i, X i, (∀ t, IsLeast {x | (G t).IsEquilibrium x} (l t)) → Monotone l

/-- The conclusion of Theorem 4.2.3: `S` has a least element `x'`, and for each set `N'` of players
the game in which the players outside `N'` have the strategies of `x'` has a greatest and a least
equilibrium point; for the players in `N'` both increase with `N'`. (That these games are
supermodular is `claim_4_2_3_supermodular`.) -/
def Game.EntryMonotone [∀ i, Lattice (X i)] (G : Game ι X) : Prop :=
  ∃ x', IsLeast G.S x' ∧
  (∀ M : Set ι, (G.subgame M x').HasExtremeEquilibria) ∧
  ∀ (M M' : Set ι) (hM : M ⊆ M') (g : ∀ i : M, X i) (g' : ∀ i : M', X i),
    (IsGreatest {x | (G.subgame M x').IsEquilibrium x} g →
      IsGreatest {x | (G.subgame M' x').IsEquilibrium x} g' →
      ∀ (i : ι) (hi : i ∈ M), g ⟨i, hi⟩ ≤ g' ⟨i, hM hi⟩) ∧
    (IsLeast {x | (G.subgame M x').IsEquilibrium x} g →
      IsLeast {x | (G.subgame M' x').IsEquilibrium x} g' →
      ∀ (i : ι) (hi : i ∈ M), g ⟨i, hi⟩ ≤ g' ⟨i, hM hi⟩)

/-- The conclusion of Theorem 4.2.3 for the dual order: `S` has a greatest element `x'`, and for
each set `N'` of players the game in which the players outside `N'` have the strategies of `x'` has
a greatest and a least equilibrium point; for the players in `N'` both decrease if `N'`
increases. -/
def Game.EntryAntitone [∀ i, Lattice (X i)] (G : Game ι X) : Prop :=
  ∃ x', IsGreatest G.S x' ∧
  (∀ M : Set ι, (G.subgame M x').HasExtremeEquilibria) ∧
  ∀ (M M' : Set ι) (hM : M ⊆ M') (g : ∀ i : M, X i) (g' : ∀ i : M', X i),
    (IsGreatest {x | (G.subgame M x').IsEquilibrium x} g →
      IsGreatest {x | (G.subgame M' x').IsEquilibrium x} g' →
      ∀ (i : ι) (hi : i ∈ M), g' ⟨i, hM hi⟩ ≤ g ⟨i, hi⟩) ∧
    (IsLeast {x | (G.subgame M x').IsEquilibrium x} g →
      IsLeast {x | (G.subgame M' x').IsEquilibrium x} g' →
      ∀ (i : ι) (hi : i ∈ M), g' ⟨i, hM hi⟩ ≤ g ⟨i, hi⟩)

/-! ### Conditions for pairs of players -/

/-- `F(yᵢ, x₋ᵢ)` has increasing differences in `(yᵢ, x₋ᵢ)` on `×ᵢ Tᵢ`. -/
def IncreasingDiffOthers [∀ i, Preorder (X i)] (T : ∀ i, Set (X i)) (F : (∀ i, X i) → ℝ)
    (i : ι) : Prop :=
  ∀ a ∈ T i, ∀ b ∈ T i, a ≤ b → ∀ x ∈ Set.univ.pi T, ∀ z ∈ Set.univ.pi T,
    (∀ j, j ≠ i → x j ≤ z j) →
    F (Function.update x i b) - F (Function.update x i a) ≤
      F (Function.update z i b) - F (Function.update z i a)

/-- `F(x)` has increasing differences in `(xᵢ, xⱼ)` on `×ᵢ Tᵢ` for each `j ≠ i`. -/
def IncreasingDiffPairs [∀ i, Preorder (X i)] (T : ∀ i, Set (X i)) (F : (∀ i, X i) → ℝ)
    (i : ι) : Prop :=
  ∀ j, j ≠ i → ∀ w ∈ Set.univ.pi T, IncreasingDiffOn
    (fun a c => F (Function.update (Function.update w i a) j c)) (T i ×ˢ T j)

/-- `F(x)` is increasing in `xⱼ` on `×ᵢ Tᵢ` for each `j ≠ i`. -/
def IncreasingInOthers [∀ i, Preorder (X i)] (T : ∀ i, Set (X i)) (F : (∀ i, X i) → ℝ)
    (i : ι) : Prop :=
  ∀ j, j ≠ i → ∀ w ∈ Set.univ.pi T, MonotoneOn (fun c => F (Function.update w j c)) (T j)

/-- A function of the strategies of the players except `i` that increases with each of them is
increasing. The path from `x` to `z` changes one component at a time inside the product. -/
theorem box_monotone [Finite ι] [∀ i, Preorder (X i)] {T : ∀ i, Set (X i)}
    {φ : (∀ i, X i) → ℝ} {i : ι}
    (h : ∀ j, j ≠ i → ∀ w ∈ Set.univ.pi T, ∀ c ∈ T j, ∀ d ∈ T j, c ≤ d →
      φ (Function.update w j c) ≤ φ (Function.update w j d))
    (hi : ∀ w c, φ (Function.update w i c) = φ w) {x z : ∀ i, X i} (hx : x ∈ Set.univ.pi T)
    (hz : z ∈ Set.univ.pi T) (hxz : ∀ j, j ≠ i → x j ≤ z j) : φ x ≤ φ z := by
  cases nonempty_fintype ι
  have key : ∀ s : Finset ι, φ x ≤ φ (s.piecewise z x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      refine ih.trans ?_
      rw [Finset.piecewise_insert]
      by_cases hai : a = i
      · subst hai
        rw [hi]
      · have hw : s.piecewise z x ∈ Set.univ.pi T := fun j _ => by
          by_cases hj : j ∈ s
          · simpa [hj] using hz j trivial
          · simpa [hj] using hx j trivial
        have := h a hai _ hw (x a) (hx a trivial) (z a) (hz a trivial) (hxz a hai)
        have e : Function.update (s.piecewise z x) a (x a) = s.piecewise z x := by
          rw [Function.update_eq_self_iff]
          simp [ha]
        rwa [e] at this
  simpa using key Finset.univ

/-- Increasing differences in `(xᵢ, xⱼ)` for each `j ≠ i`, on a product of sets, give increasing
differences in `(xᵢ, x₋ᵢ)`. -/
theorem pairwise_increasingDiff [Finite ι] [∀ i, Preorder (X i)] {T : ∀ i, Set (X i)}
    {F : (∀ i, X i) → ℝ} {i : ι} (h : IncreasingDiffPairs T F i) :
    IncreasingDiffOthers T F i := by
  intro a ha b hb hab x hx z hz hxz
  refine box_monotone (φ := fun w => F (Function.update w i b) - F (Function.update w i a))
    (fun j hj w hw c hc d hd hcd => ?_) (fun w c => by simp) hx hz hxz
  have := h j hj w hw hab hcd ⟨ha, hc⟩ ⟨hb, hc⟩ ⟨ha, hd⟩ ⟨hb, hd⟩
  simp only at this ⊢
  rw [Function.update_comm hj, Function.update_comm hj, Function.update_comm hj,
    Function.update_comm hj]
  linarith

/-- A function that is increasing in `xⱼ` for each `j ≠ i`, on a product of sets, is increasing in
`x₋ᵢ`. -/
theorem increasingInOthers_le [Finite ι] [∀ i, Preorder (X i)] {T : ∀ i, Set (X i)}
    {F : (∀ i, X i) → ℝ} {i : ι} (h : IncreasingInOthers T F i) {a : X i} (ha : a ∈ T i)
    {x z : ∀ i, X i} (hx : x ∈ Set.univ.pi T) (hz : z ∈ Set.univ.pi T)
    (hxz : ∀ j, j ≠ i → x j ≤ z j) : F (Function.update x i a) ≤ F (Function.update z i a) := by
  refine box_monotone (T := T) (φ := fun w => F (Function.update w i a))
    (fun j hj w hw c hc d hd hcd => ?_) (fun w c => by simp) hx hz hxz
  have hw' : Function.update w i a ∈ Set.univ.pi T := fun k _ => by
    by_cases hk : k = i
    · subst hk; simpa using ha
    · simpa [hk] using hw k trivial
  have := h j hj _ hw' hc hd hcd
  simp only at this ⊢
  rwa [Function.update_comm hj, Function.update_comm hj]

/-! ### Games on a product of sets -/

/-- The game with the set of feasible joint strategies `×ᵢ Tᵢ`. -/
abbrev Game.box (T : ∀ i, Set (X i)) (f : ι → (∀ i, X i) → ℝ) : Game ι X := ⟨Set.univ.pi T, f⟩

/-- Replace the irrelevant own component of a point of `S₋ᵢ` by a feasible strategy. -/
theorem others_representative {G : Game ι X} {i : ι} {x : ∀ i, X i} (hx : x ∈ G.others i) :
    ∃ x' ∈ G.S, (∀ j, j ≠ i → x' j = x j) ∧
      ∀ y, Function.update x i y = Function.update x' i y := by
  obtain ⟨w, hw⟩ := hx
  exact ⟨_, hw, fun j hj => by simp [hj], fun y => by simp⟩

omit [DecidableEq ι] in
/-- The strategies of player `i` in a product. -/
theorem box_strategies {T : ∀ i, Set (X i)} {f : ι → (∀ i, X i) → ℝ} (i : ι) :
    (Game.box T f).strategies i ⊆ T i := by
  rintro _ ⟨x, hx, rfl⟩
  exact hx i trivial

omit [DecidableEq ι] in
/-- The game with `S = ×ᵢ Tᵢ` satisfies `S = ×ᵢ Sᵢ`. -/
theorem box_isProduct (T : ∀ i, Set (X i)) (f : ι → (∀ i, X i) → ℝ) : (Game.box T f).IsProduct :=
  Set.Subset.antisymm (fun x hx _ _ => ⟨x, hx, rfl⟩)
    fun _ hx i hi => box_strategies (f := f) i (hx i hi)

/-- The feasible strategies of player `i` in a product. -/
theorem box_feasible {T : ∀ i, Set (X i)} {f : ι → (∀ i, X i) → ℝ} (i : ι) (x : ∀ i, X i) :
    (Game.box T f).feasible i x ⊆ T i := fun _ hy =>
  box_strategies (f := f) i (Game.feasible_subset (Game.box T f) i x hy)

/-- A joint strategy in the product stays there if one strategy is changed. -/
theorem box_update {T : ∀ i, Set (X i)} {x : ∀ i, X i} (hx : x ∈ Set.univ.pi T) {i : ι} {y : X i}
    (hy : y ∈ T i) : Function.update x i y ∈ Set.univ.pi T := fun j _ => by
  by_cases hj : j = i
  · subst hj; simpa using hy
  · simpa [hj] using hx j trivial

/-- The conditions of a supermodular game, for `S = ×ᵢ Tᵢ`. -/
theorem box_supermodular [∀ i, Lattice (X i)] {T : ∀ i, Set (X i)} {f : ι → (∀ i, X i) → ℝ}
    (hT : ∀ i, IsSublattice (T i))
    (hsm : ∀ i, ∀ x ∈ Set.univ.pi T, SupermodularOn (fun y => f i (Function.update x i y)) (T i))
    (hd : ∀ i, IncreasingDiffOthers T (f i) i) : (Game.box T f).IsSupermodular := by
  refine ⟨⟨fun p hp q hq i hi => (hT i).supClosed (hp i hi) (hq i hi),
    fun p hp q hq i hi => (hT i).infClosed (hp i hi) (hq i hi)⟩, fun i x hx => ?_, ?_⟩
  · obtain ⟨x', hx', -, he⟩ := others_representative hx
    simp only [he]
    exact fun a ha b hb => hsm i x' hx' (box_strategies (f := f) i ha)
      (box_strategies (f := f) i hb)
  · intro i a ha b hb hab x hx z hz hxz
    obtain ⟨x', hx', hx1, he⟩ := others_representative hx
    obtain ⟨z', hz', hz1, he'⟩ := others_representative hz
    simp only [he, he']
    exact hd i a (box_strategies (f := f) i ha) b (box_strategies (f := f) i hb) hab x' hx' z' hz'
      fun j hj => by rw [hx1 j hj, hz1 j hj]; exact hxz j hj

/-- An order interval is a sublattice. -/
theorem box_Icc_sublattice {α : Type*} [Lattice α] (a b : α) : IsSublattice (Set.Icc a b) :=
  ⟨fun _ hp _ hq => ⟨le_sup_of_le_left hp.1, sup_le hp.2 hq.2⟩,
    fun _ hp _ hq => ⟨le_inf hp.1 hq.1, inf_le_of_left_le hp.2⟩⟩

/-! ### Payoffs that are supermodular in the joint strategy -/

/-- If each payoff function is supermodular in the joint strategy, then the game is supermodular
(Theorem 2.6.1). -/
theorem supermodular_of_joint [∀ i, Lattice (X i)] {G : Game ι X} (hS : IsSublattice G.S)
    (h : ∀ i, SupermodularOn (G.f i) Set.univ) : G.IsSupermodular := by
  refine ⟨hS, fun i x _ a _ b _ => ?_, fun i a _ b _ hab x _ z _ hxz => ?_⟩
  · have := h i (Set.mem_univ (Function.update x i a)) (Set.mem_univ (Function.update x i b))
    rwa [← Function.update_sup, ← Function.update_inf] at this
  · have hxz' : ∀ j, j ≠ i → Function.update x i b j ≤ Function.update z i a j := fun j hj => by
      simpa [hj] using hxz j hj
    have := h i (Set.mem_univ (Function.update x i b)) (Set.mem_univ (Function.update z i a))
    rw [Game.sup_eq_update hxz', Game.inf_eq_update hxz'] at this
    simp only [Function.update_self, Function.update_idem, sup_eq_left.2 hab,
      inf_eq_right.2 hab] at this
    linarith

/-! ### The dual order -/

/-- The same game with the dual order on each set of strategies. -/
def Game.dual (G : Game ι X) : Game ι fun i => (X i)ᵒᵈ := ⟨G.S, G.f⟩

/-- A supermodular game is supermodular for the dual order. -/
theorem Game.IsSupermodular.dual [∀ i, Lattice (X i)] {G : Game ι X} (h : G.IsSupermodular) :
    G.dual.IsSupermodular := by
  refine ⟨⟨fun p hp q hq => h.sublattice.infClosed hp hq,
    fun p hp q hq => h.sublattice.supClosed hp hq⟩, fun i x hx a ha b hb => ?_, ?_⟩
  · exact (h.supermodular i x hx ha hb).trans_eq (add_comm _ _)
  · intro i a ha b hb hab x hx z hz hxz
    have := h.increasingDiff i b hb a ha hab z hz x hx hxz
    change G.f i (Function.update x i b) - G.f i (Function.update x i a) ≤
      G.f i (Function.update z i b) - G.f i (Function.update z i a)
    linarith

/-- A quasisupermodular function is quasisupermodular for the dual order. -/
theorem quasisupermodular_dual {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α}
    (h : QuasisupermodularOn f S) : QuasisupermodularOn (α := αᵒᵈ) f S := by
  intro a ha b hb
  have h1 := h (x := OrderDual.ofDual b) hb (y := OrderDual.ofDual a) ha
  rw [inf_comm, sup_comm] at h1
  exact ⟨fun k => not_lt.1 fun k' => (h1.2 k').not_ge k,
    fun k => not_le.1 fun k' => (h1.1 k').not_gt k⟩

/-- A quasisupermodular game is quasisupermodular for the dual order. -/
theorem Game.IsQuasisupermodular.dual [∀ i, Lattice (X i)] {G : Game ι X}
    (h : G.IsQuasisupermodular) : G.dual.IsQuasisupermodular := by
  refine ⟨⟨fun p hp q hq => h.sublattice.infClosed hp hq,
    fun p hp q hq => h.sublattice.supClosed hp hq⟩,
    fun i x hx => ?_, ?_⟩
  · have h1 := quasisupermodular_dual (h.quasisupermodular i x hx)
    exact h1
  intro i a ha b hb hab x hx z hz hxz
  have h1 := h.singleCrossing i b hb a ha hab z hz x hx hxz
  exact ⟨fun k => not_lt.1 fun k' => (h1.2 k').not_ge k,
    fun k => not_le.1 fun k' => (h1.1 k').not_gt k⟩

/-! ### Transformations and comparisons -/

/-- The equilibrium points do not change if each payoff function is replaced by a function that
orders the feasible joint strategies in the same way (Topkis, p. 197). -/
theorem equilibrium_transform {G H : Game ι X} (hS : G.S = H.S)
    (h : ∀ i, ∀ p ∈ G.S, ∀ q ∈ G.S, G.f i p ≤ G.f i q ↔ H.f i p ≤ H.f i q) (x : ∀ i, X i) :
    G.IsEquilibrium x ↔ H.IsEquilibrium x := by
  constructor
  · rintro ⟨hx, hm⟩
    refine ⟨hS ▸ hx, fun i y hy => (h i _ ?_ x hx).1 (hm i y ?_)⟩ <;>
    · change _ ∈ G.S
      rw [hS]; exact hy
  · rintro ⟨hx, hm⟩
    rw [← hS] at hx
    refine ⟨hx, fun i y hy => (h i _ hy x hx).2 (hm i y ?_)⟩
    change _ ∈ H.S
    rw [← hS]; exact hy

/-- Two equilibrium points `l ≤ e` of a game with `S = ×ᵢ Tᵢ`. If each payoff decreases with the
strategies of the other players, then each player prefers `l`; if each payoff increases with the
strategies of the other players, then each player prefers `e`. -/
theorem equilibrium_preferred [∀ i, Preorder (X i)] {T : ∀ i, Set (X i)}
    {f : ι → (∀ i, X i) → ℝ} {l e : ∀ i, X i} (hl : (Game.box T f).IsEquilibrium l)
    (he : (Game.box T f).IsEquilibrium e) (hle : l ≤ e) :
    ((∀ i, ∀ x ∈ Set.univ.pi T, ∀ z ∈ Set.univ.pi T, x i = z i → x ≤ z → f i z ≤ f i x) →
      ∀ i, f i e ≤ f i l) ∧
    ((∀ i, ∀ x ∈ Set.univ.pi T, ∀ z ∈ Set.univ.pi T, x i = z i → x ≤ z → f i x ≤ f i z) →
      ∀ i, f i l ≤ f i e) := by
  refine ⟨fun h i => ?_, fun h i => ?_⟩
  · have h1 : Function.update l i (e i) ∈ Set.univ.pi T := box_update hl.1 (he.1 i trivial)
    refine (h i _ h1 e he.1 (by simp) fun j => ?_).trans (hl.2 i (e i) h1)
    by_cases hj : j = i
    · subst hj; simp
    · simpa [hj] using hle j
  · have h1 : Function.update e i (l i) ∈ Set.univ.pi T := box_update he.1 (hl.1 i trivial)
    refine (h i l hl.1 _ h1 (by simp) fun j => ?_).trans (he.2 i (l i) h1)
    by_cases hj : j = i
    · subst hj; simp
    · simpa [hj] using hle j

/-! ### Semicontinuity -/

/-- The negative of a lower semicontinuous function is upper semicontinuous. -/
theorem usc_neg {α : Type*} [TopologicalSpace α] {f : α → ℝ} {s : Set α}
    (h : LowerSemicontinuousOn f s) : UpperSemicontinuousOn (fun x => -f x) s := by
  intro x hx r hr
  filter_upwards [h x hx (-r) (by linarith)] with y hy
  linarith

/-- The product of a nonnegative continuous function and an upper semicontinuous function is upper
semicontinuous. -/
theorem usc_mul {α : Type*} [TopologicalSpace α] {c f : α → ℝ} {s : Set α}
    (hc : ContinuousOn c s) (h0 : ∀ x ∈ s, 0 ≤ c x) (h : UpperSemicontinuousOn f s) :
    UpperSemicontinuousOn (fun x => c x * f x) s := by
  intro x hx r hr
  have h1 : Filter.Tendsto (fun e : ℝ => c x * (f x + e)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (c x * (f x + 0))) :=
    ((continuous_const.mul (continuous_const.add continuous_id)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  rw [add_zero] at h1
  obtain ⟨e, he, he0⟩ := ((h1.eventually (gt_mem_nhds hr)).and self_mem_nhdsWithin).exists
  have he0' : (0 : ℝ) < e := he0
  have h2 : Filter.Tendsto (fun y => c y * (f x + e)) (nhdsWithin x s)
      (nhds (c x * (f x + e))) := (hc x hx).mul_const _
  filter_upwards [h2.eventually (gt_mem_nhds he), h x hx (f x + e) (by linarith),
    self_mem_nhdsWithin] with y h3 h4 hy
  exact (mul_le_mul_of_nonneg_left h4.le (h0 y hy)).trans_lt h3

/-- The logarithm of a positive upper semicontinuous function is upper semicontinuous. -/
theorem usc_log {α : Type*} [TopologicalSpace α] {f : α → ℝ} {s : Set α}
    (h0 : ∀ x ∈ s, 0 < f x) (h : UpperSemicontinuousOn f s) :
    UpperSemicontinuousOn (fun x => Real.log (f x)) s := by
  intro x hx r hr
  filter_upwards [h x hx (Real.exp r) ((Real.log_lt_iff_lt_exp (h0 x hx)).1 hr),
    self_mem_nhdsWithin] with y h3 hy
  exact (Real.log_lt_iff_lt_exp (h0 y hy)).2 h3

/-! ### Application of the theory -/

variable [∀ i, Lattice (X i)]

/-- Theorem 4.2.2 for a finite set `S` that does not depend on `t`, without topology. -/
theorem parametric_finite [Finite ι] {τ : Type*} [Preorder τ] {S : Set (∀ i, X i)}
    {f : τ → ι → (∀ i, X i) → ℝ} (hG : ∀ t, (Game.mk S (f t)).IsSupermodular)
    (hne : S.Nonempty) (hfin : S.Finite)
    (hdt : ∀ i, ∀ x, IncreasingDiffOn (fun y t => f t i (Function.update x i y)) Set.univ) :
    EquilibriaMonotone fun t => Game.mk S (f t) := by
  let _ : ∀ i, TopologicalSpace (X i) := fun _ => ⊥
  have _ : ∀ i, DiscreteTopology (X i) := fun _ => ⟨rfl⟩
  have _ : ∀ i, OrderClosedTopology (X i) := fun _ => ⟨isClosed_discrete _⟩
  exact theorem_4_2_2_common hG hne hfin.isCompact
    (fun t i x _ => (continuous_of_discreteTopology.continuousOn).upperSemicontinuousOn)
    fun t i x _ _ _ _ _ h1 h2 _ _ _ _ => hdt i x h1 h2 trivial trivial trivial trivial

/-- Theorem 4.2.3 for a finite set `S`, without topology. -/
theorem entry_finite [Finite ι] {G : Game ι X} (hG : G.IsSupermodular) (hne : G.S.Nonempty)
    (hfin : G.S.Finite) : G.EntryMonotone := by
  let _ : ∀ i, TopologicalSpace (X i) := fun _ => ⊥
  have _ : ∀ i, DiscreteTopology (X i) := fun _ => ⟨rfl⟩
  have _ : ∀ i, OrderClosedTopology (X i) := fun _ => ⟨isClosed_discrete _⟩
  obtain ⟨x', hx', -, h⟩ := theorem_4_2_3 hG hne hfin.isCompact fun i x _ =>
    (continuous_of_discreteTopology.continuousOn).upperSemicontinuousOn
  exact ⟨x', hx', h⟩

variable [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)]

/-- **Theorem 4.2.3 for the dual order** (used on p. 197): the players outside `N'` have the
strategies of the greatest element of `S`, and the greatest and the least equilibrium points
decrease if players are added. -/
theorem entry_dual [Finite ι] {G : Game ι X} (hG : G.IsSupermodular)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    G.EntryAntitone := by
  obtain ⟨x', hx', -, h2, h3⟩ := theorem_4_2_3 (X := fun i => (X i)ᵒᵈ) hG.dual hne hc husc
  exact ⟨x', hx', fun M => ⟨(h2 M).2, (h2 M).1⟩,
    fun M M' hM g g' => ⟨(h3 M M' hM g g').2, (h3 M M' hM g g').1⟩⟩

/-- The form of `entry_dual` for quasisupermodular games with `S = ×ᵢ Sᵢ`. -/
theorem entry_dual_quasi {G : Game ι X} (hG : G.IsQuasisupermodular) (hP : G.IsProduct)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    G.EntryAntitone := by
  obtain ⟨x', hx', -, h2, h3⟩ :=
    theorem_4_2_3_quasi (X := fun i => (X i)ᵒᵈ) hG.dual hP hne hc husc
  exact ⟨x', hx', fun M => ⟨(h2 M).2, (h2 M).1⟩,
    fun M M' hM g g' => ⟨(h3 M M' hM g g').2, (h3 M M' hM g g').1⟩⟩

/-- The set `×ᵢ Tᵢ` is nonempty and compact. -/
theorem box_regular {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {T : ∀ i, Set (X i)} (hne : ∀ i, (T i).Nonempty) (hc : ∀ i, IsCompact (T i)) :
    (Set.univ.pi T).Nonempty ∧ IsCompact (Set.univ.pi T) :=
  ⟨Set.univ_pi_nonempty_iff.2 hne, isCompact_univ_pi hc⟩

omit [∀ i, Lattice (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- Upper semicontinuity in the own strategy, for `S = ×ᵢ Tᵢ`. -/
theorem box_usc {T : ∀ i, Set (X i)} {f : ι → (∀ i, X i) → ℝ}
    (husc : ∀ i, ∀ x ∈ Set.univ.pi T,
      UpperSemicontinuousOn (fun y => f i (Function.update x i y)) (T i)) :
    ∀ i, ∀ x ∈ (Game.box T f).others i, UpperSemicontinuousOn
      (fun y => f i (Function.update x i y)) ((Game.box T f).feasible i x) := by
  intro i x hx
  obtain ⟨x', hx', -, he⟩ := others_representative hx
  simp only [he]
  exact (husc i x' hx').mono (box_feasible i x)

/-- Theorem 4.2.1 for `S = ×ᵢ Tᵢ`. -/
theorem box_equilibria [Finite ι] {T : ∀ i, Set (X i)} {f : ι → (∀ i, X i) → ℝ}
    (hG : (Game.box T f).IsSupermodular) (hne : ∀ i, (T i).Nonempty) (hc : ∀ i, IsCompact (T i))
    (husc : ∀ i, ∀ x ∈ Set.univ.pi T,
      UpperSemicontinuousOn (fun y => f i (Function.update x i y)) (T i)) :
    (Game.box T f).HasExtremeEquilibria :=
  (theorem_4_2_1 hG (box_regular hne hc).1 (box_regular hne hc).2 (box_usc husc)).2.2

/-- Theorem 4.2.3 for `S = ×ᵢ Tᵢ`. -/
theorem box_entry [Finite ι] {T : ∀ i, Set (X i)} {f : ι → (∀ i, X i) → ℝ}
    (hG : (Game.box T f).IsSupermodular) (hne : ∀ i, (T i).Nonempty) (hc : ∀ i, IsCompact (T i))
    (husc : ∀ i, ∀ x ∈ Set.univ.pi T,
      UpperSemicontinuousOn (fun y => f i (Function.update x i y)) (T i)) :
    (Game.box T f).EntryMonotone := by
  obtain ⟨x', hx', -, h⟩ :=
    theorem_4_2_3 hG (box_regular hne hc).1 (box_regular hne hc).2 (box_usc husc)
  exact ⟨x', hx', h⟩

/-- Theorem 4.2.2 for a set `S = ×ᵢ Tᵢ` that does not depend on `t`. -/
theorem box_parametric [Finite ι] {τ : Type*} [Preorder τ] {T : ∀ i, Set (X i)}
    {f : τ → ι → (∀ i, X i) → ℝ} (hG : ∀ t, (Game.box T (f t)).IsSupermodular)
    (hne : ∀ i, (T i).Nonempty) (hc : ∀ i, IsCompact (T i))
    (husc : ∀ t i, ∀ x ∈ Set.univ.pi T,
      UpperSemicontinuousOn (fun y => f t i (Function.update x i y)) (T i))
    (hdt : ∀ i, ∀ x ∈ Set.univ.pi T, IncreasingDiffOn
      (fun y t => f t i (Function.update x i y)) (T i ×ˢ Set.univ)) :
    EquilibriaMonotone fun t => Game.box T (f t) := by
  refine theorem_4_2_2_common hG (box_regular hne hc).1 (box_regular hne hc).2
    (fun t => box_usc (husc t)) fun t i x hx => ?_
  obtain ⟨x', hx', -, he⟩ := others_representative hx
  simp only [he]
  exact fun a b s u h1 h2 ha hb hc hd => hdt i x' hx' h1 h2
    ⟨box_strategies (f := f t) i ha.1, trivial⟩ ⟨box_strategies (f := f t) i hb.1, trivial⟩
    ⟨box_strategies (f := f t) i hc.1, trivial⟩ ⟨box_strategies (f := f t) i hd.1, trivial⟩

end Topkis.SupermodularGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The pricing game with substitute products

Topkis, *Supermodularity and Complementarity*, Section 4.4.1 (pp. 196-197).

Firm `i` sets the price `xᵢ`, the demand for its product is `Dᵢ(x)`, the unit cost is `tᵢ`, and the
payoff is `(xᵢ - tᵢ) Dᵢ(x)`. The set `S ⊆ ℝⁿ` of feasible price vectors is a compact sublattice, not
necessarily a product. `priceRange S i` is the set `Sᵢ` of the prices of firm `i` in `S`.

* `claim_4_4_1_supermodular`: the game is supermodular if each `Dᵢ` is increasing in `xⱼ` and has
  increasing differences in `(xᵢ, xⱼ)` for `j ≠ i`. The conditions are imposed on `×ᵢ Sᵢ`; it is not
  enough to impose them on `S` (`claim_4_4_1_feasible_only_false`).
* `claim_4_4_1_log_supermodular`, `claim_4_4_1_log_parametric`: the log transformation and the
  effect of the unit costs.
* Existence of equilibrium points needs demand that is upper semicontinuous in the own price, which
  the book does not mention.

The entry of firms is in the module `GamePricingEntry`.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

variable {ι : Type*}

/-- The payoff function of firm `i` (Topkis, p. 196): `(xᵢ - tᵢ) Dᵢ(x)`. -/
def pricingPayoff (D : ι → (ι → ℝ) → ℝ) (t : ι → ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  (x i - t i) * D i x

/-- **Pricing game with substitute products** (Topkis, p. 196). -/
abbrev pricingGame (S : Set (ι → ℝ)) (D : ι → (ι → ℝ) → ℝ) (t : ι → ℝ) : Game ι fun _ => ℝ :=
  ⟨S, pricingPayoff D t⟩

/-- The set `Sᵢ` of the prices of firm `i` in a set `S` of price vectors. -/
def priceRange (S : Set (ι → ℝ)) (i : ι) : Set ℝ := (fun x => x i) '' S

/-- A price vector in `S` is in `×ᵢ Sᵢ`. -/
theorem mem_priceRange {S : Set (ι → ℝ)} {x : ι → ℝ} (hx : x ∈ S) :
    x ∈ Set.univ.pi (priceRange S) := fun _ _ => ⟨x, hx, rfl⟩

variable [DecidableEq ι]

/-- For `a ≥ t` on the prices, the payoff `(yᵢ - tᵢ) Dᵢ(yᵢ, x₋ᵢ)` has increasing differences in
`(yᵢ, x₋ᵢ)` on `×ᵢ Tᵢ` (Topkis, p. 196). -/
theorem claim_4_4_1_increasing_differences [Finite ι] {T : ι → Set ℝ} {D : ι → (ι → ℝ) → ℝ}
    {t : ι → ℝ} {i : ι} (ht : ∀ a ∈ T i, t i ≤ a) (hm : IncreasingInOthers T (D i) i)
    (hd : IncreasingDiffPairs T (D i) i) : IncreasingDiffOthers T (pricingPayoff D t i) i := by
  intro a ha b hb hab x hx z hz hxz
  have h1 := pairwise_increasingDiff hd a ha b hb hab x hx z hz hxz
  have h2 := increasingInOthers_le hm ha hx hz hxz
  simp only [pricingPayoff, Function.update_self]
  have h3 := ht a ha
  nlinarith [mul_nonneg (sub_nonneg.2 (h3.trans hab)) (sub_nonneg.2 h1),
    mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 h2)]

/-- A game with prices as strategies is supermodular if `S` is a sublattice and the payoffs have
increasing differences on `×ᵢ Sᵢ`. -/
theorem priceGame_supermodular {S : Set (ι → ℝ)} {f : ι → (ι → ℝ) → ℝ} (hS : IsSublattice S)
    (hd : ∀ i, IncreasingDiffOthers (priceRange S) (f i) i) :
    (Game.mk (X := fun _ : ι => ℝ) S f).IsSupermodular := by
  refine ⟨hS, fun _ _ _ => (example_2_6_2_a _ _).1, fun i a ha b hb hab x hx z hz hxz => ?_⟩
  obtain ⟨x', hx', hx1, he⟩ := others_representative hx
  obtain ⟨z', hz', hz1, he'⟩ := others_representative hz
  simp only [he, he']
  exact hd i a ha b hb hab x' (mem_priceRange hx') z' (mem_priceRange hz')
    fun j hj => by rw [hx1 j hj, hz1 j hj]; exact hxz j hj

/-- **Pricing game** (Topkis, p. 196): let `S` be a sublattice of `×ᵢ [tᵢ, ∞)`, and for all distinct
firms `i` and `j` let `Dᵢ(x)` be increasing in `xⱼ` and have increasing differences in `(xᵢ, xⱼ)`,
on `×ᵢ Sᵢ`. Then the game is supermodular. -/
theorem claim_4_4_1_supermodular [Finite ι] {S : Set (ι → ℝ)} {D : ι → (ι → ℝ) → ℝ} {t : ι → ℝ}
    (hS : IsSublattice S) (ht : ∀ x ∈ S, ∀ i, t i ≤ x i)
    (hm : ∀ i, IncreasingInOthers (priceRange S) (D i) i)
    (hd : ∀ i, IncreasingDiffPairs (priceRange S) (D i) i) : (pricingGame S D t).IsSupermodular :=
  priceGame_supermodular hS fun i => claim_4_4_1_increasing_differences
    (by rintro _ ⟨x, hx, rfl⟩; exact ht x hx i) (hm i) (hd i)

/-- The payoffs are upper semicontinuous in the own price if the demands are. -/
theorem pricingPayoff_usc {S : Set (ι → ℝ)} {D : ι → (ι → ℝ) → ℝ} {t : ι → ℝ}
    (ht : ∀ x ∈ S, ∀ i, t i ≤ x i)
    (hu : ∀ i, ∀ x ∈ S, UpperSemicontinuousOn (fun y => D i (Function.update x i y))
      {y | Function.update x i y ∈ S}) :
    ∀ i, ∀ x ∈ (pricingGame S D t).others i,
      UpperSemicontinuousOn (fun y => pricingPayoff D t i (Function.update x i y))
        ((pricingGame S D t).feasible i x) := by
  intro i x hx
  obtain ⟨x', hx', hx1, he⟩ := others_representative hx
  rw [Game.feasible_congr _ fun j hj => (hx1 j hj).symm]
  simp only [he, pricingPayoff, Function.update_self]
  refine usc_mul (by fun_prop) (fun y hy => ?_) (hu i x' hx')
  have := ht _ hy i
  rw [Function.update_self] at this
  linarith

/-- The pricing game has a greatest and a least equilibrium point if `S` is also nonempty and
compact and each demand is upper semicontinuous in the own price. -/
theorem claim_4_4_1_equilibria [Finite ι] {S : Set (ι → ℝ)} {D : ι → (ι → ℝ) → ℝ} {t : ι → ℝ}
    (hS : IsSublattice S) (hne : S.Nonempty) (hc : IsCompact S) (ht : ∀ x ∈ S, ∀ i, t i ≤ x i)
    (hm : ∀ i, IncreasingInOthers (priceRange S) (D i) i)
    (hd : ∀ i, IncreasingDiffPairs (priceRange S) (D i) i)
    (hu : ∀ i, ∀ x ∈ S, UpperSemicontinuousOn (fun y => D i (Function.update x i y))
      {y | Function.update x i y ∈ S}) :
    (pricingGame S D t).HasExtremeEquilibria :=
  (theorem_4_2_1 (claim_4_4_1_supermodular hS ht hm hd) hne hc (pricingPayoff_usc ht hu)).2.2

/-! ### Remarks on the conditions -/

omit [DecidableEq ι] in
/-- Upper and lower bounds on the prices and on the differences between the prices of two products
define a compact sublattice of `ℝⁿ` (Topkis, p. 196, with Example 2.2.7(b)). -/
theorem claim_4_4_1_price_constraints (l u : ι → ℝ) (c : ι → ι → ℝ) :
    IsSublattice {x : ι → ℝ | (∀ i, l i ≤ x i ∧ x i ≤ u i) ∧ ∀ i j, x i - x j ≤ c i j} ∧
      IsCompact {x : ι → ℝ | (∀ i, l i ≤ x i ∧ x i ≤ u i) ∧ ∀ i j, x i - x j ≤ c i j} := by
  refine ⟨⟨fun p hp q hq => ⟨fun i => ⟨le_sup_of_le_left (hp.1 i).1, sup_le (hp.1 i).2 (hq.1 i).2⟩,
    fun i j => ?_⟩, fun p hp q hq => ⟨fun i => ⟨le_inf (hp.1 i).1 (hq.1 i).1,
    inf_le_of_left_le (hp.1 i).2⟩, fun i j => ?_⟩⟩, ?_⟩
  · have h1 : p i ≤ max (p j) (q j) + c i j := by
      linarith [hp.2 i j, le_max_left (p j) (q j)]
    have h2 : q i ≤ max (p j) (q j) + c i j := by
      linarith [hq.2 i j, le_max_right (p j) (q j)]
    have : max (p i) (q i) ≤ max (p j) (q j) + c i j := max_le h1 h2
    change max (p i) (q i) - max (p j) (q j) ≤ c i j
    linarith
  · have h1 : min (p i) (q i) - c i j ≤ p j := by linarith [hp.2 i j, min_le_left (p i) (q i)]
    have h2 : min (p i) (q i) - c i j ≤ q j := by linarith [hq.2 i j, min_le_right (p i) (q i)]
    have : min (p i) (q i) - c i j ≤ min (p j) (q j) := le_min h1 h2
    change min (p i) (q i) - min (p j) (q j) ≤ c i j
    linarith
  · refine (isCompact_univ_pi fun i => isCompact_Icc (a := l i) (b := u i)).of_isClosed_subset ?_
      fun x hx i _ => hx.1 i
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun i => ?_).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
    · exact (isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_le (continuous_apply i) continuous_const)
    · exact isClosed_le ((continuous_apply i).sub (continuous_apply j)) continuous_const

/-- A demand function that is a separable function of `x` has increasing differences in `(xᵢ, xⱼ)`
(Topkis, p. 197). -/
theorem claim_4_4_1_separable [Fintype ι] {F : (ι → ℝ) → ℝ} (hF : SeparableOn F Set.univ)
    (T : ι → Set ℝ) (i : ι) : IncreasingDiffPairs T F i := by
  intro j hj w _ a b s u hab hsu _ _ _ _
  obtain ⟨g, hg⟩ := hF
  have h := theorem_2_6_1 (valuationOn_sum_apply g Set.univ).1 hj.symm w hab hsu trivial trivial
    trivial trivial
  simpa only [hg _ trivial] using h

/-- Demand that is affine in the prices, `Dᵢ(x) = αᵢ + βᵢ xᵢ + ∑_{j ≠ i} γᵢⱼ xⱼ` with `γᵢⱼ ≥ 0`,
satisfies the conditions, whatever the sign of `βᵢ`. So the conditions do not exclude a demand that
increases with the own price (Topkis, p. 197). -/
theorem claim_4_4_1_affine [Fintype ι] (α β : ι → ℝ) {γ : ι → ι → ℝ} (hγ : ∀ i j, 0 ≤ γ i j)
    (T : ι → Set ℝ) (i : ι) :
    let D : (ι → ℝ) → ℝ := fun x => α i + β i * x i + ∑ j ∈ Finset.univ.erase i, γ i j * x j
    IncreasingInOthers T D i ∧ IncreasingDiffPairs T D i ∧ Continuous D := by
  intro D
  refine ⟨fun j hj w _ c _ d _ hcd => ?_, fun j hj w _ a b s u _ _ _ _ _ _ => ?_, by fun_prop⟩
  · have h1 : ∀ k, γ i k * Function.update w j c k ≤ γ i k * Function.update w j d k := fun k =>
      mul_le_mul_of_nonneg_left (update_le_update_iff.2 ⟨hcd, fun _ _ => le_rfl⟩ k) (hγ i k)
    have h2 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ.erase i) => h1 k
    simp only [D, Function.update_of_ne hj.symm]
    linarith
  · have h1 : ∀ a c, ∑ k ∈ Finset.univ.erase i,
        γ i k * Function.update (Function.update w i a) j c k =
        ∑ k ∈ Finset.univ.erase i, γ i k * Function.update w j c k := fun a c =>
      Finset.sum_congr rfl fun k hk => by
        rw [Function.update_comm hj.symm, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    simp only [D, h1, Function.update_of_ne hj.symm, Function.update_self]
    linarith

/-- An instance of the pricing game: two firms, prices in `[1, 4]` that differ by at most `2`, unit
costs `1` and demands `10 - 2 xᵢ + xⱼ`. The set `S` is not a product. -/
theorem claim_4_4_1_instance :
    let S : Set (Fin 2 → ℝ) := {x | (∀ i, 1 ≤ x i ∧ x i ≤ 4) ∧ ∀ i j, x i - x j ≤ 2}
    let D : Fin 2 → (Fin 2 → ℝ) → ℝ :=
      fun i x => 10 + -2 * x i + ∑ j ∈ Finset.univ.erase i, 1 * x j
    (pricingGame S D fun _ => 1).IsSupermodular ∧
      (pricingGame S D fun _ => 1).HasExtremeEquilibria ∧
      ¬ (pricingGame S D fun _ => 1).IsProduct := by
  intro S D
  have hS := claim_4_4_1_price_constraints (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 4) fun _ _ => 2
  have hD := fun i => claim_4_4_1_affine (fun _ : Fin 2 => (10 : ℝ)) (fun _ => -2)
    (γ := fun _ _ => 1) (fun _ _ => zero_le_one) (priceRange S) i
  have ht : ∀ x ∈ S, ∀ i, (1 : ℝ) ≤ x i := fun x hx i => (hx.1 i).1
  have h1 : (fun _ => 1 : Fin 2 → ℝ) ∈ S := ⟨fun _ => by norm_num, fun _ _ => by norm_num⟩
  refine ⟨claim_4_4_1_supermodular hS.1 ht (fun i => (hD i).1) fun i => (hD i).2.1,
    claim_4_4_1_equilibria hS.1 ⟨_, h1⟩ hS.2 ht (fun i => (hD i).1) (fun i => (hD i).2.1)
    fun i x _ => ((hD i).2.2.comp (continuous_const.update i
      continuous_id)).continuousOn.upperSemicontinuousOn, fun h => ?_⟩
  have h2 : (![4, 2] : Fin 2 → ℝ) ∈ S :=
    ⟨Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩, by
      simp only [Fin.forall_fin_two]; norm_num⟩
  have h3 : (![4, 1] : Fin 2 → ℝ) ∈ S := by
    have : (![4, 1] : Fin 2 → ℝ) ∈ (pricingGame S D fun _ => 1).S := by
      rw [h]
      intro i _
      fin_cases i
      · exact ⟨_, h2, rfl⟩
      · exact ⟨_, h1, rfl⟩
    exact this
  have := h3.2 0 1
  norm_num at this

/-- The price vectors of the example in `claim_4_4_1_feasible_only_false`: three firms, prices `2`
or `3`, and firms 2 and 3 have the same price. -/
def feasibleOnlyPrices : Set (Fin 3 → ℝ) :=
  {x | (x 0 = 2 ∨ x 0 = 3) ∧ (x 1 = 2 ∨ x 1 = 3) ∧ x 1 = x 2}

/-- The demands of the example: `D₁(x) = 1 + 4 (3 - x₁)(x₂ - 2)` and `D₂ = D₃ = 1`. -/
def feasibleOnlyDemand (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  if i = 0 then 1 + 4 * (3 - x 0) * (x 1 - 2) else 1

/-- It is not enough to impose the two conditions on the demands at the price vectors in `S`
(Topkis, p. 196). In this example `S` is a finite sublattice, the unit costs are `1`, each `Dᵢ` is
positive on `S` and increasing on `S` in the vector of the other prices, and has increasing
differences in each pair of prices on `S`; the last condition is empty for firm 1, because the price
of firm 2 cannot change alone. The equilibrium points are `(3, 2, 2)` and `(2, 3, 3)`, so there is
no greatest one and the game is not supermodular. -/
theorem claim_4_4_1_feasible_only_false :
    IsSublattice feasibleOnlyPrices ∧ feasibleOnlyPrices.Finite ∧
    (∀ x ∈ feasibleOnlyPrices, ∀ i, 1 ≤ x i ∧ 0 < feasibleOnlyDemand i x) ∧
    (∀ i, ∀ x ∈ feasibleOnlyPrices, ∀ z ∈ feasibleOnlyPrices, x i = z i → x ≤ z →
      feasibleOnlyDemand i x ≤ feasibleOnlyDemand i z) ∧
    (∀ i, IncreasingDiffPiOn (feasibleOnlyDemand i) feasibleOnlyPrices) ∧
    {x | (pricingGame feasibleOnlyPrices feasibleOnlyDemand fun _ => 1).IsEquilibrium x} =
      {![3, 2, 2], ![2, 3, 3]} ∧
    ¬ (pricingGame feasibleOnlyPrices feasibleOnlyDemand fun _ => 1).HasExtremeEquilibria ∧
    ¬ (pricingGame feasibleOnlyPrices feasibleOnlyDemand fun _ => 1).IsSupermodular := by
  have hS : IsSublattice feasibleOnlyPrices := by
    refine ⟨fun p hp q hq => ⟨?_, ?_, ?_⟩, fun p hp q hq => ⟨?_, ?_, ?_⟩⟩
    · rcases hp.1 with h | h <;> rcases hq.1 with k | k <;> norm_num [h, k]
    · rcases hp.2.1 with h | h <;> rcases hq.2.1 with k | k <;> norm_num [h, k]
    · simp [hp.2.2, hq.2.2]
    · rcases hp.1 with h | h <;> rcases hq.1 with k | k <;> norm_num [h, k]
    · rcases hp.2.1 with h | h <;> rcases hq.2.1 with k | k <;> norm_num [h, k]
    · simp [hp.2.2, hq.2.2]
  have hext : ∀ (x : Fin 3 → ℝ) (a b c : ℝ), x 0 = a → x 1 = b → x 2 = c → x = ![a, b, c] := by
    rintro x a b c rfl rfl rfl
    funext i
    fin_cases i <;> rfl
  have hfin : feasibleOnlyPrices.Finite := by
    refine (Set.toFinite {![2, 2, 2], ![2, 3, 3], ![3, 2, 2], ![3, 3, 3]}).subset fun x hx => ?_
    obtain ⟨h1, h2, h3⟩ := hx
    rcases h1 with h | h <;> rcases h2 with k | k <;> rw [k] at h3 <;>
      simp [hext x _ _ _ h k h3.symm]
  have hE : {x | (pricingGame feasibleOnlyPrices feasibleOnlyDemand fun _ => 1).IsEquilibrium x} =
      {![3, 2, 2], ![2, 3, 3]} := by
    ext x
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h⟩
      have h4 := h 0 (5 - x 0) ⟨by rcases h1 with k | k <;> norm_num [k], by simpa using h2,
        by simpa using h3⟩
      simp only [pricingPayoff, feasibleOnlyDemand, ↓reduceIte, Function.update_self, ne_eq,
        one_ne_zero, not_false_eq_true, Function.update_of_ne] at h4
      rcases h1 with h | h <;> rcases h2 with k | k <;> rw [k] at h3 <;>
        rw [h, k] at h4 <;> norm_num at h4
      · exact Or.inr (hext x _ _ _ h k h3.symm)
      · exact Or.inl (hext x _ _ _ h k h3.symm)
    · have key : ∀ x ∈ feasibleOnlyPrices,
          (∀ y, y = 2 ∨ y = 3 → (y - 1) * (1 + 4 * (3 - y) * (x 1 - 2)) ≤
            (x 0 - 1) * (1 + 4 * (3 - x 0) * (x 1 - 2))) →
          (pricingGame feasibleOnlyPrices feasibleOnlyDemand fun _ => 1).IsEquilibrium x := by
        intro x hx h
        refine ⟨hx, fun i y hy => ?_⟩
        obtain ⟨k1, -, k3⟩ := hy
        fin_cases i
        · simpa [pricingPayoff, feasibleOnlyDemand] using h y (by simpa using k1)
        · have : y = x 1 := by simpa [hx.2.2] using k3
          subst this
          simp
        · have : y = x 2 := by simpa [hx.2.2] using k3.symm
          subst this
          simp
      rintro (rfl | rfl)
      · refine key _ ⟨by simp, by simp, by simp⟩ fun y hy => ?_
        rcases hy with rfl | rfl <;> norm_num
      · refine key _ ⟨by simp, by simp, by simp⟩ fun y hy => ?_
        rcases hy with rfl | rfl <;> norm_num
  have hno : ¬ (pricingGame feasibleOnlyPrices feasibleOnlyDemand fun _ =>
      1).HasExtremeEquilibria := by
    rintro ⟨⟨g, hg⟩, -⟩
    rw [hE] at hg
    have h1 := hg.2 (Or.inl rfl)
    have h2 := hg.2 (Or.inr rfl)
    rcases hg.1 with h | h
    · rw [h] at h2
      have := h2 1
      norm_num at this
    · rw [h] at h1
      have := h1 0
      norm_num at this
  refine ⟨hS, hfin, ?_, ?_, ?_, hE, hno, fun h => hno
    (theorem_4_2_1_finite h ⟨![2, 2, 2], by simp, by simp, by simp⟩ hfin).2.2⟩
  · rintro x ⟨h1, h2, h3⟩ i
    refine ⟨?_, ?_⟩
    · fin_cases i
      · rcases h1 with h | h <;> norm_num [h]
      · rcases h2 with h | h <;> norm_num [h]
      · rcases h2 with h | h <;> rw [h] at h3 <;> norm_num [← h3]
    · rcases h1 with h | h <;> rcases h2 with k | k <;>
        by_cases hi : i = 0 <;> norm_num [feasibleOnlyDemand, h, k, hi]
  · intro i x hx z hz hxz hle
    by_cases hi : i = 0
    · subst hi
      have h1 := hle 1
      simp only [feasibleOnlyDemand, ↓reduceIte, hxz]
      have h2 : 0 ≤ 3 - z 0 := by rcases hz.1 with h | h <;> norm_num [h]
      nlinarith [mul_nonneg h2 (sub_nonneg.2 h1)]
    · simp [feasibleOnlyDemand, hi]
  · intro i j k hjk w a b s u hab hsu h1 h2 h3 h4
    by_cases hi : i = 0
    · subst hi
      -- a change of the price of firm 2 or of firm 3 alone leaves `S`
      have key : a = b ∨ s = u := by
        fin_cases j <;> fin_cases k <;> simp only [ne_eq, not_true_eq_false] at hjk
        · have k1 : s = w 2 := by simpa using h1.2.2
          have k3 : u = w 2 := by simpa using h3.2.2
          exact Or.inr (by linarith)
        · have k1 : w 1 = s := by simpa using h1.2.2
          have k3 : w 1 = u := by simpa using h3.2.2
          exact Or.inr (by linarith)
        · have k1 : a = w 2 := by simpa using h1.2.2
          have k2 : b = w 2 := by simpa using h2.2.2
          exact Or.inl (by linarith)
        · have k1 : a = s := by simpa using h1.2.2
          have k2 : b = s := by simpa using h2.2.2
          exact Or.inl (by linarith)
        · have k1 : w 1 = a := by simpa using h1.2.2
          have k2 : w 1 = b := by simpa using h2.2.2
          exact Or.inl (by linarith)
        · have k1 : s = a := by simpa using h1.2.2
          have k2 : s = b := by simpa using h2.2.2
          exact Or.inl (by linarith)
      rcases key with rfl | rfl <;> simp
    · simp [feasibleOnlyDemand, hi]

/-! ### The log transformation -/

/-- The game with the transformed payoffs `log fᵢ(x)` (Topkis, p. 197). -/
noncomputable abbrev logPricingGame (S : Set (ι → ℝ)) (D : ι → (ι → ℝ) → ℝ) (t : ι → ℝ) :
    Game ι fun _ => ℝ := ⟨S, fun i x => Real.log (pricingPayoff D t i x)⟩

omit [DecidableEq ι] in
/-- The formula `log fᵢ(x) = log (xᵢ - tᵢ) + log Dᵢ(x)` (Topkis, p. 197). -/
theorem claim_4_4_1_log_payoff {D : ι → (ι → ℝ) → ℝ} {t x : ι → ℝ} {i : ι} (ht : t i < x i)
    (hD : 0 < D i x) :
    Real.log (pricingPayoff D t i x) = Real.log (x i - t i) + Real.log (D i x) :=
  Real.log_mul (sub_pos.2 ht).ne' hD.ne'

/-- The log transformation does not change the equilibrium points (Topkis, p. 197). -/
theorem claim_4_4_1_log_equilibrium {S : Set (ι → ℝ)} {D : ι → (ι → ℝ) → ℝ} {t : ι → ℝ}
    (ht : ∀ x ∈ S, ∀ i, t i < x i) (hD : ∀ i, ∀ x ∈ S, 0 < D i x) (x : ι → ℝ) :
    (pricingGame S D t).IsEquilibrium x ↔ (logPricingGame S D t).IsEquilibrium x :=
  equilibrium_transform (G := pricingGame S D t) (H := logPricingGame S D t) rfl
    (fun i p hp q hq => (Real.log_le_log_iff
    (mul_pos (sub_pos.2 (ht p hp i)) (hD i p hp))
    (mul_pos (sub_pos.2 (ht q hq i)) (hD i q hq))).symm) x

/-- The function `log (y - t)` has increasing differences in `(y, t)` for `t < y`
(Lemma 2.6.2(b)). -/
theorem log_sub_increasingDiff {a b s t : ℝ} (hab : a ≤ b) (hst : s ≤ t) (hta : t < a) :
    Real.log (b - s) - Real.log (a - s) ≤ Real.log (b - t) - Real.log (a - t) := by
  have h1 : 0 < a - t := by linarith
  have h2 : 0 < a - s := by linarith
  have h3 : 0 < b - t := by linarith
  have h4 : 0 < b - s := by linarith
  rw [← Real.log_div h4.ne' h2.ne', ← Real.log_div h3.ne' h1.ne']
  refine Real.log_le_log (div_pos h4 h2) ?_
  rw [div_le_div_iff₀ h2 h1]
  nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hst)]

/-- **Pricing game with log demand** (Topkis, p. 197): let `S` be a sublattice of `×ᵢ (tᵢ, ∞)`, and
for all distinct firms `i` and `j` let `Dᵢ(x)` be positive and let `log Dᵢ(x)` have increasing
differences in `(xᵢ, xⱼ)`, on `×ᵢ Sᵢ`. Then the game with the transformed payoffs is supermodular.
The demand need not be increasing in the prices of the other firms. -/
theorem claim_4_4_1_log_supermodular [Finite ι] {S : Set (ι → ℝ)} {D : ι → (ι → ℝ) → ℝ}
    {t : ι → ℝ} (hS : IsSublattice S) (ht : ∀ x ∈ S, ∀ i, t i < x i)
    (hD : ∀ i, ∀ x ∈ Set.univ.pi (priceRange S), 0 < D i x)
    (hd : ∀ i, IncreasingDiffPairs (priceRange S) (fun x => Real.log (D i x)) i) :
    (logPricingGame S D t).IsSupermodular := by
  refine priceGame_supermodular hS fun i a ha b hb hab x hx z hz hxz => ?_
  have h1 := pairwise_increasingDiff (hd i) a ha b hb hab x hx z hz hxz
  have ht' : ∀ c ∈ priceRange S i, t i < c := by rintro _ ⟨y, hy, rfl⟩; exact ht y hy i
  have key : ∀ w ∈ Set.univ.pi (priceRange S), ∀ c ∈ priceRange S i,
      Real.log (pricingPayoff D t i (Function.update w i c)) =
        Real.log (c - t i) + Real.log (D i (Function.update w i c)) := fun w hw c hc => by
    have := claim_4_4_1_log_payoff (D := D) (t := t) (x := Function.update w i c) (i := i)
      (by simpa using ht' c hc) (hD i _ (box_update hw hc))
    simpa using this
  simp only [key x hx a ha, key x hx b hb, key z hz a ha, key z hz b hb]
  linarith

/-- The pricing game itself is then a quasisupermodular game. -/
theorem claim_4_4_1_log_quasisupermodular [Finite ι] {S : Set (ι → ℝ)} {D : ι → (ι → ℝ) → ℝ}
    {t : ι → ℝ} (hS : IsSublattice S) (ht : ∀ x ∈ S, ∀ i, t i < x i)
    (hD : ∀ i, ∀ x ∈ Set.univ.pi (priceRange S), 0 < D i x)
    (hd : ∀ i, IncreasingDiffPairs (priceRange S) (fun x => Real.log (D i x)) i) :
    (pricingGame S D t).IsQuasisupermodular := by
  refine ⟨hS, fun _ _ _ => lemma_2_6_5_a _ _, fun i a ha b hb hab x hx z hz hxz => ?_⟩
  have h1 := (claim_4_4_1_log_supermodular hS ht hD hd).increasingDiff i a ha b hb hab x hx z hz hxz
  have hpos : ∀ w ∈ (pricingGame S D t).others i, ∀ c ∈ priceRange S i,
      0 < pricingPayoff D t i (Function.update w i c) := by
    intro w hw c hc
    obtain ⟨w', hw', -, he⟩ := others_representative hw
    rw [he]
    refine mul_pos ?_ (hD i _ (box_update (mem_priceRange hw') hc))
    obtain ⟨y, hy, rfl⟩ := hc
    simpa using ht y hy i
  have l1 := hpos x hx a ha
  have l2 := hpos x hx b hb
  have l3 := hpos z hz a ha
  have l4 := hpos z hz b hb
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine (Real.log_le_log_iff l3 l4).1 ?_
    have := (Real.log_le_log_iff l1 l2).2 h
    simp only at h1
    linarith
  · refine (Real.log_lt_log_iff l3 l4).1 ?_
    have := (Real.log_lt_log_iff l1 l2).2 h
    simp only at h1
    linarith

/-- **The effect of the unit costs** (Topkis, p. 197): under the conditions of
`claim_4_4_1_log_supermodular` for each cost vector `t` with `S ⊆ ×ᵢ (tᵢ, ∞)`, and with `S` nonempty
and compact and demand upper semicontinuous in the own price, the greatest (least) equilibrium point
exists and increases with `t`, for the transformed payoffs and for the payoffs of the pricing
game. -/
theorem claim_4_4_1_log_parametric [Finite ι] {S : Set (ι → ℝ)} {D : ι → (ι → ℝ) → ℝ}
    (hS : IsSublattice S) (hne : S.Nonempty) (hc : IsCompact S)
    (hD : ∀ i, ∀ x ∈ Set.univ.pi (priceRange S), 0 < D i x)
    (hd : ∀ i, IncreasingDiffPairs (priceRange S) (fun x => Real.log (D i x)) i)
    (hu : ∀ i, ∀ x ∈ S, UpperSemicontinuousOn (fun y => D i (Function.update x i y))
      {y | Function.update x i y ∈ S}) :
    (EquilibriaMonotone fun t : {t : ι → ℝ // ∀ x ∈ S, ∀ i, t i < x i} =>
      logPricingGame S D t.1) ∧
    EquilibriaMonotone fun t : {t : ι → ℝ // ∀ x ∈ S, ∀ i, t i < x i} => pricingGame S D t.1 := by
  have h1 : EquilibriaMonotone fun t : {t : ι → ℝ // ∀ x ∈ S, ∀ i, t i < x i} =>
      logPricingGame S D t.1 := by
    refine theorem_4_2_2_common (fun t => claim_4_4_1_log_supermodular hS t.2 hD hd) hne hc
      (fun t i x hx => usc_log (fun y hy => ?_)
        (pricingPayoff_usc (fun x hx i => (t.2 x hx i).le) hu i x hx)) ?_
    · exact mul_pos (sub_pos.2 (t.2 _ hy i)) (hD i _ (mem_priceRange hy))
    · intro t i x hx a b s u hab hsu ha hb _ _
      obtain ⟨x', hx', -, he⟩ := others_representative hx
      have key : ∀ (r : {t : ι → ℝ // ∀ x ∈ S, ∀ i, t i < x i}), ∀ c ∈ priceRange S i,
          Real.log (pricingPayoff D r.1 i (Function.update x i c)) =
            Real.log (c - r.1 i) + Real.log (D i (Function.update x i c)) := by
        rintro r _ ⟨y, hy, rfl⟩
        have := claim_4_4_1_log_payoff (D := D) (t := r.1) (x := Function.update x i (y i)) (i := i)
          (by simpa using r.2 y hy i)
          (hD i _ (by rw [he]; exact box_update (mem_priceRange hx') ⟨y, hy, rfl⟩))
        simpa using this
      have h2 : u.1 i < a := by obtain ⟨y, hy, rfl⟩ := ha.1; exact u.2 y hy i
      have h3 := log_sub_increasingDiff hab (hsu i) h2
      simp only [key s a ha.1, key s b hb.1, key u a ha.1, key u b hb.1]
      linarith
  refine ⟨h1, ?_⟩
  have h2 : ∀ t : {t : ι → ℝ // ∀ x ∈ S, ∀ i, t i < x i},
      {x | (pricingGame S D t.1).IsEquilibrium x} =
        {x | (logPricingGame S D t.1).IsEquilibrium x} :=
    fun t => Set.ext fun x =>
      claim_4_4_1_log_equilibrium t.2 (fun i x hx => hD i x (mem_priceRange hx)) x
  simpa only [EquilibriaMonotone, Game.HasExtremeEquilibria, h2] using h1

/-- For a demand that is differentiable in the own price, `log Dᵢ(x)` has increasing differences in
`(xᵢ, xⱼ)` for each `j ≠ i` if and only if the price elasticity of the demand of firm `i` is a
decreasing function of the price of each other firm (Topkis, p. 197, with Example 2.6.11). The
prices of firm `i` form a convex set of positive numbers with an interior point. -/
theorem claim_4_4_1_elasticity {T : ι → Set ℝ} {D : (ι → ℝ) → ℝ} {i : ι}
    (hT : Convex ℝ (T i)) (hne : (interior (T i)).Nonempty) (hpos : ∀ p ∈ T i, 0 < p)
    (hD : ∀ x ∈ Set.univ.pi T, 0 < D x)
    (hdiff : ∀ x ∈ Set.univ.pi T,
      DifferentiableAt ℝ (fun p => D (Function.update x i p)) (x i)) :
    IncreasingDiffPairs T (fun x => Real.log (D x)) i ↔
      ∀ j, j ≠ i → ∀ w ∈ Set.univ.pi T, ∀ p ∈ T i, AntitoneOn
        (priceElasticity (fun p c => D (Function.update (Function.update w i p) j c)) p) (T j) := by
  refine forall₂_congr fun j hj => forall₂_congr fun w hw => ?_
  refine (example_2_6_11 (f := fun p c => D (Function.update (Function.update w i p) j c)) hT hne
    hpos (fun p hp c hc => hD _ (box_update (box_update hw hp) hc)) fun p hp c hc => ?_).symm
  have h1 := hdiff _ (box_update (box_update hw hp) hc)
  rw [Function.update_of_ne hj.symm, Function.update_self] at h1
  have h2 : ∀ q, Function.update (Function.update (Function.update w i p) j c) i q =
      Function.update (Function.update w i q) j c := fun q => by
    rw [Function.update_comm hj, Function.update_idem]
  simpa only [h2] using h1

/-- An instance of the log transformation: two firms, prices in `[1, 2]`, and the demands
`exp (-xᵢ + xᵢ xⱼ / 4)`; the unit costs are the vectors with components below `1`. -/
theorem claim_4_4_1_log_instance :
    let S : Set (Fin 2 → ℝ) := {x | ∀ i, 1 ≤ x i ∧ x i ≤ 2}
    let D : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x => Real.exp (-x i + x i * x (1 - i) / 4)
    (∀ t : Fin 2 → ℝ, (∀ i, t i < 1) → (logPricingGame S D t).IsSupermodular) ∧
    EquilibriaMonotone fun t : {t : Fin 2 → ℝ // ∀ x ∈ S, ∀ i, t i < x i} =>
      pricingGame S D t.1 := by
  intro S D
  have hS : IsSublattice S := ⟨fun p hp q hq i =>
      ⟨le_sup_of_le_left (hp i).1, sup_le (hp i).2 (hq i).2⟩, fun p hp q hq i =>
      ⟨le_inf (hp i).1 (hq i).1, inf_le_of_left_le (hp i).2⟩⟩
  have hD : ∀ i, ∀ x ∈ Set.univ.pi (priceRange S), 0 < D i x := fun i x _ => Real.exp_pos _
  have hd : ∀ i, IncreasingDiffPairs (priceRange S) (fun x => Real.log (D i x)) i := by
    intro i j hj w _ a b s u hab hsu _ _ _ _
    have h : (1 - i : Fin 2) = j := by
      fin_cases i <;> fin_cases j <;> simp_all
    subst h
    simp only [D, Real.log_exp, Function.update_self, Function.update_of_ne hj.symm]
    nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hsu)]
  have hc : IsCompact S := by
    have : S = Set.univ.pi fun _ => Set.Icc 1 2 := by
      ext x
      exact ⟨fun h i _ => h i, fun h i => h i trivial⟩
    rw [this]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  refine ⟨fun t ht => claim_4_4_1_log_supermodular hS
    (fun x hx i => (ht i).trans_le (hx i).1) hD hd, (claim_4_4_1_log_parametric hS
    ⟨fun _ => 1, fun _ => by norm_num⟩ hc hD hd fun i x _ => ?_).2⟩
  have h1 : Continuous fun y => D i (Function.update x i y) := by
    have : Continuous (D i) := by fun_prop
    exact this.comp (continuous_const.update i continuous_id)
  exact h1.continuousOn.upperSemicontinuousOn

end Topkis.SupermodularGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The entry of firms in the pricing game

Topkis, *Supermodularity and Complementarity*, p. 197: the price of each firm in the greatest
(least) equilibrium point decreases as firms enter the market. The book derives this from Theorem
4.2.3 with the dual order on the prices: a firm that is not in the market has a price so large that
the firm receives no demand and the demands for the other products are as if the firm were not
present.

* `claim_4_4_1_entry`: the claim, for a firm that is absent if it has its greatest price. The
  condition that such a firm receives no demand is not used.
* `claim_4_4_1_entry_no_interaction`: together with the two conditions on the demands (increasing in
  the other prices, increasing differences) on all prices, the condition that a firm with its
  greatest price receives no demand implies that the demand for each product does not depend on the
  prices of the other firms at all. So the argument sketched in the book covers only markets without
  interaction.
* `claim_4_4_1_entry_no_demand`: a repair. The two conditions on the demand of a firm are imposed at
  the prices below its greatest price only. The game is then quasisupermodular, and the claim holds
  by Theorem 4.2.3 for quasisupermodular games.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

variable {ι : Type*}

/-- The market with the set `M` of firms: `DM i x` is the demand for the product of firm `i` in `M`
at the prices `x` of the firms in `M`, and `SM` is the set of feasible price vectors. -/
abbrev marketGame (M : Set ι) (SM : Set (M → ℝ)) (DM : M → (M → ℝ) → ℝ) (t : ι → ℝ) :
    Game M fun _ => ℝ := ⟨SM, fun i x => (x i - t i) * DM i x⟩

variable [DecidableEq ι]

/-- Prices decrease with entry: for each set `M` of firms the market with the firms in `M` has a
greatest and a least equilibrium point, and for the firms in `M` both decrease if `M` increases. -/
def PricesDecreaseWithEntry (SM : ∀ M : Set ι, Set (M → ℝ)) (DM : ∀ M : Set ι, M → (M → ℝ) → ℝ)
    (t : ι → ℝ) : Prop :=
  (∀ M : Set ι, (marketGame M (SM M) (DM M) t).HasExtremeEquilibria) ∧
  ∀ (M M' : Set ι) (hM : M ⊆ M') (g : M → ℝ) (g' : M' → ℝ),
    (IsGreatest {x | (marketGame M (SM M) (DM M) t).IsEquilibrium x} g →
      IsGreatest {x | (marketGame M' (SM M') (DM M') t).IsEquilibrium x} g' →
      ∀ (i : ι) (hi : i ∈ M), g' ⟨i, hM hi⟩ ≤ g ⟨i, hi⟩) ∧
    (IsLeast {x | (marketGame M (SM M) (DM M) t).IsEquilibrium x} g →
      IsLeast {x | (marketGame M' (SM M') (DM M') t).IsEquilibrium x} g' →
      ∀ (i : ι) (hi : i ∈ M), g' ⟨i, hM hi⟩ ≤ g ⟨i, hi⟩)

/-- The markets with the firms in `M` have the equilibrium points of the games in which the other
firms have their greatest prices `x'`, if a firm with the price `x'ⱼ` has the same effect on the
demands for the other products as a firm that is not in the market. -/
theorem market_of_entry {S : Set (ι → ℝ)} {D : ι → (ι → ℝ) → ℝ} {t x' : ι → ℝ}
    (h : (pricingGame S D t).EntryAntitone) (hx' : IsGreatest S x')
    {SM : ∀ M : Set ι, Set (M → ℝ)} {DM : ∀ M : Set ι, M → (M → ℝ) → ℝ}
    (hSM : ∀ M, SM M = {x | Game.extend (X := fun _ => ℝ) M x' x ∈ S})
    (hDM : ∀ M : Set ι, ∀ i : M, ∀ x ∈ SM M, DM M i x = D i (Game.extend M x' x)) :
    PricesDecreaseWithEntry SM DM t := by
  obtain ⟨y', hy', h1, h2⟩ := h
  obtain rfl : y' = x' := hy'.unique hx'
  have key : ∀ M : Set ι, {x | (marketGame M (SM M) (DM M) t).IsEquilibrium x} =
      {x | ((pricingGame S D t).subgame M y').IsEquilibrium x} := by
    intro M
    have hf : ∀ i : M, ∀ x ∈ SM M, (marketGame M (SM M) (DM M) t).f i x =
        ((pricingGame S D t).subgame M y').f i x := fun i x hx => by
      simp only [Game.subgame, pricingPayoff, hDM M i x hx, Game.extend_mem]
    refine Set.ext fun x => equilibrium_transform (hSM M) (fun i p hp q hq => ?_) x
    rw [hf i p hp, hf i q hq]
  refine ⟨fun M => ?_, fun M M' hM g g' => ?_⟩
  · rw [Game.HasExtremeEquilibria, key]
    exact h1 M
  · rw [key, key]
    exact h2 M M' hM g g'

/-- **Entry in the pricing game** (Topkis, p. 197). Under the conditions of
`claim_4_4_1_equilibria`, let `x'` be the greatest element of `S`, and suppose that a firm with the
price `x'ⱼ` has the same effect on the demands for the other products as a firm that is not in the
market. Then the price of each firm in the greatest (least) equilibrium point decreases as firms
enter the market. -/
theorem claim_4_4_1_entry [Finite ι] {S : Set (ι → ℝ)} {D : ι → (ι → ℝ) → ℝ} {t : ι → ℝ}
    (hS : IsSublattice S) (hne : S.Nonempty) (hc : IsCompact S) (ht : ∀ x ∈ S, ∀ i, t i ≤ x i)
    (hm : ∀ i, IncreasingInOthers (priceRange S) (D i) i)
    (hd : ∀ i, IncreasingDiffPairs (priceRange S) (D i) i)
    (hu : ∀ i, ∀ x ∈ S, UpperSemicontinuousOn (fun y => D i (Function.update x i y))
      {y | Function.update x i y ∈ S}) {x' : ι → ℝ} (hx' : IsGreatest S x')
    {SM : ∀ M : Set ι, Set (M → ℝ)} {DM : ∀ M : Set ι, M → (M → ℝ) → ℝ}
    (hSM : ∀ M, SM M = {x | Game.extend (X := fun _ => ℝ) M x' x ∈ S})
    (hDM : ∀ M : Set ι, ∀ i : M, ∀ x ∈ SM M, DM M i x = D i (Game.extend M x' x)) :
    PricesDecreaseWithEntry SM DM t :=
  market_of_entry (entry_dual (claim_4_4_1_supermodular hS ht hm hd) hne hc
    (pricingPayoff_usc ht hu)) hx' hSM hDM

/-- The argument in the parentheses on p. 197 leaves no interaction between the firms. Let the
demand for product `i` be increasing in the other prices with increasing differences on `×ᵢ Tᵢ`, and
let firm `i` have a price `p` in `Tᵢ`, above all its other prices, at which it receives no demand.
Then the demand for product `i` does not depend on the prices of the other firms. -/
theorem claim_4_4_1_entry_no_interaction [Finite ι] {T : ι → Set ℝ} {D : (ι → ℝ) → ℝ} {i : ι}
    (hm : IncreasingInOthers T D i) (hd : IncreasingDiffPairs T D i) {p : ℝ}
    (hp : IsGreatest (T i) p) (h0 : ∀ x ∈ Set.univ.pi T, x i = p → D x = 0) :
    ∀ x ∈ Set.univ.pi T, ∀ z ∈ Set.univ.pi T, x i = z i → D x = D z := by
  -- first for ordered price vectors
  have key : ∀ a ∈ T i, ∀ x ∈ Set.univ.pi T, ∀ z ∈ Set.univ.pi T, (∀ j, j ≠ i → x j ≤ z j) →
      D (Function.update x i a) = D (Function.update z i a) := by
    intro a ha x hx z hz hxz
    refine le_antisymm (increasingInOthers_le hm ha hx hz hxz) ?_
    have h1 := pairwise_increasingDiff hd a ha p hp.1 (hp.2 ha) x hx z hz hxz
    rw [h0 _ (box_update hx hp.1) (by simp), h0 _ (box_update hz hp.1) (by simp)] at h1
    linarith
  intro x hx z hz hxz
  have hw : x ⊓ z ∈ Set.univ.pi T := fun j hj => by
    rcases min_choice (x j) (z j) with h | h
    · exact (h.symm ▸ hx j hj : min (x j) (z j) ∈ T j)
    · exact (h.symm ▸ hz j hj : min (x j) (z j) ∈ T j)
  have h1 := key (x i) (hx i trivial) _ hw x hx fun j _ => min_le_left _ _
  have h2 := key (x i) (hx i trivial) _ hw z hz fun j _ => min_le_right _ _
  rw [Function.update_eq_self] at h1
  rw [hxz, Function.update_eq_self] at h2
  rw [← h1, hxz, h2]

/-- **Entry with firms that receive no demand** (repair of the argument on p. 197). The prices of
firm `i` are the elements of a set `Pᵢ ⊆ [tᵢ, ∞)` and a price `qᵢ` above all of `Pᵢ` at which the
firm receives no demand. At the prices in `Pᵢ` the demand `Dᵢ` is positive, increasing in the other
prices, and has increasing differences in `(xᵢ, xⱼ)` for `j ≠ i`. Then the pricing game with
`S = ×ᵢ (Pᵢ ∪ {qᵢ})` is quasisupermodular. -/
theorem claim_4_4_1_no_demand_quasisupermodular [Finite ι] {P : ι → Set ℝ} {q t : ι → ℝ}
    {D : ι → (ι → ℝ) → ℝ} (hPt : ∀ i, ∀ a ∈ P i, t i ≤ a) (hPq : ∀ i, ∀ a ∈ P i, a < q i)
    (h0 : ∀ i, ∀ x ∈ Set.univ.pi fun i => insert (q i) (P i), x i = q i → D i x = 0)
    (hpos : ∀ i, ∀ x ∈ Set.univ.pi fun i => insert (q i) (P i), x i ∈ P i → 0 < D i x)
    (hm : ∀ i, ∀ a ∈ P i, IncreasingInOthers (fun i => insert (q i) (P i))
      (fun x => D i (Function.update x i a)) i)
    (hd : ∀ i j, j ≠ i → ∀ w ∈ Set.univ.pi fun i => insert (q i) (P i), IncreasingDiffOn
      (fun a c => D i (Function.update (Function.update w i a) j c)) (P i ×ˢ insert (q j) (P j))) :
    (pricingGame (Set.univ.pi fun i => insert (q i) (P i)) D t).IsQuasisupermodular := by
  set T : ι → Set ℝ := fun i => insert (q i) (P i) with hT
  refine ⟨⟨fun a ha b hb i hi => (example_2_2_5_a (T i)).supClosed (ha i hi) (hb i hi),
    fun a ha b hb i hi => (example_2_2_5_a (T i)).infClosed (ha i hi) (hb i hi)⟩,
    fun _ _ _ => lemma_2_6_5_a _ _, fun i a ha b hb hab x hx z hz hxz => ?_⟩
  obtain ⟨x', hx', hx1, he⟩ := others_representative hx
  obtain ⟨z', hz', hz1, he'⟩ := others_representative hz
  have hxz' : ∀ j, j ≠ i → x' j ≤ z' j := fun j hj => by
    rw [hx1 j hj, hz1 j hj]; exact hxz j hj
  have ha' : a ∈ T i := box_strategies (T := T) (f := pricingPayoff D t) i ha
  have hb' : b ∈ T i := box_strategies (T := T) (f := pricingPayoff D t) i hb
  simp only [he, he', pricingPayoff, Function.update_self]
  -- the payoff at the price without demand is zero
  have hq : ∀ w ∈ Set.univ.pi T, D i (Function.update w i (q i)) = 0 := fun w hw =>
    h0 i _ (box_update hw (Set.mem_insert _ _)) (by simp)
  have hD : ∀ w ∈ Set.univ.pi T, ∀ c ∈ P i, 0 < D i (Function.update w i c) := fun w hw c hc =>
    hpos i _ (box_update hw (Set.mem_insert_of_mem _ hc)) (by simpa using hc)
  rcases hb' with rfl | hbP
  · rw [hq x' hx', hq z' hz']
    rcases ha' with rfl | haP
    · rw [hq x' hx', hq z' hz']
      exact ⟨fun h => h, fun h => h⟩
    · have h1 := hD x' hx' a haP
      have h2 := hD z' hz' a haP
      have h3 := sub_nonneg.2 (hPt i a haP)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h4 : a - t i = 0 := by
          rcases h3.eq_or_lt with h5 | h5
          · exact h5.symm
          · have := mul_pos h5 h1
            linarith
        rw [h4]; simp
      · have := mul_nonneg h3 h1.le
        linarith
  · have haP : a ∈ P i := by
      rcases ha' with rfl | haP
      · exact absurd (hPq i b hbP) hab.not_gt
      · exact haP
    -- below the price without demand the payoffs have increasing differences
    have h1 : D i (Function.update x' i a) ≤ D i (Function.update z' i a) := by
      have := increasingInOthers_le (hm i a haP) (Set.mem_insert_of_mem _ haP) hx' hz' hxz'
      simpa using this
    have h2 : D i (Function.update x' i b) - D i (Function.update x' i a) ≤
        D i (Function.update z' i b) - D i (Function.update z' i a) := by
      refine box_monotone (T := T)
        (φ := fun w => D i (Function.update w i b) - D i (Function.update w i a))
        (fun j hj w hw c hc d hd' hcd => ?_) (fun w c => by simp) hx' hz' hxz'
      have := hd i j hj w hw hab hcd ⟨haP, hc⟩ ⟨hbP, hc⟩ ⟨haP, hd'⟩ ⟨hbP, hd'⟩
      simp only at this ⊢
      rw [Function.update_comm hj, Function.update_comm hj, Function.update_comm hj,
        Function.update_comm hj]
      linarith
    have h3 := sub_nonneg.2 (hPt i a haP)
    have h4 : (b - t i) * D i (Function.update x' i b) - (a - t i) * D i (Function.update x' i a) ≤
        (b - t i) * D i (Function.update z' i b) -
          (a - t i) * D i (Function.update z' i a) := by
      nlinarith [mul_nonneg (h3.trans (sub_le_sub_right hab (t i))) (sub_nonneg.2 h2),
        mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 h1)]
    exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- **Entry with firms that receive no demand** (repair of the argument on p. 197): under the
conditions of `claim_4_4_1_no_demand_quasisupermodular`, with demand upper semicontinuous in the own
price on `Pᵢ`, the price of each firm in the greatest (least) equilibrium point decreases as firms
enter the market. A firm that is not in the market has the price `qⱼ`, receives no demand, and does
not affect the demands for the other products. -/
theorem claim_4_4_1_entry_no_demand [Finite ι] {P : ι → Set ℝ} {q t : ι → ℝ}
    {D : ι → (ι → ℝ) → ℝ} (hPc : ∀ i, IsCompact (P i)) (hPt : ∀ i, ∀ a ∈ P i, t i ≤ a)
    (hPq : ∀ i, ∀ a ∈ P i, a < q i)
    (h0 : ∀ i, ∀ x ∈ Set.univ.pi fun i => insert (q i) (P i), x i = q i → D i x = 0)
    (hpos : ∀ i, ∀ x ∈ Set.univ.pi fun i => insert (q i) (P i), x i ∈ P i → 0 < D i x)
    (hm : ∀ i, ∀ a ∈ P i, IncreasingInOthers (fun i => insert (q i) (P i))
      (fun x => D i (Function.update x i a)) i)
    (hd : ∀ i j, j ≠ i → ∀ w ∈ Set.univ.pi fun i => insert (q i) (P i), IncreasingDiffOn
      (fun a c => D i (Function.update (Function.update w i a) j c)) (P i ×ˢ insert (q j) (P j)))
    (hu : ∀ i, ∀ x ∈ Set.univ.pi fun i => insert (q i) (P i),
      UpperSemicontinuousOn (fun y => D i (Function.update x i y)) (P i))
    {DM : ∀ M : Set ι, M → (M → ℝ) → ℝ}
    (hDM : ∀ M : Set ι, ∀ i : M, ∀ x ∈ Set.univ.pi fun j : M => insert (q j) (P j),
      DM M i x = D i (Game.extend M q x)) :
    PricesDecreaseWithEntry (fun M => Set.univ.pi fun j : M => insert (q j) (P j)) DM t := by
  set T : ι → Set ℝ := fun i => insert (q i) (P i) with hT
  have hqT : q ∈ Set.univ.pi T := fun i _ => Set.mem_insert _ _
  have hquasi := claim_4_4_1_no_demand_quasisupermodular hPt hPq h0 hpos hm hd
  refine market_of_entry (S := Set.univ.pi T) (D := D) (x' := q) (entry_dual_quasi hquasi
    (box_isProduct T _) ⟨q, hqT⟩ (isCompact_univ_pi fun i => (hPc i).insert (q i))
    (box_usc fun i x hx => ?_)) ⟨hqT, fun x hx i => ?_⟩ (fun M => ?_) hDM
  · -- near a price in `P i` only prices in `P i` matter; `q i` is an isolated point
    have hiso : ∀ y ∈ P i, nhdsWithin y (T i) = nhdsWithin y (P i) := fun y hy => by
      have hlt := hPq i y hy
      refine le_antisymm ?_ (nhdsWithin_mono _ (Set.subset_insert _ _))
      rw [nhdsWithin_insert_of_ne hlt.ne]
    intro y hy
    rcases hy with rfl | hy
    · have hcl : nhdsWithin (q i) (T i) = pure (q i) := by
        have hn : q i ∉ closure (P i) := by
          rw [(hPc i).isClosed.closure_eq]
          exact fun h => (hPq i _ h).false
        rw [hT, nhdsWithin_insert, notMem_closure_iff_nhdsWithin_eq_bot.1 hn, sup_bot_eq]
      intro r hr
      rw [hcl]
      exact Filter.eventually_pure.2 hr
    · intro r hr
      rw [hiso y hy]
      refine usc_mul (c := fun y => y - t i) (by fun_prop)
        (fun y hy => sub_nonneg.2 (hPt i y hy)) (hu i x hx) y hy r ?_ |>.mono fun y h => ?_
      · simpa [pricingPayoff] using hr
      · simpa [pricingPayoff] using h
  · rcases hx i trivial with h | h
    · exact h.le
    · exact (hPq i _ h).le
  · ext x
    refine ⟨fun h i _ => ?_, fun h i _ => ?_⟩
    · by_cases hi : i ∈ M
      · rw [Game.extend_mem M q x ⟨i, hi⟩]; exact h ⟨i, hi⟩ trivial
      · rw [Game.extend_notMem M q x hi]; exact Set.mem_insert _ _
    · have := h i trivial
      rwa [Game.extend_mem M q x i] at this

/-- An instance of `claim_4_4_1_entry_no_demand` in which the demands depend on the prices of the
other firms: the unit costs are `1`, each firm has the prices in `[1, 2]` and the price `3`, at
which it receives no demand; the demand of firm `i` at the prices in `[1, 2]` is
`5 - 2 xᵢ + ∑_{j ≠ i} xⱼ`. -/
theorem claim_4_4_1_entry_instance [Fintype ι] :
    let D : ι → (ι → ℝ) → ℝ :=
      fun i x => if x i = 3 then 0 else 5 + -2 * x i + ∑ j ∈ Finset.univ.erase i, 1 * x j
    PricesDecreaseWithEntry (fun M => Set.univ.pi fun _ : M => insert 3 (Set.Icc 1 2))
      (fun M i x => D i (Game.extend M (fun _ => 3) x)) fun _ => 1 := by
  intro D
  set E : ι → (ι → ℝ) → ℝ := fun i x => 5 + -2 * x i + ∑ j ∈ Finset.univ.erase i, 1 * x j with hE
  have hEaff := fun i => claim_4_4_1_affine (fun _ : ι => (5 : ℝ)) (fun _ => -2)
    (γ := fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ => insert 3 (Set.Icc 1 2)) i
  have hne : ∀ y ∈ Set.Icc (1 : ℝ) 2, y ≠ 3 := fun y hy h => by linarith [hy.2]
  have hDE : ∀ i x, x i ∈ Set.Icc (1 : ℝ) 2 → D i x = E i x := fun i x hx => by
    simp [D, E, hne _ hx]
  refine claim_4_4_1_entry_no_demand (P := fun _ => Set.Icc 1 2) (q := fun _ => 3) (t := fun _ => 1)
    (D := D) (fun _ => isCompact_Icc) (fun _ _ ha => ha.1) (fun _ a ha => by linarith [ha.2])
    (fun i x _ h => by simp [D, h]) (fun i x hx hxi => ?_)
    (fun i a ha j hj w hw c hc d hd hcd => ?_)
    (fun i j hj w hw a b s u hab hsu ha hb hc hd => ?_) (fun i x _ => ?_) fun _ _ _ _ => rfl
  · rw [hDE i x hxi]
    have h1 : 0 ≤ ∑ j ∈ Finset.univ.erase i, 1 * x j := Finset.sum_nonneg fun j _ => by
      rcases hx j trivial with h | h
      · rw [h]; norm_num
      · linarith [h.1]
    simp only [hE]
    linarith [hxi.2]
  · simp only
    rw [hDE _ _ (by simpa using ha), hDE _ _ (by simpa using ha), Function.update_comm hj,
      Function.update_comm hj]
    exact (hEaff i).1 j hj _ (box_update hw (Set.mem_insert_of_mem _ ha)) hc hd hcd
  · have h1 : ∀ c ∈ Set.Icc (1 : ℝ) 2, ∀ v,
        D i (Function.update (Function.update w i c) j v) =
          E i (Function.update (Function.update w i c) j v) := fun c hc v =>
      hDE i _ (by simpa [hj.symm] using hc)
    simp only [h1 a ha.1, h1 b hb.1]
    exact (hEaff i).2.1 j hj w hw hab hsu ⟨Set.mem_insert_of_mem _ ha.1, ha.2⟩
      ⟨Set.mem_insert_of_mem _ hb.1, hb.2⟩ ⟨Set.mem_insert_of_mem _ hc.1, hc.2⟩
      ⟨Set.mem_insert_of_mem _ hd.1, hd.2⟩
  · have h1 : Set.EqOn (fun y => D i (Function.update x i y))
        (fun y => E i (Function.update x i y)) (Set.Icc 1 2) := fun y hy =>
      hDE i _ (by simpa using hy)
    exact (((hEaff i).2.2.comp (continuous_const.update i continuous_id)).continuousOn.congr
      h1).upperSemicontinuousOn

/-- An instance of `claim_4_4_1_entry`: prices in `[1, 4]`, unit costs `1` and demands
`10 - 2 xᵢ + ∑_{j ≠ i} xⱼ`, where a firm that is not in the market affects the other demands like a
firm with the price `4`. -/
theorem claim_4_4_1_entry_instance_affine [Fintype ι] :
    PricesDecreaseWithEntry (fun M => Set.univ.pi fun _ : M => Set.Icc 1 4)
      (fun M i x => 10 + -2 * x i + ∑ j ∈ Finset.univ.erase (i : ι),
        1 * Game.extend (X := fun _ => ℝ) M (fun _ => 4) x j) fun _ => 1 := by
  have hD := fun i => claim_4_4_1_affine (fun _ : ι => (10 : ℝ)) (fun _ => -2)
    (γ := fun _ _ => 1) (fun _ _ => zero_le_one)
    (priceRange (Set.univ.pi fun _ : ι => Set.Icc (1 : ℝ) 4)) i
  refine claim_4_4_1_entry (S := Set.univ.pi fun _ : ι => Set.Icc (1 : ℝ) 4)
    (x' := fun _ => 4)
    ⟨fun p hp q hq i hi => (example_2_2_5_a _).supClosed (hp i hi) (hq i hi),
      fun p hp q hq i hi => (example_2_2_5_a _).infClosed (hp i hi) (hq i hi)⟩
    ⟨fun _ => 4, fun _ _ => by norm_num⟩ (isCompact_univ_pi fun _ => isCompact_Icc)
    (fun x hx i => (hx i trivial).1) (fun i => (hD i).1) (fun i => (hD i).2.1)
    (fun i x _ => ((hD i).2.2.comp (continuous_const.update i
      continuous_id)).continuousOn.upperSemicontinuousOn)
    ⟨fun _ _ => by norm_num, fun x hx i => (hx i trivial).2⟩ (fun M => ?_) fun M i x _ => ?_
  · ext x
    refine ⟨fun h i _ => ?_, fun h i _ => ?_⟩
    · by_cases hi : i ∈ M
      · rw [Game.extend_mem (X := fun _ => ℝ) M _ x ⟨i, hi⟩]; exact h ⟨i, hi⟩ trivial
      · rw [Game.extend_notMem (X := fun _ => ℝ) M _ x hi]; norm_num
    · have := h i trivial
      rwa [Game.extend_mem (X := fun _ => ℝ) M _ x i] at this
  · simp only [Game.extend_mem]

end Topkis.SupermodularGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The production game with complementary products

Topkis, *Supermodularity and Complementarity*, Section 4.4.2 (pp. 198-199).

The strategy of firm `i` is `xᵢ = (ηᵢ, qᵢ, θᵢ, αᵢ, σᵢ)` in a set `S i ⊆ ℝ⁵`: the number of products,
quality, technology, advertising and market size, the components `0, …, 4`. In period `τ` demand is
`μᵢ(x, τ)` and the payoff is
`pᵢ μᵢ(x, τ) - cᵢ(μᵢ(x, τ), xᵢ, τ) - κᵢ(xᵢ, τ) - αᵢ - ψᵢ(σᵢ, τ)`.

* `ProductionModel` has the data, `IsComplementary` the hypotheses for one period,
  `IsRegular` compactness and semicontinuity, `IsTimeMonotone` the hypotheses on the dependence on
  the period.
* Added: demand is nonnegative, and the conditions on `cᵢ(z, xᵢ, τ)` are for quantities `z ≥ 0`.
* The book lets `cᵢ` and `κᵢ` depend on the first three components of `xᵢ` only; this is not needed.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

/-- The data of the production game (Topkis, p. 198), with firms `ι` and periods `T`. The strategy
of a firm is a vector in `ℝ⁵`. -/
structure ProductionModel (ι T : Type*) where
  /-- the price `pᵢ` -/
  price : ι → ℝ
  /-- the demand `μᵢ(x, τ)` -/
  demand : ι → (ι → Fin 5 → ℝ) → T → ℝ
  /-- the cost `cᵢ(z, xᵢ, τ)` of the production of `z` units -/
  cost : ι → ℝ → (Fin 5 → ℝ) → T → ℝ
  /-- the technology-related cost `κᵢ(xᵢ, τ)` -/
  techCost : ι → (Fin 5 → ℝ) → T → ℝ
  /-- the marketing cost `ψᵢ(σᵢ, τ)` -/
  marketCost : ι → ℝ → T → ℝ

variable {ι T : Type*}

/-- The payoff function of firm `i` in period `τ` (Topkis, p. 198). -/
def ProductionModel.payoff (m : ProductionModel ι T) (τ : T) (i : ι) (x : ι → Fin 5 → ℝ) : ℝ :=
  m.price i * m.demand i x τ - m.cost i (m.demand i x τ) (x i) τ - m.techCost i (x i) τ - x i 3 -
    m.marketCost i (x i 4) τ

/-- **Production game with complementary products** in period `τ` (Topkis, p. 198). -/
abbrev ProductionModel.game (m : ProductionModel ι T) (S : ι → Set (Fin 5 → ℝ)) (τ : T) :
    Game ι fun _ => Fin 5 → ℝ := Game.box S (m.payoff τ)

variable [DecidableEq ι] (m : ProductionModel ι T) (S : ι → Set (Fin 5 → ℝ)) (τ : T)

/-- The hypotheses for period `τ` (Topkis, p. 198, second paragraph of the section). -/
structure ProductionModel.IsComplementary : Prop where
  sublattice : ∀ i, IsSublattice (S i)
  demand_nonneg : ∀ i, ∀ x ∈ Set.univ.pi S, 0 ≤ m.demand i x τ
  demand_mono : ∀ i, MonotoneOn (fun x => m.demand i x τ) (Set.univ.pi S)
  demand_supermodular : ∀ i, ∀ x ∈ Set.univ.pi S,
    SupermodularOn (fun y => m.demand i (Function.update x i y) τ) (S i)
  demand_diff : ∀ i, IncreasingDiffOthers S (fun x => m.demand i x τ) i
  cost_concave : ∀ i, ∀ y ∈ S i, ConcaveOn ℝ (Set.Ici 0) fun z => m.cost i z y τ
  cost_submodular : ∀ i, SubmodularOn (fun q : ℝ × (Fin 5 → ℝ) => m.cost i q.1 q.2 τ)
    (Set.Ici 0 ×ˢ S i)
  profit_mono : ∀ i, ∀ y ∈ S i,
    MonotoneOn (fun z => m.price i * z - m.cost i z y τ) (Set.Ici 0)
  techCost_submodular : ∀ i, SubmodularOn (fun y => m.techCost i y τ) (S i)

omit [DecidableEq ι] in
/-- The sets of strategies are nonempty and compact, demand is upper semicontinuous and the costs
are lower semicontinuous, in period `τ` (Topkis, pp. 198-199). -/
structure ProductionModel.IsRegular : Prop where
  nonempty : ∀ i, (S i).Nonempty
  compact : ∀ i, IsCompact (S i)
  demand_usc : ∀ i, UpperSemicontinuousOn (fun x => m.demand i x τ) (Set.univ.pi S)
  cost_lsc : ∀ i, LowerSemicontinuousOn (fun q : ℝ × (Fin 5 → ℝ) => m.cost i q.1 q.2 τ)
    (Set.Ici 0 ×ˢ S i)
  techCost_lsc : ∀ i, LowerSemicontinuousOn (fun y => m.techCost i y τ) (S i)
  marketCost_lsc : ∀ i, LowerSemicontinuousOn (fun s => m.marketCost i s τ)
    ((fun y : Fin 5 → ℝ => y 4) '' S i)

variable [Preorder T] in
/-- The hypotheses on the dependence on the period (Topkis, pp. 198-199): demand increases with `τ`
and has increasing differences in `(xᵢ, τ)`; the costs `cᵢ(z, xᵢ, τ)`, `κᵢ(xᵢ, τ)` and `ψᵢ(σᵢ, τ)`
have decreasing differences in `((z, xᵢ), τ)`, in `(xᵢ, τ)` and in `(σᵢ, τ)`. -/
structure ProductionModel.IsTimeMonotone : Prop where
  demand_time : ∀ i, ∀ x ∈ Set.univ.pi S, Monotone (m.demand i x)
  demand_time_diff : ∀ i, ∀ x ∈ Set.univ.pi S,
    IncreasingDiffOn (fun y τ => m.demand i (Function.update x i y) τ) (S i ×ˢ Set.univ)
  cost_time : ∀ i, DecreasingDiffOn (fun (q : ℝ × (Fin 5 → ℝ)) τ => m.cost i q.1 q.2 τ)
    ((Set.Ici 0 ×ˢ S i) ×ˢ Set.univ)
  techCost_time : ∀ i, DecreasingDiffOn (m.techCost i) (S i ×ˢ Set.univ)
  marketCost_time : ∀ i, DecreasingDiffOn (m.marketCost i)
    (((fun y : Fin 5 → ℝ => y 4) '' S i) ×ˢ Set.univ)

/-- The payoff after a change of the own strategy. -/
theorem productionPayoff_update (m : ProductionModel ι T) (τ : T) (i : ι) (x : ι → Fin 5 → ℝ)
    (y : Fin 5 → ℝ) : m.payoff τ i (Function.update x i y) =
      (m.price i * m.demand i (Function.update x i y) τ -
        m.cost i (m.demand i (Function.update x i y) τ) y τ) +
      -m.techCost i y τ + -y 3 + -m.marketCost i (y 4) τ := by
  simp only [ProductionModel.payoff, Function.update_self]
  ring

variable {m S τ}

/-- The profit `pᵢ z - cᵢ(z, y, τ)` is supermodular in `(z, y)` and convex in `z`. -/
theorem ProductionModel.IsComplementary.profit (h : m.IsComplementary S τ) (i : ι) :
    SupermodularOn (fun q : ℝ × (Fin 5 → ℝ) => m.price i * q.1 - m.cost i q.1 q.2 τ)
      (Set.Ici 0 ×ˢ S i) ∧
    ∀ y ∈ S i, ConvexOn ℝ (Set.Ici 0) fun z => m.price i * z - m.cost i z y τ := by
  refine ⟨fun p hp q hq => ?_, fun y hy => ?_⟩
  · have h1 := h.cost_submodular i hp hq
    have h2 : (p ⊔ q).1 + (p ⊓ q).1 = p.1 + q.1 := max_add_min p.1 q.1
    have h3 : m.price i * (p ⊔ q).1 + m.price i * (p ⊓ q).1 =
        m.price i * p.1 + m.price i * q.1 := by rw [← mul_add, h2, mul_add]
    simp only at h1 ⊢
    linarith
  · have h1 : ConvexOn ℝ (Set.Ici (0 : ℝ)) fun z => m.price i * z :=
      ⟨convex_Ici 0, fun u _ v _ a b _ _ _ => by simp only [smul_eq_mul]; linarith⟩
    exact h1.sub (h.cost_concave i y hy)

/-- The increment of the profit from a larger strategy `b ≥ a` and a demand `v ≥ u` is larger if the
demands are larger and have a larger difference. -/
theorem ProductionModel.IsComplementary.profit_increment (h : m.IsComplementary S τ) (i : ι)
    {a b : Fin 5 → ℝ} (ha : a ∈ S i) (hb : b ∈ S i) (hab : a ≤ b) {u v u' v' : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (huu : u ≤ u') (hvv : v ≤ v') (hd : v - u ≤ v' - u') :
    (m.price i * v - m.cost i v b τ) - (m.price i * u - m.cost i u a τ) ≤
      (m.price i * v' - m.cost i v' b τ) - (m.price i * u' - m.cost i u' a τ) := by
  have h1 := convex_four_point ((h.profit i).2 b hb) (h.profit_mono i b hb) (a := v') (b := u)
    (p := u') (q := v) (Set.mem_Ici.2 (by linarith)) (Set.mem_Ici.2 hu)
    (Set.mem_Ici.2 (by linarith)) huv hvv (by linarith)
  have h2 := (h.profit i).1 (x := (u', a)) ⟨Set.mem_Ici.2 (hu.trans huu), ha⟩ (y := (u, b))
    ⟨Set.mem_Ici.2 hu, hb⟩
  rw [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 huu, inf_eq_right.2 huu, sup_eq_right.2 hab,
    inf_eq_left.2 hab] at h2
  simp only at h1 h2
  linarith

omit [DecidableEq ι] in
/-- A function of one component is supermodular. -/
theorem supermodular_component (φ : ℝ → ℝ) (k : Fin 5) (A : Set (Fin 5 → ℝ)) :
    SupermodularOn (fun y => φ (y k)) A := by
  intro p _ q _
  simp only [Pi.sup_apply, Pi.inf_apply]
  rcases le_total (p k) (q k) with h | h
  · rw [sup_eq_right.2 h, inf_eq_left.2 h]; linarith
  · rw [sup_eq_left.2 h, inf_eq_right.2 h]

/-- **Production game** (Topkis, p. 198): under the hypotheses of `IsComplementary` the game is
supermodular. -/
theorem claim_4_4_2_supermodular (h : m.IsComplementary S τ) : (m.game S τ).IsSupermodular := by
  refine box_supermodular h.sublattice (fun i x hx => ?_) fun i a ha b hb hab x hx z hz hxz => ?_
  · simp only [productionPayoff_update]
    have h1 := lemma_2_6_4_one (h.sublattice i) (Z := Set.Ici 0)
      (f := fun y => m.demand i (Function.update x i y) τ)
      (g := fun z y => m.price i * z - m.cost i z y τ)
      (fun a ha b hb hab => h.demand_mono i (box_update hx ha) (box_update hx hb)
        (update_le_update_iff.2 ⟨hab, fun _ _ => le_rfl⟩))
      (h.demand_supermodular i x hx) (convex_Ici 0)
      (fun y hy => h.demand_nonneg i _ (box_update hx hy)) (h.profit i).1 (h.profit_mono i)
      (h.profit i).2
    exact lemma_2_6_1_b (lemma_2_6_1_b (lemma_2_6_1_b h1 (h.techCost_submodular i))
      (supermodular_component (fun r => -r) 3 _))
      (supermodular_component (fun r => -m.marketCost i r τ) 4 _)
  · simp only [productionPayoff_update]
    have hle : ∀ y, Function.update x i y ≤ Function.update z i y := fun y =>
      update_le_update_iff.2 ⟨le_rfl, hxz⟩
    have h1 := h.profit_increment i ha hb hab (h.demand_nonneg i _ (box_update hx ha))
      (h.demand_mono i (box_update hx ha) (box_update hx hb)
        (update_le_update_iff.2 ⟨hab, fun _ _ => le_rfl⟩))
      (h.demand_mono i (box_update hx ha) (box_update hz ha) (hle a))
      (h.demand_mono i (box_update hx hb) (box_update hz hb) (hle b))
      (h.demand_diff i a ha b hb hab x hx z hz hxz)
    linarith

omit [DecidableEq ι] in
/-- If `μ` is upper semicontinuous with nonnegative values, and `G(z, y)` is upper semicontinuous in
`(z, y)` and increasing in `z`, for `z ≥ 0`, then `G(μ(y), y)` is upper semicontinuous. -/
theorem usc_comp_mono {α : Type*} [TopologicalSpace α] {A : Set α} {μ : α → ℝ} {G : ℝ → α → ℝ}
    (hμ : UpperSemicontinuousOn μ A) (h0 : ∀ y ∈ A, 0 ≤ μ y)
    (hG : UpperSemicontinuousOn (fun q : ℝ × α => G q.1 q.2) (Set.Ici 0 ×ˢ A))
    (hm : ∀ y ∈ A, MonotoneOn (fun z => G z y) (Set.Ici 0)) :
    UpperSemicontinuousOn (fun y => G (μ y) y) A := by
  intro y hy r hr
  have h1 := hG (μ y, y) ⟨h0 y hy, hy⟩ r hr
  rw [nhdsWithin_prod_eq, Filter.eventually_prod_iff] at h1
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := h1
  have h2 : nhdsWithin (μ y) (Set.Ioi (μ y)) ≤ nhdsWithin (μ y) (Set.Ici 0) :=
    nhdsWithin_mono _ fun z hz => (h0 y hy).trans (le_of_lt hz)
  obtain ⟨z, hz, hyz⟩ := ((hpa.filter_mono h2).and self_mem_nhdsWithin).exists
  filter_upwards [hpb, hμ y hy z hyz, self_mem_nhdsWithin] with w hw hwz hwA
  exact (hm w hwA (h0 w hwA) (Set.mem_Ici.2 ((h0 w hwA).trans hwz.le)) hwz.le).trans_lt (hp hz hw)

/-- The payoffs are upper semicontinuous in the own strategy. -/
theorem productionPayoff_usc (h : m.IsComplementary S τ) (hr : m.IsRegular S τ) (i : ι)
    {x : ι → Fin 5 → ℝ} (hx : x ∈ Set.univ.pi S) :
    UpperSemicontinuousOn (fun y => m.payoff τ i (Function.update x i y)) (S i) := by
  simp only [productionPayoff_update]
  have hupd : Continuous fun y => Function.update x i y := continuous_const.update i continuous_id
  have h1 : UpperSemicontinuousOn (fun y => m.demand i (Function.update x i y) τ) (S i) :=
    (hr.demand_usc i).comp (g := fun y => Function.update x i y) hupd.continuousOn
      fun y hy => box_update hx hy
  have h2 : UpperSemicontinuousOn (fun q : ℝ × (Fin 5 → ℝ) =>
      m.price i * q.1 - m.cost i q.1 q.2 τ) (Set.Ici 0 ×ˢ S i) := by
    simp only [sub_eq_add_neg]
    exact ((continuous_const.mul continuous_fst).continuousOn.upperSemicontinuousOn).add
      (usc_neg (hr.cost_lsc i))
  have h3 := usc_comp_mono (G := fun z y => m.price i * z - m.cost i z y τ) h1
    (fun y hy => h.demand_nonneg i _ (box_update hx hy)) h2 (h.profit_mono i)
  have h4 : UpperSemicontinuousOn (fun y : Fin 5 → ℝ => -y 3) (S i) :=
    (continuous_apply 3).neg.continuousOn.upperSemicontinuousOn
  have h5 : UpperSemicontinuousOn (fun y : Fin 5 → ℝ => -m.marketCost i (y 4) τ) (S i) :=
    (usc_neg (hr.marketCost_lsc i)).comp (g := fun y : Fin 5 → ℝ => y 4)
      (continuous_apply 4).continuousOn fun y hy => ⟨y, hy, rfl⟩
  exact ((h3.add (usc_neg (hr.techCost_lsc i))).add h4).add h5

/-- Conditions for the greatest (least) equilibrium point to increase as firms enter the market
(Topkis, p. 198): a firm that has not entered has its least strategy. The equilibrium points
exist. -/
theorem claim_4_4_2_entry [Finite ι] (h : m.IsComplementary S τ) (hr : m.IsRegular S τ) :
    (m.game S τ).EntryMonotone :=
  box_entry (claim_4_4_2_supermodular h) hr.nonempty hr.compact
    fun i _ hx => productionPayoff_usc h hr i hx

/-- The payoff has increasing differences in `(xᵢ, τ)` (Topkis, p. 199). -/
theorem claim_4_4_2_time_differences [Preorder T] (h : ∀ τ, m.IsComplementary S τ)
    (ht : m.IsTimeMonotone S) (i : ι) {x : ι → Fin 5 → ℝ} (hx : x ∈ Set.univ.pi S) :
    IncreasingDiffOn (fun y τ => m.payoff τ i (Function.update x i y)) (S i ×ˢ Set.univ) := by
  intro a b s t hab hst ha hb _ _
  have ha' := box_update hx ha.1
  have hb' := box_update hx hb.1
  have hle : Function.update x i a ≤ Function.update x i b :=
    update_le_update_iff.2 ⟨hab, fun _ _ => le_rfl⟩
  have k1 := (h s).profit_increment i ha.1 hb.1 hab ((h s).demand_nonneg i _ ha')
    ((h s).demand_mono i ha' hb' hle) (ht.demand_time i _ ha' hst) (ht.demand_time i _ hb' hst)
    (by have := ht.demand_time_diff i x hx hab hst ha hb ⟨ha.1, trivial⟩ ⟨hb.1, trivial⟩
        simp only at this; linarith)
  have k2 := ht.cost_time i (x := (m.demand i (Function.update x i a) t, a))
    (y := (m.demand i (Function.update x i b) t, b)) ⟨(h t).demand_mono i ha' hb' hle, hab⟩ hst
    ⟨⟨(h t).demand_nonneg i _ ha', ha.1⟩, trivial⟩ ⟨⟨(h t).demand_nonneg i _ hb', hb.1⟩, trivial⟩
    ⟨⟨(h t).demand_nonneg i _ ha', ha.1⟩, trivial⟩ ⟨⟨(h t).demand_nonneg i _ hb', hb.1⟩, trivial⟩
  have k3 := ht.techCost_time i hab hst ha hb ⟨ha.1, trivial⟩ ⟨hb.1, trivial⟩
  have k4 := ht.marketCost_time i (hab 4) hst ⟨⟨a, ha.1, rfl⟩, trivial⟩ ⟨⟨b, hb.1, rfl⟩, trivial⟩
    ⟨⟨a, ha.1, rfl⟩, trivial⟩ ⟨⟨b, hb.1, rfl⟩, trivial⟩
  simp only [productionPayoff_update] at k2 k3 k4 ⊢
  linarith

/-- **Production game with the period as a parameter** (Topkis, pp. 198-199): the greatest (least)
equilibrium point for each period exists and increases with the period. -/
theorem claim_4_4_2_parametric [Finite ι] [PartialOrder T] [Nonempty T]
    (h : ∀ τ, m.IsComplementary S τ) (hr : ∀ τ, m.IsRegular S τ) (ht : m.IsTimeMonotone S) :
    EquilibriaMonotone fun τ => m.game S τ :=
  have τ₀ := Classical.arbitrary T
  box_parametric (fun τ => claim_4_4_2_supermodular (h τ)) (hr τ₀).nonempty (hr τ₀).compact
    (fun τ i _ hx => productionPayoff_usc (h τ) (hr τ) i hx) fun i _ hx =>
      claim_4_4_2_time_differences h ht i hx

/-! ### An instance -/

/-- An instance of the production game: price `3`, demand `(1 + τ) ∑ₖ ∑ₗ xₖₗ` in period
`τ = 0, 1, …`, production cost `z (2 - θ)`, technology cost `θ²` and marketing cost `σ`. -/
def productionSample (ι : Type*) [Fintype ι] : ProductionModel ι ℕ where
  price _ := 3
  demand _ x τ := (1 + τ) * ∑ k, ∑ l, x k l
  cost _ z y _ := z * (2 - y 2)
  techCost _ y _ := y 2 ^ 2
  marketCost _ s _ := s

/-- The hypotheses of the production game hold for `productionSample` with `Sᵢ = [0, 1]⁵`. -/
theorem claim_4_4_2_instance [Fintype ι] :
    (∀ τ, (productionSample ι).IsComplementary (fun _ => Set.Icc 0 1) τ) ∧
    (∀ τ, (productionSample ι).IsRegular (fun _ => Set.Icc 0 1) τ) ∧
    (productionSample ι).IsTimeMonotone fun _ => Set.Icc 0 1 := by
  have hτ : ∀ τ : ℕ, (0 : ℝ) ≤ 1 + τ := fun τ => by positivity
  have hmono : ∀ x z : ι → Fin 5 → ℝ, x ≤ z → ∑ k, ∑ l, x k l ≤ ∑ k, ∑ l, z k l := fun x z h =>
    Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => h k l
  have hupd : ∀ (i : ι) (x : ι → Fin 5 → ℝ) (y : Fin 5 → ℝ),
      ∑ k, ∑ l, Function.update x i y k l =
        ∑ l, y l + ∑ k ∈ Finset.univ.erase i, ∑ l, x k l := fun i x y => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hnn : ∀ x ∈ Set.univ.pi fun _ : ι => Set.Icc (0 : Fin 5 → ℝ) 1, 0 ≤ ∑ k, ∑ l, x k l :=
    fun x hx => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => (hx k trivial).1 l
  refine ⟨fun τ => ⟨fun _ => box_Icc_sublattice _ _, fun i x hx => mul_nonneg (hτ τ) (hnn x hx),
    fun i x _ z _ hxz => mul_le_mul_of_nonneg_left (hmono x z hxz) (hτ τ), fun i x _ p _ q _ => ?_,
    fun i a _ b _ _ x _ z _ _ => ?_, fun i y _ => ?_, fun i p hp q hq => ?_, fun i y hy => ?_,
    fun i => supermodular_component (fun r => -r ^ 2) 2 _⟩, fun τ => ⟨fun _ => ⟨0, by simp⟩,
    fun _ => isCompact_Icc, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩,
    ⟨fun i x hx s t hst => ?_, fun i x _ a b s t hab hst _ _ _ _ => ?_,
    fun i a b s t _ _ _ _ _ _ => ?_, fun i a b s t _ _ _ _ _ _ => ?_,
    fun i a b s t _ _ _ _ _ _ => ?_⟩⟩
  · have h1 : ∑ l, (p ⊔ q) l + ∑ l, (p ⊓ q) l = ∑ l, p l + ∑ l, q l := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => max_add_min (p l) (q l)
    simp only [productionSample, hupd]
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (hτ τ)
  · simp only [productionSample, hupd]
    linarith
  · exact ⟨convex_Ici 0, fun u _ v _ a b _ _ _ => by
      simp only [productionSample, smul_eq_mul]; linarith⟩
  · simp only [productionSample, Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf,
      Pi.sup_apply, Pi.inf_apply]
    rcases le_total p.1 q.1 with h1 | h1 <;> rcases le_total (p.2 2) (q.2 2) with h2 | h2 <;>
      simp only [sup_eq_left.2 h1, sup_eq_left.2 h2, sup_eq_right.2 h1, sup_eq_right.2 h2,
        inf_eq_left.2 h1, inf_eq_left.2 h2, inf_eq_right.2 h1, inf_eq_right.2 h2] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  · intro u _ v _ huv
    have h1 : 0 ≤ y 2 := hy.1 2
    simp only [productionSample]
    nlinarith [mul_nonneg h1 (sub_nonneg.2 huv)]
  · exact (by simp only [productionSample]; fun_prop : Continuous fun x : ι → Fin 5 → ℝ =>
      (productionSample ι).demand i x τ).continuousOn.upperSemicontinuousOn
  · exact (by simp only [productionSample]; fun_prop : Continuous fun q : ℝ × (Fin 5 → ℝ) =>
      (productionSample ι).cost i q.1 q.2 τ).continuousOn.lowerSemicontinuousOn
  · exact (by simp only [productionSample]; fun_prop : Continuous fun y : Fin 5 → ℝ =>
      (productionSample ι).techCost i y τ).continuousOn.lowerSemicontinuousOn
  · exact (by simp only [productionSample]; fun_prop : Continuous fun s : ℝ =>
      (productionSample ι).marketCost i s τ).continuousOn.lowerSemicontinuousOn
  · have h1 : (s : ℝ) ≤ t := Nat.cast_le.2 hst
    exact mul_le_mul_of_nonneg_right (by linarith) (hnn x hx)
  · have h1 : (s : ℝ) ≤ t := Nat.cast_le.2 hst
    have h2 : ∑ l, a l ≤ ∑ l, b l := Finset.sum_le_sum fun l _ => hab l
    simp only [productionSample, hupd]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  · simp [productionSample]
  · simp [productionSample]
  · simp [productionSample]

end Topkis.SupermodularGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The multimarket oligopoly

Topkis, *Supermodularity and Complementarity*, Section 4.4.3 (pp. 199-200).

Firm `i` chooses a vector `x i j` of activity levels in each market `j`, in a set `U i j ⊆ ℝ^{kᵢⱼ}`.
The return in market `j` is a function `h i j` of the strategies of all firms in market `j`, and the
cost is `g i`. The payoff is `∑ⱼ hᵢⱼ(x₁ⱼ, …, xₙⱼ) - gᵢ(xᵢ)`.

The book remarks that the results generalize to a cost that depends on the joint strategy `x`. The
results are proved in this generality (`claim_4_4_3_general_cost` and others), and the case of the
book, a cost `gᵢ(xᵢ)`, is derived.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

variable {ι J : Type*} {K : ι → J → Type*}

/-- The strategies of all firms in market `j`. -/
def marketProfile (j : J) (x : ∀ i, ∀ j, K i j → ℝ) : ∀ i, K i j → ℝ := fun i => x i j

/-- The payoff functions of the multimarket oligopoly, with a cost that depends on the joint
strategy (Topkis, p. 199). -/
def oligopolyPayoff [Fintype J] (h : ∀ (_ : ι) (j : J), (∀ i, K i j → ℝ) → ℝ)
    (g : ι → (∀ i, ∀ j, K i j → ℝ) → ℝ) (i : ι) (x : ∀ i, ∀ j, K i j → ℝ) : ℝ :=
  ∑ j, h i j (marketProfile j x) - g i x

/-- The set `×ⱼ Uᵢⱼ` of strategies of firm `i`. -/
def oligopolyStrategies (U : ∀ i j, Set (K i j → ℝ)) (i : ι) : Set (∀ j, K i j → ℝ) :=
  Set.univ.pi (U i)

/-- **Multimarket oligopoly** with a cost `gᵢ(xᵢ)` (Topkis, p. 199). -/
abbrev oligopolyGame [Fintype J] (U : ∀ i j, Set (K i j → ℝ))
    (h : ∀ (_ : ι) (j : J), (∀ i, K i j → ℝ) → ℝ) (g : ∀ i, (∀ j, K i j → ℝ) → ℝ) :
    Game ι fun i => ∀ j, K i j → ℝ :=
  Game.box (oligopolyStrategies U) (oligopolyPayoff h fun i x => g i (x i))

/-- The strategies in market `j` of a feasible joint strategy. -/
theorem marketProfile_mem {U : ∀ i j, Set (K i j → ℝ)} {x : ∀ i, ∀ j, K i j → ℝ}
    (hx : x ∈ Set.univ.pi (oligopolyStrategies U)) (j : J) :
    marketProfile j x ∈ Set.univ.pi fun i => U i j := fun i _ => hx i trivial j trivial

variable [DecidableEq ι]

/-- The strategies in market `j` after a change of the strategy of firm `i`. -/
theorem marketProfile_update (j : J) (x : ∀ i, ∀ j, K i j → ℝ) (i : ι) (y : ∀ j, K i j → ℝ) :
    marketProfile j (Function.update x i y) =
      Function.update (marketProfile j x) i (y j) := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [marketProfile]
  · simp [marketProfile, hk]

/-- The payoff after a change of the strategy of firm `i`. -/
theorem oligopolyPayoff_update [Fintype J] (h : ∀ (_ : ι) (j : J), (∀ i, K i j → ℝ) → ℝ)
    (g : ι → (∀ i, ∀ j, K i j → ℝ) → ℝ) (i : ι) (x : ∀ i, ∀ j, K i j → ℝ) (y : ∀ j, K i j → ℝ) :
    oligopolyPayoff h g i (Function.update x i y) =
      ∑ j, h i j (Function.update (marketProfile j x) i (y j)) - g i (Function.update x i y) := by
  simp only [oligopolyPayoff, marketProfile_update]

variable [Fintype J] {U : ∀ i j, Set (K i j → ℝ)}

/-- **Multimarket oligopoly** with a cost that depends on the joint strategy (Topkis, p. 199): let
each `Uᵢⱼ` be a sublattice, each `hᵢⱼ` supermodular in `xᵢⱼ` with increasing differences in
`(xᵢⱼ, xₖⱼ)` for `k ≠ i`, and each `gᵢ(x)` submodular in `xᵢ` with decreasing differences in
`(xᵢ, xₖ)` for `k ≠ i`. Then the game is supermodular. -/
theorem claim_4_4_3_general_cost [Finite ι] {h : ∀ (_ : ι) (j : J), (∀ i, K i j → ℝ) → ℝ}
    {g : ι → (∀ i, ∀ j, K i j → ℝ) → ℝ} (hU : ∀ i j, IsSublattice (U i j))
    (hs : ∀ i j, ∀ w ∈ Set.univ.pi fun i => U i j,
      SupermodularOn (fun y => h i j (Function.update w i y)) (U i j))
    (hd : ∀ i j, IncreasingDiffPairs (fun i => U i j) (h i j) i)
    (hgs : ∀ i, ∀ x ∈ Set.univ.pi (oligopolyStrategies U),
      SubmodularOn (fun y => g i (Function.update x i y)) (oligopolyStrategies U i))
    (hgd : ∀ i, IncreasingDiffPairs (oligopolyStrategies U) (fun x => -g i x) i) :
    (Game.box (oligopolyStrategies U) (oligopolyPayoff h g)).IsSupermodular := by
  refine box_supermodular (fun i => isSublattice_box (hU i)) (fun i x hx => ?_)
    fun i a ha b hb hab x hx z hz hxz => ?_
  · have h1 : SupermodularOn (fun y : ∀ j, K i j → ℝ =>
        ∑ j, h i j (Function.update (marketProfile j x) i (y j))) (oligopolyStrategies U i) :=
      supermodularOn_sum _ fun j _ p hp q hq =>
        hs i j _ (marketProfile_mem hx j) (hp j trivial) (hq j trivial)
    have h2 := lemma_2_6_1_b h1 (hgs i x hx)
    simpa only [oligopolyPayoff_update, sub_eq_add_neg] using h2
  · simp only [oligopolyPayoff_update]
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      pairwise_increasingDiff (hd i j) (a j) (ha j trivial) (b j) (hb j trivial) (hab j)
        _ (marketProfile_mem hx j) _ (marketProfile_mem hz j) fun k hk => hxz k hk j
    have h2 := pairwise_increasingDiff (hgd i) a ha b hb hab x hx z hz hxz
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h1
    linarith

omit [Fintype J] in
/-- A cost `gᵢ(xᵢ)` that is submodular satisfies the conditions of `claim_4_4_3_general_cost`. -/
theorem oligopoly_own_cost {g : ∀ i, (∀ j, K i j → ℝ) → ℝ}
    (hg : ∀ i, SubmodularOn (g i) (oligopolyStrategies U i)) :
    (∀ i, ∀ x ∈ Set.univ.pi (oligopolyStrategies U), SubmodularOn
      (fun y => g i (Function.update x i y i)) (oligopolyStrategies U i)) ∧
    ∀ i, IncreasingDiffPairs (oligopolyStrategies U) (fun x => -g i (x i)) i := by
  refine ⟨fun i x _ => by simpa using hg i, fun i j hj w _ a b s t _ _ _ _ _ _ => ?_⟩
  simp [Function.update_of_ne hj.symm]

/-- **Multimarket oligopoly** (Topkis, p. 199): if each `Uᵢⱼ` is a sublattice, each `hᵢⱼ` is
supermodular in `xᵢⱼ` and has increasing differences in `(xᵢⱼ, xₖⱼ)` for each `k ≠ i`, and each
`gᵢ(xᵢ)` is submodular in `xᵢ`, then the game is supermodular. -/
theorem claim_4_4_3_supermodular [Finite ι] {h : ∀ (_ : ι) (j : J), (∀ i, K i j → ℝ) → ℝ}
    {g : ∀ i, (∀ j, K i j → ℝ) → ℝ} (hU : ∀ i j, IsSublattice (U i j))
    (hs : ∀ i j, ∀ w ∈ Set.univ.pi fun i => U i j,
      SupermodularOn (fun y => h i j (Function.update w i y)) (U i j))
    (hd : ∀ i j, IncreasingDiffPairs (fun i => U i j) (h i j) i)
    (hg : ∀ i, SubmodularOn (g i) (oligopolyStrategies U i)) :
    (oligopolyGame U h g).IsSupermodular :=
  claim_4_4_3_general_cost hU hs hd (oligopoly_own_cost hg).1 (oligopoly_own_cost hg).2

omit [DecidableEq ι] [Fintype J] in
/-- The meaning of the hypotheses (Topkis, p. 199, with Theorem 2.6.1): the components of the
strategy of firm `i` in market `j` are complements for the return in market `j`; they are
complements of the components of the strategy of each other firm in market `j`; and all components
of the strategy of firm `i` are complements for its cost. Complementarity of two components is
increasing differences of the return, or of the negative of the cost, in these components. -/
theorem claim_4_4_3_complements [DecidableEq ι] [∀ i j, DecidableEq (K i j)]
    [∀ i, DecidableEq (Σ j, K i j)] {h : ∀ (_ : ι) (j : J), (∀ i, K i j → ℝ) → ℝ}
    {g : ∀ i, (∀ j, K i j → ℝ) → ℝ}
    (hs : ∀ i j, ∀ w ∈ Set.univ.pi fun i => U i j,
      SupermodularOn (fun y => h i j (Function.update w i y)) (U i j))
    (hd : ∀ i j, IncreasingDiffPairs (fun i => U i j) (h i j) i)
    (hg : ∀ i, SubmodularOn (g i) (oligopolyStrategies U i)) (i : ι) :
    (∀ j, ∀ w ∈ Set.univ.pi fun i => U i j,
      IncreasingDiffPiOn (fun y => h i j (Function.update w i y)) (U i j)) ∧
    (∀ j k, k ≠ i → ∀ w ∈ Set.univ.pi fun i => U i j, ∀ (a : K i j) (b : K k j)
      (u : K i j → ℝ) (v : K k j → ℝ), IncreasingDiffOn
        (fun r s => h i j (Function.update (Function.update w i (Function.update u a r)) k
          (Function.update v b s)))
        {p | Function.update u a p.1 ∈ U i j ∧ Function.update v b p.2 ∈ U k j}) ∧
    IncreasingDiffPiOn (fun y : (Σ j, K i j) → ℝ => -g i fun j k => y ⟨j, k⟩)
      {y | (fun j k => y ⟨j, k⟩) ∈ oligopolyStrategies U i} := by
  refine ⟨fun j w hw => theorem_2_6_1 (hs i j w hw), fun j k hk w hw a b u v => ?_, ?_⟩
  · intro r r' s s' hr hss h1 h2 h3 h4
    exact hd i j k hk w hw (update_le_update_iff.2 ⟨hr, fun _ _ => le_rfl⟩)
      (update_le_update_iff.2 ⟨hss, fun _ _ => le_rfl⟩) h1 h2 h3 h4
  · exact theorem_2_6_1 fun p hp q hq => hg i hp hq

/-! ### Existence, entry and parameters -/

/-- The payoffs are upper semicontinuous in the own strategy. -/
theorem oligopolyPayoff_usc {h : ∀ (_ : ι) (j : J), (∀ i, K i j → ℝ) → ℝ}
    {g : ∀ i, (∀ j, K i j → ℝ) → ℝ}
    (hu : ∀ i j, ∀ w ∈ Set.univ.pi fun i => U i j,
      UpperSemicontinuousOn (fun y => h i j (Function.update w i y)) (U i j))
    (hl : ∀ i, LowerSemicontinuousOn (g i) (oligopolyStrategies U i)) :
    ∀ i, ∀ x ∈ Set.univ.pi (oligopolyStrategies U), UpperSemicontinuousOn
      (fun y => oligopolyPayoff h (fun i x => g i (x i)) i (Function.update x i y))
      (oligopolyStrategies U i) := by
  intro i x hx
  simp only [oligopolyPayoff_update, Function.update_self, sub_eq_add_neg]
  refine UpperSemicontinuousOn.add (upperSemicontinuousOn_sum fun j _ => ?_) (usc_neg (hl i))
  exact (hu i j _ (marketProfile_mem hx j)).comp (g := fun y : ∀ j, K i j → ℝ => y j)
    (continuous_apply j).continuousOn fun y hy => hy j trivial

/-- Conditions for the activity levels of each firm in each market in the greatest (least)
equilibrium point to increase as firms enter the markets (Topkis, p. 199): a firm that has not
entered has its least strategy. The equilibrium points exist. -/
theorem claim_4_4_3_entry [Finite ι] {h : ∀ (_ : ι) (j : J), (∀ i, K i j → ℝ) → ℝ}
    {g : ∀ i, (∀ j, K i j → ℝ) → ℝ} (hU : ∀ i j, IsSublattice (U i j))
    (hne : ∀ i j, (U i j).Nonempty) (hc : ∀ i j, IsCompact (U i j))
    (hs : ∀ i j, ∀ w ∈ Set.univ.pi fun i => U i j,
      SupermodularOn (fun y => h i j (Function.update w i y)) (U i j))
    (hd : ∀ i j, IncreasingDiffPairs (fun i => U i j) (h i j) i)
    (hg : ∀ i, SubmodularOn (g i) (oligopolyStrategies U i))
    (hu : ∀ i j, ∀ w ∈ Set.univ.pi fun i => U i j,
      UpperSemicontinuousOn (fun y => h i j (Function.update w i y)) (U i j))
    (hl : ∀ i, LowerSemicontinuousOn (g i) (oligopolyStrategies U i)) :
    (oligopolyGame U h g).EntryMonotone :=
  box_entry (claim_4_4_3_supermodular hU hs hd hg)
    (fun i => Set.univ_pi_nonempty_iff.2 (hne i)) (fun i => isCompact_univ_pi (hc i))
    (oligopolyPayoff_usc hu hl)

/-- **Multimarket oligopoly with a parameter** (Topkis, pp. 199-200): let also each `Uᵢⱼ` be
nonempty and compact, `hᵗᵢⱼ` upper semicontinuous in `xᵢⱼ` with increasing differences in
`(xᵢⱼ, t)`, and `gᵗᵢ` lower semicontinuous with decreasing differences in `(xᵢ, t)`. Then the
greatest (least) equilibrium point exists for each `t` and increases with `t`. The
parameters are the elements of any partially ordered set; in the book they form a subset of
`ℝ^q`. -/
theorem claim_4_4_3_parametric [Finite ι] {τ : Type*} [PartialOrder τ]
    {h : τ → ∀ (_ : ι) (j : J), (∀ i, K i j → ℝ) → ℝ} {g : τ → ∀ i, (∀ j, K i j → ℝ) → ℝ}
    (hU : ∀ i j, IsSublattice (U i j)) (hne : ∀ i j, (U i j).Nonempty)
    (hc : ∀ i j, IsCompact (U i j))
    (hs : ∀ t i j, ∀ w ∈ Set.univ.pi fun i => U i j,
      SupermodularOn (fun y => h t i j (Function.update w i y)) (U i j))
    (hd : ∀ t i j, IncreasingDiffPairs (fun i => U i j) (h t i j) i)
    (hg : ∀ t i, SubmodularOn (g t i) (oligopolyStrategies U i))
    (hu : ∀ t i j, ∀ w ∈ Set.univ.pi fun i => U i j,
      UpperSemicontinuousOn (fun y => h t i j (Function.update w i y)) (U i j))
    (hl : ∀ t i, LowerSemicontinuousOn (g t i) (oligopolyStrategies U i))
    (hht : ∀ i j, ∀ w ∈ Set.univ.pi fun i => U i j,
      IncreasingDiffOn (fun y t => h t i j (Function.update w i y)) (U i j ×ˢ Set.univ))
    (hgt : ∀ i, DecreasingDiffOn (fun y t => g t i y) (oligopolyStrategies U i ×ˢ Set.univ)) :
    EquilibriaMonotone fun t => oligopolyGame U (h t) (g t) := by
  refine box_parametric (fun t => claim_4_4_3_supermodular hU (hs t) (hd t) (hg t))
    (fun i => Set.univ_pi_nonempty_iff.2 (hne i)) (fun i => isCompact_univ_pi (hc i))
    (fun t => oligopolyPayoff_usc (hu t) (hl t)) fun i x hx a b s t hab hst ha hb hc' hd' => ?_
  have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    hht i j _ (marketProfile_mem hx j) (hab j) hst ⟨ha.1 j trivial, trivial⟩
      ⟨hb.1 j trivial, trivial⟩ ⟨hc'.1 j trivial, trivial⟩ ⟨hd'.1 j trivial, trivial⟩
  have h2 := hgt i hab hst ha hb hc' hd'
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h1
  simp only [oligopolyPayoff_update, Function.update_self] at h2 ⊢
  linarith

/-- An instance with the structure of the model of Bulow, Geanakoplos and Klemperer (Topkis,
p. 199): two firms and two markets, one activity in each market, and firm 2 is not active in market
1, where firm 1 is a monopolist. The levels are in `[0, 1]`; the return in market 1 is `xᵢ₁`, the
return in market 2 is `xᵢ₂ + t x₁₂ x₂₂`, and the cost `(xᵢ₁ + xᵢ₂)² - 3 xᵢ₁ xᵢ₂` has economies of
scope. The greatest and the least equilibrium points increase with the strength `t ≥ 0` of the
complementarity. -/
theorem claim_4_4_3_instance :
    let U : ∀ _ _ : Fin 2, Set (Unit → ℝ) :=
      fun i j => if i = 1 ∧ j = 0 then {0} else Set.Icc 0 1
    let h : {t : ℝ // 0 ≤ t} → Fin 2 → Fin 2 → (Fin 2 → Unit → ℝ) → ℝ :=
      fun t i j w => w i () + if j = 0 then 0 else t.1 * (w 0 () * w 1 ())
    let g : ∀ _ : Fin 2, (∀ _ : Fin 2, Unit → ℝ) → ℝ :=
      fun _ y => (y 0 () + y 1 ()) ^ 2 - 3 * (y 0 () * y 1 ())
    (∀ t, (oligopolyGame U (h t) g).IsSupermodular) ∧
      EquilibriaMonotone fun t => oligopolyGame U (h t) g := by
  intro U h g
  have hU : ∀ i j, IsSublattice (U i j) := fun i j => by
    simp only [U]
    split_ifs
    · exact isSublattice_singleton
    · exact box_Icc_sublattice _ _
  have hne : ∀ i j, (U i j).Nonempty := fun i j => by
    simp only [U]
    split_ifs
    · exact Set.singleton_nonempty _
    · exact Set.nonempty_Icc.2 zero_le_one
  have hc : ∀ i j, IsCompact (U i j) := fun i j => by
    simp only [U]
    split_ifs
    · exact isCompact_singleton
    · exact isCompact_Icc
  have h0 : ∀ i j, ∀ y ∈ U i j, 0 ≤ y () := fun i j y hy => by
    simp only [U] at hy
    split_ifs at hy
    · rw [Set.mem_singleton_iff.1 hy]; simp
    · exact hy.1 ()
  have hs : ∀ t i j, ∀ w ∈ Set.univ.pi fun i => U i j,
      SupermodularOn (fun y => h t i j (Function.update w i y)) (U i j) := by
    intro t i j w _ p _ q _
    rcases le_total (p ()) (q ()) with hpq | hpq
    · have : p ≤ q := fun _ => hpq
      rw [sup_eq_right.2 this, inf_eq_left.2 this]; linarith
    · have : q ≤ p := fun _ => hpq
      rw [sup_eq_left.2 this, inf_eq_right.2 this]
  have hd : ∀ t i j, IncreasingDiffPairs (fun i => U i j) (h t i j) i := by
    intro t i j k hk w _ a b s u hab hsu _ _ _ _
    by_cases hj : j = 0
    · simp [h, hj, hk.symm]
    · have h1 := mul_nonneg t.2 (mul_nonneg (sub_nonneg.2 (hab ())) (sub_nonneg.2 (hsu ())))
      fin_cases i <;> fin_cases k <;> simp [h, hj] at hk ⊢ <;> nlinarith
  have hg : ∀ i, SubmodularOn (g i) (oligopolyStrategies U i) := by
    intro i p _ q _
    simp only [g, Pi.sup_apply, Pi.inf_apply]
    rcases le_total (p 0 ()) (q 0 ()) with h1 | h1 <;>
      rcases le_total (p 1 ()) (q 1 ()) with h2 | h2 <;>
      simp only [sup_eq_left.2 h1, sup_eq_left.2 h2, sup_eq_right.2 h1, sup_eq_right.2 h2,
        inf_eq_left.2 h1, inf_eq_left.2 h2, inf_eq_right.2 h1, inf_eq_right.2 h2] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  have hu : ∀ t i j, ∀ w ∈ Set.univ.pi fun i => U i j,
      UpperSemicontinuousOn (fun y => h t i j (Function.update w i y)) (U i j) := by
    intro t i j w _
    have h1 : Continuous fun y : Unit → ℝ => Function.update w i y :=
      continuous_const.update i continuous_id
    have h2 : Continuous (h t i j) := by
      by_cases hj : j = 0
      · simp only [h, hj, ↓reduceIte]; fun_prop
      · simp only [h, hj, ↓reduceIte]; fun_prop
    exact (h2.comp h1).continuousOn.upperSemicontinuousOn
  have hl : ∀ i, LowerSemicontinuousOn (g i) (oligopolyStrategies U i) := fun i =>
    (by simp only [g]; fun_prop : Continuous (g i)).continuousOn.lowerSemicontinuousOn
  refine ⟨fun t => claim_4_4_3_supermodular hU (hs t) (hd t) hg,
    claim_4_4_3_parametric hU hne hc hs hd (fun _ => hg) hu (fun _ => hl) ?_ ?_⟩
  · intro i j w hw a b s u hab hsu ha _ _ _
    by_cases hj : j = 0
    · simp [h, hj]
    · have hsu' : s.1 ≤ u.1 := hsu
      have hw0 : ∀ k, 0 ≤ w k () := fun k => h0 k j _ (hw k trivial)
      have h1 := mul_nonneg (sub_nonneg.2 hsu') (sub_nonneg.2 (hab ()))
      fin_cases i <;> simp [h, hj]
      · nlinarith [mul_nonneg h1 (hw0 1)]
      · nlinarith [mul_nonneg h1 (hw0 0)]
  · intro i a b s u _ _ _ _ _ _
    simp

end Topkis.SupermodularGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The arms race game

Topkis, *Supermodularity and Complementarity*, Section 4.4.4 (pp. 200-201).

Country `i` chooses an arms level `xᵢ` in `Tᵢ ⊆ ℝ`, and `S = ×ᵢ Tᵢ`. The payoff functions are
arbitrary functions `fᵢ` such that `fᵢ(yᵢ, x₋ᵢ)` has increasing differences in `(yᵢ, x₋ᵢ)`. The game
is `Game.box T f`.

The book calls the least equilibrium point desirable but states no comparison of payoffs. It is
proved here that each country prefers the least equilibrium point if its payoff decreases with the
arms of the other countries (`claim_4_4_4_least_preferred`).
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

variable {ι : Type*} [DecidableEq ι]

/-- **Arms race game** (Topkis, p. 200): if `fᵢ(yᵢ, x₋ᵢ)` has increasing differences in
`(yᵢ, x₋ᵢ)`, then the game is supermodular. The sets `Tᵢ` are arbitrary subsets of `ℝ`. -/
theorem claim_4_4_4_supermodular {T : ι → Set ℝ} {f : ι → (ι → ℝ) → ℝ}
    (hd : ∀ i, IncreasingDiffOthers T (f i) i) : (Game.box T f).IsSupermodular :=
  box_supermodular (fun i => example_2_2_5_a (T i)) (fun _ _ _ => (example_2_6_2_a _ _).1) hd

/-- The arms race game has an equilibrium point, and a greatest and a least one, if the sets `Tᵢ`
are nonempty and compact and `fᵢ(yᵢ, x₋ᵢ)` is upper semicontinuous in `yᵢ` (Topkis, p. 200). -/
theorem claim_4_4_4_equilibria [Finite ι] {T : ι → Set ℝ} {f : ι → (ι → ℝ) → ℝ}
    (hd : ∀ i, IncreasingDiffOthers T (f i) i) (hne : ∀ i, (T i).Nonempty)
    (hc : ∀ i, IsCompact (T i)) (husc : ∀ i, ∀ x ∈ Set.univ.pi T,
      UpperSemicontinuousOn (fun y => f i (Function.update x i y)) (T i)) :
    (Game.box T f).HasExtremeEquilibria :=
  box_equilibria (claim_4_4_4_supermodular hd) hne hc husc

/-- If the payoff of each country decreases with the arms of the other countries, then each country
prefers the least equilibrium point to every other equilibrium point. -/
theorem claim_4_4_4_least_preferred {T : ι → Set ℝ} {f : ι → (ι → ℝ) → ℝ}
    (hf : ∀ i, ∀ x ∈ Set.univ.pi T, ∀ z ∈ Set.univ.pi T, x i = z i → x ≤ z → f i z ≤ f i x)
    {l e : ι → ℝ} (hl : IsLeast {x | (Game.box T f).IsEquilibrium x} l)
    (he : (Game.box T f).IsEquilibrium e) (i : ι) : f i e ≤ f i l :=
  (equilibrium_preferred hl.1 he (hl.2 he)).1 hf i

/-- Conditions for the arms levels in the greatest (least) equilibrium point to increase as
countries enter the arms race (Topkis, p. 200): a country that has not entered has its least arms
level. -/
theorem claim_4_4_4_entry [Finite ι] {T : ι → Set ℝ} {f : ι → (ι → ℝ) → ℝ}
    (hd : ∀ i, IncreasingDiffOthers T (f i) i) (hne : ∀ i, (T i).Nonempty)
    (hc : ∀ i, IsCompact (T i)) (husc : ∀ i, ∀ x ∈ Set.univ.pi T,
      UpperSemicontinuousOn (fun y => f i (Function.update x i y)) (T i)) :
    (Game.box T f).EntryMonotone :=
  box_entry (claim_4_4_4_supermodular hd) hne hc husc

/-- **Arms race game with a parameter** (Topkis, p. 201): if also `fᵢᵗ(yᵢ, x₋ᵢ)` has increasing
differences in `(yᵢ, t)`, then the greatest (least) equilibrium point increases with `t`. -/
theorem claim_4_4_4_parametric [Finite ι] {τ : Type*} [PartialOrder τ] {T : ι → Set ℝ}
    {f : τ → ι → (ι → ℝ) → ℝ} (hd : ∀ t i, IncreasingDiffOthers T (f t i) i)
    (hne : ∀ i, (T i).Nonempty) (hc : ∀ i, IsCompact (T i))
    (husc : ∀ t i, ∀ x ∈ Set.univ.pi T,
      UpperSemicontinuousOn (fun y => f t i (Function.update x i y)) (T i))
    (hdt : ∀ i, ∀ x ∈ Set.univ.pi T, IncreasingDiffOn
      (fun y t => f t i (Function.update x i y)) (T i ×ˢ Set.univ)) :
    EquilibriaMonotone fun t => Game.box T (f t) :=
  box_parametric (fun t => claim_4_4_4_supermodular (hd t)) hne hc husc hdt

/-! ### The model of Milgrom and Roberts -/

/-- For a concave function `g` on the line, `g(y - x)` has increasing differences in `(y, x)`
(Lemma 2.6.2(b)). -/
theorem concave_sub_increasingDiff {g : ℝ → ℝ} (hg : ConcaveOn ℝ Set.univ g) {a b x z : ℝ}
    (hab : a ≤ b) (hxz : x ≤ z) : g (b - x) - g (a - x) ≤ g (b - z) - g (a - z) := by
  have := convexOn_increment hg.neg (p := a - z) (q := a - x) (d := b - a) trivial trivial
    (by linarith) (by linarith)
  simp only [Pi.neg_apply, show a - z + (b - a) = b - z by ring,
    show a - x + (b - a) = b - x by ring] at this
  linarith

/-- The payoff functions of the model of Milgrom and Roberts with two countries (Topkis, p. 200):
`fᵢ(x) = gᵢ(xᵢ - x₋ᵢ) - cᵢ(xᵢ)`. For `i` in `Fin 2` the other country is `1 - i`. -/
def armsPayoff (g c : Fin 2 → ℝ → ℝ) (i : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  g i (x i - x (1 - i)) - c i (x i)

/-- The payoff after a change of the own arms level. -/
theorem armsPayoff_update (g c : Fin 2 → ℝ → ℝ) (i : Fin 2) (x : Fin 2 → ℝ) (y : ℝ) :
    armsPayoff g c i (Function.update x i y) = g i (y - x (1 - i)) - c i y := by
  have h : (1 - i : Fin 2) ≠ i := by fin_cases i <;> decide
  simp [armsPayoff, h]

/-- The model of Milgrom and Roberts is a special case of the arms race game (Topkis, p. 200): if
each `gᵢ` is concave, then the payoffs have increasing differences, and the game is supermodular.
The cost functions are arbitrary. -/
theorem claim_4_4_4_milgrom_roberts (T : Fin 2 → Set ℝ) {g : Fin 2 → ℝ → ℝ} (c : Fin 2 → ℝ → ℝ)
    (hg : ∀ i, ConcaveOn ℝ Set.univ (g i)) :
    (∀ i, IncreasingDiffOthers T (armsPayoff g c i) i) ∧
      (Game.box T (armsPayoff g c)).IsSupermodular := by
  have hd : ∀ i, IncreasingDiffOthers T (armsPayoff g c i) i := by
    intro i a _ b _ hab x _ z _ hxz
    have h : (1 - i : Fin 2) ≠ i := by fin_cases i <;> decide
    simp only [armsPayoff_update]
    have := concave_sub_increasingDiff (hg i) hab (hxz _ h)
    linarith
  exact ⟨hd, claim_4_4_4_supermodular hd⟩

/-- An instance with more than one equilibrium point: arms levels in `[0, 1]`, `g(z) = -z²` and no
cost. The equilibrium points are the pairs of equal arms levels; the least one is `(0, 0)` and the
greatest one is `(1, 1)`. -/
theorem claim_4_4_4_instance :
    let G := Game.box (fun _ : Fin 2 => Set.Icc (0 : ℝ) 1)
      (armsPayoff (fun _ z => -z ^ 2) fun _ _ => 0)
    G.IsSupermodular ∧ {x | G.IsEquilibrium x} = {x | x 0 = x 1 ∧ x 0 ∈ Set.Icc (0 : ℝ) 1} ∧
      IsLeast {x | G.IsEquilibrium x} (fun _ => 0) ∧
      IsGreatest {x | G.IsEquilibrium x} fun _ => 1 := by
  intro G
  have hg : ConcaveOn ℝ Set.univ fun z : ℝ => -z ^ 2 :=
    (even_two.convexOn_pow (𝕜 := ℝ)).neg
  have hu : ∀ i x y, G.f i (Function.update x i y) = -(y - x (1 - i)) ^ 2 := fun i x y => by
    simpa using armsPayoff_update (fun _ z => -z ^ 2) (fun _ _ => 0) i x y
  have hs : ∀ i x, G.f i x = -(x i - x (1 - i)) ^ 2 := fun i x => by simp [G, armsPayoff]
  have hE : {x | G.IsEquilibrium x} = {x | x 0 = x 1 ∧ x 0 ∈ Set.Icc (0 : ℝ) 1} := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      have h1 := h 0 (x 1) (box_update hx (hx 1 trivial))
      rw [hu, hs] at h1
      simp only [sub_zero, sub_self] at h1
      refine ⟨?_, hx 0 trivial⟩
      have h2 : (x 0 - x 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x 0 - x 1)]
      linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h2]
    · rintro ⟨h1, h2⟩
      refine ⟨fun i _ => ?_, fun i y _ => ?_⟩
      · fin_cases i
        · exact h2
        · exact h1 ▸ h2
      · have h3 : x i - x (1 - i) = 0 := by fin_cases i <;> simp [h1]
        rw [hu, hs, h3]
        nlinarith [sq_nonneg (y - x (1 - i))]
  refine ⟨(claim_4_4_4_milgrom_roberts _ _ fun _ => hg).2, hE, ?_, ?_⟩
  · rw [hE]
    refine ⟨⟨rfl, by simp⟩, fun x hx i => ?_⟩
    fin_cases i
    · exact hx.2.1
    · exact hx.1 ▸ hx.2.1
  · rw [hE]
    refine ⟨⟨rfl, by simp⟩, fun x hx i => ?_⟩
    fin_cases i
    · exact hx.2.2
    · exact hx.1 ▸ hx.2.2

end Topkis.SupermodularGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The trading partner search game

Topkis, *Supermodularity and Complementarity*, Section 4.4.5 (pp. 201-202).

Firm `i` chooses a level of search `xᵢ` in `Tᵢ ⊆ ℝ`, has the expected return `gᵢ(x)` and the cost
`cᵢ(xᵢ)`. The payoff is `gᵢ(x) - cᵢ(xᵢ)` and `S = ×ᵢ Tᵢ`.

The symmetric model of Milgrom and Roberts, `α xᵢ ∑_{k ≠ i} x_k - c(xᵢ)`, needs `α ≥ 0`, which the
book leaves implicit (`claim_4_4_5_negative_alpha`).
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
/-- The payoff functions of the trading partner search game (Topkis, p. 201):
`fᵢ(x) = gᵢ(x) - cᵢ(xᵢ)`. -/
def searchPayoff (g : ι → (ι → ℝ) → ℝ) (c : ι → ℝ → ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  g i x - c i (x i)

/-- **Trading partner search game** (Topkis, p. 201): if each `gᵢ(x)` has increasing differences in
`(xᵢ, x₋ᵢ)`, then the game is supermodular. -/
theorem claim_4_4_5_supermodular {T : ι → Set ℝ} {g : ι → (ι → ℝ) → ℝ} {c : ι → ℝ → ℝ}
    (hd : ∀ i, IncreasingDiffOthers T (g i) i) :
    (Game.box T (searchPayoff g c)).IsSupermodular := by
  refine box_supermodular (fun i => example_2_2_5_a (T i))
    (fun _ _ _ => (example_2_6_2_a _ _).1) fun i a ha b hb hab x hx z hz hxz => ?_
  have := hd i a ha b hb hab x hx z hz hxz
  simp only [searchPayoff, Function.update_self]
  linarith

/-- The payoffs are upper semicontinuous in the own level of search. -/
theorem searchPayoff_usc {T : ι → Set ℝ} {g : ι → (ι → ℝ) → ℝ} {c : ι → ℝ → ℝ}
    (hg : ∀ i, ∀ x ∈ Set.univ.pi T,
      UpperSemicontinuousOn (fun y => g i (Function.update x i y)) (T i))
    (hc : ∀ i, LowerSemicontinuousOn (c i) (T i)) : ∀ i, ∀ x ∈ Set.univ.pi T,
      UpperSemicontinuousOn (fun y => searchPayoff g c i (Function.update x i y)) (T i) := by
  intro i x hx
  simpa [searchPayoff, sub_eq_add_neg] using (hg i x hx).add (usc_neg (hc i))

/-- Conditions for the level of search of each firm in the greatest (least) equilibrium point to
increase as firms enter the economy (Topkis, p. 201): a firm that has not entered has its least
level of search. The equilibrium points for all sets of firms exist. -/
theorem claim_4_4_5_entry [Finite ι] {T : ι → Set ℝ} {g : ι → (ι → ℝ) → ℝ} {c : ι → ℝ → ℝ}
    (hd : ∀ i, IncreasingDiffOthers T (g i) i) (hne : ∀ i, (T i).Nonempty)
    (hT : ∀ i, IsCompact (T i)) (hg : ∀ i, ∀ x ∈ Set.univ.pi T,
      UpperSemicontinuousOn (fun y => g i (Function.update x i y)) (T i))
    (hc : ∀ i, LowerSemicontinuousOn (c i) (T i)) :
    (Game.box T (searchPayoff g c)).EntryMonotone :=
  box_entry (claim_4_4_5_supermodular hd) hne hT (searchPayoff_usc hg hc)

/-- The parameterized payoffs have increasing differences in `(xᵢ, t)` (Topkis, p. 202). -/
theorem claim_4_4_5_increasing_differences {τ : Type*} [Preorder τ] {T : ι → Set ℝ}
    {g : τ → ι → (ι → ℝ) → ℝ} {c : τ → ι → ℝ → ℝ}
    (hgt : ∀ i, ∀ x ∈ Set.univ.pi T, IncreasingDiffOn
      (fun y t => g t i (Function.update x i y)) (T i ×ˢ Set.univ))
    (hct : ∀ i, DecreasingDiffOn (fun y t => c t i y) (T i ×ˢ Set.univ)) :
    ∀ i, ∀ x ∈ Set.univ.pi T, IncreasingDiffOn
      (fun y t => searchPayoff (g t) (c t) i (Function.update x i y)) (T i ×ˢ Set.univ) := by
  intro i x hx a b s t hab hst h1 h2 h3 h4
  have k1 := hgt i x hx hab hst h1 h2 h3 h4
  have k2 := hct i hab hst h1 h2 h3 h4
  simp only [searchPayoff, Function.update_self] at k1 k2 ⊢
  linarith

/-- **Trading partner search game with a parameter** (Topkis, pp. 201-202): the greatest (least)
equilibrium point for each `t` exists and increases with `t`. -/
theorem claim_4_4_5_parametric [Finite ι] {τ : Type*} [PartialOrder τ] {T : ι → Set ℝ}
    {g : τ → ι → (ι → ℝ) → ℝ} {c : τ → ι → ℝ → ℝ}
    (hd : ∀ t i, IncreasingDiffOthers T (g t i) i) (hne : ∀ i, (T i).Nonempty)
    (hT : ∀ i, IsCompact (T i)) (hc : ∀ t i, LowerSemicontinuousOn (c t i) (T i))
    (hg : ∀ t i, ∀ x ∈ Set.univ.pi T,
      UpperSemicontinuousOn (fun y => g t i (Function.update x i y)) (T i))
    (hct : ∀ i, DecreasingDiffOn (fun y t => c t i y) (T i ×ˢ Set.univ))
    (hgt : ∀ i, ∀ x ∈ Set.univ.pi T, IncreasingDiffOn
      (fun y t => g t i (Function.update x i y)) (T i ×ˢ Set.univ)) :
    EquilibriaMonotone fun t => Game.box T (searchPayoff (g t) (c t)) :=
  box_parametric (fun t => claim_4_4_5_supermodular (hd t)) hne hT
    (fun t => searchPayoff_usc (hg t) (hc t)) (claim_4_4_5_increasing_differences hgt hct)

/-! ### The model of Milgrom and Roberts -/

/-- The return `α xᵢ ∑_{k ≠ i} x_k` in the symmetric model of Milgrom and Roberts
(Topkis, p. 201). -/
def searchReturn [Fintype ι] (α : ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  α * x i * ∑ k ∈ Finset.univ.erase i, x k

/-- The return after a change of the own level of search. -/
theorem searchReturn_update [Fintype ι] (α : ℝ) (i : ι) (x : ι → ℝ) (y : ℝ) :
    searchReturn α i (Function.update x i y) =
      α * y * ∑ k ∈ Finset.univ.erase i, x k := by
  rw [searchReturn, Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun k hk => Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _

/-- The model of Milgrom and Roberts is a special case of the search game (Topkis, p. 201): for
`α ≥ 0` the return has increasing differences in `(xᵢ, x₋ᵢ)`, so the game is supermodular. -/
theorem claim_4_4_5_milgrom_roberts [Fintype ι] (T : ι → Set ℝ) {α : ℝ} (hα : 0 ≤ α)
    (c : ℝ → ℝ) : (∀ i, IncreasingDiffOthers T (searchReturn α i) i) ∧
      (Game.box T (searchPayoff (searchReturn α) fun _ => c)).IsSupermodular := by
  have hd : ∀ i, IncreasingDiffOthers T (searchReturn α i) i := by
    intro i a _ b _ hab x _ z _ hxz
    simp only [searchReturn_update]
    have h1 : ∑ k ∈ Finset.univ.erase i, x k ≤ ∑ k ∈ Finset.univ.erase i, z k :=
      Finset.sum_le_sum fun k hk => hxz k (Finset.ne_of_mem_erase hk)
    nlinarith [mul_nonneg (mul_nonneg hα (sub_nonneg.2 hab)) (sub_nonneg.2 h1)]
  exact ⟨hd, claim_4_4_5_supermodular hd⟩

/-- The condition `α ≥ 0`, which the book does not state, is needed: for `α = -1` and two firms with
levels of search `0` and `1` the game is not supermodular. -/
theorem claim_4_4_5_negative_alpha : ¬ (Game.box (fun _ : Fin 2 => ({0, 1} : Set ℝ))
    (searchPayoff (searchReturn (-1)) fun _ _ => 0)).IsSupermodular := by
  intro h
  have h0 : (fun _ => 0 : Fin 2 → ℝ) ∈ Set.univ.pi fun _ => ({0, 1} : Set ℝ) := fun _ _ => by simp
  have h1 : (fun _ => 1 : Fin 2 → ℝ) ∈ Set.univ.pi fun _ => ({0, 1} : Set ℝ) := fun _ _ => by simp
  have := h.increasingDiff 0 0 ⟨_, h0, rfl⟩ 1 ⟨_, h1, rfl⟩ zero_le_one _ (Game.mem_others h0 0)
    _ (Game.mem_others h1 0) fun _ _ => zero_le_one
  simp only [searchPayoff, searchReturn_update, Finset.sum_const] at this
  norm_num at this

/-- An instance of the search game: levels of search in `[0, 1]`, `α = 1` and the cost `y²`. All
hypotheses hold, so there are extreme equilibrium points, and entry of firms raises them. -/
theorem claim_4_4_5_instance [Fintype ι] :
    let G := Game.box (fun _ : ι => Set.Icc (0 : ℝ) 1)
      (searchPayoff (searchReturn 1) fun _ y => y ^ 2)
    G.IsSupermodular ∧ G.HasExtremeEquilibria ∧ G.EntryMonotone := by
  intro G
  have h := claim_4_4_5_milgrom_roberts (fun _ : ι => Set.Icc (0 : ℝ) 1) zero_le_one fun y => y ^ 2
  have hne : ∀ _ : ι, (Set.Icc (0 : ℝ) 1).Nonempty := fun _ => ⟨0, by simp⟩
  have hu : ∀ i : ι, ∀ x ∈ Set.univ.pi fun _ : ι => Set.Icc (0 : ℝ) 1, UpperSemicontinuousOn
      (fun y => searchReturn 1 i (Function.update x i y)) (Set.Icc (0 : ℝ) 1) := by
    intro i x _
    simp only [searchReturn_update]
    exact (by fun_prop : Continuous _).continuousOn.upperSemicontinuousOn
  have hl : ∀ _ : ι, LowerSemicontinuousOn (fun y : ℝ => y ^ 2) (Set.Icc 0 1) := fun _ =>
    (continuous_pow 2).continuousOn.lowerSemicontinuousOn
  exact ⟨h.2, box_equilibria h.2 hne (fun _ => isCompact_Icc) (searchPayoff_usc hu hl),
    claim_4_4_5_entry h.1 hne (fun _ => isCompact_Icc) hu hl⟩

end Topkis.SupermodularGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The optimal consumption game with multiple products

Topkis, *Supermodularity and Complementarity*, Section 4.4.6 (pp. 202-203).

Consumer `i` chooses a vector `xⁱ` in `Tᵢ ⊆ {0, 1}^J`, where `J` is the set of products, and `x i j`
is `xⁱⱼ`. A consumer of product `j` consumes the amount `a i j > 0` and pays `c i j z`, where `z` is
the total consumption of product `j`. The return is `r i xⁱ`.

* `consumptionCost c y z` is `bᵢⱼ(y, z)`, `consumptionPayoff` is the payoff.
* `claim_4_4_6_supermodular`, `claim_4_4_6_equilibria`, `claim_4_4_6_entry`: the game.
* `claim_4_4_6_average_cost`, `claim_4_4_6_allocated`: costs of production with increasing returns
  to scale that are allocated in proportion to use.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

variable {ι J : Type*} [DecidableEq ι] [Fintype ι]

/-- The cost `bᵢⱼ(y, z)` (Topkis, p. 202): `c z` if the product is consumed, `y = 1`, and `0` if
not. -/
noncomputable def consumptionCost (c : ℝ → ℝ) (y z : ℝ) : ℝ := if y = 1 then c z else 0

omit [DecidableEq ι] in
/-- The payoff functions of the optimal consumption game (Topkis, p. 202):
`rᵢ(xⁱ) - ∑ⱼ bᵢⱼ(xⁱⱼ, ∑ₖ aₖⱼ xᵏⱼ)`. -/
noncomputable def consumptionPayoff [Fintype J] (r : ι → (J → ℝ) → ℝ) (a : ι → J → ℝ)
    (c : ι → J → ℝ → ℝ) (i : ι) (x : ι → J → ℝ) : ℝ :=
  r i (x i) - ∑ j, consumptionCost (c i j) (x i j) (∑ k, a k j * x k j)

/-- The consumption of product `j` by the consumers except `i`. -/
def consumptionOthers (a : ι → J → ℝ) (i : ι) (j : J) (x : ι → J → ℝ) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, a k j * x k j

/-- The total consumption after a change of the strategy of consumer `i`. -/
theorem consumption_total_update (a : ι → J → ℝ) (i : ι) (j : J) (x : ι → J → ℝ) (y : J → ℝ) :
    ∑ k, a k j * Function.update x i y k j = a i j * y j + consumptionOthers a i j x := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, consumptionOthers]
  congr 1
  exact Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- The payoff after a change of the strategy of consumer `i`. -/
theorem consumptionPayoff_update [Fintype J] (r : ι → (J → ℝ) → ℝ) (a : ι → J → ℝ)
    (c : ι → J → ℝ → ℝ) (i : ι) (x : ι → J → ℝ) (y : J → ℝ) :
    consumptionPayoff r a c i (Function.update x i y) = r i y -
      ∑ j, consumptionCost (c i j) (y j) (a i j * y j + consumptionOthers a i j x) := by
  simp only [consumptionPayoff, Function.update_self, consumption_total_update]

/-- The consumption by the others is nonnegative and increases with their strategies. -/
theorem consumptionOthers_le {a : ι → J → ℝ} (ha : ∀ i j, 0 < a i j) {i : ι} {x z : ι → J → ℝ}
    (hx : ∀ k j, 0 ≤ x k j) (hxz : ∀ k, k ≠ i → x k ≤ z k) (j : J) :
    0 ≤ consumptionOthers a i j x ∧ consumptionOthers a i j x ≤ consumptionOthers a i j z :=
  ⟨Finset.sum_nonneg fun k _ => mul_nonneg (ha k j).le (hx k j),
    Finset.sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_left (hxz k (Finset.ne_of_mem_erase hk) j) (ha k j).le⟩

/-- The cost for one product: the increase of the cost from the choice of the product is smaller if
the others consume more. -/
theorem consumptionCost_step {c : ℝ → ℝ} {α : ℝ} (hc : AntitoneOn c (Set.Ici α)) {p q u v : ℝ}
    (hp : p = 0 ∨ p = 1) (hq : q = 0 ∨ q = 1) (hpq : p ≤ q) (hu : 0 ≤ u) (huv : u ≤ v) :
    consumptionCost c q (α * q + v) - consumptionCost c p (α * p + v) ≤
      consumptionCost c q (α * q + u) - consumptionCost c p (α * p + u) := by
  have key : c (α + v) ≤ c (α + u) := hc (Set.mem_Ici.2 (by linarith))
    (Set.mem_Ici.2 (by linarith)) (by linarith)
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · simp [consumptionCost]
  · simpa [consumptionCost] using key
  · norm_num at hpq
  · simp

/-- If `cᵢⱼ` is decreasing on `[aᵢⱼ, ∞)`, then the cost of consumer `i` for product `j` has
decreasing differences in `(xⁱⱼ, xᵏⱼ)` on `{0, 1} × {0, 1}` for each other consumer `k`
(Topkis, p. 202). -/
theorem claim_4_4_6_cost_differences {a : ι → J → ℝ} (ha : ∀ i j, 0 < a i j) {c : ℝ → ℝ} {i k : ι}
    (hki : k ≠ i) {j : J} (hc : AntitoneOn c (Set.Ici (a i j))) {w : ι → ℝ}
    (hw : ∀ l, w l = 0 ∨ w l = 1) :
    DecreasingDiffOn (fun p q => consumptionCost c p
      (∑ l, a l j * Function.update (Function.update w i p) k q l))
      (({0, 1} : Set ℝ) ×ˢ {0, 1}) := by
  intro p q s t hpq hst h1 h2 h3 h4
  have key : ∀ p s : ℝ, ∑ l, a l j * Function.update (Function.update w i p) k s l =
      a i j * p + ∑ l ∈ Finset.univ.erase i, a l j * Function.update w k s l := by
    intro p s
    rw [Function.update_comm hki.symm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun l hl => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  have hs : s = 0 ∨ s = 1 := h1.2
  have hn : ∀ l, 0 ≤ Function.update w k s l := fun l => by
    by_cases hl : l = k
    · subst hl; rcases hs with h | h <;> simp [h]
    · rcases hw l with h | h <;> simp [hl, h]
  have hu : 0 ≤ ∑ l ∈ Finset.univ.erase i, a l j * Function.update w k s l :=
    Finset.sum_nonneg fun l _ => mul_nonneg (ha l j).le (hn l)
  have huv : ∑ l ∈ Finset.univ.erase i, a l j * Function.update w k s l ≤
      ∑ l ∈ Finset.univ.erase i, a l j * Function.update w k t l :=
    Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
      (update_le_update_iff.2 ⟨hst, fun _ _ => le_rfl⟩ l) (ha l j).le
  have := consumptionCost_step hc h1.1 h2.1 hpq hu huv
  simp only [key]
  linarith

variable [Fintype J]

/-- **Optimal consumption game** (Topkis, p. 202): if each `Tᵢ` is a sublattice, each `cᵢⱼ` is
decreasing on `[aᵢⱼ, ∞)`, and each `rᵢ` is supermodular on `Tᵢ`, then the game is supermodular. -/
theorem claim_4_4_6_supermodular {T : ι → Set (J → ℝ)} {r : ι → (J → ℝ) → ℝ} {a : ι → J → ℝ}
    {c : ι → J → ℝ → ℝ} (hT01 : ∀ i, ∀ y ∈ T i, ∀ j, y j = 0 ∨ y j = 1)
    (hT : ∀ i, IsSublattice (T i)) (ha : ∀ i j, 0 < a i j)
    (hc : ∀ i j, AntitoneOn (c i j) (Set.Ici (a i j))) (hr : ∀ i, SupermodularOn (r i) (T i)) :
    (Game.box T (consumptionPayoff r a c)).IsSupermodular := by
  refine box_supermodular hT (fun i x _ => ?_) fun i p hp q hq hpq x hx z hz hxz => ?_
  · have h1 := (valuationOn_sum_apply (fun j v => consumptionCost (c i j) v
      (a i j * v + consumptionOthers a i j x)) (T i)).2
    have h2 := lemma_2_6_1_b (hr i) h1
    simpa only [consumptionPayoff_update, sub_eq_add_neg] using h2
  · simp only [consumptionPayoff_update]
    have hx0 : ∀ k j, 0 ≤ x k j := fun k j => by
      rcases hT01 k _ (hx k trivial) j with h | h <;> simp [h]
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      consumptionCost_step (hc i j) (hT01 i p hp j) (hT01 i q hq j) (hpq j)
        (consumptionOthers_le ha hx0 hxz j).1 (consumptionOthers_le ha hx0 hxz j).2
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at this
    linarith

/-- The set of feasible joint strategies is finite. -/
theorem consumption_finite {ι J : Type*} [Finite ι] [Finite J] {T : ι → Set (J → ℝ)}
    (hT01 : ∀ i, ∀ y ∈ T i, ∀ j, y j = 0 ∨ y j = 1) : (Set.univ.pi T).Finite := by
  refine Set.Finite.pi fun i => Set.Finite.subset
    (Set.Finite.pi fun _ : J => (Set.finite_singleton (1 : ℝ)).insert 0) fun y hy j _ => ?_
  exact hT01 i y hy j

/-- The optimal consumption game has a greatest and a least equilibrium point if the sets `Tᵢ` are
nonempty (Topkis, p. 202 with Theorem 4.2.1). -/
theorem claim_4_4_6_equilibria {T : ι → Set (J → ℝ)} {r : ι → (J → ℝ) → ℝ} {a : ι → J → ℝ}
    {c : ι → J → ℝ → ℝ} (hT01 : ∀ i, ∀ y ∈ T i, ∀ j, y j = 0 ∨ y j = 1)
    (hT : ∀ i, IsSublattice (T i)) (hne : ∀ i, (T i).Nonempty) (ha : ∀ i j, 0 < a i j)
    (hc : ∀ i j, AntitoneOn (c i j) (Set.Ici (a i j))) (hr : ∀ i, SupermodularOn (r i) (T i)) :
    (Game.box T (consumptionPayoff r a c)).HasExtremeEquilibria :=
  (theorem_4_2_1_finite (claim_4_4_6_supermodular hT01 hT ha hc hr)
    (Set.univ_pi_nonempty_iff.2 hne) (consumption_finite hT01)).2.2

/-- Conditions for the consumption of each consumer of each product in the greatest (least)
equilibrium point to increase as consumers enter the market (Topkis, p. 203): a consumer who has not
entered has the least element of `Tᵢ`, for example no consumption. -/
theorem claim_4_4_6_entry {T : ι → Set (J → ℝ)} {r : ι → (J → ℝ) → ℝ} {a : ι → J → ℝ}
    {c : ι → J → ℝ → ℝ} (hT01 : ∀ i, ∀ y ∈ T i, ∀ j, y j = 0 ∨ y j = 1)
    (hT : ∀ i, IsSublattice (T i)) (hne : ∀ i, (T i).Nonempty) (ha : ∀ i j, 0 < a i j)
    (hc : ∀ i j, AntitoneOn (c i j) (Set.Ici (a i j))) (hr : ∀ i, SupermodularOn (r i) (T i)) :
    (Game.box T (consumptionPayoff r a c)).EntryMonotone :=
  entry_finite (claim_4_4_6_supermodular hT01 hT ha hc hr)
    (Set.univ_pi_nonempty_iff.2 hne) (consumption_finite hT01)

/-! ### The sets of strategies -/

omit [Fintype J] in
/-- The set `{0, 1}^J` is a sublattice, and so is the set of its elements that satisfy constraints
`xⱼ ≤ xₖ` for the pairs `(j, k)` in a set `R` (Topkis, p. 202, with Example 2.2.7(c)). -/
theorem claim_4_4_6_strategies (R : Set (J × J)) :
    IsSublattice {y : J → ℝ | ∀ j, y j = 0 ∨ y j = 1} ∧
    IsSublattice {y : J → ℝ | (∀ j, y j = 0 ∨ y j = 1) ∧ ∀ p ∈ R, y p.1 - y p.2 ≤ 0} ∧
    ∀ y : J → ℝ, (∀ j, y j = 0 ∨ y j = 1) → ∀ j k, y j - y k ≤ 0 ↔ (y j = 1 → y k = 1) := by
  have h1 : IsSublattice {y : J → ℝ | ∀ j, y j = 0 ∨ y j = 1} := by
    refine ⟨fun p hp q hq j => ?_, fun p hp q hq j => ?_⟩
    · rcases hp j with h | h <;> rcases hq j with k | k <;> simp [h, k]
    · rcases hp j with h | h <;> rcases hq j with k | k <;> simp [h, k]
  refine ⟨h1, ⟨fun p hp q hq => ⟨h1.supClosed hp.1 hq.1, fun e he => ?_⟩,
    fun p hp q hq => ⟨h1.infClosed hp.1 hq.1, fun e he => ?_⟩⟩, fun y hy j k => ?_⟩
  · exact sub_nonpos.2 (sup_le_sup (sub_nonpos.1 (hp.2 e he)) (sub_nonpos.1 (hq.2 e he)))
  · exact sub_nonpos.2 (inf_le_inf (sub_nonpos.1 (hp.2 e he)) (sub_nonpos.1 (hq.2 e he)))
  · rcases hy j with h | h <;> rcases hy k with h' | h' <;> norm_num [h, h']

/-! ### Allocation of the costs of production -/

/-- If `d(0) = 0` and `d` is concave on `[0, ∞)`, then the average cost `d(z) / z` is decreasing on
`(0, ∞)`, and the share `(a / z) d(z)` is decreasing on `[a, ∞)` for `a > 0` (Topkis, p. 203). -/
theorem claim_4_4_6_average_cost {d : ℝ → ℝ} (h0 : d 0 = 0) (hd : ConcaveOn ℝ (Set.Ici 0) d) :
    AntitoneOn (fun z => d z / z) (Set.Ioi 0) ∧
      ∀ a, 0 < a → AntitoneOn (fun z => a / z * d z) (Set.Ici a) := by
  have h1 : AntitoneOn (fun z => d z / z) (Set.Ioi 0) := by
    intro u hu v hv huv
    have hu' : (0 : ℝ) < u := hu
    have hv' : (0 : ℝ) < v := hv
    have h := hd.2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hv'.le)
      (sub_nonneg.2 ((div_le_one hv').2 huv)) (div_nonneg hu'.le hv'.le) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, h0, div_mul_cancel₀ u hv'.ne'] at h
    rw [div_le_div_iff₀ hv' hu']
    have h2 := mul_le_mul_of_nonneg_left h hv'.le
    rw [show v * (u / v * d v) = u * d v by field_simp] at h2
    linarith
  refine ⟨h1, fun a ha u hu v hv huv => ?_⟩
  have hu' : 0 < u := ha.trans_le hu
  have := mul_le_mul_of_nonneg_left (h1 hu' (hu'.trans_le huv) huv) ha.le
  simp only at this ⊢
  calc a / v * d v = a * (d v / v) := by ring
    _ ≤ a * (d u / u) := this
    _ = a / u * d u := by ring

omit [DecidableEq ι] [Fintype J] in
/-- The shares of the consumers add up to the cost of production of product `j`: if the total
consumption `z` is positive, then the sum of the costs of all consumers for product `j` is
`d z` (Topkis, pp. 202-203). -/
theorem claim_4_4_6_allocation (a : ι → J → ℝ) (d : ℝ → ℝ) (j : J) {x : ι → J → ℝ}
    (hx : ∀ i, x i j = 0 ∨ x i j = 1) (hz : 0 < ∑ k, a k j * x k j) :
    ∑ i, consumptionCost (fun z => a i j / z * d z) (x i j) (∑ k, a k j * x k j) =
      d (∑ k, a k j * x k j) := by
  set z := ∑ k, a k j * x k j with hz'
  have h1 : ∀ i, consumptionCost (fun z => a i j / z * d z) (x i j) z =
      a i j * x i j * (d z / z) := fun i => by
    rcases hx i with h | h
    · simp [consumptionCost, h]
    · simp only [consumptionCost, h, ↓reduceIte]; ring
  simp only [h1]
  rw [← Finset.sum_mul, ← hz']
  field_simp

/-- The optimal consumption game with increasing returns to scale in the production of each product
and costs allocated in proportion to use is a supermodular game (Topkis, pp. 202-203). -/
theorem claim_4_4_6_allocated {T : ι → Set (J → ℝ)} {r : ι → (J → ℝ) → ℝ} {a : ι → J → ℝ}
    {d : J → ℝ → ℝ} (hT01 : ∀ i, ∀ y ∈ T i, ∀ j, y j = 0 ∨ y j = 1)
    (hT : ∀ i, IsSublattice (T i)) (ha : ∀ i j, 0 < a i j) (h0 : ∀ j, d j 0 = 0)
    (hd : ∀ j, ConcaveOn ℝ (Set.Ici 0) (d j)) (hr : ∀ i, SupermodularOn (r i) (T i)) :
    (Game.box T (consumptionPayoff r a fun i j z => a i j / z * d j z)).IsSupermodular :=
  claim_4_4_6_supermodular hT01 hT ha
    (fun i j => (claim_4_4_6_average_cost (h0 j) (hd j)).2 (a i j) (ha i j)) hr

/-- An instance: two consumers and two products, each consumer can choose product `0` only together
with product `1`, amounts `1`, cost of production `min z 1`, and the return `y₀ y₁`. -/
theorem claim_4_4_6_instance :
    let T : Fin 2 → Set (Fin 2 → ℝ) := fun _ => {y | (∀ j, y j = 0 ∨ y j = 1) ∧ y 0 - y 1 ≤ 0}
    let G := Game.box T (consumptionPayoff (fun _ y => y 0 * y 1) (fun _ _ => 1)
      fun _ _ z => 1 / z * min z 1)
    G.IsSupermodular ∧ G.HasExtremeEquilibria ∧ G.EntryMonotone := by
  intro T G
  have hT01 : ∀ i, ∀ y ∈ T i, ∀ j, y j = 0 ∨ y j = 1 := fun _ y hy => hy.1
  have hT : ∀ i, IsSublattice (T i) := fun _ => by
    simpa [T] using (claim_4_4_6_strategies ({(0, 1)} : Set (Fin 2 × Fin 2))).2.1
  have hne : ∀ i, (T i).Nonempty := fun _ => ⟨0, by simp [T]⟩
  have hc : ∀ _ _ : Fin 2, AntitoneOn (fun z : ℝ => 1 / z * min z 1) (Set.Ici 1) := fun _ _ =>
    (claim_4_4_6_average_cost (d := fun z => min z 1) (by simp)
      ((concaveOn_id (convex_Ici 0)).inf (concaveOn_const 1 (convex_Ici 0)))).2 1 one_pos
  have hr : ∀ i, SupermodularOn (fun y : Fin 2 → ℝ => y 0 * y 1) (T i) := by
    intro i p hp q hq
    rcases hp.1 0 with h | h <;> rcases hp.1 1 with h' | h' <;> rcases hq.1 0 with k | k <;>
      rcases hq.1 1 with k' | k' <;> simp [h, h', k, k']
  exact ⟨claim_4_4_6_supermodular hT01 hT (fun _ _ => one_pos) hc hr,
    claim_4_4_6_equilibria hT01 hT hne (fun _ _ => one_pos) hc hr,
    claim_4_4_6_entry hT01 hT hne (fun _ _ => one_pos) hc hr⟩

end Topkis.SupermodularGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The facility location game

Topkis, *Supermodularity and Complementarity*, Section 4.4.7 (pp. 203-204).

`J` is the finite set of new facilities and `own j` is the firm that locates facility `j`, so that
`Qᵢ = {j | own j = i}`. A strategy of firm `i` is a location in `ℝ²` for each facility in `Qᵢ`, in
the set `L j` for facility `j`; `facilityLocation own x j` is the location of facility `j`. `P` is
the set of existing facilities, with locations `t k`. The distance is any function `d(z', z'')`.

The payoff functions are supermodular in the joint strategy and the parameter `t` together
(`claim_4_4_7_joint`), and everything follows from this.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

variable {ι J P : Type*} (own : J → ι)

/-- The location of facility `j` in a joint strategy. -/
def facilityLocation (x : ∀ i, {j // own j = i} → Fin 2 → ℝ) (j : J) : Fin 2 → ℝ :=
  x (own j) ⟨j, rfl⟩

/-- The set `×_{j ∈ Qᵢ} Lⱼ` of strategies of firm `i`. -/
def facilityStrategies (L : J → Set (Fin 2 → ℝ)) (i : ι) : Set ({j // own j = i} → Fin 2 → ℝ) :=
  Set.univ.pi fun j => L j

variable [Fintype J] [Fintype P] [DecidableEq ι]

/-- The payoff functions of the facility location game (Topkis, p. 203): minus the cost
`∑_{j' ∈ Qᵢ} ∑_{j''} c_{j' j''} d(x^{j'}, x^{j''}) + ∑_{j ∈ Qᵢ} ∑ₖ b_{j k} d(xʲ, tᵏ)`. -/
def facilityPayoff (d : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (c : J → J → ℝ) (b : J → P → ℝ)
    (t : P → Fin 2 → ℝ) (i : ι) (x : ∀ i, {j // own j = i} → Fin 2 → ℝ) : ℝ :=
  -(∑ j with own j = i, ∑ j', c j j' * d (facilityLocation own x j) (facilityLocation own x j')) -
    ∑ j with own j = i, ∑ k, b j k * d (facilityLocation own x j) (t k)

/-- **Facility location game** (Topkis, p. 203). -/
abbrev facilityGame (L : J → Set (Fin 2 → ℝ)) (d : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ)
    (c : J → J → ℝ) (b : J → P → ℝ) (t : P → Fin 2 → ℝ) :
    Game ι fun i => {j // own j = i} → Fin 2 → ℝ :=
  Game.box (facilityStrategies own L) (facilityPayoff own d c b t)

/-- If the distance is submodular on `ℝ⁴` and the coefficients are nonnegative, then the payoff of
each firm is supermodular in the pair of the joint strategy and the vector of locations of the
existing facilities. -/
theorem claim_4_4_7_joint {d : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ} {c : J → J → ℝ} {b : J → P → ℝ}
    (hd : SubmodularOn (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => d p.1 p.2) Set.univ)
    (hc : ∀ j j', 0 ≤ c j j') (hb : ∀ j k, 0 ≤ b j k) (i : ι) :
    SupermodularOn (fun p : (∀ i, {j // own j = i} → Fin 2 → ℝ) × (P → Fin 2 → ℝ) =>
      facilityPayoff own d c b p.2 i p.1) Set.univ := by
  have h1 : ∀ j j', SupermodularOn (fun p : (∀ i, {j // own j = i} → Fin 2 → ℝ) ×
      (P → Fin 2 → ℝ) => c j j' * -d (facilityLocation own p.1 j) (facilityLocation own p.1 j'))
      Set.univ := fun j j' => SupermodularOn.const_mul (fun p _ q _ =>
        hd (Set.mem_univ (facilityLocation own p.1 j, facilityLocation own p.1 j'))
          (Set.mem_univ (facilityLocation own q.1 j, facilityLocation own q.1 j'))) (hc j j')
  have h2 : ∀ j k, SupermodularOn (fun p : (∀ i, {j // own j = i} → Fin 2 → ℝ) ×
      (P → Fin 2 → ℝ) => b j k * -d (facilityLocation own p.1 j) (p.2 k)) Set.univ :=
    fun j k => SupermodularOn.const_mul (fun p _ q _ =>
        hd (Set.mem_univ (facilityLocation own p.1 j, p.2 k))
          (Set.mem_univ (facilityLocation own q.1 j, q.2 k))) (hb j k)
  have h3 := lemma_2_6_1_b
    (supermodularOn_sum (Finset.univ.filter fun j => own j = i) fun j _ =>
      supermodularOn_sum Finset.univ fun j' _ => h1 j j')
    (supermodularOn_sum (Finset.univ.filter fun j => own j = i) fun j _ =>
      supermodularOn_sum Finset.univ fun k _ => h2 j k)
  simpa only [facilityPayoff, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg] using h3

variable {own} {L : J → Set (Fin 2 → ℝ)} {d : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ} {c : J → J → ℝ}
  {b : J → P → ℝ}

/-- **Facility location game** (Topkis, p. 203): if each `Lⱼ` is a sublattice of `ℝ²` and the
distance `d(z', z'')` is submodular on `ℝ⁴`, then the game is supermodular. -/
theorem claim_4_4_7_supermodular (hL : ∀ j, IsSublattice (L j))
    (hd : SubmodularOn (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => d p.1 p.2) Set.univ)
    (hc : ∀ j j', 0 ≤ c j j') (hb : ∀ j k, 0 ≤ b j k) (t : P → Fin 2 → ℝ) :
    (facilityGame own L d c b t).IsSupermodular := by
  refine supermodular_of_joint (isSublattice_box fun i => isSublattice_box fun j => hL j)
    fun i p _ q _ => ?_
  have h := claim_4_4_7_joint own hd hc hb i (Set.mem_univ (p, t)) (Set.mem_univ (q, t))
  simpa using h

/-- The payoffs are upper semicontinuous if the distance is lower semicontinuous. -/
theorem facilityPayoff_usc (hdl : LowerSemicontinuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      d p.1 p.2) (hc : ∀ j j', 0 ≤ c j j') (hb : ∀ j k, 0 ≤ b j k) (t : P → Fin 2 → ℝ) (i : ι)
    (x : ∀ i, {j // own j = i} → Fin 2 → ℝ) : UpperSemicontinuousOn
      (fun y => facilityPayoff own d c b t i (Function.update x i y))
      (facilityStrategies own L i) := by
  have hupd : Continuous fun y => Function.update x i y := continuous_const.update i continuous_id
  have hloc : ∀ j, Continuous fun y => facilityLocation own (Function.update x i y) j := fun j =>
    (continuous_apply (⟨j, rfl⟩ : {j' // own j' = own j})).comp
      ((continuous_apply (own j)).comp hupd)
  have key : ∀ (r : ℝ) (φ ψ : ({j // own j = i} → Fin 2 → ℝ) → Fin 2 → ℝ), 0 ≤ r →
      Continuous φ → Continuous ψ →
      UpperSemicontinuousOn (fun y => r * -d (φ y) (ψ y)) (facilityStrategies own L i) :=
    fun r φ ψ hr hφ hψ => usc_mul continuousOn_const (fun _ _ => hr)
      (usc_neg ((hdl.comp (hφ.prodMk hψ)).lowerSemicontinuousOn _))
  have h := (upperSemicontinuousOn_sum (a := Finset.univ.filter fun j => own j = i) fun j _ =>
      upperSemicontinuousOn_sum (a := Finset.univ) fun j' _ =>
        key (c j j') _ _ (hc j j') (hloc j) (hloc j')).add
    (upperSemicontinuousOn_sum (a := Finset.univ.filter fun j => own j = i) fun j _ =>
      upperSemicontinuousOn_sum (a := Finset.univ) fun k _ =>
        key (b j k) _ (fun _ => t k) (hb j k) (hloc j) continuous_const)
  simpa only [facilityPayoff, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg] using h

/-- **The locations of the existing facilities as a parameter** (Topkis, p. 204): if also each `Lⱼ`
is nonempty and compact and `d(z', z'')` is lower semicontinuous, then there are a greatest and a
least equilibrium point for each vector `t` of locations of the existing facilities, and both
increase with `t`. -/
theorem claim_4_4_7_parametric [Finite ι] (hL : ∀ j, IsSublattice (L j))
    (hne : ∀ j, (L j).Nonempty) (hcp : ∀ j, IsCompact (L j))
    (hd : SubmodularOn (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => d p.1 p.2) Set.univ)
    (hdl : LowerSemicontinuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => d p.1 p.2)
    (hc : ∀ j j', 0 ≤ c j j') (hb : ∀ j k, 0 ≤ b j k) :
    EquilibriaMonotone fun t : P → Fin 2 → ℝ => facilityGame own L d c b t := by
  refine box_parametric (fun t => claim_4_4_7_supermodular hL hd hc hb t)
    (fun i => Set.univ_pi_nonempty_iff.2 fun j => hne j)
    (fun i => isCompact_univ_pi fun j => hcp j)
    (fun t i x _ => facilityPayoff_usc hdl hc hb t i x) fun i x _ p q s t hpq hst _ _ _ _ => ?_
  have h := claim_4_4_7_joint own hd hc hb i (Set.mem_univ (Function.update x i q, s))
    (Set.mem_univ (Function.update x i p, t))
  have h1 : Function.update x i p ≤ Function.update x i q :=
    update_le_update_iff.2 ⟨hpq, fun _ _ => le_rfl⟩
  rw [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 h1, inf_eq_right.2 h1, sup_eq_right.2 hst,
    inf_eq_left.2 hst] at h
  simp only at h ⊢
  linarith

/-! ### Measures of distance -/

/-- The rectilinear distance `|z'₁ - z''₁| + |z'₂ - z''₂|` (Topkis, p. 203). -/
def rectilinearDistance (z w : Fin 2 → ℝ) : ℝ := |z 0 - w 0| + |z 1 - w 1|

/-- The squared Euclidean distance `(z'₁ - z''₁)² + (z'₂ - z''₂)²` (Topkis, p. 204). -/
def squaredDistance (z w : Fin 2 → ℝ) : ℝ := (z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2

/-- The rectilinear distance and the squared Euclidean distance are submodular on `ℝ⁴`, and the
Euclidean distance is not (Topkis, pp. 203-204, with Example 2.6.2(g), (h)). -/
theorem claim_4_4_7_distances :
    SubmodularOn (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => rectilinearDistance p.1 p.2) Set.univ ∧
    SubmodularOn (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => squaredDistance p.1 p.2) Set.univ ∧
    ¬ SubmodularOn (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      Real.sqrt (squaredDistance p.1 p.2)) Set.univ := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · simpa only [SubmodularOn, rectilinearDistance, Fin.sum_univ_two] using
      example_2_6_2_g (ι := Fin 2)
  · simpa only [SubmodularOn, squaredDistance, Fin.sum_univ_two] using
      example_2_6_2_h (ι := Fin 2)
  · refine example_2_6_2_h_distance (le_refl 2) ?_
    simpa only [SubmodularOn, squaredDistance, Fin.sum_univ_two] using h

/-- The facility location game with rectangles as sets of locations, for the rectilinear distance
and for the squared Euclidean distance: all hypotheses hold, so the extreme equilibrium points exist
and increase with the locations of the existing facilities. -/
theorem claim_4_4_7_instance [Finite ι] {l u : J → Fin 2 → ℝ} (hlu : ∀ j, l j ≤ u j)
    (hc : ∀ j j', 0 ≤ c j j') (hb : ∀ j k, 0 ≤ b j k) :
    (EquilibriaMonotone fun t : P → Fin 2 → ℝ =>
      facilityGame own (fun j => Set.Icc (l j) (u j)) rectilinearDistance c b t) ∧
    EquilibriaMonotone fun t : P → Fin 2 → ℝ =>
      facilityGame own (fun j => Set.Icc (l j) (u j)) squaredDistance c b t := by
  have h1 : Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => rectilinearDistance p.1 p.2 := by
    simp only [rectilinearDistance]; fun_prop
  have h2 : Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => squaredDistance p.1 p.2 := by
    simp only [squaredDistance]; fun_prop
  exact ⟨claim_4_4_7_parametric (fun _ => box_Icc_sublattice _ _)
      (fun j => Set.nonempty_Icc.2 (hlu j))
      (fun _ => isCompact_Icc) claim_4_4_7_distances.1 h1.lowerSemicontinuous hc hb,
    claim_4_4_7_parametric (fun _ => box_Icc_sublattice _ _) (fun j => Set.nonempty_Icc.2 (hlu j))
      (fun _ => isCompact_Icc) claim_4_4_7_distances.2.1 h2.lowerSemicontinuous hc hb⟩

end Topkis.SupermodularGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

set_option linter.style.longLine false
#print axioms Topkis.SupermodularGames.Game
#print axioms Topkis.SupermodularGames.Game.mk
#print axioms Topkis.SupermodularGames.Game.S
#print axioms Topkis.SupermodularGames.Game.f
#print axioms Topkis.SupermodularGames.Game.feasible
#print axioms Topkis.SupermodularGames.Game.others
#print axioms Topkis.SupermodularGames.Game.strategies
#print axioms Topkis.SupermodularGames.Game.responses
#print axioms Topkis.SupermodularGames.Game.bestResponse
#print axioms Topkis.SupermodularGames.Game.jointPayoff
#print axioms Topkis.SupermodularGames.Game.bestJointResponse
#print axioms Topkis.SupermodularGames.Game.IsEquilibrium
#print axioms Topkis.SupermodularGames.Game.IsSupermodular
#print axioms Topkis.SupermodularGames.Game.IsSupermodular.mk
#print axioms Topkis.SupermodularGames.Game.IsSupermodular.sublattice
#print axioms Topkis.SupermodularGames.Game.IsSupermodular.supermodular
#print axioms Topkis.SupermodularGames.Game.IsSupermodular.increasingDiff
#print axioms Topkis.SupermodularGames.Game.IsQuasisupermodular
#print axioms Topkis.SupermodularGames.Game.IsQuasisupermodular.mk
#print axioms Topkis.SupermodularGames.Game.IsQuasisupermodular.sublattice
#print axioms Topkis.SupermodularGames.Game.IsQuasisupermodular.quasisupermodular
#print axioms Topkis.SupermodularGames.Game.IsQuasisupermodular.singleCrossing
#print axioms Topkis.SupermodularGames.Game.feasible_update
#print axioms Topkis.SupermodularGames.Game.IsProduct
#print axioms Topkis.SupermodularGames.Game.self_mem_feasible
#print axioms Topkis.SupermodularGames.Game.mem_others
#print axioms Topkis.SupermodularGames.Game.feasible_subset
#print axioms Topkis.SupermodularGames.Game.update_congr
#print axioms Topkis.SupermodularGames.Game.feasible_congr
#print axioms Topkis.SupermodularGames.Game.bestResponse_congr
#print axioms Topkis.SupermodularGames.Game.responses_subset
#print axioms Topkis.SupermodularGames.Game.self_mem_responses
#print axioms Topkis.SupermodularGames.Game.update_mem_responses
#print axioms Topkis.SupermodularGames.Game.IsProduct.feasible_eq
#print axioms Topkis.SupermodularGames.Game.IsProduct.responses_eq
#print axioms Topkis.SupermodularGames.Game.jointPayoff_update
#print axioms Topkis.SupermodularGames.claim_4_1_strategies_union
#print axioms Topkis.SupermodularGames.claim_4_1_others_projection
#print axioms Topkis.SupermodularGames.claim_4_1_product_iff
#print axioms Topkis.SupermodularGames.claim_4_1_product_infinite_false
#print axioms Topkis.SupermodularGames.claim_4_1_bestResponse_product
#print axioms Topkis.SupermodularGames.claim_4_1_bestJointResponse_product
#print axioms Topkis.SupermodularGames.claim_4_1_equilibrium_iff
#print axioms Topkis.SupermodularGames.claim_4_1_infinite_sum
#print axioms Topkis.SupermodularGames.lemma_4_2_1
#print axioms Topkis.SupermodularGames.lemma_4_2_1_product
#print axioms Topkis.SupermodularGames.claim_4_1_complements
#print axioms Topkis.SupermodularGames.Game.IsCrossSupermodular
#print axioms Topkis.SupermodularGames.Game.IsCrossSupermodular.mk
#print axioms Topkis.SupermodularGames.Game.IsCrossSupermodular.inducedLE
#print axioms Topkis.SupermodularGames.Game.IsCrossSupermodular.payoff
#print axioms Topkis.SupermodularGames.Game.IsCrossQuasisupermodular
#print axioms Topkis.SupermodularGames.Game.IsCrossQuasisupermodular.mk
#print axioms Topkis.SupermodularGames.Game.IsCrossQuasisupermodular.inducedLE
#print axioms Topkis.SupermodularGames.Game.IsCrossQuasisupermodular.payoff
#print axioms Topkis.SupermodularGames.Game.inf_eq_update
#print axioms Topkis.SupermodularGames.Game.sup_eq_update
#print axioms Topkis.SupermodularGames.Game.IsCrossSupermodular.quasi
#print axioms Topkis.SupermodularGames.Game.isCrossSupermodular_of
#print axioms Topkis.SupermodularGames.Game.isCrossQuasisupermodular_of
#print axioms Topkis.SupermodularGames.Game.IsSupermodular.cross
#print axioms Topkis.SupermodularGames.Game.IsQuasisupermodular.cross
#print axioms Topkis.SupermodularGames.Game.IsSupermodular.isQuasisupermodular
#print axioms Topkis.SupermodularGames.claim_4_1_quasi_not_supermodular
#print axioms Topkis.SupermodularGames.claim_4_1_feasible_chains
#print axioms Topkis.SupermodularGames.restrictedGame
#print axioms Topkis.SupermodularGames.claim_4_1_restricted_conditions_false
#print axioms Topkis.SupermodularGames.claim_4_2_feasible_increasing
#print axioms Topkis.SupermodularGames.claim_4_2_responses_increasing
#print axioms Topkis.SupermodularGames.lemma_4_2_2_e_feasible
#print axioms Topkis.SupermodularGames.lemma_4_2_2_f_feasible
#print axioms Topkis.SupermodularGames.lemma_4_2_2_f_product
#print axioms Topkis.SupermodularGames.lemma_4_2_2_g_feasible
#print axioms Topkis.SupermodularGames.lemma_4_2_2_h_feasible
#print axioms Topkis.SupermodularGames.claim_4_2_feasible_compact
#print axioms Topkis.SupermodularGames.claim_4_2_responses_compact
#print axioms Topkis.SupermodularGames.bestResponse_nonempty_compact
#print axioms Topkis.SupermodularGames.bestJointResponse_nonempty_compact
#print axioms Topkis.SupermodularGames.productResponse_nonempty_compact
#print axioms Topkis.SupermodularGames.lemma_4_2_2_a_feasible
#print axioms Topkis.SupermodularGames.lemma_4_2_2_a_quasi
#print axioms Topkis.SupermodularGames.lemma_4_2_2_a
#print axioms Topkis.SupermodularGames.lemma_4_2_2_c_feasible
#print axioms Topkis.SupermodularGames.lemma_4_2_2_c_quasi
#print axioms Topkis.SupermodularGames.lemma_4_2_2_c
#print axioms Topkis.SupermodularGames.lemma_4_2_2_b_feasible
#print axioms Topkis.SupermodularGames.lemma_4_2_2_b_product
#print axioms Topkis.SupermodularGames.lemma_4_2_2_b
#print axioms Topkis.SupermodularGames.lemma_4_2_2_b_quasi
#print axioms Topkis.SupermodularGames.lemma_4_2_2_d_feasible
#print axioms Topkis.SupermodularGames.lemma_4_2_2_d
#print axioms Topkis.SupermodularGames.lemma_4_2_2_d_quasi
#print axioms Topkis.SupermodularGames.lemma_4_2_2_e
#print axioms Topkis.SupermodularGames.lemma_4_2_2_e_quasi
#print axioms Topkis.SupermodularGames.lemma_4_2_2_f
#print axioms Topkis.SupermodularGames.lemma_4_2_2_f_quasi
#print axioms Topkis.SupermodularGames.lemma_4_2_2_g_quasi
#print axioms Topkis.SupermodularGames.lemma_4_2_2_g
#print axioms Topkis.SupermodularGames.lemma_4_2_2_h
#print axioms Topkis.SupermodularGames.productResponse_subset
#print axioms Topkis.SupermodularGames.lemma_4_2_2_h_quasi
#print axioms Topkis.SupermodularGames.lemma_4_2_2
#print axioms Topkis.SupermodularGames.lemma_4_2_2_finite
#print axioms Topkis.SupermodularGames.fixedPoint_above
#print axioms Topkis.SupermodularGames.fixedPoint_below
#print axioms Topkis.SupermodularGames.fixedPoint_family
#print axioms Topkis.SupermodularGames.weakInducedLE_extremes
#print axioms Topkis.SupermodularGames.equilibria_family
#print axioms Topkis.SupermodularGames.equilibria_family_quasi
#print axioms Topkis.SupermodularGames.theorem_4_2_1_feasible
#print axioms Topkis.SupermodularGames.theorem_4_2_1
#print axioms Topkis.SupermodularGames.theorem_4_2_1_quasi
#print axioms Topkis.SupermodularGames.theorem_4_2_1_euclidean
#print axioms Topkis.SupermodularGames.theorem_4_2_1_finite
#print axioms Topkis.SupermodularGames.claim_4_2_one_player
#print axioms Topkis.SupermodularGames.claim_4_2_one_player_compact_sublattice
#print axioms Topkis.SupermodularGames.IsLscCorrOn
#print axioms Topkis.SupermodularGames.claim_4_2_equilibria_compact
#print axioms Topkis.SupermodularGames.claim_4_2_product_lsc
#print axioms Topkis.SupermodularGames.game421
#print axioms Topkis.SupermodularGames.example_4_2_1_supermodular
#print axioms Topkis.SupermodularGames.example_4_2_1_regular
#print axioms Topkis.SupermodularGames.example_4_2_1_equilibria
#print axioms Topkis.SupermodularGames.example_4_2_1
#print axioms Topkis.SupermodularGames.claim_4_2_example_not_lsc
#print axioms Topkis.SupermodularGames.game422
#print axioms Topkis.SupermodularGames.example_4_2_2_others
#print axioms Topkis.SupermodularGames.example_4_2_2_supermodular
#print axioms Topkis.SupermodularGames.example_4_2_2_regular
#print axioms Topkis.SupermodularGames.example_4_2_2_equilibria
#print axioms Topkis.SupermodularGames.example_4_2_2
#print axioms Topkis.SupermodularGames.Game.IsStrongEquilibrium
#print axioms Topkis.SupermodularGames.claim_4_2_strong_equilibrium
#print axioms Topkis.SupermodularGames.game423
#print axioms Topkis.SupermodularGames.example_4_2_3
#print axioms Topkis.SupermodularGames.parametric_extremes
#print axioms Topkis.SupermodularGames.theorem_4_2_2_feasible
#print axioms Topkis.SupermodularGames.theorem_4_2_2
#print axioms Topkis.SupermodularGames.claim_4_2_2_supermodular
#print axioms Topkis.SupermodularGames.theorem_4_2_2_union
#print axioms Topkis.SupermodularGames.theorem_4_2_2_common
#print axioms Topkis.SupermodularGames.theorem_4_2_2_quasi
#print axioms Topkis.SupermodularGames.theorem_4_2_2_euclidean
#print axioms Topkis.SupermodularGames.printedGame
#print axioms Topkis.SupermodularGames.theorem_4_2_2_printed_false
#print axioms Topkis.SupermodularGames.printedGameOne
#print axioms Topkis.SupermodularGames.theorem_4_2_2_printed_false_one_player
#print axioms Topkis.SupermodularGames.Game.extend
#print axioms Topkis.SupermodularGames.Game.extend_mem
#print axioms Topkis.SupermodularGames.Game.extend_notMem
#print axioms Topkis.SupermodularGames.Game.extend_restrict
#print axioms Topkis.SupermodularGames.Game.extend_update
#print axioms Topkis.SupermodularGames.Game.subgame
#print axioms Topkis.SupermodularGames.Game.frozen
#print axioms Topkis.SupermodularGames.Game.subgame_feasible
#print axioms Topkis.SupermodularGames.Game.subgame_payoff
#print axioms Topkis.SupermodularGames.Game.subgame_others
#print axioms Topkis.SupermodularGames.Game.subgame_strategies
#print axioms Topkis.SupermodularGames.Game.frozen_feasible_subset
#print axioms Topkis.SupermodularGames.Game.subgame_equilibrium_iff
#print axioms Topkis.SupermodularGames.Game.subgame_extremes
#print axioms Topkis.SupermodularGames.Game.subgame_sublattice
#print axioms Topkis.SupermodularGames.Game.extend_le_extend
#print axioms Topkis.SupermodularGames.claim_4_2_3_supermodular
#print axioms Topkis.SupermodularGames.claim_4_2_3_quasisupermodular
#print axioms Topkis.SupermodularGames.claim_4_2_3_feasible_increasing
#print axioms Topkis.SupermodularGames.frozen_cross
#print axioms Topkis.SupermodularGames.frozen_cross_quasi
#print axioms Topkis.SupermodularGames.frozen_product
#print axioms Topkis.SupermodularGames.additionalPlayers_transfer
#print axioms Topkis.SupermodularGames.frozen_compact
#print axioms Topkis.SupermodularGames.theorem_4_2_3_feasible
#print axioms Topkis.SupermodularGames.theorem_4_2_3
#print axioms Topkis.SupermodularGames.theorem_4_2_3_quasi
#print axioms Topkis.SupermodularGames.theorem_4_2_3_euclidean
#print axioms Topkis.SupermodularGames.ChainBound
#print axioms Topkis.SupermodularGames.IsChainNumber
#print axioms Topkis.SupermodularGames.ChainBound.mono
#print axioms Topkis.SupermodularGames.chainBound_of_encard_le
#print axioms Topkis.SupermodularGames.ChainBound.pos
#print axioms Topkis.SupermodularGames.exists_isChainNumber
#print axioms Topkis.SupermodularGames.IsChainNumber.le
#print axioms Topkis.SupermodularGames.claim_4_3_product_chainBound
#print axioms Topkis.SupermodularGames.chain_exists_product
#print axioms Topkis.SupermodularGames.claim_4_3_product_chainNumber
#print axioms Topkis.SupermodularGames.claim_4_3_chainNumber_insert
#print axioms Topkis.SupermodularGames.roundRobinBound
#print axioms Topkis.SupermodularGames.claim_4_3_1_bound_forms
#print axioms Topkis.SupermodularGames.claim_4_3_1_bound_const
#print axioms Topkis.SupermodularGames.claim_4_3_add_element_card
#print axioms Topkis.SupermodularGames.claim_4_3_1_bound_add_element
#print axioms Topkis.SupermodularGames.claim_4_3_3_bound_add_element
#print axioms Topkis.SupermodularGames.claim_4_3_add_element_cases
#print axioms Topkis.SupermodularGames.claim_4_3_1_strategies_bound
#print axioms Topkis.SupermodularGames.chain_zero_one
#print axioms Topkis.SupermodularGames.claim_4_3_1_strategies_bound_printed_false
#print axioms Topkis.SupermodularGames.claim_4_3_3_bound_const
#print axioms Topkis.SupermodularGames.claim_4_3_integer_box
#print axioms Topkis.SupermodularGames.leastOf
#print axioms Topkis.SupermodularGames.leastOf_eq_some
#print axioms Topkis.SupermodularGames.leastOf_eq_none
#print axioms Topkis.SupermodularGames.isLeast_argmaxOn_of_greatest
#print axioms Topkis.SupermodularGames.Game.reversed
#print axioms Topkis.SupermodularGames.Game.IsCrossQuasisupermodular.reversed
#print axioms Topkis.SupermodularGames.Game.IsCrossSupermodular.reversed
#print axioms Topkis.SupermodularGames.algorithm_monotone_limit
#print axioms Topkis.SupermodularGames.claim_4_3_continuous_usc
#print axioms Topkis.SupermodularGames.claim_4_3_finite_lsc
#print axioms Topkis.SupermodularGames.claim_4_3_product_responses_lsc
#print axioms Topkis.SupermodularGames.claim_4_3_finite_continuous
#print axioms Topkis.SupermodularGames.Game.roundRobin
#print axioms Topkis.SupermodularGames.Game.GeneratesRoundRobin
#print axioms Topkis.SupermodularGames.Game.IsBestReplyRun
#print axioms Topkis.SupermodularGames.Game.IsBestReplyRun.mk
#print axioms Topkis.SupermodularGames.Game.IsBestReplyRun.start
#print axioms Topkis.SupermodularGames.Game.IsBestReplyRun.best
#print axioms Topkis.SupermodularGames.Game.IsBestReplyRun.same
#print axioms Topkis.SupermodularGames.Game.IsBestReplyRun.turn
#print axioms Topkis.SupermodularGames.roundRobinIterate
#print axioms Topkis.SupermodularGames.roundRobin_succ
#print axioms Topkis.SupermodularGames.algorithm_4_3_1
#print axioms Topkis.SupermodularGames.algorithm_4_3_1_stops
#print axioms Topkis.SupermodularGames.Game.GeneratesRoundRobin.run
#print axioms Topkis.SupermodularGames.roundRobin_exists
#print axioms Topkis.SupermodularGames.roundRobinIterate_eq
#print axioms Topkis.SupermodularGames.roundRobinIterate_succ
#print axioms Topkis.SupermodularGames.roundRobinIterate_step
#print axioms Topkis.SupermodularGames.roundRobinIterate_least
#print axioms Topkis.SupermodularGames.roundRobinIterate_mem
#print axioms Topkis.SupermodularGames.roundRobin_unmodified
#print axioms Topkis.SupermodularGames.roundRobin_exists_turn
#print axioms Topkis.SupermodularGames.theorem_4_3_1_b_run
#print axioms Topkis.SupermodularGames.theorem_4_3_1_d_run
#print axioms Topkis.SupermodularGames.claim_4_3_1_distinct
#print axioms Topkis.SupermodularGames.theorem_4_3_2_run
#print axioms Topkis.SupermodularGames.roundRobin_extend
#print axioms Topkis.SupermodularGames.roundRobin_monotone
#print axioms Topkis.SupermodularGames.roundRobin_le_equilibrium
#print axioms Topkis.SupermodularGames.roundRobin_equilibrium_stays
#print axioms Topkis.SupermodularGames.roundRobin_monotoneOn
#print axioms Topkis.SupermodularGames.theorem_4_3_1_generated
#print axioms Topkis.SupermodularGames.claim_4_3_1_least
#print axioms Topkis.SupermodularGames.claim_4_3_1_restricted
#print axioms Topkis.SupermodularGames.claim_4_3_1_stopping_rule
#print axioms Topkis.SupermodularGames.roundRobin_generates
#print axioms Topkis.SupermodularGames.roundRobin_converges
#print axioms Topkis.SupermodularGames.theorem_4_3_1_feasible
#print axioms Topkis.SupermodularGames.theorem_4_3_1_a
#print axioms Topkis.SupermodularGames.theorem_4_3_1_b
#print axioms Topkis.SupermodularGames.theorem_4_3_1_c
#print axioms Topkis.SupermodularGames.theorem_4_3_1_d
#print axioms Topkis.SupermodularGames.theorem_4_3_1_quasi
#print axioms Topkis.SupermodularGames.theorem_4_3_1_euclidean
#print axioms Topkis.SupermodularGames.theorem_4_3_1_finite
#print axioms Topkis.SupermodularGames.theorem_4_3_2_feasible
#print axioms Topkis.SupermodularGames.theorem_4_3_2
#print axioms Topkis.SupermodularGames.theorem_4_3_2_quasi
#print axioms Topkis.SupermodularGames.theorem_4_3_2_euclidean
#print axioms Topkis.SupermodularGames.Game.GeneratesRoundRobinGreatest
#print axioms Topkis.SupermodularGames.algorithm_4_3_1_greatest
#print axioms Topkis.SupermodularGames.chainBound_dual
#print axioms Topkis.SupermodularGames.theorem_4_3_1_greatest
#print axioms Topkis.SupermodularGames.theorem_4_3_2_greatest
#print axioms Topkis.SupermodularGames.claim_4_3_1_any_optimal_step
#print axioms Topkis.SupermodularGames.claim_4_3_1_any_optimal
#print axioms Topkis.SupermodularGames.leastIteration
#print axioms Topkis.SupermodularGames.leastIteration_iff
#print axioms Topkis.SupermodularGames.leastIteration_exists
#print axioms Topkis.SupermodularGames.iteration_bound
#print axioms Topkis.SupermodularGames.leastIteration_generated
#print axioms Topkis.SupermodularGames.Game.simultaneous
#print axioms Topkis.SupermodularGames.Game.GeneratesSimultaneous
#print axioms Topkis.SupermodularGames.Game.simultaneousProduct
#print axioms Topkis.SupermodularGames.Game.GeneratesSimultaneousProduct
#print axioms Topkis.SupermodularGames.algorithm_4_3_2
#print axioms Topkis.SupermodularGames.algorithm_4_3_2_stops
#print axioms Topkis.SupermodularGames.isLeast_univ_pi
#print axioms Topkis.SupermodularGames.algorithm_4_3_2_product
#print axioms Topkis.SupermodularGames.claim_4_3_simultaneous_product
#print axioms Topkis.SupermodularGames.equilibrium_iff_fixed
#print axioms Topkis.SupermodularGames.equilibrium_iff_fixed_product
#print axioms Topkis.SupermodularGames.theorem_4_3_3_generated
#print axioms Topkis.SupermodularGames.theorem_4_3_3_generated_product
#print axioms Topkis.SupermodularGames.claim_4_3_3_stopping_rule
#print axioms Topkis.SupermodularGames.claim_4_3_3_restricted
#print axioms Topkis.SupermodularGames.claim_4_3_3_least
#print axioms Topkis.SupermodularGames.claim_4_3_3_strategy_bound
#print axioms Topkis.SupermodularGames.theorem_4_3_3_b
#print axioms Topkis.SupermodularGames.theorem_4_3_3_c
#print axioms Topkis.SupermodularGames.theorem_4_3_3_d
#print axioms Topkis.SupermodularGames.simultaneous_generates
#print axioms Topkis.SupermodularGames.simultaneousProduct_generates
#print axioms Topkis.SupermodularGames.theorem_4_3_3_feasible
#print axioms Topkis.SupermodularGames.theorem_4_3_3_a
#print axioms Topkis.SupermodularGames.theorem_4_3_3_euclidean
#print axioms Topkis.SupermodularGames.theorem_4_3_3_product_feasible
#print axioms Topkis.SupermodularGames.theorem_4_3_3_quasi
#print axioms Topkis.SupermodularGames.theorem_4_3_3_finite
#print axioms Topkis.SupermodularGames.theorem_4_3_4_run
#print axioms Topkis.SupermodularGames.theorem_4_3_4_run_product
#print axioms Topkis.SupermodularGames.theorem_4_3_4_feasible
#print axioms Topkis.SupermodularGames.theorem_4_3_4
#print axioms Topkis.SupermodularGames.theorem_4_3_4_euclidean
#print axioms Topkis.SupermodularGames.theorem_4_3_4_product_feasible
#print axioms Topkis.SupermodularGames.theorem_4_3_4_quasi
#print axioms Topkis.SupermodularGames.Game.GeneratesSimultaneousGreatest
#print axioms Topkis.SupermodularGames.algorithm_4_3_2_greatest
#print axioms Topkis.SupermodularGames.theorem_4_3_3_greatest
#print axioms Topkis.SupermodularGames.theorem_4_3_4_greatest
#print axioms Topkis.SupermodularGames.Game.GeneratesSimultaneousProductGreatest
#print axioms Topkis.SupermodularGames.algorithm_4_3_2_product_greatest
#print axioms Topkis.SupermodularGames.theorem_4_3_4_quasi_greatest
#print axioms Topkis.SupermodularGames.theorem_4_3_3_quasi_greatest
#print axioms Topkis.SupermodularGames.claim_4_3_3_any_optimal_step
#print axioms Topkis.SupermodularGames.claim_4_3_3_any_optimal
#print axioms Topkis.SupermodularGames.strategies431
#print axioms Topkis.SupermodularGames.example_4_3_1_card
#print axioms Topkis.SupermodularGames.example_4_3_1
#print axioms Topkis.SupermodularGames.example_4_3_4
#print axioms Topkis.SupermodularGames.example_4_3_1_instance
#print axioms Topkis.SupermodularGames.claim_4_3_no_convergence
#print axioms Topkis.SupermodularGames.claim_4_3_3_stopping_printed_false
#print axioms Topkis.SupermodularGames.claim_4_3_infinite_instance
#print axioms Topkis.SupermodularGames.claim_4_3_1_any_optimal_not_least
#print axioms Topkis.SupermodularGames.claim_4_3_3_any_optimal_not_least
#print axioms Topkis.SupermodularGames.approachOne
#print axioms Topkis.SupermodularGames.approachOne_strictMono
#print axioms Topkis.SupermodularGames.approachOne_lt
#print axioms Topkis.SupermodularGames.approachOne_zero
#print axioms Topkis.SupermodularGames.approachOne_nonneg
#print axioms Topkis.SupermodularGames.approachOne_tendsto
#print axioms Topkis.SupermodularGames.game432
#print axioms Topkis.SupermodularGames.game432_mem
#print axioms Topkis.SupermodularGames.game432_chain
#print axioms Topkis.SupermodularGames.example_4_3_2_supermodular
#print axioms Topkis.SupermodularGames.example_4_3_2_compact
#print axioms Topkis.SupermodularGames.game432_feasible_zero
#print axioms Topkis.SupermodularGames.game432_feasible_one
#print axioms Topkis.SupermodularGames.example_4_3_2_equilibria
#print axioms Topkis.SupermodularGames.example_4_3_2_not_lsc
#print axioms Topkis.SupermodularGames.example_4_3_2_lsc
#print axioms Topkis.SupermodularGames.game432_best_zero
#print axioms Topkis.SupermodularGames.game432_best_one
#print axioms Topkis.SupermodularGames.example_4_3_2
#print axioms Topkis.SupermodularGames.example_4_3_5
#print axioms Topkis.SupermodularGames.payoff433
#print axioms Topkis.SupermodularGames.game433
#print axioms Topkis.SupermodularGames.payoff433_pos
#print axioms Topkis.SupermodularGames.payoff433_neg
#print axioms Topkis.SupermodularGames.payoff433_ne
#print axioms Topkis.SupermodularGames.payoff433_increasingDiff
#print axioms Topkis.SupermodularGames.payoff433_continuous
#print axioms Topkis.SupermodularGames.example_4_3_3_derivatives
#print axioms Topkis.SupermodularGames.example_4_3_3_usc
#print axioms Topkis.SupermodularGames.example_4_3_3_not_continuous
#print axioms Topkis.SupermodularGames.example_4_3_3_supermodular
#print axioms Topkis.SupermodularGames.example_4_3_3_regular
#print axioms Topkis.SupermodularGames.game433_best_zero
#print axioms Topkis.SupermodularGames.game433_best_one
#print axioms Topkis.SupermodularGames.example_4_3_3_equilibria
#print axioms Topkis.SupermodularGames.halving433
#print axioms Topkis.SupermodularGames.example_4_3_3_zero
#print axioms Topkis.SupermodularGames.game433_least
#print axioms Topkis.SupermodularGames.example_4_3_3
#print axioms Topkis.SupermodularGames.example_4_3_6
#print axioms Topkis.SupermodularGames.Game.HasExtremeEquilibria
#print axioms Topkis.SupermodularGames.EquilibriaMonotone
#print axioms Topkis.SupermodularGames.Game.EntryMonotone
#print axioms Topkis.SupermodularGames.Game.EntryAntitone
#print axioms Topkis.SupermodularGames.IncreasingDiffOthers
#print axioms Topkis.SupermodularGames.IncreasingDiffPairs
#print axioms Topkis.SupermodularGames.IncreasingInOthers
#print axioms Topkis.SupermodularGames.box_monotone
#print axioms Topkis.SupermodularGames.pairwise_increasingDiff
#print axioms Topkis.SupermodularGames.increasingInOthers_le
#print axioms Topkis.SupermodularGames.Game.box
#print axioms Topkis.SupermodularGames.others_representative
#print axioms Topkis.SupermodularGames.box_strategies
#print axioms Topkis.SupermodularGames.box_isProduct
#print axioms Topkis.SupermodularGames.box_feasible
#print axioms Topkis.SupermodularGames.box_update
#print axioms Topkis.SupermodularGames.box_supermodular
#print axioms Topkis.SupermodularGames.box_Icc_sublattice
#print axioms Topkis.SupermodularGames.supermodular_of_joint
#print axioms Topkis.SupermodularGames.Game.dual
#print axioms Topkis.SupermodularGames.Game.IsSupermodular.dual
#print axioms Topkis.SupermodularGames.quasisupermodular_dual
#print axioms Topkis.SupermodularGames.Game.IsQuasisupermodular.dual
#print axioms Topkis.SupermodularGames.equilibrium_transform
#print axioms Topkis.SupermodularGames.equilibrium_preferred
#print axioms Topkis.SupermodularGames.usc_neg
#print axioms Topkis.SupermodularGames.usc_mul
#print axioms Topkis.SupermodularGames.usc_log
#print axioms Topkis.SupermodularGames.parametric_finite
#print axioms Topkis.SupermodularGames.entry_finite
#print axioms Topkis.SupermodularGames.entry_dual
#print axioms Topkis.SupermodularGames.entry_dual_quasi
#print axioms Topkis.SupermodularGames.box_regular
#print axioms Topkis.SupermodularGames.box_usc
#print axioms Topkis.SupermodularGames.box_equilibria
#print axioms Topkis.SupermodularGames.box_entry
#print axioms Topkis.SupermodularGames.box_parametric
#print axioms Topkis.SupermodularGames.pricingPayoff
#print axioms Topkis.SupermodularGames.pricingGame
#print axioms Topkis.SupermodularGames.priceRange
#print axioms Topkis.SupermodularGames.mem_priceRange
#print axioms Topkis.SupermodularGames.claim_4_4_1_increasing_differences
#print axioms Topkis.SupermodularGames.priceGame_supermodular
#print axioms Topkis.SupermodularGames.claim_4_4_1_supermodular
#print axioms Topkis.SupermodularGames.pricingPayoff_usc
#print axioms Topkis.SupermodularGames.claim_4_4_1_equilibria
#print axioms Topkis.SupermodularGames.claim_4_4_1_price_constraints
#print axioms Topkis.SupermodularGames.claim_4_4_1_separable
#print axioms Topkis.SupermodularGames.claim_4_4_1_affine
#print axioms Topkis.SupermodularGames.claim_4_4_1_instance
#print axioms Topkis.SupermodularGames.feasibleOnlyPrices
#print axioms Topkis.SupermodularGames.feasibleOnlyDemand
#print axioms Topkis.SupermodularGames.claim_4_4_1_feasible_only_false
#print axioms Topkis.SupermodularGames.logPricingGame
#print axioms Topkis.SupermodularGames.claim_4_4_1_log_payoff
#print axioms Topkis.SupermodularGames.claim_4_4_1_log_equilibrium
#print axioms Topkis.SupermodularGames.log_sub_increasingDiff
#print axioms Topkis.SupermodularGames.claim_4_4_1_log_supermodular
#print axioms Topkis.SupermodularGames.claim_4_4_1_log_quasisupermodular
#print axioms Topkis.SupermodularGames.claim_4_4_1_log_parametric
#print axioms Topkis.SupermodularGames.claim_4_4_1_elasticity
#print axioms Topkis.SupermodularGames.claim_4_4_1_log_instance
#print axioms Topkis.SupermodularGames.marketGame
#print axioms Topkis.SupermodularGames.PricesDecreaseWithEntry
#print axioms Topkis.SupermodularGames.market_of_entry
#print axioms Topkis.SupermodularGames.claim_4_4_1_entry
#print axioms Topkis.SupermodularGames.claim_4_4_1_entry_no_interaction
#print axioms Topkis.SupermodularGames.claim_4_4_1_no_demand_quasisupermodular
#print axioms Topkis.SupermodularGames.claim_4_4_1_entry_no_demand
#print axioms Topkis.SupermodularGames.claim_4_4_1_entry_instance
#print axioms Topkis.SupermodularGames.claim_4_4_1_entry_instance_affine
#print axioms Topkis.SupermodularGames.ProductionModel
#print axioms Topkis.SupermodularGames.ProductionModel.mk
#print axioms Topkis.SupermodularGames.ProductionModel.price
#print axioms Topkis.SupermodularGames.ProductionModel.demand
#print axioms Topkis.SupermodularGames.ProductionModel.cost
#print axioms Topkis.SupermodularGames.ProductionModel.techCost
#print axioms Topkis.SupermodularGames.ProductionModel.marketCost
#print axioms Topkis.SupermodularGames.ProductionModel.payoff
#print axioms Topkis.SupermodularGames.ProductionModel.game
#print axioms Topkis.SupermodularGames.ProductionModel.IsComplementary
#print axioms Topkis.SupermodularGames.ProductionModel.IsComplementary.mk
#print axioms Topkis.SupermodularGames.ProductionModel.IsComplementary.sublattice
#print axioms Topkis.SupermodularGames.ProductionModel.IsComplementary.demand_nonneg
#print axioms Topkis.SupermodularGames.ProductionModel.IsComplementary.demand_mono
#print axioms Topkis.SupermodularGames.ProductionModel.IsComplementary.demand_supermodular
#print axioms Topkis.SupermodularGames.ProductionModel.IsComplementary.demand_diff
#print axioms Topkis.SupermodularGames.ProductionModel.IsComplementary.cost_concave
#print axioms Topkis.SupermodularGames.ProductionModel.IsComplementary.cost_submodular
#print axioms Topkis.SupermodularGames.ProductionModel.IsComplementary.profit_mono
#print axioms Topkis.SupermodularGames.ProductionModel.IsComplementary.techCost_submodular
#print axioms Topkis.SupermodularGames.ProductionModel.IsRegular
#print axioms Topkis.SupermodularGames.ProductionModel.IsRegular.mk
#print axioms Topkis.SupermodularGames.ProductionModel.IsRegular.nonempty
#print axioms Topkis.SupermodularGames.ProductionModel.IsRegular.compact
#print axioms Topkis.SupermodularGames.ProductionModel.IsRegular.demand_usc
#print axioms Topkis.SupermodularGames.ProductionModel.IsRegular.cost_lsc
#print axioms Topkis.SupermodularGames.ProductionModel.IsRegular.techCost_lsc
#print axioms Topkis.SupermodularGames.ProductionModel.IsRegular.marketCost_lsc
#print axioms Topkis.SupermodularGames.ProductionModel.IsTimeMonotone
#print axioms Topkis.SupermodularGames.ProductionModel.IsTimeMonotone.mk
#print axioms Topkis.SupermodularGames.ProductionModel.IsTimeMonotone.demand_time
#print axioms Topkis.SupermodularGames.ProductionModel.IsTimeMonotone.demand_time_diff
#print axioms Topkis.SupermodularGames.ProductionModel.IsTimeMonotone.cost_time
#print axioms Topkis.SupermodularGames.ProductionModel.IsTimeMonotone.techCost_time
#print axioms Topkis.SupermodularGames.ProductionModel.IsTimeMonotone.marketCost_time
#print axioms Topkis.SupermodularGames.productionPayoff_update
#print axioms Topkis.SupermodularGames.ProductionModel.IsComplementary.profit
#print axioms Topkis.SupermodularGames.ProductionModel.IsComplementary.profit_increment
#print axioms Topkis.SupermodularGames.supermodular_component
#print axioms Topkis.SupermodularGames.claim_4_4_2_supermodular
#print axioms Topkis.SupermodularGames.usc_comp_mono
#print axioms Topkis.SupermodularGames.productionPayoff_usc
#print axioms Topkis.SupermodularGames.claim_4_4_2_entry
#print axioms Topkis.SupermodularGames.claim_4_4_2_time_differences
#print axioms Topkis.SupermodularGames.claim_4_4_2_parametric
#print axioms Topkis.SupermodularGames.productionSample
#print axioms Topkis.SupermodularGames.claim_4_4_2_instance
#print axioms Topkis.SupermodularGames.marketProfile
#print axioms Topkis.SupermodularGames.oligopolyPayoff
#print axioms Topkis.SupermodularGames.oligopolyStrategies
#print axioms Topkis.SupermodularGames.oligopolyGame
#print axioms Topkis.SupermodularGames.marketProfile_mem
#print axioms Topkis.SupermodularGames.marketProfile_update
#print axioms Topkis.SupermodularGames.oligopolyPayoff_update
#print axioms Topkis.SupermodularGames.claim_4_4_3_general_cost
#print axioms Topkis.SupermodularGames.oligopoly_own_cost
#print axioms Topkis.SupermodularGames.claim_4_4_3_supermodular
#print axioms Topkis.SupermodularGames.claim_4_4_3_complements
#print axioms Topkis.SupermodularGames.oligopolyPayoff_usc
#print axioms Topkis.SupermodularGames.claim_4_4_3_entry
#print axioms Topkis.SupermodularGames.claim_4_4_3_parametric
#print axioms Topkis.SupermodularGames.claim_4_4_3_instance
#print axioms Topkis.SupermodularGames.claim_4_4_4_supermodular
#print axioms Topkis.SupermodularGames.claim_4_4_4_equilibria
#print axioms Topkis.SupermodularGames.claim_4_4_4_least_preferred
#print axioms Topkis.SupermodularGames.claim_4_4_4_entry
#print axioms Topkis.SupermodularGames.claim_4_4_4_parametric
#print axioms Topkis.SupermodularGames.concave_sub_increasingDiff
#print axioms Topkis.SupermodularGames.armsPayoff
#print axioms Topkis.SupermodularGames.armsPayoff_update
#print axioms Topkis.SupermodularGames.claim_4_4_4_milgrom_roberts
#print axioms Topkis.SupermodularGames.claim_4_4_4_instance
#print axioms Topkis.SupermodularGames.searchPayoff
#print axioms Topkis.SupermodularGames.claim_4_4_5_supermodular
#print axioms Topkis.SupermodularGames.searchPayoff_usc
#print axioms Topkis.SupermodularGames.claim_4_4_5_entry
#print axioms Topkis.SupermodularGames.claim_4_4_5_increasing_differences
#print axioms Topkis.SupermodularGames.claim_4_4_5_parametric
#print axioms Topkis.SupermodularGames.searchReturn
#print axioms Topkis.SupermodularGames.searchReturn_update
#print axioms Topkis.SupermodularGames.claim_4_4_5_milgrom_roberts
#print axioms Topkis.SupermodularGames.claim_4_4_5_negative_alpha
#print axioms Topkis.SupermodularGames.claim_4_4_5_instance
#print axioms Topkis.SupermodularGames.consumptionCost
#print axioms Topkis.SupermodularGames.consumptionPayoff
#print axioms Topkis.SupermodularGames.consumptionOthers
#print axioms Topkis.SupermodularGames.consumption_total_update
#print axioms Topkis.SupermodularGames.consumptionPayoff_update
#print axioms Topkis.SupermodularGames.consumptionOthers_le
#print axioms Topkis.SupermodularGames.consumptionCost_step
#print axioms Topkis.SupermodularGames.claim_4_4_6_cost_differences
#print axioms Topkis.SupermodularGames.claim_4_4_6_supermodular
#print axioms Topkis.SupermodularGames.consumption_finite
#print axioms Topkis.SupermodularGames.claim_4_4_6_equilibria
#print axioms Topkis.SupermodularGames.claim_4_4_6_entry
#print axioms Topkis.SupermodularGames.claim_4_4_6_strategies
#print axioms Topkis.SupermodularGames.claim_4_4_6_average_cost
#print axioms Topkis.SupermodularGames.claim_4_4_6_allocation
#print axioms Topkis.SupermodularGames.claim_4_4_6_allocated
#print axioms Topkis.SupermodularGames.claim_4_4_6_instance
#print axioms Topkis.SupermodularGames.facilityLocation
#print axioms Topkis.SupermodularGames.facilityStrategies
#print axioms Topkis.SupermodularGames.facilityPayoff
#print axioms Topkis.SupermodularGames.facilityGame
#print axioms Topkis.SupermodularGames.claim_4_4_7_joint
#print axioms Topkis.SupermodularGames.claim_4_4_7_supermodular
#print axioms Topkis.SupermodularGames.facilityPayoff_usc
#print axioms Topkis.SupermodularGames.claim_4_4_7_parametric
#print axioms Topkis.SupermodularGames.rectilinearDistance
#print axioms Topkis.SupermodularGames.squaredDistance
#print axioms Topkis.SupermodularGames.claim_4_4_7_distances
#print axioms Topkis.SupermodularGames.claim_4_4_7_instance
#print axioms Topkis.SupermodularGames.CutNode
#print axioms Topkis.SupermodularGames.cutSource
#print axioms Topkis.SupermodularGames.cutSink
#print axioms Topkis.SupermodularGames.networkCut
#print axioms Topkis.SupermodularGames.networkCut_eq
#print axioms Topkis.SupermodularGames.networkCut_supermodular
#print axioms Topkis.SupermodularGames.jointCut
#print axioms Topkis.SupermodularGames.cutGame
#print axioms Topkis.SupermodularGames.claim_4_4_8_strategies
#print axioms Topkis.SupermodularGames.jointCut_lattice
#print axioms Topkis.SupermodularGames.jointCut_supermodular
#print axioms Topkis.SupermodularGames.claim_4_4_8_supermodular
#print axioms Topkis.SupermodularGames.claim_4_4_8_equilibria
#print axioms Topkis.SupermodularGames.reducedCapacity
#print axioms Topkis.SupermodularGames.reducedCapacity_nonneg
#print axioms Topkis.SupermodularGames.mem_jointCut_update
#print axioms Topkis.SupermodularGames.claim_4_4_8_reduced
#print axioms Topkis.SupermodularGames.selectionCost
#print axioms Topkis.SupermodularGames.selectionCapacity
#print axioms Topkis.SupermodularGames.selectionGame
#print axioms Topkis.SupermodularGames.selectionCost_eq
#print axioms Topkis.SupermodularGames.claim_4_4_8_selection_cut
#print axioms Topkis.SupermodularGames.claim_4_4_8_selection_display
#print axioms Topkis.SupermodularGames.claim_4_4_8_selection_supermodular
#print axioms Topkis.SupermodularGames.claim_4_4_8_selection_parametric
#print axioms Topkis.SupermodularGames.claim_4_4_8_instance
