/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import TopkisSupermodularFunctions.Definitions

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
