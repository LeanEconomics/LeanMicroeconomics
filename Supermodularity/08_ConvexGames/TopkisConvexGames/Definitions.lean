/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Lattice.Basic
import TopkisSupermodularFunctions.Definitions

/-!
# Cooperative games: definitions

Topkis, *Supermodularity and Complementarity*, Section 5.1 (pp. 207-211).

The players are a finite type `ι` and a characteristic function is `f : Finset ι → ℝ`. The book
assumes throughout that `f ∅ = 0` and that `f` is superadditive (`IsCooperativeGame`); a theorem
here assumes what it uses. The subgame on `N : Finset ι` is given by `N` itself: the notions with
`On` concern the players in `N` only, and payoffs of players outside `N` play no role.

A permutation of the players is `π : Fin (Fintype.card ι) ≃ ι`, so the book's `π(j)` is
`π (j - 1)`, and the book's `S(π, j)` is `ahead π j`, the first `j` players.
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

variable {ι : Type*}

/-- A **cooperative game** with side payments (Topkis, p. 208): `f ∅ = 0` and `f` is
superadditive. -/
structure IsCooperativeGame [DecidableEq ι] (f : Finset ι → ℝ) : Prop where
  empty : f ∅ = 0
  superadditive : ∀ S T : Finset ι, Disjoint S T → f S + f T ≤ f (S ∪ T)

/-- A **convex game** (Topkis, p. 208): a supermodular characteristic function with `f ∅ = 0`.
Superadditivity follows (p. 209). -/
structure IsConvexGame [DecidableEq ι] (f : Finset ι → ℝ) : Prop where
  empty : f ∅ = 0
  supermodular : SupermodularOn f Set.univ

/-- `y` is **acceptable** for the subgame on `N` (Topkis, p. 209). -/
def AcceptableOn (f : Finset ι → ℝ) (N : Finset ι) (y : ι → ℝ) : Prop :=
  ∀ S ⊆ N, f S ≤ ∑ i ∈ S, y i

/-- The **core** of the subgame on `N` (Topkis, p. 209): acceptable and feasible payoffs. -/
def coreOn (f : Finset ι → ℝ) (N : Finset ι) : Set (ι → ℝ) :=
  {y | ∑ i ∈ N, y i = f N ∧ AcceptableOn f N y}

/-- The core of the subgame on `N` is **large** (Topkis, p. 209). -/
def LargeCoreOn (f : Finset ι → ℝ) (N : Finset ι) : Prop :=
  ∀ y, AcceptableOn f N y → ∃ z ∈ coreOn f N, ∀ i ∈ N, z i ≤ y i

/-- A **totally large core** (Topkis, p. 209): the core of every subgame is large. -/
def TotallyLargeCore (f : Finset ι → ℝ) : Prop :=
  ∀ N : Finset ι, LargeCoreOn f N

variable [Fintype ι]

/-- The **core** (Topkis, p. 209). -/
def core (f : Finset ι → ℝ) : Set (ι → ℝ) :=
  coreOn f Finset.univ

/-- `S(π, j)` (Topkis, p. 210): the first `j` players in the permutation `π`. -/
def ahead (π : Fin (Fintype.card ι) ≃ ι) (j : ℕ) : Finset ι :=
  Finset.univ.filter fun i => (π.symm i : ℕ) < j

/-- The payoff vector `y(π)` of the **greedy algorithm** (Topkis, p. 210): each player receives the
marginal value when joining the players before it. -/
def greedy (f : Finset ι → ℝ) (π : Fin (Fintype.card ι) ≃ ι) (i : ι) : ℝ :=
  f (ahead π (π.symm i + 1)) - f (ahead π (π.symm i))

/-- The **Shapley value** (Topkis, p. 210), as a sum over the coalitions without player `i`. -/
noncomputable def shapley [DecidableEq ι] (f : Finset ι → ℝ) (i : ι) : ℝ :=
  ∑ S ∈ (Finset.univ.erase i).powerset,
    ((S.card.factorial * (Fintype.card ι - S.card - 1).factorial : ℕ) : ℝ) /
      (Fintype.card ι).factorial * (f (insert i S) - f S)

/-- A set `S` is **`y`-tight** (Topkis, p. 227). -/
def IsTight (f : Finset ι → ℝ) (y : ι → ℝ) (S : Finset ι) : Prop :=
  ∑ i ∈ S, y i = f S

/-- A set belongs to `ahead π j` by position. -/
theorem mem_ahead {π : Fin (Fintype.card ι) ≃ ι} {j : ℕ} {i : ι} :
    i ∈ ahead π j ↔ (π.symm i : ℕ) < j := by
  simp [ahead]

end Topkis.ConvexGames
