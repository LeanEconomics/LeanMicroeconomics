import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Lattice.Basic
import TopkisSupermodularFunctions.Definitions
import Mathlib.Data.Fin.Tuple.Sort
import TopkisSupermodularFunctions.SetFunctions
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import TopkisSupermodularFunctions.Algebra
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Algebra.Order.Module.Defs
import Mathlib.Algebra.Order.Module.Synonym
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Data.EReal.Operations
import TopkisSupermodularFunctions.Preservation
import Mathlib.Basic.NNReal.Basic
import Mathlib.Order.SupClosed
import Mathlib.Data.List.NodupEquivFin
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import TopkisSupermodularFunctions.CostFunctions
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sum
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The greedy algorithm: permutations and payoffs

Topkis, *Supermodularity and Complementarity*, Section 5.1 (p. 210). The coalitions
`ahead π j = {π(1), …, π(j)}` of a permutation `π`, and the greedy payoffs `greedy f π`, for an
arbitrary function `f` on the coalitions.

* `ahead_succ`, `card_ahead`, `greedy_eq_marginal`: the greedy payoff of a player is the marginal
  value when joining the players before it.
* `greedy_sum_ahead`, `greedy_sum_univ`: the payoffs of the first `j` players add up to
  `f (ahead π j) - f ∅`.
* `exists_perm_monotone`: some permutation sorts the players by a given key.
* `exists_perm_of_chain`: every chain of coalitions consists of the sets `ahead π j` of one `π`.
* `exchange`: the permutation after two consecutive players change places; only the payoffs of these
  two players change (`greedy_exchange_of_ne`, `greedy_exchange_fst`, `greedy_exchange_snd`).
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

variable {ι : Type*} [Fintype ι]

/-! ### The first players of a permutation -/

/-- No player is among the first `0`. -/
theorem ahead_zero (π : Fin (Fintype.card ι) ≃ ι) : ahead π 0 = ∅ := by
  ext i; simp [mem_ahead]

/-- All players are among the first `n`. -/
theorem ahead_card (π : Fin (Fintype.card ι) ≃ ι) : ahead π (Fintype.card ι) = Finset.univ := by
  ext i; simp [mem_ahead]

/-- The sets of the first `j` players increase with `j`. -/
theorem ahead_mono (π : Fin (Fintype.card ι) ≃ ι) {j k : ℕ} (h : j ≤ k) :
    ahead π j ⊆ ahead π k :=
  fun _ hi => mem_ahead.2 ((mem_ahead.1 hi).trans_le h)

/-- The player at position `j` is not before position `j`. -/
theorem notMem_ahead (π : Fin (Fintype.card ι) ≃ ι) (j : Fin (Fintype.card ι)) :
    π j ∉ ahead π j := by
  simp [mem_ahead]

/-- One more player: the player at position `j` joins those before. -/
theorem ahead_succ [DecidableEq ι] (π : Fin (Fintype.card ι) ≃ ι) (j : Fin (Fintype.card ι)) :
    ahead π (j + 1) = insert (π j) (ahead π j) := by
  ext i
  rw [mem_ahead, Finset.mem_insert, mem_ahead, ← Equiv.symm_apply_eq, Fin.ext_iff]
  omega

/-- The set of the first `j` players has `j` elements. -/
theorem card_ahead (π : Fin (Fintype.card ι) ≃ ι) {j : ℕ} (hj : j ≤ Fintype.card ι) :
    (ahead π j).card = j := by
  classical
  induction j with
  | zero => simp [ahead_zero]
  | succ j ih =>
    have h := ahead_succ π ⟨j, hj⟩
    simp only at h
    rw [h, Finset.card_insert_of_notMem (notMem_ahead π ⟨j, hj⟩), ih (by omega)]

/-- A permutation is determined by the sets of its first players. -/
theorem perm_ext_ahead {π ρ : Fin (Fintype.card ι) ≃ ι} (h : ∀ j, ahead π j = ahead ρ j) :
    π = ρ := by
  have hs : ∀ i, π.symm i = ρ.symm i := by
    intro i
    have key : ∀ j, (π.symm i : ℕ) < j ↔ (ρ.symm i : ℕ) < j := fun j => by
      rw [← mem_ahead, h j, mem_ahead]
    have h1 := (key (ρ.symm i + 1)).2 (Nat.lt_succ_self _)
    have h2 := (key (π.symm i + 1)).1 (Nat.lt_succ_self _)
    exact Fin.ext (by omega)
  have : π.symm = ρ.symm := Equiv.ext hs
  rw [← π.symm_symm, this, ρ.symm_symm]

/-- If all members of `A` come before all other players, then `A` is the set of the first players
of the permutation. -/
theorem ahead_eq_of_before {π : Fin (Fintype.card ι) ≃ ι} {A : Finset ι}
    (h : ∀ a ∈ A, ∀ b, b ∉ A → π.symm a < π.symm b) : ahead π A.card = A := by
  have hc : (ahead π A.card).card = A.card := card_ahead π (Finset.card_le_univ A)
  by_cases hA : A ⊆ ahead π A.card
  · exact (Finset.eq_of_subset_of_card_le hA hc.le).symm
  · obtain ⟨a, ha, ha'⟩ := Finset.not_subset.1 hA
    refine Finset.eq_of_subset_of_card_le (fun b hb => ?_) hc.ge
    by_contra hbA
    have h1 := h a ha b hbA
    have h2 := mem_ahead.1 hb
    rw [mem_ahead] at ha'
    exact ha' ((Fin.lt_def.1 h1).trans h2)

/-- Some permutation lists the players in increasing order of a key. -/
theorem exists_perm_monotone {κ : Type*} [LinearOrder κ] (k : ι → κ) :
    ∃ π : Fin (Fintype.card ι) ≃ ι, Monotone fun j => k (π j) :=
  ⟨(Tuple.sort (k ∘ (Fintype.equivFin ι).symm)).trans (Fintype.equivFin ι).symm,
    Tuple.monotone_sort (k ∘ (Fintype.equivFin ι).symm)⟩

/-- For every chain of coalitions there is a permutation for which each coalition of the chain is
the set of the first players. -/
theorem exists_perm_of_chain (𝒞 : Finset (Finset ι))
    (h : ∀ A ∈ 𝒞, ∀ B ∈ 𝒞, A ⊆ B ∨ B ⊆ A) :
    ∃ π : Fin (Fintype.card ι) ≃ ι, ∀ A ∈ 𝒞, ahead π A.card = A := by
  classical
  obtain ⟨π, hπ⟩ := exists_perm_monotone fun i : ι => (𝒞.filter fun D => i ∉ D).card
  refine ⟨π, fun A hA => ahead_eq_of_before fun a ha b hb => ?_⟩
  by_contra hlt
  have h1 := hπ (not_lt.1 hlt)
  simp only [Equiv.apply_symm_apply] at h1
  refine absurd h1 (not_le.2 (Finset.card_lt_card ?_))
  refine Finset.ssubset_iff_of_subset (fun D hD => ?_) |>.2 ⟨A, ?_, ?_⟩
  · rw [Finset.mem_filter] at hD ⊢
    refine ⟨hD.1, fun hbD => ?_⟩
    rcases h A hA D hD.1 with h2 | h2
    · exact hD.2 (h2 ha)
    · exact hb (h2 hbD)
  · exact Finset.mem_filter.2 ⟨hA, hb⟩
  · simp [ha]

/-- Three nested coalitions are sets of first players of one permutation. -/
theorem exists_perm_of_subset {A B C : Finset ι} (hAB : A ⊆ B) (hBC : B ⊆ C) :
    ∃ π : Fin (Fintype.card ι) ≃ ι,
      ahead π A.card = A ∧ ahead π B.card = B ∧ ahead π C.card = C := by
  classical
  obtain ⟨π, hπ⟩ := exists_perm_of_chain {A, B, C} (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl | rfl) _ (rfl | rfl | rfl) <;>
      simp [hAB, hBC, hAB.trans hBC])
  exact ⟨π, hπ A (by simp), hπ B (by simp), hπ C (by simp)⟩

/-- Every coalition is the set of the first players of some permutation. -/
theorem exists_perm_ahead_eq (A : Finset ι) :
    ∃ π : Fin (Fintype.card ι) ≃ ι, ahead π A.card = A :=
  (exists_perm_of_subset subset_rfl subset_rfl).imp fun _ h => h.1

/-! ### Greedy payoffs -/

/-- The greedy payoff of the player at position `j` (Topkis, p. 210). -/
theorem greedy_apply (f : Finset ι → ℝ) (π : Fin (Fintype.card ι) ≃ ι)
    (j : Fin (Fintype.card ι)) :
    greedy f π (π j) = f (ahead π (j + 1)) - f (ahead π j) := by
  simp [greedy]

/-- **Topkis, p. 210**: the greedy algorithm gives each player its marginal value when added to the
coalition of the players before it. -/
theorem greedy_eq_marginal [DecidableEq ι] (f : Finset ι → ℝ) (π : Fin (Fintype.card ι) ≃ ι)
    (i : ι) : greedy f π i =
      f (insert i (ahead π (π.symm i))) - f (ahead π (π.symm i)) := by
  rw [greedy, ahead_succ, Equiv.apply_symm_apply]

/-- The greedy payoffs of the first `j` players add up to `f (ahead π j) - f ∅`. -/
theorem greedy_sum_ahead (f : Finset ι → ℝ) (π : Fin (Fintype.card ι) ≃ ι) {j : ℕ}
    (hj : j ≤ Fintype.card ι) : ∑ i ∈ ahead π j, greedy f π i = f (ahead π j) - f ∅ := by
  classical
  induction j with
  | zero => simp [ahead_zero]
  | succ j ih =>
    have h := ahead_succ π ⟨j, hj⟩
    simp only at h
    have h2 := greedy_apply f π ⟨j, hj⟩
    simp only at h2
    rw [h, Finset.sum_insert (notMem_ahead π ⟨j, hj⟩), ih (by omega), h2, h]
    ring

/-- The greedy payoffs of all players add up to `f N - f ∅`. -/
theorem greedy_sum_univ (f : Finset ι → ℝ) (π : Fin (Fintype.card ι) ≃ ι) :
    ∑ i, greedy f π i = f Finset.univ - f ∅ := by
  rw [← ahead_card π, greedy_sum_ahead f π le_rfl]

/-- The greedy payoffs are additive in the characteristic function. -/
theorem greedy_add (f g : Finset ι → ℝ) (π : Fin (Fintype.card ι) ≃ ι) (i : ι) :
    greedy (fun S => f S + g S) π i = greedy f π i + greedy g π i := by
  simp only [greedy]; ring

/-- The sum of a payoff vector over the first `j` players, in the order of the permutation. -/
theorem sum_ahead_eq {M : Type*} [AddCommMonoid M] (x : ι → M) (π : Fin (Fintype.card ι) ≃ ι)
    {j : ℕ} (hj : j ≤ Fintype.card ι) : ∑ i ∈ ahead π j, x i =
      ∑ k ∈ Finset.range j, if h : k < Fintype.card ι then x (π ⟨k, h⟩) else 0 := by
  classical
  induction j with
  | zero => simp [ahead_zero]
  | succ j ih =>
    have h := ahead_succ π ⟨j, hj⟩
    simp only at h
    have hj' : j < Fintype.card ι := hj
    rw [h, Finset.sum_insert (notMem_ahead π ⟨j, hj⟩), ih (by omega), Finset.sum_range_succ,
      dite_eq_left hj', add_comm]

/-! ### Two consecutive players change places -/

/-- The permutation after the players at the positions `j` and `j + 1` change places. -/
def exchange (π : Fin (Fintype.card ι) ≃ ι) (j : ℕ) (hj : j + 1 < Fintype.card ι) :
    Fin (Fintype.card ι) ≃ ι :=
  (Equiv.swap ⟨j, by omega⟩ ⟨j + 1, hj⟩).trans π

/-- After the exchange the player from position `j + 1` is at position `j`. -/
theorem exchange_fst (π : Fin (Fintype.card ι) ≃ ι) {j : ℕ} (hj : j + 1 < Fintype.card ι) :
    exchange π j hj ⟨j, by omega⟩ = π ⟨j + 1, hj⟩ := by
  simp [exchange]

/-- After the exchange the player from position `j` is at position `j + 1`. -/
theorem exchange_snd (π : Fin (Fintype.card ι) ≃ ι) {j : ℕ} (hj : j + 1 < Fintype.card ι) :
    exchange π j hj ⟨j + 1, hj⟩ = π ⟨j, by omega⟩ := by
  simp [exchange]

/-- The exchange does not move the other players. -/
theorem exchange_symm_of_ne (π : Fin (Fintype.card ι) ≃ ι) {j : ℕ}
    (hj : j + 1 < Fintype.card ι) {i : ι} (h1 : i ≠ π ⟨j, by omega⟩) (h2 : i ≠ π ⟨j + 1, hj⟩) :
    (exchange π j hj).symm i = π.symm i := by
  simp only [exchange, Equiv.symm_trans_apply, Equiv.symm_swap]
  exact Equiv.swap_apply_of_ne_of_ne (fun h => h1 (π.symm_apply_eq.1 h))
    (fun h => h2 (π.symm_apply_eq.1 h))

/-- The exchange changes only the set of the first `j + 1` players. -/
theorem ahead_exchange (π : Fin (Fintype.card ι) ≃ ι) {j k : ℕ} (hj : j + 1 < Fintype.card ι)
    (hk : k ≠ j + 1) : ahead (exchange π j hj) k = ahead π k := by
  ext i
  rw [mem_ahead, mem_ahead]
  by_cases h1 : i = π ⟨j, by omega⟩
  · have : (exchange π j hj).symm i = ⟨j + 1, hj⟩ := by
      rw [Equiv.symm_apply_eq, exchange_snd, h1]
    rw [this, h1, Equiv.symm_apply_apply]
    simp only
    omega
  · by_cases h2 : i = π ⟨j + 1, hj⟩
    · have : (exchange π j hj).symm i = ⟨j, by omega⟩ := by
        rw [Equiv.symm_apply_eq, exchange_fst, h2]
      rw [this, h2, Equiv.symm_apply_apply]
      simp only
      omega
    · rw [exchange_symm_of_ne π hj h1 h2]

/-- After the exchange the first `j + 1` players are the first `j` and the player from position
`j + 1`. -/
theorem ahead_exchange_succ [DecidableEq ι] (π : Fin (Fintype.card ι) ≃ ι) {j : ℕ}
    (hj : j + 1 < Fintype.card ι) :
    ahead (exchange π j hj) (j + 1) = insert (π ⟨j + 1, hj⟩) (ahead π j) := by
  have h := ahead_succ (exchange π j hj) ⟨j, by omega⟩
  simp only at h
  rw [h, exchange_fst, ahead_exchange π hj (by omega)]

/-- The payoffs of the other players do not change. -/
theorem greedy_exchange_of_ne (f : Finset ι → ℝ) (π : Fin (Fintype.card ι) ≃ ι) {j : ℕ}
    (hj : j + 1 < Fintype.card ι) {i : ι} (h1 : i ≠ π ⟨j, by omega⟩) (h2 : i ≠ π ⟨j + 1, hj⟩) :
    greedy f (exchange π j hj) i = greedy f π i := by
  have h3 : (π.symm i : ℕ) ≠ j := fun h => h1 (π.symm_apply_eq.1 (Fin.ext h))
  have h4 : (π.symm i : ℕ) ≠ j + 1 := fun h => h2 (π.symm_apply_eq.1 (Fin.ext h))
  rw [greedy, greedy, exchange_symm_of_ne π hj h1 h2, ahead_exchange π hj h4,
    ahead_exchange π hj (by omega)]

/-- The payoff after the exchange of the player who was at position `j + 1`. -/
theorem greedy_exchange_snd [DecidableEq ι] (f : Finset ι → ℝ) (π : Fin (Fintype.card ι) ≃ ι)
    {j : ℕ} (hj : j + 1 < Fintype.card ι) :
    greedy f (exchange π j hj) (π ⟨j + 1, hj⟩) =
      f (insert (π ⟨j + 1, hj⟩) (ahead π j)) - f (ahead π j) := by
  have h := greedy_apply f (exchange π j hj) ⟨j, by omega⟩
  simp only at h
  rw [exchange_fst, ahead_exchange_succ, ahead_exchange π hj (by omega)] at h
  exact h

/-- The payoff after the exchange of the player who was at position `j`. -/
theorem greedy_exchange_fst [DecidableEq ι] (f : Finset ι → ℝ) (π : Fin (Fintype.card ι) ≃ ι)
    {j : ℕ} (hj : j + 1 < Fintype.card ι) :
    greedy f (exchange π j hj) (π ⟨j, by omega⟩) =
      f (ahead π (j + 2)) - f (insert (π ⟨j + 1, hj⟩) (ahead π j)) := by
  have h := greedy_apply f (exchange π j hj) ⟨j + 1, hj⟩
  simp only at h
  rw [exchange_snd, ahead_exchange_succ, ahead_exchange π hj (by omega)] at h
  exact h

/-- The payoff that the exchange moves from the player at position `j + 1` to the player at
position `j`: a second difference of `f`, so it is not negative for a convex game. -/
def exchangeGain [DecidableEq ι] (f : Finset ι → ℝ) (π : Fin (Fintype.card ι) ≃ ι) (j : ℕ)
    (hj : j + 1 < Fintype.card ι) : ℝ :=
  f (ahead π (j + 2)) + f (ahead π j) - f (ahead π (j + 1)) -
    f (insert (π ⟨j + 1, hj⟩) (ahead π j))

/-- The player who moves back gains `exchangeGain`. -/
theorem greedy_exchange_fst_eq [DecidableEq ι] (f : Finset ι → ℝ)
    (π : Fin (Fintype.card ι) ≃ ι) {j : ℕ} (hj : j + 1 < Fintype.card ι) :
    greedy f (exchange π j hj) (π ⟨j, by omega⟩) =
      greedy f π (π ⟨j, by omega⟩) + exchangeGain f π j hj := by
  rw [greedy_exchange_fst, greedy_apply, exchangeGain]
  simp only
  ring

/-- The player who moves forward loses `exchangeGain`. -/
theorem greedy_exchange_snd_eq [DecidableEq ι] (f : Finset ι → ℝ)
    (π : Fin (Fintype.card ι) ≃ ι) {j : ℕ} (hj : j + 1 < Fintype.card ι) :
    greedy f (exchange π j hj) (π ⟨j + 1, hj⟩) =
      greedy f π (π ⟨j + 1, hj⟩) - exchangeGain f π j hj := by
  rw [greedy_exchange_snd, greedy_apply, exchangeGain]
  simp only [add_assoc, Nat.reduceAdd]
  ring

/-- For a supermodular function the gain from an exchange is not negative. -/
theorem exchangeGain_nonneg [DecidableEq ι] {f : Finset ι → ℝ} (h : SupermodularOn f Set.univ)
    (π : Fin (Fintype.card ι) ≃ ι) {j : ℕ} (hj : j + 1 < Fintype.card ι) :
    0 ≤ exchangeGain f π j hj := by
  have h1 := ahead_succ π ⟨j, by omega⟩
  have h2 := ahead_succ π ⟨j + 1, hj⟩
  have h3 := notMem_ahead π ⟨j + 1, hj⟩
  simp only [add_assoc, Nat.reduceAdd] at h1 h2 h3
  have h4 := supermodularOn_finset_iff_marginal.1 h (ahead_mono π (Nat.le_succ j)) _ h3
  rw [exchangeGain, h2]
  simp only [Nat.succ_eq_add_one] at h4
  linarith

end Topkis.ConvexGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Cooperative games, convex games and the core

Topkis, *Supermodularity and Complementarity*, Section 5.1 (pp. 208-210): what the text says about
convex games, subgames and the core.

* `claim_5_1_convex_iff_marginal`: a game is convex exactly when marginal values increase.
* `claim_5_1_convex_superadditive`: supermodular with `f ∅ = 0` implies superadditive.
* `restrictGame f N`, the function `S ↦ f (S ∩ N)`, turns statements about the subgame on `N` into
  statements about a game with all players (`mem_coreOn_of_mem_core_restrict`,
  `mem_core_restrict_of_mem_coreOn`).
* `core_convex`, `core_isCompact`: the core is a compact convex set, for every function `f`.
* `claim_5_1_large_core`: the remark on upper bounds for the payoffs.
* `claim_5_1_cost_game`, `claim_5_1_cost_game_cooperative`: cost games; the game `-c` is
  superadditive only if the cost function `c` is subadditive.
* `unanimityGame`, `squareGame`: instances of convex games, the second strictly supermodular.
* `majorityGame`, `claim_5_1_core_empty`: a cooperative game with an empty core.
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

variable {ι : Type*}

/-! ### Convex games -/

/-- **Topkis, p. 209** (from Theorem 2.6.1 and Corollary 2.6.1): a game is convex exactly when the
marginal value of every player increases with the coalition that the player joins. -/
theorem claim_5_1_convex_iff_marginal [DecidableEq ι] {f : Finset ι → ℝ} (h0 : f ∅ = 0) :
    IsConvexGame f ↔ ∀ i : ι, ∀ ⦃S T : Finset ι⦄, S ⊆ T → i ∉ T →
      f (insert i S) - f S ≤ f (insert i T) - f T :=
  ⟨fun h i _ _ hST hi => supermodularOn_finset_iff_marginal.1 h.supermodular hST i hi,
    fun h => ⟨h0, supermodularOn_finset_iff_marginal.2 fun _ _ hST i hi => h i hST hi⟩⟩

/-- **Topkis, p. 209**: a supermodular function with `f ∅ = 0` is superadditive, so a convex game is
a cooperative game. -/
theorem claim_5_1_convex_superadditive [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) :
    IsCooperativeGame f where
  empty := h.empty
  superadditive S T hST := by
    have h1 := h.supermodular (Set.mem_univ S) (Set.mem_univ T)
    have h2 : S ⊓ T = ∅ := Finset.disjoint_iff_inter_eq_empty.1 hST
    rw [h2, h.empty, add_zero] at h1
    exact h1

/-- The inequality of a convex game for unions and intersections of coalitions. -/
theorem convexGame_union_inter [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (S T : Finset ι) : f S + f T ≤ f (S ∪ T) + f (S ∩ T) :=
  h.supermodular (Set.mem_univ S) (Set.mem_univ T)

/-! ### Subgames -/

/-- The subgame on `N`, as a function of all coalitions: the players outside `N` contribute
nothing. -/
def restrictGame [DecidableEq ι] (f : Finset ι → ℝ) (N S : Finset ι) : ℝ :=
  f (S ∩ N)

/-- **Topkis, p. 208**: a subgame of a cooperative game is a cooperative game. -/
theorem claim_5_1_subgame [DecidableEq ι] {f : Finset ι → ℝ} (h : IsCooperativeGame f)
    (N : Finset ι) : IsCooperativeGame (restrictGame f N) where
  empty := by simp [restrictGame, h.empty]
  superadditive S T hST := by
    simp only [restrictGame, Finset.union_inter_distrib_right]
    exact h.superadditive _ _ (hST.mono Finset.inter_subset_left Finset.inter_subset_left)

/-- **Topkis, p. 220** (proof of Theorem 5.2.6): a subgame of a convex game is a convex game. -/
theorem claim_5_2_subgame_convex [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (N : Finset ι) : IsConvexGame (restrictGame f N) where
  empty := by simp [restrictGame, h.empty]
  supermodular S _ T _ := by
    change f (S ∩ N) + f (T ∩ N) ≤ f ((S ∪ T) ∩ N) + f ((S ∩ T) ∩ N)
    rw [Finset.union_inter_distrib_right, Finset.inter_inter_distrib_right]
    exact convexGame_union_inter h _ _

variable [Fintype ι]

/-- Membership in the core. -/
theorem mem_core {f : Finset ι → ℝ} {y : ι → ℝ} :
    y ∈ core f ↔ ∑ i, y i = f Finset.univ ∧ ∀ S : Finset ι, f S ≤ ∑ i ∈ S, y i :=
  ⟨fun h => ⟨h.1, fun S => h.2 S (Finset.subset_univ S)⟩, fun h => ⟨h.1, fun S _ => h.2 S⟩⟩

/-- A payoff vector in the core of `S ↦ f (S ∩ N)` is in the core of the subgame on `N`. -/
theorem mem_coreOn_of_mem_core_restrict [DecidableEq ι] {f : Finset ι → ℝ} (h0 : f ∅ = 0)
    {N : Finset ι} {y : ι → ℝ} (h : y ∈ core (restrictGame f N)) : y ∈ coreOn f N := by
  rw [mem_core] at h
  obtain ⟨h1, h2⟩ := h
  have hacc : AcceptableOn f N y := fun S hS => by
    have := h2 S
    rwa [restrictGame, Finset.inter_eq_left.2 hS] at this
  refine ⟨le_antisymm ?_ (hacc N subset_rfl), hacc⟩
  have h3 := h2 Nᶜ
  have h4 := Finset.sum_add_sum_compl N y
  simp only [restrictGame, Finset.univ_inter] at h1
  rw [restrictGame, Finset.inter_comm, Finset.inter_compl, h0] at h3
  linarith

/-- A payoff vector in the core of the subgame on `N`, with payoff `0` for the other players, is in
the core of `S ↦ f (S ∩ N)`. -/
theorem mem_core_restrict_of_mem_coreOn [DecidableEq ι] {f : Finset ι → ℝ} {N : Finset ι}
    {y : ι → ℝ} (h : y ∈ coreOn f N) :
    (fun i => if i ∈ N then y i else 0) ∈ core (restrictGame f N) := by
  rw [mem_core]
  refine ⟨?_, fun S => ?_⟩
  · simp only [restrictGame, Finset.univ_inter, Finset.sum_ite_mem]
    exact h.1
  · rw [Finset.sum_ite_mem]
    exact h.2 _ Finset.inter_subset_right

/-! ### The core as a compact convex set -/

/-- The core is convex. -/
theorem core_convex (f : Finset ι → ℝ) : Convex ℝ (core f) := by
  intro x hx y hy a b ha hb hab
  rw [mem_core] at hx hy ⊢
  have hs : ∀ S : Finset ι,
      ∑ i ∈ S, (a • x + b • y) i = a * ∑ i ∈ S, x i + b * ∑ i ∈ S, y i := fun S => by
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  refine ⟨?_, fun S => ?_⟩
  · rw [hs, hx.1, hy.1, ← add_mul, hab, one_mul]
  · rw [hs]
    calc f S = a * f S + b * f S := by rw [← add_mul, hab, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hx.2 S) ha)
        (mul_le_mul_of_nonneg_left (hy.2 S) hb)

/-- The core is closed. -/
theorem core_isClosed (f : Finset ι → ℝ) : IsClosed (core f) := by
  have h : core f = {y | ∑ i, y i = f Finset.univ} ∩ ⋂ S : Finset ι, {y | f S ≤ ∑ i ∈ S, y i} := by
    ext y
    simp only [mem_core, Set.mem_inter_iff, Set.mem_iInter]
    rfl
  rw [h]
  exact (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_iInter fun S => isClosed_le continuous_const (by fun_prop))

/-- In the core each player receives at least the value of the player alone and at most the marginal
value to the coalition of all others. -/
theorem core_bounds [DecidableEq ι] {f : Finset ι → ℝ} {y : ι → ℝ} (h : y ∈ core f) (i : ι) :
    f {i} ≤ y i ∧ y i ≤ f Finset.univ - f (Finset.univ.erase i) := by
  rw [mem_core] at h
  have h1 := h.2 {i}
  have h2 := h.2 (Finset.univ.erase i)
  have h3 := Finset.add_sum_erase Finset.univ y (Finset.mem_univ i)
  rw [Finset.sum_singleton] at h1
  exact ⟨h1, by linarith [h.1]⟩

/-- The core is compact. -/
theorem core_isCompact (f : Finset ι → ℝ) : IsCompact (core f) := by
  classical
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := fun i => f {i})
    (b := fun i => f Finset.univ - f (Finset.univ.erase i))) (core_isClosed f) fun y hy => ?_
  exact ⟨fun i => (core_bounds hy i).1, fun i => (core_bounds hy i).2⟩

omit [Fintype ι] in
/-- **Topkis, p. 209**: when the payoffs may not exceed `y`, no such vector of the core exists if
`y` is not acceptable; and one exists for all acceptable `y` exactly when the core is large. -/
theorem claim_5_1_large_core (f : Finset ι → ℝ) (N : Finset ι) :
    (∀ y, ¬ AcceptableOn f N y → ¬ ∃ z ∈ coreOn f N, ∀ i ∈ N, z i ≤ y i) ∧
      ((∀ y, AcceptableOn f N y → ∃ z ∈ coreOn f N, ∀ i ∈ N, z i ≤ y i) ↔ LargeCoreOn f N) := by
  refine ⟨fun y hy ⟨z, hz, hzy⟩ => hy fun S hS => ?_, Iff.rfl⟩
  exact (hz.2 S hS).trans (Finset.sum_le_sum fun i hi => hzy i (hS hi))

/-- **Topkis, p. 209**: the cost game with cost function `c` is the cooperative game `-c`. A vector
`y` is in the core of `-c` exactly when the cost shares `-y` add up to the total cost and charge no
coalition more than its own cost; the game `-c` is convex exactly when `c` is submodular. -/
theorem claim_5_1_cost_game [DecidableEq ι] {c : Finset ι → ℝ} (h0 : c ∅ = 0) :
    (∀ x : ι → ℝ, (fun i => -x i) ∈ core (fun S => -c S) ↔
      ∑ i, x i = c Finset.univ ∧ ∀ S : Finset ι, ∑ i ∈ S, x i ≤ c S) ∧
      (IsConvexGame (fun S => -c S) ↔ SubmodularOn c Set.univ) := by
  refine ⟨fun x => ?_, fun h => h.supermodular, fun h => ⟨by simp [h0], h⟩⟩
  rw [mem_core]
  simp only [Finset.sum_neg_distrib, neg_inj, neg_le_neg_iff]

omit [Fintype ι] in
/-- The game `-c` of a cost function `c` is a cooperative game in the sense of p. 208 exactly when
`c ∅ = 0` and `c` is subadditive. The book assumes only `c ∅ = 0`. -/
theorem claim_5_1_cost_game_cooperative [DecidableEq ι] {c : Finset ι → ℝ} :
    IsCooperativeGame (fun S => -c S) ↔
      c ∅ = 0 ∧ ∀ S T : Finset ι, Disjoint S T → c (S ∪ T) ≤ c S + c T := by
  constructor
  · exact fun h => ⟨neg_eq_zero.1 h.empty, fun S T hST => by
      linarith [h.superadditive S T hST]⟩
  · exact fun h => ⟨neg_eq_zero.2 h.1, fun S T hST => by linarith [h.2 S T hST]⟩

/-! ### Instances -/

omit [Fintype ι] in
/-- The unanimity game of a coalition `R`: a coalition earns `1` when it contains `R`. -/
noncomputable def unanimityGame [DecidableEq ι] (R S : Finset ι) : ℝ :=
  if R ⊆ S then 1 else 0

omit [Fintype ι] in
/-- Nonnegative multiples of the unanimity game of a nonempty coalition are convex games. -/
theorem unanimityGame_isConvexGame [DecidableEq ι] {R : Finset ι} (hR : R.Nonempty) {c : ℝ}
    (hc : 0 ≤ c) : IsConvexGame fun S => c * unanimityGame R S where
  empty := by simp [unanimityGame, hR.ne_empty]
  supermodular S _ T _ := by
    change c * unanimityGame R S + c * unanimityGame R T ≤
      c * unanimityGame R (S ∪ T) + c * unanimityGame R (S ∩ T)
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hc
    simp only [unanimityGame, Finset.subset_inter_iff]
    by_cases h1 : R ⊆ S <;> by_cases h2 : R ⊆ T
    · simp [h1, h2, h1.trans Finset.subset_union_left]
    · simp [h1, h2, h1.trans Finset.subset_union_left]
    · simp [h1, h2, h2.trans Finset.subset_union_right]
    · simp only [h1, h2, ↓reduceIte, and_self, add_zero]
      split_ifs <;> norm_num

omit [Fintype ι] in
/-- The game in which a coalition earns the square of its size. -/
def squareGame (S : Finset ι) : ℝ :=
  (S.card : ℝ) ^ 2

omit [Fintype ι] in
/-- An instance: `S ↦ |S|²` is a strictly supermodular convex game, for any players. -/
theorem squareGame_isConvexGame [DecidableEq ι] :
    IsConvexGame (squareGame (ι := ι)) ∧ StrictSupermodularOn (squareGame (ι := ι)) Set.univ := by
  have key : ∀ S T : Finset ι, squareGame (S ∪ T) + squareGame (S ∩ T) -
      squareGame S - squareGame T = 2 * ((S \ T).card : ℝ) * ((T \ S).card : ℝ) := by
    intro S T
    have h1 : ((S ∪ T).card : ℝ) = (S ∩ T).card + (S \ T).card + (T \ S).card := by
      have e1 := Finset.card_union_add_card_inter S T
      have e2 := Finset.card_sdiff_add_card_inter S T
      have e3 := Finset.card_sdiff_add_card_inter T S
      rw [Finset.inter_comm T S] at e3
      exact_mod_cast (by omega : (S ∪ T).card = (S ∩ T).card + (S \ T).card + (T \ S).card)
    have h2 : (S.card : ℝ) = (S ∩ T).card + (S \ T).card := by
      rw [← Finset.card_sdiff_add_card_inter S T]; push_cast; ring
    have h3 : (T.card : ℝ) = (S ∩ T).card + (T \ S).card := by
      rw [← Finset.card_sdiff_add_card_inter T S, Finset.inter_comm T S]; push_cast; ring
    simp only [squareGame, h1, h2, h3]
    ring
  refine ⟨⟨by simp [squareGame], fun S _ T _ => ?_⟩, fun S _ T _ hST hTS => ?_⟩
  · have : (0 : ℝ) ≤ 2 * ((S \ T).card : ℝ) * ((T \ S).card : ℝ) := by positivity
    change _ ≤ squareGame (S ∪ T) + squareGame (S ∩ T)
    linarith [key S T]
  · have h1 : 0 < (S \ T).card := Finset.card_pos.2 (Finset.sdiff_nonempty.2 hST)
    have h2 : 0 < (T \ S).card := Finset.card_pos.2 (Finset.sdiff_nonempty.2 hTS)
    have : (0 : ℝ) < 2 * ((S \ T).card : ℝ) * ((T \ S).card : ℝ) := by positivity
    change _ < squareGame (S ∪ T) + squareGame (S ∩ T)
    linarith [key S T]

/-- **Topkis, p. 209**, as printed: for every cost function with `c ∅ = 0` the pair `(N, -c)` would
be a cooperative game. This is false: for `c S = |S|²` with two players `-c` is not
superadditive. -/
theorem claim_5_1_cost_game_printed_false :
    ¬ ∀ c : Finset (Fin 2) → ℝ, c ∅ = 0 → IsCooperativeGame fun S => -c S := by
  intro h
  have h1 := (claim_5_1_cost_game_cooperative.1 (h squareGame (by simp [squareGame]))).2 {0} {1}
    (by decide)
  have h2 : (({0} : Finset (Fin 2)) ∪ {1}).card = 2 := by decide
  simp only [squareGame, h2, Finset.card_singleton] at h1
  norm_num at h1

/-- The majority game with three players: a coalition earns `1` when it has two members. -/
def majorityGame (S : Finset (Fin 3)) : ℝ :=
  ((if 2 ≤ S.card then 1 else 0 : ℕ) : ℝ)

/-- **Topkis, p. 209**: the core of a cooperative game can be empty. -/
theorem claim_5_1_core_empty : IsCooperativeGame majorityGame ∧ core majorityGame = ∅ := by
  refine ⟨⟨by simp [majorityGame], fun S T hST => ?_⟩, Set.eq_empty_of_forall_notMem fun y hy => ?_⟩
  · have h : ∀ S T : Finset (Fin 3), Disjoint S T →
        (if 2 ≤ S.card then 1 else 0 : ℕ) + (if 2 ≤ T.card then 1 else 0 : ℕ) ≤
          (if 2 ≤ (S ∪ T).card then 1 else 0 : ℕ) := by decide
    simp only [majorityGame]
    exact_mod_cast h S T hST
  · rw [mem_core] at hy
    have h0 := hy.1
    have h1 := hy.2 {0, 1}
    have h2 := hy.2 {0, 2}
    have h3 := hy.2 {1, 2}
    simp [majorityGame, Fin.sum_univ_three] at h0 h1 h2 h3
    linarith

end Topkis.ConvexGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The core and the greedy algorithm

Topkis, *Supermodularity and Complementarity*, Section 5.2.1 (pp. 211-217).

* Theorem 5.2.1(a), (b): the greedy payoffs of a convex game are in the core. Part (c), on the
  Shapley value, is in `ShapleyValue`.
* Lemma 5.2.1: the first `j` players receive `f (ahead π j)`; the greedy payoffs maximize the total
  payoff of all sets of last players, and maximize lexicographically.
* Lemma 5.2.2: strict supermodularity holds exactly when the greedy payoff vectors of different
  permutations are different.
* Theorem 5.2.2: the greedy algorithm solves lexicographic linear programs over the core.
  `core_weighted_max` is the general form, with weights in an ordered real vector space.
* Theorem 5.2.3: a game with all greedy payoff vectors in the core is convex.
* `claim_5_2_least_payoff` (p. 218): `f S` is the smallest payoff of `S` from the core.

Lexicographic order: `toLex` on `Fin m → ℝ`, where the first coordinate that differs decides.
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

variable {ι : Type*} [Fintype ι]

/-! ### Theorem 5.2.1 -/

/-- For a supermodular function the greedy payoffs of a coalition are at least its value. -/
theorem greedy_acceptable [DecidableEq ι] {f : Finset ι → ℝ} (h : SupermodularOn f Set.univ)
    (π : Fin (Fintype.card ι) ≃ ι) (S : Finset ι) : f S - f ∅ ≤ ∑ i ∈ S, greedy f π i := by
  have key : ∀ j, j ≤ Fintype.card ι →
      f (S ∩ ahead π j) - f ∅ ≤ ∑ i ∈ S ∩ ahead π j, greedy f π i := by
    intro j
    induction j with
    | zero => simp [ahead_zero]
    | succ j ih =>
      intro hj
      have ih := ih (by omega)
      have h1 := ahead_succ π ⟨j, hj⟩
      have h2 := notMem_ahead π ⟨j, hj⟩
      have h3 := greedy_apply f π ⟨j, hj⟩
      simp only at h1 h2 h3
      rw [h1] at h3 ⊢
      by_cases hS : π ⟨j, hj⟩ ∈ S
      · have h4 := supermodularOn_finset_iff_marginal.1 h
          (Finset.inter_subset_right (s₁ := S) (s₂ := ahead π j)) _ h2
        rw [Finset.inter_insert_of_mem hS,
          Finset.sum_insert (fun h => h2 (Finset.mem_inter.1 h).2)]
        linarith
      · rwa [Finset.inter_insert_of_notMem hS]
  simpa [ahead_card] using key _ le_rfl

/-- **Theorem 5.2.1(a)** (Topkis, p. 211): in a convex game the greedy payoff vector of each
permutation of the players is in the core. -/
theorem theorem_5_2_1_a [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (π : Fin (Fintype.card ι) ≃ ι) : greedy f π ∈ core f := by
  rw [mem_core]
  refine ⟨by rw [greedy_sum_univ, h.empty, sub_zero], fun S => ?_⟩
  have := greedy_acceptable h.supermodular π S
  rwa [h.empty, sub_zero] at this

/-- **Theorem 5.2.1(b)** (Topkis, p. 211): the core of a convex game is nonempty. -/
theorem theorem_5_2_1_b [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) :
    (core f).Nonempty :=
  ⟨_, theorem_5_2_1_a h (Fintype.equivFin ι).symm⟩

/-! ### Lemma 5.2.1 -/

/-- **Lemma 5.2.1(a)** (Topkis, p. 213): the first `j` players receive exactly `f (ahead π j)`. This
only uses `f ∅ = 0`. -/
theorem lemma_5_2_1_a {f : Finset ι → ℝ} (h0 : f ∅ = 0) (π : Fin (Fintype.card ι) ≃ ι) {j : ℕ}
    (hj : j ≤ Fintype.card ι) : ∑ i ∈ ahead π j, greedy f π i = f (ahead π j) := by
  rw [greedy_sum_ahead f π hj, h0, sub_zero]

/-- A payoff vector of the core gives the first `j` players at least their greedy payoffs. -/
theorem greedy_sum_ahead_le {f : Finset ι → ℝ} (h0 : f ∅ = 0) (π : Fin (Fintype.card ι) ≃ ι)
    {j : ℕ} (hj : j ≤ Fintype.card ι) {y : ι → ℝ} (hy : y ∈ core f) :
    ∑ i ∈ ahead π j, greedy f π i ≤ ∑ i ∈ ahead π j, y i := by
  rw [lemma_5_2_1_a h0 π hj]
  exact (mem_core.1 hy).2 _

/-- **Lemma 5.2.1(b)** (Topkis, p. 213): the greedy payoff vector is in the core and maximizes, for
all `j` at the same time, the total payoff of the players after the first `j`. -/
theorem lemma_5_2_1_b [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (π : Fin (Fintype.card ι) ≃ ι) :
    ∀ j ≤ Fintype.card ι, greedy f π ∈ argmaxOn (fun y => ∑ i ∈ (ahead π j)ᶜ, y i) (core f) := by
  refine fun j hj => ⟨theorem_5_2_1_a h π, fun y hy => ?_⟩
  have h1 := greedy_sum_ahead_le h.empty π hj hy
  have h2 := Finset.sum_add_sum_compl (ahead π j) y
  have h3 := Finset.sum_add_sum_compl (ahead π j) (greedy f π)
  have h4 := (mem_core.1 (theorem_5_2_1_a h π)).1
  have h5 := (mem_core.1 hy).1
  change ∑ i ∈ (ahead π j)ᶜ, y i ≤ ∑ i ∈ (ahead π j)ᶜ, greedy f π i
  linarith

/-- **Lemma 5.2.1(c)** (Topkis, p. 213), strict form: every other vector of the core is strictly
below the greedy payoff vector in the lexicographic order of `(y_{π(n)}, …, y_{π(1)})`. -/
theorem lemma_5_2_1_c_strict [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (π : Fin (Fintype.card ι) ≃ ι) {y : ι → ℝ} (hy : y ∈ core f) (hne : y ≠ greedy f π) :
    toLex (fun j => y (π (Fin.rev j))) < toLex fun j => greedy f π (π (Fin.rev j)) := by
  rcases lt_trichotomy (toLex fun j => y (π (Fin.rev j)))
    (toLex fun j => greedy f π (π (Fin.rev j))) with h1 | h1 | h1
  · exact h1
  · refine absurd (funext fun i => ?_) hne
    have := congrFun (toLex.injective h1) (Fin.rev (π.symm i))
    simpa using this
  · exfalso
    obtain ⟨k, hk, hlt⟩ := h1
    simp only [Pi.toLex_apply] at hk hlt
    have h2 := (lemma_5_2_1_b h π (Fin.rev k) (Fin.rev k).2.le).2 y hy
    refine absurd h2 (not_le.2 (Finset.sum_lt_sum (fun i hi => ?_) ⟨π (Fin.rev k), ?_, hlt⟩))
    · rw [Finset.mem_compl, mem_ahead, not_lt] at hi
      rcases hi.eq_or_lt with h3 | h3
      · have : i = π (Fin.rev k) := by rw [← Equiv.symm_apply_eq]; exact Fin.ext h3.symm
        rw [this]; exact hlt.le
      · have h4 := hk (Fin.rev (π.symm i)) (by
          rw [Fin.lt_def]
          have := Fin.val_rev k
          have := Fin.val_rev (π.symm i)
          omega)
        simp only [Fin.rev_rev, Equiv.apply_symm_apply] at h4
        exact h4.le
    · rw [Finset.mem_compl]; exact notMem_ahead π _

/-- **Lemma 5.2.1(c)** (Topkis, p. 213): the greedy payoff vector is in the core and maximizes
lexicographically `(y_{π(n)}, y_{π(n-1)}, …, y_{π(1)})` over the core. -/
theorem lemma_5_2_1_c [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (π : Fin (Fintype.card ι) ≃ ι) :
    greedy f π ∈ argmaxOn (fun y => toLex fun j => y (π (Fin.rev j))) (core f) := by
  refine ⟨theorem_5_2_1_a h π, fun y hy => ?_⟩
  by_cases hne : y = greedy f π
  · rw [hne]
  · exact (lemma_5_2_1_c_strict h π hy hne).le

/-- **Topkis, p. 218**: in a convex game `f S` is the greatest lower bound of the payoff of the
coalition `S` over the core, and it is attained. -/
theorem claim_5_2_least_payoff [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (S : Finset ι) : IsLeast ((fun y => ∑ i ∈ S, y i) '' core f) (f S) := by
  obtain ⟨π, hπ⟩ := exists_perm_ahead_eq S
  refine ⟨⟨greedy f π, theorem_5_2_1_a h π, ?_⟩, ?_⟩
  · have := lemma_5_2_1_a h.empty π (Finset.card_le_univ S)
    rwa [hπ] at this
  · rintro _ ⟨y, hy, rfl⟩
    exact (mem_core.1 hy).2 S

/-! ### Lemma 5.2.2 -/

omit [Fintype ι] in
/-- A supermodular set function is strictly supermodular when adding two different players to a
coalition always has a strictly positive second difference. -/
theorem strictSupermodularOn_finset_of_pair [DecidableEq ι] {f : Finset ι → ℝ}
    (h : SupermodularOn f Set.univ)
    (hs : ∀ (A : Finset ι) (i j : ι), i ≠ j → i ∉ A → j ∉ A →
      f (insert i A) + f (insert j A) ≠ f (insert i (insert j A)) + f A) :
    StrictSupermodularOn f Set.univ := by
  intro S _ T _ hST hTS
  obtain ⟨i, hiS, hiT⟩ := Finset.not_subset.1 hST
  obtain ⟨j, hjT, hjS⟩ := Finset.not_subset.1 hTS
  change f S + f T < f (S ∪ T) + f (S ∩ T)
  have hij : i ≠ j := fun e => hiT (e ▸ hjT)
  have hiA : i ∉ S ∩ T := fun h => hiT (Finset.mem_inter.1 h).2
  have hjA : j ∉ S ∩ T := fun h => hjS (Finset.mem_inter.1 h).1
  have h1 := lt_of_le_of_ne (supermodularOn_finset_iff_pair.1 h (S ∩ T) i j hij hiA hjA)
    (hs (S ∩ T) i j hij hiA hjA)
  have h2 := supermodularOn_finset_iff_marginal.1 h
    (Finset.insert_subset hjT (Finset.inter_subset_right (s₁ := S))) i hiT
  have h3 : f S + f (insert i T) ≤ f (S ∪ insert i T) + f (S ∩ insert i T) :=
    h (Set.mem_univ S) (Set.mem_univ (insert i T))
  rw [Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_union_left T hiS),
    Finset.inter_insert_of_mem hiS] at h3
  linarith

/-- **Lemma 5.2.2** (Topkis, p. 214): the characteristic function of a convex game is strictly
supermodular exactly when different permutations of the players have different greedy payoff
vectors. -/
theorem lemma_5_2_2 [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) :
    StrictSupermodularOn f Set.univ ↔
      Function.Injective fun π : Fin (Fintype.card ι) ≃ ι => greedy f π := by
  constructor
  · intro hs π ρ hπρ
    simp only at hπρ
    refine perm_ext_ahead fun j => ?_
    rcases le_or_gt j (Fintype.card ι) with hj | hj
    · have hy := (mem_core.1 (theorem_5_2_1_a h π)).2
      have h1 := lemma_5_2_1_a h.empty π hj
      have h2 := lemma_5_2_1_a h.empty ρ hj
      rw [← hπρ] at h2
      have hcard : (ahead π j).card = (ahead ρ j).card := by rw [card_ahead π hj, card_ahead ρ hj]
      by_cases hle : ahead π j ⊆ ahead ρ j
      · exact Finset.eq_of_subset_of_card_le hle hcard.ge
      by_cases hge : ahead ρ j ⊆ ahead π j
      · exact (Finset.eq_of_subset_of_card_le hge hcard.le).symm
      have h3 : f (ahead π j) + f (ahead ρ j) <
          f (ahead π j ∪ ahead ρ j) + f (ahead π j ∩ ahead ρ j) :=
        hs (Set.mem_univ _) (Set.mem_univ _) hle hge
      have h4 := Finset.sum_union_inter (s₁ := ahead π j) (s₂ := ahead ρ j) (f := greedy f π)
      linarith [hy (ahead π j ∪ ahead ρ j), hy (ahead π j ∩ ahead ρ j)]
    · have e : ∀ σ : Fin (Fintype.card ι) ≃ ι, ahead σ j = Finset.univ := fun σ =>
        Finset.univ_subset_iff.1 (ahead_card σ ▸ ahead_mono σ hj.le)
      rw [e, e]
  · intro hinj
    refine strictSupermodularOn_finset_of_pair h.supermodular fun A i k hik hi hk heq => ?_
    obtain ⟨π, h1, h2, h3⟩ := exists_perm_of_subset (Finset.subset_insert i A)
      (Finset.subset_insert k (insert i A))
    have hk' : k ∉ insert i A := by simp [hk, hik.symm]
    rw [Finset.card_insert_of_notMem hi] at h2
    rw [Finset.card_insert_of_notMem hk', Finset.card_insert_of_notMem hi] at h3
    have hj : A.card + 1 < Fintype.card ι := by
      have := Finset.card_le_univ (insert k (insert i A))
      rw [Finset.card_insert_of_notMem hk', Finset.card_insert_of_notMem hi] at this
      omega
    have h4 := ahead_succ π ⟨A.card, by omega⟩
    have h5 := ahead_succ π ⟨A.card + 1, hj⟩
    simp only at h4 h5
    have hp1 : π ⟨A.card, by omega⟩ = i := by
      have hm : π ⟨A.card, by omega⟩ ∈ insert i A := by
        rw [← h2, h4]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.1 hm with h6 | h6
      · exact h6
      · refine absurd ?_ (notMem_ahead π ⟨A.card, by omega⟩)
        simpa only [h1] using h6
    have hp2 : π ⟨A.card + 1, hj⟩ = k := by
      have hm : π ⟨A.card + 1, hj⟩ ∈ insert k (insert i A) := by
        rw [← h3, h5]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.1 hm with h6 | h6
      · exact h6
      · refine absurd ?_ (notMem_ahead π ⟨A.card + 1, hj⟩)
        simpa only [h2] using h6
    have hgain : exchangeGain f π A.card hj = 0 := by
      rw [exchangeGain, hp2, h1, h2, h3, Finset.insert_comm k i A]
      linarith
    have hsame : greedy f (exchange π A.card hj) = greedy f π := by
      funext l
      by_cases hl1 : l = π ⟨A.card, by omega⟩
      · rw [hl1, greedy_exchange_fst_eq f π hj, hgain, add_zero]
      by_cases hl2 : l = π ⟨A.card + 1, hj⟩
      · rw [hl2, greedy_exchange_snd_eq f π hj, hgain, sub_zero]
      · exact greedy_exchange_of_ne f π hj hl1 hl2
    have h7 := exchange_fst π hj
    rw [hinj hsame, hp1, hp2] at h7
    exact hik h7

/-! ### Summation by parts -/

/-- Summation by parts for weights in an ordered real vector space: with decreasing weights and
partial sums `≥ 0`, the weighted sum is at least the last weight times the whole sum. -/
theorem abel_partial_sums {E : Type*} [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] {a : ℕ → E} {d : ℕ → ℝ} {n : ℕ}
    (ha : ∀ j, j + 1 < n → a (j + 1) ≤ a j)
    (hd : ∀ k ≤ n, 0 ≤ ∑ i ∈ Finset.range k, d i) (k : ℕ) (hk : k < n) :
    (∑ i ∈ Finset.range (k + 1), d i) • a k ≤ ∑ i ∈ Finset.range (k + 1), d i • a i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun i => d i • a i), add_smul]
    refine add_le_add ((smul_le_smul_of_nonneg_left (ha k hk) (hd (k + 1) hk.le)).trans
      (ih (by omega))) le_rfl

/-- If the players are sorted by decreasing weight and `x` has nonnegative sums over the first
players, then the weighted sum of `x` is not negative, provided that `x` sums to `0` or the weights
are not negative. -/
theorem perm_weighted_sum_nonneg {E : Type*} [AddCommGroup E] [PartialOrder E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] {π : Fin (Fintype.card ι) ≃ ι}
    {r : ι → E} {x : ι → ℝ} (hr : Antitone fun j => r (π j))
    (hx : ∀ j ≤ Fintype.card ι, 0 ≤ ∑ i ∈ ahead π j, x i)
    (h : ∑ i, x i = 0 ∨ ∀ i, 0 ≤ r i) : 0 ≤ ∑ i, x i • r i := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hn | hn
  · have := Fintype.card_eq_zero_iff.1 hn
    simp
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hn).symm⟩
  have hsum := sum_ahead_eq x π le_rfl
  have hsum' := sum_ahead_eq (fun i => x i • r i) π le_rfl
  rw [ahead_card] at hsum hsum'
  let a : ℕ → E := fun k => if h : k < Fintype.card ι then r (π ⟨k, h⟩) else 0
  let d : ℕ → ℝ := fun k => if h : k < Fintype.card ι then x (π ⟨k, h⟩) else 0
  have hterm : ∀ k, (if h : k < Fintype.card ι then x (π ⟨k, h⟩) • r (π ⟨k, h⟩) else 0) =
      d k • a k := fun k => by
    simp only [a, d]
    split_ifs <;> simp
  have key := abel_partial_sums (a := a) (d := d) (n := Fintype.card ι) (fun j hj => by
    simp only [a, hj, (by omega : j < Fintype.card ι), ↓reduceDIte]
    exact hr (Fin.mk_le_mk.2 (Nat.le_succ j))) (fun k hk => by
      rw [← sum_ahead_eq x π hk]; exact hx k hk) m (by omega)
  rw [← hm, ← hsum] at key
  rw [hsum', Finset.sum_congr rfl fun k _ => hterm k]
  refine le_trans ?_ key
  rcases h with h | h
  · rw [h, zero_smul]
  · refine smul_nonneg ?_ ?_
    · have := hx _ le_rfl
      rwa [ahead_card] at this
    · simp only [a, hm, Nat.lt_succ_self, ↓reduceDIte]
      exact h _

/-! ### Theorem 5.2.2 -/

/-- The greedy payoff vector maximizes `∑ yᵢ • rᵢ` over the core when the weights `rᵢ`, in an
ordered real vector space, increase along the permutation. -/
theorem core_weighted_max {E : Type*} [AddCommGroup E] [PartialOrder E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] {f : Finset ι → ℝ} (h0 : f ∅ = 0)
    {π : Fin (Fintype.card ι) ≃ ι} {r : ι → E} (hr : Monotone fun j => r (π j)) {y : ι → ℝ}
    (hy : y ∈ core f) : ∑ i, y i • r i ≤ ∑ i, greedy f π i • r i := by
  have h1 := perm_weighted_sum_nonneg (π := π) (r := fun i => -r i)
    (x := fun i => y i - greedy f π i) (fun j k hjk => neg_le_neg (hr hjk))
    (fun j hj => by
      rw [Finset.sum_sub_distrib]
      exact sub_nonneg.2 (greedy_sum_ahead_le h0 π hj hy))
    (Or.inl (by
      rw [Finset.sum_sub_distrib, greedy_sum_univ, h0, (mem_core.1 hy).1]; ring))
  have h2 : ∑ i, (y i - greedy f π i) • -r i =
      ∑ i, greedy f π i • r i - ∑ i, y i • r i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by module
  rw [h2] at h1
  exact sub_nonneg.1 h1

/-- Every linear function on the core of a convex game is maximized by the greedy payoffs of any
permutation that lists the players by increasing coefficient, and there is such a permutation
(Topkis, p. 215). -/
theorem claim_5_2_linear_max [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (c : ι → ℝ) : (∀ π : Fin (Fintype.card ι) ≃ ι, (Monotone fun j => c (π j)) →
      greedy f π ∈ argmaxOn (fun y => ∑ i, c i * y i) (core f)) ∧
      ∃ π : Fin (Fintype.card ι) ≃ ι,
        greedy f π ∈ argmaxOn (fun y => ∑ i, c i * y i) (core f) := by
  have key : ∀ π : Fin (Fintype.card ι) ≃ ι, (Monotone fun j => c (π j)) →
      greedy f π ∈ argmaxOn (fun y => ∑ i, c i * y i) (core f) := fun π hπ =>
    ⟨theorem_5_2_1_a h π, fun y hy => by
      simpa only [smul_eq_mul, mul_comm] using core_weighted_max h.empty hπ hy⟩
  obtain ⟨π, hπ⟩ := exists_perm_monotone c
  exact ⟨key, π, key π hπ⟩

/-- In the lexicographic order of `Fin m → ℝ` multiplication by a number `≥ 0` is monotone. -/
theorem lex_posSMulMono (m : ℕ) : PosSMulMono ℝ (Lex (Fin m → ℝ)) where
  smul_le_smul_of_nonneg_left := by
    intro c hc x y hxy
    rcases hc.eq_or_lt with rfl | hc
    · simp
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · obtain ⟨k, hk, hk'⟩ := hlt
      exact le_of_lt ⟨k, fun j hj => congrArg (c * ·) (hk j hj), mul_lt_mul_of_pos_left hk' hc⟩

/-- A list of linear functions, as a combination of the coefficient lists of the players. -/
theorem toLex_linear_eq {m : ℕ} (r : Fin m → ι → ℝ) (y : ι → ℝ) :
    toLex (fun k => ∑ i, r k i * y i) = ∑ i, y i • toLex fun k => r k i := by
  have : (fun k => ∑ i, r k i * y i) = ∑ i, y i • fun k => r k i := by
    funext k
    simp [Finset.sum_apply, mul_comm]
  rw [this]
  rfl

/-- **Topkis, p. 216**: for every list of coefficients there is a permutation of the players with
`r^{π(1)} ≤ r^{π(2)} ≤ … ≤ r^{π(n)}` in the lexicographic order. -/
theorem claim_5_2_exists_lex_permutation {m : ℕ} (r : Fin m → ι → ℝ) :
    ∃ π : Fin (Fintype.card ι) ≃ ι, Monotone fun j => toLex fun k => r k (π j) :=
  exists_perm_monotone fun i => toLex fun k => r k i

/-- **Theorem 5.2.2** (Topkis, p. 216): if `r^{π(1)} ≤ r^{π(2)} ≤ … ≤ r^{π(n)}` in the lexicographic
order, where `r^i = (r^{(1)}_i, …, r^{(m)}_i)`, then the greedy payoff vector of `π` is in the core
of the convex game and lexicographically maximizes `(r^{(1)} · y, …, r^{(m)} · y)` over the core. -/
theorem theorem_5_2_2 [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) {m : ℕ}
    (r : Fin m → ι → ℝ) {π : Fin (Fintype.card ι) ≃ ι}
    (hπ : Monotone fun j => toLex fun k => r k (π j)) :
    greedy f π ∈ argmaxOn (fun y => toLex fun k => ∑ i, r k i * y i) (core f) := by
  refine ⟨theorem_5_2_1_a h π, fun y hy => ?_⟩
  have := lex_posSMulMono m
  simp only [toLex_linear_eq]
  exact core_weighted_max h.empty (r := fun i => toLex fun k => r k i) hπ hy

/-! ### Theorem 5.2.3 -/

/-- **Theorem 5.2.3** (Topkis, p. 216): if the greedy payoff vector of each permutation of the
players is in the core, then the game is convex. The function need not be superadditive, and
`f ∅ = 0` follows from the assumption. -/
theorem theorem_5_2_3 [DecidableEq ι] {f : Finset ι → ℝ}
    (h : ∀ π : Fin (Fintype.card ι) ≃ ι, greedy f π ∈ core f) : IsConvexGame f := by
  have h0 : f ∅ = 0 := by
    have h1 := (mem_core.1 (h (Fintype.equivFin ι).symm)).1
    rw [greedy_sum_univ] at h1
    linarith
  refine ⟨h0, fun S _ T _ => ?_⟩
  change f S + f T ≤ f (S ∪ T) + f (S ∩ T)
  obtain ⟨π, h1, h2, h3⟩ := exists_perm_of_subset (Finset.inter_subset_left (s₁ := S) (s₂ := T))
    (Finset.subset_union_left (s₁ := S) (s₂ := T))
  have e1 := lemma_5_2_1_a h0 π (Finset.card_le_univ (S ∩ T))
  have e2 := lemma_5_2_1_a h0 π (Finset.card_le_univ S)
  have e3 := lemma_5_2_1_a h0 π (Finset.card_le_univ (S ∪ T))
  rw [h1] at e1
  rw [h2] at e2
  rw [h3] at e3
  have h4 := (mem_core.1 (h π)).2 T
  have h5 := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := greedy f π)
  linarith

/-- Theorems 5.2.1(a) and 5.2.3 together: a game is convex exactly when all greedy payoff vectors
are in the core. -/
theorem theorem_5_2_3_iff [DecidableEq ι] {f : Finset ι → ℝ} :
    IsConvexGame f ↔ ∀ π : Fin (Fintype.card ι) ≃ ι, greedy f π ∈ core f :=
  ⟨theorem_5_2_1_a, theorem_5_2_3⟩

end Topkis.ConvexGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The Shapley value

Topkis, *Supermodularity and Complementarity*, Section 5.1 (p. 210) and Theorem 5.2.1(c) (p. 211).

* `IsShapleyRule 𝒢 φ`: the axioms of symmetry, efficiency (with the null player property) and
  aggregation for a payoff rule `φ` on a class `𝒢` of games.
* `shapley_isShapleyRule`, `averageGreedy_isShapleyRule`: the Shapley value and the average of the
  greedy payoff vectors satisfy the axioms on every class of functions with `f ∅ = 0`.
* `shapleyRule_unique`: uniqueness on a class that is closed under sums and contains the nonnegative
  multiples of the unanimity games. So the axioms determine the value on the class of all
  cooperative games (`claim_5_1_shapley_unique`), and also on the class of convex games
  (`claim_5_1_shapley_unique_convex`).
* `claim_5_1_shapley_average`: the Shapley value is the average of the `n!` greedy payoff vectors.
* `claim_5_1_shapley_weights`: it is a weighted average of the marginal values.
* `theorem_5_2_1_c`: for a convex game it is in the core.
* `claim_5_1_shapley_not_in_core`: a cooperative game with a nonempty core that does not contain the
  Shapley value.
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The axioms -/

/-- The axioms of Shapley (Topkis, p. 210) for a rule `φ` that assigns a payoff vector to each game
of a class `𝒢`. Symmetry: renaming the players by `σ` renames the payoffs. Efficiency: the payoffs
add up to `f N`, and a player who never contributes receives `0`. Aggregation: the payoffs of a sum
of games are the sums of the payoffs. -/
structure IsShapleyRule (𝒢 : Set (Finset ι → ℝ)) (φ : (Finset ι → ℝ) → ι → ℝ) : Prop where
  symmetry : ∀ f ∈ 𝒢, ∀ (σ : Equiv.Perm ι) (i : ι),
    φ (fun S => f (S.map σ.toEmbedding)) i = φ f (σ i)
  efficiency : ∀ f ∈ 𝒢, ∑ i, φ f i = f Finset.univ
  null : ∀ f ∈ 𝒢, ∀ i : ι, (∀ S : Finset ι, i ∉ S → f (insert i S) = f S) → φ f i = 0
  aggregation : ∀ f ∈ 𝒢, ∀ g ∈ 𝒢, ∀ i : ι, φ (fun S => f S + g S) i = φ f i + φ g i

/-! ### The formula -/

/-- The weight of a coalition of size `s` in the Shapley value of a game with `n` players. -/
noncomputable def shapleyWeight (n s : ℕ) : ℝ :=
  ((s.factorial * (n - s - 1).factorial : ℕ) : ℝ) / n.factorial

/-- The Shapley value with the weights `shapleyWeight`. -/
theorem shapley_eq (f : Finset ι → ℝ) (i : ι) : shapley f i =
    ∑ S ∈ (Finset.univ.erase i).powerset,
      shapleyWeight (Fintype.card ι) S.card * (f (insert i S) - f S) := rfl

/-- The coalitions without player `i`. -/
theorem mem_powerset_erase {i : ι} {S : Finset ι} :
    S ∈ (Finset.univ.erase i).powerset ↔ i ∉ S := by
  rw [Finset.mem_powerset, Finset.subset_erase]
  simp

/-- The payoffs of the Shapley value add up to `f N - f ∅`. -/
theorem shapley_sum (f : Finset ι → ℝ) : ∑ i, shapley f i = f Finset.univ - f ∅ := by
  set n := Fintype.card ι with hn
  have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  let c : ℕ → ℝ := fun t => ((t.factorial * (n - t).factorial : ℕ) : ℝ) / n.factorial
  have hpow : ∀ i : ι, (Finset.univ.erase i).powerset =
      Finset.univ.filter fun S : Finset ι => i ∉ S := fun i => by
    ext S; rw [mem_powerset_erase]; simp
  have h1 : ∀ i : ι, ∑ S ∈ (Finset.univ.erase i).powerset,
      shapleyWeight n S.card * f (insert i S) =
      ∑ T : Finset ι, if i ∈ T then shapleyWeight n (T.card - 1) * f T else 0 := by
    intro i
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun S _ => insert i S) (fun T _ => T.erase i) ?_ ?_ ?_ ?_ ?_
    · intro S _; simp
    · intro T _; rw [mem_powerset_erase]; simp
    · intro S hS; exact Finset.erase_insert (mem_powerset_erase.1 hS)
    · intro T hT; exact Finset.insert_erase (Finset.mem_filter.1 hT).2
    · intro S hS
      rw [Finset.card_insert_of_notMem (mem_powerset_erase.1 hS), Nat.add_sub_cancel]
  have h2 : ∀ i : ι, ∑ S ∈ (Finset.univ.erase i).powerset, shapleyWeight n S.card * f S =
      ∑ T : Finset ι, if i ∉ T then shapleyWeight n T.card * f T else 0 := by
    intro i
    rw [← Finset.sum_filter, hpow]
  have h3 : ∀ T : Finset ι, (∑ i, if i ∈ T then shapleyWeight n (T.card - 1) * f T else 0) =
      if T = ∅ then 0 else c T.card * f T := by
    intro T
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    split_ifs with hT
    · simp [hT]
    · obtain ⟨t, ht⟩ : ∃ t, T.card = t + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos (Finset.card_pos.2 (Finset.nonempty_of_ne_empty hT))).symm⟩
      have e : n - t - 1 = n - (t + 1) := by omega
      simp only [c, shapleyWeight, ht, Nat.add_sub_cancel, Nat.factorial_succ, e]
      push_cast
      ring
  have h4 : ∀ T : Finset ι, (∑ i, if i ∉ T then shapleyWeight n T.card * f T else 0) =
      if T = Finset.univ then 0 else c T.card * f T := by
    intro T
    have e : (Finset.univ.filter fun i => i ∉ T) = Tᶜ := by ext i; simp
    rw [← Finset.sum_filter, e, Finset.sum_const, nsmul_eq_mul, Finset.card_compl, ← hn]
    split_ifs with hT
    · simp [hT, ← hn]
    · have hlt : T.card < n := by
        rw [hn, ← Finset.card_univ]
        exact Finset.card_lt_card (Finset.ssubset_univ_iff.2 hT)
      obtain ⟨t, ht⟩ : ∃ t, n - T.card = t + 1 := ⟨n - T.card - 1, by omega⟩
      simp only [c, shapleyWeight, ht, Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast
      ring
  simp only [shapley_eq, ← hn, mul_sub, Finset.sum_sub_distrib, h1, h2]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun (i : ι) (T : Finset ι) =>
    if i ∉ T then shapleyWeight n T.card * f T else 0)]
  simp only [h3, h4]
  rw [← Finset.sum_sub_distrib]
  have h5 : ∀ T : Finset ι, ((if T = ∅ then 0 else c T.card * f T) -
      if T = Finset.univ then 0 else c T.card * f T) =
      (if T = Finset.univ then c T.card * f T else 0) -
        if T = ∅ then c T.card * f T else 0 := by
    intro T; split_ifs <;> ring
  simp only [h5, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have c1 : c (Finset.univ : Finset ι).card = 1 := by
    simp only [c, Finset.card_univ, ← hn, Nat.sub_self, Nat.factorial_zero, mul_one]
    exact div_self hf
  have c2 : c (∅ : Finset ι).card = 1 := by
    simp only [c, Finset.card_empty, Nat.sub_zero, Nat.factorial_zero, one_mul]
    exact div_self hf
  rw [c1, c2, one_mul, one_mul]

/-- **Topkis, p. 210**: the Shapley value satisfies the axioms, on every class of functions with
`f ∅ = 0`. -/
theorem shapley_isShapleyRule {𝒢 : Set (Finset ι → ℝ)} (h0 : ∀ f ∈ 𝒢, f ∅ = 0) :
    IsShapleyRule 𝒢 shapley where
  symmetry f _ σ i := by
    rw [shapley_eq, shapley_eq]
    refine Finset.sum_bij' (fun S _ => S.map σ.toEmbedding)
      (fun T _ => T.map σ.symm.toEmbedding) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      rw [mem_powerset_erase] at hS ⊢
      simpa using hS
    · intro T hT
      rw [mem_powerset_erase] at hT ⊢
      simpa [Finset.mem_map_equiv] using hT
    · intro S _; ext x; simp [Finset.mem_map_equiv]
    · intro T _; ext x; simp [Finset.mem_map_equiv]
    · intro S _
      simp [Finset.map_insert]
  efficiency f hf := by rw [shapley_sum, h0 f hf, sub_zero]
  null f _ i hi := by
    rw [shapley_eq]
    refine Finset.sum_eq_zero fun S hS => ?_
    rw [hi S (mem_powerset_erase.1 hS), sub_self, mul_zero]
  aggregation f _ g _ i := by
    simp only [shapley_eq]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ => by ring

/-! ### The average of the greedy payoff vectors -/

omit [DecidableEq ι] in
/-- The average of the greedy payoff vectors over all permutations of the players. -/
noncomputable def averageGreedy (f : Finset ι → ℝ) (i : ι) : ℝ := by
  classical
  exact 1 / ((Fintype.card ι).factorial : ℝ) *
    ∑ π : Fin (Fintype.card ι) ≃ ι, greedy f π i

/-- `averageGreedy` with the decidable equality at hand. -/
theorem averageGreedy_eq (f : Finset ι → ℝ) (i : ι) : averageGreedy f i =
    1 / ((Fintype.card ι).factorial : ℝ) *
      ∑ π : Fin (Fintype.card ι) ≃ ι, greedy f π i := by
  rw [averageGreedy]

/-- There are `n!` permutations of the players (Topkis, p. 210). -/
theorem claim_5_1_card_permutations :
    Fintype.card (Fin (Fintype.card ι) ≃ ι) = (Fintype.card ι).factorial := by
  rw [Fintype.card_equiv (Fintype.equivFin ι).symm, Fintype.card_fin]

omit [DecidableEq ι] in
/-- The first players after renaming. -/
theorem ahead_trans (π : Fin (Fintype.card ι) ≃ ι) (σ : Equiv.Perm ι) (j : ℕ) :
    ahead (π.trans σ) j = (ahead π j).map σ.toEmbedding := by
  ext i
  rw [mem_ahead, Finset.mem_map_equiv, mem_ahead]
  rfl

/-- The average of the greedy payoff vectors satisfies the axioms, on every class of functions with
`f ∅ = 0`. -/
theorem averageGreedy_isShapleyRule {𝒢 : Set (Finset ι → ℝ)} (h0 : ∀ f ∈ 𝒢, f ∅ = 0) :
    IsShapleyRule 𝒢 averageGreedy where
  symmetry f _ σ i := by
    rw [averageGreedy_eq, averageGreedy_eq]
    congr 1
    refine Fintype.sum_equiv ⟨fun π => π.trans σ, fun π => π.trans σ.symm, fun π => by
      ext; simp, fun π => by ext; simp⟩ _ _ fun π => ?_
    simp [greedy, ahead_trans]
  efficiency f hf := by
    simp only [averageGreedy_eq]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [greedy_sum_univ, h0 f hf, sub_zero, Finset.sum_const, Finset.card_univ,
      claim_5_1_card_permutations, nsmul_eq_mul]
    rw [← mul_assoc, one_div, inv_mul_cancel₀, one_mul]
    exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  null f _ i hi := by
    rw [averageGreedy_eq, Finset.sum_eq_zero, mul_zero]
    intro π _
    rw [greedy_eq_marginal, hi _ (by simp [mem_ahead]), sub_self]
  aggregation f _ g _ i := by
    simp only [averageGreedy_eq, greedy_add, Finset.sum_add_distrib, mul_add]

/-! ### Uniqueness -/

omit [Fintype ι] in
/-- A coalition of the size of `R` contains `R` only if it is `R`. -/
theorem unanimityGame_of_card_le {R S : Finset ι} (h : S.card ≤ R.card) :
    unanimityGame R S = if R = S then 1 else 0 := by
  rw [unanimityGame]
  exact if_congr ⟨fun h' => Finset.eq_of_subset_of_card_le h' h, fun h' => h' ▸ subset_rfl⟩ rfl rfl

/-- Every function with `f ∅ = 0` is a linear combination of unanimity games of nonempty
coalitions. -/
theorem exists_unanimity_combination {f : Finset ι → ℝ} (h0 : f ∅ = 0) :
    ∃ d : Finset ι → ℝ, ∀ S,
      f S = ∑ R ∈ Finset.univ.filter Finset.Nonempty, d R * unanimityGame R S := by
  have key : ∀ m k : ℕ, m + k = Fintype.card ι + 1 → 1 ≤ k → ∀ f : Finset ι → ℝ,
      (∀ S : Finset ι, S.card < k → f S = 0) → ∃ d : Finset ι → ℝ, ∀ S,
        f S = ∑ R ∈ Finset.univ.filter Finset.Nonempty, d R * unanimityGame R S := by
    intro m
    induction m with
    | zero =>
      intro k hk _ f hf
      refine ⟨fun _ => 0, fun S => ?_⟩
      rw [hf S (by have := Finset.card_le_univ S; omega)]
      simp
    | succ m ih =>
      intro k hk hk1 f hf
      obtain ⟨d, hd⟩ := ih (k + 1) (by omega) (by omega)
        (fun S => f S - ∑ R ∈ Finset.univ.filter Finset.Nonempty,
          (if R.card = k then f R else 0) * unanimityGame R S) (by
        intro S hS
        rcases Nat.lt_succ_iff_lt_or_eq.1 hS with hS | hS
        · rw [hf S hS, Finset.sum_eq_zero, sub_zero]
          intro R _
          split_ifs with hR
          · rw [unanimityGame_of_card_le (by omega)]
            have : R ≠ S := fun e => by rw [e] at hR; omega
            simp [this]
          · rw [zero_mul]
        · have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
          rw [Finset.sum_eq_single S]
          · simp [hS, unanimityGame]
          · intro R _ hRS
            split_ifs with hR
            · rw [unanimityGame_of_card_le (by omega)]
              simp [hRS]
            · rw [zero_mul]
          · intro h
            exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ S, hSne⟩) h)
      refine ⟨fun R => d R + if R.card = k then f R else 0, fun S => ?_⟩
      have := hd S
      simp only [add_mul, Finset.sum_add_distrib]
      linarith
  refine key (Fintype.card ι) 1 rfl le_rfl f fun S hS => ?_
  rw [Finset.card_eq_zero.1 (by omega : S.card = 0), h0]

/-- The axioms determine the payoffs in a multiple of a unanimity game: the members of the
coalition share equally. -/
theorem shapleyRule_unanimity {𝒢 : Set (Finset ι → ℝ)} {φ : (Finset ι → ℝ) → ι → ℝ}
    (h : IsShapleyRule 𝒢 φ) {R : Finset ι} {c : ℝ}
    (hg : (fun S => c * unanimityGame R S) ∈ 𝒢) (i : ι) :
    φ (fun S => c * unanimityGame R S) i = if i ∈ R then c / R.card else 0 := by
  have hnull : ∀ j ∉ R, φ (fun S => c * unanimityGame R S) j = 0 := fun j hj => by
    refine h.null _ hg j fun S _ => ?_
    simp only [unanimityGame, Finset.subset_insert_iff_of_notMem hj]
  have hsym : ∀ j ∈ R, ∀ k ∈ R, φ (fun S => c * unanimityGame R S) j =
      φ (fun S => c * unanimityGame R S) k := fun j hj k hk => by
    have h1 := h.symmetry _ hg (Equiv.swap j k) j
    rw [Equiv.swap_apply_left] at h1
    rw [← h1]
    congr 1
    funext S
    have hR : ∀ x ∈ R, Equiv.swap j k x ∈ R := fun x hx => by
      rw [Equiv.swap_apply_def]; split_ifs <;> assumption
    have : R ⊆ S.map (Equiv.swap j k).toEmbedding ↔ R ⊆ S := by
      constructor
      · intro hs x hx
        have := hs (hR x hx)
        rwa [Finset.mem_map_equiv, Equiv.symm_apply_apply] at this
      · intro hs x hx
        rw [Finset.mem_map_equiv, Equiv.symm_swap]
        exact hs (hR x hx)
    simp only [unanimityGame, this]
  split_ifs with hi
  · have h1 := h.efficiency _ hg
    rw [← Finset.sum_subset (Finset.subset_univ R) fun j _ hj => hnull j hj,
      Finset.sum_congr rfl fun j hj => hsym j hj i hi, Finset.sum_const, nsmul_eq_mul] at h1
    simp only [unanimityGame, Finset.subset_univ, ↓reduceIte, mul_one] at h1
    have : (R.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hi)
    rw [eq_div_iff this, mul_comm]
    exact h1
  · exact hnull i hi

/-- **Topkis, p. 210** (from Shapley): two rules that satisfy the axioms agree, on every class of
games with `f ∅ = 0` that is closed under sums and contains the nonnegative multiples of the
unanimity games of nonempty coalitions. -/
theorem shapleyRule_unique {𝒢 : Set (Finset ι → ℝ)} (h0 : ∀ f ∈ 𝒢, f ∅ = 0)
    (hadd : ∀ f ∈ 𝒢, ∀ g ∈ 𝒢, (fun S => f S + g S) ∈ 𝒢)
    (hu : ∀ R : Finset ι, R.Nonempty → ∀ c : ℝ, 0 ≤ c → (fun S => c * unanimityGame R S) ∈ 𝒢)
    {φ ψ : (Finset ι → ℝ) → ι → ℝ} (hφ : IsShapleyRule 𝒢 φ) (hψ : IsShapleyRule 𝒢 ψ) :
    ∀ f ∈ 𝒢, φ f = ψ f := by
  intro f hf
  funext i
  have hsum : ∀ c : Finset ι → ℝ, (∀ R, 0 ≤ c R) → ∀ A : Finset (Finset ι),
      (∀ R ∈ A, R.Nonempty) → (fun S => ∑ R ∈ A, c R * unanimityGame R S) ∈ 𝒢 ∧
        φ (fun S => ∑ R ∈ A, c R * unanimityGame R S) i =
          ψ (fun S => ∑ R ∈ A, c R * unanimityGame R S) i := by
    intro c hc A
    induction A using Finset.induction_on with
    | empty =>
      intro _
      have h1 := hu {i} (Finset.singleton_nonempty i) 0 le_rfl
      have e1 := shapleyRule_unanimity hφ h1 i
      have e2 := shapleyRule_unanimity hψ h1 i
      simp only [zero_mul] at h1 e1 e2
      simp only [Finset.sum_empty]
      exact ⟨h1, e1.trans e2.symm⟩
    | insert R A hR ih =>
      intro hA
      obtain ⟨h1, h2⟩ := ih fun Q hQ => hA Q (Finset.mem_insert_of_mem hQ)
      have h3 := hu R (hA R (Finset.mem_insert_self R A)) (c R) (hc R)
      simp only [Finset.sum_insert hR]
      refine ⟨hadd _ h3 _ h1, ?_⟩
      rw [hφ.aggregation _ h3 _ h1, hψ.aggregation _ h3 _ h1, h2,
        shapleyRule_unanimity hφ h3, shapleyRule_unanimity hψ h3]
  obtain ⟨d, hd⟩ := exists_unanimity_combination (h0 f hf)
  have hA : ∀ R ∈ Finset.univ.filter (Finset.Nonempty : Finset ι → Prop), R.Nonempty :=
    fun R hR => (Finset.mem_filter.1 hR).2
  obtain ⟨p1, p2⟩ := hsum (fun R => max (d R) 0) (fun R => le_max_right _ _) _ hA
  obtain ⟨q1, q2⟩ := hsum (fun R => max (-d R) 0) (fun R => le_max_right _ _) _ hA
  have he : (fun S => f S + ∑ R ∈ Finset.univ.filter Finset.Nonempty,
      max (-d R) 0 * unanimityGame R S) = fun S => ∑ R ∈ Finset.univ.filter Finset.Nonempty,
        max (d R) 0 * unanimityGame R S := by
    funext S
    rw [hd S, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [← add_mul]
    congr 1
    rcases le_total 0 (d R) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have h1 := hφ.aggregation f hf _ q1 i
  have h2 := hψ.aggregation f hf _ q1 i
  rw [he] at h1 h2
  linarith

/-- **Topkis, p. 210**: on the class of all cooperative games (superadditive functions with
`f ∅ = 0`) the Shapley value satisfies the axioms, and it is the only rule that does. -/
theorem claim_5_1_shapley_unique :
    IsShapleyRule {f : Finset ι → ℝ | IsCooperativeGame f} shapley ∧
      ∀ φ, IsShapleyRule {f : Finset ι → ℝ | IsCooperativeGame f} φ →
        ∀ f, IsCooperativeGame f → φ f = shapley f := by
  have h0 : ∀ f ∈ {f : Finset ι → ℝ | IsCooperativeGame f}, f ∅ = 0 := fun f hf => hf.empty
  refine ⟨shapley_isShapleyRule h0, fun φ hφ f hf => shapleyRule_unique h0 ?_ ?_ hφ
    (shapley_isShapleyRule h0) f hf⟩
  · intro f hf g hg
    refine ⟨by simp [hf.empty, hg.empty], fun S T hST => ?_⟩
    have h1 := hf.superadditive S T hST
    have h2 := hg.superadditive S T hST
    linarith
  · exact fun R hR c hc => claim_5_1_convex_superadditive (unanimityGame_isConvexGame hR hc)

/-- The axioms determine the Shapley value also on the smaller class of the convex games. -/
theorem claim_5_1_shapley_unique_convex :
    IsShapleyRule {f : Finset ι → ℝ | IsConvexGame f} shapley ∧
      ∀ φ, IsShapleyRule {f : Finset ι → ℝ | IsConvexGame f} φ →
        ∀ f, IsConvexGame f → φ f = shapley f := by
  have h0 : ∀ f ∈ {f : Finset ι → ℝ | IsConvexGame f}, f ∅ = 0 := fun f hf => hf.empty
  refine ⟨shapley_isShapleyRule h0, fun φ hφ f hf => shapleyRule_unique h0 ?_ ?_ hφ
    (shapley_isShapleyRule h0) f hf⟩
  · exact fun f hf g hg => ⟨by simp [hf.empty, hg.empty],
      lemma_2_6_1_b hf.supermodular hg.supermodular⟩
  · exact fun R hR c hc => unanimityGame_isConvexGame hR hc

/-! ### Consequences -/

/-- **Topkis, p. 210**: the Shapley value is the average of the greedy payoff vectors over all `n!`
permutations of the players. This holds for every function `f`. -/
theorem claim_5_1_shapley_average (f : Finset ι → ℝ) (i : ι) : shapley f i =
    1 / ((Fintype.card ι).factorial : ℝ) *
      ∑ π : Fin (Fintype.card ι) ≃ ι, greedy f π i := by
  rw [← averageGreedy_eq]
  have h0 : ∀ g ∈ {g : Finset ι → ℝ | g ∅ = 0}, g ∅ = 0 := fun g hg => hg
  have h1 := congrFun (shapleyRule_unique h0 (fun f hf g hg => by
      change f ∅ + g ∅ = 0
      rw [h0 f hf, h0 g hg, add_zero])
    (fun R hR c hc => (unanimityGame_isConvexGame hR hc).empty) (shapley_isShapleyRule h0)
    (averageGreedy_isShapleyRule h0) (fun S => f S - f ∅) (sub_self _)) i
  simpa only [shapley_eq, averageGreedy_eq, greedy, sub_sub_sub_cancel_right] using h1

/-- **Topkis, p. 210**: the Shapley value of a player is a weighted average of the marginal values
of the player: the weights are positive and add up to `1`. -/
theorem claim_5_1_shapley_weights (i : ι) :
    (∀ s, 0 < shapleyWeight (Fintype.card ι) s) ∧
      ∑ S ∈ (Finset.univ.erase i).powerset, shapleyWeight (Fintype.card ι) S.card = 1 := by
  refine ⟨fun s => ?_, ?_⟩
  · unfold shapleyWeight
    have h1 := Nat.factorial_pos (Fintype.card ι)
    have h2 := Nat.mul_pos (Nat.factorial_pos s) (Nat.factorial_pos (Fintype.card ι - s - 1))
    exact div_pos (Nat.cast_pos.2 h2) (Nat.cast_pos.2 h1)
  · have h := claim_5_1_shapley_average (fun S : Finset ι => (S.card : ℝ)) i
    rw [shapley_eq] at h
    have h1 : ∀ π : Fin (Fintype.card ι) ≃ ι,
        greedy (fun S : Finset ι => (S.card : ℝ)) π i = 1 := fun π => by
      rw [greedy_eq_marginal, Finset.card_insert_of_notMem (by simp [mem_ahead])]
      push_cast
      ring
    simp only [h1, Finset.sum_const, Finset.card_univ, claim_5_1_card_permutations,
      nsmul_eq_mul, mul_one] at h
    rw [one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))] at h
    rw [← h]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.card_insert_of_notMem (mem_powerset_erase.1 hS)]
    push_cast
    ring

/-- **Topkis, p. 210**: for every game the Shapley value is feasible. -/
theorem claim_5_1_shapley_feasible {f : Finset ι → ℝ} (h0 : f ∅ = 0) :
    ∑ i, shapley f i = f Finset.univ := by
  rw [shapley_sum, h0, sub_zero]

/-- **Theorem 5.2.1(c)** (Topkis, p. 211): the Shapley value of a convex game is in the core. -/
theorem theorem_5_2_1_c {f : Finset ι → ℝ} (h : IsConvexGame f) : shapley f ∈ core f := by
  have he : shapley f = ∑ π : Fin (Fintype.card ι) ≃ ι,
      (1 / ((Fintype.card ι).factorial : ℝ)) • greedy f π := by
    funext i
    rw [claim_5_1_shapley_average, Finset.sum_apply, Finset.mul_sum]
    rfl
  rw [he]
  refine (core_convex f).sum_mem (fun π _ => by positivity) ?_ fun π _ => theorem_5_2_1_a h π
  rw [Finset.sum_const, Finset.card_univ, claim_5_1_card_permutations, nsmul_eq_mul, one_div,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))]

/-- A market game with one seller, player `0`, and two buyers: a coalition earns `1` when it
contains the seller and a buyer. -/
def marketGame (S : Finset (Fin 3)) : ℝ :=
  ((if 0 ∈ S ∧ (1 ∈ S ∨ 2 ∈ S) then 1 else 0 : ℕ) : ℝ)

/-- **Topkis, p. 210**: the Shapley value of a cooperative game need not be acceptable, so it need
not be in the core. In the game `marketGame` the core is not empty, but the Shapley value gives
`1 / 6` to player `1`, and then the two others receive less than they earn on their own. -/
theorem claim_5_1_shapley_not_in_core : IsCooperativeGame marketGame ∧
    (core marketGame).Nonempty ∧ ¬ AcceptableOn marketGame Finset.univ (shapley marketGame) ∧
      shapley marketGame ∉ core marketGame := by
  have h0 : IsCooperativeGame marketGame := by
    refine ⟨by simp [marketGame], fun S T hST => ?_⟩
    have h : ∀ S T : Finset (Fin 3), Disjoint S T →
        (if 0 ∈ S ∧ (1 ∈ S ∨ 2 ∈ S) then 1 else 0 : ℕ) +
          (if 0 ∈ T ∧ (1 ∈ T ∨ 2 ∈ T) then 1 else 0 : ℕ) ≤
          (if 0 ∈ S ∪ T ∧ (1 ∈ S ∪ T ∨ 2 ∈ S ∪ T) then 1 else 0 : ℕ) := by decide
    simp only [marketGame]
    exact_mod_cast h S T hST
  have h1 : shapley marketGame 1 = 1 / 6 := by
    have e : (Finset.univ.erase (1 : Fin 3)).powerset = {∅, {0}, {2}, {0, 2}} := by decide
    have e1 : (∅ : Finset (Fin 3)) ∉ ({{0}, {2}, {0, 2}} : Finset (Finset (Fin 3))) := by decide
    have e2 : ({0} : Finset (Fin 3)) ∉ ({{2}, {0, 2}} : Finset (Finset (Fin 3))) := by decide
    have e3 : ({2} : Finset (Fin 3)) ∉ ({{0, 2}} : Finset (Finset (Fin 3))) := by decide
    rw [shapley_eq, e, Finset.sum_insert e1, Finset.sum_insert e2, Finset.sum_insert e3,
      Finset.sum_singleton]
    simp [shapleyWeight, marketGame, Nat.factorial]
  have h2 : ¬ AcceptableOn marketGame Finset.univ (shapley marketGame) := fun h => by
    have h3 := h {0, 2} (Finset.subset_univ _)
    have h4 := claim_5_1_shapley_feasible h0.empty
    rw [Fin.sum_univ_three, h1] at h4
    simp [marketGame] at h3 h4
    linarith
  refine ⟨h0, ⟨fun i => if i = 0 then 1 else 0, ?_⟩, h2, fun h => h2 h.2⟩
  rw [mem_core]
  refine ⟨by simp [marketGame], fun S => ?_⟩
  simp only [Finset.sum_ite_eq', marketGame]
  split_ifs with h3 h4 h4
  · simp
  · exact absurd h3.1 h4
  · simp
  · simp

end Topkis.ConvexGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The extreme points of the core

Topkis, *Supermodularity and Complementarity*, Theorem 5.2.4 and the text before it (pp. 217-218).

* `theorem_5_2_4_a`: the extreme points of the core of a convex game are the greedy payoff vectors.
* `claim_5_2_extreme_count`, `claim_5_2_extreme_count_eq_iff`: there are at most `n!` extreme
  points, and exactly `n!` when and only when the characteristic function is strictly supermodular.
* `convexHull_greedy`: the core is the convex hull of the greedy payoff vectors.
* `theorem_5_2_4_b`: at most `n + 1` of them are needed for each vector of the core.
* `theorem_5_2_4_b_sharp`: at most `n` are needed when there is a player, because the core lies in
  the hyperplane `∑ yᵢ = f N`.
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

variable {ι : Type*} [Fintype ι]

/-- A payoff vector is determined by the total payoffs of the first `j` players, `j = 0, …, n`. -/
theorem eq_of_sum_ahead_eq {π : Fin (Fintype.card ι) ≃ ι} {x y : ι → ℝ}
    (h : ∀ j ≤ Fintype.card ι, ∑ i ∈ ahead π j, x i = ∑ i ∈ ahead π j, y i) : x = y := by
  classical
  funext i
  have h1 := h _ (π.symm i).2
  have h2 := h _ (π.symm i).2.le
  have h3 := ahead_succ π (π.symm i)
  rw [Nat.succ_eq_add_one, h3, Finset.sum_insert (notMem_ahead π _),
    Finset.sum_insert (notMem_ahead π _), h2, Equiv.apply_symm_apply] at h1
  exact add_right_cancel h1

/-- A greedy payoff vector that is in the core is an extreme point of the core. -/
theorem greedy_mem_extremePoints {f : Finset ι → ℝ} (h0 : f ∅ = 0)
    {π : Fin (Fintype.card ι) ≃ ι} (hπ : greedy f π ∈ core f) :
    greedy f π ∈ (core f).extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]
  refine ⟨hπ, fun y hy z hz hyz => eq_of_sum_ahead_eq (π := π) fun j hj => ?_⟩
  obtain ⟨a, b, ha, hb, hab, he⟩ := hyz
  have h1 := greedy_sum_ahead_le h0 π hj hy
  have h2 := greedy_sum_ahead_le h0 π hj hz
  have h3 : ∑ i ∈ ahead π j, greedy f π i =
      a * ∑ i ∈ ahead π j, y i + b * ∑ i ∈ ahead π j, z i := by
    rw [← he, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rfl
  refine le_antisymm ?_ h1
  by_contra hlt
  have h4 := mul_lt_mul_of_pos_left (not_le.1 hlt) ha
  have h5 := mul_le_mul_of_nonneg_left h2 hb.le
  have h6 : a * ∑ i ∈ ahead π j, greedy f π i + b * ∑ i ∈ ahead π j, greedy f π i =
      ∑ i ∈ ahead π j, greedy f π i := by rw [← add_mul, hab, one_mul]
  linarith

/-- A closed convex set contains a compact set with convex hull `H` that attains the maximum of each
linear function: then the two are equal. Stated for a finite set of points. -/
theorem convexHull_eq_of_linear_max {P K : Set (ι → ℝ)} (hP : P.Finite) (hK : Convex ℝ K)
    (hPK : P ⊆ K) (h : ∀ c : ι → ℝ, ∃ p ∈ P, ∀ y ∈ K, ∑ i, c i * y i ≤ ∑ i, c i * p i) :
    convexHull ℝ P = K := by
  classical
  refine subset_antisymm (convexHull_min hPK hK) fun y hy => ?_
  by_contra hy'
  obtain ⟨l, u, h1, h2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ P)
    (hP.isCompact_convexHull (𝕜 := ℝ)).isClosed hy'
  obtain ⟨p, hp, hmax⟩ := h fun i => l fun j => if i = j then 1 else 0
  have hl : ∀ x : ι → ℝ, l x = ∑ i, (l fun j => if i = j then 1 else 0) * x i := fun x => by
    have := LinearMap.pi_apply_eq_sum_univ (l : (ι → ℝ) →ₗ[ℝ] ℝ) x
    simpa only [ContinuousLinearMap.coe_coe, smul_eq_mul, mul_comm] using this
  have h3 := h1 p (subset_convexHull ℝ P hp)
  have h4 := hmax y hy
  rw [← hl, ← hl] at h4
  linarith

/-- **Theorem 5.2.4(b)** (Topkis, p. 217) without the number of vectors: the core of a convex game
is the convex hull of the greedy payoff vectors. -/
theorem convexHull_greedy [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) :
    convexHull ℝ (Set.range fun π : Fin (Fintype.card ι) ≃ ι => greedy f π) = core f := by
  refine convexHull_eq_of_linear_max (Set.finite_range _) (core_convex f) ?_ fun c => ?_
  · rintro _ ⟨π, rfl⟩
    exact theorem_5_2_1_a h π
  · obtain ⟨π, hπ⟩ := (claim_5_2_linear_max h c).2
    exact ⟨_, ⟨π, rfl⟩, hπ.2⟩

/-- **Theorem 5.2.4(a)** (Topkis, p. 217): the extreme points of the core of a convex game are the
payoff vectors generated by the greedy algorithm. -/
theorem theorem_5_2_4_a [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) :
    (core f).extremePoints ℝ = Set.range fun π : Fin (Fintype.card ι) ≃ ι => greedy f π := by
  refine subset_antisymm ?_ ?_
  · rw [← convexHull_greedy h]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨π, rfl⟩
    exact greedy_mem_extremePoints h.empty (theorem_5_2_1_a h π)

/-- The number of permutations of the players, as the size of a set. -/
theorem ncard_univ_permutations :
    (Set.univ : Set (Fin (Fintype.card ι) ≃ ι)).ncard = (Fintype.card ι).factorial := by
  classical
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, claim_5_1_card_permutations]

/-- **Topkis, p. 217**: the core of a convex game with `n` players has at most `n!` extreme
points. -/
theorem claim_5_2_extreme_count [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) :
    ((core f).extremePoints ℝ).Finite ∧
      ((core f).extremePoints ℝ).ncard ≤ (Fintype.card ι).factorial := by
  rw [theorem_5_2_4_a h]
  refine ⟨Set.finite_range _, ?_⟩
  rw [← Set.image_univ, ← ncard_univ_permutations (ι := ι)]
  exact Set.ncard_image_le Set.finite_univ

/-- **Topkis, p. 217**: the core of a convex game with `n` players has exactly `n!` extreme points
if and only if the characteristic function is strictly supermodular. -/
theorem claim_5_2_extreme_count_eq_iff [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) :
    ((core f).extremePoints ℝ).ncard = (Fintype.card ι).factorial ↔
      StrictSupermodularOn f Set.univ := by
  rw [lemma_5_2_2 h, theorem_5_2_4_a h, ← Set.image_univ, ← ncard_univ_permutations (ι := ι),
    Set.ncard_image_iff Set.finite_univ, Set.injOn_univ]

/-- Carathéodory's theorem for the core: the greedy payoff vectors that are needed can be chosen
affinely independent. -/
theorem core_affineIndependent_combination [DecidableEq ι] {f : Finset ι → ℝ}
    (h : IsConvexGame f) {y : ι → ℝ} (hy : y ∈ core f) :
    ∃ s : Finset (Fin (Fintype.card ι) ≃ ι), ∃ w : (Fin (Fintype.card ι) ≃ ι) → ℝ,
      AffineIndependent ℝ (fun π : s => greedy f π.1) ∧ (∀ π ∈ s, 0 ≤ w π) ∧
        ∑ π ∈ s, w π = 1 ∧ y = ∑ π ∈ s, w π • greedy f π := by
  rw [← convexHull_greedy h] at hy
  obtain ⟨κ, _, z, w, hz, haff, hw, hw1, hy⟩ := eq_pos_convex_span_of_mem_convexHull hy
  choose ρ hρ using fun k => hz ⟨k, rfl⟩
  simp only at hρ
  have hinj : Function.Injective ρ := fun k l hkl => haff.injective (by rw [← hρ, ← hρ, hkl])
  have hsum : ∀ k, (∑ l, if ρ l = ρ k then w l else 0) = w k := fun k => by
    rw [Finset.sum_eq_single k (fun l _ hl => by simp [hinj.ne hl]) (by simp)]
    simp
  refine ⟨Finset.univ.map ⟨ρ, hinj⟩, fun π => ∑ k, if ρ k = π then w k else 0, ?_, ?_, ?_, ?_⟩
  · let e : (Finset.univ.map ⟨ρ, hinj⟩ : Finset _) → κ := fun π =>
      (Finset.mem_map.1 π.2).choose
    have he : ∀ π, ρ (e π) = π.1 := fun π => (Finset.mem_map.1 π.2).choose_spec.2
    have hei : Function.Injective e := fun a b hab => Subtype.ext (by rw [← he, ← he, hab])
    have := haff.comp_embedding ⟨e, hei⟩
    have hfun : (fun π : (Finset.univ.map ⟨ρ, hinj⟩ : Finset _) => greedy f π.1) =
        z ∘ (⟨e, hei⟩ : _ ↪ κ) := by
      funext π
      rw [← he π]
      exact hρ (e π)
    rw [hfun]
    exact this
  · exact fun π _ => Finset.sum_nonneg fun k _ => by split_ifs <;> simp [(hw k).le]
  · rw [Finset.sum_map, ← hw1]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact hsum k
  · rw [Finset.sum_map, ← hy]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Function.Embedding.coeFn_mk, hsum, hρ]

/-- A convex combination of greedy payoff vectors is in the core of a convex game. -/
theorem greedy_combination_mem_core [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {s : Finset (Fin (Fintype.card ι) ≃ ι)} {w : (Fin (Fintype.card ι) ≃ ι) → ℝ}
    (hw : ∀ π ∈ s, 0 ≤ w π) (hw1 : ∑ π ∈ s, w π = 1) : ∑ π ∈ s, w π • greedy f π ∈ core f :=
  (core_convex f).sum_mem hw hw1 fun π _ => theorem_5_2_1_a h π

/-- **Theorem 5.2.4(b)** (Topkis, p. 217): a payoff vector is in the core of a convex game with `n`
players if and only if it is a convex combination of at most `n + 1` greedy payoff vectors. -/
theorem theorem_5_2_4_b [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) (y : ι → ℝ) :
    y ∈ core f ↔ ∃ s : Finset (Fin (Fintype.card ι) ≃ ι), s.card ≤ Fintype.card ι + 1 ∧
      ∃ w : (Fin (Fintype.card ι) ≃ ι) → ℝ, (∀ π ∈ s, 0 ≤ w π) ∧ ∑ π ∈ s, w π = 1 ∧
        y = ∑ π ∈ s, w π • greedy f π := by
  constructor
  · intro hy
    obtain ⟨s, w, haff, h1, h2, h3⟩ := core_affineIndependent_combination h hy
    refine ⟨s, ?_, w, h1, h2, h3⟩
    have h4 := haff.card_le_finrank_succ
    have h5 := Submodule.finrank_le (vectorSpan ℝ (Set.range fun π : s => greedy f π.1))
    rw [Module.finrank_fintype_fun_eq_card] at h5
    rw [Fintype.card_coe] at h4
    omega
  · rintro ⟨s, _, w, h1, h2, rfl⟩
    exact greedy_combination_mem_core h h1 h2

/-- **Theorem 5.2.4(b)** with the best general bound: when there is at least one player, `n` greedy
payoff vectors are enough, because the differences of vectors in the core lie in the space
`∑ yᵢ = 0` of dimension `n - 1`. -/
theorem theorem_5_2_4_b_sharp [DecidableEq ι] [Nonempty ι] {f : Finset ι → ℝ}
    (h : IsConvexGame f) (y : ι → ℝ) :
    y ∈ core f ↔ ∃ s : Finset (Fin (Fintype.card ι) ≃ ι), s.card ≤ Fintype.card ι ∧
      ∃ w : (Fin (Fintype.card ι) ≃ ι) → ℝ, (∀ π ∈ s, 0 ≤ w π) ∧ ∑ π ∈ s, w π = 1 ∧
        y = ∑ π ∈ s, w π • greedy f π := by
  constructor
  · intro hy
    obtain ⟨s, w, haff, h1, h2, h3⟩ := core_affineIndependent_combination h hy
    refine ⟨s, ?_, w, h1, h2, h3⟩
    have h4 := haff.card_le_finrank_succ
    rw [Fintype.card_coe] at h4
    let L : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
    have hL : ∀ x, L x = ∑ i, x i := fun x => by simp [L]
    have h5 : vectorSpan ℝ (Set.range fun π : s => greedy f π.1) ≤ LinearMap.ker L := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨π, rfl⟩, _, ⟨ρ, rfl⟩, rfl⟩
      change L (greedy f π.1 - greedy f ρ.1) = 0
      rw [map_sub, hL, hL, greedy_sum_univ, greedy_sum_univ, sub_self]
    have h6 := Submodule.finrank_mono h5
    have h7 : LinearMap.ker L ≠ ⊤ := by
      intro htop
      obtain ⟨i⟩ := ‹Nonempty ι›
      have : L (Pi.single i 1) = 0 := LinearMap.mem_ker.1 (htop ▸ Submodule.mem_top)
      rw [hL] at this
      simp at this
    have h8 := Submodule.finrank_lt h7
    rw [Module.finrank_fintype_fun_eq_card] at h8
    omega
  · rintro ⟨s, _, w, h1, h2, rfl⟩
    exact greedy_combination_mem_core h h1 h2

end Topkis.ConvexGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The `g`-`ε`-core

Topkis, *Supermodularity and Complementarity*, pp. 218-220 with Theorem 5.2.5.

For `g ∅ = g N = 0` the game `epsGame f g ε` has the characteristic function `f S + ε g S`, and its
core is the `g`-`ε`-core of `f`.

* `claim_5_2_epsCore_payoff`: what a vector of the `g`-`ε`-core gives to the coalitions.
* `epsOne`, `epsTwo`: the bounds of the theorem, in the extended real numbers, since the book gives
  the minimum of an empty collection the value `+∞`; `epsOne_attained`, `epsTwo_attained` show that
  otherwise they are minima.
* `theorem_5_2_5`: `epsGame f g ε` is supermodular exactly when `ε ≤ min (epsOne f g) (epsTwo f g)`.
* `claim_5_2_largest_epsilon`: the bound is the largest `ε ≥ 0` for which the game is convex.
* `claim_5_2_epsCore_extremePoints`, `claim_5_2_epsCore_above`: the greedy algorithm for the
  `g`-`ε`-core below and above the bound.
* `claim_5_2_interior_one`, `claim_5_2_interior_card`: the two natural examples of `g`.
* `claim_5_2_negative_epsilon`: the assumption `ε ≥ 0` cannot be dropped.
* `claim_5_2_epsGame_not_cooperative`: `f + ε g` need not be superadditive.
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

variable {ι : Type*} [Fintype ι]

/-- The characteristic function `f_{g,ε} = f + ε g` (Topkis, p. 218). -/
def epsGame (f g : Finset ι → ℝ) (ε : ℝ) (S : Finset ι) : ℝ :=
  f S + ε * g S

/-- The **`g`-`ε`-core** of `f` (Topkis, p. 218). -/
def epsCore (f g : Finset ι → ℝ) (ε : ℝ) : Set (ι → ℝ) :=
  core (epsGame f g ε)

variable [DecidableEq ι]

/-- The assumption of Theorem 5.2.5 on `g` (Topkis, p. 218): `g ∅ = g N = 0`, and `g` is
supermodular on every collection of coalitions that is closed under union and intersection and
contains neither `∅` nor `N`. -/
structure IsInteriorSupermodular (g : Finset ι → ℝ) : Prop where
  empty : g ∅ = 0
  univ : g Finset.univ = 0
  supermodular : ∀ 𝒳 : Set (Finset ι), (∀ S ∈ 𝒳, ∀ T ∈ 𝒳, S ∪ T ∈ 𝒳) →
    (∀ S ∈ 𝒳, ∀ T ∈ 𝒳, S ∩ T ∈ 𝒳) → ∅ ∉ 𝒳 → Finset.univ ∉ 𝒳 → SupermodularOn g 𝒳

omit [DecidableEq ι] in
/-- **Topkis, p. 218**: a vector of the `g`-`ε`-core gives to each coalition `S` a payoff that
exceeds `f S` by at least `ε g S`; for `ε ≥ 0` and `g ≥ 0` the `g`-`ε`-core is a subset of the
core, if `g N = 0`. -/
theorem claim_5_2_epsCore_payoff {f g : Finset ι → ℝ} {ε : ℝ} :
    (∀ y ∈ epsCore f g ε, ∀ S, ε * g S ≤ ∑ i ∈ S, y i - f S) ∧
      (0 ≤ ε → (∀ S, 0 ≤ g S) → g Finset.univ = 0 → epsCore f g ε ⊆ core f) := by
  have h1 : ∀ y ∈ epsCore f g ε, ∀ S, ε * g S ≤ ∑ i ∈ S, y i - f S := fun y hy S => by
    have := (mem_core.1 hy).2 S
    simp only [epsGame] at this
    linarith
  refine ⟨h1, fun hε hg hN y hy => mem_core.2 ⟨?_, fun S => ?_⟩⟩
  · rw [(mem_core.1 hy).1, epsGame, hN, mul_zero, add_zero]
  · linarith [h1 y hy S, mul_nonneg hε (hg S)]

/-! ### The bounds -/

omit [Fintype ι] in
/-- The second difference of `f` at the empty coalition: `f {i, j} + f ∅ - f {i} - f {j}`. -/
def bottomDiff (f : Finset ι → ℝ) (i j : ι) : ℝ :=
  f {i, j} + f ∅ - f {i} - f {j}

/-- The second difference of `f` at the full coalition:
`f N + f (N \ {i, j}) - f (N \ {j}) - f (N \ {i})`. -/
def topDiff (f : Finset ι → ℝ) (i j : ι) : ℝ :=
  f Finset.univ + f (Finset.univ \ {i, j}) - f (Finset.univ \ {j}) - f (Finset.univ \ {i})

omit [Fintype ι] in
/-- The bound `ε₁` of Theorem 5.2.5 (Topkis, p. 218), equal to `+∞` if no pair of players
qualifies. -/
noncomputable def epsOne (f g : Finset ι → ℝ) : EReal :=
  ⨅ p : ι × ι, ⨅ _ : p.1 ≠ p.2 ∧ bottomDiff g p.1 p.2 < 0,
    ((-bottomDiff f p.1 p.2 / bottomDiff g p.1 p.2 : ℝ) : EReal)

/-- The bound `ε₂` of Theorem 5.2.5 (Topkis, p. 219), equal to `+∞` if no pair of players
qualifies. -/
noncomputable def epsTwo (f g : Finset ι → ℝ) : EReal :=
  ⨅ p : ι × ι, ⨅ _ : p.1 ≠ p.2 ∧ topDiff g p.1 p.2 < 0,
    ((-topDiff f p.1 p.2 / topDiff g p.1 p.2 : ℝ) : EReal)

omit [Fintype ι] [DecidableEq ι] in
/-- An infimum over the elements with a property in a finite type is a minimum, or there is no such
element and it is `+∞`. -/
theorem finite_iInf_attained {κ : Type*} [Finite κ] (P : κ → Prop) (r : κ → ℝ) :
    ((∀ k, ¬ P k) ∧ (⨅ k, ⨅ _ : P k, (r k : EReal)) = ⊤) ∨
      ∃ k, P k ∧ (⨅ k, ⨅ _ : P k, (r k : EReal)) = r k := by
  by_cases h : ∃ k, P k
  · right
    obtain ⟨k, hk, hmin⟩ := Set.exists_min_image {k | P k} r (Set.toFinite _) h
    exact ⟨k, hk, le_antisymm (iInf₂_le k hk)
      (le_iInf₂ fun l hl => EReal.coe_le_coe_iff.2 (hmin l hl))⟩
  · left
    rw [not_exists] at h
    exact ⟨h, by simp [h]⟩

omit [Fintype ι] in
/-- `ε₁` is a minimum, or `+∞` when no pair of players qualifies. -/
theorem epsOne_attained [Finite ι] (f g : Finset ι → ℝ) :
    ((∀ p : ι × ι, ¬ (p.1 ≠ p.2 ∧ bottomDiff g p.1 p.2 < 0)) ∧ epsOne f g = ⊤) ∨
      ∃ p : ι × ι, (p.1 ≠ p.2 ∧ bottomDiff g p.1 p.2 < 0) ∧
        epsOne f g = ((-bottomDiff f p.1 p.2 / bottomDiff g p.1 p.2 : ℝ) : EReal) :=
  finite_iInf_attained (fun p : ι × ι => p.1 ≠ p.2 ∧ bottomDiff g p.1 p.2 < 0)
    fun p => -bottomDiff f p.1 p.2 / bottomDiff g p.1 p.2

/-- `ε₂` is a minimum, or `+∞` when no pair of players qualifies. -/
theorem epsTwo_attained (f g : Finset ι → ℝ) :
    ((∀ p : ι × ι, ¬ (p.1 ≠ p.2 ∧ topDiff g p.1 p.2 < 0)) ∧ epsTwo f g = ⊤) ∨
      ∃ p : ι × ι, (p.1 ≠ p.2 ∧ topDiff g p.1 p.2 < 0) ∧
        epsTwo f g = ((-topDiff f p.1 p.2 / topDiff g p.1 p.2 : ℝ) : EReal) :=
  finite_iInf_attained (fun p : ι × ι => p.1 ≠ p.2 ∧ topDiff g p.1 p.2 < 0)
    fun p => -topDiff f p.1 p.2 / topDiff g p.1 p.2

omit [Fintype ι] [DecidableEq ι] in
/-- For `ε ≥ 0` and `F ≥ 0`, the inequality `F + ε G ≥ 0` matters only for `G < 0`, where it is an
upper bound for `ε`. -/
theorem eps_bound_iff {F G ε : ℝ} (hF : 0 ≤ F) (hε : 0 ≤ ε) :
    0 ≤ F + ε * G ↔ (G < 0 → ε ≤ -F / G) := by
  rcases lt_or_ge G 0 with hG | hG
  · rw [le_div_iff_of_neg hG]
    exact ⟨fun h _ => by linarith, fun h => by linarith [h hG]⟩
  · exact ⟨fun _ h => absurd h (not_lt.2 hG), fun _ => add_nonneg hF (mul_nonneg hε hG)⟩

/-! ### Theorem 5.2.5 -/

omit [Fintype ι] in
/-- The second difference of a convex game at the empty coalition is not negative. -/
theorem bottomDiff_nonneg {f : Finset ι → ℝ} (h : SupermodularOn f Set.univ) {i j : ι}
    (hij : i ≠ j) : 0 ≤ bottomDiff f i j := by
  have := supermodularOn_finset_iff_pair.1 h ∅ i j hij (Finset.notMem_empty i)
    (Finset.notMem_empty j)
  simp only [insert_empty_eq] at this
  rw [bottomDiff]
  linarith

/-- The sets in the second difference at the full coalition. -/
theorem topDiff_sets {i j : ι} (hij : i ≠ j) :
    insert i (Finset.univ \ {i, j}) = Finset.univ \ {j} ∧
      insert j (Finset.univ \ {i, j}) = Finset.univ \ {i} ∧
        insert i (insert j (Finset.univ \ {i, j})) = Finset.univ := by
  refine ⟨?_, ?_, ?_⟩ <;> ext k <;> by_cases h1 : k = i <;> by_cases h2 : k = j <;>
    simp_all

/-- The second difference of a convex game at the full coalition is not negative. -/
theorem topDiff_nonneg {f : Finset ι → ℝ} (h : SupermodularOn f Set.univ) {i j : ι}
    (hij : i ≠ j) : 0 ≤ topDiff f i j := by
  have := supermodularOn_finset_iff_pair.1 h (Finset.univ \ {i, j}) i j hij (by simp) (by simp)
  obtain ⟨h1, h2, h3⟩ := topDiff_sets hij
  rw [h3, h1, h2] at this
  rw [topDiff]
  linarith

/-- Away from `∅` and `N` the second differences of `g` are not negative. -/
theorem IsInteriorSupermodular.pair {g : Finset ι → ℝ} (hg : IsInteriorSupermodular g)
    {A : Finset ι} {i j : ι} (hij : i ≠ j) (hi : i ∉ A) (hj : j ∉ A) (hA : A ≠ ∅)
    (hN : insert i (insert j A) ≠ Finset.univ) :
    g (insert i A) + g (insert j A) ≤ g (insert i (insert j A)) + g A := by
  have e1 : insert i A ∪ insert j A = insert i (insert j A) := by
    ext k; simp only [Finset.mem_union, Finset.mem_insert]; tauto
  have e2 : insert i A ∩ insert j A = A := by
    ext k
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | h1, rfl | h2⟩
      · exact absurd rfl hij
      · exact h2
      · exact h1
      · exact h1
    · exact fun h => ⟨Or.inr h, Or.inr h⟩
  have h := hg.supermodular {S | A ⊆ S ∧ S ⊆ insert i (insert j A)}
    (fun S hS T hT => ⟨hS.1.trans Finset.subset_union_left, Finset.union_subset hS.2 hT.2⟩)
    (fun S hS T hT => ⟨Finset.subset_inter hS.1 hT.1, Finset.inter_subset_left.trans hS.2⟩)
    (fun h => hA (Finset.subset_empty.1 h.1)) (fun h => hN (Finset.univ_subset_iff.1 h.2))
    (x := insert i A) ⟨Finset.subset_insert i A, Finset.insert_subset_insert i
      (Finset.subset_insert j A)⟩ (y := insert j A) ⟨Finset.subset_insert j A,
      Finset.subset_insert i _⟩
  change _ ≤ g (insert i A ∪ insert j A) + g (insert i A ∩ insert j A) at h
  rwa [e1, e2] at h

/-- **Theorem 5.2.5** (Topkis, pp. 218-219): let `f` be a convex game, let `g` be supermodular on
every collection of coalitions that is closed under union and intersection and contains neither `∅`
nor `N`, with `g ∅ = g N = 0`, and let `ε ≥ 0`. Then `f + ε g` is supermodular if and only if
`ε ≤ min {ε₁, ε₂}`. -/
theorem theorem_5_2_5 {f g : Finset ι → ℝ} (hf : IsConvexGame f) (hg : IsInteriorSupermodular g)
    {ε : ℝ} (hε : 0 ≤ ε) : SupermodularOn (epsGame f g ε) Set.univ ↔
      (ε : EReal) ≤ min (epsOne f g) (epsTwo f g) := by
  have h1 : (ε : EReal) ≤ epsOne f g ↔ ∀ i j : ι, i ≠ j →
      0 ≤ bottomDiff f i j + ε * bottomDiff g i j := by
    simp only [epsOne, le_iInf_iff, EReal.coe_le_coe_iff, Prod.forall, and_imp]
    exact forall₃_congr fun i j hij => (eps_bound_iff (bottomDiff_nonneg hf.supermodular hij)
      hε).symm
  have h2 : (ε : EReal) ≤ epsTwo f g ↔ ∀ i j : ι, i ≠ j →
      0 ≤ topDiff f i j + ε * topDiff g i j := by
    simp only [epsTwo, le_iInf_iff, EReal.coe_le_coe_iff, Prod.forall, and_imp]
    exact forall₃_congr fun i j hij => (eps_bound_iff (topDiff_nonneg hf.supermodular hij)
      hε).symm
  have e1 : ∀ i j, bottomDiff (epsGame f g ε) i j = bottomDiff f i j + ε * bottomDiff g i j :=
    fun i j => by simp only [bottomDiff, epsGame]; ring
  have e2 : ∀ i j, topDiff (epsGame f g ε) i j = topDiff f i j + ε * topDiff g i j :=
    fun i j => by simp only [topDiff, epsGame]; ring
  rw [le_min_iff, h1, h2]
  constructor
  · exact fun h => ⟨fun i j hij => e1 i j ▸ bottomDiff_nonneg h hij,
      fun i j hij => e2 i j ▸ topDiff_nonneg h hij⟩
  · rintro ⟨h3, h4⟩
    rw [supermodularOn_finset_iff_pair]
    intro A i j hij hi hj
    by_cases hA : A = ∅
    · have := h3 i j hij
      rw [← e1, bottomDiff] at this
      subst hA
      simp only [insert_empty_eq]
      linarith
    by_cases hN : insert i (insert j A) = Finset.univ
    · have hA' : A = Finset.univ \ {i, j} := by
        ext k
        have := Finset.ext_iff.1 hN k
        by_cases h5 : k = i
        · simp [h5, hi]
        by_cases h6 : k = j
        · simp [h6, hj]
        simpa [h5, h6] using this
      have := h4 i j hij
      rw [← e2, topDiff] at this
      obtain ⟨h5, h6, h7⟩ := topDiff_sets hij
      rw [hA', h7, h5, h6]
      linarith
    · have h5 := supermodularOn_finset_iff_pair.1 hf.supermodular A i j hij hi hj
      have h6 := mul_le_mul_of_nonneg_left (hg.pair hij hi hj hA hN) hε
      simp only [epsGame]
      linarith

/-- Theorem 5.2.5 for games: under its assumptions `f + ε g` is a convex game exactly when
`ε ≤ min {ε₁, ε₂}`. -/
theorem theorem_5_2_5_convexGame {f g : Finset ι → ℝ} (hf : IsConvexGame f)
    (hg : IsInteriorSupermodular g) {ε : ℝ} (hε : 0 ≤ ε) :
    IsConvexGame (epsGame f g ε) ↔ (ε : EReal) ≤ min (epsOne f g) (epsTwo f g) := by
  rw [← theorem_5_2_5 hf hg hε]
  exact ⟨fun h => h.supermodular, fun h => ⟨by simp [epsGame, hf.empty, hg.empty], h⟩⟩

/-- **Topkis, p. 218**: Theorem 5.2.5 gives the largest `ε` for which `f + ε g` is a convex game. If
the bound is `+∞`, all `ε ≥ 0` qualify; otherwise the bound is a real number `≥ 0`, and it is the
greatest `ε ≥ 0` that qualifies. -/
theorem claim_5_2_largest_epsilon {f g : Finset ι → ℝ} (hf : IsConvexGame f)
    (hg : IsInteriorSupermodular g) :
    (min (epsOne f g) (epsTwo f g) = ⊤ ∧ ∀ ε, 0 ≤ ε → IsConvexGame (epsGame f g ε)) ∨
      ∃ e : ℝ, min (epsOne f g) (epsTwo f g) = e ∧
        IsGreatest {ε | 0 ≤ ε ∧ IsConvexGame (epsGame f g ε)} e := by
  have hreal : ∀ e : ℝ, min (epsOne f g) (epsTwo f g) = e →
      IsGreatest {ε | 0 ≤ ε ∧ IsConvexGame (epsGame f g ε)} e := fun e he => by
    have h0 : (0 : ℝ) ≤ e := by
      have h1 := (theorem_5_2_5 hf hg le_rfl).1 (by
        have : epsGame f g 0 = f := funext fun S => by simp [epsGame]
        rw [this]
        exact hf.supermodular)
      rw [he] at h1
      exact EReal.coe_le_coe_iff.1 h1
    refine ⟨⟨h0, (theorem_5_2_5_convexGame hf hg h0).2 he.ge⟩, fun ε hε => ?_⟩
    have := (theorem_5_2_5_convexGame hf hg hε.1).1 hε.2
    rw [he] at this
    exact EReal.coe_le_coe_iff.1 this
  rcases min_choice (epsOne f g) (epsTwo f g) with h | h
  · rcases epsOne_attained f g with ⟨_, h1⟩ | ⟨p, _, h1⟩
    · left
      rw [h, h1]
      refine ⟨rfl, fun ε hε => (theorem_5_2_5_convexGame hf hg hε).2 ?_⟩
      rw [h, h1]; exact le_top
    · exact Or.inr ⟨_, h.trans h1, hreal _ (h.trans h1)⟩
  · rcases epsTwo_attained f g with ⟨_, h1⟩ | ⟨p, _, h1⟩
    · left
      rw [h, h1]
      refine ⟨rfl, fun ε hε => (theorem_5_2_5_convexGame hf hg hε).2 ?_⟩
      rw [h, h1]; exact le_top
    · exact Or.inr ⟨_, h.trans h1, hreal _ (h.trans h1)⟩

/-- **Topkis, p. 218**: for `0 ≤ ε ≤ min {ε₁, ε₂}` the greedy algorithm for `f + ε g` generates all
extreme points of the `g`-`ε`-core. -/
theorem claim_5_2_epsCore_extremePoints {f g : Finset ι → ℝ} (hf : IsConvexGame f)
    (hg : IsInteriorSupermodular g) {ε : ℝ} (hε : 0 ≤ ε)
    (h : (ε : EReal) ≤ min (epsOne f g) (epsTwo f g)) : (epsCore f g ε).extremePoints ℝ =
      Set.range fun π : Fin (Fintype.card ι) ≃ ι => greedy (epsGame f g ε) π :=
  theorem_5_2_4_a ((theorem_5_2_5_convexGame hf hg hε).2 h)

/-- **Topkis, p. 218**: if `ε` is above the bound of Theorem 5.2.5, then `f + ε g` is not a convex
game, and the `g`-`ε`-core does not contain all vectors generated by the greedy algorithm for
`f + ε g`. -/
theorem claim_5_2_epsCore_above {f g : Finset ι → ℝ} (hf : IsConvexGame f)
    (hg : IsInteriorSupermodular g) {ε : ℝ} (hε : 0 ≤ ε)
    (h : min (epsOne f g) (epsTwo f g) < (ε : EReal)) : ¬ IsConvexGame (epsGame f g ε) ∧
      ∃ π : Fin (Fintype.card ι) ≃ ι, greedy (epsGame f g ε) π ∉ epsCore f g ε := by
  have h1 : ¬ IsConvexGame (epsGame f g ε) := fun h2 =>
    absurd ((theorem_5_2_5_convexGame hf hg hε).1 h2) (not_le.2 h)
  refine ⟨h1, ?_⟩
  by_contra h2
  exact h1 (theorem_5_2_3 fun π => not_not.1 (not_exists.1 h2 π))

/-! ### Examples of `g` -/

/-- The function equal to `φ` on the coalitions other than `∅` and `N`, and `0` on these two. -/
def interiorGame (φ : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  if S = ∅ ∨ S = Finset.univ then 0 else φ S

/-- A function that is supermodular on all coalitions, changed to `0` at `∅` and `N`, satisfies the
assumption of Theorem 5.2.5. -/
theorem interiorGame_isInteriorSupermodular {φ : Finset ι → ℝ}
    (h : SupermodularOn φ Set.univ) : IsInteriorSupermodular (interiorGame φ) where
  empty := by simp [interiorGame]
  univ := by simp [interiorGame]
  supermodular 𝒳 hU hI h0 hN := by
    have e : ∀ S ∈ 𝒳, interiorGame φ S = φ S := fun S hS => by
      have h1 : S ≠ ∅ := fun e => h0 (e ▸ hS)
      have h2 : S ≠ Finset.univ := fun e => hN (e ▸ hS)
      simp [interiorGame, h1, h2]
    intro S hS T hT
    change _ ≤ interiorGame φ (S ∪ T) + interiorGame φ (S ∩ T)
    rw [e S hS, e T hT, e _ (hU S hS T hT), e _ (hI S hS T hT)]
    exact h (Set.mem_univ S) (Set.mem_univ T)

/-- **Topkis, p. 218**: the example `g S = 1` for `1 ≤ |S| ≤ n - 1`. -/
theorem claim_5_2_interior_one :
    IsInteriorSupermodular (interiorGame fun _ : Finset ι => (1 : ℝ)) :=
  interiorGame_isInteriorSupermodular fun _ _ _ _ => le_rfl

/-- **Topkis, p. 218**: the example `g S = |S|` for `1 ≤ |S| ≤ n - 1`. -/
theorem claim_5_2_interior_card :
    IsInteriorSupermodular (interiorGame fun S : Finset ι => (S.card : ℝ)) :=
  interiorGame_isInteriorSupermodular fun S _ T _ => by
    change (S.card : ℝ) + T.card ≤ ((S ∪ T).card : ℝ) + ((S ∩ T).card : ℝ)
    exact_mod_cast (Finset.card_union_add_card_inter S T).ge

/-- The function on the coalitions of three players that is `1` on the pairs and `0` elsewhere. -/
def pairGame (S : Finset (Fin 3)) : ℝ :=
  ((if S.card = 2 then 1 else 0 : ℕ) : ℝ)

/-- The condition `ε ≥ 0` of Theorem 5.2.5 is needed: with `f = 0`, the function `pairGame` as `g`
and `ε = -1`, all other assumptions hold and `ε ≤ min {ε₁, ε₂}`, but `f + ε g` is not
supermodular. So "for `ε` no greater than that number" on p. 218 has to be read for `ε ≥ 0`. -/
theorem claim_5_2_negative_epsilon : IsConvexGame (fun _ : Finset (Fin 3) => (0 : ℝ)) ∧
    IsInteriorSupermodular pairGame ∧
      ((-1 : ℝ) : EReal) ≤ min (epsOne (fun _ => 0) pairGame) (epsTwo (fun _ => 0) pairGame) ∧
        ¬ SupermodularOn (epsGame (fun _ => 0) pairGame (-1)) Set.univ := by
  refine ⟨⟨rfl, fun _ _ _ _ => le_rfl⟩, ⟨by simp [pairGame], by simp [pairGame], ?_⟩, ?_, ?_⟩
  · intro 𝒳 hU hI h0 hN S hS T hT
    have h1 : S ∩ T ≠ ∅ := fun e => h0 (e ▸ hI S hS T hT)
    have h2 : S ∪ T ≠ Finset.univ := fun e => hN (e ▸ hU S hS T hT)
    have key : ∀ S T : Finset (Fin 3), S ∩ T ≠ ∅ → S ∪ T ≠ Finset.univ →
        (if S.card = 2 then 1 else 0 : ℕ) + (if T.card = 2 then 1 else 0 : ℕ) ≤
          (if (S ∪ T).card = 2 then 1 else 0 : ℕ) + (if (S ∩ T).card = 2 then 1 else 0 : ℕ) := by
      decide
    change _ ≤ pairGame (S ∪ T) + pairGame (S ∩ T)
    simp only [pairGame]
    exact_mod_cast key S T h1 h2
  · refine le_min (le_iInf₂ fun p _ => EReal.coe_le_coe_iff.2 ?_)
      (le_iInf₂ fun p _ => EReal.coe_le_coe_iff.2 ?_)
    · simp [bottomDiff]
    · simp [topDiff]
  · intro h
    have := supermodularOn_finset_iff_pair.1 h ∅ 0 1 (by decide) (by simp) (by simp)
    simp [epsGame, pairGame] at this
    linarith

/-- **Topkis, p. 218**, calls `f + ε g` a cooperative game, but it need not be superadditive, not
even for a convex game `f` and a function `g ≥ 0` as in Theorem 5.2.5:
`f = 0`, `g = pairGame`, `ε = 1`.
The definition of the `g`-`ε`-core does not need superadditivity. -/
theorem claim_5_2_epsGame_not_cooperative :
    ¬ IsCooperativeGame (epsGame (fun _ : Finset (Fin 3) => 0) pairGame 1) := by
  intro h
  have h1 := h.superadditive {0, 1} {2} (by decide)
  have h2 : (({0, 1} : Finset (Fin 3)) ∪ {2}).card = 3 := by decide
  simp only [epsGame, pairGame, h2] at h1
  norm_num at h1

end Topkis.ConvexGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Convex games and large cores

Topkis, *Supermodularity and Complementarity*, Theorem 5.2.6 (pp. 220-221).

* `convexGame_largeCore`: the core of a convex game is large.
* `theorem_5_2_6`: a cooperative game is convex exactly when its core is totally large.
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

variable {ι : Type*} [DecidableEq ι]

/-- The core of a convex game is large (Topkis, p. 220): below every acceptable payoff vector there
is a vector of the core. -/
theorem convexGame_largeCore [Fintype ι] {f : Finset ι → ℝ} (h : IsConvexGame f) :
    LargeCoreOn f Finset.univ := by
  intro y hy
  let F : Finset ι → ℝ := fun S => f S - ∑ i ∈ S, y i
  have hne : ∀ S : Finset ι, (Finset.univ.filter fun U => S ⊆ U).Nonempty := fun S =>
    ⟨S, by simp⟩
  let g : Finset ι → ℝ := fun S => (Finset.univ.filter fun U => S ⊆ U).sup' (hne S) F
  have hle : ∀ S U, S ⊆ U → F U ≤ g S := fun S U hSU =>
    Finset.le_sup' F (Finset.mem_filter.2 ⟨Finset.mem_univ U, hSU⟩)
  have hatt : ∀ S, ∃ U, S ⊆ U ∧ g S = F U := fun S => by
    obtain ⟨U, hU, he⟩ := Finset.exists_mem_eq_sup' (hne S) F
    exact ⟨U, (Finset.mem_filter.1 hU).2, he⟩
  have hanti : ∀ S U, S ⊆ U → g U ≤ g S := fun S U hSU => by
    obtain ⟨V, hV, he⟩ := hatt U
    rw [he]
    exact hle S V (hSU.trans hV)
  have hF : ∀ S, F S ≤ 0 := fun S => sub_nonpos.2 (hy S (Finset.subset_univ S))
  have hsub : IsSublattice {p : Finset ι × Finset ι | p.2 ≤ p.1} :=
    ⟨fun _ hp _ hq => Finset.union_subset_union hp hq,
      fun _ hp _ hq => Finset.inter_subset_inter hp hq⟩
  have hsm : SupermodularOn (fun p : Finset ι × Finset ι => F p.1)
      {p : Finset ι × Finset ι | p.2 ≤ p.1} := by
    intro p _ q _
    change F p.1 + F q.1 ≤ F (p.1 ∪ q.1) + F (p.1 ∩ q.1)
    have h1 := convexGame_union_inter h p.1 q.1
    have h2 := Finset.sum_union_inter (s₁ := p.1) (s₂ := q.1) (f := y)
    simp only [F]
    linarith
  have hgc : IsConvexGame g := by
    constructor
    · obtain ⟨U, _, he⟩ := hatt ∅
      refine le_antisymm (he ▸ hF U) ?_
      have := hle ∅ ∅ subset_rfl
      simpa [F, h.empty] using this
    · have himg : Prod.snd '' {p : Finset ι × Finset ι | p.2 ≤ p.1} = Set.univ :=
        Set.eq_univ_of_forall fun S => ⟨(S, S), Finset.Subset.refl S, rfl⟩
      have := theorem_2_7_6_max hsub hsm (g := g) fun S _ => by
        obtain ⟨U, hU, he⟩ := hatt S
        refine ⟨⟨U, hU, he.symm⟩, ?_⟩
        rintro _ ⟨V, hV, rfl⟩
        exact hle S V hV
      rwa [himg] at this
  obtain ⟨z, hz⟩ := theorem_5_2_1_b hgc
  have hz0 : ∀ i, z i ≤ 0 := fun i => by
    have h1 := (core_bounds hz i).2
    have h2 := hanti _ _ (Finset.erase_subset i Finset.univ)
    linarith
  rw [mem_core] at hz
  have hzy : (fun i => y i + z i) ∈ core f := by
    rw [mem_core]
    simp only [Finset.sum_add_distrib]
    refine ⟨?_, fun S => ?_⟩
    · obtain ⟨U, hU, he⟩ := hatt Finset.univ
      rw [hz.1, he, Finset.univ_subset_iff.1 hU]
      simp only [F]
      ring
    · have h1 := hz.2 S
      have h2 := hle S S subset_rfl
      simp only [F] at h2
      linarith
  exact ⟨_, hzy, fun i _ => by linarith [hz0 i]⟩

/-- **Theorem 5.2.6**, necessity: the core of each subgame of a convex game is large. -/
theorem theorem_5_2_6_large [Finite ι] {f : Finset ι → ℝ} (h : IsConvexGame f) :
    TotallyLargeCore f := by
  have := Fintype.ofFinite ι
  intro N y hy
  obtain ⟨z, hz, hzy⟩ := convexGame_largeCore (claim_5_2_subgame_convex h N)
    (fun i => if i ∈ N then y i else 0) fun S _ => by
      rw [Finset.sum_ite_mem]
      exact hy _ Finset.inter_subset_right
  refine ⟨z, mem_coreOn_of_mem_core_restrict h.empty hz, fun i hi => ?_⟩
  have := hzy i (Finset.mem_univ i)
  simpa [hi] using this

omit [DecidableEq ι] in
/-- Payoffs that are acceptable for a subgame can be extended to an acceptable payoff vector for all
the players. -/
theorem exists_acceptable_extension [Fintype ι] {f : Finset ι → ℝ}
    {N : Finset ι} {y : ι → ℝ} (hy : AcceptableOn f N y) :
    ∃ x : ι → ℝ, (∀ i ∈ N, x i = y i) ∧ AcceptableOn f Finset.univ x := by
  classical
  let M : ℝ := ∑ S : Finset ι, |f S|
  have hM : ∀ S, |f S| ≤ M := fun S =>
    Finset.single_le_sum (f := fun S : Finset ι => |f S|) (fun S _ => abs_nonneg _)
      (Finset.mem_univ S)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ∅)
  refine ⟨fun i => if i ∈ N then y i else 2 * M, fun i hi => by simp [hi], fun S _ => ?_⟩
  have h1 : ∑ i ∈ S, (if i ∈ N then y i else 2 * M) =
      ∑ i ∈ S ∩ N, y i + ((S \ N).card : ℝ) * (2 * M) := by
    rw [← Finset.sum_inter_add_sum_sdiff S N]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_inter.1 hi).2]
    · rw [Finset.sum_congr rfl fun i hi => (by simp [(Finset.mem_sdiff.1 hi).2] :
        (if i ∈ N then y i else 2 * M) = 2 * M), Finset.sum_const, nsmul_eq_mul]
  rw [h1]
  have h2 := hy (S ∩ N) Finset.inter_subset_right
  by_cases hS : S ⊆ N
  · rw [Finset.inter_eq_left.2 hS] at h2 ⊢
    have : (0 : ℝ) ≤ ((S \ N).card : ℝ) * (2 * M) := by positivity
    linarith
  · have h3 : (1 : ℝ) ≤ ((S \ N).card : ℝ) := by
      exact_mod_cast Finset.card_pos.2 (Finset.sdiff_nonempty.2 hS)
    have h4 : 2 * M ≤ ((S \ N).card : ℝ) * (2 * M) :=
      le_mul_of_one_le_left (by linarith) h3
    have h5 := (abs_le.1 (hM (S ∩ N))).1
    have h6 := (abs_le.1 (hM S)).2
    linarith

/-- **Theorem 5.2.6**, sufficiency: a game with `f ∅ = 0` and a totally large core is convex. -/
theorem theorem_5_2_6_convex [Finite ι] {f : Finset ι → ℝ} (h0 : f ∅ = 0)
    (h : TotallyLargeCore f) : IsConvexGame f := by
  have := Fintype.ofFinite ι
  refine ⟨h0, fun S _ T _ => ?_⟩
  change f S + f T ≤ f (S ∪ T) + f (S ∩ T)
  have h00 : AcceptableOn f ∅ 0 := fun S hS => by rw [Finset.subset_empty.1 hS, h0]; simp
  obtain ⟨x, -, hx⟩ := exists_acceptable_extension h00
  obtain ⟨y, hy, -⟩ := h (S ∩ T) x fun R _ => hx R (Finset.subset_univ R)
  obtain ⟨x', hx', hacc⟩ := exists_acceptable_extension hy.2
  obtain ⟨z, hz, hzx⟩ := h (S ∪ T) x' fun R _ => hacc R (Finset.subset_univ R)
  have h1 := hz.2 S Finset.subset_union_left
  have h2 := hz.2 T Finset.subset_union_right
  have h3 := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := z)
  have h4 : ∑ i ∈ S ∩ T, z i ≤ ∑ i ∈ S ∩ T, y i := Finset.sum_le_sum fun i hi => by
    rw [← hx' i hi]
    exact hzx i (Finset.mem_union_left T (Finset.mem_inter.1 hi).1)
  have h5 := hz.1
  have h6 := hy.1
  linarith

/-- **Theorem 5.2.6** (Topkis, p. 220): a cooperative game is a convex game if and only if it has a
totally large core. -/
theorem theorem_5_2_6 [Finite ι] {f : Finset ι → ℝ} (h : IsCooperativeGame f) :
    IsConvexGame f ↔ TotallyLargeCore f :=
  ⟨theorem_5_2_6_large, theorem_5_2_6_convex h.empty⟩

end Topkis.ConvexGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Games with a parameter and population monotonic allocation schemes

Topkis, *Supermodularity and Complementarity*, Section 5.2.2 (pp. 221-223).

* `IsComplementaryParameter F`: the characteristic function `F t S` has increasing differences in
  `(S, t)`; `claim_5_2_complementary_iff` and `claim_5_2_complementary_marginal_iff` give the two
  descriptions in the text. The parameter set is a preordered set, so in particular any partially
  ordered set.
* `theorem_5_2_7_a`, `theorem_5_2_7_b`, `theorem_5_2_7_c`: greedy payoffs, the Shapley value and
  convex combinations of greedy payoffs increase with the parameter.
* `claim_5_2_core_selection`: every vector in the core for one parameter belongs to an increasing
  family of vectors in the cores for all parameters.
* `IsPopulationMonotonic f y`: `y N i` is the payoff of player `i` in the subgame on `N`;
  `claim_5_2_populationMonotonic_core`: the payoffs are in the core of each subgame.
* `theorem_5_2_8_a`, `theorem_5_2_8_b`: the greedy payoffs and the Shapley values of the subgames of
  a convex game are population monotonic allocation schemes.

The proof of Theorem 5.2.8(b) is not the one in the book, which compares the permutations of two
sets of players. Here one player is added at a time and the weights of the coalitions are split.
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

variable {ι T : Type*} [Preorder T]

/-! ### Complementary parameters -/

/-- A family of games `F t` has a **complementary parameter** `t` (Topkis, p. 221): `F t S` has
increasing differences in `(S, t)`. -/
def IsComplementaryParameter (F : T → Finset ι → ℝ) : Prop :=
  IncreasingDiffOn (fun (S : Finset ι) t => F t S) Set.univ

/-- **Topkis, p. 221**: the parameter is complementary when `F t S'' - F t S'` increases with `t`
for all coalitions `S' ⊆ S''`. -/
theorem claim_5_2_complementary_iff {F : T → Finset ι → ℝ} : IsComplementaryParameter F ↔
    ∀ S' S'' : Finset ι, S' ⊆ S'' → Monotone fun t => F t S'' - F t S' := by
  constructor
  · intro h S' S'' hS s t hst
    have := h hS hst trivial trivial trivial trivial
    simp only at this ⊢
    linarith
  · intro h S' S'' s t hS hst _ _ _ _
    have := h S' S'' hS hst
    simp only at this ⊢
    linarith

/-- **Topkis, p. 221**: with a complementary parameter the marginal value of every player to every
coalition increases with the parameter; this is also sufficient. -/
theorem claim_5_2_complementary_marginal_iff [DecidableEq ι] {F : T → Finset ι → ℝ} :
    IsComplementaryParameter F ↔
      ∀ (S : Finset ι) (i : ι), i ∉ S → Monotone fun t => F t (insert i S) - F t S := by
  rw [claim_5_2_complementary_iff]
  constructor
  · exact fun h S i _ => h S _ (Finset.subset_insert i S)
  · intro h S' S'' hS
    have key : ∀ D : Finset ι, Monotone fun t => F t (S' ∪ D) - F t S' := by
      intro D
      induction D using Finset.induction_on with
      | empty => simpa using monotone_const
      | insert i D _ ih =>
        rw [Finset.union_insert]
        by_cases hi : i ∈ S' ∪ D
        · rwa [Finset.insert_eq_of_mem hi]
        · intro s t hst
          have h1 := ih hst
          have h2 := h (S' ∪ D) i hi hst
          simp only at h1 h2 ⊢
          linarith
    have := key S''
    rwa [Finset.union_eq_right.2 hS] at this

/-- An instance: `F t S = t |S|²` for `t ≥ 0` is a family of convex games with a complementary
parameter. -/
theorem complementaryParameter_instance [DecidableEq ι] :
    IsComplementaryParameter (fun (t : NNReal) (S : Finset ι) => (t : ℝ) * squareGame S) ∧
      ∀ t : NNReal, IsConvexGame fun S : Finset ι => (t : ℝ) * squareGame S := by
  refine ⟨claim_5_2_complementary_iff.2 fun S' S'' hS s t hst => ?_, fun t => ⟨by simp [squareGame],
    fun S _ U _ => ?_⟩⟩
  · have h1 : squareGame S' ≤ squareGame S'' := by
      have : (S'.card : ℝ) ≤ S''.card := by exact_mod_cast Finset.card_le_card hS
      simp only [squareGame]
      gcongr
    have h2 : (s : ℝ) ≤ t := hst
    simp only [← mul_sub]
    exact mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 h1)
  · have := mul_le_mul_of_nonneg_left
      (convexGame_union_inter (squareGame_isConvexGame (ι := ι)).1 S U) t.2
    change (t : ℝ) * squareGame S + t * squareGame U ≤
      t * squareGame (S ∪ U) + t * squareGame (S ∩ U)
    rw [← mul_add, ← mul_add]
    exact this

variable [Fintype ι]

/-! ### Theorem 5.2.7 -/

/-- **Theorem 5.2.7(a)** (Topkis, p. 221): with a complementary parameter the greedy payoff vector
of each permutation increases with the parameter. -/
theorem theorem_5_2_7_a {F : T → Finset ι → ℝ} (h : IsComplementaryParameter F)
    (π : Fin (Fintype.card ι) ≃ ι) : Monotone fun t => greedy (F t) π :=
  fun _ _ hst i => claim_5_2_complementary_iff.1 h _ _
    (ahead_mono π (Nat.le_succ (π.symm i))) hst

/-- **Theorem 5.2.7(b)** (Topkis, p. 221): with a complementary parameter the Shapley value
increases with the parameter. -/
theorem theorem_5_2_7_b [DecidableEq ι] {F : T → Finset ι → ℝ}
    (h : IsComplementaryParameter F) : Monotone fun t => shapley (F t) := by
  intro s t hst i
  simp only [shapley_eq]
  exact Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left
    (claim_5_2_complementary_iff.1 h _ _ (Finset.subset_insert i S) hst)
    ((claim_5_1_shapley_weights i).1 _).le

/-- The set of the weights on the permutations of the players: `α ≥ 0` with `∑ α(π) = 1`. -/
def permutationWeights (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Set ((Fin (Fintype.card ι) ≃ ι) → ℝ) :=
  {α | (∀ π, 0 ≤ α π) ∧ ∑ π, α π = 1}

/-- The set of the weights is convex. -/
theorem permutationWeights_convex [DecidableEq ι] : Convex ℝ (permutationWeights ι) := by
  intro α hα β hβ a b ha hb hab
  refine ⟨fun π => add_nonneg (mul_nonneg ha (hα.1 π)) (mul_nonneg hb (hβ.1 π)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hα.2, hβ.2, mul_one, mul_one, hab]

/-- The linear map that sends weights `α` on the permutations to `∑ α(π) y(π)`. -/
noncomputable def greedyCombination [DecidableEq ι] (f : Finset ι → ℝ) :
    ((Fin (Fintype.card ι) ≃ ι) → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  ∑ π, (LinearMap.proj π).smulRight (greedy f π)

/-- The value of `greedyCombination`. -/
theorem greedyCombination_apply [DecidableEq ι] (f : Finset ι → ℝ)
    (α : (Fin (Fintype.card ι) ≃ ι) → ℝ) :
    greedyCombination f α = ∑ π, α π • greedy f π := by
  simp [greedyCombination]

omit [Preorder T] in
/-- **Theorem 5.2.7(c)**, first statement (Topkis, p. 221): for a convex game `α ↦ ∑ α(π) y(π)` is a
linear function, and it maps the weights `α ≥ 0` with `∑ α(π) = 1` onto the core. -/
theorem theorem_5_2_7_c_onto [DecidableEq ι] {F : T → Finset ι → ℝ}
    (h : ∀ t, IsConvexGame (F t)) (t : T) :
    greedyCombination (F t) '' permutationWeights ι = core (F t) := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨α, hα, rfl⟩
    rw [greedyCombination_apply]
    exact greedy_combination_mem_core (h t) (fun π _ => hα.1 π) hα.2
  · rw [← convexHull_greedy (h t)]
    refine convexHull_min ?_ (permutationWeights_convex.linear_image _)
    rintro _ ⟨π, rfl⟩
    refine ⟨Pi.single π 1, ⟨fun ρ => ?_, by simp⟩, ?_⟩
    · rw [Pi.single_apply]; split_ifs <;> simp
    rw [greedyCombination_apply, Finset.sum_eq_single π]
    · simp
    · intro ρ _ hρ
      simp [Pi.single_eq_of_ne hρ]
    · simp

/-- **Theorem 5.2.7(c)**, second statement (Topkis, p. 221): with a complementary parameter
`∑ α(π) y(π)` increases with the parameter for all fixed weights `α ≥ 0`. This does not need the
games to be convex. -/
theorem theorem_5_2_7_c_monotone [DecidableEq ι] {F : T → Finset ι → ℝ}
    (h : IsComplementaryParameter F) {α : (Fin (Fintype.card ι) ≃ ι) → ℝ} (hα : ∀ π, 0 ≤ α π) :
    Monotone fun t => ∑ π, α π • greedy (F t) π := by
  intro s t hst i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_le_sum fun π _ =>
    mul_le_mul_of_nonneg_left (theorem_5_2_7_a h π hst i) (hα π)

/-- **Theorem 5.2.7(c)** (Topkis, p. 221), both statements. -/
theorem theorem_5_2_7_c [DecidableEq ι] {F : T → Finset ι → ℝ}
    (h : IsComplementaryParameter F) (hF : ∀ t, IsConvexGame (F t)) :
    (∀ t, greedyCombination (F t) '' permutationWeights ι = core (F t)) ∧
      ∀ α : (Fin (Fintype.card ι) ≃ ι) → ℝ, (∀ π, 0 ≤ α π) →
        Monotone fun t => ∑ π, α π • greedy (F t) π :=
  ⟨theorem_5_2_7_c_onto hF, fun _ hα => theorem_5_2_7_c_monotone h hα⟩

/-- **Topkis, p. 222**: for convex games with a complementary parameter, each vector in the core for
a parameter `t'` extends to a family of vectors `Y t` in the cores for all parameters `t` that
increases with `t`. -/
theorem claim_5_2_core_selection [DecidableEq ι] {F : T → Finset ι → ℝ}
    (h : IsComplementaryParameter F) (hF : ∀ t, IsConvexGame (F t)) {t' : T} {y : ι → ℝ}
    (hy : y ∈ core (F t')) :
    ∃ Y : T → ι → ℝ, Monotone Y ∧ Y t' = y ∧ ∀ t, Y t ∈ core (F t) := by
  rw [← theorem_5_2_7_c_onto hF t'] at hy
  obtain ⟨α, hα, rfl⟩ := hy
  refine ⟨fun t => ∑ π, α π • greedy (F t) π, theorem_5_2_7_c_monotone h hα.1,
    (greedyCombination_apply _ _).symm, fun t => ?_⟩
  exact greedy_combination_mem_core (hF t) (fun π _ => hα.1 π) hα.2

/-- **Topkis, p. 222**, for two parameters `t' ≤ t''`: each vector in the core for `t'` is below a
vector in the core for `t''`, and each vector in the core for `t''` is above a vector in the core
for `t'`. -/
theorem claim_5_2_core_comparison [DecidableEq ι] {F : T → Finset ι → ℝ}
    (h : IsComplementaryParameter F) (hF : ∀ t, IsConvexGame (F t)) {t' t'' : T} (ht : t' ≤ t'') :
    (∀ y ∈ core (F t'), ∃ z ∈ core (F t''), y ≤ z) ∧
      ∀ z ∈ core (F t''), ∃ y ∈ core (F t'), y ≤ z := by
  constructor
  · intro y hy
    obtain ⟨Y, h1, h2, h3⟩ := claim_5_2_core_selection h hF hy
    exact ⟨Y t'', h3 t'', h2 ▸ h1 ht⟩
  · intro z hz
    obtain ⟨Y, h1, h2, h3⟩ := claim_5_2_core_selection h hF hz
    exact ⟨Y t', h3 t', h2 ▸ h1 ht⟩

/-! ### Population monotonic allocation schemes -/

omit [Fintype ι] in
/-- A **population monotonic allocation scheme** (Topkis, p. 222): `y N i` is a payoff for each
coalition `N` and each `i ∈ N`. The payoffs in the subgame on `N` add up to `f N`, and the payoff of
a player does not fall when the set of players grows. The values `y N i` with `i ∉ N` play no
role. -/
def IsPopulationMonotonic (f : Finset ι → ℝ) (y : Finset ι → ι → ℝ) : Prop :=
  (∀ N, ∑ i ∈ N, y N i = f N) ∧ ∀ N' N'' : Finset ι, N' ⊆ N'' → ∀ i ∈ N', y N' i ≤ y N'' i

omit [Fintype ι] in
/-- **Topkis, p. 222**: a population monotonic allocation scheme gives a payoff vector in the core
of each subgame. -/
theorem claim_5_2_populationMonotonic_core {f : Finset ι → ℝ} {y : Finset ι → ι → ℝ}
    (h : IsPopulationMonotonic f y) (N : Finset ι) : y N ∈ coreOn f N :=
  ⟨h.1 N, fun S hS => (h.1 S).symm.trans_le (Finset.sum_le_sum fun i hi => h.2 S N hS i hi)⟩

/-- **Theorem 5.2.8(a)** (Topkis, p. 223): in a convex game the payoffs
`f (S(π, j) ∩ N) - f (S(π, j - 1) ∩ N)` of the players `π(j) ∈ N` are a population monotonic
allocation scheme. They are the greedy payoffs of the subgame on `N`. -/
theorem theorem_5_2_8_a [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (π : Fin (Fintype.card ι) ≃ ι) :
    (∀ N j, greedy (restrictGame f N) π (π j) =
      f (ahead π (j + 1) ∩ N) - f (ahead π j ∩ N)) ∧
      IsPopulationMonotonic f fun N => greedy (restrictGame f N) π := by
  refine ⟨fun N j => greedy_apply _ π j, fun N => ?_, fun N' N'' hN i hi => ?_⟩
  · exact (mem_coreOn_of_mem_core_restrict h.empty
      (theorem_5_2_1_a (claim_5_2_subgame_convex h N) π)).1
  · have hi0 : i ∉ ahead π (π.symm i) := by simp [mem_ahead]
    simp only [greedy_eq_marginal, restrictGame]
    rw [Finset.insert_inter_of_mem hi, Finset.insert_inter_of_mem (hN hi)]
    exact supermodularOn_finset_iff_marginal.1 h.supermodular
      (Finset.inter_subset_inter subset_rfl hN) i fun h => hi0 (Finset.mem_inter.1 h).1

omit [Fintype ι] in
/-- The Shapley value of the subgame on `N`: the formula of p. 210 with `N` as set of players. -/
noncomputable def shapleyOn [DecidableEq ι] (f : Finset ι → ℝ) (N : Finset ι) (i : ι) : ℝ :=
  ∑ S ∈ (N.erase i).powerset, shapleyWeight N.card S.card * (f (insert i S) - f S)

/-- With all players this is the Shapley value. -/
theorem shapleyOn_univ [DecidableEq ι] (f : Finset ι → ℝ) (i : ι) :
    shapleyOn f Finset.univ i = shapley f i := by
  rw [shapleyOn, shapley_eq, Finset.card_univ]

omit [Fintype ι] [Preorder T] in
/-- One more player: the weight of a coalition is split between the coalition without and with the
new player. -/
theorem shapleyWeight_split {n s : ℕ} (h : s < n) :
    shapleyWeight n s = shapleyWeight (n + 1) s + shapleyWeight (n + 1) (s + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = s + 1 + m := ⟨n - (s + 1), by omega⟩
  have e1 : s + 1 + m - s - 1 = m := by omega
  have e2 : s + 1 + m + 1 - s - 1 = m + 1 := by omega
  have e3 : s + 1 + m + 1 - (s + 1) - 1 = m := by omega
  have h1 : ((s + 1 + m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : ((s + 1 + m : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  rw [shapleyWeight, shapleyWeight, shapleyWeight, e1, e2, e3, Nat.factorial_succ (s + 1 + m),
    Nat.factorial_succ m, Nat.factorial_succ s, ← add_div, div_eq_div_iff h1 (by
      push_cast at h2 ⊢; exact mul_ne_zero h2 h1)]
  push_cast
  ring

omit [Fintype ι] in
/-- The Shapley value of a player after a new player `k` joins: the marginal values to the
coalitions with and without `k`, with the weights for the larger number of players. -/
theorem shapleyOn_insert [DecidableEq ι] (f : Finset ι → ℝ) {N : Finset ι} {i k : ι}
    (hi : i ∈ N) (hk : k ∉ N) : shapleyOn f (insert k N) i =
      ∑ S ∈ (N.erase i).powerset, (shapleyWeight (N.card + 1) S.card * (f (insert i S) - f S) +
        shapleyWeight (N.card + 1) (S.card + 1) *
          (f (insert i (insert k S)) - f (insert k S))) := by
  have hki : k ≠ i := fun e => hk (e ▸ hi)
  have hk' : k ∉ N.erase i := fun h => hk (Finset.mem_of_mem_erase h)
  rw [shapleyOn, Finset.card_insert_of_notMem hk, Finset.erase_insert_of_ne hki,
    Finset.sum_powerset_insert hk', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.card_insert_of_notMem fun h => hk' (Finset.mem_powerset.1 hS h)]

omit [Fintype ι] in
/-- The size of a coalition without player `i`. -/
theorem card_lt_of_mem_powerset_erase [DecidableEq ι] {N S : Finset ι} {i : ι} (hi : i ∈ N)
    (hS : S ∈ (N.erase i).powerset) : S.card < N.card :=
  (Finset.card_le_card (Finset.mem_powerset.1 hS)).trans_lt (Finset.card_erase_lt_of_mem hi)

omit [Fintype ι] in
/-- The Shapley value of a player does not fall when a player joins a convex game. -/
theorem shapleyOn_le_insert [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {N : Finset ι} {i k : ι} (hi : i ∈ N) (hk : k ∉ N) :
    shapleyOn f N i ≤ shapleyOn f (insert k N) i := by
  rw [shapleyOn_insert f hi hk, shapleyOn]
  refine Finset.sum_le_sum fun S hS => ?_
  rw [shapleyWeight_split (card_lt_of_mem_powerset_erase hi hS), add_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ ?_)
  · refine supermodularOn_finset_iff_marginal.1 h.supermodular (Finset.subset_insert k S) i ?_
    rw [Finset.mem_insert, not_or]
    exact ⟨fun e => hk (e ▸ hi), fun h' =>
      Finset.notMem_erase i N (Finset.mem_powerset.1 hS h')⟩
  · unfold shapleyWeight; positivity

omit [Fintype ι] in
/-- The Shapley value of a player does not change when players join who contribute nothing. -/
theorem shapleyOn_union_of_null [DecidableEq ι] {f : Finset ι → ℝ} {N : Finset ι} {i : ι}
    (hi : i ∈ N) (D : Finset ι) (h : ∀ S : Finset ι, f (S ∩ N) = f S) :
    shapleyOn f (N ∪ D) i = shapleyOn f N i := by
  induction D using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | insert k D _ ih =>
    rw [Finset.union_insert]
    by_cases hk : k ∈ N ∪ D
    · rwa [Finset.insert_eq_of_mem hk]
    · have hkN : k ∉ N := fun h => hk (Finset.mem_union_left D h)
      have hf : ∀ S, f (insert k S) = f S := fun S => by
        rw [← h (insert k S), Finset.insert_inter_of_notMem hkN, h]
      rw [shapleyOn_insert f (Finset.mem_union_left D hi) hk, ← ih, shapleyOn]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [shapleyWeight_split (card_lt_of_mem_powerset_erase (Finset.mem_union_left D hi) hS),
        Finset.insert_comm i k, hf, hf]
      ring

/-- The Shapley value of the subgame on `N` is the Shapley value of the game `S ↦ f (S ∩ N)` with
all players. -/
theorem shapleyOn_eq_shapley_restrict [DecidableEq ι] (f : Finset ι → ℝ) {N : Finset ι} {i : ι}
    (hi : i ∈ N) : shapleyOn f N i = shapley (restrictGame f N) i := by
  have h1 := shapleyOn_union_of_null (f := restrictGame f N) hi Finset.univ fun S => by
    simp [restrictGame, Finset.inter_assoc]
  rw [Finset.union_eq_right.2 (Finset.subset_univ N), shapleyOn_univ] at h1
  rw [h1, shapleyOn, shapleyOn]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS' : S ⊆ N := (Finset.mem_powerset.1 hS).trans (Finset.erase_subset i N)
  rw [restrictGame, restrictGame, Finset.inter_eq_left.2 hS',
    Finset.inter_eq_left.2 (Finset.insert_subset hi hS')]

omit [Fintype ι] in
/-- **Theorem 5.2.8(b)** (Topkis, p. 223): the Shapley values of the subgames of a convex game are a
population monotonic allocation scheme. -/
theorem theorem_5_2_8_b [Finite ι] [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) :
    IsPopulationMonotonic f (shapleyOn f) := by
  have := Fintype.ofFinite ι
  refine ⟨fun N => ?_, fun N' N'' hN i hi => ?_⟩
  · rw [Finset.sum_congr rfl fun i hi => shapleyOn_eq_shapley_restrict f hi]
    exact (mem_coreOn_of_mem_core_restrict h.empty
      (theorem_5_2_1_c (claim_5_2_subgame_convex h N))).1
  · have key : ∀ D : Finset ι, shapleyOn f N' i ≤ shapleyOn f (N' ∪ D) i := by
      intro D
      induction D using Finset.induction_on with
      | empty => rw [Finset.union_empty]
      | insert k D _ ih =>
        rw [Finset.union_insert]
        by_cases hk : k ∈ N' ∪ D
        · rwa [Finset.insert_eq_of_mem hk]
        · exact ih.trans (shapleyOn_le_insert h (Finset.mem_union_left D hi) hk)
    have := key N''
    rwa [Finset.union_eq_right.2 hN] at this

end Topkis.ConvexGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Polymatroids

Topkis, *Supermodularity and Complementarity*, p. 210, and the remarks on polymatroids on
pp. 215-217, which the book states without proof.

* `IsPolymatroidRank`, `polymatroid`, `polymatroidBase`: the definitions of p. 210, with (5.1.1).
* `claim_5_1_base_eq_core`, `claim_5_1_core_eq_base`: the relation of bases and cores. The base of
  the polymatroid of `g` is the core of the convex game `dualGame g S = g M - g (M \ S)`, and the
  core of an increasing convex game is the base of a polymatroid.
* `claim_5_1_core_translate`: the core of any convex game is a translate of the base of a
  polymatroid.
* `truncatedGreedy g π k`: the greedy algorithm for a polymatroid (Edmonds), where the players after
  the first `k` receive `0`.
* `claim_5_2_polymatroid_linear_max` (p. 215), `claim_5_2_polymatroid_lex_max` (p. 215): it solves
  linear and lexicographic linear programs over a polymatroid.
* `claim_5_2_polymatroid_extremePoints` (p. 217): it generates the extreme points.
* `claim_5_2_polymatroid_converse` (p. 216, Dunstan and Welsh): if for all positive coefficients a
  greedy payoff vector solves the linear program over the set (5.1.1), then `g` is submodular.
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

variable {ι : Type*} [Fintype ι]

/-- A **polymatroid rank function** (Topkis, p. 210). -/
structure IsPolymatroidRank [DecidableEq ι] (g : Finset ι → ℝ) : Prop where
  empty : g ∅ = 0
  monotone : Monotone g
  submodular : SubmodularOn g Set.univ

omit [Fintype ι] in
/-- The **polymatroid** (5.1.1) of `g` (Topkis, p. 210). -/
def polymatroid (g : Finset ι → ℝ) : Set (ι → ℝ) :=
  {y | (∀ i, 0 ≤ y i) ∧ ∀ S : Finset ι, ∑ i ∈ S, y i ≤ g S}

/-- The **base** of the polymatroid of `g` (Topkis, p. 210). -/
def polymatroidBase (g : Finset ι → ℝ) : Set (ι → ℝ) :=
  {y | y ∈ polymatroid g ∧ ∑ i, y i = g Finset.univ}

omit [Fintype ι] in
/-- An instance: the function `min |S| 1` is a polymatroid rank function. -/
theorem isPolymatroidRank_instance [DecidableEq ι] :
    IsPolymatroidRank fun S : Finset ι => if S = ∅ then (0 : ℝ) else 1 where
  empty := by simp
  monotone S T hST := by
    by_cases hS : S = ∅
    · simp only [hS, ↓reduceIte]
      split_ifs <;> norm_num
    · have hT : T ≠ ∅ := fun e => hS (Finset.subset_empty.1 (e ▸ hST))
      simp [hS, hT]
  submodular S _ T _ := by
    change -(if S = ∅ then (0 : ℝ) else 1) + -(if T = ∅ then (0 : ℝ) else 1) ≤
      -(if S ∪ T = ∅ then (0 : ℝ) else 1) + -(if S ∩ T = ∅ then (0 : ℝ) else 1)
    by_cases hS : S = ∅ <;> by_cases hT : T = ∅
    · simp [hS, hT]
    · simp [hS, hT]
    · simp [hS, hT]
    · simp only [hS, hT, Finset.union_eq_empty, and_self, ↓reduceIte]
      split_ifs <;> norm_num

/-! ### Bases and cores -/

/-- The dual of a set function: `S ↦ g M - g (M \ S)`. -/
def dualGame [DecidableEq ι] (g : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  g Finset.univ - g Sᶜ

/-- The dual of the dual of a function with `g ∅ = 0` is the function. -/
theorem dualGame_dualGame [DecidableEq ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0) :
    dualGame (dualGame g) = g := by
  funext S
  simp [dualGame, h0]

/-- **Topkis, p. 210** (Shapley): for a polymatroid rank function `g` the game `dualGame g` is an
increasing convex game, and its core is the base of the polymatroid. -/
theorem claim_5_1_base_eq_core [DecidableEq ι] {g : Finset ι → ℝ} (h : IsPolymatroidRank g) :
    IsConvexGame (dualGame g) ∧ Monotone (dualGame g) ∧
      polymatroidBase g = core (dualGame g) := by
  have hmono : Monotone (dualGame g) := fun S T hST =>
    sub_le_sub_left (h.monotone (Finset.compl_subset_compl.2 hST)) _
  have h0 : dualGame g ∅ = 0 := by simp [dualGame]
  refine ⟨⟨h0, fun S _ T _ => ?_⟩, hmono, ?_⟩
  · have := h.submodular (Set.mem_univ Sᶜ) (Set.mem_univ Tᶜ)
    change -g Sᶜ + -g Tᶜ ≤ -g (Sᶜ ∪ Tᶜ) + -g (Sᶜ ∩ Tᶜ) at this
    change dualGame g S + dualGame g T ≤ dualGame g (S ∪ T) + dualGame g (S ∩ T)
    simp only [dualGame, Finset.compl_union, Finset.compl_inter]
    linarith
  · ext y
    rw [mem_core]
    have hN : dualGame g Finset.univ = g Finset.univ := by simp [dualGame, h.empty]
    rw [hN]
    constructor
    · rintro ⟨⟨_, h1⟩, h2⟩
      refine ⟨h2, fun S => ?_⟩
      have h3 := h1 Sᶜ
      have h4 := Finset.sum_add_sum_compl S y
      rw [dualGame]
      linarith
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun i => ?_, fun S => ?_⟩, h1⟩
      · have h3 := h2 {i}
        have h4 := hmono (Finset.empty_subset {i})
        rw [Finset.sum_singleton] at h3
        rw [h0] at h4
        exact h4.trans h3
      · have h3 := h2 Sᶜ
        have h4 := Finset.sum_add_sum_compl S y
        rw [dualGame, compl_compl] at h3
        linarith

/-- **Topkis, p. 210** (Shapley): the core of an increasing convex game `f` is the base of the
polymatroid with rank function `S ↦ f N - f (N \ S)`. -/
theorem claim_5_1_core_eq_base [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (hm : Monotone f) :
    IsPolymatroidRank (dualGame f) ∧ core f = polymatroidBase (dualGame f) := by
  have h1 : IsPolymatroidRank (dualGame f) := by
    refine ⟨by simp [dualGame], fun S T hST =>
      sub_le_sub_left (hm (Finset.compl_subset_compl.2 hST)) _, fun S _ T _ => ?_⟩
    have := convexGame_union_inter h Sᶜ Tᶜ
    change -dualGame f S + -dualGame f T ≤ -dualGame f (S ∪ T) + -dualGame f (S ∩ T)
    simp only [dualGame, Finset.compl_union, Finset.compl_inter]
    linarith
  refine ⟨h1, ?_⟩
  rw [(claim_5_1_base_eq_core h1).2.2, dualGame_dualGame h.empty]

/-- **Topkis, p. 210**, for every convex game: after subtracting the payoffs `f {i}` that the
players earn alone, the game is convex and increasing, so the core is a translate of the base of a
polymatroid. -/
theorem claim_5_1_core_translate [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) :
    IsPolymatroidRank (dualGame fun S => f S - ∑ i ∈ S, f {i}) ∧ ∀ y : ι → ℝ, y ∈ core f ↔
      (fun i => y i - f {i}) ∈ polymatroidBase (dualGame fun S => f S - ∑ i ∈ S, f {i}) := by
  have hc : IsConvexGame fun S => f S - ∑ i ∈ S, f {i} := by
    refine ⟨by simp [h.empty], fun S _ T _ => ?_⟩
    change f S - ∑ i ∈ S, f {i} + (f T - ∑ i ∈ T, f {i}) ≤
      f (S ∪ T) - ∑ i ∈ S ∪ T, f {i} + (f (S ∩ T) - ∑ i ∈ S ∩ T, f {i})
    have h1 := convexGame_union_inter h S T
    have h2 := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := fun i => f {i})
    linarith
  have hm : Monotone fun S => f S - ∑ i ∈ S, f {i} := by
    intro S T hST
    have key : ∀ D : Finset ι, f S - ∑ i ∈ S, f {i} ≤ f (S ∪ D) - ∑ i ∈ S ∪ D, f {i} := by
      intro D
      induction D using Finset.induction_on with
      | empty => simp
      | insert k D _ ih =>
        rw [Finset.union_insert]
        by_cases hk : k ∈ S ∪ D
        · rwa [Finset.insert_eq_of_mem hk]
        · have h1 := supermodularOn_finset_iff_marginal.1 h.supermodular
            (Finset.empty_subset (S ∪ D)) k hk
          rw [insert_empty_eq, h.empty] at h1
          rw [Finset.sum_insert hk]
          linarith
    have := key T
    rwa [Finset.union_eq_right.2 hST] at this
  obtain ⟨h1, h2⟩ := claim_5_1_core_eq_base hc hm
  refine ⟨h1, fun y => ?_⟩
  rw [← h2, mem_core, mem_core]
  simp only [Finset.sum_sub_distrib, sub_left_inj, sub_le_sub_iff_right]

/-! ### The greedy algorithm for a polymatroid -/

/-- The payoffs of the greedy algorithm for a polymatroid: the first `k` players of `π` receive
their marginal values, the others `0`. -/
def truncatedGreedy (g : Finset ι → ℝ) (π : Fin (Fintype.card ι) ≃ ι) (k : ℕ) (i : ι) : ℝ :=
  if (π.symm i : ℕ) < k then greedy g π i else 0

/-- The greedy payoffs for an increasing function are not negative. -/
theorem greedy_nonneg {g : Finset ι → ℝ} (h : Monotone g) (π : Fin (Fintype.card ι) ≃ ι) (i : ι) :
    0 ≤ greedy g π i :=
  sub_nonneg.2 (h (ahead_mono π (Nat.le_succ _)))

/-- For a submodular function the greedy payoffs of a coalition are at most its value. -/
theorem greedy_sum_le [DecidableEq ι] {g : Finset ι → ℝ} (h : SubmodularOn g Set.univ)
    (π : Fin (Fintype.card ι) ≃ ι) (S : Finset ι) : ∑ i ∈ S, greedy g π i ≤ g S - g ∅ := by
  have h1 := greedy_acceptable h π S
  have h2 : ∀ i, greedy (fun S => -g S) π i = -greedy g π i := fun i => by
    simp only [greedy]; ring
  simp only [h2, Finset.sum_neg_distrib] at h1
  linarith

/-- The payoffs of the greedy algorithm are in the polymatroid. -/
theorem truncatedGreedy_mem [DecidableEq ι] {g : Finset ι → ℝ} (h : IsPolymatroidRank g)
    (π : Fin (Fintype.card ι) ≃ ι) (k : ℕ) : truncatedGreedy g π k ∈ polymatroid g := by
  constructor
  · intro i
    rw [truncatedGreedy]
    split_ifs
    · exact greedy_nonneg h.monotone π i
    · exact le_rfl
  · intro S
    have h1 := greedy_sum_le h.submodular π S
    rw [h.empty, sub_zero] at h1
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) h1
    rw [truncatedGreedy]
    split_ifs
    · exact le_rfl
    · exact greedy_nonneg h.monotone π i

/-- Without truncation the greedy payoffs are in the base. -/
theorem greedy_mem_polymatroidBase [DecidableEq ι] {g : Finset ι → ℝ} (h : IsPolymatroidRank g)
    (π : Fin (Fintype.card ι) ≃ ι) : greedy g π ∈ polymatroidBase g := by
  have h1 := truncatedGreedy_mem h π (Fintype.card ι)
  have h2 : truncatedGreedy g π (Fintype.card ι) = greedy g π := funext fun i => by
    simp [truncatedGreedy]
  rw [h2] at h1
  exact ⟨h1, by rw [greedy_sum_univ, h.empty, sub_zero]⟩

/-- The truncated greedy payoffs maximize `∑ yᵢ • rᵢ` over the polymatroid, for weights in an
ordered real vector space that decrease along `π`, are `≥ 0` for the first `k` players and `≤ 0`
for the others. -/
theorem polymatroid_weighted_max {E : Type*} [AddCommGroup E] [PartialOrder E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    {π : Fin (Fintype.card ι) ≃ ι} {k : ℕ} {r : ι → E} (hr : Antitone fun j => r (π j))
    (hpos : ∀ i, (π.symm i : ℕ) < k → 0 ≤ r i) (hneg : ∀ i, k ≤ (π.symm i : ℕ) → r i ≤ 0)
    {y : ι → ℝ} (hy : y ∈ polymatroid g) :
    ∑ i, y i • r i ≤ ∑ i, truncatedGreedy g π k i • r i := by
  have h1 := perm_weighted_sum_nonneg (π := π)
    (r := fun i => if (π.symm i : ℕ) < k then r i else 0) (x := fun i => greedy g π i - y i)
    (fun a b hab => by
      simp only [Equiv.symm_apply_apply]
      have hab' : (a : ℕ) ≤ b := hab
      split_ifs with h1 h2 h2
      · exact hr hab
      · omega
      · exact hpos _ (by simpa using h2)
      · exact le_rfl)
    (fun j hj => by
      rw [Finset.sum_sub_distrib, greedy_sum_ahead g π hj, h0, sub_zero]
      exact sub_nonneg.2 (hy.2 _))
    (Or.inr fun i => by
      split_ifs with h1
      · exact hpos i h1
      · exact le_rfl)
  refine sub_nonneg.1 (h1.trans ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [truncatedGreedy]
  split_ifs with h2
  · exact le_of_eq (sub_smul _ _ _)
  · rw [smul_zero, zero_smul, zero_sub, ← smul_neg]
    exact smul_nonneg (hy.1 i) (neg_nonneg.2 (hneg i (not_lt.1 h2)))

/-- There are a permutation and a number `k` as needed in `polymatroid_weighted_max`, for weights in
a linearly ordered space. -/
theorem exists_perm_truncation {E : Type*} [AddCommGroup E] [LinearOrder E] (r : ι → E) :
    ∃ (π : Fin (Fintype.card ι) ≃ ι) (k : ℕ), k ≤ Fintype.card ι ∧ (Antitone fun j => r (π j)) ∧
      (∀ i, (π.symm i : ℕ) < k → 0 ≤ r i) ∧ ∀ i, k ≤ (π.symm i : ℕ) → r i ≤ 0 := by
  obtain ⟨π, hπ⟩ := exists_perm_monotone fun i => OrderDual.toDual (r i)
  have hanti : Antitone fun j => r (π j) := fun a b hab => hπ hab
  have hA : ahead π (Finset.univ.filter fun i => 0 ≤ r i).card =
      Finset.univ.filter fun i => 0 ≤ r i := by
    refine ahead_eq_of_before fun a ha b hb => ?_
    by_contra hlt
    have h1 := hanti (not_lt.1 hlt)
    simp only [Equiv.apply_symm_apply] at h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hb (ha.trans h1)
  refine ⟨π, (Finset.univ.filter fun i => 0 ≤ r i).card, Finset.card_le_univ _, hanti,
    fun i hi => ?_, fun i hi => ?_⟩
  · rw [← mem_ahead, hA] at hi
    exact (Finset.mem_filter.1 hi).2
  · rw [← not_lt, ← mem_ahead, hA] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact (not_le.1 hi).le

/-- **Topkis, p. 215** (Edmonds): the greedy algorithm with a suitable permutation maximizes any
linear function over a polymatroid. The permutation lists the players by decreasing coefficient, and
the players with negative coefficients receive `0`. -/
theorem claim_5_2_polymatroid_linear_max [DecidableEq ι] {g : Finset ι → ℝ}
    (h : IsPolymatroidRank g) (c : ι → ℝ) :
    ∃ (π : Fin (Fintype.card ι) ≃ ι) (k : ℕ), k ≤ Fintype.card ι ∧
      truncatedGreedy g π k ∈ argmaxOn (fun y => ∑ i, c i * y i) (polymatroid g) := by
  obtain ⟨π, k, hk, h1, h2, h3⟩ := exists_perm_truncation c
  exact ⟨π, k, hk, truncatedGreedy_mem h π k, fun y hy => by
    simpa only [smul_eq_mul, mul_comm] using polymatroid_weighted_max h.empty h1 h2 h3 hy⟩

/-- **Topkis, p. 215**: the result for polymatroids that corresponds to Theorem 5.2.2. The greedy
algorithm with a suitable permutation maximizes `(r^{(1)} · y, …, r^{(m)} · y)` lexicographically
over a polymatroid. -/
theorem claim_5_2_polymatroid_lex_max [DecidableEq ι] {g : Finset ι → ℝ}
    (h : IsPolymatroidRank g) {m : ℕ} (r : Fin m → ι → ℝ) :
    ∃ (π : Fin (Fintype.card ι) ≃ ι) (k : ℕ), k ≤ Fintype.card ι ∧
      truncatedGreedy g π k ∈
        argmaxOn (fun y => toLex fun l => ∑ i, r l i * y i) (polymatroid g) := by
  have := lex_posSMulMono m
  obtain ⟨π, k, hk, h1, h2, h3⟩ := exists_perm_truncation fun i => toLex fun l => r l i
  refine ⟨π, k, hk, truncatedGreedy_mem h π k, fun y hy => ?_⟩
  simp only [toLex_linear_eq]
  exact polymatroid_weighted_max h.empty h1 h2 h3 hy

omit [Fintype ι] in
/-- A polymatroid is a convex set. -/
theorem polymatroid_convex (g : Finset ι → ℝ) : Convex ℝ (polymatroid g) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), fun S => ?_⟩
  have hs : ∑ i ∈ S, (a • x + b • y) i = a * ∑ i ∈ S, x i + b * ∑ i ∈ S, y i := by
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hs]
  calc a * ∑ i ∈ S, x i + b * ∑ i ∈ S, y i ≤ a * g S + b * g S :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2 S) ha)
          (mul_le_mul_of_nonneg_left (hy.2 S) hb)
    _ = g S := by rw [← add_mul, hab, one_mul]

/-- The payoffs of the greedy algorithm are extreme points of the polymatroid. -/
theorem truncatedGreedy_mem_extremePoints [DecidableEq ι] {g : Finset ι → ℝ}
    (h : IsPolymatroidRank g) (π : Fin (Fintype.card ι) ≃ ι) (k : ℕ) :
    truncatedGreedy g π k ∈ (polymatroid g).extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]
  refine ⟨truncatedGreedy_mem h π k, fun y hy z hz hyz => ?_⟩
  obtain ⟨a, b, ha, hb, hab, he⟩ := hyz
  have he' : ∀ i, a * y i + b * z i = truncatedGreedy g π k i := fun i => congrFun he i
  have hzero : ∀ i, k ≤ (π.symm i : ℕ) → y i = 0 := fun i hi => by
    have h1 := he' i
    rw [truncatedGreedy, ite_eq_right (not_lt.2 hi)] at h1
    have h2 := mul_nonneg ha.le (hy.1 i)
    have h3 := mul_nonneg hb.le (hz.1 i)
    exact (mul_eq_zero.1 (by linarith : a * y i = 0)).resolve_left ha.ne'
  have hsum : ∀ j ≤ Fintype.card ι, j ≤ k →
      ∑ i ∈ ahead π j, y i = ∑ i ∈ ahead π j, greedy g π i := by
    intro j hj hjk
    have h1 : ∑ i ∈ ahead π j, greedy g π i =
        a * ∑ i ∈ ahead π j, y i + b * ∑ i ∈ ahead π j, z i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [he', truncatedGreedy, ite_eq_left ((mem_ahead.1 hi).trans_le hjk)]
    have h2 := greedy_sum_ahead g π hj
    rw [h.empty, sub_zero] at h2
    have h3 := hy.2 (ahead π j)
    have h4 := hz.2 (ahead π j)
    rw [← h2] at h3 h4
    refine le_antisymm h3 ?_
    by_contra hlt
    have h5 := mul_lt_mul_of_pos_left (not_le.1 hlt) ha
    have h6 := mul_le_mul_of_nonneg_left h4 hb.le
    have h7 : a * ∑ i ∈ ahead π j, greedy g π i + b * ∑ i ∈ ahead π j, greedy g π i =
        ∑ i ∈ ahead π j, greedy g π i := by rw [← add_mul, hab, one_mul]
    linarith
  funext i
  rw [truncatedGreedy]
  split_ifs with hi
  · have h1 := hsum _ (π.symm i).2 hi
    have h2 := hsum _ (π.symm i).2.le hi.le
    have h3 := ahead_succ π (π.symm i)
    rw [Nat.succ_eq_add_one, h3, Finset.sum_insert (notMem_ahead π _),
      Finset.sum_insert (notMem_ahead π _), h2, Equiv.apply_symm_apply] at h1
    exact add_right_cancel h1
  · exact hzero i (not_lt.1 hi)

/-- **Topkis, p. 217** (Edmonds): the extreme points of a polymatroid are the payoffs that the
greedy algorithm generates with the different permutations `π` and numbers `k ≤ n`. -/
theorem claim_5_2_polymatroid_extremePoints [DecidableEq ι] {g : Finset ι → ℝ}
    (h : IsPolymatroidRank g) : (polymatroid g).extremePoints ℝ =
      {y | ∃ (π : Fin (Fintype.card ι) ≃ ι) (k : ℕ), k ≤ Fintype.card ι ∧
        y = truncatedGreedy g π k} := by
  refine subset_antisymm ?_ ?_
  · have hfin : {y | ∃ (π : Fin (Fintype.card ι) ≃ ι) (k : ℕ), k ≤ Fintype.card ι ∧
        y = truncatedGreedy g π k}.Finite := by
      refine (Set.finite_range fun p : (Fin (Fintype.card ι) ≃ ι) × Fin (Fintype.card ι + 1) =>
        truncatedGreedy g p.1 p.2).subset ?_
      rintro _ ⟨π, k, hk, rfl⟩
      exact ⟨(π, ⟨k, Nat.lt_succ_of_le hk⟩), rfl⟩
    have hhull := convexHull_eq_of_linear_max hfin (polymatroid_convex g) (by
        rintro _ ⟨π, k, _, rfl⟩
        exact truncatedGreedy_mem h π k) fun c => by
      obtain ⟨π, k, hk, hmax⟩ := claim_5_2_polymatroid_linear_max h c
      exact ⟨_, ⟨π, k, hk, rfl⟩, hmax.2⟩
    rw [← hhull]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨π, k, _, rfl⟩
    exact truncatedGreedy_mem_extremePoints h π k

/-- **Topkis, p. 216** (Dunstan and Welsh): let `g ∅ = 0`. If for all positive coefficients `c` the
greedy algorithm with some permutation that lists the players by decreasing coefficient generates a
maximum of `c · y` over the set (5.1.1), then `g` is submodular (and increasing). -/
theorem claim_5_2_polymatroid_converse [DecidableEq ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (h : ∀ c : ι → ℝ, (∀ i, 0 < c i) → ∃ π : Fin (Fintype.card ι) ≃ ι,
      (Antitone fun j => c (π j)) ∧
        greedy g π ∈ argmaxOn (fun y => ∑ i, c i * y i) (polymatroid g)) :
    IsPolymatroidRank g := by
  have key : ∀ {A B C : Finset ι}, A ⊆ B → B ⊆ C → ∃ x ∈ polymatroid g,
      ∑ i ∈ A, x i = g A ∧ ∑ i ∈ B, x i = g B ∧ ∑ i ∈ C, x i = g C := by
    intro A B C hAB hBC
    obtain ⟨ρ, hA, hB, hC⟩ := exists_perm_of_subset hAB hBC
    obtain ⟨π, hπ, hmax⟩ := h (fun i => (Fintype.card ι : ℝ) - (ρ.symm i : ℕ)) fun i =>
      sub_pos.2 (Nat.cast_lt.2 (ρ.symm i).2)
    have hah : ∀ D : Finset ι, ahead ρ D.card = D → ahead π D.card = D := fun D hD => by
      refine ahead_eq_of_before fun a ha b hb => ?_
      by_contra hlt
      have h1 := hπ (not_lt.1 hlt)
      simp only [Equiv.apply_symm_apply, sub_le_sub_iff_left, Nat.cast_le] at h1
      rw [← hD, mem_ahead] at ha hb
      omega
    have hs : ∀ D : Finset ι, ahead ρ D.card = D → ∑ i ∈ D, greedy g π i = g D := fun D hD => by
      have := lemma_5_2_1_a h0 π (Finset.card_le_univ D)
      rwa [hah D hD] at this
    exact ⟨_, hmax.1, hs A hA, hs B hB, hs C hC⟩
  refine ⟨h0, fun S T hST => ?_, fun S _ T _ => ?_⟩
  · obtain ⟨x, hx, h1, h2, _⟩ := key hST (subset_refl T)
    rw [← h1, ← h2]
    exact Finset.sum_le_sum_of_subset_of_nonneg hST fun i _ _ => hx.1 i
  · change -g S + -g T ≤ -g (S ∪ T) + -g (S ∩ T)
    obtain ⟨x, hx, h1, h2, h3⟩ := key (Finset.inter_subset_left (s₁ := S) (s₂ := T))
      (Finset.subset_union_left (s₁ := S) (s₂ := T))
    have h4 := hx.2 T
    have h5 := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := x)
    linarith

end Topkis.ConvexGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Tight sets and the relation of a payoff vector

Topkis, *Supermodularity and Complementarity*, Section 5.2.3 (pp. 225-228).

* `claim_5_2_core_iff_max_excess`: a feasible payoff vector is in the core exactly when the maximum
  of the supermodular function `f S - ∑ i ∈ S, y i` is not positive.
* `claim_5_2_tight_iff_max`, `claim_5_2_tight_sublattice`: for `y` in the core the `y`-tight sets
  are the maximizers of this function, and they form a sublattice.
* `claim_5_2_tight_converse`: every sublattice that contains `∅` and `N` is the collection of
  tight sets of some convex game and some vector of its core.
* `tightHull f y i` is the book's `B(y, i)`, `TightLE f y` the relation `≼^y`, and
  `tightCovers f y i` the set `C(y, i)`. The last definition removes `i` itself; read literally,
  the formula on p. 228 puts `i` into `C(y, i)` (`claim_5_2_covers_printed_false`).
* `core_transfer`: if `i ∈ B(y, j)`, then a small amount can be moved from `j` to `i` without
  leaving the core.
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

variable {ι : Type*}

/-! ### The excess function and membership in the core -/

/-- The function `g S = f S - ∑ i ∈ S, y i` of p. 226. -/
def excess (f : Finset ι → ℝ) (y : ι → ℝ) (S : Finset ι) : ℝ :=
  f S - ∑ i ∈ S, y i

/-- **Topkis, p. 226**: the function `g` is supermodular. -/
theorem claim_5_2_excess_supermodular [DecidableEq ι] {f : Finset ι → ℝ}
    (h : SupermodularOn f Set.univ) (y : ι → ℝ) : SupermodularOn (excess f y) Set.univ := by
  intro S _ T _
  have h1 : f S + f T ≤ f (S ∪ T) + f (S ∩ T) := h (Set.mem_univ S) (Set.mem_univ T)
  have h2 := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := y)
  change f S - ∑ i ∈ S, y i + (f T - ∑ i ∈ T, y i) ≤
    f (S ∪ T) - ∑ i ∈ S ∪ T, y i + (f (S ∩ T) - ∑ i ∈ S ∩ T, y i)
  linarith

variable [Fintype ι]

/-- **Topkis, pp. 226-227**: let `y` be a feasible payoff vector and let `S'` maximize `g`. Then `y`
is in the core if and only if `g S' ≤ 0`; and if `g S' > 0`, then `S'` receives less than its own
value. -/
theorem claim_5_2_core_iff_max_excess {f : Finset ι → ℝ} {y : ι → ℝ}
    (hy : ∑ i, y i = f Finset.univ) {S' : Finset ι}
    (hS : S' ∈ argmaxOn (excess f y) Set.univ) :
    (y ∈ core f ↔ excess f y S' ≤ 0) ∧
      (0 < excess f y S' → ∑ i ∈ S', y i < f S' ∧ y ∉ core f) := by
  have key : y ∈ core f ↔ excess f y S' ≤ 0 := by
    rw [mem_core]
    constructor
    · exact fun h => sub_nonpos.2 (h.2 S')
    · exact fun h => ⟨hy, fun S => sub_nonpos.1 ((hS.2 S (Set.mem_univ S)).trans h)⟩
  exact ⟨key, fun h => ⟨sub_pos.1 h, fun h' => absurd (key.1 h') (not_le.2 h)⟩⟩

/-- **Topkis, p. 225**: a payoff vector is not in the core exactly when it is not feasible or some
coalition receives less than its own value. -/
theorem claim_5_2_not_mem_core_iff {f : Finset ι → ℝ} {y : ι → ℝ} :
    y ∉ core f ↔ ∑ i, y i ≠ f Finset.univ ∨ ∃ S : Finset ι, ∑ i ∈ S, y i < f S := by
  rw [mem_core, not_and_or]
  simp only [not_forall, not_le, ne_eq]

omit [Fintype ι] in
/-- **Topkis, pp. 223-224**: the core of a game with `n` players has `2ⁿ` inequalities, and for 40
players this number exceeds `10¹²`. -/
theorem claim_5_2_constraint_count :
    (∀ n : ℕ, Fintype.card (Finset (Fin n)) = 2 ^ n) ∧
      10 ^ 12 < Fintype.card (Finset (Fin 40)) := by
  have h : ∀ n : ℕ, Fintype.card (Finset (Fin n)) = 2 ^ n := fun n => by
    rw [Fintype.card_finset, Fintype.card_fin]
  exact ⟨h, by rw [h]; norm_num⟩

/-! ### Tight sets -/

omit [Fintype ι] in
/-- The empty set is tight. -/
theorem isTight_empty {f : Finset ι → ℝ} (h0 : f ∅ = 0) (y : ι → ℝ) : IsTight f y ∅ := by
  simp [IsTight, h0]

/-- The set of all players is tight for every vector of the core. -/
theorem isTight_univ {f : Finset ι → ℝ} {y : ι → ℝ} (hy : y ∈ core f) :
    IsTight f y Finset.univ :=
  (mem_core.1 hy).1

/-- **Topkis, p. 227**: for `y` in the core the `y`-tight sets are the maximizers of `g`. -/
theorem claim_5_2_tight_iff_max {f : Finset ι → ℝ} (h0 : f ∅ = 0) {y : ι → ℝ} (hy : y ∈ core f)
    (S : Finset ι) : IsTight f y S ↔ S ∈ argmaxOn (excess f y) Set.univ := by
  have h1 := (mem_core.1 hy).2
  refine ⟨fun h => ⟨Set.mem_univ S, fun T _ => ?_⟩, fun h => ?_⟩
  · have := h1 T
    unfold IsTight at h
    unfold excess
    linarith
  · have h2 := h.2 ∅ (Set.mem_univ _)
    have h3 := h1 S
    simp only [excess, h0, Finset.sum_empty, sub_zero] at h2
    unfold IsTight
    linarith

/-- The union and the intersection of tight sets are tight. -/
theorem isTight_union_inter [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) {y : ι → ℝ}
    (hy : y ∈ core f) {S T : Finset ι} (hS : IsTight f y S) (hT : IsTight f y T) :
    IsTight f y (S ∪ T) ∧ IsTight f y (S ∩ T) := by
  have h1 := convexGame_union_inter h S T
  have h2 := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := y)
  have h3 := (mem_core.1 hy).2 (S ∪ T)
  have h4 := (mem_core.1 hy).2 (S ∩ T)
  unfold IsTight at *
  constructor <;> linarith

/-- **Topkis, p. 227** (from Theorem 2.7.1): for `y` in the core of a convex game the `y`-tight sets
form a sublattice of the set of all coalitions. -/
theorem claim_5_2_tight_sublattice [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {y : ι → ℝ} (hy : y ∈ core f) : IsSublattice {S | IsTight f y S} where
  supClosed := fun _ hS _ hT => (isTight_union_inter h hy hS hT).1
  infClosed := fun _ hS _ hT => (isTight_union_inter h hy hS hT).2

/-- Unions of families of tight sets are tight. -/
theorem isTight_biUnion [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) {y : ι → ℝ}
    (hy : y ∈ core f) {κ : Type*} (s : Finset κ) (B : κ → Finset ι)
    (hB : ∀ k ∈ s, IsTight f y (B k)) : IsTight f y (s.biUnion B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTight_empty h.empty y
  | insert a s _ ih =>
    rw [Finset.biUnion_insert]
    exact (isTight_union_inter h hy (hB a (Finset.mem_insert_self a s))
      (ih fun k hk => hB k (Finset.mem_insert_of_mem hk))).1

/-! ### Every sublattice is a collection of tight sets -/

open Classical in
/-- The largest member of a family that is contained in `S`, as a union. -/
noncomputable def innerSet (L : Set (Finset ι)) (S : Finset ι) : Finset ι :=
  (Finset.univ.filter fun Z => Z ∈ L ∧ Z ⊆ S).biUnion id

/-- The members of a family inside `S` are contained in `innerSet L S`. -/
theorem subset_innerSet {L : Set (Finset ι)} {S Z : Finset ι} (hZ : Z ∈ L) (hZS : Z ⊆ S) :
    Z ⊆ innerSet L S := by
  classical
  exact Finset.subset_biUnion_of_mem id (Finset.mem_filter.2 ⟨Finset.mem_univ Z, hZ, hZS⟩)

/-- The set `innerSet L S` is contained in `S`. -/
theorem innerSet_subset (L : Set (Finset ι)) (S : Finset ι) : innerSet L S ⊆ S := by
  classical
  exact Finset.biUnion_subset.2 fun Z hZ => (Finset.mem_filter.1 hZ).2.2

/-- For a sublattice that contains the empty set, `innerSet L S` is a member. -/
theorem innerSet_mem [DecidableEq ι] {L : Set (Finset ι)} (hL : IsSublattice L) (h0 : ∅ ∈ L)
    (S : Finset ι) : innerSet L S ∈ L := by
  classical
  have key : ∀ s : Finset (Finset ι), (∀ Z ∈ s, Z ∈ L) → s.biUnion id ∈ L := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using h0
    | insert a s _ ih =>
      intro hs
      rw [Finset.biUnion_insert]
      exact hL.supClosed (hs a (Finset.mem_insert_self a s))
        (ih fun Z hZ => hs Z (Finset.mem_insert_of_mem hZ))
  have h := key (Finset.univ.filter fun Z => Z ∈ L ∧ Z ⊆ S) fun Z hZ =>
    (Finset.mem_filter.1 hZ).2.1
  unfold innerSet
  convert h

/-- The characteristic function `S ↦ max {|Z| : Z ∈ L, Z ⊆ S}` of p. 227. -/
noncomputable def sublatticeGame (L : Set (Finset ι)) (S : Finset ι) : ℝ :=
  ((innerSet L S).card : ℝ)

/-- The value of `sublatticeGame` is the maximum in the book. -/
theorem sublatticeGame_isGreatest [DecidableEq ι] {L : Set (Finset ι)} (hL : IsSublattice L)
    (h0 : ∅ ∈ L) (S : Finset ι) :
    IsGreatest {x : ℝ | ∃ Z ∈ L, Z ⊆ S ∧ x = (Z.card : ℝ)} (sublatticeGame L S) := by
  refine ⟨⟨_, innerSet_mem hL h0 S, innerSet_subset L S, rfl⟩, ?_⟩
  rintro _ ⟨Z, hZ, hZS, rfl⟩
  exact Nat.cast_le.2 (Finset.card_le_card (subset_innerSet hZ hZS))

/-- **Topkis, p. 227** (Bixby, Cunningham and Topkis; Monma and Topkis): let `L` be a sublattice of
the set of coalitions with `∅` and `N` as members. The game `S ↦ max {|Z| : Z ∈ L, Z ⊆ S}` is
convex, the vector with all payoffs `1` is in its core, and its tight sets are the members of
`L`. -/
theorem claim_5_2_tight_converse [DecidableEq ι] {L : Set (Finset ι)} (hL : IsSublattice L)
    (h0 : ∅ ∈ L) (h1 : Finset.univ ∈ L) :
    IsConvexGame (sublatticeGame L) ∧ (fun _ => 1) ∈ core (sublatticeGame L) ∧
      {S | IsTight (sublatticeGame L) (fun _ => 1) S} = L := by
  have huniv : innerSet L Finset.univ = Finset.univ :=
    Finset.univ_subset_iff.1 (subset_innerSet h1 subset_rfl)
  refine ⟨⟨?_, fun S _ T _ => ?_⟩, mem_core.2 ⟨?_, fun S => ?_⟩, Set.ext fun S => ?_⟩
  · have : innerSet L ∅ = ∅ := Finset.subset_empty.1 (innerSet_subset L ∅)
    simp [sublatticeGame, this]
  · have h2 : innerSet L S ∪ innerSet L T ⊆ innerSet L (S ∪ T) :=
      subset_innerSet (hL.supClosed (innerSet_mem hL h0 S) (innerSet_mem hL h0 T))
        (Finset.union_subset_union (innerSet_subset L S) (innerSet_subset L T))
    have h3 : innerSet L S ∩ innerSet L T ⊆ innerSet L (S ∩ T) :=
      subset_innerSet (hL.infClosed (innerSet_mem hL h0 S) (innerSet_mem hL h0 T))
        (Finset.inter_subset_inter (innerSet_subset L S) (innerSet_subset L T))
    have h4 := Finset.card_le_card h2
    have h5 := Finset.card_le_card h3
    have h6 := Finset.card_union_add_card_inter (innerSet L S) (innerSet L T)
    change sublatticeGame L S + sublatticeGame L T ≤
      sublatticeGame L (S ∪ T) + sublatticeGame L (S ∩ T)
    unfold sublatticeGame
    exact_mod_cast (by omega : (innerSet L S).card + (innerSet L T).card ≤
      (innerSet L (S ∪ T)).card + (innerSet L (S ∩ T)).card)
  · simp [sublatticeGame, huniv]
  · simpa [sublatticeGame] using Finset.card_le_card (innerSet_subset L S)
  · simp only [Set.mem_ofPred_eq, IsTight, sublatticeGame, Finset.sum_const, nsmul_eq_mul, mul_one,
      Nat.cast_inj]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← Finset.eq_of_subset_of_card_le (innerSet_subset L S) h.le]
      exact innerSet_mem hL h0 S
    · rw [(innerSet_subset L S).antisymm (subset_innerSet h subset_rfl)]

/-! ### The sets `B(y, i)` and the relation `≼^y` -/

open Classical in
/-- The set `B(y, i)` (Topkis, p. 227): the intersection of all `y`-tight sets that contain `i`. By
the convention on p. 228 it is empty if there is no such set. -/
noncomputable def tightHull (f : Finset ι → ℝ) (y : ι → ℝ) (i : ι) : Finset ι :=
  Finset.univ.filter fun j =>
    (∃ S, i ∈ S ∧ IsTight f y S) ∧ ∀ S, i ∈ S → IsTight f y S → j ∈ S

/-- Membership in `B(y, i)`. -/
theorem mem_tightHull {f : Finset ι → ℝ} {y : ι → ℝ} {i j : ι} : j ∈ tightHull f y i ↔
    (∃ S, i ∈ S ∧ IsTight f y S) ∧ ∀ S, i ∈ S → IsTight f y S → j ∈ S := by
  simp [tightHull]

/-- **Topkis, p. 228**: if `B(y, i)` is not empty, then `i` is a member. -/
theorem claim_5_2_self_mem_of_nonempty {f : Finset ι → ℝ} {y : ι → ℝ} {i : ι}
    (h : (tightHull f y i).Nonempty) : i ∈ tightHull f y i := by
  obtain ⟨j, hj⟩ := h
  exact mem_tightHull.2 ⟨(mem_tightHull.1 hj).1, fun _ hS _ => hS⟩

/-- **Topkis, p. 228**: for `y` in the core `i` is in `B(y, i)`, so `B(y, i)` is not empty. -/
theorem claim_5_2_self_mem {f : Finset ι → ℝ} {y : ι → ℝ} (hy : y ∈ core f) (i : ι) :
    i ∈ tightHull f y i :=
  mem_tightHull.2 ⟨⟨_, Finset.mem_univ i, isTight_univ hy⟩, fun _ hS _ => hS⟩

/-- The set `B(y, i)` is contained in each tight set that contains `i`. -/
theorem tightHull_subset {f : Finset ι → ℝ} {y : ι → ℝ} {i : ι} {S : Finset ι} (hi : i ∈ S)
    (hS : IsTight f y S) : tightHull f y i ⊆ S :=
  fun _ hj => (mem_tightHull.1 hj).2 S hi hS

/-- **Topkis, p. 228**: for `y` in the core of a convex game each `B(y, i)` is `y`-tight. -/
theorem claim_5_2_tightHull_tight [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {y : ι → ℝ} (hy : y ∈ core f) (i : ι) : IsTight f y (tightHull f y i) := by
  classical
  have key : ∀ s : Finset (Finset ι), (∀ S ∈ s, IsTight f y S) →
      IsTight f y (Finset.univ.filter fun j => ∀ S ∈ s, j ∈ S) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using isTight_univ hy
    | insert a s _ ih =>
      intro hs
      have h1 := (isTight_union_inter h hy (hs a (Finset.mem_insert_self a s))
        (ih fun S hS => hs S (Finset.mem_insert_of_mem hS))).2
      convert h1 using 1
      ext j
      simp
  have h1 := key (Finset.univ.filter fun S => i ∈ S ∧ IsTight f y S) fun S hS =>
    (Finset.mem_filter.1 hS).2.2
  convert h1 using 1
  ext j
  rw [mem_tightHull]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_imp]
  exact ⟨fun h => h.2, fun h => ⟨⟨_, Finset.mem_univ i, isTight_univ hy⟩, h⟩⟩

/-- The relation `i' ≼^y i''` (Topkis, p. 228): `B(y, i')` is a subset of `B(y, i'')`. -/
def TightLE (f : Finset ι → ℝ) (y : ι → ℝ) (i' i'' : ι) : Prop :=
  tightHull f y i' ⊆ tightHull f y i''

/-- **Topkis, p. 228**: when `B(y, i')` is not empty, `i' ≼^y i''` means that `i'` is in
`B(y, i'')`. -/
theorem claim_5_2_tightLE_iff {f : Finset ι → ℝ} {y : ι → ℝ} {i' i'' : ι}
    (h : (tightHull f y i').Nonempty) : TightLE f y i' i'' ↔ i' ∈ tightHull f y i'' := by
  refine ⟨fun h1 => h1 (claim_5_2_self_mem_of_nonempty h), fun h1 j hj => ?_⟩
  rw [mem_tightHull] at h1 hj ⊢
  exact ⟨h1.1, fun S hS hT => hj.2 S (h1.2 S hS hT) hT⟩

/-- For `y` in the core, `i' ≼^y i''` means that `i'` is in `B(y, i'')`. -/
theorem tightLE_iff_mem {f : Finset ι → ℝ} {y : ι → ℝ} (hy : y ∈ core f) {i' i'' : ι} :
    TightLE f y i' i'' ↔ i' ∈ tightHull f y i'' :=
  claim_5_2_tightLE_iff ⟨_, claim_5_2_self_mem hy i'⟩

/-- For `y` in the core, `i' ≼^y i''` means that each tight set with `i''` contains `i'`. -/
theorem tightLE_iff_forall {f : Finset ι → ℝ} {y : ι → ℝ} (hy : y ∈ core f) {i' i'' : ι} :
    TightLE f y i' i'' ↔ ∀ S, i'' ∈ S → IsTight f y S → i' ∈ S := by
  rw [tightLE_iff_mem hy, mem_tightHull]
  exact ⟨fun h => h.2, fun h => ⟨⟨_, Finset.mem_univ _, isTight_univ hy⟩, h⟩⟩

/-- **Topkis, p. 229** (first part of the proof of Theorem 5.2.9): the relation `≼^y` is reflexive
and transitive, for every payoff vector. -/
theorem claim_5_2_tightLE_preorder (f : Finset ι → ℝ) (y : ι → ℝ) : IsPreorder ι (TightLE f y) where
  refl _ := subset_rfl
  trans _ _ _ h1 h2 := subset_trans h1 h2

/-- For `y` in the core of a convex game a set is tight exactly when it contains `B(y, i)` for each
member `i`. -/
theorem isTight_iff_closed [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) {y : ι → ℝ}
    (hy : y ∈ core f) {S : Finset ι} : IsTight f y S ↔ ∀ i ∈ S, tightHull f y i ⊆ S := by
  refine ⟨fun hS i hi => tightHull_subset hi hS, fun hS => ?_⟩
  have h1 := isTight_biUnion h hy S (tightHull f y) fun i _ => claim_5_2_tightHull_tight h hy i
  rwa [(Finset.biUnion_subset.2 hS).antisymm fun i hi =>
    Finset.mem_biUnion.2 ⟨i, hi, claim_5_2_self_mem hy i⟩] at h1

/-! ### The sets `C(y, i)` -/

open Classical in
/-- The set `C(y, i)` (Topkis, p. 228) of the players that `i` covers for the relation `≼^y`: the
members `i'` of `B(y, i)` other than `i` for which there is no `i'' ∈ B(y, i) \ {i}` with
`i' ∈ B(y, i'') \ {i''}`. -/
noncomputable def tightCovers (f : Finset ι → ℝ) (y : ι → ℝ) (i : ι) : Finset ι :=
  Finset.univ.filter fun i' => (i' ∈ tightHull f y i ∧ i' ≠ i) ∧
    ¬ ∃ i'', (i'' ∈ tightHull f y i ∧ i'' ≠ i) ∧ i' ∈ tightHull f y i'' ∧ i' ≠ i''

/-- Membership in `C(y, i)`. -/
theorem mem_tightCovers {f : Finset ι → ℝ} {y : ι → ℝ} {i i' : ι} : i' ∈ tightCovers f y i ↔
    (i' ∈ tightHull f y i ∧ i' ≠ i) ∧
      ¬ ∃ i'', (i'' ∈ tightHull f y i ∧ i'' ≠ i) ∧ i' ∈ tightHull f y i'' ∧ i' ≠ i'' := by
  simp [tightCovers]

/-- **Topkis, p. 228**: for `y` in the core, `C(y, i)` consists of the players covered by `i`: those
strictly below `i` with no player strictly between. -/
theorem claim_5_2_covers_iff {f : Finset ι → ℝ} {y : ι → ℝ} (hy : y ∈ core f) {i i' : ι} :
    i' ∈ tightCovers f y i ↔ (TightLE f y i' i ∧ i' ≠ i) ∧
      ¬ ∃ i'', (TightLE f y i'' i ∧ i'' ≠ i) ∧ TightLE f y i' i'' ∧ i' ≠ i'' := by
  simp only [mem_tightCovers, tightLE_iff_mem hy]

/-! ### Moving a payoff from one player to another -/

/-- The payoff vector `y` after player `j` gives the amount `t` to player `i`. -/
def transfer [DecidableEq ι] (y : ι → ℝ) (i j : ι) (t : ℝ) (k : ι) : ℝ :=
  y k + t * ((if k = i then 1 else 0) - if k = j then 1 else 0)

omit [Fintype ι] in
/-- The payoff of a coalition after a transfer. -/
theorem sum_transfer [DecidableEq ι] (y : ι → ℝ) (i j : ι) (t : ℝ) (S : Finset ι) :
    ∑ k ∈ S, transfer y i j t k =
      ∑ k ∈ S, y k + t * ((if i ∈ S then 1 else 0) - if j ∈ S then 1 else 0) := by
  simp only [transfer, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_ite_eq']

omit [Fintype ι] in
/-- The receiver gets `t` more. -/
theorem transfer_fst [DecidableEq ι] {i j : ι} (h : i ≠ j) (y : ι → ℝ) (t : ℝ) :
    transfer y i j t i = y i + t := by
  simp [transfer, h]

omit [Fintype ι] in
/-- The giver gets `t` less. -/
theorem transfer_snd [DecidableEq ι] {i j : ι} (h : i ≠ j) (y : ι → ℝ) (t : ℝ) :
    transfer y i j t j = y j - t := by
  simp [transfer, h.symm]; ring

omit [Fintype ι] in
/-- The other players keep their payoffs. -/
theorem transfer_of_ne [DecidableEq ι] {i j k : ι} (hi : k ≠ i) (hj : k ≠ j) (y : ι → ℝ)
    (t : ℝ) : transfer y i j t k = y k := by
  simp [transfer, hi, hj]

/-- A linear function after a transfer. -/
theorem transfer_linear [DecidableEq ι] (r y : ι → ℝ) (i j : ι) (t : ℝ) :
    ∑ k, r k * transfer y i j t k = ∑ k, r k * y k + t * (r i - r j) := by
  have : ∀ k, r k * transfer y i j t k = r k * y k +
      ((if k = i then t * r k else 0) - if k = j then t * r k else 0) := fun k => by
    unfold transfer; split_ifs <;> ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_le_of_finite {κ : Type*} [Finite κ] {g : κ → ℝ} (h : ∀ k, 0 < g k) :
    ∃ δ, 0 < δ ∧ ∀ k, δ ≤ g k := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact ⟨1, one_pos, fun k => hκ.elim k⟩
  · obtain ⟨k, hk⟩ := Finite.exists_min g
    exact ⟨g k, h k, hk⟩

/-- If every tight set with `j` contains `i`, then `j` can give a small amount to `i` and the payoff
vector stays in the core. -/
theorem core_transfer [DecidableEq ι] {f : Finset ι → ℝ} {y : ι → ℝ} (hy : y ∈ core f) {i j : ι}
    (hij : TightLE f y i j) :
    ∃ δ, 0 < δ ∧ ∀ t, 0 ≤ t → t ≤ δ → transfer y i j t ∈ core f := by
  have h1 := mem_core.1 hy
  rw [tightLE_iff_forall hy] at hij
  obtain ⟨δ, hδ, hle⟩ := exists_pos_le_of_finite
    (g := fun S : {S // ¬ IsTight f y S} => ∑ k ∈ S.1, y k - f S.1) fun S =>
      sub_pos.2 (lt_of_le_of_ne (h1.2 S.1) fun e => S.2 e.symm)
  refine ⟨δ, hδ, fun t ht htδ => mem_core.2 ⟨?_, fun S => ?_⟩⟩
  · rw [sum_transfer]; simp [h1.1]
  · rw [sum_transfer]
    by_cases hS : IsTight f y S
    · have h2 := hij S
      unfold IsTight at hS h2
      by_cases hj : j ∈ S
      · simp [hj, h2 hj hS, hS]
      · simp only [hj, ↓reduceIte, sub_zero, hS]
        split_ifs <;> linarith
    · have h2 := hle ⟨S, hS⟩
      simp only at h2
      split_ifs <;> linarith

/-! ### The formula for `C(y, i)` as printed -/

/-- **Topkis, p. 228**, as printed: "`i'` is in `C(y, i)` if and only if `i'` is in `B(y, i)` and
there is no `i''` in `B(y, i) \ {i}` with `i'` in `B(y, i'') \ {i''}`". Read literally this puts `i`
itself into `C(y, i)`, here for one player and `f = 0`, although no element covers itself. -/
theorem claim_5_2_covers_printed_false :
    ¬ ∀ (f : Finset (Fin 1) → ℝ) (y : Fin 1 → ℝ), IsConvexGame f → y ∈ core f → ∀ i i' : Fin 1,
      (i' ∈ tightCovers f y i ↔ i' ∈ tightHull f y i ∧
        ¬ ∃ i'', (i'' ∈ tightHull f y i ∧ i'' ≠ i) ∧ i' ∈ tightHull f y i'' ∧ i' ≠ i'') := by
  intro h
  have h1 : (fun _ => 0 : Fin 1 → ℝ) ∈ core (fun _ => 0) := mem_core.2 (by simp)
  have h2 := (h (fun _ => 0) (fun _ => 0) ⟨rfl, fun _ _ _ _ => by simp⟩ h1 0 0).2
    ⟨claim_5_2_self_mem h1 0, fun ⟨i, hi, _⟩ => hi.2 (Subsingleton.elim i 0)⟩
  exact (mem_tightCovers.1 h2).1.2 rfl

end Topkis.ConvexGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The order of the players at an extreme point of the core

Topkis, *Supermodularity and Complementarity*, Section 5.2.3 (pp. 228-231).

* `IsCompatible`: a permutation is compatible with a relation. `claim_5_2_exists_compatible` gives
  one for each partial order, and `claim_5_2_compatible_iff_minimal` describes them by the
  construction of p. 228, which picks minimal elements one after the other.
* `swapPlayers π i' i''` is the book's `τ(π, i', i'')`; for consecutive players it is `exchange`.
  `claim_5_2_swap_payoffs` gives the payoffs after the swap.
* Theorem 5.2.9(a)-(f): the extreme points of the core of a convex game are the vectors of the core
  for which `≼^y` is a partial order; the greedy algorithm generates `y` with the compatible
  permutations and no others; the orders are linear exactly for strictly supermodular functions.
* `claim_5_2_cover_permutation`, `claim_5_2_two_components`,
  `claim_5_2_two_components_permutation`: the text on p. 230 before Theorem 5.2.10.
* `theorem_5_2_10`: the linear functions that an extreme point maximizes over the core.
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

variable {ι : Type*} [Fintype ι]

/-! ### Compatible permutations -/

/-- The permutation `π` is **compatible** with the relation `r` (Topkis, p. 228): a player strictly
below another one comes first. -/
def IsCompatible (r : ι → ι → Prop) (π : Fin (Fintype.card ι) ≃ ι) : Prop :=
  ∀ j' j'' : Fin (Fintype.card ι), r (π j') (π j'') → π j' ≠ π j'' → j' < j''

/-- Compatibility in terms of the positions of the players. -/
theorem isCompatible_iff {r : ι → ι → Prop} {π : Fin (Fintype.card ι) ≃ ι} :
    IsCompatible r π ↔ ∀ a b, r a b → a ≠ b → π.symm a < π.symm b := by
  refine ⟨fun h a b hab hne => h _ _ (by simpa using hab) (by simpa using hne),
    fun h j k hr hn => ?_⟩
  simpa using h _ _ hr hn

/-- For a partial order and a function that increases with it, some compatible permutation lists the
players by increasing values of the function. -/
theorem exists_compatible_monotone {r : ι → ι → Prop} (hr : IsPartialOrder ι r) {κ : Type*}
    [LinearOrder κ] (k : ι → κ) (hk : ∀ i j, r i j → k i ≤ k j) :
    ∃ π : Fin (Fintype.card ι) ≃ ι, IsCompatible r π ∧ Monotone fun j => k (π j) := by
  classical
  obtain ⟨π, hπ⟩ := exists_perm_monotone fun i : ι =>
    toLex (k i, (Finset.univ.filter fun l => r l i).card)
  refine ⟨π, isCompatible_iff.2 fun a b hab hne => ?_, fun i j hij => ?_⟩
  · by_contra hlt
    have h1 := hπ (not_lt.1 hlt)
    simp only [Equiv.apply_symm_apply] at h1
    have h2 : (Finset.univ.filter fun l => r l a).card <
        (Finset.univ.filter fun l => r l b).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun l hl => ?_) |>.2 ⟨b, ?_, ?_⟩)
      · rw [Finset.mem_filter] at hl ⊢
        exact ⟨hl.1, _root_.trans hl.2 hab⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ b, refl b⟩
      · exact fun hb => hne (antisymm hab (Finset.mem_filter.1 hb).2)
    rcases (Prod.Lex.toLex_le_toLex.1 h1) with h3 | h3
    · exact absurd (hk a b hab) (not_le.2 h3)
    · exact absurd h3.2 (not_le.2 h2)
  · rcases Prod.Lex.toLex_le_toLex.1 (hπ hij) with h3 | h3
    · exact h3.le
    · exact h3.1.le

/-- **Topkis, p. 228**: every partial order on the players has a compatible permutation. -/
theorem claim_5_2_exists_compatible {r : ι → ι → Prop} (hr : IsPartialOrder ι r) :
    ∃ π : Fin (Fintype.card ι) ≃ ι, IsCompatible r π :=
  (exists_compatible_monotone hr (fun _ => 0) fun _ _ _ => le_rfl).imp fun _ h => h.1

/-- **Topkis, p. 228**: the construction of a compatible permutation. The permutation `π` is
compatible with a relation exactly when each `π(j)` is a minimal element of the set of players that
remain after the choice of `π(1), …, π(j - 1)`. -/
theorem claim_5_2_compatible_iff_minimal {r : ι → ι → Prop} {π : Fin (Fintype.card ι) ≃ ι} :
    IsCompatible r π ↔ ∀ j : Fin (Fintype.card ι), ∀ i, i ∉ ahead π j → r i (π j) → i = π j := by
  rw [isCompatible_iff]
  constructor
  · intro h j i hi hr
    by_contra hne
    have := h i (π j) hr hne
    rw [Equiv.symm_apply_apply] at this
    exact hi (mem_ahead.2 this)
  · intro h a b hab hne
    by_contra hlt
    refine hne ?_
    have := h (π.symm b) a (fun ha => hlt (Fin.lt_def.2 (mem_ahead.1 ha))) (by simpa using hab)
    simpa using this

/-! ### Two players change places -/

/-- The permutation `τ(π, i', i'')` (Topkis, p. 228): the players `i'` and `i''` change places. -/
def swapPlayers [DecidableEq ι] (π : Fin (Fintype.card ι) ≃ ι) (i' i'' : ι) :
    Fin (Fintype.card ι) ≃ ι :=
  π.trans (Equiv.swap i' i'')

/-- For consecutive players `swapPlayers` is `exchange`. -/
theorem swapPlayers_eq_exchange [DecidableEq ι] (π : Fin (Fintype.card ι) ≃ ι) {j : ℕ}
    (hj : j + 1 < Fintype.card ι) :
    swapPlayers π (π ⟨j, by omega⟩) (π ⟨j + 1, hj⟩) = exchange π j hj := by
  ext x
  simp [swapPlayers, exchange, π.injective.map_swap]

/-- Two exchanges at the same place cancel. -/
theorem exchange_exchange (π : Fin (Fintype.card ι) ≃ ι) {j : ℕ} (hj : j + 1 < Fintype.card ι) :
    exchange (exchange π j hj) j hj = π := by
  ext x
  simp [exchange]

/-- The exchange changes the order of one pair of players only. -/
theorem exchange_symm_lt_iff (π : Fin (Fintype.card ι) ≃ ι) {j : ℕ} (hj : j + 1 < Fintype.card ι)
    {a b : ι} (h1 : ¬ (a = π ⟨j, by omega⟩ ∧ b = π ⟨j + 1, hj⟩))
    (h2 : ¬ (a = π ⟨j + 1, hj⟩ ∧ b = π ⟨j, by omega⟩)) :
    (exchange π j hj).symm a < (exchange π j hj).symm b ↔ π.symm a < π.symm b := by
  have e : ∀ c, (exchange π j hj).symm c =
      Equiv.swap (⟨j, by omega⟩ : Fin (Fintype.card ι)) ⟨j + 1, hj⟩ (π.symm c) := fun c => by
    simp [exchange]
  simp only [← Equiv.symm_apply_eq] at h1 h2
  rw [e, e]
  generalize π.symm a = p at *
  generalize π.symm b = q at *
  simp only [Equiv.swap_apply_def, Fin.lt_def, Fin.ext_iff] at *
  split_ifs <;> simp only at * <;> omega

/-- In terms of payoffs, an exchange is a transfer of `exchangeGain`. -/
theorem greedy_exchange_eq_transfer [DecidableEq ι] (f : Finset ι → ℝ)
    (π : Fin (Fintype.card ι) ≃ ι) {j : ℕ} (hj : j + 1 < Fintype.card ι) :
    greedy f (exchange π j hj) =
      transfer (greedy f π) (π ⟨j, by omega⟩) (π ⟨j + 1, hj⟩) (exchangeGain f π j hj) := by
  have hne : π ⟨j, by omega⟩ ≠ π ⟨j + 1, hj⟩ := fun h => by
    have := Fin.ext_iff.1 (π.injective h); simp at this
  funext i
  by_cases h1 : i = π ⟨j, by omega⟩
  · rw [h1, greedy_exchange_fst_eq, transfer_fst hne]
  by_cases h2 : i = π ⟨j + 1, hj⟩
  · rw [h2, greedy_exchange_snd_eq, transfer_snd hne]
  · rw [greedy_exchange_of_ne f π hj h1 h2, transfer_of_ne h1 h2]

/-- **Topkis, p. 228**: the payoffs after two consecutive players `i'` and `i''` change places. Here
`A` is the set of the players before `i'`. -/
theorem claim_5_2_swap_payoffs [DecidableEq ι] (f : Finset ι → ℝ) (π : Fin (Fintype.card ι) ≃ ι)
    {j : ℕ} (hj : j + 1 < Fintype.card ι) {i' i'' : ι} (h' : π ⟨j, by omega⟩ = i')
    (h'' : π ⟨j + 1, hj⟩ = i'') {A : Finset ι} (hA : A = ahead π j) :
    greedy f (swapPlayers π i' i'') i' =
        greedy f π i' + f (A ∪ {i', i''}) - f (A ∪ {i''}) - f (A ∪ {i'}) + f A ∧
      greedy f (swapPlayers π i' i'') i'' =
        greedy f π i'' - f (A ∪ {i', i''}) + f (A ∪ {i'}) + f (A ∪ {i''}) - f A ∧
      ∀ i, i ≠ i' → i ≠ i'' → greedy f (swapPlayers π i' i'') i = greedy f π i := by
  have e1 := ahead_succ π ⟨j, by omega⟩
  have e2 := ahead_succ π ⟨j + 1, hj⟩
  simp only [add_assoc, Nat.reduceAdd] at e1 e2
  have s1 : A ∪ {i'} = ahead π (j + 1) := by
    rw [e1, hA, h', Finset.union_comm, Finset.insert_eq]
  have s2 : A ∪ {i''} = insert (π ⟨j + 1, hj⟩) (ahead π j) := by
    rw [hA, h'', Finset.union_comm, Finset.insert_eq]
  have s3 : A ∪ {i', i''} = ahead π (j + 2) := by
    rw [e2, e1, hA, h', h'']
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [s1, s2, s3, hA, ← h', ← h'', swapPlayers_eq_exchange]
  refine ⟨?_, ?_, fun i h1 h2 => greedy_exchange_of_ne f π hj h1 h2⟩
  · rw [greedy_exchange_fst_eq, exchangeGain]; ring
  · rw [greedy_exchange_snd_eq, exchangeGain]; ring

/-! ### Theorem 5.2.9 -/

/-- The sets of first players are tight for the greedy payoff vector. -/
theorem isTight_ahead {f : Finset ι → ℝ} (h0 : f ∅ = 0) (π : Fin (Fintype.card ι) ≃ ι) {j : ℕ}
    (hj : j ≤ Fintype.card ι) : IsTight f (greedy f π) (ahead π j) :=
  lemma_5_2_1_a h0 π hj

/-- A payoff vector for which all sets of first players are tight is the greedy payoff vector. -/
theorem eq_greedy_of_tight {f : Finset ι → ℝ} (h0 : f ∅ = 0) {π : Fin (Fintype.card ι) ≃ ι}
    {y : ι → ℝ} (h : ∀ j ≤ Fintype.card ι, IsTight f y (ahead π j)) : y = greedy f π :=
  eq_of_sum_ahead_eq (π := π) fun j hj => by
    rw [lemma_5_2_1_a h0 π hj]; exact h j hj

/-- If the greedy algorithm generates `y` with `π`, then `i' ≼^y i''` implies that `i'` is not after
`i''` in `π`. -/
theorem greedy_tightLE_pos {f : Finset ι → ℝ} (h0 : f ∅ = 0) {π : Fin (Fintype.card ι) ≃ ι}
    (hπ : greedy f π ∈ core f) {a b : ι} (hab : TightLE f (greedy f π) a b) :
    π.symm a ≤ π.symm b := by
  have h1 := (tightLE_iff_forall hπ).1 hab (ahead π (π.symm b + 1))
    (mem_ahead.2 (Nat.lt_succ_self _)) (isTight_ahead h0 π (π.symm b).2)
  exact Fin.le_def.2 (Nat.lt_succ_iff.1 (mem_ahead.1 h1))

/-- **Theorem 5.2.9(d)** (Topkis, p. 229): if the greedy algorithm generates the extreme point `y`
with the permutation `π`, then `π` is compatible with `≼^y`. -/
theorem theorem_5_2_9_d {f : Finset ι → ℝ} (h0 : f ∅ = 0) {y : ι → ℝ}
    (hy : y ∈ (core f).extremePoints ℝ) {π : Fin (Fintype.card ι) ≃ ι} (hπ : y = greedy f π) :
    IsCompatible (TightLE f y) π := by
  subst hπ
  exact isCompatible_iff.2 fun a b hab hne => lt_of_le_of_ne (greedy_tightLE_pos h0 hy.1 hab)
    fun e => hne (π.symm.injective e)

/-- **Theorem 5.2.9(a)** (Topkis, p. 228): for an extreme point `y` of the core of a convex game the
relation `≼^y` is a partial order. -/
theorem theorem_5_2_9_a [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) {y : ι → ℝ}
    (hy : y ∈ (core f).extremePoints ℝ) : IsPartialOrder ι (TightLE f y) := by
  have h1 := claim_5_2_tightLE_preorder f y
  refine { toIsPreorder := h1, antisymm := fun a b hab hba => ?_ }
  obtain ⟨π, rfl⟩ := (theorem_5_2_4_a h ▸ hy : y ∈ Set.range _)
  exact π.symm.injective (le_antisymm (greedy_tightLE_pos h.empty hy.1 hab)
    (greedy_tightLE_pos h.empty hy.1 hba))

/-- For `y` in the core of a convex game and `π` compatible with `≼^y`, the greedy algorithm
generates `y` with `π`. -/
theorem eq_greedy_of_compatible [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {y : ι → ℝ} (hy : y ∈ core f) {π : Fin (Fintype.card ι) ≃ ι}
    (hπ : IsCompatible (TightLE f y) π) : y = greedy f π := by
  refine eq_greedy_of_tight h.empty fun j _ => (isTight_iff_closed h hy).2 fun i hi l hl => ?_
  by_cases hli : l = i
  · exact hli ▸ hi
  · exact mem_ahead.2 (lt_trans (Fin.lt_def.1 (isCompatible_iff.1 hπ l i
      ((tightLE_iff_mem hy).2 hl) hli)) (mem_ahead.1 hi))

/-- **Theorem 5.2.9(b)** (Topkis, p. 229): if `y` is in the core of a convex game and `≼^y` is a
partial order, then `y` is an extreme point of the core. -/
theorem theorem_5_2_9_b [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) {y : ι → ℝ}
    (hy : y ∈ core f) (hp : IsPartialOrder ι (TightLE f y)) : y ∈ (core f).extremePoints ℝ := by
  obtain ⟨π, hπ⟩ := claim_5_2_exists_compatible hp
  rw [theorem_5_2_4_a h]
  exact ⟨π, (eq_greedy_of_compatible h hy hπ).symm⟩

/-- **Theorem 5.2.9(c)** (Topkis, p. 229): if `y` is an extreme point of the core of a convex game
and `π` is compatible with `≼^y`, then the greedy algorithm generates `y` with `π`. -/
theorem theorem_5_2_9_c [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) {y : ι → ℝ}
    (hy : y ∈ (core f).extremePoints ℝ) {π : Fin (Fintype.card ι) ≃ ι}
    (hπ : IsCompatible (TightLE f y) π) : y = greedy f π :=
  eq_greedy_of_compatible h hy.1 hπ

/-- Theorem 5.2.9(c) and (d) together. -/
theorem theorem_5_2_9_cd [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) {y : ι → ℝ}
    (hy : y ∈ (core f).extremePoints ℝ) (π : Fin (Fintype.card ι) ≃ ι) :
    y = greedy f π ↔ IsCompatible (TightLE f y) π :=
  ⟨theorem_5_2_9_d h.empty hy, theorem_5_2_9_c h hy⟩

/-- **Theorem 5.2.9(e)** (Topkis, p. 229): if `f` is strictly supermodular, then for each extreme
point `y` of the core the players form a chain with the relation `≼^y`. -/
theorem theorem_5_2_9_e [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (hs : StrictSupermodularOn f Set.univ) {y : ι → ℝ} (hy : y ∈ (core f).extremePoints ℝ) :
    IsLinearOrder ι (TightLE f y) := by
  have h1 := theorem_5_2_9_a h hy
  refine { toIsPartialOrder := h1, total := fun a b => ?_ }
  by_contra hab
  rw [not_or] at hab
  have h2 : f (tightHull f y a) + f (tightHull f y b) <
      f (tightHull f y a ∪ tightHull f y b) + f (tightHull f y a ∩ tightHull f y b) :=
    hs (Set.mem_univ _) (Set.mem_univ _) hab.1 hab.2
  have h3 := (mem_core.1 hy.1).2 (tightHull f y a ∪ tightHull f y b)
  have h4 := (mem_core.1 hy.1).2 (tightHull f y a ∩ tightHull f y b)
  have h5 := Finset.sum_union_inter (s₁ := tightHull f y a) (s₂ := tightHull f y b) (f := y)
  have h6 := claim_5_2_tightHull_tight h hy.1 a
  have h7 := claim_5_2_tightHull_tight h hy.1 b
  unfold IsTight at h6 h7
  linarith

/-- Two permutations that order all pairs of players in the same way are equal. -/
theorem perm_eq_of_symm_lt {π ρ : Fin (Fintype.card ι) ≃ ι}
    (h : ∀ a b, π.symm a < π.symm b → ρ.symm a < ρ.symm b) : π = ρ := by
  let g : Fin (Fintype.card ι) ≃o Fin (Fintype.card ι) :=
    StrictMono.orderIsoOfSurjective (π.trans ρ.symm)
      (fun a b hab => h (π a) (π b) (by simpa using hab)) (π.trans ρ.symm).surjective
  have hg : g = OrderIso.refl _ := Subsingleton.elim _ _
  ext x
  have h1 : ρ.symm (π x) = x := congrArg (fun e : Fin (Fintype.card ι) ≃o _ => e x) hg
  exact (Equiv.symm_apply_eq ρ).1 h1

/-- For a linear order there is only one compatible permutation. -/
theorem compatible_unique {r : ι → ι → Prop} (hr : IsLinearOrder ι r)
    {π ρ : Fin (Fintype.card ι) ≃ ι} (hπ : IsCompatible r π) (hρ : IsCompatible r ρ) : π = ρ := by
  rw [isCompatible_iff] at hπ hρ
  refine perm_eq_of_symm_lt fun a b hab => ?_
  have hne : a ≠ b := fun e => absurd hab (by simp [e])
  rcases total_of r a b with h1 | h1
  · exact hρ a b h1 hne
  · exact absurd (hπ b a h1 hne.symm) (not_lt.2 hab.le)

/-- **Theorem 5.2.9(f)** (Topkis, p. 229): if for each extreme point `y` of the core of a convex
game the players form a chain with the relation `≼^y`, then `f` is strictly supermodular. -/
theorem theorem_5_2_9_f [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (hc : ∀ y ∈ (core f).extremePoints ℝ, IsLinearOrder ι (TightLE f y)) :
    StrictSupermodularOn f Set.univ := by
  rw [lemma_5_2_2 h]
  intro π ρ hπρ
  have hy : greedy f π ∈ (core f).extremePoints ℝ := by
    rw [theorem_5_2_4_a h]; exact ⟨π, rfl⟩
  exact compatible_unique (hc _ hy) (theorem_5_2_9_d h.empty hy rfl)
    (theorem_5_2_9_d h.empty hy hπρ)

/-! ### Consecutive players and the sets `C(y, i)` -/

/-- The greedy payoff vectors of a convex game are extreme points of the core. -/
theorem greedy_extreme [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (π : Fin (Fintype.card ι) ≃ ι) : greedy f π ∈ (core f).extremePoints ℝ := by
  rw [theorem_5_2_4_a h]; exact ⟨π, rfl⟩

/-- Each extreme point of the core of a convex game is a greedy payoff vector. -/
theorem exists_greedy_eq [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) {y : ι → ℝ}
    (hy : y ∈ (core f).extremePoints ℝ) : ∃ π : Fin (Fintype.card ι) ≃ ι, greedy f π = y := by
  rwa [theorem_5_2_4_a h] at hy

/-- **Topkis, p. 230**: if `y` is an extreme point of the core of a convex game and `i'` is in
`C(y, i'')`, then the greedy algorithm generates `y` with a permutation in which the members of
`B(y, i'')` come first, `i''` is the last of them and `i'` is directly before `i''`. -/
theorem claim_5_2_cover_permutation [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {y : ι → ℝ} (hy : y ∈ (core f).extremePoints ℝ) {i' i'' : ι}
    (hc : i' ∈ tightCovers f y i'') :
    ∃ (π : Fin (Fintype.card ι) ≃ ι) (j : ℕ) (hj : j + 1 < Fintype.card ι),
      y = greedy f π ∧ j + 2 = (tightHull f y i'').card ∧
        ahead π (tightHull f y i'').card = tightHull f y i'' ∧
          π ⟨j + 1, hj⟩ = i'' ∧ π ⟨j, by omega⟩ = i' := by
  have hp := theorem_5_2_9_a h hy
  obtain ⟨⟨hm, hne⟩, hno⟩ := (claim_5_2_covers_iff hy.1).1 hc
  set B := tightHull f y i'' with hB
  have hB' : ∀ x, x ∈ B ↔ TightLE f y x i'' := fun x => (tightLE_iff_mem hy.1).symm
  let k : ι → ℕ := fun x => if x ∈ B then (if x = i'' then 2 else if x = i' then 1 else 0) else 3
  have hk : ∀ a b, TightLE f y a b → k a ≤ k b := by
    intro a b hab
    by_cases hb : b ∈ B
    · have ha : a ∈ B := (hB' a).2 (hab.trans ((hB' b).1 hb))
      by_cases hb2 : b = i''
      · simp only [k, ha, hb2, ↓reduceIte]; split_ifs <;> omega
      · have ha2 : a ≠ i'' := fun e => hb2 (antisymm ((hB' b).1 hb) (e ▸ hab))
        by_cases ha1 : a = i'
        · have hb1 : b = i' := by
            by_contra hb1
            exact hno ⟨b, ⟨(hB' b).1 hb, hb2⟩, ha1 ▸ hab, fun e => hb1 e.symm⟩
          rw [ha1, hb1]
        · simp only [k, ha, ha2, ha1, ↓reduceIte]; exact Nat.zero_le _
    · simp only [k, hb, ↓reduceIte]; split_ifs <;> omega
  obtain ⟨π, hπ, hmono⟩ := exists_compatible_monotone hp k hk
  have hlt : ∀ a b, k a < k b → π.symm a < π.symm b := fun a b hab => by
    by_contra hle
    have := hmono (not_lt.1 hle)
    simp only [Equiv.apply_symm_apply] at this
    omega
  have hi'' : i'' ∈ B := (hB' i'').2 (refl i'')
  have hi' : i' ∈ B := (hB' i').2 hm
  have h1 : ahead π B.card = B := ahead_eq_of_before fun a ha b hb => hlt a b (by
    simp only [k, ha, hb, ↓reduceIte]; split_ifs <;> omega)
  have k2 : k i'' = 2 := by simp [k, hi'']
  have k1 : k i' = 1 := by simp [k, hi', hne]
  have p1 : (π.symm i'' : ℕ) < B.card := mem_ahead.1 (h1.symm ▸ hi'')
  have p2 : B.card - 1 ≤ (π.symm i'' : ℕ) := by
    rw [← Finset.card_erase_of_mem hi'', ← card_ahead π (π.symm i'').2.le]
    refine Finset.card_le_card fun a ha => mem_ahead.2 (Fin.lt_def.1 (hlt a i'' ?_))
    obtain ⟨ha1, ha2⟩ := Finset.mem_erase.1 ha
    rw [k2]; simp only [k, ha1, ha2, ↓reduceIte]; split_ifs <;> omega
  have p3 : (π.symm i' : ℕ) < π.symm i'' := Fin.lt_def.1 (hlt i' i'' (by omega))
  have hi3 : i' ∈ B.erase i'' := Finset.mem_erase.2 ⟨hne, hi'⟩
  have p4 : B.card - 1 - 1 ≤ (π.symm i' : ℕ) := by
    rw [← Finset.card_erase_of_mem hi'', ← Finset.card_erase_of_mem hi3,
      ← card_ahead π (π.symm i').2.le]
    refine Finset.card_le_card fun a ha => mem_ahead.2 (Fin.lt_def.1 (hlt a i' ?_))
    obtain ⟨ha1, ha2⟩ := Finset.mem_erase.1 ha
    obtain ⟨ha3, ha4⟩ := Finset.mem_erase.1 ha2
    rw [k1]; simp only [k, ha1, ha3, ha4, ↓reduceIte]; omega
  have p5 := (π.symm i'').2
  refine ⟨π, (π.symm i' : ℕ), by omega, theorem_5_2_9_c h hy hπ, by omega, h1, ?_, ?_⟩
  · rw [← Equiv.eq_symm_apply]; exact Fin.ext (by simp only; omega)
  · rw [← Equiv.eq_symm_apply]

/-- If `i' ≼^y i''` and `i'` is directly before `i''` in a permutation that generates `y`, then `i'`
is in `C(y, i'')`. -/
theorem cover_of_consecutive {f : Finset ι → ℝ} (h0 : f ∅ = 0) {π : Fin (Fintype.card ι) ≃ ι}
    (hπ : greedy f π ∈ core f) {j : ℕ} (hj : j + 1 < Fintype.card ι)
    (hle : TightLE f (greedy f π) (π ⟨j, by omega⟩) (π ⟨j + 1, hj⟩)) :
    π ⟨j, by omega⟩ ∈ tightCovers f (greedy f π) (π ⟨j + 1, hj⟩) := by
  refine (claim_5_2_covers_iff hπ).2 ⟨⟨hle, fun e => ?_⟩, ?_⟩
  · have := Fin.ext_iff.1 (π.injective e); simp at this
  · rintro ⟨c, ⟨h1, h2⟩, h3, h4⟩
    have p1 := Fin.le_def.1 (greedy_tightLE_pos h0 hπ h1)
    have p2 := Fin.le_def.1 (greedy_tightLE_pos h0 hπ h3)
    simp only [Equiv.symm_apply_apply] at p1 p2
    rw [ne_eq, ← Equiv.symm_apply_eq, Fin.ext_iff] at h2
    rw [ne_eq, eq_comm, ← Equiv.symm_apply_eq, Fin.ext_iff] at h4
    simp only at h2 h4
    omega

/-- The transfer at an exchange is positive exactly when the two players are related. -/
theorem exchangeGain_pos_iff [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (π : Fin (Fintype.card ι) ≃ ι) {j : ℕ} (hj : j + 1 < Fintype.card ι) :
    0 < exchangeGain f π j hj ↔
      TightLE f (greedy f π) (π ⟨j, by omega⟩) (π ⟨j + 1, hj⟩) := by
  have hy := greedy_extreme h π
  have hne : π ⟨j, by omega⟩ ≠ π ⟨j + 1, hj⟩ := fun e => by
    have := Fin.ext_iff.1 (π.injective e); simp at this
  have he := greedy_exchange_eq_transfer f π hj
  constructor
  · intro hpos
    by_contra hno
    have hc : IsCompatible (TightLE f (greedy f π)) (exchange π j hj) := by
      refine isCompatible_iff.2 fun a b hab hab' => ?_
      have hlt := isCompatible_iff.1 (theorem_5_2_9_d h.empty hy rfl) a b hab hab'
      refine (exchange_symm_lt_iff π hj ?_ ?_).2 hlt
      · rintro ⟨rfl, rfl⟩; exact hno hab
      · rintro ⟨rfl, rfl⟩
        simp only [Equiv.symm_apply_apply, Fin.lt_def] at hlt
        omega
    have h1 := congrFun (theorem_5_2_9_c h hy hc) (π ⟨j, by omega⟩)
    rw [he, transfer_fst hne] at h1
    linarith
  · intro hle
    refine lt_of_le_of_ne (exchangeGain_nonneg h.supermodular π hj) fun e => ?_
    have h1 : greedy f (exchange π j hj) = greedy f π := by
      rw [he, ← e]; funext k; simp [transfer]
    have h2 := greedy_tightLE_pos h.empty (greedy_extreme h (exchange π j hj)).1
      (h1.symm ▸ hle)
    rw [Fin.le_def] at h2
    have h3 : (exchange π j hj).symm (π ⟨j, by omega⟩) = ⟨j + 1, hj⟩ := by
      rw [Equiv.symm_apply_eq, exchange_snd]
    have h4 : (exchange π j hj).symm (π ⟨j + 1, hj⟩) = ⟨j, by omega⟩ := by
      rw [Equiv.symm_apply_eq, exchange_fst]
    rw [h3, h4] at h2
    simp at h2

/-! ### Extreme points that differ in two components -/

/-- If a transfer from `j` to `i` stays in the core, then `i ≼^y j`. -/
theorem tightLE_of_transfer [DecidableEq ι] {f : Finset ι → ℝ} {y : ι → ℝ} (hy : y ∈ core f)
    {i j : ι} {t : ℝ} (ht : 0 < t) (hz : transfer y i j t ∈ core f) : TightLE f y i j := by
  rw [tightLE_iff_forall hy]
  intro S hj hS
  by_contra hi
  have h1 := (mem_core.1 hz).2 S
  rw [sum_transfer] at h1
  unfold IsTight at hS
  simp only [hi, hj, ↓reduceIte] at h1
  linarith

omit [Fintype ι] in
/-- An extreme point is not strictly between two points of the set on a line of transfers. -/
theorem transfer_not_between [DecidableEq ι] {P : Set (ι → ℝ)} {y : ι → ℝ} (hy : y ∈ P)
    {i j : ι} (hij : i ≠ j) {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : transfer y i j t ∈ P)
    (he : transfer y i j s ∈ P.extremePoints ℝ) : False := by
  have htp : 0 < t := hs.trans hst
  have h1 := (mem_extremePoints_iff_left.1 he).2 y hy _ ht ⟨1 - s / t, s / t, by
    rw [sub_pos, div_lt_one htp]; exact hst, div_pos hs htp, by ring, by
      funext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, transfer]
      field_simp
      ring⟩
  have h2 := congrFun h1 i
  rw [transfer_fst hij] at h2
  linarith

omit [Fintype ι] in
/-- Two extreme points on the same side of `y` on a line of transfers are equal. -/
theorem transfer_extreme_unique [DecidableEq ι] {P : Set (ι → ℝ)} {y : ι → ℝ} (hy : y ∈ P)
    {i j : ι} (hij : i ≠ j) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h1 : transfer y i j s ∈ P.extremePoints ℝ) (h2 : transfer y i j t ∈ P.extremePoints ℝ) :
    s = t := by
  rcases lt_trichotomy s t with h | h | h
  · exact (transfer_not_between hy hij hs h h2.1 h1).elim
  · exact h
  · exact (transfer_not_between hy hij ht h h1.1 h2).elim

omit [Fintype ι] in
/-- A transfer in the other direction. -/
theorem transfer_neg [DecidableEq ι] (y : ι → ℝ) (i j : ι) (t : ℝ) :
    transfer y i j (-t) = transfer y j i t := by
  funext k; simp only [transfer]; ring

omit [Fintype ι] in
/-- A transfer can be undone. -/
theorem transfer_transfer [DecidableEq ι] (y : ι → ℝ) (i j : ι) (t : ℝ) :
    transfer (transfer y i j t) j i t = y := by
  funext k; simp only [transfer]; ring

/-- Two vectors of the core that differ in two components only differ by a transfer. -/
theorem eq_transfer_of_two [DecidableEq ι] {f : Finset ι → ℝ} {y z : ι → ℝ} (hy : y ∈ core f)
    (hz : z ∈ core f) {i j : ι} (hij : i ≠ j) (h : ∀ k, k ≠ i → k ≠ j → y k = z k) :
    z = transfer y i j (z i - y i) := by
  have h1 : ∑ k, (z k - y k) = 0 := by
    rw [Finset.sum_sub_distrib, (mem_core.1 hy).1, (mem_core.1 hz).1, sub_self]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _
    (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩), Finset.sum_eq_zero (fun k hk => by
      simp only [Finset.mem_erase] at hk
      rw [h k hk.2.1 hk.1, sub_self])] at h1
  funext k
  by_cases h2 : k = i
  · rw [h2, transfer_fst hij]; ring
  by_cases h3 : k = j
  · rw [h3, transfer_snd hij]; linarith
  · rw [transfer_of_ne h2 h3, h k h2 h3]

/-- Extreme points `y'` and `y''` of the core of a convex game that differ exactly in the components
`i'` and `i''`, with `i'` directly before `i''` in a permutation for `y'` (Topkis, p. 230): then
`y'` is smaller at `i'`, the permutation with `i'` and `i''` exchanged generates `y''`, and `i''` is
in `C(y'', i')`. -/
theorem claim_5_2_two_components_permutation [DecidableEq ι] {f : Finset ι → ℝ}
    (h : IsConvexGame f) {y' y'' : ι → ℝ} (hy' : y' ∈ (core f).extremePoints ℝ)
    (hy'' : y'' ∈ (core f).extremePoints ℝ) {i' i'' : ι} (hne : y' i' ≠ y'' i')
    (hoth : ∀ k, k ≠ i' → k ≠ i'' → y' k = y'' k) {π : Fin (Fintype.card ι) ≃ ι}
    (hπ : y' = greedy f π) {j : ℕ} (hj : j + 1 < Fintype.card ι) (h' : π ⟨j, by omega⟩ = i')
    (h'' : π ⟨j + 1, hj⟩ = i'') :
    y' i' < y'' i' ∧ y'' = greedy f (swapPlayers π i' i'') ∧ i'' ∈ tightCovers f y'' i' ∧
      i' ∈ tightCovers f y' i'' ∧ y'' i' = y' i' + exchangeGain f π j hj := by
  have hij : i' ≠ i'' := fun e => by
    rw [← h', ← h''] at e
    have := Fin.ext_iff.1 (π.injective e); simp at this
  have ht := eq_transfer_of_two hy'.1 hy''.1 hij hoth
  have hlt : y' i' < y'' i' := by
    by_contra hge
    have h1 : 0 < y' i' - y'' i' := sub_pos.2 (lt_of_le_of_ne (not_lt.1 hge) fun e => hne e.symm)
    rw [← neg_sub, transfer_neg] at ht
    have h2 := tightLE_of_transfer hy'.1 h1 (ht ▸ hy''.1)
    subst hπ
    have h3 := greedy_tightLE_pos h.empty hy'.1 h2
    rw [← h', ← h'', Equiv.symm_apply_apply, Equiv.symm_apply_apply, Fin.le_def] at h3
    simp at h3
  have hle' := tightLE_of_transfer hy'.1 (sub_pos.2 hlt) (ht ▸ hy''.1)
  subst hπ
  have hg := (exchangeGain_pos_iff h π hj).2 (by rw [h', h'']; exact hle')
  have he := greedy_exchange_eq_transfer f π hj
  rw [h', h''] at he
  have heq := transfer_extreme_unique hy'.1 hij hg (sub_pos.2 hlt)
    (he ▸ greedy_extreme h (exchange π j hj)) (ht ▸ hy'')
  have hy2 : y'' = greedy f (exchange π j hj) := by rw [he, heq]; exact ht
  refine ⟨hlt, ?_, ?_, ?_, by rw [heq]; ring⟩
  · rw [← h', ← h'', swapPlayers_eq_exchange]; exact hy2
  · have h5 : TightLE f y'' i'' i' := tightLE_of_transfer hy''.1 (sub_pos.2 hlt)
      (by rw [ht, transfer_fst hij, add_sub_cancel_left, transfer_transfer]; exact hy'.1)
    have h6 := cover_of_consecutive h.empty (π := exchange π j hj) (hy2 ▸ hy''.1) hj (by
      rw [exchange_fst, exchange_snd, ← hy2, h', h'']; exact h5)
    rwa [exchange_fst, exchange_snd, ← hy2, h', h''] at h6
  · have h6 := cover_of_consecutive h.empty hy'.1 hj (by rw [h', h'']; exact hle')
    rwa [h', h''] at h6

/-- **Topkis, p. 230**: let the extreme points `y'` and `y''` of the core of a convex game differ
exactly in the components `i'` and `i''`. Then `i'` is in `C(y', i'')` if and only if the greedy
algorithm generates `y'` with some permutation in which `i'` is directly before `i''`. -/
theorem claim_5_2_two_components [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {y' y'' : ι → ℝ} (hy' : y' ∈ (core f).extremePoints ℝ) (hy'' : y'' ∈ (core f).extremePoints ℝ)
    {i' i'' : ι} (hne : y' i' ≠ y'' i') (hoth : ∀ k, k ≠ i' → k ≠ i'' → y' k = y'' k) :
    i' ∈ tightCovers f y' i'' ↔ ∃ (π : Fin (Fintype.card ι) ≃ ι) (j : ℕ)
      (hj : j + 1 < Fintype.card ι), y' = greedy f π ∧ π ⟨j, by omega⟩ = i' ∧
        π ⟨j + 1, hj⟩ = i'' := by
  constructor
  · intro hc
    obtain ⟨π, j, hj, h1, _, _, h2, h3⟩ := claim_5_2_cover_permutation h hy' hc
    exact ⟨π, j, hj, h1, h3, h2⟩
  · rintro ⟨π, j, hj, h1, h2, h3⟩
    exact (claim_5_2_two_components_permutation h hy' hy'' hne hoth h1 hj h2 h3).2.2.2.1

/-! ### Theorem 5.2.10 -/

/-- A vector `y` of the core that maximizes `∑ rᵢ yᵢ` has `r i' ≤ r i''` when `i' ≼^y i''`. This
holds for each vector of the core and each function `f`. -/
theorem le_of_max_of_tightLE {f : Finset ι → ℝ} {r y : ι → ℝ}
    (hy : y ∈ argmaxOn (fun y => ∑ i, r i * y i) (core f)) {i' i'' : ι}
    (hle : TightLE f y i' i'') : r i' ≤ r i'' := by
  classical
  by_contra hlt
  obtain ⟨δ, hδ, hz⟩ := core_transfer hy.1 hle
  have h1 := hy.2 _ (hz δ hδ.le le_rfl)
  simp only [transfer_linear] at h1
  have := mul_pos hδ (sub_pos.2 (not_le.1 hlt))
  linarith

/-- For an extreme point that maximizes `∑ rᵢ yᵢ` there is a permutation that generates it and lists
the players by increasing `r`. -/
theorem exists_sorted_perm_of_max [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {r y : ι → ℝ} (hy : y ∈ (core f).extremePoints ℝ)
    (hr : ∀ i' i'', TightLE f y i' i'' → r i' ≤ r i'') :
    ∃ π : Fin (Fintype.card ι) ≃ ι, y = greedy f π ∧ Monotone fun j => r (π j) := by
  obtain ⟨π, h1, h2⟩ := exists_compatible_monotone (theorem_5_2_9_a h hy) r hr
  exact ⟨π, theorem_5_2_9_c h hy h1, h2⟩

/-- **Theorem 5.2.10** (Topkis, p. 230): an extreme point `y'` of the core of a convex game
maximizes `r · y` over the core if and only if `r i' ≤ r i''` for all `i'` and `i''` with
`i' ≼^{y'} i''`. -/
theorem theorem_5_2_10 [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) {y' : ι → ℝ}
    (hy : y' ∈ (core f).extremePoints ℝ) (r : ι → ℝ) :
    y' ∈ argmaxOn (fun y => ∑ i, r i * y i) (core f) ↔
      ∀ i' i'', TightLE f y' i' i'' → r i' ≤ r i'' := by
  refine ⟨fun hm _ _ => le_of_max_of_tightLE hm, fun hr => ?_⟩
  obtain ⟨π, h1, h2⟩ := exists_sorted_perm_of_max h hy hr
  rw [h1]
  exact (claim_5_2_linear_max h r).1 π h2

end Topkis.ConvexGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# An algorithm for the extreme points of the core

Topkis, *Supermodularity and Complementarity*, Algorithm 5.2.1 and Theorem 5.2.11 (pp. 231-232), and
the certificate of p. 225 for vectors that are not extreme points.

The algorithm is a transition function `algStep` on states `AlgState`; one transition is one
iteration of step (d), or one iteration of step (b) with step (c). The state records the players
chosen so far (latest first), the finished sets `B₁, B₂, …` (latest first), the data of a running
step (d), and the numbers of iterations of the steps. The choice in step (b) is an arbitrary
function of the players chosen so far (`IsAdmissibleChoice`), so all runs are covered.

* `theorem_5_2_11_terminates`: every run stops, in step (b), and the numbers of iterations.
* `theorem_5_2_11`: the output is correct.
* `claim_5_2_step_b_count`: for an extreme point step (b) is executed `n + 1` times, not at most `n`
  times as the proof on p. 232 says (`claim_5_2_step_b_printed_false`).
* `claim_5_2_not_extreme_certificate`: the certificate of p. 225.

As printed, step (d) for `j = 1` starts with `k = 0` and refers to `π(0)`; here step (d) is skipped
for `j = 1`, in agreement with the count `n (n - 1) / 2` in the book.
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

variable {ι : Type*}

/-! ### The algorithm -/

/-- A state of Algorithm 5.2.1. The list `perm` is `[π(j), …, π(1)]`, so `D` is its set of members;
`sets` is `[B_j, …, B_1]`; `inner` is `some (B, π(k), [π(k - 1), …, π(1)])` while step (d) runs with
the current set `B` and index `k`; the three numbers count the iterations of the steps (b), (c),
(d). -/
structure AlgState (ι : Type*) where
  perm : List ι
  sets : List (Finset ι)
  inner : Option (Finset ι × ι × List ι)
  stopped : Bool
  countB : ℕ
  countC : ℕ
  countD : ℕ

/-- Step (a): the initial state. -/
def algStart (ι : Type*) : AlgState ι :=
  ⟨[], [], none, false, 0, 0, 0⟩

open Classical in
/-- The test in step (d): the player `k` is removed from `B` if the rest is tight. -/
noncomputable def algRemove [DecidableEq ι] (f : Finset ι → ℝ) (y : ι → ℝ) (B : Finset ι)
    (k : ι) : Finset ι :=
  if IsTight f y (B.erase k) then B.erase k else B

/-- One transition of Algorithm 5.2.1: an iteration of step (d) if one is due, and otherwise step
(b), followed by step (c) if a player is found. -/
noncomputable def algStep [DecidableEq ι] (f : Finset ι → ℝ) (y : ι → ℝ)
    (choose : List ι → Option ι) : AlgState ι → AlgState ι
  | ⟨P, B, inn, true, b, c, d⟩ => ⟨P, B, inn, true, b, c, d⟩
  | ⟨P, B, some (A, k, []), false, b, c, d⟩ =>
      ⟨P, algRemove f y A k :: B, none, false, b, c, d + 1⟩
  | ⟨P, B, some (A, k, k' :: R), false, b, c, d⟩ =>
      ⟨P, B, some (algRemove f y A k, k', R), false, b, c, d + 1⟩
  | ⟨P, B, none, false, b, c, d⟩ =>
      match choose P, P with
      | none, _ => ⟨P, B, none, true, b + 1, c, d⟩
      | some i, [] => ⟨[i], {i} :: B, none, false, b + 1, c + 1, d⟩
      | some i, k :: R =>
          ⟨i :: k :: R, B, some (insert i (k :: R).toFinset, k, R), false, b + 1, c + 1, d⟩

/-- The choices allowed in step (b), as a function of the players chosen before: some player outside
`D` for which `D ∪ {i}` is tight if there is one, and otherwise none. -/
def IsAdmissibleChoice [DecidableEq ι] (f : Finset ι → ℝ) (y : ι → ℝ)
    (choose : List ι → Option ι) : Prop :=
  ∀ L : List ι, (∀ i, choose L = some i → i ∉ L ∧ IsTight f y (insert i L.toFinset)) ∧
    (choose L = none → ∀ i, i ∉ L → ¬ IsTight f y (insert i L.toFinset))

/-- Admissible choices exist for all `f` and `y`. -/
theorem exists_admissibleChoice [DecidableEq ι] (f : Finset ι → ℝ) (y : ι → ℝ) :
    ∃ choose, IsAdmissibleChoice f y choose := by
  classical
  refine ⟨fun L => if h : ∃ i, i ∉ L ∧ IsTight f y (insert i L.toFinset) then some h.choose
    else none, fun L => ⟨fun i hi => ?_, fun hn i hi ht => ?_⟩⟩
  · simp only at hi
    split_ifs at hi with h
    rw [← Option.some_injective _ hi]
    exact h.choose_spec
  · simp only at hn
    split_ifs at hn with h
    exact h ⟨i, hi, ht⟩

/-! ### The result of step (d) -/

/-- All iterations of step (d) for one `j`: the players of the list are tested one by one. -/
noncomputable def algReduce [DecidableEq ι] (f : Finset ι → ℝ) (y : ι → ℝ) :
    Finset ι → List ι → Finset ι
  | B, [] => B
  | B, k :: R => algReduce f y (algRemove f y B k) R

/-- The list `[B_j, …, B_1]` for the players `[π(j), …, π(1)]`. -/
noncomputable def algSets [DecidableEq ι] (f : Finset ι → ℝ) (y : ι → ℝ) :
    List ι → List (Finset ι)
  | [] => []
  | i :: L => algReduce f y (insert i L.toFinset) L :: algSets f y L

/-- The state at the beginning of step (b) after the players of the list `L` have been chosen. -/
noncomputable def algOuter [DecidableEq ι] (f : Finset ι → ℝ) (y : ι → ℝ) (L : List ι) :
    AlgState ι :=
  ⟨L, algSets f y L, none, false, L.length, L.length, L.length * (L.length - 1) / 2⟩

/-- Step (d) needs one iteration for each player of the list. -/
theorem algStep_inner [DecidableEq ι] (f : Finset ι → ℝ) (y : ι → ℝ)
    (choose : List ι → Option ι) (P : List ι) (B : List (Finset ι)) (b c : ℕ) (R : List ι) :
    ∀ (A : Finset ι) (k : ι) (d : ℕ),
      (algStep f y choose)^[R.length + 1] ⟨P, B, some (A, k, R), false, b, c, d⟩ =
        ⟨P, algReduce f y A (k :: R) :: B, none, false, b, c, d + (R.length + 1)⟩ := by
  induction R with
  | nil => intro A k d; rfl
  | cons k' R ih =>
    intro A k d
    rw [List.length_cons, Function.iterate_succ_apply]
    change (algStep f y choose)^[R.length + 1]
      ⟨P, B, some (algRemove f y A k, k', R), false, b, c, d + 1⟩ = _
    rw [ih]
    simp only [algReduce, AlgState.mk.injEq, true_and]
    omega

/-- From one iteration of step (b) to the next one. -/
theorem algStep_outer [DecidableEq ι] (f : Finset ι → ℝ) (y : ι → ℝ)
    (choose : List ι → Option ι) (L : List ι) {i : ι} (hi : choose L = some i) :
    (algStep f y choose)^[L.length + 1] (algOuter f y L) = algOuter f y (i :: L) := by
  cases L with
  | nil =>
    simp [algStep, algOuter, hi, algSets, algReduce]
  | cons k R =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have h1 : algStep f y choose (algOuter f y (k :: R)) =
        ⟨i :: k :: R, algSets f y (k :: R), some (insert i (k :: R).toFinset, k, R), false,
          (k :: R).length + 1, (k :: R).length + 1,
          (k :: R).length * ((k :: R).length - 1) / 2⟩ := by
      simp only [algStep, algOuter, hi]
    rw [h1, algStep_inner]
    have h2 := Nat.triangle_succ (R.length + 1)
    simp only [algOuter, algSets, List.length_cons, AlgState.mk.injEq, true_and]
    exact h2.symm

/-- All sets `{π(1), …, π(j)}` of a list `[π(m), …, π(1)]` are tight. -/
def TightList [DecidableEq ι] (f : Finset ι → ℝ) (y : ι → ℝ) (L : List ι) : Prop :=
  ∀ L', L' <:+ L → IsTight f y L'.toFinset

variable [Fintype ι]

omit [Fintype ι] in
/-- Every run stops. The final state consists of the chosen players, and no further player can be
chosen. -/
theorem algorithm_terminates [Finite ι] [DecidableEq ι] {f : Finset ι → ℝ} (h0 : f ∅ = 0)
    {y : ι → ℝ} {choose : List ι → Option ι} (hc : IsAdmissibleChoice f y choose) :
    ∃ (t : ℕ) (L : List ι), (algStep f y choose)^[t] (algStart ι) =
        ⟨L, algSets f y L, none, true, L.length + 1, L.length, L.length * (L.length - 1) / 2⟩ ∧
      L.Nodup ∧ TightList f y L ∧ ∀ i, i ∉ L → ¬ IsTight f y (insert i L.toFinset) := by
  have := Fintype.ofFinite ι
  have key : ∀ (m : ℕ) (L : List ι), Fintype.card ι - L.length = m → L.Nodup →
      TightList f y L → ∃ (t : ℕ) (L' : List ι),
        (algStep f y choose)^[t] (algOuter f y L) = ⟨L', algSets f y L', none, true,
          L'.length + 1, L'.length, L'.length * (L'.length - 1) / 2⟩ ∧
        L'.Nodup ∧ TightList f y L' ∧ ∀ i, i ∉ L' → ¬ IsTight f y (insert i L'.toFinset) := by
    intro m
    induction m with
    | zero =>
      intro L hm hL ht
      have hall : ∀ i, i ∈ L := fun i => by
        by_contra hi
        have h1 := (List.nodup_cons.2 ⟨hi, hL⟩).length_le_card
        rw [List.length_cons] at h1
        omega
      have hn : choose L = none := by
        rcases h1 : choose L with _ | i
        · rfl
        · exact absurd (hall i) ((hc L).1 i h1).1
      refine ⟨1, L, ?_, hL, ht, fun i hi => absurd (hall i) hi⟩
      simp only [Function.iterate_one, algOuter, algStep, hn]
    | succ m ih =>
      intro L hm hL ht
      rcases h1 : choose L with _ | i
      · refine ⟨1, L, ?_, hL, ht, (hc L).2 h1⟩
        simp only [Function.iterate_one, algOuter, algStep, h1]
      · obtain ⟨h2, h3⟩ := (hc L).1 i h1
        obtain ⟨t, L', h4, h5⟩ := ih (i :: L) (by rw [List.length_cons]; omega)
          (List.nodup_cons.2 ⟨h2, hL⟩) (fun L'' hL'' => by
            rcases List.suffix_cons_iff.1 hL'' with rfl | h
            · rw [List.toFinset_cons]; exact h3
            · exact ht L'' h)
        refine ⟨t + (L.length + 1), L', ?_, h5⟩
        rw [Function.iterate_add_apply, algStep_outer f y choose L h1, h4]
  have hstart : algStart ι = algOuter f y [] := by simp [algStart, algOuter, algSets]
  rw [hstart]
  exact key _ [] rfl List.nodup_nil fun L' hL' => by
    rw [List.suffix_nil.1 hL']; exact isTight_empty h0 y

/-! ### The sets `B_j` -/

/-- Step (d) computes `B(y, i)` for a vector `y` of the core of a convex game: the players tested
are the earlier ones, the latest first. -/
theorem algReduce_eq_tightHull [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {y : ι → ℝ} (hy : y ∈ core f) {i : ι} (R : List ι) (hR : TightList f y R) (hi : i ∉ R)
    (hnd : R.Nodup) : ∀ B : Finset ι, IsTight f y B → i ∈ B →
      B ⊆ tightHull f y i ∪ R.toFinset → algReduce f y B R = tightHull f y i := by
  induction R with
  | nil =>
    intro B hB hiB hsub
    refine (hsub.trans (by simp)).antisymm (tightHull_subset hiB hB)
  | cons k R ih =>
    intro B hB hiB hsub
    have hki : i ≠ k := fun e => hi (e ▸ List.mem_cons_self)
    have hkR := (List.nodup_cons.1 hnd).1
    have hR' : TightList f y R := fun L hL => hR L (hL.trans (List.suffix_cons k R))
    have hstep := ih hR' (fun hm => hi (List.mem_cons_of_mem k hm)) (List.nodup_cons.1 hnd).2
    rw [algReduce]
    have hsub' : ∀ a ∈ B, a ≠ k → a ∈ tightHull f y i ∪ R.toFinset := fun a ha hak => by
      have := hsub ha
      simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert] at this ⊢
      tauto
    by_cases hk : k ∈ tightHull f y i
    · have hno : ¬ IsTight f y (B.erase k) := fun ht =>
        absurd (tightHull_subset (Finset.mem_erase.2 ⟨hki, hiB⟩) ht hk) (Finset.notMem_erase k B)
      simp only [algRemove, hno, ↓reduceIte]
      refine hstep B hB hiB fun a ha => ?_
      by_cases hak : a = k
      · exact hak ▸ Finset.mem_union_left _ hk
      · exact hsub' a ha hak
    · have ht : IsTight f y (B.erase k) := by
        refine (isTight_iff_closed h hy).2 fun a ha l hl => ?_
        obtain ⟨hak, haB⟩ := Finset.mem_erase.1 ha
        refine Finset.mem_erase.2 ⟨fun e => ?_, tightHull_subset haB hB hl⟩
        rcases Finset.mem_union.1 (hsub' a haB hak) with h1 | h1
        · exact hk (e ▸ (tightLE_iff_mem hy).2 h1 hl)
        · have h2 := tightHull_subset h1 (hR' R (List.suffix_refl R)) hl
          exact hkR (List.mem_toFinset.1 (e ▸ h2))
      simp only [algRemove, ht, ↓reduceIte]
      refine hstep _ ht (Finset.mem_erase.2 ⟨hki, hiB⟩) fun a ha => ?_
      exact hsub' a (Finset.mem_erase.1 ha).2 (Finset.mem_erase.1 ha).1

/-- The sets that the algorithm computes for a vector of the core. -/
theorem algSets_eq_map [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) {y : ι → ℝ}
    (hy : y ∈ core f) (L : List ι) (hL : TightList f y L) (hnd : L.Nodup) :
    algSets f y L = L.map (tightHull f y) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    have hL' : TightList f y L := fun L' h' => hL L' (h'.trans (List.suffix_cons i L))
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hnd
    rw [algSets, List.map_cons, ih hL' h2, algReduce_eq_tightHull h hy L hL' h1 h2]
    · have := hL _ (List.suffix_refl _)
      rwa [List.toFinset_cons] at this
    · exact Finset.mem_insert_self i _
    · exact Finset.insert_subset (Finset.mem_union_left _ (claim_5_2_self_mem hy i))
        Finset.subset_union_right

/-! ### The permutation -/

/-- A list `[π(n), …, π(1)]` of all players, each once, is a permutation, and the sets of the first
players are the sets of members of its final segments. -/
theorem exists_perm_of_list [DecidableEq ι] {L : List ι} (hnd : L.Nodup) (hall : ∀ i, i ∈ L) :
    ∃ π : Fin (Fintype.card ι) ≃ ι, L.reverse = List.ofFn π ∧
      ∀ j, ahead π j = (L.reverse.take j).toFinset := by
  have hlen : L.reverse.length = Fintype.card ι := by
    rw [List.length_reverse, ← List.toFinset_card_of_nodup hnd, ← Finset.card_univ]
    congr 1
    ext i; simp [hall i]
  let e := List.Nodup.getEquivOfForallMemList L.reverse (List.nodup_reverse.2 hnd)
    fun i => List.mem_reverse.2 (hall i)
  let π : Fin (Fintype.card ι) ≃ ι := (finCongr hlen.symm).trans e
  have hπ : ∀ (k : ℕ) (hk : k < Fintype.card ι), π ⟨k, hk⟩ =
      L.reverse[k]'(by rw [hlen]; exact hk) :=
    fun k hk => rfl
  refine ⟨π, List.ext_getElem (by rw [hlen, List.length_ofFn]) fun k h1 h2 => ?_, fun j => ?_⟩
  · rw [List.getElem_ofFn, hπ]
  · ext i
    rw [mem_ahead, List.mem_toFinset, List.mem_take_iff_getElem]
    constructor
    · intro hi
      refine ⟨π.symm i, lt_min hi (by rw [hlen]; exact (π.symm i).2), ?_⟩
      rw [← hπ _ (π.symm i).2]
      exact π.apply_symm_apply i
    · rintro ⟨k, hk, rfl⟩
      have h1 : k < Fintype.card ι := by rw [← hlen]; exact (lt_min_iff.1 hk).2
      rw [← hπ k h1, Equiv.symm_apply_apply]
      exact (lt_min_iff.1 hk).1

/-- If all sets of first players of a list of all players are tight, then the greedy algorithm
generates `y`. -/
theorem greedy_of_tightList [DecidableEq ι] {f : Finset ι → ℝ} (h0 : f ∅ = 0) {y : ι → ℝ}
    {L : List ι} (hL : TightList f y L) (hnd : L.Nodup) (hall : ∀ i, i ∈ L) :
    ∃ π : Fin (Fintype.card ι) ≃ ι, L.reverse = List.ofFn π ∧ y = greedy f π := by
  obtain ⟨π, h1, h2⟩ := exists_perm_of_list hnd hall
  refine ⟨π, h1, eq_greedy_of_tight h0 fun j _ => ?_⟩
  rw [h2, List.take_reverse, List.toFinset_reverse]
  exact hL (L.drop (L.length - j)) (List.drop_suffix _ _)

/-! ### Theorem 5.2.11 -/

/-- **Topkis, p. 225**, one direction: if `S'` is a tight set of players, not all of them, and no
set `S' ∪ {i'}` with `i' ∉ S'` is tight, then `y` is not an extreme point of the core. -/
theorem not_extreme_of_tight_maximal [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {y : ι → ℝ} {D : Finset ι} (hD : IsTight f y D) (hne : D ≠ Finset.univ)
    (hmax : ∀ i, i ∉ D → ¬ IsTight f y (insert i D)) : y ∉ (core f).extremePoints ℝ := by
  intro hy
  obtain ⟨π, hπ⟩ := claim_5_2_exists_compatible (theorem_5_2_9_a h hy)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image Dᶜ (fun i => π.symm i) (by
    rwa [← Finset.compl_ne_univ_iff_nonempty, compl_compl])
  rw [Finset.mem_compl] at hi
  refine hmax i hi ?_
  have h1 : insert i D = tightHull f y i ∪ D := by
    refine (Finset.insert_subset (Finset.mem_union_left _ (claim_5_2_self_mem hy.1 i))
      Finset.subset_union_right).antisymm (Finset.union_subset (fun l hl => ?_)
        (Finset.subset_insert i D))
    by_cases hli : l = i
    · exact hli ▸ Finset.mem_insert_self l D
    · by_contra hl'
      have h2 : l ∉ D := fun hm => hl' (Finset.mem_insert_of_mem hm)
      have h3 := hmin l (Finset.mem_compl.2 h2)
      exact absurd (isCompatible_iff.1 hπ l i ((tightLE_iff_mem hy.1).2 hl) hli) (not_lt.2 h3)
  rw [h1]
  exact (isTight_union_inter h hy.1 (claim_5_2_tightHull_tight h hy.1 i) hD).1

/-- **Theorem 5.2.11**, first statement, with the numbers of iterations in its proof (Topkis,
pp. 231-232). For every admissible choice in step (b) the algorithm stops, and it stops in step (b).
If `m` players have been chosen, then steps (b), (c) and (d) have been executed `m + 1`, `m` and
`m (m - 1) / 2` times, and `m ≤ n`. This does not need a convex game. -/
theorem theorem_5_2_11_terminates [DecidableEq ι] {f : Finset ι → ℝ} (h0 : f ∅ = 0) (y : ι → ℝ)
    {choose : List ι → Option ι} (hc : IsAdmissibleChoice f y choose) :
    ∃ t : ℕ, ∃ s, (algStep f y choose)^[t] (algStart ι) = s ∧ s.stopped = true ∧
      s.inner = none ∧ s.perm.length ≤ Fintype.card ι ∧ s.countB = s.perm.length + 1 ∧
        s.countC = s.perm.length ∧ s.countD = s.perm.length * (s.perm.length - 1) / 2 := by
  obtain ⟨t, L, h1, h2, _⟩ := algorithm_terminates h0 hc
  exact ⟨t, _, h1, rfl, rfl, h2.length_le_card, rfl, rfl, rfl⟩

omit [Fintype ι] in
/-- A stopped state does not change. -/
theorem algStep_iterate_of_stopped [DecidableEq ι] (f : Finset ι → ℝ) (y : ι → ℝ)
    (choose : List ι → Option ι) {s : AlgState ι} (hs : s.stopped = true) (t : ℕ) :
    (algStep f y choose)^[t] s = s := by
  obtain ⟨P, B, inn, st, b, c, d⟩ := s
  simp only at hs
  subst hs
  exact Function.iterate_fixed rfl t

omit [Fintype ι] in
/-- Two stopped states of the same run are equal. -/
theorem algorithm_final_unique [DecidableEq ι] {f : Finset ι → ℝ} {y : ι → ℝ}
    {choose : List ι → Option ι} {s : AlgState ι} {t u : ℕ}
    (ht : ((algStep f y choose)^[t] s).stopped = true)
    (hu : ((algStep f y choose)^[u] s).stopped = true) :
    (algStep f y choose)^[t] s = (algStep f y choose)^[u] s := by
  rcases le_total t u with h | h
  · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [Function.iterate_add_apply, algStep_iterate_of_stopped f y choose ht]
  · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [Function.iterate_add_apply, algStep_iterate_of_stopped f y choose hu]

/-- **Theorem 5.2.11** (Topkis, p. 231): the output of Algorithm 5.2.1 for a convex game and a
payoff vector `y`, for every admissible choice in step (b). Let `s` be the state in which the
algorithm stops and `D` the set of the chosen players. If `D ≠ N`, then `y` is not an extreme point
of the core. If `D = N`, then `y` is an extreme point of the core, the chosen players form a
permutation `π` with which the greedy algorithm generates `y`, and `B_j = B(y, π(j))` for each
`j`. -/
theorem theorem_5_2_11 [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) (y : ι → ℝ)
    {choose : List ι → Option ι} (hc : IsAdmissibleChoice f y choose) {t : ℕ} {s : AlgState ι}
    (hs : (algStep f y choose)^[t] (algStart ι) = s) (hstop : s.stopped = true) :
    (s.perm.toFinset ≠ Finset.univ → y ∉ (core f).extremePoints ℝ) ∧
      (s.perm.toFinset = Finset.univ → y ∈ (core f).extremePoints ℝ ∧
        ∃ π : Fin (Fintype.card ι) ≃ ι, s.perm.reverse = List.ofFn π ∧ y = greedy f π ∧
          s.sets.reverse = List.ofFn fun j => tightHull f y (π j)) := by
  obtain ⟨u, L, h1, h2, h3, h4⟩ := algorithm_terminates h.empty hc
  have h5 := algorithm_final_unique (t := t) (u := u) (by rw [hs]; exact hstop) (by rw [h1])
  rw [hs, h1] at h5
  subst h5
  refine ⟨fun hD => not_extreme_of_tight_maximal h (h3 L (List.suffix_refl L)) hD fun i hi =>
    h4 i fun hm => hi (List.mem_toFinset.2 hm), fun hD => ?_⟩
  have hall : ∀ i, i ∈ L := fun i => List.mem_toFinset.1 (hD ▸ Finset.mem_univ i)
  obtain ⟨π, h6, h7⟩ := greedy_of_tightList h.empty h3 h2 hall
  have hy : y ∈ (core f).extremePoints ℝ := h7 ▸ greedy_extreme h π
  refine ⟨hy, π, h6, h7, ?_⟩
  rw [algSets_eq_map h hy.1 L h3 h2, ← List.map_reverse, h6, List.map_ofFn]
  rfl

/-- The numbers of iterations for an extreme point of the core with `n` players: step (b) is
executed `n + 1` times, the last time to stop; step (c) `n` times and step (d) `n (n - 1) / 2`
times. -/
theorem claim_5_2_step_b_count [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {y : ι → ℝ} (hy : y ∈ (core f).extremePoints ℝ) {choose : List ι → Option ι}
    (hc : IsAdmissibleChoice f y choose) : ∃ t : ℕ, ∃ s,
      (algStep f y choose)^[t] (algStart ι) = s ∧ s.stopped = true ∧
        s.countB = Fintype.card ι + 1 ∧ s.countC = Fintype.card ι ∧
          s.countD = Fintype.card ι * (Fintype.card ι - 1) / 2 := by
  obtain ⟨t, L, h1, h2, _⟩ := algorithm_terminates h.empty hc
  have h3 := theorem_5_2_11 h y hc h1 rfl
  have h4 : L.toFinset = Finset.univ := by
    by_contra hne; exact h3.1 hne hy
  have h5 : L.length = Fintype.card ι := by
    rw [← List.toFinset_card_of_nodup h2, h4, Finset.card_univ]
  exact ⟨t, _, h1, rfl, by rw [h5], h5, by rw [h5]⟩

/-- **Topkis, p. 232**, as printed: "there are at most `n` iterations of step (b)". This is false
for each extreme point of the core; here for one player and `f = 0`. -/
theorem claim_5_2_step_b_printed_false :
    ¬ ∀ (f : Finset (Fin 1) → ℝ) (y : Fin 1 → ℝ) (choose : List (Fin 1) → Option (Fin 1)),
      IsConvexGame f → IsAdmissibleChoice f y choose → ∀ t : ℕ,
        ((algStep f y choose)^[t] (algStart (Fin 1))).countB ≤ Fintype.card (Fin 1) := by
  intro h
  have hf : IsConvexGame (fun _ : Finset (Fin 1) => (0 : ℝ)) := ⟨rfl, fun _ _ _ _ => by simp⟩
  have hy := greedy_extreme hf (Fintype.equivFin (Fin 1)).symm
  obtain ⟨choose, hc⟩ := exists_admissibleChoice (fun _ : Finset (Fin 1) => (0 : ℝ))
    (greedy (fun _ => 0) (Fintype.equivFin (Fin 1)).symm)
  obtain ⟨t, s, h1, _, h2, _⟩ := claim_5_2_step_b_count hf hy hc
  have h3 := h _ _ choose hf hc t
  rw [h1, h2] at h3
  omega

/-- **Topkis, p. 225**: a payoff vector `y` is not an extreme point of the core of a convex game if
and only if there is a tight set `S'`, not the set of all players, such that no set `S' ∪ {i'}` with
`i' ∉ S'` is tight. -/
theorem claim_5_2_not_extreme_certificate [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (y : ι → ℝ) : y ∉ (core f).extremePoints ℝ ↔ ∃ S' : Finset ι, S' ≠ Finset.univ ∧
      f S' = ∑ i ∈ S', y i ∧ ∀ i', i' ∉ S' → f (S' ∪ {i'}) ≠ ∑ i ∈ S' ∪ {i'}, y i := by
  have e : ∀ (S : Finset ι) (i : ι), S ∪ {i} = insert i S := fun S i => by
    rw [Finset.union_comm, Finset.insert_eq]
  constructor
  · intro hy
    obtain ⟨choose, hc⟩ := exists_admissibleChoice f y
    obtain ⟨t, L, h1, h2, h3, h4⟩ := algorithm_terminates h.empty hc
    refine ⟨L.toFinset, fun hD => hy ((theorem_5_2_11 h y hc h1 rfl).2 hD).1,
      (h3 L (List.suffix_refl L)).symm, fun i hi he => ?_⟩
    rw [e] at he
    exact h4 i (fun hm => hi (List.mem_toFinset.2 hm)) he.symm
  · rintro ⟨S', h1, h2, h3⟩
    exact not_extreme_of_tight_maximal h h2.symm h1 fun i hi ht =>
      h3 i hi (by rw [e]; exact ht.symm)

/-- **Topkis, p. 225**: a payoff vector `y` is an extreme point of the core of a convex game if and
only if the greedy algorithm generates it with some permutation. -/
theorem claim_5_2_extreme_certificate [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (y : ι → ℝ) : y ∈ (core f).extremePoints ℝ ↔
      ∃ π : Fin (Fintype.card ι) ≃ ι, y = greedy f π :=
  ⟨fun hy => (exists_greedy_eq h hy).imp fun _ e => e.symm, fun ⟨π, e⟩ => e ▸ greedy_extreme h π⟩

end Topkis.ConvexGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Adjacent extreme points of a polyhedron

Topkis, *Supermodularity and Complementarity*, Section 5.2.3 (pp. 232-233).

* `IsAdjacent P x x'`: the book's first definition. No point of the line segment joining the two
  extreme points is on a line segment between two points of `P` outside of that line segment. Here
  both of the two points are outside: every point `z` of `P` is on the line segments from `z`.
* `isAdjacent_iff_isExtreme`: in a convex set this means that the line segment is a face.
* `claim_5_2_adjacent_iff_rank`: for a polyhedron in `ℝⁿ` this is equivalent to the book's second
  definition, that the coefficient vectors of the inequalities that are equalities at both points
  have rank `n - 1`.
* `core_eq_polyhedron`, `claim_5_2_core_adjacent_iff_rank`: the core is a polyhedron, and the
  coefficient vectors can be restricted to the sets that are tight for both points.
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

/-! ### Adjacency by line segments -/

/-- Two extreme points `x ≠ x'` of `P` are **adjacent** (Topkis, p. 232) if no point of the line
segment joining them is on a line segment between two points of `P` that are not on it. -/
def IsAdjacent {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E) (x x' : E) : Prop :=
  x ∈ P.extremePoints ℝ ∧ x' ∈ P.extremePoints ℝ ∧ x ≠ x' ∧
    ∀ z ∈ segment ℝ x x', ∀ a ∈ P, ∀ b ∈ P, a ∉ segment ℝ x x' → b ∉ segment ℝ x x' →
      z ∉ segment ℝ a b

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Adjacency is symmetric. -/
theorem isAdjacent_symm {P : Set E} {x x' : E} (h : IsAdjacent P x x') : IsAdjacent P x' x :=
  ⟨h.2.1, h.1, h.2.2.1.symm, by rw [segment_symm]; exact h.2.2.2⟩

/-- On the line through two extreme points, `P` contains only points of the line segment. -/
theorem mem_segment_of_line {P : Set E} {x x' a : E} (hx : x ∈ P.extremePoints ℝ)
    (hx' : x' ∈ P.extremePoints ℝ) (hne : x ≠ x') (ha : a ∈ P) {s : ℝ}
    (hs : a = x + s • (x' - x)) : a ∈ segment ℝ x x' := by
  have hd : x' - x ≠ 0 := sub_ne_zero.2 hne.symm
  have h0 : 0 ≤ s := by
    by_contra hneg
    have hs1 : 0 < 1 - s := by linarith
    have h1 := (mem_extremePoints_iff_left.1 hx).2 a ha x' hx'.1 ⟨1 / (1 - s), -s / (1 - s),
      by positivity, div_pos (by linarith) hs1, by field_simp; ring, by
        have h2 : (1 - s) • ((1 / (1 - s)) • a + (-s / (1 - s)) • x') = (1 - s) • x := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs1.ne',
            mul_div_cancel₀ _ hs1.ne', hs]
          module
        exact smul_right_injective E hs1.ne' h2⟩
    rw [hs, add_eq_left, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · linarith
    · exact hd h1
  have h1 : s ≤ 1 := by
    by_contra hgt
    have hs1 : 0 < s := by linarith
    have h1 := (mem_extremePoints_iff_left.1 hx').2 a ha x hx.1 ⟨1 / s, (s - 1) / s,
      by positivity, div_pos (by linarith) hs1, by field_simp; ring, by
        have h2 : s • ((1 / s) • a + ((s - 1) / s) • x) = s • x' := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs1.ne',
            mul_div_cancel₀ _ hs1.ne', hs]
          module
        exact smul_right_injective E hs1.ne' h2⟩
    have h3 : (s - 1) • (x' - x) = 0 := by
      rw [← sub_eq_zero.2 h1, hs]; module
    rcases smul_eq_zero.1 h3 with h4 | h4
    · linarith
    · exact hd h4
  exact ⟨1 - s, s, by linarith, h0, by ring, by rw [hs]; module⟩

/-- If `P` contains no line segment through a point of `[x, x']` with an end point off the line
through `x` and `x'`, then `x` and `x'` are adjacent. -/
theorem isAdjacent_of_line {P : Set E} {x x' : E} (hx : x ∈ P.extremePoints ℝ)
    (hx' : x' ∈ P.extremePoints ℝ) (hne : x ≠ x')
    (h : ∀ z ∈ segment ℝ x x', ∀ a ∈ P, ∀ b ∈ P, z ∈ openSegment ℝ a b →
      ∃ s : ℝ, a = x + s • (x' - x)) : IsAdjacent P x x' := by
  refine ⟨hx, hx', hne, fun z hz a ha b hb ha' hb' hzab => ?_⟩
  have h1 : z ∈ openSegment ℝ a b := mem_openSegment_of_ne_left_right (fun e => ha' (e ▸ hz))
    (fun e => hb' (e ▸ hz)) hzab
  obtain ⟨s, hs⟩ := h z hz a ha b hb h1
  exact ha' (mem_segment_of_line hx hx' hne ha hs)

/-- Two extreme points of a convex set are adjacent exactly when the line segment joining them is an
extreme subset (a face). -/
theorem isAdjacent_iff_isExtreme {P : Set E} (hP : Convex ℝ P) {x x' : E}
    (hx : x ∈ P.extremePoints ℝ) (hx' : x' ∈ P.extremePoints ℝ) (hne : x ≠ x') :
    IsAdjacent P x x' ↔ IsExtreme ℝ P (segment ℝ x x') := by
  constructor
  · intro h
    refine ⟨hP.segment_subset hx.1 hx'.1, fun a ha b hb z hz hzab => ?_⟩
    by_contra ha'
    have hb' : b ∈ segment ℝ x x' := by
      by_contra hb'
      exact h.2.2.2 z hz a ha b hb ha' hb' (openSegment_subset_segment ℝ a b hzab)
    obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hzab
    obtain ⟨u, v, _, _, huv, hu⟩ := hz
    obtain ⟨u', v', _, _, huv', rfl⟩ := hb'
    refine ha' (mem_segment_of_line hx hx' hne ha (s := (v - q * v') / p) ?_)
    have h1 : p • a = p • (x + ((v - q * v') / p) • (x' - x)) := by
      have h2 : p • a = u • x + v • x' - q • (u' • x + v' • x') := by rw [hu]; abel
      rw [h2, smul_add p x, smul_smul p, mul_div_cancel₀ _ hp.ne']
      have e1 : u = 1 - v := by linarith
      have e2 : u' = 1 - v' := by linarith
      have e3 : p = 1 - q := by linarith
      rw [e1, e2, e3]
      module
    exact smul_right_injective E hp.ne' h1
  · intro h
    refine isAdjacent_of_line hx hx' hne fun z hz a ha b hb hzab => ?_
    obtain ⟨u, v, _, _, huv, rfl⟩ := h.left_mem_of_mem_openSegment ha hb hz hzab
    refine ⟨v, ?_⟩
    have e1 : u = 1 - v := by linarith
    rw [e1]; module

/-- If `x` and `x'` are adjacent and `P` contains a line segment with the midpoint of `x` and `x'`
as its midpoint, then this line segment has the direction of `x' - x`. -/
theorem isAdjacent_midpoint {P : Set E} {x x' : E} (h : IsAdjacent P x x') {v : E}
    (h1 : (1 / 2 : ℝ) • (x + x') + v ∈ P) (h2 : (1 / 2 : ℝ) • (x + x') - v ∈ P) :
    ∃ c : ℝ, v = c • (x' - x) := by
  have hm : (1 / 2 : ℝ) • (x + x') ∈ segment ℝ x x' :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have hv : (1 / 2 : ℝ) • (x + x') ∈
      segment ℝ ((1 / 2 : ℝ) • (x + x') + v) ((1 / 2 : ℝ) • (x + x') - v) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  by_cases h3 : (1 / 2 : ℝ) • (x + x') + v ∈ segment ℝ x x'
  · obtain ⟨p, q, _, _, hpq, he⟩ := h3
    refine ⟨q - 1 / 2, ?_⟩
    have e1 : p = 1 - q := by linarith
    have e2 : v = p • x + q • x' - (1 / 2 : ℝ) • (x + x') := by rw [he]; abel
    rw [e2, e1]; module
  · by_cases h4 : (1 / 2 : ℝ) • (x + x') - v ∈ segment ℝ x x'
    · obtain ⟨p, q, _, _, hpq, he⟩ := h4
      refine ⟨1 / 2 - q, ?_⟩
      have e1 : p = 1 - q := by linarith
      have e2 : v = (1 / 2 : ℝ) • (x + x') - (p • x + q • x') := by rw [he]; abel
      rw [e2, e1]; module
    · exact absurd hv (h.2.2.2 _ hm _ h1 _ h2 h3 h4)

/-! ### Polyhedra -/

/-- A **polyhedron** (Topkis, p. 232): the solutions of the linear inequalities
`b k ≤ ∑ i, a k i * x i`. -/
def polyhedron {ι κ : Type*} [Fintype ι] (a : κ → ι → ℝ) (b : κ → ℝ) : Set (ι → ℝ) :=
  {x | ∀ k, b k ≤ ∑ i, a k i * x i}

/-- The inequalities that are equalities at both points. -/
def commonTight {ι κ : Type*} [Fintype ι] (a : κ → ι → ℝ) (b : κ → ℝ) (x x' : ι → ℝ) : Set κ :=
  {k | ∑ i, a k i * x i = b k ∧ ∑ i, a k i * x' i = b k}

variable {ι κ : Type*} [Fintype ι]

/-- Two extreme points of a polyhedron are adjacent exactly when the vectors orthogonal to the
coefficients of all common equalities are the multiples of `x' - x`. -/
theorem isAdjacent_iff_orthogonal [Finite κ] {a : κ → ι → ℝ} {b : κ → ℝ} {x x' : ι → ℝ}
    (hx : x ∈ (polyhedron a b).extremePoints ℝ) (hx' : x' ∈ (polyhedron a b).extremePoints ℝ)
    (hne : x ≠ x') : IsAdjacent (polyhedron a b) x x' ↔
      ∀ v : ι → ℝ, (∀ k ∈ commonTight a b x x', ∑ i, a k i * v i = 0) →
        ∃ c : ℝ, v = c • (x' - x) := by
  have hadd : ∀ (k : κ) (u v : ι → ℝ) (s t : ℝ), ∑ i, a k i * (s • u + t • v) i =
      s * ∑ i, a k i * u i + t * ∑ i, a k i * v i := fun k u v s t => by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  constructor
  · intro h v hv
    let m : ι → ℝ := (1 / 2 : ℝ) • (x + x')
    have hm : ∀ k, ∑ i, a k i * m i =
        1 / 2 * ∑ i, a k i * x i + 1 / 2 * ∑ i, a k i * x' i := fun k => by
      rw [← hadd]; simp only [m, smul_add]
    obtain ⟨δ, hδ, hle⟩ := exists_pos_le_of_finite
      (g := fun k : {k // k ∉ commonTight a b x x'} =>
        (∑ i, a k.1 i * m i - b k.1) / (1 + |∑ i, a k.1 i * v i|)) fun k => by
          refine div_pos ?_ (by positivity)
          have h1 := hx.1 k.1
          have h2 := hx'.1 k.1
          rw [hm]
          rcases h1.lt_or_eq with h3 | h3
          · linarith
          · rcases h2.lt_or_eq with h4 | h4
            · linarith
            · exact absurd ⟨h3.symm, h4.symm⟩ k.2
    have key : ∀ s : ℝ, |s| = δ → m + s • v ∈ polyhedron a b := fun s hs k => by
      have h1 : ∑ i, a k i * (m + s • v) i = ∑ i, a k i * m i + s * ∑ i, a k i * v i := by
        have := hadd k m v 1 s
        rwa [one_smul, one_mul] at this
      rw [h1]
      by_cases hk : k ∈ commonTight a b x x'
      · rw [hv k hk, hm, hk.1, hk.2]; linarith
      · have h2 := hle ⟨k, hk⟩
        simp only at h2
        rw [le_div_iff₀ (by positivity), mul_add, mul_one] at h2
        have h3 : -(δ * |∑ i, a k i * v i|) ≤ s * ∑ i, a k i * v i := by
          rw [← hs, ← abs_mul]; exact neg_abs_le _
        linarith
    obtain ⟨c, hc⟩ := isAdjacent_midpoint h (key δ (abs_of_pos hδ)) (by
      have := key (-δ) (by rw [abs_neg, abs_of_pos hδ])
      rwa [neg_smul, ← sub_eq_add_neg] at this)
    refine ⟨c / δ, smul_right_injective (ι → ℝ) hδ.ne' ?_⟩
    simp only
    rw [hc, smul_smul, mul_div_cancel₀ _ hδ.ne']
  · intro h
    refine isAdjacent_of_line hx hx' hne fun z hz u hu w hw hzuw => ?_
    have horth : ∀ k ∈ commonTight a b x x', ∑ i, a k i * (u - x) i = 0 := by
      intro k hk
      obtain ⟨p, q, _, _, hpq, rfl⟩ := hz
      obtain ⟨p', q', hp', hq', hpq', he⟩ := hzuw
      have h1 := hadd k x x' p q
      have h2 := hadd k u w p' q'
      rw [he, h1, hk.1, hk.2, ← add_mul, hpq, one_mul] at h2
      have h3 := mul_le_mul_of_nonneg_left (hw k) hq'.le
      have h4 : p' * b k + q' * b k = b k := by rw [← add_mul, hpq', one_mul]
      have h5 : ∑ i, a k i * u i ≤ b k := by
        by_contra hlt
        have := mul_lt_mul_of_pos_left (not_le.1 hlt) hp'
        linarith
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hk.1, le_antisymm h5 (hu k), sub_self]
    obtain ⟨c, hc⟩ := h (u - x) horth
    exact ⟨c, by rw [← hc]; abel⟩

/-- **Topkis, p. 233**: the two definitions of adjacency agree. Two distinct extreme points of a
polyhedron in `ℝⁿ` are adjacent if and only if the coefficient vectors of the inequalities that are
equalities at both points have rank `n - 1`. -/
theorem claim_5_2_adjacent_iff_rank [Finite κ] {a : κ → ι → ℝ} {b : κ → ℝ} {x x' : ι → ℝ}
    (hx : x ∈ (polyhedron a b).extremePoints ℝ) (hx' : x' ∈ (polyhedron a b).extremePoints ℝ)
    (hne : x ≠ x') : IsAdjacent (polyhedron a b) x x' ↔
      Module.finrank ℝ (Submodule.span ℝ (a '' commonTight a b x x')) = Fintype.card ι - 1 := by
  rw [isAdjacent_iff_orthogonal hx hx' hne]
  let M : Matrix (commonTight a b x x') ι ℝ := Matrix.of fun k => a k.1
  have hrow : M.rank = Module.finrank ℝ (Submodule.span ℝ (a '' commonTight a b x x')) := by
    rw [Matrix.rank_eq_finrank_span_row, Set.image_eq_range]
    rfl
  have hdim := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  have hker : ∀ v, v ∈ LinearMap.ker M.mulVecLin ↔
      ∀ k ∈ commonTight a b x x', ∑ i, a k i * v i = 0 := fun v => by
    rw [LinearMap.mem_ker, funext_iff]
    exact ⟨fun h k hk => h ⟨k, hk⟩, fun h k => h k.1 k.2⟩
  have hd : x' - x ∈ LinearMap.ker M.mulVecLin := (hker _).2 fun k hk => by
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hk.1, hk.2, sub_self]
  have hd0 : (⟨x' - x, hd⟩ : LinearMap.ker M.mulVecLin) ≠ 0 := fun h =>
    hne (sub_eq_zero.1 (congrArg Subtype.val h)).symm
  have hone := finrank_eq_one_iff_of_nonzero' (K := ℝ) _ hd0
  have hn : 0 < Fintype.card ι := by
    rw [Fintype.card_pos_iff]
    by_contra hι
    have := not_nonempty_iff.1 hι
    exact hne (Subsingleton.elim x x')
  have hrank : M.rank = Module.finrank ℝ (LinearMap.range M.mulVecLin) := rfl
  rw [← hrow, hrank]
  have h1 : Module.finrank ℝ (LinearMap.range M.mulVecLin) = Fintype.card ι - 1 ↔
      Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 1 := by omega
  rw [h1, hone]
  constructor
  · intro h w
    obtain ⟨c, hc⟩ := h w.1 ((hker _).1 w.2)
    exact ⟨c, Subtype.ext hc.symm⟩
  · intro h v hv
    obtain ⟨c, hc⟩ := h ⟨v, (hker v).2 hv⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-! ### The core as a polyhedron -/

/-- The coefficients of the inequalities of the core: the indicator vectors of the coalitions, and
minus the indicator vector of the set of all players. -/
def coreCoeff [DecidableEq ι] : Option (Finset ι) → ι → ℝ
  | none, _ => -1
  | some S, i => if i ∈ S then 1 else 0

/-- The constants of the inequalities of the core. -/
def coreConst (f : Finset ι → ℝ) : Option (Finset ι) → ℝ
  | none => -f Finset.univ
  | some S => f S

/-- The inequality of a coalition. -/
theorem coreCoeff_sum [DecidableEq ι] (y : ι → ℝ) (S : Finset ι) :
    ∑ i, coreCoeff (some S) i * y i = ∑ i ∈ S, y i := by
  simp [coreCoeff, Finset.sum_ite_mem]

/-- The inequality `-∑ yᵢ ≥ -f N`. -/
theorem coreCoeff_sum_none [DecidableEq ι] (y : ι → ℝ) :
    ∑ i, coreCoeff none i * y i = -∑ i, y i := by
  simp [coreCoeff]

/-- The core is a polyhedron. -/
theorem core_eq_polyhedron [DecidableEq ι] (f : Finset ι → ℝ) :
    core f = polyhedron coreCoeff (coreConst f) := by
  ext y
  rw [mem_core]
  constructor
  · rintro ⟨h1, h2⟩ (_ | S)
    · rw [coreCoeff_sum_none, h1]; exact le_rfl
    · rw [coreCoeff_sum]; exact h2 S
  · intro h
    have h1 := h none
    have h2 : ∀ S, f S ≤ ∑ i ∈ S, y i := fun S => by
      have := h (some S)
      rwa [coreCoeff_sum] at this
    rw [coreCoeff_sum_none] at h1
    exact ⟨le_antisymm (neg_le_neg_iff.1 h1) (h2 _), h2⟩

/-- **Topkis, p. 233**, for the core: two distinct extreme points are adjacent if and only if the
indicator vectors of the coalitions that are tight for both have rank `n - 1`. -/
theorem claim_5_2_core_adjacent_iff_rank [DecidableEq ι] {f : Finset ι → ℝ} {y' y'' : ι → ℝ}
    (hy' : y' ∈ (core f).extremePoints ℝ) (hy'' : y'' ∈ (core f).extremePoints ℝ)
    (hne : y' ≠ y'') : IsAdjacent (core f) y' y'' ↔
      Module.finrank ℝ (Submodule.span ℝ ((fun (S : Finset ι) (i : ι) => if i ∈ S then (1 : ℝ)
        else 0) '' {S | IsTight f y' S ∧ IsTight f y'' S})) = Fintype.card ι - 1 := by
  have h1 := isTight_univ hy'.1
  have h2 := isTight_univ hy''.1
  rw [core_eq_polyhedron] at hy' hy'' ⊢
  rw [claim_5_2_adjacent_iff_rank hy' hy'' hne]
  have key : Submodule.span ℝ (coreCoeff '' commonTight coreCoeff (coreConst f) y' y'') =
      Submodule.span ℝ ((fun (S : Finset ι) (i : ι) => if i ∈ S then (1 : ℝ) else 0) ''
        {S | IsTight f y' S ∧ IsTight f y'' S}) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨_ | S, hS, rfl⟩
      · have h3 : (coreCoeff none : ι → ℝ) =
            -(fun i : ι => if i ∈ (Finset.univ : Finset ι) then (1 : ℝ) else 0) := by
          funext i; simp [coreCoeff]
        rw [h3]
        exact Submodule.neg_mem _ (Submodule.subset_span ⟨Finset.univ, ⟨h1, h2⟩, rfl⟩)
      · obtain ⟨h3, h4⟩ := hS
        rw [coreCoeff_sum] at h3 h4
        exact Submodule.subset_span ⟨S, ⟨h3, h4⟩, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨S, ⟨h3, h4⟩, rfl⟩
      refine Submodule.subset_span ⟨some S, ⟨?_, ?_⟩, rfl⟩ <;> rw [coreCoeff_sum]
      · exact h3
      · exact h4
  rw [key]

end Topkis.ConvexGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Adjacent extreme points of the core

Topkis, *Supermodularity and Complementarity*, Section 5.2.3 (pp. 233-235).

* `theorem_5_2_12`, `theorem_5_2_12_step`: two extreme points of the core of a convex game are
  adjacent exactly when they differ in two components `i'` and `i''` with `i' ∈ C(y', i'')`, and the
  size of the difference.
* `claim_5_2_adjacent_count`: the adjacent extreme points correspond to the pairs `(i', i'')` with
  `i' ∈ C(y', i'')`. `claim_5_2_adjacent_le`: there are at most `n (n - 1) / 2` of them;
  `claim_5_2_adjacent_le_sharp`: in fact at most `n² / 4` (rounded down), and
  `claim_5_2_adjacent_sharp_attained`: this number is attained for each set of players.
* `claim_5_2_adjacent_strict`: exactly `n - 1` if `f` is strictly supermodular.
* `claim_5_2_exchange_adjacent`: exchanging two consecutive players leads to an adjacent extreme
  point or to the same one.
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

variable {ι : Type*} [Fintype ι]

/-! ### Tight sets of points of a line segment -/

/-- If a set is tight for a point strictly between two vectors of the core, then it is tight for
both. -/
theorem isTight_of_openSegment {f : Finset ι → ℝ} {a b z : ι → ℝ} (ha : a ∈ core f)
    (hb : b ∈ core f) (hz : z ∈ openSegment ℝ a b) {S : Finset ι} (hS : IsTight f z S) :
    IsTight f a S := by
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hz
  have h1 := (mem_core.1 ha).2 S
  have h2 := mul_le_mul_of_nonneg_left ((mem_core.1 hb).2 S) hq.le
  have h3 : p * ∑ i ∈ S, a i + q * ∑ i ∈ S, b i = f S := by
    rw [← hS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rfl
  have h4 : p * f S + q * f S = f S := by rw [← add_mul, hpq, one_mul]
  refine le_antisymm ?_ h1
  by_contra hlt
  have := mul_lt_mul_of_pos_left (not_le.1 hlt) hp
  linarith

omit [Fintype ι] in
/-- If a set is tight for two vectors, then it is tight for each point of the line segment. -/
theorem isTight_of_segment {f : Finset ι → ℝ} {a b z : ι → ℝ} (hz : z ∈ segment ℝ a b)
    {S : Finset ι} (ha : IsTight f a S) (hb : IsTight f b S) : IsTight f z S := by
  obtain ⟨p, q, _, _, hpq, rfl⟩ := hz
  unfold IsTight at *
  calc ∑ i ∈ S, (p • a + q • b) i = p * ∑ i ∈ S, a i + q * ∑ i ∈ S, b i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; rfl
    _ = f S := by rw [ha, hb, ← add_mul, hpq, one_mul]

/-! ### The step from an extreme point to an adjacent one -/

/-- The number `ε = f (B(y, i'')) - f (B(y, i'') \ {i'}) - y i'` of Theorem 5.2.12. -/
noncomputable def coverStep [DecidableEq ι] (f : Finset ι → ℝ) (y : ι → ℝ) (i' i'' : ι) : ℝ :=
  f (tightHull f y i'') - f (tightHull f y i'' \ {i'}) - y i'

/-- For `i' ∈ C(y, i'')` the transfer of `coverStep` from `i''` to `i'` leads to an adjacent extreme
point. -/
theorem cover_adjacent [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) {y : ι → ℝ}
    (hy : y ∈ (core f).extremePoints ℝ) {i' i'' : ι} (hc : i' ∈ tightCovers f y i'') :
    0 < coverStep f y i' i'' ∧
      IsAdjacent (core f) y (transfer y i' i'' (coverStep f y i' i'')) := by
  have hij : i' ≠ i'' := (mem_tightCovers.1 hc).1.2
  have hle : TightLE f y i' i'' := ((claim_5_2_covers_iff hy.1).1 hc).1.1
  obtain ⟨π, j, hj, h1, h2, h3, h4, h5⟩ := claim_5_2_cover_permutation h hy hc
  have hstep : coverStep f y i' i'' = exchangeGain f π j hj := by
    have e1 := ahead_succ π ⟨j, by omega⟩
    have e2 := ahead_succ π ⟨j + 1, hj⟩
    have n1 := notMem_ahead π ⟨j, by omega⟩
    simp only [add_assoc, Nat.reduceAdd] at e1 e2 n1
    rw [h5] at e1 n1
    rw [h4] at e2
    have e3 : tightHull f y i'' = ahead π (j + 2) := by rw [h2, h3]
    have e4 : tightHull f y i'' \ {i'} = insert i'' (ahead π j) := by
      rw [e3, e2, e1, Finset.sdiff_singleton_eq_erase, Finset.erase_insert_of_ne hij.symm,
        Finset.erase_insert n1]
    have e5 := greedy_apply f π ⟨j, by omega⟩
    rw [h5, ← h1] at e5
    rw [coverStep, e4, e3, e5, exchangeGain, h4]
    ring
  have hpos : 0 < exchangeGain f π j hj := by
    rw [exchangeGain_pos_iff h π hj, ← h1, h4, h5]; exact hle
  have hz : transfer y i' i'' (coverStep f y i' i'') = greedy f (exchange π j hj) := by
    rw [greedy_exchange_eq_transfer, h4, h5, hstep, ← h1]
  have hzy : ∀ k, transfer y i' i'' (coverStep f y i' i'') k - y k =
      coverStep f y i' i'' * ((if k = i' then 1 else 0) - if k = i'' then 1 else 0) := fun k => by
    simp only [transfer]; ring
  rw [hstep]
  rw [hstep] at hz hzy
  refine ⟨hpos, isAdjacent_of_line hy (hz ▸ greedy_extreme h _) (fun e => ?_)
    fun z hzs a ha b hb hzab => ?_⟩
  · have := congrFun e i'
    rw [transfer_fst hij] at this
    linarith
  have htight : ∀ k ≤ Fintype.card ι, k ≠ j + 1 → ∑ i ∈ ahead π k, a i = ∑ i ∈ ahead π k, y i := by
    intro k hk hkj
    have t1 : IsTight f y (ahead π k) := h1 ▸ isTight_ahead h.empty π hk
    have t2 : IsTight f (transfer y i' i'' (exchangeGain f π j hj)) (ahead π k) := by
      rw [hz, ← ahead_exchange π hj hkj]; exact isTight_ahead h.empty _ hk
    rw [t1]
    exact isTight_of_openSegment ha hb hzab (isTight_of_segment hzs t1 t2)
  have hmem : ∀ k, (i' ∈ ahead π k ↔ j < k) ∧ (i'' ∈ ahead π k ↔ j + 1 < k) := fun k => by
    rw [mem_ahead, mem_ahead, ← h4, ← h5, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have hat : a = transfer y i' i'' (∑ i ∈ ahead π (j + 1), a i - ∑ i ∈ ahead π (j + 1), y i) := by
    refine eq_of_sum_ahead_eq (π := π) fun k hk => ?_
    rw [sum_transfer]
    simp only [hmem]
    by_cases hkj : k = j + 1
    · subst hkj; simp
    · rw [htight k hk hkj]
      have : (j < k) = (j + 1 < k) := by apply propext; omega
      simp [this]
  refine ⟨(∑ i ∈ ahead π (j + 1), a i - ∑ i ∈ ahead π (j + 1), y i) / exchangeGain f π j hj, ?_⟩
  funext k
  rw [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, hzy, smul_eq_mul, ← mul_assoc,
    div_mul_cancel₀ _ hpos.ne']
  exact congrFun hat k

/-! ### Theorem 5.2.12 -/

/-- If `y'` and `y''` are adjacent and no set that is tight for both separates `i` and `j`, then
`y''` arises from `y'` by a transfer between `i` and `j`. -/
theorem adjacent_direction [DecidableEq ι] {f : Finset ι → ℝ} {y' y'' : ι → ℝ}
    (hadj : IsAdjacent (core f) y' y'') {i j : ι} (hij : i ≠ j)
    (h1 : ∀ S, IsTight f y' S → IsTight f y'' S → (i ∈ S ↔ j ∈ S)) :
    ∃ t : ℝ, t ≠ 0 ∧ y'' = transfer y' i j t := by
  have hm : (1 / 2 : ℝ) • (y' + y'') ∈ openSegment ℝ y' y'' :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have hmc : (1 / 2 : ℝ) • (y' + y'') ∈ core f :=
    (core_convex f).openSegment_subset hadj.1.1 hadj.2.1.1 hm
  have ht : ∀ S, IsTight f ((1 / 2 : ℝ) • (y' + y'')) S → (i ∈ S ↔ j ∈ S) := fun S hS =>
    h1 S (isTight_of_openSegment hadj.1.1 hadj.2.1.1 hm hS)
      (isTight_of_openSegment hadj.2.1.1 hadj.1.1 (by rwa [openSegment_symm]) hS)
  obtain ⟨δ, hδ, hz⟩ := core_transfer hmc ((tightLE_iff_forall hmc).2 fun S hS hT =>
    (ht S hT).2 hS)
  obtain ⟨δ', hδ', hz'⟩ := core_transfer hmc ((tightLE_iff_forall hmc).2 fun S hS hT =>
    (ht S hT).1 hS)
  have hmin : 0 < min δ δ' := lt_min hδ hδ'
  let d : ι → ℝ := fun k => (if k = i then 1 else 0) - if k = j then 1 else 0
  obtain ⟨c, hc⟩ := isAdjacent_midpoint hadj (v := min δ δ' • d)
    (by have := hz _ hmin.le (min_le_left _ _); exact this)
    (by
      have := hz' _ hmin.le (min_le_right _ _)
      rw [← transfer_neg] at this
      convert this using 1
      funext k
      simp only [transfer, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, d]
      ring)
  have hdi : d i = 1 := by simp [d, hij]
  have hc0 : c ≠ 0 := by
    rintro rfl
    have := congrFun hc i
    simp only [Pi.smul_apply, smul_eq_mul, hdi, zero_mul, mul_one] at this
    exact hmin.ne' this
  refine ⟨min δ δ' / c, div_ne_zero hmin.ne' hc0, ?_⟩
  funext k
  have h2 := congrFun hc k
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h2
  have h3 : y'' k = y' k + min δ δ' / c * d k := by
    field_simp
    linarith
  exact h3

/-- Adjacent extreme points of the core of a convex game are related as in Theorem 5.2.12. -/
theorem cover_of_adjacent [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {y' y'' : ι → ℝ} (hadj : IsAdjacent (core f) y' y'') :
    ∃ i' i'', i' ∈ tightCovers f y' i'' ∧ y'' = transfer y' i' i'' (coverStep f y' i' i'') := by
  have hm : (1 / 2 : ℝ) • (y' + y'') ∈ openSegment ℝ y' y'' :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have hmc : (1 / 2 : ℝ) • (y' + y'') ∈ core f :=
    (core_convex f).openSegment_subset hadj.1.1 hadj.2.1.1 hm
  have hsep : ∃ a b, a ≠ b ∧ ∀ S, IsTight f y' S → IsTight f y'' S → (a ∈ S ↔ b ∈ S) := by
    by_contra hno
    have hp : IsPartialOrder ι (TightLE f ((1 / 2 : ℝ) • (y' + y''))) := by
      refine { toIsPreorder := claim_5_2_tightLE_preorder f _, antisymm := fun a b hab hba => ?_ }
      by_contra hne
      rw [tightLE_iff_forall hmc] at hab hba
      refine hno ⟨a, b, hne, fun S h1 h2 => ?_⟩
      have h3 := isTight_of_segment (openSegment_subset_segment ℝ _ _ hm) h1 h2
      exact ⟨fun ha => hba S ha h3, fun hb => hab S hb h3⟩
    have he := (mem_extremePoints.1 (theorem_5_2_9_b h hmc hp)).2 _ hadj.1.1 _ hadj.2.1.1 hm
    exact hadj.2.2.1 (he.1.trans he.2.symm)
  have hpos : ∃ i j t, i ≠ j ∧ 0 < t ∧ y'' = transfer y' i j t ∧
      ∀ S, IsTight f y' S → IsTight f y'' S → (i ∈ S ↔ j ∈ S) := by
    obtain ⟨a, b, hab, hs⟩ := hsep
    obtain ⟨t, ht, he⟩ := adjacent_direction hadj hab hs
    rcases lt_or_gt_of_ne ht with h1 | h1
    · exact ⟨b, a, -t, hab.symm, by linarith, by rw [transfer_neg]; exact he,
        fun S h2 h3 => (hs S h2 h3).symm⟩
    · exact ⟨a, b, t, hab, h1, he, hs⟩
  obtain ⟨i, j, t, hij, ht, he, hs⟩ := hpos
  have hle : TightLE f y' i j := tightLE_of_transfer hadj.1.1 ht (he ▸ hadj.2.1.1)
  have hc : i ∈ tightCovers f y' j := by
    refine (claim_5_2_covers_iff hadj.1.1).2 ⟨⟨hle, hij⟩, ?_⟩
    rintro ⟨k, ⟨hkj, hkj'⟩, hik, hik'⟩
    rw [tightLE_iff_forall hadj.1.1] at hkj hik
    obtain ⟨u, _, hu⟩ := adjacent_direction hadj hik' fun S h1 h2 =>
      ⟨fun hi => hkj S ((hs S h1 h2).1 hi) h1, fun hk => hik S hk h1⟩
    have h3 := congrFun hu j
    rw [transfer_of_ne hij.symm hkj'.symm, he, transfer_snd hij] at h3
    linarith
  refine ⟨i, j, hc, ?_⟩
  obtain ⟨h1, h2⟩ := cover_adjacent h hadj.1 hc
  rw [← transfer_extreme_unique hadj.1.1 hij ht h1 (he ▸ hadj.2.1) h2.2.1]
  exact he

/-- **Theorem 5.2.12**, second part (Topkis, p. 233): if the extreme points `y'` and `y''` of the
core of a convex game differ exactly in the components `i'` and `i''` and `i' ∈ C(y', i'')`, then
`y'' i' = y' i' + ε` and `y'' i'' = y' i'' - ε`, where
`ε = f (B(y', i'')) - f (B(y', i'') \ {i'}) - y' i' > 0`. -/
theorem theorem_5_2_12_step [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {y' y'' : ι → ℝ} (hy' : y' ∈ (core f).extremePoints ℝ) (hy'' : y'' ∈ (core f).extremePoints ℝ)
    {i' i'' : ι} (hne : y' i' ≠ y'' i') (hoth : ∀ k, k ≠ i' → k ≠ i'' → y' k = y'' k)
    (hc : i' ∈ tightCovers f y' i'') {ε : ℝ}
    (hε : ε = f (tightHull f y' i'') - f (tightHull f y' i'' \ {i'}) - y' i') :
    y'' i' = y' i' + ε ∧ y'' i'' = y' i'' - ε ∧ 0 < ε := by
  have hij : i' ≠ i'' := (mem_tightCovers.1 hc).1.2
  obtain ⟨π, j, hj, h1, _, _, h2, h3⟩ := claim_5_2_cover_permutation h hy' hc
  have hlt := (claim_5_2_two_components_permutation h hy' hy'' hne hoth h1 hj h3 h2).1
  have ht := eq_transfer_of_two hy'.1 hy''.1 hij hoth
  obtain ⟨h4, h5⟩ := cover_adjacent h hy' hc
  have h6 := transfer_extreme_unique hy'.1 hij (sub_pos.2 hlt) h4 (ht ▸ hy'') h5.2.1
  have hε' : ε = coverStep f y' i' i'' := hε
  have h7 : y'' = transfer y' i' i'' ε := by rw [hε', ← h6]; exact ht
  exact ⟨by rw [h7, transfer_fst hij], by rw [h7, transfer_snd hij], hε' ▸ h4⟩

/-- **Theorem 5.2.12** (Topkis, p. 233): two extreme points `y'` and `y''` of the core of a convex
game are adjacent if and only if they differ in exactly two components `i'` and `i''` and `i'` is in
`C(y', i'')`. -/
theorem theorem_5_2_12 [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) {y' y'' : ι → ℝ}
    (hy' : y' ∈ (core f).extremePoints ℝ) (hy'' : y'' ∈ (core f).extremePoints ℝ) :
    IsAdjacent (core f) y' y'' ↔ ∃ i' i'', (y' i' ≠ y'' i' ∧ y' i'' ≠ y'' i'' ∧
      ∀ k, k ≠ i' → k ≠ i'' → y' k = y'' k) ∧ i' ∈ tightCovers f y' i'' := by
  constructor
  · intro hadj
    obtain ⟨i', i'', hc, he⟩ := cover_of_adjacent h hadj
    have hij : i' ≠ i'' := (mem_tightCovers.1 hc).1.2
    have hpos := (cover_adjacent h hy' hc).1
    refine ⟨i', i'', ⟨?_, ?_, fun k h1 h2 => by rw [he, transfer_of_ne h1 h2]⟩, hc⟩
    · rw [he, transfer_fst hij]; linarith
    · rw [he, transfer_snd hij]; linarith
  · rintro ⟨i', i'', ⟨h1, _, h3⟩, hc⟩
    have hij : i' ≠ i'' := (mem_tightCovers.1 hc).1.2
    obtain ⟨h4, _, _⟩ := theorem_5_2_12_step h hy' hy'' h1 h3 hc rfl
    have h5 := eq_transfer_of_two hy'.1 hy''.1 hij h3
    rw [h4, add_sub_cancel_left] at h5
    rw [h5]
    exact (cover_adjacent h hy' hc).2

/-! ### The number of adjacent extreme points -/

/-- A set of pairs that contains no pair together with its reversal has at most `n (n - 1) / 2`
members. -/
theorem card_le_of_asymm {s : Finset (ι × ι)} (hs : ∀ a b, (a, b) ∈ s → (b, a) ∉ s) :
    s.card ≤ Fintype.card ι * (Fintype.card ι - 1) / 2 := by
  classical
  have h1 : Disjoint s (s.map (Equiv.prodComm ι ι).toEmbedding) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ hab hba
    simp only [Finset.mem_map_equiv, Equiv.prodComm_symm, Equiv.prodComm_apply,
      Prod.swap_prod_mk] at hba
    exact hs a b hab hba
  have h2 : s ∪ s.map (Equiv.prodComm ι ι).toEmbedding ⊆ Finset.univ.offDiag := by
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_offDiag]
    refine ⟨Finset.mem_univ a, Finset.mem_univ b, fun e => ?_⟩
    simp only at e
    subst e
    have : (a, a) ∈ s := by simpa using hab
    exact hs a a this this
  have h3 := Finset.card_le_card h2
  rw [Finset.card_union_of_disjoint h1, Finset.card_map, Finset.offDiag_card, Finset.card_univ]
    at h3
  rw [Nat.le_div_iff_mul_le two_pos, Nat.mul_sub, mul_one]
  omega

/-- The pairs `(i', i'')` with `i' ∈ C(y, i'')`. -/
noncomputable def coverPairs (f : Finset ι → ℝ) (y : ι → ℝ) : Finset (ι × ι) := by
  classical exact Finset.univ.filter fun p => p.1 ∈ tightCovers f y p.2

/-- Membership in `coverPairs`. -/
theorem mem_coverPairs {f : Finset ι → ℝ} {y : ι → ℝ} {a b : ι} :
    (a, b) ∈ coverPairs f y ↔ a ∈ tightCovers f y b := by
  simp [coverPairs]

/-- **Topkis, p. 234**: the extreme points adjacent to a given extreme point `y` of the core of a
convex game correspond to the pairs `(i', i'')` with `i' ∈ C(y, i'')`. -/
theorem claim_5_2_adjacent_count [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {y : ι → ℝ} (hy : y ∈ (core f).extremePoints ℝ) :
    Set.BijOn (fun p : ι × ι => transfer y p.1 p.2 (coverStep f y p.1 p.2)) (coverPairs f y)
        {z | IsAdjacent (core f) y z} ∧
      {z | IsAdjacent (core f) y z}.ncard = (coverPairs f y).card := by
  have hb : Set.BijOn (fun p : ι × ι => transfer y p.1 p.2 (coverStep f y p.1 p.2))
      (coverPairs f y) {z | IsAdjacent (core f) y z} := by
    refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_, fun z hz => ?_⟩
    · exact (cover_adjacent h hy (mem_coverPairs.1 hp)).2
    · obtain ⟨a, b⟩ := p
      obtain ⟨c, d⟩ := q
      have h1 := mem_coverPairs.1 hp
      have h2 := mem_coverPairs.1 hq
      have hab : a ≠ b := (mem_tightCovers.1 h1).1.2
      have hcd : c ≠ d := (mem_tightCovers.1 h2).1.2
      have p1 := (cover_adjacent h hy h1).1
      have p2 := (cover_adjacent h hy h2).1
      simp only at hpq
      have e1 := congrFun hpq a
      have e2 := congrFun hpq b
      rw [transfer_fst hab] at e1
      rw [transfer_snd hab] at e2
      have h3 : a = c := by
        by_contra hne
        by_cases had : a = d
        · have e3 : transfer y c d (coverStep f y c d) a = y a - coverStep f y c d := by
            rw [had, transfer_snd hcd]
          linarith
        · rw [transfer_of_ne hne had] at e1; linarith
      have h4 : b = d := by
        by_contra hne
        by_cases hbc : b = c
        · have e3 : transfer y c d (coverStep f y c d) b = y b + coverStep f y c d := by
            rw [hbc, transfer_fst hcd]
          linarith
        · rw [transfer_of_ne hbc hne] at e2; linarith
      rw [h3, h4]
    · obtain ⟨i', i'', hc, he⟩ := cover_of_adjacent h hz
      exact ⟨(i', i''), mem_coverPairs.2 hc, he.symm⟩
  refine ⟨hb, ?_⟩
  rw [← hb.image_eq, hb.injOn.ncard_image, Set.ncard_coe_finset]

/-- **Topkis, p. 234**: an extreme point of the core of a convex game with `n` players has at most
`n (n - 1) / 2` adjacent extreme points. -/
theorem claim_5_2_adjacent_le [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) {y : ι → ℝ}
    (hy : y ∈ (core f).extremePoints ℝ) :
    {z | IsAdjacent (core f) y z}.ncard ≤ Fintype.card ι * (Fintype.card ι - 1) / 2 := by
  rw [(claim_5_2_adjacent_count h hy).2]
  refine card_le_of_asymm fun a b hab hba => ?_
  have h1 := ((claim_5_2_covers_iff hy.1).1 (mem_coverPairs.1 hab)).1
  have h2 := ((claim_5_2_covers_iff hy.1).1 (mem_coverPairs.1 hba)).1
  exact h1.2 ((theorem_5_2_9_a h hy).antisymm _ _ h1.1 h2.1)

/-- The better bound `n² / 4`, rounded down: the pairs with `i' ∈ C(y, i'')` are the edges of a
graph without triangles, so Mantel's theorem applies. For `n ≥ 3` it is smaller than the bound
`n (n - 1) / 2` in the book. -/
theorem claim_5_2_adjacent_le_sharp [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {y : ι → ℝ} (hy : y ∈ (core f).extremePoints ℝ) :
    {z | IsAdjacent (core f) y z}.ncard ≤ Fintype.card ι ^ 2 / 4 := by
  classical
  rw [(claim_5_2_adjacent_count h hy).2]
  have hp := theorem_5_2_9_a h hy
  have hcov : ∀ a b, (a, b) ∈ coverPairs f y ↔ (TightLE f y a b ∧ a ≠ b) ∧
      ¬ ∃ c, (TightLE f y c b ∧ c ≠ b) ∧ TightLE f y a c ∧ a ≠ c := fun a b => by
    rw [mem_coverPairs, claim_5_2_covers_iff hy.1]
  let G : SimpleGraph ι := SimpleGraph.fromRel fun a b => (a, b) ∈ coverPairs f y
  have hG : ∀ a b, G.Adj a b ↔ (a, b) ∈ coverPairs f y ∨ (b, a) ∈ coverPairs f y := fun a b => by
    rw [SimpleGraph.fromRel_adj]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rcases h with h1 | h1
    · exact ((hcov _ _).1 h1).1.2
    · exact ((hcov _ _).1 h1).1.2.symm
  have hfree : G.CliqueFree (2 + 1) := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.1 hs
    rw [hG, hcov, hcov] at hab hac hbc
    have hanti : ∀ p q, TightLE f y p q → TightLE f y q p → p = q := fun p q => hp.antisymm p q
    have htri : ∀ p q r, (TightLE f y p q ∧ p ≠ q) → (TightLE f y q r ∧ q ≠ r) →
        ((TightLE f y p r ∧ p ≠ r) ∧
          ¬ ∃ c, (TightLE f y c r ∧ c ≠ r) ∧ TightLE f y p c ∧ p ≠ c) → False :=
      fun p q r h1 h2 h3 => h3.2 ⟨q, h2, h1.1, h1.2⟩
    have hcyc : ∀ p q r, (TightLE f y p q ∧ p ≠ q) → (TightLE f y q r ∧ q ≠ r) →
        (TightLE f y r p ∧ r ≠ p) → False :=
      fun p q r h1 h2 h3 => h1.2 (hanti p q h1.1 (h2.1.trans h3.1))
    rcases hab with h1 | h1 <;> rcases hac with h2 | h2 <;> rcases hbc with h3 | h3
    · exact htri a b c h1.1 h3.1 h2
    · exact htri a c b h2.1 h3.1 h1
    · exact hcyc a b c h1.1 h3.1 h2.1
    · exact htri c a b h2.1 h1.1 h3
    · exact htri b a c h1.1 h2.1 h3
    · exact hcyc b a c h1.1 h2.1 h3.1
    · exact htri b c a h3.1 h2.1 h1
    · exact htri c b a h3.1 h1.1 h2
  have h1 := hfree.card_edgeFinset_le
  have h2 : (coverPairs f y).card ≤ G.edgeFinset.card := by
    refine Finset.card_le_card_of_injOn (fun p => s(p.1, p.2)) (fun p hp' => ?_) ?_
    · simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact (hG _ _).2 (Or.inl hp')
    · rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd he
      rcases Sym2.eq_iff.1 he with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Prod.ext h3 h4
      · simp only at h3 h4
        subst h3 h4
        have e1 := ((hcov _ _).1 hab).1
        have e2 := ((hcov _ _).1 hcd).1
        exact absurd (hp.antisymm _ _ e1.1 e2.1) e1.2
  refine h2.trans (h1.trans ?_)
  rw [SimpleGraph.turanNumber_two]

/-- The number `n² / 4` is attained: for each finite set of players there is a convex game and an
extreme point of its core with so many adjacent extreme points. The tight sets are the sets that
contain all of `A` as soon as they contain a player outside `A`, where `A` has `n / 2` members. -/
theorem claim_5_2_adjacent_sharp_attained (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ f : Finset ι → ℝ, IsConvexGame f ∧ ∃ y ∈ (core f).extremePoints ℝ,
      {z | IsAdjacent (core f) y z}.ncard = Fintype.card ι ^ 2 / 4 := by
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (n := Fintype.card ι / 2) (by rw [Finset.card_univ]; omega)
  let L : Set (Finset ι) := {S | ∀ b ∈ S, b ∉ A → A ⊆ S}
  have hL : IsSublattice L := by
    refine ⟨fun S hS T hT b hb hbA => ?_, fun S hS T hT b hb hbA => ?_⟩
    · rcases Finset.mem_union.1 hb with h1 | h1
      · exact (hS b h1 hbA).trans Finset.subset_union_left
      · exact (hT b h1 hbA).trans Finset.subset_union_right
    · obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hb
      exact Finset.subset_inter (hS b h1 hbA) (hT b h2 hbA)
  obtain ⟨hf, hy, ht⟩ := claim_5_2_tight_converse hL (by intro b hb; simp at hb)
    (fun _ _ _ => Finset.subset_univ A)
  have ht' : ∀ S, IsTight (sublatticeGame L) (fun _ => 1) S ↔ ∀ b ∈ S, b ∉ A → A ⊆ S :=
    fun S => Set.ext_iff.1 ht S
  have hle : ∀ i j, TightLE (sublatticeGame L) (fun _ => 1) i j ↔ i = j ∨ (i ∈ A ∧ j ∉ A) := by
    intro i j
    rw [tightLE_iff_forall hy]
    constructor
    · intro h1
      by_cases hj : j ∈ A
      · refine Or.inl (Finset.mem_singleton.1 (h1 {j} (Finset.mem_singleton_self j)
          ((ht' _).2 fun b hb hbA => ?_)))
        exact absurd (Finset.mem_singleton.1 hb ▸ hj) hbA
      · have := h1 (insert j A) (Finset.mem_insert_self j A)
          ((ht' _).2 fun _ _ _ => Finset.subset_insert j A)
        rcases Finset.mem_insert.1 this with h2 | h2
        · exact Or.inl h2
        · exact Or.inr ⟨h2, hj⟩
    · rintro (rfl | ⟨h1, h2⟩) S hS hT
      · exact hS
      · exact (ht' S).1 hT j hS h2 h1
  have hp : IsPartialOrder ι (TightLE (sublatticeGame L) fun _ => 1) := by
    refine { toIsPreorder := claim_5_2_tightLE_preorder _ _, antisymm := fun a b hab hba => ?_ }
    rw [hle] at hab hba
    rcases hab with h1 | h1
    · exact h1
    · rcases hba with h2 | h2
      · exact h2.symm
      · exact absurd h2.1 h1.2
  have hext := theorem_5_2_9_b hf hy hp
  refine ⟨_, hf, _, hext, ?_⟩
  rw [(claim_5_2_adjacent_count hf hext).2]
  have hcov : coverPairs (sublatticeGame L) (fun _ => 1) = A ×ˢ Aᶜ := by
    ext ⟨a, b⟩
    rw [mem_coverPairs, claim_5_2_covers_iff hy, Finset.mem_product, Finset.mem_compl]
    simp only [hle]
    constructor
    · rintro ⟨⟨h1 | h1, h2⟩, _⟩
      · exact absurd h1 h2
      · exact h1
    · rintro ⟨h1, h2⟩
      refine ⟨⟨Or.inr ⟨h1, h2⟩, fun e => h2 (e ▸ h1)⟩, ?_⟩
      rintro ⟨c, ⟨h3 | h3, h4⟩, h5 | h5, h6⟩
      · exact h4 h3
      · exact h4 h3
      · exact h6 h5
      · exact h5.2 h3.1
  rw [hcov, Finset.card_product, Finset.card_compl, hA]
  generalize Fintype.card ι = n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have e1 : 2 * m / 2 = m := by omega
    have e2 : 2 * m - m = m := by omega
    have e3 : (2 * m) ^ 2 = 4 * (m * m) := by ring
    rw [e1, e2, e3]; omega
  · have e1 : (2 * m + 1) / 2 = m := by omega
    have e2 : 2 * m + 1 - m = m + 1 := by omega
    have e3 : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
    rw [e1, e2, e3]; omega

/-! ### Consecutive players -/

/-- For a strictly supermodular game consecutive players of the permutation that generates `y` are
related by `C`. -/
theorem consecutive_cover_of_strict [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (hs : StrictSupermodularOn f Set.univ) (π : Fin (Fintype.card ι) ≃ ι) {j : ℕ}
    (hj : j + 1 < Fintype.card ι) :
    π ⟨j, by omega⟩ ∈ tightCovers f (greedy f π) (π ⟨j + 1, hj⟩) := by
  have hy := greedy_extreme h π
  refine cover_of_consecutive h.empty hy.1 hj ?_
  rcases (theorem_5_2_9_e h hs hy).total (π ⟨j, by omega⟩) (π ⟨j + 1, hj⟩) with h1 | h1
  · exact h1
  · have h2 := greedy_tightLE_pos h.empty hy.1 h1
    simp [Fin.le_def] at h2

/-- **Topkis, p. 234**: if `f` is strictly supermodular, then for each extreme point of the core
there are exactly `n - 1` pairs `(i', i'')` with `i' ∈ C(y, i'')`, and there are exactly `n - 1`
adjacent extreme points. (For `n = 0` this is `0`.) -/
theorem claim_5_2_adjacent_strict [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (hs : StrictSupermodularOn f Set.univ) {y : ι → ℝ} (hy : y ∈ (core f).extremePoints ℝ) :
    (coverPairs f y).card = Fintype.card ι - 1 ∧
      {z | IsAdjacent (core f) y z}.ncard = Fintype.card ι - 1 := by
  rw [(claim_5_2_adjacent_count h hy).2, and_self]
  obtain ⟨π, rfl⟩ := exists_greedy_eq h hy
  rw [← Finset.card_range (Fintype.card ι - 1)]
  symm
  refine Finset.card_bij (fun j hj => (π ⟨j, by rw [Finset.mem_range] at hj; omega⟩,
    π ⟨j + 1, by rw [Finset.mem_range] at hj; omega⟩)) (fun j hj => ?_) (fun j hj k hk e => ?_) ?_
  · exact mem_coverPairs.2 (consecutive_cover_of_strict h hs π _)
  · have := π.injective (Prod.ext_iff.1 e).1
    exact Fin.ext_iff.1 this
  · rintro ⟨a, b⟩ hab
    obtain ⟨ρ, j, hj, h1, _, _, h2, h3⟩ :=
      claim_5_2_cover_permutation h hy (mem_coverPairs.1 hab)
    have h4 : π = ρ := (lemma_5_2_2 h).1 hs h1
    subst h4
    exact ⟨j, Finset.mem_range.2 (by omega), Prod.ext h3 h2⟩

/-- **Topkis, pp. 234-235**: let the greedy algorithm generate `y'` with a permutation in which `i'`
is directly before `i''`, and `y''` with the permutation after `i'` and `i''` change places. Either
`i' ∈ C(y', i'')`, and then `y''` is an extreme point adjacent to `y'`; or `i' ∉ B(y', i'')`, and
then `y'' = y'`. -/
theorem claim_5_2_exchange_adjacent [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (π : Fin (Fintype.card ι) ≃ ι) {j : ℕ} (hj : j + 1 < Fintype.card ι) {i' i'' : ι}
    (h' : π ⟨j, by omega⟩ = i') (h'' : π ⟨j + 1, hj⟩ = i'') :
    (i' ∈ tightCovers f (greedy f π) i'' ∧
        greedy f (swapPlayers π i' i'') ≠ greedy f π ∧
        IsAdjacent (core f) (greedy f π) (greedy f (swapPlayers π i' i''))) ∨
      (i' ∉ tightHull f (greedy f π) i'' ∧
        greedy f (swapPlayers π i' i'') = greedy f π) := by
  subst h' h''
  have hy := greedy_extreme h π
  have hij : π ⟨j, by omega⟩ ≠ π ⟨j + 1, hj⟩ := fun e => by
    have := Fin.ext_iff.1 (π.injective e); simp at this
  have he := greedy_exchange_eq_transfer f π hj
  have hg := exchangeGain_pos_iff h π hj
  rw [swapPlayers_eq_exchange, ← tightLE_iff_mem hy.1]
  by_cases hle : TightLE f (greedy f π) (π ⟨j, by omega⟩) (π ⟨j + 1, hj⟩)
  · refine Or.inl ⟨cover_of_consecutive h.empty hy.1 hj hle, fun e => ?_, ?_⟩
    · have := congrFun e (π ⟨j, by omega⟩)
      rw [he, transfer_fst hij] at this
      linarith [hg.2 hle]
    · refine (theorem_5_2_12 h hy (greedy_extreme h _)).2 ⟨_, _, ⟨?_, ?_, fun k h1 h2 => ?_⟩,
        cover_of_consecutive h.empty hy.1 hj hle⟩
      · rw [he, transfer_fst hij]; linarith [hg.2 hle]
      · rw [he, transfer_snd hij]; linarith [hg.2 hle]
      · rw [he, transfer_of_ne h1 h2]
  · refine Or.inr ⟨hle, ?_⟩
    have h0 : exchangeGain f π j hj = 0 :=
      le_antisymm (not_lt.1 fun hpos => hle (hg.1 hpos)) (exchangeGain_nonneg h.supermodular π hj)
    rw [he, h0]
    funext k
    simp [transfer]

/-- Adjacent extreme points come from permutations that differ by an exchange. -/
theorem exchange_of_adjacent [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {y' y'' : ι → ℝ} (hadj : IsAdjacent (core f) y' y'') :
    ∃ (π : Fin (Fintype.card ι) ≃ ι) (j : ℕ) (hj : j + 1 < Fintype.card ι),
      y' = greedy f π ∧ y'' = greedy f (exchange π j hj) ∧ 0 < exchangeGain f π j hj := by
  obtain ⟨i', i'', ⟨h1, _, h3⟩, hc⟩ := (theorem_5_2_12 h hadj.1 hadj.2.1).1 hadj
  obtain ⟨π, j, hj, h4, _, _, h5, h6⟩ := claim_5_2_cover_permutation h hadj.1 hc
  obtain ⟨h7, h8, _, _, h9⟩ :=
    claim_5_2_two_components_permutation h hadj.1 hadj.2.1 h1 h3 h4 hj h6 h5
  refine ⟨π, j, hj, h4, ?_, by linarith⟩
  rw [h8, ← swapPlayers_eq_exchange, h5, h6]

end Topkis.ConvexGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Paths of adjacent extreme points and inversions of permutations

Topkis, *Supermodularity and Complementarity*, Section 5.2.3 (p. 235).

* `IsPath P x m`: the points `x 0, …, x m` are extreme points of `P`, each adjacent to the next one;
  `m` is the path length. `IsIncreasingPath` and `IsStrictPath` are the `r`-increasing and strictly
  `r`-increasing paths.
* `pathDistance`, `pathDiameter`: the distance of two extreme points and the diameter. They are
  natural numbers; for the core of a convex game each two extreme points are joined by a path, so
  the minimum and the maximum in the book exist (`pathDistance_attained`, `PathBounds`).
* `invPairs k π`: the pairs of players that are not in the order of the key `k` in the permutation
  `π`. An exchange of two consecutive players in the wrong order removes exactly one pair
  (`invPairs_exchange`).
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

/-! ### Paths -/

/-- The points `x 0, …, x m` are a **path** in `P` of **path length** `m` (Topkis, p. 235): extreme
points, each adjacent to the next one. -/
def IsPath {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E) (x : ℕ → E) (m : ℕ) : Prop :=
  (∀ k ≤ m, x k ∈ P.extremePoints ℝ) ∧ ∀ k < m, IsAdjacent P (x k) (x (k + 1))

/-- The **distance** of two extreme points (Topkis, p. 235): the minimum path length. -/
noncomputable def pathDistance {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E)
    (a b : E) : ℕ :=
  sInf {m | ∃ x, IsPath P x m ∧ x 0 = a ∧ x m = b}

/-- The **diameter** (Topkis, p. 235): the maximum distance of two extreme points. -/
noncomputable def pathDiameter {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E) : ℕ :=
  sSup {d | ∃ a ∈ P.extremePoints ℝ, ∃ b ∈ P.extremePoints ℝ, d = pathDistance P a b}

/-- An **`r`-increasing** path (Topkis, p. 235). -/
def IsIncreasingPath {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) (r : ι → ℝ) (x : ℕ → ι → ℝ)
    (m : ℕ) : Prop :=
  IsPath P x m ∧ ∀ k < m, ∑ i, r i * x k i ≤ ∑ i, r i * x (k + 1) i

/-- A **strictly `r`-increasing** path (Topkis, p. 235). -/
def IsStrictPath {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) (r : ι → ℝ) (x : ℕ → ι → ℝ)
    (m : ℕ) : Prop :=
  IsPath P x m ∧ ∀ k < m, ∑ i, r i * x k i < ∑ i, r i * x (k + 1) i

/-- If two points are joined by a path, then the distance is the length of a shortest path. -/
theorem pathDistance_attained {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E} {a b : E}
    (h : ∃ x m, IsPath P x m ∧ x 0 = a ∧ x m = b) :
    IsLeast {m | ∃ x, IsPath P x m ∧ x 0 = a ∧ x m = b} (pathDistance P a b) := by
  obtain ⟨x, m, h⟩ := h
  exact ⟨Nat.sInf_mem ⟨m, x, h⟩, fun _ hk => Nat.sInf_le hk⟩

/-- A point in front of a sequence. -/
def consPath {E : Type*} (a : E) (x : ℕ → E) : ℕ → E
  | 0 => a
  | k + 1 => x k

/-- A path can be extended at the front by an adjacent extreme point. -/
theorem isPath_cons {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E} {a : E} {x : ℕ → E}
    {m : ℕ} (h : IsPath P x m) (ha : IsAdjacent P a (x 0)) : IsPath P (consPath a x) (m + 1) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · cases k with
    | zero => exact ha.1
    | succ k => exact h.1 k (by omega)
  · cases k with
    | zero => exact ha
    | succ k => exact h.2 k (by omega)

/-- The first points of a path are a path. -/
theorem isPath_of_le {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E} {x : ℕ → E}
    {l m : ℕ} (h : IsPath P x m) (hl : l ≤ m) : IsPath P x l :=
  ⟨fun k hk => h.1 k (hk.trans hl), fun k hk => h.2 k (hk.trans_le hl)⟩

/-! ### Inversions -/

variable {ι : Type*} [Fintype ι]

/-- If a key does not increase along a permutation, then two consecutive players are in the wrong
order. -/
theorem exists_descent {κ : Type*} [LinearOrder κ] {k : ι → κ} {π : Fin (Fintype.card ι) ≃ ι}
    (h : ¬ Monotone fun j => k (π j)) : ∃ (j : ℕ) (hj : j + 1 < Fintype.card ι),
      k (π ⟨j + 1, hj⟩) < k (π ⟨j, by omega⟩) := by
  by_contra hno
  push Not at hno
  refine h fun a b hab => ?_
  have key : ∀ (d : ℕ) (hd : (a : ℕ) + d < Fintype.card ι), k (π a) ≤ k (π ⟨a + d, hd⟩) := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih => intro hd; exact (ih (by omega)).trans (hno (a + d) hd)
  have h1 := key (b - a) (by have := b.2; have := Fin.le_def.1 hab; omega)
  have h2 : (⟨(a : ℕ) + (b - a), by have := b.2; have := Fin.le_def.1 hab; omega⟩ :
      Fin (Fintype.card ι)) = b := Fin.ext (by have := Fin.le_def.1 hab; simp only; omega)
  rwa [h2] at h1

open Classical in
/-- The pairs `(a, b)` with `a` before `b` in the permutation although the key of `a` is larger. -/
noncomputable def invPairs {κ : Type*} [LinearOrder κ] (k : ι → κ)
    (π : Fin (Fintype.card ι) ≃ ι) : Finset (ι × ι) :=
  Finset.univ.filter fun p => π.symm p.1 < π.symm p.2 ∧ k p.2 < k p.1

/-- Membership in `invPairs`. -/
theorem mem_invPairs {κ : Type*} [LinearOrder κ] {k : ι → κ} {π : Fin (Fintype.card ι) ≃ ι}
    {a b : ι} : (a, b) ∈ invPairs k π ↔ π.symm a < π.symm b ∧ k b < k a := by
  simp [invPairs]

/-- There are at most `n (n - 1) / 2` inversions. -/
theorem card_invPairs_le {κ : Type*} [LinearOrder κ] (k : ι → κ) (π : Fin (Fintype.card ι) ≃ ι) :
    (invPairs k π).card ≤ Fintype.card ι * (Fintype.card ι - 1) / 2 :=
  card_le_of_asymm fun _ _ h1 h2 =>
    absurd (mem_invPairs.1 h1).1 (not_lt.2 (mem_invPairs.1 h2).1.le)

/-- When two consecutive players in the wrong order change places, there is one inversion less. -/
theorem invPairs_exchange {κ : Type*} [LinearOrder κ] {k : ι → κ} {π : Fin (Fintype.card ι) ≃ ι}
    {j : ℕ} {hj : j + 1 < Fintype.card ι} (hk : k (π ⟨j + 1, hj⟩) < k (π ⟨j, by omega⟩)) :
    (invPairs k (exchange π j hj)).card + 1 = (invPairs k π).card := by
  classical
  have h1 : (π ⟨j, by omega⟩, π ⟨j + 1, hj⟩) ∈ invPairs k π :=
    mem_invPairs.2 ⟨by simp [Fin.lt_def], hk⟩
  have e1 : (exchange π j hj).symm (π ⟨j, by omega⟩) = ⟨j + 1, hj⟩ := by
    rw [Equiv.symm_apply_eq, exchange_snd]
  have e2 : (exchange π j hj).symm (π ⟨j + 1, hj⟩) = ⟨j, by omega⟩ := by
    rw [Equiv.symm_apply_eq, exchange_fst]
  have h2 : invPairs k (exchange π j hj) =
      (invPairs k π).erase (π ⟨j, by omega⟩, π ⟨j + 1, hj⟩) := by
    ext ⟨a, b⟩
    rw [Finset.mem_erase, mem_invPairs, mem_invPairs, ne_eq, Prod.mk.injEq]
    by_cases h3 : a = π ⟨j, by omega⟩ ∧ b = π ⟨j + 1, hj⟩
    · obtain ⟨rfl, rfl⟩ := h3
      rw [e1, e2]
      simp [Fin.lt_def]
    · by_cases h4 : a = π ⟨j + 1, hj⟩ ∧ b = π ⟨j, by omega⟩
      · obtain ⟨rfl, rfl⟩ := h4
        simp [hk.not_gt]
      · rw [exchange_symm_lt_iff π hj h3 h4]
        simp [h3]
  rw [h2]
  exact Finset.card_erase_add_one h1

/-- An exchange of two players with different keys changes the number of inversions by one. -/
theorem invPairs_exchange_le {κ : Type*} [LinearOrder κ] {k : ι → κ}
    {π : Fin (Fintype.card ι) ≃ ι} {j : ℕ} {hj : j + 1 < Fintype.card ι}
    (hk : k (π ⟨j, by omega⟩) ≠ k (π ⟨j + 1, hj⟩)) :
    (invPairs k π).card ≤ (invPairs k (exchange π j hj)).card + 1 := by
  rcases lt_or_gt_of_ne hk with h | h
  · have h1 := invPairs_exchange (k := k) (π := exchange π j hj) (hj := hj)
      (by rw [exchange_fst, exchange_snd]; exact h)
    rw [exchange_exchange] at h1
    omega
  · exact (invPairs_exchange h).ge

/-- If all pairs are in the right order, then there is no inversion. -/
theorem invPairs_eq_empty {κ : Type*} [LinearOrder κ] {k : ι → κ} {π : Fin (Fintype.card ι) ≃ ι}
    (h : Monotone fun j => k (π j)) : invPairs k π = ∅ := by
  refine Finset.eq_empty_of_forall_notMem ?_
  rintro ⟨a, b⟩ hab
  obtain ⟨h1, h2⟩ := mem_invPairs.1 hab
  have h3 := h h1.le
  simp only [Equiv.apply_symm_apply] at h3
  exact absurd h2 (not_lt.2 h3)

/-- If all pairs are in the wrong order, then there are `n (n - 1) / 2` inversions. -/
theorem card_invPairs_eq {κ : Type*} [LinearOrder κ] {k : ι → κ} {π : Fin (Fintype.card ι) ≃ ι}
    (h : StrictAnti fun j => k (π j)) :
    (invPairs k π).card = Fintype.card ι * (Fintype.card ι - 1) / 2 := by
  classical
  refine le_antisymm (card_invPairs_le k π) ?_
  have h1 : (Finset.univ : Finset ι).offDiag ⊆
      invPairs k π ∪ (invPairs k π).map (Equiv.prodComm ι ι).toEmbedding := by
    rintro ⟨a, b⟩ hab
    have hne : π.symm a ≠ π.symm b := π.symm.injective.ne (Finset.mem_offDiag.1 hab).2.2
    have key : ∀ a b, π.symm a < π.symm b → (a, b) ∈ invPairs k π := fun a b hlt => by
      have := h hlt
      simp only [Equiv.apply_symm_apply] at this
      exact mem_invPairs.2 ⟨hlt, this⟩
    rcases lt_or_gt_of_ne hne with h2 | h2
    · exact Finset.mem_union_left _ (key a b h2)
    · refine Finset.mem_union_right _ ?_
      simp only [Finset.mem_map_equiv, Equiv.prodComm_symm, Equiv.prodComm_apply,
        Prod.swap_prod_mk]
      exact key b a h2
  have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  rw [Finset.card_map, Finset.offDiag_card, Finset.card_univ] at h2
  refine Nat.div_le_of_le_mul ?_
  rw [Nat.mul_sub, mul_one]
  omega

end Topkis.ConvexGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Lengths of paths on the core

Topkis, *Supermodularity and Complementarity*, Theorem 5.2.13 and the text before it (pp. 235-238).

* `theorem_5_2_13_a`: strictly `r`-increasing paths have length at most `(n - 1) f N` if `f` is
  increasing with integer values.
* `theorem_5_2_13_b`: an `r`-increasing path of length at most `n (n - 1) / 2` to each extreme point
  that maximizes `r · y`, strictly increasing up to the first maximizer.
* `theorem_5_2_13_c_le`, `theorem_5_2_13_c_eq`: lengths of strictly `r`-increasing paths if `f` is
  strictly supermodular.
* `theorem_5_2_13_d_le`, `theorem_5_2_13_d_eq`, `theorem_5_2_13_d_attained`: the diameter.
  `claim_5_2_distance_strict`: for a strictly supermodular `f` the distance of two extreme points is
  the number of pairs of players that their permutations order differently.
* `claim_5_2_distinct_strict`, `claim_5_2_distinct_unique`, `claim_5_2_distinct_path`: coefficients
  `r` with distinct components.
* `claim_5_2_no_strict_path`, `claim_5_2_no_strict_path_instance`: a strictly `r`-increasing path to
  a given maximizer need not exist.
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

variable {ι : Type*} [Fintype ι]

/-! ### Values along a step -/

/-- The change of a linear function at an exchange. -/
theorem greedy_exchange_value [DecidableEq ι] (f : Finset ι → ℝ) (r : ι → ℝ)
    (π : Fin (Fintype.card ι) ≃ ι) {j : ℕ} (hj : j + 1 < Fintype.card ι) :
    ∑ i, r i * greedy f (exchange π j hj) i = ∑ i, r i * greedy f π i +
      exchangeGain f π j hj * (r (π ⟨j, by omega⟩) - r (π ⟨j + 1, hj⟩)) := by
  rw [greedy_exchange_eq_transfer, transfer_linear]

/-- **Topkis, p. 235**: if the components of `r` are distinct, then each `r`-increasing path on the
core of a convex game is strictly `r`-increasing. -/
theorem claim_5_2_distinct_strict [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {r : ι → ℝ} (hr : Function.Injective r) {x : ℕ → ι → ℝ} {m : ℕ}
    (hx : IsIncreasingPath (core f) r x m) : IsStrictPath (core f) r x m := by
  refine ⟨hx.1, fun k hk => lt_of_le_of_ne (hx.2 k hk) fun e => ?_⟩
  obtain ⟨π, j, hj, h1, h2, h3⟩ := exchange_of_adjacent h (hx.1.2 k hk)
  rw [h1, h2, greedy_exchange_value] at e
  have h4 : exchangeGain f π j hj * (r (π ⟨j, by omega⟩) - r (π ⟨j + 1, hj⟩)) = 0 := by linarith
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact h3.ne' h5
  · have := Fin.ext_iff.1 (π.injective (hr (sub_eq_zero.1 h5)))
    simp at this

/-- **Topkis, p. 235**: if the components of `r` are distinct, then only one extreme point of the
core of a convex game maximizes `r · y`. -/
theorem claim_5_2_distinct_unique [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {r : ι → ℝ} (hr : Function.Injective r) :
    ∃! y, y ∈ (core f).extremePoints ℝ ∧ y ∈ argmaxOn (fun y => ∑ i, r i * y i) (core f) := by
  obtain ⟨π, hπ⟩ := exists_perm_monotone r
  refine ⟨greedy f π, ⟨greedy_extreme h π, (claim_5_2_linear_max h r).1 π hπ⟩, fun y hy => ?_⟩
  obtain ⟨ρ, rfl, hρ⟩ := exists_sorted_perm_of_max h hy.1 ((theorem_5_2_10 h hy.1 r).1 hy.2)
  have hs : ∀ σ : Fin (Fintype.card ι) ≃ ι, (Monotone fun j => r (σ j)) →
      ∀ a b, σ.symm a < σ.symm b ↔ r a < r b := fun σ hσ a b => by
    have := (hσ.strictMono_of_injective (hr.comp σ.injective)).lt_iff_lt
      (a := σ.symm a) (b := σ.symm b)
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm
  rw [perm_eq_of_symm_lt fun a b hab => (hs π hπ a b).2 ((hs ρ hρ a b).1 hab)]

/-! ### Theorem 5.2.13(a) -/

/-- The number of distinct values of `r` below `r i`, as in the proof on p. 236. -/
noncomputable def valueRank (r : ι → ℝ) (i : ι) : ℕ := by
  classical exact ((Finset.univ.image r).filter fun q => q < r i).card

/-- The rank increases strictly with the value. -/
theorem valueRank_lt {r : ι → ℝ} {a b : ι} (h : r a < r b) : valueRank r a < valueRank r b := by
  classical
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun q hq => ?_) |>.2 ⟨r a, ?_, ?_⟩)
  · rw [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, hq.2.trans h⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem r (Finset.mem_univ a), h⟩
  · simp

/-- The rank is smaller than the number of players. -/
theorem valueRank_lt_card (r : ι → ℝ) (i : ι) : valueRank r i < Fintype.card ι := by
  classical
  refine lt_of_lt_of_le (Finset.card_lt_card (Finset.ssubset_iff_of_subset
    (Finset.filter_subset _ _) |>.2 ⟨r i, Finset.mem_image_of_mem r (Finset.mem_univ i), ?_⟩))
    (Finset.card_image_le.trans Finset.card_univ.le)
  simp

/-- **Topkis, p. 236**, from Theorem 5.2.4(a): if `f` has integer values, then the extreme points of
the core of the convex game have integer components. -/
theorem claim_5_2_integer_extreme [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (hint : ∀ S, ∃ z : ℤ, f S = z) {y : ι → ℝ} (hy : y ∈ (core f).extremePoints ℝ) (i : ι) :
    ∃ z : ℤ, y i = z := by
  obtain ⟨π, rfl⟩ := exists_greedy_eq h hy
  obtain ⟨a, ha⟩ := hint (ahead π (π.symm i + 1))
  obtain ⟨b, hb⟩ := hint (ahead π (π.symm i))
  exact ⟨a - b, by rw [greedy, ha, hb]; push_cast; rfl⟩

/-- **Topkis, p. 236**: a path on the core of a convex game is strictly `r`-increasing if and only
if it is strictly increasing for the ranks of the components of `r`. -/
theorem claim_5_2_rank_path_iff [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {r : ι → ℝ} {x : ℕ → ι → ℝ} {m : ℕ} : IsStrictPath (core f) r x m ↔
      IsStrictPath (core f) (fun i => (valueRank r i : ℝ)) x m := by
  refine and_congr_right fun hx => forall₂_congr fun k hk => ?_
  obtain ⟨π, j, hj, h1, h2, h3⟩ := exchange_of_adjacent h (hx.2 k hk)
  have key : ∀ q : ι → ℝ, ∑ i, q i * x k i < ∑ i, q i * x (k + 1) i ↔
      q (π ⟨j + 1, hj⟩) < q (π ⟨j, by omega⟩) := fun q => by
    rw [h1, h2, greedy_exchange_value, lt_add_iff_pos_right, mul_pos_iff_of_pos_left h3, sub_pos]
  rw [key, key, Nat.cast_lt]
  refine ⟨valueRank_lt, fun hlt => ?_⟩
  by_contra hle
  rcases (not_lt.1 hle).lt_or_eq with h4 | h4
  · exact absurd (valueRank_lt h4) (not_lt.2 hlt.le)
  · refine hlt.ne ?_
    unfold valueRank
    rw [h4]

/-- **Theorem 5.2.13(a)** (Topkis, p. 235): if the characteristic function of a convex game has
integer values and is increasing, then each strictly `r`-increasing path on the core has length at
most `(n - 1) f N`. -/
theorem theorem_5_2_13_a [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (hint : ∀ S, ∃ z : ℤ, f S = z) (hmono : Monotone f) {r : ι → ℝ} {x : ℕ → ι → ℝ} {m : ℕ}
    (hx : IsStrictPath (core f) r x m) :
    (m : ℝ) ≤ ((Fintype.card ι : ℝ) - 1) * f Finset.univ := by
  have hstep : ∀ k < m, ∑ i, (valueRank r i : ℝ) * x k i + 1 ≤
      ∑ i, (valueRank r i : ℝ) * x (k + 1) i := by
    intro k hk
    obtain ⟨π, j, hj, h1, h2, h3⟩ := exchange_of_adjacent h (hx.1.2 k hk)
    have h4 := hx.2 k hk
    rw [h1, h2, greedy_exchange_value] at h4
    have h5 : r (π ⟨j + 1, hj⟩) < r (π ⟨j, by omega⟩) := by
      have : 0 < exchangeGain f π j hj * (r (π ⟨j, by omega⟩) - r (π ⟨j + 1, hj⟩)) := by linarith
      exact sub_pos.1 ((mul_pos_iff_of_pos_left h3).1 this)
    have h6 : (1 : ℝ) ≤ valueRank r (π ⟨j, by omega⟩) - valueRank r (π ⟨j + 1, hj⟩) := by
      have : (valueRank r (π ⟨j + 1, hj⟩) : ℝ) + 1 ≤ valueRank r (π ⟨j, by omega⟩) := by
        exact_mod_cast valueRank_lt h5
      linarith
    have h7 : 1 ≤ exchangeGain f π j hj := by
      obtain ⟨a, ha⟩ := hint (ahead π (j + 2))
      obtain ⟨b, hb⟩ := hint (ahead π j)
      obtain ⟨c, hc⟩ := hint (ahead π (j + 1))
      obtain ⟨d, hd⟩ := hint (insert (π ⟨j + 1, hj⟩) (ahead π j))
      rw [exchangeGain, ha, hb, hc, hd] at h3 ⊢
      have h8 : (0 : ℤ) < a + b - c - d := by exact_mod_cast h3
      exact_mod_cast (by omega : (1 : ℤ) ≤ a + b - c - d)
    rw [h1, h2, greedy_exchange_value]
    nlinarith
  have hsum : ∀ k ≤ m, ∑ i, (valueRank r i : ℝ) * x 0 i + k ≤
      ∑ i, (valueRank r i : ℝ) * x k i := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstep k (by omega)
      push_cast
      linarith
  have hnn : ∀ k ≤ m, ∀ i, 0 ≤ x k i := fun k hk i => by
    have h1 := (core_bounds (hx.1.1 k hk).1 i).1
    have h2 := hmono (Finset.empty_subset {i})
    rw [h.empty] at h2
    exact h2.trans h1
  have h0 : 0 ≤ ∑ i, (valueRank r i : ℝ) * x 0 i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hnn 0 (Nat.zero_le m) i)
  have h1 : ∑ i, (valueRank r i : ℝ) * x m i ≤ ∑ i, ((Fintype.card ι : ℝ) - 1) * x m i := by
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hnn m le_rfl i)
    have : (valueRank r i : ℝ) + 1 ≤ Fintype.card ι := by exact_mod_cast valueRank_lt_card r i
    linarith
  rw [← Finset.mul_sum, (mem_core.1 (hx.1.1 m le_rfl).1).1] at h1
  linarith [hsum m le_rfl]

omit [Fintype ι] in
/-- An instance of the assumptions of Theorem 5.2.13(a): `S ↦ |S|²`. -/
theorem theorem_5_2_13_a_instance [DecidableEq ι] : IsConvexGame (squareGame (ι := ι)) ∧
    (∀ S : Finset ι, ∃ z : ℤ, squareGame S = z) ∧ Monotone (squareGame (ι := ι)) := by
  refine ⟨squareGame_isConvexGame.1, fun S => ⟨(S.card : ℤ) ^ 2, by simp [squareGame]⟩,
    fun S T hST => ?_⟩
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (Finset.card_le_card hST)) 2

/-! ### Theorem 5.2.13(b) -/

/-- A permutation whose players are in the order of `ρ` is `ρ`. -/
theorem perm_eq_of_monotone {π ρ : Fin (Fintype.card ι) ≃ ι}
    (h : Monotone fun j => ρ.symm (π j)) : π = ρ :=
  perm_eq_of_symm_lt fun a b hab => by
    have := h.strictMono_of_injective (ρ.symm.injective.comp π.injective) hab
    simpa using this

/-- The paths of the proof of Theorem 5.2.13(b): from the greedy payoffs of `π` to those of `ρ`,
where `r` increases along `ρ`, by exchanges of consecutive players that are not in the order of
`ρ`. The length is at most the number of such pairs. -/
theorem exists_path_of_inversions [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {r : ι → ℝ} {ρ : Fin (Fintype.card ι) ≃ ι} (hρ : Monotone fun j => r (ρ j)) (N : ℕ) :
    ∀ π : Fin (Fintype.card ι) ≃ ι, (invPairs ρ.symm π).card = N → ∃ (x : ℕ → ι → ℝ) (m : ℕ),
      IsIncreasingPath (core f) r x m ∧ x 0 = greedy f π ∧ x m = greedy f ρ ∧ m ≤ N ∧
        ∀ k < m, x k ∉ argmaxOn (fun y => ∑ i, r i * y i) (core f) →
          ∑ i, r i * x k i < ∑ i, r i * x (k + 1) i := by
  have hrt : ∀ a b, ρ.symm a ≤ ρ.symm b → r a ≤ r b := fun a b hab => by
    have := hρ hab
    simpa using this
  induction N with
  | zero =>
    intro π hπ
    have h1 : π = ρ := by
      refine perm_eq_of_monotone (by_contra fun hno => ?_)
      obtain ⟨j, hj, hlt⟩ := exists_descent hno
      have := invPairs_exchange hlt
      omega
    subst h1
    exact ⟨fun _ => greedy f π, 0, ⟨⟨fun _ _ => greedy_extreme h π, fun k hk => by omega⟩,
      fun k hk => by omega⟩, rfl, rfl, le_rfl, fun k hk => by omega⟩
  | succ N ih =>
    intro π hπ
    have hdes : ∃ (j : ℕ) (hj : j + 1 < Fintype.card ι),
        ρ.symm (π ⟨j + 1, hj⟩) < ρ.symm (π ⟨j, by omega⟩) ∧
          (r (π ⟨j + 1, hj⟩) < r (π ⟨j, by omega⟩) ∨
            greedy f π ∈ argmaxOn (fun y => ∑ i, r i * y i) (core f)) := by
      by_cases hr : Monotone fun j => r (π j)
      · have hno : ¬ Monotone fun j => ρ.symm (π j) := fun hm => by
          rw [invPairs_eq_empty hm] at hπ
          simp at hπ
        obtain ⟨j, hj, hlt⟩ := exists_descent hno
        exact ⟨j, hj, hlt, Or.inr ((claim_5_2_linear_max h r).1 π hr)⟩
      · obtain ⟨j, hj, hlt⟩ := exists_descent hr
        exact ⟨j, hj, not_le.1 fun hle => absurd (hrt _ _ hle) (not_le.2 hlt), Or.inl hlt⟩
    obtain ⟨j, hj, hlt, hor⟩ := hdes
    have hcard := invPairs_exchange hlt
    obtain ⟨x, m, h1, h2, h3, h4, h5⟩ := ih (exchange π j hj) (by omega)
    have hex := claim_5_2_exchange_adjacent h π hj rfl rfl
    rw [swapPlayers_eq_exchange] at hex
    rcases hex with ⟨_, _, hadj⟩ | ⟨_, hsame⟩
    · have hval := greedy_exchange_value f r π hj
      have hg := exchangeGain_nonneg h.supermodular π hj
      have hrle := hrt _ _ hlt.le
      have hg' : exchangeGain f π j hj ≠ 0 := fun e => by
        refine hadj.2.2.1 ?_
        rw [greedy_exchange_eq_transfer, e]
        funext k; simp [transfer]
      refine ⟨consPath (greedy f π) x, m + 1, ⟨isPath_cons h1.1 (h2 ▸ hadj), fun k hk => ?_⟩,
        rfl, h3, by omega, fun k hk hmax => ?_⟩
      · cases k with
        | zero =>
          change ∑ i, r i * greedy f π i ≤ ∑ i, r i * x 0 i
          rw [h2, hval]
          have := mul_nonneg hg (sub_nonneg.2 hrle)
          linarith
        | succ k => exact h1.2 k (by omega)
      · cases k with
        | zero =>
          change ∑ i, r i * greedy f π i < ∑ i, r i * x 0 i
          rcases hor with hor | hor
          · rw [h2, hval]
            have := mul_pos (lt_of_le_of_ne hg (Ne.symm hg')) (sub_pos.2 hor)
            linarith
          · exact absurd hor hmax
        | succ k => exact h5 k (by omega) hmax
    · exact ⟨x, m, h1, h2.trans hsame, h3, by omega, h5⟩

/-- **Theorem 5.2.13(b)** (Topkis, p. 235): let `y'` and `y''` be extreme points of the core of a
convex game, and let `y''` maximize `r · y` over the core. There is an `r`-increasing path from `y'`
to `y''` of length at most `n (n - 1) / 2`, and each initial segment of it that has no maximizer
before its last point is strictly `r`-increasing; in particular the segment up to the first
maximizer. -/
theorem theorem_5_2_13_b [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) {r : ι → ℝ}
    {y' y'' : ι → ℝ} (hy' : y' ∈ (core f).extremePoints ℝ) (hy'' : y'' ∈ (core f).extremePoints ℝ)
    (hmax : y'' ∈ argmaxOn (fun y => ∑ i, r i * y i) (core f)) :
    ∃ (x : ℕ → ι → ℝ) (m : ℕ), IsIncreasingPath (core f) r x m ∧ x 0 = y' ∧ x m = y'' ∧
      m ≤ Fintype.card ι * (Fintype.card ι - 1) / 2 ∧
        ∀ l ≤ m, (∀ k < l, x k ∉ argmaxOn (fun y => ∑ i, r i * y i) (core f)) →
          IsStrictPath (core f) r x l := by
  obtain ⟨π, rfl⟩ := exists_greedy_eq h hy'
  obtain ⟨ρ, rfl, hρ⟩ := exists_sorted_perm_of_max h hy'' ((theorem_5_2_10 h hy'' r).1 hmax)
  obtain ⟨x, m, h1, h2, h3, h4, h5⟩ := exists_path_of_inversions h hρ _ π rfl
  exact ⟨x, m, h1, h2, h3, h4.trans (card_invPairs_le _ _), fun l hl hno =>
    ⟨isPath_of_le h1.1 hl, fun k hk => h5 k (hk.trans_le hl) (hno k hk)⟩⟩

/-- **Topkis, p. 235**: Theorem 5.2.13(b) for `r` with distinct components. From each extreme point
there is a strictly `r`-increasing path of length at most `n (n - 1) / 2` to the only extreme point
that maximizes `r · y`. -/
theorem claim_5_2_distinct_path [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {r : ι → ℝ} (hr : Function.Injective r) {y' y'' : ι → ℝ}
    (hy' : y' ∈ (core f).extremePoints ℝ) (hy'' : y'' ∈ (core f).extremePoints ℝ)
    (hmax : y'' ∈ argmaxOn (fun y => ∑ i, r i * y i) (core f)) :
    ∃ (x : ℕ → ι → ℝ) (m : ℕ), IsStrictPath (core f) r x m ∧ x 0 = y' ∧ x m = y'' ∧
      m ≤ Fintype.card ι * (Fintype.card ι - 1) / 2 := by
  obtain ⟨x, m, h1, h2, h3, h4, _⟩ := theorem_5_2_13_b h hy' hy'' hmax
  exact ⟨x, m, claim_5_2_distinct_strict h hr h1, h2, h3, h4⟩

/-! ### Theorem 5.2.13(c) -/

/-- For a strictly supermodular game a step from the greedy payoffs of `π` to an adjacent extreme
point is an exchange in `π`. -/
theorem strict_step [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (hs : StrictSupermodularOn f Set.univ) {π : Fin (Fintype.card ι) ≃ ι} {z : ι → ℝ}
    (hadj : IsAdjacent (core f) (greedy f π) z) : ∃ (j : ℕ) (hj : j + 1 < Fintype.card ι),
      z = greedy f (exchange π j hj) ∧ 0 < exchangeGain f π j hj := by
  obtain ⟨ρ, j, hj, h1, h2, h3⟩ := exchange_of_adjacent h hadj
  have h4 : π = ρ := (lemma_5_2_2 h).1 hs h1
  subst h4
  exact ⟨j, hj, h2, h3⟩

/-- Along a strictly `r`-increasing path on the core of a strictly supermodular game each step
removes one inversion of `r`, and players with the same coefficient keep their order. -/
theorem strictPath_inversions [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (hs : StrictSupermodularOn f Set.univ) {r : ι → ℝ} {x : ℕ → ι → ℝ} (m : ℕ) :
    IsStrictPath (core f) r x m → ∀ π : Fin (Fintype.card ι) ≃ ι, x 0 = greedy f π →
      ∃ ρ : Fin (Fintype.card ι) ≃ ι, x m = greedy f ρ ∧
        (invPairs r ρ).card + m = (invPairs r π).card ∧
          ∀ a b, r a = r b → (ρ.symm a < ρ.symm b ↔ π.symm a < π.symm b) := by
  induction m with
  | zero => exact fun _ π hπ => ⟨π, hπ, rfl, fun _ _ _ => Iff.rfl⟩
  | succ m ih =>
    intro hx π hπ
    obtain ⟨ρ, h1, h2, h3⟩ := ih ⟨isPath_of_le hx.1 (Nat.le_succ m), fun k hk =>
      hx.2 k (by omega)⟩ π hπ
    have hadj := hx.1.2 m (Nat.lt_succ_self m)
    have hlt := hx.2 m (Nat.lt_succ_self m)
    rw [h1] at hadj hlt
    obtain ⟨j, hj, h4, h5⟩ := strict_step h hs hadj
    rw [h4, greedy_exchange_value] at hlt
    have h6 : r (ρ ⟨j + 1, hj⟩) < r (ρ ⟨j, by omega⟩) := by
      have : 0 < exchangeGain f ρ j hj * (r (ρ ⟨j, by omega⟩) - r (ρ ⟨j + 1, hj⟩)) := by linarith
      exact sub_pos.1 ((mul_pos_iff_of_pos_left h5).1 this)
    have h7 := invPairs_exchange h6
    refine ⟨exchange ρ j hj, h4, by omega, fun a b hab => ?_⟩
    rw [← h3 a b hab]
    refine exchange_symm_lt_iff ρ hj ?_ ?_
    · rintro ⟨rfl, rfl⟩; exact h6.ne' hab
    · rintro ⟨rfl, rfl⟩; exact h6.ne hab

/-- **Theorem 5.2.13(c)**, first part (Topkis, p. 236): if `f` is strictly supermodular, then each
strictly `r`-increasing path on the core has length at most `n (n - 1) / 2`. -/
theorem theorem_5_2_13_c_le [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (hs : StrictSupermodularOn f Set.univ) {r : ι → ℝ} {x : ℕ → ι → ℝ} {m : ℕ}
    (hx : IsStrictPath (core f) r x m) : m ≤ Fintype.card ι * (Fintype.card ι - 1) / 2 := by
  obtain ⟨π, hπ⟩ := exists_greedy_eq h (hx.1.1 0 (Nat.zero_le m))
  obtain ⟨ρ, _, h1, _⟩ := strictPath_inversions h hs m hx π hπ.symm
  have := card_invPairs_le r π
  omega

/-- **Theorem 5.2.13(c)**, second part (Topkis, p. 236): let `f` be strictly supermodular, let the
components of `r` be distinct, and let `y'` minimize and `y''` maximize `r · y` over the core. Then
each strictly `r`-increasing path from `y'` to `y''` has length `n (n - 1) / 2`. -/
theorem theorem_5_2_13_c_eq [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (hs : StrictSupermodularOn f Set.univ) {r : ι → ℝ} (hr : Function.Injective r)
    {y' y'' : ι → ℝ} (hmin : ∀ y ∈ core f, ∑ i, r i * y' i ≤ ∑ i, r i * y i)
    (hmax : ∀ y ∈ core f, ∑ i, r i * y i ≤ ∑ i, r i * y'' i) {x : ℕ → ι → ℝ} {m : ℕ}
    (hx : IsStrictPath (core f) r x m) (h0 : x 0 = y') (hm : x m = y'') :
    m = Fintype.card ι * (Fintype.card ι - 1) / 2 := by
  have hy' : y' ∈ (core f).extremePoints ℝ := h0 ▸ hx.1.1 0 (Nat.zero_le m)
  have hy'' : y'' ∈ (core f).extremePoints ℝ := hm ▸ hx.1.1 m le_rfl
  obtain ⟨π, hπ, hπ'⟩ := exists_sorted_perm_of_max (r := fun i => -r i) h hy'
    ((theorem_5_2_10 h hy' _).1 ⟨hy'.1, fun y hy => by
      simp only [neg_mul, Finset.sum_neg_distrib]
      exact neg_le_neg (hmin y hy)⟩)
  obtain ⟨σ, hσ, hσ'⟩ := exists_sorted_perm_of_max h hy''
    ((theorem_5_2_10 h hy'' r).1 ⟨hy''.1, hmax⟩)
  obtain ⟨ρ, h1, h2, _⟩ := strictPath_inversions h hs m hx π (h0.trans hπ)
  have h3 : ρ = σ := (lemma_5_2_2 h).1 hs (h1.symm.trans (hm.trans hσ))
  subst h3
  have h4 : StrictAnti fun j => r (π j) := by
    have : Antitone fun j => r (π j) := fun a b hab => neg_le_neg_iff.1 (hπ' hab)
    exact this.strictAnti_of_injective (hr.comp π.injective)
  rw [invPairs_eq_empty hσ', card_invPairs_eq h4] at h2
  simpa using h2

/-! ### Theorem 5.2.13(d) -/

/-- Each two extreme points of the core of a convex game are joined by a path of length at most the
number of inversions, so of length at most `n (n - 1) / 2`. -/
theorem claim_5_2_core_connected [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (π ρ : Fin (Fintype.card ι) ≃ ι) : ∃ (x : ℕ → ι → ℝ) (m : ℕ), IsPath (core f) x m ∧
      x 0 = greedy f π ∧ x m = greedy f ρ ∧ m ≤ (invPairs ρ.symm π).card := by
  obtain ⟨x, m, h1, h2, h3, h4, _⟩ := exists_path_of_inversions h
    (r := fun i => ((ρ.symm i : ℕ) : ℝ)) (ρ := ρ) (fun a b hab => by simpa using hab) _ π rfl
  exact ⟨x, m, h1.1, h2, h3, h4⟩

/-- The distance of two greedy payoff vectors is at most the number of pairs of players that the
permutations order differently. -/
theorem pathDistance_greedy_le [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (π ρ : Fin (Fintype.card ι) ≃ ι) :
    pathDistance (core f) (greedy f π) (greedy f ρ) ≤ (invPairs ρ.symm π).card := by
  obtain ⟨x, m, h1, h2, h3, h4⟩ := claim_5_2_core_connected h π ρ
  exact ((pathDistance_attained ⟨x, m, h1, h2, h3⟩).2 ⟨x, h1, h2, h3⟩).trans h4

/-- The distance of two extreme points of the core of a convex game is at most `n (n - 1) / 2`. -/
theorem pathDistance_core_le [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {a b : ι → ℝ} (ha : a ∈ (core f).extremePoints ℝ) (hb : b ∈ (core f).extremePoints ℝ) :
    pathDistance (core f) a b ≤ Fintype.card ι * (Fintype.card ι - 1) / 2 := by
  obtain ⟨π, rfl⟩ := exists_greedy_eq h ha
  obtain ⟨ρ, rfl⟩ := exists_greedy_eq h hb
  exact (pathDistance_greedy_le h π ρ).trans (card_invPairs_le _ _)

/-- For the core of a convex game the maximum in the definition of the diameter exists, and each
distance is the length of a path. -/
theorem theorem_5_2_13_d_attained [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) :
    IsGreatest {d | ∃ a ∈ (core f).extremePoints ℝ, ∃ b ∈ (core f).extremePoints ℝ,
        d = pathDistance (core f) a b} (pathDiameter (core f)) ∧
      ∀ a ∈ (core f).extremePoints ℝ, ∀ b ∈ (core f).extremePoints ℝ,
        IsLeast {m | ∃ x, IsPath (core f) x m ∧ x 0 = a ∧ x m = b}
          (pathDistance (core f) a b) := by
  constructor
  · have hb : BddAbove {d | ∃ a ∈ (core f).extremePoints ℝ, ∃ b ∈ (core f).extremePoints ℝ,
        d = pathDistance (core f) a b} :=
      ⟨Fintype.card ι * (Fintype.card ι - 1) / 2, by
        rintro _ ⟨a, ha, b, hb, rfl⟩; exact pathDistance_core_le h ha hb⟩
    have hy := greedy_extreme h (Fintype.equivFin ι).symm
    exact ⟨Nat.sSup_mem ⟨_, _, hy, _, hy, rfl⟩ hb, fun d hd => le_csSup hb hd⟩
  · intro a ha b hb
    obtain ⟨π, rfl⟩ := exists_greedy_eq h ha
    obtain ⟨ρ, rfl⟩ := exists_greedy_eq h hb
    obtain ⟨x, m, h1, h2, h3, _⟩ := claim_5_2_core_connected h π ρ
    exact pathDistance_attained ⟨x, m, h1, h2, h3⟩

/-- **Theorem 5.2.13(d)**, first part (Topkis, p. 236): the diameter of the core of a convex game is
at most `n (n - 1) / 2`. -/
theorem theorem_5_2_13_d_le [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) :
    pathDiameter (core f) ≤ Fintype.card ι * (Fintype.card ι - 1) / 2 := by
  obtain ⟨a, ha, b, hb, he⟩ := (theorem_5_2_13_d_attained h).1.1
  rw [he]
  exact pathDistance_core_le h ha hb

/-- On the core of a strictly supermodular game each step of a path changes the number of inversions
by one. -/
theorem path_inversions_le [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (hs : StrictSupermodularOn f Set.univ) {κ : Type*} [LinearOrder κ] {k : ι → κ}
    (hk : Function.Injective k) {x : ℕ → ι → ℝ} (m : ℕ) : IsPath (core f) x m →
      ∀ π : Fin (Fintype.card ι) ≃ ι, x 0 = greedy f π → ∃ ρ : Fin (Fintype.card ι) ≃ ι,
        x m = greedy f ρ ∧ (invPairs k π).card ≤ (invPairs k ρ).card + m := by
  induction m with
  | zero => exact fun _ π hπ => ⟨π, hπ, le_rfl⟩
  | succ m ih =>
    intro hx π hπ
    obtain ⟨ρ, h1, h2⟩ := ih (isPath_of_le hx (Nat.le_succ m)) π hπ
    have hadj := hx.2 m (Nat.lt_succ_self m)
    rw [h1] at hadj
    obtain ⟨j, hj, h4, _⟩ := strict_step h hs hadj
    have h5 := invPairs_exchange_le (k := k) (π := ρ) (hj := hj) fun e => by
      have := Fin.ext_iff.1 (ρ.injective (hk e))
      simp at this
    exact ⟨_, h4, by omega⟩

/-- For a strictly supermodular `f` the distance of the extreme points generated with `π` and `ρ` is
the number of pairs of players that `π` and `ρ` order differently. -/
theorem claim_5_2_distance_strict [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (hs : StrictSupermodularOn f Set.univ) (π ρ : Fin (Fintype.card ι) ≃ ι) :
    pathDistance (core f) (greedy f π) (greedy f ρ) = (invPairs ρ.symm π).card := by
  refine le_antisymm (pathDistance_greedy_le h π ρ) ?_
  obtain ⟨x, h1, h2, h3⟩ := ((theorem_5_2_13_d_attained h).2 _ (greedy_extreme h π) _
    (greedy_extreme h ρ)).1
  obtain ⟨σ, h4, h5⟩ := path_inversions_le h hs ρ.symm.injective _ h1 π h2
  have h6 : σ = ρ := (lemma_5_2_2 h).1 hs (h4.symm.trans h3)
  subst h6
  have h7 : invPairs σ.symm σ = ∅ := invPairs_eq_empty fun a b hab => by simpa using hab
  rwa [h7, Finset.card_empty, zero_add] at h5

/-- The distance between the extreme points for a permutation and for the reversed permutation, for
strictly supermodular `f` (Topkis, p. 238). -/
theorem claim_5_2_distance_reversed [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (hs : StrictSupermodularOn f Set.univ) {π' π'' : Fin (Fintype.card ι) ≃ ι}
    (hπ : ∀ j, π'' j = π' (Fin.rev j)) : pathDistance (core f) (greedy f π') (greedy f π'') =
      Fintype.card ι * (Fintype.card ι - 1) / 2 := by
  rw [claim_5_2_distance_strict h hs]
  refine card_invPairs_eq fun a b hab => ?_
  have h1 : ∀ j, π''.symm (π' j) = Fin.rev j := fun j => by
    rw [Equiv.symm_apply_eq, hπ, Fin.rev_rev]
  simp only [h1]
  exact Fin.rev_lt_rev.2 hab

/-- **Theorem 5.2.13(d)**, second part (Topkis, p. 236): if `f` is strictly supermodular, then the
diameter of the core equals `n (n - 1) / 2`. -/
theorem theorem_5_2_13_d_eq [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (hs : StrictSupermodularOn f Set.univ) :
    pathDiameter (core f) = Fintype.card ι * (Fintype.card ι - 1) / 2 := by
  refine le_antisymm (theorem_5_2_13_d_le h) ?_
  let π := (Fintype.equivFin ι).symm
  rw [← claim_5_2_distance_reversed h hs (π' := π) (π'' := Fin.revPerm.trans π) fun j => rfl]
  exact (theorem_5_2_13_d_attained h).1.2
    ⟨_, greedy_extreme h _, _, greedy_extreme h _, rfl⟩

/-- An instance of Theorem 5.2.13(d): for each number `n` of players the core of the game `|S|²` has
diameter `n (n - 1) / 2`, so the bound cannot be improved. -/
theorem theorem_5_2_13_d_instance (n : ℕ) :
    pathDiameter (core (squareGame (ι := Fin n))) = n * (n - 1) / 2 := by
  have := theorem_5_2_13_d_eq (squareGame_isConvexGame (ι := Fin n)).1 squareGame_isConvexGame.2
  rwa [Fintype.card_fin] at this

/-! ### Strictly increasing paths need not exist -/

/-- **Topkis, p. 235**: a strictly `r`-increasing path from a given extreme point to a given extreme
point that maximizes `r · y` need not exist. For each strictly supermodular convex game and each `r`
with two equal components there are an extreme point `y'` that minimizes `r · y` and an extreme
point `y''` that maximizes it without such a path; and `y'` is not a maximizer when `r` is not
constant. -/
theorem claim_5_2_no_strict_path [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (hs : StrictSupermodularOn f Set.univ) {r : ι → ℝ} {a b : ι} (hab : a ≠ b)
    (hr : r a = r b) : ∃ y' ∈ (core f).extremePoints ℝ, ∃ y'' ∈ (core f).extremePoints ℝ,
      (∀ y ∈ core f, ∑ i, r i * y' i ≤ ∑ i, r i * y i) ∧
        y'' ∈ argmaxOn (fun y => ∑ i, r i * y i) (core f) ∧
          (¬ ∃ x m, IsStrictPath (core f) r x m ∧ x 0 = y' ∧ x m = y'') ∧
            ((∃ c, r c ≠ r a) → y' ∉ argmaxOn (fun y => ∑ i, r i * y i) (core f)) := by
  obtain ⟨π, hπ⟩ := exists_perm_monotone fun i => toLex (-r i, if i = a then 1 else 0)
  obtain ⟨σ, hσ⟩ := exists_perm_monotone fun i => toLex (r i, if i = a then 0 else 1)
  have hπr : Monotone fun j => -r (π j) := fun i j hij => by
    rcases Prod.Lex.toLex_le_toLex.1 (hπ hij) with h1 | h1
    · exact h1.le
    · exact h1.1.le
  have hσr : Monotone fun j => r (σ j) := fun i j hij => by
    rcases Prod.Lex.toLex_le_toLex.1 (hσ hij) with h1 | h1
    · exact h1.le
    · exact h1.1.le
  have hπab : π.symm b < π.symm a := by
    by_contra hle
    have := hπ (not_lt.1 hle)
    simp only [Equiv.apply_symm_apply] at this
    rcases Prod.Lex.toLex_le_toLex.1 this with h1 | h1
    · simp [hr] at h1
    · have := h1.2
      simp [hab.symm] at this
  have hσab : σ.symm a < σ.symm b := by
    by_contra hle
    have := hσ (not_lt.1 hle)
    simp only [Equiv.apply_symm_apply] at this
    rcases Prod.Lex.toLex_le_toLex.1 this with h1 | h1
    · simp [hr] at h1
    · have := h1.2
      simp [hab.symm] at this
  have hneg := (claim_5_2_linear_max h fun i => -r i).1 π hπr
  refine ⟨_, greedy_extreme h π, _, greedy_extreme h σ, fun y hy => ?_,
    (claim_5_2_linear_max h r).1 σ hσr, ?_, ?_⟩
  · have := hneg.2 y hy
    simp only [neg_mul, Finset.sum_neg_distrib] at this
    exact neg_le_neg_iff.1 this
  · rintro ⟨x, m, hx, h0, hm⟩
    obtain ⟨ρ, h1, _, h3⟩ := strictPath_inversions h hs m hx π h0
    have h4 : ρ = σ := (lemma_5_2_2 h).1 hs (h1.symm.trans hm)
    subst h4
    exact absurd ((h3 a b hr).1 hσab) (not_lt.2 hπab.le)
  · rintro ⟨c, hc⟩ hmax
    refine hc ?_
    rcases (theorem_5_2_9_e h hs (greedy_extreme h π)).total c a with h1 | h1
    · exact le_antisymm (le_of_max_of_tightLE hmax h1)
        (neg_le_neg_iff.1 (le_of_max_of_tightLE (r := fun i => -r i) hneg h1))
    · exact le_antisymm (neg_le_neg_iff.1 (le_of_max_of_tightLE (r := fun i => -r i) hneg h1))
        (le_of_max_of_tightLE hmax h1)

/-- **Topkis, p. 235**, an instance with three players: for the game `|S|²` and `r = (0, 0, 1)` some
extreme point that is not a maximizer of `r · y` and some maximizer are not joined by a strictly
`r`-increasing path. -/
theorem claim_5_2_no_strict_path_instance :
    ∃ y' ∈ (core (squareGame (ι := Fin 3))).extremePoints ℝ,
      ∃ y'' ∈ (core (squareGame (ι := Fin 3))).extremePoints ℝ,
        y'' ∈ argmaxOn (fun y => ∑ i, ![0, 0, 1] i * y i) (core squareGame) ∧
          y' ∉ argmaxOn (fun y => ∑ i, ![0, 0, 1] i * y i) (core squareGame) ∧
            ¬ ∃ x m, IsStrictPath (core squareGame) ![0, 0, 1] x m ∧ x 0 = y' ∧ x m = y'' := by
  obtain ⟨y', h1, y'', h2, _, h3, h4, h5⟩ := claim_5_2_no_strict_path
    (squareGame_isConvexGame (ι := Fin 3)).1 squareGame_isConvexGame.2
    (r := ![0, 0, 1]) (a := 0) (b := 1) (by decide) rfl
  exact ⟨y', h1, y'', h2, h3, h5 ⟨2, by simp⟩, h4⟩

end Topkis.ConvexGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Shapley values of simple games

Tools for the examples of Topkis, *Supermodularity and Complementarity*, Section 5.3
(pp. 238-244): the Shapley value is linear in the characteristic function
(`shapley_sum_games`, `shapley_neg_game`), and its values for the additive game
(`shapley_additive`), for the game in which a coalition earns when it contains a given coalition
(`shapley_unanimity`), and for the game in which a coalition earns when it meets a given coalition
(`shapley_meeting`).
-/

namespace Topkis.ConvexGames

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Shapley value of a sum of games is the sum of the Shapley values. -/
theorem shapley_sum_games {κ : Type*} (K : Finset κ) (F : κ → Finset ι → ℝ) (i : ι) :
    shapley (fun S => ∑ k ∈ K, F k S) i = ∑ k ∈ K, shapley (F k) i := by
  simp only [shapley_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]

/-- The Shapley value of a sum of two games. -/
theorem shapley_add_games (f g : Finset ι → ℝ) (i : ι) :
    shapley (fun S => f S + g S) i = shapley f i + shapley g i := by
  simp only [shapley_eq]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun S _ => by ring

/-- The Shapley value of the game with the opposite sign. -/
theorem shapley_neg_game (f : Finset ι → ℝ) (i : ι) :
    shapley (fun S => -f S) i = -shapley f i := by
  simp only [shapley_eq]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun S _ => by ring

/-- In an additive game the Shapley value gives each player its own contribution. -/
theorem shapley_additive (r : ι → ℝ) (i : ι) : shapley (fun S => ∑ k ∈ S, r k) i = r i := by
  rw [shapley_eq, ← one_mul (r i), ← (claim_5_1_shapley_weights i).2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.sum_insert (mem_powerset_erase.1 hS), add_sub_cancel_right]

/-- When a coalition earns `c` if it contains `R`, the Shapley value divides `c` equally among the
members of `R`. -/
theorem shapley_unanimity {R : Finset ι} (hR : R.Nonempty) (c : ℝ) (i : ι) :
    shapley (fun S => c * unanimityGame R S) i = if i ∈ R then c / R.card else 0 :=
  shapleyRule_unanimity (𝒢 := {f : Finset ι → ℝ | f ∅ = 0}) (shapley_isShapleyRule fun _ h => h)
    (by simp [unanimityGame, hR.ne_empty]) i

/-- When a coalition earns `c` if it contains a member of `U`, the Shapley value divides `c`
equally among the members of `U`: the others contribute nothing, and the members of `U` are
symmetric. -/
theorem shapley_meeting (U : Finset ι) (c : ℝ) (i : ι) :
    shapley (fun S => if (S ∩ U).Nonempty then c else 0) i =
      if i ∈ U then c / U.card else 0 := by
  set f : Finset ι → ℝ := fun S => if (S ∩ U).Nonempty then c else 0 with hf
  have h0 : f ∅ = 0 := by simp [hf]
  have hrule := shapley_isShapleyRule (𝒢 := {f : Finset ι → ℝ | f ∅ = 0}) fun _ h => h
  have hnull : ∀ j ∉ U, shapley f j = 0 := fun j hj => by
    refine hrule.null f h0 j fun S _ => ?_
    simp only [hf, Finset.insert_inter_of_notMem hj]
  by_cases hi : i ∈ U
  · have hsym : ∀ j ∈ U, shapley f j = shapley f i := by
      intro j hj
      have h1 := hrule.symmetry f h0 (Equiv.swap i j) i
      rw [Equiv.swap_apply_left] at h1
      rw [← h1]
      congr 1
      funext S
      simp only [hf]
      refine if_congr ?_ rfl rfl
      have hmem : ∀ x, Equiv.swap i j x ∈ U ↔ x ∈ U := by
        intro x
        by_cases h2 : x = i
        · simp [h2, hi, hj]
        · by_cases h3 : x = j
          · simp [h3, hi, hj]
          · rw [Equiv.swap_apply_of_ne_of_ne h2 h3]
      constructor
      · rintro ⟨x, hx⟩
        rw [Finset.mem_inter, Finset.mem_map_equiv, Equiv.symm_swap] at hx
        exact ⟨_, Finset.mem_inter.2 ⟨hx.1, (hmem x).2 hx.2⟩⟩
      · rintro ⟨x, hx⟩
        rw [Finset.mem_inter] at hx
        refine ⟨Equiv.swap i j x, Finset.mem_inter.2 ⟨?_, (hmem x).2 hx.2⟩⟩
        rw [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_self]
        exact hx.1
    have hsum := hrule.efficiency f h0
    rw [← Finset.sum_subset (Finset.subset_univ U) (fun j _ hj => hnull j hj),
      Finset.sum_congr rfl hsym, Finset.sum_const, nsmul_eq_mul] at hsum
    have h2 : f Finset.univ = c := by
      simp only [hf, Finset.univ_inter]
      exact ite_eq_left ⟨i, hi⟩
    rw [h2] at hsum
    rw [ite_eq_left hi, eq_div_iff (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hi)), mul_comm,
      hsum]
  · rw [ite_eq_right hi, hnull i hi]

end Topkis.ConvexGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Example: the cost game of a monopoly firm

Topkis, *Supermodularity and Complementarity*, Section 5.3.1 (pp. 238-239). A firm produces the
products `κ` for the consumers `ι` at the cost `c`; consumer `i` consumes the nonnegative vector
`x i`. The game is `f S = -c (∑ i ∈ S, x i)` (`monopolyGame`).

* `claim_5_3_revenues_core`: revenues `r` add up to the total cost, and no competing firm can serve
  a set of consumers at less than their revenue, exactly when `-r` is in the core.
* `theorem_5_3_1_a`: with weak cost complementarity and consumers of different products the game is
  convex. `theorem_5_3_1_a_disjoint_needed`: without different products it need not be.
* `theorem_5_3_1_b`: with cost complementarity the game is convex.
* `claim_5_3_greedy_prices`, `claim_5_3_supportable`: the construction behind Lemma 2.6.3. When
  consumer `j` buys the amount `x j` of product `j` only, every greedy payoff vector, divided by the
  amounts, is a vector of prices that supports the cost function at `x`.

The book leaves `c 0 = 0` implicit; without it `f ∅ = 0` fails and `f` is not a game. The
supermodularity of `f` does not need it (`monopolyGame_supermodular`).
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

variable {ι κ : Type*}

/-! ### The game and the revenues -/

/-- The **game of the monopoly firm** (Topkis, p. 239): `f S = -c (∑ i ∈ S, x i)`. -/
def monopolyGame (c : (κ → ℝ) → ℝ) (x : ι → κ → ℝ) (S : Finset ι) : ℝ :=
  -c (∑ i ∈ S, x i)

/-- The revenues that the firm wants (Topkis, p. 239): they cover the cost of the total production,
and no set of consumers pays more than the cost of its own consumption. -/
structure IsStableRevenue [Fintype ι] (c : (κ → ℝ) → ℝ) (x : ι → κ → ℝ) (r : ι → ℝ) : Prop where
  total : ∑ i, r i = c (∑ i, x i)
  stable : ∀ S : Finset ι, ∑ i ∈ S, r i ≤ c (∑ i ∈ S, x i)

/-- **Topkis, p. 239**: the firm wants `-r` to be in the core of the game. -/
theorem claim_5_3_revenues_core [Fintype ι] (c : (κ → ℝ) → ℝ) (x : ι → κ → ℝ) (r : ι → ℝ) :
    IsStableRevenue c x r ↔ (fun i => -r i) ∈ core (monopolyGame c x) := by
  rw [mem_core]
  simp only [monopolyGame, Finset.sum_neg_distrib, neg_inj, neg_le_neg_iff]
  exact ⟨fun h => ⟨h.total, h.stable⟩, fun h => ⟨h.1, h.2⟩⟩

/-! ### Theorem 5.3.1 -/

/-- The consumption of the consumers in `S` in terms of `S ∩ T` and `S \ T`. -/
theorem consumption_split [DecidableEq ι] (x : ι → κ → ℝ) (S T : Finset ι) :
    ∑ i ∈ S, x i = ∑ i ∈ S ∩ T, x i + ∑ i ∈ S \ T, x i :=
  (Finset.sum_inter_add_sum_sdiff S T x).symm

/-- The consumption of the consumers in `S ∪ T` in three parts. -/
theorem consumption_union [DecidableEq ι] (x : ι → κ → ℝ) (S T : Finset ι) :
    ∑ i ∈ S ∪ T, x i = ∑ i ∈ S ∩ T, x i + ∑ i ∈ S \ T, x i + ∑ i ∈ T \ S, x i := by
  rw [← consumption_split, Finset.union_comm, ← Finset.sum_sdiff Finset.subset_union_right,
    Finset.union_sdiff_right, add_comm]

/-- Disjoint sets of consumers use different products when any two consumers do. -/
theorem consumption_disjoint {x : ι → κ → ℝ}
    (hd : ∀ i j, i ≠ j → x i ⊓ x j = 0) {S T : Finset ι} (hST : Disjoint S T) (k : κ)
    (h : 0 < (∑ i ∈ S, x i) k) : (∑ i ∈ T, x i) k = 0 := by
  rw [Finset.sum_apply] at h ⊢
  obtain ⟨i, hi, hik⟩ := Finset.exists_lt_of_sum_lt
    (show ∑ i ∈ S, (0 : ℝ) < ∑ i ∈ S, x i k by simpa using h)
  refine Finset.sum_eq_zero fun j hj => ?_
  have h1 : x i k ⊓ x j k = 0 :=
    congrFun (hd i j fun h2 => Finset.disjoint_left.1 hST hi (h2 ▸ hj)) k
  rcases le_total (x i k) (x j k) with h2 | h2
  · rw [inf_eq_left.2 h2] at h1; linarith
  · rwa [inf_eq_right.2 h2] at h1

/-- The identities in the proof of **Theorem 5.3.1** (Topkis, p. 239): when any two consumers use
different products, the consumptions of `S ∪ T` and `S ∩ T` are the componentwise maximum and
minimum of those of `S` and `T`. -/
theorem claim_5_3_consumption_lattice [DecidableEq ι] {x : ι → κ → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hd : ∀ i j, i ≠ j → x i ⊓ x j = 0) (S T : Finset ι) :
    (∑ i ∈ S, x i) ⊔ ∑ i ∈ T, x i = ∑ i ∈ S ∪ T, x i ∧
      (∑ i ∈ S, x i) ⊓ ∑ i ∈ T, x i = ∑ i ∈ S ∩ T, x i := by
  have h := claim_2_6_disjoint_support (y := ∑ i ∈ S \ T, x i) (z := ∑ i ∈ T \ S, x i)
    (Finset.sum_nonneg fun i _ => hx i) (Finset.sum_nonneg fun i _ => hx i)
    (consumption_disjoint hd disjoint_sdiff_sdiff)
  rw [consumption_union, consumption_split x S T, consumption_split x T S,
    Finset.inter_comm T S, ← add_sup, ← add_inf, h.1, h.2, add_zero, add_assoc]
  exact ⟨rfl, rfl⟩

/-- The function `f` of the monopoly firm is supermodular when inequality (2.6.1) holds for the
consumptions of disjoint sets of consumers. -/
theorem monopolyGame_supermodular [DecidableEq ι] {c : (κ → ℝ) → ℝ} {x : ι → κ → ℝ}
    (h : ∀ S T : Finset ι, c (∑ i ∈ S ∩ T, x i + ∑ i ∈ S \ T, x i + ∑ i ∈ T \ S, x i) -
      c (∑ i ∈ S ∩ T, x i + ∑ i ∈ T \ S, x i) ≤
        c (∑ i ∈ S ∩ T, x i + ∑ i ∈ S \ T, x i) - c (∑ i ∈ S ∩ T, x i)) :
    SupermodularOn (monopolyGame c x) Set.univ := by
  intro S _ T _
  change -c (∑ i ∈ S, x i) + -c (∑ i ∈ T, x i) ≤
    -c (∑ i ∈ S ∪ T, x i) + -c (∑ i ∈ S ∩ T, x i)
  have h1 := h S T
  have h2 := consumption_split x T S
  rw [Finset.inter_comm T S] at h2
  rw [← consumption_union, ← consumption_split, ← h2] at h1
  linarith

/-- **Theorem 5.3.1(a)** (Topkis, p. 239, from Panzar and Willig): if any two consumers use
different products and the cost function exhibits weak cost complementarity, then the game is
convex. -/
theorem theorem_5_3_1_a [DecidableEq ι] {c : (κ → ℝ) → ℝ} {x : ι → κ → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hd : ∀ i j, i ≠ j → x i ⊓ x j = 0) (h : WeakCostComplementarity c) (h0 : c 0 = 0) :
    IsConvexGame (monopolyGame c x) where
  empty := by simp [monopolyGame, h0]
  supermodular := monopolyGame_supermodular fun _ _ =>
    h _ _ _ (Finset.sum_nonneg fun i _ => hx i) (Finset.sum_nonneg fun i _ => hx i)
      (Finset.sum_nonneg fun i _ => hx i) (consumption_disjoint hd disjoint_sdiff_sdiff)

/-- **Theorem 5.3.1(b)** (Topkis, p. 239): if the cost function exhibits cost complementarity, then
the game is convex. -/
theorem theorem_5_3_1_b [DecidableEq ι] {c : (κ → ℝ) → ℝ} {x : ι → κ → ℝ} (hx : ∀ i, 0 ≤ x i)
    (h : CostComplementarity c) (h0 : c 0 = 0) : IsConvexGame (monopolyGame c x) where
  empty := by simp [monopolyGame, h0]
  supermodular := monopolyGame_supermodular fun _ _ =>
    h _ _ _ (Finset.sum_nonneg fun i _ => hx i) (Finset.sum_nonneg fun i _ => hx i)
      (Finset.sum_nonneg fun i _ => hx i)

/-- Consequence of Theorems 5.3.1 and 5.2.1: when the game is convex, charging each consumer the
additional cost of its consumption, in any order of the consumers, gives revenues that the firm
wants; so does the average of these charges over all orders. -/
theorem claim_5_3_stable_revenues [Fintype ι] [DecidableEq ι] {c : (κ → ℝ) → ℝ}
    {x : ι → κ → ℝ} (h : IsConvexGame (monopolyGame c x)) :
    (∀ π : Fin (Fintype.card ι) ≃ ι, IsStableRevenue c x fun i =>
      c (∑ k ∈ ahead π (π.symm i + 1), x k) - c (∑ k ∈ ahead π (π.symm i), x k)) ∧
      IsStableRevenue c x fun i => -shapley (monopolyGame c x) i := by
  refine ⟨fun π => (claim_5_3_revenues_core c x _).2 ?_,
    (claim_5_3_revenues_core c x _).2 (by simpa using theorem_5_2_1_c h)⟩
  convert theorem_5_2_1_a h π using 1
  funext i
  simp only [greedy, monopolyGame]
  ring

/-! ### Instances -/

/-- The cost function `x₀² + x₁²` exhibits weak cost complementarity, but not cost
complementarity. -/
theorem squareCost_weak : WeakCostComplementarity (fun x : Fin 2 → ℝ => x 0 ^ 2 + x 1 ^ 2) ∧
    ¬ CostComplementarity fun x : Fin 2 → ℝ => x 0 ^ 2 + x 1 ^ 2 := by
  constructor
  · intro x y z _ hy _ h
    have key : ∀ k, y k * z k = 0 := fun k => by
      rcases (Pi.le_def.1 hy k).eq_or_lt with h1 | h1
      · have h2 : y k = 0 := h1.symm
        rw [h2, zero_mul]
      · rw [h k h1, mul_zero]
    simp only [Pi.add_apply]
    nlinarith [key 0, key 1]
  · intro h
    have := h 0 1 1 le_rfl zero_le_one zero_le_one
    norm_num at this

/-- An instance of Theorem 5.3.1(a) for which part (b) does not apply: two consumers of one unit of
different products, and the cost `x₀² + x₁²`. -/
theorem theorem_5_3_1_a_instance : IsConvexGame (monopolyGame
    (fun x : Fin 2 → ℝ => x 0 ^ 2 + x 1 ^ 2) fun i : Fin 2 => Pi.single i 1) := by
  refine theorem_5_3_1_a (fun i => Pi.single_nonneg.2 zero_le_one) (fun i j hij => ?_)
    squareCost_weak.1 (by simp)
  funext k
  by_cases h1 : k = i
  · subst h1; simp [hij]
  · simp [h1, Pi.single_apply]
    split_ifs <;> simp

/-- In Theorem 5.3.1(a) it is needed that the consumers use different products: with the cost
`x₀² + x₁²` and two consumers of the same product the game is not convex. -/
theorem theorem_5_3_1_a_disjoint_needed : ∃ (c : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → Fin 2 → ℝ),
    WeakCostComplementarity c ∧ c 0 = 0 ∧ (∀ i, 0 ≤ x i) ∧ ¬ IsConvexGame (monopolyGame c x) := by
  refine ⟨_, fun _ => Pi.single 0 1, squareCost_weak.1, by simp,
    fun i => Pi.single_nonneg.2 zero_le_one, fun h => ?_⟩
  have h1 := (claim_5_1_convex_superadditive h).superadditive {0} {1} (by decide)
  have h2 : (({0} : Finset (Fin 2)) ∪ {1}) = Finset.univ := by decide
  rw [h2] at h1
  simp [monopolyGame] at h1
  norm_num at h1

/-- An instance of Theorem 5.3.1(b) with consumers of the same products: the cost is
`min (x₀ + x₁) 1`, and each of three consumers uses half a unit of both products. -/
theorem theorem_5_3_1_b_instance : IsConvexGame (monopolyGame
    (fun x : Fin 2 → ℝ => min (x 0 + x 1) 1) fun _ : Fin 3 => fun _ => 1 / 2) :=
  theorem_5_3_1_b (fun _ _ => by norm_num) lemma_2_6_3_instance.1 (by simp)

/-! ### The greedy algorithm and supportable cost functions -/

/-- With cost complementarity and continuity, the additional cost per unit of a further product at
the vector `w` is at most the one at a smaller vector `v` and for a smaller amount. -/
theorem additional_cost_ratio_le [DecidableEq κ] {c : (κ → ℝ) → ℝ} (h : CostComplementarity c)
    (hc : ContinuousOn c {x | 0 ≤ x}) {v w : κ → ℝ} (hv : 0 ≤ v) (hvw : v ≤ w) {k : κ}
    (hvk : v k = 0) (hwk : w k = 0) {t a : ℝ} (ht : 0 ≤ t) (hta : t ≤ a) :
    (c (Function.update w k a) - c w) / a * t ≤ c (Function.update v k t) - c v := by
  have ev : Function.update v k 0 = v := by rw [← hvk, Function.update_eq_self]
  rcases (ht.trans hta).eq_or_lt with ha | ha
  · have ht0 : t = 0 := le_antisymm (hta.trans ha.ge) ht
    rw [ht0, ev, mul_zero, sub_self]
  have h1 := h v (Pi.single k a) (w - v) hv (Pi.single_nonneg.2 ha.le) (sub_nonneg.2 hvw)
  have e1 : v + Pi.single k a + (w - v) = Function.update w k a := by
    funext l
    by_cases hl : l = k
    · subst hl; simp [hvk, hwk]
    · simp [hl]
  have e2 : v + Pi.single k a = Function.update v k a := by
    funext l
    by_cases hl : l = k
    · subst hl; simp [hvk]
    · simp [hl]
  rw [e1, e2, add_sub_cancel] at h1
  have h2 := (claim_2_6_costComplementarity_concave h hc hv k).2 (Set.mem_Ici.2 ha.le)
    (Set.mem_Ici.2 (le_refl (0 : ℝ))) (show 0 ≤ t / a from div_nonneg ht ha.le)
    (show 0 ≤ 1 - t / a from sub_nonneg.2 ((div_le_one ha).2 hta)) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ _ ha.ne', ev] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ t / a from div_nonneg ht ha.le)
  have e : (c (Function.update w k a) - c w) / a * t =
      t / a * (c (Function.update w k a) - c w) := by ring
  rw [e]
  linarith

/-- The consumption of a set of consumers when consumer `k` buys `x k` of product `k` only. -/
theorem sum_single_eq_piecewise [DecidableEq κ] (x : κ → ℝ) (S : Finset κ) :
    ∑ k ∈ S, (Pi.single k (x k) : κ → ℝ) = S.piecewise x 0 := by
  funext l
  rw [Finset.sum_apply]
  by_cases hl : l ∈ S
  · rw [Finset.piecewise_eq_of_mem _ _ _ hl, Finset.sum_eq_single_of_mem l hl
      fun k _ hk => Pi.single_eq_of_ne hk.symm _, Pi.single_eq_same]
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hl]
    exact Finset.sum_eq_zero fun k hk => Pi.single_eq_of_ne (fun h => hl (by rwa [h])) _

/-- **Topkis, p. 239**: the construction of Sharkey and Telser with the greedy algorithm. Let
consumer `k` buy the amount `x k` of product `k` only. With cost complementarity, continuity and
`c 0 = 0`, every greedy payoff vector of the game gives, after a change of sign and division by the
amounts, prices at which the profit is zero at `x` and not positive at any smaller production
vector. -/
theorem claim_5_3_greedy_prices [Fintype κ] [DecidableEq κ] {c : (κ → ℝ) → ℝ}
    (h : CostComplementarity c) (hc : ContinuousOn c {x | 0 ≤ x}) (h0 : c 0 = 0) {x : κ → ℝ}
    (π : Fin (Fintype.card κ) ≃ κ) {p : κ → ℝ}
    (hp : ∀ k, p k = -greedy (monopolyGame c fun k => Pi.single k (x k)) π k / x k) :
    ∑ k, p k * x k = c x ∧ ∀ y : κ → ℝ, 0 ≤ y → y ≤ x → ∑ k, p k * y k ≤ c y := by
  set f := monopolyGame c fun k => Pi.single k (x k) with hf
  have hfS : ∀ S, f S = -c (S.piecewise x 0) := fun S => by
    rw [hf, monopolyGame, sum_single_eq_piecewise]
  have hg : ∀ k, -greedy f π k = c (Function.update ((ahead π (π.symm k)).piecewise x 0) k (x k)) -
      c ((ahead π (π.symm k)).piecewise x 0) := fun k => by
    rw [greedy_eq_marginal, hfS, hfS, Finset.piecewise_insert]
    ring
  constructor
  · have h1 : ∀ k, p k * x k = -greedy f π k := fun k => by
      rw [hp]
      by_cases hk : x k = 0
      · have h2 : ((ahead π (π.symm k)).piecewise x 0) k = 0 := by
          simp [Finset.piecewise, hk]
        rw [hg, hk, mul_zero]
        nth_rewrite 2 [← h2]
        rw [Function.update_eq_self, sub_self]
      · rw [div_mul_cancel₀ _ hk]
    simp only [h1, Finset.sum_neg_distrib, greedy_sum_univ, hfS]
    simp [h0]
  · intro y hy hyx
    have key : ∀ j ≤ Fintype.card κ,
        ∑ k ∈ ahead π j, p k * y k ≤ c ((ahead π j).piecewise y 0) := by
      intro j hj
      induction j with
      | zero =>
        rw [ahead_zero, Finset.piecewise_empty, h0, Finset.sum_empty]
      | succ j ih =>
        have h1 := ahead_succ π ⟨j, hj⟩
        have h2 := notMem_ahead π ⟨j, hj⟩
        simp only at h1 h2
        have h3 := ih (by omega)
        have h4 := additional_cost_ratio_le h hc (k := π ⟨j, hj⟩)
          (v := (ahead π j).piecewise y 0) (w := (ahead π j).piecewise x 0)
          (fun l => by
            by_cases hl : l ∈ ahead π j
            · simpa [hl] using hy l
            · simp [hl])
          (fun l => by
            by_cases hl : l ∈ ahead π j
            · simpa [hl] using hyx l
            · simp [hl])
          (by simp [h2]) (by simp [h2]) (hy (π ⟨j, hj⟩)) (hyx (π ⟨j, hj⟩))
        have h5 := hg (π ⟨j, hj⟩)
        rw [Equiv.symm_apply_apply] at h5
        simp only at h5
        rw [h1, Finset.sum_insert h2, Finset.piecewise_insert, hp, h5]
        linarith
    have := key _ le_rfl
    rw [ahead_card] at this
    simpa using this

/-- **Topkis, p. 239** (see Lemma 2.6.3): cost complementarity implies that the cost function is
supportable, by the greedy algorithm. Lemma 2.6.3 itself also covers `c 0 > 0`. -/
theorem claim_5_3_supportable [Fintype κ] {c : (κ → ℝ) → ℝ} (h : CostComplementarity c)
    (hc : ContinuousOn c {x | 0 ≤ x}) (h0 : c 0 = 0) : Supportable c := by
  classical
  exact fun x _ _ => ⟨_, claim_5_3_greedy_prices h hc h0 (Fintype.equivFin κ).symm
    fun _ => rfl⟩

end Topkis.ConvexGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Example: monotonic surplus sharing

Topkis, *Supermodularity and Complementarity*, Section 5.3.2 (pp. 240-241). Agent `i` receives
`r i` when the agents act independently, and all agents together receive `q` when they cooperate.
The game is `f S = ∑ i ∈ S, r i` for `S ≠ N` and `f N = q` (`surplusGame`).

* `claim_5_3_surplus_convex_iff`: with two or more agents, the game is supermodular exactly when
  `∑ i, r i ≤ q`. With one agent it is always supermodular, so the printed equivalence fails there
  (`claim_5_3_surplus_convex_iff_printed_false`).
* `claim_5_3_surplus_core`: the solutions of the surplus sharing problem are the core.
* `claim_5_3_surplus_greedy`, `claim_5_3_surplus_permutations`, `claim_5_3_surplus_extremePoints`,
  `claim_5_3_surplus_shapley`: the greedy payoffs, the `n` extreme points and the Shapley value.
* `claim_5_3_surplus_complementary`, `claim_5_3_surplus_extreme_monotone`,
  `claim_5_3_surplus_shapley_monotone`, `claim_5_3_surplus_shares`: solutions that increase with a
  parameter.

The results that need only `∑ i, r i ≤ q` are stated with this hypothesis; the book assumes `<`.
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The problem and the game -/

omit [DecidableEq ι] in
/-- A solution of the **surplus sharing problem** (Topkis, p. 240): the return `q` is distributed,
and each agent receives at least what it receives on its own. -/
structure IsSurplusSolution (r : ι → ℝ) (q : ℝ) (y : ι → ℝ) : Prop where
  feasible : ∑ i, y i = q
  individual : ∀ i, r i ≤ y i

/-- The **surplus sharing game** (Topkis, p. 240). -/
def surplusGame (r : ι → ℝ) (q : ℝ) (S : Finset ι) : ℝ :=
  if S = Finset.univ then q else ∑ i ∈ S, r i

/-- The game is the sum of an additive game and of the surplus, which only all agents earn. -/
theorem surplusGame_eq (r : ι → ℝ) (q : ℝ) (S : Finset ι) : surplusGame r q S =
    ∑ i ∈ S, r i + (q - ∑ i, r i) * unanimityGame Finset.univ S := by
  rw [surplusGame, unanimityGame]
  by_cases h : S = Finset.univ
  · subst h; simp
  · have h1 : ¬ Finset.univ ⊆ S := fun h2 => h (Finset.univ_subset_iff.1 h2)
    simp [h, h1]

/-- **Topkis, p. 240**: the surplus sharing game is a convex game when the surplus is not
negative. -/
theorem claim_5_3_surplus_convex [Nonempty ι] {r : ι → ℝ} {q : ℝ} (h : ∑ i, r i ≤ q) :
    IsConvexGame (surplusGame r q) := by
  have h1 := unanimityGame_isConvexGame (R := (Finset.univ : Finset ι)) Finset.univ_nonempty
    (sub_nonneg.2 h)
  refine ⟨by rw [surplusGame_eq]; simpa using h1.empty, fun S _ T _ => ?_⟩
  change surplusGame r q S + surplusGame r q T ≤
    surplusGame r q (S ∪ T) + surplusGame r q (S ∩ T)
  have h2 := convexGame_union_inter h1 S T
  have h3 := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := r)
  simp only [surplusGame_eq]
  linarith

/-- **Topkis, p. 240**: with two or more agents, the function of the surplus sharing game is
supermodular if and only if `∑ i, r i ≤ q`. -/
theorem claim_5_3_surplus_convex_iff [Nontrivial ι] (r : ι → ℝ) (q : ℝ) :
    SupermodularOn (surplusGame r q) Set.univ ↔ ∑ i, r i ≤ q := by
  refine ⟨fun h => ?_, fun h => (claim_5_3_surplus_convex h).supermodular⟩
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have h1 := h (Set.mem_univ ({i} : Finset ι)) (Set.mem_univ (Finset.univ.erase i))
  change surplusGame r q {i} + surplusGame r q (Finset.univ.erase i) ≤
    surplusGame r q ({i} ∪ Finset.univ.erase i) + surplusGame r q ({i} ∩ Finset.univ.erase i) at h1
  have e1 : ({i} : Finset ι) ∪ Finset.univ.erase i = Finset.univ := by
    ext k; by_cases hk : k = i <;> simp [hk]
  have e2 : ({i} : Finset ι) ∩ Finset.univ.erase i = ∅ := by
    ext k; by_cases hk : k = i <;> simp [hk]
  have n1 : ({i} : Finset ι) ≠ Finset.univ := fun h2 =>
    hij (Finset.mem_singleton.1 (h2 ▸ Finset.mem_univ j)).symm
  have n2 : Finset.univ.erase i ≠ Finset.univ := fun h2 =>
    Finset.notMem_erase i _ (h2 ▸ Finset.mem_univ i)
  have n3 : (∅ : Finset ι) ≠ Finset.univ := fun h2 =>
    Finset.notMem_empty i (h2 ▸ Finset.mem_univ i)
  rw [e1, e2] at h1
  simp only [surplusGame, n1, n2, n3, ↓reduceIte, Finset.sum_singleton, Finset.sum_empty,
    add_zero] at h1
  rwa [Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1

/-- With one agent the function of the surplus sharing game is always supermodular. -/
theorem claim_5_3_surplus_one_agent [Subsingleton ι] (r : ι → ℝ) (q : ℝ) :
    SupermodularOn (surplusGame r q) Set.univ := by
  rw [supermodularOn_finset_iff_pair]
  exact fun _ i j hij => absurd (Subsingleton.elim i j) hij

/-- **Topkis, p. 240**, as printed: for every number of agents the function of the surplus sharing
game would be supermodular only if `∑ i, r i ≤ q`. This is false for one agent. -/
theorem claim_5_3_surplus_convex_iff_printed_false :
    ¬ ∀ (r : Fin 1 → ℝ) (q : ℝ), SupermodularOn (surplusGame r q) Set.univ ↔ ∑ i, r i ≤ q := by
  intro h
  have := (h 1 0).1 (claim_5_3_surplus_one_agent 1 0)
  norm_num at this

/-- **Topkis, p. 240**: the solutions of the surplus sharing problem are the vectors in the core of
the surplus sharing game. -/
theorem claim_5_3_surplus_core {r : ι → ℝ} {q : ℝ} (h : ∑ i, r i ≤ q) (y : ι → ℝ) :
    IsSurplusSolution r q y ↔ y ∈ core (surplusGame r q) := by
  rw [mem_core]
  constructor
  · intro hy
    refine ⟨by rw [hy.feasible, surplusGame, ite_eq_left rfl], fun S => ?_⟩
    by_cases hS : S = Finset.univ
    · subst hS
      rw [hy.feasible, surplusGame, ite_eq_left rfl]
    · rw [surplusGame, ite_eq_right hS]
      exact Finset.sum_le_sum fun i _ => hy.individual i
  · rintro ⟨h1, h2⟩
    rw [surplusGame, ite_eq_left rfl] at h1
    refine ⟨h1, fun i => ?_⟩
    have h3 := h2 {i}
    by_cases hi : ({i} : Finset ι) = Finset.univ
    · rw [surplusGame, ite_eq_left hi, Finset.sum_singleton] at h3
      rw [← hi, Finset.sum_singleton] at h
      exact h.trans h3
    · rwa [surplusGame, ite_eq_right hi, Finset.sum_singleton, Finset.sum_singleton] at h3

/-! ### Greedy payoffs and extreme points -/

/-- The solution in which agent `m` receives the whole surplus. -/
def surplusTo (r : ι → ℝ) (q : ℝ) (m i : ι) : ℝ :=
  if i = m then q - ∑ k ∈ Finset.univ.erase m, r k else r i

/-- Agent `m` receives its own return and the surplus. -/
theorem surplusTo_eq (r : ι → ℝ) (q : ℝ) (m i : ι) : surplusTo r q m i =
    r i + (if i = m then 1 else 0) * (q - ∑ k, r k) := by
  rw [surplusTo]
  by_cases h : i = m
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  · simp [h]

omit [DecidableEq ι] in
/-- The last agent `π(n)` of a permutation. -/
def lastPlayer [Nonempty ι] (π : Fin (Fintype.card ι) ≃ ι) : ι :=
  π ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos one_pos⟩

/-- **Topkis, p. 240**: the greedy algorithm for the permutation `π` gives `r i` to each agent
`i ≠ π(n)`, and `q - ∑ k ≠ π(n), r k` to agent `π(n)`. -/
theorem claim_5_3_surplus_greedy [Nonempty ι] (r : ι → ℝ) (q : ℝ)
    (π : Fin (Fintype.card ι) ≃ ι) :
    greedy (surplusGame r q) π = surplusTo r q (lastPlayer π) ∧
      (∀ i, i ≠ lastPlayer π → greedy (surplusGame r q) π i = r i) ∧
        greedy (surplusGame r q) π (lastPlayer π) =
          q - ∑ k ∈ Finset.univ.erase (lastPlayer π), r k := by
  have key : greedy (surplusGame r q) π = surplusTo r q (lastPlayer π) := by
    funext i
    have hlt := (π.symm i).2
    have h1 := notMem_ahead π (π.symm i)
    rw [Equiv.apply_symm_apply] at h1
    have h2 : (insert i (ahead π (π.symm i)) = Finset.univ) ↔ i = lastPlayer π := by
      have h3 := ahead_succ π (π.symm i)
      rw [Equiv.apply_symm_apply] at h3
      rw [← h3, lastPlayer, ← Equiv.symm_apply_eq, Fin.ext_iff, ← Finset.card_eq_iff_eq_univ,
        card_ahead π hlt]
      simp only
      omega
    rw [greedy_eq_marginal, surplusGame_eq, surplusGame_eq, Finset.sum_insert h1, surplusTo_eq]
    simp only [unanimityGame, Finset.univ_subset_iff, h2]
    have h4 : ahead π (π.symm i) ≠ Finset.univ := fun h => h1 (h ▸ Finset.mem_univ i)
    rw [ite_eq_right h4]
    ring
  refine ⟨key, fun i hi => ?_, ?_⟩
  · rw [key, surplusTo, ite_eq_right hi]
  · rw [key, surplusTo, ite_eq_left rfl]

/-- **Topkis, p. 240**: `(n - 1)!` permutations have the same last agent, and the greedy payoff
vectors of these permutations are identical. -/
theorem claim_5_3_surplus_permutations [Nonempty ι] (r : ι → ℝ) (q : ℝ) (m : ι) :
    (Finset.univ.filter fun π : Fin (Fintype.card ι) ≃ ι => lastPlayer π = m).card =
      (Fintype.card ι - 1).factorial ∧
      ∀ π : Fin (Fintype.card ι) ≃ ι, lastPlayer π = m →
        greedy (surplusGame r q) π = surplusTo r q m := by
  refine ⟨?_, fun π hπ => by rw [(claim_5_3_surplus_greedy r q π).1, hπ]⟩
  have h1 : ∀ m' : ι,
      (Finset.univ.filter fun π : Fin (Fintype.card ι) ≃ ι => lastPlayer π = m').card =
        (Finset.univ.filter fun π : Fin (Fintype.card ι) ≃ ι => lastPlayer π = m).card := by
    intro m'
    refine Finset.card_bij' (fun π _ => π.trans (Equiv.swap m' m))
      (fun π _ => π.trans (Equiv.swap m' m)) ?_ ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hπ' : π _ = _ := hπ.2
      change π.trans (Equiv.swap m' m) _ = _
      rw [Equiv.trans_apply, hπ', Equiv.swap_apply_left]
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hπ' : π _ = _ := hπ.2
      change π.trans (Equiv.swap m' m) _ = _
      rw [Equiv.trans_apply, hπ', Equiv.swap_apply_right]
    · intro π _; ext; simp
    · intro π _; ext; simp
  have h2 := Finset.card_eq_sum_card_fiberwise (f := fun π : Fin (Fintype.card ι) ≃ ι =>
    lastPlayer π) (s := Finset.univ) (t := Finset.univ) fun _ _ => Finset.mem_coe.2
      (Finset.mem_univ _)
  rw [Finset.sum_congr rfl fun m' _ => h1 m', Finset.sum_const, Finset.card_univ,
    claim_5_1_card_permutations, Finset.card_univ, smul_eq_mul,
    ← Nat.mul_factorial_pred Fintype.card_ne_zero] at h2
  exact (Nat.eq_of_mul_eq_mul_left Fintype.card_pos h2).symm

omit [DecidableEq ι] in
/-- Every agent is the last agent of some permutation. -/
theorem exists_lastPlayer_eq [Nonempty ι] (m : ι) :
    ∃ π : Fin (Fintype.card ι) ≃ ι, lastPlayer π = m := by
  classical
  have h := (claim_5_3_surplus_permutations (0 : ι → ℝ) 0 m).1
  obtain ⟨π, hπ⟩ := Finset.card_pos.1 (h ▸ Nat.factorial_pos _)
  exact ⟨π, (Finset.mem_filter.1 hπ).2⟩

/-- With a positive surplus, different agents who receive it give different solutions. -/
theorem surplusTo_injective {r : ι → ℝ} {q : ℝ} (h : ∑ i, r i < q) :
    Function.Injective (surplusTo r q) := by
  intro m m' hm
  by_contra hne
  have h1 := congrFun hm m
  rw [surplusTo_eq, surplusTo_eq, ite_eq_left rfl, ite_eq_right hne] at h1
  linarith

/-- **Topkis, p. 240**: the extreme points of the set of solutions of the surplus sharing problem,
which is the core, are the greedy payoff vectors. These are the `n` vectors in which one agent
receives the whole surplus, and they are distinct when the surplus is positive. -/
theorem claim_5_3_surplus_extremePoints [Nonempty ι] {r : ι → ℝ} {q : ℝ} (h : ∑ i, r i < q) :
    (core (surplusGame r q)).extremePoints ℝ = Set.range (surplusTo r q) ∧
      {y | IsSurplusSolution r q y}.extremePoints ℝ = Set.range (surplusTo r q) ∧
        (Set.range (surplusTo r q)).ncard = Fintype.card ι := by
  have h1 : (core (surplusGame r q)).extremePoints ℝ = Set.range (surplusTo r q) := by
    rw [theorem_5_2_4_a (claim_5_3_surplus_convex h.le)]
    ext y
    constructor
    · rintro ⟨π, rfl⟩
      exact ⟨lastPlayer π, (claim_5_3_surplus_greedy r q π).1.symm⟩
    · rintro ⟨m, rfl⟩
      obtain ⟨π, hπ⟩ := exists_lastPlayer_eq m
      exact ⟨π, (claim_5_3_surplus_permutations r q m).2 π hπ⟩
  refine ⟨h1, ?_, ?_⟩
  · rw [← h1]
    congr 1
    ext y
    exact claim_5_3_surplus_core h.le y
  · rw [← Set.image_univ, Set.ncard_image_of_injective _ (surplusTo_injective h),
      Set.ncard_univ, Nat.card_eq_fintype_card]

/-- **Topkis, p. 240**: the Shapley value gives agent `i` the amount
`((n - 1) / n) r i + (1 / n) (q - ∑ k ≠ i, r k)`, which is `r i` plus an equal share of the
surplus. -/
theorem claim_5_3_surplus_shapley [Nonempty ι] (r : ι → ℝ) (q : ℝ) (i : ι) :
    shapley (surplusGame r q) i = r i + 1 / (Fintype.card ι : ℝ) * (q - ∑ k, r k) ∧
      shapley (surplusGame r q) i =
        ((Fintype.card ι : ℝ) - 1) / Fintype.card ι * r i +
          1 / (Fintype.card ι : ℝ) * (q - ∑ k ∈ Finset.univ.erase i, r k) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : shapley (surplusGame r q) i =
      r i + 1 / (Fintype.card ι : ℝ) * (q - ∑ k, r k) := by
    have e : surplusGame r q = fun S =>
        ∑ i ∈ S, r i + (q - ∑ i, r i) * unanimityGame Finset.univ S :=
      funext (surplusGame_eq r q)
    rw [e, shapley_add_games, shapley_additive, shapley_unanimity Finset.univ_nonempty,
      ite_eq_left (Finset.mem_univ i), Finset.card_univ]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  field_simp
  ring

/-! ### Shares of the surplus -/

/-- The distribution in which agent `i` receives `r i` and the fraction `α i` of the surplus
(Topkis, p. 241). -/
def surplusShare (α r : ι → ℝ) (q : ℝ) (i : ι) : ℝ :=
  r i + α i * (q - ∑ k, r k)

/-- The second form of the distribution (Topkis, p. 241). -/
theorem claim_5_3_surplusShare_eq (α r : ι → ℝ) (q : ℝ) (i : ι) : surplusShare α r q i =
    (1 - α i) * r i + α i * (q - ∑ k ∈ Finset.univ.erase i, r k) := by
  rw [surplusShare, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  ring

omit [DecidableEq ι] in
/-- The solutions of the surplus sharing problem are the distributions with nonnegative fractions
`α` that add up to `1`. -/
theorem claim_5_3_surplusShare_iff {r : ι → ℝ} {q : ℝ} (h : ∑ i, r i < q) (y : ι → ℝ) :
    IsSurplusSolution r q y ↔
      ∃ α : ι → ℝ, (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 ∧ y = surplusShare α r q := by
  have hs : 0 < q - ∑ i, r i := sub_pos.2 h
  constructor
  · intro hy
    refine ⟨fun i => (y i - r i) / (q - ∑ k, r k),
      fun i => div_nonneg (sub_nonneg.2 (hy.individual i)) hs.le, ?_, funext fun i => ?_⟩
    · rw [← Finset.sum_div, Finset.sum_sub_distrib, hy.feasible, div_self hs.ne']
    · rw [surplusShare, div_mul_cancel₀ _ hs.ne']
      ring
  · rintro ⟨α, h0, h1, rfl⟩
    refine ⟨?_, fun i => le_add_of_nonneg_right (mul_nonneg (h0 i) hs.le)⟩
    simp only [surplusShare, Finset.sum_add_distrib, ← Finset.sum_mul, h1]
    ring

/-- The extreme points and the Shapley value are special cases of the distribution by fractions
(Topkis, p. 241). -/
theorem claim_5_3_surplusShare_special [Nonempty ι] (r : ι → ℝ) (q : ℝ) :
    (∀ m, surplusTo r q m = surplusShare (fun i => if i = m then 1 else 0) r q) ∧
      shapley (surplusGame r q) = surplusShare (fun _ => 1 / (Fintype.card ι : ℝ)) r q :=
  ⟨fun m => funext fun i => surplusTo_eq r q m i,
    funext fun i => (claim_5_3_surplus_shapley r q i).1⟩

/-! ### Dependence on a parameter -/

variable {T : Type*} [Preorder T]

omit [DecidableEq ι] in
/-- A solution of the **monotonic surplus sharing problem** (Topkis, p. 240): a solution for each
parameter, increasing with the parameter. -/
structure IsMonotonicSurplusSolution (r : T → ι → ℝ) (q : T → ℝ) (y : T → ι → ℝ) : Prop where
  solution : ∀ t, IsSurplusSolution (r t) (q t) (y t)
  monotone : Monotone y

/-- The assumptions on the parameter (Topkis, p. 241): the surplus is positive, and `r t i` and
`q t - ∑ k ≠ i, r t k` increase with `t` for each agent `i`. -/
structure IsMonotonicSurplusData (r : T → ι → ℝ) (q : T → ℝ) : Prop where
  surplus : ∀ t, ∑ i, r t i < q t
  return_mono : ∀ i, Monotone fun t => r t i
  residual_mono : ∀ i, Monotone fun t => q t - ∑ k ∈ Finset.univ.erase i, r t k

/-- An instance: two agents with `r t = (t, 2 t)` and `q t = 1 + 4 t`. -/
theorem monotonicSurplusData_instance : IsMonotonicSurplusData
    (fun (t : ℕ) (i : Fin 2) => ((i : ℕ) + 1 : ℝ) * t) fun t => 1 + 4 * (t : ℝ) := by
  have e0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have e1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  refine ⟨fun t => ?_, fun i s t hst => ?_, fun i s t hst => ?_⟩
  · have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    simp [Fin.sum_univ_two]
    linarith
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 hst) (by positivity)
  · have h1 : (s : ℝ) ≤ t := Nat.cast_le.2 hst
    fin_cases i
    · simp [e0]; linarith
    · simp [e1]; linarith

/-- The conditions on the parameter imply that it is a complementary parameter for the surplus
sharing games (Topkis, p. 241). -/
theorem claim_5_3_surplus_complementary {r : T → ι → ℝ} {q : T → ℝ}
    (h1 : ∀ i, Monotone fun t => r t i)
    (h2 : ∀ i, Monotone fun t => q t - ∑ k ∈ Finset.univ.erase i, r t k) :
    IsComplementaryParameter fun t => surplusGame (r t) (q t) := by
  rw [claim_5_2_complementary_marginal_iff]
  intro S i hi s t hst
  have hS : S ≠ Finset.univ := fun h => hi (h ▸ Finset.mem_univ i)
  by_cases hu : insert i S = Finset.univ
  · have hS' : S = Finset.univ.erase i := by rw [← hu, Finset.erase_insert hi]
    have := h2 i hst
    simp only [surplusGame, hu, hS, ↓reduceIte] at this ⊢
    rwa [hS']
  · have := h1 i hst
    simp only [surplusGame, hu, hS, ↓reduceIte, Finset.sum_insert hi] at this ⊢
    linarith

/-- **Topkis, p. 241**: with two or more agents, the conditions on the parameter are equivalent to
the parameter being complementary for the surplus sharing games. -/
theorem claim_5_3_surplus_complementary_iff [Nontrivial ι] (r : T → ι → ℝ) (q : T → ℝ) :
    (IsComplementaryParameter fun t => surplusGame (r t) (q t)) ↔
      (∀ i, Monotone fun t => r t i) ∧
        ∀ i, Monotone fun t => q t - ∑ k ∈ Finset.univ.erase i, r t k := by
  refine ⟨fun h => ?_, fun h => claim_5_3_surplus_complementary h.1 h.2⟩
  rw [claim_5_2_complementary_marginal_iff] at h
  constructor
  · intro i s t hst
    obtain ⟨j, hj⟩ := exists_ne i
    have n1 : insert i (∅ : Finset ι) ≠ Finset.univ := fun h2 => by
      have := h2 ▸ Finset.mem_univ j
      simp [hj] at this
    have n2 : (∅ : Finset ι) ≠ Finset.univ := fun h2 =>
      Finset.notMem_empty i (h2 ▸ Finset.mem_univ i)
    have h1 := h ∅ i (Finset.notMem_empty i) hst
    simpa [surplusGame, n1, n2] using h1
  · intro i s t hst
    have n1 : Finset.univ.erase i ≠ Finset.univ := fun h2 =>
      Finset.notMem_erase i _ (h2 ▸ Finset.mem_univ i)
    have h1 := h _ i (Finset.notMem_erase i Finset.univ) hst
    simpa only [surplusGame, Finset.insert_erase (Finset.mem_univ i), n1, ↓reduceIte] using h1

/-- With one agent the parameter is complementary when `q` increases, whatever `r` is. So the
conditions on p. 241 are not necessary in that case. -/
theorem claim_5_3_surplus_complementary_one_agent (r : T → Fin 1 → ℝ) (q : T → ℝ) :
    (IsComplementaryParameter fun t => surplusGame (r t) (q t)) ↔ Monotone q := by
  rw [claim_5_2_complementary_marginal_iff]
  have n1 : ∀ i : Fin 1, insert i (∅ : Finset (Fin 1)) = Finset.univ := by decide
  have n2 : (∅ : Finset (Fin 1)) ≠ Finset.univ := by decide
  constructor
  · intro h
    have h1 := h ∅ 0 (Finset.notMem_empty 0)
    simpa [surplusGame, n1, n2] using h1
  · intro h S i hi
    have hS : S = ∅ := by
      ext k
      rw [Subsingleton.elim k i]
      simp [hi]
    subst hS
    simpa [surplusGame, n1, n2] using h

/-- **Topkis, p. 241**: for each agent `m`, the extreme point in which `m` receives the surplus,
that is the greedy payoff vector of each permutation with `π(n) = m`, is a solution of the monotonic
surplus sharing problem. -/
theorem claim_5_3_surplus_extreme_monotone [Nonempty ι] {r : T → ι → ℝ} {q : T → ℝ}
    (h : IsMonotonicSurplusData r q) (π : Fin (Fintype.card ι) ≃ ι) :
    IsMonotonicSurplusSolution r q (fun t => greedy (surplusGame (r t) (q t)) π) ∧
      IsMonotonicSurplusSolution r q fun t => surplusTo (r t) (q t) (lastPlayer π) := by
  have h1 : IsMonotonicSurplusSolution r q (fun t => greedy (surplusGame (r t) (q t)) π) :=
    ⟨fun t => (claim_5_3_surplus_core (h.surplus t).le _).2
      (theorem_5_2_1_a (claim_5_3_surplus_convex (h.surplus t).le) π),
      theorem_5_2_7_a (claim_5_3_surplus_complementary h.return_mono h.residual_mono) π⟩
  refine ⟨h1, ?_⟩
  simpa only [(claim_5_3_surplus_greedy _ _ π).1] using h1

/-- **Topkis, p. 241**: the Shapley value is a solution of the monotonic surplus sharing
problem. -/
theorem claim_5_3_surplus_shapley_monotone [Nonempty ι] {r : T → ι → ℝ} {q : T → ℝ}
    (h : IsMonotonicSurplusData r q) :
    IsMonotonicSurplusSolution r q fun t => shapley (surplusGame (r t) (q t)) :=
  ⟨fun t => (claim_5_3_surplus_core (h.surplus t).le _).2
    (theorem_5_2_1_c (claim_5_3_surplus_convex (h.surplus t).le)),
    theorem_5_2_7_b (claim_5_3_surplus_complementary h.return_mono h.residual_mono)⟩

/-- **Topkis, p. 241**: for fixed fractions `α ≥ 0` with sum `1`, giving agent `i` its own return
and the fraction `α i` of the surplus solves the monotonic surplus sharing problem. -/
theorem claim_5_3_surplus_shares {r : T → ι → ℝ} {q : T → ℝ}
    (h : IsMonotonicSurplusData r q) {α : ι → ℝ} (h0 : ∀ i, 0 ≤ α i) (h1 : ∑ i, α i = 1) :
    IsMonotonicSurplusSolution r q fun t => surplusShare α (r t) (q t) := by
  refine ⟨fun t => (claim_5_3_surplusShare_iff (h.surplus t) _).2 ⟨α, h0, h1, rfl⟩,
    fun s t hst i => ?_⟩
  have h2 : α i ≤ 1 := h1 ▸ Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_univ i)
  simp only [claim_5_3_surplusShare_eq]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.return_mono i hst) (sub_nonneg.2 h2))
    (mul_le_mul_of_nonneg_left (h.residual_mono i hst) (h0 i))

end Topkis.ConvexGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Example: the aircraft landing fee game

Topkis, *Supermodularity and Complementarity*, Section 5.3.3 (pp. 241-243). Flight `i` requires a
runway that costs `c i`, and a runway for a set `S` of flights costs `g S = max (c i : i ∈ S)`
(`runwayCost`, with the value `0` for the empty set).

* `claim_5_3_runway_submodular`, `claim_5_3_landing_convex`, `claim_5_3_netProfit_convex`: the cost
  `g` is submodular, and the games `-g` and `S ↦ ∑ i ∈ S, r i - g S` are convex.
* `claim_5_3_landing_core`, `claim_5_3_landing_extremePoints`: the fees that satisfy the two
  constraints of the airport administration, and their extreme points.
* `IsRunwayLevels c m h`: `h 1 < … < h m` are the distinct costs and `h 0 = 0`. `flightClass` is
  the book's `N_k`, `flightsFrom` is `N_k ∪ … ∪ N_m`, and `levelCost` is `g_k`.
* `claim_5_3_landing_shapley`: the formula of Littlechild and Owen for the Shapley value.

The book assumes `c i > 0` only for the Shapley value. With `g ∅ = 0`, which it introduces there,
the game `-g` is convex exactly when no cost is negative, if there are two or more flights
(`claim_5_3_landing_convex_iff`).
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

variable {ι : Type*}

/-! ### The cost of a runway -/

/-- The cost of a runway for the flights in `S` (Topkis, p. 241): `max (c i : i ∈ S)`, and `0` for
the empty set. -/
noncomputable def runwayCost (c : ι → ℝ) (S : Finset ι) : ℝ :=
  if h : S.Nonempty then S.sup' h c else 0

/-- No runway is needed for no flights. -/
theorem runwayCost_empty (c : ι → ℝ) : runwayCost c ∅ = 0 := by
  simp [runwayCost]

/-- The runway accommodates each flight of the set. -/
theorem le_runwayCost (c : ι → ℝ) {S : Finset ι} {i : ι} (hi : i ∈ S) : c i ≤ runwayCost c S := by
  rw [runwayCost, dite_eq_left ⟨i, hi⟩]
  exact Finset.le_sup' c hi

/-- The runway is the one required by some flight of the set. -/
theorem exists_runwayCost (c : ι → ℝ) {S : Finset ι} (h : S.Nonempty) :
    ∃ i ∈ S, runwayCost c S = c i := by
  rw [runwayCost, dite_eq_left h]
  exact Finset.exists_mem_eq_sup' h c

/-- The cost of a runway in terms of the minimum in Example 2.6.2(f). -/
theorem neg_runwayCost (c : ι → ℝ) (S : Finset ι) :
    -runwayCost c S = minOver (fun i => -c i) 0 S := by
  by_cases h : S.Nonempty
  · rw [runwayCost, minOver, dite_eq_left h, dite_eq_left h]
    refine le_antisymm (Finset.le_inf' h _ fun i hi => neg_le_neg (Finset.le_sup' c hi)) ?_
    rw [le_neg]
    exact Finset.sup'_le h c fun i hi => le_neg.1 (Finset.inf'_le _ hi)
  · simp [runwayCost, minOver, h]

/-- **Topkis, p. 241**: the cost of a runway is submodular, by Example 2.6.2(f). -/
theorem claim_5_3_runway_submodular [DecidableEq ι] {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    SubmodularOn (runwayCost c) Set.univ := by
  have h := example_2_6_2_f_sets (fun i => -c i) (c := 0) fun i => neg_nonpos.2 (hc i)
  rwa [← funext (neg_runwayCost c)] at h

/-- **Topkis, pp. 241-242**: the game `-g` is a convex game. -/
theorem claim_5_3_landing_convex [DecidableEq ι] {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    IsConvexGame fun S => -runwayCost c S :=
  ⟨by simp [runwayCost_empty], claim_5_3_runway_submodular hc⟩

/-- With two or more flights the game `-g` is convex only if no cost is negative. -/
theorem claim_5_3_landing_convex_iff [DecidableEq ι] [Nontrivial ι] (c : ι → ℝ) :
    IsConvexGame (fun S => -runwayCost c S) ↔ ∀ i, 0 ≤ c i := by
  refine ⟨fun h i => ?_, claim_5_3_landing_convex⟩
  have h1 := h.supermodular
  rw [funext (neg_runwayCost c), example_2_6_2_f_sets_iff] at h1
  exact neg_nonpos.1 (h1 i)

/-- The net profit from a runway for the flights in `S` (Topkis, p. 241), when flight `i` has the
operating profit `r i`. -/
noncomputable def netProfitGame (r c : ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ i ∈ S, r i - runwayCost c S

/-- The net profit from constructing and using a runway is a convex game. -/
theorem claim_5_3_netProfit_convex [DecidableEq ι] {c : ι → ℝ} (r : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    IsConvexGame (netProfitGame r c) := by
  refine ⟨by simp [netProfitGame, runwayCost_empty], fun S _ T _ => ?_⟩
  change netProfitGame r c S + netProfitGame r c T ≤
    netProfitGame r c (S ∪ T) + netProfitGame r c (S ∩ T)
  have h2 := convexGame_union_inter (claim_5_3_landing_convex hc) S T
  have h3 := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := r)
  simp only [netProfitGame]
  linarith

/-! ### The landing fees and the core -/

/-- The constraints of the airport administration on the landing fees `z` (Topkis, p. 242): the fees
pay for the runway for all flights, and no set of flights pays more than the cost of a runway of its
own. -/
structure IsLandingFee [Fintype ι] (c z : ι → ℝ) : Prop where
  total : ∑ i, z i = runwayCost c Finset.univ
  separate : ∀ S : Finset ι, ∑ i ∈ S, z i ≤ runwayCost c S

/-- **Topkis, p. 242**: the fees `z` satisfy the constraints if and only if `-z` is in the core of
the game `-g`. -/
theorem claim_5_3_landing_core [Fintype ι] (c z : ι → ℝ) :
    IsLandingFee c z ↔ (fun i => -z i) ∈ core fun S => -runwayCost c S := by
  rw [mem_core]
  simp only [Finset.sum_neg_distrib, neg_inj, neg_le_neg_iff]
  exact ⟨fun h => ⟨h.total, h.separate⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The payoffs in the core of the net profit game are the operating profits less landing fees that
satisfy the constraints. -/
theorem claim_5_3_netProfit_core [Fintype ι] (r c z : ι → ℝ) :
    IsLandingFee c z ↔ (fun i => r i - z i) ∈ core (netProfitGame r c) := by
  rw [mem_core]
  simp only [netProfitGame, Finset.sum_sub_distrib, sub_right_inj, sub_le_sub_iff_left]
  exact ⟨fun h => ⟨h.total, h.separate⟩, fun h => ⟨h.1, h.2⟩⟩

/-- **Topkis, p. 242**: the fees `z` correspond to an extreme point of the core of the game `-g` if
and only if, for some permutation of the flights, each flight pays the additional cost of a runway
that also accommodates this flight, given the flights before it. -/
theorem claim_5_3_landing_extremePoints [Fintype ι] {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    (z : ι → ℝ) : (fun i => -z i) ∈ (core fun S => -runwayCost c S).extremePoints ℝ ↔
      ∃ π : Fin (Fintype.card ι) ≃ ι, ∀ j : Fin (Fintype.card ι),
        z (π j) = runwayCost c (ahead π (j + 1)) - runwayCost c (ahead π j) := by
  classical
  rw [theorem_5_2_4_a (claim_5_3_landing_convex hc)]
  refine exists_congr fun π => ⟨fun h j => ?_, fun h => funext fun i => ?_⟩
  · have h1 := congrFun h (π j)
    simp only [greedy_apply] at h1
    linarith
  · have h1 := h (π.symm i)
    rw [Equiv.apply_symm_apply] at h1
    simp only [h1, greedy]
    ring

/-- **Topkis, p. 242**: the fee that corresponds to the Shapley value is the average, over all `n!`
permutations of the flights, of the additional cost of a runway that also accommodates the
flight. -/
theorem claim_5_3_landing_average [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (i : ι) :
    -shapley (fun S => -runwayCost c S) i = 1 / ((Fintype.card ι).factorial : ℝ) *
      ∑ π : Fin (Fintype.card ι) ≃ ι,
        (runwayCost c (ahead π (π.symm i + 1)) - runwayCost c (ahead π (π.symm i))) := by
  rw [shapley_neg_game, neg_neg, claim_5_1_shapley_average]
  rfl

/-- The fees that correspond to the Shapley value satisfy the constraints. -/
theorem claim_5_3_landing_shapley_fee [Fintype ι] [DecidableEq ι] {c : ι → ℝ}
    (hc : ∀ i, 0 ≤ c i) : IsLandingFee c fun i => -shapley (fun S => -runwayCost c S) i := by
  rw [claim_5_3_landing_core]
  simpa using theorem_5_2_1_c (claim_5_3_landing_convex hc)

/-! ### The distinct costs -/

/-- The numbers `h 1 < … < h m` are the distinct values among the costs `c i`, and `h 0 = 0`
(Topkis, p. 242). -/
structure IsRunwayLevels (c : ι → ℝ) (m : ℕ) (h : ℕ → ℝ) : Prop where
  zero : h 0 = 0
  step : ∀ k < m, h k < h (k + 1)
  attained : ∀ k ∈ Finset.Icc 1 m, ∃ i, c i = h k
  complete : ∀ i, ∃ k ∈ Finset.Icc 1 m, h k = c i

/-- The levels are strictly increasing. -/
theorem IsRunwayLevels.lt {c : ι → ℝ} {m : ℕ} {h : ℕ → ℝ} (hL : IsRunwayLevels c m h) {k l : ℕ}
    (hkl : k < l) (hl : l ≤ m) : h k < h l := by
  induction l, hkl using Nat.le_induction with
  | base => exact hL.step k hl
  | succ l hkl ih => exact (ih (by omega)).trans (hL.step l hl)

/-- The order of the levels is the order of their numbers. -/
theorem IsRunwayLevels.le_iff {c : ι → ℝ} {m : ℕ} {h : ℕ → ℝ} (hL : IsRunwayLevels c m h)
    {k l : ℕ} (hk : k ≤ m) (hl : l ≤ m) : h k ≤ h l ↔ k ≤ l := by
  constructor
  · intro h1
    by_contra h2
    exact absurd h1 (not_le.2 (hL.lt (not_le.1 h2) hk))
  · intro h1
    rcases h1.eq_or_lt with rfl | h2
    · exact le_rfl
    · exact (hL.lt h2 hl).le

/-- With levels as in the book, all costs are positive. -/
theorem IsRunwayLevels.pos {c : ι → ℝ} {m : ℕ} {h : ℕ → ℝ} (hL : IsRunwayLevels c m h) (i : ι) :
    0 < c i := by
  obtain ⟨k, hk, hki⟩ := hL.complete i
  rw [Finset.mem_Icc] at hk
  rw [← hki, ← hL.zero]
  exact hL.lt (by omega) hk.2

/-- **Topkis, p. 242**: positive costs have such levels. -/
theorem claim_5_3_runwayLevels_exist [Finite ι] {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    ∃ (m : ℕ) (h : ℕ → ℝ), IsRunwayLevels c m h := by
  classical
  have := Fintype.ofFinite ι
  let s : Finset ℝ := Finset.univ.image c
  let e := s.orderEmbOfFin rfl
  have hmem : ∀ a, e a ∈ s := fun a => s.orderEmbOfFin_mem rfl a
  have hval : ∀ (k : ℕ) (hk : 1 ≤ k ∧ k ≤ s.card),
      (if hk : 1 ≤ k ∧ k ≤ s.card then e ⟨k - 1, by omega⟩ else 0) = e ⟨k - 1, by omega⟩ :=
    fun k hk => dite_eq_left hk
  refine ⟨s.card, fun k => if hk : 1 ≤ k ∧ k ≤ s.card then e ⟨k - 1, by omega⟩ else 0,
    by simp, fun k hk => ?_, fun k hk => ?_, fun i => ?_⟩
  · rw [hval (k + 1) ⟨by omega, hk⟩]
    by_cases h0 : k = 0
    · subst h0
      obtain ⟨i, _, hi⟩ := Finset.mem_image.1 (hmem ⟨0 + 1 - 1, by omega⟩)
      rw [← hi]
      simpa using hc i
    · rw [hval k ⟨by omega, hk.le⟩]
      refine e.strictMono ?_
      rw [Fin.lt_def]
      simp only
      omega
  · rw [Finset.mem_Icc] at hk
    rw [hval k hk]
    obtain ⟨i, _, hi⟩ := Finset.mem_image.1 (hmem ⟨k - 1, by omega⟩)
    exact ⟨i, hi⟩
  · have h1 : c i ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem c (Finset.mem_univ i))
    obtain ⟨a, ha⟩ := h1
    have ha2 := a.2
    refine ⟨a + 1, Finset.mem_Icc.2 ⟨by omega, ha2⟩, ?_⟩
    rw [hval (a + 1) ⟨by omega, ha2⟩, ← ha]
    rfl

variable [Fintype ι]

/-- The flights `N_k` with the cost `h k` (Topkis, p. 242). -/
noncomputable def flightClass (c : ι → ℝ) (h : ℕ → ℝ) (k : ℕ) : Finset ι :=
  Finset.univ.filter fun i => c i = h k

/-- The sets `N_1, …, N_m` are a partition of the flights (Topkis, p. 242). -/
theorem claim_5_3_flightClass_partition [DecidableEq ι] {c : ι → ℝ} {m : ℕ} {h : ℕ → ℝ}
    (hL : IsRunwayLevels c m h) :
    (Finset.Icc 1 m).biUnion (flightClass c h) = Finset.univ ∧
      (∀ k ∈ Finset.Icc 1 m, (flightClass c h k).Nonempty) ∧
        ∀ k ∈ Finset.Icc 1 m, ∀ l ∈ Finset.Icc 1 m, k ≠ l →
          Disjoint (flightClass c h k) (flightClass c h l) := by
  refine ⟨Finset.eq_univ_iff_forall.2 fun i => ?_, fun k hk => ?_, fun k hk l hl hkl => ?_⟩
  · obtain ⟨k, hk, hki⟩ := hL.complete i
    exact Finset.mem_biUnion.2 ⟨k, hk, by simp [flightClass, hki]⟩
  · obtain ⟨i, hi⟩ := hL.attained k hk
    exact ⟨i, by simp [flightClass, hi]⟩
  · rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [flightClass, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    rw [Finset.mem_Icc] at hk hl
    have h1 : h k = h l := hi.symm.trans hi'
    exact hkl (le_antisymm ((hL.le_iff hk.2 hl.2).1 h1.le) ((hL.le_iff hl.2 hk.2).1 h1.ge))

/-- The flights `N_k ∪ … ∪ N_m` (Topkis, p. 242). -/
noncomputable def flightsFrom [DecidableEq ι] (c : ι → ℝ) (m : ℕ) (h : ℕ → ℝ) (k : ℕ) :
    Finset ι :=
  (Finset.Icc k m).biUnion (flightClass c h)

/-- The flights `N_k ∪ … ∪ N_m` are those that require a runway of cost at least `h k`. -/
theorem mem_flightsFrom [DecidableEq ι] {c : ι → ℝ} {m : ℕ} {h : ℕ → ℝ}
    (hL : IsRunwayLevels c m h) {k : ℕ} (hk : k ≤ m) {i : ι} :
    i ∈ flightsFrom c m h k ↔ h k ≤ c i := by
  simp only [flightsFrom, Finset.mem_biUnion, flightClass, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_Icc]
  constructor
  · rintro ⟨l, hl, hi⟩
    rw [hi]
    exact (hL.le_iff hk hl.2).2 hl.1
  · intro hi
    obtain ⟨l, hl, hli⟩ := hL.complete i
    rw [Finset.mem_Icc] at hl
    rw [← hli, hL.le_iff hk hl.2] at hi
    exact ⟨l, ⟨hi, hl.2⟩, hli.symm⟩

/-- The cost `g_k` of the step from the runway `h (k - 1)` to the runway `h k` (Topkis, p. 242),
which arises when some flight of the set needs it. -/
noncomputable def levelCost [DecidableEq ι] (c : ι → ℝ) (m : ℕ) (h : ℕ → ℝ) (k : ℕ)
    (S : Finset ι) : ℝ :=
  if (S ∩ flightsFrom c m h k).Nonempty then h k - h (k - 1) else 0

/-- The steps up to the level `n` add up to `h n - h 0`. -/
theorem sum_level_steps (h : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (h k - h (k - 1)) = h n - h 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
    ring

/-- The levels up to `l` among all levels. -/
theorem filter_levels {l m : ℕ} (hl : l ≤ m) :
    (Finset.Icc 1 m).filter (fun k => k ≤ l) = Finset.Icc 1 l := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

/-- **Topkis, p. 243**: the cost of a runway is the sum of the costs of the steps,
`g S = ∑ k, g_k S`. -/
theorem claim_5_3_runway_sum_levels [DecidableEq ι] {c : ι → ℝ} {m : ℕ} {h : ℕ → ℝ}
    (hL : IsRunwayLevels c m h) (S : Finset ι) :
    runwayCost c S = ∑ k ∈ Finset.Icc 1 m, levelCost c m h k S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [runwayCost_empty, levelCost]
  · obtain ⟨i, hi, hmax⟩ := exists_runwayCost c hS
    obtain ⟨l, hl, hli⟩ := hL.complete i
    rw [Finset.mem_Icc] at hl
    have h1 : ∀ k ∈ Finset.Icc 1 m,
        levelCost c m h k S = if k ≤ l then h k - h (k - 1) else 0 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [levelCost]
      refine if_congr ⟨?_, fun hkl => ⟨i, ?_⟩⟩ rfl rfl
      · rintro ⟨j, hj⟩
        rw [Finset.mem_inter, mem_flightsFrom hL hk.2] at hj
        rw [← hL.le_iff hk.2 hl.2, hli, ← hmax]
        exact hj.2.trans (le_runwayCost c hj.1)
      · rw [Finset.mem_inter, mem_flightsFrom hL hk.2, ← hli]
        exact ⟨hi, (hL.le_iff hk.2 hl.2).2 hkl⟩
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, filter_levels hl.2, sum_level_steps,
      hL.zero, sub_zero, hmax, hli]

/-- **Topkis, p. 242**: the games `-g_k` are convex. -/
theorem claim_5_3_level_convex [DecidableEq ι] {c : ι → ℝ} {m : ℕ} {h : ℕ → ℝ}
    (hL : IsRunwayLevels c m h) {k : ℕ} (hk : k ∈ Finset.Icc 1 m) :
    IsConvexGame fun S => -levelCost c m h k S := by
  rw [Finset.mem_Icc] at hk
  have hd : 0 ≤ h k - h (k - 1) := sub_nonneg.2 (hL.lt (by omega) hk.2).le
  refine ⟨by simp [levelCost], fun S _ T _ => ?_⟩
  change -levelCost c m h k S + -levelCost c m h k T ≤
    -levelCost c m h k (S ∪ T) + -levelCost c m h k (S ∩ T)
  have h1 : ((S ∪ T) ∩ flightsFrom c m h k).Nonempty ↔
      (S ∩ flightsFrom c m h k).Nonempty ∨ (T ∩ flightsFrom c m h k).Nonempty := by
    rw [Finset.union_inter_distrib_right, Finset.union_nonempty]
  have h2 : ((S ∩ T) ∩ flightsFrom c m h k).Nonempty →
      (S ∩ flightsFrom c m h k).Nonempty ∧ (T ∩ flightsFrom c m h k).Nonempty := fun h3 =>
    ⟨h3.mono (Finset.inter_subset_inter_right Finset.inter_subset_left),
      h3.mono (Finset.inter_subset_inter_right Finset.inter_subset_right)⟩
  simp only [levelCost, h1]
  by_cases a : (S ∩ flightsFrom c m h k).Nonempty <;>
    by_cases b : (T ∩ flightsFrom c m h k).Nonempty <;>
    by_cases d : ((S ∩ T) ∩ flightsFrom c m h k).Nonempty <;>
    simp only [a, b, d, or_true, or_false, ↓reduceIte] <;>
    first | linarith | exact absurd (h2 d) (by simp [a, b])

/-- **Topkis, pp. 242-243**: in the game `-g_k` the fee of the Shapley value is `0` for the flights
in `N_1 ∪ … ∪ N_(k-1)`, and it divides `h k - h (k - 1)` equally among the flights in
`N_k ∪ … ∪ N_m`. -/
theorem claim_5_3_level_shapley [DecidableEq ι] (c : ι → ℝ) (m : ℕ) (h : ℕ → ℝ) (k : ℕ)
    (i : ι) : -shapley (fun S => -levelCost c m h k S) i =
      if i ∈ flightsFrom c m h k then (h k - h (k - 1)) / (flightsFrom c m h k).card else 0 := by
  rw [shapley_neg_game, neg_neg]
  exact shapley_meeting (flightsFrom c m h k) (h k - h (k - 1)) i

/-- **Topkis, p. 243** (Littlechild and Owen): if `c i = h k'`, then the landing fee of flight `i`
that corresponds to the Shapley value is `∑ k ≤ k', (h k - h (k - 1)) / |N_k ∪ … ∪ N_m|`. So each
step of the runway cost is divided equally among the flights that need the step. -/
theorem claim_5_3_landing_shapley [DecidableEq ι] {c : ι → ℝ} {m : ℕ} {h : ℕ → ℝ}
    (hL : IsRunwayLevels c m h) {i : ι} {k' : ℕ} (hk' : k' ∈ Finset.Icc 1 m) (hi : h k' = c i) :
    -shapley (fun S => -runwayCost c S) i =
      ∑ k ∈ Finset.Icc 1 k', (h k - h (k - 1)) / (flightsFrom c m h k).card := by
  rw [Finset.mem_Icc] at hk'
  rw [shapley_neg_game, neg_neg, funext (claim_5_3_runway_sum_levels hL), shapley_sum_games,
    ← filter_levels hk'.2, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  have h1 := claim_5_3_level_shapley c m h k i
  rw [shapley_neg_game, neg_neg] at h1
  rw [h1]
  refine if_congr ?_ rfl rfl
  rw [mem_flightsFrom hL hk.2, ← hi, hL.le_iff hk.2 hk'.2]

/-- **Topkis, p. 243**: the cost `h 1` of the shortest runway is divided among all flights. -/
theorem claim_5_3_flightsFrom_one [DecidableEq ι] {c : ι → ℝ} {m : ℕ} {h : ℕ → ℝ}
    (hL : IsRunwayLevels c m h) : flightsFrom c m h 1 = Finset.univ :=
  (claim_5_3_flightClass_partition hL).1

/-- In the net profit game the Shapley value gives each flight its operating profit less the landing
fee that corresponds to the Shapley value. -/
theorem claim_5_3_netProfit_shapley [DecidableEq ι] (r c : ι → ℝ) (i : ι) :
    shapley (netProfitGame r c) i = r i - -shapley (fun S => -runwayCost c S) i := by
  have e : netProfitGame r c = fun S => ∑ i ∈ S, r i + -runwayCost c S :=
    funext fun S => sub_eq_add_neg _ _
  rw [e, shapley_add_games, shapley_additive, sub_neg_eq_add]

/-! ### An instance -/

/-- An instance: three flights with the costs `1`, `3`, `3`. The levels are `1 < 3`, and the
landing fees of the Shapley value are `1 / 3`, `4 / 3` and `4 / 3`. -/
theorem claim_5_3_landing_instance : IsRunwayLevels (![1, 3, 3] : Fin 3 → ℝ) 2
    (fun k => if k = 0 then 0 else if k = 1 then 1 else 3) ∧
      (fun i => -shapley (fun S => -runwayCost (![1, 3, 3] : Fin 3 → ℝ) S) i) =
        ![1 / 3, 4 / 3, 4 / 3] := by
  set h : ℕ → ℝ := fun k => if k = 0 then 0 else if k = 1 then 1 else 3 with hh
  have hL : IsRunwayLevels (![1, 3, 3] : Fin 3 → ℝ) 2 h := by
    refine ⟨by simp [hh], fun k hk => ?_, fun k hk => ?_, fun i => ?_⟩
    · interval_cases k <;> norm_num [hh]
    · rw [Finset.mem_Icc] at hk
      obtain ⟨h1, h2⟩ := hk
      interval_cases k
      · exact ⟨0, by simp [hh]⟩
      · exact ⟨1, by simp [hh]⟩
    · fin_cases i
      · exact ⟨1, by simp, by simp [hh]⟩
      · exact ⟨2, by simp, by simp [hh]⟩
      · exact ⟨2, by simp, by simp [hh]⟩
  refine ⟨hL, ?_⟩
  have c1 : (flightsFrom (![1, 3, 3] : Fin 3 → ℝ) 2 h 1).card = 3 := by
    rw [claim_5_3_flightsFrom_one hL]; rfl
  have c2 : (flightsFrom (![1, 3, 3] : Fin 3 → ℝ) 2 h 2).card = 2 := by
    have : flightsFrom (![1, 3, 3] : Fin 3 → ℝ) 2 h 2 = {1, 2} := by
      ext i
      rw [mem_flightsFrom hL le_rfl]
      fin_cases i <;> norm_num [hh]
    rw [this]; rfl
  have s2 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have v0 : h 0 = 0 := by simp [hh]
  have v1 : h 1 = 1 := by simp [hh]
  have v2 : h 2 = 3 := by simp [hh]
  funext i
  fin_cases i
  · rw [claim_5_3_landing_shapley hL (k' := 1) (by simp) (by simp [hh])]
    simp [c1, v0, v1]
  · rw [claim_5_3_landing_shapley hL (k' := 2) (by simp) (by simp [hh]), s2]
    simp [c1, c2, v0, v1, v2]
    norm_num
  · rw [claim_5_3_landing_shapley hL (k' := 2) (by simp) (by simp [hh]), s2]
    simp [c1, c2, v0, v1, v2]
    norm_num

end Topkis.ConvexGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Example: the trading game

Topkis, *Supermodularity and Complementarity*, Section 5.3.4 (pp. 243-244), from Deng and
Papadimitriou. The countries in each set `Q k` receive the joint return `r k ≥ 0` when all of them
belong to the same trading block, so a block `S` receives `f S = ∑ (r k : Q k ⊆ S)`
(`tradingGame`).

* `claim_5_3_trading_convex`: the game is convex.
* `claim_5_3_trading_greedy`: in a permutation, a country receives the returns of the sets of which
  it is the last member (`IsLastIn`).
* `claim_5_3_trading_last_fraction`: a member of `Q` is the last one for the fraction `1 / |Q|` of
  all permutations. `claim_5_3_trading_shapley`: the Shapley value divides each return equally.
* `claim_5_3_trading_selection`: a block receives the maximum of the returns that it can select.
* `claim_5_3_trading_min_cut`: membership in the core is a minimum cut problem. The network has a
  source, a node for each `k`, a node for each country, and a sink; the edges are source to `k` with
  capacity `r k`, `k` to the members of `Q k` with a capacity above the sum of all returns, and `i`
  to the sink with capacity `y i`. The book only says that there is such a network.
-/

namespace Topkis.ConvexGames

variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

/-! ### The game -/

/-- The **trading game** (Topkis, p. 243): a block receives the returns `r k` of all sets `Q k` that
it contains. -/
def tradingGame (Q : κ → Finset ι) (r : κ → ℝ) (S : Finset ι) : ℝ :=
  ∑ k ∈ Finset.univ.filter fun k => Q k ⊆ S, r k

/-- The trading game is a sum of multiples of unanimity games. -/
theorem tradingGame_eq (Q : κ → Finset ι) (r : κ → ℝ) (S : Finset ι) :
    tradingGame Q r S = ∑ k, r k * unanimityGame (Q k) S := by
  rw [tradingGame, Finset.sum_filter]
  exact Finset.sum_congr rfl fun k _ => by simp [unanimityGame]

/-- **Topkis, p. 243**: the trading game is a convex game. -/
theorem claim_5_3_trading_convex {Q : κ → Finset ι} {r : κ → ℝ} (hQ : ∀ k, (Q k).Nonempty)
    (hr : ∀ k, 0 ≤ r k) : IsConvexGame (tradingGame Q r) := by
  constructor
  · rw [tradingGame_eq]
    exact Finset.sum_eq_zero fun k _ => (unanimityGame_isConvexGame (hQ k) (hr k)).empty
  · intro S _ T _
    change tradingGame Q r S + tradingGame Q r T ≤ tradingGame Q r (S ∪ T) + tradingGame Q r (S ∩ T)
    simp only [tradingGame_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ =>
      convexGame_union_inter (unanimityGame_isConvexGame (hQ k) (hr k)) S T

/-- **Topkis, p. 244**, the view as an activity selection game: the return of a block is the maximum
total return over all collections of sets `Q k` contained in the block. -/
theorem claim_5_3_trading_selection {Q : κ → Finset ι} {r : κ → ℝ} (hr : ∀ k, 0 ≤ r k)
    (S : Finset ι) :
    IsGreatest ((fun K : Finset κ => ∑ k ∈ K, r k) '' {K | ∀ k ∈ K, Q k ⊆ S})
      (tradingGame Q r S) := by
  refine ⟨⟨Finset.univ.filter fun k => Q k ⊆ S, fun k hk => (Finset.mem_filter.1 hk).2, rfl⟩, ?_⟩
  rintro _ ⟨K, hK, rfl⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun k hk => Finset.mem_filter.2 ⟨Finset.mem_univ k, hK k hk⟩) fun k _ _ => hr k

variable [Fintype ι]

/-- All countries together receive all returns. -/
theorem tradingGame_univ (Q : κ → Finset ι) (r : κ → ℝ) :
    tradingGame Q r Finset.univ = ∑ k, r k := by
  simp [tradingGame]

/-! ### Greedy payoffs -/

/-- Country `i` is the last member of `Q` in the permutation `π`. -/
def IsLastIn (Q : Finset ι) (π : Fin (Fintype.card ι) ≃ ι) (i : ι) : Prop :=
  i ∈ Q ∧ ∀ k ∈ Q, π.symm k ≤ π.symm i

omit [DecidableEq ι] in
/-- Country `i` is the last member of `Q` when `Q` contains `i` and is contained in the set of the
countries up to `i`. -/
theorem isLastIn_iff {Q : Finset ι} {π : Fin (Fintype.card ι) ≃ ι} {i : ι} :
    IsLastIn Q π i ↔ i ∈ Q ∧ Q ⊆ ahead π (π.symm i + 1) := by
  refine and_congr_right fun _ => forall₂_congr fun k _ => ?_
  rw [mem_ahead, Nat.lt_succ_iff, Fin.le_def]

open Classical in
/-- In the game in which a coalition earns `1` when it contains `Q`, the greedy algorithm gives `1`
to the last member of `Q`. -/
theorem greedy_unanimity (Q : Finset ι) (π : Fin (Fintype.card ι) ≃ ι) (i : ι) :
    greedy (unanimityGame Q) π i = if IsLastIn Q π i then 1 else 0 := by
  have h1 := notMem_ahead π (π.symm i)
  have h2 := ahead_succ π (π.symm i)
  rw [Equiv.apply_symm_apply] at h1 h2
  simp only [isLastIn_iff, greedy, unanimityGame]
  rw [h2]
  by_cases hi : i ∈ Q
  · have h3 : ¬ Q ⊆ ahead π (π.symm i) := fun h => h1 (h hi)
    simp [hi, h3]
  · simp [hi, Finset.subset_insert_iff_of_notMem hi]

open Classical in
/-- **Topkis, p. 243**: the greedy algorithm gives the country `π(j)` the sum of the returns of the
sets `Q k` that contain `π(j)` and are contained in `S(π, j)`; these are the sets of which `π(j)` is
the last member in the permutation. -/
theorem claim_5_3_trading_greedy (Q : κ → Finset ι) (r : κ → ℝ)
    (π : Fin (Fintype.card ι) ≃ ι) (j : Fin (Fintype.card ι)) :
    greedy (tradingGame Q r) π (π j) =
      tradingGame Q r (ahead π (j + 1)) - tradingGame Q r (ahead π j) ∧
      greedy (tradingGame Q r) π (π j) =
        ∑ k ∈ Finset.univ.filter fun k => π j ∈ Q k ∧ Q k ⊆ ahead π (j + 1), r k ∧
      greedy (tradingGame Q r) π (π j) =
        ∑ k ∈ Finset.univ.filter fun k => IsLastIn (Q k) π (π j), r k := by
  have h1 : greedy (tradingGame Q r) π (π j) =
      ∑ k ∈ Finset.univ.filter fun k => IsLastIn (Q k) π (π j), r k := by
    rw [Finset.sum_filter, greedy, tradingGame_eq, tradingGame_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 := greedy_unanimity (Q k) π (π j)
    rw [greedy] at h2
    rw [← mul_sub, h2, mul_ite, mul_one, mul_zero]
  refine ⟨greedy_apply _ _ _, ?_, h1⟩
  rw [h1]
  refine Finset.sum_congr (Finset.filter_congr fun k _ => ?_) fun _ _ => rfl
  rw [isLastIn_iff, Equiv.symm_apply_apply]

/-- **Topkis, p. 243**, with Theorem 5.2.4(a): the extreme points of the core of the trading game
are the payoff vectors that give each return to the last member of its set in some permutation. -/
theorem claim_5_3_trading_extremePoints {Q : κ → Finset ι} {r : κ → ℝ}
    (hQ : ∀ k, (Q k).Nonempty) (hr : ∀ k, 0 ≤ r k) (y : ι → ℝ) :
    y ∈ (core (tradingGame Q r)).extremePoints ℝ ↔ ∃ π : Fin (Fintype.card ι) ≃ ι,
      ∀ j, y (π j) =
        ∑ k ∈ Finset.univ.filter fun k => π j ∈ Q k ∧ Q k ⊆ ahead π (j + 1), r k := by
  classical
  rw [theorem_5_2_4_a (claim_5_3_trading_convex hQ hr)]
  refine exists_congr fun π => ⟨fun h j => ?_, fun h => funext fun i => ?_⟩
  · rw [← h]
    exact (claim_5_3_trading_greedy Q r π j).2.1
  · obtain ⟨j, rfl⟩ := π.surjective i
    rw [h j]
    exact (claim_5_3_trading_greedy Q r π j).2.1

/-! ### The Shapley value -/

open Classical in
/-- **Topkis, p. 244**: a member `i` of `Q` is the last member of `Q` for the fraction `1 / |Q|` of
the `n!` permutations. -/
theorem claim_5_3_trading_last_fraction {Q : Finset ι} {i : ι} (hi : i ∈ Q) :
    ((Finset.univ.filter fun π : Fin (Fintype.card ι) ≃ ι => IsLastIn Q π i).card : ℝ) /
      (Fintype.card ι).factorial = 1 / Q.card := by
  have h1 := shapley_unanimity ⟨i, hi⟩ 1 i
  rw [ite_eq_left hi] at h1
  simp only [one_mul] at h1
  rw [← h1, claim_5_1_shapley_average]
  have h2 : ∀ π : Fin (Fintype.card ι) ≃ ι, greedy (fun S => unanimityGame Q S) π i =
      if IsLastIn Q π i then 1 else 0 := fun π => greedy_unanimity Q π i
  simp only [h2, Finset.sum_boole]
  ring

/-- **Topkis, p. 244** (Deng and Papadimitriou): the Shapley value of the trading game gives country
`i` the amount `∑ (r k / |Q k| : i ∈ Q k)`. -/
theorem claim_5_3_trading_shapley {Q : κ → Finset ι} (hQ : ∀ k, (Q k).Nonempty) (r : κ → ℝ)
    (i : ι) : shapley (tradingGame Q r) i =
      ∑ k ∈ Finset.univ.filter fun k => i ∈ Q k, r k / (Q k).card := by
  rw [funext (tradingGame_eq Q r), shapley_sum_games, Finset.sum_filter]
  exact Finset.sum_congr rfl fun k _ => shapley_unanimity (hQ k) (r k) i

/-- The equal division of each return is in the core of the trading game. -/
theorem claim_5_3_trading_shapley_core {Q : κ → Finset ι} {r : κ → ℝ} (hQ : ∀ k, (Q k).Nonempty)
    (hr : ∀ k, 0 ≤ r k) :
    (fun i => ∑ k ∈ Finset.univ.filter fun k => i ∈ Q k, r k / (Q k).card) ∈
      core (tradingGame Q r) := by
  rw [← funext (claim_5_3_trading_shapley hQ r)]
  exact theorem_5_2_1_c (claim_5_3_trading_convex hQ hr)

/-! ### Membership in the core as a minimum cut problem -/

/-- The nodes of the network: the sets `Q k`, the countries, and the source (`true`) and the sink
(`false`). -/
abbrev TradingNode (κ ι : Type*) : Type _ := κ ⊕ (ι ⊕ Bool)

omit [Fintype ι] in
/-- The capacities of the network for the payoff vector `y`. -/
def tradingCapacity (Q : κ → Finset ι) (r : κ → ℝ) (y : ι → ℝ) :
    TradingNode κ ι → TradingNode κ ι → ℝ
  | .inr (.inr true), .inl k => r k
  | .inl k, .inr (.inl i) => if i ∈ Q k then 1 + ∑ l, r l else 0
  | .inr (.inl i), .inr (.inr false) => y i
  | _, _ => 0

/-- A cut: a set of nodes with the source and without the sink. -/
def IsTradingCut (X : Finset (TradingNode κ ι)) : Prop :=
  Sum.inr (Sum.inr true) ∈ X ∧ Sum.inr (Sum.inr false) ∉ X

/-- The capacity of a set `X` of nodes: the capacity of all edges that leave `X`. -/
def tradingCutCapacity [DecidableEq κ] (Q : κ → Finset ι) (r : κ → ℝ) (y : ι → ℝ)
    (X : Finset (TradingNode κ ι)) : ℝ :=
  ∑ a ∈ X, ∑ b ∈ Xᶜ, tradingCapacity Q r y a b

omit [Fintype ι] in
/-- The capacities are not negative when the returns and the payoffs are not negative. -/
theorem tradingCapacity_nonneg {Q : κ → Finset ι} {r : κ → ℝ} {y : ι → ℝ} (hr : ∀ k, 0 ≤ r k)
    (hy : ∀ i, 0 ≤ y i) (a b : TradingNode κ ι) : 0 ≤ tradingCapacity Q r y a b := by
  have h : 0 ≤ ∑ l, r l := Finset.sum_nonneg fun l _ => hr l
  rcases a with k | i | _ | _ <;> rcases b with l | j | _ | _ <;> simp only [tradingCapacity] <;>
    first
    | exact le_rfl
    | exact hr _
    | exact hy _
    | (split_ifs <;> linarith)

/-- The capacity of a cut: the returns of the sets outside the cut, the edges from the sets in the
cut to countries outside it, and the payoffs of the countries in the cut. -/
theorem tradingCutCapacity_eq [DecidableEq κ] (Q : κ → Finset ι) (r : κ → ℝ) (y : ι → ℝ)
    {X : Finset (TradingNode κ ι)} (hX : IsTradingCut X) : tradingCutCapacity Q r y X =
      (∑ k, if Sum.inl k ∈ X then 0 else r k) +
        (∑ k, ∑ i, if Sum.inl k ∈ X ∧ Sum.inr (Sum.inl i) ∉ X ∧ i ∈ Q k then 1 + ∑ l, r l else 0) +
          ∑ i, if Sum.inr (Sum.inl i) ∈ X then y i else 0 := by
  have h1 : tradingCutCapacity Q r y X =
      ∑ a, if a ∈ X then ∑ b, if b ∈ X then 0 else tradingCapacity Q r y a b else 0 := by
    rw [tradingCutCapacity, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ X)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter (· ∈ X))
      fun b hb => ite_eq_left (Finset.mem_filter.1 hb).2, zero_add]
    refine Finset.sum_congr (by ext; simp) fun b hb => ?_
    rw [ite_eq_right (by simpa using hb)]
  rw [h1]
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, hX.1, hX.2, tradingCapacity, ↓reduceIte,
    ite_self, Finset.sum_const_zero, add_zero, zero_add]
  have h2 : ∀ k, (if Sum.inl k ∈ X then ∑ i, (if Sum.inr (Sum.inl i) ∈ X then 0 else
      if i ∈ Q k then 1 + ∑ l, r l else 0) else 0) =
      ∑ i, if Sum.inl k ∈ X ∧ Sum.inr (Sum.inl i) ∉ X ∧ i ∈ Q k then 1 + ∑ l, r l else 0 := by
    intro k
    by_cases hk : Sum.inl k ∈ X
    · rw [ite_eq_left hk]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : Sum.inr (Sum.inl i) ∈ X <;> simp [hk, hi]
    · simp [hk]
  rw [Finset.sum_congr rfl fun k _ => h2 k]
  ring

/-- **Topkis, p. 244** (Deng and Papadimitriou): membership in the core of the trading game is a
minimum cut problem. The payoff vector `y` is in the core if and only if it is not negative, adds up
to the sum of all returns, and in the network with the capacities `tradingCapacity Q r y` the cut
that consists of the source only is a minimum cut. -/
theorem claim_5_3_trading_min_cut [DecidableEq κ] {Q : κ → Finset ι} {r : κ → ℝ}
    (hr : ∀ k, 0 ≤ r k) (y : ι → ℝ) :
    y ∈ core (tradingGame Q r) ↔ (∀ i, 0 ≤ y i) ∧ ∑ i, y i = ∑ k, r k ∧
      ∀ X : Finset (TradingNode κ ι), IsTradingCut X →
        tradingCutCapacity Q r y {Sum.inr (Sum.inr true)} ≤ tradingCutCapacity Q r y X := by
  have hs : IsTradingCut ({Sum.inr (Sum.inr true)} : Finset (TradingNode κ ι)) := by
    simp [IsTradingCut]
  have hs' : tradingCutCapacity Q r y {Sum.inr (Sum.inr true)} = ∑ k, r k := by
    rw [tradingCutCapacity_eq Q r y hs]
    simp
  have hsplit : ∀ S : Finset ι,
      ∑ k, r k = tradingGame Q r S + ∑ k, if Q k ⊆ S then 0 else r k := fun S => by
    rw [tradingGame, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  rw [mem_core, tradingGame_univ, hs']
  constructor
  · rintro ⟨h1, h2⟩
    have h0 : ∀ i, 0 ≤ y i := fun i => by
      have h3 := h2 {i}
      rw [Finset.sum_singleton] at h3
      exact (Finset.sum_nonneg fun k _ => hr k).trans h3
    refine ⟨h0, h1, fun X hX => ?_⟩
    rw [tradingCutCapacity_eq Q r y hX]
    have hR : 0 ≤ ∑ l, r l := Finset.sum_nonneg fun l _ => hr l
    have p1 : 0 ≤ ∑ k, if Sum.inl k ∈ X then 0 else r k :=
      Finset.sum_nonneg fun k _ => by split_ifs <;> simp [hr k]
    have p2 : ∀ k i, 0 ≤ if Sum.inl k ∈ X ∧ Sum.inr (Sum.inl i) ∉ X ∧ i ∈ Q k then
        1 + ∑ l, r l else 0 := fun k i => by split_ifs <;> linarith
    have p2' : 0 ≤ ∑ k, ∑ i, if Sum.inl k ∈ X ∧ Sum.inr (Sum.inl i) ∉ X ∧ i ∈ Q k then
        1 + ∑ l, r l else 0 :=
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => p2 k i
    have p3 : 0 ≤ ∑ i, if Sum.inr (Sum.inl i) ∈ X then y i else 0 :=
      Finset.sum_nonneg fun i _ => by split_ifs <;> simp [h0 i]
    by_cases hbad : ∃ k i, Sum.inl k ∈ X ∧ Sum.inr (Sum.inl i) ∉ X ∧ i ∈ Q k
    · obtain ⟨k, i, hki⟩ := hbad
      have q1 := Finset.single_le_sum (fun i _ => p2 k i) (Finset.mem_univ i)
      have q2 := Finset.single_le_sum
        (fun k _ => Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => p2 k i) (Finset.mem_univ k)
      rw [ite_eq_left hki] at q1
      linarith
    · set S : Finset ι := Finset.univ.filter fun i => Sum.inr (Sum.inl i) ∈ X with hS
      have q1 : ∑ k, (if Q k ⊆ S then 0 else r k) ≤ ∑ k, if Sum.inl k ∈ X then 0 else r k := by
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases hk : Sum.inl k ∈ X
        · have : Q k ⊆ S := fun i hi => by
            rw [hS, Finset.mem_filter]
            refine ⟨Finset.mem_univ i, ?_⟩
            by_contra hiX
            exact hbad ⟨k, i, hk, hiX, hi⟩
          rw [ite_eq_left this, ite_eq_left hk]
        · rw [ite_eq_right hk]
          split_ifs
          · exact hr k
          · exact le_rfl
      have q2 := h2 S
      have q3 := hsplit S
      rw [hS, Finset.sum_filter, ← hS] at q2
      linarith
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h1, fun S => ?_⟩
    classical
    let X : Finset (TradingNode κ ι) := Finset.univ.filter fun a =>
      Sum.elim (fun k => Q k ⊆ S) (Sum.elim (fun i => i ∈ S) fun b => b = true) a
    have mk : ∀ k, Sum.inl k ∈ X ↔ Q k ⊆ S := fun k => by simp [X]
    have mi : ∀ i, Sum.inr (Sum.inl i) ∈ X ↔ i ∈ S := fun i => by simp [X]
    have hX : IsTradingCut X := by simp [IsTradingCut, X]
    have h3 := h2 X hX
    rw [tradingCutCapacity_eq Q r y hX] at h3
    have q2 : ∑ k, ∑ i, (if Sum.inl k ∈ X ∧ Sum.inr (Sum.inl i) ∉ X ∧ i ∈ Q k then
        1 + ∑ l, r l else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun i _ => ite_eq_right ?_
      rintro ⟨a, b, d⟩
      exact b ((mi i).2 ((mk k).1 a d))
    rw [q2] at h3
    simp only [mk, mi] at h3
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] at h3
    linarith [hsplit S]

/-! ### An instance -/

/-- An instance: three countries, with the return `6` for all three together and the return `2` for
the countries `0` and `1`. The Shapley value is `(3, 3, 2)`. -/
theorem claim_5_3_trading_instance :
    IsConvexGame (tradingGame (![{0, 1, 2}, {0, 1}] : Fin 2 → Finset (Fin 3)) ![6, 2]) ∧
      shapley (tradingGame (![{0, 1, 2}, {0, 1}] : Fin 2 → Finset (Fin 3)) ![6, 2]) =
        ![3, 3, 2] := by
  have hQ : ∀ k, ((![{0, 1, 2}, {0, 1}] : Fin 2 → Finset (Fin 3)) k).Nonempty := by decide
  refine ⟨claim_5_3_trading_convex hQ fun k => by fin_cases k <;> simp, funext fun i => ?_⟩
  have c1 : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
  have c2 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  rw [claim_5_3_trading_shapley hQ, Finset.sum_filter, Fin.sum_univ_two]
  fin_cases i <;> simp [c1] <;> norm_num

end Topkis.ConvexGames

set_option linter.style.longLine false
#print axioms Topkis.ConvexGames.IsCooperativeGame
#print axioms Topkis.ConvexGames.IsCooperativeGame.mk
#print axioms Topkis.ConvexGames.IsCooperativeGame.empty
#print axioms Topkis.ConvexGames.IsCooperativeGame.superadditive
#print axioms Topkis.ConvexGames.IsConvexGame
#print axioms Topkis.ConvexGames.IsConvexGame.mk
#print axioms Topkis.ConvexGames.IsConvexGame.empty
#print axioms Topkis.ConvexGames.IsConvexGame.supermodular
#print axioms Topkis.ConvexGames.AcceptableOn
#print axioms Topkis.ConvexGames.coreOn
#print axioms Topkis.ConvexGames.LargeCoreOn
#print axioms Topkis.ConvexGames.TotallyLargeCore
#print axioms Topkis.ConvexGames.core
#print axioms Topkis.ConvexGames.ahead
#print axioms Topkis.ConvexGames.greedy
#print axioms Topkis.ConvexGames.shapley
#print axioms Topkis.ConvexGames.IsTight
#print axioms Topkis.ConvexGames.mem_ahead
#print axioms Topkis.ConvexGames.ahead_zero
#print axioms Topkis.ConvexGames.ahead_card
#print axioms Topkis.ConvexGames.ahead_mono
#print axioms Topkis.ConvexGames.notMem_ahead
#print axioms Topkis.ConvexGames.ahead_succ
#print axioms Topkis.ConvexGames.card_ahead
#print axioms Topkis.ConvexGames.perm_ext_ahead
#print axioms Topkis.ConvexGames.ahead_eq_of_before
#print axioms Topkis.ConvexGames.exists_perm_monotone
#print axioms Topkis.ConvexGames.exists_perm_of_chain
#print axioms Topkis.ConvexGames.exists_perm_of_subset
#print axioms Topkis.ConvexGames.exists_perm_ahead_eq
#print axioms Topkis.ConvexGames.greedy_apply
#print axioms Topkis.ConvexGames.greedy_eq_marginal
#print axioms Topkis.ConvexGames.greedy_sum_ahead
#print axioms Topkis.ConvexGames.greedy_sum_univ
#print axioms Topkis.ConvexGames.greedy_add
#print axioms Topkis.ConvexGames.sum_ahead_eq
#print axioms Topkis.ConvexGames.exchange
#print axioms Topkis.ConvexGames.exchange_fst
#print axioms Topkis.ConvexGames.exchange_snd
#print axioms Topkis.ConvexGames.exchange_symm_of_ne
#print axioms Topkis.ConvexGames.ahead_exchange
#print axioms Topkis.ConvexGames.ahead_exchange_succ
#print axioms Topkis.ConvexGames.greedy_exchange_of_ne
#print axioms Topkis.ConvexGames.greedy_exchange_snd
#print axioms Topkis.ConvexGames.greedy_exchange_fst
#print axioms Topkis.ConvexGames.exchangeGain
#print axioms Topkis.ConvexGames.greedy_exchange_fst_eq
#print axioms Topkis.ConvexGames.greedy_exchange_snd_eq
#print axioms Topkis.ConvexGames.exchangeGain_nonneg
#print axioms Topkis.ConvexGames.claim_5_1_convex_iff_marginal
#print axioms Topkis.ConvexGames.claim_5_1_convex_superadditive
#print axioms Topkis.ConvexGames.convexGame_union_inter
#print axioms Topkis.ConvexGames.restrictGame
#print axioms Topkis.ConvexGames.claim_5_1_subgame
#print axioms Topkis.ConvexGames.claim_5_2_subgame_convex
#print axioms Topkis.ConvexGames.mem_core
#print axioms Topkis.ConvexGames.mem_coreOn_of_mem_core_restrict
#print axioms Topkis.ConvexGames.mem_core_restrict_of_mem_coreOn
#print axioms Topkis.ConvexGames.core_convex
#print axioms Topkis.ConvexGames.core_isClosed
#print axioms Topkis.ConvexGames.core_bounds
#print axioms Topkis.ConvexGames.core_isCompact
#print axioms Topkis.ConvexGames.claim_5_1_large_core
#print axioms Topkis.ConvexGames.claim_5_1_cost_game
#print axioms Topkis.ConvexGames.claim_5_1_cost_game_cooperative
#print axioms Topkis.ConvexGames.unanimityGame
#print axioms Topkis.ConvexGames.unanimityGame_isConvexGame
#print axioms Topkis.ConvexGames.squareGame
#print axioms Topkis.ConvexGames.squareGame_isConvexGame
#print axioms Topkis.ConvexGames.claim_5_1_cost_game_printed_false
#print axioms Topkis.ConvexGames.majorityGame
#print axioms Topkis.ConvexGames.claim_5_1_core_empty
#print axioms Topkis.ConvexGames.greedy_acceptable
#print axioms Topkis.ConvexGames.theorem_5_2_1_a
#print axioms Topkis.ConvexGames.theorem_5_2_1_b
#print axioms Topkis.ConvexGames.lemma_5_2_1_a
#print axioms Topkis.ConvexGames.greedy_sum_ahead_le
#print axioms Topkis.ConvexGames.lemma_5_2_1_b
#print axioms Topkis.ConvexGames.lemma_5_2_1_c_strict
#print axioms Topkis.ConvexGames.lemma_5_2_1_c
#print axioms Topkis.ConvexGames.claim_5_2_least_payoff
#print axioms Topkis.ConvexGames.strictSupermodularOn_finset_of_pair
#print axioms Topkis.ConvexGames.lemma_5_2_2
#print axioms Topkis.ConvexGames.abel_partial_sums
#print axioms Topkis.ConvexGames.perm_weighted_sum_nonneg
#print axioms Topkis.ConvexGames.core_weighted_max
#print axioms Topkis.ConvexGames.claim_5_2_linear_max
#print axioms Topkis.ConvexGames.lex_posSMulMono
#print axioms Topkis.ConvexGames.toLex_linear_eq
#print axioms Topkis.ConvexGames.claim_5_2_exists_lex_permutation
#print axioms Topkis.ConvexGames.theorem_5_2_2
#print axioms Topkis.ConvexGames.theorem_5_2_3
#print axioms Topkis.ConvexGames.theorem_5_2_3_iff
#print axioms Topkis.ConvexGames.IsShapleyRule
#print axioms Topkis.ConvexGames.IsShapleyRule.mk
#print axioms Topkis.ConvexGames.IsShapleyRule.symmetry
#print axioms Topkis.ConvexGames.IsShapleyRule.efficiency
#print axioms Topkis.ConvexGames.IsShapleyRule.null
#print axioms Topkis.ConvexGames.IsShapleyRule.aggregation
#print axioms Topkis.ConvexGames.shapleyWeight
#print axioms Topkis.ConvexGames.shapley_eq
#print axioms Topkis.ConvexGames.mem_powerset_erase
#print axioms Topkis.ConvexGames.shapley_sum
#print axioms Topkis.ConvexGames.shapley_isShapleyRule
#print axioms Topkis.ConvexGames.averageGreedy
#print axioms Topkis.ConvexGames.averageGreedy_eq
#print axioms Topkis.ConvexGames.claim_5_1_card_permutations
#print axioms Topkis.ConvexGames.ahead_trans
#print axioms Topkis.ConvexGames.averageGreedy_isShapleyRule
#print axioms Topkis.ConvexGames.unanimityGame_of_card_le
#print axioms Topkis.ConvexGames.exists_unanimity_combination
#print axioms Topkis.ConvexGames.shapleyRule_unanimity
#print axioms Topkis.ConvexGames.shapleyRule_unique
#print axioms Topkis.ConvexGames.claim_5_1_shapley_unique
#print axioms Topkis.ConvexGames.claim_5_1_shapley_unique_convex
#print axioms Topkis.ConvexGames.claim_5_1_shapley_average
#print axioms Topkis.ConvexGames.claim_5_1_shapley_weights
#print axioms Topkis.ConvexGames.claim_5_1_shapley_feasible
#print axioms Topkis.ConvexGames.theorem_5_2_1_c
#print axioms Topkis.ConvexGames.marketGame
#print axioms Topkis.ConvexGames.claim_5_1_shapley_not_in_core
#print axioms Topkis.ConvexGames.eq_of_sum_ahead_eq
#print axioms Topkis.ConvexGames.greedy_mem_extremePoints
#print axioms Topkis.ConvexGames.convexHull_eq_of_linear_max
#print axioms Topkis.ConvexGames.convexHull_greedy
#print axioms Topkis.ConvexGames.theorem_5_2_4_a
#print axioms Topkis.ConvexGames.ncard_univ_permutations
#print axioms Topkis.ConvexGames.claim_5_2_extreme_count
#print axioms Topkis.ConvexGames.claim_5_2_extreme_count_eq_iff
#print axioms Topkis.ConvexGames.core_affineIndependent_combination
#print axioms Topkis.ConvexGames.greedy_combination_mem_core
#print axioms Topkis.ConvexGames.theorem_5_2_4_b
#print axioms Topkis.ConvexGames.theorem_5_2_4_b_sharp
#print axioms Topkis.ConvexGames.epsGame
#print axioms Topkis.ConvexGames.epsCore
#print axioms Topkis.ConvexGames.IsInteriorSupermodular
#print axioms Topkis.ConvexGames.IsInteriorSupermodular.mk
#print axioms Topkis.ConvexGames.IsInteriorSupermodular.empty
#print axioms Topkis.ConvexGames.IsInteriorSupermodular.univ
#print axioms Topkis.ConvexGames.IsInteriorSupermodular.supermodular
#print axioms Topkis.ConvexGames.claim_5_2_epsCore_payoff
#print axioms Topkis.ConvexGames.bottomDiff
#print axioms Topkis.ConvexGames.topDiff
#print axioms Topkis.ConvexGames.epsOne
#print axioms Topkis.ConvexGames.epsTwo
#print axioms Topkis.ConvexGames.finite_iInf_attained
#print axioms Topkis.ConvexGames.epsOne_attained
#print axioms Topkis.ConvexGames.epsTwo_attained
#print axioms Topkis.ConvexGames.eps_bound_iff
#print axioms Topkis.ConvexGames.bottomDiff_nonneg
#print axioms Topkis.ConvexGames.topDiff_sets
#print axioms Topkis.ConvexGames.topDiff_nonneg
#print axioms Topkis.ConvexGames.IsInteriorSupermodular.pair
#print axioms Topkis.ConvexGames.theorem_5_2_5
#print axioms Topkis.ConvexGames.theorem_5_2_5_convexGame
#print axioms Topkis.ConvexGames.claim_5_2_largest_epsilon
#print axioms Topkis.ConvexGames.claim_5_2_epsCore_extremePoints
#print axioms Topkis.ConvexGames.claim_5_2_epsCore_above
#print axioms Topkis.ConvexGames.interiorGame
#print axioms Topkis.ConvexGames.interiorGame_isInteriorSupermodular
#print axioms Topkis.ConvexGames.claim_5_2_interior_one
#print axioms Topkis.ConvexGames.claim_5_2_interior_card
#print axioms Topkis.ConvexGames.pairGame
#print axioms Topkis.ConvexGames.claim_5_2_negative_epsilon
#print axioms Topkis.ConvexGames.claim_5_2_epsGame_not_cooperative
#print axioms Topkis.ConvexGames.convexGame_largeCore
#print axioms Topkis.ConvexGames.theorem_5_2_6_large
#print axioms Topkis.ConvexGames.exists_acceptable_extension
#print axioms Topkis.ConvexGames.theorem_5_2_6_convex
#print axioms Topkis.ConvexGames.theorem_5_2_6
#print axioms Topkis.ConvexGames.IsComplementaryParameter
#print axioms Topkis.ConvexGames.claim_5_2_complementary_iff
#print axioms Topkis.ConvexGames.claim_5_2_complementary_marginal_iff
#print axioms Topkis.ConvexGames.complementaryParameter_instance
#print axioms Topkis.ConvexGames.theorem_5_2_7_a
#print axioms Topkis.ConvexGames.theorem_5_2_7_b
#print axioms Topkis.ConvexGames.permutationWeights
#print axioms Topkis.ConvexGames.permutationWeights_convex
#print axioms Topkis.ConvexGames.greedyCombination
#print axioms Topkis.ConvexGames.greedyCombination_apply
#print axioms Topkis.ConvexGames.theorem_5_2_7_c_onto
#print axioms Topkis.ConvexGames.theorem_5_2_7_c_monotone
#print axioms Topkis.ConvexGames.theorem_5_2_7_c
#print axioms Topkis.ConvexGames.claim_5_2_core_selection
#print axioms Topkis.ConvexGames.claim_5_2_core_comparison
#print axioms Topkis.ConvexGames.IsPopulationMonotonic
#print axioms Topkis.ConvexGames.claim_5_2_populationMonotonic_core
#print axioms Topkis.ConvexGames.theorem_5_2_8_a
#print axioms Topkis.ConvexGames.shapleyOn
#print axioms Topkis.ConvexGames.shapleyOn_univ
#print axioms Topkis.ConvexGames.shapleyWeight_split
#print axioms Topkis.ConvexGames.shapleyOn_insert
#print axioms Topkis.ConvexGames.card_lt_of_mem_powerset_erase
#print axioms Topkis.ConvexGames.shapleyOn_le_insert
#print axioms Topkis.ConvexGames.shapleyOn_union_of_null
#print axioms Topkis.ConvexGames.shapleyOn_eq_shapley_restrict
#print axioms Topkis.ConvexGames.theorem_5_2_8_b
#print axioms Topkis.ConvexGames.IsPolymatroidRank
#print axioms Topkis.ConvexGames.IsPolymatroidRank.mk
#print axioms Topkis.ConvexGames.IsPolymatroidRank.empty
#print axioms Topkis.ConvexGames.IsPolymatroidRank.monotone
#print axioms Topkis.ConvexGames.IsPolymatroidRank.submodular
#print axioms Topkis.ConvexGames.polymatroid
#print axioms Topkis.ConvexGames.polymatroidBase
#print axioms Topkis.ConvexGames.isPolymatroidRank_instance
#print axioms Topkis.ConvexGames.dualGame
#print axioms Topkis.ConvexGames.dualGame_dualGame
#print axioms Topkis.ConvexGames.claim_5_1_base_eq_core
#print axioms Topkis.ConvexGames.claim_5_1_core_eq_base
#print axioms Topkis.ConvexGames.claim_5_1_core_translate
#print axioms Topkis.ConvexGames.truncatedGreedy
#print axioms Topkis.ConvexGames.greedy_nonneg
#print axioms Topkis.ConvexGames.greedy_sum_le
#print axioms Topkis.ConvexGames.truncatedGreedy_mem
#print axioms Topkis.ConvexGames.greedy_mem_polymatroidBase
#print axioms Topkis.ConvexGames.polymatroid_weighted_max
#print axioms Topkis.ConvexGames.exists_perm_truncation
#print axioms Topkis.ConvexGames.claim_5_2_polymatroid_linear_max
#print axioms Topkis.ConvexGames.claim_5_2_polymatroid_lex_max
#print axioms Topkis.ConvexGames.polymatroid_convex
#print axioms Topkis.ConvexGames.truncatedGreedy_mem_extremePoints
#print axioms Topkis.ConvexGames.claim_5_2_polymatroid_extremePoints
#print axioms Topkis.ConvexGames.claim_5_2_polymatroid_converse
#print axioms Topkis.ConvexGames.excess
#print axioms Topkis.ConvexGames.claim_5_2_excess_supermodular
#print axioms Topkis.ConvexGames.claim_5_2_core_iff_max_excess
#print axioms Topkis.ConvexGames.claim_5_2_not_mem_core_iff
#print axioms Topkis.ConvexGames.claim_5_2_constraint_count
#print axioms Topkis.ConvexGames.isTight_empty
#print axioms Topkis.ConvexGames.isTight_univ
#print axioms Topkis.ConvexGames.claim_5_2_tight_iff_max
#print axioms Topkis.ConvexGames.isTight_union_inter
#print axioms Topkis.ConvexGames.claim_5_2_tight_sublattice
#print axioms Topkis.ConvexGames.isTight_biUnion
#print axioms Topkis.ConvexGames.innerSet
#print axioms Topkis.ConvexGames.subset_innerSet
#print axioms Topkis.ConvexGames.innerSet_subset
#print axioms Topkis.ConvexGames.innerSet_mem
#print axioms Topkis.ConvexGames.sublatticeGame
#print axioms Topkis.ConvexGames.sublatticeGame_isGreatest
#print axioms Topkis.ConvexGames.claim_5_2_tight_converse
#print axioms Topkis.ConvexGames.tightHull
#print axioms Topkis.ConvexGames.mem_tightHull
#print axioms Topkis.ConvexGames.claim_5_2_self_mem_of_nonempty
#print axioms Topkis.ConvexGames.claim_5_2_self_mem
#print axioms Topkis.ConvexGames.tightHull_subset
#print axioms Topkis.ConvexGames.claim_5_2_tightHull_tight
#print axioms Topkis.ConvexGames.TightLE
#print axioms Topkis.ConvexGames.claim_5_2_tightLE_iff
#print axioms Topkis.ConvexGames.tightLE_iff_mem
#print axioms Topkis.ConvexGames.tightLE_iff_forall
#print axioms Topkis.ConvexGames.claim_5_2_tightLE_preorder
#print axioms Topkis.ConvexGames.isTight_iff_closed
#print axioms Topkis.ConvexGames.tightCovers
#print axioms Topkis.ConvexGames.mem_tightCovers
#print axioms Topkis.ConvexGames.claim_5_2_covers_iff
#print axioms Topkis.ConvexGames.transfer
#print axioms Topkis.ConvexGames.sum_transfer
#print axioms Topkis.ConvexGames.transfer_fst
#print axioms Topkis.ConvexGames.transfer_snd
#print axioms Topkis.ConvexGames.transfer_of_ne
#print axioms Topkis.ConvexGames.transfer_linear
#print axioms Topkis.ConvexGames.exists_pos_le_of_finite
#print axioms Topkis.ConvexGames.core_transfer
#print axioms Topkis.ConvexGames.claim_5_2_covers_printed_false
#print axioms Topkis.ConvexGames.IsCompatible
#print axioms Topkis.ConvexGames.isCompatible_iff
#print axioms Topkis.ConvexGames.exists_compatible_monotone
#print axioms Topkis.ConvexGames.claim_5_2_exists_compatible
#print axioms Topkis.ConvexGames.claim_5_2_compatible_iff_minimal
#print axioms Topkis.ConvexGames.swapPlayers
#print axioms Topkis.ConvexGames.swapPlayers_eq_exchange
#print axioms Topkis.ConvexGames.exchange_exchange
#print axioms Topkis.ConvexGames.exchange_symm_lt_iff
#print axioms Topkis.ConvexGames.greedy_exchange_eq_transfer
#print axioms Topkis.ConvexGames.claim_5_2_swap_payoffs
#print axioms Topkis.ConvexGames.isTight_ahead
#print axioms Topkis.ConvexGames.eq_greedy_of_tight
#print axioms Topkis.ConvexGames.greedy_tightLE_pos
#print axioms Topkis.ConvexGames.theorem_5_2_9_d
#print axioms Topkis.ConvexGames.theorem_5_2_9_a
#print axioms Topkis.ConvexGames.eq_greedy_of_compatible
#print axioms Topkis.ConvexGames.theorem_5_2_9_b
#print axioms Topkis.ConvexGames.theorem_5_2_9_c
#print axioms Topkis.ConvexGames.theorem_5_2_9_cd
#print axioms Topkis.ConvexGames.theorem_5_2_9_e
#print axioms Topkis.ConvexGames.perm_eq_of_symm_lt
#print axioms Topkis.ConvexGames.compatible_unique
#print axioms Topkis.ConvexGames.theorem_5_2_9_f
#print axioms Topkis.ConvexGames.greedy_extreme
#print axioms Topkis.ConvexGames.exists_greedy_eq
#print axioms Topkis.ConvexGames.claim_5_2_cover_permutation
#print axioms Topkis.ConvexGames.cover_of_consecutive
#print axioms Topkis.ConvexGames.exchangeGain_pos_iff
#print axioms Topkis.ConvexGames.tightLE_of_transfer
#print axioms Topkis.ConvexGames.transfer_not_between
#print axioms Topkis.ConvexGames.transfer_extreme_unique
#print axioms Topkis.ConvexGames.transfer_neg
#print axioms Topkis.ConvexGames.transfer_transfer
#print axioms Topkis.ConvexGames.eq_transfer_of_two
#print axioms Topkis.ConvexGames.claim_5_2_two_components_permutation
#print axioms Topkis.ConvexGames.claim_5_2_two_components
#print axioms Topkis.ConvexGames.le_of_max_of_tightLE
#print axioms Topkis.ConvexGames.exists_sorted_perm_of_max
#print axioms Topkis.ConvexGames.theorem_5_2_10
#print axioms Topkis.ConvexGames.AlgState
#print axioms Topkis.ConvexGames.AlgState.mk
#print axioms Topkis.ConvexGames.AlgState.perm
#print axioms Topkis.ConvexGames.AlgState.sets
#print axioms Topkis.ConvexGames.AlgState.inner
#print axioms Topkis.ConvexGames.AlgState.stopped
#print axioms Topkis.ConvexGames.AlgState.countB
#print axioms Topkis.ConvexGames.AlgState.countC
#print axioms Topkis.ConvexGames.AlgState.countD
#print axioms Topkis.ConvexGames.algStart
#print axioms Topkis.ConvexGames.algRemove
#print axioms Topkis.ConvexGames.algStep
#print axioms Topkis.ConvexGames.IsAdmissibleChoice
#print axioms Topkis.ConvexGames.exists_admissibleChoice
#print axioms Topkis.ConvexGames.algReduce
#print axioms Topkis.ConvexGames.algSets
#print axioms Topkis.ConvexGames.algOuter
#print axioms Topkis.ConvexGames.algStep_inner
#print axioms Topkis.ConvexGames.algStep_outer
#print axioms Topkis.ConvexGames.TightList
#print axioms Topkis.ConvexGames.algorithm_terminates
#print axioms Topkis.ConvexGames.algReduce_eq_tightHull
#print axioms Topkis.ConvexGames.algSets_eq_map
#print axioms Topkis.ConvexGames.exists_perm_of_list
#print axioms Topkis.ConvexGames.greedy_of_tightList
#print axioms Topkis.ConvexGames.not_extreme_of_tight_maximal
#print axioms Topkis.ConvexGames.theorem_5_2_11_terminates
#print axioms Topkis.ConvexGames.algStep_iterate_of_stopped
#print axioms Topkis.ConvexGames.algorithm_final_unique
#print axioms Topkis.ConvexGames.theorem_5_2_11
#print axioms Topkis.ConvexGames.claim_5_2_step_b_count
#print axioms Topkis.ConvexGames.claim_5_2_step_b_printed_false
#print axioms Topkis.ConvexGames.claim_5_2_not_extreme_certificate
#print axioms Topkis.ConvexGames.claim_5_2_extreme_certificate
#print axioms Topkis.ConvexGames.IsAdjacent
#print axioms Topkis.ConvexGames.isAdjacent_symm
#print axioms Topkis.ConvexGames.mem_segment_of_line
#print axioms Topkis.ConvexGames.isAdjacent_of_line
#print axioms Topkis.ConvexGames.isAdjacent_iff_isExtreme
#print axioms Topkis.ConvexGames.isAdjacent_midpoint
#print axioms Topkis.ConvexGames.polyhedron
#print axioms Topkis.ConvexGames.commonTight
#print axioms Topkis.ConvexGames.isAdjacent_iff_orthogonal
#print axioms Topkis.ConvexGames.claim_5_2_adjacent_iff_rank
#print axioms Topkis.ConvexGames.coreCoeff
#print axioms Topkis.ConvexGames.coreConst
#print axioms Topkis.ConvexGames.coreCoeff_sum
#print axioms Topkis.ConvexGames.coreCoeff_sum_none
#print axioms Topkis.ConvexGames.core_eq_polyhedron
#print axioms Topkis.ConvexGames.claim_5_2_core_adjacent_iff_rank
#print axioms Topkis.ConvexGames.isTight_of_openSegment
#print axioms Topkis.ConvexGames.isTight_of_segment
#print axioms Topkis.ConvexGames.coverStep
#print axioms Topkis.ConvexGames.cover_adjacent
#print axioms Topkis.ConvexGames.adjacent_direction
#print axioms Topkis.ConvexGames.cover_of_adjacent
#print axioms Topkis.ConvexGames.theorem_5_2_12_step
#print axioms Topkis.ConvexGames.theorem_5_2_12
#print axioms Topkis.ConvexGames.card_le_of_asymm
#print axioms Topkis.ConvexGames.coverPairs
#print axioms Topkis.ConvexGames.mem_coverPairs
#print axioms Topkis.ConvexGames.claim_5_2_adjacent_count
#print axioms Topkis.ConvexGames.claim_5_2_adjacent_le
#print axioms Topkis.ConvexGames.claim_5_2_adjacent_le_sharp
#print axioms Topkis.ConvexGames.claim_5_2_adjacent_sharp_attained
#print axioms Topkis.ConvexGames.consecutive_cover_of_strict
#print axioms Topkis.ConvexGames.claim_5_2_adjacent_strict
#print axioms Topkis.ConvexGames.claim_5_2_exchange_adjacent
#print axioms Topkis.ConvexGames.exchange_of_adjacent
#print axioms Topkis.ConvexGames.IsPath
#print axioms Topkis.ConvexGames.pathDistance
#print axioms Topkis.ConvexGames.pathDiameter
#print axioms Topkis.ConvexGames.IsIncreasingPath
#print axioms Topkis.ConvexGames.IsStrictPath
#print axioms Topkis.ConvexGames.pathDistance_attained
#print axioms Topkis.ConvexGames.consPath
#print axioms Topkis.ConvexGames.isPath_cons
#print axioms Topkis.ConvexGames.isPath_of_le
#print axioms Topkis.ConvexGames.exists_descent
#print axioms Topkis.ConvexGames.invPairs
#print axioms Topkis.ConvexGames.mem_invPairs
#print axioms Topkis.ConvexGames.card_invPairs_le
#print axioms Topkis.ConvexGames.invPairs_exchange
#print axioms Topkis.ConvexGames.invPairs_exchange_le
#print axioms Topkis.ConvexGames.invPairs_eq_empty
#print axioms Topkis.ConvexGames.card_invPairs_eq
#print axioms Topkis.ConvexGames.greedy_exchange_value
#print axioms Topkis.ConvexGames.claim_5_2_distinct_strict
#print axioms Topkis.ConvexGames.claim_5_2_distinct_unique
#print axioms Topkis.ConvexGames.valueRank
#print axioms Topkis.ConvexGames.valueRank_lt
#print axioms Topkis.ConvexGames.valueRank_lt_card
#print axioms Topkis.ConvexGames.claim_5_2_integer_extreme
#print axioms Topkis.ConvexGames.claim_5_2_rank_path_iff
#print axioms Topkis.ConvexGames.theorem_5_2_13_a
#print axioms Topkis.ConvexGames.theorem_5_2_13_a_instance
#print axioms Topkis.ConvexGames.perm_eq_of_monotone
#print axioms Topkis.ConvexGames.exists_path_of_inversions
#print axioms Topkis.ConvexGames.theorem_5_2_13_b
#print axioms Topkis.ConvexGames.claim_5_2_distinct_path
#print axioms Topkis.ConvexGames.strict_step
#print axioms Topkis.ConvexGames.strictPath_inversions
#print axioms Topkis.ConvexGames.theorem_5_2_13_c_le
#print axioms Topkis.ConvexGames.theorem_5_2_13_c_eq
#print axioms Topkis.ConvexGames.claim_5_2_core_connected
#print axioms Topkis.ConvexGames.pathDistance_greedy_le
#print axioms Topkis.ConvexGames.pathDistance_core_le
#print axioms Topkis.ConvexGames.theorem_5_2_13_d_attained
#print axioms Topkis.ConvexGames.theorem_5_2_13_d_le
#print axioms Topkis.ConvexGames.path_inversions_le
#print axioms Topkis.ConvexGames.claim_5_2_distance_strict
#print axioms Topkis.ConvexGames.claim_5_2_distance_reversed
#print axioms Topkis.ConvexGames.theorem_5_2_13_d_eq
#print axioms Topkis.ConvexGames.theorem_5_2_13_d_instance
#print axioms Topkis.ConvexGames.claim_5_2_no_strict_path
#print axioms Topkis.ConvexGames.claim_5_2_no_strict_path_instance
#print axioms Topkis.ConvexGames.shapley_sum_games
#print axioms Topkis.ConvexGames.shapley_add_games
#print axioms Topkis.ConvexGames.shapley_neg_game
#print axioms Topkis.ConvexGames.shapley_additive
#print axioms Topkis.ConvexGames.shapley_unanimity
#print axioms Topkis.ConvexGames.shapley_meeting
#print axioms Topkis.ConvexGames.monopolyGame
#print axioms Topkis.ConvexGames.IsStableRevenue
#print axioms Topkis.ConvexGames.IsStableRevenue.mk
#print axioms Topkis.ConvexGames.IsStableRevenue.total
#print axioms Topkis.ConvexGames.IsStableRevenue.stable
#print axioms Topkis.ConvexGames.claim_5_3_revenues_core
#print axioms Topkis.ConvexGames.consumption_split
#print axioms Topkis.ConvexGames.consumption_union
#print axioms Topkis.ConvexGames.consumption_disjoint
#print axioms Topkis.ConvexGames.claim_5_3_consumption_lattice
#print axioms Topkis.ConvexGames.monopolyGame_supermodular
#print axioms Topkis.ConvexGames.theorem_5_3_1_a
#print axioms Topkis.ConvexGames.theorem_5_3_1_b
#print axioms Topkis.ConvexGames.claim_5_3_stable_revenues
#print axioms Topkis.ConvexGames.squareCost_weak
#print axioms Topkis.ConvexGames.theorem_5_3_1_a_instance
#print axioms Topkis.ConvexGames.theorem_5_3_1_a_disjoint_needed
#print axioms Topkis.ConvexGames.theorem_5_3_1_b_instance
#print axioms Topkis.ConvexGames.additional_cost_ratio_le
#print axioms Topkis.ConvexGames.sum_single_eq_piecewise
#print axioms Topkis.ConvexGames.claim_5_3_greedy_prices
#print axioms Topkis.ConvexGames.claim_5_3_supportable
#print axioms Topkis.ConvexGames.IsSurplusSolution
#print axioms Topkis.ConvexGames.IsSurplusSolution.mk
#print axioms Topkis.ConvexGames.IsSurplusSolution.feasible
#print axioms Topkis.ConvexGames.IsSurplusSolution.individual
#print axioms Topkis.ConvexGames.surplusGame
#print axioms Topkis.ConvexGames.surplusGame_eq
#print axioms Topkis.ConvexGames.claim_5_3_surplus_convex
#print axioms Topkis.ConvexGames.claim_5_3_surplus_convex_iff
#print axioms Topkis.ConvexGames.claim_5_3_surplus_one_agent
#print axioms Topkis.ConvexGames.claim_5_3_surplus_convex_iff_printed_false
#print axioms Topkis.ConvexGames.claim_5_3_surplus_core
#print axioms Topkis.ConvexGames.surplusTo
#print axioms Topkis.ConvexGames.surplusTo_eq
#print axioms Topkis.ConvexGames.lastPlayer
#print axioms Topkis.ConvexGames.claim_5_3_surplus_greedy
#print axioms Topkis.ConvexGames.claim_5_3_surplus_permutations
#print axioms Topkis.ConvexGames.exists_lastPlayer_eq
#print axioms Topkis.ConvexGames.surplusTo_injective
#print axioms Topkis.ConvexGames.claim_5_3_surplus_extremePoints
#print axioms Topkis.ConvexGames.claim_5_3_surplus_shapley
#print axioms Topkis.ConvexGames.surplusShare
#print axioms Topkis.ConvexGames.claim_5_3_surplusShare_eq
#print axioms Topkis.ConvexGames.claim_5_3_surplusShare_iff
#print axioms Topkis.ConvexGames.claim_5_3_surplusShare_special
#print axioms Topkis.ConvexGames.IsMonotonicSurplusSolution
#print axioms Topkis.ConvexGames.IsMonotonicSurplusSolution.mk
#print axioms Topkis.ConvexGames.IsMonotonicSurplusSolution.solution
#print axioms Topkis.ConvexGames.IsMonotonicSurplusSolution.monotone
#print axioms Topkis.ConvexGames.IsMonotonicSurplusData
#print axioms Topkis.ConvexGames.IsMonotonicSurplusData.mk
#print axioms Topkis.ConvexGames.IsMonotonicSurplusData.surplus
#print axioms Topkis.ConvexGames.IsMonotonicSurplusData.return_mono
#print axioms Topkis.ConvexGames.IsMonotonicSurplusData.residual_mono
#print axioms Topkis.ConvexGames.monotonicSurplusData_instance
#print axioms Topkis.ConvexGames.claim_5_3_surplus_complementary
#print axioms Topkis.ConvexGames.claim_5_3_surplus_complementary_iff
#print axioms Topkis.ConvexGames.claim_5_3_surplus_complementary_one_agent
#print axioms Topkis.ConvexGames.claim_5_3_surplus_extreme_monotone
#print axioms Topkis.ConvexGames.claim_5_3_surplus_shapley_monotone
#print axioms Topkis.ConvexGames.claim_5_3_surplus_shares
#print axioms Topkis.ConvexGames.runwayCost
#print axioms Topkis.ConvexGames.runwayCost_empty
#print axioms Topkis.ConvexGames.le_runwayCost
#print axioms Topkis.ConvexGames.exists_runwayCost
#print axioms Topkis.ConvexGames.neg_runwayCost
#print axioms Topkis.ConvexGames.claim_5_3_runway_submodular
#print axioms Topkis.ConvexGames.claim_5_3_landing_convex
#print axioms Topkis.ConvexGames.claim_5_3_landing_convex_iff
#print axioms Topkis.ConvexGames.netProfitGame
#print axioms Topkis.ConvexGames.claim_5_3_netProfit_convex
#print axioms Topkis.ConvexGames.IsLandingFee
#print axioms Topkis.ConvexGames.IsLandingFee.mk
#print axioms Topkis.ConvexGames.IsLandingFee.total
#print axioms Topkis.ConvexGames.IsLandingFee.separate
#print axioms Topkis.ConvexGames.claim_5_3_landing_core
#print axioms Topkis.ConvexGames.claim_5_3_netProfit_core
#print axioms Topkis.ConvexGames.claim_5_3_landing_extremePoints
#print axioms Topkis.ConvexGames.claim_5_3_landing_average
#print axioms Topkis.ConvexGames.claim_5_3_landing_shapley_fee
#print axioms Topkis.ConvexGames.IsRunwayLevels
#print axioms Topkis.ConvexGames.IsRunwayLevels.mk
#print axioms Topkis.ConvexGames.IsRunwayLevels.zero
#print axioms Topkis.ConvexGames.IsRunwayLevels.step
#print axioms Topkis.ConvexGames.IsRunwayLevels.attained
#print axioms Topkis.ConvexGames.IsRunwayLevels.complete
#print axioms Topkis.ConvexGames.IsRunwayLevels.lt
#print axioms Topkis.ConvexGames.IsRunwayLevels.le_iff
#print axioms Topkis.ConvexGames.IsRunwayLevels.pos
#print axioms Topkis.ConvexGames.claim_5_3_runwayLevels_exist
#print axioms Topkis.ConvexGames.flightClass
#print axioms Topkis.ConvexGames.claim_5_3_flightClass_partition
#print axioms Topkis.ConvexGames.flightsFrom
#print axioms Topkis.ConvexGames.mem_flightsFrom
#print axioms Topkis.ConvexGames.levelCost
#print axioms Topkis.ConvexGames.sum_level_steps
#print axioms Topkis.ConvexGames.filter_levels
#print axioms Topkis.ConvexGames.claim_5_3_runway_sum_levels
#print axioms Topkis.ConvexGames.claim_5_3_level_convex
#print axioms Topkis.ConvexGames.claim_5_3_level_shapley
#print axioms Topkis.ConvexGames.claim_5_3_landing_shapley
#print axioms Topkis.ConvexGames.claim_5_3_flightsFrom_one
#print axioms Topkis.ConvexGames.claim_5_3_netProfit_shapley
#print axioms Topkis.ConvexGames.claim_5_3_landing_instance
#print axioms Topkis.ConvexGames.tradingGame
#print axioms Topkis.ConvexGames.tradingGame_eq
#print axioms Topkis.ConvexGames.claim_5_3_trading_convex
#print axioms Topkis.ConvexGames.claim_5_3_trading_selection
#print axioms Topkis.ConvexGames.tradingGame_univ
#print axioms Topkis.ConvexGames.IsLastIn
#print axioms Topkis.ConvexGames.isLastIn_iff
#print axioms Topkis.ConvexGames.greedy_unanimity
#print axioms Topkis.ConvexGames.claim_5_3_trading_greedy
#print axioms Topkis.ConvexGames.claim_5_3_trading_extremePoints
#print axioms Topkis.ConvexGames.claim_5_3_trading_last_fraction
#print axioms Topkis.ConvexGames.claim_5_3_trading_shapley
#print axioms Topkis.ConvexGames.claim_5_3_trading_shapley_core
#print axioms Topkis.ConvexGames.TradingNode
#print axioms Topkis.ConvexGames.tradingCapacity
#print axioms Topkis.ConvexGames.IsTradingCut
#print axioms Topkis.ConvexGames.tradingCutCapacity
#print axioms Topkis.ConvexGames.tradingCapacity_nonneg
#print axioms Topkis.ConvexGames.tradingCutCapacity_eq
#print axioms Topkis.ConvexGames.claim_5_3_trading_min_cut
#print axioms Topkis.ConvexGames.claim_5_3_trading_instance
