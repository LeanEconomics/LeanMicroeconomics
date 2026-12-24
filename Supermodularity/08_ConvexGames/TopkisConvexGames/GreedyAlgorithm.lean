/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Data.Fin.Tuple.Sort
import TopkisSupermodularFunctions.SetFunctions
import TopkisConvexGames.Definitions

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
