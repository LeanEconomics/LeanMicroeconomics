/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisConvexGames.AdjacentCore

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
