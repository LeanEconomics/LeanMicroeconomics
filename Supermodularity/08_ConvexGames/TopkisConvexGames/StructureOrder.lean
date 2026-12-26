/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisConvexGames.CoreExtremePoints
import TopkisConvexGames.StructureTight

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
