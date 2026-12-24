/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Algebra.Order.Module.Defs
import Mathlib.Algebra.Order.Module.Synonym
import TopkisConvexGames.CoreBasics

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
