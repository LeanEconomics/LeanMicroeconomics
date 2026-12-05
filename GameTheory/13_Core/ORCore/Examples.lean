/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORCore.Basic
import MWGCoreFoundations.ShapleyExamples

/-!
# Examples of the core (O&R, §13.2, pp. 259–260)

The examples of §13.2 with their cores computed exactly (as explicit sets of payoff profiles;
a profile is `x : U → ℝ` and only its values on `N` matter).

* Example 259.1 (three-player majority game with pair worth `α`): the core is described by
  nonnegativity, efficiency and the pair constraints (`example_259_1_a`); it is nonempty iff
  `α ≤ 2/3` (`example_259_1_b`). Both hold for every real `α` (the book takes `α ∈ [0,1]`).
* Example 259.2 (treasure): `|N| ≥ 4` even gives the single profile `(1/2, …, 1/2)`
  (`example_259_2_a`); `|N| ≥ 3` odd gives an empty core (`example_259_2_b`).
* Exercise 259.3 (production economy), in a reusable form: output `f : ℕ → ℝ` of `m` workers
  with nonincreasing increments (discrete concavity) — monotonicity and `f(0) = 0` are not
  needed (`exercise_259_3`); the book's statement for a concave `f : ℝ → ℝ`
  (`exercise_259_3_concave`). The interpretation is verbal.
* Example 260.1 (market for an indivisible good): `|B| > |L|` gives the single profile
  "sellers 1, buyers 0" (`example_260_1`); the book's proof picks a worst-off seller, so the
  case `L = ∅` is treated separately. Instance: MWG's glove game (`example_260_1_glove`,
  through `TUGame.core_eq_tuCore_of_N_univ` and MWG's `example_18_AA_7_core`).
* Exercise 260.2: `|B| = |L|` gives the profiles "every seller `t`, every buyer `1 - t`",
  `t ∈ [0,1]` (`exercise_260_2`); the interpretation (any common price) is verbal.
* Example 260.3 (majority game): the core is empty (`example_260_3`); the argument needs only
  `|N| ≥ 2` (`majorityGame_core_eq_empty`).
-/

namespace OR.Core

open MWG.CoreFoundations

/-! ### Generic facts about the core used below -/

/-- In the core every subset `S ⊆ N` (empty or not) receives at least its worth. -/
theorem TUGame.worth_le_sum_of_mem_core {U : Type*} {G : TUGame U} {x : U → ℝ}
    (hx : x ∈ G.core) {S : Finset U} (hS : S ⊆ G.N) : G.v S ≤ ∑ i ∈ S, x i := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [G.v_empty]
  · exact ((G.mem_core_iff x).1 hx).2 S ⟨hne, hS⟩

/-- Core membership depends only on the payoffs of the players in `N`. -/
theorem TUGame.mem_core_congr {U : Type*} (G : TUGame U) {x y : U → ℝ}
    (h : ∀ i ∈ G.N, x i = y i) : x ∈ G.core ↔ y ∈ G.core := by
  have hs : ∀ S, S ⊆ G.N → ∑ i ∈ S, x i = ∑ i ∈ S, y i :=
    fun S hS => Finset.sum_congr rfl fun i hi => h i (hS hi)
  rw [G.mem_core_iff, G.mem_core_iff, hs G.N subset_rfl]
  exact and_congr Iff.rfl (forall_congr' fun S => imp_congr_right fun hS => by rw [hs S hS.2])

/-- **Bridge** (O&R Definition 258.2 ↔ MWG `tuCore`), without relabelling: for a game whose
player set is all of `Fin n`, the O&R core is MWG's `tuCore` of the worth function. -/
theorem TUGame.core_eq_tuCore_of_N_univ {n : ℕ} (G : TUGame (Fin n))
    (hN : G.N = Finset.univ) : G.core = tuCore G.v := by
  ext x
  rw [G.mem_core_iff, hN]
  simp only [tuCore, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨he, hS⟩
    exact ⟨fun S hS' => hS S ⟨hS', Finset.subset_univ _⟩, he.le⟩
  · rintro ⟨hS, he⟩
    refine ⟨le_antisymm he ?_, fun S hS' => hS S hS'.1⟩
    rcases (Finset.univ : Finset (Fin n)).eq_empty_or_nonempty with h0 | hne
    · simp [h0, G.v_empty]
    · exact hS _ hne

/-! ### Example 259.1: a three-player majority game -/

/-- **Example 259.1** (O&R, p. 259). The three-player majority game: `N = {0, 1, 2}`,
`v(N) = 1`, `v(S) = α` for `|S| = 2`, `v({i}) = 0`. -/
def majority3Game (α : ℝ) : TUGame (Fin 3) where
  N := Finset.univ
  v S := if S.card = 3 then 1 else if S.card = 2 then α else 0
  v_empty := by simp

/-- **Example 259.1** (O&R, p. 259). The core of the three-player majority game is the set of
nonnegative profiles with `x(N) = 1` and `x(S) ≥ α` for every two-player coalition `S` (for
every real `α`). -/
theorem example_259_1_a (α : ℝ) :
    (majority3Game α).core = {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧
      ∀ S : Finset (Fin 3), S.card = 2 → α ≤ ∑ i ∈ S, x i} := by
  ext x
  rw [TUGame.mem_core_iff]
  simp only [majority3Game, Set.mem_ofPred_eq, Finset.card_univ, Fintype.card_fin,
    ↓reduceIte]
  constructor
  · rintro ⟨hN, hS⟩
    refine ⟨fun i => ?_, hN, fun S hS2 => ?_⟩
    · have h := hS {i} ⟨Finset.singleton_nonempty i, Finset.subset_univ _⟩
      simpa using h
    · have hne : S.Nonempty := by
        rw [← Finset.card_pos, hS2]
        norm_num
      have h := hS S ⟨hne, Finset.subset_univ _⟩
      simpa [hS2] using h
  · rintro ⟨h0, hN, h2⟩
    refine ⟨hN, fun S hS => ?_⟩
    have hle : S.card ≤ 3 := by simpa using Finset.card_le_univ S
    have hpos := hS.1.card_pos
    obtain hc | hc | hc : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hc
      simpa using h0 i
    · simpa [hc] using h2 S hc
    · have hU : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hc)
      subst hU
      simp [hN]

/-- **Example 259.1** (O&R, p. 259). The core of the three-player majority game is nonempty if
and only if `α ≤ 2/3`. -/
theorem example_259_1_b (α : ℝ) : (majority3Game α).core.Nonempty ↔ α ≤ 2 / 3 := by
  rw [example_259_1_a]
  constructor
  · rintro ⟨x, -, hN, h2⟩
    have h01 := h2 {0, 1} (by decide)
    have h02 := h2 {0, 2} (by decide)
    have h12 := h2 {1, 2} (by decide)
    rw [Fin.sum_univ_three] at hN
    rw [Finset.sum_pair (by decide)] at h01 h02 h12
    linarith
  · intro h
    refine ⟨fun _ => 1 / 3, fun _ => by norm_num, ?_, fun S hS => ?_⟩
    · rw [Fin.sum_univ_three]
      norm_num
    · rw [Finset.sum_const, hS, nsmul_eq_mul]
      norm_num
      linarith

/-! ### Example 259.2: the treasure game -/

/-- **Example 259.2** (O&R, p. 259). The treasure game: each pair can carry out one piece,
`v(S) = |S|/2` if `|S|` is even and `(|S| - 1)/2` if `|S|` is odd. -/
noncomputable def treasureGame {U : Type*} (N : Finset U) : TUGame U where
  N := N
  v S := if Even S.card then (S.card : ℝ) / 2 else ((S.card : ℝ) - 1) / 2
  v_empty := by simp

/-- If every pair of distinct players of `N` gets at least `1`, then for each `i ∈ N`,
`|N| - 1 ≤ (|N| - 2) xᵢ + x(N)` (sum the pair constraints of `i`). -/
theorem pair_constraints_sum {U : Type*} {N : Finset U} {x : U → ℝ}
    (hpair : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → 1 ≤ x i + x j) {i : U} (hi : i ∈ N) :
    (N.card : ℝ) - 1 ≤ ((N.card : ℝ) - 2) * x i + ∑ j ∈ N, x j := by
  classical
  have hsum : ∑ j ∈ N.erase i, (1 : ℝ) ≤ ∑ j ∈ N.erase i, (x i + x j) :=
    Finset.sum_le_sum fun j hj =>
      hpair i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
  have hc : ((N.erase i).card : ℝ) = (N.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.card_pos.2 ⟨i, hi⟩), Nat.cast_one]
  rw [Finset.sum_const, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    hc, Finset.sum_erase_eq_sub hi] at hsum
  linear_combination hsum

/-- In the core of the treasure game every pair of distinct players gets at least `1`. -/
theorem treasureGame_pair {U : Type*} {N : Finset U} {x : U → ℝ}
    (hx : x ∈ (treasureGame N).core) : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → 1 ≤ x i + x j := by
  classical
  intro i hi j hj hij
  have h := TUGame.worth_le_sum_of_mem_core hx (S := {i, j})
    (Finset.insert_subset hi (Finset.singleton_subset_iff.2 hj))
  have hc : ({i, j} : Finset U).card = 2 := Finset.card_pair hij
  simp only [treasureGame, hc, Finset.sum_pair hij] at h
  norm_num at h
  exact h

/-- **Example 259.2** (O&R, p. 259). If `|N| ≥ 4` is even, the core of the treasure game
consists of the single payoff profile `(1/2, …, 1/2)`. -/
theorem example_259_2_a {U : Type*} (N : Finset U) (hev : Even N.card)
    (h4 : 4 ≤ N.card) : (treasureGame N).core = {x | ∀ i ∈ N, x i = 1 / 2} := by
  have hvN : (treasureGame N).v N = (N.card : ℝ) / 2 := by simp [treasureGame, hev]
  ext x
  constructor
  · intro hx
    have hN : ∑ i ∈ N, x i = (N.card : ℝ) / 2 := by
      have h := ((treasureGame N).mem_core_iff x).1 hx
      rw [← hvN]
      exact h.1
    have h4r : (4 : ℝ) ≤ N.card := by exact_mod_cast h4
    have hge : ∀ i ∈ N, 0 ≤ x i - 1 / 2 := by
      intro i hi
      have h := pair_constraints_sum (treasureGame_pair hx) hi
      rw [hN] at h
      nlinarith
    have hz : ∑ i ∈ N, (x i - 1 / 2) = 0 := by
      rw [Finset.sum_sub_distrib, hN, Finset.sum_const, nsmul_eq_mul]
      ring
    intro i hi
    have := (Finset.sum_eq_zero_iff_of_nonneg hge).1 hz i hi
    linarith
  · intro hx
    have hx' : ∀ i ∈ N, x i = 1 / 2 := hx
    have hs : ∀ S, S ⊆ N → ∑ i ∈ S, x i = (S.card : ℝ) / 2 := by
      intro S hS
      have h : ∑ i ∈ S, x i = ∑ i ∈ S, (1 / 2 : ℝ) :=
        Finset.sum_congr rfl fun i hi => hx' i (hS hi)
      rw [h, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [TUGame.mem_core_iff]
    refine ⟨by change ∑ i ∈ N, x i = (treasureGame N).v N; rw [hvN]; exact hs N subset_rfl,
      fun S hS => ?_⟩
    rw [hs S hS.2]
    simp only [treasureGame]
    split_ifs <;> linarith

/-- **Example 259.2** (O&R, p. 259). If `|N| ≥ 3` is odd, the core of the treasure game is
empty. -/
theorem example_259_2_b {U : Type*} (N : Finset U) (hodd : Odd N.card)
    (h3 : 3 ≤ N.card) : (treasureGame N).core = ∅ := by
  have hne : ¬ Even N.card := Nat.not_even_iff_odd.2 hodd
  have hvN : (treasureGame N).v N = ((N.card : ℝ) - 1) / 2 := by simp [treasureGame, hne]
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hN : ∑ i ∈ N, x i = ((N.card : ℝ) - 1) / 2 := by
    have h := ((treasureGame N).mem_core_iff x).1 hx
    rw [← hvN]
    exact h.1
  have hs := Finset.sum_le_sum fun i hi => pair_constraints_sum (treasureGame_pair hx) hi
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, hN] at hs
  have h3r : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
  nlinarith

/-! ### Exercise 259.3: a production economy -/

/-- **Exercise 259.3** (O&R, p. 259). The production economy: a capitalist `c` and workers `W`
(`N = {c} ∪ W`); `v(S) = f(|S ∩ W|)` if `c ∈ S` and `0` otherwise. The output `f(m)` of `m`
workers is given on `ℕ` (only these values matter), so that the game can be reused for
Exercise 268.1. -/
def prodGame {U : Type*} [DecidableEq U] (c : U) (W : Finset U) (f : ℕ → ℝ) : TUGame U where
  N := insert c W
  v S := if c ∈ S then f (S ∩ W).card else 0
  v_empty := by simp

/-- Discrete concavity: if the increments of `f` are nonincreasing, then
`(j + 1) (f(m+j+1) - f(m+j)) ≤ f(m+j+1) - f(m)`. -/
theorem increments_mul_le_of_concave (f : ℕ → ℝ)
    (hconc : ∀ k, f (k + 2) - f (k + 1) ≤ f (k + 1) - f k) (m j : ℕ) :
    ((j : ℝ) + 1) * (f (m + j + 1) - f (m + j)) ≤ f (m + j + 1) - f m := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := hconc (m + j)
    have e1 : m + (j + 1) + 1 = m + j + 2 := by omega
    have e2 : m + (j + 1) = m + j + 1 := by omega
    rw [e1, e2]
    push_cast
    have hj : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h hj]

/-- **Exercise 259.3** (O&R, p. 259), general form. If the increments of `f : ℕ → ℝ` are
nonincreasing (discrete concavity), the core of the production economy is
`{x : 0 ≤ xᵢ ≤ f(w) - f(w - 1) for i ∈ W, x(N) = f(w)}`, `w = |W|`. Neither monotonicity of
`f` nor `f(0) = 0` is needed; for `w = 0` the bounds are vacuous. -/
theorem exercise_259_3 {U : Type*} [DecidableEq U] {c : U} {W : Finset U} (hc : c ∉ W)
    (f : ℕ → ℝ) (hconc : ∀ k, f (k + 2) - f (k + 1) ≤ f (k + 1) - f k) :
    (prodGame c W f).core = {x | (∀ i ∈ W, 0 ≤ x i ∧ x i ≤ f W.card - f (W.card - 1)) ∧
      ∑ i ∈ insert c W, x i = f W.card} := by
  have hv : ∀ S, (prodGame c W f).v S = if c ∈ S then f (S ∩ W).card else 0 := fun _ => rfl
  have hNc : (prodGame c W f).N = insert c W := rfl
  have hNW : insert c W ∩ W = W := Finset.inter_eq_right.2 (Finset.subset_insert c W)
  have hvN : (prodGame c W f).v (insert c W) = f W.card := by
    rw [hv, hNW]
    simp
  ext x
  rw [TUGame.mem_core_iff, hNc, hvN]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨heff, hS⟩
    refine ⟨fun i hi => ⟨?_, ?_⟩, heff⟩
    · have hci : c ≠ i := fun h => hc (h ▸ hi)
      have h := hS {i} ⟨Finset.singleton_nonempty i,
        Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem hi)⟩
      rw [hv] at h
      simpa [hci] using h
    · have hiN : i ∈ insert c W := Finset.mem_insert_of_mem hi
      have hci : c ≠ i := fun h => hc (h ▸ hi)
      have hcE : c ∈ (insert c W).erase i :=
        Finset.mem_erase.2 ⟨hci, Finset.mem_insert_self c W⟩
      have h := hS ((insert c W).erase i) ⟨⟨c, hcE⟩, Finset.erase_subset i _⟩
      have hEW : (insert c W).erase i ∩ W = W.erase i := by
        rw [Finset.erase_inter, hNW]
      rw [hv] at h
      simp only [hcE, ↓reduceIte] at h
      rw [hEW, Finset.card_erase_of_mem hi, Finset.sum_erase_eq_sub hiN, heff] at h
      linarith
  · rintro ⟨hW, heff⟩
    refine ⟨heff, fun S hS => ?_⟩
    rw [hv]
    split_ifs with hcS
    · -- `S` contains the capitalist: `x(S) = f(w) - x(W \ S)`
      have hdiff : insert c W \ S = W \ S := by
        ext i
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | h, hiS⟩
          · exact absurd hcS hiS
          · exact ⟨h, hiS⟩
        · rintro ⟨h, hiS⟩
          exact ⟨Or.inr h, hiS⟩
      have hsplit := Finset.sum_sdiff hS.2 (f := x)
      rw [hdiff, heff] at hsplit
      have hcard : (W \ S).card + (S ∩ W).card = W.card := by
        rw [Finset.inter_comm]
        exact Finset.card_sdiff_add_card_inter W S
      have hle : ∑ i ∈ W \ S, x i ≤ (W \ S).card • (f W.card - f (W.card - 1)) :=
        Finset.sum_le_card_nsmul _ _ _ fun i hi => (hW i (Finset.mem_sdiff.1 hi).1).2
      rw [nsmul_eq_mul] at hle
      rcases Nat.eq_zero_or_eq_succ_pred (W \ S).card with h0 | hk
      · rw [h0, zero_add] at hcard
        rw [h0, Nat.cast_zero, zero_mul] at hle
        rw [hcard]
        linarith
      · set j := ((W \ S).card).pred with hjdef
        set m := (S ∩ W).card with hmdef
        have hw : W.card = m + j + 1 := by omega
        have hw1 : W.card - 1 = m + j := by omega
        have hb := increments_mul_le_of_concave f hconc m j
        rw [hk, Nat.cast_succ, hw1, hw] at hle
        rw [hw] at hsplit
        linarith
    · have hSW : S ⊆ W := by
        intro i hi
        rcases Finset.mem_insert.1 (hS.2 hi) with rfl | h
        · exact absurd hi hcS
        · exact h
      exact Finset.sum_nonneg fun i hi => (hW i (hSW hi)).1

/-- **Exercise 259.3** (O&R, p. 259), the book's statement: for a concave `f : ℝ → ℝ` on
`ℝ₊`, the core of the production economy is
`{x : 0 ≤ xᵢ ≤ f(w) - f(w - 1) for i ∈ W, ∑ xᵢ = f(w)}`. (The book also assumes `f`
nondecreasing with `f(0) = 0`; these are not needed for the characterisation.) -/
theorem exercise_259_3_concave {U : Type*} [DecidableEq U] {c : U} {W : Finset U}
    (hc : c ∉ W) (f : ℝ → ℝ) (hf : ConcaveOn ℝ (Set.Ici 0) f) :
    (prodGame c W fun m => f m).core =
      {x | (∀ i ∈ W, 0 ≤ x i ∧ x i ≤ f W.card - f ((W.card : ℝ) - 1)) ∧
        ∑ i ∈ insert c W, x i = f W.card} := by
  have hconc : ∀ k : ℕ, f ((k + 2 : ℕ) : ℝ) - f ((k + 1 : ℕ) : ℝ) ≤
      f ((k + 1 : ℕ) : ℝ) - f (k : ℝ) := by
    intro k
    have hk0 : (k : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (Nat.cast_nonneg k)
    have hk2 : (k : ℝ) + 2 ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (by positivity)
    have h := hf.2 hk0 hk2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have hmid : (1 / 2 : ℝ) • (k : ℝ) + (1 / 2 : ℝ) • ((k : ℝ) + 2) = (k : ℝ) + 1 := by
      simp only [smul_eq_mul]
      ring
    rw [hmid, smul_eq_mul, smul_eq_mul] at h
    push_cast
    linarith
  rw [exercise_259_3 hc (fun m : ℕ => f m) hconc]
  ext x
  simp only [Set.mem_ofPred_eq]
  refine and_congr (forall₂_congr fun i hi => ?_) Iff.rfl
  rw [Nat.cast_sub (Finset.card_pos.2 ⟨i, hi⟩), Nat.cast_one]

/-! ### Example 260.1 and Exercise 260.2: a market for an indivisible good -/

/-- **Example 260.1** (O&R, p. 260). The market for an indivisible good: buyers `B`, sellers
`L`, `N = B ∪ L` and `v(S) = min {|S ∩ B|, |S ∩ L|}`. -/
def indivGame {U : Type*} [DecidableEq U] (B L : Finset U) : TUGame U where
  N := B ∪ L
  v S := ((min (S ∩ B).card (S ∩ L).card : ℕ) : ℝ)
  v_empty := by simp

/-- For `S ⊆ B ∪ L` with `B`, `L` disjoint, `x(S) = x(S ∩ B) + x(S ∩ L)`. -/
theorem sum_split_buyers_sellers {U : Type*} [DecidableEq U] {B L : Finset U}
    (hBL : Disjoint B L) {S : Finset U} (hS : S ⊆ B ∪ L) (x : U → ℝ) :
    ∑ i ∈ S, x i = ∑ i ∈ S ∩ B, x i + ∑ i ∈ S ∩ L, x i := by
  rw [← Finset.sum_union (hBL.mono Finset.inter_subset_right Finset.inter_subset_right),
    ← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hS]

/-- Necessary conditions for the core of the market for an indivisible good: nonnegative
payoffs, `x_b + x_ℓ ≥ 1` for every buyer `b` and seller `ℓ`, and
`x(B) + x(L) = min {|B|, |L|}`. -/
theorem indivGame_core_facts {U : Type*} [DecidableEq U] {B L : Finset U}
    (hBL : Disjoint B L) {x : U → ℝ} (hx : x ∈ (indivGame B L).core) :
    (∀ i ∈ B ∪ L, 0 ≤ x i) ∧ (∀ b ∈ B, ∀ l ∈ L, 1 ≤ x b + x l) ∧
      ∑ i ∈ B, x i + ∑ i ∈ L, x i = ((min B.card L.card : ℕ) : ℝ) := by
  refine ⟨fun i hi => ?_, fun b hb l hl => ?_, ?_⟩
  · have h := TUGame.worth_le_sum_of_mem_core hx (S := {i})
      (Finset.singleton_subset_iff.2 hi)
    rw [Finset.sum_singleton] at h
    exact (Nat.cast_nonneg _).trans h
  · have hbl : b ≠ l := fun h => Finset.disjoint_left.1 hBL hb (h ▸ hl)
    have h := TUGame.worth_le_sum_of_mem_core hx (S := {b, l})
      (Finset.insert_subset (Finset.mem_union_left _ hb)
        (Finset.singleton_subset_iff.2 (Finset.mem_union_right _ hl)))
    rw [Finset.sum_pair hbl] at h
    have h1 : 1 ≤ min ({b, l} ∩ B).card ({b, l} ∩ L).card :=
      le_min (Finset.card_pos.2 ⟨b, Finset.mem_inter.2 ⟨Finset.mem_insert_self _ _, hb⟩⟩)
        (Finset.card_pos.2 ⟨l, Finset.mem_inter.2
          ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hl⟩⟩)
    have h1' : (1 : ℝ) ≤ ((min ({b, l} ∩ B).card ({b, l} ∩ L).card : ℕ) : ℝ) := by
      exact_mod_cast h1
    exact h1'.trans h
  · have h := ((indivGame B L).mem_core_iff x).1 hx
    have hv : (indivGame B L).v (B ∪ L) = ((min B.card L.card : ℕ) : ℝ) := by
      simp only [indivGame, Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]
    rw [← hv, ← Finset.sum_union hBL]
    exact h.1

/-- **Example 260.1** (O&R, p. 260). If there are more buyers than sellers, the core of the
market for an indivisible good consists of the single profile in which every seller receives
`1` and every buyer `0`. -/
theorem example_260_1 {U : Type*} [DecidableEq U] {B L : Finset U} (hBL : Disjoint B L)
    (hcard : L.card < B.card) :
    (indivGame B L).core = {x | (∀ i ∈ L, x i = 1) ∧ ∀ i ∈ B, x i = 0} := by
  have hmin : min B.card L.card = L.card := min_eq_right hcard.le
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx
    obtain ⟨hnn, hpair, heff⟩ := indivGame_core_facts hBL hx
    rw [hmin] at heff
    have hnnB : ∀ i ∈ B, 0 ≤ x i := fun i hi => hnn i (Finset.mem_union_left _ hi)
    rcases L.eq_empty_or_nonempty with hL0 | hLne
    · rw [hL0, Finset.sum_empty, Finset.card_empty, Nat.cast_zero, add_zero] at heff
      refine ⟨fun i hi => by simp [hL0] at hi, fun i hi => ?_⟩
      exact (Finset.sum_eq_zero_iff_of_nonneg hnnB).1 heff i hi
    · have hBne : B.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨b, hb, hbmin⟩ := B.exists_min_image x hBne
      obtain ⟨l, hl, hlmin⟩ := L.exists_min_image x hLne
      have hsB : B.card • x b ≤ ∑ i ∈ B, x i := Finset.card_nsmul_le_sum B x (x b) hbmin
      have hsL : L.card • x l ≤ ∑ i ∈ L, x i := Finset.card_nsmul_le_sum L x (x l) hlmin
      rw [nsmul_eq_mul] at hsB hsL
      have hbl := hpair b hb l hl
      have hLr : (0 : ℝ) ≤ L.card := Nat.cast_nonneg _
      have hcr : (L.card : ℝ) < B.card := by exact_mod_cast hcard
      have hm := mul_le_mul_of_nonneg_left (show 1 - x b ≤ x l by linarith) hLr
      have hxb : x b ≤ 0 := by
        have hprod : ((B.card : ℝ) - L.card) * x b ≤ ((B.card : ℝ) - L.card) * 0 := by
          nlinarith
        exact le_of_mul_le_mul_left hprod (by linarith)
      have hsell : ∀ i ∈ L, 1 ≤ x i := fun i hi => by
        have := hpair b hb i hi
        linarith
      have hsL1 : L.card • (1 : ℝ) ≤ ∑ i ∈ L, x i := Finset.card_nsmul_le_sum L x 1 hsell
      rw [nsmul_eq_mul, mul_one] at hsL1
      have hB0 : ∑ i ∈ B, x i = 0 := by
        have := Finset.sum_nonneg hnnB
        linarith
      have hL1 : ∑ i ∈ L, (x i - 1) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        linarith
      refine ⟨fun i hi => ?_, fun i hi => (Finset.sum_eq_zero_iff_of_nonneg hnnB).1 hB0 i hi⟩
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j hj => sub_nonneg.2 (hsell j hj)).1
        hL1 i hi
      linarith
  · rintro ⟨hL1, hB0⟩
    have hsum : ∀ S, S ⊆ B ∪ L → ∑ i ∈ S, x i = ((S ∩ L).card : ℝ) := by
      intro S hS
      rw [sum_split_buyers_sellers hBL hS x,
        Finset.sum_congr rfl fun i hi => hB0 i (Finset.mem_inter.1 hi).2,
        Finset.sum_congr rfl fun i hi => hL1 i (Finset.mem_inter.1 hi).2]
      simp
    rw [TUGame.mem_core_iff]
    refine ⟨?_, fun S hS => ?_⟩
    · change ∑ i ∈ B ∪ L, x i = (indivGame B L).v (B ∪ L)
      rw [hsum _ subset_rfl]
      simp only [indivGame, Finset.union_inter_cancel_left, Finset.union_inter_cancel_right,
        hmin]
    · rw [hsum S hS.2]
      change ((min (S ∩ B).card (S ∩ L).card : ℕ) : ℝ) ≤ _
      exact_mod_cast min_le_right _ _

/-- **Example 260.1** (O&R, p. 260), instance: with buyers `{0, 1}` and seller `{2}` the market
is MWG's glove game (MWG, Example 18.AA.7). -/
theorem indivGame_glove_v : (indivGame ({0, 1} : Finset (Fin 3)) {2}).v = gloveGame := by
  funext S
  have key : ∀ T : Finset (Fin 3),
      ((min (T ∩ {0, 1}).card (T ∩ {2}).card : ℕ) : ℤ) = gloveInt T := by decide
  have h := key S
  change ((min (S ∩ {0, 1}).card (S ∩ {2}).card : ℕ) : ℝ) = ((gloveInt S : ℤ) : ℝ)
  rw [← h]
  push_cast
  rfl

/-- **Example 260.1** (O&R, p. 260), instance through MWG: the core of the market with buyers
`{0, 1}` and seller `{2}` is `{(0, 0, 1)}`, obtained from MWG's `example_18_AA_7_core` through
the bridge `TUGame.core_eq_tuCore_of_N_univ`. -/
theorem example_260_1_glove :
    (indivGame ({0, 1} : Finset (Fin 3)) {2}).core = {![0, 0, 1]} := by
  rw [TUGame.core_eq_tuCore_of_N_univ _ (by decide), indivGame_glove_v, example_18_AA_7_core]

/-- **Exercise 260.2** (O&R, p. 260). If there are as many buyers as sellers, the core of the
market for an indivisible good is the set of profiles in which every seller receives the same
`t ∈ [0, 1]` and every buyer `1 - t` (the good trades at a common price `t`). -/
theorem exercise_260_2 {U : Type*} [DecidableEq U] {B L : Finset U} (hBL : Disjoint B L)
    (hcard : B.card = L.card) :
    (indivGame B L).core = {x | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (∀ i ∈ L, x i = t) ∧
      ∀ i ∈ B, x i = 1 - t} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx
    obtain ⟨hnn, hpair, heff⟩ := indivGame_core_facts hBL hx
    rw [hcard, min_self] at heff
    rcases L.eq_empty_or_nonempty with hL0 | hLne
    · have hB0 : B = ∅ := Finset.card_eq_zero.1 (by rw [hcard, hL0, Finset.card_empty])
      exact ⟨0, le_rfl, zero_le_one, fun i hi => by simp [hL0] at hi,
        fun i hi => by simp [hB0] at hi⟩
    · have hBne : B.Nonempty := Finset.card_pos.1 (by rw [hcard]; exact hLne.card_pos)
      obtain ⟨b, hb, hbmin⟩ := B.exists_min_image x hBne
      obtain ⟨l, hl, hlmin⟩ := L.exists_min_image x hLne
      have hsB : B.card • x b ≤ ∑ i ∈ B, x i := Finset.card_nsmul_le_sum B x (x b) hbmin
      have hsL : L.card • x l ≤ ∑ i ∈ L, x i := Finset.card_nsmul_le_sum L x (x l) hlmin
      rw [nsmul_eq_mul, hcard] at hsB
      rw [nsmul_eq_mul] at hsL
      have hbl := hpair b hb l hl
      have hm0 : (0 : ℝ) < L.card := by exact_mod_cast hLne.card_pos
      have hm := mul_le_mul_of_nonneg_left hbl hm0.le
      have hone : x b + x l = 1 := by
        have h2 : (L.card : ℝ) * (x b + x l) = L.card * 1 := by linarith
        exact mul_left_cancel₀ hm0.ne' h2
      have hBeq : ∑ i ∈ B, (x i - x b) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
        linarith
      have hLeq : ∑ i ∈ L, (x i - x l) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        linarith
      have hB' := (Finset.sum_eq_zero_iff_of_nonneg fun i hi => sub_nonneg.2 (hbmin i hi)).1
        hBeq
      have hL' := (Finset.sum_eq_zero_iff_of_nonneg fun i hi => sub_nonneg.2 (hlmin i hi)).1
        hLeq
      have hxb := hnn b (Finset.mem_union_left _ hb)
      have hxl := hnn l (Finset.mem_union_right _ hl)
      refine ⟨x l, hxl, by linarith, fun i hi => ?_, fun i hi => ?_⟩
      · have := hL' i hi
        linarith
      · have := hB' i hi
        linarith
  · rintro ⟨t, ht0, ht1, hL, hB⟩
    have hsum : ∀ S, S ⊆ B ∪ L →
        ∑ i ∈ S, x i = ((S ∩ B).card : ℝ) * (1 - t) + ((S ∩ L).card : ℝ) * t := by
      intro S hS
      rw [sum_split_buyers_sellers hBL hS x,
        Finset.sum_congr rfl fun i hi => hB i (Finset.mem_inter.1 hi).2,
        Finset.sum_congr rfl fun i hi => hL i (Finset.mem_inter.1 hi).2]
      simp
      ring
    rw [TUGame.mem_core_iff]
    refine ⟨?_, fun S hS => ?_⟩
    · change ∑ i ∈ B ∪ L, x i = (indivGame B L).v (B ∪ L)
      rw [hsum _ subset_rfl]
      simp only [indivGame, Finset.union_inter_cancel_left, Finset.union_inter_cancel_right,
        hcard, min_self]
      ring
    · rw [hsum S hS.2]
      change ((min (S ∩ B).card (S ∩ L).card : ℕ) : ℝ) ≤ _
      have ha : ((min (S ∩ B).card (S ∩ L).card : ℕ) : ℝ) ≤ (S ∩ B).card := by
        exact_mod_cast min_le_left _ _
      have hc : ((min (S ∩ B).card (S ∩ L).card : ℕ) : ℝ) ≤ (S ∩ L).card := by
        exact_mod_cast min_le_right _ _
      nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.2 ht1),
        mul_le_mul_of_nonneg_left hc ht0]

/-! ### Example 260.3: a majority game -/

/-- **Example 260.3** (O&R, p. 260). The majority game: `v(S) = 1` if `|S| ≥ n/2`
(`n = |N|`) and `0` otherwise, for coalitions `S` (`v(∅) = 0`). -/
noncomputable def majorityGame {U : Type*} (N : Finset U) : TUGame U where
  N := N
  v S := if S.Nonempty ∧ (N.card : ℝ) / 2 ≤ S.card then 1 else 0
  v_empty := by simp

/-- The core of the majority game is empty as soon as `|N| ≥ 2` (the book's counting
argument: the `n` coalitions of size `n - 1` each need `1`, but together they get
`(n - 1) x(N) = n - 1`). -/
theorem majorityGame_core_eq_empty {U : Type*} (N : Finset U)
    (hn : 2 ≤ N.card) : (majorityGame N).core = ∅ := by
  classical
  have hNne : N.Nonempty := Finset.card_pos.1 (by omega)
  have hnr : (2 : ℝ) ≤ N.card := by exact_mod_cast hn
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hcore := ((majorityGame N).mem_core_iff x).1 hx
  have hvN : (majorityGame N).v N = 1 := by
    have h : (N.card : ℝ) / 2 ≤ N.card := by linarith
    simp only [majorityGame, hNne, h, and_self, ↓reduceIte]
  have heff : ∑ i ∈ N, x i = 1 := by
    rw [← hvN]
    exact hcore.1
  have hi : ∀ i ∈ N, (1 : ℝ) ≤ ∑ j ∈ N, x j - x i := by
    intro i hi
    have hc : ((N.erase i).card : ℝ) = (N.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.card_pos.2 hNne), Nat.cast_one]
    have hne : (N.erase i).Nonempty := Finset.card_pos.1 (by
      rw [Finset.card_erase_of_mem hi]
      omega)
    have hhalf : (N.card : ℝ) / 2 ≤ ((N.erase i).card : ℝ) := by
      rw [hc]
      linarith
    have h := hcore.2 (N.erase i) ⟨hne, Finset.erase_subset i N⟩
    have hv : (majorityGame N).v (N.erase i) = 1 := by
      simp only [majorityGame, hne, hhalf, and_self, ↓reduceIte]
    rw [hv, Finset.sum_erase_eq_sub hi] at h
    exact h
  have hs := Finset.sum_le_sum hi
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, heff, nsmul_eq_mul] at hs
  linarith

/-- **Example 260.3** (O&R, p. 260). For `n ≥ 3` odd the majority game has an empty core.
(Oddness is not used: see `majorityGame_core_eq_empty`.) -/
theorem example_260_3 {U : Type*} (N : Finset U) (hn : 3 ≤ N.card)
    (_hodd : Odd N.card) : (majorityGame N).core = ∅ :=
  majorityGame_core_eq_empty N (by omega)

end OR.Core
